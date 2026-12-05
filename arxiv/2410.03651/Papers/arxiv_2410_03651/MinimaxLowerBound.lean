module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_03651.BanditModel

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Minimax Regret Lower Bound for Trust-Aware Multi-Armed Bandits

This module formalizes Theorem 3 (`\label{thm:lower-bound}`, `MAB-ub.tex:116–125`) and its proof
in Appendix C (`\label{sec:proof-minimax-lb}`, `proof-minimax-lb.tex:1–57`) of Changxiao Cai and
Jiacheng Zhang, *"Minimax-optimal trust-aware multi-armed bandits"* (`arXiv:2410.03651v1`):

1. **Two-instance Bernoulli bandit construction (`proof-minimax-lb.tex:12–14`)**:
   - `Papers.arxiv_2410_03651.minimaxInstance1` and
     `Papers.arxiv_2410_03651.minimaxInstance2`: for $K \ge 2$, $0 < \Delta \le 1 / 8$, and a
     suboptimal arm $k_0 \ne 0$, the first instance has $r^{(1)}(0) = 1 / 2 + \Delta$ and
     $r^{(1)}(k) = 1 / 2$ for $k \ne 0$, while the second instance has
     $r^{(2)}(0) = 1 / 2 + \Delta$, $r^{(2)}(k_0) = 1 / 2 + 2\Delta$, and $r^{(2)}(k) = 1 / 2$
     otherwise, sharing the same trust set $\mathcal{T}$ and own policy $\pi^{\mathsf{own}}$ and
     realized canonically as Bernoulli environments via `TrustAwareMAB.bernoulliEnv`.
   - Both instances belong to $\Pi(K, \mathcal{T}, \pi^{\mathsf{own}})$ whenever
     $\{0, k_0\} \subseteq \mathcal{T}$ (in particular for $\mathcal{T} = \mathrm{univ}$).
2. **Pull-count pigeonhole lemma and expected-regret bounds (`proof-minimax-lb.tex:13`)**:
   - `Papers.arxiv_2410_03651.exists_ne_zero_pullCount_le` and
     `Papers.arxiv_2410_03651.exists_ne_zero_integral_pullCount_le`: for any $K \ge 2$ and
     horizon $H$, there exists an arm $k_0 \ne 0$ whose expected pull count under Instance 1 is at
     most $H / (K - 1)$.
   - `Papers.arxiv_2410_03651.expectedRegret_nonneg`,
     `Papers.arxiv_2410_03651.expectedRegret_le_horizon`,
     `Papers.arxiv_2410_03651.bddAbove_range_expectedRegret`, and
     `Papers.arxiv_2410_03651.bddBelow_range_iSup_expectedRegret`: explicit nonemptiness and
     order-boundedness witnesses for `AdmissiblePolicy K` and `TrustAwareBanditEnv K`.
3. **Canonical KL divergence decomposition and data-processing bounds
   (`proof-minimax-lb.tex:25–53`)**:
   - `Papers.arxiv_2410_03651.minimax_kl_decomp_le` and
     `Papers.arxiv_2410_03651.klDiv_banditTrajMeasure_minimax_le` (Eq. (55)): combining
     `klDiv_banditTrajMeasure_eq` and `klDiv_bernoulliEnv_le` with Lemma 2 Eq. (54) yields
     $\mathsf{KL}(\mathbb{P}^{(1)}_H \parallel \mathbb{P}^{(2)}_H) \le
     \mathrm{ENNReal.ofReal}\left(\frac{32 H \Delta^2}{K - 1}\right)$.
   - `Papers.arxiv_2410_03651.reducedTrajProj` and
     `Papers.arxiv_2410_03651.klDiv_map_reducedTrajProj_minimax_le` (Eq. (56)): projecting full
     trajectories $\mathcal{D}$ to reduced trajectories $\widetilde{\mathcal{D}} =
     (a^{\mathsf{pm}}_h, a^{\mathsf{ac}}_h, R_h(a^{\mathsf{ac}}_h), \chi_h)_{h \in [H]}$ contracts
     KL divergence via the data-processing inequality.
4. **Le Cam / Bretagnolle–Huber reduction and Theorem 3 (`\label{thm:lower-bound}`,
   `MAB-ub.tex:116–125`, `proof-minimax-lb.tex:54–57`)**:
   - `Papers.arxiv_2410_03651.minimax_two_point_regret_lower_bound` and
     `Papers.arxiv_2410_03651.minimax_two_point_expectedRegret_lower_bound`: for any
     $0 \le \Delta \le 1 / 8$, the worst-case expected regret across the two Bernoulli environments
     is at least $\frac{H \Delta}{8} \exp\left(-\frac{32 H \Delta^2}{K - 1}\right)$.
   - `Papers.arxiv_2410_03651.minimax_regret_lower_bound` and
     `Papers.arxiv_2410_03651.minimax_regret_lower_bound_iInf_iSup` (Theorem 3, Eq. (10)): for all
     $K \ge 2$ and $H \ge K - 1$, choosing
     $\Delta = \frac{1}{8}\sqrt{\frac{K - 1}{H}} \le \frac{1}{8}$ yields
     $\inf_\pi \sup_E \mathbb{E}[\mathsf{reg}_H(\pi)] \ge c \sqrt{K H}$ with explicit universal
     constant $c = \frac{\exp(-1 / 2)}{64\sqrt{2}} > 0$ independent of $H$ and $K$, plus the
     all-horizon (`1 ≤ H`) bounds `minimax_regret_lower_bound_min` and
     `minimax_regret_lower_bound_min_iInf_iSup`.
   - `Papers.arxiv_2410_03651.no_unrestricted_horizon_minimax_lower_bound` and
     `Papers.arxiv_2410_03651.no_unrestricted_horizon_expectedRegret_lower_bound`:
     counterexamples at $H = 1$ confirming that when $H < K - 1$ is allowed with $K > 1 / c^2$,
     every bandit environment and admissible policy satisfy $\mathbb{E}[\mathsf{reg}_1(\pi)] \le 1 <
     c \sqrt{K \cdot 1}$.

## Main declarations

* `Papers.arxiv_2410_03651.minimaxInstance1`, `Papers.arxiv_2410_03651.minimaxInstance2`:
  the two hard trust-aware bandit instances of Appendix C (`proof-minimax-lb.tex:12–14`).
* `Papers.arxiv_2410_03651.exists_ne_zero_pullCount_le`,
  `Papers.arxiv_2410_03651.exists_ne_zero_integral_pullCount_le`: pigeonhole selection of
  $k_0 \ne 0$ with $\mathbb{E}^{(1)}[N^{\mathsf{ac}}_{H+1}(k_0)] \le H / (K - 1)$.
* `Papers.arxiv_2410_03651.klDiv_banditTrajMeasure_minimax_le`,
  `Papers.arxiv_2410_03651.reducedTrajProj`,
  `Papers.arxiv_2410_03651.klDiv_map_reducedTrajProj_minimax_le`: canonical trajectory KL
  divergence bound (Eq. (55)) and data-processing bound on $\widetilde{\mathcal{D}}$ (Eq. (56)).
* `Papers.arxiv_2410_03651.minimax_two_point_regret_lower_bound`,
  `Papers.arxiv_2410_03651.minimax_two_point_expectedRegret_lower_bound`: Le Cam /
  Bretagnolle–Huber lower bound $\frac{H \Delta}{8} \exp(-\mathsf{KL})$ (`proof-minimax-lb.tex:56`).
* `Papers.arxiv_2410_03651.minimaxLowerBoundConst`,
  `Papers.arxiv_2410_03651.minimax_regret_lower_bound`,
  `Papers.arxiv_2410_03651.minimax_regret_lower_bound_iInf_iSup`,
  `Papers.arxiv_2410_03651.minimax_regret_lower_bound_min`,
  `Papers.arxiv_2410_03651.minimax_regret_lower_bound_min_iInf_iSup`: Theorem 3
  (`\label{thm:lower-bound}`, Eq. (10), `MAB-ub.tex:116–125`).
* `Papers.arxiv_2410_03651.no_unrestricted_horizon_minimax_lower_bound`,
  `Papers.arxiv_2410_03651.no_unrestricted_horizon_expectedRegret_lower_bound`: counterexamples
  for $H < K - 1$ at $H = 1$ (`README.md#formalization-notes`).

## Source correspondence

* Theorem 3 (`\label{thm:lower-bound}`, Eq. (10) `\label{eq:lower-bound}`,
  `MAB-ub.tex:116–125`):
  `Papers.arxiv_2410_03651.minimaxLowerBoundConst`,
  `Papers.arxiv_2410_03651.minimax_regret_lower_bound`,
  `Papers.arxiv_2410_03651.minimax_regret_lower_bound_iInf_iSup`,
  `Papers.arxiv_2410_03651.minimax_regret_lower_bound_min`,
  `Papers.arxiv_2410_03651.minimax_regret_lower_bound_min_iInf_iSup`.
* Appendix C (`\label{sec:proof-minimax-lb}`,
  `proof-minimax-lb.tex:1–57`):
  - Two-instance construction (`proof-minimax-lb.tex:12–14`):
    `Papers.arxiv_2410_03651.minimaxInstance1`,
    `Papers.arxiv_2410_03651.minimaxInstance2`,
    `Papers.arxiv_2410_03651.exists_ne_zero_integral_pullCount_le`.
  - Divergence decomposition & Eq. (55) (`proof-minimax-lb.tex:27–49`):
    `Papers.arxiv_2410_03651.minimax_kl_decomp_le`,
    `Papers.arxiv_2410_03651.klDiv_banditTrajMeasure_minimax_le`.
  - Data processing inequality Eq. (56) (`proof-minimax-lb.tex:10, 50–53`):
    `Papers.arxiv_2410_03651.reducedTrajProj`,
    `Papers.arxiv_2410_03651.klDiv_map_le_of_kl_decomp`,
    `Papers.arxiv_2410_03651.klDiv_map_reducedTrajProj_minimax_le`.
  - Two-point reduction (`proof-minimax-lb.tex:54–57`):
    `Papers.arxiv_2410_03651.minimax_two_point_regret_lower_bound`,
    `Papers.arxiv_2410_03651.minimax_two_point_expectedRegret_lower_bound`.

## Formalization Notes

* Theorem 3 (`\label{thm:lower-bound}`, `MAB-ub.tex:117–124`) states that for any $K \ge 2$,
  $\inf_\pi \sup_{\Pi(K, \mathcal{T}, \pi^{\mathsf{own}})} \mathbb{E}[\mathsf{reg}_H(\pi)] \ge
  c \sqrt{K H}$ for a positive constant $c > 0$ independent of $H$ and $K$, without explicitly
  writing the standard horizon condition $H \ge K - 1$ (which is required in the proof at
  `proof-minimax-lb.tex:13, 46` so that $\Delta \asymp \sqrt{K / H}$ satisfies $\Delta \le 1 / 8$).
  Since $r(k) \in [0, 1]$ implies $\mathsf{reg}_H \le H$ for every instance and policy, when
  $K > H / c^2$ (e.g., $H = 1$ and $K > 1 / c^2$) one has $\mathbb{E}[\mathsf{reg}_H(\pi)] \le H <
  c \sqrt{K H}$ (`no_unrestricted_horizon_minimax_lower_bound`,
  `no_unrestricted_horizon_expectedRegret_lower_bound`). With the horizon condition $H \ge K - 1$
  (or in the all-horizon form $\min((H : \mathbb{R}), \sqrt{K H})$), the proof in Appendix C
  (choosing $\mathcal{T} \supseteq \{0, k_0\}$, in particular $\mathcal{T} = \mathrm{Finset.univ}$)
  holds with explicit universal constant $c = \frac{\exp(-1 / 2)}{64\sqrt{2}} > 0$
  (`minimax_regret_lower_bound`, `minimax_regret_lower_bound_iInf_iSup`,
  `minimax_regret_lower_bound_min`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Two-instance Bernoulli bandit construction (`proof-minimax-lb.tex:12–14`) -/

section TwoInstances

variable {K : ℕ} [NeZero K]

/-- Reward mean function $r^{(1)} : \mathrm{Fin}\,K \to \mathbb{R}$ for the first instance in
Appendix C (`proof-minimax-lb.tex:13`): $r^{(1)}(0) = 1 / 2 + \Delta$ and $r^{(1)}(k) = 1 / 2$ for
$k \ne 0$. -/
def minimaxRewardMean1 (Δ : ℝ) (k : Fin K) : ℝ :=
  if k = 0 then 1 / 2 + Δ else 1 / 2

/-- Reward mean function $r^{(2)} : \mathrm{Fin}\,K \to \mathbb{R}$ for the second instance in
Appendix C (`proof-minimax-lb.tex:13–14`): $r^{(2)}(0) = 1 / 2 + \Delta$,
$r^{(2)}(k_0) = 1 / 2 + 2\Delta$, and $r^{(2)}(k) = 1 / 2$ otherwise. -/
def minimaxRewardMean2 (k₀ : Fin K) (Δ : ℝ) (k : Fin K) : ℝ :=
  if k = k₀ then 1 / 2 + 2 * Δ else if k = 0 then 1 / 2 + Δ else 1 / 2

/-- Definitional unfolding of `minimaxRewardMean1`. -/
theorem minimaxRewardMean1_def (Δ : ℝ) (k : Fin K) :
    minimaxRewardMean1 Δ k = if k = 0 then 1 / 2 + Δ else 1 / 2 := by rfl

/-- Definitional unfolding of `minimaxRewardMean2`. -/
theorem minimaxRewardMean2_def (k₀ : Fin K) (Δ : ℝ) (k : Fin K) :
    minimaxRewardMean2 k₀ Δ k =
      if k = k₀ then 1 / 2 + 2 * Δ else if k = 0 then 1 / 2 + Δ else 1 / 2 := by rfl

/-- Reward mean of arm `0` in Instance 1 is `1 / 2 + Δ`. -/
@[simp, grind =]
theorem minimaxRewardMean1_zero (Δ : ℝ) :
    minimaxRewardMean1 (K := K) Δ 0 = 1 / 2 + Δ := by
  simp [minimaxRewardMean1]

/-- Reward mean of any arm `k ≠ 0` in Instance 1 is `1 / 2`. -/
theorem minimaxRewardMean1_of_ne_zero (Δ : ℝ) {k : Fin K} (hk : k ≠ 0) :
    minimaxRewardMean1 Δ k = 1 / 2 := by
  simp [minimaxRewardMean1, hk]

/-- Reward mean of the perturbed arm `k₀` in Instance 2 is `1 / 2 + 2 * Δ`. -/
@[simp, grind =]
theorem minimaxRewardMean2_self (k₀ : Fin K) (Δ : ℝ) :
    minimaxRewardMean2 k₀ Δ k₀ = 1 / 2 + 2 * Δ := by
  simp [minimaxRewardMean2]

/-- Away from `k₀`, the reward means of Instance 1 and Instance 2 agree. -/
theorem minimaxRewardMean2_eq_minimaxRewardMean1_of_ne {k₀ k : Fin K} (Δ : ℝ) (hk : k ≠ k₀) :
    minimaxRewardMean2 k₀ Δ k = minimaxRewardMean1 Δ k := by
  simp [minimaxRewardMean2, minimaxRewardMean1, hk]

/-- For `0 ≤ Δ ≤ 1 / 8`, all arm reward means of Instance 1 lie in `[0, 1]`. -/
theorem minimaxRewardMean1_mem_Icc {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8) (k : Fin K) :
    minimaxRewardMean1 Δ k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minimaxRewardMean1_def]
  split_ifs <;> constructor <;> linarith

/-- For `0 ≤ Δ ≤ 1 / 8`, all arm reward means of Instance 2 lie in `[0, 1]`. -/
theorem minimaxRewardMean2_mem_Icc (k₀ : Fin K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (k : Fin K) :
    minimaxRewardMean2 k₀ Δ k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minimaxRewardMean2_def]
  split_ifs <;> constructor <;> linarith

/-- First hard trust-aware bandit instance $M^{(1)}$ in Appendix C (`proof-minimax-lb.tex:13`). -/
def minimaxInstance1 {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) : TrustAwareMAB K where
  rewardMean := minimaxRewardMean1 Δ
  rewardMean_nonneg k := (minimaxRewardMean1_mem_Icc hΔ0 hΔ1 k).1
  rewardMean_le_one k := (minimaxRewardMean1_mem_Icc hΔ0 hΔ1 k).2
  trustSet := T
  ownPolicy := π_own

/-- Second hard trust-aware bandit instance $M^{(2)}$ in Appendix C
(`proof-minimax-lb.tex:13–14`). -/
def minimaxInstance2 (k₀ : Fin K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) : TrustAwareMAB K where
  rewardMean := minimaxRewardMean2 k₀ Δ
  rewardMean_nonneg k := (minimaxRewardMean2_mem_Icc k₀ hΔ0 hΔ1 k).1
  rewardMean_le_one k := (minimaxRewardMean2_mem_Icc k₀ hΔ0 hΔ1 k).2
  trustSet := T
  ownPolicy := π_own

/-- In `minimaxInstance1`, the optimal expected reward is $r^{(1),\star} = 1 / 2 + \Delta$,
achieved at arm $0$. -/
theorem optReward_minimaxInstance1 {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) :
    (minimaxInstance1 hΔ0 hΔ1 T π_own).optReward = 1 / 2 + Δ := by
  refine le_antisymm ?_ ?_
  · rw [TrustAwareMAB.optReward_def]
    refine Finset.sup'_le Finset.univ_nonempty (minimaxInstance1 hΔ0 hΔ1 T π_own).rewardMean
      fun k _ ↦ ?_
    change minimaxRewardMean1 Δ k ≤ 1 / 2 + Δ
    rw [minimaxRewardMean1_def]
    split_ifs <;> linarith
  · have hle := (minimaxInstance1 hΔ0 hΔ1 T π_own).rewardMean_le_optReward 0
    simpa [minimaxInstance1] using hle

/-- In `minimaxInstance1`, the suboptimality gap of arm $k$ is $0$ for $k = 0$ and $\Delta$ for
$k \ne 0$. -/
theorem suboptGap_minimaxInstance1 {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) (k : Fin K) :
    (minimaxInstance1 hΔ0 hΔ1 T π_own).suboptGap k = if k = 0 then 0 else Δ := by
  rw [TrustAwareMAB.suboptGap_def, optReward_minimaxInstance1]
  change (1 / 2 + Δ) - minimaxRewardMean1 Δ k = _
  rw [minimaxRewardMean1_def]
  split_ifs <;> ring

/-- Whenever $0 \in \mathcal{T}$, `minimaxInstance1` satisfies Assumption 1 (`HasOptimalTrustArm`)
and belongs to $\Pi(K, \mathcal{T}, \pi^{\mathsf{own}})$. -/
theorem inClass_minimaxInstance1 {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    {T : Finset (Fin K)} (h0T : (0 : Fin K) ∈ T) (π_own : ℕ → PMF (Fin K)) :
    (minimaxInstance1 hΔ0 hΔ1 T π_own).InClass T π_own := by
  rw [TrustAwareMAB.inClass_iff, TrustAwareMAB.hasOptimalTrustArm_iff]
  refine ⟨rfl, rfl, 0, h0T, ?_⟩
  rw [optReward_minimaxInstance1]
  simp [minimaxInstance1]

/-- In `minimaxInstance2 k₀`, the optimal expected reward is $r^{(2),\star} = 1 / 2 + 2\Delta$,
achieved at arm $k_0$. -/
theorem optReward_minimaxInstance2 (k₀ : Fin K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) :
    (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).optReward = 1 / 2 + 2 * Δ := by
  refine le_antisymm ?_ ?_
  · rw [TrustAwareMAB.optReward_def]
    refine Finset.sup'_le Finset.univ_nonempty (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).rewardMean
      fun k _ ↦ ?_
    change minimaxRewardMean2 k₀ Δ k ≤ 1 / 2 + 2 * Δ
    rw [minimaxRewardMean2_def]
    split_ifs <;> linarith
  · have hle := (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).rewardMean_le_optReward k₀
    simpa [minimaxInstance2] using hle

/-- In `minimaxInstance2 k₀`, every arm $k \ne k_0$ has suboptimality gap at least $\Delta$. -/
theorem le_suboptGap_minimaxInstance2_of_ne {k₀ k : Fin K} {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1 / 8) (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) (hk : k ≠ k₀) :
    Δ ≤ (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).suboptGap k := by
  rw [TrustAwareMAB.suboptGap_def, optReward_minimaxInstance2]
  change Δ ≤ (1 / 2 + 2 * Δ) - minimaxRewardMean2 k₀ Δ k
  rw [minimaxRewardMean2_def]
  simp only [hk, ↓reduceIte]
  split_ifs <;> linarith

/-- Whenever $k_0 \in \mathcal{T}$, `minimaxInstance2 k₀` satisfies Assumption 1
(`HasOptimalTrustArm`) and belongs to $\Pi(K, \mathcal{T}, \pi^{\mathsf{own}})$. -/
theorem inClass_minimaxInstance2 (k₀ : Fin K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    {T : Finset (Fin K)} (hk₀T : k₀ ∈ T) (π_own : ℕ → PMF (Fin K)) :
    (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).InClass T π_own := by
  rw [TrustAwareMAB.inClass_iff, TrustAwareMAB.hasOptimalTrustArm_iff]
  refine ⟨rfl, rfl, k₀, hk₀T, ?_⟩
  rw [optReward_minimaxInstance2]
  change minimaxRewardMean2 k₀ Δ k₀ = 1 / 2 + 2 * Δ
  exact minimaxRewardMean2_self k₀ Δ

end TwoInstances

/-! ### Regret over pull counts, pigeonhole selection, and expected-regret bounds -/

section PullCountsAndRegret

variable {K : ℕ}

/-- Constant admissible policy that deterministically recommends arm `a` at every step. -/
def AdmissiblePolicy.const (a : Fin K) : AdmissiblePolicy K where
  choose _ _ := PMF.pure a
  measurable_choose _ _ := measurable_const

variable [NeZero K]

/-- `AdmissiblePolicy K` is inhabited whenever `[NeZero K]` (witnessed by constantly recommending
arm `0`). -/
instance instInhabitedAdmissiblePolicy : Inhabited (AdmissiblePolicy K) :=
  ⟨AdmissiblePolicy.const 0⟩

/-- The subtype `{E : TrustAwareBanditEnv K // E.HasOptimalTrustArm}` of environments satisfying
Assumption 1 is nonempty whenever `[NeZero K]`. -/
instance instNonemptySubtypeHasOptimalTrustArm :
    Nonempty {E : TrustAwareBanditEnv K // E.HasOptimalTrustArm} := by
  refine ⟨⟨(minimaxInstance1 (K := K) (Δ := 0) le_rfl (by norm_num) Finset.univ
    (fun _ ↦ PMF.pure 0)).bernoulliEnv, ?_⟩⟩
  have hin := inClass_minimaxInstance1 (K := K) (Δ := 0) le_rfl (by norm_num)
    (Finset.mem_univ (0 : Fin K)) (fun _ ↦ PMF.pure 0)
  simpa using ((TrustAwareMAB.inClass_iff _ _ _).mp hin).2.2

/-- For every own policy `π_own`, `{E : TrustAwareBanditEnv K // E.InClass Finset.univ π_own}` is
nonempty whenever `[NeZero K]`. -/
theorem nonempty_subtype_inClass_univ (π_own : ℕ → PMF (Fin K)) :
    Nonempty {E : TrustAwareBanditEnv K // E.InClass Finset.univ π_own} := by
  refine ⟨⟨(minimaxInstance1 (K := K) (Δ := 0) le_rfl (by norm_num) Finset.univ π_own).bernoulliEnv,
    ?_⟩⟩
  simpa using inClass_minimaxInstance1 (K := K) (Δ := 0) le_rfl (by norm_num)
    (Finset.mem_univ (0 : Fin K)) π_own

/-- Measurability of the cumulative trajectory regret along `trajAc H · ω`. -/
theorem measurable_trajRegret_trajAc (M : TrustAwareMAB K) (H : ℕ) :
    Measurable (fun ω : BanditHist K H ↦ trajRegret M (fun h ↦ trajAc H h ω) H) := by
  simp_rw [trajRegret_def]
  refine Finset.measurable_sum (Finset.Icc 1 H) fun h _ ↦ ?_
  exact (measurable_of_finite M.suboptGap).comp (measurable_trajAc H h)

/-- Cumulative trajectory regret is integrable under `banditTrajMeasure E pol H`. -/
theorem integrable_trajRegret_banditTrajMeasure (E : TrustAwareBanditEnv K)
    (pol : AdmissiblePolicy K) (H : ℕ) :
    Integrable (fun ω ↦ trajRegret E.toTrustAwareMAB (fun h ↦ trajAc H h ω) H)
      (banditTrajMeasure E pol H) := by
  refine Integrable.of_bound
    (measurable_trajRegret_trajAc E.toTrustAwareMAB H).aestronglyMeasurable H ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (trajRegret_nonneg E.toTrustAwareMAB _ H)]
  exact trajRegret_le_horizon E.toTrustAwareMAB _ H

/-- Expected cumulative regret `expectedRegret E pol H` is always nonnegative. -/
theorem expectedRegret_nonneg (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (H : ℕ) :
    0 ≤ expectedRegret E pol H := by
  rw [expectedRegret_def]
  exact integral_nonneg fun _ ↦ trajRegret_nonneg E.toTrustAwareMAB _ H

/-- Expected cumulative regret `expectedRegret E pol H` over horizon $H$ is at most $H$. -/
theorem expectedRegret_le_horizon (E : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K) (H : ℕ) :
    expectedRegret E pol H ≤ H := by
  rw [expectedRegret_def]
  calc ∫ ω, trajRegret E.toTrustAwareMAB (fun h ↦ trajAc H h ω) H ∂(banditTrajMeasure E pol H)
      ≤ ∫ _ω, (H : ℝ) ∂(banditTrajMeasure E pol H) :=
        integral_mono (integrable_trajRegret_banditTrajMeasure E pol H) (integrable_const _)
          fun _ ↦ trajRegret_le_horizon E.toTrustAwareMAB _ H
    _ = H := by simp

/-- For any policy `pol` and horizon `H`, `expectedRegret E.1 pol H` is bounded above by `H` across
all environments satisfying Assumption 1 (`HasOptimalTrustArm`). -/
theorem bddAbove_range_expectedRegret (pol : AdmissiblePolicy K) (H : ℕ) :
    BddAbove (Set.range fun E : {E : TrustAwareBanditEnv K // E.HasOptimalTrustArm} ↦
      expectedRegret E.1 pol H) :=
  ⟨H, by rintro _ ⟨E, rfl⟩; exact expectedRegret_le_horizon E.1 pol H⟩

/-- For any `T`, `π_own`, policy `pol`, and horizon `H`, `expectedRegret E.1 pol H` is bounded
above by `H` across `{E : TrustAwareBanditEnv K // E.InClass T π_own}`. -/
theorem bddAbove_range_expectedRegret_inClass (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K))
    (pol : AdmissiblePolicy K) (H : ℕ) :
    BddAbove (Set.range fun E : {E : TrustAwareBanditEnv K // E.InClass T π_own} ↦
      expectedRegret E.1 pol H) :=
  ⟨H, by rintro _ ⟨E, rfl⟩; exact expectedRegret_le_horizon E.1 pol H⟩

/-- The worst-case expected regret `⨆ E, expectedRegret E.1 pol H` over environments satisfying
Assumption 1 is bounded below by `0` across all admissible policies `pol`. -/
theorem bddBelow_range_iSup_expectedRegret (H : ℕ) :
    BddBelow (Set.range fun pol : AdmissiblePolicy K ↦
      ⨆ E : {E : TrustAwareBanditEnv K // E.HasOptimalTrustArm}, expectedRegret E.1 pol H) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨pol, rfl⟩
  obtain ⟨E₀⟩ := (inferInstance : Nonempty {E : TrustAwareBanditEnv K // E.HasOptimalTrustArm})
  exact (expectedRegret_nonneg E₀.1 pol H).trans
    (le_ciSup (bddAbove_range_expectedRegret pol H) E₀)

/-- For any own policy `π_own`, the worst-case expected regret over `InClass Finset.univ π_own` is
bounded below by `0` across all admissible policies `pol`. -/
theorem bddBelow_range_iSup_expectedRegret_inClass_univ (π_own : ℕ → PMF (Fin K)) (H : ℕ) :
    BddBelow (Set.range fun pol : AdmissiblePolicy K ↦
      ⨆ E : {E : TrustAwareBanditEnv K // E.InClass Finset.univ π_own},
        expectedRegret E.1 pol H) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨pol, rfl⟩
  obtain ⟨E₀⟩ := nonempty_subtype_inClass_univ (K := K) π_own
  exact (expectedRegret_nonneg E₀.1 pol H).trans
    (le_ciSup (bddAbove_range_expectedRegret_inClass Finset.univ π_own pol H) E₀)

/-- For any bandit instance $M$, the cumulative trajectory regret decomposes over arms as
$\mathsf{reg}_H = \sum_{k \in [K]} \Delta(k) N^{\mathsf{ac}}(k)$. -/
theorem trajRegret_eq_sum_suboptGap_mul_pullCount (M : TrustAwareMAB K) (a_ac : ℕ → Fin K)
    (H : ℕ) :
    trajRegret M a_ac H = ∑ k : Fin K, M.suboptGap k * pullCount a_ac H k := by
  simp_rw [pullCount_def, Finset.mul_sum]
  rw [Finset.sum_comm, trajRegret_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have h1 :
      (∑ x : Fin K, M.suboptGap x * if a_ac h = x then (1 : ℝ) else 0) =
        ∑ x : Fin K, if a_ac h = x then M.suboptGap x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [h1]
  simp

/-- In `minimaxInstance1`, cumulative trajectory regret equals
$\Delta (H - N^{\mathsf{ac}}(0))$. -/
theorem trajRegret_minimaxInstance1_eq {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) (a_ac : ℕ → Fin K) (H : ℕ) :
    trajRegret (minimaxInstance1 hΔ0 hΔ1 T π_own) a_ac H =
      Δ * ((H : ℝ) - pullCount a_ac H 0) := by
  rw [trajRegret_eq_sum_suboptGap_mul_pullCount]
  have hsum := sum_pullCount_eq_horizon a_ac H
  have hcongr :
      (∑ k : Fin K, (minimaxInstance1 hΔ0 hΔ1 T π_own).suboptGap k * pullCount a_ac H k) =
        (∑ k : Fin K, Δ * pullCount a_ac H k) - Δ * pullCount a_ac H 0 := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (0 : Fin K)),
      ← Finset.sum_erase_add Finset.univ (fun k ↦ Δ * pullCount a_ac H k)
        (Finset.mem_univ (0 : Fin K))]
    have herase :
        (∑ k ∈ Finset.univ.erase (0 : Fin K),
            (minimaxInstance1 hΔ0 hΔ1 T π_own).suboptGap k * pullCount a_ac H k) =
          ∑ k ∈ Finset.univ.erase (0 : Fin K), Δ * pullCount a_ac H k :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hne : k ≠ 0 := Finset.ne_of_mem_erase hk
        rw [suboptGap_minimaxInstance1]
        simp [hne]
    rw [herase, suboptGap_minimaxInstance1]
    simp only [↓reduceIte, zero_mul]
    ring
  rw [hcongr, ← Finset.mul_sum, hsum]
  ring

/-- In `minimaxInstance2 k₀` with $k_0 \ne 0$, cumulative trajectory regret is at least
$\Delta (H - N^{\mathsf{ac}}(k_0)) \ge \Delta \cdot N^{\mathsf{ac}}(0)$. -/
theorem mul_pullCount_zero_le_trajRegret_minimaxInstance2 {k₀ : Fin K} (hk₀ : k₀ ≠ 0)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8) (T : Finset (Fin K))
    (π_own : ℕ → PMF (Fin K)) (a_ac : ℕ → Fin K) (H : ℕ) :
    Δ * pullCount a_ac H 0 ≤ trajRegret (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own) a_ac H := by
  rw [trajRegret_eq_sum_suboptGap_mul_pullCount]
  have hle_term :
      Δ * pullCount a_ac H 0 ≤
        (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).suboptGap 0 * pullCount a_ac H 0 :=
    mul_le_mul_of_nonneg_right
      (le_suboptGap_minimaxInstance2_of_ne hΔ0 hΔ1 T π_own hk₀.symm)
      (pullCount_nonneg a_ac H 0)
  exact hle_term.trans
    (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg ((minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).suboptGap_nonneg k)
        (pullCount_nonneg a_ac H k))
      (Finset.mem_univ (0 : Fin K)))

/-- **Pigeonhole principle for expected pull counts (`proof-minimax-lb.tex:13`)**: for $K \ge 2$ and
any vector $N : \mathrm{Fin}\,K \to \mathbb{R}$ with $\sum_{k \ne 0} N(k) \le H$, there exists an
arm $k_0 \ne 0$ such that $N(k_0) \le H / (K - 1)$. -/
theorem exists_ne_zero_pullCount_le (hK : 2 ≤ K) {N : Fin K → ℝ} {H : ℝ}
    (hsum : ∑ k ∈ Finset.univ.erase (0 : Fin K), N k ≤ H) :
    ∃ k₀ : Fin K, k₀ ≠ 0 ∧ N k₀ ≤ H / ((K : ℝ) - 1) := by
  let S : Finset (Fin K) := Finset.univ.erase 0
  have hScard : S.card = K - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin K)), Fintype.card_fin]
  have hSnonempty : S.Nonempty := by
    rw [← Finset.card_pos, hScard]
    omega
  obtain ⟨k₀, hk₀S, hk₀_min⟩ := S.exists_min_image N hSnonempty
  refine ⟨k₀, Finset.ne_of_mem_erase hk₀S, ?_⟩
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have hK_real : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  rw [le_div_iff₀ hK1_pos]
  have hcard_real : (S.card : ℝ) = (K : ℝ) - 1 := by
    rw [hScard, Nat.cast_sub (by omega), Nat.cast_one]
  calc N k₀ * ((K : ℝ) - 1)
      = ∑ _k ∈ S, N k₀ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_real, mul_comm]
    _ ≤ ∑ k ∈ S, N k := Finset.sum_le_sum fun k hk ↦ hk₀_min k hk
    _ ≤ H := hsum

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  suffices h : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ from h.2
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp⟩
    simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    refine ⟨ha_int.add hs_int, ?_⟩
    rw [integral_add ha_int hs_int, hs_eq]

/-- **Measure-theoretic pigeonhole lemma for expected pull counts (`proof-minimax-lb.tex:13`)**: for
$K \ge 2$, any probability space $(\Omega, P^{(1)})$, and any measurable executed arm sequence
$a^{\mathsf{ac}} : \mathbb{N} \to \Omega \to \mathrm{Fin}\,K$, there exists an arm $k_0 \ne 0$ such
that $\mathbb{E}^{(1)}[\mathrm{pullCount}(a^{\mathsf{ac}}(\omega), H, k_0)] \le H / (K - 1)$. -/
theorem exists_ne_zero_integral_pullCount_le {Ω : Type*} [MeasurableSpace Ω]
    (hK : 2 ≤ K) (P₁ : Measure Ω) [IsProbabilityMeasure P₁]
    {a_ac : ℕ → Ω → Fin K} (ha : ∀ h, Measurable (a_ac h)) (H : ℕ) :
    ∃ k₀ : Fin K, k₀ ≠ 0 ∧
      (∫ ω, pullCount (fun h ↦ a_ac h ω) H k₀ ∂P₁) ≤ (H : ℝ) / ((K : ℝ) - 1) := by
  have hint : ∀ k : Fin K, Integrable (fun ω ↦ pullCount (fun h ↦ a_ac h ω) H k) P₁ := fun k ↦ by
    have hmeas : Measurable (fun ω ↦ pullCount (fun h ↦ a_ac h ω) H k) := by
      simp_rw [pullCount_def]
      refine Finset.measurable_sum (Finset.Icc 1 H) fun h _ ↦ ?_
      exact Measurable.ite (measurableSet_eq_fun (ha h) measurable_const)
        measurable_const measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable H ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (pullCount_nonneg _ H k)]
    exact pullCount_le_horizon _ H k
  refine exists_ne_zero_pullCount_le hK (N := fun k ↦ ∫ ω, pullCount (fun h ↦ a_ac h ω) H k ∂P₁) ?_
  calc ∑ k ∈ Finset.univ.erase (0 : Fin K), ∫ ω, pullCount (fun h ↦ a_ac h ω) H k ∂P₁
      ≤ ∑ k : Fin K, ∫ ω, pullCount (fun h ↦ a_ac h ω) H k ∂P₁ :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦
          integral_nonneg fun ω ↦ pullCount_nonneg _ H k
    _ = ∫ ω, (∑ k : Fin K, pullCount (fun h ↦ a_ac h ω) H k) ∂P₁ :=
        (integral_finset_sum_real P₁ Finset.univ fun k _ ↦ hint k).symm
    _ = ∫ _ω, (H : ℝ) ∂P₁ := by
        simp_rw [sum_pullCount_eq_horizon]
    _ = H := by simp

end PullCountsAndRegret

/-! ### Divergence decomposition and data-processing KL upper bounds (`proof-minimax-lb.tex`) -/

section DivergenceDecomposition

/-- Reduced single-step realization $(a^{\mathsf{pm}}_h, a^{\mathsf{ac}}_h, R_h(a^{\mathsf{ac}}_h),
\chi_h)$ recorded in $\widetilde{\mathcal{D}}$ after dropping the unobservable own-policy arm
$a^{\mathsf{own}}_h$ (`proof-minimax-lb.tex:10`). -/
abbrev ReducedStep (K : ℕ) : Type :=
  Fin K × Fin K × ℝ × Bool

/-- Space of $H$-step reduced trajectories $\widetilde{\mathcal{D}}$ (`proof-minimax-lb.tex:10`). -/
abbrev ReducedHist (K H : ℕ) : Type :=
  Fin H → ReducedStep K

/-- Single-step projection from a full step `BanditStep K` to `ReducedStep K` dropping
$a^{\mathsf{own}}_h$. -/
def reducedStepProj {K : ℕ} (x : BanditStep K) : ReducedStep K :=
  (stepPm x, stepAc x, stepReward x, stepChi x)

/-- Reduced trajectory projection $\mathcal{D} \mapsto \widetilde{\mathcal{D}} =
(a^{\mathsf{pm}}_h, a^{\mathsf{ac}}_h, R_h(a^{\mathsf{ac}}_h), \chi_h)_{h \in [H]}$
(`proof-minimax-lb.tex:10`). -/
def reducedTrajProj {K H : ℕ} (ω : BanditHist K H) : ReducedHist K H :=
  fun i ↦ reducedStepProj (ω i)

/-- Evaluation of `reducedStepProj`. -/
@[simp, grind =]
theorem reducedStepProj_apply {K : ℕ} (x : BanditStep K) :
    reducedStepProj x = (stepPm x, stepAc x, stepReward x, stepChi x) := by rfl

/-- Coordinatewise evaluation of `reducedTrajProj`. -/
@[simp, grind =]
theorem reducedTrajProj_apply {K H : ℕ} (ω : BanditHist K H) (i : Fin H) :
    reducedTrajProj ω i = reducedStepProj (ω i) := by rfl

/-- Measurability of `reducedStepProj`. -/
theorem measurable_reducedStepProj {K : ℕ} : Measurable (reducedStepProj (K := K)) := by
  have heq : (reducedStepProj (K := K)) =
      fun x ↦ (stepPm x, stepAc x, stepReward x, stepChi x) := funext fun _ ↦ rfl
  rw [heq]
  exact measurable_stepPm.prodMk
    (measurable_stepAc.prodMk (measurable_stepReward.prodMk measurable_stepChi))

/-- Measurability of `reducedTrajProj`. -/
theorem measurable_reducedTrajProj {K : ℕ} (H : ℕ) :
    Measurable (reducedTrajProj (K := K) (H := H)) := by
  have heq : (reducedTrajProj (K := K) (H := H)) = fun ω i ↦ reducedStepProj (ω i) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact Measurable.of_eval fun i ↦ measurable_reducedStepProj.comp (measurable_pi_apply i)

variable {K : ℕ} [NeZero K]

/-- 1-indexed executed arm $a^{\mathsf{ac}}_h$ extracted from a reduced trajectory
`ω : ReducedHist K H` (defaults to `0` outside `[1, H]`). -/
def reducedTrajAc (H h : ℕ) (ω : ReducedHist K H) : Fin K :=
  if hh : 1 ≤ h ∧ h ≤ H then (ω ⟨h - 1, by omega⟩).2.1 else 0

/-- Measurability of `reducedTrajAc H h`. -/
theorem measurable_reducedTrajAc (H h : ℕ) : Measurable (reducedTrajAc (K := K) H h) := by
  have heq : (reducedTrajAc (K := K) H h) =
      fun ω ↦ if hh : 1 ≤ h ∧ h ≤ H then (ω ⟨h - 1, by omega⟩).2.1 else 0 :=
    funext fun _ ↦ rfl
  rw [heq]
  split_ifs
  · exact (measurable_fst.comp measurable_snd).comp (measurable_pi_apply _)
  · exact measurable_const

/-- Extracting the executed arm at step `h` from `reducedTrajProj ω` recovers `trajAc H h ω`. -/
@[simp, grind =]
theorem reducedTrajAc_reducedTrajProj (H h : ℕ) (ω : BanditHist K H) :
    reducedTrajAc H h (reducedTrajProj ω) = trajAc H h ω := by
  unfold reducedTrajAc
  by_cases hh : 1 ≤ h ∧ h ≤ H
  · simp [hh, (trajAc_eq_stepAc hh ω).symm]
  · simp [hh, trajAc_def, trajChi_def, trajPm_def, trajOwn_def]

/-- Bernoulli reward parameter of arm $k$ in `minimaxInstance1` as an element of `unitInterval`. -/
def minimaxBernParam1 {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8) (k : Fin K) :
    unitInterval :=
  ⟨minimaxRewardMean1 Δ k, minimaxRewardMean1_mem_Icc hΔ0 hΔ1 k⟩

/-- Bernoulli reward parameter of arm $k$ in `minimaxInstance2 k₀` as an element of
`unitInterval`. -/
def minimaxBernParam2 (k₀ : Fin K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (k : Fin K) : unitInterval :=
  ⟨minimaxRewardMean2 k₀ Δ k, minimaxRewardMean2_mem_Icc k₀ hΔ0 hΔ1 k⟩

/-- Coercion of `minimaxBernParam1` to `ℝ`. -/
@[simp, grind =]
theorem coe_minimaxBernParam1 {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8) (k : Fin K) :
    ((minimaxBernParam1 hΔ0 hΔ1 k : unitInterval) : ℝ) = minimaxRewardMean1 Δ k := by rfl

/-- Coercion of `minimaxBernParam2` to `ℝ`. -/
@[simp, grind =]
theorem coe_minimaxBernParam2 (k₀ : Fin K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8) (k : Fin K) :
    ((minimaxBernParam2 k₀ hΔ0 hΔ1 k : unitInterval) : ℝ) = minimaxRewardMean2 k₀ Δ k := by rfl

/-- For every arm $k \ne k_0$, the Bernoulli parameters in `minimaxInstance1` and
`minimaxInstance2 k₀` coincide, so their binary KL divergence vanishes
(`proof-minimax-lb.tex:30`). -/
theorem binaryKL_minimaxBernParam_of_ne {k₀ k : Fin K} {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (hk : k ≠ k₀) :
    InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
      (minimaxBernParam2 k₀ hΔ0 hΔ1 k) = 0 := by
  have heq : minimaxBernParam1 hΔ0 hΔ1 k = minimaxBernParam2 k₀ hΔ0 hΔ1 k :=
    Subtype.ext (minimaxRewardMean2_eq_minimaxRewardMean1_of_ne Δ hk).symm
  rw [heq, InformationTheory.binaryKL_self]

/-- For `0 ≤ Δ ≤ 1 / 8`, the binary KL divergence between `minimaxBernParam1` and
`minimaxBernParam2` is finite for every arm `k`. -/
theorem binaryKL_minimaxBernParam_ne_top (k₀ : Fin K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (k : Fin K) :
    InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
      (minimaxBernParam2 k₀ hΔ0 hΔ1 k) ≠ ∞ := by
  have hb : |((minimaxBernParam2 k₀ hΔ0 hΔ1 k : unitInterval) : ℝ) - 1 / 2| ≤ 1 / 4 := by
    rw [coe_minimaxBernParam2, minimaxRewardMean2_def]
    split_ifs
    · rw [show (1 / 2 + 2 * Δ) - 1 / 2 = 2 * Δ by ring, abs_of_nonneg (by linarith)]
      linarith
    · rw [show (1 / 2 + Δ) - 1 / 2 = Δ by ring, abs_of_nonneg hΔ0]
      linarith
    · norm_num
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (binaryKL_le_ofReal_eight_mul_sq_sub _ _ hb)

/-- At the perturbed arm $k_0 \ne 0$, the binary KL divergence between `minimaxInstance1`
($\mathsf{Bern}(1 / 2)$) and `minimaxInstance2 k₀` ($\mathsf{Bern}(1 / 2 + 2\Delta)$) is at most
$32 \Delta^2$ (`proof-minimax-lb.tex:31–33`, via Lemma 2 Eq. (54)). -/
theorem toReal_binaryKL_minimaxBernParam_self_le {k₀ : Fin K} (hk₀ : k₀ ≠ 0)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8) :
    (InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k₀)
      (minimaxBernParam2 k₀ hΔ0 hΔ1 k₀)).toReal ≤ 32 * Δ ^ 2 := by
  have hb : |((minimaxBernParam2 k₀ hΔ0 hΔ1 k₀ : unitInterval) : ℝ) - 1 / 2| ≤ 1 / 4 := by
    rw [coe_minimaxBernParam2, minimaxRewardMean2_self]
    have hsub : (1 / 2 + 2 * Δ) - 1 / 2 = 2 * Δ := by ring
    rw [hsub, abs_of_nonneg (by linarith)]
    linarith
  have hkl := toReal_binaryKL_le_eight_mul_sq_sub
    (minimaxBernParam1 hΔ0 hΔ1 k₀) (minimaxBernParam2 k₀ hΔ0 hΔ1 k₀) hb
  have hdiff :
      ((minimaxBernParam1 hΔ0 hΔ1 k₀ : unitInterval) : ℝ) -
        ((minimaxBernParam2 k₀ hΔ0 hΔ1 k₀ : unitInterval) : ℝ) = -2 * Δ := by
    rw [coe_minimaxBernParam1, coe_minimaxBernParam2,
      minimaxRewardMean1_of_ne_zero Δ hk₀, minimaxRewardMean2_self]
    ring
  rw [hdiff] at hkl
  linarith [show 8 * (-2 * Δ) ^ 2 = 32 * Δ ^ 2 by ring]

/-- **Divergence decomposition KL upper bound (`proof-minimax-lb.tex:27–49`)**:
if the expected pull count of arm $k_0 \ne 0$ under Instance 1 satisfies
$N(k_0) \le H / (K - 1)$, then
$\sum_{k=1}^K N(k)\,\mathsf{KL}(\mathsf{Bern}(r^{(1)}(k)) \parallel \mathsf{Bern}(r^{(2)}(k))) \le
\frac{32 H \Delta^2}{K - 1}$. -/
theorem minimax_kl_decomp_le (hK : 2 ≤ K) {k₀ : Fin K} (hk₀ : k₀ ≠ 0)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8) {N : Fin K → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hNk₀ : N k₀ ≤ H / ((K : ℝ) - 1)) :
    (∑ k : Fin K,
      N k * (InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
        (minimaxBernParam2 k₀ hΔ0 hΔ1 k)).toReal) ≤
      32 * H * Δ ^ 2 / ((K : ℝ) - 1) := by
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k₀)]
  have herase :
      (∑ k ∈ Finset.univ.erase k₀,
        N k * (InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
          (minimaxBernParam2 k₀ hΔ0 hΔ1 k)).toReal) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [binaryKL_minimaxBernParam_of_ne hΔ0 hΔ1 (Finset.ne_of_mem_erase hk),
      ENNReal.toReal_zero, mul_zero]
  rw [herase, zero_add]
  have hkl := toReal_binaryKL_minimaxBernParam_self_le hk₀ hΔ0 hΔ1
  have hkl_nn : 0 ≤ (InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k₀)
      (minimaxBernParam2 k₀ hΔ0 hΔ1 k₀)).toReal := ENNReal.toReal_nonneg
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  calc N k₀ * (InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k₀)
          (minimaxBernParam2 k₀ hΔ0 hΔ1 k₀)).toReal
      ≤ (H / ((K : ℝ) - 1)) * (32 * Δ ^ 2) :=
        mul_le_mul hNk₀ hkl hkl_nn (div_nonneg hH hK1_pos.le)
    _ = 32 * H * Δ ^ 2 / ((K : ℝ) - 1) := by ring

/-- **Canonical trajectory KL divergence upper bound (Eq. (55), `proof-minimax-lb.tex:27–49`)**:
for `E₁ := (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv` and
`E₂ := (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).bernoulliEnv` with $k_0 \ne 0$ satisfying
$\mathbb{E}^{(1)}[N^{\mathsf{ac}}_{H+1}(k_0)] \le H / (K - 1)$,
$$\mathsf{KL}(\mathbb{P}^{(1)}_H \parallel \mathbb{P}^{(2)}_H) \le
\mathrm{ENNReal.ofReal}\left(\frac{32 H \Delta^2}{K - 1}\right).$$ -/
theorem klDiv_banditTrajMeasure_minimax_le (hK : 2 ≤ K) {k₀ : Fin K} (hk₀ : k₀ ≠ 0)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) (pol : AdmissiblePolicy K) (H : ℕ)
    (hNk₀ : (∫ ω, pullCount (fun h ↦ trajAc H h ω) H k₀
      ∂(banditTrajMeasure (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv pol H)) ≤
      (H : ℝ) / ((K : ℝ) - 1)) :
    InformationTheory.klDiv
        (banditTrajMeasure (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv pol H)
        (banditTrajMeasure (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).bernoulliEnv pol H) ≤
      ENNReal.ofReal (32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1)) := by
  let M₁ := minimaxInstance1 hΔ0 hΔ1 T π_own
  let M₂ := minimaxInstance2 k₀ hΔ0 hΔ1 T π_own
  let E₁ := M₁.bernoulliEnv
  let E₂ := M₂.bernoulliEnv
  let N : Fin K → ℝ := fun k ↦
    ∫ ω, pullCount (fun h ↦ trajAc H h ω) H k ∂(banditTrajMeasure E₁ pol H)
  have hN_nn : ∀ k : Fin K, 0 ≤ N k :=
    fun k ↦ integral_nonneg fun _ ↦ pullCount_nonneg _ H k
  have hT : E₁.trustSet = E₂.trustSet := by
    simp [E₁, E₂, M₁, M₂, minimaxInstance1, minimaxInstance2]
  have hown : E₁.ownPolicy = E₂.ownPolicy := by
    simp [E₁, E₂, M₁, M₂, minimaxInstance1, minimaxInstance2]
  have hdecomp :
      InformationTheory.klDiv (banditTrajMeasure E₁ pol H) (banditTrajMeasure E₂ pol H) ≤
        ENNReal.ofReal (∑ k : Fin K,
          N k * (InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
            (minimaxBernParam2 k₀ hΔ0 hΔ1 k)).toReal) := by
    rw [klDiv_banditTrajMeasure_eq E₁ E₂ hT hown pol H,
      ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (hN_nn k) ENNReal.toReal_nonneg)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hbern : InformationTheory.klDiv (E₁.rewardLaw k) (E₂.rewardLaw k) ≤
        InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
          (minimaxBernParam2 k₀ hΔ0 hΔ1 k) :=
      klDiv_bernoulliEnv_le M₁ M₂ k
    have hfin := binaryKL_minimaxBernParam_ne_top k₀ hΔ0 hΔ1 k
    calc ENNReal.ofReal (N k) * InformationTheory.klDiv (E₁.rewardLaw k) (E₂.rewardLaw k)
        ≤ ENNReal.ofReal (N k) *
            InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
              (minimaxBernParam2 k₀ hΔ0 hΔ1 k) := by
          gcongr
      _ = ENNReal.ofReal (N k) *
            ENNReal.ofReal ((InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
              (minimaxBernParam2 k₀ hΔ0 hΔ1 k)).toReal) := by
          rw [ENNReal.ofReal_toReal hfin]
      _ = ENNReal.ofReal (N k * (InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
            (minimaxBernParam2 k₀ hΔ0 hΔ1 k)).toReal) :=
          (ENNReal.ofReal_mul (hN_nn k)).symm
  exact hdecomp.trans
    (ENNReal.ofReal_le_ofReal (minimax_kl_decomp_le hK hk₀ hΔ0 hΔ1 (Nat.cast_nonneg H) hNk₀))

/-- **Data-processing KL contraction (`proof-minimax-lb.tex:50–53`)**: if the full-history laws
$\mathbb{P}^{(1)}, \mathbb{P}^{(2)}$ satisfy the divergence decomposition bound
$\mathsf{KL}(\mathbb{P}^{(1)} \parallel \mathbb{P}^{(2)}) \le \sum_{k=1}^K N(k)\,
\mathsf{KL}(\mathsf{Bern}(r^{(1)}(k)) \parallel \mathsf{Bern}(r^{(2)}(k)))$ with
$N(k_0) \le H / (K - 1)$, then for any measurable observation projection
$f : \mathcal{D} \to \widetilde{\mathcal{D}}$, the pushforward laws
$\widetilde{\mathbb{P}}^{(i)} = \mathbb{P}^{(i)}.\mathrm{map}\,f$ satisfy
$\mathsf{KL}(\widetilde{\mathbb{P}}^{(1)} \parallel \widetilde{\mathbb{P}}^{(2)}) \le
\mathrm{ENNReal.ofReal}\left(\frac{32 H \Delta^2}{K - 1}\right)$. -/
theorem klDiv_map_le_of_kl_decomp {𝒟 𝒟' : Type*} [MeasurableSpace 𝒟] [MeasurableSpace 𝒟']
    (hK : 2 ≤ K) {k₀ : Fin K} (hk₀ : k₀ ≠ 0) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    {P₁ P₂ : Measure 𝒟} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {f : 𝒟 → 𝒟'} (hf : Measurable f)
    {N : Fin K → ℝ} {H : ℝ} (hH : 0 ≤ H) (hNk₀ : N k₀ ≤ H / ((K : ℝ) - 1))
    (hdecomp : InformationTheory.klDiv P₁ P₂ ≤
      ENNReal.ofReal (∑ k : Fin K,
        N k * (InformationTheory.binaryKL (minimaxBernParam1 hΔ0 hΔ1 k)
          (minimaxBernParam2 k₀ hΔ0 hΔ1 k)).toReal)) :
    InformationTheory.klDiv (P₁.map f) (P₂.map f) ≤
      ENNReal.ofReal (32 * H * Δ ^ 2 / ((K : ℝ) - 1)) :=
  (InformationTheory.klDiv_map_le P₁ P₂ hf).trans
    (hdecomp.trans (ENNReal.ofReal_le_ofReal (minimax_kl_decomp_le hK hk₀ hΔ0 hΔ1 hH hNk₀)))

/-- Data-processing inequality under `reducedTrajProj` (`proof-minimax-lb.tex:50–52`):
$\mathsf{KL}(\widetilde{\mathbb{P}}^{(1)}_H \parallel \widetilde{\mathbb{P}}^{(2)}_H) \le
\mathsf{KL}(\mathbb{P}^{(1)}_H \parallel \mathbb{P}^{(2)}_H)$. -/
theorem klDiv_map_reducedTrajProj_le (E₁ E₂ : TrustAwareBanditEnv K) (pol : AdmissiblePolicy K)
    (H : ℕ) :
    InformationTheory.klDiv ((banditTrajMeasure E₁ pol H).map reducedTrajProj)
        ((banditTrajMeasure E₂ pol H).map reducedTrajProj) ≤
      InformationTheory.klDiv (banditTrajMeasure E₁ pol H) (banditTrajMeasure E₂ pol H) :=
  InformationTheory.klDiv_map_le _ _ (measurable_reducedTrajProj H)

/-- **Data-processing KL bound on reduced trajectories $\widetilde{\mathcal{D}}$ (Eq. (56),
`proof-minimax-lb.tex:50–53`)**: for `E₁ := (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv` and
`E₂ := (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).bernoulliEnv` with $k_0 \ne 0$ satisfying
$\mathbb{E}^{(1)}[N^{\mathsf{ac}}_{H+1}(k_0)] \le H / (K - 1)$,
$$\mathsf{KL}(\widetilde{\mathbb{P}}^{(1)}_H \parallel \widetilde{\mathbb{P}}^{(2)}_H) \le
\mathsf{KL}(\mathbb{P}^{(1)}_H \parallel \mathbb{P}^{(2)}_H) \le
\mathrm{ENNReal.ofReal}\left(\frac{32 H \Delta^2}{K - 1}\right).$$ -/
theorem klDiv_map_reducedTrajProj_minimax_le (hK : 2 ≤ K) {k₀ : Fin K} (hk₀ : k₀ ≠ 0)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) (pol : AdmissiblePolicy K) (H : ℕ)
    (hNk₀ : (∫ ω, pullCount (fun h ↦ trajAc H h ω) H k₀
      ∂(banditTrajMeasure (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv pol H)) ≤
      (H : ℝ) / ((K : ℝ) - 1)) :
    InformationTheory.klDiv
        ((banditTrajMeasure (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv pol H).map
          reducedTrajProj)
        ((banditTrajMeasure (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).bernoulliEnv pol H).map
          reducedTrajProj) ≤
      InformationTheory.klDiv
        (banditTrajMeasure (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv pol H)
        (banditTrajMeasure (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).bernoulliEnv pol H) ∧
      InformationTheory.klDiv
          ((banditTrajMeasure (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv pol H).map
            reducedTrajProj)
          ((banditTrajMeasure (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).bernoulliEnv pol H).map
            reducedTrajProj) ≤
        ENNReal.ofReal (32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1)) := by
  have hdp := klDiv_map_reducedTrajProj_le
    (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv
    (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).bernoulliEnv pol H
  exact ⟨hdp, hdp.trans (klDiv_banditTrajMeasure_minimax_le hK hk₀ hΔ0 hΔ1 T π_own pol H hNk₀)⟩

end DivergenceDecomposition

/-! ### Le Cam / Bretagnolle–Huber reduction and Theorem 3 -/

section MinimaxTheorem

variable {K : ℕ}

/-- Explicit universal positive constant $c = \frac{\exp(-1 / 2)}{64\sqrt{2}} > 0$ for the minimax
regret lower bound in Theorem 3 (`\label{thm:lower-bound}`, `MAB-ub.tex:121`). -/
def minimaxLowerBoundConst : ℝ :=
  Real.exp (-(1 / 2 : ℝ)) / (64 * √2)

/-- Definitional unfolding of `minimaxLowerBoundConst`. -/
theorem minimaxLowerBoundConst_def :
    minimaxLowerBoundConst = Real.exp (-(1 / 2 : ℝ)) / (64 * √2) := by rfl

/-- The minimax lower bound constant `minimaxLowerBoundConst` is strictly positive. -/
theorem minimaxLowerBoundConst_pos : 0 < minimaxLowerBoundConst := by
  rw [minimaxLowerBoundConst_def]
  positivity

/-- Perturbation parameter $\Delta(K, H) \coloneqq \frac{1}{8}\sqrt{\frac{K - 1}{H}}$ used in the
proof of Theorem 3 (`proof-minimax-lb.tex:46`). -/
def minimaxDelta (K H : ℕ) : ℝ :=
  (1 / 8 : ℝ) * √(((K : ℝ) - 1) / (H : ℝ))

/-- Definitional unfolding of `minimaxDelta`. -/
theorem minimaxDelta_def (K H : ℕ) :
    minimaxDelta K H = (1 / 8 : ℝ) * √(((K : ℝ) - 1) / (H : ℝ)) := by rfl

/-- For $K \ge 2$ and $H \ge K - 1$, $0 \le \mathrm{minimaxDelta}(K, H) \le 1 / 8$. -/
theorem minimaxDelta_mem_Icc (hK : 2 ≤ K) {H : ℕ} (hH : K - 1 ≤ H) :
    minimaxDelta K H ∈ Set.Icc (0 : ℝ) (1 / 8) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  have hH_ge : (K : ℝ) - 1 ≤ H := by
    have hcast : ((K - 1 : ℕ) : ℝ) ≤ H := Nat.cast_le.mpr hH
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hH_pos : (0 : ℝ) < H := by linarith
  refine ⟨by rw [minimaxDelta_def]; positivity, ?_⟩
  rw [minimaxDelta_def]
  have hdiv_le : ((K : ℝ) - 1) / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr hH_ge
  have hsqrt_le : √(((K : ℝ) - 1) / (H : ℝ)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hdiv_le
  linarith

/-- All-horizon perturbation parameter
$\Delta_{\min}(K, H) \coloneqq \frac{1}{8} \min\left(1, \sqrt{\frac{K - 1}{H}}\right) \in [0, 1/8]$,
extending Theorem 3 across all horizons $H \ge 1$ with lower bound
$\mathrm{minimaxLowerBoundConst} \cdot \min((H : \mathbb{R}), \sqrt{K H})$. -/
def minimaxDeltaClamped (K H : ℕ) : ℝ :=
  (1 / 8 : ℝ) * min 1 (√(((K : ℝ) - 1) / (H : ℝ)))

/-- Definitional unfolding of `minimaxDeltaClamped`. -/
theorem minimaxDeltaClamped_def (K H : ℕ) :
    minimaxDeltaClamped K H = (1 / 8 : ℝ) * min 1 (√(((K : ℝ) - 1) / (H : ℝ))) := by rfl

/-- For all $K, H : \mathbb{N}$, $\mathrm{minimaxDeltaClamped}(K, H) \in [0, 1 / 8]$. -/
theorem minimaxDeltaClamped_mem_Icc (K H : ℕ) :
    minimaxDeltaClamped K H ∈ Set.Icc (0 : ℝ) (1 / 8) := by
  unfold minimaxDeltaClamped
  have hmin_nn : 0 ≤ min (1 : ℝ) (√(((K : ℝ) - 1) / (H : ℝ))) :=
    le_min (by norm_num) (Real.sqrt_nonneg _)
  have hmin_le : min (1 : ℝ) (√(((K : ℝ) - 1) / (H : ℝ))) ≤ 1 := min_le_left _ _
  refine ⟨by positivity, ?_⟩
  exact (mul_le_mul_of_nonneg_left hmin_le (by norm_num)).trans_eq (mul_one _)

variable [NeZero K]

/-- **Le Cam / Bretagnolle–Huber two-point regret reduction (`proof-minimax-lb.tex:54–57`)**:
for any $K \ge 2$, $k_0 \ne 0$, $0 \le \Delta \le 1 / 8$, horizon $H$, and any pair of probability
measures $\widetilde{\mathbb{P}}^{(1)}, \widetilde{\mathbb{P}}^{(2)}$ on $(\Omega, \mathcal{F})$
with measurable executed arm trajectory
$a^{\mathsf{ac}} : \mathbb{N} \to \Omega \to \mathrm{Fin}\,K$ satisfying
$\mathsf{KL}(\widetilde{\mathbb{P}}^{(1)} \parallel \widetilde{\mathbb{P}}^{(2)}) \le
\mathrm{ENNReal.ofReal}\left(\frac{32 H \Delta^2}{K - 1}\right)$,
$$\max_{i \in \{1, 2\}} \mathbb{E}^{(i)}[\mathsf{reg}_H] \ge
\frac{H \Delta}{8} \exp\left(-\frac{32 H \Delta^2}{K - 1}\right).$$ -/
theorem minimax_two_point_regret_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (hK : 2 ≤ K) {k₀ : Fin K} (hk₀ : k₀ ≠ 0) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) (H : ℕ)
    (P₁ P₂ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a_ac : ℕ → Ω → Fin K} (ha : ∀ h, Measurable (a_ac h))
    (hkl : InformationTheory.klDiv P₁ P₂ ≤
      ENNReal.ofReal (32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1))) :
    (H : ℝ) * Δ / 8 * Real.exp (-(32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1))) ≤
      max (∫ ω, trajRegret (minimaxInstance1 hΔ0 hΔ1 T π_own) (fun h ↦ a_ac h ω) H ∂P₁)
        (∫ ω, trajRegret (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own) (fun h ↦ a_ac h ω) H ∂P₂) := by
  let M₁ := minimaxInstance1 hΔ0 hΔ1 T π_own
  let M₂ := minimaxInstance2 k₀ hΔ0 hΔ1 T π_own
  let N₀ : Ω → ℝ := fun ω ↦ pullCount (fun h ↦ a_ac h ω) H 0
  have hN₀_meas : Measurable N₀ := by
    simp_rw [N₀, pullCount_def]
    refine Finset.measurable_sum (Finset.Icc 1 H) fun h _ ↦ ?_
    exact Measurable.ite (measurableSet_eq_fun (ha h) measurable_const)
      measurable_const measurable_const
  let E : Set Ω := {ω | (H : ℝ) / 2 < N₀ ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hN₀_meas
  have hreg_meas : ∀ M : TrustAwareMAB K,
      Measurable (fun ω ↦ trajRegret M (fun h ↦ a_ac h ω) H) := fun M ↦ by
    simp_rw [trajRegret_def]
    refine Finset.measurable_sum (Finset.Icc 1 H) fun h _ ↦ ?_
    exact (measurable_of_finite M.suboptGap).comp (ha h)
  have hreg_int : ∀ (M : TrustAwareMAB K) (P : Measure Ω) [IsProbabilityMeasure P],
      Integrable (fun ω ↦ trajRegret M (fun h ↦ a_ac h ω) H) P := fun M P _ ↦ by
    refine Integrable.of_bound (hreg_meas M).aestronglyMeasurable H ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (trajRegret_nonneg M _ H)]
    exact trajRegret_le_horizon M _ H
  have hP₁_lb : (H : ℝ) * Δ / 2 * P₁.real Eᶜ ≤
      ∫ ω, trajRegret M₁ (fun h ↦ a_ac h ω) H ∂P₁ := by
    have hpt : ∀ ω : Ω,
        Eᶜ.indicator (fun _ ↦ (H : ℝ) * Δ / 2) ω ≤
          trajRegret M₁ (fun h ↦ a_ac h ω) H := fun ω ↦ by
      by_cases hω : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem hω, trajRegret_minimaxInstance1_eq]
        have hle : N₀ ω ≤ (H : ℝ) / 2 := not_lt.mp hω
        nlinarith
      · rw [Set.indicator_of_notMem hω]
        exact trajRegret_nonneg M₁ _ H
    have hint_ind : Integrable (Eᶜ.indicator (fun _ : Ω ↦ (H : ℝ) * Δ / 2)) P₁ :=
      (integrable_const _).indicator hE_meas.compl
    have hmono := integral_mono hint_ind (hreg_int M₁ P₁) hpt
    rw [integral_indicator hE_meas.compl, setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hP₂_lb : (H : ℝ) * Δ / 2 * P₂.real E ≤
      ∫ ω, trajRegret M₂ (fun h ↦ a_ac h ω) H ∂P₂ := by
    have hpt : ∀ ω : Ω,
        E.indicator (fun _ ↦ (H : ℝ) * Δ / 2) ω ≤
          trajRegret M₂ (fun h ↦ a_ac h ω) H := fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        have hgt : (H : ℝ) / 2 ≤ N₀ ω := (show (H : ℝ) / 2 < N₀ ω from hω).le
        have hle2 := mul_pullCount_zero_le_trajRegret_minimaxInstance2 hk₀ hΔ0 hΔ1 T π_own
          (fun h ↦ a_ac h ω) H
        change Δ * N₀ ω ≤ trajRegret M₂ (fun h ↦ a_ac h ω) H at hle2
        nlinarith
      · rw [Set.indicator_of_notMem hω]
        exact trajRegret_nonneg M₂ _ H
    have hint_ind : Integrable (E.indicator (fun _ : Ω ↦ (H : ℝ) * Δ / 2)) P₂ :=
      (integrable_const _).indicator hE_meas
    have hmono := integral_mono hint_ind (hreg_int M₂ P₂) hpt
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hkl_fin : InformationTheory.klDiv P₁ P₂ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hbh := InformationTheory.half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
    (μ := P₁) (ν := P₂) hkl_fin hE_meas
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
    linarith
  have hB_nn : 0 ≤ 32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1) := by positivity
  have hkl_real : (InformationTheory.klDiv P₁ P₂).toReal ≤
      32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1) := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal hB_nn] at hmono
  have hexp_le :
      Real.exp (-(32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1))) ≤
        Real.exp (-(InformationTheory.klDiv P₁ P₂).toReal) :=
    Real.exp_le_exp.mpr (neg_le_neg hkl_real)
  have hsum_prob :
      2⁻¹ * Real.exp (-(32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1))) ≤
        P₁.real Eᶜ + P₂.real E :=
    (mul_le_mul_of_nonneg_left hexp_le (by norm_num)).trans hbh
  have hHD_nn : 0 ≤ (H : ℝ) * Δ / 4 := by positivity
  have havg :
      (H : ℝ) * Δ / 8 * Real.exp (-(32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1))) ≤
        ((∫ ω, trajRegret M₁ (fun h ↦ a_ac h ω) H ∂P₁) +
          (∫ ω, trajRegret M₂ (fun h ↦ a_ac h ω) H ∂P₂)) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_prob hHD_nn
    linarith
  have hmax1 :
      ∫ ω, trajRegret M₁ (fun h ↦ a_ac h ω) H ∂P₁ ≤
        max (∫ ω, trajRegret M₁ (fun h ↦ a_ac h ω) H ∂P₁)
          (∫ ω, trajRegret M₂ (fun h ↦ a_ac h ω) H ∂P₂) := le_max_left _ _
  have hmax2 :
      ∫ ω, trajRegret M₂ (fun h ↦ a_ac h ω) H ∂P₂ ≤
        max (∫ ω, trajRegret M₁ (fun h ↦ a_ac h ω) H ∂P₁)
          (∫ ω, trajRegret M₂ (fun h ↦ a_ac h ω) H ∂P₂) := le_max_right _ _
  linarith

/-- **Canonical two-point `expectedRegret` lower bound (`proof-minimax-lb.tex:12–57`)**:
for any $K \ge 2$, $0 \le \Delta \le 1 / 8$, trust set $T$, own policy $\pi^{\mathsf{own}}$,
admissible policy `pol`, and horizon $H$, there exists an arm $k_0 \ne 0$ (selected via pigeonhole
on Instance 1) such that the canonical Bernoulli environments
`E₁ := (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv` and
`E₂ := (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).bernoulliEnv` satisfy
$$\max_{i \in \{1, 2\}} \mathbb{E}^{(i)}[\mathsf{reg}_H(\pi)] \ge
\frac{H \Delta}{8} \exp\left(-\frac{32 H \Delta^2}{K - 1}\right).$$ -/
theorem minimax_two_point_expectedRegret_lower_bound
    (hK : 2 ≤ K) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8)
    (T : Finset (Fin K)) (π_own : ℕ → PMF (Fin K)) (pol : AdmissiblePolicy K) (H : ℕ) :
    ∃ k₀ : Fin K, k₀ ≠ 0 ∧
      (H : ℝ) * Δ / 8 * Real.exp (-(32 * (H : ℝ) * Δ ^ 2 / ((K : ℝ) - 1))) ≤
        max (expectedRegret (minimaxInstance1 hΔ0 hΔ1 T π_own).bernoulliEnv pol H)
          (expectedRegret (minimaxInstance2 k₀ hΔ0 hΔ1 T π_own).bernoulliEnv pol H) := by
  let M₁ := minimaxInstance1 hΔ0 hΔ1 T π_own
  let E₁ := M₁.bernoulliEnv
  obtain ⟨k₀, hk₀, hNk₀⟩ := exists_ne_zero_integral_pullCount_le hK
    (banditTrajMeasure E₁ pol H) (measurable_trajAc H) H
  let M₂ := minimaxInstance2 k₀ hΔ0 hΔ1 T π_own
  let E₂ := M₂.bernoulliEnv
  let P₁ := (banditTrajMeasure E₁ pol H).map reducedTrajProj
  let P₂ := (banditTrajMeasure E₂ pol H).map reducedTrajProj
  have : IsProbabilityMeasure P₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_reducedTrajProj H).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure P₂ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_reducedTrajProj H).aemeasurable).mpr
      inferInstance
  have hkl := (klDiv_map_reducedTrajProj_minimax_le hK hk₀ hΔ0 hΔ1 T π_own pol H hNk₀).2
  have h2pt := minimax_two_point_regret_lower_bound hK hk₀ hΔ0 hΔ1 T π_own H P₁ P₂
    (measurable_reducedTrajAc H) hkl
  have hmeas_red : ∀ M : TrustAwareMAB K,
      Measurable (fun ω : ReducedHist K H ↦ trajRegret M (fun h ↦ reducedTrajAc H h ω) H) :=
    fun M ↦ by
      simp_rw [trajRegret_def]
      refine Finset.measurable_sum (Finset.Icc 1 H) fun h _ ↦ ?_
      exact (measurable_of_finite M.suboptGap).comp (measurable_reducedTrajAc H h)
  have hint_eq : ∀ M : TrustAwareMAB K,
      (∫ ω, trajRegret M (fun h ↦ reducedTrajAc H h ω) H
        ∂((banditTrajMeasure M.bernoulliEnv pol H).map reducedTrajProj)) =
        expectedRegret M.bernoulliEnv pol H := fun M ↦ by
    rw [integral_map (measurable_reducedTrajProj H).aemeasurable
      (hmeas_red M).aestronglyMeasurable]
    simp_rw [reducedTrajAc_reducedTrajProj]
    rw [expectedRegret_def, TrustAwareMAB.bernoulliEnv_toTrustAwareMAB]
  rw [show P₁ = (banditTrajMeasure M₁.bernoulliEnv pol H).map reducedTrajProj from rfl,
    show P₂ = (banditTrajMeasure M₂.bernoulliEnv pol H).map reducedTrajProj from rfl,
    hint_eq M₁, hint_eq M₂] at h2pt
  exact ⟨k₀, hk₀, h2pt⟩

/-- **Theorem 3: Minimax Regret Lower Bound (`\label{thm:lower-bound}`, Eq. (10),
`MAB-ub.tex:116–125`, `proof-minimax-lb.tex:46–57`)**:
For any $K \ge 2$, any horizon $H \ge K - 1$, any own policy $\pi^{\mathsf{own}}$, and any
admissible causal policy `pol : AdmissiblePolicy K`, there exists a stochastic trust-aware bandit
environment $E : \mathrm{TrustAwareBanditEnv}\,K$ belonging to
$\Pi(K, \mathrm{Finset.univ}, \pi^{\mathsf{own}})$ (in particular satisfying Assumption 1,
`E.HasOptimalTrustArm`) such that
$$\mathbb{E}[\mathsf{reg}_H(\pi)] \ge \mathrm{minimaxLowerBoundConst} \cdot \sqrt{K H}.$$ -/
theorem minimax_regret_lower_bound
    (hK : 2 ≤ K) {H : ℕ} (hH : K - 1 ≤ H)
    (π_own : ℕ → PMF (Fin K)) (pol : AdmissiblePolicy K) :
    ∃ E : TrustAwareBanditEnv K,
      E.InClass Finset.univ π_own ∧
        minimaxLowerBoundConst * √((K : ℝ) * (H : ℝ)) ≤ expectedRegret E pol H := by
  have hΔ := minimaxDelta_mem_Icc hK hH
  obtain ⟨k₀, _hk₀, h2pt⟩ := minimax_two_point_expectedRegret_lower_bound hK hΔ.1 hΔ.2
    Finset.univ π_own pol H
  have hK_real : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hH_ge : (K : ℝ) - 1 ≤ H := by
    have hcast : ((K - 1 : ℕ) : ℝ) ≤ H := Nat.cast_le.mpr hH
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hH_pos : (0 : ℝ) < H := by linarith
  have hΔ_sq : (minimaxDelta K H) ^ 2 = (1 / 64 : ℝ) * (((K : ℝ) - 1) / (H : ℝ)) := by
    rw [minimaxDelta_def, mul_pow, Real.sq_sqrt (div_nonneg hK1_pos.le hH_pos.le)]
    norm_num
  have hkl_val : 32 * (H : ℝ) * (minimaxDelta K H) ^ 2 / ((K : ℝ) - 1) = 1 / 2 := by
    rw [hΔ_sq]
    field_simp [hH_pos.ne', hK1_pos.ne']
    ring
  have hHΔ_val :
      (H : ℝ) * minimaxDelta K H / 8 = (1 / 64 : ℝ) * √(((K : ℝ) - 1) * (H : ℝ)) := by
    rw [minimaxDelta_def, Real.sqrt_div hK1_pos.le]
    have hH_sqrt : (H : ℝ) / √(H : ℝ) = √(H : ℝ) := by
      have hsqrt_pos : (0 : ℝ) < √(H : ℝ) := Real.sqrt_pos.mpr hH_pos
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hH_pos.le]
    calc (H : ℝ) * ((1 / 8 : ℝ) * (√((K : ℝ) - 1) / √(H : ℝ))) / 8
        = (1 / 64 : ℝ) * (√((K : ℝ) - 1) * ((H : ℝ) / √(H : ℝ))) := by ring
      _ = (1 / 64 : ℝ) * (√((K : ℝ) - 1) * √(H : ℝ)) := by rw [hH_sqrt]
      _ = (1 / 64 : ℝ) * √(((K : ℝ) - 1) * (H : ℝ)) := by
          rw [← Real.sqrt_mul hK1_pos.le]
  have hK_half : (K : ℝ) / 2 ≤ (K : ℝ) - 1 := by linarith
  have hsqrt_K : √((K : ℝ) * (H : ℝ)) / √2 ≤ √(((K : ℝ) - 1) * (H : ℝ)) := by
    rw [← Real.sqrt_div (mul_nonneg (by positivity) hH_pos.le)]
    refine Real.sqrt_le_sqrt ?_
    calc (K : ℝ) * (H : ℝ) / 2
        = ((K : ℝ) / 2) * (H : ℝ) := by ring
      _ ≤ ((K : ℝ) - 1) * (H : ℝ) := mul_le_mul_of_nonneg_right hK_half hH_pos.le
  have hconst_le :
      minimaxLowerBoundConst * √((K : ℝ) * (H : ℝ)) ≤
        (H : ℝ) * minimaxDelta K H / 8 *
          Real.exp (-(32 * (H : ℝ) * (minimaxDelta K H) ^ 2 / ((K : ℝ) - 1))) := by
    rw [hkl_val, hHΔ_val, minimaxLowerBoundConst_def]
    calc Real.exp (-(1 / 2 : ℝ)) / (64 * √2) * √((K : ℝ) * (H : ℝ))
        = (1 / 64 : ℝ) * Real.exp (-(1 / 2 : ℝ)) * (√((K : ℝ) * (H : ℝ)) / √2) := by ring
      _ ≤ (1 / 64 : ℝ) * Real.exp (-(1 / 2 : ℝ)) * √(((K : ℝ) - 1) * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_K (by positivity)
      _ = (1 / 64 : ℝ) * √(((K : ℝ) - 1) * (H : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by ring
  rcases le_max_iff.mp (hconst_le.trans h2pt) with h1 | h2
  · refine ⟨(minimaxInstance1 hΔ.1 hΔ.2 Finset.univ π_own).bernoulliEnv, ?_, h1⟩
    simpa using inClass_minimaxInstance1 hΔ.1 hΔ.2 (Finset.mem_univ 0) π_own
  · refine ⟨(minimaxInstance2 k₀ hΔ.1 hΔ.2 Finset.univ π_own).bernoulliEnv, ?_, h2⟩
    simpa using inClass_minimaxInstance2 k₀ hΔ.1 hΔ.2 (Finset.mem_univ k₀) π_own

/-- **Theorem 3 in inf-sup form over $\Pi(K, \mathrm{univ}, \pi^{\mathsf{own}})$
(`\label{thm:lower-bound}`, Eq. (10), `MAB-ub.tex:116–125`)**: for any $K \ge 2$, $H \ge K - 1$,
and own policy $\pi^{\mathsf{own}}$,
$$\inf_{\pi} \sup_{E \in \Pi(K, \mathrm{univ}, \pi^{\mathsf{own}})} \mathbb{E}[\mathsf{reg}_H(\pi)]
\ge \mathrm{minimaxLowerBoundConst} \cdot \sqrt{K H}.$$ -/
theorem minimax_regret_lower_bound_iInf_iSup_inClass
    (hK : 2 ≤ K) {H : ℕ} (hH : K - 1 ≤ H) (π_own : ℕ → PMF (Fin K)) :
    minimaxLowerBoundConst * √((K : ℝ) * (H : ℝ)) ≤
      ⨅ pol : AdmissiblePolicy K,
        ⨆ E : {E : TrustAwareBanditEnv K // E.InClass Finset.univ π_own},
          expectedRegret E.1 pol H := by
  refine le_ciInf fun pol ↦ ?_
  obtain ⟨E, hE_in, hE_lb⟩ := minimax_regret_lower_bound hK hH π_own pol
  exact hE_lb.trans
    (le_ciSup (bddAbove_range_expectedRegret_inClass Finset.univ π_own pol H) ⟨E, hE_in⟩)

/-- **Theorem 3 in inf-sup form (`\label{thm:lower-bound}`, Eq. (10), `MAB-ub.tex:116–125`)**:
for any $K \ge 2$ and $H \ge K - 1$,
$$\inf_{\pi} \sup_{E : E.\mathrm{HasOptimalTrustArm}} \mathbb{E}[\mathsf{reg}_H(\pi)] \ge
\mathrm{minimaxLowerBoundConst} \cdot \sqrt{K H}.$$ -/
theorem minimax_regret_lower_bound_iInf_iSup
    (hK : 2 ≤ K) {H : ℕ} (hH : K - 1 ≤ H) :
    minimaxLowerBoundConst * √((K : ℝ) * (H : ℝ)) ≤
      ⨅ pol : AdmissiblePolicy K,
        ⨆ E : {E : TrustAwareBanditEnv K // E.HasOptimalTrustArm},
          expectedRegret E.1 pol H := by
  refine le_ciInf fun pol ↦ ?_
  obtain ⟨E, hE_in, hE_lb⟩ :=
    minimax_regret_lower_bound hK hH (fun _ ↦ PMF.pure 0) pol
  have hE_opt : E.HasOptimalTrustArm := ((TrustAwareMAB.inClass_iff _ _ _).mp hE_in).2.2
  exact hE_lb.trans (le_ciSup (bddAbove_range_expectedRegret pol H) ⟨E, hE_opt⟩)

/-- **All-horizon minimax regret lower bound**: for all $K \ge 2$,
$H \ge 1$, own policy $\pi^{\mathsf{own}}$, and admissible policy `pol`, choosing
$\Delta = \mathrm{minimaxDeltaClamped}(K, H) \in (0, 1 / 8]$ yields an environment
$E \in \Pi(K, \mathrm{Finset.univ}, \pi^{\mathsf{own}})$ such that
$$\mathbb{E}[\mathsf{reg}_H(\pi)] \ge
\mathrm{minimaxLowerBoundConst} \cdot \min\left((H : \mathbb{R}), \sqrt{K H}\right).$$ -/
theorem minimax_regret_lower_bound_min
    (hK : 2 ≤ K) {H : ℕ} (hH : 1 ≤ H)
    (π_own : ℕ → PMF (Fin K)) (pol : AdmissiblePolicy K) :
    ∃ E : TrustAwareBanditEnv K,
      E.InClass Finset.univ π_own ∧
        minimaxLowerBoundConst * min (H : ℝ) (√((K : ℝ) * (H : ℝ))) ≤
          expectedRegret E pol H := by
  have hΔ := minimaxDeltaClamped_mem_Icc K H
  obtain ⟨k₀, _hk₀, h2pt⟩ := minimax_two_point_expectedRegret_lower_bound hK hΔ.1 hΔ.2
    Finset.univ π_own pol H
  have hK_real : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hΔ_le_unclamped : minimaxDeltaClamped K H ≤ minimaxDelta K H := by
    unfold minimaxDeltaClamped minimaxDelta
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hΔ_sq_le : (minimaxDeltaClamped K H) ^ 2 ≤ (1 / 64 : ℝ) * (((K : ℝ) - 1) / (H : ℝ)) := by
    calc (minimaxDeltaClamped K H) ^ 2
        ≤ (minimaxDelta K H) ^ 2 := pow_le_pow_left₀ hΔ.1 hΔ_le_unclamped 2
      _ = (1 / 64 : ℝ) * (((K : ℝ) - 1) / (H : ℝ)) := by
          rw [minimaxDelta_def, mul_pow, Real.sq_sqrt (div_nonneg hK1_pos.le hH_pos.le)]
          norm_num
  have hkl_le_half : 32 * (H : ℝ) * (minimaxDeltaClamped K H) ^ 2 / ((K : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hK1_pos]
    calc 32 * (H : ℝ) * (minimaxDeltaClamped K H) ^ 2
        ≤ 32 * (H : ℝ) * ((1 / 64 : ℝ) * (((K : ℝ) - 1) / (H : ℝ))) :=
          mul_le_mul_of_nonneg_left hΔ_sq_le (by positivity)
      _ = 1 / 2 * ((K : ℝ) - 1) := by
          field_simp [hH_pos.ne']
          ring
  have hexp_ge :
      Real.exp (-(1 / 2 : ℝ)) ≤
        Real.exp (-(32 * (H : ℝ) * (minimaxDeltaClamped K H) ^ 2 / ((K : ℝ) - 1))) :=
    Real.exp_le_exp.mpr (neg_le_neg hkl_le_half)
  have hK_half : (K : ℝ) / 2 ≤ (K : ℝ) - 1 := by linarith
  have hsqrt_K : √((K : ℝ) * (H : ℝ)) / √2 ≤ (H : ℝ) * √(((K : ℝ) - 1) / (H : ℝ)) := by
    rw [Real.sqrt_div hK1_pos.le]
    have hH_div_sqrt : (H : ℝ) / √(H : ℝ) = √(H : ℝ) := by
      have hsqrt_pos : (0 : ℝ) < √(H : ℝ) := Real.sqrt_pos.mpr hH_pos
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hH_pos.le]
    have hH_sqrt : (H : ℝ) * (√((K : ℝ) - 1) / √(H : ℝ)) = √(((K : ℝ) - 1) * (H : ℝ)) := by
      calc (H : ℝ) * (√((K : ℝ) - 1) / √(H : ℝ))
          = √((K : ℝ) - 1) * ((H : ℝ) / √(H : ℝ)) := by ring
        _ = √((K : ℝ) - 1) * √(H : ℝ) := by rw [hH_div_sqrt]
        _ = √(((K : ℝ) - 1) * (H : ℝ)) := (Real.sqrt_mul hK1_pos.le _).symm
    rw [hH_sqrt, ← Real.sqrt_div (mul_nonneg (by positivity) hH_pos.le)]
    refine Real.sqrt_le_sqrt ?_
    calc (K : ℝ) * (H : ℝ) / 2
        = ((K : ℝ) / 2) * (H : ℝ) := by ring
      _ ≤ ((K : ℝ) - 1) * (H : ℝ) := mul_le_mul_of_nonneg_right hK_half hH_pos.le
  have hH_min_le :
      min (H : ℝ) (√((K : ℝ) * (H : ℝ))) / √2 ≤
        (H : ℝ) * min 1 (√(((K : ℝ) - 1) / (H : ℝ))) := by
    rcases le_total (1 : ℝ) (√(((K : ℝ) - 1) / (H : ℝ))) with h1 | h1
    · rw [min_eq_left h1, mul_one]
      have hsqrt2 : (1 : ℝ) ≤ √2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      calc min (H : ℝ) (√((K : ℝ) * (H : ℝ))) / √2
          ≤ (H : ℝ) / √2 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (H : ℝ) / 1 := div_le_div_of_nonneg_left hH_pos.le zero_lt_one hsqrt2
        _ = (H : ℝ) := div_one _
    · rw [min_eq_right h1]
      exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans hsqrt_K
  have hHD_ge :
      minimaxLowerBoundConst * min (H : ℝ) (√((K : ℝ) * (H : ℝ))) ≤
        (H : ℝ) * minimaxDeltaClamped K H / 8 *
          Real.exp (-(32 * (H : ℝ) * (minimaxDeltaClamped K H) ^ 2 / ((K : ℝ) - 1))) := by
    rw [minimaxLowerBoundConst_def]
    unfold minimaxDeltaClamped
    calc Real.exp (-(1 / 2 : ℝ)) / (64 * √2) * min (H : ℝ) (√((K : ℝ) * (H : ℝ)))
        = (1 / 64 : ℝ) * (min (H : ℝ) (√((K : ℝ) * (H : ℝ))) / √2) *
            Real.exp (-(1 / 2 : ℝ)) := by ring
      _ ≤ (1 / 64 : ℝ) * ((H : ℝ) * min 1 (√(((K : ℝ) - 1) / (H : ℝ)))) *
            Real.exp (-(32 * (H : ℝ) * (minimaxDeltaClamped K H) ^ 2 / ((K : ℝ) - 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hH_min_le (by norm_num)) hexp_ge
            (Real.exp_pos _).le ?_
          positivity
      _ = (H : ℝ) * ((1 / 8 : ℝ) * min 1 (√(((K : ℝ) - 1) / (H : ℝ)))) / 8 *
            Real.exp (-(32 * (H : ℝ) * (minimaxDeltaClamped K H) ^ 2 / ((K : ℝ) - 1))) := by ring
  rcases le_max_iff.mp (hHD_ge.trans h2pt) with h1 | h2
  · refine ⟨(minimaxInstance1 hΔ.1 hΔ.2 Finset.univ π_own).bernoulliEnv, ?_, h1⟩
    simpa using inClass_minimaxInstance1 hΔ.1 hΔ.2 (Finset.mem_univ 0) π_own
  · refine ⟨(minimaxInstance2 k₀ hΔ.1 hΔ.2 Finset.univ π_own).bernoulliEnv, ?_, h2⟩
    simpa using inClass_minimaxInstance2 k₀ hΔ.1 hΔ.2 (Finset.mem_univ k₀) π_own

/-- **All-horizon minimax regret lower bound in inf-sup form**:
for all $K \ge 2$ and $H \ge 1$,
$$\inf_{\pi} \sup_{E : E.\mathrm{HasOptimalTrustArm}} \mathbb{E}[\mathsf{reg}_H(\pi)] \ge
\mathrm{minimaxLowerBoundConst} \cdot \min\left((H : \mathbb{R}), \sqrt{K H}\right).$$ -/
theorem minimax_regret_lower_bound_min_iInf_iSup
    (hK : 2 ≤ K) {H : ℕ} (hH : 1 ≤ H) :
    minimaxLowerBoundConst * min (H : ℝ) (√((K : ℝ) * (H : ℝ))) ≤
      ⨅ pol : AdmissiblePolicy K,
        ⨆ E : {E : TrustAwareBanditEnv K // E.HasOptimalTrustArm},
          expectedRegret E.1 pol H := by
  refine le_ciInf fun pol ↦ ?_
  obtain ⟨E, hE_in, hE_lb⟩ :=
    minimax_regret_lower_bound_min hK hH (fun _ ↦ PMF.pure 0) pol
  have hE_opt : E.HasOptimalTrustArm := ((TrustAwareMAB.inClass_iff _ _ _).mp hE_in).2.2
  exact hE_lb.trans (le_ciSup (bddAbove_range_expectedRegret pol H) ⟨E, hE_opt⟩)

omit [NeZero K] in
/-- **Trajectory-level counterexample to unrestricted-horizon scaling in Theorem 3
(`README.md#formalization-notes`, `MAB-ub.tex:117–124`)**:
Because every arm reward satisfies $r(k) \in [0, 1]$ (`problem.tex:11`), the cumulative regret over
horizon $H$ never exceeds $H$. Consequently, for any candidate positive constant $c > 0$
independent of $H$ and $K$, at horizon $H = 1$ there exists $K' \ge 2$ such that for every
trust-aware bandit instance $M : \mathrm{TrustAwareMAB}\,K'$ and every executed arm sequence
$a^{\mathsf{ac}} : \mathbb{N} \to \mathrm{Fin}\,K'$,
$\mathsf{reg}_1(M, a^{\mathsf{ac}}) \le 1 < c \sqrt{K' \cdot 1}$. -/
theorem no_unrestricted_horizon_minimax_lower_bound (c : ℝ) (hc : 0 < c) :
    ∃ (K' : ℕ) (_ : NeZero K'), 2 ≤ K' ∧
      (∃ M : TrustAwareMAB K', M.HasOptimalTrustArm) ∧
      ∀ (M : TrustAwareMAB K') (a_ac : ℕ → Fin K'),
        trajRegret M a_ac 1 < c * √((K' : ℝ) * (1 : ℝ)) := by
  let K' : ℕ := Nat.floor (1 / c ^ 2) + 2
  have hK2 : 2 ≤ K' := by omega
  have hK_ne : NeZero K' := ⟨by omega⟩
  refine ⟨K', hK_ne, hK2, ?_, fun M a_ac ↦ ?_⟩
  · refine ⟨minimaxInstance1 (K := K') (Δ := 0) le_rfl (by norm_num) Finset.univ
      (fun _ ↦ PMF.pure 0), ?_⟩
    have hin := inClass_minimaxInstance1 (K := K') (Δ := 0) le_rfl (by norm_num)
      (Finset.mem_univ (0 : Fin K')) (fun _ ↦ PMF.pure 0)
    exact ((TrustAwareMAB.inClass_iff _ _ _).mp hin).2.2
  · have hreg_le : trajRegret M a_ac 1 ≤ 1 := by
      simpa using trajRegret_le_horizon M a_ac 1
    have hgt : 1 / c ^ 2 < K' := by
      dsimp [K']
      have hlt := Nat.lt_floor_add_one (1 / c ^ 2)
      push_cast
      linarith
    have hc2K : 1 < (K' : ℝ) * c ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hgt
    have hc2K' : 1 < c ^ 2 * (K' : ℝ) := by linarith
    have h1_lt : 1 < c * √((K' : ℝ) * (1 : ℝ)) := by
      rw [mul_one, ← Real.sqrt_one]
      have hsq_eq : c * √(K' : ℝ) = √(c ^ 2 * (K' : ℝ)) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      rw [hsq_eq]
      exact Real.sqrt_lt_sqrt (by norm_num) hc2K'
    exact hreg_le.trans_lt h1_lt

omit [NeZero K] in
/-- **Environment-and-policy counterexample to unrestricted-horizon scaling in Theorem 3
(`README.md#formalization-notes`, `MAB-ub.tex:117–124`)**:
For any positive constant $c > 0$, at horizon $H = 1$ there exists $K' \ge 2$ (`[NeZero K']`) with
`Nonempty {E : TrustAwareBanditEnv K' // E.HasOptimalTrustArm}` such that for every stochastic
bandit environment $E : \mathrm{TrustAwareBanditEnv}\,K'$ and every admissible policy
`pol : AdmissiblePolicy K'`,
`expectedRegret E pol 1 < c * √((K' : ℝ) * (1 : ℝ))`. -/
theorem no_unrestricted_horizon_expectedRegret_lower_bound (c : ℝ) (hc : 0 < c) :
    ∃ (K' : ℕ) (_ : NeZero K'), 2 ≤ K' ∧
      Nonempty {E : TrustAwareBanditEnv K' // E.HasOptimalTrustArm} ∧
      ∀ (E : TrustAwareBanditEnv K') (pol : AdmissiblePolicy K'),
        expectedRegret E pol 1 < c * √((K' : ℝ) * (1 : ℝ)) := by
  let K' : ℕ := Nat.floor (1 / c ^ 2) + 2
  have hK2 : 2 ≤ K' := by omega
  have : NeZero K' := ⟨by omega⟩
  refine ⟨K', inferInstance, hK2, inferInstance, fun E pol ↦ ?_⟩
  have hreg_le : expectedRegret E pol 1 ≤ 1 := by
    simpa using expectedRegret_le_horizon E pol 1
  have hgt : 1 / c ^ 2 < K' := by
    dsimp [K']
    have hlt := Nat.lt_floor_add_one (1 / c ^ 2)
    push_cast
    linarith
  have hc2K : 1 < (K' : ℝ) * c ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hgt
  have hc2K' : 1 < c ^ 2 * (K' : ℝ) := by linarith
  have h1_lt : 1 < c * √((K' : ℝ) * (1 : ℝ)) := by
    rw [mul_one, ← Real.sqrt_one]
    have hsq_eq : c * √(K' : ℝ) = √(c ^ 2 * (K' : ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    rw [hsq_eq]
    exact Real.sqrt_lt_sqrt (by norm_num) hc2K'
  exact hreg_le.trans_lt h1_lt

end MinimaxTheorem

end Papers.arxiv_2410_03651

end
