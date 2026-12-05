module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v1), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19546.Defs
public import Papers.arxiv_2409_19546.LearningRates
public import Papers.arxiv_2409_19546.PoissonBounds
public import Papers.arxiv_2409_19546.MainConvergence
public import Papers.arxiv_2409_19546.AverageRewardMDP
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Almost Sure Convergence of Tabular Average-Reward Temporal Difference Learning

Formalization of `thm:avg_rew_td` from Section 5.2 (`sec:avg reward td`) of Blaser–Zhang
(`arXiv:2409.19546v1`), proving almost sure convergence of tabular average-reward TD learning
under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

Rather than citing external linear-TD or law-of-the-iterated-logarithm results, we establish both
the $L^2$ convergence rate $\mathbb{E}[|J_t - \bar{J}_\pi|^2] = O(1 / t)$ and the almost-sure
polynomial rate $t^{\delta} |J_t - \bar{J}_\pi| \to 0$ (for every $\delta < 1 / 2$, in particular
$\delta = 2 / 5$) directly from the Poisson equation on the augmented edge chain `AugEdge π p`,
Hilbert-space martingale orthogonality (`MartingaleDifference`), and the martingale strong law of
large numbers (`MartingaleNoise`).

## Main declarations

* `invStep`, `avgTDJ_invStep_eq_cesaro`: gain learning rate `β_t = 1 / t` (`β_0 = 0`) and exact
  Cesàro empirical-average identity for `avgTDJ`.
* `augReward`, `stationary_dotProduct_augReward`, `augRewardPotential`,
  `augRewardPotential_sub_mulVec`, `avgRewardMartingaleDiff`,
  `isMartingaleDifference_avgRewardMartingaleDiff`, `avgRewardTD_poisson_decomp`,
  `avgTDJ_sub_policyAverageCost_eq`: Poisson decomposition of `r(S_k, A_k) - \bar{J}_\pi` into a
  martingale difference sequence on `AugEdge π p` plus a uniformly bounded telescoping remainder.
* `avgTDJ_l2_rate`, `avgTDJ_ae_rpow_mul_sub_tendsto_zero`, `avgTDJ_ae_sublinear`: $O(1 / t)$
  mean-square error bound and almost-sure sublinear decay `o(t^{-δ})` (`δ < 1 / 2`, `δ = 2 / 5`).
* `stronglyMeasurable_avgTDJ`, `stronglyMeasurable_avgTDErr`, `memLp_avgTDErr`,
  `integral_norm_avgTDErr_sq_le`, `summable_skmStep_mul_norm_avgTDErr_ae`: verification of
  filtration measurability, $L^2$ decay (`as: second moment`), and almost-sure summability
  (`as: total noise`) for `avgTDErr`.
* `avgRewardTD_convergence`, `avgRewardTD_convergence_const`: almost-sure convergence of tabular
  average-reward TD iterates `avgTDV` to the Bellman fixed-point locus `{v_π + c • 1 | c ∈ ℝ}`
  (`thm:avg_rew_td`).

## Source correspondence

* `icml2025.tex`, Section 5.2 (`sec:avg reward td`, lines 641–747):
  - `eq: avg td update`: `invStep`, `avgTDJ_invStep_eq_cesaro`.
  - `thm:avg_rew_td`, `as:rl_chain`: `avgTDJ_l2_rate`, `avgTDJ_ae_sublinear`,
    `integral_norm_avgTDErr_sq_le`, `summable_skmStep_mul_norm_avgTDErr_ae`,
    `avgRewardTD_convergence`.
  Note that `MainConvergence.main_convergence_result` requires only irreducibility of the chain
  via the Cesàro fundamental matrix, so `avgRewardTD_convergence` holds without explicitly
  invoking aperiodicity (which is additionally transferred to `augMatrix` in
  `AverageRewardMDP.isAperiodic_augMatrix`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2409_19546

/-! ### Gain Learning Rate `β_t = 1 / t` and Cesàro Identity -/

section GainSchedule

/-- Gain learning rate `β_t = 1 / t` for `t ≥ 1`, with `β_0 = 0` (`thm:avg_rew_td`). -/
noncomputable def invStep (t : ℕ) : ℝ :=
  if t = 0 then 0 else 1 / (t : ℝ)

/-- Definitional equation for `invStep`. -/
theorem invStep_def (t : ℕ) : invStep t = if t = 0 then 0 else 1 / (t : ℝ) := by
  rfl

/-- `invStep` vanishes at `0`. -/
@[simp, grind =]
theorem invStep_zero : invStep 0 = 0 := by
  rw [invStep_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `invStep` at successor indices `t + 1`. -/
@[simp, grind =]
theorem invStep_succ (t : ℕ) : invStep (t + 1) = 1 / ((t : ℝ) + 1) := by
  rw [invStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero t)]
  push_cast
  rfl

/-- Evaluation of `invStep` at any positive index `t ≥ 1`. -/
theorem invStep_of_pos {t : ℕ} (ht : 1 ≤ t) : invStep t = 1 / (t : ℝ) := by
  rw [invStep_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Positivity of `invStep t` for `t ≥ 1`. -/
theorem invStep_pos {t : ℕ} (ht : 1 ≤ t) : 0 < invStep t := by
  rw [invStep_of_pos ht]
  positivity

/-- Nonnegativity of `invStep`. -/
theorem invStep_nonneg (t : ℕ) : 0 ≤ invStep t := by
  by_cases ht : t = 0
  · subst ht; simp
  · exact (invStep_pos (Nat.pos_of_ne_zero ht)).le

/-- With `β = invStep`, the gain estimator `avgTDJ` equals the exact empirical Cesàro average of
observed rewards for every `t ≥ 1` (`icml2025.tex:723`). -/
theorem avgTDJ_invStep_eq_cesaro {S A Ω : Type*} (r : S → A → ℝ)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    avgTDJ r invStep S_seq A_seq J₀ t ω =
      (∑ k ∈ Finset.range t, r (S_seq k ω) (A_seq k ω)) / (t : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [avgTDJ_eq_cesaro r (fun m hm ↦ invStep_of_pos hm) S_seq A_seq J₀ n ω, one_div_mul_eq_div]

end GainSchedule

/-! ### Poisson Decomposition on the Augmented Edge Chain -/

section PoissonDecomposition

private lemma sum_augEdge_eq_sum_univ_td {S A : Type*} [Fintype S] [Fintype A]
    {π : S → A → ℝ} {p : S → A → S → ℝ}
    (g : S × A × S → ℝ)
    (hg : ∀ y : S × A × S, ¬ (0 < π y.1 y.2.1 ∧ 0 < p y.1 y.2.1 y.2.2) → g y = 0) :
    ∑ y : AugEdge π p, g y.val = ∑ y : S × A × S, g y := by
  let emb : AugEdge π p ↪ S × A × S := ⟨AugEdge.val, fun _ _ h ↦ AugEdge.ext h⟩
  have hmap : ∑ y : AugEdge π p, g y.val = ∑ y ∈ Finset.univ.map emb, g y := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ hg y fun hP ↦ hy ?_
  exact Finset.mem_map.mpr ⟨⟨y, hP.1, hP.2⟩, Finset.mem_univ _, rfl⟩

private lemma sum_augEdge_eq_triple_td {S A : Type*} [Fintype S] [Fintype A]
    {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ0 : ∀ s a, 0 ≤ π s a) (hp0 : ∀ s a s', 0 ≤ p s a s') (g : S → A → S → ℝ)
    (hg : ∀ s a s', π s a * p s a s' = 0 → g s a s' = 0) :
    ∑ y : AugEdge π p, g y.val.1 y.val.2.1 y.val.2.2 =
      ∑ s : S, ∑ a : A, ∑ s' : S, g s a s' := by
  have hsum := sum_augEdge_eq_sum_univ_td (π := π) (p := p) (fun y ↦ g y.1 y.2.1 y.2.2)
    fun y hy ↦ hg y.1 y.2.1 y.2.2 <| by
      by_contra hne
      have hpos : 0 < π y.1 y.2.1 * p y.1 y.2.1 y.2.2 :=
        lt_of_le_of_ne (mul_nonneg (hπ0 y.1 y.2.1) (hp0 y.1 y.2.1 y.2.2)) (Ne.symm hne)
      rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hy ⟨h1, h2⟩
      · linarith [hπ0 y.1 y.2.1]
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Fintype.sum_prod_type _

/-- Reward observable `f_r((s, a, s')) = r(s, a)` on the augmented edge space `AugEdge π p`. -/
def augReward {S A : Type*} (r : S → A → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ)
    (y : AugEdge π p) : ℝ :=
  r y.val.1 y.val.2.1

/-- Definitional equation for `augReward`. -/
theorem augReward_def {S A : Type*} (r : S → A → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ) :
    augReward r π p = fun y ↦ r y.val.1 y.val.2.1 := by
  rfl

/-- Pointwise evaluation of `augReward`. -/
@[simp, grind =]
theorem augReward_apply {S A : Type*} (r : S → A → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ)
    (y : AugEdge π p) : augReward r π p y = r y.val.1 y.val.2.1 := by
  rfl

/-- Expectation of `augReward r π p` under the augmented stationary distribution equals
`policyAverageCost r hP`. -/
theorem stationary_dotProduct_augReward {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hP : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsUnichain)
    (hAug : (augMatrix π p).IsUnichain) :
    hAug.stationary ⬝ᵥ augReward r π p = policyAverageCost r hP := by
  rw [stationary_augMatrix_eq hπ hp hP hAug, policyAverageCost_def, policyStationary_def]
  simp only [dotProduct, augStationary_apply, augReward_apply]
  rw [sum_augEdge_eq_triple_td (fun s a ↦ (hπ s).nonneg a) (fun s a s' ↦ (hp s a).nonneg s')
    (fun s a s' ↦ hP.stationary s * π s a * p s a s' * r s a)
    (fun s a s' h ↦ by
      rw [show hP.stationary s * π s a * p s a s' * r s a =
        hP.stationary s * (π s a * p s a s') * r s a by ring, h, mul_zero, zero_mul])]
  calc ∑ s : S, ∑ a : A, ∑ s' : S, hP.stationary s * π s a * p s a s' * r s a
      = ∑ s : S, ∑ a : A, hP.stationary s * (π s a * r s a) * ∑ s' : S, p s a s' := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ by ring
    _ = ∑ s : S, ∑ a : A, hP.stationary s * (π s a * r s a) := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [(hp s a).sum_eq_one, mul_one]
    _ = ∑ s : S, hP.stationary s * mdpPolicyCost r (Matrix.of π) s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [mdpPolicyCost_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Matrix.of_apply]
          ring

/-- Poisson potential `ψ = D_aug *ᵥ f_r` for the centered reward on `AugEdge π p`. -/
noncomputable def augRewardPotential {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hAug : (augMatrix π p).IsUnichain) : AugEdge π p → ℝ :=
  hAug.deviationMatrix *ᵥ augReward r π p

/-- Definitional equation for `augRewardPotential`. -/
theorem augRewardPotential_def {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hAug : (augMatrix π p).IsUnichain) :
    augRewardPotential r hAug = hAug.deviationMatrix *ᵥ augReward r π p := by
  rfl

/-- Poisson equation `ψ(y) - (P_aug *ᵥ ψ)(y) = r(y.s, y.a) - \bar{J}_π` for
`augRewardPotential`. -/
theorem augRewardPotential_sub_mulVec {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hP : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsUnichain)
    (hAug : (augMatrix π p).IsUnichain) (y : AugEdge π p) :
    augRewardPotential r hAug y - (augMatrix π p *ᵥ augRewardPotential r hAug) y =
      augReward r π p y - policyAverageCost r hP := by
  have hpo := hAug.one_sub_mulVec_deviationMatrix_mulVec (augReward r π p)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← augRewardPotential_def,
    stationary_dotProduct_augReward r hπ hp hP hAug] at hpo
  have hy := congrFun hpo y
  simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hy

/-- Martingale difference sequence `d_k = ψ(Y_{k+2}) - (P_aug *ᵥ ψ)(Y_{k+1})` induced by the
reward Poisson potential along the augmented chain `Y_seq`. -/
noncomputable def avgRewardMartingaleDiff {S A Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hAug : (augMatrix π p).IsUnichain) (Y_seq : ℕ → Ω → AugEdge π p) : ℕ → Ω → ℝ :=
  fun k ω ↦ augRewardPotential r hAug (Y_seq (k + 2) ω) -
    (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq (k + 1) ω)

/-- Definitional equation for `avgRewardMartingaleDiff`. -/
theorem avgRewardMartingaleDiff_def {S A Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hAug : (augMatrix π p).IsUnichain) (Y_seq : ℕ → Ω → AugEdge π p) :
    avgRewardMartingaleDiff r hAug Y_seq = fun k ω ↦
      augRewardPotential r hAug (Y_seq (k + 2) ω) -
        (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq (k + 1) ω) := by
  rfl

/-- Pointwise evaluation of `avgRewardMartingaleDiff`. -/
@[simp, grind =]
theorem avgRewardMartingaleDiff_apply {S A Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hAug : (augMatrix π p).IsUnichain) (Y_seq : ℕ → Ω → AugEdge π p) (k : ℕ) (ω : Ω) :
    avgRewardMartingaleDiff r hAug Y_seq k ω =
      augRewardPotential r hAug (Y_seq (k + 2) ω) -
        (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq (k + 1) ω) := by
  rfl

/-- Exact Poisson telescoping decomposition of the centered cumulative reward
`∑_{k < t} (r(S_k, A_k) - \bar{J}_π)` for every `t ≥ 1` into `martingaleSum` plus a uniformly
bounded telescoping boundary term. -/
theorem avgRewardTD_poisson_decomp {S A Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hP : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsUnichain)
    (hAug : (augMatrix π p).IsUnichain)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ∑ k ∈ Finset.range t, (r (S_seq k ω) (A_seq k ω) - policyAverageCost r hP) =
      martingaleSum (avgRewardMartingaleDiff r hAug Y_seq) (t - 1) ω +
        (r (S_seq 0 ω) (A_seq 0 ω) - policyAverageCost r hP +
          (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq 1 ω) -
          (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq t ω)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [Nat.succ_sub_one, Finset.sum_range_succ']
  have hrew : ∀ j : ℕ,
      r (S_seq (j + 1) ω) (A_seq (j + 1) ω) - policyAverageCost r hP =
        avgRewardMartingaleDiff r hAug Y_seq j ω +
          ((augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq (j + 1) ω) -
            (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq (j + 2) ω)) := fun j ↦ by
    have hr : r (S_seq (j + 1) ω) (A_seq (j + 1) ω) = augReward r π p (Y_seq (j + 2) ω) := by
      rw [augReward_apply, hY (j + 1) ω]
    rw [hr, ← augRewardPotential_sub_mulVec r hπ hp hP hAug (Y_seq (j + 2) ω),
      avgRewardMartingaleDiff_apply]
    ring
  simp_rw [hrew, Finset.sum_add_distrib, ← martingaleSum_def]
  have htel : ∑ j ∈ Finset.range m,
      ((augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq (j + 1) ω) -
        (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq (j + 2) ω)) =
      (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq 1 ω) -
        (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq (m + 1) ω) :=
    Finset.sum_range_sub'
      (fun j ↦ (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq (j + 1) ω)) m
  rw [htel, Nat.succ_eq_add_one]
  ring

/-- Sample-path Poisson representation of `J_t - \bar{J}_π` for `t ≥ 1` with `β_t = 1 / t`. -/
theorem avgTDJ_sub_policyAverageCost_eq {S A Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hP : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsUnichain)
    (hAug : (augMatrix π p).IsUnichain)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP =
      (martingaleSum (avgRewardMartingaleDiff r hAug Y_seq) (t - 1) ω +
        (r (S_seq 0 ω) (A_seq 0 ω) - policyAverageCost r hP +
          (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq 1 ω) -
          (augMatrix π p *ᵥ augRewardPotential r hAug) (Y_seq t ω))) / (t : ℝ) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP =
      (∑ k ∈ Finset.range t, (r (S_seq k ω) (A_seq k ω) - policyAverageCost r hP)) / (t : ℝ) := by
    rw [avgTDJ_invStep_eq_cesaro r S_seq A_seq J₀ ht ω, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ ht0]
  rw [hsub, avgRewardTD_poisson_decomp r hπ hp hP hAug S_seq A_seq Y_seq hY ht ω]

end PoissonDecomposition

/-! ### Martingale Difference Property and Filtration Measurability -/

section MeasurabilityAndMartingale

private lemma measurable_of_finite_singleton {Y : Type*} [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (f : Y → ℝ) : Measurable f := by
  have : Fintype Y := Fintype.ofFinite Y
  have hsum : f = fun y₀ ↦ ∑ y : Y, ({y} : Set Y).indicator (fun _ ↦ f y) y₀ := by
    ext y₀
    rw [Finset.sum_eq_single y₀]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hmem; exact absurd (Finset.mem_univ y₀) hmem
  rw [hsum]
  exact Finset.measurable_sum (Finset.univ : Finset Y) fun y _ ↦
    (measurable_const (a := f y)).indicator (measurableSet_singleton y)

private lemma stronglyMeasurable_comp_finite {Y Ω : Type*} {m : MeasurableSpace Ω} [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (f : Y → ℝ) {Z : Ω → Y}
    (hZ : Measurable[m] Z) : StronglyMeasurable[m] (fun ω ↦ f (Z ω)) :=
  (measurable_of_finite_singleton f |>.comp hZ).stronglyMeasurable

private lemma measurable_augEdge_val {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {π : S → A → ℝ} {p : S → A → S → ℝ} :
    Measurable (AugEdge.val : AugEdge π p → S × A × S) :=
  Measurable.of_comap_le le_rfl

private lemma measurable_S_seq_of_hMC {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace A] {π : S → A → ℝ} {p : S → A → S → ℝ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {Y_seq : ℕ → Ω → AugEdge π p}
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} (hAdapted : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)) (k : ℕ) :
    Measurable[𝒢 k] (S_seq k) := by
  have heq : S_seq k = fun ω ↦ (Y_seq (k + 1) ω).val.1 := by
    ext ω; rw [hY k ω]
  rw [heq]
  exact (measurable_fst.comp measurable_augEdge_val).comp (hAdapted k)

private lemma measurable_A_seq_of_hMC {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace A] {π : S → A → ℝ} {p : S → A → S → ℝ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {Y_seq : ℕ → Ω → AugEdge π p}
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} (hAdapted : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)) (k : ℕ) :
    Measurable[𝒢 k] (A_seq k) := by
  have heq : A_seq k = fun ω ↦ (Y_seq (k + 1) ω).val.2.1 := by
    ext ω; rw [hY k ω]
  rw [heq]
  exact (measurable_fst.comp (measurable_snd.comp measurable_augEdge_val)).comp (hAdapted k)

private lemma stronglyMeasurable_reward_of_hMC {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {Y_seq : ℕ → Ω → AugEdge π p}
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} (hAdapted : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)) (k : ℕ) :
    StronglyMeasurable[𝒢 k] (fun ω ↦ r (S_seq k ω) (A_seq k ω)) := by
  have heq : (fun ω ↦ r (S_seq k ω) (A_seq k ω)) =
      fun ω ↦ r ((Y_seq (k + 1) ω).val.1) ((Y_seq (k + 1) ω).val.2.1) := by
    ext ω; rw [hY k ω]
  rw [heq]
  have : Fintype S := Fintype.ofFinite S
  have : Fintype A := Fintype.ofFinite A
  exact stronglyMeasurable_comp_finite (fun y : AugEdge π p ↦ r y.val.1 y.val.2.1) (hAdapted k)

private lemma integral_toKernel_eq_mulVec {Y : Type*} [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hStoch : IsStochasticMatrix P) (f : Y → ℝ) (y : Y) :
    ∫ y', f y' ∂(Matrix.rowStochastic.toKernel hStoch.toRowStochastic y) = (P *ᵥ f) y := by
  let κ := Matrix.rowStochastic.toKernel hStoch.toRowStochastic
  have hf_eq : f = fun y₀ ↦ ∑ y' : Y, ({y'} : Set Y).indicator (fun _ ↦ f y') y₀ := by
    ext y₀
    rw [Finset.sum_eq_single y₀]
    · simp
    · intro y' _ hy'; simp [Ne.symm hy']
    · intro hmem; exact absurd (Finset.mem_univ y₀) hmem
  have hint : ∀ y' : Y, Integrable (({y'} : Set Y).indicator (fun _ ↦ f y')) (κ y) := fun y' ↦
    (integrable_const (f y')).indicator (measurableSet_singleton y')
  have h_lhs : (∫ y', f y' ∂(κ y)) =
      ∫ y', ∑ y₀ : Y, ({y₀} : Set Y).indicator (fun _ ↦ f y₀) y' ∂(κ y) :=
    congr_arg (fun g : Y → ℝ ↦ ∫ y', g y' ∂(κ y)) hf_eq
  rw [show (∫ y', f y' ∂(Matrix.rowStochastic.toKernel hStoch.toRowStochastic y)) =
      ∫ y', ∑ y₀ : Y, ({y₀} : Set Y).indicator (fun _ ↦ f y₀) y' ∂(κ y) from h_lhs]
  rw [integral_finsetSum Finset.univ fun y' _ ↦ hint y']
  simp only [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  have hreal : (κ y).real {y'} = P y y' := by
    rw [Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton,
      ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply]
  rw [hreal]

/-- The centered Poisson increment sequence `avgRewardMartingaleDiff r hAug Y_seq` is a
martingale-difference sequence relative to `(𝒢, μ)`. -/
theorem isMartingaleDifference_avgRewardMartingaleDiff {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hAug : (augMatrix π p).IsUnichain) (Y_seq : ℕ → Ω → AugEdge π p)
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel (isStochasticMatrix_augMatrix hπ hp).toRowStochastic) μ) :
    IsMartingaleDifference (avgRewardMartingaleDiff r hAug Y_seq) 𝒢 μ := by
  have : Nonempty (AugEdge π p) := hAug.nonempty
  let ψ := augRewardPotential r hAug
  let Pψ := augMatrix π p *ᵥ ψ
  let M_ψ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : AugEdge π p ↦ |ψ y|)
  have hψ_bd : ∀ y : AugEdge π p, |ψ y| ≤ M_ψ := fun y ↦
    Finset.le_sup' (fun y₀ : AugEdge π p ↦ |ψ y₀|) (Finset.mem_univ y)
  have hPψ_bd : ∀ y : AugEdge π p, |Pψ y| ≤ M_ψ := fun y ↦ by
    dsimp only [Pψ]
    rw [Matrix.mulVec, dotProduct]
    calc |∑ y' : AugEdge π p, augMatrix π p y y' * ψ y'|
        ≤ ∑ y' : AugEdge π p, |augMatrix π p y y' * ψ y'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y' : AugEdge π p, augMatrix π p y y' * |ψ y'| := Finset.sum_congr rfl fun y' _ ↦ by
            rw [abs_mul, abs_of_nonneg (augMatrix_nonneg π p y y')]
      _ ≤ ∑ y' : AugEdge π p, augMatrix π p y y' * M_ψ := Finset.sum_le_sum fun y' _ ↦
            mul_le_mul_of_nonneg_left (hψ_bd y') (augMatrix_nonneg π p y y')
      _ = M_ψ := by
            rw [← Finset.sum_mul, (isStochasticMatrix_augMatrix hπ hp).row_sum y, one_mul]
  have hψ_meas : Measurable ψ := measurable_of_finite_singleton ψ
  refine isMartingaleDifference_iff.mpr ⟨?_, ?_, ?_⟩
  · intro k
    have h1 : StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦ ψ (Y_seq (k + 2) ω)) :=
      stronglyMeasurable_comp_finite ψ (hMC.adapted (k + 1))
    have h2 : StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦ Pψ (Y_seq (k + 1) ω)) :=
      (stronglyMeasurable_comp_finite Pψ (hMC.adapted k)).mono (𝒢.mono (Nat.le_succ k))
    exact h1.sub h2
  · intro k
    have hsm : StronglyMeasurable[𝒢 (k + 1)] (avgRewardMartingaleDiff r hAug Y_seq k) := by
      have h1 : StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦ ψ (Y_seq (k + 2) ω)) :=
        stronglyMeasurable_comp_finite ψ (hMC.adapted (k + 1))
      have h2 : StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦ Pψ (Y_seq (k + 1) ω)) :=
        (stronglyMeasurable_comp_finite Pψ (hMC.adapted k)).mono (𝒢.mono (Nat.le_succ k))
      exact h1.sub h2
    exact Integrable.of_bound ((hsm.mono (𝒢.le (k + 1))).aestronglyMeasurable) (2 * M_ψ)
      (ae_of_all μ fun ω ↦ by
        rw [Real.norm_eq_abs, avgRewardMartingaleDiff_apply]
        exact (abs_sub _ _).trans (add_le_add (hψ_bd _) (hPψ_bd _)) |>.trans_eq (by ring))
  · intro k
    have hψ_int : Integrable (fun ω ↦ ψ (Y_seq (k + 2) ω)) μ :=
      Integrable.of_bound
        (((stronglyMeasurable_comp_finite ψ (hMC.adapted (k + 1))).mono
          (𝒢.le (k + 1))).aestronglyMeasurable) M_ψ (ae_of_all μ fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hψ_bd _)
    have hPψ_sm : StronglyMeasurable[𝒢 k] (fun ω ↦ Pψ (Y_seq (k + 1) ω)) :=
      stronglyMeasurable_comp_finite Pψ (hMC.adapted k)
    have hPψ_int : Integrable (fun ω ↦ Pψ (Y_seq (k + 1) ω)) μ :=
      Integrable.of_bound ((hPψ_sm.mono (𝒢.le k)).aestronglyMeasurable) M_ψ
        (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hPψ_bd _)
    have hce := hMC.condExp_eq k ψ hψ_meas
      ⟨M_ψ, fun y ↦ by simpa [Real.norm_eq_abs] using hψ_bd y⟩
    have hce' : μ[fun ω ↦ ψ (Y_seq (k + 2) ω) | 𝒢 k] =ᵐ[μ] fun ω ↦ Pψ (Y_seq (k + 1) ω) :=
      hce.mono fun ω hω ↦ by
        rw [hω]
        exact integral_toKernel_eq_mulVec (isStochasticMatrix_augMatrix hπ hp) ψ (Y_seq (k + 1) ω)
    have hsub : avgRewardMartingaleDiff r hAug Y_seq k =
        (fun ω ↦ ψ (Y_seq (k + 2) ω)) - fun ω ↦ Pψ (Y_seq (k + 1) ω) := by
      ext ω; exact avgRewardMartingaleDiff_apply r hAug Y_seq k ω
    rw [hsub]
    filter_upwards [condExp_sub hψ_int hPψ_int (𝒢 k), hce',
      (condExp_of_stronglyMeasurable (𝒢.le k) hPψ_sm hPψ_int).eventuallyEq] with ω hs h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at hs h1 h2 ⊢
    rw [hs, h1, h2, sub_self]

/-- Strong `𝒢 t`-measurability of `avgTDJ r β S_seq A_seq J₀ t` for any step schedule `β`
whenever `J₀` is `𝒢 0`-measurable and `Y_seq` is adapted to `𝒢`. -/
theorem stronglyMeasurable_avgTDJ {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) (β : ℕ → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} (hJ₀_meas : StronglyMeasurable[𝒢 0] J₀)
    (hAdapted : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)) (t : ℕ) :
    StronglyMeasurable[𝒢 t] (avgTDJ r β S_seq A_seq J₀ t) := by
  induction t with
  | zero => simpa only [avgTDJ_zero] using hJ₀_meas
  | succ t ih =>
    have hr := stronglyMeasurable_reward_of_hMC r hY hAdapted t
    have hfn : avgTDJ r β S_seq A_seq J₀ (t + 1) = fun ω ↦ avgTDJ r β S_seq A_seq J₀ t ω +
        β (t + 1) * (r (S_seq t ω) (A_seq t ω) - avgTDJ r β S_seq A_seq J₀ t ω) :=
      funext (avgTDJ_succ r β S_seq A_seq J₀ t)
    have hstep : StronglyMeasurable[𝒢 t] (avgTDJ r β S_seq A_seq J₀ (t + 1)) := by
      rw [hfn]
      exact ih.add ((hr.sub ih).const_mul (β (t + 1)))
    exact hstep.mono (𝒢.mono (Nat.le_succ t))

/-- Strong `𝒢 n`-measurability of `avgTDErr J_bar S_seq (avgTDJ r β S_seq A_seq J₀) (n + 1)`. -/
theorem stronglyMeasurable_avgTDErr {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Finite S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) (J_bar : ℝ) (β : ℕ → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} (hJ₀_meas : StronglyMeasurable[𝒢 0] J₀)
    (hAdapted : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)) (n : ℕ) :
    StronglyMeasurable[𝒢 n]
      (avgTDErr J_bar S_seq (avgTDJ r β S_seq A_seq J₀) (n + 1)) := by
  have : Fintype S := Fintype.ofFinite S
  have hS := measurable_S_seq_of_hMC hY hAdapted n
  have hJ := stronglyMeasurable_avgTDJ r β S_seq A_seq J₀ Y_seq hY hJ₀_meas hAdapted n
  have hsplit : avgTDErr J_bar S_seq (avgTDJ r β S_seq A_seq J₀) (n + 1) =
      ∑ s₀ : S, fun ω ↦ (S_seq n ⁻¹' {s₀}).indicator (fun _ ↦ (1 : ℝ)) ω •
        ((J_bar - avgTDJ r β S_seq A_seq J₀ n ω) •
          fun s : S ↦ if s = s₀ then (1 : ℝ) else 0) := by
    ext ω s
    simp only [avgTDErr_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hs : s = S_seq n ω
    · rw [Finset.sum_eq_single (S_seq n ω)]
      · simp [hs]
      · intro s₀ _ hs₀; simp [Ne.symm hs₀]
      · intro hmem; exact absurd (Finset.mem_univ (S_seq n ω)) hmem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      refine (Finset.sum_eq_zero fun s₀ _ ↦ ?_).symm
      by_cases h1 : s₀ = S_seq n ω
      · subst h1; simp [hs]
      · simp [Ne.symm h1]
  rw [hsplit]
  refine Finset.stronglyMeasurable_sum (Finset.univ : Finset S) fun s₀ _ ↦ ?_
  have hind : StronglyMeasurable[𝒢 n]
      (fun ω ↦ (S_seq n ⁻¹' {s₀}).indicator (fun _ ↦ (1 : ℝ)) ω) :=
    stronglyMeasurable_const.indicator (hS (measurableSet_singleton s₀))
  have hvec : StronglyMeasurable[𝒢 n]
      (fun ω ↦ (J_bar - avgTDJ r β S_seq A_seq J₀ n ω) •
        fun s : S ↦ if s = s₀ then (1 : ℝ) else 0) :=
    (stronglyMeasurable_const.sub hJ).smul_const _
  exact hind.smul hvec

end MeasurabilityAndMartingale

/-! ### $L^2$ Rate, Almost-Sure Sublinear Decay, and Error Verification -/

section GainRatesAndVerification

private lemma nonempty_action_of_probDist {S A : Type*} [Nonempty S] [Fintype A]
    {π : S → A → ℝ} (hπ : ∀ s, IsProbDist (π s)) : Nonempty A := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀, _⟩ := (hπ s₀).exists_pos
  exact ⟨a₀⟩

private lemma avgRewardMartingaleDiff_memLp_and_bound {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hAug : (augMatrix π p).IsUnichain) (Y_seq : ℕ → Ω → AugEdge π p)
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel (isStochasticMatrix_augMatrix hπ hp).toRowStochastic) μ) :
    ∃ M ≥ 0, (∀ k : ℕ, MemLp (avgRewardMartingaleDiff r hAug Y_seq k) 2 μ) ∧
      (∀ k ω, |avgRewardMartingaleDiff r hAug Y_seq k ω| ≤ M) ∧
      (∀ y : AugEdge π p, |(augMatrix π p *ᵥ augRewardPotential r hAug) y| ≤ M) := by
  have : Nonempty (AugEdge π p) := hAug.nonempty
  let ψ := augRewardPotential r hAug
  let Pψ := augMatrix π p *ᵥ ψ
  let M_ψ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : AugEdge π p ↦ |ψ y|)
  have hM_ψ : 0 ≤ M_ψ :=
    (abs_nonneg _).trans
      (Finset.le_sup' (fun y₀ : AugEdge π p ↦ |ψ y₀|) (Finset.mem_univ (Classical.arbitrary _)))
  have hψ_bd : ∀ y : AugEdge π p, |ψ y| ≤ M_ψ := fun y ↦
    Finset.le_sup' (fun y₀ : AugEdge π p ↦ |ψ y₀|) (Finset.mem_univ y)
  have hPψ_bd : ∀ y : AugEdge π p, |Pψ y| ≤ M_ψ := fun y ↦ by
    dsimp only [Pψ]
    rw [Matrix.mulVec, dotProduct]
    calc |∑ y' : AugEdge π p, augMatrix π p y y' * ψ y'|
        ≤ ∑ y' : AugEdge π p, |augMatrix π p y y' * ψ y'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y' : AugEdge π p, augMatrix π p y y' * |ψ y'| := Finset.sum_congr rfl fun y' _ ↦ by
            rw [abs_mul, abs_of_nonneg (augMatrix_nonneg π p y y')]
      _ ≤ ∑ y' : AugEdge π p, augMatrix π p y y' * M_ψ := Finset.sum_le_sum fun y' _ ↦
            mul_le_mul_of_nonneg_left (hψ_bd y') (augMatrix_nonneg π p y y')
      _ = M_ψ := by
            rw [← Finset.sum_mul, (isStochasticMatrix_augMatrix hπ hp).row_sum y, one_mul]
  have hmd := isMartingaleDifference_avgRewardMartingaleDiff r hπ hp hAug Y_seq hMC
  have hpt : ∀ k ω, |avgRewardMartingaleDiff r hAug Y_seq k ω| ≤ 2 * M_ψ := fun k ω ↦ by
    rw [avgRewardMartingaleDiff_apply]
    exact ((abs_sub _ _).trans (add_le_add (hψ_bd _) (hPψ_bd _))).trans_eq (by ring)
  refine ⟨2 * M_ψ, by positivity, ?_, hpt, fun y ↦ (hPψ_bd y).trans (by linarith)⟩
  intro k
  exact MemLp.of_bound ((hmd.stronglyMeasurable_succ k).mono (𝒢.le (k + 1))).aestronglyMeasurable
    (2 * M_ψ) (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hpt k ω)

private lemma reward_abs_le_sup {S A : Type*} [Finite S] [Nonempty S] [Finite A]
    (hA : Nonempty A) (r : S → A → ℝ) :
    ∃ R ≥ 0, ∀ s a, |r s a| ≤ R := by
  have : Fintype S := Fintype.ofFinite S
  have : Fintype A := Fintype.ofFinite A
  have hne : (Finset.univ : Finset (S × A)).Nonempty :=
    ⟨(Classical.arbitrary S, Classical.arbitrary A), Finset.mem_univ _⟩
  refine ⟨Finset.univ.sup' hne (fun p : S × A ↦ |r p.1 p.2|), ?_, fun s a ↦ ?_⟩
  · exact (abs_nonneg _).trans
      (Finset.le_sup' (fun p : S × A ↦ |r p.1 p.2|) (Finset.mem_univ (Classical.arbitrary _)))
  · exact Finset.le_sup' (fun p : S × A ↦ |r p.1 p.2|) (Finset.mem_univ (s, a))

private lemma abs_avgTDJ_sub_policyAverageCost_le {S A Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hP : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsUnichain)
    (hAug : (augMatrix π p).IsUnichain)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω)) :
    ∃ B ≥ 0, ∀ t ≥ 1, ∀ ω : Ω,
      |avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP| ≤
        (|martingaleSum (avgRewardMartingaleDiff r hAug Y_seq) (t - 1) ω| + B) / (t : ℝ) := by
  have hA : Nonempty A := nonempty_action_of_probDist hπ
  have : Nonempty (AugEdge π p) := hAug.nonempty
  obtain ⟨R, hR, hr_bd⟩ := reward_abs_le_sup hA r
  let Pψ := augMatrix π p *ᵥ augRewardPotential r hAug
  let M_p : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : AugEdge π p ↦ |Pψ y|)
  have hM_p : 0 ≤ M_p := (abs_nonneg _).trans
    (Finset.le_sup' (fun y₀ : AugEdge π p ↦ |Pψ y₀|) (Finset.mem_univ (Classical.arbitrary _)))
  have hPψ_bd : ∀ y : AugEdge π p, |Pψ y| ≤ M_p := fun y ↦
    Finset.le_sup' (fun y₀ : AugEdge π p ↦ |Pψ y₀|) (Finset.mem_univ y)
  refine ⟨R + |policyAverageCost r hP| + 2 * M_p, by positivity, fun t ht ω ↦ ?_⟩
  rw [avgTDJ_sub_policyAverageCost_eq r hπ hp hP hAug S_seq A_seq J₀ Y_seq hY ht ω,
    abs_div, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg t)
  have hrem : |r (S_seq 0 ω) (A_seq 0 ω) - policyAverageCost r hP +
      Pψ (Y_seq 1 ω) - Pψ (Y_seq t ω)| ≤ R + |policyAverageCost r hP| + 2 * M_p := by
    have h1 := abs_sub (r (S_seq 0 ω) (A_seq 0 ω) - policyAverageCost r hP + Pψ (Y_seq 1 ω))
      (Pψ (Y_seq t ω))
    have h2 := abs_add_le (r (S_seq 0 ω) (A_seq 0 ω) - policyAverageCost r hP) (Pψ (Y_seq 1 ω))
    have h3 := abs_sub (r (S_seq 0 ω) (A_seq 0 ω)) (policyAverageCost r hP)
    linarith [hr_bd (S_seq 0 ω) (A_seq 0 ω), hPψ_bd (Y_seq 1 ω), hPψ_bd (Y_seq t ω)]
  exact (abs_add_le _ _).trans (add_le_add_right hrem _)

private lemma aestronglyMeasurable_avgTDJ_pos {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} (hAdapted : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω))
    (μ : Measure Ω) {t : ℕ} (ht : 1 ≤ t) :
    AEStronglyMeasurable (avgTDJ r invStep S_seq A_seq J₀ t) μ := by
  have heq : avgTDJ r invStep S_seq A_seq J₀ t =
      fun ω ↦ (∑ k ∈ Finset.range t, r (S_seq k ω) (A_seq k ω)) * (t : ℝ)⁻¹ := by
    ext ω; rw [avgTDJ_invStep_eq_cesaro r S_seq A_seq J₀ ht ω, div_eq_mul_inv]
  rw [heq]
  have hsum : StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range t, r (S_seq k ω) (A_seq k ω)) := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range t, r (S_seq k ω) (A_seq k ω)) =
        ∑ k ∈ Finset.range t, fun ω ↦ r (S_seq k ω) (A_seq k ω) by
      ext ω; simp only [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum (Finset.range t) fun k _ ↦
      (stronglyMeasurable_reward_of_hMC r hY hAdapted k).mono (𝒢.le k)
  exact (hsum.mul_const (t : ℝ)⁻¹).aestronglyMeasurable

/-- **$L^2$ convergence rate of the gain estimator (`as: second moment`, `icml2025.tex:743`):**
`E[|J_t - \bar{J}_π|^2] ≤ C / t` for every `t ≥ 1`. Proved directly via the Poisson decomposition
on `AugEdge π p` and Hilbert-space martingale-difference orthogonality. -/
theorem avgTDJ_l2_rate {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ)
    (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel (isStochasticMatrix_augMatrix hπ hp).toRowStochastic) μ) :
    let hP := isUnichain_mdpPolicyTransitionMatrix hπ hp hIrr
    ∃ C ≥ 0, ∀ t ≥ 1,
      ∫ ω, (avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP) ^ 2 ∂μ ≤
        C / (t : ℝ) := by
  intro hP
  have hAug := isUnichain_augMatrix hπ hp hIrr
  have : Nonempty A := nonempty_action_of_probDist hπ
  obtain ⟨R, hR, hr_bd⟩ := reward_abs_le_sup this r
  obtain ⟨M, hM, hd_L2, hd_bd, _⟩ :=
    avgRewardMartingaleDiff_memLp_and_bound r hπ hp hAug Y_seq hMC
  obtain ⟨B, hB, hJ_bd⟩ :=
    abs_avgTDJ_sub_policyAverageCost_le r hπ hp hP hAug S_seq A_seq J₀ Y_seq hY
  have hmd := isMartingaleDifference_avgRewardMartingaleDiff r hπ hp hAug Y_seq hMC
  refine ⟨2 * M ^ 2 + 2 * B ^ 2, by positivity, fun t ht ↦ ?_⟩
  have hJ_int : Integrable (fun ω ↦ (avgTDJ r invStep S_seq A_seq J₀ t ω -
      policyAverageCost r hP) ^ 2) μ := by
    have hsm := (aestronglyMeasurable_avgTDJ_pos r S_seq A_seq J₀ Y_seq hY hMC.adapted μ ht).sub
      (stronglyMeasurable_const (b := policyAverageCost r hP)).aestronglyMeasurable
    have hL2 : MemLp (fun ω ↦ avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP)
        2 μ := MemLp.of_bound hsm (R + |policyAverageCost r hP|) (ae_of_all μ fun ω ↦ by
      rw [Real.norm_eq_abs, avgTDJ_invStep_eq_cesaro r S_seq A_seq J₀ ht ω]
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have hsum_le : |∑ k ∈ Finset.range t, r (S_seq k ω) (A_seq k ω)| / (t : ℝ) ≤ R := by
        rw [div_le_iff₀ ht_pos]
        calc |∑ k ∈ Finset.range t, r (S_seq k ω) (A_seq k ω)|
            ≤ ∑ k ∈ Finset.range t, |r (S_seq k ω) (A_seq k ω)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range t, R := Finset.sum_le_sum fun k _ ↦ hr_bd _ _
          _ = R * (t : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      have h1 := abs_sub ((∑ k ∈ Finset.range t, r (S_seq k ω) (A_seq k ω)) / (t : ℝ))
        (policyAverageCost r hP)
      rw [abs_div, abs_of_nonneg ht_pos.le] at h1
      linarith)
    exact hL2.integrable_sq
  let d := avgRewardMartingaleDiff r hAug Y_seq
  have hS_L2 : MemLp (fun ω ↦ martingaleSum d (t - 1) ω) 2 μ := by
    have heq : (fun ω ↦ martingaleSum d (t - 1) ω) =
        fun ω ↦ ∑ k ∈ Finset.range (t - 1), d k ω := by
      ext ω; simp [martingaleSum_def]
    rw [heq]
    exact memLp_finsetSum (Finset.range (t - 1)) fun k _ ↦ hd_L2 k
  have hrhs_int : Integrable (fun ω ↦
      (2 * (martingaleSum d (t - 1) ω) ^ 2 + 2 * B ^ 2) / (t : ℝ) ^ 2) μ :=
    (((hS_L2.integrable_sq.const_mul 2).add (integrable_const _)).div_const _)
  have hpt : ∀ ω, (avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP) ^ 2 ≤
      (2 * (martingaleSum d (t - 1) ω) ^ 2 + 2 * B ^ 2) / (t : ℝ) ^ 2 := fun ω ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hJ_bd t ht ω) 2
    rw [sq_abs, div_pow] at h1
    have h2 : (|martingaleSum d (t - 1) ω| + B) ^ 2 ≤
        2 * (martingaleSum d (t - 1) ω) ^ 2 + 2 * B ^ 2 := by
      nlinarith [sq_nonneg (|martingaleSum d (t - 1) ω| - B), sq_abs (martingaleSum d (t - 1) ω)]
    exact h1.trans (div_le_div_of_nonneg_right h2 (sq_nonneg _))
  have hint_mono := integral_mono hJ_int hrhs_int hpt
  have hpyth : ∫ ω, (martingaleSum d (t - 1) ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.range (t - 1), ∫ ω, (d k ω) ^ 2 ∂μ := by
    have h := hmd.integral_norm_martingaleSum_sq_eq hd_L2 (t - 1)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hsum_bd : ∫ ω, (martingaleSum d (t - 1) ω) ^ 2 ∂μ ≤ (t : ℝ) * M ^ 2 := by
    rw [hpyth]
    calc ∑ k ∈ Finset.range (t - 1), ∫ ω, (d k ω) ^ 2 ∂μ
        ≤ ∑ _k ∈ Finset.range (t - 1), M ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            have hd_sq_int := (hd_L2 k).integrable_sq
            refine (integral_mono hd_sq_int (integrable_const (M ^ 2)) fun ω ↦ ?_).trans_eq
              (by simp)
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd_bd k ω) 2
      _ = ((t - 1 : ℕ) : ℝ) * M ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (t : ℝ) * M ^ 2 := by
            gcongr; exact_mod_cast Nat.sub_le t 1
  have hrhs_eq : ∫ ω, (2 * (martingaleSum d (t - 1) ω) ^ 2 + 2 * B ^ 2) / (t : ℝ) ^ 2 ∂μ =
      (2 * ∫ ω, (martingaleSum d (t - 1) ω) ^ 2 ∂μ + 2 * B ^ 2) / (t : ℝ) ^ 2 := by
    rw [integral_div, integral_add (hS_L2.integrable_sq.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hrhs_eq] at hint_mono
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  calc ∫ ω, (avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP) ^ 2 ∂μ
      ≤ (2 * ∫ ω, (martingaleSum d (t - 1) ω) ^ 2 ∂μ + 2 * B ^ 2) / (t : ℝ) ^ 2 := hint_mono
    _ ≤ (2 * ((t : ℝ) * M ^ 2) + 2 * B ^ 2) / (t : ℝ) ^ 2 := by
          gcongr
    _ ≤ (2 * ((t : ℝ) * M ^ 2) + (t : ℝ) * (2 * B ^ 2)) / (t : ℝ) ^ 2 := by
          exact div_le_div_of_nonneg_right
            (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) ht1)) (sq_nonneg _)
    _ = (2 * M ^ 2 + 2 * B ^ 2) / (t : ℝ) := by
          have ht0 : (t : ℝ) ≠ 0 := ht_pos.ne'
          field_simp [ht0]

/-- **Almost-sure sublinear polynomial rate for the gain estimator (`icml2025.tex:736`):**
for every `δ < 1 / 2`, `t ^ δ * |J_t - \bar{J}_π| → 0` almost surely, proved directly via the
Hilbert-space martingale strong law (`MartingaleNoise`). -/
theorem avgTDJ_ae_rpow_mul_sub_tendsto_zero {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ)
    (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel (isStochasticMatrix_augMatrix hπ hp).toRowStochastic) μ)
    {δ : ℝ} (hδ : δ < 1 / 2) :
    let hP := isUnichain_mdpPolicyTransitionMatrix hπ hp hIrr
    ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℕ ↦ (t : ℝ) ^ δ *
        |avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP|)
      atTop (𝓝 0) := by
  intro hP
  have hAug := isUnichain_augMatrix hπ hp hIrr
  obtain ⟨M, hM, hd_L2, hd_bd, _⟩ :=
    avgRewardMartingaleDiff_memLp_and_bound r hπ hp hAug Y_seq hMC
  obtain ⟨B, hB, hJ_bd⟩ :=
    abs_avgTDJ_sub_policyAverageCost_le r hπ hp hP hAug S_seq A_seq J₀ Y_seq hY
  have hmd := isMartingaleDifference_avgRewardMartingaleDiff r hπ hp hAug Y_seq hMC
  let d := avgRewardMartingaleDiff r hAug Y_seq
  have hbdd : ∃ C : ℝ, ∀ k, ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤ C := ⟨M ^ 2, fun k ↦ by
    simp only [Real.norm_eq_abs, sq_abs]
    refine (integral_mono (hd_L2 k).integrable_sq (integrable_const (M ^ 2))
      fun ω ↦ ?_).trans_eq (by simp)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd_bd k ω) 2⟩
  have hp_gt : 1 / 2 < 1 - δ := by linarith
  have hp_pos : 0 < 1 - δ := by linarith
  have h_slln := hmd.ae_tendsto_rpow_neg_smul_martingaleSum_zero hd_L2 hbdd hp_gt
  have h_rpow_neg_zero : Tendsto (fun t : ℕ ↦ B * (t : ℝ) ^ (-(1 - δ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (-(1 - δ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp_pos).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h0.const_mul B
  filter_upwards [h_slln] with ω hω
  have hω_abs : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 - δ)) * |martingaleSum d m ω|)
      atTop (𝓝 0) := by
    have h1 := hω.norm
    rw [norm_zero] at h1
    refine h1.congr fun m ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs]
  have h_shift : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (-(1 - δ)) * |martingaleSum d (t - 1) ω|)
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hω_abs.congr fun t ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  refine squeeze_zero' (Eventually.of_forall fun t ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg t) δ) (abs_nonneg _))
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    (by simpa only [add_zero] using h_shift.add h_rpow_neg_zero)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hpow_eq : (t : ℝ) ^ δ / (t : ℝ) = (t : ℝ) ^ (-(1 - δ)) := by
    calc (t : ℝ) ^ δ / (t : ℝ)
        = (t : ℝ) ^ δ * (t : ℝ) ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = (t : ℝ) ^ (δ + (-1 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
      _ = (t : ℝ) ^ (-(1 - δ)) := by congr 1; ring
  calc (t : ℝ) ^ δ * |avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP|
      ≤ (t : ℝ) ^ δ * ((|martingaleSum d (t - 1) ω| + B) / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (hJ_bd t ht ω) (Real.rpow_nonneg ht_pos.le δ)
    _ = ((t : ℝ) ^ δ / (t : ℝ)) * (|martingaleSum d (t - 1) ω| + B) := by ring
    _ = (t : ℝ) ^ (-(1 - δ)) * |martingaleSum d (t - 1) ω| + B * (t : ℝ) ^ (-(1 - δ)) := by
          rw [hpow_eq]; ring

/-- Concrete `δ = 2 / 5` sublinear almost-sure decay `(t : ℝ) ^ (2 / 5) * |J_t - \bar{J}_π| → 0`
(`icml2025.tex:736`). -/
theorem avgTDJ_ae_sublinear {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ)
    (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel (isStochasticMatrix_augMatrix hπ hp).toRowStochastic) μ) :
    let hP := isUnichain_mdpPolicyTransitionMatrix hπ hp hIrr
    ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℕ ↦ (t : ℝ) ^ (2 / 5 : ℝ) *
        |avgTDJ r invStep S_seq A_seq J₀ t ω - policyAverageCost r hP|)
      atTop (𝓝 0) :=
  avgTDJ_ae_rpow_mul_sub_tendsto_zero r hπ hp hIrr S_seq A_seq J₀ Y_seq hY hMC
    (by norm_num : (2 / 5 : ℝ) < 1 / 2)

/-- $L^2(\mu)$ membership of `avgTDErr` for all `n ≥ 1`. -/
theorem memLp_avgTDErr {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) (J_bar : ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s))
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hJ₀_meas : StronglyMeasurable[𝒢 0] J₀) (hJ₀_L2 : MemLp J₀ 2 μ)
    (hAdapted : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)) {n : ℕ} (hn : 1 ≤ n) :
    MemLp (avgTDErr J_bar S_seq (avgTDJ r invStep S_seq A_seq J₀) n) 2 μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsm : AEStronglyMeasurable
      (avgTDErr J_bar S_seq (avgTDJ r invStep S_seq A_seq J₀) (m + 1)) μ :=
    ((stronglyMeasurable_avgTDErr r J_bar invStep S_seq A_seq J₀ Y_seq hY
      hJ₀_meas hAdapted m).mono (𝒢.le m)).aestronglyMeasurable
  rcases m with _ | k
  · have hg : MemLp (fun ω ↦ |J_bar| + ‖J₀ ω‖) 2 μ :=
      (memLp_const |J_bar|).add hJ₀_L2.norm
    refine hg.mono' hsm (ae_of_all μ fun ω ↦ ?_)
    rw [norm_avgTDErr_eq, avgTDJ_zero, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by simp)
  · have : Nonempty A := nonempty_action_of_probDist hπ
    obtain ⟨R, _, hr_bd⟩ := reward_abs_le_sup this r
    refine MemLp.of_bound hsm (|J_bar| + R) (ae_of_all μ fun ω ↦ ?_)
    rw [norm_avgTDErr_eq, avgTDJ_invStep_eq_cesaro r S_seq A_seq J₀ (Nat.succ_pos k) ω]
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hsum_le : |∑ j ∈ Finset.range (k + 1), r (S_seq j ω) (A_seq j ω)| /
        ((k + 1 : ℕ) : ℝ) ≤ R := by
      rw [div_le_iff₀ hk_pos]
      calc |∑ j ∈ Finset.range (k + 1), r (S_seq j ω) (A_seq j ω)|
          ≤ ∑ j ∈ Finset.range (k + 1), |r (S_seq j ω) (A_seq j ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (k + 1), R := Finset.sum_le_sum fun j _ ↦ hr_bd _ _
        _ = R * ((k + 1 : ℕ) : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    have h1 := abs_sub J_bar ((∑ j ∈ Finset.range (k + 1), r (S_seq j ω) (A_seq j ω)) /
      ((k + 1 : ℕ) : ℝ))
    rw [abs_div, abs_of_nonneg hk_pos.le] at h1
    linarith

/-- Second-moment decay `E[‖avgTDErr n‖^2] ≤ C / n` for all `n ≥ 1` (`as: second moment`). -/
theorem integral_norm_avgTDErr_sq_le {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ)
    (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hJ₀_meas : StronglyMeasurable[𝒢 0] J₀) (hJ₀_L2 : MemLp J₀ 2 μ)
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel (isStochasticMatrix_augMatrix hπ hp).toRowStochastic) μ) :
    let hP := isUnichain_mdpPolicyTransitionMatrix hπ hp hIrr
    let J_bar := policyAverageCost r hP
    ∃ C ≥ 0, ∀ n ≥ 1,
      ∫ ω, ‖avgTDErr J_bar S_seq (avgTDJ r invStep S_seq A_seq J₀) n ω‖ ^ 2 ∂μ ≤
        C / (n : ℝ) := by
  intro hP J_bar
  obtain ⟨C₁, hC₁, hrate⟩ := avgTDJ_l2_rate r hπ hp hIrr S_seq A_seq J₀ Y_seq hY hMC
  let e₁ := avgTDErr J_bar S_seq (avgTDJ r invStep S_seq A_seq J₀)
  have he₁_L2 : MemLp (e₁ 1) 2 μ :=
    memLp_avgTDErr r J_bar hπ S_seq A_seq J₀ Y_seq hY hJ₀_meas hJ₀_L2 hMC.adapted le_rfl
  let C₀ : ℝ := 2 * |J_bar| ^ 2 + 2 * ∫ ω, ‖J₀ ω‖ ^ 2 ∂μ
  have hC₀ : 0 ≤ C₀ := by
    have hi : 0 ≤ ∫ ω, ‖J₀ ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  refine ⟨max C₀ (2 * C₁), le_max_of_le_left hC₀, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases m with _ | t
  · simp only [Nat.cast_one, div_one]
    have he₁_int : Integrable (fun ω ↦ ‖e₁ 1 ω‖ ^ 2) μ := he₁_L2.norm.integrable_sq
    have hJ₀_int : Integrable (fun ω ↦ ‖J₀ ω‖ ^ 2) μ := hJ₀_L2.norm.integrable_sq
    have hrhs_int : Integrable (fun ω ↦ 2 * |J_bar| ^ 2 + 2 * ‖J₀ ω‖ ^ 2) μ :=
      (integrable_const _).add (hJ₀_int.const_mul 2)
    have hpt : ∀ ω, ‖e₁ 1 ω‖ ^ 2 ≤ 2 * |J_bar| ^ 2 + 2 * ‖J₀ ω‖ ^ 2 := fun ω ↦ by
      rw [norm_avgTDErr_eq, avgTDJ_zero, Real.norm_eq_abs]
      simp only [sq_abs]
      nlinarith [sq_nonneg (J_bar + J₀ ω)]
    have h1 : ∫ ω, ‖e₁ 1 ω‖ ^ 2 ∂μ ≤ C₀ := by
      refine (integral_mono he₁_int hrhs_int hpt).trans_eq ?_
      rw [integral_add (integrable_const _) (hJ₀_int.const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    exact h1.trans (le_max_left C₀ (2 * C₁))
  · have h_eq : (fun ω ↦ ‖e₁ (t + 2) ω‖ ^ 2) =
        fun ω ↦ (avgTDJ r invStep S_seq A_seq J₀ (t + 1) ω - J_bar) ^ 2 := by
      ext ω
      rw [norm_avgTDErr_eq, abs_sub_comm, sq_abs]
    rw [h_eq]
    have hbd := hrate (t + 1) (Nat.succ_pos t)
    have hinv : (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ 2 / ((t + 2 : ℕ) : ℝ) := by
      have ht1 : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
      have ht2 : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (t + 1))
      rw [div_le_div_iff₀ ht1 ht2]
      push_cast
      linarith
    calc ∫ ω, (avgTDJ r invStep S_seq A_seq J₀ (t + 1) ω - J_bar) ^ 2 ∂μ
        ≤ C₁ / ((t + 1 : ℕ) : ℝ) := hbd
      _ = C₁ * (1 / ((t + 1 : ℕ) : ℝ)) := by ring
      _ ≤ C₁ * (2 / ((t + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hinv hC₁
      _ = (2 * C₁) / ((t + 2 : ℕ) : ℝ) := by ring
      _ ≤ max C₀ (2 * C₁) / ((t + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (le_max_right C₀ (2 * C₁)) (Nat.cast_nonneg _)

/-- Almost-sure summability `∑ α_k ‖avgTDErr k‖ < ∞` for every `b > 4 / 5` (`as: total noise`,
`icml2025.tex:739`). -/
theorem summable_skmStep_mul_norm_avgTDErr_ae {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible)
    {b : ℝ} (hb45 : 4 / 5 < b)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ)
    (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel (isStochasticMatrix_augMatrix hπ hp).toRowStochastic) μ) :
    let hP := isUnichain_mdpPolicyTransitionMatrix hπ hp hIrr
    let J_bar := policyAverageCost r hP
    ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k *
      ‖avgTDErr J_bar S_seq (avgTDJ r invStep S_seq A_seq J₀) k ω‖) := by
  intro hP J_bar
  have hb0 : 0 < b := by linarith
  have hsub := avgTDJ_ae_sublinear r hπ hp hIrr S_seq A_seq J₀ Y_seq hY hMC
  filter_upwards [hsub] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  let M : ℕ := max N 1
  rw [← summable_nat_add_iff (M + 1)]
  have hp_gt : (1 : ℝ) < b + 2 / 5 := by linarith
  have hsum_p : Summable (fun m : ℕ ↦ 1 / ((m + M : ℕ) : ℝ) ^ (b + 2 / 5)) :=
    (summable_nat_add_iff M).mpr (Real.summable_one_div_nat_rpow.mpr hp_gt)
  refine hsum_p.of_nonneg_of_le (fun m ↦ mul_nonneg (skmStep_nonneg b _) (norm_nonneg _))
    fun m ↦ ?_
  have hmM : N ≤ m + M := le_trans (le_max_left N 1) (Nat.le_add_left M m)
  have hm1 : 1 ≤ m + M := le_trans (le_max_right N 1) (Nat.le_add_left M m)
  have hm_pos : (0 : ℝ) < (m + M : ℕ) := Nat.cast_pos.mpr hm1
  have hnorm_eq : ‖avgTDErr J_bar S_seq (avgTDJ r invStep S_seq A_seq J₀) (m + (M + 1)) ω‖ =
      |avgTDJ r invStep S_seq A_seq J₀ (m + M) ω - J_bar| := by
    rw [show m + (M + 1) = (m + M) + 1 by omega, norm_avgTDErr_eq, abs_sub_comm]
  have hrate := (hN (m + M) hmM).le
  have hJ_le : |avgTDJ r invStep S_seq A_seq J₀ (m + M) ω - J_bar| ≤
      ((m + M : ℕ) : ℝ) ^ (-(2 / 5 : ℝ)) := by
    have hrpow_pos : 0 < ((m + M : ℕ) : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hm_pos _
    rw [Real.rpow_neg hm_pos.le, ← one_div, le_div_iff₀ hrpow_pos, mul_comm]
    exact hrate
  have hα_le : skmStep b (m + (M + 1)) ≤ ((m + M : ℕ) : ℝ) ^ (-b) := by
    rw [show m + (M + 1) = (m + M) + 1 by omega, skmStep_succ,
      Real.rpow_neg (by positivity), Real.rpow_neg hm_pos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hm_pos b) (Real.rpow_le_rpow hm_pos.le ?_ hb0.le)
    push_cast
    linarith
  rw [hnorm_eq]
  calc skmStep b (m + (M + 1)) * |avgTDJ r invStep S_seq A_seq J₀ (m + M) ω - J_bar|
      ≤ ((m + M : ℕ) : ℝ) ^ (-b) * ((m + M : ℕ) : ℝ) ^ (-(2 / 5 : ℝ)) :=
          mul_le_mul hα_le hJ_le (abs_nonneg _) (Real.rpow_nonneg hm_pos.le (-b))
    _ = ((m + M : ℕ) : ℝ) ^ (-(b + 2 / 5)) := by
          rw [← Real.rpow_add hm_pos]; ring_nf
    _ = 1 / ((m + M : ℕ) : ℝ) ^ (b + 2 / 5) := by
          rw [Real.rpow_neg hm_pos.le, one_div]

end GainRatesAndVerification

/-! ### Main Convergence Theorem for Tabular Average-Reward TD (`thm:avg_rew_td`) -/

section MainTheorem

/-- **Almost-sure convergence of tabular average-reward TD learning (`thm:avg_rew_td`,
`icml2025.tex:679-746`):** under irreducibility of `mdpPolicyTransitionMatrix p (Matrix.of π)`,
learning rates `α_t = (t + 1)^{-b}` (`4 / 5 < b ≤ 1`) and `β_t = 1 / t`, and `L^2`
`𝒢_0`-measurable initialization `(J₀, v₀)`, the tabular iterates `avgTDV` converge almost surely
to a sample-path-dependent fixed point in `{v_π + c • 1 | c ∈ ℝ}`. -/
theorem avgRewardTD_convergence {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible)
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (v₀ : Ω → S → ℝ)
    (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hJ₀_meas : StronglyMeasurable[𝒢 0] J₀) (hJ₀_L2 : MemLp J₀ 2 μ)
    (hv₀_meas : StronglyMeasurable[𝒢 0] v₀) (hv₀_L2 : MemLp v₀ 2 μ)
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel (isStochasticMatrix_augMatrix hπ hp).toRowStochastic) μ) :
    let hP := isUnichain_mdpPolicyTransitionMatrix hπ hp hIrr
    ∀ᵐ ω ∂μ,
      (∃ vStar ∈ {v : S → ℝ | ∃ c : ℝ, v = policyBias r hP + c • (1 : S → ℝ)},
        Tendsto (fun t ↦ avgTDV r (skmStep b) invStep S_seq A_seq J₀ v₀ t ω) atTop
          (𝓝 vStar)) ∧
      (∃ c : ℝ, Tendsto (fun t ↦ avgTDV r (skmStep b) invStep S_seq A_seq J₀ v₀ t ω) atTop
        (𝓝 (policyBias r hP + c • (1 : S → ℝ)))) := by
  intro hP
  let J_bar := policyAverageCost r hP
  let e₁ := avgTDErr J_bar S_seq (avgTDJ r invStep S_seq A_seq J₀)
  have : Nonempty (AugEdge π p) := nonempty_augEdge hπ hp
  have hmain := main_convergence_result
    (E := S → ℝ) (Y := AugEdge π p)
    (isStochasticMatrix_augMatrix hπ hp)
    (isIrreducible_augMatrix hπ hp hIrr)
    (lipschitz_tdUpdateOp r J_bar π p)
    (nonempty_fixedPoints_stationaryOp_tdUpdateOp r hπ hp hIrr)
    hb45 hb1 Y_seq e₁ v₀ hv₀_meas hv₀_L2
    (fun n ↦ stronglyMeasurable_avgTDErr r J_bar invStep S_seq A_seq J₀ Y_seq hY
      hJ₀_meas hMC.adapted n)
    (summable_skmStep_mul_norm_avgTDErr_ae r hπ hp hIrr hb45 S_seq A_seq J₀ Y_seq hY hMC)
    (fun n hn ↦ memLp_avgTDErr r J_bar hπ S_seq A_seq J₀ Y_seq hY hJ₀_meas hJ₀_L2
      hMC.adapted hn)
    (integral_norm_avgTDErr_sq_le r hπ hp hIrr S_seq A_seq J₀ Y_seq hY hJ₀_meas hJ₀_L2 hMC)
    hMC
  have hfix_eq := fixedPoints_stationaryOp_tdUpdateOp r hπ hp hIrr
  filter_upwards [hmain] with ω ⟨vStar, hvStar_mem, hvStar_lim⟩
  have hlim : Tendsto (fun t ↦ avgTDV r (skmStep b) invStep S_seq A_seq J₀ v₀ t ω)
      atTop (𝓝 vStar) :=
    hvStar_lim.congr fun t ↦ (avgTDV_eq_skmIterate r J_bar π p (skmStep b) invStep
      S_seq A_seq J₀ v₀ Y_seq ω (fun k ↦ hY k ω) t).symm
  have hvStar_set : vStar ∈ {v : S → ℝ | ∃ c : ℝ, v = policyBias r hP + c • (1 : S → ℝ)} :=
    hfix_eq ▸ hvStar_mem
  obtain ⟨c, hc⟩ := hvStar_set
  exact ⟨⟨vStar, ⟨c, hc⟩, hlim⟩, ⟨c, hc ▸ hlim⟩⟩

/-- Specialization of `avgRewardTD_convergence` to deterministic initial estimates
`J₀ : ℝ` and `v₀ : S → ℝ`. -/
theorem avgRewardTD_convergence_const {S A Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible)
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : ℝ) (v₀ : S → ℝ)
    (Y_seq : ℕ → Ω → AugEdge π p)
    (hY : ∀ t ω, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω))
    {𝒢 : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel (isStochasticMatrix_augMatrix hπ hp).toRowStochastic) μ) :
    let hP := isUnichain_mdpPolicyTransitionMatrix hπ hp hIrr
    ∀ᵐ ω ∂μ,
      (∃ vStar ∈ {v : S → ℝ | ∃ c : ℝ, v = policyBias r hP + c • (1 : S → ℝ)},
        Tendsto (fun t ↦ avgTDV r (skmStep b) invStep S_seq A_seq (fun _ ↦ J₀) (fun _ ↦ v₀)
          t ω) atTop (𝓝 vStar)) ∧
      (∃ c : ℝ, Tendsto (fun t ↦ avgTDV r (skmStep b) invStep S_seq A_seq (fun _ ↦ J₀)
        (fun _ ↦ v₀) t ω) atTop (𝓝 (policyBias r hP + c • (1 : S → ℝ)))) :=
  avgRewardTD_convergence r hπ hp hIrr hb45 hb1 S_seq A_seq (fun _ ↦ J₀) (fun _ ↦ v₀) Y_seq hY
    stronglyMeasurable_const (memLp_const J₀) stronglyMeasurable_const (memLp_const v₀) hMC

end MainTheorem

end Papers.arxiv_2409_19546
