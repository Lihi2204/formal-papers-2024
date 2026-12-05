module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fnu Hairi, Zifan Zhang, Jia Liu, "Sample
   and Communication Efficient Fully Decentralized MARL Policy Evaluation via a New Approach:
   Local TD update", arXiv:2403.15935, https://arxiv.org/abs/2403.15935. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2403_15935.SingleAgentTD

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Convergence and Complexity Theorems (`arXiv:2403.15935`)

This module proves Lemma 2 (`lem: ave_con`, Eq. 10), Theorem 1 (`thm`, Eq. 11 and L1028–1033), and
the `K = 1` vanilla distributed TD reduction remark (Section 4, L912) from `arXiv:2403.15935`
unconditionally under standard Lean axioms:

1. **Lemma 2 (`avgParam_convergence`, Eq. 10, L998–1010)**: finite-time convergence of the
   agent-averaged iterates `\bar{w}_{L, 0}` of Algorithm 1 for doubly stochastic `A`, via
   `localTDAvg_eq_singleAgent` and `singleAgentTD_avgReward_convergence`.
2. **Theorem 1, Part 1 (`localTD_convergence`, Eq. 11, L1016–1027)**: combines Lemma 1
   (`consensusError_norm_bound`) and Lemma 2 (`avgParam_convergence`) to bound the total
   mean-square error `\mathbb{E}[\sum_{i=1}^N \|w^i_{L,0} - w^*\|^2]`.
3. **Theorem 1, Part 2 (`localTD_sample_communication_complexity`, L1028–1033)**: proves that the
   parameter schedule `\beta(\epsilon) = \Theta(\epsilon \log^{-1}(1/\epsilon))`,
   `K(\epsilon) = \Theta(\epsilon^{-1/2} \log(1/\epsilon))`,
   `L(\epsilon) = \Theta(\epsilon^{-1/2} \log(1/\epsilon))` achieves MSE `\mathcal{O}(\epsilon)`,
   sample complexity `K L = \mathcal{O}(\epsilon^{-1} \log^2(1/\epsilon))`, and communication
   complexity `L = \mathcal{O}(\epsilon^{-1/2} \log(1/\epsilon))` as `\epsilon \to 0^+` (both
   quantitatively on `(0, \epsilon_0]` and via Mathlib's `Asymptotics.IsTheta` /
   `Asymptotics.IsBigO` on `𝓝[>] 0`).
4. **Vanilla distributed TD special case (`localTDW_vanilla_one_step`, Section 4, L912)**: setting
   `K = 1` reduces Algorithm 1 to one consensus aggregation after every single TD step.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter Asymptotics Preorder
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_15935

/-! ### Prefix Dependence and Vanilla Special Case -/

section LocalTDHelpers

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- `localTDW` and `localTDMu` at `(l, k)` depend only on trajectory entries up to `l * K + k`. -/
theorem localTD_congr_le (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (K : ℕ)
    (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    {ω₁ ω₂ : ℕ → S × JointAct Act} {l k : ℕ} (h : ∀ j ≤ l * K + k, ω₁ j = ω₂ j) :
    (∀ i : Fin N, localTDW mdp φ A β K ω₁ w₀ μ₀ l k i = localTDW mdp φ A β K ω₂ w₀ μ₀ l k i) ∧
      (∀ i : Fin N, localTDMu mdp φ A β K ω₁ w₀ μ₀ l k i =
        localTDMu mdp φ A β K ω₂ w₀ μ₀ l k i) := by
  have hinner : ∀ l',
      ((∀ i, localTDW mdp φ A β K ω₁ w₀ μ₀ l' 0 i = localTDW mdp φ A β K ω₂ w₀ μ₀ l' 0 i) ∧
        (∀ i, localTDMu mdp φ A β K ω₁ w₀ μ₀ l' 0 i = localTDMu mdp φ A β K ω₂ w₀ μ₀ l' 0 i)) →
      ∀ k', (∀ j ≤ l' * K + k', ω₁ j = ω₂ j) →
        (∀ i, localTDW mdp φ A β K ω₁ w₀ μ₀ l' k' i = localTDW mdp φ A β K ω₂ w₀ μ₀ l' k' i) ∧
        (∀ i, localTDMu mdp φ A β K ω₁ w₀ μ₀ l' k' i = localTDMu mdp φ A β K ω₂ w₀ μ₀ l' k' i) := by
    intro l' hbase k'
    induction k' with
    | zero => intro _; exact hbase
    | succ k' ih =>
      intro hle
      obtain ⟨hw, hμ⟩ := ih fun j hj ↦ hle j (by omega)
      have ht : ω₁ (l' * K + k') = ω₂ (l' * K + k') := hle _ (by omega)
      have ht1 : ω₁ (l' * K + k' + 1) = ω₂ (l' * K + k' + 1) := hle _ (by omega)
      constructor
      · intro i
        rw [localTDW_step_succ, localTDW_step_succ, hw i, hμ i, ht, ht1]
      · intro i
        rw [localTDMu_step_succ, localTDMu_step_succ, hμ i, ht]
  have hround : ∀ l', (∀ j ≤ l' * K, ω₁ j = ω₂ j) →
      (∀ i, localTDW mdp φ A β K ω₁ w₀ μ₀ l' 0 i = localTDW mdp φ A β K ω₂ w₀ μ₀ l' 0 i) ∧
      (∀ i, localTDMu mdp φ A β K ω₁ w₀ μ₀ l' 0 i = localTDMu mdp φ A β K ω₂ w₀ μ₀ l' 0 i) := by
    intro l'
    induction l' with
    | zero =>
      intro _
      exact ⟨fun i ↦ by rw [localTDW_zero_zero, localTDW_zero_zero],
        fun i ↦ by rw [localTDMu_zero_zero, localTDMu_zero_zero]⟩
    | succ l' ih =>
      intro hle
      have hbase := ih fun j hj ↦ hle j (by
        have : l' * K ≤ (l' + 1) * K := Nat.mul_le_mul_right K (Nat.le_succ l')
        omega)
      have hK := hinner l' hbase K fun j hj ↦ hle j (by
        have : l' * K + K = (l' + 1) * K := (Nat.succ_mul l' K).symm
        omega)
      constructor
      · intro i
        rw [localTDW_succ_zero, localTDW_succ_zero]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hK.1 j]
      · intro i
        rw [localTDMu_succ_zero, localTDMu_succ_zero, hK.2 i]
  exact hinner l (hround l fun j hj ↦ h j (by omega)) k h

/-- **Section 4 Remark (`K = 1`, L912)**: When `K = 1`, Algorithm 1 reduces to vanilla distributed
TD(0), performing one consensus step after every single local TD(0) update. -/
theorem localTDW_vanilla_one_step (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    (ω : ℕ → S × JointAct Act) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (l : ℕ) (i : Fin N) :
    localTDW mdp φ A β 1 ω w₀ μ₀ (l + 1) 0 i =
      ∑ j : Fin N, A i j •
        (tdUpdateStep φ β (mdp.reward j (ω l).1 (ω l).2) (ω l).1 (ω (l + 1)).1
          (localTDW mdp φ A β 1 ω w₀ μ₀ l 0 j) (localTDMu mdp φ A β 1 ω w₀ μ₀ l 0 j)).1 := by
  rw [localTDW_succ_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [localTDW_step_succ]
  simp only [mul_one, add_zero]

end LocalTDHelpers

/-! ### Lemma 2 and Theorem 1: Main Convergence Bound and Complexity Scaling -/

section MainTheorem

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}
variable [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [Nonempty S]
variable [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)]
variable [∀ i, DiscreteMeasurableSpace (Act i)]

/-- **Lemma 2 (`lem: ave_con`, Eq. 10, L998–1010)**: Under Assumptions 1–4, for the agent-averaged
parameter `\bar{w}_{L, 0}` generated by Algorithm 1 with doubly stochastic consensus matrix `A`,
`\mathbb{E}[\|\bar{w}_{L, 0} - w^*\|^2] \le c_2 (1 - c_1 \beta)^{KL - \tau(\beta)}
(\sqrt{\|\bar{w}_{0, 0} - w^*\|^2 + (\bar{\mu}_{0, 0} - J_\pi)^2} + r_{\max}/3)^2
+ c_3 \beta \tau(\beta)` for every `\beta \in (0, \beta_0]` and `K L \ge \tau(\beta)`. -/
theorem avgParam_convergence
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (η rMax : ℝ)
    (hA : IsIrreducibleAperiodic mdp π)
    (hr : HasBoundedRewards mdp rMax)
    (hW : IsConsensusWeightMatrix mdp A η)
    (hφ : IsValidFeatureMap φ) :
    let d := stationaryDist mdp π hA
    let J := steadyStateObj mdp π d
    let wStar := tdFixedPoint mdp π φ d
    ∃ (c₁ c₂ c₃ Cτ β₀ : ℝ) (τ : ℝ → ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < Cτ ∧ 0 < β₀ ∧ β₀ ≤ 1 / 2 ∧
      ∀ β ∈ Set.Ioc (0 : ℝ) β₀,
        1 ≤ τ β ∧ (τ β : ℝ) ≤ Cτ * Real.log (1 / β) ∧
        SatisfiesMixingTime mdp π φ d β (τ β) ∧
        0 < 1 - c₁ * β ∧ 1 - c₁ * β < 1 ∧
        ∀ (s₀ : S) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ) (K L : ℕ),
          τ β ≤ K * L →
          ∫ ω, ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2 ∂trajectoryLaw mdp π s₀ ≤
            c₂ * (1 - c₁ * β) ^ (K * L - τ β) *
                (Real.sqrt
                    (‖(N : ℝ)⁻¹ • (∑ i : Fin N, w₀ i) - wStar‖ ^ 2 +
                      ((N : ℝ)⁻¹ * (∑ i : Fin N, μ₀ i) - J) ^ 2) +
                  rMax / 3) ^ 2 +
              c₃ * β * (τ β : ℝ) := by
  dsimp only
  have hds : A ∈ doublyStochastic ℝ (Fin N) :=
    ((isConsensusWeightMatrix_iff mdp A η).mp hW).2.2.1
  obtain ⟨c₁, c₂, c₃, Cτ, β₀, τ, hc₁, hc₂, hc₃, hCτ, hβ₀, hβ₀_le, hspec⟩ :=
    singleAgentTD_avgReward_convergence mdp π φ rMax hA hr hφ
  refine ⟨c₁, c₂, c₃, Cτ, β₀, τ, hc₁, hc₂, hc₃, hCτ, hβ₀, hβ₀_le, fun β hβ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, hbd⟩ := hspec β hβ
  refine ⟨h1, h2, h3, h4, h5, fun s₀ w₀ μ₀ K L hKL ↦ ?_⟩
  let wBar0 : EuclideanSpace ℝ (Fin n) := (N : ℝ)⁻¹ • ∑ i : Fin N, w₀ i
  let μBar0 : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, μ₀ i
  have hred : ∀ ω, localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 =
      singleAgentW (avgReward mdp) φ β ω wBar0 μBar0 (K * L) := fun ω ↦ by
    have h := (localTDAvg_eq_singleAgent mdp φ A β K ω w₀ μ₀ hds L 0).1
    simpa [wBar0, μBar0, Nat.mul_comm] using h
  simp_rw [hred]
  exact (integral_singleAgentW_sq_le_joint mdp π (avgReward mdp) φ β s₀ wBar0
    (tdFixedPoint mdp π φ (stationaryDist mdp π hA)) μBar0
    (steadyStateObj mdp π (stationaryDist mdp π hA)) (K * L)).trans
    (hbd s₀ wBar0 μBar0 (K * L) hKL)

/-- **Theorem 1, Part 1 (`thm`, Eq. 11, L1016–1027)**: Under Assumptions 1–4 and `N ≥ 2`, there
exist constants `c₁, c₂, c₃, Cτ > 0`, a step-size threshold `β₀ ∈ (0, 1/2]`, and a mixing-time
function `\tau : \mathbb{R} \to \mathbb{N}` with `\tau(\beta) \le C_\tau \log(1/\beta)` such that
for every `\beta \in (0, \beta_0]`, `K \ge 1`, `L : \mathbb{N}` with `K L \ge \tau(\beta)` and
`\beta K < \min(1/2, \eta^{N-1} / (4(1 - \eta^{N-1})))`, and every initial state `s₀` and initial
parameters `(w₀, \mu₀)` with `\forall i, |\mu₀ i| \le r_{\max}`,
`\mathbb{E}[\sum_{i=1}^N \|w^i_{L,0} - w^*\|^2] \le
2 n (\kappa_1 \rho^L \|Q_{0,0}\|_2 + \frac{\kappa_2 \beta K}{1 - \rho})^2 +
2 N (c_2 (1 - c_1 \beta)^{KL - \tau(\beta)}
(\sqrt{\|\bar{w}_{0,0} - w^*\|^2 + (\bar{\mu}_{0,0} - J_\pi)^2} + r_{\max}/3)^2
+ c_3 \beta \tau(\beta))`. -/
theorem localTD_convergence (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin N) (Fin N) ℝ) (η rMax : ℝ)
    (hN : 2 ≤ N)
    (hA : IsIrreducibleAperiodic mdp π)
    (hr : HasBoundedRewards mdp rMax)
    (hW : IsConsensusWeightMatrix mdp A η)
    (hφ : IsValidFeatureMap φ) :
    let d := stationaryDist mdp π hA
    let J := steadyStateObj mdp π d
    let wStar := tdFixedPoint mdp π φ d
    ∃ (c₁ c₂ c₃ Cτ β₀ : ℝ) (τ : ℝ → ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < Cτ ∧ 0 < β₀ ∧ β₀ ≤ 1 / 2 ∧
      ∀ (β : ℝ) (K L : ℕ),
        β ∈ Set.Ioc (0 : ℝ) β₀ →
        1 ≤ K →
        τ β ≤ K * L →
        β * (K : ℝ) < min (1 / 2) (η ^ (N - 1) / (4 * (1 - η ^ (N - 1)))) →
        1 ≤ τ β ∧ (τ β : ℝ) ≤ Cτ * Real.log (1 / β) ∧
        SatisfiesMixingTime mdp π φ d β (τ β) ∧
        0 < 1 - c₁ * β ∧ 1 - c₁ * β < 1 ∧
        0 < consensusRho N K η β ∧ consensusRho N K η β < 1 ∧
        ∀ (s₀ : S) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ),
          (∀ i : Fin N, |μ₀ i| ≤ rMax) →
          ∫ ω, (∑ i : Fin N, ‖localTDW mdp φ A β K ω w₀ μ₀ L 0 i - wStar‖ ^ 2)
              ∂trajectoryLaw mdp π s₀ ≤
            2 * (n : ℝ) *
                (consensusKappa1 N η * consensusRho N K η β ^ L *
                    matL2Norm (initConsensusErrorMatrix w₀) +
                  consensusKappa2 N η rMax * β * (K : ℝ) / (1 - consensusRho N K η β)) ^ 2 +
              2 * (N : ℝ) *
                (c₂ * (1 - c₁ * β) ^ (K * L - τ β) *
                    (Real.sqrt
                        (‖(N : ℝ)⁻¹ • (∑ i : Fin N, w₀ i) - wStar‖ ^ 2 +
                          ((N : ℝ)⁻¹ * (∑ i : Fin N, μ₀ i) - J) ^ 2) +
                      rMax / 3) ^ 2 +
                  c₃ * β * (τ β : ℝ)) := by
  dsimp only
  let d := stationaryDist mdp π hA
  let J := steadyStateObj mdp π d
  let wStar := tdFixedPoint mdp π φ d
  obtain ⟨c₁, c₂, c₃, Cτ, β₀, τ, hc₁, hc₂, hc₃, hCτ, hβ₀, hβ₀_le, havg⟩ :=
    avgParam_convergence mdp π φ A η rMax hA hr hW hφ
  refine ⟨c₁, c₂, c₃, Cτ, β₀, τ, hc₁, hc₂, hc₃, hCτ, hβ₀, hβ₀_le, ?_⟩
  intro β K L hβ hK hKL hβK
  obtain ⟨hτ1, hτlog, hτsat, h1mc₁_pos, h1mc₁_lt1, havg_bd⟩ := havg β hβ
  have hβ_pos : 0 < β := hβ.1
  -- Extract `0 < ρ < 1` from a single dummy call to Lemma 1
  have hρ_bounds : 0 < consensusRho N K η β ∧ consensusRho N K η β < 1 := by
    have hAct_ne : Nonempty (JointAct Act) :=
      ⟨fun i ↦ ((π i (Classical.arbitrary S)).support_nonempty).some⟩
    let ω₀ : ℕ → S × JointAct Act := fun _ ↦ (Classical.arbitrary S, Classical.arbitrary _)
    have hr_pos : 0 < rMax := ((hasBoundedRewards_iff mdp rMax).mp hr).1
    have hlem := consensusError_norm_bound mdp φ A η rMax β K L ω₀
      (fun _ ↦ 0) (fun _ ↦ 0) hN hK hr hW hφ hβ_pos hβK (fun _ ↦ by simpa using hr_pos.le)
    exact ⟨hlem.1, hlem.2.1⟩
  refine ⟨hτ1, hτlog, hτsat, h1mc₁_pos, h1mc₁_lt1, hρ_bounds.1, hρ_bounds.2, ?_⟩
  intro s₀ w₀ μ₀ hμ₀
  let Rcon : ℝ := consensusKappa1 N η * consensusRho N K η β ^ L *
      matL2Norm (initConsensusErrorMatrix w₀) +
    consensusKappa2 N η rMax * β * (K : ℝ) / (1 - consensusRho N K η β)
  have hAct_ne : Nonempty (JointAct Act) := ⟨fun i ↦ ((π i s₀).support_nonempty).some⟩
  let sa₀ : S × JointAct Act := (s₀, Classical.arbitrary (JointAct Act))
  -- Pointwise decomposition `∑_i ‖w^i_{L,0} - w*‖² ≤ 2 n Rcon² + 2 N ‖w̄_{L,0} - w*‖²`
  have hpt : ∀ ω : ℕ → S × JointAct Act,
      (∑ i : Fin N, ‖localTDW mdp φ A β K ω w₀ μ₀ L 0 i - wStar‖ ^ 2) ≤
        2 * (n : ℝ) * Rcon ^ 2 +
          2 * (N : ℝ) * ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2 := fun ω ↦ by
    have hpair : ∀ i : Fin N,
        ‖localTDW mdp φ A β K ω w₀ μ₀ L 0 i - wStar‖ ^ 2 ≤
          2 * ‖consensusErrorVec mdp φ A β K ω w₀ μ₀ L 0 i‖ ^ 2 +
            2 * ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2 := fun i ↦ by
      have heq : localTDW mdp φ A β K ω w₀ μ₀ L 0 i - wStar =
          consensusErrorVec mdp φ A β K ω w₀ μ₀ L 0 i +
            (localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar) := by
        rw [consensusErrorVec_eq]
        abel
      rw [heq]
      have htri := norm_add_le (consensusErrorVec mdp φ A β K ω w₀ μ₀ L 0 i)
        (localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h0 : 0 ≤ (‖consensusErrorVec mdp φ A β K ω w₀ μ₀ L 0 i‖ -
          ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖) ^ 2 := sq_nonneg _
      nlinarith
    have hfrob :
        ∑ i : Fin N, ‖consensusErrorVec mdp φ A β K ω w₀ μ₀ L 0 i‖ ^ 2 ≤
          (n : ℝ) * matL2Norm (consensusErrorMatrix mdp φ A β K ω w₀ μ₀ L 0) ^ 2 := by
      have hsum_eq :
          ∑ i : Fin N, ‖consensusErrorVec mdp φ A β K ω w₀ μ₀ L 0 i‖ ^ 2 =
            ∑ r : Fin n, ∑ i : Fin N, (consensusErrorMatrix mdp φ A β K ω w₀ μ₀ L 0 r i) ^ 2 := by
        simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        rw [Finset.sum_comm]
        simp_rw [consensusErrorMatrix_apply]
      rw [hsum_eq]
      simpa [Fintype.card_fin] using
        sum_sum_sq_le_card_mul_matL2Norm_sq (consensusErrorMatrix mdp φ A β K ω w₀ μ₀ L 0)
    have hcon := (consensusError_norm_bound mdp φ A η rMax β K L ω w₀ μ₀ hN hK hr hW hφ
      hβ_pos hβK hμ₀).2.2
    have hcon_sq : matL2Norm (consensusErrorMatrix mdp φ A β K ω w₀ μ₀ L 0) ^ 2 ≤ Rcon ^ 2 :=
      pow_le_pow_left₀ (matL2Norm_nonneg _) hcon 2
    calc ∑ i : Fin N, ‖localTDW mdp φ A β K ω w₀ μ₀ L 0 i - wStar‖ ^ 2
        ≤ ∑ i : Fin N, (2 * ‖consensusErrorVec mdp φ A β K ω w₀ μ₀ L 0 i‖ ^ 2 +
            2 * ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpair i
      _ = 2 * (∑ i : Fin N, ‖consensusErrorVec mdp φ A β K ω w₀ μ₀ L 0 i‖ ^ 2) +
            2 * (N : ℝ) * ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
          ring
      _ ≤ 2 * ((n : ℝ) * matL2Norm (consensusErrorMatrix mdp φ A β K ω w₀ μ₀ L 0) ^ 2) +
            2 * (N : ℝ) * ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2 := by linarith
      _ ≤ 2 * (n : ℝ) * Rcon ^ 2 +
            2 * (N : ℝ) * ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2 := by
          have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
  -- Integrability via `frestrictLe (L * K)`
  have hint_lhs : Integrable
      (fun ω ↦ ∑ i : Fin N, ‖localTDW mdp φ A β K ω w₀ μ₀ L 0 i - wStar‖ ^ 2)
      (trajectoryLaw mdp π s₀) := by
    have heq : (fun ω ↦ ∑ i : Fin N, ‖localTDW mdp φ A β K ω w₀ μ₀ L 0 i - wStar‖ ^ 2) =
        fun ω ↦ ∑ i : Fin N,
          ‖localTDW mdp φ A β K (extendPrefix (L * K) sa₀ (frestrictLe (L * K) ω))
            w₀ μ₀ L 0 i - wStar‖ ^ 2 := by
      funext ω
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := (localTD_congr_le mdp φ A β K w₀ μ₀ (l := L) (k := 0)
        (ω₁ := ω) (ω₂ := extendPrefix (L * K) sa₀ (frestrictLe (L * K) ω))
        fun j hj ↦ (extendPrefix_frestrictLe (L * K) sa₀ ω (by omega)).symm).1 i
      rw [hc]
    rw [heq]
    exact integrable_comp_frestrictLe (trajectoryLaw mdp π s₀) (L * K)
      (fun p ↦ ∑ i : Fin N,
        ‖localTDW mdp φ A β K (extendPrefix (L * K) sa₀ p) w₀ μ₀ L 0 i - wStar‖ ^ 2)
  have hint_avg : Integrable
      (fun ω ↦ ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2)
      (trajectoryLaw mdp π s₀) := by
    have heq : (fun ω ↦ ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2) =
        fun ω ↦ ‖localTDAvgW mdp φ A β K (extendPrefix (L * K) sa₀ (frestrictLe (L * K) ω))
          w₀ μ₀ L 0 - wStar‖ ^ 2 := by
      funext ω
      have hc := (localTD_congr_le mdp φ A β K w₀ μ₀ (l := L) (k := 0)
        (ω₁ := ω) (ω₂ := extendPrefix (L * K) sa₀ (frestrictLe (L * K) ω))
        fun j hj ↦ (extendPrefix_frestrictLe (L * K) sa₀ ω (by omega)).symm).1
      simp only [localTDAvgW_eq]
      rw [Finset.sum_congr rfl fun i _ ↦ hc i]
    rw [heq]
    exact integrable_comp_frestrictLe (trajectoryLaw mdp π s₀) (L * K)
      (fun p ↦ ‖localTDAvgW mdp φ A β K (extendPrefix (L * K) sa₀ p) w₀ μ₀ L 0 - wStar‖ ^ 2)
  have hint_rhs : Integrable
      (fun ω ↦ 2 * (n : ℝ) * Rcon ^ 2 +
        2 * (N : ℝ) * ‖localTDAvgW mdp φ A β K ω w₀ μ₀ L 0 - wStar‖ ^ 2)
      (trajectoryLaw mdp π s₀) :=
    (integrable_const _).add (hint_avg.const_mul _)
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add (integrable_const _) (hint_avg.const_mul _), integral_const,
    integral_const_mul] at hint_mono
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hint_mono
  have h2 := havg_bd s₀ w₀ μ₀ K L hKL
  have hN_nn : 0 ≤ 2 * (N : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h2 hN_nn
  linarith

omit [DecidableEq S] in
/-- **Theorem 1, Part 2 (`thm`, L1028–1033)**: Under Assumptions 1–4, `N ≥ 2`, and bounded initial
reward trackers `\forall i, |\mu₀ i| \le r_{\max}`, choosing the schedules
`\beta(\epsilon) = \Theta(\epsilon \log^{-1}(1/\epsilon))`,
`K(\epsilon) = \Theta(\epsilon^{-1/2} \log(1/\epsilon))`, and
`L(\epsilon) = \Theta(\epsilon^{-1/2} \log(1/\epsilon))` yields mean-square error
`\mathcal{O}(\epsilon)`, sample complexity `K L = \mathcal{O}(\epsilon^{-1} \log^2(1/\epsilon))`,
and communication complexity `L = \mathcal{O}(\epsilon^{-1/2} \log(1/\epsilon))` as
`\epsilon \to 0^+`. -/
theorem localTD_sample_communication_complexity (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (φ : S → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin N) (Fin N) ℝ) (η rMax : ℝ)
    (hN : 2 ≤ N)
    (hA : IsIrreducibleAperiodic mdp π)
    (hr : HasBoundedRewards mdp rMax)
    (hW : IsConsensusWeightMatrix mdp A η)
    (hφ : IsValidFeatureMap φ)
    (s₀ : S) (w₀ : Fin N → EuclideanSpace ℝ (Fin n)) (μ₀ : Fin N → ℝ)
    (hμ₀ : ∀ i : Fin N, |μ₀ i| ≤ rMax) :
    let d := stationaryDist mdp π hA
    let wStar := tdFixedPoint mdp π φ d
    ∃ (β : ℝ → ℝ) (K L : ℝ → ℕ) (ε₀ M_err M_samp M_comm : ℝ),
      0 < ε₀ ∧ 0 < M_err ∧ 0 < M_samp ∧ 0 < M_comm ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
        0 < β ε ∧ 1 ≤ K ε ∧ 1 ≤ L ε ∧
        ∫ ω, (∑ i : Fin N, ‖localTDW mdp φ A (β ε) (K ε) ω w₀ μ₀ (L ε) 0 i - wStar‖ ^ 2)
            ∂trajectoryLaw mdp π s₀ ≤ M_err * ε ∧
        ((K ε * L ε : ℕ) : ℝ) ≤ M_samp * ((1 / ε) * Real.log (1 / ε) ^ 2) ∧
        (L ε : ℝ) ≤ M_comm * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))) ∧
      (β =Θ[𝓝[>] (0 : ℝ)] fun ε ↦ ε * (Real.log (1 / ε))⁻¹) ∧
      ((fun ε ↦ (K ε : ℝ)) =Θ[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) ∧
      ((fun ε ↦ (L ε : ℝ)) =Θ[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) ∧
      ((fun ε ↦ ∫ ω, (∑ i : Fin N, ‖localTDW mdp φ A (β ε) (K ε) ω w₀ μ₀ (L ε) 0 i - wStar‖ ^ 2)
          ∂trajectoryLaw mdp π s₀) =O[𝓝[>] (0 : ℝ)] fun ε ↦ ε) ∧
      ((fun ε ↦ ((K ε * L ε : ℕ) : ℝ)) =O[𝓝[>] (0 : ℝ)]
        fun ε ↦ (1 / ε) * Real.log (1 / ε) ^ 2) ∧
      ((fun ε ↦ (L ε : ℝ)) =O[𝓝[>] (0 : ℝ)]
        fun ε ↦ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) := by
  classical
  dsimp only
  let d := stationaryDist mdp π hA
  let J := steadyStateObj mdp π d
  let wStar := tdFixedPoint mdp π φ d
  obtain ⟨c₁, c₂, c₃, Cτ, β₀, τ, hc₁, hc₂, hc₃, hCτ, hβ₀, hβ₀_le, hmain⟩ :=
    localTD_convergence mdp π φ A η rMax hN hA hr hW hφ
  obtain ⟨hη_pos, -, -, -, -⟩ := (isConsensusWeightMatrix_iff mdp A η).mp hW
  have hη_half : η ≤ 1 / 2 := eta_le_half_of_consensus mdp A η hN hW
  let x : ℝ := η ^ (N - 1)
  have hx_pos : 0 < x := pow_pos hη_pos (N - 1)
  have hx_le_half : x ≤ 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ (N - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact (pow_le_pow_left₀ hη_pos.le hη_half (N - 1)).trans (by simpa using h1)
  have h1mx_pos : 0 < 1 - x := by linarith
  let CL : ℝ := max 1 (max (2 / x) (2 / c₁))
  have hCL_ge1 : 1 ≤ CL := le_max_left _ _
  have hCL_pos : 0 < CL := lt_of_lt_of_le one_pos hCL_ge1
  have hCL_x : 2 / x ≤ CL := (le_max_left _ _).trans (le_max_right _ _)
  have hCL_c₁ : 2 / c₁ ≤ CL := (le_max_right _ _).trans (le_max_right _ _)
  let δcon : ℝ := min (1 / 2) (x / (4 * (1 - x)))
  have hδcon_pos : 0 < δcon := lt_min (by norm_num) (by positivity)
  let ε₀ : ℝ := min (Real.exp (-2)) (min (2 * β₀) (min ((δcon / 4) ^ 2) (CL / (4 * Cτ))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (Real.exp_pos _) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let β : ℝ → ℝ := fun ε ↦ ε / Real.log (1 / ε)
  let K : ℝ → ℕ := fun ε ↦ Nat.ceil (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))
  let L : ℝ → ℕ := fun ε ↦ Nat.ceil (CL * ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))
  let κ₁ : ℝ := consensusKappa1 N η
  let κ₂ : ℝ := consensusKappa2 N η rMax
  have hrMax_pos : 0 < rMax := ((hasBoundedRewards_iff mdp rMax).mp hr).1
  have hκ₁_nn : 0 ≤ κ₁ := by
    dsimp only [κ₁]
    rw [consensusKappa1_eq]
    have : 0 ≤ (η ^ (N - 1))⁻¹ := inv_nonneg.mpr hx_pos.le
    positivity
  have hκ₂_nn : 0 ≤ κ₂ := by
    dsimp only [κ₂]
    rw [consensusKappa2_eq]
    have : 0 ≤ (η ^ (N - 1))⁻¹ := inv_nonneg.mpr hx_pos.le
    positivity
  let initRad : ℝ :=
    (Real.sqrt (‖(N : ℝ)⁻¹ • (∑ i : Fin N, w₀ i) - wStar‖ ^ 2 +
      ((N : ℝ)⁻¹ * (∑ i : Fin N, μ₀ i) - J) ^ 2) + rMax / 3) ^ 2
  have hinitRad_nn : 0 ≤ initRad := sq_nonneg _
  let M_err : ℝ :=
    4 * (n : ℝ) * (κ₁ * matL2Norm (initConsensusErrorMatrix w₀)) ^ 2 +
      4 * (n : ℝ) * (4 * κ₂ / x) ^ 2 +
      2 * (N : ℝ) * (c₂ * initRad + 2 * c₃ * Cτ) + 1
  let M_samp : ℝ := 4 * CL
  let M_comm : ℝ := 2 * CL
  have hM_err_pos : 0 < M_err := by
    have ha : 0 ≤ 4 * (n : ℝ) * (κ₁ * matL2Norm (initConsensusErrorMatrix w₀)) ^ 2 := by positivity
    have hb : 0 ≤ 4 * (n : ℝ) * (4 * κ₂ / x) ^ 2 := by positivity
    have hc : 0 ≤ 2 * (N : ℝ) * (c₂ * initRad + 2 * c₃ * Cτ) := by positivity
    dsimp only [M_err]; linarith
  have hM_samp_pos : 0 < M_samp := by dsimp only [M_samp]; positivity
  have hM_comm_pos : 0 < M_comm := by dsimp only [M_comm]; positivity
  -- Key quantitative properties on `Ioc 0 ε₀`
  have hIoc_props : ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      0 < β ε ∧ 1 ≤ K ε ∧ 1 ≤ L ε ∧
      ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) ≤ (K ε : ℝ) ∧
      (K ε : ℝ) ≤ 2 * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) ∧
      CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) ≤ (L ε : ℝ) ∧
      (L ε : ℝ) ≤ 2 * CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) ∧
      ∫ ω, (∑ i : Fin N, ‖localTDW mdp φ A (β ε) (K ε) ω w₀ μ₀ (L ε) 0 i - wStar‖ ^ 2)
          ∂trajectoryLaw mdp π s₀ ≤ M_err * ε ∧
      ((K ε * L ε : ℕ) : ℝ) ≤ M_samp * ((1 / ε) * Real.log (1 / ε) ^ 2) ∧
      (L ε : ℝ) ≤ M_comm * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) := by
    intro ε ⟨hε_pos, hε_le⟩
    have hε_exp2 : ε ≤ Real.exp (-2) := hε_le.trans (min_le_left _ _)
    have hε_2β₀ : ε ≤ 2 * β₀ := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε_δ : ε ≤ (δcon / 4) ^ 2 :=
      hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hε_CL : ε ≤ CL / (4 * Cτ) :=
      hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlog_ge2 : 2 ≤ Real.log (1 / ε) := by
      have h1 : Real.exp 2 ≤ 1 / ε := by
        rw [le_div_iff₀ hε_pos]
        have hmul := mul_le_mul_of_nonneg_left hε_exp2 (Real.exp_pos 2).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 2) h1
    have hlog_pos : 0 < Real.log (1 / ε) := by linarith
    have hε_le1 : ε ≤ 1 := by
      have : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := by
      calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε_le1
        _ = 1 := Real.sqrt_one
    have hrpow_eq : ε ^ (-(1 / 2 : ℝ)) = (Real.sqrt ε)⁻¹ := by
      rw [Real.rpow_neg hε_pos.le, ← Real.sqrt_eq_rpow]
    have hrpow_ge1 : 1 ≤ ε ^ (-(1 / 2 : ℝ)) := by
      rw [hrpow_eq]
      exact one_le_inv₀ hsqrt_pos |>.mpr hsqrt_le1
    have hrpow_pos : 0 < ε ^ (-(1 / 2 : ℝ)) := by linarith only [hrpow_ge1]
    have hK_arg_ge1 : 1 ≤ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) := by
      nlinarith only [hrpow_ge1, hlog_ge2]
    have hK_lb : ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) ≤ (K ε : ℝ) := Nat.le_ceil _
    have hK_ub : (K ε : ℝ) ≤ 2 * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) := by
      have h1 : (K ε : ℝ) ≤ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      linarith only [h1, hK_arg_ge1]
    have hK_ge1 : 1 ≤ K ε := by
      have : (1 : ℝ) ≤ (K ε : ℝ) := hK_arg_ge1.trans hK_lb
      exact_mod_cast this
    have hL_arg_ge1 : 1 ≤ CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) := by
      nlinarith only [hCL_ge1, hK_arg_ge1]
    have hL_lb : CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) ≤ (L ε : ℝ) := by
      have h := Nat.le_ceil (CL * ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))
      simpa [L, mul_assoc] using h
    have hL_ub : (L ε : ℝ) ≤ 2 * CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) := by
      have h1 : (L ε : ℝ) ≤ CL * ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : CL * ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) =
          CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) := mul_assoc _ _ _
      linarith only [h1, h2, hL_arg_ge1]
    have hL_ge1 : 1 ≤ L ε := by
      have : (1 : ℝ) ≤ (L ε : ℝ) := hL_arg_ge1.trans hL_lb
      exact_mod_cast this
    have hβ_pos : 0 < β ε := div_pos hε_pos hlog_pos
    have hβ_le_β₀ : β ε ≤ β₀ := by
      have h1 : ε / Real.log (1 / ε) ≤ ε / 2 :=
        div_le_div_of_nonneg_left hε_pos.le two_pos hlog_ge2
      dsimp only [β]; linarith only [h1, hε_2β₀]
    have hβK_le_2sqrt : β ε * (K ε : ℝ) ≤ 2 * Real.sqrt ε := by
      have hmul := mul_le_mul_of_nonneg_left hK_ub hβ_pos.le
      have hsimp : β ε * (2 * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))) = 2 * Real.sqrt ε := by
        dsimp only [β]
        rw [hrpow_eq]
        have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
        field_simp [hlog_pos.ne', hsqrt_pos.ne']
        linarith only [hsq]
      linarith only [hmul, hsimp]
    have hsqrt_le_δ : Real.sqrt ε ≤ δcon / 4 := by
      calc Real.sqrt ε ≤ Real.sqrt ((δcon / 4) ^ 2) := Real.sqrt_le_sqrt hε_δ
        _ = δcon / 4 := Real.sqrt_sq (by positivity)
    have hβK_lt_δ : β ε * (K ε : ℝ) < δcon := by
      linarith only [hβK_le_2sqrt, hsqrt_le_δ, hδcon_pos]
    have hlog_inv_β : Real.log (1 / β ε) ≤ 2 * Real.log (1 / ε) := by
      have hlog_le_inv : Real.log (1 / ε) ≤ 1 / ε := by
        have h := Real.log_le_sub_one_of_pos (div_pos one_pos hε_pos)
        linarith only [h]
      have h1 : 1 / β ε ≤ (1 / ε) ^ 2 := by
        have heq : 1 / β ε = (1 / ε) * Real.log (1 / ε) := by
          dsimp only [β]; field_simp [hε_pos.ne', hlog_pos.ne']
        rw [heq, sq]
        exact mul_le_mul_of_nonneg_left hlog_le_inv (by positivity)
      calc Real.log (1 / β ε) ≤ Real.log ((1 / ε) ^ 2) :=
            Real.log_le_log (div_pos one_pos hβ_pos) h1
        _ = 2 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_num
    -- Verify `τ (β ε) ≤ K ε * L ε`
    have hKL_lb : CL * (1 / ε) * Real.log (1 / ε) ^ 2 ≤ (K ε : ℝ) * (L ε : ℝ) := by
      have hprod : (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) *
          (CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))) ≤ (K ε : ℝ) * (L ε : ℝ) :=
        mul_le_mul hK_lb hL_lb (by positivity) (by positivity)
      have hrew : (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) *
          (CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))) =
          CL * (1 / ε) * Real.log (1 / ε) ^ 2 := by
        rw [hrpow_eq]
        have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
        field_simp [hε_pos.ne', hsqrt_pos.ne']
        rw [hsq]
      linarith only [hprod, hrew]
    have hKL_ub : ((K ε * L ε : ℕ) : ℝ) ≤ M_samp * ((1 / ε) * Real.log (1 / ε) ^ 2) := by
      rw [Nat.cast_mul]
      have hprod : (K ε : ℝ) * (L ε : ℝ) ≤
          (2 * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))) *
            (2 * CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))) :=
        mul_le_mul hK_ub hL_ub (Nat.cast_nonneg _) (by positivity)
      have hrew : (2 * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))) *
            (2 * CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))) =
          M_samp * ((1 / ε) * Real.log (1 / ε) ^ 2) := by
        dsimp only [M_samp]
        rw [hrpow_eq]
        have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
        field_simp [hε_pos.ne', hsqrt_pos.ne']
        rw [hsq]; ring
      linarith only [hprod, hrew]
    -- Apply Theorem 1 Part 1 once we establish `τ (β ε) ≤ K ε * L ε`
    have hτ_le_2Cτ : (τ (β ε) : ℝ) ≤ 2 * Cτ * Real.log (1 / ε) := by
      -- Pull `τ` bound from `hmain` using `L' = τ (β ε)` first
      have hKτ : τ (β ε) ≤ K ε * τ (β ε) :=
        Nat.le_mul_of_pos_left (τ (β ε)) (by omega)
      have hτ_aux := hmain (β ε) (K ε) (τ (β ε)) ⟨hβ_pos, hβ_le_β₀⟩ hK_ge1 hKτ hβK_lt_δ
      have hlog_bd := hτ_aux.2.1
      calc (τ (β ε) : ℝ) ≤ Cτ * Real.log (1 / β ε) := hlog_bd
        _ ≤ Cτ * (2 * Real.log (1 / ε)) := mul_le_mul_of_nonneg_left hlog_inv_β hCτ.le
        _ = 2 * Cτ * Real.log (1 / ε) := by ring
    have hτ_le_half_KL : (τ (β ε) : ℝ) ≤ (1 / 2 : ℝ) * (CL * (1 / ε) * Real.log (1 / ε) ^ 2) := by
      have h1 : 4 * Cτ * ε ≤ CL := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * Cτ)).mp hε_CL
        linarith only [this]
      have h2 : 4 * Cτ * ε ≤ CL * Real.log (1 / ε) := by
        nlinarith only [h1, hCL_pos, hlog_ge2]
      have h3 : 2 * Cτ * Real.log (1 / ε) ≤
          (1 / 2 : ℝ) * (CL * (1 / ε) * Real.log (1 / ε) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ Real.log (1 / ε) / (2 * ε))
        have hlhs : 4 * Cτ * ε * (Real.log (1 / ε) / (2 * ε)) = 2 * Cτ * Real.log (1 / ε) := by
          field_simp [hε_pos.ne']; ring
        have hrhs : CL * Real.log (1 / ε) * (Real.log (1 / ε) / (2 * ε)) =
            (1 / 2 : ℝ) * (CL * (1 / ε) * Real.log (1 / ε) ^ 2) := by
          field_simp [hε_pos.ne']
        linarith only [hmul, hlhs, hrhs]
      linarith only [hτ_le_2Cτ, h3]
    have hKL_ge_τ : τ (β ε) ≤ K ε * L ε := by
      have hR : (τ (β ε) : ℝ) ≤ ((K ε * L ε : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        have h0 : 0 ≤ CL * (1 / ε) * Real.log (1 / ε) ^ 2 := by positivity
        linarith only [hτ_le_half_KL, hKL_lb, h0]
      exact_mod_cast hR
    obtain ⟨_, _, _, h1mc₁_pos, _, hρ_pos, hρ_lt1, hthm⟩ :=
      hmain (β ε) (K ε) (L ε) ⟨hβ_pos, hβ_le_β₀⟩ hK_ge1 hKL_ge_τ hβK_lt_δ
    have hmse_raw := hthm s₀ w₀ μ₀ hμ₀
    -- Bound `1 - ρ ≥ x / 2` and `ρ ^ (L ε) ≤ ε`
    have hρ_le : consensusRho N (K ε) η (β ε) ≤ 1 - x / 2 := by
      rw [consensusRho_eq]
      have hβK_x : β ε * (K ε : ℝ) ≤ x / (8 * (1 - x)) := by
        have h1 : δcon ≤ x / (4 * (1 - x)) := min_le_right _ _
        have h2 : β ε * (K ε : ℝ) ≤ δcon / 2 := by linarith only [hβK_le_2sqrt, hsqrt_le_δ]
        have h3 : δcon / 2 ≤ x / (8 * (1 - x)) := by
          have hdiv := div_le_div_of_nonneg_right h1 two_pos.le
          have heq : x / (4 * (1 - x)) / 2 = x / (8 * (1 - x)) := by
            field_simp [h1mx_pos.ne']
            ring
          linarith only [hdiv, heq]
        linarith only [h2, h3]
      have hmul : 4 * (β ε * (K ε : ℝ)) * (1 - x) ≤ x / 2 := by
        have h := (le_div_iff₀ (by positivity : 0 < 8 * (1 - x))).mp hβK_x
        linarith only [h]
      change (1 + 4 * β ε * (K ε : ℝ)) * (1 - x) ≤ 1 - x / 2
      nlinarith only [hmul]
    have h1mρ_ge : x / 2 ≤ 1 - consensusRho N (K ε) η (β ε) := by linarith only [hρ_le]
    have hρ_pow_le : consensusRho N (K ε) η (β ε) ^ L ε ≤ ε := by
      have hbase : consensusRho N (K ε) η (β ε) ≤ Real.exp (-(x / 2)) := by
        have h1 := Real.add_one_le_exp (-(x / 2))
        linarith only [hρ_le, h1]
      have hpow1 : consensusRho N (K ε) η (β ε) ^ L ε ≤ Real.exp (-(x / 2) * (L ε : ℝ)) := by
        calc consensusRho N (K ε) η (β ε) ^ L ε
            ≤ (Real.exp (-(x / 2))) ^ L ε := pow_le_pow_left₀ hρ_pos.le hbase (L ε)
          _ = Real.exp ((L ε : ℝ) * (-(x / 2))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-(x / 2) * (L ε : ℝ)) := by ring_nf
      have hexp_le : -(x / 2) * (L ε : ℝ) ≤ -Real.log (1 / ε) := by
        have hL_log : (2 / x) * Real.log (1 / ε) ≤ (L ε : ℝ) := by
          have h1 : (2 / x) * Real.log (1 / ε) ≤ CL * (1 * Real.log (1 / ε)) := by
            have := mul_le_mul_of_nonneg_right hCL_x hlog_pos.le
            linarith only [this]
          have h2 : CL * (1 * Real.log (1 / ε)) ≤ CL * (ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_ge1 hlog_pos.le) hCL_pos.le
          linarith only [h1, h2, hL_lb]
        have hmul := mul_le_mul_of_nonneg_left hL_log (by positivity : 0 ≤ x / 2)
        have hsimp : x / 2 * (2 / x * Real.log (1 / ε)) = Real.log (1 / ε) := by
          field_simp [hx_pos.ne']
        linarith only [hmul, hsimp]
      calc consensusRho N (K ε) η (β ε) ^ L ε
          ≤ Real.exp (-(x / 2) * (L ε : ℝ)) := hpow1
        _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr hexp_le
        _ = ε := by
            rw [Real.exp_neg, Real.exp_log (div_pos one_pos hε_pos), one_div, inv_inv]
    -- Bound `(1 - c₁ β ε) ^ (K ε * L ε - τ (β ε)) ≤ ε`
    have hdecay_le : (1 - c₁ * β ε) ^ (K ε * L ε - τ (β ε)) ≤ ε := by
      have hbase : 1 - c₁ * β ε ≤ Real.exp (-(c₁ * β ε)) := by
        have h1 := Real.add_one_le_exp (-(c₁ * β ε))
        linarith only [h1]
      have hpow1 : (1 - c₁ * β ε) ^ (K ε * L ε - τ (β ε)) ≤
          Real.exp (-(c₁ * β ε) * ((K ε * L ε - τ (β ε) : ℕ) : ℝ)) := by
        calc (1 - c₁ * β ε) ^ (K ε * L ε - τ (β ε))
            ≤ (Real.exp (-(c₁ * β ε))) ^ (K ε * L ε - τ (β ε)) :=
              pow_le_pow_left₀ h1mc₁_pos.le hbase _
          _ = Real.exp (((K ε * L ε - τ (β ε) : ℕ) : ℝ) * (-(c₁ * β ε))) :=
              (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-(c₁ * β ε) * ((K ε * L ε - τ (β ε) : ℕ) : ℝ)) := by ring_nf
      have hdiff_ge : (1 / 2 : ℝ) * (CL * (1 / ε) * Real.log (1 / ε) ^ 2) ≤
          ((K ε * L ε - τ (β ε) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hKL_ge_τ, Nat.cast_mul]
        linarith only [hKL_lb, hτ_le_half_KL]
      have hexp_le : -(c₁ * β ε) * ((K ε * L ε - τ (β ε) : ℕ) : ℝ) ≤ -Real.log (1 / ε) := by
        have h1 : Real.log (1 / ε) ≤
            (c₁ * β ε) * ((1 / 2 : ℝ) * (CL * (1 / ε) * Real.log (1 / ε) ^ 2)) := by
          have hrew : (c₁ * β ε) * ((1 / 2 : ℝ) * (CL * (1 / ε) * Real.log (1 / ε) ^ 2)) =
              (c₁ * CL / 2) * Real.log (1 / ε) := by
            dsimp only [β]; field_simp [hε_pos.ne', hlog_pos.ne']
          rw [hrew]
          have hCL1 : 1 ≤ c₁ * CL / 2 := by
            have := mul_le_mul_of_nonneg_left hCL_c₁ hc₁.le
            have hsimp : c₁ * (2 / c₁) = 2 := by field_simp [hc₁.ne']
            linarith only [this, hsimp]
          nlinarith only [hCL1, hlog_pos]
        have h2 := mul_le_mul_of_nonneg_left hdiff_ge (mul_nonneg hc₁.le hβ_pos.le)
        linarith only [h1, h2]
      calc (1 - c₁ * β ε) ^ (K ε * L ε - τ (β ε))
          ≤ Real.exp (-(c₁ * β ε) * ((K ε * L ε - τ (β ε) : ℕ) : ℝ)) := hpow1
        _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr hexp_le
        _ = ε := by
            rw [Real.exp_neg, Real.exp_log (div_pos one_pos hε_pos), one_div, inv_inv]
    -- Bound consensus term squared and `β ε * τ (β ε)`
    have hcon_term :
        (κ₁ * consensusRho N (K ε) η (β ε) ^ L ε * matL2Norm (initConsensusErrorMatrix w₀) +
            κ₂ * β ε * (K ε : ℝ) / (1 - consensusRho N (K ε) η (β ε))) ^ 2 ≤
          2 * (κ₁ * matL2Norm (initConsensusErrorMatrix w₀)) ^ 2 * ε +
            2 * (4 * κ₂ / x) ^ 2 * ε := by
      let a1 := κ₁ * consensusRho N (K ε) η (β ε) ^ L ε * matL2Norm (initConsensusErrorMatrix w₀)
      let a2 := κ₂ * β ε * (K ε : ℝ) / (1 - consensusRho N (K ε) η (β ε))
      have ha1_le : a1 ≤ κ₁ * matL2Norm (initConsensusErrorMatrix w₀) * ε := by
        dsimp only [a1]
        have h1 := mul_le_mul_of_nonneg_left hρ_pow_le hκ₁_nn
        have h2 := mul_le_mul_of_nonneg_right h1 (matL2Norm_nonneg (initConsensusErrorMatrix w₀))
        linarith only [h2]
      have ha1_nn : 0 ≤ a1 := by
        dsimp only [a1]
        exact mul_nonneg (mul_nonneg hκ₁_nn (pow_nonneg hρ_pos.le _)) (matL2Norm_nonneg _)
      have ha2_le : a2 ≤ (4 * κ₂ / x) * Real.sqrt ε := by
        dsimp only [a2]
        have hnum : κ₂ * β ε * (K ε : ℝ) ≤ κ₂ * (2 * Real.sqrt ε) := by
          have h1 := mul_le_mul_of_nonneg_left hβK_le_2sqrt hκ₂_nn
          linarith only [h1]
        calc κ₂ * β ε * (K ε : ℝ) / (1 - consensusRho N (K ε) η (β ε))
            ≤ (κ₂ * (2 * Real.sqrt ε)) / (x / 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) h1mρ_ge
          _ = (4 * κ₂ / x) * Real.sqrt ε := by field_simp [hx_pos.ne']; ring
      have ha2_nn : 0 ≤ a2 := by
        dsimp only [a2]
        exact div_nonneg (mul_nonneg (mul_nonneg hκ₂_nn hβ_pos.le) (Nat.cast_nonneg _))
          (by linarith only [hρ_lt1])
      have hsq_add : (a1 + a2) ^ 2 ≤ 2 * a1 ^ 2 + 2 * a2 ^ 2 := by
        have h0 : 0 ≤ (a1 - a2) ^ 2 := sq_nonneg _
        nlinarith only [h0]
      have ha1_sq : a1 ^ 2 ≤ (κ₁ * matL2Norm (initConsensusErrorMatrix w₀)) ^ 2 * ε := by
        have h1 : a1 ^ 2 ≤ (κ₁ * matL2Norm (initConsensusErrorMatrix w₀) * ε) ^ 2 :=
          pow_le_pow_left₀ ha1_nn ha1_le 2
        have h2 : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_le1]
        have h3 : (κ₁ * matL2Norm (initConsensusErrorMatrix w₀) * ε) ^ 2 =
            (κ₁ * matL2Norm (initConsensusErrorMatrix w₀)) ^ 2 * ε ^ 2 := by ring
        rw [h3] at h1
        have h0 : 0 ≤ (κ₁ * matL2Norm (initConsensusErrorMatrix w₀)) ^ 2 := sq_nonneg _
        nlinarith only [h1, h2, h0]
      have ha2_sq : a2 ^ 2 ≤ (4 * κ₂ / x) ^ 2 * ε := by
        have h1 : a2 ^ 2 ≤ ((4 * κ₂ / x) * Real.sqrt ε) ^ 2 :=
          pow_le_pow_left₀ ha2_nn ha2_le 2
        rw [mul_pow, Real.sq_sqrt hε_pos.le] at h1
        exact h1
      change (a1 + a2) ^ 2 ≤ _
      linarith only [hsq_add, ha1_sq, ha2_sq]
    have hβτ_le : β ε * (τ (β ε) : ℝ) ≤ 2 * Cτ * ε := by
      have h1 := mul_le_mul_of_nonneg_left hτ_le_2Cτ hβ_pos.le
      have hrew : β ε * (2 * Cτ * Real.log (1 / ε)) = 2 * Cτ * ε := by
        dsimp only [β]; field_simp [hlog_pos.ne']
      linarith only [h1, hrew]
    have hmse_le :
        ∫ ω, (∑ i : Fin N, ‖localTDW mdp φ A (β ε) (K ε) ω w₀ μ₀ (L ε) 0 i - wStar‖ ^ 2)
            ∂trajectoryLaw mdp π s₀ ≤ M_err * ε := by
      have hterm1 :
          2 * (n : ℝ) *
              (κ₁ * consensusRho N (K ε) η (β ε) ^ L ε * matL2Norm (initConsensusErrorMatrix w₀) +
                κ₂ * β ε * (K ε : ℝ) / (1 - consensusRho N (K ε) η (β ε))) ^ 2 ≤
            (4 * (n : ℝ) * (κ₁ * matL2Norm (initConsensusErrorMatrix w₀)) ^ 2 +
              4 * (n : ℝ) * (4 * κ₂ / x) ^ 2) * ε := by
        have h1 := mul_le_mul_of_nonneg_left hcon_term (by positivity : 0 ≤ 2 * (n : ℝ))
        linarith only [h1]
      have hterm2 :
          2 * (N : ℝ) *
              (c₂ * (1 - c₁ * β ε) ^ (K ε * L ε - τ (β ε)) * initRad +
                c₃ * β ε * (τ (β ε) : ℝ)) ≤
            2 * (N : ℝ) * (c₂ * initRad + 2 * c₃ * Cτ) * ε := by
        have h1 : c₂ * (1 - c₁ * β ε) ^ (K ε * L ε - τ (β ε)) * initRad ≤
            c₂ * initRad * ε := by
          have ha := mul_le_mul_of_nonneg_left hdecay_le hc₂.le
          have hb := mul_le_mul_of_nonneg_right ha hinitRad_nn
          linarith only [hb]
        have h2 : c₃ * β ε * (τ (β ε) : ℝ) ≤ 2 * c₃ * Cτ * ε := by
          have ha := mul_le_mul_of_nonneg_left hβτ_le hc₃.le
          linarith only [ha]
        have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 2 * (N : ℝ))
        linarith only [h3]
      dsimp only [M_err, κ₁, κ₂, initRad] at hterm1 hterm2 ⊢
      linarith only [hmse_raw, hterm1, hterm2, hε_pos]
    exact ⟨hβ_pos, hK_ge1, hL_ge1, hK_lb, hK_ub, hL_lb, hL_ub, hmse_le, hKL_ub, hL_ub⟩
  refine ⟨β, K, L, ε₀, M_err, M_samp, M_comm, hε₀_pos, hM_err_pos, hM_samp_pos, hM_comm_pos,
    fun ε hε ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -, -, -, h4, h5, h6⟩ := hIoc_props ε hε
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · -- `β =Θ[𝓝[>] 0] (fun ε ↦ ε * (Real.log (1 / ε))⁻¹)`
    have heq : β = fun ε ↦ ε * (Real.log (1 / ε))⁻¹ := by
      funext ε; simp [β, div_eq_mul_inv]
    rw [heq]
  · -- `K =Θ[𝓝[>] 0] (fun ε ↦ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))`
    constructor
    · rw [isBigO_iff]
      refine ⟨2, Filter.eventually_of_mem (Ioc_mem_nhdsGT hε₀_pos) fun ε hε ↦ ?_⟩
      obtain ⟨-, -, -, -, hub, -, -, -, -, -⟩ := hIoc_props ε hε
      have hg_nn : 0 ≤ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) := by
        have h0 : (0 : ℝ) ≤ (K ε : ℝ) := Nat.cast_nonneg _
        linarith only [h0, hub]
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_nn]
      exact hub
    · rw [isBigO_iff]
      refine ⟨1, Filter.eventually_of_mem (Ioc_mem_nhdsGT hε₀_pos) fun ε hε ↦ ?_⟩
      obtain ⟨-, -, -, hlb, hub, -, -, -, -, -⟩ := hIoc_props ε hε
      have hg_nn : 0 ≤ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) := by
        have h0 : (0 : ℝ) ≤ (K ε : ℝ) := Nat.cast_nonneg _
        linarith only [h0, hub]
      rw [Real.norm_of_nonneg hg_nn, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
      exact hlb
  · -- `L =Θ[𝓝[>] 0] (fun ε ↦ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))`
    constructor
    · rw [isBigO_iff]
      refine ⟨2 * CL, Filter.eventually_of_mem (Ioc_mem_nhdsGT hε₀_pos) fun ε hε ↦ ?_⟩
      obtain ⟨-, -, -, -, hKub, -, hub, -, -, -⟩ := hIoc_props ε hε
      have hg_nn : 0 ≤ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) := by
        have h0 : (0 : ℝ) ≤ (K ε : ℝ) := Nat.cast_nonneg _
        linarith only [h0, hKub]
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_nn]
      exact hub
    · rw [isBigO_iff]
      refine ⟨CL⁻¹, Filter.eventually_of_mem (Ioc_mem_nhdsGT hε₀_pos) fun ε hε ↦ ?_⟩
      obtain ⟨-, -, -, -, hKub, hlb, -, -, -, -⟩ := hIoc_props ε hε
      have hg_nn : 0 ≤ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) := by
        have h0 : (0 : ℝ) ≤ (K ε : ℝ) := Nat.cast_nonneg _
        linarith only [h0, hKub]
      rw [Real.norm_of_nonneg hg_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hmul := mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hCL_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hCL_pos.ne', one_mul] at hmul
  · -- `MSE =O[𝓝[>] 0] (fun ε ↦ ε)`
    rw [isBigO_iff]
    refine ⟨M_err, Filter.eventually_of_mem (Ioc_mem_nhdsGT hε₀_pos) fun ε hε ↦ ?_⟩
    obtain ⟨-, -, -, -, -, -, -, hmse, -, -⟩ := hIoc_props ε hε
    have hnn : 0 ≤ ∫ ω, (∑ i : Fin N,
        ‖localTDW mdp φ A (β ε) (K ε) ω w₀ μ₀ (L ε) 0 i - wStar‖ ^ 2)
        ∂trajectoryLaw mdp π s₀ :=
      integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hε.1.le]
    exact hmse
  · -- `K * L =O[𝓝[>] 0] (fun ε ↦ (1 / ε) * Real.log (1 / ε) ^ 2)`
    rw [isBigO_iff]
    refine ⟨M_samp, Filter.eventually_of_mem (Ioc_mem_nhdsGT hε₀_pos) fun ε hε ↦ ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, hKL_ub, -⟩ := hIoc_props ε hε
    have hg_nn : 0 ≤ (1 / ε) * Real.log (1 / ε) ^ 2 :=
      mul_nonneg (div_nonneg zero_le_one hε.1.le) (sq_nonneg _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_nn]
    exact hKL_ub
  · -- `L =O[𝓝[>] 0] (fun ε ↦ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε))`
    rw [isBigO_iff]
    refine ⟨M_comm, Filter.eventually_of_mem (Ioc_mem_nhdsGT hε₀_pos) fun ε hε ↦ ?_⟩
    obtain ⟨-, -, -, -, hKub, -, -, -, -, hL_ub⟩ := hIoc_props ε hε
    have hg_nn : 0 ≤ ε ^ (-(1 / 2 : ℝ)) * Real.log (1 / ε) := by
      have h0 : (0 : ℝ) ≤ (K ε : ℝ) := Nat.cast_nonneg _
      linarith only [h0, hKub]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_nn]
    exact hL_ub

end MainTheorem

end Papers.arxiv_2403_15935

end
end
