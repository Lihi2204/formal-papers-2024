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

public import Papers.arxiv_2403_15935.MainConvergence

/-!
# Joint Non-Vacuity Witness and Formalization-Notes Counterexamples (`arXiv:2403.15935`)

This module provides:

1. **Intended-domain joint non-vacuity witness** (`nonvacuity_theorem1_intended_domain`): a
   concrete, non-degenerate, non-reversible 3-state, 2-agent, 2-feature, 2-action networked MARL
   MDP with heterogeneous agent rewards (`r^0 \neq r^1`), stochastic local policies, connected
   network `K_2`, and doubly stochastic consensus matrix `A = [[3/4, 1/4], [1/4, 3/4]]` jointly
   satisfying Assumptions 1–4 (`IsIrreducibleAperiodic`, `HasBoundedRewards`,
   `IsConsensusWeightMatrix`, `IsValidFeatureMap`) and all hypotheses of Theorem 1.
2. **Four compiling counterexample theorems** on genuine models satisfying all standing
   assumptions, documenting the four compiled-source discrepancies recorded in
   `Papers/arxiv_2403_15935/README.md` (`## Formalization Notes`):
   * `psi_eq5_ne_td_fixed_point_counterexample`: Eq. (5) (`eq: Psi_def`, L952) writes the
     transpose `\mathbb{E}_d[(\phi(s') - \phi(s))\phi(s)^\top]`, yielding a different matrix and
     fixed point on non-reversible chains.
   * `consensusError_boundary_rho_eq_one_counterexample`: non-strict `\le` in Lemma 1 (L986) and
     Theorem 1 (L1019) allows `\rho = 1`, contradicting `0 < \rho < 1` and causing a zero
     denominator `1 - \rho = 0`.
   * `consensusError_unbounded_init_mu_counterexample`: Lemma 1 (L984–993) omits an initial bound
     `|\mu^i_{0,0}| \le r_{\max}`, without which `\|Q_{1,0}\|_2` can be made arbitrarily large.
   * `singleAgentTD_large_stepSize_diverges_counterexample`: Theorem 2 (L1352–1361), Lemma 2
     (L998–1010), and Theorem 1 (L1016–1027) omit a small-step-size threshold `\beta \le \beta_0`,
     without which Algorithm 2 diverges geometrically (`\mathbb{E}[\|w_T - w^*\|^2] \ge (3/2)^T`)
     at `\beta = 3`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Preorder
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_15935

/-! ### Helper for Checking Assumption 1 on Finite Chains -/

section IrreducibleAperiodicHelper

variable {N : ℕ} {S : Type*} {Act : Fin N → Type*}
variable [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [∀ i, Fintype (Act i)]

private theorem isIrreducibleAperiodic_of_pos_diag_and_pow (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act)
    (hdiag : ∀ s : S, 0 < stateTransitionMatrix mdp π s s)
    (m : ℕ) (hpow : ∀ s s' : S, 0 < (stateTransitionMatrix mdp π ^ m) s s') :
    IsIrreducibleAperiodic mdp π := by
  rw [isIrreducibleAperiodic_iff]
  constructor
  · refine ⟨fun A _ hA_pos s ↦ ?_⟩
    have hne : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      simp [h] at hA_pos
    obtain ⟨s', hs'⟩ := hne
    refine ⟨m, ?_⟩
    have hsing_pos : 0 < ((stateKernel mdp π) ^ m) s {s'} := by
      have hreal : 0 < (((stateKernel mdp π) ^ m) s {s'}).toReal := by
        rw [stateKernel_pow_apply_singleton_toReal]
        exact hpow s s'
      by_contra hle
      have h0 : ((stateKernel mdp π) ^ m) s {s'} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
      simp [h0] at hreal
    exact lt_of_lt_of_le hsing_pos (measure_mono (Set.singleton_subset_iff.mpr hs'))
  · rw [Kernel.isAperiodic_iff]
    intro s
    refine Kernel.period_eq_one_of_pos_apply ?_
    have hreal : 0 < (stateKernel mdp π s {s}).toReal := by
      have h1 := stateKernel_pow_apply_singleton_toReal mdp π 1 s s
      simp only [pow_one] at h1
      rw [h1]
      exact hdiag s
    by_contra hle
    have h0 : stateKernel mdp π s {s} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    simp [h0] at hreal

end IrreducibleAperiodicHelper

/-! ### Concrete Non-Reversible 2-Agent, 3-State Lazy Cycle Model -/

section LazyCycleModel

/-- One-step lazy cyclic transition on `Fin 3`: stay at `s` with prob `1/2`, move to `s + 1`
with prob `1/2`. -/
private def lazyCyclePMF (s : Fin 3) : PMF (Fin 3) :=
  ⟨fun s' ↦ if s' = s then (1 / 2 : ℝ≥0∞) else if s' = s + 1 then (1 / 2 : ℝ≥0∞) else 0, by
    have hsum : ∑ s' : Fin 3,
        (if s' = s then (1 / 2 : ℝ≥0∞) else if s' = s + 1 then (1 / 2 : ℝ≥0∞) else 0) = 1 := by
      fin_cases s <;>
      · simp only [Fin.sum_univ_three]
        norm_num
        exact ENNReal.inv_two_add_inv_two
    have hs := hasSum_fintype (fun s' : Fin 3 ↦
      if s' = s then (1 / 2 : ℝ≥0∞) else if s' = s + 1 then (1 / 2 : ℝ≥0∞) else 0)
    rwa [hsum] at hs⟩

private theorem lazyCyclePMF_apply_toReal (s s' : Fin 3) :
    (lazyCyclePMF s s').toReal =
      if s' = s then (1 / 2 : ℝ) else if s' = s + 1 then (1 / 2 : ℝ) else 0 := by
  change (if s' = s then (1 / 2 : ℝ≥0∞) else if s' = s + 1 then (1 / 2 : ℝ≥0∞) else 0).toReal = _
  split_ifs
  · simp
  · simp
  · simp

/-- Uniform binary policy `\pi^i(a \mid s) = 1/2` on `Fin 2`. -/
private def unifFin2PMF : PMF (Fin 2) :=
  ⟨fun _ ↦ (1 / 2 : ℝ≥0∞), by
    have hsum : ∑ _a : Fin 2, (1 / 2 : ℝ≥0∞) = 1 := by
      simp only [Fin.sum_univ_two, one_div]
      exact ENNReal.inv_two_add_inv_two
    have hs := hasSum_fintype (fun _a : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
    rwa [hsum] at hs⟩

private theorem unifFin2PMF_apply_toReal (a : Fin 2) : (unifFin2PMF a).toReal = 1 / 2 := by
  change ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2
  simp

/-- Concrete 2-agent, 3-state, 2-action non-reversible networked MDP with heterogeneous rewards
`r^0 \neq r^1` and average reward `\bar{r} = (1, 0, -1)`. -/
private def lazyCycleMDP : NetworkedMultiAgentMDP 2 (Fin 3) (fun _ ↦ Fin 2) where
  transition s _ := lazyCyclePMF s
  reward i s _ :=
    if i = 0 then
      if s = 0 then 1 else if s = 1 then (1 / 2 : ℝ) else -1
    else
      if s = 0 then 1 else if s = 1 then -(1 / 2 : ℝ) else -1
  network := ⊤

/-- Stochastic local policy on `lazyCycleMDP`. -/
private def lazyCyclePolicy : LocalPolicy 2 (Fin 3) (fun _ ↦ Fin 2) :=
  fun _ _ ↦ unifFin2PMF

/-- Feature map `\phi(0) = (1,0)`, `\phi(1) = (0,1)`, `\phi(2) = (0,0)`. -/
private def lazyCycleFeature : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![0, 0]

/-- Doubly stochastic consensus weight matrix `A = [[3/4, 1/4], [1/4, 3/4]]` with `\eta = 1/4`. -/
private def twoAgentWeightMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else (1 / 4 : ℝ)

private theorem lazyCycle_stateTransitionMatrix_apply (s s' : Fin 3) :
    stateTransitionMatrix lazyCycleMDP lazyCyclePolicy s s' =
      if s' = s then (1 / 2 : ℝ) else if s' = s + 1 then (1 / 2 : ℝ) else 0 := by
  rw [stateTransitionMatrix_apply, stateTransitionPMF_apply]
  have hsum : ∑ a : JointAct (fun _ : Fin 2 ↦ Fin 2),
      jointPolicy lazyCyclePolicy s a * lazyCycleMDP.transition s a s' =
      lazyCyclePMF s s' := by
    have h1 : ∀ a : JointAct (fun _ : Fin 2 ↦ Fin 2),
        lazyCycleMDP.transition s a s' = lazyCyclePMF s s' := fun _ ↦ rfl
    simp_rw [h1, ← Finset.sum_mul]
    have hp : ∑ a : JointAct (fun _ : Fin 2 ↦ Fin 2), jointPolicy lazyCyclePolicy s a = 1 := by
      have h := (jointPolicy lazyCyclePolicy s).tsum_coe
      rwa [tsum_fintype] at h
    rw [hp, one_mul]
  rw [hsum, lazyCyclePMF_apply_toReal]

private theorem lazyCycle_irreducibleAperiodic :
    IsIrreducibleAperiodic lazyCycleMDP lazyCyclePolicy := by
  refine isIrreducibleAperiodic_of_pos_diag_and_pow lazyCycleMDP lazyCyclePolicy ?_ 2 ?_
  · intro s
    rw [lazyCycle_stateTransitionMatrix_apply]
    simp
  · intro s s'
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [lazyCycle_stateTransitionMatrix_apply]
    fin_cases s <;> fin_cases s' <;> norm_num

private theorem lazyCycle_hasBoundedRewards : HasBoundedRewards lazyCycleMDP 1 := by
  rw [hasBoundedRewards_iff]
  refine ⟨one_pos, fun i s a ↦ ?_⟩
  fin_cases i <;> fin_cases s <;> simp [lazyCycleMDP] <;> norm_num

private theorem lazyCycle_isConsensusWeightMatrix :
    IsConsensusWeightMatrix lazyCycleMDP twoAgentWeightMat (1 / 4) := by
  rw [isConsensusWeightMatrix_iff]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · exact SimpleGraph.connected_top
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [twoAgentWeightMat] <;> norm_num
    · fin_cases i <;> simp [twoAgentWeightMat, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [twoAgentWeightMat, Fin.sum_univ_two] <;> norm_num
  · intro i
    fin_cases i <;> simp [twoAgentWeightMat] <;> norm_num
  · intro i j hij
    refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
    · simp [twoAgentWeightMat, hij]
    · exact absurd (by simpa [lazyCycleMDP] using hij) hnot

private theorem lazyCycle_isValidFeatureMap : IsValidFeatureMap lazyCycleFeature := by
  rw [isValidFeatureMap_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    fin_cases s <;>
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [lazyCycleFeature]
  · intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [Matrix.mulVec, dotProduct, featureMatrix_apply, Fin.sum_univ_two,
      lazyCycleFeature] at h0 h1
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · intro u hu
    have h2 := congrFun hu 2
    simp only [Matrix.mulVec, dotProduct, featureMatrix_apply, Fin.sum_univ_two,
      lazyCycleFeature] at h2
    norm_num at h2

private theorem lazyCycle_stationaryDist_eq :
    stationaryDist lazyCycleMDP lazyCyclePolicy lazyCycle_irreducibleAperiodic =
      fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by
  symm
  refine eq_stationaryDist lazyCycleMDP lazyCyclePolicy lazyCycle_irreducibleAperiodic
    (d := fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ by norm_num) ?_ ?_
  · simp
  · ext s'
    simp only [vecMul, dotProduct, Fin.sum_univ_three]
    simp_rw [lazyCycle_stateTransitionMatrix_apply]
    fin_cases s' <;> norm_num

/-- **Intended-domain joint non-vacuity witness**: demonstrates that Assumptions 1–4 and all
hypotheses of Theorem 1 (`localTD_convergence` and `localTD_sample_communication_complexity`) are
jointly inhabited on a concrete non-degenerate, non-reversible 2-agent, 3-state, 2-feature,
2-action MARL MDP with heterogeneous agent rewards (`r^0 \neq r^1`). -/
theorem nonvacuity_theorem1_intended_domain :
    ∃ (mdp : NetworkedMultiAgentMDP 2 (Fin 3) (fun _ ↦ Fin 2))
      (π : LocalPolicy 2 (Fin 3) (fun _ ↦ Fin 2))
      (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (η rMax : ℝ),
      IsIrreducibleAperiodic mdp π ∧
      HasBoundedRewards mdp rMax ∧
      IsConsensusWeightMatrix mdp A η ∧
      IsValidFeatureMap φ ∧
      stateTransitionMatrix mdp π ≠ (stateTransitionMatrix mdp π)ᵀ ∧
      (∃ s a, mdp.reward 0 s a ≠ mdp.reward 1 s a) ∧
      ∃ (β : ℝ) (K L : ℕ) (w₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (μ₀ : Fin 2 → ℝ),
        0 < β ∧ 1 ≤ K ∧ 1 ≤ L ∧
        w₀ 0 ≠ w₀ 1 ∧
        β * (K : ℝ) < min (1 / 2) (η ^ (2 - 1) / (4 * (1 - η ^ (2 - 1)))) ∧
        (∀ i : Fin 2, |μ₀ i| ≤ rMax) := by
  refine ⟨lazyCycleMDP, lazyCyclePolicy, lazyCycleFeature, twoAgentWeightMat, 1 / 4, 1,
    lazyCycle_irreducibleAperiodic, lazyCycle_hasBoundedRewards,
    lazyCycle_isConsensusWeightMatrix, lazyCycle_isValidFeatureMap, ?_, ?_, ?_⟩
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [Matrix.transpose_apply, lazyCycle_stateTransitionMatrix_apply] at h01
    norm_num at h01
  · refine ⟨1, fun _ ↦ 0, ?_⟩
    simp [lazyCycleMDP]
    norm_num
  · refine ⟨1 / 24, 1, 1, fun i ↦ if i = 0 then WithLp.toLp 2 ![1, 0] else 0, fun _ ↦ 0,
      by norm_num, le_rfl, le_rfl, ?_, by norm_num, fun _ ↦ by norm_num⟩
    intro heq
    have h0 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0 =
        (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := by simpa using congrArg (fun v ↦ v.ofLp 0) heq
    norm_num at h0

/-! ### Formalization Notes Counterexample 1: Eq. (5) Transpose Discrepancy -/

/-- **Counterexample 1 (Eq. 5 `eq: Psi_def`, L952)**: On the non-reversible 3-state lazy cycle
satisfying all standing Assumptions 1–4, the literal Eq. (5) expression
`\Psi_{\mathrm{Eq.5}} = \mathbb{E}_d[(\phi(s') - \phi(s))\phi(s)^\top]` (`tdMatrixEq5`) differs
from the actual TD(0) drift matrix `\Psi_{\mathrm{TD}} = \Phi^\top D^s (P^\pi - I)\Phi`
(`tdMatrix`), and produces a strictly different fixed point
`-\Psi_{\mathrm{Eq.5}}^{-1} b = (2, 2) \neq (2, 0) = -\Psi_{\mathrm{TD}}^{-1} b`. -/
theorem psi_eq5_ne_td_fixed_point_counterexample :
    ∃ (mdp : NetworkedMultiAgentMDP 2 (Fin 3) (fun _ ↦ Fin 2))
      (π : LocalPolicy 2 (Fin 3) (fun _ ↦ Fin 2))
      (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (η rMax : ℝ)
      (hA : IsIrreducibleAperiodic mdp π),
      HasBoundedRewards mdp rMax ∧
      IsConsensusWeightMatrix mdp A η ∧
      IsValidFeatureMap φ ∧
      let d := stationaryDist mdp π hA
      tdMatrixEq5 mdp π φ d ≠ tdMatrix mdp π φ d ∧
      -((tdMatrixEq5 mdp π φ d)⁻¹ *ᵥ tdVector mdp π φ d) ≠ (tdFixedPoint mdp π φ d).ofLp := by
  refine ⟨lazyCycleMDP, lazyCyclePolicy, lazyCycleFeature, twoAgentWeightMat, 1 / 4, 1,
    lazyCycle_irreducibleAperiodic, lazyCycle_hasBoundedRewards,
    lazyCycle_isConsensusWeightMatrix, lazyCycle_isValidFeatureMap, ?_, ?_⟩
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [tdMatrixEq5_eq_transpose, Matrix.transpose_apply, tdMatrix_apply, tdMatrix_apply,
      lazyCycle_stationaryDist_eq] at h01
    simp only [Fin.sum_univ_three, lazyCycle_stateTransitionMatrix_apply, lazyCycleFeature] at h01
    norm_num at h01
  · let d := stationaryDist lazyCycleMDP lazyCyclePolicy lazyCycle_irreducibleAperiodic
    let Ψ := tdMatrix lazyCycleMDP lazyCyclePolicy lazyCycleFeature d
    let Ψ5 := tdMatrixEq5 lazyCycleMDP lazyCyclePolicy lazyCycleFeature d
    let b := tdVector lazyCycleMDP lazyCyclePolicy lazyCycleFeature d
    have hΨ_eval : ∀ i j : Fin 2, Ψ i j =
        if i = 0 ∧ j = 0 then -(1 / 6 : ℝ)
        else if i = 0 ∧ j = 1 then (1 / 6 : ℝ)
        else if i = 1 ∧ j = 0 then 0
        else -(1 / 6 : ℝ) := by
      intro i j
      dsimp only [Ψ, d]
      rw [tdMatrix_apply, lazyCycle_stationaryDist_eq]
      simp only [Fin.sum_univ_three, lazyCycle_stateTransitionMatrix_apply, lazyCycleFeature]
      fin_cases i <;> fin_cases j <;> norm_num
    have hb_eval : ∀ j : Fin 2, b j = if j = 0 then (1 / 3 : ℝ) else 0 := by
      have havg : ∀ s a, avgReward lazyCycleMDP s a =
          if s = 0 then 1 else if s = 1 then 0 else -1 := fun s a ↦ by
        rw [avgReward_eq, Fin.sum_univ_two]
        fin_cases s <;> simp [lazyCycleMDP] <;> norm_num
      have hexp : ∀ s, expectedAvgReward lazyCycleMDP lazyCyclePolicy s =
          if s = 0 then 1 else if s = 1 then 0 else -1 := fun s ↦ by
        rw [expectedAvgReward_eq]
        simp_rw [havg]
        rw [← Finset.sum_mul]
        have hsum1 : ∑ a : JointAct (fun _ : Fin 2 ↦ Fin 2),
            (jointPolicy lazyCyclePolicy s a).toReal = 1 := by
          rw [← ENNReal.toReal_one, ← (jointPolicy lazyCyclePolicy s).tsum_coe, tsum_fintype,
            ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ _)]
        rw [hsum1, one_mul]
      have hJ : steadyStateObj lazyCycleMDP lazyCyclePolicy d = 0 := by
        dsimp only [d]
        rw [steadyStateObj_eq, lazyCycle_stationaryDist_eq, Fin.sum_univ_three]
        simp_rw [hexp]
        norm_num
      intro j
      dsimp only [b]
      rw [tdVector_apply, hJ]
      dsimp only [d]
      rw [lazyCycle_stationaryDist_eq, Fin.sum_univ_three]
      simp_rw [hexp]
      fin_cases j <;> simp [lazyCycleFeature]
    have huΨ : IsUnit Ψ := isUnit_tdMatrix lazyCycleMDP lazyCyclePolicy lazyCycleFeature
      lazyCycle_irreducibleAperiodic lazyCycle_isValidFeatureMap
    have hΨ5_eq : Ψ5 = Ψᵀ := tdMatrixEq5_eq_transpose lazyCycleMDP lazyCyclePolicy
      lazyCycleFeature d
    have huΨ5 : IsUnit Ψ5 := by
      rw [Matrix.isUnit_iff_isUnit_det] at huΨ ⊢
      simpa [hΨ5_eq, Matrix.det_transpose] using huΨ
    let vTD : Fin 2 → ℝ := ![2, 0]
    let vEq5 : Fin 2 → ℝ := ![2, 2]
    have hΨ_vTD : Ψ *ᵥ vTD = -b := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply, hΨ_eval, hb_eval, vTD]
      fin_cases i <;> norm_num
    have hΨ5_vEq5 : Ψ5 *ᵥ vEq5 = -b := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply, hΨ5_eq,
        Matrix.transpose_apply, hΨ_eval, hb_eval, vEq5]
      fin_cases i <;> norm_num
    have hfpTD : (tdFixedPoint lazyCycleMDP lazyCyclePolicy lazyCycleFeature d).ofLp = vTD := by
      have h1 := tdMatrix_mulVec_tdFixedPoint lazyCycleMDP lazyCyclePolicy lazyCycleFeature
        lazyCycle_irreducibleAperiodic lazyCycle_isValidFeatureMap
      have hinv := Matrix.nonsing_inv_mul Ψ ((Matrix.isUnit_iff_isUnit_det Ψ).mp huΨ)
      calc (tdFixedPoint lazyCycleMDP lazyCyclePolicy lazyCycleFeature d).ofLp
          = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              (tdFixedPoint lazyCycleMDP lazyCyclePolicy lazyCycleFeature d).ofLp :=
            (one_mulVec _).symm
        _ = (Ψ⁻¹ * Ψ) *ᵥ (tdFixedPoint lazyCycleMDP lazyCyclePolicy lazyCycleFeature d).ofLp := by
            rw [hinv]
        _ = Ψ⁻¹ *ᵥ (Ψ *ᵥ (tdFixedPoint lazyCycleMDP lazyCyclePolicy lazyCycleFeature d).ofLp) :=
            (mulVec_mulVec _ _ _).symm
        _ = Ψ⁻¹ *ᵥ (Ψ *ᵥ vTD) := by rw [h1, hΨ_vTD]
        _ = (Ψ⁻¹ * Ψ) *ᵥ vTD := mulVec_mulVec _ _ _
        _ = vTD := by rw [hinv, one_mulVec]
    have hfpEq5 : -(Ψ5⁻¹ *ᵥ b) = vEq5 := by
      have hinv := Matrix.nonsing_inv_mul Ψ5 ((Matrix.isUnit_iff_isUnit_det Ψ5).mp huΨ5)
      calc -(Ψ5⁻¹ *ᵥ b) = Ψ5⁻¹ *ᵥ (-b) := (mulVec_neg _ _).symm
        _ = Ψ5⁻¹ *ᵥ (Ψ5 *ᵥ vEq5) := by rw [hΨ5_vEq5]
        _ = (Ψ5⁻¹ * Ψ5) *ᵥ vEq5 := mulVec_mulVec _ _ _
        _ = vEq5 := by rw [hinv, one_mulVec]
    intro heq
    change -(Ψ5⁻¹ *ᵥ b) = (tdFixedPoint lazyCycleMDP lazyCyclePolicy lazyCycleFeature d).ofLp at heq
    rw [hfpEq5, hfpTD] at heq
    have h1 := congrFun heq 1
    norm_num [vEq5, vTD] at h1

/-! ### Formalization Notes Counterexample 2: Non-Strict Boundary `\rho = 1` -/

/-- **Counterexample 2 (Lemma 1 L986 & Theorem 1 L1019 boundary equality)**: At the literal
non-strict boundary `\beta K = \min(1/2, \eta^{N-1} / (4(1 - \eta^{N-1})))` on `lazyCycleMDP`
(`N = 2, K = 1, \eta = 1/4, \beta = 1/12`), all Assumptions 1–4 hold, yet `\rho = 1` and
`1 - \rho = 0`, contradicting `0 < \rho < 1`. -/
theorem consensusError_boundary_rho_eq_one_counterexample :
    ∃ (mdp : NetworkedMultiAgentMDP 2 (Fin 3) (fun _ ↦ Fin 2))
      (π : LocalPolicy 2 (Fin 3) (fun _ ↦ Fin 2))
      (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (η rMax β : ℝ) (K : ℕ),
      IsIrreducibleAperiodic mdp π ∧
      HasBoundedRewards mdp rMax ∧
      IsConsensusWeightMatrix mdp A η ∧
      IsValidFeatureMap φ ∧
      0 < β ∧ 1 ≤ K ∧
      β * (K : ℝ) = min (1 / 2) (η ^ (2 - 1) / (4 * (1 - η ^ (2 - 1)))) ∧
      consensusRho 2 K η β = 1 := by
  refine ⟨lazyCycleMDP, lazyCyclePolicy, lazyCycleFeature, twoAgentWeightMat,
    1 / 4, 1, 1 / 12, 1, lazyCycle_irreducibleAperiodic, lazyCycle_hasBoundedRewards,
    lazyCycle_isConsensusWeightMatrix, lazyCycle_isValidFeatureMap,
    by norm_num, le_rfl, by norm_num, ?_⟩
  rw [consensusRho_eq]
  norm_num

/-! ### Formalization Notes Counterexample 3: Unbounded Initial `\mu_0` in Lemma 1 -/

/-- Zero-reward copy of `lazyCycleMDP` (still satisfying Assumptions 1–4 with `rMax = 1`). -/
private def zeroRewardLazyCycleMDP : NetworkedMultiAgentMDP 2 (Fin 3) (fun _ ↦ Fin 2) where
  transition s _ := lazyCyclePMF s
  reward _ _ _ := 0
  network := ⊤

/-- **Counterexample 3 (Lemma 1 L984–993, proof L1972)**: Without an initial bound
`|\mu^i_{0,0}| \le r_{\max}`, on a 2-agent model satisfying Assumptions 1–4 and the strict
step-size condition `0 < \beta K < \min(1/2, \eta^{N-1}/(4(1 - \eta^{N-1})))`, choosing
`w_0 = 0` and `\mu_0 = (M, -M)` with sufficiently large `M` strictly violates the Lemma 1 bound
`\|Q_{1,0}\|_2 \le \kappa_1 \rho \|Q_{0,0}\|_2 + \kappa_2 \beta K / (1 - \rho)`. -/
theorem consensusError_unbounded_init_mu_counterexample :
    ∃ (mdp : NetworkedMultiAgentMDP 2 (Fin 3) (fun _ ↦ Fin 2))
      (π : LocalPolicy 2 (Fin 3) (fun _ ↦ Fin 2))
      (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (η rMax β : ℝ) (K L : ℕ)
      (ω : ℕ → Fin 3 × JointAct (fun _ : Fin 2 ↦ Fin 2))
      (w₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (μ₀ : Fin 2 → ℝ),
      IsIrreducibleAperiodic mdp π ∧
      HasBoundedRewards mdp rMax ∧
      IsConsensusWeightMatrix mdp A η ∧
      IsValidFeatureMap φ ∧
      0 < β ∧ 1 ≤ K ∧
      β * (K : ℝ) < min (1 / 2) (η ^ (2 - 1) / (4 * (1 - η ^ (2 - 1)))) ∧
      consensusKappa1 2 η * consensusRho 2 K η β ^ L *
          matL2Norm (initConsensusErrorMatrix w₀) +
        consensusKappa2 2 η rMax * β * (K : ℝ) / (1 - consensusRho 2 K η β) <
        matL2Norm (consensusErrorMatrix mdp φ A β K ω w₀ μ₀ L 0) := by
  let β : ℝ := 1 / 24
  let rhs : ℝ := consensusKappa1 2 (1 / 4) * consensusRho 2 1 (1 / 4) β ^ 1 *
      matL2Norm (initConsensusErrorMatrix (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 2)))) +
    consensusKappa2 2 (1 / 4) 1 * β * (1 : ℝ) / (1 - consensusRho 2 1 (1 / 4) β)
  let M : ℝ := 48 * (|rhs| + 1)
  let ω : ℕ → Fin 3 × JointAct (fun _ : Fin 2 ↦ Fin 2) := fun _ ↦ (0, fun _ ↦ 0)
  let μ₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then M else -M
  refine ⟨zeroRewardLazyCycleMDP, lazyCyclePolicy, lazyCycleFeature, twoAgentWeightMat,
    1 / 4, 1, β, 1, 1, ω, fun _ ↦ 0, μ₀, ?_, ?_, ?_, lazyCycle_isValidFeatureMap,
    by norm_num [β], le_rfl, by norm_num [β], ?_⟩
  · have hk : stateKernel zeroRewardLazyCycleMDP lazyCyclePolicy =
        stateKernel lazyCycleMDP lazyCyclePolicy := by
      have hpmf : stateTransitionPMF zeroRewardLazyCycleMDP lazyCyclePolicy =
          stateTransitionPMF lazyCycleMDP lazyCyclePolicy := by
        funext s
        ext s'
        simp [stateTransitionPMF_apply, zeroRewardLazyCycleMDP, lazyCycleMDP]
      rw [stateKernel_eq, stateKernel_eq, hpmf]
    rw [isIrreducibleAperiodic_iff, hk]
    exact (isIrreducibleAperiodic_iff _ _).mp lazyCycle_irreducibleAperiodic
  · rw [hasBoundedRewards_iff]
    exact ⟨one_pos, fun _ _ _ ↦ by simp [zeroRewardLazyCycleMDP]⟩
  · have hW := (isConsensusWeightMatrix_iff lazyCycleMDP twoAgentWeightMat (1 / 4)).mp
      lazyCycle_isConsensusWeightMatrix
    exact (isConsensusWeightMatrix_iff zeroRewardLazyCycleMDP twoAgentWeightMat (1 / 4)).mpr hW
  · -- Compute `(Q_{1,0}) 0 1 = (1/2) * β * M = |rhs| + 1 > rhs`
    have hw01 : ∀ i : Fin 2,
        localTDW zeroRewardLazyCycleMDP lazyCycleFeature twoAgentWeightMat β 1 ω
          (fun _ ↦ 0) μ₀ 0 1 i = (-(β * μ₀ i)) • lazyCycleFeature 0 := fun i ↦ by
      rw [localTDW_step_succ, tdUpdateStep_fst, localTDW_zero_zero, localTDMu_zero_zero]
      simp [zeroRewardLazyCycleMDP, ω]
    have hw10_0 :
        (localTDW zeroRewardLazyCycleMDP lazyCycleFeature twoAgentWeightMat β 1 ω
          (fun _ ↦ 0) μ₀ 1 0 0).ofLp 0 = -(1 / 2 : ℝ) * β * M := by
      rw [localTDW_succ_zero, Fin.sum_univ_two, hw01 0, hw01 1]
      simp only [twoAgentWeightMat, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        lazyCycleFeature, μ₀]
      norm_num
      ring
    have hw10_1 :
        (localTDW zeroRewardLazyCycleMDP lazyCycleFeature twoAgentWeightMat β 1 ω
          (fun _ ↦ 0) μ₀ 1 0 1).ofLp 0 = (1 / 2 : ℝ) * β * M := by
      rw [localTDW_succ_zero, Fin.sum_univ_two, hw01 0, hw01 1]
      simp only [twoAgentWeightMat, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        lazyCycleFeature, μ₀]
      norm_num
      ring
    have havg0 :
        (localTDAvgW zeroRewardLazyCycleMDP lazyCycleFeature twoAgentWeightMat β 1 ω
          (fun _ ↦ 0) μ₀ 1 0).ofLp 0 = 0 := by
      rw [localTDAvgW_eq, PiLp.smul_apply, smul_eq_mul, piLp_sum_ofLp, Fin.sum_univ_two,
        hw10_0, hw10_1]
      ring
    have hQ01 :
        consensusErrorMatrix zeroRewardLazyCycleMDP lazyCycleFeature twoAgentWeightMat β 1 ω
          (fun _ ↦ 0) μ₀ 1 0 0 1 = (1 / 2 : ℝ) * β * M := by
      rw [consensusErrorMatrix_apply, consensusErrorVec_eq, PiLp.sub_apply, hw10_1, havg0, sub_zero]
    have hlb : |(1 / 2 : ℝ) * β * M| ≤
        matL2Norm (consensusErrorMatrix zeroRewardLazyCycleMDP lazyCycleFeature twoAgentWeightMat
          β 1 ω (fun _ ↦ 0) μ₀ 1 0) := by
      rw [← hQ01]
      exact abs_apply_le_matL2Norm _ 0 1
    have hval : (1 / 2 : ℝ) * β * M = |rhs| + 1 := by
      dsimp only [β, M]
      ring
    have hpos : 0 ≤ |rhs| + 1 := by positivity
    have habs_val : |(1 / 2 : ℝ) * β * M| = |rhs| + 1 := by
      rw [hval, abs_of_nonneg hpos]
    simp only [Nat.cast_one]
    change rhs < matL2Norm _
    linarith [le_abs_self rhs]

/-! ### Formalization Notes Counterexample 4: Large Step-Size Divergence -/

/-- Two-state i.i.d. MDP (`N = 1, S = Fin 2, n = 1, Act _ = Fin 1`) with `P = [[1/2,1/2],[1/2,1/2]]`
and zero rewards. -/
private def twoStateIIDMDP : NetworkedMultiAgentMDP 1 (Fin 2) (fun _ ↦ Fin 1) where
  transition _ _ := unifFin2PMF
  reward _ _ _ := 0
  network := ⊤

private def twoStateIIDPolicy : LocalPolicy 1 (Fin 2) (fun _ ↦ Fin 1) :=
  fun _ _ ↦ PMF.pure 0

private def twoStateFeature : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 ![1]
  | 1 => WithLp.toLp 2 ![0]

private theorem twoState_stateTransitionMatrix_apply (s s' : Fin 2) :
    stateTransitionMatrix twoStateIIDMDP twoStateIIDPolicy s s' = (1 / 2 : ℝ) := by
  rw [stateTransitionMatrix_apply, stateTransitionPMF_apply]
  have hsum : ∑ a : JointAct (fun _ : Fin 1 ↦ Fin 1),
      jointPolicy twoStateIIDPolicy s a * twoStateIIDMDP.transition s a s' = unifFin2PMF s' := by
    have h1 : ∀ a : JointAct (fun _ : Fin 1 ↦ Fin 1),
        twoStateIIDMDP.transition s a s' = unifFin2PMF s' := fun _ ↦ rfl
    simp_rw [h1, ← Finset.sum_mul]
    have hp : ∑ a : JointAct (fun _ : Fin 1 ↦ Fin 1), jointPolicy twoStateIIDPolicy s a = 1 := by
      have h := (jointPolicy twoStateIIDPolicy s).tsum_coe
      rwa [tsum_fintype] at h
    rw [hp, one_mul]
  rw [hsum]
  change ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2
  simp

private theorem twoState_irreducibleAperiodic :
    IsIrreducibleAperiodic twoStateIIDMDP twoStateIIDPolicy := by
  refine isIrreducibleAperiodic_of_pos_diag_and_pow twoStateIIDMDP twoStateIIDPolicy ?_ 1 ?_
  · intro s
    rw [twoState_stateTransitionMatrix_apply]
    norm_num
  · intro s s'
    rw [pow_one, twoState_stateTransitionMatrix_apply]
    norm_num

private theorem twoState_hasBoundedRewards : HasBoundedRewards twoStateIIDMDP 1 := by
  rw [hasBoundedRewards_iff]
  exact ⟨one_pos, fun _ _ _ ↦ by simp [twoStateIIDMDP]⟩

private theorem twoState_isValidFeatureMap : IsValidFeatureMap twoStateFeature := by
  rw [isValidFeatureMap_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    fin_cases s <;>
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [twoStateFeature]
  · intro u v huv
    have h0 := congrFun huv 0
    simp only [Matrix.mulVec, dotProduct, featureMatrix_apply, Fin.sum_univ_one,
      twoStateFeature] at h0
    ext i
    fin_cases i
    simpa using h0
  · intro u hu
    have h1 := congrFun hu 1
    simp only [Matrix.mulVec, dotProduct, featureMatrix_apply, Fin.sum_univ_one,
      twoStateFeature] at h1
    norm_num at h1

/-- **Counterexample 4 (Theorem 2 L1352–1361, Lemma 2 L998–1010, Theorem 1 L1016–1027)**:
Without a small-step-size threshold `\beta \le \beta_0`, on a 2-state i.i.d. chain satisfying
Assumptions 1, 2, and 4 (`N = 1, S = \mathrm{Fin}\,2, n = 1, r \equiv 0, r_{\max} = 1, w^* = 0,
J_\pi = 0`), running Algorithm 2 at `\beta = 3` from `s_0 = 0, w_0 = (1), \mu_0 = 0` yields
`\mathbb{E}[\|w_T - w^*\|^2] \ge (3/2)^T` for every `T : \mathbb{N}`, refuting Eq. (9) for any
constants `c_1, c_2, c_3 > 0` and any `\tau : \mathbb{N}`. -/
theorem singleAgentTD_large_stepSize_diverges_counterexample :
    ∃ (mdp : NetworkedMultiAgentMDP 1 (Fin 2) (fun _ ↦ Fin 1))
      (π : LocalPolicy 1 (Fin 2) (fun _ ↦ Fin 1))
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (rMax : ℝ)
      (hA : IsIrreducibleAperiodic mdp π)
      (s₀ : Fin 2) (w₀ : EuclideanSpace ℝ (Fin 1)) (μ₀ : ℝ),
      HasBoundedRewards mdp rMax ∧
      IsValidFeatureMap φ ∧
      let d := stationaryDist mdp π hA
      let J := steadyStateObj mdp π d
      let wStar := tdFixedPoint mdp π φ d
      (∀ T : ℕ, (3 / 2 : ℝ) ^ T ≤
        ∫ ω, ‖singleAgentW (mdp.reward 0) φ 3 ω w₀ μ₀ T - wStar‖ ^ 2
          ∂trajectoryLaw mdp π s₀) ∧
      ¬ ∃ (c₁ c₂ c₃ : ℝ) (τ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
        ∀ T : ℕ, τ ≤ T →
          ∫ ω, ‖singleAgentW (mdp.reward 0) φ 3 ω w₀ μ₀ T - wStar‖ ^ 2
              ∂trajectoryLaw mdp π s₀ ≤
            c₂ * (1 - c₁ * 3) ^ (T - τ) *
                (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2 +
              c₃ * 3 * (τ : ℝ) := by
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let d := stationaryDist twoStateIIDMDP twoStateIIDPolicy twoState_irreducibleAperiodic
  let J := steadyStateObj twoStateIIDMDP twoStateIIDPolicy d
  let wStar := tdFixedPoint twoStateIIDMDP twoStateIIDPolicy twoStateFeature d
  have hJ : J = 0 := by
    simp [J, steadyStateObj_eq, expectedAvgReward_eq, avgReward_eq, twoStateIIDMDP]
  have hb : tdVector twoStateIIDMDP twoStateIIDPolicy twoStateFeature d = 0 := by
    ext j
    rw [tdVector_apply]
    change ∑ s : Fin 2, d s * (expectedAvgReward twoStateIIDMDP twoStateIIDPolicy s - J) *
      (twoStateFeature s).ofLp j = 0
    rw [hJ]
    simp [expectedAvgReward_eq, avgReward_eq, twoStateIIDMDP]
  have hwStar : wStar = 0 := by
    ext j
    change (tdFixedPoint twoStateIIDMDP twoStateIIDPolicy twoStateFeature d).ofLp j = 0
    rw [tdFixedPoint_ofLp, hb, mulVec_zero, neg_zero]
    rfl
  have hμ0 : ∀ (ω : ℕ → Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1)) (t : ℕ),
      singleAgentMu (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 t = 0 := by
    intro ω t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [singleAgentMu_succ, ih]
      simp [twoStateIIDMDP]
  have hw_step : ∀ (ω : ℕ → Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1)) (t : ℕ),
      ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 (t + 1)‖ ^ 2 =
        (if (ω t).1 = 0 ∧ (ω (t + 1)).1 = 1 then (4 : ℝ) else 1) *
          ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 t‖ ^ 2 := by
    intro ω t
    rw [singleAgentW_succ, hμ0]
    let wt := singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 t
    have hcoord : ∀ s s' : Fin 2,
        (wt + (3 * (twoStateIIDMDP.reward 0 s (ω t).2 - 0 +
          ⟪twoStateFeature s', wt⟫ - ⟪twoStateFeature s, wt⟫)) • twoStateFeature s).ofLp 0 =
        (if s = 0 ∧ s' = 1 then (-2 : ℝ) else 1) * wt.ofLp 0 := fun s s' ↦ by
      simp only [twoStateIIDMDP, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      fin_cases s <;> fin_cases s' <;> simp [twoStateFeature]; ring
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    have hc := hcoord (ω t).1 (ω (t + 1)).1
    change ‖(wt + (3 * (twoStateIIDMDP.reward 0 (ω t).1 (ω t).2 - 0 +
        ⟪twoStateFeature (ω (t + 1)).1, wt⟫ - ⟪twoStateFeature (ω t).1, wt⟫)) •
        twoStateFeature (ω t).1).ofLp 0‖ ^ 2 = _
    rw [hc, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    split_ifs <;> ring
  let Φ : (ℕ → Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1)) → ℕ → ℝ := fun ω t ↦
    (if (ω t).1 = 0 then (2 : ℝ) else 1) *
      ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 t‖ ^ 2
  let sa₀ : Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1) := (0, fun _ ↦ 0)
  have hΦ_int : ∀ t : ℕ, Integrable (fun ω ↦ Φ ω t)
      (trajectoryLaw twoStateIIDMDP twoStateIIDPolicy 0) := fun t ↦ by
    have heq : (fun ω ↦ Φ ω t) = fun ω ↦
        Φ (extendPrefix t sa₀ (frestrictLe t ω)) t := by
      funext ω
      have hc := (singleAgent_congr_le (twoStateIIDMDP.reward 0) twoStateFeature 3 w₀ 0 (t := t)
        (ω₁ := ω) (ω₂ := extendPrefix t sa₀ (frestrictLe t ω))
        fun j hj ↦ (extendPrefix_frestrictLe t sa₀ ω hj).symm).1
      have hst : (extendPrefix t sa₀ (frestrictLe t ω) t).1 = (ω t).1 := by
        rw [extendPrefix_frestrictLe t sa₀ ω le_rfl]
      simp only [Φ, hc, hst]
    rw [heq]
    exact integrable_comp_frestrictLe (trajectoryLaw twoStateIIDMDP twoStateIIDPolicy 0) t
      (fun p ↦ Φ (extendPrefix t sa₀ p) t)
  have hw_int : ∀ t : ℕ,
      Integrable (fun ω ↦ ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 t‖ ^ 2)
        (trajectoryLaw twoStateIIDMDP twoStateIIDPolicy 0) := fun t ↦ by
    have heq :
        (fun ω ↦ ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 t‖ ^ 2) =
        fun ω ↦ ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3
          (extendPrefix t sa₀ (frestrictLe t ω)) w₀ 0 t‖ ^ 2 := by
      funext ω
      rw [(singleAgent_congr_le (twoStateIIDMDP.reward 0) twoStateFeature 3 w₀ 0 (t := t)
        (ω₁ := ω) (ω₂ := extendPrefix t sa₀ (frestrictLe t ω))
        fun j hj ↦ (extendPrefix_frestrictLe t sa₀ ω hj).symm).1]
    rw [heq]
    exact integrable_comp_frestrictLe (trajectoryLaw twoStateIIDMDP twoStateIIDPolicy 0) t
      (fun p ↦ ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3
        (extendPrefix t sa₀ p) w₀ 0 t‖ ^ 2)
  have hΦ_rec : ∀ t : ℕ,
      ∫ ω, Φ ω t ∂trajectoryLaw twoStateIIDMDP twoStateIIDPolicy 0 = 2 * (3 / 2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      have h0 : ∀ ω, Φ ω 0 = if (ω 0).1 = 0 then (2 : ℝ) else 1 := fun ω ↦ by
        simp only [Φ, singleAgentW_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, w₀]
        norm_num
      simp_rw [h0]
      rw [integral_eval_eq_sum twoStateIIDMDP twoStateIIDPolicy 0 0
        (fun sa ↦ if sa.1 = 0 then (2 : ℝ) else 1)]
      simp only [pow_zero, Matrix.one_apply, Fin.sum_univ_two]
      have hpol0 : ∑ a : JointAct (fun _ : Fin 1 ↦ Fin 1),
          (jointPolicy twoStateIIDPolicy 0 a).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← (jointPolicy twoStateIIDPolicy 0).tsum_coe, tsum_fintype,
          ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ _)]
      simp_rw [← Finset.sum_mul, hpol0]
      norm_num
    | succ t ih =>
      let wp : (∀ _ : Finset.Iic t, Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1)) → ℝ := fun p ↦
        ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3
          (extendPrefix t sa₀ p) w₀ 0 t‖ ^ 2
      let gCond : (∀ _ : Finset.Iic t, Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1)) →
          (ℕ → Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1)) → ℝ := fun p ω' ↦
        (if (ω' (t + 1)).1 = 0 then (2 : ℝ) else 1) *
          ((if (p ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 = 0 ∧ (ω' (t + 1)).1 = 1
              then (4 : ℝ) else 1) * wp p)
      have hΦ_eq : ∀ ω, Φ ω (t + 1) = gCond (frestrictLe t ω) ω := fun ω ↦ by
        dsimp only [Φ, gCond, wp]
        rw [hw_step]
        have hc := (singleAgent_congr_le (twoStateIIDMDP.reward 0) twoStateFeature 3 w₀ 0 (t := t)
          (ω₁ := ω) (ω₂ := extendPrefix t sa₀ (frestrictLe t ω))
          fun j hj ↦ (extendPrefix_frestrictLe t sa₀ ω hj).symm).1
        rw [hc]
        rfl
      let gFin : (∀ _ : Finset.Iic t, Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1)) ×
          (Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1)) → ℝ := fun q ↦
        (if q.2.1 = 0 then (2 : ℝ) else 1) *
          ((if (q.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 = 0 ∧ q.2.1 = 1
              then (4 : ℝ) else 1) * wp q.1)
      have hg_meas : Measurable gCond.uncurry := by
        have hcomp : gCond.uncurry =
            gFin ∘ fun pω ↦ (pω.1, pω.2 (t + 1)) := rfl
        rw [hcomp]
        exact (measurable_of_finite gFin).comp
          (measurable_fst.prodMk ((measurable_pi_apply (t + 1)).comp measurable_snd))
      have hg_bd : ∃ C : ℝ, ∀ p ω', |gCond p ω'| ≤ C := by
        refine ⟨∑ q, |gFin q|, fun p ω' ↦ ?_⟩
        exact Finset.single_le_sum (fun q _ ↦ abs_nonneg (gFin q))
          (Finset.mem_univ (p, ω' (t + 1)))
      have hcond := integral_trajectoryLaw_cond twoStateIIDMDP twoStateIIDPolicy 0 t gCond
        hg_meas hg_bd
      simp_rw [hΦ_eq]
      rw [hcond]
      have hinner : ∀ ω,
          ∫ ω' : ℕ → Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1), gCond (frestrictLe t ω) ω'
            ∂Kernel.traj (X := fun _ : ℕ ↦ Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1))
              (stateActionPrefixKernel twoStateIIDMDP twoStateIIDPolicy) t (frestrictLe t ω) =
            (3 / 2 : ℝ) * Φ ω t := fun ω ↦ by
        have hshift := integral_traj_eval_shift twoStateIIDMDP twoStateIIDPolicy t
          (frestrictLe t ω) 0
          (fun sa' ↦ (if sa'.1 = 0 then (2 : ℝ) else 1) *
            ((if (ω t).1 = 0 ∧ sa'.1 = 1 then (4 : ℝ) else 1) * wp (frestrictLe t ω)))
        simp only [Nat.add_zero] at hshift
        have heq_int :
            (∫ ω' : ℕ → Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1), gCond (frestrictLe t ω) ω'
              ∂Kernel.traj (X := fun _ : ℕ ↦ Fin 2 × JointAct (fun _ : Fin 1 ↦ Fin 1))
                (stateActionPrefixKernel twoStateIIDMDP twoStateIIDPolicy) t
                (frestrictLe t ω)) =
            ∑ u : Fin 2, shiftedStateDist twoStateIIDMDP twoStateIIDPolicy (ω t) 0 u *
              ∑ a : JointAct (fun _ : Fin 1 ↦ Fin 1),
                (jointPolicy twoStateIIDPolicy u a).toReal *
                  ((if u = 0 then (2 : ℝ) else 1) *
                    ((if (ω t).1 = 0 ∧ u = 1 then (4 : ℝ) else 1) * wp (frestrictLe t ω))) :=
          hshift
        rw [heq_int]
        have hsh : ∀ u : Fin 2,
            shiftedStateDist twoStateIIDMDP twoStateIIDPolicy (ω t) 0 u = (1 / 2 : ℝ) := fun u ↦ by
          rw [shiftedStateDist_eq, pow_zero]
          simp only [Matrix.one_apply, Fin.sum_univ_two, twoStateIIDMDP]
          fin_cases u <;> simp [unifFin2PMF_apply_toReal]
        have hpol : ∀ u : Fin 2, ∑ a : JointAct (fun _ : Fin 1 ↦ Fin 1),
            (jointPolicy twoStateIIDPolicy u a).toReal = 1 := fun u ↦ by
          rw [← ENNReal.toReal_one, ← (jointPolicy twoStateIIDPolicy u).tsum_coe, tsum_fintype,
            ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ _)]
        simp_rw [hsh, ← Finset.sum_mul, hpol, one_mul]
        rw [Fin.sum_univ_two]
        have hwp_eq : wp (frestrictLe t ω) =
            ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 t‖ ^ 2 := by
          dsimp only [wp]
          rw [(singleAgent_congr_le (twoStateIIDMDP.reward 0) twoStateFeature 3 w₀ 0 (t := t)
            (ω₁ := extendPrefix t sa₀ (frestrictLe t ω)) (ω₂ := ω)
            fun j hj ↦ extendPrefix_frestrictLe t sa₀ ω hj).1]
        rw [hwp_eq]
        dsimp only [Φ]
        rcases Fin.eq_zero_or_eq_succ (ω t).1 with h0 | ⟨j, hj⟩
        · rw [h0]; norm_num; ring
        · have h1 : (ω t).1 = 1 := by fin_cases j; exact hj
          rw [h1]; norm_num; ring
      simp_rw [hinner, integral_const_mul, ih, pow_succ]
      ring
  have hlb : ∀ T : ℕ, (3 / 2 : ℝ) ^ T ≤
      ∫ ω, ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 T - wStar‖ ^ 2
        ∂trajectoryLaw twoStateIIDMDP twoStateIIDPolicy 0 := fun T ↦ by
    simp_rw [hwStar, sub_zero]
    have hΦ_le : ∀ ω, Φ ω T ≤
        2 * ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 T‖ ^ 2 := fun ω ↦ by
      dsimp only [Φ]
      have hsq : 0 ≤ ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0 T‖ ^ 2 :=
        sq_nonneg _
      split_ifs <;> linarith
    have hint := integral_mono (hΦ_int T) ((hw_int T).const_mul 2) hΦ_le
    rw [hΦ_rec T, integral_const_mul] at hint
    linarith
  refine ⟨twoStateIIDMDP, twoStateIIDPolicy, twoStateFeature, 1,
    twoState_irreducibleAperiodic, 0, w₀, 0,
    twoState_hasBoundedRewards, twoState_isValidFeatureMap, hlb, ?_⟩
  rintro ⟨c₁, c₂, c₃, τ, hc₁, hc₂, hc₃, hbound⟩
  let B₀ : ℝ :=
    c₂ * (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (0 - J) ^ 2) + 1 / 3) ^ 2 + c₃ * 3 * (τ : ℝ)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max B₀ 0)
  have hpow_odd : (1 - c₁ * 3) ^ (2 * k + 1) ≤ 1 := by
    by_cases hnn : 0 ≤ 1 - c₁ * 3
    · have hle1 : 1 - c₁ * 3 ≤ 1 := by linarith
      calc (1 - c₁ * 3) ^ (2 * k + 1) ≤ (1 : ℝ) ^ (2 * k + 1) :=
            pow_le_pow_left₀ hnn hle1 _
        _ = 1 := one_pow _
    · push Not at hnn
      have heven : 0 ≤ (1 - c₁ * 3) ^ (2 * k) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) k
      rw [pow_succ]
      nlinarith only [heven, hnn]
  have hT_le : τ ≤ τ + (2 * k + 1) := Nat.le_add_right τ _
  have hup := hbound (τ + (2 * k + 1)) hT_le
  rw [Nat.add_sub_cancel_left] at hup
  have hsq_nn : 0 ≤ (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (0 - J) ^ 2) + 1 / 3) ^ 2 := sq_nonneg _
  have hup_B₀ :
      ∫ ω, ‖singleAgentW (twoStateIIDMDP.reward 0) twoStateFeature 3 ω w₀ 0
          (τ + (2 * k + 1)) - wStar‖ ^ 2
        ∂trajectoryLaw twoStateIIDMDP twoStateIIDPolicy 0 ≤ B₀ := by
    have hmul : c₂ * (1 - c₁ * 3) ^ (2 * k + 1) *
        (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (0 - J) ^ 2) + 1 / 3) ^ 2 ≤
        c₂ * (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (0 - J) ^ 2) + 1 / 3) ^ 2 := by
      have h1 : c₂ * (1 - c₁ * 3) ^ (2 * k + 1) ≤ c₂ * 1 :=
        mul_le_mul_of_nonneg_left hpow_odd hc₂.le
      have h2 := mul_le_mul_of_nonneg_right h1 hsq_nn
      simpa using h2
    dsimp only [B₀, wStar, J] at hmul hup ⊢
    linarith only [hup, hmul]
  have hlow := hlb (τ + (2 * k + 1))
  have hbern : 1 + (k : ℝ) * (1 / 2) ≤ (3 / 2 : ℝ) ^ k := by
    have h1 := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) k
    norm_num at h1 ⊢
    linarith only [h1]
  have hpow_mono : (3 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ (τ + (2 * k + 1)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hB₀_lt : B₀ < 1 + (k : ℝ) * (1 / 2) := by
    have hmax : B₀ ≤ max B₀ 0 := le_max_left _ _
    linarith only [hk, hmax]
  linarith only [hlow, hup_B₀, hbern, hpow_mono, hB₀_lt]

end LazyCycleModel

end Papers.arxiv_2403_15935

end
end
