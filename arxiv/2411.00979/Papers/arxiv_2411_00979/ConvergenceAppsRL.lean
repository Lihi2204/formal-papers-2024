module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.PolicyAndGames
public import Papers.arxiv_2411_00979.StepSizeSchedules

import PaperLib.Optimization.FirstOrder.BregmanMartingale
import Papers.arxiv_2411_00979.ConvergenceCaseOne

/-!
# Section 4.1 RL Policy Evaluation Convergence (`arXiv:2411.00979`)

End-to-end convergence bounds for Section 4.1 policy evaluation in reinforcement learning
(`rl_rem_convergence_le`, `rl_remCanon_convergence_le`) using `remGreedyStep` and
`rlActiveSummand` (`impProbQ`), giving `O(1 / max(k, (1 + α)^{k-1}))` decay in squared Euclidean
distance.

## Source correspondence

Read against `main.tex` (`sec:apps`, lines 683–718,
`arXiv:2411.00979v1`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

private lemma remGreedyStep_pos {Lval γ qStar : ℝ} (hL : 0 < Lval) (hγ : 0 ≤ γ)
    (hq : 0 ≤ qStar) {i : ℕ} (hi : 1 ≤ i) : 0 < remGreedyStep Lval γ qStar i := by
  by_cases h0 : γ = 0
  · subst h0; rw [remGreedyStep_eq_remConstStep_of_zero]; exact remConstStep_pos hL hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | k
    · omega
    · rw [remGreedyStep_one]; exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
    · rw [remGreedyStep_succ_succ Lval γ qStar h0]
      have hA_nn := remA_nonneg (remGreedyStep_nonneg qStar hL hγ) (k + 1)
      exact lt_min
        (mul_pos (Real.sqrt_pos.mpr (by linarith)) (ih (k + 1) (by omega) (by omega)))
        (div_pos (by nlinarith) (by positivity))

/-! ### 1. Section 4.1 — Policy Evaluation in Reinforcement Learning -/

section RLConvergence

/-- **Section 4.1 RL Policy Evaluation Convergence (`IsRemSampling`)**: under active-support
importance sampling `p = impProbQ (rlActiveLipConst ...)` and adaptive greedy step sizes
`a = remGreedyStep (4 * ‖λ‖_{1/2}) μ (1 / (2 * nnz(Π)))`, the squared Euclidean error satisfies
both the `remA a k` bound and the simultaneous linear-and-geometric decay rate with
`α = min (1 / (22 * nnz(Π))) (μ / (40 * ‖λ‖_{1/2}))`. -/
theorem rl_rem_convergence_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μS : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {d n N : ℕ}
    (Φ : Fin n → EuclideanSpace ℝ (Fin d)) (pTrans rTrans : Fin n → Fin n → Fin N → ℝ)
    (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ) (hπ : IsProbDist πStat)
    (hν : ∀ s, IsProbDist (ν s)) (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a))
    (β : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hsm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ
      (rlOpG Φ pTrans rTrans ν πStat β))
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hxStar : rlOpG Φ pTrans rTrans ν πStat β xStar = 0)
    {J J' : ℕ → Ω → Fin (rlSupport pTrans ν πStat).card}
    (hs : IsRemSampling μS ℱ ℱp
      (impProbQ (rlActiveLipConst Φ pTrans ν πStat β μ))
      (impProbQ (rlActiveLipConst Φ pTrans ν πStat β μ)) J J')
    {k : ℕ} (hk : 1 ≤ k) :
    let Fcomp := rlActiveSummand Φ pTrans rTrans ν πStat β μ
    let Lvec := rlActiveLipConst Φ pTrans ν πStat β μ
    let p := impProbQ Lvec
    let m := (rlSupport pTrans ν πStat).card
    let Lval := 4 * lhalfNormVec Lvec
    let qStar := 1 / (2 * (m : ℝ))
    let a := remGreedyStep Lval μ qStar
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (μ / 2) * ‖x‖ ^ 2
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let α := min (qStar / 11) (μ / (10 * Lval))
    ∫ ω, ‖xStar - remX Set.univ Fcomp g ψ x₀ p a J J' k ω‖ ^ 2 ∂μS ≤
      2 * ‖xStar - x₀‖ ^ 2 / (remA a k * μ + 1) ∧
    ∫ ω, ‖xStar - remX Set.univ Fcomp g ψ x₀ p a J J' k ω‖ ^ 2 ∂μS ≤
      2 * ‖xStar - x₀‖ ^ 2 / ((Real.sqrt (2 / 3) / (10 * Lval)) *
        max (k : ℝ) ((1 + α) ^ (k - 1)) * μ + 1) := by
  intro Fcomp Lvec p m Lval qStar a g ψ α
  obtain ⟨t₀, ht₀⟩ := (rl_isProbDist_rlJointDist hπ hν hp).exists_pos
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨t₀, rl_mem_rlSupport_iff.mpr ht₀.ne'⟩
  have hne_m : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let k₀ : Fin m := (rlSupport pTrans ν πStat).equivFin ⟨t₀, rl_mem_rlSupport_iff.mpr ht₀.ne'⟩
  have hk₀_pos : 0 < Lvec k₀ := by
    dsimp only [Lvec]; rw [rlActiveLipConst_apply, Equiv.symm_apply_apply]
    rcases t₀ with ⟨s, sPlus, a₀⟩; rw [rlLipConstTriple_apply]; exact mul_pos ht₀ (by positivity)
  have hLval : 0 < Lval := mul_pos (by norm_num) (by
    rw [lhalfNormVec_of_nonneg fun j ↦ (isCompLipschitz_iff.mp
      (rl_isCompLipschitz_rlActiveSummand Φ pTrans rTrans ν πStat β hμ.le hπ.nonneg
        (fun s ↦ (hν s).nonneg) (fun s sPlus a₀ ↦ (hp s a₀).nonneg sPlus)) j).1]
    exact sq_pos_of_pos (sum_sqrt_pos_of_exists_pos ⟨k₀, hk₀_pos⟩))
  have hp_pos : ∀ j, 0 < p j := impProbQ_pos ⟨k₀, hk₀_pos⟩
  have hqStar : 0 < qStar := by dsimp only [qStar]; positivity
  have hqStar_le : ∀ j, qStar ≤ p j := one_div_two_mul_le_impProbQ ⟨k₀, hk₀_pos⟩
  have hqStar_le1 : qStar ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    rw [show qStar = 1 / (2 * (m : ℝ)) from rfl, div_le_one (by positivity)]; linarith
  have hsum := rl_isFiniteSumDecomp_rlActiveSummand Φ (rTrans := rTrans) hπ hν hp β μ
  obtain ⟨_, hg_sc, hsol_iff⟩ := rl_opG_eq_zero_iff_isMintyGMVISol Φ pTrans rTrans ν πStat β hμ.le
    hsm
  have hsol := (hsol_iff xStar).mp hxStar
  have hψ_sc : TauCeti.IsStronglyConvexWrt Set.univ (norm : EuclideanSpace ℝ (Fin d) → ℝ) 1 ψ :=
    TauCeti.isStronglyConvexWrt_norm_iff.mpr (Optimization.strongConvexOn_half_norm_sq convex_univ)
  have hdiff_x₀ : DifferentiableAt ℝ ψ x₀ := (hasFDerivAt_half_norm_sq x₀).differentiableAt
  have hlpq := (rl_isLpqBound_and_Lpq_le_impProbQ Φ (rTrans := rTrans) hπ hν hp β hμ).1
  have hstep := fun j ↦
    remGreedyStep_satisfies_conditions hLval hμ.le hqStar.le (hqStar_le j)
  have hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ Set.univ, IsMinOn (remProxObj g ψ x₀ zPt A) Set.univ u :=
    fun zPt A hA ↦ exists_isMinOn_remProxObj_of_closed ⟨x₀, Set.mem_univ x₀⟩ isClosed_univ
      TauCeti.isDualNormPair_norm hψ_sc (by fun_prop) (hg_sc.convexOn hμ.le)
      (by fun_prop : Continuous g).continuousOn.lowerSemicontinuousOn hA
  have hbound := integral_pNorm_sub_remX_sq_le hs hsum TauCeti.isDualNormPair_norm hμ.le hg_sc hψ_sc
    (Set.mem_univ x₀) hdiff_x₀ hp_pos hp_pos hlpq (remGreedyStep_zero Lval μ qStar)
    (remGreedyStep_nonneg qStar hLval hμ.le) hk
    (fun i _ ↦ remGreedyStep_pos hLval hμ.le hqStar.le (Finset.mem_Icc.mp ‹_›).1)
    (fun j i hi1 _ ↦ (hstep j).1 i hi1) (fun i hi ↦ (hstep ⟨0, hm_pos⟩).2.1 i
      (Finset.mem_Icc.mp hi).1) hex hsol
  have hbreg : 4 * bregmanDivergence ψ xStar x₀ = 2 * ‖xStar - x₀‖ ^ 2 := by
    rw [bregmanDivergence_half_norm_sq]; ring
  rw [hbreg] at hbound
  have hA_lb := le_remA_remGreedyStep hLval hμ hqStar hqStar_le1 hk
  have hdenom_lb : 0 < (Real.sqrt (2 / 3) / (10 * Lval)) *
      max (k : ℝ) ((1 + α) ^ (k - 1)) * μ + 1 := by
    have hα_nn : 0 ≤ α := le_min (by positivity) (by positivity)
    have hpow_nn : 0 ≤ (1 + α) ^ (k - 1) := pow_nonneg (by linarith) _
    have hmax_nn : 0 ≤ max (k : ℝ) ((1 + α) ^ (k - 1)) := le_max_of_le_right hpow_nn
    have hs_pos : 0 ≤ Real.sqrt (2 / 3) / (10 * Lval) :=
      div_nonneg (Real.sqrt_nonneg _) (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hs_pos hmax_nn) hμ.le]
  refine ⟨hbound, hbound.trans (div_le_div_of_nonneg_left (by positivity) hdenom_lb (by nlinarith))⟩

/-- **Canonical Section 4.1 RL Convergence** on `remCanonMeasure`. -/
theorem rl_remCanon_convergence_le {d n N : ℕ}
    (Φ : Fin n → EuclideanSpace ℝ (Fin d)) (pTrans rTrans : Fin n → Fin n → Fin N → ℝ)
    (ν : Fin n → Fin N → ℝ) (πStat : Fin n → ℝ) (hπ : IsProbDist πStat)
    (hν : ∀ s, IsProbDist (ν s)) (hp : ∀ s a, IsProbDist (fun sPlus ↦ pTrans s sPlus a))
    (β : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hsm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ
      (rlOpG Φ pTrans rTrans ν πStat β))
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hxStar : rlOpG Φ pTrans rTrans ν πStat β xStar = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let Fcomp := rlActiveSummand Φ pTrans rTrans ν πStat β μ
    let Lvec := rlActiveLipConst Φ pTrans ν πStat β μ
    let p := impProbQ Lvec
    let m := (rlSupport pTrans ν πStat).card
    let Lval := 4 * lhalfNormVec Lvec
    let qStar := 1 / (2 * (m : ℝ))
    let a := remGreedyStep Lval μ qStar
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (μ / 2) * ‖x‖ ^ 2
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let α := min (qStar / 11) (μ / (10 * Lval))
    ∫ ω, ‖xStar - remX Set.univ Fcomp g ψ x₀ p a
      (fun r ω ↦ ω (2 * r)) (fun r ω ↦ ω (2 * r + 1)) k ω‖ ^ 2 ∂(remCanonMeasure p p) ≤
      2 * ‖xStar - x₀‖ ^ 2 / ((Real.sqrt (2 / 3) / (10 * Lval)) *
        max (k : ℝ) ((1 + α) ^ (k - 1)) * μ + 1) := by
  intro Fcomp Lvec p m Lval qStar a g ψ α
  obtain ⟨t₀, ht₀⟩ := (rl_isProbDist_rlJointDist hπ hν hp).exists_pos
  let k₀ : Fin m := (rlSupport pTrans ν πStat).equivFin ⟨t₀, rl_mem_rlSupport_iff.mpr ht₀.ne'⟩
  have hk₀_pos : 0 < Lvec k₀ := by
    dsimp only [Lvec]; rw [rlActiveLipConst_apply, Equiv.symm_apply_apply]
    rcases t₀ with ⟨s, sPlus, a₀⟩; rw [rlLipConstTriple_apply]; exact mul_pos ht₀ (by positivity)
  have hp_dist := isProbDist_impProbQ ⟨k₀, hk₀_pos⟩
  exact (rl_rem_convergence_le Φ pTrans rTrans ν πStat hπ hν hp β hμ hsm hxStar
    (isRemSampling_canon hp_dist.nonneg hp_dist.sum_eq_one hp_dist.nonneg hp_dist.sum_eq_one)
    hk).2

end RLConvergence

end Papers.arxiv_2411_00979
