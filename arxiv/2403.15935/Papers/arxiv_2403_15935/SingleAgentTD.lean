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

public import Papers.arxiv_2403_15935.TrajectorySA

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite-Time Convergence of Single-Agent TD(0) (`arXiv:2403.15935`)

This module establishes the finite-time mean-square convergence bounds for Algorithm 2
(`alg: sa_average`) unconditionally under standard Lean axioms, via a self-contained Lyapunov-drift
analysis following Srikant & Ying (2019, Theorem 7) and Appendix A of `arXiv:2403.15935`:

1. **Diagonal Lyapunov quadratic form and lag-`\tau` Markov bias bound**
   (`abs_cond_markov_bias_le`).
2. **Core single-agent TD(0) convergence for `avgReward mdp`**
   (`singleAgentTD_avgReward_convergence`).
3. **Theorem 2 (`thm: single_agent`, Eq. 12, L1352–1361 & L1481–1483)**
   (`singleAgentTD_joint_convergence`, `singleAgentTD_convergence`): finite-time convergence of
   single-agent average-reward TD(0) for `N = 1` with step size `\beta \in (0, \beta_0]` and
   horizon `T \ge \tau(\beta)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Preorder
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_15935

/-! ### Diagonal Lyapunov Form and Lag-`\tau` Markov Bias Bound -/

section LyapunovDrift

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}
variable [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)]
variable [∀ i, DiscreteMeasurableSpace (Act i)]

/-- Diagonal Lyapunov quadratic form
`V_\gamma(u, v) = u^\top \mathrm{diag}(\gamma, 1, \dots, 1) v`. -/
private def diagBilin (γ : ℝ) (u v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  u.ofLp ⬝ᵥ (Matrix.diagonal (Fin.cons (α := fun _ ↦ ℝ) γ fun _ : Fin n ↦ (1 : ℝ)) *ᵥ v.ofLp)

private theorem diagBilin_symm (γ : ℝ) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    diagBilin γ u v = diagBilin γ v u := by
  simp only [diagBilin, dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem diagBilin_add_right (γ : ℝ) (u v₁ v₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    diagBilin γ u (v₁ + v₂) = diagBilin γ u v₁ + diagBilin γ u v₂ := by
  simp only [diagBilin]
  change u.ofLp ⬝ᵥ (_ *ᵥ (v₁.ofLp + v₂.ofLp)) = _
  rw [mulVec_add, dotProduct_add]

private theorem diagBilin_smul_right (γ c : ℝ) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    diagBilin γ u (c • v) = c * diagBilin γ u v := by
  simp only [diagBilin]
  change u.ofLp ⬝ᵥ (_ *ᵥ (c • v.ofLp)) = _
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

private theorem diagBilin_add_diag (γ : ℝ) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    diagBilin γ (u + v) (u + v) =
      diagBilin γ u u + 2 * diagBilin γ u v + diagBilin γ v v := by
  rw [diagBilin_add_right, diagBilin_symm γ (u + v) u, diagBilin_symm γ (u + v) v,
    diagBilin_add_right, diagBilin_add_right, diagBilin_symm γ v u]
  ring

private theorem diagBilin_bounds (γ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    min γ 1 * ‖u‖ ^ 2 ≤ diagBilin γ u u ∧ diagBilin γ u u ≤ max γ 1 * ‖u‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = ∑ i : Fin (n + 1), u.ofLp i * u.ofLp i := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  rw [hnorm, diagBilin, dotProduct, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mulVec_diagonal]
    have hci : min γ 1 ≤ Fin.cons (α := fun _ ↦ ℝ) γ (fun _ : Fin n ↦ (1 : ℝ)) i :=
      Fin.cases (min_le_left γ 1) (fun _ ↦ min_le_right γ 1) i
    nlinarith [mul_self_nonneg (u.ofLp i)]
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mulVec_diagonal]
    have hci : Fin.cons (α := fun _ ↦ ℝ) γ (fun _ : Fin n ↦ (1 : ℝ)) i ≤ max γ 1 :=
      Fin.cases (le_max_left γ 1) (fun _ ↦ le_max_right γ 1) i
    nlinarith [mul_self_nonneg (u.ofLp i)]

private theorem abs_diagBilin_le {γ : ℝ} (hγ : 0 < γ) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    |diagBilin γ u v| ≤ max γ 1 * ‖u‖ * ‖v‖ := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (Fin.cons (α := fun _ ↦ ℝ) γ fun _ : Fin n ↦ (1 : ℝ))
  let Pv : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (P *ᵥ v.ofLp)
  have hinner : diagBilin γ u v = ⟪u, Pv⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [diagBilin, P, Pv, dotProduct, mul_comm]
  have hPv_sq : ‖Pv‖ ^ 2 ≤ (max γ 1 * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hci : Fin.cons (α := fun _ ↦ ℝ) γ (fun _ : Fin n ↦ (1 : ℝ)) i ≤ max γ 1 :=
      Fin.cases (le_max_left γ 1) (fun _ ↦ le_max_right γ 1) i
    have hci_nn : 0 ≤ Fin.cons (α := fun _ ↦ ℝ) γ (fun _ : Fin n ↦ (1 : ℝ)) i :=
      Fin.cases hγ.le (fun _ ↦ zero_le_one) i
    change ‖(P *ᵥ v.ofLp) i‖ ^ 2 ≤ max γ 1 ^ 2 * ‖v.ofLp i‖ ^ 2
    rw [mulVec_diagonal, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hci_nn hci 2) (sq_nonneg _)
  have hPv : ‖Pv‖ ≤ max γ 1 * ‖v‖ := by
    have hnn : 0 ≤ max γ 1 * ‖v‖ := by positivity
    nlinarith [norm_nonneg Pv]
  rw [hinner]
  calc |⟪u, Pv⟫| ≤ ‖u‖ * ‖Pv‖ := abs_real_inner_le_norm u Pv
    _ ≤ ‖u‖ * (max γ 1 * ‖v‖) := mul_le_mul_of_nonneg_left hPv (norm_nonneg u)
    _ = max γ 1 * ‖u‖ * ‖v‖ := by ring

/-- Markov conditional bias bound at lag `\tau` (for `m = t - \tau`, `k = \tau - 1`):
`|\int v^\top P ((A_t - \tilde{\Psi}) v + b_t) \, d(\text{traj } m\, x)|
\le \frac{\beta}{2} \max(\gamma, 1) (3 \|v\|^2 + b_{\max} \|v\|)`. -/
private theorem abs_cond_markov_bias_le [DecidableEq S] [Nonempty S]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) {rMax : ℝ} (hA : IsIrreducibleAperiodic mdp π)
    (hr : HasBoundedRewards mdp rMax) (hφ : IsValidFeatureMap φ)
    {γ β : ℝ} (hγ : 0 < γ) (m k : ℕ)
    (hmix : ∀ u₁ : S,
      ∑ u : S, |(stateTransitionMatrix mdp π ^ k) u₁ u - stationaryDist mdp π hA u| ≤ β / 2)
    (x : ∀ _ : Finset.Iic m, S × JointAct Act) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    let d := stationaryDist mdp π hA
    let J := steadyStateObj mdp π d
    let wStar := tdFixedPoint mdp π φ d
    let Ψt := augmentedMatrix mdp π φ d
    |∫ ω' : ℕ → S × JointAct Act,
        diagBilin γ v
          (WithLp.toLp 2 ((stepAugMat φ (ω' (m + 1 + k)).1 (ω' (m + 1 + k + 1)).1 - Ψt) *ᵥ v.ofLp) +
            stepNoiseVec mdp φ J wStar (ω' (m + 1 + k)).1 (ω' (m + 1 + k)).2
              (ω' (m + 1 + k + 1)).1)
        ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
          (stateActionPrefixKernel mdp π) m x| ≤
      (β / 2) * max γ 1 * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖) := by
  dsimp only
  let d := stationaryDist mdp π hA
  let J := steadyStateObj mdp π d
  let wStar := tdFixedPoint mdp π φ d
  let Ψt := augmentedMatrix mdp π φ d
  let lMax := max γ 1
  have hlMax_pos : 0 < lMax := lt_of_lt_of_le one_pos (le_max_right γ 1)
  have hφ_bd : ∀ u : S, ‖φ u‖ ≤ 1 := ((isValidFeatureMap_iff φ).mp hφ).1
  let sa₀ := x ⟨m, Finset.mem_Iic.mpr le_rfl⟩
  let q : S → ℝ := shiftedStateDist mdp π sa₀ k
  have hq_sum : ∑ u : S, q u = 1 := by
    have htrans : ∑ u₁ : S, (mdp.transition sa₀.1 sa₀.2 u₁).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← (mdp.transition sa₀.1 sa₀.2).tsum_coe, tsum_fintype,
        ENNReal.toReal_sum (fun u₁ _ ↦ PMF.apply_ne_top _ _)]
    have hrow : ∀ u₁ : S, ∑ u : S, (stateTransitionMatrix mdp π ^ k) u₁ u = 1 := fun u₁ ↦ by
      have hstoch : stateTransitionMatrix mdp π ^ k ∈ rowStochastic ℝ S :=
        pow_mem (stateTransitionMatrix_mem_rowStochastic mdp π) k
      have h := congrFun (mem_rowStochastic.mp hstoch).2 u₁
      simpa [Matrix.mulVec, dotProduct] using h
    simp only [q, shiftedStateDist_eq]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one, htrans]
  have hd_sum : ∑ u : S, d u = 1 := stationaryDist_sum_eq_one mdp π hA
  have hsum_pol : ∀ u : S, ∑ a : JointAct Act, (jointPolicy π u a).toReal = 1 := fun u ↦ by
    rw [← ENNReal.toReal_one, ← (jointPolicy π u).tsum_coe, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ _)]
  have hsum_trans : ∀ (u : S) (a : JointAct Act), ∑ u' : S, (mdp.transition u a u').toReal = 1 :=
    fun u a ↦ by
      rw [← ENNReal.toReal_one, ← (mdp.transition u a).tsum_coe, tsum_fintype,
        ENNReal.toReal_sum (fun u' _ ↦ PMF.apply_ne_top _ _)]
  let g : S × JointAct Act → S → ℝ := fun sa u' ↦
    diagBilin γ v
      (WithLp.toLp 2 ((stepAugMat φ sa.1 u' - Ψt) *ᵥ v.ofLp) +
        stepNoiseVec mdp φ J wStar sa.1 sa.2 u')
  let G : S → ℝ := fun u ↦
    ∑ a : JointAct Act, (jointPolicy π u a).toReal *
      ∑ u' : S, (mdp.transition u a u').toReal *
        diagBilin γ v
          (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) + stepNoiseVec mdp φ J wStar u a u')
  have hconst_term : ∀ u : S,
      ∑ a : JointAct Act, (jointPolicy π u a).toReal *
          ∑ u' : S, (mdp.transition u a u').toReal * g (u, a) u' =
        G u - diagBilin γ v (WithLp.toLp 2 (Ψt *ᵥ v.ofLp)) := fun u ↦ by
    have hsplit : ∀ (a : JointAct Act) (u' : S),
        g (u, a) u' =
          diagBilin γ v
              (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) + stepNoiseVec mdp φ J wStar u a u') -
            diagBilin γ v (WithLp.toLp 2 (Ψt *ᵥ v.ofLp)) := fun a u' ↦ by
      have hvec :
          WithLp.toLp 2 ((stepAugMat φ u u' - Ψt) *ᵥ v.ofLp) + stepNoiseVec mdp φ J wStar u a u' =
            (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) + stepNoiseVec mdp φ J wStar u a u') +
              (-1 : ℝ) • WithLp.toLp 2 (Ψt *ᵥ v.ofLp) := by
        ext i
        simp [Matrix.sub_mulVec]
        ring
      dsimp only [g]
      rw [hvec, diagBilin_add_right, diagBilin_smul_right]
      ring
    simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_trans, one_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_pol, one_mul]
    rfl
  have hstat_G : ∑ u : S, d u * G u = diagBilin γ v (WithLp.toLp 2 (Ψt *ᵥ v.ofLp)) := by
    have hdiag_lin : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))),
        diagBilin γ v w = ∑ i : Fin (n + 1),
          (v.ofLp i * Fin.cons (α := fun _ ↦ ℝ) γ (fun _ : Fin n ↦ (1 : ℝ)) i) * w.ofLp i :=
      fun w ↦ by
        simp only [diagBilin, dotProduct, mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hvec_sum :
        ∑ u : S, d u • ∑ a : JointAct Act, (jointPolicy π u a).toReal •
          ∑ u' : S, (mdp.transition u a u').toReal •
            (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) + stepNoiseVec mdp φ J wStar u a u') =
          WithLp.toLp 2 (Ψt *ᵥ v.ofLp) := by
      have hsplit_vec :
          ∑ u : S, d u • ∑ a : JointAct Act, (jointPolicy π u a).toReal •
            ∑ u' : S, (mdp.transition u a u').toReal •
              (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) + stepNoiseVec mdp φ J wStar u a u') =
            (∑ u : S, d u • ∑ a : JointAct Act, (jointPolicy π u a).toReal •
              ∑ u' : S, (mdp.transition u a u').toReal •
                WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp)) +
            (∑ u : S, d u • ∑ a : JointAct Act, (jointPolicy π u a).toReal •
              ∑ u' : S, (mdp.transition u a u').toReal • stepNoiseVec mdp φ J wStar u a u') := by
        simp_rw [smul_add, Finset.sum_add_distrib, smul_add, Finset.sum_add_distrib, smul_add,
          Finset.sum_add_distrib]
      rw [hsplit_vec, sum_stepNoiseVec_eq_zero mdp π φ hA hφ, add_zero]
      ext i
      rw [piLp_sum_ofLp]
      have hcoord : ∀ u : S,
          (d u • ∑ a : JointAct Act, (jointPolicy π u a).toReal •
            ∑ u' : S, (mdp.transition u a u').toReal •
              WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp)).ofLp i =
          d u * ∑ a : JointAct Act, (jointPolicy π u a).toReal *
            ∑ u' : S, (mdp.transition u a u').toReal * (stepAugMat φ u u' *ᵥ v.ofLp) i := by
        intro u
        rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_ofLp]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_ofLp]
        congr 1
      simp_rw [hcoord]
      change ∑ u : S, d u * ∑ a : JointAct Act, (jointPolicy π u a).toReal *
          ∑ u' : S, (mdp.transition u a u').toReal * (stepAugMat φ u u' *ᵥ v.ofLp) i =
        (augmentedMatrix mdp π φ d *ᵥ v.ofLp) i
      rw [← sum_stepAugMat_eq_augmentedMatrix mdp π φ d hd_sum]
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have htrans_combine : ∀ u : S,
          ∑ a : JointAct Act, (jointPolicy π u a).toReal *
              ∑ u' : S, (mdp.transition u a u').toReal *
                ∑ j : Fin (n + 1), stepAugMat φ u u' i j * v.ofLp j =
            ∑ u' : S, stateTransitionMatrix mdp π u u' *
              ∑ j : Fin (n + 1), stepAugMat φ u u' i j * v.ofLp j := fun u ↦ by
        conv_lhs =>
          arg 2; ext a
          rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        rw [stateTransitionMatrix_apply, stateTransitionPMF_apply, ENNReal.toReal_sum]
        · simp_rw [ENNReal.toReal_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        · intro a _
          exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
      simp_rw [htrans_combine, Finset.mul_sum]
      trans ∑ u : S, ∑ u' : S, ∑ j : Fin (n + 1),
          d u * stateTransitionMatrix mdp π u u' * stepAugMat φ u u' i j * v.ofLp j
      · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · trans ∑ j : Fin (n + 1), ∑ u : S, ∑ u' : S,
            d u * stateTransitionMatrix mdp π u u' * stepAugMat φ u u' i j * v.ofLp j
        · trans ∑ u : S, ∑ j : Fin (n + 1), ∑ u' : S,
              d u * stateTransitionMatrix mdp π u u' * stepAugMat φ u u' i j * v.ofLp j
          · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u' _ ↦ by ring
    rw [← hvec_sum, hdiag_lin]
    simp_rw [piLp_sum_ofLp]
    have hcoord2 : ∀ (i : Fin (n + 1)) (u : S),
        (d u • ∑ a : JointAct Act, (jointPolicy π u a).toReal •
          ∑ u' : S, (mdp.transition u a u').toReal •
            (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) +
              stepNoiseVec mdp φ J wStar u a u')).ofLp i =
        d u * ∑ a : JointAct Act, (jointPolicy π u a).toReal *
          ∑ u' : S, (mdp.transition u a u').toReal *
            (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) +
              stepNoiseVec mdp φ J wStar u a u').ofLp i := by
      intro i u
      rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_ofLp]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_ofLp]
      congr 1
    simp_rw [hcoord2, G, hdiag_lin, Finset.mul_sum]
    trans ∑ u : S, ∑ a : JointAct Act, ∑ i : Fin (n + 1), ∑ u' : S,
        d u * ((jointPolicy π u a).toReal * ((mdp.transition u a u').toReal *
          (v.ofLp i * Fin.cons (α := fun _ ↦ ℝ) γ (fun _ : Fin n ↦ (1 : ℝ)) i *
            (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) +
              stepNoiseVec mdp φ J wStar u a u').ofLp i)))
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    · trans ∑ u : S, ∑ i : Fin (n + 1), ∑ a : JointAct Act, ∑ u' : S,
          d u * ((jointPolicy π u a).toReal * ((mdp.transition u a u').toReal *
            (v.ofLp i * Fin.cons (α := fun _ ↦ ℝ) γ (fun _ : Fin n ↦ (1 : ℝ)) i *
              (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) +
                stepNoiseVec mdp φ J wStar u a u').ofLp i)))
      · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u' _ ↦ by ring
  have hint_eq :
      ∫ ω' : ℕ → S × JointAct Act, g (ω' (m + 1 + k)) (ω' (m + 1 + k + 1)).1
        ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
          (stateActionPrefixKernel mdp π) m x =
        ∑ u : S, (q u - d u) * G u := by
    rw [integral_traj_eval_pair mdp π m x k g]
    simp_rw [hconst_term, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, ← hstat_G,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have hG_bd : ∀ u : S, |G u| ≤ lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖) := fun u ↦ by
    have hpt : ∀ (a : JointAct Act) (u' : S),
        |diagBilin γ v
            (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) + stepNoiseVec mdp φ J wStar u a u')| ≤
          lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖) := fun a u' ↦ by
      have h1 := abs_diagBilin_le hγ v
        (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) + stepNoiseVec mdp φ J wStar u a u')
      have hAst := (norm_toLp_mulVec_le_matL2Norm (stepAugMat φ u u') v).trans
        (mul_le_mul_of_nonneg_right (matL2Norm_stepAugMat_le φ hφ_bd u u') (norm_nonneg v))
      have hb := norm_stepNoiseVec_le mdp π φ hr hφ_bd d (stationaryDist_nonneg mdp π hA) hd_sum
        wStar u a u'
      have htri : ‖WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) +
          stepNoiseVec mdp φ J wStar u a u'‖ ≤ 3 * ‖v‖ + (4 * rMax + 2 * ‖wStar‖) :=
        (norm_add_le _ _).trans (add_le_add hAst hb)
      have hmul := mul_le_mul_of_nonneg_left htri (mul_nonneg hlMax_pos.le (norm_nonneg v))
      have hrew : lMax * ‖v‖ * (3 * ‖v‖ + (4 * rMax + 2 * ‖wStar‖)) =
          lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖) := by ring
      linarith
    calc |G u|
        ≤ ∑ a : JointAct Act, |(jointPolicy π u a).toReal *
            ∑ u' : S, (mdp.transition u a u').toReal *
              diagBilin γ v (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) +
                stepNoiseVec mdp φ J wStar u a u')| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : JointAct Act, (jointPolicy π u a).toReal *
            ∑ u' : S, (mdp.transition u a u').toReal *
              (lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖)) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc |∑ u' : S, (mdp.transition u a u').toReal *
                  diagBilin γ v (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) +
                    stepNoiseVec mdp φ J wStar u a u')|
              ≤ ∑ u' : S, |(mdp.transition u a u').toReal *
                  diagBilin γ v (WithLp.toLp 2 (stepAugMat φ u u' *ᵥ v.ofLp) +
                    stepNoiseVec mdp φ J wStar u a u')| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u' : S, (mdp.transition u a u').toReal *
                  (lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖)) := by
                refine Finset.sum_le_sum fun u' _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (hpt a u') ENNReal.toReal_nonneg
      _ = lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖) := by
          simp_rw [← Finset.sum_mul, hsum_trans, one_mul, ← Finset.sum_mul, hsum_pol, one_mul]
  change |∫ ω' : ℕ → S × JointAct Act, g (ω' (m + 1 + k)) (ω' (m + 1 + k + 1)).1
      ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
        (stateActionPrefixKernel mdp π) m x| ≤ _
  rw [hint_eq]
  have hl1 : ∑ u : S, |q u - d u| ≤ β / 2 := l1_dist_shiftedStateDist_le mdp π sa₀ k d hmix
  have hrMax_pos : 0 < rMax := ((hasBoundedRewards_iff mdp rMax).mp hr).1
  have hM_nn : 0 ≤ lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖) := by positivity
  calc |∑ u : S, (q u - d u) * G u|
      ≤ ∑ u : S, |(q u - d u) * G u| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : S, |q u - d u| * |G u| := by
        refine Finset.sum_congr rfl fun u _ ↦ abs_mul _ _
    _ ≤ ∑ u : S, |q u - d u| * (lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖)) :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hG_bd u) (abs_nonneg _)
    _ = (∑ u : S, |q u - d u|) * (lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (β / 2) * (lMax * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖)) :=
        mul_le_mul_of_nonneg_right hl1 hM_nn
    _ = (β / 2) * max γ 1 * (3 * ‖v‖ ^ 2 + (4 * rMax + 2 * ‖wStar‖) * ‖v‖) := by
        dsimp only [lMax]; ring

/-! ### Main Convergence Results (Theorem 2 and Lemma 2) -/

/-- Core finite-time mean-square convergence bound for single-agent TD(0) driven by `avgReward mdp`
(valid for any `N : ℕ`), proving both the joint `‖w_T - w^*‖^2 + (\mu_T - J_\pi)^2` bound
(L1481–1483) and logarithmic mixing time `\tau(\beta) \le C_\tau \log(1/\beta)`. -/
theorem singleAgentTD_avgReward_convergence [DecidableEq S] [Nonempty S]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (rMax : ℝ)
    (hA : IsIrreducibleAperiodic mdp π)
    (hr : HasBoundedRewards mdp rMax)
    (hφ : IsValidFeatureMap φ) :
    ∃ (c₁ c₂ c₃ Cτ β₀ : ℝ) (τ : ℝ → ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < Cτ ∧ 0 < β₀ ∧ β₀ ≤ 1 / 2 ∧
      ∀ β ∈ Set.Ioc (0 : ℝ) β₀,
        1 ≤ τ β ∧ (τ β : ℝ) ≤ Cτ * Real.log (1 / β) ∧
        SatisfiesMixingTime mdp π φ (stationaryDist mdp π hA) β (τ β) ∧
        0 < 1 - c₁ * β ∧ 1 - c₁ * β < 1 ∧
        ∀ (s₀ : S) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (T : ℕ), τ β ≤ T →
          ∫ ω,
              (‖singleAgentW (avgReward mdp) φ β ω w₀ μ₀ T -
                    tdFixedPoint mdp π φ (stationaryDist mdp π hA)‖ ^ 2 +
                (singleAgentMu (avgReward mdp) φ β ω w₀ μ₀ T -
                    steadyStateObj mdp π (stationaryDist mdp π hA)) ^ 2)
            ∂trajectoryLaw mdp π s₀ ≤
            c₂ * (1 - c₁ * β) ^ (T - τ β) *
                (Real.sqrt
                    (‖w₀ - tdFixedPoint mdp π φ (stationaryDist mdp π hA)‖ ^ 2 +
                      (μ₀ - steadyStateObj mdp π (stationaryDist mdp π hA)) ^ 2) +
                  rMax / 3) ^ 2 +
              c₃ * β * (τ β : ℝ) := by
  let d := stationaryDist mdp π hA
  let J := steadyStateObj mdp π d
  let wStar := tdFixedPoint mdp π φ d
  let Ψt := augmentedMatrix mdp π φ d
  have hφ_bd : ∀ u : S, ‖φ u‖ ≤ 1 := ((isValidFeatureMap_iff φ).mp hφ).1
  have hrMax_pos : 0 < rMax := ((hasBoundedRewards_iff mdp rMax).mp hr).1
  have hd_nn : ∀ s : S, 0 ≤ d s := stationaryDist_nonneg mdp π hA
  have hd_sum : ∑ s : S, d s = 1 := stationaryDist_sum_eq_one mdp π hA
  obtain ⟨τ, Cτ, hCτ_pos, hτ_spec⟩ := exists_mixingTime_log_bound mdp π φ hA hφ_bd
  obtain ⟨γ, α, hγ_pos, hα_pos, _, hlyap⟩ := exists_posDef_lyapunov_matrix mdp π φ hA hφ
  let lMin : ℝ := min γ 1
  let lMax : ℝ := max γ 1
  have hlMin_pos : 0 < lMin := lt_min hγ_pos one_pos
  have hlMax_ge1 : 1 ≤ lMax := le_max_right γ 1
  have hlMax_pos : 0 < lMax := lt_of_lt_of_le one_pos hlMax_ge1
  let B : ℝ := (4 * rMax + 2 * ‖wStar‖) / 3
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let κB : ℝ := 4 + 2 * ‖wStar‖ / rMax
  have hκB_ge4 : 4 ≤ κB := by
    have : 0 ≤ 2 * ‖wStar‖ / rMax := by positivity
    dsimp only [κB]; linarith
  have hκB_pos : 0 < κB := by linarith
  let c₁ : ℝ := α / (2 * lMax)
  let c₂ : ℝ := (9 / 4 : ℝ) * (lMax / lMin) * κB ^ 2
  let c₃ : ℝ := (1000 * lMax * B ^ 2) / (c₁ * lMin)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hc₃_pos : 0 < c₃ := by dsimp only [c₃]; positivity
  let sThr : ℝ := min (1 / (24 * Cτ)) (α / (4000 * lMax * Cτ))
  have hsThr_pos : 0 < sThr := lt_min (by positivity) (by positivity)
  let β₀ : ℝ := min (1 / 2) (min (lMax / α) (sThr ^ 2))
  have hβ₀_pos : 0 < β₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hβ₀_le : β₀ ≤ 1 / 2 := min_le_left _ _
  refine ⟨c₁, c₂, c₃, Cτ, β₀, τ, hc₁_pos, hc₂_pos, hc₃_pos, hCτ_pos, hβ₀_pos, hβ₀_le, ?_⟩
  intro β ⟨hβ_pos, hβ_le_β₀⟩
  have hβ_half : β ≤ 1 / 2 := hβ_le_β₀.trans hβ₀_le
  obtain ⟨hτ_ge1, hτ_log, hτ_sat, hτ_mix⟩ := hτ_spec β ⟨hβ_pos, hβ_half⟩
  have hβ_log_le : β * Real.log (1 / β) ≤ 2 * Real.sqrt β := by
    have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have hlog_eq : Real.log (1 / β) = 2 * Real.log (1 / Real.sqrt β) := by
      have h1 : 1 / β = (1 / Real.sqrt β) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hβ_pos.le]
      rw [h1, Real.log_pow]
      norm_num
    have hlog_le : Real.log (1 / Real.sqrt β) ≤ 1 / Real.sqrt β := by
      have h := Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt_pos)
      linarith
    calc β * Real.log (1 / β)
        = 2 * β * Real.log (1 / Real.sqrt β) := by rw [hlog_eq]; ring
      _ ≤ 2 * β * (1 / Real.sqrt β) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ = 2 * Real.sqrt β := by
          have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
          field_simp [hsqrt_pos.ne']
          linarith
  have hsqrt_le : Real.sqrt β ≤ sThr := by
    have h1 : β ≤ sThr ^ 2 := hβ_le_β₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc Real.sqrt β ≤ Real.sqrt (sThr ^ 2) := Real.sqrt_le_sqrt h1
      _ = sThr := Real.sqrt_sq hsThr_pos.le
  have hβτ_le_sThr : β * (τ β : ℝ) ≤ 2 * Cτ * sThr := by
    calc β * (τ β : ℝ)
        ≤ β * (Cτ * Real.log (1 / β)) := mul_le_mul_of_nonneg_left hτ_log hβ_pos.le
      _ = Cτ * (β * Real.log (1 / β)) := by ring
      _ ≤ Cτ * (2 * Real.sqrt β) := mul_le_mul_of_nonneg_left hβ_log_le hCτ_pos.le
      _ ≤ Cτ * (2 * sThr) := mul_le_mul_of_nonneg_left (by linarith) hCτ_pos.le
      _ = 2 * Cτ * sThr := by ring
  have hβτ_12 : β * (τ β : ℝ) ≤ 1 / 12 := by
    have h1 : sThr ≤ 1 / (24 * Cτ) := min_le_left _ _
    calc β * (τ β : ℝ) ≤ 2 * Cτ * sThr := hβτ_le_sThr
      _ ≤ 2 * Cτ * (1 / (24 * Cτ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 12 := by field_simp [hCτ_pos.ne']; ring
  have hβτ_drift : 1000 * lMax * (β * (τ β : ℝ)) ≤ α / 2 := by
    have h1 : sThr ≤ α / (4000 * lMax * Cτ) := min_le_right _ _
    calc 1000 * lMax * (β * (τ β : ℝ))
        ≤ 1000 * lMax * (2 * Cτ * sThr) :=
          mul_le_mul_of_nonneg_left hβτ_le_sThr (by positivity)
      _ ≤ 1000 * lMax * (2 * Cτ * (α / (4000 * lMax * Cτ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = α / 2 := by field_simp [hlMax_pos.ne', hCτ_pos.ne']; ring
  have hc₁β_half : c₁ * β ≤ 1 / 2 := by
    have h1 : β ≤ lMax / α := hβ_le_β₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [c₁]
    calc α / (2 * lMax) * β
        ≤ α / (2 * lMax) * (lMax / α) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp [hα_pos.ne', hlMax_pos.ne']
  have h1mc₁_pos : 0 < 1 - c₁ * β := by linarith
  have h1mc₁_lt1 : 1 - c₁ * β < 1 := by nlinarith
  refine ⟨hτ_ge1, hτ_log, hτ_sat, h1mc₁_pos, h1mc₁_lt1, ?_⟩
  intro s₀ w₀ μ₀ T hT
  have hAct_ne : Nonempty (JointAct Act) := ⟨fun i ↦ ((π i s₀).support_nonempty).some⟩
  let sa₀ : S × JointAct Act := (s₀, Classical.arbitrary (JointAct Act))
  let θ : (ℕ → S × JointAct Act) → ℕ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun ω t ↦ centeredIter mdp φ J wStar β ω w₀ μ₀ t
  let V : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun u ↦ diagBilin γ u u
  have hV_int : ∀ t : ℕ, Integrable (fun ω ↦ V (θ ω t)) (trajectoryLaw mdp π s₀) := fun t ↦ by
    have heq : (fun ω ↦ V (θ ω t)) =
        fun ω ↦ V (centeredIter mdp φ J wStar β (extendPrefix t sa₀ (frestrictLe t ω))
          w₀ μ₀ t) := by
      funext ω
      simp only [θ]
      rw [centeredIter_eq_extendPrefix mdp φ J wStar β w₀ μ₀ sa₀ ω t]
    rw [heq]
    exact integrable_comp_frestrictLe (trajectoryLaw mdp π s₀) t
      (fun p ↦ V (centeredIter mdp φ J wStar β (extendPrefix t sa₀ p) w₀ μ₀ t))
  have hnorm_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖θ ω t‖ ^ 2) (trajectoryLaw mdp π s₀) := fun t ↦ by
    have heq : (fun ω ↦ ‖θ ω t‖ ^ 2) =
        fun ω ↦ ‖centeredIter mdp φ J wStar β (extendPrefix t sa₀ (frestrictLe t ω))
          w₀ μ₀ t‖ ^ 2 := by
      funext ω
      simp only [θ]
      rw [centeredIter_eq_extendPrefix mdp φ J wStar β w₀ μ₀ sa₀ ω t]
    rw [heq]
    exact integrable_comp_frestrictLe (trajectoryLaw mdp π s₀) t
      (fun p ↦ ‖centeredIter mdp φ J wStar β (extendPrefix t sa₀ p) w₀ μ₀ t‖ ^ 2)
  -- One-step Lyapunov contraction for every `t ≥ τ β`
  have hone_step : ∀ t : ℕ, τ β ≤ t →
      ∫ ω, V (θ ω (t + 1)) ∂trajectoryLaw mdp π s₀ ≤
        (1 - c₁ * β) * (∫ ω, V (θ ω t) ∂trajectoryLaw mdp π s₀) +
          1000 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := by
    intro t ht
    let m : ℕ := t - τ β
    let k : ℕ := τ β - 1
    have hmt : m + τ β = t := Nat.sub_add_cancel ht
    have hmk : m + 1 + k = t := by omega
    have hτ_ge1R : (1 : ℝ) ≤ (τ β : ℝ) := by exact_mod_cast hτ_ge1
    let biasTerm : (ℕ → S × JointAct Act) → ℝ := fun ω ↦
      diagBilin γ (θ ω m)
        (WithLp.toLp 2 ((stepAugMat φ (ω t).1 (ω (t + 1)).1 - Ψt) *ᵥ (θ ω m).ofLp) +
          stepNoiseVec mdp φ J wStar (ω t).1 (ω t).2 (ω (t + 1)).1)
    have hpt_decomp : ∀ ω : ℕ → S × JointAct Act,
        V (θ ω (t + 1)) ≤
          V (θ ω t) - α * β * ‖θ ω t‖ ^ 2 +
            2 * β * biasTerm ω +
            666 * lMax * β ^ 2 * (τ β : ℝ) * ‖θ ω t‖ ^ 2 +
            666 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := fun ω ↦ by
      let u := θ ω t
      let um := θ ω m
      let Δ := u - um
      let s := (ω t).1
      let a := (ω t).2
      let s' := (ω (t + 1)).1
      let At := stepAugMat φ s s'
      let bt := stepNoiseVec mdp φ J wStar s a s'
      let gt : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (At *ᵥ u.ofLp) + bt
      have hsucc : θ ω (t + 1) = u + β • gt := centeredIter_succ mdp φ J wStar β ω w₀ μ₀ t
      have hexp : V (θ ω (t + 1)) =
          V u + 2 * β * diagBilin γ u gt + β ^ 2 * V gt := by
        dsimp only [V]
        rw [hsucc, diagBilin_add_diag, diagBilin_smul_right, diagBilin_smul_right,
          diagBilin_symm γ (β • gt) gt, diagBilin_smul_right]
        ring
      have hdrift : 2 * diagBilin γ u (WithLp.toLp 2 (Ψt *ᵥ u.ofLp)) ≤ -α * ‖u‖ ^ 2 := by
        let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
          Matrix.diagonal (Fin.cons (α := fun _ ↦ ℝ) γ fun _ : Fin n ↦ (1 : ℝ))
        have hsym : u.ofLp ⬝ᵥ ((P * Ψt + Ψtᵀ * P) *ᵥ u.ofLp) =
            2 * diagBilin γ u (WithLp.toLp 2 (Ψt *ᵥ u.ofLp)) := by
          have hP_sym : Pᵀ = P := Matrix.diagonal_transpose _
          have hT : u.ofLp ⬝ᵥ ((Ψtᵀ * P) *ᵥ u.ofLp) = u.ofLp ⬝ᵥ ((P * Ψt) *ᵥ u.ofLp) := by
            calc u.ofLp ⬝ᵥ ((Ψtᵀ * P) *ᵥ u.ofLp)
                = (u.ofLp ᵥ* (Ψtᵀ * P)) ⬝ᵥ u.ofLp := dotProduct_mulVec _ _ _
              _ = ((Ψtᵀ * P)ᵀ *ᵥ u.ofLp) ⬝ᵥ u.ofLp := by rw [← mulVec_transpose]
              _ = ((P * Ψt) *ᵥ u.ofLp) ⬝ᵥ u.ofLp := by
                  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hP_sym]
              _ = u.ofLp ⬝ᵥ ((P * Ψt) *ᵥ u.ofLp) := dotProduct_comm _ _
          rw [add_mulVec, dotProduct_add, hT, ← mulVec_mulVec]
          change u.ofLp ⬝ᵥ (P *ᵥ (Ψt *ᵥ u.ofLp)) + u.ofLp ⬝ᵥ (P *ᵥ (Ψt *ᵥ u.ofLp)) = _
          simp only [diagBilin, P]
          ring
        have hnorm_eq : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, Real.norm_eq_abs, sq]
        have hl := hlyap u.ofLp
        rw [hsym, hnorm_eq] at hl
        exact hl
      have hgt_norm : ‖gt‖ ≤ 3 * (‖u‖ + B) := by
        have h1 := (norm_toLp_mulVec_le_matL2Norm At u).trans
          (mul_le_mul_of_nonneg_right (matL2Norm_stepAugMat_le φ hφ_bd s s') (norm_nonneg u))
        have h2 := norm_stepNoiseVec_le mdp π φ hr hφ_bd d hd_nn hd_sum wStar s a s'
        have htri := norm_add_le (WithLp.toLp 2 (At *ᵥ u.ofLp)) bt
        dsimp only [gt, B] at htri ⊢
        linarith only [h1, h2, htri]
      have hquad : β ^ 2 * V gt ≤ 18 * lMax * β ^ 2 * ‖u‖ ^ 2 + 18 * lMax * B ^ 2 * β ^ 2 := by
        have hVgt : V gt ≤ lMax * ‖gt‖ ^ 2 := (diagBilin_bounds γ gt).2
        have hsq1 : ‖gt‖ ^ 2 ≤ (3 * (‖u‖ + B)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg gt) hgt_norm 2
        have hsq2 : (3 * (‖u‖ + B)) ^ 2 ≤ 18 * ‖u‖ ^ 2 + 18 * B ^ 2 := by
          have h0 : 0 ≤ (‖u‖ - B) ^ 2 := sq_nonneg _
          nlinarith only [h0]
        have hVgt2 : V gt ≤ 18 * lMax * ‖u‖ ^ 2 + 18 * lMax * B ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left (hsq1.trans hsq2) hlMax_pos.le
          linarith only [hVgt, h1]
        have h2 := mul_le_mul_of_nonneg_left hVgt2 (sq_nonneg β)
        linarith only [h2]
      let Dt := At - Ψt
      let rem : ℝ := diagBilin γ Δ (WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt) +
        diagBilin γ um (WithLp.toLp 2 (Dt *ᵥ Δ.ofLp))
      have hgt_split : diagBilin γ u gt =
          diagBilin γ u (WithLp.toLp 2 (Ψt *ᵥ u.ofLp)) + biasTerm ω + rem := by
        have hgt_eq : gt = WithLp.toLp 2 (Ψt *ᵥ u.ofLp) +
            (WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt) := by
          ext i
          simp [gt, Dt, Matrix.sub_mulVec]
          ring
        have hu_eq : u = um + Δ := by dsimp only [Δ]; abel
        have hDt_split : WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt =
            (WithLp.toLp 2 (Dt *ᵥ um.ofLp) + bt) + WithLp.toLp 2 (Dt *ᵥ Δ.ofLp) := by
          ext i
          have hmul : Dt *ᵥ u.ofLp = Dt *ᵥ um.ofLp + Dt *ᵥ Δ.ofLp := by
            rw [← mulVec_add]
            congr 1
            ext j
            simp [Δ]
          simp [hmul]
          ring
        have hcross : diagBilin γ u (WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt) =
            diagBilin γ um (WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt) +
              diagBilin γ Δ (WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt) := by
          conv_lhs => rw [hu_eq]
          rw [diagBilin_symm, diagBilin_add_right, diagBilin_symm γ _ um, diagBilin_symm γ _ Δ,
            ← hu_eq]
        have h1 : diagBilin γ um (WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt) =
            biasTerm ω + diagBilin γ um (WithLp.toLp 2 (Dt *ᵥ Δ.ofLp)) := by
          rw [hDt_split, diagBilin_add_right]
        rw [hgt_eq, diagBilin_add_right, hcross, h1]
        dsimp only [rem]
        ring
      have hDt_norm : matL2Norm Dt ≤ 6 := by
        have hsub : Dt = At + (-1 : ℝ) • Ψt := by ext i j; simp [Dt, sub_eq_add_neg]
        rw [hsub]
        calc matL2Norm (At + (-1 : ℝ) • Ψt)
            ≤ matL2Norm At + matL2Norm ((-1 : ℝ) • Ψt) := matL2Norm_add_le _ _
          _ = matL2Norm At + 1 * matL2Norm Ψt := by rw [matL2Norm_smul]; norm_num
          _ ≤ 3 + 1 * 3 := add_le_add (matL2Norm_stepAugMat_le φ hφ_bd s s')
              (by linarith [matL2Norm_augmentedMatrix_le mdp π φ hφ_bd d hd_nn hd_sum])
          _ = 6 := by norm_num
      have hlag := centeredIter_lag_bounds mdp π φ hr hφ_bd d hd_nn hd_sum wStar β hβ_pos.le
        (τ β) hβτ_12 ω w₀ μ₀ m
      have hum_le : ‖um‖ ≤ 2 * ‖u‖ + B := by simpa [um, u, θ, hmt] using hlag.2.1
      have hΔ_le : ‖Δ‖ ≤ 9 * β * (τ β : ℝ) * (‖u‖ + B) := by
        simpa [Δ, u, um, θ, hmt] using hlag.2.2
      have hrem1 : |diagBilin γ Δ (WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt)| ≤
          lMax * ‖Δ‖ * (6 * ‖u‖ + 3 * B) := by
        have h1 := abs_diagBilin_le hγ_pos Δ (WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt)
        have h2 : ‖WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt‖ ≤ 6 * ‖u‖ + 3 * B := by
          have ha := (norm_toLp_mulVec_le_matL2Norm Dt u).trans
            (mul_le_mul_of_nonneg_right hDt_norm (norm_nonneg u))
          have hb := norm_stepNoiseVec_le mdp π φ hr hφ_bd d hd_nn hd_sum wStar s a s'
          have htri := norm_add_le (WithLp.toLp 2 (Dt *ᵥ u.ofLp)) bt
          dsimp only [bt, B] at htri ⊢
          linarith
        have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg hlMax_pos.le (norm_nonneg Δ))
        linarith
      have hrem2 : |diagBilin γ um (WithLp.toLp 2 (Dt *ᵥ Δ.ofLp))| ≤
          lMax * (2 * ‖u‖ + B) * (6 * ‖Δ‖) := by
        have h1 := abs_diagBilin_le hγ_pos um (WithLp.toLp 2 (Dt *ᵥ Δ.ofLp))
        have h2 : ‖WithLp.toLp 2 (Dt *ᵥ Δ.ofLp)‖ ≤ 6 * ‖Δ‖ :=
          (norm_toLp_mulVec_le_matL2Norm Dt Δ).trans
            (mul_le_mul_of_nonneg_right hDt_norm (norm_nonneg Δ))
        have hmul1 : lMax * ‖um‖ * ‖WithLp.toLp 2 (Dt *ᵥ Δ.ofLp)‖ ≤
            lMax * (2 * ‖u‖ + B) * (6 * ‖Δ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hum_le hlMax_pos.le) h2 (norm_nonneg _)
            (by positivity)
        linarith
      have hrem_le : 2 * β * rem ≤
          648 * lMax * β ^ 2 * (τ β : ℝ) * ‖u‖ ^ 2 +
            648 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := by
        have hsum_rem : rem ≤ 18 * lMax * ‖Δ‖ * (‖u‖ + B) := by
          have h1 : diagBilin γ Δ (WithLp.toLp 2 (Dt *ᵥ u.ofLp) + bt) ≤
              lMax * ‖Δ‖ * (6 * ‖u‖ + 3 * B) := (le_abs_self _).trans hrem1
          have h2 : diagBilin γ um (WithLp.toLp 2 (Dt *ᵥ Δ.ofLp)) ≤
              lMax * (2 * ‖u‖ + B) * (6 * ‖Δ‖) := (le_abs_self _).trans hrem2
          have h3 : 0 ≤ lMax * ‖Δ‖ * B := by positivity
          dsimp only [rem]
          linarith only [h1, h2, h3]
        have hrem_u : rem ≤ 162 * lMax * β * (τ β : ℝ) * (‖u‖ + B) ^ 2 := by
          calc rem ≤ 18 * lMax * ‖Δ‖ * (‖u‖ + B) := hsum_rem
            _ ≤ 18 * lMax * (9 * β * (τ β : ℝ) * (‖u‖ + B)) * (‖u‖ + B) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hΔ_le (by positivity)) (by positivity)
            _ = 162 * lMax * β * (τ β : ℝ) * (‖u‖ + B) ^ 2 := by ring
        have hsq_uB : (‖u‖ + B) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * B ^ 2 := by
          have h0 : 0 ≤ (‖u‖ - B) ^ 2 := sq_nonneg _
          nlinarith only [h0]
        have hmul_b : 2 * β * rem ≤ 324 * lMax * β ^ 2 * (τ β : ℝ) * (‖u‖ + B) ^ 2 := by
          have h0 := mul_le_mul_of_nonneg_left hrem_u (by linarith only [hβ_pos] : 0 ≤ 2 * β)
          linarith only [h0]
        have hmul_c : 324 * lMax * β ^ 2 * (τ β : ℝ) * (‖u‖ + B) ^ 2 ≤
            324 * lMax * β ^ 2 * (τ β : ℝ) * (2 * ‖u‖ ^ 2 + 2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_uB (by positivity)
        linarith only [hmul_b, hmul_c]
      have hquad_τ : 18 * lMax * β ^ 2 * ‖u‖ ^ 2 + 18 * lMax * B ^ 2 * β ^ 2 ≤
          18 * lMax * β ^ 2 * (τ β : ℝ) * ‖u‖ ^ 2 + 18 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := by
        have h1 : 0 ≤ 18 * lMax * β ^ 2 * ‖u‖ ^ 2 := by positivity
        have h2 : 0 ≤ 18 * lMax * B ^ 2 * β ^ 2 := by positivity
        nlinarith only [h1, h2, hτ_ge1R]
      rw [hexp, hgt_split]
      have hdrift_β : 2 * β * diagBilin γ u (WithLp.toLp 2 (Ψt *ᵥ u.ofLp)) ≤ -α * β * ‖u‖ ^ 2 := by
        have h0 := mul_le_mul_of_nonneg_left hdrift hβ_pos.le
        linarith only [h0]
      linarith only [hdrift_β, hrem_le, hquad, hquad_τ]
    -- Bound `∫ biasTerm` using `integral_trajectoryLaw_cond` and `abs_cond_markov_bias_le`
    have hbias_int_bd :
        2 * β * (∫ ω, biasTerm ω ∂trajectoryLaw mdp π s₀) ≤
          48 * lMax * β ^ 2 * (τ β : ℝ) * (∫ ω, ‖θ ω t‖ ^ 2 ∂trajectoryLaw mdp π s₀) +
            15 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := by
      let θp : (∀ _ : Finset.Iic m, S × JointAct Act) → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun p ↦ centeredIter mdp φ J wStar β (extendPrefix m sa₀ p) w₀ μ₀ m
      let gCond : (∀ _ : Finset.Iic m, S × JointAct Act) → (ℕ → S × JointAct Act) → ℝ :=
        fun p ω' ↦ diagBilin γ (θp p)
          (WithLp.toLp 2 ((stepAugMat φ (ω' t).1 (ω' (t + 1)).1 - Ψt) *ᵥ (θp p).ofLp) +
            stepNoiseVec mdp φ J wStar (ω' t).1 (ω' t).2 (ω' (t + 1)).1)
      have hbias_eq : ∀ ω, biasTerm ω = gCond (frestrictLe m ω) ω := fun ω ↦ by
        simp only [biasTerm, gCond, θp, θ]
        rw [← centeredIter_eq_extendPrefix mdp φ J wStar β w₀ μ₀ sa₀ ω m]
      let gFin :
          (∀ _ : Finset.Iic m, S × JointAct Act) × (S × JointAct Act) × (S × JointAct Act) → ℝ :=
        fun q ↦ diagBilin γ (θp q.1)
          (WithLp.toLp 2 ((stepAugMat φ q.2.1.1 q.2.2.1 - Ψt) *ᵥ (θp q.1).ofLp) +
            stepNoiseVec mdp φ J wStar q.2.1.1 q.2.1.2 q.2.2.1)
      have hgCond_meas : Measurable gCond.uncurry := by
        have hcomp : gCond.uncurry =
            gFin ∘ fun pω : (∀ _ : Finset.Iic m, S × JointAct Act) × (ℕ → S × JointAct Act) ↦
              (pω.1, pω.2 t, pω.2 (t + 1)) := rfl
        rw [hcomp]
        exact (measurable_of_finite gFin).comp
          (measurable_fst.prodMk
            (((measurable_pi_apply t).comp measurable_snd).prodMk
              ((measurable_pi_apply (t + 1)).comp measurable_snd)))
      have hgCond_bd : ∃ C : ℝ, ∀ p ω', |gCond p ω'| ≤ C := by
        refine ⟨∑ q, |gFin q|, fun p ω' ↦ ?_⟩
        exact Finset.single_le_sum (fun q _ ↦ abs_nonneg (gFin q))
          (Finset.mem_univ (p, ω' t, ω' (t + 1)))
      have hcond := integral_trajectoryLaw_cond mdp π s₀ m gCond hgCond_meas hgCond_bd
      simp_rw [hbias_eq]
      rw [hcond]
      have hinner_bd : ∀ ω : ℕ → S × JointAct Act,
          ∫ ω' : ℕ → S × JointAct Act, gCond (frestrictLe m ω) ω'
            ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
              (stateActionPrefixKernel mdp π) m (frestrictLe m ω) ≤
          (β / 2) * lMax * (3 * ‖θ ω m‖ ^ 2 + (3 * B) * ‖θ ω m‖) := fun ω ↦ by
        have h1 := abs_cond_markov_bias_le mdp π φ hA hr hφ hγ_pos m k
          (fun u₁ ↦ hτ_mix u₁ k le_rfl) (frestrictLe m ω) (θp (frestrictLe m ω))
        have hθp_eq : θp (frestrictLe m ω) = θ ω m :=
          (centeredIter_eq_extendPrefix mdp φ J wStar β w₀ μ₀ sa₀ ω m).symm
        have h3B : 4 * rMax + 2 * ‖wStar‖ = 3 * B := by dsimp only [B]; ring
        have hrew :
            (∫ ω' : ℕ → S × JointAct Act, gCond (frestrictLe m ω) ω'
              ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
                (stateActionPrefixKernel mdp π) m (frestrictLe m ω)) =
              ∫ ω' : ℕ → S × JointAct Act, diagBilin γ (θp (frestrictLe m ω))
                (WithLp.toLp 2 ((stepAugMat φ (ω' (m + 1 + k)).1 (ω' (m + 1 + k + 1)).1 - Ψt) *ᵥ
                    (θp (frestrictLe m ω)).ofLp) +
                  stepNoiseVec mdp φ J wStar (ω' (m + 1 + k)).1 (ω' (m + 1 + k)).2
                    (ω' (m + 1 + k + 1)).1)
                ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
                  (stateActionPrefixKernel mdp π) m (frestrictLe m ω) := by
          simp only [gCond, hmk]
        rw [hrew, hθp_eq]
        have hle := (le_abs_self _).trans h1
        rw [hθp_eq, h3B] at hle
        exact hle
      have hpt_bias : ∀ ω : ℕ → S × JointAct Act,
          2 * β * (∫ ω' : ℕ → S × JointAct Act, gCond (frestrictLe m ω) ω'
              ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
                (stateActionPrefixKernel mdp π) m (frestrictLe m ω)) ≤
            48 * lMax * β ^ 2 * (τ β : ℝ) * ‖θ ω t‖ ^ 2 +
              15 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := fun ω ↦ by
        have h1 := hinner_bd ω
        have hlag := centeredIter_lag_bounds mdp π φ hr hφ_bd d hd_nn hd_sum wStar β hβ_pos.le
          (τ β) hβτ_12 ω w₀ μ₀ m
        have hum_le : ‖θ ω m‖ ≤ 2 * ‖θ ω t‖ + B := by simpa [θ, hmt] using hlag.2.1
        have hsq_m : ‖θ ω m‖ ^ 2 ≤ 8 * ‖θ ω t‖ ^ 2 + 2 * B ^ 2 := by
          have hsq1 : ‖θ ω m‖ ^ 2 ≤ (2 * ‖θ ω t‖ + B) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hum_le 2
          have hsq2 : (2 * ‖θ ω t‖ + B) ^ 2 ≤ 8 * ‖θ ω t‖ ^ 2 + 2 * B ^ 2 := by
            have h0 : 0 ≤ (2 * ‖θ ω t‖ - B) ^ 2 := sq_nonneg _
            nlinarith only [h0]
          linarith only [hsq1, hsq2]
        have hcross_B : B * ‖θ ω m‖ ≤ ‖θ ω m‖ ^ 2 + B ^ 2 := by
          have h0 : 0 ≤ (‖θ ω m‖ - B) ^ 2 := sq_nonneg _
          nlinarith only [h0]
        have hcomb : 3 * ‖θ ω m‖ ^ 2 + (3 * B) * ‖θ ω m‖ ≤ 48 * ‖θ ω t‖ ^ 2 + 15 * B ^ 2 := by
          linarith only [hsq_m, hcross_B]
        have hmul : 2 * β * ((β / 2) * lMax * (3 * ‖θ ω m‖ ^ 2 + (3 * B) * ‖θ ω m‖)) ≤
            48 * lMax * β ^ 2 * ‖θ ω t‖ ^ 2 + 15 * lMax * B ^ 2 * β ^ 2 := by
          have hrew : 2 * β * ((β / 2) * lMax * (3 * ‖θ ω m‖ ^ 2 + (3 * B) * ‖θ ω m‖)) =
              lMax * β ^ 2 * (3 * ‖θ ω m‖ ^ 2 + (3 * B) * ‖θ ω m‖) := by ring
          rw [hrew]
          have h0 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ lMax * β ^ 2)
          linarith only [h0]
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hβ_pos] : 0 ≤ 2 * β)
        have hτ1 : 48 * lMax * β ^ 2 * ‖θ ω t‖ ^ 2 + 15 * lMax * B ^ 2 * β ^ 2 ≤
            48 * lMax * β ^ 2 * (τ β : ℝ) * ‖θ ω t‖ ^ 2 +
              15 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := by
          have ha : 0 ≤ 48 * lMax * β ^ 2 * ‖θ ω t‖ ^ 2 := by positivity
          have hb : 0 ≤ 15 * lMax * B ^ 2 * β ^ 2 := by positivity
          nlinarith only [ha, hb, hτ_ge1R]
        linarith only [h2, hmul, hτ1]
      have hint_lhs :
          Integrable
            (fun ω ↦ ∫ ω' : ℕ → S × JointAct Act, gCond (frestrictLe m ω) ω'
              ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
                (stateActionPrefixKernel mdp π) m (frestrictLe m ω))
            (trajectoryLaw mdp π s₀) :=
        integrable_comp_frestrictLe (trajectoryLaw mdp π s₀) m
          (fun p ↦ ∫ ω' : ℕ → S × JointAct Act, gCond p ω'
            ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
              (stateActionPrefixKernel mdp π) m p)
      have hint_rhs :
          Integrable
            (fun ω ↦ 48 * lMax * β ^ 2 * (τ β : ℝ) * ‖θ ω t‖ ^ 2 +
              15 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ))
            (trajectoryLaw mdp π s₀) :=
        ((hnorm_int t).const_mul _).add (integrable_const _)
      rw [← integral_const_mul]
      calc ∫ ω, 2 * β * (∫ ω' : ℕ → S × JointAct Act, gCond (frestrictLe m ω) ω'
              ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
                (stateActionPrefixKernel mdp π) m (frestrictLe m ω))
            ∂trajectoryLaw mdp π s₀
          ≤ ∫ ω, (48 * lMax * β ^ 2 * (τ β : ℝ) * ‖θ ω t‖ ^ 2 +
              15 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ)) ∂trajectoryLaw mdp π s₀ :=
            integral_mono (hint_lhs.const_mul _) hint_rhs hpt_bias
        _ = 48 * lMax * β ^ 2 * (τ β : ℝ) * (∫ ω, ‖θ ω t‖ ^ 2 ∂trajectoryLaw mdp π s₀) +
              15 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := by
            rw [integral_add ((hnorm_int t).const_mul _) (integrable_const _),
              integral_const_mul, integral_const]
            simp
    have hbias_int : Integrable biasTerm (trajectoryLaw mdp π s₀) := by
      let bPrefix : (∀ _ : Finset.Iic (t + 1), S × JointAct Act) → ℝ := fun p ↦
        let vm := centeredIter mdp φ J wStar β (extendPrefix (t + 1) sa₀ p) w₀ μ₀ m
        let sat := p ⟨t, Finset.mem_Iic.mpr (by omega)⟩
        let sat1 := p ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩
        diagBilin γ vm
          (WithLp.toLp 2 ((stepAugMat φ sat.1 sat1.1 - Ψt) *ᵥ vm.ofLp) +
            stepNoiseVec mdp φ J wStar sat.1 sat.2 sat1.1)
      have heq : biasTerm = fun ω ↦ bPrefix (frestrictLe (t + 1) ω) := by
        funext ω
        have hm_eq : centeredIter mdp φ J wStar β
              (extendPrefix (t + 1) sa₀ (frestrictLe (t + 1) ω)) w₀ μ₀ m = θ ω m := by
          rw [centeredIter_eq_extendPrefix mdp φ J wStar β w₀ μ₀ sa₀ _ m]
          have hpre : frestrictLe m (extendPrefix (t + 1) sa₀ (frestrictLe (t + 1) ω)) =
              frestrictLe m ω := by
            funext ⟨j, hj⟩
            have hj_le : j ≤ t + 1 := by
              have hjm : j ≤ m := Finset.mem_Iic.mp hj
              omega
            exact extendPrefix_frestrictLe (t + 1) sa₀ ω hj_le
          rw [hpre]
          exact (centeredIter_eq_extendPrefix mdp φ J wStar β w₀ μ₀ sa₀ ω m).symm
        dsimp only [biasTerm, bPrefix]
        rw [hm_eq]
        rfl
      rw [heq]
      exact integrable_comp_frestrictLe (trajectoryLaw mdp π s₀) (t + 1) bPrefix
    have hi1 : Integrable (fun ω ↦ V (θ ω t) - α * β * ‖θ ω t‖ ^ 2)
        (trajectoryLaw mdp π s₀) :=
      (hV_int t).sub ((hnorm_int t).const_mul _)
    have hi2 : Integrable
        (fun ω ↦ V (θ ω t) - α * β * ‖θ ω t‖ ^ 2 + 2 * β * biasTerm ω)
        (trajectoryLaw mdp π s₀) :=
      hi1.add (hbias_int.const_mul _)
    have hi3 : Integrable
        (fun ω ↦ V (θ ω t) - α * β * ‖θ ω t‖ ^ 2 + 2 * β * biasTerm ω +
          666 * lMax * β ^ 2 * (τ β : ℝ) * ‖θ ω t‖ ^ 2)
        (trajectoryLaw mdp π s₀) :=
      hi2.add ((hnorm_int t).const_mul _)
    have hrhs_int : Integrable
        (fun ω ↦ V (θ ω t) - α * β * ‖θ ω t‖ ^ 2 + 2 * β * biasTerm ω +
          666 * lMax * β ^ 2 * (τ β : ℝ) * ‖θ ω t‖ ^ 2 +
          666 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ)) (trajectoryLaw mdp π s₀) :=
      hi3.add (integrable_const _)
    have hint_step := integral_mono (hV_int (t + 1)) hrhs_int hpt_decomp
    rw [integral_add hi3 (integrable_const _), integral_add hi2 ((hnorm_int t).const_mul _),
      integral_add hi1 (hbias_int.const_mul _), integral_sub (hV_int t) ((hnorm_int t).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const] at hint_step
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hint_step
    have hEnorm_nn : 0 ≤ ∫ ω, ‖θ ω t‖ ^ 2 ∂trajectoryLaw mdp π s₀ :=
      integral_nonneg fun ω ↦ sq_nonneg _
    have hV_le_norm : ∫ ω, V (θ ω t) ∂trajectoryLaw mdp π s₀ ≤
        lMax * ∫ ω, ‖θ ω t‖ ^ 2 ∂trajectoryLaw mdp π s₀ := by
      rw [← integral_const_mul]
      exact integral_mono (hV_int t) ((hnorm_int t).const_mul _)
        fun ω ↦ (diagBilin_bounds γ (θ ω t)).2
    have hnorm_ge : (lMax)⁻¹ * ∫ ω, V (θ ω t) ∂trajectoryLaw mdp π s₀ ≤
        ∫ ω, ‖θ ω t‖ ^ 2 ∂trajectoryLaw mdp π s₀ := by
      have h := mul_le_mul_of_nonneg_left hV_le_norm (inv_nonneg.mpr hlMax_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlMax_pos.ne', one_mul] at h
    have hcoef_norm :
        -α * β + 714 * lMax * β ^ 2 * (τ β : ℝ) ≤ -(α / 2) * β := by
      have h1 : 714 * lMax * (β * (τ β : ℝ)) ≤ 1000 * lMax * (β * (τ β : ℝ)) := by
        have hnn : 0 ≤ lMax * (β * (τ β : ℝ)) := by positivity
        linarith only [hnn]
      have h2 : 714 * lMax * (β * (τ β : ℝ)) ≤ α / 2 := h1.trans hβτ_drift
      have h3 := mul_le_mul_of_nonneg_left h2 hβ_pos.le
      linarith only [h3]
    have hdrift_final :
        (-α * β + 714 * lMax * β ^ 2 * (τ β : ℝ)) *
            (∫ ω, ‖θ ω t‖ ^ 2 ∂trajectoryLaw mdp π s₀) ≤
          -(c₁ * β) * (∫ ω, V (θ ω t) ∂trajectoryLaw mdp π s₀) := by
      calc (-α * β + 714 * lMax * β ^ 2 * (τ β : ℝ)) *
              (∫ ω, ‖θ ω t‖ ^ 2 ∂trajectoryLaw mdp π s₀)
          ≤ (-(α / 2) * β) * (∫ ω, ‖θ ω t‖ ^ 2 ∂trajectoryLaw mdp π s₀) :=
            mul_le_mul_of_nonneg_right hcoef_norm hEnorm_nn
        _ ≤ (-(α / 2) * β) * ((lMax)⁻¹ * ∫ ω, V (θ ω t) ∂trajectoryLaw mdp π s₀) := by
            have h0 := mul_le_mul_of_nonneg_left hnorm_ge (by positivity : 0 ≤ (α / 2) * β)
            linarith only [h0]
        _ = -(c₁ * β) * (∫ ω, V (θ ω t) ∂trajectoryLaw mdp π s₀) := by
            dsimp only [c₁]; ring
    have hnoise_final :
        681 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) ≤
          1000 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := by
      have h0 : 0 ≤ lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) := by positivity
      linarith only [h0]
    linarith only [hint_step, hbias_int_bd, hdrift_final, hnoise_final]
  -- Unroll contraction from `τ β` to `T`
  have hunroll : ∀ r : ℕ,
      ∫ ω, V (θ ω (τ β + r)) ∂trajectoryLaw mdp π s₀ ≤
        (1 - c₁ * β) ^ r * (∫ ω, V (θ ω (τ β)) ∂trajectoryLaw mdp π s₀) +
          (1000 * lMax * B ^ 2 / c₁) * β * (τ β : ℝ) := fun r ↦ by
    induction r with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      have : 0 ≤ (1000 * lMax * B ^ 2 / c₁) * β * (τ β : ℝ) := by positivity
      linarith
    | succ r ih =>
      rw [← Nat.add_assoc]
      have hs := hone_step (τ β + r) (Nat.le_add_right _ _)
      have hmul := mul_le_mul_of_nonneg_left ih h1mc₁_pos.le
      have hgeom :
          (1 - c₁ * β) * ((1000 * lMax * B ^ 2 / c₁) * β * (τ β : ℝ)) +
              1000 * lMax * B ^ 2 * β ^ 2 * (τ β : ℝ) =
            (1000 * lMax * B ^ 2 / c₁) * β * (τ β : ℝ) := by
        field_simp [hc₁_pos.ne']
        ring
      rw [pow_succ']
      linarith
  have hT_eq : τ β + (T - τ β) = T := Nat.add_sub_of_le hT
  have hVT := hunroll (T - τ β)
  rw [hT_eq] at hVT
  -- Bound initial growth `∫ V(θ_{τ β})`
  have hVτ_le : ∫ ω, V (θ ω (τ β)) ∂trajectoryLaw mdp π s₀ ≤
      (9 / 4 : ℝ) * lMax * κB ^ 2 *
        (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2 := by
    have hpt : ∀ ω : ℕ → S × JointAct Act,
        V (θ ω (τ β)) ≤
          (9 / 4 : ℝ) * lMax * κB ^ 2 *
            (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2 := fun ω ↦ by
      have hlag0 := centeredIter_lag_bounds mdp π φ hr hφ_bd d hd_nn hd_sum wStar β hβ_pos.le
        (τ β) hβτ_12 ω w₀ μ₀ 0
      have hgrow0 := hlag0.1 (τ β) le_rfl
      simp only [Nat.zero_add] at hgrow0
      have hθ0 : ‖θ ω 0‖ = Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) := by
        simp only [θ, centeredIter_zero, norm_packVec_eq_sqrt]
      have hB_eq : B = κB * (rMax / 3) := by
        dsimp only [B, κB]
        field_simp [hrMax_pos.ne']
      have hθ0B : ‖θ ω 0‖ + B ≤
          κB * (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) := by
        rw [hθ0, hB_eq]
        have h1 : 1 ≤ κB := by linarith only [hκB_ge4]
        have h2 : 0 ≤ Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) := Real.sqrt_nonneg _
        nlinarith only [h1, h2]
      have hθτ_le : ‖θ ω (τ β)‖ ≤
          (3 / 2 : ℝ) * κB * (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) := by
        have h1 : ‖θ ω (τ β)‖ ≤ (3 / 2 : ℝ) * (‖θ ω 0‖ + B) := by
          have h0 : 0 ≤ B := hB_pos.le
          have hg : ‖θ ω (τ β)‖ + B ≤ (3 / 2 : ℝ) * (‖θ ω 0‖ + B) := hgrow0
          linarith only [hg, h0]
        linarith only [h1, hθ0B]
      have hθτ_sq : ‖θ ω (τ β)‖ ^ 2 ≤
          ((3 / 2 : ℝ) * κB * (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hθτ_le 2
      have hVub := (diagBilin_bounds γ (θ ω (τ β))).2
      have hrew : lMax * ((3 / 2 : ℝ) * κB *
            (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3)) ^ 2 =
          (9 / 4 : ℝ) * lMax * κB ^ 2 *
            (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_left hθτ_sq hlMax_pos.le
      linarith only [hVub, hmul, hrew]
    calc ∫ ω, V (θ ω (τ β)) ∂trajectoryLaw mdp π s₀
        ≤ ∫ _ω, ((9 / 4 : ℝ) * lMax * κB ^ 2 *
            (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2)
            ∂trajectoryLaw mdp π s₀ :=
          integral_mono (hV_int (τ β)) (integrable_const _) hpt
      _ = (9 / 4 : ℝ) * lMax * κB ^ 2 *
            (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2 := by simp
  -- Convert `V(θ_T)` back to `‖w_T - w^*‖^2 + (\mu_T - J)^2`
  have hlb : lMin * ∫ ω,
      (‖singleAgentW (avgReward mdp) φ β ω w₀ μ₀ T - wStar‖ ^ 2 +
        (singleAgentMu (avgReward mdp) φ β ω w₀ μ₀ T - J) ^ 2) ∂trajectoryLaw mdp π s₀ ≤
      ∫ ω, V (θ ω T) ∂trajectoryLaw mdp π s₀ := by
    have heq_norm : ∀ ω,
        ‖singleAgentW (avgReward mdp) φ β ω w₀ μ₀ T - wStar‖ ^ 2 +
          (singleAgentMu (avgReward mdp) φ β ω w₀ μ₀ T - J) ^ 2 = ‖θ ω T‖ ^ 2 := fun ω ↦ by
      exact (centeredIter_norm_sq mdp φ J wStar β ω w₀ μ₀ T).symm
    simp_rw [heq_norm]
    rw [← integral_const_mul]
    exact integral_mono ((hnorm_int T).const_mul _) (hV_int T)
      fun ω ↦ (diagBilin_bounds γ (θ ω T)).1
  have hdiv :
      ∫ ω, (‖singleAgentW (avgReward mdp) φ β ω w₀ μ₀ T - wStar‖ ^ 2 +
          (singleAgentMu (avgReward mdp) φ β ω w₀ μ₀ T - J) ^ 2) ∂trajectoryLaw mdp π s₀ ≤
        (∫ ω, V (θ ω T) ∂trajectoryLaw mdp π s₀) / lMin :=
    (le_div_iff₀ hlMin_pos).mpr (by linarith)
  have hcomb :
      (∫ ω, V (θ ω T) ∂trajectoryLaw mdp π s₀) / lMin ≤
        c₂ * (1 - c₁ * β) ^ (T - τ β) *
            (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2 +
          c₃ * β * (τ β : ℝ) := by
    have hnum :
        ∫ ω, V (θ ω T) ∂trajectoryLaw mdp π s₀ ≤
          (1 - c₁ * β) ^ (T - τ β) * ((9 / 4 : ℝ) * lMax * κB ^ 2 *
              (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2) +
            (1000 * lMax * B ^ 2 / c₁) * β * (τ β : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hVτ_le (pow_nonneg h1mc₁_pos.le (T - τ β))
      linarith
    have hrew :
        ((1 - c₁ * β) ^ (T - τ β) * ((9 / 4 : ℝ) * lMax * κB ^ 2 *
              (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2) +
            (1000 * lMax * B ^ 2 / c₁) * β * (τ β : ℝ)) / lMin =
          c₂ * (1 - c₁ * β) ^ (T - τ β) *
              (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2 +
            c₃ * β * (τ β : ℝ) := by
      dsimp only [c₂, c₃]
      field_simp [hlMin_pos.ne', hc₁_pos.ne']
    rw [← hrew]
    exact div_le_div_of_nonneg_right hnum hlMin_pos.le
  exact hdiv.trans hcomb

/-- **Theorem 2 (joint form, Appendix A, L1481–1483)**: For `N = 1` under Assumptions 1, 2, and 4,
single-agent average-reward TD(0) (`Algorithm 2`) converges in mean square jointly for
`(w_T, \mu_T)` for every step size `\beta \in (0, \beta_0]` and horizon `T \ge \tau(\beta)`. -/
theorem singleAgentTD_joint_convergence [DecidableEq S] [Nonempty S]
    {Act1 : Fin 1 → Type*} [∀ i, Fintype (Act1 i)] [∀ i, MeasurableSpace (Act1 i)]
    [∀ i, DiscreteMeasurableSpace (Act1 i)]
    (mdp : NetworkedMultiAgentMDP 1 S Act1) (π : LocalPolicy 1 S Act1)
    (φ : S → EuclideanSpace ℝ (Fin n)) (rMax : ℝ)
    (hA : IsIrreducibleAperiodic mdp π)
    (hr : HasBoundedRewards mdp rMax)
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
        ∀ (s₀ : S) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (T : ℕ), τ β ≤ T →
          ∫ ω,
              (‖singleAgentW (mdp.reward 0) φ β ω w₀ μ₀ T - wStar‖ ^ 2 +
                (singleAgentMu (mdp.reward 0) φ β ω w₀ μ₀ T - J) ^ 2)
            ∂trajectoryLaw mdp π s₀ ≤
            c₂ * (1 - c₁ * β) ^ (T - τ β) *
                (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2 +
              c₃ * β * (τ β : ℝ) := by
  have hrew : avgReward mdp = mdp.reward 0 := by
    funext s a
    simp [avgReward_eq]
  simpa only [hrew] using singleAgentTD_avgReward_convergence mdp π φ rMax hA hr hφ

/-- Dropping the non-negative scalar tracker error `(μ_T - J)^2` inside the trajectory integral. -/
theorem integral_singleAgentW_sq_le_joint
    {N' : ℕ} {Act' : Fin N' → Type*} [∀ i, Fintype (Act' i)] [∀ i, MeasurableSpace (Act' i)]
    [∀ i, DiscreteMeasurableSpace (Act' i)]
    (mdp : NetworkedMultiAgentMDP N' S Act') (π : LocalPolicy N' S Act')
    (r : S → JointAct Act' → ℝ) (φ : S → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (s₀ : S) (w₀ wStar : EuclideanSpace ℝ (Fin n)) (μ₀ J : ℝ) (T : ℕ) :
    ∫ ω, ‖singleAgentW r φ β ω w₀ μ₀ T - wStar‖ ^ 2 ∂trajectoryLaw mdp π s₀ ≤
      ∫ ω, (‖singleAgentW r φ β ω w₀ μ₀ T - wStar‖ ^ 2 +
        (singleAgentMu r φ β ω w₀ μ₀ T - J) ^ 2) ∂trajectoryLaw mdp π s₀ := by
  have hAct_ne : Nonempty (JointAct Act') := ⟨fun i ↦ ((π i s₀).support_nonempty).some⟩
  let sa₀ : S × JointAct Act' := (s₀, Classical.arbitrary (JointAct Act'))
  have hint_w : Integrable
      (fun ω ↦ ‖singleAgentW r φ β ω w₀ μ₀ T - wStar‖ ^ 2)
      (trajectoryLaw mdp π s₀) := by
    have heq : (fun ω ↦ ‖singleAgentW r φ β ω w₀ μ₀ T - wStar‖ ^ 2) =
        fun ω ↦ ‖singleAgentW r φ β (extendPrefix T sa₀ (frestrictLe T ω))
          w₀ μ₀ T - wStar‖ ^ 2 := by
      funext ω
      rw [(singleAgent_congr_le r φ β w₀ μ₀ (t := T)
        (fun j hj ↦ (extendPrefix_frestrictLe T sa₀ ω hj).symm)).1]
    rw [heq]
    exact integrable_comp_frestrictLe (trajectoryLaw mdp π s₀) T
      (fun p ↦ ‖singleAgentW r φ β (extendPrefix T sa₀ p) w₀ μ₀ T - wStar‖ ^ 2)
  have hint_joint : Integrable
      (fun ω ↦ ‖singleAgentW r φ β ω w₀ μ₀ T - wStar‖ ^ 2 +
        (singleAgentMu r φ β ω w₀ μ₀ T - J) ^ 2)
      (trajectoryLaw mdp π s₀) := by
    have heq : (fun ω ↦ ‖singleAgentW r φ β ω w₀ μ₀ T - wStar‖ ^ 2 +
          (singleAgentMu r φ β ω w₀ μ₀ T - J) ^ 2) =
        fun ω ↦ ‖singleAgentW r φ β (extendPrefix T sa₀ (frestrictLe T ω))
            w₀ μ₀ T - wStar‖ ^ 2 +
          (singleAgentMu r φ β (extendPrefix T sa₀ (frestrictLe T ω))
            w₀ μ₀ T - J) ^ 2 := by
      funext ω
      have hc := singleAgent_congr_le r φ β w₀ μ₀ (t := T)
        (ω₁ := ω) (ω₂ := extendPrefix T sa₀ (frestrictLe T ω))
        (fun j hj ↦ (extendPrefix_frestrictLe T sa₀ ω hj).symm)
      rw [hc.1, hc.2]
    rw [heq]
    exact integrable_comp_frestrictLe (trajectoryLaw mdp π s₀) T
      (fun p ↦ ‖singleAgentW r φ β (extendPrefix T sa₀ p) w₀ μ₀ T - wStar‖ ^ 2 +
        (singleAgentMu r φ β (extendPrefix T sa₀ p) w₀ μ₀ T - J) ^ 2)
  exact integral_mono hint_w hint_joint fun ω ↦ by
    have hsq : 0 ≤ (singleAgentMu r φ β ω w₀ μ₀ T - J) ^ 2 := sq_nonneg _
    linarith

/-- **Theorem 2 (`thm: single_agent`, Eq. 12, L1352–1361)**: For `N = 1` under Assumptions 1, 2,
and 4, the output parameter `w_T` of Algorithm 2 satisfies
`\mathbb{E}[\|w_T - w^*\|^2] \le c_2 (1 - c_1 \beta)^{T - \tau(\beta)}
(\sqrt{\|w_0 - w^*\|^2 + (\mu_0 - J_\pi)^2} + r_{\max}/3)^2 + c_3 \beta \tau(\beta)`
for all `\beta \in (0, \beta_0]` and `T \ge \tau(\beta)`. -/
theorem singleAgentTD_convergence [DecidableEq S] [Nonempty S]
    {Act1 : Fin 1 → Type*} [∀ i, Fintype (Act1 i)] [∀ i, MeasurableSpace (Act1 i)]
    [∀ i, DiscreteMeasurableSpace (Act1 i)]
    (mdp : NetworkedMultiAgentMDP 1 S Act1) (π : LocalPolicy 1 S Act1)
    (φ : S → EuclideanSpace ℝ (Fin n)) (rMax : ℝ)
    (hA : IsIrreducibleAperiodic mdp π)
    (hr : HasBoundedRewards mdp rMax)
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
        ∀ (s₀ : S) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (T : ℕ), τ β ≤ T →
          ∫ ω, ‖singleAgentW (mdp.reward 0) φ β ω w₀ μ₀ T - wStar‖ ^ 2
              ∂trajectoryLaw mdp π s₀ ≤
            c₂ * (1 - c₁ * β) ^ (T - τ β) *
                (Real.sqrt (‖w₀ - wStar‖ ^ 2 + (μ₀ - J) ^ 2) + rMax / 3) ^ 2 +
              c₃ * β * (τ β : ℝ) := by
  dsimp only
  obtain ⟨c₁, c₂, c₃, Cτ, β₀, τ, hc₁, hc₂, hc₃, hCτ, hβ₀, hβ₀_le, hspec⟩ :=
    singleAgentTD_joint_convergence mdp π φ rMax hA hr hφ
  refine ⟨c₁, c₂, c₃, Cτ, β₀, τ, hc₁, hc₂, hc₃, hCτ, hβ₀, hβ₀_le, fun β hβ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, hbd⟩ := hspec β hβ
  refine ⟨h1, h2, h3, h4, h5, fun s₀ w₀ μ₀ T hT ↦ ?_⟩
  exact (integral_singleAgentW_sq_le_joint mdp π (mdp.reward 0) φ β s₀ w₀
    (tdFixedPoint mdp π φ (stationaryDist mdp π hA)) μ₀
    (steadyStateObj mdp π (stationaryDist mdp π hA)) T).trans (hbd s₀ w₀ μ₀ T hT)

end LyapunovDrift

end Papers.arxiv_2403_15935

end
end
