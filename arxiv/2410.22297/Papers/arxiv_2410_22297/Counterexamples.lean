/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.Alg2OneEpoch
public import Papers.arxiv_2410_22297.ModelExamples

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-!
# Algorithm 2 Concrete Witnesses and Source Statement Discrepancy Counterexamples

Provides two sets of machine-checked verification results for Tran-Dinh, Tran, and Nguyen,
*"Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization"* (`arXiv:2410.22297`,
NeurIPS 2024, CC BY 4.0):

1. **Concrete intended-domain instantiations of all Algorithm 2 convergence theorems** on the
   non-degenerate $p = q = n = 2$ trigonometric minimax model `ncIntendedWitness` with genuine
   non-identity shuffling permutations (`Equiv.swap 0 1`):
   - `ncIntendedWitness_alg2Semi_instantiation` (Theorem 4.1 / C.1),
   - `ncIntendedWitness_alg2Full_muH_instantiation` (Theorem 4.2 / C.2),
   - `ncIntendedWitness_alg2Full_muh_instantiation` (Theorem 4.3),
   - `ncIntendedWitness_alg2OneEpoch_instantiation` (Theorem 4.4 / C.3).
2. **Counterexamples on the genuine `MinimaxProblem` and `NLSetup` carriers** (satisfying every
   standing assumption of each literal claim) documenting the nine constant/exponent/gradient
   discrepancies catalogued in `Papers/arxiv_2410_22297/README.md` (`## Formalization Notes`):
   - `counterexample_assumptionA3_lipschitz_unsquared_Mf` (`Assumption~\ref{as:A3}` Example 1),
   - `counterexample_assumptionA3_indicator_diam_only` (`Assumption~\ref{as:A3}` Example 2),
   - `counterexample_kkt_NL_combined_norm_max` (`Lemma~\ref{le:kkt_point}`(c)),
   - `counterexample_alg1_linear_QGamma_and_step` (`Theorem~\ref{th:main_result1}`),
   - `counterexample_alg2_lower_shuffling_phi0_grad_mismatch`
     (`Lemma~\ref{le:SGM2_bound_ut_dist2}`, `Lemma~\ref{le:SGM2_key_bounds_for_ut2}`),
   - `counterexample_alg2_semi_floor_and_one_epoch`
     (`Lemma~\ref{le:SGM2_keybound_for_semi_shuffling}`,
     `Theorem~\ref{th:SGM2_semi_shuffling_variant_convergence_supp}`),
   - `counterexample_psi_quadratic_growth_factor_four`
     (`Lemma~\ref{le:SGM3_key_properties_of_psi}`(a)),
   - `counterexample_phiGamma_lipschitz_converse_general_K`
     (`Lemma~\ref{le:psi_eta_pro1}`(a)),
   - `counterexample_alg2_lower_step_size_muh_vs_muH`
     (`Algorithm~\ref{alg:SGM2}`, `Lemma~\ref{le:SGM2_bound_u1_dist1}`).
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

/-! ### Part 1: Concrete Algorithm 2 Convergence Instantiations on `ncIntendedWitness` -/

/-- Explicit lower bound $\Psi_0(z) \ge -2$ for all $z \in \mathbb{R}^2$ on `ncIntendedWitness`. -/
theorem ncIntendedWitness_psi0_lb (z : Euc 2) :
    ((-2 : ℝ) : EReal) ≤ ncIntendedWitness.Psi0 z := by
  have hf0 : (0 : EReal) ≤ ncIntendedWitness.f z := by
    rw [ncIntendedWitness_f]; exact EReal.coe_nonneg.mpr (by positivity)
  have havg : (-2 : ℝ) ≤ ncIntendedWitness.HAvg z 0 := by
    rw [MinimaxProblem.HAvg_apply, Fin.sum_univ_two]
    have h0 : -2 ≤ ncIntendedWitness.HComp 0 z 0 := by
      rw [ncIntendedWitness_HComp_zero, norm_zero, zero_pow two_ne_zero, sub_zero]
      linarith [Real.neg_one_le_cos (z 0), Real.neg_one_le_sin (z 0 + (0 : Euc 2) 0)]
    have h1 : -2 ≤ ncIntendedWitness.HComp 1 z 0 := by
      rw [ncIntendedWitness_HComp_one, norm_zero, zero_pow two_ne_zero, sub_zero]
      linarith [Real.neg_one_le_sin (z 1), Real.neg_one_le_cos (z 1 + (0 : Euc 2) 1)]
    linarith
  have hphi : ((-2 : ℝ) : EReal) ≤ ncIntendedWitness.Phi0 z := by
    rw [MinimaxProblem.Phi0_apply]; refine le_iSup_of_le (0 : Euc 2) ?_
    rw [ncIntendedWitness_h, charIndicator_of_mem (mem_closedBall_self zero_le_one), add_zero,
      norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, sub_zero, EReal.coe_le_coe_iff]
    exact havg
  rw [MinimaxProblem.Psi0_apply]; exact le_trans (by simp) (add_le_add hphi hf0)

private lemma nc_eta_C0 :
    2 * Real.sqrt (2 * (1 : ℝ) * 4 ^ 2 * (3 * (0 : ℝ) + 1)) * ((1 / 10000 : ℝ≥0) : ℝ) ≤ 1 := by
  have hsq : Real.sqrt (2 * (1 : ℝ) * 4 ^ 2 * (3 * (0 : ℝ) + 1)) ≤ 6 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc 2 * Real.sqrt (2 * (1 : ℝ) * 4 ^ 2 * (3 * (0 : ℝ) + 1)) * ((1 / 10000 : ℝ≥0) : ℝ)
      ≤ (2 * 6) * ((1 / 10000 : ℝ≥0) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
    _ ≤ 1 := by push_cast; norm_num

/-- End-to-end instantiation of `MinimaxProblem.alg2Semi_convergence_supp` on `ncIntendedWitness`
($p = q = n = 2$) with $\eta = 10^{-4}$, $\hat{\eta} = 1/4$, $\omega = 1$, $S = 3$, and
non-identity shuffling permutation `Equiv.swap 0 1`. -/
theorem ncIntendedWitness_alg2Semi_instantiation (T : ℕ) :
    let η : ℝ≥0 := 1 / 10000
    let ηHat : ℝ≥0 := 1 / 4
    let traj := ncIntendedWitness.alg2SemiTrajectory ncGradW ncGradU η ηHat 3 (0, 0)
      (fun _ ↦ Equiv.swap 0 1) T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1),
          ‖ncIntendedWitness.gradMapping (ncIntendedWitness.gradPhi0 ncGradW) η (traj t).1‖ ^ 2 ≤
      4 * (2 * ((ncIntendedWitness.Phi0Real 0 + (ncIntendedWitness.f 0).toReal) - (-2)) +
          1 * 5 ^ 2 * (η : ℝ) * ‖(0 : Euc 2) - ncIntendedWitness.u0Star 0‖ ^ 2) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
        8 * (4 ^ 2 * (3 * (0 : ℝ) + 1) * 4 + 3 * 4 ^ 2 * 2 ^ 2) * (η : ℝ) ^ 2 := by
  intro η ηHat traj
  exact ncIntendedWitness.alg2Semi_convergence_supp ncIntendedWitness_assumptionA0
    ncIntendedWitness_assumptionA2 ncIntendedWitness_assumptionA3_NC (by norm_num)
    ncIntendedWitness_psi0_lb (by norm_num : (0 : ℝ≥0) < η) (by norm_num : (0 : ℝ≥0) < ηHat)
    (by push_cast [ηHat]; norm_num) zero_lt_one
    (ncIntendedWitness_assumptionA3 (by norm_num : (0 : ℝ≥0) < η))
    nc_eta_C0 (by push_cast [η]; norm_num)
    (by push_cast [η]; norm_num)
    (by push_cast [η, ηHat]; norm_num)
    (by simp [ncIntendedWitness_f]) (fun _ ↦ Equiv.swap 0 1) T

/-- End-to-end instantiation of `MinimaxProblem.alg2Full_convergence_muH_supp` on
`ncIntendedWitness` ($p = q = n = 2$) with $\eta = 10^{-4}$, $\hat{\eta} = 1/4$, $S = 10$, and
non-identity shuffling permutations `Equiv.swap 0 1`. -/
theorem ncIntendedWitness_alg2Full_muH_instantiation (T : ℕ) :
    let η : ℝ≥0 := 1 / 10000
    let ηHat : ℝ≥0 := 1 / 4
    let traj := ncIntendedWitness.alg2FullTrajectory ncGradW ncGradU η ηHat 10 (0, 0)
      (fun _ _ ↦ Equiv.swap 0 1) (fun _ ↦ Equiv.swap 0 1) T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1),
          ‖ncIntendedWitness.gradMapping (ncIntendedWitness.gradPhi0 ncGradW) η (traj t).1‖ ^ 2 ≤
      4 * (2 * ((ncIntendedWitness.Phi0Real 0 + (ncIntendedWitness.f 0).toReal) - (-2)) +
          5 ^ 2 * (η : ℝ) * ‖(0 : Euc 2) - ncIntendedWitness.u0Star 0‖ ^ 2) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
        8 * (4 ^ 2 * ((3 * (0 : ℝ) + 1) * 4 + 3 * 2 ^ 2)) * (η : ℝ) ^ 2 +
        8 * ((7 * 5 ^ 3 / (2 * (1 : ℝ))) * (9 * ((0 : ℝ) + 1) + 1 ^ 2)) * (ηHat : ℝ) ^ 2 := by
  intro η ηHat traj
  have hlog : Real.log (7 / 2) ≤ (10 : ℕ) * (1 : ℝ) * (ηHat : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 2)
    push_cast [ηHat]; linarith
  exact ncIntendedWitness.alg2Full_convergence_muH_supp ncIntendedWitness_assumptionA0
    ncIntendedWitness_assumptionA2 ncIntendedWitness_assumptionA3_NC zero_lt_one (by norm_num)
    ncIntendedWitness_psi0_lb (by norm_num : (0 : ℝ≥0) < η) (by norm_num : (0 : ℝ≥0) < ηHat)
    (by push_cast [ηHat]; norm_num)
    (ncIntendedWitness_assumptionA3 (by norm_num : (0 : ℝ≥0) < η))
    (ncIntendedWitness_assumptionA4 (by norm_num : (0 : ℝ≥0) < ηHat))
    nc_eta_C0 (by push_cast [η]; norm_num) (by push_cast [η]; norm_num) hlog
    (by simp [ncIntendedWitness_f]) (fun _ _ ↦ Equiv.swap 0 1) (fun _ ↦ Equiv.swap 0 1) T

/-- End-to-end instantiation of `MinimaxProblem.alg2Full_convergence_muh_supp` on
`ncIntendedWitness` ($p = q = n = 2$) with $\eta = 10^{-4}$, $\hat{\eta} = 1/4$, $S = 10$, and
non-identity shuffling permutations `Equiv.swap 0 1`. -/
theorem ncIntendedWitness_alg2Full_muh_instantiation (T : ℕ) :
    let η : ℝ≥0 := 1 / 10000
    let ηHat : ℝ≥0 := 1 / 4
    let traj := ncIntendedWitness.alg2FullTrajectory ncGradW ncGradU η ηHat 10 (0, 0)
      (fun _ _ ↦ Equiv.swap 0 1) (fun _ ↦ Equiv.swap 0 1) T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1),
          ‖ncIntendedWitness.gradMapping (ncIntendedWitness.gradPhi0 ncGradW) η (traj t).1‖ ^ 2 ≤
      4 * (2 * ((ncIntendedWitness.Phi0Real 0 + (ncIntendedWitness.f 0).toReal) - (-2)) +
          5 ^ 2 * (η : ℝ) * ‖(0 : Euc 2) - ncIntendedWitness.u0Star 0‖ ^ 2) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
        8 * (4 ^ 2 * ((3 * (0 : ℝ) + 1) * 4 + 3 * 2 ^ 2)) * (η : ℝ) ^ 2 +
        8 * ((7 * 5 ^ 3 / (4 * (1 : ℝ))) * (9 * ((0 : ℝ) + 1) + 1 ^ 2)) * (ηHat : ℝ) ^ 2 := by
  intro η ηHat traj
  have hlog : Real.log (7 / 2) ≤ (10 : ℕ) * (1 : ℝ) * (ηHat : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 2)
    push_cast [ηHat]; linarith
  exact ncIntendedWitness.alg2Full_convergence_muh_supp ncIntendedWitness_assumptionA0
    ncIntendedWitness_assumptionA2 ncIntendedWitness_assumptionA3_NC zero_lt_one (by norm_num)
    ncIntendedWitness_psi0_lb (by norm_num : (0 : ℝ≥0) < η) (by norm_num : (0 : ℝ≥0) < ηHat)
    (by push_cast [ηHat]; norm_num)
    (ncIntendedWitness_assumptionA3 (by norm_num : (0 : ℝ≥0) < η))
    (ncIntendedWitness_assumptionA4 (by norm_num : (0 : ℝ≥0) < ηHat))
    nc_eta_C0 (by push_cast [η]; norm_num) (by push_cast [η]; norm_num) hlog
    (by simp [ncIntendedWitness_f]) (fun _ _ ↦ Equiv.swap 0 1) (fun _ ↦ Equiv.swap 0 1) T

/-- End-to-end instantiation of `MinimaxProblem.alg2OneEpoch_convergence_supp` ($S = 1$) on
`ncIntendedWitness` ($p = q = n = 2$) with $\eta = 10^{-4}$, $\hat{\eta} = 60\kappa^2\eta = 3/80$,
and non-identity shuffling permutations `Equiv.swap 0 1`. -/
theorem ncIntendedWitness_alg2OneEpoch_instantiation (T : ℕ) :
    let η : ℝ≥0 := 1 / 10000
    let ηHat : ℝ≥0 := 3 / 80
    let Cw : ℝ := 5 * 4 ^ 2 * (4 * (3 * (0 : ℝ) + 1) + 3 * 2 ^ 2)
    let Cu : ℝ := (5 ^ 2 / 2) * (9 * (3 * (0 : ℝ) + 2) + 3 * 1 ^ 2)
    let traj := ncIntendedWitness.alg2FullTrajectory ncGradW ncGradU η ηHat 1 (0, 0)
      (fun _ _ ↦ Equiv.swap 0 1) (fun _ ↦ Equiv.swap 0 1) T
    ((T + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t : Fin (T + 1),
          ‖ncIntendedWitness.gradMapping (ncIntendedWitness.gradPhi0 ncGradW) η (traj t).1‖ ^ 2 ≤
      (24 * ((ncIntendedWitness.Phi0Real 0 + (ncIntendedWitness.f 0).toReal) - (-2)) +
          8 * ((ncIntendedWitness.Phi0Real 0 + (ncIntendedWitness.f 0).toReal) -
            ncIntendedWitness.lagrangianReal 0 0)) /
        ((η : ℝ) * ((T + 1 : ℕ) : ℝ)) +
        8 * Cw * (η : ℝ) ^ 2 + 8 * Cu * (ηHat : ℝ) ^ 3 / (η : ℝ) := by
  intro η ηHat Cw Cu traj
  have hη2 : Real.sqrt (10 * (1 : ℝ) * 4 ^ 2 * (3 * (0 : ℝ) + 1)) * (η : ℝ) ≤ 1 := by
    have hsq : Real.sqrt (10 * (1 : ℝ) * 4 ^ 2 * (3 * (0 : ℝ) + 1)) ≤ 13 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc Real.sqrt (10 * (1 : ℝ) * 4 ^ 2 * (3 * (0 : ℝ) + 1)) * (η : ℝ)
        ≤ 13 * (η : ℝ) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ 1 := by push_cast [η]; norm_num
  have hη5 : 120 * Real.sqrt ((1 : ℝ) * (3 * (0 : ℝ) + 2)) *
      ((5 : ℝ) / (1 + 1)) ^ 2 * 5 * (η : ℝ) ≤ 1 := by
    have hsq : Real.sqrt ((1 : ℝ) * (3 * (0 : ℝ) + 2)) ≤ 3 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc 120 * Real.sqrt ((1 : ℝ) * (3 * (0 : ℝ) + 2)) *
            ((5 : ℝ) / (1 + 1)) ^ 2 * 5 * (η : ℝ)
        ≤ 120 * (3 / 2) * ((5 : ℝ) / (1 + 1)) ^ 2 * 5 * (1 / 10000 : ℝ) := by
          push_cast [η]; linarith
      _ ≤ 1 := by norm_num
  exact ncIntendedWitness.alg2OneEpoch_convergence_supp ncIntendedWitness_assumptionA0
    ncIntendedWitness_assumptionA2 ncIntendedWitness_assumptionA3_NC (by norm_num) (by norm_num)
    ncIntendedWitness_assumptionA5 ncIntendedWitness_psi0_lb (by norm_num : (0 : ℝ≥0) < η)
    (by push_cast [η, ηHat]; norm_num) (by norm_num)
    (ncIntendedWitness_assumptionA3 (by norm_num : (0 : ℝ≥0) < η))
    (ncIntendedWitness_assumptionA4 (by norm_num : (0 : ℝ≥0) < ηHat))
    (by push_cast [η]; norm_num) hη2 (by push_cast [η]; norm_num) (by push_cast [η]; norm_num) hη5
    (by simp [ncIntendedWitness_f])
    (by simp [ncIntendedWitness_h])
    (fun _ _ ↦ Equiv.swap 0 1) (fun _ ↦ Equiv.swap 0 1) T

/-! ### Part 2: 1D / 2D Euclidean Helpers for Source Discrepancy Counterexamples -/

private def e10 : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
private def e20 : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
private def e21 : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)

private lemma norm_e10 : ‖e10‖ = 1 := by simp [e10, EuclideanSpace.single]
private lemma norm_e20 : ‖e20‖ = 1 := by simp [e20, EuclideanSpace.single]
private lemma norm_e21 : ‖e21‖ = 1 := by simp [e21, EuclideanSpace.single]

private lemma euc1_eq_smul (x : Euc 1) : x = (x 0) • e10 := by
  ext i; fin_cases i; simp [e10, EuclideanSpace.single]

private lemma euc1_norm_eq_abs (x : Euc 1) : ‖x‖ = |x 0| := by
  conv_lhs => rw [euc1_eq_smul x]
  rw [norm_smul, norm_e10, mul_one, Real.norm_eq_abs]

private lemma euc1_inner_eq_mul (x y : Euc 1) : ⟪x, y⟫ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

private lemma euc2_norm_sq (z : Euc 2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

private lemma hasFDerivAt_coord_idx {d : ℕ} (j : Fin d) (x : Euc d) :
    HasFDerivAt (fun z : Euc d ↦ z j) (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x :=
  ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by rw [innerSL_apply_apply,
      EuclideanSpace.inner_single_left]; simp)

private lemma hasFDerivAt_half_norm_sq {d : ℕ} (u : Euc d) :
    HasFDerivAt (fun z : Euc d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ u) u :=
  (((hasFDerivAt_id u).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply, id_eq]; ring)

private lemma hasFDerivAt_neg_half_norm_sq {d : ℕ} (u : Euc d) :
    HasFDerivAt (fun z : Euc d ↦ -(1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ (-u)) u :=
  ((hasFDerivAt_half_norm_sq u).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by simp only [Pi.neg_apply]; ring)).congr_fderiv
    (by ext v; simp)

private lemma isStronglyConvexWith_half_norm_sq (d : ℕ) :
    IsStronglyConvexWith 1 (fun u : Euc d ↦ (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal)) := by
  simpa using isStronglyConvexWith_half_mul_norm_sq (H := Euc d) 1

private lemma strongConvexOn_half_norm_sq (d : ℕ) :
    StrongConvexOn univ 1 (fun u : Euc d ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) :=
  isStronglyConvexWith_coe_iff.mp (isStronglyConvexWith_half_norm_sq d)

private lemma inGamma0_half_norm_sq (d : ℕ) :
    InGamma0 (fun u : Euc d ↦ (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal)) :=
  ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (EReal.continuous_coe_iff.mpr
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous,
    isStronglyConvexWith_zero_iff.mp ((isStronglyConvexWith_half_norm_sq d).mono zero_le_one)⟩

private lemma strongConcaveOn_affine_sub_half_norm_sq (a b : ℝ) :
    StrongConcaveOn univ 1 (fun u : Euc 1 ↦ a * u 0 + b - (1 / 2 : ℝ) * ‖u‖ ^ 2) := by
  rw [strongConcaveOn_iff_convex]
  have hc : (fun u : Euc 1 ↦ a * u 0 + b - (1 / 2 : ℝ) * ‖u‖ ^ 2 + 1 / 2 * ‖u‖ ^ 2) =
      fun u ↦ a * u 0 + b := funext fun _ ↦ by ring
  rw [hc]
  exact ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ by
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have h1 : s * (a * x 0 + b) + t * (a * y 0 + b) = a * (s * x 0 + t * y 0) + (s + t) * b := by
      ring
    rw [h1, hst, one_mul]⟩

private lemma inGamma0_zero_euc (d : ℕ) : InGamma0 (fun _ : Euc d ↦ (0 : EReal)) :=
  ⟨⟨fun _ ↦ by simp, 0, by simp⟩, lowerSemicontinuous_const, by
    refine fun x hx y hy a b ha hb _ ↦ ?_
    change (0 : EReal) ≤ (x.2 : EReal) at hx; change (0 : EReal) ≤ (y.2 : EReal) at hy
    change (0 : EReal) ≤ ((a * x.2 + b * y.2 : ℝ) : EReal)
    exact EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.mp hx))
      (mul_nonneg hb (EReal.coe_nonneg.mp hy)))⟩

private lemma inGamma0_closedBall_euc (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    InGamma0 (charIndicator (closedBall (0 : Euc d) R)) :=
  inGamma0_charIndicator_iff.mpr
    ⟨⟨0, mem_closedBall_self hR⟩, isClosed_closedBall, convex_closedBall 0 R⟩

private lemma assumptionA2_closedBall_euc {p q n : ℕ} (P : MinimaxProblem p q n) {R : ℝ}
    (hR : 0 ≤ R) (hh : P.h = charIndicator (closedBall (0 : Euc q) R)) :
    P.AssumptionA2 0 R :=
  ⟨le_rfl, hR,
    hh ▸ isStronglyConvexWith_zero_iff.mpr (inGamma0_closedBall_euc q hR).convex_epigraph,
    fun u hu ↦ mem_closedBall_zero_iff.mp <| by
      by_contra hnot; exact hu (by rw [hh, charIndicator_of_notMem hnot])⟩

private lemma zero_mem_subdifferential_charIndicator {q : ℕ} {S : Set (Euc q)} {u : Euc q}
    (hu : u ∈ S) :
    (0 : Euc q) ∈ TauCeti.subdifferential (innerₗ (Euc q)) (charIndicator S) u := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨by rw [charIndicator_of_mem hu]; exact EReal.zero_ne_bot,
    by rw [charIndicator_of_mem hu]; exact EReal.zero_ne_top, fun z ↦ ?_⟩
  by_cases hz : z ∈ S <;> simp [charIndicator_of_mem hu, hz]

private lemma proximalOp_zero_euc {d : ℕ} {η : ℝ≥0} (hη : 0 < η) (y : Euc d) :
    proximalOp (fun _ : Euc d ↦ (0 : EReal)) η y = y := by
  symm
  have hg := inGamma0_zero_euc d
  refine (eq_proximalOp_iff_mem_subdifferential hg.isProperPotential hg.convex_epigraph
    hg.lowerSemicontinuous hη).mpr ?_
  rw [sub_self, smul_zero, TauCeti.mem_subdifferential_iff]
  exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ by simp⟩

private lemma inGamma0_two_norm_euc1 :
    InGamma0 (fun w : Euc 1 ↦ ((2 * ‖w‖ : ℝ) : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (EReal.continuous_coe_iff.mpr (continuous_const.mul continuous_norm)).lowerSemicontinuous, ?_⟩
  intro x hx y hy a b ha hb _
  change ((2 * ‖x.1‖ : ℝ) : EReal) ≤ (x.2 : EReal) at hx
  change ((2 * ‖y.1‖ : ℝ) : EReal) ≤ (y.2 : EReal) at hy
  change ((2 * ‖a • x.1 + b • y.1‖ : ℝ) : EReal) ≤ ((a * x.2 + b * y.2 : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff] at hx hy ⊢
  calc 2 * ‖a • x.1 + b • y.1‖ ≤ 2 * (‖a • x.1‖ + ‖b • y.1‖) := by gcongr; exact norm_add_le _ _
    _ = a * (2 * ‖x.1‖) + b * (2 * ‖y.1‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
    _ ≤ a * x.2 + b * y.2 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)

private def negHalfNormSqProblem : MinimaxProblem 1 1 1 where
  HComp := fun _ _ u ↦ -(1 / 2 : ℝ) * ‖u‖ ^ 2
  f := fun _ ↦ 0
  h := charIndicator (closedBall (0 : Euc 1) 2)
  hn := Nat.succ_pos 0
  hf := inGamma0_zero_euc 1
  hh := inGamma0_closedBall_euc 1 (by norm_num)

private lemma negHalfNormSq_spec :
    let gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ _ ↦ 0
    let gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ -u
    negHalfNormSqProblem.AssumptionA0 gradW gradU ∧
    negHalfNormSqProblem.AssumptionA2 0 2 ∧
    AssumptionA3_NC negHalfNormSqProblem gradW gradU 1 0 1 0 0 0 0 ∧
    negHalfNormSqProblem.u0Star 0 = 0 := by
  intro gradW gradU
  have hsc_u : StrongConcaveOn univ 1 (fun u : Euc 1 ↦ -(1 / 2 : ℝ) * ‖u‖ ^ 2) := by
    convert strongConcaveOn_affine_sub_half_norm_sq 0 0 using 2 with u; ring
  have hA0 : negHalfNormSqProblem.AssumptionA0 gradW gradU := {
    psi0_bddBelow := ⟨0, fun w ↦ by
      rw [MinimaxProblem.Psi0_apply, show negHalfNormSqProblem.f w = 0 from rfl, add_zero,
        MinimaxProblem.Phi0_apply]
      refine le_iSup_of_le 0 ?_
      simp [negHalfNormSqProblem, MinimaxProblem.HAvg_apply]⟩
    hasFDerivAt_w := fun _ w _ ↦ (hasFDerivAt_const _ w).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [gradW])
    hasFDerivAt_u := fun _ _ u ↦ hasFDerivAt_neg_half_norm_sq u
    concave_u := fun _ _ ↦ strongConcaveOn_zero.mp (hsc_u.mono zero_le_one)
  }
  have hA2 : negHalfNormSqProblem.AssumptionA2 0 2 :=
    assumptionA2_closedBall_euc negHalfNormSqProblem (by norm_num) rfl
  have hNC : AssumptionA3_NC negHalfNormSqProblem gradW gradU 1 0 1 0 0 0 0 := {
    muH_nonneg := zero_le_one, Lw_nonneg := le_rfl, Lu_nonneg := zero_le_one
    thetaW_nonneg := le_rfl, sigmaW_nonneg := le_rfl, thetaU_nonneg := le_rfl
    sigmaU_nonneg := le_rfl, strongConcave_u := fun _ _ ↦ hsc_u
    lipschitz_grad := fun _ _ u₁ _ u₂ ↦ by
      simp only [gradW, gradU, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul, zero_add,
        one_pow, one_mul, neg_sub_neg, norm_sub_rev]
      exact le_rfl
    variance_w := fun _ _ ↦ by simp [MinimaxProblem.gradWAvg_apply]
    variance_u := fun _ _ ↦ by simp [MinimaxProblem.gradUAvg_apply]
  }
  have hu0 : negHalfNormSqProblem.u0Star 0 = 0 := by
    refine negHalfNormSqProblem.u0Star_eq_of_isLowerArgmax hA0 hNC hA2.strongConvex
      (by norm_num) ?_
    rw [negHalfNormSqProblem.isLowerArgmax_iff_gradU_mem_subdifferential hA0]
    simpa [MinimaxProblem.gradUAvg_apply, gradU, negHalfNormSqProblem] using
      zero_mem_subdifferential_charIndicator (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2))
  exact ⟨hA0, hA2, hNC, hu0⟩

private lemma negHalfNormSq_prox_of_mem {η : ℝ≥0} (hη : 0 < η) {u : Euc 1}
    (hu : u ∈ closedBall (0 : Euc 1) 2) :
    proximalOp negHalfNormSqProblem.h η u = u := by
  symm
  refine (eq_proximalOp_iff_mem_subdifferential negHalfNormSqProblem.hh.isProperPotential
    negHalfNormSqProblem.hh.convex_epigraph negHalfNormSqProblem.hh.lowerSemicontinuous
    hη).mpr ?_
  rw [sub_self, smul_zero]; exact zero_mem_subdifferential_charIndicator hu

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
    (fun z _ ↦ by simpa only [Real.norm_eq_abs, abs_neg] using Real.abs_sin_le_one z)
    convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma nl_psi0_bddBelow_of_zero {p q m n : ℕ} (S : NLSetup p q m n)
    (hf0 : ∀ w : Euc p, (0 : EReal) ≤ S.f w) (hh0 : S.h 0 = 0) :
    ∃ c : ℝ, ∀ w : Euc p, (c : EReal) ≤ S.toMinimaxProblem.Psi0 w :=
  ⟨0, fun w ↦ by
    have hphi : (0 : EReal) ≤ S.toMinimaxProblem.Phi0 w := by
      rw [MinimaxProblem.Phi0_apply]; refine le_iSup_of_le (0 : Euc q) ?_
      rw [S.toMinimaxProblem_HAvg, map_zero, inner_zero_right, NLSetup.toMinimaxProblem_h, hh0]
      simp
    rw [MinimaxProblem.Psi0_apply, NLSetup.toMinimaxProblem_f]
    exact le_trans (by simp) (add_le_add hphi (hf0 w))⟩

private lemma nl_concave_u {p q m n : ℕ} (S : NLSetup p q m n) (i : Fin n) (w : Euc p) :
    ConcaveOn ℝ univ (fun u ↦ S.toMinimaxProblem.HComp i w u) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [NLSetup.toMinimaxProblem_HComp, map_add, map_smul, inner_add_right,
      real_inner_smul_right, smul_eq_mul]; exact le_rfl⟩

private def sinHalfNormSqProblem (C : ℝ) (f : Euc 1 → EReal) (hf : InGamma0 f) :
    MinimaxProblem 1 1 1 where
  HComp := fun _ w u ↦ C * Real.sin (w 0) - (1 / 2 : ℝ) * ‖u‖ ^ 2
  f := f
  h := charIndicator (closedBall (0 : Euc 1) 1)
  hn := Nat.succ_pos 0
  hf := hf
  hh := inGamma0_closedBall_euc 1 zero_le_one

private lemma sinHalfNormSq_spec {C : ℝ} (hC : 0 ≤ C) {f : Euc 1 → EReal} (hf : InGamma0 f)
    (hf0 : ∀ w : Euc 1, (0 : EReal) ≤ f w) :
    let P := sinHalfNormSqProblem C f hf
    let gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ w _ ↦ (C * Real.cos (w 0)) • e10
    let gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ -u
    P.AssumptionA0 gradW gradU ∧ P.AssumptionA2 0 1 ∧
    AssumptionA3_NC P gradW gradU 1 C 1 0 0 0 0 ∧ P.gradPhi0 gradW 0 = C • e10 := by
  intro P gradW gradU
  have hsc_u : ∀ w : Euc 1, StrongConcaveOn univ 1 (fun u ↦ P.HComp 0 w u) := fun w ↦ by
    simpa only [zero_mul, zero_add, P, sinHalfNormSqProblem] using
      strongConcaveOn_affine_sub_half_norm_sq 0 (C * Real.sin (w 0))
  have hA0 : P.AssumptionA0 gradW gradU := {
    psi0_bddBelow := ⟨-C, fun w ↦ by
      have hphi : ((-C : ℝ) : EReal) ≤ P.Phi0 w := by
        rw [MinimaxProblem.Phi0_apply]; refine le_iSup_of_le (0 : Euc 1) ?_
        rw [show P.h 0 = charIndicator (closedBall (0 : Euc 1) 1) 0 from rfl,
          charIndicator_of_mem (mem_closedBall_self zero_le_one), sub_zero, EReal.coe_le_coe_iff]
        simp only [P, sinHalfNormSqProblem, MinimaxProblem.HAvg_apply, Fin.sum_univ_one,
          Nat.cast_one, inv_one, one_mul, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
        nlinarith [Real.neg_one_le_sin (w 0)]
      rw [MinimaxProblem.Psi0_apply]; exact le_trans (by simp) (add_le_add hphi (hf0 w))⟩
    hasFDerivAt_w := fun _ w u ↦ by
      have heq : ∀ z : Euc 1, ⟪e10, z⟫ = z 0 := fun z ↦ by
        simp [e10, EuclideanSpace.inner_single_left]
      have hsin : HasFDerivAt (fun w' : Euc 1 ↦ Real.sin (w' 0))
          (Real.cos (w 0) • innerSL ℝ e10) w := by
        have hc := (Real.hasDerivAt_sin ⟪e10, w⟫).comp_hasFDerivAt w (innerSL ℝ e10).hasFDerivAt
        simpa only [Function.comp_def, innerSL_apply_apply, heq] using hc
      exact ((hsin.const_mul C).sub_const ((1 / 2 : ℝ) * ‖u‖ ^ 2)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [gradW, smul_apply, smul_eq_mul, innerSL_apply_apply,
            real_inner_smul_left]; ring)
    hasFDerivAt_u := fun _ w u ↦
      ((hasFDerivAt_const (C * Real.sin (w 0)) u).sub (hasFDerivAt_half_norm_sq u)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [gradU])
    concave_u := fun _ w ↦ strongConcaveOn_zero.mp ((hsc_u w).mono zero_le_one)
  }
  have hA2 : P.AssumptionA2 0 1 := assumptionA2_closedBall_euc P zero_le_one rfl
  have hNC : AssumptionA3_NC P gradW gradU 1 C 1 0 0 0 0 := {
    muH_nonneg := zero_le_one, Lw_nonneg := hC, Lu_nonneg := zero_le_one
    thetaW_nonneg := le_rfl, sigmaW_nonneg := le_rfl, thetaU_nonneg := le_rfl
    sigmaU_nonneg := le_rfl, strongConcave_u := fun _ w ↦ hsc_u w
    lipschitz_grad := fun _ w₁ u₁ w₂ u₂ ↦ by
      have hw : ‖gradW 0 w₁ u₁ - gradW 0 w₂ u₂‖ ^ 2 ≤ C ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
        rw [show gradW 0 w₁ u₁ - gradW 0 w₂ u₂ = (C * (Real.cos (w₁ 0) - Real.cos (w₂ 0))) • e10
          by simp only [gradW, ← sub_smul]; congr 1; ring, norm_smul, norm_e10, mul_one,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg hC, mul_pow, euc1_norm_eq_abs]
        have hcos := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_sub_cos_le (w₁ 0) (w₂ 0)) 2
        have hsq : C ^ 2 * |Real.cos (w₁ 0) - Real.cos (w₂ 0)| ^ 2 ≤ C ^ 2 * |w₁ 0 - w₂ 0| ^ 2 :=
          by gcongr
        simpa [PiLp.sub_apply] using hsq
      have hu : ‖gradU 0 w₁ u₁ - gradU 0 w₂ u₂‖ ^ 2 = 1 ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
        simp only [gradU, neg_sub_neg, norm_sub_rev, one_pow, one_mul]
      linarith [hw, hu]
    variance_w := fun _ _ ↦ by simp [MinimaxProblem.gradWAvg_apply]
    variance_u := fun _ _ ↦ by simp [MinimaxProblem.gradUAvg_apply]
  }
  have hu0 : P.u0Star 0 = 0 := by
    refine P.u0Star_eq_of_isLowerArgmax hA0 hNC hA2.strongConvex (by norm_num) ?_
    rw [P.isLowerArgmax_iff_gradU_mem_subdifferential hA0]
    simpa [MinimaxProblem.gradUAvg_apply, gradU, P, sinHalfNormSqProblem] using
      zero_mem_subdifferential_charIndicator (mem_closedBall_self zero_le_one)
  have hgPhi0 : P.gradPhi0 gradW 0 = C • e10 := by
    rw [MinimaxProblem.gradPhi0_apply, hu0, MinimaxProblem.gradWAvg_apply]
    simp [gradW, Real.cos_zero]
  exact ⟨hA0, hA2, hNC, hgPhi0⟩

/-! ### Counterexample 1: Assumption A.3 Example 1 (`SGM_supp_docs_part1.tex` lines 52–60) -/

/-- **Counterexample to un-squared $M_f$ in Assumption A.3 Example 1** (`SGM_main_paper_prelim.tex`
line 257 & `SGM_supp_docs_part1.tex` lines 52–60):
There exists a `MinimaxProblem 1 1 1` with $\mathcal{H}_0(w, u) = 3\sin(w_0) -
\frac{1}{2}\|u\|^2$, $f(w) = 2\|w\|$ ($M_f = 2$-Lipschitz), and $h = \delta_{\overline{B}(0, 1)}$
satisfying `AssumptionA0` ($\Psi_0(w) \ge -3$), `AssumptionA2` ($\mu_h = 0, M_h = 1$), and
`AssumptionA3_NC` ($\mu_H = 1, L_w = 3, L_u = 1$), with $u_0^*(w) = 0$ and $\nabla\Phi_0(0) =
3 e_0$, yet `AssumptionA3` for `P.gradPhi0 gradW` with $\eta = 1$, $\nu = 1$, and the un-squared
constant $\Lambda_1 = \frac{1 + \nu}{\nu} M_f = 4$ fails at $w = 0$ ($9 > 2 \cdot 1 + 4 = 6$). -/
theorem counterexample_assumptionA3_lipschitz_unsquared_Mf :
    ∃ (P : MinimaxProblem 1 1 1) (fReal : Euc 1 → ℝ)
      (gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1) (gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1),
      P.AssumptionA0 gradW gradU ∧
      P.AssumptionA2 0 1 ∧
      AssumptionA3_NC P gradW gradU 1 3 1 0 0 0 0 ∧
      P.f = (fun w ↦ (fReal w : EReal)) ∧
      (∀ w₁ w₂ : Euc 1, |fReal w₁ - fReal w₂| ≤ 2 * ‖w₁ - w₂‖) ∧
      (∀ w : Euc 1, HasFDerivAt P.Phi0Real (innerSL ℝ (P.gradPhi0 gradW w)) w) ∧
      P.gradPhi0 gradW 0 = (3 : ℝ) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      ¬ P.AssumptionA3 (P.gradPhi0 gradW) 1 (1 + 1) ((1 + 1) / 1 * 2) := by
  let P := sinHalfNormSqProblem 3 (fun w : Euc 1 ↦ ((2 * ‖w‖ : ℝ) : EReal))
    inGamma0_two_norm_euc1
  let gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ w _ ↦ (3 * Real.cos (w 0)) • e10
  let gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ -u
  obtain ⟨hA0, hA2, hNC, hgPhi0⟩ := sinHalfNormSq_spec (by norm_num : (0 : ℝ) ≤ 3)
    inGamma0_two_norm_euc1 (fun _ ↦ EReal.coe_nonneg.mpr (by positivity))
  refine ⟨P, fun w ↦ 2 * ‖w‖, gradW, gradU, hA0, hA2, hNC, rfl, ?_,
    fun w ↦ P.Phi0Real_hasFDerivAt hA0 hNC hA2.strongConvex (by norm_num) w, hgPhi0, ?_⟩
  · intro w₁ w₂
    rw [show 2 * ‖w₁‖ - 2 * ‖w₂‖ = 2 * (‖w₁‖ - ‖w₂‖) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w₁ w₂) (by norm_num)
  · intro hA3
    have hbd := hA3.bound 0 (EReal.coe_ne_top _)
    have hprox : proximalOp P.f 1 ((0 : Euc 1) - ((1 : ℝ≥0) : ℝ) • ((3 : ℝ) • e10)) = -e10 := by
      symm
      refine (eq_proximalOp_iff_mem_subdifferential P.hf.isProperPotential P.hf.convex_epigraph
        P.hf.lowerSemicontinuous zero_lt_one).mpr ?_
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨P.hf.ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
      change ((2 * ‖-e10‖ : ℝ) : EReal) + ((innerₗ (Euc 1) (z - -e10) (((1 : ℝ≥0) : ℝ)⁻¹ •
        ((0 : Euc 1) - ((1 : ℝ≥0) : ℝ) • ((3 : ℝ) • e10) - -e10)) : ℝ) : EReal) ≤
        ((2 * ‖z‖ : ℝ) : EReal)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply, euc1_inner_eq_mul,
        norm_neg, norm_e10, euc1_norm_eq_abs]
      have he0 : e10 0 = 1 := by simp [e10, EuclideanSpace.single]
      simp only [NNReal.coe_one, inv_one, one_smul, zero_sub, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul, he0]
      linarith [neg_le_abs (z 0)]
    have hmap : P.gradMapping (P.gradPhi0 gradW) 1 0 = e10 := by
      rw [MinimaxProblem.gradMapping_apply, hgPhi0, hprox]; simp
    rw [hgPhi0, hmap, norm_smul, norm_e10, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hbd
    norm_num at hbd

/-! ### Counterexample 2: Assumption A.3 Example 2 (`SGM_supp_docs_part1.tex` lines 62–65) -/

/-- **Counterexample to diameter-only $\Lambda_1$ in Assumption A.3 Example 2**
(`SGM_main_paper_prelim.tex` line 258 & `SGM_supp_docs_part1.tex` lines 62–65):
On the non-singleton ball $\mathcal{W} = \overline{B}(0, 1) \subset \mathbb{R}^1$ (diameter
$D_{\mathcal{W}} = 2$) with $f = h = \delta_{\mathcal{W}}$ and $\mathcal{H}_0(w, u) =
C \sin(w_0) - \frac{1}{2}\|u\|^2$ ($C = \frac{1+\nu}{\eta^2} + \frac{1+\nu}{\nu}
(4 / \eta)^2 + 1$), `AssumptionA0`, `AssumptionA2` ($\mu_h = 0, M_h = 1$), and
`AssumptionA3_NC` ($\mu_H = 1, L_w = C, L_u = 1$) hold with $\nabla\Phi_0(0) = C e_0$, yet
since $\mathrm{prox}_{\eta f}(\cdot) \in \mathcal{W}$ gives $\|\mathcal{G}_\eta(0)\| \le 1/\eta$,
`AssumptionA3` with $\Lambda_1 = \frac{1+\nu}{\nu}(2 D_{\mathcal{W}} / \eta)^2$ fails at
$w = 0$ for every $\nu > 0$ and $\eta > 0$. -/
theorem counterexample_assumptionA3_indicator_diam_only {ν : ℝ} (hν : 0 < ν)
    {η : ℝ≥0} (hη : 0 < η) :
    ∃ (P : MinimaxProblem 1 1 1) (W : Set (Euc 1)) (Lw : ℝ)
      (gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1) (gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1),
      P.AssumptionA0 gradW gradU ∧
      P.AssumptionA2 0 1 ∧
      AssumptionA3_NC P gradW gradU 1 Lw 1 0 0 0 0 ∧
      W.Nonempty ∧ IsClosed W ∧ Convex ℝ W ∧
      (∃ w₁ ∈ W, ∃ w₂ ∈ W, w₁ ≠ w₂) ∧
      P.f = charIndicator W ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, ‖w₁ - w₂‖ ≤ 2) ∧
      (∀ w : Euc 1, HasFDerivAt P.Phi0Real (innerSL ℝ (P.gradPhi0 gradW w)) w) ∧
      ¬ P.AssumptionA3 (P.gradPhi0 gradW) η (1 + ν)
        ((1 + ν) / ν * (2 * (2 : ℝ) / (η : ℝ)) ^ 2) := by
  let W : Set (Euc 1) := closedBall 0 1
  let B : ℝ := (1 + ν) / (η : ℝ) ^ 2 + (1 + ν) / ν * (4 / (η : ℝ)) ^ 2
  let C : ℝ := B + 1
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hC_pos : 0 < C := by positivity
  let hf : InGamma0 (charIndicator W) := inGamma0_closedBall_euc 1 zero_le_one
  let P := sinHalfNormSqProblem C (charIndicator W) hf
  let gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ w _ ↦ (C * Real.cos (w 0)) • e10
  let gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ -u
  have hf0 : ∀ w : Euc 1, (0 : EReal) ≤ charIndicator W w := fun w ↦ by
    by_cases hw : w ∈ W <;> simp [charIndicator_of_mem, hw]
  obtain ⟨hA0, hA2, hNC, hgPhi0⟩ := sinHalfNormSq_spec hC_pos.le hf hf0
  refine ⟨P, W, C, gradW, gradU, hA0, hA2, hNC, ⟨0, mem_closedBall_self zero_le_one⟩,
    isClosed_closedBall, convex_closedBall 0 1,
    ⟨e10, by rw [mem_closedBall_zero_iff, norm_e10], 0, mem_closedBall_self zero_le_one,
      fun h ↦ by have := congrArg (‖·‖) h; simp [norm_e10] at this⟩,
    rfl, ?_, fun w ↦ P.Phi0Real_hasFDerivAt hA0 hNC hA2.strongConvex (by norm_num) w, ?_⟩
  · intro w₁ hw₁ w₂ hw₂
    rw [mem_closedBall_zero_iff] at hw₁ hw₂
    calc ‖w₁ - w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_sub_le w₁ w₂
      _ ≤ 1 + 1 := add_le_add hw₁ hw₂
      _ = 2 := by norm_num
  · intro hA3
    have hbd := hA3.bound 0 (by
      rw [show P.f 0 = charIndicator W 0 from rfl,
        charIndicator_of_mem (mem_closedBall_self zero_le_one)]; exact EReal.zero_ne_top)
    set y := (0 : Euc 1) - (η : ℝ) • P.gradPhi0 gradW 0
    set wBar := proximalOp P.f η y
    obtain ⟨v, hv, _⟩ := sub_proximalOp_mem_smul_subdifferential P.hf hη y
    have hwBar_top : P.f wBar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc 1)) hv
    have hwBar_mem : wBar ∈ W := by
      by_contra hnot
      exact hwBar_top (by rw [show P.f wBar = charIndicator W wBar from rfl,
        charIndicator_of_notMem hnot])
    have hwBar_norm : ‖wBar‖ ≤ 1 := mem_closedBall_zero_iff.mp hwBar_mem
    have hmap_norm : ‖P.gradMapping (P.gradPhi0 gradW) η 0‖ ≤ (η : ℝ)⁻¹ := by
      rw [MinimaxProblem.gradMapping_apply, show (0 : Euc 1) - wBar = -wBar from zero_sub wBar,
        norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le)]
      exact (mul_le_mul_of_nonneg_left hwBar_norm (inv_nonneg.mpr hη_pos.le)).trans_eq (mul_one _)
    have hmap_sq : ‖P.gradMapping (P.gradPhi0 gradW) η 0‖ ^ 2 ≤ 1 / (η : ℝ) ^ 2 := by
      simpa [one_div, inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hmap_norm 2
    have hg_sq : ‖P.gradPhi0 gradW 0‖ ^ 2 = C ^ 2 := by
      rw [hgPhi0, norm_smul, norm_e10, mul_one, Real.norm_of_nonneg hC_pos.le]
    have h1 : (1 + ν) * ‖P.gradMapping (P.gradPhi0 gradW) η 0‖ ^ 2 ≤ (1 + ν) / (η : ℝ) ^ 2 := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hmap_sq (by linarith)
    have h4 : (2 * (2 : ℝ) / (η : ℝ)) ^ 2 = (4 / (η : ℝ)) ^ 2 := by ring
    rw [hg_sq, h4] at hbd
    have hle_B : C ^ 2 ≤ B := by dsimp only [B]; linarith
    nlinarith [sq_nonneg B, show 0 ≤ B by positivity, show C = B + 1 from rfl]

/-! ### Counterexample 3: Lemma 3.1(c) Combined Norm (`SGM_supp_docs_part1.tex` line 204) -/

/-- **Counterexample to $\|[r_w, r_u]\|^2 \le \max\{(1 + L_{\Phi_\gamma}\eta)\varepsilon, \gamma
D_b\}^2$ in Lemma 3.1(c)** (`SGM_supp_docs_part1.tex` line 204):
There exists an `NLSetup 1 1 1 1` satisfying `AssumptionA0`, `AssumptionA1`, `AssumptionA2`
($\mu_h = 0$, $M_h = 1$), and all hypotheses of `NLSetup.isEpsKKTPoint_of_norm_gradMapping_le_NL`
with $\gamma = 1$, $D_b = 1$, $L_{\Phi_1} = 0$, $\eta = 1$, and
$\|\mathcal{G}_1(\widehat{w}_T)\| = \varepsilon = 1$, such that at $(\overline{w}_T,
\overline{u}_T)$ **every** pair of KKT subgradient residuals $(r_w, r_u)$ has $\|r_w\|^2 +
\|r_u\|^2 = \frac{41}{25} > 1 = \max\{(1 + L_{\Phi_1}\eta)\varepsilon, \gamma D_b\}^2$. -/
theorem counterexample_kkt_NL_combined_norm_max :
    ∃ (S : NLSetup 1 1 1 1) (JComp : Fin 1 → Euc 1 → (Euc 1 →L[ℝ] Euc 1)) (wHat : Euc 1),
      S.toMinimaxProblem.AssumptionA0 (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ S.K.adjoint ((4 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∧
      S.AssumptionA1 JComp (fun _ ↦ 0) (fun _ ↦ 0) 1 ∧
      S.toMinimaxProblem.AssumptionA2 0 1 ∧
      IsStronglyConvexWith 0 S.h ∧
      (∀ u : Euc 1, S.h u ≠ ⊤ → ‖S.gradB u‖ ≤ 1) ∧
      TauCeti.HasLipschitzGrad 0 (S.PhiGamma 1) (S.gradPhiGammaUpper JComp 1) ∧
      S.f wHat ≠ ⊤ ∧
      ‖S.toMinimaxProblem.gradMapping (S.gradPhiGammaUpper JComp 1) 1 wHat‖ ≤ 1 ∧
      (let wBar := proximalOp S.f 1 (wHat - (1 : ℝ) • S.gradPhiGammaUpper JComp 1 wHat)
       let uBar := S.uStarGamma 1 (S.FAvg wBar)
       ∀ (rw ru : Euc 1),
         (rw - MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K uBar)) wBar uBar) ∈
           TauCeti.subdifferential (innerₗ (Euc 1)) S.f wBar →
         (ru - (-(S.K.adjoint (S.FAvg wBar)))) ∈
           TauCeti.subdifferential (innerₗ (Euc 1)) S.h uBar →
         ¬ (‖rw‖ ^ 2 + ‖ru‖ ^ 2 ≤ (max ((1 + (0 : ℝ) * (1 : ℝ)) * 1) ((1 : ℝ) * 1)) ^ 2)) := by
  have hb_deriv : ∀ u : Euc 1, HasFDerivAt (fun z : Euc 1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (innerSL ℝ (id u)) u := hasFDerivAt_half_norm_sq
  let S : NLSetup 1 1 1 1 := {
    FComp := fun _ _ ↦ (4 / 5 : ℝ) • e10
    K := ContinuousLinearMap.id ℝ (Euc 1)
    f := fun w ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)
    h := charIndicator (closedBall (0 : Euc 1) 1)
    hn := Nat.succ_pos 0
    hf := inGamma0_half_norm_sq 1
    hh := inGamma0_closedBall_euc 1 zero_le_one
    b := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    gradB := id
    hb_deriv := hb_deriv
    hb_strong := strongConvexOn_half_norm_sq 1
  }
  let JComp : Fin 1 → Euc 1 → (Euc 1 →L[ℝ] Euc 1) := fun _ _ ↦ 0
  let wHat : Euc 1 := (2 : ℝ) • e10
  have hFAvg : ∀ w : Euc 1, S.FAvg w = (4 / 5 : ℝ) • e10 := fun _ ↦ by
    simp [S, NLSetup.FAvg_apply]
  have hgrad0 : ∀ w : Euc 1, S.gradPhiGammaUpper JComp 1 w = 0 := fun _ ↦ by
    rw [NLSetup.gradPhiGammaUpper_apply, NLSetup.AssumptionA1.JAvg_apply]; simp [JComp]
  have hPhi_const : ∀ w : Euc 1, S.PhiGamma 1 w = S.phiGammaReal 1 ((4 / 5 : ℝ) • e10) :=
    fun w ↦ by rw [NLSetup.PhiGamma_apply, hFAvg]
  have hconv : ConvexOn ℝ univ (fun z : Euc 1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    strongConvexOn_zero.mp ((strongConvexOn_half_norm_sq 1).mono zero_le_one)
  have hwBar_eq :
      proximalOp S.f 1 (wHat - ((1 : ℝ≥0) : ℝ) • S.gradPhiGammaUpper JComp 1 wHat) = e10 := by
    rw [hgrad0, smul_zero, sub_zero]
    symm
    refine (eq_proximalOp_iff_mem_subdifferential S.hf.isProperPotential S.hf.convex_epigraph
      S.hf.lowerSemicontinuous zero_lt_one).mpr ?_
    rw [show S.f = (fun z : Euc 1 ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) from rfl,
      TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hconv (hb_deriv e10)]
    dsimp only [wHat, id]; simp only [NNReal.coe_one, inv_one, one_smul]; module
  have hA0 : S.toMinimaxProblem.AssumptionA0 (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ S.K.adjoint ((4 / 5 : ℝ) • e10)) := {
    psi0_bddBelow := nl_psi0_bddBelow_of_zero S
      (fun _ ↦ EReal.coe_nonneg.mpr (by positivity)) (by simp [S])
    hasFDerivAt_w := fun _ w u ↦
      ((hasFDerivAt_const ⟪(4 / 5 : ℝ) • e10, S.K u⟫ w).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by rw [NLSetup.toMinimaxProblem_HComp])).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    hasFDerivAt_u := fun _ _ u ↦
      (innerSL ℝ (S.K.adjoint ((4 / 5 : ℝ) • e10))).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun u' ↦ by
          simp only [S, NLSetup.toMinimaxProblem_HComp, innerSL_apply_apply,
            ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, real_inner_comm])
    concave_u := nl_concave_u S
  }
  have hA1 : S.AssumptionA1 JComp (fun _ ↦ 0) (fun _ ↦ 0) 1 :=
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, zero_lt_one, fun _ w ↦ hasFDerivAt_const _ w,
      fun _ _ _ ↦ by simp [JComp], fun _ _ ↦ by simp [JComp], fun _ ↦ by simp [JComp]⟩
  have hA2 : S.toMinimaxProblem.AssumptionA2 0 1 :=
    assumptionA2_closedBall_euc S.toMinimaxProblem zero_le_one (NLSetup.toMinimaxProblem_h S)
  refine ⟨S, JComp, wHat, hA0, hA1, hA2, isStronglyConvexWith_zero_iff.mpr S.hh.convex_epigraph,
    ?_, ?_, EReal.coe_ne_top _, ?_, ?_⟩
  · intro u hu; refine mem_closedBall_zero_iff.mp ?_
    by_contra hnot; exact hu (charIndicator_of_notMem hnot)
  · refine ⟨le_rfl, fun w ↦ ?_, fun _ _ ↦ by rw [hgrad0, hgrad0]; simp⟩
    exact ((hasFDerivAt_const (𝕜 := ℝ) _ w).congr_of_eventuallyEq
      (Eventually.of_forall hPhi_const)).congr_fderiv (by rw [hgrad0 w]; ext v; simp)
  · rw [MinimaxProblem.gradMapping_apply, NLSetup.toMinimaxProblem_f, hwBar_eq]
    dsimp only [wHat]
    rw [show (2 : ℝ) • e10 - e10 = e10 by ext j; fin_cases j; simp [e10]; norm_num]
    simp [norm_e10]
  · intro wBar uBar rw ru hrw hru
    have hwB : wBar = e10 := by simpa only [NNReal.coe_one] using hwBar_eq
    have hmem45 : (4 / 5 : ℝ) • e10 ∈ closedBall (0 : Euc 1) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_e10]; norm_num
    have huStar : uBar = (4 / 5 : ℝ) • e10 := by
      dsimp only [uBar]; rw [hFAvg]
      obtain ⟨huB_dom, _, huB_max, _⟩ := S.uStarGamma_isMax (μh := 0)
        (isStronglyConvexWith_zero_iff.mpr S.hh.convex_epigraph) zero_le_one
        (by norm_num : (0 : ℝ) < 0 + 1) ((4 / 5 : ℝ) • e10)
      set uB := S.uStarGamma 1 ((4 / 5 : ℝ) • e10)
      have huB_mem : uB ∈ closedBall (0 : Euc 1) 1 := by
        by_contra hnot; exact huB_dom (charIndicator_of_notMem hnot)
      have hmax45 := huB_max ((4 / 5 : ℝ) • e10)
      rw [NLSetup.hSmoothed_apply, NLSetup.hSmoothed_apply] at hmax45
      change ((⟪(4 / 5 : ℝ) • e10, (4 / 5 : ℝ) • e10⟫ : ℝ) : EReal) -
          (charIndicator (closedBall (0 : Euc 1) 1) ((4 / 5 : ℝ) • e10) +
            ((1 * ((1 / 2 : ℝ) * ‖(4 / 5 : ℝ) • e10‖ ^ 2) : ℝ) : EReal)) ≤
        ((⟪(4 / 5 : ℝ) • e10, uB⟫ : ℝ) : EReal) -
          (charIndicator (closedBall (0 : Euc 1) 1) uB +
            ((1 * ((1 / 2 : ℝ) * ‖uB‖ ^ 2) : ℝ) : EReal)) at hmax45
      rw [charIndicator_of_mem hmem45, charIndicator_of_mem huB_mem, zero_add, zero_add,
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, euc1_inner_eq_mul,
        euc1_inner_eq_mul, euc1_norm_eq_abs, euc1_norm_eq_abs, sq_abs, sq_abs] at hmax45
      have he0 : e10 0 = 1 := by simp [e10, EuclideanSpace.single]
      simp only [PiLp.smul_apply, smul_eq_mul, he0, mul_one] at hmax45
      have huB0 : uB 0 = 4 / 5 := by nlinarith [sq_nonneg (uB 0 - 4 / 5)]
      rw [euc1_eq_smul uB, huB0]
    have hrw_eq : rw = e10 := by
      have hgw0 : MinimaxProblem.gradWAvg (fun i w _ ↦ (JComp i w).adjoint (S.K uBar)) wBar uBar =
          0 := by simp [MinimaxProblem.gradWAvg_apply, JComp]
      rw [hgw0, sub_zero, hwB] at hrw
      simpa only [id] using
        (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hconv (hb_deriv e10)).mp hrw
    have hru_eq : ru = -(4 / 5 : ℝ) • e10 := by
      rw [huStar, hFAvg] at hru
      simp only [S, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, sub_neg_eq_add]
        at hru
      set g := ru + (4 / 5 : ℝ) • e10
      have hmem_p : (4 / 5 : ℝ) • e10 + (1 / 5 : ℝ) • e10 ∈ closedBall (0 : Euc 1) 1 := by
        rw [← add_smul, mem_closedBall_zero_iff, norm_smul, norm_e10]; norm_num
      have hmem_m : (4 / 5 : ℝ) • e10 - (1 / 5 : ℝ) • e10 ∈ closedBall (0 : Euc 1) 1 := by
        rw [← sub_smul, mem_closedBall_zero_iff, norm_smul, norm_e10]; norm_num
      have hp := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc 1)) hru
        (by rw [charIndicator_of_mem hmem_p]; exact EReal.zero_ne_top)
      have hm := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc 1)) hru
        (by rw [charIndicator_of_mem hmem_m]; exact EReal.zero_ne_top)
      simp only [charIndicator_of_mem hmem45, charIndicator_of_mem hmem_p,
        charIndicator_of_mem hmem_m, EReal.toReal_zero, zero_add, add_sub_cancel_left,
        sub_sub_cancel_left, innerₗ_apply_apply] at hp hm
      rw [real_inner_smul_left] at hp; rw [inner_neg_left, real_inner_smul_left] at hm
      have hg0 : g 0 = 0 := by
        have hge : ⟪e10, g⟫ = g 0 := by
          rw [euc1_inner_eq_mul]; simp [e10, EuclideanSpace.single]
        rw [hge] at hp hm; linarith
      have hg_zero : g = 0 := by rw [euc1_eq_smul g, hg0, zero_smul]
      dsimp only [g] at hg_zero
      calc ru = (ru + (4 / 5 : ℝ) • e10) - (4 / 5 : ℝ) • e10 := by abel
        _ = -(4 / 5 : ℝ) • e10 := by rw [hg_zero, zero_sub, neg_smul]
    rw [hrw_eq, hru_eq, neg_smul, norm_neg, norm_smul, norm_e10]; norm_num

/-! ### Counterexample 4: Theorem B.1 Linear $Q_\gamma$ & Step Size (`SGM_supp_docs_part2.tex`) -/

/-- **Counterexample to $L_\Psi \le 2 Q_\gamma$ and $\eta = \frac{1}{8 Q_\gamma}$ (without
$\sqrt{\Lambda_0}$) in Theorem B.1 / Theorem 3.1** (`SGM_supp_docs_part2.tex` lines 455, 487, 499):
There exists a concrete `NLSetup 1 1 1 1` satisfying `AssumptionA0`, `AssumptionA1` ($M_F = 2$,
$L_F = 0$, $\|K\| = 1$), `AssumptionA2` ($\mu_h = 0$, $M_h = 1$), and `AssumptionA3` ($\Lambda_0 =
100$) at $\gamma = 1$, for which $Q_\gamma = 4$, $L_\Psi = 32 > 8 = 2 Q_\gamma$, and at $\eta =
\frac{1}{8 Q_\gamma} = \frac{1}{32}$ the step-size condition $4 L_{\Phi_\gamma}\eta + 8 L_\Psi
\Lambda_0 \eta^2 \le 1$ fails ($4 L_{\Phi_\gamma}\eta + 8 L_\Psi \Lambda_0 \eta^2 = \frac{51}{2}
> 1$). -/
theorem counterexample_alg1_linear_QGamma_and_step :
    ∃ (S : NLSetup 1 1 1 1) (JComp : Fin 1 → Euc 1 → (Euc 1 →L[ℝ] Euc 1)),
      let MF : ℝ := 2
      let LF : ℝ := 0
      let μh : ℝ := 0
      let Mh : ℝ := 1
      let γ : ℝ := 1
      let Λ₀ : ℝ := 100
      let Q : ℝ := MF ^ 2 * ‖S.K‖ ^ 2 / (μh + γ) + Mh * LF * ‖S.K‖
      let LPhi : ℝ := Mh * ‖S.K‖ * LF + MF ^ 2 * ‖S.K‖ ^ 2 / (μh + γ)
      let LPsi : ℝ := 2 * MF ^ 4 * ‖S.K‖ ^ 4 / (μh + γ) ^ 2 +
        2 * (2 * Mh ^ 2 * ‖S.K‖ ^ 2) * LF ^ 2
      let η : ℝ≥0 := 1 / 32
      S.toMinimaxProblem.AssumptionA0
        (fun _ _ u ↦ (2 : ℝ) • S.K u) (fun _ w _ ↦ S.K.adjoint (S.FAvg w)) ∧
      S.AssumptionA1 JComp (fun _ ↦ LF) (fun _ ↦ MF) 1 ∧
      S.toMinimaxProblem.AssumptionA2 μh Mh ∧
      (∃ Λ₁ : ℝ, S.toMinimaxProblem.AssumptionA3 (S.gradPhiGammaUpper JComp γ) η Λ₀ Λ₁) ∧
      (η : ℝ) = 1 / (8 * Q) ∧
      ¬ (LPsi ≤ 2 * Q) ∧
      ¬ (4 * LPhi * (η : ℝ) + 8 * LPsi * Λ₀ * (η : ℝ) ^ 2 ≤ 1) := by
  let S : NLSetup 1 1 1 1 := {
    FComp := fun _ w ↦ (2 : ℝ) • w
    K := ContinuousLinearMap.id ℝ (Euc 1)
    f := fun w ↦ ((2 * ‖w‖ : ℝ) : EReal)
    h := charIndicator (closedBall (0 : Euc 1) 1)
    hn := Nat.succ_pos 0
    hf := inGamma0_two_norm_euc1
    hh := inGamma0_closedBall_euc 1 zero_le_one
    b := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    gradB := id
    hb_deriv := hasFDerivAt_half_norm_sq
    hb_strong := strongConvexOn_half_norm_sq 1
  }
  let JComp : Fin 1 → Euc 1 → (Euc 1 →L[ℝ] Euc 1) := fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ _
  have hK_norm : ‖S.K‖ = 1 := ContinuousLinearMap.norm_id
  refine ⟨S, JComp, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact {
      psi0_bddBelow := nl_psi0_bddBelow_of_zero S
        (fun _ ↦ EReal.coe_nonneg.mpr (by positivity)) (by simp [S])
      hasFDerivAt_w := fun _ w u ↦
        (innerSL ℝ ((2 : ℝ) • S.K u)).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun w' ↦ by
            simp only [S, NLSetup.toMinimaxProblem_HComp, innerSL_apply_apply,
              real_inner_smul_left, ContinuousLinearMap.id_apply]
            exact congrArg (2 * ·) (real_inner_comm _ _))
      hasFDerivAt_u := fun _ w u ↦
        (innerSL ℝ (S.K.adjoint (S.FAvg w))).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun u' ↦ by
            simp [S, NLSetup.FAvg_apply, ContinuousLinearMap.adjoint_inner_left,
              real_inner_smul_left])
      concave_u := nl_concave_u S
    }
  · refine ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num, zero_lt_one, fun _ w ↦ ?_,
      fun _ _ _ ↦ by simp [JComp], fun _ _ ↦ ?_, fun _ ↦ by simp⟩
    · exact ((ContinuousLinearMap.id ℝ (Euc 1)).hasFDerivAt.const_smul (2 : ℝ)).congr_fderiv rfl
    · simp only [JComp, norm_smul, ContinuousLinearMap.norm_id]; norm_num
  · exact assumptionA2_closedBall_euc S.toMinimaxProblem zero_le_one (NLSetup.toMinimaxProblem_h S)
  · refine ⟨(1 + 99 : ℝ) / 99 * 2 ^ 2, ?_⟩
    have hA3 := S.toMinimaxProblem.assumptionA3_of_lipschitz (fReal := fun w ↦ 2 * ‖w‖)
      S.toMinimaxProblem_f
      (Mf := 2) (by norm_num)
      (fun w₁ w₂ ↦ by
        rw [show 2 * ‖w₁‖ - 2 * ‖w₂‖ = 2 * (‖w₁‖ - ‖w₂‖) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w₁ w₂) (by norm_num))
      (ν := 99) (by norm_num) (S.gradPhiGammaUpper JComp 1)
      (η := 1 / 32) (by norm_num)
    simpa only [show (1 : ℝ) + 99 = 100 by norm_num] using hA3
  · rw [hK_norm]; push_cast; norm_num
  · rw [hK_norm]; norm_num
  · rw [hK_norm]; push_cast; norm_num

/-! ### Counterexample 5: Lemmas C.2 & C.3 $\nabla\Phi_0$ Mismatch (`SGM_supp_docs_part3.tex`) -/

/-- **Counterexample to replacing $\|\nabla_u \mathcal{H}(w, u_0^*(w))\|^2$ with
$\|\nabla\Phi_0(w)\|^2$ in Lemmas C.2 and C.3** (`SGM_supp_docs_part3.tex` lines 124, 142, 193):
There exists a $2$-sample `MinimaxProblem 1 2 2` ($p = 1, q = 2, n = 2$) satisfying `AssumptionA0`,
`AssumptionA2` ($\mu_h = 0, M_h = 1$), and `AssumptionA3_NC` ($\mu_H = 1, L_u = 9, \Theta_u = 0,
\sigma_u = 0$) with $\nabla\Phi_0(w) = 0$, such that for $\hat{\eta} = 2/9$ ($L_u \hat{\eta} = 2
\le n$):
1. $\|u_1^{s*} - u_0^*(0)\|^2 > 2\hat{\eta}^2 [(\Theta_u + 1)\|\nabla\Phi_0(0)\|^2 + \sigma_u^2]$
   (refuting literal Lemma C.2, `\eqref{eq:SGM2_bound_ut_dist2}`), and
2. starting from $\widetilde{u}_0 = u_0^*(0)$ ($S = 1$), the single-epoch output $\widetilde{u}_1$
   satisfies $\|\widetilde{u}_1 - u_0^*(0)\|^2 > 0 = \text{literal RHS of Lemma C.3}$
   (`\eqref{eq:SGM2_key_est_for_ut2c}`). -/
theorem counterexample_alg2_lower_shuffling_phi0_grad_mismatch :
    ∃ (P : MinimaxProblem 1 2 2) (gradW : Fin 2 → Euc 1 → Euc 2 → Euc 1)
      (gradU : Fin 2 → Euc 1 → Euc 2 → Euc 2),
      let ηHat : ℝ≥0 := 2 / 9
      P.AssumptionA0 gradW gradU ∧
      P.AssumptionA2 0 1 ∧
      AssumptionA3_NC P gradW gradU 1 1 9 0 0 0 0 ∧
      (9 : ℝ) * (ηHat : ℝ) ≤ 2 ∧
      P.gradPhi0 gradW 0 = 0 ∧
      ¬ (‖P.alg2LowerStarSeq gradU ηHat 0 1 1 - P.u0Star 0‖ ^ 2 ≤
          2 * (ηHat : ℝ) ^ 2 * ((0 + 1) * ‖P.gradPhi0 gradW 0‖ ^ 2 + 0 ^ 2)) ∧
      ¬ (‖P.alg2LowerShufflingEpoch gradU ηHat 0 1 (P.u0Star 0) - P.u0Star 0‖ ^ 2 ≤
          (1 / (1 + 2 * (0 : ℝ) * (ηHat : ℝ))) ^ 1 *
              (1 - (1 : ℝ) * (ηHat : ℝ) / 2) ^ (2 * 1) * ‖P.u0Star 0 - P.u0Star 0‖ ^ 2 +
            (2 * (9 : ℝ) / 2) * alg2CS 2 0 1 ηHat 1 * (ηHat : ℝ) ^ 3 *
              ((0 + 1) * ‖P.gradPhi0 gradW 0‖ ^ 2 + 0 ^ 2)) := by
  let H0 : Euc 2 → ℝ := fun u ↦
    15 * u 0 - 4 * u 1 - (1 / 2 : ℝ) * ‖u‖ ^ 2 - 2 * (u 0 - u 1) ^ 2
  let gU0 : Euc 2 → Euc 2 := fun u ↦
    (15 - 5 * u 0 + 4 * u 1) • e20 + (-4 + 4 * u 0 - 5 * u 1) • e21
  have hgU_deriv : ∀ u : Euc 2, HasFDerivAt H0 (innerSL ℝ (gU0 u)) u := fun u ↦ by
    have hd0 : HasFDerivAt (fun z : Euc 2 ↦ z 0) (innerSL ℝ e20) u :=
      hasFDerivAt_coord_idx 0 u
    have hd1 : HasFDerivAt (fun z : Euc 2 ↦ z 1) (innerSL ℝ e21) u :=
      hasFDerivAt_coord_idx 1 u
    have hnsq : HasFDerivAt (fun z : Euc 2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ u) u :=
      hasFDerivAt_half_norm_sq u
    have hdiff_sq : HasFDerivAt (fun z : Euc 2 ↦ 2 * (z 0 - z 1) ^ 2)
        ((4 * (u 0 - u 1)) • (innerSL ℝ e20 - innerSL ℝ e21)) u := by
      have hp := ((hd0.sub hd1).pow 2).const_mul 2
      refine hp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, sub_apply, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
        innerSL_apply_apply]
      ring
    refine (((hd0.const_mul 15).sub (hd1.const_mul 4)).sub hnsq |>.sub hdiff_sq).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [gU0, e20, e21, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    norm_num; ring
  have hsc_H0 : StrongConcaveOn univ 1 H0 := by
    rw [strongConcaveOn_iff_convex, ← neg_convexOn_iff]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [Pi.neg_apply, H0, smul_eq_mul, euc2_norm_sq, PiLp.add_apply, PiLp.smul_apply]
    have hb_eq : b = 1 - a := by linarith only [hab]
    rw [hb_eq, ← sub_nonneg]
    convert mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ha)
      (show 0 ≤ 1 - a by linarith only [hb, hb_eq]))
      (sq_nonneg ((x 0 - x 1) - (y 0 - y 1))) using 1
    ring
  let P : MinimaxProblem 1 2 2 := {
    HComp := fun _ _ u ↦ H0 u
    f := fun _ ↦ 0
    h := charIndicator (closedBall (0 : Euc 2) 1)
    hn := by decide
    hf := inGamma0_zero_euc 1
    hh := inGamma0_closedBall_euc 2 zero_le_one
  }
  let gradW : Fin 2 → Euc 1 → Euc 2 → Euc 1 := fun _ _ _ ↦ 0
  let gradU : Fin 2 → Euc 1 → Euc 2 → Euc 2 := fun _ _ u ↦ gU0 u
  have hA0 : P.AssumptionA0 gradW gradU := {
    psi0_bddBelow := ⟨0, fun w ↦ by
      rw [MinimaxProblem.Psi0_apply, show P.f w = 0 from rfl, add_zero, MinimaxProblem.Phi0_apply]
      refine le_iSup_of_le 0 ?_
      simp [P, H0, MinimaxProblem.HAvg_apply]⟩
    hasFDerivAt_w := fun _ w u ↦ (hasFDerivAt_const (H0 u) w).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [gradW])
    hasFDerivAt_u := fun _ _ u ↦ hgU_deriv u
    concave_u := fun _ _ ↦ strongConcaveOn_zero.mp (hsc_H0.mono zero_le_one)
  }
  have hA2 : P.AssumptionA2 0 1 := assumptionA2_closedBall_euc P zero_le_one rfl
  have hNC : AssumptionA3_NC P gradW gradU 1 1 9 0 0 0 0 := {
    muH_nonneg := zero_le_one, Lw_nonneg := zero_le_one, Lu_nonneg := by norm_num
    thetaW_nonneg := le_rfl, sigmaW_nonneg := le_rfl, thetaU_nonneg := le_rfl
    sigmaU_nonneg := le_rfl, strongConcave_u := fun _ _ ↦ hsc_H0
    lipschitz_grad := fun _ w₁ u₁ w₂ u₂ ↦ by
      simp only [gradW, gradU, gU0, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
      rw [euc2_norm_sq, euc2_norm_sq]
      simp only [e20, e21, EuclideanSpace.single, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, smul_eq_mul]
      norm_num
      nlinarith [sq_nonneg ‖w₁ - w₂‖, sq_nonneg ((u₁ 0 - u₂ 0) + (u₁ 1 - u₂ 1))]
    variance_w := fun _ _ ↦ by simp [gradW, MinimaxProblem.gradWAvg_apply]
    variance_u := fun w u ↦ by
      have havg : MinimaxProblem.gradUAvg gradU w u = gU0 u := by
        rw [MinimaxProblem.gradUAvg_apply, Fin.sum_univ_two]
        dsimp only [gradU]
        ext j; fin_cases j <;>
          simp only [PiLp.smul_apply, PiLp.add_apply, Nat.cast_ofNat, smul_eq_mul] <;> ring
      rw [havg]; simp [gradU]
  }
  have huStar : P.u0Star 0 = e20 := by
    refine P.u0Star_eq_of_isLowerArgmax hA0 hNC hA2.strongConvex (by norm_num) ?_
    rw [P.isLowerArgmax_iff_gradU_mem_subdifferential hA0, TauCeti.mem_subdifferential_iff]
    have he20_mem : e20 ∈ closedBall (0 : Euc 2) 1 := by rw [mem_closedBall_zero_iff, norm_e20]
    refine ⟨P.hh.ne_bot _,
      by rw [show P.h e20 = charIndicator (closedBall (0 : Euc 2) 1) e20 from rfl,
          charIndicator_of_mem he20_mem]; exact EReal.zero_ne_top, fun z ↦ ?_⟩
    by_cases hz_mem : z ∈ closedBall (0 : Euc 2) 1
    · have hz0_le : z 0 ≤ 1 := (le_abs_self (z 0)).trans <| by
        have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz_mem]
        rw [euc2_norm_sq] at h1
        simpa [sq_abs] using (sq_le_one_iff_abs_le_one (z 0)).mp (by nlinarith [sq_nonneg (z 1)])
      simp only [P, charIndicator_of_mem he20_mem, charIndicator_of_mem hz_mem, zero_add,
        innerₗ_apply_apply]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hg_e20 : MinimaxProblem.gradUAvg gradU 0 e20 = (10 : ℝ) • e20 := by
        ext j; fin_cases j <;>
          simp [MinimaxProblem.gradUAvg_apply, gradU, gU0, e20, e21,
            EuclideanSpace.single]; norm_num
      rw [hg_e20, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [e20, EuclideanSpace.single, PiLp.sub_apply, PiLp.single_apply,
        RCLike.inner_apply, conj_trivial]
      norm_num; linarith
    · change charIndicator (closedBall (0 : Euc 2) 1) e20 + _ ≤
        charIndicator (closedBall (0 : Euc 2) 1) z
      rw [charIndicator_of_notMem hz_mem]; exact le_top
  have hgPhi0 : P.gradPhi0 gradW 0 = 0 := by
    rw [MinimaxProblem.gradPhi0_apply]; simp [MinimaxProblem.gradWAvg_apply, gradW]
  refine ⟨P, gradW, gradU, hA0, hA2, hNC, by push_cast; norm_num, hgPhi0, ?_, ?_⟩
  · rw [hgPhi0]
    have href : P.alg2LowerStarSeq gradU (2 / 9) 0 1 1 - P.u0Star 0 = (10 / 9 : ℝ) • e20 := by
      rw [P.alg2LowerStarSeq_succ gradU (2 / 9) 0 1 (by decide), P.alg2LowerStarSeq_zero, huStar]
      ext j; fin_cases j <;> simp [gradU, gU0, e20, e21, EuclideanSpace.single]; norm_num
    rw [href, norm_smul, norm_e20]; push_cast; norm_num
  · rw [huStar, sub_self, norm_zero, hgPhi0]
    intro hle
    have hrhs0 : (1 / (1 + 2 * (0 : ℝ) * ((2 / 9 : ℝ≥0) : ℝ))) ^ 1 *
          (1 - (1 : ℝ) * ((2 / 9 : ℝ≥0) : ℝ) / 2) ^ (2 * 1) * (0 : ℝ) ^ 2 +
        (2 * (9 : ℝ) / 2) * alg2CS 2 0 1 (2 / 9) 1 * ((2 / 9 : ℝ≥0) : ℝ) ^ 3 *
          ((0 + 1) * ‖(0 : Euc 1)‖ ^ 2 + 0 ^ 2) = 0 := by simp
    rw [hrhs0] at hle
    have heq : P.alg2LowerShufflingEpoch gradU (2 / 9) 0 1 e20 = e20 := sub_eq_zero.mp <|
      norm_eq_zero.mp <| by
        nlinarith [norm_nonneg (P.alg2LowerShufflingEpoch gradU (2 / 9) 0 1 e20 - e20)]
    rw [MinimaxProblem.alg2LowerShufflingEpoch_apply] at heq
    have hmem := (eq_proximalOp_iff_mem_subdifferential P.hh.isProperPotential
      P.hh.convex_epigraph P.hh.lowerSemicontinuous (by norm_num : (0 : ℝ≥0) < 2 / 9)).mp heq.symm
    let zPyth : Euc 2 := (12 / 13 : ℝ) • e20 + (5 / 13 : ℝ) • e21
    have hz_mem : zPyth ∈ closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖zPyth‖ ^ 2 = 1 := by
        rw [euc2_norm_sq]; simp [zPyth, e20, e21, EuclideanSpace.single]; norm_num
      nlinarith [norm_nonneg zPyth]
    have he20_mem : e20 ∈ closedBall (0 : Euc 2) 1 := by rw [mem_closedBall_zero_iff, norm_e20]
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc 2)) hmem
      (by rw [show P.h zPyth = charIndicator (closedBall (0 : Euc 2) 1) zPyth from rfl,
          charIndicator_of_mem hz_mem]; exact EReal.zero_ne_top)
    simp only [P, charIndicator_of_mem he20_mem, charIndicator_of_mem hz_mem, EReal.toReal_zero,
      zero_add, innerₗ_apply_apply] at hsub
    set u2 := MinimaxProblem.alg2LowerShufflingInner gradU (2 / 9) 0 1 e20 ⟨2, by decide⟩
    have hu2 : u2 = (211 / 81 : ℝ) • e20 + (40 / 81 : ℝ) • e21 := by
      dsimp only [u2]
      rw [show (⟨2, by decide⟩ : Fin 3) = (⟨1, by decide⟩ : Fin 2).succ from rfl,
        MinimaxProblem.alg2LowerShufflingInner_succ,
        show (⟨1, by decide⟩ : Fin 2).castSucc = (⟨0, by decide⟩ : Fin 2).succ from rfl,
        MinimaxProblem.alg2LowerShufflingInner_succ,
        show (⟨0, by decide⟩ : Fin 2).castSucc = 0 from rfl,
        MinimaxProblem.alg2LowerShufflingInner_zero]
      ext j; fin_cases j <;> simp [gradU, gU0, e20, e21, EuclideanSpace.single] <;> norm_num
    rw [hu2, PiLp.inner_apply, Fin.sum_univ_two] at hsub
    simp [zPyth, e20, e21, EuclideanSpace.single] at hsub
    norm_num at hsub

/-! ### Counterexample 6: Lemma C.6 & Theorem C.1 Floor / Factor-of-4 (`SGM_supp_docs_part3.tex`) -/

/-- **Counterexample to floor $S = \lfloor \cdot \rfloor$ and $\frac{M_\omega(\eta)}{2\hat{\eta}}$
formula in Lemma C.6 & Theorem C.1** (`SGM_supp_docs_part3.tex` lines 631, 644, 685):
There exists a `MinimaxProblem 1 1 1` satisfying `AssumptionA0`, `AssumptionA2` ($\mu_h = 0, M_h =
2$), `AssumptionA3_NC` ($\mu_H = L_w = 1, L_u = 5 / 4, \Theta_w = \sigma_w = 0$), and `AssumptionA3`
($\Lambda_0 = 1, \Lambda_1 = 0$), such that:
1. For $\omega = 1$, $\hat{\eta} = 1/10$, $\eta = 1/100$, the printed epoch count
   $S = \bigl\lfloor \frac{M_1(\eta)}{2\hat{\eta}}(\mu_h + \frac{4\mu_H L_u}{L_u + \mu_H})^{-1}
   \bigr\rfloor = 2$ violates the contraction condition of Lemma C.6
   (`(1 - 2 L_u μ_H ηHat / (L_u + μ_H))^S * (1 + ω + ...) > ω`), and
2. For $\omega = 2$, $\hat{\eta} = 1/2$, $\eta = 1/100$, the floor formula gives $S = 0$, at which
   the one-epoch Lyapunov bound of Lemma C.6 strictly fails along the trajectory from
   $(w_0, u_0) = (0, e_0)$. -/
theorem counterexample_alg2_semi_floor_and_one_epoch :
    ∃ (P : MinimaxProblem 1 1 1) (gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1)
      (gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1),
      let u0 : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
      P.AssumptionA0 gradW gradU ∧
      P.AssumptionA2 0 2 ∧
      AssumptionA3_NC P gradW gradU 1 1 (5 / 4) 0 0 0 0 ∧
      (∀ {η : ℝ≥0}, 0 < η → P.AssumptionA3 (P.gradPhi0 gradW) η 1 0) ∧
      P.f 0 ≠ ⊤ ∧
      P.h u0 ≠ ⊤ ∧
      (let η : ℝ≥0 := 1 / 100
       let ηHat1 : ℝ≥0 := 1 / 10
       let M1 : ℝ := 1 / 1 + (1 * (5 / 4) ^ 2 * (5 / 4) ^ 2 + 2 * 1 ^ 2 / 1) * (η : ℝ) ^ 2
       Nat.floor (M1 / (2 * (ηHat1 : ℝ)) * (0 + 4 * 1 * (5 / 4) / (5 / 4 + 1))⁻¹) = 2 ∧
       ¬ ((1 / (1 + 2 * (0 : ℝ) * (ηHat1 : ℝ))) ^ 2 *
           (1 - 2 * (5 / 4) * 1 * (ηHat1 : ℝ) / (5 / 4 + 1)) ^ 2 *
           (1 + 1 + 2 * 1 ^ 2 * (5 / 4) ^ 2 * (5 / 4) ^ 2 * (η : ℝ) ^ 2 +
             4 * 1 ^ 2 * (η : ℝ) ^ 2) ≤ 1)) ∧
      (let η : ℝ≥0 := 1 / 100
       let ηHat2 : ℝ≥0 := 1 / 2
       let M2 : ℝ := 1 / 2 + (2 * (5 / 4) ^ 2 * (5 / 4) ^ 2 + 2 * 1 ^ 2 / 2) * (η : ℝ) ^ 2
       let uNext := P.alg2LowerGD gradU ηHat2 0 0 u0
       let wNext := P.alg2UpperShufflingEpoch gradW η uNext 1 0
       Nat.floor (M2 / (2 * (ηHat2 : ℝ)) * (0 + 4 * 1 * (5 / 4) / (5 / 4 + 1))⁻¹) = 0 ∧
       ¬ (P.Phi0Real wNext + (P.f wNext).toReal +
             (2 * (5 / 4) ^ 2 * (η : ℝ) / 2) * ‖uNext - P.u0Star wNext‖ ^ 2 ≤
           P.Phi0Real 0 + (P.f 0).toReal +
             (2 * (5 / 4) ^ 2 * (η : ℝ) / 2) * ‖u0 - P.u0Star 0‖ ^ 2)) := by
  let P : MinimaxProblem 1 1 1 := {
    HComp := fun _ w u ↦ (1 / 4 : ℝ) * w 0 * u 0 - (1 / 2 : ℝ) * ‖u‖ ^ 2
    f := fun _ ↦ 0
    h := charIndicator (closedBall (0 : Euc 1) 2)
    hn := Nat.succ_pos 0
    hf := inGamma0_zero_euc 1
    hh := inGamma0_closedBall_euc 1 (by norm_num)
  }
  let gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ ((1 / 4 : ℝ) * u 0) • e10
  let gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ w u ↦ ((1 / 4 : ℝ) * w 0) • e10 - u
  have hsc_u : ∀ w : Euc 1, StrongConcaveOn univ 1 (fun u ↦ P.HComp 0 w u) := fun w ↦ by
    simpa only [P, add_zero, mul_assoc] using
      strongConcaveOn_affine_sub_half_norm_sq ((1 / 4 : ℝ) * w 0) 0
  have hA0 : P.AssumptionA0 gradW gradU := {
    psi0_bddBelow := ⟨0, fun w ↦ by
      rw [MinimaxProblem.Psi0_apply, show P.f w = 0 from rfl, add_zero, MinimaxProblem.Phi0_apply]
      refine le_iSup_of_le 0 ?_; simp [P, MinimaxProblem.HAvg_apply]⟩
    hasFDerivAt_w := fun _ w u ↦
      ((((hasFDerivAt_coord_idx 0 w).const_mul (1 / 4 : ℝ)).mul_const (u 0)).sub_const
        _).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
          simp [gradW, e10, innerSL_apply_apply]; ring)
    hasFDerivAt_u := fun _ w u ↦ by
      exact (((hasFDerivAt_coord_idx 0 u).const_mul ((1 / 4 : ℝ) * w 0)).sub
        (hasFDerivAt_half_norm_sq u)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
          simp [gradU, e10, innerSL_apply_apply])
    concave_u := fun _ w ↦ strongConcaveOn_zero.mp ((hsc_u w).mono zero_le_one)
  }
  have hA2 : P.AssumptionA2 0 2 := assumptionA2_closedBall_euc P (by norm_num) rfl
  have hNC : AssumptionA3_NC P gradW gradU 1 1 (5 / 4) 0 0 0 0 := {
    muH_nonneg := zero_le_one, Lw_nonneg := zero_le_one, Lu_nonneg := by norm_num
    thetaW_nonneg := le_rfl, sigmaW_nonneg := le_rfl, thetaU_nonneg := le_rfl
    sigmaU_nonneg := le_rfl, strongConcave_u := fun _ w ↦ hsc_u w
    lipschitz_grad := fun _ w₁ u₁ w₂ u₂ ↦ by
      simp only [gradW, gradU, euc1_norm_eq_abs, sq_abs]
      have he0 : e10 0 = 1 := by simp [e10, EuclideanSpace.single]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one]; norm_num
      nlinarith [sq_nonneg (w₁ 0 - w₂ 0), sq_nonneg (u₁ 0 - u₂ 0),
        sq_nonneg ((w₁ 0 - w₂ 0) + (u₁ 0 - u₂ 0))]
    variance_w := fun _ _ ↦ by simp [MinimaxProblem.gradWAvg_apply]
    variance_u := fun _ _ ↦ by simp [MinimaxProblem.gradUAvg_apply]
  }
  have huStar_smul : ∀ c : ℝ, |c| ≤ 8 → P.u0Star (c • e10) = (c / 4) • e10 := fun c hc ↦ by
    refine P.u0Star_eq_of_isLowerArgmax hA0 hNC hA2.strongConvex (by norm_num) ?_
    rw [P.isLowerArgmax_iff_gradU_mem_subdifferential hA0]
    have hmem_c : (c / 4) • e10 ∈ closedBall (0 : Euc 1) 2 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_e10, mul_one, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith
    have hg0 : MinimaxProblem.gradUAvg gradU (c • e10) ((c / 4) • e10) = 0 := by
      ext j; fin_cases j; simp [MinimaxProblem.gradUAvg_apply, gradU, e10, EuclideanSpace.single]
      ring
    rw [hg0]; exact zero_mem_subdifferential_charIndicator hmem_c
  have hm_u0 : e10 ∈ closedBall (0 : Euc 1) 2 := by
    rw [mem_closedBall_zero_iff, norm_e10]; norm_num
  refine ⟨P, gradW, gradU, hA0, hA2, hNC, fun {η} hη ↦ ?_, by simp [P],
    by rw [show P.h (EuclideanSpace.single 0 (1 : ℝ)) =
        charIndicator (closedBall (0 : Euc 1) 2) e10 from rfl,
      charIndicator_of_mem hm_u0]; exact EReal.zero_ne_top, ?_, ?_⟩
  · refine ⟨le_rfl, le_rfl, fun w _ ↦ ?_⟩
    rw [MinimaxProblem.gradMapping_apply,
      show P.f = fun _ : Euc 1 ↦ (0 : EReal) from rfl, proximalOp_zero_euc hη,
      show w - (w - (η : ℝ) • P.gradPhi0 gradW w) = (η : ℝ) • P.gradPhi0 gradW w by abel,
      smul_smul, inv_mul_cancel₀ (NNReal.coe_pos.mpr hη).ne', one_smul, one_mul, add_zero]
  · dsimp only; exact ⟨by rw [Nat.floor_eq_iff (by push_cast; norm_num)]; push_cast; norm_num,
      by push_cast; norm_num⟩
  · dsimp only
    refine ⟨by rw [Nat.floor_eq_iff (by push_cast; norm_num)]; push_cast; norm_num, ?_⟩
    · set uNext := P.alg2LowerGD gradU (1 / 2) 0 0 e10
      set wNext := P.alg2UpperShufflingEpoch gradW (1 / 100) uNext 1 0
      change ¬ (P.Phi0Real wNext + (P.f wNext).toReal +
            (2 * (5 / 4) ^ 2 * ((1 / 100 : ℝ≥0) : ℝ) / 2) * ‖uNext - P.u0Star wNext‖ ^ 2 ≤
          P.Phi0Real 0 + (P.f 0).toReal +
            (2 * (5 / 4) ^ 2 * ((1 / 100 : ℝ≥0) : ℝ) / 2) * ‖e10 - P.u0Star 0‖ ^ 2)
      have huN : uNext = e10 := P.alg2LowerGD_zero gradU (1 / 2) 0 e10
      have hwN : wNext = (-1 / 400 : ℝ) • e10 := by
        dsimp only [wNext]; rw [huN, MinimaxProblem.alg2UpperShufflingEpoch_apply]
        rw [show P.f = fun _ : Euc 1 ↦ (0 : EReal) from rfl, proximalOp_zero_euc (by norm_num),
          show (⟨1, by decide⟩ : Fin 2) = (0 : Fin 1).succ from rfl,
          MinimaxProblem.alg2UpperShufflingInner_succ, Fin.castSucc_zero,
          MinimaxProblem.alg2UpperShufflingInner_zero]
        ext j; fin_cases j; simp [gradW, e10, EuclideanSpace.single]; norm_num
      have hu0_0 : P.u0Star 0 = 0 := by simpa using huStar_smul 0 (by norm_num)
      have hu0_wN : P.u0Star wNext = (-1 / 1600 : ℝ) • e10 := by
        rw [hwN, huStar_smul (-1 / 400 : ℝ) (by norm_num)]; congr 1; norm_num
      have hPhi_0 : P.Phi0Real 0 = 0 := by
        rw [P.Phi0Real_eq hA0 hNC hA2.strongConvex (by norm_num) 0, hu0_0]
        simp [P, MinimaxProblem.HAvg_apply]
      have hPhi_wN : P.Phi0Real wNext = 1 / 5120000 := by
        rw [P.Phi0Real_eq hA0 hNC hA2.strongConvex (by norm_num) wNext, hu0_wN, hwN]
        have hm : (-1 / 1600 : ℝ) • e10 ∈ closedBall (0 : Euc 1) 2 := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_e10]; norm_num
        rw [show P.h ((-1 / 1600 : ℝ) • e10) =
            charIndicator (closedBall (0 : Euc 1) 2) ((-1 / 1600 : ℝ) • e10) from rfl,
          charIndicator_of_mem hm, EReal.toReal_zero, sub_zero]
        simp only [P, MinimaxProblem.HAvg_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
          norm_smul, norm_e10]
        have he0 : e10 0 = 1 := by simp [e10, EuclideanSpace.single]
        simp only [PiLp.smul_apply, smul_eq_mul, he0]; norm_num
      rw [hPhi_wN, hPhi_0, huN, hu0_wN, hu0_0, sub_zero,
        show e10 - (-1 / 1600 : ℝ) • e10 = (1601 / 1600 : ℝ) • e10 by
          ext j; fin_cases j; simp [e10, EuclideanSpace.single]; norm_num,
        norm_smul, norm_e10]
      simp only [P, EReal.toReal_zero]; push_cast; norm_num

/-! ### Counterexample 7: Lemma C.8(a) Factor-of-4 (`SGM_supp_docs_part5.tex` line 57) -/

/-- **Counterexample to $2\mu_\psi\|\widehat{u}_t - u_0^*(w)\|^2 \le \psi(w, \widehat{u}_t) -
\psi(w, u_0^*(w))$ in Lemma C.8(a)** (`SGM_supp_docs_part5.tex` line 57,
`\eqref{eq:SGM3_key_properties_of_psi_p1}`):
There exists a `MinimaxProblem 1 1 1` satisfying `AssumptionA0`, `AssumptionA2` ($\mu_h = 0, M_h =
2$), and `AssumptionA3_NC` ($\mu_H = L_u = 1$) with $\mu_\psi = \mu_H + \mu_h = 1$, such that for
$\widetilde{u}_{t-1} = 2 e_0 \in \mathrm{dom}(h)$ and $\hat{\eta} = 1/2$ ($(L_u + \mu_H)\hat{\eta}
= 1 \le 2$), the proximal-gradient iterate $\widehat{u}_t := \mathrm{alg2LowerGDStep}$ satisfies
$$2\mu_\psi\|\widehat{u}_t - u_0^*(0)\|^2 = 2 > \frac{1}{2} = \psi(0, \widehat{u}_t) - \psi(0,
  u_0^*(0)).$$ -/
theorem counterexample_psi_quadratic_growth_factor_four :
    ∃ (P : MinimaxProblem 1 1 1) (gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1)
      (gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1) (uPrev : Euc 1),
      let ηHat : ℝ≥0 := 1 / 2
      let uHat := P.alg2LowerGDStep gradU ηHat 0 uPrev
      P.AssumptionA0 gradW gradU ∧
      P.AssumptionA2 0 2 ∧
      AssumptionA3_NC P gradW gradU 1 0 1 0 0 0 0 ∧
      P.h uPrev ≠ ⊤ ∧
      ((1 : ℝ) + 1) * (ηHat : ℝ) ≤ 2 ∧
      ¬ (2 * (1 + 0) * ‖uHat - P.u0Star 0‖ ^ 2 ≤
          P.psiLowerReal 0 uHat - P.psiLowerReal 0 (P.u0Star 0)) := by
  let P := negHalfNormSqProblem
  let gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ _ ↦ 0
  let gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ -u
  obtain ⟨hA0, hA2, hNC, hu0⟩ := negHalfNormSq_spec
  have huPrev_mem : (2 : ℝ) • e10 ∈ closedBall (0 : Euc 1) 2 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_e10]; norm_num
  have hm1 : e10 ∈ closedBall (0 : Euc 1) 2 := by
    rw [mem_closedBall_zero_iff, norm_e10]; norm_num
  have huHat : P.alg2LowerGDStep gradU (1 / 2) 0 ((2 : ℝ) • e10) = e10 := by
    rw [MinimaxProblem.alg2LowerGDStep_apply]
    have harg : (2 : ℝ) • e10 + ((1 / 2 : ℝ≥0) : ℝ) •
        MinimaxProblem.gradUAvg gradU 0 ((2 : ℝ) • e10) = e10 := by
      ext j; fin_cases j; simp [MinimaxProblem.gradUAvg_apply, gradU, e10, EuclideanSpace.single]
      norm_num
    rw [harg]; exact negHalfNormSq_prox_of_mem (by norm_num) hm1
  refine ⟨P, gradW, gradU, (2 : ℝ) • e10, hA0, hA2, hNC,
    by rw [show P.h ((2 : ℝ) • e10) = charIndicator (closedBall (0 : Euc 1) 2) ((2 : ℝ) • e10)
         from rfl, charIndicator_of_mem huPrev_mem]; exact EReal.zero_ne_top,
    by push_cast; norm_num, ?_⟩
  rw [huHat, hu0, sub_zero, norm_e10]
  have hm0 : (0 : Euc 1) ∈ closedBall (0 : Euc 1) 2 := mem_closedBall_self (by norm_num)
  simp only [MinimaxProblem.psiLowerReal_apply, P, negHalfNormSqProblem,
    MinimaxProblem.HAvg_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
    charIndicator_of_mem hm1, charIndicator_of_mem hm0, EReal.toReal_zero, add_zero, norm_e10,
    norm_zero]
  norm_num

/-! ### Counterexample 8: Lemma A.1(a) Lipschitz Converse (`SGM_supp_docs_part1.tex`) -/

/-- **Counterexample to the general-$K$ converse in Lemma A.1 (`le:psi_eta_pro1`)(a)**
(`suppdocs/SGM_supp_docs_part1.tex` line 80):
There exists a non-degenerate `NLSetup 1 2 2 1` with $K(u) = u_0 e_0$ ($K \neq 0$, $\|K\| = 1$),
$F_0(w) = w_0 e_0$, $f \equiv 0$, $h = \delta_{\{u \in \mathbb{R}^2 : |u_0| \le 1\}}$, and
$b(u) = \frac{1}{2}\|u\|^2$ satisfying `AssumptionA0` (with nonzero gradients $\nabla_w
\mathcal{H}_0$, $\nabla_u \mathcal{H}_0$ and $\Phi_0(w) = |w_0| \ge 0$), `AssumptionA1`
($L_F = 0$, $M_F = 1$, $\sigma_J = 1$), and $\mu_h = 0$-strong convexity of $h$, such that
$K(\mathrm{dom}(h))$ is bounded so $\phi_1$ is $(1 \cdot \|K\|)$-Lipschitz ($M_h = 1$), yet
$\mathrm{dom}(h)$ is unbounded (along $e_1$). Contrast with the repaired $K = \mathrm{id}$
equivalence `NLSetup.phiGammaReal_lipschitz_iff_of_id`. -/
theorem counterexample_phiGamma_lipschitz_converse_general_K :
    ∃ (S : NLSetup 1 2 2 1) (JComp : Fin 1 → Euc 1 → (Euc 1 →L[ℝ] Euc 2))
      (gradW : Fin 1 → Euc 1 → Euc 2 → Euc 1) (gradU : Fin 1 → Euc 1 → Euc 2 → Euc 2),
      S.K ≠ 0 ∧
      gradW ≠ 0 ∧
      gradU ≠ 0 ∧
      S.toMinimaxProblem.AssumptionA0 gradW gradU ∧
      S.AssumptionA1 JComp (fun _ ↦ 0) (fun _ ↦ 1) 1 ∧
      IsStronglyConvexWith 0 S.h ∧
      (∃ Mh : ℝ, 0 ≤ Mh ∧ ∀ v₁ v₂ : Euc 2,
        |S.phiGammaReal 1 v₁ - S.phiGammaReal 1 v₂| ≤ (Mh * ‖S.K‖) * ‖v₁ - v₂‖) ∧
      ¬ ∃ Mh : ℝ, ∀ u : Euc 2, S.h u ≠ ⊤ → ‖u‖ ≤ Mh := by
  let HSet : Set (Euc 2) := {u : Euc 2 | |u 0| ≤ 1}
  have hH_conv : Convex ℝ HSet := by
    intro x hx y hy a b ha hb hab
    change |((a • x + b • y) 0)| ≤ 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hH_in : InGamma0 (charIndicator HSet) :=
    inGamma0_charIndicator_iff.mpr
      ⟨⟨0, by simp [HSet]⟩, isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const, hH_conv⟩
  let S : NLSetup 1 2 2 1 := {
    FComp := fun _ w ↦ (w 0) • e20
    K := (EuclideanSpace.proj (0 : Fin 2)).smulRight e20
    f := 0
    h := charIndicator HSet
    hn := Nat.succ_pos 0
    hf := inGamma0_zero_euc 1
    hh := hH_in
    b := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    gradB := id
    hb_deriv := hasFDerivAt_half_norm_sq
    hb_strong := strongConvexOn_half_norm_sq 2
  }
  let JComp : Fin 1 → Euc 1 → (Euc 1 →L[ℝ] Euc 2) :=
    fun _ _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight e20
  let gradW : Fin 1 → Euc 1 → Euc 2 → Euc 1 := fun _ _ u ↦ (u 0) • e10
  let gradU : Fin 1 → Euc 1 → Euc 2 → Euc 2 := fun _ w _ ↦ (w 0) • e20
  have hK_apply : ∀ u : Euc 2, S.K u = (u 0) • e20 := fun u ↦ by
    simp [S, ContinuousLinearMap.smulRight_apply]
  have hH_eq : ∀ i : Fin 1, ∀ w : Euc 1, ∀ u : Euc 2,
      S.toMinimaxProblem.HComp i w u = w 0 * u 0 := by
    intro _ w u
    rw [NLSetup.toMinimaxProblem_HComp, show S.FComp _ w = (w 0) • e20 from rfl, hK_apply,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e20]; ring
  have hK_norm : ‖S.K‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_) ?_
    · rw [hK_apply, norm_smul, norm_e20, mul_one, one_mul]; exact PiLp.norm_apply_le u 0
    · have h1 := S.K.le_opNorm e20
      rw [hK_apply, show e20 0 = 1 by simp [e20, EuclideanSpace.single], one_smul, norm_e20,
        mul_one] at h1; exact h1
  have hA0 : S.toMinimaxProblem.AssumptionA0 gradW gradU := {
    psi0_bddBelow := nl_psi0_bddBelow_of_zero S (fun _ ↦ by simp [S]) (by
      rw [show S.h 0 = charIndicator HSet 0 from rfl, charIndicator_of_mem (by simp [HSet])])
    hasFDerivAt_w := fun _ w u ↦
      (innerSL ℝ ((u 0) • e10)).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun w' ↦ by
        dsimp only
        rw [hH_eq, innerSL_apply_apply, real_inner_smul_left, euc1_inner_eq_mul]
        have he : e10 0 = 1 := by simp [e10, EuclideanSpace.single]
        rw [he]; ring)
    hasFDerivAt_u := fun _ w u ↦
      (innerSL ℝ ((w 0) • e20)).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun u' ↦ by
        dsimp only
        rw [hH_eq, innerSL_apply_apply, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
        simp [e20, EuclideanSpace.single])
    concave_u := nl_concave_u S
  }
  refine ⟨S, JComp, gradW, gradU, ?_, ?_, ?_, hA0, ?_,
    isStronglyConvexWith_zero_iff.mpr S.hh.convex_epigraph, ?_, ?_⟩
  · exact fun h ↦ by
      simpa [S, e20, EuclideanSpace.single] using
        congrArg (fun L : Euc 2 →L[ℝ] Euc 2 ↦ (L e20) 0) h
  · exact fun h ↦ by
      simpa [gradW, e10, e20, EuclideanSpace.single] using
        congrArg (fun g : Fin 1 → Euc 1 → Euc 2 → Euc 1 ↦ (g 0 0 e20) 0) h
  · exact fun h ↦ by
      simpa [gradU, e10, e20, EuclideanSpace.single] using
        congrArg (fun g : Fin 1 → Euc 1 → Euc 2 → Euc 2 ↦ (g 0 e10 0) 0) h
  · refine ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, zero_lt_one, fun _ w ↦ ?_,
      fun _ _ _ ↦ by simp [JComp], fun _ _ ↦ ?_, fun _ ↦ by simp [JComp]⟩
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        e20).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, show EuclideanSpace.proj (0 : Fin 1) w = w 0 from
        rfl, norm_smul, norm_e20, mul_one, Real.norm_eq_abs, ← euc1_norm_eq_abs, one_mul]
  · refine ⟨1, zero_le_one, fun v₁ v₂ ↦ ?_⟩
    have hgrad_bd : ∀ z ∈ univ, ‖innerSL ℝ (S.gradPhiGamma 1 z)‖ ≤ 1 * ‖S.K‖ := fun z _ ↦ by
      have hmax := S.uStarGamma_isMax (isStronglyConvexWith_zero_iff.mpr S.hh.convex_epigraph)
        zero_le_one (by norm_num : (0 : ℝ) < 0 + 1) z
      have hz_mem : S.uStarGamma 1 z ∈ HSet := by
        by_contra hnot
        exact hmax.1 (by rw [show S.h _ = charIndicator HSet _ from rfl,
          charIndicator_of_notMem hnot])
      have hg_le : ‖S.gradPhiGamma 1 z‖ ≤ 1 * ‖S.K‖ := by
        rw [NLSetup.gradPhiGamma_apply, hK_apply, norm_smul, norm_e20, mul_one,
          Real.norm_eq_abs, hK_norm, mul_one]
        exact hz_mem
      calc ‖innerSL ℝ (S.gradPhiGamma 1 z)‖ ≤ ‖S.gradPhiGamma 1 z‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
            simpa [innerSL_apply_apply] using abs_real_inner_le_norm (S.gradPhiGamma 1 z) w
        _ ≤ 1 * ‖S.K‖ := hg_le
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (S.phiGammaReal_hasFDerivAt
        (isStronglyConvexWith_zero_iff.mpr S.hh.convex_epigraph)
        zero_le_one (by norm_num : (0 : ℝ) < 0 + 1) z).hasFDerivWithinAt)
      hgrad_bd (mem_univ v₂) (mem_univ v₁)
    simpa only [Real.norm_eq_abs] using hmv
  · rintro ⟨Mh, hbd⟩
    have hmem : (max Mh 0 + 1) • e21 ∈ HSet := by
      change |((max Mh 0 + 1) • e21) 0| ≤ 1; simp [e21, EuclideanSpace.single]
    have hle := hbd ((max Mh 0 + 1) • e21) (by
      rw [show S.h ((max Mh 0 + 1) • e21) = charIndicator HSet _ from rfl,
        charIndicator_of_mem hmem]; exact EReal.zero_ne_top)
    rw [norm_smul, norm_e21, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity [le_max_right Mh 0])] at hle
    linarith [le_max_left Mh 0]

/-! ### Counterexample 9: Algorithm 2 Step Size $\mu_h$ vs $\mu_H$ (`SGM_supp_docs_part3.tex`) -/

/-- **Counterexample to $\hat{\eta} \le \frac{2}{L_u + \mu_h}$ instead of
$\frac{2}{L_u + \mu_H}$ in Algorithm 2 / Theorem 4.1 / Theorem C.1**
(`sections/SGM_main_paper_alg2.tex` line 120 and `suppdocs/SGM_supp_docs_part3.tex` lines 641,
644):
On the `MinimaxProblem 1 1 1` with $\mathcal{H}_0(w, u) = -\frac{1}{2}\|u\|^2$, $f \equiv 0$,
and $h = \delta_{\overline{B}(0, 2)}$ ($\mu_H = L_u = 1$, $L_w = \mu_h = 0$, $M_h = 2$,
$u_0^*(0) = 0$, satisfying `AssumptionA0`, `AssumptionA2`, `AssumptionA3_NC`, and
`AssumptionA3` with $\Lambda_0 = 1, \Lambda_1 = 0$), taking $\hat{\eta} = 2$ satisfies the
misprinted Theorem 4.1 / Theorem C.1 condition $0 < \hat{\eta} \le \frac{2}{L_u + \mu_h} = 2$
(`sections/SGM_main_paper_alg2.tex:120`, `suppdocs/SGM_supp_docs_part3.tex:641,644`) while
violating Lemma C.1's true hypothesis $0 < \hat{\eta} \le \frac{2}{L_u + \mu_H}$
(`le:SGM2_bound_u1_dist1`, `suppdocs/SGM_supp_docs_part3.tex:41`), causing the invoked Lemma C.1
contraction inequality (`MinimaxProblem.alg2LowerGD_dist_sq_le`) to fail ($\mathrm{LHS} = 1 >
-1 = \mathrm{RHS}$) from $\widetilde{u}_0 = e_0 \in \mathrm{dom}(h)$ with $S = 1$
($\widetilde{u}_1 = -e_0$). -/
theorem counterexample_alg2_lower_step_size_muh_vs_muH :
    ∃ (P : MinimaxProblem 1 1 1) (gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1)
      (gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1) (uPrev : Euc 1),
      let ηHat : ℝ≥0 := 2
      P.AssumptionA0 gradW gradU ∧
      P.AssumptionA2 0 2 ∧
      AssumptionA3_NC P gradW gradU 1 0 1 0 0 0 0 ∧
      P.AssumptionA3 (P.gradPhi0 gradW) 1 1 0 ∧
      P.h uPrev ≠ ⊤ ∧
      0 < (ηHat : ℝ) ∧ (ηHat : ℝ) ≤ 2 / ((1 : ℝ) + 0) ∧
      ¬ ((1 + 1 : ℝ) * (ηHat : ℝ) ≤ 2) ∧
      ¬ (‖P.alg2LowerGD gradU ηHat 0 1 uPrev - P.u0Star 0‖ ^ 2 ≤
          (1 / (1 + 2 * (0 : ℝ) * (ηHat : ℝ))) ^ 1 *
            (1 - 2 * 1 * 1 * (ηHat : ℝ) / (1 + 1)) ^ 1 *
            ‖uPrev - P.u0Star 0‖ ^ 2) := by
  let P := negHalfNormSqProblem
  let gradW : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ _ ↦ 0
  let gradU : Fin 1 → Euc 1 → Euc 1 → Euc 1 := fun _ _ u ↦ -u
  obtain ⟨hA0, hA2, hNC, hu0⟩ := negHalfNormSq_spec
  have hA3 : P.AssumptionA3 (P.gradPhi0 gradW) 1 1 0 :=
    ⟨le_rfl, le_rfl, fun w _ ↦ by
      have hg0 : P.gradPhi0 gradW w = 0 := by
        rw [MinimaxProblem.gradPhi0_apply]; simp [MinimaxProblem.gradWAvg_apply, gradW]
      rw [hg0, norm_zero, zero_pow two_ne_zero]
      positivity⟩
  have hm1 : e10 ∈ closedBall (0 : Euc 1) 2 := by
    rw [mem_closedBall_zero_iff, norm_e10]; norm_num
  have hmn1 : -e10 ∈ closedBall (0 : Euc 1) 2 := by
    rw [mem_closedBall_zero_iff, norm_neg, norm_e10]; norm_num
  have hu1 : P.alg2LowerGD gradU 2 0 1 e10 = -e10 := by
    rw [MinimaxProblem.alg2LowerGD_succ, MinimaxProblem.alg2LowerGD_zero,
      MinimaxProblem.alg2LowerGDStep_apply]
    have harg : e10 + ((2 : ℝ≥0) : ℝ) • MinimaxProblem.gradUAvg gradU 0 e10 = -e10 := by
      ext j; fin_cases j
      simp [MinimaxProblem.gradUAvg_apply, gradU, e10, EuclideanSpace.single]
      ring
    rw [harg]
    exact negHalfNormSq_prox_of_mem (by norm_num) hmn1
  refine ⟨P, gradW, gradU, e10, hA0, hA2, hNC, hA3,
    by rw [show P.h e10 = charIndicator (closedBall (0 : Euc 1) 2) e10 from rfl,
        charIndicator_of_mem hm1]; exact EReal.zero_ne_top,
    by push_cast; norm_num, by push_cast; norm_num, by push_cast; norm_num, ?_⟩
  rw [hu1, hu0, sub_zero, sub_zero, norm_neg, norm_e10]
  push_cast
  norm_num

end Papers.arxiv_2410_22297
