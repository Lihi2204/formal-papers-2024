module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.FinitePopulationLimit
public import Papers.arxiv_2408_00991.InfinitePopulationError

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Population Control Error Bounds under Model Mismatch

Non-asymptotic `N`-agent empirical trajectory deviation bounds, finite-to-infinite optimal value
discrepancy bounds, open-loop and closed-loop finite-population performance-loss theorems under
model mismatch, and a joint finite-population non-vacuity witness from Section 4.2 and
Appendices C--D of Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function Approximations
in Mean-Field Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38), proved under standard Lean
axioms.

## Main declarations

- **Empirical trajectory deviation (`\label{meas_diff}`)**:
  `expected_pmfTvDist_symOpenStateLaw_le_tight`, `expected_pmfTvDist_symOpenStateLaw_le`.
- **Finite-vs-infinite optimal value bound (`\label{finite_inf_dif}`)**:
  `abs_measMdpOptCost_sub_infOptCost_le_of_nonneg_tight`,
  `abs_measMdpOptCost_sub_infOptCost_le_of_nonneg`, `abs_measMdpOptCost_sub_infOptCost_le`.
- **Finite-population open-loop error bound**:
  `abs_symOpenLoopCost_sub_infOptCost_hat_le_of_nonneg`, `open_loop_fin_error_bound_of_nonneg`,
  `open_loop_vecTeam_error_bound_of_nonneg`, `open_loop_fin_error_bound`.
- **Finite-population closed-loop error bound**:
  `abs_symClosedLoopCost_sub_infOptCost_hat_le_of_nonneg`,
  `closed_loop_fin_error_bound_of_nonneg`, `closed_loop_vecTeam_error_bound_of_nonneg`,
  `closed_loop_fin_error_bound`, `witness_fin_joint_nonvacuity`.

## Source correspondence

Corresponds to `decentralized_mean_field_JMLR_final.tex`,
Section 4.2 and Appendices C--D (`\label{meas_diff}`, `\label{finite_inf_dif}`). Signed stage
costs `|c| ≤ M_c` require Lipschitz constant `2 * M_c + K_c`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_00991

open ProbabilityTheory Set
open scoped BigOperators ENNReal

section EmpiricalTrajectoryDeviation

/-- Tight expected TV deviation between the empirical state distribution along the symmetric
`N`-agent open-loop execution of `openLoopPolicySeq THat gHat (empiricalPMF x₀)` and the
estimated deterministic mean-field trajectory `mfTraj THat gHat (empiricalPMF x₀)`. -/
theorem expected_pmfTvDist_symOpenStateLaw_le_tight {X U : Type*} [Fintype X] [Finite U]
    (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_f lam : ℝ} (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f)
    (hmis : IsModelMismatch T THat c cHat lam) (gHat : PMF X → X → PMF U)
    (x₀ : Fin N → X) (t : ℕ) :
    ∑ x : Fin N → X,
        (symOpenStateLaw N T (openLoopPolicySeq THat gHat (empiricalPMF x₀)) x₀ t x).toReal *
          pmfTvDist (empiricalPMF x) (mfTraj THat gHat (empiricalPMF x₀) t) ≤
      (lam + empConcConst X N) * ∑ n ∈ Finset.range t, (K_f + mfcDobrushinCoeff T) ^ n := by
  let K := K_f + mfcDobrushinCoeff T
  have hK0 : 0 ≤ K := add_nonneg hKf (mfcDobrushinCoeff_nonneg T)
  let γSeq := openLoopPolicySeq THat gHat (empiricalPMF x₀)
  induction t with
  | zero =>
    rw [symOpenStateLaw_zero, mfTraj_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
      Finset.sum_eq_single x₀ (fun x _ hx ↦ by rw [PMF.pure_apply_of_ne x₀ x hx]; simp)
        (fun hm ↦ absurd (Finset.mem_univ x₀) hm)]; simp
  | succ t ih =>
    rw [symOpenStateLaw_succ, mfTraj_succ, sum_bind_toReal_mul]
    let μHat := mfTraj THat gHat (empiricalPMF x₀) t; let γ := γSeq t
    have hγ : γ = gHat μHat := openLoopPolicySeq_apply THat gHat (empiricalPMF x₀) t
    rw [← hγ]
    have hinner (x : Fin N → X) : ∑ x' : Fin N → X, (symStepLaw N T x γ x').toReal *
          pmfTvDist (empiricalPMF x') (meanFieldStep THat μHat γ) ≤
        (lam + empConcConst X N) + K * pmfTvDist (empiricalPMF x) μHat := by
      have htri (x' : Fin N → X) : pmfTvDist (empiricalPMF x') (meanFieldStep THat μHat γ) ≤
          pmfTvDist (empiricalPMF x') (meanFieldStep T (empiricalPMF x) γ) +
            (K * pmfTvDist (empiricalPMF x) μHat + lam) := by
        linarith [pmfTvDist_triangle (empiricalPMF x') (meanFieldStep T (empiricalPMF x) γ)
          (meanFieldStep THat μHat γ), pmfTvDist_triangle (meanFieldStep T (empiricalPMF x) γ)
          (meanFieldStep T μHat γ) (meanFieldStep THat μHat γ),
          pmfTvDist_meanFieldStep_le hT (empiricalPMF x) μHat γ,
          pmfTvDist_meanFieldStep_meanFieldStep_le hmis μHat γ]
      calc ∑ x' : Fin N → X, (symStepLaw N T x γ x').toReal *
              pmfTvDist (empiricalPMF x') (meanFieldStep THat μHat γ)
          ≤ ∑ x' : Fin N → X, (symStepLaw N T x γ x').toReal *
              (pmfTvDist (empiricalPMF x') (meanFieldStep T (empiricalPMF x) γ) +
                (K * pmfTvDist (empiricalPMF x) μHat + lam)) :=
              Finset.sum_le_sum fun x' _ ↦
                mul_le_mul_of_nonneg_left (htri x') ENNReal.toReal_nonneg
        _ = (∑ x' : Fin N → X, (symStepLaw N T x γ x').toReal *
                pmfTvDist (empiricalPMF x') (meanFieldStep T (empiricalPMF x) γ)) +
              (K * pmfTvDist (empiricalPMF x) μHat + lam) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
                PMF.sum_toReal_eq_one, one_mul]
        _ ≤ empConcConst X N + (K * pmfTvDist (empiricalPMF x) μHat + lam) :=
              add_le_add (sum_symStepLaw_pmfTvDist_le N T x γ) le_rfl
        _ = (lam + empConcConst X N) + K * pmfTvDist (empiricalPMF x) μHat := by ring
    calc ∑ x : Fin N → X, (symOpenStateLaw N T γSeq x₀ t x).toReal *
            ∑ x' : Fin N → X, (symStepLaw N T x γ x').toReal *
              pmfTvDist (empiricalPMF x') (meanFieldStep THat μHat γ)
        ≤ ∑ x : Fin N → X, (symOpenStateLaw N T γSeq x₀ t x).toReal *
            ((lam + empConcConst X N) + K * pmfTvDist (empiricalPMF x) μHat) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hinner x) ENNReal.toReal_nonneg
      _ = (lam + empConcConst X N) + K * ∑ x : Fin N → X,
            (symOpenStateLaw N T γSeq x₀ t x).toReal * pmfTvDist (empiricalPMF x) μHat := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              PMF.sum_toReal_eq_one, one_mul, mul_left_comm _ K, ← Finset.mul_sum]
      _ ≤ (lam + empConcConst X N) +
            K * ((lam + empConcConst X N) * ∑ n ∈ Finset.range t, K ^ n) := by
            linarith [mul_le_mul_of_nonneg_left ih hK0]
      _ = (lam + empConcConst X N) * (1 + K * ∑ n ∈ Finset.range t, K ^ n) := by ring
      _ = (lam + empConcConst X N) * ∑ n ∈ Finset.range (t + 1), K ^ n := by
            congr 1; rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ']

/-- Expected TV distance between the finite-population empirical distribution under open-loop
execution and the estimated deterministic mean-field trajectory:
`E[‖μ_{x_t} - μ̂_t‖_{TV}] ≤ ∑ n ∈ Finset.range t, (K_f + δ_T) ^ n * (lam + 2 * empConcConst X N)`.
-/
theorem expected_pmfTvDist_symOpenStateLaw_le {X U : Type*} [Fintype X] [Finite U]
    (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_f lam : ℝ} (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f)
    (hmis : IsModelMismatch T THat c cHat lam) (gHat : PMF X → X → PMF U)
    (x₀ : Fin N → X) (t : ℕ) :
    ∑ x : Fin N → X,
        (symOpenStateLaw N T (openLoopPolicySeq THat gHat (empiricalPMF x₀)) x₀ t x).toReal *
          pmfTvDist (empiricalPMF x) (mfTraj THat gHat (empiricalPMF x₀) t) ≤
      ∑ n ∈ Finset.range t, (K_f + mfcDobrushinCoeff T) ^ n * (lam + 2 * empConcConst X N) := by
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range t, (K_f + mfcDobrushinCoeff T) ^ n :=
    Finset.sum_nonneg fun n _ ↦ pow_nonneg (add_nonneg hKf (mfcDobrushinCoeff_nonneg T)) n
  have hconc := empConcConst_nonneg X N
  refine (expected_pmfTvDist_symOpenStateLaw_le_tight N hT hKf hmis gHat x₀ t).trans ?_
  calc (lam + empConcConst X N) * ∑ n ∈ Finset.range t, (K_f + mfcDobrushinCoeff T) ^ n
      ≤ (lam + 2 * empConcConst X N) * ∑ n ∈ Finset.range t, (K_f + mfcDobrushinCoeff T) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) hsum0
    _ = ∑ n ∈ Finset.range t, (K_f + mfcDobrushinCoeff T) ^ n * (lam + 2 * empConcConst X N) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end EmpiricalTrajectoryDeviation

section FiniteInfiniteOptDiff

private lemma sum_toReal_mul_le {α : Type*} [Fintype α]
    (p : PMF α) (f d : α → ℝ) {B L M : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a, f a ≤ B + L * d a) (hd : ∑ a, (p a).toReal * d a ≤ M) :
    ∑ a, (p a).toReal * f a ≤ B + L * M := by
  calc ∑ a, (p a).toReal * f a
      ≤ ∑ a, (p a).toReal * (B + L * d a) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = B + L * ∑ a, (p a).toReal * d a := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
          one_mul, mul_left_comm _ L, ← Finset.mul_sum]
    _ ≤ B + L * M := by linarith [mul_le_mul_of_nonneg_left hd hL]

private lemma const_sub_sum_toReal_mul {α : Type*} [Fintype α] (p : PMF α) (v : ℝ) (w : α → ℝ) :
    v - ∑ a : α, (p a).toReal * w a = ∑ a : α, (p a).toReal * (v - w a) := by
  conv_lhs => rw [show v = ∑ a : α, (p a).toReal * v by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]]
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_toReal_mul_sub_const {α : Type*} [Fintype α] (p : PMF α) (w : α → ℝ) (v : ℝ) :
    (∑ a : α, (p a).toReal * w a) - v = ∑ a : α, (p a).toReal * (w a - v) := by
  conv_lhs => rw [show v = ∑ a : α, (p a).toReal * v by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]]
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Tight finite-to-infinite optimal value discrepancy for nonnegative bounded costs `0 ≤ c ≤ M_c`
when `β * (K_f + mfcDobrushinCoeff T) < 1`. -/
theorem abs_measMdpOptCost_sub_infOptCost_le_of_nonneg_tight {X U : Type*}
    [Fintype X] [Fintype U] [Nonempty U] (N : ℕ) [NeZero N]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c M_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1) (μ : EmpState X N) :
    |measMdpOptCost N T c β μ - infOptCost T c β μ.1| ≤
      (β * (M_c + K_c) / ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) *
        empConcConst X N := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ.1).nonempty; have : Nonempty X := ⟨hx0⟩
  have hMc : 0 ≤ M_c :=
    (hbd hx0 (Classical.arbitrary U) μ.1).1.trans (hbd hx0 (Classical.arbitrary U) μ.1).2
  have hbc := isBoundedCost_of_nonneg hbd
  let K := K_f + mfcDobrushinCoeff T; let C := M_c + K_c; let LK := C / (1 - β * K)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1; have h1βK : 0 < 1 - β * K := sub_pos.mpr hβK
  have hLK0 : 0 ≤ LK := div_nonneg (add_nonneg hMc hKc) h1βK.le
  let fDiff : EmpState X N → ℝ := fun ν ↦ |measMdpOptCost N T c β ν - infOptCost T c β ν.1|
  let S : ℝ := Finset.univ.sup' ⟨μ, Finset.mem_univ μ⟩ fDiff
  have hS_ge (ν : EmpState X N) : fDiff ν ≤ S := Finset.le_sup' fDiff (Finset.mem_univ ν)
  have hdiff_le (ν : EmpState X N) : fDiff ν ≤ β * S + β * LK * empConcConst X N := by
    have hupper : infOptCost T c β ν.1 - measMdpOptCost N T c β ν ≤
        β * S + β * LK * empConcConst X N := by
      let Θ := conGreedy (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
        (fun ν' Ψ ↦ empiricalStageCost c ν'.1 Ψ.1) hβ0 hβ1 ν
      have hbell : empiricalStageCost c ν.1 Θ.1 +
          β * ∑ μ' : EmpState X N,
            (empMdpStep N T ν Θ μ').toReal * measMdpOptCost N T c β μ' =
          measMdpOptCost N T c β ν := by
        simp_rw [measMdpOptCost_eq_conOptVal N T c hβ0 hβ1]
        exact conGreedy_bellman (empAdmActions U) empAdmActions_nonempty (empMdpStep N T)
          (fun ν' Ψ ↦ empiricalStageCost c ν'.1 Ψ.1) hβ0 hβ1 ν
      have hΘ : Θ ∈ empAdmActions U ν := conGreedy_mem _ _ _ _ hβ0 hβ1 ν
      obtain ⟨x, u, hxm, hΘm⟩ := exists_rep_of_mem_empAdmActions ν hΘ
      have hx1 : empiricalPMF x = ν.1 := by rw [← hxm, coe_mkEmpState]
      have hΘ1 : empiricalPMF (fun i ↦ (x i, u i)) = Θ.1 := by rw [← hΘm, coe_mkEmpState]
      let γ : X → PMF U := empDisintegration x u
      have hcost : meanFieldCost c ν.1 γ = empiricalStageCost c ν.1 Θ.1 := by
        rw [← hx1, ← hΘ1]; exact meanFieldCost_empDisintegration c x u
      have hinf := infOptCost_le_bellman T hbc hβ0 hβ1 ν.1 γ; rw [hcost] at hinf
      have hconc := sum_empMdpStep_pmfTvDist_le N T x u; rw [hxm, hΘm, hx1] at hconc
      have hsum_diff := sum_toReal_mul_le (empMdpStep N T ν Θ)
        (fun μ' ↦ infOptCost T c β (meanFieldStep T ν.1 γ) - measMdpOptCost N T c β μ')
        (fun μ' ↦ pmfTvDist μ'.1 (meanFieldStep T ν.1 γ)) (B := S) hLK0 (fun μ' ↦ by
          have hA := (le_abs_self _).trans (abs_infOptCost_sub_le_of_nonneg hT hc hbd hβ0 hβ1 hβK
            (meanFieldStep T ν.1 γ) μ'.1)
          rw [pmfTvDist_comm] at hA
          have hB := (neg_le_abs _).trans (hS_ge μ'); rw [neg_sub] at hB; linarith) hconc
      rw [← const_sub_sum_toReal_mul] at hsum_diff
      linarith [mul_le_mul_of_nonneg_left hsum_diff hβ0]
    have hlower : measMdpOptCost N T c β ν - infOptCost T c β ν.1 ≤
        β * S + β * LK * empConcConst X N := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let B : Set ℝ := {v | ∃ γ : X → PMF U,
        v = meanFieldCost c ν.1 γ + β * infOptCost T c β (meanFieldStep T ν.1 γ)}
      have hneB : B.Nonempty := ⟨_, fun _ ↦ PMF.pure (Classical.arbitrary U), rfl⟩
      obtain ⟨_, ⟨γ, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hneB (lt_add_of_pos_right (sInf B) hε)
      rw [← infOptCost_bellman T hbc hβ0 hβ1 ν.1] at hv
      obtain ⟨x, hxm⟩ := mkEmpState_surjective ν
      have hx1 : empiricalPMF x = ν.1 := by rw [← hxm, coe_mkEmpState]
      have hfin := measMdpOptCost_le_symStepLaw_bellman N T c hβ0 hβ1 x γ
      rw [hxm, hx1] at hfin
      have hconc := sum_symStepLaw_pmfTvDist_le N T x γ; rw [hx1] at hconc
      have hsum_diff := sum_toReal_mul_le (symStepLaw N T x γ)
        (fun x' ↦ measMdpOptCost N T c β (mkEmpState x') -
          infOptCost T c β (meanFieldStep T ν.1 γ))
        (fun x' ↦ pmfTvDist (empiricalPMF x') (meanFieldStep T ν.1 γ)) (B := S) hLK0 (fun x' ↦ by
          have hA := (le_abs_self _).trans (abs_infOptCost_sub_le_of_nonneg hT hc hbd hβ0 hβ1 hβK
            (empiricalPMF x') (meanFieldStep T ν.1 γ))
          have hB := (le_abs_self _).trans (hS_ge (mkEmpState x')); rw [coe_mkEmpState] at hB
          linarith) hconc
      rw [← sum_toReal_mul_sub_const] at hsum_diff
      linarith [mul_le_mul_of_nonneg_left hsum_diff hβ0]
    exact abs_le.mpr ⟨by linarith, hlower⟩
  have hS_le : S ≤ β * S + β * LK * empConcConst X N := Finset.sup'_le _ _ fun ν _ ↦ hdiff_le ν
  have hdiv : S ≤ (β * LK * empConcConst X N) / (1 - β) := (le_div_iff₀ h1β).mpr (by linarith)
  exact (hS_ge μ).trans (hdiv.trans_eq (by dsimp only [LK, C, K]; field_simp [h1β.ne', h1βK.ne']))

/-- Finite-to-infinite optimal value discrepancy for nonnegative bounded costs `0 ≤ c ≤ M_c`
when `β * (K_f + mfcDobrushinCoeff T) < 1`:
`|measMdpOptCost N T c β μ - infOptCost T c β μ.1| ≤
  (2 * β * (M_c + K_c) / ((1 - β) * (1 - β * K))) * empConcConst X N`. -/
theorem abs_measMdpOptCost_sub_infOptCost_le_of_nonneg {X U : Type*}
    [Fintype X] [Fintype U] [Nonempty U] (N : ℕ) [NeZero N]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c M_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (μ : EmpState X N) :
    |measMdpOptCost N T c β μ - infOptCost T c β μ.1| ≤
      (2 * β * (M_c + K_c) / ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) *
        empConcConst X N := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ.1).nonempty
  have hMc : 0 ≤ M_c :=
    (hbd hx0 (Classical.arbitrary U) μ.1).1.trans (hbd hx0 (Classical.arbitrary U) μ.1).2
  have hnn : 0 ≤ (β * (M_c + K_c) /
      ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) * empConcConst X N :=
    mul_nonneg (div_nonneg (mul_nonneg hβ0 (add_nonneg hMc hKc))
      (mul_pos (sub_pos.mpr hβ1) (sub_pos.mpr hβK)).le) (empConcConst_nonneg X N)
  refine (abs_measMdpOptCost_sub_infOptCost_le_of_nonneg_tight N hT hc hKc hbd hβ0 hβ1 hβK
    μ).trans ?_
  linarith [show (2 * β * (M_c + K_c) /
      ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) * empConcConst X N =
      2 * ((β * (M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) * empConcConst X N) by ring]

/-- Finite-to-infinite optimal value discrepancy for general signed bounded costs `|c| ≤ M_c`
(`C = 2 * M_c + K_c`). -/
theorem abs_measMdpOptCost_sub_infOptCost_le {X U : Type*}
    [Fintype X] [Fintype U] [Nonempty U] (N : ℕ) [NeZero N]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c M_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : IsBoundedCost c M_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (μ : EmpState X N) :
    |measMdpOptCost N T c β μ - infOptCost T c β μ.1| ≤
      (2 * β * (2 * M_c + K_c) / ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) *
        empConcConst X N := by
  have hcPos : IsLipschitzCost (fun x u ν ↦ c x u ν + M_c) K_c :=
    (isLipschitzCost_iff _ K_c).mpr fun x u ν ν' ↦ by
      simpa using (isLipschitzCost_iff c K_c).mp hc x u ν ν'
  have hbdPos : ∀ x u ν, 0 ≤ c x u ν + M_c ∧ c x u ν + M_c ≤ 2 * M_c := fun x u ν ↦ by
    have h := abs_le.mp ((isBoundedCost_iff c M_c).mp hbd x u ν)
    exact ⟨by linarith, by linarith⟩
  have hres := abs_measMdpOptCost_sub_infOptCost_le_of_nonneg N hT hcPos hKc hbdPos
    hβ0 hβ1 hβK μ
  rwa [measMdpOptCost_add_const N T c hβ0 hβ1 M_c μ,
    infOptCost_add_const T hbd hβ0 hβ1 M_c μ.1, add_sub_add_right_eq_sub] at hres

end FiniteInfiniteOptDiff

section FiniteOpenLoopError

private lemma summable_symOpenLoopCost {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hbc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (x₀ : Fin N → X) (γSeq : ℕ → X → PMF U) :
    Summable (fun t : ℕ ↦ β ^ t * ∑ xVec : Fin N → X,
      (symOpenStateLaw N T γSeq x₀ t xVec).toReal *
        meanFieldCost c (empiricalPMF xVec) (γSeq t)) := by
  refine ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M_c).of_norm_bounded fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (pow_nonneg hβ0 t)
  refine (Finset.sum_le_sum fun xVec _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (symOpenStateLaw N T γSeq x₀ t), one_mul])
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_meanFieldCost_le hbc _ _) ENNReal.toReal_nonneg

/-- Bound between the finite-population open-loop cost of
`openLoopPolicySeq THat gHat (empiricalPMF x₀)` and `infOptCost THat cHat β (empiricalPMF x₀)`
for nonnegative bounded costs `0 ≤ c ≤ M_c`. -/
theorem abs_symOpenLoopCost_sub_infOptCost_hat_le_of_nonneg {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_f K_c M_c lam β : ℝ} (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f)
    (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U) (x₀ : Fin N → X)
    (hgHat : infPolicyCost THat cHat β (empiricalPMF x₀) gHat =
      infOptCost THat cHat β (empiricalPMF x₀)) :
    |symOpenLoopCost N T c β x₀ (openLoopPolicySeq THat gHat (empiricalPMF x₀)) -
        infOptCost THat cHat β (empiricalPMF x₀)| ≤
      lam * ((β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      empConcConst X N * (2 * β * (M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  let μ₀ := empiricalPMF x₀; have hx0 : X := x₀ 0
  have hu0 : U := Classical.choice (PMF.support_nonempty (gHat μ₀ hx0)).nonempty
  have hMc : 0 ≤ M_c := (hbd hx0 hu0 μ₀).1.trans (hbd hx0 hu0 μ₀).2
  have hbc := isBoundedCost_of_nonneg hbd; have hbcHat := hmis.isBoundedCost_hat hbc
  let K := K_f + mfcDobrushinCoeff T; let C := M_c + K_c
  have hK0 : 0 ≤ K := add_nonneg hKf (mfcDobrushinCoeff_nonneg T)
  have hC0 : 0 ≤ C := add_nonneg hMc hKc
  let γSeq := openLoopPolicySeq THat gHat μ₀
  have hhat_eq : infOptCost THat cHat β μ₀ = infOpenCost THat cHat β μ₀ γSeq := by
    rw [← hgHat, infPolicyCost_eq_infOpenCost]
    exact congrArg (infOpenCost THat cHat β μ₀)
      (funext fun t ↦ (openLoopPolicySeq_def THat gHat μ₀ t).symm)
  have htraj_hat (t : ℕ) : mfTrajOpen THat γSeq μ₀ t = mfTraj THat gHat μ₀ t := by
    rw [show γSeq = fun k ↦ gHat (mfTraj THat gHat μ₀ k) from
      funext fun k ↦ openLoopPolicySeq_def THat gHat μ₀ k, ← mfTraj_eq_mfTrajOpen]
  let termFin (t : ℕ) := β ^ t * ∑ x : Fin N → X,
    (symOpenStateLaw N T γSeq x₀ t x).toReal * meanFieldCost c (empiricalPMF x) (γSeq t)
  let termHat (t : ℕ) := β ^ t * meanFieldCost cHat (mfTrajOpen THat γSeq μ₀ t) (γSeq t)
  have hs_true : Summable termFin := summable_symOpenLoopCost N T hbc hβ0 hβ1 x₀ γSeq
  have hs_hat : Summable termHat := summable_infOpenCost THat hbcHat hβ0 hβ1 μ₀ γSeq
  have hs_diff := hs_true.sub hs_hat
  obtain ⟨hs_pow, htsum_pow⟩ := tsum_pow_mul_sum_range_pow hβ0 hβ1 hK0 hβK
  have hs_maj := (hs_pow.mul_left (C * (lam + 2 * empConcConst X N))).add
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right lam)
  have hterm (t : ℕ) : |termFin t - termHat t| ≤
      (C * (lam + 2 * empConcConst X N)) * (β ^ t * ∑ n ∈ Finset.range t, K ^ n) +
        β ^ t * lam := by
    have hsplit : termFin t - termHat t =
        β ^ t * ∑ x : Fin N → X, (symOpenStateLaw N T γSeq x₀ t x).toReal *
          (meanFieldCost c (empiricalPMF x) (γSeq t) -
            meanFieldCost cHat (mfTraj THat gHat μ₀ t) (γSeq t)) := by
      dsimp only [termFin, termHat]
      rw [htraj_hat t, ← mul_sub, sum_toReal_mul_sub_const]
    rw [hsplit, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
    have hsum_le : |∑ x : Fin N → X, (symOpenStateLaw N T γSeq x₀ t x).toReal *
          (meanFieldCost c (empiricalPMF x) (γSeq t) -
            meanFieldCost cHat (mfTraj THat gHat μ₀ t) (γSeq t))| ≤
        lam + C * (∑ n ∈ Finset.range t, K ^ n * (lam + 2 * empConcConst X N)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact sum_toReal_mul_le (symOpenStateLaw N T γSeq x₀ t) _
        (fun x ↦ pmfTvDist (empiricalPMF x) (mfTraj THat gHat μ₀ t)) (B := lam) hC0
        (fun x ↦ by
          have h1 := abs_sub_le (meanFieldCost c (empiricalPMF x) (γSeq t))
            (meanFieldCost c (mfTraj THat gHat μ₀ t) (γSeq t))
            (meanFieldCost cHat (mfTraj THat gHat μ₀ t) (γSeq t))
          linarith [abs_meanFieldCost_sub_le_of_nonneg hc hbd (empiricalPMF x)
            (mfTraj THat gHat μ₀ t) (γSeq t),
            abs_meanFieldCost_sub_meanFieldCost_le hmis (mfTraj THat gHat μ₀ t) (γSeq t)])
        (expected_pmfTvDist_symOpenStateLaw_le N hT hKf hmis gHat x₀ t)
    refine (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hβ0 t)).trans_eq ?_
    rw [← Finset.sum_mul]; ring
  rw [hhat_eq, symOpenLoopCost_eq_tsum, infOpenCost_def]
  change |∑' t, termFin t - ∑' t, termHat t| ≤ _; rw [← hs_true.tsum_sub hs_hat]
  calc |∑' t : ℕ, (termFin t - termHat t)|
      ≤ ∑' t : ℕ, |termFin t - termHat t| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_diff.norm
    _ ≤ ∑' t : ℕ, ((C * (lam + 2 * empConcConst X N)) * (β ^ t * ∑ n ∈ Finset.range t, K ^ n) +
          β ^ t * lam) := hs_diff.abs.tsum_le_tsum hterm hs_maj
    _ = lam * ((β * C - β * K + 1) / ((1 - β) * (1 - β * K))) +
          empConcConst X N * (2 * β * C / ((1 - β) * (1 - β * K))) := by
          rw [(hs_pow.mul_left (C * (lam + 2 * empConcConst X N))).tsum_add
              ((summable_geometric_of_lt_one hβ0 hβ1).mul_right lam),
            tsum_mul_left, htsum_pow, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1,
            inv_eq_one_div]
          dsimp only [C, K]; field_simp [(sub_pos.mpr hβ1).ne', (sub_pos.mpr hβK).ne']; ring

/-- Finite-population open-loop suboptimality bound for nonnegative bounded stage costs
`0 ≤ c ≤ M_c` under model mismatch `lam` when `β * (K_f + mfcDobrushinCoeff T) < 1`. -/
theorem open_loop_fin_error_bound_of_nonneg {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_f K_c M_c lam β : ℝ} (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f)
    (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U) (x₀ : Fin N → X)
    (hgHat : infPolicyCost THat cHat β (empiricalPMF x₀) gHat =
      infOptCost THat cHat β (empiricalPMF x₀)) :
    symOpenLoopCost N T c β x₀ (openLoopPolicySeq THat gHat (empiricalPMF x₀)) -
        measMdpOptCost N T c β (mkEmpState x₀) ≤
      2 * lam * ((β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      empConcConst X N * (4 * β * (M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  let _ : Nonempty U :=
    ⟨Classical.choice (PMF.support_nonempty (gHat (empiricalPMF x₀) (x₀ 0))).nonempty⟩
  have h1 := (abs_le.mp (abs_symOpenLoopCost_sub_infOptCost_hat_le_of_nonneg N hT hKf hc hKc hbd
    hmis hβ0 hβ1 hβK gHat x₀ hgHat)).2
  have h2 := (abs_le.mp (abs_infOptCost_sub_le_of_mismatch_nonneg hT hc hKc hbd hmis
    hβ0 hβ1 hβK (empiricalPMF x₀))).2
  have h3 := (abs_le.mp (abs_measMdpOptCost_sub_infOptCost_le_of_nonneg N hT hc hKc hbd
    hβ0 hβ1 hβK (mkEmpState x₀))).1
  rw [coe_mkEmpState] at h3
  have hid : 2 * lam * ((β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      empConcConst X N * (4 * β * (M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) =
      (lam * ((β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
          ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
        empConcConst X N * (2 * β * (M_c + K_c) /
          ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T))))) +
      lam * ((β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      (2 * β * (M_c + K_c) / ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) *
        empConcConst X N := by
    field_simp [(sub_pos.mpr hβ1).ne', (sub_pos.mpr hβK).ne']; ring
  linarith

/-- Vector-team form of the finite-population open-loop error bound against `vecTeamOptCost`. -/
theorem open_loop_vecTeam_error_bound_of_nonneg {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_f K_c M_c lam β : ℝ} (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f)
    (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U) (x₀ : Fin N → X)
    (hgHat : infPolicyCost THat cHat β (empiricalPMF x₀) gHat =
      infOptCost THat cHat β (empiricalPMF x₀)) :
    symOpenLoopCost N T c β x₀ (openLoopPolicySeq THat gHat (empiricalPMF x₀)) -
        vecTeamOptCost N T c β x₀ ≤
      2 * lam * ((β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      empConcConst X N * (4 * β * (M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  let _ : Nonempty U :=
    ⟨Classical.choice (PMF.support_nonempty (gHat (empiricalPMF x₀) (x₀ 0))).nonempty⟩
  rw [← thm1_1_value_eq N T c hβ0 hβ1 x₀]
  exact open_loop_fin_error_bound_of_nonneg N hT hKf hc hKc hbd hmis hβ0 hβ1 hβK gHat x₀ hgHat

/-- Finite-population open-loop suboptimality bound for general signed bounded stage costs
`|c| ≤ M_c`, with Lipschitz constant `C = 2 * M_c + K_c`. -/
theorem open_loop_fin_error_bound {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_f K_c M_c lam β : ℝ} (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f)
    (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : IsBoundedCost c M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U) (x₀ : Fin N → X)
    (hgHat : infPolicyCost THat cHat β (empiricalPMF x₀) gHat =
      infOptCost THat cHat β (empiricalPMF x₀)) :
    symOpenLoopCost N T c β x₀ (openLoopPolicySeq THat gHat (empiricalPMF x₀)) -
        measMdpOptCost N T c β (mkEmpState x₀) ≤
      2 * lam * ((β * (2 * M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      empConcConst X N * (4 * β * (2 * M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  let _ : Nonempty U :=
    ⟨Classical.choice (PMF.support_nonempty (gHat (empiricalPMF x₀) (x₀ 0))).nonempty⟩
  obtain ⟨hcPos, hbdPos, hmisPos, hbcHat⟩ := shift_cost_nonneg_hypotheses hc hbd hmis
  have hgHat' : infPolicyCost THat (fun x u ν ↦ cHat x u ν + M_c) β (empiricalPMF x₀) gHat =
      infOptCost THat (fun x u ν ↦ cHat x u ν + M_c) β (empiricalPMF x₀) := by
    rw [infPolicyCost_add_const THat hbcHat hβ0 hβ1 M_c (empiricalPMF x₀) gHat,
      infOptCost_add_const THat hbcHat hβ0 hβ1 M_c (empiricalPMF x₀), hgHat]
  have hres := open_loop_fin_error_bound_of_nonneg N hT hKf hcPos hKc hbdPos hmisPos
    hβ0 hβ1 hβK gHat x₀ hgHat'
  rwa [symOpenLoopCost_add_const N T c hβ0 hβ1 M_c x₀ _,
    measMdpOptCost_add_const N T c hβ0 hβ1 M_c (mkEmpState x₀), add_sub_add_right_eq_sub] at hres

end FiniteOpenLoopError

section FiniteClosedLoopError

/-- Bound between the finite-population closed-loop value of `gHat` and the approximate optimal
value for nonnegative bounded costs `0 ≤ c ≤ M_c`. -/
theorem abs_symClosedLoopCost_sub_infOptCost_hat_le_of_nonneg {X U : Type*}
    [Fintype X] [Fintype U] (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X}
    {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U)
    (hgHat : ∀ μ, infPolicyCost THat cHat β μ gHat = infOptCost THat cHat β μ)
    (x₀ : Fin N → X) :
    |symClosedLoopCost N T c β x₀ gHat - infOptCost THat cHat β (empiricalPMF x₀)| ≤
      lam * (((1 + β) * (β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1)) /
        ((1 - β) ^ 2 * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      empConcConst X N * (β * (M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := x₀ 0
  have hu0 : U := Classical.choice (PMF.support_nonempty (gHat (empiricalPMF x₀) hx0)).nonempty
  have : Nonempty X := ⟨hx0⟩; have : Nonempty U := ⟨hu0⟩
  have hMc : 0 ≤ M_c :=
    (hbd hx0 hu0 (empiricalPMF x₀)).1.trans (hbd hx0 hu0 (empiricalPMF x₀)).2
  have hbc := isBoundedCost_of_nonneg hbd; have hbcHat := hmis.isBoundedCost_hat hbc
  let K := K_f + mfcDobrushinCoeff T; let C := M_c + K_c; let LK := C / (1 - β * K)
  let B := lam * ((β * C - β * K + 1) / ((1 - β) * (1 - β * K)))
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1; have h1βK : 0 < 1 - β * K := sub_pos.mpr hβK
  have hLK0 : 0 ≤ LK := div_nonneg (add_nonneg hMc hKc) h1βK.le
  let fDiff : (Fin N → X) → ℝ := fun y ↦
    |symClosedLoopCost N T c β y gHat - infOptCost THat cHat β (empiricalPMF y)|
  let S : ℝ := Finset.univ.sup' ⟨x₀, Finset.mem_univ x₀⟩ fDiff
  have hS_ge (y : Fin N → X) : fDiff y ≤ S := Finset.le_sup' fDiff (Finset.mem_univ y)
  have habs5 (a b₁ b₂ b₃ b₄ : ℝ) :
      |a + b₁ + b₂ + b₃ + b₄| ≤ |a| + |b₁| + |b₂| + |b₃| + |b₄| := by
    linarith [abs_add_le (a + b₁ + b₂ + b₃) b₄, abs_add_le (a + b₁ + b₂) b₃,
      abs_add_le (a + b₁) b₂, abs_add_le a b₁]
  have hdiff_le (x : Fin N → X) :
      fDiff x ≤ lam + β * S + 2 * β * B + β * LK * lam + β * LK * empConcConst X N := by
    let μ := empiricalPMF x; let γ := gHat μ
    let ν := meanFieldStep T μ γ; let νHat := meanFieldStep THat μ γ
    have hb_true := symClosedLoopCost_bellman N T c hβ0 hβ1 x gHat
    have hb_hat : infOptCost THat cHat β μ =
        meanFieldCost cHat μ γ + β * infOptCost THat cHat β νHat := by
      rw [← hgHat μ, infPolicyCost_bellman THat hbcHat hβ0 hβ1 μ gHat, hgHat νHat]
    have hsplit : symClosedLoopCost N T c β x gHat - infOptCost THat cHat β μ =
        (meanFieldCost c μ γ - meanFieldCost cHat μ γ) +
          β * ∑ x₁ : Fin N → X, (symStepLaw N T x γ x₁).toReal *
            ((symClosedLoopCost N T c β x₁ gHat - infOptCost THat cHat β (empiricalPMF x₁)) +
              (infOptCost THat cHat β (empiricalPMF x₁) - infOptCost T c β (empiricalPMF x₁)) +
              (infOptCost T c β (empiricalPMF x₁) - infOptCost T c β ν) +
              (infOptCost T c β ν - infOptCost T c β νHat) +
              (infOptCost T c β νHat - infOptCost THat cHat β νHat)) := by
      rw [hb_true, hb_hat]; dsimp only [μ, γ, νHat]
      rw [add_sub_add_comm, ← mul_sub, sum_toReal_mul_sub_const]
      exact congrArg (_ + β * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hstep_sum : |∑ x₁ : Fin N → X, (symStepLaw N T x γ x₁).toReal *
          ((symClosedLoopCost N T c β x₁ gHat - infOptCost THat cHat β (empiricalPMF x₁)) +
            (infOptCost THat cHat β (empiricalPMF x₁) - infOptCost T c β (empiricalPMF x₁)) +
            (infOptCost T c β (empiricalPMF x₁) - infOptCost T c β ν) +
            (infOptCost T c β ν - infOptCost T c β νHat) +
            (infOptCost T c β νHat - infOptCost THat cHat β νHat))| ≤
        (S + 2 * B + LK * lam) + LK * empConcConst X N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine sum_toReal_mul_le (symStepLaw N T x γ) _
        (fun x₁ ↦ pmfTvDist (empiricalPMF x₁) ν) (B := S + 2 * B + LK * lam) hLK0 (fun x₁ ↦ ?_)
        (sum_symStepLaw_pmfTvDist_le N T x γ)
      have ha1 := hS_ge x₁
      have ha2 := abs_infOptCost_sub_le_of_mismatch_nonneg hT hc hKc hbd hmis hβ0 hβ1 hβK
        (empiricalPMF x₁)
      have ha3 := abs_infOptCost_sub_le_of_nonneg hT hc hbd hβ0 hβ1 hβK (empiricalPMF x₁) ν
      have ha4 : |infOptCost T c β ν - infOptCost T c β νHat| ≤ LK * lam :=
        (abs_infOptCost_sub_le_of_nonneg hT hc hbd hβ0 hβ1 hβK ν νHat).trans
          (mul_le_mul_of_nonneg_left (pmfTvDist_meanFieldStep_meanFieldStep_le hmis μ γ) hLK0)
      have ha5 : |infOptCost T c β νHat - infOptCost THat cHat β νHat| ≤ B := by
        rw [abs_sub_comm]
        exact abs_infOptCost_sub_le_of_mismatch_nonneg hT hc hKc hbd hmis hβ0 hβ1 hβK νHat
      have htri := habs5
        (symClosedLoopCost N T c β x₁ gHat - infOptCost THat cHat β (empiricalPMF x₁))
        (infOptCost THat cHat β (empiricalPMF x₁) - infOptCost T c β (empiricalPMF x₁))
        (infOptCost T c β (empiricalPMF x₁) - infOptCost T c β ν)
        (infOptCost T c β ν - infOptCost T c β νHat)
        (infOptCost T c β νHat - infOptCost THat cHat β νHat)
      dsimp only [fDiff] at ha1; linarith
    have hcost := abs_meanFieldCost_sub_meanFieldCost_le hmis μ γ
    dsimp only [fDiff]; rw [hsplit]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hβ0]
    exact (add_le_add hcost (mul_le_mul_of_nonneg_left hstep_sum hβ0)).trans_eq (by ring)
  have hS_le : S ≤ lam + β * S + 2 * β * B + β * LK * lam + β * LK * empConcConst X N :=
    Finset.sup'_le _ _ fun x _ ↦ hdiff_le x
  have hdiv : S ≤ (lam + 2 * β * B + β * LK * lam + β * LK * empConcConst X N) / (1 - β) :=
    (le_div_iff₀ h1β).mpr (by linarith)
  exact (hS_ge x₀).trans
    (hdiv.trans_eq (by dsimp only [B, LK, C, K]; field_simp [h1β.ne', h1βK.ne']; ring))

/-- Finite-population closed-loop suboptimality bound for nonnegative bounded stage costs
`0 ≤ c ≤ M_c` under model mismatch `lam` when `β * (K_f + mfcDobrushinCoeff T) < 1`. -/
theorem closed_loop_fin_error_bound_of_nonneg {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_f K_c M_c lam β : ℝ} (hT : IsLipschitzKernel T K_f)
    (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U)
    (hgHat : ∀ μ, infPolicyCost THat cHat β μ gHat = infOptCost THat cHat β μ)
    (x₀ : Fin N → X) :
    symClosedLoopCost N T c β x₀ gHat - measMdpOptCost N T c β (mkEmpState x₀) ≤
      lam * ((2 * (β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1)) /
        ((1 - β) ^ 2 * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      empConcConst X N * (4 * β * (M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := x₀ 0
  have hu0 : U := Classical.choice (PMF.support_nonempty (gHat (empiricalPMF x₀) hx0)).nonempty
  let _ : Nonempty U := ⟨hu0⟩
  have hMc : 0 ≤ M_c :=
    (hbd hx0 hu0 (empiricalPMF x₀)).1.trans (hbd hx0 hu0 (empiricalPMF x₀)).2
  let K := K_f + mfcDobrushinCoeff T; let C := M_c + K_c
  have hconc0 : 0 ≤ empConcConst X N * (β * C / ((1 - β) * (1 - β * K))) :=
    mul_nonneg (empConcConst_nonneg X N) (div_nonneg (mul_nonneg hβ0 (add_nonneg hMc hKc))
      (mul_pos (sub_pos.mpr hβ1) (sub_pos.mpr hβK)).le)
  have h1 := (abs_le.mp (abs_symClosedLoopCost_sub_infOptCost_hat_le_of_nonneg N hT hc hKc hbd
    hmis hβ0 hβ1 hβK gHat hgHat x₀)).2
  have h2 := (abs_le.mp (abs_infOptCost_sub_le_of_mismatch_nonneg hT hc hKc hbd hmis
    hβ0 hβ1 hβK (empiricalPMF x₀))).2
  have h3 := (abs_le.mp (abs_measMdpOptCost_sub_infOptCost_le_of_nonneg N hT hc hKc hbd
    hβ0 hβ1 hβK (mkEmpState x₀))).1
  rw [coe_mkEmpState] at h3
  have hdiff : lam * ((2 * (β * C - β * K + 1)) / ((1 - β) ^ 2 * (1 - β * K))) +
        empConcConst X N * (4 * β * C / ((1 - β) * (1 - β * K))) -
      (lam * (((1 + β) * (β * C - β * K + 1)) / ((1 - β) ^ 2 * (1 - β * K))) +
        empConcConst X N * (β * C / ((1 - β) * (1 - β * K))) +
        lam * ((β * C - β * K + 1) / ((1 - β) * (1 - β * K))) +
        (2 * β * C / ((1 - β) * (1 - β * K))) * empConcConst X N) =
      empConcConst X N * (β * C / ((1 - β) * (1 - β * K))) := by
    field_simp [(sub_pos.mpr hβ1).ne', (sub_pos.mpr hβK).ne']; ring
  dsimp only [C, K] at hconc0 hdiff; linarith

/-- Vector-team form of the finite-population closed-loop error bound against `vecTeamOptCost`. -/
theorem closed_loop_vecTeam_error_bound_of_nonneg {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_f K_c M_c lam β : ℝ} (hT : IsLipschitzKernel T K_f)
    (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U)
    (hgHat : ∀ μ, infPolicyCost THat cHat β μ gHat = infOptCost THat cHat β μ)
    (x₀ : Fin N → X) :
    symClosedLoopCost N T c β x₀ gHat - vecTeamOptCost N T c β x₀ ≤
      lam * ((2 * (β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1)) /
        ((1 - β) ^ 2 * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      empConcConst X N * (4 * β * (M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  let _ : Nonempty U :=
    ⟨Classical.choice (PMF.support_nonempty (gHat (empiricalPMF x₀) (x₀ 0))).nonempty⟩
  rw [← thm1_1_value_eq N T c hβ0 hβ1 x₀]
  exact closed_loop_fin_error_bound_of_nonneg N hT hc hKc hbd hmis hβ0 hβ1 hβK gHat hgHat x₀

/-- Finite-population closed-loop suboptimality bound for general signed bounded stage costs
`|c| ≤ M_c`, with Lipschitz constant `C = 2 * M_c + K_c`. -/
theorem closed_loop_fin_error_bound {X U : Type*} [Fintype X] [Fintype U]
    (N : ℕ) [NeZero N] {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ}
    {K_f K_c M_c lam β : ℝ} (hT : IsLipschitzKernel T K_f)
    (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : IsBoundedCost c M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U)
    (hgHat : ∀ μ, infPolicyCost THat cHat β μ gHat = infOptCost THat cHat β μ)
    (x₀ : Fin N → X) :
    symClosedLoopCost N T c β x₀ gHat - measMdpOptCost N T c β (mkEmpState x₀) ≤
      lam * ((2 * (β * (2 * M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1)) /
        ((1 - β) ^ 2 * (1 - β * (K_f + mfcDobrushinCoeff T)))) +
      empConcConst X N * (4 * β * (2 * M_c + K_c) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  let _ : Nonempty U :=
    ⟨Classical.choice (PMF.support_nonempty (gHat (empiricalPMF x₀) (x₀ 0))).nonempty⟩
  obtain ⟨hcPos, hbdPos, hmisPos, hbcHat⟩ := shift_cost_nonneg_hypotheses hc hbd hmis
  have hgHat' : ∀ μ,
      infPolicyCost THat (fun x u ν ↦ cHat x u ν + M_c) β μ gHat =
        infOptCost THat (fun x u ν ↦ cHat x u ν + M_c) β μ := fun μ ↦ by
    rw [infPolicyCost_add_const THat hbcHat hβ0 hβ1 M_c μ gHat,
      infOptCost_add_const THat hbcHat hβ0 hβ1 M_c μ, hgHat μ]
  have hres := closed_loop_fin_error_bound_of_nonneg N hT hcPos hKc hbdPos hmisPos
    hβ0 hβ1 hβK gHat hgHat' x₀
  rwa [symClosedLoopCost_add_const N T c hβ0 hβ1 M_c x₀ gHat,
    measMdpOptCost_add_const N T c hβ0 hβ1 M_c (mkEmpState x₀), add_sub_add_right_eq_sub] at hres

end FiniteClosedLoopError

section FiniteNonVacuityWitness

/-- Joint finite-population non-vacuity witness on `X = Fin 2`, `U = Fin 2` instantiating
`abs_measMdpOptCost_sub_infOptCost_le_of_nonneg`, `open_loop_fin_error_bound_of_nonneg`, and
`closed_loop_fin_error_bound_of_nonneg` at `(witnessT, witnessTHat, witnessC, witnessCHat,
witnessGHat)` with `β = 1 / 2` for every `N ≥ 1` and every `x₀ : Fin N → Fin 2`. -/
theorem witness_fin_joint_nonvacuity (N : ℕ) [NeZero N] (x₀ : Fin N → Fin 2) :
    IsLipschitzKernel witnessT (1 / 4) ∧ IsLipschitzCost witnessC (1 / 4) ∧
      (∀ x u ν, 0 ≤ witnessC x u ν ∧ witnessC x u ν ≤ 5 / 4) ∧
      0 < mfcDobrushinCoeff witnessT ∧ mfcDobrushinCoeff witnessT ≤ 3 / 4 ∧
      IsModelMismatch witnessT witnessTHat witnessC witnessCHat (1 / 8) ∧
      (∀ μ, infPolicyCost witnessTHat witnessCHat (1 / 2) μ witnessGHat =
        infOptCost witnessTHat witnessCHat (1 / 2) μ) ∧
      |measMdpOptCost N witnessT witnessC (1 / 2) (mkEmpState x₀) -
          infOptCost witnessT witnessC (1 / 2) (empiricalPMF x₀)| ≤
        (2 * (1 / 2 : ℝ) * (5 / 4 + 1 / 4) /
          ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT)))) *
          empConcConst (Fin 2) N ∧
      symOpenLoopCost N witnessT witnessC (1 / 2) x₀
          (openLoopPolicySeq witnessTHat witnessGHat (empiricalPMF x₀)) -
          measMdpOptCost N witnessT witnessC (1 / 2) (mkEmpState x₀) ≤
        2 * (1 / 8 : ℝ) * (((1 / 2 : ℝ) * (5 / 4 + 1 / 4) -
            (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT) + 1) /
          ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT)))) +
        empConcConst (Fin 2) N * (4 * (1 / 2 : ℝ) * (5 / 4 + 1 / 4) /
          ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT)))) ∧
      symClosedLoopCost N witnessT witnessC (1 / 2) x₀ witnessGHat -
          measMdpOptCost N witnessT witnessC (1 / 2) (mkEmpState x₀) ≤
        (1 / 8 : ℝ) * ((2 * ((1 / 2 : ℝ) * (5 / 4 + 1 / 4) -
            (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT) + 1)) /
          ((1 - (1 / 2 : ℝ)) ^ 2 *
            (1 - (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT)))) +
        empConcConst (Fin 2) N * (4 * (1 / 2 : ℝ) * (5 / 4 + 1 / 4) /
          ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT)))) := by
  obtain ⟨hT, hc, hbd, hdob_pos, hdob_le, hmis, hopt, _, _⟩ :=
    witness_joint_nonvacuity (empiricalPMF x₀)
  have hβK : (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT) < 1 := by linarith
  have hval := abs_measMdpOptCost_sub_infOptCost_le_of_nonneg N hT hc (by norm_num)
    hbd (by norm_num) (by norm_num) hβK (mkEmpState x₀)
  rw [coe_mkEmpState] at hval
  exact ⟨hT, hc, hbd, hdob_pos, hdob_le, hmis, hopt, hval,
    open_loop_fin_error_bound_of_nonneg N hT (by norm_num) hc (by norm_num) hbd hmis
      (by norm_num) (by norm_num) hβK witnessGHat x₀ (hopt (empiricalPMF x₀)),
    closed_loop_fin_error_bound_of_nonneg N hT hc (by norm_num) hbd hmis
      (by norm_num) (by norm_num) hβK witnessGHat hopt x₀⟩

end FiniteNonVacuityWitness

end Papers.arxiv_2408_00991

end
