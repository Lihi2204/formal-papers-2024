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

public import Papers.arxiv_2408_00991.InfinitePopulationBellman

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Infinite-Population Control Error Bounds under Model Mismatch

Optimal-value discrepancy bounds, closed-loop and open-loop performance-loss bounds for policies
designed on misspecified mean-field models, sharpness counterexamples for signed stage costs, and
a joint intended-domain non-vacuity witness from Section 4.1 and Appendix B of Erhan Bayraktar
and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field Control*,
`arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Value mismatch**: `abs_infOptCost_sub_le_of_mismatch_nonneg`,
  `abs_infOptCost_sub_le_of_mismatch`, `counterexample_signed_lemma_mod_dis`.
- **Closed-loop & open-loop error**: `abs_infPolicyCost_sub_infOptCost_hat_le_of_nonneg`,
  `closed_loop_inf_error_bound_of_nonneg`, `closed_loop_inf_error_bound`,
  `pmfTvDist_mfTrajOpen_sub_mfTraj_le`, `tsum_pow_mul_sum_range_pow`,
  `open_loop_inf_error_bound_of_nonneg`, `open_loop_inf_error_bound`.
- **Joint witness**: `witnessT`, `witnessTHat`, `witnessC`, `witnessCHat`, `witnessGHat`,
  `witness_joint_nonvacuity`.

## Formalization notes

Signed costs `|c| ≤ M_c` require `2 * M_c + K_c` (`counterexample_signed_lemma_mod_dis`), and
`tsum_pow_mul_sum_range_pow` evaluates the open-loop geometric double sum uniformly at `K = 1`.
-/

public section

namespace Papers.arxiv_2408_00991

open ProbabilityTheory Set
open scoped BigOperators ENNReal

section LemmaModDis

variable {X U : Type*}

/-- Optimal-value discrepancy under uniform model mismatch `lam` for nonnegative bounded costs
`0 ≤ c ≤ M_c` when `β * (K_f + mfcDobrushinCoeff T) < 1`:
`|infOptCost THat cHat β μ₀ - infOptCost T c β μ₀| ≤
  lam * ((β * C - β * K + 1) / ((1 - β) * (1 - β * K)))`
where `C = M_c + K_c` and `K = K_f + mfcDobrushinCoeff T`. -/
theorem abs_infOptCost_sub_le_of_mismatch_nonneg [Fintype X] [Fintype U] [Nonempty U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1) (μ₀ : PMF X) :
    |infOptCost THat cHat β μ₀ - infOptCost T c β μ₀| ≤
      lam * ((β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ₀).nonempty
  have : Nonempty X := ⟨hx0⟩
  have hMc : 0 ≤ M_c :=
    (hbd hx0 (Classical.arbitrary U) μ₀).1.trans (hbd hx0 (Classical.arbitrary U) μ₀).2
  have hlam : 0 ≤ lam := hmis.nonneg
  have hbc := isBoundedCost_of_nonneg hbd; have hbcHat := hmis.isBoundedCost_hat hbc
  let K := K_f + mfcDobrushinCoeff T; let C := M_c + K_c; let LK := C / (1 - β * K)
  have h1βK : 0 < 1 - β * K := sub_pos.mpr hβK; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hLK0 : 0 ≤ LK := div_nonneg (add_nonneg hMc hKc) h1βK.le
  let D : Set ℝ := {d | ∃ μ : PMF X, d = |infOptCost THat cHat β μ - infOptCost T c β μ|}
  let S := sSup D
  have hneD : D.Nonempty := ⟨|infOptCost THat cHat β μ₀ - infOptCost T c β μ₀|, μ₀, rfl⟩
  have hbddD : BddAbove D := by
    refine ⟨(M_c + lam) / (1 - β) + M_c / (1 - β), ?_⟩; rintro _ ⟨μ, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (abs_infOptCost_le THat hbcHat hβ0 hβ1 μ)
      (abs_infOptCost_le T hbc hβ0 hβ1 μ))
  have hdiff_le (μ : PMF X) :
      |infOptCost THat cHat β μ - infOptCost T c β μ| ≤ lam + β * S + β * LK * lam := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hupper : infOptCost THat cHat β μ - infOptCost T c β μ ≤
        lam + β * S + β * LK * lam + ε := by
      let B1 : Set ℝ := {v | ∃ γ : X → PMF U,
        v = meanFieldCost c μ γ + β * infOptCost T c β (meanFieldStep T μ γ)}
      have hneB1 : B1.Nonempty := ⟨_, fun _ ↦ PMF.pure (Classical.arbitrary U), rfl⟩
      obtain ⟨_, ⟨γ, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hneB1 (lt_add_of_pos_right (sInf B1) hε)
      rw [← infOptCost_bellman T hbc hβ0 hβ1 μ] at hv
      have hhat := infOptCost_le_bellman THat hbcHat hβ0 hβ1 μ γ
      have hcost : meanFieldCost cHat μ γ - meanFieldCost c μ γ ≤ lam := by
        have hm := abs_meanFieldCost_sub_meanFieldCost_le hmis μ γ
        rw [abs_sub_comm] at hm; exact (abs_le.mp hm).2
      have hS := (le_abs_self _).trans (le_csSup hbddD ⟨meanFieldStep THat μ γ, rfl⟩)
      have hL : infOptCost T c β (meanFieldStep THat μ γ) -
          infOptCost T c β (meanFieldStep T μ γ) ≤ LK * lam := by
        have h1 := (abs_le.mp (abs_infOptCost_sub_le_of_nonneg hT hc hbd hβ0 hβ1 hβK
          (meanFieldStep THat μ γ) (meanFieldStep T μ γ))).2
        have h2 := pmfTvDist_meanFieldStep_meanFieldStep_le hmis μ γ
        rw [pmfTvDist_comm] at h2; exact h1.trans (mul_le_mul_of_nonneg_left h2 hLK0)
      linarith [mul_le_mul_of_nonneg_left (add_le_add hS hL) hβ0]
    have hlower : infOptCost T c β μ - infOptCost THat cHat β μ ≤
        lam + β * S + β * LK * lam + ε := by
      let B2 : Set ℝ := {v | ∃ γ : X → PMF U,
        v = meanFieldCost cHat μ γ + β * infOptCost THat cHat β (meanFieldStep THat μ γ)}
      have hneB2 : B2.Nonempty := ⟨_, fun _ ↦ PMF.pure (Classical.arbitrary U), rfl⟩
      obtain ⟨_, ⟨γ, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hneB2 (lt_add_of_pos_right (sInf B2) hε)
      rw [← infOptCost_bellman THat hbcHat hβ0 hβ1 μ] at hv
      have htrue := infOptCost_le_bellman T hbc hβ0 hβ1 μ γ
      have hcost := (abs_le.mp (abs_meanFieldCost_sub_meanFieldCost_le hmis μ γ)).2
      have hL := (abs_le.mp (abs_infOptCost_sub_le_of_nonneg hT hc hbd hβ0 hβ1 hβK
        (meanFieldStep T μ γ) (meanFieldStep THat μ γ))).2.trans
        (mul_le_mul_of_nonneg_left (pmfTvDist_meanFieldStep_meanFieldStep_le hmis μ γ) hLK0)
      have hS : infOptCost T c β (meanFieldStep THat μ γ) -
          infOptCost THat cHat β (meanFieldStep THat μ γ) ≤ S := by
        rw [← neg_sub]; exact (neg_le_abs _).trans (le_csSup hbddD ⟨meanFieldStep THat μ γ, rfl⟩)
      linarith [mul_le_mul_of_nonneg_left (add_le_add hL hS) hβ0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS_le : S ≤ lam + β * S + β * LK * lam :=
    csSup_le hneD (by rintro _ ⟨μ, rfl⟩; exact hdiff_le μ)
  have hS_bd : S ≤ lam * ((β * C - β * K + 1) / ((1 - β) * (1 - β * K))) := by
    have hdiv : S ≤ lam * (1 + β * LK) / (1 - β) := (le_div_iff₀ h1β).mpr (by linarith)
    refine hdiv.trans_eq ?_; dsimp only [LK, C, K]; field_simp [h1β.ne', h1βK.ne']; ring
  exact (le_csSup hbddD ⟨μ₀, rfl⟩).trans hS_bd

/-- Optimal-value discrepancy under uniform model mismatch `lam` for general signed bounded costs
`|c| ≤ M_c` when `β * (K_f + mfcDobrushinCoeff T) < 1`:
`|infOptCost THat cHat β μ₀ - infOptCost T c β μ₀| ≤
  lam * ((β * (2 * M_c + K_c) - β * K + 1) / ((1 - β) * (1 - β * K)))`. -/
theorem abs_infOptCost_sub_le_of_mismatch [Fintype X] [Fintype U] [Nonempty U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : IsBoundedCost c M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1) (μ₀ : PMF X) :
    |infOptCost THat cHat β μ₀ - infOptCost T c β μ₀| ≤
      lam * ((β * (2 * M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  obtain ⟨hcPos, hbdPos, hmisPos, hbcHat⟩ := shift_cost_nonneg_hypotheses hc hbd hmis
  have hres := abs_infOptCost_sub_le_of_mismatch_nonneg hT hcPos hKc hbdPos hmisPos
    hβ0 hβ1 hβK μ₀
  rwa [infOptCost_add_const THat hbcHat hβ0 hβ1 M_c μ₀,
    infOptCost_add_const T hbd hβ0 hβ1 M_c μ₀, add_sub_add_right_eq_sub] at hres

private noncomputable def ceErrSignedCost (x : Fin 2) (_ : Unit) (_ : PMF (Fin 2)) : ℝ :=
  if x = 0 then 1 else -1
private noncomputable def ceErrSignedCostHat (x : Fin 2) (u : Unit) (μ : PMF (Fin 2)) : ℝ :=
  ceErrSignedCost x u μ - 1 / 2
private noncomputable def ceErrConstKernel (q : PMF (Fin 2)) (_ : Fin 2) (_ : Unit)
    (_ : PMF (Fin 2)) : PMF (Fin 2) := q

private lemma ceErrConstKernel_step (q μ : PMF (Fin 2)) (γ : Fin 2 → PMF Unit) :
    meanFieldStep (ceErrConstKernel q) μ γ = q := by
  have hk : policyStepKernel (ceErrConstKernel q) μ γ = fun _ ↦ q := by
    ext z y; rw [policyStepKernel_def]; exact congrArg (fun p ↦ p y) ((γ z).bind_const q)
  rw [meanFieldStep_def, hk, PMF.bind_const]

private lemma ceErrConstKernel_dob (q : PMF (Fin 2)) :
    mfcDobrushinCoeff (ceErrConstKernel q) = 0 := by
  refine le_antisymm ?_ (mfcDobrushinCoeff_nonneg _); rw [mfcDobrushinCoeff_def]
  refine csSup_le ⟨0, PMF.pure 0, fun _ ↦ PMF.pure (), 0, 0, (pmfTvDist_self _).symm⟩ ?_
  rintro _ ⟨μ, γ, x, x', rfl⟩
  have hc (z : Fin 2) : policyStepKernel (ceErrConstKernel q) μ γ z = q := by
    rw [policyStepKernel_def]; exact (γ z).bind_const q
  rw [hc x, hc x', pmfTvDist_self]

private lemma ceErr_toReal_unit_pmf (q : PMF Unit) : (q ()).toReal = 1 := by
  simpa using PMF.sum_toReal_eq_one q
private lemma ceErrSignedCost_pure0 (γ : Fin 2 → PMF Unit) :
    meanFieldCost ceErrSignedCost (PMF.pure 0) γ = 1 := by
  simp [meanFieldCost_def, ceErrSignedCost, PMF.pure_apply, Fin.sum_univ_two, ceErr_toReal_unit_pmf]

private lemma infOptCost_eq_of_const {T : Fin 2 → Unit → PMF (Fin 2) → PMF (Fin 2)}
    {c : Fin 2 → Unit → PMF (Fin 2) → ℝ} {β v₀ : ℝ} {μ : PMF (Fin 2)}
    (hopen : ∀ γSeq : ℕ → Fin 2 → PMF Unit, infOpenCost T c β μ γSeq = v₀) :
    infOptCost T c β μ = v₀ := by
  rw [infOptCost_def]
  have heq : {v | ∃ γSeq, v = infOpenCost T c β μ γSeq} = {v₀} := by
    ext v; constructor
    · rintro ⟨γSeq, rfl⟩; exact hopen γSeq
    · rintro rfl; exact ⟨fun _ _ ↦ PMF.pure (), (hopen _).symm⟩
  rw [heq, csInf_singleton]

/-- Counterexample showing nonnegativity `0 ≤ c` (or the factor `2 * M_c`) is necessary in the
optimal-value mismatch bound: on `X = Fin 2`, `U = Unit`, with
`c(x, u, μ) = if x = 0 then 1 else -1` (`|c| ≤ 1`, `K_c = 0`), `cHat = c - 1 / 2`,
`T = PMF.pure 0` (`K_f = 0`, `δ_T = 0`), `THat = bernoulliPMF (1 / 2)` (`lam = 1 / 2`), and
`β = 1 / 2`, the true value difference equals `2 > 3 / 2`. -/
theorem counterexample_signed_lemma_mod_dis :
    let c : Fin 2 → Unit → PMF (Fin 2) → ℝ := fun x _ _ ↦ if x = 0 then 1 else -1
    let cHat : Fin 2 → Unit → PMF (Fin 2) → ℝ := fun x u μ ↦ c x u μ - 1 / 2
    let T : Fin 2 → Unit → PMF (Fin 2) → PMF (Fin 2) := fun _ _ _ ↦ PMF.pure 0
    let THat : Fin 2 → Unit → PMF (Fin 2) → PMF (Fin 2) := fun _ _ _ ↦ bernoulliPMF (1 / 2)
    IsBoundedCost c 1 ∧ IsLipschitzCost c 0 ∧ IsLipschitzKernel T 0 ∧
      mfcDobrushinCoeff T = 0 ∧ IsModelMismatch T THat c cHat (1 / 2) ∧
      |infOptCost THat cHat (1 / 2) (PMF.pure 0) - infOptCost T c (1 / 2) (PMF.pure 0)| = 2 ∧
      (1 / 2 : ℝ) * (((1 / 2 : ℝ) * (1 + 0) - (1 / 2 : ℝ) * (0 + mfcDobrushinCoeff T) + 1) /
        ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) * (0 + mfcDobrushinCoeff T)))) <
        |infOptCost THat cHat (1 / 2) (PMF.pure 0) - infOptCost T c (1 / 2) (PMF.pure 0)| := by
  intro c cHat T THat
  have hc_eq : c = ceErrSignedCost := rfl; have hcHat_eq : cHat = ceErrSignedCostHat := rfl
  have hT_eq : T = ceErrConstKernel (PMF.pure 0) := rfl
  have hTHat_eq : THat = ceErrConstKernel (bernoulliPMF (1 / 2)) := rfl
  rw [hc_eq, hcHat_eq, hT_eq, hTHat_eq]
  have hc_bd := (isBoundedCost_iff ceErrSignedCost 1).mpr fun x _ _ ↦ by
    fin_cases x <;> simp [ceErrSignedCost]
  have hc_lip := (isLipschitzCost_iff ceErrSignedCost 0).mpr fun x _ _ _ ↦ by simp [ceErrSignedCost]
  have hT_lip := (isLipschitzKernel_iff (ceErrConstKernel (PMF.pure 0)) 0).mpr fun _ _ _ _ ↦ by
    simp [ceErrConstKernel]
  have hdob := ceErrConstKernel_dob (PMF.pure 0)
  have hmis : IsModelMismatch (ceErrConstKernel (PMF.pure 0))
      (ceErrConstKernel (bernoulliPMF (1 / 2))) ceErrSignedCost ceErrSignedCostHat (1 / 2) :=
    (isModelMismatch_iff _ _ _ _ _).mpr
      ⟨fun _ _ _ ↦ by dsimp only [ceErrSignedCostHat, ceErrSignedCost]; norm_num,
       fun _ _ _ ↦ by
         rw [ceErrConstKernel, ceErrConstKernel, pmfTvDist_fin_two]
         simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
         rw [toReal_bernoulliPMF_zero (by norm_num) (by norm_num)]; norm_num⟩
  have hcHat_bd := (isBoundedCost_iff ceErrSignedCostHat (3 / 2)).mpr fun x _ _ ↦ by
    dsimp only [ceErrSignedCostHat, ceErrSignedCost]; fin_cases x <;> norm_num
  have hopt_T :
      infOptCost (ceErrConstKernel (PMF.pure 0)) ceErrSignedCost (1 / 2) (PMF.pure 0) = 2 :=
    infOptCost_eq_of_const fun γSeq ↦ by
      have hct (t : ℕ) : meanFieldCost ceErrSignedCost
          (mfTrajOpen (ceErrConstKernel (PMF.pure 0)) γSeq (PMF.pure 0) t) (γSeq t) = 1 := by
        cases t <;> simp [mfTrajOpen_zero, mfTrajOpen_succ, ceErrConstKernel_step,
          ceErrSignedCost_pure0]
      rw [infOpenCost_def]; simp_rw [hct, mul_one]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hopt_THat : infOptCost (ceErrConstKernel (bernoulliPMF (1 / 2))) ceErrSignedCostHat
      (1 / 2) (PMF.pure 0) = 0 := by
    have hcost0 (γ : Fin 2 → PMF Unit) :
        meanFieldCost ceErrSignedCostHat (PMF.pure 0) γ = 1 / 2 := by
      rw [meanFieldCost_def, Fin.sum_univ_two]
      simp only [Fin.isValue, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, one_ne_zero,
        ENNReal.toReal_zero, zero_mul, add_zero, Fintype.univ_ofSubsingleton, Finset.sum_singleton,
        ceErr_toReal_unit_pmf, ceErrSignedCostHat, ceErrSignedCost]; norm_num
    have hcost_b (γ : Fin 2 → PMF Unit) :
        meanFieldCost ceErrSignedCostHat (bernoulliPMF (1 / 2)) γ = -(1 / 2) := by
      rw [meanFieldCost_def, Fin.sum_univ_two]
      simp only [Fin.isValue, Fintype.univ_ofSubsingleton, Finset.sum_singleton,
        ceErr_toReal_unit_pmf, one_mul, ceErrSignedCostHat, ceErrSignedCost, ↓reduceIte,
        one_ne_zero]
      rw [toReal_bernoulliPMF_zero (by norm_num) (by norm_num),
        toReal_bernoulliPMF_one (by norm_num) (by norm_num)]; norm_num
    refine infOptCost_eq_of_const fun γSeq ↦ ?_
    rw [infOpenCost_bellman _ hcHat_bd (by norm_num) (by norm_num) (PMF.pure 0) γSeq,
      ceErrConstKernel_step, hcost0]
    have hct (t : ℕ) : meanFieldCost ceErrSignedCostHat
        (mfTrajOpen (ceErrConstKernel (bernoulliPMF (1 / 2))) (fun k ↦ γSeq (k + 1))
          (bernoulliPMF (1 / 2)) t) (γSeq (t + 1)) = -(1 / 2) := by
      cases t <;> simp only [mfTrajOpen_zero, mfTrajOpen_succ, ceErrConstKernel_step, hcost_b]
    have htail : infOpenCost (ceErrConstKernel (bernoulliPMF (1 / 2))) ceErrSignedCostHat (1 / 2)
        (bernoulliPMF (1 / 2)) (fun t ↦ γSeq (t + 1)) = -1 := by
      rw [infOpenCost_def]; simp_rw [hct, mul_neg]
      rw [tsum_neg, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rw [htail]; norm_num
  have hdiff : |infOptCost (ceErrConstKernel (bernoulliPMF (1 / 2))) ceErrSignedCostHat
      (1 / 2) (PMF.pure 0) -
      infOptCost (ceErrConstKernel (PMF.pure 0)) ceErrSignedCost (1 / 2) (PMF.pure 0)| = 2 := by
    rw [hopt_THat, hopt_T]; norm_num
  refine ⟨hc_bd, hc_lip, hT_lip, hdob, hmis, hdiff, ?_⟩; rw [hdob, hdiff]; norm_num

end LemmaModDis

section ClosedLoopError

variable {X U : Type*}

private lemma shift_policy_opt [Fintype X] [Fintype U] [Nonempty U]
    (THat : X → U → PMF X → PMF X) {cHat : X → U → PMF X → ℝ} {M_hat β : ℝ}
    (hbcHat : IsBoundedCost cHat M_hat) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (a : ℝ)
    (gHat : PMF X → X → PMF U) (μ : PMF X)
    (hg : infPolicyCost THat cHat β μ gHat = infOptCost THat cHat β μ) :
    infPolicyCost THat (fun x u ν ↦ cHat x u ν + a) β μ gHat =
      infOptCost THat (fun x u ν ↦ cHat x u ν + a) β μ := by
  rw [infPolicyCost_add_const THat hbcHat hβ0 hβ1 a μ gHat,
    infOptCost_add_const THat hbcHat hβ0 hβ1 a μ, hg]

/-- Bound between the true closed-loop value of `gHat` and the approximate optimal value for
nonnegative bounded costs `0 ≤ c ≤ M_c`:
`|infPolicyCost T c β μ₀ gHat - infOptCost THat cHat β μ₀| ≤
  lam * (((1 + β) * (β * C - β * K + 1)) / ((1 - β) ^ 2 * (1 - β * K)))`. -/
theorem abs_infPolicyCost_sub_infOptCost_hat_le_of_nonneg [Fintype X] [Fintype U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U)
    (hgHat : ∀ μ, infPolicyCost THat cHat β μ gHat = infOptCost THat cHat β μ) (μ₀ : PMF X) :
    |infPolicyCost T c β μ₀ gHat - infOptCost THat cHat β μ₀| ≤
      lam * (((1 + β) * (β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1)) /
        ((1 - β) ^ 2 * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ₀).nonempty
  have hu0 : U := Classical.choice (PMF.support_nonempty (gHat μ₀ hx0)).nonempty
  have : Nonempty X := ⟨hx0⟩; have : Nonempty U := ⟨hu0⟩
  have hMc : 0 ≤ M_c := (hbd hx0 hu0 μ₀).1.trans (hbd hx0 hu0 μ₀).2
  have hlam : 0 ≤ lam := hmis.nonneg
  have hbc := isBoundedCost_of_nonneg hbd; have hbcHat := hmis.isBoundedCost_hat hbc
  let K := K_f + mfcDobrushinCoeff T; let C := M_c + K_c; let LK := C / (1 - β * K)
  let B := lam * ((β * C - β * K + 1) / ((1 - β) * (1 - β * K)))
  have h1βK : 0 < 1 - β * K := sub_pos.mpr hβK; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hLK0 : 0 ≤ LK := div_nonneg (add_nonneg hMc hKc) h1βK.le
  let D : Set ℝ := {d | ∃ μ : PMF X, d = |infPolicyCost T c β μ gHat - infOptCost THat cHat β μ|}
  let S := sSup D
  have hneD : D.Nonempty := ⟨|infPolicyCost T c β μ₀ gHat - infOptCost THat cHat β μ₀|, μ₀, rfl⟩
  have hbddD : BddAbove D := by
    refine ⟨M_c / (1 - β) + (M_c + lam) / (1 - β), ?_⟩; rintro _ ⟨μ, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (abs_infPolicyCost_le T hbc hβ0 hβ1 μ gHat)
      (abs_infOptCost_le THat hbcHat hβ0 hβ1 μ))
  have hdiff_le (μ : PMF X) :
      |infPolicyCost T c β μ gHat - infOptCost THat cHat β μ| ≤
        lam + β * S + 2 * β * B + β * LK * lam := by
    let γ := gHat μ; let ν := meanFieldStep T μ γ; let νHat := meanFieldStep THat μ γ
    have hb_true := infPolicyCost_bellman T hbc hβ0 hβ1 μ gHat
    have hb_hat : infOptCost THat cHat β μ =
        meanFieldCost cHat μ γ + β * infOptCost THat cHat β νHat := by
      rw [← hgHat μ, infPolicyCost_bellman THat hbcHat hβ0 hβ1 μ gHat, hgHat νHat]
    have hsplit : infPolicyCost T c β μ gHat - infOptCost THat cHat β μ =
        (meanFieldCost c μ γ - meanFieldCost cHat μ γ) +
          β * ((infPolicyCost T c β ν gHat - infOptCost THat cHat β ν) +
            (infOptCost THat cHat β ν - infOptCost T c β ν) +
            (infOptCost T c β ν - infOptCost T c β νHat) +
            (infOptCost T c β νHat - infOptCost THat cHat β νHat)) := by
      rw [hb_true, hb_hat]; ring
    have h1 := abs_meanFieldCost_sub_meanFieldCost_le hmis μ γ
    have h2 : |infPolicyCost T c β ν gHat - infOptCost THat cHat β ν| ≤ S :=
      le_csSup hbddD ⟨ν, rfl⟩
    have h3 := abs_infOptCost_sub_le_of_mismatch_nonneg hT hc hKc hbd hmis hβ0 hβ1 hβK ν
    have h4 : |infOptCost T c β ν - infOptCost T c β νHat| ≤ LK * lam :=
      (abs_infOptCost_sub_le_of_nonneg hT hc hbd hβ0 hβ1 hβK ν νHat).trans
        (mul_le_mul_of_nonneg_left (pmfTvDist_meanFieldStep_meanFieldStep_le hmis μ γ) hLK0)
    have h5 : |infOptCost T c β νHat - infOptCost THat cHat β νHat| ≤ B := by
      rw [abs_sub_comm]
      exact abs_infOptCost_sub_le_of_mismatch_nonneg hT hc hKc hbd hmis hβ0 hβ1 hβK νHat
    have habs (a b₁ b₂ b₃ b₄ : ℝ) :
        |a + β * (b₁ + b₂ + b₃ + b₄)| ≤ |a| + β * (|b₁| + |b₂| + |b₃| + |b₄|) := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_); rw [abs_mul, abs_of_nonneg hβ0]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) hβ0
    rw [hsplit]; exact (habs _ _ _ _ _).trans ((add_le_add h1 (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add h2 h3) h4) h5) hβ0)).trans_eq (by ring))
  have hS_le : S ≤ lam + β * S + 2 * β * B + β * LK * lam :=
    csSup_le hneD (by rintro _ ⟨μ, rfl⟩; exact hdiff_le μ)
  have hS_bd : S ≤ lam * (((1 + β) * (β * C - β * K + 1)) / ((1 - β) ^ 2 * (1 - β * K))) := by
    have hdiv : S ≤ (lam + 2 * β * B + β * LK * lam) / (1 - β) :=
      (le_div_iff₀ h1β).mpr (by linarith)
    refine hdiv.trans_eq ?_; dsimp only [B, LK, C, K]; field_simp [h1β.ne', h1βK.ne']; ring
  exact (le_csSup hbddD ⟨μ₀, rfl⟩).trans hS_bd

/-- Infinite-population closed-loop suboptimality bound for nonnegative bounded costs
`0 ≤ c ≤ M_c` under model mismatch `lam` when `β * (K_f + mfcDobrushinCoeff T) < 1`:
`infPolicyCost T c β μ₀ gHat - infOptCost T c β μ₀ ≤
  2 * lam * ((β * C - β * K + 1) / ((1 - β) ^ 2 * (1 - β * K)))`
where `C = M_c + K_c` and `K = K_f + mfcDobrushinCoeff T`. -/
theorem closed_loop_inf_error_bound_of_nonneg [Fintype X] [Fintype U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U)
    (hgHat : ∀ μ, infPolicyCost THat cHat β μ gHat = infOptCost THat cHat β μ) (μ₀ : PMF X) :
    infPolicyCost T c β μ₀ gHat - infOptCost T c β μ₀ ≤
      2 * lam * ((β * (M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) ^ 2 * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ₀).nonempty
  have : Nonempty U := ⟨Classical.choice (PMF.support_nonempty (gHat μ₀ hx0)).nonempty⟩
  have h1 := (abs_le.mp (abs_infPolicyCost_sub_infOptCost_hat_le_of_nonneg hT hc hKc hbd hmis
    hβ0 hβ1 hβK gHat hgHat μ₀)).2
  have h2 := (abs_le.mp (abs_infOptCost_sub_le_of_mismatch_nonneg hT hc hKc hbd hmis
    hβ0 hβ1 hβK μ₀)).2
  rw [← sub_add_sub_cancel (infPolicyCost T c β μ₀ gHat) (infOptCost THat cHat β μ₀)]
  refine (add_le_add h1 h2).trans_eq ?_
  field_simp [(sub_pos.mpr hβ1).ne', (sub_pos.mpr hβK).ne']; ring

/-- Bound between the true closed-loop value of `gHat` and the approximate optimal value for
general signed bounded costs `|c| ≤ M_c` (`C = 2 * M_c + K_c`). -/
theorem abs_infPolicyCost_sub_infOptCost_hat_le [Fintype X] [Fintype U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : IsBoundedCost c M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U)
    (hgHat : ∀ μ, infPolicyCost THat cHat β μ gHat = infOptCost THat cHat β μ) (μ₀ : PMF X) :
    |infPolicyCost T c β μ₀ gHat - infOptCost THat cHat β μ₀| ≤
      lam * (((1 + β) * (β * (2 * M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1)) /
        ((1 - β) ^ 2 * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ₀).nonempty
  have : Nonempty U := ⟨Classical.choice (PMF.support_nonempty (gHat μ₀ hx0)).nonempty⟩
  obtain ⟨hcPos, hbdPos, hmisPos, hbcHat⟩ := shift_cost_nonneg_hypotheses hc hbd hmis
  have hres := abs_infPolicyCost_sub_infOptCost_hat_le_of_nonneg hT hcPos hKc hbdPos hmisPos
    hβ0 hβ1 hβK gHat (fun μ ↦ shift_policy_opt THat hbcHat hβ0 hβ1 M_c gHat μ (hgHat μ)) μ₀
  rwa [infPolicyCost_add_const T hbd hβ0 hβ1 M_c μ₀ gHat,
    infOptCost_add_const THat hbcHat hβ0 hβ1 M_c μ₀, add_sub_add_right_eq_sub] at hres

/-- Infinite-population closed-loop suboptimality bound for general signed bounded costs
`|c| ≤ M_c` under model mismatch `lam` when `β * (K_f + mfcDobrushinCoeff T) < 1`:
`infPolicyCost T c β μ₀ gHat - infOptCost T c β μ₀ ≤
  2 * lam * ((β * (2 * M_c + K_c) - β * K + 1) / ((1 - β) ^ 2 * (1 - β * K)))`. -/
theorem closed_loop_inf_error_bound [Fintype X] [Fintype U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : IsBoundedCost c M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U)
    (hgHat : ∀ μ, infPolicyCost THat cHat β μ gHat = infOptCost THat cHat β μ) (μ₀ : PMF X) :
    infPolicyCost T c β μ₀ gHat - infOptCost T c β μ₀ ≤
      2 * lam * ((β * (2 * M_c + K_c) - β * (K_f + mfcDobrushinCoeff T) + 1) /
        ((1 - β) ^ 2 * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ₀).nonempty
  have : Nonempty U := ⟨Classical.choice (PMF.support_nonempty (gHat μ₀ hx0)).nonempty⟩
  obtain ⟨hcPos, hbdPos, hmisPos, hbcHat⟩ := shift_cost_nonneg_hypotheses hc hbd hmis
  have hres := closed_loop_inf_error_bound_of_nonneg hT hcPos hKc hbdPos hmisPos
    hβ0 hβ1 hβK gHat (fun μ ↦ shift_policy_opt THat hbcHat hβ0 hβ1 M_c gHat μ (hgHat μ)) μ₀
  rwa [infPolicyCost_add_const T hbd hβ0 hβ1 M_c μ₀ gHat,
    infOptCost_add_const T hbd hβ0 hβ1 M_c μ₀, add_sub_add_right_eq_sub] at hres

end ClosedLoopError

section OpenLoopError

variable {X U : Type*}

/-- Trajectory deviation bound between the true-dynamics open-loop flow and the estimated
closed-loop flow: `pmfTvDist (mfTrajOpen T (openLoopPolicySeq THat gHat μ₀) μ₀ t)
(mfTraj THat gHat μ₀ t) ≤ lam * ∑ n ∈ Finset.range t, (K_f + mfcDobrushinCoeff T) ^ n`. -/
theorem pmfTvDist_mfTrajOpen_sub_mfTraj_le [Fintype X] [Finite U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f lam : ℝ}
    (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f) (hmis : IsModelMismatch T THat c cHat lam)
    (gHat : PMF X → X → PMF U) (μ₀ : PMF X) (t : ℕ) :
    pmfTvDist (mfTrajOpen T (openLoopPolicySeq THat gHat μ₀) μ₀ t) (mfTraj THat gHat μ₀ t) ≤
      lam * ∑ n ∈ Finset.range t, (K_f + mfcDobrushinCoeff T) ^ n := by
  let K := K_f + mfcDobrushinCoeff T
  have hK0 : 0 ≤ K := add_nonneg hKf (mfcDobrushinCoeff_nonneg T)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mfTrajOpen_succ, mfTraj_succ, openLoopPolicySeq_apply]
    let μ' := mfTrajOpen T (openLoopPolicySeq THat gHat μ₀) μ₀ t
    let μHat := mfTraj THat gHat μ₀ t; let γHat := gHat μHat
    calc pmfTvDist (meanFieldStep T μ' γHat) (meanFieldStep THat μHat γHat)
        ≤ pmfTvDist (meanFieldStep T μ' γHat) (meanFieldStep T μHat γHat) +
            pmfTvDist (meanFieldStep T μHat γHat) (meanFieldStep THat μHat γHat) :=
            pmfTvDist_triangle _ _ _
      _ ≤ K * pmfTvDist μ' μHat + lam := add_le_add (pmfTvDist_meanFieldStep_le hT μ' μHat γHat)
            (pmfTvDist_meanFieldStep_meanFieldStep_le hmis μHat γHat)
      _ ≤ K * (lam * ∑ n ∈ Finset.range t, K ^ n) + lam := by
            linarith [mul_le_mul_of_nonneg_left ih hK0]
      _ = lam * (1 + K * ∑ n ∈ Finset.range t, K ^ n) := by ring
      _ = lam * ∑ n ∈ Finset.range (t + 1), K ^ n := by
            congr 1; rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ']

/-- Exact geometric double sum identity for all `K ≥ 0` with `0 ≤ β < 1` and `β * K < 1`
(including `K = 1`): `∑' t : ℕ, β ^ t * ∑ n ∈ Finset.range t, K ^ n = β / ((1 - β) * (1 - β * K))`.
-/
theorem tsum_pow_mul_sum_range_pow {β K : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hK0 : 0 ≤ K) (hβK : β * K < 1) :
    Summable (fun t : ℕ ↦ β ^ t * ∑ n ∈ Finset.range t, K ^ n) ∧
      ∑' t : ℕ, β ^ t * ∑ n ∈ Finset.range t, K ^ n = β / ((1 - β) * (1 - β * K)) := by
  let f : ℕ → ℝ := fun n ↦ (β * K) ^ n; let g : ℕ → ℝ := fun m ↦ β ^ (m + 1)
  have hf_norm : Summable (fun n ↦ ‖f n‖) := by
    have heq : (fun n ↦ ‖f n‖) = f := funext fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (mul_nonneg hβ0 hK0) n)]
    rw [heq]; exact summable_geometric_of_lt_one (mul_nonneg hβ0 hK0) hβK
  have hg_norm : Summable (fun m ↦ ‖g m‖) := by
    have heq : (fun m ↦ ‖g m‖) = g := funext fun m ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hβ0 (m + 1))]
    rw [heq]; simpa [g, pow_succ'] using (summable_geometric_of_lt_one hβ0 hβ1).mul_left β
  have hterm (m : ℕ) : ∑ k ∈ Finset.range (m + 1), f k * g (m - k) =
      β ^ (m + 1) * ∑ k ∈ Finset.range (m + 1), K ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [f, g]
    calc (β * K) ^ k * β ^ (m - k + 1) = (β ^ k * β ^ (m - k + 1)) * K ^ k := by rw [mul_pow]; ring
      _ = β ^ (m + 1) * K ^ k := by rw [← pow_add, show k + (m - k + 1) = m + 1 by omega]
  have hs_shift : Summable (fun m : ℕ ↦ β ^ (m + 1) * ∑ k ∈ Finset.range (m + 1), K ^ k) := by
    simpa only [hterm] using (summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm).of_norm
  have hs : Summable (fun t : ℕ ↦ β ^ t * ∑ n ∈ Finset.range t, K ^ n) :=
    (summable_nat_add_iff 1).mp hs_shift
  have htsum_shift : ∑' m : ℕ, β ^ (m + 1) * ∑ k ∈ Finset.range (m + 1), K ^ k =
      (∑' n, f n) * (∑' m, g m) := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
    exact tsum_congr fun m ↦ (hterm m).symm
  have htsum : ∑' t : ℕ, β ^ t * ∑ n ∈ Finset.range t, K ^ n = β / ((1 - β) * (1 - β * K)) := by
    rw [hs.tsum_eq_zero_add, pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add,
      htsum_shift]
    have hf_sum : ∑' n, f n = (1 - β * K)⁻¹ := tsum_geometric_of_lt_one (mul_nonneg hβ0 hK0) hβK
    have hg_sum : ∑' m, g m = β * (1 - β)⁻¹ := by
      simp_rw [g, pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1]
    rw [hf_sum, hg_sum]; field_simp [(sub_pos.mpr hβ1).ne', (sub_pos.mpr hβK).ne']
  exact ⟨hs, htsum⟩

/-- Bound between the true open-loop value of `openLoopPolicySeq THat gHat μ₀` and the approximate
optimal value for nonnegative bounded costs `0 ≤ c ≤ M_c`:
`|infOpenCost T c β μ₀ (openLoopPolicySeq THat gHat μ₀) - infOptCost THat cHat β μ₀| ≤
  lam * ((β * (C - K) + 1) / ((1 - β) * (1 - β * K)))`. -/
theorem abs_infOpenCost_sub_infOptCost_hat_le_of_nonneg [Fintype X] [Fintype U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U) (μ₀ : PMF X)
    (hgHat : infPolicyCost THat cHat β μ₀ gHat = infOptCost THat cHat β μ₀) :
    |infOpenCost T c β μ₀ (openLoopPolicySeq THat gHat μ₀) - infOptCost THat cHat β μ₀| ≤
      lam * ((β * ((M_c + K_c) - (K_f + mfcDobrushinCoeff T)) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ₀).nonempty
  have hu0 : U := Classical.choice (PMF.support_nonempty (gHat μ₀ hx0)).nonempty
  have : Nonempty X := ⟨hx0⟩; have : Nonempty U := ⟨hu0⟩
  have hMc : 0 ≤ M_c := (hbd hx0 hu0 μ₀).1.trans (hbd hx0 hu0 μ₀).2
  have hlam : 0 ≤ lam := hmis.nonneg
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
    have hfun : γSeq = fun k ↦ gHat (mfTraj THat gHat μ₀ k) :=
      funext fun k ↦ openLoopPolicySeq_def THat gHat μ₀ k
    rw [hfun, ← mfTraj_eq_mfTrajOpen]
  have hs_true := summable_infOpenCost T hbc hβ0 hβ1 μ₀ γSeq
  have hs_hat := summable_infOpenCost THat hbcHat hβ0 hβ1 μ₀ γSeq
  have hs_diff := hs_true.sub hs_hat
  obtain ⟨hs_pow, htsum_pow⟩ := tsum_pow_mul_sum_range_pow hβ0 hβ1 hK0 hβK
  have hs_maj := (hs_pow.mul_left (C * lam)).add
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right lam)
  have hterm (t : ℕ) :
      |β ^ t * meanFieldCost c (mfTrajOpen T γSeq μ₀ t) (γSeq t) -
          β ^ t * meanFieldCost cHat (mfTrajOpen THat γSeq μ₀ t) (γSeq t)| ≤
        (C * lam) * (β ^ t * ∑ n ∈ Finset.range t, K ^ n) + β ^ t * lam := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t), htraj_hat t]
    have hstage : |meanFieldCost c (mfTrajOpen T γSeq μ₀ t) (γSeq t) -
          meanFieldCost cHat (mfTraj THat gHat μ₀ t) (γSeq t)| ≤
        C * (lam * ∑ n ∈ Finset.range t, K ^ n) + lam :=
      (abs_sub_le _ (meanFieldCost c (mfTraj THat gHat μ₀ t) (γSeq t)) _).trans
        ((add_le_add (abs_meanFieldCost_sub_le_of_nonneg hc hbd _ _ _)
          (abs_meanFieldCost_sub_meanFieldCost_le hmis _ _)).trans
          (add_le_add (mul_le_mul_of_nonneg_left
            (pmfTvDist_mfTrajOpen_sub_mfTraj_le hT hKf hmis gHat μ₀ t) hC0) le_rfl))
    exact (mul_le_mul_of_nonneg_left hstage (pow_nonneg hβ0 t)).trans_eq (by ring)
  rw [hhat_eq, infOpenCost_def, infOpenCost_def, ← hs_true.tsum_sub hs_hat]
  calc |∑' t : ℕ, (β ^ t * meanFieldCost c (mfTrajOpen T γSeq μ₀ t) (γSeq t) -
          β ^ t * meanFieldCost cHat (mfTrajOpen THat γSeq μ₀ t) (γSeq t))|
      ≤ ∑' t : ℕ, |β ^ t * meanFieldCost c (mfTrajOpen T γSeq μ₀ t) (γSeq t) -
          β ^ t * meanFieldCost cHat (mfTrajOpen THat γSeq μ₀ t) (γSeq t)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_diff.norm
    _ ≤ ∑' t : ℕ, ((C * lam) * (β ^ t * ∑ n ∈ Finset.range t, K ^ n) + β ^ t * lam) :=
          hs_diff.abs.tsum_le_tsum hterm hs_maj
    _ = lam * ((β * (C - K) + 1) / ((1 - β) * (1 - β * K))) := by
          rw [(hs_pow.mul_left (C * lam)).tsum_add
              ((summable_geometric_of_lt_one hβ0 hβ1).mul_right lam),
            tsum_mul_left, htsum_pow, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1,
            inv_eq_one_div]
          dsimp only [C, K]; field_simp [(sub_pos.mpr hβ1).ne', (sub_pos.mpr hβK).ne']; ring

/-- Infinite-population open-loop suboptimality bound for nonnegative bounded costs
`0 ≤ c ≤ M_c` under model mismatch `lam` when `β * (K_f + mfcDobrushinCoeff T) < 1`. -/
theorem open_loop_inf_error_bound_of_nonneg [Fintype X] [Fintype U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : ∀ x u ν, 0 ≤ c x u ν ∧ c x u ν ≤ M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U) (μ₀ : PMF X)
    (hgHat : infPolicyCost THat cHat β μ₀ gHat = infOptCost THat cHat β μ₀) :
    infOpenCost T c β μ₀ (openLoopPolicySeq THat gHat μ₀) - infOptCost T c β μ₀ ≤
      2 * lam * ((β * ((M_c + K_c) - (K_f + mfcDobrushinCoeff T)) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ₀).nonempty
  have : Nonempty U := ⟨Classical.choice (PMF.support_nonempty (gHat μ₀ hx0)).nonempty⟩
  have h1 := (abs_le.mp (abs_infOpenCost_sub_infOptCost_hat_le_of_nonneg hT hKf hc hKc hbd hmis
    hβ0 hβ1 hβK gHat μ₀ hgHat)).2
  have h2 := (abs_le.mp (abs_infOptCost_sub_le_of_mismatch_nonneg hT hc hKc hbd hmis
    hβ0 hβ1 hβK μ₀)).2
  rw [← sub_add_sub_cancel (infOpenCost T c β μ₀ (openLoopPolicySeq THat gHat μ₀))
    (infOptCost THat cHat β μ₀)]
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Bound between the true open-loop value of `openLoopPolicySeq THat gHat μ₀` and the approximate
optimal value for general signed bounded costs `|c| ≤ M_c` (`C = 2 * M_c + K_c`). -/
theorem abs_infOpenCost_sub_infOptCost_hat_le [Fintype X] [Fintype U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : IsBoundedCost c M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U) (μ₀ : PMF X)
    (hgHat : infPolicyCost THat cHat β μ₀ gHat = infOptCost THat cHat β μ₀) :
    |infOpenCost T c β μ₀ (openLoopPolicySeq THat gHat μ₀) - infOptCost THat cHat β μ₀| ≤
      lam * ((β * ((2 * M_c + K_c) - (K_f + mfcDobrushinCoeff T)) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ₀).nonempty
  have : Nonempty U := ⟨Classical.choice (PMF.support_nonempty (gHat μ₀ hx0)).nonempty⟩
  obtain ⟨hcPos, hbdPos, hmisPos, hbcHat⟩ := shift_cost_nonneg_hypotheses hc hbd hmis
  have hres := abs_infOpenCost_sub_infOptCost_hat_le_of_nonneg hT hKf hcPos hKc hbdPos hmisPos
    hβ0 hβ1 hβK gHat μ₀ (shift_policy_opt THat hbcHat hβ0 hβ1 M_c gHat μ₀ hgHat)
  rwa [infOpenCost_add_const T hbd hβ0 hβ1 M_c μ₀ _,
    infOptCost_add_const THat hbcHat hβ0 hβ1 M_c μ₀, add_sub_add_right_eq_sub] at hres

/-- Infinite-population open-loop suboptimality bound for general signed bounded costs
`|c| ≤ M_c` under model mismatch `lam` when `β * (K_f + mfcDobrushinCoeff T) < 1`. -/
theorem open_loop_inf_error_bound [Fintype X] [Fintype U]
    {T THat : X → U → PMF X → PMF X} {c cHat : X → U → PMF X → ℝ} {K_f K_c M_c lam β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hKf : 0 ≤ K_f) (hc : IsLipschitzCost c K_c) (hKc : 0 ≤ K_c)
    (hbd : IsBoundedCost c M_c) (hmis : IsModelMismatch T THat c cHat lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hβK : β * (K_f + mfcDobrushinCoeff T) < 1)
    (gHat : PMF X → X → PMF U) (μ₀ : PMF X)
    (hgHat : infPolicyCost THat cHat β μ₀ gHat = infOptCost THat cHat β μ₀) :
    infOpenCost T c β μ₀ (openLoopPolicySeq THat gHat μ₀) - infOptCost T c β μ₀ ≤
      2 * lam * ((β * ((2 * M_c + K_c) - (K_f + mfcDobrushinCoeff T)) + 1) /
        ((1 - β) * (1 - β * (K_f + mfcDobrushinCoeff T)))) := by
  have hx0 : X := Classical.choice (PMF.support_nonempty μ₀).nonempty
  have : Nonempty U := ⟨Classical.choice (PMF.support_nonempty (gHat μ₀ hx0)).nonempty⟩
  obtain ⟨hcPos, hbdPos, hmisPos, hbcHat⟩ := shift_cost_nonneg_hypotheses hc hbd hmis
  have hres := open_loop_inf_error_bound_of_nonneg hT hKf hcPos hKc hbdPos hmisPos
    hβ0 hβ1 hβK gHat μ₀ (shift_policy_opt THat hbcHat hβ0 hβ1 M_c gHat μ₀ hgHat)
  rwa [infOpenCost_add_const T hbd hβ0 hβ1 M_c μ₀ _,
    infOptCost_add_const T hbd hβ0 hβ1 M_c μ₀, add_sub_add_right_eq_sub] at hres

end OpenLoopError

section NonVacuityWitness

/-- True transition probability `P(x_{t+1} = 0 | x, u, μ)` in the 2-state, 2-action witness. -/
noncomputable def witnessProb (x u : Fin 2) (μ : PMF (Fin 2)) : ℝ :=
  (if x = 0 then (1 / 2 : ℝ) else 1 / 4) + (if u = 0 then 0 else 1 / 8) + (1 / 4 : ℝ) * (μ 0).toReal
/-- Unfolding formula for `witnessProb`. -/
lemma witnessProb_def (x u : Fin 2) (μ : PMF (Fin 2)) :
    witnessProb x u μ = (if x = 0 then (1 / 2 : ℝ) else 1 / 4) + (if u = 0 then 0 else 1 / 8) +
      (1 / 4 : ℝ) * (μ 0).toReal := (rfl)

/-- Approximate transition probability `P̂(x_{t+1} = 0 | x, u, μ)` in the 2-state witness. -/
noncomputable def witnessProbHat (x u : Fin 2) (μ : PMF (Fin 2)) : ℝ :=
  (if x = 0 then (1 / 2 : ℝ) else 1 / 4) + (if u = 0 then 0 else 1 / 8) + (1 / 8 : ℝ) * (μ 0).toReal
/-- Unfolding formula for `witnessProbHat`. -/
lemma witnessProbHat_def (x u : Fin 2) (μ : PMF (Fin 2)) :
    witnessProbHat x u μ = (if x = 0 then (1 / 2 : ℝ) else 1 / 4) +
      (if u = 0 then 0 else 1 / 8) + (1 / 8 : ℝ) * (μ 0).toReal := (rfl)

/-- True controlled mean-field kernel on `Fin 2 × Fin 2`. -/
noncomputable def witnessT (x u : Fin 2) (μ : PMF (Fin 2)) : PMF (Fin 2) :=
  bernoulliPMF (witnessProb x u μ)
/-- Unfolding formula for `witnessT`. -/
lemma witnessT_def (x u : Fin 2) (μ : PMF (Fin 2)) :
    witnessT x u μ = bernoulliPMF (witnessProb x u μ) := (rfl)

/-- Approximate controlled mean-field kernel on `Fin 2 × Fin 2`. -/
noncomputable def witnessTHat (x u : Fin 2) (μ : PMF (Fin 2)) : PMF (Fin 2) :=
  bernoulliPMF (witnessProbHat x u μ)
/-- Unfolding formula for `witnessTHat`. -/
lemma witnessTHat_def (x u : Fin 2) (μ : PMF (Fin 2)) :
    witnessTHat x u μ = bernoulliPMF (witnessProbHat x u μ) := (rfl)

/-- True stage-wise cost on `Fin 2 × Fin 2`: `1_{u = 1} + (1 / 4) μ(0)`. -/
noncomputable def witnessC (_ u : Fin 2) (μ : PMF (Fin 2)) : ℝ :=
  (if u = 0 then (0 : ℝ) else 1) + (1 / 4 : ℝ) * (μ 0).toReal
/-- Unfolding formula for `witnessC`. -/
lemma witnessC_def (x u : Fin 2) (μ : PMF (Fin 2)) :
    witnessC x u μ = (if u = 0 then (0 : ℝ) else 1) + (1 / 4 : ℝ) * (μ 0).toReal := (rfl)

/-- Approximate stage-wise cost on `Fin 2 × Fin 2`: `1_{u = 1} + (1 / 8) μ(0)`. -/
noncomputable def witnessCHat (_ u : Fin 2) (μ : PMF (Fin 2)) : ℝ :=
  (if u = 0 then (0 : ℝ) else 1) + (1 / 8 : ℝ) * (μ 0).toReal
/-- Unfolding formula for `witnessCHat`. -/
lemma witnessCHat_def (x u : Fin 2) (μ : PMF (Fin 2)) :
    witnessCHat x u μ = (if u = 0 then (0 : ℝ) else 1) + (1 / 8 : ℝ) * (μ 0).toReal := (rfl)

/-- Stationary policy always selecting action `0`. -/
noncomputable def witnessGHat (_ : PMF (Fin 2)) (_ : Fin 2) : PMF (Fin 2) := PMF.pure 0
/-- Unfolding formula for `witnessGHat`. -/
lemma witnessGHat_def (μ : PMF (Fin 2)) (x : Fin 2) : witnessGHat μ x = PMF.pure 0 := (rfl)

private lemma toReal_fin2_mem_Icc (μ : PMF (Fin 2)) : 0 ≤ (μ 0).toReal ∧ (μ 0).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one 0)).trans_eq ENNReal.toReal_one⟩
private lemma toReal_fin2_one (μ : PMF (Fin 2)) : (μ 1).toReal = 1 - (μ 0).toReal := by
  have hsum := PMF.sum_toReal_eq_one μ; rw [Fin.sum_univ_two] at hsum; linarith

private lemma witnessProb_bounds (x u : Fin 2) (μ : PMF (Fin 2)) :
    1 / 4 ≤ witnessProb x u μ ∧ witnessProb x u μ ≤ 7 / 8 := by
  have hμ := toReal_fin2_mem_Icc μ; rw [witnessProb_def]; fin_cases x <;> fin_cases u <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;>
    exact ⟨by linarith, by linarith⟩
private lemma witnessProbHat_bounds (x u : Fin 2) (μ : PMF (Fin 2)) :
    1 / 4 ≤ witnessProbHat x u μ ∧ witnessProbHat x u μ ≤ 3 / 4 := by
  have hμ := toReal_fin2_mem_Icc μ; rw [witnessProbHat_def]; fin_cases x <;> fin_cases u <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;>
    exact ⟨by linarith, by linarith⟩

private lemma toReal_witnessT_zero (x u : Fin 2) (μ : PMF (Fin 2)) :
    (witnessT x u μ 0).toReal = witnessProb x u μ := by
  have hb := witnessProb_bounds x u μ
  rw [witnessT_def]; exact toReal_bernoulliPMF_zero (by linarith) (by linarith)
private lemma toReal_witnessTHat_zero (x u : Fin 2) (μ : PMF (Fin 2)) :
    (witnessTHat x u μ 0).toReal = witnessProbHat x u μ := by
  have hb := witnessProbHat_bounds x u μ
  rw [witnessTHat_def]; exact toReal_bernoulliPMF_zero (by linarith) (by linarith)

private lemma toReal_meanFieldStep_witnessTHat (μ : PMF (Fin 2)) (γ : Fin 2 → PMF (Fin 2)) :
    (meanFieldStep witnessTHat μ γ 0).toReal = 1 / 4 + (3 / 8 : ℝ) * (μ 0).toReal +
      (1 / 8 : ℝ) * ∑ x : Fin 2, (μ x).toReal * (1 - (γ x 0).toReal) := by
  have hrow (x : Fin 2) : (policyStepKernel witnessTHat μ γ x 0).toReal =
      (if x = 0 then (1 / 2 : ℝ) else 1 / 4) + (1 / 8 : ℝ) * (μ 0).toReal +
        (1 / 8 : ℝ) * (1 - (γ x 0).toReal) := by
    rw [toReal_policyStepKernel_apply, Fin.sum_univ_two, toReal_witnessTHat_zero,
      toReal_witnessTHat_zero, toReal_fin2_one (γ x), witnessProbHat_def, witnessProbHat_def]
    fin_cases x <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;> ring
  rw [meanFieldStep_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top x)
      ((policyStepKernel witnessTHat μ γ x).apply_ne_top 0), Fin.sum_univ_two, Fin.sum_univ_two]
  simp_rw [ENNReal.toReal_mul, hrow]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, toReal_fin2_one μ]; ring

private lemma meanFieldCost_witnessCHat (μ : PMF (Fin 2)) (γ : Fin 2 → PMF (Fin 2)) :
    meanFieldCost witnessCHat μ γ =
      (1 / 8 : ℝ) * (μ 0).toReal + ∑ x : Fin 2, (μ x).toReal * (1 - (γ x 0).toReal) := by
  rw [meanFieldCost_def]
  have hin (x : Fin 2) : ∑ u : Fin 2, (γ x u).toReal * witnessCHat x u μ =
      (1 / 8 : ℝ) * (μ 0).toReal + (1 - (γ x 0).toReal) := by
    rw [Fin.sum_univ_two, toReal_fin2_one (γ x), witnessCHat_def, witnessCHat_def]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  simp_rw [hin, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one μ, one_mul]

/-- Joint intended-domain non-vacuity witness on `Fin 2 × Fin 2` satisfying all regularity,
contraction, mismatch, and policy-optimality hypotheses simultaneously (`K_f = 1 / 4`,
`K_c = 1 / 4`, `0 < mfcDobrushinCoeff witnessT ≤ 3 / 4`, `lam = 1 / 8`, `β = 1 / 2`). -/
theorem witness_joint_nonvacuity (μ₀ : PMF (Fin 2)) :
    IsLipschitzKernel witnessT (1 / 4) ∧ IsLipschitzCost witnessC (1 / 4) ∧
      (∀ x u ν, 0 ≤ witnessC x u ν ∧ witnessC x u ν ≤ 5 / 4) ∧
      0 < mfcDobrushinCoeff witnessT ∧ mfcDobrushinCoeff witnessT ≤ 3 / 4 ∧
      IsModelMismatch witnessT witnessTHat witnessC witnessCHat (1 / 8) ∧
      (∀ μ, infPolicyCost witnessTHat witnessCHat (1 / 2) μ witnessGHat =
        infOptCost witnessTHat witnessCHat (1 / 2) μ) ∧
      infPolicyCost witnessT witnessC (1 / 2) μ₀ witnessGHat -
          infOptCost witnessT witnessC (1 / 2) μ₀ ≤
        2 * (1 / 8 : ℝ) * (((1 / 2 : ℝ) * ((5 / 4 : ℝ) + 1 / 4) -
            (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT) + 1) /
          ((1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT)))) ∧
      infOpenCost witnessT witnessC (1 / 2) μ₀ (openLoopPolicySeq witnessTHat witnessGHat μ₀) -
          infOptCost witnessT witnessC (1 / 2) μ₀ ≤
        2 * (1 / 8 : ℝ) * (((1 / 2 : ℝ) * (((5 / 4 : ℝ) + 1 / 4) -
            (1 / 4 + mfcDobrushinCoeff witnessT)) + 1) /
          ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT)))) := by
  have hT := (isLipschitzKernel_iff witnessT (1 / 4)).mpr fun x u μ μ' ↦ by
    rw [pmfTvDist_fin_two, toReal_witnessT_zero, toReal_witnessT_zero, pmfTvDist_fin_two,
      witnessProb_def, witnessProb_def,
      show ((if x = 0 then (1 / 2 : ℝ) else 1 / 4) + (if u = 0 then 0 else 1 / 8) +
        (1 / 4 : ℝ) * (μ 0).toReal) -
        ((if x = 0 then (1 / 2 : ℝ) else 1 / 4) + (if u = 0 then 0 else 1 / 8) +
          (1 / 4 : ℝ) * (μ' 0).toReal) = (1 / 4 : ℝ) * ((μ 0).toReal - (μ' 0).toReal) by ring,
      abs_mul, abs_of_nonneg (by norm_num)]
  have hc := (isLipschitzCost_iff witnessC (1 / 4)).mpr fun x u μ μ' ↦ by
    rw [pmfTvDist_fin_two, witnessC_def, witnessC_def,
      show ((if u = 0 then (0 : ℝ) else 1) + (1 / 4 : ℝ) * (μ 0).toReal) -
        ((if u = 0 then (0 : ℝ) else 1) + (1 / 4 : ℝ) * (μ' 0).toReal) =
        (1 / 4 : ℝ) * ((μ 0).toReal - (μ' 0).toReal) by ring, abs_mul, abs_of_nonneg (by norm_num)]
  have hbd : ∀ x u ν, 0 ≤ witnessC x u ν ∧ witnessC x u ν ≤ 5 / 4 := fun x u ν ↦ by
    have hν := toReal_fin2_mem_Icc ν; rw [witnessC_def]; fin_cases u <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;>
      exact ⟨by linarith, by linarith⟩
  have hdob_pos : 0 < mfcDobrushinCoeff witnessT := by
    let γ₀ : Fin 2 → PMF (Fin 2) := fun _ ↦ PMF.pure 0
    have hrow (x : Fin 2) : policyStepKernel witnessT (PMF.pure 0) γ₀ x =
        witnessT x 0 (PMF.pure 0) := by
      rw [policyStepKernel_def]; dsimp only [γ₀]; rw [PMF.pure_bind]
    have hdiff : pmfTvDist (policyStepKernel witnessT (PMF.pure 0) γ₀ 0)
        (policyStepKernel witnessT (PMF.pure 0) γ₀ 1) = 1 / 4 := by
      rw [hrow 0, hrow 1, pmfTvDist_fin_two, toReal_witnessT_zero, toReal_witnessT_zero,
        witnessProb_def, witnessProb_def]; norm_num
    exact lt_of_lt_of_le (by norm_num)
      (hdiff ▸ pmfTvDist_policyStepKernel_le witnessT (PMF.pure 0) γ₀ 0 1)
  have hdob_le : mfcDobrushinCoeff witnessT ≤ 3 / 4 := by
    refine (mfcDobrushinCoeff_le_one_sub_of_minorized (T := witnessT) (α := 1 / 4)
      ⟨0, fun x u μ ↦ ?_⟩).trans_eq (by norm_num)
    rw [toReal_witnessT_zero]; linarith [(witnessProb_bounds x u μ).1]
  have hmis : IsModelMismatch witnessT witnessTHat witnessC witnessCHat (1 / 8) :=
    (isModelMismatch_iff _ _ _ _ _).mpr ⟨fun x u μ ↦ by
      have hμ := toReal_fin2_mem_Icc μ; rw [witnessC_def, witnessCHat_def,
        show ((if u = 0 then (0 : ℝ) else 1) + (1 / 4 : ℝ) * (μ 0).toReal) -
          ((if u = 0 then (0 : ℝ) else 1) + (1 / 8 : ℝ) * (μ 0).toReal) =
          (1 / 8 : ℝ) * (μ 0).toReal by ring, abs_of_nonneg (by linarith)]; linarith,
      fun x u μ ↦ by
      have hμ := toReal_fin2_mem_Icc μ
      rw [pmfTvDist_fin_two, toReal_witnessT_zero, toReal_witnessTHat_zero,
        witnessProb_def, witnessProbHat_def,
        show ((if x = 0 then (1 / 2 : ℝ) else 1 / 4) + (if u = 0 then 0 else 1 / 8) +
          (1 / 4 : ℝ) * (μ 0).toReal) -
          ((if x = 0 then (1 / 2 : ℝ) else 1 / 4) + (if u = 0 then 0 else 1 / 8) +
            (1 / 8 : ℝ) * (μ 0).toReal) = (1 / 8 : ℝ) * (μ 0).toReal by ring,
        abs_of_nonneg (by linarith)]; linarith⟩
  have hcHat_bd := (isBoundedCost_iff witnessCHat (11 / 8)).mpr fun x u μ ↦ by
    have hμ := toReal_fin2_mem_Icc μ; rw [witnessCHat_def]; fin_cases u <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hopt (μ : PMF (Fin 2)) :
      infPolicyCost witnessTHat witnessCHat (1 / 2) μ witnessGHat =
        infOptCost witnessTHat witnessCHat (1 / 2) μ := by
    have hsum_nonneg (ν : PMF (Fin 2)) (γ : Fin 2 → PMF (Fin 2)) :
        0 ≤ ∑ x : Fin 2, (ν x).toReal * (1 - (γ x 0).toReal) :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (sub_nonneg.mpr ((ENNReal.toReal_mono ENNReal.one_ne_top ((γ x).coe_le_one 0)).trans_eq
          ENNReal.toReal_one))
    have hsum_zero (ν : PMF (Fin 2)) :
        ∑ x : Fin 2, (ν x).toReal * (1 - (witnessGHat ν x 0).toReal) = 0 := by
      simp [witnessGHat_def]
    have htraj_le (γSeq : ℕ → Fin 2 → PMF (Fin 2)) (t : ℕ) :
        (mfTraj witnessTHat witnessGHat μ t 0).toReal ≤
          (mfTrajOpen witnessTHat γSeq μ t 0).toReal := by
      induction t with
      | zero => rw [mfTraj_zero, mfTrajOpen_zero]
      | succ t ih =>
        rw [mfTraj_succ, mfTrajOpen_succ, toReal_meanFieldStep_witnessTHat,
          toReal_meanFieldStep_witnessTHat, hsum_zero]
        linarith [hsum_nonneg (mfTrajOpen witnessTHat γSeq μ t) (γSeq t)]
    have hle_open (γSeq : ℕ → Fin 2 → PMF (Fin 2)) :
        infPolicyCost witnessTHat witnessCHat (1 / 2) μ witnessGHat ≤
          infOpenCost witnessTHat witnessCHat (1 / 2) μ γSeq := by
      rw [infPolicyCost_eq_infOpenCost, infOpenCost_def, infOpenCost_def]
      have hs1 := summable_infOpenCost witnessTHat (β := 1 / 2) hcHat_bd (by norm_num)
        (by norm_num) μ (fun t ↦ witnessGHat (mfTraj witnessTHat witnessGHat μ t))
      have hs2 := summable_infOpenCost witnessTHat (β := 1 / 2) hcHat_bd (by norm_num)
        (by norm_num) μ γSeq
      refine hs1.tsum_le_tsum
        (fun t ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t)) hs2
      rw [← mfTraj_eq_mfTrajOpen, meanFieldCost_witnessCHat, meanFieldCost_witnessCHat, hsum_zero]
      linarith [htraj_le γSeq t, hsum_nonneg (mfTrajOpen witnessTHat γSeq μ t) (γSeq t)]
    refine le_antisymm (le_infOptCost witnessTHat witnessCHat (1 / 2) μ hle_open) ?_
    rw [infPolicyCost_eq_infOpenCost]
    exact infOptCost_le_infOpenCost witnessTHat (β := 1 / 2) hcHat_bd (by norm_num) (by norm_num)
      μ _
  have hβK : (1 / 2 : ℝ) * (1 / 4 + mfcDobrushinCoeff witnessT) < 1 := by linarith
  exact ⟨hT, hc, hbd, hdob_pos, hdob_le, hmis, hopt,
    closed_loop_inf_error_bound_of_nonneg hT hc (by norm_num) hbd hmis
      (by norm_num) (by norm_num) hβK witnessGHat hopt μ₀,
    open_loop_inf_error_bound_of_nonneg hT (by norm_num) hc (by norm_num) hbd hmis
      (by norm_num) (by norm_num) hβK witnessGHat μ₀ (hopt μ₀)⟩

end NonVacuityWitness

end Papers.arxiv_2408_00991

end
