module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.MutualInfoModeStageKernel

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Clock-Stopped Entropy Stage Renewal Measure and Exit Error Bound

Expected-visit resolvent analysis and exit error guarantee for the single-mode entropy estimation
stage used in Modes 1 and 2 of the 3-mode lower bound reduction in Section 5.2 (`L796–831`) of
Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`):

- **Resolvent & renewal factorization**: explicit expected-visit vector `modeStageMu`
  (`modeStageMu_hasSum_pow`), stage exit distribution `modeStageExitDist`, and exact renewal law
  `modeStageExitDist_eq_tsum_clockTimeDist`.
- **Stage exit error bound**: `sum_modeStageExitDist_eq_one` and `modeStageExitDist_errProb_le`
  showing exit `1/300`-error probability at most `3 * δ` whenever
  `10^{-5} + ψ_2(n) + 1/600 ≤ 1/300`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Stage Expected Visits `modeStageMu` and Exact Clock-Stopped Exit Distribution -/

section StageRenewal

/-- Expected stage-visit factor `ν(r, sb)` counting expected visits to epoch boundary `(r, u₀, sb)`
before the run-clock terminates. -/
def modeStageNu (n : ℕ) (δ : ℝ) (p : PMF (Fin n))
    (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
    (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) : ℝ :=
  let M := clockStates n 2
  let S_b := entBiasStates M (1 / 600) δ
  let M_r := modeRunClockStates n 2 (1 / 600) δ
  let P_bias := epochBiasMatrix S_b (truncCounterProbLt M p) (cleanBiasParam M p)
  (if r.val = 0 ∧ sb.val = 0 then (1 : ℝ) else 0) +
    ∑' s : ℕ, (clkInitVec M_r ᵥ* (clkStayKernel M_r) ^ s) r *
      (P_bias ^ (s + 1)) ⟨0, entBiasStates_pos M (1 / 600) δ⟩ sb

lemma modeStageNu_def (n : ℕ) (δ : ℝ) (p : PMF (Fin n))
    (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
    (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    modeStageNu n δ p r sb =
      (if r.val = 0 ∧ sb.val = 0 then (1 : ℝ) else 0) +
        ∑' s : ℕ, (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
            (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
              (truncCounterProbLt (clockStates n 2) p)
              (cleanBiasParam (clockStates n 2) p) ^ (s + 1))
            ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩ sb := by
  rfl

private lemma epochBiasMatrix_pow_isStochasticMatrix {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) (k : ℕ) :
    IsStochasticMatrix
      (epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
        (truncCounterProbLt (clockStates n 2) p) (cleanBiasParam (clockStates n 2) p) ^ k) := by
  have hM2 : 2 ≤ clockStates n 2 := clockStates_ge_two hn (by norm_num)
  have hSb2 : 2 ≤ entBiasStates (clockStates n 2) (1 / 600) δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n 2) (by norm_num) hδ
  have hq0 : 0 ≤ truncCounterProbLt (clockStates n 2) p :=
    (truncCounterProbLt_gt_half hn (by norm_num : (1 : ℝ) < 2) p).le.trans' (by norm_num)
  have hq1 : truncCounterProbLt (clockStates n 2) p ≤ 1 :=
    (truncCounterProbLt_ge_one_sub_rpow hn (by norm_num : (1 : ℝ) < 2) p).2
  have ⟨hθ0, hθ1⟩ := cleanBiasParam_pos_and_lt_one_of_pos_c hn (by norm_num : (0 : ℝ) < 2) p
  exact (epochBiasMatrix_isStochasticMatrix hSb2 hq0 hq1 hθ0.le hθ1.le).pow k

private lemma clkInitVec_vecMul_pow_nonneg (M_r s : ℕ) (r : Fin M_r) :
    0 ≤ (clkInitVec M_r ᵥ* (clkStayKernel M_r) ^ s) r := by
  rw [Matrix.vecMul, dotProduct]
  refine Finset.sum_nonneg fun r₀ _ ↦ mul_nonneg ?_
    (Matrix.pow_apply_nonneg (clkStayKernel_nonneg M_r) s r₀ r)
  rw [clkInitVec_def]
  split_ifs <;> norm_num

private lemma summable_modeStageNu_term {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
    (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    Summable fun s : ℕ ↦
      (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
        (epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
            (truncCounterProbLt (clockStates n 2) p)
            (cleanBiasParam (clockStates n 2) p) ^ (s + 1))
          ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩ sb := by
  have hMr2 : 2 ≤ modeRunClockStates n 2 (1 / 600) δ :=
    le_trans (by decide) (three_le_modeRunClockStates n 2 (1 / 600) δ)
  refine (summable_clkInitVec_pow hMr2 r).of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_)
  · exact mul_nonneg (clkInitVec_vecMul_pow_nonneg _ s r)
      ((epochBiasMatrix_pow_isStochasticMatrix hn hδ p (s + 1)).nonneg _ sb)
  · have hP := epochBiasMatrix_pow_isStochasticMatrix hn hδ p (s + 1)
    have hle1 : (epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
        (truncCounterProbLt (clockStates n 2) p)
        (cleanBiasParam (clockStates n 2) p) ^ (s + 1))
        ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩ sb ≤ 1 := by
      calc _ ≤ ∑ sb', (epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
              (truncCounterProbLt (clockStates n 2) p)
              (cleanBiasParam (clockStates n 2) p) ^ (s + 1))
              ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩ sb' :=
            Finset.single_le_sum (fun j _ ↦ hP.nonneg _ j) (Finset.mem_univ sb)
        _ = 1 := hP.row_sum _
    exact mul_le_of_le_one_right (clkInitVec_vecMul_pow_nonneg _ s r) hle1

private lemma modeStageNu_vecMul_clkStageStay {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) (r' : Fin (modeRunClockStates n 2 (1 / 600) δ))
    (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    ∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
      ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        modeStageNu n δ p r sb *
          epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
            (truncCounterProbLt (clockStates n 2) p)
            (cleanBiasParam (clockStates n 2) p) sb sb' *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' =
      ∑' s : ℕ,
        (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
            (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r' *
          (epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
              (truncCounterProbLt (clockStates n 2) p)
              (cleanBiasParam (clockStates n 2) p) ^ (s + 1))
            ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩ sb' := by
  let P_bias := epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
    (truncCounterProbLt (clockStates n 2) p) (cleanBiasParam (clockStates n 2) p)
  have hMr3 : 3 ≤ modeRunClockStates n 2 (1 / 600) δ :=
    three_le_modeRunClockStates n 2 (1 / 600) δ
  have hMr2 : 2 ≤ modeRunClockStates n 2 (1 / 600) δ := by omega
  let r0 : Fin (modeRunClockStates n 2 (1 / 600) δ) := ⟨0, by omega⟩
  let sb0 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ) :=
    ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩
  have hterm : ∀ (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
      (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)),
      modeStageNu n δ p r sb * P_bias sb sb' *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' =
      ((if r = r0 ∧ sb = sb0 then
          P_bias sb0 sb' * clkInitVec (modeRunClockStates n 2 (1 / 600) δ) r' else 0) +
        ∑' s : ℕ, ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r') := by
    intro r sb
    rw [modeStageNu_def, add_mul, add_mul]
    congr 1
    · have h1 : (r.val = 0 ∧ sb.val = 0) ↔ (r = r0 ∧ sb = sb0) := by
        simp [r0, sb0, Fin.ext_iff]
      by_cases h : r = r0 ∧ sb = sb0
      · simp [h, r0, sb0, clkStageStay_def]
      · have hne : ¬ (r.val = 0 ∧ sb.val = 0) := fun h0 ↦ h (h1.mp h0)
        simp [h, hne]
    · rw [← tsum_mul_right, ← tsum_mul_right]
  rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun sb _ ↦ hterm r sb]
  simp_rw [Finset.sum_add_distrib]
  have hpart1 : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
      ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
      if r = r0 ∧ sb = sb0 then
        P_bias sb0 sb' * clkInitVec (modeRunClockStates n 2 (1 / 600) δ) r' else 0) =
      (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
        (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ 0) r' *
        (P_bias ^ (0 + 1)) sb0 sb' := by
    rw [Fintype.sum_eq_single r0 (fun r hr ↦ Finset.sum_eq_zero fun sb _ ↦ by simp [hr]),
      Fintype.sum_eq_single sb0 (fun sb hsb ↦ by simp [hsb])]
    simp [pow_zero, pow_one, Matrix.vecMul_one, mul_comm]
  have hsumm_rs : ∀ (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
      (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)),
      Summable fun s : ℕ ↦ ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
        (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
        (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
        clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' := fun r sb ↦ by
    simpa [mul_assoc] using
      (((summable_modeStageNu_term hn hδ p r sb).mul_right (P_bias sb sb')).mul_right
        (clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r'))
  have hswap1 : ∀ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
      (∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ∑' s : ℕ, ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r') =
      ∑' s : ℕ, ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' := fun r ↦
    (Summable.tsum_finsetSum fun sb _ ↦ hsumm_rs r sb).symm
  simp_rw [hswap1]
  have hswap2 : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
      ∑' s : ℕ, ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r') =
      ∑' s : ℕ, ∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
        ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' :=
    (Summable.tsum_finsetSum fun r _ ↦ summable_sum fun sb _ ↦ hsumm_rs r sb).symm
  rw [hpart1, hswap2]
  have hstep_s : ∀ s : ℕ,
      (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
        ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r') =
      (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
        (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ (s + 1)) r' *
        (P_bias ^ ((s + 1) + 1)) sb0 sb' := by
    intro s
    have hfactor : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
        ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r') =
        (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
          (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
            (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
            clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r') *
          ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
            (P_bias ^ (s + 1)) sb0 sb * P_bias sb sb' := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun sb _ ↦ by ring
    have hr_sum : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
        (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r') =
        (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ (s + 1)) r' := by
      have hterm_r : ∀ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
          (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
            (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
            clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' =
          (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
            (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
            clkStayKernel (modeRunClockStates n 2 (1 / 600) δ) r r' := fun r ↦ by
        rw [clkStageStay_def]
        by_cases hr0 : r.val = 0
        · rw [clkInitVec_vecMul_clkStayKernel_pow' hMr2 s r]; simp [hr0]
        · simp [hr0]
      simp_rw [hterm_r]
      rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
    have hsb_sum : ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        (P_bias ^ (s + 1)) sb0 sb * P_bias sb sb' =
        (P_bias ^ ((s + 1) + 1)) sb0 sb' := by
      rw [show P_bias ^ ((s + 1) + 1) = P_bias ^ (s + 1) * P_bias by rw [pow_succ],
        Matrix.mul_apply]
    rw [hfactor, hr_sum, hsb_sum]
  simp_rw [hstep_s]
  exact ((summable_modeStageNu_term hn hδ p r' sb').tsum_eq_zero_add).symm

/-- Expected visit counts on `(r, e(u, sb))` inside a clock-stopped entropy stage:
`μ_stage(r, e(u, sb)) = modeStageNu(r, sb) · entEpochMu(u)`. -/
def modeStageMu {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) (p : PMF (Fin n))
    (st : Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ)) :
    ℝ :=
  let tup := (entProdEquiv n 2 (1 / 600) δ).symm st.2
  modeStageNu n δ p st.1 tup.2 * entEpochMu hn (by norm_num) p tup.1

lemma modeStageMu_def {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) (p : PMF (Fin n))
    (r : Fin (modeRunClockStates n 2 (1 / 600) δ)) (s : Fin (entTotalStates n 2 (1 / 600) δ)) :
    modeStageMu hn δ p (r, s) =
      let tup := (entProdEquiv n 2 (1 / 600) δ).symm s
      modeStageNu n δ p r tup.2 * entEpochMu hn (by norm_num) p tup.1 := by
  rfl

lemma modeStageMu_eq_single_add_vecMul {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) :
    modeStageMu hn δ p =
      Pi.single (modeStageInit hn hδ) (1 : ℝ) +
        modeStageMu hn δ p ᵥ* modeStageStayKernel hn hδ p := by
  ext ⟨r', s'⟩
  obtain ⟨⟨u', sb'⟩, rfl⟩ := (entProdEquiv n 2 (1 / 600) δ).surjective s'
  have hMr3 : 3 ≤ modeRunClockStates n 2 (1 / 600) δ :=
    three_le_modeRunClockStates n 2 (1 / 600) δ
  let r0 : Fin (modeRunClockStates n 2 (1 / 600) δ) := ⟨0, by omega⟩
  let sb0 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ) :=
    ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩
  rw [Pi.add_apply, Pi.single_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  have hsum_s : ∀ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
      (∑ s : Fin (entTotalStates n 2 (1 / 600) δ),
        modeStageMu hn δ p (r, s) *
          modeStageStayKernel hn hδ p (r, s) (r', entProdEquiv n 2 (1 / 600) δ (u', sb'))) =
      ∑ u, ∑ sb, (modeStageNu n δ p r sb * entEpochMu hn (by norm_num) p u) *
        modeStageStayKernel hn hδ p (r, entProdEquiv n 2 (1 / 600) δ (u, sb))
          (r', entProdEquiv n 2 (1 / 600) δ (u', sb')) := fun r ↦ by
    rw [← (entProdEquiv n 2 (1 / 600) δ).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun sb _ ↦ ?_
    rw [modeStageMu_def, Equiv.symm_apply_apply]
  simp_rw [hsum_s, modeStageStayKernel_prodEquiv_eq]
  rw [modeStageMu_def, Equiv.symm_apply_apply]
  have hinit_eq : modeStageInit hn hδ =
      (r0, entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb0)) := by
    rw [modeStageInit_def, entEstMachine_init_eq]
  by_cases hu' : u' = entInitEpochU hn (by norm_num)
  · rw [hu']
    simp only [↓reduceIte]
    have hpull : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ), ∑ u,
        ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        (modeStageNu n δ p r sb * entEpochMu hn (by norm_num) p u) *
          (clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' *
            ∑ k : Fin (2 * clockStates n 2),
              entEpochExitKernel hn (by norm_num) p k u *
                entEpochBiasKernel (clockStates n 2)
                  (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb')) =
        ∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
          ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
          modeStageNu n δ p r sb *
            (∑ u, entEpochMu hn (by norm_num) p u * ∑ k : Fin (2 * clockStates n 2),
              entEpochExitKernel hn (by norm_num) p k u *
                entEpochBiasKernel (clockStates n 2)
                  (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb') *
            clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sb _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hbias : ∀ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        (∑ u, entEpochMu hn (by norm_num) p u * ∑ k : Fin (2 * clockStates n 2),
          entEpochExitKernel hn (by norm_num) p k u *
            entEpochBiasKernel (clockStates n 2)
              (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb') =
        epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
          (truncCounterProbLt (clockStates n 2) p)
          (cleanBiasParam (clockStates n 2) p) sb sb' := fun sb ↦
      sum_exit_smul_bias_eq_epochBiasMatrix hn (c := (2 : ℝ)) (by norm_num) p
        (entBiasStates (clockStates n 2) (1 / 600) δ) sb sb'
    simp_rw [hpull, hbias, modeStageNu_vecMul_clkStageStay hn hδ p r' sb',
      entEpochMu_u0_eq_one hn (c := (2 : ℝ)) (by norm_num) p, mul_one]
    rw [modeStageNu_def]
    have heq_init :
        ((r', entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb')) =
          (r0, entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb0))) ↔
          r'.val = 0 ∧ sb'.val = 0 := by
      simp only [Prod.mk.injEq, (entProdEquiv n 2 (1 / 600) δ).apply_eq_iff_eq, true_and,
        Fin.ext_iff, r0, sb0]
    rw [hinit_eq]
    by_cases h : r'.val = 0 ∧ sb'.val = 0
    · simp [h, heq_init.mpr h]
    · have hne : (r', entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb')) ≠
          (r0, entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb0)) :=
        fun h0 ↦ h (heq_init.mp h0)
      simp [h, hne]
  · have hne_init : (r', entProdEquiv n 2 (1 / 600) δ (u', sb')) ≠ modeStageInit hn hδ := by
      rw [hinit_eq]
      intro h
      exact hu' (congrArg Prod.fst ((entProdEquiv n 2 (1 / 600) δ).injective
        (congrArg Prod.snd h)))
    simp only [hu', ↓reduceIte, hne_init, zero_add]
    have hcollapse : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ), ∑ u,
        ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        (modeStageNu n δ p r sb * entEpochMu hn (c := (2 : ℝ)) (by norm_num) p u) *
          ((if r' = r then 1 else 0) *
            (entEpochStayKernel hn (c := (2 : ℝ)) (by norm_num) p u u' *
              (if sb = sb' then 1 else 0)))) =
        modeStageNu n δ p r' sb' *
          ∑ u, entEpochMu hn (c := (2 : ℝ)) (by norm_num) p u *
            entEpochStayKernel hn (c := (2 : ℝ)) (by norm_num) p u u' := by
      rw [Fintype.sum_eq_single r' (fun r hr ↦ Finset.sum_eq_zero fun u _ ↦
        Finset.sum_eq_zero fun sb _ ↦ by simp [hr.symm])]
      have hsb : ∀ u, (∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
          (modeStageNu n δ p r' sb * entEpochMu hn (c := (2 : ℝ)) (by norm_num) p u) *
            ((if r' = r' then 1 else 0) *
              (entEpochStayKernel hn (c := (2 : ℝ)) (by norm_num) p u u' *
                (if sb = sb' then 1 else 0)))) =
          modeStageNu n δ p r' sb' *
            (entEpochMu hn (c := (2 : ℝ)) (by norm_num) p u *
              entEpochStayKernel hn (c := (2 : ℝ)) (by norm_num) p u u') := by
        intro u
        rw [Fintype.sum_eq_single sb' (fun sb hsb ↦ by simp [hsb])]
        simp only [↓reduceIte, one_mul, mul_one]; ring
      rw [Finset.sum_congr rfl fun u _ ↦ hsb u, ← Finset.mul_sum]
    rw [hcollapse]
    congr 1
    have hbal := congrFun (entEpochMu_eq_single_add_vecMul hn (c := (2 : ℝ)) (by norm_num) p) u'
    simp only [Pi.add_apply, Pi.single_apply, hu', ↓reduceIte, zero_add,
      Matrix.vecMul, dotProduct] at hbal
    exact hbal

theorem modeStageMu_hasSum_pow {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (st : Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ)) :
    HasSum (fun t : ℕ ↦ ((modeStageStayKernel hn hδ p) ^ t) (modeStageInit hn hδ) st)
      (modeStageMu hn δ p st) := by
  let Q := modeStageStayKernel hn hδ p
  have hρ : Matrix.perronRoot Q < 1 := perronRoot_modeStageStayKernel_lt_one hn hδ p
  have hunit : IsUnit (1 - Q) := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
  have hdet : IsUnit (1 - Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hbal : modeStageMu hn δ p ᵥ* (1 - Q) = Pi.single (modeStageInit hn hδ) (1 : ℝ) := by
    ext v
    have h := congrFun (modeStageMu_eq_single_add_vecMul hn hδ p) v
    rw [Matrix.vecMul_sub, Pi.sub_apply, Matrix.vecMul_one]
    rw [Pi.add_apply] at h
    linarith
  have hinv_eq : modeStageMu hn δ p =
      Pi.single (modeStageInit hn hδ) (1 : ℝ) ᵥ* (1 - Q)⁻¹ := by
    rw [← hbal, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  have hpt : modeStageMu hn δ p st = ((1 - Q)⁻¹) (modeStageInit hn hδ) st := by
    rw [hinv_eq, Matrix.vecMul, dotProduct,
      Fintype.sum_eq_single (modeStageInit hn hδ) (fun w hw ↦ by simp [Pi.single_eq_of_ne hw])]
    simp [Pi.single_eq_same]
  rw [hpt]
  exact Pi.hasSum.mp (Pi.hasSum.mp (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ)
    (modeStageInit hn hδ)) st

/-- Total stage exit distribution onto saved bias states `Fin S_b`:
`P_exit(sb') = ∑ st, μ_stage(st) · R_stage(st, sb')`. -/
def modeStageExitDist {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) : ℝ :=
  ∑ st, modeStageMu hn δ p st * modeStageExitKernel hn hδ p st sb'

lemma modeStageExitDist_def {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    modeStageExitDist hn hδ p sb' =
      ∑ st, modeStageMu hn δ p st * modeStageExitKernel hn hδ p st sb' := by
  rfl

lemma modeStageExitDist_nonneg {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    0 ≤ modeStageExitDist hn hδ p sb' := by
  rw [modeStageExitDist_def]
  refine Finset.sum_nonneg fun st _ ↦ mul_nonneg ?_ (modeStageExitKernel_nonneg hn hδ p st sb')
  rw [← (modeStageMu_hasSum_pow hn hδ p st).tsum_eq]
  exact tsum_nonneg fun t ↦ Matrix.pow_apply_nonneg (modeStageStayKernel_nonneg hn hδ p) t _ st

theorem modeStageExitDist_eq_tsum_clockTimeDist {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    modeStageExitDist hn hδ p sb' =
      ∑' m : ℕ, (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal *
        (epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
          (truncCounterProbLt (clockStates n 2) p) (cleanBiasParam (clockStates n 2) p) ^ m)
          ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩ sb' := by
  let P_bias := epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
    (truncCounterProbLt (clockStates n 2) p) (cleanBiasParam (clockStates n 2) p)
  have hMr3 : 3 ≤ modeRunClockStates n 2 (1 / 600) δ :=
    three_le_modeRunClockStates n 2 (1 / 600) δ
  have hMr2 : 2 ≤ modeRunClockStates n 2 (1 / 600) δ := by omega
  let r0 : Fin (modeRunClockStates n 2 (1 / 600) δ) := ⟨0, by omega⟩
  let sb0 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ) :=
    ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩
  rw [modeStageExitDist_def, Fintype.sum_prod_type]
  have hsum_s : ∀ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
      (∑ s : Fin (entTotalStates n 2 (1 / 600) δ),
        modeStageMu hn δ p (r, s) * modeStageExitKernel hn hδ p (r, s) sb') =
      ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        modeStageNu n δ p r sb * P_bias sb sb' *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r := fun r ↦ by
    rw [← (entProdEquiv n 2 (1 / 600) δ).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun sb _ ↦ ?_
    have hterm_u : ∀ u, modeStageMu hn δ p (r, entProdEquiv n 2 (1 / 600) δ (u, sb)) *
        modeStageExitKernel hn hδ p (r, entProdEquiv n 2 (1 / 600) δ (u, sb)) sb' =
        modeStageNu n δ p r sb * (entEpochMu hn (by norm_num) p u *
          ∑ k : Fin (2 * clockStates n 2),
            entEpochExitKernel hn (by norm_num) p k u *
              entEpochBiasKernel (clockStates n 2)
                (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb') *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r := fun u ↦ by
      rw [modeStageMu_def, Equiv.symm_apply_apply, modeStageExitKernel_prodEquiv_eq]; ring
    simp_rw [hterm_u, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_exit_smul_bias_eq_epochBiasMatrix hn (c := (2 : ℝ)) (by norm_num) p
        (entBiasStates (clockStates n 2) (1 / 600) δ) sb sb']
    rfl
  simp_rw [hsum_s]
  have hterm : ∀ (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
      (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)),
      modeStageNu n δ p r sb * P_bias sb sb' *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r =
      ((if r = r0 ∧ sb = sb0 then
          P_bias sb0 sb' * clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r0 else 0) +
        ∑' s : ℕ, ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r) := fun r sb ↦ by
    rw [modeStageNu_def, add_mul, add_mul]
    congr 1
    · have h1 : (r.val = 0 ∧ sb.val = 0) ↔ (r = r0 ∧ sb = sb0) := by
        simp [r0, sb0, Fin.ext_iff]
      by_cases h : r = r0 ∧ sb = sb0
      · simp [h, r0, sb0]
      · have hne : ¬ (r.val = 0 ∧ sb.val = 0) := fun h0 ↦ h (h1.mp h0)
        simp [h, hne]
    · rw [← tsum_mul_right, ← tsum_mul_right]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hpart1 : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
      ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
      if r = r0 ∧ sb = sb0 then
        P_bias sb0 sb' * clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r0 else 0) =
      (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) 1).toReal *
        (P_bias ^ 1) sb0 sb' := by
    rw [Fintype.sum_eq_single r0 (fun r hr ↦ Finset.sum_eq_zero fun sb _ ↦ by simp [hr]),
      Fintype.sum_eq_single sb0 (fun sb hsb ↦ by simp [hsb])]
    simp only [and_self, ↓reduceIte, r0, clkStageExit_zero hMr2, pow_one, mul_comm]
  have hsumm_rs : ∀ (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
      (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)),
      Summable fun s : ℕ ↦ ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
        (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
        (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
        clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r := fun r sb ↦ by
    simpa [mul_assoc] using
      (((summable_modeStageNu_term hn hδ p r sb).mul_right (P_bias sb sb')).mul_right
        (clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r))
  have hswap1 : ∀ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
      (∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ∑' s : ℕ, ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r) =
      ∑' s : ℕ, ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r := fun r ↦
    (Summable.tsum_finsetSum fun sb _ ↦ hsumm_rs r sb).symm
  simp_rw [hswap1]
  have hswap2 : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
      ∑' s : ℕ, ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r) =
      ∑' s : ℕ, ∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
        ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r :=
    (Summable.tsum_finsetSum fun r _ ↦ summable_sum fun sb _ ↦ hsumm_rs r sb).symm
  rw [hpart1, hswap2]
  have hstep_s : ∀ s : ℕ,
      (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
        ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r) =
      (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) (s + 2)).toReal *
        (P_bias ^ (s + 2)) sb0 sb' := fun s ↦ by
    have hfactor : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
        ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        ((clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          (P_bias ^ (s + 1)) sb0 sb) * P_bias sb sb' *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r) =
        (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
          (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
            (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
            clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r) *
          ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
            (P_bias ^ (s + 1)) sb0 sb * P_bias sb sb' := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun sb _ ↦ by ring
    have hr_sum : (∑ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
        (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
          (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
          clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r) =
        (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) (s + 2)).toReal := by
      have hterm_r : ∀ r : Fin (modeRunClockStates n 2 (1 / 600) δ),
          (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
            (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
            clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r =
          (clkInitVec (modeRunClockStates n 2 (1 / 600) δ) ᵥ*
            (clkStayKernel (modeRunClockStates n 2 (1 / 600) δ)) ^ s) r *
            clkExitVec (modeRunClockStates n 2 (1 / 600) δ) r := fun r ↦ by
        rw [clkStageExit_def]
        by_cases hr0 : r.val = 0
        · rw [clkInitVec_vecMul_clkStayKernel_pow' hMr2 s r]; simp [hr0]
        · simp [hr0]
      simp_rw [hterm_r]
      exact clkAlive_exit_eq_clockTimeDist' hMr2 s
    have hsb_sum : ∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        (P_bias ^ (s + 1)) sb0 sb * P_bias sb sb' = (P_bias ^ (s + 2)) sb0 sb' := by
      rw [show P_bias ^ (s + 2) = P_bias ^ (s + 1) * P_bias by rw [pow_succ], Matrix.mul_apply]
    rw [hfactor, hr_sum, hsb_sum]
  simp_rw [hstep_s]
  have hsumm_m : Summable fun m : ℕ ↦
      (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal * (P_bias ^ m) sb0 sb' :=
    (ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)).of_nonneg_of_le
      (fun m ↦ mul_nonneg ENNReal.toReal_nonneg
        ((epochBiasMatrix_pow_isStochasticMatrix hn hδ p m).nonneg sb0 sb'))
      (fun m ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        have hP := epochBiasMatrix_pow_isStochasticMatrix hn hδ p m
        exact (Finset.single_le_sum (fun j _ ↦ hP.nonneg sb0 j) (Finset.mem_univ sb')).trans_eq
          (hP.row_sum sb0)))
  have h0_eq : (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) 0).toReal *
      (P_bias ^ 0) sb0 sb' = 0 := by
    rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < modeRunClockStates n 2 (1 / 600) δ - 1),
      ENNReal.toReal_zero, zero_mul]
  have h1 := hsumm_m.tsum_eq_zero_add
  have h2 := (hsumm_m.comp_injective Nat.succ_injective).tsum_eq_zero_add
  dsimp only [Function.comp_apply] at h2
  rw [h1, h0_eq, zero_add, h2]

end StageRenewal

/-! ### 2. Stage Exit Normalization and `3 * δ` Error Bound -/

section StageExitError

private lemma summable_clockTime_mul_biasPow {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    Summable fun m : ℕ ↦ (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal *
      (epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
        (truncCounterProbLt (clockStates n 2) p) (cleanBiasParam (clockStates n 2) p) ^ m)
        ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩ sb := by
  refine (ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)).of_nonneg_of_le
    (fun m ↦ mul_nonneg ENNReal.toReal_nonneg
      ((epochBiasMatrix_pow_isStochasticMatrix hn hδ p m).nonneg _ sb))
    (fun m ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
      have hP := epochBiasMatrix_pow_isStochasticMatrix hn hδ p m
      exact (Finset.single_le_sum (fun j _ ↦ hP.nonneg _ j) (Finset.mem_univ sb)).trans_eq
        (hP.row_sum _)))

lemma sum_modeStageExitDist_eq_one {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) :
    ∑ sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
      modeStageExitDist hn hδ p sb' = 1 := by
  simp_rw [modeStageExitDist_eq_tsum_clockTimeDist]
  rw [← Summable.tsum_finsetSum fun sb _ ↦ summable_clockTime_mul_biasPow hn hδ p sb]
  have hrow : ∀ m : ℕ,
      (∑ sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal *
          (epochBiasMatrix (entBiasStates (clockStates n 2) (1 / 600) δ)
            (truncCounterProbLt (clockStates n 2) p)
            (cleanBiasParam (clockStates n 2) p) ^ m)
            ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩ sb) =
      (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal := fun m ↦ by
    rw [← Finset.mul_sum, (epochBiasMatrix_pow_isStochasticMatrix hn hδ p m).row_sum _, mul_one]
  simp_rw [hrow, ← ENNReal.tsum_toReal_eq (fun m ↦ PMF.apply_ne_top _ m), PMF.tsum_coe,
    ENNReal.toReal_one]

/-- Stage-exit `1/300`-error bound: whenever `10^{-5} + ψ_2(n) + 1/600 ≤ 1/300`, the probability
that the saved bias state `sb'` upon stage completion deviates from `shannonEntropyBits p` by more
than `1/300` is at most `3 * δ`. -/
theorem modeStageExitDist_errProb_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hψ : (10 : ℝ) ^ (-5 : ℤ) + psiC 2 n + (1 / 600 : ℝ) ≤ 1 / 300) (p : PMF (Fin n)) :
    (by
      classical
      exact ∑ sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
        if |clampedEntEstimate n (clockStates n 2)
            (entBiasStates (clockStates n 2) (1 / 600) δ) sb' - shannonEntropyBits p| >
            (1 / 300 : ℝ) then
          modeStageExitDist hn hδ p sb'
        else 0) ≤ 3 * δ := by
  classical
  set M := clockStates n 2
  set S_b := entBiasStates M (1 / 600) δ
  have hM2 : 2 ≤ M := clockStates_ge_two hn (by norm_num)
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) (by norm_num) hδ
  have hq_gt : 1 / 2 < truncCounterProbLt M p := truncCounterProbLt_gt_half hn (by norm_num) p
  have hq_le1 : truncCounterProbLt M p ≤ 1 :=
    (truncCounterProbLt_ge_one_sub_rpow hn (by norm_num) p).2
  have ⟨hθ0, hθ1⟩ := cleanBiasParam_pos_and_lt_one_of_pos_c hn (by norm_num : (0 : ℝ) < 2) p
  have hmix :
      (epochBiasMatrix S_b (truncCounterProbLt M p) (cleanBiasParam M p)).mixingTime
        (samaniegoStationary S_b (cleanBiasParam M p)) δ ≤ entSampleEpochs n 2 (1 / 600) δ :=
    (epochBiasMatrix_mixingTime_le hSb2 hq_gt hq_le1 hθ0.le hθ1.le hδ).1.trans
      (by rw [entSampleEpochs_def]; exact le_max_right _ _)
  have hsumm_ite : ∀ sb' : Fin S_b,
      Summable fun m : ℕ ↦
        if |clampedEntEstimate n M S_b sb' - shannonEntropyBits p| > (1 / 300 : ℝ) then
          (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal *
            (epochBiasMatrix S_b (truncCounterProbLt M p) (cleanBiasParam M p) ^ m)
              ⟨0, entBiasStates_pos M (1 / 600) δ⟩ sb'
        else 0 := fun sb' ↦ by
    split_ifs <;> [exact summable_clockTime_mul_biasPow hn hδ p sb'; exact summable_zero]
  have heq_tsum :
      (∑ sb' : Fin S_b,
        if |clampedEntEstimate n M S_b sb' - shannonEntropyBits p| > (1 / 300 : ℝ) then
          modeStageExitDist hn hδ p sb' else 0) =
      ∑' m : ℕ, (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal *
        epochBiasErrorProb n 2 (1 / 600) δ p m (1 / 300) := by
    have hrew_sb : ∀ sb' : Fin S_b,
        (if |clampedEntEstimate n M S_b sb' - shannonEntropyBits p| > (1 / 300 : ℝ) then
          modeStageExitDist hn hδ p sb' else 0) =
        ∑' m : ℕ,
          if |clampedEntEstimate n M S_b sb' - shannonEntropyBits p| > (1 / 300 : ℝ) then
            (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal *
              (epochBiasMatrix S_b (truncCounterProbLt M p) (cleanBiasParam M p) ^ m)
                ⟨0, entBiasStates_pos M (1 / 600) δ⟩ sb' else 0 := fun sb' ↦ by
      split_ifs
      · exact modeStageExitDist_eq_tsum_clockTimeDist hn hδ p sb'
      · exact tsum_zero.symm
    simp_rw [hrew_sb]
    rw [← Summable.tsum_finsetSum fun sb' _ ↦ hsumm_ite sb']
    refine tsum_congr fun m ↦ ?_
    rw [epochBiasErrorProb_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun sb' _ ↦ by split_ifs <;> ring
  have herr_le1 : ∀ m : ℕ, epochBiasErrorProb n 2 (1 / 600) δ p m (1 / 300) ≤ 1 := fun m ↦ by
    rw [epochBiasErrorProb_def]
    have hP := epochBiasMatrix_pow_isStochasticMatrix hn hδ p m
    exact (Finset.sum_le_sum fun sb' _ ↦ by split_ifs <;> [exact le_rfl; exact hP.nonneg _ sb']
      ).trans_eq (hP.row_sum ⟨0, entBiasStates_pos (clockStates n 2) (1 / 600) δ⟩)
  have herr_nn : ∀ m : ℕ, 0 ≤ epochBiasErrorProb n 2 (1 / 600) δ p m (1 / 300) := fun m ↦ by
    rw [epochBiasErrorProb_def]
    have hP := epochBiasMatrix_pow_isStochasticMatrix hn hδ p m
    exact Finset.sum_nonneg fun sb' _ ↦ by split_ifs <;> [exact hP.nonneg _ sb'; exact le_rfl]
  have hterm_le : ∀ m : ℕ,
      (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal *
          epochBiasErrorProb n 2 (1 / 600) δ p m (1 / 300) ≤
      (if m < entSampleEpochs n 2 (1 / 600) δ then
          (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal else 0) +
        (2 * δ) * (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal := fun m ↦ by
    by_cases hmk : m < entSampleEpochs n 2 (1 / 600) δ
    · simp only [hmk, ↓reduceIte]
      have h1 := mul_le_of_le_one_right (ENNReal.toReal_nonneg (a :=
        clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m)) (herr_le1 m)
      have hnn : 0 ≤ (2 * δ) *
          (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal := by positivity
      linarith
    · simp only [hmk, ↓reduceIte, zero_add]
      have h2δ := epochBiasErrorProb_le_two_mul hn (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 1 / 600) hδ hψ p (hmix.trans (Nat.le_of_not_lt hmk))
      rw [mul_comm (2 * δ)]
      exact mul_le_mul_of_nonneg_left h2δ ENNReal.toReal_nonneg
  have hsumm_clk : Summable fun m : ℕ ↦
      (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumm_err := hsumm_clk.of_nonneg_of_le
    (fun m ↦ mul_nonneg ENNReal.toReal_nonneg (herr_nn m))
    (fun m ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (herr_le1 m))
  have hsumm_lt : Summable fun m : ℕ ↦
      if m < entSampleEpochs n 2 (1 / 600) δ then
        (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal else 0 :=
    hsumm_clk.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  have hsumm_rhs := hsumm_clk.mul_left (2 * δ)
  rw [heq_tsum]
  calc ∑' m : ℕ, (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal *
          epochBiasErrorProb n 2 (1 / 600) δ p m (1 / 300)
      ≤ ∑' m : ℕ, ((if m < entSampleEpochs n 2 (1 / 600) δ then
            (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal else 0) +
          (2 * δ) * (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal) :=
        hsumm_err.tsum_le_tsum hterm_le (hsumm_lt.add hsumm_rhs)
    _ = (∑' m : ℕ, if m < entSampleEpochs n 2 (1 / 600) δ then
            (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal else 0) +
          (2 * δ) *
            (∑' m : ℕ, (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal) := by
        rw [hsumm_lt.tsum_add hsumm_rhs, tsum_mul_left]
    _ ≤ 3 * δ := by
        have htail := prob_clockTime_lt_entSampleEpochs (n := n) (c := 2) (β := 1 / 600) hδ
        have h1 : ∑' m : ℕ,
            (clockTimeDist (modeRunClockStates n 2 (1 / 600) δ) m).toReal = 1 := by
          rw [← ENNReal.tsum_toReal_eq (fun m ↦ PMF.apply_ne_top _ m), PMF.tsum_coe,
            ENNReal.toReal_one]
        rw [h1]
        linarith

end StageExitError

end Papers.arxiv_2406_06312

end
