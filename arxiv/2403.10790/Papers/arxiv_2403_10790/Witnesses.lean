module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenxiao Fu, Min Yang, Cheng Chu, Yilun Xu,
   Gang Huang, Fan Chen, "QuantumLeak: Stealing Quantum Neural Networks from Cloud-based NISQ
   Machines", arXiv:2403.10790, https://arxiv.org/abs/2403.10790. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10790.BaggingEnsemble
public import Papers.arxiv_2403_10790.HuberLoss
public import Papers.arxiv_2403_10790.QNNModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses

Unconditional non-degenerate intended-domain witnesses jointly inhabiting the main structures and
hypotheses of `Papers.arxiv_2403_10790`:

- `witness_huber_mean_median_outlier`: 5-point skewed real sample separating the arithmetic mean
  (`4`) from the sample median (`3`), demonstrating exact outlier invariance of `IsSampleMedian`
  and the uniform `2δ/m` Huber gradient bound under an extreme outlier (`10 → 1000`).
- `witness_vqc_qnn_4qubit_L2`: 4-qubit, 2-layer (`L2`) victim VQC ansatz (`32` gates) with
  nonzero rotation angles and a binary `QNN` classifier (`K = 2`) with normalized raw/softmax
  probabilities and nonnegative NLL loss.
- `witness_nisq_noise_ibm_auckland`: Table 1 (`IBM_Auckland`) SPAM readout error matrix
  (`e₀ = e₁ = 0.0034`), exact unfolding recovery on a non-uniform probability vector, depolarizing
  channel preservation (`p = 0.0244`) on the Bell state, and Meyer–Wallach separation (`0` vs `1`).
- `witness_bagging_committee_3_5_7`: bootstrap OOB probability `(5/6)²`, strict accuracy increase
  and diminishing marginal returns across committee sizes `N_C ∈ {1, 3, 5, 7}` at `p = 3/4`, and a
  3-member uncorrelated ensemble on `Fin 8` reducing variance from `1` to `1 / 3`.
-/

public section

namespace Papers.arxiv_2403_10790

open Finset Matrix

/-- Concrete 5-point sample `![1, 2, 3, 4, 10]` witnessing the separation of squared-loss
(mean `4`), absolute-loss (median `3`), and Huber-loss (`δ = 2`) outlier robustness. -/
theorem witness_huber_mean_median_outlier :
    let x : Fin 5 → ℝ := ![1, 2, 3, 4, 10]
    sampleMean x = 4 ∧
      IsSampleMedian x 3 ∧
      IsMinOn (empiricalAbsLoss x) Set.univ 3 ∧
      IsSampleMedian (Function.update x 4 1000) 3 ∧
      sampleMean (Function.update x 4 1000) - sampleMean x = 198 ∧
      |deriv (empiricalHuberLoss 2 (Function.update x 4 1000)) 3 -
          deriv (empiricalHuberLoss 2 x) 3| ≤ 4 / 5 := by
  intro x
  have hmean : sampleMean x = 4 := by
    rw [sampleMean_eq_sum_div]
    simp only [x, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    norm_num
  have hmed : IsSampleMedian x 3 := by
    classical
    rw [isSampleMedian_iff]
    refine ⟨?_, ?_⟩
    · have hcard : ({i : Fin 5 | x i < 3} : Set (Fin 5)).ncard =
          (univ.filter fun i : Fin 5 => x i < 3).card := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1; ext i; simp
      rw [hcard]
      have hfilt : univ.filter (fun i : Fin 5 => x i < 3) = {0, 1} := by
        ext i; fin_cases i <;> simp [x] <;> norm_num
      rw [hfilt]; decide
    · have hcard : ({i : Fin 5 | 3 < x i} : Set (Fin 5)).ncard =
          (univ.filter fun i : Fin 5 => 3 < x i).card := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1; ext i; simp
      rw [hcard]
      have hfilt : univ.filter (fun i : Fin 5 => 3 < x i) = {3, 4} := by
        ext i; fin_cases i <;> simp [x] <;> norm_num
      rw [hfilt]; decide
  have hmin : IsMinOn (empiricalAbsLoss x) Set.univ 3 :=
    (empiricalAbsLoss_minimized_iff_isSampleMedian (by decide : 0 < 5) x 3).mpr hmed
  have hmed_out : IsSampleMedian (Function.update x 4 1000) 3 :=
    absLoss_outlier_invariance x hmed (i₀ := 4) (by simp [x]; norm_num) (by simp [x]; norm_num)
  have hshift : sampleMean (Function.update x 4 1000) - sampleMean x = 198 := by
    rw [sampleMean_update_sub]
    simp only [x, Matrix.cons_val_four]
    norm_num
  have hhuber :
      |deriv (empiricalHuberLoss 2 (Function.update x 4 1000)) 3 -
          deriv (empiricalHuberLoss 2 x) 3| ≤ 4 / 5 := by
    have h := empiricalHuberLoss_deriv_single_outlier_bound (δ := 2) (by norm_num)
      (hm := (by decide : 0 < 5)) x 4 1000 3
    norm_num at h
    exact h
  exact ⟨hmean, hmed, hmin, hmed_out, hshift, hhuber⟩

/-- Concrete 4-qubit, 2-layer (`L2`) VQC ansatz and binary `QNN` witness (`main.tex:342, 350`). -/
theorem witness_vqc_qnn_4qubit_L2 :
    ∃ (params : Fin 2 → VQCBlockParams 4) (Q : QNN Bool 4 2),
      Q.ansatz = vqcAnsatz (by decide : 2 ≤ 4) params ∧
      Q.ansatz.length = 32 ∧
      Q.rawProb true 0 + Q.rawProb true 1 = 1 ∧
      0 < softmax (Q.rawProb true) 0 ∧
      0 < softmax (Q.rawProb true) 1 ∧
      0 ≤ nllLoss (Q.rawProb true) 0 := by
  let blk : VQCBlockParams 4 :=
    ⟨fun i => (i.1 + 1 : ℝ) * (Real.pi / 6),
     fun i => (i.1 + 1 : ℝ) * (Real.pi / 5),
     fun i => (i.1 + 1 : ℝ) * (Real.pi / 7),
     fun i => (i.1 + 1 : ℝ) * (Real.pi / 8)⟩
  let params : Fin 2 → VQCBlockParams 4 := fun _ => blk
  let Q : QNN Bool 4 2 :=
    { encoder := fun b => Cslib.Quantum.ket (fun i : Fin 4 => b && decide (i.1 % 2 = 0))
      encoder_norm := fun b => Cslib.Quantum.norm_ket _
      ansatz := vqcAnsatz (by decide : 2 ≤ 4) params
      readout := fun bits => if bits 0 then 1 else 0 }
  refine ⟨params, Q, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using vqcAnsatz_length (by decide : 2 ≤ 4) params
  · have hsum := Q.sum_rawProb_eq_one true
    simpa [Fin.sum_univ_two] using hsum
  · exact softmax_pos (Q.rawProb true) 0
  · exact softmax_pos (Q.rawProb true) 1
  · exact nllLoss_nonneg (Q.rawProb true) 0

/-- Concrete `IBM_Auckland` NISQ noise witness (`main.tex:144, 157-159, 351`): SPAM stochasticity
and exact mitigation, depolarizing density preservation, and Meyer–Wallach separation `0` vs `1`.
-/
theorem witness_nisq_noise_ibm_auckland :
    let e : ℝ := 34 / 10000
    let p2q : ℝ := 244 / 10000
    let prob : Bool → ℝ := fun b => if b then 1 / 4 else 3 / 4
    IsColumnStochastic (spamMatrix e e) ∧
      spamMitigateMatrix e e *ᵥ (spamMatrix e e *ᵥ prob) = prob ∧
      Cslib.Quantum.IsDensityMatrix
        (depolarizingChannel p2q (Cslib.Quantum.pureState bell2Qubit)) ∧
      meyerWallach (Cslib.Quantum.ket (fun _ : Fin 4 => false)) = 0 ∧
      meyerWallach bell2Qubit = 1 := by
  intro e p2q prob
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isColumnStochastic_spamMatrix (by norm_num [e]) (by norm_num [e])
  · exact spamMitigate_mulVec_spam (e₀ := e) (e₁ := e) (by norm_num [e]) prob
  · exact isDensityMatrix_depolarizingChannel (by norm_num [p2q])
      (Cslib.Quantum.isDensityMatrix_pureState norm_bell2Qubit)
  · exact meyerWallach_ket_eq_zero (by decide : 0 < 4) _
  · exact meyerWallach_bell_eq_one

/-- Concrete bagging and committee-size witness (`main.tex:185, 255, 439`): exact OOB probability
`(5 / 6) ^ 2` for `N = 6, B = 2`, strict monotonicity and diminishing returns across committee
sizes `N_C ∈ {1, 3, 5, 7}` at `p = 3 / 4`, and a 3-learner uncorrelated ensemble on `Fin 8`
reducing variance from `1` to `1 / 3`. -/
theorem witness_bagging_committee_3_5_7 :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fin 6)).toOuterMeasure
        {draw | (0 : Fin 6) ∈ oobSet draw}).toReal = 25 / 36 ∧
      committeeAccuracy 0 (3 / 4) < committeeAccuracy 1 (3 / 4) ∧
      committeeAccuracy 1 (3 / 4) < committeeAccuracy 2 (3 / 4) ∧
      committeeAccuracy 2 (3 / 4) < committeeAccuracy 3 (3 / 4) ∧
      committeeAccuracy 3 (3 / 4) - committeeAccuracy 2 (3 / 4) <
        committeeAccuracy 2 (3 / 4) - committeeAccuracy 1 (3 / 4) ∧
      ∃ (Y : Fin 3 → (Fin 3 → Bool) → ℝ),
        (∀ i, pmfVar (Cslib.Probability.PMF.uniformOfFintype (Fin 3 → Bool)) (Y i) = 1) ∧
        (∀ i j, i ≠ j →
          pmfCov (Cslib.Probability.PMF.uniformOfFintype (Fin 3 → Bool)) (Y i) (Y j) = 0) ∧
        pmfVar (Cslib.Probability.PMF.uniformOfFintype (Fin 3 → Bool))
            (fun ω => ensembleAvg fun i => Y i ω) =
          1 / 3 := by
  have hp : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by norm_num
  have hoob :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fin 6)).toOuterMeasure
        {draw | (0 : Fin 6) ∈ oobSet draw}).toReal = 25 / 36 := by
    rw [oob_prob_eq (B := 2) (N := 6) (0 : Fin 6)]
    norm_num
  refine ⟨hoob, committeeAccuracy_strictMono hp (by decide),
    committeeAccuracy_strictMono hp (by decide),
    committeeAccuracy_strictMono hp (by decide),
    committeeAccuracy_diminishing_returns 1 hp, ?_⟩
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin 3 → Bool)
  let Y : Fin 3 → (Fin 3 → Bool) → ℝ := fun i ω => if ω i then 1 else -1
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun p k => if k = 0 then p.1 else if k = 1 then p.2.1 else p.2.2
      invFun := fun ω => (ω 0, ω 1, ω 2)
      left_inv := fun _ => rfl
      right_inv := fun ω => by ext k; fin_cases k <;> rfl }
  have hE : ∀ i : Fin 3, pmfExpect μ (Y i) = 0 := by
    intro i
    rw [pmfExpect_uniformOfFintype]
    have hsum : ∑ ω : Fin 3 → Bool, Y i ω = 0 := by
      rw [← Fintype.sum_equiv e (fun p => Y i (e p)) (Y i) (fun _ => rfl)]
      simp_rw [Fintype.sum_prod_type]
      fin_cases i <;> simp [e, Y]
    rw [hsum, zero_div]
  have hvar : ∀ i : Fin 3, pmfVar μ (Y i) = 1 := by
    intro i
    rw [pmfVar_eq_expect_sq_of_expect_zero μ (hE i), pmfExpect_uniformOfFintype]
    have hsq : ∀ ω : Fin 3 → Bool, Y i ω * Y i ω = 1 := by
      intro ω; dsimp only [Y]; cases ω i <;> norm_num
    simp_rw [hsq, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    norm_num
  have hcov : ∀ i j : Fin 3, i ≠ j → pmfCov μ (Y i) (Y j) = 0 := by
    intro i j hij
    rw [pmfCov_eq_expect_mul_of_expect_zero μ (hE i) (hE j), pmfExpect_uniformOfFintype]
    have hsum : ∑ ω : Fin 3 → Bool, Y i ω * Y j ω = 0 := by
      rw [← Fintype.sum_equiv e (fun p => Y i (e p) * Y j (e p)) _ (fun _ => rfl)]
      simp_rw [Fintype.sum_prod_type]
      fin_cases i <;> fin_cases j <;> simp_all [e, Y]
    rw [hsum, zero_div]
  refine ⟨Y, hvar, hcov, ?_⟩
  rw [pmfVar_ensembleAvg_of_uncorrelated μ Y hcov]
  simp_rw [hvar]
  norm_num

end Papers.arxiv_2403_10790

end
