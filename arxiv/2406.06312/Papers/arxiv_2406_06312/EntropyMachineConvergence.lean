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

public import Papers.arxiv_2406_06312.EntropyMachineRenewal

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stationary Distribution and Asymptotic Convergence of `entEstMachine` (`alg:ent_est`)

Formalization of the stationary probability distribution `entStationary` of the composite entropy
estimation machine `entEstMachine` (`alg:ent_est`), single-class primitive Perron–Frobenius
convergence of `stateDist` to `entStationary`, and the worst-case asymptotic `ε`-error probability
bound `(entEstEstimator hn hc hβ hδ).worstCaseErrProb ε ≤ δ` for all
`ε ≥ 10^{-5} + ψ_c(n) + β`.

## Main declarations

- **Stationary distribution**: `entMuNorm`, `entStationary`, `truncCounterProbLt_pos_of_pos_c`,
  `entStationary_isProbDist`, `entStationary_isStationaryMeasure`.
- **Asymptotic state-distribution convergence**: `entEstMachine_stateDist_tendsto`.
- **Asymptotic error probability (`lem:bias_mach2`)**: `entStationary_errProb_eq`,
  `entStationary_bias_errProb_le`, `entEstEstimator_errProb_tendsto`,
  `entEstEstimator_limsup_errProb_le`, `entEstEstimator_worstCaseErrProb_le`.

## Source correspondence

Source file: `EntropyPaper.tex`:
- Section 3:
  `entStationary`, `entEstMachine_stateDist_tendsto`, `entEstEstimator_errProb_tendsto`,
  `entEstEstimator_worstCaseErrProb_le`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Positive Epoch-Exit Probability and Stationary Distribution -/

section StationaryDistribution

private lemma entNextCntPMF_self_ge_half {n M : ℕ} (hM : 2 ≤ M) (p : PMF (Fin n))
    (x_reg : Fin n) (k : Fin (2 * M)) :
    (1 / 2 : ℝ) ≤ (entNextCntPMF hM p x_reg k k).toReal := by
  rw [entNextCntPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have hterm : ∀ x : Fin n, (p x).toReal * (1 / 2 : ℝ) ≤
      (p x * (if x = x_reg then
        if k.val = 0 then PMF.pure ⟨0, by omega⟩
        else (bernoulliPMF ((2 : ℝ) ^ (-(k.val : ℤ))) (by positivity)
          (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).map fun inc ↦
            if inc then if hlt : k.val + 1 < 2 * M then ⟨k.val + 1, hlt⟩
              else ⟨0, by omega⟩
            else k
      else PMF.pure k) k).toReal := fun x ↦ by
    rw [ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hx : x = x_reg
    · subst hx
      simp only [↓reduceIte]
      by_cases hk0 : k.val = 0
      · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
        simp only [hk0, ↓reduceIte, ← hkeq, PMF.pure_apply, ENNReal.toReal_one]
        norm_num
      · simp only [hk0, ↓reduceIte, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        have h1 : (2 : ℝ) ^ (-(k.val : ℤ)) ≤ 1 / 2 := by
          have hk1 : (1 : ℤ) ≤ (k.val : ℤ) := by omega
          calc (2 : ℝ) ^ (-(k.val : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 1 / 2 := by norm_num
        have hne_t : k ≠ if hlt : k.val + 1 < 2 * M then ⟨k.val + 1, hlt⟩
            else ⟨0, by omega⟩ := by
          split_ifs
          · exact Fin.ne_of_val_ne (by simp)
          · exact Fin.ne_of_val_ne (by simpa using hk0)
        simp only [↓reduceIte, Bool.false_eq_true, hne_t, zero_add]
        rw [bernoulliPMF_false_toReal]
        linarith
    · simp only [hx, ↓reduceIte, PMF.pure_apply, ENNReal.toReal_one]
      norm_num
  calc (1 / 2 : ℝ) = ∑ x : Fin n, (p x).toReal * (1 / 2 : ℝ) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ ↦ hterm x

private lemma exists_pos_pmf {n : ℕ} (_hn : 2 ≤ n) (p : PMF (Fin n)) :
    ∃ x : Fin n, 0 < (p x).toReal := by
  by_contra hnone
  push Not at hnone
  have hz : ∑ x : Fin n, (p x).toReal = 0 :=
    Finset.sum_eq_zero fun x _ ↦ le_antisymm (hnone x) ENNReal.toReal_nonneg
  linarith [PMF.sum_toReal_eq_one p]

private lemma entEpochStayKernel_pow_pos_path {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) {x : Fin n} (hx : 0 < (p x).toReal) :
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k < clockStates n c,
      0 < ((entEpochStayKernel hn hc p) ^ k) (entInitEpochU hn hc)
        (x, ⟨k, hk⟩, ⟨1, by have := clockStates_ge_two hn hc; omega⟩) := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  let cnt1 : Fin (2 * clockStates n c) := ⟨1, by omega⟩
  have hQ_nn : ∀ u v, 0 ≤ entEpochStayKernel hn hc p u v :=
    entEpochStayKernel_nonneg hn hc p
  intro k hk1 hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_one, entEpochStayKernel_apply, entInitEpochU_def]
      dsimp only
      simp only [↓reduceIte]
      by_cases h2M : 2 < clockStates n c
      · have hne12 : (⟨1, hk⟩ : Fin (clockStates n c)) ≠ ⟨2, h2M⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp only [h2M, ↓reduceDIte, hne12, ↓reduceIte, add_zero]
        positivity
      · simp only [h2M, ↓reduceDIte, add_zero]
        positivity
    · have hkl : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hkM : k < clockStates n c := by omega
      have hprev := ih hkl hkM
      let mid : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c) :=
        (x, ⟨k, hkM⟩, cnt1)
      have hstep : 0 < entEpochStayKernel hn hc p mid (x, ⟨k + 1, hk⟩, cnt1) := by
        dsimp only [mid]
        rw [entEpochStayKernel_apply]
        simp only [hk0, ↓reduceIte, clkStayKernel_apply, hk, ↓reduceDIte]
        have hne_clk : (⟨k + 1, hk⟩ : Fin (clockStates n c)) ≠ ⟨k, hkM⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp only [hne_clk, ↓reduceIte, zero_add, one_mul]
        have hcnt := entNextCntPMF_self_ge_half hM2 p x cnt1
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
        exact mul_pos (by linarith) hpow_pos
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun w _ ↦
          mul_nonneg (Matrix.pow_apply_nonneg hQ_nn k (entInitEpochU hn hc) w) (hQ_nn w _))
        ⟨mid, Finset.mem_univ mid, mul_pos hprev hstep⟩

/-- For any `2 ≤ n`, `0 < c`, and `p : PMF (Fin n)`, the non-saturation probability over a
single epoch is strictly positive (`0 < truncCounterProbLt (clockStates n c) p`). -/
theorem truncCounterProbLt_pos_of_pos_c {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) : 0 < truncCounterProbLt (clockStates n c) p := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  let M := clockStates n c
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  obtain ⟨x, hx⟩ := exists_pos_pmf hn p
  let u_top : Fin n × Fin M × Fin (2 * M) := (x, ⟨M - 1, by omega⟩, cnt1)
  have hpow_pos : 0 < ((entEpochStayKernel hn hc p) ^ (M - 1)) (entInitEpochU hn hc) u_top :=
    entEpochStayKernel_pow_pos_path hn hc p hx (M - 1) (by omega) (by omega)
  have hQ_nn := entEpochStayKernel_nonneg hn hc p
  have hmu_ge : ((entEpochStayKernel hn hc p) ^ (M - 1)) (entInitEpochU hn hc) u_top ≤
      entEpochMu hn hc p u_top := by
    rw [← (entEpochMu_hasSum_pow hn hc p u_top).tsum_eq]
    exact (entEpochMu_hasSum_pow hn hc p u_top).summable.le_tsum (M - 1) fun t _ ↦
      Matrix.pow_apply_nonneg hQ_nn t (entInitEpochU hn hc) u_top
  have hmu_pos : 0 < entEpochMu hn hc p u_top := lt_of_lt_of_le hpow_pos hmu_ge
  have hexit_pos : 0 < entEpochExitKernel hn hc p cnt1 u_top := by
    rw [entEpochExitKernel_apply]
    have hne0 : (clockStates n c - 1 : ℕ) ≠ 0 := by omega
    have hsum : (clockStates n c - 1) + 1 = clockStates n c := by omega
    dsimp only [u_top, M]
    simp only [hne0, ↓reduceIte, clkExitVec_def, hsum]
    have hcnt := entNextCntPMF_self_ge_half hM2 p x cnt1
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (-((clockStates n c - 1 : ℕ) : ℤ)) := by positivity
    exact mul_pos hpow (by linarith)
  have hinf_eq := (sum_entEpochMu_mul_exit hn hc p cnt1).1 (by dsimp [cnt1]; omega)
  have hinf_pos : 0 < (infCounterEpochDist M p 1).toReal := by
    rw [← hinf_eq]
    exact Finset.sum_pos' (fun u _ ↦
      mul_nonneg (entEpochMu_nonneg hn hc p u) (entEpochExitKernel_nonneg hn hc p cnt1 u))
      ⟨u_top, Finset.mem_univ u_top, mul_pos hmu_pos hexit_pos⟩
  rw [truncCounterProbLt_def]
  exact Finset.sum_pos' (fun _ _ ↦ ENNReal.toReal_nonneg)
    ⟨1, Finset.mem_range.mpr (by omega), hinf_pos⟩

/-- Clean Bernoulli parameter `cleanBiasParam (clockStates n c) p` lies in `(0, 1)` for all
`2 ≤ n` and `0 < c`. -/
lemma cleanBiasParam_pos_and_lt_one_of_pos_c {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) :
    0 < cleanBiasParam (clockStates n c) p ∧ cleanBiasParam (clockStates n c) p < 1 :=
  cleanBiasParam_pos_and_lt_one (clockStates_ge_two hn hc) p
    (truncCounterProbLt_pos_of_pos_c hn hc p)

/-- Normalized intra-epoch visit distribution `μ(u) / ∑ w, μ(w)` on
`Fin n × Fin M × Fin (2 * M)`. -/
def entMuNorm {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) : ℝ :=
  entEpochMu hn hc p u / ∑ w, entEpochMu hn hc p w

lemma entMuNorm_def {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entMuNorm hn hc p u = entEpochMu hn hc p u / ∑ w, entEpochMu hn hc p w := by
  rfl

lemma entMuNorm_nonneg {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    0 ≤ entMuNorm hn hc p u :=
  div_nonneg (entEpochMu_nonneg hn hc p u) (by linarith [sum_entEpochMu_ge_one hn hc p])

lemma sum_entMuNorm_eq_one {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n)) :
    ∑ u, entMuNorm hn hc p u = 1 := by
  simp only [entMuNorm_def, ← Finset.sum_div]
  have hge := sum_entEpochMu_ge_one hn hc p
  exact div_self (by linarith)

/-- Stationary distribution of `(entEstMachine hn hc hβ hδ).transMatrix p` on
`Fin (entTotalStates n c β δ)` factoring as `entMuNorm u * samaniegoStationary S_b θ sb`
under `entProdEquiv`. -/
def entStationary {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (_hβ : 0 < β) (_hδ : 0 < δ)
    (p : PMF (Fin n)) (s : Fin (entTotalStates n c β δ)) : ℝ :=
  let t := (entProdEquiv n c β δ).symm s
  entMuNorm hn hc p t.1 *
    samaniegoStationary (entBiasStates (clockStates n c) β δ)
      (cleanBiasParam (clockStates n c) p) t.2

lemma entStationary_def {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (_hβ : 0 < β)
    (_hδ : 0 < δ) (p : PMF (Fin n)) (s : Fin (entTotalStates n c β δ)) :
    entStationary hn hc _hβ _hδ p s =
      let t := (entProdEquiv n c β δ).symm s
      entMuNorm hn hc p t.1 *
        samaniegoStationary (entBiasStates (clockStates n c) β δ)
          (cleanBiasParam (clockStates n c) p) t.2 := by
  rfl

lemma entStationary_prodEquiv_apply {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (_hβ : 0 < β) (_hδ : 0 < δ) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ)) :
    entStationary hn hc _hβ _hδ p (entProdEquiv n c β δ (u, sb)) =
      entMuNorm hn hc p u *
        samaniegoStationary (entBiasStates (clockStates n c) β δ)
          (cleanBiasParam (clockStates n c) p) sb := by
  rw [entStationary_def]
  simp only [Equiv.symm_apply_apply]

theorem entStationary_isProbDist {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n)) : IsProbDist (entStationary hn hc hβ hδ p) := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  have ⟨hθ0, hθ1⟩ := cleanBiasParam_pos_and_lt_one_of_pos_c hn hc p
  have hσ := samaniegoStationary_isProbDist (by omega : 1 ≤ entBiasStates (clockStates n c) β δ)
    hθ0.le hθ1.le
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [entStationary_def]
    exact mul_nonneg (entMuNorm_nonneg hn hc p _) (hσ.nonneg _)
  · rw [← (entProdEquiv n c β δ).sum_comp, Fintype.sum_prod_type]
    simp_rw [entStationary_prodEquiv_apply]
    have hinner : ∀ u, (∑ sb, entMuNorm hn hc p u *
        samaniegoStationary (entBiasStates (clockStates n c) β δ)
          (cleanBiasParam (clockStates n c) p) sb) = entMuNorm hn hc p u := fun u ↦ by
      rw [← Finset.mul_sum, hσ.sum_eq_one, mul_one]
    simp_rw [hinner, sum_entMuNorm_eq_one hn hc p]

theorem entStationary_isStationaryMeasure {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) :
    IsStationaryMeasure ((entEstMachine hn hc hβ hδ).transMatrix p)
      (entStationary hn hc hβ hδ p) := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  let θ := cleanBiasParam M p
  let q := truncCounterProbLt M p
  have ⟨hθ0, hθ1⟩ := cleanBiasParam_pos_and_lt_one_of_pos_c hn hc p
  let Z : ℝ := ∑ w, entEpochMu hn hc p w
  have hZ_pos : 0 < Z := by linarith [sum_entEpochMu_ge_one hn hc p]
  have hstat_ep := (isStationaryMeasure_iff _ _).mp
    (samaniegoStationary_isStationaryMeasure_epochBiasMatrix hSb2 q hθ0.le hθ1.le)
  rw [isStationaryMeasure_iff]
  ext s'
  obtain ⟨⟨u', sb'⟩, rfl⟩ := (entProdEquiv n c β δ).surjective s'
  rw [Matrix.vecMul, dotProduct, ← (entProdEquiv n c β δ).sum_comp, Fintype.sum_prod_type,
    entStationary_prodEquiv_apply]
  simp_rw [entStationary_prodEquiv_apply, entTransMatrix_prodEquiv_eq hn hc hβ hδ p]
  have hsplit : (∑ u, ∑ sb, (entMuNorm hn hc p u * samaniegoStationary S_b θ sb) *
      (entEpochStayKernel hn hc p u u' * (if sb = sb' then 1 else 0) +
        if u' = entInitEpochU hn hc then
          ∑ k : Fin (2 * M), entEpochExitKernel hn hc p k u * entEpochBiasKernel M S_b k sb sb'
        else 0)) =
      (∑ u, entMuNorm hn hc p u * entEpochStayKernel hn hc p u u' *
        samaniegoStationary S_b θ sb') +
      (if u' = entInitEpochU hn hc then
        Z⁻¹ * (samaniegoStationary S_b θ ᵥ* epochBiasMatrix S_b q θ) sb' else 0) := by
    have hinner : ∀ u, (∑ sb : Fin S_b, (entMuNorm hn hc p u * samaniegoStationary S_b θ sb) *
        (entEpochStayKernel hn hc p u u' * (if sb = sb' then 1 else 0) +
          if u' = entInitEpochU hn hc then
            ∑ k : Fin (2 * M), entEpochExitKernel hn hc p k u * entEpochBiasKernel M S_b k sb sb'
          else 0)) =
        entMuNorm hn hc p u * entEpochStayKernel hn hc p u u' * samaniegoStationary S_b θ sb' +
        (if u' = entInitEpochU hn hc then
          Z⁻¹ * ∑ sb : Fin S_b, samaniegoStationary S_b θ sb * (entEpochMu hn hc p u *
            ∑ k : Fin (2 * M), entEpochExitKernel hn hc p k u *
              entEpochBiasKernel M S_b k sb sb')
        else 0) := fun u ↦ by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_eq_single sb' (fun sb hne ↦ by simp [hne])]
        simp only [↓reduceIte, mul_one]
        ring
      · by_cases hu' : u' = entInitEpochU hn hc
        · simp only [hu', ↓reduceIte, entMuNorm_def]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sb _ ↦ ?_
          dsimp only [Z]; ring
        · simp [hu']
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    by_cases hu' : u' = entInitEpochU hn hc
    · simp only [hu', ↓reduceIte, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      refine Finset.sum_congr rfl fun sb _ ↦ ?_
      rw [sum_exit_smul_bias_eq_epochBiasMatrix hn hc p S_b sb sb']
    · simp [hu']
  rw [hsplit]
  have hterm1 : (∑ u, entMuNorm hn hc p u * entEpochStayKernel hn hc p u u' *
      samaniegoStationary S_b θ sb') =
      Z⁻¹ * (entEpochMu hn hc p ᵥ* entEpochStayKernel hn hc p) u' *
        samaniegoStationary S_b θ sb' := by
    rw [Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [entMuNorm_def]
    dsimp only [Z]
    ring
  have hterm2 : (if u' = entInitEpochU hn hc then
      Z⁻¹ * (samaniegoStationary S_b θ ᵥ* epochBiasMatrix S_b q θ) sb' else 0) =
      Z⁻¹ * (if u' = entInitEpochU hn hc then 1 else 0) *
        samaniegoStationary S_b θ sb' := by
    rw [congrFun hstat_ep sb']
    split_ifs <;> ring
  rw [hterm1, hterm2]
  have hmu_eq := congrFun (entEpochMu_eq_single_add_vecMul hn hc p) u'
  simp only [Pi.add_apply, Pi.single_apply] at hmu_eq
  rw [entMuNorm_def]
  dsimp only [Z]
  calc Z⁻¹ * (entEpochMu hn hc p ᵥ* entEpochStayKernel hn hc p) u' *
          samaniegoStationary S_b θ sb' +
        Z⁻¹ * (if u' = entInitEpochU hn hc then 1 else 0) * samaniegoStationary S_b θ sb'
      = ((if u' = entInitEpochU hn hc then 1 else 0) +
          (entEpochMu hn hc p ᵥ* entEpochStayKernel hn hc p) u') / Z *
          samaniegoStationary S_b θ sb' := by ring
    _ = (entEpochMu hn hc p u' / Z) * samaniegoStationary S_b θ sb' := by rw [← hmu_eq]

end StationaryDistribution

/-! ### 2. Communicating-Class Perron–Frobenius State Convergence -/

section MachineConvergence

private lemma samaniegoMatrix_diag_pos_of_pos {S : ℕ} (hS : 2 ≤ S) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (sb : Fin S) :
    0 < samaniegoMatrix S θ sb sb := by
  have hdenom : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [samaniegoMatrix_apply]
  have h1 : ¬ sb.val = sb.val + 1 := by omega
  have h2 : ¬ sb.val + 1 = sb.val := by omega
  simp only [h1, h2, ↓reduceIte]
  by_cases hs0 : sb.val = 0
  · have hpos : (0 : ℝ) < ((S - 1 - sb.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq : 0 < 1 - θ := sub_pos.mpr hθ1
    have hnonneg : 0 ≤ (sb.val : ℝ) / ((S - 1 : ℕ) : ℝ) * θ := by positivity
    linarith [mul_pos (div_pos hpos hdenom) hq]
  · have hpos : (0 : ℝ) < (sb.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hq : 0 ≤ 1 - θ := (sub_pos.mpr hθ1).le
    have hnonneg : 0 ≤ ((S - 1 - sb.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - θ) := by positivity
    linarith [mul_pos (div_pos hpos hdenom) hθ0]

private lemma samaniegoMatrix_step_up_pos_of_pos {S : ℕ} (hS : 2 ≤ S) {θ : ℝ}
    (hθ0 : 0 < θ) {sb sb' : Fin S} (h : sb'.val = sb.val + 1) :
    0 < samaniegoMatrix S θ sb sb' := by
  have hdenom : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [samaniegoMatrix_apply]
  simp only [h, ↓reduceIte]
  have hpos : (0 : ℝ) < ((S - 1 - sb.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := sb'.isLt; omega)
  exact mul_pos (div_pos hpos hdenom) hθ0

private lemma samaniegoMatrix_step_down_pos_of_pos {S : ℕ} (hS : 2 ≤ S) {θ : ℝ}
    (hθ1 : θ < 1) {sb sb' : Fin S} (h : sb'.val + 1 = sb.val) :
    0 < samaniegoMatrix S θ sb sb' := by
  have hdenom : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [samaniegoMatrix_apply]
  have hne : ¬ (sb'.val = sb.val + 1) := by omega
  simp only [hne, h, ↓reduceIte]
  have hpos : (0 : ℝ) < (sb.val : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (div_pos hpos hdenom) (sub_pos.mpr hθ1)

private lemma entEpochBiasKernel_diag_pos {M S_b : ℕ} (hM : 2 ≤ M) (hSb : 2 ≤ S_b)
    (k : Fin (2 * M)) (sb : Fin S_b) :
    0 < entEpochBiasKernel M S_b k sb sb := by
  rw [entEpochBiasKernel_def]
  by_cases hk0 : k.val = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]
    have hM_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have hθ0 : 0 < 1 - (k.val : ℝ) / (2 * (M : ℝ)) := by
      rw [sub_pos, div_lt_one hM_pos]
      exact_mod_cast k.isLt
    have hθ1 : 1 - (k.val : ℝ) / (2 * (M : ℝ)) < 1 := by
      rw [sub_lt_self_iff]
      exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hM_pos
    exact samaniegoMatrix_diag_pos_of_pos hSb hθ0 hθ1 sb

private lemma entEpochStayKernel_pow_le_transMatrix_pow {n : ℕ} (hn : 2 ≤ n)
    {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n))
    (sb : Fin (entBiasStates (clockStates n c) β δ)) (t : ℕ)
    (u u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    ((entEpochStayKernel hn hc p) ^ t) u u' ≤
      (((entEstMachine hn hc hβ hδ).transMatrix p) ^ t)
        (entProdEquiv n c β δ (u, sb)) (entProdEquiv n c β δ (u', sb)) := by
  let P := (entEstMachine hn hc hβ hδ).transMatrix p
  let Q := entEpochStayKernel hn hc p
  have hP_nn : ∀ a b, 0 ≤ P a b :=
    ((entEstMachine hn hc hβ hδ).transMatrix_isStochasticMatrix p).nonneg
  have hQ_nn : ∀ a b, 0 ≤ Q a b := entEpochStayKernel_nonneg hn hc p
  have hstep1 : ∀ a b, Q a b ≤ P (entProdEquiv n c β δ (a, sb)) (entProdEquiv n c β δ (b, sb)) := by
    intro a b
    dsimp only [P, Q]
    rw [entTransMatrix_prodEquiv_eq]
    simp only [↓reduceIte, mul_one]
    have hex : 0 ≤ if b = entInitEpochU hn hc then
        ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k a *
          entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ) k sb sb
      else 0 := by
      split_ifs
      · refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (entEpochExitKernel_nonneg hn hc p k a) ?_
        have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
        have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
          entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
        exact (entEpochBiasKernel_diag_pos hM2 hSb2 k sb).le
      · exact le_rfl
    linarith
  induction t generalizing u u' with
  | zero =>
    by_cases h : u = u'
    · subst h; simp
    · have h' : entProdEquiv n c β δ (u, sb) ≠ entProdEquiv n c β δ (u', sb) := fun heq ↦
        h (congrArg Prod.fst ((entProdEquiv n c β δ).injective heq))
      simp [h, h']
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← (entProdEquiv n c β δ).sum_comp]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hcol : ∀ w, (Q ^ t) u w * Q w u' ≤
        ((P ^ t) (entProdEquiv n c β δ (u, sb)) (entProdEquiv n c β δ (w, sb))) *
          P (entProdEquiv n c β δ (w, sb)) (entProdEquiv n c β δ (u', sb)) := fun w ↦
      mul_le_mul (ih u w) (hstep1 w u') (hQ_nn w u')
        (Matrix.pow_apply_nonneg hP_nn t _ _)
    calc ∑ w, (Q ^ t) u w * Q w u'
        ≤ ∑ w, (P ^ t) (entProdEquiv n c β δ (u, sb)) (entProdEquiv n c β δ (w, sb)) *
            P (entProdEquiv n c β δ (w, sb)) (entProdEquiv n c β δ (u', sb)) :=
          Finset.sum_le_sum fun w _ ↦ hcol w
      _ ≤ ∑ w, ∑ sb'', (P ^ t) (entProdEquiv n c β δ (u, sb)) (entProdEquiv n c β δ (w, sb'')) *
            P (entProdEquiv n c β δ (w, sb'')) (entProdEquiv n c β δ (u', sb)) :=
          Finset.sum_le_sum fun w _ ↦ Finset.single_le_sum
            (f := fun sb'' ↦
              (P ^ t) (entProdEquiv n c β δ (u, sb)) (entProdEquiv n c β δ (w, sb'')) *
                P (entProdEquiv n c β δ (w, sb'')) (entProdEquiv n c β δ (u', sb)))
            (fun sb'' _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP_nn t _ _) (hP_nn _ _))
            (Finset.mem_univ sb)

private lemma entEpochStayKernel_pow_to_top_pos {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (hu : 1 ≤ u.2.1.val) :
    0 < ((entEpochStayKernel hn hc p) ^ (clockStates n c - 1 - u.2.1.val)) u
      (u.1, ⟨clockStates n c - 1, by have := clockStates_ge_two hn hc; omega⟩, u.2.2) := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  let Q := entEpochStayKernel hn hc p
  have hQ_nn : ∀ a b, 0 ≤ Q a b := entEpochStayKernel_nonneg hn hc p
  set d := clockStates n c - 1 - u.2.1.val
  have hclk_eq : u.2.1.val + d = clockStates n c - 1 := by
    have := u.2.1.isLt; omega
  clear_value d
  induction d generalizing u with
  | zero =>
    have hclk_top : u.2.1 = ⟨clockStates n c - 1, by omega⟩ := Fin.ext (by omega)
    have heq : u = (u.1, ⟨clockStates n c - 1, by omega⟩, u.2.2) := by
      ext <;> simp [hclk_top]
    rw [pow_zero, ← heq]
    simp
  | succ d ih =>
    have hnext : u.2.1.val + 1 < clockStates n c := by omega
    let v : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c) :=
      (u.1, ⟨u.2.1.val + 1, hnext⟩, u.2.2)
    have huv : 0 < Q u v := by
      dsimp only [Q, v]
      rw [entEpochStayKernel_apply]
      have hne0 : u.2.1.val ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, clkStayKernel_apply, hnext, ↓reduceDIte]
      have hne_clk : (⟨u.2.1.val + 1, hnext⟩ : Fin (clockStates n c)) ≠ u.2.1 :=
        Fin.ne_of_val_ne (by simp)
      simp only [hne_clk, ↓reduceIte, zero_add, one_mul]
      have hcnt := entNextCntPMF_self_ge_half hM2 p u.1 u.2.2
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(u.2.1.val : ℤ)) := by positivity
      exact mul_pos (by linarith) hpow_pos
    have hih := ih v (by simp [v]) (by dsimp [v]; omega)
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun w _ ↦
        mul_nonneg (hQ_nn u w) (Matrix.pow_apply_nonneg hQ_nn d w _))
      ⟨v, Finset.mem_univ v, mul_pos huv hih⟩

private lemma entTransMatrix_hasAccess_any_to_u0 {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ)) :
    HasAccess ((entEstMachine hn hc hβ hδ).transMatrix p)
      (entProdEquiv n c β δ (u, sb))
      (entProdEquiv n c β δ (entInitEpochU hn hc, sb)) := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  let P := (entEstMachine hn hc hβ hδ).transMatrix p
  let Q := entEpochStayKernel hn hc p
  have hP_nn : ∀ a b, 0 ≤ P a b :=
    ((entEstMachine hn hc hβ hδ).transMatrix_isStochasticMatrix p).nonneg
  have exit_pos : ∀ (x : Fin n) (k : Fin (2 * M)),
      0 < P (entProdEquiv n c β δ ((x, ⟨M - 1, by omega⟩, k), sb))
        (entProdEquiv n c β δ (entInitEpochU hn hc, sb)) := fun x k ↦ by
    dsimp only [P]
    rw [entTransMatrix_prodEquiv_eq]
    simp only [↓reduceIte]
    have hq_nn : 0 ≤ Q (x, ⟨M - 1, by omega⟩, k) (entInitEpochU hn hc) * (1 : ℝ) := by
      rw [mul_one]; exact entEpochStayKernel_nonneg hn hc p _ _
    have hex : 0 < entEpochExitKernel hn hc p k (x, ⟨M - 1, by omega⟩, k) *
        entEpochBiasKernel M S_b k sb sb := by
      rw [entEpochExitKernel_apply]
      have hne0 : (clockStates n c - 1 : ℕ) ≠ 0 := by omega
      have hsum : (clockStates n c - 1) + 1 = clockStates n c := by omega
      dsimp only [M]
      simp only [hne0, ↓reduceIte, clkExitVec_def, hsum]
      have hcnt := entNextCntPMF_self_ge_half hM2 p x k
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-((clockStates n c - 1 : ℕ) : ℤ)) := by positivity
      exact mul_pos (mul_pos hpow (by linarith)) (entEpochBiasKernel_diag_pos hM2 hSb2 k sb)
    have hsum_pos : 0 < ∑ k' : Fin (2 * M),
        entEpochExitKernel hn hc p k' (x, ⟨M - 1, by omega⟩, k) *
          entEpochBiasKernel M S_b k' sb sb :=
      Finset.sum_pos' (fun k' _ ↦ mul_nonneg (entEpochExitKernel_nonneg hn hc p k' _)
        ((entEpochBiasKernel_diag_pos hM2 hSb2 k' sb).le)) ⟨k, Finset.mem_univ k, hex⟩
    linarith
  by_cases hu0 : u.2.1.val = 0
  · obtain ⟨x, hx⟩ := exists_pos_pmf hn p
    let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
    let v₁ : Fin n × Fin M × Fin (2 * M) := (x, ⟨1, by omega⟩, cnt1)
    have huv₁ : 0 < P (entProdEquiv n c β δ (u, sb)) (entProdEquiv n c β δ (v₁, sb)) := by
      have hq : 0 < Q u v₁ := by
        dsimp only [Q, v₁, cnt1, M]
        rw [entEpochStayKernel_apply]
        simp only [hu0, ↓reduceIte]
        by_cases h2M : 2 < clockStates n c
        · have hne12 : (⟨1, by omega⟩ : Fin (clockStates n c)) ≠ ⟨2, h2M⟩ :=
            Fin.ne_of_val_ne (by simp)
          simp only [h2M, ↓reduceDIte, hne12, ↓reduceIte, add_zero]
          positivity
        · simp only [h2M, ↓reduceDIte, add_zero]
          positivity
      have hpow1 := entEpochStayKernel_pow_le_transMatrix_pow hn hc hβ hδ p sb 1 u v₁
      rw [pow_one, pow_one] at hpow1
      exact lt_of_lt_of_le hq hpow1
    have hv₁_top : 0 < (Q ^ (M - 2)) v₁ (x, ⟨M - 1, by omega⟩, cnt1) := by
      have htop := entEpochStayKernel_pow_to_top_pos hn hc p v₁ (by simp [v₁])
      simpa [Q, M, v₁, show clockStates n c - 1 - 1 = clockStates n c - 2 by omega] using htop
    have hp_top : 0 < (P ^ (M - 2)) (entProdEquiv n c β δ (v₁, sb))
        (entProdEquiv n c β δ ((x, ⟨M - 1, by omega⟩, cnt1), sb)) :=
      lt_of_lt_of_le hv₁_top (entEpochStayKernel_pow_le_transMatrix_pow hn hc hβ hδ p sb _ _ _)
    have hacc1 : HasAccess P (entProdEquiv n c β δ (u, sb)) (entProdEquiv n c β δ (v₁, sb)) :=
      hasAccess_of_pos huv₁
    have hacc2 : HasAccess P (entProdEquiv n c β δ (v₁, sb))
        (entProdEquiv n c β δ (entInitEpochU hn hc, sb)) := by
      refine ⟨M - 2 + 1, by omega, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP_nn (M - 2) _ w)
        (hP_nn w _)) ⟨entProdEquiv n c β δ ((x, ⟨M - 1, by omega⟩, cnt1), sb), Finset.mem_univ _,
          mul_pos hp_top (exit_pos x cnt1)⟩
    exact hacc1.trans hP_nn hacc2
  · have hu1 : 1 ≤ u.2.1.val := Nat.one_le_iff_ne_zero.mpr hu0
    have hq_top : 0 < (Q ^ (M - 1 - u.2.1.val)) u (u.1, ⟨M - 1, by omega⟩, u.2.2) :=
      entEpochStayKernel_pow_to_top_pos hn hc p u hu1
    have hp_top : 0 < (P ^ (M - 1 - u.2.1.val)) (entProdEquiv n c β δ (u, sb))
        (entProdEquiv n c β δ ((u.1, ⟨M - 1, by omega⟩, u.2.2), sb)) :=
      lt_of_lt_of_le hq_top (entEpochStayKernel_pow_le_transMatrix_pow hn hc hβ hδ p sb _ _ _)
    refine ⟨M - 1 - u.2.1.val + 1, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP_nn _ _ w) (hP_nn w _))
      ⟨entProdEquiv n c β δ ((u.1, ⟨M - 1, by omega⟩, u.2.2), sb), Finset.mem_univ _,
        mul_pos hp_top (exit_pos u.1 u.2.2)⟩

private lemma entTransMatrix_hasAccess_u0_sb {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n))
    (sb sb' : Fin (entBiasStates (clockStates n c) β δ)) :
    HasAccess ((entEstMachine hn hc hβ hδ).transMatrix p)
      (entProdEquiv n c β δ (entInitEpochU hn hc, sb))
      (entProdEquiv n c β δ (entInitEpochU hn hc, sb')) := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  let P := (entEstMachine hn hc hβ hδ).transMatrix p
  let u₀ := entInitEpochU hn hc
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  have hP_nn : ∀ a b, 0 ≤ P a b :=
    ((entEstMachine hn hc hβ hδ).transMatrix_isStochasticMatrix p).nonneg
  obtain ⟨x, hx⟩ := exists_pos_pmf hn p
  let u_top : Fin n × Fin M × Fin (2 * M) := (x, ⟨M - 1, by omega⟩, cnt1)
  have h01 : (0 : ℝ) < 1 - (cnt1.val : ℝ) / (2 * (M : ℝ)) := by
    have hM_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    rw [sub_pos, div_lt_one hM_pos]; exact_mod_cast cnt1.isLt
  have h11 : 1 - (cnt1.val : ℝ) / (2 * (M : ℝ)) < 1 := by
    rw [sub_lt_self_iff]; exact div_pos (by dsimp [cnt1]; norm_num) (by positivity)
  have hadj : ∀ a b : Fin S_b, (a = b ∨ b.val = a.val + 1 ∨ b.val + 1 = a.val) →
      HasAccess P (entProdEquiv n c β δ (u₀, a)) (entProdEquiv n c β δ (u₀, b)) := by
    intro a b hab
    have hq_top : 0 < ((entEpochStayKernel hn hc p) ^ (M - 1)) u₀ u_top :=
      entEpochStayKernel_pow_pos_path hn hc p hx (M - 1) (by omega) (by omega)
    have hp_top : 0 < (P ^ (M - 1)) (entProdEquiv n c β δ (u₀, a))
        (entProdEquiv n c β δ (u_top, a)) :=
      lt_of_lt_of_le hq_top (entEpochStayKernel_pow_le_transMatrix_pow hn hc hβ hδ p a _ _ _)
    have hexit : 0 < entEpochExitKernel hn hc p cnt1 u_top := by
      rw [entEpochExitKernel_apply]
      have hne0 : (clockStates n c - 1 : ℕ) ≠ 0 := by omega
      have hsum : (clockStates n c - 1) + 1 = clockStates n c := by omega
      dsimp only [u_top, M]
      simp only [hne0, ↓reduceIte, clkExitVec_def, hsum]
      have hcnt := entNextCntPMF_self_ge_half hM2 p x cnt1
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-((clockStates n c - 1 : ℕ) : ℤ)) := by positivity
      exact mul_pos hpow (by linarith)
    have hbias_pos : 0 < entEpochBiasKernel M S_b cnt1 a b := by
      rw [entEpochBiasKernel_def]
      simp only [show cnt1.val ≠ 0 by simp [cnt1], ↓reduceIte]
      rcases hab with rfl | hup | hdn
      · exact samaniegoMatrix_diag_pos_of_pos hSb2 h01 h11 a
      · exact samaniegoMatrix_step_up_pos_of_pos hSb2 h01 hup
      · exact samaniegoMatrix_step_down_pos_of_pos hSb2 h11 hdn
    have hp_exit : 0 < P (entProdEquiv n c β δ (u_top, a)) (entProdEquiv n c β δ (u₀, b)) := by
      dsimp only [P, u₀]
      rw [entTransMatrix_prodEquiv_eq]
      simp only [↓reduceIte]
      have hq_nn : 0 ≤ entEpochStayKernel hn hc p u_top (entInitEpochU hn hc) *
          (if a = b then 1 else 0) :=
        mul_nonneg (entEpochStayKernel_nonneg hn hc p _ _) (by split_ifs <;> norm_num)
      have hsum_pos : 0 < ∑ k : Fin (2 * M), entEpochExitKernel hn hc p k u_top *
          entEpochBiasKernel M S_b k a b := by
        refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (entEpochExitKernel_nonneg hn hc p k _) ?_)
          ⟨cnt1, Finset.mem_univ cnt1, mul_pos hexit hbias_pos⟩
        rw [entEpochBiasKernel_def]
        by_cases hk0 : k.val = 0
        · simp [hk0, Matrix.one_apply]; split_ifs <;> norm_num
        · simp only [hk0, ↓reduceIte]
          have h0 : 0 ≤ 1 - (k.val : ℝ) / (2 * (M : ℝ)) := by
            rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast k.isLt.le
          have h1 : 1 - (k.val : ℝ) / (2 * (M : ℝ)) ≤ 1 := by
            rw [sub_le_self_iff]; positivity
          exact (samaniegoMatrix_isStochasticMatrix hSb2 h0 h1).nonneg a b
      linarith
    refine ⟨(M - 1) + 1, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun w _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hP_nn (M - 1) _ w) (hP_nn w _))
      ⟨entProdEquiv n c β δ (u_top, a), Finset.mem_univ _, mul_pos hp_top hp_exit⟩
  have hup : ∀ (d : ℕ) (a b : Fin S_b), b.val = a.val + d →
      HasAccess P (entProdEquiv n c β δ (u₀, a)) (entProdEquiv n c β δ (u₀, b)) := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have hab : a = b := Fin.ext h.symm
      subst hab
      exact hadj a a (Or.inl rfl)
    | succ d ih =>
      intro a b h
      let mid : Fin S_b := ⟨b.val - 1, by omega⟩
      have h1 := ih a mid (by dsimp [mid]; omega)
      have h2 := hadj mid b (Or.inr (Or.inl (by dsimp [mid]; omega)))
      exact h1.trans hP_nn h2
  have hdown : ∀ (d : ℕ) (a b : Fin S_b), a.val = b.val + d →
      HasAccess P (entProdEquiv n c β δ (u₀, a)) (entProdEquiv n c β δ (u₀, b)) := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have hab : a = b := Fin.ext h
      subst hab
      exact hadj a a (Or.inl rfl)
    | succ d ih =>
      intro a b h
      let mid : Fin S_b := ⟨a.val - 1, by omega⟩
      have h1 := hadj a mid (Or.inr (Or.inr (by dsimp [mid]; omega)))
      have h2 := ih mid b (by dsimp [mid]; omega)
      exact h1.trans hP_nn h2
  rcases le_total sb.val sb'.val with h | h
  · exact hup (sb'.val - sb.val) sb sb' (by omega)
  · exact hdown (sb.val - sb'.val) sb sb' (by omega)

/-- Convergence of the composite machine distribution `(entEstMachine hn hc hβ hδ).stateDist p t`
to the stationary measure `entStationary hn hc hβ hδ p` as `t → ∞`. -/
theorem entEstMachine_stateDist_tendsto {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) (s : Fin (entTotalStates n c β δ)) :
    Tendsto (fun t : ℕ ↦ ((entEstMachine hn hc hβ hδ).stateDist p t s).toReal)
      atTop (𝓝 (entStationary hn hc hβ hδ p s)) := by
  classical
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  let mach := entEstMachine hn hc hβ hδ
  let P := mach.transMatrix p
  let init := mach.init
  let u₀ := entInitEpochU hn hc
  let sb₀ : Fin S_b :=
    ⟨0, by rw [show S_b = entBiasStates M β δ from rfl, entBiasStates_def]; omega⟩
  have hinit_eq : init = entProdEquiv n c β δ (u₀, sb₀) := entEstMachine_init_eq hn hc hβ hδ
  have hP_stoch := mach.transMatrix_isStochasticMatrix p
  have hP_nn : ∀ a b, 0 ≤ P a b := hP_stoch.nonneg
  have hinit_self : HasAccess P init init := by
    rw [hinit_eq]
    exact entTransMatrix_hasAccess_u0_sb hn hc hβ hδ p sb₀ sb₀
  have haccess_R_init : ∀ w : Fin (entTotalStates n c β δ), HasAccess P w init := by
    intro w
    obtain ⟨⟨u, sb⟩, rfl⟩ := (entProdEquiv n c β δ).surjective w
    have h1 := entTransMatrix_hasAccess_any_to_u0 hn hc hβ hδ p u sb
    have h2 := entTransMatrix_hasAccess_u0_sb hn hc hβ hδ p sb sb₀
    rw [hinit_eq]
    exact h1.trans hP_nn h2
  let R : Set (Fin (entTotalStates n c β δ)) := Matrix.communicatingClass P init
  have hComm : Matrix.IsCommunicatingClass P R :=
    Matrix.isCommunicatingClass_communicatingClass hP_nn hinit_self
  have hinit_R : init ∈ R := by
    rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
    exact ⟨hinit_self, hinit_self⟩
  have hno_exit : ∀ a ∈ R, ∀ w ∉ R, P a w = 0 := by
    intro a ha w hw
    by_contra hne
    have hpos : 0 < P a w := lt_of_le_of_ne (hP_nn a w) (Ne.symm hne)
    rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
      at ha hw
    exact hw ⟨ha.1.trans hP_nn (hasAccess_of_pos hpos), haccess_R_init w⟩
  have hSubStoch : Matrix.submatrixClass P R ∈ rowStochastic ℝ R := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun a b ↦ hP_nn a.1 b.1, fun a ↦ ?_⟩
    calc ∑ b : R, Matrix.submatrixClass P R a b
        = ∑ b : R, P a.1 b.1 := rfl
      _ = ∑ w ∈ (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.coe_injective⟩, P a.1 w := by
          rw [Finset.sum_map]; rfl
      _ = ∑ w : Fin (entTotalStates n c β δ), P a.1 w := by
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
          refine hno_exit a.1 a.2 w fun hwR ↦ hw ?_
          exact Finset.mem_map.mpr ⟨⟨w, hwR⟩, Finset.mem_univ _, rfl⟩
      _ = 1 := hP_stoch.row_sum a.1
  have hSubIrr : (Matrix.submatrixClass P R).IsIrreducible :=
    Matrix.isIrreducible_submatrixClass hP_nn hComm
  obtain ⟨x_pos, hx_pos⟩ := exists_pos_pmf hn p
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  let u_diag : Fin n × Fin M × Fin (2 * M) := (x_pos, ⟨1, by omega⟩, cnt1)
  let s_diag : Fin (entTotalStates n c β δ) := entProdEquiv n c β δ (u_diag, sb₀)
  have hs_diag_mem : s_diag ∈ R := by
    have hq : 0 < entEpochStayKernel hn hc p u₀ u_diag := by
      dsimp only [u₀, u_diag, cnt1, M]
      rw [entEpochStayKernel_apply, entInitEpochU_def]
      dsimp only
      simp only [↓reduceIte]
      by_cases h2M : 2 < clockStates n c
      · have hne12 : (⟨1, by omega⟩ : Fin (clockStates n c)) ≠ ⟨2, h2M⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp only [h2M, ↓reduceDIte, hne12, ↓reduceIte, add_zero]
        positivity
      · simp only [h2M, ↓reduceDIte, add_zero]
        positivity
    have hp1 : 0 < P init s_diag := by
      rw [hinit_eq]
      have h1 := entEpochStayKernel_pow_le_transMatrix_pow hn hc hβ hδ p sb₀ 1 u₀ u_diag
      rw [pow_one, pow_one] at h1
      exact lt_of_lt_of_le hq h1
    rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
    exact ⟨hasAccess_of_pos hp1, haccess_R_init s_diag⟩
  have hdiag_pos : 0 < Matrix.submatrixClass P R ⟨s_diag, hs_diag_mem⟩ ⟨s_diag, hs_diag_mem⟩ := by
    rw [Matrix.submatrixClass_apply]
    have hq_diag : 0 < entEpochStayKernel hn hc p u_diag u_diag := by
      dsimp only [u_diag, cnt1, M]
      rw [entEpochStayKernel_apply]
      simp only [Nat.one_ne_zero, ↓reduceIte, clkStayKernel_apply]
      have hcnt : (1 / 2 : ℝ) ≤ (entNextCntPMF hM2 p x_pos
          ⟨1, by omega⟩ ⟨1, by omega⟩).toReal :=
        entNextCntPMF_self_ge_half hM2 p x_pos ⟨1, by omega⟩
      have hpow_half : (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 2 := by norm_num
      have hclk : 0 < (1 - (2 : ℝ) ^ (-((1 : ℕ) : ℤ))) +
          (if h : 1 + 1 < clockStates n c then
            if (⟨1, by omega⟩ : Fin (clockStates n c)) = ⟨1 + 1, h⟩ then
              (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) else 0 else 0) := by
        rw [hpow_half]
        have hnn : 0 ≤ if h : 1 + 1 < clockStates n c then
            if (⟨1, by omega⟩ : Fin (clockStates n c)) = ⟨1 + 1, h⟩ then
              (1 / 2 : ℝ) else 0 else 0 := by
          split_ifs <;> positivity
        linarith
      exact mul_pos (mul_pos one_pos (by linarith)) hclk
    have h1 := entEpochStayKernel_pow_le_transMatrix_pow hn hc hβ hδ p sb₀ 1 u_diag u_diag
    rw [pow_one, pow_one] at h1
    exact lt_of_lt_of_le hq_diag h1
  have hPer : Matrix.matrixPeriod (Matrix.submatrixClass P R) = 1 :=
    Matrix.matrixPeriod_eq_one_of_pos_diag hSubIrr ⟨⟨s_diag, hs_diag_mem⟩, hdiag_pos⟩
  let π := entStationary hn hc hβ hδ p
  have hπ_prob := entStationary_isProbDist hn hc hβ hδ p
  have hπ_stat := entStationary_isStationaryMeasure hn hc hβ hδ p
  have hπ_outside : ∀ w, w ∉ R → π w = 0 := by
    intro w hwR
    by_contra hne
    have hpos : 0 < π w := lt_of_le_of_ne (hπ_prob.nonneg w) (Ne.symm hne)
    obtain ⟨⟨u, sb⟩, rfl⟩ := (entProdEquiv n c β δ).surjective w
    dsimp only [π] at hpos
    rw [entStationary_prodEquiv_apply, entMuNorm_def] at hpos
    have hZ_pos : 0 < ∑ w', entEpochMu hn hc p w' := by
      linarith [sum_entEpochMu_ge_one hn hc p]
    have hmu_pos : 0 < entEpochMu hn hc p u := by
      by_contra hle
      have h0 : entEpochMu hn hc p u = 0 :=
        le_antisymm (not_lt.mp hle) (entEpochMu_nonneg hn hc p u)
      simp [h0] at hpos
    have hex_t : ∃ t : ℕ, 0 < ((entEpochStayKernel hn hc p) ^ t) (entInitEpochU hn hc) u := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ t : ℕ, ((entEpochStayKernel hn hc p) ^ t) (entInitEpochU hn hc) u = 0 :=
        fun t ↦ le_antisymm (hnone t)
          (Matrix.pow_apply_nonneg (entEpochStayKernel_nonneg hn hc p) t _ u)
      have hsum := (entEpochMu_hasSum_pow hn hc p u).tsum_eq
      simp_rw [h0, tsum_zero] at hsum
      linarith
    obtain ⟨t, ht⟩ := hex_t
    have hpt : 0 < (P ^ t) (entProdEquiv n c β δ (u₀, sb)) (entProdEquiv n c β δ (u, sb)) :=
      lt_of_lt_of_le ht (entEpochStayKernel_pow_le_transMatrix_pow hn hc hβ hδ p sb t u₀ u)
    have hacc1 : HasAccess P init (entProdEquiv n c β δ (u₀, sb)) := by
      rw [hinit_eq]
      exact entTransMatrix_hasAccess_u0_sb hn hc hβ hδ p sb₀ sb
    have hacc_iw : HasAccess P init (entProdEquiv n c β δ (u, sb)) := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [pow_zero, Matrix.one_apply] at ht
        by_cases hu : entInitEpochU hn hc = u
        · subst hu; exact hacc1
        · simp [hu] at ht
      · exact hacc1.trans hP_nn ⟨t, Nat.one_le_iff_ne_zero.mpr ht0, hpt⟩
    rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
      at hwR
    exact hwR ⟨hacc_iw, haccess_R_init _⟩
  have hstate_pow : ∀ t : ℕ, (mach.stateDist p t s).toReal = (P ^ t) init s := fun t ↦ by
    have hvec := congrFun (mach.stateDist_toProbDist_eq_vecMul p t) s
    simp_rw [PMF.toProbDist_apply] at hvec
    rw [hvec, Matrix.vecMul, dotProduct,
      Fintype.sum_eq_single init (fun w hw ↦ by
        simp [PMF.pure_apply, show w ≠ mach.init from hw])]
    simp [PMF.pure_apply, P, init]
  change Tendsto (fun t : ℕ ↦ (mach.stateDist p t s).toReal) atTop
    (𝓝 (entStationary hn hc hβ hδ p s))
  simp_rw [hstate_pow]
  by_cases hsR : s ∈ R
  · let ν : R → ℝ := fun r ↦ π r.1
    have hν_sum : ∑ r : R, ν r = 1 := by
      have h1 := hπ_prob.sum_eq_one
      calc ∑ r : R, π r.1
          = ∑ w ∈ (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.coe_injective⟩, π w := by
              rw [Finset.sum_map]; rfl
        _ = ∑ w : Fin (entTotalStates n c β δ), π w := by
            refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
            exact hπ_outside w fun hwR ↦ hw (Finset.mem_map.mpr ⟨⟨w, hwR⟩, Finset.mem_univ _, rfl⟩)
        _ = 1 := h1
    have hν_ne : ν ≠ 0 := fun h0 ↦ by
      have hz : ∑ r : R, ν r = 0 := Finset.sum_eq_zero fun r _ ↦ congrFun h0 r
      linarith
    have hν_stat : ν ᵥ* Matrix.submatrixClass P R = ν := by
      ext r'
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrixClass_apply]
      calc ∑ r : R, π r.1 * P r.1 r'.1
          = ∑ w ∈ (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.coe_injective⟩,
              π w * P w r'.1 := by
            rw [Finset.sum_map]; rfl
        _ = ∑ w : Fin (entTotalStates n c β δ), π w * P w r'.1 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
            have h0 : π w = 0 := hπ_outside w fun hwR ↦
              hw (Finset.mem_map.mpr ⟨⟨w, hwR⟩, Finset.mem_univ _, rfl⟩)
            rw [h0, zero_mul]
        _ = (π ᵥ* P) r'.1 := rfl
        _ = π r'.1 := congrFun ((isStationaryMeasure_iff P π).mp hπ_stat) r'.1
    have _hneR : Nonempty R := ⟨⟨init, hinit_R⟩⟩
    have hlim := Matrix.tendsto_pow_apply_of_vecMul_eq_of_isIrreducible_rowStochastic
      hSubStoch hSubIrr hPer hν_ne hν_stat ⟨init, hinit_R⟩ ⟨s, hsR⟩
    rw [hν_sum, inv_one, one_mul] at hlim
    refine hlim.congr fun t ↦ ?_
    exact Matrix.pow_submatrixClass_eq_of_isCommunicatingClass hP_nn hComm t
      ⟨init, hinit_R⟩ ⟨s, hsR⟩
  · have hzero_seq : ∀ t : ℕ, (P ^ t) init s = 0 := fun t ↦ by
      by_contra hne
      have hpos : 0 < (P ^ t) init s :=
        lt_of_le_of_ne (Matrix.pow_apply_nonneg hP_nn t init s) (Ne.symm hne)
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [pow_zero, Matrix.one_apply] at hpos
        by_cases hs : init = s
        · subst hs; exact hsR hinit_R
        · simp [hs] at hpos
      · rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
          at hsR
        exact hsR ⟨⟨t, Nat.one_le_iff_ne_zero.mpr ht0, hpos⟩, haccess_R_init s⟩
    have hπs : entStationary hn hc hβ hδ p s = 0 := hπ_outside s hsR
    simp_rw [hzero_seq, hπs]
    exact tendsto_const_nhds

end MachineConvergence

/-! ### 3. Asymptotic Error Convergence and Worst-Case Guarantee -/

section AsymptoticError

private lemma tendsto_sum_univ {ι α : Type*} [Fintype ι] {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i : ι, f i a) l (𝓝 (∑ i : ι, g i)) := by
  classical
  have hind : ∀ s : Finset ι, Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (hf j).add ih
  exact hind Finset.univ

theorem entStationary_errProb_eq {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) (ε : ℝ) :
    ((by
      classical
      exact ∑ s : Fin (entTotalStates n c β δ),
        if |(entEstEstimator hn hc hβ hδ).estimate s - shannonEntropyBits p| > ε then
          entStationary hn hc hβ hδ p s
        else 0) : ℝ) =
    ((by
      classical
      exact ∑ sb : Fin (entBiasStates (clockStates n c) β δ),
        if |clampedEntEstimate n (clockStates n c) (entBiasStates (clockStates n c) β δ) sb -
            shannonEntropyBits p| > ε then
          samaniegoStationary (entBiasStates (clockStates n c) β δ)
            (cleanBiasParam (clockStates n c) p) sb
        else 0) : ℝ) := by
  classical
  rw [← (entProdEquiv n c β δ).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun sb _ ↦ ?_
  have hest : ∀ u, (entEstEstimator hn hc hβ hδ).estimate (entProdEquiv n c β δ (u, sb)) =
      clampedEntEstimate n (clockStates n c) (entBiasStates (clockStates n c) β δ) sb :=
    fun u ↦ by
      rw [entEstEstimator_estimate_apply, entProdEquiv_apply, Equiv.symm_apply_apply]
  simp_rw [hest, entStationary_prodEquiv_apply]
  by_cases hgt : |clampedEntEstimate n (clockStates n c)
      (entBiasStates (clockStates n c) β δ) sb - shannonEntropyBits p| > ε
  · simp only [hgt, ↓reduceIte, ← Finset.sum_mul, sum_entMuNorm_eq_one hn hc p, one_mul]
  · simp only [hgt, ↓reduceIte, Finset.sum_const_zero]

theorem entStationary_bias_errProb_le {n : ℕ} {c β δ ε : ℝ} (hn : 2 ≤ n) (hc : 1 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (hε : (10 : ℝ) ^ (-5 : ℤ) + psiC c n + β ≤ ε)
    (p : PMF (Fin n)) :
    (by
      classical
      exact ∑ sb : Fin (entBiasStates (clockStates n c) β δ),
        if |clampedEntEstimate n (clockStates n c) (entBiasStates (clockStates n c) β δ) sb -
            shannonEntropyBits p| > ε then
          samaniegoStationary (entBiasStates (clockStates n c) β δ)
            (cleanBiasParam (clockStates n c) p) sb
        else 0) ≤ δ := by
  classical
  set M := clockStates n c
  set S_b := entBiasStates M β δ
  have hc0 : 0 < c := by linarith
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc0
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  have ⟨hθ0, hθ1, b, hθ_eq, hb_le⟩ := lem_bias_mach hn hc p
  have hbm2 := (lem_bias_mach2 (by omega : 1 ≤ M) hβ hδ hθ0.le hθ1.le hθ_eq).1
  have hH_mem : shannonEntropyBits p ∈ Set.Icc (0 : ℝ) (Real.logb 2 n) :=
    ⟨shannonEntropyBits_nonneg p, by
      simpa [Fintype.card_fin] using shannonEntropyBits_le_logb_card p⟩
  have hσ := samaniegoStationary_isProbDist (by omega : 1 ≤ S_b) hθ0.le hθ1.le
  refine (Finset.sum_le_sum fun sb _ ↦ ?_).trans hbm2
  dsimp only [M, S_b]
  split_ifs with h1 h2
  · exact le_rfl
  · have hclamp := abs_clampedEntEstimate_sub_le (M := clockStates n c)
      (S_bias := entBiasStates (clockStates n c) β δ) hH_mem sb
    have htri : |rawEntEstimate (clockStates n c) (entBiasStates (clockStates n c) β δ) sb -
        shannonEntropyBits p| ≤
        |rawEntEstimate (clockStates n c) (entBiasStates (clockStates n c) β δ) sb -
          (shannonEntropyBits p + b)| + |b| := by
      have hid : rawEntEstimate (clockStates n c) (entBiasStates (clockStates n c) β δ) sb -
          shannonEntropyBits p =
          (rawEntEstimate (clockStates n c) (entBiasStates (clockStates n c) β δ) sb -
            (shannonEntropyBits p + b)) + b := by ring
      rw [hid]
      exact abs_add_le _ _
    linarith
  · exact hσ.nonneg sb
  · exact le_rfl

theorem entEstEstimator_errProb_tendsto {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) (ε : ℝ) :
    Tendsto ((entEstEstimator hn hc hβ hδ).errProb p ε) atTop
      (𝓝 (by
        classical
        exact ∑ sb : Fin (entBiasStates (clockStates n c) β δ),
          if |clampedEntEstimate n (clockStates n c) (entBiasStates (clockStates n c) β δ) sb -
              shannonEntropyBits p| > ε then
            samaniegoStationary (entBiasStates (clockStates n c) β δ)
              (cleanBiasParam (clockStates n c) p) sb
          else 0)) := by
  classical
  rw [← entStationary_errProb_eq hn hc hβ hδ p ε]
  have herr_eq : (fun t : ℕ ↦ (entEstEstimator hn hc hβ hδ).errProb p ε t) =
      fun t : ℕ ↦ ∑ s : Fin (entTotalStates n c β δ),
        if |(entEstEstimator hn hc hβ hδ).estimate s - shannonEntropyBits p| > ε then
          ((entEstMachine hn hc hβ hδ).stateDist p t s).toReal
        else 0 := funext fun t ↦ by
    rw [(entEstEstimator hn hc hβ hδ).errProb_eq_sum_ite p ε t, entEstEstimator_machine]
  change Tendsto (fun t : ℕ ↦ (entEstEstimator hn hc hβ hδ).errProb p ε t) atTop _
  rw [herr_eq]
  refine tendsto_sum_univ fun s ↦ ?_
  by_cases hgt : |(entEstEstimator hn hc hβ hδ).estimate s - shannonEntropyBits p| > ε
  · simp only [hgt, ↓reduceIte]
    exact entEstMachine_stateDist_tendsto hn hc hβ hδ p s
  · simp only [hgt, ↓reduceIte]
    exact tendsto_const_nhds

theorem entEstEstimator_limsup_errProb_le {n : ℕ} {c β δ ε : ℝ} (hn : 2 ≤ n) (hc : 1 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (hε : (10 : ℝ) ^ (-5 : ℤ) + psiC c n + β ≤ ε)
    (p : PMF (Fin n)) :
    Filter.limsup (fun t : ℕ ↦ (entEstEstimator hn (by linarith : 0 < c) hβ hδ).errProb p ε t)
      Filter.atTop ≤ δ := by
  have hc0 : 0 < c := by linarith
  rw [(entEstEstimator_errProb_tendsto hn hc0 hβ hδ p ε).limsup_eq]
  exact entStationary_bias_errProb_le hn hc hβ hδ hε p

/-- Worst-case asymptotic `ε`-error probability of `entEstEstimator` (`lem:bias_mach2`,
`thm:upper_bound`): for `2 ≤ n`, `1 < c`, `0 < β`, `0 < δ`, and
`ε ≥ 10^{-5} + ψ_c(n) + β`, `(entEstEstimator hn (by linarith) hβ hδ).worstCaseErrProb ε ≤ δ`. -/
theorem entEstEstimator_worstCaseErrProb_le {n : ℕ} {c β δ ε : ℝ} (hn : 2 ≤ n) (hc : 1 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (hε : (10 : ℝ) ^ (-5 : ℤ) + psiC c n + β ≤ ε) :
    (entEstEstimator hn (by linarith : 0 < c) hβ hδ).worstCaseErrProb ε ≤ δ := by
  rw [EntropyEstimator.worstCaseErrProb_def]
  have _hne : Nonempty (PMF (Fin n)) := ⟨PMF.pure ⟨0, by omega⟩⟩
  exact ciSup_le fun p ↦ entEstEstimator_limsup_errProb_le hn hc hβ hδ hε p

end AsymptoticError

end Papers.arxiv_2406_06312

end
