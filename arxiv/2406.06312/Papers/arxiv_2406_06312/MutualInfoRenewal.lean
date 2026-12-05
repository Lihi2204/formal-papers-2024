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

public import Papers.arxiv_2406_06312.MutualInfoRenewalPrep

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Epoch Renewal Identity for `miEstMachine` (`alg:mut_est`)

Formalization of the exact epoch exit distribution `sum_miEpochMu_mul_exit` and the renewal bias
identity `sum_miExit_smul_bias_eq_epochBiasMatrix` for the composite mutual information estimation
machine `miEstMachine` (`alg:mut_est`, `L786–790`).

## Main declarations

- `sum_miEpochMu_mul_exit`: exact epoch exit probability distribution on `Fin (2 * M)^3` under
  `miEpochMu`, matching `miInfEpochDist` on all non-saturated triples.
- `sum_miExit_smul_bias_eq_epochBiasMatrix`: renewal reduction
  `∑ u, μ_MI(u) * ∑ k, R_MI(k, u) * B_{MI,k} = epochBiasMatrix S_b q_MI θ_MI`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Exact Factorized Epoch Kernel Powers -/

section EpochKernelPowers

private lemma miEpochStayKernel_pow_u0_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ}
    (hc : 0 < c) [NeZero (clockStates (n * m) c)] (p : PMF (Fin n × Fin m)) (s : ℕ)
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    ((miEpochStayKernel hn hm hc p) ^ (s + 1)) (miInitEpochU hn hm hc) u =
      (p u.1).toReal *
        ((clkInitVec (clockStates (n * m) c) ᵥ*
          (clkStayKernel (clockStates (n * m) c)) ^ s) u.2.1) *
        (miWinTruncIter (clockStates (n * m) c) p u.1 s u.2.2).toReal := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  induction s generalizing u with
  | zero =>
    rw [pow_one, pow_zero, Matrix.vecMul_one, miEpochStayKernel_apply, miInitEpochU_def]
    dsimp only
    rw [miWinTruncIter_zero hM2, PMF.pure_apply, clkInitVec_def]
    simp only [↓reduceIte]
    by_cases hcnt : u.2.2 = (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
    · simp only [hcnt, ↓reduceIte, ENNReal.toReal_one, mul_one]
      by_cases hclk1 : u.2.1 = ⟨1, by omega⟩
      · simp [hclk1]
      · have hv1 : u.2.1.val ≠ 1 := fun h ↦ hclk1 (Fin.ext h)
        by_cases h2M : 2 < clockStates (n * m) c
        · by_cases hclk2 : u.2.1 = ⟨2, h2M⟩
          · simp [h2M, hclk2]
          · simp [hclk1, hv1, h2M, hclk2, show u.2.1.val ≠ 2 from fun h ↦ hclk2 (Fin.ext h)]
        · simp [hclk1, hv1, h2M]
    · simp [hcnt]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have hterm : ∀ w : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
          (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
            Fin (2 * clockStates (n * m) c)),
        ((p w.1).toReal * ((clkInitVec (clockStates (n * m) c) ᵥ*
          (clkStayKernel (clockStates (n * m) c)) ^ s) w.2.1) *
          (miWinTruncIter (clockStates (n * m) c) p w.1 s w.2.2).toReal) *
          miEpochStayKernel hn hm hc p w u =
        (if w.1 = u.1 then
          ((p u.1).toReal * (((clkInitVec (clockStates (n * m) c) ᵥ*
            (clkStayKernel (clockStates (n * m) c)) ^ s) w.2.1) *
            clkStayKernel (clockStates (n * m) c) w.2.1 u.2.1)) *
            ((miWinTruncIter (clockStates (n * m) c) p u.1 s w.2.2).toReal *
              (miNextCntPMF hM2 p u.1 w.2.2 u.2.2).toReal)
        else 0) := fun w ↦ by
      rw [miEpochStayKernel_apply]
      by_cases hw0 : w.2.1.val = 0
      · rw [clkInitVec_vecMul_clkStayKernel_pow' hM2 s w.2.1]
        simp only [hw0, ↓reduceIte, mul_zero, zero_mul, ite_self]
      · simp only [hw0, ↓reduceIte]
        by_cases hwx : w.1 = u.1
        · rw [hwx]; simp only [↓reduceIte, one_mul]; ring
        · simp [hwx, show u.1 ≠ w.1 from fun h ↦ hwx h.symm]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    have hcollapse : (∑ xy : Fin n × Fin m,
        ∑ ck : Fin (clockStates (n * m) c) ×
          (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
            Fin (2 * clockStates (n * m) c)),
          if xy = u.1 then
            ((p u.1).toReal * (((clkInitVec (clockStates (n * m) c) ᵥ*
              (clkStayKernel (clockStates (n * m) c)) ^ s) ck.1) *
              clkStayKernel (clockStates (n * m) c) ck.1 u.2.1)) *
              ((miWinTruncIter (clockStates (n * m) c) p u.1 s ck.2).toReal *
                (miNextCntPMF hM2 p u.1 ck.2 u.2.2).toReal)
          else 0) =
        (p u.1).toReal *
          (∑ c' : Fin (clockStates (n * m) c),
            (clkInitVec (clockStates (n * m) c) ᵥ*
              (clkStayKernel (clockStates (n * m) c)) ^ s) c' *
              clkStayKernel (clockStates (n * m) c) c' u.2.1) *
          (∑ k' : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
              Fin (2 * clockStates (n * m) c),
            (miWinTruncIter (clockStates (n * m) c) p u.1 s k').toReal *
              (miNextCntPMF hM2 p u.1 k' u.2.2).toReal) := by
      rw [Fintype.sum_eq_single u.1 (fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])]
      simp only [↓reduceIte]
      rw [Fintype.sum_prod_type]
      have hpull_c : ∀ c' : Fin (clockStates (n * m) c),
          (∑ k' : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
              Fin (2 * clockStates (n * m) c),
            ((p u.1).toReal * (((clkInitVec (clockStates (n * m) c) ᵥ*
              (clkStayKernel (clockStates (n * m) c)) ^ s) c') *
              clkStayKernel (clockStates (n * m) c) c' u.2.1)) *
              ((miWinTruncIter (clockStates (n * m) c) p u.1 s k').toReal *
                (miNextCntPMF hM2 p u.1 k' u.2.2).toReal)) =
          ((p u.1).toReal * (((clkInitVec (clockStates (n * m) c) ᵥ*
            (clkStayKernel (clockStates (n * m) c)) ^ s) c') *
            clkStayKernel (clockStates (n * m) c) c' u.2.1)) *
            (∑ k' : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
                Fin (2 * clockStates (n * m) c),
              (miWinTruncIter (clockStates (n * m) c) p u.1 s k').toReal *
                (miNextCntPMF hM2 p u.1 k' u.2.2).toReal) := fun c' ↦
        (Finset.mul_sum _ _ _).symm
      simp_rw [hpull_c, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hcollapse, ← miWinTruncIter_succ hM2 p u.1 s u.2.2]
    congr 1; congr 1
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    rfl

private lemma toReal_miInfEpochDist_eq_tsum {n m M : ℕ} (p : PMF (Fin n × Fin m))
    (k : ℕ × ℕ × ℕ) :
    (miInfEpochDist M p k).toReal =
      ∑' m_clk : ℕ, (clockTimeDist M m_clk).toReal * ∑ xy : Fin n × Fin m, (p xy).toReal *
        (miWinInfIter p xy (m_clk - 1) k).toReal := by
  have hts_enn : miInfEpochDist M p k =
      ∑' m_clk : ℕ, clockTimeDist M m_clk * ∑ xy : Fin n × Fin m, p xy *
        miWinInfIter p xy (m_clk - 1) k := by
    rw [miInfEpochDist_def, PMF.bind_apply, tsum_fintype]
    have hsplit : ∀ xy : Fin n × Fin m,
        p xy * ((clockTimeDist M).bind fun m_clk ↦ miWinInfIter p xy (m_clk - 1)) k =
          ∑' m_clk : ℕ, clockTimeDist M m_clk * (p xy * miWinInfIter p xy (m_clk - 1) k) :=
      fun xy ↦ by
        rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ ↦ by ring
    simp_rw [hsplit]
    have hcomm : (∑ xy : Fin n × Fin m, ∑' m_clk : ℕ, clockTimeDist M m_clk *
          (p xy * miWinInfIter p xy (m_clk - 1) k)) =
        ∑' m_clk : ℕ, ∑ xy : Fin n × Fin m, clockTimeDist M m_clk *
          (p xy * miWinInfIter p xy (m_clk - 1) k) := by
      clear hsplit
      induction (Finset.univ : Finset (Fin n × Fin m)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ih]
    rw [hcomm]
    exact tsum_congr fun m_clk ↦ by rw [← Finset.mul_sum]
  rw [hts_enn]
  have hne_top : ∀ m_clk : ℕ, clockTimeDist M m_clk * ∑ xy : Fin n × Fin m, p xy *
      miWinInfIter p xy (m_clk - 1) k ≠ ⊤ := fun m_clk ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ m_clk)
      (ENNReal.sum_ne_top.mpr fun xy _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p xy)
        (PMF.apply_ne_top _ k))
  rw [ENNReal.tsum_toReal_eq hne_top]
  refine tsum_congr fun m_clk ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun xy _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top p xy) (PMF.apply_ne_top _ k))]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

end EpochKernelPowers

/-! ### 2. Exact Epoch Exit Distribution and `epochBiasMatrix` Renewal Identity -/

section EpochExitAndBiasMatrix

/-- **Exact epoch exit distribution (`sum_miEpochMu_mul_exit`)**:
under the renewal measure `miEpochMu`, the total epoch exit probability at any non-saturated
triple `k : Fin (2 * M)^3` (`1 ≤ k.1.val ∧ 1 ≤ k.2.1.val ∧ 1 ≤ k.2.2.val`) equals
`(miInfEpochDist M p (k.1.val, k.2.1.val, k.2.2.val)).toReal`. -/
theorem sum_miEpochMu_mul_exit {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    {k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
      Fin (2 * clockStates (n * m) c)}
    (hk1 : 1 ≤ k.1.val) (hk2 : 1 ≤ k.2.1.val) (hk3 : 1 ≤ k.2.2.val) :
    ∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u =
      (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  have _hneM : NeZero (clockStates (n * m) c) := ⟨by omega⟩
  let Q := miEpochStayKernel hn hm hc p
  let u₀ := miInitEpochU hn hm hc
  have hhs_sum : HasSum (fun t : ℕ ↦ ∑ u, (Q ^ t) u₀ u * miEpochExitKernel hn hm hc p k u)
      (∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u) :=
    hasSum_sum fun u _ ↦ (miEpochMu_hasSum_pow hn hm hc p u).mul_right _
  have htrunc_eq : ∀ (s : ℕ) (xy : Fin n × Fin m),
      (miWinTruncIter (clockStates (n * m) c) p xy s k).toReal =
        (miWinInfIter p xy s (k.1.val, k.2.1.val, k.2.2.val)).toReal := fun s xy ↦ by
    rw [miWinTruncIter_def, PMF.map_apply,
      tsum_eq_single (k.1.val, k.2.1.val, k.2.2.val) (fun j hj ↦ by
        simp [show k ≠ clampTriple (clockStates (n * m) c) j from
          fun h ↦ hj ((clampTriple_eq_of_pos_lt k hk1 hk2 hk3).mp h.symm)])]
    simp [clampTriple_def, clampCnt_of_lt k.1.isLt, clampCnt_of_lt k.2.1.isLt,
      clampCnt_of_lt k.2.2.isLt]
  have hstep_t : ∀ t : ℕ,
      (∑ u, (Q ^ t) u₀ u * miEpochExitKernel hn hm hc p k u) =
      (clockTimeDist (clockStates (n * m) c) (t + 1)).toReal *
        ∑ xy : Fin n × Fin m, (p xy).toReal *
          (miWinInfIter p xy t (k.1.val, k.2.1.val, k.2.2.val)).toReal := by
    intro t
    rcases t with _ | s
    · rw [pow_zero]
      have h0 : (∑ u, (1 : Matrix _ _ ℝ) u₀ u * miEpochExitKernel hn hm hc p k u) =
          miEpochExitKernel hn hm hc p k u₀ := by
        rw [Fintype.sum_eq_single u₀ (fun u hu ↦ by simp [hu.symm])]
        simp
      rw [h0]
      dsimp only [u₀]
      rw [miEpochExitKernel_apply, miInitEpochU_def]
      dsimp only
      simp only [↓reduceIte]
      have hwin0 : ∀ xy : Fin n × Fin m,
          (miWinInfIter p xy 0 (k.1.val, k.2.1.val, k.2.2.val)).toReal =
            if k = (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩) then 1 else 0 := fun xy ↦ by
        rw [← htrunc_eq 0 xy, miWinTruncIter_zero hM2, PMF.pure_apply]
        by_cases h1 : k = (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩) <;> simp [h1]
      simp_rw [hwin0, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
      have hclk1 : (clockTimeDist (clockStates (n * m) c) 1).toReal =
          if 2 < clockStates (n * m) c then 0 else 1 / 2 := by
        by_cases h2M : 2 < clockStates (n * m) c
        · simp only [h2M, ↓reduceIte]
          rw [clockTimeDist_eq_zero_of_lt (by omega : 1 < clockStates (n * m) c - 1),
            ENNReal.toReal_zero]
        · have hMeq : clockStates (n * m) c = 2 := by omega
          simp only [h2M, ↓reduceIte]
          rw [hMeq, clockTimeDist_succ_toReal' (by omega : 1 ≤ 1) 0, inStageProb_def,
            Finset.sum_range_one, clockTimeDist_one, PMF.pure_apply]
          norm_num
      rw [hclk1]; split_ifs <;> ring
    · have hterm_u : ∀ u, (Q ^ (s + 1)) u₀ u * miEpochExitKernel hn hm hc p k u =
          (clkInitVec (clockStates (n * m) c) ᵥ*
            (clkStayKernel (clockStates (n * m) c)) ^ s) u.2.1 *
            clkExitVec (clockStates (n * m) c) u.2.1 *
            ((p u.1).toReal * ((miWinTruncIter (clockStates (n * m) c) p u.1 s u.2.2).toReal *
              (miNextCntPMF hM2 p u.1 u.2.2 k).toReal)) := fun u ↦ by
        dsimp [Q, u₀]
        rw [miEpochStayKernel_pow_u0_eq hn hm hc p s u, miEpochExitKernel_apply]
        by_cases hu0 : u.2.1.val = 0
        · rw [clkInitVec_vecMul_clkStayKernel_pow' hM2 s u.2.1]
          simp [hu0]
        · simp only [hu0, ↓reduceIte]; ring
      simp_rw [hterm_u]
      rw [Fintype.sum_prod_type]
      conv_lhs => arg 2; ext xy; rw [Fintype.sum_prod_type]
      have hpull_x : ∀ xy : Fin n × Fin m,
          (∑ c' : Fin (clockStates (n * m) c),
            ∑ j : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
              Fin (2 * clockStates (n * m) c),
              (clkInitVec (clockStates (n * m) c) ᵥ*
                (clkStayKernel (clockStates (n * m) c)) ^ s) c' *
                clkExitVec (clockStates (n * m) c) c' *
                ((p xy).toReal *
                  ((miWinTruncIter (clockStates (n * m) c) p xy s j).toReal *
                    (miNextCntPMF hM2 p xy j k).toReal))) =
          (∑ c' : Fin (clockStates (n * m) c),
            (clkInitVec (clockStates (n * m) c) ᵥ*
              (clkStayKernel (clockStates (n * m) c)) ^ s) c' *
              clkExitVec (clockStates (n * m) c) c') *
            ((p xy).toReal *
              ∑ j : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
                Fin (2 * clockStates (n * m) c),
                (miWinTruncIter (clockStates (n * m) c) p xy s j).toReal *
                  (miNextCntPMF hM2 p xy j k).toReal) :=
        fun xy ↦ by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hpull_x, ← Finset.mul_sum, clkAlive_exit_eq_clockTimeDist' hM2 s]
      congr 1
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [← miWinTruncIter_succ hM2 p xy s k, htrunc_eq (s + 1) xy]
  have hhs_shift : HasSum
      (fun m_clk : ℕ ↦ (clockTimeDist (clockStates (n * m) c) m_clk).toReal *
        ∑ xy : Fin n × Fin m, (p xy).toReal *
          (miWinInfIter p xy (m_clk - 1) (k.1.val, k.2.1.val, k.2.2.val)).toReal)
      (∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u) := by
    have h0 : (clockTimeDist (clockStates (n * m) c) 0).toReal *
        ∑ xy : Fin n × Fin m, (p xy).toReal *
          (miWinInfIter p xy (0 - 1) (k.1.val, k.2.1.val, k.2.2.val)).toReal = 0 := by
      rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < clockStates (n * m) c - 1),
        ENNReal.toReal_zero, zero_mul]
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, sub_zero]
    exact hhs_sum.congr_fun fun t ↦ (hstep_t t).symm
  rw [← hhs_shift.tsum_eq, toReal_miInfEpochDist_eq_tsum p (k.1.val, k.2.1.val, k.2.2.val)]

private lemma samaniegoMatrix_affine' {S_b : ℕ} (p : ℝ) (sb sb' : Fin S_b) :
    samaniegoMatrix S_b p sb sb' =
      (1 - p) * samaniegoMatrix S_b 0 sb sb' + p * samaniegoMatrix S_b 1 sb sb' := by
  rw [samaniegoMatrix_apply, samaniegoMatrix_apply, samaniegoMatrix_apply]
  split_ifs <;> ring

/-- Exact renewal identity connecting `miEstMachine`'s epoch exit-bias kernel to
`epochBiasMatrix S_b q_MI θ_MI` (`L788–790`). -/
theorem sum_miExit_smul_bias_eq_epochBiasMatrix {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ}
    (hc : 0 < c) (p : PMF (Fin n × Fin m)) (S_b : ℕ) (sb sb' : Fin S_b) :
    ∑ u, miEpochMu hn hm hc p u *
        ∑ k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
          Fin (2 * clockStates (n * m) c),
          miEpochExitKernel hn hm hc p k u *
            miEpochBiasKernel (clockStates (n * m) c) S_b k sb sb' =
      epochBiasMatrix S_b (miTruncProbLt (clockStates (n * m) c) p)
        (miBiasParam (clockStates (n * m) c) p) sb sb' := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  let q := miTruncProbLt (clockStates (n * m) c) p
  let θ := miBiasParam (clockStates (n * m) c) p
  have hswap : (∑ u, miEpochMu hn hm hc p u * ∑ k,
      miEpochExitKernel hn hm hc p k u *
        miEpochBiasKernel (clockStates (n * m) c) S_b k sb sb') =
      ∑ k, (∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u) *
        miEpochBiasKernel (clockStates (n * m) c) S_b k sb sb' := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hswap]
  let nonSat : Finset (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
      Fin (2 * clockStates (n * m) c)) :=
    Finset.univ.filter fun k ↦ 1 ≤ k.1.val ∧ 1 ≤ k.2.1.val ∧ 1 ≤ k.2.2.val
  rw [← Finset.sum_add_sum_compl nonSat]
  have hbij : ∀ f : ℕ × ℕ × ℕ → ℝ,
      (∀ t : ℕ × ℕ × ℕ, (t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0) → f t = 0) →
      (∑ k ∈ nonSat, f (k.1.val, k.2.1.val, k.2.2.val)) =
        ∑ kx ∈ Finset.range (2 * clockStates (n * m) c),
          ∑ ky ∈ Finset.range (2 * clockStates (n * m) c),
            ∑ kxy ∈ Finset.range (2 * clockStates (n * m) c), f (kx, ky, kxy) := by
    intro f hf0
    let rg := Finset.range (2 * clockStates (n * m) c)
    let cube : Finset (ℕ × ℕ × ℕ) := rg.product (rg.product rg)
    have hcube : (∑ kx ∈ rg, ∑ ky ∈ rg, ∑ kxy ∈ rg, f (kx, ky, kxy)) = ∑ t ∈ cube, f t := by
      simp only [cube, Finset.product_eq_sprod, Finset.sum_product]
    rw [hcube]
    let posCube : Finset (ℕ × ℕ × ℕ) := cube.filter fun t ↦ 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2
    have hpos_eq : ∑ t ∈ posCube, f t = ∑ t ∈ cube, f t := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_
      simp only [posCube, Finset.mem_filter, not_and] at hnot
      refine hf0 t ?_
      by_contra hnone; push Not at hnone
      exact (hnot ht (Nat.one_le_iff_ne_zero.mpr hnone.1)
        (Nat.one_le_iff_ne_zero.mpr hnone.2.1)) (Nat.one_le_iff_ne_zero.mpr hnone.2.2)
    rw [← hpos_eq]
    refine Finset.sum_bij (fun k _ ↦ (k.1.val, k.2.1.val, k.2.2.val)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [nonSat, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [posCube, cube, rg, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      exact ⟨⟨k.1.isLt, k.2.1.isLt, k.2.2.isLt⟩, hk⟩
    · intro k₁ _ k₂ _ heq
      have h1 : k₁.1 = k₂.1 := Fin.ext (congrArg Prod.fst heq)
      have h2 : k₁.2.1 = k₂.2.1 := Fin.ext (congrArg (fun t ↦ t.2.1) heq)
      have h3 : k₁.2.2 = k₂.2.2 := Fin.ext (congrArg (fun t ↦ t.2.2) heq)
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro t ht
      simp only [posCube, cube, rg, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at ht
      refine ⟨(⟨t.1, ht.1.1⟩, ⟨t.2.1, ht.1.2.1⟩, ⟨t.2.2, ht.1.2.2⟩), ?_, rfl⟩
      simp only [nonSat, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht.2
    · intro _ _; rfl
  have hnonSat_exit : ∀ k ∈ nonSat,
      ∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u =
        (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal :=
    fun k hk ↦ by
      simp only [nonSat, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact sum_miEpochMu_mul_exit hn hm hc p hk.1 hk.2.1 hk.2.2
  have hsum_nonSat_q : (∑ k ∈ nonSat,
      ∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u) = q := by
    rw [Finset.sum_congr rfl hnonSat_exit, hbij (fun t ↦
      (miInfEpochDist (clockStates (n * m) c) p t).toReal)
      (fun t ht ↦ by rw [miInfEpochDist_zero_coord hM2 p ht, ENNReal.toReal_zero])]
    dsimp only [q]
    rw [miTruncProbLt_def]
  have hcompl_eq : (∑ k ∈ nonSatᶜ, (∑ u, miEpochMu hn hm hc p u *
      miEpochExitKernel hn hm hc p k u) *
        miEpochBiasKernel (clockStates (n * m) c) S_b k sb sb') =
      if sb = sb' then 1 - q else 0 := by
    have hterm : ∀ k ∈ nonSatᶜ,
        (∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u) *
          miEpochBiasKernel (clockStates (n * m) c) S_b k sb sb' =
        (∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u) *
          if sb = sb' then (1 : ℝ) else 0 := fun k hk ↦ by
      simp only [nonSat, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and, not_le, Nat.lt_one_iff] at hk
      have hsat : k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0 := by
        by_contra hnone; push Not at hnone
        exact absurd (hk (Nat.one_le_iff_ne_zero.mpr hnone.1)
          (Nat.one_le_iff_ne_zero.mpr hnone.2.1)) hnone.2.2
      rw [miEpochBiasKernel_def]; simp [hsat, Matrix.one_apply]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have htot : ∑ k, ∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u = 1 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      exact sum_miEpochMu_mul_sum_exit_eq_one hn hm hc p
    rw [← Finset.sum_add_sum_compl nonSat, hsum_nonSat_q] at htot
    have hcomp_val : ∑ k ∈ nonSatᶜ,
        ∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u = 1 - q := by linarith
    rw [hcomp_val]; split_ifs <;> ring
  have hnonSat_term : ∀ k ∈ nonSat,
      (∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u) *
        miEpochBiasKernel (clockStates (n * m) c) S_b k sb sb' =
      (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal *
        ((1 - miCounterBiasTheta (clockStates (n * m) c) k) * samaniegoMatrix S_b 0 sb sb' +
          miCounterBiasTheta (clockStates (n * m) c) k * samaniegoMatrix S_b 1 sb sb') :=
    fun k hk ↦ by
      rw [hnonSat_exit k hk]
      simp only [nonSat, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hnot : ¬ (k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0) := by omega
      rw [miEpochBiasKernel_def]
      simp only [hnot, ↓reduceIte]
      rw [samaniegoMatrix_affine']
  have hsum_nonSat_split :
      (∑ k ∈ nonSat, (∑ u, miEpochMu hn hm hc p u * miEpochExitKernel hn hm hc p k u) *
        miEpochBiasKernel (clockStates (n * m) c) S_b k sb sb') =
      (∑ k ∈ nonSat,
        (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal *
        (1 - miCounterBiasTheta (clockStates (n * m) c) k)) * samaniegoMatrix S_b 0 sb sb' +
      (∑ k ∈ nonSat,
        (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal *
        miCounterBiasTheta (clockStates (n * m) c) k) * samaniegoMatrix S_b 1 sb sb' := by
    rw [Finset.sum_congr rfl hnonSat_term]
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  have htheta_sum :
      (∑ k ∈ nonSat,
        (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal *
        miCounterBiasTheta (clockStates (n * m) c) k) = q * θ := by
    have hrew : ∀ t : ℕ × ℕ × ℕ,
        (miInfEpochDist (clockStates (n * m) c) p t).toReal *
          ((4 * (clockStates (n * m) c : ℝ) - ((t.1 : ℝ) + (t.2.1 : ℝ) - (t.2.2 : ℝ))) /
            (6 * (clockStates (n * m) c : ℝ))) =
        (2 / 3 : ℝ) * (miInfEpochDist (clockStates (n * m) c) p t).toReal -
          ((t.1 : ℝ) + (t.2.1 : ℝ) - (t.2.2 : ℝ)) *
            (miInfEpochDist (clockStates (n * m) c) p t).toReal /
            (6 * (clockStates (n * m) c : ℝ)) := fun t ↦ by
      have hM0 : (clockStates (n * m) c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hM0]; ring
    have hnonSat_rew : ∑ k ∈ nonSat,
        (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal *
          miCounterBiasTheta (clockStates (n * m) c) k =
        ∑ kx ∈ Finset.range (2 * clockStates (n * m) c),
          ∑ ky ∈ Finset.range (2 * clockStates (n * m) c),
            ∑ kxy ∈ Finset.range (2 * clockStates (n * m) c),
              (miInfEpochDist (clockStates (n * m) c) p (kx, ky, kxy)).toReal *
                ((4 * (clockStates (n * m) c : ℝ) - ((kx : ℝ) + (ky : ℝ) - (kxy : ℝ))) /
                  (6 * (clockStates (n * m) c : ℝ))) := by
      calc _ = ∑ k ∈ nonSat,
              (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal *
              ((4 * (clockStates (n * m) c : ℝ) -
                ((k.1.val : ℝ) + (k.2.1.val : ℝ) - (k.2.2.val : ℝ))) /
                (6 * (clockStates (n * m) c : ℝ))) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [miCounterBiasTheta_def]
        _ = _ := hbij (fun t ↦ (miInfEpochDist (clockStates (n * m) c) p t).toReal *
              ((4 * (clockStates (n * m) c : ℝ) - ((t.1 : ℝ) + (t.2.1 : ℝ) - (t.2.2 : ℝ))) /
                (6 * (clockStates (n * m) c : ℝ))))
              (fun t ht ↦ by
                rw [miInfEpochDist_zero_coord hM2 p ht, ENNReal.toReal_zero, zero_mul])
    rw [hnonSat_rew]
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← miTruncProbLt_def]
    by_cases hq0 : q = 0
    · have hq0' : miTruncProbLt (clockStates (n * m) c) p = 0 := hq0
      have hterm0 : ∀ kx ∈ Finset.range (2 * clockStates (n * m) c),
          ∀ ky ∈ Finset.range (2 * clockStates (n * m) c),
          ∀ kxy ∈ Finset.range (2 * clockStates (n * m) c),
          (miInfEpochDist (clockStates (n * m) c) p (kx, ky, kxy)).toReal = 0 := by
        rw [miTruncProbLt_def] at hq0'
        intro kx hkx ky hky kxy hkxy
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).mp hq0' kx hkx
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).mp h1 ky hky
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp h2 kxy hkxy
      have hzero : (∑ kx ∈ Finset.range (2 * clockStates (n * m) c),
          ∑ ky ∈ Finset.range (2 * clockStates (n * m) c),
            ∑ kxy ∈ Finset.range (2 * clockStates (n * m) c),
              ((kx : ℝ) + (ky : ℝ) - (kxy : ℝ)) *
                (miInfEpochDist (clockStates (n * m) c) p (kx, ky, kxy)).toReal) = 0 :=
        Finset.sum_eq_zero fun kx hkx ↦ Finset.sum_eq_zero fun ky hky ↦
          Finset.sum_eq_zero fun kxy hkxy ↦ by rw [hterm0 kx hkx ky hky kxy hkxy, mul_zero]
      rw [hzero, zero_div, sub_zero, hq0', hq0, mul_zero, zero_mul]
    · dsimp only [q, θ]
      rw [miBiasParam_def, miTruncDiffExpect_def]
      dsimp only [q] at hq0
      field_simp [hq0]
  have h1mtheta_sum :
      (∑ k ∈ nonSat,
        (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal *
        (1 - miCounterBiasTheta (clockStates (n * m) c) k)) = q * (1 - θ) := by
    have hq_nonSat : (∑ k ∈ nonSat,
        (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal) = q :=
      by rw [← hsum_nonSat_q]; exact Finset.sum_congr rfl fun k hk ↦ (hnonSat_exit k hk).symm
    have hrew : ∀ k ∈ nonSat,
        (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal *
        (1 - miCounterBiasTheta (clockStates (n * m) c) k) =
        (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal -
          (miInfEpochDist (clockStates (n * m) c) p (k.1.val, k.2.1.val, k.2.2.val)).toReal *
            miCounterBiasTheta (clockStates (n * m) c) k := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, hq_nonSat, htheta_sum]
    ring
  rw [hsum_nonSat_split, hcompl_eq, h1mtheta_sum, htheta_sum, epochBiasMatrix_apply,
    samaniegoMatrix_affine' θ sb sb']
  ring

end EpochExitAndBiasMatrix

end Papers.arxiv_2406_06312

end
