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

public import Papers.arxiv_2406_06312.MutualInfoRenewal

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stationary Distribution and Positivity of `miEstMachine` (`alg:mut_est`)

Establishes strict positivity of the 3-counter non-saturation probability `miTruncProbLt` for all
`c > 0`, constructs the normalized intra-epoch distribution `miMuNorm` and composite stationary
distribution `miStationary`, and proves `miStationary_isProbDist` and
`miStationary_isStationaryMeasure`.

## Main declarations

- **Counter stay & non-saturation positivity**: `miNextCntPMF_self_ge_eighth`,
  `miEpochStayKernel_pow_pos_path`, `miTruncProbLt_pos_of_pos_c`,
  `miBiasParam_pos_and_lt_one_of_pos_c`.
- **Stationary distribution**: `miMuNorm`, `miMuNorm_nonneg`, `sum_miMuNorm_eq_one`,
  `miStationary`, `miStationary_isProbDist`, `miStationary_isStationaryMeasure`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Positive Non-Saturation Probability and Epoch Path Reachability -/

section PositivityAndPath

private lemma clampMorrisStep_self_ge_half {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    (c : Fin (2 * M)) : (1 / 2 : ℝ) ≤ (clampMorrisStep M c c).toReal := by
  rw [clampMorrisStep_def]
  dsimp only
  by_cases hc0 : c.val = 0
  · have hceq : c = ⟨0, by omega⟩ := Fin.ext hc0
    simp only [hc0, ↓reduceIte, ← hceq, PMF.pure_apply, ENNReal.toReal_one]
    norm_num
  · simp only [hc0, ↓reduceIte, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have h1 : (2 : ℝ) ^ (-(c.val : ℤ)) ≤ 1 / 2 :=
      (zpow_le_zpow_right₀ (by norm_num) (by omega : -(c.val : ℤ) ≤ -1)).trans_eq (by norm_num)
    have hne : c ≠ if hlt : c.val + 1 < 2 * M then ⟨c.val + 1, hlt⟩ else ⟨0, by omega⟩ := by
      split_ifs
      · exact Fin.ne_of_val_ne (by simp)
      · exact Fin.ne_of_val_ne (by simpa using hc0)
    simp only [↓reduceIte, Bool.false_eq_true, hne, zero_add]
    rw [bernoulliPMF_false_toReal]
    linarith

private lemma miCondCntStep_self_apply {M : ℕ} [NeZero M] {X Y : Type*}
    [DecidableEq X] [DecidableEq Y] (xy z : X × Y)
    (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :
    miCondCntStep M xy z k k =
      (if z.1 = xy.1 then clampMorrisStep M k.1 else PMF.pure k.1) k.1 *
      (if z.2 = xy.2 then clampMorrisStep M k.2.1 else PMF.pure k.2.1) k.2.1 *
      (if z = xy then clampMorrisStep M k.2.2 else PMF.pure k.2.2) k.2.2 := by
  rw [miCondCntStep_def, PMF.bind_apply, tsum_eq_single k.1]
  · rw [PMF.bind_apply, tsum_eq_single k.2.1]
    · rw [PMF.map_apply, tsum_eq_single k.2.2]
      · simp [mul_assoc]
      · intro c hc
        have hne : (k.1, k.2.1, k.2.2) ≠ (k.1, k.2.1, c) := fun h ↦ hc (congrArg (·.2.2) h).symm
        simp [hne]
    · intro b hb
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun c ↦ by
        have hne : (k.1, k.2.1, k.2.2) ≠ (k.1, b, c) := fun h ↦ hb (congrArg (·.2.1) h).symm
        simp [hne]), mul_zero]
  · intro a ha
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr (fun b ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun c ↦ by
        have hne : (k.1, k.2.1, k.2.2) ≠ (a, b, c) := fun h ↦ ha (congrArg Prod.fst h).symm
        simp [hne]), mul_zero]), mul_zero]

lemma miNextCntPMF_self_ge_eighth {n m M : ℕ} (hM : 2 ≤ M) (p : PMF (Fin n × Fin m))
    (xy : Fin n × Fin m) (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :
    (1 / 8 : ℝ) ≤ (miNextCntPMF hM p xy k k).toReal := by
  have _ : NeZero M := ⟨by omega⟩
  rw [miNextCntPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun z _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have hterm : ∀ z : Fin n × Fin m, (p z).toReal * (1 / 8 : ℝ) ≤
      (p z * miCondCntStep M xy z k k).toReal := fun z ↦ by
    rw [ENNReal.toReal_mul, miCondCntStep_self_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have ha : (1 / 2 : ℝ) ≤
        ((if z.1 = xy.1 then clampMorrisStep M k.1 else PMF.pure k.1) k.1).toReal := by
      split_ifs <;> [exact clampMorrisStep_self_ge_half hM k.1; (simp; norm_num)]
    have hb : (1 / 2 : ℝ) ≤
        ((if z.2 = xy.2 then clampMorrisStep M k.2.1 else PMF.pure k.2.1) k.2.1).toReal := by
      split_ifs <;> [exact clampMorrisStep_self_ge_half hM k.2.1; (simp; norm_num)]
    have hc : (1 / 2 : ℝ) ≤
        ((if z = xy then clampMorrisStep M k.2.2 else PMF.pure k.2.2) k.2.2).toReal := by
      split_ifs <;> [exact clampMorrisStep_self_ge_half hM k.2.2; (simp; norm_num)]
    have hbc : (1 / 4 : ℝ) ≤
        ((if z.2 = xy.2 then clampMorrisStep M k.2.1 else PMF.pure k.2.1) k.2.1).toReal *
        ((if z = xy then clampMorrisStep M k.2.2 else PMF.pure k.2.2) k.2.2).toReal := by
      nlinarith
    nlinarith
  calc (1 / 8 : ℝ) = ∑ z : Fin n × Fin m, (p z).toReal * (1 / 8 : ℝ) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun z _ ↦ hterm z

lemma exists_pos_pmf_prod {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (p : PMF (Fin n × Fin m)) :
    ∃ xy : Fin n × Fin m, 0 < (p xy).toReal := by
  let _ := And.intro hn hm
  by_contra hnone
  push Not at hnone
  have hz : ∑ xy : Fin n × Fin m, (p xy).toReal = 0 :=
    Finset.sum_eq_zero fun xy _ ↦ le_antisymm (hnone xy) ENNReal.toReal_nonneg
  linarith [PMF.sum_toReal_eq_one p]

lemma miEpochStayKernel_pow_pos_path {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m)) {xy : Fin n × Fin m} (hxy : 0 < (p xy).toReal)
    (h1lt : 1 < 2 * clockStates (n * m) c := by
      have := clockStates_ge_two (by nlinarith) hc; omega) :
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k < clockStates (n * m) c,
      0 < ((miEpochStayKernel hn hm hc p) ^ k) (miInitEpochU hn hm hc)
        (xy, ⟨k, hk⟩, (⟨1, h1lt⟩, ⟨1, h1lt⟩, ⟨1, h1lt⟩)) := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  have hQ_nn := miEpochStayKernel_nonneg hn hm hc p
  intro k hk1 hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_one, miEpochStayKernel_apply, miInitEpochU_def]
      dsimp only
      simp only [↓reduceIte]
      by_cases h2M : 2 < clockStates (n * m) c
      · have hne12 : (⟨1, hk⟩ : Fin (clockStates (n * m) c)) ≠ ⟨2, h2M⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp only [h2M, ↓reduceDIte, hne12, ↓reduceIte, add_zero]
        exact mul_pos (mul_pos hxy (by norm_num)) one_pos
      · simp only [h2M, ↓reduceDIte, add_zero]
        exact mul_pos (mul_pos hxy (by norm_num)) one_pos
    · have hkl : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hkM : k < clockStates (n * m) c := by omega
      have hprev := ih hkl hkM
      let mid : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
          (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
            Fin (2 * clockStates (n * m) c)) :=
        (xy, ⟨k, hkM⟩, (⟨1, h1lt⟩, ⟨1, h1lt⟩, ⟨1, h1lt⟩))
      have hstep : 0 < miEpochStayKernel hn hm hc p mid
          (xy, ⟨k + 1, hk⟩, (⟨1, h1lt⟩, ⟨1, h1lt⟩, ⟨1, h1lt⟩)) := by
        dsimp only [mid]
        rw [miEpochStayKernel_apply]
        simp only [hk0, ↓reduceIte, clkStayKernel_apply]
        have hne_clk : (⟨k + 1, hk⟩ : Fin (clockStates (n * m) c)) ≠ ⟨k, hkM⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp only [hne_clk, ↓reduceIte, hk, ↓reduceDIte, zero_add, one_mul]
        have hcnt := miNextCntPMF_self_ge_eighth hM2 p xy (⟨1, h1lt⟩, ⟨1, h1lt⟩, ⟨1, h1lt⟩)
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
        exact mul_pos (by linarith) hpow_pos
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun w _ ↦ mul_nonneg
          (Matrix.pow_apply_nonneg hQ_nn k (miInitEpochU hn hm hc) w) (hQ_nn w _))
        ⟨mid, Finset.mem_univ mid, mul_pos hprev hstep⟩

/-- For any `2 ≤ n`, `2 ≤ m`, `0 < c`, and `p : PMF (Fin n × Fin m)`, the 3-counter
non-saturation probability over one epoch is strictly positive (`0 < miTruncProbLt M p`). -/
theorem miTruncProbLt_pos_of_pos_c {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m)) : 0 < miTruncProbLt (clockStates (n * m) c) p := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  have h1lt : 1 < 2 * clockStates (n * m) c := by omega
  let cnt1 : Fin (2 * clockStates (n * m) c) := ⟨1, h1lt⟩
  obtain ⟨xy, hxy⟩ := exists_pos_pmf_prod hn hm p
  let u_top : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)) :=
    (xy, ⟨clockStates (n * m) c - 1, by omega⟩, (cnt1, cnt1, cnt1))
  have hpow_pos : 0 < ((miEpochStayKernel hn hm hc p) ^ (clockStates (n * m) c - 1))
      (miInitEpochU hn hm hc) u_top :=
    miEpochStayKernel_pow_pos_path hn hm hc p hxy h1lt (clockStates (n * m) c - 1)
      (by omega) (by omega)
  have hQ_nn := miEpochStayKernel_nonneg hn hm hc p
  have hmu_ge : ((miEpochStayKernel hn hm hc p) ^ (clockStates (n * m) c - 1))
      (miInitEpochU hn hm hc) u_top ≤ miEpochMu hn hm hc p u_top := by
    rw [← (miEpochMu_hasSum_pow hn hm hc p u_top).tsum_eq]
    exact (miEpochMu_hasSum_pow hn hm hc p u_top).summable.le_tsum (clockStates (n * m) c - 1)
      fun t _ ↦ Matrix.pow_apply_nonneg hQ_nn t (miInitEpochU hn hm hc) u_top
  have hmu_pos : 0 < miEpochMu hn hm hc p u_top := lt_of_lt_of_le hpow_pos hmu_ge
  have hexit_pos : 0 < miEpochExitKernel hn hm hc p (cnt1, cnt1, cnt1) u_top := by
    rw [miEpochExitKernel_apply]
    have hne0 : (clockStates (n * m) c - 1 : ℕ) ≠ 0 := by omega
    have hsum : (clockStates (n * m) c - 1) + 1 = clockStates (n * m) c := by omega
    dsimp only [u_top]
    simp only [hne0, ↓reduceIte, clkExitVec_def, hsum]
    have hcnt := miNextCntPMF_self_ge_eighth hM2 p xy (cnt1, cnt1, cnt1)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (-((clockStates (n * m) c - 1 : ℕ) : ℤ)) := by positivity
    exact mul_pos hpow (by linarith)
  have hinf_eq := sum_miEpochMu_mul_exit hn hm hc p
    (k := (cnt1, cnt1, cnt1)) (by dsimp [cnt1]; omega) (by dsimp [cnt1]; omega)
    (by dsimp [cnt1]; omega)
  have hinf_pos : 0 < (miInfEpochDist (clockStates (n * m) c) p (1, 1, 1)).toReal := by
    rw [← hinf_eq]
    exact Finset.sum_pos' (fun u _ ↦
      mul_nonneg (miEpochMu_nonneg hn hm hc p u)
        (miEpochExitKernel_nonneg hn hm hc p (cnt1, cnt1, cnt1) u))
      ⟨u_top, Finset.mem_univ u_top, mul_pos hmu_pos hexit_pos⟩
  rw [miTruncProbLt_def]
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      ENNReal.toReal_nonneg)
    ⟨1, Finset.mem_range.mpr (by omega), Finset.sum_pos'
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      ⟨1, Finset.mem_range.mpr (by omega), Finset.sum_pos'
        (fun _ _ ↦ ENNReal.toReal_nonneg) ⟨1, Finset.mem_range.mpr (by omega), hinf_pos⟩⟩⟩

/-- Mutual-information bias parameter `miBiasParam (clockStates (n * m) c) p` lies in `(0, 1)`
for all `2 ≤ n`, `2 ≤ m`, `0 < c`. -/
lemma miBiasParam_pos_and_lt_one_of_pos_c {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ}
    (hc : 0 < c) (p : PMF (Fin n × Fin m)) :
    0 < miBiasParam (clockStates (n * m) c) p ∧ miBiasParam (clockStates (n * m) c) p < 1 :=
  miBiasParam_pos_and_lt_one (clockStates_ge_two (by nlinarith) hc) p
    (miTruncProbLt_pos_of_pos_c hn hm hc p)

end PositivityAndPath

/-! ### 2. Normalized Intra-Epoch Measure and Composite Stationary Distribution -/

section StationaryDistribution

/-- Normalized intra-epoch visit distribution `μ_{MI}(u) / ∑ w, μ_{MI}(w)` on `U_{MI}`. -/
def miMuNorm {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) : ℝ :=
  miEpochMu hn hm hc p u / ∑ w, miEpochMu hn hm hc p w

lemma miMuNorm_def {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    miMuNorm hn hm hc p u = miEpochMu hn hm hc p u / ∑ w, miEpochMu hn hm hc p w := by
  rfl

lemma miMuNorm_nonneg {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    0 ≤ miMuNorm hn hm hc p u :=
  div_nonneg (miEpochMu_nonneg hn hm hc p u) (by linarith [sum_miEpochMu_ge_one hn hm hc p])

lemma sum_miMuNorm_eq_one {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n × Fin m)) :
    ∑ u, miMuNorm hn hm hc p u = 1 := by
  simp only [miMuNorm_def, ← Finset.sum_div]
  have hge := sum_miEpochMu_ge_one hn hm hc p
  exact div_self (by linarith)

/-- Stationary distribution of `(miEstMachine hn hm hc hβ hδ).transMatrix p` on
`Fin (miTotalStates n m c β δ)` factoring as `miMuNorm u * samaniegoStationary S_b θ sb`
under `miProdEquiv`. -/
def miStationary {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ} (hc : 0 < c)
    (_hβ : 0 < β) (_hδ : 0 < δ) (p : PMF (Fin n × Fin m))
    (s : Fin (miTotalStates n m c β δ)) : ℝ :=
  let t := (miProdEquiv n m c β δ).symm s
  miMuNorm hn hm hc p t.1 *
    samaniegoStationary (miBiasStates (clockStates (n * m) c) β δ)
      (miBiasParam (clockStates (n * m) c) p) t.2

lemma miStationary_def {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ} (hc : 0 < c)
    (_hβ : 0 < β) (_hδ : 0 < δ) (p : PMF (Fin n × Fin m))
    (s : Fin (miTotalStates n m c β δ)) :
    miStationary hn hm hc _hβ _hδ p s =
      let t := (miProdEquiv n m c β δ).symm s
      miMuNorm hn hm hc p t.1 *
        samaniegoStationary (miBiasStates (clockStates (n * m) c) β δ)
          (miBiasParam (clockStates (n * m) c) p) t.2 := by
  rfl

lemma miStationary_prodEquiv_apply {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ} (hc : 0 < c)
    (_hβ : 0 < β) (_hδ : 0 < δ) (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)))
    (sb : Fin (miBiasStates (clockStates (n * m) c) β δ)) :
    miStationary hn hm hc _hβ _hδ p (miProdEquiv n m c β δ (u, sb)) =
      miMuNorm hn hm hc p u *
        samaniegoStationary (miBiasStates (clockStates (n * m) c) β δ)
          (miBiasParam (clockStates (n * m) c) p) sb := by
  rw [miStationary_def]
  simp only [Equiv.symm_apply_apply]

theorem miStationary_isProbDist {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n × Fin m)) :
    IsProbDist (miStationary hn hm hc hβ hδ p) := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  have hSb2 : 2 ≤ miBiasStates (clockStates (n * m) c) β δ :=
    miBiasStates_ge_two (by omega : 1 ≤ clockStates (n * m) c) hβ hδ
  have ⟨hθ0, hθ1⟩ := miBiasParam_pos_and_lt_one_of_pos_c hn hm hc p
  have hσ := samaniegoStationary_isProbDist
    (by omega : 1 ≤ miBiasStates (clockStates (n * m) c) β δ) hθ0.le hθ1.le
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [miStationary_def]
    exact mul_nonneg (miMuNorm_nonneg hn hm hc p _) (hσ.nonneg _)
  · rw [← (miProdEquiv n m c β δ).sum_comp, Fintype.sum_prod_type]
    simp_rw [miStationary_prodEquiv_apply]
    have hinner : ∀ u, (∑ sb, miMuNorm hn hm hc p u *
        samaniegoStationary (miBiasStates (clockStates (n * m) c) β δ)
          (miBiasParam (clockStates (n * m) c) p) sb) = miMuNorm hn hm hc p u := fun u ↦ by
      rw [← Finset.mul_sum, hσ.sum_eq_one, mul_one]
    simp_rw [hinner, sum_miMuNorm_eq_one hn hm hc p]

theorem miStationary_isStationaryMeasure {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n × Fin m)) :
    IsStationaryMeasure ((miEstMachine hn hm hc hβ hδ).transMatrix p)
      (miStationary hn hm hc hβ hδ p) := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  let M := clockStates (n * m) c
  let S_b := miBiasStates M β δ
  have hSb2 : 2 ≤ S_b := miBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  let θ := miBiasParam M p
  let q := miTruncProbLt M p
  have ⟨hθ0, hθ1⟩ := miBiasParam_pos_and_lt_one_of_pos_c hn hm hc p
  let Z : ℝ := ∑ w, miEpochMu hn hm hc p w
  have hZ_pos : 0 < Z := by linarith [sum_miEpochMu_ge_one hn hm hc p]
  have hstat_ep := (isStationaryMeasure_iff _ _).mp
    (samaniegoStationary_isStationaryMeasure_epochBiasMatrix hSb2 q hθ0.le hθ1.le)
  rw [isStationaryMeasure_iff]
  ext s'
  obtain ⟨⟨u', sb'⟩, rfl⟩ := (miProdEquiv n m c β δ).surjective s'
  rw [Matrix.vecMul, dotProduct, ← (miProdEquiv n m c β δ).sum_comp, Fintype.sum_prod_type,
    miStationary_prodEquiv_apply]
  simp_rw [miStationary_prodEquiv_apply, miTransMatrix_prodEquiv_eq hn hm hc hβ hδ p]
  have hsplit : (∑ u, ∑ sb, (miMuNorm hn hm hc p u * samaniegoStationary S_b θ sb) *
      (miEpochStayKernel hn hm hc p u u' * (if sb = sb' then 1 else 0) +
        if u' = miInitEpochU hn hm hc then
          ∑ k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M),
            miEpochExitKernel hn hm hc p k u * miEpochBiasKernel M S_b k sb sb'
        else 0)) =
      (∑ u, miMuNorm hn hm hc p u * miEpochStayKernel hn hm hc p u u' *
        samaniegoStationary S_b θ sb') +
      (if u' = miInitEpochU hn hm hc then
        Z⁻¹ * (samaniegoStationary S_b θ ᵥ* epochBiasMatrix S_b q θ) sb' else 0) := by
    have hinner : ∀ u, (∑ sb : Fin S_b,
        (miMuNorm hn hm hc p u * samaniegoStationary S_b θ sb) *
        (miEpochStayKernel hn hm hc p u u' * (if sb = sb' then 1 else 0) +
          if u' = miInitEpochU hn hm hc then
            ∑ k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M),
              miEpochExitKernel hn hm hc p k u * miEpochBiasKernel M S_b k sb sb'
          else 0)) =
        miMuNorm hn hm hc p u * miEpochStayKernel hn hm hc p u u' *
          samaniegoStationary S_b θ sb' +
        (if u' = miInitEpochU hn hm hc then
          Z⁻¹ * ∑ sb : Fin S_b, samaniegoStationary S_b θ sb * (miEpochMu hn hm hc p u *
            ∑ k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M),
              miEpochExitKernel hn hm hc p k u * miEpochBiasKernel M S_b k sb sb')
        else 0) := fun u ↦ by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_eq_single sb' (fun sb hne ↦ by simp [hne])]
        simp only [↓reduceIte, mul_one]; ring
      · by_cases hu' : u' = miInitEpochU hn hm hc
        · simp only [hu', ↓reduceIte]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sb _ ↦ ?_
          rw [miMuNorm_def]; dsimp only [Z]; ring
        · simp [hu']
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    by_cases hu' : u' = miInitEpochU hn hm hc
    · simp only [hu', ↓reduceIte, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      refine Finset.sum_congr rfl fun sb _ ↦ ?_
      rw [sum_miExit_smul_bias_eq_epochBiasMatrix hn hm hc p S_b sb sb']
    · simp [hu']
  rw [hsplit]
  have hterm1 : (∑ u, miMuNorm hn hm hc p u * miEpochStayKernel hn hm hc p u u' *
      samaniegoStationary S_b θ sb') =
      Z⁻¹ * (miEpochMu hn hm hc p ᵥ* miEpochStayKernel hn hm hc p) u' *
        samaniegoStationary S_b θ sb' := by
    rw [Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [miMuNorm_def]; dsimp only [Z]; ring
  have hterm2 : (if u' = miInitEpochU hn hm hc then
      Z⁻¹ * (samaniegoStationary S_b θ ᵥ* epochBiasMatrix S_b q θ) sb' else 0) =
      Z⁻¹ * (if u' = miInitEpochU hn hm hc then 1 else 0) *
        samaniegoStationary S_b θ sb' := by
    rw [congrFun hstat_ep sb']
    split_ifs <;> ring
  rw [hterm1, hterm2]
  have hmu_eq := congrFun (miEpochMu_eq_single_add_vecMul hn hm hc p) u'
  simp only [Pi.add_apply, Pi.single_apply] at hmu_eq
  rw [miMuNorm_def]
  dsimp only [Z]
  calc Z⁻¹ * (miEpochMu hn hm hc p ᵥ* miEpochStayKernel hn hm hc p) u' *
          samaniegoStationary S_b θ sb' +
        Z⁻¹ * (if u' = miInitEpochU hn hm hc then 1 else 0) * samaniegoStationary S_b θ sb'
      = ((if u' = miInitEpochU hn hm hc then 1 else 0) +
          (miEpochMu hn hm hc p ᵥ* miEpochStayKernel hn hm hc p) u') / Z *
          samaniegoStationary S_b θ sb' := by ring
    _ = (miEpochMu hn hm hc p u' / Z) * samaniegoStationary S_b θ sb' := by rw [← hmu_eq]

end StationaryDistribution

end Papers.arxiv_2406_06312

end
