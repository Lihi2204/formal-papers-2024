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

public import Papers.arxiv_2406_06312.MutualInfoLowerMachine

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact Mode-Wise Occupation Probabilities of the 3-Mode Reduction Machine

Computes the exact finite-time occupation laws of `threeModeJointMachine` (`alg` in Section 5.2,
`EntropyPaper.tex` lines 802–820) of Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`):

- **Alphabet product marginals**: `map_finProdFinEquiv_symm_toReal`, `sum_finProd_fst_toReal`,
  `sum_finProd_snd_toReal`, `sum_finProd_toReal`.
- **Stage exit & 3-mode entry laws**: `modeStageStepExit`, `modeStageStepExit_hasSum`,
  `threeModeEnterProb`.
- **Mode-wise occupation formulae**: `threeModeStateDist_mode1`, `threeModeStateDist_mode2`, and
  `threeModeStateDist_mode3`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Alphabet Product Marginals and One-Step 3-Mode Transitions -/

section AlphabetMarginalsAndSteps

private lemma pmf_map_fst_toReal {X Y : Type*} [Fintype Y]
    (p : PMF (X × Y)) (x : X) :
    (p.map Prod.fst x).toReal = ∑ y : Y, (p (x, y)).toReal := by
  classical
  let e : Y ↪ X × Y := ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hsum : (∑' z : X × Y, if x = z.1 then p z else 0) = ∑ y : Y, p (x, y) := by
    rw [tsum_eq_sum (s := Finset.univ.map e) (fun z hz ↦ by
      have hne : x ≠ z.1 := fun h ↦
        hz (Finset.mem_map.mpr ⟨z.2, Finset.mem_univ _, by
          change (x, z.2) = z; exact Prod.ext h rfl⟩)
      simp [hne]), Finset.sum_map]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change (if x = (x, y).1 then p (x, y) else 0) = p (x, y)
    simp
  rw [PMF.map_apply, hsum, ENNReal.toReal_sum (fun y _ ↦ PMF.apply_ne_top _ _)]

private lemma pmf_map_snd_toReal {X Y : Type*} [Fintype X]
    (p : PMF (X × Y)) (y : Y) :
    (p.map Prod.snd y).toReal = ∑ x : X, (p (x, y)).toReal := by
  classical
  let e : X ↪ X × Y := ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hsum : (∑' z : X × Y, if y = z.2 then p z else 0) = ∑ x : X, p (x, y) := by
    rw [tsum_eq_sum (s := Finset.univ.map e) (fun z hz ↦ by
      have hne : y ≠ z.2 := fun h ↦
        hz (Finset.mem_map.mpr ⟨z.1, Finset.mem_univ _, by
          change (z.1, y) = z; exact Prod.ext rfl h⟩)
      simp [hne]), Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (if y = (x, y).2 then p (x, y) else 0) = p (x, y)
    simp
  rw [PMF.map_apply, hsum, ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ _)]

lemma map_finProdFinEquiv_symm_toReal {n m : ℕ} (p_nm : PMF (Fin (n * m)))
    (x : Fin n) (y : Fin m) :
    ((p_nm.map finProdFinEquiv.symm) (x, y)).toReal =
      (p_nm (finProdFinEquiv (x, y))).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_eq_single (finProdFinEquiv (x, y))]
  · simp
  · intro k hk
    have hne : (x, y) ≠ finProdFinEquiv.symm k := fun h ↦
      hk (finProdFinEquiv.symm_apply_eq.mp h.symm)
    split_ifs with h
    · exact absurd h hne
    · rfl

lemma sum_finProd_fst_toReal {n m : ℕ} (p_nm : PMF (Fin (n * m))) (f : Fin n → ℝ) :
    ∑ k : Fin (n * m), (p_nm k).toReal * f (finProdFinEquiv.symm k).1 =
      ∑ x : Fin n, (((p_nm.map finProdFinEquiv.symm).map Prod.fst) x).toReal * f x := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (x : Fin n) (y : Fin m),
      (p_nm (finProdFinEquiv (x, y))).toReal *
          f (finProdFinEquiv.symm (finProdFinEquiv (x, y))).1 =
        ((p_nm.map finProdFinEquiv.symm) (x, y)).toReal * f x := fun x y ↦ by
    rw [Equiv.symm_apply_apply, map_finProdFinEquiv_symm_toReal]
  simp_rw [hterm, ← Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmf_map_fst_toReal]

lemma sum_finProd_snd_toReal {n m : ℕ} (p_nm : PMF (Fin (n * m))) (g : Fin m → ℝ) :
    ∑ k : Fin (n * m), (p_nm k).toReal * g (finProdFinEquiv.symm k).2 =
      ∑ y : Fin m, (((p_nm.map finProdFinEquiv.symm).map Prod.snd) y).toReal * g y := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hterm : ∀ (y : Fin m) (x : Fin n),
      (p_nm (finProdFinEquiv (x, y))).toReal *
          g (finProdFinEquiv.symm (finProdFinEquiv (x, y))).2 =
        ((p_nm.map finProdFinEquiv.symm) (x, y)).toReal * g y := fun y x ↦ by
    rw [Equiv.symm_apply_apply, map_finProdFinEquiv_symm_toReal]
  simp_rw [hterm, ← Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [pmf_map_snd_toReal]

lemma sum_finProd_toReal {n m : ℕ} (p_nm : PMF (Fin (n * m))) (h : Fin n × Fin m → ℝ) :
    ∑ k : Fin (n * m), (p_nm k).toReal * h (finProdFinEquiv.symm k) =
      ∑ xy : Fin n × Fin m, ((p_nm.map finProdFinEquiv.symm) xy).toReal * h xy := by
  rw [← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  rw [Equiv.symm_apply_apply, map_finProdFinEquiv_symm_toReal]

private lemma pmf_map_equiv_toReal {A B : Type*} (e : A ≃ B) (q : PMF A) (a : A) :
    ((q.map e) (e a)).toReal = (q a).toReal := by
  classical
  rw [PMF.map_apply, tsum_eq_single a (fun a' ha' ↦ by simp [e.injective.ne ha'.symm])]
  simp

private lemma threeMode_trans_inl_inl {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (st1 st1' :
      Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) :
    ∑ k : Fin (n * m), (p_nm k).toReal *
        (threeModeTuplePMF hn hm hδm estMI (Sum.inl st1) k (Sum.inl st1')).toReal =
      modeStageStayKernel hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst) st1 st1' := by
  classical
  have hterm : ∀ k : Fin (n * m),
      (threeModeTuplePMF hn hm hδm estMI (Sum.inl st1) k (Sum.inl st1')).toReal =
        (modeStageStepPMF hn hδm st1 (finProdFinEquiv.symm k).1 (Sum.inl st1')).toReal :=
    fun k ↦ by
      rw [threeModeTuplePMF_inl, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type,
        Fintype.sum_eq_single st1' (fun a ha ↦ by simp [ha.symm]),
        Finset.sum_eq_zero (fun _ _ ↦ by simp), add_zero]
      simp
  simp_rw [hterm]
  rw [sum_finProd_fst_toReal p_nm (fun x ↦ (modeStageStepPMF hn hδm st1 x (Sum.inl st1')).toReal),
    modeStageStayKernel_apply]

private lemma threeMode_trans_inl_inr_inl {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (st1 : Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m))
    (sb1' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (st2' : Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m)) :
    ∑ k : Fin (n * m), (p_nm k).toReal *
        (threeModeTuplePMF hn hm hδm estMI (Sum.inl st1) k
          (Sum.inr (Sum.inl (sb1', st2')))).toReal =
      if st2' = modeStageInit hm hδm then
        modeStageExitKernel hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst) st1 sb1'
      else 0 := by
  classical
  by_cases hinit : st2' = modeStageInit hm hδm
  · subst hinit
    have hterm : ∀ k : Fin (n * m),
        (threeModeTuplePMF hn hm hδm estMI (Sum.inl st1) k
          (Sum.inr (Sum.inl (sb1', modeStageInit hm hδm)))).toReal =
          (modeStageStepPMF hn hδm st1 (finProdFinEquiv.symm k).1 (Sum.inr sb1')).toReal :=
      fun k ↦ by
        rw [threeModeTuplePMF_inl, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add,
          Fintype.sum_eq_single sb1' (fun b hb ↦ by simp [hb.symm])]
        simp
    simp_rw [hterm]
    simp only [↓reduceIte]
    rw [sum_finProd_fst_toReal p_nm (fun x ↦ (modeStageStepPMF hn hδm st1 x (Sum.inr sb1')).toReal),
      modeStageExitKernel_apply]
  · simp only [hinit, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
    rw [threeModeTuplePMF_inl, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type,
      Finset.sum_eq_zero (fun _ _ ↦ by simp),
      Finset.sum_eq_zero (fun _ _ ↦ by simp [hinit]), add_zero, ENNReal.toReal_zero]

private lemma threeMode_trans_inl_inr_inr {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (st1 : Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m))
    (sb1' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2' : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) (s_mi' : Fin S_mi) :
    ∑ k : Fin (n * m), (p_nm k).toReal *
        (threeModeTuplePMF hn hm hδm estMI (Sum.inl st1) k
          (Sum.inr (Sum.inr (sb1', sb2', s_mi')))).toReal = 0 := by
  classical
  refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
  rw [threeModeTuplePMF_inl, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun _ _ ↦ by simp), Finset.sum_eq_zero (fun _ _ ↦ by simp),
    add_zero, ENNReal.toReal_zero]

private lemma threeMode_trans_inr_inl_inl {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (st2 : Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))
    (st1' :
      Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) :
    ∑ k : Fin (n * m), (p_nm k).toReal *
        (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl (sb1, st2))) k
          (Sum.inl st1')).toReal = 0 := by
  classical
  refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
  rw [threeModeTuplePMF_inr_inl, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun _ _ ↦ by simp), Finset.sum_eq_zero (fun _ _ ↦ by simp),
    add_zero, ENNReal.toReal_zero]

private lemma threeMode_trans_inr_inl_inr_inl {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {δ_m : ℝ} (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (sb1 sb1' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (st2 st2' :
      Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m)) :
    ∑ k : Fin (n * m), (p_nm k).toReal *
        (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl (sb1, st2))) k
          (Sum.inr (Sum.inl (sb1', st2')))).toReal =
      if sb1' = sb1 then
        modeStageStayKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd) st2 st2'
      else 0 := by
  classical
  by_cases hsb : sb1' = sb1
  · subst hsb
    have hterm : ∀ k : Fin (n * m),
        (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl (sb1', st2))) k
          (Sum.inr (Sum.inl (sb1', st2')))).toReal =
          (modeStageStepPMF hm hδm st2 (finProdFinEquiv.symm k).2 (Sum.inl st2')).toReal :=
      fun k ↦ by
        rw [threeModeTuplePMF_inr_inl, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type,
          Fintype.sum_eq_single st2' (fun a ha ↦ by simp [ha.symm]),
          Finset.sum_eq_zero (fun _ _ ↦ by simp), add_zero]
        simp
    simp_rw [hterm]
    simp only [↓reduceIte]
    rw [sum_finProd_snd_toReal p_nm (fun y ↦ (modeStageStepPMF hm hδm st2 y (Sum.inl st2')).toReal),
      modeStageStayKernel_apply]
  · simp only [hsb, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
    rw [threeModeTuplePMF_inr_inl, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type,
      Finset.sum_eq_zero (fun _ _ ↦ by simp [hsb]),
      Finset.sum_eq_zero (fun _ _ ↦ by simp), add_zero, ENNReal.toReal_zero]

private lemma threeMode_trans_inr_inl_inr_inr {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {δ_m : ℝ} (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (sb1 sb1' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (st2 : Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))
    (sb2' : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) (s_mi' : Fin S_mi) :
    ∑ k : Fin (n * m), (p_nm k).toReal *
        (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl (sb1, st2))) k
          (Sum.inr (Sum.inr (sb1', sb2', s_mi')))).toReal =
      if sb1' = sb1 ∧ s_mi' = estMI.machine.init then
        modeStageExitKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd) st2 sb2'
      else 0 := by
  classical
  by_cases hcond : sb1' = sb1 ∧ s_mi' = estMI.machine.init
  · rcases hcond with ⟨rfl, rfl⟩
    have hterm : ∀ k : Fin (n * m),
        (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl (sb1', st2))) k
          (Sum.inr (Sum.inr (sb1', sb2', estMI.machine.init)))).toReal =
          (modeStageStepPMF hm hδm st2 (finProdFinEquiv.symm k).2 (Sum.inr sb2')).toReal :=
      fun k ↦ by
        rw [threeModeTuplePMF_inr_inl, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add,
          Fintype.sum_eq_single sb2' (fun b hb ↦ by simp [hb.symm])]
        simp
    simp_rw [hterm]
    simp only [and_self, ↓reduceIte]
    rw [sum_finProd_snd_toReal p_nm (fun y ↦ (modeStageStepPMF hm hδm st2 y (Sum.inr sb2')).toReal),
      modeStageExitKernel_apply]
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
    rw [threeModeTuplePMF_inr_inl, PMF.map_apply, tsum_fintype, Fintype.sum_sum_type,
      Finset.sum_eq_zero (fun _ _ ↦ by simp),
      Finset.sum_eq_zero (fun b _ ↦ by
        have hne : ¬ (sb1' = sb1 ∧ sb2' = b ∧ s_mi' = estMI.machine.init) := fun h ↦
          hcond ⟨h.1, h.2.2⟩
        simp [hne]),
      add_zero, ENNReal.toReal_zero]

private lemma threeMode_trans_inr_inr_inl {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) (s_mi : Fin S_mi)
    (st1' :
      Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) :
    ∑ k : Fin (n * m), (p_nm k).toReal *
        (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inr (sb1, sb2, s_mi))) k
          (Sum.inl st1')).toReal = 0 := by
  classical
  refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
  rw [threeModeTuplePMF_inr_inr, PMF.map_apply, tsum_fintype,
    Finset.sum_eq_zero (fun _ _ ↦ by simp), ENNReal.toReal_zero]

private lemma threeMode_trans_inr_inr_inr_inl {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {δ_m : ℝ} (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (sb1 sb1' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) (s_mi : Fin S_mi)
    (st2' : Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m)) :
    ∑ k : Fin (n * m), (p_nm k).toReal *
        (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inr (sb1, sb2, s_mi))) k
          (Sum.inr (Sum.inl (sb1', st2')))).toReal = 0 := by
  classical
  refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
  rw [threeModeTuplePMF_inr_inr, PMF.map_apply, tsum_fintype,
    Finset.sum_eq_zero (fun _ _ ↦ by simp), ENNReal.toReal_zero]

private lemma threeMode_trans_inr_inr_inr_inr {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {δ_m : ℝ} (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (sb1 sb1' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 sb2' : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) (s_mi s_mi' : Fin S_mi) :
    ∑ k : Fin (n * m), (p_nm k).toReal *
        (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inr (sb1, sb2, s_mi))) k
          (Sum.inr (Sum.inr (sb1', sb2', s_mi')))).toReal =
      if sb1' = sb1 ∧ sb2' = sb2 then
        ∑ xy : Fin n × Fin m, ((p_nm.map finProdFinEquiv.symm) xy).toReal *
          (estMI.machine.transition s_mi xy s_mi').toReal
      else 0 := by
  classical
  by_cases hcond : sb1' = sb1 ∧ sb2' = sb2
  · rcases hcond with ⟨rfl, rfl⟩
    have hterm : ∀ k : Fin (n * m),
        (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inr (sb1', sb2', s_mi))) k
          (Sum.inr (Sum.inr (sb1', sb2', s_mi')))).toReal =
          (estMI.machine.transition s_mi (finProdFinEquiv.symm k) s_mi').toReal := fun k ↦ by
      rw [threeModeTuplePMF_inr_inr, PMF.map_apply, tsum_fintype,
        Fintype.sum_eq_single s_mi' (fun s hs ↦ by simp [hs.symm])]
      simp
    simp_rw [hterm]
    simp only [and_self, ↓reduceIte]
    exact sum_finProd_toReal p_nm (fun xy ↦ (estMI.machine.transition s_mi xy s_mi').toReal)
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ ?_
    rw [threeModeTuplePMF_inr_inr, PMF.map_apply, tsum_fintype,
      Finset.sum_eq_zero (fun s _ ↦ by
        have hne : ¬ (sb1' = sb1 ∧ sb2' = sb2 ∧ s_mi' = s) := fun h ↦ hcond ⟨h.1, h.2.1⟩
        simp [hne]),
      ENNReal.toReal_zero]

end AlphabetMarginalsAndSteps

/-! ### 2. Mode-Wise Occupation Probabilities -/

section OccupationFormulae

/-- Probability that a clock-stopped entropy stage starting at `modeStageInit` executes `k`
intra-stage steps and exits onto saved bias state `sb` on input step `k + 1`. -/
def modeStageStepExit {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n)) (k : ℕ)
    (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) : ℝ :=
  ∑ st, ((modeStageStayKernel hn hδ p) ^ k) (modeStageInit hn hδ) st *
    modeStageExitKernel hn hδ p st sb

lemma modeStageStepExit_def {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n)) (k : ℕ)
    (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    modeStageStepExit hn hδ p k sb =
      ∑ st, ((modeStageStayKernel hn hδ p) ^ k) (modeStageInit hn hδ) st *
        modeStageExitKernel hn hδ p st sb := by
  rfl

lemma modeStageStepExit_nonneg {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (k : ℕ) (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    0 ≤ modeStageStepExit hn hδ p k sb := by
  rw [modeStageStepExit_def]
  exact Finset.sum_nonneg fun st _ ↦
    mul_nonneg (Matrix.pow_apply_nonneg (modeStageStayKernel_nonneg hn hδ p) k _ st)
      (modeStageExitKernel_nonneg hn hδ p st sb)

theorem modeStageStepExit_hasSum {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    HasSum (fun k : ℕ ↦ modeStageStepExit hn hδ p k sb) (modeStageExitDist hn hδ p sb) := by
  rw [modeStageExitDist_def]
  simp_rw [modeStageStepExit_def]
  exact hasSum_sum fun st _ ↦ (modeStageMu_hasSum_pow hn hδ p st).mul_right _

/-- Probability of entering Mode 3 after `j` extra intra-stage steps (so at total time `j + 2`)
with saved marginal bias states `(sb1, sb2)`. -/
def threeModeEnterProb {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (pXY : PMF (Fin n × Fin m)) (j : ℕ)
    (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) : ℝ :=
  ∑ a ∈ Finset.range (j + 1),
    modeStageStepExit hn hδm (pXY.map Prod.fst) a sb1 *
      modeStageStepExit hm hδm (pXY.map Prod.snd) (j - a) sb2

lemma threeModeEnterProb_def {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (pXY : PMF (Fin n × Fin m)) (j : ℕ)
    (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) :
    threeModeEnterProb hn hm hδm pXY j sb1 sb2 =
      ∑ a ∈ Finset.range (j + 1),
        modeStageStepExit hn hδm (pXY.map Prod.fst) a sb1 *
          modeStageStepExit hm hδm (pXY.map Prod.snd) (j - a) sb2 := by
  rfl

lemma threeModeEnterProb_nonneg {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (pXY : PMF (Fin n × Fin m)) (j : ℕ)
    (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) :
    0 ≤ threeModeEnterProb hn hm hδm pXY j sb1 sb2 := by
  rw [threeModeEnterProb_def]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (modeStageStepExit_nonneg hn hδm _ a sb1)
      (modeStageStepExit_nonneg hm hδm _ (j - a) sb2)

private lemma stateDist_succ_toReal {S : ℕ} {α : Type*} [Fintype α]
    (M : FiniteStateMachine S α) (p : PMF α) (t : ℕ) (s' : Fin S) :
    ((M.stateDist p (t + 1)) s').toReal =
      ∑ s : Fin S, ((M.stateDist p t) s).toReal *
        ∑ x : α, (p x).toReal * ((M.transition s x) s').toReal := by
  rw [FiniteStateMachine.stateDist_succ, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (by
        rw [PMF.bind_apply, tsum_fintype]
        exact ENNReal.sum_ne_top.mpr fun x _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
  exact congrArg (((M.stateDist p t) s).toReal * ·)
    (Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul)

private lemma threeModeStateDist_succ_equiv {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (t : ℕ)
    (st' : (Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) ⊕
      ((Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))) ⊕
      (Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi))) :
    (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm (t + 1))
        (modeStateEquiv n m δ_m S_mi st')).toReal =
      ∑ st, (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
          (modeStateEquiv n m δ_m S_mi st)).toReal *
        ∑ k : Fin (n * m), (p_nm k).toReal *
          (threeModeTuplePMF hn hm hδm estMI st k st').toReal := by
  rw [stateDist_succ_toReal, ← (modeStateEquiv n m δ_m S_mi).sum_comp]
  refine Finset.sum_congr rfl fun st _ ↦ congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [threeModeJointMachine_transition, Equiv.symm_apply_apply, pmf_map_equiv_toReal]

theorem threeModeStateDist_mode1 {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (t : ℕ)
    (st1 : Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) :
    (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
        (modeStateEquiv n m δ_m S_mi (Sum.inl st1))).toReal =
      ((modeStageStayKernel hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst)) ^ t)
        (modeStageInit hn hδm) st1 := by
  induction t generalizing st1 with
  | zero =>
    rw [FiniteStateMachine.stateDist_zero, threeModeJointMachine_init, PMF.pure_apply,
      pow_zero, Matrix.one_apply]
    by_cases h : modeStageInit hn hδm = st1
    · subst h; simp
    · have hne : modeStateEquiv n m δ_m S_mi (Sum.inl st1) ≠
          modeStateEquiv n m δ_m S_mi (Sum.inl (modeStageInit hn hδm)) := fun heq ↦
        h (by simpa [eq_comm] using (modeStateEquiv n m δ_m S_mi).injective heq)
      simp [hne, h]
  | succ t ih =>
    rw [threeModeStateDist_succ_equiv, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h2 : ∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m)),
        (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
            (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl p)))).toReal *
          ∑ k : Fin (n * m), (p_nm k).toReal *
            (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl p)) k (Sum.inl st1)).toReal =
        0 := Finset.sum_eq_zero fun ⟨sb1, st2⟩ _ ↦ by
      rw [threeMode_trans_inr_inl_inl, mul_zero]
    have h3 : ∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi,
        (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
            (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr p)))).toReal *
          ∑ k : Fin (n * m), (p_nm k).toReal *
            (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inr p)) k (Sum.inl st1)).toReal =
        0 := Finset.sum_eq_zero fun ⟨sb1, sb2, s_mi⟩ _ ↦ by
      rw [threeMode_trans_inr_inr_inl, mul_zero]
    rw [h2, h3, add_zero, add_zero, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun st1₀ _ ↦ ?_
    rw [ih st1₀, threeMode_trans_inl_inl]

theorem threeModeStateDist_mode2 {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (t : ℕ) (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (st2 : Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m)) :
    (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
        (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl (sb1, st2))))).toReal =
      ∑ k ∈ Finset.range t,
        modeStageStepExit hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst) k sb1 *
          ((modeStageStayKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd)) ^
            (t - 1 - k)) (modeStageInit hm hδm) st2 := by
  induction t generalizing st2 with
  | zero =>
    rw [FiniteStateMachine.stateDist_zero, threeModeJointMachine_init, PMF.pure_apply,
      Finset.range_zero, Finset.sum_empty]
    have hne : modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl (sb1, st2))) ≠
        modeStateEquiv n m δ_m S_mi (Sum.inl (modeStageInit hn hδm)) := fun heq ↦ by
      have := (modeStateEquiv n m δ_m S_mi).injective heq
      cases this
    simp [hne]
  | succ t ih =>
    rw [threeModeStateDist_succ_equiv, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ st1, (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
          (modeStateEquiv n m δ_m S_mi (Sum.inl st1))).toReal *
          ∑ k : Fin (n * m), (p_nm k).toReal *
            (threeModeTuplePMF hn hm hδm estMI (Sum.inl st1) k
              (Sum.inr (Sum.inl (sb1, st2)))).toReal =
        modeStageStepExit hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst) t sb1 *
          ((modeStageStayKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd)) ^
            ((t + 1) - 1 - t)) (modeStageInit hm hδm) st2 := by
      simp_rw [threeModeStateDist_mode1, threeMode_trans_inl_inr_inl]
      have hsub0 : (t + 1) - 1 - t = 0 := by omega
      rw [hsub0, pow_zero, Matrix.one_apply]
      by_cases hst2 : st2 = modeStageInit hm hδm
      · subst hst2
        simp only [↓reduceIte, mul_one]
        rfl
      · simp [hst2, Ne.symm hst2]
    have h2 : ∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m)),
        (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
            (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl p)))).toReal *
          ∑ k : Fin (n * m), (p_nm k).toReal *
            (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl p)) k
              (Sum.inr (Sum.inl (sb1, st2)))).toReal =
        ∑ k ∈ Finset.range t,
          modeStageStepExit hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst) k sb1 *
            ((modeStageStayKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd)) ^
              ((t + 1) - 1 - k)) (modeStageInit hm hδm) st2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [threeMode_trans_inr_inl_inr_inl]
      rw [Fintype.sum_eq_single sb1 (fun sb1' hsb ↦ Finset.sum_eq_zero fun st2' _ ↦ by
        simp [hsb.symm])]
      simp only [↓reduceIte]
      simp_rw [ih]
      have hpull : ∀ st2',
          (∑ k ∈ Finset.range t,
            modeStageStepExit hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst) k sb1 *
              ((modeStageStayKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd)) ^
                (t - 1 - k)) (modeStageInit hm hδm) st2') *
            modeStageStayKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd) st2' st2 =
          ∑ k ∈ Finset.range t,
            modeStageStepExit hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst) k sb1 *
              (((modeStageStayKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd)) ^
                  (t - 1 - k)) (modeStageInit hm hδm) st2' *
                modeStageStayKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd) st2'
                  st2) := fun st2' ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      have hkt : k < t := Finset.mem_range.mp hk
      have hpow_eq : (t + 1) - 1 - k = (t - 1 - k) + 1 := by omega
      rw [hpow_eq, pow_succ, Matrix.mul_apply]
    have h3 : ∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi,
        (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
            (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr p)))).toReal *
          ∑ k : Fin (n * m), (p_nm k).toReal *
            (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inr p)) k
              (Sum.inr (Sum.inl (sb1, st2)))).toReal =
        0 := Finset.sum_eq_zero fun ⟨sb1', sb2, s_mi⟩ _ ↦ by
      rw [threeMode_trans_inr_inr_inr_inl, mul_zero]
    rw [h1, h2, h3, add_zero, Finset.sum_range_succ, add_comm]

theorem threeModeStateDist_mode3 {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) (p_nm : PMF (Fin (n * m)))
    (t : ℕ) (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) (s_mi : Fin S_mi) :
    (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm t)
        (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))))).toReal =
      ∑ j ∈ Finset.range (t - 1),
        threeModeEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j sb1 sb2 *
          ((estMI.machine.stateDist (p_nm.map finProdFinEquiv.symm) (t - 2 - j)) s_mi).toReal := by
  induction t generalizing s_mi with
  | zero =>
    rw [FiniteStateMachine.stateDist_zero, threeModeJointMachine_init, PMF.pure_apply,
      Nat.zero_sub, Finset.range_zero, Finset.sum_empty]
    have hne : modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1, sb2, s_mi))) ≠
        modeStateEquiv n m δ_m S_mi (Sum.inl (modeStageInit hn hδm)) := fun heq ↦ by
      have := (modeStateEquiv n m δ_m S_mi).injective heq
      cases this
    simp [hne]
  | succ t ih =>
    cases t with
    | zero =>
      rw [threeModeStateDist_succ_equiv, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ st1, (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm 0)
            (modeStateEquiv n m δ_m S_mi (Sum.inl st1))).toReal *
            ∑ k : Fin (n * m), (p_nm k).toReal *
              (threeModeTuplePMF hn hm hδm estMI (Sum.inl st1) k
                (Sum.inr (Sum.inr (sb1, sb2, s_mi)))).toReal = 0 :=
        Finset.sum_eq_zero fun st1 _ ↦ by rw [threeMode_trans_inl_inr_inr, mul_zero]
      have h2 : ∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
          (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m)),
          (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm 0)
              (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl p)))).toReal *
            ∑ k : Fin (n * m), (p_nm k).toReal *
              (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl p)) k
                (Sum.inr (Sum.inr (sb1, sb2, s_mi)))).toReal = 0 :=
        Finset.sum_eq_zero fun ⟨sb1', st2⟩ _ ↦ by
          rw [threeModeStateDist_mode2, Finset.range_zero, Finset.sum_empty, zero_mul]
      have h3 : ∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
          Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi,
          (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm 0)
              (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr p)))).toReal *
            ∑ k : Fin (n * m), (p_nm k).toReal *
              (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inr p)) k
                (Sum.inr (Sum.inr (sb1, sb2, s_mi)))).toReal = 0 :=
        Finset.sum_eq_zero fun ⟨sb1', sb2', s_mi'⟩ _ ↦ by
          have hne : modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr (sb1', sb2', s_mi'))) ≠
              modeStateEquiv n m δ_m S_mi (Sum.inl (modeStageInit hn hδm)) := fun heq ↦ by
            have := (modeStateEquiv n m δ_m S_mi).injective heq
            cases this
          rw [FiniteStateMachine.stateDist_zero, threeModeJointMachine_init, PMF.pure_apply]
          simp [hne]
      rw [h1, h2, h3, add_zero, add_zero]
      simp
    | succ u =>
      rw [threeModeStateDist_succ_equiv, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ st1, (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm (u + 1))
            (modeStateEquiv n m δ_m S_mi (Sum.inl st1))).toReal *
            ∑ k : Fin (n * m), (p_nm k).toReal *
              (threeModeTuplePMF hn hm hδm estMI (Sum.inl st1) k
                (Sum.inr (Sum.inr (sb1, sb2, s_mi)))).toReal = 0 :=
        Finset.sum_eq_zero fun st1 _ ↦ by rw [threeMode_trans_inl_inr_inr, mul_zero]
      have h2 : ∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
          (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m)),
          (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm (u + 1))
              (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inl p)))).toReal *
            ∑ k : Fin (n * m), (p_nm k).toReal *
              (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl p)) k
                (Sum.inr (Sum.inr (sb1, sb2, s_mi)))).toReal =
          threeModeEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) u sb1 sb2 *
            ((estMI.machine.stateDist (p_nm.map finProdFinEquiv.symm)
              ((u + 2) - 2 - u)) s_mi).toReal := by
        rw [Fintype.sum_prod_type]
        simp_rw [threeMode_trans_inr_inl_inr_inr]
        rw [Fintype.sum_eq_single sb1 (fun sb1' hsb ↦ Finset.sum_eq_zero fun st2 _ ↦ by
          simp [hsb.symm])]
        have hsub0 : (u + 2) - 2 - u = 0 := by omega
        rw [hsub0, FiniteStateMachine.stateDist_zero, PMF.pure_apply]
        by_cases hsmi : s_mi = estMI.machine.init
        · subst hsmi
          simp only [and_self, ↓reduceIte, ENNReal.toReal_one, mul_one]
          simp_rw [threeModeStateDist_mode2]
          have hpull : ∀ st2,
              (∑ k ∈ Finset.range (u + 1),
                modeStageStepExit hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst) k sb1 *
                  ((modeStageStayKernel hm hδm
                      ((p_nm.map finProdFinEquiv.symm).map Prod.snd)) ^ (u + 1 - 1 - k))
                    (modeStageInit hm hδm) st2) *
                modeStageExitKernel hm hδm ((p_nm.map finProdFinEquiv.symm).map Prod.snd) st2 sb2 =
              ∑ k ∈ Finset.range (u + 1),
                modeStageStepExit hn hδm ((p_nm.map finProdFinEquiv.symm).map Prod.fst) k sb1 *
                  (((modeStageStayKernel hm hδm
                        ((p_nm.map finProdFinEquiv.symm).map Prod.snd)) ^ (u - k))
                      (modeStageInit hm hδm) st2 *
                    modeStageExitKernel hm hδm
                      ((p_nm.map finProdFinEquiv.symm).map Prod.snd) st2 sb2) := fun st2 ↦ by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show u + 1 - 1 - k = u - k from by omega, mul_assoc]
          simp_rw [hpull]
          rw [Finset.sum_comm, threeModeEnterProb_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]; rfl
        · simp [hsmi]
      have h3 : ∑ p : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
          Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi,
          (((threeModeJointMachine hn hm hδm estMI).stateDist p_nm (u + 1))
              (modeStateEquiv n m δ_m S_mi (Sum.inr (Sum.inr p)))).toReal *
            ∑ k : Fin (n * m), (p_nm k).toReal *
              (threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inr p)) k
                (Sum.inr (Sum.inr (sb1, sb2, s_mi)))).toReal =
          ∑ j ∈ Finset.range u,
            threeModeEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j sb1 sb2 *
              ((estMI.machine.stateDist (p_nm.map finProdFinEquiv.symm)
                ((u + 2) - 2 - j)) s_mi).toReal := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, threeMode_trans_inr_inr_inr_inr]
        rw [Fintype.sum_eq_single sb1 (fun sb1' hsb ↦ Finset.sum_eq_zero fun sb2' _ ↦
          Finset.sum_eq_zero fun s_mi' _ ↦ by simp [hsb.symm]),
          Fintype.sum_eq_single sb2 (fun sb2' hsb ↦ Finset.sum_eq_zero fun s_mi' _ ↦ by
            simp [hsb.symm])]
        simp only [and_self, ↓reduceIte]
        simp_rw [ih]
        have hpull : ∀ s_mi',
            (∑ j ∈ Finset.range (u + 1 - 1),
              threeModeEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j sb1 sb2 *
                ((estMI.machine.stateDist (p_nm.map finProdFinEquiv.symm)
                  (u + 1 - 2 - j)) s_mi').toReal) *
              ∑ xy : Fin n × Fin m, ((p_nm.map finProdFinEquiv.symm) xy).toReal *
                (estMI.machine.transition s_mi' xy s_mi).toReal =
            ∑ j ∈ Finset.range u,
              threeModeEnterProb hn hm hδm (p_nm.map finProdFinEquiv.symm) j sb1 sb2 *
                (((estMI.machine.stateDist (p_nm.map finProdFinEquiv.symm)
                    (u - 1 - j)) s_mi').toReal *
                  ∑ xy : Fin n × Fin m, ((p_nm.map finProdFinEquiv.symm) xy).toReal *
                    (estMI.machine.transition s_mi' xy s_mi).toReal) := fun s_mi' ↦ by
          rw [show u + 1 - 1 = u from by omega, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show u + 1 - 2 - j = u - 1 - j from by omega, mul_assoc]
        simp_rw [hpull]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hju : j < u := Finset.mem_range.mp hj
        rw [← Finset.mul_sum, ← stateDist_succ_toReal,
          show (u - 1 - j) + 1 = (u + 2) - 2 - j by omega]
      rw [h1, h2, h3, zero_add, add_comm, show (u + 1 + 1) - 1 = u + 1 from by omega,
        Finset.sum_range_succ]

end OccupationFormulae

end Papers.arxiv_2406_06312

end
