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

public import Papers.arxiv_2406_06312.MutualInfoModeClock

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Clock-Stopped Entropy Stage Transition Kernel and Substochastic Perron Root

Transition law and intra-stage substochastic kernel for the single-mode entropy estimation stage
used in Modes 1 and 2 of the 3-mode lower bound reduction in Section 5.2 (`L796–831`) of Tomer
Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`):

- **Stage transition (`modeStageStepPMF`)**: couples `entEstMachine` at `c = 2`, `β = 1 / 600`,
  `δ` with the Morris run-clock `stageClkStep` ticked upon each completed epoch, producing a
  substochastic stay kernel `modeStageStayKernel` and an exit kernel `modeStageExitKernel` onto
  saved bias-register states `Fin (entBiasStates (clockStates n 2) (1 / 600) δ)`.
- **Block factorization & Perron root**: `modeStageStayKernel_prodEquiv_eq`,
  `modeStageExitKernel_prodEquiv_eq`, and `perronRoot_modeStageStayKernel_lt_one`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Stage Transition Kernel and Intra-Stage Block Decomposition -/

section StageKernel

/-- Initial state `(0, entEstMachine.init)` of a clock-stopped entropy estimation stage. -/
def modeStageInit {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ) :=
  let M_r := modeRunClockStates n 2 (1 / 600) δ
  have hMr3 : 3 ≤ M_r := three_le_modeRunClockStates n 2 (1 / 600) δ
  (⟨0, by omega⟩, (entEstMachine hn (by norm_num) (by norm_num) hδ).init)

lemma modeStageInit_def {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    modeStageInit hn hδ =
      (⟨0, by have := three_le_modeRunClockStates n 2 (1 / 600) δ; omega⟩,
        (entEstMachine hn (by norm_num) (by norm_num) hδ).init) := by
  rfl

/-- One input step of the clock-stopped entropy stage (`Sum.inl` stays in the stage; `Sum.inr sb'`
exits the stage and records the bias-machine state `sb'`). -/
def modeStageStepPMF {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (st : Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ))
    (x_in : Fin n) :
    PMF ((Fin (modeRunClockStates n 2 (1 / 600) δ) ×
        Fin (entTotalStates n 2 (1 / 600) δ)) ⊕
      Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :=
  ((entEstMachine hn (by norm_num) (by norm_num) hδ).transition st.2 x_in).bind fun s' ↦
    if ((entProdEquiv n 2 (1 / 600) δ).symm s').1 = entInitEpochU hn (by norm_num) then
      (stageClkStep (modeRunClockStates n 2 (1 / 600) δ)
        (le_trans (by decide) (three_le_modeRunClockStates n 2 (1 / 600) δ)) st.1).map
        (Option.elim · (Sum.inr ((entProdEquiv n 2 (1 / 600) δ).symm s').2)
          fun r' ↦ Sum.inl (r', s'))
    else
      PMF.pure (Sum.inl (st.1, s'))

lemma modeStageStepPMF_def {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (st : Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ))
    (x_in : Fin n) :
    modeStageStepPMF hn hδ st x_in =
      ((entEstMachine hn (by norm_num) (by norm_num) hδ).transition st.2 x_in).bind fun s' ↦
        if ((entProdEquiv n 2 (1 / 600) δ).symm s').1 = entInitEpochU hn (by norm_num) then
          (stageClkStep (modeRunClockStates n 2 (1 / 600) δ)
            (le_trans (by decide) (three_le_modeRunClockStates n 2 (1 / 600) δ)) st.1).map
            (Option.elim · (Sum.inr ((entProdEquiv n 2 (1 / 600) δ).symm s').2)
              fun r' ↦ Sum.inl (r', s'))
        else
          PMF.pure (Sum.inl (st.1, s')) := by
  rfl

/-- Substochastic intra-stage transition kernel `Q_stage` induced by `p : PMF (Fin n)`. -/
def modeStageStayKernel {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n)) :
    Matrix (Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ))
      (Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ)) ℝ :=
  Matrix.of fun st st' ↦
    ∑ x : Fin n, (p x).toReal * (modeStageStepPMF hn hδ st x (Sum.inl st')).toReal

lemma modeStageStayKernel_apply {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (st st' :
      Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ)) :
    modeStageStayKernel hn hδ p st st' =
      ∑ x : Fin n, (p x).toReal * (modeStageStepPMF hn hδ st x (Sum.inl st')).toReal := by
  rfl

/-- Stage-exit transition kernel `R_stage` to saved bias states induced by `p : PMF (Fin n)`. -/
def modeStageExitKernel {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n)) :
    Matrix (Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ))
      (Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) ℝ :=
  Matrix.of fun st sb' ↦
    ∑ x : Fin n, (p x).toReal * (modeStageStepPMF hn hδ st x (Sum.inr sb')).toReal

lemma modeStageExitKernel_apply {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (st : Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ))
    (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    modeStageExitKernel hn hδ p st sb' =
      ∑ x : Fin n, (p x).toReal * (modeStageStepPMF hn hδ st x (Sum.inr sb')).toReal := by
  rfl

lemma modeStageStayKernel_nonneg {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (st st' :
      Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ)) :
    0 ≤ modeStageStayKernel hn hδ p st st' := by
  rw [modeStageStayKernel_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma modeStageExitKernel_nonneg {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (st : Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ))
    (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    0 ≤ modeStageExitKernel hn hδ p st sb' := by
  rw [modeStageExitKernel_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma modeStageStayKernel_row_add_exit {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (p : PMF (Fin n))
    (st : Fin (modeRunClockStates n 2 (1 / 600) δ) × Fin (entTotalStates n 2 (1 / 600) δ)) :
    (∑ st', modeStageStayKernel hn hδ p st st') +
      (∑ sb', modeStageExitKernel hn hδ p st sb') = 1 := by
  simp_rw [modeStageStayKernel_apply, modeStageExitKernel_apply]
  rw [Finset.sum_comm, show (∑ sb', ∑ x : Fin n, (p x).toReal *
      (modeStageStepPMF hn hδ st x (Sum.inr sb')).toReal) =
      ∑ x : Fin n, ∑ sb', (p x).toReal *
        (modeStageStepPMF hn hδ st x (Sum.inr sb')).toReal from Finset.sum_comm,
    ← Finset.sum_add_distrib]
  calc ∑ x : Fin n,
        ((∑ st', (p x).toReal * (modeStageStepPMF hn hδ st x (Sum.inl st')).toReal) +
          ∑ sb', (p x).toReal * (modeStageStepPMF hn hδ st x (Sum.inr sb')).toReal)
      = ∑ x : Fin n, (p x).toReal * ((∑ st', (modeStageStepPMF hn hδ st x (Sum.inl st')).toReal) +
          ∑ sb', (modeStageStepPMF hn hδ st x (Sum.inr sb')).toReal) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    _ = ∑ x : Fin n, (p x).toReal * 1 := by
          refine Finset.sum_congr rfl fun x _ ↦ congrArg ((p x).toReal * ·) ?_
          have htot := PMF.sum_toReal_eq_one (modeStageStepPMF hn hδ st x)
          rwa [Fintype.sum_sum_type] at htot
    _ = 1 := by simp_rw [mul_one]; exact PMF.sum_toReal_eq_one p

lemma modeStageStayKernel_isRowSubstochastic {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) : (modeStageStayKernel hn hδ p).IsRowSubstochastic := by
  refine ⟨modeStageStayKernel_nonneg hn hδ p, fun st ↦ ?_⟩
  have hsum := modeStageStayKernel_row_add_exit hn hδ p st
  have hex : 0 ≤ ∑ sb', modeStageExitKernel hn hδ p st sb' :=
    Finset.sum_nonneg fun sb' _ ↦ modeStageExitKernel_nonneg hn hδ p st sb'
  linarith

private lemma modeStageStepPMF_inl_toReal {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (r r' : Fin (modeRunClockStates n 2 (1 / 600) δ))
    (u u' : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2))
    (sb sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) (x : Fin n) :
    (modeStageStepPMF hn hδ (r, entProdEquiv n 2 (1 / 600) δ (u, sb)) x
      (Sum.inl (r', entProdEquiv n 2 (1 / 600) δ (u', sb')))).toReal =
      (if u' = entInitEpochU hn (by norm_num) then
        clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' else if r' = r then 1 else 0) *
      ((entEstMachine hn (by norm_num) (by norm_num) hδ).transition
        (entProdEquiv n 2 (1 / 600) δ (u, sb)) x
        (entProdEquiv n 2 (1 / 600) δ (u', sb'))).toReal := by
  have hMr2 : 2 ≤ modeRunClockStates n 2 (1 / 600) δ :=
    le_trans (by decide) (three_le_modeRunClockStates n 2 (1 / 600) δ)
  let s_tgt := entProdEquiv n 2 (1 / 600) δ (u', sb')
  rw [modeStageStepPMF_def, PMF.bind_apply, tsum_fintype]
  have hsingle : ∀ s' : Fin (entTotalStates n 2 (1 / 600) δ), s' ≠ s_tgt →
      ((entEstMachine hn (by norm_num) (by norm_num) hδ).transition
        (entProdEquiv n 2 (1 / 600) δ (u, sb)) x s') *
        ((if ((entProdEquiv n 2 (1 / 600) δ).symm s').1 = entInitEpochU hn (by norm_num) then
          (stageClkStep (modeRunClockStates n 2 (1 / 600) δ) hMr2 r).map
            (Option.elim · (Sum.inr ((entProdEquiv n 2 (1 / 600) δ).symm s').2)
              fun r'' ↦ Sum.inl (r'', s'))
        else PMF.pure (Sum.inl (r, s'))) (Sum.inl (r', s_tgt))) = 0 := fun s' hs ↦ by
    refine mul_eq_zero_of_right _ ?_
    split_ifs
    · rw [PMF.map_apply, tsum_eq_zero_iff]
      intro opt
      cases opt with
      | none => simp
      | some r'' => simp [hs.symm]
    · simp [PMF.pure_apply, hs.symm]
  rw [Finset.sum_eq_single s_tgt (fun s' _ hs ↦ hsingle s' hs)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [ENNReal.toReal_mul, Equiv.symm_apply_apply]
  rw [mul_comm]
  congr 1
  by_cases hu' : u' = entInitEpochU hn (by norm_num)
  · simp only [hu', ↓reduceIte, PMF.map_apply]
    rw [tsum_eq_single (some r')]
    · simp only [Option.elim_some, ↓reduceIte]
      exact stageClkStep_some_toReal hMr2 r r'
    · intro opt hopt
      cases opt with
      | none => simp only [Option.elim_none, reduceCtorEq, ↓reduceIte]
      | some r'' =>
        have hne : r' ≠ r'' := fun h ↦ hopt (congrArg some h.symm)
        simp only [Option.elim_some, Sum.inl.injEq, Prod.mk.injEq, hne, false_and, ↓reduceIte]
  · simp only [hu', ↓reduceIte, PMF.pure_apply, Sum.inl.injEq, Prod.mk.injEq, and_true]
    by_cases hr : r' = r <;> simp [hr]

private lemma modeStageStepPMF_inr_toReal {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
    (u : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2))
    (sb sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) (x : Fin n) :
    (modeStageStepPMF hn hδ (r, entProdEquiv n 2 (1 / 600) δ (u, sb)) x (Sum.inr sb')).toReal =
      clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r *
      ((entEstMachine hn (by norm_num) (by norm_num) hδ).transition
        (entProdEquiv n 2 (1 / 600) δ (u, sb)) x
        (entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb'))).toReal := by
  have hMr2 : 2 ≤ modeRunClockStates n 2 (1 / 600) δ :=
    le_trans (by decide) (three_le_modeRunClockStates n 2 (1 / 600) δ)
  let s_tgt := entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb')
  rw [modeStageStepPMF_def, PMF.bind_apply, tsum_fintype]
  have hsingle : ∀ s' : Fin (entTotalStates n 2 (1 / 600) δ), s' ≠ s_tgt →
      ((entEstMachine hn (by norm_num) (by norm_num) hδ).transition
        (entProdEquiv n 2 (1 / 600) δ (u, sb)) x s') *
        ((if ((entProdEquiv n 2 (1 / 600) δ).symm s').1 = entInitEpochU hn (by norm_num) then
          (stageClkStep (modeRunClockStates n 2 (1 / 600) δ) hMr2 r).map
            (Option.elim · (Sum.inr ((entProdEquiv n 2 (1 / 600) δ).symm s').2)
              fun r'' ↦ Sum.inl (r'', s'))
        else PMF.pure (Sum.inl (r, s'))) (Sum.inr sb')) = 0 := fun s' hs ↦ by
    refine mul_eq_zero_of_right _ ?_
    split_ifs with h1
    · rw [PMF.map_apply, tsum_eq_zero_iff]
      intro opt
      cases opt with
      | some r'' => simp
      | none =>
        have hs_tgt : (entProdEquiv n 2 (1 / 600) δ).symm s_tgt =
            (entInitEpochU hn (by norm_num), sb') := Equiv.symm_apply_apply _ _
        have hne : ((entProdEquiv n 2 (1 / 600) δ).symm s').2 ≠ sb' := fun h2 ↦
          hs ((entProdEquiv n 2 (1 / 600) δ).symm.injective ((Prod.ext h1 h2).trans hs_tgt.symm))
        simp [hne.symm]
    · simp [PMF.pure_apply]
  rw [Finset.sum_eq_single s_tgt (fun s' _ hs ↦ hsingle s' hs)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [ENNReal.toReal_mul, Equiv.symm_apply_apply]
  simp only [↓reduceIte, PMF.map_apply]
  rw [mul_comm]
  congr 1
  rw [tsum_eq_single (none : Option (Fin (modeRunClockStates n 2 (1 / 600) δ)))]
  · simp only [Option.elim_none, ↓reduceIte]
    exact stageClkStep_none_toReal hMr2 r
  · intro opt hopt
    cases opt with
    | none => exact absurd rfl hopt
    | some r'' => simp only [Option.elim_some, reduceCtorEq, ↓reduceIte]

theorem modeStageStayKernel_prodEquiv_eq {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) (r r' : Fin (modeRunClockStates n 2 (1 / 600) δ))
    (u u' : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2))
    (sb sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    modeStageStayKernel hn hδ p
        (r, entProdEquiv n 2 (1 / 600) δ (u, sb))
        (r', entProdEquiv n 2 (1 / 600) δ (u', sb')) =
      if u' = entInitEpochU hn (by norm_num) then
        clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' *
          ∑ k : Fin (2 * clockStates n 2),
            entEpochExitKernel hn (by norm_num) p k u *
              entEpochBiasKernel (clockStates n 2)
                (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb'
      else
        (if r' = r then 1 else 0) *
          (entEpochStayKernel hn (by norm_num) p u u' * (if sb = sb' then 1 else 0)) := by
  rw [modeStageStayKernel_apply]
  simp_rw [modeStageStepPMF_inl_toReal hn hδ r r' u u' sb sb']
  have hpull :
      ∑ x : Fin n, (p x).toReal * ((if u' = entInitEpochU hn (by norm_num) then
        clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' else if r' = r then 1 else 0) *
        ((entEstMachine hn (by norm_num) (by norm_num) hδ).transition
          (entProdEquiv n 2 (1 / 600) δ (u, sb)) x
          (entProdEquiv n 2 (1 / 600) δ (u', sb'))).toReal) =
      (if u' = entInitEpochU hn (by norm_num) then
        clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' else if r' = r then 1 else 0) *
        ((entEstMachine hn (by norm_num) (by norm_num) hδ).transMatrix p
          (entProdEquiv n 2 (1 / 600) δ (u, sb))
          (entProdEquiv n 2 (1 / 600) δ (u', sb'))) := by
    rw [FiniteStateMachine.transMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpull, entTransMatrix_prodEquiv_eq hn (by norm_num) (by norm_num) hδ p u u' sb sb']
  by_cases hu' : u' = entInitEpochU hn (by norm_num)
  · simp only [hu', ↓reduceIte]
    have hstay0 : entEpochStayKernel hn (by norm_num) p u (entInitEpochU hn (by norm_num)) = 0 := by
      have hM2 : 2 ≤ clockStates n 2 := clockStates_ge_two hn (by norm_num)
      rw [entEpochStayKernel_apply, entInitEpochU_def]
      dsimp only
      by_cases hu0 : u.2.1.val = 0
      · have hne : (⟨0, by omega⟩ : Fin (2 * clockStates n 2)) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp [hu0, hne]
      · simp [hu0, clkStayKernel_apply_zero (by omega : 1 ≤ clockStates n 2)]
    rw [hstay0, zero_mul, zero_add]
  · simp [hu']

theorem modeStageExitKernel_prodEquiv_eq {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
    (u : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2))
    (sb sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    modeStageExitKernel hn hδ p (r, entProdEquiv n 2 (1 / 600) δ (u, sb)) sb' =
      clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r *
        ∑ k : Fin (2 * clockStates n 2),
          entEpochExitKernel hn (by norm_num) p k u *
            entEpochBiasKernel (clockStates n 2)
              (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb' := by
  rw [modeStageExitKernel_apply]
  simp_rw [modeStageStepPMF_inr_toReal hn hδ r u sb sb']
  have hpull :
      ∑ x : Fin n, (p x).toReal * (clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r *
        ((entEstMachine hn (by norm_num) (by norm_num) hδ).transition
          (entProdEquiv n 2 (1 / 600) δ (u, sb)) x
          (entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb'))).toReal) =
      clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r *
        ((entEstMachine hn (by norm_num) (by norm_num) hδ).transMatrix p
          (entProdEquiv n 2 (1 / 600) δ (u, sb))
          (entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb'))) := by
    rw [FiniteStateMachine.transMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpull]
  rw [entTransMatrix_prodEquiv_eq hn (by norm_num) (by norm_num) hδ p u
    (entInitEpochU hn (by norm_num)) sb sb']
  have hstay0 : entEpochStayKernel hn (by norm_num) p u (entInitEpochU hn (by norm_num)) = 0 := by
    have hM2 : 2 ≤ clockStates n 2 := clockStates_ge_two hn (by norm_num)
    rw [entEpochStayKernel_apply, entInitEpochU_def]
    dsimp only
    by_cases hu0 : u.2.1.val = 0
    · have hne : (⟨0, by omega⟩ : Fin (2 * clockStates n 2)) ≠ ⟨1, by omega⟩ :=
        Fin.ne_of_val_ne (by simp)
      simp [hu0, hne]
    · simp [hu0, clkStayKernel_apply_zero (by omega : 1 ≤ clockStates n 2)]
  simp [hstay0]

end StageKernel

/-! ### 2. Stage Substochastic Perron Root `< 1` -/

section StagePerronRoot

private lemma sum_entEpochBiasKernel_eq_one {M S_b : ℕ} (hSb : 2 ≤ S_b) (k : Fin (2 * M))
    (sb : Fin S_b) :
    ∑ sb' : Fin S_b, entEpochBiasKernel M S_b k sb sb' = 1 := by
  rw [entEpochBiasKernel_def]
  split_ifs
  · simp [Matrix.one_apply]
  · have hP := samaniegoMatrix_isStochasticMatrix hSb
      (by
        rw [sub_nonneg]
        by_cases hM0 : M = 0
        · exact absurd k.isLt (by omega)
        · rw [div_le_one (by positivity)]; exact_mod_cast k.isLt.le :
        0 ≤ 1 - (k.val : ℝ) / (2 * (M : ℝ)))
      (by rw [sub_le_self_iff]; positivity)
    exact hP.row_sum sb

private lemma exists_epochExit_bias_pos {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) (u : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2))
    (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ))
    (hu : (u.2.1.val = 0 ∧ ¬ 2 < clockStates n 2) ∨
      (u.2.1.val ≠ 0 ∧ u.2.1.val + 1 = clockStates n 2)) :
    ∃ sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ),
      0 < ∑ k : Fin (2 * clockStates n 2),
        entEpochExitKernel hn (by norm_num) p k u *
          entEpochBiasKernel (clockStates n 2)
            (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb' := by
  have hM2 : 2 ≤ clockStates n 2 := clockStates_ge_two hn (by norm_num)
  have hSb2 : 2 ≤ entBiasStates (clockStates n 2) (1 / 600) δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n 2) (by norm_num) hδ
  have hsum_pos : 0 < ∑ sb', ∑ k : Fin (2 * clockStates n 2),
      entEpochExitKernel hn (by norm_num) p k u *
        entEpochBiasKernel (clockStates n 2)
          (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb' := by
    rw [Finset.sum_comm]
    have hpull : ∀ k : Fin (2 * clockStates n 2),
        (∑ sb', entEpochExitKernel hn (by norm_num) p k u *
          entEpochBiasKernel (clockStates n 2)
            (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb') =
        entEpochExitKernel hn (by norm_num) p k u := fun k ↦ by
      rw [← Finset.mul_sum, sum_entEpochBiasKernel_eq_one hSb2 k sb, mul_one]
    simp_rw [hpull]
    rcases hu with ⟨hu0, h2M⟩ | ⟨hu0, htop⟩
    · have hterm : ∀ k : Fin (2 * clockStates n 2), entEpochExitKernel hn (by norm_num) p k u =
          (1 / 2 : ℝ) * (if k = ⟨1, by omega⟩ then 1 else 0) := fun k ↦ by
        rw [entEpochExitKernel_apply]; simp [hu0, h2M]
      simp_rw [hterm]
      norm_num
    · have hterm : ∀ k : Fin (2 * clockStates n 2), entEpochExitKernel hn (by norm_num) p k u =
          (2 : ℝ) ^ (-(u.2.1.val : ℤ)) *
            (entNextCntPMF hM2 p u.1 u.2.2 k).toReal := fun k ↦ by
        rw [entEpochExitKernel_apply, clkExitVec_def]; simp [hu0, htop]
      simp_rw [hterm, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      positivity
  by_contra hnone
  push Not at hnone
  have hle0 : ∑ sb', ∑ k : Fin (2 * clockStates n 2),
      entEpochExitKernel hn (by norm_num) p k u *
        entEpochBiasKernel (clockStates n 2)
          (entBiasStates (clockStates n 2) (1 / 600) δ) k sb sb' ≤ 0 :=
    Finset.sum_nonpos fun sb' _ ↦ hnone sb'
  linarith

private lemma modeStageStayKernel_exit_or_advance_clock {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
    (u : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2))
    (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)) :
    (∃ t : ℕ, 0 < t ∧
      ∑ st', ((modeStageStayKernel hn hδ p) ^ t)
        (r, entProdEquiv n 2 (1 / 600) δ (u, sb)) st' < 1) ∨
      ∃ (t : ℕ) (r' : Fin (modeRunClockStates n 2 (1 / 600) δ))
        (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)),
        0 < t ∧ r.val < r'.val ∧
          0 < ((modeStageStayKernel hn hδ p) ^ t)
            (r, entProdEquiv n 2 (1 / 600) δ (u, sb))
            (r', entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb')) := by
  let Q := modeStageStayKernel hn hδ p
  have hQ : Q.IsRowSubstochastic := modeStageStayKernel_isRowSubstochastic hn hδ p
  have hM2 : 2 ≤ clockStates n 2 := clockStates_ge_two hn (by norm_num)
  have hMr3 : 3 ≤ modeRunClockStates n 2 (1 / 600) δ :=
    three_le_modeRunClockStates n 2 (1 / 600) δ
  have hstep_exit : ∀ (u₁ : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2))
      (sb₁ : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)),
      ((u₁.2.1.val = 0 ∧ ¬ 2 < clockStates n 2) ∨
        (u₁.2.1.val ≠ 0 ∧ u₁.2.1.val + 1 = clockStates n 2)) →
      (∑ st', Q (r, entProdEquiv n 2 (1 / 600) δ (u₁, sb₁)) st' < 1) ∨
        ∃ (r' : Fin (modeRunClockStates n 2 (1 / 600) δ))
          (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)),
          r.val < r'.val ∧ 0 < Q (r, entProdEquiv n 2 (1 / 600) δ (u₁, sb₁))
            (r', entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb')) := by
    intro u₁ sb₁ hu₁
    obtain ⟨sb', hsb'⟩ := exists_epochExit_bias_pos hn hδ p u₁ sb₁ hu₁
    by_cases htop_r : r.val + 1 = modeRunClockStates n 2 (1 / 600) δ
    · left
      have hne0 : r.val ≠ 0 := by omega
      have hce : 0 < clkStageExit (modeRunClockStates n 2 (1 / 600) δ) r := by
        rw [clkStageExit_def, clkExitVec_def]; simp [hne0, htop_r]
      have hex_pos : 0 < modeStageExitKernel hn hδ p
          (r, entProdEquiv n 2 (1 / 600) δ (u₁, sb₁)) sb' := by
        rw [modeStageExitKernel_prodEquiv_eq]; exact mul_pos hce hsb'
      have hsum_ex : 0 < ∑ sb'', modeStageExitKernel hn hδ p
          (r, entProdEquiv n 2 (1 / 600) δ (u₁, sb₁)) sb'' :=
        Finset.sum_pos' (fun sb'' _ ↦ modeStageExitKernel_nonneg hn hδ p _ sb'')
          ⟨sb', Finset.mem_univ sb', hex_pos⟩
      linarith [modeStageStayKernel_row_add_exit hn hδ p
        (r, entProdEquiv n 2 (1 / 600) δ (u₁, sb₁))]
    · right
      have hnext_r : r.val + 1 < modeRunClockStates n 2 (1 / 600) δ := by
        have := r.isLt; omega
      let r' : Fin (modeRunClockStates n 2 (1 / 600) δ) := ⟨r.val + 1, hnext_r⟩
      refine ⟨r', sb', by dsimp [r']; omega, ?_⟩
      dsimp [Q]
      rw [modeStageStayKernel_prodEquiv_eq]
      simp only [↓reduceIte]
      have hcs : 0 < clkStageStay (modeRunClockStates n 2 (1 / 600) δ) r r' := by
        rw [clkStageStay_def]
        by_cases hr0 : r.val = 0
        · simp only [hr0, ↓reduceIte, clkInitVec_def]
          have hv1 : r'.val = 1 := by dsimp [r']; omega
          simp [hv1]
        · simp only [hr0, ↓reduceIte, clkStayKernel_apply, hnext_r, ↓reduceDIte]
          have hne : r' ≠ r := Fin.ne_of_val_ne (by dsimp [r']; omega)
          simp only [hne, ↓reduceIte, zero_add, r']
          positivity
      exact mul_pos hcs hsb'
  have hind : ∀ (d : ℕ) (u₁ : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2)),
      clockStates n 2 - u₁.2.1.val ≤ d →
      (∃ t : ℕ, 0 < t ∧
        ∑ st', (Q ^ t) (r, entProdEquiv n 2 (1 / 600) δ (u₁, sb)) st' < 1) ∨
        ∃ (t : ℕ) (r' : Fin (modeRunClockStates n 2 (1 / 600) δ))
          (sb' : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)),
          0 < t ∧ r.val < r'.val ∧
            0 < (Q ^ t) (r, entProdEquiv n 2 (1 / 600) δ (u₁, sb))
              (r', entProdEquiv n 2 (1 / 600) δ (entInitEpochU hn (by norm_num), sb')) := by
    intro d
    induction d with
    | zero => intro u₁ hd; exfalso; have := u₁.2.1.isLt; omega
    | succ d ih =>
      intro u₁ hd
      by_cases hu0 : u₁.2.1.val = 0
      · by_cases h2M : 2 < clockStates n 2
        · have hex_x : ∃ x : Fin n, 0 < (p x).toReal := by
            by_contra hnone; push Not at hnone
            have hz : ∑ x : Fin n, (p x).toReal = 0 :=
              Finset.sum_eq_zero fun x _ ↦ le_antisymm (hnone x) ENNReal.toReal_nonneg
            linarith [PMF.sum_toReal_eq_one p]
          obtain ⟨x, hx⟩ := hex_x
          let v : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2) :=
            (x, ⟨1, by omega⟩, ⟨1, by omega⟩)
          have hne_u0 : v ≠ entInitEpochU hn (by norm_num) := by
            intro h; have hv := congrArg (fun w ↦ w.2.1.val) h
            rw [entInitEpochU_def] at hv; simp [v] at hv
          have hstep : 0 < Q (r, entProdEquiv n 2 (1 / 600) δ (u₁, sb))
              (r, entProdEquiv n 2 (1 / 600) δ (v, sb)) := by
            dsimp [Q]
            rw [modeStageStayKernel_prodEquiv_eq]
            simp only [hne_u0, ↓reduceIte, one_mul, mul_one, entEpochStayKernel_apply, hu0]
            have hne12 : (⟨1, by omega⟩ : Fin (clockStates n 2)) ≠ ⟨2, h2M⟩ :=
              Fin.ne_of_val_ne (by simp)
            simp only [v, ↓reduceIte, h2M, ↓reduceDIte, hne12, add_zero]
            positivity
          rcases ih v (by dsimp [v]; omega) with
            ⟨t, ht0, hlt⟩ | ⟨t, r', sb', ht0, hrlt, hpow⟩
          · exact Or.inl ⟨1 + t, by omega,
              pow_add_rowSum_lt_one_of_pos hQ (a := 1) (b := t) (by rwa [pow_one]) hlt⟩
          · exact Or.inr ⟨1 + t, r', sb', by omega, hrlt, by
              rw [pow_add, pow_one, Matrix.mul_apply]
              exact Finset.sum_pos' (fun w _ ↦
                mul_nonneg (hQ.nonneg _ w) ((hQ.pow t).nonneg w _))
                ⟨(r, entProdEquiv n 2 (1 / 600) δ (v, sb)), Finset.mem_univ _,
                  mul_pos hstep hpow⟩⟩
        · rcases hstep_exit u₁ sb (Or.inl ⟨hu0, h2M⟩) with hlt | ⟨r', sb', hrlt, hq⟩
          · exact Or.inl ⟨1, Nat.one_pos, by rwa [pow_one]⟩
          · exact Or.inr ⟨1, r', sb', Nat.one_pos, hrlt, by rwa [pow_one]⟩
      · by_cases htop : u₁.2.1.val + 1 = clockStates n 2
        · rcases hstep_exit u₁ sb (Or.inr ⟨hu0, htop⟩) with hlt | ⟨r', sb', hrlt, hq⟩
          · exact Or.inl ⟨1, Nat.one_pos, by rwa [pow_one]⟩
          · exact Or.inr ⟨1, r', sb', Nat.one_pos, hrlt, by rwa [pow_one]⟩
        · have hnext : u₁.2.1.val + 1 < clockStates n 2 := by have := u₁.2.1.isLt; omega
          have hex_k : ∃ k' : Fin (2 * clockStates n 2),
              0 < (entNextCntPMF hM2 p u₁.1 u₁.2.2 k').toReal := by
            by_contra hnone; push Not at hnone
            have hz : ∑ k', (entNextCntPMF hM2 p u₁.1 u₁.2.2 k').toReal = 0 :=
              Finset.sum_eq_zero fun k' _ ↦ le_antisymm (hnone k') ENNReal.toReal_nonneg
            linarith [PMF.sum_toReal_eq_one (entNextCntPMF hM2 p u₁.1 u₁.2.2)]
          obtain ⟨k', hk'⟩ := hex_k
          let v : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2) :=
            (u₁.1, ⟨u₁.2.1.val + 1, hnext⟩, k')
          have hne_u0 : v ≠ entInitEpochU hn (by norm_num) := by
            intro h; have hv := congrArg (fun w ↦ w.2.1.val) h
            rw [entInitEpochU_def] at hv; simp [v] at hv
          have hstep : 0 < Q (r, entProdEquiv n 2 (1 / 600) δ (u₁, sb))
              (r, entProdEquiv n 2 (1 / 600) δ (v, sb)) := by
            dsimp [Q]
            rw [modeStageStayKernel_prodEquiv_eq]
            simp only [hne_u0, ↓reduceIte, one_mul, mul_one, entEpochStayKernel_apply, hu0]
            rw [clkStayKernel_apply]
            have hne_clk : (⟨u₁.2.1.val + 1, hnext⟩ : Fin (clockStates n 2)) ≠ u₁.2.1 :=
              Fin.ne_of_val_ne (by simp)
            simp only [v, ↓reduceIte, hu0, hnext, ↓reduceDIte, hne_clk, zero_add]
            positivity
          rcases ih v (by dsimp [v]; omega) with
            ⟨t, ht0, hlt⟩ | ⟨t, r', sb', ht0, hrlt, hpow⟩
          · exact Or.inl ⟨1 + t, by omega,
              pow_add_rowSum_lt_one_of_pos hQ (a := 1) (b := t) (by rwa [pow_one]) hlt⟩
          · exact Or.inr ⟨1 + t, r', sb', by omega, hrlt, by
              rw [pow_add, pow_one, Matrix.mul_apply]
              exact Finset.sum_pos' (fun w _ ↦
                mul_nonneg (hQ.nonneg _ w) ((hQ.pow t).nonneg w _))
                ⟨(r, entProdEquiv n 2 (1 / 600) δ (v, sb)), Finset.mem_univ _,
                  mul_pos hstep hpow⟩⟩
  exact hind (clockStates n 2) u (Nat.sub_le _ _)

theorem perronRoot_modeStageStayKernel_lt_one {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (p : PMF (Fin n)) : Matrix.perronRoot (modeStageStayKernel hn hδ p) < 1 := by
  let Q := modeStageStayKernel hn hδ p
  have hQ : Q.IsRowSubstochastic := modeStageStayKernel_isRowSubstochastic hn hδ p
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hQ ?_
  have hind : ∀ (d : ℕ) (r : Fin (modeRunClockStates n 2 (1 / 600) δ))
      (u : Fin n × Fin (clockStates n 2) × Fin (2 * clockStates n 2))
      (sb : Fin (entBiasStates (clockStates n 2) (1 / 600) δ)),
      modeRunClockStates n 2 (1 / 600) δ - r.val ≤ d →
      ∃ t : ℕ, 0 < t ∧
        ∑ st', (Q ^ t) (r, entProdEquiv n 2 (1 / 600) δ (u, sb)) st' < 1 := by
    intro d
    induction d with
    | zero => intro r _ _ hd; exfalso; have := r.isLt; omega
    | succ d ih =>
      intro r u sb hd
      rcases modeStageStayKernel_exit_or_advance_clock hn hδ p r u sb with
        ⟨t, ht0, hlt⟩ | ⟨t₁, r', sb', ht₁, hrlt, hpow⟩
      · exact ⟨t, ht0, hlt⟩
      · obtain ⟨t₂, ht₂, hlt⟩ := ih r' (entInitEpochU hn (by norm_num)) sb' (by omega)
        exact ⟨t₁ + t₂, by omega, pow_add_rowSum_lt_one_of_pos hQ hpow hlt⟩
  intro ⟨r, s_ent⟩
  obtain ⟨⟨u, sb⟩, hse⟩ := (entProdEquiv n 2 (1 / 600) δ).surjective s_ent
  rw [← hse]
  exact hind (modeRunClockStates n 2 (1 / 600) δ) r u sb (Nat.sub_le _ _)

end StagePerronRoot

end Papers.arxiv_2406_06312

end
