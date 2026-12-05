module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Papers.arxiv_2405_15545.AsyncCollectionMartingale

/-!
# Expected Completion-Time Complexity of Asynchronous Batch Collection

Expected wall-clock completion-time theorems for `ComputeGradient` (Algorithm 2),
`ComputeBatchAnySampling` (Algorithm 6), and `ComputeBatchDifferenceAnySampling` (Algorithm 8)
under standard Lean axioms, building on the Markov execution model in
`Papers.arxiv_2405_15545.AsyncCollectionExec` and the stopped coupon-collector supermartingale
in `Papers.arxiv_2405_15545.AsyncCollectionMartingale`.

## Main declarations

* **`ComputeBatchAnySampling` expected completion time (Theorem 6)**:
  `Papers.arxiv_2405_15545.computeBatchAny_expectedTimeENN_le`,
  `Papers.arxiv_2405_15545.computeBatchAny_expectedTime_le`.
* **`ComputeGradient` expected completion time (Theorem 1)**:
  `Papers.arxiv_2405_15545.computeGradient_expectedTimeENN_le`,
  `Papers.arxiv_2405_15545.computeGradient_expectedTime_le`,
  `Papers.arxiv_2405_15545.computeGradient_expectedTimeENN_le_sort_of_isLargeDataset`,
  `Papers.arxiv_2405_15545.computeGradient_expectedTimeENN_le_of_isLargeDataset`,
  `Papers.arxiv_2405_15545.computeGradient_expectedTime_le_of_isLargeDataset`.
* **`ComputeBatchDifferenceAnySampling` expected completion time (Theorem 8)**:
  `Papers.arxiv_2405_15545.computeBatchDiffAny_expectedTimeENN_le`,
  `Papers.arxiv_2405_15545.computeBatchDiffAny_expectedTime_le`.

## Source correspondence
From `neurips_2024.tex` (`arXiv:2405.15545v1`):
* `\label{thm:full_grad_time}` (`\eqref{eq:EfEPFSGXiRSAUaS}`):
  `computeGradient_expectedTimeENN_le`, `computeGradient_expectedTime_le`,
  `computeGradient_expectedTimeENN_le_sort_of_isLargeDataset`,
  `computeGradient_expectedTimeENN_le_of_isLargeDataset`,
  `computeGradient_expectedTime_le_of_isLargeDataset`.
* `\label{thm:compute_batch}` (`\eqref{eq:COVSRDFTGtaGOfFWmaO}`):
  `computeBatchAny_expectedTimeENN_le`, `computeBatchAny_expectedTime_le`.
* `\label{thm:calculate_gradient_diff}`:
  `computeBatchDiffAny_expectedTimeENN_le`, `computeBatchDiffAny_expectedTime_le`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_15545

/-! ### Pathwise wall-clock bounds from `stoppedFast` -/

private lemma workerCompletionTime_mono_local {n : ℕ} (d : AsyncSchedule n) (i : Fin n)
    {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) : workerCompletionTime d i q₁ ≤ workerCompletionTime d i q₂ := by
  induction hq with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by rw [workerCompletionTime_succ]; exact le_self_add)
private lemma workerCompletionTime_le_mul_local {n : ℕ} (d : AsyncSchedule n)
    {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i) (i : Fin n) (q : ℕ) :
    workerCompletionTime d i q ≤ (q : ℝ≥0∞) * τ i := by
  induction q with
  | zero => rw [workerCompletionTime_zero]; exact zero_le
  | succ q ih =>
    rw [workerCompletionTime_succ, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (hd i q)
private lemma ctrlTime_step_le_max {n S : ℕ} {hn : 0 < n} {d : AsyncSchedule n}
    {st st' : BatchCtrlState n S} (hM : st.M ≠ Finset.univ)
    (hstep : st' ∈ (batchCtrlStep hn d st).support) :
    ctrlTime d st' ≤ max (ctrlTime d st)
      (workerCompletionTime d (nextWorker hn d st) ((st.cnt (nextWorker hn d st)).1 + 1)) := by
  rw [ctrlTime_def, Finset.sup_le_iff]; intro i _
  by_cases hiw : i = nextWorker hn d st
  · subst hiw
    exact (workerCompletionTime_mono_local d _ (batchCtrlStep_cnt_bounds hstep _).2).trans
      (le_max_right _ _)
  · obtain ⟨_, hcnt_eq, _⟩ := batchCtrlStep_support_props hM hstep
    rw [hcnt_eq, Function.update_of_ne hiw]
    exact (workerCompletionTime_le_ctrlTime d st i).trans (le_max_left _ _)
private def TailInv {n S : ℕ} (d : AsyncSchedule n) (B : ℝ≥0∞) (st : BatchCtrlState n S) : Prop :=
  ctrlTime d st ≤ B ∧ ∀ u : Fin S, u ∉ st.M →
    ∃ i : Fin n, st.task i = u ∧ workerCompletionTime d i ((st.cnt i).1 + 1) ≤ B
private lemma tailInv_of_unassigned_empty {n S : ℕ} {d : AsyncSchedule n}
    {Fast : Finset (Fin n)} {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i)
    {τ_max : ℝ≥0∞} (hfast_le : ∀ i ∈ Fast, τ i ≤ τ_max)
    {st : BatchCtrlState n S} (hemp : unassigned Fast st = ∅) :
    TailInv d (ctrlTime d st + τ_max) st := by
  refine ⟨le_self_add, fun u hu ↦ ?_⟩
  have hnot : u ∉ unassigned Fast st := by simp [hemp]
  rw [mem_unassigned_iff, not_and_or, not_not, not_forall] at hnot
  rcases hnot with hm | ⟨i, hnot_i⟩
  · exact absurd hm hu
  · rw [not_imp, not_not] at hnot_i; rcases hnot_i with ⟨hi, htask⟩
    refine ⟨i, htask, ?_⟩; rw [workerCompletionTime_succ]
    exact add_le_add (workerCompletionTime_le_ctrlTime d st i) ((hd i _).trans (hfast_le i hi))

private lemma tailInv_step {n S : ℕ} {hn : 0 < n} {d : AsyncSchedule n} {B : ℝ≥0∞}
    {st st' : BatchCtrlState n S} (hinv : TailInv d B st)
    (hstep : st' ∈ (batchCtrlStep hn d st).support) :
    TailInv d B st' := by
  by_cases hM : st.M = Finset.univ
  · rw [batchCtrlStep_eq_of_mem_support_of_eq_univ hM hstep]; exact hinv
  · obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin S, u₀ ∉ st.M := by
      by_contra! hall; apply hM; ext x; exact iff_of_true (hall x) (Finset.mem_univ x)
    obtain ⟨i₀, _, hi₀_le⟩ := hinv.2 u₀ hu₀
    have hw_le : workerCompletionTime d (nextWorker hn d st)
        ((st.cnt (nextWorker hn d st)).1 + 1) ≤ B :=
      (nextWorker_le hn d st i₀).trans hi₀_le
    refine ⟨(ctrlTime_step_le_max hM hstep).trans (max_le hinv.1 hw_le), fun u hu ↦ ?_⟩
    obtain ⟨hM'_eq, hcnt_eq, htask_ne⟩ := batchCtrlStep_support_props hM hstep
    rw [hM'_eq, Finset.mem_insert, not_or] at hu
    obtain ⟨i, htask_i, hi_le⟩ := hinv.2 u hu.2
    have hiw : i ≠ nextWorker hn d st := fun heq ↦ hu.1 (heq ▸ htask_i).symm
    refine ⟨i, ?_, ?_⟩
    · rw [htask_ne i hiw]; exact htask_i
    · rw [hcnt_eq, Function.update_of_ne hiw]; exact hi_le

private lemma ctrlTime_le_of_fast_cnt {n S : ℕ} {hn : 0 < n} {d : AsyncSchedule n}
    {Fast : Finset (Fin n)} {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i)
    (hτ_pos : ∀ i ∈ Fast, 0 < τ i) (hτ_lt : ∀ i ∈ Fast, τ i < ⊤)
    (hsum_pos : 0 < ∑ i ∈ Fast, (τ i)⁻¹) (hsum_ne_top : (∑ i ∈ Fast, (τ i)⁻¹) ≠ ⊤)
    {st st' : BatchCtrlState n S} (hM : st.M ≠ Finset.univ)
    (hstep : st' ∈ (batchCtrlStep hn d st).support)
    (hprev : ctrlTime d st ≤
      (∑ i ∈ Fast, (τ i)⁻¹)⁻¹ * ((∑ i ∈ Fast, (st.cnt i).1 : ℝ≥0∞) + Fast.card)) :
    ctrlTime d st' ≤
      (∑ i ∈ Fast, (τ i)⁻¹)⁻¹ * ((∑ i ∈ Fast, (st'.cnt i).1 : ℝ≥0∞) + Fast.card) := by
  have hcnt_mono : (∑ i ∈ Fast, ((st.cnt i).1 : ℝ≥0∞)) ≤ ∑ i ∈ Fast, ((st'.cnt i).1 : ℝ≥0∞) :=
    Finset.sum_le_sum fun i _ ↦ Nat.cast_le.2 (batchCtrlStep_cnt_bounds hstep i).1
  have hprev' : ctrlTime d st ≤
      (∑ i ∈ Fast, (τ i)⁻¹)⁻¹ * ((∑ i ∈ Fast, (st'.cnt i).1 : ℝ≥0∞) + Fast.card) :=
    hprev.trans (mul_le_mul_of_nonneg_left (add_le_add_left hcnt_mono (Fast.card : ℝ≥0∞)) zero_le)
  refine (ctrlTime_step_le_max hM hstep).trans (max_le hprev' ?_)
  set T := workerCompletionTime d (nextWorker hn d st) ((st.cnt (nextWorker hn d st)).1 + 1)
  have hT_mul : T * ∑ i ∈ Fast, (τ i)⁻¹ ≤ (∑ i ∈ Fast, (st'.cnt i).1 : ℝ≥0∞) + Fast.card := by
    rw [Finset.mul_sum]
    have hterm : ∀ i ∈ Fast, T * (τ i)⁻¹ ≤ ((st'.cnt i).1 : ℝ≥0∞) + 1 := by
      intro i hi
      have hTi : T ≤ (((st.cnt i).1 + 1 : ℕ) : ℝ≥0∞) * τ i :=
        (nextWorker_le hn d st i).trans (workerCompletionTime_le_mul_local d hd i _)
      have hTi' : T ≤ (((st'.cnt i).1 : ℝ≥0∞) + 1) * τ i := by
        refine hTi.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (Nat.cast_le.2 (batchCtrlStep_cnt_bounds hstep i).1) 1
      calc T * (τ i)⁻¹
          ≤ (((st'.cnt i).1 : ℝ≥0∞) + 1) * τ i * (τ i)⁻¹ :=
            mul_le_mul_of_nonneg_right hTi' zero_le
        _ = ((st'.cnt i).1 : ℝ≥0∞) + 1 := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (hτ_pos i hi).ne' (hτ_lt i hi).ne, mul_one]
    calc ∑ i ∈ Fast, T * (τ i)⁻¹
        ≤ ∑ i ∈ Fast, (((st'.cnt i).1 : ℝ≥0∞) + 1) := Finset.sum_le_sum hterm
      _ = (∑ i ∈ Fast, (st'.cnt i).1 : ℝ≥0∞) + Fast.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc T = T * ((∑ i ∈ Fast, (τ i)⁻¹) * (∑ i ∈ Fast, (τ i)⁻¹)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hsum_pos.ne' hsum_ne_top, mul_one]
    _ = (∑ i ∈ Fast, (τ i)⁻¹)⁻¹ * (T * ∑ i ∈ Fast, (τ i)⁻¹) := by ring
    _ ≤ (∑ i ∈ Fast, (τ i)⁻¹)⁻¹ * ((∑ i ∈ Fast, (st'.cnt i).1 : ℝ≥0∞) + Fast.card) :=
          mul_le_mul_of_nonneg_left hT_mul zero_le

private lemma trajPMF_path_props {n S : ℕ} (hn : 0 < n) (hS : 0 < S) (d : AsyncSchedule n)
    (Fast : Finset (Fin n)) (hFast_ne : Fast.Nonempty)
    {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i)
    (hτ_pos : ∀ i ∈ Fast, 0 < τ i) (hτ_lt : ∀ i ∈ Fast, τ i < ⊤)
    {τ_max : ℝ≥0∞} (hfast_le : ∀ i ∈ Fast, τ i ≤ τ_max) :
    ∀ (s : ℕ), s ≤ n * S → ∀ (ω : Fin (s + 1) → BatchCtrlState n S),
      ω ∈ (trajPMF hn hS d s).support →
        (∀ i : Fin n, ((ω (Fin.last s)).cnt i).1 ≤ s) ∧
        (activeAll Fast ω = true →
          stoppedFast hn d Fast ω = ∑ i ∈ Fast, ((ω (Fin.last s)).cnt i).1 ∧
          ctrlTime d (ω (Fin.last s)) ≤
            (∑ i ∈ Fast, (τ i)⁻¹)⁻¹ * ((stoppedFast hn d Fast ω : ℝ≥0∞) + Fast.card)) ∧
        (activeAll Fast ω = false →
          ∃ B : ℝ≥0∞, TailInv d B (ω (Fin.last s)) ∧
            B ≤ (∑ i ∈ Fast, (τ i)⁻¹)⁻¹ * ((stoppedFast hn d Fast ω : ℝ≥0∞) + Fast.card) +
              τ_max) := by
  have hsum_pos : 0 < ∑ i ∈ Fast, (τ i)⁻¹ := by
    obtain ⟨i₀, hi₀⟩ := hFast_ne
    exact lt_of_lt_of_le (ENNReal.inv_pos.2 (hτ_lt i₀ hi₀).ne)
      (Finset.single_le_sum (f := fun i ↦ (τ i)⁻¹) (fun _ _ ↦ zero_le) hi₀)
  have hsum_ne_top : (∑ i ∈ Fast, (τ i)⁻¹) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i hi ↦ ENNReal.inv_lt_top.2 (hτ_pos i hi)).ne
  intro s
  induction s with
  | zero =>
    intro _ ω hω; rw [trajPMF_zero, PMF.mem_support_map_iff] at hω
    rcases hω with ⟨st₀, hst₀, rfl⟩
    rw [batchCtrlInitPMF_def, PMF.mem_support_map_iff] at hst₀
    rcases hst₀ with ⟨task₀, _, rfl⟩
    have hctrl0 : ctrlTime d { M := ∅, task := task₀, cnt := fun _ ↦ 0 } = 0 := by
      rw [ctrlTime_def]; exact nonpos_iff_eq_zero.1 (Finset.sup_le fun _ _ ↦ by simp)
    refine ⟨fun i ↦ by simp,
      fun _ ↦ ⟨by rw [stoppedFast_zero]; simp, by rw [hctrl0]; exact zero_le⟩,
      fun hact_f ↦ ?_⟩
    have hemp : unassigned Fast { M := ∅, task := task₀, cnt := fun _ ↦ 0 } = ∅ := by
      simpa [activeAll_zero] using hact_f
    refine ⟨ctrlTime d { M := ∅, task := task₀, cnt := fun _ ↦ 0 } + τ_max,
      tailInv_of_unassigned_empty hd hfast_le hemp, ?_⟩
    rw [hctrl0, zero_add]; exact le_add_self
  | succ s ih =>
    intro hs ω' hω'
    have hω_eq : ω' = snocState (Fin.init ω') (ω' (Fin.last (s + 1))) := by
      funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact (snocState_last _ _).symm
      · rw [snocState_castSucc]; rfl
    rw [hω_eq] at hω' ⊢
    set ω := Fin.init ω'; set st' := ω' (Fin.last (s + 1))
    have hsupp : ω ∈ (trajPMF hn hS d s).support ∧
        st' ∈ (batchCtrlStep hn d (ω (Fin.last s))).support := by
      rw [PMF.mem_support_iff, trajPMF_succ_snoc] at hω'
      exact ⟨(PMF.mem_support_iff _ _).2 (left_ne_zero_of_mul hω'),
        (PMF.mem_support_iff _ _).2 (right_ne_zero_of_mul hω')⟩
    obtain ⟨hcnt_ih, hact_ih, hinact_ih⟩ := ih (by omega) ω hsupp.1
    rw [snocState_last]
    refine ⟨fun i ↦ (batchCtrlStep_cnt_bounds hsupp.2 i).2.trans (by have := hcnt_ih i; omega),
      ?_, ?_⟩
    · intro hact_snoc
      rw [activeAll_snoc, Bool.and_eq_true, decide_eq_true_eq] at hact_snoc
      obtain ⟨hcnt_fast, hctrl_le⟩ := hact_ih hact_snoc.1
      have hM : (ω (Fin.last s)).M ≠ Finset.univ :=
        unassigned_nonempty_ne_univ (activeAll_last_unassigned_ne Fast hact_snoc.1)
      obtain ⟨_, hcnt_eq, _⟩ := batchCtrlStep_support_props hM hsupp.2
      set w := nextWorker hn d (ω (Fin.last s))
      have hw_lt : ((ω (Fin.last s)).cnt w).1 < n * S := by
        have := hcnt_ih w; omega
      have hsum_fast : ∑ i ∈ Fast, (st'.cnt i).1 =
          stoppedFast hn d Fast (snocState ω st') := by
        rw [stoppedFast_snoc, ite_eq_left hact_snoc.1, hcnt_fast]
        have hterm : ∀ i ∈ Fast, (st'.cnt i).1 =
            ((ω (Fin.last s)).cnt i).1 + if i = w then 1 else 0 := by
          intro i _; rw [hcnt_eq]; by_cases hiw : i = w
          · subst hiw; rw [Function.update_self, nextCnt_val_of_lt hw_lt]; simp
          · rw [Function.update_of_ne hiw]; simp [hiw]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      refine ⟨hsum_fast.symm, ?_⟩
      have hprev : ctrlTime d (ω (Fin.last s)) ≤
          (∑ i ∈ Fast, (τ i)⁻¹)⁻¹ *
            ((∑ i ∈ Fast, ((ω (Fin.last s)).cnt i).1 : ℝ≥0∞) + Fast.card) := by
        simpa [hcnt_fast] using hctrl_le
      have hnext := ctrlTime_le_of_fast_cnt hd hτ_pos hτ_lt hsum_pos hsum_ne_top hM hsupp.2 hprev
      have hcast : (∑ i ∈ Fast, (st'.cnt i).1 : ℝ≥0∞) =
          (stoppedFast hn d Fast (snocState ω st') : ℝ≥0∞) := by
        exact_mod_cast hsum_fast
      rwa [hcast] at hnext
    · intro hact_snoc_f
      by_cases hact : activeAll Fast ω = true
      · have hemp : unassigned Fast st' = ∅ := by
          rw [activeAll_snoc, hact, Bool.true_and, decide_eq_false_iff_not, not_not] at hact_snoc_f
          exact hact_snoc_f
        obtain ⟨hcnt_fast, hctrl_le⟩ := hact_ih hact
        have hM : (ω (Fin.last s)).M ≠ Finset.univ :=
          unassigned_nonempty_ne_univ (activeAll_last_unassigned_ne Fast hact)
        obtain ⟨_, hcnt_eq, _⟩ := batchCtrlStep_support_props hM hsupp.2
        set w := nextWorker hn d (ω (Fin.last s))
        have hw_lt : ((ω (Fin.last s)).cnt w).1 < n * S := by
          have := hcnt_ih w; omega
        have hsum_fast : ∑ i ∈ Fast, (st'.cnt i).1 =
            stoppedFast hn d Fast (snocState ω st') := by
          rw [stoppedFast_snoc, ite_eq_left hact, hcnt_fast]
          have hterm : ∀ i ∈ Fast, (st'.cnt i).1 =
              ((ω (Fin.last s)).cnt i).1 + if i = w then 1 else 0 := by
            intro i _; rw [hcnt_eq]; by_cases hiw : i = w
            · subst hiw; rw [Function.update_self, nextCnt_val_of_lt hw_lt]; simp
            · rw [Function.update_of_ne hiw]; simp [hiw]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        have hprev : ctrlTime d (ω (Fin.last s)) ≤
            (∑ i ∈ Fast, (τ i)⁻¹)⁻¹ *
              ((∑ i ∈ Fast, ((ω (Fin.last s)).cnt i).1 : ℝ≥0∞) + Fast.card) := by
          simpa [hcnt_fast] using hctrl_le
        have hnext := ctrlTime_le_of_fast_cnt hd hτ_pos hτ_lt hsum_pos hsum_ne_top hM hsupp.2 hprev
        have hcast : (∑ i ∈ Fast, (st'.cnt i).1 : ℝ≥0∞) =
            (stoppedFast hn d Fast (snocState ω st') : ℝ≥0∞) := by
          exact_mod_cast hsum_fast
        rw [hcast] at hnext
        exact ⟨ctrlTime d st' + τ_max, tailInv_of_unassigned_empty hd hfast_le hemp,
          add_le_add_left hnext τ_max⟩
      · have hact_f : activeAll Fast ω = false := Bool.eq_false_iff.2 hact
        obtain ⟨B, hinv, hB⟩ := hinact_ih hact_f
        refine ⟨B, tailInv_step hinv hsupp.2, ?_⟩
        rwa [stoppedFast_snoc, ite_eq_right hact, add_zero]

/-! ### Edge cases and minimizer inequalities in `ℝ≥0∞` -/

private lemma ctrlTime_eq_zero_of_zero_worker {n S : ℕ} {hn : 0 < n} {hS : 0 < S}
    {d : AsyncSchedule n} {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i)
    {i₀ : Fin n} (h0 : τ i₀ = 0) {st : BatchCtrlState n S}
    (hst : st ∈ (batchCtrlPMF hn hS d).support) : ctrlTime d st = 0 := by
  have hi₀_zero : ∀ q : ℕ, workerCompletionTime d i₀ q = 0 := fun q ↦ by
    have := workerCompletionTime_le_mul_local d hd i₀ q
    rw [h0, mul_zero, nonpos_iff_eq_zero] at this; exact this
  have hrun : ∀ (s : ℕ) (st₁ st₂ : BatchCtrlState n S),
      ctrlTime d st₁ = 0 → st₂ ∈ (batchCtrlRun hn d s st₁).support → ctrlTime d st₂ = 0 := by
    intro s; induction s with
    | zero => intro st₁ st₂ h1 h2; rw [batchCtrlRun_zero, PMF.mem_support_pure_iff] at h2; rwa [h2]
    | succ s ih =>
      intro st₁ st₂ h1 h2; rw [batchCtrlRun_succ, PMF.mem_support_bind_iff] at h2
      rcases h2 with ⟨st_mid, hm1, hm2⟩
      apply ih st_mid st₂ _ hm2
      by_cases hM : st₁.M = Finset.univ
      · rw [batchCtrlStep_eq_of_mem_support_of_eq_univ hM hm1, h1]
      · have hw_le : workerCompletionTime d (nextWorker hn d st₁)
            ((st₁.cnt (nextWorker hn d st₁)).1 + 1) ≤ 0 :=
          (nextWorker_le hn d st₁ i₀).trans_eq (hi₀_zero _)
        exact nonpos_iff_eq_zero.1 ((ctrlTime_step_le_max hM hm1).trans (max_le h1.le hw_le))
  rw [batchCtrlPMF_def, PMF.mem_support_bind_iff] at hst; rcases hst with ⟨st₀, h0', hrun'⟩
  rw [batchCtrlInitPMF_def, PMF.mem_support_map_iff] at h0'; rcases h0' with ⟨task₀, _, rfl⟩
  have hctrl0 : ctrlTime d { M := ∅, task := task₀, cnt := fun _ ↦ 0 } = 0 := by
    rw [ctrlTime_def]; exact nonpos_iff_eq_zero.1 (Finset.sup_le fun _ _ ↦ by simp)
  exact hrun (n * S) _ st hctrl0 hrun'

private lemma tau_le_equilTerm_of_minimizer {n : ℕ} (hn : 0 < n) {W : ℝ≥0∞} (hW1 : 1 ≤ W)
    (hW_top : W ≠ ⊤) {τ : Fin n → ℝ≥0∞} (hmono : Monotone τ)
    (h0_pos : 0 < τ ⟨0, hn⟩) (h0_lt : τ ⟨0, hn⟩ < ⊤) {k : Fin n}
    (hk : ∀ j : Fin n, equilTerm W τ k ≤ equilTerm W τ j) :
    τ k < ⊤ ∧ τ k ≤ equilTerm W τ k := by
  have hk_lt : τ k < ⊤ := by
    by_contra! hk_top
    have hk_eq : τ k = ⊤ := top_le_iff.1 hk_top
    let Sfin : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ τ i < ⊤
    have h0_mem : ⟨0, hn⟩ ∈ Sfin := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0_lt⟩
    let r : Fin n := Sfin.max' ⟨⟨0, hn⟩, h0_mem⟩
    have hr_lt : τ r < ⊤ := (Finset.mem_filter.1 (Finset.max'_mem Sfin _)).2
    have hrk : r < k := by
      by_contra! hkr
      exact not_lt_of_ge (hk_eq ▸ hmono hkr) hr_lt
    have hsum_eq : ∑ i ∈ Finset.Iic k, (τ i)⁻¹ = ∑ i ∈ Finset.Iic r, (τ i)⁻¹ := by
      symm; refine Finset.sum_subset (Finset.Iic_subset_Iic.2 hrk.le) fun i _ hi_not ↦ ?_
      have hri : r < i := lt_of_not_ge (fun hir ↦ hi_not (Finset.mem_Iic.2 hir))
      have hi_not_fin : i ∉ Sfin := fun hi_mem ↦ not_lt_of_ge (Finset.le_max' Sfin i hi_mem) hri
      have hi_top : τ i = ⊤ := top_le_iff.1 (not_lt.1 (fun hlt ↦ hi_not_fin
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)))
      simp [hi_top]
    let A : ℝ≥0∞ := ∑ i ∈ Finset.Iic r, (τ i)⁻¹
    have h0_le_r : ⟨0, hn⟩ ∈ Finset.Iic r := Finset.mem_Iic.2 (Nat.zero_le r.1)
    have hA_pos : 0 < A := lt_of_lt_of_le (ENNReal.inv_pos.2 h0_lt.ne)
      (Finset.single_le_sum (f := fun i ↦ (τ i)⁻¹) (fun _ _ ↦ zero_le) h0_le_r)
    have hA_top : A ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ ↦
      ENNReal.inv_lt_top.2 (lt_of_lt_of_le h0_pos (hmono (Nat.zero_le i.1)))).ne
    have hAinv_pos : 0 < A⁻¹ := ENNReal.inv_pos.2 hA_top
    have hAinv_top : A⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hA_pos.ne'
    have hr_num_lt : W + ((r.1 : ℝ≥0∞) + 1) < W + ((k.1 : ℝ≥0∞) + 1) := by
      have h1 : (r.1 : ℝ≥0∞) < (k.1 : ℝ≥0∞) := Nat.cast_lt.2 hrk
      exact ENNReal.add_lt_add_left hW_top (ENNReal.add_lt_add_right ENNReal.one_ne_top h1)
    have hlt : equilTerm W τ r < equilTerm W τ k := by
      rw [equilTerm_apply, equilTerm_apply, hsum_eq]
      exact ENNReal.mul_lt_mul_right hAinv_pos.ne' hAinv_top hr_num_lt
    exact not_lt_of_ge (hk r) hlt
  refine ⟨hk_lt, ?_⟩
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
  · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
    subst hk_eq
    have hIic : Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
    rw [equilTerm_apply, hIic, Finset.sum_singleton, inv_inv]
    calc τ ⟨0, hn⟩ = τ ⟨0, hn⟩ * 1 := (mul_one _).symm
      _ ≤ τ ⟨0, hn⟩ * (W + ((0 : ℕ) + 1)) :=
          mul_le_mul_of_nonneg_left (hW1.trans le_self_add) zero_le
  · rcases Nat.exists_eq_succ_of_ne_zero hk_pos.ne' with ⟨r, hr⟩
    let k' : Fin n := ⟨r, by omega⟩
    have hIic_split : Finset.Iic k = insert k (Finset.Iic k') := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, k']; omega
    have hk_not : k ∉ Finset.Iic k' := by
      simp only [Finset.mem_Iic, Fin.le_def, k']; omega
    let A : ℝ≥0∞ := ∑ i ∈ Finset.Iic k', (τ i)⁻¹
    have hsum_k : ∑ i ∈ Finset.Iic k, (τ i)⁻¹ = A + (τ k)⁻¹ := by
      rw [hIic_split, Finset.sum_insert hk_not, add_comm]
    have h0_le_k' : ⟨0, hn⟩ ∈ Finset.Iic k' := Finset.mem_Iic.2 (Nat.zero_le k'.1)
    have hA_pos : 0 < A := lt_of_lt_of_le (ENNReal.inv_pos.2 h0_lt.ne)
      (Finset.single_le_sum (f := fun i ↦ (τ i)⁻¹) (fun _ _ ↦ zero_le) h0_le_k')
    have hA_top : A ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ ↦
      ENNReal.inv_lt_top.2 (lt_of_lt_of_le h0_pos (hmono (Nat.zero_le i.1)))).ne
    have hτk_pos : 0 < τ k := lt_of_lt_of_le h0_pos (hmono (Nat.zero_le k.1))
    have hinv_pos : 0 < (τ k)⁻¹ := ENNReal.inv_pos.2 hk_lt.ne
    have hinv_top : (τ k)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hτk_pos.ne'
    have hA1_pos : 0 < A + (τ k)⁻¹ := add_pos_of_pos_of_nonneg hA_pos zero_le
    have hA1_top : A + (τ k)⁻¹ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA_top, hinv_top⟩
    let B : ℝ≥0∞ := W + ((r : ℝ≥0∞) + 1)
    have hB_top : B ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hW_top, ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top r,
        ENNReal.one_ne_top⟩⟩
    have hhk' := hk k'
    rw [equilTerm_apply, equilTerm_apply, hsum_k] at hhk'
    have hk_num : W + ((k.1 : ℝ≥0∞) + 1) = B + 1 := by
      dsimp only [B]; rw [hr, Nat.cast_succ]; ring
    rw [hk_num] at hhk'
    have hmul := mul_le_mul_of_nonneg_left hhk' (zero_le (a := A * (A + (τ k)⁻¹) * τ k))
    have hlhs : A * (A + (τ k)⁻¹) * τ k * ((A + (τ k)⁻¹)⁻¹ * (B + 1)) = A * τ k * (B + 1) := by
      calc A * (A + (τ k)⁻¹) * τ k * ((A + (τ k)⁻¹)⁻¹ * (B + 1))
          = A * τ k * ((A + (τ k)⁻¹) * (A + (τ k)⁻¹)⁻¹) * (B + 1) := by ring
        _ = A * τ k * (B + 1) := by
            rw [ENNReal.mul_inv_cancel hA1_pos.ne' hA1_top, mul_one]
    have hrhs : A * (A + (τ k)⁻¹) * τ k * (A⁻¹ * B) = (A * τ k + 1) * B := by
      calc A * (A + (τ k)⁻¹) * τ k * (A⁻¹ * B)
          = (A * A⁻¹) * (A * τ k + (τ k)⁻¹ * τ k) * B := by ring
        _ = (A * τ k + 1) * B := by
            rw [ENNReal.mul_inv_cancel hA_pos.ne' hA_top, one_mul,
              ENNReal.inv_mul_cancel hτk_pos.ne' hk_lt.ne]
    rw [hlhs, hrhs] at hmul
    have hexp1 : A * τ k * (B + 1) = A * τ k * B + A * τ k := by ring
    have hexp2 : (A * τ k + 1) * B = A * τ k * B + B := by ring
    rw [hexp1, hexp2] at hmul
    have hAB_top : A * τ k * B ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hA_top hk_lt.ne) hB_top
    have hle_B : A * τ k ≤ B := (ENNReal.add_le_add_iff_left hAB_top).1 hmul
    have hle_B1 : (A + (τ k)⁻¹) * τ k ≤ B + 1 := by
      calc (A + (τ k)⁻¹) * τ k = A * τ k + (τ k)⁻¹ * τ k := add_mul _ _ _
        _ = A * τ k + 1 := by rw [ENNReal.inv_mul_cancel hτk_pos.ne' hk_lt.ne]
        _ ≤ B + 1 := add_le_add_left hle_B 1
    calc τ k = (A + (τ k)⁻¹)⁻¹ * ((A + (τ k)⁻¹) * τ k) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hA1_pos.ne' hA1_top, one_mul]
      _ ≤ (A + (τ k)⁻¹)⁻¹ * (B + 1) := mul_le_mul_of_nonneg_left hle_B1 zero_le
      _ = equilTerm W τ k := by rw [equilTerm_apply, hsum_k, hk_num]

private lemma equilTime_two_mul_le {n : ℕ} (hn : 0 < n) (W : ℝ≥0∞) (τ : Fin n → ℝ≥0∞) :
    equilTime hn (2 * W) τ ≤ 2 * equilTime hn W τ := by
  obtain ⟨j, hj⟩ := exists_equilTerm_eq_equilTime hn W τ
  rw [← hj]
  refine (equilTime_le_equilTerm hn (2 * W) τ j).trans ?_
  rw [equilTerm_apply, equilTerm_apply]
  have harg : 2 * W + ((j.1 : ℝ≥0∞) + 1) ≤ 2 * (W + ((j.1 : ℝ≥0∞) + 1)) := by
    calc 2 * W + ((j.1 : ℝ≥0∞) + 1) ≤ 2 * W + 2 * ((j.1 : ℝ≥0∞) + 1) :=
          add_le_add_right ((le_self_add (a := (j.1 : ℝ≥0∞) + 1)).trans_eq (two_mul _).symm) _
      _ = 2 * (W + ((j.1 : ℝ≥0∞) + 1)) := by ring
  exact (mul_le_mul_of_nonneg_left harg zero_le).trans_eq (by ring)

private lemma equilTime_const_mul_tau {n : ℕ} (hn : 0 < n) (W : ℝ≥0∞) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (τ : Fin n → ℝ≥0∞) :
    equilTime hn W (fun i ↦ c * τ i) = c * equilTime hn W τ := by
  have hinv_sum : ∀ j : Fin n,
      (∑ i ∈ Finset.Iic j, (c * τ i)⁻¹)⁻¹ = c * (∑ i ∈ Finset.Iic j, (τ i)⁻¹)⁻¹ := fun j ↦ by
    have hsum : ∑ i ∈ Finset.Iic j, (c * τ i)⁻¹ = c⁻¹ * ∑ i ∈ Finset.Iic j, (τ i)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)
    rw [hsum, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hctop))
      (Or.inl (ENNReal.inv_ne_top.2 hc0)), inv_inv]
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_equilTerm_eq_equilTime hn W τ; rw [← hj]
    exact (equilTime_le_equilTerm hn W (fun i ↦ c * τ i) j).trans_eq
      (by rw [equilTerm_apply, equilTerm_apply, hinv_sum j]; ring)
  · obtain ⟨j, hj⟩ := exists_equilTerm_eq_equilTime hn W (fun i ↦ c * τ i); rw [← hj]
    exact (mul_le_mul_of_nonneg_left (equilTime_le_equilTerm hn W τ j) zero_le).trans_eq
      (by rw [equilTerm_apply, equilTerm_apply, hinv_sum j]; ring)

private lemma activeAll_eq_false_of_last_eq_univ {n S : ℕ} (Fast : Finset (Fin n)) :
    ∀ {s : ℕ} (ω : Fin (s + 1) → BatchCtrlState n S),
      (ω (Fin.last s)).M = Finset.univ → activeAll Fast ω = false
  | 0, ω, hM => by
    have h0 : (ω 0).M = Finset.univ := hM
    rw [activeAll_zero, unassigned_eq_empty_of_eq_univ h0]; simp
  | _ + 1, ω, hM => by rw [activeAll_succ, unassigned_eq_empty_of_eq_univ hM]; simp

/-! ### Core `ℝ≥0∞` expectation bound and public completion-time theorems -/

private lemma computeBatchAnyExpectedTimeENN_le_four_mul_sort {n : ℕ} (hn : 0 < n)
    {d : AsyncSchedule n} {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i) (S : ℕ) :
    computeBatchAnyExpectedTimeENN hn d S ≤
      4 * equilTime hn
        ((S : ℝ≥0∞) + ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)))
        (τ ∘ Tuple.sort τ) := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · set W' : ℝ≥0∞ :=
      (S : ℝ≥0∞) + ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ))
    set π := Tuple.sort τ
    set τ' : Fin n → ℝ≥0∞ := τ ∘ π
    have hmono : Monotone τ' := Tuple.monotone_sort τ
    by_cases h0_zero : τ' ⟨0, hn⟩ = 0
    · rw [computeBatchAnyExpectedTimeENN_of_pos hn d hS]
      have hsum0 : ∑ st : BatchCtrlState n S, batchCtrlPMF hn hS d st * ctrlTime d st = 0 := by
        refine Finset.sum_eq_zero fun st _ ↦ ?_
        by_cases hsupp : st ∈ (batchCtrlPMF hn hS d).support
        · rw [ctrlTime_eq_zero_of_zero_worker hd (i₀ := π ⟨0, hn⟩) h0_zero hsupp, mul_zero]
        · have hzero : batchCtrlPMF hn hS d st = 0 := by
            by_contra hne; exact hsupp ((PMF.mem_support_iff _ _).2 hne)
          rw [hzero, zero_mul]
      rw [hsum0]; exact zero_le
    · by_cases heq_top : equilTime hn W' τ' = ⊤
      · rw [heq_top, ENNReal.mul_top (by norm_num)]; exact le_top
      · obtain ⟨k, hk_eq⟩ := exists_equilTerm_eq_equilTime hn W' τ'
        have hk_min : ∀ j : Fin n, equilTerm W' τ' k ≤ equilTerm W' τ' j := fun j ↦ by
          rw [hk_eq]; exact equilTime_le_equilTerm hn W' τ' j
        have hW1 : 1 ≤ W' := by
          have h1 : (1 : ℝ≥0∞) ≤ (S : ℝ≥0∞) := by exact_mod_cast hS
          exact h1.trans le_self_add
        have hW_top : W' ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top S, ENNReal.ofReal_ne_top⟩
        have h0_pos : 0 < τ' ⟨0, hn⟩ := pos_iff_ne_zero.2 h0_zero
        have h0_lt : τ' ⟨0, hn⟩ < ⊤ := by
          by_contra! htop
          have hall : ∀ i : Fin n, τ' i = ⊤ := fun i ↦
            top_le_iff.1 ((top_le_iff.1 htop) ▸ hmono (Nat.zero_le i.1))
          obtain ⟨j, hj⟩ := exists_equilTerm_eq_equilTime hn W' τ'
          have hsum0 : ∑ i ∈ Finset.Iic j, (τ' i)⁻¹ = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
          have hne0 : W' + ((j.1 : ℝ≥0∞) + 1) ≠ 0 := by
            have : (1 : ℝ≥0∞) ≤ W' + ((j.1 : ℝ≥0∞) + 1) := hW1.trans le_self_add
            exact (lt_of_lt_of_le zero_lt_one this).ne'
          have hterm_top : equilTime hn W' τ' = ⊤ := by
            rw [← hj, equilTerm_apply, hsum0, ENNReal.inv_zero, ENNReal.top_mul hne0]
          exact heq_top hterm_top
        obtain ⟨hk_lt, hk_le_term⟩ :=
          tau_le_equilTerm_of_minimizer hn hW1 hW_top hmono h0_pos h0_lt hk_min
        let Fast : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ π.symm i ≤ k
        have hFast_ne : Fast.Nonempty := ⟨π k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩
        have hFast_card : Fast.card = k.1 + 1 := by
          have hbij : Fast.card = (Finset.Iic k).card := by
            refine Finset.card_bij (fun i _ ↦ π.symm i)
              (fun i hi ↦ Finset.mem_Iic.2 (Finset.mem_filter.1 hi).2)
              (fun _ _ _ _ h ↦ π.symm.injective h)
              (fun r hr ↦ ⟨π r, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                by simpa using Finset.mem_Iic.1 hr⟩, by simp⟩)
          rw [hbij, Fin.card_Iic]
        have hfast_le : ∀ i ∈ Fast, τ i ≤ τ' k := fun i hi ↦
          (hmono (Finset.mem_filter.1 hi).2).trans_eq' (by simp [τ'])
        have hτ_pos : ∀ i ∈ Fast, 0 < τ i := fun i hi ↦ by
          have : τ' ⟨0, hn⟩ ≤ τ' (π.symm i) := hmono (Nat.zero_le (π.symm i).1)
          exact lt_of_lt_of_le h0_pos (this.trans_eq (by simp [τ']))
        have hτ_lt : ∀ i ∈ Fast, τ i < ⊤ := fun i hi ↦
          lt_of_le_of_lt (hfast_le i hi) hk_lt
        have hsum_fast_eq : ∑ i ∈ Fast, (τ i)⁻¹ = ∑ r ∈ Finset.Iic k, (τ' r)⁻¹ := by
          symm; refine Finset.sum_bij (fun r _ ↦ π r)
            (fun r hr ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
              by simpa using Finset.mem_Iic.1 hr⟩)
            (fun _ _ _ _ h ↦ π.injective h)
            (fun i hi ↦ ⟨π.symm i, Finset.mem_Iic.2 (Finset.mem_filter.1 hi).2, by simp⟩)
            (fun r _ ↦ by simp [τ'])
        let W_inv : ℝ≥0∞ := (∑ i ∈ Fast, (τ i)⁻¹)⁻¹
        have hsm := trajPMF_supermartingale hn hS d Fast (n * S)
        have hfast_exp_real : ∑ ω : Fin (n * S + 1) → BatchCtrlState n S,
            (trajPMF hn hS d (n * S) ω).toReal * (stoppedFast hn d Fast ω : ℝ) ≤
            harmTail (min Fast.card S) S := by
          refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans hsm
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (stoppedPot_nonneg Fast ω))
            ENNReal.toReal_nonneg
        have hK_le : min Fast.card S ≤ min S n := by
          rw [min_comm]; exact min_le_min_left S (by omega)
        have hharm_le := harmTail_le_three_mul_couponWorkload hn hS hK_le
        have hfast_exp_enn : ∑ ω : Fin (n * S + 1) → BatchCtrlState n S,
            trajPMF hn hS d (n * S) ω * (stoppedFast hn d Fast ω : ℝ≥0∞) ≤
            ENNReal.ofReal (3 * (S : ℝ) +
              ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) := by
          have h1 := ENNReal.ofReal_le_ofReal (hfast_exp_real.trans hharm_le)
          rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))] at h1
          refine (le_of_eq ?_).trans h1
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ ω), ENNReal.ofReal_natCast]
        have hlast := trajPMF_last_eq_batchCtrlRun hn hS d (n * S)
        rw [← batchCtrlPMF_def] at hlast
        rw [computeBatchAnyExpectedTimeENN_of_pos hn d hS, ← hlast, sum_ennreal_pmf_map]
        have hpath_le : ∀ ω : Fin (n * S + 1) → BatchCtrlState n S,
            trajPMF hn hS d (n * S) ω * ctrlTime d (ω (Fin.last (n * S))) ≤
            trajPMF hn hS d (n * S) ω *
              (W_inv * ((stoppedFast hn d Fast ω : ℝ≥0∞) + Fast.card) + τ' k) := by
          intro ω
          by_cases hsupp : ω ∈ (trajPMF hn hS d (n * S)).support
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            have hterm_mem : ω (Fin.last (n * S)) ∈ (batchCtrlPMF hn hS d).support := by
              rw [← hlast, PMF.mem_support_map_iff]; exact ⟨ω, hsupp, rfl⟩
            have hM_univ := eq_univ_of_mem_support_batchCtrlPMF hterm_mem
            have hact_f : activeAll Fast ω = false :=
              activeAll_eq_false_of_last_eq_univ Fast ω hM_univ
            obtain ⟨_, _, hinact⟩ :=
              trajPMF_path_props hn hS d Fast hFast_ne hd hτ_pos hτ_lt hfast_le
                (n * S) le_rfl ω hsupp
            obtain ⟨B, hinv, hB⟩ := hinact hact_f
            exact hinv.1.trans hB
          · have hzero : trajPMF hn hS d (n * S) ω = 0 := by
              by_contra hne; exact hsupp ((PMF.mem_support_iff _ _).2 hne)
            simp [hzero]
        have hmass : ∑ ω : Fin (n * S + 1) → BatchCtrlState n S,
            trajPMF hn hS d (n * S) ω = 1 :=
          (tsum_eq_sum fun _ h ↦ (h <| Finset.mem_univ _).elim).symm.trans
            (trajPMF hn hS d (n * S)).tsum_coe
        have hsum_bound : ∑ ω : Fin (n * S + 1) → BatchCtrlState n S,
            trajPMF hn hS d (n * S) ω * ctrlTime d (ω (Fin.last (n * S))) ≤
            W_inv * (ENNReal.ofReal (3 * (S : ℝ) +
              ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) + Fast.card) + τ' k := by
          calc ∑ ω, trajPMF hn hS d (n * S) ω * ctrlTime d (ω (Fin.last (n * S)))
              ≤ ∑ ω, trajPMF hn hS d (n * S) ω *
                  (W_inv * ((stoppedFast hn d Fast ω : ℝ≥0∞) + Fast.card) + τ' k) :=
                Finset.sum_le_sum fun ω _ ↦ hpath_le ω
            _ = W_inv * ((∑ ω, trajPMF hn hS d (n * S) ω * (stoppedFast hn d Fast ω : ℝ≥0∞)) +
                  (∑ ω, trajPMF hn hS d (n * S) ω) * Fast.card) +
                  (∑ ω, trajPMF hn hS d (n * S) ω) * τ' k := by
                rw [mul_add, Finset.mul_sum, ← mul_assoc, mul_comm W_inv (∑ ω, _), mul_assoc,
                  Finset.sum_mul, Finset.sum_mul,
                  ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun ω _ ↦ by ring
            _ = W_inv * ((∑ ω, trajPMF hn hS d (n * S) ω * (stoppedFast hn d Fast ω : ℝ≥0∞)) +
                  Fast.card) + τ' k := by rw [hmass, one_mul, one_mul]
            _ ≤ W_inv * (ENNReal.ofReal (3 * (S : ℝ) +
                  ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) + Fast.card) + τ' k :=
                add_le_add_left (mul_le_mul_of_nonneg_left
                  (add_le_add_left hfast_exp_enn _) zero_le) _
        have harg_le : ENNReal.ofReal (3 * (S : ℝ) +
            ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) + Fast.card ≤
            3 * (W' + ((k.1 : ℝ≥0∞) + 1)) := by
          have hlog_nn := min_mul_log_min_nat_nonneg S n
          have h3S : ENNReal.ofReal (3 * (S : ℝ) +
              ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) =
              3 * (S : ℝ≥0∞) +
                ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) := by
            rw [ENNReal.ofReal_add (by positivity) hlog_nn,
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num
          rw [h3S, hFast_card, Nat.cast_add, Nat.cast_one]
          have h1 : ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) ≤
              3 * ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) := by
            calc ENNReal.ofReal _ = 1 * ENNReal.ofReal _ := (one_mul _).symm
              _ ≤ 3 * ENNReal.ofReal _ := mul_le_mul_of_nonneg_right (by norm_num) zero_le
          have h2 : (k.1 : ℝ≥0∞) + 1 ≤ 3 * ((k.1 : ℝ≥0∞) + 1) := by
            calc (k.1 : ℝ≥0∞) + 1 = 1 * ((k.1 : ℝ≥0∞) + 1) := (one_mul _).symm
              _ ≤ 3 * ((k.1 : ℝ≥0∞) + 1) := mul_le_mul_of_nonneg_right (by norm_num) zero_le
          dsimp only [W']
          calc 3 * (S : ℝ≥0∞) + ENNReal.ofReal _ + ((k.1 : ℝ≥0∞) + 1)
              ≤ 3 * (S : ℝ≥0∞) + 3 * ENNReal.ofReal _ + 3 * ((k.1 : ℝ≥0∞) + 1) :=
                add_le_add (add_le_add_right h1 _) h2
            _ = 3 * ((S : ℝ≥0∞) + ENNReal.ofReal _ + ((k.1 : ℝ≥0∞) + 1)) := by ring
        have hWinv_eq : W_inv = (∑ r ∈ Finset.Iic k, (τ' r)⁻¹)⁻¹ := by
          dsimp only [W_inv]; rw [hsum_fast_eq]
        calc ∑ ω, trajPMF hn hS d (n * S) ω * ctrlTime d (ω (Fin.last (n * S)))
            ≤ W_inv * (ENNReal.ofReal (3 * (S : ℝ) +
                ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) + Fast.card) + τ' k :=
              hsum_bound
          _ ≤ W_inv * (3 * (W' + ((k.1 : ℝ≥0∞) + 1))) + τ' k :=
              add_le_add_left (mul_le_mul_of_nonneg_left harg_le zero_le) _
          _ = 3 * equilTerm W' τ' k + τ' k := by
              rw [hWinv_eq, equilTerm_apply]; ring
          _ ≤ 3 * equilTerm W' τ' k + equilTerm W' τ' k := add_le_add_right hk_le_term _
          _ = 4 * equilTime hn W' τ' := by rw [hk_eq]; ring

private lemma computeBatchAnyExpectedTimeENN_le_four_mul {n : ℕ} (hn : 0 < n)
    {d : AsyncSchedule n} {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i) (S : ℕ) :
    computeBatchAnyExpectedTimeENN hn d S ≤
      4 * equilTime hn
        ((S : ℝ≥0∞) + ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ))) τ :=
  (computeBatchAnyExpectedTimeENN_le_four_mul_sort hn hd S).trans
    (mul_le_mul_of_nonneg_left (equilTime_sort_le hn _ τ) zero_le)
/-- Bridge between `ENNReal` and `ℝ` expected completion times when finite. -/
theorem toReal_computeBatchAnyExpectedTimeENN_eq {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (S : ℕ) (hne : computeBatchAnyExpectedTimeENN hn d S ≠ ⊤) :
    (computeBatchAnyExpectedTimeENN hn d S).toReal = computeBatchAnyExpectedTime hn d S := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · rw [computeBatchAnyExpectedTimeENN_of_pos hn d hS,
      computeBatchAnyExpectedTime_of_pos hn d hS]
    rw [computeBatchAnyExpectedTimeENN_of_pos hn d hS] at hne
    have hterms := (ENNReal.sum_lt_top.1 (lt_top_iff_ne_top.2 hne))
    rw [ENNReal.toReal_sum (fun st _ ↦ (hterms st (Finset.mem_univ st)).ne)]
    exact Finset.sum_congr rfl fun st _ ↦ ENNReal.toReal_mul
private lemma expectedTime_le_of_ennreal_bound {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (S : ℕ) (c W : ℝ) (hc : 0 ≤ c) (hW : 0 ≤ W) {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    (henn : computeBatchAnyExpectedTimeENN hn d S ≤
      ENNReal.ofReal c * equilTime hn (ENNReal.ofReal W) (fun i ↦ ENNReal.ofReal (τ i))) :
    computeBatchAnyExpectedTime hn d S ≤ c * equilTimeReal hn W τ := by
  rw [equilTime_ofReal hn hW hτ, ← ENNReal.ofReal_mul hc] at henn
  have hne : computeBatchAnyExpectedTimeENN hn d S ≠ ⊤ :=
    (lt_of_le_of_lt henn ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hne, toReal_computeBatchAnyExpectedTimeENN_eq hn d S hne] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (equilTimeReal_nonneg hn hW hτ))).1 henn
private lemma ofReal_couponWorkload (n S : ℕ) :
    (S : ℝ≥0∞) + ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) =
      ENNReal.ofReal (couponWorkload n S) := by
  rw [couponWorkload_def, ENNReal.ofReal_add (Nat.cast_nonneg S) (min_mul_log_min_nat_nonneg S n),
    ENNReal.ofReal_natCast]
/-- Theorem 6 (`\label{thm:compute_batch}`, `\eqref{eq:COVSRDFTGtaGOfFWmaO}`): expected wall-clock
completion time of `ComputeBatchAnySampling` in `ℝ≥0∞` under arbitrary worker schedules bounded
by `τ : Fin n → ℝ≥0∞`. -/
theorem computeBatchAny_expectedTimeENN_le {n : ℕ} (hn : 0 < n) {d : AsyncSchedule n}
    {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i) (S : ℕ) :
    computeBatchAnyExpectedTimeENN hn d S ≤
      12 * equilTime hn
        ((S : ℝ≥0∞) + ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ))) τ :=
  (computeBatchAnyExpectedTimeENN_le_four_mul hn hd S).trans
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
/-- Theorem 6 (`\label{thm:compute_batch}`, `\eqref{eq:COVSRDFTGtaGOfFWmaO}`): expected wall-clock
completion time of `ComputeBatchAnySampling` in `ℝ` for positive finite worker bounds `τ i > 0`. -/
theorem computeBatchAny_expectedTime_le {n : ℕ} (hn : 0 < n) {d : AsyncSchedule n}
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ ENNReal.ofReal (τ i)) (S : ℕ) :
    computeBatchAnyExpectedTime hn d S ≤
      12 * equilTimeReal hn
        ((S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) τ := by
  have henn := computeBatchAny_expectedTimeENN_le hn hd S
  rw [ofReal_couponWorkload, show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num] at henn
  exact (expectedTime_le_of_ennreal_bound hn d S 12 (couponWorkload n S) (by norm_num)
    (couponWorkload_nonneg n S) hτ henn).trans_eq (by rw [couponWorkload_def])
/-- Finiteness of `computeBatchAnyExpectedTimeENN` when worker times are bounded by `c * τ i`
with `0 < τ i < ∞`. -/
theorem computeBatchAnyExpectedTimeENN_ne_top {n : ℕ} (hn : 0 < n) {d : AsyncSchedule n}
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) {c : ℝ} (hc : 0 < c)
    (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ ENNReal.ofReal (c * τ i)) (S : ℕ) :
    computeBatchAnyExpectedTimeENN hn d S ≠ ⊤ := by
  have henn := computeBatchAny_expectedTimeENN_le hn (τ := fun i ↦ ENNReal.ofReal (c * τ i)) hd S
  rw [ofReal_couponWorkload, equilTime_ofReal hn (couponWorkload_nonneg n S)
    (fun i ↦ mul_pos hc (hτ i)), show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)] at henn
  exact (lt_of_le_of_lt henn ENNReal.ofReal_lt_top).ne
/-- Theorem 1 (`\label{thm:full_grad_time}`, `\eqref{eq:EfEPFSGXiRSAUaS}`): expected wall-clock
completion time of `ComputeGradient` (Algorithm 2) in `ℝ≥0∞`. -/
theorem computeGradient_expectedTimeENN_le {n : ℕ} (hn : 0 < n) {d : AsyncSchedule n}
    {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i) (m : ℕ) :
    computeBatchAnyExpectedTimeENN hn d m ≤
      12 * equilTime hn
        ((m : ℝ≥0∞) + ENNReal.ofReal (((min m n : ℕ) : ℝ) * Real.log ((min m n : ℕ) : ℝ))) τ :=
  computeBatchAny_expectedTimeENN_le hn hd m

/-- Theorem 1 (`\label{thm:full_grad_time}`, `\eqref{eq:EfEPFSGXiRSAUaS}`): expected wall-clock
completion time of `ComputeGradient` (Algorithm 2) in `ℝ`. -/
theorem computeGradient_expectedTime_le {n : ℕ} (hn : 0 < n) {d : AsyncSchedule n}
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ ENNReal.ofReal (τ i)) (m : ℕ) :
    computeBatchAnyExpectedTime hn d m ≤
      12 * equilTimeReal hn
        ((m : ℝ) + ((min m n : ℕ) : ℝ) * Real.log ((min m n : ℕ) : ℝ)) τ :=
  computeBatchAny_expectedTime_le hn hτ hd m
/-- Theorem 1 under Assumption 1 (`IsLargeDataset m n`) on sorted
worker bounds `τ ∘ Tuple.sort τ`. -/
theorem computeGradient_expectedTimeENN_le_sort_of_isLargeDataset {n m : ℕ} (hn : 0 < n)
    (hlarge : IsLargeDataset m n) {d : AsyncSchedule n} {τ : Fin n → ℝ≥0∞}
    (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i) :
    computeBatchAnyExpectedTimeENN hn d m ≤ 12 * equilTime hn (m : ℝ≥0∞) (τ ∘ Tuple.sort τ) := by
  have hlog_le : ENNReal.ofReal (((min m n : ℕ) : ℝ) * Real.log ((min m n : ℕ) : ℝ)) ≤
      (m : ℝ≥0∞) :=
    (ENNReal.ofReal_le_ofReal (min_mul_log_min_le_of_isLargeDataset hlarge)).trans_eq
      (ENNReal.ofReal_natCast m)
  calc computeBatchAnyExpectedTimeENN hn d m
      ≤ 4 * equilTime hn ((m : ℝ≥0∞) +
          ENNReal.ofReal (((min m n : ℕ) : ℝ) * Real.log ((min m n : ℕ) : ℝ)))
          (τ ∘ Tuple.sort τ) := computeBatchAnyExpectedTimeENN_le_four_mul_sort hn hd m
    _ ≤ 4 * equilTime hn (2 * (m : ℝ≥0∞)) (τ ∘ Tuple.sort τ) :=
        mul_le_mul_of_nonneg_left (equilTime_mono_S hn
          ((add_le_add_right hlog_le _).trans_eq (two_mul _).symm) _) zero_le
    _ ≤ 4 * (2 * equilTime hn (m : ℝ≥0∞) (τ ∘ Tuple.sort τ)) :=
        mul_le_mul_of_nonneg_left (equilTime_two_mul_le hn (m : ℝ≥0∞) _) zero_le
    _ = 8 * equilTime hn (m : ℝ≥0∞) (τ ∘ Tuple.sort τ) := by ring
    _ ≤ 12 * equilTime hn (m : ℝ≥0∞) (τ ∘ Tuple.sort τ) :=
        mul_le_mul_of_nonneg_right (by norm_num) zero_le
/-- Theorem 1 under Assumption 1 (`IsLargeDataset m n`):
`ComputeGradient` finishes in expected time `≤ 12 * equilTime hn m τ` in `ℝ≥0∞`. -/
theorem computeGradient_expectedTimeENN_le_of_isLargeDataset {n m : ℕ} (hn : 0 < n)
    (hlarge : IsLargeDataset m n) {d : AsyncSchedule n} {τ : Fin n → ℝ≥0∞}
    (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ τ i) :
    computeBatchAnyExpectedTimeENN hn d m ≤ 12 * equilTime hn (m : ℝ≥0∞) τ :=
  (computeGradient_expectedTimeENN_le_sort_of_isLargeDataset hn hlarge hd).trans
    (mul_le_mul_of_nonneg_left (equilTime_sort_le hn (m : ℝ≥0∞) τ) zero_le)
/-- Theorem 1 under Assumption 1 (`IsLargeDataset m n`):
`ComputeGradient` finishes in expected time `≤ 12 * equilTimeReal hn m τ` in `ℝ`. -/
theorem computeGradient_expectedTime_le_of_isLargeDataset {n m : ℕ} (hn : 0 < n)
    (hlarge : IsLargeDataset m n) {d : AsyncSchedule n} {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ ENNReal.ofReal (τ i)) :
    computeBatchAnyExpectedTime hn d m ≤ 12 * equilTimeReal hn (m : ℝ) τ := by
  have henn := computeGradient_expectedTimeENN_le_of_isLargeDataset hn hlarge hd
  rw [← ENNReal.ofReal_natCast m, show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num] at henn
  exact expectedTime_le_of_ennreal_bound hn d m 12 m (by norm_num) (Nat.cast_nonneg m) hτ henn
/-- Theorem 8: expected wall-clock completion time of
`ComputeBatchDifferenceAnySampling` (Algorithm 8) in `ℝ≥0∞` under difference schedules
`d i q ≤ 2 * τ i`. -/
theorem computeBatchDiffAny_expectedTimeENN_le {n : ℕ} (hn : 0 < n) {d : AsyncSchedule n}
    {τ : Fin n → ℝ≥0∞} (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ 2 * τ i) (S : ℕ) :
    computeBatchAnyExpectedTimeENN hn d S ≤
      24 * equilTime hn
        ((S : ℝ≥0∞) + ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ))) τ := by
  have h1 := computeBatchAny_expectedTimeENN_le hn (τ := fun i ↦ 2 * τ i) hd S
  rw [equilTime_const_mul_tau hn _ (by norm_num) (by norm_num) τ] at h1
  exact h1.trans_eq (by ring)
/-- Theorem 8: expected wall-clock completion time of
`ComputeBatchDifferenceAnySampling` (Algorithm 8) in `ℝ` under difference schedules
`d i q ≤ ENNReal.ofReal (2 * τ i)`. -/
theorem computeBatchDiffAny_expectedTime_le {n : ℕ} (hn : 0 < n) {d : AsyncSchedule n}
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    (hd : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ ENNReal.ofReal (2 * τ i)) (S : ℕ) :
    computeBatchAnyExpectedTime hn d S ≤
      24 * equilTimeReal hn
        ((S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) τ := by
  have hd' : ∀ i : Fin n, ∀ q : ℕ, d i q ≤ 2 * ENNReal.ofReal (τ i) := fun i q ↦
    (hd i q).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num),
      ← show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num])
  have henn := computeBatchDiffAny_expectedTimeENN_le hn hd' S
  rw [ofReal_couponWorkload, show (24 : ℝ≥0∞) = ENNReal.ofReal 24 by norm_num] at henn
  exact (expectedTime_le_of_ennreal_bound hn d S 24 (couponWorkload n S) (by norm_num)
    (couponWorkload_nonneg n S) hτ henn).trans_eq (by rw [couponWorkload_def])
end Papers.arxiv_2405_15545
