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

public import Papers.arxiv_2405_15545.BatchCollection
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Stochastic Markov Execution Model for Asynchronous Batch Collection

Genuine finite-state Markov execution model for `ComputeGradient` (Algorithm 2),
`ComputeBatchAnySampling` (Algorithm 6), and `ComputeBatchDifferenceAnySampling` (Algorithm 8)
under asynchronous worker schedules, together with exact sample-path correctness and sorting
monotonicity of `equilTime` / `equilTimeReal` under standard Lean axioms. (The stopped
coupon-collector supermartingale and expected wall-clock completion-time theorems live in
`Papers.arxiv_2405_15545.AsyncCollectionTime`.)

## Main declarations

* **Execution states & Markov transitions**: `Papers.arxiv_2405_15545.BatchCtrlState`,
  `Papers.arxiv_2405_15545.BatchExecState`, `Papers.arxiv_2405_15545.ctrlTime`,
  `Papers.arxiv_2405_15545.nextWorker`, `Papers.arxiv_2405_15545.batchCtrlStep`,
  `Papers.arxiv_2405_15545.batchCtrlPMF`, `Papers.arxiv_2405_15545.batchExecStep`,
  `Papers.arxiv_2405_15545.batchExecPMF`, `Papers.arxiv_2405_15545.computeBatchAnyExec`,
  `Papers.arxiv_2405_15545.computeBatchAnyTimePMF`,
  `Papers.arxiv_2405_15545.computeBatchAnyExpectedTimeENN`,
  `Papers.arxiv_2405_15545.computeBatchAnyExpectedTime`.
* **Sample-path correctness & sorting invariance**:
  `Papers.arxiv_2405_15545.eq_univ_of_mem_support_batchCtrlPMF`,
  `Papers.arxiv_2405_15545.fst_eq_of_mem_support_computeBatchAnyExec`,
  `Papers.arxiv_2405_15545.comp_perm_eq_of_monotone`,
  `Papers.arxiv_2405_15545.equilTime_sort_le`,
  `Papers.arxiv_2405_15545.equilTimeReal_sort_le`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545v1`):
* `\label{algorithm:ga_asynch_main_new}`,
  `\label{algorithm:ga_asynch_main_new_full_diff}`: `BatchCtrlState`, `BatchExecState`,
  `batchCtrlStep`, `batchCtrlPMF`, `batchExecStep`, `batchExecPMF`, `computeBatchAnyExec`,
  `fst_eq_of_mem_support_computeBatchAnyExec`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_15545

/-- Uniform probability mass function on a nonempty finite set `R : Finset α`. -/
noncomputable def uniformFinsetPMF {α : Type*} [Fintype α] [DecidableEq α]
    (R : Finset α) (hR : R.Nonempty) : PMF α :=
  PMF.ofFintype (fun a ↦ if a ∈ R then (R.card : ℝ≥0∞)⁻¹ else 0) (by
    rw [Finset.sum_ite, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      nsmul_eq_mul, Finset.sum_const_zero, add_zero,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hR.card_pos.ne') (ENNReal.natCast_ne_top _)])

@[simp, grind =]
theorem uniformFinsetPMF_apply {α : Type*} [Fintype α] [DecidableEq α]
    (R : Finset α) (hR : R.Nonempty) (a : α) :
    uniformFinsetPMF R hR a = if a ∈ R then (R.card : ℝ≥0∞)⁻¹ else 0 := by rfl

theorem mem_support_uniformFinsetPMF {α : Type*} [Fintype α] [DecidableEq α]
    (R : Finset α) (hR : R.Nonempty) (a : α) :
    a ∈ (uniformFinsetPMF R hR).support ↔ a ∈ R := by
  rw [PMF.mem_support_iff, uniformFinsetPMF_apply]; split_ifs with ha
  · exact iff_of_true (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) ha
  · exact iff_of_false (not_not_intro rfl) ha

/-- Control state of `ComputeBatchAnySampling` on `n` workers and `S` batch slots. -/
@[ext] structure BatchCtrlState (n S : ℕ) where
  /-- Set of batch slot indices in `Fin S` completed so far. -/
  M : Finset (Fin S)
  /-- Currently assigned batch slot index in `Fin S` for each worker `i : Fin n`. -/
  task : Fin n → Fin S
  /-- Number of task completions performed so far by each worker `i : Fin n`. -/
  cnt : Fin n → Fin (n * S + 1)
deriving DecidableEq, Fintype

/-- Full execution state pairing `BatchCtrlState n S` with the accumulated gradient vector `acc`. -/
@[ext] structure BatchExecState (E : Type*) (n S : ℕ) where
  /-- Discrete worker/slot control state. -/
  ctrl : BatchCtrlState n S
  /-- Accumulated minibatch vector in `E`. -/
  acc : E

/-- Wall-clock timestamp of control state `st` under asynchronous schedule `d : AsyncSchedule n`. -/
noncomputable def ctrlTime {n S : ℕ} (d : AsyncSchedule n) (st : BatchCtrlState n S) : ℝ≥0∞ :=
  Finset.univ.sup fun i : Fin n ↦ workerCompletionTime d i (st.cnt i).1

theorem ctrlTime_def {n S : ℕ} (d : AsyncSchedule n) (st : BatchCtrlState n S) :
    ctrlTime d st = Finset.univ.sup fun i : Fin n ↦ workerCompletionTime d i (st.cnt i).1 := by
  rfl

/-- Each worker's current completion time is bounded above by `ctrlTime d st`. -/
theorem workerCompletionTime_le_ctrlTime {n S : ℕ} (d : AsyncSchedule n)
    (st : BatchCtrlState n S) (i : Fin n) :
    workerCompletionTime d i (st.cnt i).1 ≤ ctrlTime d st :=
  Finset.le_sup (f := fun j : Fin n ↦ workerCompletionTime d j (st.cnt j).1) (Finset.mem_univ i)

/-- Earliest next-completion worker index `w : Fin n` (breaking ties by smallest index). -/
noncomputable def nextWorker {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (st : BatchCtrlState n S) : Fin n :=
  let tmin := Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    fun i : Fin n ↦ workerCompletionTime d i ((st.cnt i).1 + 1)
  have hne : (Finset.univ.filter fun i : Fin n ↦
      workerCompletionTime d i ((st.cnt i).1 + 1) = tmin).Nonempty := by
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
      fun i : Fin n ↦ workerCompletionTime d i ((st.cnt i).1 + 1)
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw.symm⟩⟩
  (Finset.univ.filter fun i : Fin n ↦
    workerCompletionTime d i ((st.cnt i).1 + 1) = tmin).min' hne

/-- `nextWorker hn d st` attains the minimum next-task completion time across all workers. -/
theorem nextWorker_le {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (st : BatchCtrlState n S) (i : Fin n) :
    workerCompletionTime d (nextWorker hn d st) ((st.cnt (nextWorker hn d st)).1 + 1) ≤
      workerCompletionTime d i ((st.cnt i).1 + 1) := by
  dsimp only [nextWorker]
  set tmin := Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    fun j : Fin n ↦ workerCompletionTime d j ((st.cnt j).1 + 1)
  have hne : (Finset.univ.filter fun j : Fin n ↦
      workerCompletionTime d j ((st.cnt j).1 + 1) = tmin).Nonempty := by
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
      fun j : Fin n ↦ workerCompletionTime d j ((st.cnt j).1 + 1)
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw.symm⟩⟩
  exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2.trans_le
    (Finset.inf'_le _ (Finset.mem_univ i))

/-- Saturating increment on `Fin (B + 1)`. -/
@[expose] def nextCnt {B : ℕ} (c : Fin (B + 1)) : Fin (B + 1) :=
  if h : c.1 + 1 < B + 1 then ⟨c.1 + 1, h⟩ else c

/-- When `c.1 < B`, `(nextCnt c).1 = c.1 + 1`. -/
theorem nextCnt_val_of_lt {B : ℕ} {c : Fin (B + 1)} (hc : c.1 < B) :
    (nextCnt c).1 = c.1 + 1 := by simp [nextCnt, show c.1 + 1 < B + 1 by omega]

/-- Initial control distribution of `ComputeBatchAnySampling` (`Line 4`: each worker draws a slot
uniformly from `Fin S`). -/
noncomputable def batchCtrlInitPMF {n S : ℕ} (hS : 0 < S) :
    PMF (BatchCtrlState n S) :=
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  (uniformFinsetPMF Finset.univ Finset.univ_nonempty).map fun task₀ : Fin n → Fin S ↦
    { M := ∅, task := task₀, cnt := fun _ ↦ 0 }

theorem batchCtrlInitPMF_def {n S : ℕ} (hS : 0 < S) :
    batchCtrlInitPMF (n := n) hS =
      (have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
      (uniformFinsetPMF Finset.univ Finset.univ_nonempty).map fun task₀ : Fin n → Fin S ↦
        { M := ∅, task := task₀, cnt := fun _ ↦ 0 }) := by rfl

/-- Single-step Markov transition of `ComputeBatchAnySampling` (`Lines 5–12` of Algorithm 6). -/
noncomputable def batchCtrlStep {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (st : BatchCtrlState n S) : PMF (BatchCtrlState n S) :=
  if _hdone : st.M = Finset.univ then PMF.pure st
  else
    let w := nextWorker hn d st
    let M' := insert (st.task w) st.M
    let cnt' := Function.update st.cnt w (nextCnt (st.cnt w))
    if hM' : M' = Finset.univ then
      PMF.pure { M := M', task := st.task, cnt := cnt' }
    else
      have hne : (Finset.univ \ M').Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hM'; ext x
        simp only [Finset.mem_univ, iff_true]; by_contra hx
        exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩)
      (uniformFinsetPMF (Finset.univ \ M') hne).map fun j ↦
        { M := M', task := Function.update st.task w j, cnt := cnt' }

theorem batchCtrlStep_def {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (st : BatchCtrlState n S) :
    batchCtrlStep hn d st =
      if _hdone : st.M = Finset.univ then PMF.pure st
      else
        let w := nextWorker hn d st
        let M' := insert (st.task w) st.M
        let cnt' := Function.update st.cnt w (nextCnt (st.cnt w))
        if hM' : M' = Finset.univ then
          PMF.pure { M := M', task := st.task, cnt := cnt' }
        else
          have hne : (Finset.univ \ M').Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hM'; ext x
            simp only [Finset.mem_univ, iff_true]; by_contra hx
            exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩)
          (uniformFinsetPMF (Finset.univ \ M') hne).map fun j ↦
            { M := M', task := Function.update st.task w j, cnt := cnt' } := by rfl

theorem batchCtrlStep_eq_of_mem_support_of_eq_univ {n S : ℕ} {hn : 0 < n} {d : AsyncSchedule n}
    {st st' : BatchCtrlState n S} (hM : st.M = Finset.univ)
    (hs : st' ∈ (batchCtrlStep hn d st).support) : st' = st := by
  dsimp only [batchCtrlStep] at hs; rw [dite_eq_left hM, PMF.mem_support_pure_iff] at hs; exact hs

/-- `s`-step Markov evolution of `batchCtrlStep`. -/
noncomputable def batchCtrlRun {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n) :
    ℕ → BatchCtrlState n S → PMF (BatchCtrlState n S)
  | 0, st => PMF.pure st
  | s + 1, st => (batchCtrlStep hn d st).bind (batchCtrlRun hn d s)

@[simp] theorem batchCtrlRun_zero {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (st : BatchCtrlState n S) : batchCtrlRun hn d 0 st = PMF.pure st := by rfl

@[simp] theorem batchCtrlRun_succ {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n) (s : ℕ)
    (st : BatchCtrlState n S) :
    batchCtrlRun hn d (s + 1) st = (batchCtrlStep hn d st).bind (batchCtrlRun hn d s) := by rfl

/-- Terminal control state distribution after `n * S` steps of `ComputeBatchAnySampling`. -/
noncomputable def batchCtrlPMF {n S : ℕ} (hn : 0 < n) (hS : 0 < S) (d : AsyncSchedule n) :
    PMF (BatchCtrlState n S) :=
  (batchCtrlInitPMF hS).bind (batchCtrlRun hn d (n * S))

theorem batchCtrlPMF_def {n S : ℕ} (hn : 0 < n) (hS : 0 < S) (d : AsyncSchedule n) :
    batchCtrlPMF hn hS d = (batchCtrlInitPMF hS).bind (batchCtrlRun hn d (n * S)) := by rfl

/-- Initial full execution distribution (`g = 0`, `M = ∅`). -/
noncomputable def batchExecInitPMF {E : Type*} [Zero E] {n S : ℕ} (hS : 0 < S) :
    PMF (BatchExecState E n S) :=
  (batchCtrlInitPMF hS).map fun c ↦ { ctrl := c, acc := 0 }

/-- Single-step transition of `ComputeBatchAnySampling` updating control state and `acc : E`. -/
noncomputable def batchExecStep {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m S : ℕ}
    (hn : 0 < n) (d : AsyncSchedule n) (σ : Fin S → Fin m) (v : Fin m → E)
    (st : BatchExecState E n S) : PMF (BatchExecState E n S) :=
  if _hdone : st.ctrl.M = Finset.univ then PMF.pure st
  else
    let w := nextWorker hn d st.ctrl
    let p := st.ctrl.task w
    let M' := insert p st.ctrl.M
    let cnt' := Function.update st.ctrl.cnt w (nextCnt (st.ctrl.cnt w))
    let acc' := if p ∈ st.ctrl.M then st.acc else st.acc + (S : ℝ)⁻¹ • v (σ p)
    if hM' : M' = Finset.univ then
      PMF.pure { ctrl := { M := M', task := st.ctrl.task, cnt := cnt' }, acc := acc' }
    else
      have hne : (Finset.univ \ M').Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hM'; ext x
        simp only [Finset.mem_univ, iff_true]; by_contra hx
        exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩)
      (uniformFinsetPMF (Finset.univ \ M') hne).map fun j ↦
        { ctrl := { M := M', task := Function.update st.ctrl.task w j, cnt := cnt' }, acc := acc' }

/-- `s`-step full execution evolution of `ComputeBatchAnySampling`. -/
noncomputable def batchExecRun {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m S : ℕ}
    (hn : 0 < n) (d : AsyncSchedule n) (σ : Fin S → Fin m) (v : Fin m → E) :
    ℕ → BatchExecState E n S → PMF (BatchExecState E n S)
  | 0, st => PMF.pure st
  | s + 1, st => (batchExecStep hn d σ v st).bind (batchExecRun hn d σ v s)

/-- Terminal full execution distribution of `ComputeBatchAnySampling` (`n * S` steps). -/
noncomputable def batchExecPMF {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m S : ℕ}
    (hn : 0 < n) (hS : 0 < S) (d : AsyncSchedule n) (σ : Fin S → Fin m) (v : Fin m → E) :
    PMF (BatchExecState E n S) :=
  (batchExecInitPMF hS).bind (batchExecRun hn d σ v (n * S))

private lemma batchExecStep_map_ctrl {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m S : ℕ}
    (hn : 0 < n) (d : AsyncSchedule n) (σ : Fin S → Fin m) (v : Fin m → E)
    (st : BatchExecState E n S) :
    (batchExecStep hn d σ v st).map BatchExecState.ctrl = batchCtrlStep hn d st.ctrl := by
  dsimp only [batchExecStep, batchCtrlStep]
  split_ifs <;> simp [PMF.map, PMF.pure_bind, PMF.bind_bind, Function.comp_def]

private lemma batchExecRun_map_ctrl {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m S : ℕ}
    (hn : 0 < n) (d : AsyncSchedule n) (σ : Fin S → Fin m) (v : Fin m → E) :
    ∀ (s : ℕ) (st : BatchExecState E n S),
      (batchExecRun hn d σ v s st).map BatchExecState.ctrl = batchCtrlRun hn d s st.ctrl
  | 0, st => by simp [batchExecRun, batchCtrlRun, PMF.map, PMF.pure_bind]
  | s + 1, st => by
    rw [batchExecRun, batchCtrlRun, PMF.map_bind, ← batchExecStep_map_ctrl hn d σ v st,
      PMF.bind_map]
    exact congrArg _ (funext fun st' ↦ batchExecRun_map_ctrl hn d σ v s st')

/-- Projection of `batchExecPMF` onto `BatchCtrlState n S` equals `batchCtrlPMF`. -/
theorem batchExecPMF_map_ctrl {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m S : ℕ}
    (hn : 0 < n) (hS : 0 < S) (d : AsyncSchedule n) (σ : Fin S → Fin m) (v : Fin m → E) :
    (batchExecPMF hn hS d σ v).map BatchExecState.ctrl = batchCtrlPMF hn hS d := by
  rw [batchExecPMF, batchCtrlPMF, batchExecInitPMF, PMF.map_bind, PMF.bind_map]
  exact congrArg _ (funext fun c ↦ batchExecRun_map_ctrl hn d σ v (n * S) { ctrl := c, acc := 0 })

/-- Combined `(output vector, wall-clock completion time)` distribution of `ComputeBatchAnySampling`
for any batch size `S : ℕ` (including `S = 0`). -/
noncomputable def computeBatchAnyExec {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (hn : 0 < n) (d : AsyncSchedule n) (S : ℕ) (σ : Fin S → Fin m) (v : Fin m → E) :
    PMF (E × ℝ≥0∞) :=
  if hS : 0 < S then (batchExecPMF hn hS d σ v).map fun st ↦ (st.acc, ctrlTime d st.ctrl)
  else PMF.pure (0, 0)

/-- Wall-clock completion-time distribution of `ComputeBatchAnySampling` for any `S : ℕ`. -/
noncomputable def computeBatchAnyTimePMF {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n) (S : ℕ) :
    PMF ℝ≥0∞ :=
  if hS : 0 < S then (batchCtrlPMF hn hS d).map (ctrlTime d) else PMF.pure 0

theorem computeBatchAnyTimePMF_of_pos {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n) {S : ℕ}
    (hS : 0 < S) :
    computeBatchAnyTimePMF hn d S = (batchCtrlPMF hn hS d).map (ctrlTime d) := by
  dsimp only [computeBatchAnyTimePMF]; rw [dite_eq_left hS]

@[simp] theorem computeBatchAnyTimePMF_zero {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n) :
    computeBatchAnyTimePMF hn d 0 = PMF.pure 0 := by
  dsimp only [computeBatchAnyTimePMF]; rw [dite_eq_right (Nat.not_lt_zero 0)]

/-- The time marginal of `computeBatchAnyExec` equals `computeBatchAnyTimePMF`. -/
theorem computeBatchAnyExec_map_snd {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (hn : 0 < n) (d : AsyncSchedule n) (S : ℕ) (σ : Fin S → Fin m) (v : Fin m → E) :
    (computeBatchAnyExec hn d S σ v).map Prod.snd = computeBatchAnyTimePMF hn d S := by
  dsimp only [computeBatchAnyExec, computeBatchAnyTimePMF]; split_ifs with hS
  · rw [PMF.map_comp, ← batchExecPMF_map_ctrl hn hS d σ v, PMF.map_comp]; rfl
  · simp [PMF.map, PMF.pure_bind]

/-- Genuine expected wall-clock completion time of `ComputeBatchAnySampling` in `ℝ≥0∞`. -/
noncomputable def computeBatchAnyExpectedTimeENN {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (S : ℕ) : ℝ≥0∞ :=
  if hS : 0 < S then ∑ st : BatchCtrlState n S, batchCtrlPMF hn hS d st * ctrlTime d st else 0

theorem computeBatchAnyExpectedTimeENN_of_pos {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n) {S : ℕ}
    (hS : 0 < S) :
    computeBatchAnyExpectedTimeENN hn d S =
      ∑ st : BatchCtrlState n S, batchCtrlPMF hn hS d st * ctrlTime d st := by
  dsimp only [computeBatchAnyExpectedTimeENN]; rw [dite_eq_left hS]

@[simp] theorem computeBatchAnyExpectedTimeENN_zero {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n) :
    computeBatchAnyExpectedTimeENN hn d 0 = 0 := by
  dsimp only [computeBatchAnyExpectedTimeENN]; rw [dite_eq_right (Nat.not_lt_zero 0)]

/-- Genuine expected wall-clock completion time of `ComputeBatchAnySampling` in `ℝ`. -/
noncomputable def computeBatchAnyExpectedTime {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (S : ℕ) : ℝ :=
  if hS : 0 < S then
    ∑ st : BatchCtrlState n S, (batchCtrlPMF hn hS d st).toReal * (ctrlTime d st).toReal
  else 0

theorem computeBatchAnyExpectedTime_of_pos {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n) {S : ℕ}
    (hS : 0 < S) :
    computeBatchAnyExpectedTime hn d S =
      ∑ st : BatchCtrlState n S, (batchCtrlPMF hn hS d st).toReal * (ctrlTime d st).toReal := by
  dsimp only [computeBatchAnyExpectedTime]; rw [dite_eq_left hS]

@[simp] theorem computeBatchAnyExpectedTime_zero {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n) :
    computeBatchAnyExpectedTime hn d 0 = 0 := by
  dsimp only [computeBatchAnyExpectedTime]; rw [dite_eq_right (Nat.not_lt_zero 0)]

theorem computeBatchAnyExpectedTime_nonneg {n : ℕ} (hn : 0 < n) (d : AsyncSchedule n) (S : ℕ) :
    0 ≤ computeBatchAnyExpectedTime hn d S := by
  dsimp only [computeBatchAnyExpectedTime]; split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

/-- Structural characterization of one-step transitions in the support of `batchCtrlStep`. -/
theorem batchCtrlStep_support_props {n S : ℕ} {hn : 0 < n} {d : AsyncSchedule n}
    {st st' : BatchCtrlState n S} (hM : st.M ≠ Finset.univ)
    (hs : st' ∈ (batchCtrlStep hn d st).support) :
    st'.M = insert (st.task (nextWorker hn d st)) st.M ∧
      st'.cnt = Function.update st.cnt (nextWorker hn d st)
        (nextCnt (st.cnt (nextWorker hn d st))) ∧
      ∀ i : Fin n, i ≠ nextWorker hn d st → st'.task i = st.task i := by
  dsimp only [batchCtrlStep] at hs; split_ifs at hs with hdone hM'
  · exact absurd hdone hM
  · rw [PMF.mem_support_pure_iff] at hs; rw [hs]; exact ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  · rw [PMF.mem_support_map_iff] at hs; rcases hs with ⟨j, _, rfl⟩
    exact ⟨rfl, rfl, fun _ hi ↦ Function.update_of_ne hi _ _⟩

/-- Worker completion counts increase by `0` or `1` in each `batchCtrlStep` transition. -/
theorem batchCtrlStep_cnt_bounds {n S : ℕ} {hn : 0 < n} {d : AsyncSchedule n}
    {st st' : BatchCtrlState n S} (hs : st' ∈ (batchCtrlStep hn d st).support) (i : Fin n) :
    (st.cnt i).1 ≤ (st'.cnt i).1 ∧ (st'.cnt i).1 ≤ (st.cnt i).1 + 1 := by
  by_cases hM : st.M = Finset.univ
  · dsimp only [batchCtrlStep] at hs; rw [dite_eq_left hM, PMF.mem_support_pure_iff] at hs
    rw [hs]; omega
  · obtain ⟨_, hcnt_eq, _⟩ := batchCtrlStep_support_props hM hs; rw [hcnt_eq]
    by_cases hiw : i = nextWorker hn d st
    · rw [hiw, Function.update_self]; dsimp [nextCnt]
      split_ifs with hlt
      · exact ⟨Nat.le_succ _, le_rfl⟩
      · exact ⟨le_rfl, Nat.le_succ _⟩
    · rw [Function.update_of_ne hiw]; omega

private def batchPotential {n S : ℕ} (st : BatchCtrlState n S) : ℕ :=
  n * (S - st.M.card) + (Finset.univ.filter fun i : Fin n ↦ st.task i ∈ st.M).card

private lemma batchPotential_step_lt {n S : ℕ} {hn : 0 < n} {d : AsyncSchedule n}
    {st st' : BatchCtrlState n S} (hM : st.M ≠ Finset.univ)
    (hstep : st' ∈ (batchCtrlStep hn d st).support) :
    st'.M = Finset.univ ∨ batchPotential st' + 1 ≤ batchPotential st := by
  by_cases hM'_univ : st'.M = Finset.univ
  · exact Or.inl hM'_univ
  · right
    obtain ⟨hM'_eq, _, htask_ne⟩ := batchCtrlStep_support_props hM hstep
    set w := nextWorker hn d st; set p := st.task w
    have htask_w : st'.task w ∉ st'.M := by
      dsimp only [batchCtrlStep] at hstep; rw [dite_eq_right hM] at hstep
      split_ifs at hstep with hM'
      · rw [PMF.mem_support_pure_iff] at hstep; subst hstep; exact absurd hM' hM'_univ
      · rw [PMF.mem_support_map_iff] at hstep; rcases hstep with ⟨j, hj, rfl⟩
        rw [mem_support_uniformFinsetPMF] at hj; dsimp; rw [Function.update_self]
        exact (Finset.mem_sdiff.1 hj).2
    by_cases hp : p ∈ st.M
    · have hM'_same : st'.M = st.M := by rw [hM'_eq]; exact Finset.insert_eq_of_mem hp
      have hsub : (Finset.univ.filter fun i : Fin n ↦ st'.task i ∈ st'.M) ⊆
          (Finset.univ.filter fun i : Fin n ↦ st.task i ∈ st.M).erase w := by
        intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_erase, Finset.mem_filter]
        have hiw : i ≠ w := fun h ↦ htask_w (h ▸ hi.2)
        exact ⟨hiw, Finset.mem_univ i, htask_ne i hiw ▸ hM'_same ▸ hi.2⟩
      have hw_in : w ∈ Finset.univ.filter (fun i : Fin n ↦ st.task i ∈ st.M) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ w, hp⟩
      have hsub_le := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw_in, hM'_same] at hsub_le
      have hpos : 0 < (Finset.univ.filter fun i : Fin n ↦ st.task i ∈ st.M).card :=
        Finset.card_pos.2 ⟨w, hw_in⟩
      dsimp only [batchPotential]; rw [hM'_same]; omega
    · have hcard_M' : st'.M.card = st.M.card + 1 := by
        rw [hM'_eq, Finset.card_insert_of_notMem hp]
      have hcard_lt : st.M.card < S := by
        have hle := Finset.card_le_univ st.M; rw [Fintype.card_fin] at hle
        exact lt_of_le_of_ne hle fun heq ↦ hM (Finset.eq_univ_of_card st.M (by simpa using heq))
      have hsub : (Finset.univ.filter fun i : Fin n ↦ st'.task i ∈ st'.M) ⊆
          (Finset.univ.filter fun i : Fin n ↦ st.task i ∈ st.M) ∪ (Finset.univ.erase w) := by
        intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_union, Finset.mem_filter]
        by_cases hiw : i = w
        · exact absurd (hiw ▸ hi.2) htask_w
        · exact Or.inr (Finset.mem_erase.2 ⟨hiw, Finset.mem_univ i⟩)
      have hcard_I : (Finset.univ.filter fun i : Fin n ↦ st'.task i ∈ st'.M).card ≤
          (Finset.univ.filter fun i : Fin n ↦ st.task i ∈ st.M).card + (n - 1) := by
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
      dsimp only [batchPotential]; rw [hcard_M']
      have hmul : n * (S - (st.M.card + 1)) + n = n * (S - st.M.card) := by
        rw [show S - st.M.card = (S - (st.M.card + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega

private lemma batchExecStep_acc_inv {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m S : ℕ}
    {hn : 0 < n} {d : AsyncSchedule n} {σ : Fin S → Fin m} {v : Fin m → E}
    {st st' : BatchExecState E n S}
    (hinv : st.acc = (S : ℝ)⁻¹ • ∑ r ∈ st.ctrl.M, v (σ r))
    (hstep : st' ∈ (batchExecStep hn d σ v st).support) :
    st'.acc = (S : ℝ)⁻¹ • ∑ r ∈ st'.ctrl.M, v (σ r) := by
  dsimp only [batchExecStep] at hstep
  by_cases hM : st.ctrl.M = Finset.univ
  · split_ifs at hstep; rw [PMF.mem_support_pure_iff] at hstep; rwa [hstep]
  · set p := st.ctrl.task (nextWorker hn d st.ctrl)
    have hupd : (if p ∈ st.ctrl.M then st.acc else st.acc + (S : ℝ)⁻¹ • v (σ p)) =
        (S : ℝ)⁻¹ • ∑ r ∈ insert p st.ctrl.M, v (σ r) := by
      split_ifs with hp
      · rw [Finset.insert_eq_of_mem hp]; exact hinv
      · rw [Finset.sum_insert hp, smul_add, add_comm, hinv]
    by_cases hM' : insert p st.ctrl.M = Finset.univ
    · rw [dite_eq_right hM, dite_eq_left hM', PMF.mem_support_pure_iff] at hstep
      rw [hstep]; exact hupd
    · rw [dite_eq_right hM, dite_eq_right hM', PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨j, _, rfl⟩; exact hupd

private lemma batchCtrlRun_eq_of_eq_univ {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n) :
    ∀ (s : ℕ) {st st' : BatchCtrlState n S},
      st.M = Finset.univ → st' ∈ (batchCtrlRun hn d s st).support → st' = st
  | 0, _, _, _, h => by rw [batchCtrlRun, PMF.mem_support_pure_iff] at h; exact h
  | s + 1, st, st', hM, h => by
    rw [batchCtrlRun, PMF.mem_support_bind_iff] at h; rcases h with ⟨st₁, h1, h2⟩
    dsimp only [batchCtrlStep] at h1; rw [dite_eq_left hM, PMF.mem_support_pure_iff] at h1
    subst h1; exact batchCtrlRun_eq_of_eq_univ hn d s hM h2

private lemma batchCtrlRun_support {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n) :
    ∀ (s : ℕ) (st st' : BatchCtrlState n S),
      st' ∈ (batchCtrlRun hn d s st).support →
        (st'.M = Finset.univ ∨ batchPotential st' + s ≤ batchPotential st) ∧
        (∀ i : Fin n, (st'.cnt i).1 ≤ (st.cnt i).1 + s)
  | 0, st, st', h => by rw [batchCtrlRun, PMF.mem_support_pure_iff] at h; subst h; simp
  | s + 1, st, st', h => by
    rw [batchCtrlRun, PMF.mem_support_bind_iff] at h; rcases h with ⟨st₁, h1, h2⟩
    obtain ⟨hpot2, hcnt2⟩ := batchCtrlRun_support hn d s st₁ st' h2
    refine ⟨?_, fun i ↦ (hcnt2 i).trans (by have := (batchCtrlStep_cnt_bounds h1 i).2; omega)⟩
    rcases hpot2 with hdone | hpot2
    · exact Or.inl hdone
    · by_cases hM : st.M = Finset.univ
      · dsimp only [batchCtrlStep] at h1; rw [dite_eq_left hM, PMF.mem_support_pure_iff] at h1
        subst h1; exact Or.inl ((batchCtrlRun_eq_of_eq_univ hn d s hM h2) ▸ hM)
      · rcases batchPotential_step_lt hM h1 with h1_done | hpot1
        · exact Or.inl ((batchCtrlRun_eq_of_eq_univ hn d s h1_done h2) ▸ h1_done)
        · exact Or.inr (by omega)

/-- Every terminal control state in the support of `batchCtrlPMF` has `st.M = Finset.univ`. -/
theorem eq_univ_of_mem_support_batchCtrlPMF {n S : ℕ} {hn : 0 < n} {hS : 0 < S}
    {d : AsyncSchedule n} {st : BatchCtrlState n S} (hst : st ∈ (batchCtrlPMF hn hS d).support) :
    st.M = Finset.univ := by
  by_cases hM : st.M = Finset.univ
  · exact hM
  · exfalso
    rw [batchCtrlPMF, PMF.mem_support_bind_iff] at hst; rcases hst with ⟨st₀, h0, hrun⟩
    rw [batchCtrlInitPMF, PMF.mem_support_map_iff] at h0; rcases h0 with ⟨task₀, _, rfl⟩
    rcases (batchCtrlRun_support hn d (n * S) _ st hrun).1 with hdone | hpot
    · exact hM hdone
    · have hpot0 : batchPotential { M := ∅, task := task₀, cnt := fun _ ↦ 0 } = n * S := by
        simp [batchPotential]
      rw [hpot0] at hpot
      have hcard_lt : st.M.card < S := by
        have hle := Finset.card_le_univ st.M; rw [Fintype.card_fin] at hle
        exact lt_of_le_of_ne hle fun heq ↦ hM (Finset.eq_univ_of_card st.M (by simpa using heq))
      have hmul : n * 1 ≤ n * (S - st.M.card) := Nat.mul_le_mul_left n (by omega)
      dsimp only [batchPotential] at hpot; omega

/-- Every sample path in the support of `computeBatchAnyExec` outputs the exact target average
`(S : ℝ)⁻¹ • ∑ r : Fin S, v (σ r)`. -/
theorem fst_eq_of_mem_support_computeBatchAnyExec {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {n m : ℕ} (hn : 0 < n) (d : AsyncSchedule n) (S : ℕ) (σ : Fin S → Fin m) (v : Fin m → E)
    {out : E × ℝ≥0∞} (hout : out ∈ (computeBatchAnyExec hn d S σ v).support) :
    out.1 = (S : ℝ)⁻¹ • ∑ r : Fin S, v (σ r) := by
  dsimp only [computeBatchAnyExec] at hout; split_ifs at hout with hS
  · rw [PMF.mem_support_map_iff] at hout; rcases hout with ⟨st, hst, rfl⟩
    have hM : st.ctrl.M = Finset.univ := eq_univ_of_mem_support_batchCtrlPMF (by
      rw [← batchExecPMF_map_ctrl hn hS d σ v, PMF.mem_support_map_iff]; exact ⟨st, hst, rfl⟩)
    have hacc : ∀ (s : ℕ) (st₁ st₂ : BatchExecState E n S),
        st₁.acc = (S : ℝ)⁻¹ • ∑ r ∈ st₁.ctrl.M, v (σ r) →
        st₂ ∈ (batchExecRun hn d σ v s st₁).support →
        st₂.acc = (S : ℝ)⁻¹ • ∑ r ∈ st₂.ctrl.M, v (σ r) := by
      intro s; induction s with
      | zero => intro st₁ st₂ h1 h2; rw [batchExecRun, PMF.mem_support_pure_iff] at h2; rwa [h2]
      | succ s ih =>
        intro st₁ st₂ h1 h2; rw [batchExecRun, PMF.mem_support_bind_iff] at h2
        rcases h2 with ⟨st_mid, hm1, hm2⟩
        exact ih st_mid st₂ (batchExecStep_acc_inv h1 hm1) hm2
    rw [batchExecPMF, PMF.mem_support_bind_iff] at hst; rcases hst with ⟨st₀, h0, hrun⟩
    rw [batchExecInitPMF, PMF.mem_support_map_iff] at h0; rcases h0 with ⟨c₀, hc₀, rfl⟩
    rw [batchCtrlInitPMF, PMF.mem_support_map_iff] at hc₀; rcases hc₀ with ⟨task₀, _, rfl⟩
    rw [hacc (n * S) _ st (by simp) hrun, hM]
  · rw [PMF.mem_support_pure_iff] at hout; subst hout
    have hS0 : S = 0 := by omega
    subst hS0; simp

/-! ### Rearrangement of `equilTime` and `equilTimeReal` under sorting permutations -/

/-- Any two sorting permutations of `τ : Fin n → α` yield the exact same sorted tuple. -/
theorem comp_perm_eq_of_monotone {n : ℕ} {α : Type*} [LinearOrder α] (τ : Fin n → α)
    {π₁ π₂ : Equiv.Perm (Fin n)} (h₁ : Monotone (τ ∘ π₁)) (h₂ : Monotone (τ ∘ π₂)) :
    τ ∘ π₁ = τ ∘ π₂ := by
  have hle : ∀ (f : Fin n → α) (ρ : Equiv.Perm (Fin n)),
      Monotone f → Monotone (f ∘ ρ) → ∀ j : Fin n, f j ≤ f (ρ j) := by
    intro f ρ hf hfρ j; by_contra! hlt
    have hcard_eq : (Finset.univ.filter fun x : Fin n ↦ f (ρ x) ≤ f (ρ j)).card =
        (Finset.univ.filter fun x : Fin n ↦ f x ≤ f (ρ j)).card :=
      Finset.card_bij (fun x _ ↦ ρ x)
        (fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)
        (fun _ _ _ _ h ↦ ρ.injective h)
        (fun y hy ↦ ⟨ρ.symm y, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.1 hy).2⟩, ρ.apply_symm_apply y⟩)
    have hsub1 : (Finset.univ.filter fun x : Fin n ↦ f x ≤ f (ρ j)) ⊆ Finset.Iio j := by
      intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_Iio]
      by_contra! hjx; exact not_lt_of_ge hx.2 (hlt.trans_le (hf hjx))
    have hsub2 : Finset.Iic j ⊆ Finset.univ.filter fun x : Fin n ↦ f (ρ x) ≤ f (ρ j) := by
      intro x hx; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfρ (Finset.mem_Iic.1 hx)⟩
    have hc1 := (Finset.card_le_card hsub2).trans (hcard_eq.trans_le (Finset.card_le_card hsub1))
    rw [Fin.card_Iic, Fin.card_Iio] at hc1; omega
  ext i
  have h1' := hle (τ ∘ π₁) (π₂.trans π₁.symm) h₁ (by
    intro a b hab; simpa [Function.comp_apply] using h₂ hab) i
  have h2' := hle (τ ∘ π₂) (π₁.trans π₂.symm) h₂ (by
    intro a b hab; simpa [Function.comp_apply] using h₁ hab) i
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at h1' h2'
  exact le_antisymm h1' h2'

/-- Sorting `τ` by `Tuple.sort τ` only decreases `equilTime` in `ℝ≥0∞`. -/
theorem equilTime_sort_le {n : ℕ} (hn : 0 < n) (W : ℝ≥0∞) (τ : Fin n → ℝ≥0∞) :
    equilTime hn W (τ ∘ Tuple.sort τ) ≤ equilTime hn W τ := by
  set π := Tuple.sort τ; have hmono : Monotone (τ ∘ π) := Tuple.monotone_sort τ
  rw [le_equilTime_iff]; intro j
  refine (equilTime_le_equilTerm hn W (τ ∘ π) j).trans ?_
  rw [equilTerm_apply, equilTerm_apply]
  refine mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.2 ?_) zero_le
  set B : Finset (Fin n) := Finset.Iic j
  set A : Finset (Fin n) := B.map π.symm.toEmbedding
  have hsum_A : ∑ i ∈ A, (τ (π i))⁻¹ = ∑ i ∈ B, (τ i)⁻¹ := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [← hsum_A]
  have hsdiff_card : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    have hcard : A.card = B.card := Finset.card_map _
    omega
  have h1 : ∑ y ∈ A \ B, (τ (π y))⁻¹ ≤ ((A \ B).card : ℝ≥0∞) * (τ (π j))⁻¹ := by
    calc ∑ y ∈ A \ B, (τ (π y))⁻¹
        ≤ ∑ _ ∈ A \ B, (τ (π j))⁻¹ := Finset.sum_le_sum fun y hy ↦ ENNReal.inv_le_inv.2
          (hmono (le_of_not_ge fun hle ↦ (Finset.mem_sdiff.1 hy).2 (Finset.mem_Iic.2 hle)))
      _ = ((A \ B).card : ℝ≥0∞) * (τ (π j))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ((B \ A).card : ℝ≥0∞) * (τ (π j))⁻¹ ≤ ∑ x ∈ B \ A, (τ (π x))⁻¹ := by
    calc ((B \ A).card : ℝ≥0∞) * (τ (π j))⁻¹
        = ∑ _ ∈ B \ A, (τ (π j))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B \ A, (τ (π x))⁻¹ := Finset.sum_le_sum fun x hx ↦ ENNReal.inv_le_inv.2
          (hmono (Finset.mem_Iic.1 (Finset.mem_sdiff.1 hx).1))
  have hAB : A.filter (· ∈ B) = B.filter (· ∈ A) := by ext x; simp [and_comm]
  have hAmB : A.filter (· ∉ B) = A \ B := by ext x; simp [Finset.mem_sdiff]
  have hBmA : B.filter (· ∉ A) = B \ A := by ext x; simp [Finset.mem_sdiff]
  calc ∑ i ∈ A, (τ (π i))⁻¹
      = ∑ i ∈ A.filter (· ∈ B), (τ (π i))⁻¹ + ∑ i ∈ A.filter (· ∉ B), (τ (π i))⁻¹ :=
        (Finset.sum_filter_add_sum_filter_not A (· ∈ B) _).symm
    _ = ∑ i ∈ B.filter (· ∈ A), (τ (π i))⁻¹ + ∑ i ∈ A \ B, (τ (π i))⁻¹ := by rw [hAB, hAmB]
    _ ≤ ∑ i ∈ B.filter (· ∈ A), (τ (π i))⁻¹ + ∑ i ∈ B \ A, (τ (π i))⁻¹ :=
        add_le_add_right (h1.trans (hsdiff_card ▸ h2)) _
    _ = ∑ i ∈ B, ((τ ∘ π) i)⁻¹ := by
        rw [← hBmA]; exact Finset.sum_filter_add_sum_filter_not B (· ∈ A) (fun i ↦ (τ (π i))⁻¹)

/-- Sorting `τ` by `Tuple.sort τ` only decreases `equilTimeReal` in `ℝ`. -/
theorem equilTimeReal_sort_le {n : ℕ} (hn : 0 < n) {W : ℝ} (hW : 0 ≤ W) {τ : Fin n → ℝ}
    (hτ : ∀ i : Fin n, 0 < τ i) :
    equilTimeReal hn W (τ ∘ Tuple.sort τ) ≤ equilTimeReal hn W τ := by
  have h1 := equilTime_sort_le hn (ENNReal.ofReal W) (fun i ↦ ENNReal.ofReal (τ i))
  have hsort : (fun i ↦ ENNReal.ofReal (τ i)) ∘ Tuple.sort (fun i ↦ ENNReal.ofReal (τ i)) =
      fun i ↦ ENNReal.ofReal (τ (Tuple.sort τ i)) :=
    comp_perm_eq_of_monotone (fun i ↦ ENNReal.ofReal (τ i))
      (Tuple.monotone_sort _) (fun a b hab ↦ ENNReal.ofReal_le_ofReal (Tuple.monotone_sort τ hab))
  rw [hsort, equilTime_ofReal hn hW (fun i ↦ hτ (Tuple.sort τ i)),
    equilTime_ofReal hn hW hτ] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (equilTimeReal_nonneg hn hW hτ)).1 h1

/-! ### PMF expectation helpers -/

/-- Real-valued expectation of `φ` under `μ.map g` on finite types. -/
theorem sum_toReal_pmf_map {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (g : α → β)
    (φ : β → ℝ) :
    ∑ b : β, (μ.map g b).toReal * φ b = ∑ a : α, (μ a).toReal * φ (g a) := by
  classical
  have hterm : ∀ b : β, (μ.map g b).toReal * φ b =
      ∑ a : α, if b = g a then (μ a).toReal * φ b else 0 := by
    intro b
    have hne : ∀ a ∈ Finset.univ, (if b = g a then μ a else 0) ≠ ⊤ := fun a _ ↦ by
      split_ifs; exacts [PMF.apply_ne_top μ a, ENNReal.zero_ne_top]
    rw [PMF.map_apply, tsum_eq_sum fun _ h ↦ (h <| Finset.mem_univ _).elim,
      ENNReal.toReal_sum hne, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_ite_eq']; simp

/-- Extended-real expectation of `φ` under `μ.map g` on finite types. -/
theorem sum_ennreal_pmf_map {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (g : α → β)
    (φ : β → ℝ≥0∞) :
    ∑ b : β, μ.map g b * φ b = ∑ a : α, μ a * φ (g a) := by
  classical
  have hterm : ∀ b : β, μ.map g b * φ b = ∑ a : α, if b = g a then μ a * φ b else 0 := by
    intro b; rw [PMF.map_apply, tsum_eq_sum fun _ h ↦ (h <| Finset.mem_univ _).elim,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_ite_eq']; simp

/-- Total real probability mass of any `PMF` on a finite type equals `1`. -/
theorem sum_toReal_pmf_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a),
    (tsum_eq_sum fun _ h ↦ (h <| Finset.mem_univ _).elim).symm.trans μ.tsum_coe,
    ENNReal.toReal_one]

end Papers.arxiv_2405_15545
