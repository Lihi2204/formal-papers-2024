module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.SoftmaxPotential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unrelated Machines: Two-Phase Adaptive Doubling Upper Bound (Theorem 1)

This module completes Section 3 (`sec:upper`, `main.tex:265-363`) of `arXiv:2405.07949`, proving
Theorem 1 (`main.tex:360-362`): there exists an explicit strictly causal deterministic online
algorithm (requiring no prior knowledge of `opt`) that achieves competitive ratio
`O(log m / log log m)` for makespan minimization on unrelated machines under uniformly random
job arrivals.

## Main definitions

* `Papers.arxiv_2405_07949.phaseCap`: per-guess scaled makespan cap
  `C(m) = 4 (1 + exp (2 a(m)) + ln m / a(m))`.
* `Papers.arxiv_2405_07949.DoublingState`, `doublingStep`, `doublingStateSeq`: single-phase
  adaptive doubling softmax state machine.
* `Papers.arxiv_2405_07949.twoPhaseDoublingAlg`: strictly causal two-phase deterministic online
  algorithm resetting after the first `⌊n/2⌋` jobs.

## Main results

* `Papers.arxiv_2405_07949.twoPhaseDoublingAlg_expectedMakespan_le`: quantitative bound
  `expectedMakespan I ≤ 12 * phaseCap |M| * optMakespan I`.
* `Papers.arxiv_2405_07949.exists_unrelated_online_alg_competitive`: Theorem 1
  (`main.tex:360-362`) with explicit constant `576` for all `|M| ≥ 3`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2405_07949

section PhaseCapAndState

variable {M : Type*} [Fintype M] [Nonempty M]

/-- Per-guess scaled makespan cap `C(m) = 4 (1 + exp (2 a) + ln m / a)`. -/
noncomputable def phaseCap (m : ℕ) : ℝ :=
  4 * (1 + Real.exp (2 * aParam m) + Real.log m / aParam m)

/-- `phaseCap m ≥ 4` for all `m ≥ 1`. -/
theorem four_le_phaseCap {m : ℕ} (hm : 1 ≤ m) : 4 ≤ phaseCap m := by
  unfold phaseCap
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hdiv : 0 ≤ Real.log (m : ℝ) / aParam m := div_nonneg hlog (aParam_pos m).le
  have hexp : 0 ≤ Real.exp (2 * aParam m) := (Real.exp_pos _).le
  linarith

/-- State maintained within one phase of the adaptive doubling softmax algorithm. -/
structure DoublingState (M : Type*) where
  /-- Current exponent `r` of the power-of-2 guess `2^r`, or `none` if only zero-load jobs
  have arrived so far. -/
  guess : Option ℤ
  /-- Current-guess scaled load vector (in units of `2^r`), always bounded by `phaseCap`. -/
  load : M → ℝ

/-- Initial state at the start of a phase: no guess yet and zero load on all machines. -/
def DoublingState.init (M : Type*) : DoublingState M := ⟨none, 0⟩

private noncomputable def minColMachine (col : M → ℝ≥0∞) : M :=
  (Finset.exists_min_image Finset.univ col Finset.univ_nonempty).choose

private theorem minColMachine_le (col : M → ℝ≥0∞) (i : M) :
    col (minColMachine col) ≤ col i :=
  (Finset.exists_min_image Finset.univ col Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

private noncomputable def ceilLog2 (x : ℝ) : ℤ :=
  ⌈Real.logb 2 x⌉

private theorem le_zpow_ceilLog2 {x : ℝ} (hx : 0 < x) : x ≤ (2 : ℝ) ^ ceilLog2 x := by
  have hle : Real.logb 2 x ≤ (ceilLog2 x : ℝ) := Int.le_ceil _
  calc x = (2 : ℝ) ^ (Real.logb 2 x) := (Real.rpow_logb zero_lt_two (by norm_num) hx).symm
    _ ≤ (2 : ℝ) ^ (ceilLog2 x : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    _ = (2 : ℝ) ^ ceilLog2 x := Real.rpow_intCast 2 (ceilLog2 x)

private theorem zpow_ceilLog2_lt_two_mul {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ ceilLog2 x < 2 * x := by
  have hlt : (ceilLog2 x : ℝ) < Real.logb 2 x + 1 := Int.ceil_lt_add_one _
  calc (2 : ℝ) ^ ceilLog2 x = (2 : ℝ) ^ (ceilLog2 x : ℝ) := (Real.rpow_intCast 2 _).symm
    _ < (2 : ℝ) ^ (Real.logb 2 x + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    _ = (2 : ℝ) ^ (Real.logb 2 x) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add zero_lt_two _ _
    _ = 2 * x := by rw [Real.rpow_logb zero_lt_two (by norm_num) hx, Real.rpow_one, mul_comm]

private theorem ceilLog2_le_of_le_zpow {x : ℝ} (hx : 0 < x) {r : ℤ} (h : x ≤ (2 : ℝ) ^ r) :
    ceilLog2 x ≤ r := by
  unfold ceilLog2
  rw [Int.ceil_le]
  have h1 : Real.logb 2 x ≤ Real.logb 2 ((2 : ℝ) ^ (r : ℝ)) := by
    rw [Real.rpow_intCast]
    exact Real.logb_le_logb_of_le (by norm_num) hx h
  have h2 : Real.logb 2 ((2 : ℝ) ^ (r : ℝ)) = (r : ℝ) :=
    Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)
  exact h1.trans_eq h2

/-- Softmax choice at guess scale `g = 2^r` among machines with `col i ≤ ENNReal.ofReal g`. -/
private noncomputable def scaledChoiceAt (m : ℕ) (r : ℤ) (s : M → ℝ) (col : M → ℝ≥0∞) : M :=
  let _ := Classical.decPred (fun i : M => col i ≤ ENNReal.ofReal ((2 : ℝ) ^ r))
  if h : (Finset.univ.filter fun i : M => col i ≤ ENNReal.ofReal ((2 : ℝ) ^ r)).Nonempty then
    (Finset.exists_min_image
      (Finset.univ.filter fun i : M => col i ≤ ENNReal.ofReal ((2 : ℝ) ^ r))
      (fun i => softmaxPotential (aParam m) (s + singleLoad i ((col i).toReal / (2 : ℝ) ^ r)))
      h).choose
  else
    minColMachine col

private theorem scaledChoiceAt_spec (m : ℕ) (r : ℤ) (s : M → ℝ) (col : M → ℝ≥0∞)
    {m₀ : M} (hm₀ : col m₀ ≤ ENNReal.ofReal ((2 : ℝ) ^ r)) :
    let i := scaledChoiceAt m r s col
    col i ≤ ENNReal.ofReal ((2 : ℝ) ^ r) ∧
      softmaxPotential (aParam m) (s + singleLoad i ((col i).toReal / (2 : ℝ) ^ r)) ≤
        softmaxPotential (aParam m) (s + singleLoad m₀ ((col m₀).toReal / (2 : ℝ) ^ r)) := by
  let _ := Classical.decPred (fun i : M => col i ≤ ENNReal.ofReal ((2 : ℝ) ^ r))
  have hne : (Finset.univ.filter fun i : M => col i ≤ ENNReal.ofReal ((2 : ℝ) ^ r)).Nonempty :=
    ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
  have hdef : scaledChoiceAt m r s col =
      (Finset.exists_min_image
        (Finset.univ.filter fun i : M => col i ≤ ENNReal.ofReal ((2 : ℝ) ^ r))
        (fun i => softmaxPotential (aParam m) (s + singleLoad i ((col i).toReal / (2 : ℝ) ^ r)))
        hne).choose := by
    unfold scaledChoiceAt
    rw [dite_eq_left hne]
  have hspec := (Finset.exists_min_image
    (Finset.univ.filter fun i : M => col i ≤ ENNReal.ofReal ((2 : ℝ) ^ r))
    (fun i => softmaxPotential (aParam m) (s + singleLoad i ((col i).toReal / (2 : ℝ) ^ r)))
    hne).choose_spec
  rw [hdef]
  exact ⟨(Finset.mem_filter.mp hspec.1).2,
    hspec.2 m₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩)⟩

/-- One transition of the adaptive doubling softmax phase machine. -/
noncomputable def doublingStep (m : ℕ) (st : DoublingState M) (col : M → ℝ≥0∞) :
    DoublingState M × M :=
  let iMin := minColMachine col
  if col iMin = 0 then
    (st, iMin)
  else if col iMin = ⊤ then
    (st, iMin)
  else
    let rMin := ceilLog2 (col iMin).toReal
    match st.guess with
    | none =>
      let sNew := singleLoad iMin ((col iMin).toReal / (2 : ℝ) ^ rMin)
      (⟨some rMin, sNew⟩, iMin)
    | some r =>
      if r < rMin then
        let sNew := singleLoad iMin ((col iMin).toReal / (2 : ℝ) ^ rMin)
        (⟨some rMin, sNew⟩, iMin)
      else
        let iTry := scaledChoiceAt m r st.load col
        let sTry := st.load + singleLoad iTry ((col iTry).toReal / (2 : ℝ) ^ r)
        if ∀ i : M, sTry i ≤ phaseCap m then
          (⟨some r, sTry⟩, iTry)
        else
          let sNew := singleLoad iMin ((col iMin).toReal / (2 : ℝ) ^ (r + 1))
          (⟨some (r + 1), sNew⟩, iMin)

/-- State after processing the first `k` columns of a phase `cols : Fin K → M → ℝ≥0∞`. -/
noncomputable def doublingStateSeq (m : ℕ) {K : ℕ} (cols : Fin K → M → ℝ≥0∞) :
    ℕ → DoublingState M
  | 0 => DoublingState.init M
  | k + 1 =>
    if h : k < K then
      (doublingStep m (doublingStateSeq m cols k) (cols ⟨k, h⟩)).1
    else
      doublingStateSeq m cols k

/-- Machine chosen at step `t : Fin K` in a phase. -/
noncomputable def doublingStepChoice (m : ℕ) {K : ℕ} (cols : Fin K → M → ℝ≥0∞) (t : Fin K) : M :=
  (doublingStep m (doublingStateSeq m cols t.1) (cols t)).2

/-- Run one phase on an explicit prefix of length `L + 1` and output the last machine choice. -/
noncomputable def doublingPrefixChoice (m : ℕ) :
    (L : ℕ) → (Fin (L + 1) → (M → ℝ≥0∞)) → M :=
  fun L cols => doublingStepChoice m cols ⟨L, Nat.lt_succ_self L⟩

end PhaseCapAndState

/-- **The two-phase adaptive doubling softmax online algorithm** (`main.tex:276, 360`):
runs the adaptive doubling softmax phase on the first `⌊n/2⌋` jobs, then resets completely at
step `⌊n/2⌋` and runs the identical phase on the remaining `n - ⌊n/2⌋` jobs. Strictly causal
and requires no prior knowledge of `opt`. -/
noncomputable def twoPhaseDoublingAlg (M : Type*) [Fintype M] [Nonempty M] (n : ℕ) :
    DetOnlineAlg M n where
  choose t pref :=
    if _h : t.1 < n / 2 then
      doublingPrefixChoice (Fintype.card M) t.1 pref
    else
      let k := t.1 - n / 2
      let phase2Pref : Fin (k + 1) → (M → ℝ≥0∞) := fun s =>
        pref ⟨n / 2 + s.1, by omega⟩
      doublingPrefixChoice (Fintype.card M) k phase2Pref

section PhaseAnalysis

variable {M : Type*} [Fintype M] [Nonempty M]

private noncomputable def guessVal {M : Type*} (st : DoublingState M) : ℝ :=
  match st.guess with
  | none => 0
  | some r => (2 : ℝ) ^ r

private def guessGeBool {M : Type*} (st : DoublingState M) (r : ℤ) : Bool :=
  match st.guess with
  | none => false
  | some r' => decide (r ≤ r')

private theorem guessGeBool_eq_true_iff {M : Type*} (st : DoublingState M) (r : ℤ) :
    guessGeBool st r = true ↔ ∃ r' : ℤ, st.guess = some r' ∧ r ≤ r' := by
  cases hg : st.guess with
  | none => simp [guessGeBool, hg]
  | some r' => simp [guessGeBool, hg]

private theorem guessVal_nonneg {M : Type*} (st : DoublingState M) : 0 ≤ guessVal st := by
  cases hg : st.guess with
  | none => simp [guessVal, hg]
  | some r => simp only [guessVal, hg]; positivity

private noncomputable def phaseCumLoad (m : ℕ) {K : ℕ} (cols : Fin K → M → ℝ≥0∞) :
    ℕ → M → ℝ≥0∞
  | 0, _ => 0
  | k + 1, i =>
    if h : k < K then
      let _ := Classical.decEq M
      phaseCumLoad m cols k i +
        if doublingStepChoice m cols ⟨k, h⟩ = i then cols ⟨k, h⟩ i else 0
    else
      phaseCumLoad m cols k i

private theorem phaseCumLoad_eq_sum {K : ℕ} (cols : Fin K → M → ℝ≥0∞) (i : M) :
    phaseCumLoad (Fintype.card M) cols K i =
      let _ := Classical.decEq M
      ∑ t : Fin K, if doublingStepChoice (Fintype.card M) cols t = i then cols t i else 0 := by
  classical
  have haux : ∀ k (hk : k ≤ K),
      phaseCumLoad (Fintype.card M) cols k i =
        ∑ t : Fin k, if doublingStepChoice (Fintype.card M) cols
          ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩ = i then
            cols ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩ i else 0 := by
    intro k
    induction k with
    | zero => intro _; simp [phaseCumLoad]
    | succ k ih =>
      intro hk
      have hklt : k < K := hk
      have hprev := ih (Nat.le_of_lt hklt)
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← hprev]
      simp only [phaseCumLoad, hklt, ↓reduceDIte]
  exact haux K le_rfl

/-- Core deterministic invariant for one phase: for every step `k ≤ K` and every job column with
finite minimum load (`∀ t, ∃ i, cols t i < ⊤`):
1. `st.load i ∈ [0, phaseCap m]` for all `i`,
2. `cumLoad k i ≠ ⊤`,
3. `(cumLoad k i).toReal ≤ phaseCap m * guessVal st + guessVal st * st.load i`. -/
private theorem doublingStateSeq_invariant {K : ℕ} (cols : Fin K → M → ℝ≥0∞)
    (hfeas : ∀ t : Fin K, ∃ i : M, cols t i < ⊤) (k : ℕ) (hk : k ≤ K) :
    (∀ i, 0 ≤ (doublingStateSeq (Fintype.card M) cols k).load i ∧
      (doublingStateSeq (Fintype.card M) cols k).load i ≤ phaseCap (Fintype.card M)) ∧
    (∀ i, phaseCumLoad (Fintype.card M) cols k i ≠ ⊤) ∧
    (∀ i, (phaseCumLoad (Fintype.card M) cols k i).toReal ≤
      phaseCap (Fintype.card M) * guessVal (doublingStateSeq (Fintype.card M) cols k) +
        guessVal (doublingStateSeq (Fintype.card M) cols k) *
          (doublingStateSeq (Fintype.card M) cols k).load i) := by
  classical
  set m := Fintype.card M
  have hcap4 : 4 ≤ phaseCap m := four_le_phaseCap Fintype.card_pos
  have hcap1 : 1 ≤ phaseCap m := by linarith
  induction k with
  | zero =>
    refine ⟨fun i => ?_, fun _ => by simp [phaseCumLoad], fun _ => ?_⟩
    · simp only [doublingStateSeq, DoublingState.init, Pi.zero_apply]
      exact ⟨le_rfl, by linarith⟩
    · simp [phaseCumLoad, doublingStateSeq, DoublingState.init, guessVal]
  | succ k ih =>
    have hklt : k < K := hk
    obtain ⟨hload, hfin, hcum⟩ := ih (Nat.le_of_lt hklt)
    set st := doublingStateSeq m cols k
    set col := cols ⟨k, hklt⟩
    set iMin := minColMachine col
    have hiMin_lt : col iMin < ⊤ := by
      obtain ⟨j₀, hj₀⟩ := hfeas ⟨k, hklt⟩
      exact lt_of_le_of_lt (minColMachine_le col j₀) hj₀
    have hiMin_ne_top : col iMin ≠ ⊤ := hiMin_lt.ne
    have hst_next : doublingStateSeq m cols (k + 1) = (doublingStep m st col).1 := by
      simp [doublingStateSeq, hklt, st, col]
    have hcum_next : ∀ i, phaseCumLoad m cols (k + 1) i =
        phaseCumLoad m cols k i + if (doublingStep m st col).2 = i then col i else 0 := by
      intro i
      simp only [phaseCumLoad, hklt, ↓reduceDIte, doublingStepChoice, st, col]
      rfl
    by_cases h0 : col iMin = 0
    · have hstep : doublingStep m st col = (st, iMin) := by
        simp [doublingStep, iMin, h0]
      rw [hst_next, hstep]
      refine ⟨hload, fun i => ?_, fun i => ?_⟩
      · rw [hcum_next, hstep]
        dsimp only
        split_ifs with hi
        · subst hi; simp [h0, hfin]
        · simp [hfin]
      · rw [hcum_next, hstep]
        dsimp only
        split_ifs with hi
        · subst hi; simp only [h0, add_zero]; exact hcum iMin
        · simp only [add_zero]; exact hcum i
    · have hpos : 0 < (col iMin).toReal := ENNReal.toReal_pos h0 hiMin_ne_top
      set rMin := ceilLog2 (col iMin).toReal
      have hle_rMin : (col iMin).toReal ≤ (2 : ℝ) ^ rMin := le_zpow_ceilLog2 hpos
      have hjump_case : ∀ (rNew : ℤ), (col iMin).toReal ≤ (2 : ℝ) ^ rNew →
          (∀ rOld, st.guess = some rOld → rOld + 1 ≤ rNew) →
          let st' : DoublingState M :=
            ⟨some rNew, singleLoad iMin ((col iMin).toReal / (2 : ℝ) ^ rNew)⟩
          (∀ i, 0 ≤ st'.load i ∧ st'.load i ≤ phaseCap m) ∧
          (∀ i, phaseCumLoad m cols k i + (if iMin = i then col i else 0) ≠ ⊤) ∧
          (∀ i, (phaseCumLoad m cols k i + (if iMin = i then col i else 0)).toReal ≤
            phaseCap m * guessVal st' + guessVal st' * st'.load i) := by
        intro rNew hle_new hgt_old st'
        have hr_pos : (0 : ℝ) < (2 : ℝ) ^ rNew := by positivity
        have hrat1 : (col iMin).toReal / (2 : ℝ) ^ rNew ≤ 1 := (div_le_one hr_pos).mpr hle_new
        have hst'_load : ∀ i, 0 ≤ st'.load i ∧ st'.load i ≤ phaseCap m := fun i =>
          ⟨singleLoad_nonneg _ (div_nonneg ENNReal.toReal_nonneg hr_pos.le) i,
           (singleLoad_le _ hrat1 zero_le_one i).trans hcap1⟩
        have hfin' : ∀ i, phaseCumLoad m cols k i + (if iMin = i then col i else 0) ≠ ⊤ := by
          intro i
          refine ENNReal.add_ne_top.mpr ⟨hfin i, ?_⟩
          split_ifs with hi
          · subst hi; exact hiMin_ne_top
          · exact ENNReal.zero_ne_top
        have hcum_le_cap : ∀ i, (phaseCumLoad m cols k i).toReal ≤ phaseCap m * (2 : ℝ) ^ rNew := by
          intro i
          have hci := hcum i
          cases hg : st.guess with
          | none =>
            have hgv : guessVal st = 0 := by simp [guessVal, hg]
            rw [hgv] at hci
            have hle0 : (phaseCumLoad m cols k i).toReal ≤ 0 := by linarith
            exact hle0.trans (mul_nonneg (by linarith) hr_pos.le)
          | some rOld =>
            have hgv : guessVal st = (2 : ℝ) ^ rOld := by simp [guessVal, hg]
            rw [hgv] at hci
            have hr1 : rOld + 1 ≤ rNew := hgt_old rOld hg
            have h2pow : 2 * (2 : ℝ) ^ rOld ≤ (2 : ℝ) ^ rNew := by
              have : (2 : ℝ) ^ (rOld + 1) ≤ (2 : ℝ) ^ rNew :=
                zpow_le_zpow_right₀ (by norm_num) hr1
              rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at this
              exact this
            have hli : st.load i ≤ phaseCap m := (hload i).2
            have hrOld_pos : (0 : ℝ) < (2 : ℝ) ^ rOld := by positivity
            nlinarith
        refine ⟨hst'_load, hfin', fun i => ?_⟩
        have hite_fin : (if iMin = i then col i else 0) ≠ ⊤ := by
          split_ifs with hi
          · exact hi ▸ hiMin_ne_top
          · exact ENNReal.zero_ne_top
        rw [ENNReal.toReal_add (hfin i) hite_fin]
        have hadd_eq : (if iMin = i then col i else 0).toReal = guessVal st' * st'.load i := by
          simp only [st', guessVal]
          rw [singleLoad_apply]
          by_cases h : iMin = i
          · subst h; simp only [↓reduceIte]; field_simp [hr_pos.ne']
          · have h' : i ≠ iMin := Ne.symm h
            simp [h, h']
        rw [hadd_eq]
        have hgv' : guessVal st' = (2 : ℝ) ^ rNew := rfl
        rw [hgv']
        linarith [hcum_le_cap i]
      cases hg : st.guess with
      | none =>
        have hstep : doublingStep m st col =
            (⟨some rMin, singleLoad iMin ((col iMin).toReal / (2 : ℝ) ^ rMin)⟩, iMin) := by
          simp [doublingStep, iMin, h0, hiMin_ne_top, hg, rMin]
        rw [hst_next]
        simp_rw [hcum_next, hstep]
        exact hjump_case rMin hle_rMin (fun _ h => by rw [hg] at h; cases h)
      | some r =>
        by_cases hlt : r < rMin
        · have hstep : doublingStep m st col =
              (⟨some rMin, singleLoad iMin ((col iMin).toReal / (2 : ℝ) ^ rMin)⟩, iMin) := by
            simp [doublingStep, iMin, h0, hiMin_ne_top, hg, rMin, hlt]
          rw [hst_next]
          simp_rw [hcum_next, hstep]
          exact hjump_case rMin hle_rMin (fun rOld h => by
            rw [hg] at h; cases h; omega)
        · have hge : rMin ≤ r := not_lt.mp hlt
          set iTry := scaledChoiceAt m r st.load col
          set sTry := st.load + singleLoad iTry ((col iTry).toReal / (2 : ℝ) ^ r)
          have hle_r : (col iMin).toReal ≤ (2 : ℝ) ^ r :=
            hle_rMin.trans (zpow_le_zpow_right₀ (by norm_num) hge)
          have hiMin_elig : col iMin ≤ ENNReal.ofReal ((2 : ℝ) ^ r) := by
            rw [← ENNReal.ofReal_toReal hiMin_ne_top]
            exact ENNReal.ofReal_le_ofReal hle_r
          by_cases hok : ∀ i : M, sTry i ≤ phaseCap m
          · have hstep : doublingStep m st col = (⟨some r, sTry⟩, iTry) := by
              unfold doublingStep
              simp only [iMin, h0, hiMin_ne_top, ↓reduceIte, hg, rMin, hlt]
              change (if ∀ i, sTry i ≤ phaseCap m then
                (({ guess := some r, load := sTry } : DoublingState M), iTry) else _) = _
              exact ite_eq_left hok
            have hiTry_elig : col iTry ≤ ENNReal.ofReal ((2 : ℝ) ^ r) :=
              (scaledChoiceAt_spec m r st.load col hiMin_elig).1
            have hiTry_ne_top : col iTry ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.ofReal_ne_top hiTry_elig
            rw [hst_next]
            simp_rw [hcum_next, hstep]
            refine ⟨fun i => ⟨?_, hok i⟩, fun i => ?_, fun i => ?_⟩
            · exact add_nonneg (hload i).1
                (singleLoad_nonneg _ (div_nonneg ENNReal.toReal_nonneg (by positivity)) i)
            · refine ENNReal.add_ne_top.mpr ⟨hfin i, ?_⟩
              split_ifs with hi
              · exact hi ▸ hiTry_ne_top
              · exact ENNReal.zero_ne_top
            · have hite_fin : (if iTry = i then col i else 0) ≠ ⊤ := by
                split_ifs with hi
                · exact hi ▸ hiTry_ne_top
                · exact ENNReal.zero_ne_top
              rw [ENNReal.toReal_add (hfin i) hite_fin]
              have hr_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
              have hci := hcum i
              have hgv : guessVal st = (2 : ℝ) ^ r := by simp [guessVal, hg]
              rw [hgv] at hci
              simp only [guessVal, sTry, Pi.add_apply, mul_add]
              have hadd_eq :
                  (if iTry = i then col i else 0).toReal =
                    (2 : ℝ) ^ r * singleLoad iTry ((col iTry).toReal / (2 : ℝ) ^ r) i := by
                rw [singleLoad_apply]
                by_cases h : iTry = i
                · subst h; simp only [↓reduceIte]; field_simp [hr_pos.ne']
                · have h' : i ≠ iTry := Ne.symm h
                  simp [h, h']
              linarith
          · have hstep : doublingStep m st col =
                (⟨some (r + 1),
                  singleLoad iMin ((col iMin).toReal / (2 : ℝ) ^ (r + 1))⟩, iMin) := by
              unfold doublingStep
              simp only [iMin, h0, hiMin_ne_top, ↓reduceIte, hg, rMin, hlt]
              change (if ∀ i, sTry i ≤ phaseCap m then _ else _) = _
              exact ite_eq_right hok
            rw [hst_next]
            simp_rw [hcum_next, hstep]
            have hle_r1 : (col iMin).toReal ≤ (2 : ℝ) ^ (r + 1) :=
              hle_r.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
            exact hjump_case (r + 1) hle_r1 (fun rOld h => by
              rw [hg] at h; cases h; exact le_rfl)

private theorem doublingStateSeq_guess_mono {K : ℕ} (cols : Fin K → M → ℝ≥0∞)
    (k : ℕ) (hk : k < K) (r : ℤ)
    (hr : guessGeBool (doublingStateSeq (Fintype.card M) cols k) r = true) :
    guessGeBool (doublingStateSeq (Fintype.card M) cols (k + 1)) r = true := by
  let m := Fintype.card M
  simp only [doublingStateSeq, hk, ↓reduceDIte]
  set st := doublingStateSeq m cols k
  set col := cols ⟨k, hk⟩
  unfold doublingStep
  dsimp only
  split_ifs with h0 htop
  · exact hr
  · exact hr
  · cases hg : st.guess with
    | none => simp [guessGeBool, hg] at hr
    | some r0 =>
      rw [guessGeBool_eq_true_iff] at hr
      obtain ⟨r0', hr0', hle⟩ := hr
      rw [hg, Option.some.injEq] at hr0'
      subst hr0'
      dsimp only
      split_ifs with hlt hok
      · rw [guessGeBool_eq_true_iff]; exact ⟨_, rfl, by omega⟩
      · rw [guessGeBool_eq_true_iff]; exact ⟨_, rfl, hle⟩
      · rw [guessGeBool_eq_true_iff]; exact ⟨_, rfl, by omega⟩

private theorem doublingStateSeq_guess_mono_le {K : ℕ} (cols : Fin K → M → ℝ≥0∞)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ K) (r : ℤ)
    (hr : guessGeBool (doublingStateSeq (Fintype.card M) cols k₁) r = true) :
    guessGeBool (doublingStateSeq (Fintype.card M) cols k₂) r = true := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst h0; exact hr
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact hr
    · exact doublingStateSeq_guess_mono cols k h2 r
        (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt h2))

/-- Helper bundling the greedy potential step at exponent `r` when `cols t (ref t) ≤ 2^r`. -/
private theorem doubling_softmax_step_at_r (r : ℤ) (s : M → ℝ) (col : M → ℝ≥0∞)
    {ref : M} (href : col ref ≤ ENNReal.ofReal ((2 : ℝ) ^ r)) :
    let m := Fintype.card M
    let a := aParam m
    let iTry := scaledChoiceAt m r s col
    let sTry := s + singleLoad iTry ((col iTry).toReal / (2 : ℝ) ^ r)
    softmaxPotential a sTry - softmaxPotential a s ≤
      Real.exp (2 * a) * ∑ j : M, softmaxGrad a s j *
        singleLoad ref ((col ref).toReal / (2 : ℝ) ^ r) j := by
  intro m a iTry sTry
  have ha : 0 < a := aParam_pos m
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  obtain ⟨hiTry_elig, hmin⟩ := scaledChoiceAt_spec m r s col href
  have hiTry_le : (col iTry).toReal / (2 : ℝ) ^ r ≤ 1 := by
    have hleR : (col iTry).toReal ≤ (2 : ℝ) ^ r := by
      simpa [ENNReal.toReal_ofReal hr_pos.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hiTry_elig
    exact (div_le_one hr_pos).mpr hleR
  have href_le : (col ref).toReal / (2 : ℝ) ^ r ≤ 1 := by
    have hleR : (col ref).toReal ≤ (2 : ℝ) ^ r := by
      simpa [ENNReal.toReal_ofReal hr_pos.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top href
    exact (div_le_one hr_pos).mpr hleR
  exact softmaxPotential_step_le ha s
    (singleLoad iTry ((col iTry).toReal / (2 : ℝ) ^ r))
    (singleLoad ref ((col ref).toReal / (2 : ℝ) ^ r))
    (sub_le_sub_right hmin _)
    (singleLoad_nonneg _ (div_nonneg ENNReal.toReal_nonneg hr_pos.le))
    (singleLoad_le _ hiTry_le zero_le_one)
    (singleLoad_nonneg _ (div_nonneg ENNReal.toReal_nonneg hr_pos.le))
    (singleLoad_le _ href_le zero_le_one)

/-- Deterministic cap-exceedance potential inequality for any exponent `r` such that
`∀ t, cols t (ref t) ≤ 2^r`. -/
private theorem cap_indicator_le_potential_sum {K : ℕ} (cols : Fin K → M → ℝ≥0∞)
    (ref : Fin K → M) (r : ℤ) (href : ∀ t : Fin K, cols t (ref t) ≤ ENNReal.ofReal ((2 : ℝ) ^ r)) :
    let m := Fintype.card M
    let a := aParam m
    let stSeq := doublingStateSeq m cols
    (if guessGeBool (stSeq K) (r + 1) then phaseCap m else 0) ≤
      (if guessGeBool (stSeq K) r then 1 + Real.log m / a else 0) +
      Real.exp (2 * a) * ∑ t : Fin K,
        (if (stSeq t.1).guess = some r then (1 : ℝ) else 0) *
          ∑ j : M, softmaxGrad a (stSeq t.1).load j *
            singleLoad (ref t) ((cols t (ref t)).toReal / (2 : ℝ) ^ r) j := by
  classical
  intro m a stSeq
  have ha : 0 < a := aParam_pos m
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hfeas : ∀ t : Fin K, ∃ i : M, cols t i < ⊤ := fun t =>
    ⟨ref t, lt_of_le_of_lt (href t) ENNReal.ofReal_lt_top⟩
  have hrMin_le : ∀ t : Fin K,
      cols t (minColMachine (cols t)) ≠ 0 →
        ceilLog2 (cols t (minColMachine (cols t))).toReal ≤ r := by
    intro t h0
    have hlt : cols t (minColMachine (cols t)) ≤ ENNReal.ofReal ((2 : ℝ) ^ r) :=
      (minColMachine_le (cols t) (ref t)).trans (href t)
    have hne : cols t (minColMachine (cols t)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt
    have hpos : 0 < (cols t (minColMachine (cols t))).toReal := ENNReal.toReal_pos h0 hne
    have hleR : (cols t (minColMachine (cols t))).toReal ≤ (2 : ℝ) ^ r := by
      simpa [ENNReal.toReal_ofReal hr_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt
    exact ceilLog2_le_of_le_zpow hpos hleR
  let f : Fin K → ℝ := fun t =>
    (if (stSeq t.1).guess = some r then (1 : ℝ) else 0) *
      ∑ j : M, softmaxGrad a (stSeq t.1).load j *
        singleLoad (ref t) ((cols t (ref t)).toReal / (2 : ℝ) ^ r) j
  have hf_nonneg : ∀ t : Fin K, 0 ≤ f t := fun t =>
    mul_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (softmaxGrad_nonneg a _ j)
        (singleLoad_nonneg _ (div_nonneg ENNReal.toReal_nonneg hr_pos.le) j))
  by_cases hreach : guessGeBool (stSeq K) (r + 1) = true
  · have hreach_r : guessGeBool (stSeq K) r = true := by
      rw [guessGeBool_eq_true_iff] at hreach ⊢
      obtain ⟨r', hr', hle⟩ := hreach
      exact ⟨r', hr', by omega⟩
    rw [ite_eq_left hreach, ite_eq_left hreach_r]
    -- Find unique exit step `kExit < K` from `some r` to `≥ r + 1`.
    let P : ℕ → Prop := fun k => k ≤ K ∧ guessGeBool (stSeq k) (r + 1) = true
    have hP : ∃ k, P k := ⟨K, le_rfl, hreach⟩
    let k1 := Nat.find hP
    have hk1 : P k1 := Nat.find_spec hP
    have hk1_pos : 0 < k1 := by
      by_contra h0
      have hk0 : k1 = 0 := Nat.eq_zero_of_not_pos h0
      have := hk1.2
      rw [hk0] at this
      simp [stSeq, doublingStateSeq, DoublingState.init, guessGeBool] at this
    let kExit := k1 - 1
    have hkExit_lt : kExit < K := by omega
    have hkExit_succ : kExit + 1 = k1 := by omega
    have hnot_exit : guessGeBool (stSeq kExit) (r + 1) ≠ true := by
      have hmin := Nat.find_min hP (show kExit < k1 by omega)
      intro hge
      exact hmin ⟨by omega, hge⟩
    have hExit_next : guessGeBool (stSeq (kExit + 1)) (r + 1) = true := hkExit_succ ▸ hk1.2
    have hExit_r : (stSeq kExit).guess = some r := by
      have hstep_ge := hExit_next
      simp only [stSeq, doublingStateSeq, hkExit_lt, ↓reduceDIte] at hstep_ge
      set st0 := doublingStateSeq m cols kExit
      set col0 := cols ⟨kExit, hkExit_lt⟩
      unfold doublingStep at hstep_ge
      dsimp only at hstep_ge
      split_ifs at hstep_ge with h0 htop
      · exact absurd hstep_ge hnot_exit
      · exact absurd hstep_ge hnot_exit
      · have hrM : ceilLog2 (col0 (minColMachine col0)).toReal ≤ r :=
          hrMin_le ⟨kExit, hkExit_lt⟩ h0
        cases hg0 : st0.guess with
        | none =>
          rw [hg0] at hstep_ge
          rw [guessGeBool_eq_true_iff] at hstep_ge
          obtain ⟨r', hr', hle⟩ := hstep_ge
          cases hr'; omega
        | some r0 =>
          rw [hg0] at hstep_ge
          dsimp only at hstep_ge
          split_ifs at hstep_ge with hlt hok
          · rw [guessGeBool_eq_true_iff] at hstep_ge
            obtain ⟨r', hr', hle⟩ := hstep_ge; cases hr'; omega
          · rw [guessGeBool_eq_true_iff] at hstep_ge
            obtain ⟨r', hr', hle⟩ := hstep_ge; cases hr'
            exfalso; apply hnot_exit
            rw [guessGeBool_eq_true_iff]; exact ⟨r0, hg0, hle⟩
          · rw [guessGeBool_eq_true_iff] at hstep_ge
            obtain ⟨r', hr', hle⟩ := hstep_ge; cases hr'
            have hr0_le : r0 ≤ r := by
              by_contra hgt
              apply hnot_exit
              rw [guessGeBool_eq_true_iff]; exact ⟨r0, hg0, by omega⟩
            have : r0 = r := by omega
            exact congrArg some this
    -- Earliest `kEnter ≤ kExit` with `(stSeq kEnter).guess = some r`.
    have hex_enter : ∃ k ≤ kExit, (stSeq k).guess = some r := ⟨kExit, le_rfl, hExit_r⟩
    let kEnter := Nat.find hex_enter
    have hkEnter_spec : kEnter ≤ kExit ∧ (stSeq kEnter).guess = some r := Nat.find_spec hex_enter
    have hkEnter_pos : 0 < kEnter := by
      by_contra h0
      have hk0 : kEnter = 0 := Nat.eq_zero_of_not_pos h0
      have := hkEnter_spec.2
      rw [hk0] at this
      simp [stSeq, doublingStateSeq, DoublingState.init] at this
    have hpot_enter : softmaxPotential a (stSeq kEnter).load ≤ 1 + Real.log m / a := by
      let kPrev := kEnter - 1
      have hkPrev_lt : kPrev < K := by omega
      have hkPrev_succ : kPrev + 1 = kEnter := by omega
      have hprev_ne : (stSeq kPrev).guess ≠ some r := by
        have hmin := Nat.find_min hex_enter (show kPrev < kEnter by omega)
        intro heq; exact hmin ⟨by omega, heq⟩
      have hstep_eq :
          (doublingStep m (stSeq kPrev) (cols ⟨kPrev, hkPrev_lt⟩)).1 = stSeq kEnter := by
        rw [← hkPrev_succ]; simp [stSeq, doublingStateSeq, hkPrev_lt]
      have hload_le1 : ∀ i : M, (stSeq kEnter).load i ≤ 1 := by
        set stP := stSeq kPrev
        set colP := cols ⟨kPrev, hkPrev_lt⟩
        set iMinP := minColMachine colP
        unfold doublingStep at hstep_eq
        dsimp only at hstep_eq
        split_ifs at hstep_eq with h0 htop
        · dsimp only at hstep_eq
          exfalso; exact hprev_ne (hstep_eq.symm ▸ hkEnter_spec.2)
        · dsimp only at hstep_eq
          exfalso; exact hprev_ne (hstep_eq.symm ▸ hkEnter_spec.2)
        · have hposP : 0 < (colP iMinP).toReal := ENNReal.toReal_pos h0 htop
          have hle_rM : (colP iMinP).toReal ≤ (2 : ℝ) ^ ceilLog2 (colP iMinP).toReal :=
            le_zpow_ceilLog2 hposP
          cases hgP : stP.guess with
          | none =>
            rw [hgP] at hstep_eq; rw [← hstep_eq]
            exact singleLoad_le _ ((div_le_one (by positivity)).mpr hle_rM) zero_le_one
          | some rP =>
            rw [hgP] at hstep_eq; dsimp only at hstep_eq
            split_ifs at hstep_eq with hlt hok
            · rw [← hstep_eq]
              exact singleLoad_le _ ((div_le_one (by positivity)).mpr hle_rM) zero_le_one
            · exfalso
              have hgu := congrArg DoublingState.guess hstep_eq
              dsimp only at hgu; rw [hkEnter_spec.2] at hgu
              exact hprev_ne (hgP.trans hgu)
            · rw [← hstep_eq]
              have hle_r1 : (colP iMinP).toReal ≤ (2 : ℝ) ^ (rP + 1) := by
                have hge : ceilLog2 (colP iMinP).toReal ≤ rP := not_lt.mp hlt
                exact hle_rM.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
              exact singleLoad_le _ ((div_le_one (by positivity)).mpr hle_r1) zero_le_one
      have h0 := softmaxPotential_add_le ha (0 : M → ℝ) (stSeq kEnter).load hload_le1
      rw [zero_add, softmaxPotential_zero] at h0
      linarith
    have hguess_mid : ∀ k, kEnter ≤ k → k ≤ kExit → (stSeq k).guess = some r := by
      intro k h1 h2
      have hge1 : guessGeBool (stSeq k) r = true :=
        doublingStateSeq_guess_mono_le cols h1 (by omega) r
          (by rw [guessGeBool_eq_true_iff]; exact ⟨r, hkEnter_spec.2, le_rfl⟩)
      rw [guessGeBool_eq_true_iff] at hge1
      obtain ⟨r', hr', hle1⟩ := hge1
      have hge2 := doublingStateSeq_guess_mono_le cols h2 hkExit_lt.le r'
        (by rw [guessGeBool_eq_true_iff]; exact ⟨r', hr', le_rfl⟩)
      rw [guessGeBool_eq_true_iff] at hge2
      obtain ⟨r'', hr'', hle2⟩ := hge2
      rw [hExit_r, Option.some.injEq] at hr''
      have : r' = r := by omega
      exact this ▸ hr'
    have hstep_mid : ∀ k (hk1 : kEnter ≤ k) (hk2 : k < kExit),
        softmaxPotential a (stSeq (k + 1)).load - softmaxPotential a (stSeq k).load ≤
          Real.exp (2 * a) * f ⟨k, by omega⟩ := by
      intro k hk1 hk2
      let tk : Fin K := ⟨k, by omega⟩
      have hgk : (stSeq k).guess = some r := hguess_mid k hk1 hk2.le
      have hgk1 : (stSeq (k + 1)).guess = some r := hguess_mid (k + 1) (by omega) hk2
      have hftk : f tk = ∑ j : M, softmaxGrad a (stSeq k).load j *
          singleLoad (ref tk) ((cols tk (ref tk)).toReal / (2 : ℝ) ^ r) j := by
        simp only [f, tk, hgk, ↓reduceIte, one_mul]
      rw [hftk]
      have hk_lt : k < K := by omega
      have htrans : (doublingStep m (stSeq k) (cols tk)).1 = stSeq (k + 1) := by
        simp [stSeq, doublingStateSeq, hk_lt, tk]
      set colk := cols tk
      set iMink := minColMachine colk
      by_cases h0 : colk iMink = 0
      · have hst_eq : stSeq (k + 1) = stSeq k := by
          rw [← htrans]; simp [doublingStep, iMink, h0]
        rw [hst_eq, sub_self]
        exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ =>
          mul_nonneg (softmaxGrad_nonneg a _ j)
            (singleLoad_nonneg _ (div_nonneg ENNReal.toReal_nonneg hr_pos.le) j))
      · have hne_top : colk iMink ≠ ⊤ := by
          obtain ⟨j₀, hj₀⟩ := hfeas tk
          exact (lt_of_le_of_lt (minColMachine_le colk j₀) hj₀).ne
        have hnotlt : ¬ r < ceilLog2 (colk iMink).toReal := not_lt.mpr (hrMin_le tk h0)
        let iTry := scaledChoiceAt m r (stSeq k).load colk
        let sTry := (stSeq k).load + singleLoad iTry ((colk iTry).toReal / (2 : ℝ) ^ r)
        have hok : ∀ i : M, sTry i ≤ phaseCap m := by
          by_contra hnot
          have hgu := congrArg DoublingState.guess htrans
          unfold doublingStep at hgu
          simp only [iMink, h0, hne_top, ↓reduceIte, hgk, hnotlt] at hgu
          rw [hgk1] at hgu
          change (if ∀ i, sTry i ≤ phaseCap m then
            (({ guess := some r, load := sTry } : DoublingState M), iTry) else
            (({ guess := some (r + 1),
                load := singleLoad iMink ((colk iMink).toReal / (2 : ℝ) ^ (r + 1)) } :
                DoublingState M), iMink)).1.guess = some r at hgu
          rw [ite_eq_right hnot] at hgu
          simp only [Option.some.injEq] at hgu
          omega
        have hload_eq : (stSeq (k + 1)).load = sTry := by
          rw [← htrans]; unfold doublingStep
          simp only [iMink, h0, hne_top, ↓reduceIte, hgk, hnotlt]
          change (if ∀ i, sTry i ≤ phaseCap m then
            (({ guess := some r, load := sTry } : DoublingState M), iTry) else _).1.load = sTry
          rw [ite_eq_left hok]
        rw [hload_eq]
        exact doubling_softmax_step_at_r r (stSeq k).load colk (href tk)
    have hstep_exit :
        phaseCap m - softmaxPotential a (stSeq kExit).load ≤
          Real.exp (2 * a) * f ⟨kExit, hkExit_lt⟩ := by
      let tk : Fin K := ⟨kExit, hkExit_lt⟩
      have hftk : f tk = ∑ j : M, softmaxGrad a (stSeq kExit).load j *
          singleLoad (ref tk) ((cols tk (ref tk)).toReal / (2 : ℝ) ^ r) j := by
        simp only [f, tk, hExit_r, ↓reduceIte, one_mul]
      rw [hftk]
      set colk := cols tk
      set iMink := minColMachine colk
      have htrans : guessGeBool (doublingStep m (stSeq kExit) colk).1 (r + 1) = true := by
        simpa [stSeq, doublingStateSeq, hkExit_lt, colk, tk] using hExit_next
      have h0 : colk iMink ≠ 0 := by
        intro h0
        simp [doublingStep, iMink, h0, guessGeBool, hExit_r] at htrans
      have hne_top : colk iMink ≠ ⊤ := by
        obtain ⟨j₀, hj₀⟩ := hfeas tk
        exact (lt_of_le_of_lt (minColMachine_le colk j₀) hj₀).ne
      have hnotlt : ¬ r < ceilLog2 (colk iMink).toReal := not_lt.mpr (hrMin_le tk h0)
      let iTry := scaledChoiceAt m r (stSeq kExit).load colk
      let sTry := (stSeq kExit).load + singleLoad iTry ((colk iTry).toReal / (2 : ℝ) ^ r)
      have hnot_ok : ¬ ∀ i : M, sTry i ≤ phaseCap m := by
        intro hok
        unfold doublingStep at htrans
        simp only [iMink, h0, hne_top, ↓reduceIte, hExit_r, hnotlt] at htrans
        change guessGeBool (if ∀ i, sTry i ≤ phaseCap m then
          (({ guess := some r, load := sTry } : DoublingState M), iTry) else
          (({ guess := some (r + 1),
              load := singleLoad iMink ((colk iMink).toReal / (2 : ℝ) ^ (r + 1)) } :
              DoublingState M), iMink)).1 (r + 1) = true at htrans
        rw [ite_eq_left hok, guessGeBool_eq_true_iff] at htrans
        obtain ⟨r', hr', hle⟩ := htrans; cases hr'; omega
      push Not at hnot_ok
      obtain ⟨i₀, hi₀⟩ := hnot_ok
      have hcap_le_pot : phaseCap m ≤ softmaxPotential a sTry :=
        hi₀.le.trans (coord_le_softmaxPotential ha sTry i₀)
      exact (sub_le_sub_right hcap_le_pot _).trans
        (doubling_softmax_step_at_r r (stSeq kExit).load colk (href tk))
    -- Telescope from `kEnter` to `kExit` and add `hstep_exit`.
    let I_mid : Finset (Fin K) :=
      Finset.univ.filter (fun t : Fin K => kEnter ≤ t.1 ∧ t.1 ≤ kExit)
    have htele : softmaxPotential a (stSeq kExit).load -
        softmaxPotential a (stSeq kEnter).load ≤
        Real.exp (2 * a) * ∑ t ∈ I_mid.erase ⟨kExit, hkExit_lt⟩, f t := by
      have haux : ∀ k (hk1 : kEnter ≤ k) (hk2 : k ≤ kExit),
          softmaxPotential a (stSeq k).load - softmaxPotential a (stSeq kEnter).load ≤
            Real.exp (2 * a) * ∑ t ∈ Finset.univ.filter (fun t : Fin K => kEnter ≤ t.1 ∧ t.1 < k),
              f t := by
        intro k
        induction k with
        | zero => intro hk1 _; omega
        | succ k ih =>
          intro hk1 hk2
          rcases Nat.eq_or_lt_of_le hk1 with heq | hlt
          · rw [← heq, sub_self]
            exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun t _ => hf_nonneg t)
          · have hk_ge : kEnter ≤ k := Nat.le_of_lt_succ hlt
            have hk_lt : k < kExit := hk2
            have hprev := ih hk_ge hk_lt.le
            have hstep := hstep_mid k hk_ge hk_lt
            let tk : Fin K := ⟨k, by omega⟩
            have hset : Finset.univ.filter (fun t : Fin K => kEnter ≤ t.1 ∧ t.1 < k + 1) =
                insert tk (Finset.univ.filter (fun t : Fin K => kEnter ≤ t.1 ∧ t.1 < k)) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, tk]
              omega
            have hnotmem : tk ∉ Finset.univ.filter (fun t : Fin K => kEnter ≤ t.1 ∧ t.1 < k) := by
              simp [tk]
            rw [hset, Finset.sum_insert hnotmem, mul_add]
            linarith
      have hset_eq : I_mid.erase ⟨kExit, hkExit_lt⟩ =
          Finset.univ.filter (fun t : Fin K => kEnter ≤ t.1 ∧ t.1 < kExit) := by
        ext t
        simp only [I_mid, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff]
        omega
      rw [hset_eq]
      exact haux kExit hkEnter_spec.1 le_rfl
    have hmem_exit : (⟨kExit, hkExit_lt⟩ : Fin K) ∈ I_mid :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkEnter_spec.1, le_rfl⟩
    have hsum_split : ∑ t ∈ I_mid, f t =
        f ⟨kExit, hkExit_lt⟩ + ∑ t ∈ I_mid.erase ⟨kExit, hkExit_lt⟩, f t :=
      (Finset.add_sum_erase I_mid f hmem_exit).symm
    have hsum_le : ∑ t ∈ I_mid, f t ≤ ∑ t : Fin K, f t :=
      Finset.sum_le_univ_sum_of_nonneg hf_nonneg
    have hcomb : phaseCap m ≤
        softmaxPotential a (stSeq kEnter).load + Real.exp (2 * a) * ∑ t ∈ I_mid, f t := by
      rw [hsum_split, mul_add]; linarith
    have hcomb2 : Real.exp (2 * a) * ∑ t ∈ I_mid, f t ≤ Real.exp (2 * a) * ∑ t : Fin K, f t :=
      mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    change phaseCap m ≤ (1 + Real.log m / a) + Real.exp (2 * a) * ∑ t : Fin K, f t
    linarith
  · rw [ite_eq_right hreach]
    refine add_nonneg ?_ (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun t _ => hf_nonneg t))
    split_ifs
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
      have hdiv : 0 ≤ Real.log (m : ℝ) / a := div_nonneg (Real.log_nonneg hm1) ha.le
      linarith
    · exact le_rfl

/-- Expected single-phase makespan bound for `doublingStateSeq` on the first `K ≤ (n + 1) / 2`
jobs of a uniformly random permutation `π : Equiv.Perm (Fin n)`:
`𝔼_π [max_i cumLoad_K i] ≤ 6 * phaseCap m * opt`. -/
private theorem single_phase_expected_makespan_le {n K : ℕ} (hK : K ≤ (n + 1) / 2)
    (I : UnrelatedInstance M (Fin n)) (σ : Fin n → M) (hpos : 0 < I.makespan σ)
    (hfin : I.makespan σ ≠ ⊤) :
    let m := Fintype.card M
    let colsOf : Equiv.Perm (Fin n) → Fin K → M → ℝ≥0∞ :=
      fun π t i => I.procTime i (π ⟨t.1, Nat.lt_of_lt_of_le t.2 (by omega)⟩)
    (∑ π : Equiv.Perm (Fin n),
        Finset.univ.sup (phaseCumLoad m (colsOf π) K)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≤
      ENNReal.ofReal (6 * phaseCap m * (I.makespan σ).toReal) := by
  classical
  intro m colsOf
  have hKn : K ≤ n := by omega
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hopt_pos : 0 < (I.makespan σ).toReal := ENNReal.toReal_pos hpos.ne' hfin
  let opt : ℝ := (I.makespan σ).toReal
  let rStar : ℤ := ceilLog2 opt
  have hopt_le_star : opt ≤ (2 : ℝ) ^ rStar := le_zpow_ceilLog2 hopt_pos
  have hstar_lt : (2 : ℝ) ^ rStar < 2 * opt := zpow_ceilLog2_lt_two_mul hopt_pos
  have hfeas : ∀ π (t : Fin K), ∃ i : M, colsOf π t i < ⊤ := fun π t =>
    ⟨σ (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩),
      lt_of_le_of_lt (I.procTime_le_makespan σ _) (lt_top_iff_ne_top.mpr hfin)⟩
  have hsup_ne_top : ∀ π : Equiv.Perm (Fin n),
      Finset.univ.sup (phaseCumLoad m (colsOf π) K) ≠ ⊤ := by
    intro π
    obtain ⟨_, hfin_i, _⟩ := doublingStateSeq_invariant (colsOf π) (hfeas π) K le_rfl
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (phaseCumLoad m (colsOf π) K)
    rw [hi]; exact hfin_i i
  have hsup_le : ∀ π : Equiv.Perm (Fin n),
      (Finset.univ.sup (phaseCumLoad m (colsOf π) K)).toReal ≤
        2 * phaseCap m * guessVal (doublingStateSeq m (colsOf π) K) := by
    intro π
    obtain ⟨hload, _, hcum⟩ := doublingStateSeq_invariant (colsOf π) (hfeas π) K le_rfl
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (phaseCumLoad m (colsOf π) K)
    rw [hi]
    have h1 := hcum i
    have h2 : guessVal (doublingStateSeq m (colsOf π) K) *
        (doublingStateSeq m (colsOf π) K).load i ≤
        guessVal (doublingStateSeq m (colsOf π) K) * phaseCap m :=
      mul_le_mul_of_nonneg_left (hload i).2 (guessVal_nonneg _)
    linarith
  have hseq_pref : ∀ (t : Fin K) (π₁ π₂ : Equiv.Perm (Fin n)),
      (∀ s : Fin t.1, π₁ ⟨s.1, Nat.lt_trans s.2 (Nat.lt_of_lt_of_le t.2 hKn)⟩ =
        π₂ ⟨s.1, Nat.lt_trans s.2 (Nat.lt_of_lt_of_le t.2 hKn)⟩) →
      doublingStateSeq m (colsOf π₁) t.1 = doublingStateSeq m (colsOf π₂) t.1 := by
    intro t π₁ π₂
    have haux : ∀ k (hk : k ≤ K),
        (∀ s : Fin k, π₁ ⟨s.1, Nat.lt_of_lt_of_le s.2 (le_trans hk hKn)⟩ =
          π₂ ⟨s.1, Nat.lt_of_lt_of_le s.2 (le_trans hk hKn)⟩) →
        doublingStateSeq m (colsOf π₁) k = doublingStateSeq m (colsOf π₂) k := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih =>
        intro hk hpref
        have hklt : k < K := hk
        have hprev := ih (Nat.le_of_lt hklt) (fun s => hpref ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
        have hcol : colsOf π₁ ⟨k, hklt⟩ = colsOf π₂ ⟨k, hklt⟩ := by
          funext i
          simp only [colsOf]
          rw [hpref ⟨k, Nat.lt_succ_self k⟩]
        simp only [doublingStateSeq, hklt, ↓reduceDIte, hprev, hcol]
    exact haux t.1 t.2.le
  have htail_step : ∀ j : ℕ,
      let r : ℤ := rStar + (j : ℤ)
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          guessGeBool (doublingStateSeq m (colsOf π) K) (r + 1) = true).card : ℝ) ≤
        (1 / 4 : ℝ) * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          guessGeBool (doublingStateSeq m (colsOf π) K) r = true).card : ℝ) := by
    intro j r
    have hr_ge : rStar ≤ r := by omega
    have hr_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hopt_le_r : opt ≤ (2 : ℝ) ^ r :=
      hopt_le_star.trans (zpow_le_zpow_right₀ (by norm_num) hr_ge)
    have href : ∀ π (t : Fin K),
        colsOf π t (σ (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩)) ≤ ENNReal.ofReal ((2 : ℝ) ^ r) := by
      intro π t
      have hle : I.procTime (σ (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩))
          (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩) ≤ I.makespan σ := I.procTime_le_makespan σ _
      exact hle.trans (by
        rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal hopt_le_r)
    let o : Fin n → M → ℝ := fun job =>
      singleLoad (σ job) ((I.procTime (σ job) job).toReal / (2 : ℝ) ^ r)
    have ho0 : ∀ job i, 0 ≤ o job i := fun job =>
      singleLoad_nonneg (σ job) (div_nonneg ENNReal.toReal_nonneg hr_pos.le)
    have hoB : ∀ i, ∑ job : Fin n, o job i ≤ 1 := by
      intro i
      have hsum_eq : ∑ job : Fin n, o job i = (I.load σ i).toReal / (2 : ℝ) ^ r := by
        rw [I.load_eq_sum σ i, ENNReal.toReal_sum (fun job _ => by
          split_ifs with h
          · exact ne_top_of_le_ne_top hfin (h ▸ I.procTime_le_makespan σ job)
          · exact ENNReal.zero_ne_top), Finset.sum_div]
        refine Finset.sum_congr rfl fun job _ => ?_
        dsimp only [o]
        rw [singleLoad_apply]
        by_cases h : σ job = i
        · subst h; simp
        · have h' : i ≠ σ job := Ne.symm h
          simp [h, h']
      rw [hsum_eq, div_le_one hr_pos]
      exact (ENNReal.toReal_mono hfin (I.load_le_makespan σ i)).trans hopt_le_r
    have hstep_t : ∀ t : Fin K,
        ∑ π : Equiv.Perm (Fin n),
          (if (doublingStateSeq m (colsOf π) t.1).guess = some r then (1 : ℝ) else 0) *
            ∑ i : M, softmaxGrad (aParam m) (doublingStateSeq m (colsOf π) t.1).load i *
              o (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩) i ≤
        (1 / (n - t.1 : ℝ)) * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          guessGeBool (doublingStateSeq m (colsOf π) K) r = true).card : ℝ) := by
      intro t
      let tN : Fin n := ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩
      let stOfPref : (Fin tN.1 → Fin n) → DoublingState M := fun pref =>
        if h : ∃ π : Equiv.Perm (Fin n), ∀ s : Fin tN.1,
            π ⟨s.1, Nat.lt_trans s.2 tN.2⟩ = pref s then
          doublingStateSeq m (colsOf h.choose) t.1
        else
          DoublingState.init M
      have hstOfPref_eq : ∀ π : Equiv.Perm (Fin n),
          stOfPref (fun s : Fin tN.1 => π ⟨s.1, Nat.lt_trans s.2 tN.2⟩) =
            doublingStateSeq m (colsOf π) t.1 := by
        intro π
        have hex : ∃ π' : Equiv.Perm (Fin n), ∀ s : Fin tN.1,
            π' ⟨s.1, Nat.lt_trans s.2 tN.2⟩ = π ⟨s.1, Nat.lt_trans s.2 tN.2⟩ := ⟨π, fun _ => rfl⟩
        simp only [stOfPref, hex, ↓reduceDIte]
        exact hseq_pref t hex.choose π hex.choose_spec
      let ind : (Fin tN.1 → Fin n) → ℝ := fun pref =>
        if (stOfPref pref).guess = some r then 1 else 0
      let v : (Fin tN.1 → Fin n) → M → ℝ := fun pref =>
        softmaxGrad (aParam m) (stOfPref pref).load
      have hbound := sum_perm_adapted_inner_le tN o ho0 hoB ind
        (fun _ => by unfold ind; split_ifs <;> norm_num)
        v (fun pref i => softmaxGrad_nonneg _ _ i)
        (fun pref => (sum_softmaxGrad _ _).le)
      have hlhs : ∑ π : Equiv.Perm (Fin n),
            (if (doublingStateSeq m (colsOf π) t.1).guess = some r then (1 : ℝ) else 0) *
              ∑ i : M, softmaxGrad (aParam m) (doublingStateSeq m (colsOf π) t.1).load i *
                o (π tN) i =
          ∑ π : Equiv.Perm (Fin n),
            ind (fun s : Fin tN.1 => π ⟨s.1, Nat.lt_trans s.2 tN.2⟩) *
              ∑ i : M, v (fun s : Fin tN.1 => π ⟨s.1, Nat.lt_trans s.2 tN.2⟩) i * o (π tN) i := by
        refine Finset.sum_congr rfl fun π _ => ?_
        simp only [ind, v, hstOfPref_eq π]
      rw [hlhs]
      refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by
        have : (0 : ℝ) < (n - t.1 : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr tN.2)
        positivity))
      calc ∑ π : Equiv.Perm (Fin n), ind (fun s : Fin tN.1 => π ⟨s.1, Nat.lt_trans s.2 tN.2⟩)
          = ∑ π : Equiv.Perm (Fin n),
              if (doublingStateSeq m (colsOf π) t.1).guess = some r then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun π _ => by simp only [ind, hstOfPref_eq π]
        _ ≤ ∑ π : Equiv.Perm (Fin n),
              if guessGeBool (doublingStateSeq m (colsOf π) K) r = true then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun π _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso
              exact h2 (doublingStateSeq_guess_mono_le (colsOf π) t.2.le le_rfl r
                (by rw [guessGeBool_eq_true_iff]; exact ⟨r, h1, le_rfl⟩))
            · norm_num
            · exact le_rfl
        _ = ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
              guessGeBool (doublingStateSeq m (colsOf π) K) r = true).card : ℝ) := by
            rw [Finset.sum_boole]
    have hsum_cap : phaseCap m * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          guessGeBool (doublingStateSeq m (colsOf π) K) (r + 1) = true).card : ℝ) ≤
        (1 + Real.log m / aParam m + Real.exp (2 * aParam m)) *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            guessGeBool (doublingStateSeq m (colsOf π) K) r = true).card : ℝ) := by
      have h1 : ∑ π : Equiv.Perm (Fin n),
            (if guessGeBool (doublingStateSeq m (colsOf π) K) (r + 1) = true
              then phaseCap m else 0) ≤
          ∑ π : Equiv.Perm (Fin n),
            ((if guessGeBool (doublingStateSeq m (colsOf π) K) r = true then
                1 + Real.log m / aParam m else 0) +
              Real.exp (2 * aParam m) * ∑ t : Fin K,
                (if (doublingStateSeq m (colsOf π) t.1).guess = some r then (1 : ℝ) else 0) *
                  ∑ i : M, softmaxGrad (aParam m) (doublingStateSeq m (colsOf π) t.1).load i *
                    o (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩) i) :=
        Finset.sum_le_sum fun π _ => cap_indicator_le_potential_sum (colsOf π)
          (fun t => σ (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩)) r (href π)
      have hlhs_eq : ∑ π : Equiv.Perm (Fin n),
            (if guessGeBool (doublingStateSeq m (colsOf π) K) (r + 1) = true
              then phaseCap m else 0) =
          phaseCap m * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            guessGeBool (doublingStateSeq m (colsOf π) K) (r + 1) = true).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hrhs1_eq : ∑ π : Equiv.Perm (Fin n),
            (if guessGeBool (doublingStateSeq m (colsOf π) K) r = true then
              1 + Real.log m / aParam m else 0) =
          (1 + Real.log m / aParam m) * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            guessGeBool (doublingStateSeq m (colsOf π) K) r = true).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hlhs_eq, Finset.sum_add_distrib, hrhs1_eq, ← Finset.mul_sum, Finset.sum_comm] at h1
      have h2 : ∑ t : Fin K, ∑ π : Equiv.Perm (Fin n),
            (if (doublingStateSeq m (colsOf π) t.1).guess = some r then (1 : ℝ) else 0) *
              ∑ i : M, softmaxGrad (aParam m) (doublingStateSeq m (colsOf π) t.1).load i *
                o (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩) i ≤
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            guessGeBool (doublingStateSeq m (colsOf π) K) r = true).card : ℝ) := by
        calc _ ≤ ∑ t : Fin K, (1 / (n - t.1 : ℝ)) *
                ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
                  guessGeBool (doublingStateSeq m (colsOf π) K) r = true).card : ℝ) :=
              Finset.sum_le_sum fun t _ => hstep_t t
          _ = (∑ t : Fin K, (1 / (n - t.1 : ℝ))) *
                ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
                  guessGeBool (doublingStateSeq m (colsOf π) K) r = true).card : ℝ) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (harmonic_half_sum_le hK) (Nat.cast_nonneg _)
          _ = _ := one_mul _
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * aParam m)).le
      linarith
    have hcap_pos : 0 < 1 + Real.log m / aParam m + Real.exp (2 * aParam m) := by
      have h4 := four_le_phaseCap (Fintype.card_pos (α := M))
      unfold phaseCap at h4; linarith
    have hcap_def : phaseCap m = 4 * (1 + Real.log m / aParam m + Real.exp (2 * aParam m)) := by
      unfold phaseCap; ring
    rw [hcap_def] at hsum_cap
    nlinarith
  have htail_pow : ∀ j : ℕ,
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          guessGeBool (doublingStateSeq m (colsOf π) K) (rStar + (j : ℤ)) = true).card : ℝ) ≤
        ((1 / 4 : ℝ) ^ j) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, one_mul]
      exact_mod_cast Finset.card_filter_le _ _
    | succ j ih =>
      have hstep := htail_step j
      have hcast : rStar + ((j + 1 : ℕ) : ℤ) = (rStar + (j : ℤ)) + 1 := by omega
      rw [hcast]
      calc _ ≤ (1 / 4 : ℝ) * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
              guessGeBool (doublingStateSeq m (colsOf π) K) (rStar + (j : ℤ)) = true).card : ℝ) :=
            hstep
        _ ≤ (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ j) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 4 : ℝ) ^ (j + 1) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
            rw [pow_succ']; ring
  let N : ℕ := Finset.univ.sup fun π : Equiv.Perm (Fin n) =>
    match (doublingStateSeq m (colsOf π) K).guess with
    | none => 0
    | some r => (r - rStar).toNat
  have hguess_tele : ∀ π : Equiv.Perm (Fin n),
      guessVal (doublingStateSeq m (colsOf π) K) ≤
        (2 : ℝ) ^ rStar + ∑ j ∈ Finset.range N,
          ((2 : ℝ) ^ (rStar + (j : ℤ))) *
            (if guessGeBool (doublingStateSeq m (colsOf π) K) (rStar + ((j + 1 : ℕ) : ℤ)) = true
              then (1 : ℝ) else 0) := by
    intro π
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N,
        ((2 : ℝ) ^ (rStar + (j : ℤ))) *
          (if guessGeBool (doublingStateSeq m (colsOf π) K) (rStar + ((j + 1 : ℕ) : ℤ)) = true
            then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    cases hg : (doublingStateSeq m (colsOf π) K).guess with
    | none =>
      simp only [guessVal, hg]
      have hpos_star : (0 : ℝ) < (2 : ℝ) ^ rStar := by positivity
      linarith
    | some r =>
      by_cases hle : r ≤ rStar
      · have h1 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ rStar := zpow_le_zpow_right₀ (by norm_num) hle
        simp only [guessVal, hg]
        linarith
      · let d : ℕ := (r - rStar).toNat
        have hd_eq : r = rStar + (d : ℤ) := by omega
        have hd_le_N : d ≤ N := by
          have h := Finset.le_sup (f := fun π' : Equiv.Perm (Fin n) =>
            match (doublingStateSeq m (colsOf π') K).guess with
            | none => 0
            | some r' => (r' - rStar).toNat) (Finset.mem_univ π)
          simpa only [hg] using h
        have hsum_d : (2 : ℝ) ^ rStar + ∑ j ∈ Finset.range d, (2 : ℝ) ^ (rStar + (j : ℤ)) =
            (2 : ℝ) ^ (rStar + (d : ℤ)) := by
          clear hd_le_N hd_eq hle hg hsum_nn
          induction d with
          | zero => simp
          | succ d ih =>
            rw [Finset.sum_range_succ, ← add_assoc, ih]
            have hcast : rStar + ((d + 1 : ℕ) : ℤ) = (rStar + (d : ℤ)) + 1 := by omega
            rw [hcast, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
            ring
        have hsum_eq : ∑ j ∈ Finset.range d, (2 : ℝ) ^ (rStar + (j : ℤ)) ≤
            ∑ j ∈ Finset.range N,
              ((2 : ℝ) ^ (rStar + (j : ℤ))) *
                (if guessGeBool (doublingStateSeq m (colsOf π) K)
                    (rStar + ((j + 1 : ℕ) : ℤ)) = true then (1 : ℝ) else 0) := by
          calc ∑ j ∈ Finset.range d, (2 : ℝ) ^ (rStar + (j : ℤ))
              = ∑ j ∈ Finset.range d,
                  ((2 : ℝ) ^ (rStar + (j : ℤ))) *
                    (if guessGeBool (doublingStateSeq m (colsOf π) K)
                        (rStar + ((j + 1 : ℕ) : ℤ)) = true then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjd : j < d := Finset.mem_range.mp hj
                have hge : guessGeBool (doublingStateSeq m (colsOf π) K)
                    (rStar + ((j + 1 : ℕ) : ℤ)) = true := by
                  rw [guessGeBool_eq_true_iff]; exact ⟨r, hg, by omega⟩
                rw [ite_eq_left hge, mul_one]
            _ ≤ ∑ j ∈ Finset.range N,
                  ((2 : ℝ) ^ (rStar + (j : ℤ))) *
                    (if guessGeBool (doublingStateSeq m (colsOf π) K)
                        (rStar + ((j + 1 : ℕ) : ℤ)) = true then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd_le_N) ?_
                intro j _ _
                exact mul_nonneg (by positivity) (by split_ifs <;> norm_num)
        simp only [guessVal, hg, hd_eq]
        linarith
  have hsum_guess : (∑ π : Equiv.Perm (Fin n), guessVal (doublingStateSeq m (colsOf π) K)) ≤
      (3 * opt) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have h1 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hguess_tele π
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_comm] at h1
    have hgeom : ∑ j ∈ Finset.range N,
        ∑ π : Equiv.Perm (Fin n),
          ((2 : ℝ) ^ (rStar + (j : ℤ))) *
            (if guessGeBool (doublingStateSeq m (colsOf π) K) (rStar + ((j + 1 : ℕ) : ℤ)) = true
              then (1 : ℝ) else 0) ≤
        ((1 / 2 : ℝ) * (2 : ℝ) ^ rStar) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      calc _ = ∑ j ∈ Finset.range N,
              ((2 : ℝ) ^ (rStar + (j : ℤ))) *
                ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
                  guessGeBool (doublingStateSeq m (colsOf π) K)
                    (rStar + ((j + 1 : ℕ) : ℤ)) = true).card : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum, Finset.sum_boole]
        _ ≤ ∑ j ∈ Finset.range N,
              ((2 : ℝ) ^ (rStar + (j : ℤ))) *
                (((1 / 4 : ℝ) ^ (j + 1)) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (htail_pow (j + 1)) (by positivity)
        _ = ((1 / 4 : ℝ) * (2 : ℝ) ^ rStar * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j) *
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, pow_succ']
            have hpow : (2 : ℝ) ^ j * (1 / 4 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
              rw [← mul_pow]; norm_num
            calc (2 : ℝ) ^ rStar * (2 : ℝ) ^ j * (1 / 4 * (1 / 4) ^ j * ↑(Fintype.card _))
                = (1 / 4) * (2 : ℝ) ^ rStar * ((2 : ℝ) ^ j * (1 / 4) ^ j) * ↑(Fintype.card _) := by
                  ring
              _ = (1 / 4) * (2 : ℝ) ^ rStar * (1 / 2) ^ j * ↑(Fintype.card _) := by rw [hpow]
        _ ≤ ((1 / 4 : ℝ) * (2 : ℝ) ^ rStar * 2) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
            have hsum_half : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
              have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by
                ring
              rw [heq]; linarith
            gcongr
        _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ rStar) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by ring
    have htotal : (∑ π : Equiv.Perm (Fin n), guessVal (doublingStateSeq m (colsOf π) K)) ≤
        ((3 / 2 : ℝ) * (2 : ℝ) ^ rStar) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      have hcomm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (2 : ℝ) ^ rStar =
          (2 : ℝ) ^ rStar * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := mul_comm _ _
      linarith
    have h3opt : (3 / 2 : ℝ) * (2 : ℝ) ^ rStar ≤ 3 * opt := by linarith
    exact htotal.trans (mul_le_mul_of_nonneg_right h3opt hcard_pos.le)
  have hsum_ne_top : (∑ π : Equiv.Perm (Fin n),
      Finset.univ.sup (phaseCumLoad m (colsOf π) K)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun π _ => hsup_ne_top π
  have hreal_bound :
      (∑ π : Equiv.Perm (Fin n), Finset.univ.sup (phaseCumLoad m (colsOf π) K)).toReal ≤
        (6 * phaseCap m * opt) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [ENNReal.toReal_sum (fun π _ => hsup_ne_top π)]
    calc ∑ π : Equiv.Perm (Fin n), (Finset.univ.sup (phaseCumLoad m (colsOf π) K)).toReal
        ≤ ∑ π : Equiv.Perm (Fin n),
            2 * phaseCap m * guessVal (doublingStateSeq m (colsOf π) K) :=
          Finset.sum_le_sum fun π _ => hsup_le π
      _ = 2 * phaseCap m *
            ∑ π : Equiv.Perm (Fin n), guessVal (doublingStateSeq m (colsOf π) K) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * phaseCap m * ((3 * opt) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
          have hcap_nonneg : 0 ≤ 2 * phaseCap m := by
            have := four_le_phaseCap (Fintype.card_pos (α := M)); linarith
          exact mul_le_mul_of_nonneg_left hsum_guess hcap_nonneg
      _ = (6 * phaseCap m * opt) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by ring
  have hcard_ne0 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hcard_netop : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_le_iff_le_mul (Or.inl hcard_ne0) (Or.inl hcard_netop),
    ← ENNReal.ofReal_toReal hsum_ne_top, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by
      have := four_le_phaseCap (Fintype.card_pos (α := M)); positivity)]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- Main quantitative upper bound for `twoPhaseDoublingAlg`:
for any feasible instance `I` with `0 < I.optMakespan < ⊤`,
`expectedMakespan ≤ 12 * phaseCap m * optMakespan`. -/
theorem twoPhaseDoublingAlg_expectedMakespan_le {n : ℕ}
    (I : UnrelatedInstance M (Fin n)) (hpos : 0 < I.optMakespan) (hfin : I.optMakespan ≠ ⊤) :
    (twoPhaseDoublingAlg M n).expectedMakespan I ≤
      ENNReal.ofReal (12 * phaseCap (Fintype.card M)) * I.optMakespan := by
  classical
  let m := Fintype.card M
  obtain ⟨σ, hσ⟩ := I.exists_makespan_eq_optMakespan
  have hσ_pos : 0 < I.makespan σ := hσ.symm ▸ hpos
  have hσ_fin : I.makespan σ ≠ ⊤ := hσ.symm ▸ hfin
  let K1 : ℕ := n / 2
  let K2 : ℕ := n - n / 2
  have hK1 : K1 ≤ (n + 1) / 2 := by omega
  have hK2 : K2 ≤ (n + 1) / 2 := by omega
  let cols1 : Equiv.Perm (Fin n) → Fin K1 → M → ℝ≥0∞ :=
    fun π t i => I.procTime i (π ⟨t.1, Nat.lt_of_lt_of_le t.2 (by omega)⟩)
  let cols2 : Equiv.Perm (Fin n) → Fin K2 → M → ℝ≥0∞ :=
    fun π t i => I.procTime i (π ⟨n / 2 + t.1, by omega⟩)
  have hrun_le : ∀ π : Equiv.Perm (Fin n),
      (twoPhaseDoublingAlg M n).runMakespan I π ≤
        Finset.univ.sup (phaseCumLoad m (cols1 π) K1) +
        Finset.univ.sup (phaseCumLoad m (cols2 π) K2) := by
    intro π
    rw [DetOnlineAlg.runMakespan_le_iff]
    intro i
    have hload_steps : I.load ((twoPhaseDoublingAlg M n).runAssign I π) i =
        ∑ t : Fin n,
          if (twoPhaseDoublingAlg M n).stepAssign I π t = i then I.procTime i (π t) else 0 := by
      rw [I.load_eq_sum]
      refine (Equiv.sum_comp π _).symm.trans ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [DetOnlineAlg.runAssign_apply, Equiv.symm_apply_apply]
    have hstep1 : ∀ t : Fin K1,
        (twoPhaseDoublingAlg M n).stepAssign I π ⟨t.1, by omega⟩ =
          doublingStepChoice m (cols1 π) t := by
      intro t
      rw [DetOnlineAlg.stepAssign_eq]
      unfold twoPhaseDoublingAlg doublingPrefixChoice
      dsimp only
      rw [dite_eq_left t.2]
      have haux : ∀ k (hk : k ≤ t.1),
          doublingStateSeq m (DetOnlineAlg.revealedPrefix I π ⟨t.1, by omega⟩) k =
            doublingStateSeq m (cols1 π) k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hlt1 : k < t.1 + 1 := by omega
          have hlt2 : k < K1 := by omega
          simp only [doublingStateSeq, hlt1, hlt2, ↓reduceDIte]
          rw [ih (by omega)]
          rfl
      unfold doublingStepChoice
      rw [haux t.1 le_rfl]
      rfl
    have hstep2 : ∀ t : Fin K2,
        (twoPhaseDoublingAlg M n).stepAssign I π ⟨n / 2 + t.1, by omega⟩ =
          doublingStepChoice m (cols2 π) t := by
      intro t
      rw [DetOnlineAlg.stepAssign_eq]
      unfold twoPhaseDoublingAlg doublingPrefixChoice
      dsimp only
      have hge : ¬ (n / 2 + t.1 < n / 2) := by omega
      rw [dite_eq_right hge]
      have hsub : n / 2 + t.1 - n / 2 = t.1 := by omega
      have haux : ∀ k (hk : k ≤ t.1),
          doublingStateSeq m
            (fun s : Fin (n / 2 + t.1 - n / 2 + 1) =>
              DetOnlineAlg.revealedPrefix I π ⟨n / 2 + t.1, by omega⟩
                ⟨n / 2 + s.1, by dsimp only; omega⟩) k =
            doublingStateSeq m (cols2 π) k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hlt1 : k < n / 2 + t.1 - n / 2 + 1 := by omega
          have hlt2 : k < K2 := by omega
          simp only [doublingStateSeq, hlt1, hlt2, ↓reduceDIte]
          rw [ih (by omega)]
          rfl
      unfold doublingStepChoice
      have hst_eq := haux t.1 le_rfl
      simp only [Fin.val_mk, hsub] at hst_eq ⊢
      rw [hst_eq]
      rfl
    have hsplit : (∑ t : Fin n,
          if (twoPhaseDoublingAlg M n).stepAssign I π t = i then I.procTime i (π t) else 0) =
        phaseCumLoad m (cols1 π) K1 i + phaseCumLoad m (cols2 π) K2 i := by
      rw [phaseCumLoad_eq_sum, phaseCumLoad_eq_sum]
      let e : Fin K1 ⊕ Fin K2 ≃ Fin n :=
        { toFun := Sum.elim (fun t => ⟨t.1, by omega⟩) (fun t => ⟨n / 2 + t.1, by omega⟩)
          invFun := fun t =>
            if h : t.1 < n / 2 then Sum.inl ⟨t.1, h⟩ else Sum.inr ⟨t.1 - n / 2, by omega⟩
          left_inv := by
            rintro (t | t)
            · have ht : t.1 < n / 2 := t.2
              simp [ht]
            · have : ¬ n / 2 + t.1 < n / 2 := by omega
              simp only [Sum.elim_inr, this, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
              omega
          right_inv := by
            intro t
            by_cases h : t.1 < n / 2
            · simp [h]
            · simp only [h, ↓reduceDIte, Sum.elim_inr, Fin.ext_iff]
              omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, hstep1 t, cols1]
        rfl
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [e, Equiv.coe_fn_mk, Sum.elim_inr, hstep2 t, cols2]
        rfl
    rw [hload_steps, hsplit]
    exact add_le_add (Finset.le_sup (Finset.mem_univ i)) (Finset.le_sup (Finset.mem_univ i))
  let shiftPerm : Equiv.Perm (Fin n) :=
    { toFun := fun t => if h : t.1 < K2 then ⟨n / 2 + t.1, by omega⟩
        else ⟨t.1 - K2, by omega⟩
      invFun := fun t => if h : t.1 < n / 2 then ⟨K2 + t.1, by omega⟩
        else ⟨t.1 - n / 2, by omega⟩
      left_inv := by
        intro t
        by_cases h : t.1 < K2
        · have h2 : ¬ n / 2 + t.1 < n / 2 := by omega
          simp only [h, ↓reduceDIte, h2, Fin.ext_iff]; omega
        · have h2 : t.1 - K2 < n / 2 := by omega
          simp only [h, ↓reduceDIte, h2, Fin.ext_iff]; omega
      right_inv := by
        intro t
        by_cases h : t.1 < n / 2
        · have h2 : ¬ K2 + t.1 < K2 := by omega
          simp only [h, ↓reduceDIte, h2, Fin.ext_iff]; omega
        · have h2 : t.1 - n / 2 < K2 := by omega
          simp only [h, ↓reduceDIte, h2, Fin.ext_iff]; omega }
  have hphase2_eq :
      (∑ π : Equiv.Perm (Fin n), Finset.univ.sup (phaseCumLoad m (cols2 π) K2)) =
      (∑ π : Equiv.Perm (Fin n), Finset.univ.sup (phaseCumLoad m
        (fun t : Fin K2 => fun i => I.procTime i (π ⟨t.1, Nat.lt_of_lt_of_le t.2 (by omega)⟩))
        K2)) := by
    refine (Equiv.sum_comp (Equiv.mulRight shiftPerm.symm) _).symm.trans ?_
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 2
    funext t i
    change I.procTime i ((π * shiftPerm.symm) ⟨n / 2 + t.1, by omega⟩) =
      I.procTime i (π ⟨t.1, Nat.lt_of_lt_of_le t.2 (by omega)⟩)
    rw [Equiv.Perm.mul_apply]
    have hnot : ¬ (n / 2 + t.1 < n / 2) := by omega
    have hval : shiftPerm.symm ⟨n / 2 + t.1, by omega⟩ =
        ⟨t.1, Nat.lt_of_lt_of_le t.2 (by omega)⟩ := by
      simp only [shiftPerm, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, Fin.ext_iff]
      omega
    rw [hval]
  have hb1 := single_phase_expected_makespan_le hK1 I σ hσ_pos hσ_fin
  have hb2 := single_phase_expected_makespan_le hK2 I σ hσ_pos hσ_fin
  rw [DetOnlineAlg.expectedMakespan_eq_avg]
  calc (∑ π : Equiv.Perm (Fin n), (twoPhaseDoublingAlg M n).runMakespan I π) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)
      ≤ (∑ π : Equiv.Perm (Fin n),
          (Finset.univ.sup (phaseCumLoad m (cols1 π) K1) +
           Finset.univ.sup (phaseCumLoad m (cols2 π) K2))) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
        gcongr with π _
        exact hrun_le π
    _ = (∑ π : Equiv.Perm (Fin n), Finset.univ.sup (phaseCumLoad m (cols1 π) K1)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) +
        (∑ π : Equiv.Perm (Fin n), Finset.univ.sup (phaseCumLoad m (cols2 π) K2)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
        rw [Finset.sum_add_distrib, ENNReal.add_div]
    _ ≤ ENNReal.ofReal (6 * phaseCap m * (I.makespan σ).toReal) +
        ENNReal.ofReal (6 * phaseCap m * (I.makespan σ).toReal) := by
        rw [hphase2_eq]
        exact add_le_add hb1 hb2
    _ = ENNReal.ofReal (12 * phaseCap m) * I.optMakespan := by
        have hcap_nn : 0 ≤ phaseCap m := by
          have := four_le_phaseCap (Fintype.card_pos (α := M)); linarith
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show 6 * phaseCap m * (I.makespan σ).toReal + 6 * phaseCap m * (I.makespan σ).toReal =
            12 * phaseCap m * (I.makespan σ).toReal by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hσ_fin, hσ]

end PhaseAnalysis

/-- **Theorem 1** (`main.tex:360-362`):
there exists a universal constant `C > 0` (namely `C = 576`) and a strictly causal deterministic
online algorithm for unrelated-machine makespan minimization under uniformly random job arrivals
that is `O(log m / log log m)`-competitive: for all finite `M` with `|M| ≥ 3`, all `n : ℕ`, and
all feasible instances `I : UnrelatedInstance M (Fin n)` with `0 < I.optMakespan < ⊤`,
`expectedMakespan I ≤ (576 * log |M| / log log |M|) * optMakespan I`. -/
theorem exists_unrelated_online_alg_competitive :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type*) [Fintype M] [Nonempty M], 3 ≤ Fintype.card M →
        ∀ (n : ℕ), ∃ A : DetOnlineAlg M n,
          ∀ (I : UnrelatedInstance M (Fin n)),
            0 < I.optMakespan → I.optMakespan ≠ ⊤ →
              A.expectedMakespan I ≤
                ENNReal.ofReal (C * (Real.log (Fintype.card M) /
                  Real.log (Real.log (Fintype.card M)))) * I.optMakespan := by
  refine ⟨576, by norm_num, fun M _ _ hm n => ⟨twoPhaseDoublingAlg M n, fun I hpos hfin => ?_⟩⟩
  refine (twoPhaseDoublingAlg_expectedMakespan_le I hpos hfin).trans ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
  have hrat := potential_ratio_le hm
  unfold phaseCap
  have h576 : 576 * (Real.log (Fintype.card M) / Real.log (Real.log (Fintype.card M))) =
      48 * (12 * Real.log (Fintype.card M) / Real.log (Real.log (Fintype.card M))) := by ring
  rw [h576]
  linarith

end Papers.arxiv_2405_07949
