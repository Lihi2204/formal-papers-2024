module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dawes, "Selective algorithm processing
   of subset sum distributions", arXiv:2409.11076, https://arxiv.org/abs/2409.11076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11076.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Selective Dynamic Programming Operators: DP, SDP, RVDP, and Useful-Bin Heuristic

This module formalizes the per-bin and repeated-value operators of Section 3.1 of Nick Dawes,
*"Selective Algorithm Processing of Subset Sum Distributions"* (`arXiv:2409.11076`,
`main.tex:68-139`):

- Candidate processing and new-sum recording (§3.1.2–§3.1.3, `main.tex:68-88`).
- Additive dynamic programming (DP, §3.1.4, `main.tex:90-95`).
- Subtractive dynamic programming (SDP, §3.1.5, `main.tex:97-111`) via the doubly linked list of
  uncomputed sums, with exact equivalence to DP on each bin.
- Repeated-value dynamic programming (RVDP, §3.1.6, `main.tex:113-118`) and its global `≤ T`
  candidate-evaluation bound.
- Per-bin DP/SDP work estimation and selection (§3.1.7, `main.tex:120-133`).
- Useful source-bin heuristic (§3.1.8, `main.tex:135-139`) and proof that it preserves exactness.

## Main definitions

- `recordNewSum`, `processCandidate`, `processCandidates`, `recordIfNewList`: state updates.
- `dpCandidates`, `sdpInspected`, `sdpCandidates`, `sdpExactCandidates`, `rvdpCandidates`.
- `estimateDP`, `estimateSDP`, `BinAlgo`, `selectBinAlgo`, `isUsefulSourceBin`.

## Main results

- `sdp_exact_eq_dp_new_sums`: on any bin `j`, SDP produces the exact same new subset sums as DP.
- `sdpInspected_length_le_estimateSDP_add_two`: upper bound relating SDP checks to `c3 + c4`.
- `nonUsefulSourceBin_no_new_sums`: skipping non-useful source bins drops zero new sums.
- `rvdp_step_complete` and `sum_card_recent_le_target`: RVDP completeness and global `≤ T`
  candidate bound.
-/

public section

namespace Papers.arxiv_2409_11076

open scoped List

/-! ### Candidate recording and mid-step invariant (§3.1.2–§3.1.3) -/

/-- Record a newly computed sum `x ∈ 1..T` at 1-based step `stepIdx` (`main.tex:77-88`):
1. `s_x ← stepIdx`,
2. update bin `d = binOf x`,
3. append `x` to `recent` (`h`),
4. remove `x` from the uncomputed doubly linked list. -/
@[expose] def recordNewSum {cfg : BinConfig} (stepIdx : ℕ) (st : SelectiveState cfg) (x : ℕ) :
    SelectiveState cfg :=
  let d := cfg.binOf x
  { firstIdx := fun y => if y = x then stepIdx else st.firstIdx y
    bins := fun j => if j = d then (st.bins j).insertNew cfg j st.uncomp x else st.bins j
    uncomp := st.uncomp.remove x
    recent := st.recent ++ [x]
    stepsProcessed := st.stepsProcessed
    totalConsidered := st.totalConsidered
    binOps := st.binOps }

/-- Action taken on a candidate sum `y` (`main.tex:68-74`): count `y` as considered; if `1 ≤ y ≤ T`
and `s_y = 0`, record `y` as newly computed; otherwise ignore `y` as duplicate/out-of-range. -/
@[expose] def processCandidate {cfg : BinConfig} (stepIdx : ℕ) (st : SelectiveState cfg)
    (y : ℕ) : SelectiveState cfg :=
  let st1 := { st with totalConsidered := st.totalConsidered + 1 }
  if 1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0 then
    recordNewSum stepIdx st1 y
  else
    st1

theorem processCandidate_of_firstIdx_pos {cfg : BinConfig} (stepIdx : ℕ)
    (st : SelectiveState cfg) {y : ℕ} (hy : 0 < st.firstIdx y) :
    processCandidate stepIdx st y = { st with totalConsidered := st.totalConsidered + 1 } := by
  unfold processCandidate
  have hne : st.firstIdx y ≠ 0 := Nat.ne_of_gt hy
  simp [hne]

/-- Record a newly computed sum without incrementing `totalConsidered` (used when `totalConsidered`
has already been charged for the inspected SDP uncomputed sums). -/
@[expose] def recordIfNew {cfg : BinConfig} (stepIdx : ℕ) (st : SelectiveState cfg)
    (y : ℕ) : SelectiveState cfg :=
  if 1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0 then
    recordNewSum stepIdx st y
  else
    st

/-- Fold `processCandidate` over a list of candidate sums. -/
@[expose] def processCandidates {cfg : BinConfig} (stepIdx : ℕ) (st : SelectiveState cfg)
    (cands : List ℕ) : SelectiveState cfg :=
  cands.foldl (processCandidate stepIdx) st

theorem processCandidates_nil {cfg : BinConfig} (stepIdx : ℕ) (st : SelectiveState cfg) :
    processCandidates stepIdx st [] = st := rfl

/-- Fold `recordIfNew` over a list of verified candidate sums. -/
@[expose] def recordIfNewList {cfg : BinConfig} (stepIdx : ℕ) (st : SelectiveState cfg)
    (cands : List ℕ) : SelectiveState cfg :=
  cands.foldl (recordIfNew stepIdx) st

/-- Mid-step invariant while processing item `v[k]` (1-based index `k + 1`), where `S₀` is the
pre-step achieved set `achievableSums (v.take k) T` and `S` is the currently recorded achieved set
satisfying `S₀ ⊆ S ⊆ achievableSums (v.take (k + 1)) T`. -/
structure MidStepValid {cfg : BinConfig} (v : List ℕ) (k : ℕ) (activeUniv S : Finset ℕ)
    (st : SelectiveState cfg) : Prop where
  /-- Index `k` is in bounds of `v`. -/
  hk : k < v.length
  /-- The current item `v[k]` is strictly positive. -/
  hv_pos : 0 < v[k]
  /-- Active universe lies inside `1..T`. -/
  univ_subset : activeUniv ⊆ Finset.Icc 1 cfg.target
  /-- Pre-step achieved sums lie inside `S`. -/
  pre_subset : achievableSums (v.take k) cfg.target ⊆ S
  /-- `S` lies inside the post-step achieved sums. -/
  subset_post : S ⊆ achievableSums (v.take (k + 1)) cfg.target
  /-- All post-step achieved sums lie in the active universe. -/
  post_subset_univ : achievableSums (v.take (k + 1)) cfg.target ⊆ activeUniv
  /-- Step counter is still `k` during the step. -/
  steps_eq : st.stepsProcessed = k
  /-- `firstIdx x > 0` iff `x ∈ S`. -/
  firstIdx_pos_iff : ∀ x, 0 < st.firstIdx x ↔ x ∈ S
  /-- Entries already computed before step `k + 1` have index `≤ k`, and new ones have `k + 1`. -/
  firstIdx_le_of_pre : ∀ x ∈ achievableSums (v.take k) cfg.target, st.firstIdx x ≤ k
  /-- Backtracking invariant holds at horizon `k + 1`. -/
  backtrack : SelectiveState.BacktrackValid v cfg.target (k + 1) st.firstIdx
  /-- Every bin summary matches `(S, activeUniv \ S)`. -/
  bins_consistent : ∀ j, BinSummary.Consistent cfg j S (activeUniv \ S) (st.bins j)
  /-- Doubly linked list matches `activeUniv \ S`. -/
  uncomp_consistent : UncomputedList.Consistent (activeUniv \ S) st.uncomp
  /-- `recent` has no duplicates. -/
  recent_nodup : st.recent.Nodup
  /-- `recent` holds exactly `S \ S₀`. -/
  recent_mem : ∀ x, x ∈ st.recent ↔ x ∈ S \ achievableSums (v.take k) cfg.target

/-- Begin processing item `v[k]` from a valid state `st₀` by clearing `recent`. -/
theorem midStepValid_start {cfg : BinConfig} {v : List ℕ} {k : ℕ} {activeUniv : Finset ℕ}
    {st₀ : SelectiveState cfg} (hst : st₀.Valid v k activeUniv) (hk : k < v.length)
    (hv_pos : 0 < v[k]) (hpost : achievableSums (v.take (k + 1)) cfg.target ⊆ activeUniv) :
    MidStepValid v k activeUniv (achievableSums (v.take k) cfg.target)
      { st₀ with recent := [] } where
  hk := hk
  hv_pos := hv_pos
  univ_subset := hst.univ_subset
  pre_subset := Finset.Subset.refl _
  subset_post := achievableSums_take_mono (Nat.le_succ k)
  post_subset_univ := hpost
  steps_eq := hst.steps_eq
  firstIdx_pos_iff := hst.firstIdx_pos_iff
  firstIdx_le_of_pre x hx := by
    have hpos : 0 < st₀.firstIdx x := (hst.firstIdx_pos_iff x).2 hx
    exact (hst.backtrack x (st₀.firstIdx x) rfl hpos).1
  backtrack x i h hpos := by
    have hb := hst.backtrack x i h hpos
    exact ⟨le_trans hb.1 (Nat.le_succ k), hb.2⟩
  bins_consistent := hst.bins_consistent
  uncomp_consistent := hst.uncomp_consistent
  recent_nodup := List.nodup_nil
  recent_mem x := by simp

private theorem recordIfNew_midStepValid {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv S : Finset ℕ} {st : SelectiveState cfg}
    (hm : MidStepValid v k activeUniv S st) {y : ℕ}
    (hy_valid : 1 ≤ y → y ≤ cfg.target → y ∈ achievableSums (v.take (k + 1)) cfg.target) :
    MidStepValid v k activeUniv
      (if 1 ≤ y ∧ y ≤ cfg.target then insert y S else S)
      (recordIfNew (k + 1) st y) := by
  unfold recordIfNew
  split_ifs with hcond hfull hfull'
  · have hyPost : y ∈ achievableSums (v.take (k + 1)) cfg.target := hy_valid hcond.1 hcond.2
    have hyUniv : y ∈ activeUniv := hm.post_subset_univ hyPost
    have h0 : st.firstIdx y = 0 := hfull.2.2
    have hyNotS : y ∉ S := by
      intro hyS; have := (hm.firstIdx_pos_iff y).2 hyS; omega
    have hyNotPre : y ∉ achievableSums (v.take k) cfg.target :=
      fun h => hyNotS (hm.pre_subset h)
    have hyU : y ∈ activeUniv \ S := Finset.mem_sdiff.2 ⟨hyUniv, hyNotS⟩
    have hSdiff : activeUniv \ insert y S = (activeUniv \ S).erase y := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hyB : y ∈ cfg.binRange (cfg.binOf y) := cfg.mem_binRange_binOf hcond.1 hcond.2
    have hRecentIns : insert y S \ achievableSums (v.take k) cfg.target =
        insert y (S \ achievableSums (v.take k) cfg.target) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hzS, hzPre⟩
        · left; rfl
        · right; exact ⟨hzS, hzPre⟩
      · rintro (rfl | ⟨hzS, hzPre⟩)
        · exact ⟨Or.inl rfl, hyNotPre⟩
        · exact ⟨Or.inr hzS, hzPre⟩
    have hyNotRec : y ∉ st.recent := by
      intro h; exact hyNotS (Finset.mem_sdiff.1 ((hm.recent_mem y).1 h)).1
    refine
      { hk := hm.hk
        hv_pos := hm.hv_pos
        univ_subset := hm.univ_subset
        pre_subset := hm.pre_subset.trans (Finset.subset_insert y S)
        subset_post := Finset.insert_subset_iff.2 ⟨hyPost, hm.subset_post⟩
        post_subset_univ := hm.post_subset_univ
        steps_eq := hm.steps_eq
        firstIdx_pos_iff := fun x => ?_
        firstIdx_le_of_pre := fun x hx => ?_
        backtrack := fun x i hEq hpos => ?_
        bins_consistent := fun j => ?_
        uncomp_consistent := ?_
        recent_nodup := ?_
        recent_mem := fun x => ?_ }
    · simp only [recordNewSum, Finset.mem_insert]
      split_ifs with hxy
      · subst hxy; simp
      · rw [hm.firstIdx_pos_iff]; tauto
    · simp only [recordNewSum]
      have hxy : x ≠ y := fun hEq => hyNotPre (hEq ▸ hx)
      simp only [hxy, ↓reduceIte]
      exact hm.firstIdx_le_of_pre x hx
    · simp only [recordNewSum] at hEq
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte] at hEq
        subst hEq
        refine ⟨le_rfl, Nat.succ_le_of_lt hm.hk, hcond.1, hcond.2, ?_⟩
        have hkLt : k < v.length := hm.hk
        have hget : v.getD (k + 1 - 1) 0 = v[k] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]
        rw [hget]
        refine ⟨hm.hv_pos, ?_⟩
        rw [achievableSums_take_succ hkLt, mem_stepSums_iff] at hyPost
        rcases hyPost.2.2 with hpre | heq | ⟨z, hzPre, hsum⟩
        · exact (hyNotPre hpre).elim
        · left; exact heq
        · right
          have hvpos : 0 < v[k] := hm.hv_pos
          have hz1 : 1 ≤ z := (Finset.mem_Icc.1 (achievableSums_subset_Icc _ _ hzPre)).1
          have hlt : v[k] < x := by omega
          have hsub : x - v[k] = z := by omega
          have hzne : z ≠ x := by omega
          have hzS : z ∈ S := hm.pre_subset hzPre
          have hzPos : 0 < st.firstIdx z := (hm.firstIdx_pos_iff z).2 hzS
          have hzLe : st.firstIdx z ≤ k := hm.firstIdx_le_of_pre z hzPre
          refine ⟨hlt, ?_, ?_⟩
          · simp only [recordNewSum, hsub, hzne, ↓reduceIte]; exact hzPos
          · simp only [recordNewSum, hsub, hzne, ↓reduceIte]; omega
      · simp only [hxy, ↓reduceIte] at hEq
        have hb := hm.backtrack x i hEq hpos
        refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, ?_⟩
        rcases hb.2.2.2.2.2 with heq | ⟨hlt, hprevPos, hprevLt⟩
        · left; exact heq
        · right
          have hne : x - v.getD (i - 1) 0 ≠ y := by
            intro hEqY; rw [hEqY] at hprevPos; omega
          refine ⟨hlt, ?_, ?_⟩
          · simp only [recordNewSum, hne, ↓reduceIte]; exact hprevPos
          · simp only [recordNewSum, hne, ↓reduceIte]; exact hprevLt
    · rw [hSdiff]
      simp only [recordNewSum]
      split_ifs with hjd
      · subst hjd
        exact BinSummary.consistent_insertNew (hm.bins_consistent (cfg.binOf y))
          hm.uncomp_consistent hyU hyNotS hyB
      · have hyNotBj : y ∉ cfg.binRange j := by
          intro hmem
          exact hjd ((cfg.mem_binRange_iff_binOf hcond.1 hcond.2 j).1 hmem)
        exact BinSummary.consistent_other_bin (hm.bins_consistent j) hyNotBj
    · rw [hSdiff]
      exact UncomputedList.consistent_remove hm.uncomp_consistent y
    · simp only [recordNewSum, List.nodup_append, hm.recent_nodup, List.nodup_singleton,
        List.mem_singleton, ne_eq, true_and]
      intro a ha b hbEq
      subst hbEq
      exact fun hEq => hyNotRec (hEq ▸ ha)
    · rw [hRecentIns]
      simp only [recordNewSum, List.mem_append, List.mem_singleton, Finset.mem_insert,
        hm.recent_mem]
      tauto
  · have h0 : st.firstIdx y ≠ 0 := fun h => hfull ⟨hcond.1, hcond.2, h⟩
    have hyS : y ∈ S := (hm.firstIdx_pos_iff y).1 (Nat.pos_of_ne_zero h0)
    rw [Finset.insert_eq_of_mem hyS]
    exact hm
  · exact (hcond ⟨hfull'.1, hfull'.2.1⟩).elim
  · exact hm

theorem processCandidate_midStepValid {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv S : Finset ℕ} {st : SelectiveState cfg}
    (hm : MidStepValid v k activeUniv S st) {y : ℕ}
    (hy_valid : 1 ≤ y → y ≤ cfg.target → y ∈ achievableSums (v.take (k + 1)) cfg.target) :
    MidStepValid v k activeUniv
      (if 1 ≤ y ∧ y ≤ cfg.target then insert y S else S)
      (processCandidate (k + 1) st y) := by
  have hm1 : MidStepValid v k activeUniv S
      { st with totalConsidered := st.totalConsidered + 1 } :=
    { hk := hm.hk, hv_pos := hm.hv_pos, univ_subset := hm.univ_subset
      pre_subset := hm.pre_subset, subset_post := hm.subset_post
      post_subset_univ := hm.post_subset_univ, steps_eq := hm.steps_eq
      firstIdx_pos_iff := hm.firstIdx_pos_iff, firstIdx_le_of_pre := hm.firstIdx_le_of_pre
      backtrack := hm.backtrack, bins_consistent := hm.bins_consistent
      uncomp_consistent := hm.uncomp_consistent, recent_nodup := hm.recent_nodup
      recent_mem := hm.recent_mem }
  exact recordIfNew_midStepValid hm1 hy_valid

theorem processCandidate_totalConsidered {cfg : BinConfig} (stepIdx : ℕ)
    (st : SelectiveState cfg) (y : ℕ) :
    (processCandidate stepIdx st y).totalConsidered = st.totalConsidered + 1 := by
  by_cases h : 1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0
  · simp [processCandidate, recordNewSum, h]
  · simp [processCandidate, h]

theorem processCandidate_binOps {cfg : BinConfig} (stepIdx : ℕ)
    (st : SelectiveState cfg) (y : ℕ) :
    (processCandidate stepIdx st y).binOps = st.binOps := by
  by_cases h : 1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0
  · simp [processCandidate, recordNewSum, h]
  · simp [processCandidate, h]

theorem recordIfNew_totalConsidered {cfg : BinConfig} (stepIdx : ℕ)
    (st : SelectiveState cfg) (y : ℕ) :
    (recordIfNew stepIdx st y).totalConsidered = st.totalConsidered := by
  by_cases h : 1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0
  · simp [recordIfNew, recordNewSum, h]
  · simp [recordIfNew, h]

theorem recordIfNew_binOps {cfg : BinConfig} (stepIdx : ℕ)
    (st : SelectiveState cfg) (y : ℕ) :
    (recordIfNew stepIdx st y).binOps = st.binOps := by
  by_cases h : 1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0
  · simp [recordIfNew, recordNewSum, h]
  · simp [recordIfNew, h]

theorem processCandidates_totalConsidered {cfg : BinConfig} (stepIdx : ℕ)
    (st : SelectiveState cfg) (cands : List ℕ) :
    (processCandidates stepIdx st cands).totalConsidered = st.totalConsidered + cands.length := by
  induction cands generalizing st with
  | nil => simp [processCandidates]
  | cons y ys ih =>
    change (processCandidates stepIdx (processCandidate stepIdx st y) ys).totalConsidered =
      st.totalConsidered + (ys.length + 1)
    rw [ih, processCandidate_totalConsidered]
    omega

theorem processCandidates_binOps {cfg : BinConfig} (stepIdx : ℕ)
    (st : SelectiveState cfg) (cands : List ℕ) :
    (processCandidates stepIdx st cands).binOps = st.binOps := by
  induction cands generalizing st with
  | nil => rfl
  | cons y ys ih =>
    change (processCandidates stepIdx (processCandidate stepIdx st y) ys).binOps = st.binOps
    rw [ih, processCandidate_binOps]

theorem recordIfNewList_totalConsidered {cfg : BinConfig} (stepIdx : ℕ)
    (st : SelectiveState cfg) (cands : List ℕ) :
    (recordIfNewList stepIdx st cands).totalConsidered = st.totalConsidered := by
  induction cands generalizing st with
  | nil => rfl
  | cons y ys ih =>
    change (recordIfNewList stepIdx (recordIfNew stepIdx st y) ys).totalConsidered =
      st.totalConsidered
    rw [ih, recordIfNew_totalConsidered]

theorem recordIfNewList_binOps {cfg : BinConfig} (stepIdx : ℕ)
    (st : SelectiveState cfg) (cands : List ℕ) :
    (recordIfNewList stepIdx st cands).binOps = st.binOps := by
  induction cands generalizing st with
  | nil => rfl
  | cons y ys ih =>
    change (recordIfNewList stepIdx (recordIfNew stepIdx st y) ys).binOps = st.binOps
    rw [ih, recordIfNew_binOps]

theorem processCandidates_midStepValid {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv S : Finset ℕ} {st : SelectiveState cfg}
    (hm : MidStepValid v k activeUniv S st) (cands : List ℕ)
    (hcands : ∀ y ∈ cands, 1 ≤ y → y ≤ cfg.target →
      y ∈ achievableSums (v.take (k + 1)) cfg.target) :
    MidStepValid v k activeUniv
      (S ∪ (cands.filter (fun y => decide (1 ≤ y ∧ y ≤ cfg.target))).toFinset)
      (processCandidates (k + 1) st cands) := by
  induction cands generalizing S st with
  | nil => simpa [processCandidates] using hm
  | cons y ys ih =>
    have h1 := processCandidate_midStepValid hm (hcands y (List.mem_cons_self ..))
    have h2 := ih h1 (fun z hz => hcands z (List.mem_cons_of_mem y hz))
    have hset : (if 1 ≤ y ∧ y ≤ cfg.target then insert y S else S) ∪
        (ys.filter (fun z => decide (1 ≤ z ∧ z ≤ cfg.target))).toFinset =
        S ∪ ((y :: ys).filter (fun z => decide (1 ≤ z ∧ z ≤ cfg.target))).toFinset := by
      ext z
      by_cases hy : 1 ≤ y ∧ y ≤ cfg.target
      · simp [hy, Finset.mem_union, Finset.mem_insert]
      · simp [hy, Finset.mem_union]
    rw [hset] at h2
    exact h2

theorem recordIfNewList_midStepValid {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv S : Finset ℕ} {st : SelectiveState cfg}
    (hm : MidStepValid v k activeUniv S st) (cands : List ℕ)
    (hcands : ∀ y ∈ cands, 1 ≤ y → y ≤ cfg.target →
      y ∈ achievableSums (v.take (k + 1)) cfg.target) :
    MidStepValid v k activeUniv
      (S ∪ (cands.filter (fun y => decide (1 ≤ y ∧ y ≤ cfg.target))).toFinset)
      (recordIfNewList (k + 1) st cands) := by
  induction cands generalizing S st with
  | nil => simpa [recordIfNewList] using hm
  | cons y ys ih =>
    have h1 := recordIfNew_midStepValid hm (hcands y (List.mem_cons_self ..))
    have h2 := ih h1 (fun z hz => hcands z (List.mem_cons_of_mem y hz))
    have hset : (if 1 ≤ y ∧ y ≤ cfg.target then insert y S else S) ∪
        (ys.filter (fun z => decide (1 ≤ z ∧ z ≤ cfg.target))).toFinset =
        S ∪ ((y :: ys).filter (fun z => decide (1 ≤ z ∧ z ≤ cfg.target))).toFinset := by
      ext z
      by_cases hy : 1 ≤ y ∧ y ≤ cfg.target
      · simp [hy, Finset.mem_union, Finset.mem_insert]
      · simp [hy, Finset.mem_union]
    rw [hset] at h2
    exact h2

/-! ### DP, SDP, Selector, Useful Source Bins & RVDP (§3.1.4–§3.1.8) -/

/-- Additive DP candidate generator for bin `j` and value `vi` (`main.tex:90-95`). -/
@[expose] def dpCandidates {cfg : BinConfig} (st₀ : SelectiveState cfg) (vi : ℕ)
    (j : Fin cfg.numBins) : List ℕ :=
  (st₀.bins j).computed.map (· + vi)

/-- Uncomputed sums inspected by SDP for bin `j` and value `vi` (`main.tex:97-111`):
steps down from `maxUncomputed` in `b1` to `a1`, and when `b1 ≠ b2`, steps up from `minUncomputed`
in `b2` to `a2`. -/
@[expose] def sdpInspected {cfg : BinConfig} (st₀ : SelectiveState cfg) (vi : ℕ)
    (j : Fin cfg.numBins) : List ℕ :=
  match (st₀.bins j).minComputed, (st₀.bins j).maxComputed with
  | some c₁, some c₂ =>
    let a₁ := c₁ + vi
    if cfg.target < a₁ then []
    else
      let a₂ := min (c₂ + vi) cfg.target
      let b₁ := cfg.binOf a₁
      let b₂ := cfg.binOf a₂
      let part1 :=
        match (st₀.bins b₁).maxUncomputed with
        | none => []
        | some u₁ => st₀.uncomp.walkDown u₁ a₁
      let part2 :=
        if b₁ = b₂ then []
        else
          match (st₀.bins b₂).minUncomputed with
          | none => []
          | some u₂ => st₀.uncomp.walkUp u₂ a₂
      part1 ++ part2
  | _, _ => []

/-- Uncomputed sums accepted by SDP for bin `j` and value `vi` (`main.tex:99-100`): those
inspected uncomputed sums `y` with `vi < y` and `0 < st₀.firstIdx (y - vi)`. -/
@[expose] def sdpCandidates {cfg : BinConfig} (st₀ : SelectiveState cfg) (vi : ℕ)
    (j : Fin cfg.numBins) : List ℕ :=
  (sdpInspected st₀ vi j).filter (fun y => decide (vi < y ∧ 0 < st₀.firstIdx (y - vi)))

/-- Exact-range SDP candidates restricted to `[a1, a2]`, matching DP on bin `j` set-for-set even
when `b1 = b2`. -/
@[expose] def sdpExactCandidates {cfg : BinConfig} (st₀ : SelectiveState cfg) (vi : ℕ)
    (j : Fin cfg.numBins) : List ℕ :=
  match (st₀.bins j).maxComputed with
  | none => []
  | some c₂ => (sdpCandidates st₀ vi j).filter (fun y => decide (y ≤ min (c₂ + vi) cfg.target))

/-- Every exact-range SDP candidate is in particular returned by `sdpCandidates`. -/
theorem mem_sdpCandidates_of_mem_sdpExactCandidates {cfg : BinConfig}
    {st₀ : SelectiveState cfg} {vi : ℕ} {j : Fin cfg.numBins} {y : ℕ}
    (h : y ∈ sdpExactCandidates st₀ vi j) :
    y ∈ sdpCandidates st₀ vi j := by
  unfold sdpExactCandidates at h
  cases hmax : (st₀.bins j).maxComputed with
  | none => rw [hmax] at h; simp at h
  | some c₂ =>
    rw [hmax] at h
    exact (List.mem_filter.1 h).1

theorem mem_dpCandidates_iff {cfg : BinConfig} {st₀ : SelectiveState cfg} {vi : ℕ}
    {j : Fin cfg.numBins} {y : ℕ} :
    y ∈ dpCandidates st₀ vi j ↔ ∃ x ∈ (st₀.bins j).computed, x + vi = y := by
  simp [dpCandidates]

theorem sdpInspected_eq_nil_of_target_lt {cfg : BinConfig} {st₀ : SelectiveState cfg}
    {vi c₁ c₂ : ℕ} {j : Fin cfg.numBins}
    (hmin : (st₀.bins j).minComputed = some c₁)
    (hmax : (st₀.bins j).maxComputed = some c₂) (hgt : cfg.target < c₁ + vi) :
    sdpInspected st₀ vi j = [] := by
  unfold sdpInspected
  rw [hmin, hmax]
  simp [hgt]

theorem sdpCandidates_eq_nil_of_inspected_nil {cfg : BinConfig} {st₀ : SelectiveState cfg}
    {vi : ℕ} {j : Fin cfg.numBins} (h : sdpInspected st₀ vi j = []) :
    sdpCandidates st₀ vi j = [] := by
  simp [sdpCandidates, h]

theorem sdpExactCandidates_eq_nil_of_candidates_nil {cfg : BinConfig} {st₀ : SelectiveState cfg}
    {vi : ℕ} {j : Fin cfg.numBins} (h : sdpCandidates st₀ vi j = []) :
    sdpExactCandidates st₀ vi j = [] := by
  unfold sdpExactCandidates
  cases (st₀.bins j).maxComputed <;> simp [h]

theorem mem_sdpInspected_of_mem_sdpCandidates {cfg : BinConfig} {st₀ : SelectiveState cfg}
    {vi : ℕ} {j : Fin cfg.numBins} {y : ℕ} (h : y ∈ sdpCandidates st₀ vi j) :
    y ∈ sdpInspected st₀ vi j := by
  unfold sdpCandidates at h
  exact (List.mem_filter.1 h).1

theorem sdpInspected_mem_binRange {cfg : BinConfig} {v : List ℕ} {k vi c₁ c₂ y : ℕ}
    {st : SelectiveState cfg} (hst : st.Valid v k (Finset.Icc 1 cfg.target))
    {j : Fin cfg.numBins} (hmin : (st.bins j).minComputed = some c₁)
    (hmax : (st.bins j).maxComputed = some c₂) (ha₁T : c₁ + vi ≤ cfg.target)
    (hy : y ∈ sdpInspected st vi j) :
    y ∈ cfg.binRange (cfg.binOf (c₁ + vi)) ∨
      (cfg.binOf (min (c₂ + vi) cfg.target) ≠ cfg.binOf (c₁ + vi) ∧
        y ∈ cfg.binRange (cfg.binOf (min (c₂ + vi) cfg.target))) := by
  have hminSpec := (hst.bins_consistent j).minComputed_spec
  have hmaxSpec := (hst.bins_consistent j).maxComputed_spec
  rw [hmin] at hminSpec
  rw [hmax] at hmaxSpec
  have hc₁_pos : 1 ≤ c₁ :=
    (Finset.mem_Icc.1 (cfg.binRange_subset_Icc j (Finset.mem_inter.1 hminSpec.1).2)).1
  have hc₁₂ : c₁ ≤ c₂ := hminSpec.2 c₂ hmaxSpec.1
  set a₁ := c₁ + vi
  set a₂ := min (c₂ + vi) cfg.target
  set b₁ := cfg.binOf a₁
  set b₂ := cfg.binOf a₂
  have ha₁B : a₁ ∈ cfg.binRange b₁ := cfg.mem_binRange_binOf (by omega) ha₁T
  have ha₂B : a₂ ∈ cfg.binRange b₂ := cfg.mem_binRange_binOf (by omega) (min_le_right _ _)
  unfold sdpInspected at hy
  rw [hmin, hmax] at hy
  dsimp only at hy
  have hnotGt : ¬ cfg.target < c₁ + vi := by omega
  simp only [hnotGt, ↓reduceIte] at hy
  rcases List.mem_append.1 hy with h1 | h2
  · left
    have hb₁Spec := (hst.bins_consistent b₁).maxUncomputed_spec
    cases hu : (st.bins b₁).maxUncomputed with
    | none => rw [hu] at h1; simp at h1
    | some u₁ =>
      rw [hu] at h1 hb₁Spec
      have huU := (Finset.mem_inter.1 hb₁Spec.1).1
      have huB := (Finset.mem_inter.1 hb₁Spec.1).2
      obtain ⟨_, hya₁, hyu₁⟩ :=
        ((st.uncomp.walkDown_nodup_and_mem hst.uncomp_consistent (lo := a₁) huU).2 y).1 h1
      rw [cfg.mem_binRange_iff] at ha₁B huB ⊢
      exact ⟨le_trans ha₁B.1 hya₁, le_trans hyu₁ huB.2⟩
  · split_ifs at h2 with hbEq
    · simp at h2
    · right
      refine ⟨Ne.symm hbEq, ?_⟩
      have hb₂Spec := (hst.bins_consistent b₂).minUncomputed_spec
      cases hu : (st.bins b₂).minUncomputed with
      | none => rw [hu] at h2; simp at h2
      | some u₂ =>
        rw [hu] at h2 hb₂Spec
        have huU := (Finset.mem_inter.1 hb₂Spec.1).1
        have huB := (Finset.mem_inter.1 hb₂Spec.1).2
        obtain ⟨_, huy, hya₂⟩ :=
          ((st.uncomp.walkUp_nodup_and_mem hst.uncomp_consistent (hi := a₂) huU).2 y).1 h2
        rw [cfg.mem_binRange_iff] at ha₂B huB ⊢
        exact ⟨le_trans huB.1 huy, le_trans hya₂ ha₂B.2⟩

/-- DP work estimate `c1`: number of computed sums in bin `j` (`main.tex:122`). -/
@[expose] def estimateDP {cfg : BinConfig} (st₀ : SelectiveState cfg)
    (j : Fin cfg.numBins) : ℕ :=
  (st₀.bins j).count

/-- SDP work estimate `c2 = c3 + c4` (`main.tex:128-132`). -/
@[expose] def estimateSDP {cfg : BinConfig} (st₀ : SelectiveState cfg) (vi : ℕ)
    (j : Fin cfg.numBins) : ℕ :=
  match (st₀.bins j).minComputed, (st₀.bins j).maxComputed with
  | some c₁, some c₂ =>
    let a₁ := c₁ + vi
    if cfg.target < a₁ then 0
    else
      let a₂ := min (c₂ + vi) cfg.target
      let b₁ := cfg.binOf a₁
      let b₂ := cfg.binOf a₂
      let c₃ :=
        match (st₀.bins b₁).maxUncomputed with
        | none => 0
        | some u₁ => u₁ - a₁
      let c₄ :=
        match (st₀.bins b₂).minUncomputed with
        | none => 0
        | some u₂ => a₂ - u₂
      c₃ + c₄
  | _, _ => 0

/-- Binary algorithm choice per bin (`main.tex:122`). -/
inductive BinAlgo
  | dp
  | sdp
  deriving DecidableEq, Repr

/-- Selector choosing DP iff `c1 < c2`, and SDP otherwise (`main.tex:122`). -/
@[expose] def selectBinAlgo {cfg : BinConfig} (st₀ : SelectiveState cfg) (vi : ℕ)
    (j : Fin cfg.numBins) : BinAlgo :=
  if estimateDP st₀ j < estimateSDP st₀ vi j then .dp else .sdp

/-- Useful source-bin heuristic (`main.tex:135-139`): bin `j` has at least one computed sum whose
shifted range starts within `1..T`, and at least one candidate bin (`b1` or `b2`) has an
uncomputed sum. -/
@[expose] def isUsefulSourceBin {cfg : BinConfig} (st₀ : SelectiveState cfg) (vi : ℕ)
    (j : Fin cfg.numBins) : Bool :=
  match (st₀.bins j).minComputed, (st₀.bins j).maxComputed with
  | some c₁, some c₂ =>
    let a₁ := c₁ + vi
    if cfg.target < a₁ then false
    else
      let a₂ := min (c₂ + vi) cfg.target
      let b₁ := cfg.binOf a₁
      let b₂ := cfg.binOf a₂
      (st₀.bins b₁).minUncomputed.isSome || (st₀.bins b₂).minUncomputed.isSome
  | _, _ => false

/-- RVDP candidate generator (`main.tex:113-118`): adds `vi` to each sum in `h` (`st₀.recent`). -/
@[expose] def rvdpCandidates {cfg : BinConfig} (st₀ : SelectiveState cfg) (vi : ℕ) : List ℕ :=
  st₀.recent.map (· + vi)

theorem rvdpCandidates_eq_nil {cfg : BinConfig} {st₀ : SelectiveState cfg} {vi : ℕ}
    (h : st₀.recent = []) : rvdpCandidates st₀ vi = [] := by
  unfold rvdpCandidates
  simp [h]

/-! ### Exactness theorems for DP, SDP, Heuristic, Estimator & RVDP -/

/-- Exactness of DP on bin `j`: candidate list length equals `c1 = (bins j).count`. -/
theorem length_dpCandidates {cfg : BinConfig} {v : List ℕ} {k : ℕ} {activeUniv : Finset ℕ}
    {st₀ : SelectiveState cfg} (hst : st₀.Valid v k activeUniv) (vi : ℕ) (j : Fin cfg.numBins) :
    (dpCandidates st₀ vi j).length = estimateDP st₀ j := by
  simp [dpCandidates, estimateDP, (hst.bins_consistent j).count_eq]

/-- **SDP inspection bound** (`main.tex:128-132`): the exact number of uncomputed sums traversed by
SDP on bin `j` is bounded above by `estimateSDP + 2` (accounting for inclusive endpoints of the
two linked-list walks). -/
theorem sdpInspected_length_le_estimateSDP_add_two {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv : Finset ℕ} {st₀ : SelectiveState cfg} (hst : st₀.Valid v k activeUniv)
    (vi : ℕ) (j : Fin cfg.numBins) :
    (sdpInspected st₀ vi j).length ≤ estimateSDP st₀ vi j + 2 := by
  unfold sdpInspected estimateSDP
  cases hmin : (st₀.bins j).minComputed with
  | none => simp
  | some c₁ =>
    cases hmax : (st₀.bins j).maxComputed with
    | none => simp
    | some c₂ =>
      dsimp only
      by_cases hgt : cfg.target < c₁ + vi
      · simp [hgt]
      · simp only [hgt, ↓reduceIte]
        set a₁ := c₁ + vi
        set a₂ := min (c₂ + vi) cfg.target
        set b₁ := cfg.binOf a₁
        set b₂ := cfg.binOf a₂
        have hlen1 :
            (match (st₀.bins b₁).maxUncomputed with
              | none => []
              | some u₁ => st₀.uncomp.walkDown u₁ a₁).length ≤
            (match (st₀.bins b₁).maxUncomputed with
              | none => 0
              | some u₁ => u₁ - a₁) + 1 := by
          have hspec := (hst.bins_consistent b₁).maxUncomputed_spec
          cases hu : (st₀.bins b₁).maxUncomputed with
          | none => simp
          | some u₁ =>
            rw [hu] at hspec
            have huU : u₁ ∈ activeUniv \ achievableSums (v.take k) cfg.target :=
              (Finset.mem_inter.1 hspec.1).1
            have hle := st₀.uncomp.length_walkDown_le hst.uncomp_consistent huU (lo := a₁)
            dsimp only
            split_ifs at hle <;> omega
        have hlen2 :
            (if b₁ = b₂ then ([] : List ℕ)
              else match (st₀.bins b₂).minUncomputed with
                | none => []
                | some u₂ => st₀.uncomp.walkUp u₂ a₂).length ≤
            (match (st₀.bins b₂).minUncomputed with
              | none => 0
              | some u₂ => a₂ - u₂) + 1 := by
          split_ifs with hbEq
          · simp
          · have hspec := (hst.bins_consistent b₂).minUncomputed_spec
            cases hu : (st₀.bins b₂).minUncomputed with
            | none => simp
            | some u₂ =>
              rw [hu] at hspec
              have huU : u₂ ∈ activeUniv \ achievableSums (v.take k) cfg.target :=
                (Finset.mem_inter.1 hspec.1).1
              have hle := st₀.uncomp.length_walkUp_le hst.uncomp_consistent huU (hi := a₂)
              dsimp only
              split_ifs at hle <;> omega
        rw [List.length_append]
        omega

/-- When `c₁ + vi ≤ cfg.target` and `(st₀.bins b₁).maxUncomputed = some u₁`, `sdpInspected`
starts with `st₀.uncomp.walkDown u₁ (c₁ + vi)`. -/
theorem sdpInspected_eq_walkDown_append {cfg : BinConfig} {st₀ : SelectiveState cfg}
    {vi c₁ c₂ u₁ : ℕ} {j : Fin cfg.numBins}
    (hmin : (st₀.bins j).minComputed = some c₁)
    (hmax : (st₀.bins j).maxComputed = some c₂)
    (hle : c₁ + vi ≤ cfg.target)
    (hmaxU : (st₀.bins (cfg.binOf (c₁ + vi))).maxUncomputed = some u₁) :
    ∃ part2, sdpInspected st₀ vi j = st₀.uncomp.walkDown u₁ (c₁ + vi) ++ part2 := by
  unfold sdpInspected
  rw [hmin, hmax]
  dsimp only
  split_ifs with hlt
  · exact absurd hlt (Nat.not_lt.2 hle)
  all_goals
    rw [hmaxU]
    exact ⟨_, rfl⟩

/-- Every element in `sdpInspected` lies in the uncomputed set `activeUniv \ S₀` and satisfies
`vi < y`. -/
private theorem sdpInspected_mem_uncomp_and_gt {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv : Finset ℕ} {st₀ : SelectiveState cfg} (hst : st₀.Valid v k activeUniv)
    {vi : ℕ} (j : Fin cfg.numBins) {y : ℕ} (hy : y ∈ sdpInspected st₀ vi j) :
    y ∈ activeUniv \ achievableSums (v.take k) cfg.target ∧ vi < y := by
  unfold sdpInspected at hy
  have hminSpec := (hst.bins_consistent j).minComputed_spec
  have hmaxSpec := (hst.bins_consistent j).maxComputed_spec
  cases hmin : (st₀.bins j).minComputed with
  | none => rw [hmin] at hy; simp at hy
  | some c₁ =>
    cases hmax : (st₀.bins j).maxComputed with
    | none => rw [hmin, hmax] at hy; simp at hy
    | some c₂ =>
      rw [hmin, hmax] at hy
      rw [hmin] at hminSpec
      rw [hmax] at hmaxSpec
      dsimp only at hy
      by_cases hgt : cfg.target < c₁ + vi
      · simp [hgt] at hy
      · simp only [hgt, ↓reduceIte] at hy
        have hc₁_pos : 1 ≤ c₁ := by
          have := cfg.binRange_subset_Icc j (Finset.mem_inter.1 hminSpec.1).2
          exact (Finset.mem_Icc.1 this).1
        set a₁ := c₁ + vi
        set a₂ := min (c₂ + vi) cfg.target
        set b₁ := cfg.binOf a₁
        set b₂ := cfg.binOf a₂
        rcases List.mem_append.1 hy with h1 | h2
        · have hb₁Spec := (hst.bins_consistent b₁).maxUncomputed_spec
          cases hu : (st₀.bins b₁).maxUncomputed with
          | none => rw [hu] at h1; simp at h1
          | some u₁ =>
            rw [hu] at h1 hb₁Spec
            have huU := (Finset.mem_inter.1 hb₁Spec.1).1
            have hwalk :=
              (st₀.uncomp.walkDown_nodup_and_mem hst.uncomp_consistent (lo := a₁) huU).2 y
            obtain ⟨hyU, hya₁, _⟩ := hwalk.1 h1
            exact ⟨hyU, by omega⟩
        · split_ifs at h2 with hbEq
          · simp at h2
          · have hb₂Spec := (hst.bins_consistent b₂).minUncomputed_spec
            cases hu : (st₀.bins b₂).minUncomputed with
            | none => rw [hu] at h2; simp at h2
            | some u₂ =>
              rw [hu] at h2 hb₂Spec
              have huU := (Finset.mem_inter.1 hb₂Spec.1).1
              have huB := (Finset.mem_inter.1 hb₂Spec.1).2
              have hwalk :=
                (st₀.uncomp.walkUp_nodup_and_mem hst.uncomp_consistent (hi := a₂) huU).2 y
              obtain ⟨hyU, huy, _⟩ := hwalk.1 h2
              have ha₁_le : a₁ ≤ a₂ := by
                have hc₁₂ : c₁ ≤ c₂ := hminSpec.2 c₂ hmaxSpec.1
                omega
              have hb₁_lt_b₂ : b₁.val < b₂.val := by
                have hle := cfg.binOf_mono ha₁_le
                have hne : b₁.val ≠ b₂.val := fun h => hbEq (Fin.ext h)
                omega
              have ha₁B := cfg.mem_binRange_binOf (by omega : 1 ≤ a₁) (by omega : a₁ ≤ cfg.target)
              have ha₁Hi : a₁ ≤ cfg.hi b₁ := (Finset.mem_Icc.1 ha₁B).2
              have hhi_lt_lo : cfg.hi b₁ < cfg.lo b₂ := cfg.hi_lt_lo_of_lt hb₁_lt_b₂
              have hlo_le_u₂ : cfg.lo b₂ ≤ u₂ := (Finset.mem_Icc.1 huB).1
              exact ⟨hyU, by omega⟩

/-- **SDP soundness**: every candidate returned by `sdpCandidates` is a genuine achievable sum in
`stepSums T S₀ vi \ S₀`. -/
theorem sdpCandidates_sound {cfg : BinConfig} {v : List ℕ} {k : ℕ} {activeUniv : Finset ℕ}
    {st₀ : SelectiveState cfg} (hst : st₀.Valid v k activeUniv) {vi : ℕ}
    (j : Fin cfg.numBins) {y : ℕ} (hy : y ∈ sdpCandidates st₀ vi j) :
    y ∈ stepSums cfg.target (achievableSums (v.take k) cfg.target) vi \
      achievableSums (v.take k) cfg.target := by
  simp only [sdpCandidates, List.mem_filter, decide_eq_true_eq] at hy
  obtain ⟨hyInsp, hgt, hpos⟩ := hy
  obtain ⟨hyU, _⟩ := sdpInspected_mem_uncomp_and_gt hst j hyInsp
  obtain ⟨hyUniv, hyNotS⟩ := Finset.mem_sdiff.1 hyU
  have hyIcc := Finset.mem_Icc.1 (hst.univ_subset hyUniv)
  have hpre : y - vi ∈ achievableSums (v.take k) cfg.target :=
    (hst.firstIdx_pos_iff (y - vi)).1 hpos
  refine Finset.mem_sdiff.2 ⟨mem_stepSums_iff.2 ⟨hyIcc.1, hyIcc.2, ?_⟩, hyNotS⟩
  right; right
  exact ⟨y - vi, hpre, by omega⟩

/-- **SDP completeness for bin `j`**: every new sum in `activeUniv \ S₀` generated from bin `j`
by additive DP (`x + vi` with `x ∈ S₀ ∩ binRange j`) is found by `sdpCandidates` (and even by
`sdpExactCandidates`). -/
theorem dp_new_subset_sdpExact {cfg : BinConfig} {v : List ℕ} {k : ℕ} {activeUniv : Finset ℕ}
    {st₀ : SelectiveState cfg} (hst : st₀.Valid v k activeUniv) {vi : ℕ}
    (j : Fin cfg.numBins) {x : ℕ}
    (hx : x ∈ achievableSums (v.take k) cfg.target ∩ cfg.binRange j)
    (hU : x + vi ∈ activeUniv \ achievableSums (v.take k) cfg.target) :
    x + vi ∈ sdpExactCandidates st₀ vi j := by
  have hminSpec := (hst.bins_consistent j).minComputed_spec
  have hmaxSpec := (hst.bins_consistent j).maxComputed_spec
  cases hmin : (st₀.bins j).minComputed with
  | none =>
    rw [hmin] at hminSpec
    rw [hminSpec.eq_empty] at hx
    exact (Finset.notMem_empty _ hx).elim
  | some c₁ =>
    cases hmax : (st₀.bins j).maxComputed with
    | none =>
      rw [hmax] at hmaxSpec
      rw [hmaxSpec.eq_empty] at hx
      exact (Finset.notMem_empty _ hx).elim
    | some c₂ =>
      rw [hmin] at hminSpec
      rw [hmax] at hmaxSpec
      have hc₁_le : c₁ ≤ x := hminSpec.2 x hx
      have hx_le_c₂ : x ≤ c₂ := hmaxSpec.2 x hx
      have hyIcc := Finset.mem_Icc.1 (hst.univ_subset (Finset.mem_sdiff.1 hU).1)
      have hc₁_pos : 1 ≤ c₁ :=
        (Finset.mem_Icc.1 (cfg.binRange_subset_Icc j (Finset.mem_inter.1 hminSpec.1).2)).1
      have ha₁_le_T : c₁ + vi ≤ cfg.target := by omega
      have hspan := cfg.sdp_bin_span_le_one (Finset.mem_inter.1 hminSpec.1).2
        (Finset.mem_inter.1 hmaxSpec.1).2 (le_trans hc₁_le hx_le_c₂) ha₁_le_T
      set a₁ := c₁ + vi
      set a₂ := min (c₂ + vi) cfg.target
      set b₁ := cfg.binOf a₁
      set b₂ := cfg.binOf a₂
      have hy_ge_a₁ : a₁ ≤ x + vi := by omega
      have hy_le_a₂ : x + vi ≤ a₂ := by omega
      have hy_in_b1_b2 := cfg.mem_binRange_b1_or_b2 (by omega : 1 ≤ a₁) (Nat.min_le_right _ _)
        hy_ge_a₁ hy_le_a₂ hspan.2
      have hyInsp : x + vi ∈ sdpInspected st₀ vi j := by
        unfold sdpInspected
        rw [hmin, hmax]
        dsimp only
        have hnotgt : ¬ cfg.target < c₁ + vi := by omega
        simp only [hnotgt, ↓reduceIte]
        rw [List.mem_append]
        rcases hy_in_b1_b2 with hyB1 | hyB2
        · left
          have hspec1 := (hst.bins_consistent b₁).maxUncomputed_spec
          have hyInter : x + vi ∈ (activeUniv \ achievableSums (v.take k) cfg.target) ∩
              cfg.binRange b₁ := Finset.mem_inter.2 ⟨hU, hyB1⟩
          cases hu : (st₀.bins b₁).maxUncomputed with
          | none =>
            rw [hu] at hspec1
            rw [hspec1.eq_empty] at hyInter
            exact (Finset.notMem_empty _ hyInter).elim
          | some u₁ =>
            rw [hu] at hspec1
            have huU := (Finset.mem_inter.1 hspec1.1).1
            have hy_le_u₁ := hspec1.2 (x + vi) hyInter
            exact (st₀.uncomp.walkDown_nodup_and_mem hst.uncomp_consistent huU).2 (x + vi)
              |>.2 ⟨hU, hy_ge_a₁, hy_le_u₁⟩
        · by_cases hbEq : b₁ = b₂
          · left
            have hyB1 : x + vi ∈ cfg.binRange b₁ := by
              change x + vi ∈ cfg.binRange b₂ at hyB2
              rwa [hbEq]
            have hspec1 := (hst.bins_consistent b₁).maxUncomputed_spec
            have hyInter : x + vi ∈ (activeUniv \ achievableSums (v.take k) cfg.target) ∩
                cfg.binRange b₁ := Finset.mem_inter.2 ⟨hU, hyB1⟩
            cases hu : (st₀.bins b₁).maxUncomputed with
            | none =>
              rw [hu] at hspec1
              rw [hspec1.eq_empty] at hyInter
              exact (Finset.notMem_empty _ hyInter).elim
            | some u₁ =>
              rw [hu] at hspec1
              have huU := (Finset.mem_inter.1 hspec1.1).1
              have hy_le_u₁ := hspec1.2 (x + vi) hyInter
              exact (st₀.uncomp.walkDown_nodup_and_mem hst.uncomp_consistent huU).2 (x + vi)
                |>.2 ⟨hU, hy_ge_a₁, hy_le_u₁⟩
          · right
            have hbNe : cfg.binOf (c₁ + vi) ≠ cfg.binOf (min (c₂ + vi) cfg.target) := hbEq
            simp only [hbNe, ↓reduceIte]
            have hspec2 := (hst.bins_consistent b₂).minUncomputed_spec
            have hyInter : x + vi ∈ (activeUniv \ achievableSums (v.take k) cfg.target) ∩
                cfg.binRange b₂ := Finset.mem_inter.2 ⟨hU, hyB2⟩
            cases hu : (st₀.bins b₂).minUncomputed with
            | none =>
              rw [hu] at hspec2
              rw [hspec2.eq_empty] at hyInter
              exact (Finset.notMem_empty _ hyInter).elim
            | some u₂ =>
              rw [hu] at hspec2
              have huU := (Finset.mem_inter.1 hspec2.1).1
              have hu₂_le_y := hspec2.2 (x + vi) hyInter
              exact (st₀.uncomp.walkUp_nodup_and_mem hst.uncomp_consistent huU).2 (x + vi)
                |>.2 ⟨hU, hu₂_le_y, hy_le_a₂⟩
      unfold sdpExactCandidates
      rw [hmax]
      simp only [sdpCandidates, List.mem_filter, decide_eq_true_eq]
      refine ⟨⟨hyInsp, by omega, ?_⟩, hy_le_a₂⟩
      have hsub : x + vi - vi = x := by omega
      rw [hsub]
      exact (hst.firstIdx_pos_iff x).2 (Finset.mem_inter.1 hx).1

/-- **Exact DP = SDP equivalence on each bin** (`main.tex:37,90-111`): restricting SDP to the
bin-shifted interval `[a1, a2]` yields the exact same set of newly computed sums as additive DP on
bin `j`. -/
theorem sdp_exact_eq_dp_new_sums {cfg : BinConfig} {v : List ℕ} {k : ℕ} {activeUniv : Finset ℕ}
    {st₀ : SelectiveState cfg} (hst : st₀.Valid v k activeUniv) {vi : ℕ}
    (j : Fin cfg.numBins) (y : ℕ) :
    y ∈ sdpExactCandidates st₀ vi j ↔
      y ∈ activeUniv \ achievableSums (v.take k) cfg.target ∧ y ∈ dpCandidates st₀ vi j := by
  constructor
  · intro hy
    unfold sdpExactCandidates at hy
    have hminSpec := (hst.bins_consistent j).minComputed_spec
    have hmaxSpec := (hst.bins_consistent j).maxComputed_spec
    cases hmax : (st₀.bins j).maxComputed with
    | none => rw [hmax] at hy; simp at hy
    | some c₂ =>
      rw [hmax] at hy hmaxSpec
      simp only [List.mem_filter, sdpCandidates, decide_eq_true_eq] at hy
      obtain ⟨⟨hyInsp, hgt, hpos⟩, hyLe⟩ := hy
      obtain ⟨hyU, _⟩ := sdpInspected_mem_uncomp_and_gt hst j hyInsp
      refine ⟨hyU, ?_⟩
      cases hmin : (st₀.bins j).minComputed with
      | none =>
        unfold sdpInspected at hyInsp
        rw [hmin] at hyInsp
        simp at hyInsp
      | some c₁ =>
        rw [hmin] at hminSpec
        have hc₁_le_y : c₁ + vi ≤ y := by
          unfold sdpInspected at hyInsp
          rw [hmin, hmax] at hyInsp
          dsimp only at hyInsp
          by_cases hgt' : cfg.target < c₁ + vi
          · simp [hgt'] at hyInsp
          · simp only [hgt', ↓reduceIte] at hyInsp
            set a₁ := c₁ + vi
            set a₂ := min (c₂ + vi) cfg.target
            set b₁ := cfg.binOf a₁
            set b₂ := cfg.binOf a₂
            rcases List.mem_append.1 hyInsp with h1 | h2
            · cases hu : (st₀.bins b₁).maxUncomputed with
              | none => rw [hu] at h1; simp at h1
              | some u₁ =>
                rw [hu] at h1
                have hspec1 := (hst.bins_consistent b₁).maxUncomputed_spec
                rw [hu] at hspec1
                have huU := (Finset.mem_inter.1 hspec1.1).1
                have hwalk :=
                  (st₀.uncomp.walkDown_nodup_and_mem hst.uncomp_consistent (lo := a₁) huU).2 y
                exact (hwalk.1 h1).2.1
            · split_ifs at h2 with hbEq
              · simp at h2
              · cases hu : (st₀.bins b₂).minUncomputed with
                | none => rw [hu] at h2; simp at h2
                | some u₂ =>
                  rw [hu] at h2
                  have hspec2 := (hst.bins_consistent b₂).minUncomputed_spec
                  rw [hu] at hspec2
                  have huU := (Finset.mem_inter.1 hspec2.1).1
                  have huB := (Finset.mem_inter.1 hspec2.1).2
                  have huy :=
                    ((st₀.uncomp.walkUp_nodup_and_mem hst.uncomp_consistent huU).2 y |>.1 h2).2.1
                  have hc₁_pos : 1 ≤ c₁ :=
                    (Finset.mem_Icc.1 (cfg.binRange_subset_Icc j
                      (Finset.mem_inter.1 hminSpec.1).2)).1
                  have hc₁₂ : c₁ ≤ c₂ := hminSpec.2 c₂ hmaxSpec.1
                  have ha₁_le_a₂ : a₁ ≤ a₂ := by omega
                  have hb₁_lt_b₂ : b₁.val < b₂.val := by
                    have hle := cfg.binOf_mono ha₁_le_a₂
                    have hne : b₁.val ≠ b₂.val := fun h => hbEq (Fin.ext h)
                    omega
                  have ha₁B := cfg.mem_binRange_binOf (by omega : 1 ≤ a₁) (by omega)
                  have ha₁Hi : a₁ ≤ cfg.hi b₁ := (Finset.mem_Icc.1 ha₁B).2
                  have hhi_lt_lo : cfg.hi b₁ < cfg.lo b₂ := cfg.hi_lt_lo_of_lt hb₁_lt_b₂
                  have hlo_le_u₂ : cfg.lo b₂ ≤ u₂ := (Finset.mem_Icc.1 huB).1
                  omega
        have hxS : y - vi ∈ achievableSums (v.take k) cfg.target :=
          (hst.firstIdx_pos_iff (y - vi)).1 hpos
        have hxB : y - vi ∈ cfg.binRange j :=
          cfg.mem_binRange_of_between (Finset.mem_inter.1 hminSpec.1).2
            (Finset.mem_inter.1 hmaxSpec.1).2 (by omega) (by omega)
        have hxMem : y - vi ∈ (st₀.bins j).computed :=
          ((hst.bins_consistent j).computed_mem (y - vi)).2 (Finset.mem_inter.2 ⟨hxS, hxB⟩)
        exact List.mem_map.2 ⟨y - vi, hxMem, by omega⟩
  · rintro ⟨hyU, hyDP⟩
    obtain ⟨x, hxMem, rfl⟩ := List.mem_map.1 hyDP
    have hxInter := ((hst.bins_consistent j).computed_mem x).1 hxMem
    exact dp_new_subset_sdpExact hst j hxInter hyU

/-- **Useful source-bin heuristic exactness** (`main.tex:135-139`): if `isUsefulSourceBin` returns
`false` for bin `j`, then bin `j` produces zero newly computed sums in `activeUniv \ S₀`. -/
theorem nonUsefulSourceBin_no_new_sums {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv : Finset ℕ} {st₀ : SelectiveState cfg} (hst : st₀.Valid v k activeUniv)
    {vi : ℕ} (j : Fin cfg.numBins) (hnot : isUsefulSourceBin st₀ vi j = false)
    {x : ℕ} (hx : x ∈ achievableSums (v.take k) cfg.target ∩ cfg.binRange j) :
    x + vi ∉ activeUniv \ achievableSums (v.take k) cfg.target := by
  intro hU
  have hminSpec := (hst.bins_consistent j).minComputed_spec
  have hmaxSpec := (hst.bins_consistent j).maxComputed_spec
  unfold isUsefulSourceBin at hnot
  cases hmin : (st₀.bins j).minComputed with
  | none =>
    rw [hmin] at hminSpec
    rw [hminSpec.eq_empty] at hx
    exact Finset.notMem_empty _ hx
  | some c₁ =>
    cases hmax : (st₀.bins j).maxComputed with
    | none =>
      rw [hmax] at hmaxSpec
      rw [hmaxSpec.eq_empty] at hx
      exact Finset.notMem_empty _ hx
    | some c₂ =>
      rw [hmin, hmax] at hnot
      rw [hmin] at hminSpec
      rw [hmax] at hmaxSpec
      dsimp only at hnot
      have hc₁_le : c₁ ≤ x := hminSpec.2 x hx
      have hx_le_c₂ : x ≤ c₂ := hmaxSpec.2 x hx
      have hyIcc := Finset.mem_Icc.1 (hst.univ_subset (Finset.mem_sdiff.1 hU).1)
      have ha₁_le_T : c₁ + vi ≤ cfg.target := by omega
      have hnotgt : ¬ cfg.target < c₁ + vi := by omega
      simp only [hnotgt, ↓reduceIte] at hnot
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hnot
      have hc₁_pos : 1 ≤ c₁ :=
        (Finset.mem_Icc.1 (cfg.binRange_subset_Icc j (Finset.mem_inter.1 hminSpec.1).2)).1
      have hspan := cfg.sdp_bin_span_le_one (Finset.mem_inter.1 hminSpec.1).2
        (Finset.mem_inter.1 hmaxSpec.1).2 (le_trans hc₁_le hx_le_c₂) ha₁_le_T
      have hor := cfg.mem_binRange_b1_or_b2 (x := x + vi) (by omega : 1 ≤ c₁ + vi)
        (Nat.min_le_right _ _) (by omega) (by omega) hspan.2
      rcases hor with hyB1 | hyB2
      · have hspec := (hst.bins_consistent (cfg.binOf (c₁ + vi))).minUncomputed_spec
        rw [hnot.1] at hspec
        have hmem : x + vi ∈ (activeUniv \ achievableSums (v.take k) cfg.target) ∩
            cfg.binRange (cfg.binOf (c₁ + vi)) := Finset.mem_inter.2 ⟨hU, hyB1⟩
        rw [hspec.eq_empty] at hmem
        exact Finset.notMem_empty _ hmem
      · have hspec :=
          (hst.bins_consistent (cfg.binOf (min (c₂ + vi) cfg.target))).minUncomputed_spec
        rw [hnot.2] at hspec
        have hmem : x + vi ∈ (activeUniv \ achievableSums (v.take k) cfg.target) ∩
            cfg.binRange (cfg.binOf (min (c₂ + vi) cfg.target)) := Finset.mem_inter.2 ⟨hU, hyB2⟩
        rw [hspec.eq_empty] at hmem
        exact Finset.notMem_empty _ hmem

/-- **RVDP completeness theorem** (`main.tex:113-118`): when `v[k] = v[k - 1]` (with `k ≥ 1`),
every new subset sum created at step `k + 1` arises by adding `v[k]` to a sum newly created at
step `k` (`h = S_k \ S_{k-1}`). -/
theorem rvdp_step_complete {v : List ℕ} {T k : ℕ} (hk0 : 0 < k) (hk : k < v.length)
    (hrep : v[k] = v[k - 1]) :
    achievableSums (v.take (k + 1)) T =
      achievableSums (v.take k) T ∪
        ((achievableSums (v.take k) T \ achievableSums (v.take (k - 1)) T).image
          (· + v[k])).filter (fun y => 1 ≤ y ∧ y ≤ T) := by
  have hkPrev : k - 1 < v.length := by omega
  have htakePrev : achievableSums (v.take k) T =
      stepSums T (achievableSums (v.take (k - 1)) T) v[k - 1] := by
    have hkEq : (k - 1) + 1 = k := by omega
    conv_lhs => rw [← hkEq]
    exact achievableSums_take_succ hkPrev
  ext y
  rw [achievableSums_take_succ hk, mem_stepSums_iff]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨hy1, hyT, hmem | rfl | ⟨x, hxS, rfl⟩⟩
    · left; exact hmem
    · left
      rw [htakePrev, mem_stepSums_iff]
      exact ⟨hy1, hyT, Or.inr (Or.inl hrep)⟩
    · by_cases hxPrev : x ∈ achievableSums (v.take (k - 1)) T
      · left
        rw [htakePrev, mem_stepSums_iff]
        exact ⟨hy1, hyT, Or.inr (Or.inr ⟨x, hxPrev, by rw [hrep]⟩)⟩
      · right
        exact ⟨⟨x, ⟨hxS, hxPrev⟩, rfl⟩, hy1, hyT⟩
  · rintro (hmem | ⟨⟨x, ⟨hxS, _⟩, rfl⟩, hy1, hyT⟩)
    · have hIcc := Finset.mem_Icc.1 (achievableSums_subset_Icc _ _ hmem)
      exact ⟨hIcc.1, hIcc.2, Or.inl hmem⟩
    · exact ⟨hy1, hyT, Or.inr (Or.inr ⟨x, hxS, rfl⟩)⟩

/-- **Global RVDP work bound**: the newly created sum increments `h_k = S_k \ S_{k-1}` across all
steps `k = 1..n` are pairwise disjoint subsets of `1..T`, so the total number of sums ever placed
in `h` — and hence the total number of RVDP candidates evaluated across an entire run — is at most
`T`! -/
theorem sum_card_recent_le_target (v : List ℕ) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 v.length,
      (achievableSums (v.take k) T \ achievableSums (v.take (k - 1)) T).card ≤ T := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 v.length : Set ℕ)
      (fun k => achievableSums (v.take k) T \ achievableSums (v.take (k - 1)) T) := by
    intro i hi j hj hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hxiS, hxiNot⟩ := Finset.mem_sdiff.1 hxi
    obtain ⟨hxjS, hxjNot⟩ := Finset.mem_sdiff.1 hxj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hxjNot (achievableSums_take_mono (by omega : i ≤ j - 1) hxiS)
    · exact hxiNot (achievableSums_take_mono (by omega : j ≤ i - 1) hxjS)
  rw [← Finset.card_biUnion hdisj]
  have hsub : (Finset.Icc 1 v.length).biUnion
      (fun k => achievableSums (v.take k) T \ achievableSums (v.take (k - 1)) T) ⊆
      Finset.Icc 1 T := by
    intro x hx
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.1 hx
    exact achievableSums_subset_Icc _ _ (Finset.mem_sdiff.1 hxk).1
  calc ((Finset.Icc 1 v.length).biUnion _).card
      ≤ (Finset.Icc 1 T).card := Finset.card_le_card hsub
    _ = T := by simp

end Papers.arxiv_2409_11076
