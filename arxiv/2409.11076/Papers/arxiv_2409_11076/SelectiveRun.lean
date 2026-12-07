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

public import Papers.arxiv_2409_11076.SelectiveDP
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Selective Algorithm Execution, Backtracking Recovery & Snapshot Isolation

This module completes Section 3 of Nick Dawes, *"Selective Algorithm Processing of Subset Sum
Distributions"* (`arXiv:2409.11076`, `main.tex:31-49,81-83`):

- Per-bin execution (`processBin`), single-value step (`stepValue`), and full sorted-input driver
  (`runSelectiveSorted`, `runSelective`).
- Backtracking solution recovery (`backtrack`, `solveSelective`) from the first-index array `s`.
- End-to-end decision and witness-recovery correctness theorems against `HasSubsetSum`.
- Formalization Note 1 (`naive_inplace_dp_false_positive`): concrete counterexample showing that
  literal immediate in-place updates during ascending bin traversal without pre-step snapshot
  isolation (`0 < s_x < i`) produce false positives.

## Main definitions

- `processBin`, `stepValue`, `runSelectiveFrom`, `runSelectiveSorted`, `runSelective`.
- `backtrack`, `solveSelective`.
- `naiveInplaceStep`.

## Main results

- `stepValue_valid` and `runSelectiveFrom_valid_and_binOps`: invariant preservation and `n * g`
  bin-operation bound (reused by IPSCD in `SpecialCases.lean`).
- `runSelective_decides_subsetSum`: exact decision equivalence `0 < s_T ↔ HasSubsetSum m T`.
- `backtrack_sound` and `solveSelective_sound_and_complete`: exact sub-multiset solution recovery.
- `naive_inplace_dp_false_positive`: counterexample for naive in-place ascending bin updates.
-/

public section

namespace Papers.arxiv_2409_11076

open scoped List

/-! ### Full selective algorithm driver (§3.1) -/

/-- Process one bin `j` during a non-RVDP value step (`main.tex:48,120-139`), reading from the
pre-step snapshot `st₀` and recording newly discovered sums into `st`. -/
@[expose] def processBin {cfg : BinConfig} (stepIdx vi : ℕ) (st₀ st : SelectiveState cfg)
    (j : Fin cfg.numBins) : SelectiveState cfg :=
  let st1 := { st with binOps := st.binOps + 1 }
  if !isUsefulSourceBin st₀ vi j then
    st1
  else
    match selectBinAlgo st₀ vi j with
    | .dp => processCandidates stepIdx st1 (dpCandidates st₀ vi j)
    | .sdp =>
      let insp := sdpInspected st₀ vi j
      let st2 := { st1 with totalConsidered := st1.totalConsidered + insp.length }
      let cands := insp.filter (fun y => decide (vi < y ∧ 0 < st₀.firstIdx (y - vi)))
      recordIfNewList stepIdx st2 cands

/-- Process one input value `vi` at 1-based index `stepIdx` (`main.tex:47-49`):
uses RVDP when `prevVal = some vi`, otherwise scans bins with the useful-bin filter and DP/SDP
selector, and finally processes the singleton candidate `y = vi`. -/
@[expose] def stepValue {cfg : BinConfig} (prevVal : Option ℕ) (stepIdx vi : ℕ)
    (st₀ : SelectiveState cfg) : SelectiveState cfg :=
  let stStart := { st₀ with recent := [] }
  let stMid :=
    if prevVal = some vi then
      processCandidates stepIdx stStart (rvdpCandidates st₀ vi)
    else
      (List.finRange cfg.numBins).foldl (processBin stepIdx vi st₀) stStart
  let stFinal := processCandidate stepIdx stMid vi
  { stFinal with stepsProcessed := st₀.stepsProcessed + 1 }

theorem stepValue_rvdp_empty_mem {cfg : BinConfig} (stepIdx vi : ℕ) (st : SelectiveState cfg)
    (hrec : st.recent = []) (hvi : 0 < st.firstIdx vi) :
    stepValue (some vi) stepIdx vi st =
      { st with totalConsidered := st.totalConsidered + 1,
                stepsProcessed := st.stepsProcessed + 1 } := by
  cases st
  dsimp only at hrec hvi
  subst hrec
  unfold stepValue
  dsimp only
  simp only [↓reduceIte]
  rw [rvdpCandidates_eq_nil (vi := vi) rfl, processCandidates_nil,
    processCandidate_of_firstIdx_pos stepIdx _ hvi]

/-- Run the selective algorithm over a list of positive values starting from state `st₀` with
optional preceding value `prevVal`. -/
@[expose] def runSelectiveFrom {cfg : BinConfig} :
    Option ℕ → ℕ → SelectiveState cfg → List ℕ → SelectiveState cfg
  | _, _, st, [] => st
  | prevVal, k, st, vi :: rest =>
    runSelectiveFrom (some vi) (k + 1) (stepValue prevVal (k + 1) vi st) rest

@[simp]
theorem runSelectiveFrom_nil {cfg : BinConfig} (prevVal : Option ℕ) (k : ℕ)
    (st : SelectiveState cfg) :
    runSelectiveFrom prevVal k st [] = st := rfl

theorem runSelectiveFrom_cons {cfg : BinConfig} (prevVal : Option ℕ) (k : ℕ)
    (st : SelectiveState cfg) (vi : ℕ) (rest : List ℕ) :
    runSelectiveFrom prevVal k st (vi :: rest) =
      runSelectiveFrom (some vi) (k + 1) (stepValue prevVal (k + 1) vi st) rest := rfl

/-- Run the selective algorithm on a pre-sorted list `v` starting from the initial state. -/
@[expose] def runSelectiveSorted {cfg : BinConfig} (v : List ℕ) : SelectiveState cfg :=
  runSelectiveFrom none 0 (SelectiveState.init cfg) v

/-- Full selective algorithm system (`main.tex:45-49`): sorts the input multiset low-to-high and
runs selective DP/SDP/RVDP processing. -/
@[expose] def runSelective (cfg : BinConfig) (v : List ℕ) : SelectiveState cfg :=
  runSelectiveSorted (v.mergeSort (fun a b => decide (a ≤ b)))

theorem runSelective_eq_runSelectiveSorted_of_pairwise {cfg : BinConfig} {v : List ℕ}
    (h : v.Pairwise (· ≤ ·)) :
    runSelective cfg v = runSelectiveSorted (cfg := cfg) v := by
  rw [runSelective, List.mergeSort_eq_self (· ≤ ·) h]

private theorem processBin_midStepValid {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv S : Finset ℕ} {st₀ st : SelectiveState cfg}
    (hst₀ : st₀.Valid v k activeUniv) (hm : MidStepValid v k activeUniv S st)
    (j : Fin cfg.numBins) :
    ∃ S', S ⊆ S' ∧
      (∀ x ∈ achievableSums (v.take k) cfg.target ∩ cfg.binRange j,
        x + v[k]'hm.hk ∈ activeUniv → x + v[k]'hm.hk ∈ S') ∧
      MidStepValid v k activeUniv S' (processBin (k + 1) (v[k]'hm.hk) st₀ st j) := by
  have hkLt : k < v.length := hm.hk
  have hm1 : MidStepValid v k activeUniv S { st with binOps := st.binOps + 1 } :=
    { hk := hm.hk, hv_pos := hm.hv_pos, univ_subset := hm.univ_subset
      pre_subset := hm.pre_subset, subset_post := hm.subset_post
      post_subset_univ := hm.post_subset_univ, steps_eq := hm.steps_eq
      firstIdx_pos_iff := hm.firstIdx_pos_iff, firstIdx_le_of_pre := hm.firstIdx_le_of_pre
      backtrack := hm.backtrack, bins_consistent := hm.bins_consistent
      uncomp_consistent := hm.uncomp_consistent, recent_nodup := hm.recent_nodup
      recent_mem := hm.recent_mem }
  unfold processBin
  by_cases huse : isUsefulSourceBin st₀ v[k] j = false
  · simp only [huse, Bool.not_false, ↓reduceIte]
    refine ⟨S, Finset.Subset.refl _, ?_, hm1⟩
    intro x hx hU
    by_contra hNotS
    have hNotPre : x + v[k] ∉ achievableSums (v.take k) cfg.target :=
      fun h => hNotS (hm.pre_subset h)
    exact nonUsefulSourceBin_no_new_sums hst₀ j huse hx (Finset.mem_sdiff.2 ⟨hU, hNotPre⟩)
  · have huseT : isUsefulSourceBin st₀ v[k] j = true := by
      cases h : isUsefulSourceBin st₀ v[k] j <;> simp_all
    simp only [huseT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hchoice : selectBinAlgo st₀ v[k] j
    · have hcands : ∀ y ∈ dpCandidates st₀ v[k] j, 1 ≤ y → y ≤ cfg.target →
          y ∈ achievableSums (v.take (k + 1)) cfg.target := by
        intro y hy hy1 hyT
        obtain ⟨x, hxMem, rfl⟩ := List.mem_map.1 hy
        have hxS := (Finset.mem_inter.1 (((hst₀.bins_consistent j).computed_mem x).1 hxMem)).1
        rw [achievableSums_take_succ hm.hk, mem_stepSums_iff]
        exact ⟨hy1, hyT, Or.inr (Or.inr ⟨x, hxS, rfl⟩)⟩
      have hres := processCandidates_midStepValid hm1 (dpCandidates st₀ v[k] j) hcands
      refine ⟨_, Finset.subset_union_left, ?_, hres⟩
      intro x hx hU
      have hIcc := Finset.mem_Icc.1 (hm.univ_subset hU)
      have hxMem : x ∈ (st₀.bins j).computed := ((hst₀.bins_consistent j).computed_mem x).2 hx
      refine Finset.mem_union_right _ ?_
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨List.mem_map.2 ⟨x, hxMem, rfl⟩, by simp [hIcc.1, hIcc.2]⟩
    · set cands := (sdpInspected st₀ v[k] j).filter
        (fun y => decide (v[k] < y ∧ 0 < st₀.firstIdx (y - v[k])))
      have hcands_eq : cands = sdpCandidates st₀ v[k] j := rfl
      have hm2 : MidStepValid v k activeUniv S
          { st with
            binOps := st.binOps + 1
            totalConsidered := st.totalConsidered + (sdpInspected st₀ v[k] j).length } :=
        { hk := hm1.hk, hv_pos := hm1.hv_pos, univ_subset := hm1.univ_subset
          pre_subset := hm1.pre_subset, subset_post := hm1.subset_post
          post_subset_univ := hm1.post_subset_univ, steps_eq := hm1.steps_eq
          firstIdx_pos_iff := hm1.firstIdx_pos_iff, firstIdx_le_of_pre := hm1.firstIdx_le_of_pre
          backtrack := hm1.backtrack, bins_consistent := hm1.bins_consistent
          uncomp_consistent := hm1.uncomp_consistent, recent_nodup := hm1.recent_nodup
          recent_mem := hm1.recent_mem }
      have hcands : ∀ y ∈ cands, 1 ≤ y → y ≤ cfg.target →
          y ∈ achievableSums (v.take (k + 1)) cfg.target := by
        intro y hy _ _
        rw [hcands_eq] at hy
        rw [achievableSums_take_succ hm.hk]
        exact (Finset.mem_sdiff.1 (sdpCandidates_sound hst₀ j hy)).1
      have hres := recordIfNewList_midStepValid hm2 cands hcands
      refine ⟨_, Finset.subset_union_left, ?_, hres⟩
      intro x hx hU
      by_cases hxPre : x + v[k] ∈ achievableSums (v.take k) cfg.target
      · exact Finset.mem_union_left _ (hm.pre_subset hxPre)
      · have hExact := dp_new_subset_sdpExact hst₀ j hx (Finset.mem_sdiff.2 ⟨hU, hxPre⟩)
        have hMemCands : x + v[k] ∈ cands := mem_sdpCandidates_of_mem_sdpExactCandidates hExact
        have hIcc := Finset.mem_Icc.1 (hm.univ_subset hU)
        refine Finset.mem_union_right _ ?_
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨hMemCands, by simp [hIcc.1, hIcc.2]⟩

private theorem processBin_binOps {cfg : BinConfig} (stepIdx vi : ℕ)
    (st₀ st : SelectiveState cfg) (j : Fin cfg.numBins) :
    (processBin stepIdx vi st₀ st j).binOps = st.binOps + 1 := by
  unfold processBin
  split_ifs
  · rfl
  · cases selectBinAlgo st₀ vi j
    · rw [processCandidates_binOps]
    · rw [recordIfNewList_binOps]

private theorem foldl_processBin_binOps {cfg : BinConfig} (stepIdx vi : ℕ)
    (st₀ st : SelectiveState cfg) (js : List (Fin cfg.numBins)) :
    (js.foldl (processBin stepIdx vi st₀) st).binOps = st.binOps + js.length := by
  induction js generalizing st with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, processBin_binOps]
    omega

private theorem foldl_processBin_midStepValid {cfg : BinConfig} {v : List ℕ} {k : ℕ}
    {activeUniv S : Finset ℕ} {st₀ st : SelectiveState cfg}
    (hst₀ : st₀.Valid v k activeUniv) (hm : MidStepValid v k activeUniv S st)
    (js : List (Fin cfg.numBins)) :
    ∃ S', S ⊆ S' ∧
      (∀ j ∈ js, ∀ x ∈ achievableSums (v.take k) cfg.target ∩ cfg.binRange j,
        x + v[k]'hm.hk ∈ activeUniv → x + v[k]'hm.hk ∈ S') ∧
      MidStepValid v k activeUniv S' (js.foldl (processBin (k + 1) (v[k]'hm.hk) st₀) st) := by
  induction js generalizing S st with
  | nil => exact ⟨S, Finset.Subset.refl _, fun j hj => by simp at hj, hm⟩
  | cons j rest ih =>
    obtain ⟨S1, hS1, hjCov, hm1⟩ := processBin_midStepValid hst₀ hm j
    obtain ⟨S2, hS2, hrestCov, hm2⟩ := ih hm1
    refine ⟨S2, hS1.trans hS2, ?_, hm2⟩
    intro j' hj' x hx hU
    rcases List.mem_cons.1 hj' with rfl | hmem
    · exact hS2 (hjCov x hx hU)
    · exact hrestCov j' hmem x hx hU

/-- Single-step invariant preservation: `stepValue` transitions a valid state at step `k` to a
valid state at step `k + 1`, whether RVDP or bin-wise DP/SDP is chosen (`main.tex:47-49`). -/
theorem stepValue_valid {cfg : BinConfig} {v : List ℕ} {k : ℕ} {activeUniv : Finset ℕ}
    {st₀ : SelectiveState cfg} (hst : st₀.Valid v k activeUniv)
    (hk : k < v.length) (hv_pos : 0 < v[k])
    (hpost : achievableSums (v.take (k + 1)) cfg.target ⊆ activeUniv)
    {prevVal : Option ℕ}
    (hprev : ∀ p, prevVal = some p → 0 < k ∧ v[k - 1]! = p) :
    (stepValue prevVal (k + 1) v[k] st₀).Valid v (k + 1) activeUniv := by
  have hmStart := midStepValid_start hst hk hv_pos hpost
  unfold stepValue
  have hmid : ∃ S_mid,
      MidStepValid v k activeUniv S_mid
        (if prevVal = some v[k] then processCandidates (k + 1) { st₀ with recent := [] }
            (rvdpCandidates st₀ v[k])
         else (List.finRange cfg.numBins).foldl (processBin (k + 1) v[k] st₀)
            { st₀ with recent := [] }) ∧
      (∀ x ∈ achievableSums (v.take k) cfg.target, x + v[k] ≤ cfg.target → x + v[k] ∈ S_mid) := by
    by_cases hrep : prevVal = some v[k]
    · simp only [hrep, ↓reduceIte]
      obtain ⟨hk0, hvPrevEq⟩ := hprev v[k] hrep
      have hvk_eq : v[k] = v[k - 1] := by
        have hkPrev : k - 1 < v.length := by omega
        have hbang : v[k - 1]! = v[k - 1] := by
          simp [getElem!_pos v (k - 1) hkPrev]
        omega
      have hcands : ∀ y ∈ rvdpCandidates st₀ v[k], 1 ≤ y → y ≤ cfg.target →
          y ∈ achievableSums (v.take (k + 1)) cfg.target := by
        intro y hy hy1 hyT
        obtain ⟨x, hxRec, rfl⟩ := List.mem_map.1 hy
        have hxS : x ∈ achievableSums (v.take k) cfg.target :=
          (Finset.mem_sdiff.1 ((hst.recent_mem x).1 hxRec).2).1
        rw [achievableSums_take_succ hk, mem_stepSums_iff]
        exact ⟨hy1, hyT, Or.inr (Or.inr ⟨x, hxS, rfl⟩)⟩
      have hres := processCandidates_midStepValid hmStart (rvdpCandidates st₀ v[k]) hcands
      refine ⟨_, hres, ?_⟩
      intro x hxS hle
      have hxIcc := Finset.mem_Icc.1 (achievableSums_subset_Icc _ _ hxS)
      have hmemPost : x + v[k] ∈ achievableSums (v.take (k + 1)) cfg.target := by
        rw [achievableSums_take_succ hk, mem_stepSums_iff]
        exact ⟨by omega, hle, Or.inr (Or.inr ⟨x, hxS, rfl⟩)⟩
      rw [rvdp_step_complete hk0 hk hvk_eq, Finset.mem_union] at hmemPost
      rcases hmemPost with hpre | hnew
      · exact Finset.mem_union_left _ hpre
      · rw [Finset.mem_filter, Finset.mem_image] at hnew
        obtain ⟨⟨x', hx'Diff, hx'Sum⟩, hy1, hyT⟩ := hnew
        have hx'Rec : x' ∈ st₀.recent := (hst.recent_mem x').2 ⟨by omega, hx'Diff⟩
        refine Finset.mem_union_right _ ?_
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨List.mem_map.2 ⟨x', hx'Rec, hx'Sum⟩, by simp [hy1, hyT]⟩
    · simp only [hrep, ↓reduceIte]
      obtain ⟨S', _, hcov, hm'⟩ :=
        foldl_processBin_midStepValid hst hmStart (List.finRange cfg.numBins)
      refine ⟨S', hm', ?_⟩
      intro x hxS hle
      have hxIcc := Finset.mem_Icc.1 (achievableSums_subset_Icc _ _ hxS)
      let j := cfg.binOf x
      have hxB : x ∈ cfg.binRange j := cfg.mem_binRange_binOf hxIcc.1 hxIcc.2
      have hpostMem : x + v[k] ∈ achievableSums (v.take (k + 1)) cfg.target := by
        rw [achievableSums_take_succ hk, mem_stepSums_iff]
        exact ⟨by omega, hle, Or.inr (Or.inr ⟨x, hxS, rfl⟩)⟩
      exact hcov j (List.mem_finRange j) x (Finset.mem_inter.2 ⟨hxS, hxB⟩) (hpost hpostMem)
  obtain ⟨S_mid, hmMid, hcovMid⟩ := hmid
  have hv_valid : 1 ≤ v[k] → v[k] ≤ cfg.target →
      v[k] ∈ achievableSums (v.take (k + 1)) cfg.target := by
    intro h1 hT
    rw [achievableSums_take_succ hk, mem_stepSums_iff]
    exact ⟨h1, hT, Or.inr (Or.inl rfl)⟩
  have hmFinal := processCandidate_midStepValid hmMid hv_valid
  have hSeq : (if 1 ≤ v[k] ∧ v[k] ≤ cfg.target then insert v[k] S_mid else S_mid) =
      achievableSums (v.take (k + 1)) cfg.target := by
    apply Finset.Subset.antisymm hmFinal.subset_post
    intro y hy
    rw [achievableSums_take_succ hk, mem_stepSums_iff] at hy
    obtain ⟨hy1, hyT, hpre | rfl | ⟨x, hxS, rfl⟩⟩ := hy
    · split_ifs
      · exact Finset.mem_insert_of_mem (hmMid.pre_subset hpre)
      · exact hmMid.pre_subset hpre
    · simp only [hy1, hyT, and_self, ↓reduceIte]
      exact Finset.mem_insert_self _ _
    · split_ifs
      · exact Finset.mem_insert_of_mem (hcovMid x hxS hyT)
      · exact hcovMid x hxS hyT
  rw [hSeq] at hmFinal
  exact
    { univ_subset := hmFinal.univ_subset
      achieved_subset_univ := hmFinal.post_subset_univ
      steps_eq := by simp [hst.steps_eq]
      firstIdx_pos_iff := hmFinal.firstIdx_pos_iff
      backtrack := hmFinal.backtrack
      bins_consistent := hmFinal.bins_consistent
      uncomp_consistent := hmFinal.uncomp_consistent
      recent_nodup := hmFinal.recent_nodup
      recent_mem := fun x => by
        simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, Nat.add_sub_cancel, true_and]
        exact hmFinal.recent_mem x }

theorem stepValue_binOps_le {cfg : BinConfig} (prevVal : Option ℕ) (stepIdx vi : ℕ)
    (st₀ : SelectiveState cfg) :
    (stepValue prevVal stepIdx vi st₀).binOps ≤ st₀.binOps + cfg.numBins := by
  unfold stepValue
  dsimp only
  rw [processCandidate_binOps]
  split_ifs
  · rw [processCandidates_binOps]; dsimp only; omega
  · rw [foldl_processBin_binOps, List.length_finRange]

/-- Running `runSelectiveFrom` over the remaining suffix `v.drop k` preserves `Valid` and keeps
`binOps` bounded by `st.binOps + (v.length - k) * cfg.numBins`. -/
theorem runSelectiveFrom_valid_and_binOps {cfg : BinConfig} {v : List ℕ}
    {activeUniv : Finset ℕ} (hv_pos : ∀ a ∈ v, 0 < a)
    (hAll : achievableSums v cfg.target ⊆ activeUniv) :
    ∀ k prevVal (st : SelectiveState cfg),
      k ≤ v.length →
      st.Valid v k activeUniv →
      (∀ p, prevVal = some p → 0 < k ∧ v[k - 1]! = p) →
      (runSelectiveFrom prevVal k st (v.drop k)).Valid v v.length activeUniv ∧
        (runSelectiveFrom prevVal k st (v.drop k)).binOps ≤
          st.binOps + (v.length - k) * cfg.numBins := by
  intro k
  suffices h : ∀ m k prevVal (st : SelectiveState cfg),
      v.length - k = m →
      k ≤ v.length →
      st.Valid v k activeUniv →
      (∀ p, prevVal = some p → 0 < k ∧ v[k - 1]! = p) →
      (runSelectiveFrom prevVal k st (v.drop k)).Valid v v.length activeUniv ∧
        (runSelectiveFrom prevVal k st (v.drop k)).binOps ≤
          st.binOps + m * cfg.numBins by
    intro prevVal st hk hst hprev
    exact h (v.length - k) k prevVal st rfl hk hst hprev
  intro m
  induction m with
  | zero =>
    intro k prevVal st hsub hk hst _
    have hkEq : k = v.length := by omega
    subst hkEq
    simp [hst]
  | succ m ih =>
    intro k prevVal st hsub hk hst hprev
    have hkLt : k < v.length := by omega
    have hdrop : v.drop k = v[k] :: v.drop (k + 1) := List.drop_eq_getElem_cons hkLt
    rw [hdrop, runSelectiveFrom]
    have hpost : achievableSums (v.take (k + 1)) cfg.target ⊆ activeUniv :=
      (achievableSums_take_mono (by omega : k + 1 ≤ v.length)).trans (by simpa using hAll)
    have hvk_pos : 0 < v[k] := hv_pos v[k] (List.getElem_mem hkLt)
    have hstep := stepValue_valid hst hkLt hvk_pos hpost hprev
    have hprevNext : ∀ p, some v[k] = some p → 0 < k + 1 ∧ v[k + 1 - 1]! = p := by
      intro p hp
      injection hp with hEq
      refine ⟨Nat.succ_pos k, ?_⟩
      simp [getElem!_pos v k hkLt, hEq]
    obtain ⟨hval, hops⟩ := ih (k + 1) (some v[k]) (stepValue prevVal (k + 1) v[k] st)
      (by omega) (by omega) hstep hprevNext
    refine ⟨hval, ?_⟩
    have hbin := stepValue_binOps_le prevVal (k + 1) v[k] st
    calc (runSelectiveFrom (some v[k]) (k + 1) (stepValue prevVal (k + 1) v[k] st)
            (v.drop (k + 1))).binOps
        ≤ (stepValue prevVal (k + 1) v[k] st).binOps + m * cfg.numBins := hops
      _ ≤ (st.binOps + cfg.numBins) + m * cfg.numBins := Nat.add_le_add_right hbin _
      _ = st.binOps + (m + 1) * cfg.numBins := by ring

/-- **Main invariant theorem for `runSelectiveSorted`** (`main.tex:45-49`): after processing all
values of `v`, the state satisfies `Valid` at `k = v.length` and uses at most
`v.length * cfg.numBins` bin inspections. -/
theorem runSelectiveSorted_valid {cfg : BinConfig} {v : List ℕ} (hv_pos : ∀ a ∈ v, 0 < a) :
    (runSelectiveSorted (cfg := cfg) v).Valid v v.length (Finset.Icc 1 cfg.target) ∧
      (runSelectiveSorted (cfg := cfg) v).binOps ≤ v.length * cfg.numBins := by
  have h := runSelectiveFrom_valid_and_binOps hv_pos (achievableSums_subset_Icc v cfg.target)
    0 none (SelectiveState.init cfg) (Nat.zero_le _) (SelectiveState.valid_init cfg v)
    (fun _ hp => by simp at hp)
  simpa [runSelectiveSorted, SelectiveState.init_binOps] using h

/-- For any intermediate sum `1 ≤ y ≤ cfg.target`, `(runSelective cfg v).firstIdx y > 0` holds
if and only if `HasSubsetSum (v : Multiset ℕ) y`. -/
theorem runSelective_firstIdx_pos_iff {cfg : BinConfig} {v : List ℕ} (hv_pos : ∀ a ∈ v, 0 < a)
    {y : ℕ} (hy1 : 1 ≤ y) (hyT : y ≤ cfg.target) :
    0 < (runSelective cfg v).firstIdx y ↔ HasSubsetSum (v : Multiset ℕ) y := by
  let vSorted := v.mergeSort (fun a b => decide (a ≤ b))
  have hperm : vSorted.Perm v := List.mergeSort_perm v _
  have hvS_pos : ∀ a ∈ vSorted, 0 < a := fun a ha => hv_pos a (hperm.subset ha)
  have hval := (runSelectiveSorted_valid (cfg := cfg) hvS_pos).1
  rw [runSelective, hval.firstIdx_pos_iff, List.take_length, mem_achievableSums_iff]
  constructor
  · intro h; exact (hasSubsetSum_perm_iff hperm y).1 h.2.2
  · intro h; exact ⟨hy1, hyT, (hasSubsetSum_perm_iff hperm y).2 h⟩

/-- **Headline Theorem 1 (Decision correctness of the selective algorithm system)**
(`main.tex:15,33,45-49`): for every list `v` of positive integers and any valid `BinConfig`
targeting `T = cfg.target`, `(runSelective cfg v).firstIdx cfg.target > 0` holds if and only if
`HasSubsetSum (v : Multiset ℕ) cfg.target`. -/
theorem runSelective_decides_subsetSum {cfg : BinConfig} {v : List ℕ} (hv_pos : ∀ a ∈ v, 0 < a) :
    0 < (runSelective cfg v).firstIdx cfg.target ↔
      HasSubsetSum (v : Multiset ℕ) cfg.target := by
  let vSorted := v.mergeSort (fun a b => decide (a ≤ b))
  have hperm : vSorted.Perm v := List.mergeSort_perm v _
  have hvS_pos : ∀ a ∈ vSorted, 0 < a := fun a ha => hv_pos a (hperm.subset ha)
  have hval := (runSelectiveSorted_valid (cfg := cfg) hvS_pos).1
  rw [runSelective, hval.firstIdx_pos_iff, List.take_length,
    target_mem_achievableSums_iff cfg.target_pos]
  exact hasSubsetSum_perm_iff hperm cfg.target

/-- **Bin-management bound** (`main.tex:41`): the selective algorithm inspects at most
`n * g` bins in total across all `n` input values. -/
theorem runSelective_binOps_le (cfg : BinConfig) {v : List ℕ} (hv_pos : ∀ a ∈ v, 0 < a) :
    (runSelective cfg v).binOps ≤ v.length * cfg.numBins := by
  let vSorted := v.mergeSort (fun a b => decide (a ≤ b))
  have hperm : vSorted.Perm v := List.mergeSort_perm v _
  have hvS_pos : ∀ a ∈ vSorted, 0 < a := fun a ha => hv_pos a (hperm.subset ha)
  have h := (runSelectiveSorted_valid (cfg := cfg) hvS_pos).2
  simpa [runSelective, vSorted, List.length_mergeSort] using h

/-! ### Backtracking solution recovery (§3, `main.tex:33`) -/

/-- Backtracking helper following `s_x` from `x` down to `0` (`main.tex:33`), bounded structurally
by the current horizon `fuel`. -/
@[expose] def backtrackAux (v : List ℕ) (firstIdx : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, x =>
    let i := firstIdx x
    if i = 0 ∨ fuel + 1 < i then []
    else
      let vi := v.getD (i - 1) 0
      if x = vi then [vi]
      else backtrackAux v firstIdx (i - 1) (x - vi) ++ [vi]

/-- Recover a subset summing to `x` by backtracking from `firstIdx x` (`main.tex:33`). -/
@[expose] def backtrack (v : List ℕ) (firstIdx : ℕ → ℕ) (k x : ℕ) : List ℕ :=
  backtrackAux v firstIdx k x

private theorem backtrackAux_sound {v : List ℕ} {T K : ℕ} {firstIdx : ℕ → ℕ}
    (hbt : SelectiveState.BacktrackValid v T K firstIdx) :
    ∀ fuel x, 0 < firstIdx x → firstIdx x ≤ fuel →
      backtrackAux v firstIdx fuel x <+ v.take fuel ∧ (backtrackAux v firstIdx fuel x).sum = x := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro x hpos hle
    cases fuel with
    | zero => omega
    | succ m =>
      unfold backtrackAux
      set i := firstIdx x
      have hiSpec := hbt x i rfl hpos
      have hiPos : i ≠ 0 := Nat.ne_of_gt hpos
      have hiLe : ¬ m + 1 < i := by omega
      simp only [hiPos, hiLe, or_self, ↓reduceIte]
      set vi := v.getD (i - 1) 0
      have hiLtLen : i - 1 < v.length := by omega
      have hviEq : vi = v[i - 1] := by
        simp [vi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLtLen]
      have htake_sub : v.take i <+ v.take (m + 1) := by
        have : v.take i = (v.take (m + 1)).take i := by
          simp [List.take_take, Nat.min_eq_left hle]
        rw [this]
        exact List.take_sublist i (v.take (m + 1))
      have htake_i : v.take i = v.take (i - 1) ++ [vi] := by
        have hiEq : (i - 1) + 1 = i := by omega
        conv_lhs => rw [← hiEq]
        rw [List.take_add_one, List.getElem?_eq_getElem hiLtLen, Option.toList_some, hviEq]
      split_ifs with hxvi
      · refine ⟨?_, by simp [hxvi]⟩
        have h1 : [vi] <+ v.take i := by
          rw [htake_i]; exact List.sublist_append_right _ _
        exact h1.trans htake_sub
      · rcases hiSpec.2.2.2.2.2 with heq | ⟨hlt, hprevPos, hprevLt⟩
        · exact (hxvi heq).elim
        · have hfuelLt : i - 1 < m + 1 := by omega
          obtain ⟨hsubPrev, hsumPrev⟩ :=
            ih (i - 1) hfuelLt (x - vi) hprevPos (by omega)
          refine ⟨?_, ?_⟩
          · have h1 : backtrackAux v firstIdx (i - 1) (x - vi) ++ [vi] <+ v.take i := by
              rw [htake_i]
              exact hsubPrev.append (List.Sublist.refl [vi])
            exact h1.trans htake_sub
          · simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, hsumPrev]
            omega

/-- **Backtracking soundness theorem** (`main.tex:33`): whenever `firstIdx` satisfies
`BacktrackValid v T k firstIdx` and `0 < firstIdx x`, `backtrack v firstIdx k x` returns a genuine
sublist of `v.take k` whose elements sum exactly to `x`. -/
theorem backtrack_sound {v : List ℕ} {T : ℕ} {firstIdx : ℕ → ℕ} {k x : ℕ}
    (hbt : SelectiveState.BacktrackValid v T k firstIdx) (hpos : 0 < firstIdx x) :
    backtrack v firstIdx k x <+ v.take k ∧ (backtrack v firstIdx k x).sum = x :=
  backtrackAux_sound hbt k x hpos (hbt x (firstIdx x) rfl hpos).1

/-- Full witness-recovering selective solver (`main.tex:33,45-49`): runs `runSelective` and
backtracks from `s_T` whenever `s_T > 0`. -/
@[expose] def solveSelective (cfg : BinConfig) (v : List ℕ) : Option (List ℕ) :=
  let vSorted := v.mergeSort (fun a b => decide (a ≤ b))
  let st := runSelectiveSorted (cfg := cfg) vSorted
  if 0 < st.firstIdx cfg.target then
    some (backtrack vSorted st.firstIdx vSorted.length cfg.target)
  else
    none

/-- **Headline Theorem 2 (End-to-end decision and witness-recovery correctness)**
(`main.tex:15,33,45-49`): for every list `v` of positive integers and valid `BinConfig`,
`solveSelective` returns `some sol` iff `HasSubsetSum (v : Multiset ℕ) cfg.target`, and every
returned `sol` is a genuine sub-multiset of `v` summing to `cfg.target`. -/
theorem solveSelective_sound_and_complete {cfg : BinConfig} {v : List ℕ}
    (hv_pos : ∀ a ∈ v, 0 < a) :
    ((solveSelective cfg v).isSome ↔ HasSubsetSum (v : Multiset ℕ) cfg.target) ∧
      ∀ sol, solveSelective cfg v = some sol →
        (sol : Multiset ℕ) ≤ (v : Multiset ℕ) ∧ sol.sum = cfg.target := by
  let vSorted := v.mergeSort (fun a b => decide (a ≤ b))
  have hperm : vSorted.Perm v := List.mergeSort_perm v _
  have hvS_pos : ∀ a ∈ vSorted, 0 < a := fun a ha => hv_pos a (hperm.subset ha)
  have hval := (runSelectiveSorted_valid (cfg := cfg) hvS_pos).1
  have hdec : 0 < (runSelectiveSorted (cfg := cfg) vSorted).firstIdx cfg.target ↔
      HasSubsetSum (v : Multiset ℕ) cfg.target := by
    simpa [runSelective, vSorted] using runSelective_decides_subsetSum (cfg := cfg) hv_pos
  constructor
  · unfold solveSelective
    dsimp only
    split_ifs with h
    · simp [hdec.1 h]
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hmem; exact h (hdec.2 hmem)
  · intro sol hsol
    unfold solveSelective at hsol
    dsimp only at hsol
    split_ifs at hsol with h
    · injection hsol with hsolEq
      subst hsolEq
      obtain ⟨hsub, hsum⟩ := backtrack_sound hval.backtrack h
      rw [List.take_length] at hsub
      exact ⟨Multiset.coe_le.2 (hsub.subperm.trans hperm.subperm), hsum⟩

/-! ### Formalization Note 1: In-place ascending bin-update counterexample (§3.1 / §3.1.3) -/

/-- Literal ascending bin-by-bin DP step that updates `firstIdx` and target bins in-place
immediately as each candidate `y = x + vi` is discovered (without pre-step snapshot isolation
`0 < s_x < i`), matching a literal reading of `main.tex:48,81-83`. -/
@[expose] def naiveInplaceStep (cfg : BinConfig) (stepIdx vi : ℕ) (st : SelectiveState cfg) :
    SelectiveState cfg :=
  let stMid := (List.finRange cfg.numBins).foldl
    (fun cur j => processCandidates stepIdx cur ((cur.bins j).computed.map (· + vi))) st
  processCandidate stepIdx stMid vi

/-- **Formalization Note 1 Counterexample** (`main.tex:48,81-83`): on the positive input multiset
`[1, 2]` with target `5` and 3 bins of width 2 (`1..2`, `3..4`, `5..5`), immediate in-place
updates during ascending bin traversal reuse `v₂ = 2` twice (`1 → 3 → 5`) and set `s 5 = 2 > 0`,
even though `¬ HasSubsetSum ([1, 2] : Multiset ℕ) 5`. -/
theorem naive_inplace_dp_false_positive :
    let cfg : BinConfig :=
      ⟨5, 3, 2, by omega, by omega, by omega, by omega⟩
    let st1 := naiveInplaceStep cfg 1 1 (SelectiveState.init cfg)
    let st2 := naiveInplaceStep cfg 2 2 st1
    (∀ a ∈ ([1, 2] : List ℕ), 0 < a) ∧
      0 < st2.firstIdx 5 ∧
      ¬ HasSubsetSum (([1, 2] : List ℕ) : Multiset ℕ) 5 := by
  refine ⟨by simp, ?_, ?_⟩
  · decide
  · rw [hasSubsetSum_coe_iff_sublist]
    rintro ⟨s, hs, hsum⟩
    have hle : s.sum ≤ ([1, 2] : List ℕ).sum :=
      List.Sublist.sum_le_sum hs (fun _ _ => Nat.zero_le _)
    simp at hle
    omega

end Papers.arxiv_2409_11076
