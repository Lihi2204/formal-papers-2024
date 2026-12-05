module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Nobach, "Pseudo-random generators
   using linear feedback shift registers with output extraction", arXiv:2404.12011,
   https://arxiv.org/abs/2404.12011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12011.VonNeumannAndThreeBit

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Run Extractor and LFSR Run-Length Distribution (`arXiv:2404.12011`, §§6–7)

This module formalizes the run extractor of Section 6 (`sec:run_generator`, Figs. 5–6, Tables 3–4)
and the exact waiting-time / run-length distribution of Section 7 (`main.tex:731–734`).

## Main results

* `runTripletStep_table`, `runLengthBit_table`: verbatim verification of Tables 3 and 4
  (`tab:triplet_generator`, `tab:runlength_generator`).
* `runTriplet_eq_runLength_cyclic`: exact equivalence of the three-bit sliding-window
  interpretation and the run-length interpretation on any cyclic maximal-run decomposition
  (`main.tex:498–515`).
* `IsMaximalLFSR.sLFSR_run_validBits_eq_eLFSR_run_validBits`: for every maximal-length `n`-bit
  LFSR with `n ≥ 3`, `sLFSR-Re` and `eLFSR-Re` emit the exact same valid output bit sequence
  (`main.tex:458–459`).
* `sLFSR2_run_ne_eLFSR2_run`: sharpness counterexample at `n = 2` showing `n ≥ 3` is necessary.
* `IsMaximalLFSR.sLFSR_run_counts`, `IsMaximalLFSR.eLFSR_run_counts`,
  `IsMaximalLFSR.sLFSR_run_efficiency`, `IsMaximalLFSR.eLFSR_run_efficiency`,
  `tendsto_run_efficiency`: exact output counts, balance, and efficiencies (`2^(n-1)/(2^n - 1) →
  1/2` for `sLFSR-Re`, exact `1/2` for `eLFSR-Re`).
* `IsMaximalLFSR.count_runs_of_le_sub_two`, `IsMaximalLFSR.exists_one_run_of_length_n`,
  `IsMaximalLFSR.no_run_longer_than_n`: exact exponential decay `2^(n - 2 - l)` per bit value
  for `1 ≤ l ≤ n - 2` and exact maximum run length `n` (`main.tex:731–734`).
-/

public section

namespace Papers.arxiv_2404_12011

open Cslib Filter Topology

/-! ### Tables 3 & 4 verbatim verification (`tab:triplet_generator`, `tab:runlength_generator`) -/

/-- Exact verification of all eight rows of Table 3 (`tab:triplet_generator`,
`main.tex:424–436`). -/
theorem runTripletStep_table :
    runTripletStep false false false = none ∧
      runTripletStep false false true = none ∧
      runTripletStep false true false = some false ∧
      runTripletStep false true true = some true ∧
      runTripletStep true false false = some false ∧
      runTripletStep true false true = some true ∧
      runTripletStep true true false = none ∧
      runTripletStep true true true = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact verification of all four cases of Table 4 (`tab:runlength_generator`,
`main.tex:481–495`). -/
theorem runLengthBit_table :
    runLengthBit false 1 = true ∧
      (∀ l, 2 ≤ l → runLengthBit false l = false) ∧
      runLengthBit true 1 = false ∧
      (∀ l, 2 ≤ l → runLengthBit true l = true) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro l hl; exact runLengthBit_of_ne_one false (by omega)
  · intro l hl; exact runLengthBit_of_ne_one true (by omega)

/-! ### Equivalence of the 3-bit and run-length interpretations (`main.tex:498–515`) -/

private def runStart (runs : List BitRun) (k : ℕ) : ℕ :=
  ((runs.take k).flatMap BitRun.toList).length

private theorem runStart_zero (runs : List BitRun) : runStart runs 0 = 0 := rfl

private theorem runStart_succ (runs : List BitRun) (k : ℕ) (hk : k < runs.length) :
    runStart runs (k + 1) = runStart runs k + (runs[k]'hk).len := by
  simp only [runStart, List.take_succ_eq_append_getElem hk, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, BitRun.toList_eq,
    List.length_replicate]

private theorem runStart_length (runs : List BitRun) :
    runStart runs runs.length = (runs.flatMap BitRun.toList).length := by
  simp [runStart]

private theorem list_range_succ_eq_cons (m : ℕ) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
    rfl

private theorem list_split_at_getElem {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    l = l.take k ++ [l[k]'hk] ++ l.drop (k + 1) := by
  rw [← List.take_succ_eq_append_getElem hk, List.take_append_drop]

private theorem flatMap_bitRun_length_split (runs : List BitRun) (k : ℕ) (hk : k < runs.length) :
    (runs.flatMap BitRun.toList).length =
      runStart runs k + (runs[k]'hk).len + ((runs.drop (k + 1)).flatMap BitRun.toList).length := by
  have hsplit := list_split_at_getElem runs k hk
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, BitRun.toList_eq, List.length_replicate, runStart]

private theorem flatMap_bitRun_getElem (runs : List BitRun) (k : ℕ) (hk : k < runs.length)
    (off : ℕ) (hoff : off < (runs[k]'hk).len) :
    let flat := runs.flatMap BitRun.toList
    have hlt : runStart runs k + off < flat.length := by
      dsimp only [flat]
      have hlen := flatMap_bitRun_length_split runs k hk
      omega
    flat[runStart runs k + off]'hlt = (runs[k]'hk).val := by
  intro flat hlt
  have hsplit := list_split_at_getElem runs k hk
  have hflat : flat =
      (runs.take k).flatMap BitRun.toList ++ (runs[k]'hk).toList ++
        (runs.drop (k + 1)).flatMap BitRun.toList := by
    dsimp only [flat]
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hlen1 : ((runs.take k).flatMap BitRun.toList).length = runStart runs k := rfl
  have hlen2 : ((runs[k]'hk).toList).length = (runs[k]'hk).len := by
    simp [BitRun.toList_eq]
  have hget :
      ((runs.take k).flatMap BitRun.toList ++ (runs[k]'hk).toList ++
        (runs.drop (k + 1)).flatMap BitRun.toList)[runStart runs k + off]'(by
          rw [← hflat]; exact hlt) = (runs[k]'hk).val := by
    rw [List.getElem_append_left (by simp [hlen1, hlen2]; omega),
      List.getElem_append_right (by omega)]
    simp [hlen1, BitRun.toList_eq]
  simpa only [hflat] using hget

private theorem flatMap_length_pos_of_cyclic {runs : List BitRun} (h : IsCyclicRunDecomp runs) :
    0 < (runs.flatMap BitRun.toList).length := by
  rcases (isCyclicRunDecomp_iff.mp h) with ⟨hlen, _, _⟩
  have h0 : 0 < runs.length := by omega
  have hcons : runs = runs[0] :: runs.tail := by
    cases runs with
    | nil => simp at h0
    | cons r rs => rfl
  have hlen_eq : (runs.flatMap BitRun.toList).length =
      (runs[0]'h0).len + (runs.tail.flatMap BitRun.toList).length := by
    conv_lhs => rw [hcons]
    simp [BitRun.toList_eq]
  have hpos := (runs[0]'h0).len_pos
  omega

private theorem cyclicRunStream_periodic (runs : List BitRun) :
    Function.Periodic (cyclicRunStream runs) (runs.flatMap BitRun.toList).length := by
  intro t
  simp only [cyclicRunStream_eq]
  by_cases h : 0 < (runs.flatMap BitRun.toList).length
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [Nat.add_mod_right]
  · rw [dite_eq_right h, dite_eq_right h]

private theorem cyclicRunStream_at_run {runs : List BitRun} (h : IsCyclicRunDecomp runs)
    (k : ℕ) (hk : k < runs.length) (off : ℕ) (hoff : off < (runs[k]'hk).len) :
    cyclicRunStream runs (runStart runs k + off) = (runs[k]'hk).val := by
  have hP := flatMap_length_pos_of_cyclic h
  have hlt : runStart runs k + off < (runs.flatMap BitRun.toList).length := by
    have hlen := flatMap_bitRun_length_split runs k hk
    omega
  simp only [cyclicRunStream_eq, hP, ↓reduceDIte, Nat.mod_eq_of_lt hlt]
  exact flatMap_bitRun_getElem runs k hk off hoff

private theorem list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun x ↦ a + x) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

/-- **Equivalence of the three-bit and run-length interpretations of the run extractor**
(`main.tex:498–515`): for any cyclic maximal-run decomposition `runs` of period `P`, applying the
three-bit sliding-window extractor aligned to the run boundaries `(j + P - 1, j, j + 1)` over one
period `j ∈ [0, P)` produces the exact list `runs.map BitRun.outputBit` of run-length outputs.
Consequently, the unshifted `runTripletValidList` is its 1-step cyclic rotation. -/
theorem runTriplet_eq_runLength_cyclic {runs : List BitRun} (h : IsCyclicRunDecomp runs) :
    let P := (runs.flatMap BitRun.toList).length
    let a := cyclicRunStream runs
    (List.range P).filterMap (fun j ↦ runTripletOutput a (j + P - 1)) =
        runs.map BitRun.outputBit ∧
      runTripletValidList a P = (runs.map BitRun.outputBit).rotate 1 := by
  rcases (isCyclicRunDecomp_iff.mp h) with ⟨hlen, hadj, hwrap⟩
  set P := (runs.flatMap BitRun.toList).length
  set a := cyclicRunStream runs
  have hP : 0 < P := flatMap_length_pos_of_cyclic h
  have hper : Function.Periodic a P := cyclicRunStream_periodic runs
  have ha_at : ∀ k (hk : k < runs.length) off (_hoff : off < (runs[k]'hk).len),
      a (runStart runs k + off) = (runs[k]'hk).val := cyclicRunStream_at_run h
  have hshifted : ∀ (k : ℕ) (hk : k ≤ runs.length),
      (List.range (runStart runs k)).filterMap (fun j ↦ runTripletOutput a (j + P - 1)) =
        (runs.take k).map BitRun.outputBit := by
    intro k hk
    induction k with
    | zero => simp [runStart_zero]
    | succ k ih =>
      have hk_lt : k < runs.length := hk
      rw [runStart_succ runs k hk_lt, list_range_add, List.filterMap_append,
        ih (Nat.le_of_succ_le hk), List.take_succ_eq_append_getElem hk_lt, List.map_append,
        List.map_singleton]
      congr 1
      set r := runs[k]'hk_lt
      have hrlen_def : (runs[k]'hk_lt).len = r.len := rfl
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero r.len_pos.ne'
      rw [hm, list_range_succ_eq_cons, List.map_cons, List.filterMap_cons]
      -- Step 1: At offset `0`, `a (j + P - 1) ≠ a j` and `a (j + 1) = r.outputBit`.
      have haj : a (runStart runs k + 0) = r.val := ha_at k hk_lt 0 r.len_pos
      have haprev : a (runStart runs k + 0 + P - 1) = !r.val := by
        by_cases hk0 : k = 0
        · subst hk0
          have hlast_idx : runStart runs (runs.length - 1) +
              ((runs[runs.length - 1]'(by omega)).len - 1) = P - 1 := by
            have h1 := runStart_succ runs (runs.length - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ runs.length), runStart_length] at h1
            have hlpos := (runs[runs.length - 1]'(by omega)).len_pos
            omega
          have heq : runStart runs 0 + 0 + P - 1 =
              runStart runs (runs.length - 1) +
                ((runs[runs.length - 1]'(by omega)).len - 1) := by
            rw [runStart_zero, hlast_idx]; omega
          rw [heq, ha_at (runs.length - 1) (by omega)
            ((runs[runs.length - 1]'(by omega)).len - 1)
            (Nat.sub_lt (runs[runs.length - 1]'(by omega)).len_pos Nat.one_pos)]
          have hne := hwrap (by omega)
          cases hv1 : (runs[runs.length - 1]'(by omega)).val <;>
            cases hv2 : (runs[0]'(by omega)).val
          · exact absurd (hv1.trans hv2.symm) hne
          · rfl
          · rfl
          · exact absurd (hv1.trans hv2.symm) hne
        · have hkprev : k - 1 < runs.length := by omega
          have hprev_pos := (runs[k - 1]'hkprev).len_pos
          have hstep_prev := runStart_succ runs (k - 1) hkprev
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hstep_prev
          have hidx : runStart runs k + 0 + P - 1 =
              (runStart runs (k - 1) + ((runs[k - 1]'hkprev).len - 1)) + P := by omega
          rw [hidx, hper, ha_at (k - 1) hkprev
            ((runs[k - 1]'hkprev).len - 1) (Nat.sub_lt hprev_pos Nat.one_pos)]
          have hne := hadj (k - 1) (by omega)
          have hidx_eq : k - 1 + 1 = k := by omega
          have hne' : (runs[k - 1]'hkprev).val ≠ r.val := by simpa [r, hidx_eq] using hne
          cases hv1 : (runs[k - 1]'hkprev).val <;> cases hv2 : r.val
          · exact absurd (hv1.trans hv2.symm) hne'
          · rfl
          · rfl
          · exact absurd (hv1.trans hv2.symm) hne'
      have hanext : a (runStart runs k + 0 + P - 1 + 2) = r.outputBit := by
        have hidx : runStart runs k + 0 + P - 1 + 2 = (runStart runs k + 1) + P := by omega
        rw [hidx, hper]
        by_cases hm0 : m = 0
        · -- Run has length `1`: `runStart runs k + 1` is the start of the next run!
          have hrlen1 : r.len = 1 := by omega
          have hout : r.outputBit = !r.val := by rw [BitRun.outputBit_eq, hrlen1, runLengthBit_one]
          rw [hout]
          by_cases hklast : k + 1 < runs.length
          · have hs := runStart_succ runs k hk_lt
            have hpos1 : runStart runs k + 1 = runStart runs (k + 1) + 0 := by omega
            rw [hpos1, ha_at (k + 1) hklast 0 (runs[k + 1]'hklast).len_pos]
            have hne := hadj k hklast
            have hne' : r.val ≠ (runs[k + 1]'hklast).val := by simpa [r] using hne
            cases hv1 : r.val <;> cases hv2 : (runs[k + 1]'hklast).val
            · exact absurd (hv1.trans hv2.symm) hne'
            · rfl
            · rfl
            · exact absurd (hv1.trans hv2.symm) hne'
          · have hkeq : k = runs.length - 1 := by omega
            have hs := runStart_succ runs k hk_lt
            have hP_eq : runStart runs k + 1 = 0 + P := by
              have hlen_end : runStart runs (k + 1) = P := by
                have : k + 1 = runs.length := by omega
                rw [this, runStart_length]
              omega
            rw [hP_eq, hper]
            have h0eq : (0 : ℕ) = runStart runs 0 + 0 := by simp [runStart_zero]
            rw [h0eq, ha_at 0 (by omega) 0 (runs[0]'(by omega)).len_pos]
            have hne := hwrap (by omega)
            have hne' : r.val ≠ (runs[0]'(by omega)).val := by simpa [r, hkeq] using hne
            cases hv1 : r.val <;> cases hv2 : (runs[0]'(by omega)).val
            · exact absurd (hv1.trans hv2.symm) hne'
            · rfl
            · rfl
            · exact absurd (hv1.trans hv2.symm) hne'
        · -- Run has length `≥ 2`: `runStart runs k + 1` stays inside run `k`!
          have hrlen2 : r.len ≠ 1 := by omega
          have hout : r.outputBit = r.val := by
            rw [BitRun.outputBit_eq, runLengthBit_of_ne_one _ hrlen2]
          rw [hout]
          exact ha_at k hk_lt 1 (by omega)
      have hhead : runTripletOutput a (runStart runs k + 0 + P - 1) = some r.outputBit := by
        simp only [runTripletOutput_eq, runTripletStep_eq]
        have hmid : runStart runs k + 0 + P - 1 + 1 = (runStart runs k + 0) + P := by omega
        rw [hmid, hper, haprev, haj, hanext]
        cases r.val <;> rfl
      rw [hhead]
      -- Step 2: Every interior offset `x + 1` (`x < m`) has equal consecutive bits (`none`).
      have htail :
          ((List.range m).map fun x ↦ runStart runs k + (x + 1)).filterMap
              (fun j ↦ runTripletOutput a (j + P - 1)) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro j hj
        rw [List.mem_map] at hj
        rcases hj with ⟨x, hx, rfl⟩
        rw [List.mem_range] at hx
        simp only [runTripletOutput_eq]
        have h1 : runStart runs k + (x + 1) + P - 1 = (runStart runs k + x) + P := by omega
        have h2 : runStart runs k + (x + 1) + P - 1 + 1 = (runStart runs k + (x + 1)) + P := by
          omega
        rw [h2, h1, hper, hper, ha_at k hk_lt x (by omega), ha_at k hk_lt (x + 1) (by omega),
          runTripletStep_self]
      dsimp only
      rw [List.map_map]
      exact congrArg (r.outputBit :: ·) htail
  have hmain : (List.range P).filterMap (fun j ↦ runTripletOutput a (j + P - 1)) =
      runs.map BitRun.outputBit := by
    have h1 := hshifted runs.length le_rfl
    simpa [runStart_length, P] using h1
  refine ⟨hmain, ?_⟩
  -- Deduce `runTripletValidList a P = (runs.map BitRun.outputBit).rotate 1`.
  obtain ⟨P', hP'⟩ := Nat.exists_eq_add_one_of_ne_zero hP.ne'
  have hsplit_main :
      (List.range P).filterMap (fun j ↦ runTripletOutput a (j + P - 1)) =
        (runTripletOutput a (P - 1)).toList ++
          (List.range P').filterMap (runTripletOutput a) := by
    rw [hP', list_range_succ_eq_cons, List.filterMap_cons]
    have htail_eq :
        ((List.range P').map (· + 1)).filterMap (fun j ↦ runTripletOutput a (j + (P' + 1) - 1)) =
          (List.range P').filterMap (runTripletOutput a) := by
      rw [List.filterMap_map]
      refine List.filterMap_congr fun x _ ↦ ?_
      simp only [Function.comp_def, runTripletOutput_eq]
      have h0 : x + 1 + (P' + 1) - 1 = x + P := by omega
      have h1 : x + 1 + (P' + 1) - 1 + 1 = (x + 1) + P := by omega
      have h2 : x + 1 + (P' + 1) - 1 + 2 = (x + 2) + P := by omega
      rw [h2, h1, h0, hper, hper, hper]
    rw [htail_eq, zero_add]
    cases runTripletOutput a (P' + 1 - 1) <;> simp
  have hsplit_unshifted :
      runTripletValidList a P =
        (List.range P').filterMap (runTripletOutput a) ++
          (runTripletOutput a (P - 1)).toList := by
    simp only [runTripletValidList_eq]
    rw [hP', List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    have hpeq : P' = P - 1 := by omega
    rw [hpeq]
    cases hopt : runTripletOutput a (P - 1) <;> simp [hopt]
  have hhead_some : ∃ b, runTripletOutput a (P - 1) = some b := by
    have h0eq : runTripletOutput a (0 + P - 1) = some (runs[0]'(by omega)).outputBit := by
      have hfirst : ((List.range P).filterMap (fun j ↦ runTripletOutput a (j + P - 1)))[0]? =
          some (runs[0]'(by omega)).outputBit := by
        rw [hmain]; simp [show 0 < runs.length by omega]
      rw [hsplit_main] at hfirst
      cases hopt : runTripletOutput a (P - 1) with
      | none =>
        -- Actually run 0 has `a (P - 1) ≠ a 0`, so `runTripletOutput a (P - 1)` is `some`!
        exfalso
        have hlast_idx : runStart runs (runs.length - 1) +
            ((runs[runs.length - 1]'(by omega)).len - 1) = P - 1 := by
          have h1 := runStart_succ runs (runs.length - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ runs.length), runStart_length] at h1
          have hlpos := (runs[runs.length - 1]'(by omega)).len_pos
          omega
        have haP1 : a (P - 1) = (runs[runs.length - 1]'(by omega)).val := by
          rw [← hlast_idx]
          exact cyclicRunStream_at_run h (runs.length - 1) (by omega)
            ((runs[runs.length - 1]'(by omega)).len - 1)
            (Nat.sub_lt (runs[runs.length - 1]'(by omega)).len_pos Nat.one_pos)
        have ha0 : a (P - 1 + 1) = (runs[0]'(by omega)).val := by
          rw [Nat.sub_add_cancel hP]
          have : a P = a (0 + P) := by simp
          rw [this, hper]
          simpa [runStart_zero] using
            cyclicRunStream_at_run h 0 (by omega) 0 (runs[0]'(by omega)).len_pos
        simp only [runTripletOutput_eq, runTripletStep_eq, haP1, ha0] at hopt
        have hne_w := hwrap (by omega)
        cases hv1 : (runs[runs.length - 1]'(by omega)).val <;>
          cases hv2 : (runs[0]'(by omega)).val <;> simp_all
      | some b =>
        rw [hopt] at hfirst
        simp only [Option.toList_some, List.cons_append, List.getElem?_cons_zero,
          Option.some.injEq] at hfirst
        subst hfirst
        simpa [zero_add] using hopt
    exact ⟨_, by simpa [zero_add] using h0eq⟩
  rcases hhead_some with ⟨b, hb⟩
  rw [hsplit_main, hb, Option.toList_some] at hmain
  rw [hsplit_unshifted, hb, Option.toList_some, ← hmain]
  simp [List.rotate_cons_succ]

/-! ### Exact equivalence of `sLFSR-Re` and `eLFSR-Re` for `n ≥ 3` (`main.tex:458–459`) -/

/-- **Equivalence of `sLFSR-Re` and `eLFSR-Re`** (`main.tex:458–459`): for any maximal-length
`n`-bit LFSR with `n ≥ 3`, inserting the all-zero state into `sLFSR` to form `eLFSR` only adds one
discarded `(0, 0, 0) ↦ Λ` step, so `sLFSR-Re` and `eLFSR-Re` emit the **exact same** valid output
bit stream over one full period. -/
theorem IsMaximalLFSR.sLFSR_run_validBits_eq_eLFSR_run_validBits {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) (hn3 : 3 ≤ n) :
    let hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
    runTripletValidList (sLFSRStream taps lastFlipFlopState hn) (2 ^ n - 1) =
      runTripletValidList (eLFSRStream taps lastFlipFlopState hn) (2 ^ n) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  have ht0 : taps ⟨0, hn⟩ = true := hmax.taps_zero_eq_true
  have hl_ne : lastFlipFlopState (n := n) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this
  set sa := sLFSRStream taps lastFlipFlopState hn
  set ea := eLFSRStream taps lastFlipFlopState hn
  have h2n : 4 ≤ 2 ^ n := by
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn3
    omega
  have hsa0 : sa 0 = true := by simp [sa, sLFSRStream_eq]
  have hsa1 : sa 1 = false := by
    simp only [sa, sLFSRStream_eq, Function.iterate_one, sLFSRStep_lastFlipFlopState hn ht0]
    exact firstFlipFlopState_of_ne_last (by dsimp only; omega)
  have hsa2 : sa 2 = false := by
    have hwin := sLFSRStream_window taps lastFlipFlopState hn 1 ⟨1, by omega⟩
    rw [Function.iterate_one, sLFSRStep_lastFlipFlopState hn ht0,
      firstFlipFlopState_of_ne_last (by dsimp only; omega)] at hwin
    exact hwin
  have hea_eq : ∀ t ≤ 2 ^ n,
      ea t = if t = 0 then true else if t = 1 then false else sa (t - 1) := by
    intro t ht
    simp only [ea, eLFSRStream_eq, hmax.eLFSR_iterate_lastFlipFlop t ht]
    split_ifs with h0 h1
    · exact lastFlipFlopState_zero hn
    · rfl
    · rfl
  have hea_per := hmax.eLFSR_stream_periodic lastFlipFlopState
  have hsa_per := hmax.stream_periodic hl_ne
  have hea0 : ea 0 = true := by simpa using hea_eq 0 (by omega)
  have hea1 : ea 1 = false := by simpa using hea_eq 1 (by omega)
  have hea2 : ea 2 = false := by simpa [hsa1] using hea_eq 2 (by omega)
  have hea3 : ea 3 = false := by
    have := hea_eq 3 (by omega)
    simpa [hsa2] using this
  -- Compare `List.range (2^n - 1)` vs `List.range (2^n)` by peeling indices `0` and `0, 1`.
  have hrange_s : List.range (2 ^ n - 1) = 0 :: (List.range (2 ^ n - 2)).map (· + 1) := by
    have h1 : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
    rw [h1, list_range_succ_eq_cons]
  have hrange_e : List.range (2 ^ n) = 0 :: 1 :: (List.range (2 ^ n - 2)).map (· + 2) := by
    have h1 : 2 ^ n = (2 ^ n - 2) + 1 + 1 := by omega
    rw [h1, list_range_succ_eq_cons, list_range_succ_eq_cons, List.map_cons, List.map_map]
    simp [Function.comp_def]
  simp only [runTripletValidList_eq]
  rw [hrange_s, hrange_e, List.filterMap_cons, List.filterMap_cons, List.filterMap_cons]
  have hs_head : runTripletOutput sa 0 = some false := by
    simp [runTripletOutput_eq, runTripletStep_eq, hsa0, hsa1, hsa2]
  have he_head0 : runTripletOutput ea 0 = some false := by
    simp [runTripletOutput_eq, runTripletStep_eq, hea0, hea1, hea2]
  have he_head1 : runTripletOutput ea 1 = none := by
    simp [runTripletOutput_eq, hea1, hea2]
  rw [hs_head, he_head0, he_head1]
  dsimp only
  congr 1
  rw [List.filterMap_map, List.filterMap_map]
  refine List.filterMap_congr fun x hx ↦ ?_
  rw [List.mem_range] at hx
  simp only [Function.comp_def, runTripletOutput_eq]
  have hb0 : ea (x + 2) = sa (x + 1) := by
    have := hea_eq (x + 2) (by omega)
    simpa using this
  have hb1 : ea (x + 2 + 1) = sa (x + 1 + 1) := by
    by_cases hlast : x + 3 ≤ 2 ^ n
    · have := hea_eq (x + 3) hlast
      simpa using this
    · have hxeq : x + 3 = 2 ^ n + 1 := by omega
      have h1 : ea (x + 2 + 1) = ea (1 + 2 ^ n) := by congr 1; omega
      have h2 : sa (x + 1 + 1) = sa (1 + (2 ^ n - 1)) := by congr 1; omega
      rw [h1, h2]
      exact (hea_per 1).trans (hea1.trans (hsa1.symm.trans (hsa_per 1).symm))
  have hb2 : ea (x + 2 + 2) = sa (x + 1 + 2) := by
    by_cases hlast : x + 4 ≤ 2 ^ n
    · have := hea_eq (x + 4) hlast
      simpa using this
    · by_cases hcase : x + 4 = 2 ^ n + 1
      · have h1 : ea (x + 2 + 2) = ea (1 + 2 ^ n) := by congr 1; omega
        have h2 : sa (x + 1 + 2) = sa (1 + (2 ^ n - 1)) := by congr 1; omega
        rw [h1, h2]
        exact (hea_per 1).trans (hea1.trans (hsa1.symm.trans (hsa_per 1).symm))
      · have hxeq : x + 4 = 2 ^ n + 2 := by omega
        have h1 : ea (x + 2 + 2) = ea (2 + 2 ^ n) := by congr 1; omega
        have h2 : sa (x + 1 + 2) = sa (2 + (2 ^ n - 1)) := by congr 1; omega
        rw [h1, h2]
        exact (hea_per 2).trans (hea2.trans (hsa2.symm.trans (hsa_per 2).symm))
  change runTripletStep (sa (x + 1)) (sa (x + 1 + 1)) (sa (x + 1 + 2)) =
    runTripletStep (ea (x + 2)) (ea (x + 2 + 1)) (ea (x + 2 + 2))
  rw [hb0, hb1, hb2]

/-- Sharpness of `n ≥ 3` in `sLFSR_run_validBits_eq_eLFSR_run_validBits`: for the maximal 2-bit
LFSR (`X^2 + X + 1`), `sLFSR2-Re` emits `[true, true]` while `eLFSR2-Re` emits `[false, true]`. -/
theorem sLFSR2_run_ne_eLFSR2_run :
    let taps2 : BitString 2 := fun _ ↦ true
    IsMaximalLFSR taps2 ∧
      runTripletValidList (sLFSRStream taps2 lastFlipFlopState (by omega)) 3 = [true, true] ∧
      runTripletValidList (eLFSRStream taps2 lastFlipFlopState (by omega)) 4 = [false, true] := by
  let taps2 : BitString 2 := fun _ ↦ true
  have hmax2 : IsMaximalLFSR taps2 := by
    rw [isMaximalLFSR_iff]
    refine ⟨by omega, ?_⟩
    intro s hs
    have hcyc : ∀ v : BitString 2, v ≠ 0 →
        (sLFSRStep taps2)^[3] v = v ∧
          (∀ t₁ < 3, ∀ t₂ < 3, (sLFSRStep taps2)^[t₁] v = (sLFSRStep taps2)^[t₂] v → t₁ = t₂) := by
      decide
    exact ⟨(hcyc s hs).1, fun a ha b hb hEq ↦ (hcyc s hs).2 a ha b hb hEq⟩
  refine ⟨hmax2, by decide, by decide⟩

/-! ### General `n`-bit counts, balance, and efficiency for `sLFSR-Re` and `eLFSR-Re` -/

/-- Exact counts and zero/one balance of `sLFSR-Re` over one period (`2 ^ n - 1` clock steps and
three-state symbols) for any maximal-length `n`-bit `sLFSR` with `n ≥ 3` (`main.tex:456–458`,
`545–565`, Table 5). -/
theorem IsMaximalLFSR.sLFSR_run_counts {n : ℕ} {taps : BitString n} (hmax : IsMaximalLFSR taps)
    {s : BitString n} (hs : s ≠ 0) (hn3 : 3 ≤ n) :
    let a := sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    let out := runTripletValidList a (2 ^ n - 1)
    out.length = 2 ^ (n - 1) ∧ out.count false = 2 ^ (n - 2) ∧ out.count true = 2 ^ (n - 2) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  set a := sLFSRStream taps s hn
  have hcop : Nat.Coprime (2 ^ n - 1) 1 := Nat.coprime_one_right _
  have hflat : runTripletValidList a (2 ^ n - 1) =
      (List.range (2 ^ n - 1)).flatMap (fun j ↦ (runTripletOutput a j).toList) :=
    list_filterMap_eq_flatMap_toList _ _
  have hlen : (runTripletValidList a (2 ^ n - 1)).length = 2 ^ (n - 1) := by
    rw [hflat, list_range_flatMap_length]
    have hsum := hmax.sum_stride_sLFSR_eq hs hn3 hcop
      (f := fun w : BitString 3 ↦ (runTripletStep (w 0) (w 1) (w 2)).toList.length) rfl
    have htab : ∑ w : BitString 3, (runTripletStep (w 0) (w 1) (w 2)).toList.length = 4 := by
      decide
    have hpow : 2 ^ (n - 3) * 4 = 2 ^ (n - 1) := by
      have : 2 ^ (n - 3) * 2 ^ 2 = 2 ^ (n - 1) := by rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
      simpa using this
    simpa [runTripletOutput_eq, htab, hpow] using hsum
  have hzeros : (runTripletValidList a (2 ^ n - 1)).count false = 2 ^ (n - 2) := by
    rw [hflat, list_range_flatMap_count]
    have hsum := hmax.sum_stride_sLFSR_eq hs hn3 hcop
      (f := fun w : BitString 3 ↦ (runTripletStep (w 0) (w 1) (w 2)).toList.count false) rfl
    have htab : ∑ w : BitString 3, (runTripletStep (w 0) (w 1) (w 2)).toList.count false = 2 := by
      decide
    have hpow : 2 ^ (n - 3) * 2 = 2 ^ (n - 2) := by
      rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
    simpa [runTripletOutput_eq, htab, hpow] using hsum
  have hones : (runTripletValidList a (2 ^ n - 1)).count true = 2 ^ (n - 2) := by
    rw [hflat, list_range_flatMap_count]
    have hsum := hmax.sum_stride_sLFSR_eq hs hn3 hcop
      (f := fun w : BitString 3 ↦ (runTripletStep (w 0) (w 1) (w 2)).toList.count true) rfl
    have htab : ∑ w : BitString 3, (runTripletStep (w 0) (w 1) (w 2)).toList.count true = 2 := by
      decide
    have hpow : 2 ^ (n - 3) * 2 = 2 ^ (n - 2) := by
      rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
    simpa [runTripletOutput_eq, htab, hpow] using hsum
  exact ⟨hlen, hzeros, hones⟩

/-- Exact counts and zero/one balance of `eLFSR-Re` over one period (`2 ^ n` clock steps) for any
maximal-length `n`-bit `eLFSR` with `n ≥ 3` (`main.tex:457–458`, `546`). -/
theorem IsMaximalLFSR.eLFSR_run_counts {n : ℕ} {taps : BitString n} (hmax : IsMaximalLFSR taps)
    (s : BitString n) (hn3 : 3 ≤ n) :
    let a := eLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    let out := runTripletValidList a (2 ^ n)
    out.length = 2 ^ (n - 1) ∧ out.count false = 2 ^ (n - 2) ∧ out.count true = 2 ^ (n - 2) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  set a := eLFSRStream taps s hn
  have hcop : Nat.Coprime (2 ^ n) 1 := Nat.coprime_one_right _
  have hflat : runTripletValidList a (2 ^ n) =
      (List.range (2 ^ n)).flatMap (fun j ↦ (runTripletOutput a j).toList) :=
    list_filterMap_eq_flatMap_toList _ _
  have hlen : (runTripletValidList a (2 ^ n)).length = 2 ^ (n - 1) := by
    rw [hflat, list_range_flatMap_length]
    have hsum := hmax.sum_stride_eLFSR_eq s hn3 hcop
      (fun w : BitString 3 ↦ (runTripletStep (w 0) (w 1) (w 2)).toList.length)
    have htab : ∑ w : BitString 3, (runTripletStep (w 0) (w 1) (w 2)).toList.length = 4 := by
      decide
    have hpow : 2 ^ (n - 3) * 4 = 2 ^ (n - 1) := by
      have : 2 ^ (n - 3) * 2 ^ 2 = 2 ^ (n - 1) := by rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
      simpa using this
    simpa [runTripletOutput_eq, htab, hpow] using hsum
  have hzeros : (runTripletValidList a (2 ^ n)).count false = 2 ^ (n - 2) := by
    rw [hflat, list_range_flatMap_count]
    have hsum := hmax.sum_stride_eLFSR_eq s hn3 hcop
      (fun w : BitString 3 ↦ (runTripletStep (w 0) (w 1) (w 2)).toList.count false)
    have htab : ∑ w : BitString 3, (runTripletStep (w 0) (w 1) (w 2)).toList.count false = 2 := by
      decide
    have hpow : 2 ^ (n - 3) * 2 = 2 ^ (n - 2) := by
      rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
    simpa [runTripletOutput_eq, htab, hpow] using hsum
  have hones : (runTripletValidList a (2 ^ n)).count true = 2 ^ (n - 2) := by
    rw [hflat, list_range_flatMap_count]
    have hsum := hmax.sum_stride_eLFSR_eq s hn3 hcop
      (fun w : BitString 3 ↦ (runTripletStep (w 0) (w 1) (w 2)).toList.count true)
    have htab : ∑ w : BitString 3, (runTripletStep (w 0) (w 1) (w 2)).toList.count true = 2 := by
      decide
    have hpow : 2 ^ (n - 3) * 2 = 2 ^ (n - 2) := by
      rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
    simpa [runTripletOutput_eq, htab, hpow] using hsum
  exact ⟨hlen, hzeros, hones⟩

/-- Exact efficiency of `sLFSR-Re` (`n ≥ 3`): `2 ^ (n - 1) / (2 ^ n - 1)`, yielding `32768 / 65535`
at `n = 16` (Table 5) and converging to `1 / 2` as `n → ∞`. -/
theorem IsMaximalLFSR.sLFSR_run_efficiency {n : ℕ} {taps : BitString n} (hmax : IsMaximalLFSR taps)
    {s : BitString n} (hs : s ≠ 0) (hn3 : 3 ≤ n) :
    let a := sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    ((runTripletValidList a (2 ^ n - 1)).length : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ) =
      ((2 ^ (n - 1) : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ) := by
  have hlen := (hmax.sLFSR_run_counts hs hn3).1
  dsimp only at hlen ⊢
  rw [hlen]

/-- Exact efficiency of `eLFSR-Re` is `1 / 2` for *every* `n ≥ 3` (`main.tex:457–458`, `546`). -/
theorem IsMaximalLFSR.eLFSR_run_efficiency {n : ℕ} {taps : BitString n} (hmax : IsMaximalLFSR taps)
    (s : BitString n) (hn3 : 3 ≤ n) :
    let a := eLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    ((runTripletValidList a (2 ^ n)).length : ℝ) / ((2 ^ n : ℕ) : ℝ) = 1 / 2 := by
  have hlen := (hmax.eLFSR_run_counts s hn3).1
  dsimp only at hlen ⊢
  rw [hlen]
  have hpow : (2 ^ n : ℕ) = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  rw [hpow]
  push_cast
  have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  field_simp [hne]

/-- As `n → ∞`, the efficiency of `sLFSR-Re` converges to `1 / 2` (`main.tex:545–546`). -/
theorem tendsto_run_efficiency :
    Tendsto (fun n : ℕ ↦ ((2 ^ (n - 1) : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_const_mul_two_pow_div_two_pow_sub_one 1 1
  have hval : (1 : ℝ) / (2 : ℝ) ^ 1 = 1 / 2 := by norm_num
  simpa only [one_mul, hval] using h

/-! ### Exact LFSR run-length / waiting-time distribution (`main.tex:731–734`) -/

/-- Predicate asserting that a maximal run of bit `v` of exact length `l` begins at index `t + 1`
(bracketed by `!v` at `t` and at `t + 1 + l`). -/
@[expose] def isMaximalRunAt (a : ℕ → Bool) (v : Bool) (l t : ℕ) : Prop :=
  a t = !v ∧ (∀ j : Fin l, a (t + 1 + j.val) = v) ∧ a (t + 1 + l) = !v

/-- Decidability of `isMaximalRunAt`. -/
instance instDecidableIsMaximalRunAt (a : ℕ → Bool) (v : Bool) (l t : ℕ) :
    Decidable (isMaximalRunAt a v l t) := by
  unfold isMaximalRunAt
  infer_instance

/-- **Exact exponential run-length distribution of a maximal-length `sLFSR`** (`main.tex:731–734`):
for every bit value `v ∈ {0, 1}` and every length `1 ≤ l ≤ n - 2`, there are exactly
`2 ^ (n - l - 2)` maximal runs of `v` of length `l` per period (giving `2 ^ (n - l - 1) =
2 ^ (n - 1) · 2 ^ (-l)` total runs of length `l`, exact `0.5 ^ l` exponential decay). -/
theorem IsMaximalLFSR.count_runs_of_le_sub_two {n l : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (v : Bool)
    (hl1 : 1 ≤ l) (hln : l + 2 ≤ n) :
    let a := sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    (Finset.univ.filter fun t : Fin (2 ^ n - 1) ↦ isMaximalRunAt a v l t.val).card =
      2 ^ (n - (l + 2)) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  set a := sLFSRStream taps s hn
  let w : BitString (l + 2) := fun j ↦
    if j.val = 0 ∨ j.val = l + 1 then !v else v
  have hw_ne : w ≠ 0 := by
    intro h0
    cases v
    · have := congrFun h0 ⟨0, by omega⟩
      simp [w] at this
    · have := congrFun h0 ⟨1, by omega⟩
      have hne : ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = l + 1) := by omega
      simp only [w, hne, ↓reduceIte] at this
      exact Bool.noConfusion this
  have hiff : ∀ t : Fin (2 ^ n - 1),
      isMaximalRunAt a v l t.val ↔ (fun j : Fin (l + 2) ↦ a (t.val + j.val)) = w := by
    intro t
    constructor
    · rintro ⟨hstart, hmid, hend⟩
      funext j
      have hj := j.isLt
      by_cases hj0 : j.val = 0
      · simp only [w, hj0, true_or, ↓reduceIte, add_zero]
        exact hstart
      · by_cases hjl : j.val = l + 1
        · simp only [w, hjl, or_true, ↓reduceIte]
          have hidx : t.val + (l + 1) = t.val + 1 + l := by omega
          rw [hidx]; exact hend
        · simp only [w, hj0, hjl, or_self, ↓reduceIte]
          have h := hmid ⟨j.val - 1, by omega⟩
          have hidx : t.val + 1 + (j.val - 1) = t.val + j.val := by omega
          rwa [hidx] at h
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [w] using congrFun h ⟨0, by omega⟩
      · intro j
        have hjlt := j.isLt
        have h1 := congrFun h ⟨j.val + 1, by omega⟩
        have hne : ¬ (j.val + 1 = 0 ∨ j.val + 1 = l + 1) := by omega
        simp only [w, hne, ↓reduceIte] at h1
        have hidx : t.val + 1 + j.val = t.val + (j.val + 1) := by omega
        rw [hidx]
        exact h1
      · have h1 := congrFun h ⟨l + 1, by omega⟩
        have hidx : t.val + 1 + l = t.val + (l + 1) := by omega
        rw [hidx]
        simpa [w] using h1
  have hfilt :
      (Finset.univ.filter fun t : Fin (2 ^ n - 1) ↦ isMaximalRunAt a v l t.val) =
        Finset.univ.filter fun t : Fin (2 ^ n - 1) ↦
          (fun j : Fin (l + 2) ↦ a (t.val + j.val)) = w := by
    ext t
    simp [hiff]
  dsimp only
  rw [hfilt]
  exact hmax.count_kTuple_ne_zero hs hln hw_ne

/-- A maximal-length `n`-bit `sLFSR` (`n ≥ 2`) contains a maximal run of `1`s of exact length `n`
(`main.tex:731–733`, reaching length `16` for `sLFSR16`). -/
theorem IsMaximalLFSR.exists_one_run_of_length_n {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (hn2 : 2 ≤ n) :
    let a := sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    ∃ t : ℕ, isMaximalRunAt a true n t := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  set a := sLFSRStream taps s hn
  let allOnes : BitString n := fun _ ↦ true
  have hall_ne : allOnes ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [allOnes] at this
  have hper_s := hmax.stream_periodic hs
  have h2n : 3 ≤ 2 ^ n - 1 := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn2
    omega
  -- The state `allOnes` is visited at some index `t0 ∈ Fin (2^n - 1)`.
  obtain ⟨t0, ht0⟩ := (hmax.orbitEquiv hs).surjective ⟨allOnes, hall_ne⟩
  have ht0_val : (sLFSRStep taps)^[t0.val] s = allOnes := by
    rw [← hmax.orbitEquiv_apply hs t0, ht0]
  have hmid : ∀ j < n, a (t0.val + j) = true := by
    intro j hj
    have hw := sLFSRStream_window taps s hn t0.val ⟨j, hj⟩
    rw [ht0_val] at hw
    simpa [a, allOnes] using hw
  -- `a (t0 + n)` must be `false`, else `allOnes` is a fixed point (contradicting period `≥ 3`).
  have hstep_ne : sLFSRStep taps allOnes ≠ allOnes := by
    intro hfix
    have h01 := ((isMaximalLFSR_iff.mp hmax).2 allOnes hall_ne).2
      (by omega : 0 < 2 ^ n - 1) (by omega : 1 < 2 ^ n - 1) (by simpa using hfix.symm)
    omega
  have ha_after : a (t0.val + n) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    apply hstep_ne
    funext i
    have hi := i.isLt
    by_cases hlt : i.val + 1 < n
    · rw [sLFSRStep_apply_lt taps allOnes i hlt]
    · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq, sLFSRStep_apply_last taps allOnes hn]
      have hrec := sLFSRStream_recurrence taps s hn t0.val
      rw [ht0_val] at hrec
      simpa [allOnes, a, htrue] using hrec.symm
  -- Similarly, the predecessor of `allOnes` cannot be `allOnes`, so bit `t0 + (2^n - 2)` is `0`.
  set tPrev := t0.val + (2 ^ n - 2)
  have htPrev_next : tPrev + 1 = t0.val + (2 ^ n - 1) := by omega
  have ha_before : a tPrev = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    have hprev_eq : (sLFSRStep taps)^[tPrev] s = allOnes := by
      funext i
      have hi := i.isLt
      rw [← sLFSRStream_window taps s hn tPrev i]
      by_cases hi0 : i.val = 0
      · simpa [hi0, a, allOnes] using htrue
      · have hidx : tPrev + i.val = (t0.val + (i.val - 1)) + (2 ^ n - 1) := by omega
        rw [hidx, hper_s]
        exact hmid (i.val - 1) (by omega)
    have hnext_eq : sLFSRStep taps allOnes = allOnes := by
      have hsucc : tPrev.succ = t0.val + (2 ^ n - 1) := by omega
      calc
        sLFSRStep taps allOnes = sLFSRStep taps ((sLFSRStep taps)^[tPrev] s) := by rw [hprev_eq]
        _ = (sLFSRStep taps)^[tPrev.succ] s := (Function.iterate_succ_apply' _ _ _).symm
        _ = (sLFSRStep taps)^[t0.val + (2 ^ n - 1)] s := by rw [hsucc]
        _ = (sLFSRStep taps)^[t0.val] ((sLFSRStep taps)^[2 ^ n - 1] s) :=
          Function.iterate_add_apply _ _ _ _
        _ = allOnes := by rw [((isMaximalLFSR_iff.mp hmax).2 s hs).1, ht0_val]
    exact hstep_ne hnext_eq
  refine ⟨tPrev, ha_before, ?_, ?_⟩
  · intro j
    have hidx : tPrev + 1 + j.val = (t0.val + j.val) + (2 ^ n - 1) := by omega
    rw [hidx]
    exact (hper_s (t0.val + j.val)).trans (hmid j.val j.isLt)
  · have hidx : tPrev + 1 + n = (t0.val + n) + (2 ^ n - 1) := by omega
    rw [hidx]
    exact (hper_s (t0.val + n)).trans ha_after

/-- **Maximum run length bound** (`main.tex:731–733`): in a maximal-length `n`-bit `sLFSR`
(`n ≥ 2`), no `n + 1` consecutive primary stream bits can be equal, so every run (and hence every
waiting time between consecutive valid output bits of `sLFSR-Re`) has length `≤ n` (`16` for
`sLFSR16-Re`). -/
theorem IsMaximalLFSR.no_run_longer_than_n {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (hn2 : 2 ≤ n)
    (v : Bool) (t : ℕ) :
    ¬ ∀ j < n + 1, sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1 (t + j) = v := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  intro hall
  have hst0 : (sLFSRStep taps)^[t] s = fun _ ↦ v := by
    funext i
    rw [← sLFSRStream_window taps s hn t i]
    exact hall i.val (Nat.lt_succ_of_lt i.isLt)
  have hst1 : (sLFSRStep taps)^[t + 1] s = fun _ ↦ v := by
    funext i
    rw [← sLFSRStream_window taps s hn (t + 1) i]
    have hidx : t + 1 + i.val = t + (i.val + 1) := by omega
    rw [hidx]
    exact hall (i.val + 1) (Nat.succ_lt_succ i.isLt)
  cases v
  · exact hmax.iterate_ne_zero hs t hst0
  · have hfix : sLFSRStep taps (fun _ ↦ true) = fun _ ↦ true := by
      calc
        sLFSRStep taps (fun _ ↦ true) = sLFSRStep taps ((sLFSRStep taps)^[t] s) := by rw [hst0]
        _ = (sLFSRStep taps)^[t + 1] s := (Function.iterate_succ_apply' _ _ _).symm
        _ = fun _ ↦ true := hst1
    have hall_ne : (fun _ : Fin n ↦ true) ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hn⟩
      simp at this
    have h2n : 3 ≤ 2 ^ n - 1 := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn2
      omega
    have h01 := ((isMaximalLFSR_iff.mp hmax).2 _ hall_ne).2
      (by omega : 0 < 2 ^ n - 1) (by omega : 1 < 2 ^ n - 1) (by simpa using hfix.symm)
    omega

end Papers.arxiv_2404_12011
