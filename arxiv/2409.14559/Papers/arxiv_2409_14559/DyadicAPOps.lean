module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.DyadicAPBuf
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Dyadic AP Buffer Operations: Range Merge & Output Compaction (`arXiv:2409.14559`)

This module implements the `O(log n)`-time whole-AP merge (`mergeAPIntoAPBufProg`) and output
compaction (`packAPBufProg`) operations on the dyadic arithmetic-progression buffer from
`DyadicAPBuf`, producing the Word RAM representation `aps.length :: encodeArithProgs aps` with
`RepresentsSet (coverLengths T) aps` and `aps.length ≤ Nat.log 2 n + 1`.

## Main definitions

* `Papers.arxiv_2409_14559.mergeAPStep`, `mergeAPIntoAPBufProg`: merges a canonical arithmetic
  progression `(start, stp, count)` across all `slots` dyadic buckets in `O(slots)` time.
* `Papers.arxiv_2409_14559.countAPSlotsStep`, `copyAPSlotsStep`, `packAPBufProg`: compacts
  non-empty slots of `apBuf` into an allocated `[aps.length] ++ encodeArithProgs aps` buffer.
* `Papers.arxiv_2409_14559.extractAPs`: pure list of non-empty `ArithProg`s in `apBuf`.

## Main results

* `Papers.arxiv_2409_14559.mergeAPIntoAPBufProg_spec`, `realizes_mergeAPIntoAPBufProg`:
  correctness, `APBufInv` preservation, and `O(slots)` complexity.
* `Papers.arxiv_2409_14559.extractAPs_represents`: under `APBufInv`, `extractAPs` satisfies
  `RepresentsSet (coverLengths T)` with `≤ slots` progressions.
* `Papers.arxiv_2409_14559.packAPBufProg_spec`, `realizes_packAPBufProg`: correctness and
  `O(slots)` compaction into `[aps.length] ++ encodeArithProgs aps`.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory

/-! ## Merging an Entire AP into `apBuf` (`mergeAPIntoAPBufProg`) -/

/-- One bucket step of `mergeAPIntoAPBufProg`: intersects `{start + i * stp | i < count}` with
`[pow2, 2 * pow2)` and merges the resulting sub-AP into slot `k`. -/
@[expose] def mergeAPStep
    (p : (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ))) : Memory.Prog (ℕ × ℕ) :=
  let (((apBuf, _slots), ((start, stp), count)), (k, pow2)) := p
  if count = 0 then
    pure (k + 1, 2 * pow2)
  else if count = 1 then
    if pow2 ≤ start then
      if start < 2 * pow2 then do
        mergeSlotAPProg ((apBuf, k), ((start, 0), 1))
        pure (k + 1, 2 * pow2)
      else pure (k + 1, 2 * pow2)
    else pure (k + 1, 2 * pow2)
  else
    let endVal := start + (count - 1) * stp
    if endVal < pow2 then
      pure (k + 1, 2 * pow2)
    else if 2 * pow2 ≤ start then
      pure (k + 1, 2 * pow2)
    else
      let iLo := if start < pow2 then (pow2 - start + stp - 1) / stp else 0
      let iHiRaw := (2 * pow2 - 1 - start) / stp
      let iHi := min (count - 1) iHiRaw
      if iLo ≤ iHi then
        let subStart := start + iLo * stp
        let subCnt := iHi - iLo + 1
        let subStep := if 2 ≤ subCnt then stp else 0
        do
          mergeSlotAPProg ((apBuf, k), ((subStart, subStep), subCnt))
          pure (k + 1, 2 * pow2)
      else
        pure (k + 1, 2 * pow2)

/-- Merges a canonical arithmetic progression `(start, stp, count)` into `apBuf` across all
`slots` dyadic buckets in `O(slots)` Word RAM time. -/
@[expose] def mergeAPIntoAPBufProg (d : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) : Memory.Prog Unit := do
  let _ ← iterate mergeAPStep d d.1.2 (0, 1)
  pure ()

private theorem subAP_in_dyadic_eq {start stp count pow2 : ℕ}
    (hc2 : 2 ≤ count) (hstp : 0 < stp) (_hpow : 1 ≤ pow2)
    (_h1 : pow2 ≤ start + (count - 1) * stp) (h2 : start < 2 * pow2) :
    let iLo := if start < pow2 then (pow2 - start + stp - 1) / stp else 0
    let iHi := min (count - 1) ((2 * pow2 - 1 - start) / stp)
    let sub : ArithProg :=
      if iLo ≤ iHi then
        ⟨start + iLo * stp, if 2 ≤ iHi - iLo + 1 then stp else 0, iHi - iLo + 1⟩
      else ⟨0, 0, 0⟩
    sub.toFinset = (ArithProg.mk start stp count).toFinset.filter
      (fun ℓ ↦ pow2 ≤ ℓ ∧ ℓ < 2 * pow2) ∧
    IsCanonicalAP sub ∧
    sub.count ≤ count := by
  dsimp only
  set iLo := if start < pow2 then (pow2 - start + stp - 1) / stp else 0
  set iHi := min (count - 1) ((2 * pow2 - 1 - start) / stp)
  have hi_iff : ∀ i < count,
      (pow2 ≤ start + i * stp ∧ start + i * stp < 2 * pow2) ↔ iLo ≤ i ∧ i ≤ iHi := by
    intro i hi
    have hlo_iff : pow2 ≤ start + i * stp ↔ iLo ≤ i := by
      by_cases hsp : start < pow2
      · simp only [iLo, hsp, ↓reduceIte]
        constructor
        · intro hge
          have h1' : pow2 - start ≤ i * stp := by omega
          have h2' : pow2 - start + stp - 1 < (i + 1) * stp := by
            rw [Nat.add_one_mul]; omega
          have h3' : (pow2 - start + stp - 1) / stp < i + 1 :=
            (Nat.div_lt_iff_lt_mul hstp).mpr h2'
          omega
        · intro hle
          have h1' : pow2 - start ≤ (pow2 - start + stp - 1) / stp * stp := by
            have hmod := Nat.div_add_mod (pow2 - start + stp - 1) stp
            have hmlt := Nat.mod_lt (pow2 - start + stp - 1) hstp
            rw [Nat.mul_comm] at hmod; omega
          have h2' : (pow2 - start + stp - 1) / stp * stp ≤ i * stp :=
            Nat.mul_le_mul_right stp hle
          omega
      · simp only [iLo, hsp, ↓reduceIte]; omega
    have hhi_iff : start + i * stp < 2 * pow2 ↔ i ≤ iHi := by
      simp only [iHi, le_min_iff]
      constructor
      · intro hlt
        refine ⟨by omega, ?_⟩
        rw [Nat.le_div_iff_mul_le hstp]
        omega
      · rintro ⟨_, hle⟩
        have h1' : i * stp ≤ 2 * pow2 - 1 - start :=
          (Nat.le_div_iff_mul_le hstp).mp hle
        omega
    rw [hlo_iff, hhi_iff]
  by_cases hle : iLo ≤ iHi
  · simp only [hle, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · ext x
      rw [Finset.mem_filter, ArithProg.mem_toFinset, ArithProg.mem_toFinset]
      dsimp only
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj_stp : j * (if 2 ≤ iHi - iLo + 1 then stp else 0) = j * stp := by
          split_ifs with h2'
          · rfl
          · have hj0 : j = 0 := by omega
            subst hj0; simp
        rw [hj_stp, Nat.add_assoc, ← Nat.add_mul]
        have hlt_c : iLo + j < count := by
          have : iHi ≤ count - 1 := Nat.min_le_left _ _
          omega
        exact ⟨⟨iLo + j, hlt_c, rfl⟩, (hi_iff (iLo + j) hlt_c).mpr ⟨by omega, by omega⟩⟩
      · rintro ⟨⟨i, hi, rfl⟩, hcond⟩
        obtain ⟨h1', h2'⟩ := (hi_iff i hi).mp hcond
        refine ⟨i - iLo, by omega, ?_⟩
        have hst : (i - iLo) * (if 2 ≤ iHi - iLo + 1 then stp else 0) = (i - iLo) * stp := by
          split_ifs with h2''
          · rfl
          · have : i - iLo = 0 := by omega
            rw [this]; simp
        rw [hst, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le h1']
    · refine ⟨fun h ↦ by dsimp only at h; omega, fun h1' ↦ ?_, fun h2' ↦ ?_⟩
      · dsimp only at h1' ⊢; simp [show ¬ 2 ≤ iHi - iLo + 1 by omega]
      · dsimp only at h2' ⊢; simp [h2', hstp]
    · have : iHi ≤ count - 1 := Nat.min_le_left _ _
      omega
  · simp only [hle, ↓reduceIte]
    refine ⟨?_, isCanonicalAP_zero, Nat.zero_le _⟩
    ext x
    simp only [ArithProg.mem_toFinset, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, _⟩; omega
    · rintro ⟨⟨i, hi, rfl⟩, hcond⟩
      obtain ⟨h1', h2'⟩ := (hi_iff i hi).mp hcond
      omega

/-- Exact specification of `mergeAPIntoAPBufProg`: preserves memory outside `[apBuf, apBuf +
3 * slots)`, maintains `APBufInv` across all `slots` buckets, and uses `≤ 5 * slots` memory ops. -/
theorem mergeAPIntoAPBufProg_spec {T : List ℕ} {w apBuf slots lo hi start stp count : ℕ}
    {s : Memory.State}
    (hlo : lo ≤ hi) (_hhi : hi < 2 ^ slots)
    (hinv : APBufInv T apBuf slots lo s.mem)
    (hap_eq : (ArithProg.mk start stp count).toFinset =
      (coverLengths T).filter (fun ℓ ↦ lo < ℓ ∧ ℓ ≤ hi))
    (hap_can : IsCanonicalAP ⟨start, stp, count⟩)
    (hfront : apBuf + 3 * slots ≤ s.frontier)
    (hfitHi : Fits w (hi + 1)) (hfitN : Fits w (T.length + 1)) :
    let d := ((apBuf, slots), ((start, stp), count))
    let s' := (Memory.spec 0).clientState s (mergeAPIntoAPBufProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mergeAPIntoAPBufProg d)) ∧
    memoryCost (mergeAPIntoAPBufProg d) s ≤ 5 * slots ∧
    s'.frontier = s.frontier ∧
    (∀ a, a < apBuf ∨ apBuf + 3 * slots ≤ a → s'.mem a = s.mem a) ∧
    APBufInv T apBuf slots hi s'.mem := by
  set D := ((apBuf, slots), ((start, stp), count))
  have hfit_start : count ≠ 0 → Fits w start := fun hc0 ↦ by
    have hm : start ∈ (ArithProg.mk start stp count).toFinset :=
      ArithProg.mem_toFinset.mpr ⟨0, by dsimp only; omega, by simp⟩
    rw [hap_eq, Finset.mem_filter] at hm
    exact hfitHi.of_le (by omega)
  have hfit_stp : Fits w stp := by
    by_cases hc2 : 2 ≤ count
    · have hm : start + stp ∈ (ArithProg.mk start stp count).toFinset :=
        ArithProg.mem_toFinset.mpr ⟨1, by dsimp only; omega, by simp⟩
      rw [hap_eq, Finset.mem_filter] at hm
      exact hfitHi.of_le (by omega)
    · have hst0 : stp = 0 := by
        rcases Nat.eq_zero_or_pos count with h0 | h1
        · exact (hap_can.1 h0).2
        · exact hap_can.2.1 (by dsimp only; omega)
      rw [hst0]; exact hfitHi.of_le (Nat.zero_le _)
  have hloop : ∀ rem k (sCur : Memory.State),
      k + rem ≤ slots →
      sCur.frontier = s.frontier →
      (∀ a, a < apBuf ∨ apBuf + 3 * slots ≤ a → sCur.mem a = s.mem a) →
      (∀ j < k,
        (readAPSlot sCur.mem apBuf j).toFinset =
          (coverLengths T).filter (fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1) ∧ ℓ ≤ hi) ∧
        IsCanonicalAP (readAPSlot sCur.mem apBuf j)) →
      (∀ j, k ≤ j → j < slots →
        (readAPSlot sCur.mem apBuf j).toFinset =
          (coverLengths T).filter (fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1) ∧ ℓ ≤ lo) ∧
        IsCanonicalAP (readAPSlot sCur.mem apBuf j)) →
      let sEnd := (Memory.spec 0).clientState sCur (iterate mergeAPStep D rem (k, 2 ^ k))
      (Memory.spec w).ValidHistory sCur
        ((Memory.spec w).clientHistory sCur (iterate mergeAPStep D rem (k, 2 ^ k))) ∧
      memoryCost (iterate mergeAPStep D rem (k, 2 ^ k)) sCur ≤ 5 * rem ∧
      sEnd.frontier = s.frontier ∧
      (∀ a, a < apBuf ∨ apBuf + 3 * slots ≤ a → sEnd.mem a = s.mem a) ∧
      (∀ j < k + rem,
        (readAPSlot sEnd.mem apBuf j).toFinset =
          (coverLengths T).filter (fun ℓ ↦ 2 ^ j ≤ ℓ ∧ ℓ < 2 ^ (j + 1) ∧ ℓ ≤ hi) ∧
        IsCanonicalAP (readAPSlot sEnd.mem apBuf j)) := by
    intro rem
    induction rem with
    | zero =>
      intro k sCur _ hfr hpres hdone _
      exact ⟨validHistory_pure w sCur _, by simp [iterate, memoryCost_pure], hfr, hpres,
        by simp only [iterate, Nat.add_zero]; exact hdone⟩
    | succ rem ih =>
      intro k sCur hkrem hfr hpres hdone htodo
      have hk : k < slots := by omega
      have hcur := htodo k le_rfl hk
      have hcur_cnt_le : (readAPSlot sCur.mem apBuf k).count ≤ T.length := by
        have hsub : (readAPSlot sCur.mem apBuf k).toFinset ⊆ coverLengths T := by
          rw [hcur.1]; exact Finset.filter_subset _ _
        have hcl_card : (coverLengths T).card ≤ T.length := by
          have hsub_r : coverLengths T ⊆ Finset.Icc 1 T.length := fun x hx ↦ by
            have := mem_coverLengths.mp hx; rw [Finset.mem_Icc]; omega
          exact (Finset.card_le_card hsub_r).trans (by simp)
        by_cases hc2 : 2 ≤ (readAPSlot sCur.mem apBuf k).count
        · have := ArithProg.card_toFinset (hcur.2.2.2 hc2)
          have hle := (Finset.card_le_card hsub).trans hcl_card
          omega
        · by_cases hT0 : T.length = 0
          · have hemp : coverLengths T = ∅ := by
              ext x; simp only [mem_coverLengths, Finset.notMem_empty, iff_false]; omega
            have h0 : (readAPSlot sCur.mem apBuf k).count = 0 := by
              by_contra hne
              have hm : (readAPSlot sCur.mem apBuf k).start ∈
                  (readAPSlot sCur.mem apBuf k).toFinset :=
                ArithProg.mem_toFinset.mpr ⟨0, by omega, by simp⟩
              have := hsub hm; rw [hemp] at this; exact Finset.notMem_empty _ this
            omega
          · omega
      have hstep_all :
          let sNext := (Memory.spec 0).clientState sCur (mergeAPStep (D, (k, 2 ^ k)))
          (Memory.spec 0).clientResult sCur (mergeAPStep (D, (k, 2 ^ k))) = (k + 1, 2 ^ (k + 1)) ∧
          (Memory.spec w).ValidHistory sCur
            ((Memory.spec w).clientHistory sCur (mergeAPStep (D, (k, 2 ^ k)))) ∧
          memoryCost (mergeAPStep (D, (k, 2 ^ k))) sCur ≤ 5 ∧
          sNext.frontier = s.frontier ∧
          (∀ a, a < apBuf + 3 * k ∨ apBuf + 3 * k + 3 ≤ a → sNext.mem a = sCur.mem a) ∧
          (readAPSlot sNext.mem apBuf k).toFinset =
            (coverLengths T).filter (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1) ∧ ℓ ≤ hi) ∧
          IsCanonicalAP (readAPSlot sNext.mem apBuf k) := by
        have hpow_succ : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hnoop : (∀ ℓ ∈ (ArithProg.mk start stp count).toFinset,
              ¬ (2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1))) →
            (readAPSlot sCur.mem apBuf k).toFinset =
              (coverLengths T).filter (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1) ∧ ℓ ≤ hi) ∧
            IsCanonicalAP (readAPSlot sCur.mem apBuf k) := by
          intro hno
          have hm := merge_canonical_ap_slice hlo hcur.1 hcur.2
            (add := ⟨0, 0, 0⟩)
            (by
              ext x
              simp only [ArithProg.mem_toFinset, Finset.mem_filter]
              constructor
              · rintro ⟨i, hi', _⟩; omega
              · rintro ⟨hc, h1, h2, h3, h4⟩
                have hx_in : x ∈ (ArithProg.mk start stp count).toFinset := by
                  rw [hap_eq, Finset.mem_filter]; exact ⟨hc, h3, h4⟩
                exact absurd ⟨h1, h2⟩ (hno x hx_in))
            isCanonicalAP_zero
          rwa [mergeCanonicalAP_right_zero _ rfl] at hm
        dsimp only
        unfold mergeAPStep; dsimp only [D]
        by_cases hc0 : count = 0
        · simp only [hc0, ↓reduceIte, StateTransitionSpec.clientResult_pure, memoryCost_pure]
          rw [StateTransitionSpec.clientState_pure]
          have hm := hnoop (fun ℓ hℓ ↦ by
            rw [ArithProg.mem_toFinset] at hℓ; obtain ⟨_, hi', _⟩ := hℓ; dsimp only at hi'; omega)
          exact ⟨by rw [hpow_succ], validHistory_pure w _ _, Nat.zero_le _, hfr, fun _ _ ↦ rfl,
            hm.1, hm.2⟩
        · by_cases hc1 : count = 1
          · simp only [hc1, Nat.one_ne_zero, ↓reduceIte]
            by_cases hs1 : 2 ^ k ≤ start
            · by_cases hs2 : start < 2 * 2 ^ k
              · simp only [hs1, hs2, ↓reduceIte, StateTransitionSpec.clientResult_bind,
                  StateTransitionSpec.clientResult_pure]
                have hsNext_eq : (Memory.spec 0).clientState sCur
                    (do mergeSlotAPProg ((apBuf, k), ((start, 0), 1))
                        pure (k + 1, 2 * 2 ^ k)) =
                    (Memory.spec 0).clientState sCur
                      (mergeSlotAPProg ((apBuf, k), ((start, 0), 1))) := by
                  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
                rw [hsNext_eq]
                have hst := mergeSlotAPProg_state_spec (apBuf := apBuf) (k := k)
                  (subStart := start) (subStep := 0) (subCnt := 1) (s := sCur)
                have hadd_eq : (ArithProg.mk start 0 1).toFinset =
                    (coverLengths T).filter
                      (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1) ∧ lo < ℓ ∧ ℓ ≤ hi) := by
                  ext x
                  have h1_eq : (ArithProg.mk start stp 1).toFinset = {start} :=
                    ArithProg.toFinset_eq_singleton_of_count_one rfl
                  have h0_eq : (ArithProg.mk start 0 1).toFinset = {start} :=
                    ArithProg.toFinset_singleton start
                  rw [h0_eq, Finset.mem_singleton, Finset.mem_filter]
                  constructor
                  · intro hx; rw [hx]
                    have hm : start ∈ (ArithProg.mk start stp count).toFinset := by
                      rw [hc1, h1_eq]; exact Finset.mem_singleton_self _
                    rw [hap_eq, Finset.mem_filter] at hm
                    exact ⟨hm.1, hs1, by omega, hm.2.1, hm.2.2⟩
                  · rintro ⟨hc, _, _, h3, h4⟩
                    have hm : x ∈ (ArithProg.mk start stp count).toFinset := by
                      rw [hap_eq, Finset.mem_filter]; exact ⟨hc, h3, h4⟩
                    rw [hc1, h1_eq, Finset.mem_singleton] at hm; exact hm
                have hadd_can : IsCanonicalAP ⟨start, 0, 1⟩ := isCanonicalAP_singleton start
                have hm := merge_canonical_ap_slice hlo hcur.1 hcur.2 hadd_eq hadd_can
                have hcur_mem_le : sCur.mem (apBuf + 3 * k + 2) ≤ T.length := hcur_cnt_le
                refine ⟨by rw [hpow_succ], ?_, ?_, hst.1.trans hfr, hst.2.1, ?_, ?_⟩
                · refine validHistory_bind_step
                    (validHistory_mergeSlotAPProg (by omega) (hfit_start hc0)
                      (hfitHi.of_le (Nat.zero_le _)) (hfitN.of_le (by omega))) ?_
                  exact validHistory_pure w _ _
                · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
                  exact memoryCost_mergeSlotAPProg_le _ _
                · rw [hst.2.2]; exact hm.1
                · rw [hst.2.2]; exact hm.2
              · simp only [hs1, hs2, ↓reduceIte, StateTransitionSpec.clientResult_pure,
                  memoryCost_pure]
                rw [StateTransitionSpec.clientState_pure]
                have hm := hnoop (fun ℓ hℓ ↦ by
                  rw [ArithProg.mem_toFinset] at hℓ; obtain ⟨i, hi', rfl⟩ := hℓ
                  dsimp only at hi' ⊢
                  have : i = 0 := by omega
                  subst this; simp; omega)
                exact ⟨by rw [hpow_succ], validHistory_pure w _ _, Nat.zero_le _, hfr,
                  fun _ _ ↦ rfl, hm.1, hm.2⟩
            · simp only [hs1, ↓reduceIte, StateTransitionSpec.clientResult_pure, memoryCost_pure]
              rw [StateTransitionSpec.clientState_pure]
              have hm := hnoop (fun ℓ hℓ ↦ by
                rw [ArithProg.mem_toFinset] at hℓ; obtain ⟨i, hi', rfl⟩ := hℓ
                dsimp only at hi' ⊢
                have : i = 0 := by omega
                subst this; simp; omega)
              exact ⟨by rw [hpow_succ], validHistory_pure w _ _, Nat.zero_le _, hfr,
                fun _ _ ↦ rfl, hm.1, hm.2⟩
          · have hc2 : 2 ≤ count := by omega
            have hstp_pos : 0 < stp := hap_can.2.2 hc2
            simp only [hc0, hc1, ↓reduceIte]
            by_cases hend : start + (count - 1) * stp < 2 ^ k
            · simp only [hend, ↓reduceIte, StateTransitionSpec.clientResult_pure, memoryCost_pure]
              rw [StateTransitionSpec.clientState_pure]
              have hm := hnoop (fun ℓ hℓ ↦ by
                rw [ArithProg.mem_toFinset] at hℓ; obtain ⟨i, hi', rfl⟩ := hℓ
                dsimp only at hi' ⊢
                have : i * stp ≤ (count - 1) * stp := Nat.mul_le_mul_right _ (by omega)
                omega)
              exact ⟨by rw [hpow_succ], validHistory_pure w _ _, Nat.zero_le _, hfr,
                fun _ _ ↦ rfl, hm.1, hm.2⟩
            · by_cases hst2 : 2 * 2 ^ k ≤ start
              · simp only [hend, hst2, ↓reduceIte, StateTransitionSpec.clientResult_pure,
                  memoryCost_pure]
                rw [StateTransitionSpec.clientState_pure]
                have hm := hnoop (fun ℓ hℓ ↦ by
                  rw [ArithProg.mem_toFinset] at hℓ; obtain ⟨i, _, rfl⟩ := hℓ; dsimp only; omega)
                exact ⟨by rw [hpow_succ], validHistory_pure w _ _, Nat.zero_le _, hfr,
                  fun _ _ ↦ rfl, hm.1, hm.2⟩
              · simp only [hend, hst2, ↓reduceIte]
                have hsub := subAP_in_dyadic_eq (start := start) hc2 hstp_pos (Nat.two_pow_pos k)
                  (by omega) (by omega)
                set iLo := if start < 2 ^ k then (2 ^ k - start + stp - 1) / stp else 0
                set iHi := min (count - 1) ((2 * 2 ^ k - 1 - start) / stp)
                by_cases hle : iLo ≤ iHi
                · simp only [hle, ↓reduceIte, StateTransitionSpec.clientResult_bind,
                    StateTransitionSpec.clientResult_pure]
                  set subStart := start + iLo * stp
                  set subCnt := iHi - iLo + 1
                  set subStep := if 2 ≤ subCnt then stp else 0
                  have hsNext_eq : (Memory.spec 0).clientState sCur
                      (do mergeSlotAPProg ((apBuf, k), ((subStart, subStep), subCnt))
                          pure (k + 1, 2 * 2 ^ k)) =
                      (Memory.spec 0).clientState sCur
                        (mergeSlotAPProg ((apBuf, k), ((subStart, subStep), subCnt))) := by
                    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
                  rw [hsNext_eq]
                  have hsub_eq : (ArithProg.mk subStart subStep subCnt).toFinset =
                      (coverLengths T).filter
                        (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1) ∧ lo < ℓ ∧ ℓ ≤ hi) := by
                    have h1' := hsub.1
                    simp only [hle, ↓reduceIte] at h1'
                    rw [h1']
                    ext x; rw [Finset.mem_filter, hap_eq, Finset.mem_filter, Finset.mem_filter]
                    rw [hpow_succ]; tauto
                  have hsub_can : IsCanonicalAP ⟨subStart, subStep, subCnt⟩ := by
                    have h2' := hsub.2.1; simpa only [hle, ↓reduceIte] using h2'
                  have hst := mergeSlotAPProg_state_spec (apBuf := apBuf) (k := k)
                    (subStart := subStart) (subStep := subStep) (subCnt := subCnt) (s := sCur)
                  have hm := merge_canonical_ap_slice hlo hcur.1 hcur.2 hsub_eq hsub_can
                  have hcnt_sum : (readAPSlot sCur.mem apBuf k).count + subCnt ≤ T.length := by
                    have hdisj_k : Disjoint (readAPSlot sCur.mem apBuf k).toFinset
                        (ArithProg.mk subStart subStep subCnt).toFinset := by
                      rw [Finset.disjoint_left, hcur.1, hsub_eq]
                      intro x hx1 hx2
                      rw [Finset.mem_filter] at hx1 hx2; omega
                    have hcard_c : (readAPSlot sCur.mem apBuf k).toFinset.card =
                        (readAPSlot sCur.mem apBuf k).count :=
                      ArithProg.card_toFinset_eq_count hcur.2.2.2
                    have hcard_s : (ArithProg.mk subStart subStep subCnt).toFinset.card =
                        subCnt :=
                      ArithProg.card_toFinset_eq_count hsub_can.2.2
                    have hunion_sub : (readAPSlot sCur.mem apBuf k).toFinset ∪
                        (ArithProg.mk subStart subStep subCnt).toFinset ⊆
                          Finset.Icc 1 T.length := by
                      intro x hx
                      rw [Finset.mem_Icc]
                      rcases Finset.mem_union.mp hx with h1' | h2'
                      · rw [hcur.1, Finset.mem_filter] at h1'
                        have := mem_coverLengths.mp h1'.1; omega
                      · rw [hsub_eq, Finset.mem_filter] at h2'
                        have := mem_coverLengths.mp h2'.1; omega
                    have hle' := Finset.card_le_card hunion_sub
                    rw [Finset.card_union_of_disjoint hdisj_k, hcard_c, hcard_s] at hle'
                    simp at hle'; omega
                  have hfit_subStart : Fits w subStart := by
                    have hmem : subStart ∈ (ArithProg.mk subStart subStep subCnt).toFinset :=
                      ArithProg.mem_toFinset.mpr ⟨0, by dsimp only; omega, by simp⟩
                    rw [hsub_eq, Finset.mem_filter] at hmem
                    exact hfitHi.of_le (by omega)
                  have hfit_subStep : Fits w subStep := by
                    dsimp only [subStep]; split_ifs
                    · exact hfit_stp
                    · exact hfitHi.of_le (Nat.zero_le _)
                  refine ⟨by rw [hpow_succ], ?_, ?_, hst.1.trans hfr, hst.2.1, ?_, ?_⟩
                  · refine validHistory_bind_step
                      (validHistory_mergeSlotAPProg (by omega) hfit_subStart hfit_subStep
                        (hfitN.of_le (Nat.le_succ_of_le hcnt_sum))) ?_
                    exact validHistory_pure w _ _
                  · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
                    exact memoryCost_mergeSlotAPProg_le _ _
                  · rw [hst.2.2]; exact hm.1
                  · rw [hst.2.2]; exact hm.2
                · simp only [hle, ↓reduceIte, StateTransitionSpec.clientResult_pure,
                    memoryCost_pure]
                  rw [StateTransitionSpec.clientState_pure]
                  have h1' := hsub.1
                  simp only [hle, ↓reduceIte] at h1'
                  have hm := hnoop (fun ℓ hℓ hcond ↦ by
                    have hmem : ℓ ∈ (ArithProg.mk start stp count).toFinset.filter
                        (fun x ↦ 2 ^ k ≤ x ∧ x < 2 * 2 ^ k) :=
                      Finset.mem_filter.mpr ⟨hℓ, hcond.1, by omega⟩
                    rw [← h1', ArithProg.mem_toFinset] at hmem
                    obtain ⟨_, hi', _⟩ := hmem; dsimp only at hi'; omega)
                  exact ⟨by rw [hpow_succ], validHistory_pure w _ _, Nat.zero_le _, hfr,
                    fun _ _ ↦ rfl, hm.1, hm.2⟩
      obtain ⟨hres, hv_step, hcost_step, hfr_next, hpres_next, hslot_eq, hslot_can⟩ := hstep_all
      set sNext := (Memory.spec 0).clientState sCur (mergeAPStep (D, (k, 2 ^ k)))
      have ih' := ih (k + 1) sNext (by omega) hfr_next
        (fun a ha ↦ (hpres_next a (by omega)).trans (hpres a ha))
        (fun j hj ↦ by
          by_cases hjk : j = k
          · subst hjk; exact ⟨hslot_eq, hslot_can⟩
          · have heq_slot : readAPSlot sNext.mem apBuf j = readAPSlot sCur.mem apBuf j :=
              readAPSlot_congr (hpres_next _ (by omega)) (hpres_next _ (by omega))
                (hpres_next _ (by omega))
            rw [heq_slot]; exact hdone j (by omega))
        (fun j hj1 hj2 ↦ by
          have heq_slot : readAPSlot sNext.mem apBuf j = readAPSlot sCur.mem apBuf j :=
            readAPSlot_congr (hpres_next _ (by omega)) (hpres_next _ (by omega))
              (hpres_next _ (by omega))
          rw [heq_slot]; exact htodo j (by omega) hj2)
      rw [show iterate mergeAPStep D (rem + 1) (k, 2 ^ k) =
            mergeAPStep (D, (k, 2 ^ k)) >>= iterate mergeAPStep D rem from rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine validHistory_bind_step hv_step ?_
        rw [hres]; exact ih'.1
      · rw [memoryCost_bind', hres]
        have hc_ih := ih'.2.1
        change memoryCost (mergeAPStep (D, (k, 2 ^ k))) sCur +
          memoryCost (iterate mergeAPStep D rem (k + 1, 2 ^ (k + 1))) sNext ≤ _
        omega
      · rw [StateTransitionSpec.clientState_bind, hres]; exact ih'.2.2.1
      · intro a ha; rw [StateTransitionSpec.clientState_bind, hres]; exact ih'.2.2.2.1 a ha
      · intro j hj; rw [StateTransitionSpec.clientState_bind, hres]
        exact ih'.2.2.2.2 j (by omega)
  have hrun := hloop slots 0 s (by omega) rfl (fun _ _ ↦ rfl) (fun _ h ↦ by omega)
    (fun j _ hj ↦ hinv j hj)
  unfold mergeAPIntoAPBufProg
  dsimp only
  refine ⟨validHistory_bind_step hrun.1 (validHistory_pure w _ ()), ?_, ?_, ?_, ?_⟩
  · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hrun.2.1
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact hrun.2.2.1
  · intro a ha
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact hrun.2.2.2.1 a ha
  · intro k hk
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact hrun.2.2.2.2 k (by omega)

/-- Uniform `Realizes .exact` certificate for `mergeAPIntoAPBufProg` (`work = slots`). -/
theorem realizes_mergeAPIntoAPBufProg :
    Realizes .exact mergeAPIntoAPBufProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((apBuf, slots), ((start, stp), count)) := d
        2 ≤ w ∧ Fits w (apBuf + 3 * slots + 3) ∧ Fits w (2 ^ (slots + 1) + stp + 1) ∧
        (2 ≤ count → 0 < stp ∧ Fits w (start + (count - 1) * stp + 1)) ∧
        (∀ k < slots,
          Fits w (s.mem (apBuf + 3 * k + 2) + count) ∧
          (s.mem (apBuf + 3 * k + 2) = 1 →
            ∀ i < count, s.mem (apBuf + 3 * k) ≤ start + i * stp)))
      (fun d _ ↦ d.1.2) := by
  unfold mergeAPIntoAPBufProg mergeAPStep
  realize [realizes_mergeSlotAPProg]
  · rcases d with ⟨⟨apBuf, slots⟩, ⟨⟨start, stp⟩, count⟩⟩
    exact Nat.one_lt_two_pow (by have := h.1; omega)
  · rcases d with ⟨⟨apBuf, slots⟩, ⟨⟨start, stp⟩, count⟩⟩
    rcases h with ⟨hw2, hfitBuf, hfitPow, hstp2, hslots⟩
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) s' ↦
      st.1 + rem = slots ∧ st.2 = 2 ^ st.1 ∧
      ∀ k, st.1 ≤ k → k < slots →
        Fits w (s'.mem (apBuf + 3 * k + 2) + count) ∧
        (s'.mem (apBuf + 3 * k + 2) = 1 →
          ∀ i < count, s'.mem (apBuf + 3 * k) ≤ start + i * stp))
    · intro rem st s' hI
      obtain ⟨hsum, hpow, hrem⟩ := hI
      have hk_lt : st.1 < slots := by omega
      have h2pow_le : 2 * st.2 ≤ 2 ^ (slots + 1) := by
        rw [hpow, show 2 * 2 ^ st.1 = 2 ^ (st.1 + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hslot_k := hrem st.1 le_rfl hk_lt
      refine ⟨?_, ?_⟩
      · dsimp only
        have hpow_pos : 1 ≤ st.2 := by rw [hpow]; exact Nat.two_pow_pos _
        by_cases hc0 : count = 0
        · simp only [hc0, ↓reduceIte]
          repeat' first
            | apply And.intro
            | exact (show Fits w _ by unfold Fits; omega)
            | exact hfitBuf.of_le (by omega)
            | exact hfitPow.of_le (by omega)
        · by_cases hc1 : count = 1
          · simp only [hc1, Nat.one_ne_zero, ↓reduceIte]
            by_cases hs1 : start < st.2
            · simp only [hs1, ↓reduceIte]
              repeat' first
                | apply And.intro
                | exact Nat.one_lt_two_pow (by omega)
                | exact (show Fits w _ by unfold Fits; omega)
                | exact hfitBuf.of_le (by omega)
                | exact hfitPow.of_le (by omega)
            · by_cases hs2 : start < 2 * st.2
              · simp only [hs1, hs2, ↓reduceIte]
                repeat' first
                  | apply And.intro
                  | exact hw2
                  | exact Nat.one_lt_two_pow (by omega)
                  | exact (show Fits w _ by unfold Fits; omega)
                  | exact hfitBuf.of_le (by omega)
                  | exact hfitPow.of_le (by omega)
                  | exact fun _ ↦ ⟨hslot_k.1.of_le (by omega),
                      fun h1 ↦ by simpa using hslot_k.2 h1 0 (by omega)⟩
              · simp only [hs1, hs2, ↓reduceIte]
                repeat' first
                  | apply And.intro
                  | exact Nat.one_lt_two_pow (by omega)
                  | exact (show Fits w _ by unfold Fits; omega)
                  | exact hfitBuf.of_le (by omega)
                  | exact hfitPow.of_le (by omega)
          · have hc2 : 2 ≤ count := by omega
            obtain ⟨hstp_pos, hfitEnd⟩ := hstp2 hc2
            simp only [hc0, hc1, ↓reduceIte]
            by_cases hend : start + (count - 1) * stp < st.2
            · simp only [hend, ↓reduceIte]
              repeat' first
                | apply And.intro
                | exact Nat.one_lt_two_pow (by omega)
                | exact (show Fits w _ by unfold Fits; omega)
                | exact hfitBuf.of_le (by omega)
                | exact hfitPow.of_le (by omega)
                | omega
            · by_cases hst2 : start < 2 * st.2
              · simp only [hend, hst2, ↓reduceIte]
                have hiHi_eq : min (count - 1) ((2 * st.2 - 1 - start) / stp) =
                    if (2 * st.2 - 1 - start) / stp < count - 1 then
                      (2 * st.2 - 1 - start) / stp
                    else count - 1 := by
                  rw [Nat.min_def]; split_ifs <;> omega
                set iLo := if start < st.2 then (st.2 - start + stp - 1) / stp else 0
                set iHi := min (count - 1) ((2 * st.2 - 1 - start) / stp)
                have hmin_le : iHi ≤ count - 1 := Nat.min_le_left _ _
                have hiLo_le : iLo ≤ st.2 + stp := by
                  dsimp only [iLo]; split_ifs
                  · exact (Nat.div_le_self _ _).trans (by omega)
                  · omega
                have hbase1 : (1 ≤ 2 * st.2 ∧ start ≤ 2 * st.2 - 1 ∧ stp ≠ 0) ∧
                    Fits w (2 * st.2) ∧ Fits w 2 :=
                  ⟨⟨by omega, by omega, by omega⟩, hfitPow.of_le (by omega),
                    hfitPow.of_le (by omega)⟩
                have hbase_step : Fits w (st.1 + 1) ∧ Fits w (2 * st.2) ∧ Fits w 2 :=
                  ⟨hfitBuf.of_le (by omega), hfitPow.of_le (by omega), hfitPow.of_le (by omega)⟩
                have hbase_iLo : if start < st.2 then
                    (start ≤ st.2 ∧ 1 ≤ st.2 - start + stp ∧ stp ≠ 0) ∧
                      Fits w (st.2 - start + stp)
                    else True := by
                  split_ifs with hs
                  · exact ⟨⟨by omega, by omega, by omega⟩, hfitPow.of_le (by omega)⟩
                refine ⟨Nat.one_lt_two_pow (by omega), ⟨by omega, hfitEnd.of_le (by omega)⟩,
                  ⟨hfitPow.of_le (by omega), hfitPow.of_le (by omega)⟩,
                  ⟨hbase1, by omega, by split_ifs <;> first | exact hbase1 | omega⟩,
                  hbase_iLo, ?_⟩
                by_cases hlt_lh : iHi < iLo
                · simp only [hlt_lh, ↓reduceIte]; exact hbase_step
                · simp only [hlt_lh, ↓reduceIte]
                  have hiLo_lt : iLo < count := by omega
                  have hcs : count - 1 ≤ (count - 1) * stp :=
                    Nat.le_mul_of_pos_right _ hstp_pos
                  have hmul_le : iLo * stp ≤ (count - 1) * stp :=
                    Nat.mul_le_mul_right stp (by omega)
                  have hsubCnt_le : iHi - iLo + 1 ≤ count := by omega
                  have hsub_part : (1 ≤ 2 * st.2 ∧ start ≤ 2 * st.2 - 1 ∧ stp ≠ 0) ∧
                      Fits w (2 * st.2) ∧ Fits w 2 := hbase1
                  have hsub_cnt_ok :
                      ((1 ≤ 2 * st.2 ∧ start ≤ 2 * st.2 - 1 ∧ stp ≠ 0) ∧
                        Fits w (2 * st.2) ∧ Fits w 2) ∧
                      1 ≤ count ∧
                      if (2 * st.2 - 1 - start) / stp < count - 1 then
                        if start < st.2 then
                          (1 ≤ 2 * st.2 ∧ start ≤ 2 * st.2 - 1 ∧ stp ≠ 0 ∧ start ≤ st.2 ∧
                            1 ≤ st.2 - start + stp ∧ stp ≠ 0 ∧
                            (st.2 - start + stp - 1) / stp ≤ (2 * st.2 - 1 - start) / stp) ∧
                          Fits w ((2 * st.2 - 1 - start) / stp -
                            (st.2 - start + stp - 1) / stp + 1) ∧
                          Fits w (2 * st.2) ∧ Fits w 2 ∧ Fits w (st.2 - start + stp)
                        else
                          (1 ≤ 2 * st.2 ∧ start ≤ 2 * st.2 - 1 ∧ stp ≠ 0 ∧
                            0 ≤ (2 * st.2 - 1 - start) / stp) ∧
                          Fits w ((2 * st.2 - 1 - start) / stp - 0 + 1) ∧
                          Fits w (2 * st.2) ∧ Fits w 2
                      else
                        if start < st.2 then
                          (1 ≤ count ∧ start ≤ st.2 ∧ 1 ≤ st.2 - start + stp ∧ stp ≠ 0 ∧
                            (st.2 - start + stp - 1) / stp ≤ count - 1) ∧
                          Fits w (count - 1 - (st.2 - start + stp - 1) / stp + 1) ∧
                          Fits w (st.2 - start + stp)
                        else (1 ≤ count ∧ 0 ≤ count - 1) ∧ Fits w (count - 1 - 0 + 1) := by
                    refine ⟨hsub_part, by omega, ?_⟩
                    by_cases hcmp : (2 * st.2 - 1 - start) / stp < count - 1 <;>
                    by_cases hlt_s : start < st.2
                    · simp only [hcmp, hlt_s, ↓reduceIte]
                      have hlt_lh' := hlt_lh
                      simp only [iLo, iHi, hiHi_eq, hcmp, hlt_s, ↓reduceIte] at hlt_lh'
                      have hdiv_le :
                          (2 * st.2 - 1 - start) / stp - (st.2 - start + stp - 1) / stp ≤
                            count - 1 :=
                        (Nat.sub_le _ _).trans (by omega)
                      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
                        hfitEnd.of_le (by omega), hfitPow.of_le (by omega),
                        hfitPow.of_le (by omega), hfitPow.of_le (by omega)⟩
                    · simp only [hcmp, hlt_s, ↓reduceIte]
                      exact ⟨⟨by omega, by omega, by omega, Nat.zero_le _⟩,
                        hfitEnd.of_le (by omega), hfitPow.of_le (by omega),
                        hfitPow.of_le (by omega)⟩
                    · simp only [hcmp, hlt_s, ↓reduceIte]
                      have hlt_lh' := hlt_lh
                      simp only [iLo, iHi, hiHi_eq, hcmp, hlt_s, ↓reduceIte] at hlt_lh'
                      have hdiv_le :
                          count - 1 - (st.2 - start + stp - 1) / stp ≤ count - 1 := Nat.sub_le _ _
                      exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩,
                        hfitEnd.of_le (by omega), hfitPow.of_le (by omega)⟩
                    · simp only [hcmp, hlt_s, ↓reduceIte]
                      exact ⟨⟨by omega, Nat.zero_le _⟩, hfitEnd.of_le (by omega)⟩
                  refine ⟨⟨?_, ⟨⟨hsub_cnt_ok, hfitPow.of_le (by omega), by simp only [ite_self]⟩,
                    hsub_cnt_ok, hw2, hfitBuf.of_le (by omega),
                    fun _ ↦ ⟨hslot_k.1.of_le (by omega), fun h1 ↦ hslot_k.2 h1 iLo hiLo_lt⟩⟩⟩,
                    hbase_step⟩
                  split_ifs with hs
                  · simp only [iLo, hs, ↓reduceIte] at hmul_le
                    exact ⟨⟨by omega, by omega, by omega⟩, hfitEnd.of_le (by omega),
                      hfitPow.of_le (by omega)⟩
                  · exact hfitEnd.of_le (by omega)
              · simp only [hend, hst2, ↓reduceIte]
                repeat' first
                  | apply And.intro
                  | exact Nat.one_lt_two_pow (by omega)
                  | exact (show Fits w _ by unfold Fits; omega)
                  | exact hfitBuf.of_le (by omega)
                  | exact hfitPow.of_le (by omega)
                  | exact hfitEnd.of_le (by omega)
                  | omega
      · have hpres_step : ∀ (j : ℕ), st.1 + 1 ≤ j → j < slots →
            ((Memory.spec 0).clientState s'
              (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st)))).mem (apBuf + 3 * j) =
              s'.mem (apBuf + 3 * j) ∧
            ((Memory.spec 0).clientState s'
              (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st)))).mem
                (apBuf + 3 * j + 2) = s'.mem (apBuf + 3 * j + 2) := by
          intro j hj1 hj2
          unfold mergeAPStep; dsimp only
          split_ifs
          all_goals try exact ⟨rfl, rfl⟩
          all_goals
            rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
            exact ⟨(mergeSlotAPProg_state_spec (s := s')).2.1 _ (by omega),
              (mergeSlotAPProg_state_spec (s := s')).2.1 _ (by omega)⟩
        have hres_step : (Memory.spec 0).clientResult s'
            (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st))) =
              (st.1 + 1, 2 * st.2) := by
          unfold mergeAPStep; dsimp only
          split_ifs <;> simp only [StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_pure]
        refine ⟨?_, ?_, ?_⟩
        · change ((Memory.spec 0).clientResult s'
            (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st)))).1 + rem = slots
          rw [hres_step]; dsimp only; omega
        · change ((Memory.spec 0).clientResult s'
            (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st)))).2 =
            2 ^ ((Memory.spec 0).clientResult s'
              (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st)))).1
          rw [hres_step]; dsimp only; rw [hpow, Nat.pow_succ, Nat.mul_comm]
        · intro j hj1 hj2
          change ((Memory.spec 0).clientResult s'
            (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st)))).1 ≤ j at hj1
          rw [hres_step] at hj1; dsimp only at hj1
          obtain ⟨hm0, hm2⟩ := hpres_step j hj1 hj2
          change Fits w (((Memory.spec 0).clientState s'
            (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st)))).mem (apBuf + 3 * j + 2) +
              count) ∧
            (((Memory.spec 0).clientState s'
              (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st)))).mem
                (apBuf + 3 * j + 2) = 1 →
              ∀ i < count, ((Memory.spec 0).clientState s'
                (mergeAPStep ((((apBuf, slots), ((start, stp), count)), st)))).mem
                  (apBuf + 3 * j) ≤ start + i * stp)
          rw [hm0, hm2]
          exact hrem j (by omega) hj2
    · exact ⟨Nat.zero_add _, rfl, fun k _ hk ↦ hslots k hk⟩
  · simp [iterationWork_zero]

/-! ## Compaction into `encodeArithProgs` (`packAPBufProg`) -/

/-- Pass 1 step of `packAPBufProg`: counts non-empty slots in `apBuf`. -/
@[expose] def countAPSlotsStep (p : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (apBuf, (k, m)) := p
  do
    let cnt ← Memory.read (apBuf + 3 * k + 2)
    pure (k + 1, if cnt = 0 then m else m + 1)

/-- Pass 2 step of `packAPBufProg`: copies non-empty slots of `apBuf` to `outPtr + 1 + 3 * j`. -/
@[expose] def copyAPSlotsStep (p : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((apBuf, outPtr), (k, j)) := p
  do
    let cnt ← Memory.read (apBuf + 3 * k + 2)
    if cnt = 0 then
      pure (k + 1, j)
    else do
      let st ← Memory.read (apBuf + 3 * k)
      let sp ← Memory.read (apBuf + 3 * k + 1)
      Memory.write (outPtr + 1 + 3 * j) st
      Memory.write (outPtr + 1 + 3 * j + 1) sp
      Memory.write (outPtr + 1 + 3 * j + 2) cnt
      pure (k + 1, j + 1)

/-- Compacts the `slots` dyadic AP slots at `apBuf` into a newly allocated buffer `outPtr`
storing `aps.length` at `outPtr` and `encodeArithProgs aps` at `outPtr + 1 ..`, returning `outPtr`.
-/
@[expose] def packAPBufProg (d : ℕ × ℕ) : Memory.Prog ℕ :=
  let (apBuf, slots) := d
  do
    let res1 ← iterate countAPSlotsStep apBuf slots (0, 0)
    let m := res1.2
    let outPtr ← Memory.alloc (1 + 3 * m)
    Memory.write outPtr m
    let _ ← iterate copyAPSlotsStep (apBuf, outPtr) slots (0, 0)
    pure outPtr

/-- Pure extraction of non-empty `ArithProg`s from `apBuf[0 .. slots)`. -/
@[expose] def extractAPs (mem : ℕ → ℕ) (apBuf slots : ℕ) : List ArithProg :=
  ((List.range slots).map (readAPSlot mem apBuf)).filter fun ap ↦ decide (ap.count ≠ 0)

theorem extractAPs_length_le (mem : ℕ → ℕ) (apBuf slots : ℕ) :
    (extractAPs mem apBuf slots).length ≤ slots := by
  simpa [extractAPs] using List.length_filter_le (fun ap : ArithProg ↦ decide (ap.count ≠ 0))
    ((List.range slots).map (readAPSlot mem apBuf))

/-- Under `APBufInv T apBuf slots T.length mem` (with `T.length < 2 ^ slots`), `extractAPs`
represents `coverLengths T` with `≤ slots` pairwise-disjoint arithmetic progressions. -/
theorem extractAPs_represents {T : List ℕ} {apBuf slots : ℕ} {mem : ℕ → ℕ}
    (hslots : T.length < 2 ^ slots) (hinv : APBufInv T apBuf slots T.length mem) :
    RepresentsSet (coverLengths T) (extractAPs mem apBuf slots) ∧
    (extractAPs mem apBuf slots).length ≤ slots := by
  refine ⟨⟨?_, ?_⟩, extractAPs_length_le mem apBuf slots⟩
  · unfold extractAPs
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro k₁ k₂ hk₁ hk₂ hlt
    rw [List.mem_range] at hk₁ hk₂
    rw [(hinv k₁ hk₁).1, (hinv k₂ hk₂).1, Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hlt
    omega
  · ext x
    rw [ArithProg.mem_listUnion]
    constructor
    · rintro ⟨ap, hap, hx⟩
      simp only [extractAPs, List.mem_filter, List.mem_map, List.mem_range] at hap
      obtain ⟨⟨k, hk, rfl⟩, _⟩ := hap
      rw [(hinv k hk).1, Finset.mem_filter] at hx
      exact hx.1
    · intro hx
      have hxinfo := mem_coverLengths.mp hx
      set k := Nat.log 2 x
      have hk : k < slots :=
        (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr
          (lt_of_le_of_lt hxinfo.2.1 hslots)
      have hx_in : x ∈ (readAPSlot mem apBuf k).toFinset := by
        rw [(hinv k hk).1, Finset.mem_filter]
        exact ⟨hx, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by decide) x, hxinfo.2.1⟩
      have hcnt_ne : (readAPSlot mem apBuf k).count ≠ 0 := by
        intro h0
        rw [ArithProg.mem_toFinset] at hx_in
        obtain ⟨_, hi, _⟩ := hx_in; omega
      refine ⟨readAPSlot mem apBuf k, ?_, hx_in⟩
      simp only [extractAPs, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨k, hk, rfl⟩, hcnt_ne⟩

/-- Pure slot-count preservation lemma for merging a singleton `⟨i, 0, 1⟩` into `apBuf`. -/
theorem mergeAPIntoAPBufProg_singleton_slots {apBuf slots i : ℕ} {s : Memory.State}
    (hslots : ∀ k < slots, s.mem (apBuf + 3 * k + 2) < i ∧
      (s.mem (apBuf + 3 * k + 2) = 1 → s.mem (apBuf + 3 * k) ≤ i)) :
    let s' := (Memory.spec 0).clientState s (mergeAPIntoAPBufProg ((apBuf, slots), ((i, 0), 1)))
    s'.frontier = s.frontier ∧
    (∀ a, a < apBuf ∨ apBuf + 3 * slots ≤ a → s'.mem a = s.mem a) ∧
    (∀ k < slots, s'.mem (apBuf + 3 * k + 2) ≤ i ∧
      (s'.mem (apBuf + 3 * k + 2) = 1 → s'.mem (apBuf + 3 * k) ≤ i)) := by
  have hloop : ∀ rem k (lo : ℕ) (sc : Memory.State), k + rem = slots →
      sc.frontier = s.frontier →
      (∀ a, a < apBuf ∨ apBuf + 3 * slots ≤ a → sc.mem a = s.mem a) →
      (∀ j < k, sc.mem (apBuf + 3 * j + 2) ≤ i ∧
        (sc.mem (apBuf + 3 * j + 2) = 1 → sc.mem (apBuf + 3 * j) ≤ i)) →
      (∀ j, k ≤ j → j < slots → sc.mem (apBuf + 3 * j + 2) < i ∧
        (sc.mem (apBuf + 3 * j + 2) = 1 → sc.mem (apBuf + 3 * j) ≤ i)) →
      let sEnd := (Memory.spec 0).clientState sc
        (iterate mergeAPStep ((apBuf, slots), ((i, 0), 1)) rem (k, lo))
      sEnd.frontier = s.frontier ∧
      (∀ a, a < apBuf ∨ apBuf + 3 * slots ≤ a → sEnd.mem a = s.mem a) ∧
      (∀ j < slots, sEnd.mem (apBuf + 3 * j + 2) ≤ i ∧
        (sEnd.mem (apBuf + 3 * j + 2) = 1 → sEnd.mem (apBuf + 3 * j) ≤ i)) := by
    intro rem; induction rem with
    | zero =>
      intro k lo sc hkr hfr hpre hdone _
      exact ⟨hfr, hpre, fun j hj ↦ hdone j (by omega)⟩
    | succ rem ih =>
      intro k lo sc hkr hfr hpre hdone htodo
      rw [show iterate mergeAPStep ((apBuf, slots), ((i, 0), 1)) (rem + 1) (k, lo) =
            mergeAPStep (((apBuf, slots), ((i, 0), 1)), (k, lo)) >>=
              iterate mergeAPStep ((apBuf, slots), ((i, 0), 1)) rem from rfl,
          StateTransitionSpec.clientState_bind]
      have hres : (Memory.spec 0).clientResult sc
          (mergeAPStep (((apBuf, slots), ((i, 0), 1)), (k, lo))) = (k + 1, 2 * lo) := by
        unfold mergeAPStep; dsimp only; split_ifs <;>
          simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      rw [hres]
      set sNext := (Memory.spec 0).clientState sc
        (mergeAPStep (((apBuf, slots), ((i, 0), 1)), (k, lo)))
      have hstep : sNext.frontier = sc.frontier ∧
          (∀ a, a < apBuf + 3 * k ∨ apBuf + 3 * k + 3 ≤ a → sNext.mem a = sc.mem a) ∧
          (sNext.mem (apBuf + 3 * k + 2) ≤ i ∧
            (sNext.mem (apBuf + 3 * k + 2) = 1 → sNext.mem (apBuf + 3 * k) ≤ i)) := by
        dsimp only [sNext]; unfold mergeAPStep; dsimp only
        have hk_old := htodo k le_rfl (by omega)
        by_cases h1 : lo ≤ i
        · by_cases h2 : i < 2 * lo
          · simp only [Nat.one_ne_zero, h1, h2, ↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
            have hst := mergeSlotAPProg_state_spec (apBuf := apBuf) (k := k)
              (subStart := i) (subStep := 0) (subCnt := 1) (s := sc)
            refine ⟨hst.1, hst.2.1, ?_⟩
            have hslot := hst.2.2
            have hcnt_eq := congrArg ArithProg.count hslot
            have hst_eq := congrArg ArithProg.start hslot
            rw [readAPSlot_count, mergeCanonicalAP_count, readAPSlot_count] at hcnt_eq
            rw [readAPSlot_start] at hst_eq
            refine ⟨by dsimp only at hcnt_eq; omega, fun h1' ↦ ?_⟩
            have hc0 : (readAPSlot sc.mem apBuf k).count = 0 := by
              rw [readAPSlot_count]; dsimp only at hcnt_eq; omega
            rw [hst_eq, mergeCanonicalAP_start_of_count_zero hc0 Nat.one_ne_zero]
          · simp only [Nat.one_ne_zero, h1, h2, ↓reduceIte]
            exact ⟨rfl, fun _ _ ↦ rfl, by change sc.mem (apBuf + 3 * k + 2) ≤ i; omega, hk_old.2⟩
        · simp only [Nat.one_ne_zero, h1, ↓reduceIte]
          exact ⟨rfl, fun _ _ ↦ rfl, by change sc.mem (apBuf + 3 * k + 2) ≤ i; omega, hk_old.2⟩
      exact ih (k + 1) (2 * lo) sNext (by omega) (hstep.1.trans hfr)
        (fun a ha ↦ (hstep.2.1 a (by omega)).trans (hpre a ha))
        (fun j hj ↦ by
          by_cases hjk : j = k
          · subst hjk; exact hstep.2.2
          · rw [hstep.2.1 _ (by omega), hstep.2.1 _ (by omega)]; exact hdone j (by omega))
        (fun j hj1 hj2 ↦ by
          rw [hstep.2.1 _ (by omega), hstep.2.1 _ (by omega)]; exact htodo j (by omega) hj2)
  unfold mergeAPIntoAPBufProg; dsimp only
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact hloop slots 0 1 s (Nat.zero_add _) rfl (fun _ _ ↦ rfl) (fun _ h ↦ by omega)
    (fun j _ hj ↦ hslots j hj)

theorem mem_extractAPs {mem : ℕ → ℕ} {apBuf slots : ℕ} {ap : ArithProg} :
    ap ∈ extractAPs mem apBuf slots ↔
      (∃ k < slots, readAPSlot mem apBuf k = ap) ∧ ap.count ≠ 0 := by
  simp [extractAPs]

private theorem encodeArithProgs_getElem (L : List ArithProg) (q : ℕ) (hq : q < L.length) :
    (encodeArithProgs L)[3 * q]'(by simp; omega) = (L[q]'hq).start ∧
    (encodeArithProgs L)[3 * q + 1]'(by simp; omega) = (L[q]'hq).step ∧
    (encodeArithProgs L)[3 * q + 2]'(by simp; omega) = (L[q]'hq).count :=
  getElem_encodeArithProgs L q hq

/-- Exact specification of `packAPBufProg`: allocates `1 + 3 * aps.length` words at `outPtr =
s.frontier`, writes `aps.length` at `outPtr` and `encodeArithProgs aps` at `outPtr + 1 ..`,
preserves memory `< s.frontier`, and uses `≤ 10 * slots + 3` memory ops. -/
theorem packAPBufProg_spec {w apBuf slots : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfront : apBuf + 3 * slots ≤ s.frontier)
    (hfitOut : Fits w (s.frontier + 1 + 3 * slots)) :
    let aps := extractAPs s.mem apBuf slots
    let outPtr := (Memory.spec w).clientResult s (packAPBufProg (apBuf, slots))
    let s' := (Memory.spec w).clientState s (packAPBufProg (apBuf, slots))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (packAPBufProg (apBuf, slots))) ∧
    memoryCost (packAPBufProg (apBuf, slots)) s ≤ 10 * slots + 3 ∧
    outPtr = s.frontier ∧
    s'.frontier = s.frontier + (1 + 3 * aps.length) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    s'.mem outPtr = aps.length ∧
    ∀ j (hj : j < (encodeArithProgs aps).length),
      s'.mem (outPtr + 1 + j) = (encodeArithProgs aps)[j]'hj := by
  set aps := extractAPs s.mem apBuf slots
  have haps_len : aps.length ≤ slots := extractAPs_length_le s.mem apBuf slots
  have hpass1 : ∀ rem k m, k + rem ≤ slots →
      let p := iterate countAPSlotsStep apBuf rem (k, m)
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ rem ∧
      (Memory.spec 0).clientState s p = s ∧
      (Memory.spec 0).clientResult s p =
        (k + rem, m + ((((List.range rem).map (fun i ↦ k + i)).map
          (readAPSlot s.mem apBuf)).filter fun ap ↦ decide (ap.count ≠ 0)).length) := by
    intro rem
    induction rem with
    | zero =>
      intro k m _
      exact ⟨validHistory_pure w s _, by simp [iterate, memoryCost_pure], rfl,
        by simp [iterate, StateTransitionSpec.clientResult_pure]⟩
    | succ rem ih =>
      intro k m hkrem
      have hstep_hv : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (countAPSlotsStep (apBuf, (k, m)))) :=
        validHistory_read_bind (by omega) (validHistory_pure w _ _)
      have hstep_st : (Memory.spec 0).clientState s (countAPSlotsStep (apBuf, (k, m))) = s := by
        unfold countAPSlotsStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read,
          StateTransitionSpec.clientState_pure]
      have hstep_res : (Memory.spec 0).clientResult s (countAPSlotsStep (apBuf, (k, m))) =
          (k + 1, if s.mem (apBuf + 3 * k + 2) = 0 then m else m + 1) := by
        unfold countAPSlotsStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_pure]
      have hstep_cost : memoryCost (countAPSlotsStep (apBuf, (k, m))) s = 1 := by
        unfold countAPSlotsStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, memoryCost_pure]
      have ih' := ih (k + 1) (if s.mem (apBuf + 3 * k + 2) = 0 then m else m + 1) (by omega)
      rw [show iterate countAPSlotsStep apBuf (rem + 1) (k, m) =
            countAPSlotsStep (apBuf, (k, m)) >>= iterate countAPSlotsStep apBuf rem from rfl]
      refine ⟨validHistory_bind_step hstep_hv (by rw [hstep_st, hstep_res]; exact ih'.1),
        by rw [memoryCost_bind', hstep_cost, hstep_st, hstep_res]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.1, ?_⟩
      rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res, ih'.2.2.2]
      have hrange : (List.range (rem + 1)).map (fun i ↦ k + i) =
          k :: (List.range rem).map (fun i ↦ (k + 1) + i) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
      rw [hrange, List.map_cons, List.filter_cons]
      have hcnt : (readAPSlot s.mem apBuf k).count = s.mem (apBuf + 3 * k + 2) := rfl
      by_cases h0 : s.mem (apBuf + 3 * k + 2) = 0
      · simp only [h0, hcnt, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (by omega) (by omega)
      · simp only [h0, hcnt, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
        exact Prod.ext (by omega) (by omega)
  have hp1 := hpass1 slots 0 0 (by omega)
  have hp1_res : (Memory.spec 0).clientResult s (iterate countAPSlotsStep apBuf slots (0, 0)) =
      (slots, aps.length) := by
    rw [hp1.2.2.2]
    simp [aps, extractAPs]
  set outPtr := s.frontier
  set s1 : Memory.State := (Memory.spec 0).clientState s (Memory.alloc (1 + 3 * aps.length))
  set s2 : Memory.State := (Memory.spec 0).clientState s1 (Memory.write outPtr aps.length)
  have hs1_front : s1.frontier = outPtr + (1 + 3 * aps.length) := rfl
  have hs2_front : s2.frontier = outPtr + (1 + 3 * aps.length) := rfl
  have hs1_pres : ∀ a < outPtr, s1.mem a = s.mem a := fun a ha ↦ by
    change clear s.mem s.frontier (1 + 3 * aps.length) a = s.mem a
    unfold clear; split_ifs <;> omega
  have hs2_pres : ∀ a < outPtr, s2.mem a = s.mem a := fun a ha ↦ by
    change Function.update s1.mem outPtr aps.length a = s.mem a
    rw [Function.update_of_ne (by omega)]; exact hs1_pres a ha
  have hs2_hd : s2.mem outPtr = aps.length := by
    change Function.update s1.mem outPtr aps.length outPtr = aps.length
    exact Function.update_self _ _ _
  let tailOf : ℕ → ℕ → List ArithProg := fun k rem ↦
    (((List.range rem).map (fun i ↦ k + i)).map
      (readAPSlot s.mem apBuf)).filter fun ap ↦ decide (ap.count ≠ 0)
  have hpass2 : ∀ rem k j (sCur : Memory.State),
      k + rem ≤ slots →
      (hj : j + (tailOf k rem).length = aps.length) →
      sCur.frontier = outPtr + (1 + 3 * aps.length) →
      (∀ a < outPtr, sCur.mem a = s.mem a) →
      sCur.mem outPtr = aps.length →
      (∀ t (ht : t < j),
        sCur.mem (outPtr + 1 + 3 * t) = (aps[t]'(by omega)).start ∧
        sCur.mem (outPtr + 1 + 3 * t + 1) = (aps[t]'(by omega)).step ∧
        sCur.mem (outPtr + 1 + 3 * t + 2) = (aps[t]'(by omega)).count) →
      (∀ u (hu : u < (tailOf k rem).length), (tailOf k rem)[u]'hu = aps[j + u]'(by omega)) →
      let p := iterate copyAPSlotsStep (apBuf, outPtr) rem (k, j)
      let sEnd := (Memory.spec 0).clientState sCur p
      (Memory.spec w).ValidHistory sCur ((Memory.spec w).clientHistory sCur p) ∧
      memoryCost p sCur ≤ 6 * rem ∧
      sEnd.frontier = outPtr + (1 + 3 * aps.length) ∧
      (∀ a < outPtr, sEnd.mem a = s.mem a) ∧
      sEnd.mem outPtr = aps.length ∧
      ∀ t (ht : t < aps.length),
        sEnd.mem (outPtr + 1 + 3 * t) = (aps[t]'ht).start ∧
        sEnd.mem (outPtr + 1 + 3 * t + 1) = (aps[t]'ht).step ∧
        sEnd.mem (outPtr + 1 + 3 * t + 2) = (aps[t]'ht).count := by
    intro rem
    induction rem with
    | zero =>
      intro k j sCur _ hj hfr hpre hhd hdone _
      have hjeq : j = aps.length := by simpa [tailOf] using hj
      refine ⟨validHistory_pure w sCur _, by simp [iterate, memoryCost_pure], hfr, hpre, hhd,
        fun t ht ↦ hdone t (by omega)⟩
    | succ rem ih =>
      intro k j sCur hkrem hj hfr hpre hhd hdone htail
      have hrange : (List.range (rem + 1)).map (fun i ↦ k + i) =
          k :: (List.range rem).map (fun i ↦ (k + 1) + i) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
      have hk_mem : sCur.mem (apBuf + 3 * k + 2) = s.mem (apBuf + 3 * k + 2) := hpre _ (by omega)
      have hk_st : sCur.mem (apBuf + 3 * k) = s.mem (apBuf + 3 * k) := hpre _ (by omega)
      have hk_sp : sCur.mem (apBuf + 3 * k + 1) = s.mem (apBuf + 3 * k + 1) := hpre _ (by omega)
      by_cases h0 : s.mem (apBuf + 3 * k + 2) = 0
      · have htail_eq : tailOf k (rem + 1) = tailOf (k + 1) rem := by
          dsimp only [tailOf]
          rw [hrange, List.map_cons, List.filter_cons, readAPSlot_count, h0]
          simp
        have hstep_hv : (Memory.spec w).ValidHistory sCur
            ((Memory.spec w).clientHistory sCur (copyAPSlotsStep ((apBuf, outPtr), (k, j)))) := by
          unfold copyAPSlotsStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          simp only [hk_mem, h0, ↓reduceIte]; exact validHistory_pure w _ _
        have hstep_st : (Memory.spec 0).clientState sCur
            (copyAPSlotsStep ((apBuf, outPtr), (k, j))) = sCur := by
          unfold copyAPSlotsStep; dsimp only
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          simp only [hk_mem, h0, ↓reduceIte]
          rw [StateTransitionSpec.clientState_pure]
        have hstep_res : (Memory.spec 0).clientResult sCur
            (copyAPSlotsStep ((apBuf, outPtr), (k, j))) = (k + 1, j) := by
          unfold copyAPSlotsStep; dsimp only
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          simp only [hk_mem, h0, ↓reduceIte, StateTransitionSpec.clientResult_pure]
        have hstep_cost : memoryCost (copyAPSlotsStep ((apBuf, outPtr), (k, j))) sCur = 1 := by
          unfold copyAPSlotsStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          simp [hk_mem, h0, memoryCost_pure]
        have ih' := ih (k + 1) j sCur (by omega) (by rw [← htail_eq]; exact hj) hfr hpre hhd hdone
          (fun u hu ↦ by
            have h1 := htail u (by rw [htail_eq]; exact hu)
            simpa only [htail_eq] using h1)
        rw [show iterate copyAPSlotsStep (apBuf, outPtr) (rem + 1) (k, j) =
              copyAPSlotsStep ((apBuf, outPtr), (k, j)) >>=
                iterate copyAPSlotsStep (apBuf, outPtr) rem from rfl]
        exact ⟨validHistory_bind_step hstep_hv (by rw [hstep_st, hstep_res]; exact ih'.1),
          by rw [memoryCost_bind', hstep_cost, hstep_st, hstep_res]; have := ih'.2.1; omega,
          by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.1,
          fun a ha ↦ by
            rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.2.1 a ha,
          by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.2.2.1,
          fun t ht ↦ by
            rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
            exact ih'.2.2.2.2.2 t ht⟩
      · have htail_cons : tailOf k (rem + 1) = readAPSlot s.mem apBuf k :: tailOf (k + 1) rem := by
          dsimp only [tailOf]
          rw [hrange, List.map_cons, List.filter_cons, readAPSlot_count]
          simp [h0]
        have hj_lt : j < aps.length := by
          rw [htail_cons, List.length_cons] at hj; omega
        have haps_j : readAPSlot s.mem apBuf k = aps[j]'hj_lt := by
          have h0' := htail 0 (by rw [htail_cons]; simp)
          simpa [htail_cons] using h0'
        have hstep_hv : (Memory.spec w).ValidHistory sCur
            ((Memory.spec w).clientHistory sCur (copyAPSlotsStep ((apBuf, outPtr), (k, j)))) := by
          unfold copyAPSlotsStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          simp only [hk_mem, h0, ↓reduceIte]
          refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
          rw [hk_st, hk_sp]
          exact validHistory_write_bind (by omega) (hwf.2 _)
            (validHistory_write_bind (by dsimp only; omega) (hwf.2 _)
              (validHistory_write_bind (by dsimp only; omega) (hwf.2 _) (validHistory_pure w _ _)))
        have hstep_res : (Memory.spec 0).clientResult sCur
            (copyAPSlotsStep ((apBuf, outPtr), (k, j))) = (k + 1, j + 1) := by
          unfold copyAPSlotsStep; dsimp only
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          simp only [hk_mem, h0, ↓reduceIte, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_pure]
        have hstep_cost : memoryCost (copyAPSlotsStep ((apBuf, outPtr), (k, j))) sCur = 6 := by
          unfold copyAPSlotsStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          simp only [hk_mem, h0, ↓reduceIte, memoryCost_bind', memoryCost_read, memoryCost_write,
            memoryCost_pure]
        set sNext := (Memory.spec 0).clientState sCur (copyAPSlotsStep ((apBuf, outPtr), (k, j)))
        have hsNext_eq : sNext =
            ⟨Function.update (Function.update (Function.update sCur.mem
              (outPtr + 1 + 3 * j) (s.mem (apBuf + 3 * k)))
              (outPtr + 1 + 3 * j + 1) (s.mem (apBuf + 3 * k + 1)))
              (outPtr + 1 + 3 * j + 2) (s.mem (apBuf + 3 * k + 2)), sCur.frontier⟩ := by
          dsimp only [sNext]; unfold copyAPSlotsStep; dsimp only
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          simp only [hk_mem, h0, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hk_st,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hk_sp,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_pure]
        have ih' := ih (k + 1) (j + 1) sNext (by omega)
          (by rw [htail_cons, List.length_cons] at hj; omega)
          (by rw [hsNext_eq]; exact hfr)
          (fun a ha ↦ by
            rw [hsNext_eq]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            exact hpre a ha)
          (by
            rw [hsNext_eq]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            exact hhd)
          (fun t ht ↦ by
            rw [hsNext_eq]; dsimp only
            by_cases htj : t = j
            · subst htj
              rw [← haps_j, readAPSlot_start, readAPSlot_step, readAPSlot_count]; simp
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
              exact hdone t (by omega))
          (fun u hu ↦ by
            have h1 := htail (u + 1) (by rw [htail_cons, List.length_cons]; omega)
            simp only [htail_cons, List.getElem_cons_succ] at h1
            simpa only [Nat.add_assoc, Nat.add_comm 1] using h1)
        rw [show iterate copyAPSlotsStep (apBuf, outPtr) (rem + 1) (k, j) =
              copyAPSlotsStep ((apBuf, outPtr), (k, j)) >>=
                iterate copyAPSlotsStep (apBuf, outPtr) rem from rfl]
        exact ⟨validHistory_bind_step hstep_hv (by rw [hstep_res]; exact ih'.1),
          by
            rw [memoryCost_bind', hstep_cost, hstep_res]
            have hc_ih := ih'.2.1
            change 6 + memoryCost (iterate copyAPSlotsStep (apBuf, outPtr) rem (k + 1, j + 1))
              sNext ≤ _
            omega,
          by rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.1,
          fun a ha ↦ by
            rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.2.1 a ha,
          by rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.2.2.1,
          fun t ht ↦ by
            rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.2.2.2 t ht⟩
  have htail0 : tailOf 0 slots = aps := by
    simp [tailOf, aps, extractAPs, Function.comp_def]
  have hp2 := hpass2 slots 0 0 s2 (by omega) (by rw [htail0, Nat.zero_add]) hs2_front hs2_pres
    hs2_hd (fun _ h ↦ by omega) (fun u hu ↦ by simp [htail0])
  set s3 := (Memory.spec 0).clientState s2 (iterate copyAPSlotsStep (apBuf, outPtr) slots (0, 0))
  have hs1_res : (Memory.spec 0).clientResult s (Memory.alloc (1 + 3 * aps.length)) = outPtr := rfl
  have hres_all : (Memory.spec w).clientResult s (packAPBufProg (apBuf, slots)) = outPtr := by
    rw [clientResult_width]
    unfold packAPBufProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, hp1.2.2.1, hp1_res]
    dsimp only
    rw [StateTransitionSpec.clientResult_bind, hs1_res]
    change (Memory.spec 0).clientResult s1 _ = outPtr
    rw [StateTransitionSpec.clientResult_bind]
    change (Memory.spec 0).clientResult s2 _ = outPtr
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have hst_all : (Memory.spec w).clientState s (packAPBufProg (apBuf, slots)) = s3 := by
    rw [clientState_width]
    unfold packAPBufProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, hp1.2.2.1, hp1_res]
    dsimp only
    rw [StateTransitionSpec.clientState_bind, hs1_res]
    change (Memory.spec 0).clientState s1 _ = s3
    rw [StateTransitionSpec.clientState_bind]
    change (Memory.spec 0).clientState s2 _ = s3
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  refine ⟨?_, ?_, hres_all, ?_, ?_, ?_, ?_⟩
  · unfold packAPBufProg; dsimp only
    refine validHistory_bind_step hp1.1 ?_
    rw [hp1.2.2.1, hp1_res]; dsimp only
    refine validHistory_bind_step (validHistory_alloc (hfitOut.of_le (by omega))) ?_
    rw [hs1_res]
    change (Memory.spec w).ValidHistory s1 _
    refine validHistory_write_bind (by rw [hs1_front]; omega) (hfitOut.of_le (by omega)) ?_
    change (Memory.spec w).ValidHistory s2 _
    exact validHistory_bind_step hp2.1 (validHistory_pure w _ _)
  · unfold packAPBufProg; dsimp only
    rw [memoryCost_bind', hp1.2.2.1, hp1_res]; dsimp only
    rw [memoryCost_bind', memoryCost_alloc, hs1_res]
    change memoryCost (iterate countAPSlotsStep apBuf slots (0, 0)) s +
      ((1 + 3 * aps.length + 1) + memoryCost _ s1) ≤ _
    rw [memoryCost_bind', memoryCost_write]
    change memoryCost (iterate countAPSlotsStep apBuf slots (0, 0)) s +
      ((1 + 3 * aps.length + 1) + (1 + memoryCost _ s2)) ≤ _
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have h1 := hp1.2.1; have h2 := hp2.2.1; omega
  · rw [hst_all, hp2.2.2.1]
  · intro a ha; rw [hst_all]; exact hp2.2.2.2.1 a ha
  · rw [hres_all, hst_all]; exact hp2.2.2.2.2.1
  · intro j hj
    rw [hres_all, hst_all]
    have hlen_enc : (encodeArithProgs aps).length = 3 * aps.length := length_encodeArithProgs aps
    set t := j / 3
    have ht : t < aps.length := by omega
    obtain ⟨hst_t, hsp_t, hcn_t⟩ := hp2.2.2.2.2.2 t ht
    obtain ⟨he0, he1, he2⟩ := encodeArithProgs_getElem aps t ht
    have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hrem with hr0 | hr1 | hr2
    · have hj' : j = 3 * t := by omega
      rw [show outPtr + 1 + j = outPtr + 1 + 3 * t by omega, hst_t, ← he0]
      congr 1; omega
    · have hj' : j = 3 * t + 1 := by omega
      rw [show outPtr + 1 + j = outPtr + 1 + 3 * t + 1 by omega, hsp_t, ← he1]
      congr 1; omega
    · have hj' : j = 3 * t + 2 := by omega
      rw [show outPtr + 1 + j = outPtr + 1 + 3 * t + 2 by omega, hcn_t, ← he2]
      congr 1; omega

private theorem countAPSlots_snd_le (s : Memory.State) (apBuf : ℕ) :
    ∀ rem k m,
      ((Memory.spec 0).clientResult s
        (iterate (fun p : ℕ × (ℕ × ℕ) ↦ do
          let cnt ← Memory.read (p.1 + 3 * p.2.1 + 2)
          pure (p.2.1 + 1, if cnt = 0 then p.2.2 else p.2.2 + 1)) apBuf rem (k, m))).2 ≤
      m + rem := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [iterate, StateTransitionSpec.clientResult_pure]
  | succ rem ih =>
    intro k m
    rw [show iterate (fun p : ℕ × (ℕ × ℕ) ↦ do
          let cnt ← Memory.read (p.1 + 3 * p.2.1 + 2)
          pure (p.2.1 + 1, if cnt = 0 then p.2.2 else p.2.2 + 1)) apBuf (rem + 1) (k, m) =
        (do let cnt ← Memory.read (apBuf + 3 * k + 2)
            pure (k + 1, if cnt = 0 then m else m + 1)) >>=
        iterate (fun p : ℕ × (ℕ × ℕ) ↦ do
          let cnt ← Memory.read (p.1 + 3 * p.2.1 + 2)
          pure (p.2.1 + 1, if cnt = 0 then p.2.2 else p.2.2 + 1)) apBuf rem from rfl,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
      clientState_read, clientResult_read, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientResult_pure]
    have h1 := ih (k + 1) (if s.mem (apBuf + 3 * k + 2) = 0 then m else m + 1)
    split_ifs at h1 ⊢ <;> omega

/-- Uniform `Realizes .exact` certificate for `packAPBufProg` (`work = 2 * slots`). -/
theorem realizes_packAPBufProg :
    Realizes .exact packAPBufProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let (apBuf, slots) := d
        2 ≤ w ∧ Fits w (apBuf + 3 * slots + 3) ∧ Fits w (s.frontier + 1 + 3 * slots + 1))
      (fun d _ ↦ 2 * d.2) := by
  unfold packAPBufProg countAPSlotsStep copyAPSlotsStep
  realize
  all_goals
    try (
      rcases d with ⟨apBuf, slots⟩
      rcases h with ⟨hw2, hfitBuf, hfitOut⟩
      try dsimp only
      have h4 : 4 ≤ 2 ^ w :=
        le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
      exact (show Fits w _ by unfold Fits; omega))
  -- Loop 1 (`countAPSlotsStep`) safety
  · rcases d with ⟨apBuf, slots⟩
    rcases h with ⟨hw2, hfitBuf, hfitOut⟩
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) _ ↦
      st.1 + rem = slots ∧ st.2 ≤ st.1)
    · intro rem st s' hI
      refine ⟨?_, ?_⟩
      · dsimp only
        repeat' first
          | apply And.intro
          | split_ifs
          | exact (show Fits w _ by unfold Fits; omega)
          | exact hfitBuf.of_le (by omega)
      · simp only [StateTransitionSpec.clientResult_bind, clientResult_read,
          StateTransitionSpec.clientResult_pure]
        refine ⟨by omega, ?_⟩; split_ifs <;> omega
    · exact ⟨Nat.zero_add _, le_rfl⟩
  -- `1 + 3 * m` fits in `w` bits
  · rcases d with ⟨apBuf, slots⟩
    rcases h with ⟨_, _, hfitOut⟩
    dsimp only
    have hm_le := countAPSlots_snd_le s apBuf slots 0 0
    rw [Nat.zero_add] at hm_le
    exact hfitOut.of_le ((Nat.add_le_add_left (Nat.mul_le_mul_left 3 hm_le) 1).trans (by omega))
  -- Loop 2 (`copyAPSlotsStep`) safety
  · rcases d with ⟨apBuf, slots⟩
    rcases h with ⟨hw2, hfitBuf, hfitOut⟩
    dsimp only
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    have hst1 : (Memory.spec 0).clientState s
        (iterate (fun p ↦ do
          let cnt ← Memory.read (p.1 + 3 * p.2.1 + 2)
          pure (p.2.1 + 1, if cnt = 0 then p.2.2 else p.2.2 + 1)) apBuf slots (0, 0)) = s :=
      clientState_iterate_eq_of _ _ (fun _ _ ↦ by
        rw [StateTransitionSpec.clientState_bind, clientState_read,
          StateTransitionSpec.clientState_pure]) slots (0, 0) s
    rw [hst1]
    apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) _ ↦
      st.1 + rem = slots ∧ st.2 ≤ st.1)
    · intro rem st s' hI
      refine ⟨?_, ?_⟩
      · dsimp only
        repeat' first
          | apply And.intro
          | split_ifs
          | exact (show Fits w _ by unfold Fits; omega)
          | exact hfitBuf.of_le (by omega)
          | exact hfitOut.of_le (by omega)
      · simp only [StateTransitionSpec.clientResult_bind, clientResult_read]
        split_ifs
        · simp only [StateTransitionSpec.clientResult_pure]; omega
        · simp only [StateTransitionSpec.clientResult_bind, clientResult_read,
            StateTransitionSpec.clientResult_pure]
          omega
    · exact ⟨Nat.zero_add _, le_rfl⟩

end Papers.arxiv_2409_14559

end
