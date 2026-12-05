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

public import Papers.arxiv_2409_14559.PackedBitmask
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Transforming `Covers(T)` to a Packed Boolean Array (`main.tex:113`)

This module formalizes the claim at `main.tex:113` of `arXiv:2409.14559`:
given a dyadic representation `Covers(T)` consisting of `O(log n)` arithmetic progressions (total
span `O(n)`), a fixed width-blind standard Word RAM program (`Program .standard r`,
`¬prog.ReadsWidth`) transforms `[n, w, aps.length] ++ encodeArithProgs aps` into a 1-bit-per-entry
packed Boolean array of length `n` (`packedWords n 1 w` words) in `O(n / max 1 (Nat.log 2 n))` Word
RAM time under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2409_14559.coversToBoolStep`: per-AP loop step invoking `setAPBitsProg`.
* `Papers.arxiv_2409_14559.coversToPackedBoolProg`: top-level Word RAM transformer.

## Main results

* `Papers.arxiv_2409_14559.coversToPackedBoolProg_spec`: admissibility, functional correctness
  (`readPacked outPtr 1 w mem (ℓ - 1) = 1 ↔ ∃ ap ∈ aps, ℓ ∈ ap.toFinset`), and memory-cost bound.
* `Papers.arxiv_2409_14559.realizes_coversToPackedBoolProg`: uniform `Realizes .exact`
  certificate.
* `Papers.arxiv_2409_14559.covers_to_packed_bool_array`: formalization of `main.tex:113`.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Word RAM Transformer (`coversToBoolStep`, `coversToPackedBoolProg`) -/

/-- Step of `coversToPackedBoolProg`: reads `aps[idx]` from `apData` and sets its bits in
`outPtr`. -/
@[expose] def coversToBoolStep (p : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  let (((apData, outPtr), w), idx) := p
  do
    let st ← Memory.read (apData + 3 * idx)
    let sp ← Memory.read (apData + 3 * idx + 1)
    let cn ← Memory.read (apData + 3 * idx + 2)
    setAPBitsProg (((outPtr, w), (st, sp)), cn)
    pure (idx + 1)

/-- Top-level Word RAM program (`main.tex:113`) taking `(n, w, m)` from `[n, w, m] ++
encodeArithProgs aps` (where `aps` starts at 1-based address `4`), allocating a 1-bit packed
Boolean array of `packedWords n 1 w` words, filling it, and returning `outPtr`. -/
@[expose] def coversToPackedBoolProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((n, w), m) := d
  do
    let nWords := (n + w - 1) / w + 2
    let outPtr ← Memory.alloc nWords
    let _ ← iterate coversToBoolStep ((4, outPtr), w) m 0
    pure outPtr

/-! ## Arithmetic Helpers -/

private theorem setAPBitsWork_le {w n outPtr : ℕ} {ap : ArithProg}
    (hw2 : 2 ≤ w) (_hn : 1 ≤ n)
    (hvalid : ap.count ≠ 0 → 1 ≤ ap.start ∧ (ap.step = 0 → ap.start ≤ n) ∧
      (ap.step ≠ 0 → ap.start + (ap.count - 1) * ap.step ≤ n)) :
    setAPBitsWork (((outPtr, w), (ap.start, ap.step)), ap.count) ≤
      (if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step) / w +
        Nat.log 2 n + 3 := by
  obtain ⟨hdeg, hsparse, hsmall, hlarge⟩ := setAPBitsWork_cases outPtr w ap.start ap.step ap.count
  by_cases hc0 : ap.count = 0
  · rw [hdeg (Or.inl (by omega))]; exact Nat.zero_le _
  · by_cases hc1 : ap.count = 1
    · rw [hdeg (Or.inl (by omega))]; exact Nat.zero_le _
    · by_cases hs0 : ap.step = 0
      · rw [hdeg (Or.inr hs0)]; exact Nat.zero_le _
      · have hnot : ¬ (ap.count ≤ 1 ∨ ap.step = 0) := by omega
        obtain ⟨hs1, _, hspN⟩ := hvalid hc0
        have hlast_lt : ap.start - 1 + (ap.count - 1) * ap.step < n := by have := hspN hs0; omega
        simp only [hnot, ↓reduceIte]
        by_cases hws : w ≤ ap.step
        · rw [hsparse (by omega) (by omega) hws]
          have h1 : (ap.count - 1) * w ≤ (ap.count - 1) * ap.step :=
            Nat.mul_le_mul_left _ hws
          have h2 : ap.count - 1 ≤ (ap.count - 1) * ap.step / w :=
            (Nat.le_div_iff_mul_le (by omega)).mpr h1
          omega
        · by_cases hlw : ap.start - 1 + (ap.count - 1) * ap.step < w
          · rw [hsmall (by omega) (by omega) (by omega) hlw]
            have hcnt_le : ap.count ≤ n := by
              have : ap.count - 1 ≤ (ap.count - 1) * ap.step :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            have hlog_le := Nat.log_mono_right (b := 2) hcnt_le
            have hdiv0 := Nat.zero_le (((ap.count - 1) * ap.step) / w)
            omega
          · rw [hlarge (by omega) (by omega) (by omega) (by omega)]
            have hcntW_le : (w - 1) / ap.step + 1 ≤ n := by
              have : (w - 1) / ap.step ≤ w - 1 := Nat.div_le_self _ _
              omega
            have hlog_le := Nat.log_mono_right (b := 2) hcntW_le
            have hq_le : (ap.start - 1 + (ap.count - 1) * ap.step) / w - (ap.start - 1) / w ≤
                (ap.count - 1) * ap.step / w + 1 := by
              have h1 := Nat.div_add_mod (ap.start - 1) w
              have h2 := Nat.div_add_mod ((ap.count - 1) * ap.step) w
              have h3 := Nat.div_add_mod (ap.start - 1 + (ap.count - 1) * ap.step) w
              have hm1 := Nat.mod_lt (ap.start - 1) (show 0 < w by omega)
              have hm2 := Nat.mod_lt ((ap.count - 1) * ap.step) (show 0 < w by omega)
              have hlt : w * ((ap.start - 1 + (ap.count - 1) * ap.step) / w) <
                  w * ((ap.start - 1) / w + (ap.count - 1) * ap.step / w + 2) := by
                rw [Nat.mul_add, Nat.mul_add]; omega
              have hlt' := (Nat.mul_lt_mul_left (show 0 < w by omega)).mp hlt
              have hdiv0 := Nat.zero_le (((ap.count - 1) * ap.step) / w)
              have hdiv1 := Nat.zero_le ((ap.start - 1) / w)
              have hdiv2 := Nat.zero_le ((ap.start - 1 + (ap.count - 1) * ap.step) / w)
              omega
            omega

private theorem log_cubed_le_16_two_pow : ∀ k : ℕ, (k + 1) ^ 3 ≤ 16 * 2 ^ k
  | 0 | 1 | 2 | 3 => by decide
  | k + 4 => by
    have ih := log_cubed_le_16_two_pow (k + 3)
    have hstep : (k + 4 + 1) ^ 3 + (k ^ 3 + 9 * k ^ 2 + 21 * k + 3) = 2 * (k + 3 + 1) ^ 3 := by
      ring
    rw [Nat.pow_succ 2 (k + 3)]; omega

private theorem div_sum_le_sum_div (w : ℕ) (L : List ℕ) :
    (L.map (· / w)).sum ≤ L.sum / w + L.length := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · have h1 : x / w + tl.sum / w ≤ (x + tl.sum) / w := by
        apply (Nat.le_div_iff_mul_le hw).mpr
        rw [Nat.add_mul]
        have hx := Nat.div_mul_le_self x w
        have ht := Nat.div_mul_le_self tl.sum w
        omega
      omega

private theorem linear_add_const_lt_two_pow : ∀ w : ℕ, 6 ≤ w → 6 * w + 12 < 2 ^ w
  | 0 | 1 | 2 | 3 | 4 | 5 => by omega
  | 6 | 7 => by intro _; decide
  | w + 8 => by
    intro _
    have ih := linear_add_const_lt_two_pow (w + 7) (by omega)
    rw [Nat.pow_succ]; omega

private theorem wellFormed_clientState {α : Type} {w : ℕ} {s : Memory.State} {p : Memory.Prog α}
    (hwf : Memory.WellFormed w s)
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)) :
    Memory.WellFormed w ((Memory.spec 0).clientState s p) := by
  have h := hwf.run hv
  rwa [StateTransitionSpec.run_runClient, clientState_width] at h

private theorem encodeArithProgs_getElem_aux (L : List ArithProg) (q : ℕ) (hq : q < L.length) :
    (encodeArithProgs L)[3 * q]'(by rw [length_encodeArithProgs]; omega) = (L[q]'hq).start ∧
    (encodeArithProgs L)[3 * q + 1]'(by rw [length_encodeArithProgs]; omega) = (L[q]'hq).step ∧
    (encodeArithProgs L)[3 * q + 2]'(by rw [length_encodeArithProgs]; omega) = (L[q]'hq).count :=
  getElem_encodeArithProgs L q hq

/-! ## Specification and Realization of `coversToPackedBoolProg` -/

/-- Exact specification of `coversToPackedBoolProg ((n, w), m)` on a state containing `m` encoded
arithmetic progressions at addresses `4 .. 4 + 3 * m - 1`. -/
theorem coversToPackedBoolProg_spec {w n m : ℕ} {s : Memory.State}
    (hw2 : 2 ≤ w) (hfrontM : 4 + 3 * m ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hfitF : Fits w (s.frontier + packedWords n 1 w + 2))
    (haps : ∀ idx < m,
      let st := s.mem (4 + 3 * idx)
      let sp := s.mem (4 + 3 * idx + 1)
      let cn := s.mem (4 + 3 * idx + 2)
      cn ≠ 0 → 1 ≤ st ∧ (sp = 0 → st ≤ n) ∧ (sp ≠ 0 → st + (cn - 1) * sp ≤ n)) :
    let outPtr := (Memory.spec w).clientResult s (coversToPackedBoolProg ((n, w), m))
    let s' := (Memory.spec w).clientState s (coversToPackedBoolProg ((n, w), m))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (coversToPackedBoolProg ((n, w), m))) ∧
    memoryCost (coversToPackedBoolProg ((n, w), m)) s ≤
      packedWords n 1 w + 1 + 5 * m +
        2 * ((List.range m).map fun idx ↦
          setAPBitsWork (((s.frontier, w), (s.mem (4 + 3 * idx), s.mem (4 + 3 * idx + 1))),
            s.mem (4 + 3 * idx + 2))).sum ∧
    outPtr = s.frontier ∧
    s'.frontier = s.frontier + packedWords n 1 w ∧
    ∀ pos < n,
      readPacked outPtr 1 w s'.mem pos = 1 ↔
        ∃ idx < m, pos + 1 ∈ (ArithProg.mk (s.mem (4 + 3 * idx)) (s.mem (4 + 3 * idx + 1))
          (s.mem (4 + 3 * idx + 2))).toFinset := by
  have hw : 0 < w := by omega
  set outPtr := s.frontier
  set nW := (n + w - 1) / w + 2
  have hnW : nW = packedWords n 1 w := by unfold packedWords; simp [nW]
  set s1 := (Memory.spec 0).clientState s (Memory.alloc nW)
  have hs1_res : (Memory.spec 0).clientResult s (Memory.alloc nW) = outPtr := rfl
  have hs1_fr : s1.frontier = outPtr + packedWords n 1 w := by
    change outPtr + nW = _; rw [hnW]
  have hs1_pres : ∀ a < outPtr, s1.mem a = s.mem a := fun a ha ↦ by
    change clear s.mem outPtr nW a = s.mem a; unfold clear; split_ifs <;> omega
  have hs1_zero : ∀ q < packedWords n 1 w, s1.mem (outPtr + q) = 0 := fun q hq ↦ by
    change clear s.mem outPtr nW (outPtr + q) = 0; unfold clear; rw [hnW]; split_ifs <;> omega
  have hs1_wf : Memory.WellFormed w s1 := by
    refine ⟨hfitF.of_le (by rw [hs1_fr]; omega), fun a ↦ ?_⟩
    change Fits w (clear s.mem outPtr nW a); unfold clear; split_ifs
    · exact Nat.two_pow_pos w
    · exact hwf.2 a
  have hloop : ∀ rem idx (sc : Memory.State), idx + rem = m →
      sc.frontier = outPtr + packedWords n 1 w → Memory.WellFormed w sc →
      (∀ a < outPtr, sc.mem a = s.mem a) →
      (∀ pos < n, (sc.mem (outPtr + pos / w)).testBit (pos % w) =
        decide (∃ j < idx, pos + 1 ∈ (ArithProg.mk (s.mem (4 + 3 * j)) (s.mem (4 + 3 * j + 1))
          (s.mem (4 + 3 * j + 2))).toFinset)) →
      let p := iterate coversToBoolStep ((4, outPtr), w) rem idx
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 5 * rem +
        2 * (((List.range rem).map (idx + ·)).map fun j ↦
          setAPBitsWork (((outPtr, w), (s.mem (4 + 3 * j), s.mem (4 + 3 * j + 1))),
            s.mem (4 + 3 * j + 2))).sum ∧
      sEnd.frontier = outPtr + packedWords n 1 w ∧
      ∀ pos < n, (sEnd.mem (outPtr + pos / w)).testBit (pos % w) =
        decide (∃ j < m, pos + 1 ∈ (ArithProg.mk (s.mem (4 + 3 * j)) (s.mem (4 + 3 * j + 1))
          (s.mem (4 + 3 * j + 2))).toFinset) := by
    intro rem; induction rem with
    | zero =>
      intro idx sc hidx hfr _ _ hbits
      have him : idx = m := by omega
      subst him
      exact ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure], hfr, hbits⟩
    | succ rem ih =>
      intro idx sc hidx hfr hwf' hpre hbits
      have hidx_lt : idx < m := by omega
      have hr0 : sc.mem (4 + 3 * idx) = s.mem (4 + 3 * idx) := hpre _ (by omega)
      have hr1 : sc.mem (4 + 3 * idx + 1) = s.mem (4 + 3 * idx + 1) := hpre _ (by omega)
      have hr2 : sc.mem (4 + 3 * idx + 2) = s.mem (4 + 3 * idx + 2) := hpre _ (by omega)
      set st := s.mem (4 + 3 * idx)
      set sp := s.mem (4 + 3 * idx + 1)
      set cn := s.mem (4 + 3 * idx + 2)
      have hset := setAPBitsProg_spec (w := w) (n := n) (outPtr := outPtr)
        (start := st) (step := sp) (count := cn) (s := sc) hw2 (by omega) hwf' (haps idx hidx_lt)
      set sNext := (Memory.spec 0).clientState sc (setAPBitsProg (((outPtr, w), (st, sp)), cn))
      have hwf_next : Memory.WellFormed w sNext :=
        wellFormed_clientState hwf' hset.1
      have hhv : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc (coversToBoolStep (((4, outPtr), w), idx))) := by
        unfold coversToBoolStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        rw [hr0]
        refine validHistory_read_bind (by omega) ?_
        rw [hr1]
        refine validHistory_read_bind (by omega) ?_
        rw [hr2]
        exact validHistory_bind_step hset.1 (validHistory_pure w _ _)
      have hst : (Memory.spec 0).clientState sc (coversToBoolStep (((4, outPtr), w), idx)) =
          sNext := by
        unfold coversToBoolStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hr0,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hr1,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hr2,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sc (coversToBoolStep (((4, outPtr), w), idx)) =
          idx + 1 := by
        unfold coversToBoolStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hr0,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hr1,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hr2,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost (coversToBoolStep (((4, outPtr), w), idx)) sc ≤
          5 + 2 * setAPBitsWork (((outPtr, w), (st, sp)), cn) := by
        unfold coversToBoolStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hr0,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hr1,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hr2,
          memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have := hset.2.1; omega
      have ih' := ih (idx + 1) sNext (by omega) (hset.2.2.1.trans hfr) hwf_next
        (fun a ha ↦ (hset.2.2.2.1 a (Or.inl ha)).trans (hpre a ha))
        (fun pos hpos ↦ by
          rw [hset.2.2.2.2 pos hpos, hbits pos hpos]
          apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨j, hj, hm⟩ | hm)
            · exact ⟨j, by omega, hm⟩
            · exact ⟨idx, by omega, hm⟩
          · rintro ⟨j, hj, hm⟩
            by_cases hji : j = idx
            · exact Or.inr (by subst hji; exact hm)
            · exact Or.inl ⟨j, by omega, hm⟩)
      have hsplit : (List.range (rem + 1)).map (idx + ·) =
          idx :: (List.range rem).map (idx + 1 + ·) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
      rw [show iterate coversToBoolStep ((4, outPtr), w) (rem + 1) idx =
            coversToBoolStep (((4, outPtr), w), idx) >>=
              iterate coversToBoolStep ((4, outPtr), w) rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hst, hres, hsplit, List.map_cons, List.sum_cons]
           dsimp only [st, sp, cn] at hcost
           have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.1,
        fun pos hpos ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2 pos hpos⟩
  have hL := hloop m 0 s1 (Nat.zero_add _) hs1_fr hs1_wf hs1_pres (fun pos hpos ↦ by
    have hq : pos / w < packedWords n 1 w := by
      have := wordOffset_lt_packedWords (N := n) (k := 1) (w := w) hw hpos
      rwa [wordOffset_eq_mul_div hw, Nat.mul_one] at this
    rw [hs1_zero _ hq]; simp)
  have hres_all : (Memory.spec w).clientResult s (coversToPackedBoolProg ((n, w), m)) = outPtr := by
    rw [clientResult_width]; unfold coversToPackedBoolProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, hs1_res, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
  have hst_all : (Memory.spec w).clientState s (coversToPackedBoolProg ((n, w), m)) =
      (Memory.spec 0).clientState s1 (iterate coversToBoolStep ((4, outPtr), w) m 0) := by
    rw [clientState_width]; unfold coversToPackedBoolProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, hs1_res, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
  refine ⟨?_, ?_, hres_all, ?_, ?_⟩
  · unfold coversToPackedBoolProg; dsimp only
    refine validHistory_bind_step (validHistory_alloc (show Fits w (s.frontier + nW) from
      hfitF.of_le (by rw [hnW]; omega))) ?_
    rw [hs1_res]
    exact validHistory_bind_step hL.1 (validHistory_pure w _ _)
  · unfold coversToPackedBoolProg; dsimp only
    rw [memoryCost_bind', memoryCost_alloc, hs1_res, memoryCost_bind', memoryCost_pure,
      Nat.add_zero]
    have h1 := hL.2.1
    simp only [Nat.zero_add, List.map_id'] at h1
    change (nW + 1) + memoryCost _ s1 ≤ _
    rw [hnW]; omega
  · rw [hst_all, hL.2.2.1]
  · intro pos hpos
    rw [hres_all, hst_all, readPacked_one_eq hw, hL.2.2.2 pos hpos]
    simp

/-- Uniform `Realizes .exact` certificate for `coversToPackedBoolProg`. -/
theorem realizes_coversToPackedBoolProg :
    Realizes .exact coversToPackedBoolProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((n, ww), m) := d
        2 ≤ w ∧ ww = w ∧ 1 ≤ n ∧
        4 + 3 * m ≤ s.frontier ∧
        Fits w (s.frontier + packedWords n 1 w + 2) ∧
        Fits w (n + w + 2) ∧
        ∀ idx < m,
          let st := s.mem (4 + 3 * idx)
          let sp := s.mem (4 + 3 * idx + 1)
          let cn := s.mem (4 + 3 * idx + 2)
          cn ≠ 0 → 1 ≤ st ∧ (sp = 0 → st ≤ n) ∧ (sp ≠ 0 → st + (cn - 1) * sp ≤ n))
      (fun d s ↦
        let ((_, w), m) := d
        m + ((List.range m).map fun idx ↦
          setAPBitsWork (((s.frontier, w), (s.mem (4 + 3 * idx), s.mem (4 + 3 * idx + 1))),
            s.mem (4 + 3 * idx + 2))).sum) := by
  unfold coversToPackedBoolProg coversToBoolStep
  realize [realizes_setAPBitsProg]
  all_goals
    try (
      rcases d with ⟨⟨n, ww⟩, m⟩
      rcases h with ⟨hw2, hw_eq, hn1, hfrontM, hfitF, hfitN, _⟩
      subst ww
      dsimp only
      have h4 : 4 ≤ 2 ^ w :=
        le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
      first
        | exact hfitN.of_le (by omega)
        | exact hfitF.of_le (by unfold packedWords; rw [Nat.mul_one]; omega)
        | omega)
  · -- Loop safety
    rcases d with ⟨⟨n, ww⟩, m⟩
    rcases h with ⟨hw2, hw_eq, hn1, hfrontM, hfitF, hfitN, haps⟩
    subst ww
    dsimp only
    have hw : 0 < w := by omega
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    set nW := (n + w - 1) / w + 2
    set s1 := (Memory.spec 0).clientState s (Memory.alloc nW)
    have hnW : nW = packedWords n 1 w := by unfold packedWords; simp [nW]
    have hs1_fr : s1.frontier = s.frontier + packedWords n 1 w := by
      change s.frontier + nW = _; rw [hnW]
    have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := fun a ha ↦ by
      change clear s.mem s.frontier nW a = s.mem a; unfold clear; split_ifs <;> omega
    have hs1_wf : Memory.WellFormed w s1 := by
      refine ⟨hfitF.of_le (by rw [hs1_fr]; omega), fun a ↦ ?_⟩
      change Fits w (clear s.mem s.frontier nW a); unfold clear; split_ifs
      · exact Nat.two_pow_pos w
      · exact hmem.2 a
    apply iterationSafe_of_stepInv (I := fun rem (idx : ℕ) sc ↦
      idx + rem = m ∧ sc.frontier = s.frontier + packedWords n 1 w ∧
      Memory.WellFormed w sc ∧ (∀ a < s.frontier, sc.mem a = s.mem a))
    · intro rem idx sc ⟨hidx, hfr, hwf', hpre⟩
      have hidx_lt : idx < m := by omega
      have hr0 : sc.mem (4 + 3 * idx) = s.mem (4 + 3 * idx) := hpre _ (by omega)
      have hr1 : sc.mem (4 + 3 * idx + 1) = s.mem (4 + 3 * idx + 1) := hpre _ (by omega)
      have hr2 : sc.mem (4 + 3 * idx + 2) = s.mem (4 + 3 * idx + 2) := hpre _ (by omega)
      have hset := setAPBitsProg_spec (w := w) (n := n) (outPtr := s.frontier)
        (start := s.mem (4 + 3 * idx)) (step := s.mem (4 + 3 * idx + 1))
        (count := s.mem (4 + 3 * idx + 2)) (s := sc) hw2 (by omega) hwf' (haps idx hidx_lt)
      have hwf_next := wellFormed_clientState hwf' hset.1
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hr0, hr1, hr2]
        refine ⟨⟨hfitF.of_le (by omega), hfitF.of_le (by omega)⟩,
          ⟨hfitF.of_le (by omega), hfitF.of_le (by omega)⟩,
          ⟨hfitF.of_le (by omega), hfitF.of_le (by omega)⟩,
          ⟨hw2, rfl, fun hcn ↦ ?_⟩, hfitF.of_le (by omega)⟩
        obtain ⟨hs1, hsp0, hspN⟩ := haps idx hidx_lt hcn
        refine ⟨hs1, fun h0 ↦ ?_, fun hne ↦ ?_⟩
        · have hle := hsp0 h0
          have hq : (s.mem (4 + 3 * idx) - 1) / w < packedWords n 1 w := by
            have := wordOffset_lt_packedWords (N := n) (k := 1) (w := w)
              (idx := s.mem (4 + 3 * idx) - 1) hw (by omega)
            rwa [wordOffset_eq_mul_div hw, Nat.mul_one] at this
          exact hfitF.of_le (by omega)
        · have hle := hspN hne
          have hq : (s.mem (4 + 3 * idx) - 1 + (s.mem (4 + 3 * idx + 2) - 1) *
              s.mem (4 + 3 * idx + 1)) / w < packedWords n 1 w := by
            have := wordOffset_lt_packedWords (N := n) (k := 1) (w := w)
              (idx := s.mem (4 + 3 * idx) - 1 + (s.mem (4 + 3 * idx + 2) - 1) *
                s.mem (4 + 3 * idx + 1))
              hw (by omega)
            rwa [wordOffset_eq_mul_div hw, Nat.mul_one] at this
          exact ⟨hfitF.of_le (by omega), hfitN.of_le (by omega)⟩
      · have hst_eq : (Memory.spec 0).clientState sc (do
            let st ← Memory.read (4 + 3 * idx)
            let sp ← Memory.read (4 + 3 * idx + 1)
            let cn ← Memory.read (4 + 3 * idx + 2)
            setAPBitsProg (((s.frontier, w), (st, sp)), cn)
            pure (idx + 1)) =
            (Memory.spec 0).clientState sc (setAPBitsProg (((s.frontier, w),
              (s.mem (4 + 3 * idx), s.mem (4 + 3 * idx + 1))), s.mem (4 + 3 * idx + 2))) := by
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hr0,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hr1,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hr2,
            StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        simp only [StateTransitionSpec.clientResult_bind, clientResult_read,
          StateTransitionSpec.clientResult_pure]
        rw [hst_eq]
        exact ⟨by omega, hset.2.2.1.trans hfr, hwf_next,
          fun a ha ↦ (hset.2.2.2.1 a (Or.inl ha)).trans (hpre a ha)⟩
    · exact ⟨Nat.zero_add _, hs1_fr, hs1_wf, hs1_pres⟩
  · -- Work bound
    rcases d with ⟨⟨n, ww⟩, m⟩
    rcases h with ⟨hw2, hw_eq, hn1, hfrontM, hfitF, hfitN, haps⟩
    subst ww
    dsimp only
    set nW := (n + w - 1) / w + 2
    set s1 := (Memory.spec 0).clientState s (Memory.alloc nW)
    have hnW : nW = packedWords n 1 w := by unfold packedWords; simp [nW]
    have hs1_fr : s1.frontier = s.frontier + packedWords n 1 w := by
      change s.frontier + nW = _; rw [hnW]
    have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := fun a ha ↦ by
      change clear s.mem s.frontier nW a = s.mem a; unfold clear; split_ifs <;> omega
    have hs1_wf : Memory.WellFormed w s1 := by
      refine ⟨hfitF.of_le (by rw [hs1_fr]; omega), fun a ↦ ?_⟩
      change Fits w (clear s.mem s.frontier nW a); unfold clear; split_ifs
      · exact Nat.two_pow_pos w
      · exact hmem.2 a
    have hwk : ∀ rem idx (sc : Memory.State), idx + rem = m →
        sc.frontier = s.frontier + packedWords n 1 w → Memory.WellFormed w sc →
        (∀ a < s.frontier, sc.mem a = s.mem a) →
        iterationWork
          (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ do
            let st ← Memory.read (p.1.1.1 + 3 * p.2)
            let sp ← Memory.read (p.1.1.1 + 3 * p.2 + 1)
            let cn ← Memory.read (p.1.1.1 + 3 * p.2 + 2)
            setAPBitsProg (((p.1.1.2, p.1.2), (st, sp)), cn)
            pure (p.2 + 1))
          (fun x s_1 ↦ setAPBitsWork (((s.frontier, w),
            (s_1.mem (4 + 3 * x.2), s_1.mem (4 + 3 * x.2 + 1))),
            s_1.mem (4 + 3 * x.2 + 2)))
          ((4, s.frontier), w) rem idx sc ≤
          rem + (((List.range rem).map (idx + ·)).map fun j ↦
            setAPBitsWork (((s.frontier, w), (s.mem (4 + 3 * j), s.mem (4 + 3 * j + 1))),
              s.mem (4 + 3 * j + 2))).sum := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ _ _; simp [iterationWork]
      | succ rem ih =>
        intro idx sc hidx hfr hwf' hpre
        have hr0 : sc.mem (4 + 3 * idx) = s.mem (4 + 3 * idx) := hpre _ (by omega)
        have hr1 : sc.mem (4 + 3 * idx + 1) = s.mem (4 + 3 * idx + 1) := hpre _ (by omega)
        have hr2 : sc.mem (4 + 3 * idx + 2) = s.mem (4 + 3 * idx + 2) := hpre _ (by omega)
        have hset := setAPBitsProg_spec (w := w) (n := n) (outPtr := s.frontier)
          (start := s.mem (4 + 3 * idx)) (step := s.mem (4 + 3 * idx + 1))
          (count := s.mem (4 + 3 * idx + 2)) (s := sc) hw2 (by omega) hwf' (haps idx (by omega))
        have hwf_next := wellFormed_clientState hwf' hset.1
        have hst_eq : (Memory.spec 0).clientState sc (do
              let st ← Memory.read (4 + 3 * idx)
              let sp ← Memory.read (4 + 3 * idx + 1)
              let cn ← Memory.read (4 + 3 * idx + 2)
              setAPBitsProg (((s.frontier, w), (st, sp)), cn)
              pure (idx + 1)) =
            (Memory.spec 0).clientState sc (setAPBitsProg (((s.frontier, w),
              (s.mem (4 + 3 * idx), s.mem (4 + 3 * idx + 1))), s.mem (4 + 3 * idx + 2))) := by
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hr0,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hr1,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hr2,
            StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        have hres_eq : (Memory.spec 0).clientResult sc (do
              let st ← Memory.read (4 + 3 * idx)
              let sp ← Memory.read (4 + 3 * idx + 1)
              let cn ← Memory.read (4 + 3 * idx + 2)
              setAPBitsProg (((s.frontier, w), (st, sp)), cn)
              pure (idx + 1)) = idx + 1 := by
          simp only [StateTransitionSpec.clientResult_bind, clientResult_read,
            StateTransitionSpec.clientResult_pure]
        have hsplit : (List.range (rem + 1)).map (idx + ·) =
            idx :: (List.range rem).map (idx + 1 + ·) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
        simp only [iterationWork, hr0, hr1, hr2]
        rw [hst_eq, hres_eq, hsplit, List.map_cons, List.sum_cons]
        have ih' := ih (idx + 1) _ (by omega) (hset.2.2.1.trans hfr) hwf_next
          (fun a ha ↦ (hset.2.2.2.1 a (Or.inl ha)).trans (hpre a ha))
        omega
    have h0 := hwk m 0 s1 (Nat.zero_add _) hs1_fr hs1_wf hs1_pres
    simp only [Nat.zero_add, List.map_id'] at h0
    exact h0

/-- **Section 1 Packed Boolean Conversion (`main.tex:113`)**:
There exists a fixed width-blind standard Word RAM program (`Program .standard r`,
`¬prog.ReadsWidth`) and a universal constant `C` such that for every `n ≥ 1`, every machine word
width `w ≥ Nat.log 2 n + 6`, and every dyadic representation `aps : List ArithProg` of a subset of
`[1 .. n]` with `aps.length ≤ 2 * (Nat.log 2 n + 1)` and total span `≤ 4 * n`, running `prog` on
`[n, w, aps.length] ++ encodeArithProgs aps` halts in `O(n / max 1 (Nat.log 2 n))` Word RAM steps,
returning a pointer `outPtr` to a 1-bit-per-entry packed Boolean array of `packedWords n 1 w` words
in final memory `y.mem` such that for every `ℓ ∈ [1 .. n]`,
`readPacked outPtr 1 w y.mem (ℓ - 1) = 1 ↔ ∃ ap ∈ aps, ℓ ∈ ap.toFinset`. -/
theorem covers_to_packed_bool_array :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (n w : ℕ) (aps : List ArithProg),
        1 ≤ n → Nat.log 2 n + 6 ≤ w →
        aps.length ≤ 2 * (Nat.log 2 n + 1) →
        (∀ ap ∈ aps, ap.start ≤ n ∧ ap.step ≤ n ∧ ap.count ≤ n ∧
          (ap.count ≠ 0 → 1 ≤ ap.start ∧ (ap.step = 0 → ap.start ≤ n) ∧
            (ap.step ≠ 0 → ap.start + (ap.count - 1) * ap.step ≤ n))) →
        (aps.map fun ap ↦
          if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step).sum ≤ 4 * n →
        ∃ y steps outPtr,
          Runs w prog (State.init ([n, w, aps.length] ++ encodeArithProgs aps)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt outPtr ∧
          (∀ ℓ, 1 ≤ ℓ → ℓ ≤ n →
            (readPacked outPtr 1 w y.mem (ℓ - 1) = 1 ↔ ∃ ap ∈ aps, ℓ ∈ ap.toFinset)) ∧
          steps + 1 ≤ C * (n / max 1 (Nat.log 2 n) + 1) := by
  obtain ⟨r, C, pc, prog, hnw, frontier, _, hrun⟩ :=
    realizes_coversToPackedBoolProg.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C * 600 + 2, pc, prog, hnw, fun n w aps hn hw haps_len haps_ok hspan ↦ ?_⟩
  set words : List ℕ := [n, w, aps.length] ++ encodeArithProgs aps
  set s0 := Memory.State.init words
  have hwords_len : words.length = 3 + 3 * aps.length := by
    simp [words, length_encodeArithProgs]; omega
  have hs0_fr : s0.frontier = 4 + 3 * aps.length := by
    simp [s0, Memory.State.init, hwords_len]; omega
  have h2pow_n : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hpow_le_w : 2 ^ (Nat.log 2 n + 6) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hpow_split : 2 ^ (Nat.log 2 n + 6) = 32 * 2 ^ (Nat.log 2 n + 1) := by
    rw [show Nat.log 2 n + 6 = (Nat.log 2 n + 1) + 5 by omega, Nat.pow_add]; ring
  have h2n_lt : 2 * n + 6 * w + 12 < 2 ^ w := by
    have h1 : 32 * n < 2 ^ w := by omega
    have h3 : 2 ^ w = 2 * 2 ^ (w - 1) := by
      have : w = (w - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    by_cases hw8 : 8 ≤ w
    · have hhalf : 6 * w + 12 ≤ 2 ^ (w - 1) := by
        have hgo : ∀ m, 7 ≤ m → 6 * (m + 1) + 12 ≤ 2 ^ m := by
          intro m hm; induction m with
          | zero => omega
          | succ m ihm =>
            by_cases h7 : m < 7
            · have hm6 : m = 6 := by omega
              subst hm6; decide
            · have := ihm (by omega); rw [Nat.pow_succ]; omega
        have := hgo (w - 1) (by omega)
        rwa [show w - 1 + 1 = w by omega] at this
      omega
    · have hw67 : w = 6 ∨ w = 7 := by omega
      rcases hw67 with rfl | rfl
      · have hlog0 : Nat.log 2 n = 0 := by omega
        have hn1 : n < 2 := by
          have := h2pow_n; rw [hlog0] at this; exact this
        omega
      · have hlog1 : Nat.log 2 n ≤ 1 := by omega
        have hn4 : n < 4 := by
          have : 2 ^ (Nat.log 2 n + 1) ≤ 4 :=
            (Nat.pow_le_pow_right (by decide) (by omega)).trans (show 2 ^ 2 = 4 by decide).le
          omega
        omega
  have hmem_enc : ∀ idx (hidx : idx < aps.length),
      s0.mem (4 + 3 * idx) = (aps[idx]'hidx).start ∧
      s0.mem (4 + 3 * idx + 1) = (aps[idx]'hidx).step ∧
      s0.mem (4 + 3 * idx + 2) = (aps[idx]'hidx).count := by
    intro idx hidx
    have hget := encodeArithProgs_getElem_aux aps idx hidx
    have hmem_at : ∀ j (hj : j < 3 * aps.length),
        s0.mem (4 + j) = (encodeArithProgs aps)[j]'(by rw [length_encodeArithProgs]; exact hj) := by
      intro j hj
      have hinit_mem : ∀ (L : List ℕ) (a : ℕ), (Memory.State.init L).mem (a + 1) = L.getD a 0 :=
        fun _ _ ↦ rfl
      dsimp only [s0]
      rw [show 4 + j = (3 + j) + 1 by omega, hinit_mem, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hwords_len]; omega)]
      simp only [Option.getD_some, words, List.cons_append, List.nil_append]
      calc (n :: w :: aps.length :: encodeArithProgs aps)[3 + j]'(by
            simp [length_encodeArithProgs]; omega)
          = (n :: w :: aps.length :: encodeArithProgs aps)[j + 3]'(by
            simp [length_encodeArithProgs]; omega) := by congr 1; omega
        _ = (encodeArithProgs aps)[j]'(by rw [length_encodeArithProgs]; exact hj) := rfl
    have h1 := hmem_at (3 * idx) (by omega)
    have h2 : s0.mem (4 + 3 * idx + 1) =
        (encodeArithProgs aps)[3 * idx + 1]'(by rw [length_encodeArithProgs]; omega) := by
      rw [show 4 + 3 * idx + 1 = 4 + (3 * idx + 1) by omega]; exact hmem_at _ (by omega)
    have h3 : s0.mem (4 + 3 * idx + 2) =
        (encodeArithProgs aps)[3 * idx + 2]'(by rw [length_encodeArithProgs]; omega) := by
      rw [show 4 + 3 * idx + 2 = 4 + (3 * idx + 2) by omega]; exact hmem_at _ (by omega)
    exact ⟨h1.trans hget.1, h2.trans hget.2.1, h3.trans hget.2.2⟩
  have hfit_len : Fits w (words.length + 1) := by unfold Fits; rw [hwords_len]; omega
  have hin : InputFits w words := by
    refine ⟨hfit_len.of_le (by omega), fun x hx ↦ ?_⟩
    simp only [words, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    · unfold Fits; omega
    · unfold Fits; omega
    · unfold Fits; omega
    · rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [length_encodeArithProgs] at hj
      have hq : j / 3 < aps.length := by omega
      have hok := haps_ok (aps[j / 3]'hq) (List.getElem_mem hq)
      obtain ⟨h0, h1, h2⟩ := encodeArithProgs_getElem_aux aps (j / 3) hq
      have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      have hle_n : (encodeArithProgs aps)[j]'(by rw [length_encodeArithProgs]; exact hj) ≤ n := by
        rcases hmod with hm | hm | hm
        · calc (encodeArithProgs aps)[j]'(by rw [length_encodeArithProgs]; exact hj)
              = (encodeArithProgs aps)[3 * (j / 3)]'(by rw [length_encodeArithProgs]; omega) := by
                congr 1; omega
            _ = (aps[j / 3]'hq).start := h0
            _ ≤ n := hok.1
        · calc (encodeArithProgs aps)[j]'(by rw [length_encodeArithProgs]; exact hj)
              = (encodeArithProgs aps)[3 * (j / 3) + 1]'(by
                  rw [length_encodeArithProgs]; omega) := by
                congr 1; omega
            _ = (aps[j / 3]'hq).step := h1
            _ ≤ n := hok.2.1
        · calc (encodeArithProgs aps)[j]'(by rw [length_encodeArithProgs]; exact hj)
              = (encodeArithProgs aps)[3 * (j / 3) + 2]'(by
                  rw [length_encodeArithProgs]; omega) := by
                congr 1; omega
            _ = (aps[j / 3]'hq).count := h2
            _ ≤ n := hok.2.2.1
      unfold Fits; omega
  have hwf0 : Memory.WellFormed w s0 := Memory.wellFormed_init hin hfit_len
  have hfitF : Fits w (s0.frontier + packedWords n 1 w + 2) := by
    unfold Fits packedWords; rw [hs0_fr]
    have : (n * 1 + w - 1) / w ≤ n + 1 := by
      have : (n + w - 1) / w ≤ n / w + 1 := by
        have h1 := Nat.div_add_mod n w
        have hm := Nat.mod_lt n (show 0 < w by omega)
        have hlt : w * ((n + w - 1) / w) < w * (n / w + 2) := by
          have := Nat.mul_div_le (n + w - 1) w
          rw [Nat.mul_add]; omega
        have := (Nat.mul_lt_mul_left (show 0 < w by omega)).mp hlt; omega
      have := Nat.div_le_self n w; simp; omega
    omega
  have haps_s0 : ∀ idx < aps.length,
      let st := s0.mem (4 + 3 * idx)
      let sp := s0.mem (4 + 3 * idx + 1)
      let cn := s0.mem (4 + 3 * idx + 2)
      cn ≠ 0 → 1 ≤ st ∧ (sp = 0 → st ≤ n) ∧ (sp ≠ 0 → st + (cn - 1) * sp ≤ n) := by
    intro idx hidx
    obtain ⟨h0, h1, h2⟩ := hmem_enc idx hidx
    dsimp only; rw [h0, h1, h2]
    exact (haps_ok _ (List.getElem_mem hidx)).2.2.2
  have hspec := coversToPackedBoolProg_spec (w := w) (n := n) (m := aps.length) (s := s0)
    (by omega) (by rw [hs0_fr]) hwf0 hfitF haps_s0
  have hlayout : ∀ i : Fin (WordEncoding.width ((ℕ × ℕ) × ℕ)),
      words.getD i.val 0 = WordEncoding.encode ((n, w), aps.length) i := by
    intro i; fin_cases i <;> rfl
  obtain ⟨y, steps, hruns, hhalt, hmem_y, _, htime⟩ :=
    hrun w ((n, w), aps.length) words hlayout
      (show WordEncoding.width ((ℕ × ℕ) × ℕ) ≤ words.length by
        change 3 ≤ words.length; omega)
      hfit_len hin
      ⟨by omega, rfl, hn, by rw [hs0_fr], hfitF, by unfold Fits; omega, haps_s0⟩ hspec.1
  have hout_eq : WordEncoding.encode ((Memory.spec w).clientResult s0
      (coversToPackedBoolProg ((n, w), aps.length))) (0 : Fin 1) = s0.frontier := by
    rw [hspec.2.2.1]; rfl
  rw [hout_eq] at hhalt
  refine ⟨y, steps, s0.frontier, hruns, hhalt, ?_, ?_⟩
  · intro ℓ hℓ1 hℓn
    have hymem : y.mem = ((Memory.spec w).clientState s0
        (coversToPackedBoolProg ((n, w), aps.length))).mem := by
      have := congrArg Memory.State.mem hmem_y; exact this
    rw [hymem]
    have hbit := hspec.2.2.2.2 (ℓ - 1) (by omega)
    rw [hspec.2.2.1, show ℓ - 1 + 1 = ℓ by omega] at hbit
    rw [hbit]
    constructor
    · rintro ⟨idx, hidx, hm⟩
      obtain ⟨h0, h1, h2⟩ := hmem_enc idx hidx
      rw [h0, h1, h2] at hm
      exact ⟨aps[idx]'hidx, List.getElem_mem hidx, hm⟩
    · rintro ⟨ap, hap, hm⟩
      rw [List.mem_iff_getElem] at hap
      obtain ⟨idx, hidx, rfl⟩ := hap
      obtain ⟨h0, h1, h2⟩ := hmem_enc idx hidx
      exact ⟨idx, hidx, by rw [h0, h1, h2]; exact hm⟩
  · -- Time bound: `O(n / max 1 (Nat.log 2 n))` uniformly in `w ≥ Nat.log 2 n + 6`.
    set workSum := ((List.range aps.length).map fun idx ↦
      setAPBitsWork (((s0.frontier, w), (s0.mem (4 + 3 * idx), s0.mem (4 + 3 * idx + 1))),
        s0.mem (4 + 3 * idx + 2))).sum
    have hwork_le : workSum ≤ 4 * n / w + aps.length * (Nat.log 2 n + 4) := by
      have hterm : ∀ idx (hidx : idx < aps.length),
          setAPBitsWork (((s0.frontier, w), (s0.mem (4 + 3 * idx), s0.mem (4 + 3 * idx + 1))),
            s0.mem (4 + 3 * idx + 2)) ≤
            (let ap := aps[idx]'hidx
             (if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step) / w +
               Nat.log 2 n + 3) := by
        intro idx hidx
        obtain ⟨h0, h1, h2⟩ := hmem_enc idx hidx
        rw [h0, h1, h2]
        exact setAPBitsWork_le (by omega) hn (haps_ok _ (List.getElem_mem hidx)).2.2.2
      have hlist_le : workSum ≤
          (aps.map fun ap ↦
            (if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step) / w +
              (Nat.log 2 n + 3)).sum := by
        have hgo : ∀ (L : List ArithProg) (f g : ℕ → ℕ),
            (∀ i (hi : i < L.length), f i ≤ g i) →
            ((List.range L.length).map f).sum ≤ ((List.range L.length).map g).sum := by
          intro L f g hfg
          have hsub : ∀ k, (∀ i < k, f i ≤ g i) →
              ((List.range k).map f).sum ≤ ((List.range k).map g).sum := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ihk =>
              intro h; rw [List.range_succ, List.map_append, List.sum_append, List.map_append,
                List.sum_append, List.map_singleton, List.map_singleton, List.sum_singleton,
                List.sum_singleton]
              have h1 := ihk (fun i hi ↦ h i (by omega))
              have h2 := h k (by omega)
              omega
          exact hsub L.length hfg
        have hstep1 := hgo aps
          (fun idx ↦ setAPBitsWork (((s0.frontier, w),
            (s0.mem (4 + 3 * idx), s0.mem (4 + 3 * idx + 1))), s0.mem (4 + 3 * idx + 2)))
          (fun idx ↦ if h : idx < aps.length then
            let ap := aps[idx]'h
            (if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step) / w +
              (Nat.log 2 n + 3) else 0)
          (fun i hi ↦ by simp only [hi, ↓reduceDIte]; have := hterm i hi; omega)
        have hmap_eq : ((List.range aps.length).map fun idx ↦
            if h : idx < aps.length then
              let ap := aps[idx]'h
              (if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step) / w +
                (Nat.log 2 n + 3) else 0) =
            (aps.map fun ap ↦
              (if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step) / w +
                (Nat.log 2 n + 3)) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.length_map, List.length_range] at hi1
            simp [hi1]
        rw [hmap_eq] at hstep1; exact hstep1
      have hsplit_sum : ∀ (L : List ArithProg) (c : ℕ),
          (L.map fun ap ↦
            (if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step) / w + c).sum =
          ((L.map fun ap ↦
            if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step).map (· / w)).sum +
            L.length * c := by
        intro L c; induction L with
        | nil => simp
        | cons x tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
          rw [Nat.add_one_mul]; omega
      rw [hsplit_sum] at hlist_le
      have hdiv_s := div_sum_le_sum_div w
        (aps.map fun ap ↦ if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step)
      simp only [List.length_map] at hdiv_s
      have hmon : (aps.map fun ap ↦
          if ap.count ≤ 1 ∨ ap.step = 0 then 0 else (ap.count - 1) * ap.step).sum / w ≤
          (4 * n) / w := Nat.div_le_div_right hspan
      have hmul : aps.length * (Nat.log 2 n + 3) + aps.length = aps.length * (Nat.log 2 n + 4) := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      omega
    set L := max 1 (Nat.log 2 n)
    have hL_pos : 0 < L := by positivity
    have hL_le_w : L ≤ w := by dsimp only [L]; omega
    have hlog2_le : (Nat.log 2 n + 1) ^ 2 ≤ 16 * (n / L) + 16 := by
      have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hcub := log_cubed_le_16_two_pow (Nat.log 2 n)
      have h1 : (Nat.log 2 n + 1) ^ 2 * L ≤ 16 * n := by
        have hL_le : L ≤ Nat.log 2 n + 1 := by dsimp only [L]; omega
        calc (Nat.log 2 n + 1) ^ 2 * L
            ≤ (Nat.log 2 n + 1) ^ 2 * (Nat.log 2 n + 1) := Nat.mul_le_mul_left _ hL_le
          _ = (Nat.log 2 n + 1) ^ 3 := by ring
          _ ≤ 16 * 2 ^ Nat.log 2 n := hcub
          _ ≤ 16 * n := Nat.mul_le_mul_left 16 hpow
      have h2 : (Nat.log 2 n + 1) ^ 2 ≤ (16 * n) / L := (Nat.le_div_iff_mul_le hL_pos).mpr h1
      have h3 : (16 * n) / L ≤ 16 * (n / L) + 16 := by
        have hdm := Nat.div_add_mod n L
        have hml := Nat.mod_lt n hL_pos
        have hlt : L * ((16 * n) / L) < L * (16 * (n / L) + 17) := by
          have := Nat.mul_div_le (16 * n) L
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 16, Nat.mul_assoc]; omega
        have := (Nat.mul_lt_mul_left hL_pos).mp hlt; omega
      omega
    have h4n_w : 4 * n / w ≤ 4 * (n / L) + 4 := by
      have h1 : 4 * n / w ≤ 4 * n / L := Nat.div_le_div_left hL_le_w hL_pos
      have hdm := Nat.div_add_mod n L
      have hml := Nat.mod_lt n hL_pos
      have hlt : L * ((4 * n) / L) < L * (4 * (n / L) + 5) := by
        have := Nat.mul_div_le (4 * n) L
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 4, Nat.mul_assoc]; omega
      have := (Nat.mul_lt_mul_left hL_pos).mp hlt; omega
    have hpw_le : packedWords n 1 w ≤ n / L + 3 := by
      unfold packedWords
      have h1 : (n * 1 + w - 1) / w ≤ n / w + 1 := by
        have hdm := Nat.div_add_mod n w
        have hmw := Nat.mod_lt n (show 0 < w by omega)
        have hlt : w * ((n * 1 + w - 1) / w) < w * (n / w + 2) := by
          have := Nat.mul_div_le (n * 1 + w - 1) w
          rw [Nat.mul_add]; omega
        have := (Nat.mul_lt_mul_left (show 0 < w by omega)).mp hlt; omega
      have h2 : n / w ≤ n / L := Nat.div_le_div_left hL_le_w hL_pos
      omega
    have haps_prod : aps.length * (Nat.log 2 n + 4) ≤ 8 * (Nat.log 2 n + 1) ^ 2 := by
      have h1 : aps.length * (Nat.log 2 n + 4) ≤
          (2 * (Nat.log 2 n + 1)) * (4 * (Nat.log 2 n + 1)) :=
        Nat.mul_le_mul haps_len (by omega)
      nlinarith
    have hcost_bound : memoryCost (coversToPackedBoolProg ((n, w), aps.length)) s0 +
        (aps.length + workSum) + 1 ≤ 600 * (n / L + 1) := by
      have hm := hspec.2.1
      have haps_lin : aps.length ≤ 2 * (Nat.log 2 n + 1) ^ 2 := by nlinarith
      omega
    change steps + 1 ≤ C * (memoryCost (coversToPackedBoolProg ((n, w), aps.length)) s0 +
      (aps.length + workSum) + 1) + 1 at htime
    have hmulC := Nat.mul_le_mul_left C hcost_bound
    have hC1 : C * (600 * (n / L + 1)) = (C * 600) * (n / L + 1) := by ring
    have hC2 : (C * 600) * (n / L + 1) + 1 ≤ (C * 600 + 2) * (n / L + 1) := by
      rw [Nat.add_mul]; omega
    omega

end Papers.arxiv_2409_14559

end
