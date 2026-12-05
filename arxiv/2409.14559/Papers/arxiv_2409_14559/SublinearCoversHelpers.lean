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

public import Papers.arxiv_2409_14559.CoverArrayStruct
public import Papers.arxiv_2409_14559.DyadicAPOps
public import Papers.arxiv_2409_14559.PackedPrimitives
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Helper Subroutines for Sublinear-Time Covers (`arXiv:2409.14559`, Section 3)

This module provides the auxiliary Word RAM subroutines and asymptotic inequalities used to assemble
the main sublinear-time cover theorems in `Papers.arxiv_2409_14559.SublinearCovers`:

1. **`mergeShortFlagsIntoAPBufProg`**: merges short-cover Boolean flags `outFlags[1 .. c]` into a
   dyadic AP buffer `apBuf[0 .. logn + 1)` in `O(c * log n)` Word RAM time.
2. **`logBaseProg`**: computes `if σ ≤ 1 then 0 else Nat.log σ n` in `O(log n)` Word RAM time.
3. **`clipAP` / `filterAPsRangeProg`**: clips a packed list of canonical pairwise-disjoint APs at
   `outPtr` to any interval `[lo, hi]` in `O(m)` Word RAM time, used to extract `SCovers(T)` and
   `LCovers(T)` at the exact paper threshold `c = ⌊(1/6) log_σ n⌋`.
4. **`sublinear_nat_le_real_logb`**: certifies that our integer Word RAM time bound
   `n * charBits σ / max 1 (Nat.log 2 n)` is bounded by `4 * (n / Real.logb σ n)` for all
   `2 ≤ n` and `2 ≤ σ`.

## Main definitions

* `Papers.arxiv_2409_14559.mergeShortFlagsIntoAPBufProg`: merges `outFlags[1 .. c]` into `apBuf`.
* `Papers.arxiv_2409_14559.logBaseProg`: Word RAM base-`σ` integer logarithm (`O(log n)` time).
* `Papers.arxiv_2409_14559.clipAP`, `Papers.arxiv_2409_14559.filterAPsRangeProg`: exact interval
  clipping for canonical AP lists.

## Main results

* `Papers.arxiv_2409_14559.mergeShortFlagsIntoAPBufProg_spec`,
  `Papers.arxiv_2409_14559.realizes_mergeShortFlagsIntoAPBufProg`.
* `Papers.arxiv_2409_14559.logBaseProg_spec`, `Papers.arxiv_2409_14559.realizes_logBaseProg`.
* `Papers.arxiv_2409_14559.filterAPsRangeProg_spec`,
  `Papers.arxiv_2409_14559.realizes_filterAPsRangeProg`.
* `Papers.arxiv_2409_14559.sublinear_nat_le_real_logb`: exact comparison to `n / Real.logb σ n`.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## 1. Merging Short-Cover Flags into Dyadic AP Buffer (`mergeShortFlagsIntoAPBufProg`) -/

/-- One step of `mergeShortFlagsIntoAPBufProg`: if `mem (outFlags + i) = 1`, inserts the singleton
AP `⟨i, 0, 1⟩` into `apBuf[0 .. logn + 1)`. -/
def mergeShortFlagStep (p : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  let (((outFlags, apBuf), logn), i) := p
  do
    let flag ← Memory.read (outFlags + i)
    if flag = 1 then
      mergeAPIntoAPBufProg ((apBuf, logn + 1), ((i, 0), 1))
    else pure ()
    pure (i + 1)

/-- Iterates `i = 1 .. c`, merging each short cover flag `outFlags[i] = 1` into `apBuf`. -/
def mergeShortFlagsIntoAPBufProg (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit :=
  let (((outFlags, c), apBuf), logn) := d
  do
    let _ ← iterate mergeShortFlagStep ((outFlags, apBuf), logn) c 1
    pure ()

/-- Full specification of `mergeShortFlagsIntoAPBufProg`: advances `APBufInv` from `0` to `c` in
`O(c * log n)` memory ops while preserving memory outside `[apBuf, apBuf + 3 * (logn + 1))`. -/
theorem mergeShortFlagsIntoAPBufProg_spec
    {T : List ℕ} {w outFlags c apBuf logn : ℕ} {s : Memory.State}
    (hc : c ≤ T.length) (hpow : T.length < 2 ^ (logn + 1))
    (hout_front : outFlags + (c + 1) ≤ s.frontier)
    (hbuf_front : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hdisj : apBuf + 3 * (logn + 1) ≤ outFlags ∨ outFlags + (c + 1) ≤ apBuf)
    (hflags : ∀ i, 1 ≤ i → i ≤ c → s.mem (outFlags + i) = if IsCover (T.take i) T then 1 else 0)
    (hinv0 : APBufInv T apBuf (logn + 1) 0 s.mem)
    (hfitN : Fits w (T.length + 1)) :
    let d := (((outFlags, c), apBuf), logn)
    let s' := (Memory.spec 0).clientState s (mergeShortFlagsIntoAPBufProg d)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (mergeShortFlagsIntoAPBufProg d)) ∧
    memoryCost (mergeShortFlagsIntoAPBufProg d) s ≤ c * (5 * (logn + 1) + 1) ∧
    s'.frontier = s.frontier ∧
    (∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) c s'.mem := by
  have hloop : ∀ rem i (sc : Memory.State), 1 ≤ i → i + rem = c + 1 →
      sc.frontier = s.frontier →
      (∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → sc.mem a = s.mem a) →
      APBufInv T apBuf (logn + 1) (i - 1) sc.mem →
      let p := iterate mergeShortFlagStep ((outFlags, apBuf), logn) rem i
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ rem * (5 * (logn + 1) + 1) ∧
      sEnd.frontier = s.frontier ∧
      (∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → sEnd.mem a = s.mem a) ∧
      APBufInv T apBuf (logn + 1) c sEnd.mem := by
    intro rem; induction rem with
    | zero =>
      intro i sc hi1 hir hfr hpre hinv
      have hic : i - 1 = c := by omega
      rw [hic] at hinv
      exact ⟨validHistory_pure w sc i, by simp [iterate, memoryCost_pure], hfr, hpre, hinv⟩
    | succ rem ih =>
      intro i sc hi1 hir hfr hpre hinv
      have hic : i ≤ c := by omega
      have hflag_eq : sc.mem (outFlags + i) = if IsCover (T.take i) T then 1 else 0 := by
        rw [hpre (outFlags + i) (by rcases hdisj with h | h <;> omega)]
        exact hflags i hi1 hic
      have hres1 : (Memory.spec 0).clientResult sc
          (mergeShortFlagStep (((outFlags, apBuf), logn), i)) = i + 1 := by
        unfold mergeShortFlagStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        split_ifs <;>
          simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      set sNext := (Memory.spec 0).clientState sc
        (mergeShortFlagStep (((outFlags, apBuf), logn), i))
      have hstep : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc (mergeShortFlagStep (((outFlags, apBuf), logn), i))) ∧
          memoryCost (mergeShortFlagStep (((outFlags, apBuf), logn), i)) sc ≤
            5 * (logn + 1) + 1 ∧
          sNext.frontier = s.frontier ∧
          (∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → sNext.mem a = s.mem a) ∧
          APBufInv T apBuf (logn + 1) i sNext.mem := by
        by_cases hcov : IsCover (T.take i) T
        · have hf1 : sc.mem (outFlags + i) = 1 := by simp [hflag_eq, hcov]
          have hset : (ArithProg.mk i 0 1).toFinset =
              (coverLengths T).filter (fun ℓ ↦ i - 1 < ℓ ∧ ℓ ≤ i) := by
            ext x
            rw [ArithProg.toFinset_singleton, Finset.mem_singleton, Finset.mem_filter,
              mem_coverLengths]
            constructor
            · rintro rfl; exact ⟨⟨by omega, by omega, hcov⟩, by omega, le_rfl⟩
            · rintro ⟨_, h1, h2⟩; omega
          have hcan : IsCanonicalAP ⟨i, 0, 1⟩ := isCanonicalAP_singleton i
          have hM := mergeAPIntoAPBufProg_spec (T := T) (w := w) (apBuf := apBuf)
            (slots := logn + 1) (lo := i - 1) (hi := i) (start := i) (stp := 0) (count := 1)
            (s := sc) (by omega) (by omega) hinv hset hcan (by rw [hfr]; exact hbuf_front)
            (hfitN.of_le (by omega)) hfitN
          have hsNext_eq : sNext = (Memory.spec 0).clientState sc
              (mergeAPIntoAPBufProg ((apBuf, logn + 1), ((i, 0), 1))) := by
            dsimp only [sNext]; unfold mergeShortFlagStep; dsimp only
            rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hf1]
            simp only [↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
          refine ⟨?_, ?_, hsNext_eq ▸ hM.2.2.1.trans hfr,
            fun a ha ↦ (hsNext_eq ▸ hM.2.2.2.1 a ha).trans (hpre a ha), hsNext_eq ▸ hM.2.2.2.2⟩
          · unfold mergeShortFlagStep; dsimp only
            refine validHistory_read_bind (by rw [hfr]; omega) ?_
            simp only [hf1, ↓reduceIte]
            exact validHistory_bind_step hM.1 (validHistory_pure w _ _)
          · unfold mergeShortFlagStep; dsimp only
            rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hf1]
            simp only [↓reduceIte]
            rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
            have := hM.2.1; omega
        · have hf0 : sc.mem (outFlags + i) = 0 := by simp [hflag_eq, hcov]
          have hsNext_eq : sNext = sc := by
            dsimp only [sNext]; unfold mergeShortFlagStep; dsimp only
            rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hf0]
            simp only [zero_ne_one, ↓reduceIte]
            rfl
          have hinv_i : APBufInv T apBuf (logn + 1) i sc.mem := fun k hk ↦ by
            obtain ⟨hs, hcan⟩ := hinv k hk
            refine ⟨?_, hcan⟩
            rw [hs]; ext x
            simp only [Finset.mem_filter, mem_coverLengths]
            constructor
            · rintro ⟨hx, h1, h2, h3⟩; exact ⟨hx, h1, h2, by omega⟩
            · rintro ⟨⟨hx1, hx2, hx3⟩, h1, h2, h3⟩
              have hne : x ≠ i := by rintro rfl; exact hcov hx3
              exact ⟨⟨hx1, hx2, hx3⟩, h1, h2, by omega⟩
          refine ⟨?_, ?_, hsNext_eq ▸ hfr, fun a ha ↦ hsNext_eq ▸ hpre a ha, hsNext_eq ▸ hinv_i⟩
          · unfold mergeShortFlagStep; dsimp only
            refine validHistory_read_bind (by rw [hfr]; omega) ?_
            simp only [hf0, zero_ne_one, ↓reduceIte]
            exact validHistory_bind_step (validHistory_pure w _ _) (validHistory_pure w _ _)
          · unfold mergeShortFlagStep; dsimp only
            rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hf0]
            simp only [zero_ne_one, ↓reduceIte]
            rw [memoryCost_pure]; omega
      have ih' := ih (i + 1) sNext (by omega) (by omega) hstep.2.2.1 hstep.2.2.2.1
        (by simpa only [Nat.add_sub_cancel] using hstep.2.2.2.2)
      rw [show iterate mergeShortFlagStep ((outFlags, apBuf), logn) (rem + 1) i =
            mergeShortFlagStep (((outFlags, apBuf), logn), i) >>=
              iterate mergeShortFlagStep ((outFlags, apBuf), logn) rem from rfl]
      refine ⟨validHistory_bind_step hstep.1 (by rw [hres1]; exact ih'.1), ?_,
        by rw [StateTransitionSpec.clientState_bind, hres1]; exact ih'.2.2.1,
        fun a ha ↦ by rw [StateTransitionSpec.clientState_bind, hres1]; exact ih'.2.2.2.1 a ha,
        by rw [StateTransitionSpec.clientState_bind, hres1]; exact ih'.2.2.2.2⟩
      rw [memoryCost_bind', hres1]
      have c1 := hstep.2.1; have c2 := ih'.2.1
      change memoryCost (mergeShortFlagStep (((outFlags, apBuf), logn), i)) sc +
        memoryCost (iterate mergeShortFlagStep ((outFlags, apBuf), logn) rem (i + 1)) sNext ≤ _
      rw [Nat.add_one_mul]; omega
  unfold mergeShortFlagsIntoAPBufProg; dsimp only
  have hr := hloop c 1 s le_rfl (by omega) rfl (fun _ _ ↦ rfl) hinv0
  refine ⟨validHistory_bind_step hr.1 (validHistory_pure w _ _),
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hr.2.1,
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hr.2.2.1,
    fun a ha ↦ by
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      exact hr.2.2.2.1 a ha,
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hr.2.2.2.2⟩

private theorem realizes_mergeShortFlagStep :
    Realizes .exact mergeShortFlagStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let (((outFlags, apBuf), logn), i) := d
        2 ≤ w ∧ Fits w (outFlags + i + 1) ∧ Fits w (apBuf + 3 * (logn + 1) + 3) ∧
        Fits w (2 ^ (logn + 2) + 1) ∧ Fits w (i + 2) ∧
        ∀ k < logn + 1, s.mem (apBuf + 3 * k + 2) < i ∧
          (s.mem (apBuf + 3 * k + 2) = 1 → s.mem (apBuf + 3 * k) ≤ i))
      (fun d _ ↦ d.1.2 + 1) := by
  unfold mergeShortFlagStep
  realize [realizes_mergeAPIntoAPBufProg]
  all_goals
    rcases d with ⟨⟨⟨outFlags, apBuf⟩, logn⟩, i⟩
    rcases h with ⟨hw2, hfitOut, hfitBuf, hfitPow, hfitI, hslot⟩
    dsimp only at *
    have hpow2 : 2 ^ (logn + 1 + 1) = 2 ^ (logn + 2) := rfl
    first
      | exact hw2 | exact Nat.one_lt_two_pow (by omega)
      | (with_reducible apply hfitOut.of_le; omega)
      | (with_reducible apply hfitBuf.of_le; omega)
      | (rw [hpow2]; with_reducible apply hfitPow.of_le; omega)
      | omega
      | (intro k hk; obtain ⟨h1, h2⟩ := hslot k hk
         exact ⟨hfitI.of_le (by omega), fun hm _ _ ↦ by simpa using h2 hm⟩)
      | (split_ifs <;> omega)

/-- Uniform `Realizes .exact` certificate for `mergeShortFlagsIntoAPBufProg`
(`work = c * (logn + 2)`). -/
theorem realizes_mergeShortFlagsIntoAPBufProg :
    Realizes .exact mergeShortFlagsIntoAPBufProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let (((outFlags, c), apBuf), logn) := d
        2 ≤ w ∧ Fits w (outFlags + c + 2) ∧ Fits w (apBuf + 3 * (logn + 1) + 3) ∧
        Fits w (2 ^ (logn + 2) + 1) ∧ Fits w (c + 2) ∧
        ∀ k < logn + 1, s.mem (apBuf + 3 * k + 2) = 0)
      (fun d _ ↦ d.1.1.2 * (d.2 + 2)) := by
  unfold mergeShortFlagsIntoAPBufProg
  realize [realizes_mergeShortFlagStep]
  all_goals
    rcases d with ⟨⟨⟨outFlags, c⟩, apBuf⟩, logn⟩
    rcases h with ⟨hw2, hfitOut, hfitBuf, hfitPow, hfitC, hzero⟩
    dsimp only at *
  · exact Nat.one_lt_two_pow (by omega)
  · apply iterationSafe_of_stepInv (I := fun rem i sc ↦
      1 ≤ i ∧ i + rem = c + 1 ∧
      ∀ k < logn + 1, sc.mem (apBuf + 3 * k + 2) < i ∧
        (sc.mem (apBuf + 3 * k + 2) = 1 → sc.mem (apBuf + 3 * k) ≤ i))
    · intro rem i sc ⟨hi1, hir, hslots⟩
      dsimp only at *
      have hres : (Memory.spec 0).clientResult sc
          (mergeShortFlagStep (((outFlags, apBuf), logn), i)) = i + 1 := by
        unfold mergeShortFlagStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        split_ifs
        · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        · rfl
      refine ⟨⟨hw2, hfitOut.of_le (by omega), hfitBuf, hfitPow, hfitC.of_le (by omega), hslots⟩,
        by rw [hres]; omega, by rw [hres]; omega, ?_⟩
      intro k hk
      rw [hres]
      unfold mergeShortFlagStep; dsimp only
      rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
      split_ifs
      · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        obtain ⟨_, _, hs⟩ := mergeAPIntoAPBufProg_singleton_slots hslots
        obtain ⟨h1, h2⟩ := hs k hk
        exact ⟨by omega, fun hm ↦ (h2 hm).trans (by omega)⟩
      · obtain ⟨h1, h2⟩ := hslots k hk
        exact ⟨by change sc.mem (apBuf + 3 * k + 2) < i + 1; omega,
          fun hm ↦ (h2 hm).trans (by omega)⟩
    · exact ⟨le_rfl, by omega, fun k hk ↦
        ⟨by rw [hzero k hk]; omega, fun h1 ↦ by rw [hzero k hk] at h1; omega⟩⟩
  · have hwk : ∀ rem i sc, iterationWork mergeShortFlagStep
        (fun _ _ ↦ logn + 1) ((outFlags, apBuf), logn) rem i sc = rem * (logn + 2) := by
      intro rem; induction rem with
      | zero => intro _ _; simp [iterationWork]
      | succ rem ih => intro i sc; simp only [iterationWork, ih]; ring
    rw [hwk]

/-! ## 2. Base-`σ` Logarithm Subroutine (`logBaseProg`) -/

/-- `O(log n)` Word RAM program computing `if σ ≤ 1 then 0 else Nat.log σ n`. -/
def logBaseProg (d : ℕ × ℕ) : Memory.Prog ℕ :=
  let (n, σ) := d
  if σ ≤ 1 then pure 0
  else do
    let res ← boundedWhile (fun (_ : ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
      (fun (σ', st) ↦ pure (st.1 / σ', st.2 + 1)) σ n (n / σ, 0)
    pure res.2

private theorem logBaseLoop_spec (s : Memory.State) {σ : ℕ} (hσ : 2 ≤ σ) :
    ∀ steps x acc, x ≤ steps →
      let p := boundedWhile (fun (_ : ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
        (fun (σ', st) ↦ pure (st.1 / σ', st.2 + 1)) σ steps (x, acc)
      ((Memory.spec 0).clientResult s p).2 = acc + (if x = 0 then 0 else Nat.log σ x + 1) ∧
      (Memory.spec 0).clientState s p = s ∧
      memoryCost p s = 0 ∧
      whileWork (fun (_ : ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
        (fun (σ', st) ↦ pure (st.1 / σ', st.2 + 1)) (fun _ _ ↦ 0) σ steps (x, acc) s =
        if x = 0 then 0 else Nat.log σ x + 1 := by
  have hcp : ∀ {α : Type} (y : α), (Memory.spec 0).clientState s (pure y) = s := fun _ ↦ rfl
  have hcr : ∀ {α : Type} (y : α), (Memory.spec 0).clientResult s (pure y) = y := fun _ ↦ rfl
  intro steps; induction steps with
  | zero =>
    intro x acc hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp only [boundedWhile, whileWork, memoryCost_pure, hcp, hcr, ↓reduceIte, Nat.add_zero,
      and_self]
  | succ steps ih =>
    intro x acc hx
    by_cases hx0 : x = 0
    · subst hx0
      simp only [boundedWhile, whileWork, memoryCost_pure, hcp, hcr, ↓reduceIte, Nat.add_zero,
        lt_self_iff_false, and_self]
    · have hpos : 0 < x := by omega
      have hdiv_lt : x / σ < x := Nat.div_lt_self hpos (by omega)
      have hih := ih (x / σ) (acc + 1) (by omega)
      simp only [boundedWhile, whileWork, hpos, hx0, ↓reduceIte,
        StateTransitionSpec.clientResult_bind, memoryCost_bind', memoryCost_pure, hcp, hcr,
        Nat.zero_add]
      refine ⟨?_, hih.2.1, hih.2.2.1, ?_⟩
      · rw [hih.1]
        by_cases hlt : x < σ
        · have hd0 : x / σ = 0 := Nat.div_eq_of_lt hlt
          have hl0 : Nat.log σ x = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hlt)
          simp only [hd0, hl0, ↓reduceIte, Nat.add_zero]
        · have hdne : x / σ ≠ 0 := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < σ)).mpr (by omega : 1 * σ ≤ x); omega
          have hlog_eq : Nat.log σ x = Nat.log σ (x / σ) + 1 :=
            Nat.log_of_one_lt_of_le (by omega) (by omega)
          simp only [hdne, ↓reduceIte]; omega
      · rw [hih.2.2.2]
        by_cases hlt : x < σ
        · have hd0 : x / σ = 0 := Nat.div_eq_of_lt hlt
          have hl0 : Nat.log σ x = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hlt)
          simp only [hd0, hl0, ↓reduceIte]
        · have hdne : x / σ ≠ 0 := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < σ)).mpr (by omega : 1 * σ ≤ x); omega
          have hlog_eq : Nat.log σ x = Nat.log σ (x / σ) + 1 :=
            Nat.log_of_one_lt_of_le (by omega) (by omega)
          simp only [hdne, ↓reduceIte]; omega

/-- Exact specification of `logBaseProg`: read-only, `0` memory cost, returns
`if σ ≤ 1 then 0 else Nat.log σ n`. -/
theorem logBaseProg_spec (w n σ : ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (logBaseProg (n, σ))) ∧
    memoryCost (logBaseProg (n, σ)) s = 0 ∧
    (Memory.spec 0).clientState s (logBaseProg (n, σ)) = s ∧
    (Memory.spec 0).clientResult s (logBaseProg (n, σ)) =
      if σ ≤ 1 then 0 else Nat.log σ n := by
  unfold logBaseProg; dsimp only
  by_cases hσ : σ ≤ 1
  · simp only [hσ, ↓reduceIte]
    exact ⟨validHistory_pure w s 0, memoryCost_pure 0 s, rfl, rfl⟩
  · have hσ2 : 2 ≤ σ := by omega
    simp only [hσ, ↓reduceIte]
    have hhv : ∀ steps x acc,
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
          (boundedWhile (fun (_ : ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
            (fun (σ', st) ↦ pure (st.1 / σ', st.2 + 1)) σ steps (x, acc))) := by
      intro steps; induction steps with
      | zero => intro _ _; exact validHistory_pure w s _
      | succ steps ih =>
        intro x acc; unfold boundedWhile; split_ifs
        · exact validHistory_bind_step (validHistory_pure w s _) (ih _ _)
        · exact validHistory_pure w s _
    have hl := logBaseLoop_spec s hσ2 n (n / σ) 0 (Nat.div_le_self n σ)
    refine ⟨validHistory_bind_step (hhv n (n / σ) 0) (validHistory_pure w _ _),
      by rw [memoryCost_bind', hl.2.2.1, memoryCost_pure],
      by rw [StateTransitionSpec.clientState_bind, hl.2.1, StateTransitionSpec.clientState_pure],
      ?_⟩
    rw [StateTransitionSpec.clientResult_bind, hl.2.1, StateTransitionSpec.clientResult_pure,
      hl.1, Nat.zero_add]
    by_cases hlt : n < σ
    · have hd0 : n / σ = 0 := Nat.div_eq_of_lt hlt
      have hl0 : Nat.log σ n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hlt)
      simp [hd0, hl0]
    · have hdne : n / σ ≠ 0 := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < σ)).mpr (by omega : 1 * σ ≤ n); omega
      simp only [hdne, ↓reduceIte]
      exact (Nat.log_of_one_lt_of_le (by omega) (by omega)).symm

/-- Uniform `Realizes .exact` certificate for `logBaseProg` (`work ≤ Nat.log 2 n`). -/
theorem realizes_logBaseProg :
    Realizes .exact logBaseProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ 2 ≤ w ∧ Fits w (d.1 + 1) ∧ Fits w (d.2 + 1))
      (fun d _ ↦ Nat.log 2 d.1) := by
  unfold logBaseProg
  realize
  all_goals
    rcases d with ⟨n, σ⟩
    rcases h with ⟨hw2, hfitN, hfitS⟩
    dsimp only at *
  · exact Nat.one_lt_two_pow (by omega)
  · omega
  · apply whileSafe_of_measure (δ := ℕ) (σ := ℕ × ℕ)
      (guard := fun (_ : ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
      (body := fun (σ', st) ↦ pure (st.1 / σ', st.2 + 1))
      (I := fun (st : ℕ × ℕ) _ ↦ st.1 + st.2 ≤ n)
      (rank := fun (st : ℕ × ℕ) _ ↦ st.1)
    · intro st _ _ hr; omega
    · intro st _ hI hgd _
      dsimp only at *
      have hlt : st.1 / σ < st.1 := Nat.div_lt_self (by omega) (by omega)
      exact ⟨⟨by omega, hfitN.of_le (by omega)⟩, by change st.1 / σ + (st.2 + 1) ≤ n; omega, hlt⟩
    · dsimp only; have := Nat.div_le_self n σ; omega
    · dsimp only; exact Nat.div_le_self n σ
  · split_ifs with hσ1
    · have hl := (logBaseLoop_spec s (show 2 ≤ σ by omega) n (n / σ) 0 (Nat.div_le_self n σ)).2.2.2
      rw [hl]
      by_cases hlt : n < σ
      · have hd0 : n / σ = 0 := Nat.div_eq_of_lt hlt
        simp only [hd0, ↓reduceIte]; exact Nat.zero_le _
      · have hdne : n / σ ≠ 0 := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < σ)).mpr (by omega : 1 * σ ≤ n); omega
        simp only [hdne, ↓reduceIte]
        rw [← Nat.log_of_one_lt_of_le (by omega) (by omega)]
        exact Nat.log_anti_left (by decide) (by omega)
    · exact Nat.zero_le _

/-! ## 3. Canonical AP Interval Clipping (`clipAP`, `filterAPsRangeProg`) -/

/-- Pure interval clipping of a canonical `ArithProg` to `[lo, hi]`. Returns `⟨0, 0, 0⟩` if the
intersection is empty. -/
@[expose] def clipAP (ap : ArithProg) (lo hi : ℕ) : ArithProg :=
  if hi < lo then ⟨0, 0, 0⟩
  else if ap.count = 0 then ⟨0, 0, 0⟩
  else if ap.count = 1 then
    if lo ≤ ap.start ∧ ap.start ≤ hi then ⟨ap.start, 0, 1⟩ else ⟨0, 0, 0⟩
  else if ap.step = 0 then ⟨0, 0, 0⟩
  else
    let last := ap.start + (ap.count - 1) * ap.step
    if last < lo ∨ hi < ap.start then ⟨0, 0, 0⟩
    else
      let iLo := if ap.start < lo then (lo - ap.start + ap.step - 1) / ap.step else 0
      let iHi := min (ap.count - 1) ((hi - ap.start) / ap.step)
      if iHi < iLo then ⟨0, 0, 0⟩
      else
        let cnt' := iHi - iLo + 1
        ⟨ap.start + iLo * ap.step, if 2 ≤ cnt' then ap.step else 0, cnt'⟩

/-- Exact set characterization and canonicity of `clipAP`. -/
theorem clipAP_spec {ap : ArithProg} (hcan : IsCanonicalAP ap) (lo hi : ℕ) :
    (clipAP ap lo hi).toFinset = ap.toFinset.filter (fun x ↦ lo ≤ x ∧ x ≤ hi) ∧
    IsCanonicalAP (clipAP ap lo hi) := by
  unfold clipAP
  by_cases hhl : hi < lo
  · simp only [hhl, ↓reduceIte]
    refine ⟨?_, isCanonicalAP_zero⟩
    ext x; simp only [ArithProg.toFinset_empty, Finset.notMem_empty, Finset.mem_filter, false_iff]
    rintro ⟨_, h1, h2⟩; omega
  · simp only [hhl, ↓reduceIte]
    by_cases hc0 : ap.count = 0
    · simp only [hc0, ↓reduceIte]
      refine ⟨?_, isCanonicalAP_zero⟩
      ext x; simp [ArithProg.mem_toFinset, hc0]
    · by_cases hc1 : ap.count = 1
      · simp only [hc1, Nat.one_ne_zero, ↓reduceIte]
        have hsp0 : ap.step = 0 := hcan.2.1 hc1
        have hsing : ap.toFinset = {ap.start} := by
          ext x; simp [ArithProg.mem_toFinset, hc1, hsp0]
        by_cases hmem : lo ≤ ap.start ∧ ap.start ≤ hi
        · simp only [hmem, and_self, ↓reduceIte]
          refine ⟨?_, isCanonicalAP_singleton ap.start⟩
          rw [hsing, ArithProg.toFinset_singleton]
          ext x; simp only [Finset.mem_singleton, Finset.mem_filter]
          exact ⟨fun hx ↦ by subst hx; exact ⟨rfl, hmem⟩, fun h ↦ h.1⟩
        · simp only [hmem, ↓reduceIte]
          refine ⟨?_, isCanonicalAP_zero⟩
          rw [hsing, ArithProg.toFinset_empty]
          ext x; simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_singleton, false_iff]
          rintro ⟨rfl, h1, h2⟩; exact hmem ⟨h1, h2⟩
      · have hsp_pos : 0 < ap.step := hcan.2.2 (by omega)
        have hsp0 : ap.step ≠ 0 := by omega
        simp only [hc0, hc1, hsp0, ↓reduceIte]
        set last := ap.start + (ap.count - 1) * ap.step
        by_cases hout : last < lo ∨ hi < ap.start
        · simp only [hout, ↓reduceIte]
          refine ⟨?_, isCanonicalAP_zero⟩
          ext x; simp only [ArithProg.toFinset_empty, Finset.notMem_empty, Finset.mem_filter,
            ArithProg.mem_toFinset, false_iff]
          rintro ⟨⟨i, hi_lt, rfl⟩, hlo, hhi⟩
          have hle : i * ap.step ≤ (ap.count - 1) * ap.step :=
            Nat.mul_le_mul_right ap.step (by omega)
          rcases hout with h1 | h2 <;> omega
        · simp only [hout, ↓reduceIte]
          set iLo := if ap.start < lo then (lo - ap.start + ap.step - 1) / ap.step else 0
          set iHi := min (ap.count - 1) ((hi - ap.start) / ap.step)
          have hiLo_iff : ∀ i, lo ≤ ap.start + i * ap.step ↔ iLo ≤ i := fun i ↦ by
            dsimp only [iLo]; split_ifs with hs
            · constructor
              · intro hle
                have h1 : lo - ap.start + ap.step - 1 < (i + 1) * ap.step := by
                  rw [Nat.add_one_mul]; omega
                have h2 : (lo - ap.start + ap.step - 1) / ap.step < i + 1 :=
                  (Nat.div_lt_iff_lt_mul hsp_pos).mpr h1
                omega
              · intro hge
                have hdm := Nat.div_add_mod (lo - ap.start + ap.step - 1) ap.step
                have hml := Nat.mod_lt (lo - ap.start + ap.step - 1) hsp_pos
                have hmul : (lo - ap.start + ap.step - 1) / ap.step * ap.step ≤ i * ap.step :=
                  Nat.mul_le_mul_right ap.step hge
                rw [Nat.mul_comm] at hdm; omega
            · constructor <;> intro _ <;> omega
          have hiHi_iff : ∀ i, i < ap.count ∧ ap.start + i * ap.step ≤ hi ↔ i ≤ iHi := fun i ↦ by
            dsimp only [iHi]
            rw [Nat.le_min]
            constructor
            · rintro ⟨hic, hle⟩
              refine ⟨by omega, (Nat.le_div_iff_mul_le hsp_pos).mpr (by omega)⟩
            · rintro ⟨h1, h2⟩
              have hmul : i * ap.step ≤ hi - ap.start := (Nat.le_div_iff_mul_le hsp_pos).mp h2
              exact ⟨by omega, by omega⟩
          by_cases hemp : iHi < iLo
          · simp only [hemp, ↓reduceIte]
            refine ⟨?_, isCanonicalAP_zero⟩
            ext x; simp only [ArithProg.toFinset_empty, Finset.notMem_empty, Finset.mem_filter,
              ArithProg.mem_toFinset, false_iff]
            rintro ⟨⟨i, hi_lt, rfl⟩, hlo, hhi⟩
            have h1 := (hiLo_iff i).mp hlo
            have h2 := (hiHi_iff i).mp ⟨hi_lt, hhi⟩
            omega
          · simp only [hemp, ↓reduceIte]
            set cnt' := iHi - iLo + 1
            refine ⟨?_, ⟨fun h0 ↦ by dsimp only at h0; omega,
              fun h1 ↦ by dsimp only at h1 ⊢; simp [show ¬ 2 ≤ cnt' by omega],
              fun h2 ↦ by dsimp only at h2 ⊢; simp [h2, hsp_pos]⟩⟩
            ext x
            simp only [ArithProg.mem_toFinset, Finset.mem_filter]
            constructor
            · rintro ⟨t, ht, rfl⟩
              have htp : ap.start + iLo * ap.step + t * (if 2 ≤ cnt' then ap.step else 0) =
                  ap.start + (iLo + t) * ap.step := by
                split_ifs with h2
                · rw [Nat.add_mul]; omega
                · have ht0 : t = 0 := by omega
                  subst ht0; simp
              rw [htp]
              have h1 := (hiHi_iff (iLo + t)).mpr (by omega)
              have h2 := (hiLo_iff (iLo + t)).mpr (by omega)
              exact ⟨⟨iLo + t, h1.1, rfl⟩, h2, h1.2⟩
            · rintro ⟨⟨i, hi_lt, rfl⟩, hlo, hhi⟩
              have h1 := (hiLo_iff i).mp hlo
              have h2 := (hiHi_iff i).mp ⟨hi_lt, hhi⟩
              refine ⟨i - iLo, by omega, ?_⟩
              split_ifs with h2c
              · have : (iLo + (i - iLo)) * ap.step = i * ap.step := by congr 1; omega
                rw [Nat.add_mul] at this; omega
              · have : i = iLo := by omega
                subst this; simp

private def clipAPBoundsProg (d : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((st, (sp, cn)), (lo, hi)) := d
  let iLo := if st < lo then (lo - st + sp - 1) / sp else 0
  let iHi1 := (hi - st) / sp
  let iHi := if iHi1 < cn - 1 then iHi1 else cn - 1
  pure (iLo, iHi)

private def clipAPFinalizeProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let ((st, sp), (iLo, iHi)) := d
  if iHi < iLo then pure (0, (0, 0))
  else
    let cnt' := iHi - iLo + 1
    let st' := st + iLo * sp
    let sp' := if 2 ≤ cnt' then sp else 0
    pure (st', (sp', cnt'))

/-- Inner helper of `clipAPProg` for the non-degenerate multi-element case (`2 ≤ cn`, `sp ≠ 0`,
`lo ≤ last`, `st ≤ hi`). -/
def clipAPMultiProg (d : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let ((st, (sp, _)), _) := d
  let bds ← clipAPBoundsProg d
  clipAPFinalizeProg ((st, sp), bds)

private theorem clipAP_iLo_le {st sp cn lo : ℕ} (hcn2 : 2 ≤ cn) (hsp0 : sp ≠ 0)
    (hlast : lo ≤ st + (cn - 1) * sp) :
    (if st < lo then (lo - st + sp - 1) / sp else 0) ≤ cn - 1 := by
  split_ifs with hs
  · have hmul_eq : (cn - 1) * sp + sp = cn * sp := by
      rw [← Nat.add_one_mul]; congr 1; omega
    have hlt : lo - st + sp - 1 < cn * sp := by omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < sp)).mpr hlt
    omega
  · exact Nat.zero_le _

private theorem realizes_clipAPBoundsProg :
    Realizes .exact clipAPBoundsProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ ↦
        let ((st, (sp, cn)), (lo, hi)) := d
        2 ≤ w ∧ 2 ≤ cn ∧ sp ≠ 0 ∧ lo ≤ st + (cn - 1) * sp ∧ st ≤ hi ∧
        Fits w (lo + sp + 1) ∧ Fits w (hi + 1) ∧ Fits w (cn + 1))
      (fun _ _ ↦ 0) := by
  unfold clipAPBoundsProg
  realize
  all_goals
    rcases d with ⟨⟨st, ⟨sp, cn⟩⟩, ⟨lo, hi⟩⟩
    rcases h with ⟨hw2, hcn2, hsp0, hlast, hsthi, hfitLo, hfitHi, hfitCn⟩
    dsimp only at *
    have hdiv_hi : (hi - st) / sp ≤ hi - st := Nat.div_le_self _ _
    have hdiv_lo : (lo - st + sp - 1) / sp ≤ lo - st + sp - 1 := Nat.div_le_self _ _
    first
      | (with_reducible apply hfitLo.of_le; omega)
      | omega

private theorem realizes_clipAPFinalizeProg :
    Realizes .exact clipAPFinalizeProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ ↦
        let ((st, sp), (iLo, iHi)) := d
        2 ≤ w ∧ Fits w (st + iLo * sp + 1) ∧ Fits w (iHi + 2))
      (fun _ _ ↦ 0) := by
  unfold clipAPFinalizeProg
  realize
  all_goals
    rcases d with ⟨⟨st, sp⟩, ⟨iLo, iHi⟩⟩
    rcases h with ⟨hw2, hfitSt, hfitHi⟩
    dsimp only at *
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    first
      | exact (show Fits w _ by unfold Fits; omega)
      | (with_reducible apply hfitSt.of_le; omega)
      | (with_reducible apply hfitHi.of_le; omega)
      | omega

private theorem realizes_clipAPMultiProg :
    Realizes .exact clipAPMultiProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ ↦
        let ((st, (sp, cn)), (lo, hi)) := d
        2 ≤ w ∧ 2 ≤ cn ∧ sp ≠ 0 ∧ lo ≤ st + (cn - 1) * sp ∧ st ≤ hi ∧
        Fits w (lo + sp + 1) ∧ Fits w (hi + 1) ∧
        Fits w (st + (cn - 1) * sp + 1) ∧ Fits w (cn + 1))
      (fun _ _ ↦ 0) := by
  unfold clipAPMultiProg
  realize [realizes_clipAPBoundsProg, realizes_clipAPFinalizeProg]
  all_goals
    rcases d with ⟨⟨st, ⟨sp, cn⟩⟩, ⟨lo, hi⟩⟩
    rcases h with ⟨hw2, hcn2, hsp0, hlast, hsthi, hfitLo, hfitHi, hfitEnd, hfitCn⟩
    dsimp only at *
    first
      | exact hw2 | exact hcn2 | exact hsp0 | exact hlast | exact hsthi
      | exact hfitLo | exact hfitHi | exact hfitCn
      | (change Fits w (st + (if st < lo then (lo - st + sp - 1) / sp else 0) * sp + 1)
         have hmul := Nat.mul_le_mul_right sp (clipAP_iLo_le hcn2 hsp0 hlast)
         exact hfitEnd.of_le (by omega))
      | (change Fits w ((if (hi - st) / sp < cn - 1 then (hi - st) / sp else cn - 1) + 2)
         have : (if (hi - st) / sp < cn - 1 then (hi - st) / sp else cn - 1) ≤ cn - 1 := by
           split_ifs <;> omega
         exact hfitCn.of_le (by omega))

/-- Pure arithmetic Word RAM helper computing `(st', (sp', cnt'))` for `clipAP ⟨st, sp, cn⟩ lo hi`.
-/
def clipAPProg (d : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let ((st, (sp, cn)), (lo, hi)) := d
  if hi < lo then pure (0, (0, 0))
  else if cn = 0 then pure (0, (0, 0))
  else if cn = 1 then
    if lo ≤ st then if st ≤ hi then pure (st, (0, 1)) else pure (0, (0, 0))
    else pure (0, (0, 0))
  else if sp = 0 then pure (0, (0, 0))
  else
    let last := st + (cn - 1) * sp
    if last < lo then pure (0, (0, 0))
    else if hi < st then pure (0, (0, 0))
    else clipAPMultiProg ((st, (sp, cn)), (lo, hi))

private theorem clipAPProg_spec (w st sp cn lo hi : ℕ) (s : Memory.State) :
    let d := ((st, (sp, cn)), (lo, hi))
    let r := clipAP ⟨st, sp, cn⟩ lo hi
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (clipAPProg d)) ∧
    memoryCost (clipAPProg d) s = 0 ∧
    (Memory.spec 0).clientState s (clipAPProg d) = s ∧
    (Memory.spec 0).clientResult s (clipAPProg d) = (r.start, (r.step, r.count)) := by
  unfold clipAPProg clipAPMultiProg clipAPBoundsProg clipAPFinalizeProg clipAP; dsimp only
  simp only [pure_bind]
  have hmin : ∀ a b : ℕ, (if b < a then b else a) = min a b := fun a b ↦ by
    rw [Nat.min_def]; split_ifs <;> omega
  by_cases h1 : hi < lo
  · simp only [h1, ↓reduceIte]; exact ⟨validHistory_pure w s _, memoryCost_pure _ s, rfl, rfl⟩
  · by_cases h2 : cn = 0
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨validHistory_pure w s _, memoryCost_pure _ s, rfl, rfl⟩
    · by_cases h3 : cn = 1
      · simp only [h1, h3, ↓reduceIte]
        by_cases h4 : lo ≤ st <;> by_cases h5 : st ≤ hi <;> simp only [h4, h5, and_self,
          false_and, and_false, ↓reduceIte]
        all_goals exact ⟨validHistory_pure w s _, memoryCost_pure _ s, rfl, rfl⟩
      · by_cases h4 : sp = 0
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          exact ⟨validHistory_pure w s _, memoryCost_pure _ s, rfl, rfl⟩
        · by_cases h5 : st + (cn - 1) * sp < lo
          · simp only [h1, h2, h3, h4, h5, true_or, ↓reduceIte]
            exact ⟨validHistory_pure w s _, memoryCost_pure _ s, rfl, rfl⟩
          · by_cases h6 : hi < st
            · simp only [h1, h2, h3, h4, h5, h6, or_true, ↓reduceIte]
              exact ⟨validHistory_pure w s _, memoryCost_pure _ s, rfl, rfl⟩
            · simp only [h1, h2, h3, h4, h5, h6, or_self, ↓reduceIte, hmin]
              split_ifs <;> exact ⟨validHistory_pure w s _, memoryCost_pure _ s, rfl, rfl⟩

private theorem realizes_clipAPProg :
    Realizes .exact clipAPProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ ↦
        let ((st, (sp, cn)), (lo, hi)) := d
        2 ≤ w ∧ Fits w (lo + sp + 1) ∧ Fits w (hi + 1) ∧
        (2 ≤ cn → sp ≠ 0 → Fits w (st + (cn - 1) * sp + 1) ∧ Fits w (cn + 1)))
      (fun _ _ ↦ 0) := by
  unfold clipAPProg
  realize [realizes_clipAPMultiProg]
  all_goals
    rcases d with ⟨⟨st, ⟨sp, cn⟩⟩, ⟨lo, hi⟩⟩
    rcases h with ⟨hw2, hfitLo, hfitHi, hcn2⟩
    dsimp only at *
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    try first
      | exact hw2 | exact hfitLo | exact hfitHi
      | exact Nat.one_lt_two_pow (by omega)
      | omega
  all_goals
    obtain ⟨hfitEnd, hfitCn⟩ := hcn2 (by omega) (by assumption)
    first
      | exact hfitEnd | exact hfitCn
      | (with_reducible apply hfitEnd.of_le; omega)

/-- One iteration of `filterAPsRangeProg`: reads the `k`-th AP at `outPtr`, clips it to `[lo, hi]`,
and appends it to `out2` if non-empty. -/
def filterAPStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (((outPtr, out2), (lo, hi)), (k, j)) := p
  do
    let st ← Memory.read (outPtr + 1 + 3 * k)
    let sp ← Memory.read (outPtr + 1 + 3 * k + 1)
    let cn ← Memory.read (outPtr + 1 + 3 * k + 2)
    let res ← clipAPProg ((st, (sp, cn)), (lo, hi))
    if 0 < res.2.2 then do
      Memory.write (out2 + 1 + 3 * j) res.1
      Memory.write (out2 + 1 + 3 * j + 1) res.2.1
      Memory.write (out2 + 1 + 3 * j + 2) res.2.2
      pure (k + 1, j + 1)
    else pure (k + 1, j)

/-- Clips a packed canonical AP list at `outPtr` to `[lo, hi]` into a freshly allocated buffer
`out2` in `O(m)` Word RAM time. -/
def filterAPsRangeProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((outPtr, lo), hi) := d
  do
    let m ← Memory.read outPtr
    let out2 ← Memory.alloc (1 + 3 * m)
    let res ← iterate filterAPStep ((outPtr, out2), (lo, hi)) m (0, 0)
    Memory.write out2 res.2
    pure out2

private theorem encodeArithProgs_getElem_aux2 (L : List ArithProg) (q : ℕ) (hq : q < L.length) :
    (encodeArithProgs L)[3 * q]'(by simp; omega) = (L[q]'hq).start ∧
    (encodeArithProgs L)[3 * q + 1]'(by simp; omega) = (L[q]'hq).step ∧
    (encodeArithProgs L)[3 * q + 2]'(by simp; omega) = (L[q]'hq).count :=
  getElem_encodeArithProgs L q hq

private def filterTail (aps : List ArithProg) (lo hi k : ℕ) : List ArithProg :=
  ((aps.drop k).map fun ap ↦ clipAP ap lo hi).filter fun ap ↦ decide (ap.count ≠ 0)

private theorem filterAPLoop_spec {aps aps' : List ArithProg}
    {w outPtr out2 lo hi : ℕ} {s0 : Memory.State}
    (hfront : outPtr + 1 + 3 * aps.length ≤ out2)
    (haps'_len : aps'.length ≤ aps.length)
    (hget_s : ∀ k (hk : k < aps.length),
      s0.mem (outPtr + 1 + 3 * k) = (aps[k]'hk).start ∧
      s0.mem (outPtr + 1 + 3 * k + 1) = (aps[k]'hk).step ∧
      s0.mem (outPtr + 1 + 3 * k + 2) = (aps[k]'hk).count)
    (hfit_clip : ∀ ap ∈ aps,
      Fits w (clipAP ap lo hi).start ∧ Fits w (clipAP ap lo hi).step ∧
      Fits w (clipAP ap lo hi).count) :
    ∀ rem k j (sc : Memory.State), k + rem = aps.length →
      (hj_len : j + (filterTail aps lo hi k).length = aps'.length) →
      sc.frontier = out2 + (1 + 3 * aps.length) →
      (∀ a < out2, sc.mem a = s0.mem a) →
      (∀ t (ht : t < j),
        sc.mem (out2 + 1 + 3 * t) = (aps'[t]'(by omega)).start ∧
        sc.mem (out2 + 1 + 3 * t + 1) = (aps'[t]'(by omega)).step ∧
        sc.mem (out2 + 1 + 3 * t + 2) = (aps'[t]'(by omega)).count) →
      (∀ u (hu : u < (filterTail aps lo hi k).length),
        (filterTail aps lo hi k)[u]'hu = aps'[j + u]'(by omega)) →
      let p := iterate filterAPStep ((outPtr, out2), (lo, hi)) rem (k, j)
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 6 * rem ∧
      ((Memory.spec 0).clientResult sc p).2 = aps'.length ∧
      sEnd.frontier = out2 + (1 + 3 * aps.length) ∧
      ∀ t (ht : t < aps'.length),
        sEnd.mem (out2 + 1 + 3 * t) = (aps'[t]'ht).start ∧
        sEnd.mem (out2 + 1 + 3 * t + 1) = (aps'[t]'ht).step ∧
        sEnd.mem (out2 + 1 + 3 * t + 2) = (aps'[t]'ht).count := by
  intro rem; induction rem with
  | zero =>
    intro k j sc hkr hj hfr _ hdone _
    have ht0 : filterTail aps lo hi k = [] := by
      unfold filterTail; rw [List.drop_eq_nil_iff.mpr (by omega)]; rfl
    rw [ht0, List.length_nil, Nat.add_zero] at hj
    subst hj
    exact ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure], rfl, hfr, hdone⟩
  | succ rem ih =>
    intro k j sc hkr hj hfr hpre hdone htail
    have hk : k < aps.length := by omega
    have hdrop : aps.drop k = aps[k]'hk :: aps.drop (k + 1) := List.drop_eq_getElem_cons hk
    obtain ⟨hg0, hg1, hg2⟩ := hget_s k hk
    have hsc0 : sc.mem (outPtr + 1 + 3 * k) = (aps[k]'hk).start :=
      (hpre _ (by omega)).trans hg0
    have hsc1 : sc.mem (outPtr + 1 + 3 * k + 1) = (aps[k]'hk).step :=
      (hpre _ (by omega)).trans hg1
    have hsc2 : sc.mem (outPtr + 1 + 3 * k + 2) = (aps[k]'hk).count :=
      (hpre _ (by omega)).trans hg2
    set cAp := clipAP (aps[k]'hk) lo hi
    have hcl := clipAPProg_spec w (aps[k]'hk).start (aps[k]'hk).step (aps[k]'hk).count lo hi sc
    by_cases hc0 : cAp.count = 0
    · have htail_eq : filterTail aps lo hi k = filterTail aps lo hi (k + 1) := by
        unfold filterTail; rw [hdrop, List.map_cons, List.filter_cons]; simp [cAp, hc0]
      have hstep_hv : (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
          (filterAPStep (((outPtr, out2), (lo, hi)), (k, j)))) := by
        unfold filterAPStep; dsimp only
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) ?_))
        rw [hsc0, hsc1, hsc2]
        refine validHistory_bind_step hcl.1 ?_
        rw [hcl.2.2.1, hcl.2.2.2]; simp only [cAp, hc0, lt_self_iff_false, ↓reduceIte]
        exact validHistory_pure w _ _
      have hstep_st : (Memory.spec 0).clientState sc
          (filterAPStep (((outPtr, out2), (lo, hi)), (k, j))) = sc := by
        unfold filterAPStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hsc0,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hsc1,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hsc2,
          StateTransitionSpec.clientState_bind, hcl.2.2.1, hcl.2.2.2]
        simp only [cAp, hc0, lt_self_iff_false, ↓reduceIte]; rfl
      have hstep_res : (Memory.spec 0).clientResult sc
          (filterAPStep (((outPtr, out2), (lo, hi)), (k, j))) = (k + 1, j) := by
        unfold filterAPStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hsc0,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hsc1,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hsc2,
          StateTransitionSpec.clientResult_bind, hcl.2.2.1, hcl.2.2.2]
        simp only [cAp, hc0, lt_self_iff_false, ↓reduceIte, StateTransitionSpec.clientResult_pure]
      have hstep_cost : memoryCost (filterAPStep (((outPtr, out2), (lo, hi)), (k, j))) sc = 3 := by
        unfold filterAPStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hsc0,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hsc1,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hsc2,
          memoryCost_bind', hcl.2.1, hcl.2.2.1, hcl.2.2.2]
        simp only [cAp, hc0, lt_self_iff_false, ↓reduceIte, memoryCost_pure]
      have ih' := ih (k + 1) j sc (by omega) (by rw [← htail_eq]; exact hj) hfr hpre hdone
        (fun u hu ↦ by simpa only [htail_eq] using htail u (by rw [htail_eq]; exact hu))
      rw [show iterate filterAPStep ((outPtr, out2), (lo, hi)) (rem + 1) (k, j) =
            filterAPStep (((outPtr, out2), (lo, hi)), (k, j)) >>=
              iterate filterAPStep ((outPtr, out2), (lo, hi)) rem from rfl]
      exact ⟨validHistory_bind_step hstep_hv (by rw [hstep_st, hstep_res]; exact ih'.1),
        by rw [memoryCost_bind', hstep_cost, hstep_st, hstep_res]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res]; exact ih'.2.2.1,
        by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.2.1,
        fun t ht ↦ by
          rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
          exact ih'.2.2.2.2 t ht⟩
    · have hpos : 0 < cAp.count := by omega
      have htail_cons : filterTail aps lo hi k = cAp :: filterTail aps lo hi (k + 1) := by
        unfold filterTail; rw [hdrop, List.map_cons, List.filter_cons]; simp [cAp, hc0]
      have hj_lt : j < aps'.length := by rw [htail_cons, List.length_cons] at hj; omega
      have haps'_j : cAp = aps'[j]'hj_lt := by
        have h0 := htail 0 (by rw [htail_cons]; simp)
        simpa [htail_cons] using h0
      obtain ⟨hf0, hf1, hf2⟩ := hfit_clip (aps[k]'hk) (List.getElem_mem hk)
      have hstep_hv : (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
          (filterAPStep (((outPtr, out2), (lo, hi)), (k, j)))) := by
        unfold filterAPStep; dsimp only
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) ?_))
        rw [hsc0, hsc1, hsc2]
        refine validHistory_bind_step hcl.1 ?_
        rw [hcl.2.2.1, hcl.2.2.2]; simp only [cAp, hpos, ↓reduceIte]
        exact validHistory_write_bind (by omega) hf0
          (validHistory_write_bind (by dsimp only; omega) hf1
            (validHistory_write_bind (by dsimp only; omega) hf2 (validHistory_pure w _ _)))
      have hstep_res : (Memory.spec 0).clientResult sc
          (filterAPStep (((outPtr, out2), (lo, hi)), (k, j))) = (k + 1, j + 1) := by
        unfold filterAPStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hsc0,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hsc1,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hsc2,
          StateTransitionSpec.clientResult_bind, hcl.2.2.1, hcl.2.2.2]
        simp only [cAp, hpos, ↓reduceIte, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure]
      have hstep_cost : memoryCost (filterAPStep (((outPtr, out2), (lo, hi)), (k, j))) sc = 6 := by
        unfold filterAPStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hsc0,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hsc1,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hsc2,
          memoryCost_bind', hcl.2.1, hcl.2.2.1, hcl.2.2.2]
        simp only [cAp, hpos, ↓reduceIte, memoryCost_bind', memoryCost_write, memoryCost_pure]
      set sNext := (Memory.spec 0).clientState sc
        (filterAPStep (((outPtr, out2), (lo, hi)), (k, j)))
      have hsNext_eq : sNext =
          ⟨Function.update (Function.update (Function.update sc.mem
            (out2 + 1 + 3 * j) cAp.start)
            (out2 + 1 + 3 * j + 1) cAp.step)
            (out2 + 1 + 3 * j + 2) cAp.count, sc.frontier⟩ := by
        dsimp only [sNext]; unfold filterAPStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hsc0,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hsc1,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hsc2,
          StateTransitionSpec.clientState_bind, hcl.2.2.1, hcl.2.2.2]
        simp only [cAp, hpos, ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have ih' := ih (k + 1) (j + 1) sNext (by omega)
        (by rw [htail_cons, List.length_cons] at hj; omega) (by rw [hsNext_eq]; exact hfr)
        (fun a ha ↦ by
          rw [hsNext_eq]; dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hpre a ha)
        (fun t ht ↦ by
          rw [hsNext_eq]; dsimp only
          by_cases htj : t = j
          · subst htj
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self, Function.update_of_ne (by omega), Function.update_self,
              Function.update_self, ← haps'_j]
            exact ⟨rfl, rfl, rfl⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            exact hdone t (by omega))
        (fun u hu ↦ by
          have h1 := htail (u + 1) (by rw [htail_cons, List.length_cons]; omega)
          simpa [htail_cons, Nat.add_assoc, Nat.add_comm 1] using h1)
      rw [show iterate filterAPStep ((outPtr, out2), (lo, hi)) (rem + 1) (k, j) =
            filterAPStep (((outPtr, out2), (lo, hi)), (k, j)) >>=
              iterate filterAPStep ((outPtr, out2), (lo, hi)) rem from rfl]
      exact ⟨validHistory_bind_step hstep_hv (by rw [hstep_res]; exact ih'.1),
        by rw [memoryCost_bind', hstep_cost, hstep_res]; have := ih'.2.1
           change 6 + memoryCost _ sNext ≤ _; omega,
        by rw [StateTransitionSpec.clientResult_bind, hstep_res]; exact ih'.2.2.1,
        by rw [StateTransitionSpec.clientState_bind, hstep_res]; exact ih'.2.2.2.1,
        fun t ht ↦ by
          rw [StateTransitionSpec.clientState_bind, hstep_res]
          exact ih'.2.2.2.2 t ht⟩

/-- Full specification of `filterAPsRangeProg`: allocates `out2 = s.frontier` of size `1 + 3 * m`,
stores the filtered canonical AP list representing `S.filter (fun x ↦ lo ≤ x ∧ x ≤ hi)` of length
`≤ aps.length`, in `O(aps.length)` memory ops. -/
theorem filterAPsRangeProg_spec {S : Finset ℕ} {aps : List ArithProg}
    {w outPtr lo hi : ℕ} {s : Memory.State}
    (hrep : RepresentsSet S aps)
    (hcan : ∀ ap ∈ aps, IsCanonicalAP ap)
    (hfront : outPtr + 1 + 3 * aps.length ≤ s.frontier)
    (hcnt : s.mem outPtr = aps.length)
    (hmem : ∀ j (hj : j < (encodeArithProgs aps).length),
      s.mem (outPtr + 1 + j) = (encodeArithProgs aps)[j]'hj)
    (hfitOut : Fits w (s.frontier + 1 + 3 * aps.length))
    (hfitVal : ∀ ap ∈ aps, Fits w ap.start ∧ Fits w ap.step ∧ Fits w ap.count)
    (hfitLoHi : Fits w (lo + hi + 1)) :
    let aps' := (aps.map fun ap ↦ clipAP ap lo hi).filter fun ap ↦ decide (ap.count ≠ 0)
    let out2 := (Memory.spec 0).clientResult s (filterAPsRangeProg ((outPtr, lo), hi))
    let s' := (Memory.spec 0).clientState s (filterAPsRangeProg ((outPtr, lo), hi))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (filterAPsRangeProg ((outPtr, lo), hi))) ∧
    memoryCost (filterAPsRangeProg ((outPtr, lo), hi)) s ≤ 9 * aps.length + 4 ∧
    out2 = s.frontier ∧
    s'.frontier = s.frontier + (1 + 3 * aps.length) ∧
    RepresentsSet (S.filter fun x ↦ lo ≤ x ∧ x ≤ hi) aps' ∧
    aps'.length ≤ aps.length ∧
    s'.mem out2 = aps'.length ∧
    ∀ j (hj : j < (encodeArithProgs aps').length),
      s'.mem (out2 + 1 + j) = (encodeArithProgs aps')[j]'hj := by
  set aps' := (aps.map fun ap ↦ clipAP ap lo hi).filter fun ap ↦ decide (ap.count ≠ 0)
  have haps'_len : aps'.length ≤ aps.length := by
    simpa [aps'] using List.length_filter_le (fun ap : ArithProg ↦ decide (ap.count ≠ 0))
      (aps.map fun ap ↦ clipAP ap lo hi)
  have hrep' : RepresentsSet (S.filter fun x ↦ lo ≤ x ∧ x ≤ hi) aps' := by
    refine ⟨?_, ?_⟩
    · refine List.Pairwise.filter _ ?_
      rw [List.pairwise_map]
      refine hrep.1.imp_of_mem ?_
      intro a b ha hb hdisj
      rw [(clipAP_spec (hcan a ha) lo hi).1, (clipAP_spec (hcan b hb) lo hi).1]
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    · ext x
      rw [ArithProg.mem_listUnion, Finset.mem_filter, ← hrep.2, ArithProg.mem_listUnion]
      constructor
      · rintro ⟨ap', hap', hx⟩
        simp only [aps', List.mem_filter, List.mem_map, decide_eq_true_eq] at hap'
        obtain ⟨⟨ap, hap, rfl⟩, _⟩ := hap'
        rw [(clipAP_spec (hcan ap hap) lo hi).1, Finset.mem_filter] at hx
        exact ⟨⟨ap, hap, hx.1⟩, hx.2⟩
      · rintro ⟨⟨ap, hap, hx⟩, hlo, hhi⟩
        have hx' : x ∈ (clipAP ap lo hi).toFinset := by
          rw [(clipAP_spec (hcan ap hap) lo hi).1, Finset.mem_filter]; exact ⟨hx, hlo, hhi⟩
        have hne : (clipAP ap lo hi).count ≠ 0 := by
          intro h0; rw [ArithProg.mem_toFinset] at hx'; obtain ⟨_, hi', _⟩ := hx'; omega
        exact ⟨clipAP ap lo hi,
          by simp only [aps', List.mem_filter, List.mem_map, decide_eq_true_eq]
             exact ⟨⟨ap, hap, rfl⟩, hne⟩, hx'⟩
  have hfit_clip : ∀ ap ∈ aps,
      Fits w (clipAP ap lo hi).start ∧ Fits w (clipAP ap lo hi).step ∧
      Fits w (clipAP ap lo hi).count := by
    intro ap hap
    obtain ⟨hst, hsp, hcn⟩ := hfitVal ap hap
    have hsp_le : (clipAP ap lo hi).step ≤ ap.step := by
      unfold clipAP; dsimp only; split_ifs <;> dsimp only <;> omega
    have hcn_le : (clipAP ap lo hi).count ≤ ap.count := by
      unfold clipAP; dsimp only
      have hmin_le : min (ap.count - 1) ((hi - ap.start) / ap.step) ≤ ap.count - 1 :=
        Nat.min_le_left _ _
      split_ifs <;> dsimp only
      all_goals try omega
      exact (Nat.add_le_add_right ((Nat.sub_le _ _).trans hmin_le) 1).trans (by omega)
    have hst_le : (clipAP ap lo hi).start ≤ max ap.start hi := by
      by_cases hc0 : (clipAP ap lo hi).count = 0
      · have h0 : (clipAP ap lo hi).start = 0 := by
          unfold clipAP at hc0 ⊢; dsimp only at hc0 ⊢
          split_ifs at hc0 ⊢ <;> simp at hc0 ⊢
        omega
      · have hmem : (clipAP ap lo hi).start ∈ (clipAP ap lo hi).toFinset := by
          rw [ArithProg.mem_toFinset]; exact ⟨0, by omega, by simp⟩
        rw [(clipAP_spec (hcan ap hap) lo hi).1, Finset.mem_filter] at hmem
        omega
    exact ⟨by unfold Fits at hst hfitLoHi ⊢; omega, hsp.of_le hsp_le, hcn.of_le hcn_le⟩
  set out2 := s.frontier
  set s1 := (Memory.spec 0).clientState s (Memory.alloc (1 + 3 * aps.length))
  have hs1_pres : ∀ a < out2, s1.mem a = s.mem a := fun a ha ↦ by
    change clear s.mem out2 (1 + 3 * aps.length) a = s.mem a; unfold clear; split_ifs <;> omega
  have hget_s : ∀ k (hk : k < aps.length),
      s.mem (outPtr + 1 + 3 * k) = (aps[k]'hk).start ∧
      s.mem (outPtr + 1 + 3 * k + 1) = (aps[k]'hk).step ∧
      s.mem (outPtr + 1 + 3 * k + 2) = (aps[k]'hk).count := fun k hk ↦ by
    obtain ⟨h0, h1, h2⟩ := encodeArithProgs_getElem_aux2 aps k hk
    have hm0 := hmem (3 * k) (by rw [length_encodeArithProgs]; omega)
    have hm1 := hmem (3 * k + 1) (by rw [length_encodeArithProgs]; omega)
    have hm2 := hmem (3 * k + 2) (by rw [length_encodeArithProgs]; omega)
    refine ⟨hm0.trans h0, ?_, ?_⟩
    · rw [show outPtr + 1 + 3 * k + 1 = outPtr + 1 + (3 * k + 1) by omega]; exact hm1.trans h1
    · rw [show outPtr + 1 + 3 * k + 2 = outPtr + 1 + (3 * k + 2) by omega]; exact hm2.trans h2
  have hr := filterAPLoop_spec (aps := aps) (aps' := aps') (w := w) (outPtr := outPtr)
    (out2 := out2) (lo := lo) (hi := hi) (s0 := s) hfront haps'_len hget_s hfit_clip
    aps.length 0 0 s1 (Nat.zero_add _) (by simp [filterTail, aps']) rfl hs1_pres
    (fun _ h ↦ by omega) (fun u hu ↦ by simp [filterTail, aps'])
  have ha_st : (Memory.spec 0).clientState s (Memory.alloc (1 + 3 * aps.length)) = s1 := rfl
  have ha_res : (Memory.spec 0).clientResult s (Memory.alloc (1 + 3 * aps.length)) = out2 := rfl
  set s2 := (Memory.spec 0).clientState s1
    (iterate filterAPStep ((outPtr, out2), (lo, hi)) aps.length (0, 0))
  have hs2_res : ((Memory.spec 0).clientResult s1
      (iterate filterAPStep ((outPtr, out2), (lo, hi)) aps.length (0, 0))).2 = aps'.length :=
    hr.2.2.1
  have hst_all : (Memory.spec 0).clientState s (filterAPsRangeProg ((outPtr, lo), hi)) =
      ⟨Function.update s2.mem out2 aps'.length, s2.frontier⟩ := by
    unfold filterAPsRangeProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hcnt,
      StateTransitionSpec.clientState_bind, ha_st, ha_res,
      StateTransitionSpec.clientState_bind, hs2_res,
      StateTransitionSpec.clientState_bind, clientState_write, StateTransitionSpec.clientState_pure]
  have hres_all :
      (Memory.spec 0).clientResult s (filterAPsRangeProg ((outPtr, lo), hi)) = out2 := by
    unfold filterAPsRangeProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hcnt,
      StateTransitionSpec.clientResult_bind, ha_st, ha_res,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
  refine ⟨?_, ?_, hres_all, by rw [hst_all]; exact hr.2.2.2.1, hrep', haps'_len, ?_, ?_⟩
  · unfold filterAPsRangeProg; dsimp only
    refine validHistory_read_bind (by omega) ?_
    rw [hcnt]
    refine validHistory_bind_step (validHistory_alloc (hfitOut.of_le (by omega))) ?_
    rw [ha_st, ha_res]
    refine validHistory_bind_step hr.1 ?_
    rw [hs2_res]
    exact validHistory_write_bind (by rw [hr.2.2.2.1]; omega) (hfitOut.of_le (by omega))
      (validHistory_pure w _ _)
  · unfold filterAPsRangeProg; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hcnt,
      memoryCost_bind', memoryCost_alloc, ha_st, ha_res, memoryCost_bind', memoryCost_bind',
      memoryCost_write, memoryCost_pure]
    have := hr.2.1; omega
  · rw [hst_all, hres_all]; simp
  · intro j hj
    rw [hst_all, hres_all]; dsimp only
    rw [Function.update_of_ne (by omega)]
    have hlen_enc : (encodeArithProgs aps').length = 3 * aps'.length := length_encodeArithProgs aps'
    set t := j / 3
    have ht : t < aps'.length := by omega
    obtain ⟨hs0, hs1, hs2⟩ := hr.2.2.2.2 t ht
    change s2.mem (out2 + 1 + 3 * t) = (aps'[t]'ht).start at hs0
    change s2.mem (out2 + 1 + 3 * t + 1) = (aps'[t]'ht).step at hs1
    change s2.mem (out2 + 1 + 3 * t + 2) = (aps'[t]'ht).count at hs2
    obtain ⟨he0, he1, he2⟩ := encodeArithProgs_getElem_aux2 aps' t ht
    have hidx : ∀ {L : List ℕ} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := fun _ _ h ↦ by subst h; rfl
    have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hrem with r0 | r1 | r2
    · rw [show out2 + 1 + j = out2 + 1 + 3 * t by omega, hs0, ← he0]
      exact hidx _ _ (by omega)
    · rw [show out2 + 1 + j = out2 + 1 + 3 * t + 1 by omega, hs1, ← he1]
      exact hidx _ _ (by omega)
    · rw [show out2 + 1 + j = out2 + 1 + 3 * t + 2 by omega, hs2, ← he2]
      exact hidx _ _ (by omega)

private theorem realizes_filterAPStep :
    Realizes .exact filterAPStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let (((outPtr, out2), (lo, hi)), (k, j)) := d
        2 ≤ w ∧ Fits w (outPtr + 1 + 3 * k + 3) ∧ Fits w (out2 + 1 + 3 * j + 3) ∧
        Fits w (lo + s.mem (outPtr + 1 + 3 * k + 1) + 1) ∧ Fits w (hi + 1) ∧
        (2 ≤ s.mem (outPtr + 1 + 3 * k + 2) → s.mem (outPtr + 1 + 3 * k + 1) ≠ 0 →
          Fits w (s.mem (outPtr + 1 + 3 * k) +
            (s.mem (outPtr + 1 + 3 * k + 2) - 1) * s.mem (outPtr + 1 + 3 * k + 1) + 1) ∧
          Fits w (s.mem (outPtr + 1 + 3 * k + 2) + 1)))
      (fun _ _ ↦ 0) := by
  unfold filterAPStep
  realize [realizes_clipAPProg]
  all_goals
    rcases d with ⟨⟨⟨outPtr, out2⟩, ⟨lo, hi⟩⟩, ⟨k, j⟩⟩
    rcases h with ⟨hw2, hfitP, hfit2, hfitLo, hfitHi, hcn2⟩
    dsimp only at *
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    first
      | exact hw2 | exact hfitLo | exact hfitHi | exact hcn2
      | exact (show Fits w _ by unfold Fits; omega)
      | (with_reducible apply hfitP.of_le; omega)
      | (with_reducible apply hfit2.of_le; omega)

/-- Uniform `Realizes .exact` certificate for `filterAPsRangeProg` (`work = s.mem outPtr`). -/
theorem realizes_filterAPsRangeProg :
    Realizes .exact filterAPsRangeProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((outPtr, lo), hi) := d
        let m := s.mem outPtr
        2 ≤ w ∧ outPtr + 1 + 3 * m ≤ s.frontier ∧
        Fits w (s.frontier + 1 + 3 * m + 3) ∧ Fits w (hi + 1) ∧
        ∀ k < m,
          Fits w (lo + s.mem (outPtr + 1 + 3 * k + 1) + 1) ∧
          (2 ≤ s.mem (outPtr + 1 + 3 * k + 2) → s.mem (outPtr + 1 + 3 * k + 1) ≠ 0 →
            Fits w (s.mem (outPtr + 1 + 3 * k) +
              (s.mem (outPtr + 1 + 3 * k + 2) - 1) * s.mem (outPtr + 1 + 3 * k + 1) + 1) ∧
            Fits w (s.mem (outPtr + 1 + 3 * k + 2) + 1)))
      (fun d s ↦ s.mem d.1.1) := by
  unfold filterAPsRangeProg
  realize [realizes_filterAPStep]
  all_goals
    rcases d with ⟨⟨outPtr, lo⟩, hi⟩
    rcases h with ⟨hw2, hfront, hfitF, hfitHi, haps⟩
    dsimp only at *
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    try first
      | exact (show Fits w _ by unfold Fits; omega)
      | (with_reducible apply hfitF.of_le; omega)
      | omega
  · set m := s.mem outPtr
    set out2 := s.frontier
    apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) sc ↦
      st.1 + rem = m ∧ st.2 ≤ st.1 ∧ ∀ a < out2, sc.mem a = s.mem a)
    · intro rem st sc ⟨hsum, hle, hpre⟩
      dsimp only at *
      have hk : st.1 < m := by omega
      have h0 : sc.mem (outPtr + 1 + 3 * st.1) = s.mem (outPtr + 1 + 3 * st.1) :=
        hpre _ (by omega)
      have h1 : sc.mem (outPtr + 1 + 3 * st.1 + 1) = s.mem (outPtr + 1 + 3 * st.1 + 1) :=
        hpre _ (by omega)
      have h2 : sc.mem (outPtr + 1 + 3 * st.1 + 2) = s.mem (outPtr + 1 + 3 * st.1 + 2) :=
        hpre _ (by omega)
      obtain ⟨hlo_k, hcn_k⟩ := haps st.1 hk
      refine ⟨⟨hw2, hfitF.of_le (by omega), hfitF.of_le (by omega), by rw [h1]; exact hlo_k,
        hfitHi, by rw [h0, h1, h2]; exact hcn_k⟩, ?_, ?_, ?_⟩
      · unfold filterAPStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, (clipAPProg_spec w _ _ _ _ _ sc).2.2.1]
        split_ifs
        · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]; omega
        · rw [StateTransitionSpec.clientResult_pure]; omega
      · unfold filterAPStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, (clipAPProg_spec w _ _ _ _ _ sc).2.2.1]
        split_ifs
        · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]; omega
        · rw [StateTransitionSpec.clientResult_pure]; omega
      · intro a ha
        unfold filterAPStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, (clipAPProg_spec w _ _ _ _ _ sc).2.2.1]
        split_ifs
        · rw [StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_pure]
          dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hpre a ha
        · rw [StateTransitionSpec.clientState_pure]; exact hpre a ha
    · exact ⟨Nat.zero_add _, le_rfl, fun a ha ↦ by
        change clear s.mem s.frontier (1 + 3 * s.mem outPtr) a = s.mem a
        unfold clear; split_ifs <;> omega⟩

/-! ## 4. Packed-Input Bridge and Asymptotic Comparison to `n / Real.logb σ n` -/

/-- For `b < w` (`0 < w`), `packedWords n b w ≤ n + 2`. -/
theorem packedWords_le_add_two {n b w : ℕ} (hw : 0 < w) (hbw : b < w) :
    packedWords n b w ≤ n + 2 := by
  unfold packedWords
  have hmul : n * (b + 1) ≤ n * w := Nat.mul_le_mul_left n hbw
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have h1 : n * b + w - 1 < (n + 1) * w := by rw [Nat.add_one_mul]; omega
  have h2 : (n * b + w - 1) / w < n + 1 := (Nat.div_lt_iff_lt_mul hw).mpr h1
  omega

/-- On `Memory.State.init (encodePackedText σ w T)` (`base = 4`), `readPacked 4 (charBits σ) w`
decodes `T[j]` at every `j < T.length`. -/
theorem readPacked_init_encodePackedText {T : List ℕ} {σ w : ℕ}
    (hw : 0 < w) (hT : ∀ a ∈ T, a < σ) :
    ∀ j (hj : j < T.length),
      readPacked 4 (charBits σ) w (Memory.State.init (encodePackedText σ w T)).mem j = T[j]'hj := by
  intro j hj
  set b := charBits σ
  have hT_lt : ∀ a ∈ T, a < 2 ^ b := fun a ha ↦ lt_two_pow_charBits (hT a ha)
  have hwo := wordOffset_add_one_lt_packedWords (N := T.length) (k := b) hw hj
  have hagree : ∀ idx, idx < packedWords T.length b w →
      (Memory.State.init (encodePackedText σ w T)).mem (4 + idx) =
        packArrayMem 0 b w T idx := fun idx hidx ↦ by
    have hinit : ∀ (L : List ℕ) (a : ℕ), (Memory.State.init L).mem (a + 1) = L.getD a 0 :=
      fun _ _ ↦ rfl
    rw [show 4 + idx = (3 + idx) + 1 by omega, hinit, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_encodePackedText]; dsimp only [b] at hidx; omega),
      Option.getD_some]
    exact getElem_encodePackedText_add_three σ w T hidx
  have htr : readPacked 4 b w (Memory.State.init (encodePackedText σ w T)).mem j =
      readPacked 0 b w (packArrayMem 0 b w T) j := by
    unfold readPacked readBitSlice
    have h0 := hagree (wordOffset b w j) (by omega)
    have h1 := hagree (wordOffset b w j + 1) hwo
    rw [show 4 + wordOffset b w j + 1 = 4 + (wordOffset b w j + 1) by omega, h0, h1,
      Nat.zero_add]
  rw [htr]
  exact readPacked_packArrayMem hw hT_lt hj

/-- Exact real-valued asymptotic comparison: for all `2 ≤ n` and `2 ≤ σ`, our integer Word RAM
bound `n * charBits σ / max 1 (Nat.log 2 n)` satisfies
`(n * charBits σ / max 1 (Nat.log 2 n) : ℝ) ≤ 4 * (n / Real.logb σ n)`. -/
theorem sublinear_nat_le_real_logb {n σ : ℕ} (hn : 2 ≤ n) (hσ : 2 ≤ σ) :
    ((n * charBits σ / max 1 (Nat.log 2 n) : ℕ) : ℝ) ≤
      4 * ((n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)) := by
  have hlog2n_pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hmax : max 1 (Nat.log 2 n) = Nat.log 2 n := max_eq_right hlog2n_pos
  rw [hmax]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hσ_gt1 : (1 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 1 < σ by omega)
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) := by norm_num
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos h2_gt1
  have hlogσ_pos : (0 : ℝ) < Real.log (σ : ℝ) := Real.log_pos hσ_gt1
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hcb_le : (charBits σ : ℝ) ≤ 2 * Real.logb 2 (σ : ℝ) := by
    have hlog2σ_ge1 : 1 ≤ Nat.log 2 σ := Nat.le_log_of_pow_le (by decide) (by simpa using hσ)
    have hclog_le : charBits σ ≤ 2 * Nat.log 2 σ := by
      have h1 : Nat.clog 2 σ ≤ Nat.log 2 σ + 1 := by
        apply Nat.clog_le_of_le_pow
        exact (Nat.lt_pow_succ_log_self (by decide) σ).le
      exact charBits_le_of_le (by omega) (by omega)
    have hpow : ((2 ^ Nat.log 2 σ : ℕ) : ℝ) ≤ (σ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_le : (Nat.log 2 σ : ℝ) ≤ Real.logb 2 (σ : ℝ) := by
      rw [Real.le_logb_iff_rpow_le h2_gt1 (by positivity)]
      simpa [Real.rpow_natCast] using hpow
    calc (charBits σ : ℝ) ≤ ((2 * Nat.log 2 σ : ℕ) : ℝ) := by exact_mod_cast hclog_le
      _ = 2 * (Nat.log 2 σ : ℝ) := by push_cast; ring
      _ ≤ 2 * Real.logb 2 (σ : ℝ) := by linarith
  have hlogn_lt : Real.logb 2 (n : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) n).le
    have hlt : Real.logb 2 (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow h2_gt1 hn_pos, Real.rpow_natCast]
      exact hpow
    have h1 : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog2n_pos
    push_cast at hlt; linarith
  have hdiv_cast : ((n * charBits σ / Nat.log 2 n : ℕ) : ℝ) ≤
      (n : ℝ) * (charBits σ : ℝ) / (Nat.log 2 n : ℝ) := by
    have hmul : (n * charBits σ / Nat.log 2 n) * Nat.log 2 n ≤ n * charBits σ :=
      Nat.div_mul_le_self _ _
    have hmulR : ((n * charBits σ / Nat.log 2 n : ℕ) : ℝ) * (Nat.log 2 n : ℝ) ≤
        (n : ℝ) * (charBits σ : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by exact_mod_cast (show 0 < Nat.log 2 n by omega))).mpr hmulR
  have hlogb_eq : Real.logb (σ : ℝ) (n : ℝ) = Real.logb 2 (n : ℝ) / Real.logb 2 (σ : ℝ) := by
    simp only [Real.logb]; field_simp
  have hlog2σ_pos : (0 : ℝ) < Real.logb 2 (σ : ℝ) := by
    rw [Real.logb]; exact div_pos hlogσ_pos hlog2_pos
  have hlog2n_posR : (0 : ℝ) < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]; exact div_pos hlogn_pos hlog2_pos
  have hlogn_nat_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by
    exact_mod_cast (show 0 < Nat.log 2 n by omega)
  calc ((n * charBits σ / Nat.log 2 n : ℕ) : ℝ)
      ≤ (n : ℝ) * (charBits σ : ℝ) / (Nat.log 2 n : ℝ) := hdiv_cast
    _ ≤ (n : ℝ) * (2 * Real.logb 2 (σ : ℝ)) / (Nat.log 2 n : ℝ) := by
        gcongr
    _ ≤ (n : ℝ) * (2 * Real.logb 2 (σ : ℝ)) / (Real.logb 2 (n : ℝ) / 2) := by
        gcongr; linarith
    _ = 4 * ((n : ℝ) / Real.logb (σ : ℝ) (n : ℝ)) := by
        rw [hlogb_eq]; field_simp; ring

end Papers.arxiv_2409_14559

end
