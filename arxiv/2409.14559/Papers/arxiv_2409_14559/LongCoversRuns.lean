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

public import Papers.arxiv_2409_14559.LongCoversPerExt
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith


/-!
# Sublinear-Time Maximal Period-`p` Runs Enumeration (`arXiv:2409.14559`)

This module implements `findPeriodRunsProg`: for `c ≥ 4`, `1 ≤ p`, `2 * p ≤ c`, `c ≤ n`, enumerates
ALL maximal period-`p` runs `[rL, rR)` of length `≥ c` in a `b`-bit packed text `T` in strictly
increasing order (with `rR_i ≤ rL_{i+1} + p - 1`) in `O(n / c)` Word RAM time using anchor stride
`s = (c - p) / 2` and the `O(1 + dist / c)` right/left extensions from `LongCoversPerExt`.

## Main definitions

* `Papers.arxiv_2409_14559.checkAnchorRunProg`: tests an anchor window and extends if periodic.
* `Papers.arxiv_2409_14559.findPeriodRunsStep`: one anchor-scan step.
* `Papers.arxiv_2409_14559.findPeriodRunsProg`: `O(n / c)` maximal period-`p` run finder.

## Main results

* `Papers.arxiv_2409_14559.findPeriodRunsProg_spec`, `realizes_findPeriodRunsProg`: exact
  completeness, maximality, ordering, overlap bound, and uniform `Realizes .exact` certificate.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## `findPeriodRunsProg` (All Maximal Period-`p` Runs of Length `≥ c`) -/

/-- Checks anchor `a` (`a + s + p ≤ n`), extends right and left if `T[a..a+s) = T[a+p..a+p+s)`,
and records `(rL, rR)` into `(runL[cnt], runR[cnt])` if `rR - rL ≥ c`. -/
@[expose] def checkAnchorRunProg
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ)) ×
      (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × ℕ) :=
  let (((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), s)),
      (a, (cnt, lastR))) := d
  do
    let x ← readBlockProg (((base, a), (b, w)), s * b)
    let y ← readBlockProg (((base, a + p), (b, w)), s * b)
    if x = y then do
      let rR ← packedPerRightProg (((((base, n), (b, w)), (c, fdTbl)), p), a + s + p)
      let rL ← packedPerLeftProg (((((base, n), (b, w)), (c, tzTbl)), p), a)
      if rL + c ≤ rR then do
        Memory.write (runL + cnt) rL
        Memory.write (runR + cnt) rR
        pure (cnt + 1, rR)
      else pure (cnt, lastR)
    else pure (cnt, lastR)

/-- Work function for `checkAnchorRunProg`. -/
@[expose] def checkAnchorRunWork
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ)) ×
      (ℕ × (ℕ × ℕ))) (sc : Memory.State) : ℕ :=
  let (((((base, n), (b, w)), ((c, p), _)), (_, s)), (a, _)) := d
  let x := readBitSlice base (wordOffset b w a) (bitOffset b w a) (s * b) w sc.mem
  let y := readBitSlice base (wordOffset b w (a + p)) (bitOffset b w (a + p)) (s * b) w sc.mem
  if x = y then
    (perExtR (readPacked base b w sc.mem) n p (a + s + p) / c + 1) +
    (perExtL (readPacked base b w sc.mem) p a / c + 1)
  else 0

/-- One anchor step of `findPeriodRunsProg` at anchor index `k` (`a = k * s`). -/
@[expose] def findPeriodRunsStep
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ)) ×
      (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let (cfg, (k, (cnt, lastR))) := d
  let s := cfg.2.2
  let p := cfg.1.2.1.2
  let a := k * s
  if lastR < a + s + p then do
    let res ← checkAnchorRunProg (cfg, (a, (cnt, lastR)))
    pure (k + 1, res)
  else pure (k + 1, (cnt, lastR))

/-- Work function for `findPeriodRunsStep`. -/
@[expose] def findPeriodRunsStepWork
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ)) ×
      (ℕ × (ℕ × ℕ))) (sc : Memory.State) : ℕ :=
  let (cfg, (k, (_, lastR))) := d
  let s := cfg.2.2
  let p := cfg.1.2.1.2
  if lastR < k * s + s + p then checkAnchorRunWork (cfg, (k * s, (0, lastR))) sc else 0

/-- Enumerates all maximal period-`p` runs of length `≥ c` in `O(n / c)` Word RAM time, returning
`((runL, runR), numRuns)` with newly allocated `runL = s.frontier`, `runR = s.frontier + maxRuns`
where `maxRuns = 2 * (n / c) + 2`. -/
def findPeriodRunsProg
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) : Memory.Prog ((ℕ × ℕ) × ℕ) :=
  let (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))) := d
  let s := (c - p) / 2
  let numAnchors := (n - (s + p)) / s + 1
  let maxRuns := 2 * (n / c) + 2
  do
    let runL ← Memory.alloc maxRuns
    let runR ← Memory.alloc maxRuns
    let res ← iterate findPeriodRunsStep
      ((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), s))
      numAnchors (0, (0, 0))
    pure ((runL, runR), res.2.1)

private theorem stride_bounds {c p : ℕ} (hc4 : 4 ≤ c) (hp1 : 1 ≤ p) (h2p : 2 * p ≤ c) :
    let s := (c - p) / 2
    1 ≤ s ∧ s < c ∧ 2 * s - 1 + p < c ∧ c ≤ 6 * s := by
  dsimp only; omega

private theorem readBitSlice_eq_iff_readPacked {base b w len pos1 pos2 : ℕ} {mem : ℕ → ℕ}
    (hb : 0 < b) (hlb : len * b < w) :
    readBitSlice base (wordOffset b w pos1) (bitOffset b w pos1) (len * b) w mem =
      readBitSlice base (wordOffset b w pos2) (bitOffset b w pos2) (len * b) w mem ↔
    ∀ t < len, readPacked base b w mem (pos1 + t) = readPacked base b w mem (pos2 + t) := by
  have hw : 0 < w := by omega
  have hbit : ∀ pos t r, t < len → r < b →
      (readBitSlice base (wordOffset b w pos) (bitOffset b w pos) (len * b) w mem).testBit
          (t * b + r) = (readPacked base b w mem (pos + t)).testBit r := by
    intro pos t r ht hr
    have hbw : b ≤ w := by
      have : 1 * b ≤ len * b := Nat.mul_le_mul_right b (by omega); omega
    have htr : t * b + r < len * b := by
      have : (t + 1) * b ≤ len * b := Nat.mul_le_mul_right b (by omega)
      rw [Nat.add_one_mul] at this; omega
    rw [readBitSlice_testBit (bitOffset_lt hw) hlb.le mem htr,
      readPacked, readBitSlice_testBit (bitOffset_lt hw) hbw mem hr,
      wordOffset_mul_add_bitOffset, wordOffset_mul_add_bitOffset]
    have heq : pos * b + (t * b + r) = (pos + t) * b + r := by rw [Nat.add_mul]; omega
    rw [heq]
  constructor
  · intro heq t ht
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < b
    · rw [← hbit pos1 t r ht hr, ← hbit pos2 t r ht hr, heq]
    · have h1 := Nat.testBit_lt_two_pow ((readBitSlice_lt base (wordOffset b w (pos1 + t))
        (bitOffset b w (pos1 + t)) b w mem).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : b ≤ r)))
      have h2 := Nat.testBit_lt_two_pow ((readBitSlice_lt base (wordOffset b w (pos2 + t))
        (bitOffset b w (pos2 + t)) b w mem).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : b ≤ r)))
      exact h1.trans h2.symm
  · intro hall
    apply Nat.eq_of_testBit_eq; intro bit
    by_cases hlt : bit < len * b
    · set t := bit / b; set r := bit % b
      have ht : t < len := (Nat.div_lt_iff_lt_mul hb).mpr hlt
      have hr : r < b := Nat.mod_lt bit hb
      have htr : t * b + r = bit := by
        have hdm := Nat.div_add_mod bit b; rw [Nat.mul_comm] at hdm; exact hdm
      rw [← htr, hbit pos1 t r ht hr, hbit pos2 t r ht hr, hall t ht]
    · have h1 := Nat.testBit_lt_two_pow ((readBitSlice_lt base (wordOffset b w pos1)
        (bitOffset b w pos1) (len * b) w mem).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : len * b ≤ bit)))
      have h2 := Nat.testBit_lt_two_pow ((readBitSlice_lt base (wordOffset b w pos2)
        (bitOffset b w pos2) (len * b) w mem).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : len * b ≤ bit)))
      exact h1.trans h2.symm

/-- Core loop specification of `iterate findPeriodRunsStep` directly on `readPacked base b w s.mem`,
shared by both `findPeriodRunsProg_spec` and `realizes_findPeriodRunsProg`. -/
private theorem findPeriodRunsLoop_spec
    {w base n b c p fdTbl tzTbl runL runR : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc4 : 4 ≤ c) (hp1 : 1 ≤ p) (h2p : 2 * p ≤ c) (hcn : c ≤ n) (hcb : c * b < w)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (htz_front : tzTbl + 2 ^ (c * b) ≤ s.frontier)
    (hrunL_front : runL + (2 * (n / c) + 2) ≤ s.frontier)
    (hrunR_front : runR + (2 * (n / c) + 2) ≤ s.frontier)
    (hrun_disj : runL + (2 * (n / c) + 2) ≤ runR)
    (hdisjP1 : runL + (2 * (n / c) + 2) ≤ base ∨ base + packedWords n b w ≤ runL)
    (hdisjP2 : runR + (2 * (n / c) + 2) ≤ base ∨ base + packedWords n b w ≤ runR)
    (hdisjFd1 : runL + (2 * (n / c) + 2) ≤ fdTbl ∨ fdTbl + 2 ^ (c * b) ≤ runL)
    (hdisjFd2 : runR + (2 * (n / c) + 2) ≤ fdTbl ∨ fdTbl + 2 ^ (c * b) ≤ runR)
    (hdisjTz1 : runL + (2 * (n / c) + 2) ≤ tzTbl ∨ tzTbl + 2 ^ (c * b) ≤ runL)
    (hdisjTz2 : runR + (2 * (n / c) + 2) ≤ tzTbl ∨ tzTbl + 2 ^ (c * b) ≤ runR)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
    (htz : ∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x)
    (hfitN : Fits w (n + 1)) :
    let str := (c - p) / 2
    let numAnchors := (n - (str + p)) / str + 1
    let maxRuns := 2 * (n / c) + 2
    let cfg := ((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), str))
    let prog := iterate findPeriodRunsStep cfg numAnchors (0, (0, 0))
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    let f := readPacked base b w s.mem
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 16 * numAnchors + 20 * (n / c) + 20 ∧
    iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg numAnchors (0, (0, 0)) s ≤
      3 * numAnchors + 4 * (n / c) + 4 ∧
    s'.frontier = s.frontier ∧
    (∀ a, (a < runL ∨ runL + maxRuns ≤ a) → (a < runR ∨ runR + maxRuns ≤ a) → s'.mem a = s.mem a) ∧
    res.2.1 < maxRuns ∧
    (∀ i < res.2.1, IsMaxPeriodRun f n p c (s'.mem (runL + i)) (s'.mem (runR + i))) ∧
    (∀ i, i + 1 < res.2.1 →
      s'.mem (runR + i) ≤ s'.mem (runL + (i + 1)) + p - 1 ∧
      s'.mem (runL + i) < s'.mem (runL + (i + 1)) ∧
      s'.mem (runR + i) < s'.mem (runR + (i + 1))) ∧
    (∀ rL rR, IsMaxPeriodRun f n p c rL rR →
      ∃ i < res.2.1, s'.mem (runL + i) = rL ∧ s'.mem (runR + i) = rR) := by
  have ⟨hstr1, hstr_lt_c, hstr_span, h6s⟩ := stride_bounds hc4 hp1 h2p
  set str := (c - p) / 2
  set numAnchors := (n - (str + p)) / str + 1
  set maxRuns := 2 * (n / c) + 2
  set cfg := ((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), str))
  set f := readPacked base b w s.mem
  have hsb : str * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b hstr_lt_c.le) hcb
  have hcnt_bound : ∀ cnt lastR, c * cnt ≤ 2 * lastR → lastR ≤ n → cnt < maxRuns := by
    intro cnt lastR hmul hle
    have hdm := Nat.div_add_mod n c
    have hml := Nat.mod_lt n (show 0 < c by omega)
    dsimp only [maxRuns]
    have : c * cnt < c * (2 * (n / c) + 2) := by
      have h1 : c * (2 * (n / c) + 2) = 2 * (c * (n / c) + c) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hgo : ∀ rem k cnt lastR (sc : Memory.State),
      k + rem = numAnchors →
      c * cnt ≤ 2 * lastR → lastR ≤ n →
      (cnt = 0 → lastR = 0) →
      (0 < cnt → sc.mem (runR + (cnt - 1)) = lastR ∧ sc.mem (runL + (cnt - 1)) < k * str) →
      sc.frontier = s.frontier →
      (∀ a, (a < runL ∨ runL + maxRuns ≤ a) →
        (a < runR ∨ runR + maxRuns ≤ a) → sc.mem a = s.mem a) →
      (∀ i < cnt, IsMaxPeriodRun f n p c (sc.mem (runL + i)) (sc.mem (runR + i))) →
      (∀ i, i + 1 < cnt →
        sc.mem (runR + i) ≤ sc.mem (runL + (i + 1)) + p - 1 ∧
        sc.mem (runL + i) < sc.mem (runL + (i + 1)) ∧
        sc.mem (runR + i) < sc.mem (runR + (i + 1))) →
      (∀ rL rR, IsMaxPeriodRun f n p c rL rR →
        (∃ k' < k, rL ≤ k' * str ∧ k' * str + str + p ≤ rR) →
        ∃ i < cnt, sc.mem (runL + i) = rL ∧ sc.mem (runR + i) = rR) →
      let prog := iterate findPeriodRunsStep cfg rem (k, (cnt, lastR))
      let res := (Memory.spec 0).clientResult sc prog
      let sEnd := (Memory.spec 0).clientState sc prog
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc prog) ∧
      c * memoryCost prog sc ≤ 16 * c * rem + 20 * (n - lastR) ∧
      c * iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg rem (k, (cnt, lastR)) sc ≤
        3 * c * rem + 4 * (n - lastR) ∧
      sEnd.frontier = s.frontier ∧
      (∀ a, (a < runL ∨ runL + maxRuns ≤ a) →
        (a < runR ∨ runR + maxRuns ≤ a) → sEnd.mem a = s.mem a) ∧
      res.2.1 < maxRuns ∧
      (∀ i < res.2.1, IsMaxPeriodRun f n p c (sEnd.mem (runL + i)) (sEnd.mem (runR + i))) ∧
      (∀ i, i + 1 < res.2.1 →
        sEnd.mem (runR + i) ≤ sEnd.mem (runL + (i + 1)) + p - 1 ∧
        sEnd.mem (runL + i) < sEnd.mem (runL + (i + 1)) ∧
        sEnd.mem (runR + i) < sEnd.mem (runR + (i + 1))) ∧
      (∀ rL rR, IsMaxPeriodRun f n p c rL rR →
        (∃ k' < numAnchors, rL ≤ k' * str ∧ k' * str + str + p ≤ rR) →
        ∃ i < res.2.1, sEnd.mem (runL + i) = rL ∧ sEnd.mem (runR + i) = rR) := by
    intro rem; induction rem with
    | zero =>
      intro k cnt lastR sc hk hcm hln _ _ hfr hpre hruns hord hcov
      have hk_eq : k = numAnchors := by omega
      subst hk_eq
      refine ⟨validHistory_pure w sc _,
        by rw [iterate, memoryCost_pure]; omega,
        by rw [iterationWork]; omega,
        by rw [iterate, StateTransitionSpec.clientState_pure]; exact hfr,
        fun a h1 h2 ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hpre a h1 h2,
        by rw [iterate, StateTransitionSpec.clientResult_pure]; exact hcnt_bound cnt lastR hcm hln,
        fun i hi ↦ by
          rw [iterate, StateTransitionSpec.clientState_pure]
          rw [iterate, StateTransitionSpec.clientResult_pure] at hi; exact hruns i hi,
        fun i hi ↦ by
          rw [iterate, StateTransitionSpec.clientState_pure]
          rw [iterate, StateTransitionSpec.clientResult_pure] at hi; exact hord i hi,
        fun rL rR hr hex ↦ by
          rw [iterate, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
          exact hcov rL rR hr hex⟩
    | succ rem ih =>
      intro k cnt lastR sc hk hcm hln hcnt0 hcnt_pos hfr hpre hruns hord hcov
      have hk_lt : k < numAnchors := by omega
      set a := k * str
      have ha_le : a + str + p ≤ n := by
        have h1 : k ≤ (n - (str + p)) / str := by dsimp only [numAnchors] at hk_lt; omega
        have h2 : k * str ≤ (n - (str + p)) / str * str := Nat.mul_le_mul_right str h1
        have h3 : (n - (str + p)) / str * str ≤ n - (str + p) := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
        omega
      have hcnt_lt_max : cnt < maxRuns := hcnt_bound cnt lastR hcm hln
      have hsc_read : ∀ t < n, readPacked base b w sc.mem t = f t := fun t ht ↦
        readPacked_congr (base := base) (N := n) (k := b) (w := w) (by
          have : 1 * b ≤ c * b := Nat.mul_le_mul_right b (by omega); omega)
          (fun addr haddr ↦ hpre addr (by omega) (by omega)) ht
      have hsc_fd : ∀ x < 2 ^ (c * b), sc.mem (fdTbl + x) = firstNonzeroChunk b c x :=
        fun x hx ↦ by rw [hpre _ (by omega) (by omega)]; exact hfd x hx
      have hsc_tz : ∀ x < 2 ^ (c * b), sc.mem (tzTbl + x) = trailZeroChunks b c x :=
        fun x hx ↦ by rw [hpre _ (by omega) (by omega)]; exact htz x hx
      have hsc_perR : ∀ pos, p ≤ pos → pos ≤ n →
          perExtR (readPacked base b w sc.mem) n p pos = perExtR f n p pos := by
        intro pos hppos hposn
        have hsp := perExtR_spec f n p pos
        have hle := perExtR_le f n p pos
        apply perExtR_eq_of_match (by omega)
        · intro t ht
          have hm := hsp.1 t ht
          rw [hsc_read (pos + t) hm.1, hsc_read (pos + t - p) (by omega)]; exact hm.2
        · rcases hsp.2 with he | ⟨hlt, hne⟩
          · left; omega
          · right; rw [hsc_read _ hlt, hsc_read _ (by omega)]; exact hne
      have hsc_perL : ∀ pos, pos + p ≤ n →
          perExtL (readPacked base b w sc.mem) p pos = perExtL f p pos := by
        intro pos hposp
        have hsp := perExtL_spec f p pos
        have hle := perExtL_le f p pos
        apply perExtL_eq_of_match hle
        · intro t ht
          have hm := hsp.1 t ht
          rw [hsc_read (pos - 1 - t) (by omega), hsc_read (pos - 1 - t + p) (by omega)]; exact hm.2
        · rcases hsp.2 with he | ⟨hlt, hne⟩
          · left; exact he
          · right; rw [hsc_read _ (by omega), hsc_read _ (by omega)]; exact hne
      by_cases hskip : lastR < k * str + str + p
      · set x := readBitSlice base (wordOffset b w a) (bitOffset b w a) (str * b) w sc.mem
        set y := readBitSlice base (wordOffset b w (a + p)) (bitOffset b w (a + p))
          (str * b) w sc.mem
        by_cases hxy : x = y
        · have hmatch_a : ∀ t < str, f (a + t) = f (a + p + t) := fun t ht ↦ by
            have h1 := (readBitSlice_eq_iff_readPacked (base := base) (b := b) (w := w)
              (len := str) (pos1 := a) (pos2 := a + p) (mem := sc.mem) hb hsb).mp hxy t ht
            rw [hsc_read (a + t) (by omega), hsc_read (a + p + t) (by omega)] at h1; exact h1
          have hR := packedPerRightProg_spec (w := w) (base := base) (n := n) (b := b) (c := c)
            (fdTbl := fdTbl) (p := p) (pos := a + str + p) (s := sc) hb (by omega) hcb
            (by omega) ha_le (by omega) (by omega) hsc_fd
          have hL := packedPerLeftProg_spec (w := w) (base := base) (n := n) (b := b) (c := c)
            (tzTbl := tzTbl) (p := p) (pos := a) (s := sc) hb (by omega) hcb
            (by omega) (by omega) (by omega) hsc_tz
          set dR := perExtR f n p (a + str + p)
          set dL := perExtL f p a
          set rR := a + str + p + dR
          set rL := a - dL
          have hdR_eq : perExtR (readPacked base b w sc.mem) n p (a + str + p) = dR :=
            hsc_perR (a + str + p) (by omega) ha_le
          have hdL_eq : perExtL (readPacked base b w sc.mem) p a = dL :=
            hsc_perL a (by omega)
          have hdR_le : rR ≤ n := by
            have := perExtR_le f n p (a + str + p)
            dsimp only [rR, dR]; omega
          have hdL_le : dL ≤ a := perExtL_le f p a
          have hper_run : (∀ j, rL ≤ j → j + p < rR → f j = f (j + p)) ∧
              (rL = 0 ∨ f (rL - 1) ≠ f (rL - 1 + p)) ∧
              (rR = n ∨ f rR ≠ f (rR - p)) := by
            have hspR := perExtR_spec f n p (a + str + p)
            have hspL := perExtL_spec f p a
            refine ⟨fun j hj1 hj2 ↦ ?_, ?_, ?_⟩
            · by_cases hja : j < a
              · have h1 := (hspL.1 (a - 1 - j) (by dsimp only [rL, dL] at hj1 ⊢; omega)).2
                have heq : a - 1 - (a - 1 - j) = j := by omega
                rw [heq] at h1; exact h1
              · by_cases hjas : j < a + str
                · have h1 := hmatch_a (j - a) (by omega)
                  have he1 : a + (j - a) = j := by omega
                  have he2 : a + p + (j - a) = j + p := by omega
                  rw [he1, he2] at h1; exact h1
                · have h1 := (hspR.1 (j + p - (a + str + p))
                    (by dsimp only [rR, dR] at hj2 ⊢; omega)).2
                  have he1 : a + str + p + (j + p - (a + str + p)) = j + p := by omega
                  rw [he1, Nat.add_sub_cancel] at h1; exact h1.symm
            · rcases hspL.2 with h0 | ⟨hlt, hne⟩
              · left; dsimp only [rL, dL]; omega
              · right; have heq : rL - 1 = a - 1 - dL := by dsimp only [rL]; omega
                rw [heq]; exact hne
            · rcases hspR.2 with hn' | ⟨_, hne⟩
              · left; dsimp only [rR, dR] at hdR_le ⊢; omega
              · right; exact hne
          by_cases hlong : rL + c ≤ rR
          · have hlong' : a - dL + c ≤ a + str + p + dR := hlong
            have hmax_cur : IsMaxPeriodRun f n p c rL rR :=
              ⟨hlong, hdR_le, hper_run.1, hper_run.2.1, hper_run.2.2⟩
            have hstep_hv : (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
                (findPeriodRunsStep (cfg, (k, (cnt, lastR))))) := by
              unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              refine validHistory_bind_step (validHistory_bind_step
                (validHistory_readBlockProg (N := n) (by omega) (by omega) (by omega)) ?_)
                (validHistory_pure w _ _)
              rw [clientState_readBlockProg, clientResult_readBlockProg]
              refine validHistory_bind_step
                (validHistory_readBlockProg (N := n) (by omega) (by omega) (by omega)) ?_
              rw [clientState_readBlockProg, clientResult_readBlockProg]
              change (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
                (if x = y then _ else _))
              simp only [hxy, ↓reduceIte]
              refine validHistory_bind_step hR.1 ?_
              rw [hR.2.2.1, hR.2.2.2, hdR_eq]
              refine validHistory_bind_step hL.1 ?_
              rw [hL.2.2.1, hL.2.2.2, hdL_eq]
              simp only [hlong', ↓reduceIte]
              refine validHistory_write_bind (by omega) (hfitN.of_le (by omega)) ?_
              exact validHistory_write_bind (by dsimp only; omega)
                (hfitN.of_le (by dsimp only [rR] at hdR_le; omega))
                (validHistory_pure w _ _)
            have hstep_cost : memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc ≤
                16 + 5 * (dR / c) + 5 * (dL / c) := by
              unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_bind', memoryCost_readBlockProg,
                clientState_readBlockProg, clientResult_readBlockProg,
                memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
                clientResult_readBlockProg]
              change _ + (_ + memoryCost (if x = y then _ else _) sc) + memoryCost _ _ ≤ _
              simp only [hxy, ↓reduceIte]
              rw [memoryCost_bind', hR.2.2.1, hR.2.2.2, hdR_eq,
                memoryCost_bind', hL.2.2.1, hL.2.2.2, hdL_eq]
              simp only [hlong', ↓reduceIte]
              rw [memoryCost_bind', memoryCost_write, clientState_write,
                memoryCost_bind', memoryCost_write, memoryCost_pure, memoryCost_pure]
              have cR := hR.2.1; have cL := hL.2.1
              rw [hdR_eq] at cR; rw [hdL_eq] at cL
              dsimp only [a] at cR cL; omega
            set sNext : Memory.State :=
              ⟨Function.update (Function.update sc.mem (runL + cnt) rL) (runR + cnt) rR,
                sc.frontier⟩
            have hstep_st : (Memory.spec 0).clientState sc
                (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) = sNext := by
              unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
                clientState_readBlockProg, clientResult_readBlockProg,
                StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                clientResult_readBlockProg]
              change (Memory.spec 0).clientState
                ((Memory.spec 0).clientState sc (if x = y then _ else _)) (pure _) = sNext
              simp only [hxy, ↓reduceIte]
              rw [StateTransitionSpec.clientState_bind, hR.2.2.1, hR.2.2.2, hdR_eq,
                StateTransitionSpec.clientState_bind, hL.2.2.1, hL.2.2.2, hdL_eq]
              simp only [hlong', ↓reduceIte]
              rw [StateTransitionSpec.clientState_bind, clientState_write,
                StateTransitionSpec.clientState_bind, clientState_write,
                StateTransitionSpec.clientState_pure, StateTransitionSpec.clientState_pure]
            have hstep_res : (Memory.spec 0).clientResult sc
                (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) = (k + 1, (cnt + 1, rR)) := by
              unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
                clientState_readBlockProg, clientResult_readBlockProg,
                StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
                clientResult_readBlockProg]
              change (Memory.spec 0).clientResult _
                (pure (k + 1, (Memory.spec 0).clientResult sc (if x = y then _ else _))) = _
              rw [StateTransitionSpec.clientResult_pure]
              simp only [hxy, ↓reduceIte]
              rw [StateTransitionSpec.clientResult_bind, hR.2.2.1, hR.2.2.2, hdR_eq,
                StateTransitionSpec.clientResult_bind, hL.2.2.1, hL.2.2.2, hdL_eq]
              simp only [hlong', ↓reduceIte]
              rw [StateTransitionSpec.clientResult_bind, clientState_write,
                StateTransitionSpec.clientResult_bind, clientState_write,
                StateTransitionSpec.clientResult_pure]
            have hwork_step : findPeriodRunsStepWork (cfg, (k, (cnt, lastR))) sc =
                (dR / c + 1) + (dL / c + 1) := by
              unfold findPeriodRunsStepWork checkAnchorRunWork; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              change (if x = y then
                (perExtR (readPacked base b w sc.mem) n p (a + str + p) / c + 1) +
                (perExtL (readPacked base b w sc.mem) p a / c + 1) else 0) = _
              simp only [hxy, ↓reduceIte, hdR_eq, hdL_eq]
            -- Key overlap & telescoping bound: `rR - rL ≤ 2 * (rR - lastR)`
            have hoverlap_prev : 0 < cnt → lastR ≤ rL + p - 1 := fun hcp ↦ by
              have hprev := hruns (cnt - 1) (by omega)
              have hpr := (hcnt_pos hcp).1
              have hne : sc.mem (runL + (cnt - 1)) ≠ rL ∨ sc.mem (runR + (cnt - 1)) ≠ rR :=
                Or.inr (by omega)
              have := maxPeriodRun_overlap_le (by omega) hprev hmax_cur hne (by omega)
              omega
            have hspan_le : rR - rL ≤ 2 * (rR - lastR) := by
              by_cases hcp : cnt = 0
              · have hl0 := hcnt0 hcp; omega
              · have := hoverlap_prev (by omega); omega
            have hcm' : c * (cnt + 1) ≤ 2 * rR := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            have hsNext_L : ∀ i < cnt + 1, sNext.mem (runL + i) =
                if i = cnt then rL else sc.mem (runL + i) := fun i hi ↦ by
              dsimp only [sNext]
              rw [Function.update_of_ne (by omega)]
              by_cases hic : i = cnt
              · subst hic; simp [Function.update_self]
              · rw [Function.update_of_ne (by omega)]; simp [hic]
            have hsNext_R : ∀ i < cnt + 1, sNext.mem (runR + i) =
                if i = cnt then rR else sc.mem (runR + i) := fun i hi ↦ by
              dsimp only [sNext]
              by_cases hic : i = cnt
              · subst hic; simp [Function.update_self]
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [hic]
            have ih' := ih (k + 1) (cnt + 1) rR sNext (by omega) hcm' hdR_le
              (fun h ↦ by omega)
              (fun _ ↦ by
                rw [Nat.add_sub_cancel, hsNext_R cnt (by omega), hsNext_L cnt (by omega)]
                simp only [↓reduceIte, true_and]; rw [Nat.add_one_mul]; omega)
              hfr
              (fun addr h1 h2 ↦ by
                dsimp only [sNext]
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hpre addr h1 h2)
              (fun i hi ↦ by
                rw [hsNext_L i hi, hsNext_R i hi]
                split_ifs with hic
                · exact hmax_cur
                · exact hruns i (by omega))
              (fun i hi ↦ by
                rw [hsNext_L i (by omega), hsNext_R i (by omega),
                  hsNext_L (i + 1) (by omega), hsNext_R (i + 1) (by omega)]
                by_cases hic : i + 1 = cnt
                · have hne1 : i ≠ cnt := by omega
                  simp only [hne1, hic, ↓reduceIte]
                  have hi_eq : i = cnt - 1 := by omega
                  subst hi_eq
                  have h1 := hoverlap_prev (by omega)
                  have h2 := (hcnt_pos (by omega)).1
                  have hprev := (hruns (cnt - 1) (by omega)).1
                  exact ⟨by omega, by omega, by omega⟩
                · have hne1 : i ≠ cnt := by omega
                  simp only [hne1, hic, ↓reduceIte]
                  exact hord i (by omega))
              (fun rL0 rR0 hr0 ⟨k', hk', hka1, hka2⟩ ↦ by
                by_cases hk'k : k' < k
                · obtain ⟨i, hi, hiL, hiR⟩ := hcov rL0 rR0 hr0 ⟨k', hk'k, hka1, hka2⟩
                  refine ⟨i, by omega, ?_, ?_⟩
                  · rw [hsNext_L i (by omega)]; simp [show i ≠ cnt by omega, hiL]
                  · rw [hsNext_R i (by omega)]; simp [show i ≠ cnt by omega, hiR]
                · have hk'_eq : k' = k := by omega
                  subst hk'_eq
                  have ⟨heqL, heqR⟩ := maxPeriodRun_eq_of_contains (by omega) hstr1 hmax_cur hr0
                    ⟨by omega, by omega⟩ ⟨hka1, hka2⟩
                  refine ⟨cnt, by omega, ?_, ?_⟩
                  · rw [hsNext_L cnt (by omega)]; simp [heqL]
                  · rw [hsNext_R cnt (by omega)]; simp [heqR])
            have hmdR : c * (dR / c) ≤ dR := Nat.mul_div_le dR c
            have hmdL : c * (dL / c) ≤ dL := Nat.mul_div_le dL c
            have hdR_dL : dR + dL ≤ rR - rL := by omega
            rw [show iterate findPeriodRunsStep cfg (rem + 1) (k, (cnt, lastR)) =
                  findPeriodRunsStep (cfg, (k, (cnt, lastR))) >>=
                    iterate findPeriodRunsStep cfg rem from rfl]
            refine ⟨validHistory_bind_step hstep_hv (by rw [hstep_st, hstep_res]; exact ih'.1),
              ?_, ?_,
              by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.2.1,
              fun addr h1 h2 ↦ by
                rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
                exact ih'.2.2.2.2.1 addr h1 h2,
              by rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res]
                 exact ih'.2.2.2.2.2.1,
              fun i hi ↦ by
                rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
                rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res] at hi
                exact ih'.2.2.2.2.2.2.1 i hi,
              fun i hi ↦ by
                rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
                rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res] at hi
                exact ih'.2.2.2.2.2.2.2.1 i hi,
              fun rL0 rR0 hr0 hex ↦ by
                rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
                  hstep_st, hstep_res]
                exact ih'.2.2.2.2.2.2.2.2 rL0 rR0 hr0 hex⟩
            · rw [memoryCost_bind', hstep_st, hstep_res]
              have hih := ih'.2.1
              have hmul_step : c * memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc ≤
                  16 * c + 5 * (c * (dR / c)) + 5 * (c * (dL / c)) := by
                have h1 := Nat.mul_le_mul_left c hstep_cost
                have h2 : c * (16 + 5 * (dR / c) + 5 * (dL / c)) =
                    16 * c + 5 * (c * (dR / c)) + 5 * (c * (dL / c)) := by ring
                omega
              have hmul_add : c * (memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc +
                  memoryCost (iterate findPeriodRunsStep cfg rem (k + 1, (cnt + 1, rR))) sNext) =
                  c * memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc +
                  c * memoryCost
                    (iterate findPeriodRunsStep cfg rem (k + 1, (cnt + 1, rR))) sNext := by ring
              have h16 : 16 * c * (rem + 1) = 16 * c + 16 * c * rem := by ring
              omega
            · rw [iterationWork, hstep_st, hstep_res, hwork_step]
              have hih := ih'.2.2.1
              have hmul_add : c * ((dR / c + 1) + (dL / c + 1) +
                  iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg rem
                    (k + 1, (cnt + 1, rR)) sNext + 1) =
                  c * (dR / c) + c * (dL / c) + 3 * c +
                  c * iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg rem
                    (k + 1, (cnt + 1, rR)) sNext := by ring
              have h3c : 3 * c * (rem + 1) = 3 * c + 3 * c * rem := by ring
              omega
          · -- Short spurious match (`rR - rL < c`): `dR / c = 0`, `dL / c = 0`, state unchanged!
            have hdR0 : dR / c = 0 := Nat.div_eq_of_lt (by omega)
            have hdL0 : dL / c = 0 := Nat.div_eq_of_lt (by omega)
            have hstep_hv : (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
                (findPeriodRunsStep (cfg, (k, (cnt, lastR))))) := by
              unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              refine validHistory_bind_step (validHistory_bind_step
                (validHistory_readBlockProg (N := n) (by omega) (by omega) (by omega)) ?_)
                (validHistory_pure w _ _)
              rw [clientState_readBlockProg, clientResult_readBlockProg]
              refine validHistory_bind_step
                (validHistory_readBlockProg (N := n) (by omega) (by omega) (by omega)) ?_
              rw [clientState_readBlockProg, clientResult_readBlockProg]
              change (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
                (if x = y then _ else _))
              simp only [hxy, ↓reduceIte]
              refine validHistory_bind_step hR.1 ?_
              rw [hR.2.2.1, hR.2.2.2, hdR_eq]
              refine validHistory_bind_step hL.1 ?_
              rw [hL.2.2.1, hL.2.2.2, hdL_eq]
              have hlong' : ¬ (a - dL + c ≤ a + str + p + dR) := hlong
              simp only [hlong', ↓reduceIte]; exact validHistory_pure w _ _
            have hstep_cost : memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc ≤ 14 := by
              unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_bind', memoryCost_readBlockProg,
                clientState_readBlockProg, clientResult_readBlockProg,
                memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
                clientResult_readBlockProg]
              change _ + (_ + memoryCost (if x = y then _ else _) sc) + memoryCost _ _ ≤ _
              simp only [hxy, ↓reduceIte]
              rw [memoryCost_bind', hR.2.2.1, hR.2.2.2, hdR_eq,
                memoryCost_bind', hL.2.2.1, hL.2.2.2, hdL_eq]
              have hlong' : ¬ (a - dL + c ≤ a + str + p + dR) := hlong
              simp only [hlong', ↓reduceIte, memoryCost_pure]
              have cR := hR.2.1; have cL := hL.2.1
              rw [hdR_eq, hdR0] at cR; rw [hdL_eq, hdL0] at cL
              dsimp only [a] at cR cL; omega
            have hstep_st : (Memory.spec 0).clientState sc
                (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) = sc := by
              unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
                clientState_readBlockProg, clientResult_readBlockProg,
                StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                clientResult_readBlockProg]
              change (Memory.spec 0).clientState
                ((Memory.spec 0).clientState sc (if x = y then _ else _)) (pure _) = sc
              simp only [hxy, ↓reduceIte]
              rw [StateTransitionSpec.clientState_bind, hR.2.2.1, hR.2.2.2, hdR_eq,
                StateTransitionSpec.clientState_bind, hL.2.2.1, hL.2.2.2, hdL_eq]
              have hlong' : ¬ (a - dL + c ≤ a + str + p + dR) := hlong
              simp only [hlong', ↓reduceIte]
              rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientState_pure]
            have hstep_res : (Memory.spec 0).clientResult sc
                (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) = (k + 1, (cnt, lastR)) := by
              unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
                clientState_readBlockProg, clientResult_readBlockProg,
                StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
                clientResult_readBlockProg]
              change (Memory.spec 0).clientResult _
                (pure (k + 1, (Memory.spec 0).clientResult sc (if x = y then _ else _))) = _
              rw [StateTransitionSpec.clientResult_pure]
              simp only [hxy, ↓reduceIte]
              rw [StateTransitionSpec.clientResult_bind, hR.2.2.1, hR.2.2.2, hdR_eq,
                StateTransitionSpec.clientResult_bind, hL.2.2.1, hL.2.2.2, hdL_eq]
              have hlong' : ¬ (a - dL + c ≤ a + str + p + dR) := hlong
              simp only [hlong', ↓reduceIte, StateTransitionSpec.clientResult_pure]
            have hwork_step : findPeriodRunsStepWork (cfg, (k, (cnt, lastR))) sc = 2 := by
              unfold findPeriodRunsStepWork checkAnchorRunWork; dsimp only [cfg]
              simp only [hskip, ↓reduceIte]
              change (if x = y then
                (perExtR (readPacked base b w sc.mem) n p (a + str + p) / c + 1) +
                (perExtL (readPacked base b w sc.mem) p a / c + 1) else 0) = 2
              simp only [hxy, ↓reduceIte, hdR_eq, hdL_eq, hdR0, hdL0]
            have hno_long_a : ∀ rL0 rR0, IsMaxPeriodRun f n p c rL0 rR0 →
                ¬ (rL0 ≤ a ∧ a + str + p ≤ rR0) := by
              intro rL0 rR0 hr0 ⟨h1, h2⟩
              have hleL : rL ≤ rL0 → False := fun _ ↦ by
                have hRle : rR0 ≤ rR := by
                  by_contra hgt
                  rcases hper_run.2.2 with hRn | hne
                  · have := hr0.2.1; omega
                  · have hper := hr0.2.2.1 (rR - p) (by omega) (by omega)
                    rw [Nat.sub_add_cancel (by omega)] at hper; exact hne hper.symm
                have hLge : rL ≤ rL0 := by
                  by_contra hlt
                  rcases hper_run.2.1 with hL0 | hne
                  · omega
                  · exact hne (hr0.2.2.1 (rL - 1) (by omega) (by omega))
                have := hr0.1; omega
              have hLge : rL ≤ rL0 := by
                by_contra hlt
                rcases hper_run.2.1 with hL0 | hne
                · omega
                · exact hne (hr0.2.2.1 (rL - 1) (by omega) (by omega))
              exact hleL hLge
            have ih' := ih (k + 1) cnt lastR sc (by omega) hcm hln hcnt0
              (fun hcp ↦ ⟨(hcnt_pos hcp).1, by
                have := (hcnt_pos hcp).2; rw [Nat.add_one_mul]; omega⟩)
              hfr hpre hruns hord
              (fun rL0 rR0 hr0 ⟨k', hk', hka1, hka2⟩ ↦ by
                by_cases hk'k : k' < k
                · exact hcov rL0 rR0 hr0 ⟨k', hk'k, hka1, hka2⟩
                · have hk'_eq : k' = k := by omega
                  subst hk'_eq; exact absurd ⟨hka1, hka2⟩ (hno_long_a rL0 rR0 hr0))
            rw [show iterate findPeriodRunsStep cfg (rem + 1) (k, (cnt, lastR)) =
                  findPeriodRunsStep (cfg, (k, (cnt, lastR))) >>=
                    iterate findPeriodRunsStep cfg rem from rfl]
            refine ⟨validHistory_bind_step hstep_hv (by rw [hstep_st, hstep_res]; exact ih'.1),
              ?_, ?_,
              by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.2.1,
              fun addr h1 h2 ↦ by
                rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
                exact ih'.2.2.2.2.1 addr h1 h2,
              by rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res]
                 exact ih'.2.2.2.2.2.1,
              fun i hi ↦ by
                rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
                rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res] at hi
                exact ih'.2.2.2.2.2.2.1 i hi,
              fun i hi ↦ by
                rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
                rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res] at hi
                exact ih'.2.2.2.2.2.2.2.1 i hi,
              fun rL0 rR0 hr0 hex ↦ by
                rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
                  hstep_st, hstep_res]
                exact ih'.2.2.2.2.2.2.2.2 rL0 rR0 hr0 hex⟩
            · rw [memoryCost_bind', hstep_st, hstep_res]
              have hih := ih'.2.1
              have hmul_step := Nat.mul_le_mul_left c hstep_cost
              have hmul_add : c * (memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc +
                  memoryCost (iterate findPeriodRunsStep cfg rem (k + 1, (cnt, lastR))) sc) =
                  c * memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc +
                  c * memoryCost (iterate findPeriodRunsStep cfg rem (k + 1, (cnt, lastR))) sc := by
                ring
              have h16 : 16 * c * (rem + 1) = 16 * c + 16 * c * rem := by ring
              omega
            · rw [iterationWork, hstep_st, hstep_res, hwork_step]
              have hih := ih'.2.2.1
              have hmul_add : c * (2 + iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg
                  rem (k + 1, (cnt, lastR)) sc + 1) = 3 * c +
                  c * iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg
                    rem (k + 1, (cnt, lastR)) sc := by ring
              have h3c : 3 * c * (rem + 1) = 3 * c + 3 * c * rem := by ring
              omega
        · -- `x ≠ y`: no period-`p` run contains `[a, a + str + p)`!
          have hstep_hv : (Memory.spec w).ValidHistory sc
              ((Memory.spec w).clientHistory sc (findPeriodRunsStep (cfg, (k, (cnt, lastR))))) := by
            unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
            simp only [hskip, ↓reduceIte]
            refine validHistory_bind_step (validHistory_bind_step
              (validHistory_readBlockProg (N := n) (by omega) (by omega) (by omega)) ?_)
              (validHistory_pure w _ _)
            rw [clientState_readBlockProg, clientResult_readBlockProg]
            refine validHistory_bind_step
              (validHistory_readBlockProg (N := n) (by omega) (by omega) (by omega)) ?_
            rw [clientState_readBlockProg, clientResult_readBlockProg]
            change (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
              (if x = y then _ else _))
            simp only [hxy, ↓reduceIte]; exact validHistory_pure w _ _
          have hstep_cost : memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc ≤ 4 := by
            unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
            simp only [hskip, ↓reduceIte]
            rw [memoryCost_bind', memoryCost_bind', memoryCost_readBlockProg,
              clientState_readBlockProg, clientResult_readBlockProg,
              memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
              clientResult_readBlockProg]
            change _ + (_ + memoryCost (if x = y then _ else pure (cnt, lastR)) sc) +
              memoryCost _ _ ≤ 4
            simp only [hxy, ↓reduceIte, memoryCost_pure]; omega
          have hstep_st : (Memory.spec 0).clientState sc
              (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) = sc := by
            unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
            simp only [hskip, ↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
              clientState_readBlockProg, clientResult_readBlockProg,
              StateTransitionSpec.clientState_bind, clientState_readBlockProg,
              clientResult_readBlockProg]
            change (Memory.spec 0).clientState
              ((Memory.spec 0).clientState sc (if x = y then _ else pure (cnt, lastR)))
              (pure _) = sc
            simp only [hxy, ↓reduceIte]
            rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientState_pure]
          have hstep_res : (Memory.spec 0).clientResult sc
              (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) = (k + 1, (cnt, lastR)) := by
            unfold findPeriodRunsStep checkAnchorRunProg; dsimp only [cfg]
            simp only [hskip, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
              clientState_readBlockProg, clientResult_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              clientResult_readBlockProg]
            change (Memory.spec 0).clientResult _
              (pure (k + 1, (Memory.spec 0).clientResult sc
                (if x = y then _ else pure (cnt, lastR)))) = _
            simp only [hxy, ↓reduceIte, StateTransitionSpec.clientResult_pure]
          have hwork_step : findPeriodRunsStepWork (cfg, (k, (cnt, lastR))) sc = 0 := by
            unfold findPeriodRunsStepWork checkAnchorRunWork; dsimp only [cfg]
            simp only [hskip, ↓reduceIte]
            change (if x = y then _ else 0) = 0
            simp only [hxy, ↓reduceIte]
          have hno_run_a : ∀ rL0 rR0, IsMaxPeriodRun f n p c rL0 rR0 →
              ¬ (rL0 ≤ a ∧ a + str + p ≤ rR0) := by
            intro rL0 rR0 hr0 ⟨h1, h2⟩
            apply hxy
            exact (readBitSlice_eq_iff_readPacked (base := base) (b := b) (w := w) (len := str)
              (pos1 := a) (pos2 := a + p) (mem := sc.mem) hb hsb).mpr fun t ht ↦ by
              rw [hsc_read (a + t) (by omega), hsc_read (a + p + t) (by omega),
                show a + p + t = (a + t) + p by omega]
              exact hr0.2.2.1 (a + t) (by omega) (by omega)
          have ih' := ih (k + 1) cnt lastR sc (by omega) hcm hln hcnt0
            (fun hcp ↦ ⟨(hcnt_pos hcp).1, by
              have := (hcnt_pos hcp).2; rw [Nat.add_one_mul]; omega⟩)
            hfr hpre hruns hord
            (fun rL0 rR0 hr0 ⟨k', hk', hka1, hka2⟩ ↦ by
              by_cases hk'k : k' < k
              · exact hcov rL0 rR0 hr0 ⟨k', hk'k, hka1, hka2⟩
              · have hk'_eq : k' = k := by omega
                subst hk'_eq; exact absurd ⟨hka1, hka2⟩ (hno_run_a rL0 rR0 hr0))
          rw [show iterate findPeriodRunsStep cfg (rem + 1) (k, (cnt, lastR)) =
                findPeriodRunsStep (cfg, (k, (cnt, lastR))) >>=
                  iterate findPeriodRunsStep cfg rem from rfl]
          refine ⟨validHistory_bind_step hstep_hv (by rw [hstep_st, hstep_res]; exact ih'.1),
            ?_, ?_,
            by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.2.1,
            fun addr h1 h2 ↦ by
              rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
              exact ih'.2.2.2.2.1 addr h1 h2,
            by rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res]
               exact ih'.2.2.2.2.2.1,
            fun i hi ↦ by
              rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
              rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res] at hi
              exact ih'.2.2.2.2.2.2.1 i hi,
            fun i hi ↦ by
              rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
              rw [StateTransitionSpec.clientResult_bind, hstep_st, hstep_res] at hi
              exact ih'.2.2.2.2.2.2.2.1 i hi,
            fun rL0 rR0 hr0 hex ↦ by
              rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
                hstep_st, hstep_res]
              exact ih'.2.2.2.2.2.2.2.2 rL0 rR0 hr0 hex⟩
          · rw [memoryCost_bind', hstep_st, hstep_res]
            have hih := ih'.2.1
            have hmul_step := Nat.mul_le_mul_left c hstep_cost
            have hmul_add : c * (memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc +
                memoryCost (iterate findPeriodRunsStep cfg rem (k + 1, (cnt, lastR))) sc) =
                c * memoryCost (findPeriodRunsStep (cfg, (k, (cnt, lastR)))) sc +
                c * memoryCost (iterate findPeriodRunsStep cfg rem (k + 1, (cnt, lastR))) sc := by
              ring
            have h16 : 16 * c * (rem + 1) = 16 * c + 16 * c * rem := by ring
            omega
          · rw [iterationWork, hstep_st, hstep_res, hwork_step, Nat.zero_add]
            have hih := ih'.2.2.1
            have hmul : c * (iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg rem
                (k + 1, (cnt, lastR)) sc + 1) = c +
                c * iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg rem
                  (k + 1, (cnt, lastR)) sc := by ring
            have h3c : 3 * c * (rem + 1) = 3 * c + 3 * c * rem := by ring
            omega
      · -- Skipped anchor (`a + str + p ≤ lastR`): any maximal run containing `[a, a + str + p)`
        -- already equals the last emitted run `(runL[cnt-1], runR[cnt-1])`!
        have hstep_eq : findPeriodRunsStep (cfg, (k, (cnt, lastR))) =
            pure (k + 1, (cnt, lastR)) := by
          unfold findPeriodRunsStep; dsimp only [cfg]; simp only [hskip, ↓reduceIte]
        have hwork_step : findPeriodRunsStepWork (cfg, (k, (cnt, lastR))) sc = 0 := by
          unfold findPeriodRunsStepWork; dsimp only [cfg]; simp only [hskip, ↓reduceIte]
        have ih' := ih (k + 1) cnt lastR sc (by omega) hcm hln hcnt0
          (fun hcp ↦ ⟨(hcnt_pos hcp).1, by
            have := (hcnt_pos hcp).2; rw [Nat.add_one_mul]; omega⟩)
          hfr hpre hruns hord
          (fun rL0 rR0 hr0 ⟨k', hk', hka1, hka2⟩ ↦ by
            by_cases hk'k : k' < k
            · exact hcov rL0 rR0 hr0 ⟨k', hk'k, hka1, hka2⟩
            · have hk'_eq : k' = k := by omega
              subst hk'_eq
              have hcp : 0 < cnt := by
                by_contra h0; have := hcnt0 (by omega); omega
              have hprev := hruns (cnt - 1) (by omega)
              have ⟨hpr, hpl⟩ := hcnt_pos hcp
              have ⟨heqL, heqR⟩ := maxPeriodRun_eq_of_contains (by omega) hstr1 hprev hr0
                ⟨by omega, by omega⟩ ⟨hka1, hka2⟩
              exact ⟨cnt - 1, by omega, heqL, heqR⟩)
        rw [show iterate findPeriodRunsStep cfg (rem + 1) (k, (cnt, lastR)) =
              findPeriodRunsStep (cfg, (k, (cnt, lastR))) >>=
                iterate findPeriodRunsStep cfg rem from rfl]
        refine ⟨validHistory_bind_step (by rw [hstep_eq]; exact validHistory_pure w sc _)
            (by rw [hstep_eq, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure]; exact ih'.1),
          by rw [memoryCost_bind', hstep_eq, memoryCost_pure, Nat.zero_add,
              StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
             have hih := ih'.2.1; have h16 : 16 * c * (rem + 1) = 16 * c + 16 * c * rem := by ring
             omega,
          by rw [iterationWork, hstep_eq, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure, hwork_step, Nat.zero_add]
             have hih := ih'.2.2.1
             have hmul : c * (iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg rem
                 (k + 1, (cnt, lastR)) sc + 1) = c +
                 c * iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg rem
                   (k + 1, (cnt, lastR)) sc := by ring
             have h3c : 3 * c * (rem + 1) = 3 * c + 3 * c * rem := by ring
             omega,
          by rw [StateTransitionSpec.clientState_bind, hstep_eq,
              StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
             exact ih'.2.2.2.1,
          fun addr h1 h2 ↦ by
            rw [StateTransitionSpec.clientState_bind, hstep_eq,
              StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
            exact ih'.2.2.2.2.1 addr h1 h2,
          by rw [StateTransitionSpec.clientResult_bind, hstep_eq,
              StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
             exact ih'.2.2.2.2.2.1,
          fun i hi ↦ by
            rw [StateTransitionSpec.clientState_bind, hstep_eq,
              StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
            rw [StateTransitionSpec.clientResult_bind, hstep_eq,
              StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure] at hi
            exact ih'.2.2.2.2.2.2.1 i hi,
          fun i hi ↦ by
            rw [StateTransitionSpec.clientState_bind, hstep_eq,
              StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
            rw [StateTransitionSpec.clientResult_bind, hstep_eq,
              StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure] at hi
            exact ih'.2.2.2.2.2.2.2.1 i hi,
          fun rL0 rR0 hr0 hex ↦ by
            rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
              hstep_eq, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
            exact ih'.2.2.2.2.2.2.2.2 rL0 rR0 hr0 hex⟩
  have hF := hgo numAnchors 0 0 0 s (Nat.zero_add _) (by omega) (Nat.zero_le n)
    (fun _ ↦ rfl) (fun h ↦ by omega) rfl (fun _ _ _ ↦ rfl)
    (fun _ h ↦ by omega) (fun _ h ↦ by omega) (fun _ _ _ ⟨_, hk, _⟩ ↦ by omega)
  have hdm := Nat.div_add_mod n c
  have hml := Nat.mod_lt n (show 0 < c by omega)
  have hcost_div : memoryCost (iterate findPeriodRunsStep cfg numAnchors (0, (0, 0))) s ≤
      16 * numAnchors + 20 * (n / c) + 20 := by
    have h1 := hF.2.1
    have hmul : c * memoryCost (iterate findPeriodRunsStep cfg numAnchors (0, (0, 0))) s ≤
        c * (16 * numAnchors + 20 * (n / c) + 20) := by
      have : c * (16 * numAnchors + 20 * (n / c) + 20) =
          16 * c * numAnchors + 20 * (c * (n / c) + c) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hwork_div : iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg numAnchors
      (0, (0, 0)) s ≤ 3 * numAnchors + 4 * (n / c) + 4 := by
    have h1 := hF.2.2.1
    have hmul : c * iterationWork findPeriodRunsStep findPeriodRunsStepWork cfg numAnchors
        (0, (0, 0)) s ≤ c * (3 * numAnchors + 4 * (n / c) + 4) := by
      have : c * (3 * numAnchors + 4 * (n / c) + 4) =
          3 * c * numAnchors + 4 * (c * (n / c) + c) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  refine ⟨hF.1, hcost_div, hwork_div, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
    hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1, fun rL rR hr ↦ ?_⟩
  apply hF.2.2.2.2.2.2.2.2 rL rR hr
  set k0 := (rL + str - 1) / str
  have hk0_le : rL ≤ k0 * str ∧ k0 * str ≤ rL + str - 1 := by
    have hdm' := Nat.div_add_mod (rL + str - 1) str
    have hml' := Nat.mod_lt (rL + str - 1) hstr1
    rw [Nat.mul_comm str] at hdm'; dsimp only [k0]; omega
  have hspan : k0 * str + str + p ≤ rR := by
    have h1 := hr.1; have h2 := hk0_le.2; clear hF hgo; omega
  have hk0_lt : k0 < numAnchors := by
    have hle : k0 * str ≤ n - (str + p) := by have := hr.2.1; clear hF hgo; omega
    have hdiv : k0 ≤ (n - (str + p)) / str := (Nat.le_div_iff_mul_le hstr1).mpr hle
    dsimp only [numAnchors]; clear hF hgo; omega
  exact ⟨k0, hk0_lt, hk0_le.1, hspan⟩

/-- Full specification of `findPeriodRunsProg`: returns `((runL, runR), numRuns)` containing all
maximal period-`p` runs of length `≥ c` in strictly increasing order, in `O(n / c)` memory ops. -/
theorem findPeriodRunsProg_spec {w base n b c p fdTbl tzTbl : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc4 : 4 ≤ c) (hp1 : 1 ≤ p) (h2p : 2 * p ≤ c) (hcn : c ≤ n) (hcb : c * b < w)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (htz_front : tzTbl + 2 ^ (c * b) ≤ s.frontier)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
    (htz : ∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x)
    (hfitF : Fits w (s.frontier + 4 * (n / c) + 6))
    (hfitN : Fits w (n + 1)) :
    let d := (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl)))
    let res := (Memory.spec 0).clientResult s (findPeriodRunsProg d)
    let s' := (Memory.spec 0).clientState s (findPeriodRunsProg d)
    let f := readPacked base b w s.mem
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (findPeriodRunsProg d)) ∧
    memoryCost (findPeriodRunsProg d) s ≤ 120 * (n / c) + 140 ∧
    res.1.1 = s.frontier ∧
    res.1.2 = s.frontier + (2 * (n / c) + 2) ∧
    s'.frontier = s.frontier + 2 * (2 * (n / c) + 2) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    res.2 < 2 * (n / c) + 2 ∧
    (∀ i < res.2, IsMaxPeriodRun f n p c (s'.mem (res.1.1 + i)) (s'.mem (res.1.2 + i))) ∧
    (∀ i, i + 1 < res.2 →
      s'.mem (res.1.2 + i) ≤ s'.mem (res.1.1 + (i + 1)) + p - 1 ∧
      s'.mem (res.1.1 + i) < s'.mem (res.1.1 + (i + 1)) ∧
      s'.mem (res.1.2 + i) < s'.mem (res.1.2 + (i + 1))) ∧
    (∀ rL rR, IsMaxPeriodRun f n p c rL rR →
      ∃ i < res.2, s'.mem (res.1.1 + i) = rL ∧ s'.mem (res.1.2 + i) = rR) := by
  have ⟨hstr1, _, _, h6s⟩ := stride_bounds hc4 hp1 h2p
  set str := (c - p) / 2
  set numAnchors := (n - (str + p)) / str + 1
  set maxRuns := 2 * (n / c) + 2
  set runL := s.frontier
  set runR := s.frontier + maxRuns
  set s1 := (Memory.spec 0).clientState s (Memory.alloc maxRuns)
  set s2 := (Memory.spec 0).clientState s1 (Memory.alloc maxRuns)
  have hs1_fr : s1.frontier = s.frontier + maxRuns := rfl
  have hs2_fr : s2.frontier = s.frontier + 2 * maxRuns := by
    change s.frontier + maxRuns + maxRuns = _; omega
  have hs2_pres : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦ by
    change clear (clear s.mem s.frontier maxRuns) (s.frontier + maxRuns) maxRuns a = s.mem a
    unfold clear; split_ifs <;> omega
  have hs2_read : ∀ t < n, readPacked base b w s2.mem t = readPacked base b w s.mem t :=
    fun t ht ↦ readPacked_congr (base := base) (N := n) (k := b) (w := w)
      (by have : 1 * b ≤ c * b := Nat.mul_le_mul_right b (by omega); omega)
      (fun a ha ↦ hs2_pres a (by omega)) ht
  have hmax_iff : ∀ rL rR, IsMaxPeriodRun (readPacked base b w s2.mem) n p c rL rR ↔
      IsMaxPeriodRun (readPacked base b w s.mem) n p c rL rR := by
    have hdir : ∀ {f g : ℕ → ℕ}, (∀ t < n, f t = g t) →
        ∀ rL rR, IsMaxPeriodRun f n p c rL rR → IsMaxPeriodRun g n p c rL rR := by
      intro f g hfg rL rR ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, fun j hj1 hj2 ↦ by
          rw [← hfg j (by omega), ← hfg (j + p) (by omega)]; exact h3 j hj1 hj2,
        h4.imp_right fun hne ↦ by
          rw [← hfg (rL - 1) (by omega), ← hfg (rL - 1 + p) (by omega)]; exact hne, ?_⟩
      by_cases hrn : rR = n
      · exact Or.inl hrn
      · exact h5.imp_right fun hne ↦ by
          rw [← hfg rR (by omega), ← hfg (rR - p) (by omega)]; exact hne
    intro rL rR
    exact ⟨hdir hs2_read rL rR, hdir (fun t ht ↦ (hs2_read t ht).symm) rL rR⟩
  have hL := findPeriodRunsLoop_spec (w := w) (base := base) (n := n) (b := b) (c := c) (p := p)
    (fdTbl := fdTbl) (tzTbl := tzTbl) (runL := runL) (runR := runR) (s := s2)
    hb hc4 hp1 h2p hcn hcb (by rw [hs2_fr]; omega) (by rw [hs2_fr]; omega) (by rw [hs2_fr]; omega)
    (by rw [hs2_fr]; omega) (by rw [hs2_fr]; omega) le_rfl
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (fun x hx ↦ by rw [hs2_pres _ (by omega)]; exact hfd x hx)
    (fun x hx ↦ by rw [hs2_pres _ (by omega)]; exact htz x hx) hfitN
  have hnumA_le : numAnchors ≤ 6 * (n / c) + 7 := by
    have hdm := Nat.div_add_mod n c
    have hml := Nat.mod_lt n (show 0 < c by omega)
    have h1 : (n - (str + p)) / str ≤ n / str := Nat.div_le_div_right (Nat.sub_le _ _)
    have h2 : n / str ≤ 6 * (n / c) + 6 := by
      have hmul : str * (n / str) ≤ n := Nat.mul_div_le n str
      have hlt : n < str * (6 * (n / c) + 7) := by
        have hstep : c * (n / c) + c ≤ 6 * str * (n / c) + 6 * str := by
          have h1' := Nat.mul_le_mul_right (n / c) h6s
          omega
        have : str * (6 * (n / c) + 7) = 6 * str * (n / c) + 6 * str + str := by ring
        omega
      have : str * (n / str) < str * (6 * (n / c) + 7) := lt_of_le_of_lt hmul hlt
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
    dsimp only [numAnchors]; omega
  have hst_all : (Memory.spec 0).clientState s
      (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl)))) =
      (Memory.spec 0).clientState s2
        (iterate findPeriodRunsStep
          ((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), str))
          numAnchors (0, (0, 0))) := by
    unfold findPeriodRunsProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    rfl
  have hres_all : (Memory.spec 0).clientResult s
      (findPeriodRunsProg (((base, n), (b, w)), ((c, p), (fdTbl, tzTbl)))) =
      ((runL, runR), ((Memory.spec 0).clientResult s2
        (iterate findPeriodRunsStep
          ((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), str))
          numAnchors (0, (0, 0)))).2.1) := by
    unfold findPeriodRunsProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    rfl
  refine ⟨?_, ?_, by rw [hres_all], by rw [hres_all], ?_, ?_,
    by rw [hres_all]; exact hL.2.2.2.2.2.1,
    fun i hi ↦ by
      rw [hres_all] at hi ⊢; rw [hst_all]
      exact (hmax_iff _ _).mp (hL.2.2.2.2.2.2.1 i hi),
    fun i hi ↦ by
      rw [hres_all] at hi ⊢; rw [hst_all]
      exact hL.2.2.2.2.2.2.2.1 i hi,
    fun rL rR hr ↦ by
      rw [hres_all, hst_all]
      exact hL.2.2.2.2.2.2.2.2 rL rR ((hmax_iff rL rR).mpr hr)⟩
  · unfold findPeriodRunsProg; dsimp only
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by omega))) ?_
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by rw [hs1_fr]; omega))) ?_
    exact validHistory_bind_step hL.1 (validHistory_pure w _ _)
  · unfold findPeriodRunsProg; dsimp only
    rw [memoryCost_bind', memoryCost_alloc, memoryCost_bind', memoryCost_alloc,
      memoryCost_bind', memoryCost_pure, Nat.add_zero]
    change (maxRuns + 1) + ((maxRuns + 1) +
      memoryCost (iterate findPeriodRunsStep
        ((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), str))
        numAnchors (0, (0, 0))) s2) ≤ _
    have cL := hL.2.1; dsimp only [numAnchors, maxRuns, str] at hnumA_le cL ⊢; omega
  · rw [hst_all, hL.2.2.2.1]; exact hs2_fr
  · intro a ha; rw [hst_all]
    exact (hL.2.2.2.2.1 a (Or.inl (by omega)) (Or.inl (by omega))).trans (hs2_pres a ha)

/-! ## Uniform Realization Certificates for `findPeriodRunsProg` -/

private theorem realizes_checkAnchorRunProg :
    Realizes .exact checkAnchorRunProg
      (WordEncoding.encode
        (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let (((((base, n), (b, ww)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), str)),
            (a, (cnt, _lastR))) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ str ∧ str < c ∧ c * b < w ∧
        a + str + p ≤ n ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (fdTbl + 2 ^ (c * b) + 2) ∧
        Fits w (tzTbl + 2 ^ (c * b) + 2) ∧
        Fits w (runL + cnt + 1) ∧ Fits w (runR + cnt + 1) ∧
        Fits w (cnt + 2) ∧ Fits w (n + c + 2) ∧
        (∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
        (∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x))
      checkAnchorRunWork := by
  unfold checkAnchorRunProg
  realize [realizes_readBlockProg, realizes_packedPerRightProg, realizes_packedPerLeftProg]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, p⟩, ⟨fdTbl, tzTbl⟩⟩⟩, ⟨⟨runL, runR⟩, str⟩⟩,
      ⟨a, ⟨cnt, lastR⟩⟩⟩
    rcases h with ⟨hw_eq, hw1, hb1, hc1, hstr1, hstr_lt, hcb, ha_le, hfitB, hfitFd, hfitTz,
      hfitRL, hfitRR, hfitCnt, hfitN, hfd, htz⟩
  all_goals try exact hw_eq
  all_goals
    subst ww
    dsimp only [checkAnchorRunWork] at *
    have hsb : str * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b hstr_lt.le) hcb
    have hb_lt : b < w := by
      have : 1 * b ≤ c * b := Nat.mul_le_mul_right b hc1; omega
    try rw [clientState_readBlockProg]
    try rw [clientState_readBlockProg]
    try rw [clientResult_readBlockProg]
    try rw [clientResult_readBlockProg]
    first
      | omega
      | exact hfitRL.of_le (by omega)
      | exact hfitRR.of_le (by omega)
      | exact hfitN.of_le (by omega)
      | exact lt_trans hsb Nat.lt_two_pow_self
      | exact ⟨n, rfl, hw1, by omega, hsb, by omega, hfitB⟩
      | (have hstR := clientState_packedPerRightProg base n b w c fdTbl p (a + str + p) s
         first
           | (rw [hstR]; exact htz)
           | (rw [hstR]; done)
           | (rw [hstR]
              have hresL_le := clientResult_packedPerLeftProg_le base n b w c tzTbl p a s
              exact hfitN.of_le (by omega)))

private theorem realizes_findPeriodRunsStep :
    Realizes .exact findPeriodRunsStep
      (WordEncoding.encode
        (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ)) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s ↦
        let (((((base, n), (b, ww)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), str)),
            (k, (cnt, _lastR))) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ str ∧ str < c ∧ c * b < w ∧
        k * str + str + p ≤ n ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (fdTbl + 2 ^ (c * b) + 2) ∧
        Fits w (tzTbl + 2 ^ (c * b) + 2) ∧
        Fits w (runL + cnt + 1) ∧ Fits w (runR + cnt + 1) ∧
        Fits w (cnt + 2) ∧ Fits w (k + 2) ∧ Fits w (n + c + 2) ∧
        (∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
        (∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x))
      findPeriodRunsStepWork := by
  unfold findPeriodRunsStep
  realize [realizes_checkAnchorRunProg]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, p⟩, ⟨fdTbl, tzTbl⟩⟩⟩, ⟨⟨runL, runR⟩, str⟩⟩,
      ⟨k, ⟨cnt, lastR⟩⟩⟩
    rcases h with ⟨hw_eq, hw1, hb1, hc1, hstr1, hstr_lt, hcb, ha_le, hfitB, hfitFd, hfitTz,
      hfitRL, hfitRR, hfitCnt, hfitK, hfitN, hfd, htz⟩
  all_goals try exact hw_eq
  all_goals
    subst ww
    dsimp only [findPeriodRunsStepWork, checkAnchorRunWork] at *
    first
      | omega
      | exact hfitK.of_le (by omega)
      | exact hfitN.of_le (by omega)

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `findPeriodRunsProg` (`O(n / c)`
work). -/
theorem realizes_findPeriodRunsProg :
    Realizes .exact findPeriodRunsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w d s ↦
        let (((base, n), (b, ww)), ((c, p), (fdTbl, tzTbl))) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 4 ≤ c ∧ 1 ≤ p ∧ 2 * p ≤ c ∧ c ≤ n ∧ c * b < w ∧
        base + packedWords n b w ≤ s.frontier ∧
        fdTbl + 2 ^ (c * b) ≤ s.frontier ∧
        tzTbl + 2 ^ (c * b) ≤ s.frontier ∧
        (∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) ∧
        (∀ x < 2 ^ (c * b), s.mem (tzTbl + x) = trailZeroChunks b c x) ∧
        Fits w (s.frontier + 4 * (n / c) + 6) ∧
        Fits w (n + c + 2))
      (fun d _ ↦
        let (((_, n), _), ((c, _), _)) := d
        26 * (n / c) + 29) := by
  unfold findPeriodRunsProg
  realize [realizes_findPeriodRunsStep]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨⟨c, p⟩, ⟨fdTbl, tzTbl⟩⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hc4, hp1, h2p, hcn, hcb, hpack, hfd_front, htz_front,
      hfd, htz, hfitF, hfitN⟩
    try dsimp only
    have ⟨hstr1, hstr_lt_c, _, h6s⟩ := stride_bounds hc4 hp1 h2p
    set str := (c - p) / 2
    set numAnchors := (n - (str + p)) / str + 1
    set maxRuns := 2 * (n / c) + 2
    have hnumA_le : numAnchors ≤ 6 * (n / c) + 7 := by
      have hdm := Nat.div_add_mod n c
      have hml := Nat.mod_lt n (show 0 < c by omega)
      have h1 : (n - (str + p)) / str ≤ n / str := Nat.div_le_div_right (Nat.sub_le _ _)
      have h2 : n / str ≤ 6 * (n / c) + 6 := by
        have hmul : str * (n / str) ≤ n := Nat.mul_div_le n str
        have hlt : n < str * (6 * (n / c) + 7) := by
          have h1' := Nat.mul_le_mul_right (n / c) h6s
          have : str * (6 * (n / c) + 7) = 6 * str * (n / c) + 6 * str + str := by ring
          omega
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hlt))
      dsimp only [numAnchors]; omega
    have hdiv_le_n : (n - (str + p)) / str ≤ n :=
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hdivc_le_n : n / c ≤ n := Nat.div_le_self _ _
    have h2fit : Fits w 2 := by
      have hw2 : 2 ≤ w := by
        have : 4 * 1 ≤ c * b := Nat.mul_le_mul (by omega) hb1; omega
      exact Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) hw2)
    try first
      | omega
      | exact hfitF.of_le (by omega)
      | exact hfitN.of_le (by omega)
  all_goals
    set runL := s.frontier
    set runR := s.frontier + maxRuns
    set s1 := (Memory.spec 0).clientState s (Memory.alloc maxRuns)
    set s2 := (Memory.spec 0).clientState s1 (Memory.alloc maxRuns)
    have hs2_fr : s2.frontier = s.frontier + 2 * maxRuns := by
      change s.frontier + maxRuns + maxRuns = _; omega
    have hs2_pres : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦ by
      change clear (clear s.mem s.frontier maxRuns) (s.frontier + maxRuns) maxRuns a = s.mem a
      unfold clear; split_ifs <;> omega
  · set f := readPacked base b w s.mem
    apply iterationSafe_of_stepInv
      (I := fun rem (st : ℕ × (ℕ × ℕ)) (sc : Memory.State) ↦
        st.1 + rem = numAnchors ∧
        c * st.2.1 ≤ 2 * st.2.2 ∧ st.2.2 ≤ n ∧
        (st.2.1 = 0 → st.2.2 = 0) ∧
        (0 < st.2.1 → sc.mem (runR + (st.2.1 - 1)) = st.2.2 ∧
          IsMaxPeriodRun f n p c (sc.mem (runL + (st.2.1 - 1)))
            (sc.mem (runR + (st.2.1 - 1)))) ∧
        sc.frontier = s2.frontier ∧
        ∀ a < s.frontier, sc.mem a = s.mem a)
    · intro rem ⟨k, cnt, lastR⟩ sc ⟨hk, hcm, hln, hcnt0, hcnt_pos, hfr, hpre⟩
      dsimp only at hk hcm hln hcnt0 hcnt_pos ⊢
      have hk_lt : k < numAnchors := by omega
      have ha_le : k * str + str + p ≤ n := by
        have h1 : k ≤ (n - (str + p)) / str := by dsimp only [numAnchors] at hk_lt; omega
        have h2 : k * str ≤ (n - (str + p)) / str * str := Nat.mul_le_mul_right str h1
        have h3 : (n - (str + p)) / str * str ≤ n - (str + p) := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
        omega
      have hcnt_lt : cnt < maxRuns := by
        have hdm := Nat.div_add_mod n c
        have hml := Nat.mod_lt n (show 0 < c by omega)
        have : c * cnt < c * (2 * (n / c) + 2) := by
          have h1 : c * (2 * (n / c) + 2) = 2 * (c * (n / c) + c) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hsc_fd : ∀ x < 2 ^ (c * b), sc.mem (fdTbl + x) = firstNonzeroChunk b c x :=
        fun x hx ↦ by rw [hpre _ (by omega)]; exact hfd x hx
      have hsc_tz : ∀ x < 2 ^ (c * b), sc.mem (tzTbl + x) = trailZeroChunks b c x :=
        fun x hx ↦ by rw [hpre _ (by omega)]; exact htz x hx
      have hsc_read : ∀ t < n, readPacked base b w sc.mem t = f t := fun t ht ↦
        readPacked_congr (base := base) (N := n) (k := b) (w := w) (by omega)
          (fun a ha ↦ hpre a (by omega)) ht
      refine ⟨⟨⟨⟨by omega, by decide⟩, h2fit⟩, rfl, hw1, hb1, by omega, hstr1, hstr_lt_c, hcb,
        ha_le, hfitF.of_le (by omega), hfitF.of_le (by omega), hfitF.of_le (by omega),
        hfitF.of_le (by omega), hfitF.of_le (by omega), hfitF.of_le (by omega),
        hfitN.of_le (by omega), hfitN, hsc_fd, hsc_tz⟩, ?_⟩
      by_cases hskip : lastR < k * str + str + p
      · set a := k * str
        set x := readBitSlice base (wordOffset b w a) (bitOffset b w a) (str * b) w sc.mem
        set y := readBitSlice base (wordOffset b w (a + p)) (bitOffset b w (a + p))
          (str * b) w sc.mem
        have hR := packedPerRightProg_spec (w := w) (base := base) (n := n) (b := b)
          (c := c) (fdTbl := fdTbl) (p := p) (pos := a + str + p) (s := sc) hb1
          (by omega) hcb (by omega) ha_le (by rw [hfr, hs2_fr]; omega)
          (by rw [hfr, hs2_fr]; omega) hsc_fd
        have hL' := packedPerLeftProg_spec (w := w) (base := base) (n := n) (b := b)
          (c := c) (tzTbl := tzTbl) (p := p) (pos := a) (s := sc) hb1 (by omega) hcb
          (by omega) (by rw [hfr, hs2_fr]; omega) (by rw [hfr, hs2_fr]; omega) hsc_tz
        have hstep_base :
            (Memory.spec 0).clientState sc (findPeriodRunsStep
              (((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), (c - p) / 2)),
                (k, (cnt, lastR)))) =
              (if x = y then
                let rR := a + str + p + perExtR (readPacked base b w sc.mem) n p (a + str + p)
                let rL := a - perExtL (readPacked base b w sc.mem) p a
                if rL + c ≤ rR then
                  ⟨Function.update (Function.update sc.mem (runL + cnt) rL) (runR + cnt) rR,
                    sc.frontier⟩
                else sc
              else sc) ∧
            (Memory.spec 0).clientResult sc (findPeriodRunsStep
              (((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), (c - p) / 2)),
                (k, (cnt, lastR)))) =
              (k + 1, if x = y then
                let rR := a + str + p + perExtR (readPacked base b w sc.mem) n p (a + str + p)
                let rL := a - perExtL (readPacked base b w sc.mem) p a
                if rL + c ≤ rR then (cnt + 1, rR) else (cnt, lastR)
              else (cnt, lastR)) := by
          have hsk : lastR < k * ((c - p) / 2) + (c - p) / 2 + p := hskip
          constructor
          · unfold findPeriodRunsStep checkAnchorRunProg; dsimp only; simp only [hsk, ↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
              clientState_readBlockProg, clientResult_readBlockProg,
              StateTransitionSpec.clientState_bind, clientState_readBlockProg,
              clientResult_readBlockProg]
            change (Memory.spec 0).clientState
              ((Memory.spec 0).clientState sc (if x = y then _ else _)) (pure _) = _
            by_cases hxy' : x = y
            · simp only [hxy', ↓reduceIte]
              rw [StateTransitionSpec.clientState_bind, hR.2.2.1, hR.2.2.2,
                StateTransitionSpec.clientState_bind, hL'.2.2.1, hL'.2.2.2]
              split_ifs
              · rw [StateTransitionSpec.clientState_bind, clientState_write,
                  StateTransitionSpec.clientState_bind, clientState_write]; rfl
              · rfl
            · simp only [hxy', ↓reduceIte]; rfl
          · unfold findPeriodRunsStep checkAnchorRunProg; dsimp only; simp only [hsk, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
              clientState_readBlockProg, clientResult_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              clientResult_readBlockProg]
            change (Memory.spec 0).clientResult _
              (pure (k + 1, (Memory.spec 0).clientResult sc (if x = y then _ else _))) = _
            rw [StateTransitionSpec.clientResult_pure]
            by_cases hxy' : x = y
            · simp only [hxy', ↓reduceIte]
              rw [StateTransitionSpec.clientResult_bind, hR.2.2.1, hR.2.2.2,
                StateTransitionSpec.clientResult_bind, hL'.2.2.1, hL'.2.2.2]
              split_ifs
              · rw [StateTransitionSpec.clientResult_bind, clientState_write,
                  StateTransitionSpec.clientResult_bind, clientState_write]; rfl
              · rfl
            · simp only [hxy', ↓reduceIte]; rfl
        rw [hstep_base.1, hstep_base.2]; dsimp only
        by_cases hxy : x = y
        · simp only [hxy, ↓reduceIte]
          set rR := a + str + p + perExtR (readPacked base b w sc.mem) n p (a + str + p)
          set rL := a - perExtL (readPacked base b w sc.mem) p a
          have hrR_le : rR ≤ n := by
            have := perExtR_le (readPacked base b w sc.mem) n p (a + str + p)
            dsimp only [rR]; omega
          by_cases hlong : rL + c ≤ rR
          · simp only [hlong, ↓reduceIte]
            have hmax_cur : IsMaxPeriodRun f n p c rL rR := by
              have hspR := perExtR_spec (readPacked base b w sc.mem) n p (a + str + p)
              have hspL := perExtL_spec (readPacked base b w sc.mem) p a
              have hsb : str * b < w := lt_of_le_of_lt (Nat.mul_le_mul_right b hstr_lt_c.le) hcb
              have hma := (readBitSlice_eq_iff_readPacked (base := base) (b := b) (w := w)
                (len := str) (pos1 := a) (pos2 := a + p) (mem := sc.mem) hb1 hsb).mp hxy
              refine ⟨hlong, hrR_le, fun j hj1 hj2 ↦ ?_, ?_, ?_⟩
              · rw [← hsc_read j (by omega), ← hsc_read (j + p) (by omega)]
                by_cases hja : j < a
                · have h1 := (hspL.1 (a - 1 - j) (by dsimp only [rL] at hj1 ⊢; omega)).2
                  rwa [show a - 1 - (a - 1 - j) = j by omega] at h1
                · by_cases hjas : j < a + str
                  · have h1 := hma (j - a) (by omega)
                    rwa [show a + (j - a) = j by omega, show a + p + (j - a) = j + p by omega]
                      at h1
                  · have h1 := (hspR.1 (j + p - (a + str + p))
                      (by dsimp only [rR] at hj2 ⊢; omega)).2
                    rw [show a + str + p + (j + p - (a + str + p)) = j + p by omega,
                      Nat.add_sub_cancel] at h1
                    exact h1.symm
              · rcases hspL.2 with h0 | ⟨_, hne⟩
                · left; dsimp only [rL]; omega
                · right
                  rw [← hsc_read (rL - 1) (by omega), ← hsc_read (rL - 1 + p) (by omega)]
                  rwa [show rL - 1 = a - 1 - perExtL (readPacked base b w sc.mem) p a by
                    dsimp only [rL]; omega]
              · rcases hspR.2 with hn' | ⟨hlt, hne⟩
                · left; dsimp only [rR] at hrR_le ⊢; omega
                · right
                  rw [← hsc_read rR hlt, ← hsc_read (rR - p) (by dsimp only [rR]; omega)]
                  exact hne
            have hspan_le : rR - rL ≤ 2 * (rR - lastR) := by
              by_cases hcp : cnt = 0
              · have := hcnt0 hcp; omega
              · have ⟨hpr, hprev⟩ := hcnt_pos (by omega)
                have := maxPeriodRun_overlap_le (by omega) hprev hmax_cur
                  (Or.inr (by omega)) (by omega)
                omega
            refine ⟨by omega, by rw [Nat.mul_add, Nat.mul_one]; omega, hrR_le,
              fun h ↦ by omega, fun _ ↦ ?_, hfr, fun addr haddr ↦ by
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hpre addr haddr⟩
            rw [Nat.add_sub_cancel, Function.update_self, Function.update_of_ne (by omega),
              Function.update_self]
            exact ⟨rfl, hmax_cur⟩
          · simp only [hlong, ↓reduceIte]; exact ⟨by omega, hcm, hln, hcnt0, hcnt_pos, hfr, hpre⟩
        · simp only [hxy, ↓reduceIte]; exact ⟨by omega, hcm, hln, hcnt0, hcnt_pos, hfr, hpre⟩
      · have hskip' : ¬ (lastR < k * ((c - p) / 2) + (c - p) / 2 + p) := hskip
        unfold findPeriodRunsStep; dsimp only; simp only [hskip', ↓reduceIte,
          StateTransitionSpec.clientResult_pure]
        exact ⟨by omega, hcm, hln, hcnt0, hcnt_pos, hfr, hpre⟩
    · dsimp only
      exact ⟨Nat.zero_add _, by omega, Nat.zero_le n, fun _ ↦ rfl, fun h ↦ by omega, rfl, hs2_pres⟩
  · have hL := findPeriodRunsLoop_spec (w := w) (base := base) (n := n) (b := b) (c := c)
      (p := p) (fdTbl := fdTbl) (tzTbl := tzTbl) (runL := runL) (runR := runR) (s := s2)
      hb1 hc4 hp1 h2p hcn hcb (by rw [hs2_fr]; omega) (by rw [hs2_fr]; omega)
      (by rw [hs2_fr]; omega) (by rw [hs2_fr]; omega) (by rw [hs2_fr]; omega) le_rfl
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inr (by omega))
      (fun x hx ↦ by rw [hs2_pres _ (by omega)]; exact hfd x hx)
      (fun x hx ↦ by rw [hs2_pres _ (by omega)]; exact htz x hx) (hfitN.of_le (by omega))
    set cfgR := ((((base, n), (b, w)), ((c, p), (fdTbl, tzTbl))), ((runL, runR), str))
    have hweq : ∀ rem st sc, iterationWork findPeriodRunsStep
        (fun x sc' ↦ findPeriodRunsStepWork (cfgR, (x.2.1, (x.2.2.1, x.2.2.2))) sc') cfgR rem st
        sc = iterationWork findPeriodRunsStep findPeriodRunsStepWork cfgR rem st sc := by
      intro rem; induction rem with | zero => intros; rfl | succ _ ih =>
        intro _ _; simp only [iterationWork, ih]
    have hwork := hL.2.2.1
    change iterationWork findPeriodRunsStep _ cfgR numAnchors (0, (0, 0)) s2 ≤ _
    rw [hweq]; dsimp only [maxRuns, numAnchors, str, cfgR] at hnumA_le hwork ⊢; omega

end Papers.arxiv_2409_14559

end
