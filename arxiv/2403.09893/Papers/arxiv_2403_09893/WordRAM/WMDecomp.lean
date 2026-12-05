module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.WordRAM.WaveletProg

import CslibFrontier.Tactic.Realize

/-!
# Word-RAM Iterative 2D Wavelet Matrix Range Decomposition (`arXiv:2403.09893`, §§2, 5)

This module implements `wmDecompProg`, an allocation-free Word-RAM realization of
`WaveletMatrix.lean`'s iterative 2D orthogonal range decomposition `wmRangeDecomp`. Given a valid
packed Wavelet Matrix `wm` and a pre-allocated `8 * wm.L`-word scratch buffer `bBuf`, it writes
the `≤ 2 * wm.L` canonical `WMRange` entries for `[x1, x2) × [y1, y2)` into `bBuf` (4 words per
entry: `(level, sp, ep, yPrefix)`) in `≤ 25 * wm.L + 8` memory operations (`O(log n)` time).

## Main definitions

* `readWMRange`: decode the `k`-th `WMRange` entry from `bBuf`.
* `WMDecompQuery`, `WMDecompRun`: word-encoded query arguments and loop state.
* `wmDecompProg`, `WMDecompSafe`: Word-RAM `O(log n)` 2D range decomposition client.

## Main results

* `wmDecompProg_realizes`: Word-RAM realization certificate (`Realizes .exact`, `work = 0`).
* `wmDecompProg_spec`: exact set-equivalence with `wmRangeDecomp`, count bound `≤ 2 * wm.L`,
  scratch-buffer frame preservation, and `≤ 26 * wm.L + 8` memory cost.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Buffer Decoding and Word-Encoded State -/

/-- Decode the `k`-th 4-word `WMRange` record stored at `bBuf + 4 * k`. -/
@[expose] def readWMRange (mem : ℕ → ℕ) (bBuf k : ℕ) : WMRange :=
  ⟨mem (bBuf + 4 * k), mem (bBuf + 4 * k + 1), mem (bBuf + 4 * k + 2), mem (bBuf + 4 * k + 3)⟩

/-- Query parameters for `wmDecompProg`. -/
@[ext]
structure WMDecompQuery where
  /-- Base address of pre-allocated `8 * wm.L`-word scratch buffer. -/
  bBuf : ℕ
  /-- Left x-endpoint `x1`. -/
  x1 : ℕ
  /-- Right x-endpoint `x2` (exclusive). -/
  x2 : ℕ
  /-- Lower y-endpoint `y1`. -/
  y1 : ℕ
  /-- Upper y-endpoint `y2` (exclusive). -/
  y2 : ℕ
  deriving DecidableEq, Repr

/-- Faithful 5-word encoding of `WMDecompQuery`. -/
word_enc_structure encWMDecompQuery : WMDecompQuery where
  bBuf : wordWords,
  x1 : wordWords,
  x2 : wordWords,
  y1 : wordWords,
  y2 : wordWords

/-- Registered `WordEncoding` for `WMDecompQuery`. -/
instance instWordEncodingWMDecompQuery : WordEncoding WMDecompQuery := ⟨5, encWMDecompQuery⟩

/-- Loop state for iterative 2D Wavelet Matrix range decomposition. -/
@[ext]
structure WMDecompRun where
  /-- Current level `0 ≤ lvl ≤ L`. -/
  lvl : ℕ
  /-- Divergence flag (`0` = not diverged, `1` = diverged). -/
  diverged : ℕ
  /-- Active left (`lo`) interval start. -/
  spL : ℕ
  /-- Active left (`lo`) interval end. -/
  epL : ℕ
  /-- Active left (`lo`) value prefix. -/
  pL : ℕ
  /-- Active right (`hi`) interval start. -/
  spR : ℕ
  /-- Active right (`hi`) interval end. -/
  epR : ℕ
  /-- Active right (`hi`) value prefix. -/
  pR : ℕ
  /-- Number of emitted ranges written to `bBuf` so far. -/
  cnt : ℕ
  deriving DecidableEq, Repr

/-- Faithful 9-word encoding of `WMDecompRun`. -/
word_enc_structure encWMDecompRun : WMDecompRun where
  lvl : wordWords,
  diverged : wordWords,
  spL : wordWords,
  epL : wordWords,
  pL : wordWords,
  spR : wordWords,
  epR : wordWords,
  pR : wordWords,
  cnt : wordWords

/-- Registered `WordEncoding` for `WMDecompRun`. -/
instance instWordEncodingWMDecompRun : WordEncoding WMDecompRun := ⟨9, encWMDecompRun⟩

/-! ## Range-Emission Helpers -/

private def emitRangeProg (x : (ℕ × ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))) :
    Memory.Prog ℕ := do
  let bBuf := x.1.1
  let cnt := x.1.2
  let off := cnt + cnt
  let base := bBuf + off + off
  Memory.write base x.2.1
  Memory.write (base + 1) x.2.2.1
  Memory.write (base + 2) x.2.2.2.1
  Memory.write (base + 3) x.2.2.2.2
  pure (cnt + 1)

private abbrev EmitRangeSafe (w : ℕ) (x : (ℕ × ℕ) × (ℕ × (ℕ × (ℕ × ℕ))))
    (_ : Memory.State) : Prop :=
  Fits w (x.1.1 + 4 * x.1.2 + 3) ∧ Fits w (x.1.2 + 1)

private theorem emitRangeProg_realizes :
    Realizes .exact emitRangeProg
      (appendWords (appendWords wordWords wordWords)
        (appendWords wordWords (appendWords wordWords (appendWords wordWords wordWords))))
      wordWords EmitRangeSafe (fun _ _ => 0) := by
  unfold emitRangeProg
  realize
  all_goals
    rcases h with ⟨haddr, hcnt⟩
    first
    | assumption
    | exact haddr.of_le (by omega)

private theorem emitRangeProg_spec {w : ℕ} (bBuf cnt l sp ep pref : ℕ) (s : Memory.State)
    (hfr : bBuf + 4 * cnt + 3 < s.frontier) (hfit_fr : Fits w s.frontier)
    (hfit_l : Fits w l) (hfit_sp : Fits w sp) (hfit_ep : Fits w ep) (hfit_pr : Fits w pref) :
    let p := emitRangeProg ((bBuf, cnt), (l, (sp, (ep, pref))))
    let s' := (Memory.spec 0).clientState s p
    EmitRangeSafe w ((bBuf, cnt), (l, (sp, (ep, pref)))) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 4 ∧
      (Memory.spec 0).clientResult s p = cnt + 1 ∧
      s'.frontier = s.frontier ∧
      (∀ a, ¬(bBuf + 4 * cnt ≤ a ∧ a < bBuf + 4 * cnt + 4) → s'.mem a = s.mem a) ∧
      readWMRange s'.mem bBuf cnt = ⟨l, sp, ep, pref⟩ := by
  have hbase : bBuf + (cnt + cnt) + (cnt + cnt) = bBuf + 4 * cnt := by omega
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · dsimp only [EmitRangeSafe]
    exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
  · unfold emitRangeProg; dsimp only; rw [hbase]
    exact validHistory_write_bind (by omega) hfit_l
      (validHistory_write_bind (by dsimp only; omega) hfit_sp
        (validHistory_write_bind (by dsimp only; omega) hfit_ep
          (validHistory_write_bind (by dsimp only; omega) hfit_pr (validHistory_pure w _ _))))
  · unfold emitRangeProg; dsimp only
    exact memoryCost_write_bind_le (k := 3) fun _ _ =>
      memoryCost_write_bind_le (k := 2) fun _ _ =>
      memoryCost_write_bind_le (k := 1) fun _ _ =>
      memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le
  · intro a ha
    change Function.update (Function.update (Function.update (Function.update s.mem
      (bBuf + (cnt + cnt) + (cnt + cnt)) l) (bBuf + (cnt + cnt) + (cnt + cnt) + 1) sp)
      (bBuf + (cnt + cnt) + (cnt + cnt) + 2) ep)
      (bBuf + (cnt + cnt) + (cnt + cnt) + 3) pref a = s.mem a
    rw [hbase, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · unfold readWMRange
    change WMRange.mk
      (Function.update (Function.update (Function.update (Function.update s.mem
        (bBuf + (cnt + cnt) + (cnt + cnt)) l) (bBuf + (cnt + cnt) + (cnt + cnt) + 1) sp)
        (bBuf + (cnt + cnt) + (cnt + cnt) + 2) ep)
        (bBuf + (cnt + cnt) + (cnt + cnt) + 3) pref (bBuf + 4 * cnt))
      (Function.update (Function.update (Function.update (Function.update s.mem
        (bBuf + (cnt + cnt) + (cnt + cnt)) l) (bBuf + (cnt + cnt) + (cnt + cnt) + 1) sp)
        (bBuf + (cnt + cnt) + (cnt + cnt) + 2) ep)
        (bBuf + (cnt + cnt) + (cnt + cnt) + 3) pref (bBuf + 4 * cnt + 1))
      (Function.update (Function.update (Function.update (Function.update s.mem
        (bBuf + (cnt + cnt) + (cnt + cnt)) l) (bBuf + (cnt + cnt) + (cnt + cnt) + 1) sp)
        (bBuf + (cnt + cnt) + (cnt + cnt) + 2) ep)
        (bBuf + (cnt + cnt) + (cnt + cnt) + 3) pref (bBuf + 4 * cnt + 2))
      (Function.update (Function.update (Function.update (Function.update s.mem
        (bBuf + (cnt + cnt) + (cnt + cnt)) l) (bBuf + (cnt + cnt) + (cnt + cnt) + 1) sp)
        (bBuf + (cnt + cnt) + (cnt + cnt) + 2) ep)
        (bBuf + (cnt + cnt) + (cnt + cnt) + 3) pref (bBuf + 4 * cnt + 3)) = ⟨l, sp, ep, pref⟩
    rw [hbase]
    ext <;> dsimp only
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_self]

/-! ## Level Decomposition Step and `wmDecompProg` -/

private def wmDecompNotDivProg (x : (WMWork × (ℕ × ℕ)) × WMDecompRun) :
    Memory.Prog WMDecompRun := do
  let wm := x.1.1
  let lo := x.1.2.1
  let hi := x.1.2.2
  let st := x.2
  let shift := wm.L - 1 - st.lvl
  let bL := (lo >>> shift) &&& 1
  let bR := (hi >>> shift) &&& 1
  let z ← Memory.read (wm.bZ + st.lvl)
  let r1sL ← wmRank1Prog (wm, (st.lvl, st.spL))
  let r1eL ← wmRank1Prog (wm, (st.lvl, st.epL))
  let spL0 := st.spL - r1sL
  let epL0 := st.epL - r1eL
  let spL1 := z + r1sL
  let epL1 := z + r1eL
  if bL = bR then
    if bL = 1 then
      let p' := st.pL + st.pL + 1
      pure ⟨st.lvl + 1, 0, spL1, epL1, p', spL1, epL1, p', st.cnt⟩
    else
      let p' := st.pL + st.pL
      pure ⟨st.lvl + 1, 0, spL0, epL0, p', spL0, epL0, p', st.cnt⟩
  else
    pure ⟨st.lvl + 1, 1, spL0, epL0, st.pL + st.pL, spL1, epL1, st.pR + st.pR + 1, st.cnt⟩

private abbrev WMDecompNotDivSafe (w : ℕ) (x : (WMWork × (ℕ × ℕ)) × WMDecompRun)
    (s : Memory.State) : Prop :=
  let wm := x.1.1
  let st := x.2
  let z := s.mem (wm.bZ + st.lvl)
  let r1sL := (Memory.spec 0).clientResult s (wmRank1Prog (wm, (st.lvl, st.spL)))
  let r1eL := (Memory.spec 0).clientResult s (wmRank1Prog (wm, (st.lvl, st.epL)))
  st.lvl + 1 ≤ wm.L ∧ Fits w 1 ∧ Fits w (wm.bZ + st.lvl) ∧ Fits w (st.lvl + 1) ∧
  WMRank1Safe w (wm, (st.lvl, st.spL)) s ∧ WMRank1Safe w (wm, (st.lvl, st.epL)) s ∧
  r1sL ≤ st.spL ∧ r1eL ≤ st.epL ∧ Fits w (z + r1sL) ∧ Fits w (z + r1eL) ∧
  Fits w (st.pL + st.pL + 1) ∧ Fits w (st.pR + st.pR + 1)

private theorem wmDecompNotDivProg_realizes :
    Realizes .exact wmDecompNotDivProg
      (appendWords (appendWords encWMWork (appendWords wordWords wordWords)) encWMDecompRun)
      encWMDecompRun WMDecompNotDivSafe (fun _ _ => 0) := by
  unfold wmDecompNotDivProg
  realize [wmRank1Prog_realizes]
  all_goals
    rcases h with ⟨hlv, h1, hZ, hlv1, hRsL, hReL, hsL, heL, hzsL, hzeL, hpL, hpR⟩
    first
    | assumption
    | omega
    | exact hpL.of_le (by omega)
    | rwa [clientState_wmRank1Prog]

private def wmDecompDivLProg (x : (WMWork × (ℕ × ℕ)) × WMDecompRun) :
    Memory.Prog WMDecompRun := do
  let wm := x.1.1
  let bBuf := x.1.2.1
  let lo := x.1.2.2
  let st := x.2
  let bL := (lo >>> (wm.L - 1 - st.lvl)) &&& 1
  let z ← Memory.read (wm.bZ + st.lvl)
  let r1sL ← wmRank1Prog (wm, (st.lvl, st.spL))
  let r1eL ← wmRank1Prog (wm, (st.lvl, st.epL))
  let spL1 := z + r1sL
  let epL1 := z + r1eL
  if bL = 0 then
    let cnt1 ← emitRangeProg ((bBuf, st.cnt), (st.lvl + 1, (spL1, (epL1, st.pL + st.pL + 1))))
    pure ⟨st.lvl, 1, st.spL - r1sL, st.epL - r1eL, st.pL + st.pL, st.spR, st.epR, st.pR, cnt1⟩
  else
    pure ⟨st.lvl, 1, spL1, epL1, st.pL + st.pL + 1, st.spR, st.epR, st.pR, st.cnt⟩

private abbrev WMDecompDivLSafe (w : ℕ) (x : (WMWork × (ℕ × ℕ)) × WMDecompRun)
    (s : Memory.State) : Prop :=
  let wm := x.1.1
  let bBuf := x.1.2.1
  let lo := x.1.2.2
  let st := x.2
  let bL := (lo >>> (wm.L - 1 - st.lvl)) &&& 1
  let z := s.mem (wm.bZ + st.lvl)
  let r1sL := (Memory.spec 0).clientResult s (wmRank1Prog (wm, (st.lvl, st.spL)))
  let r1eL := (Memory.spec 0).clientResult s (wmRank1Prog (wm, (st.lvl, st.epL)))
  st.lvl + 1 ≤ wm.L ∧ Fits w 1 ∧ Fits w (wm.bZ + st.lvl) ∧ Fits w (st.lvl + 1) ∧
  WMRank1Safe w (wm, (st.lvl, st.spL)) s ∧ WMRank1Safe w (wm, (st.lvl, st.epL)) s ∧
  r1sL ≤ st.spL ∧ r1eL ≤ st.epL ∧ Fits w (z + r1sL) ∧ Fits w (z + r1eL) ∧
  Fits w (st.pL + st.pL + 1) ∧
  (bL = 0 → Fits w (bBuf + 4 * st.cnt + 3) ∧ Fits w (st.cnt + 1))

private theorem wmDecompDivLProg_realizes :
    Realizes .exact wmDecompDivLProg
      (appendWords (appendWords encWMWork (appendWords wordWords wordWords)) encWMDecompRun)
      encWMDecompRun WMDecompDivLSafe (fun _ _ => 0) := by
  unfold wmDecompDivLProg
  realize [wmRank1Prog_realizes, emitRangeProg_realizes]
  all_goals
    rcases h with ⟨hlv, h1, hZ, hlv1, hRsL, hReL, hsL, heL, hzsL, hzeL, hpL, hEmL⟩
    first
    | assumption
    | omega
    | exact hpL.of_le (by omega)
    | exact hEmL ‹_›
    | rwa [clientState_wmRank1Prog]

private def wmDecompDivRProg (x : (WMWork × (ℕ × ℕ)) × WMDecompRun) :
    Memory.Prog WMDecompRun := do
  let wm := x.1.1
  let bBuf := x.1.2.1
  let hi := x.1.2.2
  let st := x.2
  let bR := (hi >>> (wm.L - 1 - st.lvl)) &&& 1
  let z ← Memory.read (wm.bZ + st.lvl)
  let r1sR ← wmRank1Prog (wm, (st.lvl, st.spR))
  let r1eR ← wmRank1Prog (wm, (st.lvl, st.epR))
  let spR0 := st.spR - r1sR
  let epR0 := st.epR - r1eR
  if bR = 1 then
    let cnt2 ← emitRangeProg ((bBuf, st.cnt), (st.lvl + 1, (spR0, (epR0, st.pR + st.pR))))
    pure ⟨st.lvl + 1, 1, st.spL, st.epL, st.pL, z + r1sR, z + r1eR, st.pR + st.pR + 1, cnt2⟩
  else
    pure ⟨st.lvl + 1, 1, st.spL, st.epL, st.pL, spR0, epR0, st.pR + st.pR, st.cnt⟩

private abbrev WMDecompDivRSafe (w : ℕ) (x : (WMWork × (ℕ × ℕ)) × WMDecompRun)
    (s : Memory.State) : Prop :=
  let wm := x.1.1
  let bBuf := x.1.2.1
  let hi := x.1.2.2
  let st := x.2
  let bR := (hi >>> (wm.L - 1 - st.lvl)) &&& 1
  let z := s.mem (wm.bZ + st.lvl)
  let r1sR := (Memory.spec 0).clientResult s (wmRank1Prog (wm, (st.lvl, st.spR)))
  let r1eR := (Memory.spec 0).clientResult s (wmRank1Prog (wm, (st.lvl, st.epR)))
  st.lvl + 1 ≤ wm.L ∧ Fits w 1 ∧ Fits w (wm.bZ + st.lvl) ∧ Fits w (st.lvl + 1) ∧
  WMRank1Safe w (wm, (st.lvl, st.spR)) s ∧ WMRank1Safe w (wm, (st.lvl, st.epR)) s ∧
  r1sR ≤ st.spR ∧ r1eR ≤ st.epR ∧ Fits w (z + r1sR) ∧ Fits w (z + r1eR) ∧
  Fits w (st.pR + st.pR + 1) ∧
  (bR = 1 → Fits w (bBuf + 4 * st.cnt + 3) ∧ Fits w (st.cnt + 1))

private theorem wmDecompDivRProg_realizes :
    Realizes .exact wmDecompDivRProg
      (appendWords (appendWords encWMWork (appendWords wordWords wordWords)) encWMDecompRun)
      encWMDecompRun WMDecompDivRSafe (fun _ _ => 0) := by
  unfold wmDecompDivRProg
  realize [wmRank1Prog_realizes, emitRangeProg_realizes]
  all_goals
    rcases h with ⟨hlv, h1, hZ, hlv1, hRsR, hReR, hsR, heR, hzsR, hzeR, hpR, hEmR⟩
    first
    | assumption
    | omega
    | exact hpR.of_le (by omega)
    | exact hEmR ‹_›
    | rwa [clientState_wmRank1Prog]

private def wmDecompDivProg (x : (WMWork × (ℕ × (ℕ × ℕ))) × WMDecompRun) :
    Memory.Prog WMDecompRun := do
  let st1 ← wmDecompDivLProg ((x.1.1, (x.1.2.1, x.1.2.2.1)), x.2)
  wmDecompDivRProg ((x.1.1, (x.1.2.1, x.1.2.2.2)), st1)

private abbrev WMDecompDivSafe (w : ℕ) (x : (WMWork × (ℕ × (ℕ × ℕ))) × WMDecompRun)
    (s : Memory.State) : Prop :=
  let st1 := (Memory.spec 0).clientResult s
    (wmDecompDivLProg ((x.1.1, (x.1.2.1, x.1.2.2.1)), x.2))
  let s1 := (Memory.spec 0).clientState s
    (wmDecompDivLProg ((x.1.1, (x.1.2.1, x.1.2.2.1)), x.2))
  WMDecompDivLSafe w ((x.1.1, (x.1.2.1, x.1.2.2.1)), x.2) s ∧
  WMDecompDivRSafe w ((x.1.1, (x.1.2.1, x.1.2.2.2)), st1) s1

private theorem wmDecompDivProg_realizes :
    Realizes .exact wmDecompDivProg
      (appendWords (appendWords encWMWork (appendWords wordWords
        (appendWords wordWords wordWords))) encWMDecompRun)
      encWMDecompRun WMDecompDivSafe (fun _ _ => 0) := by
  unfold wmDecompDivProg
  realize [wmDecompDivLProg_realizes, wmDecompDivRProg_realizes]
  · exact h.1
  · exact h.2

private def wmDecompStepProg (x : (WMWork × (ℕ × (ℕ × ℕ))) × WMDecompRun) :
    Memory.Prog WMDecompRun :=
  if x.2.diverged = 0 then
    wmDecompNotDivProg ((x.1.1, (x.1.2.2.1, x.1.2.2.2)), x.2)
  else
    wmDecompDivProg x

private abbrev WMDecompStepSafe (w : ℕ) (x : (WMWork × (ℕ × (ℕ × ℕ))) × WMDecompRun)
    (s : Memory.State) : Prop :=
  if x.2.diverged = 0 then
    WMDecompNotDivSafe w ((x.1.1, (x.1.2.2.1, x.1.2.2.2)), x.2) s
  else
    WMDecompDivSafe w x s

private theorem wmDecompStepProg_realizes :
    Realizes .exact wmDecompStepProg
      (appendWords (appendWords encWMWork (appendWords wordWords
        (appendWords wordWords wordWords))) encWMDecompRun)
      encWMDecompRun WMDecompStepSafe (fun _ _ => 0) := by
  unfold wmDecompStepProg
  realize [wmDecompNotDivProg_realizes, wmDecompDivProg_realizes]
  · simpa [WMDecompStepSafe, ‹d.2.diverged = 0›] using h
  · simpa [WMDecompStepSafe, ‹d.2.diverged ≠ 0›] using h

private def wmDecompNonEmptyProg (x : (WMWork × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) :
    Memory.Prog ℕ := do
  let wm := x.1.1
  let bBuf := x.1.2.1
  let x1 := x.2.1
  let x2 := x.2.2
  let init : WMDecompRun := ⟨0, 0, x1, x2, 0, x1, x2, 0, 0⟩
  let fin ← iterate wmDecompStepProg x.1 wm.L init
  let cnt1 ← emitRangeProg ((bBuf, fin.cnt), (wm.L, (fin.spL, (fin.epL, fin.pL))))
  if fin.diverged = 0 then
    pure cnt1
  else
    emitRangeProg ((bBuf, cnt1), (wm.L, (fin.spR, (fin.epR, fin.pR))))

private abbrev WMDecompNonEmptySafe (w : ℕ)
    (x : (WMWork × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let wm := x.1.1
  let bBuf := x.1.2.1
  let init : WMDecompRun := ⟨0, 0, x.2.1, x.2.2, 0, x.2.1, x.2.2, 0, 0⟩
  let fin := (Memory.spec 0).clientResult s (iterate wmDecompStepProg x.1 wm.L init)
  Fits w 0 ∧
  iterationSafe wmDecompStepProg WMDecompStepSafe w x.1 wm.L init s ∧
  Fits w (bBuf + 4 * fin.cnt + 3) ∧ Fits w (fin.cnt + 1) ∧
  (fin.diverged ≠ 0 → Fits w (bBuf + 4 * (fin.cnt + 1) + 3) ∧ Fits w (fin.cnt + 2))

private theorem wmDecompStepProg_cost_pos (x : (WMWork × (ℕ × (ℕ × ℕ))) × WMDecompRun)
    (s : Memory.State) : 1 ≤ memoryCost (wmDecompStepProg x) s := by
  unfold wmDecompStepProg
  split_ifs
  · unfold wmDecompNotDivProg; dsimp only
    rw [memoryCost_bind', memoryCost_read]; omega
  · unfold wmDecompDivProg wmDecompDivLProg; dsimp only
    rw [memoryCost_bind', memoryCost_bind', memoryCost_read]; omega

private theorem wmDecompNonEmptyProg_realizes_work :
    Realizes .exact wmDecompNonEmptyProg
      (appendWords (appendWords encWMWork (appendWords wordWords
        (appendWords wordWords wordWords))) (appendWords wordWords wordWords))
      wordWords WMDecompNonEmptySafe (fun d _ => d.1.1.L) := by
  unfold wmDecompNonEmptyProg
  realize [wmDecompStepProg_realizes, emitRangeProg_realizes]
  all_goals
    rcases h with ⟨h0, hit, hE1a, hE1b, hE2⟩
    first
    | exact ⟨hE1a, hE1b⟩
    | exact hE2 ‹_›
    | exact (iterationWork_zero _ _ _ _ _).le
    | exact iterationSafe_map_wm (f := Prod.fst) wmDecompStepProg WMDecompStepSafe w d d.1.1.L
        _ s hit

private theorem wmDecompNonEmptyProg_realizes :
    Realizes .exact wmDecompNonEmptyProg
      (appendWords (appendWords encWMWork (appendWords wordWords
        (appendWords wordWords wordWords))) (appendWords wordWords wordWords))
      wordWords WMDecompNonEmptySafe (fun _ _ => 0) :=
  wmDecompNonEmptyProg_realizes_work.mono_mul 2 fun d s => by
    unfold wmDecompNonEmptyProg; dsimp only
    rw [memoryCost_bind']
    have hle := iterationWork_zero_le wmDecompStepProg wmDecompStepProg_cost_pos d.1 d.1.1.L
      ⟨0, 0, d.2.1, d.2.2, 0, d.2.1, d.2.2, 0, 0⟩ s
    rw [iterationWork_zero] at hle
    omega

/-- Run iterative 2D Wavelet Matrix range decomposition for `[q.x1, q.x2) × [q.y1, q.y2)`,
writing the emitted `WMRange` entries into `q.bBuf` and returning their count (`≤ 2 * wm.L`). -/
def wmDecompProg (x : WMWork × WMDecompQuery) : Memory.Prog ℕ :=
  if x.2.y2 ≤ x.2.y1 then
    pure 0
  else
    wmDecompNonEmptyProg ((x.1, (x.2.bBuf, (x.2.y1, x.2.y2 - 1))), (x.2.x1, x.2.x2))

/-- Domain predicate for `wmDecompProg`. -/
def WMDecompSafe (w : ℕ) (x : WMWork × WMDecompQuery) (s : Memory.State) : Prop :=
  let wm := x.1
  let q := x.2
  Fits w 0 ∧
  (¬q.y2 ≤ q.y1 →
    1 ≤ q.y2 ∧
    WMDecompNonEmptySafe w ((wm, (q.bBuf, (q.y1, q.y2 - 1))), (q.x1, q.x2)) s)

/-- Word-RAM realization certificate for `wmDecompProg` (`work = 0`). -/
theorem wmDecompProg_realizes :
    Realizes .exact wmDecompProg (appendWords encWMWork encWMDecompQuery) wordWords
      WMDecompSafe (fun _ _ => 0) := by
  unfold wmDecompProg
  realize [wmDecompNonEmptyProg_realizes]
  · exact (h.2 (by omega)).1
  · exact (h.2 (by omega)).2

/-! ## Correctness and `O(log n)` Complexity of `wmDecompProg` -/

private theorem wmDecomp_inv_le_step (L : ℕ) (S : List ℕ) (x1 x2 lo hi : ℕ)
    (hx1 : x1 ≤ x2) (hx2 : x2 ≤ S.length) :
    let init : WMDecompState := ⟨false, x1, x2, 0, x1, x2, 0, []⟩
    ∀ k ≤ L,
      let st := (List.range k).foldl (fun st l => wmDecompStep L S lo hi l st) init
      st.spL ≤ st.epL ∧ st.epL ≤ S.length ∧ st.spR ≤ st.epR ∧ st.epR ≤ S.length ∧
      st.pL < 2 ^ k ∧ st.pR < 2 ^ k ∧
      (!st.diverged →
        st.spL = st.spR ∧ st.epL = st.epR ∧ st.pL = st.pR ∧ st.emitted = []) ∧
      (st.diverged → 1 ≤ k ∧ st.emitted.length ≤ 2 * (k - 1)) := by
  intro init k
  induction k with
  | zero =>
    intro _
    simp [init, hx1, hx2]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hsL, heL, hsR, heR, hpL, hpR, hnd, hdv⟩ := ih (by omega)
    set st := (List.range k).foldl (fun st l => wmDecompStep L S lo hi l st) init
    have hmL0 := wmLevel_slice_mapRange0 L S k hsL
    have hmL1 := wmLevel_slice_mapRange1 L S k hsL
    have hmR0 := wmLevel_slice_mapRange0 L S k hsR
    have hmR1 := wmLevel_slice_mapRange1 L S k hsR
    cases hdiv : st.diverged
    · rw [wmDecompStep_not_diverged _ _ _ _ _ _ hdiv]; dsimp only
      obtain ⟨hspEq, hepEq, hpEq, hem⟩ := hnd (by simp [hdiv])
      by_cases hb : wmBit L k lo = wmBit L k hi
      · rw [ite_eq_left hb]
        cases hbL : wmBit L k lo
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
          exact ⟨hmL0.1, hmL0.2.1, hmL0.1, hmL0.2.1, by rw [Nat.pow_succ]; omega,
            by rw [Nat.pow_succ]; omega, fun _ => ⟨trivial, trivial, trivial, hem⟩,
            fun h => False.elim h⟩
        · simp only [↓reduceIte, Bool.toNat_true]
          exact ⟨hmL1.1, hmL1.2.1, hmL1.1, hmL1.2.1, by rw [Nat.pow_succ]; omega,
            by rw [Nat.pow_succ]; omega, fun _ => ⟨trivial, trivial, trivial, hem⟩,
            fun h => Bool.noConfusion h⟩
      · rw [ite_eq_right hb]; dsimp only
        exact ⟨hmL0.1, hmL0.2.1, hmR1.1, hmR1.2.1, by rw [Nat.pow_succ]; omega,
          by rw [Nat.pow_succ]; omega, fun h => Bool.noConfusion h,
          fun _ => ⟨by omega, by rw [hem]; simp⟩⟩
    · rw [wmDecompStep_diverged _ _ _ _ _ _ hdiv]; dsimp only
      obtain ⟨hk1, hlen⟩ := hdv hdiv
      cases hbL : wmBit L k lo <;> cases hbR : wmBit L k hi
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hmL0.1, hmL0.2.1, hmR0.1, hmR0.2.1, by rw [Nat.pow_succ]; omega,
          by rw [Nat.pow_succ]; omega, fun h => Bool.noConfusion h,
          fun _ => ⟨by omega, by simp only [List.length_cons]; omega⟩⟩
      · simp only [Bool.not_false, ↓reduceIte]
        exact ⟨hmL0.1, hmL0.2.1, hmR1.1, hmR1.2.1, by rw [Nat.pow_succ]; omega,
          by rw [Nat.pow_succ]; omega, fun h => Bool.noConfusion h,
          fun _ => ⟨by omega, by simp only [List.length_cons]; omega⟩⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hmL1.1, hmL1.2.1, hmR0.1, hmR0.2.1, by rw [Nat.pow_succ]; omega,
          by rw [Nat.pow_succ]; omega, fun h => False.elim h,
          fun _ => ⟨by omega, by omega⟩⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hmL1.1, hmL1.2.1, hmR1.1, hmR1.2.1, by rw [Nat.pow_succ]; omega,
          by rw [Nat.pow_succ]; omega, fun h => False.elim h,
          fun _ => ⟨by omega, by simp only [List.length_cons]; omega⟩⟩

/-- **End-to-end correctness and `O(log n)` complexity of `wmDecompProg`:**
for any valid packed Wavelet Matrix `wm` for `S` and pre-allocated scratch buffer `bBuf` of size
`8 * wm.L` disjoint from `[wm.bPop, wm.bDbot)`:
1. `wmDecompProg` is safe (`WMDecompSafe`) and produces a `ValidHistory`;
2. total memory cost is `≤ 26 * wm.L + 8`;
3. `s'.frontier = s₀.frontier` and all memory outside `[bBuf, bBuf + 8 * wm.L)` is preserved;
4. returned count `cnt ≤ 2 * wm.L`, and `readWMRange s'.mem bBuf k` (`k < cnt`) enumerates
   exactly the canonical `WMRange`s of `wmRangeDecomp wm.L S q.x1 q.x2 q.y1 q.y2`. -/
theorem wmDecompProg_spec {w : ℕ} (wm : WMWork) (S : List ℕ) (q : WMDecompQuery)
    (s₀ : Memory.State) (hv : WMValid wm S s₀)
    (hbuf_fr : q.bBuf + 8 * wm.L ≤ s₀.frontier)
    (hbuf_disj : wm.bDbot ≤ q.bBuf ∨ q.bBuf + 8 * wm.L ≤ wm.bPop)
    (hx1 : q.x1 ≤ q.x2) (hx2 : q.x2 ≤ wm.n) (hy2 : q.y2 ≤ 2 ^ wm.L)
    (hfit_fr : Fits w s₀.frontier) (hfit_pow : Fits w (2 ^ wm.L)) (hfit1 : Fits w 1) :
    let p := wmDecompProg (wm, q)
    let cnt := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    WMDecompSafe w (wm, q) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 26 * wm.L + 8 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(q.bBuf ≤ a ∧ a < q.bBuf + 8 * wm.L) → s'.mem a = s₀.mem a) ∧
      cnt ≤ 2 * wm.L ∧
      (∀ r, r ∈ wmRangeDecomp wm.L S q.x1 q.x2 q.y1 q.y2 ↔
        ∃ k < cnt, readWMRange s'.mem q.bBuf k = r) := by
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hL_pos := hv.hL_pos
  have hL_lt_pow : wm.L < 2 ^ wm.L := Nat.lt_two_pow_self
  by_cases hy : q.y2 ≤ q.y1
  · unfold wmDecompProg
    rw [ite_eq_left hy, wmRangeDecomp_of_le _ _ _ _ _ _ hy]
    refine ⟨⟨hfit0, fun h => absurd hy h⟩, validHistory_pure w _ _, by simp, rfl,
      fun _ _ => rfl, Nat.zero_le _, fun r => by simp [clientResult_pure]⟩
  · let lo := q.y1
    let hi := q.y2 - 1
    have hlo_hi : lo ≤ hi := by omega
    have hlo_lt : lo < 2 ^ wm.L := by omega
    have hhi_lt : hi < 2 ^ wm.L := by omega
    let initP : WMDecompState := ⟨false, q.x1, q.x2, 0, q.x1, q.x2, 0, []⟩
    let initR : WMDecompRun := ⟨0, 0, q.x1, q.x2, 0, q.x1, q.x2, 0, 0⟩
    let env := (wm, (q.bBuf, (lo, hi)))
    have hbounds := wmDecomp_inv_le_step wm.L S q.x1 q.x2 lo hi hx1 (by rw [hv.hn_eq]; exact hx2)
    let Inv : ℕ → WMDecompRun → Memory.State → Prop := fun rem st s =>
      st.lvl + rem = wm.L ∧
      s.frontier = s₀.frontier ∧
      (∀ a, ¬(q.bBuf ≤ a ∧ a < q.bBuf + 8 * wm.L) → s.mem a = s₀.mem a) ∧
      let sp := (List.range st.lvl).foldl (fun st l => wmDecompStep wm.L S lo hi l st) initP
      st.diverged = sp.diverged.toNat ∧
      st.spL = sp.spL ∧ st.epL = sp.epL ∧ st.pL = sp.pL ∧
      st.spR = sp.spR ∧ st.epR = sp.epR ∧ st.pR = sp.pR ∧
      st.cnt = sp.emitted.length ∧
      (∀ k, (hk : k < sp.emitted.length) →
        readWMRange s.mem q.bBuf k = sp.emitted.reverse[k]'(by rw [List.length_reverse]; exact hk))
    have hstep : ∀ rem st s, Inv (rem + 1) st s →
        WMDecompStepSafe w (env, st) s ∧
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (wmDecompStepProg (env, st))) ∧
        memoryCost (wmDecompStepProg (env, st)) s ≤ 26 ∧
        Inv rem ((Memory.spec 0).clientResult s (wmDecompStepProg (env, st)))
                ((Memory.spec 0).clientState s (wmDecompStepProg (env, st))) := by
      intro rem st s ⟨hsum, hsfr, hframe, hdiv, hspL, hepL, hpL, hspR, hepR, hpR, hcnt, hbuf⟩
      have hlvl : st.lvl < wm.L := by omega
      have hv_s : WMValid wm S s :=
        hv.of_frame (by omega) fun a h1 h2 => hframe a (by omega)
      set sp := (List.range st.lvl).foldl (fun st l => wmDecompStep wm.L S lo hi l st) initP
      obtain ⟨hspL_le, hepL_le, hspR_le, hepR_le, hpL_lt, hpR_lt, hnd, hdv⟩ :=
        hbounds st.lvl (by omega)
      change st.pL = sp.pL at hpL
      change st.pR = sp.pR at hpR
      change sp.spL ≤ sp.epL at hspL_le
      change sp.epL ≤ S.length at hepL_le
      change sp.spR ≤ sp.epR at hspR_le
      change sp.epR ≤ S.length at hepR_le
      change sp.pL < 2 ^ st.lvl at hpL_lt
      change sp.pR < 2 ^ st.lvl at hpR_lt
      change (!sp.diverged) = true → sp.spL = sp.spR ∧ sp.epL = sp.epR ∧ sp.pL = sp.pR ∧
        sp.emitted = [] at hnd
      change sp.diverged = true → 1 ≤ st.lvl ∧ sp.emitted.length ≤ 2 * (st.lvl - 1) at hdv
      rw [hv.hn_eq] at hepL_le hepR_le
      have hspL_n : st.spL ≤ wm.n := by omega
      have hepL_n : st.epL ≤ wm.n := by omega
      have hspR_n : st.spR ≤ wm.n := by omega
      have hepR_n : st.epR ≤ wm.n := by omega
      obtain ⟨hsRsL, hvRsL, hmcRsL, hstRsL, hresRsL⟩ :=
        wmRank1Prog_spec wm S s hv_s hlvl hspL_n (hsfr.symm ▸ hfit_fr) hfit_pow
      obtain ⟨hsReL, hvReL, hmcReL, hstReL, hresReL⟩ :=
        wmRank1Prog_spec wm S s hv_s hlvl hepL_n (hsfr.symm ▸ hfit_fr) hfit_pow
      obtain ⟨hsRsR, hvRsR, hmcRsR, hstRsR, hresRsR⟩ :=
        wmRank1Prog_spec wm S s hv_s hlvl hspR_n (hsfr.symm ▸ hfit_fr) hfit_pow
      obtain ⟨hsReR, hvReR, hmcReR, hstReR, hresReR⟩ :=
        wmRank1Prog_spec wm S s hv_s hlvl hepR_n (hsfr.symm ▸ hfit_fr) hfit_pow
      have hZ_eq : s.mem (wm.bZ + st.lvl) = wmZeros wm.L S st.lvl := hv_s.hZ st.lvl hlvl
      have hZ_addr : wm.bZ + st.lvl < s.frontier := by
        have := hv_s.hbDbot; have := hv_s.hfr; omega
      have hle_spL : wmRank1 wm.L S st.lvl st.spL ≤ st.spL := by
        have := wmRank0_add_wmRank1 wm.L S st.lvl st.spL (by rw [hv.hn_eq]; exact hspL_n); omega
      have hle_epL : wmRank1 wm.L S st.lvl st.epL ≤ st.epL := by
        have := wmRank0_add_wmRank1 wm.L S st.lvl st.epL (by rw [hv.hn_eq]; exact hepL_n); omega
      have hle_spR : wmRank1 wm.L S st.lvl st.spR ≤ st.spR := by
        have := wmRank0_add_wmRank1 wm.L S st.lvl st.spR (by rw [hv.hn_eq]; exact hspR_n); omega
      have hle_epR : wmRank1 wm.L S st.lvl st.epR ≤ st.epR := by
        have := wmRank0_add_wmRank1 wm.L S st.lvl st.epR (by rw [hv.hn_eq]; exact hepR_n); omega
      have hz_spL : wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.spL ≤ wm.n := by
        have := wmZeros_add_wmRank1_le wm.L S st.lvl st.spL; rw [hv.hn_eq] at this; exact this
      have hz_epL : wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.epL ≤ wm.n := by
        have := wmZeros_add_wmRank1_le wm.L S st.lvl st.epL; rw [hv.hn_eq] at this; exact this
      have hz_spR : wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.spR ≤ wm.n := by
        have := wmZeros_add_wmRank1_le wm.L S st.lvl st.spR; rw [hv.hn_eq] at this; exact this
      have hz_epR : wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.epR ≤ wm.n := by
        have := wmZeros_add_wmRank1_le wm.L S st.lvl st.epR; rw [hv.hn_eq] at this; exact this
      have hpL2_lt : st.pL + st.pL + 1 < 2 ^ wm.L := by
        have h1 : 2 ^ (st.lvl + 1) ≤ 2 ^ wm.L := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ] at h1; omega
      have hpR2_lt : st.pR + st.pR + 1 < 2 ^ wm.L := by
        have h1 : 2 ^ (st.lvl + 1) ≤ 2 ^ wm.L := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ] at h1; omega
      have hbL_eq : ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = (wmBit wm.L st.lvl lo).toNat := by
        rw [nat_shiftRight_and_one]; rfl
      have hbR_eq : ((hi >>> (wm.L - 1 - st.lvl)) &&& 1) = (wmBit wm.L st.lvl hi).toNat := by
        rw [nat_shiftRight_and_one]; rfl
      have hsp_next : (List.range (st.lvl + 1)).foldl
          (fun st l => wmDecompStep wm.L S lo hi l st) initP =
          wmDecompStep wm.L S lo hi st.lvl sp := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmapL0 : (st.spL - wmRank1 wm.L S st.lvl st.spL,
          st.epL - wmRank1 wm.L S st.lvl st.epL) = wmMapRange0 wm.L S st.lvl sp.spL sp.epL := by
        rw [wmMapRange0_eq_pair, ← hspL, ← hepL]
        have h1 := wmRank0_add_wmRank1 wm.L S st.lvl st.spL (by rw [hv.hn_eq]; exact hspL_n)
        have h2 := wmRank0_add_wmRank1 wm.L S st.lvl st.epL (by rw [hv.hn_eq]; exact hepL_n)
        ext <;> dsimp only <;> omega
      have hmapL1 : (wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.spL,
          wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.epL) =
          wmMapRange1 wm.L S st.lvl sp.spL sp.epL := by
        rw [wmMapRange1_eq_pair, ← hspL, ← hepL]
      have hmapR0 : (st.spR - wmRank1 wm.L S st.lvl st.spR,
          st.epR - wmRank1 wm.L S st.lvl st.epR) = wmMapRange0 wm.L S st.lvl sp.spR sp.epR := by
        rw [wmMapRange0_eq_pair, ← hspR, ← hepR]
        have h1 := wmRank0_add_wmRank1 wm.L S st.lvl st.spR (by rw [hv.hn_eq]; exact hspR_n)
        have h2 := wmRank0_add_wmRank1 wm.L S st.lvl st.epR (by rw [hv.hn_eq]; exact hepR_n)
        ext <;> dsimp only <;> omega
      have hmapR1 : (wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.spR,
          wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.epR) =
          wmMapRange1 wm.L S st.lvl sp.spR sp.epR := by
        rw [wmMapRange1_eq_pair, ← hspR, ← hepR]
      have hfr_n : wm.n ≤ s.frontier := by have := hv_s.hfr; omega
      cases hdiv_b : sp.diverged
      · have hdiv0 : st.diverged = 0 := by rw [hdiv, hdiv_b]; rfl
        obtain ⟨hspEq, hepEq, hpEq, hem⟩ := hnd (by rw [hdiv_b]; rfl)
        have hsafe : WMDecompStepSafe w (env, st) s := by
          dsimp only [WMDecompStepSafe, env]
          rw [ite_eq_left hdiv0]
          dsimp only [WMDecompNotDivSafe]
          rw [hZ_eq, hresRsL, hresReL]
          exact ⟨by omega, hfit1, hfit_fr.of_le (by omega), hfit_pow.of_le (by omega),
            hsRsL, hsReL, hle_spL, hle_epL, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
            hfit_pow.of_le (le_of_lt hpL2_lt), hfit_pow.of_le (le_of_lt hpR2_lt)⟩
        have hvh : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (wmDecompStepProg (env, st))) := by
          unfold wmDecompStepProg; dsimp only [env]; rw [ite_eq_left hdiv0]
          unfold wmDecompNotDivProg; dsimp only
          refine validHistory_read_bind hZ_addr (validHistory_bind_step hvRsL ?_)
          rw [hstRsL]
          refine validHistory_bind_step hvReL ?_
          rw [hstReL]
          exact validHistory_ite
            (fun _ => validHistory_ite (fun _ => validHistory_pure w _ _)
              (fun _ => validHistory_pure w _ _))
            (fun _ => validHistory_pure w _ _)
        have hmc : memoryCost (wmDecompStepProg (env, st)) s ≤ 26 := by
          unfold wmDecompStepProg; dsimp only [env]; rw [ite_eq_left hdiv0]
          unfold wmDecompNotDivProg; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind', hstRsL,
            memoryCost_bind', hstReL]
          exact (Nat.add_le_add_left (Nat.add_le_add hmcRsL (Nat.add_le_add hmcReL
            (memoryCost_ite_le
              (memoryCost_ite_le (memoryCost_pure _ _).le (memoryCost_pure _ _).le)
              (memoryCost_pure _ _).le))) 1).trans (by omega)
        refine ⟨hsafe, hvh, hmc, ?_⟩
        have hrun :
            (Memory.spec 0).clientState s (wmDecompStepProg (env, st)) = s ∧
            (Memory.spec 0).clientResult s (wmDecompStepProg (env, st)) =
              let bL := wmBit wm.L st.lvl lo
              let bR := wmBit wm.L st.lvl hi
              if bL = bR then
                if bL then
                  ⟨st.lvl + 1, 0, (wmMapRange1 wm.L S st.lvl sp.spL sp.epL).1,
                    (wmMapRange1 wm.L S st.lvl sp.spL sp.epL).2, sp.pL * 2 + 1,
                    (wmMapRange1 wm.L S st.lvl sp.spL sp.epL).1,
                    (wmMapRange1 wm.L S st.lvl sp.spL sp.epL).2, sp.pL * 2 + 1, st.cnt⟩
                else
                  ⟨st.lvl + 1, 0, (wmMapRange0 wm.L S st.lvl sp.spL sp.epL).1,
                    (wmMapRange0 wm.L S st.lvl sp.spL sp.epL).2, sp.pL * 2,
                    (wmMapRange0 wm.L S st.lvl sp.spL sp.epL).1,
                    (wmMapRange0 wm.L S st.lvl sp.spL sp.epL).2, sp.pL * 2, st.cnt⟩
              else
                ⟨st.lvl + 1, 1, (wmMapRange0 wm.L S st.lvl sp.spL sp.epL).1,
                  (wmMapRange0 wm.L S st.lvl sp.spL sp.epL).2, sp.pL * 2,
                  (wmMapRange1 wm.L S st.lvl sp.spR sp.epR).1,
                  (wmMapRange1 wm.L S st.lvl sp.spR sp.epR).2, sp.pR * 2 + 1, st.cnt⟩ := by
          unfold wmDecompStepProg; dsimp only [env]; rw [ite_eq_left hdiv0]
          unfold wmDecompNotDivProg; dsimp only
          rw [clientState_bind, clientState_read, clientResult_read,
            clientState_bind, hstRsL, hresRsL, clientState_bind, hstReL, hresReL,
            clientResult_bind, clientState_read, clientResult_read,
            clientResult_bind, hstRsL, hresRsL, clientResult_bind, hstReL, hresReL,
            hbL_eq, hbR_eq, hZ_eq]
          have hm01 : st.spL - wmRank1 wm.L S st.lvl st.spL =
              (wmMapRange0 wm.L S st.lvl sp.spL sp.epL).1 := congrArg Prod.fst hmapL0
          have hm02 : st.epL - wmRank1 wm.L S st.lvl st.epL =
              (wmMapRange0 wm.L S st.lvl sp.spL sp.epL).2 := congrArg Prod.snd hmapL0
          have hm11 : wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.spL =
              (wmMapRange1 wm.L S st.lvl sp.spL sp.epL).1 := congrArg Prod.fst hmapL1
          have hm12 : wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.epL =
              (wmMapRange1 wm.L S st.lvl sp.spL sp.epL).2 := congrArg Prod.snd hmapL1
          cases h1 : wmBit wm.L st.lvl lo <;> cases h2 : wmBit wm.L st.lvl hi
          all_goals
            simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte, Nat.zero_ne_one,
              Nat.one_ne_zero, Bool.false_eq_true, Bool.true_eq_false, clientResult_pure]
            refine ⟨rfl, ?_⟩
            ext <;> dsimp only <;> (try rw [← hspEq, ← hepEq]) <;> (try rw [← hpEq]) <;>
              first
              | (rw [hpL]; omega) | (rw [hpR, ← hpEq]; omega)
              | exact hm01 | exact hm02 | exact hm11 | exact hm12
        rw [hrun.1, hrun.2]
        dsimp only [Inv]
        cases h1 : wmBit wm.L st.lvl lo <;> cases h2 : wmBit wm.L st.lvl hi
        all_goals
          simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
          have hstep_sp := wmDecompStep_not_diverged wm.L S lo hi st.lvl sp hdiv_b
          refine ⟨by omega, hsfr, hframe,
            by rw [hsp_next, hstep_sp]; simp [h1, h2],
            by rw [hsp_next, hstep_sp]; simp [h1, h2],
            by rw [hsp_next, hstep_sp]; simp [h1, h2],
            by rw [hsp_next, hstep_sp]; simp [h1, h2],
            by rw [hsp_next, hstep_sp]; simp [h1, h2, ← hspEq, ← hepEq],
            by rw [hsp_next, hstep_sp]; simp [h1, h2, ← hspEq, ← hepEq],
            by rw [hsp_next, hstep_sp]; simp [h1, h2, ← hpEq],
            by rw [hsp_next, hstep_sp]; simp [h1, h2, hcnt],
            fun k hk => ?_⟩
          have hk' : k < sp.emitted.length := by
            rw [hsp_next, hstep_sp] at hk; simpa [h1, h2] using hk
          rw [hbuf k hk']
          have heq_em : ((List.range (st.lvl + 1)).foldl
              (fun st l => wmDecompStep wm.L S lo hi l st) initP).emitted = sp.emitted := by
            rw [hsp_next, hstep_sp]; simp [h1, h2]
          simp only [heq_em]
      · have hdiv1 : st.diverged = 1 := by rw [hdiv, hdiv_b]; rfl
        have hdiv_ne : st.diverged ≠ 0 := by omega
        obtain ⟨hlvl_pos, hlen_le⟩ := hdv hdiv_b
        have hcnt_le : st.cnt ≤ 2 * (st.lvl - 1) := by omega
        have hcnt1_le :
            (if ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 then st.cnt + 1 else st.cnt) ≤
              2 * st.lvl - 1 := by split_ifs <;> omega
        have hbuf_c0 : q.bBuf + 4 * st.cnt + 3 < s.frontier := by omega
        have hbuf_c1 :
            q.bBuf + 4 * (if ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 then st.cnt + 1
              else st.cnt) + 3 < s.frontier := by omega
        let spL1 := wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.spL
        let epL1 := wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.epL
        let spR0 := st.spR - wmRank1 wm.L S st.lvl st.spR
        let epR0 := st.epR - wmRank1 wm.L S st.lvl st.epR
        obtain ⟨_, hvEm1, hmcEm1, hresEm1, hfrEm1, hframeEm1, hreadEm1⟩ :=
          emitRangeProg_spec q.bBuf st.cnt (st.lvl + 1) spL1 epL1 (st.pL + st.pL + 1) s
            hbuf_c0 (hsfr.symm ▸ hfit_fr) (hfit_pow.of_le (by omega))
            (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega))
            (hfit_pow.of_le (le_of_lt hpL2_lt))
        let pL := wmDecompDivLProg ((wm, (q.bBuf, lo)), st)
        let st1 := (Memory.spec 0).clientResult s pL
        let s1 := (Memory.spec 0).clientState s pL
        let cnt1 := if ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 then st.cnt + 1 else st.cnt
        have hpL_res : st1 =
            if ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 then
              ⟨st.lvl, 1, st.spL - wmRank1 wm.L S st.lvl st.spL,
                st.epL - wmRank1 wm.L S st.lvl st.epL, st.pL + st.pL,
                st.spR, st.epR, st.pR, st.cnt + 1⟩
            else
              ⟨st.lvl, 1, spL1, epL1, st.pL + st.pL + 1, st.spR, st.epR, st.pR, st.cnt⟩ := by
          dsimp only [st1, pL]; unfold wmDecompDivLProg; dsimp only
          rw [clientResult_bind, clientState_read, clientResult_read,
            clientResult_bind, hstRsL, hresRsL, clientResult_bind, hstReL, hresReL, hZ_eq]
          split_ifs
          · rw [clientResult_bind, hresEm1, clientResult_pure]
          · rw [clientResult_pure]
        have hpL_st : s1 =
            if ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 then
              (Memory.spec 0).clientState s
                (emitRangeProg ((q.bBuf, st.cnt),
                  (st.lvl + 1, (spL1, (epL1, st.pL + st.pL + 1)))))
            else s := by
          dsimp only [s1, pL]; unfold wmDecompDivLProg; dsimp only
          rw [clientState_bind, clientState_read, clientResult_read,
            clientState_bind, hstRsL, hresRsL, clientState_bind, hstReL, hresReL, hZ_eq]
          split_ifs
          · rw [clientState_bind, clientState_pure]
          · rw [clientState_pure]
        have hst1_fields : st1.lvl = st.lvl ∧ st1.spR = st.spR ∧ st1.epR = st.epR ∧
            st1.pR = st.pR ∧ st1.cnt = cnt1 := by
          rw [hpL_res]; dsimp only [cnt1]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hs1_fr : s1.frontier = s₀.frontier := by
          rw [hpL_st]; split_ifs
          · exact hfrEm1.trans hsfr
          · exact hsfr
        have hs1_frame :
            ∀ a, ¬(q.bBuf ≤ a ∧ a < q.bBuf + 8 * wm.L) → s1.mem a = s₀.mem a := by
          intro a ha; rw [hpL_st]; split_ifs
          · rw [hframeEm1 a (by omega)]; exact hframe a ha
          · exact hframe a ha
        have hv_s1 : WMValid wm S s1 :=
          hv.of_frame (by omega) fun a h1 h2 => hs1_frame a (by omega)
        obtain ⟨hsRsR1, hvRsR1, hmcRsR1, hstRsR1, hresRsR1⟩ :=
          wmRank1Prog_spec wm S s1 hv_s1 hlvl hspR_n (hs1_fr.symm ▸ hfit_fr) hfit_pow
        obtain ⟨hsReR1, hvReR1, hmcReR1, hstReR1, hresReR1⟩ :=
          wmRank1Prog_spec wm S s1 hv_s1 hlvl hepR_n (hs1_fr.symm ▸ hfit_fr) hfit_pow
        have hZ1_eq : s1.mem (wm.bZ + st.lvl) = wmZeros wm.L S st.lvl := hv_s1.hZ st.lvl hlvl
        have hZ1_addr : wm.bZ + st.lvl < s1.frontier := by
          have := hv_s1.hbDbot; have := hv_s1.hfr; omega
        obtain ⟨_, hvEm2, hmcEm2, hresEm2, hfrEm2, hframeEm2, hreadEm2⟩ :=
          emitRangeProg_spec q.bBuf cnt1 (st.lvl + 1) spR0 epR0 (st.pR + st.pR) s1
            (by rw [hs1_fr]; omega) (hs1_fr.symm ▸ hfit_fr) (hfit_pow.of_le (by omega))
            (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega)) (hfit_pow.of_le (by omega))
        have hsafe : WMDecompStepSafe w (env, st) s := by
          dsimp only [WMDecompStepSafe, env]
          rw [ite_eq_right hdiv_ne]
          dsimp only [WMDecompDivSafe, WMDecompDivLSafe, WMDecompDivRSafe]
          refine ⟨?_, ?_⟩
          · rw [hZ_eq, hresRsL, hresReL]
            exact ⟨by omega, hfit1, hfit_fr.of_le (by omega), hfit_pow.of_le (by omega),
              hsRsL, hsReL, hle_spL, hle_epL, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
              hfit_pow.of_le (le_of_lt hpL2_lt),
              fun _ => ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩⟩
          · rw [hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1, hst1_fields.2.2.2.1,
              hst1_fields.2.2.2.2, hZ1_eq, hresRsR1, hresReR1]
            exact ⟨by omega, hfit1, hfit_fr.of_le (by omega), hfit_pow.of_le (by omega),
              hsRsR1, hsReR1, hle_spR, hle_epR, hfit_fr.of_le (by omega),
              hfit_fr.of_le (by omega), hfit_pow.of_le (le_of_lt hpR2_lt),
              fun _ => ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩⟩
        have hvL : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s pL) := by
          dsimp only [pL]; unfold wmDecompDivLProg; dsimp only
          refine validHistory_read_bind hZ_addr (validHistory_bind_step hvRsL ?_)
          rw [hstRsL]
          refine validHistory_bind_step hvReL ?_
          rw [hstReL, hZ_eq, hresRsL, hresReL]
          exact validHistory_ite
            (fun _ => validHistory_bind_step hvEm1 (validHistory_pure w _ _))
            (fun _ => validHistory_pure w _ _)
        let pR := wmDecompDivRProg ((wm, (q.bBuf, hi)), st1)
        have hvR : (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 pR) := by
          dsimp only [pR]; unfold wmDecompDivRProg; dsimp only
          rw [hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1, hst1_fields.2.2.2.1,
            hst1_fields.2.2.2.2]
          refine validHistory_read_bind hZ1_addr (validHistory_bind_step hvRsR1 ?_)
          rw [hstRsR1]
          refine validHistory_bind_step hvReR1 ?_
          rw [hstReR1, hZ1_eq, hresRsR1, hresReR1]
          exact validHistory_ite
            (fun _ => validHistory_bind_step hvEm2 (validHistory_pure w _ _))
            (fun _ => validHistory_pure w _ _)
        have hvh : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (wmDecompStepProg (env, st))) := by
          unfold wmDecompStepProg; dsimp only [env]; rw [ite_eq_right hdiv_ne]
          unfold wmDecompDivProg; dsimp only
          exact validHistory_bind_step hvL hvR
        have hmcL : memoryCost pL s ≤ 13 := by
          dsimp only [pL]; unfold wmDecompDivLProg; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
            memoryCost_bind', hstRsL, memoryCost_bind', hstReL, hZ_eq, hresRsL, hresReL]
          refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (memoryCost_ite_le (k := 4)
              (by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hmcEm1)
              (by rw [memoryCost_pure]; exact Nat.zero_le 4)) _) _) _) ?_
          omega
        have hmcR : memoryCost pR s1 ≤ 13 := by
          dsimp only [pR]; unfold wmDecompDivRProg; dsimp only
          rw [hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1, hst1_fields.2.2.2.1,
            hst1_fields.2.2.2.2, memoryCost_bind', memoryCost_read, clientState_read,
            clientResult_read, memoryCost_bind', hstRsR1, memoryCost_bind', hstReR1,
            hZ1_eq, hresRsR1, hresReR1]
          refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (memoryCost_ite_le (k := 4)
              (by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hmcEm2)
              (by rw [memoryCost_pure]; exact Nat.zero_le 4)) _) _) _) ?_
          omega
        have hmc : memoryCost (wmDecompStepProg (env, st)) s ≤ 26 := by
          unfold wmDecompStepProg; dsimp only [env]; rw [ite_eq_right hdiv_ne]
          unfold wmDecompDivProg; dsimp only
          rw [memoryCost_bind']
          dsimp only [pL, pR, s1, st1] at hmcL hmcR
          omega
        refine ⟨hsafe, hvh, hmc, ?_⟩
        let s2 := (Memory.spec 0).clientState s1 pR
        let cnt2 := if ((hi >>> (wm.L - 1 - st.lvl)) &&& 1) = 1 then cnt1 + 1 else cnt1
        have hpR_st : s2 =
            if ((hi >>> (wm.L - 1 - st.lvl)) &&& 1) = 1 then
              (Memory.spec 0).clientState s1
                (emitRangeProg ((q.bBuf, cnt1),
                  (st.lvl + 1, (spR0, (epR0, st.pR + st.pR)))))
            else s1 := by
          dsimp only [s2, pR]; unfold wmDecompDivRProg; dsimp only
          rw [hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1, hst1_fields.2.2.2.1,
            hst1_fields.2.2.2.2, clientState_bind, clientState_read, clientResult_read,
            clientState_bind, hstRsR1, hresRsR1, clientState_bind, hstReR1, hresReR1, hZ1_eq]
          split_ifs
          · rw [clientState_bind, clientState_pure]
          · rw [clientState_pure]
        have hst_end : (Memory.spec 0).clientState s (wmDecompStepProg (env, st)) = s2 := by
          unfold wmDecompStepProg; dsimp only [env]; rw [ite_eq_right hdiv_ne]
          unfold wmDecompDivProg; dsimp only; rw [clientState_bind]
        have hres_end : (Memory.spec 0).clientResult s (wmDecompStepProg (env, st)) =
            let bL := (lo >>> (wm.L - 1 - st.lvl)) &&& 1
            let bR := (hi >>> (wm.L - 1 - st.lvl)) &&& 1
            ⟨st.lvl + 1, 1,
              if bL = 0 then st.spL - wmRank1 wm.L S st.lvl st.spL else spL1,
              if bL = 0 then st.epL - wmRank1 wm.L S st.lvl st.epL else epL1,
              if bL = 0 then st.pL + st.pL else st.pL + st.pL + 1,
              if bR = 1 then wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.spR else spR0,
              if bR = 1 then wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.epR else epR0,
              if bR = 1 then st.pR + st.pR + 1 else st.pR + st.pR,
              cnt2⟩ := by
          unfold wmDecompStepProg; dsimp only [env]; rw [ite_eq_right hdiv_ne]
          unfold wmDecompDivProg; dsimp only; rw [clientResult_bind]
          change (Memory.spec 0).clientResult s1 pR = _
          dsimp only [pR]; unfold wmDecompDivRProg; dsimp only
          rw [hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1, hst1_fields.2.2.2.1,
            hst1_fields.2.2.2.2, clientResult_bind, clientState_read, clientResult_read,
            clientResult_bind, hstRsR1, hresRsR1, clientResult_bind, hstReR1, hresReR1, hZ1_eq]
          have hst1_L : st1.spL =
                (if ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 then
                  st.spL - wmRank1 wm.L S st.lvl st.spL else spL1) ∧
              st1.epL =
                (if ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 then
                  st.epL - wmRank1 wm.L S st.lvl st.epL else epL1) ∧
              st1.pL =
                (if ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 then
                  st.pL + st.pL else st.pL + st.pL + 1) := by
            rw [hpL_res]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
          dsimp only [cnt2]
          by_cases hhi : ((hi >>> (wm.L - 1 - st.lvl)) &&& 1) = 1
          · rw [ite_eq_left hhi, ite_eq_left hhi, ite_eq_left hhi, ite_eq_left hhi,
              ite_eq_left hhi, clientResult_bind, hresEm2, clientResult_pure,
              hst1_L.1, hst1_L.2.1, hst1_L.2.2]
          · rw [ite_eq_right hhi, ite_eq_right hhi, ite_eq_right hhi, ite_eq_right hhi,
              ite_eq_right hhi, clientResult_pure, hst1_L.1, hst1_L.2.1, hst1_L.2.2]
        rw [hst_end, hres_end]; dsimp only [Inv]
        have hs2_fr : s2.frontier = s₀.frontier := by
          rw [hpR_st]; split_ifs
          · exact hfrEm2.trans hs1_fr
          · exact hs1_fr
        have hs2_frame :
            ∀ a, ¬(q.bBuf ≤ a ∧ a < q.bBuf + 8 * wm.L) → s2.mem a = s₀.mem a := by
          intro a ha; rw [hpR_st]; split_ifs
          · rw [hframeEm2 a (by omega)]; exact hs1_frame a ha
          · exact hs1_frame a ha
        have hread_old :
            ∀ k < st.cnt, readWMRange s1.mem q.bBuf k = readWMRange s.mem q.bBuf k := by
          intro k hk; rw [hpL_st]; split_ifs
          · unfold readWMRange
            rw [hframeEm1 _ (by omega), hframeEm1 _ (by omega),
              hframeEm1 _ (by omega), hframeEm1 _ (by omega)]
          · rfl
        have hread_s1 :
            ∀ k < cnt1, readWMRange s2.mem q.bBuf k = readWMRange s1.mem q.bBuf k := by
          intro k hk; rw [hpR_st]; split_ifs
          · unfold readWMRange
            rw [hframeEm2 _ (by omega), hframeEm2 _ (by omega),
              hframeEm2 _ (by omega), hframeEm2 _ (by omega)]
          · rfl
        have hmL0_1 := congrArg Prod.fst hmapL0
        have hmL0_2 := congrArg Prod.snd hmapL0
        have hmL1_1 : spL1 = (wmMapRange1 wm.L S st.lvl sp.spL sp.epL).1 := congrArg Prod.fst hmapL1
        have hmL1_2 : epL1 = (wmMapRange1 wm.L S st.lvl sp.spL sp.epL).2 := congrArg Prod.snd hmapL1
        have hmR0_1 : spR0 = (wmMapRange0 wm.L S st.lvl sp.spR sp.epR).1 := congrArg Prod.fst hmapR0
        have hmR0_2 : epR0 = (wmMapRange0 wm.L S st.lvl sp.spR sp.epR).2 := congrArg Prod.snd hmapR0
        have hmR1_1 := congrArg Prod.fst hmapR1
        have hmR1_2 := congrArg Prod.snd hmapR1
        cases h1 : wmBit wm.L st.lvl lo <;> cases h2 : wmBit wm.L st.lvl hi
        · have h1n : ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 := by rw [hbL_eq, h1]; rfl
          have h2n : ((hi >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 := by rw [hbR_eq, h2]; rfl
          rw [hsp_next, wmDecompStep_diverged _ _ _ _ _ _ hdiv_b]; dsimp only
          simp only [h1, h2, h1n, h2n, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_ne_one]
          refine ⟨by omega, hs2_fr, hs2_frame, rfl, hmL0_1, hmL0_2, by omega, hmR0_1, hmR0_2,
            by omega, by dsimp only [cnt2, cnt1]; simp [h1n, h2n, hcnt], fun k hk => ?_⟩
          simp only [List.reverse_cons]
          by_cases hk_old : k < st.cnt
          · have hk_c1 : k < cnt1 := by dsimp only [cnt1]; simp [h1n]; omega
            rw [hread_s1 k hk_c1, hread_old k hk_old, hbuf k (by omega),
              List.getElem_append_left (by rw [List.length_reverse]; omega)]
          · have hk_eq : k = st.cnt := by simp [List.length_cons] at hk; omega
            subst hk_eq
            have hlt_c1 : st.cnt < cnt1 := by dsimp only [cnt1]; simp [h1n]
            rw [hread_s1 st.cnt hlt_c1, hpL_st, ite_eq_left h1n, hreadEm1,
              List.getElem_append_right (by rw [List.length_reverse]; omega)]
            simp only [List.length_reverse, hcnt, Nat.sub_self, List.getElem_cons_zero]
            ext <;> dsimp only <;> first | exact hmL1_1 | exact hmL1_2 | omega
        · have h1n : ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 := by rw [hbL_eq, h1]; rfl
          have h2n : ((hi >>> (wm.L - 1 - st.lvl)) &&& 1) = 1 := by rw [hbR_eq, h2]; rfl
          rw [hsp_next, wmDecompStep_diverged _ _ _ _ _ _ hdiv_b]; dsimp only
          simp only [h1, h2, h1n, h2n, Bool.not_false, ↓reduceIte]
          refine ⟨by omega, hs2_fr, hs2_frame, rfl, hmL0_1, hmL0_2, by omega, hmR1_1, hmR1_2,
            by omega, by dsimp only [cnt2, cnt1]; simp [h1n, h2n, hcnt], fun k hk => ?_⟩
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          by_cases hk_old : k < st.cnt
          · have hk_c1 : k < cnt1 := by dsimp only [cnt1]; simp [h1n]; omega
            rw [hread_s1 k hk_c1, hread_old k hk_old, hbuf k (by omega),
              List.getElem_append_left (by rw [List.length_reverse]; omega)]
          · by_cases hk_eq0 : k = st.cnt
            · subst hk_eq0
              have hlt_c1 : st.cnt < cnt1 := by dsimp only [cnt1]; simp [h1n]
              rw [hread_s1 st.cnt hlt_c1, hpL_st, ite_eq_left h1n, hreadEm1,
                List.getElem_append_right (by rw [List.length_reverse]; omega)]
              simp only [List.length_reverse, hcnt, Nat.sub_self, List.getElem_cons_zero]
              ext <;> dsimp only <;> first | exact hmL1_1 | exact hmL1_2 | omega
            · have hk_eq1 : k = st.cnt + 1 := by simp [List.length_cons] at hk; omega
              subst hk_eq1
              have hcnt1_eq : cnt1 = st.cnt + 1 := by dsimp only [cnt1]; simp [h1n]
              have hre : readWMRange ((Memory.spec 0).clientState s1
                  (emitRangeProg ((q.bBuf, cnt1),
                    (st.lvl + 1, (spR0, (epR0, st.pR + st.pR)))))).mem q.bBuf (st.cnt + 1) =
                  ⟨st.lvl + 1, spR0, epR0, st.pR + st.pR⟩ := by
                rw [← hcnt1_eq]; exact hreadEm2
              rw [hpR_st, ite_eq_left h2n, hre,
                List.getElem_append_right (by rw [List.length_reverse]; omega)]
              simp only [List.length_reverse, hcnt, Nat.add_sub_cancel_left,
                List.getElem_cons_succ, List.getElem_cons_zero]
              ext <;> dsimp only <;> first | exact hmR0_1 | exact hmR0_2 | omega
        · have h1n : ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 1 := by rw [hbL_eq, h1]; rfl
          have h2n : ((hi >>> (wm.L - 1 - st.lvl)) &&& 1) = 0 := by rw [hbR_eq, h2]; rfl
          rw [hsp_next, wmDecompStep_diverged _ _ _ _ _ _ hdiv_b]; dsimp only
          simp only [h1, h2, h1n, h2n, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_ne_one, Nat.one_ne_zero]
          refine ⟨by omega, hs2_fr, hs2_frame, rfl, hmL1_1, hmL1_2, by omega, hmR0_1, hmR0_2,
            by omega, by dsimp only [cnt2, cnt1]; simp [h1n, h2n, hcnt], fun k hk => ?_⟩
          have hk_old : k < st.cnt := by omega
          have hk_c1 : k < cnt1 := by dsimp only [cnt1]; simp [h1n]; omega
          rw [hread_s1 k hk_c1, hread_old k hk_old, hbuf k hk]
        · have h1n : ((lo >>> (wm.L - 1 - st.lvl)) &&& 1) = 1 := by rw [hbL_eq, h1]; rfl
          have h2n : ((hi >>> (wm.L - 1 - st.lvl)) &&& 1) = 1 := by rw [hbR_eq, h2]; rfl
          rw [hsp_next, wmDecompStep_diverged _ _ _ _ _ _ hdiv_b]; dsimp only
          simp only [h1, h2, h1n, h2n, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Nat.one_ne_zero]
          refine ⟨by omega, hs2_fr, hs2_frame, rfl, hmL1_1, hmL1_2, by omega, hmR1_1, hmR1_2,
            by omega, by dsimp only [cnt2, cnt1]; simp [h1n, h2n, hcnt], fun k hk => ?_⟩
          simp only [List.reverse_cons]
          by_cases hk_old : k < st.cnt
          · have hk_c1 : k < cnt1 := by dsimp only [cnt1]; simp [h1n]; omega
            rw [hread_s1 k hk_c1, hread_old k hk_old, hbuf k (by omega),
              List.getElem_append_left (by rw [List.length_reverse]; omega)]
          · have hk_eq : k = st.cnt := by simp [List.length_cons] at hk; omega
            subst hk_eq
            have hcnt1_eq : cnt1 = st.cnt := by dsimp only [cnt1]; simp [h1n]
            have hre : readWMRange ((Memory.spec 0).clientState s1
                (emitRangeProg ((q.bBuf, cnt1),
                  (st.lvl + 1, (spR0, (epR0, st.pR + st.pR)))))).mem q.bBuf st.cnt =
                ⟨st.lvl + 1, spR0, epR0, st.pR + st.pR⟩ := by
              rw [← hcnt1_eq]; exact hreadEm2
            rw [hpR_st, ite_eq_left h2n, hre,
              List.getElem_append_right (by rw [List.length_reverse]; omega)]
            simp only [List.length_reverse, hcnt, Nat.sub_self, List.getElem_cons_zero]
            ext <;> dsimp only <;> first | exact hmR0_1 | exact hmR0_2 | omega
    have hinit : Inv wm.L initR s₀ := by
      refine ⟨Nat.zero_add _, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ h => by simp [initP, initR] at h⟩
    have hs_it := iterationSafe_of_stepInv wmDecompStepProg WMDecompStepSafe w env Inv
      (fun rem st s hI => let h := hstep rem st s hI; ⟨h.1, h.2.2.2⟩) hinit
    have hv_it := validHistory_iterate_wm wmDecompStepProg w env Inv
      (fun rem st s hI => let h := hstep rem st s hI; ⟨h.2.1, h.2.2.2⟩) wm.L initR s₀ hinit
    have hmc_it : ∀ rem st s, Inv rem st s →
        memoryCost (iterate wmDecompStepProg env rem st) s ≤ 26 * rem := by
      intro rem; induction rem with
      | zero => intro _ _ _; simp [iterate]
      | succ rem ih =>
        intro st s hI; obtain ⟨_, _, hmc1, hI'⟩ := hstep rem st s hI
        change memoryCost (wmDecompStepProg (env, st) >>= iterate wmDecompStepProg env rem) s ≤ _
        rw [memoryCost_bind']; have h2 := ih _ _ hI'; omega
    obtain ⟨hsumF, hfrF, hframeF, hdivF, hspLF, hepLF, hpLF,
        hspRF, hepRF, hpRF, hcntF, hbufF⟩ :=
      iterate_invariant_of wmDecompStepProg env Inv
        (fun rem st s hI => (hstep rem st s hI).2.2.2) hinit
    set fin := (Memory.spec 0).clientResult s₀ (iterate wmDecompStepProg env wm.L initR)
    set sF := (Memory.spec 0).clientState s₀ (iterate wmDecompStepProg env wm.L initR)
    have hlvlF : fin.lvl = wm.L := by omega
    rw [hlvlF] at hdivF hspLF hepLF hpLF hspRF hepRF hpRF hcntF hbufF
    set spF := (List.range wm.L).foldl (fun st l => wmDecompStep wm.L S lo hi l st) initP
    obtain ⟨hspL_le, hepL_le, hspR_le, hepR_le, hpL_lt, hpR_lt, hndF, hdvF⟩ :=
      hbounds wm.L le_rfl
    change spF.spL ≤ spF.epL at hspL_le
    change spF.epL ≤ S.length at hepL_le
    change spF.spR ≤ spF.epR at hspR_le
    change spF.epR ≤ S.length at hepR_le
    change spF.pL < 2 ^ wm.L at hpL_lt
    change spF.pR < 2 ^ wm.L at hpR_lt
    change (!spF.diverged) = true → spF.spL = spF.spR ∧ spF.epL = spF.epR ∧ spF.pL = spF.pR ∧
      spF.emitted = [] at hndF
    change spF.diverged = true → 1 ≤ wm.L ∧ spF.emitted.length ≤ 2 * (wm.L - 1) at hdvF
    rw [hv.hn_eq] at hepL_le hepR_le
    have hfr_n : wm.n ≤ s₀.frontier := by have := hv.hfr; omega
    have hcntF_le : fin.cnt ≤ 2 * wm.L - 2 := by
      cases hdb : spF.diverged
      · obtain ⟨_, _, _, hem⟩ := hndF (by rw [hdb]; rfl)
        rw [hcntF, hem]; simp
      · obtain ⟨_, hlen⟩ := hdvF hdb
        omega
    obtain ⟨_, hvEL, hmcEL, hresEL, hfrEL, hframeEL, hreadEL⟩ :=
      emitRangeProg_spec q.bBuf fin.cnt wm.L fin.spL fin.epL fin.pL sF
        (by rw [hfrF]; omega) (hfrF.symm ▸ hfit_fr) (hfit_pow.of_le (by omega))
        (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega)) (hfit_pow.of_le (by omega))
    set sL := (Memory.spec 0).clientState sF
      (emitRangeProg ((q.bBuf, fin.cnt), (wm.L, (fin.spL, (fin.epL, fin.pL)))))
    obtain ⟨_, hvER, hmcER, hresER, hfrER, hframeER, hreadER⟩ :=
      emitRangeProg_spec q.bBuf (fin.cnt + 1) wm.L fin.spR fin.epR fin.pR sL
        (by rw [hfrEL, hfrF]; omega) (by rw [hfrEL, hfrF]; exact hfit_fr)
        (hfit_pow.of_le (by omega)) (hfit_fr.of_le (by omega))
        (hfit_fr.of_le (by omega)) (hfit_pow.of_le (by omega))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [WMDecompSafe, WMDecompNonEmptySafe]
      refine ⟨hfit0, fun _ => ⟨by omega, hfit0, hs_it, ?_, ?_, ?_⟩⟩
      · change Fits w (q.bBuf + 4 * fin.cnt + 3); exact hfit_fr.of_le (by omega)
      · change Fits w (fin.cnt + 1); exact hfit_fr.of_le (by omega)
      · intro _
        exact ⟨by change Fits w (q.bBuf + 4 * (fin.cnt + 1) + 3); exact hfit_fr.of_le (by omega),
          by change Fits w (fin.cnt + 2); exact hfit_fr.of_le (by omega)⟩
    · unfold wmDecompProg; dsimp only; rw [ite_eq_right hy]
      unfold wmDecompNonEmptyProg; dsimp only
      refine validHistory_bind_step hv_it (validHistory_bind_step hvEL ?_)
      rw [hresEL]
      exact validHistory_ite (fun _ => validHistory_pure w _ _) (fun _ => hvER)
    · unfold wmDecompProg; dsimp only; rw [ite_eq_right hy]
      unfold wmDecompNonEmptyProg; dsimp only
      rw [memoryCost_bind', memoryCost_bind', hresEL]
      have h1 := hmc_it wm.L initR s₀ hinit
      have h2 : memoryCost
          (if fin.diverged = 0 then pure (fin.cnt + 1)
           else emitRangeProg ((q.bBuf, fin.cnt + 1),
             (wm.L, (fin.spR, (fin.epR, fin.pR))))) sL ≤ 4 :=
        memoryCost_ite_le (by rw [memoryCost_pure]; decide) hmcER
      change memoryCost (iterate wmDecompStepProg env wm.L initR) s₀ +
        (memoryCost (emitRangeProg ((q.bBuf, fin.cnt), (wm.L, (fin.spL, (fin.epL, fin.pL))))) sF +
          memoryCost (if fin.diverged = 0 then pure (fin.cnt + 1)
            else emitRangeProg ((q.bBuf, fin.cnt + 1),
              (wm.L, (fin.spR, (fin.epR, fin.pR))))) sL) ≤
        26 * wm.L + 8
      omega
    · unfold wmDecompProg; dsimp only; rw [ite_eq_right hy]
      unfold wmDecompNonEmptyProg; dsimp only
      rw [clientState_bind, clientState_bind, hresEL]
      split_ifs
      · rw [clientState_pure, hfrEL, hfrF]
      · rw [hfrER, hfrEL, hfrF]
    · intro a ha
      unfold wmDecompProg; dsimp only; rw [ite_eq_right hy]
      unfold wmDecompNonEmptyProg; dsimp only
      rw [clientState_bind, clientState_bind, hresEL]
      split_ifs
      · rw [clientState_pure, hframeEL a (by omega), hframeF a ha]
      · rw [hframeER a (by omega), hframeEL a (by omega), hframeF a ha]
    · unfold wmDecompProg; dsimp only; rw [ite_eq_right hy]
      unfold wmDecompNonEmptyProg; dsimp only
      rw [clientResult_bind, clientResult_bind, hresEL]
      split_ifs
      · rw [clientResult_pure]; omega
      · rw [hresER]; omega
    · intro r
      unfold wmDecompProg; dsimp only
      rw [ite_eq_right hy, wmRangeDecomp_of_lt _ _ _ _ _ _ (by omega : q.y1 < q.y2)]
      unfold wmDecompNonEmptyProg; dsimp only
      rw [clientResult_bind, clientResult_bind, clientState_bind, clientState_bind, hresEL]
      have hread_L_old : ∀ k < fin.cnt,
          readWMRange sL.mem q.bBuf k = readWMRange sF.mem q.bBuf k := fun k hk => by
        unfold readWMRange
        rw [hframeEL _ (by omega), hframeEL _ (by omega),
          hframeEL _ (by omega), hframeEL _ (by omega)]
      cases hdb : spF.diverged
      · have hdiv0 : fin.diverged = 0 := by rw [hdivF, hdb]; rfl
        rw [ite_eq_left hdiv0, clientResult_pure, clientState_pure]
        simp only [Bool.not_false, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (rfl | hr)
          · refine ⟨fin.cnt, by omega, ?_⟩
            rw [hreadEL, hspLF, hepLF, hpLF]
          · have hr' : r ∈ spF.emitted.reverse := List.mem_reverse.mpr hr
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr'
            have hk_em : k < spF.emitted.length := by simpa using hk
            exact ⟨k, by omega, by rw [hread_L_old k (by omega), hbufF k hk_em]⟩
        · rintro ⟨k, hk, rfl⟩
          by_cases hkeq : k = fin.cnt
          · subst hkeq; left; rw [hreadEL, hspLF, hepLF, hpLF]
          · right
            have hk_em : k < spF.emitted.length := by omega
            rw [hread_L_old k (by omega), hbufF k hk_em]
            exact List.mem_reverse.mp (List.getElem_mem _)
      · have hdiv1 : fin.diverged ≠ 0 := by rw [hdivF, hdb]; decide
        rw [ite_eq_right hdiv1, hresER]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        set sR := (Memory.spec 0).clientState sL
          (emitRangeProg ((q.bBuf, fin.cnt + 1), (wm.L, (fin.spR, (fin.epR, fin.pR)))))
        have hread_R_old : ∀ k < fin.cnt + 1,
            readWMRange sR.mem q.bBuf k = readWMRange sL.mem q.bBuf k := fun k hk => by
          unfold readWMRange
          rw [hframeER _ (by omega), hframeER _ (by omega),
            hframeER _ (by omega), hframeER _ (by omega)]
        constructor
        · rintro (rfl | rfl | hr)
          · refine ⟨fin.cnt, by omega, ?_⟩
            rw [hread_R_old fin.cnt (by omega), hreadEL, hspLF, hepLF, hpLF]
          · refine ⟨fin.cnt + 1, by omega, ?_⟩
            rw [hreadER, hspRF, hepRF, hpRF]
          · have hr' : r ∈ spF.emitted.reverse := List.mem_reverse.mpr hr
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr'
            have hk_em : k < spF.emitted.length := by simpa using hk
            exact ⟨k, by omega, by
              rw [hread_R_old k (by omega), hread_L_old k (by omega), hbufF k hk_em]⟩
        · rintro ⟨k, hk, rfl⟩
          by_cases hk1 : k = fin.cnt + 1
          · subst hk1; right; left; rw [hreadER, hspRF, hepRF, hpRF]
          · by_cases hk0 : k = fin.cnt
            · subst hk0; left; rw [hread_R_old fin.cnt (by omega), hreadEL, hspLF, hepLF, hpLF]
            · right; right
              have hk_em : k < spF.emitted.length := by omega
              rw [hread_R_old k (by omega), hread_L_old k (by omega), hbufF k hk_em]
              exact List.mem_reverse.mp (List.getElem_mem _)

end Papers.arxiv_2403_09893
