module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.FourRussiansRMQ
public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Bender–Farach-Colton `O(1)` Pairwise LCA Query Word-RAM Programs

Memory-client programs (`Memory.Prog`), `Realizes .exact` compilation certificates, and semantic
operational specifications for `O(1)` Four-Russians ±1-RMQ range queries (`rmqRangeProg`) and
`O(1)` pairwise LCA queries (`lcaQueryProg`) on a Bender–Farach-Colton preprocessed tree
(`main.tex:392–399`).

## Main definitions

* `Papers.arxiv_2411_11049.BfcInternal.rmqRangeProg`: `O(1)` Four-Russians RMQ range-query
  program and its safety predicate `RmqRangeSafe`.
* `Papers.arxiv_2411_11049.BfcInternal.lcaQueryProg`: `O(1)` pairwise LCA query program and its
  safety predicate `LcaQuerySafe`.

## Main results

* `Papers.arxiv_2411_11049.BfcInternal.rmqRangeProg_realizes`: exact Word-RAM realization.
* `Papers.arxiv_2411_11049.BfcInternal.lcaQueryProg_realizes`: exact Word-RAM realization.
-/

namespace Papers.arxiv_2411_11049.BfcInternal

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec

public section

private lemma memoryCost_bind_eq {α β : Type} (p : Memory.Prog α) (f : α → Memory.Prog β)
    (s : Memory.State) :
    memoryCost (p >>= f) s = memoryCost p s +
      memoryCost (f ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p) :=
  memoryCost_bind p f s

private lemma clientState_bind_read {β : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog β) :
    (Memory.spec 0).clientState s (Memory.read addr >>= f) =
      (Memory.spec 0).clientState s (f (s.mem addr)) := by
  rw [clientState_bind (D := Memory.spec 0), clientState_read, clientResult_read]

private lemma clientResult_bind_read {β : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog β) :
    (Memory.spec 0).clientResult s (Memory.read addr >>= f) =
      (Memory.spec 0).clientResult s (f (s.mem addr)) := by
  rw [clientResult_bind (D := Memory.spec 0), clientState_read, clientResult_read]

private lemma validHistory_read_bind {β : Type} {w : ℕ} {s : Memory.State} {addr : ℕ}
    {f : ℕ → Memory.Prog β} (hfr : addr < s.frontier)
    (hf : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (f (s.mem addr)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.read addr >>= f)) := by
  rw [clientHistory_bind, validHistory_append]; refine ⟨⟨hfr, trivial⟩, ?_⟩
  rw [clientState_read, clientResult_read]; exact hf

private lemma memCost_read_bind {β : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog β) :
    memoryCost (Memory.read addr >>= f) s = 1 + memoryCost (f (s.mem addr)) s := by
  rw [memoryCost_bind_eq, memoryCost_read, clientResult_read, clientState_read]

private lemma memoryCost_read_bind_le {β : Type} {addr k : ℕ} {f : ℕ → Memory.Prog β}
    {s : Memory.State} (h : ∀ v s', memoryCost (f v) s' ≤ k) :
    memoryCost (Memory.read addr >>= f) s ≤ k + 1 := by
  rw [memCost_read_bind]; have := h (s.mem addr) s; omega

private lemma memoryCost_ite_le {α : Type} {P : Prop} [Decidable P] {p q : Memory.Prog α}
    {s : Memory.State} {k : ℕ} (hp : memoryCost p s ≤ k) (hq : memoryCost q s ≤ k) :
    memoryCost (if P then p else q) s ≤ k := by split_ifs <;> assumption

/-! ### `O(1)` Four-Russians RMQ Range Query -/

/-- Arguments for `O(1)` Four-Russians ±1-RMQ range queries on `[l, r]`. -/
structure RmqRangeArgs where
  /-- Micro-block size `b = max 1 (⌊log₂ E⌋ / 2)`. -/
  b : ℕ
  /-- Number of macro-blocks `B = ⌈E / b⌉`. -/
  B : ℕ
  /-- Square of micro-block size `b * b`. -/
  bSq : ℕ
  /-- Base address of the macro-block sparse table. -/
  bSparse : ℕ
  /-- Base address of the micro-block lookup table. -/
  bMicro : ℕ
  /-- Base address of the Euler-tour vertex array. -/
  bEuler : ℕ
  /-- Base address of the Euler-tour depth array. -/
  bEdepth : ℕ
  /-- Base address of the floor-log table. -/
  bLg : ℕ
  /-- Base address of the per-block ±1 bitmask array. -/
  bMask : ℕ
  /-- Left Euler-tour endpoint `l`. -/
  l : ℕ
  /-- Right Euler-tour endpoint `r ≥ l`. -/
  r : ℕ

/-- Word-RAM encoding of `RmqRangeArgs`. -/
word_enc_structure encRmqRangeArgs : RmqRangeArgs where
  b : wordWords, B : wordWords, bSq : wordWords, bSparse : wordWords, bMicro : wordWords,
  bEuler : wordWords, bEdepth : wordWords, bLg : wordWords, bMask : wordWords,
  l : wordWords, r : wordWords

private local instance instWordEncodingRmqRangeArgs : WordEncoding RmqRangeArgs :=
  ⟨11, encRmqRangeArgs⟩

/-- `O(1)` Four-Russians ±1-RMQ range query returning the Euler-tour vertex at the minimum-depth
position in `[a.l, a.r]`. -/
@[expose] def rmqRangeProg (a : RmqRangeArgs) : Memory.Prog ℕ := do
  let bl := a.l / a.b
  let br := a.r / a.b
  let il := a.l % a.b
  let ir := a.r % a.b
  if bl = br then
    let m ← Memory.read (a.bMask + bl)
    let off ← Memory.read (a.bMicro + m * a.bSq + il * a.b + ir)
    Memory.read (a.bEuler + (bl * a.b + off))
  else
    let mL ← Memory.read (a.bMask + bl)
    let offL ← Memory.read (a.bMicro + mL * a.bSq + il * a.b + (a.b - 1))
    let candL := bl * a.b + offL
    let mR ← Memory.read (a.bMask + br)
    let offR ← Memory.read (a.bMicro + mR * a.bSq + ir)
    let candR := br * a.b + offR
    let dL ← Memory.read (a.bEdepth + candL)
    let dR ← Memory.read (a.bEdepth + candR)
    let best := if dL ≤ dR then candL else candR
    let bestD := if dL ≤ dR then dL else dR
    if bl + 1 < br then
      let len := br - bl - 1
      let k ← Memory.read (a.bLg + len)
      let pow := 1 <<< k
      let row := a.bSparse + k * a.B
      let cand1 ← Memory.read (row + (bl + 1))
      let cand2 ← Memory.read (row + (br - pow))
      let d1 ← Memory.read (a.bEdepth + cand1)
      let d2 ← Memory.read (a.bEdepth + cand2)
      let mid := if d1 ≤ d2 then cand1 else cand2
      let midD := if d1 ≤ d2 then d1 else d2
      let ansIdx := if bestD ≤ midD then best else mid
      Memory.read (a.bEuler + ansIdx)
    else
      Memory.read (a.bEuler + best)

/-- Word-width safety predicate for `rmqRangeProg`. -/
abbrev RmqRangeSafe (w : ℕ) (a : RmqRangeArgs) (s : Memory.State) : Prop :=
  let bl := a.l / a.b
  let br := a.r / a.b
  let il := a.l % a.b
  let ir := a.r % a.b
  let mL := s.mem (a.bMask + bl)
  let mR := s.mem (a.bMask + br)
  let offSame := s.mem (a.bMicro + mL * a.bSq + il * a.b + ir)
  let offL := s.mem (a.bMicro + mL * a.bSq + il * a.b + (a.b - 1))
  let offR := s.mem (a.bMicro + mR * a.bSq + ir)
  let candL := bl * a.b + offL
  let candR := br * a.b + offR
  let len := br - bl - 1
  let k := s.mem (a.bLg + len)
  let pow := 1 <<< k
  let row := a.bSparse + k * a.B
  let cand1 := s.mem (row + (bl + 1))
  let cand2 := s.mem (row + (br - pow))
  1 ≤ a.b ∧ Fits w 1 ∧ Fits w a.b ∧ Fits w a.l ∧ Fits w a.r ∧ Fits w (bl + 1) ∧
    Fits w (a.bMask + bl) ∧ Fits w (a.bMask + br) ∧
    (bl = br →
      Fits w (a.bMicro + mL * a.bSq + il * a.b + ir) ∧
      Fits w (a.bEuler + (bl * a.b + offSame))) ∧
    (bl ≠ br →
      Fits w (a.bMicro + mL * a.bSq + il * a.b + (a.b - 1)) ∧
      Fits w (a.bMicro + mR * a.bSq + ir) ∧
      Fits w (a.bEdepth + candL) ∧ Fits w (a.bEdepth + candR) ∧
      Fits w (a.bEuler + candL) ∧ Fits w (a.bEuler + candR)) ∧
    (bl + 1 < br →
      pow ≤ br ∧ Fits w (a.bLg + len) ∧ Fits w pow ∧
      Fits w (row + (bl + 1)) ∧ Fits w (row + (br - pow)) ∧
      Fits w (a.bEdepth + cand1) ∧ Fits w (a.bEdepth + cand2) ∧
      Fits w (a.bEuler + cand1) ∧ Fits w (a.bEuler + cand2))

theorem rmqRangeProg_cost_le (ra : RmqRangeArgs) (s : Memory.State) :
    memoryCost (rmqRangeProg ra) s ≤ 12 := by
  dsimp only [rmqRangeProg]
  exact memoryCost_ite_le (k := 12)
    (memoryCost_read_bind_le (k := 11) fun _ _ ↦ memoryCost_read_bind_le (k := 10) fun _ _ ↦ by
      rw [memoryCost_read]; omega)
    (memoryCost_read_bind_le (k := 11) fun _ _ ↦ memoryCost_read_bind_le (k := 10) fun _ _ ↦
      memoryCost_read_bind_le (k := 9) fun _ _ ↦ memoryCost_read_bind_le (k := 8) fun _ _ ↦
        memoryCost_read_bind_le (k := 7) fun _ _ ↦ memoryCost_read_bind_le (k := 6) fun _ _ ↦
          memoryCost_ite_le (k := 6)
            (memoryCost_read_bind_le (k := 5) fun _ _ ↦ memoryCost_read_bind_le (k := 4) fun _ _ ↦
              memoryCost_read_bind_le (k := 3) fun _ _ ↦ memoryCost_read_bind_le (k := 2) fun _ _ ↦
                memoryCost_read_bind_le (k := 1) fun _ _ ↦ by rw [memoryCost_read])
            (by rw [memoryCost_read]; omega))

theorem rmqRangeSafe_mk {w : ℕ} {a : RmqRangeArgs} {s : Memory.State}
    {mL mR k : ℕ} (hmL : s.mem (a.bMask + a.l / a.b) = mL)
    (hmR : s.mem (a.bMask + a.r / a.b) = mR)
    (hk : a.l / a.b + 1 < a.r / a.b → s.mem (a.bLg + (a.r / a.b - a.l / a.b - 1)) = k)
    (hb : 1 ≤ a.b) (h1 : Fits w 1) (hwb : Fits w a.b) (hwl : Fits w a.l) (hwr : Fits w a.r)
    (hbl1 : Fits w (a.l / a.b + 1)) (hfmL : Fits w (a.bMask + a.l / a.b))
    (hfmR : Fits w (a.bMask + a.r / a.b))
    (hsame : a.l / a.b = a.r / a.b →
      Fits w (a.bMicro + mL * a.bSq + (a.l % a.b) * a.b + a.r % a.b) ∧
      Fits w (a.bEuler + (a.l / a.b * a.b +
        s.mem (a.bMicro + mL * a.bSq + (a.l % a.b) * a.b + a.r % a.b))))
    (hdiff : a.l / a.b ≠ a.r / a.b →
      let offL := s.mem (a.bMicro + mL * a.bSq + (a.l % a.b) * a.b + (a.b - 1))
      let offR := s.mem (a.bMicro + mR * a.bSq + a.r % a.b)
      Fits w (a.bMicro + mL * a.bSq + (a.l % a.b) * a.b + (a.b - 1)) ∧
      Fits w (a.bMicro + mR * a.bSq + a.r % a.b) ∧
      Fits w (a.bEdepth + (a.l / a.b * a.b + offL)) ∧
      Fits w (a.bEdepth + (a.r / a.b * a.b + offR)) ∧
      Fits w (a.bEuler + (a.l / a.b * a.b + offL)) ∧
      Fits w (a.bEuler + (a.r / a.b * a.b + offR)))
    (hmid : a.l / a.b + 1 < a.r / a.b →
      let pow := 1 <<< k
      let row := a.bSparse + k * a.B
      let cand1 := s.mem (row + (a.l / a.b + 1))
      let cand2 := s.mem (row + (a.r / a.b - pow))
      pow ≤ a.r / a.b ∧ Fits w (a.bLg + (a.r / a.b - a.l / a.b - 1)) ∧ Fits w pow ∧
      Fits w (row + (a.l / a.b + 1)) ∧ Fits w (row + (a.r / a.b - pow)) ∧
      Fits w (a.bEdepth + cand1) ∧ Fits w (a.bEdepth + cand2) ∧
      Fits w (a.bEuler + cand1) ∧ Fits w (a.bEuler + cand2)) :
    RmqRangeSafe w a s := by
  dsimp only [RmqRangeSafe]; rw [hmL, hmR]
  refine ⟨hb, h1, hwb, hwl, hwr, hbl1, hfmL, hfmR, hsame, hdiff, fun hlt ↦ ?_⟩
  rw [hk hlt]; exact hmid hlt

theorem rmqRangeProg_same_exec {w : ℕ} {a : RmqRangeArgs} {s : Memory.State} {m off : ℕ}
    (hsame : a.l / a.b = a.r / a.b) (hm : s.mem (a.bMask + a.l / a.b) = m)
    (hoff : s.mem (a.bMicro + m * a.bSq + (a.l % a.b) * a.b + a.r % a.b) = off)
    (hfr1 : a.bMask + a.l / a.b < s.frontier)
    (hfr2 : a.bMicro + m * a.bSq + (a.l % a.b) * a.b + a.r % a.b < s.frontier)
    (hfr3 : a.bEuler + (a.l / a.b * a.b + off) < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (rmqRangeProg a)) ∧
    (Memory.spec 0).clientState s (rmqRangeProg a) = s ∧
    (Memory.spec 0).clientResult s (rmqRangeProg a) =
      s.mem (a.bEuler + (a.l / a.b * a.b + off)) := by
  dsimp only [rmqRangeProg]; rw [ite_eq_left_iff.mpr fun h ↦ (h hsame).elim]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hfr1 ?_; rw [hm]
    refine validHistory_read_bind hfr2 ?_; rw [hoff]
    exact validHistory_read hfr3
  · rw [clientState_bind_read, clientState_bind_read, clientState_read]
  · rw [clientResult_bind_read, hm, clientResult_bind_read, hoff, clientResult_read]

theorem rmqRangeProg_adj_exec {w : ℕ} {a : RmqRangeArgs} {s : Memory.State}
    {mL offL mR offR dL dR : ℕ}
    (hne : a.l / a.b ≠ a.r / a.b) (hnotmid : ¬ a.l / a.b + 1 < a.r / a.b)
    (hmL : s.mem (a.bMask + a.l / a.b) = mL)
    (hoffL : s.mem (a.bMicro + mL * a.bSq + (a.l % a.b) * a.b + (a.b - 1)) = offL)
    (hmR : s.mem (a.bMask + a.r / a.b) = mR)
    (hoffR : s.mem (a.bMicro + mR * a.bSq + a.r % a.b) = offR)
    (hdL : s.mem (a.bEdepth + (a.l / a.b * a.b + offL)) = dL)
    (hdR : s.mem (a.bEdepth + (a.r / a.b * a.b + offR)) = dR)
    (hfr1 : a.bMask + a.l / a.b < s.frontier)
    (hfr2 : a.bMicro + mL * a.bSq + (a.l % a.b) * a.b + (a.b - 1) < s.frontier)
    (hfr3 : a.bMask + a.r / a.b < s.frontier)
    (hfr4 : a.bMicro + mR * a.bSq + a.r % a.b < s.frontier)
    (hfr5 : a.bEdepth + (a.l / a.b * a.b + offL) < s.frontier)
    (hfr6 : a.bEdepth + (a.r / a.b * a.b + offR) < s.frontier)
    (hfr7 : a.bEuler + (if dL ≤ dR then a.l / a.b * a.b + offL else a.r / a.b * a.b + offR) <
      s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (rmqRangeProg a)) ∧
    (Memory.spec 0).clientState s (rmqRangeProg a) = s ∧
    (Memory.spec 0).clientResult s (rmqRangeProg a) =
      s.mem (a.bEuler + (if dL ≤ dR then a.l / a.b * a.b + offL else a.r / a.b * a.b + offR)) := by
  dsimp only [rmqRangeProg]; simp only [hne, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hfr1 ?_; rw [hmL]
    refine validHistory_read_bind hfr2 ?_; rw [hoffL]
    refine validHistory_read_bind hfr3 ?_; rw [hmR]
    refine validHistory_read_bind hfr4 ?_; rw [hoffR]
    refine validHistory_read_bind hfr5 ?_; rw [hdL]
    refine validHistory_read_bind hfr6 ?_; rw [hdR]; simp only [hnotmid, ↓reduceIte]
    exact validHistory_read hfr7
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, clientState_bind_read, clientState_bind_read]
    simp only [hnotmid, ↓reduceIte]; rw [clientState_read]
  · rw [clientResult_bind_read, hmL, clientResult_bind_read, hoffL, clientResult_bind_read, hmR,
      clientResult_bind_read, hoffR, clientResult_bind_read, hdL, clientResult_bind_read, hdR]
    simp only [hnotmid, ↓reduceIte]; rw [clientResult_read]

theorem rmqRangeProg_mid_exec {w : ℕ} {a : RmqRangeArgs} {s : Memory.State}
    {mL offL mR offR dL dR k cand1 cand2 d1 d2 : ℕ}
    (hne : a.l / a.b ≠ a.r / a.b) (hmid : a.l / a.b + 1 < a.r / a.b)
    (hmL : s.mem (a.bMask + a.l / a.b) = mL)
    (hoffL : s.mem (a.bMicro + mL * a.bSq + (a.l % a.b) * a.b + (a.b - 1)) = offL)
    (hmR : s.mem (a.bMask + a.r / a.b) = mR)
    (hoffR : s.mem (a.bMicro + mR * a.bSq + a.r % a.b) = offR)
    (hdL : s.mem (a.bEdepth + (a.l / a.b * a.b + offL)) = dL)
    (hdR : s.mem (a.bEdepth + (a.r / a.b * a.b + offR)) = dR)
    (hk : s.mem (a.bLg + (a.r / a.b - a.l / a.b - 1)) = k)
    (hc1 : s.mem (a.bSparse + k * a.B + (a.l / a.b + 1)) = cand1)
    (hc2 : s.mem (a.bSparse + k * a.B + (a.r / a.b - (1 <<< k))) = cand2)
    (hd1 : s.mem (a.bEdepth + cand1) = d1) (hd2 : s.mem (a.bEdepth + cand2) = d2)
    (hfr1 : a.bMask + a.l / a.b < s.frontier)
    (hfr2 : a.bMicro + mL * a.bSq + (a.l % a.b) * a.b + (a.b - 1) < s.frontier)
    (hfr3 : a.bMask + a.r / a.b < s.frontier)
    (hfr4 : a.bMicro + mR * a.bSq + a.r % a.b < s.frontier)
    (hfr5 : a.bEdepth + (a.l / a.b * a.b + offL) < s.frontier)
    (hfr6 : a.bEdepth + (a.r / a.b * a.b + offR) < s.frontier)
    (hfr7 : a.bLg + (a.r / a.b - a.l / a.b - 1) < s.frontier)
    (hfr8 : a.bSparse + k * a.B + (a.l / a.b + 1) < s.frontier)
    (hfr9 : a.bSparse + k * a.B + (a.r / a.b - (1 <<< k)) < s.frontier)
    (hfr10 : a.bEdepth + cand1 < s.frontier) (hfr11 : a.bEdepth + cand2 < s.frontier)
    (hfr12 :
      let best := if dL ≤ dR then a.l / a.b * a.b + offL else a.r / a.b * a.b + offR
      let bestD := if dL ≤ dR then dL else dR
      let mid := if d1 ≤ d2 then cand1 else cand2
      let midD := if d1 ≤ d2 then d1 else d2
      a.bEuler + (if bestD ≤ midD then best else mid) < s.frontier) :
    let best := if dL ≤ dR then a.l / a.b * a.b + offL else a.r / a.b * a.b + offR
    let bestD := if dL ≤ dR then dL else dR
    let mid := if d1 ≤ d2 then cand1 else cand2
    let midD := if d1 ≤ d2 then d1 else d2
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (rmqRangeProg a)) ∧
    (Memory.spec 0).clientState s (rmqRangeProg a) = s ∧
    (Memory.spec 0).clientResult s (rmqRangeProg a) =
      s.mem (a.bEuler + (if bestD ≤ midD then best else mid)) := by
  dsimp only [rmqRangeProg]; simp only [hne, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · refine validHistory_read_bind hfr1 ?_; rw [hmL]
    refine validHistory_read_bind hfr2 ?_; rw [hoffL]
    refine validHistory_read_bind hfr3 ?_; rw [hmR]
    refine validHistory_read_bind hfr4 ?_; rw [hoffR]
    refine validHistory_read_bind hfr5 ?_; rw [hdL]
    refine validHistory_read_bind hfr6 ?_; rw [hdR]; simp only [hmid, ↓reduceIte]
    refine validHistory_read_bind hfr7 ?_; rw [hk]
    refine validHistory_read_bind hfr8 ?_; rw [hc1]
    refine validHistory_read_bind hfr9 ?_; rw [hc2]
    refine validHistory_read_bind hfr10 ?_; rw [hd1]
    refine validHistory_read_bind hfr11 ?_; rw [hd2]
    exact validHistory_read hfr12
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, clientState_bind_read, clientState_bind_read]
    simp only [hmid, ↓reduceIte]
    rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind_read, clientState_bind_read, clientState_read]
  · rw [clientResult_bind_read, hmL, clientResult_bind_read, hoffL, clientResult_bind_read, hmR,
      clientResult_bind_read, hoffR, clientResult_bind_read, hdL, clientResult_bind_read, hdR]
    simp only [hmid, ↓reduceIte]
    rw [clientResult_bind_read, hk, clientResult_bind_read, hc1, clientResult_bind_read, hc2,
      clientResult_bind_read, hd1, clientResult_bind_read, hd2, clientResult_read]

theorem rmqRangeProg_realizes :
    Realizes .exact rmqRangeProg encRmqRangeArgs wordWords RmqRangeSafe (fun _ _ ↦ 0) := by
  unfold rmqRangeProg
  realize
  all_goals
    rcases h with ⟨hb, h1, hwb, hwl, hwr, hbl1, hml, hmr, hsame, hdiff, hmid⟩
    by_cases heq : d.l / d.b = d.r / d.b
    · obtain ⟨_, _⟩ := hsame heq
      first | assumption | omega
    · obtain ⟨_, _, _, _, _, _⟩ := hdiff heq
      by_cases hlt : d.l / d.b + 1 < d.r / d.b
      · obtain ⟨_, _, _, _, _, _, _, _, _⟩ := hmid hlt
        first | assumption | omega
      · first | assumption | omega

/-! ### `O(1)` Pairwise LCA Query -/

/-- Arguments `(handle, u, v)` for an `O(1)` pairwise LCA query on a preprocessed tree. -/
structure LcaQueryArgs where
  /-- Handle (header base address) of the preprocessed tree. -/
  handle : ℕ
  /-- First query vertex index `u`. -/
  u : ℕ
  /-- Second query vertex index `v`. -/
  v : ℕ

/-- Word-RAM encoding of `LcaQueryArgs`. -/
word_enc_structure encLcaQueryArgs : LcaQueryArgs where
  handle : wordWords, u : wordWords, v : wordWords

private local instance instWordEncodingLcaQueryArgs : WordEncoding LcaQueryArgs :=
  ⟨3, encLcaQueryArgs⟩

/-- `O(1)` read-only pairwise LCA query program on a preprocessed tree at `a.handle`. -/
@[expose] def lcaQueryProg (a : LcaQueryArgs) : Memory.Prog ℕ := do
  let h := a.handle
  let b ← Memory.read (h + 3)
  let B ← Memory.read (h + 4)
  let bSq ← Memory.read (h + 5)
  let bSparse ← Memory.read (h + 6)
  let bMicro ← Memory.read (h + 7)
  let bEuler ← Memory.read (h + 9)
  let bEdepth ← Memory.read (h + 10)
  let bFirst ← Memory.read (h + 11)
  let bLg ← Memory.read (h + 13)
  let bMask ← Memory.read (h + 14)
  let fu ← Memory.read (bFirst + a.u)
  let fv ← Memory.read (bFirst + a.v)
  let l := if fu ≤ fv then fu else fv
  let r := if fu ≤ fv then fv else fu
  rmqRangeProg ⟨b, B, bSq, bSparse, bMicro, bEuler, bEdepth, bLg, bMask, l, r⟩

/-- Word-width safety predicate for `lcaQueryProg`. -/
abbrev LcaQuerySafe (w : ℕ) (a : LcaQueryArgs) (s : Memory.State) : Prop :=
  let h := a.handle
  let b := s.mem (h + 3)
  let B := s.mem (h + 4)
  let bSq := s.mem (h + 5)
  let bSparse := s.mem (h + 6)
  let bMicro := s.mem (h + 7)
  let bEuler := s.mem (h + 9)
  let bEdepth := s.mem (h + 10)
  let bFirst := s.mem (h + 11)
  let bLg := s.mem (h + 13)
  let bMask := s.mem (h + 14)
  let fu := s.mem (bFirst + a.u)
  let fv := s.mem (bFirst + a.v)
  let l := if fu ≤ fv then fu else fv
  let r := if fu ≤ fv then fv else fu
  Fits w 14 ∧ Fits w (h + 14) ∧ Fits w (bFirst + a.u) ∧ Fits w (bFirst + a.v) ∧
    RmqRangeSafe w ⟨b, B, bSq, bSparse, bMicro, bEuler, bEdepth, bLg, bMask, l, r⟩ s

theorem lcaQuerySafe_mk {w : ℕ} {a : LcaQueryArgs} {s : Memory.State}
    {b B bSq bEuler bEdepth bFirst bLg bMask fu fv : ℕ}
    (hb : s.mem (a.handle + 3) = b) (hB : s.mem (a.handle + 4) = B)
    (hbSq : s.mem (a.handle + 5) = bSq) (heul : s.mem (a.handle + 9) = bEuler)
    (hed : s.mem (a.handle + 10) = bEdepth) (hfi : s.mem (a.handle + 11) = bFirst)
    (hlg : s.mem (a.handle + 13) = bLg) (hmk : s.mem (a.handle + 14) = bMask)
    (hfu : s.mem (bFirst + a.u) = fu) (hfv : s.mem (bFirst + a.v) = fv)
    (h14 : Fits w 14) (hh14 : Fits w (a.handle + 14))
    (hffu : Fits w (bFirst + a.u)) (hffv : Fits w (bFirst + a.v))
    (hrmq : RmqRangeSafe w ⟨b, B, bSq, s.mem (a.handle + 6), s.mem (a.handle + 7),
      bEuler, bEdepth, bLg, bMask, if fu ≤ fv then fu else fv, if fu ≤ fv then fv else fu⟩ s) :
    LcaQuerySafe w a s := by
  dsimp only [LcaQuerySafe]
  rw [hb, hB, hbSq, heul, hed, hfi, hlg, hmk, hfu, hfv]
  exact ⟨h14, hh14, hffu, hffv, hrmq⟩

theorem lcaQueryProg_exec {w : ℕ} {a : LcaQueryArgs} {s : Memory.State}
    {b B bSq bEuler bEdepth bFirst bLg bMask fu fv : ℕ}
    (hb : s.mem (a.handle + 3) = b) (hB : s.mem (a.handle + 4) = B)
    (hbSq : s.mem (a.handle + 5) = bSq) (heul : s.mem (a.handle + 9) = bEuler)
    (hed : s.mem (a.handle + 10) = bEdepth) (hfi : s.mem (a.handle + 11) = bFirst)
    (hlg : s.mem (a.handle + 13) = bLg) (hmk : s.mem (a.handle + 14) = bMask)
    (hfu : s.mem (bFirst + a.u) = fu) (hfv : s.mem (bFirst + a.v) = fv)
    (hh_fr : a.handle + 14 < s.frontier)
    (hfu_fr : bFirst + a.u < s.frontier) (hfv_fr : bFirst + a.v < s.frontier)
    (hra_vh :
      let ra : RmqRangeArgs := ⟨b, B, bSq, s.mem (a.handle + 6), s.mem (a.handle + 7),
        bEuler, bEdepth, bLg, bMask, if fu ≤ fv then fu else fv, if fu ≤ fv then fv else fu⟩
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (rmqRangeProg ra))) :
    let ra : RmqRangeArgs := ⟨b, B, bSq, s.mem (a.handle + 6), s.mem (a.handle + 7),
      bEuler, bEdepth, bLg, bMask, if fu ≤ fv then fu else fv, if fu ≤ fv then fv else fu⟩
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lcaQueryProg a)) ∧
    (Memory.spec 0).clientState s (lcaQueryProg a) =
      (Memory.spec 0).clientState s (rmqRangeProg ra) ∧
    (Memory.spec 0).clientResult s (lcaQueryProg a) =
      (Memory.spec 0).clientResult s (rmqRangeProg ra) ∧
    memoryCost (lcaQueryProg a) s = 12 + memoryCost (rmqRangeProg ra) s := by
  dsimp only [lcaQueryProg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · iterate 10 refine validHistory_read_bind (by omega) ?_
    rw [hb, hB, hbSq, heul, hed, hfi, hlg, hmk]
    refine validHistory_read_bind hfu_fr ?_
    refine validHistory_read_bind hfv_fr ?_
    rw [hfu, hfv]; exact hra_vh
  · iterate 12 rw [clientState_bind_read]
    rw [hb, hB, hbSq, heul, hed, hfi, hlg, hmk, hfu, hfv]
  · iterate 12 rw [clientResult_bind_read]
    rw [hb, hB, hbSq, heul, hed, hfi, hlg, hmk, hfu, hfv]
  · iterate 12 rw [memCost_read_bind]
    rw [hb, hB, hbSq, heul, hed, hfi, hlg, hmk, hfu, hfv]; omega

theorem lcaQueryProg_realizes :
    Realizes .exact lcaQueryProg encLcaQueryArgs wordWords LcaQuerySafe (fun _ _ ↦ 0) := by
  unfold lcaQueryProg
  realize [rmqRangeProg_realizes]
  all_goals
    rcases h with ⟨h14, hh14, hfu, hfv, hrmq⟩
    first
      | assumption
      | exact hh14.of_le (by omega)

end

end Papers.arxiv_2411_11049.BfcInternal
