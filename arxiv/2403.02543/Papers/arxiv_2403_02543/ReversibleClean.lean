module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.Defs

import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Zero-Garbage Multi-Output Reversible Compilation

Compiles any polynomial-time uniform De Morgan Boolean circuit `C_n` on `inLen + n` inputs and
`outLen` outputs (taking a quantum prefix register `[0 .. inLen)` and a classical input word
`x : List Bool` of length `n`) into a clean reversible `List GateCode` of NOT, CNOT, and Toffoli
gates that:

1. Loads `x` onto `[inLen .. inLen + n)`,
2. Evaluates `C_n` via `Cslib.Quantum.Reversible.codes` on `[0 .. inLen + n + G]`,
3. XORs the `outLen` output wires onto `[outStart .. outStart + outLen)` (`outStart = z + 1`),
4. Uncomputes all gate wires and `x`-loading wires cleanly back to `|0⟩`.

Also provides direct translation from classical `List GateCode` to `List DQPGate` with exact
`stateAt` basis-permutation semantics.

## Main definitions

* `Papers.arxiv_2403_02543.loadBitsCodes`: NOT gates loading a classical bitstring onto a block.
* `Papers.arxiv_2403_02543.copyOutCodes`: CNOT gates XORing circuit outputs onto a target block.
* `Papers.arxiv_2403_02543.cleanCodes`: full zero-garbage reversible gate list.
* `Papers.arxiv_2403_02543.codesToDQPGates`: translation of classical `GateCode`s to `DQPGate`s.

## Main results

* `Papers.arxiv_2403_02543.readBit_classicalRun_cleanCodes`: exact zero-garbage XOR semantics.
* `Papers.arxiv_2403_02543.computableInPolyTime_cleanCodes`: polynomial-time compilation.
* `Papers.arxiv_2403_02543.exists_cleanCircuitFamily`: end-to-end compilation from any
  `ComputableInPolyTime` function `F : ℕ × List Bool → List Bool`.
* `Papers.arxiv_2403_02543.stateAt_codesToDQPGates_ket`: exact `DQPGate` execution on `ket x`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Wire-Locality and Reversal of Classical Gate Codes -/

/-- Reversing a classical gate list evaluates its inverse `classicalUnrun`. -/
theorem classicalRun_reverse_eq_classicalUnrun {W : ℕ} (gs : List GateCode) (X : Fin W → Bool) :
    classicalRun gs.reverse X = classicalUnrun gs X := by
  induction gs generalizing X with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, classicalRun_append, classicalRun_cons, classicalRun_nil,
      classicalUnrun_cons, ih]

theorem isClassical_reverse {W : ℕ} {gs : List GateCode} (h : IsClassical W gs) :
    IsClassical W gs.reverse := fun g hg => h g (List.mem_reverse.mp hg)

/-- A classical gate list touching only wires `< B` agrees on wires `< B` whenever the input
bitstrings agree on wires `< B`. -/
theorem readBit_classicalRun_eq_of_agree_lt {W B : ℕ} {gs : List GateCode}
    (hB : ∀ g ∈ gs, target g < B ∧ ∀ c ∈ controls g, c < B)
    {X Y : Fin W → Bool} (hXY : ∀ p < B, readBit X p = readBit Y p) :
    ∀ p < B, readBit (classicalRun gs X) p = readBit (classicalRun gs Y) p := by
  induction gs generalizing X Y with
  | nil => exact hXY
  | cons g gs ih =>
    have hg := hB g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, target g' < B ∧ ∀ c ∈ controls g', c < B :=
      fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')
    refine ih hrest (fun p hp => ?_)
    rw [readBit_classicalStep, readBit_classicalStep, hXY p hp]
    congr 2
    have hall : (controls g).all (readBit X) = (controls g).all (readBit Y) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun h c hc => by rw [← hXY c (hg.2 c hc)]; exact h c hc,
        fun h c hc => by rw [hXY c (hg.2 c hc)]; exact h c hc⟩
    rw [hall]

/-- Every wire touched by `Reversible.gateCodes z t g` is `≤ z`. -/
private theorem reversible_gateCodes_wires_le {z t : ℕ} (htz : t < z) (g : Op × List ℕ) :
    ∀ c ∈ Reversible.gateCodes z t g, target c ≤ z ∧ ∀ q ∈ controls c, q ≤ z := by
  have ha (i : ℕ) : Reversible.argQubit z t g.2 i ≤ z := by
    rcases Reversible.argQubit_lt_or_eq z t g.2 i with h | h <;> omega
  intro c hc
  obtain ⟨op, args⟩ := g
  cases op <;> simp only [Reversible.gateCodes] at hc <;> (try split_ifs at hc) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl <;>
    simp [target_mk, controls_mk, htz.le, ha 0, ha 1]

/-- Every wire touched by `Reversible.codes n z gates` is `< z + 1`. -/
theorem reversible_codes_wires_lt {n z : ℕ} {gates : List (Op × List ℕ)}
    (hz : n + gates.length ≤ z) :
    ∀ c ∈ Reversible.codes n z gates, target c < z + 1 ∧ ∀ q ∈ controls c, q < z + 1 := by
  intro c hc
  obtain ⟨p, hp, hcm⟩ := List.mem_flatMap.mp hc
  have hlt : n + p.2 < z := by have := (List.mem_zipIdx hp).2.1; omega
  have hw := reversible_gateCodes_wires_le hlt p.1 c hcm
  exact ⟨by omega, fun q hq => by have := hw.2 q hq; omega⟩

/-! ### Part 2: Classical Bitstring Loading and Output Copying -/

/-- NOT gates loading a classical bitstring `x` onto wires `start, …, start + x.length - 1`. -/
@[expose] def loadBitsCodes (start : ℕ) (x : List Bool) : List GateCode :=
  x.zipIdx.flatMap fun p => if p.1 then [(false, start + p.2, [])] else []

theorem loadBitsCodes_eq (start : ℕ) (x : List Bool) :
    loadBitsCodes start x =
      x.zipIdx.flatMap fun p => if p.1 then [(false, start + p.2, [])] else [] := rfl

theorem loadBitsCodes_wires_lt {start : ℕ} (x : List Bool) :
    ∀ c ∈ loadBitsCodes start x,
      start ≤ target c ∧ target c < start + x.length ∧ controls c = [] := by
  intro c hc
  obtain ⟨p, hp, hcm⟩ := List.mem_flatMap.mp hc
  have hlt : p.2 < x.length := by have := (List.mem_zipIdx hp).2.1; omega
  split_ifs at hcm with hp1
  · obtain rfl := List.mem_singleton.mp hcm
    exact ⟨by simp [target_mk], by simp [target_mk]; omega, rfl⟩
  · simp at hcm

theorem isClassical_loadBitsCodes {W start : ℕ} {x : List Bool} (h : start + x.length ≤ W) :
    IsClassical W (loadBitsCodes start x) := by
  intro c hc
  obtain ⟨p, hp, hcm⟩ := List.mem_flatMap.mp hc
  have hlt : p.2 < x.length := by have := (List.mem_zipIdx hp).2.1; omega
  split_ifs at hcm with hp1
  · obtain rfl := List.mem_singleton.mp hcm
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · simp at hcm

theorem readBit_classicalRun_loadBitsCodes {W start : ℕ} {x : List Bool}
    (h : start + x.length ≤ W) (X : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (loadBitsCodes start x) X) p =
      if start ≤ p ∧ p < start + x.length then readBit X p ^^ x.getD (p - start) false
      else readBit X p := by
  have haux : ∀ (x : List Bool) (start : ℕ), start + x.length ≤ W → ∀ (X : Fin W → Bool) (p : ℕ),
      readBit (classicalRun (loadBitsCodes start x) X) p =
        if start ≤ p ∧ p < start + x.length then readBit X p ^^ x.getD (p - start) false
        else readBit X p := by
    intro x
    induction x using List.reverseRecOn with
    | nil => intro start _ X p; simp [loadBitsCodes]
    | append_singleton x b ih =>
      intro start hlen X p
      simp only [List.length_append, List.length_singleton] at hlen ⊢
      have hsplit : loadBitsCodes start (x ++ [b]) =
          loadBitsCodes start x ++ if b then [(false, start + x.length, [])] else [] := by
        simp [loadBitsCodes, List.zipIdx_append]
      rw [hsplit, classicalRun_append]
      by_cases hp : p = start + x.length
      · subst hp
        have hnot : ¬ (start ≤ start + x.length ∧ start + x.length < start + x.length) := by omega
        have hprev := ih start (by omega) X (start + x.length)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hprev
        have hget : (x ++ [b]).getD (start + x.length - start) false = b := by
          simp
        have hin : start ≤ start + x.length ∧ start + x.length < start + (x.length + 1) := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hin), hget]
        cases b
        · simp [hprev]
        · simp only [↓reduceIte]
          rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep, hprev]
          simp [show start + x.length < W by omega]
      · have hstep : readBit
            (classicalRun (if b then [(false, start + x.length, [])] else [])
              (classicalRun (loadBitsCodes start x) X)) p =
            readBit (classicalRun (loadBitsCodes start x) X) p := by
          cases b
          · rfl
          · simp only [↓reduceIte]
            rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
            simp [hp]
        rw [hstep, ih start (by omega) X p]
        by_cases hin : start ≤ p ∧ p < start + x.length
        · have hin' : start ≤ p ∧ p < start + (x.length + 1) := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hin),
            ite_eq_left_of_eq_true _ _ (eq_true hin')]
          congr 1
          rw [List.getD_eq_getElem _ _ (by omega : p - start < x.length),
            List.getD_eq_getElem _ _ (by simp; omega : p - start < (x ++ [b]).length),
            List.getElem_append_left (by omega)]
        · have hin' : ¬ (start ≤ p ∧ p < start + (x.length + 1)) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hin),
            ite_eq_right_of_eq_false _ _ (eq_false hin')]
  exact haux x start h X p

/-- CNOTs copying `m` output wires `outs[0..m-1]` (capped at `z`) onto `outStart..outStart+m`. -/
@[expose] def copyOutCodes (z outStart : ℕ) (outs : List ℕ) (m : ℕ) : List GateCode :=
  (List.range m).map fun j => (false, outStart + j, [Reversible.outQubit z (outs.getD j 0)])

theorem copyOutCodes_eq (z outStart : ℕ) (outs : List ℕ) (m : ℕ) :
    copyOutCodes z outStart outs m =
      (List.range m).map fun j =>
        (false, outStart + j, [Reversible.outQubit z (outs.getD j 0)]) := rfl

theorem isClassical_copyOutCodes {W z outStart : ℕ} (hz : z < outStart)
    (outs : List ℕ) {m : ℕ} (hm : outStart + m ≤ W) :
    IsClassical W (copyOutCodes z outStart outs m) := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  have hj' := List.mem_range.mp hj
  have ho : Reversible.outQubit z (outs[j]?.getD 0) ≤ z := Nat.min_le_left _ _
  exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

theorem readBit_classicalRun_copyOutCodes {W z outStart : ℕ} (hz : z < outStart)
    (outs : List ℕ) {m : ℕ} (hm : outStart + m ≤ W) (X : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (copyOutCodes z outStart outs m) X) p =
      if outStart ≤ p ∧ p < outStart + m then
        readBit X p ^^ readBit X (Reversible.outQubit z (outs.getD (p - outStart) 0))
      else readBit X p := by
  induction m generalizing p with
  | zero => simp [copyOutCodes]
  | succ m ih =>
    have hsplit : copyOutCodes z outStart outs (m + 1) =
        copyOutCodes z outStart outs m ++
          [(false, outStart + m, [Reversible.outQubit z (outs.getD m 0)])] := by
      simp [copyOutCodes, List.range_succ]
    rw [hsplit, classicalRun_append, classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    have hctrl : Reversible.outQubit z (outs.getD m 0) < outStart :=
      lt_of_le_of_lt (Nat.min_le_left _ _) hz
    have hctrl_unch : readBit (classicalRun (copyOutCodes z outStart outs m) X)
        (Reversible.outQubit z (outs.getD m 0)) =
        readBit X (Reversible.outQubit z (outs.getD m 0)) := by
      rw [ih (by omega) (Reversible.outQubit z (outs.getD m 0))]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hctrl_unch]
    by_cases hp : p = outStart + m
    · subst hp
      have hnot : ¬ (outStart ≤ outStart + m ∧ outStart + m < outStart + m) := by omega
      have hin : outStart ≤ outStart + m ∧ outStart + m < outStart + (m + 1) := by omega
      rw [ih (by omega) (outStart + m), ite_eq_right_of_eq_false _ _ (eq_false hnot),
        ite_eq_left_of_eq_true _ _ (eq_true hin)]
      simp [show outStart + m < W by omega]
    · have hne : ¬ (p = outStart + m ∧ outStart + m < W) := fun h => hp h.1
      simp only [decide_eq_false hne, Bool.false_and, Bool.xor_false, ih (by omega) p]
      have hiff : (outStart ≤ p ∧ p < outStart + m) ↔ (outStart ≤ p ∧ p < outStart + (m + 1)) := by
        omega
      by_cases hin : outStart ≤ p ∧ p < outStart + m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hin),
          ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hin))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hin),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hin (hiff.mpr h)))]

/-! ### Part 3: Zero-Garbage Clean Compilation (`cleanCodes`) -/

/-- Output-register starting wire for `cleanCodes`: `inLen + n + G + 1`. -/
@[expose] def cleanOutStart (inLen n G : ℕ) : ℕ := inLen + n + G + 1

theorem cleanOutStart_eq (inLen n G : ℕ) :
    cleanOutStart inLen n G = inLen + n + G + 1 := rfl

/-- Total register width for `cleanCodes`: `inLen + n + G + 1 + outLen`. -/
@[expose] def cleanWidth (inLen n G outLen : ℕ) : ℕ := inLen + n + G + 1 + outLen

/-- Zero-garbage reversible compilation of a De Morgan circuit `code` on `inLen + x.length` inputs
and `outLen` outputs, loading `x` onto `[inLen .. inLen + x.length)`, XORing the `outLen` output
bits onto `[outStart .. outStart + outLen)`, and uncomputing all ancilla wires back to `|0⟩`. -/
@[expose] def cleanCodes (inLen outLen : ℕ) (x : List Bool)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let nIn := inLen + x.length
  let z := nIn + code.1.length
  let outStart := z + 1
  let load := loadBitsCodes inLen x
  let fwd := Reversible.codes nIn z code.1
  let copy := copyOutCodes z outStart code.2 outLen
  load ++ fwd ++ copy ++ fwd.reverse ++ load.reverse

theorem cleanCodes_eq (inLen outLen : ℕ) (x : List Bool)
    (code : List (Op × List ℕ) × List ℕ) :
    cleanCodes inLen outLen x code =
      let nIn := inLen + x.length
      let z := nIn + code.1.length
      let outStart := z + 1
      let load := loadBitsCodes inLen x
      let fwd := Reversible.codes nIn z code.1
      let copy := copyOutCodes z outStart code.2 outLen
      load ++ fwd ++ copy ++ fwd.reverse ++ load.reverse := rfl

theorem isClassical_cleanCodes {W inLen outLen : ℕ} (x : List Bool)
    (code : List (Op × List ℕ) × List ℕ)
    (hW : cleanWidth inLen x.length code.1.length outLen ≤ W) :
    IsClassical W (cleanCodes inLen outLen x code) := by
  unfold cleanCodes
  unfold cleanWidth at hW
  dsimp only
  have hload : IsClassical W (loadBitsCodes inLen x) := isClassical_loadBitsCodes (by omega)
  have hfwd : IsClassical W (Reversible.codes (inLen + x.length)
      (inLen + x.length + code.1.length) code.1) :=
    Reversible.isClassical_codes le_rfl (by omega)
  have hcopy : IsClassical W (copyOutCodes (inLen + x.length + code.1.length)
      (inLen + x.length + code.1.length + 1) code.2 outLen) :=
    isClassical_copyOutCodes (by omega) code.2 (by omega)
  simp only [IsClassical.append]
  exact ⟨⟨⟨⟨hload, hfwd⟩, hcopy⟩, isClassical_reverse hfwd⟩, isClassical_reverse hload⟩

/-- Exact zero-garbage XOR semantics of `cleanCodes`: for any basis bitstring `X : Fin W → Bool`
that is `false` on the workspace `[inLen .. outStart)`, `cleanCodes` leaves every wire outside
`[outStart .. outStart + outLen)` completely unchanged and XORs the `j`-th Boolean output wire onto
wire `outStart + j`. -/
theorem readBit_classicalRun_cleanCodes {W inLen outLen : ℕ} (x : List Bool)
    (code : List (Op × List ℕ) × List ℕ)
    (hW : cleanWidth inLen x.length code.1.length outLen ≤ W)
    {X : Fin W → Bool}
    (hzero : ∀ p, inLen ≤ p → p < cleanOutStart inLen x.length code.1.length → readBit X p = false)
    (p : ℕ) :
    let outStart := cleanOutStart inLen x.length code.1.length
    let inp := (List.range inLen).map (readBit X)
    readBit (classicalRun (cleanCodes inLen outLen x code) X) p =
      if outStart ≤ p ∧ p < outStart + outLen then
        readBit X p ^^ evalOutput (inp ++ x) code.1 (code.2.getD (p - outStart) 0)
      else readBit X p := by
  dsimp only
  set nIn := inLen + x.length
  set z := nIn + code.1.length
  set outStart := z + 1
  set inp := (List.range inLen).map (readBit X)
  set load := loadBitsCodes inLen x
  set fwd := Reversible.codes nIn z code.1
  set copy := copyOutCodes z outStart code.2 outLen
  have hOS : cleanOutStart inLen x.length code.1.length = outStart := rfl
  rw [hOS] at hzero ⊢
  have hW' : outStart + outLen ≤ W := hW
  have hload_cl : IsClassical W load := isClassical_loadBitsCodes (by omega)
  have hfwd_cl : IsClassical W fwd := Reversible.isClassical_codes le_rfl (by omega)
  have hfwd_lt : ∀ c ∈ fwd, target c < outStart ∧ ∀ q ∈ controls c, q < outStart :=
    reversible_codes_wires_lt le_rfl
  have hfwd_rev_lt : ∀ c ∈ fwd.reverse, target c < outStart ∧ ∀ q ∈ controls c, q < outStart :=
    fun c hc => hfwd_lt c (List.mem_reverse.mp hc)
  have hload_lt : ∀ c ∈ load, target c < outStart ∧ ∀ q ∈ controls c, q < outStart := fun c hc => by
    have ⟨_, hlt, hcs⟩ := loadBitsCodes_wires_lt x c hc
    exact ⟨by omega, fun q hq => by rw [hcs] at hq; simp at hq⟩
  have hload_rev_lt : ∀ c ∈ load.reverse, target c < outStart ∧ ∀ q ∈ controls c, q < outStart :=
    fun c hc => hload_lt c (List.mem_reverse.mp hc)
  set X₁ := classicalRun load X
  set X₂ := classicalRun fwd X₁
  set X₃ := classicalRun copy X₂
  set X₄ := classicalRun fwd.reverse X₃
  set X₅ := classicalRun load.reverse X₄
  have hrun : classicalRun (cleanCodes inLen outLen x code) X = X₅ := by
    simp [cleanCodes, nIn, z, outStart, load, fwd, copy, X₁, X₂, X₃, X₄, X₅, classicalRun_append]
  rw [hrun]
  -- Step 1: X₁ matches `(inp ++ x).getD q false` on all q < outStart
  have hX₁_lt (q : ℕ) (hq : q < outStart) : readBit X₁ q = (inp ++ x).getD q false := by
    rw [show X₁ = classicalRun (loadBitsCodes inLen x) X from rfl,
      readBit_classicalRun_loadBitsCodes (by omega)]
    by_cases h1 : q < inLen
    · have hnot : ¬ (inLen ≤ q ∧ q < inLen + x.length) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      have hlen : inp.length = inLen := by simp [inp]
      rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_append_left (by omega)]
      simp [inp]
    · by_cases h2 : q < inLen + x.length
      · have hin : inLen ≤ q ∧ q < inLen + x.length := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hin), hzero q (by omega) hq, Bool.false_xor]
        have hlen : inp.length = inLen := by simp [inp]
        rw [List.getD_eq_getElem (inp ++ x) false (by simp [hlen]; omega),
          List.getElem_append_right (by omega),
          List.getD_eq_getElem x false (by omega)]
        congr 1; omega
      · have hnot : ¬ (inLen ≤ q ∧ q < inLen + x.length) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), hzero q (by omega) hq]
        have hlen : (inp ++ x).length = inLen + x.length := by simp [inp]
        rw [List.getD_eq_default _ _ (by omega)]
  -- Step 2: X₂ agrees on q < outStart with Reversible.codes run on zero-masked X₁'
  let X₁' : Fin W → Bool := fun i => if i.val < outStart then X₁ i else false
  have hX₁'_eq (q : ℕ) : readBit X₁' q = (inp ++ x).getD q false := by
    by_cases hq : q < outStart
    · have hqW : q < W := by omega
      rw [readBit_of_lt _ hqW]
      simp only [X₁', hq, ↓reduceIte]
      rw [← readBit_of_lt X₁ hqW]
      exact hX₁_lt q hq
    · have hlen : (inp ++ x).length = inLen + x.length := by simp [inp]
      rw [List.getD_eq_default _ _ (by omega)]
      by_cases hqW : q < W
      · rw [readBit_of_lt _ hqW]; simp [X₁', hq]
      · exact readBit_of_le _ (by omega)
  have hX₁_agree (q : ℕ) (hq : q < outStart) : readBit X₁ q = readBit X₁' q := by
    rw [hX₁_lt q hq, hX₁'_eq q]
  have hX₂_out (o : ℕ) :
      readBit X₂ (Reversible.outQubit z o) = evalOutput (inp ++ x) code.1 o := by
    have ho_lt : Reversible.outQubit z o < outStart := by
      have : Reversible.outQubit z o ≤ z := Nat.min_le_left z o; omega
    rw [show X₂ = classicalRun fwd X₁ from rfl,
      readBit_classicalRun_eq_of_agree_lt hfwd_lt hX₁_agree _ ho_lt,
      Reversible.readBit_classicalRun_codes le_rfl (by omega) (by simp [inp, nIn]) hX₁'_eq]
    rw [evalOutput]
    unfold Reversible.outQubit
    have hlen : (evalCode interpretation false (inp ++ x) code.1).length = z := by
      simp [inp, nIn, z]
    rcases le_or_gt z o with h | h
    · rw [min_eq_left h, List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by omega)]
    · rw [min_eq_right h.le]
  -- Step 3: X₃ matches X₂ on < outStart, and XORs output onto [outStart, outStart + outLen)
  have hX₃_lt (q : ℕ) (hq : q < outStart) : readBit X₃ q = readBit X₂ q := by
    rw [show X₃ = classicalRun copy X₂ from rfl,
      readBit_classicalRun_copyOutCodes (by omega) code.2 hW']
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  -- Now split on p < outStart vs p ≥ outStart
  by_cases hp : p < outStart
  · have hnot : ¬ (outStart ≤ p ∧ p < outStart + outLen) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hX₄_lt (q : ℕ) (hq : q < outStart) : readBit X₄ q = readBit X₁ q := by
      rw [show X₄ = classicalRun fwd.reverse X₃ from rfl,
        readBit_classicalRun_eq_of_agree_lt hfwd_rev_lt hX₃_lt q hq,
        classicalRun_reverse_eq_classicalUnrun, show X₂ = classicalRun fwd X₁ from rfl,
        classicalUnrun_classicalRun hfwd_cl]
    rw [show X₅ = classicalRun load.reverse X₄ from rfl,
      readBit_classicalRun_eq_of_agree_lt hload_rev_lt hX₄_lt p hp,
      classicalRun_reverse_eq_classicalUnrun, show X₁ = classicalRun load X from rfl,
      classicalUnrun_classicalRun hload_cl]
  · -- For p ≥ outStart: load, fwd, fwd.reverse, load.reverse never target p!
    have hne_load_rev : ∀ c ∈ load.reverse, target c ≠ p := fun c hc => by
      have := (hload_rev_lt c hc).1; omega
    have hne_fwd_rev : ∀ c ∈ fwd.reverse, target c ≠ p := fun c hc => by
      have := (hfwd_rev_lt c hc).1; omega
    have hne_fwd : ∀ c ∈ fwd, target c ≠ p := fun c hc => by
      have := (hfwd_lt c hc).1; omega
    have hne_load : ∀ c ∈ load, target c ≠ p := fun c hc => by
      have := (hload_lt c hc).1; omega
    rw [show X₅ = classicalRun load.reverse X₄ from rfl,
      readBit_classicalRun_of_forall_ne hne_load_rev,
      show X₄ = classicalRun fwd.reverse X₃ from rfl,
      readBit_classicalRun_of_forall_ne hne_fwd_rev,
      show X₃ = classicalRun copy X₂ from rfl,
      readBit_classicalRun_copyOutCodes (by omega) code.2 hW',
      show X₂ = classicalRun fwd X₁ from rfl,
      readBit_classicalRun_of_forall_ne hne_fwd,
      show X₁ = classicalRun load X from rfl,
      readBit_classicalRun_of_forall_ne hne_load]
    by_cases hin : outStart ≤ p ∧ p < outStart + outLen
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hin),
        ite_eq_left_of_eq_true _ _ (eq_true hin)]
      congr 1
      exact hX₂_out (code.2.getD (p - outStart) 0)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hin),
        ite_eq_right_of_eq_false _ _ (eq_false hin)]

/-! ### Part 4: Polynomial-Time Compilation Certificates -/

theorem computableInPolyTime_loadBitsCodes {γ : Type} {enc : γ ↪ List Bool}
    {fStart : γ → ℕ} {fx : γ → List Bool}
    (hS : ComputableInPolyTime fStart enc encUnary)
    (hx : ComputableInPolyTime fx enc encBits) :
    ComputableInPolyTime (fun a => loadBitsCodes (fStart a) (fx a)) enc (encList encGateCode) := by
  have hxL : ComputableInPolyTime fx enc (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hx
  have hlen : ComputableInPolyTime (fun a => (fx a).length) enc encUnary := length_bits.comp hx
  have hrange : ComputableInPolyTime (fun a => List.range (fx a).length) enc (encList encUnary) :=
    range.comp hlen
  have ha := fst enc encUnary
  have hi := snd enc encUnary
  have hb : ComputableInPolyTime (fun q : γ × ℕ => (fx q.1).getD q.2 false)
      (encPair enc encUnary) encBool :=
    listGetDWithInput (hxL.comp ha) hi false
  have ht : ComputableInPolyTime (fun q : γ × ℕ => fStart q.1 + q.2)
      (encPair enc encUnary) encUnary :=
    unary_add' (hS.comp ha) hi
  have hgate : ComputableInPolyTime (fun q : γ × ℕ =>
      ([((false, fStart q.1 + q.2, []) : GateCode)]))
      (encPair enc encUnary) (encList encGateCode) :=
    (ComputableInPolyTime.cons encGateCode).comp
      ((((const false).prod (ht.prod (const [])))).prod (const []))
  have hfm := flatMapWithInput
    (f := fun a i => if (fx a).getD i false = true then [((false, fStart a + i, []) : GateCode)]
      else [])
    hrange (hb.ite' hgate (const []))
  refine hfm.of_enc_eq fun a => congrArg (encList encGateCode) ?_
  have hzip : ∀ (l : List Bool) (s : ℕ),
      l.zipIdx.flatMap (fun p => if p.1 then [((false, s + p.2, []) : GateCode)] else []) =
        (List.range l.length).flatMap fun i =>
          if l.getD i false then [((false, s + i, []) : GateCode)] else [] := by
    intro l s
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l b ih =>
      simp only [List.zipIdx_append, List.zipIdx_singleton, List.flatMap_append, List.length_append,
        List.length_singleton, List.range_succ, Nat.zero_add, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [ih]
      congr 1
      · refine List.flatMap_congr fun i hi => ?_
        have hlt : i < l.length := List.mem_range.mp hi
        rw [List.getD_eq_getElem l false hlt,
          List.getD_eq_getElem (l ++ [b]) false (by simp; omega),
          List.getElem_append_left hlt]
      · simp
  exact hzip (fx a) (fStart a)

theorem computableInPolyTime_copyOutCodes {γ : Type} {enc : γ ↪ List Bool}
    {fz fOutStart fm : γ → ℕ} {fOuts : γ → List ℕ}
    (hz : ComputableInPolyTime fz enc encUnary)
    (hOS : ComputableInPolyTime fOutStart enc encUnary)
    (hOuts : ComputableInPolyTime fOuts enc (encList encNat))
    (hm : ComputableInPolyTime fm enc encUnary) :
    ComputableInPolyTime (fun a => copyOutCodes (fz a) (fOutStart a) (fOuts a) (fm a))
      enc (encList encGateCode) := by
  unfold copyOutCodes
  refine mapWithInput (range.comp hm) ?_
  let encP := encPair enc encUnary
  have ha := fst enc encUnary
  have hj := snd enc encUnary
  have ht := unary_add' (hOS.comp ha) hj
  have ho : ComputableInPolyTime (fun q : γ × ℕ => (fOuts q.1).getD q.2 0) encP encNat :=
    listGetDWithInput (hOuts.comp ha) hj 0
  have hctrl : ComputableInPolyTime
      (fun q : γ × ℕ => Reversible.outQubit (fz q.1) ((fOuts q.1).getD q.2 0)) encP encUnary := by
    unfold Reversible.outQubit
    exact binary_min_unary' (hz.comp ha) ho
  have hcs : ComputableInPolyTime
      (fun q : γ × ℕ => [Reversible.outQubit (fz q.1) ((fOuts q.1).getD q.2 0)])
      encP (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (hctrl.prod (const []))
  exact (const false).prod (ht.prod hcs)

theorem computableInPolyTime_cleanCodes {γ : Type} {enc : γ ↪ List Bool}
    {fIn fOut : γ → ℕ} {fx : γ → List Bool} {fCode : γ → List (Op × List ℕ) × List ℕ}
    (hIn : ComputableInPolyTime fIn enc encUnary)
    (hOut : ComputableInPolyTime fOut enc encUnary)
    (hx : ComputableInPolyTime fx enc encBits)
    (hCode : ComputableInPolyTime fCode enc encCode) :
    ComputableInPolyTime (fun a => cleanCodes (fIn a) (fOut a) (fx a) (fCode a))
      enc (encList encGateCode) := by
  have hlenX : ComputableInPolyTime (fun a => (fx a).length) enc encUnary := length_bits.comp hx
  have hnIn := unary_add' hIn hlenX
  have hgates : ComputableInPolyTime (fun a => (fCode a).1) enc (encList encGate) :=
    (fst (encList encGate) (encList encNat)).comp hCode
  have houts : ComputableInPolyTime (fun a => (fCode a).2) enc (encList encNat) :=
    (snd (encList encGate) (encList encNat)).comp hCode
  have hG : ComputableInPolyTime (fun a => (fCode a).1.length) enc encUnary :=
    (length_list encGate).comp hgates
  have hz := unary_add' hnIn hG
  have hOS := unary_add' hz (const 1)
  have hload := computableInPolyTime_loadBitsCodes hIn hx
  have hfwd := Reversible.computableInPolyTime_codes hnIn hz hgates
  have hcopy := computableInPolyTime_copyOutCodes hz hOS houts hOut
  have hfwdRev := (listReverse encGateCode).comp hfwd
  have hloadRev := (listReverse encGateCode).comp hload
  have happ {f₁ f₂ : γ → List GateCode}
      (h₁ : ComputableInPolyTime f₁ enc (encList encGateCode))
      (h₂ : ComputableInPolyTime f₂ enc (encList encGateCode)) :
      ComputableInPolyTime (fun a => f₁ a ++ f₂ a) enc (encList encGateCode) :=
    (listAppend encGateCode).comp (h₁.prod h₂)
  exact happ (happ (happ (happ hload hfwd) hcopy) hfwdRev) hloadRev

/-- End-to-end zero-garbage reversible compilation of any polynomial-time function
`F : ℕ × List Bool → List Bool` with unary input/output widths `inLen, outLen : ℕ → ℕ`:
produces a P-uniform `List GateCode` generator whose workspace width `outStart n` depends ONLY on
`n = x.length`. -/
theorem exists_cleanCircuitFamily {inLen outLen : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary)
    (hF : ComputableInPolyTime F (encPair encUnary encBits) encBits) :
    ∃ (outStart : ℕ → ℕ) (gen : List Bool → List GateCode),
      ComputableInPolyTime outStart encUnary encUnary ∧
      ComputableInPolyTime gen encBits (encList encGateCode) ∧
      (∀ n, inLen n + n + 1 ≤ outStart n) ∧
      (∀ x W, outStart x.length + outLen x.length ≤ W → IsClassical W (gen x)) ∧
      (∀ (x : List Bool) (W : ℕ), outStart x.length + outLen x.length ≤ W →
        ∀ (X : Fin W → Bool),
        (∀ p, inLen x.length ≤ p → p < outStart x.length → readBit X p = false) →
        let inp := (List.range (inLen x.length)).map (readBit X)
        ∀ p, readBit (classicalRun (gen x) X) p =
          if outStart x.length ≤ p ∧ p < outStart x.length + outLen x.length then
            readBit X p ^^ (F (x.length, inp ++ x)).getD (p - outStart x.length) false
          else readBit X p) := by
  have hnIn : ComputableInPolyTime (fun n => inLen n + n) encUnary encUnary :=
    unary_add' hIn id'
  obtain ⟨circuits, hcode, heval⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily hnIn hOut hF
  let outStart (n : ℕ) : ℕ := cleanOutStart (inLen n) n (circuits n).code.1.length
  let gen (x : List Bool) : List GateCode :=
    cleanCodes (inLen x.length) (outLen x.length) x (circuits x.length).code
  have hcode_len : ComputableInPolyTime (fun n => (circuits n).code.1.length) encUnary encUnary :=
    (length_list encGate).comp ((fst (encList encGate) (encList encNat)).comp hcode)
  have hOS_pt : ComputableInPolyTime outStart encUnary encUnary :=
    unary_add' (unary_add' hnIn hcode_len) (const 1)
  have hgen_pt : ComputableInPolyTime gen encBits (encList encGateCode) :=
    computableInPolyTime_cleanCodes (hIn.comp length_bits) (hOut.comp length_bits) id'
      (hcode.comp length_bits)
  refine ⟨outStart, gen, hOS_pt, hgen_pt, fun n => by simp [outStart, cleanOutStart],
    fun x W hW => isClassical_cleanCodes x (circuits x.length).code hW, ?_⟩
  intro x W hW X hzero inp p
  have hclean := readBit_classicalRun_cleanCodes x (circuits x.length).code hW hzero p
  rw [hclean]
  by_cases hin : outStart x.length ≤ p ∧ p < outStart x.length + outLen x.length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hin), ite_eq_left_of_eq_true _ _ (eq_true hin)]
    congr 1
    let j : Fin (outLen x.length) := ⟨p - outStart x.length, by omega⟩
    have hlen : (inp ++ x).length = inLen x.length + x.length := by simp [inp]
    let xs : Fin (inLen x.length + x.length) → Bool := fun i => (inp ++ x)[i.val]'(by omega)
    have hxs_eq : List.ofFn xs = inp ++ x := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp [xs]
    have hj_out : (circuits x.length).code.2.getD j.val 0 =
        ((circuits x.length).outputs j).toNat := by
      have hlen2 : (circuits x.length).code.2.length = outLen x.length := by
        simp [Circuit.code]
      rw [List.getD_eq_getElem (circuits x.length).code.2 0 (by omega)]
      simp [Circuit.code]
    have hev := heval x.length xs j
    rw [hxs_eq] at hev
    have hce := Circuit.eval_eq_evalOutput (circuits x.length) xs j
    rw [hxs_eq] at hce
    rw [show p - outStart x.length = j.val from rfl, hj_out, ← hce, hev]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hin), ite_eq_right_of_eq_false _ _ (eq_false hin)]

/-! ### Part 5: Direct Translation of Classical `GateCode`s to `DQPGate`s -/

/-- Translate a classical `GateCode` (`NOT`, `CNOT`, or `Toffoli`) directly into a `DQPGate`. -/
@[expose] def gateCodeToDQPGate (g : GateCode) : DQPGate :=
  match g.2.2 with
  | [] => .not g.2.1
  | [c] => .cnot c g.2.1
  | [c₁, c₂] => .toffoli c₁ c₂ g.2.1
  | _ => .not g.2.1

/-- Translate a list of classical `GateCode`s into `List DQPGate`. -/
@[expose] def codesToDQPGates (gs : List GateCode) : List DQPGate :=
  gs.map gateCodeToDQPGate

theorem codesToDQPGates_eq (gs : List GateCode) :
    codesToDQPGates gs = gs.map gateCodeToDQPGate := rfl

theorem wellFormed_gateCodeToDQPGate {m : ℕ} {g : GateCode} (h₁ : g.1 = false)
    (h₂ : GateCode.WellFormed m g) :
    (gateCodeToDQPGate g).WellFormed m := by
  rcases g with ⟨b, t, cs⟩
  subst h₁
  rcases h₂ with ⟨hlen, hnd, hlt⟩
  cases cs with
  | nil =>
    exact hlt t List.mem_cons_self
  | cons c cs' =>
    cases cs' with
    | nil =>
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
      exact ⟨hlt c (by simp), hlt t (by simp), Ne.symm hnd.1⟩
    | cons c₂ cs'' =>
      cases cs'' with
      | nil =>
        simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hnd
        exact ⟨hlt c (by simp), hlt c₂ (by simp), hlt t (by simp),
          hnd.2.1.1, Ne.symm hnd.1.1, Ne.symm hnd.1.2.1⟩
      | cons _ _ =>
        simp [List.length_cons] at hlen

theorem wellFormed_codesToDQPGates {m : ℕ} {gs : List GateCode} (h : IsClassical m gs) :
    ∀ g ∈ codesToDQPGates gs, g.WellFormed m := by
  intro g hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  exact wellFormed_gateCodeToDQPGate (h c hc).1 (h c hc).2

theorem dqpGate_toPlacedGate_eq {m : ℕ} {g : GateCode} (h₁ : g.1 = false)
    (h₂ : GateCode.WellFormed m g) :
    (gateCodeToDQPGate g).toPlacedGate m = GateCode.toPlacedGate? m g := by
  rcases g with ⟨b, t, cs⟩
  subst h₁
  rcases h₂ with ⟨hlen, hnd, hlt⟩
  cases cs with
  | nil =>
    have ht : t < m := hlt t List.mem_cons_self
    simp only [gateCodeToDQPGate, DQPGate.toPlacedGate_not, GateCode.toPlacedGate?, ht, ↓reduceDIte]
    congr 1; congr 1; ext i; fin_cases i; rfl
  | cons c cs' =>
    cases cs' with
    | nil =>
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
      have hc : c < m ∧ t < m ∧ c ≠ t := ⟨hlt c (by simp), hlt t (by simp), Ne.symm hnd.1⟩
      simp only [gateCodeToDQPGate, DQPGate.toPlacedGate_cnot, GateCode.toPlacedGate?]
      split_ifs
      congr 1; congr 1; ext i; fin_cases i <;> rfl
    | cons c₂ cs'' =>
      cases cs'' with
      | nil =>
        simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hnd
        have hc : c < m ∧ c₂ < m ∧ t < m ∧ c ≠ c₂ ∧ c ≠ t ∧ c₂ ≠ t :=
          ⟨hlt c (by simp), hlt c₂ (by simp), hlt t (by simp),
            hnd.2.1.1, Ne.symm hnd.1.1, Ne.symm hnd.1.2.1⟩
        simp only [gateCodeToDQPGate, DQPGate.toPlacedGate_toffoli, GateCode.toPlacedGate?]
        split_ifs
        congr 1; congr 1; ext i; fin_cases i <;> rfl
      | cons _ _ =>
        simp [List.length_cons] at hlen

theorem dqpGate_eval_gateCode_ket {m : ℕ} {g : GateCode} (h₁ : g.1 = false)
    (h₂ : GateCode.WellFormed m g) (x : Fin m → Bool) :
    (gateCodeToDQPGate g).eval m (ket x) = ket (classicalStep g x) := by
  obtain ⟨pg, hpg, hket⟩ := exists_toPlacedGate?_eval_ket h₁ h₂
  rw [DQPGate.eval_eq, dqpGate_toPlacedGate_eq h₁ h₂, hpg]
  exact hket x

/-- Exact `stateAt` evaluation of `codesToDQPGates gs` after `gs.length` steps on a basis ket. -/
theorem stateAt_codesToDQPGates_ket {m : ℕ} {gs : List GateCode} (h : IsClassical m gs)
    (x : Fin m → Bool) :
    stateAt m (codesToDQPGates gs) (ket x) gs.length = ket (classicalRun gs x) := by
  have haux : ∀ (gs : List GateCode), IsClassical m gs →
      ∀ (k : ℕ) (hk : k ≤ gs.length) (x : Fin m → Bool),
        stateAt m (codesToDQPGates gs) (ket x) k = ket (classicalRun (gs.take k) x) := by
    intro gs hgs k
    induction k with
    | zero => intro _ x; simp [stateAt_zero]
    | succ k ih =>
      intro hk x
      have hlt : k < gs.length := by omega
      have hget : (codesToDQPGates gs)[k]? = some (gateCodeToDQPGate (gs[k]'hlt)) := by
        simp [codesToDQPGates, hlt]
      simp only [stateAt_succ, hget, ih (by omega) x]
      have hg := hgs (gs[k]'hlt) (List.getElem_mem hlt)
      rw [dqpGate_eval_gateCode_ket hg.1 hg.2, List.take_succ_eq_append_getElem hlt,
        classicalRun_append, classicalRun_cons, classicalRun_nil]
  simpa using haux gs h gs.length le_rfl x

/-- `codesToDQPGates` is computable in polynomial time. -/
theorem computableInPolyTime_codesToDQPGates {γ : Type} {enc : γ ↪ List Bool}
    {fgs : γ → List GateCode} (hgs : ComputableInPolyTime fgs enc (encList encGateCode)) :
    ComputableInPolyTime (fun a => codesToDQPGates (fgs a)) enc (encList encDQPGate) := by
  have hgate : ComputableInPolyTime gateCodeToDQPGate encGateCode encDQPGate := by
    have ht : ComputableInPolyTime (fun g : GateCode => g.2.1) encGateCode encUnary :=
      (fst encUnary (encList encUnary)).comp (snd encBool (encPair encUnary (encList encUnary)))
    have hcs : ComputableInPolyTime (fun g : GateCode => g.2.2) encGateCode (encList encUnary) :=
      (snd encUnary (encList encUnary)).comp (snd encBool (encPair encUnary (encList encUnary)))
    have hlen : ComputableInPolyTime (fun g : GateCode => g.2.2.length) encGateCode encUnary :=
      (length_list encUnary).comp hcs
    have hc0 : ComputableInPolyTime (fun g : GateCode => g.2.2.getD 0 0) encGateCode encUnary :=
      listGetDWithInput hcs (const 0) 0
    have hc1 : ComputableInPolyTime (fun g : GateCode => g.2.2.getD 1 0) encGateCode encUnary :=
      listGetDWithInput hcs (const 1) 0
    have haux : ComputableInPolyTime (fun g : GateCode => encDQPGateAux (gateCodeToDQPGate g))
        encGateCode (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) := by
      let z0 : ComputableInPolyTime (fun _ : GateCode => (0 : ℕ)) encGateCode encUnary := const 0
      let z1 : ComputableInPolyTime (fun _ : GateCode => (1 : ℕ)) encGateCode encUnary := const 1
      let z2 : ComputableInPolyTime (fun _ : GateCode => (2 : ℕ)) encGateCode encUnary := const 2
      have hbr0 := z0.prod (ht.prod (z0.prod z0))
      have hbr1 := z1.prod (hc0.prod (ht.prod z0))
      have hbr2 := z2.prod (hc0.prod (hc1.prod ht))
      have hcomb := (unary_beq hlen z0).ite' hbr0
        ((unary_beq hlen z1).ite' hbr1 ((unary_beq hlen z2).ite' hbr2 hbr0))
      refine hcomb.of_enc_eq fun g => congrArg _ ?_
      rcases g with ⟨b, t, cs⟩
      cases cs with
      | nil => rfl
      | cons c₁ cs' =>
        cases cs' with
        | nil => rfl
        | cons c₂ cs'' =>
          cases cs'' with
          | nil => rfl
          | cons c₃ cs''' => simp [gateCodeToDQPGate, encDQPGateAux_not]
    exact haux.of_enc_eq fun _ => rfl
  exact mapWithInput hgs (hgate.comp (snd _ _))

end Papers.arxiv_2403_02543
