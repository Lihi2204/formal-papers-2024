module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Optimal prefix-suffix
   queries with applications", arXiv:2411.03784, https://arxiv.org/abs/2411.03784. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03784.WordRAM.KMP
public import Papers.arxiv_2411_03784.WordRAM.ZArray

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Linear-Time Word-RAM Prefix-Suffix Data Structure

This module constructs the `O(n)`-time, `O(n)`-space Word-RAM `PrefSuf` data structure used both
for Regime 1 (`τ < 3`) of Theorem 1 (`arXiv:2411.03784`, `main.tex:55-58`) and as the pattern
preprocessing component of Theorem 2 (`arXiv:2411.03784`, `main.tex:210-212`).

## Main definitions

* `Papers.arxiv_2411_03784.LinearPrefSufRep`: memory layout holding `|T|`, `minPeriod T`,
  `zFunction T`, and `zFunction T.reverse` in `[dsBase, dsBase + 3 * |T| + 2)`.
* `Papers.arxiv_2411_03784.linearPrefSufBuildCode`: `O(|T|)`-time Word-RAM preprocessing.
* `Papers.arxiv_2411_03784.linearPrefSufQueryCode`: `O(1)`-time Word-RAM `PrefSuf(i, j)` query.

## Main results

* `Papers.arxiv_2411_03784.linearPrefSufBuildCode_exec`: constructs `LinearPrefSufRep` within
  `150 * |T| + 60` instructions using `3 * |T| + 2` words.
* `Papers.arxiv_2411_03784.linearPrefSufQueryCode_exec`: answers `PrefSuf(i, j)` in at most `65`
  instructions without modifying memory.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP
open Cslib.Algorithms.Lean.ZFunction

/-- Memory representation predicate for the `O(n)`-space linear `PrefSuf` data structure of a
nonempty string `T` stored in `[dsBase, dsBase + 3 * |T| + 2)`:
* `mem[dsBase] = |T|`,
* `mem[dsBase + 1] = minPeriod T`,
* `mem[dsBase + 2 .. dsBase + 2 + |T|)` holds `zFunction T`,
* `mem[dsBase + 2 + |T| .. dsBase + 2 + 2 * |T|)` holds `zFunction T.reverse`. -/
@[expose] def LinearPrefSufRep (dsBase : ℕ) (T : List ℕ) (mem : ℕ → ℕ) : Prop :=
  0 < T.length ∧
  mem dsBase = T.length ∧
  mem (dsBase + 1) = minPeriod T ∧
  Block.HoldsList (dsBase + 2) (zFunction T) mem ∧
  Block.HoldsList (dsBase + 2 + T.length) (zFunction T.reverse) mem

namespace LinPSReg

/-- Input: unpacked string `T` base address (build) / query `i` (query). -/
abbrev arg0 : Fin 18 := 0
/-- Input: string length `n` (build) / query `j` (query). -/
abbrev arg1 : Fin 18 := 1
/-- Input: data structure base address `dsBase`. -/
abbrev dsBase : Fin 18 := 2
/-- Query output `CompactAP.start`. -/
abbrev outStart : Fin 18 := 3
/-- Query output `CompactAP.step`. -/
abbrev outStep : Fin 18 := 4
/-- Query output `CompactAP.count`. -/
abbrev outCount : Fin 18 := 5
private abbrev rN : Fin 18 := 6
private abbrev rP : Fin 18 := 7
private abbrev rZFwd : Fin 18 := 8
private abbrev rZRev : Fin 18 := 9
private abbrev rTmp0 : Fin 18 := 10
private abbrev rTmp1 : Fin 18 := 11
private abbrev rTmp2 : Fin 18 := 12
private abbrev rTmp3 : Fin 18 := 13
private abbrev rTmp4 : Fin 18 := 14
private abbrev rTmp5 : Fin 18 := 15
private abbrev rTmp6 : Fin 18 := 16
private abbrev rTmp7 : Fin 18 := 17

end LinPSReg

private def linBuildZMap (r : Fin 14) : Fin 18 :=
  match r.val with
  | 0 => LinPSReg.rTmp0
  | 1 => LinPSReg.rN
  | 2 => LinPSReg.rTmp1
  | 3 => LinPSReg.rTmp2
  | 4 => LinPSReg.rTmp3
  | 5 => LinPSReg.rTmp4
  | 6 => LinPSReg.rTmp5
  | 7 => LinPSReg.rTmp6
  | 8 => LinPSReg.rTmp7
  | 9 => LinPSReg.outStart
  | 10 => LinPSReg.outStep
  | 11 => LinPSReg.outCount
  | 12 => LinPSReg.rZFwd
  | _ => LinPSReg.rZRev

private def linBuildKmpMap (r : Fin 12) : Fin 18 :=
  match r.val with
  | 0 => LinPSReg.arg0
  | 1 => LinPSReg.rN
  | 2 => LinPSReg.rTmp1
  | 3 => LinPSReg.rTmp2
  | 4 => LinPSReg.rTmp3
  | 5 => LinPSReg.rTmp4
  | 6 => LinPSReg.rTmp5
  | 7 => LinPSReg.rTmp6
  | 8 => LinPSReg.rTmp7
  | 9 => LinPSReg.outStart
  | 10 => LinPSReg.outStep
  | _ => LinPSReg.outCount

private def linBuildRevMap (r : Fin 8) : Fin 18 :=
  match r.val with
  | 0 => LinPSReg.arg0
  | 1 => LinPSReg.rTmp1
  | 2 => LinPSReg.rN
  | 3 => LinPSReg.rTmp2
  | 4 => LinPSReg.rTmp3
  | 5 => LinPSReg.rTmp4
  | 6 => LinPSReg.rTmp5
  | _ => LinPSReg.rTmp6

private def linQueryValMap (r : Fin 12) : Fin 18 :=
  match r.val with
  | 0 => LinPSReg.rN
  | 1 => LinPSReg.rP
  | 2 => LinPSReg.rZFwd
  | 3 => LinPSReg.rZRev
  | 4 => LinPSReg.arg0
  | 5 => LinPSReg.arg1
  | 6 => LinPSReg.outStart
  | 7 => LinPSReg.outStep
  | 8 => LinPSReg.outCount
  | 9 => LinPSReg.rTmp0
  | 10 => LinPSReg.rTmp1
  | _ => LinPSReg.rTmp2

private theorem linBuildZMap_inj : linBuildZMap.Injective := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
private theorem linBuildKmpMap_inj : linBuildKmpMap.Injective := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
private theorem linBuildRevMap_inj : linBuildRevMap.Injective := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
private theorem linQueryValMap_inj : linQueryValMap.Injective := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private theorem linBuildKmpMap_ne_arg1 (j : Fin 12) : linBuildKmpMap j ≠ LinPSReg.arg1 := by
  fin_cases j <;> decide
private theorem linBuildKmpMap_ne_dsBase (j : Fin 12) : linBuildKmpMap j ≠ LinPSReg.dsBase := by
  fin_cases j <;> decide
private theorem linBuildZMap_ne_arg0 (j : Fin 14) : linBuildZMap j ≠ LinPSReg.arg0 := by
  fin_cases j <;> decide
private theorem linBuildZMap_ne_arg1 (j : Fin 14) : linBuildZMap j ≠ LinPSReg.arg1 := by
  fin_cases j <;> decide
private theorem linBuildZMap_ne_dsBase (j : Fin 14) : linBuildZMap j ≠ LinPSReg.dsBase := by
  fin_cases j <;> decide
private theorem linBuildRevMap_ne_arg1 (j : Fin 8) : linBuildRevMap j ≠ LinPSReg.arg1 := by
  fin_cases j <;> decide
private theorem linBuildRevMap_ne_dsBase (j : Fin 8) : linBuildRevMap j ≠ LinPSReg.dsBase := by
  fin_cases j <;> decide
private theorem linQueryValMap_ne_dsBase (j : Fin 12) : linQueryValMap j ≠ LinPSReg.dsBase := by
  fin_cases j <;> decide

private def linearPrefSufBuildKmpCode : Code .standard 18 :=
  open LinPSReg in
  .seq (ram[
      rN ← arg1;
      *dsBase ← rN;
      rTmp0 ← #2;
      rTmp1 ← dsBase + rTmp0;
      rTmp1 ← rTmp1 + rN;
      rTmp1 ← rTmp1 + rN ])
    (kmpPrefixCode.rename linBuildKmpMap)

private def linearPrefSufBuildZFwdCode : Code .standard 18 :=
  open LinPSReg in
  .seq (ram[
      rTmp0 ← #1;
      rTmp2 ← rN - rTmp0;
      rTmp2 ← rTmp1 + rTmp2;
      rTmp2 ← *rTmp2;
      rP ← rN - rTmp2 ])
    (.seq (ram[
        rTmp2 ← dsBase + rTmp0;
        *rTmp2 ← rP;
        rTmp0 ← arg0;
        rTmp2 ← #2;
        rTmp1 ← dsBase + rTmp2 ])
      (zArrayCode.rename linBuildZMap))

private def linearPrefSufBuildFwdCode : Code .standard 18 :=
  .seq linearPrefSufBuildKmpCode linearPrefSufBuildZFwdCode

private def linearPrefSufBuildRevCode : Code .standard 18 :=
  open LinPSReg in
  .seq (ram[
      rTmp2 ← #2;
      rTmp1 ← dsBase + rTmp2;
      rTmp1 ← rTmp1 + rN;
      rTmp1 ← rTmp1 + rN ])
    (.seq (reverseCopyCode.rename linBuildRevMap)
      (.seq (ram[
          rTmp0 ← rTmp1;
          rTmp2 ← #2;
          rTmp1 ← dsBase + rTmp2;
          rTmp1 ← rTmp1 + rN ])
        (zArrayCode.rename linBuildZMap)))

/-- Linear-time Word-RAM preprocessing for `PrefSuf`: given unpacked nonempty `T` at
`[arg0, arg0 + arg1)`, builds `LinearPrefSufRep dsBase T` in `[dsBase, dsBase + 3 * |T| + 2)`. -/
def linearPrefSufBuildCode : Code .standard 18 :=
  .seq linearPrefSufBuildFwdCode linearPrefSufBuildRevCode

/-- `O(1)`-time Word-RAM query for `PrefSuf(i, j)` on a `LinearPrefSufRep` data structure:
given `i = arg0`, `j = arg1`, `dsBase`, writes `(start, step, count)` into
`(outStart, outStep, outCount)` without modifying memory. -/
def linearPrefSufQueryCode : Code .standard 18 :=
  open LinPSReg in
  .seq (ram[
      rN ← *dsBase;
      rTmp0 ← #1;
      rTmp1 ← dsBase + rTmp0;
      rP ← *rTmp1;
      rZFwd ← #0;
      rZRev ← #0;
      if arg0 < arg1 then [
        rTmp2 ← #0
      ] else [
        rTmp2 ← arg0 - arg1;
        rTmp2 ← rTmp2 + rTmp0;
        if rTmp2 < rN then [
          rTmp1 ← #2;
          rTmp1 ← dsBase + rTmp1;
          rTmp0 ← rTmp1 + rTmp2;
          rZFwd ← *rTmp0;
          rTmp0 ← rTmp1 + rN;
          rTmp0 ← rTmp0 + rTmp2;
          rZRev ← *rTmp0
        ] else [
          rTmp2 ← #0
        ]
      ] ])
    (prefSufFromValuesCode.rename linQueryValMap)

private theorem linearPrefSufBuildKmpCode_exec {w : ℕ} (T : List ℕ) (hT_pos : 0 < T.length)
    (x : Data 18)
    (hlen : x.regs LinPSReg.arg1 = T.length)
    (hf_T : Fits w (x.regs LinPSReg.arg0 + T.length))
    (hf_ds : Fits w (x.regs LinPSReg.dsBase + 3 * T.length + 2))
    (hT : Block.HoldsList (x.regs LinPSReg.arg0) T x.mem)
    (hdisj : x.regs LinPSReg.arg0 + T.length ≤ x.regs LinPSReg.dsBase ∨
             x.regs LinPSReg.dsBase + 3 * T.length + 2 ≤ x.regs LinPSReg.arg0) :
    let db := x.regs LinPSReg.dsBase
    let n := T.length
    ∃ x₂, ExecWithin w linearPrefSufBuildKmpCode x x₂ (36 * n + 20) ∧
      x₂.mem db = n ∧
      Block.HoldsList (db + 2 + n + n) (computePrefix T.toArray).toList x₂.mem ∧
      (∀ a, a ≠ db ∧ (a < db + 2 + n + n ∨ db + 2 + n + n + n ≤ a) → x₂.mem a = x.mem a) ∧
      x₂.regs LinPSReg.arg0 = x.regs LinPSReg.arg0 ∧
      x₂.regs LinPSReg.arg1 = n ∧
      x₂.regs LinPSReg.dsBase = db ∧
      x₂.regs LinPSReg.rN = n ∧
      x₂.regs LinPSReg.rTmp1 = db + 2 + n + n := by
  set tb := x.regs LinPSReg.arg0
  set db := x.regs LinPSReg.dsBase
  set n := T.length
  have hf2 : Fits w 2 := hf_ds.of_le (by omega)
  have hf_db2 : Fits w (db + 2) := hf_ds.of_le (by omega)
  have hf_db2n : Fits w (db + 2 + n) := hf_ds.of_le (by omega)
  have hf_db2nn : Fits w (db + 2 + n + n) := hf_ds.of_le (by omega)
  have hf_db2nnn : Fits w (db + 2 + n + n + n) := hf_ds.of_le (by omega)
  have hp1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      LinPSReg.rN ← LinPSReg.arg1;
      *LinPSReg.dsBase ← LinPSReg.rN;
      LinPSReg.rTmp0 ← #2;
      LinPSReg.rTmp1 ← LinPSReg.dsBase + LinPSReg.rTmp0;
      LinPSReg.rTmp1 ← LinPSReg.rTmp1 + LinPSReg.rN;
      LinPSReg.rTmp1 ← LinPSReg.rTmp1 + LinPSReg.rN ]) x x₁ 6 ∧
      x₁.regs LinPSReg.arg0 = tb ∧ x₁.regs LinPSReg.arg1 = n ∧ x₁.regs LinPSReg.dsBase = db ∧
      x₁.regs LinPSReg.rN = n ∧ x₁.regs LinPSReg.rTmp1 = db + 2 + n + n ∧
      x₁.mem db = n ∧
      (∀ a, a ≠ db → x₁.mem a = x.mem a) := by
    refine WP.exists_execWithin ?_
    wram_exec [hlen, hf2, hf_db2, hf_db2n, hf_db2nn]
    refine ⟨by wram_simp [tb], by wram_simp [hlen], by wram_simp [db], by wram_simp [hlen],
      by wram_simp [db, hlen], by wram_simp [hlen],
      fun a ha ↦ by wram_simp [Function.update_of_ne ha]⟩
  obtain ⟨x₁, he1, hx₁_0, hx₁_1, hx₁_db, hx₁_n, hx₁_t1, hx₁_mdb, hx₁_mfr⟩ := hp1
  have hT_x₁ : Block.HoldsList tb T x₁.mem :=
    hT.frame fun a ha1 ha2 ↦ hx₁_mfr a (by omega)
  obtain ⟨x₂, he2, ⟨hx₂_pi, hx₂_mfr, hx₂_kfr⟩, hx₂_rfr⟩ :=
    ExecWithin.rename_post linBuildKmpMap_inj (kmpPrefixCode_exec T hT_pos (x₁.comap linBuildKmpMap)
      (by change x₁.regs LinPSReg.rN = T.length; exact hx₁_n)
      (by change Fits w (x₁.regs LinPSReg.arg0 + T.length); rwa [hx₁_0])
      (by change Fits w (x₁.regs LinPSReg.rTmp1 + T.length); rwa [hx₁_t1])
      (by change Block.HoldsList (x₁.regs LinPSReg.arg0) T x₁.mem; rwa [hx₁_0])
      (by
        change x₁.regs LinPSReg.arg0 + T.length ≤ x₁.regs LinPSReg.rTmp1 ∨
          x₁.regs LinPSReg.rTmp1 + T.length ≤ x₁.regs LinPSReg.arg0
        rw [hx₁_0, hx₁_t1]; omega))
  change Block.HoldsList (x₁.regs LinPSReg.rTmp1) _ x₂.mem at hx₂_pi
  change ∀ a, a < x₁.regs LinPSReg.rTmp1 ∨ x₁.regs LinPSReg.rTmp1 + T.length ≤ a →
    x₂.mem a = x₁.mem a at hx₂_mfr
  rw [hx₁_t1] at hx₂_pi hx₂_mfr
  refine ⟨x₂, (he1.seq he2).mono (by omega), (hx₂_mfr db (by omega)).trans hx₁_mdb, hx₂_pi,
    fun a ⟨h1, h2⟩ ↦ (hx₂_mfr a h2).trans (hx₁_mfr a h1),
    (show x₂.regs LinPSReg.arg0 = x₁.regs LinPSReg.arg0 from
      hx₂_kfr KmpReg.patBase (by decide)).trans hx₁_0,
    (hx₂_rfr LinPSReg.arg1 linBuildKmpMap_ne_arg1).trans hx₁_1,
    (hx₂_rfr LinPSReg.dsBase linBuildKmpMap_ne_dsBase).trans hx₁_db,
    (show x₂.regs LinPSReg.rN = x₁.regs LinPSReg.rN from
      hx₂_kfr KmpReg.patLen (by decide)).trans hx₁_n,
    (show x₂.regs LinPSReg.rTmp1 = x₁.regs LinPSReg.rTmp1 from
      hx₂_kfr KmpReg.piBase (by decide)).trans hx₁_t1⟩

private theorem linearPrefSufBuildZFwdCode_exec {w : ℕ} (T : List ℕ) (hT_pos : 0 < T.length)
    (x₂ : Data 18)
    (hx₂_1 : x₂.regs LinPSReg.arg1 = T.length)
    (hx₂_n : x₂.regs LinPSReg.rN = T.length)
    (hx₂_t1 : x₂.regs LinPSReg.rTmp1 = x₂.regs LinPSReg.dsBase + 2 + T.length + T.length)
    (hx₂_mdb : x₂.mem (x₂.regs LinPSReg.dsBase) = T.length)
    (hx₂_pi : Block.HoldsList (x₂.regs LinPSReg.dsBase + 2 + T.length + T.length)
      (computePrefix T.toArray).toList x₂.mem)
    (hT_x₂ : Block.HoldsList (x₂.regs LinPSReg.arg0) T x₂.mem)
    (hf_T : Fits w (x₂.regs LinPSReg.arg0 + T.length))
    (hf_ds : Fits w (x₂.regs LinPSReg.dsBase + 3 * T.length + 2))
    (hdisj : x₂.regs LinPSReg.arg0 + T.length ≤ x₂.regs LinPSReg.dsBase ∨
             x₂.regs LinPSReg.dsBase + 3 * T.length + 2 ≤ x₂.regs LinPSReg.arg0) :
    let db := x₂.regs LinPSReg.dsBase
    let n := T.length
    ∃ x₄, ExecWithin w linearPrefSufBuildZFwdCode x₂ x₄ (45 * n + 20) ∧
      x₄.mem db = n ∧
      x₄.mem (db + 1) = minPeriod T ∧
      Block.HoldsList (db + 2) (zFunction T) x₄.mem ∧
      (∀ a, a ≠ db + 1 ∧ (a < db + 2 ∨ db + 2 + n ≤ a) → x₄.mem a = x₂.mem a) ∧
      x₄.regs LinPSReg.arg0 = x₂.regs LinPSReg.arg0 ∧
      x₄.regs LinPSReg.arg1 = n ∧
      x₄.regs LinPSReg.dsBase = db ∧
      x₄.regs LinPSReg.rN = n := by
  set tb := x₂.regs LinPSReg.arg0
  set db := x₂.regs LinPSReg.dsBase
  set n := T.length
  have hf1 : Fits w 1 := hf_ds.of_le (by omega)
  have hf2 : Fits w 2 := hf_ds.of_le (by omega)
  have hf_db1 : Fits w (db + 1) := hf_ds.of_le (by omega)
  have hf_db2 : Fits w (db + 2) := hf_ds.of_le (by omega)
  have hf_db2n : Fits w (db + 2 + n) := hf_ds.of_le (by omega)
  have hpi_last : x₂.mem (db + 2 + n + n + (n - 1)) = maxBorderLen T := by
    have hlt : n - 1 < (computePrefix T.toArray).toList.length := by
      simp only [Array.length_toList, computePrefix_size, List.size_toArray]; omega
    have hget := hx₂_pi.get (n - 1) hlt
    rw [Array.getElem_toList, getElem_computePrefix T.toArray (n - 1)
      (by simpa only [Array.length_toList] using hlt), List.toList_toArray,
      Nat.sub_add_cancel hT_pos] at hget
    simpa only [borderLen, n, List.take_length] using hget
  have hminp : n - maxBorderLen T = minPeriod T := by
    have := minPeriod_add_maxBorderLen T
    omega
  have hf_nm1 : Fits w (n - 1) := hf_ds.of_le (by omega)
  have hf_pilast : Fits w (db + 2 + n + n + (n - 1)) := hf_ds.of_le (by omega)
  have hf_mp : Fits w (minPeriod T) := hf_ds.of_le (by have := minPeriod_add_maxBorderLen T; omega)
  have hp3a : ∃ x₃a, ExecWithin (B := .standard) w (ram[
      LinPSReg.rTmp0 ← #1;
      LinPSReg.rTmp2 ← LinPSReg.rN - LinPSReg.rTmp0;
      LinPSReg.rTmp2 ← LinPSReg.rTmp1 + LinPSReg.rTmp2;
      LinPSReg.rTmp2 ← *LinPSReg.rTmp2;
      LinPSReg.rP ← LinPSReg.rN - LinPSReg.rTmp2 ]) x₂ x₃a 5 ∧
      x₃a.regs LinPSReg.arg0 = tb ∧ x₃a.regs LinPSReg.arg1 = n ∧ x₃a.regs LinPSReg.dsBase = db ∧
      x₃a.regs LinPSReg.rN = n ∧ x₃a.regs LinPSReg.rTmp0 = 1 ∧
      x₃a.regs LinPSReg.rP = minPeriod T ∧ x₃a.mem = x₂.mem := by
    clear hx₂_pi hT_x₂
    refine WP.exists_execWithin ?_
    wram_exec [hx₂_n, hx₂_t1, hpi_last, hminp, hf1, hf_nm1, hf_pilast, hf_mp]
    exact ⟨by wram_simp [tb], by wram_simp [hx₂_1], by wram_simp [db],
      by wram_simp [hx₂_n], by wram_simp, by wram_simp [hminp], rfl⟩
  obtain ⟨x₃a, he3a, hx₃a_0, hx₃a_1, hx₃a_db, hx₃a_n, hx₃a_t0, hx₃a_p, hx₃a_mem⟩ := hp3a
  have hp3b : ∃ x₃, ExecWithin (B := .standard) w (ram[
      LinPSReg.rTmp2 ← LinPSReg.dsBase + LinPSReg.rTmp0;
      *LinPSReg.rTmp2 ← LinPSReg.rP;
      LinPSReg.rTmp0 ← LinPSReg.arg0;
      LinPSReg.rTmp2 ← #2;
      LinPSReg.rTmp1 ← LinPSReg.dsBase + LinPSReg.rTmp2 ]) x₃a x₃ 5 ∧
      x₃.regs LinPSReg.arg0 = tb ∧ x₃.regs LinPSReg.arg1 = n ∧ x₃.regs LinPSReg.dsBase = db ∧
      x₃.regs LinPSReg.rN = n ∧ x₃.regs LinPSReg.rTmp0 = tb ∧
      x₃.regs LinPSReg.rTmp1 = db + 2 ∧
      x₃.mem db = n ∧ x₃.mem (db + 1) = minPeriod T ∧
      (∀ a, a ≠ db + 1 → x₃.mem a = x₂.mem a) := by
    clear he3a hx₂_pi hT_x₂
    refine WP.exists_execWithin ?_
    wram_exec [hx₃a_0, hx₃a_db, hx₃a_t0, hx₃a_p, hf2, hf_db1, hf_db2]
    refine ⟨by wram_simp [hx₃a_0], by wram_simp [hx₃a_1], by wram_simp [hx₃a_db],
      by wram_simp [hx₃a_n], by wram_simp [hx₃a_0], by wram_simp [hx₃a_db],
      by wram_simp [Function.update_of_ne (by omega : db ≠ db + 1), hx₃a_mem, hx₂_mdb],
      by wram_simp, fun a ha ↦ by wram_simp [Function.update_of_ne ha, hx₃a_mem]⟩
  obtain ⟨x₃, he3b, hx₃_0, hx₃_1, hx₃_db, hx₃_n, hx₃_t0, hx₃_t1, hx₃_mdb, hx₃_mp, hx₃_mfr⟩ := hp3b
  have hT_x₃ : Block.HoldsList tb T x₃.mem :=
    hT_x₂.frame fun a ha1 ha2 ↦ hx₃_mfr a (by omega)
  obtain ⟨x₄, he4, ⟨hx₄_z, hx₄_mfr, hx₄_zfr⟩, hx₄_rfr⟩ :=
    ExecWithin.rename_post linBuildZMap_inj (zArrayCode_exec T hT_pos (x₃.comap linBuildZMap)
      (by change x₃.regs LinPSReg.rN = T.length; exact hx₃_n)
      (by change Fits w (x₃.regs LinPSReg.rTmp0 + T.length); rwa [hx₃_t0])
      (by change Fits w (x₃.regs LinPSReg.rTmp1 + T.length); rwa [hx₃_t1])
      (by change Block.HoldsList (x₃.regs LinPSReg.rTmp0) T x₃.mem; rwa [hx₃_t0])
      (by
        change x₃.regs LinPSReg.rTmp0 + T.length ≤ x₃.regs LinPSReg.rTmp1 ∨
          x₃.regs LinPSReg.rTmp1 + T.length ≤ x₃.regs LinPSReg.rTmp0
        rw [hx₃_t0, hx₃_t1]; omega))
  change Block.HoldsList (x₃.regs LinPSReg.rTmp1) (zFunction T) x₄.mem at hx₄_z
  change ∀ a, a < x₃.regs LinPSReg.rTmp1 ∨ x₃.regs LinPSReg.rTmp1 + T.length ≤ a →
    x₄.mem a = x₃.mem a at hx₄_mfr
  rw [hx₃_t1] at hx₄_z hx₄_mfr
  refine ⟨x₄, (he3a.seq (he3b.seq he4)).mono (by omega),
    (hx₄_mfr db (by omega)).trans hx₃_mdb,
    (hx₄_mfr (db + 1) (by omega)).trans hx₃_mp,
    hx₄_z,
    fun a ⟨h1, h2⟩ ↦ (hx₄_mfr a h2).trans (hx₃_mfr a h1),
    (hx₄_rfr LinPSReg.arg0 linBuildZMap_ne_arg0).trans hx₃_0,
    (hx₄_rfr LinPSReg.arg1 linBuildZMap_ne_arg1).trans hx₃_1,
    (hx₄_rfr LinPSReg.dsBase linBuildZMap_ne_dsBase).trans hx₃_db,
    (show x₄.regs LinPSReg.rN = x₃.regs LinPSReg.rN from
      hx₄_zfr ZArrReg.sLen (by decide)).trans hx₃_n⟩

private theorem linearPrefSufBuildFwdCode_exec {w : ℕ} (T : List ℕ) (hT_pos : 0 < T.length)
    (x : Data 18)
    (hlen : x.regs LinPSReg.arg1 = T.length)
    (hf_T : Fits w (x.regs LinPSReg.arg0 + T.length))
    (hf_ds : Fits w (x.regs LinPSReg.dsBase + 3 * T.length + 2))
    (hT : Block.HoldsList (x.regs LinPSReg.arg0) T x.mem)
    (hdisj : x.regs LinPSReg.arg0 + T.length ≤ x.regs LinPSReg.dsBase ∨
             x.regs LinPSReg.dsBase + 3 * T.length + 2 ≤ x.regs LinPSReg.arg0) :
    let db := x.regs LinPSReg.dsBase
    ∃ y, ExecWithin w linearPrefSufBuildFwdCode x y (90 * T.length + 40) ∧
      y.mem db = T.length ∧
      y.mem (db + 1) = minPeriod T ∧
      Block.HoldsList (db + 2) (zFunction T) y.mem ∧
      (∀ a, a < db ∨ db + 3 * T.length + 2 ≤ a → y.mem a = x.mem a) ∧
      y.regs LinPSReg.arg0 = x.regs LinPSReg.arg0 ∧
      y.regs LinPSReg.arg1 = x.regs LinPSReg.arg1 ∧
      y.regs LinPSReg.dsBase = db ∧
      y.regs LinPSReg.rN = T.length := by
  obtain ⟨x₂, heA, hx₂_mdb, hx₂_pi, hx₂_mfr, hx₂_0, hx₂_1, hx₂_db, hx₂_rn, hx₂_t1⟩ :=
    linearPrefSufBuildKmpCode_exec T hT_pos x hlen hf_T hf_ds hT hdisj
  have hT_x₂ : Block.HoldsList (x₂.regs LinPSReg.arg0) T x₂.mem := by
    rw [hx₂_0]
    exact hT.frame fun a ha1 ha2 ↦ hx₂_mfr a (by omega)
  obtain ⟨x₄, heB, hx₄_mdb, hx₄_mp, hx₄_zf, hx₄_mfr, hx₄_0, hx₄_1, hx₄_db, hx₄_rn⟩ :=
    linearPrefSufBuildZFwdCode_exec T hT_pos x₂ hx₂_1 hx₂_rn (hx₂_db.symm ▸ hx₂_t1)
      (hx₂_db.symm ▸ hx₂_mdb) (hx₂_db.symm ▸ hx₂_pi) hT_x₂
      (hx₂_0.symm ▸ hf_T) (hx₂_db.symm ▸ hf_ds) (hx₂_0.symm ▸ hx₂_db.symm ▸ hdisj)
  rw [hx₂_db] at hx₄_mdb hx₄_mp hx₄_zf hx₄_mfr hx₄_db
  refine ⟨x₄, (heA.seq heB).mono (by omega), hx₄_mdb, hx₄_mp, hx₄_zf,
    fun a ha ↦ (hx₄_mfr a (by omega)).trans (hx₂_mfr a (by omega)),
    hx₄_0.trans hx₂_0, hx₄_1.trans hlen.symm, hx₄_db, hx₄_rn⟩

private theorem linearPrefSufBuildRevCode_exec {w : ℕ} (T : List ℕ) (hT_pos : 0 < T.length)
    (x₄ : Data 18)
    (hx₄_1 : x₄.regs LinPSReg.arg1 = T.length)
    (hx₄_n : x₄.regs LinPSReg.rN = T.length)
    (hf_T : Fits w (x₄.regs LinPSReg.arg0 + T.length))
    (hf_ds : Fits w (x₄.regs LinPSReg.dsBase + 3 * T.length + 2))
    (hT_x₄ : Block.HoldsList (x₄.regs LinPSReg.arg0) T x₄.mem)
    (hdisj : x₄.regs LinPSReg.arg0 + T.length ≤ x₄.regs LinPSReg.dsBase ∨
             x₄.regs LinPSReg.dsBase + 3 * T.length + 2 ≤ x₄.regs LinPSReg.arg0) :
    let db := x₄.regs LinPSReg.dsBase
    let n := T.length
    ∃ y, ExecWithin w linearPrefSufBuildRevCode x₄ y (60 * n + 20) ∧
      Block.HoldsList (db + 2 + n) (zFunction T.reverse) y.mem ∧
      (∀ a, a < db + 2 + n ∨ db + 3 * n + 2 ≤ a → y.mem a = x₄.mem a) ∧
      y.regs LinPSReg.arg0 = x₄.regs LinPSReg.arg0 ∧
      y.regs LinPSReg.arg1 = x₄.regs LinPSReg.arg1 ∧
      y.regs LinPSReg.dsBase = db := by
  set tb := x₄.regs LinPSReg.arg0
  set db := x₄.regs LinPSReg.dsBase
  set n := T.length
  have hf1 : Fits w 1 := hf_ds.of_le (by omega)
  have hf2 : Fits w 2 := hf_ds.of_le (by omega)
  have hf_db2 : Fits w (db + 2) := hf_ds.of_le (by omega)
  have hf_db2n : Fits w (db + 2 + n) := hf_ds.of_le (by omega)
  have hf_db2nn : Fits w (db + 2 + n + n) := hf_ds.of_le (by omega)
  have hf_db2nnn : Fits w (db + 2 + n + n + n) := hf_ds.of_le (by omega)
  -- Phase 5: set `rTmp1 = db + 2 + 2n`.
  have hp5 : ∃ x₅, ExecWithin (B := .standard) w (ram[
      LinPSReg.rTmp2 ← #2;
      LinPSReg.rTmp1 ← LinPSReg.dsBase + LinPSReg.rTmp2;
      LinPSReg.rTmp1 ← LinPSReg.rTmp1 + LinPSReg.rN;
      LinPSReg.rTmp1 ← LinPSReg.rTmp1 + LinPSReg.rN ]) x₄ x₅ 4 ∧
      x₅.regs LinPSReg.arg0 = tb ∧ x₅.regs LinPSReg.arg1 = n ∧ x₅.regs LinPSReg.dsBase = db ∧
      x₅.regs LinPSReg.rN = n ∧ x₅.regs LinPSReg.rTmp1 = db + 2 + n + n ∧
      x₅.mem = x₄.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hx₄_n, hf2, hf_db2, hf_db2n, hf_db2nn]
    exact ⟨by wram_simp [tb], by wram_simp [hx₄_1], by wram_simp [db],
      by wram_simp [hx₄_n], by wram_simp [db], rfl⟩
  obtain ⟨x₅, he5, hx₅_0, hx₅_1, hx₅_db, hx₅_n, hx₅_t1, hx₅_mem⟩ := hp5
  have hT_x₅ : Block.HoldsList tb T x₅.mem := hx₅_mem ▸ hT_x₄
  -- Phase 6: reverse copy `T` into `[db + 2 + 2n, db + 2 + 3n)`.
  obtain ⟨x₆, he6, ⟨hx₆_rev, hx₆_mfr, hx₆_kfr⟩, hx₆_rfr⟩ :=
    ExecWithin.rename_post linBuildRevMap_inj (reverseCopyCode_exec T (x₅.comap linBuildRevMap)
      (by change x₅.regs LinPSReg.rN = T.length; exact hx₅_n)
      (by change Fits w (x₅.regs LinPSReg.arg0 + T.length); rwa [hx₅_0])
      (by change Fits w (x₅.regs LinPSReg.rTmp1 + T.length); rwa [hx₅_t1])
      hf1 (by change Block.HoldsList (x₅.regs LinPSReg.arg0) T x₅.mem; rwa [hx₅_0])
      (by
        change x₅.regs LinPSReg.arg0 + T.length ≤ x₅.regs LinPSReg.rTmp1 ∨
          x₅.regs LinPSReg.rTmp1 + T.length ≤ x₅.regs LinPSReg.arg0
        rw [hx₅_0, hx₅_t1]; omega))
  change Block.HoldsList (x₅.regs LinPSReg.rTmp1) T.reverse x₆.mem at hx₆_rev
  change ∀ a, a < x₅.regs LinPSReg.rTmp1 ∨ x₅.regs LinPSReg.rTmp1 + T.length ≤ a →
    x₆.mem a = x₅.mem a at hx₆_mfr
  rw [hx₅_t1] at hx₆_rev hx₆_mfr
  have hx₆_0 : x₆.regs LinPSReg.arg0 = tb :=
    (show x₆.regs LinPSReg.arg0 = x₅.regs LinPSReg.arg0 from
      hx₆_kfr RevCopyReg.srcBase (by decide)).trans hx₅_0
  have hx₆_t1 : x₆.regs LinPSReg.rTmp1 = db + 2 + n + n :=
    (show x₆.regs LinPSReg.rTmp1 = x₅.regs LinPSReg.rTmp1 from
      hx₆_kfr RevCopyReg.dstBase (by decide)).trans hx₅_t1
  have hx₆_n : x₆.regs LinPSReg.rN = n :=
    (show x₆.regs LinPSReg.rN = x₅.regs LinPSReg.rN from
      hx₆_kfr RevCopyReg.len (by decide)).trans hx₅_n
  have hx₆_1 : x₆.regs LinPSReg.arg1 = n :=
    (hx₆_rfr LinPSReg.arg1 linBuildRevMap_ne_arg1).trans hx₅_1
  have hx₆_db : x₆.regs LinPSReg.dsBase = db :=
    (hx₆_rfr LinPSReg.dsBase linBuildRevMap_ne_dsBase).trans hx₅_db
  -- Phase 7: set `rTmp0 = db + 2 + 2n`, `rTmp1 = db + 2 + n`.
  have hp7 : ∃ x₇, ExecWithin (B := .standard) w (ram[
      LinPSReg.rTmp0 ← LinPSReg.rTmp1;
      LinPSReg.rTmp2 ← #2;
      LinPSReg.rTmp1 ← LinPSReg.dsBase + LinPSReg.rTmp2;
      LinPSReg.rTmp1 ← LinPSReg.rTmp1 + LinPSReg.rN ]) x₆ x₇ 4 ∧
      x₇.regs LinPSReg.arg0 = tb ∧ x₇.regs LinPSReg.arg1 = n ∧ x₇.regs LinPSReg.dsBase = db ∧
      x₇.regs LinPSReg.rN = n ∧ x₇.regs LinPSReg.rTmp0 = db + 2 + n + n ∧
      x₇.regs LinPSReg.rTmp1 = db + 2 + n ∧ x₇.mem = x₆.mem := by
    clear he5 he6 hx₆_rev hx₆_mfr hx₆_kfr hx₆_rfr hT_x₅ hT_x₄
    refine WP.exists_execWithin ?_
    wram_exec [hx₆_db, hx₆_n, hx₆_t1, hf2, hf_db2, hf_db2n]
    exact ⟨by wram_simp [hx₆_0], by wram_simp [hx₆_1], by wram_simp [hx₆_db],
      by wram_simp [hx₆_n], by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₇, he7, hx₇_0, hx₇_1, hx₇_db, hx₇_n, hx₇_t0, hx₇_t1, hx₇_mem⟩ := hp7
  -- Phase 8: Z-array of `T.reverse` in `[db + 2 + n, db + 2 + 2n)`.
  have hrev_len : T.reverse.length = n := List.length_reverse
  obtain ⟨y, he8, ⟨hy_zr, hy_mfr, _⟩, hy_rfr⟩ :=
    ExecWithin.rename_post linBuildZMap_inj (zArrayCode_exec T.reverse (by omega)
      (x₇.comap linBuildZMap)
      (by change x₇.regs LinPSReg.rN = T.reverse.length; rw [hrev_len]; exact hx₇_n)
      (by
        change Fits w (x₇.regs LinPSReg.rTmp0 + T.reverse.length)
        rw [hx₇_t0, hrev_len]; exact hf_db2nnn)
      (by
        change Fits w (x₇.regs LinPSReg.rTmp1 + T.reverse.length)
        rw [hx₇_t1, hrev_len]; exact hf_db2nn)
      (by change Block.HoldsList (x₇.regs LinPSReg.rTmp0) T.reverse x₇.mem; rwa [hx₇_t0, hx₇_mem])
      (by
        change x₇.regs LinPSReg.rTmp0 + T.reverse.length ≤ x₇.regs LinPSReg.rTmp1 ∨
          x₇.regs LinPSReg.rTmp1 + T.reverse.length ≤ x₇.regs LinPSReg.rTmp0
        rw [hx₇_t0, hx₇_t1, hrev_len]; omega))
  change Block.HoldsList (x₇.regs LinPSReg.rTmp1) (zFunction T.reverse) y.mem at hy_zr
  change ∀ a, a < x₇.regs LinPSReg.rTmp1 ∨ x₇.regs LinPSReg.rTmp1 + T.reverse.length ≤ a →
    y.mem a = x₇.mem a at hy_mfr
  rw [hx₇_t1] at hy_zr hy_mfr
  rw [hrev_len] at hy_mfr
  refine ⟨y, (he5.seq (he6.seq (he7.seq he8))).mono (by omega), hy_zr,
    fun a ha ↦ (hy_mfr a (by omega)).trans (hx₇_mem ▸ (hx₆_mfr a (by omega)).trans (hx₅_mem ▸ rfl)),
    (hy_rfr LinPSReg.arg0 linBuildZMap_ne_arg0).trans hx₇_0,
    ((hy_rfr LinPSReg.arg1 linBuildZMap_ne_arg1).trans hx₇_1).trans hx₄_1.symm,
    (hy_rfr LinPSReg.dsBase linBuildZMap_ne_dsBase).trans hx₇_db⟩

/-- `linearPrefSufBuildCode` constructs `LinearPrefSufRep dsBase T` within `150 * |T| + 60`
Word-RAM instructions using `3 * |T| + 2` words of memory `[dsBase, dsBase + 3 * |T| + 2)`,
preserving memory outside that block and preserving `arg0`, `arg1`, `dsBase`. -/
theorem linearPrefSufBuildCode_exec {w : ℕ} (T : List ℕ) (hT_pos : 0 < T.length) (x : Data 18)
    (hlen : x.regs LinPSReg.arg1 = T.length)
    (hf_T : Fits w (x.regs LinPSReg.arg0 + T.length))
    (hf_ds : Fits w (x.regs LinPSReg.dsBase + 3 * T.length + 2))
    (hT : Block.HoldsList (x.regs LinPSReg.arg0) T x.mem)
    (hdisj : x.regs LinPSReg.arg0 + T.length ≤ x.regs LinPSReg.dsBase ∨
             x.regs LinPSReg.dsBase + 3 * T.length + 2 ≤ x.regs LinPSReg.arg0) :
    ∃ y, ExecWithin w linearPrefSufBuildCode x y (150 * T.length + 60) ∧
      LinearPrefSufRep (x.regs LinPSReg.dsBase) T y.mem ∧
      (∀ a, a < x.regs LinPSReg.dsBase ∨ x.regs LinPSReg.dsBase + 3 * T.length + 2 ≤ a →
        y.mem a = x.mem a) ∧
      y.regs LinPSReg.arg0 = x.regs LinPSReg.arg0 ∧
      y.regs LinPSReg.arg1 = x.regs LinPSReg.arg1 ∧
      y.regs LinPSReg.dsBase = x.regs LinPSReg.dsBase := by
  obtain ⟨x₄, heFwd, hx₄_n_mem, hx₄_mp, hx₄_zf, hx₄_mfr, hx₄_0, hx₄_1, hx₄_db, hx₄_rn⟩ :=
    linearPrefSufBuildFwdCode_exec T hT_pos x hlen hf_T hf_ds hT hdisj
  have hT_x₄ : Block.HoldsList (x₄.regs LinPSReg.arg0) T x₄.mem := by
    rw [hx₄_0]
    exact hT.frame fun a ha1 ha2 ↦ hx₄_mfr a (by omega)
  obtain ⟨y, heRev, hy_zr, hy_mfr, hy_0, hy_1, hy_db⟩ :=
    linearPrefSufBuildRevCode_exec T hT_pos x₄ (hx₄_1.trans hlen) hx₄_rn
      (hx₄_0.symm ▸ hf_T) (hx₄_db.symm ▸ hf_ds) hT_x₄ (hx₄_0.symm ▸ hx₄_db.symm ▸ hdisj)
  rw [hx₄_db] at hy_zr hy_mfr hy_db
  have hzf_y : Block.HoldsList (x.regs LinPSReg.dsBase + 2) (zFunction T) y.mem :=
    hx₄_zf.frame fun a ha1 ha2 ↦ by
      rw [length_zFunction] at ha2
      exact hy_mfr a (by omega)
  refine ⟨y, (heFwd.seq heRev).mono (by omega),
    ⟨hT_pos, (hy_mfr _ (by omega)).trans hx₄_n_mem,
      (hy_mfr _ (by omega)).trans hx₄_mp, hzf_y, hy_zr⟩,
    fun a ha ↦ (hy_mfr a (by omega)).trans (hx₄_mfr a ha),
    hy_0.trans hx₄_0, hy_1.trans hx₄_1, hy_db⟩

/-- `linearPrefSufQueryCode` answers `PrefSuf(i, j)` in at most `70` Word-RAM instructions
without modifying memory, writing `(prefSufCompact T i j).{start, step, count}` into
`(outStart, outStep, outCount)`. -/
theorem linearPrefSufQueryCode_exec {w : ℕ} (T : List ℕ) (dsBase i j : ℕ) (x : Data 18)
    (hrep : LinearPrefSufRep dsBase T x.mem)
    (hdb : x.regs LinPSReg.dsBase = dsBase)
    (hi_reg : x.regs LinPSReg.arg0 = i)
    (hj_reg : x.regs LinPSReg.arg1 = j)
    (hi : i < T.length)
    (hj : j < T.length)
    (hf_ds : Fits w (dsBase + 3 * T.length + 2)) :
    let ap := prefSufCompact T i j
    ∃ y, ExecWithin w linearPrefSufQueryCode x y 70 ∧
      y.regs LinPSReg.outStart = ap.start ∧
      y.regs LinPSReg.outStep = ap.step ∧
      y.regs LinPSReg.outCount = ap.count ∧
      y.mem = x.mem ∧
      y.regs LinPSReg.arg0 = i ∧
      y.regs LinPSReg.arg1 = j ∧
      y.regs LinPSReg.dsBase = dsBase := by
  intro ap
  obtain ⟨hT_pos, hmn, hmp, hzf, hzr⟩ := hrep
  set n := T.length
  have hf0 : Fits w 0 := hf_ds.of_le (by omega)
  have hf1 : Fits w 1 := hf_ds.of_le (by omega)
  have hf2 : Fits w 2 := hf_ds.of_le (by omega)
  have hf_db1 : Fits w (dsBase + 1) := hf_ds.of_le (by omega)
  have hf_db2 : Fits w (dsBase + 2) := hf_ds.of_le (by omega)
  have hf_db2n : Fits w (dsBase + 2 + n) := hf_ds.of_le (by omega)
  have hf_ij : Fits w (i - j) := hf_ds.of_le (by omega)
  have hf_L : Fits w (i - j + 1) := hf_ds.of_le (by omega)
  -- Phase 1: load `n`, `p`, and (when `j ≤ i` and `i - j + 1 < n`) `Z(T)[L]` and `Z(T^R)[L]`.
  set zFwdVal := if j ≤ i ∧ i - j + 1 < n then List.lcpLen T (T.drop (i - j + 1)) else 0
  set zRevVal :=
    if j ≤ i ∧ i - j + 1 < n then List.lcpLen T.reverse (T.reverse.drop (i - j + 1)) else 0
  have hp1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      LinPSReg.rN ← *LinPSReg.dsBase;
      LinPSReg.rTmp0 ← #1;
      LinPSReg.rTmp1 ← LinPSReg.dsBase + LinPSReg.rTmp0;
      LinPSReg.rP ← *LinPSReg.rTmp1;
      LinPSReg.rZFwd ← #0;
      LinPSReg.rZRev ← #0;
      if LinPSReg.arg0 < LinPSReg.arg1 then [
        LinPSReg.rTmp2 ← #0
      ] else [
        LinPSReg.rTmp2 ← LinPSReg.arg0 - LinPSReg.arg1;
        LinPSReg.rTmp2 ← LinPSReg.rTmp2 + LinPSReg.rTmp0;
        if LinPSReg.rTmp2 < LinPSReg.rN then [
          LinPSReg.rTmp1 ← #2;
          LinPSReg.rTmp1 ← LinPSReg.dsBase + LinPSReg.rTmp1;
          LinPSReg.rTmp0 ← LinPSReg.rTmp1 + LinPSReg.rTmp2;
          LinPSReg.rZFwd ← *LinPSReg.rTmp0;
          LinPSReg.rTmp0 ← LinPSReg.rTmp1 + LinPSReg.rN;
          LinPSReg.rTmp0 ← LinPSReg.rTmp0 + LinPSReg.rTmp2;
          LinPSReg.rZRev ← *LinPSReg.rTmp0
        ] else [
          LinPSReg.rTmp2 ← #0
        ]
      ] ]) x x₁ 25 ∧
      x₁.regs LinPSReg.rN = n ∧
      x₁.regs LinPSReg.rP = minPeriod T ∧
      x₁.regs LinPSReg.rZFwd = zFwdVal ∧
      x₁.regs LinPSReg.rZRev = zRevVal ∧
      x₁.regs LinPSReg.arg0 = i ∧
      x₁.regs LinPSReg.arg1 = j ∧
      x₁.regs LinPSReg.dsBase = dsBase ∧
      x₁.mem = x.mem := by
    by_cases hij : i < j
    · refine WP.exists_execWithin ?_
      wram_exec [hdb, hi_reg, hj_reg, hmn, hmp, hij, hf0, hf1, hf_db1]
      refine ⟨by wram_simp, by wram_simp, ?_, ?_, by wram_simp [hi_reg],
        by wram_simp [hj_reg], by wram_simp [hdb], rfl⟩
      · wram_simp [zFwdVal]; split_ifs <;> omega
      · wram_simp [zRevVal]; split_ifs <;> omega
    · by_cases hLn : i - j + 1 < n
      · have hzf_read : x.mem (dsBase + 2 + (i - j + 1)) = List.lcpLen T (T.drop (i - j + 1)) := by
          have hlt : i - j + 1 < (zFunction T).length := by rw [length_zFunction]; exact hLn
          simpa only [getElem_zFunction] using hzf.get (i - j + 1) hlt
        have hzr_read : x.mem (dsBase + 2 + n + (i - j + 1)) =
            List.lcpLen T.reverse (T.reverse.drop (i - j + 1)) := by
          have hlt : i - j + 1 < (zFunction T.reverse).length := by
            rw [length_zFunction, List.length_reverse]; exact hLn
          simpa only [getElem_zFunction] using hzr.get (i - j + 1) hlt
        have hf_zf : Fits w (dsBase + 2 + (i - j + 1)) := hf_ds.of_le (by omega)
        have hf_zr : Fits w (dsBase + 2 + n + (i - j + 1)) := hf_ds.of_le (by omega)
        refine WP.exists_execWithin ?_
        wram_exec [hdb, hi_reg, hj_reg, hmn, hmp, hij, hLn, hzf_read, hzr_read, hf0, hf1, hf2,
          hf_db1, hf_db2, hf_db2n, hf_ij, hf_L, hf_zf, hf_zr]
        refine ⟨by wram_simp, by wram_simp, ?_, ?_, by wram_simp [hi_reg],
          by wram_simp [hj_reg], by wram_simp [hdb], rfl⟩
        · wram_simp [zFwdVal, show j ≤ i ∧ i - j + 1 < n by omega]
        · wram_simp [zRevVal, show j ≤ i ∧ i - j + 1 < n by omega]
      · refine WP.exists_execWithin ?_
        wram_exec [hdb, hi_reg, hj_reg, hmn, hmp, hij, hLn, hf0, hf1, hf_db1, hf_ij, hf_L]
        refine ⟨by wram_simp, by wram_simp, ?_, ?_, by wram_simp [hi_reg],
          by wram_simp [hj_reg], by wram_simp [hdb], rfl⟩
        · wram_simp [zFwdVal, hLn]
          simp only [and_false, ↓reduceIte]
        · wram_simp [zRevVal, hLn]
          simp only [and_false, ↓reduceIte]
  obtain ⟨x₁, he1, hx₁_n, hx₁_p, hx₁_zf, hx₁_zr, hx₁_i, hx₁_j, hx₁_db, hx₁_mem⟩ := hp1
  -- Phase 2: call `prefSufFromValuesCode`.
  have hmp_le : minPeriod T ≤ n := by have := minPeriod_add_maxBorderLen T; omega
  obtain ⟨y, he2, ⟨hy_st, hy_sp, hy_ct, hy_mem, hy_qfr⟩, hy_rfr⟩ :=
    ExecWithin.rename_post linQueryValMap_inj (prefSufFromValuesCode_exec (x₁.comap linQueryValMap)
      (by change Fits w (2 * x₁.regs LinPSReg.rN + 2); rw [hx₁_n]; exact hf_ds.of_le (by omega))
      (by change Fits w (2 * x₁.regs LinPSReg.rP + 2); rw [hx₁_p]; exact hf_ds.of_le (by omega))
      (by change Fits w (x₁.regs LinPSReg.arg0 + 2); rw [hx₁_i]; exact hf_ds.of_le (by omega)))
  change y.regs LinPSReg.outStart = (prefSufCompactFromValues (x₁.regs LinPSReg.rN)
    (x₁.regs LinPSReg.rP) (x₁.regs LinPSReg.rZFwd) (x₁.regs LinPSReg.rZRev)
    (x₁.regs LinPSReg.arg0) (x₁.regs LinPSReg.arg1)).start at hy_st
  change y.regs LinPSReg.outStep = (prefSufCompactFromValues (x₁.regs LinPSReg.rN)
    (x₁.regs LinPSReg.rP) (x₁.regs LinPSReg.rZFwd) (x₁.regs LinPSReg.rZRev)
    (x₁.regs LinPSReg.arg0) (x₁.regs LinPSReg.arg1)).step at hy_sp
  change y.regs LinPSReg.outCount = (prefSufCompactFromValues (x₁.regs LinPSReg.rN)
    (x₁.regs LinPSReg.rP) (x₁.regs LinPSReg.rZFwd) (x₁.regs LinPSReg.rZRev)
    (x₁.regs LinPSReg.arg0) (x₁.regs LinPSReg.arg1)).count at hy_ct
  change y.mem = x₁.mem at hy_mem
  rw [hx₁_n, hx₁_p, hx₁_zf, hx₁_zr, hx₁_i, hx₁_j] at hy_st hy_sp hy_ct
  have hap_eq : prefSufCompactFromValues n (minPeriod T) zFwdVal zRevVal i j = ap :=
    prefSufCompact_eq_fromValues_guarded T hi hj
  rw [hap_eq] at hy_st hy_sp hy_ct
  refine ⟨y, (he1.seq he2).mono (by omega), hy_st, hy_sp, hy_ct, hy_mem.trans hx₁_mem, ?_, ?_, ?_⟩
  · exact (show y.regs LinPSReg.arg0 = x₁.regs LinPSReg.arg0 from
      hy_qfr PrefSufValReg.rI (by decide)).trans hx₁_i
  · exact (show y.regs LinPSReg.arg1 = x₁.regs LinPSReg.arg1 from
      hy_qfr PrefSufValReg.rJ (by decide)).trans hx₁_j
  · exact (hy_rfr LinPSReg.dsBase linQueryValMap_ne_dsBase).trans hx₁_db

end Papers.arxiv_2411_03784
