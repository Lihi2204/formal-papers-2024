module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.SchonhageDense
public import CslibFrontier.Computability.WordRAM.ArrayNormalize
public import CslibFrontier.Computability.WordRAM.MemoryWindow.Dynamic
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Callable Dense Thin Rectangular Matrix Multiplication on the Word RAM

This module wraps `QueriedProduct.program false` at tensor depth `L = 10 * m` inside a
caller-safe, width-blind `Code .standard 170` subroutine using `MemoryWindow.dynamicCallBank`
and `ArrayNormalize`.

Given any caller-owned base address `b`, dynamic size parameter `S ≥ N + N ^ 2 + A + 2`, and
the row-major signed input block for an `(N × M) · (M × N)` integer product (`M ^ 10 ≤ N`,
`10 ^ 50 ≤ N`, entry bound `A`), `denseMatMulCode`:
1. executes `QueriedProduct.program false` inside the virtual-width window
   `[b, b + 2 ^ (128 * Nat.clog 2 S))` in `O(Nat.clog 2 S + (Nat.log 2 N + 1) ^ 2 * N ^ 2)` steps,
2. restores the original input block `[b, b + inputEnd)` so callers can reuse `X'` and queries
   across multiple blocks of `Y'`,
3. normalizes all `N ^ 2` exact signed output words at `outReg = b + outputBase`, and
4. preserves all memory outside `[b, b + 2 ^ (128 * Nat.clog 2 S))`.

## Main definitions

* `denseMatMulCode`: fixed 170-register standard-basis Word-RAM subroutine for dense thin
  rectangular integer matrix multiplication.
* `denseMatMulTime`: explicit worst-case step bound
  `517 * Nat.clog 2 S + 13000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2`.

## Main results

* `denseMatMulCode_not_readsWidth`: `denseMatMulCode` never reads the physical word width.
* `exec_denseMatMulCode`: complete execution, exact `Signed.encode ((X * Y) i j)` outputs,
  restored input prefix, and outside-window memory frame.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

namespace DenseMatMul

/-- Register bank (`0..162`) for `MemoryWindow.compile (QueriedProduct.program false)`. -/
@[expose] def winBank (i : Fin 163) : Fin 170 := ⟨i.val, by omega⟩

/-- Five-register scratch bank (`163..167`) for `MemoryWindow.dynamicCallBank`. -/
@[expose] def scratch (k : Fin 5) : Fin 170 := ⟨163 + k.val, by omega⟩

/-- Register holding the caller-supplied dynamic size parameter `S` (`163`). -/
abbrev sizeParam : Fin 170 := scratch 0

/-- Register holding the saved input span length during post-normalization (`164`). -/
abbrev savedInputLen : Fin 170 := scratch 1

/-- Register holding the saved query count during post-normalization (`165`). -/
abbrev savedQueryCount : Fin 170 := scratch 2

/-- Register holding the computed virtual window modulus `2 ^ (128 * clog₂ S)` (`166`). -/
abbrev savedModulus : Fin 170 := scratch 3

/-- Register holding the caller-supplied memory base `b` (`168`), preserved across the call. -/
abbrev baseReg : Fin 170 := 168

/-- Register receiving the absolute output pointer `b + outputBase` (`169`). -/
abbrev outReg : Fin 170 := 169

/-- Seven-register low bank (`0..6`) reused for `ArrayNormalize.program` after the call. -/
@[expose] def normalizeBank (k : Fin 7) : Fin 170 := ⟨k.val, by omega⟩

/-- Save absolute output pointer, input length, query count, and modulus into high registers
disjoint from `normalizeBank` (`0..6`). -/
@[expose] def saveMeta : Code .standard 170 :=
  .seq (.op (.bin .add outReg baseReg (winBank (QueriedProduct.Reg.output.castAdd 3)))) <|
  .seq (.op (.copy savedInputLen (winBank (QueriedProduct.Reg.inputSize.castAdd 3)))) <|
  .seq (.op (.copy savedQueryCount (winBank (QueriedProduct.Reg.queryCount.castAdd 3))))
       (.op (.copy savedModulus (winBank MemoryWindow.Reg.modulus)))

/-- Normalize `[b, b + inputEnd)` modulo `2 ^ w₀` so restored input words are exact. -/
@[expose] def restoreInput : Code .standard 170 :=
  .seq (.op (.copy (normalizeBank ArrayNormalize.base) baseReg)) <|
  .seq (.op (.copy (normalizeBank ArrayNormalize.length) savedInputLen)) <|
  .seq (.op (.copy (normalizeBank ArrayNormalize.modulus) savedModulus))
       (ArrayNormalize.program.rename normalizeBank)

/-- Normalize `[b + outputBase, b + outputBase + N ^ 2)` modulo `2 ^ w₀` so output words are
exact physical words. -/
@[expose] def normalizeOutput : Code .standard 170 :=
  .seq (.op (.copy (normalizeBank ArrayNormalize.base) outReg)) <|
  .seq (.op (.copy (normalizeBank ArrayNormalize.length) savedQueryCount)) <|
  .seq (.op (.copy (normalizeBank ArrayNormalize.modulus) savedModulus))
       (ArrayNormalize.program.rename normalizeBank)

/-- Complete callable dense thin rectangular matrix-multiplication subroutine. -/
@[expose] def code : Code .standard 170 :=
  .seq (MemoryWindow.dynamicCallBank winBank scratch baseReg 128 (QueriedProduct.program false)) <|
  .seq saveMeta <|
  .seq restoreInput normalizeOutput

/-- Explicit worst-case step bound for `DenseMatMul.code`. -/
@[expose] def timeBound (N S : ℕ) : ℕ :=
  517 * Nat.clog 2 S + 13000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2

/-- Closed-form equation for `DenseMatMul.timeBound`. -/
theorem timeBound_eq (N S : ℕ) :
    timeBound N S = 517 * Nat.clog 2 S + 13000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2 := by
  rfl

private theorem winBank_injective : Function.Injective winBank := by
  intro a b h
  exact Fin.ext (by simpa [winBank] using congrArg Fin.val h)

private theorem scratch_injective : Function.Injective scratch := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [scratch] at hv
  exact Fin.ext (by omega)

private theorem normalizeBank_injective : Function.Injective normalizeBank := by
  intro a b h
  exact Fin.ext (by simpa [normalizeBank] using congrArg Fin.val h)

private theorem arrayNormalize_not_readsWidth : ¬ArrayNormalize.program.ReadsWidth :=
  Code.not_readsWidth_of_readsWidthBool rfl

/-- `DenseMatMul.code` never reads the physical word width. -/
theorem not_readsWidth : ¬code.ReadsWidth := by
  have h1 := MemoryWindow.dynamicCallBank_not_readsWidth winBank scratch baseReg 128
    (QueriedProduct.not_readsWidth false)
  have h2 : ¬saveMeta.ReadsWidth := by
    simp [saveMeta, Code.ReadsWidth, Op.ReadsWidth, Op.bin]
  have h3 : ¬restoreInput.ReadsWidth := by
    simp [restoreInput, Code.ReadsWidth, Op.ReadsWidth, Code.readsWidth_rename,
      arrayNormalize_not_readsWidth]
  have h4 : ¬normalizeOutput.ReadsWidth := by
    simp [normalizeOutput, Code.ReadsWidth, Op.ReadsWidth, Code.readsWidth_rename,
      arrayNormalize_not_readsWidth]
  simp [code, Code.ReadsWidth, h1, h2, h3, h4]

private theorem spans_le_wordBudget (L m N Q : ℕ) :
    QueriedProduct.inputEnd m N Q ≤ QueriedProduct.outputBase L m N Q ∧
      QueriedProduct.outputBase L m N Q + Q ≤ QueriedProduct.memoryEnd L m N Q ∧
      QueriedProduct.memoryEnd L m N Q ≤ QueriedProduct.wordBudget L m N Q := by
  have hsep : QueriedProduct.inputEnd m N Q ≤ QueriedProduct.outputBase L m N Q := by
    unfold QueriedProduct.outputBase QueriedProduct.groupedBase QueriedProduct.originalBase
      QueriedProduct.codeBase QueriedProduct.offsetBase QueriedProduct.snapshotBase
    omega
  have hend : QueriedProduct.outputBase L m N Q + Q ≤ QueriedProduct.memoryEnd L m N Q := by
    unfold QueriedProduct.memoryEnd QueriedProduct.stampBase QueriedProduct.scratchBase
    have := Nat.zero_le (2 * (L + 1) * 10 ^ L)
    have := Nat.zero_le (10 ^ L)
    omega
  have hmem : QueriedProduct.memoryEnd L m N Q ≤ QueriedProduct.wordBudget L m N Q := by
    unfold QueriedProduct.wordBudget
    omega
  exact ⟨hsep, hend, hmem⟩

private theorem exec_saveMeta {W b o inpLen qCount M : ℕ} (x : Data 170)
    (hb : x.regs baseReg = b)
    (ho : x.regs (winBank (QueriedProduct.Reg.output.castAdd 3)) = o)
    (hi : x.regs (winBank (QueriedProduct.Reg.inputSize.castAdd 3)) = inpLen)
    (hq : x.regs (winBank (QueriedProduct.Reg.queryCount.castAdd 3)) = qCount)
    (hm : x.regs (winBank MemoryWindow.Reg.modulus) = M)
    (hfit : Fits W (b + o)) :
    ∃ y, ExecWithin W saveMeta x y 4 ∧
      y.mem = x.mem ∧
      y.regs baseReg = b ∧
      y.regs outReg = b + o ∧
      y.regs savedInputLen = inpLen ∧
      y.regs savedQueryCount = qCount ∧
      y.regs savedModulus = M := by
  refine WP.exists_execWithin ?_
  unfold saveMeta
  wram_exec [hb, ho, hi, hq, hm]
  exact ⟨rfl, by wram_simp [hb], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

private theorem exec_normSpan {W ptr len M : ℕ}
    (ptrReg lenReg : Fin 170) (hlen_hi : 7 ≤ lenReg.val)
    (x : Data 170) (hp : x.regs ptrReg = ptr) (hl : x.regs lenReg = len)
    (hm : x.regs savedModulus = M) (hM : 0 < M)
    (hfit : Fits W (ptr + len + M + 2)) :
    let prog : Code .standard 170 :=
      .seq (.op (.copy (normalizeBank ArrayNormalize.base) ptrReg)) <|
      .seq (.op (.copy (normalizeBank ArrayNormalize.length) lenReg)) <|
      .seq (.op (.copy (normalizeBank ArrayNormalize.modulus) savedModulus))
           (ArrayNormalize.program.rename normalizeBank)
    ∃ y, ExecWithin W prog x y (7 * len + 7) ∧
      y.mem = ArrayNormalize.normalizePrefix x.mem ptr M len ∧
      ∀ i : Fin 170, 7 ≤ i.val → y.regs i = x.regs i := by
  intro prog
  have h1 : ExecWithin (B := .standard) W
      (.op (.copy (normalizeBank ArrayNormalize.base) ptrReg))
      x (x.set (normalizeBank ArrayNormalize.base) ptr) 1 := by
    rw [← hp]; exact ExecWithin.copy
  let x1 := x.set (normalizeBank ArrayNormalize.base) ptr
  have h2 : ExecWithin (B := .standard) W
      (.op (.copy (normalizeBank ArrayNormalize.length) lenReg))
      x1 (x1.set (normalizeBank ArrayNormalize.length) len) 1 := by
    have hr : x1.regs lenReg = len := by
      have hne : lenReg ≠ normalizeBank ArrayNormalize.base := by
        intro h; have := congrArg Fin.val h; simp [normalizeBank, ArrayNormalize.base] at this
        omega
      simp [x1, Data.set, hne, hl]
    rw [← hr]; exact ExecWithin.copy
  let x2 := x1.set (normalizeBank ArrayNormalize.length) len
  have h3 : ExecWithin (B := .standard) W
      (.op (.copy (normalizeBank ArrayNormalize.modulus) savedModulus))
      x2 (x2.set (normalizeBank ArrayNormalize.modulus) M) 1 := by
    have hr : x2.regs savedModulus = M := by
      simp only [x2, x1, Data.set, savedModulus, scratch, normalizeBank, ArrayNormalize.base,
        ArrayNormalize.length]
      simpa [savedModulus, scratch] using hm
    rw [← hr]; exact ExecWithin.copy
  let x3 := x2.set (normalizeBank ArrayNormalize.modulus) M
  have h3_base : (x3.comap normalizeBank).regs ArrayNormalize.base = ptr := by
    simp [Data.comap, x3, x2, x1, Data.set, normalizeBank, ArrayNormalize.base,
      ArrayNormalize.length, ArrayNormalize.modulus]
  have h3_len : (x3.comap normalizeBank).regs ArrayNormalize.length = len := by
    simp [Data.comap, x3, x2, x1, Data.set, normalizeBank, ArrayNormalize.length,
      ArrayNormalize.modulus]
  have h3_mod : (x3.comap normalizeBank).regs ArrayNormalize.modulus = M := by
    simp [Data.comap, x3, x2, x1, Data.set, normalizeBank, ArrayNormalize.modulus]
  obtain ⟨y, hy, ⟨hymem, _, _, _⟩, hyframe⟩ := ExecWithin.rename_post normalizeBank_injective
    (ArrayNormalize.exec (x3.comap normalizeBank) h3_base h3_len h3_mod hM hfit)
  refine ⟨y, (h1.seq (h2.seq (h3.seq hy))).mono (by omega), hymem, fun i hi => ?_⟩
  have hni : ∀ j : Fin 7, normalizeBank j ≠ i := fun j hj => by
    have := congrArg Fin.val hj; simp [normalizeBank] at this; omega
  rw [hyframe i hni]
  have hne0 : i ≠ normalizeBank ArrayNormalize.base := (hni _).symm
  have hne1 : i ≠ normalizeBank ArrayNormalize.length := (hni _).symm
  have hne2 : i ≠ normalizeBank ArrayNormalize.modulus := (hni _).symm
  simp [x3, x2, x1, Data.set, hne0, hne1, hne2]

/-- **Callable dense thin rectangular matrix multiplication on the Word RAM**:
for any `X : Fin N → Fin M → ℤ` and `Y : Fin M → Fin N → ℤ` with `M ^ 10 ≤ N`, `10 ^ 50 ≤ N`,
entry bound `A`, and `N + N ^ 2 + A + 2 ≤ S`, executing `DenseMatMul.code` from a memory window
at base `b` containing `(Data.init (QueriedProduct.input false (10 * m) X' Y' (allPairs N))).mem`
runs in at most `DenseMatMul.timeBound N S` steps, sets `outReg = b + outputBase`, writes all
`N ^ 2` exact `Signed.encode ((X * Y) i j)` answers at `[outReg, outReg + N ^ 2)`, restores the
input block `[b, b + inputEnd)`, and preserves all memory outside
`[b, b + MemoryWindow.dynamicWindowSize 128 S)`. -/
theorem exec {W b N M A S : ℕ}
    (X : Matrix (Fin N) (Fin M) ℤ) (Y : Matrix (Fin M) (Fin N) ℤ)
    (hM : M ^ 10 ≤ N) (hN : 10 ^ 50 ≤ N)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hS : N + N ^ 2 + A + 2 ≤ S)
    (x : Data 170) (hb : x.regs baseReg = b) (hxS : x.regs sizeParam = S)
    (hfit : Fits W (b + 4 * MemoryWindow.dynamicWindowSize 128 S))
    (hinput : ∀ a < QueriedProduct.inputEnd (Nat.clog 4 M) N (N ^ 2),
      x.mem (b + a) =
        (State.init (QueriedProduct.input false (10 * Nat.clog 4 M)
          (padInnerLeft (D' := D (Nat.clog 4 M)) X)
          (padInnerRight (D' := D (Nat.clog 4 M)) Y) (allPairs N)) : State 160).data.mem a) :
    let m := Nat.clog 4 M
    ∃ y, ExecWithin W code x y (timeBound N S) ∧
      y.regs baseReg = b ∧
      y.regs outReg = b + QueriedProduct.outputBase (10 * m) m N (N ^ 2) ∧
      y.regs savedModulus = MemoryWindow.dynamicWindowSize 128 S ∧
      (∀ i j : Fin N,
        y.mem (b + QueriedProduct.outputBase (10 * m) m N (N ^ 2) + (i.val * N + j.val)) =
          Signed.encode ((X * Y) i j)) ∧
      (∀ a < QueriedProduct.inputEnd m N (N ^ 2), y.mem (b + a) = x.mem (b + a)) ∧
      (∀ a, a < b ∨ b + MemoryWindow.dynamicWindowSize 128 S ≤ a → y.mem a = x.mem a) := by
  intro m
  let X' := padInnerLeft (D' := D m) X
  let Y' := padInnerRight (D' := D m) Y
  let qs := allPairs N
  have hqs_len : qs.length = N ^ 2 := length_allPairs N
  obtain ⟨hMD, h10⟩ := ten_pow_clog_le_of_pow_ten_le hM hN
  have hA0 : (0 : ℤ) ≤ (A : ℤ) := Int.natCast_nonneg A
  have hX' := abs_padInnerLeft_le (D' := D m) hA0 hX
  have hY' := abs_padInnerRight_le (D' := D m) hA0 hY
  let w₀ := MemoryWindow.dynamicWidth 128 S
  let Mwin := MemoryWindow.dynamicWindowSize 128 S
  have hS2 : 2 ≤ S := by omega
  have hW₀ : QueriedProduct.admissionWidth (10 * m) m N qs.length A ≤ w₀ := by
    rw [hqs_len]
    exact (dense_admissionWidth_le h10).trans
      (Nat.mul_le_mul_left 128 (Nat.clog_mono_right 2 hS))
  obtain ⟨hw₀, hmag, hbudget⟩ := QueriedProduct.admission_bounds hW₀
  have htwo : w₀ - 2 + 2 = w₀ := by
    have := QueriedProduct.admissionWidth_pos (10 * m) m N qs.length A
    omega
  have hbudget' : Fits (w₀ - 2 + 2) (QueriedProduct.wordBudget (10 * m) m N qs.length) :=
    htwo.symm ▸ hbudget
  have hi : InputFits w₀ (QueriedProduct.input false (10 * m) X' Y' qs) :=
    htwo ▸ QueriedProduct.input_fits hw₀ (show m ≤ 10 * m by omega) false X' Y' qs
      hX' hY' hmag hbudget'
  have hqp_time : QueriedProduct.timeBound (show m ≤ 10 * m by omega) qs ≤
      4000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2 := by
    have ht := dense_timeBound_allPairs_le h10
    dsimp only [qs]
    omega
  obtain ⟨z, y1, hy1, y1match, ⟨zp, zv, zf⟩, y1mem_out, y1regs_out⟩ :=
    MemoryWindow.exec_dynamicCallBank (widthCoeff := 128) (S := S)
      (T := QueriedProduct.timeBound (show m ≤ 10 * m by omega) qs)
      winBank_injective scratch_injective
      (fun k => by intro h; have := congrArg Fin.val h; simp [scratch, baseReg] at this; omega)
      (by intro h; have := congrArg Fin.val h
          simp [winBank, MemoryWindow.Reg.base, scratch] at this)
      (by decide) hS2 (QueriedProduct.not_readsWidth false) x hb hxS hfit
      (Post := fun z =>
        QueriedProduct.Parameters (10 * m) m N qs.length z ∧
        (∀ i : Fin qs.length, z.mem (QueriedProduct.outputBase (10 * m) m N qs.length + i.val) =
          Signed.encode ((X' * Y') (qs.get i).1 (qs.get i).2)) ∧
        (∀ a < QueriedProduct.inputEnd m N qs.length,
          z.mem a = (State.init (QueriedProduct.input false (10 * m) X' Y' qs) :
            State 160).data.mem a))
      (fun v _ hvmem => by
        have hv_in : ∀ a, a < QueriedProduct.inputEnd m N qs.length →
            v.mem a = (State.init (QueriedProduct.input false (10 * m) X' Y' qs) :
              State 160).data.mem a := by
          intro a ha
          have ha' : a < QueriedProduct.inputEnd m N (N ^ 2) := hqs_len ▸ ha
          rw [hvmem a, hinput a ha']
          exact Nat.mod_eq_of_lt ((Data.Bounded.init (r := 160) hi).2 a)
        obtain ⟨z, hz, zp, zv, zf⟩ := QueriedProduct.exec hw₀ (show m ≤ 10 * m by omega) false
          X' Y' qs v (fun a _ ha => hv_in a ha) hX' hY' (fun h => Bool.noConfusion h)
          hmag hbudget'
        have hz' : ExecWithin w₀ (QueriedProduct.program false) v z
            (QueriedProduct.timeBound (show m ≤ 10 * m by omega) qs) := by
          rw [← htwo]; exact hz
        exact ⟨z, hz', zp, zv, fun a ha => (zf a (by omega)).trans (hv_in a ha)⟩)
  have hspans := spans_le_wordBudget (10 * m) m N qs.length
  have hMwin_pos : 0 < Mwin := Nat.two_pow_pos _
  have hMwin_ge : 2 ≤ Mwin := by
    have : 2 ^ 1 ≤ 2 ^ w₀ := Nat.pow_le_pow_right (by decide) (by
      have := Nat.clog_pos (by decide : 1 < (2 : ℕ)) (show 1 < S by omega)
      dsimp only [w₀, MemoryWindow.dynamicWidth]; omega)
    simpa [Mwin, MemoryWindow.dynamicWindowSize] using this
  have hwb_lt : QueriedProduct.wordBudget (10 * m) m N qs.length < Mwin := hbudget
  have hy1_base : y1.regs baseReg = b := by
    rw [y1regs_out baseReg
      (fun k => by intro h; have := congrArg Fin.val h; simp [scratch, baseReg] at this; omega)
      (fun j => by intro h; have := congrArg Fin.val h; simp [winBank, baseReg] at this; omega)]
    exact hb
  have hy1_out : y1.regs (winBank (QueriedProduct.Reg.output.castAdd 3)) =
      QueriedProduct.outputBase (10 * m) m N qs.length :=
    (y1match.regs QueriedProduct.Reg.output).trans zp.output
  have hy1_inp : y1.regs (winBank (QueriedProduct.Reg.inputSize.castAdd 3)) =
      QueriedProduct.inputEnd m N qs.length :=
    (y1match.regs QueriedProduct.Reg.inputSize).trans zp.inputSize
  have hy1_qc : y1.regs (winBank (QueriedProduct.Reg.queryCount.castAdd 3)) = qs.length :=
    (y1match.regs QueriedProduct.Reg.queryCount).trans zp.queryCount
  have hy1_mod : y1.regs (winBank MemoryWindow.Reg.modulus) = Mwin := y1match.modulus_eq
  obtain ⟨y2, hy2, y2mem, y2base, y2out, y2inp, y2qc, y2mod⟩ :=
    exec_saveMeta y1 hy1_base hy1_out hy1_inp hy1_qc hy1_mod
      (hfit.of_le (by have := hspans.1; have := hspans.2.1; have := hspans.2.2; omega))
  obtain ⟨y3, hy3, y3mem, y3regs⟩ := exec_normSpan baseReg savedInputLen
    (by decide) y2 y2base y2inp y2mod hMwin_pos
    (hfit.of_le (by have := hspans.1; have := hspans.2.1; have := hspans.2.2; omega))
  have hy3_base : y3.regs baseReg = b := (y3regs baseReg (by decide)).trans y2base
  have hy3_out : y3.regs outReg = b + QueriedProduct.outputBase (10 * m) m N qs.length :=
    (y3regs outReg (by decide)).trans y2out
  have hy3_qc : y3.regs savedQueryCount = qs.length :=
    (y3regs savedQueryCount (by decide)).trans y2qc
  have hy3_mod : y3.regs savedModulus = Mwin :=
    (y3regs savedModulus (by decide)).trans y2mod
  obtain ⟨y4, hy4, y4mem, y4regs⟩ := exec_normSpan outReg savedQueryCount
    (by decide) y3 hy3_out hy3_qc hy3_mod hMwin_pos
    (hfit.of_le (by have := hspans.2.1; have := hspans.2.2; omega))
  have hDm_le_N : D m ≤ N := by
    have h4 : 4 ^ m ≤ 10 ^ (5 * m) := by
      calc 4 ^ m ≤ (10 ^ 5) ^ m := Nat.pow_le_pow_left (by decide) m
        _ = 10 ^ (5 * m) := by rw [← pow_mul]
    exact h4.trans h10
  have hinp_le : QueriedProduct.inputEnd m N qs.length ≤ 4 * N ^ 2 + 5 := by
    have hmul : N * D m ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left N hDm_le_N
    unfold QueriedProduct.inputEnd
    rw [hqs_len]
    omega
  have hN1 : 1 ≤ N := by omega
  have hNsq1 : 1 ≤ N ^ 2 := by rw [sq]; exact Nat.mul_pos hN1 hN1
  have hlog_sq1 : 1 ≤ (10 * Nat.log 2 N + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hN_log_ge : N ^ 2 ≤ (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2 :=
    Nat.le_mul_of_pos_left _ hlog_sq1
  have htime_total :
      ((4 * 128 + 5) * Nat.clog 2 S + 160 + 16 +
          3 * QueriedProduct.timeBound (show m ≤ 10 * m by omega) qs) +
        (4 + ((7 * QueriedProduct.inputEnd m N qs.length + 7) + (7 * qs.length + 7))) ≤
      timeBound N S := by
    unfold timeBound
    rw [hqs_len] at hinp_le ⊢
    set K := (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2
    have hK_ge : 1 ≤ K := hNsq1.trans hN_log_ge
    have hqp' : QueriedProduct.timeBound (show m ≤ 10 * m by omega) qs ≤ 4000000 * K := by
      simpa only [K, Nat.mul_assoc] using hqp_time
    have hNsq_K : N ^ 2 ≤ K := hN_log_ge
    have hmain : 13000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2 = 13000000 * K := by
      simp only [K, Nat.mul_assoc]
    rw [hmain]
    omega
  refine ⟨y4, (hy1.seq (hy2.seq (hy3.seq hy4))).mono htime_total,
    (y4regs baseReg (by decide)).trans hy3_base,
    by rw [← hqs_len]; exact (y4regs outReg (by decide)).trans hy3_out,
    (y4regs savedModulus (by decide)).trans hy3_mod,
    fun i j => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · let idx : Fin qs.length := ⟨i.val * N + j.val, by
      rw [hqs_len, sq]
      have hi' : i.val + 1 ≤ N := i.isLt
      have hmul : (i.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N hi'
      rw [Nat.add_one_mul] at hmul
      have hj' : j.val < N := j.isLt
      omega⟩
    have hget : qs.get idx = (i, j) := get_allPairs N i j
    rw [← hqs_len, y4mem, ArrayNormalize.normalizePrefix_read _ _ _ _ _ idx.isLt]
    rw [y3mem, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by
      have := hspans.1; omega)]
    rw [y2mem, Nat.add_assoc]
    have hm := y1match.mem (QueriedProduct.outputBase (10 * m) m N qs.length + idx.val)
    change y1.mem (b + (QueriedProduct.outputBase (10 * m) m N qs.length + idx.val)) % Mwin =
      z.mem (QueriedProduct.outputBase (10 * m) m N qs.length + idx.val) at hm
    rw [hm, zv idx, hget, padInnerLeft_mul_padInnerRight hMD X Y]
  · have ha' : a < QueriedProduct.inputEnd m N qs.length := hqs_len.symm ▸ ha
    rw [y4mem, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by
      have := hspans.1; omega)]
    rw [y3mem, ArrayNormalize.normalizePrefix_read _ _ _ _ _ ha', y2mem]
    have hm := y1match.mem a
    change y1.mem (b + a) % Mwin = z.mem a at hm
    rw [hm, zf a ha', ← hinput a ha]
  · rw [y4mem, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by
      have := hspans.2.1; have := hspans.2.2; omega)]
    rw [y3mem, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by
      have := hspans.1; have := hspans.2.1; have := hspans.2.2; omega)]
    rw [y2mem]
    exact y1mem_out a ha

end DenseMatMul

end Papers.arxiv_2410_22477
