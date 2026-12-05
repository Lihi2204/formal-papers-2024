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
public import Papers.arxiv_2411_03784.WordRAM.PackedLcp

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Positivity

/-!
# Packed Z-Structure Builder Phase 1: Header, Prefix Period `q`, and `m₀`

This module defines the `PZBuildValid` layout invariant, `PZBuildReg` register convention, and
Phase 1 (`pzBuildHeaderCode`) of the `O(n / τ)`-time packed Z-structure constructor:

* Initializes header slots `0..4, 9..11` (`n, b, τ, s, P0, ptrA, ptrFd, ptrArr`).
* Unpacks the first `τ`-letter chunk `S.take τ`, runs `kmpPrefixCode` to compute
  `q = minPeriod (S.take τ)` (stored at `dsBase + 6`), and runs `extendLcpCode` to compute
  `m₀ = maxPeriodPrefixLen S q` (stored at `dsBase + 7`).

## Main definitions

* `Papers.arxiv_2411_03784.PZBuildValid`: disjointness and word-size fit preconditions for
  `buildPackedZCode`.
* `Papers.arxiv_2411_03784.PZBuildReg`: register convention for `buildPackedZCode`.
* `Papers.arxiv_2411_03784.pzBuildHeaderCode`: Phase 1 header + `q` + `m₀` program.

## Main results

* `Papers.arxiv_2411_03784.pzBuildHeaderCode_exec`: proves Phase 1 completes within
  `120 * (|S| / τ) + 90 * τ + 215` instructions and writes only inside `pzBuildWritable`.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP
open Cslib.DataStructure

/-! ## Helper lemma: single-word packing of `S.take τ` -/

private theorem holdsList_packString_take_tau {b τ addr : ℕ} {S : List ℕ} {mem : ℕ → ℕ}
    (hτ : 1 ≤ τ) (hτ_le : τ ≤ S.length) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hm : mem addr = packChunk b S 0 τ) :
    Block.HoldsList addr (packString b τ (S.take τ)) mem := by
  have hlen : (packString b τ (S.take τ)).length = 1 := by
    rw [length_packString, List.length_take, Nat.min_eq_left hτ_le]
    have h1 : τ + τ - 1 = τ * 1 + (τ - 1) := by omega
    rw [h1, Nat.mul_add_div (by omega : 0 < τ), Nat.div_eq_of_lt (by omega : τ - 1 < τ)]
  intro ⟨j, hj⟩
  have hj0 : j = 0 := by dsimp only [Block.HoldsList] at hj; rw [hlen] at hj; omega
  subst hj0
  change mem (addr + 0) = (packString b τ (S.take τ))[0]'hj
  have h0_eq : (packString b τ (S.take τ))[0]'hj = (packString b τ (S.take τ)).getD 0 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [Nat.add_zero, hm, h0_eq, getD_packString (by omega : 0 < τ), Nat.zero_mul]
  have htake : ∀ c ∈ S.take τ, c < 2 ^ b := fun c hc ↦ hS c (List.mem_of_mem_take hc)
  refine eq_of_forall_laneGet_eq_of_lt (packChunk_lt hS 0 τ) (packChunk_lt htake 0 τ) fun k hk ↦ ?_
  rw [laneGet_packChunk hS, laneGet_packChunk htake]
  simp only [hk, ↓reduceIte, Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hk]

/-! ## Disjointness and fit predicate for `buildPackedZCode` -/

/-- Memory layout fit and disjointness preconditions for `buildPackedZCode`. -/
structure PZBuildValid (w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ) (S : List ℕ) : Prop where
  /-- Chunk length `τ ≥ 3`. -/
  hτ : 3 ≤ τ
  /-- At least two chunks fit in `S`. -/
  h2τ : 2 * τ ≤ S.length
  /-- Bits per letter `b ≥ 1`. -/
  hb : 1 ≤ b
  /-- All characters of `S` fit in `b` bits. -/
  hS : ∀ c ∈ S, c < 2 ^ b
  /-- Header `[dsBase, dsBase + 12)` fits in `w` bits. -/
  fit_ds : Fits w (dsBase + 12)
  /-- `|S| + τ + τ / 3` fits in `w` bits. -/
  fit_n : Fits w (S.length + τ + τ / 3)
  /-- Packed string `[ptrA, ptrA + ⌈|S|/τ⌉)` fits in `w` bits. -/
  fit_A : Fits w (ptrA + (S.length + τ - 1) / τ)
  /-- `firstDiffFn b τ` table `[ptrFd, ptrFd + 2^(τ * b))` fits in `w` bits. -/
  fit_fd : Fits w (ptrFd + 2 ^ (τ * b))
  /-- Output block array `[ptrArr, ptrArr + 2 * numBlk)` fits in `w` bits. -/
  fit_arr : Fits w (ptrArr + 2 * ((S.length + τ / 3 - 1) / (τ / 3)))
  /-- Scratch `[scratch, scratch + 2 * τ + numBlk + 2^((τ + τ / 3) * b))` fits in `w` bits. -/
  fit_scr : Fits w (scratch + 2 * τ + (S.length + τ / 3 - 1) / (τ / 3) + 2 ^ ((τ + τ / 3) * b))
  /-- Header disjoint from `ptrA`. -/
  disj_ds_A : dsBase + 12 ≤ ptrA ∨ ptrA + (S.length + τ - 1) / τ ≤ dsBase
  /-- Header disjoint from `ptrFd`. -/
  disj_ds_fd : dsBase + 12 ≤ ptrFd ∨ ptrFd + 2 ^ (τ * b) ≤ dsBase
  /-- Header disjoint from `ptrArr`. -/
  disj_ds_arr : dsBase + 12 ≤ ptrArr ∨ ptrArr + 2 * ((S.length + τ / 3 - 1) / (τ / 3)) ≤ dsBase
  /-- Header disjoint from `scratch`. -/
  disj_ds_scr : dsBase + 12 ≤ scratch ∨
    scratch + 2 * τ + (S.length + τ / 3 - 1) / (τ / 3) + 2 ^ ((τ + τ / 3) * b) ≤ dsBase
  /-- `ptrArr` disjoint from `ptrA`. -/
  disj_arr_A : ptrArr + 2 * ((S.length + τ / 3 - 1) / (τ / 3)) ≤ ptrA ∨
    ptrA + (S.length + τ - 1) / τ ≤ ptrArr
  /-- `ptrArr` disjoint from `ptrFd`. -/
  disj_arr_fd : ptrArr + 2 * ((S.length + τ / 3 - 1) / (τ / 3)) ≤ ptrFd ∨
    ptrFd + 2 ^ (τ * b) ≤ ptrArr
  /-- `ptrArr` disjoint from `scratch`. -/
  disj_arr_scr : ptrArr + 2 * ((S.length + τ / 3 - 1) / (τ / 3)) ≤ scratch ∨
    scratch + 2 * τ + (S.length + τ / 3 - 1) / (τ / 3) + 2 ^ ((τ + τ / 3) * b) ≤ ptrArr
  /-- `scratch` disjoint from `ptrA`. -/
  disj_scr_A : scratch + 2 * τ + (S.length + τ / 3 - 1) / (τ / 3) + 2 ^ ((τ + τ / 3) * b) ≤ ptrA ∨
    ptrA + (S.length + τ - 1) / τ ≤ scratch
  /-- `scratch` disjoint from `ptrFd`. -/
  disj_scr_fd : scratch + 2 * τ + (S.length + τ / 3 - 1) / (τ / 3) + 2 ^ ((τ + τ / 3) * b) ≤ ptrFd ∨
    ptrFd + 2 ^ (τ * b) ≤ scratch

/-- Addresses writable by `buildPackedZCode` (`dsBase`, `ptrArr`, and `scratch`). -/
@[expose] def pzBuildWritable (dsBase ptrArr scratch b τ : ℕ) (S : List ℕ) (a : ℕ) : Prop :=
  let s := τ / 3
  let numBlk := (S.length + s - 1) / s
  (dsBase ≤ a ∧ a < dsBase + 12) ∨
  (ptrArr ≤ a ∧ a < ptrArr + 2 * numBlk) ∨
  (scratch ≤ a ∧ a < scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b))

/-- Characterization of `pzBuildWritable` by its three address intervals. -/
theorem pzBuildWritable_iff (dsBase ptrArr scratch b τ : ℕ) (S : List ℕ) (a : ℕ) :
    pzBuildWritable dsBase ptrArr scratch b τ S a ↔
      let s := τ / 3
      let numBlk := (S.length + s - 1) / s
      (dsBase ≤ a ∧ a < dsBase + 12) ∨
      (ptrArr ≤ a ∧ a < ptrArr + 2 * numBlk) ∨
      (scratch ≤ a ∧ a < scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b)) := Iff.rfl

/-! ## Register convention (`Fin 53`, callees shifted `+15`) -/

namespace PZBuildReg

/-- Input: header base `dsBase` (`12` words). -/
abbrev rDs : Fin 53 := 0
/-- Input: base of `packString b τ S`. -/
abbrev rA : Fin 53 := 1
/-- Input: string length `n = |S|`. -/
abbrev rN : Fin 53 := 2
/-- Input: bits per letter `b ≥ 1`. -/
abbrev rB : Fin 53 := 3
/-- Input: chunk length `τ ≥ 3`. -/
abbrev rTau : Fin 53 := 4
/-- Input: base of `firstDiffFn b τ` lookup table. -/
abbrev rFdTbl : Fin 53 := 5
/-- Input: output array base `ptrArr` (`2 * numBlk` words). -/
abbrev rArr : Fin 53 := 6
/-- Input: scratch workspace base (`2 * τ + numBlk + 2^((τ + s) * b)` words). -/
abbrev rScratch : Fin 53 := 7
/-- Local: block size `s = τ / 3`. -/
abbrev rS : Fin 53 := 8
/-- Local: packed word count `numW = ⌈n / τ⌉`. -/
abbrev rNumW : Fin 53 := 9
/-- Local: block count `numBlk = ⌈n / s⌉`. -/
abbrev rNumBlk : Fin 53 := 10
/-- Local: first chunk `P0 = packChunk b S 0 τ`. -/
abbrev rP0 : Fin 53 := 11
/-- Local: prefix period `q = minPeriod (S.take τ)`. -/
abbrev rQ : Fin 53 := 12
/-- Local: maximal `q`-periodic prefix length `m₀ = maxPeriodPrefixLen S q`. -/
abbrev rM0 : Fin 53 := 13
/-- Local: rightmost `q`-break `lastBreakFn S q`. -/
abbrev rLastBrk : Fin 53 := 14
/-- Callee window register `0`. -/
abbrev c0 : Fin 53 := 15
/-- Callee window register `1`. -/
abbrev c1 : Fin 53 := 16
/-- Callee window register `2`. -/
abbrev c2 : Fin 53 := 17
/-- Callee window register `3`. -/
abbrev c3 : Fin 53 := 18
/-- Callee window register `4`. -/
abbrev c4 : Fin 53 := 19
/-- Callee window register `5`. -/
abbrev c5 : Fin 53 := 20
/-- Callee window register `6`. -/
abbrev c6 : Fin 53 := 21
/-- Callee window register `7`. -/
abbrev c7 : Fin 53 := 22
/-- Callee window register `8`. -/
abbrev c8 : Fin 53 := 23

end PZBuildReg

/-- Register embedding shifting a `k`-register callee (`k + 15 ≤ 53`) into `PZBuildReg.c0..`. -/
@[expose] def pzbMap {k : ℕ} (hk : k + 15 ≤ 53) (r : Fin k) : Fin 53 := ⟨r.val + 15, by omega⟩

/-- `pzbMap` is injective. -/
theorem pzbMap_inj {k : ℕ} (hk : k + 15 ≤ 53) : Function.Injective (pzbMap hk) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only [pzbMap] at this; omega)

/-- `pzbMap` never collides with registers `< 15`. -/
theorem pzbMap_ne_low {k : ℕ} (hk : k + 15 ≤ 53) (r : Fin 53) (hr : r.val < 15) :
    ∀ j : Fin k, pzbMap hk j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [pzbMap] at this; omega

/-! ## Phase 1 sub-programs -/

private def pzBuildHeaderInitCode : Code .standard 53 :=
  open PZBuildReg in
  .seq (ram[ c0 ← #3; rS ← rTau / c0; c0 ← #1;
             rNumW ← rN + rTau; rNumW ← rNumW - c0; rNumW ← rNumW / rTau;
             rNumBlk ← rN + rS; rNumBlk ← rNumBlk - c0; rNumBlk ← rNumBlk / rS;
             rP0 ← *rA ])
    (.seq (ram[ *rDs ← rN; c1 ← rDs + c0; *c1 ← rB; c1 ← c1 + c0; *c1 ← rTau;
                c1 ← c1 + c0; *c1 ← rS; c1 ← c1 + c0; *c1 ← rP0 ])
      (ram[ c2 ← #9; c1 ← rDs + c2; *c1 ← rA; c1 ← c1 + c0; *c1 ← rFdTbl;
            c1 ← c1 + c0; *c1 ← rArr ]))

private def pzBuildHeaderQCode : Code .standard 53 :=
  open PZBuildReg in
  .seq pzBuildHeaderInitCode
    (.seq (ram[ c2 ← #4; c0 ← rDs + c2; c1 ← #1; c2 ← rTau; c3 ← rB;
                c4 ← rTau; c5 ← rScratch ])
      (.seq (unpackStringCode.rename (pzbMap (k := 18) (by decide)))
        (.seq (ram[ c0 ← rScratch; c1 ← rTau; c2 ← rScratch + rTau ])
          (.seq (kmpPrefixCode.rename (pzbMap (k := 12) (by decide)))
            (ram[ c0 ← #1; c1 ← rTau - c0; c2 ← rScratch + rTau; c2 ← c2 + c1;
                  c2 ← *c2; rQ ← rTau - c2;
                  c1 ← #6; c1 ← rDs + c1; *c1 ← rQ ])))))

/-- Phase 1 of `buildPackedZCode`: initializes header slots `0..4, 9..11`, computes
`q = minPeriod (S.take τ)` (at `dsBase + 6`), and computes `m₀ = maxPeriodPrefixLen S q`
(at `dsBase + 7`). -/
def pzBuildHeaderCode : Code .standard 53 :=
  open PZBuildReg in
  .seq pzBuildHeaderQCode
    (.seq (ram[ c0 ← rA; c1 ← rNumW; c2 ← rB; c3 ← rTau; c4 ← rN;
                c5 ← rFdTbl; c6 ← #0; c7 ← rQ; c8 ← #0 ])
      (.seq (extendLcpCode.rename (pzbMap (k := 24) (by decide)))
        (ram[ rM0 ← rQ + c8; c1 ← #7; c1 ← rDs + c1; *c1 ← rM0 ])))

/-! ## Phase 1 proofs -/

private theorem pzBuildHeaderInitCode_exec {w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ} {S : List ℕ}
    (x : Data 53) (hv : PZBuildValid w dsBase ptrA ptrFd ptrArr scratch b τ S)
    (hDs : x.regs PZBuildReg.rDs = dsBase) (hA_r : x.regs PZBuildReg.rA = ptrA)
    (hN : x.regs PZBuildReg.rN = S.length) (hB : x.regs PZBuildReg.rB = b)
    (hT : x.regs PZBuildReg.rTau = τ) (hFd_r : x.regs PZBuildReg.rFdTbl = ptrFd)
    (hArr_r : x.regs PZBuildReg.rArr = ptrArr) (hScr_r : x.regs PZBuildReg.rScratch = scratch)
    (hA : Block.HoldsList ptrA (packString b τ S) x.mem) :
    let n := S.length
    let s := τ / 3
    let numW := (n + τ - 1) / τ
    let numBlk := (n + s - 1) / s
    let P0 := packChunk b S 0 τ
    ∃ z₃, ExecWithin w pzBuildHeaderInitCode x z₃ 28 ∧
      z₃.regs PZBuildReg.rDs = dsBase ∧ z₃.regs PZBuildReg.rA = ptrA ∧
      z₃.regs PZBuildReg.rN = n ∧ z₃.regs PZBuildReg.rB = b ∧
      z₃.regs PZBuildReg.rTau = τ ∧ z₃.regs PZBuildReg.rFdTbl = ptrFd ∧
      z₃.regs PZBuildReg.rArr = ptrArr ∧ z₃.regs PZBuildReg.rScratch = scratch ∧
      z₃.regs PZBuildReg.rS = s ∧ z₃.regs PZBuildReg.rNumW = numW ∧
      z₃.regs PZBuildReg.rNumBlk = numBlk ∧ z₃.regs PZBuildReg.rP0 = P0 ∧
      z₃.mem (dsBase + 0) = n ∧ z₃.mem (dsBase + 1) = b ∧ z₃.mem (dsBase + 2) = τ ∧
      z₃.mem (dsBase + 3) = s ∧ z₃.mem (dsBase + 4) = P0 ∧
      z₃.mem (dsBase + 9) = ptrA ∧ z₃.mem (dsBase + 10) = ptrFd ∧ z₃.mem (dsBase + 11) = ptrArr ∧
      (∀ a, a < dsBase ∨ dsBase + 12 ≤ a → z₃.mem a = x.mem a) := by
  set n := S.length
  set s := τ / 3
  set numW := (n + τ - 1) / τ
  set numBlk := (n + s - 1) / s
  set P0 := packChunk b S 0 τ
  have hτ := hv.hτ; have h2τ := hv.h2τ
  have hA0 : x.mem ptrA = P0 := by
    have h0_lt : 0 < (packString b τ S).length := by
      rw [length_packString]; exact Nat.div_pos (by omega) (by omega)
    have hget := hA.get 0 h0_lt
    have h0_eq : (packString b τ S)[0]'h0_lt = (packString b τ S).getD 0 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt, Option.getD_some]
    rw [Nat.add_zero, h0_eq, getD_packString (by omega : 0 < τ), Nat.zero_mul] at hget
    exact hget
  have hf1 : Fits w 1 := hv.fit_ds.of_le (by omega)
  have hf3 : Fits w 3 := hv.fit_ds.of_le (by omega)
  have hf9 : Fits w 9 := hv.fit_ds.of_le (by omega)
  have hp1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← #3; PZBuildReg.rS ← PZBuildReg.rTau / PZBuildReg.c0;
      PZBuildReg.c0 ← #1; PZBuildReg.rNumW ← PZBuildReg.rN + PZBuildReg.rTau;
      PZBuildReg.rNumW ← PZBuildReg.rNumW - PZBuildReg.c0;
      PZBuildReg.rNumW ← PZBuildReg.rNumW / PZBuildReg.rTau;
      PZBuildReg.rNumBlk ← PZBuildReg.rN + PZBuildReg.rS;
      PZBuildReg.rNumBlk ← PZBuildReg.rNumBlk - PZBuildReg.c0;
      PZBuildReg.rNumBlk ← PZBuildReg.rNumBlk / PZBuildReg.rS;
      PZBuildReg.rP0 ← *PZBuildReg.rA ]) x z₁ 10 ∧
      (∀ r : Fin 53, r.val < 8 → z₁.regs r = x.regs r) ∧
      z₁.regs PZBuildReg.rS = s ∧ z₁.regs PZBuildReg.rNumW = numW ∧
      z₁.regs PZBuildReg.rNumBlk = numBlk ∧ z₁.regs PZBuildReg.rP0 = P0 ∧
      z₁.regs PZBuildReg.c0 = 1 ∧ z₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hT, hN, hA_r, hA0, hf1, hf3,
      hv.fit_n.of_le (by omega : τ / 3 ≤ _), hv.fit_n.of_le (by omega : n + τ ≤ _),
      hv.fit_n.of_le (by omega : n + τ - 1 ≤ _),
      hv.fit_n.of_le (by have := Nat.div_le_self (n + τ - 1) τ; omega : (n + τ - 1) / τ ≤ _),
      hv.fit_n.of_le (by omega : n + τ / 3 ≤ _), hv.fit_n.of_le (by omega : n + τ / 3 - 1 ≤ _),
      hv.fit_n.of_le (by have := Nat.div_le_self (n + τ / 3 - 1) (τ / 3); omega :
        (n + τ / 3 - 1) / (τ / 3) ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [s], by wram_simp [numW], by wram_simp [numBlk, s],
      by wram_simp [P0], by wram_simp, rfl⟩
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
  obtain ⟨z₁, he1, h1_fr, h1_s, h1_nw, h1_nb, h1_p0, h1_c0, h1_mem⟩ := hp1
  have hp2 : ∃ z₂, ExecWithin (B := .standard) w (ram[
      *PZBuildReg.rDs ← PZBuildReg.rN; PZBuildReg.c1 ← PZBuildReg.rDs + PZBuildReg.c0;
      *PZBuildReg.c1 ← PZBuildReg.rB; PZBuildReg.c1 ← PZBuildReg.c1 + PZBuildReg.c0;
      *PZBuildReg.c1 ← PZBuildReg.rTau; PZBuildReg.c1 ← PZBuildReg.c1 + PZBuildReg.c0;
      *PZBuildReg.c1 ← PZBuildReg.rS; PZBuildReg.c1 ← PZBuildReg.c1 + PZBuildReg.c0;
      *PZBuildReg.c1 ← PZBuildReg.rP0 ]) z₁ z₂ 9 ∧
      (∀ r : Fin 53, r.val < 12 → z₂.regs r = z₁.regs r) ∧
      z₂.regs PZBuildReg.c0 = 1 ∧
      z₂.mem (dsBase + 0) = n ∧ z₂.mem (dsBase + 1) = b ∧ z₂.mem (dsBase + 2) = τ ∧
      z₂.mem (dsBase + 3) = s ∧ z₂.mem (dsBase + 4) = P0 ∧
      (∀ a, a < dsBase ∨ dsBase + 5 ≤ a → z₂.mem a = x.mem a) := by
    clear he1 hA
    have h1_ds := (h1_fr _ (by decide)).trans hDs
    have h1_n := (h1_fr _ (by decide)).trans hN
    have h1_b := (h1_fr _ (by decide)).trans hB
    have h1_t := (h1_fr _ (by decide)).trans hT
    refine WP.exists_execWithin ?_
    wram_exec [h1_ds, h1_n, h1_b, h1_t, h1_s, h1_p0, h1_c0,
      hv.fit_ds.of_le (by omega : dsBase + 1 ≤ _),
      hv.fit_ds.of_le (by omega : dsBase + 1 + 1 ≤ _),
      hv.fit_ds.of_le (by omega : dsBase + 1 + 1 + 1 ≤ _),
      hv.fit_ds.of_le (by omega : dsBase + 1 + 1 + 1 + 1 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [h1_c0],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun a ha ↦ by wram_simp [h1_mem]⟩
    repeat first
      | rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
      | rw [Data.write_regs]
  obtain ⟨z₂, he2, h2_fr, h2_c0, h2_m0, h2_m1, h2_m2, h2_m3, h2_m4, h2_mfr⟩ := hp2
  have hp3 : ∃ z₃, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c2 ← #9; PZBuildReg.c1 ← PZBuildReg.rDs + PZBuildReg.c2;
      *PZBuildReg.c1 ← PZBuildReg.rA; PZBuildReg.c1 ← PZBuildReg.c1 + PZBuildReg.c0;
      *PZBuildReg.c1 ← PZBuildReg.rFdTbl; PZBuildReg.c1 ← PZBuildReg.c1 + PZBuildReg.c0;
      *PZBuildReg.c1 ← PZBuildReg.rArr ]) z₂ z₃ 7 ∧
      (∀ r : Fin 53, r.val < 12 → z₃.regs r = z₁.regs r) ∧
      z₃.mem (dsBase + 0) = n ∧ z₃.mem (dsBase + 1) = b ∧ z₃.mem (dsBase + 2) = τ ∧
      z₃.mem (dsBase + 3) = s ∧ z₃.mem (dsBase + 4) = P0 ∧
      z₃.mem (dsBase + 9) = ptrA ∧ z₃.mem (dsBase + 10) = ptrFd ∧ z₃.mem (dsBase + 11) = ptrArr ∧
      (∀ a, a < dsBase ∨ dsBase + 12 ≤ a → z₃.mem a = x.mem a) := by
    clear he1 he2 hA
    have h2_ds := (h2_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hDs)
    have h2_a := (h2_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hA_r)
    have h2_fd := (h2_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hFd_r)
    have h2_arr := (h2_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hArr_r)
    refine WP.exists_execWithin ?_
    wram_exec [h2_ds, h2_a, h2_fd, h2_arr, h2_c0, hf9,
      hv.fit_ds.of_le (by omega : dsBase + 9 ≤ _),
      hv.fit_ds.of_le (by omega : dsBase + 9 + 1 ≤ _),
      hv.fit_ds.of_le (by omega : dsBase + 9 + 1 + 1 ≤ _)]
    refine ⟨fun r hr ↦ ?_,
      by wram_simp; simpa only [Nat.add_zero] using h2_m0,
      by wram_simp [h2_m1], by wram_simp [h2_m2], by wram_simp [h2_m3], by wram_simp [h2_m4],
      by wram_simp, by wram_simp, by wram_simp,
      fun a ha ↦ by wram_simp [h2_mfr a (by omega)]⟩
    have h := h2_fr r hr
    repeat first
      | rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
      | rw [Data.write_regs]
    exact h
  obtain ⟨z₃, he3, h3_fr, h3_m0, h3_m1, h3_m2, h3_m3, h3_m4, h3_m9, h3_m10, h3_m11, h3_mfr⟩ := hp3
  exact ⟨z₃, (he1.seq (he2.seq he3)).mono (by omega),
    (h3_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hDs),
    (h3_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hA_r),
    (h3_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hN),
    (h3_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hB),
    (h3_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hT),
    (h3_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hFd_r),
    (h3_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hArr_r),
    (h3_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hScr_r),
    (h3_fr _ (by decide)).trans h1_s, (h3_fr _ (by decide)).trans h1_nw,
    (h3_fr _ (by decide)).trans h1_nb, (h3_fr _ (by decide)).trans h1_p0,
    h3_m0, h3_m1, h3_m2, h3_m3, h3_m4, h3_m9, h3_m10, h3_m11, h3_mfr⟩

private theorem pzBuildHeaderQCode_exec {w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ} {S : List ℕ}
    (x : Data 53) (hv : PZBuildValid w dsBase ptrA ptrFd ptrArr scratch b τ S)
    (hDs : x.regs PZBuildReg.rDs = dsBase) (hA_r : x.regs PZBuildReg.rA = ptrA)
    (hN : x.regs PZBuildReg.rN = S.length) (hB : x.regs PZBuildReg.rB = b)
    (hT : x.regs PZBuildReg.rTau = τ) (hFd_r : x.regs PZBuildReg.rFdTbl = ptrFd)
    (hArr_r : x.regs PZBuildReg.rArr = ptrArr) (hScr_r : x.regs PZBuildReg.rScratch = scratch)
    (hA : Block.HoldsList ptrA (packString b τ S) x.mem) :
    let n := S.length
    let s := τ / 3
    let numW := (n + τ - 1) / τ
    let numBlk := (n + s - 1) / s
    let P0 := packChunk b S 0 τ
    let q := minPeriod (S.take τ)
    ∃ z₈, ExecWithin w pzBuildHeaderQCode x z₈ (90 * τ + 70) ∧
      z₈.regs PZBuildReg.rDs = dsBase ∧ z₈.regs PZBuildReg.rA = ptrA ∧
      z₈.regs PZBuildReg.rN = n ∧ z₈.regs PZBuildReg.rB = b ∧
      z₈.regs PZBuildReg.rTau = τ ∧ z₈.regs PZBuildReg.rFdTbl = ptrFd ∧
      z₈.regs PZBuildReg.rArr = ptrArr ∧ z₈.regs PZBuildReg.rScratch = scratch ∧
      z₈.regs PZBuildReg.rS = s ∧ z₈.regs PZBuildReg.rNumW = numW ∧
      z₈.regs PZBuildReg.rNumBlk = numBlk ∧ z₈.regs PZBuildReg.rP0 = P0 ∧
      z₈.regs PZBuildReg.rQ = q ∧
      z₈.mem (dsBase + 0) = n ∧ z₈.mem (dsBase + 1) = b ∧ z₈.mem (dsBase + 2) = τ ∧
      z₈.mem (dsBase + 3) = s ∧ z₈.mem (dsBase + 4) = P0 ∧ z₈.mem (dsBase + 6) = q ∧
      z₈.mem (dsBase + 9) = ptrA ∧ z₈.mem (dsBase + 10) = ptrFd ∧ z₈.mem (dsBase + 11) = ptrArr ∧
      (∀ a, (a < dsBase ∨ dsBase + 12 ≤ a) → (a < scratch ∨ scratch + 2 * τ ≤ a) →
        z₈.mem a = x.mem a) := by
  set n := S.length
  set s := τ / 3
  set numW := (n + τ - 1) / τ
  set numBlk := (n + s - 1) / s
  set P0 := packChunk b S 0 τ
  set q := minPeriod (S.take τ)
  have hτ := hv.hτ; have h2τ := hv.h2τ; have hb := hv.hb; have hS := hv.hS
  have hτb_lt_w : τ * b < w := by
    have hpow : 2 ^ (τ * b) < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_add_left _ ptrFd) hv.fit_fd
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hf1 : Fits w 1 := hv.fit_ds.of_le (by omega)
  have hf4 : Fits w 4 := hv.fit_ds.of_le (by omega)
  have hf6 : Fits w 6 := hv.fit_ds.of_le (by omega)
  have hpow_scr : 0 < 2 ^ ((τ + s) * b) := by positivity
  have hnb_nn : 0 ≤ numBlk := Nat.zero_le _
  have hv_scr : Fits w (scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b)) := hv.fit_scr
  have hv_ds_scr : dsBase + 12 ≤ scratch ∨
      scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ dsBase := hv.disj_ds_scr
  obtain ⟨z₃, he123, h3_ds, h3_a, h3_n, h3_b, h3_t, h3_fd, h3_arr, h3_scr, h3_s, h3_nw, h3_nb,
    h3_p0, h3_m0, h3_m1, h3_m2, h3_m3, h3_m4, h3_m9, h3_m10, h3_m11, h3_mfr⟩ :=
    pzBuildHeaderInitCode_exec x hv hDs hA_r hN hB hT hFd_r hArr_r hScr_r hA
  have hp4 : ∃ z₄, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c2 ← #4; PZBuildReg.c0 ← PZBuildReg.rDs + PZBuildReg.c2;
      PZBuildReg.c1 ← #1; PZBuildReg.c2 ← PZBuildReg.rTau; PZBuildReg.c3 ← PZBuildReg.rB;
      PZBuildReg.c4 ← PZBuildReg.rTau; PZBuildReg.c5 ← PZBuildReg.rScratch ]) z₃ z₄ 7 ∧
      (∀ r : Fin 53, r.val < 15 → z₄.regs r = z₃.regs r) ∧
      z₄.regs PZBuildReg.c0 = dsBase + 4 ∧ z₄.regs PZBuildReg.c1 = 1 ∧
      z₄.regs PZBuildReg.c2 = τ ∧ z₄.regs PZBuildReg.c3 = b ∧
      z₄.regs PZBuildReg.c4 = τ ∧ z₄.regs PZBuildReg.c5 = scratch ∧ z₄.mem = z₃.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [h3_ds, h3_t, h3_b, h3_scr, hf1, hf4, hv.fit_ds.of_le (by omega : dsBase + 4 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, rfl⟩
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
  obtain ⟨z₄, he4, h4_fr, h4_c0, h4_c1, h4_c2, h4_c3, h4_c4, h4_c5, h4_mem⟩ := hp4
  have htake_len : (S.take τ).length = τ := by simp only [List.length_take]; omega
  have htake_chars : ∀ c ∈ S.take τ, c < 2 ^ b := fun c hc ↦ hS c (List.mem_of_mem_take hc)
  have hnumW_take : ((S.take τ).length + τ - 1) / τ = 1 := by
    rw [htake_len]
    have h1 : τ + τ - 1 = τ * 1 + (τ - 1) := by omega
    rw [h1, Nat.mul_add_div (by omega : 0 < τ), Nat.div_eq_of_lt (by omega : τ - 1 < τ)]
  obtain ⟨z₅, he5, ⟨h5_unp, h5_mfr, _⟩, h5_rfr⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 18) (by decide))
      (unpackStringCode_exec (w := w) (b := b) (K := τ) (S := S.take τ)
        (z₄.comap (pzbMap (k := 18) (by decide))) (by omega) (by omega) (le_of_lt hτb_lt_w)
        htake_chars
        (by change z₄.regs PZBuildReg.c1 = _; rw [h4_c1, hnumW_take])
        (by change z₄.regs PZBuildReg.c2 = τ; exact h4_c2)
        (by change z₄.regs PZBuildReg.c3 = b; exact h4_c3)
        (by change z₄.regs PZBuildReg.c4 = (S.take τ).length; rw [h4_c4, htake_len])
        (by
          change Block.HoldsList (z₄.regs PZBuildReg.c0) _ z₄.mem
          rw [h4_c0, h4_mem]; exact holdsList_packString_take_tau (by omega) (by omega) hS h3_m4)
        (by
          change Fits w (z₄.regs PZBuildReg.c0 + _); rw [h4_c0, hnumW_take]
          exact hv.fit_ds.of_le (by omega))
        (by
          change Fits w (z₄.regs PZBuildReg.c5 + (S.take τ).length); rw [h4_c5, htake_len]
          exact hv_scr.of_le (by omega))
        (by
          change z₄.regs PZBuildReg.c0 + _ ≤ z₄.regs PZBuildReg.c5 ∨
            z₄.regs PZBuildReg.c5 + (S.take τ).length ≤ z₄.regs PZBuildReg.c0
          rw [h4_c0, h4_c5, hnumW_take, htake_len]; omega))
  change Block.HoldsList (z₄.regs PZBuildReg.c5) (S.take τ) z₅.mem at h5_unp
  change ∀ a, a < z₄.regs PZBuildReg.c5 ∨ z₄.regs PZBuildReg.c5 + (S.take τ).length ≤ a →
    z₅.mem a = z₄.mem a at h5_mfr
  rw [h4_c5] at h5_unp
  rw [h4_c5, htake_len, h4_mem] at h5_mfr
  have h5_low : ∀ r : Fin 53, r.val < 15 → z₅.regs r = z₃.regs r := fun r hr ↦
    (h5_rfr r (pzbMap_ne_low (k := 18) (by decide) r hr)).trans (h4_fr r hr)
  have hp6 : ∃ z₆, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← PZBuildReg.rScratch; PZBuildReg.c1 ← PZBuildReg.rTau;
      PZBuildReg.c2 ← PZBuildReg.rScratch + PZBuildReg.rTau ]) z₅ z₆ 3 ∧
      (∀ r : Fin 53, r.val < 15 → z₆.regs r = z₃.regs r) ∧
      z₆.regs PZBuildReg.c0 = scratch ∧ z₆.regs PZBuildReg.c1 = τ ∧
      z₆.regs PZBuildReg.c2 = scratch + τ ∧ z₆.mem = z₅.mem := by
    clear he123 he4 he5 h5_rfr hA
    have h5_scr := (h5_low _ (by decide)).trans h3_scr
    have h5_t := (h5_low _ (by decide)).trans h3_t
    refine WP.exists_execWithin ?_
    wram_exec [h5_scr, h5_t, hv_scr.of_le (by omega : scratch + τ ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, rfl⟩
    have h := h5_low r hr
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
    exact h
  obtain ⟨z₆, he6, h6_fr, h6_c0, h6_c1, h6_c2, h6_mem⟩ := hp6
  obtain ⟨z₇, he7, ⟨h7_pi, h7_mfr, _⟩, h7_rfr⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 12) (by decide))
      (kmpPrefixCode_exec (w := w) (S.take τ) (by omega)
        (z₆.comap (pzbMap (k := 12) (by decide)))
        (by change z₆.regs PZBuildReg.c1 = (S.take τ).length; rw [h6_c1, htake_len])
        (by
          change Fits w (z₆.regs PZBuildReg.c0 + (S.take τ).length); rw [h6_c0, htake_len]
          exact hv_scr.of_le (by omega))
        (by
          change Fits w (z₆.regs PZBuildReg.c2 + (S.take τ).length); rw [h6_c2, htake_len]
          exact hv_scr.of_le (by omega))
        (by change Block.HoldsList (z₆.regs PZBuildReg.c0) (S.take τ) z₆.mem
            rw [h6_c0, h6_mem]; exact h5_unp)
        (by
          change z₆.regs PZBuildReg.c0 + (S.take τ).length ≤ z₆.regs PZBuildReg.c2 ∨
            z₆.regs PZBuildReg.c2 + (S.take τ).length ≤ z₆.regs PZBuildReg.c0
          rw [h6_c0, h6_c2, htake_len]; omega))
  change Block.HoldsList (z₆.regs PZBuildReg.c2) (computePrefix (S.take τ).toArray).toList z₇.mem
    at h7_pi
  change ∀ a, a < z₆.regs PZBuildReg.c2 ∨ z₆.regs PZBuildReg.c2 + (S.take τ).length ≤ a →
    z₇.mem a = z₆.mem a at h7_mfr
  rw [h6_c2] at h7_pi
  rw [h6_c2, htake_len, h6_mem] at h7_mfr
  have h7_low : ∀ r : Fin 53, r.val < 15 → z₇.regs r = z₃.regs r := fun r hr ↦
    (h7_rfr r (pzbMap_ne_low (k := 12) (by decide) r hr)).trans (h6_fr r hr)
  have hpi_last : z₇.mem (scratch + τ + (τ - 1)) = maxBorderLen (S.take τ) := by
    have hlt : τ - 1 < (computePrefix (S.take τ).toArray).toList.length := by
      simp only [Array.length_toList, computePrefix_size, List.size_toArray, htake_len]; omega
    have hget := h7_pi.get (τ - 1) hlt
    rw [Array.getElem_toList, getElem_computePrefix (S.take τ).toArray (τ - 1)
      (by simpa only [Array.length_toList] using hlt), List.toList_toArray,
      show τ - 1 + 1 = (S.take τ).length by omega] at hget
    simpa only [borderLen, List.take_length] using hget
  have hq_sub : τ - maxBorderLen (S.take τ) = q := by
    have := minPeriod_add_maxBorderLen (S.take τ); rw [htake_len] at this; omega
  have hp8 : ∃ z₈, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← #1; PZBuildReg.c1 ← PZBuildReg.rTau - PZBuildReg.c0;
      PZBuildReg.c2 ← PZBuildReg.rScratch + PZBuildReg.rTau;
      PZBuildReg.c2 ← PZBuildReg.c2 + PZBuildReg.c1;
      PZBuildReg.c2 ← *PZBuildReg.c2; PZBuildReg.rQ ← PZBuildReg.rTau - PZBuildReg.c2;
      PZBuildReg.c1 ← #6; PZBuildReg.c1 ← PZBuildReg.rDs + PZBuildReg.c1;
      *PZBuildReg.c1 ← PZBuildReg.rQ ]) z₇ z₈ 9 ∧
      (∀ r : Fin 53, r.val < 12 → z₈.regs r = z₃.regs r) ∧
      z₈.regs PZBuildReg.rQ = q ∧ z₈.mem = Function.update z₇.mem (dsBase + 6) q := by
    clear he123 he4 he5 he6 he7 h5_rfr h7_rfr hA h5_unp h7_pi
    have h7_t := (h7_low _ (by decide)).trans h3_t
    have h7_scr := (h7_low _ (by decide)).trans h3_scr
    have h7_ds := (h7_low _ (by decide)).trans h3_ds
    refine WP.exists_execWithin ?_
    wram_exec [h7_t, h7_scr, h7_ds, hpi_last, hf1, hf6,
      hv.fit_n.of_le (by omega : τ - 1 ≤ _),
      hv_scr.of_le (by omega : scratch + τ ≤ _),
      hv_scr.of_le (by omega : scratch + τ + (τ - 1) ≤ _),
      hv.fit_n.of_le (by omega : τ - maxBorderLen (S.take τ) ≤ _),
      hv.fit_ds.of_le (by omega : dsBase + 6 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [hq_sub], by wram_simp [hq_sub]⟩
    have h := h7_low r (by omega)
    repeat first
      | rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
      | rw [Data.write_regs]
    exact h
  obtain ⟨z₈, he8, h8_fr, h8_q, h8_mem⟩ := hp8
  have heAll : ExecWithin w pzBuildHeaderQCode x z₈ (90 * τ + 70) :=
    (he123.seq (he4.seq (he5.seq (he6.seq (he7.seq he8))))).mono (by omega)
  clear he123 he4 he5 he6 he7 he8 h5_rfr h7_rfr hA h5_unp h7_pi
  have hstay : ∀ d < 12, d ≠ 6 → z₈.mem (dsBase + d) = z₃.mem (dsBase + d) := fun d hd h6 ↦ by
    rw [h8_mem, Function.update_of_ne (by omega : dsBase + d ≠ dsBase + 6),
      h7_mfr (dsBase + d) (by omega), h5_mfr (dsBase + d) (by omega)]
  refine ⟨z₈, heAll,
    (h8_fr _ (by decide)).trans h3_ds, (h8_fr _ (by decide)).trans h3_a,
    (h8_fr _ (by decide)).trans h3_n, (h8_fr _ (by decide)).trans h3_b,
    (h8_fr _ (by decide)).trans h3_t, (h8_fr _ (by decide)).trans h3_fd,
    (h8_fr _ (by decide)).trans h3_arr, (h8_fr _ (by decide)).trans h3_scr,
    (h8_fr _ (by decide)).trans h3_s, (h8_fr _ (by decide)).trans h3_nw,
    (h8_fr _ (by decide)).trans h3_nb, (h8_fr _ (by decide)).trans h3_p0, h8_q,
    (hstay 0 (by omega) (by omega)).trans h3_m0, (hstay 1 (by omega) (by omega)).trans h3_m1,
    (hstay 2 (by omega) (by omega)).trans h3_m2, (hstay 3 (by omega) (by omega)).trans h3_m3,
    (hstay 4 (by omega) (by omega)).trans h3_m4, by rw [h8_mem, Function.update_self],
    (hstay 9 (by omega) (by omega)).trans h3_m9, (hstay 10 (by omega) (by omega)).trans h3_m10,
    (hstay 11 (by omega) (by omega)).trans h3_m11, fun a hd hs ↦ by
      rw [h8_mem, Function.update_of_ne (by omega : a ≠ dsBase + 6),
        h7_mfr a (by omega), h5_mfr a (by omega), h3_mfr a hd]⟩

/-- Phase 1 execution theorem: `pzBuildHeaderCode` initializes header words `0..4, 6..7, 9..11`
and registers `rDs..rM0` within `120 * (|S| / τ) + 90 * τ + 215` instructions, modifying only
`pzBuildWritable`. -/
theorem pzBuildHeaderCode_exec {w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ} {S : List ℕ}
    (x : Data 53) (hv : PZBuildValid w dsBase ptrA ptrFd ptrArr scratch b τ S)
    (hDs : x.regs PZBuildReg.rDs = dsBase) (hA_r : x.regs PZBuildReg.rA = ptrA)
    (hN : x.regs PZBuildReg.rN = S.length) (hB : x.regs PZBuildReg.rB = b)
    (hT : x.regs PZBuildReg.rTau = τ) (hFd_r : x.regs PZBuildReg.rFdTbl = ptrFd)
    (hArr_r : x.regs PZBuildReg.rArr = ptrArr) (hScr_r : x.regs PZBuildReg.rScratch = scratch)
    (hA : Block.HoldsList ptrA (packString b τ S) x.mem)
    (hFd : ∀ d < 2 ^ (τ * b), x.mem (ptrFd + d) = firstDiffFn b τ d) :
    let n := S.length
    let s := τ / 3
    let numW := (n + τ - 1) / τ
    let numBlk := (n + s - 1) / s
    let P0 := packChunk b S 0 τ
    let q := minPeriod (S.take τ)
    let m₀ := maxPeriodPrefixLen S q
    ∃ z, ExecWithin w pzBuildHeaderCode x z (120 * (n / τ) + 90 * τ + 215) ∧
      z.regs PZBuildReg.rDs = dsBase ∧ z.regs PZBuildReg.rA = ptrA ∧
      z.regs PZBuildReg.rN = n ∧ z.regs PZBuildReg.rB = b ∧
      z.regs PZBuildReg.rTau = τ ∧ z.regs PZBuildReg.rFdTbl = ptrFd ∧
      z.regs PZBuildReg.rArr = ptrArr ∧ z.regs PZBuildReg.rScratch = scratch ∧
      z.regs PZBuildReg.rS = s ∧ z.regs PZBuildReg.rNumW = numW ∧
      z.regs PZBuildReg.rNumBlk = numBlk ∧ z.regs PZBuildReg.rP0 = P0 ∧
      z.regs PZBuildReg.rQ = q ∧ z.regs PZBuildReg.rM0 = m₀ ∧
      z.mem (dsBase + 0) = n ∧ z.mem (dsBase + 1) = b ∧ z.mem (dsBase + 2) = τ ∧
      z.mem (dsBase + 3) = s ∧ z.mem (dsBase + 4) = P0 ∧ z.mem (dsBase + 6) = q ∧
      z.mem (dsBase + 7) = m₀ ∧ z.mem (dsBase + 9) = ptrA ∧
      z.mem (dsBase + 10) = ptrFd ∧ z.mem (dsBase + 11) = ptrArr ∧
      (∀ a, ¬ pzBuildWritable dsBase ptrArr scratch b τ S a → z.mem a = x.mem a) := by
  set n := S.length
  set s := τ / 3
  set numW := (n + τ - 1) / τ
  set numBlk := (n + s - 1) / s
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  have hτ := hv.hτ; have h2τ := hv.h2τ; have hb := hv.hb; have hS := hv.hS
  have hf0 : Fits w 0 := hv.fit_ds.of_le (by omega)
  have hf7 : Fits w 7 := hv.fit_ds.of_le (by omega)
  have hpow_scr : 0 < 2 ^ ((τ + s) * b) := by positivity
  have hnb_nn : 0 ≤ numBlk := Nat.zero_le _
  have hv_ds_A : dsBase + 12 ≤ ptrA ∨ ptrA + (n + τ - 1) / τ ≤ dsBase := hv.disj_ds_A
  have hv_scr_A : scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ ptrA ∨
      ptrA + (n + τ - 1) / τ ≤ scratch := hv.disj_scr_A
  have hv_scr_fd : scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ ptrFd ∨
      ptrFd + 2 ^ (τ * b) ≤ scratch := hv.disj_scr_fd
  obtain ⟨z₈, heQ, h8_ds, h8_a, h8_n, h8_b, h8_t, h8_fd, h8_arr, h8_scr, h8_s, h8_nw, h8_nb,
    h8_p0, h8_q, h8_m0, h8_m1, h8_m2, h8_m3, h8_m4, h8_m6, h8_m9, h8_m10, h8_m11, h8_mfr⟩ :=
    pzBuildHeaderQCode_exec x hv hDs hA_r hN hB hT hFd_r hArr_r hScr_r hA
  change z₈.regs PZBuildReg.rN = n at h8_n
  change z₈.regs PZBuildReg.rNumW = numW at h8_nw
  change z₈.regs PZBuildReg.rQ = q at h8_q
  have hp9 : ∃ z₉, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← PZBuildReg.rA; PZBuildReg.c1 ← PZBuildReg.rNumW;
      PZBuildReg.c2 ← PZBuildReg.rB; PZBuildReg.c3 ← PZBuildReg.rTau;
      PZBuildReg.c4 ← PZBuildReg.rN; PZBuildReg.c5 ← PZBuildReg.rFdTbl;
      PZBuildReg.c6 ← #0; PZBuildReg.c7 ← PZBuildReg.rQ; PZBuildReg.c8 ← #0 ]) z₈ z₉ 9 ∧
      (∀ r : Fin 53, r.val < 13 → z₉.regs r = z₈.regs r) ∧
      z₉.regs PZBuildReg.c0 = ptrA ∧ z₉.regs PZBuildReg.c1 = numW ∧
      z₉.regs PZBuildReg.c2 = b ∧ z₉.regs PZBuildReg.c3 = τ ∧
      z₉.regs PZBuildReg.c4 = n ∧ z₉.regs PZBuildReg.c5 = ptrFd ∧
      z₉.regs PZBuildReg.c6 = 0 ∧ z₉.regs PZBuildReg.c7 = q ∧
      z₉.regs PZBuildReg.c8 = 0 ∧ z₉.mem = z₈.mem := by
    clear heQ hA
    refine WP.exists_execWithin ?_
    wram_exec [h8_a, h8_nw, h8_b, h8_t, h8_n, h8_fd, h8_q, hf0]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp [numW, n], by wram_simp, by wram_simp,
      by wram_simp [n], by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl⟩
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
  obtain ⟨z₉, he9, h9_fr, h9_c0, h9_c1, h9_c2, h9_c3, h9_c4, h9_c5, h9_c6, h9_c7, h9_c8, h9_mem⟩ :=
    hp9
  have hq_le_n : q ≤ n := by
    have := minPeriod_add_maxBorderLen (S.take τ)
    have htl : (S.take τ).length = τ := List.length_take_of_le (by omega)
    rw [htl] at this; omega
  have hA_z9 : Block.HoldsList ptrA (packString b τ S) z₉.mem :=
    hA.frame fun a ha1 ha2 ↦ by
      rw [length_packString] at ha2; change a < ptrA + (n + τ - 1) / τ at ha2
      rw [h9_mem]; exact h8_mfr a (by omega) (by omega)
  have hFd_z9 : ∀ d < 2 ^ (τ * b), z₉.mem (ptrFd + d) = firstDiffFn b τ d := fun d hd ↦ by
    have h1 := hv.disj_ds_fd
    rw [h9_mem, h8_mfr _ (by omega) (by omega)]; exact hFd d hd
  obtain ⟨z₁₀, he10, ⟨h10_k, h10_mem, _⟩, h10_rfr⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 24) (by decide))
      (extendLcpCode_exec (w := w) (b := b) (τ := τ) (i := 0) (j := q) (k0 := 0) (S := S)
        (z₉.comap (pzbMap (k := 24) (by decide))) hb (by omega) hS (by omega) (by omega)
        (by change z₉.regs PZBuildReg.c1 = numW; exact h9_c1)
        (by change z₉.regs PZBuildReg.c2 = b; exact h9_c2)
        (by change z₉.regs PZBuildReg.c3 = τ; exact h9_c3)
        (by change z₉.regs PZBuildReg.c4 = n; exact h9_c4)
        (by change z₉.regs PZBuildReg.c6 = 0; exact h9_c6)
        (by change z₉.regs PZBuildReg.c7 = q; exact h9_c7)
        (by change z₉.regs PZBuildReg.c8 = 0; exact h9_c8)
        (by change Block.HoldsList (z₉.regs PZBuildReg.c0) _ z₉.mem; rwa [h9_c0])
        (by intro d hd; change z₉.mem (z₉.regs PZBuildReg.c5 + d) = _
            rw [h9_c5]; exact hFd_z9 d hd)
        (by change Fits w (z₉.regs PZBuildReg.c0 + numW); rw [h9_c0]; exact hv.fit_A)
        (by change Fits w (z₉.regs PZBuildReg.c5 + 2 ^ (τ * b)); rw [h9_c5]; exact hv.fit_fd)
        (hv.fit_n.of_le (by omega)))
  change z₁₀.regs PZBuildReg.c8 = 0 + List.lcpLen (S.drop (0 + 0)) (S.drop (q + 0)) at h10_k
  simp only [Nat.zero_add, Nat.add_zero, List.drop_zero] at h10_k
  have h10_low : ∀ r : Fin 53, r.val < 13 → z₁₀.regs r = z₈.regs r := fun r hr ↦
    (h10_rfr r (pzbMap_ne_low (k := 24) (by decide) r (by omega))).trans (h9_fr r hr)
  have h10_mem' : z₁₀.mem = z₈.mem := h10_mem.trans h9_mem
  have hm0_le : m₀ ≤ n := maxPeriodPrefixLen_le_length hq_le_n
  have hm0_eq : q + List.lcpLen S (S.drop q) = m₀ := rfl
  have hp11 : ∃ z, ExecWithin (B := .standard) w (ram[
      PZBuildReg.rM0 ← PZBuildReg.rQ + PZBuildReg.c8;
      PZBuildReg.c1 ← #7; PZBuildReg.c1 ← PZBuildReg.rDs + PZBuildReg.c1;
      *PZBuildReg.c1 ← PZBuildReg.rM0 ]) z₁₀ z 4 ∧
      (∀ r : Fin 53, r.val < 13 → z.regs r = z₈.regs r) ∧
      z.regs PZBuildReg.rM0 = m₀ ∧ z.mem = Function.update z₈.mem (dsBase + 7) m₀ := by
    clear heQ he9 he10 h10_rfr hA
    have h10_q := (h10_low _ (by decide)).trans h8_q
    have h10_ds := (h10_low _ (by decide)).trans h8_ds
    refine WP.exists_execWithin ?_
    wram_exec [h10_q, h10_k, h10_ds, hf7,
      hv.fit_n.of_le (by rw [hm0_eq]; omega : q + List.lcpLen S (S.drop q) ≤ _),
      hv.fit_ds.of_le (by omega : dsBase + 7 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [hm0_eq], by wram_simp [h10_mem', hm0_eq]⟩
    have h := h10_low r hr
    repeat first
      | rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
      | rw [Data.write_regs]
    exact h
  obtain ⟨z, he11, hz_fr, hz_m0, hz_mem⟩ := hp11
  have hΔ_le : List.lcpLen (S.drop (0 + 0)) (S.drop (q + 0)) ≤ n := by
    have := List.lcpLen_le_length_left (S.drop (0 + 0)) (S.drop (q + 0))
    simp only [Nat.add_zero, List.drop_zero] at this; exact this
  have hdiv_le : List.lcpLen (S.drop (0 + 0)) (S.drop (q + 0)) / τ ≤ n / τ :=
    Nat.div_le_div_right hΔ_le
  have heAll : ExecWithin w pzBuildHeaderCode x z (120 * (n / τ) + 90 * τ + 215) :=
    (heQ.seq (he9.seq (he10.seq he11))).mono (by omega)
  clear heQ he9 he10 he11 h10_rfr hA
  have hstay : ∀ d < 12, d ≠ 7 → z.mem (dsBase + d) = z₈.mem (dsBase + d) := fun d hd h7 ↦ by
    rw [hz_mem, Function.update_of_ne (by omega : dsBase + d ≠ dsBase + 7)]
  refine ⟨z, heAll,
    (hz_fr _ (by decide)).trans h8_ds, (hz_fr _ (by decide)).trans h8_a,
    (hz_fr _ (by decide)).trans h8_n, (hz_fr _ (by decide)).trans h8_b,
    (hz_fr _ (by decide)).trans h8_t, (hz_fr _ (by decide)).trans h8_fd,
    (hz_fr _ (by decide)).trans h8_arr, (hz_fr _ (by decide)).trans h8_scr,
    (hz_fr _ (by decide)).trans h8_s, (hz_fr _ (by decide)).trans h8_nw,
    (hz_fr _ (by decide)).trans h8_nb, (hz_fr _ (by decide)).trans h8_p0,
    (hz_fr _ (by decide)).trans h8_q, hz_m0,
    (hstay 0 (by omega) (by omega)).trans h8_m0, (hstay 1 (by omega) (by omega)).trans h8_m1,
    (hstay 2 (by omega) (by omega)).trans h8_m2, (hstay 3 (by omega) (by omega)).trans h8_m3,
    (hstay 4 (by omega) (by omega)).trans h8_m4, (hstay 6 (by omega) (by omega)).trans h8_m6,
    by rw [hz_mem, Function.update_self],
    (hstay 9 (by omega) (by omega)).trans h8_m9, (hstay 10 (by omega) (by omega)).trans h8_m10,
    (hstay 11 (by omega) (by omega)).trans h8_m11, fun a ha ↦ by
      unfold pzBuildWritable at ha; change ¬ ((dsBase ≤ a ∧ a < dsBase + 12) ∨
        (ptrArr ≤ a ∧ a < ptrArr + 2 * numBlk) ∨
        (scratch ≤ a ∧ a < scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b))) at ha
      rw [hz_mem, Function.update_of_ne (by omega : a ≠ dsBase + 7)]
      exact h8_mfr a (by omega) (by omega)⟩

end Papers.arxiv_2411_03784
