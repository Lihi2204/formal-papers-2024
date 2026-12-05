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

public import Papers.arxiv_2411_03784.WordRAM.PackedScan

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# `O(1 + Δ / τ)` Packed LCP Extension (`extendLcpCode`)

This module implements and verifies `extendLcpCode`, extending an existing match length `k0`
between `S.drop i` and `S.drop j` to `k0 + List.lcpLen (S.drop (i + k0)) (S.drop (j + k0))` in
`O(1 + Δ / τ)` Word-RAM instructions via `τ`-letter packed chunk extraction and `firstDiffFn`
table lookups without modifying memory.

## Main definitions

* `Papers.arxiv_2411_03784.ExtLcpReg`, `Papers.arxiv_2411_03784.extendLcpCode`:
  `O(1 + Δ / τ)`-time packed LCP extension routine.

## Main results

* `Papers.arxiv_2411_03784.extendLcpCode_exec`: proves exact LCP extension in at most
  `120 * (Δ / τ + 1) + 10` instructions without modifying memory.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM

/-! ## `O(1 + Δ / τ)` packed LCP extension (`extendLcpCode`) -/

namespace ExtLcpReg

/-- Input: base of `packString b τ S`. -/
abbrev rA : Fin 24 := 0
/-- Input: word count `(n + τ - 1) / τ`. -/
abbrev rNumW : Fin 24 := 1
/-- Input: bits per letter `b ≥ 1`. -/
abbrev rB : Fin 24 := 2
/-- Input: chunk length `τ ≥ 1`. -/
abbrev rTau : Fin 24 := 3
/-- Input: string length `n = |S|`. -/
abbrev rN : Fin 24 := 4
/-- Input: base of `firstDiffFn b τ` lookup table. -/
abbrev rFdTbl : Fin 24 := 5
/-- Input: first suffix start `i`. -/
abbrev rI : Fin 24 := 6
/-- Input: second suffix start `j`. -/
abbrev rJ : Fin 24 := 7
/-- In/out: current match length `k`, extended to `k0 + lcpLen (S.drop (i+k0)) (S.drop (j+k0))`. -/
abbrev rK : Fin 24 := 8
private abbrev rZero : Fin 24 := 9
private abbrev rGo : Fin 24 := 10
private abbrev rRem : Fin 24 := 11
private abbrev rU : Fin 24 := 12
private abbrev wPos : Fin 24 := 13
private abbrev wRes : Fin 24 := 14
private abbrev t0 : Fin 24 := 15
private abbrev t1 : Fin 24 := 16
private abbrev t2 : Fin 24 := 17
private abbrev t3 : Fin 24 := 18
private abbrev t4 : Fin 24 := 19
private abbrev t5 : Fin 24 := 20
private abbrev t6 : Fin 24 := 21
private abbrev t7 : Fin 24 := 22
private abbrev t8 : Fin 24 := 23

end ExtLcpReg

private def extLcpMap (r : Fin 14) : Fin 24 :=
  match r.val with
  | 0 => ExtLcpReg.rA
  | 1 => ExtLcpReg.rNumW
  | 2 => ExtLcpReg.rTau
  | 3 => ExtLcpReg.rB
  | 4 => ExtLcpReg.wPos
  | 5 => ExtLcpReg.rRem
  | 6 => ExtLcpReg.wRes
  | 7 => ExtLcpReg.t0
  | 8 => ExtLcpReg.t1
  | 9 => ExtLcpReg.t2
  | 10 => ExtLcpReg.t3
  | 11 => ExtLcpReg.t4
  | 12 => ExtLcpReg.t5
  | _ => ExtLcpReg.t6

private theorem extLcpMap_inj : extLcpMap.Injective := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private theorem extLcpMap_ne (r : Fin 24)
    (hr : r ∈ ([ExtLcpReg.rN, ExtLcpReg.rFdTbl, ExtLcpReg.rI, ExtLcpReg.rJ, ExtLcpReg.rK,
      ExtLcpReg.rZero, ExtLcpReg.rGo, ExtLcpReg.rU] : List (Fin 24))) (j : Fin 14) :
    extLcpMap j ≠ r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> decide

private def extendLcpFetchCode : Code .standard 24 :=
  open ExtLcpReg in
  .seq (ram[ wPos ← rI + rK ])
    (.seq (extractPackedCode.rename extLcpMap)
      (.seq (ram[ rU ← wRes; wPos ← rJ + rK ])
        (.seq (extractPackedCode.rename extLcpMap)
          (ram[ t7 ← rU ^^^ wRes; t7 ← rFdTbl + t7; t7 ← *t7 ]))))

private def extendLcpUpdateCode : Code .standard 24 :=
  open ExtLcpReg in
  ram[ if rRem < t7 then [ t7 ← rRem ] else [ t8 ← #0 ];
       rK ← rK + t7;
       if t7 < rTau then [ rGo ← #0 ] else [ t8 ← #0 ] ]

private def extendLcpRemCode : Code .standard 24 :=
  open ExtLcpReg in
  .seq (ram[ t7 ← rI + rK; rRem ← rN - t7; t8 ← rJ + rK; t8 ← rN - t8;
              if t8 < rRem then [ rRem ← t8 ] else [ t8 ← #0 ] ])
    (ram[ if rTau < rRem then [ rRem ← rTau ] else [ t8 ← #0 ] ])

private def extendLcpBody : Code .standard 24 :=
  open ExtLcpReg in
  .seq extendLcpRemCode
    (.branch (.eq rRem rZero) (ram[ rGo ← #0 ]) (.seq extendLcpFetchCode extendLcpUpdateCode))

/-- Extends `rK` from `k0` to `k0 + List.lcpLen (S.drop (i + k0)) (S.drop (j + k0))` in
`O(1 + Δ / τ)` Word-RAM instructions without modifying memory, preserving registers `0..7`. -/
def extendLcpCode : Code .standard 24 :=
  open ExtLcpReg in
  .seq (ram[ rZero ← #0; rGo ← #1 ]) (.loop (.lt rZero rGo) extendLcpBody)

private theorem extendLcpFetchCode_exec {w b τ arr fdTbl i j kv rem : ℕ} {S : List ℕ}
    (z₂ : Data 24)
    (hb : 1 ≤ b) (hτ : 1 ≤ τ) (hrem_le : rem ≤ τ) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hik : i + kv + rem ≤ S.length) (hjk : j + kv + rem ≤ S.length)
    (hAr : z₂.regs ExtLcpReg.rA = arr) (hnw : z₂.regs ExtLcpReg.rNumW = (S.length + τ - 1) / τ)
    (hBr : z₂.regs ExtLcpReg.rB = b) (hTr : z₂.regs ExtLcpReg.rTau = τ)
    (hNr : z₂.regs ExtLcpReg.rN = S.length) (hFdr : z₂.regs ExtLcpReg.rFdTbl = fdTbl)
    (hIr : z₂.regs ExtLcpReg.rI = i) (hJr : z₂.regs ExtLcpReg.rJ = j)
    (hKr : z₂.regs ExtLcpReg.rK = kv) (hZr : z₂.regs ExtLcpReg.rZero = 0)
    (hRem : z₂.regs ExtLcpReg.rRem = rem)
    (hA : Block.HoldsList arr (packString b τ S) z₂.mem)
    (hFd : ∀ d < 2 ^ (τ * b), z₂.mem (fdTbl + d) = firstDiffFn b τ d)
    (hf_A : Fits w (arr + (S.length + τ - 1) / τ))
    (hf_fd : Fits w (fdTbl + 2 ^ (τ * b)))
    (hf_n : Fits w (S.length + 1)) :
    let uVal := packChunk b S (i + kv) rem
    let vVal := packChunk b S (j + kv) rem
    ∃ z₇, ExecWithin w extendLcpFetchCode z₂ z₇ 88 ∧
      z₇.regs ExtLcpReg.rA = arr ∧ z₇.regs ExtLcpReg.rNumW = (S.length + τ - 1) / τ ∧
      z₇.regs ExtLcpReg.rB = b ∧ z₇.regs ExtLcpReg.rTau = τ ∧
      z₇.regs ExtLcpReg.rN = S.length ∧ z₇.regs ExtLcpReg.rFdTbl = fdTbl ∧
      z₇.regs ExtLcpReg.rI = i ∧ z₇.regs ExtLcpReg.rJ = j ∧
      z₇.regs ExtLcpReg.rK = kv ∧ z₇.regs ExtLcpReg.rZero = 0 ∧
      z₇.regs ExtLcpReg.rGo = z₂.regs ExtLcpReg.rGo ∧
      z₇.regs ExtLcpReg.rRem = rem ∧
      z₇.regs ExtLcpReg.t7 = firstDiffFn b τ (uVal ^^^ vVal) ∧
      z₇.mem = z₂.mem := by
  set n := S.length
  set numW := (n + τ - 1) / τ
  set go := z₂.regs ExtLcpReg.rGo
  have hτb_lt_w : τ * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hf_fd.of_le (by omega))
  have hs3 : ∃ z₃, ExecWithin (B := .standard) w
      (ram[ ExtLcpReg.wPos ← ExtLcpReg.rI + ExtLcpReg.rK ]) z₂ z₃ 1 ∧
      z₃.regs ExtLcpReg.rA = arr ∧ z₃.regs ExtLcpReg.rNumW = numW ∧
      z₃.regs ExtLcpReg.rB = b ∧ z₃.regs ExtLcpReg.rTau = τ ∧
      z₃.regs ExtLcpReg.rN = n ∧ z₃.regs ExtLcpReg.rFdTbl = fdTbl ∧
      z₃.regs ExtLcpReg.rI = i ∧ z₃.regs ExtLcpReg.rJ = j ∧
      z₃.regs ExtLcpReg.rK = kv ∧ z₃.regs ExtLcpReg.rZero = 0 ∧
      z₃.regs ExtLcpReg.rGo = go ∧ z₃.regs ExtLcpReg.rRem = rem ∧
      z₃.regs ExtLcpReg.wPos = i + kv ∧ z₃.mem = z₂.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hIr, hKr, hf_n.of_le (by omega : i + kv ≤ _)]
    exact ⟨by wram_simp [hAr], by wram_simp [hnw], by wram_simp [hBr], by wram_simp [hTr],
      by wram_simp [hNr], by wram_simp [hFdr], by wram_simp [hIr], by wram_simp [hJr],
      by wram_simp [hKr], by wram_simp [hZr], by wram_simp [go], by wram_simp [hRem],
      by wram_simp, rfl⟩
  obtain ⟨z₃, he3, h3_A, h3_nw, h3_B, h3_T, h3_N, h3_Fd, h3_I, h3_J, h3_K, h3_Z, h3_go, h3_rem,
    h3_wp, h3_mem⟩ := hs3
  obtain ⟨z₄, he4, ⟨h4_res, h4_mem, h4_efr⟩, h4_rfr⟩ :=
    ExecWithin.rename_post extLcpMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := rem) (S := S)
        (z₃.comap extLcpMap) hτ hb (le_of_lt hτb_lt_w) hrem_le hS
        (by change z₃.regs ExtLcpReg.rNumW = numW; exact h3_nw)
        (by change z₃.regs ExtLcpReg.rTau = τ; exact h3_T)
        (by change z₃.regs ExtLcpReg.rB = b; exact h3_B)
        (by change z₃.regs ExtLcpReg.rRem = rem; exact h3_rem)
        (by change Block.HoldsList (z₃.regs ExtLcpReg.rA) _ z₃.mem; rwa [h3_A, h3_mem])
        (by change Fits w (z₃.regs ExtLcpReg.rA + numW); rwa [h3_A])
        (by change Fits w (z₃.regs ExtLcpReg.wPos + 1); rw [h3_wp]; exact hf_n.of_le (by omega)))
  change z₄.regs ExtLcpReg.wRes = packChunk b S (z₃.regs ExtLcpReg.wPos) rem at h4_res
  rw [h3_wp] at h4_res
  have h4_mem' : z₄.mem = z₂.mem := h4_mem.trans h3_mem
  have h4_A : z₄.regs ExtLcpReg.rA = arr := (h4_efr 0 (by decide)).trans h3_A
  have h4_nw : z₄.regs ExtLcpReg.rNumW = numW := (h4_efr 1 (by decide)).trans h3_nw
  have h4_T : z₄.regs ExtLcpReg.rTau = τ := (h4_efr 2 (by decide)).trans h3_T
  have h4_B : z₄.regs ExtLcpReg.rB = b := (h4_efr 3 (by decide)).trans h3_B
  have h4_rem : z₄.regs ExtLcpReg.rRem = rem := (h4_efr 5 (by decide)).trans h3_rem
  have h4_N : z₄.regs ExtLcpReg.rN = n := (h4_rfr _ (extLcpMap_ne _ (by decide))).trans h3_N
  have h4_Fd : z₄.regs ExtLcpReg.rFdTbl = fdTbl :=
    (h4_rfr _ (extLcpMap_ne _ (by decide))).trans h3_Fd
  have h4_I : z₄.regs ExtLcpReg.rI = i := (h4_rfr _ (extLcpMap_ne _ (by decide))).trans h3_I
  have h4_J : z₄.regs ExtLcpReg.rJ = j := (h4_rfr _ (extLcpMap_ne _ (by decide))).trans h3_J
  have h4_K : z₄.regs ExtLcpReg.rK = kv := (h4_rfr _ (extLcpMap_ne _ (by decide))).trans h3_K
  have h4_Z : z₄.regs ExtLcpReg.rZero = 0 := (h4_rfr _ (extLcpMap_ne _ (by decide))).trans h3_Z
  have h4_go : z₄.regs ExtLcpReg.rGo = go := (h4_rfr _ (extLcpMap_ne _ (by decide))).trans h3_go
  have hs5 : ∃ z₅, ExecWithin (B := .standard) w (ram[
      ExtLcpReg.rU ← ExtLcpReg.wRes; ExtLcpReg.wPos ← ExtLcpReg.rJ + ExtLcpReg.rK ]) z₄ z₅ 2 ∧
      z₅.regs ExtLcpReg.rA = arr ∧ z₅.regs ExtLcpReg.rNumW = numW ∧
      z₅.regs ExtLcpReg.rB = b ∧ z₅.regs ExtLcpReg.rTau = τ ∧
      z₅.regs ExtLcpReg.rN = n ∧ z₅.regs ExtLcpReg.rFdTbl = fdTbl ∧
      z₅.regs ExtLcpReg.rI = i ∧ z₅.regs ExtLcpReg.rJ = j ∧
      z₅.regs ExtLcpReg.rK = kv ∧ z₅.regs ExtLcpReg.rZero = 0 ∧
      z₅.regs ExtLcpReg.rGo = go ∧ z₅.regs ExtLcpReg.rRem = rem ∧
      z₅.regs ExtLcpReg.rU = packChunk b S (i + kv) rem ∧
      z₅.regs ExtLcpReg.wPos = j + kv ∧ z₅.mem = z₂.mem := by
    clear he3 he4 h4_efr h4_rfr hA
    have hf_u : Fits w (packChunk b S (i + kv) rem) :=
      (packChunk_lt hS _ rem).trans_le (Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_right b hrem_le).trans (le_of_lt hτb_lt_w)))
    refine WP.exists_execWithin ?_
    wram_exec [h4_res, h4_J, h4_K, hf_u, hf_n.of_le (by omega : j + kv ≤ _)]
    exact ⟨by wram_simp [h4_A], by wram_simp [h4_nw], by wram_simp [h4_B], by wram_simp [h4_T],
      by wram_simp [h4_N], by wram_simp [h4_Fd], by wram_simp [h4_I], by wram_simp [h4_J],
      by wram_simp [h4_K], by wram_simp [h4_Z], by wram_simp [h4_go], by wram_simp [h4_rem],
      by wram_simp, by wram_simp, h4_mem'⟩
  obtain ⟨z₅, he5, h5_A, h5_nw, h5_B, h5_T, h5_N, h5_Fd, h5_I, h5_J, h5_K, h5_Z, h5_go, h5_rem,
    h5_u, h5_wp, h5_mem⟩ := hs5
  obtain ⟨z₆, he6, ⟨h6_res, h6_mem, h6_efr⟩, h6_rfr⟩ :=
    ExecWithin.rename_post extLcpMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := rem) (S := S)
        (z₅.comap extLcpMap) hτ hb (le_of_lt hτb_lt_w) hrem_le hS
        (by change z₅.regs ExtLcpReg.rNumW = numW; exact h5_nw)
        (by change z₅.regs ExtLcpReg.rTau = τ; exact h5_T)
        (by change z₅.regs ExtLcpReg.rB = b; exact h5_B)
        (by change z₅.regs ExtLcpReg.rRem = rem; exact h5_rem)
        (by change Block.HoldsList (z₅.regs ExtLcpReg.rA) _ z₅.mem; rwa [h5_A, h5_mem])
        (by change Fits w (z₅.regs ExtLcpReg.rA + numW); rwa [h5_A])
        (by change Fits w (z₅.regs ExtLcpReg.wPos + 1); rw [h5_wp]; exact hf_n.of_le (by omega)))
  change z₆.regs ExtLcpReg.wRes = packChunk b S (z₅.regs ExtLcpReg.wPos) rem at h6_res
  rw [h5_wp] at h6_res
  have h6_mem' : z₆.mem = z₂.mem := h6_mem.trans h5_mem
  have h6_A : z₆.regs ExtLcpReg.rA = arr := (h6_efr 0 (by decide)).trans h5_A
  have h6_nw : z₆.regs ExtLcpReg.rNumW = numW := (h6_efr 1 (by decide)).trans h5_nw
  have h6_T : z₆.regs ExtLcpReg.rTau = τ := (h6_efr 2 (by decide)).trans h5_T
  have h6_B : z₆.regs ExtLcpReg.rB = b := (h6_efr 3 (by decide)).trans h5_B
  have h6_rem : z₆.regs ExtLcpReg.rRem = rem := (h6_efr 5 (by decide)).trans h5_rem
  have h6_N : z₆.regs ExtLcpReg.rN = n := (h6_rfr _ (extLcpMap_ne _ (by decide))).trans h5_N
  have h6_Fd : z₆.regs ExtLcpReg.rFdTbl = fdTbl :=
    (h6_rfr _ (extLcpMap_ne _ (by decide))).trans h5_Fd
  have h6_I : z₆.regs ExtLcpReg.rI = i := (h6_rfr _ (extLcpMap_ne _ (by decide))).trans h5_I
  have h6_J : z₆.regs ExtLcpReg.rJ = j := (h6_rfr _ (extLcpMap_ne _ (by decide))).trans h5_J
  have h6_K : z₆.regs ExtLcpReg.rK = kv := (h6_rfr _ (extLcpMap_ne _ (by decide))).trans h5_K
  have h6_Z : z₆.regs ExtLcpReg.rZero = 0 := (h6_rfr _ (extLcpMap_ne _ (by decide))).trans h5_Z
  have h6_go : z₆.regs ExtLcpReg.rGo = go := (h6_rfr _ (extLcpMap_ne _ (by decide))).trans h5_go
  have h6_u : z₆.regs ExtLcpReg.rU = packChunk b S (i + kv) rem :=
    (h6_rfr _ (extLcpMap_ne _ (by decide))).trans h5_u
  set uVal := packChunk b S (i + kv) rem
  set vVal := packChunk b S (j + kv) rem
  have hu_lt : uVal < 2 ^ (τ * b) := (packChunk_lt hS _ rem).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b hrem_le))
  have hv_lt : vVal < 2 ^ (τ * b) := (packChunk_lt hS _ rem).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b hrem_le))
  have hxor_lt : uVal ^^^ vVal < 2 ^ (τ * b) := Nat.xor_lt_two_pow hu_lt hv_lt
  have hfd_read : z₂.mem (fdTbl + (uVal ^^^ vVal)) = firstDiffFn b τ (uVal ^^^ vVal) :=
    hFd _ hxor_lt
  have hs7 : ∃ z₇, ExecWithin (B := .standard) w (ram[
      ExtLcpReg.t7 ← ExtLcpReg.rU ^^^ ExtLcpReg.wRes;
      ExtLcpReg.t7 ← ExtLcpReg.rFdTbl + ExtLcpReg.t7;
      ExtLcpReg.t7 ← *ExtLcpReg.t7 ]) z₆ z₇ 3 ∧
      z₇.regs ExtLcpReg.rA = arr ∧ z₇.regs ExtLcpReg.rNumW = numW ∧
      z₇.regs ExtLcpReg.rB = b ∧ z₇.regs ExtLcpReg.rTau = τ ∧
      z₇.regs ExtLcpReg.rN = n ∧ z₇.regs ExtLcpReg.rFdTbl = fdTbl ∧
      z₇.regs ExtLcpReg.rI = i ∧ z₇.regs ExtLcpReg.rJ = j ∧
      z₇.regs ExtLcpReg.rK = kv ∧ z₇.regs ExtLcpReg.rZero = 0 ∧
      z₇.regs ExtLcpReg.rGo = go ∧ z₇.regs ExtLcpReg.rRem = rem ∧
      z₇.regs ExtLcpReg.t7 = firstDiffFn b τ (uVal ^^^ vVal) ∧ z₇.mem = z₂.mem := by
    clear he3 he4 he5 he6 h4_efr h4_rfr h6_efr h6_rfr hA
    refine WP.exists_execWithin ?_
    wram_exec [h6_u, h6_res, h6_Fd, h6_mem', hfd_read,
      hf_fd.of_le (by omega : uVal ^^^ vVal ≤ _),
      hf_fd.of_le (by omega : fdTbl + (uVal ^^^ vVal) ≤ _)]
    exact ⟨by wram_simp [h6_A], by wram_simp [h6_nw], by wram_simp [h6_B], by wram_simp [h6_T],
      by wram_simp [h6_N], by wram_simp [h6_Fd], by wram_simp [h6_I], by wram_simp [h6_J],
      by wram_simp [h6_K], by wram_simp [h6_Z], by wram_simp [h6_go], by wram_simp [h6_rem],
      by wram_simp, h6_mem'⟩
  obtain ⟨z₇, he7, rest⟩ := hs7
  exact ⟨z₇, (he3.seq (he4.seq (he5.seq (he6.seq he7)))).mono (by omega), rest⟩

private theorem extendLcpRemCode_exec {w arr numW b τ n fdTbl i j kv go : ℕ} (z : Data 24)
    (hik : i + kv ≤ n) (hjk : j + kv ≤ n)
    (hAr : z.regs ExtLcpReg.rA = arr) (hnw : z.regs ExtLcpReg.rNumW = numW)
    (hBr : z.regs ExtLcpReg.rB = b) (hTr : z.regs ExtLcpReg.rTau = τ)
    (hNr : z.regs ExtLcpReg.rN = n) (hFdr : z.regs ExtLcpReg.rFdTbl = fdTbl)
    (hIr : z.regs ExtLcpReg.rI = i) (hJr : z.regs ExtLcpReg.rJ = j)
    (hKr : z.regs ExtLcpReg.rK = kv) (hZr : z.regs ExtLcpReg.rZero = 0)
    (hGo : z.regs ExtLcpReg.rGo = go)
    (hf0 : Fits w 0) (hf_n : Fits w (n + 1)) :
    ∃ z₂, ExecWithin w extendLcpRemCode z z₂ 12 ∧
      z₂.regs ExtLcpReg.rA = arr ∧ z₂.regs ExtLcpReg.rNumW = numW ∧
      z₂.regs ExtLcpReg.rB = b ∧ z₂.regs ExtLcpReg.rTau = τ ∧
      z₂.regs ExtLcpReg.rN = n ∧ z₂.regs ExtLcpReg.rFdTbl = fdTbl ∧
      z₂.regs ExtLcpReg.rI = i ∧ z₂.regs ExtLcpReg.rJ = j ∧
      z₂.regs ExtLcpReg.rK = kv ∧ z₂.regs ExtLcpReg.rZero = 0 ∧
      z₂.regs ExtLcpReg.rGo = go ∧
      z₂.regs ExtLcpReg.rRem = min τ (min (n - (i + kv)) (n - (j + kv))) ∧
      z₂.mem = z.mem := by
  set remMin := min (n - (i + kv)) (n - (j + kv))
  have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      ExtLcpReg.t7 ← ExtLcpReg.rI + ExtLcpReg.rK; ExtLcpReg.rRem ← ExtLcpReg.rN - ExtLcpReg.t7;
      ExtLcpReg.t8 ← ExtLcpReg.rJ + ExtLcpReg.rK; ExtLcpReg.t8 ← ExtLcpReg.rN - ExtLcpReg.t8;
      if ExtLcpReg.t8 < ExtLcpReg.rRem then [ ExtLcpReg.rRem ← ExtLcpReg.t8 ]
      else [ ExtLcpReg.t8 ← #0 ] ]) z z₁ 8 ∧
      z₁.regs ExtLcpReg.rA = arr ∧ z₁.regs ExtLcpReg.rNumW = numW ∧
      z₁.regs ExtLcpReg.rB = b ∧ z₁.regs ExtLcpReg.rTau = τ ∧
      z₁.regs ExtLcpReg.rN = n ∧ z₁.regs ExtLcpReg.rFdTbl = fdTbl ∧
      z₁.regs ExtLcpReg.rI = i ∧ z₁.regs ExtLcpReg.rJ = j ∧
      z₁.regs ExtLcpReg.rK = kv ∧ z₁.regs ExtLcpReg.rZero = 0 ∧
      z₁.regs ExtLcpReg.rGo = go ∧ z₁.regs ExtLcpReg.rRem = remMin ∧ z₁.mem = z.mem := by
    by_cases hlt : n - (j + kv) < n - (i + kv) <;> refine WP.exists_execWithin ?_
    · wram_exec [hIr, hJr, hKr, hNr, hlt, hf_n.of_le (by omega : i + kv ≤ _),
        hf_n.of_le (by omega : n - (i + kv) ≤ _), hf_n.of_le (by omega : j + kv ≤ _),
        hf_n.of_le (by omega : n - (j + kv) ≤ _)]
      exact ⟨by wram_simp [hAr], by wram_simp [hnw], by wram_simp [hBr], by wram_simp [hTr],
        by wram_simp [hNr], by wram_simp [hFdr], by wram_simp [hIr], by wram_simp [hJr],
        by wram_simp [hKr], by wram_simp [hZr], by wram_simp [hGo],
        by wram_simp [remMin]; omega, rfl⟩
    · wram_exec [hIr, hJr, hKr, hNr, hlt, hf0, hf_n.of_le (by omega : i + kv ≤ _),
        hf_n.of_le (by omega : n - (i + kv) ≤ _), hf_n.of_le (by omega : j + kv ≤ _),
        hf_n.of_le (by omega : n - (j + kv) ≤ _)]
      exact ⟨by wram_simp [hAr], by wram_simp [hnw], by wram_simp [hBr], by wram_simp [hTr],
        by wram_simp [hNr], by wram_simp [hFdr], by wram_simp [hIr], by wram_simp [hJr],
        by wram_simp [hKr], by wram_simp [hZr], by wram_simp [hGo],
        by wram_simp [remMin]; omega, rfl⟩
  obtain ⟨z₁, he1, h1_A, h1_nw, h1_B, h1_T, h1_N, h1_Fd, h1_I, h1_J, h1_K, h1_Z, h1_go,
    h1_remMin, h1_mem⟩ := hs1
  have hs2 : ∃ z₂, ExecWithin (B := .standard) w (ram[
      if ExtLcpReg.rTau < ExtLcpReg.rRem then [ ExtLcpReg.rRem ← ExtLcpReg.rTau ]
      else [ ExtLcpReg.t8 ← #0 ] ]) z₁ z₂ 4 ∧
      z₂.regs ExtLcpReg.rA = arr ∧ z₂.regs ExtLcpReg.rNumW = numW ∧
      z₂.regs ExtLcpReg.rB = b ∧ z₂.regs ExtLcpReg.rTau = τ ∧
      z₂.regs ExtLcpReg.rN = n ∧ z₂.regs ExtLcpReg.rFdTbl = fdTbl ∧
      z₂.regs ExtLcpReg.rI = i ∧ z₂.regs ExtLcpReg.rJ = j ∧
      z₂.regs ExtLcpReg.rK = kv ∧ z₂.regs ExtLcpReg.rZero = 0 ∧
      z₂.regs ExtLcpReg.rGo = go ∧ z₂.regs ExtLcpReg.rRem = min τ remMin ∧ z₂.mem = z.mem := by
    clear he1
    by_cases hlt : τ < remMin <;> refine WP.exists_execWithin ?_
    · wram_exec [h1_T, h1_remMin, hlt]
      exact ⟨by wram_simp [h1_A], by wram_simp [h1_nw], by wram_simp [h1_B], by wram_simp [h1_T],
        by wram_simp [h1_N], by wram_simp [h1_Fd], by wram_simp [h1_I], by wram_simp [h1_J],
        by wram_simp [h1_K], by wram_simp [h1_Z], by wram_simp [h1_go], by wram_simp; omega, h1_mem⟩
    · wram_exec [h1_T, h1_remMin, hlt, hf0]
      exact ⟨by wram_simp [h1_A], by wram_simp [h1_nw], by wram_simp [h1_B], by wram_simp [h1_T],
        by wram_simp [h1_N], by wram_simp [h1_Fd], by wram_simp [h1_I], by wram_simp [h1_J],
        by wram_simp [h1_K], by wram_simp [h1_Z], by wram_simp [h1_go], by wram_simp; omega, h1_mem⟩
  obtain ⟨z₂, he2, rest⟩ := hs2
  exact ⟨z₂, (he1.seq he2).mono (by omega), rest⟩

private theorem extendLcpUpdateCode_exec {w arr numW b τ n fdTbl i j kv go rem fdVal : ℕ}
    (z₇ : Data 24)
    (hAr : z₇.regs ExtLcpReg.rA = arr) (hnw : z₇.regs ExtLcpReg.rNumW = numW)
    (hBr : z₇.regs ExtLcpReg.rB = b) (hTr : z₇.regs ExtLcpReg.rTau = τ)
    (hNr : z₇.regs ExtLcpReg.rN = n) (hFdr : z₇.regs ExtLcpReg.rFdTbl = fdTbl)
    (hIr : z₇.regs ExtLcpReg.rI = i) (hJr : z₇.regs ExtLcpReg.rJ = j)
    (hKr : z₇.regs ExtLcpReg.rK = kv) (hZr : z₇.regs ExtLcpReg.rZero = 0)
    (hGo : z₇.regs ExtLcpReg.rGo = go) (hRem : z₇.regs ExtLcpReg.rRem = rem)
    (hT7 : z₇.regs ExtLcpReg.t7 = fdVal)
    (hf0 : Fits w 0) (hf_kd : Fits w (kv + min rem fdVal)) :
    let d := min rem fdVal
    ∃ z', ExecWithin w extendLcpUpdateCode z₇ z' 9 ∧
      z'.regs ExtLcpReg.rA = arr ∧ z'.regs ExtLcpReg.rNumW = numW ∧
      z'.regs ExtLcpReg.rB = b ∧ z'.regs ExtLcpReg.rTau = τ ∧
      z'.regs ExtLcpReg.rN = n ∧ z'.regs ExtLcpReg.rFdTbl = fdTbl ∧
      z'.regs ExtLcpReg.rI = i ∧ z'.regs ExtLcpReg.rJ = j ∧
      z'.regs ExtLcpReg.rZero = 0 ∧
      z'.regs ExtLcpReg.rK = kv + d ∧
      z'.regs ExtLcpReg.rGo = (if d < τ then 0 else go) ∧
      z'.mem = z₇.mem := by
  unfold extendLcpUpdateCode
  set d := min rem fdVal
  by_cases h1 : rem < fdVal
  · have hd_eq : rem = d := by omega
    have hf_kr : Fits w (kv + rem) := by simpa only [hd_eq] using hf_kd
    by_cases h2 : d < τ <;> refine WP.exists_execWithin ?_
    · wram_exec [hRem, hT7, hKr, hTr, h1, show rem < τ by omega, hf0, hf_kr]
      exact ⟨by wram_simp [hAr], by wram_simp [hnw], by wram_simp [hBr], by wram_simp [hTr],
        by wram_simp [hNr], by wram_simp [hFdr], by wram_simp [hIr], by wram_simp [hJr],
        by wram_simp [hZr], by wram_simp [hd_eq], by wram_simp [h2], rfl⟩
    · wram_exec [hRem, hT7, hKr, hTr, h1, show ¬ (rem < τ) by omega, hf0, hf_kr]
      exact ⟨by wram_simp [hAr], by wram_simp [hnw], by wram_simp [hBr], by wram_simp [hTr],
        by wram_simp [hNr], by wram_simp [hFdr], by wram_simp [hIr], by wram_simp [hJr],
        by wram_simp [hZr], by wram_simp [hd_eq], by wram_simp [h2, hGo], rfl⟩
  · have hd_eq : fdVal = d := by omega
    have hf_kf : Fits w (kv + fdVal) := by simpa only [hd_eq] using hf_kd
    by_cases h2 : d < τ <;> refine WP.exists_execWithin ?_
    · wram_exec [hRem, hT7, hKr, hTr, h1, show fdVal < τ by omega, hf0, hf_kf]
      exact ⟨by wram_simp [hAr], by wram_simp [hnw], by wram_simp [hBr], by wram_simp [hTr],
        by wram_simp [hNr], by wram_simp [hFdr], by wram_simp [hIr], by wram_simp [hJr],
        by wram_simp [hZr], by wram_simp [hd_eq], by wram_simp [h2], rfl⟩
    · wram_exec [hRem, hT7, hKr, hTr, h1, show ¬ (fdVal < τ) by omega, hf0, hf_kf]
      exact ⟨by wram_simp [hAr], by wram_simp [hnw], by wram_simp [hBr], by wram_simp [hTr],
        by wram_simp [hNr], by wram_simp [hFdr], by wram_simp [hIr], by wram_simp [hJr],
        by wram_simp [hZr], by wram_simp [hd_eq], by wram_simp [h2, hGo], rfl⟩

private theorem min_min_eq_of_lt {τ a b c : ℕ} (hc : c ≤ min a b)
    (hlt : min (min τ (min a b)) c < τ) : min (min τ (min a b)) c = c := by omega

/-- `extendLcpCode` computes `k0 + Δ` where `Δ = List.lcpLen (S.drop (i + k0)) (S.drop (j + k0))`
in at most `120 * (Δ / τ + 1) + 10` Word-RAM instructions without modifying memory, preserving
registers `0..7`. -/
theorem extendLcpCode_exec {w b τ i j k0 : ℕ} {S : List ℕ} (x : Data 24)
    (hb : 1 ≤ b) (hτ : 1 ≤ τ) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hi : i + k0 ≤ S.length) (hj : j + k0 ≤ S.length)
    (hnumW : x.regs ExtLcpReg.rNumW = (S.length + τ - 1) / τ)
    (hB_reg : x.regs ExtLcpReg.rB = b)
    (hTau_reg : x.regs ExtLcpReg.rTau = τ)
    (hN_reg : x.regs ExtLcpReg.rN = S.length)
    (hI_reg : x.regs ExtLcpReg.rI = i)
    (hJ_reg : x.regs ExtLcpReg.rJ = j)
    (hK_reg : x.regs ExtLcpReg.rK = k0)
    (hA : Block.HoldsList (x.regs ExtLcpReg.rA) (packString b τ S) x.mem)
    (hFd : ∀ d < 2 ^ (τ * b), x.mem (x.regs ExtLcpReg.rFdTbl + d) = firstDiffFn b τ d)
    (hf_A : Fits w (x.regs ExtLcpReg.rA + (S.length + τ - 1) / τ))
    (hf_fd : Fits w (x.regs ExtLcpReg.rFdTbl + 2 ^ (τ * b)))
    (hf_n : Fits w (S.length + 1)) :
    let Δ := List.lcpLen (S.drop (i + k0)) (S.drop (j + k0))
    ∃ y, ExecWithin w extendLcpCode x y (120 * (Δ / τ + 1) + 10) ∧
      y.regs ExtLcpReg.rK = k0 + Δ ∧
      y.mem = x.mem ∧
      ∀ r : Fin 24, r.val < 8 → y.regs r = x.regs r := by
  intro Δ
  set arr := x.regs ExtLcpReg.rA
  set fdTbl := x.regs ExtLcpReg.rFdTbl
  set n := S.length
  set numW := (n + τ - 1) / τ
  set kFin := k0 + Δ
  have hΔ_le_i : kFin ≤ n - i := by
    have := List.lcpLen_le_length_left (S.drop (i + k0)) (S.drop (j + k0))
    simp only [List.length_drop] at this; omega
  have hΔ_le_j : kFin ≤ n - j := by
    have := List.lcpLen_le_length_right (S.drop (i + k0)) (S.drop (j + k0))
    simp only [List.length_drop] at this; omega
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have hf1 : Fits w 1 := hf_n.of_le (by omega)
  let I (z : Data 24) : Prop :=
    z.regs ExtLcpReg.rA = arr ∧ z.regs ExtLcpReg.rNumW = numW ∧
    z.regs ExtLcpReg.rB = b ∧ z.regs ExtLcpReg.rTau = τ ∧
    z.regs ExtLcpReg.rN = n ∧ z.regs ExtLcpReg.rFdTbl = fdTbl ∧
    z.regs ExtLcpReg.rI = i ∧ z.regs ExtLcpReg.rJ = j ∧
    z.regs ExtLcpReg.rZero = 0 ∧
    k0 ≤ z.regs ExtLcpReg.rK ∧ z.regs ExtLcpReg.rK ≤ kFin ∧
    (z.regs ExtLcpReg.rGo = 0 → z.regs ExtLcpReg.rK = kFin) ∧
    z.mem = x.mem
  let Φ (z : Data 24) : ℕ :=
    if z.regs ExtLcpReg.rGo = 0 then 0 else 120 * ((kFin - z.regs ExtLcpReg.rK) / τ + 1)
  have hinit : ∃ x₀, ExecWithin (B := .standard) w
      (ram[ ExtLcpReg.rZero ← #0; ExtLcpReg.rGo ← #1 ]) x x₀ 2 ∧
      I x₀ ∧ x₀.regs ExtLcpReg.rK = k0 ∧ x₀.regs ExtLcpReg.rGo = 1 := by
    refine WP.exists_execWithin ?_
    wram_exec [hf0, hf1]
    exact ⟨⟨by wram_simp [arr], by wram_simp [hnumW], by wram_simp [hB_reg],
      by wram_simp [hTau_reg], by wram_simp [hN_reg], by wram_simp [fdTbl],
      by wram_simp [hI_reg], by wram_simp [hJ_reg], by wram_simp,
      by wram_simp [hK_reg]; exact le_rfl,
      by wram_simp [hK_reg]; omega, fun h ↦ by wram_simp at h, rfl⟩,
      by wram_simp [hK_reg], by wram_simp⟩
  obtain ⟨x₀, he_init, hIx₀, hx₀_k, hx₀_go⟩ := hinit
  have hstep : ∀ z, I z → (Cond.lt ExtLcpReg.rZero ExtLcpReg.rGo).Holds z →
      ∃ z' Tsteps, ExecWithin w extendLcpBody z z' Tsteps ∧ I z' ∧ Tsteps + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hAr, hnw, hBr, hTr, hNr, hFdr, hIr, hJr, hZr, hkge, hkle, hstop_k, hmem⟩ hc
    have hgo_pos : 0 < z.regs ExtLcpReg.rGo := by simpa only [Cond.holds_lt, hZr] using hc
    set kv := z.regs ExtLcpReg.rK
    set go := z.regs ExtLcpReg.rGo
    have hik_le : i + kv ≤ n := by omega
    have hjk_le : j + kv ≤ n := by omega
    have hrem_lcp : List.lcpLen (S.drop (i + kv)) (S.drop (j + kv)) = kFin - kv := by
      have h1 := lcpLen_drop_add S (pos1 := i + k0) (pos2 := j + k0) (d := kv - k0) (by omega)
      have h2 : i + k0 + (kv - k0) = i + kv := by omega
      have h3 : j + k0 + (kv - k0) = j + kv := by omega
      rw [h2, h3] at h1; omega
    set remMin := min (n - (i + kv)) (n - (j + kv))
    set rem := min τ remMin
    obtain ⟨z₂, heRem, h2_A, h2_nw, h2_B, h2_T, h2_N, h2_Fd, h2_I, h2_J, h2_K, h2_Z, h2_go,
      h2_rem, h2_mem⟩ :=
      extendLcpRemCode_exec z hik_le hjk_le hAr hnw hBr hTr hNr hFdr hIr hJr rfl hZr rfl hf0 hf_n
    change z₂.regs ExtLcpReg.rRem = rem at h2_rem
    have h2_mem' : z₂.mem = x.mem := h2_mem.trans hmem
    by_cases hrem0 : rem = 0
    · have hce : (Cond.eq ExtLcpReg.rRem ExtLcpReg.rZero).Holds z₂ := by
        simp only [Cond.holds_eq, h2_rem, h2_Z, hrem0]
      have hk_eq_fin : kv = kFin := by
        have hle_rm : kFin - kv ≤ remMin := by omega
        omega
      have hset0 : ExecWithin (B := .standard) w (ram[ ExtLcpReg.rGo ← #0 ]) z₂
          (z₂.set ExtLcpReg.rGo 0) 1 := (Exec.const hf0).within
      refine ⟨z₂.set ExtLcpReg.rGo 0, 16,
        (heRem.seq (ExecWithin.branch_pos hce hset0)).mono (by omega),
        ⟨by simp +decide [h2_A], by simp +decide [h2_nw], by simp +decide [h2_B],
         by simp +decide [h2_T], by simp +decide [h2_N], by simp +decide [h2_Fd],
         by simp +decide [h2_I], by simp +decide [h2_J], by simp +decide [h2_Z],
         by simp +decide [h2_K, hkge], by simp +decide [h2_K, hkle],
         fun _ ↦ by simp +decide [h2_K, hk_eq_fin], h2_mem'⟩,
        by
          dsimp only [Φ]
          have hgz : z.regs ExtLcpReg.rGo ≠ 0 := by omega
          simp only [Data.set_regs, Function.update_self, hgz, ↓reduceIte]
          exact le_trans (by decide : 16 + 2 + 0 ≤ 120)
            (Nat.le_mul_of_pos_right 120 (Nat.succ_pos _))⟩
    · have hnce : ¬ (Cond.eq ExtLcpReg.rRem ExtLcpReg.rZero).Holds z₂ := by
        simp only [Cond.holds_eq, h2_rem, h2_Z]; exact hrem0
      have hrem_le_τ : rem ≤ τ := min_le_left _ _
      obtain ⟨z₇, he3, h7_A, h7_nw, h7_B, h7_T, h7_N, h7_Fd, h7_I, h7_J, h7_K, h7_Z, h7_go,
        h7_rem, h7_t7, h7_mem⟩ :=
        extendLcpFetchCode_exec z₂ hb hτ hrem_le_τ hS (by omega) (by omega) h2_A h2_nw h2_B h2_T
          h2_N h2_Fd h2_I h2_J h2_K h2_Z h2_rem (h2_mem'.symm ▸ hA) (h2_mem'.symm ▸ hFd) hf_A hf_fd
          hf_n
      set fdVal := z₇.regs ExtLcpReg.t7
      have hmin_eq : min rem fdVal = min rem (kFin - kv) := by
        rw [show fdVal = firstDiffFn b τ (packChunk b S (i + kv) rem ^^^ packChunk b S (j + kv) rem)
          from h7_t7, ← hrem_lcp]
        exact min_firstDiffFn_xor_eq_lcpLen hrem_le_τ hS (by omega) (by omega)
      have hkd_fit : Fits w (kv + min rem fdVal) := by
        rw [hmin_eq]; exact hf_n.of_le (by have := min_le_right rem (kFin - kv); omega)
      obtain ⟨z', he4, h'_A, h'_nw, h'_B, h'_T, h'_N, h'_Fd, h'_I, h'_J, h'_Z, h'_K, h'_go,
        h'_mem⟩ :=
        extendLcpUpdateCode_exec z₇ h7_A h7_nw h7_B h7_T h7_N h7_Fd h7_I h7_J h7_K h7_Z
          (h7_go.trans h2_go) h7_rem rfl hf0 hkd_fit
      set dVal := min rem (kFin - kv)
      have h'_K' : z'.regs ExtLcpReg.rK = kv + dVal := by rwa [hmin_eq] at h'_K
      have h'_go' : z'.regs ExtLcpReg.rGo = (if dVal < τ then 0 else go) := by
        rwa [hmin_eq] at h'_go
      have hd_le_diff : dVal ≤ kFin - kv := min_le_right _ _
      have hd_done : dVal < τ → kv + dVal = kFin := fun hlt ↦ by
        have h1 : kFin - kv ≤ n - (i + kv) := by
          rw [← Nat.sub_sub]; exact Nat.sub_le_sub_right hΔ_le_i kv
        have h2 : kFin - kv ≤ n - (j + kv) := by
          rw [← Nat.sub_sub]; exact Nat.sub_le_sub_right hΔ_le_j kv
        have heq := min_min_eq_of_lt (τ := τ) (a := n - (i + kv)) (b := n - (j + kv))
          (c := kFin - kv) (le_min h1 h2) hlt
        change dVal = kFin - kv at heq
        rw [heq]; exact Nat.add_sub_of_le hkle
      have hIz' : I z' :=
        ⟨h'_A, h'_nw, h'_B, h'_T, h'_N, h'_Fd, h'_I, h'_J, h'_Z,
          h'_K'.symm ▸ le_trans hkge (Nat.le_add_right kv dVal),
          h'_K'.symm ▸ (Nat.add_le_add_left hd_le_diff kv).trans
            (le_of_eq (Nat.add_sub_of_le hkle)),
          fun hgo0 ↦ by
            rw [h'_go'] at hgo0
            split_ifs at hgo0 with hdt
            · rw [h'_K']; exact hd_done hdt
            · exact absurd hgo0 (by omega),
          h'_mem.trans (h7_mem.trans h2_mem')⟩
      refine ⟨z', 112, (heRem.seq (ExecWithin.branch_neg hnce (he3.seq he4))).mono
        (by omega), hIz', ?_⟩
      dsimp only [Φ]
      have hgz : z.regs ExtLcpReg.rGo ≠ 0 := by omega
      simp only [hgz, ↓reduceIte, h'_go', h'_K']
      by_cases hdt : dVal < τ
      · simp only [hdt, ↓reduceIte]
        exact le_trans (by decide : 112 + 2 + 0 ≤ 120)
          (Nat.le_mul_of_pos_right 120 (Nat.succ_pos _))
      · have hgo_ne : go ≠ 0 := by omega
        simp only [hdt, hgo_ne, ↓reduceIte]
        have hd_eq : dVal = τ :=
          Nat.le_antisymm ((min_le_left rem (kFin - kv)).trans (min_le_left τ remMin))
            (Nat.le_of_not_lt hdt)
        have hτ_le_diff : τ ≤ kFin - kv := hd_eq ▸ hd_le_diff
        have hsub : kFin - (kv + dVal) = (kFin - kv) - τ := by
          rw [hd_eq, ← Nat.sub_sub]
        have hdiv_drop : ((kFin - kv) - τ) / τ + 1 = (kFin - kv) / τ := by
          have hadd := Nat.add_div_right ((kFin - kv) - τ) hτ
          rw [Nat.sub_add_cancel hτ_le_diff] at hadd
          exact hadd.symm
        rw [hsub, hdiv_drop]
        exact Nat.le_trans (Nat.add_le_add_right (by decide : 112 + 2 ≤ 120) _)
          (le_of_eq (by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]))
  obtain ⟨y, hloop, ⟨hAr, hnw, hBr, hTr, hNr, hFdr, hIr, hJr, hZr, _, _, hstop_k, hmem⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hgo0 : y.regs ExtLcpReg.rGo = 0 := by simp only [Cond.holds_lt, hZr, not_lt] at hstop; omega
  have hΦ0 : Φ x₀ = 120 * (Δ / τ + 1) := by
    dsimp only [Φ]
    simp only [hx₀_go, hx₀_k, Nat.one_ne_zero, ↓reduceIte, show kFin - k0 = Δ by omega]
  refine ⟨y, (he_init.seq hloop).mono (by omega), hstop_k hgo0, hmem, fun r hr ↦ ?_⟩
  fin_cases r <;> dsimp only at hr ⊢ <;>
    first | exact hAr | exact hnw.trans hnumW.symm | exact hBr.trans hB_reg.symm
          | exact hTr.trans hTau_reg.symm | exact hNr.trans hN_reg.symm | exact hFdr
          | exact hIr.trans hI_reg.symm | exact hJr.trans hJ_reg.symm | omega

end Papers.arxiv_2411_03784
