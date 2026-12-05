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

public import Papers.arxiv_2411_03784.WordRAM.PackedOps

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Packed Repacking, `(τ + s)`-Window Extraction, and `O(1 + Δ/τ)` LCP Extension

This module implements and verifies three higher-level Word-RAM subroutines built on
`extractPackedCode` and the Four-Russians tables from `WordRAM.PackedOps`:
* `repackBothCode`: repacks `packString b K T` (`τ ≤ K`) into uniform `τ`-packed arrays
  `A = packString b τ T` and `AR = packString b τ T.reverse` in `O(n / τ)` time using `revChunkTbl`.
* `extractWindowCode`: extracts a `(τ + s)`-letter packed window from `packString b τ S` in `O(1)`
  time (two `extractPackedCode` calls + one shift-add).
* `extendLcpCode`: advances `k` by `Δ = List.lcpLen (S.drop (i + k0)) (S.drop (j + k0))` in
  `O(1 + Δ / τ)` Word-RAM time using `extractPackedCode`, bitwise XOR, and `firstDiffTbl`.

## Main definitions

* `Papers.arxiv_2411_03784.RepackReg`, `repackBothCode`.
* `Papers.arxiv_2411_03784.WinReg`, `extractWindowCode`.
* `Papers.arxiv_2411_03784.ExtLcpReg`, `extendLcpCode`.

## Main results

* `Papers.arxiv_2411_03784.repackBothCode_exec`: `≤ 120 * ((|T| + τ - 1) / τ) + 15` steps.
* `Papers.arxiv_2411_03784.extractWindowCode_exec`: `≤ 95` steps, zero memory writes.
* `Papers.arxiv_2411_03784.extendLcpCode_exec`: `≤ 120 * (Δ / τ + 1) + 10` steps, zero memory
  writes.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.DataStructure

/-! ## Pure chunk-splitting and reverse-chunk lemmas -/

/-- Beyond `S.length`, padding a chunk from `rem` to `τ` leaves `packChunk` unchanged. -/
theorem packChunk_eq_of_ge_length {b pos rem τ : ℕ} {S : List ℕ}
    (hS : ∀ c ∈ S, c < 2 ^ b) (hrem : rem ≤ τ) (hlen : S.length ≤ pos + rem) :
    packChunk b S pos rem = packChunk b S pos τ := by
  have hlt1 : packChunk b S pos rem < 2 ^ (τ * b) :=
    (packChunk_lt hS pos rem).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b hrem))
  refine eq_of_forall_laneGet_eq_of_lt hlt1 (packChunk_lt hS pos τ) fun j hj ↦ ?_
  rw [laneGet_packChunk hS, laneGet_packChunk hS]
  simp only [hj, ↓reduceIte]
  by_cases hjr : j < rem
  · simp only [hjr, ↓reduceIte]
  · simp only [hjr, ↓reduceIte]
    have hge : S.length ≤ pos + j := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]

/-- Unified reverse-chunk identity for both full (`rem = τ`) and last partial (`rem = n - pos`)
blocks of `T.reverse`. -/
theorem revChunkFn_div_eq_packChunk_reverse {b τ pos rem : ℕ} {T : List ℕ}
    (hT : ∀ c ∈ T, c < 2 ^ b) (hrem_le : rem ≤ τ) (hpos_rem : pos + rem ≤ T.length)
    (hpad : rem < τ → pos + rem = T.length) :
    revChunkFn b τ (packChunk b T (T.length - (pos + rem)) rem) / 2 ^ ((τ - rem) * b) =
      packChunk b T.reverse pos τ := by
  have hTrev : ∀ c ∈ T.reverse, c < 2 ^ b := fun c hc ↦ hT c (List.mem_reverse.mp hc)
  let L : List ℕ :=
    List.ofFn fun i : Fin τ ↦ if i.val < rem then T.getD (T.length - (pos + rem) + i.val) 0 else 0
  have hL_len : L.length = τ := by simp [L]
  have hL : ∀ c ∈ L, c < 2 ^ b := by
    intro c hc
    simp only [L, List.mem_ofFn] at hc
    obtain ⟨i, rfl⟩ := hc
    split_ifs with hi
    · have hidx : T.length - (pos + rem) + i.val < T.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact hT _ (List.getElem_mem hidx)
    · positivity
  have hLrev : ∀ c ∈ L.reverse, c < 2 ^ b := fun c hc ↦ hL c (List.mem_reverse.mp hc)
  have hchunk_L : packChunk b T (T.length - (pos + rem)) rem = packChunk b L 0 τ := by
    have hlt1 : packChunk b T (T.length - (pos + rem)) rem < 2 ^ (τ * b) :=
      (packChunk_lt hT _ rem).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b hrem_le))
    refine eq_of_forall_laneGet_eq_of_lt hlt1 (packChunk_lt hL 0 τ) fun j hj ↦ ?_
    rw [laneGet_packChunk hT, laneGet_packChunk hL]
    simp only [hj, ↓reduceIte, Nat.zero_add, L, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      ↓reduceDIte, Option.getD_some]
  have hrev_L : revChunkFn b τ (packChunk b L 0 τ) = packChunk b L.reverse 0 τ := by
    have h := revChunkFn_packChunk hL (pos := 0) (by omega : 0 + τ ≤ L.length)
    simpa only [hL_len, Nat.sub_zero, Nat.sub_self] using h
  rw [hchunk_L, hrev_L]
  have hdiv_lt : packChunk b L.reverse 0 τ / 2 ^ ((τ - rem) * b) < 2 ^ (τ * b) :=
    (Nat.div_le_self _ _).trans_lt (packChunk_lt hLrev 0 τ)
  refine eq_of_forall_laneGet_eq_of_lt hdiv_lt (packChunk_lt hTrev pos τ) fun j hj ↦ ?_
  rw [laneGet_div_pow_mul, laneGet_packChunk hLrev, laneGet_packChunk hTrev]
  simp only [hj, ↓reduceIte, Nat.zero_add]
  by_cases hjr : j < rem
  · have hidx : τ - rem + j < τ := by omega
    have hidx_rev : τ - rem + j < L.reverse.length := by
      simp only [List.length_reverse, hL_len]; omega
    simp only [hidx, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_rev,
      Option.getD_some, List.getElem_reverse]
    have h1 : T.length - (pos + rem) + (τ - 1 - (τ - rem + j)) < T.length := by omega
    have h2 : pos + j < T.reverse.length := by simp only [List.length_reverse]; omega
    have hlt_rem : τ - 1 - (τ - rem + j) < rem := by omega
    simp only [L, List.getElem_ofFn, List.length_ofFn, hlt_rem, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some, List.getElem_reverse]
    congr 1; omega
  · have hge_τ : ¬ (τ - rem + j < τ) := by omega
    have hrem_lt : rem < τ := by omega
    have hpos_ge : T.reverse.length ≤ pos + j := by
      simp only [List.length_reverse]; have := hpad hrem_lt; omega
    simp only [hge_τ, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_none hpos_ge,
      Option.getD_none]

/-- Concatenation identity for packed chunks:
`packChunk b S pos (τ + s) = packChunk b S pos τ + packChunk b S (pos + τ) s * 2 ^ (τ * b)`. -/
theorem packChunk_add {b pos τ s : ℕ} {S : List ℕ} (hS : ∀ c ∈ S, c < 2 ^ b) :
    packChunk b S pos (τ + s) =
      packChunk b S pos τ + packChunk b S (pos + τ) s * 2 ^ (τ * b) := by
  set lo := packChunk b S pos τ
  set hi := packChunk b S (pos + τ) s
  have hlo : lo < 2 ^ (τ * b) := packChunk_lt hS pos τ
  have hhi : hi < 2 ^ (s * b) := packChunk_lt hS (pos + τ) s
  have hrhs_lt : lo + hi * 2 ^ (τ * b) < 2 ^ ((τ + s) * b) := by
    have hpow : 2 ^ (s * b) * 2 ^ (τ * b) = 2 ^ ((τ + s) * b) := by
      rw [← pow_add, ← Nat.add_mul, Nat.add_comm]
    calc lo + hi * 2 ^ (τ * b)
        < 2 ^ (τ * b) + hi * 2 ^ (τ * b) := Nat.add_lt_add_right hlo _
      _ = (hi + 1) * 2 ^ (τ * b) := by ring
      _ ≤ 2 ^ (s * b) * 2 ^ (τ * b) := Nat.mul_le_mul_right _ hhi
      _ = 2 ^ ((τ + s) * b) := hpow
  refine eq_of_forall_laneGet_eq_of_lt (packChunk_lt hS pos (τ + s)) hrhs_lt fun j hj ↦ ?_
  rw [laneGet_packChunk hS]
  simp only [hj, ↓reduceIte, laneGet_eq_div_mod]
  by_cases hjτ : j < τ
  · have hpow1 : 2 ^ (τ * b) = 2 ^ ((τ - j) * b) * 2 ^ (j * b) := by
      rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hjτ)]
    have hdiv : (lo + hi * 2 ^ (τ * b)) / 2 ^ (j * b) =
        lo / 2 ^ (j * b) + hi * 2 ^ ((τ - j) * b) := by
      rw [hpow1, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    have hpow2 : 2 ^ ((τ - j) * b) = 2 ^ ((τ - j - 1) * b) * 2 ^ b := by
      rw [← pow_add, show (τ - j - 1) * b + b = ((τ - j - 1) + 1) * b by ring,
        Nat.sub_add_cancel (by omega : 1 ≤ τ - j)]
    rw [hdiv, hpow2, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    have hlg := laneGet_packChunk hS pos τ j
    simpa only [hjτ, ↓reduceIte, laneGet_eq_div_mod] using hlg.symm
  · have hpow1 : 2 ^ (j * b) = 2 ^ (τ * b) * 2 ^ ((j - τ) * b) := by
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_not_lt hjτ)]
    rw [hpow1, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hlo, Nat.zero_add]
    have hlg := laneGet_packChunk hS (pos + τ) s (j - τ)
    simp only [show j - τ < s by omega, ↓reduceIte, laneGet_eq_div_mod,
      show pos + τ + (j - τ) = pos + j by omega] at hlg
    exact hlg.symm

/-- Extending an LCP by `d ≤ lcpLen (S.drop pos1) (S.drop pos2)` satisfies
`lcpLen (S.drop pos1) (S.drop pos2) = d + lcpLen (S.drop (pos1 + d)) (S.drop (pos2 + d))`. -/
theorem lcpLen_drop_add {α : Type*} [DecidableEq α] (S : List α) {pos1 pos2 d : ℕ}
    (hd : d ≤ List.lcpLen (S.drop pos1) (S.drop pos2)) :
    List.lcpLen (S.drop pos1) (S.drop pos2) =
      d + List.lcpLen (S.drop (pos1 + d)) (S.drop (pos2 + d)) := by
  have hle1 : d ≤ (S.drop pos1).length := ((List.le_lcpLen_iff).mp hd).1
  have hle2 : d ≤ (S.drop pos2).length := ((List.le_lcpLen_iff).mp hd).2.1
  have htake : (S.drop pos1).take d = (S.drop pos2).take d := ((List.le_lcpLen_iff).mp hd).2.2
  simp only [List.length_drop] at hle1 hle2
  apply Nat.le_antisymm
  · set k := List.lcpLen (S.drop pos1) (S.drop pos2)
    have hkd : k - d ≤ List.lcpLen (S.drop (pos1 + d)) (S.drop (pos2 + d)) := by
      have hk := (List.le_lcpLen_iff).mp (le_refl k)
      simp only [List.length_drop] at hk
      rw [List.le_lcpLen_iff]
      refine ⟨by simp only [List.length_drop]; omega, by simp only [List.length_drop]; omega, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]; omega
      · intro i hi1 hi2
        simp only [List.length_take, List.length_drop] at hi1
        simp only [List.getElem_take, List.getElem_drop]
        have hlen_k : d + i < ((S.drop pos1).take k).length := by
          simp only [List.length_take, List.length_drop]; omega
        have hg := congrArg (fun l : List α ↦ l[d + i]?) hk.2.2
        rw [List.getElem?_eq_getElem hlen_k, List.getElem?_eq_getElem (hk.2.2 ▸ hlen_k)] at hg
        have hv := Option.some.inj hg
        simp only [List.getElem_take, List.getElem_drop] at hv
        simpa only [Nat.add_assoc] using hv
    omega
  · set r := List.lcpLen (S.drop (pos1 + d)) (S.drop (pos2 + d))
    have hr := (List.le_lcpLen_iff).mp (le_refl r)
    simp only [List.length_drop] at hr
    rw [List.le_lcpLen_iff]
    refine ⟨by simp only [List.length_drop]; omega, by simp only [List.length_drop]; omega, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop] at hi1
      simp only [List.getElem_take, List.getElem_drop]
      by_cases hid : i < d
      · have hlen_d : i < ((S.drop pos1).take d).length := by
          simp only [List.length_take, List.length_drop]; omega
        have hg := congrArg (fun l : List α ↦ l[i]?) htake
        rw [List.getElem?_eq_getElem hlen_d, List.getElem?_eq_getElem (htake ▸ hlen_d)] at hg
        have hv := Option.some.inj hg
        simpa only [List.getElem_take, List.getElem_drop] using hv
      · have hlen_r : i - d < ((S.drop (pos1 + d)).take r).length := by
          simp only [List.length_take, List.length_drop]; omega
        have hg := congrArg (fun l : List α ↦ l[i - d]?) hr.2.2
        rw [List.getElem?_eq_getElem hlen_r, List.getElem?_eq_getElem (hr.2.2 ▸ hlen_r)] at hg
        have hv := Option.some.inj hg
        simp only [List.getElem_take, List.getElem_drop,
          show pos1 + d + (i - d) = pos1 + i by omega,
          show pos2 + d + (i - d) = pos2 + i by omega] at hv
        exact hv

/-! ## `O(n / τ)` repacking of `T` and `T^R` into `τ`-packed arrays (`repackBothCode`) -/

namespace RepackReg

/-- Input: base of `packString b K T`. -/
abbrev rSrc : Fin 26 := 0
/-- Input: word count of `packString b K T`. -/
abbrev rSrcW : Fin 26 := 1
/-- Input: source packing factor `K ≥ τ`. -/
abbrev rK : Fin 26 := 2
/-- Input: bits per letter `b ≥ 1`. -/
abbrev rB : Fin 26 := 3
/-- Input: string length `n = |T| ≥ 1`. -/
abbrev rN : Fin 26 := 4
/-- Input: target chunk length `τ ≥ 1`. -/
abbrev rTau : Fin 26 := 5
/-- Input: base of `revChunkFn b τ` lookup table. -/
abbrev rRevTbl : Fin 26 := 6
/-- Input: destination base for `A = packString b τ T`. -/
abbrev rDstA : Fin 26 := 7
/-- Input: destination base for `AR = packString b τ T.reverse`. -/
abbrev rDstAR : Fin 26 := 8
private abbrev rNumTau : Fin 26 := 9
private abbrev rIdx : Fin 26 := 10
private abbrev rPos : Fin 26 := 11
private abbrev rRem : Fin 26 := 12
private abbrev rOne : Fin 26 := 13
private abbrev w0 : Fin 26 := 14
private abbrev w1 : Fin 26 := 15
private abbrev w2 : Fin 26 := 16
private abbrev w3 : Fin 26 := 17
private abbrev w4 : Fin 26 := 18
private abbrev w5 : Fin 26 := 19
private abbrev w6 : Fin 26 := 20
private abbrev w7 : Fin 26 := 21
private abbrev w8 : Fin 26 := 22
private abbrev w9 : Fin 26 := 23
private abbrev w10 : Fin 26 := 24
private abbrev w11 : Fin 26 := 25

end RepackReg

private def repackExtMap (r : Fin 14) : Fin 26 :=
  match r.val with
  | 0 => RepackReg.rSrc
  | 1 => RepackReg.rSrcW
  | 2 => RepackReg.rK
  | 3 => RepackReg.rB
  | 4 => RepackReg.w0
  | 5 => RepackReg.rRem
  | 6 => RepackReg.w1
  | 7 => RepackReg.w2
  | 8 => RepackReg.w3
  | 9 => RepackReg.w4
  | 10 => RepackReg.w5
  | 11 => RepackReg.w6
  | 12 => RepackReg.w7
  | _ => RepackReg.w8

private theorem repackExtMap_inj : repackExtMap.Injective := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private theorem repackExtMap_ne (r : Fin 26)
    (hr : r ∈ ([RepackReg.rN, RepackReg.rTau, RepackReg.rRevTbl, RepackReg.rDstA,
      RepackReg.rDstAR, RepackReg.rNumTau, RepackReg.rIdx, RepackReg.rPos, RepackReg.rOne] :
      List (Fin 26))) (j : Fin 14) : repackExtMap j ≠ r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases j <;> decide

private def repackBodyPart1 : Code .standard 26 :=
  open RepackReg in
  .seq (ram[ rPos ← rIdx * rTau; rRem ← rN - rPos;
              if rTau < rRem then [ rRem ← rTau ] else [ w0 ← #0 ]; w0 ← rPos ])
    (.seq (extractPackedCode.rename repackExtMap)
      (ram[ w2 ← rDstA + rIdx; *w2 ← w1; w0 ← rPos + rRem; w0 ← rN - w0 ]))

private def repackBodyPart2 : Code .standard 26 :=
  open RepackReg in
  .seq (extractPackedCode.rename repackExtMap)
    (.seq (ram[ w2 ← rRevTbl + w1; w1 ← *w2; w2 ← rTau - rRem; w2 ← w2 * rB ])
      (ram[ w1 ← w1 >>> w2; w2 ← rDstAR + rIdx; *w2 ← w1; rIdx ← rIdx + rOne ]))

private def repackBody : Code .standard 26 :=
  .seq repackBodyPart1 repackBodyPart2

/-- Repacks `packString b K T` (`τ ≤ K`) into `A = packString b τ T` and
`AR = packString b τ T.reverse` in `O(n / τ)` Word-RAM instructions. -/
def repackBothCode : Code .standard 26 :=
  open RepackReg in
  .seq (ram[ rOne ← #1; rNumTau ← rN + rTau; rNumTau ← rNumTau - rOne;
              rNumTau ← rNumTau / rTau; rIdx ← #0 ])
    (.loop (.lt rIdx rNumTau) repackBody)

private theorem repackBodyPart1_exec {w b K τ src revTbl dstA dstAR idx : ℕ} {T : List ℕ}
    (z : Data 26)
    (hb : 1 ≤ b) (hτ : 1 ≤ τ) (hτK : τ ≤ K) (hKb : K * b ≤ w)
    (hT : ∀ c ∈ T, c < 2 ^ b) (hilt : idx < (T.length + τ - 1) / τ)
    (hsrc : z.regs RepackReg.rSrc = src)
    (hsw : z.regs RepackReg.rSrcW = (T.length + K - 1) / K)
    (hKr : z.regs RepackReg.rK = K) (hBr : z.regs RepackReg.rB = b)
    (hNr : z.regs RepackReg.rN = T.length) (hTr : z.regs RepackReg.rTau = τ)
    (hrt : z.regs RepackReg.rRevTbl = revTbl) (hdA : z.regs RepackReg.rDstA = dstA)
    (hdAR : z.regs RepackReg.rDstAR = dstAR)
    (hnt : z.regs RepackReg.rNumTau = (T.length + τ - 1) / τ)
    (ho : z.regs RepackReg.rOne = 1) (hidx : z.regs RepackReg.rIdx = idx)
    (hSrc : Block.HoldsList src (packString b K T) z.mem)
    (hf_src : Fits w (src + (T.length + K - 1) / K))
    (hf_n : Fits w (T.length + τ))
    (hf_A : Fits w (dstA + (T.length + τ - 1) / τ)) :
    let pos := idx * τ
    let rem := min τ (T.length - pos)
    ∃ z₃, ExecWithin w repackBodyPart1 z z₃ 52 ∧
      z₃.regs RepackReg.rSrc = src ∧ z₃.regs RepackReg.rSrcW = (T.length + K - 1) / K ∧
      z₃.regs RepackReg.rK = K ∧ z₃.regs RepackReg.rB = b ∧
      z₃.regs RepackReg.rN = T.length ∧ z₃.regs RepackReg.rTau = τ ∧
      z₃.regs RepackReg.rRevTbl = revTbl ∧ z₃.regs RepackReg.rDstA = dstA ∧
      z₃.regs RepackReg.rDstAR = dstAR ∧ z₃.regs RepackReg.rNumTau = (T.length + τ - 1) / τ ∧
      z₃.regs RepackReg.rOne = 1 ∧ z₃.regs RepackReg.rIdx = idx ∧
      z₃.regs RepackReg.rRem = rem ∧ z₃.regs RepackReg.w0 = T.length - (pos + rem) ∧
      z₃.mem = Function.update z.mem (dstA + idx) (packChunk b T pos τ) := by
  set n := T.length
  set srcW := (n + K - 1) / K
  set numτ := (n + τ - 1) / τ
  set pos := idx * τ
  set rem := min τ (n - pos)
  have hK_pos : 0 < K := by omega
  have hpos_lt : pos < n := by
    have hmul : (idx + 1) * τ ≤ numτ * τ := Nat.mul_le_mul_right τ hilt
    have hdiv : numτ * τ ≤ n + τ - 1 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (n + τ - 1) τ
    have hexp : (idx + 1) * τ = pos + τ := by dsimp only [pos]; ring
    omega
  have hrem_le_τ : rem ≤ τ := min_le_left _ _
  have hrem_le_K : rem ≤ K := hrem_le_τ.trans hτK
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      RepackReg.rPos ← RepackReg.rIdx * RepackReg.rTau;
      RepackReg.rRem ← RepackReg.rN - RepackReg.rPos;
      if RepackReg.rTau < RepackReg.rRem then [ RepackReg.rRem ← RepackReg.rTau ]
      else [ RepackReg.w0 ← #0 ];
      RepackReg.w0 ← RepackReg.rPos ]) z z₁ 7 ∧
      z₁.regs RepackReg.rSrc = src ∧ z₁.regs RepackReg.rSrcW = srcW ∧
      z₁.regs RepackReg.rK = K ∧ z₁.regs RepackReg.rB = b ∧
      z₁.regs RepackReg.rN = n ∧ z₁.regs RepackReg.rTau = τ ∧
      z₁.regs RepackReg.rRevTbl = revTbl ∧ z₁.regs RepackReg.rDstA = dstA ∧
      z₁.regs RepackReg.rDstAR = dstAR ∧ z₁.regs RepackReg.rNumTau = numτ ∧
      z₁.regs RepackReg.rOne = 1 ∧ z₁.regs RepackReg.rIdx = idx ∧
      z₁.regs RepackReg.rPos = pos ∧ z₁.regs RepackReg.rRem = rem ∧
      z₁.regs RepackReg.w0 = pos ∧ z₁.mem = z.mem := by
    by_cases hbig : τ < n - pos
    · refine WP.exists_execWithin ?_
      wram_exec [hidx, hTr, hNr, hbig, hf_n.of_le (by omega : pos ≤ _),
        hf_n.of_le (by omega : n - pos ≤ _), hf_n.of_le (by omega : τ ≤ _)]
      exact ⟨by wram_simp [hsrc], by wram_simp [hsw], by wram_simp [hKr], by wram_simp [hBr],
        by wram_simp [hNr], by wram_simp [hTr], by wram_simp [hrt], by wram_simp [hdA],
        by wram_simp [hdAR], by wram_simp [hnt], by wram_simp [ho], by wram_simp [hidx],
        by wram_simp [pos], by wram_simp [rem]; omega, by wram_simp [pos], rfl⟩
    · refine WP.exists_execWithin ?_
      wram_exec [hidx, hTr, hNr, hbig, hf0, hf_n.of_le (by omega : pos ≤ _),
        hf_n.of_le (by omega : n - pos ≤ _)]
      exact ⟨by wram_simp [hsrc], by wram_simp [hsw], by wram_simp [hKr], by wram_simp [hBr],
        by wram_simp [hNr], by wram_simp [hTr], by wram_simp [hrt], by wram_simp [hdA],
        by wram_simp [hdAR], by wram_simp [hnt], by wram_simp [ho], by wram_simp [hidx],
        by wram_simp [pos], by wram_simp [rem]; omega, by wram_simp [pos], rfl⟩
  obtain ⟨z₁, he1, h1_src, h1_sw, h1_K, h1_B, h1_N, h1_T, h1_rt, h1_dA, h1_dAR, h1_nt, h1_one,
    h1_idx, h1_pos, h1_rem, h1_w0, h1_mem⟩ := hs1
  obtain ⟨z₂, he2, ⟨h2_w1, h2_mem, h2_efr⟩, h2_rfr⟩ :=
    ExecWithin.rename_post repackExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := K) (m := rem) (S := T)
        (z₁.comap repackExtMap) hK_pos hb hKb hrem_le_K hT
        (by change z₁.regs RepackReg.rSrcW = srcW; exact h1_sw)
        (by change z₁.regs RepackReg.rK = K; exact h1_K)
        (by change z₁.regs RepackReg.rB = b; exact h1_B)
        (by change z₁.regs RepackReg.rRem = rem; exact h1_rem)
        (by change Block.HoldsList (z₁.regs RepackReg.rSrc) _ z₁.mem; rwa [h1_src, h1_mem])
        (by change Fits w (z₁.regs RepackReg.rSrc + srcW); rwa [h1_src])
        (by change Fits w (z₁.regs RepackReg.w0 + 1); rw [h1_w0]; exact hf_n.of_le (by omega)))
  change z₂.regs RepackReg.w1 = packChunk b T (z₁.regs RepackReg.w0) rem at h2_w1
  rw [h1_w0] at h2_w1
  have hfwd_eq : packChunk b T pos rem = packChunk b T pos τ := by
    by_cases hlt : rem < τ
    · exact packChunk_eq_of_ge_length hT hrem_le_τ (by omega)
    · have heq : rem = τ := by omega
      rw [heq]
  have h2_mem' : z₂.mem = z.mem := h2_mem.trans h1_mem
  have h2_src : z₂.regs RepackReg.rSrc = src :=
    (show z₂.regs RepackReg.rSrc = z₁.regs RepackReg.rSrc from h2_efr 0 (by decide)).trans h1_src
  have h2_sw : z₂.regs RepackReg.rSrcW = srcW :=
    (show z₂.regs RepackReg.rSrcW = z₁.regs RepackReg.rSrcW from h2_efr 1 (by decide)).trans h1_sw
  have h2_K : z₂.regs RepackReg.rK = K :=
    (show z₂.regs RepackReg.rK = z₁.regs RepackReg.rK from h2_efr 2 (by decide)).trans h1_K
  have h2_B : z₂.regs RepackReg.rB = b :=
    (show z₂.regs RepackReg.rB = z₁.regs RepackReg.rB from h2_efr 3 (by decide)).trans h1_B
  have h2_rem : z₂.regs RepackReg.rRem = rem :=
    (show z₂.regs RepackReg.rRem = z₁.regs RepackReg.rRem from h2_efr 5 (by decide)).trans h1_rem
  have h2_N : z₂.regs RepackReg.rN = n := (h2_rfr _ (repackExtMap_ne _ (by decide))).trans h1_N
  have h2_T : z₂.regs RepackReg.rTau = τ := (h2_rfr _ (repackExtMap_ne _ (by decide))).trans h1_T
  have h2_rt : z₂.regs RepackReg.rRevTbl = revTbl :=
    (h2_rfr _ (repackExtMap_ne _ (by decide))).trans h1_rt
  have h2_dA : z₂.regs RepackReg.rDstA = dstA :=
    (h2_rfr _ (repackExtMap_ne _ (by decide))).trans h1_dA
  have h2_dAR : z₂.regs RepackReg.rDstAR = dstAR :=
    (h2_rfr _ (repackExtMap_ne _ (by decide))).trans h1_dAR
  have h2_nt : z₂.regs RepackReg.rNumTau = numτ :=
    (h2_rfr _ (repackExtMap_ne _ (by decide))).trans h1_nt
  have h2_one : z₂.regs RepackReg.rOne = 1 :=
    (h2_rfr _ (repackExtMap_ne _ (by decide))).trans h1_one
  have h2_idx : z₂.regs RepackReg.rIdx = idx :=
    (h2_rfr _ (repackExtMap_ne _ (by decide))).trans h1_idx
  have h2_pos : z₂.regs RepackReg.rPos = pos :=
    (h2_rfr _ (repackExtMap_ne _ (by decide))).trans h1_pos
  have hs3 : ∃ z₃, ExecWithin (B := .standard) w (ram[
      RepackReg.w2 ← RepackReg.rDstA + RepackReg.rIdx; *RepackReg.w2 ← RepackReg.w1;
      RepackReg.w0 ← RepackReg.rPos + RepackReg.rRem;
      RepackReg.w0 ← RepackReg.rN - RepackReg.w0 ]) z₂ z₃ 4 ∧
      z₃.regs RepackReg.rSrc = src ∧ z₃.regs RepackReg.rSrcW = srcW ∧
      z₃.regs RepackReg.rK = K ∧ z₃.regs RepackReg.rB = b ∧
      z₃.regs RepackReg.rN = n ∧ z₃.regs RepackReg.rTau = τ ∧
      z₃.regs RepackReg.rRevTbl = revTbl ∧ z₃.regs RepackReg.rDstA = dstA ∧
      z₃.regs RepackReg.rDstAR = dstAR ∧ z₃.regs RepackReg.rNumTau = numτ ∧
      z₃.regs RepackReg.rOne = 1 ∧ z₃.regs RepackReg.rIdx = idx ∧
      z₃.regs RepackReg.rRem = rem ∧ z₃.regs RepackReg.w0 = n - (pos + rem) ∧
      z₃.mem = Function.update z.mem (dstA + idx) (packChunk b T pos τ) := by
    clear he1 he2 hSrc h2_efr h2_rfr
    refine WP.exists_execWithin ?_
    wram_exec [h2_dA, h2_idx, h2_pos, h2_rem, h2_N, h2_w1, h2_mem',
      hf_A.of_le (by omega : dstA + idx ≤ _), hf_n.of_le (by omega : pos + rem ≤ _),
      hf_n.of_le (by omega : n - (pos + rem) ≤ _)]
    exact ⟨by wram_simp [h2_src], by wram_simp [h2_sw], by wram_simp [h2_K], by wram_simp [h2_B],
      by wram_simp [h2_N], by wram_simp [h2_T], by wram_simp [h2_rt], by wram_simp [h2_dA],
      by wram_simp [h2_dAR], by wram_simp [h2_nt], by wram_simp [h2_one], by wram_simp [h2_idx],
      by wram_simp [h2_rem], by wram_simp, by wram_simp [hfwd_eq, h2_mem']⟩
  obtain ⟨z₃, he3, rest⟩ := hs3
  exact ⟨z₃, (he1.seq (he2.seq he3)).mono (by omega), rest⟩

private theorem repackBodyPart2_exec {w b K τ src revTbl dstA dstAR idx : ℕ} {T : List ℕ}
    (z₃ : Data 26)
    (hb : 1 ≤ b) (hτ : 1 ≤ τ) (hτK : τ ≤ K) (hKb : K * b ≤ w)
    (hT : ∀ c ∈ T, c < 2 ^ b) (hilt : idx < (T.length + τ - 1) / τ)
    (hsrc : z₃.regs RepackReg.rSrc = src)
    (hsw : z₃.regs RepackReg.rSrcW = (T.length + K - 1) / K)
    (hKr : z₃.regs RepackReg.rK = K) (hBr : z₃.regs RepackReg.rB = b)
    (hNr : z₃.regs RepackReg.rN = T.length) (hTr : z₃.regs RepackReg.rTau = τ)
    (hrt : z₃.regs RepackReg.rRevTbl = revTbl) (hdA : z₃.regs RepackReg.rDstA = dstA)
    (hdAR : z₃.regs RepackReg.rDstAR = dstAR)
    (hnt : z₃.regs RepackReg.rNumTau = (T.length + τ - 1) / τ)
    (ho : z₃.regs RepackReg.rOne = 1) (hidx : z₃.regs RepackReg.rIdx = idx)
    (hrem : z₃.regs RepackReg.rRem = min τ (T.length - idx * τ))
    (hw0 : z₃.regs RepackReg.w0 = T.length - (idx * τ + min τ (T.length - idx * τ)))
    (hSrc : Block.HoldsList src (packString b K T) z₃.mem)
    (hRevTbl : ∀ k < 2 ^ (τ * b), z₃.mem (revTbl + k) = revChunkFn b τ k)
    (hf_src : Fits w (src + (T.length + K - 1) / K))
    (hf_rev : Fits w (revTbl + 2 ^ (τ * b)))
    (hf_n : Fits w (T.length + τ))
    (hf_AR : Fits w (dstAR + (T.length + τ - 1) / τ)) :
    ∃ z', ExecWithin w repackBodyPart2 z₃ z' 52 ∧
      z'.regs RepackReg.rSrc = src ∧ z'.regs RepackReg.rSrcW = (T.length + K - 1) / K ∧
      z'.regs RepackReg.rK = K ∧ z'.regs RepackReg.rB = b ∧
      z'.regs RepackReg.rN = T.length ∧ z'.regs RepackReg.rTau = τ ∧
      z'.regs RepackReg.rRevTbl = revTbl ∧ z'.regs RepackReg.rDstA = dstA ∧
      z'.regs RepackReg.rDstAR = dstAR ∧ z'.regs RepackReg.rNumTau = (T.length + τ - 1) / τ ∧
      z'.regs RepackReg.rOne = 1 ∧ z'.regs RepackReg.rIdx = idx + 1 ∧
      z'.mem = Function.update z₃.mem (dstAR + idx) (packChunk b T.reverse (idx * τ) τ) := by
  set n := T.length
  set srcW := (n + K - 1) / K
  set numτ := (n + τ - 1) / τ
  set pos := idx * τ
  set rem := min τ (n - pos)
  have hK_pos : 0 < K := by omega
  have hpos_lt : pos < n := by
    have hmul : (idx + 1) * τ ≤ numτ * τ := Nat.mul_le_mul_right τ hilt
    have hdiv : numτ * τ ≤ n + τ - 1 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (n + τ - 1) τ
    have hexp : (idx + 1) * τ = pos + τ := by dsimp only [pos]; ring
    omega
  have hrem_le_τ : rem ≤ τ := min_le_left _ _
  have hrem_le_K : rem ≤ K := hrem_le_τ.trans hτK
  have hτb_lt_w : τ * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hf_rev.of_le (by omega))
  obtain ⟨z₄, he4, ⟨h4_w1, h4_mem, h4_efr⟩, h4_rfr⟩ :=
    ExecWithin.rename_post repackExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := K) (m := rem) (S := T)
        (z₃.comap repackExtMap) hK_pos hb hKb hrem_le_K hT
        (by change z₃.regs RepackReg.rSrcW = srcW; exact hsw)
        (by change z₃.regs RepackReg.rK = K; exact hKr)
        (by change z₃.regs RepackReg.rB = b; exact hBr)
        (by change z₃.regs RepackReg.rRem = rem; exact hrem)
        (by change Block.HoldsList (z₃.regs RepackReg.rSrc) _ z₃.mem; rwa [hsrc])
        (by change Fits w (z₃.regs RepackReg.rSrc + srcW); rwa [hsrc])
        (by change Fits w (z₃.regs RepackReg.w0 + 1); rw [hw0]; exact hf_n.of_le (by omega)))
  change z₄.regs RepackReg.w1 = packChunk b T (z₃.regs RepackReg.w0) rem at h4_w1
  rw [hw0] at h4_w1
  have hchk_lt : packChunk b T (n - (pos + rem)) rem < 2 ^ (τ * b) :=
    (packChunk_lt hT _ rem).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b hrem_le_τ))
  have hrev_read : z₄.mem (revTbl + packChunk b T (n - (pos + rem)) rem) =
      revChunkFn b τ (packChunk b T (n - (pos + rem)) rem) := by
    dsimp only [Data.comap] at h4_mem
    rw [h4_mem]; exact hRevTbl _ hchk_lt
  have h4_src : z₄.regs RepackReg.rSrc = src :=
    (show z₄.regs RepackReg.rSrc = z₃.regs RepackReg.rSrc from h4_efr 0 (by decide)).trans hsrc
  have h4_sw : z₄.regs RepackReg.rSrcW = srcW :=
    (show z₄.regs RepackReg.rSrcW = z₃.regs RepackReg.rSrcW from h4_efr 1 (by decide)).trans hsw
  have h4_K : z₄.regs RepackReg.rK = K :=
    (show z₄.regs RepackReg.rK = z₃.regs RepackReg.rK from h4_efr 2 (by decide)).trans hKr
  have h4_B : z₄.regs RepackReg.rB = b :=
    (show z₄.regs RepackReg.rB = z₃.regs RepackReg.rB from h4_efr 3 (by decide)).trans hBr
  have h4_rem : z₄.regs RepackReg.rRem = rem :=
    (show z₄.regs RepackReg.rRem = z₃.regs RepackReg.rRem from h4_efr 5 (by decide)).trans hrem
  have h4_N : z₄.regs RepackReg.rN = n := (h4_rfr _ (repackExtMap_ne _ (by decide))).trans hNr
  have h4_T : z₄.regs RepackReg.rTau = τ := (h4_rfr _ (repackExtMap_ne _ (by decide))).trans hTr
  have h4_rt : z₄.regs RepackReg.rRevTbl = revTbl :=
    (h4_rfr _ (repackExtMap_ne _ (by decide))).trans hrt
  have h4_dA : z₄.regs RepackReg.rDstA = dstA :=
    (h4_rfr _ (repackExtMap_ne _ (by decide))).trans hdA
  have h4_dAR : z₄.regs RepackReg.rDstAR = dstAR :=
    (h4_rfr _ (repackExtMap_ne _ (by decide))).trans hdAR
  have h4_nt : z₄.regs RepackReg.rNumTau = numτ :=
    (h4_rfr _ (repackExtMap_ne _ (by decide))).trans hnt
  have h4_one : z₄.regs RepackReg.rOne = 1 := (h4_rfr _ (repackExtMap_ne _ (by decide))).trans ho
  have h4_idx : z₄.regs RepackReg.rIdx = idx :=
    (h4_rfr _ (repackExtMap_ne _ (by decide))).trans hidx
  have hsh_lt : (τ - rem) * b < w :=
    (Nat.mul_le_mul_right b (Nat.sub_le τ rem)).trans_lt hτb_lt_w
  have hf_tr : Fits w (τ - rem) :=
    ((Nat.le_mul_of_pos_right (τ - rem) hb).trans_lt hsh_lt).trans Nat.lt_two_pow_self
  have hf_sh : Fits w ((τ - rem) * b) := hsh_lt.trans Nat.lt_two_pow_self
  have hs5 : ∃ z₅, ExecWithin (B := .standard) w (ram[
      RepackReg.w2 ← RepackReg.rRevTbl + RepackReg.w1; RepackReg.w1 ← *RepackReg.w2;
      RepackReg.w2 ← RepackReg.rTau - RepackReg.rRem;
      RepackReg.w2 ← RepackReg.w2 * RepackReg.rB ]) z₄ z₅ 4 ∧
      z₅.regs RepackReg.rSrc = src ∧ z₅.regs RepackReg.rSrcW = srcW ∧
      z₅.regs RepackReg.rK = K ∧ z₅.regs RepackReg.rB = b ∧
      z₅.regs RepackReg.rN = n ∧ z₅.regs RepackReg.rTau = τ ∧
      z₅.regs RepackReg.rRevTbl = revTbl ∧ z₅.regs RepackReg.rDstA = dstA ∧
      z₅.regs RepackReg.rDstAR = dstAR ∧ z₅.regs RepackReg.rNumTau = numτ ∧
      z₅.regs RepackReg.rOne = 1 ∧ z₅.regs RepackReg.rIdx = idx ∧
      z₅.regs RepackReg.w1 = revChunkFn b τ (packChunk b T (n - (pos + rem)) rem) ∧
      z₅.regs RepackReg.w2 = (τ - rem) * b ∧ z₅.mem = z₃.mem := by
    clear he4 hSrc h4_efr h4_rfr
    refine WP.exists_execWithin ?_
    wram_exec [h4_rt, h4_w1, h4_T, h4_rem, h4_B, hrev_read,
      hf_rev.of_le (by omega : revTbl + packChunk b T (n - (pos + rem)) rem ≤ _), hf_tr, hf_sh]
    exact ⟨by wram_simp [h4_src], by wram_simp [h4_sw], by wram_simp [h4_K], by wram_simp [h4_B],
      by wram_simp [h4_N], by wram_simp [h4_T], by wram_simp [h4_rt], by wram_simp [h4_dA],
      by wram_simp [h4_dAR], by wram_simp [h4_nt], by wram_simp [h4_one], by wram_simp [h4_idx],
      by wram_simp, by wram_simp, h4_mem⟩
  obtain ⟨z₅, he5, h5_src, h5_sw, h5_K, h5_B, h5_N, h5_T, h5_rt, h5_dA, h5_dAR, h5_nt, h5_one,
    h5_idx, h5_w1, h5_w2, h5_mem⟩ := hs5
  have hrev_final : revChunkFn b τ (packChunk b T (n - (pos + rem)) rem) / 2 ^ ((τ - rem) * b) =
      packChunk b T.reverse pos τ :=
    revChunkFn_div_eq_packChunk_reverse hT hrem_le_τ (by omega) (fun h ↦ by omega)
  have hf_rdiv : Fits w
      (revChunkFn b τ (packChunk b T (n - (pos + rem)) rem) >>> ((τ - rem) * b)) := by
    rw [Nat.shiftRight_eq_div_pow, hrev_final]
    have hTrev : ∀ c ∈ T.reverse, c < 2 ^ b := by simpa using hT
    exact hf_rev.of_le (by have := packChunk_lt hTrev pos τ; omega)
  have hs6 : ∃ z', ExecWithin (B := .standard) w (ram[
      RepackReg.w1 ← RepackReg.w1 >>> RepackReg.w2;
      RepackReg.w2 ← RepackReg.rDstAR + RepackReg.rIdx;
      *RepackReg.w2 ← RepackReg.w1;
      RepackReg.rIdx ← RepackReg.rIdx + RepackReg.rOne ]) z₅ z' 4 ∧
      z'.regs RepackReg.rSrc = src ∧ z'.regs RepackReg.rSrcW = srcW ∧
      z'.regs RepackReg.rK = K ∧ z'.regs RepackReg.rB = b ∧
      z'.regs RepackReg.rN = n ∧ z'.regs RepackReg.rTau = τ ∧
      z'.regs RepackReg.rRevTbl = revTbl ∧ z'.regs RepackReg.rDstA = dstA ∧
      z'.regs RepackReg.rDstAR = dstAR ∧ z'.regs RepackReg.rNumTau = numτ ∧
      z'.regs RepackReg.rOne = 1 ∧ z'.regs RepackReg.rIdx = idx + 1 ∧
      z'.mem = Function.update z₃.mem (dstAR + idx) (packChunk b T.reverse pos τ) := by
    clear he4 he5 hSrc h4_efr h4_rfr
    refine WP.exists_execWithin ?_
    wram_exec [h5_w1, h5_w2, h5_dAR, h5_idx, h5_one, hf_rdiv,
      hf_AR.of_le (by omega : dstAR + idx ≤ _), hf_AR.of_le (by omega : idx + 1 ≤ _)]
    exact ⟨by wram_simp [h5_src], by wram_simp [h5_sw], by wram_simp [h5_K], by wram_simp [h5_B],
      by wram_simp [h5_N], by wram_simp [h5_T], by wram_simp [h5_rt], by wram_simp [h5_dA],
      by wram_simp [h5_dAR], by wram_simp [h5_nt], by wram_simp [h5_one], by wram_simp,
      by wram_simp [Nat.shiftRight_eq_div_pow, hrev_final, h5_mem]⟩
  obtain ⟨z', he6, rest⟩ := hs6
  exact ⟨z', (he4.seq (he5.seq he6)).mono (by omega), rest⟩

/-- `repackBothCode` builds `packString b τ T` at `rDstA` and `packString b τ T.reverse` at
`rDstAR` in at most `120 * ((|T| + τ - 1) / τ) + 15` instructions, preserving outside memory and
registers `0..8`. -/
theorem repackBothCode_exec {w b K τ : ℕ} {T : List ℕ} (x : Data 26)
    (hb : 1 ≤ b) (hτ : 1 ≤ τ) (hτK : τ ≤ K) (hKb : K * b ≤ w)
    (hT_pos : 0 < T.length) (hT : ∀ c ∈ T, c < 2 ^ b)
    (hsrcW : x.regs RepackReg.rSrcW = (T.length + K - 1) / K)
    (hK_reg : x.regs RepackReg.rK = K)
    (hB_reg : x.regs RepackReg.rB = b)
    (hN_reg : x.regs RepackReg.rN = T.length)
    (hTau_reg : x.regs RepackReg.rTau = τ)
    (hSrc : Block.HoldsList (x.regs RepackReg.rSrc) (packString b K T) x.mem)
    (hRevTbl : ∀ k < 2 ^ (τ * b), x.mem (x.regs RepackReg.rRevTbl + k) = revChunkFn b τ k)
    (hf_src : Fits w (x.regs RepackReg.rSrc + (T.length + K - 1) / K))
    (hf_rev : Fits w (x.regs RepackReg.rRevTbl + 2 ^ (τ * b)))
    (hf_n : Fits w (T.length + τ))
    (hf_A : Fits w (x.regs RepackReg.rDstA + (T.length + τ - 1) / τ))
    (hf_AR : Fits w (x.regs RepackReg.rDstAR + (T.length + τ - 1) / τ))
    (hdisj_A_AR : x.regs RepackReg.rDstA + (T.length + τ - 1) / τ ≤ x.regs RepackReg.rDstAR ∨
                  x.regs RepackReg.rDstAR + (T.length + τ - 1) / τ ≤ x.regs RepackReg.rDstA)
    (hdisj_src_A : x.regs RepackReg.rSrc + (T.length + K - 1) / K ≤ x.regs RepackReg.rDstA ∨
                   x.regs RepackReg.rDstA + (T.length + τ - 1) / τ ≤ x.regs RepackReg.rSrc)
    (hdisj_src_AR : x.regs RepackReg.rSrc + (T.length + K - 1) / K ≤ x.regs RepackReg.rDstAR ∨
                    x.regs RepackReg.rDstAR + (T.length + τ - 1) / τ ≤ x.regs RepackReg.rSrc)
    (hdisj_rev_A : x.regs RepackReg.rRevTbl + 2 ^ (τ * b) ≤ x.regs RepackReg.rDstA ∨
                   x.regs RepackReg.rDstA + (T.length + τ - 1) / τ ≤ x.regs RepackReg.rRevTbl)
    (hdisj_rev_AR : x.regs RepackReg.rRevTbl + 2 ^ (τ * b) ≤ x.regs RepackReg.rDstAR ∨
                    x.regs RepackReg.rDstAR + (T.length + τ - 1) / τ ≤ x.regs RepackReg.rRevTbl) :
    let numτ := (T.length + τ - 1) / τ
    ∃ y, ExecWithin w repackBothCode x y (120 * numτ + 15) ∧
      Block.HoldsList (x.regs RepackReg.rDstA) (packString b τ T) y.mem ∧
      Block.HoldsList (x.regs RepackReg.rDstAR) (packString b τ T.reverse) y.mem ∧
      (∀ a, (a < x.regs RepackReg.rDstA ∨ x.regs RepackReg.rDstA + numτ ≤ a) →
            (a < x.regs RepackReg.rDstAR ∨ x.regs RepackReg.rDstAR + numτ ≤ a) →
            y.mem a = x.mem a) ∧
      ∀ r : Fin 26, r.val < 9 → y.regs r = x.regs r := by
  set src := x.regs RepackReg.rSrc
  set srcW := (T.length + K - 1) / K
  set n := T.length
  set revTbl := x.regs RepackReg.rRevTbl
  set dstA := x.regs RepackReg.rDstA
  set dstAR := x.regs RepackReg.rDstAR
  set numτ := (n + τ - 1) / τ
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have hf1 : Fits w 1 := hf_n.of_le (by omega)
  let I (z : Data 26) : Prop :=
    z.regs RepackReg.rSrc = src ∧ z.regs RepackReg.rSrcW = srcW ∧
    z.regs RepackReg.rK = K ∧ z.regs RepackReg.rB = b ∧
    z.regs RepackReg.rN = n ∧ z.regs RepackReg.rTau = τ ∧
    z.regs RepackReg.rRevTbl = revTbl ∧ z.regs RepackReg.rDstA = dstA ∧
    z.regs RepackReg.rDstAR = dstAR ∧ z.regs RepackReg.rNumTau = numτ ∧
    z.regs RepackReg.rOne = 1 ∧ z.regs RepackReg.rIdx ≤ numτ ∧
    (∀ k < z.regs RepackReg.rIdx,
      z.mem (dstA + k) = packChunk b T (k * τ) τ ∧
      z.mem (dstAR + k) = packChunk b T.reverse (k * τ) τ) ∧
    (∀ a, (a < dstA ∨ dstA + numτ ≤ a) → (a < dstAR ∨ dstAR + numτ ≤ a) → z.mem a = x.mem a)
  let Φ (z : Data 26) : ℕ := 120 * (numτ - z.regs RepackReg.rIdx)
  have hinit : ∃ x₀, ExecWithin (B := .standard) w (ram[
      RepackReg.rOne ← #1; RepackReg.rNumTau ← RepackReg.rN + RepackReg.rTau;
      RepackReg.rNumTau ← RepackReg.rNumTau - RepackReg.rOne;
      RepackReg.rNumTau ← RepackReg.rNumTau / RepackReg.rTau;
      RepackReg.rIdx ← #0 ]) x x₀ 5 ∧ I x₀ ∧ x₀.regs RepackReg.rIdx = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hN_reg, hTau_reg, hf0, hf1, hf_n, hf_n.of_le (by omega : n + τ - 1 ≤ _),
      hf_n.of_le (by have := Nat.div_le_self (n + τ - 1) τ; omega : (n + τ - 1) / τ ≤ _)]
    exact ⟨⟨by wram_simp [src], by wram_simp [hsrcW], by wram_simp [hK_reg], by wram_simp [hB_reg],
      by wram_simp [hN_reg], by wram_simp [hTau_reg], by wram_simp [revTbl], by wram_simp [dstA],
      by wram_simp [dstAR], by wram_simp [numτ], by wram_simp, by wram_simp; exact Nat.zero_le _,
      fun _ hk ↦ by wram_simp at hk, fun _ _ _ ↦ rfl⟩, by wram_simp⟩
  obtain ⟨x₀, he_init, hIx₀, hx₀_i⟩ := hinit
  have hstep : ∀ z, I z → (Cond.lt RepackReg.rIdx RepackReg.rNumTau).Holds z →
      ∃ z' Tsteps, ExecWithin w repackBody z z' Tsteps ∧ I z' ∧ Tsteps + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hsrc, hsw, hKr, hBr, hNr, hTr, hrt, hdA, hdAR, hnt, ho, hile, hdone, hmfr⟩ hc
    set idx := z.regs RepackReg.rIdx
    have hilt : idx < numτ := by simpa only [Cond.holds_lt, hnt] using hc
    have hSrc_z : Block.HoldsList src (packString b K T) z.mem :=
      hSrc.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2
        have h1 : src + (n + K - 1) / K ≤ dstA ∨ dstA + numτ ≤ src := hdisj_src_A
        have h2 : src + (n + K - 1) / K ≤ dstAR ∨ dstAR + numτ ≤ src := hdisj_src_AR
        exact hmfr a (by omega) (by omega)
    obtain ⟨z₃, he1, h3_src, h3_sw, h3_K, h3_B, h3_N, h3_T, h3_rt, h3_dA, h3_dAR, h3_nt, h3_one,
      h3_idx, h3_rem, h3_w0, h3_mem⟩ :=
      repackBodyPart1_exec z hb hτ hτK hKb hT hilt hsrc hsw hKr hBr hNr hTr hrt hdA hdAR hnt ho
        rfl hSrc_z hf_src hf_n hf_A
    have hSrc_z3 : Block.HoldsList src (packString b K T) z₃.mem := by
      rw [h3_mem]
      exact hSrc_z.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2
        have h1 : src + (n + K - 1) / K ≤ dstA ∨ dstA + numτ ≤ src := hdisj_src_A
        exact Function.update_of_ne (by omega : a ≠ dstA + idx) ..
    have hRev_z3 : ∀ k < 2 ^ (τ * b), z₃.mem (revTbl + k) = revChunkFn b τ k := by
      intro k hk
      have h1 : revTbl + 2 ^ (τ * b) ≤ dstA ∨ dstA + numτ ≤ revTbl := hdisj_rev_A
      have h2 : revTbl + 2 ^ (τ * b) ≤ dstAR ∨ dstAR + numτ ≤ revTbl := hdisj_rev_AR
      rw [h3_mem, Function.update_of_ne (by omega : revTbl + k ≠ dstA + idx),
        hmfr _ (by omega) (by omega)]
      exact hRevTbl k hk
    obtain ⟨z', he2, h'_src, h'_sw, h'_K, h'_B, h'_N, h'_T, h'_rt, h'_dA, h'_dAR, h'_nt, h'_one,
      h'_idx, h'_mem⟩ :=
      repackBodyPart2_exec z₃ hb hτ hτK hKb hT hilt h3_src h3_sw h3_K h3_B h3_N h3_T h3_rt h3_dA
        h3_dAR h3_nt h3_one h3_idx h3_rem h3_w0 hSrc_z3 hRev_z3 hf_src hf_rev hf_n hf_AR
    have hIz' : I z' := by
      refine ⟨h'_src, h'_sw, h'_K, h'_B, h'_N, h'_T, h'_rt, h'_dA, h'_dAR, h'_nt, h'_one,
        by omega, fun k hk ↦ ?_, fun a ha1 ha2 ↦ ?_⟩
      · have hAA : dstA + numτ ≤ dstAR ∨ dstAR + numτ ≤ dstA := hdisj_A_AR
        rw [h'_idx] at hk
        by_cases hkeq : k = idx
        · subst hkeq
          rw [h'_mem, Function.update_of_ne (by omega : dstA + idx ≠ dstAR + idx), h3_mem,
            Function.update_self, Function.update_self]
          exact ⟨rfl, rfl⟩
        · rw [h'_mem, Function.update_of_ne (by omega : dstA + k ≠ dstAR + idx),
            Function.update_of_ne (by omega : dstAR + k ≠ dstAR + idx), h3_mem,
            Function.update_of_ne (by omega : dstA + k ≠ dstA + idx),
            Function.update_of_ne (by omega : dstAR + k ≠ dstA + idx)]
          exact hdone k (by omega)
      · rw [h'_mem, Function.update_of_ne (by omega : a ≠ dstAR + idx), h3_mem,
          Function.update_of_ne (by omega : a ≠ dstA + idx)]
        exact hmfr a ha1 ha2
    exact ⟨z', 104, he1.seq he2, hIz', by dsimp only [Φ]; rw [h'_idx]; omega⟩
  obtain ⟨y, hloop, ⟨hsrc, hsw, hKr, hBr, hNr, hTr, hrt, hdA, hdAR, hnt, _, hile, hdone, hmfr⟩,
    hstop⟩ := execWithin_loop_potential I Φ hstep hIx₀
  have hieq : y.regs RepackReg.rIdx = numτ := by
    simp only [Cond.holds_lt, hnt, not_lt] at hstop; omega
  have hΦ0 : Φ x₀ = 120 * numτ := by dsimp only [Φ]; rw [hx₀_i]; omega
  refine ⟨y, (he_init.seq hloop).mono (by omega), ?_, ?_, hmfr, fun r hr ↦ ?_⟩
  · intro ⟨k, hk⟩
    have hk' : k < numτ := by simpa only [length_packString] using hk
    change y.mem (dstA + k) = (packString b τ T)[k]'hk
    rw [(hdone k (by omega)).1]
    have hg := getD_packString (b := b) (K := τ) (S := T) (by omega) k
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] using
      hg.symm
  · intro ⟨k, hk⟩
    have hk' : k < numτ := by simpa only [length_packString, List.length_reverse] using hk
    change y.mem (dstAR + k) = (packString b τ T.reverse)[k]'hk
    rw [(hdone k (by omega)).2]
    have hg := getD_packString (b := b) (K := τ) (S := T.reverse) (by omega) k
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] using
      hg.symm
  · fin_cases r <;> dsimp only at hr ⊢
    · exact hsrc
    · exact hsw.trans hsrcW.symm
    · exact hKr.trans hK_reg.symm
    · exact hBr.trans hB_reg.symm
    · exact hNr.trans hN_reg.symm
    · exact hTr.trans hTau_reg.symm
    · exact hrt
    · exact hdA
    · exact hdAR
    all_goals omega

/-! ## `O(1)` `(τ + s)`-window extraction (`extractWindowCode`) -/

namespace WinReg

/-- Input: base of `packString b τ S`. -/
abbrev rA : Fin 20 := 0
/-- Input: word count `(n + τ - 1) / τ`. -/
abbrev rNumW : Fin 20 := 1
/-- Input: bits per letter `b ≥ 1`. -/
abbrev rB : Fin 20 := 2
/-- Input: chunk length `τ ≥ 1`. -/
abbrev rTau : Fin 20 := 3
/-- Input: window shift `s ≤ τ`. -/
abbrev rS : Fin 20 := 4
/-- Input: character start position `pos`. -/
abbrev rPos : Fin 20 := 5
/-- Output: `packChunk b S pos (τ + s)`. -/
abbrev rOut : Fin 20 := 6
private abbrev wPos : Fin 20 := 7
private abbrev wM : Fin 20 := 8
private abbrev wRes : Fin 20 := 9
private abbrev t0 : Fin 20 := 10
private abbrev t1 : Fin 20 := 11
private abbrev t2 : Fin 20 := 12
private abbrev t3 : Fin 20 := 13
private abbrev t4 : Fin 20 := 14
private abbrev t5 : Fin 20 := 15
private abbrev t6 : Fin 20 := 16
private abbrev rLo : Fin 20 := 17
private abbrev rSh : Fin 20 := 18
private abbrev rTmp : Fin 20 := 19

end WinReg

private def winExtMap (r : Fin 14) : Fin 20 :=
  match r.val with
  | 0 => WinReg.rA
  | 1 => WinReg.rNumW
  | 2 => WinReg.rTau
  | 3 => WinReg.rB
  | 4 => WinReg.wPos
  | 5 => WinReg.wM
  | 6 => WinReg.wRes
  | 7 => WinReg.t0
  | 8 => WinReg.t1
  | 9 => WinReg.t2
  | 10 => WinReg.t3
  | 11 => WinReg.t4
  | 12 => WinReg.t5
  | _ => WinReg.t6

private theorem winExtMap_inj : winExtMap.Injective := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private theorem winExtMap_ne (r : Fin 20)
    (hr : r ∈ ([WinReg.rS, WinReg.rPos, WinReg.rLo] : List (Fin 20))) (j : Fin 14) :
    winExtMap j ≠ r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> fin_cases j <;> decide

/-- Extracts `packChunk b S pos (τ + s)` (`s ≤ τ`) from `packString b τ S` in `O(1)` instructions
without modifying memory, preserving input registers `0..5`. -/
def extractWindowCode : Code .standard 20 :=
  open WinReg in
  .seq (ram[ wPos ← rPos; wM ← rTau ])
    (.seq (extractPackedCode.rename winExtMap)
      (.seq (ram[ rLo ← wRes; wPos ← rPos + rTau; wM ← rS ])
        (.seq (extractPackedCode.rename winExtMap)
          (ram[ rSh ← rTau * rB; rTmp ← wRes <<< rSh; rOut ← rLo + rTmp ]))))

/-- `extractWindowCode` computes `packChunk b S pos (τ + s)` in at most `90` Word-RAM
instructions without modifying memory, preserving input registers `0..5`. -/
theorem extractWindowCode_exec {w b τ s : ℕ} {S : List ℕ} (x : Data 20)
    (hb : 1 ≤ b) (hτ : 1 ≤ τ) (hs : s ≤ τ) (htsb : (τ + s) * b ≤ w)
    (hS : ∀ c ∈ S, c < 2 ^ b)
    (hnumW : x.regs WinReg.rNumW = (S.length + τ - 1) / τ)
    (hB_reg : x.regs WinReg.rB = b)
    (hTau_reg : x.regs WinReg.rTau = τ)
    (hS_reg : x.regs WinReg.rS = s)
    (hA : Block.HoldsList (x.regs WinReg.rA) (packString b τ S) x.mem)
    (hf_A : Fits w (x.regs WinReg.rA + (S.length + τ - 1) / τ))
    (hf_pos : Fits w (x.regs WinReg.rPos + τ + 1)) :
    ∃ y, ExecWithin w extractWindowCode x y 90 ∧
      y.regs WinReg.rOut = packChunk b S (x.regs WinReg.rPos) (τ + s) ∧
      y.mem = x.mem ∧
      ∀ r : Fin 20, r.val < 6 → y.regs r = x.regs r := by
  set arr := x.regs WinReg.rA
  set pos := x.regs WinReg.rPos
  set numW := (S.length + τ - 1) / τ
  have hτb_le : τ * b ≤ w := (Nat.mul_le_mul_right b (Nat.le_add_right τ s)).trans htsb
  have hp1 : ∃ x₁, ExecWithin (B := .standard) w
      (ram[ WinReg.wPos ← WinReg.rPos; WinReg.wM ← WinReg.rTau ]) x x₁ 2 ∧
      (∀ r : Fin 20, r.val < 6 → x₁.regs r = x.regs r) ∧
      x₁.regs WinReg.wPos = pos ∧ x₁.regs WinReg.wM = τ ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hTau_reg, hf_pos.of_le (by omega : pos ≤ _), hf_pos.of_le (by omega : τ ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [pos], by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨x₁, he1, h1_fr, h1_wp, h1_wm, h1_mem⟩ := hp1
  obtain ⟨x₂, he2, ⟨h2_res, h2_mem, h2_efr⟩, h2_rfr⟩ :=
    ExecWithin.rename_post winExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := τ) (S := S)
        (x₁.comap winExtMap) hτ hb hτb_le le_rfl hS
        (by change x₁.regs WinReg.rNumW = numW; exact (h1_fr _ (by decide)).trans hnumW)
        (by change x₁.regs WinReg.rTau = τ; exact (h1_fr _ (by decide)).trans hTau_reg)
        (by change x₁.regs WinReg.rB = b; exact (h1_fr _ (by decide)).trans hB_reg)
        (by change x₁.regs WinReg.wM = τ; exact h1_wm)
        (by change Block.HoldsList (x₁.regs WinReg.rA) _ x₁.mem; rwa [h1_fr _ (by decide), h1_mem])
        (by change Fits w (x₁.regs WinReg.rA + numW); rwa [h1_fr _ (by decide)])
        (by change Fits w (x₁.regs WinReg.wPos + 1); rw [h1_wp]; exact hf_pos.of_le (by omega)))
  change x₂.regs WinReg.wRes = packChunk b S (x₁.regs WinReg.wPos) τ at h2_res
  rw [h1_wp] at h2_res
  have h2_mem' : x₂.mem = x.mem := h2_mem.trans h1_mem
  have h2_low : ∀ r : Fin 20, r.val < 6 → x₂.regs r = x.regs r := by
    intro r hr
    fin_cases r <;> dsimp only at hr ⊢
    · exact (show x₂.regs 0 = x₁.regs 0 from h2_efr 0 (by decide)).trans (h1_fr _ (by decide))
    · exact (show x₂.regs 1 = x₁.regs 1 from h2_efr 1 (by decide)).trans (h1_fr _ (by decide))
    · exact (show x₂.regs 2 = x₁.regs 2 from h2_efr 3 (by decide)).trans (h1_fr _ (by decide))
    · exact (show x₂.regs 3 = x₁.regs 3 from h2_efr 2 (by decide)).trans (h1_fr _ (by decide))
    · exact (h2_rfr _ (winExtMap_ne _ (by decide))).trans (h1_fr _ (by decide))
    · exact (h2_rfr _ (winExtMap_ne _ (by decide))).trans (h1_fr _ (by decide))
    all_goals omega
  have hp3 : ∃ x₃, ExecWithin (B := .standard) w (ram[
      WinReg.rLo ← WinReg.wRes; WinReg.wPos ← WinReg.rPos + WinReg.rTau;
      WinReg.wM ← WinReg.rS ]) x₂ x₃ 3 ∧
      (∀ r : Fin 20, r.val < 6 → x₃.regs r = x.regs r) ∧
      x₃.regs WinReg.rLo = packChunk b S pos τ ∧
      x₃.regs WinReg.wPos = pos + τ ∧ x₃.regs WinReg.wM = s ∧ x₃.mem = x.mem := by
    clear he1 he2 h2_efr h2_rfr
    have h2_p : x₂.regs WinReg.rPos = pos := h2_low _ (by decide)
    have h2_t : x₂.regs WinReg.rTau = τ := (h2_low _ (by decide)).trans hTau_reg
    have h2_s : x₂.regs WinReg.rS = s := (h2_low _ (by decide)).trans hS_reg
    refine WP.exists_execWithin ?_
    wram_exec [h2_res, h2_p, h2_t, h2_s,
      (packChunk_lt hS pos τ).trans_le (Nat.pow_le_pow_right (by decide) hτb_le),
      hf_pos.of_le (by omega : pos + τ ≤ _), hf_pos.of_le (by omega : s ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, h2_mem'⟩
    have h := h2_low r hr
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨x₃, he3, h3_low, h3_lo, h3_wp, h3_wm, h3_mem⟩ := hp3
  obtain ⟨x₄, he4, ⟨h4_res, h4_mem, h4_efr⟩, h4_rfr⟩ :=
    ExecWithin.rename_post winExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := s) (S := S)
        (x₃.comap winExtMap) hτ hb hτb_le hs hS
        (by change x₃.regs WinReg.rNumW = numW; exact (h3_low _ (by decide)).trans hnumW)
        (by change x₃.regs WinReg.rTau = τ; exact (h3_low _ (by decide)).trans hTau_reg)
        (by change x₃.regs WinReg.rB = b; exact (h3_low _ (by decide)).trans hB_reg)
        (by change x₃.regs WinReg.wM = s; exact h3_wm)
        (by change Block.HoldsList (x₃.regs WinReg.rA) _ x₃.mem; rwa [h3_low _ (by decide), h3_mem])
        (by change Fits w (x₃.regs WinReg.rA + numW); rwa [h3_low _ (by decide)])
        (by change Fits w (x₃.regs WinReg.wPos + 1); rw [h3_wp]; exact hf_pos))
  change x₄.regs WinReg.wRes = packChunk b S (x₃.regs WinReg.wPos) s at h4_res
  rw [h3_wp] at h4_res
  have h4_mem' : x₄.mem = x.mem := h4_mem.trans h3_mem
  have h4_low : ∀ r : Fin 20, r.val < 6 → x₄.regs r = x.regs r := by
    intro r hr
    fin_cases r <;> dsimp only at hr ⊢
    · exact (show x₄.regs 0 = x₃.regs 0 from h4_efr 0 (by decide)).trans (h3_low _ (by decide))
    · exact (show x₄.regs 1 = x₃.regs 1 from h4_efr 1 (by decide)).trans (h3_low _ (by decide))
    · exact (show x₄.regs 2 = x₃.regs 2 from h4_efr 3 (by decide)).trans (h3_low _ (by decide))
    · exact (show x₄.regs 3 = x₃.regs 3 from h4_efr 2 (by decide)).trans (h3_low _ (by decide))
    · exact (h4_rfr _ (winExtMap_ne _ (by decide))).trans (h3_low _ (by decide))
    · exact (h4_rfr _ (winExtMap_ne _ (by decide))).trans (h3_low _ (by decide))
    all_goals omega
  have h4_lo : x₄.regs WinReg.rLo = packChunk b S pos τ :=
    (h4_rfr _ (winExtMap_ne _ (by decide))).trans h3_lo
  have h4_tau : x₄.regs WinReg.rTau = τ := (h4_low _ (by decide)).trans hTau_reg
  have h4_b : x₄.regs WinReg.rB = b := (h4_low _ (by decide)).trans hB_reg
  have hhi_sh_lt : packChunk b S (pos + τ) s * 2 ^ (τ * b) < 2 ^ ((τ + s) * b) := by
    have hpow : 2 ^ (s * b) * 2 ^ (τ * b) = 2 ^ ((τ + s) * b) := by
      rw [← pow_add, ← Nat.add_mul, Nat.add_comm]
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_right (packChunk_lt hS _ s) (by positivity)
  have hcomb := packChunk_add (b := b) (pos := pos) (τ := τ) (s := s) hS
  have hf_sum : Fits w (packChunk b S pos τ + packChunk b S (pos + τ) s * 2 ^ (τ * b)) := by
    rw [← hcomb]
    exact (packChunk_lt hS pos (τ + s)).trans_le (Nat.pow_le_pow_right (by decide) htsb)
  have hf_hi_sh : Fits w (packChunk b S (pos + τ) s <<< (τ * b)) := by
    rw [Nat.shiftLeft_eq]
    exact hhi_sh_lt.trans_le (Nat.pow_le_pow_right (by decide) htsb)
  have hf_sum_sh : Fits w
      (packChunk b S pos τ + (packChunk b S (pos + τ) s <<< (τ * b))) := by
    simpa only [Nat.shiftLeft_eq] using hf_sum
  have hp5 : ∃ y, ExecWithin (B := .standard) w (ram[
      WinReg.rSh ← WinReg.rTau * WinReg.rB;
      WinReg.rTmp ← WinReg.wRes <<< WinReg.rSh;
      WinReg.rOut ← WinReg.rLo + WinReg.rTmp ]) x₄ y 3 ∧
      (∀ r : Fin 20, r.val < 6 → y.regs r = x.regs r) ∧
      y.regs WinReg.rOut = packChunk b S pos (τ + s) ∧ y.mem = x.mem := by
    clear he1 he2 he3 he4 h2_efr h2_rfr h4_efr h4_rfr
    refine WP.exists_execWithin ?_
    wram_exec [h4_tau, h4_b, h4_res, h4_lo, hτb_le.trans_lt Nat.lt_two_pow_self,
      hf_hi_sh, hf_sum_sh]
    refine ⟨fun r hr ↦ ?_, by wram_simp [Nat.shiftLeft_eq, ← hcomb], h4_mem'⟩
    have h := h4_low r hr
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨y, he5, hy_low, hy_out, hy_mem⟩ := hp5
  exact ⟨y, (he1.seq (he2.seq (he3.seq (he4.seq he5)))).mono (by omega), hy_out, hy_mem, hy_low⟩


end Papers.arxiv_2411_03784
