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

public import Papers.arxiv_2411_03784.WordRAM.OptimalPrefSufParams

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Positivity

/-!
# Optimal `O(n / log_σ n)`-Time, `O(n / log_σ n)`-Space Prefix-Suffix Preprocessing

This module implements and verifies `optimalPrefSufBuildCode`: the `O(n / log_σ n)`-time,
`O(n / log_σ n)`-space Word-RAM preprocessing algorithm of Theorem 1 (`\label{the:main}`,
`main.tex:55-58`).

* Given a `K`-packed string `T` of length `n ≥ 2` over an integer alphabet `[0, σ)` (`σ ≥ 2`),
  `optimalPrefSufBuildCode` computes `b = charBits σ` and `τ = tauParam n σ` via
  `optBuildParamsCode` and dispatches to:
  - **Regime 1 (`τ < 3`)**: unpacks `T` and builds `LinearPrefSufRep` (`O(n) = O(n / log_σ n)`
    time and space);
  - **Regime 2 (`3 ≤ τ`)**: builds Four-Russians tables (`revChunkFn`, `firstDiffFn`), repacks `T`
    and `T.reverse` into `τ`-letter chunks (`repackBothCode`), and builds `PackedZRep` for both
    `T` and `T.reverse` (`buildPackedZCode`), in `O(n / τ) = O(n / log_σ n)` total time and space.

## Main definitions

* `Papers.arxiv_2411_03784.optimalPrefSufBuildCode`: `O(n / log_σ n)`-time preprocessing
  program.

## Main results

* `Papers.arxiv_2411_03784.optimalPrefSufBuildCode_exec`: proves preprocessing correctness,
  `≤ 500000 * (n / log_σ n)` instruction count, `optimalPrefSufSpace` word budget, and memory
  framing.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Sub-programs and top-level `optimalPrefSufBuildCode` -/

private def optBuildRegime1Code : Code .standard 70 :=
  open OptBuildReg in
  .seq (ram[ c0 ← #0; *rDs ← c0;
             c0 ← #3; rTmp ← rN * c0; rTmp ← rTmp + c0; rTmp ← rDs + rTmp;
             c0 ← rSrc; c1 ← rSrcW; c2 ← rK; c3 ← rB; c4 ← rN; c5 ← rTmp ])
    (.seq (unpackStringCode.rename (optSubMap (by decide)))
      (.seq (ram[ c0 ← rTmp; c1 ← rN; c3 ← #1; c2 ← rDs + c3 ])
        (linearPrefSufBuildCode.rename (optSubMap (by decide)))))

private def optBuildRegime2Ptrs1Code : Code .standard 70 :=
  open OptBuildReg in
  .seq (ram[ c0 ← #1; *rDs ← c0; c1 ← #3; rDsFwd ← rDs + c1;
             c2 ← rDs + c0; *c2 ← rDsFwd; c1 ← #15; rDsRev ← rDs + c1;
             c2 ← #2; c2 ← rDs + c2; *c2 ← rDsRev; c1 ← #27; rPtrA ← rDs + c1 ])
    (ram[ c1 ← rN + rTau; c1 ← c1 - c0; c1 ← c1 / rTau;
          rPtrAR ← rPtrA + c1; rPtrFd ← rPtrAR + c1;
          c2 ← rTau * rB; c3 ← c0 <<< c2; rPtrArrF ← rPtrFd + c3 ])

private def optBuildRegime2PtrsCode : Code .standard 70 :=
  open OptBuildReg in
  .seq optBuildRegime2Ptrs1Code
    (ram[ c2 ← #3; c2 ← rTau / c2; c3 ← rN + c2; c3 ← c3 - c0; c3 ← c3 / c2;
          c4 ← #2; c3 ← c3 * c4; rPtrArrR ← rPtrArrF + c3; rPtrScr ← rPtrArrR + c3 ])

private def optBuildRegime2RepackCode : Code .standard 70 :=
  open OptBuildReg in
  .seq (ram[ c0 ← rPtrScr; c1 ← rB; c2 ← rTau ])
    (.seq (buildRevChunkCode.rename (optSubMap (by decide)))
      (.seq (ram[ c0 ← rSrc; c1 ← rSrcW; c2 ← rK; c3 ← rB; c4 ← rN; c5 ← rTau;
                  c6 ← rPtrScr; c7 ← rPtrA; c8 ← rPtrAR ])
        (.seq (repackBothCode.rename (optSubMap (by decide)))
          (.seq (ram[ c0 ← rPtrFd; c1 ← rB; c2 ← rTau ])
            (buildFirstDiffCode.rename (optSubMap (by decide)))))))

private def optBuildRegime2PrepCode : Code .standard 70 :=
  .seq optBuildRegime2PtrsCode optBuildRegime2RepackCode

private def optBuildRegime2FwdCode : Code .standard 70 :=
  open OptBuildReg in
  .seq optBuildRegime2PrepCode
    (.seq (ram[ c0 ← rDsFwd; c1 ← rPtrA; c2 ← rN; c3 ← rB; c4 ← rTau;
                c5 ← rPtrFd; c6 ← rPtrArrF; c7 ← rPtrScr ])
      (buildPackedZCode.rename (optSubMap (by decide))))

private def optBuildRegime2Code : Code .standard 70 :=
  open OptBuildReg in
  .seq optBuildRegime2FwdCode
    (.seq (ram[ c0 ← rDsRev; c1 ← rPtrAR; c2 ← rN; c3 ← rB; c4 ← rTau;
                c5 ← rPtrFd; c6 ← rPtrArrR; c7 ← rPtrScr ])
      (buildPackedZCode.rename (optSubMap (by decide))))

/-- Optimal `O(n / log_σ n)`-time, `O(n / log_σ n)`-space Word-RAM preprocessing program for
Theorem 1 (`\label{the:main}`, `main.tex:55-58`). -/
def optimalPrefSufBuildCode : Code .standard 70 :=
  open OptBuildReg in
  .seq optBuildParamsCode
    (.seq (ram[ rTmp ← #3 ])
      (.branch (.lt rTau rTmp) optBuildRegime1Code optBuildRegime2Code))

/-! ## Regime 1 execution proof -/

private theorem optBuildRegime1Code_exec {w src σ K dsBase : ℕ} {T : List ℕ} (x : Data 70)
    (hn : 2 ≤ T.length) (hσ : 2 ≤ σ) (hT : ∀ c ∈ T, c < σ)
    (hK : 1 ≤ K) (hKb : K * charBits σ ≤ w) (hlt : tauParam T.length σ < 3)
    (hSrc : x.regs OptBuildReg.rSrc = src) (hN : x.regs OptBuildReg.rN = T.length)
    (hK_r : x.regs OptBuildReg.rK = K) (hDs : x.regs OptBuildReg.rDs = dsBase)
    (hSrcW : x.regs OptBuildReg.rSrcW = (T.length + K - 1) / K)
    (hB : x.regs OptBuildReg.rB = charBits σ)
    (hSrcMem : Block.HoldsList src (packString (charBits σ) K T) x.mem)
    (hf_src : Fits w (src + (T.length + K - 1) / K))
    (hf_ds : Fits w (dsBase + 4 * T.length + 3))
    (hdisj : src + (T.length + K - 1) / K ≤ dsBase ∨ dsBase + 4 * T.length + 3 ≤ src) :
    ∃ y, ExecWithin w optBuildRegime1Code x y (200 * T.length + 90) ∧
      OptimalPrefSufRep w dsBase σ T y.mem ∧
      (∀ a, a < dsBase ∨ dsBase + 4 * T.length + 3 ≤ a → y.mem a = x.mem a) := by
  set n := T.length
  set b := charBits σ
  have hb_pos : 0 < b := charBits_pos σ
  have hTb : ∀ c ∈ T, c < 2 ^ b := fun c hc ↦ lt_two_pow_charBits (hT c hc)
  have hf0 : Fits w 0 := hf_ds.of_le (by omega)
  have hf1 : Fits w 1 := hf_ds.of_le (by omega)
  have hf3 : Fits w 3 := hf_ds.of_le (by omega)
  have hp1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c0 ← #0; *OptBuildReg.rDs ← OptBuildReg.c0;
      OptBuildReg.c0 ← #3; OptBuildReg.rTmp ← OptBuildReg.rN * OptBuildReg.c0;
      OptBuildReg.rTmp ← OptBuildReg.rTmp + OptBuildReg.c0;
      OptBuildReg.rTmp ← OptBuildReg.rDs + OptBuildReg.rTmp;
      OptBuildReg.c0 ← OptBuildReg.rSrc; OptBuildReg.c1 ← OptBuildReg.rSrcW;
      OptBuildReg.c2 ← OptBuildReg.rK; OptBuildReg.c3 ← OptBuildReg.rB;
      OptBuildReg.c4 ← OptBuildReg.rN; OptBuildReg.c5 ← OptBuildReg.rTmp ]) x x₁ 12 ∧
      x₁.regs OptBuildReg.rN = n ∧ x₁.regs OptBuildReg.rDs = dsBase ∧
      x₁.regs OptBuildReg.rTmp = dsBase + 3 * n + 3 ∧
      x₁.regs OptBuildReg.c0 = src ∧ x₁.regs OptBuildReg.c1 = (n + K - 1) / K ∧
      x₁.regs OptBuildReg.c2 = K ∧ x₁.regs OptBuildReg.c3 = b ∧
      x₁.regs OptBuildReg.c4 = n ∧ x₁.regs OptBuildReg.c5 = dsBase + 3 * n + 3 ∧
      x₁.mem = Function.update x.mem dsBase 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hN, hSrc, hSrcW, hK_r, hB, hf0, hf3,
      hf_ds.of_le (by omega : n * 3 ≤ _), hf_ds.of_le (by omega : n * 3 + 3 ≤ _),
      hf_ds.of_le (by omega : dsBase + (n * 3 + 3) ≤ _)]
    exact ⟨by wram_simp [hN], by wram_simp [hDs], by wram_simp; omega, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp⟩
  obtain ⟨x₁, he1, h1_n, h1_ds, h1_tmp, h1_c0, h1_c1, h1_c2, h1_c3, h1_c4, h1_c5, h1_mem⟩ := hp1
  have hSrc_x1 : Block.HoldsList src (packString b K T) x₁.mem :=
    hSrcMem.frame fun a ha1 ha2 ↦ by
      rw [length_packString] at ha2; change a < src + (n + K - 1) / K at ha2
      rw [h1_mem, Function.update_of_ne (by omega : a ≠ dsBase)]
  obtain ⟨x₂, he2, ⟨h2_T, h2_mfr, _⟩, h2_rfr⟩ :=
    ExecWithin.rename_post (optSubMap_inj (k := 18) (by decide))
      (unpackStringCode_exec (w := w) (b := b) (K := K) (S := T)
        (x₁.comap (optSubMap (by decide))) hK hb_pos hKb hTb
        (by change x₁.regs OptBuildReg.c1 = (n + K - 1) / K; exact h1_c1)
        (by change x₁.regs OptBuildReg.c2 = K; exact h1_c2)
        (by change x₁.regs OptBuildReg.c3 = b; exact h1_c3)
        (by change x₁.regs OptBuildReg.c4 = n; exact h1_c4)
        (by change Block.HoldsList (x₁.regs OptBuildReg.c0) _ x₁.mem; rwa [h1_c0])
        (by change Fits w (x₁.regs OptBuildReg.c0 + (n + K - 1) / K); rwa [h1_c0])
        (by change Fits w (x₁.regs OptBuildReg.c5 + n); rw [h1_c5]; exact hf_ds.of_le (by omega))
        (by
          change x₁.regs OptBuildReg.c0 + (n + K - 1) / K ≤ x₁.regs OptBuildReg.c5 ∨
            x₁.regs OptBuildReg.c5 + n ≤ x₁.regs OptBuildReg.c0
          rw [h1_c0, h1_c5]; omega))
  change Block.HoldsList (x₁.regs OptBuildReg.c5) T x₂.mem at h2_T
  change ∀ a, a < x₁.regs OptBuildReg.c5 ∨ x₁.regs OptBuildReg.c5 + n ≤ a →
    x₂.mem a = x₁.mem a at h2_mfr
  rw [h1_c5] at h2_T h2_mfr
  have h2_n : x₂.regs OptBuildReg.rN = n :=
    (h2_rfr _ (optSubMap_ne_low (by decide) _ (by decide))).trans h1_n
  have h2_ds : x₂.regs OptBuildReg.rDs = dsBase :=
    (h2_rfr _ (optSubMap_ne_low (by decide) _ (by decide))).trans h1_ds
  have h2_tmp : x₂.regs OptBuildReg.rTmp = dsBase + 3 * n + 3 :=
    (h2_rfr _ (optSubMap_ne_low (by decide) _ (by decide))).trans h1_tmp
  have hp3 : ∃ x₃, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c0 ← OptBuildReg.rTmp; OptBuildReg.c1 ← OptBuildReg.rN;
      OptBuildReg.c3 ← #1; OptBuildReg.c2 ← OptBuildReg.rDs + OptBuildReg.c3 ]) x₂ x₃ 4 ∧
      x₃.regs OptBuildReg.c0 = dsBase + 3 * n + 3 ∧ x₃.regs OptBuildReg.c1 = n ∧
      x₃.regs OptBuildReg.c2 = dsBase + 1 ∧ x₃.mem = x₂.mem := by
    clear he1 he2 h2_rfr hSrcMem hSrc_x1 h2_T
    refine WP.exists_execWithin ?_
    wram_exec [h2_tmp, h2_n, h2_ds, hf1, hf_ds.of_le (by omega : dsBase + 1 ≤ _)]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₃, he3, h3_c0, h3_c1, h3_c2, h3_mem⟩ := hp3
  obtain ⟨y, he4, ⟨hy_rep, hy_mfr, _, _, _⟩, _⟩ :=
    ExecWithin.rename_post (optSubMap_inj (k := 18) (by decide))
      (linearPrefSufBuildCode_exec T (by omega) (x₃.comap (optSubMap (by decide)))
        (by change x₃.regs OptBuildReg.c1 = n; exact h3_c1)
        (by change Fits w (x₃.regs OptBuildReg.c0 + n); rw [h3_c0]; exact hf_ds.of_le (by omega))
        (by
          change Fits w (x₃.regs OptBuildReg.c2 + 3 * n + 2)
          rw [h3_c2]; exact hf_ds.of_le (by omega))
        (by
          change Block.HoldsList (x₃.regs OptBuildReg.c0) T x₃.mem
          rw [h3_c0, h3_mem]; exact h2_T)
        (by
          change x₃.regs OptBuildReg.c0 + n ≤ x₃.regs OptBuildReg.c2 ∨
            x₃.regs OptBuildReg.c2 + 3 * n + 2 ≤ x₃.regs OptBuildReg.c0
          rw [h3_c0, h3_c2]; omega))
  change LinearPrefSufRep (x₃.regs OptBuildReg.c2) T y.mem at hy_rep
  change ∀ a, a < x₃.regs OptBuildReg.c2 ∨ x₃.regs OptBuildReg.c2 + 3 * n + 2 ≤ a →
    y.mem a = x₃.mem a at hy_mfr
  rw [h3_c2] at hy_rep hy_mfr
  have hy_tag : y.mem dsBase = 0 := by
    rw [hy_mfr dsBase (by omega), h3_mem, h2_mfr dsBase (by omega), h1_mem, Function.update_self]
  exact ⟨y, (he1.seq (he2.seq (he3.seq he4))).mono (by omega),
    OptimalPrefSufRep.mk_regime1 hn hσ hlt hy_tag hy_rep (hf_ds.of_le (by omega)),
    fun a ha ↦ by
      rw [hy_mfr a (by omega), h3_mem, h2_mfr a (by omega), h1_mem,
        Function.update_of_ne (by omega : a ≠ dsBase)]⟩

/-! ## Regime 2 sub-proofs -/

private theorem optBuildRegime2Ptrs1Code_exec {w n b τ dsBase : ℕ} (x : Data 70)
    (hτ : 3 ≤ τ) (_hb : 1 ≤ b) (h2τ : 2 * τ ≤ n)
    (hN : x.regs OptBuildReg.rN = n) (hB : x.regs OptBuildReg.rB = b)
    (hT : x.regs OptBuildReg.rTau = τ) (hDs : x.regs OptBuildReg.rDs = dsBase)
    (hf_n : Fits w (2 * n))
    (hf_ds : Fits w (dsBase + 27 + 2 * ((n + τ - 1) / τ) + 2 ^ (τ * b) +
      5 * ((n + τ / 3 - 1) / (τ / 3)) + 2 * τ + 2 ^ ((τ + τ / 3) * b))) :
    let numW := (n + τ - 1) / τ
    let ptrA := dsBase + 27
    let ptrAR := ptrA + numW
    let ptrFd := ptrAR + numW
    let ptrArrF := ptrFd + 2 ^ (τ * b)
    ∃ y, ExecWithin w optBuildRegime2Ptrs1Code x y 21 ∧
      (∀ r : Fin 70, r.val < 8 → y.regs r = x.regs r) ∧
      y.regs OptBuildReg.c0 = 1 ∧
      y.regs OptBuildReg.rDsFwd = dsBase + 3 ∧ y.regs OptBuildReg.rDsRev = dsBase + 15 ∧
      y.regs OptBuildReg.rPtrA = ptrA ∧ y.regs OptBuildReg.rPtrAR = ptrAR ∧
      y.regs OptBuildReg.rPtrFd = ptrFd ∧ y.regs OptBuildReg.rPtrArrF = ptrArrF ∧
      y.mem dsBase = 1 ∧ y.mem (dsBase + 1) = dsBase + 3 ∧ y.mem (dsBase + 2) = dsBase + 15 ∧
      (∀ a, a < dsBase ∨ dsBase + 3 ≤ a → y.mem a = x.mem a) := by
  set s := τ / 3
  set numW := (n + τ - 1) / τ
  set numBlk := (n + s - 1) / s
  set ptrA := dsBase + 27
  set ptrAR := ptrA + numW
  set ptrFd := ptrAR + numW
  set ptrArrF := ptrFd + 2 ^ (τ * b)
  change Fits w (dsBase + 27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ +
    2 ^ ((τ + s) * b)) at hf_ds
  have hnumW_nn : 0 ≤ numW := Nat.zero_le _
  have hnumBlk_nn : 0 ≤ numBlk := Nat.zero_le _
  have hpow_fd : 0 < 2 ^ (τ * b) := by positivity
  have hpow_scr : 0 < 2 ^ ((τ + s) * b) := by positivity
  have hτb_lt_w : τ * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hf_ds.of_le (by omega))
  have hf1 : Fits w 1 := hf_ds.of_le (by omega)
  have hf2 : Fits w 2 := hf_ds.of_le (by omega)
  have hf3 : Fits w 3 := hf_ds.of_le (by omega)
  have hf15 : Fits w 15 := hf_ds.of_le (by omega)
  have hf27 : Fits w 27 := hf_ds.of_le (by omega)
  have hp1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c0 ← #1; *OptBuildReg.rDs ← OptBuildReg.c0;
      OptBuildReg.c1 ← #3; OptBuildReg.rDsFwd ← OptBuildReg.rDs + OptBuildReg.c1;
      OptBuildReg.c2 ← OptBuildReg.rDs + OptBuildReg.c0; *OptBuildReg.c2 ← OptBuildReg.rDsFwd;
      OptBuildReg.c1 ← #15; OptBuildReg.rDsRev ← OptBuildReg.rDs + OptBuildReg.c1;
      OptBuildReg.c2 ← #2; OptBuildReg.c2 ← OptBuildReg.rDs + OptBuildReg.c2;
      *OptBuildReg.c2 ← OptBuildReg.rDsRev;
      OptBuildReg.c1 ← #27; OptBuildReg.rPtrA ← OptBuildReg.rDs + OptBuildReg.c1 ]) x x₁ 13 ∧
      (∀ r : Fin 70, r.val < 8 → x₁.regs r = x.regs r) ∧
      x₁.regs OptBuildReg.c0 = 1 ∧ x₁.regs OptBuildReg.rDsFwd = dsBase + 3 ∧
      x₁.regs OptBuildReg.rDsRev = dsBase + 15 ∧ x₁.regs OptBuildReg.rPtrA = ptrA ∧
      x₁.mem dsBase = 1 ∧ x₁.mem (dsBase + 1) = dsBase + 3 ∧
      x₁.mem (dsBase + 2) = dsBase + 15 ∧
      (∀ a, a < dsBase ∨ dsBase + 3 ≤ a → x₁.mem a = x.mem a) := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hf1, hf2, hf3, hf15, hf27,
      hf_ds.of_le (by omega : dsBase + 1 ≤ _), hf_ds.of_le (by omega : dsBase + 2 ≤ _),
      hf_ds.of_le (by omega : dsBase + 3 ≤ _), hf_ds.of_le (by omega : dsBase + 15 ≤ _),
      hf_ds.of_le (by omega : dsBase + 27 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp [ptrA],
      by wram_simp [Function.update_of_ne (by omega : dsBase ≠ dsBase + 2),
        Function.update_of_ne (by omega : dsBase ≠ dsBase + 1)],
      by wram_simp [Function.update_of_ne (by omega : dsBase + 1 ≠ dsBase + 2)],
      by wram_simp, fun a ha ↦ by
        wram_simp [Function.update_of_ne (by omega : a ≠ dsBase + 2),
          Function.update_of_ne (by omega : a ≠ dsBase + 1),
          Function.update_of_ne (by omega : a ≠ dsBase)]⟩
    repeat first
      | rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
      | rw [Data.write_regs]
  obtain ⟨x₁, he1, h1_fr, h1_c0, h1_df, h1_dr, h1_pA, h1_m0, h1_m1, h1_m2, h1_mfr⟩ := hp1
  have hp2 : ∃ x₂, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c1 ← OptBuildReg.rN + OptBuildReg.rTau;
      OptBuildReg.c1 ← OptBuildReg.c1 - OptBuildReg.c0;
      OptBuildReg.c1 ← OptBuildReg.c1 / OptBuildReg.rTau;
      OptBuildReg.rPtrAR ← OptBuildReg.rPtrA + OptBuildReg.c1;
      OptBuildReg.rPtrFd ← OptBuildReg.rPtrAR + OptBuildReg.c1;
      OptBuildReg.c2 ← OptBuildReg.rTau * OptBuildReg.rB;
      OptBuildReg.c3 ← OptBuildReg.c0 <<< OptBuildReg.c2;
      OptBuildReg.rPtrArrF ← OptBuildReg.rPtrFd + OptBuildReg.c3 ]) x₁ x₂ 8 ∧
      (∀ r : Fin 70, r.val < 8 → x₂.regs r = x.regs r) ∧
      x₂.regs OptBuildReg.c0 = 1 ∧ x₂.regs OptBuildReg.rDsFwd = dsBase + 3 ∧
      x₂.regs OptBuildReg.rDsRev = dsBase + 15 ∧ x₂.regs OptBuildReg.rPtrA = ptrA ∧
      x₂.regs OptBuildReg.rPtrAR = ptrAR ∧ x₂.regs OptBuildReg.rPtrFd = ptrFd ∧
      x₂.regs OptBuildReg.rPtrArrF = ptrArrF ∧ x₂.mem = x₁.mem := by
    clear he1
    have h1_n := (h1_fr _ (by decide)).trans hN
    have h1_t := (h1_fr _ (by decide)).trans hT
    have h1_b := (h1_fr _ (by decide)).trans hB
    have hsh : 1 <<< (τ * b) = 2 ^ (τ * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    refine WP.exists_execWithin ?_
    wram_exec [h1_n, h1_t, h1_b, h1_c0, h1_pA,
      hf_n.of_le (by omega : n + τ ≤ _), hf_n.of_le (by omega : n + τ - 1 ≤ _),
      hf_n.of_le (by have := Nat.div_le_self (n + τ - 1) τ; omega : numW ≤ _),
      hf_ds.of_le (by omega : ptrAR ≤ _), hf_ds.of_le (by omega : ptrFd ≤ _),
      hτb_lt_w.trans Nat.lt_two_pow_self, hf_ds.of_le (by rw [hsh]; omega : 1 <<< (τ * b) ≤ _),
      hf_ds.of_le (by rw [hsh]; omega : ptrFd + 1 <<< (τ * b) ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [h1_c0], by wram_simp [h1_df], by wram_simp [h1_dr],
      by wram_simp [h1_pA], by wram_simp [ptrAR, numW], by wram_simp [ptrFd, ptrAR, numW],
      by wram_simp [hsh, ptrArrF, ptrFd, ptrAR, numW], rfl⟩
    have h := h1_fr r hr
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
    exact h
  obtain ⟨x₂, he2, h2_fr, h2_c0, h2_df, h2_dr, h2_pA, h2_pAR, h2_pFd, h2_pAF, h2_mem⟩ := hp2
  exact ⟨x₂, (he1.seq he2).mono (by omega), h2_fr, h2_c0, h2_df, h2_dr, h2_pA, h2_pAR, h2_pFd,
    h2_pAF, h2_mem ▸ h1_m0, h2_mem ▸ h1_m1, h2_mem ▸ h1_m2,
    fun a ha ↦ (congrFun h2_mem a).trans (h1_mfr a ha)⟩

private theorem optBuildRegime2PtrsCode_exec {w n b τ dsBase : ℕ} (x : Data 70)
    (hτ : 3 ≤ τ) (hb : 1 ≤ b) (h2τ : 2 * τ ≤ n)
    (hN : x.regs OptBuildReg.rN = n) (hB : x.regs OptBuildReg.rB = b)
    (hT : x.regs OptBuildReg.rTau = τ) (hDs : x.regs OptBuildReg.rDs = dsBase)
    (hf_n : Fits w (2 * n))
    (hf_ds : Fits w (dsBase + 27 + 2 * ((n + τ - 1) / τ) + 2 ^ (τ * b) +
      5 * ((n + τ / 3 - 1) / (τ / 3)) + 2 * τ + 2 ^ ((τ + τ / 3) * b))) :
    let s := τ / 3; let numW := (n + τ - 1) / τ; let numBlk := (n + s - 1) / s
    let ptrA := dsBase + 27; let ptrAR := ptrA + numW; let ptrFd := ptrAR + numW
    let ptrArrF := ptrFd + 2 ^ (τ * b); let ptrArrR := ptrArrF + 2 * numBlk
    let ptrScr := ptrArrR + 2 * numBlk
    ∃ y, ExecWithin w optBuildRegime2PtrsCode x y 30 ∧
      (∀ r : Fin 70, r.val < 8 → y.regs r = x.regs r) ∧
      y.regs OptBuildReg.rDsFwd = dsBase + 3 ∧ y.regs OptBuildReg.rDsRev = dsBase + 15 ∧
      y.regs OptBuildReg.rPtrA = ptrA ∧ y.regs OptBuildReg.rPtrAR = ptrAR ∧
      y.regs OptBuildReg.rPtrFd = ptrFd ∧ y.regs OptBuildReg.rPtrArrF = ptrArrF ∧
      y.regs OptBuildReg.rPtrArrR = ptrArrR ∧ y.regs OptBuildReg.rPtrScr = ptrScr ∧
      y.mem dsBase = 1 ∧ y.mem (dsBase + 1) = dsBase + 3 ∧ y.mem (dsBase + 2) = dsBase + 15 ∧
      (∀ a, a < dsBase ∨ dsBase + 3 ≤ a → y.mem a = x.mem a) := by
  set s := τ / 3
  set numW := (n + τ - 1) / τ
  set numBlk := (n + s - 1) / s
  set ptrA := dsBase + 27; set ptrAR := ptrA + numW; set ptrFd := ptrAR + numW
  set ptrArrF := ptrFd + 2 ^ (τ * b); set ptrArrR := ptrArrF + 2 * numBlk
  set ptrScr := ptrArrR + 2 * numBlk
  change Fits w (dsBase + 27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ +
    2 ^ ((τ + s) * b)) at hf_ds
  have hnumW_nn : 0 ≤ numW := Nat.zero_le _
  have hnumBlk_nn : 0 ≤ numBlk := Nat.zero_le _
  have hpow_fd : 0 < 2 ^ (τ * b) := by positivity
  have hpow_scr : 0 < 2 ^ ((τ + s) * b) := by positivity
  have hf2 : Fits w 2 := hf_ds.of_le (by omega)
  have hf3 : Fits w 3 := hf_ds.of_le (by omega)
  obtain ⟨x₂, he12, h2_fr, h2_c0, h2_df, h2_dr, h2_pA, h2_pAR, h2_pFd, h2_pAF,
    h2_m0, h2_m1, h2_m2, h2_mfr⟩ :=
    optBuildRegime2Ptrs1Code_exec x hτ hb h2τ hN hB hT hDs hf_n hf_ds
  change x₂.regs OptBuildReg.rPtrA = ptrA at h2_pA
  change x₂.regs OptBuildReg.rPtrAR = ptrAR at h2_pAR
  change x₂.regs OptBuildReg.rPtrFd = ptrFd at h2_pFd
  change x₂.regs OptBuildReg.rPtrArrF = ptrArrF at h2_pAF
  have hp3 : ∃ y, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c2 ← #3; OptBuildReg.c2 ← OptBuildReg.rTau / OptBuildReg.c2;
      OptBuildReg.c3 ← OptBuildReg.rN + OptBuildReg.c2;
      OptBuildReg.c3 ← OptBuildReg.c3 - OptBuildReg.c0;
      OptBuildReg.c3 ← OptBuildReg.c3 / OptBuildReg.c2;
      OptBuildReg.c4 ← #2; OptBuildReg.c3 ← OptBuildReg.c3 * OptBuildReg.c4;
      OptBuildReg.rPtrArrR ← OptBuildReg.rPtrArrF + OptBuildReg.c3;
      OptBuildReg.rPtrScr ← OptBuildReg.rPtrArrR + OptBuildReg.c3 ]) x₂ y 9 ∧
      (∀ r : Fin 70, r.val < 8 → y.regs r = x.regs r) ∧
      y.regs OptBuildReg.rDsFwd = dsBase + 3 ∧ y.regs OptBuildReg.rDsRev = dsBase + 15 ∧
      y.regs OptBuildReg.rPtrA = ptrA ∧ y.regs OptBuildReg.rPtrAR = ptrAR ∧
      y.regs OptBuildReg.rPtrFd = ptrFd ∧ y.regs OptBuildReg.rPtrArrF = ptrArrF ∧
      y.regs OptBuildReg.rPtrArrR = ptrArrR ∧ y.regs OptBuildReg.rPtrScr = ptrScr ∧
      y.mem = x₂.mem := by
    clear he12
    have h2_n := (h2_fr _ (by decide)).trans hN
    have h2_t := (h2_fr _ (by decide)).trans hT
    refine WP.exists_execWithin ?_
    wram_exec [h2_t, h2_n, h2_c0, h2_pAF, hf2, hf3,
      hf_n.of_le (by omega : s ≤ _), hf_n.of_le (by omega : n + s ≤ _),
      hf_n.of_le (by omega : n + s - 1 ≤ _),
      hf_n.of_le (by have := Nat.div_le_self (n + s - 1) s; omega : numBlk ≤ _),
      hf_ds.of_le (by omega : numBlk * 2 ≤ _),
      hf_ds.of_le (by omega : ptrArrF + numBlk * 2 ≤ _),
      hf_ds.of_le (by omega : ptrArrF + numBlk * 2 + numBlk * 2 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [h2_df], by wram_simp [h2_dr], by wram_simp [h2_pA],
      by wram_simp [h2_pAR], by wram_simp [h2_pFd], by wram_simp [h2_pAF],
      by wram_simp [ptrArrR, numBlk, s]; omega,
      by wram_simp [ptrScr, ptrArrR, numBlk, s]; omega, rfl⟩
    have h := h2_fr r hr
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
    exact h
  obtain ⟨y, he3, hy_fr, hy_df, hy_dr, hy_pA, hy_pAR, hy_pFd, hy_pAF, hy_pARr, hy_pScr, hy_mem⟩ :=
    hp3
  exact ⟨y, (he12.seq he3).mono (by omega), hy_fr, hy_df, hy_dr, hy_pA, hy_pAR, hy_pFd,
    hy_pAF, hy_pARr, hy_pScr, hy_mem ▸ h2_m0, hy_mem ▸ h2_m1, hy_mem ▸ h2_m2,
    fun a ha ↦ (congrFun hy_mem a).trans (h2_mfr a ha)⟩

private theorem optBuildRegime2RepackCode_exec {w src K b τ dsBase : ℕ} {T : List ℕ} (x : Data 70)
    (hτ : 3 ≤ τ) (hb : 1 ≤ b) (h2τ : 2 * τ ≤ T.length)
    (hτK : τ ≤ K) (hKb : K * b ≤ w) (hT : ∀ c ∈ T, c < 2 ^ b)
    (hSrc : x.regs OptBuildReg.rSrc = src) (hN : x.regs OptBuildReg.rN = T.length)
    (hK_r : x.regs OptBuildReg.rK = K) (hSrcW : x.regs OptBuildReg.rSrcW = (T.length + K - 1) / K)
    (hB : x.regs OptBuildReg.rB = b) (hT_r : x.regs OptBuildReg.rTau = τ)
    (hPA : x.regs OptBuildReg.rPtrA = dsBase + 27)
    (hPAR : x.regs OptBuildReg.rPtrAR = dsBase + 27 + (T.length + τ - 1) / τ)
    (hPFd : x.regs OptBuildReg.rPtrFd = dsBase + 27 + 2 * ((T.length + τ - 1) / τ))
    (hPScr : x.regs OptBuildReg.rPtrScr = dsBase + 27 + 2 * ((T.length + τ - 1) / τ) +
      2 ^ (τ * b) + 4 * ((T.length + τ / 3 - 1) / (τ / 3)))
    (hSrcMem : Block.HoldsList src (packString b K T) x.mem)
    (hf_src : Fits w (src + (T.length + K - 1) / K))
    (hf_n : Fits w (2 * T.length))
    (hf_ds : Fits w (dsBase + 27 + 2 * ((T.length + τ - 1) / τ) + 2 ^ (τ * b) +
      5 * ((T.length + τ / 3 - 1) / (τ / 3)) + 2 * τ + 2 ^ ((τ + τ / 3) * b)))
    (hdisj : src + (T.length + K - 1) / K ≤ dsBase ∨
      dsBase + 27 + 2 * ((T.length + τ - 1) / τ) + 2 ^ (τ * b) +
        5 * ((T.length + τ / 3 - 1) / (τ / 3)) + 2 * τ + 2 ^ ((τ + τ / 3) * b) ≤ src) :
    let numW := (T.length + τ - 1) / τ
    let ptrA := dsBase + 27
    let ptrAR := ptrA + numW
    let ptrFd := ptrAR + numW
    ∃ y, ExecWithin w optBuildRegime2RepackCode x y (32 * 2 ^ (τ * b) + 120 * numW + 65) ∧
      (∀ r : Fin 70, r.val < 17 → y.regs r = x.regs r) ∧
      Block.HoldsList ptrA (packString b τ T) y.mem ∧
      Block.HoldsList ptrAR (packString b τ T.reverse) y.mem ∧
      (∀ d < 2 ^ (τ * b), y.mem (ptrFd + d) = firstDiffFn b τ d) ∧
      (∀ a, a < dsBase + 27 ∨
        dsBase + 27 + 2 * numW + 2 ^ (τ * b) +
          5 * ((T.length + τ / 3 - 1) / (τ / 3)) + 2 * τ + 2 ^ ((τ + τ / 3) * b) ≤ a →
        y.mem a = x.mem a) := by
  set n := T.length
  set s := τ / 3
  set numW := (n + τ - 1) / τ
  set numBlk := (n + s - 1) / s
  set ptrA := dsBase + 27
  set ptrAR := ptrA + numW
  set ptrFd := ptrAR + numW
  set ptrScr := ptrFd + 2 ^ (τ * b) + 4 * numBlk
  change Fits w (dsBase + 27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ +
    2 ^ ((τ + s) * b)) at hf_ds
  change src + (n + K - 1) / K ≤ dsBase ∨
    dsBase + 27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ + 2 ^ ((τ + s) * b) ≤ src at hdisj
  have hnumW_nn : 0 ≤ numW := Nat.zero_le _
  have hnumBlk_nn : 0 ≤ numBlk := Nat.zero_le _
  have hpow_fd : 0 < 2 ^ (τ * b) := by positivity
  have hpow_scr : 0 < 2 ^ ((τ + s) * b) := by positivity
  have hpow_le : 2 ^ (τ * b) ≤ 2 ^ ((τ + s) * b) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (Nat.le_add_right τ s))
  have hp1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c0 ← OptBuildReg.rPtrScr; OptBuildReg.c1 ← OptBuildReg.rB;
      OptBuildReg.c2 ← OptBuildReg.rTau ]) x x₁ 3 ∧
      (∀ r : Fin 70, r.val < 17 → x₁.regs r = x.regs r) ∧
      x₁.regs OptBuildReg.c0 = ptrScr ∧ x₁.regs OptBuildReg.c1 = b ∧
      x₁.regs OptBuildReg.c2 = τ ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hPScr, hB, hT_r]
    refine ⟨fun r hr ↦ ?_, by wram_simp [ptrScr, ptrFd, ptrAR, ptrA, numW, numBlk, s]; omega,
      by wram_simp, by wram_simp, rfl⟩
    rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr),
      Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr),
      Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
  obtain ⟨x₁, he1, h1_fr, h1_c0, h1_c1, h1_c2, h1_mem⟩ := hp1
  obtain ⟨x₂, he2, ⟨h2_rev, h2_mfr, _⟩, h2_rfr⟩ :=
    ExecWithin.rename_post (optSubMap_inj (k := 10) (by decide))
      (buildRevChunkCode_exec (w := w) (b := b) (τ := τ) (x₁.comap (optSubMap (by decide)))
        hb (by omega)
        (by change x₁.regs OptBuildReg.c1 = b; exact h1_c1)
        (by change x₁.regs OptBuildReg.c2 = τ; exact h1_c2)
        (by change Fits w (x₁.regs OptBuildReg.c0 + 2 ^ (τ * b))
            rw [h1_c0]; exact hf_ds.of_le (by omega)))
  change ∀ k < 2 ^ (τ * b), x₂.mem (x₁.regs OptBuildReg.c0 + k) = revChunkFn b τ k at h2_rev
  change ∀ a, a < x₁.regs OptBuildReg.c0 ∨ x₁.regs OptBuildReg.c0 + 2 ^ (τ * b) ≤ a →
    x₂.mem a = x₁.mem a at h2_mfr
  rw [h1_c0] at h2_rev h2_mfr
  have h2_fr : ∀ r : Fin 70, r.val < 17 → x₂.regs r = x.regs r := fun r hr ↦
    (h2_rfr r (optSubMap_ne_low (by decide) r hr)).trans (h1_fr r hr)
  have hSrc_x2 : Block.HoldsList src (packString b K T) x₂.mem :=
    hSrcMem.frame fun a ha1 ha2 ↦ by
      rw [length_packString] at ha2; change a < src + (n + K - 1) / K at ha2
      exact (h2_mfr a (by omega)).trans (congrFun h1_mem a)
  have hp3 : ∃ x₃, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c0 ← OptBuildReg.rSrc; OptBuildReg.c1 ← OptBuildReg.rSrcW;
      OptBuildReg.c2 ← OptBuildReg.rK; OptBuildReg.c3 ← OptBuildReg.rB;
      OptBuildReg.c4 ← OptBuildReg.rN; OptBuildReg.c5 ← OptBuildReg.rTau;
      OptBuildReg.c6 ← OptBuildReg.rPtrScr; OptBuildReg.c7 ← OptBuildReg.rPtrA;
      OptBuildReg.c8 ← OptBuildReg.rPtrAR ]) x₂ x₃ 9 ∧
      (∀ r : Fin 70, r.val < 17 → x₃.regs r = x.regs r) ∧
      x₃.regs OptBuildReg.c0 = src ∧ x₃.regs OptBuildReg.c1 = (n + K - 1) / K ∧
      x₃.regs OptBuildReg.c2 = K ∧ x₃.regs OptBuildReg.c3 = b ∧
      x₃.regs OptBuildReg.c4 = n ∧ x₃.regs OptBuildReg.c5 = τ ∧
      x₃.regs OptBuildReg.c6 = ptrScr ∧ x₃.regs OptBuildReg.c7 = ptrA ∧
      x₃.regs OptBuildReg.c8 = ptrAR ∧ x₃.mem = x₂.mem := by
    clear he1 he2 h2_rfr hSrcMem hSrc_x2
    have h2_src := (h2_fr _ (by decide)).trans hSrc
    have h2_sw := (h2_fr _ (by decide)).trans hSrcW
    have h2_k := (h2_fr _ (by decide)).trans hK_r
    have h2_b := (h2_fr _ (by decide)).trans hB
    have h2_n := (h2_fr _ (by decide)).trans hN
    have h2_t := (h2_fr _ (by decide)).trans hT_r
    have h2_scr := (h2_fr _ (by decide)).trans hPScr
    have h2_pA := (h2_fr _ (by decide)).trans hPA
    have h2_pAR := (h2_fr _ (by decide)).trans hPAR
    refine WP.exists_execWithin ?_
    wram_exec [h2_src, h2_sw, h2_k, h2_b, h2_n, h2_t, h2_scr, h2_pA, h2_pAR]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [ptrScr, ptrFd, ptrAR, ptrA, numW, numBlk, s]; omega,
      by wram_simp [ptrA], by wram_simp [ptrAR, ptrA, numW], rfl⟩
    have h := h2_fr r hr
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
    exact h
  obtain ⟨x₃, he3, h3_fr, h3_c0, h3_c1, h3_c2, h3_c3, h3_c4, h3_c5, h3_c6, h3_c7, h3_c8, h3_mem⟩ :=
    hp3
  obtain ⟨x₄, he4, ⟨h4_A, h4_AR, h4_mfr, _⟩, h4_rfr⟩ :=
    ExecWithin.rename_post (optSubMap_inj (k := 26) (by decide))
      (repackBothCode_exec (w := w) (b := b) (K := K) (τ := τ) (T := T)
        (x₃.comap (optSubMap (by decide))) hb (by omega) hτK hKb (by omega) hT
        (by change x₃.regs OptBuildReg.c1 = (n + K - 1) / K; exact h3_c1)
        (by change x₃.regs OptBuildReg.c2 = K; exact h3_c2)
        (by change x₃.regs OptBuildReg.c3 = b; exact h3_c3)
        (by change x₃.regs OptBuildReg.c4 = n; exact h3_c4)
        (by change x₃.regs OptBuildReg.c5 = τ; exact h3_c5)
        (by
          change Block.HoldsList (x₃.regs OptBuildReg.c0) _ x₃.mem
          rw [h3_c0, h3_mem]; exact hSrc_x2)
        (by
          intro k hk
          change x₃.mem (x₃.regs OptBuildReg.c6 + k) = revChunkFn b τ k
          rw [h3_c6, h3_mem]; exact h2_rev k hk)
        (by change Fits w (x₃.regs OptBuildReg.c0 + (n + K - 1) / K); rwa [h3_c0])
        (by change Fits w (x₃.regs OptBuildReg.c6 + 2 ^ (τ * b))
            rw [h3_c6]; exact hf_ds.of_le (by omega))
        (hf_n.of_le (by omega))
        (by change Fits w (x₃.regs OptBuildReg.c7 + numW); rw [h3_c7]; exact hf_ds.of_le (by omega))
        (by change Fits w (x₃.regs OptBuildReg.c8 + numW); rw [h3_c8]; exact hf_ds.of_le (by omega))
        (by
          change x₃.regs OptBuildReg.c7 + numW ≤ x₃.regs OptBuildReg.c8 ∨
            x₃.regs OptBuildReg.c8 + numW ≤ x₃.regs OptBuildReg.c7
          rw [h3_c7, h3_c8]; omega)
        (by
          change x₃.regs OptBuildReg.c0 + (n + K - 1) / K ≤ x₃.regs OptBuildReg.c7 ∨
            x₃.regs OptBuildReg.c7 + numW ≤ x₃.regs OptBuildReg.c0
          rw [h3_c0, h3_c7]; omega)
        (by
          change x₃.regs OptBuildReg.c0 + (n + K - 1) / K ≤ x₃.regs OptBuildReg.c8 ∨
            x₃.regs OptBuildReg.c8 + numW ≤ x₃.regs OptBuildReg.c0
          rw [h3_c0, h3_c8]; omega)
        (by
          change x₃.regs OptBuildReg.c6 + 2 ^ (τ * b) ≤ x₃.regs OptBuildReg.c7 ∨
            x₃.regs OptBuildReg.c7 + numW ≤ x₃.regs OptBuildReg.c6
          rw [h3_c6, h3_c7]; omega)
        (by
          change x₃.regs OptBuildReg.c6 + 2 ^ (τ * b) ≤ x₃.regs OptBuildReg.c8 ∨
            x₃.regs OptBuildReg.c8 + numW ≤ x₃.regs OptBuildReg.c6
          rw [h3_c6, h3_c8]; omega))
  change Block.HoldsList (x₃.regs OptBuildReg.c7) (packString b τ T) x₄.mem at h4_A
  change Block.HoldsList (x₃.regs OptBuildReg.c8) (packString b τ T.reverse) x₄.mem at h4_AR
  change ∀ a, (a < x₃.regs OptBuildReg.c7 ∨ x₃.regs OptBuildReg.c7 + numW ≤ a) →
    (a < x₃.regs OptBuildReg.c8 ∨ x₃.regs OptBuildReg.c8 + numW ≤ a) →
    x₄.mem a = x₃.mem a at h4_mfr
  rw [h3_c7] at h4_A h4_mfr
  rw [h3_c8] at h4_AR h4_mfr
  have h4_fr : ∀ r : Fin 70, r.val < 17 → x₄.regs r = x.regs r := fun r hr ↦
    (h4_rfr r (optSubMap_ne_low (by decide) r hr)).trans (h3_fr r hr)
  have hp5 : ∃ x₅, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c0 ← OptBuildReg.rPtrFd; OptBuildReg.c1 ← OptBuildReg.rB;
      OptBuildReg.c2 ← OptBuildReg.rTau ]) x₄ x₅ 3 ∧
      (∀ r : Fin 70, r.val < 17 → x₅.regs r = x.regs r) ∧
      x₅.regs OptBuildReg.c0 = ptrFd ∧ x₅.regs OptBuildReg.c1 = b ∧
      x₅.regs OptBuildReg.c2 = τ ∧ x₅.mem = x₄.mem := by
    clear he1 he2 he3 he4 h2_rfr h4_rfr hSrcMem hSrc_x2 h4_A h4_AR
    have h4_fd := (h4_fr _ (by decide)).trans hPFd
    have h4_b := (h4_fr _ (by decide)).trans hB
    have h4_t := (h4_fr _ (by decide)).trans hT_r
    refine WP.exists_execWithin ?_
    wram_exec [h4_fd, h4_b, h4_t]
    refine ⟨fun r hr ↦ ?_, by wram_simp [ptrFd, ptrAR, ptrA, numW]; omega,
      by wram_simp, by wram_simp, rfl⟩
    have h := h4_fr r hr
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
    exact h
  obtain ⟨x₅, he5, h5_fr, h5_c0, h5_c1, h5_c2, h5_mem⟩ := hp5
  obtain ⟨y, he6, ⟨hy_fd, hy_mfr, _⟩, hy_rfr⟩ :=
    ExecWithin.rename_post (optSubMap_inj (k := 10) (by decide))
      (buildFirstDiffCode_exec (w := w) (b := b) (τ := τ) (x₅.comap (optSubMap (by decide)))
        hb (by omega)
        (by change x₅.regs OptBuildReg.c1 = b; exact h5_c1)
        (by change x₅.regs OptBuildReg.c2 = τ; exact h5_c2)
        (by change Fits w (x₅.regs OptBuildReg.c0 + 2 ^ (τ * b))
            rw [h5_c0]; exact hf_ds.of_le (by omega)))
  change ∀ d < 2 ^ (τ * b), y.mem (x₅.regs OptBuildReg.c0 + d) = firstDiffFn b τ d at hy_fd
  change ∀ a, a < x₅.regs OptBuildReg.c0 ∨ x₅.regs OptBuildReg.c0 + 2 ^ (τ * b) ≤ a →
    y.mem a = x₅.mem a at hy_mfr
  rw [h5_c0] at hy_fd hy_mfr
  have hy_A : Block.HoldsList ptrA (packString b τ T) y.mem :=
    h4_A.frame fun a ha1 ha2 ↦ by
      rw [length_packString] at ha2; change a < ptrA + numW at ha2
      exact (hy_mfr a (by omega)).trans (congrFun h5_mem a)
  have hy_AR : Block.HoldsList ptrAR (packString b τ T.reverse) y.mem :=
    h4_AR.frame fun a ha1 ha2 ↦ by
      rw [length_packString, List.length_reverse] at ha2; change a < ptrAR + numW at ha2
      exact (hy_mfr a (by omega)).trans (congrFun h5_mem a)
  refine ⟨y, (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq he6))))).mono
      (by dsimp only [numW, n]; omega),
    fun r hr ↦ (hy_rfr r (optSubMap_ne_low (by decide) r hr)).trans (h5_fr r hr),
    hy_A, hy_AR, hy_fd, fun a ha ↦ ?_⟩
  change a < dsBase + 27 ∨
    dsBase + 27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ + 2 ^ ((τ + s) * b) ≤ a at ha
  rw [hy_mfr a (by omega), h5_mem, h4_mfr a (by omega) (by omega), h3_mem, h2_mfr a (by omega),
    h1_mem]

private theorem mkPZBuildValidFwd {w dsBase b τ : ℕ} {T : List ℕ}
    (hτ3 : 3 ≤ τ) (h2τ : 2 * τ ≤ T.length) (hb : 1 ≤ b) (hTb : ∀ c ∈ T, c < 2 ^ b)
    (hf_n : Fits w (2 * T.length + 2))
    (hf_ds' : Fits w (dsBase + 27 + 2 * ((T.length + τ - 1) / τ) + 2 ^ (τ * b) +
      5 * ((T.length + τ / 3 - 1) / (τ / 3)) + 2 * τ + 2 ^ ((τ + τ / 3) * b))) :
    PZBuildValid w (dsBase + 3) (dsBase + 27)
      (dsBase + 27 + (T.length + τ - 1) / τ + (T.length + τ - 1) / τ)
      (dsBase + 27 + (T.length + τ - 1) / τ + (T.length + τ - 1) / τ + 2 ^ (τ * b))
      (dsBase + 27 + (T.length + τ - 1) / τ + (T.length + τ - 1) / τ + 2 ^ (τ * b) +
        2 * ((T.length + τ / 3 - 1) / (τ / 3)) + 2 * ((T.length + τ / 3 - 1) / (τ / 3)))
      b τ T := by
  set numW := (T.length + τ - 1) / τ
  set numBlk := (T.length + τ / 3 - 1) / (τ / 3)
  have hnw_nn : 0 ≤ numW := Nat.zero_le _
  have hnb_nn : 0 ≤ numBlk := Nat.zero_le _
  have hpf_pos : 0 < 2 ^ (τ * b) := by positivity
  have hps_pos : 0 < 2 ^ ((τ + τ / 3) * b) := by positivity
  exact ⟨hτ3, h2τ, hb, hTb, hf_ds'.of_le (by omega), hf_n.of_le (by omega),
    hf_ds'.of_le (by omega), hf_ds'.of_le (by omega), hf_ds'.of_le (by omega),
    hf_ds'.of_le (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
    Or.inl (by omega), Or.inr (by omega), Or.inr (by omega), Or.inl (by omega),
    Or.inr (by omega), Or.inr (by omega)⟩

private theorem mkPZBuildValidRev {w dsBase b τ : ℕ} {T : List ℕ}
    (hτ3 : 3 ≤ τ) (h2τ : 2 * τ ≤ T.length) (hb : 1 ≤ b) (hTbR : ∀ c ∈ T.reverse, c < 2 ^ b)
    (hf_n : Fits w (2 * T.length + 2))
    (hf_ds' : Fits w (dsBase + 27 + 2 * ((T.length + τ - 1) / τ) + 2 ^ (τ * b) +
      5 * ((T.length + τ / 3 - 1) / (τ / 3)) + 2 * τ + 2 ^ ((τ + τ / 3) * b))) :
    PZBuildValid w (dsBase + 15) (dsBase + 27 + (T.length + τ - 1) / τ)
      (dsBase + 27 + (T.length + τ - 1) / τ + (T.length + τ - 1) / τ)
      (dsBase + 27 + (T.length + τ - 1) / τ + (T.length + τ - 1) / τ + 2 ^ (τ * b) +
        2 * ((T.length + τ / 3 - 1) / (τ / 3)))
      (dsBase + 27 + (T.length + τ - 1) / τ + (T.length + τ - 1) / τ + 2 ^ (τ * b) +
        2 * ((T.length + τ / 3 - 1) / (τ / 3)) + 2 * ((T.length + τ / 3 - 1) / (τ / 3)))
      b τ T.reverse := by
  have hrev : T.reverse.length = T.length := List.length_reverse
  set numW := (T.length + τ - 1) / τ
  set numBlk := (T.length + τ / 3 - 1) / (τ / 3)
  have hnw_nn : 0 ≤ numW := Nat.zero_le _
  have hnb_nn : 0 ≤ numBlk := Nat.zero_le _
  have hpf_pos : 0 < 2 ^ (τ * b) := by positivity
  have hps_pos : 0 < 2 ^ ((τ + τ / 3) * b) := by positivity
  exact ⟨hτ3, by rw [hrev]; exact h2τ, hb, hTbR, hf_ds'.of_le (by omega),
    by rw [hrev]; exact hf_n.of_le (by omega),
    by rw [hrev]; exact hf_ds'.of_le (by omega), hf_ds'.of_le (by omega),
    by rw [hrev]; exact hf_ds'.of_le (by omega), by rw [hrev]; exact hf_ds'.of_le (by omega),
    Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
    Or.inr (by rw [hrev]; omega), Or.inr (by omega), Or.inl (by rw [hrev]),
    Or.inr (by rw [hrev]; omega), Or.inr (by omega)⟩

private theorem r2LayoutFacts {w dsBase n σ : ℕ} (hτ3 : 3 ≤ tauParam n σ)
    (hf_ds : Fits w (dsBase + optimalPrefSufSpace n σ)) :
    optimalPrefSufSpace n σ =
      27 + 2 * ((n + tauParam n σ - 1) / tauParam n σ) + 2 ^ (tauParam n σ * charBits σ) +
      5 * ((n + tauParam n σ / 3 - 1) / (tauParam n σ / 3)) + 2 * tauParam n σ +
      2 ^ ((tauParam n σ + tauParam n σ / 3) * charBits σ) ∧
    1 ≤ charBits σ ∧ 2 * tauParam n σ ≤ n ∧
    Fits w (dsBase + 27 + 2 * ((n + tauParam n σ - 1) / tauParam n σ) +
      2 ^ (tauParam n σ * charBits σ) +
      5 * ((n + tauParam n σ / 3 - 1) / (tauParam n σ / 3)) + 2 * tauParam n σ +
      2 ^ ((tauParam n σ + tauParam n σ / 3) * charBits σ)) ∧
    0 < 2 ^ (tauParam n σ * charBits σ) ∧
    0 < 2 ^ ((tauParam n σ + tauParam n σ / 3) * charBits σ) := by
  have hsp_eq := optimalPrefSufSpace_of_ge hτ3
  have hpow := pow_table_le_div_tau hτ3
  have h2τ : 2 * tauParam n σ ≤ n :=
    (Nat.mul_le_mul_right (tauParam n σ) (by omega : 2 ≤ tauParam n σ)).trans
      ((Nat.le_div_iff_mul_le (by omega)).mp hpow.2.2)
  have hf_ds' : Fits w (dsBase + 27 + 2 * ((n + tauParam n σ - 1) / tauParam n σ) +
      2 ^ (tauParam n σ * charBits σ) +
      5 * ((n + tauParam n σ / 3 - 1) / (tauParam n σ / 3)) + 2 * tauParam n σ +
      2 ^ ((tauParam n σ + tauParam n σ / 3) * charBits σ)) := by
    have : dsBase + 27 + 2 * ((n + tauParam n σ - 1) / tauParam n σ) +
        2 ^ (tauParam n σ * charBits σ) +
        5 * ((n + tauParam n σ / 3 - 1) / (tauParam n σ / 3)) + 2 * tauParam n σ +
        2 ^ ((tauParam n σ + tauParam n σ / 3) * charBits σ) =
        dsBase + optimalPrefSufSpace n σ := by rw [hsp_eq]; omega
    rwa [this]
  exact ⟨hsp_eq, charBits_pos σ, h2τ, hf_ds', by positivity, by positivity⟩

private theorem optBuildRegime2PrepCode_exec {w src σ K dsBase : ℕ} {T : List ℕ} (x : Data 70)
    (hT : ∀ c ∈ T, c < σ)
    (hτ3 : 3 ≤ tauParam T.length σ) (hτK : tauParam T.length σ ≤ K)
    (hKb : K * charBits σ ≤ w)
    (hSrc : x.regs OptBuildReg.rSrc = src) (hN : x.regs OptBuildReg.rN = T.length)
    (hK_r : x.regs OptBuildReg.rK = K) (hDs : x.regs OptBuildReg.rDs = dsBase)
    (hSrcW : x.regs OptBuildReg.rSrcW = (T.length + K - 1) / K)
    (hB : x.regs OptBuildReg.rB = charBits σ) (hT_r : x.regs OptBuildReg.rTau = tauParam T.length σ)
    (hSrcMem : Block.HoldsList src (packString (charBits σ) K T) x.mem)
    (hf_src : Fits w (src + (T.length + K - 1) / K))
    (hf_n : Fits w (2 * T.length + 2))
    (hf_ds : Fits w (dsBase + optimalPrefSufSpace T.length σ))
    (hdisj : src + (T.length + K - 1) / K ≤ dsBase ∨
      dsBase + optimalPrefSufSpace T.length σ ≤ src) :
    let b := charBits σ
    let τ := tauParam T.length σ
    let s := τ / 3
    let numW := (T.length + τ - 1) / τ
    let numBlk := (T.length + s - 1) / s
    let ptrA := dsBase + 27
    let ptrAR := ptrA + numW
    let ptrFd := ptrAR + numW
    let ptrArrF := ptrFd + 2 ^ (τ * b)
    let ptrArrR := ptrArrF + 2 * numBlk
    let ptrScr := ptrArrR + 2 * numBlk
    ∃ x₂, ExecWithin w optBuildRegime2PrepCode x x₂ (32 * 2 ^ (τ * b) + 120 * numW + 95) ∧
      x₂.regs OptBuildReg.rN = T.length ∧ x₂.regs OptBuildReg.rB = b ∧
      x₂.regs OptBuildReg.rTau = τ ∧ x₂.regs OptBuildReg.rDsFwd = dsBase + 3 ∧
      x₂.regs OptBuildReg.rDsRev = dsBase + 15 ∧ x₂.regs OptBuildReg.rPtrA = ptrA ∧
      x₂.regs OptBuildReg.rPtrAR = ptrAR ∧ x₂.regs OptBuildReg.rPtrFd = ptrFd ∧
      x₂.regs OptBuildReg.rPtrArrF = ptrArrF ∧ x₂.regs OptBuildReg.rPtrArrR = ptrArrR ∧
      x₂.regs OptBuildReg.rPtrScr = ptrScr ∧
      x₂.mem dsBase = 1 ∧ x₂.mem (dsBase + 1) = dsBase + 3 ∧ x₂.mem (dsBase + 2) = dsBase + 15 ∧
      Block.HoldsList ptrA (packString b τ T) x₂.mem ∧
      Block.HoldsList ptrAR (packString b τ T.reverse) x₂.mem ∧
      (∀ d < 2 ^ (τ * b), x₂.mem (ptrFd + d) = firstDiffFn b τ d) ∧
      (∀ a, a < dsBase ∨ dsBase + optimalPrefSufSpace T.length σ ≤ a → x₂.mem a = x.mem a) := by
  obtain ⟨hsp_eq, hb, h2τ, hf_ds', hpow_fd, hpow_scr⟩ := r2LayoutFacts hτ3 hf_ds
  set n := T.length; set b := charBits σ; set τ := tauParam n σ; set s := τ / 3
  set numW := (n + τ - 1) / τ; set numBlk := (n + s - 1) / s
  have hTb : ∀ c ∈ T, c < 2 ^ b := fun c hc ↦ lt_two_pow_charBits (hT c hc)
  have hdisj' : src + (n + K - 1) / K ≤ dsBase ∨
      dsBase + 27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ + 2 ^ ((τ + s) * b) ≤ src := by
    rw [hsp_eq] at hdisj; omega
  set ptrA := dsBase + 27; set ptrAR := ptrA + numW; set ptrFd := ptrAR + numW
  set ptrArrF := ptrFd + 2 ^ (τ * b); set ptrArrR := ptrArrF + 2 * numBlk
  set ptrScr := ptrArrR + 2 * numBlk
  obtain ⟨x₁, he1, h1_fr, h1_df, h1_dr, h1_pA, h1_pAR, h1_pFd, h1_pAF, h1_pARr, h1_pScr,
    h1_m0, h1_m1, h1_m2, h1_mfr⟩ :=
    optBuildRegime2PtrsCode_exec x hτ3 hb h2τ hN hB hT_r hDs (hf_n.of_le (by omega)) hf_ds'
  change x₁.regs OptBuildReg.rPtrA = ptrA at h1_pA
  change x₁.regs OptBuildReg.rPtrAR = ptrAR at h1_pAR
  change x₁.regs OptBuildReg.rPtrFd = ptrFd at h1_pFd
  change x₁.regs OptBuildReg.rPtrArrF = ptrArrF at h1_pAF
  change x₁.regs OptBuildReg.rPtrArrR = ptrArrR at h1_pARr
  change x₁.regs OptBuildReg.rPtrScr = ptrScr at h1_pScr
  have hSrc_x1 : Block.HoldsList src (packString b K T) x₁.mem :=
    hSrcMem.frame fun a ha1 ha2 ↦ by
      rw [length_packString] at ha2; change a < src + (n + K - 1) / K at ha2
      exact h1_mfr a (by omega)
  obtain ⟨x₂, he2, h2_fr, h2_A, h2_AR, h2_fd, h2_mfr⟩ :=
    optBuildRegime2RepackCode_exec x₁ hτ3 hb h2τ hτK hKb hTb
      ((h1_fr _ (by decide)).trans hSrc) ((h1_fr _ (by decide)).trans hN)
      ((h1_fr _ (by decide)).trans hK_r) ((h1_fr _ (by decide)).trans hSrcW)
      ((h1_fr _ (by decide)).trans hB) ((h1_fr _ (by decide)).trans hT_r)
      h1_pA h1_pAR (by rw [h1_pFd]; dsimp only [ptrFd, ptrAR, ptrA, numW, n]; omega)
      (by rw [h1_pScr]
          dsimp only [ptrScr, ptrArrR, ptrArrF, ptrFd, ptrAR, ptrA, numW, numBlk, s, n]; omega)
      hSrc_x1 hf_src (hf_n.of_le (by omega)) hf_ds' hdisj'
  change Block.HoldsList ptrA (packString b τ T) x₂.mem at h2_A
  change Block.HoldsList ptrAR (packString b τ T.reverse) x₂.mem at h2_AR
  change ∀ d < 2 ^ (τ * b), x₂.mem (ptrFd + d) = firstDiffFn b τ d at h2_fd
  change ∀ a, a < dsBase + 27 ∨
    dsBase + 27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ + 2 ^ ((τ + s) * b) ≤ a →
    x₂.mem a = x₁.mem a at h2_mfr
  refine ⟨x₂, (he1.seq he2).mono (by dsimp only [numW, n, b, τ]; omega),
    (h2_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hN),
    (h2_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hB),
    (h2_fr _ (by decide)).trans ((h1_fr _ (by decide)).trans hT_r),
    (h2_fr _ (by decide)).trans h1_df, (h2_fr _ (by decide)).trans h1_dr,
    (h2_fr _ (by decide)).trans h1_pA, (h2_fr _ (by decide)).trans h1_pAR,
    (h2_fr _ (by decide)).trans h1_pFd, (h2_fr _ (by decide)).trans h1_pAF,
    (h2_fr _ (by decide)).trans h1_pARr, (h2_fr _ (by decide)).trans h1_pScr,
    (h2_mfr dsBase (by omega)).trans h1_m0, (h2_mfr (dsBase + 1) (by omega)).trans h1_m1,
    (h2_mfr (dsBase + 2) (by omega)).trans h1_m2, h2_A, h2_AR, h2_fd, fun a ha ↦ ?_⟩
  rw [hsp_eq] at ha
  exact (h2_mfr a (by omega)).trans (h1_mfr a (by omega))

private theorem optBuildRegime2FwdCode_exec {w src σ K dsBase : ℕ} {T : List ℕ} (x : Data 70)
    (hT : ∀ c ∈ T, c < σ)
    (hτ3 : 3 ≤ tauParam T.length σ) (hτK : tauParam T.length σ ≤ K)
    (hKb : K * charBits σ ≤ w)
    (hSrc : x.regs OptBuildReg.rSrc = src) (hN : x.regs OptBuildReg.rN = T.length)
    (hK_r : x.regs OptBuildReg.rK = K) (hDs : x.regs OptBuildReg.rDs = dsBase)
    (hSrcW : x.regs OptBuildReg.rSrcW = (T.length + K - 1) / K)
    (hB : x.regs OptBuildReg.rB = charBits σ) (hT_r : x.regs OptBuildReg.rTau = tauParam T.length σ)
    (hSrcMem : Block.HoldsList src (packString (charBits σ) K T) x.mem)
    (hf_src : Fits w (src + (T.length + K - 1) / K))
    (hf_n : Fits w (2 * T.length + 2))
    (hf_ds : Fits w (dsBase + optimalPrefSufSpace T.length σ))
    (hdisj : src + (T.length + K - 1) / K ≤ dsBase ∨
      dsBase + optimalPrefSufSpace T.length σ ≤ src) :
    let b := charBits σ
    let τ := tauParam T.length σ
    let s := τ / 3
    let numW := (T.length + τ - 1) / τ
    let numBlk := (T.length + s - 1) / s
    let ptrA := dsBase + 27
    let ptrAR := ptrA + numW
    let ptrFd := ptrAR + numW
    let ptrArrF := ptrFd + 2 ^ (τ * b)
    let ptrArrR := ptrArrF + 2 * numBlk
    let ptrScr := ptrArrR + 2 * numBlk
    ∃ x₄, ExecWithin w optBuildRegime2FwdCode x x₄
        (25 * 2 ^ ((τ + s) * b) + 32 * 2 ^ (τ * b) + 820 * numBlk + 120 * numW +
          250 * (T.length / τ) + 250 * τ + 660) ∧
      x₄.regs OptBuildReg.rN = T.length ∧ x₄.regs OptBuildReg.rB = b ∧
      x₄.regs OptBuildReg.rTau = τ ∧ x₄.regs OptBuildReg.rDsRev = dsBase + 15 ∧
      x₄.regs OptBuildReg.rPtrAR = ptrAR ∧ x₄.regs OptBuildReg.rPtrFd = ptrFd ∧
      x₄.regs OptBuildReg.rPtrArrR = ptrArrR ∧ x₄.regs OptBuildReg.rPtrScr = ptrScr ∧
      x₄.mem dsBase = 1 ∧ x₄.mem (dsBase + 1) = dsBase + 3 ∧ x₄.mem (dsBase + 2) = dsBase + 15 ∧
      PackedZRep (dsBase + 3) b τ T x₄.mem ∧ PackedZFits w (dsBase + 3) b τ T x₄.mem ∧
      x₄.mem (dsBase + 3 + 9) = ptrA ∧ x₄.mem (dsBase + 3 + 10) = ptrFd ∧
      x₄.mem (dsBase + 3 + 11) = ptrArrF ∧
      Block.HoldsList ptrAR (packString b τ T.reverse) x₄.mem ∧
      (∀ d < 2 ^ (τ * b), x₄.mem (ptrFd + d) = firstDiffFn b τ d) ∧
      (∀ a, a < dsBase ∨ dsBase + optimalPrefSufSpace T.length σ ≤ a → x₄.mem a = x.mem a) := by
  obtain ⟨hsp_eq, hb, h2τ, hf_ds', hpow_fd, hpow_scr⟩ := r2LayoutFacts hτ3 hf_ds
  set n := T.length; set b := charBits σ; set τ := tauParam n σ; set s := τ / 3
  set numW := (n + τ - 1) / τ; set numBlk := (n + s - 1) / s
  have hTb : ∀ c ∈ T, c < 2 ^ b := fun c hc ↦ lt_two_pow_charBits (hT c hc)
  set ptrA := dsBase + 27; set ptrAR := ptrA + numW; set ptrFd := ptrAR + numW
  set ptrArrF := ptrFd + 2 ^ (τ * b); set ptrArrR := ptrArrF + 2 * numBlk
  set ptrScr := ptrArrR + 2 * numBlk
  obtain ⟨x₂, hePrep, h2_n, h2_b, h2_t, h2_df, h2_dr, h2_pA, h2_pAR, h2_pFd, h2_pAF, h2_pARr,
    h2_pScr, h2_m0, h2_m1, h2_m2, h2_A, h2_AR, h2_fd, h2_mfr⟩ :=
    optBuildRegime2PrepCode_exec x hT hτ3 hτK hKb hSrc hN hK_r hDs hSrcW hB hT_r hSrcMem
      hf_src hf_n hf_ds hdisj
  change x₂.regs OptBuildReg.rN = n at h2_n
  change x₂.regs OptBuildReg.rB = b at h2_b
  change x₂.regs OptBuildReg.rTau = τ at h2_t
  change x₂.regs OptBuildReg.rPtrA = ptrA at h2_pA
  change x₂.regs OptBuildReg.rPtrAR = ptrAR at h2_pAR
  change x₂.regs OptBuildReg.rPtrFd = ptrFd at h2_pFd
  change x₂.regs OptBuildReg.rPtrArrF = ptrArrF at h2_pAF
  change x₂.regs OptBuildReg.rPtrArrR = ptrArrR at h2_pARr
  change x₂.regs OptBuildReg.rPtrScr = ptrScr at h2_pScr
  change Block.HoldsList ptrA (packString b τ T) x₂.mem at h2_A
  change Block.HoldsList ptrAR (packString b τ T.reverse) x₂.mem at h2_AR
  change ∀ d < 2 ^ (τ * b), x₂.mem (ptrFd + d) = firstDiffFn b τ d at h2_fd
  have hp3 : ∃ x₃, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c0 ← OptBuildReg.rDsFwd; OptBuildReg.c1 ← OptBuildReg.rPtrA;
      OptBuildReg.c2 ← OptBuildReg.rN; OptBuildReg.c3 ← OptBuildReg.rB;
      OptBuildReg.c4 ← OptBuildReg.rTau; OptBuildReg.c5 ← OptBuildReg.rPtrFd;
      OptBuildReg.c6 ← OptBuildReg.rPtrArrF; OptBuildReg.c7 ← OptBuildReg.rPtrScr ]) x₂ x₃ 8 ∧
      (∀ r : Fin 70, r.val < 17 → x₃.regs r = x₂.regs r) ∧
      x₃.regs OptBuildReg.c0 = dsBase + 3 ∧ x₃.regs OptBuildReg.c1 = ptrA ∧
      x₃.regs OptBuildReg.c2 = n ∧ x₃.regs OptBuildReg.c3 = b ∧ x₃.regs OptBuildReg.c4 = τ ∧
      x₃.regs OptBuildReg.c5 = ptrFd ∧ x₃.regs OptBuildReg.c6 = ptrArrF ∧
      x₃.regs OptBuildReg.c7 = ptrScr ∧ x₃.mem = x₂.mem := by
    clear hePrep hSrcMem h2_A h2_AR
    refine WP.exists_execWithin ?_
    wram_exec [h2_df, h2_pA, h2_n, h2_b, h2_t, h2_pFd, h2_pAF, h2_pScr]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl⟩
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
  obtain ⟨x₃, he3, h3_fr, h3_c0, h3_c1, h3_c2, h3_c3, h3_c4, h3_c5, h3_c6, h3_c7, h3_mem⟩ := hp3
  have hvFwd : PZBuildValid w (dsBase + 3) ptrA ptrFd ptrArrF ptrScr b τ T :=
    mkPZBuildValidFwd hτ3 h2τ hb hTb hf_n hf_ds'
  obtain ⟨x₄, he4, ⟨h4_repF, h4_fitF, h4_pA, h4_pFd, h4_pArr, h4_mfr⟩, h4_rfr⟩ :=
    ExecWithin.rename_post (optSubMap_inj (k := 53) (by decide))
      (buildPackedZCode_exec (x₃.comap (optSubMap (by decide))) hvFwd
        (by change x₃.regs OptBuildReg.c0 = dsBase + 3; exact h3_c0)
        (by change x₃.regs OptBuildReg.c1 = ptrA; exact h3_c1)
        (by change x₃.regs OptBuildReg.c2 = n; exact h3_c2)
        (by change x₃.regs OptBuildReg.c3 = b; exact h3_c3)
        (by change x₃.regs OptBuildReg.c4 = τ; exact h3_c4)
        (by change x₃.regs OptBuildReg.c5 = ptrFd; exact h3_c5)
        (by change x₃.regs OptBuildReg.c6 = ptrArrF; exact h3_c6)
        (by change x₃.regs OptBuildReg.c7 = ptrScr; exact h3_c7)
        (by rw [Data.comap_mem, h3_mem]; exact h2_A)
        (by rw [Data.comap_mem, h3_mem]; exact h2_fd))
  change ∀ a, (a < dsBase + 3 ∨ dsBase + 3 + 12 ≤ a) →
    (a < ptrArrF ∨ ptrArrF + 2 * numBlk ≤ a) →
    (a < ptrScr ∨ ptrScr + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ a) →
    x₄.mem a = x₃.mem a at h4_mfr
  have heAll : ExecWithin w optBuildRegime2FwdCode x x₄
      (25 * 2 ^ ((τ + s) * b) + 32 * 2 ^ (τ * b) + 820 * numBlk + 120 * numW +
        250 * (n / τ) + 250 * τ + 660) :=
    (hePrep.seq (he3.seq he4)).mono (by dsimp only [numW, numBlk, n, s, b, τ]; omega)
  have h4_fr : ∀ r : Fin 70, r.val < 17 → x₄.regs r = x₂.regs r := fun r hr ↦
    (h4_rfr r (optSubMap_ne_low (by decide) r hr)).trans (h3_fr r hr)
  have h4_n' : x₄.regs OptBuildReg.rN = n := (h4_fr _ (by decide)).trans h2_n
  have h4_b' : x₄.regs OptBuildReg.rB = b := (h4_fr _ (by decide)).trans h2_b
  have h4_t' : x₄.regs OptBuildReg.rTau = τ := (h4_fr _ (by decide)).trans h2_t
  have h4_dr' : x₄.regs OptBuildReg.rDsRev = dsBase + 15 := (h4_fr _ (by decide)).trans h2_dr
  have h4_pAR' : x₄.regs OptBuildReg.rPtrAR = ptrAR := (h4_fr _ (by decide)).trans h2_pAR
  have h4_pFd' : x₄.regs OptBuildReg.rPtrFd = ptrFd := (h4_fr _ (by decide)).trans h2_pFd
  have h4_pARr' : x₄.regs OptBuildReg.rPtrArrR = ptrArrR := (h4_fr _ (by decide)).trans h2_pARr
  have h4_pScr' : x₄.regs OptBuildReg.rPtrScr = ptrScr := (h4_fr _ (by decide)).trans h2_pScr
  clear hePrep he3 he4 h3_fr h4_rfr h4_fr hSrcMem h2_A hvFwd h2_df h2_pA h2_pAF
    h3_c0 h3_c1 h3_c2 h3_c3 h3_c4 h3_c5 h3_c6 h3_c7
  have h4_post :
      x₄.mem dsBase = 1 ∧ x₄.mem (dsBase + 1) = dsBase + 3 ∧ x₄.mem (dsBase + 2) = dsBase + 15 ∧
      Block.HoldsList ptrAR (packString b τ T.reverse) x₄.mem ∧
      (∀ d < 2 ^ (τ * b), x₄.mem (ptrFd + d) = firstDiffFn b τ d) ∧
      (∀ a, a < dsBase ∨ dsBase + optimalPrefSufSpace n σ ≤ a → x₄.mem a = x.mem a) := by
    clear heAll h4_repF h4_fitF h4_pA h4_pFd h4_pArr h4_n' h4_b' h4_t' h4_dr' h4_pAR' h4_pFd'
      h4_pARr' h4_pScr' h2_n h2_b h2_t h2_dr h2_pAR h2_pFd h2_pARr h2_pScr hSrc hN hK_r hDs hSrcW
      hB hT_r hf_src hf_n hf_ds hf_ds' hdisj hT hTb hτK hKb
    refine ⟨
      by rw [h4_mfr dsBase (by omega) (by omega) (by omega), h3_mem]; exact h2_m0,
      by rw [h4_mfr (dsBase + 1) (by omega) (by omega) (by omega), h3_mem]; exact h2_m1,
      by rw [h4_mfr (dsBase + 2) (by omega) (by omega) (by omega), h3_mem]; exact h2_m2,
      h2_AR.frame fun a ha1 ha2 ↦ by
        rw [length_packString, List.length_reverse] at ha2; change a < ptrAR + numW at ha2
        exact (h4_mfr a (by omega) (by omega) (by omega)).trans (congrFun h3_mem a),
      fun d hd ↦ by
        rw [h4_mfr _ (by omega) (by omega) (by omega), h3_mem]; exact h2_fd d hd,
      fun a ha ↦ by
        have ha' : a < dsBase ∨
            dsBase + 27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ + 2 ^ ((τ + s) * b) ≤ a := by
          rw [hsp_eq] at ha; omega
        exact (h4_mfr a (by omega) (by omega) (by omega)).trans
          ((congrFun h3_mem a).trans (h2_mfr a ha))⟩
  obtain ⟨h4_m0, h4_m1, h4_m2, h4_AR, h4_fd, h4_out⟩ := h4_post
  exact ⟨x₄, heAll, h4_n', h4_b', h4_t', h4_dr', h4_pAR', h4_pFd', h4_pARr', h4_pScr',
    h4_m0, h4_m1, h4_m2, h4_repF, h4_fitF, h4_pA, h4_pFd, h4_pArr, h4_AR, h4_fd, h4_out⟩

private theorem optBuildRegime2Code_exec {w src σ K dsBase : ℕ} {T : List ℕ} (x : Data 70)
    (hσ : 2 ≤ σ) (hT : ∀ c ∈ T, c < σ)
    (hτ3 : 3 ≤ tauParam T.length σ) (hτK : tauParam T.length σ ≤ K)
    (hKb : K * charBits σ ≤ w)
    (hSrc : x.regs OptBuildReg.rSrc = src) (hN : x.regs OptBuildReg.rN = T.length)
    (hK_r : x.regs OptBuildReg.rK = K) (hDs : x.regs OptBuildReg.rDs = dsBase)
    (hSrcW : x.regs OptBuildReg.rSrcW = (T.length + K - 1) / K)
    (hB : x.regs OptBuildReg.rB = charBits σ) (hT_r : x.regs OptBuildReg.rTau = tauParam T.length σ)
    (hSrcMem : Block.HoldsList src (packString (charBits σ) K T) x.mem)
    (hf_src : Fits w (src + (T.length + K - 1) / K))
    (hf_n : Fits w (2 * T.length + 2))
    (hf_ds : Fits w (dsBase + optimalPrefSufSpace T.length σ))
    (hdisj : src + (T.length + K - 1) / K ≤ dsBase ∨
      dsBase + optimalPrefSufSpace T.length σ ≤ src) :
    let b := charBits σ
    let τ := tauParam T.length σ
    let s := τ / 3
    let numW := (T.length + τ - 1) / τ
    let numBlk := (T.length + s - 1) / s
    ∃ y, ExecWithin w optBuildRegime2Code x y
        (50 * 2 ^ ((τ + s) * b) + 32 * 2 ^ (τ * b) + 1640 * numBlk + 120 * numW +
          500 * (T.length / τ) + 500 * τ + 1300) ∧
      OptimalPrefSufRep w dsBase σ T y.mem ∧
      (∀ a, a < dsBase ∨ dsBase + optimalPrefSufSpace T.length σ ≤ a → y.mem a = x.mem a) := by
  obtain ⟨hsp_eq, hb, h2τ, hf_ds', hpow_fd, hpow_scr⟩ := r2LayoutFacts hτ3 hf_ds
  set n := T.length; set b := charBits σ; set τ := tauParam n σ; set s := τ / 3
  set numW := (n + τ - 1) / τ; set numBlk := (n + s - 1) / s
  have hTbR : ∀ c ∈ T.reverse, c < 2 ^ b := fun c hc ↦
    lt_two_pow_charBits (hT c (List.mem_reverse.mp hc))
  set ptrA := dsBase + 27; set ptrAR := ptrA + numW; set ptrFd := ptrAR + numW
  set ptrArrF := ptrFd + 2 ^ (τ * b); set ptrArrR := ptrArrF + 2 * numBlk
  set ptrScr := ptrArrR + 2 * numBlk
  obtain ⟨x₄, heFwd, h4_n, h4_b, h4_t, h4_dr, h4_pAR, h4_pFd, h4_pARr, h4_pScr,
    h4_m0, h4_m1, h4_m2, h4_repF, h4_fitF, h4_pA, h4_pFd_m, h4_pArrF_m, h4_AR, h4_fd, h4_mfr⟩ :=
    optBuildRegime2FwdCode_exec x hT hτ3 hτK hKb hSrc hN hK_r hDs hSrcW hB hT_r hSrcMem
      hf_src hf_n hf_ds hdisj
  change x₄.regs OptBuildReg.rN = n at h4_n
  change x₄.regs OptBuildReg.rB = b at h4_b
  change x₄.regs OptBuildReg.rTau = τ at h4_t
  change x₄.regs OptBuildReg.rPtrAR = ptrAR at h4_pAR
  change x₄.regs OptBuildReg.rPtrFd = ptrFd at h4_pFd
  change x₄.regs OptBuildReg.rPtrArrR = ptrArrR at h4_pARr
  change x₄.regs OptBuildReg.rPtrScr = ptrScr at h4_pScr
  change x₄.mem (dsBase + 3 + 10) = ptrFd at h4_pFd_m
  change x₄.mem (dsBase + 3 + 11) = ptrArrF at h4_pArrF_m
  change Block.HoldsList ptrAR (packString b τ T.reverse) x₄.mem at h4_AR
  change ∀ d < 2 ^ (τ * b), x₄.mem (ptrFd + d) = firstDiffFn b τ d at h4_fd
  have hp5 : ∃ x₅, ExecWithin (B := .standard) w (ram[
      OptBuildReg.c0 ← OptBuildReg.rDsRev; OptBuildReg.c1 ← OptBuildReg.rPtrAR;
      OptBuildReg.c2 ← OptBuildReg.rN; OptBuildReg.c3 ← OptBuildReg.rB;
      OptBuildReg.c4 ← OptBuildReg.rTau; OptBuildReg.c5 ← OptBuildReg.rPtrFd;
      OptBuildReg.c6 ← OptBuildReg.rPtrArrR; OptBuildReg.c7 ← OptBuildReg.rPtrScr ]) x₄ x₅ 8 ∧
      x₅.regs OptBuildReg.c0 = dsBase + 15 ∧ x₅.regs OptBuildReg.c1 = ptrAR ∧
      x₅.regs OptBuildReg.c2 = n ∧ x₅.regs OptBuildReg.c3 = b ∧ x₅.regs OptBuildReg.c4 = τ ∧
      x₅.regs OptBuildReg.c5 = ptrFd ∧ x₅.regs OptBuildReg.c6 = ptrArrR ∧
      x₅.regs OptBuildReg.c7 = ptrScr ∧ x₅.mem = x₄.mem := by
    clear heFwd hSrcMem h4_AR h4_repF
    refine WP.exists_execWithin ?_
    wram_exec [h4_dr, h4_pAR, h4_n, h4_b, h4_t, h4_pFd, h4_pARr, h4_pScr]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₅, he5, h5_c0, h5_c1, h5_c2, h5_c3, h5_c4, h5_c5, h5_c6, h5_c7, h5_mem⟩ := hp5
  have hrev_len : T.reverse.length = n := List.length_reverse
  have hvRev : PZBuildValid w (dsBase + 15) ptrAR ptrFd ptrArrR ptrScr b τ T.reverse :=
    mkPZBuildValidRev hτ3 h2τ hb hTbR hf_n hf_ds'
  obtain ⟨y, he6, ⟨hy_repR, hy_fitR, _, _, _, hy_mfr⟩, _⟩ :=
    ExecWithin.rename_post (optSubMap_inj (k := 53) (by decide))
      (buildPackedZCode_exec (x₅.comap (optSubMap (by decide))) hvRev
        (by change x₅.regs OptBuildReg.c0 = dsBase + 15; exact h5_c0)
        (by change x₅.regs OptBuildReg.c1 = ptrAR; exact h5_c1)
        (by change x₅.regs OptBuildReg.c2 = T.reverse.length; rw [hrev_len]; exact h5_c2)
        (by change x₅.regs OptBuildReg.c3 = b; exact h5_c3)
        (by change x₅.regs OptBuildReg.c4 = τ; exact h5_c4)
        (by change x₅.regs OptBuildReg.c5 = ptrFd; exact h5_c5)
        (by change x₅.regs OptBuildReg.c6 = ptrArrR; exact h5_c6)
        (by change x₅.regs OptBuildReg.c7 = ptrScr; exact h5_c7)
        (by rw [Data.comap_mem, h5_mem]; exact h4_AR)
        (by rw [Data.comap_mem, h5_mem]; exact h4_fd))
  have heAll : ExecWithin w optBuildRegime2Code x y
      (50 * 2 ^ ((τ + s) * b) + 32 * 2 ^ (τ * b) + 1640 * numBlk + 120 * numW +
        500 * (n / τ) + 500 * τ + 1300) :=
    (heFwd.seq (he5.seq he6)).mono (by rw [hrev_len]; dsimp only [numW, numBlk, n, s, b, τ]; omega)
  have hy_eq_x4 : ∀ a, (a < dsBase + 15 ∨ dsBase + 27 ≤ a) →
      (a < ptrArrR ∨ ptrArrR + 2 * numBlk ≤ a) →
      (a < ptrScr ∨ ptrScr + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ a) →
      y.mem a = x₄.mem a := fun a h1 h2 h3 ↦
    (hy_mfr a h1 (by rw [hrev_len]; exact h2) (by rw [hrev_len]; exact h3)).trans
      (congrFun h5_mem a)
  clear heFwd he5 he6 hSrcMem h4_AR h4_fd hy_mfr h5_mem hvRev h4_dr h4_pAR h4_pFd h4_pARr
    h4_pScr h5_c0 h5_c1 h5_c2 h5_c3 h5_c4 h5_c5 h5_c6 h5_c7
  have hy_m0 : y.mem dsBase = 1 :=
    (hy_eq_x4 dsBase (by omega) (by omega) (by omega)).trans h4_m0
  have hy_m1 : y.mem (dsBase + 1) = dsBase + 3 :=
    (hy_eq_x4 (dsBase + 1) (by omega) (by omega) (by omega)).trans h4_m1
  have hy_m2 : y.mem (dsBase + 2) = dsBase + 15 :=
    (hy_eq_x4 (dsBase + 2) (by omega) (by omega) (by omega)).trans h4_m2
  have ⟨hy_repF, hy_fitF⟩ :=
    packedZRep_frame h4_repF h4_fitF h4_pA h4_pFd_m h4_pArrF_m
      (fun d hd ↦ hy_eq_x4 _ (by omega) (by omega) (by omega))
      (fun a ha1 ha2 ↦ by
        change a < ptrA + numW at ha2; exact hy_eq_x4 a (by omega) (by omega) (by omega))
      (fun d hd ↦ by
        change d < 2 ^ (τ * b) at hd; exact hy_eq_x4 _ (by omega) (by omega) (by omega))
      (fun j hj ↦ by
        change j < 2 * numBlk at hj; exact hy_eq_x4 _ (by omega) (by omega) (by omega))
  refine ⟨y, heAll,
    OptimalPrefSufRep.mk_regime2 (by omega) hσ hτ3 hy_m0 (hy_m1.symm ▸ hy_repF)
      (hy_m1.symm ▸ hy_fitF) (hy_m2.symm ▸ hy_repR) (hy_m2.symm ▸ hy_fitR)
      (hf_ds'.of_le (by omega)) hf_n,
    fun a ha ↦ ?_⟩
  have ha' : a < dsBase ∨
      dsBase + 27 + 2 * numW + 2 ^ (τ * b) + 5 * numBlk + 2 * τ + 2 ^ ((τ + s) * b) ≤ a := by
    rw [hsp_eq] at ha; omega
  exact (hy_eq_x4 a (by omega) (by omega) (by omega)).trans (h4_mfr a ha)

/-! ## Top-level theorem (`optimalPrefSufBuildCode_exec`) -/

/-- `optimalPrefSufBuildCode` constructs `OptimalPrefSufRep w dsBase σ T y.mem` within
`tBuild` Word-RAM instructions where `(tBuild : ℝ) ≤ 500000 * (|T| / log_σ |T|)`, modifying only
`[dsBase, dsBase + optimalPrefSufSpace |T| σ)`. -/
theorem optimalPrefSufBuildCode_exec {w src σ K dsBase : ℕ} {T : List ℕ} (x : Data 70)
    (hn : 2 ≤ T.length) (hσ : 2 ≤ σ) (hT : ∀ c ∈ T, c < σ)
    (hK : 1 ≤ K) (hKb : K * charBits σ ≤ w)
    (hτK : 3 ≤ tauParam T.length σ → tauParam T.length σ ≤ K)
    (hSrc : x.regs OptBuildReg.rSrc = src) (hN : x.regs OptBuildReg.rN = T.length)
    (hSig : x.regs OptBuildReg.rSig = σ) (hK_r : x.regs OptBuildReg.rK = K)
    (hDs : x.regs OptBuildReg.rDs = dsBase)
    (hSrcMem : Block.HoldsList src (packString (charBits σ) K T) x.mem)
    (hf_src : Fits w (src + (T.length + K - 1) / K))
    (hf_ds : Fits w (dsBase + optimalPrefSufSpace T.length σ))
    (hf_n : Fits w (2 * T.length + K + 2))
    (hf_σ : Fits w σ)
    (hdisj : src + (T.length + K - 1) / K ≤ dsBase ∨
      dsBase + optimalPrefSufSpace T.length σ ≤ src) :
    ∃ (y : Data 70) (tBuild : ℕ),
      ExecWithin w optimalPrefSufBuildCode x y tBuild ∧
      (tBuild : ℝ) ≤ 500000 * ((T.length : ℝ) / Real.logb (σ : ℝ) (T.length : ℝ)) ∧
      OptimalPrefSufRep w dsBase σ T y.mem ∧
      (∀ a, a < dsBase ∨ dsBase + optimalPrefSufSpace T.length σ ≤ a → y.mem a = x.mem a) := by
  set n := T.length
  set b := charBits σ
  set τ := tauParam n σ
  obtain ⟨x₁, he1, h1_src, h1_n, _, h1_k, h1_ds, h1_sw, h1_b, h1_t, h1_mem⟩ :=
    optBuildParamsCode_exec x hn hσ hK hSrc hN hSig hK_r hDs (hf_n.of_le (by omega)) hf_σ
  have hf3 : Fits w 3 := hf_n.of_le (by omega)
  have he2 : ExecWithin (B := .standard) w (ram[ OptBuildReg.rTmp ← #3 ]) x₁
      (x₁.set OptBuildReg.rTmp 3) 1 := (Exec.const hf3).within
  set x₂ := x₁.set OptBuildReg.rTmp 3
  have h2_src : x₂.regs OptBuildReg.rSrc = src := by simp +decide [x₂, h1_src]
  have h2_n : x₂.regs OptBuildReg.rN = n := by simp +decide [x₂, h1_n]
  have h2_k : x₂.regs OptBuildReg.rK = K := by simp +decide [x₂, h1_k]
  have h2_ds : x₂.regs OptBuildReg.rDs = dsBase := by simp +decide [x₂, h1_ds]
  have h2_sw : x₂.regs OptBuildReg.rSrcW = (n + K - 1) / K := by simp +decide [x₂, h1_sw]
  have h2_b : x₂.regs OptBuildReg.rB = b := by simp +decide [x₂, h1_b, b]
  have h2_t : x₂.regs OptBuildReg.rTau = τ := by simp +decide [x₂, h1_t, τ]
  have h2_tmp : x₂.regs OptBuildReg.rTmp = 3 := by simp +decide [x₂]
  have h2_mem : x₂.mem = x.mem := h1_mem
  by_cases hlt : τ < 3
  · have hc : (Cond.lt OptBuildReg.rTau OptBuildReg.rTmp).Holds x₂ := by
      simp only [Cond.holds_lt, h2_t, h2_tmp]; exact hlt
    have hsp1 : optimalPrefSufSpace n σ = 4 * n + 3 := optimalPrefSufSpace_of_lt hlt
    have hf_ds1 : Fits w (dsBase + 4 * n + 3) := by
      have : dsBase + 4 * n + 3 = dsBase + optimalPrefSufSpace n σ := by rw [hsp1]; omega
      rwa [this]
    have hdisj1 : src + (n + K - 1) / K ≤ dsBase ∨ dsBase + 4 * n + 3 ≤ src := by
      rw [hsp1] at hdisj; omega
    obtain ⟨y, he3, hy_rep, hy_mfr⟩ :=
      optBuildRegime1Code_exec x₂ hn hσ hT hK hKb hlt h2_src h2_n h2_k h2_ds h2_sw h2_b
        (h2_mem.symm ▸ hSrcMem) hf_src hf_ds1 hdisj1
    exact ⟨y, 5 * b + 5 * Nat.log 2 n + 200 * n + 120,
      (he1.seq (he2.seq (ExecWithin.branch_pos hc he3))).mono (by omega),
      optBuildTime_regime1_le hn hσ hlt, hy_rep,
      fun a ha ↦ (hy_mfr a (by rw [hsp1] at ha; omega)).trans (congrFun h2_mem a)⟩
  · have hnc : ¬ (Cond.lt OptBuildReg.rTau OptBuildReg.rTmp).Holds x₂ := by
      simp only [Cond.holds_lt, h2_t, h2_tmp]; exact hlt
    have hτ3 : 3 ≤ τ := Nat.le_of_not_lt hlt
    obtain ⟨y, he3, hy_rep, hy_mfr⟩ :=
      optBuildRegime2Code_exec x₂ hσ hT hτ3 (hτK hτ3) hKb h2_src h2_n h2_k h2_ds h2_sw h2_b h2_t
        (h2_mem.symm ▸ hSrcMem) hf_src (hf_n.of_le (by omega)) hf_ds hdisj
    set s := τ / 3
    exact ⟨y, 5 * b + 5 * Nat.log 2 n + 50 * 2 ^ ((τ + s) * b) + 32 * 2 ^ (τ * b) +
        1640 * ((n + s - 1) / s) + 120 * ((n + τ - 1) / τ) + 500 * (n / τ) + 500 * τ + 1330,
      (he1.seq (he2.seq (ExecWithin.branch_neg hnc he3))).mono (by dsimp only [b, τ, s, n]; omega),
      optBuildTime_regime2_le hn hσ hτ3, hy_rep,
      fun a ha ↦ (hy_mfr a ha).trans (congrFun h2_mem a)⟩

end Papers.arxiv_2411_03784
