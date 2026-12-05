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

public import Papers.arxiv_2411_03784.WordRAM.OptimalPrefSufBuild

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Log

/-!
# Optimal `O(1)`-Time Prefix-Suffix Query and Theorem 1

This module implements and verifies `optimalPrefSufQueryCode` and proves **Theorem 1**
(`\label{the:main}`, `main.tex:55-58`):

* Given a `K`-packed string `T` of length `n ≥ 2` over an integer alphabet `[0, σ)` (`σ ≥ 2`),
  `optimalPrefSufBuildCode` constructs `OptimalPrefSufRep w dsBase σ T` in
  `O(n / log_σ n)` Word-RAM time (`≤ 500000 * (n / log_σ n)` instructions) and
  `O(n / log_σ n)` words of space (`≤ 2000 * (n / log_σ n)` words).
* `optimalPrefSufQueryCode` answers any prefix-suffix query `PrefSuf(i, j)` (`i, j ∈ [0, n)`) in
  `O(1)` worst-case time (`≤ 400` Word-RAM instructions) without modifying memory, outputting a
  3-word `CompactAP` (`start`, `step`, `count`) encoding the exact set of all occurrences of `T`
  in `T[0..i] T[j..n-1]`.
* Unconditional non-degenerate witnesses (`theorem_main_nonvacuous_regime1` for the Figure 1
  string in Regime 1, and `theorem_main_nonvacuous_regime2` for a packed string of length `2 ^ 24`
  in Regime 2) establish joint non-vacuity of all hypotheses in both branches.

## Main definitions

* `Papers.arxiv_2411_03784.OptQReg`: register convention for `optimalPrefSufQueryCode`.
* `Papers.arxiv_2411_03784.optimalPrefSufQueryCode`: `O(1)`-time Word-RAM `PrefSuf(i, j)`
  query program dispatching between Regime 1 (`LinearPrefSufRep`) and Regime 2 (`PackedZRep`).

## Main results

* `Papers.arxiv_2411_03784.optimalPrefSufQueryCode_exec`: proves `≤ 400`-step read-only
  execution outputting `(prefSufCompact T i j).{start, step, count}`.
* `Papers.arxiv_2411_03784.theorem_main`: **Theorem 1**, combining
  `optimalPrefSufSpace_le`, `optimalPrefSufBuildCode_exec`, `optimalPrefSufQueryCode_exec`, and
  `mem_prefSufCompact_iff`.
* `Papers.arxiv_2411_03784.theorem_main_nonvacuous_regime1`: concrete Regime 1 witness.
* `Papers.arxiv_2411_03784.theorem_main_nonvacuous_regime2`: concrete Regime 2 witness.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## `O(1)`-time query program (`Fin 36`, callees shifted `+12`) -/

/- Register convention for `optimalPrefSufQueryCode`. -/
namespace OptQReg
/-- Input: data structure base address `dsBase`. -/
abbrev rDs : Fin 36 := 0
/-- Input: query prefix endpoint `i ∈ [0, n)`. -/
abbrev rI : Fin 36 := 1
/-- Input: query suffix start `j ∈ [0, n)`. -/
abbrev rJ : Fin 36 := 2
/-- Output: `CompactAP.start`. -/
abbrev outStart : Fin 36 := 3
/-- Output: `CompactAP.step`. -/
abbrev outStep : Fin 36 := 4
/-- Output: `CompactAP.count`. -/
abbrev outCount : Fin 36 := 5
private abbrev rDsFwd : Fin 36 := 6
private abbrev rDsRev : Fin 36 := 7
private abbrev rN : Fin 36 := 8
private abbrev rP : Fin 36 := 9
private abbrev rZFwd : Fin 36 := 10
private abbrev rZRev : Fin 36 := 11
private abbrev c0 : Fin 36 := 12
private abbrev c1 : Fin 36 := 13
private abbrev c2 : Fin 36 := 14
private abbrev c3 : Fin 36 := 15
private abbrev c4 : Fin 36 := 16
private abbrev c5 : Fin 36 := 17
private abbrev c6 : Fin 36 := 18
private abbrev c7 : Fin 36 := 19
private abbrev c8 : Fin 36 := 20
end OptQReg

private def optQSubMap {m : ℕ} (hm : m ≤ 24) (r : Fin m) : Fin 36 := ⟨r.val + 12, by omega⟩

private theorem optQSubMap_inj {m : ℕ} (hm : m ≤ 24) : Function.Injective (optQSubMap hm) := by
  intro a b h
  exact Fin.ext (by have := congrArg Fin.val h; dsimp only [optQSubMap] at this; omega)

private theorem optQSubMap_ne_low {m : ℕ} (hm : m ≤ 24) (r : Fin 36) (hr : r.val < 12) :
    ∀ j : Fin m, optQSubMap hm j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [optQSubMap] at this; omega

private def optQueryRegime2Code : Code .standard 36 :=
  open OptQReg in
  .seq (ram[
      c0 ← #1; c1 ← rDs + c0; rDsFwd ← *c1;
      c0 ← #2; c1 ← rDs + c0; rDsRev ← *c1;
      rN ← *rDsFwd;
      c0 ← #8; c1 ← rDsFwd + c0; rP ← *c1;
      rZFwd ← #0; rZRev ← #0 ])
    (.seq
      (.branch (.lt rI rJ)
        (ram[ c0 ← #0 ])
        (.seq (ram[ c0 ← #1; c1 ← rI - rJ; c1 ← c1 + c0 ])
          (.branch (.lt c1 rN)
            (.seq (ram[ c0 ← rDsFwd ])
              (.seq (queryPackedZCode.rename (optQSubMap (by decide)))
                (.seq (ram[ rZFwd ← c2; c0 ← rDsRev ])
                  (.seq (queryPackedZCode.rename (optQSubMap (by decide)))
                    (ram[ rZRev ← c2 ])))))
            (ram[ c0 ← #0 ]))))
      (.seq (ram[ c0 ← rN; c1 ← rP; c2 ← rZFwd; c3 ← rZRev; c4 ← rI; c5 ← rJ ])
        (.seq (prefSufFromValuesCode.rename (optQSubMap (by decide)))
          (ram[ outStart ← c6; outStep ← c7; outCount ← c8 ]))))

/-- `O(1)`-time Word-RAM query program for `PrefSuf(i, j)` on `OptimalPrefSufRep`:
dispatches on the regime tag `mem[dsBase]` (`0` → `linearPrefSufQueryCode`, `1` → two `O(1)`
packed Z-queries + `prefSufFromValuesCode`), writing `(start, step, count)` into
`(OptQReg.outStart, OptQReg.outStep, OptQReg.outCount)` without modifying memory. -/
def optimalPrefSufQueryCode : Code .standard 36 :=
  open OptQReg in
  .seq (ram[ c0 ← *rDs; c1 ← #0 ])
    (.branch (.eq c0 c1)
      (.seq (ram[ c0 ← rI; c1 ← rJ; c3 ← #1; c2 ← rDs + c3 ])
        (.seq (linearPrefSufQueryCode.rename (optQSubMap (by decide)))
          (ram[ outStart ← c3; outStep ← c4; outCount ← c5 ])))
      optQueryRegime2Code)

private theorem optQueryRegime2Code_exec {w dsBase b τ i j : ℕ} {T : List ℕ} (x : Data 36)
    (hDs : x.regs OptQReg.rDs = dsBase) (hI : x.regs OptQReg.rI = i) (hJ : x.regs OptQReg.rJ = j)
    (hi : i < T.length) (hj : j < T.length)
    (hrepF : PackedZRep (x.mem (dsBase + 1)) b τ T x.mem)
    (hfitF : PackedZFits w (x.mem (dsBase + 1)) b τ T x.mem)
    (hrepR : PackedZRep (x.mem (dsBase + 2)) b τ T.reverse x.mem)
    (hfitR : PackedZFits w (x.mem (dsBase + 2)) b τ T.reverse x.mem)
    (hf_ds3 : Fits w (dsBase + 3)) (hf_2n : Fits w (2 * T.length + 2)) :
    let ap := prefSufCompact T i j
    ∃ y, ExecWithin w optQueryRegime2Code x y 390 ∧
      y.regs OptQReg.outStart = ap.start ∧
      y.regs OptQReg.outStep = ap.step ∧
      y.regs OptQReg.outCount = ap.count ∧
      y.mem = x.mem := by
  set n := T.length
  set dsFwd := x.mem (dsBase + 1)
  set dsRev := x.mem (dsBase + 2)
  set pTrunc := if 2 * minPeriod T ≤ n then minPeriod T else n
  have hn_pos : 1 ≤ n := by omega
  have hf0 : Fits w 0 := hf_ds3.of_le (by omega)
  have hf1 : Fits w 1 := hf_ds3.of_le (by omega)
  have hf2 : Fits w 2 := hf_ds3.of_le (by omega)
  have hf8 : Fits w 8 := hfitF.fit_ds.of_le (by omega)
  have hm0 : x.mem dsFwd = n := by simpa only [Nat.add_zero] using hrepF.1.2.2.2.2.1
  have hm8 : x.mem (dsFwd + 8) = pTrunc := hrepF.2
  -- Phase 1: load `dsFwd`, `dsRev`, `n`, `pTrunc`, initialize `rZFwd = rZRev = 0`.
  have hp1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      OptQReg.c0 ← #1; OptQReg.c1 ← OptQReg.rDs + OptQReg.c0; OptQReg.rDsFwd ← *OptQReg.c1;
      OptQReg.c0 ← #2; OptQReg.c1 ← OptQReg.rDs + OptQReg.c0; OptQReg.rDsRev ← *OptQReg.c1;
      OptQReg.rN ← *OptQReg.rDsFwd;
      OptQReg.c0 ← #8; OptQReg.c1 ← OptQReg.rDsFwd + OptQReg.c0; OptQReg.rP ← *OptQReg.c1;
      OptQReg.rZFwd ← #0; OptQReg.rZRev ← #0 ]) x x₁ 12 ∧
      x₁.regs OptQReg.rI = i ∧ x₁.regs OptQReg.rJ = j ∧
      x₁.regs OptQReg.rDsFwd = dsFwd ∧ x₁.regs OptQReg.rDsRev = dsRev ∧
      x₁.regs OptQReg.rN = n ∧ x₁.regs OptQReg.rP = pTrunc ∧
      x₁.regs OptQReg.rZFwd = 0 ∧ x₁.regs OptQReg.rZRev = 0 ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, show x.mem (dsBase + 1) = dsFwd from rfl, hm0, hm8, hf0, hf1, hf2, hf8,
      hf_ds3.of_le (by omega : dsBase + 1 ≤ _), hf_ds3.of_le (by omega : dsBase + 2 ≤ _),
      hfitF.fit_ds.of_le (by omega : dsFwd + 8 ≤ _)]
    exact ⟨by wram_simp [hI], by wram_simp [hJ], by wram_simp, by wram_simp [dsRev],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₁, he1, h1_i, h1_j, h1_f, h1_r, h1_n, h1_p, h1_zf, h1_zr, h1_mem⟩ := hp1
  -- Phase 2: conditional Z-queries for `L = i - j + 1`.
  set zFwdVal := if j ≤ i ∧ i - j + 1 < n then List.lcpLen T (T.drop (i - j + 1)) else 0
  set zRevVal :=
    if j ≤ i ∧ i - j + 1 < n then List.lcpLen T.reverse (T.reverse.drop (i - j + 1)) else 0
  have hp2 : ∃ x₂, ExecWithin w
      (.branch (.lt OptQReg.rI OptQReg.rJ)
        (ram[ OptQReg.c0 ← #0 ])
        (.seq (ram[ OptQReg.c0 ← #1; OptQReg.c1 ← OptQReg.rI - OptQReg.rJ;
                    OptQReg.c1 ← OptQReg.c1 + OptQReg.c0 ])
          (.branch (.lt OptQReg.c1 OptQReg.rN)
            (.seq (ram[ OptQReg.c0 ← OptQReg.rDsFwd ])
              (.seq (queryPackedZCode.rename (optQSubMap (by decide)))
                (.seq (ram[ OptQReg.rZFwd ← OptQReg.c2; OptQReg.c0 ← OptQReg.rDsRev ])
                  (.seq (queryPackedZCode.rename (optQSubMap (by decide)))
                    (ram[ OptQReg.rZRev ← OptQReg.c2 ])))))
            (ram[ OptQReg.c0 ← #0 ])))) x₁ x₂ 315 ∧
      x₂.regs OptQReg.rI = i ∧ x₂.regs OptQReg.rJ = j ∧
      x₂.regs OptQReg.rN = n ∧ x₂.regs OptQReg.rP = pTrunc ∧
      x₂.regs OptQReg.rZFwd = zFwdVal ∧ x₂.regs OptQReg.rZRev = zRevVal ∧ x₂.mem = x.mem := by
    clear he1
    by_cases hij : i < j
    · have hc1 : (Cond.lt OptQReg.rI OptQReg.rJ).Holds x₁ := by
        simp only [Cond.holds_lt, h1_i, h1_j]; exact hij
      have hnoop : ExecWithin (B := .standard) w (ram[ OptQReg.c0 ← #0 ]) x₁
          (x₁.set OptQReg.c0 0) 1 := (Exec.const hf0).within
      have hzf0 : zFwdVal = 0 := by
        simp only [zFwdVal, show ¬ (j ≤ i ∧ i - j + 1 < n) by omega, ↓reduceIte]
      have hzr0 : zRevVal = 0 := by
        simp only [zRevVal, show ¬ (j ≤ i ∧ i - j + 1 < n) by omega, ↓reduceIte]
      refine ⟨x₁.set OptQReg.c0 0, (ExecWithin.branch_pos hc1 hnoop).mono (by omega),
        by simp +decide [h1_i], by simp +decide [h1_j], by simp +decide [h1_n],
        by simp +decide [h1_p], by simp +decide [h1_zf, hzf0], by simp +decide [h1_zr, hzr0],
        by simp [h1_mem]⟩
    · have hnc1 : ¬ (Cond.lt OptQReg.rI OptQReg.rJ).Holds x₁ := by
        simp only [Cond.holds_lt, h1_i, h1_j]; exact hij
      set L := i - j + 1
      have hL1 : 1 ≤ L := by omega
      have hsL : ∃ xa, ExecWithin (B := .standard) w (ram[
          OptQReg.c0 ← #1; OptQReg.c1 ← OptQReg.rI - OptQReg.rJ;
          OptQReg.c1 ← OptQReg.c1 + OptQReg.c0 ]) x₁ xa 3 ∧
          xa.regs OptQReg.rI = i ∧ xa.regs OptQReg.rJ = j ∧
          xa.regs OptQReg.rDsFwd = dsFwd ∧ xa.regs OptQReg.rDsRev = dsRev ∧
          xa.regs OptQReg.rN = n ∧ xa.regs OptQReg.rP = pTrunc ∧
          xa.regs OptQReg.rZFwd = 0 ∧ xa.regs OptQReg.rZRev = 0 ∧
          xa.regs OptQReg.c1 = L ∧ xa.mem = x.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [h1_i, h1_j, hf1, hf_2n.of_le (by omega : i - j ≤ _),
          hf_2n.of_le (by omega : i - j + 1 ≤ _)]
        exact ⟨by wram_simp [h1_i], by wram_simp [h1_j], by wram_simp [h1_f], by wram_simp [h1_r],
          by wram_simp [h1_n], by wram_simp [h1_p], by wram_simp [h1_zf], by wram_simp [h1_zr],
          by wram_simp [L], h1_mem⟩
      obtain ⟨xa, heL, ha_i, ha_j, ha_f, ha_r, ha_n, ha_p, ha_zf, ha_zr, ha_c1, ha_mem⟩ := hsL
      by_cases hLn : L < n
      · have hc2 : (Cond.lt OptQReg.c1 OptQReg.rN).Holds xa := by
          simp only [Cond.holds_lt, ha_c1, ha_n]; exact hLn
        have hcp1 : ExecWithin (B := .standard) w (ram[ OptQReg.c0 ← OptQReg.rDsFwd ]) xa
            (xa.set OptQReg.c0 dsFwd) 1 := by
          simpa only [ha_f] using (Exec.copy (B := .standard) (w := w) (x := xa)
            (d := OptQReg.c0) (s := OptQReg.rDsFwd)).within
        set xb := xa.set OptQReg.c0 dsFwd
        have hb_mem : xb.mem = x.mem := ha_mem
        obtain ⟨xc, heQF, ⟨_, hc_L, hc_out, hc_mem⟩, hc_rfr⟩ :=
          ExecWithin.rename_post (optQSubMap_inj (by decide))
            (queryPackedZCode_exec (L := L) (xb.comap (optQSubMap (by decide))) hL1 hLn
              (by rw [Data.comap_mem, hb_mem]; exact hrepF)
              (by rw [Data.comap_mem, hb_mem]; exact hfitF)
              (by change xb.regs OptQReg.c0 = dsFwd; simp +decide [xb])
              (by change xb.regs OptQReg.c1 = L; simp +decide [xb, ha_c1]))
        change xc.regs OptQReg.c1 = L at hc_L
        change xc.regs OptQReg.c2 = List.lcpLen T (T.drop L) at hc_out
        have hc_low : ∀ r : Fin 36, r.val < 12 → xc.regs r = xa.regs r := fun r hr ↦
          (hc_rfr r (optQSubMap_ne_low (by decide) r hr)).trans (by
            rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)])
        have hc_mem' : xc.mem = x.mem := hc_mem.trans hb_mem
        have hcp2 : ∃ xd, ExecWithin (B := .standard) w (ram[
            OptQReg.rZFwd ← OptQReg.c2; OptQReg.c0 ← OptQReg.rDsRev ]) xc xd 2 ∧
            xd.regs OptQReg.rI = i ∧ xd.regs OptQReg.rJ = j ∧
            xd.regs OptQReg.rN = n ∧ xd.regs OptQReg.rP = pTrunc ∧
            xd.regs OptQReg.rZFwd = List.lcpLen T (T.drop L) ∧
            xd.regs OptQReg.c0 = dsRev ∧ xd.regs OptQReg.c1 = L ∧ xd.mem = x.mem := by
          clear heL hcp1 heQF hc_rfr
          have hc_r := (hc_low _ (by decide)).trans ha_r
          refine WP.exists_execWithin ?_
          wram_exec [hc_out, hc_r]
          exact ⟨by wram_simp [(hc_low _ (by decide)).trans ha_i],
            by wram_simp [(hc_low _ (by decide)).trans ha_j],
            by wram_simp [(hc_low _ (by decide)).trans ha_n],
            by wram_simp [(hc_low _ (by decide)).trans ha_p],
            by wram_simp, by wram_simp, by wram_simp [hc_L], hc_mem'⟩
        obtain ⟨xd, hed, hd_i, hd_j, hd_n, hd_p, hd_zf, hd_c0, hd_c1, hd_mem⟩ := hcp2
        have hrev_len : T.reverse.length = n := List.length_reverse
        obtain ⟨xe, heQR, ⟨_, _, he_out, he_mem⟩, he_rfr⟩ :=
          ExecWithin.rename_post (optQSubMap_inj (by decide))
            (queryPackedZCode_exec (L := L) (xd.comap (optQSubMap (by decide))) hL1
              (by rw [hrev_len]; exact hLn)
              (by rw [Data.comap_mem, hd_mem]; exact hrepR)
              (by rw [Data.comap_mem, hd_mem]; exact hfitR)
              (by change xd.regs OptQReg.c0 = dsRev; exact hd_c0)
              (by change xd.regs OptQReg.c1 = L; exact hd_c1))
        change xe.regs OptQReg.c2 = List.lcpLen T.reverse (T.reverse.drop L) at he_out
        have he_low : ∀ r : Fin 36, r.val < 12 → xe.regs r = xd.regs r := fun r hr ↦
          he_rfr r (optQSubMap_ne_low (by decide) r hr)
        have hcp3 : ExecWithin (B := .standard) w (ram[ OptQReg.rZRev ← OptQReg.c2 ]) xe
            (xe.set OptQReg.rZRev (List.lcpLen T.reverse (T.reverse.drop L))) 1 := by
          simpa only [he_out] using (Exec.copy (B := .standard) (w := w) (x := xe)
            (d := OptQReg.rZRev) (s := OptQReg.c2)).within
        have hcond : j ≤ i ∧ i - j + 1 < n := ⟨by omega, hLn⟩
        have hzf_eq : zFwdVal = List.lcpLen T (T.drop L) := by
          simp only [zFwdVal, hcond, and_self, ↓reduceIte, L]
        have hzr_eq : zRevVal = List.lcpLen T.reverse (T.reverse.drop L) := by
          simp only [zRevVal, hcond, and_self, ↓reduceIte, L]
        refine ⟨xe.set OptQReg.rZRev (List.lcpLen T.reverse (T.reverse.drop L)),
          (ExecWithin.branch_neg hnc1 (heL.seq (ExecWithin.branch_pos hc2
            (hcp1.seq (heQF.seq (hed.seq (heQR.seq hcp3))))))).mono (by omega),
          by simp +decide [(he_low _ (by decide)).trans hd_i],
          by simp +decide [(he_low _ (by decide)).trans hd_j],
          by simp +decide [(he_low _ (by decide)).trans hd_n],
          by simp +decide [(he_low _ (by decide)).trans hd_p],
          by simp +decide [(he_low _ (by decide)).trans hd_zf, hzf_eq],
          by simp +decide [hzr_eq], he_mem.trans hd_mem⟩
      · have hnc2 : ¬ (Cond.lt OptQReg.c1 OptQReg.rN).Holds xa := by
          simp only [Cond.holds_lt, ha_c1, ha_n]; exact hLn
        have hnoop : ExecWithin (B := .standard) w (ram[ OptQReg.c0 ← #0 ]) xa
            (xa.set OptQReg.c0 0) 1 := (Exec.const hf0).within
        have hzf0 : zFwdVal = 0 := by
          simp only [zFwdVal, show ¬ (j ≤ i ∧ i - j + 1 < n) by omega, ↓reduceIte]
        have hzr0 : zRevVal = 0 := by
          simp only [zRevVal, show ¬ (j ≤ i ∧ i - j + 1 < n) by omega, ↓reduceIte]
        refine ⟨xa.set OptQReg.c0 0,
          (ExecWithin.branch_neg hnc1 (heL.seq (ExecWithin.branch_neg hnc2 hnoop))).mono (by omega),
          by simp +decide [ha_i], by simp +decide [ha_j], by simp +decide [ha_n],
          by simp +decide [ha_p], by simp +decide [ha_zf, hzf0], by simp +decide [ha_zr, hzr0],
          by simp [ha_mem]⟩
  obtain ⟨x₂, he2, h2_i, h2_j, h2_n, h2_p, h2_zf, h2_zr, h2_mem⟩ := hp2
  -- Phase 3: marshal inputs and call `prefSufFromValuesCode`.
  have hp3a : ∃ x₃, ExecWithin (B := .standard) w (ram[
      OptQReg.c0 ← OptQReg.rN; OptQReg.c1 ← OptQReg.rP;
      OptQReg.c2 ← OptQReg.rZFwd; OptQReg.c3 ← OptQReg.rZRev;
      OptQReg.c4 ← OptQReg.rI; OptQReg.c5 ← OptQReg.rJ ]) x₂ x₃ 6 ∧
      x₃.regs OptQReg.c0 = n ∧ x₃.regs OptQReg.c1 = pTrunc ∧
      x₃.regs OptQReg.c2 = zFwdVal ∧ x₃.regs OptQReg.c3 = zRevVal ∧
      x₃.regs OptQReg.c4 = i ∧ x₃.regs OptQReg.c5 = j ∧ x₃.mem = x.mem := by
    clear he1 he2
    refine WP.exists_execWithin ?_
    wram_exec [h2_n, h2_p, h2_zf, h2_zr, h2_i, h2_j]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      h2_mem⟩
  obtain ⟨x₃, he3a, h3_c0, h3_c1, h3_c2, h3_c3, h3_c4, h3_c5, h3_mem⟩ := hp3a
  have hpTrunc_le : pTrunc ≤ n := by dsimp only [pTrunc]; split_ifs <;> omega
  obtain ⟨x₄, he3b, ⟨h4_st, h4_sp, h4_ct, h4_mem, _⟩, _⟩ :=
    ExecWithin.rename_post (optQSubMap_inj (by decide))
      (prefSufFromValuesCode_exec (x₃.comap (optQSubMap (by decide)))
        (by change Fits w (2 * x₃.regs OptQReg.c0 + 2); rw [h3_c0]; exact hf_2n)
        (by change Fits w (2 * x₃.regs OptQReg.c1 + 2); rw [h3_c1]
            exact hf_2n.of_le (by omega))
        (by change Fits w (x₃.regs OptQReg.c4 + 2); rw [h3_c4]
            exact hf_2n.of_le (by omega)))
  change x₄.regs OptQReg.c6 = (prefSufCompactFromValues (x₃.regs OptQReg.c0)
    (x₃.regs OptQReg.c1) (x₃.regs OptQReg.c2) (x₃.regs OptQReg.c3)
    (x₃.regs OptQReg.c4) (x₃.regs OptQReg.c5)).start at h4_st
  change x₄.regs OptQReg.c7 = (prefSufCompactFromValues (x₃.regs OptQReg.c0)
    (x₃.regs OptQReg.c1) (x₃.regs OptQReg.c2) (x₃.regs OptQReg.c3)
    (x₃.regs OptQReg.c4) (x₃.regs OptQReg.c5)).step at h4_sp
  change x₄.regs OptQReg.c8 = (prefSufCompactFromValues (x₃.regs OptQReg.c0)
    (x₃.regs OptQReg.c1) (x₃.regs OptQReg.c2) (x₃.regs OptQReg.c3)
    (x₃.regs OptQReg.c4) (x₃.regs OptQReg.c5)).count at h4_ct
  change x₄.mem = x₃.mem at h4_mem
  rw [h3_c0, h3_c1, h3_c2, h3_c3, h3_c4, h3_c5] at h4_st h4_sp h4_ct
  have hap_eq : prefSufCompactFromValues n pTrunc zFwdVal zRevVal i j = prefSufCompact T i j := by
    rw [prefSufCompactFromValues_truncPeriod_len n (minPeriod T) zFwdVal zRevVal i j hn_pos]
    exact prefSufCompact_eq_fromValues_guarded T hi hj
  rw [hap_eq] at h4_st h4_sp h4_ct
  have hp3c : ∃ y, ExecWithin (B := .standard) w (ram[
      OptQReg.outStart ← OptQReg.c6; OptQReg.outStep ← OptQReg.c7;
      OptQReg.outCount ← OptQReg.c8 ]) x₄ y 3 ∧
      y.regs OptQReg.outStart = (prefSufCompact T i j).start ∧
      y.regs OptQReg.outStep = (prefSufCompact T i j).step ∧
      y.regs OptQReg.outCount = (prefSufCompact T i j).count ∧ y.mem = x.mem := by
    clear he1 he2 he3a he3b
    refine WP.exists_execWithin ?_
    wram_exec [h4_st, h4_sp, h4_ct]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, h4_mem.trans h3_mem⟩
  obtain ⟨y, he3c, hy_st, hy_sp, hy_ct, hy_mem⟩ := hp3c
  exact ⟨y, (he1.seq (he2.seq (he3a.seq (he3b.seq he3c)))).mono (by omega),
    hy_st, hy_sp, hy_ct, hy_mem⟩

/-- `optimalPrefSufQueryCode` answers `PrefSuf(i, j)` for any `i, j ∈ [0, |T|)` in at most `400`
Word-RAM instructions without modifying memory, writing `(prefSufCompact T i j).{start, step,
count}` into `(OptQReg.outStart, OptQReg.outStep, OptQReg.outCount)`. -/
theorem optimalPrefSufQueryCode_exec {w dsBase σ i j : ℕ} {T : List ℕ} (x : Data 36)
    (hrep : OptimalPrefSufRep w dsBase σ T x.mem)
    (hDs : x.regs OptQReg.rDs = dsBase) (hI : x.regs OptQReg.rI = i) (hJ : x.regs OptQReg.rJ = j)
    (hi : i < T.length) (hj : j < T.length) :
    let ap := prefSufCompact T i j
    ∃ y, ExecWithin w optimalPrefSufQueryCode x y 400 ∧
      y.regs OptQReg.outStart = ap.start ∧
      y.regs OptQReg.outStep = ap.step ∧
      y.regs OptQReg.outCount = ap.count ∧
      y.mem = x.mem := by
  intro ap
  by_cases hlt : tauParam T.length σ < 3
  · obtain ⟨_, _, htag, hlin, hf_ds⟩ := hrep.elim_regime1 hlt
    have hf0 : Fits w 0 := hf_ds.of_le (by omega)
    have hf1 : Fits w 1 := hf_ds.of_le (by omega)
    have hp1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
        OptQReg.c0 ← *OptQReg.rDs; OptQReg.c1 ← #0 ]) x x₁ 2 ∧
        x₁.regs OptQReg.rDs = dsBase ∧ x₁.regs OptQReg.rI = i ∧ x₁.regs OptQReg.rJ = j ∧
        x₁.regs OptQReg.c0 = 0 ∧ x₁.regs OptQReg.c1 = 0 ∧ x₁.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hDs, htag, hf0]
      exact ⟨by wram_simp [hDs], by wram_simp [hI], by wram_simp [hJ], by wram_simp, by wram_simp,
        rfl⟩
    obtain ⟨x₁, he1, h1_ds, h1_i, h1_j, h1_c0, h1_c1, h1_mem⟩ := hp1
    have hc : (Cond.eq OptQReg.c0 OptQReg.c1).Holds x₁ := by
      simp only [Cond.holds_eq, h1_c0, h1_c1]
    have hp2 : ∃ x₂, ExecWithin (B := .standard) w (ram[
        OptQReg.c0 ← OptQReg.rI; OptQReg.c1 ← OptQReg.rJ;
        OptQReg.c3 ← #1; OptQReg.c2 ← OptQReg.rDs + OptQReg.c3 ]) x₁ x₂ 4 ∧
        x₂.regs OptQReg.c0 = i ∧ x₂.regs OptQReg.c1 = j ∧
        x₂.regs OptQReg.c2 = dsBase + 1 ∧ x₂.mem = x.mem := by
      clear he1
      refine WP.exists_execWithin ?_
      wram_exec [h1_i, h1_j, h1_ds, hf1, hf_ds.of_le (by omega : dsBase + 1 ≤ _)]
      exact ⟨by wram_simp, by wram_simp, by wram_simp, h1_mem⟩
    obtain ⟨x₂, he2, h2_c0, h2_c1, h2_c2, h2_mem⟩ := hp2
    obtain ⟨x₃, he3, ⟨h3_st, h3_sp, h3_ct, h3_mem, _, _, _⟩, _⟩ :=
      ExecWithin.rename_post (optQSubMap_inj (by decide))
        (linearPrefSufQueryCode_exec T (dsBase + 1) i j (x₂.comap (optQSubMap (by decide)))
          (by rw [Data.comap_mem, h2_mem]; exact hlin)
          (by change x₂.regs OptQReg.c2 = dsBase + 1; exact h2_c2)
          (by change x₂.regs OptQReg.c0 = i; exact h2_c0)
          (by change x₂.regs OptQReg.c1 = j; exact h2_c1)
          hi hj (hf_ds.of_le (by omega)))
    change x₃.regs OptQReg.c3 = ap.start at h3_st
    change x₃.regs OptQReg.c4 = ap.step at h3_sp
    change x₃.regs OptQReg.c5 = ap.count at h3_ct
    change x₃.mem = x₂.mem at h3_mem
    have hp4 : ∃ y, ExecWithin (B := .standard) w (ram[
        OptQReg.outStart ← OptQReg.c3; OptQReg.outStep ← OptQReg.c4;
        OptQReg.outCount ← OptQReg.c5 ]) x₃ y 3 ∧
        y.regs OptQReg.outStart = ap.start ∧ y.regs OptQReg.outStep = ap.step ∧
        y.regs OptQReg.outCount = ap.count ∧ y.mem = x.mem := by
      clear he1 he2 he3
      refine WP.exists_execWithin ?_
      wram_exec [h3_st, h3_sp, h3_ct]
      exact ⟨by wram_simp, by wram_simp, by wram_simp, h3_mem.trans h2_mem⟩
    obtain ⟨y, he4, hy_st, hy_sp, hy_ct, hy_mem⟩ := hp4
    exact ⟨y, (he1.seq (ExecWithin.branch_pos hc (he2.seq (he3.seq he4)))).mono (by omega),
      hy_st, hy_sp, hy_ct, hy_mem⟩
  · obtain ⟨_, _, htag, hrepF, hfitF, hrepR, hfitR, hf_ds3, hf_2n⟩ :=
      hrep.elim_regime2 (Nat.le_of_not_lt hlt)
    have hf0 : Fits w 0 := hf_ds3.of_le (by omega)
    have hp1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
        OptQReg.c0 ← *OptQReg.rDs; OptQReg.c1 ← #0 ]) x x₁ 2 ∧
        x₁.regs OptQReg.rDs = dsBase ∧ x₁.regs OptQReg.rI = i ∧ x₁.regs OptQReg.rJ = j ∧
        x₁.regs OptQReg.c0 = 1 ∧ x₁.regs OptQReg.c1 = 0 ∧ x₁.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hDs, htag, hf0]
      exact ⟨by wram_simp [hDs], by wram_simp [hI], by wram_simp [hJ], by wram_simp, by wram_simp,
        rfl⟩
    obtain ⟨x₁, he1, h1_ds, h1_i, h1_j, h1_c0, h1_c1, h1_mem⟩ := hp1
    have hnc : ¬ (Cond.eq OptQReg.c0 OptQReg.c1).Holds x₁ := by
      simp only [Cond.holds_eq, h1_c0, h1_c1]; omega
    obtain ⟨y, he2, hy_st, hy_sp, hy_ct, hy_mem⟩ :=
      optQueryRegime2Code_exec x₁ h1_ds h1_i h1_j hi hj
        (h1_mem.symm ▸ hrepF) (h1_mem.symm ▸ hfitF)
        (h1_mem.symm ▸ hrepR) (h1_mem.symm ▸ hfitR) hf_ds3 hf_2n
    exact ⟨y, (he1.seq (ExecWithin.branch_neg hnc he2)).mono (by omega),
      hy_st, hy_sp, hy_ct, hy_mem.trans h1_mem⟩

/-! ## Theorem 1 (`\label{the:main}`, `main.tex:55-58`) -/

/-- **Theorem 1** (`\label{the:main}`, `main.tex:55-58`):
There exist universal Word-RAM constants `C_time`, `C_space`, `C_query` such that for any string
`T` of length `n ≥ 2` over an integer alphabet `[0, σ)` (`σ ≥ 2`) given in `K`-packed form
(`K * ⌈log₂ σ⌉ ≤ w`, and `tauParam n σ ≤ K` whenever `tauParam n σ ≥ 3`):
* `optimalPrefSufBuildCode` runs in `≤ C_time * (n / log_σ n)` Word-RAM instructions using
  `optimalPrefSufSpace n σ ≤ C_space * (n / log_σ n)` words at `[dsBase, dsBase + space)`;
* `optimalPrefSufQueryCode` answers every query `PrefSuf(i, j)` (`i, j ∈ [0, n)`) in at most
  `C_query` Word-RAM instructions without modifying memory, outputting a 3-word `CompactAP`
  `(start, step, count)` (`step > 0`) encoding the exact set of all occurrences of `T` in
  `T[0..i] T[j..n-1]`. -/
theorem theorem_main :
    ∃ (C_time C_space C_query : ℕ),
      ∀ {w σ K src dsBase : ℕ} {T : List ℕ} (x : Data 70),
        2 ≤ T.length → 2 ≤ σ → (∀ c ∈ T, c < σ) →
        1 ≤ K → K * charBits σ ≤ w →
        (3 ≤ tauParam T.length σ → tauParam T.length σ ≤ K) →
        x.regs OptBuildReg.rSrc = src →
        x.regs OptBuildReg.rN = T.length →
        x.regs OptBuildReg.rSig = σ →
        x.regs OptBuildReg.rK = K →
        x.regs OptBuildReg.rDs = dsBase →
        Block.HoldsList src (packString (charBits σ) K T) x.mem →
        Fits w (2 * T.length + K + 2) →
        Fits w σ →
        Fits w (src + (T.length + K - 1) / K) →
        Fits w (dsBase + optimalPrefSufSpace T.length σ) →
        (src + (T.length + K - 1) / K ≤ dsBase ∨
          dsBase + optimalPrefSufSpace T.length σ ≤ src) →
        (optimalPrefSufSpace T.length σ : ℝ) ≤
          (C_space : ℝ) * ((T.length : ℝ) / Real.logb (σ : ℝ) (T.length : ℝ)) ∧
        ∃ (y : Data 70) (tBuild : ℕ),
          ExecWithin w optimalPrefSufBuildCode x y tBuild ∧
          (tBuild : ℝ) ≤
            (C_time : ℝ) * ((T.length : ℝ) / Real.logb (σ : ℝ) (T.length : ℝ)) ∧
          (∀ a, a < dsBase ∨ dsBase + optimalPrefSufSpace T.length σ ≤ a → y.mem a = x.mem a) ∧
          ∀ (i j : ℕ) (q : Data 36),
            i < T.length → j < T.length →
            q.mem = y.mem →
            q.regs OptQReg.rDs = dsBase →
            q.regs OptQReg.rI = i →
            q.regs OptQReg.rJ = j →
            ∃ r : Data 36,
              ExecWithin w optimalPrefSufQueryCode q r C_query ∧
              r.mem = q.mem ∧
              let ap : CompactAP :=
                ⟨r.regs OptQReg.outStart, r.regs OptQReg.outStep, r.regs OptQReg.outCount⟩
              0 < ap.step ∧
              ∀ pos, IsOccurrence T (prefSufString T i j) pos ↔ ap.Mem pos := by
  refine ⟨500000, 2000, 400, ?_⟩
  intro w σ K src dsBase T x hn hσ hT hK hKb hτK hSrc hN hSig hK_r hDs hSrcMem hf_n hf_σ
    hf_src hf_ds hdisj
  refine ⟨by exact_mod_cast optimalPrefSufSpace_le hn hσ, ?_⟩
  obtain ⟨y, tBuild, heBuild, htBuild, hyRep, hyFrame⟩ :=
    optimalPrefSufBuildCode_exec x hn hσ hT hK hKb hτK hSrc hN hSig hK_r hDs hSrcMem
      hf_src hf_ds hf_n hf_σ hdisj
  refine ⟨y, tBuild, heBuild, by exact_mod_cast htBuild, hyFrame, ?_⟩
  intro i j q hi hj hqmem hqds hqi hqj
  obtain ⟨r, heQ, hr_st, hr_sp, hr_ct, hr_mem⟩ :=
    optimalPrefSufQueryCode_exec q (hqmem.symm ▸ hyRep) hqds hqi hqj hi hj
  refine ⟨r, heQ, hr_mem, ?_, ?_⟩
  · dsimp only
    rw [hr_sp]
    exact prefSufCompact_step_pos T i j
  · intro pos
    have hap : (⟨r.regs OptQReg.outStart, r.regs OptQReg.outStep, r.regs OptQReg.outCount⟩ :
        CompactAP) = prefSufCompact T i j := by
      cases h : prefSufCompact T i j
      simp only [hr_st, hr_sp, hr_ct, h]
    rw [hap]
    exact mem_prefSufCompact_iff T hi hj pos

/-! ## Unconditional Non-Vacuity Witnesses (Regime 1 & Regime 2) -/

/-- Unconditional Regime 1 non-vacuity witness for `theorem_main`: the Figure 1 binary string
`T = aabaabaabaaba` (`n = 13`, `σ = 2`, `K = 4`, `w = 16`, `tauParam 13 2 = 0 < 3`) satisfies
every hypothesis of `theorem_main`. -/
theorem theorem_main_nonvacuous_regime1 :
    let T : List ℕ := [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0]
    let σ : ℕ := 2
    let K : ℕ := 4
    let w : ℕ := 16
    let src : ℕ := 0
    let dsBase : ℕ := 20
    let mem : ℕ → ℕ := fun a ↦ (packString (charBits σ) K T).getD a 0
    let regs : Fin 70 → ℕ := fun r ↦
      if r = OptBuildReg.rSrc then src
      else if r = OptBuildReg.rN then T.length
      else if r = OptBuildReg.rSig then σ
      else if r = OptBuildReg.rK then K
      else if r = OptBuildReg.rDs then dsBase
      else 0
    let x : Data 70 := ⟨regs, mem⟩
    tauParam T.length σ < 3 ∧
    2 ≤ T.length ∧ 2 ≤ σ ∧ (∀ c ∈ T, c < σ) ∧
    1 ≤ K ∧ K * charBits σ ≤ w ∧
    (3 ≤ tauParam T.length σ → tauParam T.length σ ≤ K) ∧
    x.regs OptBuildReg.rSrc = src ∧
    x.regs OptBuildReg.rN = T.length ∧
    x.regs OptBuildReg.rSig = σ ∧
    x.regs OptBuildReg.rK = K ∧
    x.regs OptBuildReg.rDs = dsBase ∧
    Block.HoldsList src (packString (charBits σ) K T) x.mem ∧
    Fits w (2 * T.length + K + 2) ∧
    Fits w σ ∧
    Fits w (src + (T.length + K - 1) / K) ∧
    Fits w (dsBase + optimalPrefSufSpace T.length σ) ∧
    (src + (T.length + K - 1) / K ≤ dsBase ∨
      dsBase + optimalPrefSufSpace T.length σ ≤ src) := by
  intro T σ K w src dsBase mem regs x
  have hb : charBits σ = 1 := by decide
  have hlog : Nat.log 2 T.length = 3 := by decide
  have htau : tauParam T.length σ = 0 := by
    change Nat.log 2 T.length / (8 * charBits σ) = 0; rw [hb, hlog]
  have hsp : optimalPrefSufSpace T.length σ = 55 := by
    rw [optimalPrefSufSpace_of_lt (by omega)]; decide
  refine ⟨by omega, by decide, by decide, by decide, by decide, by rw [hb]; decide,
    fun h ↦ by omega, by decide, by decide, by decide, by decide, by decide,
    ?_, by change 2 * 13 + 4 + 2 < 2 ^ 16; decide, by change 2 < 2 ^ 16; decide,
    by change 0 + (13 + 4 - 1) / 4 < 2 ^ 16; decide,
    by change dsBase + optimalPrefSufSpace T.length σ < 2 ^ 16; rw [hsp]; decide,
    Or.inl (by decide)⟩
  intro ⟨k, hk⟩
  change x.mem (src + k) = (packString (charBits σ) K T)[k]'hk
  simp only [x, mem, src, Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.getD_some]

/-- Unconditional Regime 2 non-vacuity witness for `theorem_main`: the alternating binary string
`T` of length `n = 2 ^ 24` (`σ = 2`, `K = 8`, `w = 32`, `tauParam (2 ^ 24) 2 = 3 ≥ 3`) satisfies
every hypothesis of `theorem_main` in the packed Four-Russians regime. -/
theorem theorem_main_nonvacuous_regime2 :
    let T : List ℕ := List.ofFn (fun i : Fin (2 ^ 24) ↦ i.val % 2)
    let σ : ℕ := 2
    let K : ℕ := 8
    let w : ℕ := 32
    let src : ℕ := 0
    let dsBase : ℕ := 2 ^ 22
    let mem : ℕ → ℕ := fun a ↦ (packString (charBits σ) K T).getD a 0
    let regs : Fin 70 → ℕ := fun r ↦
      if r = OptBuildReg.rSrc then src
      else if r = OptBuildReg.rN then T.length
      else if r = OptBuildReg.rSig then σ
      else if r = OptBuildReg.rK then K
      else if r = OptBuildReg.rDs then dsBase
      else 0
    let x : Data 70 := ⟨regs, mem⟩
    3 ≤ tauParam T.length σ ∧
    2 ≤ T.length ∧ 2 ≤ σ ∧ (∀ c ∈ T, c < σ) ∧
    1 ≤ K ∧ K * charBits σ ≤ w ∧
    (3 ≤ tauParam T.length σ → tauParam T.length σ ≤ K) ∧
    x.regs OptBuildReg.rSrc = src ∧
    x.regs OptBuildReg.rN = T.length ∧
    x.regs OptBuildReg.rSig = σ ∧
    x.regs OptBuildReg.rK = K ∧
    x.regs OptBuildReg.rDs = dsBase ∧
    Block.HoldsList src (packString (charBits σ) K T) x.mem ∧
    Fits w (2 * T.length + K + 2) ∧
    Fits w σ ∧
    Fits w (src + (T.length + K - 1) / K) ∧
    Fits w (dsBase + optimalPrefSufSpace T.length σ) ∧
    (src + (T.length + K - 1) / K ≤ dsBase ∨
      dsBase + optimalPrefSufSpace T.length σ ≤ src) := by
  intro T σ K w src dsBase mem regs x
  have hlen : T.length = 2 ^ 24 := List.length_ofFn
  have hb : charBits σ = 1 := by decide
  have hlog : Nat.log 2 T.length = 24 := by
    rw [hlen]; exact Nat.log_pow (by decide : 1 < 2) 24
  have htau : tauParam T.length σ = 3 := by
    change Nat.log 2 T.length / (8 * charBits σ) = 3; rw [hb, hlog]
  have hsp : optimalPrefSufSpace T.length σ < 2 ^ 27 := by
    rw [optimalPrefSufSpace_of_ge (by omega)]
    rw [htau, hb, hlen]
    decide
  refine ⟨by omega, by rw [hlen]; decide, by decide, ?_, by decide, by rw [hb]; decide,
    fun _ ↦ by omega, by simp +decide [x, regs], by simp +decide [x, regs],
    by simp +decide [x, regs], by simp +decide [x, regs], by simp +decide [x, regs],
    ?_, by change 2 * T.length + K + 2 < 2 ^ 32; rw [hlen]; decide,
    by change 2 < 2 ^ 32; decide,
    by change src + (T.length + K - 1) / K < 2 ^ 32; rw [hlen]; decide,
    by change dsBase + optimalPrefSufSpace T.length σ < 2 ^ 32; dsimp only [dsBase]; omega,
    Or.inl (by rw [hlen]; decide)⟩
  · intro c hc
    rw [List.mem_ofFn] at hc
    obtain ⟨i, rfl⟩ := hc
    exact Nat.mod_lt i.val (by decide)
  · intro ⟨k, hk⟩
    change x.mem (src + k) = (packString (charBits σ) K T)[k]'hk
    simp only [x, mem, src, Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]

end Papers.arxiv_2411_03784
