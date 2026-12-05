module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Natal, Oleksiy Al-saadi, "Fast
   Simulation of Cellular Automata by Self-Composition", arXiv:2409.07065,
   https://arxiv.org/abs/2409.07065, DOI: https://doi.org/10.25088/ComplexSystems.34.3.259.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Time
public import Papers.arxiv_2409_07065.Asymptotics
public import Papers.arxiv_2409_07065.Defs
public import Papers.arxiv_2409_07065.FastSimCore
public import Papers.arxiv_2409_07065.SelfComposition

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Simulation of Cellular Automata — Theorem 8 (`thr:faster`) and Corollary 9 (`cor:memUsage`)

This module proves `FastSim.execBounded` and derives the paper's main results:
- **Theorem 8 (`theorem_faster`)**: `FastSim.code` computes `X_nᴴ` in `O(n² / log n)` Word RAM
  instructions at logarithmic word width `w = O(log n)`.
- **Corollary 9 (`corollary_memUsage`)** & **`theorem_faster_and_memUsage`**: simultaneous
  `O(n² / log n)` time and `O(n² / (log n)³)` space.
- Non-vacuity witnesses (`rule30_fastSim_nonvacuity`, `rule150_fastSim_nonvacuity`).
-/

public section

namespace Papers.arxiv_2409_07065

open Cslib.WordRAM Asymptotics Filter

namespace FastSim

/-- Memory-layout base addresses for `FastSim.code`. -/
private abbrev initBaseOf (r : ℕ) : ℕ := 5 + 2 ^ (2 * r + 1)
private abbrev baseBHOf (r m₀ : ℕ) : ℕ := initBaseOf r + (2 * m₀ + 1)
private abbrev buf0BaseOf (r m₀ : ℕ) : ℕ := baseBHOf r m₀ + 4 * 2 ^ (2 * r)
private abbrev buf1BaseOf (r m₀ k : ℕ) : ℕ := buf0BaseOf r m₀ + (2 * k * r + 1)
private abbrev baseBFOf (r m₀ k : ℕ) : ℕ := buf1BaseOf r m₀ k + (2 * k * r + 1)

/-- Helper: `natToBits` is invariant under definitional length equality. -/
private theorem natToBits_cast {d₁ d₂ : ℕ} (hd : d₁ = d₂) (j : ℕ) (i : Fin d₂) :
    natToBits d₁ j ⟨i.val, by omega⟩ = natToBits d₂ j i := by
  subst hd; rfl

/-- Helper: `ruleFold h 1` on `natToBits` equals `h` on `natToBits`. -/
private theorem ruleFold_one_natToBits {r : ℕ} (h : LocalRule r) (j : ℕ) :
    ruleFold h 1 (natToBits (2 * (1 * r) + 1) j) = h (natToBits (2 * r + 1) j) := by
  rw [ruleFold_one]
  congr 1; funext i
  exact natToBits_cast (by ring) j i

/-- Phases 1–3: load input parameters, compute `k = optimalK r n` and powers of 2 via
`ChooseK.code`, and compute all memory-layout base addresses. -/
private theorem exec_phases123 (H : CellularAutomaton) {m₀ n w : ℕ} {bg₀ : Bool}
    (hr : 1 ≤ H.radius)
    (hfit : Fits w (wordBound H.radius m₀ n)) :
    let r := H.radius
    let k := optimalK r n
    ∃ (a8 b1 c13 : Data 32),
      ExecBounded w (memBound r m₀ n) phase1 (Data.init (encodeSimInput H m₀ bg₀ n)) a8 8 ∧
      ExecBounded w (memBound r m₀ n) phase2 a8 b1 (9 * k + 15) ∧
      ExecBounded w (memBound r m₀ n) phase3 b1 c13 13 ∧
      c13.mem = (Data.init (r := 32) (encodeSimInput H m₀ bg₀ n)).mem ∧
      c13.regs sN = n ∧ c13.regs sR = r ∧ c13.regs sM0 = m₀ ∧ c13.regs sBg = bg₀.toNat ∧
      c13.regs sKF = k ∧ c13.regs 5 = 2 * r ∧ c13.regs sVH = 2 ^ (2 * r) ∧
      c13.regs 6 = 2 ^ (2 * r + 1) ∧ c13.regs sVF = 2 ^ (2 * k * r) ∧
      c13.regs 0 = 5 ∧ c13.regs 1 = buf0BaseOf r m₀ ∧ c13.regs 2 = buf1BaseOf r m₀ k ∧
      c13.regs sBaseBH = baseBHOf r m₀ ∧ c13.regs sBaseBF = baseBFOf r m₀ k ∧
      c13.regs sWinLen = 2 * m₀ + 1 := by
  dsimp only
  set r := H.radius
  set k := optimalK r n
  set L := memBound r m₀ n
  have hL_eq : L = 5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * r) +
      2 * (2 * k * r + 1) + 4 * 2 ^ (2 * k * r) + 2 * (2 * (m₀ + n * r) + 3) :=
    memBound_eq_sum r m₀ n
  have hfitL : Fits w L := hfit.of_le (memBound_le_wordBound r m₀ n)
  have hfitCK : Fits w (ChooseK.maxWord r n) := hfit.of_le (maxWord_le_wordBound r m₀ n)
  set x0 : Data 32 := Data.init (encodeSimInput H m₀ bg₀ n)
  obtain ⟨hm1, hm2, hm3, hm4, _, _⟩ := data_init_mem_encodeSimInput H m₀ bg₀ n
  have hx1 : x0.mem 1 = n := hm1
  have hx2 : x0.mem 2 = r := hm2
  have hx3 : x0.mem 3 = m₀ := hm3
  have hx4 : x0.mem 4 = bg₀.toNat := hm4
  -- Phase 1
  let a1 := x0.set 0 1
  let a2 := a1.set sN n
  let a3 := a2.set 0 2
  let a4 := a3.set sR r
  let a5 := a4.set 0 3
  let a6 := a5.set sM0 m₀
  let a7 := a6.set 0 4
  let a8 := a7.set sBg bg₀.toNat
  have hP1 : ExecBounded (B := .standard) w L phase1 x0 a8 8 := by
    rw [phase1_eq_seq]
    have e1 : ExecBounded (B := .standard) w L (ram[s0 ← #1]) x0 a1 1 :=
      ExecBounded.const (hfitL.of_le (by omega))
    have e2 : ExecBounded (B := .standard) w L (ram[sN ← *s0]) a1 a2 1 := by
      have ha1_0 : a1.regs 0 = 1 := by wram_simp [a1]
      have ha1_m : a1.mem 1 = n := hx1
      simpa [a2, ha1_0, ha1_m] using ExecBounded.load (B := .standard) (w := w) (L := L)
        (d := sN) (a := 0) (x := a1) (by rw [ha1_0]; omega)
    have e3 : ExecBounded (B := .standard) w L (ram[s0 ← #2]) a2 a3 1 :=
      ExecBounded.const (hfitL.of_le (by omega))
    have e4 : ExecBounded (B := .standard) w L (ram[sR ← *s0]) a3 a4 1 := by
      have ha3_0 : a3.regs 0 = 2 := by wram_simp [a3]
      have ha3_m : a3.mem 2 = r := hx2
      simpa [a4, ha3_0, ha3_m] using ExecBounded.load (B := .standard) (w := w) (L := L)
        (d := sR) (a := 0) (x := a3) (by rw [ha3_0]; omega)
    have e5 : ExecBounded (B := .standard) w L (ram[s0 ← #3]) a4 a5 1 :=
      ExecBounded.const (hfitL.of_le (by omega))
    have e6 : ExecBounded (B := .standard) w L (ram[sM0 ← *s0]) a5 a6 1 := by
      have ha5_0 : a5.regs 0 = 3 := by wram_simp [a5]
      have ha5_m : a5.mem 3 = m₀ := hx3
      simpa [a6, ha5_0, ha5_m] using ExecBounded.load (B := .standard) (w := w) (L := L)
        (d := sM0) (a := 0) (x := a5) (by rw [ha5_0]; omega)
    have e7 : ExecBounded (B := .standard) w L (ram[s0 ← #4]) a6 a7 1 :=
      ExecBounded.const (hfitL.of_le (by omega))
    have e8 : ExecBounded (B := .standard) w L (ram[sBg ← *s0]) a7 a8 1 := by
      have ha7_0 : a7.regs 0 = 4 := by wram_simp [a7]
      have ha7_m : a7.mem 4 = bg₀.toNat := hx4
      simpa [a8, ha7_0, ha7_m] using ExecBounded.load (B := .standard) (w := w) (L := L)
        (d := sBg) (a := 0) (x := a7) (by rw [ha7_0]; omega)
    exact e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8))))))
  -- Phase 2
  obtain ⟨ck_y, hck_exec, hck_mem, hck_N, hck_R, hck_K, hck_2R, hck_VH, hck_Mod, hck_V⟩ :=
    ChooseK.execBounded (w := w) (L := L) (x := a8.comap chooseKMap) hr hfitCK
      (by change a8.regs sN = n; wram_simp [a8, a7, a6, a5, a4, a3, a2])
      (by change a8.regs sR = r; wram_simp [a8, a7, a6, a5, a4])
  obtain ⟨b1, hb1_exec, hb1_comap, hb1_frame⟩ :=
    execBounded_rename_post chooseKMap_injective hck_exec
  have hb1_mem : b1.mem = x0.mem := (congrArg Data.mem hb1_comap).trans hck_mem
  have hb1_N : b1.regs sN = n :=
    (congrArg (fun d => d.regs ChooseK.rN) hb1_comap).trans hck_N
  have hb1_R : b1.regs sR = r :=
    (congrArg (fun d => d.regs ChooseK.rR) hb1_comap).trans hck_R
  have hb1_M0 : b1.regs sM0 = m₀ := by
    rw [hb1_frame sM0 (by decide)]; wram_simp [a8, a7, a6]
  have hb1_Bg : b1.regs sBg = bg₀.toNat := by
    rw [hb1_frame sBg (by decide)]; wram_simp [a8]
  have hb1_K : b1.regs sKF = k :=
    (congrArg (fun d => d.regs ChooseK.rK) hb1_comap).trans hck_K
  have hb1_2R : b1.regs 5 = 2 * r :=
    (congrArg (fun d => d.regs ChooseK.rTwoR) hb1_comap).trans hck_2R
  have hb1_VH : b1.regs sVH = 2 ^ (2 * r) :=
    (congrArg (fun d => d.regs ChooseK.rVH) hb1_comap).trans hck_VH
  have hb1_Mod : b1.regs 6 = 2 ^ (2 * r + 1) :=
    (congrArg (fun d => d.regs ChooseK.rModH) hb1_comap).trans hck_Mod
  have hb1_VF : b1.regs sVF = 2 ^ (2 * k * r) :=
    (congrArg (fun d => d.regs ChooseK.rV) hb1_comap).trans hck_V
  -- Phase 3
  set initBase := 5 + 2 ^ (2 * r + 1)
  set baseBH := initBase + (2 * m₀ + 1)
  set buf0Base := baseBH + 4 * 2 ^ (2 * r)
  set buf1Base := buf0Base + (2 * k * r + 1)
  set baseBF := buf1Base + (2 * k * r + 1)
  let c1 := b1.set 0 5
  let c2 := c1.set 12 initBase
  let c3 := c2.set sWinLen (2 * m₀)
  let c4 := c3.set 15 1
  let c5 := c4.set sWinLen (2 * m₀ + 1)
  let c6 := c5.set sBaseBH baseBH
  let c7 := c6.set 13 (2 * 2 ^ (2 * r))
  let c8 := c7.set 13 (4 * 2 ^ (2 * r))
  let c9 := c8.set 1 buf0Base
  let c10 := c9.set 14 (2 * k * r)
  let c11 := c10.set 14 (2 * k * r + 1)
  let c12 := c11.set 2 buf1Base
  let c13 := c12.set sBaseBF baseBF
  have hP3 : ExecBounded (B := .standard) w L phase3 b1 c13 13 := by
    rw [phase3_eq_seq]
    have e1 : ExecBounded (B := .standard) w L (ram[s0 ← #5]) b1 c1 1 :=
      ExecBounded.const (hfitL.of_le (by omega))
    have e2 : ExecBounded w L (ram[s12 ← s0 + s6]) c1 c2 1 := by
      have h1 : c1.regs 0 = 5 := by wram_simp [c1]
      have h2 : c1.regs 6 = 2 ^ (2 * r + 1) := by wram_simp [c1, hb1_Mod]
      simpa [c2, BinOp.eval, h1, h2, initBase] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := 12) (i := 0) (j := 6) (x := c1)
          (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
    have e3 : ExecBounded w L (ram[sWinLen ← sM0 + sM0]) c2 c3 1 := by
      have h1 : c2.regs sM0 = m₀ := by wram_simp [c2, c1, hb1_M0]
      simpa [c3, BinOp.eval, h1, two_mul] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := sWinLen) (i := sM0) (j := sM0) (x := c2)
          (by rw [h1]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
    have e4 : ExecBounded (B := .standard) w L (ram[s15 ← #1]) c3 c4 1 :=
      ExecBounded.const (hfitL.of_le (by omega))
    have e5 : ExecBounded w L (ram[sWinLen ← sWinLen + s15]) c4 c5 1 := by
      have h1 : c4.regs sWinLen = 2 * m₀ := by wram_simp [c4, c3]
      have h2 : c4.regs 15 = 1 := by wram_simp [c4]
      simpa [c5, BinOp.eval, h1, h2] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := sWinLen) (i := sWinLen) (j := 15)
          (x := c4) (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
    have e6 : ExecBounded w L (ram[sBaseBH ← s12 + sWinLen]) c5 c6 1 := by
      have h1 : c5.regs 12 = initBase := by wram_simp [c5, c4, c3, c2]
      have h2 : c5.regs sWinLen = 2 * m₀ + 1 := by wram_simp [c5]
      simpa [c6, BinOp.eval, h1, h2, baseBH] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := sBaseBH) (i := 12) (j := sWinLen)
          (x := c5) (by rw [h1, h2]; exact hfitL.of_le (by
            simp only [BinOp.eval]; dsimp [initBase]; omega))
    have e7 : ExecBounded w L (ram[s13 ← sVH + sVH]) c6 c7 1 := by
      have h1 : c6.regs sVH = 2 ^ (2 * r) := by wram_simp [c6, c5, c4, c3, c2, c1, hb1_VH]
      simpa [c7, BinOp.eval, h1, two_mul] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := 13) (i := sVH) (j := sVH) (x := c6)
          (by rw [h1]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
    have e8 : ExecBounded w L (ram[s13 ← s13 + s13]) c7 c8 1 := by
      have h1 : c7.regs 13 = 2 * 2 ^ (2 * r) := by wram_simp [c7]
      have h4 : 2 * 2 ^ (2 * r) + 2 * 2 ^ (2 * r) = 4 * 2 ^ (2 * r) := by ring
      simpa [c8, BinOp.eval, h1, h4] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := 13) (i := 13) (j := 13) (x := c7)
          (by rw [h1]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
    have e9 : ExecBounded w L (ram[s1 ← sBaseBH + s13]) c8 c9 1 := by
      have h1 : c8.regs sBaseBH = baseBH := by wram_simp [c8, c7, c6]
      have h2 : c8.regs 13 = 4 * 2 ^ (2 * r) := by wram_simp [c8]
      simpa [c9, BinOp.eval, h1, h2, buf0Base] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := 1) (i := sBaseBH) (j := 13) (x := c8)
          (by rw [h1, h2]; exact hfitL.of_le (by
            simp only [BinOp.eval]; dsimp [baseBH, initBase]; omega))
    have e10 : ExecBounded w L (ram[s14 ← sKF * s5]) c9 c10 1 := by
      have h1 : c9.regs sKF = k := by wram_simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_K]
      have h2 : c9.regs 5 = 2 * r := by wram_simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_2R]
      have hm : k * (2 * r) = 2 * k * r := by ring
      simpa [c10, BinOp.eval, h1, h2, hm] using
        ExecBounded.bin (w := w) (L := L) (f := .mul) (d := 14) (i := sKF) (j := 5) (x := c9)
          (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval, hm]; omega))
    have e11 : ExecBounded w L (ram[s14 ← s14 + s15]) c10 c11 1 := by
      have h1 : c10.regs 14 = 2 * k * r := by wram_simp [c10]
      have h2 : c10.regs 15 = 1 := by wram_simp [c10, c9, c8, c7, c6, c5, c4]
      simpa [c11, BinOp.eval, h1, h2] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := 14) (i := 14) (j := 15) (x := c10)
          (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
    have e12 : ExecBounded w L (ram[s2 ← s1 + s14]) c11 c12 1 := by
      have h1 : c11.regs 1 = buf0Base := by wram_simp [c11, c10, c9]
      have h2 : c11.regs 14 = 2 * k * r + 1 := by wram_simp [c11]
      simpa [c12, BinOp.eval, h1, h2, buf1Base] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := 2) (i := 1) (j := 14) (x := c11)
          (by rw [h1, h2]; exact hfitL.of_le (by
            simp only [BinOp.eval]; dsimp [buf0Base, baseBH, initBase]; omega))
    have e13 : ExecBounded w L (ram[sBaseBF ← s2 + s14]) c12 c13 1 := by
      have h1 : c12.regs 2 = buf1Base := by wram_simp [c12]
      have h2 : c12.regs 14 = 2 * k * r + 1 := by wram_simp [c12, c11]
      simpa [c13, BinOp.eval, h1, h2, baseBF] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := sBaseBF) (i := 2) (j := 14) (x := c12)
          (by rw [h1, h2]; exact hfitL.of_le (by
            simp only [BinOp.eval]; dsimp [buf1Base, buf0Base, baseBH, initBase]; omega))
    exact e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
      (e11.seq (e12.seq e13)))))))))))
  refine ⟨a8, b1, c13, hP1, hb1_exec, hP3, hb1_mem,
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_N],
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_R],
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_M0],
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_Bg],
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_K],
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_2R],
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_VH],
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_Mod],
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, hb1_VF],
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1],
    by wram_simp [c13, c12, c11, c10, c9]; rfl,
    by wram_simp [c13, c12]; rfl,
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6]; rfl,
    by wram_simp [c13]; rfl,
    by wram_simp [c13, c12, c11, c10, c9, c8, c7, c6, c5]⟩

/-- Phases 4–5: build `Bᴴ` at `baseBH` (with `k = 1`) and `Bᶠ` at `baseBF` (with `k = optimalK r n`)
via `FastFold.code`. -/
private theorem exec_phases45 (H : CellularAutomaton) {m₀ n w : ℕ} {bg₀ : Bool} {c13 : Data 32}
    (hr : 1 ≤ H.radius)
    (hfit : Fits w (wordBound H.radius m₀ n))
    (hc13_mem : c13.mem = (Data.init (r := 32) (encodeSimInput H m₀ bg₀ n)).mem)
    (hc13_N : c13.regs sN = n) (hc13_R : c13.regs sR = H.radius)
    (hc13_M0 : c13.regs sM0 = m₀) (hc13_Bg : c13.regs sBg = bg₀.toNat)
    (hc13_K : c13.regs sKF = optimalK H.radius n)
    (hc13_2R : c13.regs 5 = 2 * H.radius)
    (hc13_VH : c13.regs sVH = 2 ^ (2 * H.radius))
    (hc13_Mod : c13.regs 6 = 2 ^ (2 * H.radius + 1))
    (hc13_VF : c13.regs sVF = 2 ^ (2 * optimalK H.radius n * H.radius))
    (hc13_0 : c13.regs 0 = 5)
    (hc13_1 : c13.regs 1 =
      5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius))
    (hc13_2 : c13.regs 2 =
      5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius) +
        (2 * optimalK H.radius n * H.radius + 1))
    (hc13_BH : c13.regs sBaseBH = 5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1))
    (hc13_BF : c13.regs sBaseBF =
      5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius) +
        (2 * optimalK H.radius n * H.radius + 1) + (2 * optimalK H.radius n * H.radius + 1))
    (hc13_WinLen : c13.regs sWinLen = 2 * m₀ + 1) :
    let r := H.radius
    let k := optimalK r n
    ∃ (d2 d4 : Data 32),
      ExecBounded w (memBound r m₀ n) phase4 c13 d2
        (2 ^ (2 * r + 1) * (26 * r + 64 * r + 46) + 9) ∧
      ExecBounded w (memBound r m₀ n) phase5 d2 d4
        (2 ^ (2 * k * r + 1) * (26 * r * k ^ 2 + 64 * r * k + 46) + 9) ∧
      HoldsDeBruijnGraph (baseBHOf r m₀) r H.rule d4.mem ∧
      HoldsDeBruijnGraph (baseBFOf r m₀ k) (k * r) (ruleFold H.rule k) d4.mem ∧
      HoldsActiveWindow (initBaseOf r) m₀ H.init d4.mem ∧
      d4.regs sN = n ∧ d4.regs sR = r ∧ d4.regs sM0 = m₀ ∧ d4.regs sBg = bg₀.toNat ∧
      d4.regs sKF = k ∧ d4.regs sVH = 2 ^ (2 * r) ∧ d4.regs sVF = 2 ^ (2 * k * r) ∧
      d4.regs sBaseBH = baseBHOf r m₀ ∧ d4.regs sBaseBF = baseBFOf r m₀ k ∧
      d4.regs sWinLen = 2 * m₀ + 1 ∧
      d4.regs 0 = 5 ∧ d4.regs 5 = 2 * r ∧ d4.regs 6 = 2 ^ (2 * r + 1) := by
  dsimp only
  set r := H.radius
  set k := optimalK r n
  set L := memBound r m₀ n
  set initBase := 5 + 2 ^ (2 * r + 1)
  set baseBH := initBase + (2 * m₀ + 1)
  set buf0Base := baseBH + 4 * 2 ^ (2 * r)
  set buf1Base := buf0Base + (2 * k * r + 1)
  set baseBF := buf1Base + (2 * k * r + 1)
  have hL_eq : L = 5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * r) +
      2 * (2 * k * r + 1) + 4 * 2 ^ (2 * k * r) + 2 * (2 * (m₀ + n * r) + 3) :=
    memBound_eq_sum r m₀ n
  have hk1 : 1 ≤ k := optimalK_pos r n
  have hfitL : Fits w L := hfit.of_le (memBound_le_wordBound r m₀ n)
  have hfitMod : Fits w (2 * 2 ^ (2 * r + 1)) := hfitL.of_le (by
    have : 2 * 2 ^ (2 * r + 1) = 4 * 2 ^ (2 * r) := by ring
    omega)
  obtain ⟨_, _, _, _, hRule0, hWin0⟩ := data_init_mem_encodeSimInput H m₀ bg₀ n
  have hRule_c13 : HoldsRuleTable 5 r H.rule c13.mem := by rw [hc13_mem]; exact hRule0
  have hWin_c13 : HoldsActiveWindow initBase m₀ H.init c13.mem := by rw [hc13_mem]; exact hWin0
  have hbuf_len : 2 * 1 * r + 1 ≤ 2 * k * r + 1 := by
    have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right r hk1)
    rw [show 2 * 1 * r = 2 * (1 * r) by ring, show 2 * k * r = 2 * (k * r) by ring]; omega
  -- Phase 4
  let d1 := ((c13.set 3 baseBH).set 4 1).set 7 (2 ^ (2 * r))
  have hP4_e1 : ExecBounded (B := .standard) w L (ram[s3 ← sBaseBH]) c13 (c13.set 3 baseBH) 1 := by
    simpa [hc13_BH] using ExecBounded.copy (B := .standard) (w := w) (L := L)
      (d := 3) (s := sBaseBH) (x := c13)
  have hP4_e2 : ExecBounded (B := .standard) w L (ram[s4 ← #1]) (c13.set 3 baseBH)
      ((c13.set 3 baseBH).set 4 1) 1 := ExecBounded.const (hfitL.of_le (by omega))
  have hP4_e3 : ExecBounded (B := .standard) w L (ram[s7 ← sVH])
      ((c13.set 3 baseBH).set 4 1) d1 1 := by
    have h1 : ((c13.set 3 baseBH).set 4 1).regs sVH = 2 ^ (2 * r) := by wram_simp [hc13_VH]
    simpa [d1, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
      (d := 7) (s := sVH) (x := (c13.set 3 baseBH).set 4 1)
  obtain ⟨fh_y, hfh_exec, hfh_BH, hfh_Rule, hfh_Mod, hfh_H, hfh_B0, hfh_B1, _, _,
      hfh_2R, hfh_ModH, _⟩ :=
    FastFold.execBounded (w := w) (L := L) (x := d1.comap foldMap) (k := 1) (r := r)
      (hBase := 5) (buf0Base := buf0Base) (buf1Base := buf1Base) (tableBase := baseBH)
      hr le_rfl hRule_c13
      (Or.inl (by dsimp [buf0Base, baseBH, initBase]; omega))
      (Or.inl (by dsimp [buf1Base, buf0Base, baseBH, initBase]; omega))
      (Or.inl (by dsimp [baseBH, initBase]; omega))
      (Or.inl (by dsimp [buf1Base]; omega))
      (Or.inr (by dsimp [buf0Base]; omega))
      (Or.inr (by dsimp [buf1Base, buf0Base]; omega))
      (by omega)
      (by dsimp [buf0Base, baseBH, initBase]; omega)
      (by dsimp [buf1Base, buf0Base, baseBH, initBase]; omega)
      (by dsimp [baseBH, initBase]; omega)
      hfitL hfitMod
      (by change d1.regs 0 = 5; wram_simp [d1, hc13_0])
      (by change d1.regs 1 = buf0Base; wram_simp [d1, hc13_1])
      (by change d1.regs 2 = buf1Base; wram_simp [d1, hc13_2])
      (by change d1.regs 3 = baseBH; wram_simp [d1])
      (by change d1.regs 4 = 1; wram_simp [d1])
      (by change d1.regs 5 = 2 * r; wram_simp [d1, hc13_2R])
      (by change d1.regs 6 = 2 ^ (2 * r + 1); wram_simp [d1, hc13_Mod])
      (by change d1.regs 7 = 2 ^ (2 * 1 * r); rw [show 2 * 1 * r = 2 * r by ring]; wram_simp [d1])
  obtain ⟨d2, hd2_exec, hd2_comap, hd2_frame⟩ :=
    execBounded_rename_post foldMap_injective hfh_exec
  have hd2_mem_eq : d2.mem = fh_y.mem := congrArg Data.mem hd2_comap
  have hd2_BH : HoldsDeBruijnGraph baseBH r H.rule d2.mem := by
    rw [hd2_mem_eq]
    intro j hj
    have hspec := hfh_BH j (by simpa [Nat.one_mul] using hj)
    simpa [Nat.one_mul, ruleFold_one_natToBits] using hspec
  have hd2_Rule : HoldsRuleTable 5 r H.rule d2.mem := hd2_mem_eq ▸ hfh_Rule
  have hd2_hi : ∀ i : Fin 32, 19 ≤ i.val → d2.regs i = c13.regs i := by
    intro i hi
    have hnot : ∀ j : Fin 19, foldMap j ≠ i := by
      intro j h; subst h; rw [foldMap_val] at hi; have := j.isLt; omega
    rw [hd2_frame i hnot]
    have h7 : i ≠ 7 := Fin.ne_of_val_ne (by omega)
    have h4 : i ≠ 4 := Fin.ne_of_val_ne (by omega)
    have h3 : i ≠ 3 := Fin.ne_of_val_ne (by omega)
    simp only [d1, Data.set_regs, Function.update_of_ne h7, Function.update_of_ne h4,
      Function.update_of_ne h3]
  -- Phase 5
  let d3 := ((d2.set 3 baseBF).set 4 k).set 7 (2 ^ (2 * k * r))
  have hP5_e1 : ExecBounded (B := .standard) w L (ram[s3 ← sBaseBF]) d2 (d2.set 3 baseBF) 1 := by
    have h1 : d2.regs sBaseBF = baseBF := (hd2_hi sBaseBF (by decide)).trans hc13_BF
    simpa [h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
      (d := 3) (s := sBaseBF) (x := d2)
  have hP5_e2 : ExecBounded (B := .standard) w L (ram[s4 ← sKF]) (d2.set 3 baseBF)
      ((d2.set 3 baseBF).set 4 k) 1 := by
    have h1 : (d2.set 3 baseBF).regs sKF = k := by
      have h := (hd2_hi sKF (by decide)).trans hc13_K; wram_simp [h]
    simpa [h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
      (d := 4) (s := sKF) (x := d2.set 3 baseBF)
  have hP5_e3 : ExecBounded (B := .standard) w L (ram[s7 ← sVF])
      ((d2.set 3 baseBF).set 4 k) d3 1 := by
    have h1 : ((d2.set 3 baseBF).set 4 k).regs sVF = 2 ^ (2 * k * r) := by
      have h := (hd2_hi sVF (by decide)).trans hc13_VF; wram_simp [h]
    simpa [d3, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
      (d := 7) (s := sVF) (x := (d2.set 3 baseBF).set 4 k)
  obtain ⟨ff_y, hff_exec, hff_BF, _, hff_Mod, hff_H, _, _, _, _, hff_2R, hff_ModH, _⟩ :=
    FastFold.execBounded (w := w) (L := L) (x := d3.comap foldMap) (k := k) (r := r)
      (hBase := 5) (buf0Base := buf0Base) (buf1Base := buf1Base) (tableBase := baseBF)
      hr hk1 (by simpa [d3] using hd2_Rule)
      (Or.inl (by dsimp [buf0Base, baseBH, initBase]; omega))
      (Or.inl (by dsimp [buf1Base, buf0Base, baseBH, initBase]; omega))
      (Or.inl (by dsimp [baseBF, buf1Base, buf0Base, baseBH, initBase]; omega))
      (Or.inl (by dsimp [buf1Base]; omega))
      (Or.inl (by dsimp [baseBF, buf1Base]; omega))
      (Or.inl (by dsimp [baseBF]; omega))
      (by omega)
      (by dsimp [buf0Base, baseBH, initBase]; omega)
      (by dsimp [buf1Base, buf0Base, baseBH, initBase]; omega)
      (by dsimp [baseBF, buf1Base, buf0Base, baseBH, initBase]; omega)
      hfitL hfitMod
      (by change d3.regs 0 = 5; wram_simp [d3]
          exact (congrArg (fun d => d.regs FastFold.rH) hd2_comap).trans hfh_H)
      (by change d3.regs 1 = buf0Base; wram_simp [d3]
          exact (congrArg (fun d => d.regs FastFold.rBuf0) hd2_comap).trans hfh_B0)
      (by change d3.regs 2 = buf1Base; wram_simp [d3]
          exact (congrArg (fun d => d.regs FastFold.rBuf1) hd2_comap).trans hfh_B1)
      (by change d3.regs 3 = baseBF; wram_simp [d3])
      (by change d3.regs 4 = k; wram_simp [d3])
      (by change d3.regs 5 = 2 * r; wram_simp [d3]
          exact (congrArg (fun d => d.regs FastFold.rTwoR) hd2_comap).trans hfh_2R)
      (by change d3.regs 6 = 2 ^ (2 * r + 1); wram_simp [d3]
          exact (congrArg (fun d => d.regs FastFold.rModH) hd2_comap).trans hfh_ModH)
      (by change d3.regs 7 = 2 ^ (2 * k * r); wram_simp [d3])
  obtain ⟨d4, hd4_exec, hd4_comap, hd4_frame⟩ :=
    execBounded_rename_post foldMap_injective hff_exec
  have hd4_mem_eq : d4.mem = ff_y.mem := congrArg Data.mem hd4_comap
  have hd4_BF : HoldsDeBruijnGraph baseBF (k * r) (ruleFold H.rule k) d4.mem := hd4_mem_eq ▸ hff_BF
  have hd4_BH : HoldsDeBruijnGraph baseBH r H.rule d4.mem := by
    rw [hd4_mem_eq]
    intro j hj
    have h2j : 2 * j + 1 < 4 * 2 ^ (2 * r) := by
      have : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by ring
      omega
    have hdisj : ∀ a ∈ ((Block.mk buf0Base (2 * k * r + 1)).footprint ∪
        (Block.mk buf1Base (2 * k * r + 1)).footprint ∪
        (Block.mk baseBF (4 * 2 ^ (2 * k * r))).footprint),
        a ≠ baseBH + 2 * j ∧ a ≠ baseBH + 2 * j + 1 := by
      intro a ha
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at ha
      rcases ha with (h | h) | h <;> dsimp [baseBF, buf1Base, buf0Base] at h <;> omega
    have h1 : ff_y.mem (baseBH + 2 * j) = d3.mem (baseBH + 2 * j) :=
      hff_Mod _ (fun hm => (hdisj _ hm).1 rfl)
    have h2 : ff_y.mem (baseBH + 2 * j + 1) = d3.mem (baseBH + 2 * j + 1) :=
      hff_Mod _ (fun hm => (hdisj _ hm).2 rfl)
    rw [h1, h2]; exact hd2_BH j hj
  have hd4_Win0 : HoldsActiveWindow initBase m₀ H.init d4.mem := by
    intro t ht
    have hmem_d2 : d2.mem (initBase + t) = c13.mem (initBase + t) := by
      rw [hd2_mem_eq]
      exact hfh_Mod _ (by
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns]
        rintro ((h | h) | h) <;> dsimp [buf1Base, buf0Base, baseBH] at h <;> omega)
    have hmem_d4 : d4.mem (initBase + t) = d2.mem (initBase + t) := by
      rw [hd4_mem_eq]
      exact hff_Mod _ (by
        simp only [Finset.mem_union, Block.mem_footprint, Block.Owns]
        rintro ((h | h) | h) <;> dsimp [baseBF, buf1Base, buf0Base, baseBH] at h <;> omega)
    rw [hmem_d4, hmem_d2]; exact hWin_c13 t ht
  have hd4_hi : ∀ i : Fin 32, 19 ≤ i.val → d4.regs i = c13.regs i := by
    intro i hi
    have hnot : ∀ j : Fin 19, foldMap j ≠ i := by
      intro j h; subst h; rw [foldMap_val] at hi; have := j.isLt; omega
    rw [hd4_frame i hnot]
    have hd3_eq : d3.regs i = d2.regs i := by
      have h7 : i ≠ 7 := Fin.ne_of_val_ne (by omega)
      have h4 : i ≠ 4 := Fin.ne_of_val_ne (by omega)
      have h3 : i ≠ 3 := Fin.ne_of_val_ne (by omega)
      simp only [d3, Data.set_regs, Function.update_of_ne h7, Function.update_of_ne h4,
        Function.update_of_ne h3]
    rw [hd3_eq, hd2_hi i hi]
  have hP4 : ExecBounded w L phase4 c13 d2 (2 ^ (2 * r + 1) * (26 * r + 64 * r + 46) + 9) := by
    rw [phase4_eq_seq]
    exact (hP4_e1.seq (hP4_e2.seq (hP4_e3.seq hd2_exec))).mono (by
      have h1 : 2 * 1 * r + 1 = 2 * r + 1 := by ring
      have h2 : 26 * r * 1 ^ 2 + 64 * r * 1 + 46 = 26 * r + 64 * r + 46 := by ring
      rw [h1, h2]; omega)
  have hP5 : ExecBounded w L phase5 d2 d4
      (2 ^ (2 * k * r + 1) * (26 * r * k ^ 2 + 64 * r * k + 46) + 9) := by
    rw [phase5_eq_seq]
    exact (hP5_e1.seq (hP5_e2.seq (hP5_e3.seq hd4_exec))).mono (by omega)
  exact ⟨d2, d4, hP4, hP5, hd4_BH, hd4_BF, hd4_Win0,
    (hd4_hi sN (by decide)).trans hc13_N, (hd4_hi sR (by decide)).trans hc13_R,
    (hd4_hi sM0 (by decide)).trans hc13_M0, (hd4_hi sBg (by decide)).trans hc13_Bg,
    (hd4_hi sKF (by decide)).trans hc13_K, (hd4_hi sVH (by decide)).trans hc13_VH,
    (hd4_hi sVF (by decide)).trans hc13_VF, (hd4_hi sBaseBH (by decide)).trans hc13_BH,
    (hd4_hi sBaseBF (by decide)).trans hc13_BF, (hd4_hi sWinLen (by decide)).trans hc13_WinLen,
    (congrArg (fun d => d.regs FastFold.rH) hd4_comap).trans hff_H,
    (congrArg (fun d => d.regs FastFold.rTwoR) hd4_comap).trans hff_2R,
    (congrArg (fun d => d.regs FastFold.rModH) hd4_comap).trans hff_ModH⟩

/-- Phase 6: compute ping-pong buffer bases `winA`/`winB` and copy `initWindow` into `winA`. -/
private theorem exec_phase6 (H : CellularAutomaton) {m₀ n w : ℕ} {bg₀ : Bool} {d4 : Data 32}
    (hfit : Fits w (wordBound H.radius m₀ n))
    (hd4_BH : HoldsDeBruijnGraph (5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1)) H.radius H.rule d4.mem)
    (hd4_BF : HoldsDeBruijnGraph
      (5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius) +
        (2 * optimalK H.radius n * H.radius + 1) + (2 * optimalK H.radius n * H.radius + 1))
      (optimalK H.radius n * H.radius) (ruleFold H.rule (optimalK H.radius n)) d4.mem)
    (hd4_Win0 : HoldsActiveWindow (5 + 2 ^ (2 * H.radius + 1)) m₀ H.init d4.mem)
    (hd4_N : d4.regs sN = n) (hd4_R : d4.regs sR = H.radius)
    (hd4_M0 : d4.regs sM0 = m₀) (hd4_Bg : d4.regs sBg = bg₀.toNat)
    (hd4_K : d4.regs sKF = optimalK H.radius n)
    (hd4_VH : d4.regs sVH = 2 ^ (2 * H.radius))
    (hd4_VF : d4.regs sVF = 2 ^ (2 * optimalK H.radius n * H.radius))
    (hd4_BH_r : d4.regs sBaseBH = 5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1))
    (hd4_BF_r : d4.regs sBaseBF =
      5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius) +
        (2 * optimalK H.radius n * H.radius + 1) + (2 * optimalK H.radius n * H.radius + 1))
    (hd4_WinLen : d4.regs sWinLen = 2 * m₀ + 1)
    (hd4_0 : d4.regs 0 = 5) (hd4_5 : d4.regs 5 = 2 * H.radius)
    (hd4_6 : d4.regs 6 = 2 ^ (2 * H.radius + 1)) :
    let r := H.radius
    let k := optimalK r n
    let winA := baseBFOf r m₀ k + 4 * 2 ^ (2 * k * r) + 2
    let winB := winA + (2 * (m₀ + n * r) + 1 + 2)
    ∃ e14 : Data 32,
      ExecBounded w (memBound r m₀ n) phase6 d4 e14 (7 * (2 * m₀ + 1) + 16) ∧
      HoldsActiveWindow winA m₀ H.init e14.mem ∧
      HoldsDeBruijnGraph (baseBHOf r m₀) r H.rule e14.mem ∧
      HoldsDeBruijnGraph (baseBFOf r m₀ k) (k * r) (ruleFold H.rule k) e14.mem ∧
      e14.regs sN = n ∧ e14.regs sR = r ∧ e14.regs sM0 = m₀ ∧ e14.regs sBg = bg₀.toNat ∧
      e14.regs sKF = k ∧ e14.regs sVH = 2 ^ (2 * r) ∧ e14.regs sVF = 2 ^ (2 * k * r) ∧
      e14.regs sBaseBH = baseBHOf r m₀ ∧ e14.regs sBaseBF = baseBFOf r m₀ k ∧
      e14.regs sWinLen = 2 * m₀ + 1 ∧
      e14.regs sWinCur = winA ∧ e14.regs sWinNxt = winB ∧ e14.regs 5 = 2 * r := by
  dsimp only
  set r := H.radius
  set k := optimalK r n
  set L := memBound r m₀ n
  set maxWinLen := 2 * (m₀ + n * r) + 1
  set stride := maxWinLen + 2
  set outA := baseBFOf r m₀ k + 4 * 2 ^ (2 * k * r)
  set winA := outA + 2
  set winB := winA + stride
  have hL_eq : L = 5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * r) +
      2 * (2 * k * r + 1) + 4 * 2 ^ (2 * k * r) + 2 * (2 * (m₀ + n * r) + 3) :=
    memBound_eq_sum r m₀ n
  have hfitL : Fits w L := hfit.of_le (memBound_le_wordBound r m₀ n)
  have hL_winB : winB + maxWinLen ≤ L := by
    dsimp [winB, winA, outA, stride, maxWinLen, baseBFOf, buf1BaseOf, buf0BaseOf, baseBHOf,
      initBaseOf]
    omega
  let e0 := d4.set 15 1
  let e1 := e0.set 13 (2 * 2 ^ (2 * k * r))
  let e2 := e1.set 13 (4 * 2 ^ (2 * k * r))
  let e3 := e2.set 14 outA
  let e4 := e3.set 16 2
  let e5 := e4.set sWinCur winA
  let e6 := e5.set 13 (n * r)
  let e7 := e6.set 13 (m₀ + n * r)
  let e8 := e7.set 13 (2 * (m₀ + n * r))
  let e9 := e8.set 13 maxWinLen
  let e10 := e9.set 13 stride
  let e11 := e10.set sWinNxt winB
  let e12 := e11.set 12 (initBaseOf r)
  let e13 := e12.set 8 0
  have hP6_s0 : ExecBounded (B := .standard) w L (ram[s15 ← #1]) d4 e0 1 :=
    ExecBounded.const (hfitL.of_le (by omega))
  have hP6_s1 : ExecBounded w L (ram[s13 ← sVF + sVF]) e0 e1 1 := by
    have h1 : e0.regs sVF = 2 ^ (2 * k * r) := by wram_simp [e0, hd4_VF]
    simpa [e1, BinOp.eval, h1, two_mul] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 13) (i := sVF) (j := sVF) (x := e0)
        (by rw [h1]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s2 : ExecBounded w L (ram[s13 ← s13 + s13]) e1 e2 1 := by
    have h1 : e1.regs 13 = 2 * 2 ^ (2 * k * r) := by wram_simp [e1]
    have h4 : 2 * 2 ^ (2 * k * r) + 2 * 2 ^ (2 * k * r) = 4 * 2 ^ (2 * k * r) := by ring
    simpa [e2, BinOp.eval, h1, h4] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 13) (i := 13) (j := 13) (x := e1)
        (by rw [h1]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s3 : ExecBounded w L (ram[s14 ← sBaseBF + s13]) e2 e3 1 := by
    have h1 : e2.regs sBaseBF = baseBFOf r m₀ k := by wram_simp [e2, e1, e0, hd4_BF_r]
    have h2 : e2.regs 13 = 4 * 2 ^ (2 * k * r) := by wram_simp [e2]
    simpa [e3, BinOp.eval, h1, h2, outA] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 14) (i := sBaseBF) (j := 13) (x := e2)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s4 : ExecBounded (B := .standard) w L (ram[s16 ← #2]) e3 e4 1 :=
    ExecBounded.const (hfitL.of_le (by omega))
  have hP6_s5 : ExecBounded w L (ram[sWinCur ← s14 + s16]) e4 e5 1 := by
    have h1 : e4.regs 14 = outA := by wram_simp [e4, e3]
    have h2 : e4.regs 16 = 2 := by wram_simp [e4]
    simpa [e5, BinOp.eval, h1, h2, winA] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := sWinCur) (i := 14) (j := 16) (x := e4)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s6 : ExecBounded w L (ram[s13 ← sN * sR]) e5 e6 1 := by
    have h1 : e5.regs sN = n := by wram_simp [e5, e4, e3, e2, e1, e0, hd4_N]
    have h2 : e5.regs sR = r := by wram_simp [e5, e4, e3, e2, e1, e0, hd4_R]
    simpa [e6, BinOp.eval, h1, h2] using
      ExecBounded.bin (w := w) (L := L) (f := .mul) (d := 13) (i := sN) (j := sR) (x := e5)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s7 : ExecBounded w L (ram[s13 ← sM0 + s13]) e6 e7 1 := by
    have h1 : e6.regs sM0 = m₀ := by wram_simp [e6, e5, e4, e3, e2, e1, e0, hd4_M0]
    have h2 : e6.regs 13 = n * r := by wram_simp [e6]
    simpa [e7, BinOp.eval, h1, h2] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 13) (i := sM0) (j := 13) (x := e6)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s8 : ExecBounded w L (ram[s13 ← s13 + s13]) e7 e8 1 := by
    have h1 : e7.regs 13 = m₀ + n * r := by wram_simp [e7]
    simpa [e8, BinOp.eval, h1, two_mul] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 13) (i := 13) (j := 13) (x := e7)
        (by rw [h1]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s9 : ExecBounded w L (ram[s13 ← s13 + s15]) e8 e9 1 := by
    have h1 : e8.regs 13 = 2 * (m₀ + n * r) := by wram_simp [e8]
    have h2 : e8.regs 15 = 1 := by wram_simp [e8, e7, e6, e5, e4, e3, e2, e1, e0]
    simpa [e9, BinOp.eval, h1, h2, maxWinLen] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 13) (i := 13) (j := 15) (x := e8)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s10 : ExecBounded w L (ram[s13 ← s13 + s16]) e9 e10 1 := by
    have h1 : e9.regs 13 = maxWinLen := by wram_simp [e9]
    have h2 : e9.regs 16 = 2 := by wram_simp [e9, e8, e7, e6, e5, e4]
    simpa [e10, BinOp.eval, h1, h2, stride] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 13) (i := 13) (j := 16) (x := e9)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s11 : ExecBounded w L (ram[sWinNxt ← sWinCur + s13]) e10 e11 1 := by
    have h1 : e10.regs sWinCur = winA := by wram_simp [e10, e9, e8, e7, e6, e5]
    have h2 : e10.regs 13 = stride := by wram_simp [e10]
    simpa [e11, BinOp.eval, h1, h2, winB] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := sWinNxt) (i := sWinCur) (j := 13)
        (x := e10) (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s12 : ExecBounded w L (ram[s12 ← s0 + s6]) e11 e12 1 := by
    have h1 : e11.regs 0 = 5 := by
      wram_simp [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_0]
    have h2 : e11.regs 6 = 2 ^ (2 * r + 1) := by
      wram_simp [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_6]
    simpa [e12, BinOp.eval, h1, h2, initBaseOf] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 12) (i := 0) (j := 6) (x := e11)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP6_s13 : ExecBounded (B := .standard) w L (ram[s8 ← #0]) e12 e13 1 :=
    ExecBounded.const (fits_zero w)
  obtain ⟨e14, he14_exec, he14_copy, he14_Mod, he14_reg⟩ :=
    copyLoop_execBounded (w := w) (L := L) (srcBase := initBaseOf r) (dstBase := winA)
      (len := 2 * m₀ + 1) (x := e13)
      (by dsimp [initBaseOf]; omega) (by omega)
      (Or.inl (by dsimp [winA, outA, baseBFOf, buf1BaseOf, buf0BaseOf, baseBHOf]; omega))
      hfitL (by wram_simp [e13, e12]) (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5])
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_WinLen])
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0])
      (by wram_simp [e13])
  have hP6 : ExecBounded w L phase6 d4 e14 (7 * (2 * m₀ + 1) + 16) := by
    rw [phase6_eq_seq]
    exact (hP6_s0.seq (hP6_s1.seq (hP6_s2.seq (hP6_s3.seq (hP6_s4.seq (hP6_s5.seq (hP6_s6.seq
      (hP6_s7.seq (hP6_s8.seq (hP6_s9.seq (hP6_s10.seq (hP6_s11.seq (hP6_s12.seq
        (hP6_s13.seq he14_exec)))))))))))))).mono (by omega)
  have he14_Win0 : HoldsActiveWindow winA m₀ H.init e14.mem := fun t ht => by
    rw [he14_copy t ht]; exact hd4_Win0 t ht
  have he14_BF : HoldsDeBruijnGraph (baseBFOf r m₀ k) (k * r) (ruleFold H.rule k) e14.mem := by
    intro j hj
    have h2j : 2 * j + 1 < 4 * 2 ^ (2 * k * r) := by
      have : 2 ^ (2 * (k * r) + 1) = 2 * 2 ^ (2 * k * r) := by
        rw [show 2 * (k * r) = 2 * k * r by ring]; ring
      omega
    have h1 : e14.mem (baseBFOf r m₀ k + 2 * j) = d4.mem (baseBFOf r m₀ k + 2 * j) :=
      he14_Mod _ (by simp only [Block.mem_footprint, Block.Owns]; dsimp [winA, outA]; omega)
    have h2 : e14.mem (baseBFOf r m₀ k + 2 * j + 1) = d4.mem (baseBFOf r m₀ k + 2 * j + 1) :=
      he14_Mod _ (by simp only [Block.mem_footprint, Block.Owns]; dsimp [winA, outA]; omega)
    rw [h1, h2]; exact hd4_BF j hj
  have he14_BH : HoldsDeBruijnGraph (baseBHOf r m₀) r H.rule e14.mem := by
    intro j hj
    have h2j : 2 * j + 1 < 4 * 2 ^ (2 * r) := by
      have : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by ring
      omega
    have h1 : e14.mem (baseBHOf r m₀ + 2 * j) = d4.mem (baseBHOf r m₀ + 2 * j) :=
      he14_Mod _ (by
        simp only [Block.mem_footprint, Block.Owns]
        dsimp [winA, outA, baseBFOf, buf1BaseOf, buf0BaseOf]; omega)
    have h2 : e14.mem (baseBHOf r m₀ + 2 * j + 1) = d4.mem (baseBHOf r m₀ + 2 * j + 1) :=
      he14_Mod _ (by
        simp only [Block.mem_footprint, Block.Owns]
        dsimp [winA, outA, baseBFOf, buf1BaseOf, buf0BaseOf]; omega)
    rw [h1, h2]; exact hd4_BH j hj
  refine ⟨e14, hP6, he14_Win0, he14_BH, he14_BF,
    (he14_reg sN (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_N]),
    (he14_reg sR (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_R]; rfl),
    (he14_reg sM0 (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_M0]),
    (he14_reg sBg (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_Bg]),
    (he14_reg sKF (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_K]),
    (he14_reg sVH (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_VH]; rfl),
    (he14_reg sVF (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_VF]; rfl),
    (he14_reg sBaseBH (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_BH_r]; rfl),
    (he14_reg sBaseBF (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_BF_r]; rfl),
    (he14_reg sWinLen (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_WinLen]),
    (he14_reg sWinCur (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5]),
    (he14_reg sWinNxt (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11]),
    (he14_reg 5 (by decide) (by decide) (by decide)).trans
      (by wram_simp [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, hd4_5]; rfl)⟩

/-- Helper: `k`-fold background evolution matches `t * k` steps of `H.rule`. -/
private theorem backgroundAt_ruleFold (H : CellularAutomaton) (bg₀ : Bool) (k t : ℕ) :
    backgroundAt (ruleFold H.rule k) bg₀ t = backgroundAt H.rule bg₀ (t * k) := by
  induction t with
  | zero => simp only [backgroundAt_zero, Nat.zero_mul]
  | succ t ih =>
    have hstep : ∀ b : Bool, backgroundStep (ruleFold H.rule k) b = backgroundAt H.rule b k := by
      intro b
      have hev : ∀ j : ℕ, ((globalUpdate H.rule)^[j] (fun _ : ℤ => b)) =
          (fun _ : ℤ => backgroundAt H.rule b j) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj =>
          rw [Function.iterate_succ_apply', ihj]
          funext i
          rw [globalUpdate_apply, backgroundAt_succ, backgroundStep_apply]
      have h1 : globalUpdate (ruleFold H.rule k) (fun _ : ℤ => b) 0 =
          backgroundStep (ruleFold H.rule k) b := rfl
      rw [← h1, globalUpdate_ruleFold, hev k]
    rw [backgroundAt_succ, ih, hstep, ← backgroundAt_add]
    congr 1; ring

/-- Phases 7–9: execute `q = (n - 1) / k` steps on `Bᶠ`, `(n - 1) % k` remainder steps on `Bᴴ`,
and emit the 2-word `outputList` header before `sWinCur`. -/
private theorem exec_phases789 (H : CellularAutomaton) {m₀ n w : ℕ} {bg₀ : Bool} {e14 : Data 32}
    (hr : 1 ≤ H.radius) (hn : 1 ≤ n)
    (hinit : H.init.HasFiniteSupportRadius m₀ bg₀)
    (hfit : Fits w (wordBound H.radius m₀ n))
    (he14_Win0 : HoldsActiveWindow
      (5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius) +
        (2 * optimalK H.radius n * H.radius + 1) + (2 * optimalK H.radius n * H.radius + 1) +
        4 * 2 ^ (2 * optimalK H.radius n * H.radius) + 2)
      m₀ H.init e14.mem)
    (he14_BH : HoldsDeBruijnGraph (5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1)) H.radius H.rule
      e14.mem)
    (he14_BF : HoldsDeBruijnGraph
      (5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius) +
        (2 * optimalK H.radius n * H.radius + 1) + (2 * optimalK H.radius n * H.radius + 1))
      (optimalK H.radius n * H.radius) (ruleFold H.rule (optimalK H.radius n)) e14.mem)
    (he14_N : e14.regs sN = n) (he14_R : e14.regs sR = H.radius)
    (he14_Bg : e14.regs sBg = bg₀.toNat)
    (he14_K : e14.regs sKF = optimalK H.radius n)
    (he14_VH : e14.regs sVH = 2 ^ (2 * H.radius))
    (he14_VF : e14.regs sVF = 2 ^ (2 * optimalK H.radius n * H.radius))
    (he14_BH_r : e14.regs sBaseBH = 5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1))
    (he14_BF_r : e14.regs sBaseBF =
      5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius) +
        (2 * optimalK H.radius n * H.radius + 1) + (2 * optimalK H.radius n * H.radius + 1))
    (he14_WinLen : e14.regs sWinLen = 2 * m₀ + 1)
    (he14_WinCur : e14.regs sWinCur =
      5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius) +
        (2 * optimalK H.radius n * H.radius + 1) + (2 * optimalK H.radius n * H.radius + 1) +
        4 * 2 ^ (2 * optimalK H.radius n * H.radius) + 2)
    (he14_WinNxt : e14.regs sWinNxt =
      5 + 2 ^ (2 * H.radius + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * H.radius) +
        (2 * optimalK H.radius n * H.radius + 1) + (2 * optimalK H.radius n * H.radius + 1) +
        4 * 2 ^ (2 * optimalK H.radius n * H.radius) + 2 + (2 * (m₀ + n * H.radius) + 1 + 2))
    (he14_5 : e14.regs 5 = 2 * H.radius) :
    let r := H.radius
    let k := optimalK r n
    let L := memBound r m₀ n
    ∃ (f8 g8 p7 : Data 32),
      ExecBounded w L phase7 e14 f8 ((n / k) * (28 * (m₀ + n * r) + 42) + 9) ∧
      ExecBounded w L phase8 f8 g8 (k * (28 * (m₀ + n * r) + 24 * r + 42) + 9) ∧
      ExecBounded w L phase9 g8 p7 7 ∧
      outputList p7.mem (p7.regs sStep) =
        encodeConfig (m₀ + (n - 1) * r) (backgroundAt H.rule bg₀ (n - 1)) (H.configAt n) ∧
      HoldsActiveWindow (p7.regs sWinCur) (m₀ + (n - 1) * r) (H.configAt n) p7.mem ∧
      p7.regs sBg = (backgroundAt H.rule bg₀ (n - 1)).toNat ∧
      p7.regs sStep + (2 * (m₀ + (n - 1) * r) + 2) ≤ L := by
  dsimp only
  set r := H.radius
  set k := optimalK r n
  set L := memBound r m₀ n
  set baseBH := 5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1)
  set buf0Base := baseBH + 4 * 2 ^ (2 * r)
  set buf1Base := buf0Base + (2 * k * r + 1)
  set baseBF := buf1Base + (2 * k * r + 1)
  set maxWinLen := 2 * (m₀ + n * r) + 1
  set stride := maxWinLen + 2
  set outA := baseBF + 4 * 2 ^ (2 * k * r)
  set winA := outA + 2
  set winB := winA + stride
  have hL_eq : L = 5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * r) +
      2 * (2 * k * r + 1) + 4 * 2 ^ (2 * k * r) + 2 * (2 * (m₀ + n * r) + 3) :=
    memBound_eq_sum r m₀ n
  have hk1 : 1 ≤ k := optimalK_pos r n
  have hfitL : Fits w L := hfit.of_le (memBound_le_wordBound r m₀ n)
  have hL_winB : winB + maxWinLen ≤ L := by
    dsimp [winB, winA, outA, stride, maxWinLen, baseBF, buf1Base, buf0Base, baseBH]
    omega
  -- Phase 7
  set q := (n - 1) / k
  set rem := (n - 1) % k
  have hq_mul : q * k + rem = n - 1 := by
    have := Nat.div_add_mod (n - 1) k
    dsimp [q, rem]; rw [Nat.mul_comm]; exact this
  let f1 := e14.set 15 1
  let f2 := f1.set 13 (n - 1)
  let f3 := f2.set sStep q
  let f4 := f3.set 3 baseBF
  let f5 := f4.set 5 (2 * (k * r))
  let f6 := f5.set 7 (2 ^ (2 * (k * r)))
  let f7 := f6.set 16 0
  have hP7_s1 : ExecBounded (B := .standard) w L (ram[s15 ← #1]) e14 f1 1 :=
    ExecBounded.const (hfitL.of_le (by omega))
  have hP7_s2 : ExecBounded w L (ram[s13 ← sN - s15]) f1 f2 1 := by
    have h1 : f1.regs sN = n := by wram_simp [f1, he14_N]
    have h2 : f1.regs 15 = 1 := by wram_simp [f1]
    simpa [f2, BinOp.eval, h1, h2] using
      ExecBounded.bin (w := w) (L := L) (f := .sub) (d := 13) (i := sN) (j := 15) (x := f1)
        (by rw [h1, h2]; exact hfitL.of_le (by
          have : n ≤ n * r := Nat.le_mul_of_pos_right n hr
          simp only [BinOp.eval]; omega))
  have hP7_s3 : ExecBounded w L (ram[sStep ← s13 / sKF]) f2 f3 1 := by
    have h1 : f2.regs 13 = n - 1 := by wram_simp [f2]
    have h2 : f2.regs sKF = k := by wram_simp [f2, f1, he14_K]
    simpa [f3, BinOp.eval, h1, h2, q] using
      ExecBounded.bin (w := w) (L := L) (f := .div) (d := sStep) (i := 13) (j := sKF) (x := f2)
        (by rw [h1, h2]; exact hfitL.of_le (by
          have : n ≤ n * r := Nat.le_mul_of_pos_right n hr
          simp only [BinOp.eval]; exact (Nat.div_le_self _ _).trans (by omega)))
  have hP7_s4 : ExecBounded (B := .standard) w L (ram[s3 ← sBaseBF]) f3 f4 1 := by
    have h1 : f3.regs sBaseBF = baseBF := by wram_simp [f3, f2, f1, he14_BF_r]
    simpa [f4, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
      (d := 3) (s := sBaseBF) (x := f3)
  have hP7_s5 : ExecBounded w L (ram[s5 ← sKF * s5]) f4 f5 1 := by
    have h1 : f4.regs sKF = k := by wram_simp [f4, f3, f2, f1, he14_K]
    have h2 : f4.regs 5 = 2 * r := by wram_simp [f4, f3, f2, f1, he14_5]
    have hmul : k * (2 * r) = 2 * (k * r) := by ring
    simpa [f5, BinOp.eval, h1, h2, hmul] using
      ExecBounded.bin (w := w) (L := L) (f := .mul) (d := 5) (i := sKF) (j := 5) (x := f4)
        (by rw [h1, h2]; exact hfitL.of_le (by
          simp only [BinOp.eval, hmul]
          have : 2 * (k * r) = 2 * k * r := by ring
          omega))
  have hP7_s6 : ExecBounded (B := .standard) w L (ram[s7 ← sVF]) f5 f6 1 := by
    have h1 : f5.regs sVF = 2 ^ (2 * (k * r)) := by
      have hmul : 2 * k * r = 2 * (k * r) := by ring
      rw [← hmul]; wram_simp [f5, f4, f3, f2, f1, he14_VF]
    simpa [f6, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
      (d := 7) (s := sVF) (x := f5)
  have hP7_s7 : ExecBounded (B := .standard) w L (ram[s16 ← #0]) f6 f7 1 :=
    ExecBounded.const (fits_zero w)
  have hkr_pos : 1 ≤ k * r := Nat.mul_pos hk1 hr
  have hq_rad_le : m₀ + q * (k * r) ≤ m₀ + n * r := by
    have hqk : q * k ≤ n := by
      have := Nat.div_mul_le_self (n - 1) k
      dsimp [q]; omega
    have h1 := Nat.mul_le_mul_right r hqk
    have : q * (k * r) = q * k * r := by ring
    omega
  obtain ⟨f8, hf8_exec, hf8_Win, hf8_pair, hf8_Bg, hf8_Len, hf8_Mod, hf8_Keep⟩ :=
    walkLoop_execBounded (w := w) (L := L) (R := k * r) (tableBase := baseBF)
      (winA := winA) (winB := winB) (maxWinLen := maxWinLen) (steps := q) (m := m₀)
      (h := ruleFold H.rule k) (X₀ := H.init) (bg₀ := bg₀) (x := f7)
      hkr_pos hinit he14_BF
      (by
        have hcur : f7.regs sWinCur = winA := by
          wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_WinCur]
        rw [hcur]; exact he14_Win0)
      (Or.inl ⟨by wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_WinCur],
        by wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_WinNxt]⟩)
      (by dsimp [maxWinLen]; omega) (by dsimp [winB, stride]; omega)
      (by have : 2 ^ (2 * (k * r)) = 2 ^ (2 * k * r) := by congr 1; ring
          rw [this]; dsimp [winA, outA]; omega)
      (by have : 2 ^ (2 * (k * r)) = 2 ^ (2 * k * r) := by congr 1; ring
          rw [this]; dsimp [baseBF, buf1Base, buf0Base, baseBH]; omega)
      hL_winB hfitL
      (by wram_simp [f7, f6, f5, f4]) (by wram_simp [f7, f6, f5]) (by wram_simp [f7, f6])
      (by wram_simp [f7])
      (by wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_Bg])
      (by wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_WinLen])
      (by wram_simp [f7, f6, f5, f4, f3])
  have hP7 : ExecBounded w L phase7 e14 f8 ((n / k) * (28 * (m₀ + n * r) + 42) + 9) := by
    rw [phase7_eq_seq]
    refine (hP7_s1.seq (hP7_s2.seq (hP7_s3.seq (hP7_s4.seq (hP7_s5.seq (hP7_s6.seq
      (hP7_s7.seq hf8_exec))))))).mono ?_
    have hq_le : q ≤ n / k := Nat.div_le_div_right (Nat.sub_le n 1)
    have h1 : q * (28 * (m₀ + q * (k * r)) + 42) ≤ (n / k) * (28 * (m₀ + n * r) + 42) :=
      Nat.mul_le_mul hq_le (by omega)
    omega
  have hfold_iter : ∀ t : ℕ, (globalUpdate (ruleFold H.rule k))^[t] H.init = H.evolve (t * k) := by
    intro t
    induction t with
    | zero => rw [Nat.zero_mul, CellularAutomaton.evolve_zero]; rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, globalUpdate_ruleFold,
        show (t + 1) * k = k + t * k by ring, CellularAutomaton.evolve_add]
  have hf8_BH : HoldsDeBruijnGraph baseBH r H.rule f8.mem := by
    intro j hj
    have h2j : 2 * j + 1 < 4 * 2 ^ (2 * r) := by
      have : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by ring
      omega
    have hdisj : ∀ a : ℕ, baseBH ≤ a → a < baseBH + 4 * 2 ^ (2 * r) →
        a ∉ ((Block.mk winA maxWinLen).footprint ∪ (Block.mk winB maxWinLen).footprint) := by
      intro a ha1 ha2 hm
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at hm
      rcases hm with hm | hm <;> dsimp [winB, winA, outA, baseBF, buf1Base, buf0Base] at hm <;>
        omega
    rw [hf8_Mod _ (hdisj _ (by omega) (by omega)), hf8_Mod _ (hdisj _ (by omega) (by omega))]
    exact he14_BH j hj
  -- Phase 8
  let g1 := f8.set 15 1
  let g2 := g1.set 13 (n - 1)
  let g3 := g2.set sStep rem
  let g4 := g3.set 3 baseBH
  let g5 := g4.set 5 (2 * r)
  let g6 := g5.set 7 (2 ^ (2 * r))
  let g7 := g6.set 16 0
  have hf8_N : f8.regs sN = n := by
    rw [hf8_Keep sN (by simp)]; wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_N]
  have hf8_R : f8.regs sR = r := by
    rw [hf8_Keep sR (by simp)]; wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_R]
  have hf8_K : f8.regs sKF = k := by
    rw [hf8_Keep sKF (by simp)]; wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_K]
  have hf8_BH_r : f8.regs sBaseBH = baseBH := by
    rw [hf8_Keep sBaseBH (by simp)]; wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_BH_r]
  have hf8_VH : f8.regs sVH = 2 ^ (2 * r) := by
    rw [hf8_Keep sVH (by simp)]; wram_simp [f7, f6, f5, f4, f3, f2, f1, he14_VH]
  have hP8_s1 : ExecBounded (B := .standard) w L (ram[s15 ← #1]) f8 g1 1 :=
    ExecBounded.const (hfitL.of_le (by omega))
  have hP8_s2 : ExecBounded w L (ram[s13 ← sN - s15]) g1 g2 1 := by
    have h1 : g1.regs sN = n := by wram_simp [g1, hf8_N]
    have h2 : g1.regs 15 = 1 := by wram_simp [g1]
    simpa [g2, BinOp.eval, h1, h2] using
      ExecBounded.bin (w := w) (L := L) (f := .sub) (d := 13) (i := sN) (j := 15) (x := g1)
        (by rw [h1, h2]; exact hfitL.of_le (by
          have : n ≤ n * r := Nat.le_mul_of_pos_right n hr
          simp only [BinOp.eval]; omega))
  have hP8_s3 : ExecBounded w L (ram[sStep ← s13 % sKF]) g2 g3 1 := by
    have h1 : g2.regs 13 = n - 1 := by wram_simp [g2]
    have h2 : g2.regs sKF = k := by wram_simp [g2, g1, hf8_K]
    simpa [g3, BinOp.eval, h1, h2, rem] using
      ExecBounded.bin (w := w) (L := L) (f := .mod) (d := sStep) (i := 13) (j := sKF) (x := g2)
        (by rw [h1, h2]; exact hfitL.of_le (by
          have : n ≤ n * r := Nat.le_mul_of_pos_right n hr
          simp only [BinOp.eval]; exact (Nat.mod_le _ _).trans (by omega)))
  have hP8_s4 : ExecBounded (B := .standard) w L (ram[s3 ← sBaseBH]) g3 g4 1 := by
    have h1 : g3.regs sBaseBH = baseBH := by wram_simp [g3, g2, g1, hf8_BH_r]
    simpa [g4, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
      (d := 3) (s := sBaseBH) (x := g3)
  have hP8_s5 : ExecBounded w L (ram[s5 ← sR + sR]) g4 g5 1 := by
    have h1 : g4.regs sR = r := by wram_simp [g4, g3, g2, g1, hf8_R]
    simpa [g5, BinOp.eval, h1, two_mul] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 5) (i := sR) (j := sR) (x := g4)
        (by rw [h1]; exact hfitL.of_le (by
          have : r ≤ n * r := Nat.le_mul_of_pos_left r hn
          simp only [BinOp.eval]; omega))
  have hP8_s6 : ExecBounded (B := .standard) w L (ram[s7 ← sVH]) g5 g6 1 := by
    have h1 : g5.regs sVH = 2 ^ (2 * r) := by wram_simp [g5, g4, g3, g2, g1, hf8_VH]
    simpa [g6, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
      (d := 7) (s := sVH) (x := g5)
  have hP8_s7 : ExecBounded (B := .standard) w L (ram[s16 ← #0]) g6 g7 1 :=
    ExecBounded.const (fits_zero w)
  have hX_qk : (H.evolve (q * k)).HasFiniteSupportRadius (m₀ + q * (k * r))
      (backgroundAt H.rule bg₀ (q * k)) := by
    have := evolve_hasFiniteSupportRadius H hinit (q * k)
    have hmul : q * (k * r) = q * k * r := by ring
    rw [hmul]; exact this
  have hrem_rad : m₀ + q * (k * r) + rem * r = m₀ + (n - 1) * r := by
    have : q * (k * r) + rem * r = (q * k + rem) * r := by ring
    rw [Nat.add_assoc, this, hq_mul]
  obtain ⟨g8, hg8_exec, hg8_Win, hg8_pair, hg8_Bg, hg8_Len, _, _⟩ :=
    walkLoop_execBounded (w := w) (L := L) (R := r) (tableBase := baseBH)
      (winA := winA) (winB := winB) (maxWinLen := maxWinLen) (steps := rem)
      (m := m₀ + q * (k * r)) (h := H.rule) (X₀ := H.evolve (q * k))
      (bg₀ := backgroundAt H.rule bg₀ (q * k)) (x := g7)
      hr hX_qk hf8_BH
      (by have hcur : g7.regs sWinCur = f8.regs sWinCur := by wram_simp [g7, g6, g5, g4, g3, g2, g1]
          rw [hcur, ← hfold_iter q]; exact hf8_Win)
      (by have hcur : g7.regs sWinCur = f8.regs sWinCur := by wram_simp [g7, g6, g5, g4, g3, g2, g1]
          have hnxt : g7.regs sWinNxt = f8.regs sWinNxt := by wram_simp [g7, g6, g5, g4, g3, g2, g1]
          rw [hcur, hnxt]; exact hf8_pair)
      (by dsimp [maxWinLen]; rw [hrem_rad]; have := Nat.mul_le_mul_right r (Nat.sub_le n 1); omega)
      (by dsimp [winB, stride]; omega)
      (by dsimp [winA, outA, baseBF, buf1Base, buf0Base]; omega)
      (by dsimp [baseBH]; omega)
      hL_winB hfitL
      (by wram_simp [g7, g6, g5, g4]) (by wram_simp [g7, g6, g5]) (by wram_simp [g7, g6])
      (by wram_simp [g7])
      (by have hbg : g7.regs sBg = f8.regs sBg := by wram_simp [g7, g6, g5, g4, g3, g2, g1]
          rw [hbg, hf8_Bg, backgroundAt_ruleFold])
      (by have hlen : g7.regs sWinLen = f8.regs sWinLen := by wram_simp [g7, g6, g5, g4, g3, g2, g1]
          rw [hlen, hf8_Len])
      (by wram_simp [g7, g6, g5, g4, g3])
  have hP8 : ExecBounded w L phase8 f8 g8 (k * (28 * (m₀ + n * r) + 24 * r + 42) + 9) := by
    rw [phase8_eq_seq]
    refine (hP8_s1.seq (hP8_s2.seq (hP8_s3.seq (hP8_s4.seq (hP8_s5.seq (hP8_s6.seq
      (hP8_s7.seq hg8_exec))))))).mono ?_
    have hrem_le : rem ≤ k := le_of_lt (Nat.mod_lt _ hk1)
    have hrad_le : m₀ + q * (k * r) + rem * r ≤ m₀ + n * r := by
      rw [hrem_rad]; have := Nat.mul_le_mul_right r (Nat.sub_le n 1); omega
    have h1 : rem * (28 * (m₀ + q * (k * r) + rem * r) + 42) ≤
        k * (28 * (m₀ + n * r) + 24 * r + 42) :=
      Nat.mul_le_mul hrem_le (by omega)
    omega
  have hconfig_eq : (globalUpdate H.rule)^[rem] (H.evolve (q * k)) = H.configAt n := by
    rw [CellularAutomaton.configAt_eq_evolve_sub, ← hq_mul, Nat.add_comm,
      CellularAutomaton.evolve_add]
  have hbg_eq : backgroundAt H.rule (backgroundAt H.rule bg₀ (q * k)) rem =
      backgroundAt H.rule bg₀ (n - 1) := by
    rw [← backgroundAt_add, Nat.add_comm, hq_mul]
  -- Phase 9
  set mF := m₀ + (n - 1) * r
  set bgF := backgroundAt H.rule bg₀ (n - 1)
  have hg8_cur_ge2 : 2 ≤ g8.regs sWinCur := by
    rcases hg8_pair with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> dsimp [winB, winA, outA] <;> omega
  have hg8_cur_L : g8.regs sWinCur + (2 * mF + 1) ≤ L := by
    have : 2 * mF + 1 ≤ maxWinLen := by
      dsimp [maxWinLen, mF]; have := Nat.mul_le_mul_right r (Nat.sub_le n 1); omega
    rcases hg8_pair with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> omega
  let p1 := g8.set 15 1
  let p2 := p1.set 16 2
  let p3 := p2.set sStep (g8.regs sWinCur - 2)
  let p4 := p3.set 14 (2 * mF + 2)
  let p5 := p4.write (g8.regs sWinCur - 2) (2 * mF + 2)
  let p6 := p5.set 14 (g8.regs sWinCur - 1)
  let p7 := p6.write (g8.regs sWinCur - 1) bgF.toNat
  have hP9_s1 : ExecBounded (B := .standard) w L (ram[s15 ← #1]) g8 p1 1 :=
    ExecBounded.const (hfitL.of_le (by omega))
  have hP9_s2 : ExecBounded (B := .standard) w L (ram[s16 ← #2]) p1 p2 1 :=
    ExecBounded.const (hfitL.of_le (by omega))
  have hP9_s3 : ExecBounded w L (ram[sStep ← sWinCur - s16]) p2 p3 1 := by
    have h1 : p2.regs sWinCur = g8.regs sWinCur := by wram_simp [p2, p1]
    have h2 : p2.regs 16 = 2 := by wram_simp [p2]
    simpa [p3, BinOp.eval, h1, h2] using
      ExecBounded.bin (w := w) (L := L) (f := .sub) (d := sStep) (i := sWinCur) (j := 16) (x := p2)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP9_s4 : ExecBounded w L (ram[s14 ← sWinLen + s15]) p3 p4 1 := by
    have h1 : p3.regs sWinLen = 2 * mF + 1 := by
      rw [show p3.regs sWinLen = g8.regs sWinLen by wram_simp [p3, p2, p1], hg8_Len, hrem_rad]
    have h2 : p3.regs 15 = 1 := by wram_simp [p3, p2, p1]
    simpa [p4, BinOp.eval, h1, h2] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := 14) (i := sWinLen) (j := 15) (x := p3)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP9_s5 : ExecBounded (B := .standard) w L (ram[*sStep ← s14]) p4 p5 1 := by
    have h1 : p4.regs sStep = g8.regs sWinCur - 2 := by wram_simp [p4, p3]
    have h2 : p4.regs 14 = 2 * mF + 2 := by wram_simp [p4]
    simpa [p5, h1, h2] using ExecBounded.store (B := .standard) (w := w) (L := L)
      (a := sStep) (s := 14) (x := p4) (by rw [h1]; omega)
  have hP9_s6 : ExecBounded w L (ram[s14 ← sWinCur - s15]) p5 p6 1 := by
    have h1 : p5.regs sWinCur = g8.regs sWinCur := by wram_simp [p5, p4, p3, p2, p1]
    have h2 : p5.regs 15 = 1 := by wram_simp [p5, p4, p3, p2, p1]
    simpa [p6, BinOp.eval, h1, h2] using
      ExecBounded.bin (w := w) (L := L) (f := .sub) (d := 14) (i := sWinCur) (j := 15) (x := p5)
        (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hP9_s7 : ExecBounded (B := .standard) w L (ram[*s14 ← sBg]) p6 p7 1 := by
    have h1 : p6.regs 14 = g8.regs sWinCur - 1 := by wram_simp [p6]
    have h2 : p6.regs sBg = bgF.toNat := by
      rw [show p6.regs sBg = g8.regs sBg by wram_simp [p6, p5, p4, p3, p2, p1], hg8_Bg, hbg_eq]
    simpa [p7, h1, h2] using ExecBounded.store (B := .standard) (w := w) (L := L)
      (a := 14) (s := sBg) (x := p6) (by rw [h1]; omega)
  have hP9 : ExecBounded w L phase9 g8 p7 7 := by
    rw [phase9_eq_seq]
    exact hP9_s1.seq (hP9_s2.seq (hP9_s3.seq (hP9_s4.seq (hP9_s5.seq (hP9_s6.seq hP9_s7)))))
  have hp7_win : HoldsActiveWindow (p7.regs sWinCur) mF (H.configAt n) p7.mem := by
    have hcur : p7.regs sWinCur = g8.regs sWinCur := by wram_simp [p7, p6, p5, p4, p3, p2, p1]
    rw [hcur]
    intro t ht
    have hne1 : g8.regs sWinCur + t ≠ g8.regs sWinCur - 1 := by omega
    have hne2 : g8.regs sWinCur + t ≠ g8.regs sWinCur - 2 := by omega
    simp only [p7, p6, p5, p4, Data.set_mem, Data.write_mem,
      Function.update_of_ne hne1, Function.update_of_ne hne2]
    have := hg8_Win t (by omega)
    rw [hrem_rad, hconfig_eq] at this
    exact this
  have hp7_bg : p7.regs sBg = bgF.toNat := by
    rw [show p7.regs sBg = g8.regs sBg by wram_simp [p7, p6, p5, p4, p3, p2, p1], hg8_Bg, hbg_eq]
  have hp7_out : outputList p7.mem (p7.regs sStep) = encodeConfig mF bgF (H.configAt n) := by
    have hstep_r : p7.regs sStep = g8.regs sWinCur - 2 := by wram_simp [p7, p6, p5, p4, p3]
    rw [hstep_r, outputList_eq_iff]
    refine ⟨?_, ?_⟩
    · have hne : g8.regs sWinCur - 2 ≠ g8.regs sWinCur - 1 := by omega
      rw [encodeConfig_length]
      simp only [p7, p6, p5, Data.write_mem, Data.set_mem, Function.update_of_ne hne,
        Function.update_self]
    · intro i
      change p7.mem (g8.regs sWinCur - 2 + 1 + i.val) = (encodeConfig mF bgF (H.configAt n))[i.val]
      rcases i with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        have ha : g8.regs sWinCur - 2 + 1 + 0 = g8.regs sWinCur - 1 := by omega
        rw [ha, encodeConfig_getElem_zero]
        simp only [p7, Data.write_mem, Function.update_self]
      | succ t =>
        have ht : t < 2 * mF + 1 := by
          have hlt : t + 1 < 2 * mF + 2 := by
            simpa only [Block.mk, encodeConfig_length] using hidx
          omega
        have ha : g8.regs sWinCur - 2 + 1 + (t + 1) = g8.regs sWinCur + t := by omega
        rw [ha, encodeConfig_getElem_succ mF bgF (H.configAt n) t ht, Config.activeWindow_apply]
        have hcur : p7.regs sWinCur = g8.regs sWinCur := by wram_simp [p7, p6, p5, p4, p3, p2, p1]
        have := hp7_win t ht
        rw [hcur] at this
        exact this
  have hp7_step_bound : p7.regs sStep + (2 * mF + 2) ≤ L := by
    have hstep_r : p7.regs sStep = g8.regs sWinCur - 2 := by wram_simp [p7, p6, p5, p4, p3]
    rw [hstep_r]; omega
  exact ⟨f8, g8, p7, hP7, hP8, hP9, hp7_out, hp7_win, hp7_bg, hp7_step_bound⟩

/-- Main execution theorem for `FastSim.code`: given any CA `H` of radius `r ≥ 1`, initial
finite-support parameters `(m₀, bg₀)`, and generation `n ≥ 1`, running `FastSim.code` from
`Data.init (encodeSimInput H m₀ bg₀ n)` at word width `w` with `Fits w (wordBound r m₀ n)`
halts within `timeBound r m₀ n` instructions, accesses only memory addresses `< memBound r m₀ n`,
and produces the exact canonical encoding `encodeConfig (m₀ + (n - 1) * r) bg_n (H.configAt n)` as
`outputList y.mem (y.regs sStep)`. -/
theorem execBounded (H : CellularAutomaton) {m₀ n w : ℕ} {bg₀ : Bool}
    (hr : 1 ≤ H.radius) (hn : 1 ≤ n)
    (hinit : H.init.HasFiniteSupportRadius m₀ bg₀)
    (hfit : Fits w (wordBound H.radius m₀ n)) :
    ∃ y : Data 32,
      ExecBounded w (memBound H.radius m₀ n) code
        (Data.init (encodeSimInput H m₀ bg₀ n)) y (timeBound H.radius m₀ n) ∧
      outputList y.mem (y.regs sStep) =
        encodeConfig (m₀ + (n - 1) * H.radius) (backgroundAt H.rule bg₀ (n - 1)) (H.configAt n) ∧
      HoldsActiveWindow (y.regs sWinCur) (m₀ + (n - 1) * H.radius) (H.configAt n) y.mem ∧
      y.regs sBg = (backgroundAt H.rule bg₀ (n - 1)).toNat ∧
      y.regs sStep + (2 * (m₀ + (n - 1) * H.radius) + 2) ≤ memBound H.radius m₀ n := by
  obtain ⟨a8, b1, c13, hP1, hP2, hP3, hc13_mem, hc13_N, hc13_R, hc13_M0, hc13_Bg, hc13_K, hc13_2R,
    hc13_VH, hc13_Mod, hc13_VF, hc13_0, hc13_1, hc13_2, hc13_BH, hc13_BF, hc13_WinLen⟩ :=
    exec_phases123 H hr hfit
  obtain ⟨d2, d4, hP4, hP5, hd4_BH, hd4_BF, hd4_Win0, hd4_N, hd4_R, hd4_M0, hd4_Bg, hd4_K, hd4_VH,
    hd4_VF, hd4_BH_r, hd4_BF_r, hd4_WinLen, hd4_0, hd4_5, hd4_6⟩ :=
    exec_phases45 H hr hfit hc13_mem hc13_N hc13_R hc13_M0 hc13_Bg hc13_K hc13_2R hc13_VH
      hc13_Mod hc13_VF hc13_0 hc13_1 hc13_2 hc13_BH hc13_BF hc13_WinLen
  obtain ⟨e14, hP6, he14_Win0, he14_BH, he14_BF, he14_N, he14_R, _, he14_Bg, he14_K, he14_VH,
    he14_VF, he14_BH_r, he14_BF_r, he14_WinLen, he14_WinCur, he14_WinNxt, he14_5⟩ :=
    exec_phase6 H hfit hd4_BH hd4_BF hd4_Win0 hd4_N hd4_R hd4_M0 hd4_Bg hd4_K hd4_VH hd4_VF
      hd4_BH_r hd4_BF_r hd4_WinLen hd4_0 hd4_5 hd4_6
  obtain ⟨f8, g8, p7, hP7, hP8, hP9, hp7_out, hp7_win, hp7_bg, hp7_step⟩ :=
    exec_phases789 H hr hn hinit hfit he14_Win0 he14_BH he14_BF he14_N he14_R he14_Bg he14_K
      he14_VH he14_VF he14_BH_r he14_BF_r he14_WinLen he14_WinCur he14_WinNxt he14_5
  have hfull : ExecBounded w (memBound H.radius m₀ n) code
      (Data.init (encodeSimInput H m₀ bg₀ n)) p7 (timeBound H.radius m₀ n) := by
    rw [code_eq_seq]
    exact (hP1.seq (hP2.seq (hP3.seq (hP4.seq (hP5.seq (hP6.seq (hP7.seq (hP8.seq hP9)))))))).mono
      (by
        rw [timeBound_eq_sum]
        have hq_le := Nat.mul_le_mul_left (n / optimalK H.radius n)
          (show 28 * (m₀ + n * H.radius) + 42 ≤ 28 * (m₀ + n * H.radius) + 46 by omega)
        have hr_le := Nat.mul_le_mul_left (optimalK H.radius n)
          (show 28 * (m₀ + n * H.radius) + 24 * H.radius + 42 ≤
            28 * (m₀ + n * H.radius) + 24 * H.radius + 46 by omega)
        omega)
  exact ⟨p7, hfull, hp7_out, hp7_win, hp7_bg, hp7_step⟩

end FastSim

/-! ## Asymptotic Bounds for `FastSim.timeBound`, `memBound`, and `wordBound` -/

/-- `FastSim.timeBound r m₀ n` is `O(n² / log n)` for any fixed `r ≥ 1` and `m₀`. -/
theorem isBigO_fastSim_timeBound {r : ℕ} (hr : 1 ≤ r) (m₀ : ℕ) :
    (fun n : ℕ => (FastSim.timeBound r m₀ n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
  have hrpos : 0 < r := hr
  set A : ℕ := 2 * (26 * r + 64 * r + 46)
  set B : ℕ := 28 * r + 28 * m₀ + 46
  set C : ℕ := 28 * r + 28 * m₀ + 24 * r + 65
  set D : ℕ := 2 ^ (2 * r + 1) * (26 * r + 64 * r + 46) + 14 * m₀ + 160
  have hbase := isBigO_fastSim_time hrpos A B C D
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hbase
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul, Real.norm_natCast, Real.norm_natCast]
  have hle : FastSim.timeBound r m₀ n ≤
      A * optimalK r n ^ 2 * 2 ^ (2 * optimalK r n * r) +
      B * ((n / optimalK r n + 1) * n) +
      C * (optimalK r n * n) + D := by
    set k := optimalK r n
    have hk1 : 1 ≤ k := optimalK_pos r n
    have h2pow : 2 ^ (2 * k * r + 1) = 2 * 2 ^ (2 * k * r) := by ring
    have hk_le_k2 : k ≤ k ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) k
    have h1_le_k2 : 1 ≤ k ^ 2 := by nlinarith
    have hfold_le : 2 ^ (2 * k * r + 1) * (26 * r * k ^ 2 + 64 * r * k + 46) ≤
        A * k ^ 2 * 2 ^ (2 * k * r) := by
      rw [h2pow]
      have hinner : 26 * r * k ^ 2 + 64 * r * k + 46 ≤ (26 * r + 64 * r + 46) * k ^ 2 := by
        nlinarith
      have hmul := Nat.mul_le_mul_left (2 * 2 ^ (2 * k * r)) hinner
      calc 2 * 2 ^ (2 * k * r) * (26 * r * k ^ 2 + 64 * r * k + 46)
          ≤ 2 * 2 ^ (2 * k * r) * ((26 * r + 64 * r + 46) * k ^ 2) := hmul
        _ = A * k ^ 2 * 2 ^ (2 * k * r) := by dsimp [A]; ring
    have hq_le : (n / k) * (28 * (m₀ + n * r) + 46) ≤ B * ((n / k + 1) * n) := by
      have h1 : 28 * (m₀ + n * r) + 46 ≤ B * n := by dsimp [B]; nlinarith
      calc (n / k) * (28 * (m₀ + n * r) + 46)
          ≤ (n / k) * (B * n) := Nat.mul_le_mul_left _ h1
        _ ≤ (n / k + 1) * (B * n) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = B * ((n / k + 1) * n) := by ring
    have hrem_le : 9 * k + k * (28 * (m₀ + n * r) + 24 * r + 46) ≤ C * (k * n) := by
      have h1 : 9 + (28 * (m₀ + n * r) + 24 * r + 46) ≤ C * n := by dsimp [C]; nlinarith
      calc 9 * k + k * (28 * (m₀ + n * r) + 24 * r + 46)
          = k * (9 + (28 * (m₀ + n * r) + 24 * r + 46)) := by ring
        _ ≤ k * (C * n) := Nat.mul_le_mul_left _ h1
        _ = C * (k * n) := by ring
    rw [FastSim.timeBound_eq_sum]
    dsimp only [D]
    dsimp only [k] at hfold_le hq_le hrem_le ⊢
    omega
  exact_mod_cast hle

/-- `FastSim.memBound r m₀ n` is `O(n² / (log n)³)` for any fixed `r ≥ 1` and `m₀`. -/
theorem isBigO_fastSim_memBound {r : ℕ} (hr : 1 ≤ r) (m₀ : ℕ) :
    (fun n : ℕ => (FastSim.memBound r m₀ n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) := by
  have hrpos : 0 < r := hr
  set A : ℕ := 4
  set B : ℕ := 4 * r
  set C : ℕ := 4 * r
  set D : ℕ := 5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * r) + 4 * m₀ + 8
  have hbase := isBigO_fastSim_space hrpos A B C D
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hbase
  filter_upwards with n
  rw [one_mul, Real.norm_natCast, Real.norm_natCast]
  have hle : FastSim.memBound r m₀ n ≤
      A * 2 ^ (2 * optimalK r n * r) + B * n + C * optimalK r n + D := by
    rw [FastSim.memBound_eq_sum]
    dsimp only [A, B, C, D]
    have h1 : 2 * (2 * optimalK r n * r + 1) = 4 * r * optimalK r n + 2 := by ring
    have h2 : 2 * (2 * (m₀ + n * r) + 3) = 4 * r * n + 4 * m₀ + 6 := by ring
    omega
  exact_mod_cast hle

/-- Logarithmic word width schedule `w(n) = ⌊log₂(wordBound r m₀ n)⌋ + 1` is `O(log n)`. -/
theorem isBigO_fastSim_wordWidth {r : ℕ} (hr : 1 ≤ r) (m₀ : ℕ) :
    (fun n : ℕ => ((Nat.log 2 (FastSim.wordBound r m₀ n) + 1 : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  have hwb_le : ∀ᶠ n : ℕ in atTop,
      FastSim.wordBound r m₀ n ≤
        (16 + 8 * 2 ^ (2 * r) + 4 * r + 4 * r) * n ^ 2 := by
    filter_upwards [eventually_ge_atTop (max (2 ^ r)
        (5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * r) + 4 * m₀ + 8 +
         8 * 2 ^ (4 * r) + 2 * r + 10))] with n hn
    have hn_pow : 2 ^ r ≤ n := (le_max_left _ _).trans hn
    have hn_const : 5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * r) + 4 * m₀ + 8 +
        8 * 2 ^ (4 * r) + 2 * r + 10 ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := (Nat.one_le_two_pow).trans hn_pow
    have hpow_le : 2 ^ (2 * optimalK r n * r) ≤ n ^ 2 := by
      have h1 := optimalK_cube_mul_pow_le hn_pow
      have hk1 : 1 ≤ optimalK r n ^ 3 := Nat.one_le_pow 3 _ (optimalK_pos r n)
      exact (Nat.le_mul_of_pos_left _ hk1).trans h1
    have hk_le_n : optimalK r n ≤ n := optimalK_le_self hn1
    have hn_le_n2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
    rw [FastSim.wordBound_eq_add, FastSim.memBound_eq_sum, ChooseK.maxWord_eq_sum]
    have h1 : 2 * (2 * optimalK r n * r + 1) ≤ 4 * r * n ^ 2 + 2 := by
      have := Nat.mul_le_mul_left (4 * r) (hk_le_n.trans hn_le_n2)
      nlinarith
    have h2 : 2 * (2 * (m₀ + n * r) + 3) ≤ 4 * r * n ^ 2 + 4 * m₀ + 6 := by nlinarith
    nlinarith
  rw [isBigO_iff]
  set M : ℕ := 16 + 8 * 2 ^ (2 * r) + 4 * r + 4 * r
  have hM_pos : 0 < M := by dsimp [M]; omega
  refine ⟨(Nat.log 2 M + 5 : ℕ) / Real.log 2 + 1, ?_⟩
  filter_upwards [hwb_le, eventually_ge_atTop 2] with n hn_wb hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hlog_pos.le]
  have hpow_bound : FastSim.wordBound r m₀ n < 2 ^ (Nat.log 2 M + 1 + 2 * (Nat.log 2 n + 1)) := by
    have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two M
    have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have hn2_lt : n ^ 2 < 2 ^ (2 * (Nat.log 2 n + 1)) := by
      have h := Nat.pow_lt_pow_left hn_lt (by decide : 2 ≠ 0)
      simpa [← pow_mul, Nat.mul_comm] using h
    calc FastSim.wordBound r m₀ n ≤ M * n ^ 2 := hn_wb
      _ < 2 ^ (Nat.log 2 M + 1) * 2 ^ (2 * (Nat.log 2 n + 1)) :=
        Nat.mul_lt_mul'' hM_lt hn2_lt
      _ = 2 ^ (Nat.log 2 M + 1 + 2 * (Nat.log 2 n + 1)) := (pow_add 2 _ _).symm
  have hlog_nat : Nat.log 2 (FastSim.wordBound r m₀ n) + 1 ≤
      Nat.log 2 M + 1 + 2 * (Nat.log 2 n + 1) := by
    have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (FastSim.wordBound_pos r m₀ n).ne').mpr hpow_bound
    omega
  have hlog_real : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h1 := Real.log_le_log (by positivity) hpow
    simpa [Real.log_pow] using h1
  have h1_le_log : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [one_le_div hlog2_pos]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hn2)
  have hcast : ((Nat.log 2 (FastSim.wordBound r m₀ n) + 1 : ℕ) : ℝ) ≤
      ((Nat.log 2 M + 5 : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
    have hnat : ((Nat.log 2 (FastSim.wordBound r m₀ n) + 1 : ℕ) : ℝ) ≤
        ((Nat.log 2 M + 3 : ℕ) : ℝ) + 2 * ((Nat.log 2 n : ℕ) : ℝ) := by
      have : Nat.log 2 (FastSim.wordBound r m₀ n) + 1 ≤
          Nat.log 2 M + 3 + 2 * Nat.log 2 n := by omega
      exact_mod_cast this
    have hM5 : ((Nat.log 2 M + 5 : ℕ) : ℝ) = ((Nat.log 2 M + 3 : ℕ) : ℝ) + 2 := by
      push_cast; ring
    rw [hM5]
    nlinarith
  calc ((Nat.log 2 (FastSim.wordBound r m₀ n) + 1 : ℕ) : ℝ)
      ≤ ((Nat.log 2 M + 5 : ℕ) : ℝ) * (Real.log (n : ℝ) / Real.log 2) := hcast
    _ = ((Nat.log 2 M + 5 : ℕ) / Real.log 2) * Real.log (n : ℝ) := by ring
    _ ≤ ((Nat.log 2 M + 5 : ℕ) / Real.log 2 + 1) * Real.log (n : ℝ) := by nlinarith

/-! ## Headline Theorems: Theorem 8 (`thr:faster`) and Corollary 9 (`cor:memUsage`) -/

/-- **Combined Theorem 8 (`thr:faster`) & Corollary 9 (`cor:memUsage`)**: For any 1D cellular
automaton `H` of radius `r ≥ 1` whose initial configuration `X₁` has finite support radius `m₀`
over background `bg₀`, the single uniform Word RAM program `FastSim.code` computes the exact
generation `X_nᴴ` for every `n ≥ 1` simultaneously in:
- `O(n² / log n)` Word RAM instructions (Theorem 8),
- `O(n² / (log n)³)` words of memory (Corollary 9, every `load`/`store` strictly `< L n`),
- at logarithmic word width `w n = O(log n)`. -/
theorem theorem_faster_and_memUsage (H : CellularAutomaton) {m₀ : ℕ} {bg₀ : Bool}
    (hr : 1 ≤ H.radius)
    (hinit : H.init.HasFiniteSupportRadius m₀ bg₀) :
    ∃ (T L w : ℕ → ℕ),
      (fun n : ℕ => (T n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / Real.log (n : ℝ)) ∧
      (fun n : ℕ => (L n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) ∧
      (fun n : ℕ => (w n : ℝ)) =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ y : Data 32,
          ExecBounded (w n) (L n) FastSim.code
            (Data.init (encodeSimInput H m₀ bg₀ n)) y (T n) ∧
          (∃ t : ℕ, t ≤ T n + 1 ∧
            ExecutesList (w n) (FastSim.code.program FastSim.sStep)
              (State.init (encodeSimInput H m₀ bg₀ n))
              (encodeConfig (m₀ + (n - 1) * H.radius)
                (backgroundAt H.rule bg₀ (n - 1)) (H.configAt n)) t) ∧
          outputList y.mem (y.regs FastSim.sStep) =
            encodeConfig (m₀ + (n - 1) * H.radius)
              (backgroundAt H.rule bg₀ (n - 1)) (H.configAt n) ∧
          (H.configAt n).HasFiniteSupportRadius (m₀ + (n - 1) * H.radius)
            (backgroundAt H.rule bg₀ (n - 1)) := by
  refine ⟨FastSim.timeBound H.radius m₀, FastSim.memBound H.radius m₀,
    fun n => Nat.log 2 (FastSim.wordBound H.radius m₀ n) + 1,
    isBigO_fastSim_timeBound hr m₀,
    isBigO_fastSim_memBound hr m₀,
    isBigO_fastSim_wordWidth hr m₀, ?_⟩
  intro n hn
  have hfit : Fits (Nat.log 2 (FastSim.wordBound H.radius m₀ n) + 1)
      (FastSim.wordBound H.radius m₀ n) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two _
  obtain ⟨y, hexec, hout, _, _, hstep_bound⟩ := FastSim.execBounded H hr hn hinit hfit
  have hsup : (H.configAt n).HasFiniteSupportRadius (m₀ + (n - 1) * H.radius)
      (backgroundAt H.rule bg₀ (n - 1)) := configAt_hasFiniteSupportRadius H hinit
  obtain ⟨t, ht_le, ht_exec⟩ := hexec.toExecWithin
  have hout_fit : Fits (Nat.log 2 (FastSim.wordBound H.radius m₀ n) + 1)
      (y.regs FastSim.sStep + (outputList y.mem (y.regs FastSim.sStep)).length) := by
    have hstep_lt : y.regs FastSim.sStep + (outputList y.mem (y.regs FastSim.sStep)).length ≤
        FastSim.memBound H.radius m₀ n := by
      rw [hout, encodeConfig_length]
      exact hstep_bound
    exact hfit.of_le (hstep_lt.trans (FastSim.memBound_le_wordBound H.radius m₀ n))
  refine ⟨y, hexec, ⟨t + 1, by omega, ?_⟩, hout, hsup⟩
  simpa [State.init, hout] using ht_exec.executesList FastSim.sStep hout_fit

/-- **Theorem 8 (`thr:faster`)**: Given a 1D cellular automaton `H` of radius `r ≥ 1` with
eventually-constant initial configuration `X₁`, the `n`-th generation `X_nᴴ` can be computed on a
canonical Word RAM with `O(log n)`-bit words in `O(n² / log n)` instructions. -/
theorem theorem_faster (H : CellularAutomaton) {m₀ : ℕ} {bg₀ : Bool}
    (hr : 1 ≤ H.radius)
    (hinit : H.init.HasFiniteSupportRadius m₀ bg₀) :
    ∃ (T w : ℕ → ℕ),
      (fun n : ℕ => (T n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / Real.log (n : ℝ)) ∧
      (fun n : ℕ => (w n : ℝ)) =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ t : ℕ, t ≤ T n + 1 ∧
          ExecutesList (w n) (FastSim.code.program FastSim.sStep)
            (State.init (encodeSimInput H m₀ bg₀ n))
            (encodeConfig (m₀ + (n - 1) * H.radius)
              (backgroundAt H.rule bg₀ (n - 1)) (H.configAt n)) t := by
  obtain ⟨T, L, w, hT, _, hw, hrun⟩ := theorem_faster_and_memUsage H hr hinit
  exact ⟨T, w, hT, hw, fun n hn => (hrun n hn).choose_spec.2.1⟩

/-- **Corollary 9 (`cor:memUsage`)**: The fast simulation algorithm `FastSim.code` uses only
`O(n² / (log n)³)` words of memory (every `load` and `store` accesses an address strictly below
`L n = O(n² / (log n)³)`). -/
theorem corollary_memUsage (H : CellularAutomaton) {m₀ : ℕ} {bg₀ : Bool}
    (hr : 1 ≤ H.radius)
    (hinit : H.init.HasFiniteSupportRadius m₀ bg₀) :
    ∃ (T L w : ℕ → ℕ),
      (fun n : ℕ => (L n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) ∧
      (fun n : ℕ => (w n : ℝ)) =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ y : Data 32,
          ExecBounded (w n) (L n) FastSim.code
            (Data.init (encodeSimInput H m₀ bg₀ n)) y (T n) ∧
          outputList y.mem (y.regs FastSim.sStep) =
            encodeConfig (m₀ + (n - 1) * H.radius)
              (backgroundAt H.rule bg₀ (n - 1)) (H.configAt n) := by
  obtain ⟨T, L, w, _, hL, hw, hrun⟩ := theorem_faster_and_memUsage H hr hinit
  exact ⟨T, L, w, hL, hw, fun n hn => by
    obtain ⟨y, he, _, ho, _⟩ := hrun n hn
    exact ⟨y, he, ho⟩⟩

/-! ## Non-Vacuity Witnesses on Rule 30 and Rule 150 -/

/-- Non-vacuity witness: Rule 30 with simple seed satisfies all hypotheses of Theorem 8 and
Corollary 9, yielding a concrete `O(n² / log n)`-time, `O(n² / (log n)³)`-space Word RAM
simulation. -/
theorem rule30_fastSim_nonvacuity :
    ∃ (T L w : ℕ → ℕ),
      (fun n : ℕ => (T n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / Real.log (n : ℝ)) ∧
      (fun n : ℕ => (L n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) ∧
      (fun n : ℕ => (w n : ℝ)) =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ y : Data 32,
          ExecBounded (w n) (L n) FastSim.code
            (Data.init (encodeSimInput rule30CA 0 false n)) y (T n) ∧
          outputList y.mem (y.regs FastSim.sStep) =
            encodeConfig (0 + (n - 1) * rule30CA.radius)
              (backgroundAt rule30CA.rule false (n - 1)) (rule30CA.configAt n) := by
  obtain ⟨T, L, w, hT, hL, hw, hrun⟩ :=
    theorem_faster_and_memUsage rule30CA (m₀ := 0) (bg₀ := false) (by decide)
      simpleSeed_hasFiniteSupportRadius
  exact ⟨T, L, w, hT, hL, hw, fun n hn => by
    obtain ⟨y, he, _, ho, _⟩ := hrun n hn
    exact ⟨y, he, ho⟩⟩

/-- Non-vacuity witness: Rule 150 with simple seed satisfies all hypotheses of Theorem 8 and
Corollary 9. -/
theorem rule150_fastSim_nonvacuity :
    ∃ (T L w : ℕ → ℕ),
      (fun n : ℕ => (T n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / Real.log (n : ℝ)) ∧
      (fun n : ℕ => (L n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3) ∧
      (fun n : ℕ => (w n : ℝ)) =O[atTop] (fun n : ℕ => Real.log (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ y : Data 32,
          ExecBounded (w n) (L n) FastSim.code
            (Data.init (encodeSimInput rule150CA 0 false n)) y (T n) ∧
          outputList y.mem (y.regs FastSim.sStep) =
            encodeConfig (0 + (n - 1) * rule150CA.radius)
              (backgroundAt rule150CA.rule false (n - 1)) (rule150CA.configAt n) := by
  obtain ⟨T, L, w, hT, hL, hw, hrun⟩ :=
    theorem_faster_and_memUsage rule150CA (m₀ := 0) (bg₀ := false) (by decide)
      simpleSeed_hasFiniteSupportRadius
  exact ⟨T, L, w, hT, hL, hw, fun n hn => by
    obtain ⟨y, he, _, ho, _⟩ := hrun n hn
    exact ⟨y, he, ho⟩⟩

end Papers.arxiv_2409_07065
