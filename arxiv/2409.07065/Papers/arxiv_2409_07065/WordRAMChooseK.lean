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
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2409_07065.Asymptotics

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word RAM Subroutine `ChooseK`: Computing Optimal Self-Composition Depth

This module implements and verifies the register-only `Cslib.WordRAM` subroutine `ChooseK.code`
that computes the canonical integer optimal self-composition depth `optimalK r n` (and powers of 2
`2^{2r}`, `2^{2r+1}`, `2^{2kr}`) in `O(log n)` instructions and `0` memory cells.
-/

public section

namespace Papers.arxiv_2409_07065

open Cslib.WordRAM

namespace ChooseK

/-- Input target generation `n`. -/
abbrev rN : Fin 12 := 0
/-- Input base radius `r ≥ 1`. -/
abbrev rR : Fin 12 := 1
/-- Output self-composition depth `k = optimalK r n`. -/
abbrev rK : Fin 12 := 2
/-- Output `2 * r`. -/
abbrev rTwoR : Fin 12 := 3
/-- Output `2^{2r}`. -/
abbrev rVH : Fin 12 := 4
/-- Output `2^{2r + 1}`. -/
abbrev rModH : Fin 12 := 5
/-- Output `2^{2kr}`. -/
abbrev rV : Fin 12 := 6
/-- Internal `n² + 1`. -/
abbrev rN2S : Fin 12 := 7
/-- Internal candidate `k + 1`. -/
abbrev rNextK : Fin 12 := 8
/-- Internal candidate `2^{2(k+1)r}`. -/
abbrev rNextP : Fin 12 := 9
/-- Internal product `(k + 1)³ * 2^{2(k+1)r}`. -/
abbrev rProd : Fin 12 := 10
/-- Constant `1`. -/
abbrev rOne : Fin 12 := 11

/-- Compute `(rK + 1)³ * (rV * rVH)` into `rProd`. -/
@[expose] def computeProd : Code .standard 12 :=
  ram[
    rNextK ← rK + rOne;
    rNextP ← rV * rVH;
    rProd ← rNextK * rNextK;
    rProd ← rProd * rNextK;
    rProd ← rProd * rNextP
  ]

/-- Register-only subroutine computing `rK = optimalK r n` and `rV = 2^{2kr}` in `O(log n)`
steps. -/
@[expose] def code : Code .standard 12 :=
  ram[
    rOne ← #1;
    rTwoR ← rR + rR;
    rVH ← rOne <<< rTwoR;
    rModH ← rVH + rVH;
    rK ← #1;
    rV ← rVH;
    rN2S ← rN * rN;
    rN2S ← rN2S + rOne;
    ⟪computeProd⟫;
    while rProd < rN2S do [
      rK ← rNextK;
      rV ← rNextP;
      ⟪computeProd⟫
    ]
  ]

/-- Upper bound for all intermediate register values during `ChooseK.code`. -/
@[expose] def maxWord (r n : ℕ) : ℕ :=
  8 * 2 ^ (4 * r) + 8 * 2 ^ (2 * r) * n ^ 2 + n ^ 2 + 2 * r + 2

theorem maxWord_eq_sum (r n : ℕ) :
    maxWord r n = 8 * 2 ^ (4 * r) + 8 * 2 ^ (2 * r) * n ^ 2 + n ^ 2 + 2 * r + 2 := rfl

private theorem exec_computeProd {w L r n k : ℕ} {x : Data 12}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hle : k ≤ optimalK r n)
    (hfit : Fits w (maxWord r n))
    (hrK : x.regs rK = k)
    (hrV : x.regs rV = 2 ^ (2 * k * r))
    (hrVH : x.regs rVH = 2 ^ (2 * r))
    (hrOne : x.regs rOne = 1) :
    let y := (((((x.set rNextK (k + 1)).set rNextP (2 ^ (2 * (k + 1) * r))).set
      rProd ((k + 1) ^ 2)).set rProd ((k + 1) ^ 3)).set
      rProd ((k + 1) ^ 3 * 2 ^ (2 * (k + 1) * r)))
    ExecBounded w L computeProd x y 5 := by
  have hprod_le : (k + 1) ^ 3 * 2 ^ (2 * (k + 1) * r) ≤ maxWord r n := by
    have hk3 : (k + 1) ^ 3 ≤ 8 * k ^ 3 := by
      have : k + 1 ≤ 2 * k := by omega
      calc (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 8 * k ^ 3 := by ring
    have hpow : 2 ^ (2 * (k + 1) * r) = 2 ^ (2 * k * r) * 2 ^ (2 * r) := by
      rw [← pow_add]; congr 1; ring
    by_cases hn : 2 ^ r ≤ n
    · have hopt := optimalK_cube_mul_pow_le hn
      have hk_cube : k ^ 3 * 2 ^ (2 * k * r) ≤ n ^ 2 :=
        (Nat.mul_le_mul (Nat.pow_le_pow_left hle 3)
          (Nat.pow_le_pow_right (by decide) (by
            have := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hle); omega))).trans hopt
      have h1 : (k + 1) ^ 3 * 2 ^ (2 * (k + 1) * r) ≤
          8 * 2 ^ (2 * r) * (k ^ 3 * 2 ^ (2 * k * r)) := by
        rw [hpow]
        calc (k + 1) ^ 3 * (2 ^ (2 * k * r) * 2 ^ (2 * r))
            ≤ (8 * k ^ 3) * (2 ^ (2 * k * r) * 2 ^ (2 * r)) :=
              Nat.mul_le_mul_right _ hk3
          _ = 8 * 2 ^ (2 * r) * (k ^ 3 * 2 ^ (2 * k * r)) := by ring
      have h2 : 8 * 2 ^ (2 * r) * (k ^ 3 * 2 ^ (2 * k * r)) ≤ 8 * 2 ^ (2 * r) * n ^ 2 :=
        Nat.mul_le_mul_left _ hk_cube
      dsimp only [maxWord]; omega
    · have hopt1 : optimalK r n = 1 := optimalK_eq_one_of_lt_two_pow (not_le.mp hn)
      have hk1 : k = 1 := by omega
      subst hk1
      have : (1 + 1) ^ 3 * 2 ^ (2 * (1 + 1) * r) = 8 * 2 ^ (4 * r) := by
        have : 2 * (1 + 1) * r = 4 * r := by ring
        rw [this]; norm_num
      dsimp only [maxWord]; omega
  have h1_le : k + 1 ≤ maxWord r n := by
    have : k + 1 ≤ (k + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (k + 1)
    have := Nat.le_mul_of_pos_right ((k + 1) ^ 3) (Nat.two_pow_pos (2 * (k + 1) * r))
    omega
  have h2_le : 2 ^ (2 * (k + 1) * r) ≤ maxWord r n := by
    have : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow 3 (k + 1) (by omega)
    have := Nat.le_mul_of_pos_left (2 ^ (2 * (k + 1) * r)) this
    omega
  have h3_le : (k + 1) ^ 2 ≤ maxWord r n := by
    have : (k + 1) ^ 2 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have := Nat.le_mul_of_pos_right ((k + 1) ^ 3) (Nat.two_pow_pos (2 * (k + 1) * r))
    omega
  have h4_le : (k + 1) ^ 3 ≤ maxWord r n := by
    have := Nat.le_mul_of_pos_right ((k + 1) ^ 3) (Nat.two_pow_pos (2 * (k + 1) * r))
    omega
  have hpow_mul : 2 ^ (2 * k * r) * 2 ^ (2 * r) = 2 ^ (2 * (k + 1) * r) := by
    rw [← pow_add]; congr 1; ring
  let q1 := x.set rNextK (k + 1)
  let q2 := q1.set rNextP (2 ^ (2 * (k + 1) * r))
  let q3 := q2.set rProd ((k + 1) ^ 2)
  let q4 := q3.set rProd ((k + 1) ^ 3)
  let q5 := q4.set rProd ((k + 1) ^ 3 * 2 ^ (2 * (k + 1) * r))
  have hq1 : ExecBounded w L (ram[rNextK ← rK + rOne]) x q1 1 := by
    simpa [q1, BinOp.eval, hrK, hrOne] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := rNextK) (i := rK) (j := rOne) (x := x)
        (by rw [hrK, hrOne]; exact hfit.of_le (by simp only [BinOp.eval]; exact h1_le))
  have hq2 : ExecBounded w L (ram[rNextP ← rV * rVH]) q1 q2 1 := by
    have h1 : q1.regs rV = 2 ^ (2 * k * r) := by wram_simp [q1, hrV]
    have h2 : q1.regs rVH = 2 ^ (2 * r) := by wram_simp [q1, hrVH]
    simpa [q2, BinOp.eval, h1, h2, hpow_mul] using
      ExecBounded.bin (w := w) (L := L) (f := .mul) (d := rNextP) (i := rV) (j := rVH) (x := q1)
        (by rw [h1, h2]; exact hfit.of_le (by simp only [BinOp.eval, hpow_mul]; exact h2_le))
  have hq3 : ExecBounded w L (ram[rProd ← rNextK * rNextK]) q2 q3 1 := by
    have h1 : q2.regs rNextK = k + 1 := by wram_simp [q2, q1]
    have hsq : (k + 1) * (k + 1) = (k + 1) ^ 2 := by ring
    simpa [q3, BinOp.eval, h1, hsq] using
      ExecBounded.bin (w := w) (L := L) (f := .mul) (d := rProd) (i := rNextK) (j := rNextK)
        (x := q2) (by rw [h1]; exact hfit.of_le (by simp only [BinOp.eval, hsq]; exact h3_le))
  have hq4 : ExecBounded w L (ram[rProd ← rProd * rNextK]) q3 q4 1 := by
    have h1 : q3.regs rProd = (k + 1) ^ 2 := by wram_simp [q3]
    have h2 : q3.regs rNextK = k + 1 := by wram_simp [q3, q2, q1]
    have hcu : (k + 1) ^ 2 * (k + 1) = (k + 1) ^ 3 := by ring
    simpa [q4, BinOp.eval, h1, h2, hcu] using
      ExecBounded.bin (w := w) (L := L) (f := .mul) (d := rProd) (i := rProd) (j := rNextK)
        (x := q3) (by rw [h1, h2]; exact hfit.of_le (by simp only [BinOp.eval, hcu]; exact h4_le))
  have hq5 : ExecBounded w L (ram[rProd ← rProd * rNextP]) q4 q5 1 := by
    have h1 : q4.regs rProd = (k + 1) ^ 3 := by wram_simp [q4]
    have h2 : q4.regs rNextP = 2 ^ (2 * (k + 1) * r) := by wram_simp [q4, q3, q2]
    simpa [q5, BinOp.eval, h1, h2] using
      ExecBounded.bin (w := w) (L := L) (f := .mul) (d := rProd) (i := rProd) (j := rNextP)
        (x := q4) (by rw [h1, h2]; exact hfit.of_le (by simp only [BinOp.eval]; exact hprod_le))
  exact hq1.seq (hq2.seq (hq3.seq (hq4.seq hq5)))

/-- Main execution theorem for `ChooseK.code`: computes `rK = optimalK r n`, `rV = 2^{2kr}`,
`rVH = 2^{2r}`, `rModH = 2^{2r+1}`, and `rTwoR = 2r` in at most `9 * optimalK r n + 15`
register-only instructions (leaving memory completely unchanged). -/
theorem execBounded {w L r n : ℕ} {x : Data 12}
    (hr : 1 ≤ r) (hfit : Fits w (maxWord r n))
    (hrN : x.regs rN = n) (hrR : x.regs rR = r) :
    ∃ y : Data 12,
      ExecBounded w L code x y (9 * optimalK r n + 15) ∧
      y.mem = x.mem ∧
      y.regs rN = n ∧
      y.regs rR = r ∧
      y.regs rK = optimalK r n ∧
      y.regs rTwoR = 2 * r ∧
      y.regs rVH = 2 ^ (2 * r) ∧
      y.regs rModH = 2 ^ (2 * r + 1) ∧
      y.regs rV = 2 ^ (2 * optimalK r n * r) := by
  have h1_fit : Fits w 1 := hfit.of_le (by dsimp [maxWord]; omega)
  have h2r_le : 2 * r ≤ maxWord r n := by dsimp [maxWord]; omega
  have hVH_le : 2 ^ (2 * r) ≤ maxWord r n := by
    have : 2 ^ (2 * r) ≤ 2 ^ (4 * r) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [maxWord]; omega
  have hMod_le : 2 ^ (2 * r + 1) ≤ maxWord r n := by
    have h1 : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by ring
    have h2 : 2 ^ (2 * r) ≤ 2 ^ (4 * r) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [maxWord]; omega
  let s1 := x.set rOne 1
  let s2 := s1.set rTwoR (2 * r)
  let s3 := s2.set rVH (2 ^ (2 * r))
  let s4 := s3.set rModH (2 ^ (2 * r + 1))
  let s5 := s4.set rK 1
  let s6 := s5.set rV (2 ^ (2 * r))
  let s7 := s6.set rN2S (n * n)
  let s8 := s7.set rN2S (n * n + 1)
  have hs1 : ExecBounded (B := .standard) w L (ram[rOne ← #1]) x s1 1 := ExecBounded.const h1_fit
  have hs2 : ExecBounded w L (ram[rTwoR ← rR + rR]) s1 s2 1 := by
    have h1 : s1.regs rR = r := by wram_simp [s1, hrR]
    simpa [s2, BinOp.eval, h1, two_mul] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTwoR) (i := rR) (j := rR) (x := s1)
        (by rw [h1]; exact hfit.of_le (by simp [BinOp.eval]; omega))
  have hs3 : ExecBounded w L (ram[rVH ← rOne <<< rTwoR]) s2 s3 1 := by
    have h1 : s2.regs rOne = 1 := by wram_simp [s2, s1]
    have h2 : s2.regs rTwoR = 2 * r := by wram_simp [s2]
    have hshl : 1 <<< (2 * r) = 2 ^ (2 * r) := by rw [Nat.shiftLeft_eq, one_mul]
    simpa [s3, BinOp.eval, h1, h2, hshl] using
      ExecBounded.bin (w := w) (L := L) (f := .shiftLeft) (d := rVH) (i := rOne) (j := rTwoR)
        (x := s2) (by rw [h1, h2]; exact hfit.of_le (by simp only [BinOp.eval, hshl]; exact hVH_le))
  have hs4 : ExecBounded w L (ram[rModH ← rVH + rVH]) s3 s4 1 := by
    have h1 : s3.regs rVH = 2 ^ (2 * r) := by wram_simp [s3]
    have hadd : 2 ^ (2 * r) + 2 ^ (2 * r) = 2 ^ (2 * r + 1) := by ring
    simpa [s4, BinOp.eval, h1, hadd] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := rModH) (i := rVH) (j := rVH) (x := s3)
        (by rw [h1]; exact hfit.of_le (by simp only [BinOp.eval, hadd]; exact hMod_le))
  have hs5 : ExecBounded (B := .standard) w L (ram[rK ← #1]) s4 s5 1 := ExecBounded.const h1_fit
  have hs6 : ExecBounded (B := .standard) w L (ram[rV ← rVH]) s5 s6 1 := by
    have h1 : s5.regs rVH = 2 ^ (2 * r) := by wram_simp [s5, s4, s3]
    simpa [s6, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L) (d := rV) (s := rVH)
      (x := s5)
  have hs7 : ExecBounded w L (ram[rN2S ← rN * rN]) s6 s7 1 := by
    have h1 : s6.regs rN = n := by wram_simp [s6, s5, s4, s3, s2, s1, hrN]
    have hsq : n * n = n ^ 2 := by ring
    simpa [s7, BinOp.eval, h1] using
      ExecBounded.bin (w := w) (L := L) (f := .mul) (d := rN2S) (i := rN) (j := rN) (x := s6)
        (by rw [h1]; exact hfit.of_le (by simp [BinOp.eval, hsq, maxWord]; omega))
  have hs8 : ExecBounded w L (ram[rN2S ← rN2S + rOne]) s7 s8 1 := by
    have h1 : s7.regs rN2S = n * n := by wram_simp [s7]
    have h2 : s7.regs rOne = 1 := by wram_simp [s7, s6, s5, s4, s3, s2, s1]
    have hsq : n * n = n ^ 2 := by ring
    simpa [s8, BinOp.eval, h1, h2] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := rN2S) (i := rN2S) (j := rOne) (x := s7)
        (by rw [h1, h2]; exact hfit.of_le (by simp [BinOp.eval, hsq, maxWord]; omega))
  have hs9 := exec_computeProd (w := w) (L := L) (x := s8) hr le_rfl (optimalK_pos r n) hfit
    (by wram_simp [s8, s7, s6, s5])
    (by rw [show 2 * 1 * r = 2 * r by ring]; wram_simp [s8, s7, s6])
    (by wram_simp [s8, s7, s6, s5, s4, s3]) (by wram_simp [s8, s7, s6, s5, s4, s3, s2, s1])
  set s9 := (((((s8.set rNextK (1 + 1)).set rNextP (2 ^ (2 * (1 + 1) * r))).set
    rProd ((1 + 1) ^ 2)).set rProd ((1 + 1) ^ 3)).set
    rProd ((1 + 1) ^ 3 * 2 ^ (2 * (1 + 1) * r)))
  let IK (k : ℕ) (y : Data 12) : Prop :=
    1 ≤ k ∧ k ≤ optimalK r n ∧
    y.mem = x.mem ∧
    y.regs rN = n ∧ y.regs rR = r ∧ y.regs rK = k ∧
    y.regs rTwoR = 2 * r ∧ y.regs rVH = 2 ^ (2 * r) ∧ y.regs rModH = 2 ^ (2 * r + 1) ∧
    y.regs rV = 2 ^ (2 * k * r) ∧ y.regs rN2S = n ^ 2 + 1 ∧ y.regs rOne = 1 ∧
    y.regs rNextK = k + 1 ∧ y.regs rNextP = 2 ^ (2 * (k + 1) * r) ∧
    y.regs rProd = (k + 1) ^ 3 * 2 ^ (2 * (k + 1) * r)
  have hIK0 : IK 1 s9 :=
    ⟨le_rfl, optimalK_pos r n, rfl, by wram_simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hrN],
      by wram_simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hrR],
      by wram_simp [s9, s8, s7, s6, s5],
      by wram_simp [s9, s8, s7, s6, s5, s4, s3, s2],
      by wram_simp [s9, s8, s7, s6, s5, s4, s3],
      by wram_simp [s9, s8, s7, s6, s5, s4],
      by rw [show 2 * 1 * r = 2 * r by ring]; wram_simp [s9, s8, s7, s6],
      by rw [show n ^ 2 = n * n by ring]; wram_simp [s9, s8],
      by wram_simp [s9, s8, s7, s6, s5, s4, s3, s2, s1],
      by wram_simp [s9], by wram_simp [s9], by wram_simp [s9]⟩
  have hloop_aux : ∀ (rem k : ℕ) (y : Data 12), k + rem = optimalK r n → IK k y →
      ∃ z : Data 12,
        ExecBounded w L
          (.loop (.lt rProd rN2S) (ram[rK ← rNextK; rV ← rNextP; ⟪computeProd⟫])) y z
          (rem * 9 + 2) ∧
        IK (optimalK r n) z := by
    intro rem
    induction rem with
    | zero =>
      intro k y hk hy
      have hkeq : k = optimalK r n := by omega
      subst hkeq
      have hgt := optimalK_succ_cube_mul_pow_gt r n
      have hnc : ¬(Cond.lt rProd rN2S).Holds y := by
        simp only [Cond.Holds, hy.2.2.2.2.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        omega
      exact ⟨y, ExecBounded.loop_exit hnc, hy⟩
    | succ rem ih =>
      intro k y hk hy
      obtain ⟨hk1, hkle, hmem, yN, yR, yK, y2R, yVH, yMod, yV, yN2S, y1, yNK, yNP, yPr⟩ := hy
      have hn_ge_pow : 2 ^ r ≤ n := by
        by_contra hlt
        have : optimalK r n = 1 := optimalK_eq_one_of_lt_two_pow (not_le.mp hlt)
        omega
      have hprod_le_n2 : (k + 1) ^ 3 * 2 ^ (2 * (k + 1) * r) ≤ n ^ 2 := by
        have hopt := optimalK_cube_mul_pow_le hn_ge_pow
        exact (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3)
          (Nat.pow_le_pow_right (by decide) (by
            have hle' : k + 1 ≤ optimalK r n := by omega
            have := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hle'); omega))).trans hopt
      have hc : (Cond.lt rProd rN2S).Holds y := by
        simp only [Cond.Holds, yPr, yN2S]; omega
      let b1 := y.set rK (k + 1)
      let b2 := b1.set rV (2 ^ (2 * (k + 1) * r))
      have hb1 : ExecBounded (B := .standard) w L (ram[rK ← rNextK]) y b1 1 := by
        simpa [b1, yNK] using ExecBounded.copy (B := .standard) (w := w) (L := L)
          (d := rK) (s := rNextK) (x := y)
      have hb2 : ExecBounded (B := .standard) w L (ram[rV ← rNextP]) b1 b2 1 := by
        have h1 : b1.regs rNextP = 2 ^ (2 * (k + 1) * r) := by wram_simp [b1, yNP]
        simpa [b2, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
          (d := rV) (s := rNextP) (x := b1)
      have hb3 := exec_computeProd (w := w) (L := L) (k := k + 1) (x := b2) hr (by omega)
        (by omega) hfit (by wram_simp [b2, b1]) (by wram_simp [b2])
        (by wram_simp [b2, b1, yVH]) (by wram_simp [b2, b1, y1])
      set b3 := (((((b2.set rNextK ((k + 1) + 1)).set rNextP (2 ^ (2 * ((k + 1) + 1) * r))).set
        rProd (((k + 1) + 1) ^ 2)).set rProd (((k + 1) + 1) ^ 3)).set
        rProd (((k + 1) + 1) ^ 3 * 2 ^ (2 * ((k + 1) + 1) * r)))
      have hIb3 : IK (k + 1) b3 :=
        ⟨by omega, by omega, hmem, by wram_simp [b3, b2, b1, yN], by wram_simp [b3, b2, b1, yR],
          by wram_simp [b3, b2, b1], by wram_simp [b3, b2, b1, y2R],
          by wram_simp [b3, b2, b1, yVH], by wram_simp [b3, b2, b1, yMod],
          by wram_simp [b3, b2], by wram_simp [b3, b2, b1, yN2S], by wram_simp [b3, b2, b1, y1],
          by wram_simp [b3], by wram_simp [b3], by wram_simp [b3]⟩
      obtain ⟨z, hz, hIz⟩ := ih (k + 1) b3 (by omega) hIb3
      exact ⟨z, (ExecBounded.loop_iter hc (hb1.seq (hb2.seq hb3)) hz).mono (by omega), hIz⟩
  obtain ⟨z, hz, hIz⟩ := hloop_aux (optimalK r n - 1) 1 s9 (by have := optimalK_pos r n; omega) hIK0
  have hcode : ExecBounded w L code x z (9 * optimalK r n + 15) := by
    unfold code
    exact (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq
      (hs9.seq hz))))))))).mono (by have := optimalK_pos r n; omega)
  obtain ⟨_, _, hm, zN, zR, zK, z2R, zVH, zMod, zV, -⟩ := hIz
  exact ⟨z, hcode, hm, zN, zR, zK, z2R, zVH, zMod, zV⟩

end ChooseK

end Papers.arxiv_2409_07065
