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
public import Papers.arxiv_2409_07065.Defs
public import Papers.arxiv_2409_07065.WordRAMWalk

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word RAM `k`-Fold Composition and De Bruijn Graph Construction — Lemma 6 (`lem:fastFold`)

This module implements and verifies the uniform `Cslib.WordRAM` subroutine `FastFold.code` that
computes the `k`-fold composition `h^{(k)}` of a local rule `h` (radius `r ≥ 1`) AND constructs
the full colored De Bruijn graph `Bᶠ` of `F = H.kFold k` in `O(k² 2^{2kr})` Word RAM instructions
and `O(2^{2kr})` memory cells:

- `HoldsRuleTable`: memory representation of the base local rule `h` (`2^{2r + 1}` words).
- `FastFold.code`: uniform `Code .standard 19` program iterating over all `2^{2kr + 1}` edge
  neighborhoods `j`, unpacking `j` into `buf0`, executing `k` pyramid reduction steps with a
  rolling `(2r + 1)`-bit window, and writing both the target vertex `j % 2^{2kr}` and the output
  color `h^{(k)}(j)` into `tableBase`.
- `FastFold.execBounded`: exact functional correctness (`HoldsDeBruijnGraph tableBase (k * r)
  (ruleFold h k)`), explicit instruction bound `≤ C * r * k² * 2^{2kr}`, explicit address bound
  `< L`, and memory preservation outside `buf0`, `buf1`, and `tableBase`.
- **Lemma 6 (`lemma_fastFold`)**: for any fixed CA `H` of radius `r ≥ 1`, computing both `h^{(k)}`
  and `Bᶠ` takes `O(k² 2^{2kr})` Word RAM instructions (with zero extra asymptotic runtime cost for
  constructing `Bᶠ`).
-/

public section

namespace Papers.arxiv_2409_07065

open Cslib.WordRAM Asymptotics Filter

/-- Memory at `[hBase, hBase + 2^{2r + 1})` holds the lookup table of local rule `h`. -/
@[expose] def HoldsRuleTable (hBase r : ℕ) (h : LocalRule r) (mem : ℕ → ℕ) : Prop :=
  ∀ u : ℕ, u < 2 ^ (2 * r + 1) → mem (hBase + u) = (h (natToBits (2 * r + 1) u)).toNat

namespace FastFold

/-- Base address of the input rule table `h`. -/
abbrev rH : Fin 19 := 0
/-- Base address of scratch buffer 0 (length `2kr + 1`). -/
abbrev rBuf0 : Fin 19 := 1
/-- Base address of scratch buffer 1 (length `2kr + 1`). -/
abbrev rBuf1 : Fin 19 := 2
/-- Base address of output De Bruijn graph `Bᶠ` (length `4 * 2^{2kr}`). -/
abbrev rTable : Fin 19 := 3
/-- Self-composition depth `k ≥ 1`. -/
abbrev rK : Fin 19 := 4
/-- Twice the base radius `2r`. -/
abbrev rTwoR : Fin 19 := 5
/-- Rolling-window modulus `2^{2r + 1}`. -/
abbrev rModH : Fin 19 := 6
/-- Vertex count `|V(Bᶠ)| = 2^{2kr}`. -/
abbrev rV : Fin 19 := 7
/-- Edge counter `j ∈ [0, 2 * V)`. -/
abbrev rJ : Fin 19 := 8
/-- Current pyramid buffer base. -/
abbrev rCur : Fin 19 := 9
/-- Next pyramid buffer base. -/
abbrev rNxt : Fin 19 := 10
/-- Current pyramid row length `2(k - s)r + 1`. -/
abbrev rLen : Fin 19 := 11
/-- Inner loop index. -/
abbrev rIdx : Fin 19 := 12
/-- Rolling window / bit-unpack accumulator. -/
abbrev rWin : Fin 19 := 13
/-- Scratch register 1. -/
abbrev rTmp : Fin 19 := 14
/-- Constant `1`. -/
abbrev rOne : Fin 19 := 15
/-- Constant `0`. -/
abbrev rZero : Fin 19 := 16
/-- Scratch address register. -/
abbrev rAddr : Fin 19 := 17
/-- Edge count `2 * V = 2^{2kr + 1}` (outer loop limit). -/
abbrev rTwoV : Fin 19 := 18

/-- Unpack `rJ` (MSB-first, `W = 2kr + 1` bits) into `buf0[0 .. W - 1]`. -/
@[expose] def unpackBody : Code .standard 19 :=
  ram[
    rIdx ← rIdx - rOne;
    rTmp ← rWin &&& rOne;
    rWin ← rWin >>> rOne;
    rAddr ← rCur + rIdx;
    *rAddr ← rTmp
  ]

/-- Initialize the rolling window with the first `2r` cells of `rCur`. -/
@[expose] def initWinBody : Code .standard 19 :=
  ram[
    rAddr ← rCur + rIdx;
    rTmp ← *rAddr;
    rWin ← rWin + rWin;
    rWin ← rWin + rTmp;
    rIdx ← rIdx + rOne
  ]

/-- Compute one output cell of the current pyramid row using the rolling `(2r + 1)`-bit window. -/
@[expose] def slideWinBody : Code .standard 19 :=
  ram[
    rTmp ← rIdx + rTwoR;
    rAddr ← rCur + rTmp;
    rTmp ← *rAddr;
    rWin ← rWin + rWin;
    rWin ← rWin + rTmp;
    rWin ← rWin % rModH;
    rAddr ← rH + rWin;
    rTmp ← *rAddr;
    rAddr ← rNxt + rIdx;
    *rAddr ← rTmp;
    rIdx ← rIdx + rOne
  ]

/-- One pyramid reduction step shrinking the active row from `len` to `len - 2r`. -/
@[expose] def pyramidBody : Code .standard 19 :=
  ram[
    rWin ← #0;
    rIdx ← #0;
    while rIdx < rTwoR do [ ⟪initWinBody⟫ ];
    rLen ← rLen - rTwoR;
    rIdx ← #0;
    while rIdx < rLen do [ ⟪slideWinBody⟫ ];
    rTmp ← rCur;
    rCur ← rNxt;
    rNxt ← rTmp
  ]

/-- Outer loop body for a single edge `j < 2 * V`: evaluate `h^{(k)}(j)` and write edge `j` into
`Bᶠ` at `tableBase`. -/
@[expose] def edgeBody : Code .standard 19 :=
  ram[
    rCur ← rBuf0;
    rNxt ← rBuf1;
    rLen ← rK * rTwoR;
    rLen ← rLen + rOne;
    rIdx ← rLen;
    rWin ← rJ;
    while rZero < rIdx do [ ⟪unpackBody⟫ ];
    while rOne < rLen do [ ⟪pyramidBody⟫ ];
    if rJ < rV then [
      rTmp ← rJ
    ] else [
      rTmp ← rJ - rV
    ];
    rAddr ← rJ + rJ;
    rAddr ← rTable + rAddr;
    *rAddr ← rTmp;
    rAddr ← rAddr + rOne;
    rTmp ← *rCur;
    *rAddr ← rTmp;
    rJ ← rJ + rOne
  ]

/-- Full `FastFold` subroutine (`Code .standard 19`): computes `h^{(k)}` and constructs `Bᶠ`. -/
@[expose] def code : Code .standard 19 :=
  ram[
    rOne ← #1;
    rZero ← #0;
    rJ ← #0;
    rTwoV ← rV + rV;
    while rJ < rTwoV do [ ⟪edgeBody⟫ ]
  ]

/-- Helper: `natToBits` at index `i` extracts bit `(W - 1 - i)` of `n`! -/
theorem natToBits_get_eq {W n : ℕ} (i : Fin W) :
    (natToBits W n i).toNat = (n / 2 ^ (W - 1 - i.val)) % 2 := by
  induction W generalizing n with
  | zero => exact Fin.elim0 i
  | succ W ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [natToBits_succ_last, Fin.val_last]
      rw [show W + 1 - 1 - W = 0 by omega, pow_zero, Nat.div_one]
      cases h : n % 2 with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by have := Nat.mod_lt n (by decide : 0 < 2); omega
        subst hk
        simp
    · rw [natToBits_succ_castSucc, Fin.val_castSucc]
      rw [ih j, Nat.div_div_eq_div_mul]
      have hpow : 2 * 2 ^ (W - 1 - j.val) = 2 ^ (W + 1 - 1 - j.val) := by
        have hj : j.val < W := j.isLt
        have hsub : W + 1 - 1 - j.val = (W - 1 - j.val) + 1 := by omega
        rw [hsub, pow_succ']
      rw [hpow]

/-- Helper: rolling-window recurrence for `bitsToNat` across consecutive windows of length `d` in a
row `row : Fin m → Bool`. -/
theorem bitsToNat_subarray_step {m d l : ℕ} (row : Fin m → Bool)
    (hl : l + d + 1 ≤ m) :
    (2 * bitsToNat (fun t : Fin d => row ⟨l + t.val, by omega⟩) +
      (row ⟨l + d, by omega⟩).toNat) =
    bitsToNat (fun t : Fin (d + 1) => row ⟨l + t.val, by omega⟩) := by
  rw [bitsToNat_succ]
  simp only [Fin.val_castSucc, Fin.val_last]

theorem bitsToNat_subarray_slide {m d l : ℕ} (row : Fin m → Bool)
    (hl : l + d + 1 < m) :
    (2 * bitsToNat (fun t : Fin (d + 1) => row ⟨l + t.val, by omega⟩) +
      (row ⟨l + 1 + d, by omega⟩).toNat) % 2 ^ (d + 1) =
    bitsToNat (fun t : Fin (d + 1) => row ⟨l + 1 + t.val, by omega⟩) := by
  have h1 : (fun t : Fin (d + 1) => row ⟨l + 1 + t.val, by omega⟩) =
      shiftBits (fun t : Fin (d + 1) => row ⟨l + t.val, by omega⟩) (row ⟨l + 1 + d, by omega⟩) := by
    funext t
    rw [shiftBits_apply]
    split_ifs with hlt
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega
  rw [h1, bitsToNat_shiftBits]

/-- Helper: `Modifies` preserves `HoldsRuleTable` when disjoint from `hBase`. -/
private theorem holdsRuleTable_of_modifies {hBase r : ℕ} {h : LocalRule r} {F : Finset ℕ}
    {m m' : ℕ → ℕ} (hH : HoldsRuleTable hBase r h m) (hm : Modifies F m m')
    (hdisj : ∀ u < 2 ^ (2 * r + 1), hBase + u ∉ F) :
    HoldsRuleTable hBase r h m' := by
  intro u hu
  rw [hm (hBase + u) (hdisj u hu)]
  exact hH u hu

/-- Helper: memory update preserves a row stored at `base` when disjoint. -/
private theorem row_write_disjoint {base len : ℕ} {row : Fin len → Bool} {mem : ℕ → ℕ}
    (hrow : ∀ i : Fin len, mem (base + i.val) = (row i).toNat)
    {a val : ℕ} (ha : a < base ∨ base + len ≤ a) :
    ∀ i : Fin len, Function.update mem a val (base + i.val) = (row i).toNat := by
  intro i
  have hne : base + i.val ≠ a := by have := i.isLt; omega
  rw [Function.update_of_ne hne]
  exact hrow i

/-- Helper: `pyramidStep` iterated `s` times starting from `X` satisfies
`ruleFold h k X = ruleFold h (k - s) (row_s)`. -/
private theorem ruleFold_pyramid_step {r : ℕ} (h : LocalRule r) :
    ∀ (m : ℕ) (row : Fin (2 * ((m + 1) * r) + 1) → Bool),
      ruleFold h (m + 1) row =
        ruleFold h m (pyramidStep h (m := 2 * (m * r))
          (fun i => row ⟨i.val, by have := i.isLt; nlinarith⟩)) :=
  fun _ _ => rfl

/-- Helper: unpack loop fills `curBase[0..W-1]` with `natToBits W j` in `7 * W + 2` steps. -/
private theorem exec_unpackLoop {w L curBase W j : ℕ} {x : Data 19}
    (hcur_L : curBase + W ≤ L) (hj_fit : Fits w j) (hfitL : Fits w L)
    (hrCur : x.regs rCur = curBase) (hrIdx : x.regs rIdx = W) (hrWin : x.regs rWin = j)
    (hrOne : x.regs rOne = 1) (hrZero : x.regs rZero = 0) :
    ∃ u0 : Data 19,
      ExecBounded w L (.loop (.lt rZero rIdx) unpackBody) x u0 (W * 7 + 2) ∧
      Modifies (Block.mk curBase W).footprint x.mem u0.mem ∧
      (∀ i : ℕ, (hi : i < W) → u0.mem (curBase + i) = (natToBits W j ⟨i, hi⟩).toNat) ∧
      (∀ i : Fin 19, i ≠ rIdx → i ≠ rWin → i ≠ rTmp → i ≠ rAddr → u0.regs i = x.regs i) := by
  let I (idx : ℕ) (u : Data 19) : Prop :=
    idx ≤ W ∧
    u.regs rIdx = idx ∧
    u.regs rWin = j / 2 ^ (W - idx) ∧
    (∀ i : Fin 19, i ≠ rIdx → i ≠ rWin → i ≠ rTmp → i ≠ rAddr → u.regs i = x.regs i) ∧
    Modifies (Block.mk curBase W).footprint x.mem u.mem ∧
    ∀ i : ℕ, idx ≤ i → (hi : i < W) → u.mem (curBase + i) = (natToBits W j ⟨i, hi⟩).toNat
  have hI0 : I W x :=
    ⟨le_rfl, hrIdx, by rw [Nat.sub_self, pow_zero, Nat.div_one, hrWin], fun _ _ _ _ _ => rfl,
      Modifies.refl _ _, fun _ h1 h2 => by omega⟩
  have haux : ∀ (rem : ℕ) (u : Data 19), rem ≤ W → I rem u →
      ∃ u0 : Data 19,
        ExecBounded w L (.loop (.lt rZero rIdx) unpackBody) u u0 (rem * 7 + 2) ∧
        I 0 u0 := by
    intro rem
    induction rem with
    | zero =>
      intro u _ hu
      refine ⟨u, ExecBounded.loop_exit ?_, hu⟩
      have hu0 : u.regs rZero = 0 :=
        (hu.2.2.2.1 rZero (by decide) (by decide) (by decide) (by decide)).trans hrZero
      simp [Cond.Holds, hu0, hu.2.1]
    | succ rem ih =>
      intro u hrem hu
      obtain ⟨_, urIdx, urWin, uframe, uMod, uMem⟩ := hu
      have urCur : u.regs rCur = curBase :=
        (uframe rCur (by decide) (by decide) (by decide) (by decide)).trans hrCur
      have ur1 : u.regs rOne = 1 :=
        (uframe rOne (by decide) (by decide) (by decide) (by decide)).trans hrOne
      have ur0 : u.regs rZero = 0 :=
        (uframe rZero (by decide) (by decide) (by decide) (by decide)).trans hrZero
      set idx := rem + 1
      set wval := j / 2 ^ (W - idx)
      have hw_le : wval ≤ j := Nat.div_le_self _ _
      let p1 := u.set rIdx rem
      let p2 := p1.set rTmp (wval % 2)
      let p3 := p2.set rWin (wval / 2)
      let p4 := p3.set rAddr (curBase + rem)
      let p5 := p4.write (curBase + rem) (wval % 2)
      have hp1 : ExecBounded w L (ram[rIdx ← rIdx - rOne]) u p1 1 := by
        simpa [p1, BinOp.eval, urIdx, ur1, idx] using
          ExecBounded.bin (w := w) (L := L) (f := .sub) (d := rIdx) (i := rIdx) (j := rOne) (x := u)
            (by rw [urIdx, ur1]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
      have hp2 : ExecBounded w L (ram[rTmp ← rWin &&& rOne]) p1 p2 1 := by
        have h1 : p1.regs rWin = wval := by wram_simp [p1, urWin, wval]
        have h2 : p1.regs rOne = 1 := by wram_simp [p1, ur1]
        have hland : wval &&& 1 = wval % 2 := Nat.and_one_is_mod wval
        simpa [p2, BinOp.eval, h1, h2, hland] using
          ExecBounded.bin (w := w) (L := L) (f := .and) (d := rTmp) (i := rWin) (j := rOne) (x :=
            p1)
            (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval, hland]; omega))
      have hp3 : ExecBounded w L (ram[rWin ← rWin >>> rOne]) p2 p3 1 := by
        have h1 : p2.regs rWin = wval := by wram_simp [p2, p1, urWin, wval]
        have h2 : p2.regs rOne = 1 := by wram_simp [p2, p1, ur1]
        have hshr : wval >>> 1 = wval / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
        simpa [p3, BinOp.eval, h1, h2, hshr] using
          ExecBounded.bin (w := w) (L := L) (f := .shiftRight) (d := rWin) (i := rWin) (j := rOne)
            (x := p2) (by
              rw [h1, h2]; simp only [BinOp.eval, hshr]
              exact hj_fit.of_le ((Nat.div_le_self _ _).trans hw_le))
      have hp4 : ExecBounded w L (ram[rAddr ← rCur + rIdx]) p3 p4 1 := by
        have h1 : p3.regs rCur = curBase := by wram_simp [p3, p2, p1, urCur]
        have h2 : p3.regs rIdx = rem := by wram_simp [p3, p2, p1]
        simpa [p4, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rAddr) (i := rCur) (j := rIdx) (x :=
            p3)
            (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
      have hp5 : ExecBounded (B := .standard) w L (ram[*rAddr ← rTmp]) p4 p5 1 := by
        have h1 : p4.regs rAddr = curBase + rem := by wram_simp [p4]
        have h2 : p4.regs rTmp = wval % 2 := by wram_simp [p4, p3, p2]
        simpa [p5, h1, h2] using
          ExecBounded.store (B := .standard) (w := w) (L := L) (a := rAddr) (s := rTmp) (x := p4)
            (by rw [h1]; omega)
      have hdiv_next : wval / 2 = j / 2 ^ (W - rem) := by
        dsimp [wval, idx]
        rw [Nat.div_div_eq_div_mul]
        congr 1
        have : W - rem = (W - (rem + 1)) + 1 := by omega
        rw [this, pow_succ]
      have hbody : ExecBounded w L unpackBody u p5 5 := by
        unfold unpackBody
        exact hp1.seq (hp2.seq (hp3.seq (hp4.seq hp5)))
      have hIp5 : I rem p5 := by
        refine ⟨by omega, by wram_simp [p5, p4, p3, p2, p1],
          by have : p5.regs rWin = wval / 2 := by wram_simp [p5, p4, p3]
             rw [this, hdiv_next],
          ?_, ?_, ?_⟩
        · intro i h1 h2 h3 h4
          have : p5.regs i = u.regs i := by wram_simp [p5, p4, p3, p2, p1, h1, h2, h3, h4]
          exact this.trans (uframe i h1 h2 h3 h4)
        · intro a ha
          have hne : a ≠ curBase + rem := by
            intro h; apply ha; subst h
            simp only [Block.mem_footprint, Block.Owns]; omega
          simp only [p5, p4, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
          exact uMod a ha
        · intro i hi1 hi2
          by_cases hieq : i = rem
          · simp only [hieq, p5, p4, Data.write_mem, Function.update_self]
            rw [natToBits_get_eq]
            have hsub : W - 1 - rem = W - (rem + 1) := by omega
            rw [hsub]
          · have hne : curBase + i ≠ curBase + rem := by omega
            simp only [p5, p4, Data.write_mem, Function.update_of_ne hne]
            exact uMem i (by omega) hi2
      have hc : (Cond.lt rZero rIdx).Holds u := by simp [Cond.Holds, ur0, urIdx, idx]
      obtain ⟨u0, hu0, hIu0⟩ := ih p5 (by omega) hIp5
      exact ⟨u0, (ExecBounded.loop_iter hc hbody hu0).mono (by omega), hIu0⟩
  obtain ⟨u0, hu0, hIu0⟩ := haux W x le_rfl hI0
  exact ⟨u0, hu0, hIu0.2.2.2.2.1, fun i hi => hIu0.2.2.2.2.2 i (Nat.zero_le _) hi, hIu0.2.2.2.1⟩

/-- Helper: `initWinBody` loop initializes the rolling `(2 * r)`-bit window from `row[0..2r-1]`. -/
private theorem exec_initWinLoop {w L curBase len r : ℕ} {row : Fin len → Bool} {x : Data 19}
    (h2r_lt : 2 * r < len) (hcur_L : curBase + len ≤ L)
    (hfitL : Fits w L) (hfitMod : Fits w (2 * 2 ^ (2 * r + 1)))
    (hrow : ∀ i : Fin len, x.mem (curBase + i.val) = (row i).toNat)
    (hrCur : x.regs rCur = curBase) (hrTwoR : x.regs rTwoR = 2 * r)
    (hrOne : x.regs rOne = 1) (hrIdx : x.regs rIdx = 0) (hrWin : x.regs rWin = 0) :
    ∃ c2 : Data 19,
      ExecBounded w L (.loop (.lt rIdx rTwoR) initWinBody) x c2 (2 * r * 7 + 2) ∧
      c2.mem = x.mem ∧
      c2.regs rWin = bitsToNat (fun i : Fin (2 * r) => row ⟨i.val, by omega⟩) ∧
      ∀ i : Fin 19, i ≠ rIdx → i ≠ rWin → i ≠ rTmp → i ≠ rAddr → c2.regs i = x.regs i := by
  let I (t : ℕ) (v : Data 19) : Prop :=
    t ≤ 2 * r ∧
    v.mem = x.mem ∧
    v.regs rIdx = t ∧
    (∀ ht : t ≤ 2 * r,
      v.regs rWin = bitsToNat (fun i : Fin t => row ⟨i.val, by have := i.isLt; omega⟩)) ∧
    ∀ i : Fin 19, i ≠ rIdx → i ≠ rWin → i ≠ rTmp → i ≠ rAddr → v.regs i = x.regs i
  have hI0 : I 0 x :=
    ⟨Nat.zero_le _, rfl, hrIdx, fun _ => by rw [hrWin, bitsToNat_zero], fun _ _ _ _ _ => rfl⟩
  have haux : ∀ (rem t : ℕ) (v : Data 19), t + rem = 2 * r → I t v →
      ∃ c2 : Data 19,
        ExecBounded w L (.loop (.lt rIdx rTwoR) initWinBody) v c2 (rem * 7 + 2) ∧
        I (2 * r) c2 := by
    intro rem
    induction rem with
    | zero =>
      intro t v ht hv
      have hteq : t = 2 * r := by omega
      have h2r : v.regs rTwoR = 2 * r :=
        (hv.2.2.2.2 rTwoR (by decide) (by decide) (by decide) (by decide)).trans hrTwoR
      refine ⟨v, ExecBounded.loop_exit ?_, hteq ▸ hv⟩
      simp [Cond.Holds, h2r, hv.2.2.1, hteq]
    | succ rem ih =>
      intro t v ht hv
      obtain ⟨ht_le, vmem, vrIdx, vrWin_fn, vframe⟩ := hv
      have vrWin := vrWin_fn ht_le
      have vrCur : v.regs rCur = curBase :=
        (vframe rCur (by decide) (by decide) (by decide) (by decide)).trans hrCur
      have vr2R : v.regs rTwoR = 2 * r :=
        (vframe rTwoR (by decide) (by decide) (by decide) (by decide)).trans hrTwoR
      have vr1 : v.regs rOne = 1 :=
        (vframe rOne (by decide) (by decide) (by decide) (by decide)).trans hrOne
      set curVal := (row ⟨t, by omega⟩).toNat
      have hload : v.mem (curBase + t) = curVal := by rw [vmem]; exact hrow ⟨t, by omega⟩
      have hwin_lt : v.regs rWin < 2 ^ t := by rw [vrWin]; exact bitsToNat_lt _
      have hpow_le : 2 ^ (t + 1) ≤ 2 ^ (2 * r + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      let q1 := v.set rAddr (curBase + t)
      let q2 := q1.set rTmp curVal
      let q3 := q2.set rWin (v.regs rWin + v.regs rWin)
      let q4 := q3.set rWin (v.regs rWin + v.regs rWin + curVal)
      let q5 := q4.set rIdx (t + 1)
      have hq1 : ExecBounded w L (ram[rAddr ← rCur + rIdx]) v q1 1 := by
        simpa [q1, BinOp.eval, vrCur, vrIdx] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rAddr) (i := rCur) (j := rIdx) (x :=
            v)
            (by rw [vrCur, vrIdx]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
      have hq2 : ExecBounded (B := .standard) w L (ram[rTmp ← *rAddr]) q1 q2 1 := by
        have h1 : q1.regs rAddr = curBase + t := by wram_simp [q1]
        simpa [q2, q1, hload] using
          ExecBounded.load (B := .standard) (w := w) (L := L) (d := rTmp) (a := rAddr) (x := q1)
            (by rw [h1]; omega)
      have hq3 : ExecBounded w L (ram[rWin ← rWin + rWin]) q2 q3 1 := by
        have h1 : q2.regs rWin = v.regs rWin := by wram_simp [q2, q1]
        simpa [q3, BinOp.eval, h1] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rWin) (i := rWin) (j := rWin) (x :=
            q2)
            (by rw [h1]; exact hfitMod.of_le (by
              simp only [BinOp.eval]; have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
              omega))
      have hq4 : ExecBounded w L (ram[rWin ← rWin + rTmp]) q3 q4 1 := by
        have h1 : q3.regs rWin = v.regs rWin + v.regs rWin := by wram_simp [q3]
        have h2 : q3.regs rTmp = curVal := by wram_simp [q3, q2]
        simpa [q4, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rWin) (i := rWin) (j := rTmp) (x :=
            q3)
            (by rw [h1, h2]; exact hfitMod.of_le (by
              simp only [BinOp.eval]
              have : curVal ≤ 1 := Bool.toNat_le _
              have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
              omega))
      have hq5 : ExecBounded w L (ram[rIdx ← rIdx + rOne]) q4 q5 1 := by
        have h1 : q4.regs rIdx = t := by wram_simp [q4, q3, q2, q1, vrIdx]
        have h2 : q4.regs rOne = 1 := by wram_simp [q4, q3, q2, q1, vr1]
        simpa [q5, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rIdx) (i := rIdx) (j := rOne) (x :=
            q4)
            (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
      have hbody : ExecBounded w L initWinBody v q5 5 := by
        unfold initWinBody
        exact hq1.seq (hq2.seq (hq3.seq (hq4.seq hq5)))
      have hIq5 : I (t + 1) q5 := by
        refine ⟨by omega, vmem, by wram_simp [q5], fun _ => ?_, ?_⟩
        · have h1 : q5.regs rWin = v.regs rWin + v.regs rWin + curVal := by wram_simp [q5, q4]
          rw [h1, vrWin, bitsToNat_succ]
          simp only [Fin.val_castSucc, Fin.val_last, curVal]
          ring
        · intro i h1 h2 h3 h4
          have : q5.regs i = v.regs i := by wram_simp [q5, q4, q3, q2, q1, h1, h2, h3, h4]
          exact this.trans (vframe i h1 h2 h3 h4)
      have hc : (Cond.lt rIdx rTwoR).Holds v := by simp [Cond.Holds, vrIdx, vr2R]; omega
      obtain ⟨c2, hc2, hIc2⟩ := ih (t + 1) q5 (by omega) hIq5
      exact ⟨c2, (ExecBounded.loop_iter hc hbody hc2).mono (by omega), hIc2⟩
  obtain ⟨c2, hc2, hIc2⟩ := haux (2 * r) 0 x (by omega) hI0
  exact ⟨c2, hc2, hIc2.2.1, hIc2.2.2.2.1 le_rfl, hIc2.2.2.2.2⟩

/-- Helper: `slideWinBody` loop computes `nextRow = pyramidStep h row` into `nxtBase`. -/
private theorem exec_slideWinLoop {w L hBase curBase nxtBase r len' : ℕ}
    {h : LocalRule r} {row : Fin (len' + 2 * r) → Bool} {x : Data 19}
    (hH : HoldsRuleTable hBase r h x.mem)
    (hdisj_hn : hBase + 2 ^ (2 * r + 1) ≤ nxtBase ∨ nxtBase + len' ≤ hBase)
    (hdisj_cn : curBase + (len' + 2 * r) ≤ nxtBase ∨ nxtBase + len' ≤ curBase)
    (hL_h : hBase + 2 ^ (2 * r + 1) ≤ L)
    (hL_cur : curBase + (len' + 2 * r) ≤ L)
    (hL_nxt : nxtBase + len' ≤ L)
    (hfitL : Fits w L) (hfitMod : Fits w (2 * 2 ^ (2 * r + 1)))
    (hrow : ∀ i : Fin (len' + 2 * r), x.mem (curBase + i.val) = (row i).toNat)
    (hrH : x.regs rH = hBase) (hrCur : x.regs rCur = curBase) (hrNxt : x.regs rNxt = nxtBase)
    (hrTwoR : x.regs rTwoR = 2 * r) (hrMod : x.regs rModH = 2 ^ (2 * r + 1))
    (hrOne : x.regs rOne = 1) (hrLen : x.regs rLen = len') (hrIdx : x.regs rIdx = 0)
    (hrWin : x.regs rWin = bitsToNat (fun i : Fin (2 * r) => row ⟨i.val, by omega⟩)) :
    ∃ c4 : Data 19,
      ExecBounded w L (.loop (.lt rIdx rLen) slideWinBody) x c4 (len' * 13 + 2) ∧
      Modifies (Block.mk nxtBase len').footprint x.mem c4.mem ∧
      (∀ t : ℕ, (ht : t < len') → c4.mem (nxtBase + t) =
        (h (fun i : Fin (2 * r + 1) => row ⟨t + i.val, by omega⟩)).toNat) ∧
      ∀ i : Fin 19, i ≠ rIdx → i ≠ rWin → i ≠ rTmp → i ≠ rAddr → c4.regs i = x.regs i := by
  let I (l : ℕ) (v : Data 19) : Prop :=
    l ≤ len' ∧
    v.regs rIdx = l ∧
    (∀ hl : l ≤ len',
      if hl0 : l = 0 then v.regs rWin = bitsToNat (fun i : Fin (2 * r) => row ⟨i.val, by omega⟩)
      else v.regs rWin = bitsToNat (fun i : Fin (2 * r + 1) => row ⟨(l - 1) + i.val, by
        have := i.isLt; omega⟩)) ∧
    Modifies (Block.mk nxtBase len').footprint x.mem v.mem ∧
    (∀ i : Fin 19, i ≠ rIdx → i ≠ rWin → i ≠ rTmp → i ≠ rAddr → v.regs i = x.regs i) ∧
    ∀ t : ℕ, t < l → (ht : t < len') → v.mem (nxtBase + t) =
      (h (fun i : Fin (2 * r + 1) => row ⟨t + i.val, by omega⟩)).toNat
  have hI0 : I 0 x :=
    ⟨Nat.zero_le _, hrIdx, fun _ => by simp [hrWin], Modifies.refl _ _, fun _ _ _ _ _ => rfl,
      fun _ ht _ => by omega⟩
  have haux : ∀ (rem l : ℕ) (v : Data 19), l + rem = len' → I l v →
      ∃ c4 : Data 19,
        ExecBounded w L (.loop (.lt rIdx rLen) slideWinBody) v c4 (rem * 13 + 2) ∧
        I len' c4 := by
    intro rem
    induction rem with
    | zero =>
      intro l v hl hv
      have hleq : l = len' := by omega
      have hlen : v.regs rLen = len' :=
        (hv.2.2.2.2.1 rLen (by decide) (by decide) (by decide) (by decide)).trans hrLen
      refine ⟨v, ?_, hleq ▸ hv⟩
      simpa using ExecBounded.loop_exit (show ¬(Cond.lt rIdx rLen).Holds v by
        simp [Cond.Holds, hlen, hv.2.1, hleq])
    | succ rem ih =>
      intro l v hl hv
      obtain ⟨hl_le, vrIdx, vrWin_fn, vMod, vframe, vOut⟩ := hv
      have vrWin := vrWin_fn hl_le
      have vrH : v.regs rH = hBase :=
        (vframe rH (by decide) (by decide) (by decide) (by decide)).trans hrH
      have vrCur : v.regs rCur = curBase :=
        (vframe rCur (by decide) (by decide) (by decide) (by decide)).trans hrCur
      have vrNxt : v.regs rNxt = nxtBase :=
        (vframe rNxt (by decide) (by decide) (by decide) (by decide)).trans hrNxt
      have vr2R : v.regs rTwoR = 2 * r :=
        (vframe rTwoR (by decide) (by decide) (by decide) (by decide)).trans hrTwoR
      have vrMod : v.regs rModH = 2 ^ (2 * r + 1) :=
        (vframe rModH (by decide) (by decide) (by decide) (by decide)).trans hrMod
      have vr1 : v.regs rOne = 1 :=
        (vframe rOne (by decide) (by decide) (by decide) (by decide)).trans hrOne
      have vrLen : v.regs rLen = len' :=
        (vframe rLen (by decide) (by decide) (by decide) (by decide)).trans hrLen
      have hH_v : HoldsRuleTable hBase r h v.mem := by
        intro u hu
        rw [vMod (hBase + u) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
        exact hH u hu
      have vRow : ∀ i : Fin (len' + 2 * r), v.mem (curBase + i.val) = (row i).toNat := by
        intro i
        have hi := i.isLt
        rw [vMod (curBase + i.val) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
        exact hrow i
      have hwin_eq : (2 * v.regs rWin + (row ⟨l + 2 * r, by omega⟩).toNat) % 2 ^ (2 * r + 1) =
          bitsToNat (fun i : Fin (2 * r + 1) => row ⟨l + i.val, by omega⟩) := by
        by_cases hl0 : l = 0
        · subst hl0
          simp only [↓reduceDIte] at vrWin
          rw [vrWin]
          have hlt : 2 * bitsToNat (fun i : Fin (2 * r) => row ⟨i.val, by omega⟩) +
              (row ⟨0 + 2 * r, by omega⟩).toNat < 2 ^ (2 * r + 1) := by
            have := bitsToNat_lt (fun i : Fin (2 * r) => row ⟨i.val, by omega⟩)
            have := Bool.toNat_le (row ⟨0 + 2 * r, by omega⟩)
            have : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by ring
            omega
          rw [Nat.mod_eq_of_lt hlt]
          simpa using bitsToNat_subarray_step (d := 2 * r) (l := 0) row (by omega)
        · simp only [hl0, ↓reduceDIte] at vrWin
          rw [vrWin]
          have := bitsToNat_subarray_slide (d := 2 * r) (l := l - 1) row (by omega)
          have hsub : l - 1 + 1 = l := by omega
          simpa only [hsub] using this
      have hwin_pre_lt : v.regs rWin < 2 ^ (2 * r + 1) := by
        by_cases hl0 : l = 0
        · simp only [hl0, ↓reduceDIte] at vrWin
          rw [vrWin]
          exact (bitsToNat_lt _).trans (Nat.pow_lt_pow_right (by decide) (by omega))
        · simp only [hl0, ↓reduceDIte] at vrWin
          rw [vrWin]; exact bitsToNat_lt _
      set winNew := bitsToNat (fun i : Fin (2 * r + 1) => row ⟨l + i.val, by omega⟩)
      have hwinNew_lt : winNew < 2 ^ (2 * r + 1) := bitsToNat_lt _
      have hcur_val : v.mem (curBase + (l + 2 * r)) = (row ⟨l + 2 * r, by omega⟩).toNat :=
        vRow ⟨l + 2 * r, by omega⟩
      set outBit := (h (fun i : Fin (2 * r + 1) => row ⟨l + i.val, by omega⟩)).toNat
      have hH_val : v.mem (hBase + winNew) = outBit := by
        rw [hH_v winNew hwinNew_lt]
        simp only [outBit, winNew, natToBits_bitsToNat]
      let q1 := v.set rTmp (l + 2 * r)
      let q2 := q1.set rAddr (curBase + (l + 2 * r))
      let q3 := q2.set rTmp (row ⟨l + 2 * r, by omega⟩).toNat
      let q4 := q3.set rWin (v.regs rWin + v.regs rWin)
      let q5 := q4.set rWin (v.regs rWin + v.regs rWin + (row ⟨l + 2 * r, by omega⟩).toNat)
      let q6 := q5.set rWin winNew
      let q7 := q6.set rAddr (hBase + winNew)
      let q8 := q7.set rTmp outBit
      let q9 := q8.set rAddr (nxtBase + l)
      let q10 := q9.write (nxtBase + l) outBit
      let q11 := q10.set rIdx (l + 1)
      have hq1 : ExecBounded w L (ram[rTmp ← rIdx + rTwoR]) v q1 1 := by
        simpa [q1, BinOp.eval, vrIdx, vr2R] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp) (i := rIdx) (j := rTwoR) (x :=
            v)
            (by rw [vrIdx, vr2R]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
      have hq2 : ExecBounded w L (ram[rAddr ← rCur + rTmp]) q1 q2 1 := by
        have h1 : q1.regs rCur = curBase := by wram_simp [q1, vrCur]
        have h2 : q1.regs rTmp = l + 2 * r := by wram_simp [q1]
        simpa [q2, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rAddr) (i := rCur) (j := rTmp) (x :=
            q1)
            (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
      have hq3 : ExecBounded (B := .standard) w L (ram[rTmp ← *rAddr]) q2 q3 1 := by
        have h1 : q2.regs rAddr = curBase + (l + 2 * r) := by wram_simp [q2]
        simpa [q3, q2, q1, hcur_val] using
          ExecBounded.load (B := .standard) (w := w) (L := L) (d := rTmp) (a := rAddr) (x := q2)
            (by rw [h1]; omega)
      have hq4 : ExecBounded w L (ram[rWin ← rWin + rWin]) q3 q4 1 := by
        have h1 : q3.regs rWin = v.regs rWin := by wram_simp [q3, q2, q1]
        simpa [q4, BinOp.eval, h1] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rWin) (i := rWin) (j := rWin) (x :=
            q3)
            (by rw [h1]; exact hfitMod.of_le (by simp only [BinOp.eval]; omega))
      have hq5 : ExecBounded w L (ram[rWin ← rWin + rTmp]) q4 q5 1 := by
        have h1 : q4.regs rWin = v.regs rWin + v.regs rWin := by wram_simp [q4]
        have h2 : q4.regs rTmp = (row ⟨l + 2 * r, by omega⟩).toNat := by wram_simp [q4, q3]
        simpa [q5, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rWin) (i := rWin) (j := rTmp) (x :=
            q4)
            (by rw [h1, h2]; exact hfitMod.of_le (by
              simp only [BinOp.eval]
              have := Bool.toNat_le (row ⟨l + 2 * r, by omega⟩); omega))
      have hq6 : ExecBounded w L (ram[rWin ← rWin % rModH]) q5 q6 1 := by
        have h1 : q5.regs rWin =
            v.regs rWin + v.regs rWin + (row ⟨l + 2 * r, by omega⟩).toNat := by wram_simp [q5]
        have h2 : q5.regs rModH = 2 ^ (2 * r + 1) := by wram_simp [q5, q4, q3, q2, q1, vrMod]
        have h5mod : (v.regs rWin + v.regs rWin + (row ⟨l + 2 * r, by omega⟩).toNat) %
            2 ^ (2 * r + 1) = winNew := by simpa [two_mul] using hwin_eq
        simpa [q6, BinOp.eval, h1, h2, h5mod] using
          ExecBounded.bin (w := w) (L := L) (f := .mod) (d := rWin) (i := rWin) (j := rModH) (x :=
            q5)
            (by rw [h1, h2]; simp only [BinOp.eval, h5mod]; exact hfitMod.of_le (by omega))
      have hq7 : ExecBounded w L (ram[rAddr ← rH + rWin]) q6 q7 1 := by
        have h1 : q6.regs rH = hBase := by wram_simp [q6, q5, q4, q3, q2, q1, vrH]
        have h2 : q6.regs rWin = winNew := by wram_simp [q6]
        simpa [q7, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rAddr) (i := rH) (j := rWin) (x := q6)
            (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
      have hq8 : ExecBounded (B := .standard) w L (ram[rTmp ← *rAddr]) q7 q8 1 := by
        have h1 : q7.regs rAddr = hBase + winNew := by wram_simp [q7]
        simpa [q8, q7, q6, q5, q4, q3, q2, q1, hH_val] using
          ExecBounded.load (B := .standard) (w := w) (L := L) (d := rTmp) (a := rAddr) (x := q7)
            (by rw [h1]; omega)
      have hq9 : ExecBounded w L (ram[rAddr ← rNxt + rIdx]) q8 q9 1 := by
        have h1 : q8.regs rNxt = nxtBase := by wram_simp [q8, q7, q6, q5, q4, q3, q2, q1, vrNxt]
        have h2 : q8.regs rIdx = l := by wram_simp [q8, q7, q6, q5, q4, q3, q2, q1, vrIdx]
        simpa [q9, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rAddr) (i := rNxt) (j := rIdx) (x :=
            q8)
            (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
      have hq10 : ExecBounded (B := .standard) w L (ram[*rAddr ← rTmp]) q9 q10 1 := by
        have h1 : q9.regs rAddr = nxtBase + l := by wram_simp [q9]
        have h2 : q9.regs rTmp = outBit := by wram_simp [q9, q8]
        simpa [q10, h1, h2] using
          ExecBounded.store (B := .standard) (w := w) (L := L) (a := rAddr) (s := rTmp) (x := q9)
            (by rw [h1]; omega)
      have hq11 : ExecBounded w L (ram[rIdx ← rIdx + rOne]) q10 q11 1 := by
        have h1 : q10.regs rIdx = l := by wram_simp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, vrIdx]
        have h2 : q10.regs rOne = 1 := by wram_simp [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, vr1]
        simpa [q11, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := rIdx) (i := rIdx) (j := rOne) (x :=
            q10)
            (by rw [h1, h2]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
      have hbody : ExecBounded w L slideWinBody v q11 11 := by
        unfold slideWinBody
        exact hq1.seq (hq2.seq (hq3.seq (hq4.seq (hq5.seq (hq6.seq (hq7.seq (hq8.seq
          (hq9.seq (hq10.seq hq11)))))))))
      have hIq11 : I (l + 1) q11 := by
        refine ⟨by omega, by wram_simp [q11], fun _ => ?_, ?_, ?_, ?_⟩
        · have : q11.regs rWin = winNew := by wram_simp [q11, q10, q9, q8, q7, q6]
          simp [this, winNew]
        · intro a ha
          have hne : a ≠ nxtBase + l := by
            intro h; apply ha; subst h
            simp only [Block.mem_footprint, Block.Owns]; omega
          simp only [q11, q10, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
          exact vMod a ha
        · intro i h1 h2 h3 h4
          have : q11.regs i = v.regs i := by
            wram_simp [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, h1, h2, h3, h4]
          exact this.trans (vframe i h1 h2 h3 h4)
        · intro t ht _
          by_cases htl : t = l
          · subst htl; simp [q11, q10, outBit]
          · have hne : nxtBase + t ≠ nxtBase + l := by omega
            simp only [q11, q10, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
            exact vOut t (by omega) (by omega)
      have hc : (Cond.lt rIdx rLen).Holds v := by simp [Cond.Holds, vrIdx, vrLen]; omega
      obtain ⟨c4, hc4, hIc4⟩ := ih (l + 1) q11 (by omega) hIq11
      exact ⟨c4, (ExecBounded.loop_iter hc hbody hc4).mono (by omega), hIc4⟩
  obtain ⟨c4, hc4, hIc4⟩ := haux len' 0 x (by omega) hI0
  exact ⟨c4, hc4, hIc4.2.2.2.1, fun t ht => hIc4.2.2.2.2.2 t ht ht, hIc4.2.2.2.2.1⟩

/-- Helper: single pyramid reduction step `pyramidBody` transforms `row` of length `len' + 2r`
at `curBase` into `nextRow` of length `len'` at `nxtBase` and swaps `rCur`/`rNxt`. -/
private theorem exec_pyramidBody {w L hBase curBase nxtBase r len' : ℕ}
    {h : LocalRule r} {row : Fin (len' + 2 * r) → Bool} {u : Data 19}
    (hH : HoldsRuleTable hBase r h u.mem)
    (hdisj_hn : hBase + 2 ^ (2 * r + 1) ≤ nxtBase ∨ nxtBase + len' ≤ hBase)
    (hdisj_cn : curBase + (len' + 2 * r) ≤ nxtBase ∨ nxtBase + len' ≤ curBase)
    (hL_h : hBase + 2 ^ (2 * r + 1) ≤ L)
    (hL_cur : curBase + (len' + 2 * r) ≤ L)
    (hL_nxt : nxtBase + len' ≤ L)
    (hfitL : Fits w L) (hfitMod : Fits w (2 * 2 ^ (2 * r + 1)))
    (hrow : ∀ i : Fin (len' + 2 * r), u.mem (curBase + i.val) = (row i).toNat)
    (hrH : u.regs rH = hBase) (hrCur : u.regs rCur = curBase) (hrNxt : u.regs rNxt = nxtBase)
    (hrTwoR : u.regs rTwoR = 2 * r) (hrMod : u.regs rModH = 2 ^ (2 * r + 1))
    (hrOne : u.regs rOne = 1) (hrLen : u.regs rLen = len' + 2 * r) (hlen'_pos : 1 ≤ len') :
    ∃ c5 : Data 19,
      ExecBounded w L pyramidBody u c5 (13 * len' + 14 * r + 15) ∧
      Modifies (Block.mk nxtBase len').footprint u.mem c5.mem ∧
      (∀ t : ℕ, (ht : t < len') → c5.mem (nxtBase + t) =
        (h (fun i : Fin (2 * r + 1) => row ⟨t + i.val, by omega⟩)).toNat) ∧
      c5.regs rCur = nxtBase ∧
      c5.regs rNxt = curBase ∧
      c5.regs rLen = len' ∧
      ∀ i : Fin 19, i ≠ rIdx → i ≠ rWin → i ≠ rTmp → i ≠ rAddr → i ≠ rLen →
        i ≠ rCur → i ≠ rNxt → c5.regs i = u.regs i := by
  have h0fit : Fits w 0 := fits_zero w
  have h2r_lt : 2 * r < len' + 2 * r := by omega
  let c1a := u.set rWin 0
  let c1 := c1a.set rIdx 0
  have hc1a : ExecBounded (B := .standard) w L (ram[rWin ← #0]) u c1a 1 := ExecBounded.const h0fit
  have hc1b : ExecBounded (B := .standard) w L (ram[rIdx ← #0]) c1a c1 1 := ExecBounded.const h0fit
  obtain ⟨c2, hc2_exec, hc2_mem, hc2_win, hc2_frame⟩ :=
    exec_initWinLoop (w := w) (L := L) (curBase := curBase) (len := len' + 2 * r)
      (r := r) (row := row) (x := c1) h2r_lt hL_cur hfitL hfitMod
      (fun i => by simpa [c1, c1a] using hrow i)
      (by wram_simp [c1, c1a, hrCur]) (by wram_simp [c1, c1a, hrTwoR])
      (by wram_simp [c1, c1a, hrOne]) (by wram_simp [c1]) (by wram_simp [c1, c1a])
  have hc2_len : c2.regs rLen = len' + 2 * r :=
    (hc2_frame rLen (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [c1, c1a,
      hrLen])
  have hc2_2r : c2.regs rTwoR = 2 * r :=
    (hc2_frame rTwoR (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [c1, c1a,
      hrTwoR])
  let c3a := c2.set rLen len'
  let c3 := c3a.set rIdx 0
  have hc3a : ExecBounded w L (ram[rLen ← rLen - rTwoR]) c2 c3a 1 := by
    have hsub : len' + 2 * r - 2 * r = len' := by omega
    simpa [c3a, BinOp.eval, hc2_len, hc2_2r, hsub] using
      ExecBounded.bin (w := w) (L := L) (f := .sub) (d := rLen) (i := rLen) (j := rTwoR) (x := c2)
        (by rw [hc2_len, hc2_2r]; exact hfitL.of_le (by simp only [BinOp.eval]; omega))
  have hc3b : ExecBounded (B := .standard) w L (ram[rIdx ← #0]) c3a c3 1 := ExecBounded.const h0fit
  have hc3_reg : ∀ i : Fin 19, i ≠ rIdx → i ≠ rWin → i ≠ rTmp → i ≠ rAddr → i ≠ rLen →
      c3.regs i = u.regs i := by
    intro i h1 h2 h3 h4 h5
    have : c3.regs i = c2.regs i := by wram_simp [c3, c3a, h1, h5]
    rw [this, hc2_frame i h1 h2 h3 h4]
    wram_simp [c1, c1a, h1, h2]
  obtain ⟨c4, hc4_exec, hc4_Mod, hc4_Out, hc4_frame⟩ :=
    exec_slideWinLoop (w := w) (L := L) (hBase := hBase) (curBase := curBase)
      (nxtBase := nxtBase) (r := r) (len' := len') (h := h) (row := row) (x := c3)
      (by simpa [c3, c3a, hc2_mem, c1,
        c1a] using hH) hdisj_hn hdisj_cn hL_h hL_cur hL_nxt hfitL hfitMod
      (fun i => by simpa [c3, c3a, hc2_mem, c1, c1a] using hrow i)
      ((hc3_reg rH (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrH)
      ((hc3_reg rCur (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrCur)
      ((hc3_reg rNxt (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrNxt)
      ((hc3_reg rTwoR (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrTwoR)
      ((hc3_reg rModH (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrMod)
      ((hc3_reg rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrOne)
      (by wram_simp [c3, c3a]) (by wram_simp [c3])
      (by wram_simp [c3, c3a, hc2_win])
  have hc4_reg : ∀ i : Fin 19, i ≠ rIdx → i ≠ rWin → i ≠ rTmp → i ≠ rAddr → i ≠ rLen →
      c4.regs i = u.regs i := by
    intro i h1 h2 h3 h4 h5
    rw [hc4_frame i h1 h2 h3 h4, hc3_reg i h1 h2 h3 h4 h5]
  let c5a := c4.set rTmp curBase
  let c5b := c5a.set rCur nxtBase
  let c5 := c5b.set rNxt curBase
  have hc5a : ExecBounded (B := .standard) w L (ram[rTmp ← rCur]) c4 c5a 1 := by
    have h1 : c4.regs rCur = curBase :=
      (hc4_reg rCur (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrCur
    simpa [c5a, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L) (d := rTmp) (s :=
      rCur) (x := c4)
  have hc5b : ExecBounded (B := .standard) w L (ram[rCur ← rNxt]) c5a c5b 1 := by
    have h1 : c5a.regs rNxt = nxtBase := by
      wram_simp [c5a,
        (hc4_reg rNxt (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrNxt]
    simpa [c5b, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L) (d := rCur) (s :=
      rNxt) (x := c5a)
  have hc5c : ExecBounded (B := .standard) w L (ram[rNxt ← rTmp]) c5b c5 1 := by
    have h1 : c5b.regs rTmp = curBase := by wram_simp [c5b, c5a]
    simpa [c5, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L) (d := rNxt) (s :=
      rTmp) (x := c5b)
  have htotal : ExecBounded w L pyramidBody u c5 (13 * len' + 14 * r + 15) := by
    unfold pyramidBody
    exact (hc1a.seq (hc1b.seq (hc2_exec.seq (hc3a.seq (hc3b.seq (hc4_exec.seq
      (hc5a.seq (hc5b.seq hc5c)))))))).mono (by omega)
  refine ⟨c5, htotal, ?_, ?_, by wram_simp [c5, c5b], by wram_simp [c5], ?_, ?_⟩
  · simpa [c5, c5b, c5a, c3, c3a, hc2_mem, c1, c1a] using hc4_Mod
  · intro t ht; simpa [c5, c5b, c5a] using hc4_Out t ht
  · have hlen_c4 : c4.regs rLen = len' :=
      (hc4_frame rLen (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [c3,
        c3a])
    wram_simp [c5, c5b, c5a, hlen_c4]
  · intro i h1 h2 h3 h4 h5 h6 h7
    have : c5.regs i = c4.regs i := by wram_simp [c5, c5b, c5a, h3, h6, h7]
    rw [this, hc4_reg i h1 h2 h3 h4 h5]

private theorem ruleFold_zero_eq {r m : ℕ} (h : LocalRule r) (hm : m = 0)
    (row : Fin (2 * (m * r) + 1) → Bool) :
    row ⟨0, by simp⟩ = ruleFold h m row := by
  subst hm; rfl

private theorem ruleFold_step_eq {r m n : ℕ} (h : LocalRule r) (hmn : n = m + 1)
    (row : Fin (2 * (n * r) + 1) → Bool) :
    ruleFold h m (pyramidStep h (m := 2 * (m * r))
      (fun i => row ⟨i.val, by subst hmn; have := i.isLt; nlinarith⟩)) =
    ruleFold h n row := by
  subst hmn; rfl

/-- Main execution theorem for `FastFold.code`: for `r ≥ 1` and `k ≥ 1`, constructs the full
colored De Bruijn graph `Bᶠ` (and rule table `h^{(k)}`) in at most
`2^(2kr + 1) * (26 * r * k^2 + 64 * r * k + 46) + 6` Word RAM instructions, with every memory
access strictly below `L`. -/
theorem execBounded {w L r k hBase buf0Base buf1Base tableBase : ℕ} {h : LocalRule r}
    {x : Data 19}
    (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hH : HoldsRuleTable hBase r h x.mem)
    -- Pairwise disjointness of the 4 memory regions (`hBase`, `buf0`, `buf1`, `tableBase`).
    (hdisj_hb0 : hBase + 2 ^ (2 * r + 1) ≤ buf0Base ∨ buf0Base + (2 * k * r + 1) ≤ hBase)
    (hdisj_hb1 : hBase + 2 ^ (2 * r + 1) ≤ buf1Base ∨ buf1Base + (2 * k * r + 1) ≤ hBase)
    (hdisj_ht : hBase + 2 ^ (2 * r + 1) ≤ tableBase ∨ tableBase + 4 * 2 ^ (2 * k * r) ≤ hBase)
    (hdisj_b01 : buf0Base + (2 * k * r + 1) ≤ buf1Base ∨ buf1Base + (2 * k * r + 1) ≤ buf0Base)
    (hdisj_b0t : buf0Base + (2 * k * r + 1) ≤ tableBase ∨
      tableBase + 4 * 2 ^ (2 * k * r) ≤ buf0Base)
    (hdisj_b1t : buf1Base + (2 * k * r + 1) ≤ tableBase ∨
      tableBase + 4 * 2 ^ (2 * k * r) ≤ buf1Base)
    -- Address bounds `< L`.
    (hL_h : hBase + 2 ^ (2 * r + 1) ≤ L)
    (hL_b0 : buf0Base + (2 * k * r + 1) ≤ L)
    (hL_b1 : buf1Base + (2 * k * r + 1) ≤ L)
    (hL_t : tableBase + 4 * 2 ^ (2 * k * r) ≤ L)
    (hfitL : Fits w L)
    (hfitMod : Fits w (2 * 2 ^ (2 * r + 1)))
    -- Register preconditions.
    (hrH : x.regs rH = hBase)
    (hrBuf0 : x.regs rBuf0 = buf0Base)
    (hrBuf1 : x.regs rBuf1 = buf1Base)
    (hrTable : x.regs rTable = tableBase)
    (hrK : x.regs rK = k)
    (hrTwoR : x.regs rTwoR = 2 * r)
    (hrModH : x.regs rModH = 2 ^ (2 * r + 1))
    (hrV : x.regs rV = 2 ^ (2 * k * r)) :
    ∃ y : Data 19,
      ExecBounded w L code x y
        (2 ^ (2 * k * r + 1) * (26 * r * k ^ 2 + 64 * r * k + 46) + 6) ∧
      HoldsDeBruijnGraph tableBase (k * r) (ruleFold h k) y.mem ∧
      HoldsRuleTable hBase r h y.mem ∧
      Modifies
        ((Block.mk buf0Base (2 * k * r + 1)).footprint ∪
         (Block.mk buf1Base (2 * k * r + 1)).footprint ∪
         (Block.mk tableBase (4 * 2 ^ (2 * k * r))).footprint) x.mem y.mem ∧
      y.regs rH = hBase ∧
      y.regs rBuf0 = buf0Base ∧
      y.regs rBuf1 = buf1Base ∧
      y.regs rTable = tableBase ∧
      y.regs rK = k ∧
      y.regs rTwoR = 2 * r ∧
      y.regs rModH = 2 ^ (2 * r + 1) ∧
      y.regs rV = 2 ^ (2 * k * r) := by
  set V : ℕ := 2 ^ (2 * k * r)
  set W : ℕ := 2 * k * r + 1
  set Fbuf : Finset ℕ :=
    (Block.mk buf0Base W).footprint ∪
    (Block.mk buf1Base W).footprint
  set Fset : Finset ℕ :=
    Fbuf ∪ (Block.mk tableBase (4 * V)).footprint
  have hVpos : 1 ≤ V := Nat.one_le_two_pow
  have h2V : 2 * V = 2 ^ (2 * k * r + 1) := by dsimp [V]; ring
  have h4V : 4 * V = 2 * (2 * V) := by ring
  have hW_pos : 1 ≤ W := by omega
  have hkr_ge_r : r ≤ k * r := Nat.le_mul_of_pos_left r hk
  have h1fit : Fits w 1 := hfitL.of_le (by omega)
  have h0fit : Fits w 0 := fits_zero w
  have h2V_fit : Fits w (2 * V) := hfitL.of_le (by omega)
  have hW_fit : Fits w W := hfitL.of_le (by omega)
  have hH_disj : ∀ u < 2 ^ (2 * r + 1), hBase + u ∉ Fset := by
    intro u hu hmem
    simp only [Fset, Fbuf, Finset.mem_union, Block.mem_footprint, Block.Owns] at hmem
    rcases hmem with (h1 | h2) | h3 <;> omega
  have ht_not_buf : ∀ a : ℕ, tableBase ≤ a → a < tableBase + 4 * V → a ∉ Fbuf := by
    intro a ha1 ha2 hm
    simp only [Fbuf, Finset.mem_union, Block.mem_footprint, Block.Owns] at hm
    rcases hm with hm | hm <;> omega
  -- Helper: writing to `buf0` or `buf1` is inside `Fset`.
  have hmod_b0 : ∀ (m : ℕ → ℕ) (i : ℕ) (v : ℕ), i < W →
      Modifies Fset m (Function.update m (buf0Base + i) v) := by
    intro m i v hi a ha
    have hne : a ≠ buf0Base + i := by
      intro h; apply ha; subst h
      simp only [Fset, Fbuf, Finset.mem_union, Block.mem_footprint, Block.Owns]
      left; left; omega
    exact Function.update_of_ne hne v m
  have hmod_b1 : ∀ (m : ℕ → ℕ) (i : ℕ) (v : ℕ), i < W →
      Modifies Fset m (Function.update m (buf1Base + i) v) := by
    intro m i v hi a ha
    have hne : a ≠ buf1Base + i := by
      intro h; apply ha; subst h
      simp only [Fset, Fbuf, Finset.mem_union, Block.mem_footprint, Block.Owns]
      left; right; omega
    exact Function.update_of_ne hne v m
  have hmod_t : ∀ (m : ℕ → ℕ) (a v : ℕ), tableBase ≤ a → a < tableBase + 4 * V →
      Modifies Fset m (Function.update m a v) := by
    intro m a v ha1 ha2 b hb
    have hne : b ≠ a := by
      intro h; apply hb; subst h
      simp only [Fset, Finset.mem_union, Block.mem_footprint, Block.Owns]
      right; omega
    exact Function.update_of_ne hne v m
  -- Initial 4 instructions of `code`.
  let x0a := x.set rOne 1
  let x0b := x0a.set rZero 0
  let x0c := x0b.set rJ 0
  let x1 := x0c.set rTwoV (2 * V)
  have hinit1 : ExecBounded (B := .standard) w L (ram[rOne ← #1]) x x0a 1 :=
    ExecBounded.const h1fit
  have hinit2 : ExecBounded (B := .standard) w L (ram[rZero ← #0]) x0a x0b 1 :=
    ExecBounded.const h0fit
  have hinit3 : ExecBounded (B := .standard) w L (ram[rJ ← #0]) x0b x0c 1 :=
    ExecBounded.const h0fit
  have hinit4 : ExecBounded w L (ram[rTwoV ← rV + rV]) x0c x1 1 := by
    have hx0c_V : x0c.regs rV = V := by wram_simp [x0c, x0b, x0a, hrV, V]
    have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTwoV) (i := rV) (j := rV)
      (x := x0c) (by rw [hx0c_V]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    simpa [x1, BinOp.eval, hx0c_V, two_mul] using this
  -- Outer loop invariant after processing `j` edges (`0 ≤ j ≤ 2 * V`).
  let IOuter (j : ℕ) (y : Data 19) : Prop :=
    j ≤ 2 * V ∧
    y.regs rH = hBase ∧
    y.regs rBuf0 = buf0Base ∧
    y.regs rBuf1 = buf1Base ∧
    y.regs rTable = tableBase ∧
    y.regs rK = k ∧
    y.regs rTwoR = 2 * r ∧
    y.regs rModH = 2 ^ (2 * r + 1) ∧
    y.regs rV = V ∧
    y.regs rTwoV = 2 * V ∧
    y.regs rOne = 1 ∧
    y.regs rZero = 0 ∧
    y.regs rJ = j ∧
    HoldsRuleTable hBase r h y.mem ∧
    Modifies Fset x.mem y.mem ∧
    ∀ u : ℕ, u < j →
      y.mem (tableBase + 2 * u) = u % V ∧
      y.mem (tableBase + 2 * u + 1) = (ruleFold h k (natToBits (2 * (k * r) + 1) u)).toNat
  have hIOuter0 : IOuter 0 x1 := by
    refine ⟨by omega, by wram_simp [x1, x0c, x0b, x0a, hrH],
      by wram_simp [x1, x0c, x0b, x0a, hrBuf0], by wram_simp [x1, x0c, x0b, x0a, hrBuf1],
      by wram_simp [x1, x0c, x0b, x0a, hrTable], by wram_simp [x1, x0c, x0b, x0a, hrK],
      by wram_simp [x1, x0c, x0b, x0a, hrTwoR], by wram_simp [x1, x0c, x0b, x0a, hrModH],
      by wram_simp [x1, x0c, x0b, x0a, hrV, V], by wram_simp [x1],
      by wram_simp [x1, x0c, x0b, x0a], by wram_simp [x1, x0c, x0b], by wram_simp [x1, x0c],
      hH, Modifies.refl _ _, fun u hu => by omega⟩
  -- Prove a single outer iteration `edgeBody` from `IOuter j y` (`j < 2 * V`).
  have hedge_step : ∀ (j : ℕ) (y : Data 19), j < 2 * V → IOuter j y →
      ∃ z : Data 19,
        ExecBounded w L edgeBody y z (26 * r * k ^ 2 + 64 * r * k + 44) ∧
        IOuter (j + 1) z := by
    intro j y hj hy
    obtain ⟨_, yrH, yrB0, yrB1, yrT, yrK, yr2R, yrMod, yrV, yr2V, yr1, yr0, yrJ,
      yH, yMod, yEdges⟩ := hy
    -- Part A: Setup before unpack (`rCur ← rBuf0; rNxt ← rBuf1; rLen ← rK * rTwoR; ...; rWin ←
    -- rJ`).
    let a1 := y.set rCur buf0Base
    let a2 := a1.set rNxt buf1Base
    let a3 := a2.set rLen (2 * k * r)
    let a4 := a3.set rLen W
    let a5 := a4.set rIdx W
    let a6 := a5.set rWin j
    have ha1 : ExecBounded (B := .standard) w L (ram[rCur ← rBuf0]) y a1 1 := by
      simpa [a1, yrB0] using
        ExecBounded.copy (B := .standard) (w := w) (L := L) (d := rCur) (s := rBuf0) (x := y)
    have ha2 : ExecBounded (B := .standard) w L (ram[rNxt ← rBuf1]) a1 a2 1 := by
      have ha1_B1 : a1.regs rBuf1 = buf1Base := by wram_simp [a1, yrB1]
      simpa [a2, ha1_B1] using
        ExecBounded.copy (B := .standard) (w := w) (L := L) (d := rNxt) (s := rBuf1) (x := a1)
    have ha3 : ExecBounded w L (ram[rLen ← rK * rTwoR]) a2 a3 1 := by
      have ha2_K : a2.regs rK = k := by wram_simp [a2, a1, yrK]
      have ha2_2R : a2.regs rTwoR = 2 * r := by wram_simp [a2, a1, yr2R]
      have hmul : k * (2 * r) = 2 * k * r := by ring
      have := ExecBounded.bin (w := w) (L := L) (f := .mul) (d := rLen) (i := rK) (j := rTwoR)
        (x := a2) (by rw [ha2_K, ha2_2R]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      simpa [a3, BinOp.eval, ha2_K, ha2_2R, hmul] using this
    have ha4 : ExecBounded w L (ram[rLen ← rLen + rOne]) a3 a4 1 := by
      have ha3_Len : a3.regs rLen = 2 * k * r := by wram_simp [a3]
      have ha3_1 : a3.regs rOne = 1 := by wram_simp [a3, a2, a1, yr1]
      have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rLen) (i := rLen) (j := rOne)
        (x := a3) (by rw [ha3_Len, ha3_1]; exact hW_fit)
      simpa [a4, BinOp.eval, ha3_Len, ha3_1, W] using this
    have ha5 : ExecBounded (B := .standard) w L (ram[rIdx ← rLen]) a4 a5 1 := by
      have ha4_Len : a4.regs rLen = W := by wram_simp [a4]
      simpa [a5, ha4_Len] using
        ExecBounded.copy (B := .standard) (w := w) (L := L) (d := rIdx) (s := rLen) (x := a4)
    have ha6 : ExecBounded (B := .standard) w L (ram[rWin ← rJ]) a5 a6 1 := by
      have ha5_J : a5.regs rJ = j := by wram_simp [a5, a4, a3, a2, a1, yrJ]
      simpa [a6, ha5_J] using
        ExecBounded.copy (B := .standard) (w := w) (L := L) (d := rWin) (s := rJ) (x := a5)
    -- Part B: Unpack loop (`W` iterations) filling `buf0` with `natToBits W j`.
    have hW_assoc : W = 2 * (k * r) + 1 := by dsimp [W]; ring
    obtain ⟨u0, hu0_exec, hu0_Mod, hu0_Mem, hu0_frame⟩ :=
      exec_unpackLoop (w := w) (L := L) (curBase := buf0Base) (W := W) (j := j) (x := a6)
        (by omega) (h2V_fit.of_le (by omega)) hfitL
        (by wram_simp [a6, a5, a4, a3, a2, a1]) (by wram_simp [a6, a5]) (by wram_simp [a6])
        (by wram_simp [a6, a5, a4, a3, a2, a1, yr1]) (by wram_simp [a6, a5, a4, a3, a2, a1, yr0])
    -- Part C: Pyramid reduction loop (`k` iterations, `s = 0 .. k - 1`).
    let IPyr (s : ℕ) (u : Data 19) : Prop :=
      s ≤ k ∧
      u.regs rH = hBase ∧ u.regs rBuf0 = buf0Base ∧ u.regs rBuf1 = buf1Base ∧
      u.regs rTable = tableBase ∧ u.regs rK = k ∧ u.regs rTwoR = 2 * r ∧
      u.regs rModH = 2 ^ (2 * r + 1) ∧ u.regs rV = V ∧ u.regs rOne = 1 ∧
      u.regs rZero = 0 ∧ u.regs rJ = j ∧
      ((u.regs rCur = buf0Base ∧ u.regs rNxt = buf1Base) ∨
       (u.regs rCur = buf1Base ∧ u.regs rNxt = buf0Base)) ∧
      u.regs rLen = 2 * ((k - s) * r) + 1 ∧
      Modifies Fbuf y.mem u.mem ∧
      ∃ row : Fin (2 * ((k - s) * r) + 1) → Bool,
        ruleFold h (k - s) row = ruleFold h k (natToBits (2 * (k * r) + 1) j) ∧
        ∀ i : Fin (2 * ((k - s) * r) + 1), u.mem (u.regs rCur + i.val) = (row i).toNat
    have hIPyr0 : IPyr 0 u0 := by
      have hfu := fun (i : Fin 19) h1 h2 h3 h4 => hu0_frame i h1 h2 h3 h4
      refine ⟨Nat.zero_le k,
        (hfu rH (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yrH]),
        (hfu rBuf0 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yrB0]),
        (hfu rBuf1 (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yrB1]),
        (hfu rTable (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5,
          a4, a3, a2, a1, yrT]),
        (hfu rK (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yrK]),
        (hfu rTwoR (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yr2R]),
        (hfu rModH (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yrMod]),
        (hfu rV (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yrV]),
        (hfu rOne (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yr1]),
        (hfu rZero (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yr0]),
        (hfu rJ (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6, a5, a4,
          a3, a2, a1, yrJ]),
        Or.inl ⟨(hfu rCur (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6,
          a5, a4, a3, a2, a1]),
                (hfu rNxt (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [a6,
                  a5, a4, a3, a2, a1])⟩,
        (hfu rLen (by decide) (by decide) (by decide) (by decide)).trans (by
          have : a6.regs rLen = W := by wram_simp [a6, a5, a4]
          rw [this, hW_assoc, Nat.sub_zero]),
        ?_,
        fun i => natToBits (2 * (k * r) +
          1) j ⟨i.val, by simpa [Nat.sub_zero] using i.isLt⟩, ?_, ?_⟩
      · intro a ha
        exact hu0_Mod a (fun hm => ha (by
          simp only [Fbuf, Finset.mem_union]
          left; exact hm))
      · simp [Nat.sub_zero]
      · intro i
        have hcur : u0.regs rCur = buf0Base :=
          (hfu rCur (by decide) (by decide) (by decide) (by decide)).trans
            (by wram_simp [a6, a5, a4, a3, a2, a1])
        rw [hcur]
        have hi : i.val < W := by have := i.isLt; simp only [Nat.sub_zero] at this; omega
        rw [hu0_Mem i.val hi, natToBits_get_eq, natToBits_get_eq]
        have hsub : W - 1 - i.val = 2 * (k * r) + 1 - 1 - i.val := by omega
        rw [hsub]
    have hpyr_step : ∀ (s : ℕ) (u : Data 19), s < k → IPyr s u →
        ∃ u' : Data 19,
          ExecBounded w L pyramidBody u u' (26 * r * k + 18 * r + 28) ∧
          IPyr (s + 1) u' := by
      intro s u hs hu
      obtain ⟨_, urH, urB0, urB1, urT, urK, ur2R, urMod, urV, ur1, ur0, urJ, hcur_nxt,
        urLen, uMod, row, hrow_fold, hrow_mem⟩ := hu
      have hH_u : HoldsRuleTable hBase r h u.mem :=
        holdsRuleTable_of_modifies yH uMod (fun m hm hmem => hH_disj m hm (by
          simp only [Fset, Finset.mem_union]; left; exact hmem))
      set len' : ℕ := 2 * ((k - (s + 1)) * r) + 1
      have hlen'_eq : len' + 2 * r = 2 * ((k - s) * r) + 1 := by
        have h1 : k - s = (k - (s + 1)) + 1 := by omega
        dsimp [len']; rw [h1, Nat.succ_mul]; ring
      have hlen'_leW : len' ≤ W := by
        have := Nat.mul_le_mul_right r (Nat.sub_le k (s + 1)); omega
      have hlen_leW : len' + 2 * r ≤ W := by
        have := Nat.mul_le_mul_right r (Nat.sub_le k s); omega
      let rowCast : Fin (len' + 2 * r) → Bool := fun i => row ⟨i.val, by omega⟩
      have hdisj_hn : hBase + 2 ^ (2 * r + 1) ≤ u.regs rNxt ∨ u.regs rNxt + len' ≤ hBase := by
        rcases hcur_nxt with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn]
        · exact hdisj_hb1.imp id (fun h => by omega)
        · exact hdisj_hb0.imp id (fun h => by omega)
      have hdisj_cn : u.regs rCur + (len' + 2 * r) ≤ u.regs rNxt ∨
        u.regs rNxt + len' ≤ u.regs rCur := by
        rcases hcur_nxt with ⟨hc, hn⟩ | ⟨hc, hn⟩ <;> rw [hc, hn]
        · exact hdisj_b01.imp (fun h => by omega) (fun h => by omega)
        · exact hdisj_b01.symm.imp (fun h => by omega) (fun h => by omega)
      have hL_cur : u.regs rCur + (len' + 2 * r) ≤ L := by
        rcases hcur_nxt with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> omega
      have hL_nxt : u.regs rNxt + len' ≤ L := by
        rcases hcur_nxt with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn] <;> omega
      obtain ⟨c5, hc5_exec, hc5_Mod, hc5_Out, hc5_Cur, hc5_Nxt, hc5_Len, hc5_reg⟩ :=
        exec_pyramidBody (w := w) (L := L) (hBase := hBase) (curBase := u.regs rCur)
          (nxtBase := u.regs rNxt) (r := r) (len' := len') (h := h) (row := rowCast) (u := u)
          hH_u hdisj_hn hdisj_cn hL_h hL_cur hL_nxt hfitL hfitMod
          (fun i => hrow_mem ⟨i.val, by omega⟩)
          urH rfl rfl ur2R urMod ur1 (by rw [urLen, hlen'_eq]) (by dsimp [len']; omega)
      have hpyr_total : ExecBounded w L pyramidBody u c5 (26 * r * k + 18 * r + 28) :=
        hc5_exec.mono (by
          have : 13 * len' ≤ 13 * W := Nat.mul_le_mul_left 13 hlen'_leW
          have : 13 * W = 26 * r * k + 13 := by dsimp [W]; ring
          omega)
      let nextRow : Fin len' → Bool :=
        pyramidStep h (m := 2 * ((k - (s + 1)) * r)) (fun i => row ⟨i.val, by omega⟩)
      have hc5_ModF : Modifies Fbuf y.mem c5.mem := by
        intro a ha
        have hna : a ∉ (Block.mk (u.regs rNxt) len').footprint := by
          intro hm; apply ha
          simp only [Fbuf, Finset.mem_union, Block.mem_footprint, Block.Owns] at hm ⊢
          rcases hcur_nxt with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn] at hm
          · right; omega
          · left; omega
        exact (hc5_Mod a hna).trans (uMod a ha)
      refine ⟨c5, hpyr_total, by omega,
        (hc5_reg rH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans urH,
        (hc5_reg rBuf0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans urB0,
        (hc5_reg rBuf1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans urB1,
        (hc5_reg rTable (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans urT,
        (hc5_reg rK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans urK,
        (hc5_reg rTwoR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ur2R,
        (hc5_reg rModH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans urMod,
        (hc5_reg rV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans urV,
        (hc5_reg rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ur1,
        (hc5_reg rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ur0,
        (hc5_reg rJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans urJ,
        ?_, hc5_Len, hc5_ModF, nextRow, ?_, ?_⟩
      · rcases hcur_nxt with ⟨hca, hna⟩ | ⟨hca, hna⟩
        · right; exact ⟨hc5_Cur.trans hna, hc5_Nxt.trans hca⟩
        · left; exact ⟨hc5_Cur.trans hna, hc5_Nxt.trans hca⟩
      · rw [← hrow_fold]
        exact ruleFold_step_eq h (by omega) row
      · intro i
        rw [hc5_Cur]
        simpa [nextRow, pyramidStep_apply, rowCast] using hc5_Out i.val i.isLt
    have hpyr_loop : ∃ u1 : Data 19,
        ExecBounded w L (.loop (.lt rOne rLen) pyramidBody) u0 u1
          (k * (26 * r * k + 18 * r + 30) + 2) ∧
        IPyr k u1 := by
      have haux : ∀ (rem s : ℕ) (u : Data 19), s + rem = k → IPyr s u →
          ∃ u1 : Data 19,
            ExecBounded w L (.loop (.lt rOne rLen) pyramidBody) u u1
              (rem * (26 * r * k + 18 * r + 30) + 2) ∧
            IPyr k u1 := by
        intro rem
        induction rem with
        | zero =>
          intro s u hs hu
          have hseq : s = k := by omega
          subst hseq
          refine ⟨u, ?_, hu⟩
          simpa using ExecBounded.loop_exit (show ¬(Cond.lt rOne rLen).Holds u by
            simp [Cond.Holds, hu.2.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
        | succ rem ih =>
          intro s u hs hu
          obtain ⟨u', hu', hIu'⟩ := hpyr_step s u (by omega) hu
          obtain ⟨u1, hu1, hIu1⟩ := ih (s + 1) u' (by omega) hIu'
          have hc : (Cond.lt rOne rLen).Holds u := by
            have hks : 1 ≤ k - s := by omega
            have hrpos : 1 ≤ (k - s) * r := Nat.mul_pos hks hr
            simp [Cond.Holds, hu.2.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            omega
          exact ⟨u1, (ExecBounded.loop_iter hc hu' hu1).mono (by linarith), hIu1⟩
      exact haux k 0 u0 (by omega) hIPyr0
    obtain ⟨u1, hu1_exec, hu1_I⟩ := hpyr_loop
    -- Part D: Store edge `j` (`target = j % V`, `color = cur[0]`) and increment `rJ`.
    obtain ⟨_, u1H, u1B0, u1B1, u1T, u1K, u12R, u1Mod, u1V, u11, u10, u1J, u1CurNxt, u1Len,
      u1ModF, rowF, hrowF_fold, hrowF_mem⟩ := hu1_I
    have hcur0_eq : u1.mem (u1.regs rCur) =
        (ruleFold h k (natToBits (2 * (k * r) + 1) j)).toNat := by
      have h0 := hrowF_mem ⟨0, by simp⟩
      simp only [Nat.add_zero] at h0
      rw [h0, ← hrowF_fold]
      congr 1
      exact ruleFold_zero_eq h (Nat.sub_self k) rowF
    have hcur_lt_L : u1.regs rCur < L := by
      rcases u1CurNxt with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> omega
    have hjmod : (if j < V then j else j - V) = j % V := by
      split_ifs with hlt
      · exact (Nat.mod_eq_of_lt hlt).symm
      · have : j = V + (j - V) := by omega
        conv_rhs => rw [this]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    let d1 := u1.set rTmp (j % V)
    let d2 := d1.set rAddr (j + j)
    let d3 := d2.set rAddr (tableBase + 2 * j)
    let d4 := d3.write (tableBase + 2 * j) (j % V)
    let d5 := d4.set rAddr (tableBase + 2 * j + 1)
    let d6 := d5.set rTmp (ruleFold h k (natToBits (2 * (k * r) + 1) j)).toNat
    let d7 := d6.write (tableBase + 2 * j + 1) (ruleFold h k (natToBits (2 * (k * r) + 1) j)).toNat
    let d8 := d7.set rJ (j + 1)
    have hd1 : ExecBounded w L
        (.branch (.lt rJ rV) (ram[rTmp ← rJ]) (ram[rTmp ← rJ - rV])) u1 d1 3 := by
      by_cases hlt : j < V
      · have hc : (Cond.lt rJ rV).Holds u1 := by simp [Cond.Holds, u1J, u1V, hlt]
        have hpos : ExecBounded (B := .standard) w L (ram[rTmp ← rJ]) u1 d1 1 := by
          have hjv : j % V = j := Nat.mod_eq_of_lt hlt
          simpa [d1, u1J, hjv] using
            ExecBounded.copy (B := .standard) (w := w) (L := L) (d := rTmp) (s := rJ) (x := u1)
        exact (ExecBounded.branch_pos hc hpos).mono (by omega)
      · have hc : ¬(Cond.lt rJ rV).Holds u1 := by simp [Cond.Holds, u1J, u1V, hlt]
        have hneg : ExecBounded w L (ram[rTmp ← rJ - rV]) u1 d1 1 := by
          have hjv : j - V = j % V := by rw [← hjmod]; simp [hlt]
          have := ExecBounded.bin (w := w) (L := L) (f := .sub) (d := rTmp) (i := rJ) (j := rV)
            (x := u1) (by rw [u1J, u1V]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
          simpa [d1, BinOp.eval, u1J, u1V, hjv] using this
        exact (ExecBounded.branch_neg hc hneg).mono (by omega)
    have hd2 : ExecBounded w L (ram[rAddr ← rJ + rJ]) d1 d2 1 := by
      have hd1_J : d1.regs rJ = j := by wram_simp [d1, u1J]
      simpa [d2, BinOp.eval, hd1_J] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rAddr) (i := rJ) (j := rJ) (x := d1)
          (by rw [hd1_J]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have hd3 : ExecBounded w L (ram[rAddr ← rTable + rAddr]) d2 d3 1 := by
      have hd2_T : d2.regs rTable = tableBase := by wram_simp [d2, d1, u1T]
      have hd2_A : d2.regs rAddr = j + j := by wram_simp [d2]
      have h2j : j + j = 2 * j := by ring
      simpa [d3, BinOp.eval, hd2_T, hd2_A, h2j] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rAddr) (i := rTable) (j := rAddr) (x :=
          d2)
          (by rw [hd2_T, hd2_A]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have hd4 : ExecBounded (B := .standard) w L (ram[*rAddr ← rTmp]) d3 d4 1 := by
      have hd3_A : d3.regs rAddr = tableBase + 2 * j := by wram_simp [d3]
      have hd3_T : d3.regs rTmp = j % V := by wram_simp [d3, d2, d1]
      simpa [d4, hd3_A, hd3_T] using
        ExecBounded.store (B := .standard) (w := w) (L := L) (a := rAddr) (s := rTmp) (x := d3)
          (by rw [hd3_A]; omega)
    have hd5 : ExecBounded w L (ram[rAddr ← rAddr + rOne]) d4 d5 1 := by
      have hd4_A : d4.regs rAddr = tableBase + 2 * j := by wram_simp [d4, d3]
      have hd4_1 : d4.regs rOne = 1 := by wram_simp [d4, d3, d2, d1, u11]
      simpa [d5, BinOp.eval, hd4_A, hd4_1] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rAddr) (i := rAddr) (j := rOne) (x :=
          d4)
          (by rw [hd4_A, hd4_1]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have hd6 : ExecBounded (B := .standard) w L (ram[rTmp ← *rCur]) d5 d6 1 := by
      have hd5_C : d5.regs rCur = u1.regs rCur := by wram_simp [d5, d4, d3, d2, d1]
      have hcur_d5 : d5.mem (d5.regs rCur) =
          (ruleFold h k (natToBits (2 * (k * r) + 1) j)).toNat := by
        rw [hd5_C]
        have hne : u1.regs rCur ≠ tableBase + 2 * j := by
          rcases u1CurNxt with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> omega
        simp only [d5, d4, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
        exact hcur0_eq
      simpa [d6, hcur_d5] using
        ExecBounded.load (B := .standard) (w := w) (L := L) (d := rTmp) (a := rCur) (x := d5)
          (by rw [hd5_C]; exact hcur_lt_L)
    have hd7 : ExecBounded (B := .standard) w L (ram[*rAddr ← rTmp]) d6 d7 1 := by
      have hd6_A : d6.regs rAddr = tableBase + 2 * j + 1 := by wram_simp [d6, d5]
      have hd6_T : d6.regs rTmp = (ruleFold h k (natToBits (2 * (k * r) + 1) j)).toNat := by
        wram_simp [d6]
      simpa [d7, hd6_A, hd6_T] using
        ExecBounded.store (B := .standard) (w := w) (L := L) (a := rAddr) (s := rTmp) (x := d6)
          (by rw [hd6_A]; omega)
    have hd8 : ExecBounded w L (ram[rJ ← rJ + rOne]) d7 d8 1 := by
      have hd7_J : d7.regs rJ = j := by wram_simp [d7, d6, d5, d4, d3, d2, d1, u1J]
      have hd7_1 : d7.regs rOne = 1 := by wram_simp [d7, d6, d5, d4, d3, d2, d1, u11]
      simpa [d8, BinOp.eval, hd7_J, hd7_1] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rJ) (i := rJ) (j := rOne) (x := d7)
          (by rw [hd7_J, hd7_1]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have hMod_d8 : Modifies Fset x.mem d8.mem := by
      intro a ha
      have hna1 : a ≠ tableBase + 2 * j := by
        intro heq; apply ha; subst heq
        simp only [Fset, Finset.mem_union, Block.mem_footprint, Block.Owns]; right; omega
      have hna2 : a ≠ tableBase + 2 * j + 1 := by
        intro heq; apply ha; subst heq
        simp only [Fset, Finset.mem_union, Block.mem_footprint, Block.Owns]; right; omega
      have hna_buf : a ∉ Fbuf := fun hm =>
        ha (by simp only [Fset, Finset.mem_union]; left; exact hm)
      simp only [d8, d7, d6, d5, d4, d3, d2, d1, Data.set_mem, Data.write_mem,
        Function.update_of_ne hna2, Function.update_of_ne hna1]
      exact (u1ModF a hna_buf).trans (yMod a ha)
    have hedge_total : ExecBounded w L edgeBody y d8 (26 * r * k ^ 2 + 64 * r * k + 44) := by
      unfold edgeBody
      exact (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (hu0_exec.seq (hu1_exec.seq
        (hd1.seq (hd2.seq (hd3.seq (hd4.seq (hd5.seq (hd6.seq (hd7.seq hd8))))))))))))))).mono (by
        have hcalc : W * 7 = 14 * k * r + 7 := by dsimp [W]; ring
        have hcalc2 : k * (26 * r * k + 18 * r + 30) = 26 * r * k ^ 2 + 18 * r * k + 30 * k := by
          ring
        have hk_le_rk : k ≤ r * k := Nat.le_mul_of_pos_left k hr
        linarith)
    have hd8_2V : d8.regs rTwoV = 2 * V := by
      have hp : edgeBody.Preserves rTwoV := by
        simp [Code.Preserves, Op.dest, Op.bin, edgeBody, unpackBody, pyramidBody,
          initWinBody, slideWinBody, rCur, rNxt, rLen, rIdx, rWin, rTmp, rAddr, rJ, rTwoV]
      rw [hedge_total.regs_eq hp, yr2V]
    refine ⟨d8, hedge_total, by omega, by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u1H],
      by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u1B0],
      by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u1B1],
      by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u1T],
      by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u1K],
      by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u12R],
      by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u1Mod],
      by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u1V],
      hd8_2V,
      by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u11],
      by wram_simp [d8, d7, d6, d5, d4, d3, d2, d1, u10],
      by wram_simp [d8], holdsRuleTable_of_modifies hH hMod_d8 hH_disj, hMod_d8, ?_⟩
    intro u hu
    by_cases huj : u = j
    · subst huj
      simp [d8, d7, d6, d5, d4]
    · have hne1 : tableBase + 2 * u ≠ tableBase + 2 * j := by omega
      have hne2 : tableBase + 2 * u ≠ tableBase + 2 * j + 1 := by omega
      have hne3 : tableBase + 2 * u + 1 ≠ tableBase + 2 * j := by omega
      have hne4 : tableBase + 2 * u + 1 ≠ tableBase + 2 * j + 1 := by omega
      simp only [d8, d7, d6, d5, d4, Data.set_mem, Data.write_mem,
        Function.update_of_ne hne2, Function.update_of_ne hne1,
        Function.update_of_ne hne4, Function.update_of_ne hne3]
      have hm1 : d3.mem (tableBase + 2 * u) = y.mem (tableBase + 2 * u) :=
        u1ModF _ (ht_not_buf _ (by omega) (by omega))
      have hm2 : d3.mem (tableBase + 2 * u + 1) = y.mem (tableBase + 2 * u + 1) :=
        u1ModF _ (ht_not_buf _ (by omega) (by omega))
      rw [hm1, hm2]
      exact yEdges u (by omega)
  -- Run the outer loop for `2 * V = 2^(2kr + 1)` iterations.
  have houter_loop : ∃ z : Data 19,
      ExecBounded w L (.loop (.lt rJ rTwoV) edgeBody) x1 z
        (2 * V * (26 * r * k ^ 2 + 64 * r * k + 46) + 2) ∧
      IOuter (2 * V) z := by
    have haux : ∀ (rem j : ℕ) (y : Data 19), j + rem = 2 * V → IOuter j y →
        ∃ z : Data 19,
          ExecBounded w L (.loop (.lt rJ rTwoV) edgeBody) y z
            (rem * (26 * r * k ^ 2 + 64 * r * k + 46) + 2) ∧
          IOuter (2 * V) z := by
      intro rem
      induction rem with
      | zero =>
        intro j y hj hy
        have hjeq : j = 2 * V := by omega
        subst hjeq
        refine ⟨y, ?_, hy⟩
        simpa using ExecBounded.loop_exit (show ¬(Cond.lt rJ rTwoV).Holds y by
          simp [Cond.Holds, hy.2.2.2.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.2.2.2.2.1])
      | succ rem ih =>
        intro j y hj hy
        obtain ⟨z', hz', hIz'⟩ := hedge_step j y (by omega) hy
        obtain ⟨z, hz, hIz⟩ := ih (j + 1) z' (by omega) hIz'
        have hc : (Cond.lt rJ rTwoV).Holds y := by
          simp [Cond.Holds, hy.2.2.2.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.2.2.2.2.1]
          omega
        exact ⟨z, (ExecBounded.loop_iter hc hz' hz).mono (by linarith), hIz⟩
    exact haux (2 * V) 0 x1 (by omega) hIOuter0
  obtain ⟨z, hz_exec, hz_I⟩ := houter_loop
  obtain ⟨_, zrH, zrB0, zrB1, zrT, zrK, zr2R, zrMod, zrV, _, _, _, _, zH, zMod, zEdges⟩ := hz_I
  refine ⟨z, ?_, ?_, zH, zMod, zrH, zrB0, zrB1, zrT, zrK, zr2R, zrMod, zrV⟩
  · unfold code
    exact (hinit1.seq (hinit2.seq (hinit3.seq (hinit4.seq hz_exec)))).mono (by
      rw [h2V]; dsimp [W]; omega)
  · intro j hj
    have hj' : j < 2 * V := by rw [h2V]; simpa [Nat.mul_assoc] using hj
    have := zEdges j hj'
    simpa [V, Nat.mul_assoc] using this

end FastFold

/-! ## Lemma 6 (`lem:fastFold`) -/

/-- **Lemma 6 (`lem:fastFold`)**: Given a CA `H` of radius `r ≥ 1`, the uniform Word RAM
subroutine `FastFold.code` computes the `k`-fold composition `h^{(k)}` AND constructs the colored
De Bruijn graph `Bᶠ` of `F = H.kFold k` in `O(k² 2^{2kr})` instructions and `O(2^{2kr})` memory
cells (with zero additional asymptotic time complexity for `Bᶠ`). -/
theorem lemma_fastFold (H : CellularAutomaton) (hr : 1 ≤ H.radius) :
    ∃ T : ℕ → ℕ,
      (fun k : ℕ => (T k : ℝ)) =O[atTop]
        (fun k : ℕ => (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * H.radius)) ∧
      ∀ (k w L hBase buf0Base buf1Base tableBase : ℕ) (x : Data 19),
        1 ≤ k →
        HoldsRuleTable hBase H.radius H.rule x.mem →
        (hBase + 2 ^ (2 * H.radius + 1) ≤ buf0Base ∨
          buf0Base + (2 * k * H.radius + 1) ≤ hBase) →
        (hBase + 2 ^ (2 * H.radius + 1) ≤ buf1Base ∨
          buf1Base + (2 * k * H.radius + 1) ≤ hBase) →
        (hBase + 2 ^ (2 * H.radius + 1) ≤ tableBase ∨
          tableBase + 4 * 2 ^ (2 * k * H.radius) ≤ hBase) →
        (buf0Base + (2 * k * H.radius + 1) ≤ buf1Base ∨
          buf1Base + (2 * k * H.radius + 1) ≤ buf0Base) →
        (buf0Base + (2 * k * H.radius + 1) ≤ tableBase ∨
          tableBase + 4 * 2 ^ (2 * k * H.radius) ≤ buf0Base) →
        (buf1Base + (2 * k * H.radius + 1) ≤ tableBase ∨
          tableBase + 4 * 2 ^ (2 * k * H.radius) ≤ buf1Base) →
        hBase + 2 ^ (2 * H.radius + 1) ≤ L →
        buf0Base + (2 * k * H.radius + 1) ≤ L →
        buf1Base + (2 * k * H.radius + 1) ≤ L →
        tableBase + 4 * 2 ^ (2 * k * H.radius) ≤ L →
        Fits w L →
        Fits w (2 * 2 ^ (2 * H.radius + 1)) →
        x.regs FastFold.rH = hBase →
        x.regs FastFold.rBuf0 = buf0Base →
        x.regs FastFold.rBuf1 = buf1Base →
        x.regs FastFold.rTable = tableBase →
        x.regs FastFold.rK = k →
        x.regs FastFold.rTwoR = 2 * H.radius →
        x.regs FastFold.rModH = 2 ^ (2 * H.radius + 1) →
        x.regs FastFold.rV = 2 ^ (2 * k * H.radius) →
        ∃ y : Data 19,
          ExecBounded w L FastFold.code x y (T k) ∧
          HoldsDeBruijnGraph tableBase (k * H.radius) (ruleFold H.rule k) y.mem := by
  refine ⟨fun k => (2 * (26 * H.radius + 64 * H.radius + 46)) * k ^ 2 *
      2 ^ (2 * k * H.radius) + 6,
    isBigO_fastFold_time H.radius _ _, ?_⟩
  intro k w L hBase buf0Base buf1Base tableBase x hk hH d1 d2 d3 d4 d5 d6
    lh lb0 lb1 lt hfitL hfitMod hrH hrB0 hrB1 hrT hrK hr2R hrMod hrV
  obtain ⟨y, hexec, hB, -⟩ :=
    FastFold.execBounded hr hk hH d1 d2 d3 d4 d5 d6 lh lb0 lb1 lt hfitL hfitMod
      hrH hrB0 hrB1 hrT hrK hr2R hrMod hrV
  refine ⟨y, hexec.mono ?_, hB⟩
  have h2pow : 2 ^ (2 * k * H.radius + 1) = 2 * 2 ^ (2 * k * H.radius) := by ring
  rw [h2pow]
  have hk1 : k ≤ k ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) k
  have h1k2 : 1 ≤ k ^ 2 := by nlinarith
  have hinner : 26 * H.radius * k ^ 2 + 64 * H.radius * k + 46 ≤
      (26 * H.radius + 64 * H.radius + 46) * k ^ 2 := by
    nlinarith
  have hmul : 2 * 2 ^ (2 * k * H.radius) * (26 * H.radius * k ^ 2 + 64 * H.radius * k + 46) ≤
      2 * (26 * H.radius + 64 * H.radius + 46) * k ^ 2 * 2 ^ (2 * k * H.radius) := by
    nlinarith [Nat.zero_le (2 ^ (2 * k * H.radius))]
  dsimp only
  omega

end Papers.arxiv_2409_07065
