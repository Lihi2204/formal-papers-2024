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

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word RAM De Bruijn Graph Walk and Lemma 7 (`lem:fastRadius`)

This module implements and verifies a uniform `Cslib.WordRAM` subroutine `deBruijnWalkCode`
that executes one global update of a 1D cellular automaton `H` (radius `R`) by walking its
colored De Bruijn graph `Bᴴ` stored in memory:

- `HoldsDeBruijnGraph`: memory representation of `Bᴴ` at `tableBase` (`4 * 2^{2R}` words, storing
  for each edge `j = 2i + b < 2^{2R + 1}` the target vertex `j % 2^{2R}` at `tableBase + 2j` and
  the edge color `h(j)` at `tableBase + 2j + 1`).
- `HoldsActiveWindow`: memory representation of the active window `⟨x_{-m}, ..., x_m⟩` of an
  eventually-constant configuration `X`.
- `execBounded_rename_post`: reusable register-renaming transport lemma for `ExecBounded`.
- `deBruijnWalkCode_execBounded`: proves exact correctness, `28m + 24R + 34` instruction bound,
  exact address bound `< L`, and memory preservation outside `dst`.
- **Lemma 7 (`lemma_fastRadius`)**: for any fixed CA `H`, computing `X_{n+1}ᴴ` from `X_nᴴ` using
  `Bᴴ` takes `O(n)` Word RAM instructions.
-/

public section

namespace Papers.arxiv_2409_07065

open Cslib.WordRAM Asymptotics Filter

/-! ## Reusable Register-Renaming Transport for `ExecBounded` -/

/-- Transport `ExecBoundedExact` along an injective register renaming `f : Fin r → Fin s`,
preserving untouched registers and keeping all memory accesses strictly below `L`. -/
theorem execBoundedExact_rename_post {B : Basis} {r s w L n : ℕ}
    {f : Fin r → Fin s} (hf : Function.Injective f) {c : Code B r}
    {x : Data s} {y : Data r}
    (h : ExecBoundedExact w L c (x.comap f) y n) :
    ∃ z : Data s, ExecBoundedExact w L (c.rename f) x z n ∧
      z.comap f = y ∧ ∀ i : Fin s, (∀ j : Fin r, f j ≠ i) → z.regs i = x.regs i := by
  generalize hx : x.comap f = x₀ at h
  induction h generalizing x with
  | @op o x₁ y₁ hb ho =>
    subst hx
    have hbo : (o.rename f).BoundedAccess L x := by
      cases o <;> simp only [Op.rename, Op.BoundedAccess, Data.comap] at hb ⊢ <;> exact hb
    obtain ⟨z, hz, hzc, hzf⟩ := Exec.rename_post_of_exec hf (Exec.op ho)
    cases hz with
    | op hze => exact ⟨z, .op hbo hze, hzc, hzf⟩
  | @seq c₁ c₂ x₁ y₁ z₁ m n₁ h₁ h₂ ih₁ ih₂ =>
    subst hx
    obtain ⟨u, hu, huc, huf⟩ := ih₁ rfl
    obtain ⟨v, hv, hvc, hvf⟩ := ih₂ huc
    exact ⟨v, .seq hu hv, hvc, fun i hi => (hvf i hi).trans (huf i hi)⟩
  | @branch_pos cond pos neg x₁ y₁ n₁ hc h₁ ih =>
    subst hx
    obtain ⟨z, hz, hzc, hzf⟩ := ih rfl
    have hc' : (cond.rename f).Holds x := by
      cases cond <;> simpa [Cond.rename, Cond.Holds, Data.comap] using hc
    exact ⟨z, .branch_pos hc' hz, hzc, hzf⟩
  | @branch_neg cond pos neg x₁ y₁ n₁ hc h₁ ih =>
    subst hx
    obtain ⟨z, hz, hzc, hzf⟩ := ih rfl
    have hc' : ¬(cond.rename f).Holds x := by
      cases cond <;> simpa [Cond.rename, Cond.Holds, Data.comap] using hc
    exact ⟨z, .branch_neg hc' hz, hzc, hzf⟩
  | @loop_exit cond body x₁ hc =>
    subst hx
    have hc' : ¬(cond.rename f).Holds x := by
      cases cond <;> simpa [Cond.rename, Cond.Holds, Data.comap] using hc
    exact ⟨x, .loop_exit hc', rfl, fun _ _ => rfl⟩
  | @loop_iter cond body x₁ y₁ z₁ m n₁ hc h₁ h₂ ih₁ ih₂ =>
    subst hx
    obtain ⟨u, hu, huc, huf⟩ := ih₁ rfl
    obtain ⟨v, hv, hvc, hvf⟩ := ih₂ huc
    have hc' : (cond.rename f).Holds x := by
      cases cond <;> simpa [Cond.rename, Cond.Holds, Data.comap] using hc
    exact ⟨v, .loop_iter hc' hu hv, hvc, fun i hi => (hvf i hi).trans (huf i hi)⟩

/-- Transport `ExecBounded` along an injective register renaming `f : Fin r → Fin s`. -/
theorem execBounded_rename_post {B : Basis} {r s w L T : ℕ}
    {f : Fin r → Fin s} (hf : Function.Injective f) {c : Code B r}
    {x : Data s} {y : Data r}
    (h : ExecBounded w L c (x.comap f) y T) :
    ∃ z : Data s, ExecBounded w L (c.rename f) x z T ∧
      z.comap f = y ∧ ∀ i : Fin s, (∀ j : Fin r, f j ≠ i) → z.regs i = x.regs i := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨z, hz, hzc, hzf⟩ := execBoundedExact_rename_post hf he
  exact ⟨z, ⟨n, hn, hz⟩, hzc, hzf⟩

/-! ## Memory Representations for De Bruijn Graphs and Active Windows -/

/-- Memory at `[tableBase, tableBase + 4 * 2^{2R})` holds the explicit colored De Bruijn graph
`B` of local rule `h` (radius `R`): for each edge `j = 2i + b < 2^{2R + 1}`,
`mem (tableBase + 2j) = j % 2^{2R}` is the target vertex and
`mem (tableBase + 2j + 1) = (h (natToBits (2R + 1) j)).toNat` is the edge color. -/
@[expose] def HoldsDeBruijnGraph (tableBase R : ℕ) (h : LocalRule R) (mem : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, j < 2 ^ (2 * R + 1) →
    mem (tableBase + 2 * j) = j % 2 ^ (2 * R) ∧
    mem (tableBase + 2 * j + 1) = (h (natToBits (2 * R + 1) j)).toNat

/-- Memory at `[base, base + 2m + 1)` holds the active window `⟨X(-m), ..., X(m)⟩` of `X`. -/
@[expose] def HoldsActiveWindow (base m : ℕ) (X : Config) (mem : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, t < 2 * m + 1 → mem (base + t) = (X ((t : ℤ) - (m : ℤ))).toNat

/-! ## Uniform Word RAM Subroutine `deBruijnWalkCode` -/

namespace DeBruijnWalk

/-- Base address of the De Bruijn graph table `Bᴴ`. -/
abbrev rTable : Fin 12 := 0
/-- Base address of the source active window. -/
abbrev rSrc : Fin 12 := 1
/-- Base address of the destination active window. -/
abbrev rDst : Fin 12 := 2
/-- Active window length (`2m + 1` on entry; updated to `2(m + R) + 1` on exit). -/
abbrev rLen : Fin 12 := 3
/-- Twice the radius (`2R`). -/
abbrev rTwoR : Fin 12 := 4
/-- Number of vertices `|V(Bᴴ)| = 2^{2R}`. -/
abbrev rV : Fin 12 := 5
/-- Background color bit (`bg` on entry; updated to `backgroundStep h bg` on exit). -/
abbrev rBg : Fin 12 := 6
/-- Current De Bruijn vertex `v ∈ [0, 2^{2R})`. -/
abbrev rVert : Fin 12 := 7
/-- Current walk index `t`. -/
abbrev rIdx : Fin 12 := 8
/-- Scratch register 1. -/
abbrev rTmp1 : Fin 12 := 9
/-- Scratch register 2. -/
abbrev rTmp2 : Fin 12 := 10
/-- Constant `1`. -/
abbrev rOne : Fin 12 := 11

/-- Phase 1 loop body: read `b = mem[src + idx]`, traverse edge `(v, b)` in `Bᴴ`, write output
color to `mem[dst + idx]`, and increment `idx`. -/
@[expose] def phase1Body : Code .standard 12 :=
  ram[
    rTmp1 ← rSrc + rIdx;
    rTmp1 ← *rTmp1;
    rTmp2 ← rVert + rVert;
    rTmp2 ← rTmp2 + rTmp1;
    rTmp2 ← rTmp2 + rTmp2;
    rTmp2 ← rTable + rTmp2;
    rVert ← *rTmp2;
    rTmp2 ← rTmp2 + rOne;
    rTmp1 ← *rTmp2;
    rTmp2 ← rDst + rIdx;
    *rTmp2 ← rTmp1;
    rIdx ← rIdx + rOne
  ]

/-- Phase 2 loop body: traverse edge `(v, bg)` in `Bᴴ`, write output color to `mem[dst + idx]`,
and increment `idx`. -/
@[expose] def phase2Body : Code .standard 12 :=
  ram[
    rTmp2 ← rVert + rVert;
    rTmp2 ← rTmp2 + rBg;
    rTmp2 ← rTmp2 + rTmp2;
    rTmp2 ← rTable + rTmp2;
    rVert ← *rTmp2;
    rTmp2 ← rTmp2 + rOne;
    rTmp1 ← *rTmp2;
    rTmp2 ← rDst + rIdx;
    *rTmp2 ← rTmp1;
    rIdx ← rIdx + rOne
  ]

/-- Full De Bruijn graph walk subroutine (`Code .standard 12`). -/
@[expose] def code : Code .standard 12 :=
  ram[
    rOne ← #1;
    rTmp1 ← #0;
    if rBg = rTmp1 then [
      rVert ← #0
    ] else [
      rVert ← rV - rOne
    ];
    rIdx ← #0;
    while rIdx < rLen do [ ⟪phase1Body⟫ ];
    rLen ← rLen + rTwoR;
    while rIdx < rLen do [ ⟪phase2Body⟫ ];
    rTmp2 ← rVert + rVert;
    rTmp2 ← rTmp2 + rBg;
    rTmp2 ← rTmp2 + rTmp2;
    rTmp2 ← rTable + rTmp2;
    rTmp2 ← rTmp2 + rOne;
    rBg ← *rTmp2
  ]

private theorem walk_step_state {R : ℕ} {h : LocalRule R} {X : Config} {pos : ℤ} {v : ℕ}
    {b : Bool} (hb : b = X pos)
    (hv : natToBits (2 * R) v =
      fun j : Fin (2 * R) => X (pos - (2 * R : ℕ) + (j.val : ℤ))) :
    natToBits (2 * R) (deBruijnNextVertex R v b) =
      (fun j : Fin (2 * R) => X (pos + 1 - (2 * R : ℕ) + (j.val : ℤ))) ∧
    (DeBruijnGraph.mk h).edgeColor v b = globalUpdate h X (pos - (R : ℤ)) := by
  constructor
  · rw [deBruijnNextVertex_apply, ← natToBits_shift, hv]
    funext j
    rw [shiftBits_apply]
    split_ifs with hlt
    · apply congrArg X; dsimp only; push_cast; ring
    · have hjlt := j.isLt
      rw [hb]; congr 1; omega
  · have hv_mod : bitsToNat (natToBits (2 * R) v) = v % 2 ^ (2 * R) :=
      bitsToNat_natToBits (2 * R) v
    rw [DeBruijnGraph.edgeColor_apply, globalUpdate_apply]
    have harg : natToBits (2 * R + 1) (2 * v + b.toNat) =
        snocBits (natToBits (2 * R) v) b := by
      have h2 : natToBits (2 * R + 1) (2 * v + b.toNat) =
          natToBits (2 * R + 1) (2 * (v % 2 ^ (2 * R)) + b.toNat) := by
        rw [← natToBits_mod (2 * R + 1) (2 * v + b.toNat),
            ← natToBits_mod (2 * R + 1) (2 * (v % 2 ^ (2 * R)) + b.toNat)]
        congr 1
        have hpow : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
        rw [hpow]
        have hdecomp : 2 * v + b.toNat =
            (2 * 2 ^ (2 * R)) * (v / 2 ^ (2 * R)) +
              (2 * (v % 2 ^ (2 * R)) + b.toNat) := by
          have hdm := Nat.div_add_mod v (2 ^ (2 * R))
          linarith
        rw [hdecomp, Nat.mul_add_mod]
      rw [h2, ← hv_mod, ← bitsToNat_snocBits, natToBits_bitsToNat]
    rw [harg]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [snocBits_last, hb, Fin.val_last]
      congr 1; omega
    · simp only [snocBits_castSucc, hv, Fin.val_castSucc]
      congr 1; omega

/-- Helper: memory update inside `[dstBase, dstBase + outLen)` preserves a disjoint block. -/
private theorem holdsDeBruijnGraph_write_disjoint {tableBase R dstBase outLen : ℕ}
    {h : LocalRule R} {mem : ℕ → ℕ} (hB : HoldsDeBruijnGraph tableBase R h mem)
    (hdisj : tableBase + 4 * 2 ^ (2 * R) ≤ dstBase ∨ dstBase + outLen ≤ tableBase)
    {a val : ℕ} (ha : dstBase ≤ a ∧ a < dstBase + outLen) :
    HoldsDeBruijnGraph tableBase R h (Function.update mem a val) := by
  intro j hj
  have h1 : tableBase + 2 * j ≠ a := by
    have : 2 * j < 4 * 2 ^ (2 * R) := by
      have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
      omega
    omega
  have h2 : tableBase + 2 * j + 1 ≠ a := by
    have : 2 * j + 1 < 4 * 2 ^ (2 * R) := by
      have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
      omega
    omega
  rw [Function.update_of_ne h1, Function.update_of_ne h2]
  exact hB j hj

private theorem holdsActiveWindow_write_disjoint {srcBase dstBase m outLen : ℕ}
    {X : Config} {mem : ℕ → ℕ} (hW : HoldsActiveWindow srcBase m X mem)
    (hdisj : srcBase + (2 * m + 1) ≤ dstBase ∨ dstBase + outLen ≤ srcBase)
    {a val : ℕ} (ha : dstBase ≤ a ∧ a < dstBase + outLen) :
    HoldsActiveWindow srcBase m X (Function.update mem a val) := by
  intro t ht
  have hne : srcBase + t ≠ a := by omega
  rw [Function.update_of_ne hne]
  exact hW t ht

/-- Main execution theorem for `DeBruijnWalk.code`: executes one global update of rule `h`
(radius `R`) on an active window of radius `m` in at most `28 * m + 24 * R + 34` Word RAM
instructions with all memory accesses strictly below `L`. -/
theorem execBounded {w L R m tableBase srcBase dstBase : ℕ} {h : LocalRule R} {X : Config}
    {bg : Bool} {x : Data 12}
    (hX : X.HasFiniteSupportRadius m bg)
    (hB : HoldsDeBruijnGraph tableBase R h x.mem)
    (hW : HoldsActiveWindow srcBase m X x.mem)
    (hdisjB : tableBase + 4 * 2 ^ (2 * R) ≤ dstBase ∨
      dstBase + (2 * (m + R) + 1) ≤ tableBase)
    (hdisjS : srcBase + (2 * m + 1) ≤ dstBase ∨ dstBase + (2 * (m + R) + 1) ≤ srcBase)
    (hL_table : tableBase + 4 * 2 ^ (2 * R) ≤ L)
    (hL_src : srcBase + (2 * m + 1) ≤ L)
    (hL_dst : dstBase + (2 * (m + R) + 1) ≤ L)
    (hfitL : Fits w L)
    (hrTable : x.regs rTable = tableBase)
    (hrSrc : x.regs rSrc = srcBase)
    (hrDst : x.regs rDst = dstBase)
    (hrLen : x.regs rLen = 2 * m + 1)
    (hrTwoR : x.regs rTwoR = 2 * R)
    (hrV : x.regs rV = 2 ^ (2 * R))
    (hrBg : x.regs rBg = bg.toNat) :
    ∃ y : Data 12,
      ExecBounded w L code x y (28 * m + 24 * R + 34) ∧
      HoldsActiveWindow dstBase (m + R) (globalUpdate h X) y.mem ∧
      HoldsDeBruijnGraph tableBase R h y.mem ∧
      Modifies (Block.mk dstBase (2 * (m + R) + 1)).footprint x.mem y.mem ∧
      y.regs rTable = tableBase ∧
      y.regs rSrc = srcBase ∧
      y.regs rDst = dstBase ∧
      y.regs rLen = 2 * (m + R) + 1 ∧
      y.regs rTwoR = 2 * R ∧
      y.regs rV = 2 ^ (2 * R) ∧
      y.regs rBg = (backgroundStep h bg).toNat := by
  have hVpos : 1 ≤ 2 ^ (2 * R) := Nat.one_le_two_pow
  have h1fit : Fits w 1 := hfitL.of_le (by omega)
  have h0fit : Fits w 0 := fits_zero w
  have hVfit : Fits w (2 ^ (2 * R)) := hfitL.of_le (by omega)
  have hOutLen_fit : Fits w (2 * (m + R) + 1) := hfitL.of_le (by omega)
  let startV : ℕ := if bg then 2 ^ (2 * R) - 1 else 0
  have hstartV_lt : startV < 2 ^ (2 * R) := by
    cases bg <;> simp [startV]
  have hstartV_bits : natToBits (2 * R) startV = fun _ => bg := by
    cases bg <;> simp [startV, natToBits_const_false, natToBits_const_true]
  -- Step 1: Initialization (`rOne ← #1; rTmp1 ← #0; if rBg = rTmp1 ...; rIdx ← #0`).
  let x0a := x.set rOne 1
  let x0b := x0a.set rTmp1 0
  let x1 := x0b.set rVert startV
  let x2 := x1.set rIdx 0
  have hstep_branch : ExecBounded (B := .standard) w L
      (.branch (.eq rBg rTmp1) (ram[rVert ← #0]) (ram[rVert ← rV - rOne])) x0b x1 3 := by
    cases bg with
    | false =>
      have hc : (Cond.eq rBg rTmp1).Holds x0b := by
        simp only [Cond.Holds]; wram_simp [x0b, x0a, hrBg]; rfl
      exact (ExecBounded.branch_pos hc (ExecBounded.const h0fit)).mono (by omega)
    | true =>
      have hc : ¬(Cond.eq rBg rTmp1).Holds x0b := by
        simp only [Cond.Holds]; wram_simp [x0b, x0a, hrBg]; decide
      have hsub : ExecBounded w L (ram[rVert ← rV - rOne]) x0b x1 1 := by
        have := ExecBounded.bin (w := w) (L := L) (f := .sub) (d := rVert) (i := rV) (j := rOne)
          (x := x0b) (by
            have h1 : x0b.regs rV = 2 ^ (2 * R) := by wram_simp [x0b, x0a, hrV]
            have h2 : x0b.regs rOne = 1 := by wram_simp [x0b, x0a]
            rw [h1, h2]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
        have h1 : x0b.regs rV = 2 ^ (2 * R) := by wram_simp [x0b, x0a, hrV]
        have h2 : x0b.regs rOne = 1 := by wram_simp [x0b, x0a]
        simpa [x1, startV, BinOp.eval, h1, h2] using this
      exact (ExecBounded.branch_neg hc hsub).mono (by omega)
  have hinit_exec : ExecBounded (B := .standard) w L
      (ram[
        rOne ← #1;
        rTmp1 ← #0;
        if rBg = rTmp1 then [ rVert ← #0 ] else [ rVert ← rV - rOne ];
        rIdx ← #0
      ]) x x2 6 := by
    exact (ExecBounded.const h1fit).seq ((ExecBounded.const h0fit).seq
      (hstep_branch.seq (ExecBounded.const h0fit))) |>.mono (by omega)
  -- Phase 1 invariant after `t` iterations (`0 ≤ t ≤ 2 * m + 1`).
  let I1 (t : ℕ) (y : Data 12) : Prop :=
    t ≤ 2 * m + 1 ∧
    y.regs rTable = tableBase ∧
    y.regs rSrc = srcBase ∧
    y.regs rDst = dstBase ∧
    y.regs rLen = 2 * m + 1 ∧
    y.regs rTwoR = 2 * R ∧
    y.regs rV = 2 ^ (2 * R) ∧
    y.regs rBg = bg.toNat ∧
    y.regs rOne = 1 ∧
    y.regs rIdx = t ∧
    y.regs rVert < 2 ^ (2 * R) ∧
    natToBits (2 * R) (y.regs rVert) =
      (fun j : Fin (2 * R) => X (-(m : ℤ) + (t : ℤ) - (2 * R : ℕ) + (j.val : ℤ))) ∧
    HoldsDeBruijnGraph tableBase R h y.mem ∧
    HoldsActiveWindow srcBase m X y.mem ∧
    Modifies (Block.mk dstBase (2 * (m + R) + 1)).footprint x.mem y.mem ∧
    ∀ s : ℕ, s < t → y.mem (dstBase + s) = (globalUpdate h X (-(m : ℤ) - (R : ℤ) + (s : ℤ))).toNat
  have hI1_0 : I1 0 x2 := by
    refine ⟨by omega, by wram_simp [x2, x1, x0b, x0a, hrTable],
      by wram_simp [x2, x1, x0b, x0a, hrSrc], by wram_simp [x2, x1, x0b, x0a, hrDst],
      by wram_simp [x2, x1, x0b, x0a, hrLen], by wram_simp [x2, x1, x0b, x0a, hrTwoR],
      by wram_simp [x2, x1, x0b, x0a, hrV], by wram_simp [x2, x1, x0b, x0a, hrBg],
      by wram_simp [x2, x1, x0b, x0a], by wram_simp [x2],
      by have : x2.regs rVert = startV := by wram_simp [x2, x1]
         rw [this]; exact hstartV_lt, ?_, hB, hW, Modifies.refl _ _, fun s hs => by omega⟩
    have : x2.regs rVert = startV := by wram_simp [x2, x1]
    rw [this, hstartV_bits]
    simp only [Nat.cast_zero, add_zero]
    funext j
    symm
    apply hX
    rw [lt_abs]
    right
    have := j.isLt
    omega
  have hphase1_step : ∀ (t : ℕ) (y : Data 12), t < 2 * m + 1 → I1 t y →
      ∃ z : Data 12, ExecBounded w L phase1Body y z 12 ∧ I1 (t + 1) z := by
    intro t y ht hy
    obtain ⟨_, yrT, yrS, yrD, yrL, yr2R, yrV, yrBg, yr1, yrI, yv_lt, yv_bits, yB, yW, yMod, yOut⟩ :=
      hy
    set v := y.regs rVert
    set b_nat := y.mem (srcBase + t)
    have hb_eq : b_nat = (X ((t : ℤ) - (m : ℤ))).toNat := yW t ht
    set b : Bool := X ((t : ℤ) - (m : ℤ))
    have hb_nat : b_nat = b.toNat := hb_eq
    set j : ℕ := 2 * v + b.toNat
    have hj_lt : j < 2 ^ (2 * R + 1) := by
      have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
      have := Bool.toNat_le b
      omega
    have h2j_lt : 2 * j + 1 < 4 * 2 ^ (2 * R) := by
      have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
      omega
    have hEdge := yB j hj_lt
    have hv'_eq : y.mem (tableBase + 2 * j) = deBruijnNextVertex R v b := by
      rw [deBruijnNextVertex_apply]; exact hEdge.1
    have hc_eq : y.mem (tableBase + 2 * j + 1) = ((DeBruijnGraph.mk h).edgeColor v b).toNat := by
      rw [DeBruijnGraph.edgeColor_apply]; exact hEdge.2
    obtain ⟨hbits_next, hcolor_next⟩ :=
      walk_step_state (R := R) (h := h) (X := X) (pos := -(m : ℤ) + (t : ℤ)) (v := v)
        (b := b) (by simp [b]; ring_nf) yv_bits
    -- Execute the 12 instructions of `phase1Body` cleanly.
    let s1 := y.set rTmp1 (srcBase + t)
    let s2 := s1.set rTmp1 b_nat
    let s3 := s2.set rTmp2 (v + v)
    let s4 := s3.set rTmp2 (v + v + b_nat)
    let s5 := s4.set rTmp2 ((v + v + b_nat) + (v + v + b_nat))
    let s6 := s5.set rTmp2 (tableBase + ((v + v + b_nat) + (v + v + b_nat)))
    let s7 := s6.set rVert (deBruijnNextVertex R v b)
    let s8 := s7.set rTmp2 (tableBase + 2 * j + 1)
    let s9 := s8.set rTmp1 ((DeBruijnGraph.mk h).edgeColor v b).toNat
    let s10 := s9.set rTmp2 (dstBase + t)
    let s11 := s10.write (dstBase + t) ((DeBruijnGraph.mk h).edgeColor v b).toNat
    let s12 := s11.set rIdx (t + 1)
    have he1 : ExecBounded w L (ram[rTmp1 ← rSrc + rIdx]) y s1 1 := by
      simpa [s1, BinOp.eval, yrS, yrI] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp1) (i := rSrc) (j := rIdx) (x := y)
          (by rw [yrS, yrI]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have he2 : ExecBounded (B := .standard) w L (ram[rTmp1 ← *rTmp1]) s1 s2 1 := by
      simpa [s2, s1, b_nat] using
        ExecBounded.load (B := .standard) (w := w) (L := L) (d := rTmp1) (a := rTmp1) (x := s1)
          (by simp [s1]; omega)
    have he3 : ExecBounded w L (ram[rTmp2 ← rVert + rVert]) s2 s3 1 := by
      have hs2_v : s2.regs rVert = v := by wram_simp [s2, s1, v]
      have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rVert) (j := rVert)
        (x := s2) (by rw [hs2_v]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      simpa [s3, BinOp.eval, hs2_v] using this
    have he4 : ExecBounded w L (ram[rTmp2 ← rTmp2 + rTmp1]) s3 s4 1 := by
      have hs3_t2 : s3.regs rTmp2 = v + v := by wram_simp [s3]
      have hs3_t1 : s3.regs rTmp1 = b_nat := by wram_simp [s3, s2]
      have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTmp2) (j := rTmp1)
        (x := s3) (by rw [hs3_t2, hs3_t1, hb_nat]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      simpa [s4, BinOp.eval, hs3_t2, hs3_t1] using this
    have he5 : ExecBounded w L (ram[rTmp2 ← rTmp2 + rTmp2]) s4 s5 1 := by
      have hs4_t2 : s4.regs rTmp2 = v + v + b_nat := by wram_simp [s4]
      have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTmp2) (j := rTmp2)
        (x := s4) (by rw [hs4_t2, hb_nat]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      simpa [s5, BinOp.eval, hs4_t2] using this
    have he6 : ExecBounded w L (ram[rTmp2 ← rTable + rTmp2]) s5 s6 1 := by
      have hs5_T : s5.regs rTable = tableBase := by wram_simp [s5, s4, s3, s2, s1, yrT]
      have hs5_t2 : s5.regs rTmp2 = (v + v + b_nat) + (v + v + b_nat) := by wram_simp [s5]
      have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTable) (j := rTmp2)
        (x := s5) (by rw [hs5_T, hs5_t2, hb_nat]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      simpa [s6, BinOp.eval, hs5_T, hs5_t2] using this
    have hs6_addr : s6.regs rTmp2 = tableBase + 2 * j := by
      wram_simp [s6, s5, s4, s3, s2, s1, hb_nat, j]; omega
    have he7 : ExecBounded (B := .standard) w L (ram[rVert ← *rTmp2]) s6 s7 1 := by
      have := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rVert) (a := rTmp2)
        (x := s6) (by rw [hs6_addr]; omega)
      simpa [s7, hs6_addr, s6, s5, s4, s3, s2, s1, hv'_eq] using this
    have he8 : ExecBounded w L (ram[rTmp2 ← rTmp2 + rOne]) s7 s8 1 := by
      have hs7_one : s7.regs rOne = 1 := by wram_simp [s7, s6, s5, s4, s3, s2, s1, yr1]
      have hs7_addr : s7.regs rTmp2 = tableBase + 2 * j := by wram_simp [s7, hs6_addr]
      have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTmp2) (j := rOne)
        (x := s7) (by rw [hs7_addr, hs7_one]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      simpa [s8, hs7_addr, hs7_one, BinOp.eval] using this
    have hs8_addr : s8.regs rTmp2 = tableBase + 2 * j + 1 := by wram_simp [s8]
    have he9 : ExecBounded (B := .standard) w L (ram[rTmp1 ← *rTmp2]) s8 s9 1 := by
      have := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rTmp1) (a := rTmp2)
        (x := s8) (by rw [hs8_addr]; omega)
      simpa [s9, hs8_addr, s8, s7, s6, s5, s4, s3, s2, s1, hc_eq] using this
    have he10 : ExecBounded w L (ram[rTmp2 ← rDst + rIdx]) s9 s10 1 := by
      have hs9_dst : s9.regs rDst = dstBase := by
        wram_simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, yrD]
      have hs9_idx : s9.regs rIdx = t := by
        wram_simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, yrI]
      simpa [s10, BinOp.eval, hs9_dst, hs9_idx] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rDst) (j := rIdx) (x := s9)
          (by rw [hs9_dst, hs9_idx]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have he11 : ExecBounded (B := .standard) w L (ram[*rTmp2 ← rTmp1]) s10 s11 1 := by
      have hs10_addr : s10.regs rTmp2 = dstBase + t := by wram_simp [s10]
      have hs10_val : s10.regs rTmp1 = ((DeBruijnGraph.mk h).edgeColor v b).toNat := by
        wram_simp [s10, s9]
      simpa [s11, hs10_addr, hs10_val] using
        ExecBounded.store (B := .standard) (w := w) (L := L) (a := rTmp2) (s := rTmp1) (x := s10)
          (by rw [hs10_addr]; omega)
    have he12 : ExecBounded w L (ram[rIdx ← rIdx + rOne]) s11 s12 1 := by
      have hs11_idx : s11.regs rIdx = t := by
        wram_simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrI]
      have hs11_one : s11.regs rOne = 1 := by
        wram_simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yr1]
      simpa [s12, BinOp.eval, hs11_idx, hs11_one] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rIdx) (i := rIdx) (j := rOne) (x := s11)
          (by rw [hs11_idx, hs11_one]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have hbody : ExecBounded w L phase1Body y s12 12 := by
      unfold phase1Body
      exact he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq (he8.seq
        (he9.seq (he10.seq (he11.seq he12))))))))))
    refine ⟨s12, hbody, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrT]
    · wram_simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrS]
    · wram_simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrD]
    · wram_simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrL]
    · wram_simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yr2R]
    · wram_simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrV]
    · wram_simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrBg]
    · wram_simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yr1]
    · wram_simp [s12]
    · have : s12.regs rVert = deBruijnNextVertex R v b := by
        wram_simp [s12, s11, s10, s9, s8, s7]
      rw [this]; exact deBruijnNextVertex_lt R v b
    · have : s12.regs rVert = deBruijnNextVertex R v b := by
        wram_simp [s12, s11, s10, s9, s8, s7]
      rw [this, hbits_next]
      funext k; congr 1; push_cast; ring
    · exact holdsDeBruijnGraph_write_disjoint yB hdisjB ⟨by omega, by omega⟩
    · exact holdsActiveWindow_write_disjoint yW hdisjS ⟨by omega, by omega⟩
    · intro a ha
      have hne : a ≠ dstBase + t := by
        intro h; apply ha; subst h
        simp only [Block.mem_footprint, Block.Owns]; omega
      simp only [s12, s11, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
      exact yMod a ha
    · intro u hu
      by_cases hut : u = t
      · subst hut
        simp [s12, s11, hcolor_next]
        congr 2; ring
      · have hne : dstBase + u ≠ dstBase + t := by omega
        simp only [s12, s11, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
        exact yOut u (by omega)
  -- Run Phase 1 loop for `2 * m + 1` iterations.
  have hphase1_loop : ∃ y1 : Data 12,
      ExecBounded w L (.loop (.lt rIdx rLen) phase1Body) x2 y1 ((2 * m + 1) * 14 + 2) ∧
      I1 (2 * m + 1) y1 := by
    have haux : ∀ (rem : ℕ) (t : ℕ) (y : Data 12), t + rem = 2 * m + 1 → I1 t y →
        ∃ y1 : Data 12,
          ExecBounded w L (.loop (.lt rIdx rLen) phase1Body) y y1 (rem * 14 + 2) ∧
          I1 (2 * m + 1) y1 := by
      intro rem
      induction rem with
      | zero =>
        intro t y ht hy
        have hteq : t = 2 * m + 1 := by omega
        subst hteq
        refine ⟨y, ExecBounded.loop_exit ?_, hy⟩
        simp [Cond.Holds, hy.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.2.1]
      | succ rem ih =>
        intro t y ht hy
        have hlt : t < 2 * m + 1 := by omega
        obtain ⟨z, hz, hIz⟩ := hphase1_step t y hlt hy
        obtain ⟨y1, hy1, hIy1⟩ := ih (t + 1) z (by omega) hIz
        have hc : (Cond.lt rIdx rLen).Holds y := by
          simp [Cond.Holds, hy.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.2.1, hlt]
        refine ⟨y1, (ExecBounded.loop_iter hc hz hy1).mono (by omega), hIy1⟩
    exact haux (2 * m + 1) 0 x2 (by omega) hI1_0
  obtain ⟨y1, hy1_exec, hy1_I⟩ := hphase1_loop
  -- Update `rLen ← rLen + rTwoR`.
  let y2 := y1.set rLen (2 * (m + R) + 1)
  have hlen_upd : ExecBounded w L (ram[rLen ← rLen + rTwoR]) y1 y2 1 := by
    have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rLen) (i := rLen) (j := rTwoR)
      (x := y1) (by
        rw [hy1_I.2.2.2.2.1, hy1_I.2.2.2.2.2.1]
        have hEq : 2 * m + 1 + 2 * R = 2 * (m + R) + 1 := by ring
        simp only [BinOp.eval, hEq]
        exact hOutLen_fit)
    have hEq : 2 * m + 1 + 2 * R = 2 * (m + R) + 1 := by ring
    simpa [y2, BinOp.eval, hy1_I.2.2.2.2.1, hy1_I.2.2.2.2.2.1, hEq] using this
  -- Phase 2 invariant after `t` total steps (`2 * m + 1 ≤ t ≤ 2 * (m + R) + 1`).
  let I2 (t : ℕ) (y : Data 12) : Prop :=
    t ≤ 2 * (m + R) + 1 ∧
    y.regs rTable = tableBase ∧
    y.regs rSrc = srcBase ∧
    y.regs rDst = dstBase ∧
    y.regs rLen = 2 * (m + R) + 1 ∧
    y.regs rTwoR = 2 * R ∧
    y.regs rV = 2 ^ (2 * R) ∧
    y.regs rBg = bg.toNat ∧
    y.regs rOne = 1 ∧
    y.regs rIdx = t ∧
    y.regs rVert < 2 ^ (2 * R) ∧
    natToBits (2 * R) (y.regs rVert) =
      (fun j : Fin (2 * R) => X (-(m : ℤ) + (t : ℤ) - (2 * R : ℕ) + (j.val : ℤ))) ∧
    HoldsDeBruijnGraph tableBase R h y.mem ∧
    Modifies (Block.mk dstBase (2 * (m + R) + 1)).footprint x.mem y.mem ∧
    ∀ s : ℕ, s < t → y.mem (dstBase + s) = (globalUpdate h X (-(m : ℤ) - (R : ℤ) + (s : ℤ))).toNat
  have hI2_0 : I2 (2 * m + 1) y2 := by
    obtain ⟨_, yrT, yrS, yrD, _, yr2R, yrV, yrBg, yr1, yrI, yv_lt, yv_bits, yB, _, yMod, yOut⟩ :=
      hy1_I
    exact ⟨by omega, by wram_simp [y2, yrT], by wram_simp [y2, yrS], by wram_simp [y2, yrD],
      by wram_simp [y2], by wram_simp [y2, yr2R], by wram_simp [y2, yrV],
      by wram_simp [y2, yrBg], by wram_simp [y2, yr1], by wram_simp [y2, yrI],
      by have : y2.regs rVert = y1.regs rVert := by wram_simp [y2]
         rw [this]; exact yv_lt,
      by have : y2.regs rVert = y1.regs rVert := by wram_simp [y2]
         rw [this]; exact yv_bits,
      yB, yMod, yOut⟩
  have hphase2_step : ∀ (t : ℕ) (y : Data 12), 2 * m + 1 ≤ t → t < 2 * (m + R) + 1 → I2 t y →
      ∃ z : Data 12, ExecBounded w L phase2Body y z 10 ∧ I2 (t + 1) z := by
    intro t y ht_ge ht_lt hy
    obtain ⟨_, yrT, yrS, yrD, yrL, yr2R, yrV, yrBg, yr1, yrI, yv_lt, yv_bits, yB, yMod, yOut⟩ := hy
    set v := y.regs rVert
    have hbg_eq : X (-(m : ℤ) + (t : ℤ)) = bg := by
      apply hX
      rw [lt_abs]
      left
      omega
    set j : ℕ := 2 * v + bg.toNat
    have hj_lt : j < 2 ^ (2 * R + 1) := by
      have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
      have := Bool.toNat_le bg
      omega
    have h2j_lt : 2 * j + 1 < 4 * 2 ^ (2 * R) := by
      have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
      omega
    have hEdge := yB j hj_lt
    have hv'_eq : y.mem (tableBase + 2 * j) = deBruijnNextVertex R v bg := by
      rw [deBruijnNextVertex_apply]; exact hEdge.1
    have hc_eq : y.mem (tableBase + 2 * j + 1) = ((DeBruijnGraph.mk h).edgeColor v bg).toNat := by
      rw [DeBruijnGraph.edgeColor_apply]; exact hEdge.2
    obtain ⟨hbits_next, hcolor_next⟩ :=
      walk_step_state (R := R) (h := h) (X := X) (pos := -(m : ℤ) + (t : ℤ)) (v := v)
        (b := bg) hbg_eq.symm yv_bits
    let s1 := y.set rTmp2 (v + v)
    let s2 := s1.set rTmp2 (v + v + bg.toNat)
    let s3 := s2.set rTmp2 ((v + v + bg.toNat) + (v + v + bg.toNat))
    let s4 := s3.set rTmp2 (tableBase + ((v + v + bg.toNat) + (v + v + bg.toNat)))
    let s5 := s4.set rVert (deBruijnNextVertex R v bg)
    let s6 := s5.set rTmp2 (tableBase + 2 * j + 1)
    let s7 := s6.set rTmp1 ((DeBruijnGraph.mk h).edgeColor v bg).toNat
    let s8 := s7.set rTmp2 (dstBase + t)
    let s9 := s8.write (dstBase + t) ((DeBruijnGraph.mk h).edgeColor v bg).toNat
    let s10 := s9.set rIdx (t + 1)
    have he1 : ExecBounded w L (ram[rTmp2 ← rVert + rVert]) y s1 1 := by
      simpa [s1, BinOp.eval, v] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rVert) (j := rVert) (x :=
          y)
          (by exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have he2 : ExecBounded w L (ram[rTmp2 ← rTmp2 + rBg]) s1 s2 1 := by
      have hs1_t : s1.regs rTmp2 = v + v := by wram_simp [s1]
      have hs1_b : s1.regs rBg = bg.toNat := by wram_simp [s1, yrBg]
      have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTmp2) (j := rBg)
        (x := s1) (by rw [hs1_t, hs1_b]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      simpa [s2, BinOp.eval, hs1_t, hs1_b] using this
    have he3 : ExecBounded w L (ram[rTmp2 ← rTmp2 + rTmp2]) s2 s3 1 := by
      simpa [s3, s2, s1, BinOp.eval, v] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTmp2) (j := rTmp2) (x :=
          s2)
          (by wram_simp [s2, s1, BinOp.eval]; exact hfitL.of_le (by omega))
    have he4 : ExecBounded w L (ram[rTmp2 ← rTable + rTmp2]) s3 s4 1 := by
      have hs3_T : s3.regs rTable = tableBase := by wram_simp [s3, s2, s1, yrT]
      have hs3_t : s3.regs rTmp2 = (v + v + bg.toNat) + (v + v + bg.toNat) := by wram_simp [s3]
      have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTable) (j := rTmp2)
        (x := s3) (by rw [hs3_T, hs3_t]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      simpa [s4, BinOp.eval, hs3_T, hs3_t] using this
    have hs4_addr : s4.regs rTmp2 = tableBase + 2 * j := by
      wram_simp [s4, s3, s2, s1, j]; omega
    have he5 : ExecBounded (B := .standard) w L (ram[rVert ← *rTmp2]) s4 s5 1 := by
      have := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rVert) (a := rTmp2)
        (x := s4) (by rw [hs4_addr]; omega)
      simpa [s5, hs4_addr, s4, s3, s2, s1, hv'_eq] using this
    have he6 : ExecBounded w L (ram[rTmp2 ← rTmp2 + rOne]) s5 s6 1 := by
      have hs5_one : s5.regs rOne = 1 := by wram_simp [s5, s4, s3, s2, s1, yr1]
      have hs5_addr : s5.regs rTmp2 = tableBase + 2 * j := by wram_simp [s5, hs4_addr]
      have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTmp2) (j := rOne)
        (x := s5) (by rw [hs5_addr, hs5_one]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      simpa [s6, hs5_addr, hs5_one, BinOp.eval] using this
    have hs6_addr : s6.regs rTmp2 = tableBase + 2 * j + 1 := by wram_simp [s6]
    have he7 : ExecBounded (B := .standard) w L (ram[rTmp1 ← *rTmp2]) s6 s7 1 := by
      have := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rTmp1) (a := rTmp2)
        (x := s6) (by rw [hs6_addr]; omega)
      simpa [s7, hs6_addr, s6, s5, s4, s3, s2, s1, hc_eq] using this
    have he8 : ExecBounded w L (ram[rTmp2 ← rDst + rIdx]) s7 s8 1 := by
      have hs7_dst : s7.regs rDst = dstBase := by wram_simp [s7, s6, s5, s4, s3, s2, s1, yrD]
      have hs7_idx : s7.regs rIdx = t := by wram_simp [s7, s6, s5, s4, s3, s2, s1, yrI]
      simpa [s8, BinOp.eval, hs7_dst, hs7_idx] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rDst) (j := rIdx) (x := s7)
          (by rw [hs7_dst, hs7_idx]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have he9 : ExecBounded (B := .standard) w L (ram[*rTmp2 ← rTmp1]) s8 s9 1 := by
      have hs8_addr : s8.regs rTmp2 = dstBase + t := by wram_simp [s8]
      have hs8_val : s8.regs rTmp1 = ((DeBruijnGraph.mk h).edgeColor v bg).toNat := by
        wram_simp [s8, s7]
      simpa [s9, hs8_addr, hs8_val] using
        ExecBounded.store (B := .standard) (w := w) (L := L) (a := rTmp2) (s := rTmp1) (x := s8)
          (by rw [hs8_addr]; omega)
    have he10 : ExecBounded w L (ram[rIdx ← rIdx + rOne]) s9 s10 1 := by
      have hs9_idx : s9.regs rIdx = t := by wram_simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, yrI]
      have hs9_one : s9.regs rOne = 1 := by wram_simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, yr1]
      simpa [s10, BinOp.eval, hs9_idx, hs9_one] using
        ExecBounded.bin (w := w) (L := L) (f := .add) (d := rIdx) (i := rIdx) (j := rOne) (x := s9)
          (by rw [hs9_idx, hs9_one]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    have hbody : ExecBounded w L phase2Body y s10 10 := by
      unfold phase2Body
      exact he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq (he8.seq
        (he9.seq he10))))))))
    refine ⟨s10, hbody, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrT]
    · wram_simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrS]
    · wram_simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrD]
    · wram_simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrL]
    · wram_simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yr2R]
    · wram_simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrV]
    · wram_simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yrBg]
    · wram_simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, yr1]
    · wram_simp [s10]
    · have : s10.regs rVert = deBruijnNextVertex R v bg := by
        wram_simp [s10, s9, s8, s7, s6, s5]
      rw [this]; exact deBruijnNextVertex_lt R v bg
    · have : s10.regs rVert = deBruijnNextVertex R v bg := by
        wram_simp [s10, s9, s8, s7, s6, s5]
      rw [this, hbits_next]
      funext k; congr 1; push_cast; ring
    · exact holdsDeBruijnGraph_write_disjoint yB hdisjB ⟨by omega, by omega⟩
    · intro a ha
      have hne : a ≠ dstBase + t := by
        intro h; apply ha; subst h
        simp only [Block.mem_footprint, Block.Owns]; omega
      simp only [s10, s9, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
      exact yMod a ha
    · intro u hu
      by_cases hut : u = t
      · subst hut
        simp [s10, s9, hcolor_next]
        congr 2; ring
      · have hne : dstBase + u ≠ dstBase + t := by omega
        simp only [s10, s9, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
        exact yOut u (by omega)
  -- Run Phase 2 loop for `2 * R` iterations.
  have hphase2_loop : ∃ y3 : Data 12,
      ExecBounded w L (.loop (.lt rIdx rLen) phase2Body) y2 y3 ((2 * R) * 12 + 2) ∧
      I2 (2 * (m + R) + 1) y3 := by
    have haux : ∀ (rem : ℕ) (t : ℕ) (y : Data 12),
        2 * m + 1 ≤ t → t + rem = 2 * (m + R) + 1 → I2 t y →
        ∃ y3 : Data 12,
          ExecBounded w L (.loop (.lt rIdx rLen) phase2Body) y y3 (rem * 12 + 2) ∧
          I2 (2 * (m + R) + 1) y3 := by
      intro rem
      induction rem with
      | zero =>
        intro t y _ ht hy
        have hteq : t = 2 * (m + R) + 1 := by omega
        subst hteq
        refine ⟨y, ExecBounded.loop_exit ?_, hy⟩
        simp [Cond.Holds, hy.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.2.1]
      | succ rem ih =>
        intro t y ht_ge ht hy
        have hlt : t < 2 * (m + R) + 1 := by omega
        obtain ⟨z, hz, hIz⟩ := hphase2_step t y ht_ge hlt hy
        obtain ⟨y3, hy3, hIy3⟩ := ih (t + 1) z (by omega) (by omega) hIz
        have hc : (Cond.lt rIdx rLen).Holds y := by
          simp [Cond.Holds, hy.2.2.2.2.1, hy.2.2.2.2.2.2.2.2.2.1, hlt]
        refine ⟨y3, (ExecBounded.loop_iter hc hz hy3).mono (by omega), hIy3⟩
    exact haux (2 * R) (2 * m + 1) y2 le_rfl (by omega) hI2_0
  obtain ⟨y3, hy3_exec, hy3_I⟩ := hphase2_loop
  -- Verify `y3.regs rVert = startV` so final background update is exact.
  obtain ⟨_, y3T, y3S, y3D, y3L, y32R, y3V, y3Bg, y31, _, y3v_lt, y3v_bits, y3B, y3Mod, y3Out⟩ :=
    hy3_I
  have hy3_v_eq : y3.regs rVert = startV := by
    have hbg_all : natToBits (2 * R) (y3.regs rVert) = natToBits (2 * R) startV := by
      rw [y3v_bits, hstartV_bits]
      funext k
      apply hX
      rw [lt_abs]
      left
      omega
    have := congrArg bitsToNat hbg_all
    rw [bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt y3v_lt,
        Nat.mod_eq_of_lt hstartV_lt] at this
    exact this
  -- Final 6 instructions: update `rBg` from the self-loop edge `(startV, bg)` in `Bᴴ`.
  set jbg : ℕ := 2 * startV + bg.toNat
  have hjbg_lt : jbg < 2 ^ (2 * R + 1) := by
    have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
    have := Bool.toNat_le bg
    omega
  have h2jbg_lt : 2 * jbg + 1 < 4 * 2 ^ (2 * R) := by
    have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
    omega
  have hjbg_bits : natToBits (2 * R + 1) jbg = fun _ => bg := by
    cases bg with
    | false => simp [jbg, startV, natToBits_const_false]
    | true =>
      have : jbg = 2 ^ (2 * R + 1) - 1 := by
        have hpow : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
        simp only [jbg, startV, ↓reduceIte, Bool.toNat_true, hpow]
        omega
      rw [this, natToBits_const_true]
  have hbg_mem : y3.mem (tableBase + 2 * jbg + 1) = (backgroundStep h bg).toNat := by
    have := (y3B jbg hjbg_lt).2
    rw [hjbg_bits] at this
    exact this
  let f1 := y3.set rTmp2 (startV + startV)
  let f2 := f1.set rTmp2 (startV + startV + bg.toNat)
  let f3 := f2.set rTmp2 ((startV + startV + bg.toNat) + (startV + startV + bg.toNat))
  let f4 := f3.set rTmp2 (tableBase + ((startV + startV + bg.toNat) + (startV + startV + bg.toNat)))
  let f5 := f4.set rTmp2 (tableBase + 2 * jbg + 1)
  let f6 := f5.set rBg (backgroundStep h bg).toNat
  have hf1 : ExecBounded w L (ram[rTmp2 ← rVert + rVert]) y3 f1 1 := by
    simpa [f1, BinOp.eval, hy3_v_eq] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rVert) (j := rVert) (x := y3)
        (by rw [hy3_v_eq]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
  have hf2 : ExecBounded w L (ram[rTmp2 ← rTmp2 + rBg]) f1 f2 1 := by
    have hf1_t : f1.regs rTmp2 = startV + startV := by wram_simp [f1]
    have hf1_b : f1.regs rBg = bg.toNat := by wram_simp [f1, y3Bg]
    have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTmp2) (j := rBg)
      (x := f1) (by rw [hf1_t, hf1_b]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    simpa [f2, BinOp.eval, hf1_t, hf1_b] using this
  have hf3 : ExecBounded w L (ram[rTmp2 ← rTmp2 + rTmp2]) f2 f3 1 := by
    simpa [f3, f2, f1, BinOp.eval] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTmp2) (j := rTmp2) (x := f2)
        (by wram_simp [f2, f1, BinOp.eval]; exact hfitL.of_le (by omega))
  have hf4 : ExecBounded w L (ram[rTmp2 ← rTable + rTmp2]) f3 f4 1 := by
    have hf3_T : f3.regs rTable = tableBase := by wram_simp [f3, f2, f1, y3T]
    have hf3_t : f3.regs rTmp2 =
        (startV + startV + bg.toNat) + (startV + startV + bg.toNat) := by wram_simp [f3]
    have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTable) (j := rTmp2)
      (x := f3) (by rw [hf3_T, hf3_t]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    simpa [f4, BinOp.eval, hf3_T, hf3_t] using this
  have hf4_addr : f4.regs rTmp2 = tableBase + 2 * jbg := by
    wram_simp [f4, f3, f2, f1, jbg]; omega
  have hf5 : ExecBounded w L (ram[rTmp2 ← rTmp2 + rOne]) f4 f5 1 := by
    have hf4_one : f4.regs rOne = 1 := by wram_simp [f4, f3, f2, f1, y31]
    have := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rTmp2) (i := rTmp2) (j := rOne)
      (x := f4) (by rw [hf4_addr, hf4_one]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
    simpa [f5, hf4_addr, hf4_one, BinOp.eval] using this
  have hf5_addr : f5.regs rTmp2 = tableBase + 2 * jbg + 1 := by wram_simp [f5]
  have hf6 : ExecBounded (B := .standard) w L (ram[rBg ← *rTmp2]) f5 f6 1 := by
    have := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rBg) (a := rTmp2) (x := f5)
      (by rw [hf5_addr]; omega)
    simpa [f6, hf5_addr, f5, f4, f3, f2, f1, hbg_mem] using this
  have htail : ExecBounded w L
      (ram[
        rTmp2 ← rVert + rVert;
        rTmp2 ← rTmp2 + rBg;
        rTmp2 ← rTmp2 + rTmp2;
        rTmp2 ← rTable + rTmp2;
        rTmp2 ← rTmp2 + rOne;
        rBg ← *rTmp2
      ]) y3 f6 6 :=
    hf1.seq (hf2.seq (hf3.seq (hf4.seq (hf5.seq hf6))))
  -- Assemble full execution and prove postconditions.
  have hfull : ExecBounded w L code x f6 (28 * m + 24 * R + 34) := by
    unfold code
    have hrest : ExecBounded w L
        (ram[
          while rIdx < rLen do [ ⟪phase1Body⟫ ];
          rLen ← rLen + rTwoR;
          while rIdx < rLen do [ ⟪phase2Body⟫ ];
          rTmp2 ← rVert + rVert;
          rTmp2 ← rTmp2 + rBg;
          rTmp2 ← rTmp2 + rTmp2;
          rTmp2 ← rTable + rTmp2;
          rTmp2 ← rTmp2 + rOne;
          rBg ← *rTmp2
        ]) x2 f6 ((2 * m + 1) * 14 + 2 + 1 + ((2 * R) * 12 + 2) + 6) :=
      hy1_exec.seq (hlen_upd.seq (hy3_exec.seq htail)) |>.mono (by omega)
    have hinit' : ExecBounded w L code x f6 (6 + ((2 * m + 1) * 14 + 2 + 1 + ((2 * R) * 12 + 2) +
      6)) := by
      unfold code
      exact (ExecBounded.const h1fit).seq ((ExecBounded.const h0fit).seq
        (hstep_branch.seq ((ExecBounded.const h0fit).seq hrest))) |>.mono (by omega)
    exact hinit'.mono (by omega)
  refine ⟨f6, hfull, ?_, y3B, y3Mod, by wram_simp [f6, f5, f4, f3, f2, f1, y3T],
    by wram_simp [f6, f5, f4, f3, f2, f1, y3S], by wram_simp [f6, f5, f4, f3, f2, f1, y3D],
    by wram_simp [f6, f5, f4, f3, f2, f1, y3L], by wram_simp [f6, f5, f4, f3, f2, f1, y32R],
    by wram_simp [f6, f5, f4, f3, f2, f1, y3V], by wram_simp [f6]⟩
  intro t ht
  have := y3Out t ht
  simpa [f6, f5, f4, f3, f2, f1, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    (by
      rw [this]
      congr 2
      ring)

end DeBruijnWalk

/-! ## Lemma 7 (`lem:fastRadius`) -/

/-- **Lemma 7 (`lem:fastRadius`)**: Let `H` be a fixed cellular automaton of radius `r` whose
initial configuration has finite support radius `m₀` over background `bg₀`. Given the De Bruijn
graph `Bᴴ` and the active window of `X_nᴴ` in memory, the uniform Word RAM subroutine
`DeBruijnWalk.code` computes the full configuration `X_{n+1}ᴴ` (its active window and updated
background color) in `O(n)` instructions, with all memory accesses strictly bounded by the buffer
and table footprint. -/
theorem lemma_fastRadius (H : CellularAutomaton) {m₀ : ℕ} {bg₀ : Bool}
    (hinit : H.init.HasFiniteSupportRadius m₀ bg₀) :
    ∃ T : ℕ → ℕ,
      (fun n : ℕ => (T n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) ∧
      ∀ (n : ℕ) (w L tableBase srcBase dstBase : ℕ) (x : Data 12),
        1 ≤ n →
        HoldsDeBruijnGraph tableBase H.radius H.rule x.mem →
        HoldsActiveWindow srcBase (m₀ + (n - 1) * H.radius) (H.configAt n) x.mem →
        (tableBase + 4 * 2 ^ (2 * H.radius) ≤ dstBase ∨
          dstBase + (2 * (m₀ + n * H.radius) + 1) ≤ tableBase) →
        (srcBase + (2 * (m₀ + (n - 1) * H.radius) + 1) ≤ dstBase ∨
          dstBase + (2 * (m₀ + n * H.radius) + 1) ≤ srcBase) →
        tableBase + 4 * 2 ^ (2 * H.radius) ≤ L →
        srcBase + (2 * (m₀ + (n - 1) * H.radius) + 1) ≤ L →
        dstBase + (2 * (m₀ + n * H.radius) + 1) ≤ L →
        Fits w L →
        x.regs DeBruijnWalk.rTable = tableBase →
        x.regs DeBruijnWalk.rSrc = srcBase →
        x.regs DeBruijnWalk.rDst = dstBase →
        x.regs DeBruijnWalk.rLen = 2 * (m₀ + (n - 1) * H.radius) + 1 →
        x.regs DeBruijnWalk.rTwoR = 2 * H.radius →
        x.regs DeBruijnWalk.rV = 2 ^ (2 * H.radius) →
        x.regs DeBruijnWalk.rBg = (backgroundAt H.rule bg₀ (n - 1)).toNat →
        ∃ y : Data 12,
          ExecBounded w L DeBruijnWalk.code x y (T n) ∧
          HoldsActiveWindow dstBase (m₀ + n * H.radius) (H.configAt (n + 1)) y.mem ∧
          y.regs DeBruijnWalk.rBg = (backgroundAt H.rule bg₀ n).toNat := by
  refine ⟨fun n => 28 * H.radius * n + (28 * m₀ + 24 * H.radius + 34),
    isBigO_linear_nat _ _, ?_⟩
  intro n w L tableBase srcBase dstBase x hn hB hW hdisjB hdisjS hLt hLs hLd hfit
    hrT hrS hrD hrL hr2R hrV hrBg
  have hm_eq : m₀ + (n - 1) * H.radius + H.radius = m₀ + n * H.radius := by
    have : (n - 1) * H.radius + H.radius = n * H.radius := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega
  have hX : (H.configAt n).HasFiniteSupportRadius (m₀ + (n - 1) * H.radius)
      (backgroundAt H.rule bg₀ (n - 1)) :=
    configAt_hasFiniteSupportRadius H hinit
  obtain ⟨y, hexec, hW', _, _, _, _, _, _, _, _, hBg'⟩ :=
    DeBruijnWalk.execBounded (w := w) (L := L) hX hB hW
      (by simpa [hm_eq] using hdisjB) (by simpa [hm_eq] using hdisjS)
      hLt hLs (by simpa [hm_eq] using hLd) hfit hrT hrS hrD hrL hr2R hrV hrBg
  refine ⟨y, hexec.mono ?_, ?_, ?_⟩
  · dsimp only
    have : (n - 1) * H.radius ≤ n * H.radius := Nat.mul_le_mul_right H.radius (Nat.sub_le n 1)
    have hmul : 28 * (m₀ + (n - 1) * H.radius) ≤ 28 * (m₀ + n * H.radius) := by omega
    have : 28 * (m₀ + n * H.radius) = 28 * m₀ + 28 * H.radius * n := by ring
    omega
  · rw [H.configAt_succ hn]
    simpa [hm_eq] using hW'
  · have hbg_eq : backgroundStep H.rule (backgroundAt H.rule bg₀ (n - 1)) =
        backgroundAt H.rule bg₀ n := by
      have hsub : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hsub, backgroundAt_succ]
    rw [← hbg_eq]
    exact hBg'

end Papers.arxiv_2409_07065
