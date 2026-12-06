module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Giang Trinh, Belaid Benhamou, "Static
   Analysis of Logic Programs via Boolean Networks", arXiv:2407.09015,
   https://arxiv.org/abs/2407.09015. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09015.CyclesAndStableModels
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Polynomial-Time Computation of Two Complementary Stable Models

This module formalizes the polynomial-time algorithmic claim of
**Theorem `theorem:one-scc-two-stable-models`** (`arXiv:2407.09015`, Section 3.2, line 600:
*"In addition, `A` and `B` can be computed in polynomial time"*), using `CslibFrontier`'s
structured Word-RAM model (`Cslib.WordRAM.UniformComputableListInPolyTime`):

* `FlatRule`, `FlatLP`: finite logic programs over `Fin n` with flat list-of-words encoding
  `encodeFlatLP` and input size `FlatLP.size`.
* `parityColorList`: Bellman–Ford parity 2-coloring returning a length-`n` list of colors in
  `{0, 1, 2}` (`1` for `A`, `2` for `B`, `0` for unused atoms).
* `parityColorCode`: an explicit fixed 15-register structured Word-RAM program (`Code .standard 15`)
  implementing `parityColorList` in `O(n · |encodeFlatLP L|) ≤ O(size²)` instructions.
* `uniformComputableListInPolyTime_parityColorList`: machine-checked Word-RAM polynomial-time
  certificate (`Cslib.WordRAM.UniformComputableListInPolyTime`).
* `theorem_one_scc_two_stable_models_polytime`: complete theorem combining uniform polynomial-time
  Word-RAM computability with full correctness — whenever `L.toLogicProgram` satisfies the
  hypotheses of Theorem `theorem:one-scc-two-stable-models` (strongly connected, has at least one
  arc, no negative cycle, acyclic `dg⁺(P)`, and `NoFacts`), the computed models `evenModel L` and
  `oddModel L` are two distinct complementary stable models of `L.toLogicProgram`.
-/

public section

namespace Papers.arxiv_2407_09015

open Cslib.WordRAM

/-! ### Flat word-RAM encoding of finite logic programs -/

/-- A rule over atoms `Fin n` given by its head, positive-body list, and negative-body list. -/
@[ext]
structure FlatRule (n : ℕ) where
  /-- Head atom `h(r)`. -/
  head : Fin n
  /-- Positive body atoms `b⁺(r)`. -/
  posBody : List (Fin n)
  /-- Negative body atoms `b⁻(r)`. -/
  negBody : List (Fin n)

/-- A finite logic program over atoms `Fin numAtoms` represented by an ordered list of rules. -/
@[ext]
structure FlatLP where
  /-- Number of atom indices. -/
  numAtoms : ℕ
  /-- List of rules of the program. -/
  rules : List (FlatRule numAtoms)

/-- Decode a `FlatRule n` to a `Rule (Fin n)`. -/
@[expose] def FlatRule.toRule {n : ℕ} (r : FlatRule n) : Rule (Fin n) where
  head := r.head
  posBody := r.posBody.toFinset
  negBody := r.negBody.toFinset

theorem FlatRule.toRule_eq {n : ℕ} (r : FlatRule n) :
    r.toRule = ⟨r.head, r.posBody.toFinset, r.negBody.toFinset⟩ := rfl

/-- Decode a `FlatLP` to a `LogicProgram (Fin L.numAtoms)`. -/
@[expose] def FlatLP.toLogicProgram (L : FlatLP) : LogicProgram (Fin L.numAtoms) where
  rules := (L.rules.map FlatRule.toRule).toFinset

/-- Flat word encoding of a single rule: `[head, |b⁺|, b⁺..., |b⁻|, b⁻...]`. -/
def encodeFlatRule {n : ℕ} (r : FlatRule n) : List ℕ :=
  r.head.val :: r.posBody.length ::
    (r.posBody.map Fin.val ++ r.negBody.length :: r.negBody.map Fin.val)

/-- Flat word encoding of a `FlatLP`: `[n, |rules|, enc(r₀)..., enc(r₁)...]`. -/
def encodeFlatLP (L : FlatLP) : List ℕ :=
  L.numAtoms :: L.rules.length :: L.rules.flatMap encodeFlatRule

/-- Combined input size of a `FlatLP`: encoding word count plus atom count. -/
def FlatLP.size (L : FlatLP) : ℕ :=
  (encodeFlatLP L).length + L.numAtoms

theorem length_encodeFlatRule {n : ℕ} (r : FlatRule n) :
    (encodeFlatRule r).length = 3 + r.posBody.length + r.negBody.length := by
  cases r
  simp only [encodeFlatRule, List.length_cons, List.length_append, List.length_map]
  omega

theorem two_le_length_encodeFlatLP (L : FlatLP) : 2 ≤ (encodeFlatLP L).length := by
  cases L
  simp [encodeFlatLP]

theorem two_le_size (L : FlatLP) : 2 ≤ L.size := by
  have := two_le_length_encodeFlatLP L
  simp only [FlatLP.size]
  omega

/-! ### Pure specification of Bellman–Ford parity 2-coloring -/

/-- One positive-body relaxation pass: if `c u > 0`, set `c h := c u`. -/
@[expose] def applyPosBody {n : ℕ} (h : Fin n) (pb : List (Fin n)) (c : Fin n → ℕ) : Fin n → ℕ :=
  pb.foldl (fun c u ↦ if 0 < c u then Function.update c h (c u) else c) c

/-- One negative-body relaxation pass: if `c u > 0`, set `c h := 3 - c u`. -/
@[expose] def applyNegBody {n : ℕ} (h : Fin n) (nb : List (Fin n)) (c : Fin n → ℕ) : Fin n → ℕ :=
  nb.foldl (fun c u ↦ if 0 < c u then Function.update c h (3 - c u) else c) c

/-- One rule relaxation step: relax positive body, then negative body. -/
@[expose] def applyRule {n : ℕ} (r : FlatRule n) (c : Fin n → ℕ) : Fin n → ℕ :=
  applyNegBody r.head r.negBody (applyPosBody r.head r.posBody c)

/-- One Bellman–Ford relaxation round over all rules of `L`. -/
@[expose] def applyRound (L : FlatLP) (c : Fin L.numAtoms → ℕ) : Fin L.numAtoms → ℕ :=
  L.rules.foldl (fun c r ↦ applyRule r c) c

/-- Initial color assignment: seed the head of the first rule (if any) with color `1`, and set
all other atoms to `0`. -/
@[expose] def initColor (L : FlatLP) : Fin L.numAtoms → ℕ :=
  match L.rules with
  | [] => fun _ ↦ 0
  | r₀ :: _ => fun v ↦ if v = r₀.head then 1 else 0

/-- Final color table after `L.numAtoms` Bellman–Ford rounds. -/
@[expose] def parityColorTable (L : FlatLP) : Fin L.numAtoms → ℕ :=
  (applyRound L)^[L.numAtoms] (initColor L)

/-- Output color list `[color(0), ..., color(n - 1)]` computed by the Word-RAM algorithm. -/
@[expose] def parityColorList (L : FlatLP) : List ℕ :=
  List.ofFn (parityColorTable L)

/-- Atoms assigned color `1` (even-parity class `A`) by `parityColorList L`. -/
@[expose] def evenModelOfList (n : ℕ) (colors : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n ↦ colors.getD v.val 0 = 1)

/-- Atoms assigned color `2` (odd-parity class `B`) by `parityColorList L`. -/
@[expose] def oddModelOfList (n : ℕ) (colors : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n ↦ colors.getD v.val 0 = 2)

theorem mem_evenModelOfList {n : ℕ} {colors : List ℕ} {v : Fin n} :
    v ∈ evenModelOfList n colors ↔ colors.getD v.val 0 = 1 := by
  simp [evenModelOfList]

theorem mem_oddModelOfList {n : ℕ} {colors : List ℕ} {v : Fin n} :
    v ∈ oddModelOfList n colors ↔ colors.getD v.val 0 = 2 := by
  simp [oddModelOfList]

/-! ### Structured Word-RAM program (`Cslib.WordRAM`) -/

private abbrev rZero : Fin 15 := 0
private abbrev rOne : Fin 15 := 1
private abbrev rThree : Fin 15 := 2
private abbrev rN : Fin 15 := 3
private abbrev rM : Fin 15 := 4
private abbrev rBase : Fin 15 := 5
private abbrev rBase1 : Fin 15 := 6
private abbrev rRound : Fin 15 := 7
private abbrev rRule : Fin 15 := 8
private abbrev rPtr : Fin 15 := 9
private abbrev rHeadAddr : Fin 15 := 10
private abbrev rBodyIdx : Fin 15 := 11
private abbrev rBodyLen : Fin 15 := 12
private abbrev rTmp : Fin 15 := 13
private abbrev rCol : Fin 15 := 14

/-- Body of the positive-body inner loop. -/
def posBodyStep : Code .standard 15 :=
  ram[
    rTmp ← *rPtr;
    rPtr ← rPtr + rOne;
    rTmp ← rBase1 + rTmp;
    rTmp ← *rTmp;
    if rZero < rTmp then [
      *rHeadAddr ← rTmp
    ] else [
      rZero ← rZero
    ];
    rBodyIdx ← rBodyIdx + rOne
  ]

/-- Positive-body inner loop over `rBodyLen` atoms starting at `rPtr`. -/
def posBodyLoop : Code .standard 15 :=
  ram[
    while rBodyIdx < rBodyLen do [
      ⟪posBodyStep⟫
    ]
  ]

/-- Body of the negative-body inner loop. -/
def negBodyStep : Code .standard 15 :=
  ram[
    rTmp ← *rPtr;
    rPtr ← rPtr + rOne;
    rTmp ← rBase1 + rTmp;
    rTmp ← *rTmp;
    if rZero < rTmp then [
      rCol ← rThree - rTmp;
      *rHeadAddr ← rCol
    ] else [
      rZero ← rZero
    ];
    rBodyIdx ← rBodyIdx + rOne
  ]

/-- Negative-body inner loop over `rBodyLen` atoms starting at `rPtr`. -/
def negBodyLoop : Code .standard 15 :=
  ram[
    while rBodyIdx < rBodyLen do [
      ⟪negBodyStep⟫
    ]
  ]

/-- One rule step: read head, relax positive body, relax negative body, advance `rRule`. -/
def ruleStepCode : Code .standard 15 :=
  ram[
    rTmp ← *rPtr;
    rPtr ← rPtr + rOne;
    rHeadAddr ← rBase1 + rTmp;
    rBodyLen ← *rPtr;
    rPtr ← rPtr + rOne;
    rBodyIdx ← #0;
    ⟪posBodyLoop⟫;
    rBodyLen ← *rPtr;
    rPtr ← rPtr + rOne;
    rBodyIdx ← #0;
    ⟪negBodyLoop⟫;
    rRule ← rRule + rOne
  ]

/-- One Bellman–Ford round over all `rM` rules starting at `rPtr = 3`. -/
def roundStepCode : Code .standard 15 :=
  ram[
    rPtr ← #3;
    rRule ← #0;
    while rRule < rM do [
      ⟪ruleStepCode⟫
    ];
    rRound ← rRound + rOne
  ]

/-- Complete 15-register Word-RAM program computing `parityColorList` at address `rBase`. -/
def parityColorCode : Code .standard 15 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rThree ← #3;
    rBase ← *rZero;
    rBase ← rBase + rOne;
    rBase1 ← rBase + rOne;
    rN ← *rOne;
    rTmp ← #2;
    rM ← *rTmp;
    *rBase ← rN;
    if rZero < rM then [
      rTmp ← *rThree;
      rTmp ← rBase1 + rTmp;
      *rTmp ← rOne
    ] else [
      rZero ← rZero
    ];
    rRound ← #0;
    while rRound < rN do [
      ⟪roundStepCode⟫
    ]
  ]

/-! ### Word-RAM memory invariant and symbolic execution proofs -/

/-- Memory holds the flat encoding of `L` at `0 .. |enc|`, the output header `n` at `|enc| + 1`,
and color table `c` at `|enc| + 2 + v`. -/
private structure HoldsState (L : FlatLP) (c : Fin L.numAtoms → ℕ) (mem : ℕ → ℕ) : Prop where
  len0 : mem 0 = (encodeFlatLP L).length
  input : ∀ i (hi : i < (encodeFlatLP L).length), mem (1 + i) = (encodeFlatLP L)[i]
  outLen : mem ((encodeFlatLP L).length + 1) = L.numAtoms
  colors : ∀ v : Fin L.numAtoms, mem ((encodeFlatLP L).length + 2 + v.val) = c v

/-- Fixed read-only registers preserved across all loops. -/
private structure FixedRegs (L : FlatLP) (d : Data 15) : Prop where
  hZero : d.regs rZero = 0
  hOne : d.regs rOne = 1
  hThree : d.regs rThree = 3
  hN : d.regs rN = L.numAtoms
  hM : d.regs rM = L.rules.length
  hBase : d.regs rBase = (encodeFlatLP L).length + 1
  hBase1 : d.regs rBase1 = (encodeFlatLP L).length + 2

private theorem HoldsState.write_color {L : FlatLP} {c : Fin L.numAtoms → ℕ} {mem : ℕ → ℕ}
    (h : HoldsState L c mem) (u : Fin L.numAtoms) (val : ℕ) :
    HoldsState L (Function.update c u val)
      (Function.update mem ((encodeFlatLP L).length + 2 + u.val) val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.len0
  · intro i hi
    rw [Function.update_of_ne (by omega)]
    exact h.input i hi
  · rw [Function.update_of_ne (by omega)]; exact h.outLen
  · intro v
    by_cases hvu : v = u
    · subst hvu; simp
    · have hne : (encodeFlatLP L).length + 2 + v.val ≠ (encodeFlatLP L).length + 2 + u.val := by
        intro heq; exact hvu (Fin.ext (by omega))
      rw [Function.update_of_ne hne, Function.update_of_ne hvu]
      exact h.colors v

/-- Arithmetic helper: for `logWidth 3 L.size ≤ w`, every number up to `L.size + 10` fits in `w`
bits (and `3 < 2 ^ w`). -/
private theorem fits_of_logWidth3 {L : FlatLP} {w : ℕ} (hw : logWidth 3 L.size ≤ w) :
    Fits w (L.size + 10) := by
  have hs2 : 2 ≤ L.size := two_le_size L
  have hlog : 1 ≤ Nat.log 2 L.size := by
    have hself : Nat.log 2 2 = 1 := by decide
    rw [← hself]
    exact Nat.log_mono_right hs2
  have hlt : L.size < 2 ^ (Nat.log 2 L.size + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hpow : (2 ^ (Nat.log 2 L.size + 1)) ^ 3 ≤ 2 ^ w := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by simpa [logWidth, Nat.mul_comm] using hw)
  have h64 : 64 ≤ 2 ^ w := by
    have h6 : 6 ≤ w := by
      have : 3 * (Nat.log 2 L.size + 1) ≤ w := hw
      omega
    exact le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) h6)
  change L.size + 10 < 2 ^ w
  by_cases hsmall : L.size ≤ 5
  · omega
  · have hcube : L.size + 10 < L.size ^ 3 := by
      have h6 : 6 ≤ L.size := by omega
      have hpow3 : L.size ^ 3 = L.size * L.size * L.size := by ring
      rw [hpow3]
      nlinarith
    have hlt3 : L.size ^ 3 < (2 ^ (Nat.log 2 L.size + 1)) ^ 3 :=
      Nat.pow_lt_pow_left hlt (by decide)
    omega

/-- Execute `posBodyLoop` on a slice of `pb.length` positive-body atoms at address `p0`. -/
private theorem exec_posBodyLoop {L : FlatLP} {w : ℕ} (hfit : Fits w (L.size + 10))
    (h : Fin L.numAtoms) (pb : List (Fin L.numAtoms)) (p0 : ℕ)
    (hp_bound : p0 + pb.length ≤ (encodeFlatLP L).length + 1)
    (hp_slice : ∀ j (hj : j < pb.length), (encodeFlatLP L)[p0 - 1 + j]? = some pb[j].val)
    (hp_ge1 : 1 ≤ p0)
    (c0 : Fin L.numAtoms → ℕ) (x : Data 15)
    (hF : FixedRegs L x) (hH : HoldsState L c0 x.mem)
    (hPtr : x.regs rPtr = p0) (hHead : x.regs rHeadAddr = (encodeFlatLP L).length + 2 + h.val)
    (hIdx : x.regs rBodyIdx = 0) (hLen : x.regs rBodyLen = pb.length) :
    ∃ y, ExecWithin w posBodyLoop x y (pb.length * 14 + 2) ∧
      FixedRegs L y ∧
      HoldsState L (applyPosBody h pb c0) y.mem ∧
      y.regs rPtr = p0 + pb.length ∧
      y.regs rHeadAddr = (encodeFlatLP L).length + 2 + h.val ∧
      y.regs rRule = x.regs rRule ∧
      y.regs rRound = x.regs rRound := by
  let stepFn : (Fin L.numAtoms → ℕ) → Fin L.numAtoms → (Fin L.numAtoms → ℕ) :=
    fun c u ↦ if 0 < c u then Function.update c h (c u) else c
  let Inv (j : ℕ) (y : Data 15) : Prop :=
    FixedRegs L y ∧
    HoldsState L ((pb.take j).foldl stepFn c0) y.mem ∧
    y.regs rPtr = p0 + j ∧
    y.regs rHeadAddr = (encodeFlatLP L).length + 2 + h.val ∧
    y.regs rBodyLen = pb.length ∧
    y.regs rRule = x.regs rRule ∧
    y.regs rRound = x.regs rRound
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := pb.length) (T := 12)
    (index := rBodyIdx) (limit := rBodyLen) (body := posBodyStep) Inv (fun _ hy ↦ hy.2.2.2.2.1) ?_
    (x := x) (by rw [hIdx]; exact Nat.zero_le _) ?_
  · obtain ⟨y, hy_exec, hy_inv, _⟩ := hloop
    rw [hIdx, Nat.sub_zero] at hy_exec
    refine ⟨y, hy_exec, hy_inv.1, ?_, hy_inv.2.2.1, hy_inv.2.2.2.1,
      hy_inv.2.2.2.2.2.1, hy_inv.2.2.2.2.2.2⟩
    simpa [applyPosBody, stepFn] using hy_inv.2.1
  · rintro y ⟨hyF, hyH, hyPtr, hyHead, hyLen, hyRule, hyRound⟩ hj
    have hlt_enc : p0 - 1 + y.regs rBodyIdx < (encodeFlatLP L).length := by omega
    have hmem_ptr : y.mem (p0 + y.regs rBodyIdx) = pb[y.regs rBodyIdx].val := by
      have h1 : p0 + y.regs rBodyIdx = 1 + (p0 - 1 + y.regs rBodyIdx) := by omega
      rw [h1, hyH.input (p0 - 1 + y.regs rBodyIdx) hlt_enc]
      have hsome := hp_slice (y.regs rBodyIdx) hj
      rw [List.getElem?_eq_getElem hlt_enc] at hsome
      exact Option.some.inj hsome
    have hcol_u : y.mem ((encodeFlatLP L).length + 2 + pb[y.regs rBodyIdx].val) =
        ((pb.take (y.regs rBodyIdx)).foldl stepFn c0) pb[y.regs rBodyIdx] :=
      hyH.colors pb[y.regs rBodyIdx]
    have hf1 : Fits w (p0 + y.regs rBodyIdx + 1) :=
      Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
    have hf2 : Fits w ((encodeFlatLP L).length + 2 + pb[y.regs rBodyIdx].val) := by
      have hlt_n : pb[y.regs rBodyIdx].val < L.numAtoms := pb[y.regs rBodyIdx].isLt
      exact Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
    have hf3 : Fits w (y.regs rBodyIdx + 1) :=
      Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
    have htake : (pb.take (y.regs rBodyIdx + 1)).foldl stepFn c0 =
        stepFn ((pb.take (y.regs rBodyIdx)).foldl stepFn c0) pb[y.regs rBodyIdx] := by
      rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
    apply WP.exists_execWithin
    unfold posBodyStep
    wram_exec [hyF.hZero, hyF.hOne, hyF.hThree, hyF.hN, hyF.hM, hyF.hBase, hyF.hBase1,
      hyPtr, hyHead, hyLen, hyRule, hyRound, hmem_ptr, hcol_u, hf1, hf2, hf3]
    · -- Branch `0 < color[u]`
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact ⟨by wram_simp [hyF.hZero], by wram_simp [hyF.hOne], by wram_simp [hyF.hThree],
          by wram_simp [hyF.hN], by wram_simp [hyF.hM], by wram_simp [hyF.hBase],
          by wram_simp [hyF.hBase1]⟩
      · wram_simp
        rw [htake]
        simp only [stepFn, hc, ↓reduceIte]
        exact hyH.write_color h _
      · wram_simp [hyPtr]; omega
      · wram_simp [hyHead]
      · wram_simp [hyLen]
      · wram_simp [hyRule]
      · wram_simp [hyRound]
      · wram_simp
    · -- Branch `¬(0 < color[u])`
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact ⟨by wram_simp [hyF.hZero], by wram_simp [hyF.hOne], by wram_simp [hyF.hThree],
          by wram_simp [hyF.hN], by wram_simp [hyF.hM], by wram_simp [hyF.hBase],
          by wram_simp [hyF.hBase1]⟩
      · wram_simp
        rw [htake]
        simp only [stepFn, hc, ↓reduceIte]
        exact hyH
      · wram_simp [hyPtr]; omega
      · wram_simp [hyHead]
      · wram_simp [hyLen]
      · wram_simp [hyRule]
      · wram_simp [hyRound]
      · wram_simp
  · refine ⟨hF, ?_, by simpa [hIdx] using hPtr, hHead, hLen, rfl, rfl⟩
    simpa [hIdx] using hH

/-- Execute `negBodyLoop` on a slice of `nb.length` negative-body atoms at address `p0`. -/
private theorem exec_negBodyLoop {L : FlatLP} {w : ℕ} (hfit : Fits w (L.size + 10))
    (h : Fin L.numAtoms) (nb : List (Fin L.numAtoms)) (p0 : ℕ)
    (hp_bound : p0 + nb.length ≤ (encodeFlatLP L).length + 1)
    (hp_slice : ∀ j (hj : j < nb.length), (encodeFlatLP L)[p0 - 1 + j]? = some nb[j].val)
    (hp_ge1 : 1 ≤ p0)
    (c0 : Fin L.numAtoms → ℕ) (x : Data 15)
    (hF : FixedRegs L x) (hH : HoldsState L c0 x.mem)
    (hPtr : x.regs rPtr = p0) (hHead : x.regs rHeadAddr = (encodeFlatLP L).length + 2 + h.val)
    (hIdx : x.regs rBodyIdx = 0) (hLen : x.regs rBodyLen = nb.length) :
    ∃ y, ExecWithin w negBodyLoop x y (nb.length * 15 + 2) ∧
      FixedRegs L y ∧
      HoldsState L (applyNegBody h nb c0) y.mem ∧
      y.regs rPtr = p0 + nb.length ∧
      y.regs rHeadAddr = (encodeFlatLP L).length + 2 + h.val ∧
      y.regs rRule = x.regs rRule ∧
      y.regs rRound = x.regs rRound := by
  let stepFn : (Fin L.numAtoms → ℕ) → Fin L.numAtoms → (Fin L.numAtoms → ℕ) :=
    fun c u ↦ if 0 < c u then Function.update c h (3 - c u) else c
  let Inv (j : ℕ) (y : Data 15) : Prop :=
    FixedRegs L y ∧
    HoldsState L ((nb.take j).foldl stepFn c0) y.mem ∧
    y.regs rPtr = p0 + j ∧
    y.regs rHeadAddr = (encodeFlatLP L).length + 2 + h.val ∧
    y.regs rBodyLen = nb.length ∧
    y.regs rRule = x.regs rRule ∧
    y.regs rRound = x.regs rRound
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := nb.length) (T := 13)
    (index := rBodyIdx) (limit := rBodyLen) (body := negBodyStep) Inv (fun _ hy ↦ hy.2.2.2.2.1) ?_
    (x := x) (by rw [hIdx]; exact Nat.zero_le _) ?_
  · obtain ⟨y, hy_exec, hy_inv, _⟩ := hloop
    rw [hIdx, Nat.sub_zero] at hy_exec
    refine ⟨y, hy_exec, hy_inv.1, ?_, hy_inv.2.2.1, hy_inv.2.2.2.1,
      hy_inv.2.2.2.2.2.1, hy_inv.2.2.2.2.2.2⟩
    simpa [applyNegBody, stepFn] using hy_inv.2.1
  · rintro y ⟨hyF, hyH, hyPtr, hyHead, hyLen, hyRule, hyRound⟩ hj
    have hlt_enc : p0 - 1 + y.regs rBodyIdx < (encodeFlatLP L).length := by omega
    have hmem_ptr : y.mem (p0 + y.regs rBodyIdx) = nb[y.regs rBodyIdx].val := by
      have h1 : p0 + y.regs rBodyIdx = 1 + (p0 - 1 + y.regs rBodyIdx) := by omega
      rw [h1, hyH.input (p0 - 1 + y.regs rBodyIdx) hlt_enc]
      have hsome := hp_slice (y.regs rBodyIdx) hj
      rw [List.getElem?_eq_getElem hlt_enc] at hsome
      exact Option.some.inj hsome
    have hcol_u : y.mem ((encodeFlatLP L).length + 2 + nb[y.regs rBodyIdx].val) =
        ((nb.take (y.regs rBodyIdx)).foldl stepFn c0) nb[y.regs rBodyIdx] :=
      hyH.colors nb[y.regs rBodyIdx]
    have hf1 : Fits w (p0 + y.regs rBodyIdx + 1) :=
      Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
    have hf2 : Fits w ((encodeFlatLP L).length + 2 + nb[y.regs rBodyIdx].val) := by
      have hlt_n : nb[y.regs rBodyIdx].val < L.numAtoms := nb[y.regs rBodyIdx].isLt
      exact Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
    have hf3 : Fits w (y.regs rBodyIdx + 1) :=
      Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
    have hf4 : Fits w (3 - ((nb.take (y.regs rBodyIdx)).foldl stepFn c0) nb[y.regs rBodyIdx]) :=
      Nat.lt_of_le_of_lt (by omega) hfit
    have htake : (nb.take (y.regs rBodyIdx + 1)).foldl stepFn c0 =
        stepFn ((nb.take (y.regs rBodyIdx)).foldl stepFn c0) nb[y.regs rBodyIdx] := by
      rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
    apply WP.exists_execWithin
    unfold negBodyStep
    wram_exec [hyF.hZero, hyF.hOne, hyF.hThree, hyF.hN, hyF.hM, hyF.hBase, hyF.hBase1,
      hyPtr, hyHead, hyLen, hyRule, hyRound, hmem_ptr, hcol_u, hf1, hf2, hf3, hf4]
    · -- Branch `0 < color[u]`
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact ⟨by wram_simp [hyF.hZero], by wram_simp [hyF.hOne], by wram_simp [hyF.hThree],
          by wram_simp [hyF.hN], by wram_simp [hyF.hM], by wram_simp [hyF.hBase],
          by wram_simp [hyF.hBase1]⟩
      · wram_simp
        rw [htake]
        simp only [stepFn, hc, ↓reduceIte]
        exact hyH.write_color h _
      · wram_simp [hyPtr]; omega
      · wram_simp [hyHead]
      · wram_simp [hyLen]
      · wram_simp [hyRule]
      · wram_simp [hyRound]
      · wram_simp
    · -- Branch `¬(0 < color[u])`
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact ⟨by wram_simp [hyF.hZero], by wram_simp [hyF.hOne], by wram_simp [hyF.hThree],
          by wram_simp [hyF.hN], by wram_simp [hyF.hM], by wram_simp [hyF.hBase],
          by wram_simp [hyF.hBase1]⟩
      · wram_simp
        rw [htake]
        simp only [stepFn, hc, ↓reduceIte]
        exact hyH
      · wram_simp [hyPtr]; omega
      · wram_simp [hyHead]
      · wram_simp [hyLen]
      · wram_simp [hyRule]
      · wram_simp [hyRound]
      · wram_simp
  · refine ⟨hF, ?_, by simpa [hIdx] using hPtr, hHead, hLen, rfl, rfl⟩
    simpa [hIdx] using hH

/-- Execute `ruleStepCode` on a rule `r` encoded at address `p0` (`≥ 3`). -/
private theorem exec_ruleStepCode {L : FlatLP} {w : ℕ} (hfit : Fits w (L.size + 10))
    (r : FlatRule L.numAtoms) (p0 : ℕ) (hp_ge1 : 1 ≤ p0)
    (hp_bound : p0 + (encodeFlatRule r).length ≤ (encodeFlatLP L).length + 1)
    (hp_slice : ∀ k (hk : k < (encodeFlatRule r).length),
      (encodeFlatLP L)[p0 - 1 + k]? = some (encodeFlatRule r)[k])
    (c0 : Fin L.numAtoms → ℕ) (x : Data 15)
    (hF : FixedRegs L x) (hH : HoldsState L c0 x.mem)
    (hPtr : x.regs rPtr = p0) (hRule_lt : x.regs rRule < L.rules.length) :
    ∃ y, ExecWithin w ruleStepCode x y ((encodeFlatRule r).length * 16) ∧
      FixedRegs L y ∧
      HoldsState L (applyRule r c0) y.mem ∧
      y.regs rPtr = p0 + (encodeFlatRule r).length ∧
      y.regs rRule = x.regs rRule + 1 ∧
      y.regs rRound = x.regs rRound := by
  have hrlen := length_encodeFlatRule r
  have hread_at : ∀ k (hk : k < (encodeFlatRule r).length),
      x.mem (p0 + k) = (encodeFlatRule r)[k] := by
    intro k hk
    have hlt : p0 - 1 + k < (encodeFlatLP L).length := by omega
    have h1 : p0 + k = 1 + (p0 - 1 + k) := by omega
    rw [h1, hH.input (p0 - 1 + k) hlt]
    have hs := hp_slice k hk
    rw [List.getElem?_eq_getElem hlt] at hs
    exact Option.some.inj hs
  have hmem0 : x.mem p0 = r.head.val := by
    simpa [encodeFlatRule] using hread_at 0 (by omega)
  have hmem1 : x.mem (p0 + 1) = r.posBody.length := by
    simpa [encodeFlatRule] using hread_at 1 (by omega)
  have hf_p1 : Fits w (p0 + 1) := Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
  have hf_p2 : Fits w (p0 + 2) := Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
  have hf_hd : Fits w ((encodeFlatLP L).length + 2 + r.head.val) := by
    have := r.head.isLt
    exact Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
  have hf_0 : Fits w 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hfit
  apply WP.exists_execWithin
  unfold ruleStepCode
  wram_exec [hF.hZero, hF.hOne, hF.hThree, hF.hN, hF.hM, hF.hBase, hF.hBase1,
    hPtr, hmem0, hmem1, hf_p1, hf_p2, hf_hd, hf_0]
  -- Now at `posBodyLoop`!
  refine WP.of_spec (exec_posBodyLoop hfit r.head r.posBody (p0 + 2) (by omega) ?_ (by omega)
    c0 _ ?_ hH (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)) ?_
  · intro j hj
    have hk : j + 2 < (encodeFlatRule r).length := by omega
    have hs := hp_slice (j + 2) hk
    have hidx : p0 + 2 - 1 + j = p0 - 1 + (j + 2) := by omega
    rw [hidx, hs]
    congr 1
    have hget : (encodeFlatRule r)[j + 2] =
        (r.posBody.map Fin.val ++ r.negBody.length :: r.negBody.map Fin.val)[j]'(by
          simp only [List.length_append, List.length_map, List.length_cons]; omega) := rfl
    rw [hget, List.getElem_append_left (by simpa using hj), List.getElem_map]
  · exact ⟨by wram_simp [hF.hZero], by wram_simp [hF.hOne], by wram_simp [hF.hThree],
      by wram_simp [hF.hN], by wram_simp [hF.hM], by wram_simp [hF.hBase],
      by wram_simp [hF.hBase1]⟩
  · rintro y1 ⟨hy1F, hy1H, hy1Ptr, hy1Head, hy1Rule, hy1Round⟩
    have hy1Rule' : y1.regs rRule = x.regs rRule := by
      rw [hy1Rule]; wram_simp
    have hy1Round' : y1.regs rRound = x.regs rRound := by
      rw [hy1Round]; wram_simp
    have hmem_q : y1.mem (p0 + 2 + r.posBody.length) = r.negBody.length := by
      have hlt : p0 - 1 + (r.posBody.length + 2) < (encodeFlatLP L).length := by omega
      have h1 : p0 + 2 + r.posBody.length = 1 + (p0 - 1 + (r.posBody.length + 2)) := by omega
      rw [h1, hy1H.input _ hlt]
      have hs := hp_slice (r.posBody.length + 2) (by omega)
      rw [List.getElem?_eq_getElem hlt] at hs
      rw [Option.some.inj hs]
      have hget : (encodeFlatRule r)[r.posBody.length + 2] =
          (r.posBody.map Fin.val ++ r.negBody.length :: r.negBody.map Fin.val)[r.posBody.length]'(by
            simp only [List.length_append, List.length_map, List.length_cons]; omega) := rfl
      rw [hget, List.getElem_append_right (by simp)]
      simp
    have hf_p3 : Fits w (p0 + 2 + r.posBody.length + 1) :=
      Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
    wram_exec [hy1F.hZero, hy1F.hOne, hy1F.hThree, hy1F.hN, hy1F.hM, hy1F.hBase, hy1F.hBase1,
      hy1Ptr, hy1Head, hy1Rule', hy1Round', hmem_q, hf_p3, hf_0]
    -- Now at `negBodyLoop`!
    refine WP.of_spec (exec_negBodyLoop hfit r.head r.negBody (p0 + 2 + r.posBody.length + 1)
      (by omega) ?_ (by omega) (applyPosBody r.head r.posBody c0) _ ?_ hy1H
      (by wram_simp) (by wram_simp [hy1Head]) (by wram_simp) (by wram_simp)) ?_
    · intro j hj
      have hk : r.posBody.length + j + 1 + 2 < (encodeFlatRule r).length := by omega
      have hs := hp_slice (r.posBody.length + j + 1 + 2) hk
      have hidx : p0 + 2 + r.posBody.length + 1 - 1 + j =
          p0 - 1 + (r.posBody.length + j + 1 + 2) := by omega
      rw [hidx, hs]
      congr 1
      have hget : (encodeFlatRule r)[r.posBody.length + j + 1 + 2] =
          (r.posBody.map Fin.val ++
            r.negBody.length :: r.negBody.map Fin.val)[r.posBody.length + j + 1]'(by
              simp only [List.length_append, List.length_map, List.length_cons]; omega) := rfl
      rw [hget, List.getElem_append_right (by simp; omega)]
      have hsub : r.posBody.length + j + 1 - (r.posBody.map Fin.val).length = j + 1 := by
        simp; omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_map]
    · exact ⟨by wram_simp [hy1F.hZero], by wram_simp [hy1F.hOne], by wram_simp [hy1F.hThree],
        by wram_simp [hy1F.hN], by wram_simp [hy1F.hM], by wram_simp [hy1F.hBase],
        by wram_simp [hy1F.hBase1]⟩
    · rintro y2 ⟨hy2F, hy2H, hy2Ptr, hy2Head, hy2Rule, hy2Round⟩
      have hy2Rule' : y2.regs rRule = x.regs rRule := by
        rw [hy2Rule]; wram_simp [hy1Rule']
      have hy2Round' : y2.regs rRound = x.regs rRound := by
        rw [hy2Round]; wram_simp [hy1Round']
      have hf_rule : Fits w (x.regs rRule + 1) := by
        have hlen_m : L.rules.length ≤ (encodeFlatLP L).length := by
          simp only [encodeFlatLP, List.length_cons]
          have : L.rules.length ≤ (L.rules.flatMap encodeFlatRule).length := by
            induction L.rules with
            | nil => simp
            | cons r0 rs ih =>
              simp only [List.length_cons, List.flatMap_cons, List.length_append,
                length_encodeFlatRule]
              omega
          omega
        exact Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
      wram_exec [hy2F.hZero, hy2F.hOne, hy2F.hThree, hy2F.hN, hy2F.hM, hy2F.hBase, hy2F.hBase1,
        hy2Ptr, hy2Head, hy2Rule', hy2Round', hf_rule]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨by wram_simp [hy2F.hZero], by wram_simp [hy2F.hOne], by wram_simp [hy2F.hThree],
          by wram_simp [hy2F.hN], by wram_simp [hy2F.hM], by wram_simp [hy2F.hBase],
          by wram_simp [hy2F.hBase1]⟩
      · simpa [applyRule] using hy2H
      · wram_simp [hy2Ptr]; omega
      · wram_simp [hy2Rule']
      · wram_simp [hy2Round']

/-- Execute the inner rule-scanning loop over a suffix `rs` of `L.rules` starting at `p0`. -/
private theorem exec_rulesLoop {L : FlatLP} {w : ℕ} (hfit : Fits w (L.size + 10))
    (rs : List (FlatRule L.numAtoms)) :
    ∀ (p0 : ℕ) (c0 : Fin L.numAtoms → ℕ) (x : Data 15),
      1 ≤ p0 →
      p0 + (rs.flatMap encodeFlatRule).length = (encodeFlatLP L).length + 1 →
      (∀ k (hk : k < (rs.flatMap encodeFlatRule).length),
        (encodeFlatLP L)[p0 - 1 + k]? = some (rs.flatMap encodeFlatRule)[k]) →
      FixedRegs L x →
      HoldsState L c0 x.mem →
      x.regs rPtr = p0 →
      x.regs rRule + rs.length = L.rules.length →
      ∃ y, ExecWithin w (Code.loop (.lt rRule rM) ruleStepCode) x y
          ((rs.flatMap encodeFlatRule).length * 18 + 2) ∧
        FixedRegs L y ∧
        HoldsState L (rs.foldl (fun c r ↦ applyRule r c) c0) y.mem ∧
        y.regs rRound = x.regs rRound := by
  induction rs with
  | nil =>
    intro p0 c0 x _ _ _ hF hH _ hRule
    have hEq : x.regs rRule = L.rules.length := by simpa using hRule
    apply WP.exists_execWithin
    apply WP.loop_exit
    · simp [Cond.Holds, hEq, hF.hM]
    · exact ⟨by omega, hF, hH, rfl⟩
  | cons r rest ih =>
    intro p0 c0 x hp_ge1 hp_end hp_slice hF hH hPtr hRule
    have hRule_lt : x.regs rRule < L.rules.length := by simp at hRule; omega
    have hlen_cons : ((r :: rest).flatMap encodeFlatRule).length =
        (encodeFlatRule r).length + (rest.flatMap encodeFlatRule).length := by
      simp [List.flatMap_cons]
    have hrlen := length_encodeFlatRule r
    apply WP.exists_execWithin
    apply WP.loop_iter
    · simp [Cond.Holds, hF.hM, hRule_lt]
    · refine WP.of_spec (exec_ruleStepCode hfit r p0 hp_ge1 (by omega) ?_ c0 x hF hH hPtr
        hRule_lt) ?_
      · intro k hk
        have hk' : k < ((r :: rest).flatMap encodeFlatRule).length := by omega
        have hs := hp_slice k hk'
        rw [hs]
        congr 1
        simp only [List.flatMap_cons]
        exact List.getElem_append_left hk
      · rintro y1 ⟨hy1F, hy1H, hy1Ptr, hy1Rule, hy1Round⟩
        refine WP.of_spec (ih (p0 + (encodeFlatRule r).length) (applyRule r c0) y1
          (by omega) (by omega) ?_ hy1F hy1H hy1Ptr (by simp at hRule; omega)) ?_
        · intro k hk
          have hk' : (encodeFlatRule r).length + k <
              ((r :: rest).flatMap encodeFlatRule).length := by omega
          have hs := hp_slice ((encodeFlatRule r).length + k) hk'
          have hidx : p0 + (encodeFlatRule r).length - 1 + k =
              p0 - 1 + ((encodeFlatRule r).length + k) := by omega
          rw [hidx, hs]
          congr 1
          simp only [List.flatMap_cons]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp
        · rintro y2 ⟨hy2F, hy2H, hy2Round⟩
          refine ⟨?_, hy2F, by simpa [List.foldl_cons] using hy2H, hy2Round.trans hy1Round⟩
          omega

/-- Execute one full Bellman–Ford round (`roundStepCode`). -/
private theorem exec_roundStepCode {L : FlatLP} {w : ℕ} (hfit : Fits w (L.size + 10))
    (c0 : Fin L.numAtoms → ℕ) (x : Data 15)
    (hF : FixedRegs L x) (hH : HoldsState L c0 x.mem)
    (hRound_lt : x.regs rRound < L.numAtoms) :
    ∃ y, ExecWithin w roundStepCode x y ((encodeFlatLP L).length * 18 + 6) ∧
      FixedRegs L y ∧
      HoldsState L (applyRound L c0) y.mem ∧
      y.regs rRound = x.regs rRound + 1 := by
  have hf3 : Fits w 3 := Nat.lt_of_le_of_lt (by omega) hfit
  have hf0 : Fits w 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hfit
  have hf_rnd : Fits w (x.regs rRound + 1) :=
    Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
  have hlen_enc : (encodeFlatLP L).length = 2 + (L.rules.flatMap encodeFlatRule).length := by
    simp only [encodeFlatLP, List.length_cons]
    omega
  apply WP.exists_execWithin
  unfold roundStepCode
  wram_exec [hF.hZero, hF.hOne, hF.hThree, hF.hN, hF.hM, hF.hBase, hF.hBase1, hf3, hf0]
  refine WP.of_spec (exec_rulesLoop hfit L.rules 3 c0 _ (by omega) (by omega) ?_ ?_ hH
    (by wram_simp) (by wram_simp)) ?_
  · intro k hk
    have hlt : k + 2 < (encodeFlatLP L).length := by omega
    have hidx : 3 - 1 + k = k + 2 := by omega
    rw [hidx, List.getElem?_eq_getElem hlt]
    rfl
  · exact ⟨by wram_simp [hF.hZero], by wram_simp [hF.hOne], by wram_simp [hF.hThree],
      by wram_simp [hF.hN], by wram_simp [hF.hM], by wram_simp [hF.hBase],
      by wram_simp [hF.hBase1]⟩
  · rintro y1 ⟨hy1F, hy1H, hy1Round⟩
    have hy1Round' : y1.regs rRound = x.regs rRound := by
      rw [hy1Round]; wram_simp
    wram_exec [hy1F.hZero, hy1F.hOne, hy1F.hThree, hy1F.hN, hy1F.hM, hy1F.hBase, hy1F.hBase1,
      hy1Round', hf_rnd]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨by wram_simp [hy1F.hZero], by wram_simp [hy1F.hOne], by wram_simp [hy1F.hThree],
        by wram_simp [hy1F.hN], by wram_simp [hy1F.hM], by wram_simp [hy1F.hBase],
        by wram_simp [hy1F.hBase1]⟩
    · exact hy1H
    · wram_simp [hy1Round']

/-- Execute the full `parityColorCode` program from initial state `.init (encodeFlatLP L)`. -/
private theorem exec_parityColorCode {L : FlatLP} {w : ℕ} (hw : logWidth 3 L.size ≤ w) :
    ∃ y, ExecWithin w parityColorCode (.init (encodeFlatLP L)) y
        (L.numAtoms * ((encodeFlatLP L).length * 18 + 8) + 25) ∧
      outputList y.mem (y.regs rBase) = parityColorList L ∧
      Fits w (y.regs rBase + (parityColorList L).length) := by
  have hfit : Fits w (L.size + 10) := fits_of_logWidth3 hw
  have hf0 : Fits w 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hfit
  have hf1 : Fits w 1 := Nat.lt_of_le_of_lt (by omega) hfit
  have hf2 : Fits w 2 := Nat.lt_of_le_of_lt (by omega) hfit
  have hf3 : Fits w 3 := Nat.lt_of_le_of_lt (by omega) hfit
  have hf_b : Fits w ((encodeFlatLP L).length + 1) :=
    Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
  have hf_b1 : Fits w ((encodeFlatLP L).length + 2) :=
    Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
  have hinit0 : (Data.init (encodeFlatLP L) : Data 15).mem 0 = (encodeFlatLP L).length := rfl
  have hinit1 : (Data.init (encodeFlatLP L) : Data 15).mem 1 = L.numAtoms := by
    simp [Data.init_mem_succ, encodeFlatLP]
  have hinit2 : (Data.init (encodeFlatLP L) : Data 15).mem 2 = L.rules.length := by
    simp [Data.init_mem_succ, encodeFlatLP]
  -- Initial memory satisfies `HoldsState` for the all-zero table after storing `n` at `base`.
  have hH_zero : HoldsState L (fun _ ↦ 0)
      (Function.update (Data.init (encodeFlatLP L) : Data 15).mem
        ((encodeFlatLP L).length + 1) L.numAtoms) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hinit0
    · intro i hi
      rw [Function.update_of_ne (by omega)]
      have : 1 + i = i + 1 := by omega
      rw [this, Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
    · simp
    · intro v
      rw [Function.update_of_ne (by omega)]
      have hadd : (encodeFlatLP L).length + 2 + v.val =
          ((encodeFlatLP L).length + 1 + v.val) + 1 := by omega
      rw [hadd, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl
  -- After the seed conditional, memory satisfies `HoldsState L (initColor L)`.
  let Inv (k : ℕ) (y : Data 15) : Prop :=
    FixedRegs L y ∧ HoldsState L ((applyRound L)^[k] (initColor L)) y.mem
  have hrun_outer : ∀ (x0 : Data 15),
      FixedRegs L x0 → HoldsState L (initColor L) x0.mem → x0.regs rRound = 0 →
      ∃ y, ExecWithin w (Code.loop (.lt rRound rN) roundStepCode) x0 y
          (L.numAtoms * ((encodeFlatLP L).length * 18 + 8) + 2) ∧
        outputList y.mem (y.regs rBase) = parityColorList L ∧
        Fits w (y.regs rBase + (parityColorList L).length) := by
    intro x0 hx0F hx0H hx0R
    have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := L.numAtoms)
      (T := (encodeFlatLP L).length * 18 + 6) (index := rRound) (limit := rN)
      (body := roundStepCode) Inv (fun _ hy ↦ hy.1.hN) ?_
      (x := x0) (by rw [hx0R]; exact Nat.zero_le _) ?_
    · obtain ⟨y, hy_exec, ⟨hyF, hyH⟩, _⟩ := hloop
      rw [hx0R, Nat.sub_zero] at hy_exec
      refine ⟨y, hy_exec, ?_, ?_⟩
      · rw [hyF.hBase, outputList_eq_iff]
        refine ⟨by simpa [parityColorList] using hyH.outLen, ?_⟩
        intro i
        have hi : i.val < L.numAtoms := by simpa [parityColorList] using i.isLt
        have hcol := hyH.colors ⟨i.val, hi⟩
        have haddr : (encodeFlatLP L).length + 1 + 1 + i.val =
            (encodeFlatLP L).length + 2 + i.val := by omega
        change y.mem ((encodeFlatLP L).length + 1 + 1 + i.val) = (parityColorList L)[i.val]
        rw [haddr, hcol]
        simp [parityColorList, parityColorTable]
      · rw [hyF.hBase]
        have hlen : (parityColorList L).length = L.numAtoms := by simp [parityColorList]
        rw [hlen]
        exact Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
    · rintro y ⟨hyF, hyH⟩ hk
      obtain ⟨z, hz_exec, hzF, hzH, hzR⟩ := exec_roundStepCode hfit _ y hyF hyH hk
      refine ⟨z, hz_exec, ⟨hzF, ?_⟩, hzR⟩
      simpa only [Function.iterate_succ_apply'] using hzH
    · refine ⟨hx0F, ?_⟩
      simpa [hx0R] using hx0H
  apply WP.exists_execWithin
  unfold parityColorCode
  cases hrules : L.rules with
  | nil =>
    have hm0 : L.rules.length = 0 := by simp [hrules]
    wram_exec [hinit0, hinit1, hinit2, hm0, hf0, hf1, hf2, hf3, hf_b, hf_b1]
    refine WP.of_spec (hrun_outer _ ?_ ?_ (by wram_simp)) ?_
    · exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hm0],
        by wram_simp, by wram_simp⟩
    · have heq : (fun _ : Fin L.numAtoms ↦ 0) = initColor L := by
        funext v; simp [initColor, hrules]
      rw [← heq]
      simpa using hH_zero
    · rintro y ⟨hout, hfit_out⟩
      exact ⟨by omega, hout, hfit_out⟩
  | cons r0 rest =>
    have hlen_gt : 3 < (encodeFlatLP L).length + 1 := by
      simp [encodeFlatLP, hrules, encodeFlatRule]
    have hmem3 : (Data.init (encodeFlatLP L) : Data 15).mem 3 = r0.head.val := by
      simp [Data.init_mem_succ, encodeFlatLP, hrules, encodeFlatRule]
    have hf_seed : Fits w ((encodeFlatLP L).length + 1 + 1 + r0.head.val) := by
      have := r0.head.isLt
      exact Nat.lt_of_le_of_lt (by simp [FlatLP.size]; omega) hfit
    have hm_pos : 0 < L.rules.length := by simp [hrules]
    wram_exec [hinit0, hinit1, hinit2, hmem3, hm_pos, hf0, hf1, hf2, hf3, hf_b, hf_b1, hf_seed]
    refine WP.of_spec (hrun_outer _ ?_ ?_ (by wram_simp)) ?_
    · exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp⟩
    · have hH_seed : HoldsState L (initColor L)
          (Function.update (Function.update (Data.init (encodeFlatLP L) : Data 15).mem
            ((encodeFlatLP L).length + 1) L.numAtoms)
            ((encodeFlatLP L).length + 2 + r0.head.val) 1) := by
        have heq : Function.update (fun _ : Fin L.numAtoms ↦ 0) r0.head 1 = initColor L := by
          funext v
          simp [initColor, hrules, Function.update]
        rw [← heq]
        exact hH_zero.write_color r0.head 1
      have haddr : (encodeFlatLP L).length + 1 + 1 + r0.head.val =
          (encodeFlatLP L).length + 2 + r0.head.val := by omega
      wram_simp [hmem3, haddr]
      exact hH_seed
    · rintro y ⟨hout, hfit_out⟩
      exact ⟨by omega, hout, hfit_out⟩

/-- **Uniform Word-RAM polynomial-time certificate**: `parityColorList` is uniformly computable
on a standard Word RAM in `O(size²)` instructions. -/
theorem uniformComputableListInPolyTime_parityColorList :
    UniformComputableListInPolyTime .standard parityColorList (fun _ L ↦ encodeFlatLP L)
      FlatLP.size := by
  let T : ℕ → ℕ := fun s ↦ 26 * (s + 1) ^ 2
  have hT : Cslib.PolynomiallyBounded T :=
    Cslib.polynomiallyBounded_iff_le.2 ⟨26, 2, fun n ↦ le_rfl⟩
  have hadm : InputAdmissible (fun _ L ↦ encodeFlatLP L) (fun L w ↦ logWidth 3 L.size ≤ w) :=
    fun L ↦ InputFits.exists_width (encodeFlatLP L) (logWidth 3 L.size)
  refine ⟨T, hT, 3, by decide, 15, parityColorCode.program rBase, ?_, hadm⟩
  have hprog := parityColorCode.computesListInTime_program (encode := fun _ L ↦ encodeFlatLP L)
    (time := fun L _ ↦ L.numAtoms * ((encodeFlatLP L).length * 18 + 8) + 25)
    (allowed := fun L w ↦ logWidth 3 L.size ≤ w) (f := parityColorList) rBase
    (fun L _ hw _ ↦ exec_parityColorCode hw)
  refine hprog.mono (fun L _ ↦ ?_) (fun _ _ h ↦ h)
  have h1 : L.numAtoms ≤ L.size := Nat.le_add_left _ _
  have h2 : (encodeFlatLP L).length ≤ L.size := Nat.le_add_right _ _
  have hprod : L.numAtoms * ((encodeFlatLP L).length * 18 + 8) ≤ L.size * (L.size * 18 + 8) :=
    Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.mul_le_mul_right 18 h2) 8)
  dsimp only [T]
  nlinarith

/-! ### Mathematical correctness of `parityColorList` -/

/-- Split a nonempty signed walk at its last arc. -/
private theorem signedWalk_split_last {V : Type*} {G : SignedDigraph V} {u v : V}
    (w : G.SignedWalk u v) (hlen : 0 < w.length) :
    ∃ (x : V) (s : Sign) (w' : G.SignedWalk u x) (_ : G.Adj x v s),
      w'.length + 1 = w.length := by
  induction w with
  | nil => simp at hlen
  | @cons a b c s0 h0 rest ih =>
    cases rest with
    | nil => exact ⟨a, s0, .nil, h0, rfl⟩
    | @cons b' d e s1 h1 rest' =>
      obtain ⟨x, s, r', h, hrlen⟩ := ih (Nat.succ_pos _)
      exact ⟨x, s, .cons h0 r', h, by simp [← hrlen]⟩

/-- Target color determined by a balance 2-coloring `b : P.Atom → Bool` (`1` for `true`,
`2` for `false`, `0` outside `P.atoms`). -/
private noncomputable def targetColor (L : FlatLP) (b : L.toLogicProgram.Atom → Bool)
    (v : Fin L.numAtoms) : ℕ :=
  if hv : v ∈ L.toLogicProgram.atoms then
    if b ⟨v, hv⟩ then 1 else 2
  else 0

/-- Consistency invariant: every vertex has color either `0` or its target color. -/
private def ColorConsistent (L : FlatLP) (b : L.toLogicProgram.Atom → Bool)
    (c : Fin L.numAtoms → ℕ) : Prop :=
  ∀ v : Fin L.numAtoms, c v = 0 ∨ c v = targetColor L b v

private theorem targetColor_ne_zero {L : FlatLP} {b : L.toLogicProgram.Atom → Bool}
    {v : Fin L.numAtoms} (hv : v ∈ L.toLogicProgram.atoms) :
    targetColor L b v ≠ 0 := by
  simp only [targetColor, hv, ↓reduceDIte]
  cases b ⟨v, hv⟩ <;> simp

private theorem mem_atoms_of_targetColor_ne_zero {L : FlatLP} {b : L.toLogicProgram.Atom → Bool}
    {v : Fin L.numAtoms} (hne : targetColor L b v ≠ 0) :
    v ∈ L.toLogicProgram.atoms := by
  by_contra h
  simp [targetColor, h] at hne

private theorem applyPosBody_consistent_and_mono {L : FlatLP} {b : L.toLogicProgram.Atom → Bool}
    (hpos : ∀ u v, L.toLogicProgram.depGraph.pos.Adj u v → b u = b v)
    {r : FlatRule L.numAtoms} (hr : r ∈ L.rules)
    (pb : List (Fin L.numAtoms)) (hpb : ∀ u ∈ pb, u ∈ r.posBody) :
    ∀ {c : Fin L.numAtoms → ℕ}, ColorConsistent L b c →
      ColorConsistent L b (applyPosBody r.head pb c) ∧
      (∀ v, c v ≠ 0 → applyPosBody r.head pb c v = c v) ∧
      (∀ u ∈ pb, c u ≠ 0 → applyPosBody r.head pb c r.head = targetColor L b r.head) := by
  induction pb with
  | nil =>
    intro c hc
    exact ⟨hc, fun _ _ ↦ rfl, fun _ hu _ ↦ False.elim (List.not_mem_nil hu)⟩
  | cons a rest ih =>
    intro c hc
    let c1 := if 0 < c a then Function.update c r.head (c a) else c
    have hr_mem : r.toRule ∈ L.toLogicProgram.rules :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
    have ha_pos : a ∈ r.toRule.posBody := List.mem_toFinset.mpr (hpb a (List.mem_cons_self ..))
    have hc1_cons : ColorConsistent L b c1 := by
      intro v
      by_cases hca : 0 < c a
      · simp only [c1, hca, ↓reduceIte]
        by_cases hvh : v = r.head
        · subst hvh
          right
          rw [Function.update_self]
          have hca_tgt : c a = targetColor L b a := (hc a).resolve_left (by omega)
          have ha_atom : a ∈ L.toLogicProgram.atoms :=
            L.toLogicProgram.posBody_subset_atoms hr_mem ha_pos
          have hh_atom : r.head ∈ L.toLogicProgram.atoms :=
            L.toLogicProgram.head_mem_atoms hr_mem
          have hadj : L.toLogicProgram.depGraph.pos.Adj ⟨a, ha_atom⟩ ⟨r.head, hh_atom⟩ :=
            (L.toLogicProgram.depGraph_pos_adj _ _).mpr ⟨r.toRule, hr_mem, rfl, ha_pos⟩
          rw [hca_tgt]
          simp only [targetColor, ha_atom, hh_atom, ↓reduceDIte, hpos _ _ hadj]
        · rw [Function.update_of_ne hvh]
          exact hc v
      · simp only [c1, hca, ↓reduceIte]
        exact hc v
    have hc1_mono : ∀ v, c v ≠ 0 → c1 v = c v := by
      intro v hv
      by_cases hca : 0 < c a
      · simp only [c1, hca, ↓reduceIte]
        by_cases hvh : v = r.head
        · subst hvh
          rw [Function.update_self]
          have hv_tgt : c r.head = targetColor L b r.head := (hc r.head).resolve_left hv
          have hc1_tgt : c1 r.head = targetColor L b r.head := by
            have := hc1_cons r.head
            have ha_atom : a ∈ L.toLogicProgram.atoms :=
              L.toLogicProgram.posBody_subset_atoms hr_mem ha_pos
            have hca_tgt : c a = targetColor L b a := (hc a).resolve_left (by omega)
            have hne : c1 r.head ≠ 0 := by
              simp only [c1, hca, ↓reduceIte, Function.update_self]
              rw [hca_tgt]
              exact targetColor_ne_zero ha_atom
            exact this.resolve_left hne
          simp only [c1, hca, ↓reduceIte, Function.update_self] at hc1_tgt
          exact hc1_tgt.trans hv_tgt.symm
        · rw [Function.update_of_ne hvh]
      · simp only [c1, hca, ↓reduceIte]
    have hrest := ih (fun u hu ↦ hpb u (List.mem_cons_of_mem a hu)) hc1_cons
    refine ⟨hrest.1, fun v hv ↦ ?_, fun u hu hcu ↦ ?_⟩
    · have hc1v : c1 v ≠ 0 := by rw [hc1_mono v hv]; exact hv
      exact (hrest.2.1 v hc1v).trans (hc1_mono v hv)
    · rcases List.mem_cons.mp hu with rfl | hmem
      · have hca_pos : 0 < c u := Nat.pos_of_ne_zero hcu
        have hc1_head : c1 r.head = targetColor L b r.head := by
          have ha_atom : u ∈ L.toLogicProgram.atoms :=
            L.toLogicProgram.posBody_subset_atoms hr_mem ha_pos
          have hh_atom : r.head ∈ L.toLogicProgram.atoms :=
            L.toLogicProgram.head_mem_atoms hr_mem
          have hadj : L.toLogicProgram.depGraph.pos.Adj ⟨u, ha_atom⟩ ⟨r.head, hh_atom⟩ :=
            (L.toLogicProgram.depGraph_pos_adj _ _).mpr ⟨r.toRule, hr_mem, rfl, ha_pos⟩
          have hcu_tgt : c u = targetColor L b u := (hc u).resolve_left hcu
          simp only [c1, hca_pos, ↓reduceIte, Function.update_self]
          rw [hcu_tgt]
          simp only [targetColor, ha_atom, hh_atom, ↓reduceDIte, hpos _ _ hadj]
        have hh_atom : r.head ∈ L.toLogicProgram.atoms :=
          L.toLogicProgram.head_mem_atoms hr_mem
        have hc1_ne : c1 r.head ≠ 0 := by rw [hc1_head]; exact targetColor_ne_zero hh_atom
        exact (hrest.2.1 r.head hc1_ne).trans hc1_head
      · have hc1u : c1 u ≠ 0 := by rw [hc1_mono u hcu]; exact hcu
        exact hrest.2.2 u hmem hc1u

private theorem applyNegBody_consistent_and_mono {L : FlatLP} {b : L.toLogicProgram.Atom → Bool}
    (hneg : ∀ u v, L.toLogicProgram.depGraph.neg.Adj u v → b u = !b v)
    {r : FlatRule L.numAtoms} (hr : r ∈ L.rules)
    (nb : List (Fin L.numAtoms)) (hnb : ∀ u ∈ nb, u ∈ r.negBody) :
    ∀ {c : Fin L.numAtoms → ℕ}, ColorConsistent L b c →
      ColorConsistent L b (applyNegBody r.head nb c) ∧
      (∀ v, c v ≠ 0 → applyNegBody r.head nb c v = c v) ∧
      (∀ u ∈ nb, c u ≠ 0 → applyNegBody r.head nb c r.head = targetColor L b r.head) := by
  induction nb with
  | nil =>
    intro c hc
    exact ⟨hc, fun _ _ ↦ rfl, fun _ hu _ ↦ False.elim (List.not_mem_nil hu)⟩
  | cons a rest ih =>
    intro c hc
    let c1 := if 0 < c a then Function.update c r.head (3 - c a) else c
    have hr_mem : r.toRule ∈ L.toLogicProgram.rules :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
    have ha_neg : a ∈ r.toRule.negBody := List.mem_toFinset.mpr (hnb a (List.mem_cons_self ..))
    have hflip : ∀ hca : 0 < c a, 3 - c a = targetColor L b r.head := by
      intro hca
      have hca_tgt : c a = targetColor L b a := (hc a).resolve_left (by omega)
      have ha_atom : a ∈ L.toLogicProgram.atoms :=
        L.toLogicProgram.negBody_subset_atoms hr_mem ha_neg
      have hh_atom : r.head ∈ L.toLogicProgram.atoms :=
        L.toLogicProgram.head_mem_atoms hr_mem
      have hadj : L.toLogicProgram.depGraph.neg.Adj ⟨a, ha_atom⟩ ⟨r.head, hh_atom⟩ :=
        (L.toLogicProgram.depGraph_neg_adj _ _).mpr ⟨r.toRule, hr_mem, rfl, ha_neg⟩
      rw [hca_tgt]
      simp only [targetColor, ha_atom, hh_atom, ↓reduceDIte, hneg _ _ hadj]
      cases b ⟨r.head, hh_atom⟩ <;> rfl
    have hc1_cons : ColorConsistent L b c1 := by
      intro v
      by_cases hca : 0 < c a
      · simp only [c1, hca, ↓reduceIte]
        by_cases hvh : v = r.head
        · subst hvh; right; rw [Function.update_self]; exact hflip hca
        · rw [Function.update_of_ne hvh]; exact hc v
      · simp only [c1, hca, ↓reduceIte]; exact hc v
    have hc1_mono : ∀ v, c v ≠ 0 → c1 v = c v := by
      intro v hv
      by_cases hca : 0 < c a
      · simp only [c1, hca, ↓reduceIte]
        by_cases hvh : v = r.head
        · subst hvh
          rw [Function.update_self, hflip hca]
          exact ((hc r.head).resolve_left hv).symm
        · rw [Function.update_of_ne hvh]
      · simp only [c1, hca, ↓reduceIte]
    have hrest := ih (fun u hu ↦ hnb u (List.mem_cons_of_mem a hu)) hc1_cons
    refine ⟨hrest.1, fun v hv ↦ ?_, fun u hu hcu ↦ ?_⟩
    · have hc1v : c1 v ≠ 0 := by rw [hc1_mono v hv]; exact hv
      exact (hrest.2.1 v hc1v).trans (hc1_mono v hv)
    · rcases List.mem_cons.mp hu with rfl | hmem
      · have hca_pos : 0 < c u := Nat.pos_of_ne_zero hcu
        have hc1_head : c1 r.head = targetColor L b r.head := by
          simp only [c1, hca_pos, ↓reduceIte, Function.update_self]
          exact hflip hca_pos
        have hh_atom : r.head ∈ L.toLogicProgram.atoms :=
          L.toLogicProgram.head_mem_atoms hr_mem
        have hc1_ne : c1 r.head ≠ 0 := by rw [hc1_head]; exact targetColor_ne_zero hh_atom
        exact (hrest.2.1 r.head hc1_ne).trans hc1_head
      · have hc1u : c1 u ≠ 0 := by rw [hc1_mono u hcu]; exact hcu
        exact hrest.2.2 u hmem hc1u

private theorem applyRules_consistent_and_mono {L : FlatLP} {b : L.toLogicProgram.Atom → Bool}
    (hpos : ∀ u v, L.toLogicProgram.depGraph.pos.Adj u v → b u = b v)
    (hneg : ∀ u v, L.toLogicProgram.depGraph.neg.Adj u v → b u = !b v)
    (rs : List (FlatRule L.numAtoms)) (hrs : ∀ r ∈ rs, r ∈ L.rules) :
    ∀ {c : Fin L.numAtoms → ℕ}, ColorConsistent L b c →
      ColorConsistent L b (rs.foldl (fun c r ↦ applyRule r c) c) ∧
      (∀ v, c v ≠ 0 → rs.foldl (fun c r ↦ applyRule r c) c v = c v) ∧
      (∀ r ∈ rs, ∀ u, (u ∈ r.posBody ∨ u ∈ r.negBody) → c u ≠ 0 →
        rs.foldl (fun c r ↦ applyRule r c) c r.head = targetColor L b r.head) := by
  induction rs with
  | nil =>
    intro c hc
    exact ⟨hc, fun _ _ ↦ rfl, fun _ hr ↦ False.elim (List.not_mem_nil hr)⟩
  | cons r rest ih =>
    intro c hc
    have hr_in : r ∈ L.rules := hrs r (List.mem_cons_self ..)
    have hP := applyPosBody_consistent_and_mono hpos hr_in r.posBody (fun _ h ↦ h) hc
    have hN := applyNegBody_consistent_and_mono hneg hr_in r.negBody (fun _ h ↦ h) hP.1
    have hc1_cons : ColorConsistent L b (applyRule r c) := hN.1
    have hc1_mono : ∀ v, c v ≠ 0 → applyRule r c v = c v := fun v hv ↦ by
      have h1 : applyPosBody r.head r.posBody c v = c v := hP.2.1 v hv
      have h1ne : applyPosBody r.head r.posBody c v ≠ 0 := by rw [h1]; exact hv
      exact (hN.2.1 v h1ne).trans h1
    have hrest := ih (fun r' hr' ↦ hrs r' (List.mem_cons_of_mem r hr')) hc1_cons
    refine ⟨hrest.1, fun v hv ↦ ?_, fun r' hr' u hu hcu ↦ ?_⟩
    · have hc1v : applyRule r c v ≠ 0 := by rw [hc1_mono v hv]; exact hv
      exact (hrest.2.1 v hc1v).trans (hc1_mono v hv)
    · rcases List.mem_cons.mp hr' with hr_eq | hmem
      · subst hr_eq
        have hhead : applyRule r' c r'.head = targetColor L b r'.head := by
          rcases hu with hup | hun
          · have h1 := hP.2.2 u hup hcu
            have hh_atom : r'.head ∈ L.toLogicProgram.atoms :=
              L.toLogicProgram.head_mem_atoms
                (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r', hr_in, rfl⟩))
            have h1ne : applyPosBody r'.head r'.posBody c r'.head ≠ 0 := by
              rw [h1]; exact targetColor_ne_zero hh_atom
            exact (hN.2.1 r'.head h1ne).trans h1
          · have h1ne : applyPosBody r'.head r'.posBody c u ≠ 0 := by
              rw [hP.2.1 u hcu]; exact hcu
            exact hN.2.2 u hun h1ne
        have hh_atom : r'.head ∈ L.toLogicProgram.atoms :=
          L.toLogicProgram.head_mem_atoms
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r', hr_in, rfl⟩))
        have hne : applyRule r' c r'.head ≠ 0 := by rw [hhead]; exact targetColor_ne_zero hh_atom
        exact (hrest.2.1 r'.head hne).trans hhead
      · have hc1u : applyRule r c u ≠ 0 := by rw [hc1_mono u hcu]; exact hcu
        exact hrest.2.2 r' hmem u hu hc1u

/-- Correctness of `parityColorList`: whenever `L.toLogicProgram` satisfies the hypotheses of
Theorem `theorem:one-scc-two-stable-models`, `evenModelOfList` and `oddModelOfList` of
`parityColorList L` are two distinct complementary stable models of `L.toLogicProgram`. -/
theorem parityColorList_correct (L : FlatLP)
    (hsc : L.toLogicProgram.depGraph.IsStronglyConnected)
    (harc : L.toLogicProgram.depGraph.HasArc)
    (hnoNeg : ¬L.toLogicProgram.depGraph.HasNegCycle)
    (hnoPosCyc : ¬L.toLogicProgram.depGraph.PosHasCycle)
    (hnf : L.toLogicProgram.NoFacts) :
    let P := L.toLogicProgram
    let A := evenModelOfList L.numAtoms (parityColorList L)
    let B := oddModelOfList L.numAtoms (parityColorList L)
    P.IsStableModel A ∧ P.IsStableModel B ∧ A ≠ B ∧ Disjoint A B ∧ A ∪ B = P.atoms := by
  intro P A B
  -- `L.rules` is nonempty because `dg(P)` has at least one arc.
  have hrules_ne : L.rules ≠ [] := by
    intro hnil
    obtain ⟨u0, v0, s0, hadj⟩ := SignedDigraph.hasArc_iff.mp harc
    cases s0 with
    | pos =>
      obtain ⟨r, hr, _, _⟩ := (P.depGraph_pos_adj u0 v0).mp hadj
      simp [P, FlatLP.toLogicProgram, hnil] at hr
    | neg =>
      obtain ⟨r, hr, _, _⟩ := (P.depGraph_neg_adj u0 v0).mp hadj
      simp [P, FlatLP.toLogicProgram, hnil] at hr
  cases hrules : L.rules with
  | nil => exact (hrules_ne hrules).elim
  | cons r0 rest =>
    have hseed_atom : r0.head ∈ P.atoms :=
      P.head_mem_atoms (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨r0, by rw [hrules]; exact List.mem_cons_self .., rfl⟩))
    let sAtom : P.Atom := ⟨r0.head, hseed_atom⟩
    -- Obtain a balance 2-coloring `b` with `b sAtom = true`.
    obtain ⟨b0, hpos0, hneg0⟩ := SignedDigraph.exists_balance_partition hsc hnoNeg
    let b : P.Atom → Bool := if b0 sAtom then b0 else fun v ↦ !b0 v
    have hb_seed : b sAtom = true := by
      dsimp only [b]
      cases h0 : b0 sAtom <;> simp [h0]
    have hpos : ∀ u v, P.depGraph.pos.Adj u v → b u = b v := by
      intro u v h
      dsimp only [b]
      cases b0 sAtom
      · exact congrArg (!·) (hpos0 u v h)
      · exact hpos0 u v h
    have hneg : ∀ u v, P.depGraph.neg.Adj u v → b u = !b v := by
      intro u v h
      dsimp only [b]
      cases b0 sAtom
      · simp [hneg0 u v h]
      · exact hneg0 u v h
    have hinit_cons : ColorConsistent L b (initColor L) := by
      intro v
      simp only [initColor, hrules]
      by_cases hv : v = r0.head
      · subst hv
        right
        dsimp only [P] at hseed_atom
        simp [targetColor, hseed_atom, hb_seed, sAtom]
      · left; simp [hv]
    have hiter_cons : ∀ k : ℕ, ColorConsistent L b ((applyRound L)^[k] (initColor L)) := by
      intro k
      induction k with
      | zero => exact hinit_cons
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (applyRules_consistent_and_mono hpos hneg L.rules (fun _ h ↦ h) ih).1
    -- Completeness by induction on `k`: every atom at distance `≤ k` from `sAtom` gets colored.
    have hiter_comp : ∀ (k : ℕ) (v : P.Atom) (w : P.depGraph.SignedWalk sAtom v),
        w.length ≤ k → ((applyRound L)^[k] (initColor L)) v.1 = targetColor L b v.1 := by
      intro k
      induction k with
      | zero =>
        intro v w hlen
        cases w with
        | nil =>
          dsimp only [P] at hseed_atom
          simp [initColor, hrules, sAtom, targetColor, hseed_atom, hb_seed]
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro v w hlen
        rw [Function.iterate_succ_apply']
        have hstep := applyRules_consistent_and_mono hpos hneg L.rules (fun _ h ↦ h) (hiter_cons k)
        by_cases hle : w.length ≤ k
        · have hv_eq := ih v w hle
          have hv_ne : ((applyRound L)^[k] (initColor L)) v.1 ≠ 0 := by
            rw [hv_eq]; exact targetColor_ne_zero v.2
          exact (hstep.2.1 v.1 hv_ne).trans hv_eq
        · have hw_pos : 0 < w.length := by omega
          obtain ⟨x, s, w', hadj, hw'len⟩ := signedWalk_split_last w hw_pos
          have hx_eq := ih x w' (by omega)
          have hx_ne : ((applyRound L)^[k] (initColor L)) x.1 ≠ 0 := by
            rw [hx_eq]; exact targetColor_ne_zero x.2
          have hex : ∃ r ∈ L.rules, r.head = v.1 ∧ (x.1 ∈ r.posBody ∨ x.1 ∈ r.negBody) := by
            cases s with
            | pos =>
              obtain ⟨r', hr', hrhead, hxmem⟩ := (P.depGraph_pos_adj x v).mp hadj
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr')
              exact ⟨r, hr, hrhead, Or.inl (List.mem_toFinset.mp hxmem)⟩
            | neg =>
              obtain ⟨r', hr', hrhead, hxmem⟩ := (P.depGraph_neg_adj x v).mp hadj
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr')
              exact ⟨r, hr, hrhead, Or.inr (List.mem_toFinset.mp hxmem)⟩
          obtain ⟨r, hr, hrhead, hmem⟩ := hex
          have := hstep.2.2 r hr x.1 hmem hx_ne
          rwa [hrhead] at this
    -- After `L.numAtoms` rounds, `parityColorTable L = targetColor L b`.
    have hfinal : parityColorTable L = targetColor L b := by
      funext v
      by_cases hv : v ∈ P.atoms
      · obtain ⟨w0⟩ := SignedDigraph.isStronglyConnected_iff.mp hsc sAtom ⟨v, hv⟩
        obtain ⟨q, hq_nd, _⟩ := SignedDigraph.SignedWalk.exists_simple_path w0
        have hq_len : q.length ≤ L.numAtoms := by
          have hcard : q.support.length ≤ Fintype.card (Fin L.numAtoms) := by
            have hmap_nd : (q.support.map Subtype.val).Nodup :=
              hq_nd.map Subtype.val_injective
            have hle := hmap_nd.length_le_card
            simpa using hle
          rw [Fintype.card_fin, q.length_support] at hcard
          omega
        exact hiter_comp L.numAtoms ⟨v, hv⟩ q hq_len
      · rcases hiter_cons L.numAtoms v with h0 | ht
        · dsimp only [P] at hv
          simpa [parityColorTable, targetColor, hv] using h0
        · exact ht
    have hget : ∀ v : Fin L.numAtoms,
        (parityColorList L).getD v.val 0 = targetColor L b v := by
      intro v
      rw [parityColorList, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [v.isLt])]
      simp [hfinal]
    have hA_eq : A = P.stateToInterp b := by
      ext v
      simp only [A, evenModelOfList, Finset.mem_filter, Finset.mem_univ, true_and, hget]
      by_cases hv : v ∈ P.atoms
      · rw [P.mem_stateToInterp_iff b ⟨v, hv⟩]
        dsimp only [P] at hv
        simp only [targetColor, hv, ↓reduceDIte]
        cases b ⟨v, hv⟩ <;> simp
      · dsimp only [P] at hv
        simp only [targetColor, hv, ↓reduceDIte, zero_ne_one, false_iff]
        exact fun h ↦ hv (P.stateToInterp_subset_atoms b h)
    have hB_eq : B = P.stateToInterp (fun v ↦ !b v) := by
      ext v
      simp only [B, oddModelOfList, Finset.mem_filter, Finset.mem_univ, true_and, hget]
      by_cases hv : v ∈ P.atoms
      · rw [P.mem_stateToInterp_iff (fun v ↦ !b v) ⟨v, hv⟩]
        dsimp only [P] at hv
        simp only [targetColor, hv, ↓reduceDIte]
        cases b ⟨v, hv⟩ <;> simp
      · dsimp only [P] at hv
        simp only [targetColor, hv, ↓reduceDIte, OfNat.zero_ne_ofNat, false_iff]
        exact fun h ↦ hv (P.stateToInterp_subset_atoms _ h)
    rw [hA_eq, hB_eq]
    exact P.complementary_stableModels_of_balance_coloring hsc harc hnoPosCyc hnf b hpos hneg

/-- **Theorem `theorem:one-scc-two-stable-models` (polynomial-time computability + correctness)**
(`arXiv:2407.09015`, Section 3.2):
There exists a function `alg : FlatLP → List ℕ` (witnessed by `parityColorList`) that is uniformly
computable in polynomial time on a standard Word RAM (`UniformComputableListInPolyTime`)
and that, for every `FlatLP` whose logic program `P = L.toLogicProgram` has strongly connected
`dg(P)` with at least one arc, no negative cycle, acyclic `dg⁺(P)`, and no facts, outputs the
color vector defining two distinct complementary stable models `A` and `B` of `P`. -/
theorem theorem_one_scc_two_stable_models_polytime :
    ∃ alg : FlatLP → List ℕ,
      UniformComputableListInPolyTime .standard alg (fun _ L ↦ encodeFlatLP L) FlatLP.size ∧
      ∀ L : FlatLP,
        L.toLogicProgram.depGraph.IsStronglyConnected →
        L.toLogicProgram.depGraph.HasArc →
        ¬L.toLogicProgram.depGraph.HasNegCycle →
        ¬L.toLogicProgram.depGraph.PosHasCycle →
        L.toLogicProgram.NoFacts →
        let A := evenModelOfList L.numAtoms (alg L)
        let B := oddModelOfList L.numAtoms (alg L)
        L.toLogicProgram.IsStableModel A ∧
        L.toLogicProgram.IsStableModel B ∧
        A ≠ B ∧
        Disjoint A B ∧
        A ∪ B = L.toLogicProgram.atoms :=
  ⟨parityColorList, uniformComputableListInPolyTime_parityColorList,
    fun L hsc harc hnoNeg hnoPosCyc hnf ↦
      parityColorList_correct L hsc harc hnoNeg hnoPosCyc hnf⟩

end Papers.arxiv_2407_09015
