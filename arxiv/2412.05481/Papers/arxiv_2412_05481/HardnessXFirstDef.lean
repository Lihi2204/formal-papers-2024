module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.DNF.ModelCount
public import Papers.arxiv_2412_05481.BasicOps
public import Papers.arxiv_2412_05481.BoolCircuitDAG

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Restricted `X`-First 2AMC Instances and Uniform Term-Block Gadgets (Theorem 6 Support)

This module defines the restricted 2AMC problem carrier `ValidTwoAMCXFirstInstance` (valid
reachable, smooth, decomposable, univariate, deterministic, node-deterministic, `X`-first
univariate Boolean circuits) and the uniform-stride DNF term-block gadget `termBlock` used by
`HardnessXFirst` to prove **Theorem 6 (`thm:2amc-hard-xfirst`, `main.tex:689-691, 1209-1226`)**.

## Main definitions

* `TwoAMCXFirstInstance`, `TwoAMCXFirstInstance.Valid`, `ValidTwoAMCXFirstInstance`,
  `encTwoAMCXFirstInstance`, `encValidTwoAMCXFirstInstance`: binary-encoded restricted 2AMC
  instances.
* `xFirstDivMap`, `ValidTwoAMCXFirstInstance.eval`: exact 2AMC evaluation via `twoAMCValue`.
* `yTargetBit`, `termBlockStride`, `xFactorBlock`, `termBlock`: uniform-stride circuit block for
  a single DNF term.

## Main results

* `termBlock_length`, `termBlock_wf_at`, `termBlock_scope_and_eval`, `termBlockScope_last`,
  `termBlockEval_last_iff`, `termBlock_reachable`, `termBlock_node_props`: block-level semantic
  and structural invariants for `termBlock`.
-/

public section

namespace Papers.arxiv_2412_05481

open Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Restricted 2AMC Problem Carrier for `X`-First Circuits -/

/-- Concrete 2AMC instance over a univariate Boolean circuit DAG with variable partition
`X = {0, ..., numX - 1}` and `Y = {numX, ..., numX + numY - 1}`, `X`-literal weights in `ℕ`
(outer counting/probability semiring), and `Y`-literal weights in `ℕ × ℕ` (inner product semiring),
using the fixed constant-time mapping `τ(a, b) = a / b` (`0 / 0 = 0`). -/
@[ext]
structure TwoAMCXFirstInstance : Type where
  /-- Number of outer (`X`) Boolean variables. -/
  numX : ℕ
  /-- Number of inner (`Y`) Boolean variables. -/
  numY : ℕ
  /-- Topologically ordered univariate Boolean circuit gates. -/
  gates : List BoolGate
  /-- Literal weights `(ωX(X_j, false), ωX(X_j, true))` for `0 ≤ j < numX`. -/
  weightsX : List (ℕ × ℕ)
  /-- Literal weights `(ωY(Y_r, false), ωY(Y_r, true))` for `0 ≤ r < numY`. -/
  weightsY : List ((ℕ × ℕ) × (ℕ × ℕ))
  deriving DecidableEq, Repr

/-- Outer variable set `X = {0, ..., numX - 1}` of a `TwoAMCXFirstInstance`. -/
@[expose] def TwoAMCXFirstInstance.xVars (inst : TwoAMCXFirstInstance) :
    Finset (Fin (inst.numX + inst.numY)) :=
  Finset.univ.filter fun v ↦ v.1 < inst.numX

/-- Inner variable set `Y = {numX, ..., numX + numY - 1}` of a `TwoAMCXFirstInstance`. -/
@[expose] def TwoAMCXFirstInstance.yVars (inst : TwoAMCXFirstInstance) :
    Finset (Fin (inst.numX + inst.numY)) :=
  Finset.univ.filter fun v ↦ inst.numX ≤ v.1

/-- Membership characterization for `TwoAMCXFirstInstance.xVars`. -/
theorem TwoAMCXFirstInstance.mem_xVars_iff (inst : TwoAMCXFirstInstance)
    (v : Fin (inst.numX + inst.numY)) : v ∈ inst.xVars ↔ v.1 < inst.numX := by
  simp [xVars]

/-- Membership characterization for `TwoAMCXFirstInstance.yVars`. -/
theorem TwoAMCXFirstInstance.mem_yVars_iff (inst : TwoAMCXFirstInstance)
    (v : Fin (inst.numX + inst.numY)) : v ∈ inst.yVars ↔ inst.numX ≤ v.1 := by
  simp [yVars]

/-- `X` and `Y` are disjoint in every `TwoAMCXFirstInstance`. -/
theorem TwoAMCXFirstInstance.disjoint_xVars_yVars (inst : TwoAMCXFirstInstance) :
    Disjoint inst.xVars inst.yVars := by
  rw [Finset.disjoint_left]
  intro v hx hy
  simp only [xVars, yVars, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  omega

/-- `X ∪ Y = univ` in every `TwoAMCXFirstInstance`. -/
theorem TwoAMCXFirstInstance.xVars_union_yVars (inst : TwoAMCXFirstInstance) :
    inst.xVars ∪ inst.yVars = Finset.univ := by
  ext v
  simp only [xVars, yVars, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

/-- Structural validity predicate for Theorem 6: the concrete circuit DAG is well-formed and its
semantic `AlgCircuit` is reachable, smooth, decomposable, univariate, deterministic,
node-deterministic, and `X`-first over `(xVars, yVars)`. -/
structure TwoAMCXFirstInstance.Valid (inst : TwoAMCXFirstInstance) : Prop where
  /-- Well-formed topological circuit DAG. -/
  wf : BoolCircuitDAG.IsWellFormed (inst.numX + inst.numY) inst.gates
  /-- One weight pair per `X`-variable. -/
  weightsX_len : inst.weightsX.length = inst.numX
  /-- One weight pair per `Y`-variable. -/
  weightsY_len : inst.weightsY.length = inst.numY
  /-- Every node is reachable from the root. -/
  reachable : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsReachable
  /-- The circuit is smooth. -/
  smooth : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsSmooth
  /-- The circuit is decomposable. -/
  decomposable : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsDecomposable
  /-- The circuit is univariate. -/
  univariate : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsUnivariate
  /-- The circuit is deterministic. -/
  deterministic : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsDeterministic
  /-- The circuit is node-deterministic. -/
  nodeDeterministic : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsNodeDeterministic
  /-- The circuit is `X`-first with respect to `(xVars, yVars)`. -/
  xFirst : (BoolCircuitDAG.toAlgCircuit _ _ wf).IsXFirst inst.xVars inst.yVars
  /-- The circuit spans all `numX + numY` variables. -/
  vars_eq : (BoolCircuitDAG.toAlgCircuit _ _ wf).vars = Finset.univ

/-- Restricted instance type containing ONLY valid reachable, smooth, decomposable, univariate,
deterministic, node-deterministic, `X`-first 2AMC instances. -/
abbrev ValidTwoAMCXFirstInstance : Type :=
  { inst : TwoAMCXFirstInstance // inst.Valid }

/-- Tuple representation of `TwoAMCXFirstInstance` for standard binary encoding. -/
@[expose] def TwoAMCXFirstInstance.toTuple (inst : TwoAMCXFirstInstance) :
    (ℕ × ℕ) × (List BoolGate × (List (ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)))) :=
  ((inst.numX, inst.numY), (inst.gates, (inst.weightsX, inst.weightsY)))

/-- Tuple representation of a `TwoAMCXFirstInstance.mk` constructor. -/
theorem TwoAMCXFirstInstance.toTuple_mk (numX numY : ℕ) (gates : List BoolGate)
    (weightsX : List (ℕ × ℕ)) (weightsY : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    (TwoAMCXFirstInstance.mk numX numY gates weightsX weightsY).toTuple =
      ((numX, numY), (gates, (weightsX, weightsY))) := rfl

/-- Standard binary encoding of `TwoAMCXFirstInstance`. -/
@[expose] def encTwoAMCXFirstInstance : TwoAMCXFirstInstance ↪ List Bool :=
  let encT := encPair (encPair encNat encNat)
    (encPair (encList encBoolGate)
      (encPair (encList (encPair encNat encNat))
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))))
  ⟨fun inst ↦ encT inst.toTuple, fun a b h ↦ by
    have h' := encT.injective h
    cases a; cases b
    simp only [TwoAMCXFirstInstance.toTuple, Prod.mk.injEq] at h'
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ := h'
    rfl⟩

/-- Standard binary encoding of `ValidTwoAMCXFirstInstance`. -/
@[expose] def encValidTwoAMCXFirstInstance : ValidTwoAMCXFirstInstance ↪ List Bool :=
  ⟨fun inst ↦ encTwoAMCXFirstInstance inst.1,
    fun _ _ h ↦ Subtype.ext (encTwoAMCXFirstInstance.injective h)⟩

/-- Fixed constant-time elementwise mapping `τ(a, b) = a / b` (`0 / 0 = 0`) from `ℕ × ℕ` to `ℕ`. -/
@[expose] def xFirstDivMap (p : ℕ × ℕ) : ℕ := p.1 / p.2

/-- `xFirstDivMap` vanishes whenever the numerator is zero. -/
theorem xFirstDivMap_of_fst_eq_zero {p : ℕ × ℕ} (h : p.1 = 0) : xFirstDivMap p = 0 := by
  unfold xFirstDivMap; rw [h, Nat.zero_div]

/-- `xFirstDivMap (k, k) = 1` for every positive `k`. -/
theorem xFirstDivMap_self {k : ℕ} (hk : 0 < k) : xFirstDivMap (k, k) = 1 := by
  unfold xFirstDivMap; exact Nat.div_self hk

/-- Exact `X`-literal weight function read from a `TwoAMCXFirstInstance`. -/
@[expose] def TwoAMCXFirstInstance.omegaX (inst : TwoAMCXFirstInstance)
    (i : Fin (inst.numX + inst.numY)) (b : Bool) : ℕ :=
  let p := inst.weightsX.getD i.1 (1, 1)
  if b then p.2 else p.1

/-- `omegaX` at an in-bounds `X`-variable index reads from `weightsX[i]`. -/
theorem TwoAMCXFirstInstance.omegaX_of_lt (inst : TwoAMCXFirstInstance)
    {i : Fin (inst.numX + inst.numY)} (hi : i.1 < inst.weightsX.length) (b : Bool) :
    inst.omegaX i b = if b then inst.weightsX[i.1].2 else inst.weightsX[i.1].1 := by
  unfold omegaX; rw [List.getD_eq_getElem _ _ hi]

/-- Exact `Y`-literal weight function read from a `TwoAMCXFirstInstance`. -/
@[expose] def TwoAMCXFirstInstance.omegaY (inst : TwoAMCXFirstInstance)
    (i : Fin (inst.numX + inst.numY)) (b : Bool) : ℕ × ℕ :=
  let p := inst.weightsY.getD (i.1 - inst.numX) ((1, 1), (1, 1))
  if b then p.2 else p.1

/-- `omegaY` at an in-bounds `Y`-variable index reads from `weightsY[i - numX]`. -/
theorem TwoAMCXFirstInstance.omegaY_of_lt (inst : TwoAMCXFirstInstance)
    {i : Fin (inst.numX + inst.numY)} (hi : i.1 - inst.numX < inst.weightsY.length) (b : Bool) :
    inst.omegaY i b =
      if b then inst.weightsY[i.1 - inst.numX].2 else inst.weightsY[i.1 - inst.numX].1 := by
  unfold omegaY; rw [List.getD_eq_getElem _ _ hi]

/-- Exact 2AMC value of a valid `X`-first circuit instance, defined directly via `twoAMCValue` on
its semantic `AlgCircuit` with outer semiring `ℕ`, inner semiring `ℕ × ℕ`, and fixed mapping
`xFirstDivMap`. -/
@[expose] noncomputable def ValidTwoAMCXFirstInstance.eval (inst : ValidTwoAMCXFirstInstance) : ℕ :=
  let C := BoolCircuitDAG.toAlgCircuit (inst.1.numX + inst.1.numY) inst.1.gates inst.2.wf
  twoAMCValue inst.1.xVars inst.1.yVars C.evalRoot inst.1.omegaY inst.1.omegaX xFirstDivMap
    (fun _ ↦ false)

/-- Explicit sum expansion of `ValidTwoAMCXFirstInstance.eval`. -/
theorem ValidTwoAMCXFirstInstance.eval_eq_sum (inst : ValidTwoAMCXFirstInstance) :
    inst.eval =
      let C := BoolCircuitDAG.toAlgCircuit (inst.1.numX + inst.1.numY) inst.1.gates inst.2.wf
      ∑ wX : Assign (fun _ : Fin (inst.1.numX + inst.1.numY) ↦ Bool) inst.1.xVars,
        xFirstDivMap (∑ wY : Assign (fun _ : Fin (inst.1.numX + inst.1.numY) ↦ Bool) inst.1.yVars,
          supportMap (S := BoolSemiring) (S' := ℕ × ℕ)
            (C.evalRoot (override (override (fun _ ↦ false) wX) wY)) *
            ∏ j ∈ inst.1.yVars, inst.1.omegaY j (override (override (fun _ ↦ false) wX) wY j)) *
        ∏ i ∈ inst.1.xVars, inst.1.omegaX i (override (fun _ ↦ false) wX i) := by
  unfold eval; exact twoAMCValue_eq_sum ..

/-! ### 2. Uniform-Stride Term-Block Gadget -/

/-- Target Boolean bit for inner variable `Y_r` (`0 ≤ r ≤ l`) in term `i`: bit `r` of `i` for
`r < l`, and `lastYBit` for `r = l`. -/
@[expose] def yTargetBit (l i : ℕ) (lastYBit : Bool) (r : ℕ) : Bool :=
  if r < l then i.testBit r else lastYBit

/-- For `r < l`, `yTargetBit` returns bit `r` of `i`. -/
theorem yTargetBit_of_lt {l i r : ℕ} {lastYBit : Bool} (hr : r < l) :
    yTargetBit l i lastYBit r = i.testBit r := by
  unfold yTargetBit; rw [ite_eq_left hr]

/-- For `l ≤ r`, `yTargetBit` returns `lastYBit`. -/
theorem yTargetBit_of_le {l i r : ℕ} {lastYBit : Bool} (hr : l ≤ r) :
    yTargetBit l i lastYBit r = lastYBit := by
  unfold yTargetBit; rw [ite_eq_right (Nat.not_lt.mpr hr)]

/-- Number of gates emitted per term block for `n` outer variables and `l` index bits. -/
@[expose] def termBlockStride (n l : ℕ) : ℕ := 2 * l + 1 + 4 * n

/-- `termBlockStride` is always strictly positive. -/
theorem termBlockStride_pos (n l : ℕ) : 0 < termBlockStride n l := by
  unfold termBlockStride; omega

/-- Closed-form arithmetic formula for `termBlockStride`. -/
theorem termBlockStride_eq (n l : ℕ) : termBlockStride n l = 2 * l + 1 + 4 * n := rfl

/-- 4-gate gadget multiplying the running term prefix by the `j`-th `X`-variable factor
(positive literal, negative literal, or smoothed tautology `¬X_j ∨ X_j`). -/
@[expose] def xFactorBlock (vs : List ℕ) (l : ℕ) (t : Term ℕ) (base j : ℕ) : List BoolGate :=
  let v := vs.getD j 0
  let gbase := base + 2 * l + 1 + 4 * j
  let prev := if j = 0 then base + 2 * l else gbase - 1
  let isPos := t.any fun lit ↦ lit.1 == v && lit.2
  let isNeg := t.any fun lit ↦ lit.1 == v && !lit.2
  let factor : List BoolGate :=
    if isPos then [.lit j true, .sum [gbase], .sum [gbase + 1]]
    else if isNeg then [.lit j false, .sum [gbase], .sum [gbase + 1]]
    else [.lit j false, .lit j true, .sum [gbase, gbase + 1]]
  factor ++ [.prod prev (gbase + 2)]

/-- Append decomposition of `xFactorBlock` into its 3-gate literal factor and trailing product. -/
theorem xFactorBlock_eq_append (vs : List ℕ) (l : ℕ) (t : Term ℕ) (base j : ℕ) :
    xFactorBlock vs l t base j =
      (let v := vs.getD j 0
       let gbase := base + 2 * l + 1 + 4 * j
       let prev := if j = 0 then base + 2 * l else gbase - 1
       let isPos := t.any fun lit ↦ lit.1 == v && lit.2
       let isNeg := t.any fun lit ↦ lit.1 == v && !lit.2
       (if isPos then [.lit j true, .sum [gbase], .sum [gbase + 1]]
        else if isNeg then [.lit j false, .sum [gbase], .sum [gbase + 1]]
        else [.lit j false, .lit j true, .sum [gbase, gbase + 1]]) ++
         [.prod prev (gbase + 2)]) := rfl

/-- Uniform-stride gate block for a single consistent DNF term `t` (with index `i` and final
`Y_l`-bit `lastYBit`), placed at base gate index `base`. -/
@[expose] def termBlock (vs : List ℕ) (l : ℕ) (t : Term ℕ) (i : ℕ) (lastYBit : Bool) (base : ℕ) :
    List BoolGate :=
  let n := vs.length
  let yHead : List BoolGate := [.lit n (yTargetBit l i lastYBit 0)]
  let yTail : List BoolGate := (List.range l).flatMap fun r ↦
    [.lit (n + r + 1) (yTargetBit l i lastYBit (r + 1)),
     .prod (base + 2 * r) (base + 2 * r + 1)]
  let xGates : List BoolGate := (List.range n).flatMap (xFactorBlock vs l t base)
  yHead ++ yTail ++ xGates

/-- Append decomposition of `termBlock` into its `Y`-head, `Y`-tail, and `X`-factor gates. -/
theorem termBlock_eq_append (vs : List ℕ) (l : ℕ) (t : Term ℕ) (i : ℕ) (lastYBit : Bool)
    (base : ℕ) :
    termBlock vs l t i lastYBit base =
      [.lit vs.length (yTargetBit l i lastYBit 0)] ++
      ((List.range l).flatMap fun r ↦
        [.lit (vs.length + r + 1) (yTargetBit l i lastYBit (r + 1)),
         .prod (base + 2 * r) (base + 2 * r + 1)]) ++
      (List.range vs.length).flatMap (xFactorBlock vs l t base) := rfl

/-- Length of `xFactorBlock` is always `4`. -/
theorem xFactorBlock_length (vs : List ℕ) (l : ℕ) (t : Term ℕ) (base j : ℕ) :
    (xFactorBlock vs l t base j).length = 4 := by
  unfold xFactorBlock; dsimp only; split_ifs <;> rfl

/-- Gate `0` of `xFactorBlock`. -/
theorem xFactorBlock_getElem_0 (vs : List ℕ) (l : ℕ) (t : Term ℕ) (base j : ℕ) :
    (xFactorBlock vs l t base j)[0]'(by rw [xFactorBlock_length]; omega) =
      .lit j (if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then true else false) := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem]
  unfold xFactorBlock; dsimp only; split_ifs <;> rfl

/-- Gate `1` of `xFactorBlock`. -/
theorem xFactorBlock_getElem_1 (vs : List ℕ) (l : ℕ) (t : Term ℕ) (base j : ℕ) :
    (xFactorBlock vs l t base j)[1]'(by rw [xFactorBlock_length]; omega) =
      if (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true ∨
          (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
      then .sum [base + 2 * l + 1 + 4 * j]
      else .lit j true := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem]
  unfold xFactorBlock; dsimp only
  by_cases hp : (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true
  · simp only [hp, true_or, ↓reduceIte]; rfl
  · by_cases hn : (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
    · simp only [hp, hn, or_true, ↓reduceIte]; rfl
    · simp only [hp, hn, or_self]; rfl

/-- Gate `2` of `xFactorBlock`. -/
theorem xFactorBlock_getElem_2 (vs : List ℕ) (l : ℕ) (t : Term ℕ) (base j : ℕ) :
    (xFactorBlock vs l t base j)[2]'(by rw [xFactorBlock_length]; omega) =
      if (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true ∨
          (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
      then .sum [base + 2 * l + 1 + 4 * j + 1]
      else .sum [base + 2 * l + 1 + 4 * j, base + 2 * l + 1 + 4 * j + 1] := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem]
  unfold xFactorBlock; dsimp only
  by_cases hp : (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true
  · simp only [hp, true_or, ↓reduceIte]; rfl
  · by_cases hn : (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
    · simp only [hp, hn, or_true, ↓reduceIte]; rfl
    · simp only [hp, hn, or_self]; rfl

/-- Gate `3` of `xFactorBlock`. -/
theorem xFactorBlock_getElem_3 (vs : List ℕ) (l : ℕ) (t : Term ℕ) (base j : ℕ) :
    (xFactorBlock vs l t base j)[3]'(by rw [xFactorBlock_length]; omega) =
      .prod (if j = 0 then base + 2 * l else base + 2 * l + 1 + 4 * j - 1)
        (base + 2 * l + 1 + 4 * j + 2) := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem]
  unfold xFactorBlock; dsimp only; split_ifs <;> rfl

/-- Length of `termBlock` is `termBlockStride vs.length l`. -/
theorem termBlock_length (vs : List ℕ) (l : ℕ) (t : Term ℕ) (i : ℕ) (lastYBit : Bool)
    (base : ℕ) :
    (termBlock vs l t i lastYBit base).length = termBlockStride vs.length l := by
  unfold termBlock termBlockStride
  rw [List.length_append, List.length_append, List.length_singleton]
  have hy : ((List.range l).flatMap fun r ↦
      ([.lit (vs.length + r + 1) (yTargetBit l i lastYBit (r + 1)),
        .prod (base + 2 * r) (base + 2 * r + 1)] : List BoolGate)).length = l * 2 := by
    rw [length_flatMap_const _ _ 2 (fun _ _ ↦ rfl), List.length_range]
  have hx : ((List.range vs.length).flatMap (xFactorBlock vs l t base)).length =
      vs.length * 4 := by
    rw [length_flatMap_const _ _ 4 (fun j _ ↦ xFactorBlock_length vs l t base j), List.length_range]
  rw [hy, hx]; omega

/-- Indexing gate `0` of `termBlock`. -/
theorem termBlock_getElem_zero (vs : List ℕ) (l : ℕ) (t : Term ℕ) (i : ℕ)
    (lastYBit : Bool) (base : ℕ) :
    (termBlock vs l t i lastYBit base)[0]'(by
      rw [termBlock_length]; unfold termBlockStride; omega) =
      .lit vs.length (yTargetBit l i lastYBit 0) := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem]
  unfold termBlock; dsimp only
  rw [List.getElem?_append_left (by simp), List.getElem?_append_left (by simp)]
  rfl

/-- Indexing `Y`-literal gate `2 * r + 1` (`r < l`) of `termBlock`. -/
theorem termBlock_getElem_yLit (vs : List ℕ) (l : ℕ) (t : Term ℕ) (i : ℕ)
    (lastYBit : Bool) (base r : ℕ) (hr : r < l) :
    (termBlock vs l t i lastYBit base)[2 * r + 1]'(by
      rw [termBlock_length]; unfold termBlockStride; omega) =
      .lit (vs.length + r + 1) (yTargetBit l i lastYBit (r + 1)) := by
  have hyl : ((List.range l).flatMap fun r ↦
      ([BoolGate.lit (vs.length + r + 1) (yTargetBit l i lastYBit (r + 1)),
        BoolGate.prod (base + 2 * r) (base + 2 * r + 1)])).length = 2 * l := by
    rw [length_flatMap_const _ _ 2 (fun _ _ ↦ rfl), List.length_range]; ring
  rw [← Option.some_inj, ← List.getElem?_eq_getElem]
  unfold termBlock; dsimp only
  rw [List.getElem?_append_left (by rw [List.length_append, List.length_singleton, hyl]; omega),
    List.getElem?_append_right (by simp)]
  have hsub : 2 * r + 1 - 1 = 2 * r := by omega
  simp only [List.length_singleton, hsub]
  rw [List.getElem?_eq_getElem (by rw [hyl]; omega),
    getElem_flatMap_const _ _ 2 (by omega) (fun _ _ ↦ rfl)]
  simp only [show 2 * r / 2 = r by omega, show 2 * r % 2 = 0 by omega,
    List.getElem_range, List.getElem_cons_zero]

/-- Indexing `Y`-product gate `2 * r + 2` (`r < l`) of `termBlock`. -/
theorem termBlock_getElem_yProd (vs : List ℕ) (l : ℕ) (t : Term ℕ) (i : ℕ)
    (lastYBit : Bool) (base r : ℕ) (hr : r < l) :
    (termBlock vs l t i lastYBit base)[2 * r + 2]'(by
      rw [termBlock_length]; unfold termBlockStride; omega) =
      .prod (base + 2 * r) (base + 2 * r + 1) := by
  have hyl : ((List.range l).flatMap fun r ↦
      ([BoolGate.lit (vs.length + r + 1) (yTargetBit l i lastYBit (r + 1)),
        BoolGate.prod (base + 2 * r) (base + 2 * r + 1)])).length = 2 * l := by
    rw [length_flatMap_const _ _ 2 (fun _ _ ↦ rfl), List.length_range]; ring
  rw [← Option.some_inj, ← List.getElem?_eq_getElem]
  unfold termBlock; dsimp only
  rw [List.getElem?_append_left (by rw [List.length_append, List.length_singleton, hyl]; omega),
    List.getElem?_append_right (by simp)]
  have hsub : 2 * r + 2 - 1 = 2 * r + 1 := by omega
  simp only [List.length_singleton, hsub]
  rw [List.getElem?_eq_getElem (by rw [hyl]; omega),
    getElem_flatMap_const _ _ 2 (by omega) (fun _ _ ↦ rfl)]
  simp only [show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega,
    List.getElem_range, List.getElem_cons_succ, List.getElem_cons_zero]

/-- Indexing `X`-gadget gate `2 * l + 1 + 4 * j + rem` (`j < vs.length`, `rem < 4`) of
`termBlock`. -/
theorem termBlock_getElem_x (vs : List ℕ) (l : ℕ) (t : Term ℕ) (i : ℕ)
    (lastYBit : Bool) (base j rem : ℕ) (hj : j < vs.length) (hrem : rem < 4) :
    (termBlock vs l t i lastYBit base)[2 * l + 1 + 4 * j + rem]'(by
      rw [termBlock_length]; unfold termBlockStride; omega) =
      (xFactorBlock vs l t base j)[rem]'(by rw [xFactorBlock_length]; exact hrem) := by
  have hyl : ((List.range l).flatMap fun r ↦
      ([BoolGate.lit (vs.length + r + 1) (yTargetBit l i lastYBit (r + 1)),
        BoolGate.prod (base + 2 * r) (base + 2 * r + 1)])).length = 2 * l := by
    rw [length_flatMap_const _ _ 2 (fun _ _ ↦ rfl), List.length_range]; ring
  have hxl : ((List.range vs.length).flatMap (xFactorBlock vs l t base)).length =
      vs.length * 4 := by
    rw [length_flatMap_const _ _ 4 (fun k _ ↦ xFactorBlock_length vs l t base k), List.length_range]
  rw [← Option.some_inj, ← List.getElem?_eq_getElem]
  unfold termBlock; dsimp only
  rw [List.getElem?_append_right (by rw [List.length_append, List.length_singleton, hyl]; omega)]
  have hsub : 2 * l + 1 + 4 * j + rem -
      (([BoolGate.lit vs.length (yTargetBit l i lastYBit 0)]) ++
        (List.range l).flatMap fun r ↦
          [BoolGate.lit (vs.length + r + 1) (yTargetBit l i lastYBit (r + 1)),
           BoolGate.prod (base + 2 * r) (base + 2 * r + 1)]).length = 4 * j + rem := by
    rw [List.length_append, List.length_singleton, hyl]; omega
  simp only [hsub]
  rw [List.getElem?_eq_getElem (by rw [hxl]; omega),
    getElem_flatMap_const _ _ 4 (by omega) (fun k _ ↦ xFactorBlock_length vs l t base k)]
  simp only [show (4 * j + rem) / 4 = j by omega, show (4 * j + rem) % 4 = rem by omega,
    List.getElem_range]

/-! ### 3. Block-Level Scope, Evaluation, Reachability & Structural Invariants -/

/-- Exact scope of a node inside a `termBlock` at local offset `k < termBlockStride n l`. -/
def termBlockScope (n l k : ℕ) : Finset (Fin (n + (l + 1))) :=
  if k ≤ 2 * l then
    if k % 2 = 1 then
      Finset.univ.filter fun v ↦ v.1 = n + (k - 1) / 2 + 1
    else
      Finset.univ.filter fun v ↦ n ≤ v.1 ∧ v.1 ≤ n + k / 2
  else
    let q := (k - (2 * l + 1)) / 4
    let rem := (k - (2 * l + 1)) % 4
    if rem < 3 then
      Finset.univ.filter fun v ↦ v.1 = q
    else
      Finset.univ.filter fun v ↦ n ≤ v.1 ∨ v.1 ≤ q

/-- Expected Boolean evaluation of a node at local offset `k` inside a `termBlock`. -/
def termBlockEval (vs : List ℕ) (l : ℕ) (t : Term ℕ) (i : ℕ) (lastYBit : Bool)
    (k : ℕ) (x : Fin (vs.length + (l + 1)) → Bool) : BoolSemiring :=
  let n := vs.length
  let yBitOk (r : ℕ) : Prop :=
    ∀ (hr : n + r < n + (l + 1)), x ⟨n + r, hr⟩ = yTargetBit l i lastYBit r
  let xLitOk (j : ℕ) : Prop :=
    let v := vs.getD j 0
    let isPos := t.any fun lit ↦ lit.1 == v && lit.2
    let isNeg := t.any fun lit ↦ lit.1 == v && !lit.2
    ∀ (hj : j < n + (l + 1)),
      if isPos then x ⟨j, hj⟩ = true
      else if isNeg then x ⟨j, hj⟩ = false
      else True
  if k ≤ 2 * l then
    if k % 2 = 1 then
      if yBitOk ((k - 1) / 2 + 1) then 1 else 0
    else
      if ∀ s ≤ k / 2, yBitOk s then 1 else 0
  else
    let q := (k - (2 * l + 1)) / 4
    let rem := (k - (2 * l + 1)) % 4
    let v := vs.getD q 0
    let isPos := t.any fun lit ↦ lit.1 == v && lit.2
    let isNeg := t.any fun lit ↦ lit.1 == v && !lit.2
    if rem = 0 then
      if ∀ hq : q < n + (l + 1), x ⟨q, hq⟩ = (if isPos then true else false) then 1 else 0
    else if rem = 1 then
      if ∀ hq : q < n + (l + 1), x ⟨q, hq⟩ = (if isPos then true else if isNeg then false else true)
      then 1 else 0
    else if rem = 2 then
      if xLitOk q then 1 else 0
    else
      if (∀ s ≤ l, yBitOk s) ∧ (∀ j ≤ q, xLitOk j) then 1 else 0

private theorem termBlockScope_even {n l r : ℕ} (hr : r ≤ l) :
    termBlockScope n l (2 * r) = Finset.univ.filter fun v ↦ n ≤ v.1 ∧ v.1 ≤ n + r := by
  unfold termBlockScope
  simp only [show 2 * r ≤ 2 * l by omega, show ¬(2 * r % 2 = 1) by omega,
    show 2 * r / 2 = r by omega, ↓reduceIte]

private theorem termBlockScope_odd {n l r : ℕ} (hr : r < l) :
    termBlockScope n l (2 * r + 1) = Finset.univ.filter fun v ↦ v.1 = n + r + 1 := by
  unfold termBlockScope
  simp only [show 2 * r + 1 ≤ 2 * l by omega, show (2 * r + 1) % 2 = 1 by omega,
    show (2 * r + 1 - 1) / 2 = r by omega, ↓reduceIte]

private theorem termBlockScope_x_lt3 {n l j rem : ℕ} (hrem : rem < 3) :
    termBlockScope n l (2 * l + 1 + 4 * j + rem) = Finset.univ.filter fun v ↦ v.1 = j := by
  unfold termBlockScope
  simp only [show ¬(2 * l + 1 + 4 * j + rem ≤ 2 * l) by omega,
    show (2 * l + 1 + 4 * j + rem - (2 * l + 1)) % 4 = rem by omega,
    show (2 * l + 1 + 4 * j + rem - (2 * l + 1)) / 4 = j by omega, hrem, ↓reduceIte]

private theorem termBlockScope_x0 {n l j : ℕ} :
    termBlockScope n l (2 * l + 1 + 4 * j) = Finset.univ.filter fun v ↦ v.1 = j := by
  simpa only [Nat.add_zero] using termBlockScope_x_lt3 (n := n) (l := l) (j := j) (rem := 0)
    (by omega)

private theorem termBlockScope_x_three {n l j : ℕ} :
    termBlockScope n l (2 * l + 1 + 4 * j + 3) =
      Finset.univ.filter fun v ↦ n ≤ v.1 ∨ v.1 ≤ j := by
  unfold termBlockScope
  simp only [show ¬(2 * l + 1 + 4 * j + 3 ≤ 2 * l) by omega,
    show (2 * l + 1 + 4 * j + 3 - (2 * l + 1)) % 4 = 3 by omega,
    show (2 * l + 1 + 4 * j + 3 - (2 * l + 1)) / 4 = j by omega,
    show ¬((3 : ℕ) < 3) by omega, ↓reduceIte]

private theorem termBlockEval_even {vs : List ℕ} {l : ℕ} {t : Term ℕ} {i : ℕ} {lastYBit : Bool}
    {r : ℕ} (hr : r ≤ l) (x : Fin (vs.length + (l + 1)) → Bool) :
    termBlockEval vs l t i lastYBit (2 * r) x =
      if ∀ s ≤ r, ∀ hs : vs.length + s < vs.length + (l + 1),
          x ⟨vs.length + s, hs⟩ = yTargetBit l i lastYBit s
      then 1 else 0 := by
  unfold termBlockEval
  simp only [show 2 * r ≤ 2 * l by omega, show ¬(2 * r % 2 = 1) by omega,
    show 2 * r / 2 = r by omega, ↓reduceIte]

private theorem termBlockEval_odd {vs : List ℕ} {l : ℕ} {t : Term ℕ} {i : ℕ} {lastYBit : Bool}
    {r : ℕ} (hr : r < l) (x : Fin (vs.length + (l + 1)) → Bool) :
    termBlockEval vs l t i lastYBit (2 * r + 1) x =
      if ∀ hs : vs.length + (r + 1) < vs.length + (l + 1),
          x ⟨vs.length + (r + 1), hs⟩ = yTargetBit l i lastYBit (r + 1)
      then 1 else 0 := by
  unfold termBlockEval
  simp only [show 2 * r + 1 ≤ 2 * l by omega, show (2 * r + 1) % 2 = 1 by omega,
    show (2 * r + 1 - 1) / 2 = r by omega, ↓reduceIte]

private theorem termBlockEval_x0 {vs : List ℕ} {l : ℕ} {t : Term ℕ} {i : ℕ} {lastYBit : Bool}
    (j : ℕ) (x : Fin (vs.length + (l + 1)) → Bool) :
    termBlockEval vs l t i lastYBit (2 * l + 1 + 4 * j) x =
      if ∀ hj : j < vs.length + (l + 1),
          x ⟨j, hj⟩ = (if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then true else false)
      then 1 else 0 := by
  unfold termBlockEval
  simp only [show ¬(2 * l + 1 + 4 * j ≤ 2 * l) by omega,
    show (2 * l + 1 + 4 * j - (2 * l + 1)) % 4 = 0 by omega,
    show (2 * l + 1 + 4 * j - (2 * l + 1)) / 4 = j by omega, ↓reduceIte]

private theorem termBlockEval_x1 {vs : List ℕ} {l : ℕ} {t : Term ℕ} {i : ℕ} {lastYBit : Bool}
    (j : ℕ) (x : Fin (vs.length + (l + 1)) → Bool) :
    termBlockEval vs l t i lastYBit (2 * l + 1 + 4 * j + 1) x =
      if ∀ hj : j < vs.length + (l + 1),
          x ⟨j, hj⟩ = (if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then true
            else if t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2 then false else true)
      then 1 else 0 := by
  unfold termBlockEval
  simp only [show ¬(2 * l + 1 + 4 * j + 1 ≤ 2 * l) by omega,
    show (2 * l + 1 + 4 * j + 1 - (2 * l + 1)) % 4 = 1 by omega,
    show (2 * l + 1 + 4 * j + 1 - (2 * l + 1)) / 4 = j by omega,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]

private theorem termBlockEval_x2 {vs : List ℕ} {l : ℕ} {t : Term ℕ} {i : ℕ} {lastYBit : Bool}
    (j : ℕ) (x : Fin (vs.length + (l + 1)) → Bool) :
    termBlockEval vs l t i lastYBit (2 * l + 1 + 4 * j + 2) x =
      if ∀ hj : j < vs.length + (l + 1),
          if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then x ⟨j, hj⟩ = true
          else if t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2 then x ⟨j, hj⟩ = false
          else True
      then 1 else 0 := by
  unfold termBlockEval
  simp only [show ¬(2 * l + 1 + 4 * j + 2 ≤ 2 * l) by omega,
    show (2 * l + 1 + 4 * j + 2 - (2 * l + 1)) % 4 = 2 by omega,
    show (2 * l + 1 + 4 * j + 2 - (2 * l + 1)) / 4 = j by omega,
    show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]

private theorem termBlockEval_x3 {vs : List ℕ} {l : ℕ} {t : Term ℕ} {i : ℕ} {lastYBit : Bool}
    (j : ℕ) (x : Fin (vs.length + (l + 1)) → Bool) :
    termBlockEval vs l t i lastYBit (2 * l + 1 + 4 * j + 3) x =
      if (∀ s ≤ l, ∀ hs : vs.length + s < vs.length + (l + 1),
            x ⟨vs.length + s, hs⟩ = yTargetBit l i lastYBit s) ∧
         (∀ j' ≤ j, ∀ hj' : j' < vs.length + (l + 1),
            if t.any fun lit ↦ lit.1 == vs.getD j' 0 && lit.2 then x ⟨j', hj'⟩ = true
            else if t.any fun lit ↦ lit.1 == vs.getD j' 0 && !lit.2 then x ⟨j', hj'⟩ = false
            else True)
      then 1 else 0 := by
  unfold termBlockEval
  simp only [show ¬(2 * l + 1 + 4 * j + 3 ≤ 2 * l) by omega,
    show (2 * l + 1 + 4 * j + 3 - (2 * l + 1)) % 4 = 3 by omega,
    show (2 * l + 1 + 4 * j + 3 - (2 * l + 1)) / 4 = j by omega,
    show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]

/-- Well-formedness check for any gate residing inside a `termBlock` slice of `gates`. -/
theorem termBlock_wf_at {gates : List BoolGate} (vs : List ℕ) (l : ℕ) (t : Term ℕ)
    (i : ℕ) (lastYBit : Bool) (base : ℕ)
    (hslice : ∀ (k : ℕ) (hk : k < termBlockStride vs.length l)
      (hbk : base + k < gates.length),
      gates[base + k] = (termBlock vs l t i lastYBit base)[k]'(by rw [termBlock_length]; exact hk))
    {u : Fin gates.length} (hlo : base ≤ u.1) (hhi : u.1 < base + termBlockStride vs.length l) :
    (gates.get u).IsWellFormed (vs.length + (l + 1)) u.1 := by
  set n := vs.length
  set k := u.1 - base
  have hk : k < termBlockStride n l := by omega
  have hgu : gates.get u = (termBlock vs l t i lastYBit base)[k]'(by
      rw [termBlock_length]; exact hk) := by
    rw [List.get_eq_getElem]
    simpa [show base + k = u.1 by omega] using hslice k hk (by omega)
  rw [hgu]
  by_cases hk0 : k = 0
  · simp only [hk0, termBlock_getElem_zero, BoolGate.isWellFormed_lit_iff]; omega
  · by_cases hkl : k ≤ 2 * l
    · by_cases hodd : k % 2 = 1
      · set r := (k - 1) / 2
        have hr : r < l := by omega
        simp only [show k = 2 * r + 1 by omega,
          termBlock_getElem_yLit vs l t i lastYBit base r hr, BoolGate.isWellFormed_lit_iff]
        omega
      · set r := (k - 1) / 2
        have hr : r < l := by omega
        simp only [show k = 2 * r + 2 by omega,
          termBlock_getElem_yProd vs l t i lastYBit base r hr, BoolGate.isWellFormed_prod_iff]
        omega
    · set d := k - (2 * l + 1)
      set j := d / 4
      set rem := d % 4
      have hj : j < n := by unfold termBlockStride at hk; omega
      have hrem : rem < 4 := Nat.mod_lt d (by omega)
      rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 by omega) with
        hrem0 | hrem1 | hrem2 | hrem3
      · simp only [show k = 2 * l + 1 + 4 * j + 0 by omega,
          termBlock_getElem_x vs l t i lastYBit base j 0 hj (by omega),
          xFactorBlock_getElem_0, BoolGate.isWellFormed_lit_iff]; omega
      · simp only [show k = 2 * l + 1 + 4 * j + 1 by omega,
          termBlock_getElem_x vs l t i lastYBit base j 1 hj (by omega),
          xFactorBlock_getElem_1]
        split_ifs
        · rw [BoolGate.isWellFormed_sum_iff]
          exact ⟨by simp, fun c hc ↦ by simp only [List.mem_singleton] at hc; omega⟩
        · rw [BoolGate.isWellFormed_lit_iff]; omega
      · simp only [show k = 2 * l + 1 + 4 * j + 2 by omega,
          termBlock_getElem_x vs l t i lastYBit base j 2 hj (by omega),
          xFactorBlock_getElem_2]
        split_ifs
        · rw [BoolGate.isWellFormed_sum_iff]
          exact ⟨by simp, fun c hc ↦ by simp only [List.mem_singleton] at hc; omega⟩
        · rw [BoolGate.isWellFormed_sum_iff]
          refine ⟨by simp, fun c hc ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> omega
      · simp only [show k = 2 * l + 1 + 4 * j + 3 by omega,
          termBlock_getElem_x vs l t i lastYBit base j 3 hj (by omega),
          xFactorBlock_getElem_3, BoolGate.isWellFormed_prod_iff]
        split_ifs <;> omega

/-- Exact scope and evaluation of every node inside a `termBlock` slice of `gates`. -/
theorem termBlock_scope_and_eval {gates : List BoolGate} (vs : List ℕ) (l : ℕ)
    (t : Term ℕ) (i : ℕ) (lastYBit : Bool) (base : ℕ)
    (hwf : BoolCircuitDAG.IsWellFormed (vs.length + (l + 1)) gates)
    (hbound : base + termBlockStride vs.length l ≤ gates.length)
    (hslice : ∀ (k : ℕ) (hk : k < termBlockStride vs.length l)
      (hbk : base + k < gates.length),
      gates[base + k] = (termBlock vs l t i lastYBit base)[k]'(by rw [termBlock_length]; exact hk))
    (k : ℕ) (hk : k < termBlockStride vs.length l) :
    let C := BoolCircuitDAG.toAlgCircuit (vs.length + (l + 1)) gates hwf
    let u : Fin gates.length := ⟨base + k, by omega⟩
    C.scope u = termBlockScope vs.length l k ∧
    ∀ x, C.eval u x = termBlockEval vs l t i lastYBit k x := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    set C := BoolCircuitDAG.toAlgCircuit (vs.length + (l + 1)) gates hwf
    have hu_lt : base + k < gates.length := by omega
    let u : Fin gates.length := ⟨base + k, hu_lt⟩
    have hgu : gates.get u = (termBlock vs l t i lastYBit base)[k]'(by
        rw [termBlock_length]; exact hk) := by
      rw [List.get_eq_getElem]; exact hslice k hk hu_lt
    by_cases hk0 : k = 0
    · subst hk0
      rw [termBlock_getElem_zero] at hgu
      have hv : vs.length < vs.length + (l + 1) := by omega
      constructor
      · rw [BoolCircuitDAG.toAlgCircuit_scope_lit hwf hgu hv,
          show (0 : ℕ) = 2 * 0 by rfl, termBlockScope_even (Nat.zero_le l)]
        ext v; simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff]; omega
      · intro x
        rw [BoolCircuitDAG.toAlgCircuit_eval_lit hwf hgu hv x,
          show (0 : ℕ) = 2 * 0 by rfl, termBlockEval_even (Nat.zero_le l) x]
        simp only [Nat.le_zero, forall_eq, Nat.add_zero]
        by_cases h1 : x ⟨vs.length, hv⟩ = yTargetBit l i lastYBit 0
        · have h2 : ∀ hr : vs.length < vs.length + (l + 1),
              x ⟨vs.length, hr⟩ = yTargetBit l i lastYBit 0 := fun _ ↦ h1
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : ¬∀ hr : vs.length < vs.length + (l + 1),
              x ⟨vs.length, hr⟩ = yTargetBit l i lastYBit 0 := fun h ↦ h1 (h hv)
          rw [ite_eq_right h1, ite_eq_right h2]
    · by_cases hkl : k ≤ 2 * l
      · by_cases hodd : k % 2 = 1
        · set r := (k - 1) / 2
          have hr : r < l := by omega
          have hkeq : k = 2 * r + 1 := by omega
          have hgu' : gates.get u = .lit (vs.length + r + 1) (yTargetBit l i lastYBit (r + 1)) := by
            simpa [hkeq, termBlock_getElem_yLit vs l t i lastYBit base r hr] using hgu
          have hv : vs.length + r + 1 < vs.length + (l + 1) := by omega
          constructor
          · rw [BoolCircuitDAG.toAlgCircuit_scope_lit hwf hgu' hv, hkeq, termBlockScope_odd hr]
            ext v; simp [Fin.ext_iff]
          · intro x
            rw [BoolCircuitDAG.toAlgCircuit_eval_lit hwf hgu' hv x, hkeq, termBlockEval_odd hr x]
            have hiff : (x ⟨vs.length + r + 1, hv⟩ = yTargetBit l i lastYBit (r + 1)) ↔
                ∀ hr' : vs.length + (r + 1) < vs.length + (l + 1),
                  x ⟨vs.length + (r + 1), hr'⟩ = yTargetBit l i lastYBit (r + 1) := by
              constructor
              · intro h hr'; convert h using 2
              · intro h; convert h (by omega) using 2
            simp only [hiff]
        · set r := (k - 1) / 2
          have hr : r < l := by omega
          have hkeq : k = 2 * (r + 1) := by omega
          have hgu' : gates.get u = .prod (base + 2 * r) (base + 2 * r + 1) := by
            simpa [show k = 2 * r + 2 by omega,
              termBlock_getElem_yProd vs l t i lastYBit base r hr] using hgu
          have hihL := ih (2 * r) (by omega) (by omega)
          have hihR := ih (2 * r + 1) (by omega) (by omega)
          have hR_idx : (⟨base + 2 * r + 1, by omega⟩ : Fin gates.length) =
              ⟨base + (2 * r + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          constructor
          · rw [BoolCircuitDAG.toAlgCircuit_scope_prod hwf hgu' (by omega) (by omega), hR_idx,
              hihL.1, hihR.1, termBlockScope_even (by omega), termBlockScope_odd hr,
              hkeq, termBlockScope_even (by omega)]
            ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro x
            rw [BoolCircuitDAG.toAlgCircuit_eval_prod hwf hgu' (by omega) (by omega) x, hR_idx,
              hihL.2 x, hihR.2 x, termBlockEval_even (by omega) x, termBlockEval_odd hr x,
              hkeq, termBlockEval_even (by omega) x]
            have hsplit :
                (∀ s ≤ r + 1, ∀ hs : vs.length + s < vs.length + (l + 1),
                  x ⟨vs.length + s, hs⟩ = yTargetBit l i lastYBit s) ↔
                (∀ s ≤ r, ∀ hs : vs.length + s < vs.length + (l + 1),
                  x ⟨vs.length + s, hs⟩ = yTargetBit l i lastYBit s) ∧
                (∀ hs : vs.length + (r + 1) < vs.length + (l + 1),
                  x ⟨vs.length + (r + 1), hs⟩ = yTargetBit l i lastYBit (r + 1)) := by
              constructor
              · intro h; exact ⟨fun s hs ↦ h s (by omega), h (r + 1) (le_refl _)⟩
              · rintro ⟨h1, h2⟩ s hs
                rcases Nat.eq_or_lt_of_le hs with rfl | hlt
                · exact h2
                · exact h1 s (by omega)
            simp only [hsplit]; split_ifs <;> simp_all
      · set d := k - (2 * l + 1)
        set j := d / 4
        set rem := d % 4
        have hj : j < vs.length := by unfold termBlockStride at hk; omega
        have hrem : rem < 4 := Nat.mod_lt d (by omega)
        have hkeq : k = 2 * l + 1 + 4 * j + rem := by omega
        have hgu' : gates.get u = (xFactorBlock vs l t base j)[rem]'(by
            rw [xFactorBlock_length]; exact hrem) := by
          simpa [hkeq, termBlock_getElem_x vs l t i lastYBit base j rem hj hrem] using hgu
        have hvj : j < vs.length + (l + 1) := by omega
        set gbase := base + 2 * l + 1 + 4 * j
        rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 by omega) with
          hrem0 | hrem1 | hrem2 | hrem3
        · have hlit : gates.get u =
              .lit j (if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then true else false) := by
            simpa only [hrem0, xFactorBlock_getElem_0] using hgu'
          constructor
          · rw [BoolCircuitDAG.toAlgCircuit_scope_lit hwf hlit hvj, hkeq, hrem0,
              termBlockScope_x_lt3 (by omega)]
            ext w; simp [Fin.ext_iff]
          · intro x
            rw [BoolCircuitDAG.toAlgCircuit_eval_lit hwf hlit hvj x,
              show k = 2 * l + 1 + 4 * j by omega, termBlockEval_x0 j x]
            by_cases h1 : x ⟨j, hvj⟩ =
                (if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then true else false)
            · have h2 : ∀ hj' : j < vs.length + (l + 1),
                  x ⟨j, hj'⟩ = (if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2
                    then true else false) := fun _ ↦ h1
              rw [ite_eq_left h1, ite_eq_left h2]
            · have h2 : ¬∀ hj' : j < vs.length + (l + 1),
                  x ⟨j, hj'⟩ = (if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2
                    then true else false) := fun h ↦ h1 (h hvj)
              rw [ite_eq_right h1, ite_eq_right h2]
        · have hih0 := ih (2 * l + 1 + 4 * j) (by omega) (by omega)
          have hgu1 : gates.get u =
              if (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true ∨
                  (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
              then .sum [gbase] else .lit j true := by
            simpa only [hrem1, xFactorBlock_getElem_1] using hgu'
          by_cases hpn : (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true ∨
              (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
          · have hsum : gates.get u = .sum [gbase] := by simpa only [hpn, ↓reduceIte] using hgu1
            obtain ⟨cs', hne', hmap, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hsum
            have hcs' : cs' = [⟨base + (2 * l + 1 + 4 * j), by omega⟩] := by
              match cs' with
              | [] | _ :: _ :: _ => simp at hmap
              | [a] =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                simp only [List.cons.injEq, Fin.ext_iff, and_true]; omega
            subst hcs'
            constructor
            · rw [C.scope_sum hku]
              simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                Finset.union_empty, hih0.1, hkeq, hrem1, termBlockScope_x0,
                termBlockScope_x_lt3 (rem := 1) (by omega)]
            · intro x
              rw [C.eval_sum hku]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                hih0.2 x, termBlockEval_x0 j x, hkeq, hrem1, termBlockEval_x1 j x]
              rcases hpn with hp | hn
              · simp only [hp, ↓reduceIte]
              · by_cases hp : (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true
                · simp only [hp, ↓reduceIte]
                · simp only [hp, hn, Bool.false_eq_true, ↓reduceIte]
          · have hlit : gates.get u = .lit j true := by simpa only [hpn, ↓reduceIte] using hgu1
            push Not at hpn
            constructor
            · rw [BoolCircuitDAG.toAlgCircuit_scope_lit hwf hlit hvj, hkeq, hrem1,
                termBlockScope_x_lt3 (rem := 1) (by omega)]
              ext w; simp [Fin.ext_iff]
            · intro x
              rw [BoolCircuitDAG.toAlgCircuit_eval_lit hwf hlit hvj x, hkeq, hrem1,
                termBlockEval_x1 j x]
              simp only [hpn.1, hpn.2, Bool.false_eq_true, ↓reduceIte]
              by_cases h1 : x ⟨j, hvj⟩ = true
              · have h2 : ∀ hj' : j < vs.length + (l + 1), x ⟨j, hj'⟩ = true := fun _ ↦ h1
                rw [ite_eq_left h1, ite_eq_left h2]
              · have h2 : ¬∀ hj' : j < vs.length + (l + 1), x ⟨j, hj'⟩ = true := fun h ↦ h1 (h hvj)
                rw [ite_eq_right h1, ite_eq_right h2]
        · have hih0 := ih (2 * l + 1 + 4 * j) (by omega) (by omega)
          have hih1 := ih (2 * l + 1 + 4 * j + 1) (by omega) (by omega)
          have hgu2 : gates.get u =
              if (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true ∨
                  (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
              then .sum [gbase + 1] else .sum [gbase, gbase + 1] := by
            simpa only [hrem2, xFactorBlock_getElem_2] using hgu'
          by_cases hpn : (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true ∨
              (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
          · have hsum : gates.get u = .sum [gbase + 1] := by
              simpa only [hpn, ↓reduceIte] using hgu2
            obtain ⟨cs', hne', hmap, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hsum
            have hcs' : cs' = [⟨base + (2 * l + 1 + 4 * j + 1), by omega⟩] := by
              match cs' with
              | [] | _ :: _ :: _ => simp at hmap
              | [a] =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                simp only [List.cons.injEq, Fin.ext_iff, and_true]; omega
            subst hcs'
            constructor
            · rw [C.scope_sum hku]
              simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                Finset.union_empty, hih1.1, hkeq, hrem2,
                termBlockScope_x_lt3 (rem := 1) (by omega),
                termBlockScope_x_lt3 (rem := 2) (by omega)]
            · intro x
              rw [C.eval_sum hku]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                hih1.2 x, termBlockEval_x1 j x, hkeq, hrem2, termBlockEval_x2 j x]
              rcases hpn with hp | hn
              · simp only [hp, ↓reduceIte]
              · by_cases hp : (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true
                · simp only [hp, ↓reduceIte]
                · simp only [hp, hn, Bool.false_eq_true, ↓reduceIte]
          · have hsum : gates.get u = .sum [gbase, gbase + 1] := by
              simpa only [hpn, ↓reduceIte] using hgu2
            push Not at hpn
            obtain ⟨cs', hne', hmap, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hsum
            have hcs' : cs' = [⟨base + (2 * l + 1 + 4 * j), by omega⟩,
                ⟨base + (2 * l + 1 + 4 * j + 1), by omega⟩] := by
              match cs' with
              | [] | [_] | _ :: _ :: _ :: _ => simp at hmap
              | [a, b] =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                simp only [List.cons.injEq, Fin.ext_iff, and_true]
                exact ⟨by omega, by omega⟩
            subst hcs'
            constructor
            · rw [C.scope_sum hku]
              simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                Finset.union_empty, hih0.1, hih1.1, hkeq, hrem2, termBlockScope_x0,
                termBlockScope_x_lt3 (rem := 1) (by omega),
                termBlockScope_x_lt3 (rem := 2) (by omega), Finset.union_idempotent]
            · intro x
              rw [C.eval_sum hku]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                hih0.2 x, hih1.2 x, termBlockEval_x0 j x, termBlockEval_x1 j x, hkeq, hrem2,
                termBlockEval_x2 j x, hpn.1, hpn.2, Bool.false_eq_true, ↓reduceIte, implies_true]
              cases hx : x ⟨j, hvj⟩
              · have hF : ∀ hq : j < vs.length + (l + 1), x ⟨j, hq⟩ = false := fun _ ↦ hx
                have hT : ¬∀ hq : j < vs.length + (l + 1), x ⟨j, hq⟩ = true := fun h ↦ by
                  have := h hvj; rw [hx] at this; cases this
                rw [ite_eq_left hF, ite_eq_right hT, add_zero]
              · have hT : ∀ hq : j < vs.length + (l + 1), x ⟨j, hq⟩ = true := fun _ ↦ hx
                have hF : ¬∀ hq : j < vs.length + (l + 1), x ⟨j, hq⟩ = false := fun h ↦ by
                  have := h hvj; rw [hx] at this; cases this
                rw [ite_eq_right hF, ite_eq_left hT, zero_add]
        · set prevK := if j = 0 then 2 * l else 2 * l + 1 + 4 * (j - 1) + 3
          have hprev_eq : (if j = 0 then base + 2 * l else gbase - 1) = base + prevK := by
            by_cases hj0 : j = 0
            · simp only [hj0, ↓reduceIte, prevK]
            · simp only [hj0, ↓reduceIte, prevK, gbase]; omega
          have hprev_lt_k : prevK < k := by by_cases hj0 : j = 0 <;> simp [hj0, prevK] <;> omega
          have hprev_lt_s : prevK < termBlockStride vs.length l := hprev_lt_k.trans hk
          have hprod : gates.get u = .prod (base + prevK) (base + (2 * l + 1 + 4 * j + 2)) := by
            have h3 : gates.get u = .prod (if j = 0 then base + 2 * l else gbase - 1)
                (base + 2 * l + 1 + 4 * j + 2) := by
              simpa only [hrem3, xFactorBlock_getElem_3] using hgu'
            rw [h3, hprev_eq]
            congr 1; omega
          have hihP := ih prevK hprev_lt_k hprev_lt_s
          have hihF := ih (2 * l + 1 + 4 * j + 2) (by omega) (by omega)
          constructor
          · rw [BoolCircuitDAG.toAlgCircuit_scope_prod hwf hprod (by omega) (by omega),
              hihP.1, hihF.1, termBlockScope_x_lt3 (by omega), hkeq, hrem3, termBlockScope_x_three]
            by_cases hj0 : j = 0
            · simp only [hj0, ↓reduceIte, prevK, termBlockScope_even (le_refl l)]
              ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            · simp only [hj0, ↓reduceIte, prevK, termBlockScope_x_three]
              ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
          · intro x
            rw [BoolCircuitDAG.toAlgCircuit_eval_prod hwf hprod (by omega) (by omega) x,
              hihP.2 x, hihF.2 x, termBlockEval_x2 j x, hkeq, hrem3, termBlockEval_x3 j x]
            by_cases hj0 : j = 0
            · simp only [hj0, ↓reduceIte, prevK, termBlockEval_even (le_refl l) x, Nat.le_zero,
                forall_eq]
              by_cases hA : ∀ s ≤ l, ∀ hs : vs.length + s < vs.length + (l + 1),
                  x ⟨vs.length + s, hs⟩ = yTargetBit l i lastYBit s
              · by_cases hB : ∀ hj' : 0 < vs.length + (l + 1),
                    if t.any fun lit ↦ lit.1 == vs.getD 0 0 && lit.2 then x ⟨0, hj'⟩ = true
                    else if t.any fun lit ↦ lit.1 == vs.getD 0 0 && !lit.2 then x ⟨0, hj'⟩ = false
                    else True
                · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left ⟨hA, hB⟩, mul_one]
                · rw [ite_eq_left hA, ite_eq_right hB, mul_zero, ite_eq_right (fun h ↦ hB h.2)]
              · rw [ite_eq_right hA, zero_mul, ite_eq_right (fun h ↦ hA h.1)]
            · simp only [hj0, ↓reduceIte, prevK, termBlockEval_x3 (j - 1) x]
              have hsplit :
                  (∀ j' ≤ j, ∀ hj' : j' < vs.length + (l + 1),
                    if t.any fun lit ↦ lit.1 == vs.getD j' 0 && lit.2 then x ⟨j', hj'⟩ = true
                    else if t.any fun lit ↦ lit.1 == vs.getD j' 0 && !lit.2
                    then x ⟨j', hj'⟩ = false else True) ↔
                  (∀ j' ≤ j - 1, ∀ hj' : j' < vs.length + (l + 1),
                    if t.any fun lit ↦ lit.1 == vs.getD j' 0 && lit.2 then x ⟨j', hj'⟩ = true
                    else if t.any fun lit ↦ lit.1 == vs.getD j' 0 && !lit.2
                    then x ⟨j', hj'⟩ = false else True) ∧
                  (∀ hj' : j < vs.length + (l + 1),
                    if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then x ⟨j, hj'⟩ = true
                    else if t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2
                    then x ⟨j, hj'⟩ = false else True) := by
                constructor
                · intro h; exact ⟨fun j' hj' ↦ h j' (by omega), h j (le_refl _)⟩
                · rintro ⟨h1, h2⟩ j' hj'
                  rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
                  · exact h2
                  · exact h1 j' (by omega)
              by_cases hA : ∀ s ≤ l, ∀ hs : vs.length + s < vs.length + (l + 1),
                  x ⟨vs.length + s, hs⟩ = yTargetBit l i lastYBit s
              · by_cases hB : ∀ j' ≤ j - 1, ∀ hj' : j' < vs.length + (l + 1),
                    if t.any fun lit ↦ lit.1 == vs.getD j' 0 && lit.2 then x ⟨j', hj'⟩ = true
                    else if t.any fun lit ↦ lit.1 == vs.getD j' 0 && !lit.2
                    then x ⟨j', hj'⟩ = false else True
                · by_cases hC : ∀ hj' : j < vs.length + (l + 1),
                      if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then x ⟨j, hj'⟩ = true
                      else if t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2
                      then x ⟨j, hj'⟩ = false else True
                  · rw [ite_eq_left ⟨hA, hB⟩, ite_eq_left hC,
                      ite_eq_left ⟨hA, hsplit.mpr ⟨hB, hC⟩⟩, mul_one]
                  · rw [ite_eq_left ⟨hA, hB⟩, ite_eq_right hC, mul_zero,
                      ite_eq_right (fun h ↦ hC (hsplit.mp h.2).2)]
                · rw [ite_eq_right (fun h ↦ hB h.2), zero_mul,
                    ite_eq_right (fun h ↦ hB (hsplit.mp h.2).1)]
              · rw [ite_eq_right (fun h ↦ hA h.1), zero_mul, ite_eq_right (fun h ↦ hA h.1)]

/-- At the output gate `k = stride - 1` of a `termBlock`, the scope is `Finset.univ`. -/
theorem termBlockScope_last (n l : ℕ) :
    termBlockScope n l (termBlockStride n l - 1) = Finset.univ := by
  unfold termBlockStride
  by_cases hn : n = 0
  · subst hn
    rw [show 2 * l + 1 + 4 * 0 - 1 = 2 * l by omega, termBlockScope_even (le_refl l)]
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  · rw [show 2 * l + 1 + 4 * n - 1 = 2 * l + 1 + 4 * (n - 1) + 3 by omega,
      termBlockScope_x_three]
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega

/-- At the output gate `k = stride - 1` of a `termBlock` for a consistent term `t` whose variables
all lie in `vs` (`vs.Nodup`), the gate evaluates to `1` iff the `Y`-bits match `yTargetBit` AND
`t.eval (wordAssignment vs (List.ofFn x|_X)) = true`. -/
theorem termBlockEval_last_iff (vs : List ℕ) (hnd : vs.Nodup) (l : ℕ) (t : Term ℕ)
    (ht_cons : t.consistent = true) (ht_vars : ∀ lit ∈ t, lit.1 ∈ vs) (i : ℕ) (lastYBit : Bool)
    (x : Fin (vs.length + (l + 1)) → Bool) :
    termBlockEval vs l t i lastYBit (termBlockStride vs.length l - 1) x =
      if (∀ s ≤ l, ∀ hs : vs.length + s < vs.length + (l + 1),
            x ⟨vs.length + s, hs⟩ = yTargetBit l i lastYBit s) ∧
         t.eval (wordAssignment vs (List.ofFn fun j : Fin vs.length ↦ x ⟨j.1, by omega⟩)) = true
      then 1 else 0 := by
  have hx_iff :
      (∀ j < vs.length, ∀ hj : j < vs.length + (l + 1),
        if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then x ⟨j, hj⟩ = true
        else if t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2 then x ⟨j, hj⟩ = false
        else True) ↔
      t.eval (wordAssignment vs (List.ofFn fun j : Fin vs.length ↦ x ⟨j.1, by omega⟩)) = true := by
    rw [Term.eval_eq_true_iff]
    constructor
    · intro h lit hlit
      have hmem : lit.1 ∈ vs := ht_vars lit hlit
      have hj : vs.idxOf lit.1 < vs.length := List.idxOf_lt_length_of_mem hmem
      have hwa : wordAssignment vs (List.ofFn fun j : Fin vs.length ↦ x ⟨j.1, by omega⟩) lit.1 =
          x ⟨vs.idxOf lit.1, by omega⟩ := by
        simp only [wordAssignment, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dite_true,
          Option.getD_some]
      rw [hwa]
      have hspec := h (vs.idxOf lit.1) hj (by omega)
      rw [List.getD_eq_getElem _ _ hj, List.getElem_idxOf] at hspec
      cases hb : lit.2
      · have hnoPos : (t.any fun l' ↦ l'.1 == lit.1 && l'.2) = false := by
          rw [List.any_eq_false]; intro l' hl'
          by_cases heq : l'.1 = lit.1
          · have hc := (List.all_eq_true.mp (List.all_eq_true.mp ht_cons lit hlit)) l' hl'
            simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_or, hb, beq_iff_eq] at hc
            simp [heq, hc]
          · simp [heq]
        have hhasNeg : (t.any fun l' ↦ l'.1 == lit.1 && !l'.2) = true :=
          List.any_eq_true.mpr ⟨lit, hlit, by simp [hb]⟩
        simpa [hnoPos, hhasNeg] using hspec
      · have hhasPos : (t.any fun l' ↦ l'.1 == lit.1 && l'.2) = true :=
          List.any_eq_true.mpr ⟨lit, hlit, by simp [hb]⟩
        simpa [hhasPos] using hspec
    · intro h j hj hj'
      rw [List.getD_eq_getElem vs 0 hj]
      have hwa : wordAssignment vs (List.ofFn fun k : Fin vs.length ↦ x ⟨k.1, by omega⟩) vs[j] =
          x ⟨j, hj'⟩ := by
        have hidx : vs.idxOf vs[j] = j := hnd.idxOf_getElem j hj
        simp only [wordAssignment, hidx, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj,
          dite_true, Option.getD_some]
      split_ifs with hp hn
      · rcases List.any_eq_true.mp hp with ⟨lit, hlit, hl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hl
        have := h lit hlit; rw [hl.1, hwa, hl.2] at this; exact this
      · rcases List.any_eq_true.mp hn with ⟨lit, hlit, hl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl
        have := h lit hlit; rw [hl.1, hwa, hl.2] at this; exact this
  unfold termBlockStride
  by_cases hn : vs.length = 0
  · have hlt_vac : ∀ j < vs.length, ∀ hj : j < vs.length + (l + 1),
        if t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2 then x ⟨j, hj⟩ = true
        else if t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2 then x ⟨j, hj⟩ = false
        else True := fun j hj ↦ (Nat.not_lt_zero j (hn ▸ hj)).elim
    have ht_true := hx_iff.mp hlt_vac
    rw [show 2 * l + 1 + 4 * vs.length - 1 = 2 * l by omega, termBlockEval_even (le_refl l) x]
    simp only [ht_true, and_true]
  · rw [show 2 * l + 1 + 4 * vs.length - 1 = 2 * l + 1 + 4 * (vs.length - 1) + 3 by omega,
      termBlockEval_x3]
    have hle_iff : ∀ j, j ≤ vs.length - 1 ↔ j < vs.length := fun j ↦ by omega
    simp only [hle_iff, hx_iff]

/-- If the output gate `base + stride - 1` of a `termBlock` slice is reachable from `C.root`,
then every gate in the block is reachable from `C.root`. -/
theorem termBlock_reachable {gates : List BoolGate} (vs : List ℕ) (l : ℕ) (t : Term ℕ)
    (i : ℕ) (lastYBit : Bool) (base : ℕ)
    (hwf : BoolCircuitDAG.IsWellFormed (vs.length + (l + 1)) gates)
    (hbound : base + termBlockStride vs.length l ≤ gates.length)
    (hslice : ∀ (k : ℕ) (hk : k < termBlockStride vs.length l)
      (hbk : base + k < gates.length),
      gates[base + k] = (termBlock vs l t i lastYBit base)[k]'(by rw [termBlock_length]; exact hk))
    (htop : (BoolCircuitDAG.toAlgCircuit (vs.length + (l + 1)) gates hwf).Reachable
      ⟨base + (termBlockStride vs.length l - 1), by
        unfold termBlockStride at hbound ⊢; omega⟩)
    (k : ℕ) (hk : k < termBlockStride vs.length l) :
    (BoolCircuitDAG.toAlgCircuit (vs.length + (l + 1)) gates hwf).Reachable
      ⟨base + k, by omega⟩ := by
  set n := vs.length
  set stride := termBlockStride n l
  set C := BoolCircuitDAG.toAlgCircuit (n + (l + 1)) gates hwf
  have hX_reach : ∀ d (hd : d < n),
      C.Reachable ⟨base + (2 * l + 1 + 4 * (n - 1 - d) + 3), by
        unfold stride termBlockStride at hbound; omega⟩ := by
    intro d hd
    induction d with
    | zero =>
      have heq : (⟨base + (stride - 1), by unfold stride termBlockStride at hbound ⊢; omega⟩ :
          Fin gates.length) = ⟨base + (2 * l + 1 + 4 * (n - 1 - 0) + 3), by
          unfold stride termBlockStride at hbound; omega⟩ := Fin.ext (by
        dsimp only; unfold stride termBlockStride; omega)
      rwa [heq] at htop
    | succ d ih =>
      have hprev := ih (by omega)
      set j := n - 1 - d
      have hj : 0 < j := by omega
      have hgu : gates.get ⟨base + (2 * l + 1 + 4 * j + 3), by
            unfold stride termBlockStride at hbound; omega⟩ =
          .prod (base + (2 * l + 1 + 4 * (n - 1 - (d + 1)) + 3))
            (base + (2 * l + 1 + 4 * j + 2)) := by
        rw [List.get_eq_getElem, hslice (2 * l + 1 + 4 * j + 3)
          (by unfold termBlockStride; omega) (by unfold stride termBlockStride at hbound; omega),
          termBlock_getElem_x vs l t i lastYBit base j 3 (by omega) (by omega),
          xFactorBlock_getElem_3]
        simp only [show ¬(j = 0) by omega, ↓reduceIte]
        congr 1 <;> omega
      obtain ⟨_, _, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
      exact AlgCircuit.Reachable.prod_left hprev hku
  have hY_top : C.Reachable ⟨base + 2 * l, by unfold stride termBlockStride at hbound; omega⟩ := by
    by_cases hn : n = 0
    · have heq : (⟨base + (stride - 1), by unfold stride termBlockStride at hbound ⊢; omega⟩ :
          Fin gates.length) = ⟨base + 2 * l, by unfold stride termBlockStride at hbound; omega⟩ :=
        Fin.ext (by dsimp only; unfold stride termBlockStride; omega)
      rwa [heq] at htop
    · have h0 := hX_reach (n - 1) (by omega)
      have h0eq : (⟨base + (2 * l + 1 + 4 * (n - 1 - (n - 1)) + 3), by
            unfold stride termBlockStride at hbound; omega⟩ : Fin gates.length) =
          ⟨base + (2 * l + 1 + 4 * 0 + 3), by unfold stride termBlockStride at hbound; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h0eq] at h0
      have hgu : gates.get ⟨base + (2 * l + 1 + 4 * 0 + 3), by
            unfold stride termBlockStride at hbound; omega⟩ =
          .prod (base + 2 * l) (base + (2 * l + 1 + 4 * 0 + 2)) := by
        rw [List.get_eq_getElem, hslice (2 * l + 1 + 4 * 0 + 3)
          (by unfold termBlockStride; omega) (by unfold stride termBlockStride at hbound; omega),
          termBlock_getElem_x vs l t i lastYBit base 0 3 (by omega) (by omega),
          xFactorBlock_getElem_3]
        simp only [↓reduceIte]; congr 1
      obtain ⟨_, _, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
      exact AlgCircuit.Reachable.prod_left h0 hku
  have hY_even : ∀ d (hd : d ≤ l),
      C.Reachable ⟨base + 2 * (l - d), by unfold stride termBlockStride at hbound; omega⟩ := by
    intro d hd
    induction d with
    | zero => simpa using hY_top
    | succ d ih =>
      have hprev := ih (by omega)
      set r := l - (d + 1)
      have hgu : gates.get ⟨base + (2 * r + 2), by
            unfold stride termBlockStride at hbound; omega⟩ =
          .prod (base + 2 * r) (base + 2 * r + 1) := by
        rw [List.get_eq_getElem, hslice (2 * r + 2)
          (by unfold termBlockStride; omega) (by unfold stride termBlockStride at hbound; omega)]
        exact termBlock_getElem_yProd vs l t i lastYBit base r (by omega)
      obtain ⟨_, _, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
      have hpeq : (⟨base + 2 * (l - d), by unfold stride termBlockStride at hbound; omega⟩ :
          Fin gates.length) = ⟨base + (2 * r + 2), by
          unfold stride termBlockStride at hbound; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hpeq] at hprev
      exact AlgCircuit.Reachable.prod_left hprev hku
  by_cases hkl : k ≤ 2 * l
  · by_cases heven : k % 2 = 0
    · have h1 := hY_even (l - k / 2) (by omega)
      have heq : (⟨base + 2 * (l - (l - k / 2)), by
          unfold stride termBlockStride at hbound; omega⟩ : Fin gates.length) =
          ⟨base + k, by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [heq] at h1
    · set r := (k - 1) / 2
      have h1 := hY_even (l - (r + 1)) (by omega)
      have hgu : gates.get ⟨base + (2 * r + 2), by
            unfold stride termBlockStride at hbound; omega⟩ =
          .prod (base + 2 * r) (base + 2 * r + 1) := by
        rw [List.get_eq_getElem, hslice (2 * r + 2)
          (by unfold termBlockStride; omega) (by unfold stride termBlockStride at hbound; omega)]
        exact termBlock_getElem_yProd vs l t i lastYBit base r (by omega)
      obtain ⟨_, _, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu
      have hpeq : (⟨base + 2 * (l - (l - (r + 1))), by
          unfold stride termBlockStride at hbound; omega⟩ : Fin gates.length) =
          ⟨base + (2 * r + 2), by unfold stride termBlockStride at hbound; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hpeq] at h1
      have h2 := AlgCircuit.Reachable.prod_right h1 hku
      have h2eq : (⟨base + 2 * r + 1, by unfold stride termBlockStride at hbound; omega⟩ :
          Fin gates.length) = ⟨base + k, by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [h2eq] at h2
  · set dd := k - (2 * l + 1)
    set j := dd / 4
    set rem := dd % 4
    have hj : j < n := by unfold stride termBlockStride at hk; omega
    have htop_j : C.Reachable ⟨base + (2 * l + 1 + 4 * j + 3), by
          unfold stride termBlockStride at hbound; omega⟩ := by
      have h1 := hX_reach (n - 1 - j) (by omega)
      have heq : (⟨base + (2 * l + 1 + 4 * (n - 1 - (n - 1 - j)) + 3), by
            unfold stride termBlockStride at hbound; omega⟩ : Fin gates.length) =
          ⟨base + (2 * l + 1 + 4 * j + 3), by unfold stride termBlockStride at hbound; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [heq] at h1
    have hgu3 : gates.get ⟨base + (2 * l + 1 + 4 * j + 3), by
          unfold stride termBlockStride at hbound; omega⟩ =
        .prod (if j = 0 then base + 2 * l else base + 2 * l + 1 + 4 * j - 1)
          (base + (2 * l + 1 + 4 * j + 2)) := by
      rw [List.get_eq_getElem, hslice (2 * l + 1 + 4 * j + 3)
        (by unfold termBlockStride; omega) (by unfold stride termBlockStride at hbound; omega),
        termBlock_getElem_x vs l t i lastYBit base j 3 hj (by omega), xFactorBlock_getElem_3]
      congr 1; omega
    obtain ⟨_, _, hku3⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu3
    have htop_2 := AlgCircuit.Reachable.prod_right htop_j hku3
    have hmem_of_map : ∀ {cs : List ℕ} {cs' : List (Fin gates.length)}
        {target : Fin gates.length}, cs'.map Fin.val = cs → target.1 ∈ cs → target ∈ cs' := by
      intro cs cs' target hmap hmem
      rw [← hmap] at hmem
      rcases List.mem_map.mp hmem with ⟨w, hw, hweq⟩
      rwa [show w = target from Fin.ext hweq] at hw
    rcases (show rem = 3 ∨ rem = 2 ∨ rem = 1 ∨ rem = 0 by omega) with
      hrem3 | hrem2 | hrem1 | hrem0
    · have heq : (⟨base + (2 * l + 1 + 4 * j + 3), by
            unfold stride termBlockStride at hbound; omega⟩ : Fin gates.length) =
          ⟨base + k, by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [heq] at htop_j
    · have heq : (⟨base + (2 * l + 1 + 4 * j + 2), by
            unfold stride termBlockStride at hbound; omega⟩ : Fin gates.length) =
          ⟨base + k, by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [heq] at htop_2
    · have hgu2 : gates.get ⟨base + (2 * l + 1 + 4 * j + 2), by
            unfold stride termBlockStride at hbound; omega⟩ =
          (xFactorBlock vs l t base j)[2]'(by rw [xFactorBlock_length]; omega) := by
        rw [List.get_eq_getElem, hslice (2 * l + 1 + 4 * j + 2)
          (by unfold termBlockStride; omega) (by unfold stride termBlockStride at hbound; omega)]
        exact termBlock_getElem_x vs l t i lastYBit base j 2 hj (by omega)
      rw [xFactorBlock_getElem_2] at hgu2
      split_ifs at hgu2 <;>
        (obtain ⟨cs', _, hmap, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hgu2;
         exact AlgCircuit.Reachable.sum htop_2 hku
           (hmem_of_map (target := ⟨base + k, by omega⟩) hmap (by simp; omega)))
    · have hgu2 : gates.get ⟨base + (2 * l + 1 + 4 * j + 2), by
            unfold stride termBlockStride at hbound; omega⟩ =
          (xFactorBlock vs l t base j)[2]'(by rw [xFactorBlock_length]; omega) := by
        rw [List.get_eq_getElem, hslice (2 * l + 1 + 4 * j + 2)
          (by unfold termBlockStride; omega) (by unfold stride termBlockStride at hbound; omega)]
        exact termBlock_getElem_x vs l t i lastYBit base j 2 hj (by omega)
      have hgu1 : gates.get ⟨base + (2 * l + 1 + 4 * j + 1), by
            unfold stride termBlockStride at hbound; omega⟩ =
          (xFactorBlock vs l t base j)[1]'(by rw [xFactorBlock_length]; omega) := by
        rw [List.get_eq_getElem, hslice (2 * l + 1 + 4 * j + 1)
          (by unfold termBlockStride; omega) (by unfold stride termBlockStride at hbound; omega)]
        exact termBlock_getElem_x vs l t i lastYBit base j 1 hj (by omega)
      rw [xFactorBlock_getElem_2] at hgu2
      rw [xFactorBlock_getElem_1] at hgu1
      by_cases hpn : (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true ∨
          (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
      · simp only [hpn, ↓reduceIte] at hgu2 hgu1
        obtain ⟨cs2, _, hmap2, hku2⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hgu2
        obtain ⟨cs1, _, hmap1, hku1⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hgu1
        have hr1 := AlgCircuit.Reachable.sum htop_2 hku2
          (hmem_of_map (target := ⟨base + (2 * l + 1 + 4 * j + 1), by
            unfold stride termBlockStride at hbound; omega⟩) hmap2 (by simp; omega))
        exact AlgCircuit.Reachable.sum hr1 hku1
          (hmem_of_map (target := ⟨base + k, by omega⟩) hmap1 (by simp; omega))
      · simp only [hpn, ↓reduceIte] at hgu2
        obtain ⟨cs2, _, hmap2, hku2⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hgu2
        exact AlgCircuit.Reachable.sum htop_2 hku2
          (hmem_of_map (target := ⟨base + k, by omega⟩) hmap2 (by simp; omega))

/-- Structural properties (smoothness, decomposability, determinism, `X`-firstness) at every node
inside a `termBlock` slice of `gates`. -/
theorem termBlock_node_props {gates : List BoolGate} (vs : List ℕ) (l : ℕ) (t : Term ℕ)
    (i : ℕ) (lastYBit : Bool) (base : ℕ)
    (hwf : BoolCircuitDAG.IsWellFormed (vs.length + (l + 1)) gates)
    (hbound : base + termBlockStride vs.length l ≤ gates.length)
    (hslice : ∀ (k : ℕ) (hk : k < termBlockStride vs.length l)
      (hbk : base + k < gates.length),
      gates[base + k] = (termBlock vs l t i lastYBit base)[k]'(by rw [termBlock_length]; exact hk))
    {u : Fin gates.length} (hlo : base ≤ u.1) (hhi : u.1 < base + termBlockStride vs.length l) :
    let C := BoolCircuitDAG.toAlgCircuit (vs.length + (l + 1)) gates hwf
    let X : Finset (Fin (vs.length + (l + 1))) := Finset.univ.filter fun v ↦ v.1 < vs.length
    let Y : Finset (Fin (vs.length + (l + 1))) := Finset.univ.filter fun v ↦ vs.length ≤ v.1
    (∀ cs hne, C.kind u = .sum cs hne → ∀ v ∈ cs, ∀ w ∈ cs, C.scope v = C.scope w) ∧
    (∀ a b, C.kind u = .prod a b → Disjoint (C.scope a) (C.scope b)) ∧
    (∀ cs hne, C.kind u = .sum cs hne → ∀ (p q : Fin cs.length), p ≠ q →
      ∀ x, C.eval (cs.get p) x ≠ 0 → C.eval (cs.get q) x = 0) ∧
    (∀ a b, C.kind u = .prod a b →
      ((C.scope a ⊆ X ∨ C.scope a ⊆ Y) ∧ (C.scope b ⊆ X ∨ C.scope b ⊆ Y)) ∨
      ((¬C.scope a ⊆ X ∧ ¬C.scope a ⊆ Y) ∧ C.scope b ⊆ X) ∨
      (C.scope a ⊆ X ∧ (¬C.scope b ⊆ X ∧ ¬C.scope b ⊆ Y))) := by
  set n := vs.length
  set C := BoolCircuitDAG.toAlgCircuit (n + (l + 1)) gates hwf
  set X : Finset (Fin (n + (l + 1))) := Finset.univ.filter fun v ↦ v.1 < n
  set Y : Finset (Fin (n + (l + 1))) := Finset.univ.filter fun v ↦ n ≤ v.1
  set k := u.1 - base
  have hk : k < termBlockStride n l := by omega
  have hu_eq : u = ⟨base + k, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hgu : gates.get u = (termBlock vs l t i lastYBit base)[k]'(by
      rw [termBlock_length]; exact hk) := by
    rw [List.get_eq_getElem]; simpa [hu_eq] using hslice k hk (by omega)
  have hse := fun k' hk' ↦ termBlock_scope_and_eval vs l t i lastYBit base hwf hbound hslice k' hk'
  by_cases hk0 : k = 0
  · simp only [hk0, termBlock_getElem_zero] at hgu
    obtain ⟨_, _, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu
    exact ⟨fun _ _ h ↦ (by rw [hku] at h; cases h), fun _ _ h ↦ (by rw [hku] at h; cases h),
      fun _ _ h ↦ (by rw [hku] at h; cases h), fun _ _ h ↦ (by rw [hku] at h; cases h)⟩
  · by_cases hkl : k ≤ 2 * l
    · by_cases hodd : k % 2 = 1
      · set r := (k - 1) / 2
        have hgu' : gates.get u = .lit (n + r + 1) (yTargetBit l i lastYBit (r + 1)) := by
          simpa [show k = 2 * r + 1 by omega,
            termBlock_getElem_yLit vs l t i lastYBit base r (by omega)] using hgu
        obtain ⟨_, _, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu'
        exact ⟨fun _ _ h ↦ (by rw [hku] at h; cases h), fun _ _ h ↦ (by rw [hku] at h; cases h),
          fun _ _ h ↦ (by rw [hku] at h; cases h), fun _ _ h ↦ (by rw [hku] at h; cases h)⟩
      · set r := (k - 1) / 2
        have hr : r < l := by omega
        have hgu' : gates.get u = .prod (base + 2 * r) (base + 2 * r + 1) := by
          simpa [show k = 2 * r + 2 by omega,
            termBlock_getElem_yProd vs l t i lastYBit base r hr] using hgu
        obtain ⟨hl', hr', hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hgu'
        have hscL : C.scope ⟨base + 2 * r, hl'⟩ =
            Finset.univ.filter fun w ↦ n ≤ w.1 ∧ w.1 ≤ n + r := by
          rw [(hse (2 * r) (by unfold termBlockStride; omega)).1, termBlockScope_even (by omega)]
        have hscR : C.scope ⟨base + 2 * r + 1, hr'⟩ =
            Finset.univ.filter fun w ↦ w.1 = n + r + 1 := by
          have h1 := (hse (2 * r + 1) (by unfold termBlockStride; omega)).1
          have heq : (⟨base + (2 * r + 1), by omega⟩ : Fin gates.length) =
              ⟨base + 2 * r + 1, hr'⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at h1; rw [h1, termBlockScope_odd hr]
        refine ⟨fun _ _ h ↦ (by rw [hku] at h; cases h), ?_,
          fun _ _ h ↦ (by rw [hku] at h; cases h), ?_⟩
        · intro a b hab; rw [hku] at hab; cases hab
          rw [hscL, hscR, Finset.disjoint_left]
          intro w hwL hwR
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwL hwR; omega
        · intro a b hab; rw [hku] at hab; cases hab
          left; rw [hscL, hscR]
          refine ⟨Or.inr fun w hw ↦ ?_, Or.inr fun w hw ↦ ?_⟩
          · simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; omega
          · simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; omega
    · set d := k - (2 * l + 1)
      set j := d / 4
      set rem := d % 4
      have hj : j < n := by unfold termBlockStride at hk; omega
      have hrem : rem < 4 := Nat.mod_lt d (by omega)
      have hgu' : gates.get u = (xFactorBlock vs l t base j)[rem]'(by
          rw [xFactorBlock_length]; exact hrem) := by
        simpa [show k = 2 * l + 1 + 4 * j + rem by omega,
          termBlock_getElem_x vs l t i lastYBit base j rem hj hrem] using hgu
      set gbase := base + 2 * l + 1 + 4 * j
      match rem, hrem with
      | 0, _ =>
        rw [xFactorBlock_getElem_0] at hgu'
        obtain ⟨_, _, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hgu'
        exact ⟨fun _ _ h ↦ (by rw [hku] at h; cases h), fun _ _ h ↦ (by rw [hku] at h; cases h),
          fun _ _ h ↦ (by rw [hku] at h; cases h), fun _ _ h ↦ (by rw [hku] at h; cases h)⟩
      | 1, _ =>
        rw [xFactorBlock_getElem_1] at hgu'
        by_cases hpn : (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true ∨
            (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
        · have hsum : gates.get u = .sum [gbase] := by simpa only [hpn, ↓reduceIte] using hgu'
          obtain ⟨cs', hne', hmap, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hsum
          have hlen1 : cs'.length = 1 := by
            simpa only [List.length_map, List.length_cons, List.length_nil] using
              congrArg List.length hmap
          refine ⟨?_, fun _ _ h ↦ (by rw [hku] at h; cases h), ?_,
            fun _ _ h ↦ (by rw [hku] at h; cases h)⟩
          · intro cs hne h v hv w hw; rw [hku] at h; cases h
            rcases List.length_eq_one_iff.mp hlen1 with ⟨a, rfl⟩
            simp only [List.mem_singleton] at hv hw; rw [hv, hw]
          · intro cs hne h p q hpq; rw [hku] at h; cases h
            exact (hpq (Fin.ext (by omega))).elim
        · have hlit : gates.get u = .lit j true := by simpa only [hpn, ↓reduceIte] using hgu'
          obtain ⟨_, _, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_lit hwf hlit
          exact ⟨fun _ _ h ↦ (by rw [hku] at h; cases h), fun _ _ h ↦ (by rw [hku] at h; cases h),
            fun _ _ h ↦ (by rw [hku] at h; cases h), fun _ _ h ↦ (by rw [hku] at h; cases h)⟩
      | 2, _ =>
        rw [xFactorBlock_getElem_2] at hgu'
        by_cases hpn : (t.any fun lit ↦ lit.1 == vs.getD j 0 && lit.2) = true ∨
            (t.any fun lit ↦ lit.1 == vs.getD j 0 && !lit.2) = true
        · have hsum : gates.get u = .sum [gbase + 1] := by simpa only [hpn, ↓reduceIte] using hgu'
          obtain ⟨cs', hne', hmap, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hsum
          have hlen1 : cs'.length = 1 := by
            simpa only [List.length_map, List.length_cons, List.length_nil] using
              congrArg List.length hmap
          refine ⟨?_, fun _ _ h ↦ (by rw [hku] at h; cases h), ?_,
            fun _ _ h ↦ (by rw [hku] at h; cases h)⟩
          · intro cs hne h v hv w hw; rw [hku] at h; cases h
            rcases List.length_eq_one_iff.mp hlen1 with ⟨a, rfl⟩
            simp only [List.mem_singleton] at hv hw; rw [hv, hw]
          · intro cs hne h p q hpq; rw [hku] at h; cases h
            exact (hpq (Fin.ext (by omega))).elim
        · have hsum : gates.get u = .sum [gbase, gbase + 1] := by
            simpa only [hpn, ↓reduceIte] using hgu'
          push Not at hpn
          obtain ⟨cs', hne', hmap, hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_sum hwf hsum
          have hcs' : cs' = [⟨base + (2 * l + 1 + 4 * j), by
              unfold termBlockStride at hbound; omega⟩,
              ⟨base + (2 * l + 1 + 4 * j + 1), by unfold termBlockStride at hbound; omega⟩] := by
            match cs' with
            | [] | [_] | _ :: _ :: _ :: _ => simp at hmap
            | [a, b] =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
              simp only [List.cons.injEq, Fin.ext_iff, and_true]
              exact ⟨by omega, by omega⟩
          subst hcs'
          have hse0 := hse (2 * l + 1 + 4 * j) (by unfold termBlockStride; omega)
          have hse1 := hse (2 * l + 1 + 4 * j + 1) (by unfold termBlockStride; omega)
          have hsc01 : C.scope ⟨base + (2 * l + 1 + 4 * j), by
              unfold termBlockStride at hbound; omega⟩ =
              C.scope ⟨base + (2 * l + 1 + 4 * j + 1), by
                unfold termBlockStride at hbound; omega⟩ := by
            rw [hse0.1, hse1.1, termBlockScope_x0, termBlockScope_x_lt3 (rem := 1) (by omega)]
          refine ⟨?_, fun _ _ h ↦ (by rw [hku] at h; cases h), ?_,
            fun _ _ h ↦ (by rw [hku] at h; cases h)⟩
          · intro cs hne h v hv w hw; rw [hku] at h; cases h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
            rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
              first | rfl | exact hsc01 | exact hsc01.symm
          · intro cs hne h p q hpq x hpx; rw [hku] at h; cases h
            have hev0 := hse0.2 x; rw [termBlockEval_x0 j x] at hev0
            have hev1 := hse1.2 x; rw [termBlockEval_x1 j x] at hev1
            simp only [hpn.1, hpn.2, Bool.false_eq_true, ↓reduceIte] at hev0 hev1
            rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
            simp only [List.length_cons, List.length_nil] at hpv hqv
            match pv, qv with
            | 0, 0 | 1, 1 => exact (hpq rfl).elim
            | 0, 1 =>
              simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
                at hpx ⊢
              rw [hev0] at hpx; rw [hev1]
              by_cases hF : ∀ hj' : j < vs.length + (l + 1), x ⟨j, hj'⟩ = false
              · have hT : ¬∀ hj' : j < vs.length + (l + 1), x ⟨j, hj'⟩ = true := fun h ↦ by
                  have h1 := hF (by omega); have h2 := h (by omega); rw [h1] at h2; cases h2
                simp only [hT, ↓reduceIte]
              · simp only [hF, ↓reduceIte] at hpx; exact (hpx rfl).elim
            | 1, 0 =>
              simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
                at hpx ⊢
              rw [hev1] at hpx; rw [hev0]
              by_cases hT : ∀ hj' : j < vs.length + (l + 1), x ⟨j, hj'⟩ = true
              · have hF : ¬∀ hj' : j < vs.length + (l + 1), x ⟨j, hj'⟩ = false := fun h ↦ by
                  have h1 := hT (by omega); have h2 := h (by omega); rw [h1] at h2; cases h2
                simp only [hF, ↓reduceIte]
              · simp only [hT, ↓reduceIte] at hpx; exact (hpx rfl).elim
      | 3, _ =>
        set prevK := if j = 0 then 2 * l else 2 * l + 1 + 4 * (j - 1) + 3
        have hprev_eq : (if j = 0 then base + 2 * l else gbase - 1) = base + prevK := by
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte, prevK]
          · simp only [hj0, ↓reduceIte, prevK, gbase]; omega
        have hprod : gates.get u = .prod (base + prevK) (base + (2 * l + 1 + 4 * j + 2)) := by
          rw [hgu', xFactorBlock_getElem_3]
          have heq1 : (if j = 0 then base + 2 * l else base + 2 * l + 1 + 4 * j - 1) =
              base + prevK := hprev_eq
          have heq2 : base + 2 * l + 1 + 4 * j + 2 = base + (2 * l + 1 + 4 * j + 2) := by omega
          rw [heq1, heq2]
        obtain ⟨hl', hr', hku⟩ := BoolCircuitDAG.toAlgCircuit_kind_prod hwf hprod
        have hscP : C.scope ⟨base + prevK, hl'⟩ =
            if j = 0 then Y
            else Finset.univ.filter fun w : Fin (n + (l + 1)) ↦ n ≤ w.1 ∨ w.1 ≤ j - 1 := by
          rw [(hse prevK (by
            by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte, prevK] <;>
              (unfold termBlockStride; omega))).1]
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte, prevK, Y, termBlockScope_even (le_refl l)]
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · simp only [hj0, ↓reduceIte, prevK, termBlockScope_x_three]; rfl
        have hscF : C.scope ⟨base + (2 * l + 1 + 4 * j + 2), hr'⟩ =
            Finset.univ.filter fun w : Fin (n + (l + 1)) ↦ w.1 = j := by
          rw [(hse (2 * l + 1 + 4 * j + 2) (by unfold termBlockStride; omega)).1,
            termBlockScope_x_lt3 (by omega)]
        have hF_subX : (Finset.univ.filter fun w : Fin (n + (l + 1)) ↦ w.1 = j) ⊆ X := by
          intro w hw; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; omega
        refine ⟨fun _ _ h ↦ (by rw [hku] at h; cases h), ?_,
          fun _ _ h ↦ (by rw [hku] at h; cases h), ?_⟩
        · intro a b hab; rw [hku] at hab; cases hab
          rw [hscP, hscF, Finset.disjoint_left]
          intro w hwP hwF
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte, Y, Finset.mem_filter, Finset.mem_univ, true_and]
              at hwP hwF; omega
          · simp only [hj0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              at hwP hwF; omega
        · intro a b hab; rw [hku] at hab; cases hab
          rw [hscP, hscF]
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte]
            exact Or.inl ⟨Or.inr (Finset.Subset.refl Y), Or.inl (hj0 ▸ hF_subX)⟩
          · simp only [hj0, ↓reduceIte]
            right; left
            refine ⟨⟨?_, ?_⟩, hF_subX⟩
            · intro hsub
              have hmem : (⟨n, by omega⟩ : Fin (n + (l + 1))) ∈ X := hsub (by simp)
              simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; omega
            · intro hsub
              have hmem : (⟨0, by omega⟩ : Fin (n + (l + 1))) ∈ Y := hsub (by simp)
              simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; omega

end Papers.arxiv_2412_05481
