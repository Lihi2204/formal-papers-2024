module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.DecNZPZReduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalized Interval Gadgets `Inc[a,b]-DecNZ[c,d]-PZ` (Theorem 2.5)

This module formalizes **Theorem 2.5**: for any `0 < a ≤ b` and
`0 < c ≤ d`, reachability with `Inc[a,b]-DecNZ[c,d]-PZ` gadgets is RE-complete.

Following the paper, each `Inc-DecNZ-PZ` counter `k` is simulated by a pair `(G_{k,0}, G_{k,1})`
initialized to `a * b * c * d * init_k`, using `a * c * d` / `b * c * d` repeated `Inc` steps
and `a * b * d` / `a * b * c` repeated `DecNZ` steps guarded by self-looping edge-duplicator
lock pairs `(D, X)` and `PZ` entry diodes `Z`.
-/

public section

namespace Papers.arxiv_2405_10546

section IntervalReduction

private theorem iv_list_set_eq_self {l : List ℕ} {i v : ℕ} (h : l[i]? = some v) :
    l.set i v = l :=
  list_set_getD_eq (List.getElem?_eq_some_iff.1 h).1
    (by rw [List.getD_eq_getElem?_getD, h]; rfl)

/-- Odd internal vertex ID allocated to counter block `k` and local index `idx`. -/
@[expose] def ivOddId (stride k idx : ℕ) : ℕ :=
  1 + 2 * (stride * k + idx)

theorem ivOddId_ne_two_mul (stride k idx v : ℕ) : ivOddId stride k idx ≠ 2 * v := by
  dsimp [ivOddId]; omega

theorem ivOddId_inj {s k₁ k₂ i₁ i₂ : ℕ} (hi₁ : i₁ < s) (hi₂ : i₂ < s)
    (h : ivOddId s k₁ i₁ = ivOddId s k₂ i₂) : k₁ = k₂ ∧ i₁ = i₂ := by
  dsimp [ivOddId] at h
  have hlin : s * k₁ + i₁ = s * k₂ + i₂ := by omega
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hle : s * (k₁ + 1) ≤ s * k₂ := Nat.mul_le_mul_left s hlt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · have hle : s * (k₂ + 1) ≤ s * k₁ := Nat.mul_le_mul_left s hlt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
  subst hk
  exact ⟨rfl, by omega⟩

/-- Shared tunnel `(e₀, e₁)` used by step `pos` in counter block `k`. -/
@[expose] def ivStepShared (a b c d st k pos : ℕ) : ℕ × ℕ :=
  let mI0 := a * c * d
  let mI := mI0 + b * c * d
  let mD0 := a * b * d
  if pos < mI0 then (ivOddId st k 0, ivOddId st k 1)
  else if pos < mI then (ivOddId st k 6, ivOddId st k 7)
  else if pos < mI + mD0 then (ivOddId st k 2, ivOddId st k 3)
  else (ivOddId st k 8, ivOddId st k 9)

/-- Entry vertex of step `pos` in counter block `k`. -/
@[expose] def ivStepIn (a b c d st k pos : ℕ) : ℕ :=
  let mI := a * c * d + b * c * d
  if pos = 0 then ivOddId st k 10
  else if pos = mI then ivOddId st k 11
  else ivOddId st k (20 + 12 * (pos - 1) + 4)

/-- Exit vertex of step `pos` in counter block `k`. -/
@[expose] def ivStepOut (a b c d st : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc)
    (k pos : ℕ) : ℕ :=
  let mI := a * c * d + b * c * d
  let M := mI + (a * b * d + a * b * c)
  if pos + 1 = mI then 2 * g.port .incOut
  else if pos + 1 = M then 2 * g.port .decNZOut
  else ivOddId st k (20 + 12 * pos + 4)

/-- Counter gadget `G₀` for block `k`. -/
@[expose] def ivG0 (a b c d st k : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    GadgetInst ℕ IncDecNZPZLoc where
  init := a * b * c * d * g.init
  port
    | .incIn => ivOddId st k 0
    | .incOut => ivOddId st k 1
    | .decNZIn => ivOddId st k 2
    | .decNZOut => ivOddId st k 3
    | .pzIn => ivOddId st k 4
    | .pzOut => 2 * g.port .pzOut

/-- Counter gadget `G₁` for block `k`. -/
@[expose] def ivG1 (st k : ℕ) (a b c d : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    GadgetInst ℕ IncDecNZPZLoc where
  init := a * b * c * d * g.init
  port
    | .incIn => ivOddId st k 6
    | .incOut => ivOddId st k 7
    | .decNZIn => ivOddId st k 8
    | .decNZOut => ivOddId st k 9
    | .pzIn => 2 * g.port .pzIn
    | .pzOut => ivOddId st k 4

/-- `PZ` entry diode `Z_inc` for block `k`. -/
@[expose] def ivZInc (st k : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    GadgetInst ℕ IncDecNZPZLoc where
  init := 0
  port
    | .incIn => ivOddId st k 12
    | .incOut => ivOddId st k 13
    | .decNZIn => ivOddId st k 14
    | .decNZOut => ivOddId st k 15
    | .pzIn => 2 * g.port .incIn
    | .pzOut => ivOddId st k 10

/-- `PZ` entry diode `Z_dec` for block `k`. -/
@[expose] def ivZDec (st k : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    GadgetInst ℕ IncDecNZPZLoc where
  init := 0
  port
    | .incIn => ivOddId st k 16
    | .incOut => ivOddId st k 17
    | .decNZIn => ivOddId st k 18
    | .decNZOut => ivOddId st k 19
    | .pzIn => 2 * g.port .decNZIn
    | .pzOut => ivOddId st k 11

/-- First 4 fixed gadgets `(G₀, G₁, Z_inc, Z_dec)` for counter `k`. -/
@[expose] def mkIvCoreGads (a b c d st k : ℕ)
    (g : GadgetInst ℕ IncDecNZPZLoc) : List (GadgetInst ℕ IncDecNZPZLoc) :=
  [ivG0 a b c d st k g, ivG1 st k a b c d g, ivZInc st k g, ivZDec st k g]

/-- Step lock gadget `D_{k,pos}`. -/
@[expose] def ivDGad (a b c d st : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc)
    (k pos : ℕ) : GadgetInst ℕ IncDecNZPZLoc where
  init := 0
  port
    | .incIn => ivStepIn a b c d st k pos
    | .incOut => ivOddId st k (20 + 12 * pos + 0)
    | .decNZIn => ivOddId st k (20 + 12 * pos + 1)
    | .decNZOut => ivOddId st k (20 + 12 * pos + 2)
    | .pzIn => ivOddId st k (20 + 12 * pos + 3)
    | .pzOut => ivStepOut a b c d st g k pos

/-- Step entry diode gadget `X_{k,pos}`. -/
@[expose] def ivXGad (a b c d st k pos : ℕ) : GadgetInst ℕ IncDecNZPZLoc where
  init := 0
  port
    | .incIn => ivOddId st k (20 + 12 * pos + 6)
    | .incOut => ivOddId st k (20 + 12 * pos + 6)
    | .decNZIn => ivOddId st k (20 + 12 * pos + 7)
    | .decNZOut => ivOddId st k (20 + 12 * pos + 7)
    | .pzIn => ivOddId st k (20 + 12 * pos + 5)
    | .pzOut => (ivStepShared a b c d st k pos).1

/-- Step one-way return diode gadget `Y_{k,pos}` (`decNZOut → decNZIn` only). -/
@[expose] def ivYGad (st k pos : ℕ) : GadgetInst ℕ IncDecNZPZLoc where
  init := 0
  port
    | .incIn => ivOddId st k (20 + 12 * pos + 9)
    | .incOut => ivOddId st k (20 + 12 * pos + 9)
    | .decNZIn => ivOddId st k (20 + 12 * pos + 10)
    | .decNZOut => ivOddId st k (20 + 12 * pos + 10)
    | .pzIn => ivOddId st k (20 + 12 * pos + 8)
    | .pzOut => ivOddId st k (20 + 12 * pos + 1)

/-- Step lock gadget triple `(D_{k,pos}, X_{k,pos}, Y_{k,pos})`. -/
@[expose] def mkIvStepGads (a b c d st : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc)
    (k pos : ℕ) : List (GadgetInst ℕ IncDecNZPZLoc) :=
  [ivDGad a b c d st g k pos, ivXGad a b c d st k pos, ivYGad st k pos]

/-- Wires for step `(k, pos)`. -/
@[expose] def mkIvStepEdges (a b c d st k pos : ℕ) : List (ℕ × ℕ) :=
  let sh := ivStepShared a b c d st k pos
  let sIn := ivStepIn a b c d st k pos
  let incOut := ivOddId st k (20 + 12 * pos + 0)
  let decIn := ivOddId st k (20 + 12 * pos + 1)
  let decOut := ivOddId st k (20 + 12 * pos + 2)
  let pzIn := ivOddId st k (20 + 12 * pos + 3)
  let xIn := ivOddId st k (20 + 12 * pos + 5)
  let yIn := ivOddId st k (20 + 12 * pos + 8)
  [(incOut, sIn), (incOut, xIn), (sh.2, decIn), (decOut, yIn), (decOut, pzIn)]

/-- Full gadget block for counter `k`. -/
@[expose] def mkIvBlockGads (a b c d : ℕ) (k : ℕ)
    (g : GadgetInst ℕ IncDecNZPZLoc) : List (GadgetInst ℕ IncDecNZPZLoc) :=
  let M := a * c * d + b * c * d + (a * b * d + a * b * c)
  let st := 20 + 12 * M
  mkIvCoreGads a b c d st k g ++ ((List.range M).map (mkIvStepGads a b c d st g k)).flatten

/-- Full edge block for counter `k`. -/
@[expose] def mkIvBlockEdges (a b c d : ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  let M := a * c * d + b * c * d + (a * b * d + a * b * c)
  let st := 20 + 12 * M
  ((List.range M).map (mkIvStepEdges a b c d st k)).flatten

/-- Compile an `Inc-DecNZ-PZ` reachability instance into `Inc[a,b]-DecNZ[c,d]-PZ`. -/
@[expose] def compileDecNZPZToInterval (a b c d : ℕ)
    (prob : ReachProblem ℕ IncDecNZPZLoc) : ReachProblem ℕ IncDecNZPZLoc :=
  let K := prob.system.gadgets.length
  let gads := ((List.range K).map fun k =>
    mkIvBlockGads a b c d k (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩)).flatten
  let baseEdges := prob.system.edges.map fun e => (2 * e.1, 2 * e.2)
  let repEdges := ((List.range K).map fun k => mkIvBlockEdges a b c d k).flatten
  { system := { gadgets := gads, edges := baseEdges ++ repEdges }
    start := 2 * prob.start
    goal := 2 * prob.goal }

/-- Definitional equation for `ivOddId`. -/
theorem ivOddId_eq (stride k idx : ℕ) :
    ivOddId stride k idx = 1 + 2 * (stride * k + idx) := rfl

/-- Definitional equation for `ivStepShared`. -/
theorem ivStepShared_eq (a b c d st k pos : ℕ) :
    ivStepShared a b c d st k pos =
      let mI0 := a * c * d
      let mI := mI0 + b * c * d
      let mD0 := a * b * d
      if pos < mI0 then (ivOddId st k 0, ivOddId st k 1)
      else if pos < mI then (ivOddId st k 6, ivOddId st k 7)
      else if pos < mI + mD0 then (ivOddId st k 2, ivOddId st k 3)
      else (ivOddId st k 8, ivOddId st k 9) := rfl

/-- Definitional equation for `ivStepIn`. -/
theorem ivStepIn_eq (a b c d st k pos : ℕ) :
    ivStepIn a b c d st k pos =
      let mI := a * c * d + b * c * d
      if pos = 0 then ivOddId st k 10
      else if pos = mI then ivOddId st k 11
      else ivOddId st k (20 + 12 * (pos - 1) + 4) := rfl

/-- Definitional equation for `ivStepOut`. -/
theorem ivStepOut_eq (a b c d st : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) (k pos : ℕ) :
    ivStepOut a b c d st g k pos =
      let mI := a * c * d + b * c * d
      let M := mI + (a * b * d + a * b * c)
      if pos + 1 = mI then 2 * g.port .incOut
      else if pos + 1 = M then 2 * g.port .decNZOut
      else ivOddId st k (20 + 12 * pos + 4) := rfl

/-- Definitional equation for `ivG0`. -/
theorem ivG0_eq (a b c d st k : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    ivG0 a b c d st k g =
      ⟨a * b * c * d * g.init, fun
        | .incIn => ivOddId st k 0
        | .incOut => ivOddId st k 1
        | .decNZIn => ivOddId st k 2
        | .decNZOut => ivOddId st k 3
        | .pzIn => ivOddId st k 4
        | .pzOut => 2 * g.port .pzOut⟩ := rfl

/-- Definitional equation for `ivG1`. -/
theorem ivG1_eq (st k a b c d : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    ivG1 st k a b c d g =
      ⟨a * b * c * d * g.init, fun
        | .incIn => ivOddId st k 6
        | .incOut => ivOddId st k 7
        | .decNZIn => ivOddId st k 8
        | .decNZOut => ivOddId st k 9
        | .pzIn => 2 * g.port .pzIn
        | .pzOut => ivOddId st k 4⟩ := rfl

/-- Definitional equation for `ivZInc`. -/
theorem ivZInc_eq (st k : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    ivZInc st k g =
      ⟨0, fun
        | .incIn => ivOddId st k 12
        | .incOut => ivOddId st k 13
        | .decNZIn => ivOddId st k 14
        | .decNZOut => ivOddId st k 15
        | .pzIn => 2 * g.port .incIn
        | .pzOut => ivOddId st k 10⟩ := rfl

/-- Definitional equation for `ivZDec`. -/
theorem ivZDec_eq (st k : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    ivZDec st k g =
      ⟨0, fun
        | .incIn => ivOddId st k 16
        | .incOut => ivOddId st k 17
        | .decNZIn => ivOddId st k 18
        | .decNZOut => ivOddId st k 19
        | .pzIn => 2 * g.port .decNZIn
        | .pzOut => ivOddId st k 11⟩ := rfl

/-- Definitional equation for `mkIvCoreGads`. -/
theorem mkIvCoreGads_eq (a b c d st k : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    mkIvCoreGads a b c d st k g =
      [ivG0 a b c d st k g, ivG1 st k a b c d g, ivZInc st k g, ivZDec st k g] := rfl

/-- Definitional equation for `ivDGad`. -/
theorem ivDGad_eq (a b c d st : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) (k pos : ℕ) :
    ivDGad a b c d st g k pos =
      ⟨0, fun
        | .incIn => ivStepIn a b c d st k pos
        | .incOut => ivOddId st k (20 + 12 * pos + 0)
        | .decNZIn => ivOddId st k (20 + 12 * pos + 1)
        | .decNZOut => ivOddId st k (20 + 12 * pos + 2)
        | .pzIn => ivOddId st k (20 + 12 * pos + 3)
        | .pzOut => ivStepOut a b c d st g k pos⟩ := rfl

/-- Definitional equation for `ivXGad`. -/
theorem ivXGad_eq (a b c d st k pos : ℕ) :
    ivXGad a b c d st k pos =
      ⟨0, fun
        | .incIn => ivOddId st k (20 + 12 * pos + 6)
        | .incOut => ivOddId st k (20 + 12 * pos + 6)
        | .decNZIn => ivOddId st k (20 + 12 * pos + 7)
        | .decNZOut => ivOddId st k (20 + 12 * pos + 7)
        | .pzIn => ivOddId st k (20 + 12 * pos + 5)
        | .pzOut => (ivStepShared a b c d st k pos).1⟩ := rfl

/-- Definitional equation for `ivYGad`. -/
theorem ivYGad_eq (st k pos : ℕ) :
    ivYGad st k pos =
      ⟨0, fun
        | .incIn => ivOddId st k (20 + 12 * pos + 9)
        | .incOut => ivOddId st k (20 + 12 * pos + 9)
        | .decNZIn => ivOddId st k (20 + 12 * pos + 10)
        | .decNZOut => ivOddId st k (20 + 12 * pos + 10)
        | .pzIn => ivOddId st k (20 + 12 * pos + 8)
        | .pzOut => ivOddId st k (20 + 12 * pos + 1)⟩ := rfl

/-- Definitional equation for `mkIvStepEdges`. -/
theorem mkIvStepEdges_eq (a b c d st k pos : ℕ) :
    mkIvStepEdges a b c d st k pos =
      let sh := ivStepShared a b c d st k pos
      let sIn := ivStepIn a b c d st k pos
      let incOut := ivOddId st k (20 + 12 * pos + 0)
      let decIn := ivOddId st k (20 + 12 * pos + 1)
      let decOut := ivOddId st k (20 + 12 * pos + 2)
      let pzIn := ivOddId st k (20 + 12 * pos + 3)
      let xIn := ivOddId st k (20 + 12 * pos + 5)
      let yIn := ivOddId st k (20 + 12 * pos + 8)
      [(incOut, sIn), (incOut, xIn), (sh.2, decIn), (decOut, yIn), (decOut, pzIn)] := rfl

/-- Definitional equation for `mkIvBlockGads`. -/
theorem mkIvBlockGads_eq (a b c d k : ℕ) (g : GadgetInst ℕ IncDecNZPZLoc) :
    mkIvBlockGads a b c d k g =
      let M := a * c * d + b * c * d + (a * b * d + a * b * c)
      let st := 20 + 12 * M
      mkIvCoreGads a b c d st k g ++
        ((List.range M).map (mkIvStepGads a b c d st g k)).flatten := rfl

/-- Definitional equation for `mkIvBlockEdges`. -/
theorem mkIvBlockEdges_eq (a b c d k : ℕ) :
    mkIvBlockEdges a b c d k =
      let M := a * c * d + b * c * d + (a * b * d + a * b * c)
      let st := 20 + 12 * M
      ((List.range M).map (mkIvStepEdges a b c d st k)).flatten := rfl

/-- Definitional equation for `compileDecNZPZToInterval`. -/
theorem compileDecNZPZToInterval_eq (a b c d : ℕ)
    (prob : ReachProblem ℕ IncDecNZPZLoc) :
    compileDecNZPZToInterval a b c d prob =
      let K := prob.system.gadgets.length
      let gads := ((List.range K).map fun k =>
        mkIvBlockGads a b c d k (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩)).flatten
      let baseEdges := prob.system.edges.map fun e => (2 * e.1, 2 * e.2)
      let repEdges := ((List.range K).map fun k => mkIvBlockEdges a b c d k).flatten
      { system := { gadgets := gads, edges := baseEdges ++ repEdges }
        start := 2 * prob.start
        goal := 2 * prob.goal } := rfl

private theorem mkIvStepGads_len (a b c d st g k pos) :
    (mkIvStepGads a b c d st g k pos).length = 3 := rfl

private theorem mkIvBlockGads_len (a b c d k g) :
    let M := a * c * d + b * c * d + (a * b * d + a * b * c)
    (mkIvBlockGads a b c d k g).length = 4 + 3 * M := by
  intro M
  simp only [mkIvBlockGads, List.length_append]
  have aux : ∀ n : ℕ, ((List.range n).map (mkIvStepGads a b c d (20 + 12 * M) g k)).flatten.length =
      3 * n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
        List.map_singleton, List.flatten_singleton, mkIvStepGads_len]
      omega
  rw [aux M]; rfl

theorem compileIv_gadget_at (a b c d : ℕ) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {idx : ℕ} {gd : GadgetInst ℕ IncDecNZPZLoc} :
    (compileDecNZPZToInterval a b c d prob).system.gadgets[idx]? = some gd ↔
      let M := a * c * d + b * c * d + (a * b * d + a * b * c)
      let st := 20 + 12 * M
      let blk := 4 + 3 * M
      ∃ k < prob.system.gadgets.length, ∃ g, prob.system.gadgets[k]? = some g ∧
        ((idx = blk * k ∧ gd = ivG0 a b c d st k g) ∨
         (idx = blk * k + 1 ∧ gd = ivG1 st k a b c d g) ∨
         (idx = blk * k + 2 ∧ gd = ivZInc st k g) ∨
         (idx = blk * k + 3 ∧ gd = ivZDec st k g) ∨
         (∃ pos < M,
           (idx = blk * k + (4 + 3 * pos) ∧ gd = ivDGad a b c d st g k pos) ∨
           (idx = blk * k + (4 + 3 * pos + 1) ∧ gd = ivXGad a b c d st k pos) ∨
           (idx = blk * k + (4 + 3 * pos + 2) ∧ gd = ivYGad st k pos))) := by
  let K := prob.system.gadgets.length
  let M := a * c * d + b * c * d + (a * b * d + a * b * c)
  let st := 20 + 12 * M
  let blk := 4 + 3 * M
  have hprefix : ∀ (n : ℕ), ((List.range n).map fun j =>
      mkIvBlockGads a b c d j (prob.system.gadgets[j]?.getD ⟨0, fun _ => 0⟩)).flatten.length =
      blk * n := by
    intro n; induction n with
    | zero => simp [blk]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
        List.map_singleton, List.flatten_singleton, mkIvBlockGads_len]
      dsimp [blk]; ring
  have hflatIdx : ∀ {k : ℕ} (hk : k < K) (off : ℕ) (hoff : off < blk),
      (compileDecNZPZToInterval a b c d prob).system.gadgets[blk * k + off]? =
        (mkIvBlockGads a b c d k (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩))[off]? := by
    intro k hk off hoff
    dsimp [compileDecNZPZToInterval]
    have hsplit : List.range K = List.range k ++ [k] ++ (List.range K).drop (k + 1) := by
      have h1 := List.take_append_drop (k + 1) (List.range K)
      rw [List.take_range, min_eq_left (by omega : k + 1 ≤ K), List.range_succ] at h1
      exact h1.symm
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [List.getElem?_append_right (by rw [hprefix k]; exact Nat.le_add_right _ _),
      hprefix k, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [mkIvBlockGads_len]; exact hoff)]
  have hstepIdx : ∀ (g : GadgetInst ℕ IncDecNZPZLoc) (k pos : ℕ) (hp : pos < M),
      ((List.range M).map (mkIvStepGads a b c d st g k)).flatten[3 * pos]? =
        some (ivDGad a b c d st g k pos) ∧
      ((List.range M).map (mkIvStepGads a b c d st g k)).flatten[3 * pos + 1]? =
        some (ivXGad a b c d st k pos) ∧
      ((List.range M).map (mkIvStepGads a b c d st g k)).flatten[3 * pos + 2]? =
        some (ivYGad st k pos) := by
    intro g k pos hp
    have hp0 : ∀ n, ((List.range n).map (mkIvStepGads a b c d st g k)).flatten.length = 3 * n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
          List.map_singleton, List.flatten_singleton, mkIvStepGads_len]; omega
    have hsplit : List.range M = List.range pos ++ [pos] ++ (List.range M).drop (pos + 1) := by
      have h1 := List.take_append_drop (pos + 1) (List.range M)
      rw [List.take_range, min_eq_left (by omega : pos + 1 ≤ M), List.range_succ] at h1
      exact h1.symm
    have hflat_eq : ((List.range M).map (mkIvStepGads a b c d st g k)).flatten =
        ((List.range pos).map (mkIvStepGads a b c d st g k)).flatten ++
          (mkIvStepGads a b c d st g k pos ++
            ((List.range M).drop (pos + 1) |>.map (mkIvStepGads a b c d st g k)).flatten) := by
      conv_lhs => rw [hsplit]
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [hflat_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (by rw [hp0]), hp0, Nat.sub_self,
        List.getElem?_append_left (by simp [mkIvStepGads_len])]
      rfl
    · rw [List.getElem?_append_right (by rw [hp0]; omega), hp0,
        show 3 * pos + 1 - 3 * pos = 1 by omega,
        List.getElem?_append_left (by simp [mkIvStepGads_len])]
      rfl
    · rw [List.getElem?_append_right (by rw [hp0]; omega), hp0,
        show 3 * pos + 2 - 3 * pos = 2 by omega,
        List.getElem?_append_left (by simp [mkIvStepGads_len])]
      rfl
  constructor
  · intro hget
    have hlt : idx < blk * K := by
      rw [← hprefix K]; exact (List.getElem?_eq_some_iff.1 hget).1
    have hblk_pos : 0 < blk := by omega
    let k := idx / blk
    let off := idx % blk
    have hk : k < K := Nat.div_lt_of_lt_mul hlt
    have hoff : off < blk := Nat.mod_lt _ hblk_pos
    have hidx : idx = blk * k + off := (Nat.div_add_mod idx blk).symm
    rw [hidx, hflatIdx hk off hoff] at hget
    let g := prob.system.gadgets[k]
    have hgk : prob.system.gadgets[k]? = some g := List.getElem?_eq_getElem hk
    have hgd : (mkIvBlockGads a b c d k g)[off]? = some gd := by
      simpa [hgk] using hget
    refine ⟨k, hk, g, hgk, ?_⟩
    rcases Nat.lt_trichotomy off 4 with ho4 | h4 | ho4
    · have : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 := by omega
      rcases this with h0 | h1 | h2 | h3 <;> [left; right; right; right]
      · exact ⟨by dsimp [blk, M] at *; omega,
          by simp [mkIvBlockGads, mkIvCoreGads, h0] at hgd; exact hgd.symm⟩
      · left; exact ⟨by dsimp [blk, M] at *; omega,
          by simp [mkIvBlockGads, mkIvCoreGads, h1] at hgd; exact hgd.symm⟩
      · right; left
        exact ⟨by dsimp [blk, M] at *; omega,
          by simp [mkIvBlockGads, mkIvCoreGads, h2] at hgd; exact hgd.symm⟩
      · right; right; left
        exact ⟨by dsimp [blk, M] at *; omega,
          by simp [mkIvBlockGads, mkIvCoreGads, h3] at hgd; exact hgd.symm⟩
    · rw [mkIvBlockGads, List.getElem?_append_right (by rw [h4]; dsimp [mkIvCoreGads]; omega)]
        at hgd
      simp only [mkIvCoreGads, List.length_cons, List.length_nil, h4, Nat.sub_self] at hgd
      have hpos : 0 < M := by omega
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨0, hpos, Or.inl ⟨by dsimp [blk, M] at *; omega, ?_⟩⟩)))
      have hs := (hstepIdx g k 0 hpos).1
      rw [Nat.mul_zero] at hs
      rw [hs] at hgd; cases hgd; rfl
    · have ho_ge : 4 ≤ off := by omega
      rw [mkIvBlockGads, List.getElem?_append_right (by dsimp [mkIvCoreGads]; exact ho_ge)] at hgd
      simp only [mkIvCoreGads, List.length_cons, List.length_nil] at hgd
      let pos := (off - 4) / 3
      have hpos : pos < M := by omega
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pos, hpos, ?_⟩)))
      have hs := hstepIdx g k pos hpos
      have hm3 : (off - 4) % 3 = 0 ∨ (off - 4) % 3 = 1 ∨ (off - 4) % 3 = 2 := by omega
      rcases hm3 with hrem | hrem | hrem
      · left
        refine ⟨by dsimp [blk, M] at *; omega, ?_⟩
        rw [show off - 4 = 3 * pos by omega, hs.1] at hgd; cases hgd; rfl
      · right; left
        refine ⟨by dsimp [blk, M] at *; omega, ?_⟩
        rw [show off - 4 = 3 * pos + 1 by omega, hs.2.1] at hgd; cases hgd; rfl
      · right; right
        refine ⟨by dsimp [blk, M] at *; omega, ?_⟩
        rw [show off - 4 = 3 * pos + 2 by omega, hs.2.2] at hgd; cases hgd; rfl
  · rintro ⟨k, hk, g, hgk, hcase⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨pos, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [← Nat.add_zero (blk * k), hflatIdx hk 0 (by omega), hgk]; rfl
    · rw [hflatIdx hk 1 (by omega), hgk]; rfl
    · rw [hflatIdx hk 2 (by omega), hgk]; rfl
    · rw [hflatIdx hk 3 (by omega), hgk]; rfl
    · rw [hflatIdx hk (4 + 3 * pos) (by omega), hgk]
      simp only [Option.getD_some]
      rw [mkIvBlockGads, List.getElem?_append_right (by dsimp [mkIvCoreGads]; omega)]
      simp only [mkIvCoreGads, List.length_cons, List.length_nil,
        show 4 + 3 * pos - 4 = 3 * pos by omega]
      exact (hstepIdx g k pos hp).1
    · rw [hflatIdx hk (4 + 3 * pos + 1) (by omega), hgk]
      simp only [Option.getD_some]
      rw [mkIvBlockGads, List.getElem?_append_right (by dsimp [mkIvCoreGads]; omega)]
      simp only [mkIvCoreGads, List.length_cons, List.length_nil,
        show 4 + 3 * pos + 1 - 4 = 3 * pos + 1 by omega]
      exact (hstepIdx g k pos hp).2.1
    · rw [hflatIdx hk (4 + 3 * pos + 2) (by omega), hgk]
      simp only [Option.getD_some]
      rw [mkIvBlockGads, List.getElem?_append_right (by dsimp [mkIvCoreGads]; omega)]
      simp only [mkIvCoreGads, List.length_cons, List.length_nil,
        show 4 + 3 * pos + 2 - 4 = 3 * pos + 2 by omega]
      exact (hstepIdx g k pos hp).2.2

/-- Edge membership characterization for `compileDecNZPZToInterval`. -/
theorem compileIv_mem_edges (a b c d : ℕ) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {u v : ℕ} :
    (u, v) ∈ (compileDecNZPZToInterval a b c d prob).system.edges ↔
      (∃ u0 v0, (u0, v0) ∈ prob.system.edges ∧ u = 2 * u0 ∧ v = 2 * v0) ∨
      (∃ k < prob.system.gadgets.length,
        ∃ pos < a * c * d + b * c * d + (a * b * d + a * b * c),
          (u, v) ∈ mkIvStepEdges a b c d
            (20 + 12 * (a * c * d + b * c * d + (a * b * d + a * b * c))) k pos) := by
  simp only [compileDecNZPZToInterval, List.mem_append]
  constructor
  · rintro (h1 | h2)
    · rw [List.mem_map] at h1
      obtain ⟨⟨u0, v0⟩, hm, heq⟩ := h1
      obtain ⟨hu, hv⟩ := Prod.ext_iff.1 heq
      exact Or.inl ⟨u0, v0, hm, hu.symm, hv.symm⟩
    · rw [List.mem_flatten] at h2
      obtain ⟨l, hl, hm⟩ := h2
      rw [List.mem_map] at hl
      obtain ⟨k, hk, rfl⟩ := hl
      rw [List.mem_range] at hk
      dsimp [mkIvBlockEdges] at hm
      rw [List.mem_flatten] at hm
      obtain ⟨l2, hl2, hm2⟩ := hm
      rw [List.mem_map] at hl2
      obtain ⟨pos, hp, rfl⟩ := hl2
      rw [List.mem_range] at hp
      exact Or.inr ⟨k, hk, pos, hp, hm2⟩
  · rintro (⟨u0, v0, hm, rfl, rfl⟩ | ⟨k, hk, pos, hp, hm⟩)
    · exact Or.inl (List.mem_map.2 ⟨(u0, v0), hm, rfl⟩)
    · apply Or.inr
      rw [List.mem_flatten]
      refine ⟨mkIvBlockEdges a b c d k, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, ?_⟩
      dsimp [mkIvBlockEdges]
      rw [List.mem_flatten]
      exact ⟨_, List.mem_map.2 ⟨pos, List.mem_range.2 hp, rfl⟩, hm⟩

/-- Completeness for `compileDecNZPZToInterval`: any valid `Inc-DecNZ-PZ` reachability trace
lifts to a valid `Inc[a,b]-DecNZ[c,d]-PZ` reachability trace. -/
theorem compileDecNZPZToInterval_complete (a b c d : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (prob : ReachProblem ℕ IncDecNZPZLoc) :
    GadgetReach incDecNZPZ prob →
      GadgetReach (incDecNZPZInterval a b c d) (compileDecNZPZToInterval a b c d prob) := by
  rintro ⟨sfin, hreach⟩
  let sys := (compileDecNZPZToInterval a b c d prob).system
  let M0I := a * c * d
  let M1I := b * c * d
  let mI := M0I + M1I
  let M0D := a * b * d
  let M1D := a * b * c
  let M := mI + (M0D + M1D)
  let st := 20 + 12 * M
  let blk := 4 + 3 * M
  let sc := a * b * c * d
  let liftVec (s : List ℕ) : List ℕ :=
    ((List.range prob.system.gadgets.length).map fun k =>
      (sc * s.getD k 0) :: (sc * s.getD k 0) :: List.replicate (2 + 3 * M) 0).flatten
  have hliftVec_len : ∀ s : List ℕ, (liftVec s).length = blk * prob.system.gadgets.length := by
    intro s
    dsimp [liftVec]
    have aux : ∀ n : ℕ, ((List.range n).map fun k =>
        (sc * s.getD k 0) :: (sc * s.getD k 0) :: List.replicate (2 + 3 * M) 0).flatten.length =
        blk * n := by
      intro n; induction n with
      | zero => simp [blk]
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
          List.map_singleton, List.flatten_singleton, List.length_cons, List.length_cons,
          List.length_replicate]
        dsimp [blk]; ring
    exact aux _
  have hliftVec_get : ∀ s k off (hk : k < prob.system.gadgets.length) (hoff : off < blk),
      (liftVec s)[blk * k + off]? =
        (((sc * s.getD k 0) :: (sc * s.getD k 0) :: List.replicate (2 + 3 * M) 0)[off]?) := by
    intro s k off hk hoff
    dsimp [liftVec]
    have hsplit : List.range prob.system.gadgets.length =
        List.range k ++ [k] ++ (List.range prob.system.gadgets.length).drop (k + 1) := by
      have h1 := List.take_append_drop (k + 1) (List.range prob.system.gadgets.length)
      rw [List.take_range, min_eq_left (by omega), List.range_succ] at h1
      exact h1.symm
    conv_lhs => rw [hsplit]
    have hp : ∀ n : ℕ, ((List.range n).map fun j =>
        (sc * s.getD j 0) :: (sc * s.getD j 0) :: List.replicate (2 + 3 * M) 0).flatten.length =
        blk * n := by
      intro n; induction n with
      | zero => simp [blk]
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
          List.map_singleton, List.flatten_singleton, List.length_cons, List.length_cons,
          List.length_replicate]
        dsimp [blk]; ring
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [List.getElem?_append_right (by rw [hp k]; exact Nat.le_add_right _ _), hp k,
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        dsimp [blk] at hoff; simp only [List.length_cons, List.length_replicate]; omega)]
  have hliftVec_set : ∀ (s : List ℕ) (k : ℕ) (v : ℕ),
      k < prob.system.gadgets.length →
      s.length = prob.system.gadgets.length →
      liftVec (s.set k v) =
        ((liftVec s).set (blk * k) (sc * v)).set (blk * k + 1) (sc * v) := by
    intro s k v hk hlen
    apply List.ext_getElem
    · simp [hliftVec_len]
    · intro idx h1 h2
      have h1' := h1
      rw [hliftVec_len] at h1
      have hblk_pos : 0 < blk := by omega
      let k' := idx / blk
      let off' := idx % blk
      have hk' : k' < prob.system.gadgets.length := Nat.div_lt_of_lt_mul h1
      have hoff' : off' < blk := Nat.mod_lt _ hblk_pos
      have hidx : idx = blk * k' + off' := (Nat.div_add_mod idx blk).symm
      have hL : (liftVec (s.set k v))[blk * k' + off']? =
          some (liftVec (s.set k v))[idx] := by
        conv_lhs => rw [← hidx]
        exact List.getElem?_eq_getElem h1'
      rw [hliftVec_get (s.set k v) k' off' hk' hoff'] at hL
      have hR : (((liftVec s).set (blk * k) (sc * v)).set (blk * k + 1) (sc * v))[idx]? =
          some (((liftVec s).set (blk * k) (sc * v)).set (blk * k + 1) (sc * v))[idx] :=
        List.getElem?_eq_getElem h2
      by_cases hkk : k' = k
      · subst hkk
        rcases Nat.lt_trichotomy off' 1 with h0 | h1_eq | hge2
        · have h0' : off' = 0 := by omega
          conv at hR => lhs; simp only [hidx, h0', Nat.add_zero]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self
            (by rw [hliftVec_len]; omega)] at hR
          rw [h0', list_getD_set_eq (by rw [hlen]; exact hk)] at hL
          exact Option.some.inj (hL.symm.trans hR)
        · conv at hR => lhs; rw [hidx, h1_eq]
          rw [List.getElem?_set_self
            (by rw [List.length_set, hliftVec_len]; omega)] at hR
          rw [h1_eq, list_getD_set_eq (by rw [hlen]; exact hk)] at hL
          exact Option.some.inj (hL.symm.trans hR)
        · conv at hR => lhs; rw [hidx]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            hliftVec_get s k' off' hk' hoff'] at hR
          have ho : 2 ≤ off' := by omega
          rcases off' with _ | _ | m
          · omega
          · omega
          · simp only [List.getElem?_cons_succ] at hL hR
            exact Option.some.inj (hL.symm.trans hR)
      · have hne0 : blk * k ≠ idx := by
          intro heq
          have : k = idx / blk := by
            rw [← heq, Nat.mul_comm, Nat.mul_div_cancel _ hblk_pos]
          exact hkk this.symm
        have hne1 : blk * k + 1 ≠ idx := by
          intro heq
          have : k = idx / blk := by
            rw [← heq, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt (by omega : 1 < blk),
              Nat.add_zero]
          exact hkk this.symm
        rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne0] at hR
        conv at hR => lhs; rw [hidx]
        rw [hliftVec_get s k' off' hk' hoff'] at hR
        rw [list_getD_set_ne (Ne.symm hkk)] at hL
        exact Option.some.inj (hL.symm.trans hR)
  have hGad : ∀ {s : List ℕ} {k : ℕ} {gd : GadgetInst ℕ IncDecNZPZLoc}
      {p₁ p₂ : IncDecNZPZLoc} {q r : ℕ},
      sys.gadgets[k]? = some gd → s[k]? = some q →
      incDecNZPZInterval a b c d q p₁ p₂ r →
      SysReaches (incDecNZPZInterval a b c d) sys ⟨s, gd.port p₁⟩ ⟨s.set k r, gd.port p₂⟩ :=
    fun hg hs htr => Relation.ReflTransGen.single (SystemStep.gadget hg hs htr)
  have hRepStep : ∀ {s : List ℕ} (g : GadgetInst ℕ IncDecNZPZLoc) (k pos : ℕ)
      (idxG : ℕ) (pIn pOut : IncDecNZPZLoc) (q0 q1 : ℕ),
      prob.system.gadgets[k]? = some g →
      pos < M →
      idxG < blk * k + 4 →
      sys.gadgets[idxG]?.elim False (fun gd =>
        gd.port pIn = (ivStepShared a b c d st k pos).1 ∧
        gd.port pOut = (ivStepShared a b c d st k pos).2) →
      s[idxG]? = some q0 →
      s[blk * k + (4 + 3 * pos)]? = some 0 →
      s[blk * k + (4 + 3 * pos + 1)]? = some 0 →
      s[blk * k + (4 + 3 * pos + 2)]? = some 0 →
      incDecNZPZInterval a b c d q0 pIn pOut q1 →
      SysReaches (incDecNZPZInterval a b c d) sys
        ⟨s, ivStepIn a b c d st k pos⟩
        ⟨s.set idxG q1, ivStepOut a b c d st g k pos⟩ := by
    intro s g k pos idxG pIn pOut q0 q1 hgk hp hidxG hgdPorts hsq0 hD hX hY htr
    have hk_lt : k < prob.system.gadgets.length := (List.getElem?_eq_some_iff.1 hgk).1
    cases hgd : sys.gadgets[idxG]? with
    | none => simp [hgd] at hgdPorts
    | some gdG =>
      rw [hgd] at hgdPorts
      dsimp at hgdPorts
      rcases hgdPorts with ⟨hpIn, hpOut⟩
      have hD_gad : sys.gadgets[blk * k + (4 + 3 * pos)]? =
          some (ivDGad a b c d st g k pos) :=
        (compileIv_gadget_at a b c d prob).2
          ⟨k, hk_lt, g, hgk, Or.inr (Or.inr (Or.inr (Or.inr ⟨pos, hp, Or.inl ⟨rfl, rfl⟩⟩)))⟩
      have hX_gad : sys.gadgets[blk * k + (4 + 3 * pos + 1)]? =
          some (ivXGad a b c d st k pos) :=
        (compileIv_gadget_at a b c d prob).2
          ⟨k, hk_lt, g, hgk, Or.inr (Or.inr (Or.inr (Or.inr
            ⟨pos, hp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))⟩
      have hY_gad : sys.gadgets[blk * k + (4 + 3 * pos + 2)]? =
          some (ivYGad st k pos) :=
        (compileIv_gadget_at a b c d prob).2
          ⟨k, hk_lt, g, hgk, Or.inr (Or.inr (Or.inr (Or.inr
            ⟨pos, hp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)))⟩
      have hMem : ∀ e ∈ mkIvStepEdges a b c d st k pos, e ∈ sys.edges := fun e he =>
        (compileIv_mem_edges a b c d prob).2 (Or.inr ⟨k, hk_lt, pos, hp, he⟩)
      let idxD := blk * k + (4 + 3 * pos)
      let idxX := blk * k + (4 + 3 * pos + 1)
      let idxY := blk * k + (4 + 3 * pos + 2)
      have hIncLoop : ∀ t : ℕ,
          SysReaches (incDecNZPZInterval a b c d) sys
            ⟨s, ivStepIn a b c d st k pos⟩
            ⟨s.set idxD (t * a),
              if t = 0 then ivStepIn a b c d st k pos else ivOddId st k (20 + 12 * pos + 0)⟩ := by
        intro t; induction t with
        | zero =>
          rw [Nat.zero_mul, iv_list_set_eq_self hD]
          exact Relation.ReflTransGen.refl
        | succ t ih =>
          have ih' : SysReaches (incDecNZPZInterval a b c d) sys
              ⟨s, ivStepIn a b c d st k pos⟩
              ⟨s.set idxD (t * a), ivStepIn a b c d st k pos⟩ := by
            cases t with
            | zero => exact ih
            | succ t' =>
              refine ih.trans (Relation.ReflTransGen.single (SystemStep.wireFwd ?_))
              exact hMem _ (by simp [mkIvStepEdges])
          refine ih'.trans ?_
          have hs1 : (s.set idxD (t * a))[idxD]? = some (t * a) :=
            List.getElem?_set_self (List.getElem?_eq_some_iff.1 hD).1
          have hg1 := hGad hD_gad hs1 (incDecNZPZInterval.inc (t * a) a le_rfl hab)
          dsimp [ivDGad] at hg1
          rw [List.set_set, show t * a + a = (t + 1) * a by ring] at hg1
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          exact hg1
      have hToE0 : SysReaches (incDecNZPZInterval a b c d) sys
          ⟨s, ivStepIn a b c d st k pos⟩
          ⟨s.set idxD (c * a), (ivStepShared a b c d st k pos).1⟩ := by
        have hl := hIncLoop c
        simp only [hc.ne', ↓reduceIte] at hl
        refine hl.trans ((Relation.ReflTransGen.single
          (SystemStep.wireFwd (v := ivOddId st k (20 + 12 * pos + 5)) ?_)).trans ?_)
        · exact hMem _ (by simp [mkIvStepEdges])
        · have hsX : (s.set idxD (c * a))[idxX]? = some 0 := by
            rw [List.getElem?_set_ne (by omega)]; exact hX
          have hgX := hGad hX_gad hsX (incDecNZPZInterval.pz (a := a) (b := b) (c := c) (d := d))
          rw [iv_list_set_eq_self hsX] at hgX
          dsimp [ivXGad] at hgX
          exact hgX
      have hThruG : SysReaches (incDecNZPZInterval a b c d) sys
          ⟨s.set idxD (c * a), (ivStepShared a b c d st k pos).1⟩
          ⟨(s.set idxG q1).set idxD (a * c), (ivStepShared a b c d st k pos).2⟩ := by
        have hsG : (s.set idxD (c * a))[idxG]? = some q0 := by
          rw [List.getElem?_set_ne (by omega)]; exact hsq0
        have hgG := hGad hgd hsG htr
        rw [hpIn, hpOut, List.set_comm _ _ (by omega : idxD ≠ idxG)] at hgG
        have hca : c * a = a * c := Nat.mul_comm c a
        rwa [← hca]
      have hDecLoop : ∀ t : ℕ, t ≤ a →
          SysReaches (incDecNZPZInterval a b c d) sys
            ⟨(s.set idxG q1).set idxD (a * c), ivOddId st k (20 + 12 * pos + 1)⟩
            ⟨(s.set idxG q1).set idxD ((a - t) * c),
              if t = 0 then ivOddId st k (20 + 12 * pos + 1)
              else ivOddId st k (20 + 12 * pos + 2)⟩ := by
        intro t hta; induction t with
        | zero => simp only [tsub_zero, ↓reduceIte]; exact Relation.ReflTransGen.refl
        | succ t ih =>
          have ih' : SysReaches (incDecNZPZInterval a b c d) sys
              ⟨(s.set idxG q1).set idxD (a * c), ivOddId st k (20 + 12 * pos + 1)⟩
              ⟨(s.set idxG q1).set idxD ((a - t) * c), ivOddId st k (20 + 12 * pos + 1)⟩ := by
            have iht := ih (by omega)
            cases t with
            | zero => exact iht
            | succ t' =>
              refine iht.trans ((Relation.ReflTransGen.single
                (SystemStep.wireFwd (v := ivOddId st k (20 + 12 * pos + 8)) ?_)).trans ?_)
              · exact hMem _ (by simp [mkIvStepEdges])
              · have hsY : ((s.set idxG q1).set idxD ((a - (t' + 1)) * c))[idxY]? = some 0 := by
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hY
                have hgY := hGad hY_gad hsY
                  (incDecNZPZInterval.pz (a := a) (b := b) (c := c) (d := d))
                rw [iv_list_set_eq_self hsY] at hgY
                dsimp [ivYGad] at hgY
                exact hgY
          refine ih'.trans ?_
          have hD' : (s.set idxG q1)[idxD]? = some 0 := by
            rw [List.getElem?_set_ne (by omega)]; exact hD
          have hs1 : ((s.set idxG q1).set idxD ((a - t) * c))[idxD]? = some ((a - t) * c) :=
            List.getElem?_set_self (List.getElem?_eq_some_iff.1 hD').1
          have hsub : c ≤ (a - t) * c := by
            have h1 : 1 ≤ a - t := by omega
            calc c = 1 * c := (Nat.one_mul c).symm
              _ ≤ (a - t) * c := Nat.mul_le_mul_right c h1
          have hg1 := hGad hD_gad hs1 (incDecNZPZInterval.decNZ ((a - t) * c) c le_rfl hcd hsub)
          dsimp [ivDGad] at hg1
          have harith : (a - t) * c - c = (a - (t + 1)) * c := by
            have : a - t = (a - (t + 1)) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
          rw [List.set_set, harith] at hg1
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          exact hg1
      have hFromE1 : SysReaches (incDecNZPZInterval a b c d) sys
          ⟨(s.set idxG q1).set idxD (a * c), (ivStepShared a b c d st k pos).2⟩
          ⟨s.set idxG q1, ivStepOut a b c d st g k pos⟩ := by
        refine (Relation.ReflTransGen.single
          (SystemStep.wireFwd (v := ivOddId st k (20 + 12 * pos + 1)) ?_)).trans ?_
        · exact hMem _ (by simp [mkIvStepEdges])
        · have hl := hDecLoop a le_rfl
          simp only [ha.ne', Nat.sub_self, Nat.zero_mul, ↓reduceIte] at hl
          refine hl.trans ((Relation.ReflTransGen.single
            (SystemStep.wireFwd (v := ivOddId st k (20 + 12 * pos + 3)) ?_)).trans ?_)
          · exact hMem _ (by simp [mkIvStepEdges])
          · have hD' : (s.set idxG q1)[idxD]? = some 0 := by
              rw [List.getElem?_set_ne (by omega)]; exact hD
            have hs1 : ((s.set idxG q1).set idxD 0)[idxD]? = some 0 :=
              List.getElem?_set_self (List.getElem?_eq_some_iff.1 hD').1
            have hgP := hGad hD_gad hs1 (incDecNZPZInterval.pz (a := a) (b := b) (c := c) (d := d))
            dsimp [ivDGad] at hgP
            rw [List.set_set, iv_list_set_eq_self hD'] at hgP
            rwa [iv_list_set_eq_self hD']
      exact hToE0.trans (hThruG.trans hFromE1)
  -- Build exact reachability simulation for each `SystemStep incDecNZPZ`
  have stepSim : ∀ (s1 s2 : List ℕ) (v1 v2 : ℕ),
      s1.length = prob.system.gadgets.length →
      SystemStep incDecNZPZ prob.system ⟨s1, v1⟩ ⟨s2, v2⟩ →
      SysReaches (incDecNZPZInterval a b c d) sys ⟨liftVec s1, 2 * v1⟩ ⟨liftVec s2, 2 * v2⟩ := by
    intro s1 s2 v1 v2 hlen hst
    cases hst with
    | wireFwd hm =>
      exact Relation.ReflTransGen.single
        (SystemStep.wireFwd ((compileIv_mem_edges a b c d prob).2 (Or.inl ⟨v1, v2, hm, rfl, rfl⟩)))
    | wireBwd hm =>
      exact Relation.ReflTransGen.single
        (SystemStep.wireBwd ((compileIv_mem_edges a b c d prob).2 (Or.inl ⟨v2, v1, hm, rfl, rfl⟩)))
    | @gadget _ k g aLoc bLoc q r hgk hsk hG =>
      have hk_lt : k < prob.system.gadgets.length := (List.getElem?_eq_some_iff.1 hgk).1
      have hG0_gad : sys.gadgets[blk * k]? = some (ivG0 a b c d st k g) :=
        (compileIv_gadget_at a b c d prob).2 ⟨k, hk_lt, g, hgk, Or.inl ⟨rfl, rfl⟩⟩
      have hG1_gad : sys.gadgets[blk * k + 1]? = some (ivG1 st k a b c d g) :=
        (compileIv_gadget_at a b c d prob).2 ⟨k, hk_lt, g, hgk, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      have hZI_gad : sys.gadgets[blk * k + 2]? = some (ivZInc st k g) :=
        (compileIv_gadget_at a b c d prob).2 ⟨k, hk_lt, g, hgk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      have hZD_gad : sys.gadgets[blk * k + 3]? = some (ivZDec st k g) :=
        (compileIv_gadget_at a b c d prob).2
          ⟨k, hk_lt, g, hgk, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      have hq_eq : s1.getD k 0 = q := by rw [List.getD_eq_getElem?_getD, hsk]; rfl
      have h0_val : (liftVec s1)[blk * k]? = some (sc * q) := by
        have h := hliftVec_get s1 k 0 hk_lt (by omega)
        simp only [Nat.add_zero] at h
        rw [h, hq_eq]; rfl
      have h1_val : (liftVec s1)[blk * k + 1]? = some (sc * q) := by
        have h := hliftVec_get s1 k 1 hk_lt (by omega)
        rw [h, hq_eq]; rfl
      have hStepRep_DXY : ∀ pos < M,
          (liftVec s1)[blk * k + (4 + 3 * pos)]? = some 0 ∧
          (liftVec s1)[blk * k + (4 + 3 * pos + 1)]? = some 0 ∧
          (liftVec s1)[blk * k + (4 + 3 * pos + 2)]? = some 0 := by
        intro pos hp
        refine ⟨?_, ?_, ?_⟩
        · have h := hliftVec_get s1 k (4 + 3 * pos) hk_lt (by omega)
          rw [h, show 4 + 3 * pos = (2 + 3 * pos) + 1 + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_replicate]
          simp only [show 2 + 3 * pos < 2 + 3 * M by omega, ↓reduceIte]
        · have h := hliftVec_get s1 k (4 + 3 * pos + 1) hk_lt (by omega)
          rw [h, show 4 + 3 * pos + 1 = (2 + 3 * pos + 1) + 1 + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_replicate]
          simp only [show 2 + 3 * pos + 1 < 2 + 3 * M by omega, ↓reduceIte]
        · have h := hliftVec_get s1 k (4 + 3 * pos + 2) hk_lt (by omega)
          rw [h, show 4 + 3 * pos + 2 = (2 + 3 * pos + 2) + 1 + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_replicate]
          simp only [show 2 + 3 * pos + 2 < 2 + 3 * M by omega, ↓reduceIte]
      have hM0I_pos : 1 ≤ M0I := Nat.mul_pos (Nat.mul_pos ha hc) (by omega)
      have hM1I_pos : 1 ≤ M1I := Nat.mul_pos (Nat.mul_pos (by omega) hc) (by omega)
      have hM0D_pos : 1 ≤ M0D := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
      have hM1D_pos : 1 ≤ M1D := Nat.mul_pos (Nat.mul_pos ha (by omega)) hc
      cases hG with
      | inc q =>
        -- `Z_inc.pz` (`0 -> 0`) then `M0I` steps of `G0.inc (+b)` then `M1I` steps of `G1.inc (+a)`
        have hZI0 : (liftVec s1)[blk * k + 2]? = some 0 := by
          rw [hliftVec_get s1 k 2 hk_lt (by omega), List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_replicate]
          simp only [show 0 < 2 + 3 * M by omega, ↓reduceIte]
        have hStart : SysReaches (incDecNZPZInterval a b c d) sys
            ⟨liftVec s1, 2 * g.port .incIn⟩
            ⟨liftVec s1, ivStepIn a b c d st k 0⟩ := by
          have hgZ := hGad hZI_gad hZI0 (incDecNZPZInterval.pz (a := a) (b := b) (c := c) (d := d))
          rw [iv_list_set_eq_self hZI0] at hgZ
          simpa [ivZInc, ivStepIn] using hgZ
        have hSeg0 : ∀ n, n ≤ M0I →
            SysReaches (incDecNZPZInterval a b c d) sys
              ⟨liftVec s1, ivStepIn a b c d st k 0⟩
              ⟨(liftVec s1).set (blk * k) (sc * q + n * b),
                if n = 0 then ivStepIn a b c d st k 0
                else ivStepOut a b c d st g k (n - 1)⟩ := by
          intro n hn; induction n with
          | zero =>
            simp only [Nat.zero_mul, Nat.add_zero, ↓reduceIte]
            rw [iv_list_set_eq_self h0_val]
            exact Relation.ReflTransGen.refl
          | succ n ih =>
            have ihn := ih (by omega)
            have hloc : (if n = 0 then ivStepIn a b c d st k 0
                else ivStepOut a b c d st g k (n - 1)) = ivStepIn a b c d st k n := by
              cases n with
              | zero => rfl
              | succ n' =>
                dsimp [ivStepOut, ivStepIn]
                split_ifs <;> omega
            rw [hloc] at ihn
            have hp : n < M := by omega
            have hs0 : ((liftVec s1).set (blk * k) (sc * q + n * b))[blk * k]? =
                some (sc * q + n * b) :=
              List.getElem?_set_self (List.getElem?_eq_some_iff.1 h0_val).1
            have hD0 : ((liftVec s1).set (blk * k) (sc * q + n * b))[blk * k + (4 + 3 * n)]? =
                some 0 := by
              rw [List.getElem?_set_ne (by omega)]; exact (hStepRep_DXY n hp).1
            have hX0 : ((liftVec s1).set (blk * k) (sc * q + n * b))[blk * k +
                (4 + 3 * n + 1)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega)]; exact (hStepRep_DXY n hp).2.1
            have hY0 : ((liftVec s1).set (blk * k) (sc * q + n * b))[blk * k +
                (4 + 3 * n + 2)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega)]; exact (hStepRep_DXY n hp).2.2
            have hstep := hRepStep g k n (blk * k) .incIn .incOut (sc * q + n * b)
              (sc * q + n * b + b) hgk hp (by omega)
              (by
                rw [hG0_gad]; dsimp [ivG0, ivStepShared]
                split_ifs <;> omega)
              hs0 hD0 hX0 hY0 (incDecNZPZInterval.inc _ b hab le_rfl)
            rw [List.set_set, show sc * q + n * b + b = sc * q + (n + 1) * b by ring] at hstep
            exact ihn.trans hstep
        have hMid : SysReaches (incDecNZPZInterval a b c d) sys
            ⟨liftVec s1, ivStepIn a b c d st k 0⟩
            ⟨(liftVec s1).set (blk * k) (sc * (q + 1)), ivStepIn a b c d st k M0I⟩ := by
          have hs0 := hSeg0 M0I le_rfl
          simp only [show M0I ≠ 0 by omega, ↓reduceIte] at hs0
          have hlo : ivStepOut a b c d st g k (M0I - 1) = ivStepIn a b c d st k M0I := by
            dsimp [ivStepOut, ivStepIn]
            have h1 : M0I - 1 + 1 = M0I := by omega
            rw [h1]
            split_ifs <;> omega
          rw [hlo, show sc * q + M0I * b = sc * (q + 1) by simp [sc, M0I]; ring] at hs0
          exact hs0
        have hSeg1 : ∀ n, n ≤ M1I →
            SysReaches (incDecNZPZInterval a b c d) sys
              ⟨(liftVec s1).set (blk * k) (sc * (q + 1)), ivStepIn a b c d st k M0I⟩
              ⟨((liftVec s1).set (blk * k) (sc * (q + 1))).set (blk * k + 1) (sc * q + n * a),
                if n = 0 then ivStepIn a b c d st k M0I
                else ivStepOut a b c d st g k (M0I + n - 1)⟩ := by
          intro n hn; induction n with
          | zero =>
            have hs1' : ((liftVec s1).set (blk * k) (sc * (q + 1)))[blk * k + 1]? =
                some (sc * q) := by
              rw [List.getElem?_set_ne (by omega)]; exact h1_val
            simp only [Nat.zero_mul, Nat.add_zero, ↓reduceIte]
            rw [iv_list_set_eq_self hs1']
            exact Relation.ReflTransGen.refl
          | succ n ih =>
            have ihn := ih (by omega)
            have hloc : (if n = 0 then ivStepIn a b c d st k M0I
                else ivStepOut a b c d st g k (M0I + n - 1)) = ivStepIn a b c d st k (M0I + n) := by
              cases n with
              | zero => simp
              | succ n' =>
                dsimp [ivStepOut, ivStepIn]
                split_ifs <;> omega
            rw [hloc] at ihn
            have hp : M0I + n < M := by omega
            have hs1' : ((liftVec s1).set (blk * k) (sc * (q + 1)))[blk * k + 1]? =
                some (sc * q) := by
              rw [List.getElem?_set_ne (by omega)]; exact h1_val
            have hs1c : (((liftVec s1).set (blk * k) (sc * (q + 1))).set (blk * k + 1)
                (sc * q + n * a))[blk * k + 1]? = some (sc * q + n * a) :=
              List.getElem?_set_self (List.getElem?_eq_some_iff.1 hs1').1
            have hD0 : (((liftVec s1).set (blk * k) (sc * (q + 1))).set (blk * k + 1)
                (sc * q + n * a))[blk * k + (4 + 3 * (M0I + n))]? = some 0 := by
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact (hStepRep_DXY (M0I + n) hp).1
            have hX0 : (((liftVec s1).set (blk * k) (sc * (q + 1))).set (blk * k + 1)
                (sc * q + n * a))[blk * k + (4 + 3 * (M0I + n) + 1)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact (hStepRep_DXY (M0I + n) hp).2.1
            have hY0 : (((liftVec s1).set (blk * k) (sc * (q + 1))).set (blk * k + 1)
                (sc * q + n * a))[blk * k + (4 + 3 * (M0I + n) + 2)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact (hStepRep_DXY (M0I + n) hp).2.2
            have hstep := hRepStep g k (M0I + n) (blk * k + 1) .incIn .incOut
              (sc * q + n * a) (sc * q + n * a + a) hgk hp (by omega)
              (by
                rw [hG1_gad]; dsimp [ivG1, ivStepShared]
                split_ifs <;> omega)
              hs1c hD0 hX0 hY0 (incDecNZPZInterval.inc _ a le_rfl hab)
            rw [List.set_set, show sc * q + n * a + a = sc * q + (n + 1) * a by ring] at hstep
            exact ihn.trans hstep
        have hEnd := hSeg1 M1I le_rfl
        simp only [show M1I ≠ 0 by omega, ↓reduceIte] at hEnd
        have hlo : ivStepOut a b c d st g k (M0I + M1I - 1) = 2 * g.port .incOut := by
          dsimp [ivStepOut]
          simp only [show M0I + M1I - 1 + 1 = a * c * d + b * c * d by omega, ↓reduceIte]
        rw [hlo, show sc * q + M1I * a = sc * (q + 1) by simp [sc, M1I]; ring,
          ← hliftVec_set s1 k (q + 1) hk_lt hlen] at hEnd
        exact hStart.trans (hMid.trans hEnd)
      | decNZ =>
        have hZD0 : (liftVec s1)[blk * k + 3]? = some 0 := by
          rw [hliftVec_get s1 k 3 hk_lt (by omega), List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_replicate]
          simp only [show 1 < 2 + 3 * M by omega, ↓reduceIte]
        have hStart : SysReaches (incDecNZPZInterval a b c d) sys
            ⟨liftVec s1, 2 * g.port .decNZIn⟩
            ⟨liftVec s1, ivStepIn a b c d st k mI⟩ := by
          have hgZ := hGad hZD_gad hZD0 (incDecNZPZInterval.pz (a := a) (b := b) (c := c) (d := d))
          rw [iv_list_set_eq_self hZD0] at hgZ
          dsimp [ivZDec] at hgZ
          have heq : ivOddId st k 11 = ivStepIn a b c d st k mI := by
            dsimp [ivStepIn]
            split_ifs <;> omega
          rwa [heq] at hgZ
        have hSeg0 : ∀ n, n ≤ M0D →
            SysReaches (incDecNZPZInterval a b c d) sys
              ⟨liftVec s1, ivStepIn a b c d st k mI⟩
              ⟨(liftVec s1).set (blk * k) (sc * (r + 1) - n * c),
                if n = 0 then ivStepIn a b c d st k mI
                else ivStepOut a b c d st g k (mI + n - 1)⟩ := by
          intro n hn; induction n with
          | zero =>
            rw [Nat.zero_mul, Nat.sub_zero, iv_list_set_eq_self h0_val]
            simp only [↓reduceIte]; exact Relation.ReflTransGen.refl
          | succ n ih =>
            have ihn := ih (by omega)
            have hloc : (if n = 0 then ivStepIn a b c d st k mI
                else ivStepOut a b c d st g k (mI + n - 1)) = ivStepIn a b c d st k (mI + n) := by
              cases n with
              | zero => simp
              | succ n' =>
                dsimp [ivStepOut, ivStepIn]
                split_ifs <;> omega
            rw [hloc] at ihn
            have hp : mI + n < M := by omega
            have hs0 : ((liftVec s1).set (blk * k) (sc * (r + 1) - n * c))[blk * k]? =
                some (sc * (r + 1) - n * c) :=
              List.getElem?_set_self (List.getElem?_eq_some_iff.1 h0_val).1
            have hD0 : ((liftVec s1).set (blk * k) (sc * (r + 1) - n * c))[blk * k +
                (4 + 3 * (mI + n))]? = some 0 := by
              rw [List.getElem?_set_ne (by omega)]; exact (hStepRep_DXY (mI + n) hp).1
            have hX0 : ((liftVec s1).set (blk * k) (sc * (r + 1) - n * c))[blk * k +
                (4 + 3 * (mI + n) + 1)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega)]; exact (hStepRep_DXY (mI + n) hp).2.1
            have hY0 : ((liftVec s1).set (blk * k) (sc * (r + 1) - n * c))[blk * k +
                (4 + 3 * (mI + n) + 2)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega)]; exact (hStepRep_DXY (mI + n) hp).2.2
            have hm : (n + 1) * c ≤ sc * (r + 1) := calc
              (n + 1) * c ≤ M0D * c := Nat.mul_le_mul_right c (by omega)
              _ = sc := by simp [sc, M0D]; ring
              _ ≤ sc * (r + 1) := Nat.le_mul_of_pos_right sc (Nat.succ_pos r)
            have hsub : c ≤ sc * (r + 1) - n * c := by
              rw [Nat.add_mul, Nat.one_mul] at hm; omega
            have hstep := hRepStep g k (mI + n) (blk * k) .decNZIn .decNZOut
              (sc * (r + 1) - n * c) (sc * (r + 1) - n * c - c) hgk hp (by omega)
              (by
                rw [hG0_gad]; dsimp [ivG0, ivStepShared]
                split_ifs <;> omega)
              hs0 hD0 hX0 hY0 (incDecNZPZInterval.decNZ _ c le_rfl hcd hsub)
            have harith : sc * (r + 1) - n * c - c = sc * (r + 1) - (n + 1) * c := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [List.set_set, harith] at hstep
            exact ihn.trans hstep
        have hMid : SysReaches (incDecNZPZInterval a b c d) sys
            ⟨liftVec s1, ivStepIn a b c d st k mI⟩
            ⟨(liftVec s1).set (blk * k) (sc * r), ivStepIn a b c d st k (mI + M0D)⟩ := by
          have hs0 := hSeg0 M0D le_rfl
          simp only [show M0D ≠ 0 by omega, ↓reduceIte] at hs0
          have hlo : ivStepOut a b c d st g k (mI + M0D - 1) =
              ivStepIn a b c d st k (mI + M0D) := by
            dsimp [ivStepOut, ivStepIn]
            have h1 : mI + M0D - 1 + 1 = mI + M0D := by omega
            rw [h1]
            split_ifs <;> omega
          rw [hlo, show sc * (r + 1) - M0D * c = sc * r by
              have : M0D * c = sc := by simp [sc, M0D]; ring
              rw [this, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]] at hs0
          exact hs0
        have hSeg1 : ∀ n, n ≤ M1D →
            SysReaches (incDecNZPZInterval a b c d) sys
              ⟨(liftVec s1).set (blk * k) (sc * r), ivStepIn a b c d st k (mI + M0D)⟩
              ⟨((liftVec s1).set (blk * k) (sc * r)).set (blk * k + 1) (sc * (r + 1) - n * d),
                if n = 0 then ivStepIn a b c d st k (mI + M0D)
                else ivStepOut a b c d st g k (mI + M0D + n - 1)⟩ := by
          intro n hn; induction n with
          | zero =>
            have hs1' : ((liftVec s1).set (blk * k) (sc * r))[blk * k + 1]? =
                some (sc * (r + 1)) := by
              rw [List.getElem?_set_ne (by omega)]; exact h1_val
            rw [Nat.zero_mul, Nat.sub_zero, iv_list_set_eq_self hs1']
            simp only [↓reduceIte]; exact Relation.ReflTransGen.refl
          | succ n ih =>
            have ihn := ih (by omega)
            have hloc : (if n = 0 then ivStepIn a b c d st k (mI + M0D)
                else ivStepOut a b c d st g k (mI + M0D + n - 1)) =
                ivStepIn a b c d st k (mI + M0D + n) := by
              cases n with
              | zero => simp
              | succ n' =>
                dsimp [ivStepOut, ivStepIn]
                split_ifs <;> omega
            rw [hloc] at ihn
            have hp : mI + M0D + n < M := by omega
            have hs1' : ((liftVec s1).set (blk * k) (sc * r))[blk * k + 1]? =
                some (sc * (r + 1)) := by
              rw [List.getElem?_set_ne (by omega)]; exact h1_val
            have hs1c : (((liftVec s1).set (blk * k) (sc * r)).set (blk * k + 1)
                (sc * (r + 1) - n * d))[blk * k + 1]? = some (sc * (r + 1) - n * d) :=
              List.getElem?_set_self (List.getElem?_eq_some_iff.1 hs1').1
            have hD0 : (((liftVec s1).set (blk * k) (sc * r)).set (blk * k + 1)
                (sc * (r + 1) - n * d))[blk * k + (4 + 3 * (mI + M0D + n))]? = some 0 := by
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact (hStepRep_DXY (mI + M0D + n) hp).1
            have hX0 : (((liftVec s1).set (blk * k) (sc * r)).set (blk * k + 1)
                (sc * (r + 1) - n * d))[blk * k + (4 + 3 * (mI + M0D + n) + 1)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact (hStepRep_DXY (mI + M0D + n) hp).2.1
            have hY0 : (((liftVec s1).set (blk * k) (sc * r)).set (blk * k + 1)
                (sc * (r + 1) - n * d))[blk * k + (4 + 3 * (mI + M0D + n) + 2)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              exact (hStepRep_DXY (mI + M0D + n) hp).2.2
            have hm : (n + 1) * d ≤ sc * (r + 1) := calc
              (n + 1) * d ≤ M1D * d := Nat.mul_le_mul_right d (by omega)
              _ = sc := by simp [sc, M1D]
              _ ≤ sc * (r + 1) := Nat.le_mul_of_pos_right sc (Nat.succ_pos r)
            have hsub : d ≤ sc * (r + 1) - n * d := by
              rw [Nat.add_mul, Nat.one_mul] at hm; omega
            have hstep := hRepStep g k (mI + M0D + n) (blk * k + 1) .decNZIn .decNZOut
              (sc * (r + 1) - n * d) (sc * (r + 1) - n * d - d) hgk hp (by omega)
              (by
                rw [hG1_gad]; dsimp [ivG1, ivStepShared]
                split_ifs <;> omega)
              hs1c hD0 hX0 hY0 (incDecNZPZInterval.decNZ _ d hcd le_rfl hsub)
            have harith : sc * (r + 1) - n * d - d = sc * (r + 1) - (n + 1) * d := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [List.set_set, harith] at hstep
            exact ihn.trans hstep
        have hEnd := hSeg1 M1D le_rfl
        simp only [show M1D ≠ 0 by omega, ↓reduceIte] at hEnd
        have hlo : ivStepOut a b c d st g k (mI + M0D + M1D - 1) = 2 * g.port .decNZOut := by
          dsimp [ivStepOut]
          split_ifs <;> omega
        rw [hlo, show sc * (r + 1) - M1D * d = sc * r by
              have : M1D * d = sc := by simp [sc, M1D]
              rw [this, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel],
          ← hliftVec_set s1 k r hk_lt hlen] at hEnd
        exact hStart.trans (hMid.trans hEnd)
      | pz =>
        rw [Nat.mul_zero] at h0_val h1_val
        have st1 := hGad hG1_gad h1_val (incDecNZPZInterval.pz (a := a) (b := b) (c := c) (d := d))
        rw [iv_list_set_eq_self h1_val] at st1
        have st0 := hGad hG0_gad h0_val (incDecNZPZInterval.pz (a := a) (b := b) (c := c) (d := d))
        rw [iv_list_set_eq_self h0_val] at st0
        dsimp [ivG1] at st1
        dsimp [ivG0] at st0
        have hset_noop : s1.set k 0 = s1 := iv_list_set_eq_self hsk
        rw [hset_noop]
        exact st1.trans st0
  have hmain : ∀ cfg : SysConfig ℕ,
      SysReaches incDecNZPZ prob.system (prob.system.initConfig prob.start) cfg →
      cfg.states.length = prob.system.gadgets.length →
      SysReaches (incDecNZPZInterval a b c d) sys
        ⟨liftVec (prob.system.initConfig prob.start).states, 2 * prob.start⟩
        ⟨liftVec cfg.states, 2 * cfg.loc⟩ := by
    intro cfg hr hlen
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hx hxy ih =>
      have hx_len : x.states.length = prob.system.gadgets.length := by
        clear hxy ih
        induction hx with
        | refl => simp [System.initConfig_eq]
        | @tail p q _ hpq ihp =>
          cases hpq with
          | wireFwd => exact ihp
          | wireBwd => exact ihp
          | gadget => simpa using ihp
      exact (ih hx_len).trans (stepSim x.states y.states x.loc y.loc hx_len hxy)
  have hlen_fin : sfin.length = prob.system.gadgets.length := by
    have aux : ∀ c0 c1, SysReaches incDecNZPZ prob.system c0 c1 →
        c1.states.length = c0.states.length := by
      intro c0 c1 hr; induction hr with
      | refl => rfl
      | tail _ h ih => cases h <;> simpa using ih
    simpa [System.initConfig_eq] using aux _ _ hreach
  refine ⟨liftVec sfin, ?_⟩
  have hinit_eq : ((compileDecNZPZToInterval a b c d prob).system.initConfig
      (compileDecNZPZToInterval a b c d prob).start) =
      ⟨liftVec (prob.system.initConfig prob.start).states, 2 * prob.start⟩ := by
    dsimp [compileDecNZPZToInterval]; simp only [System.initConfig_eq]
    congr 1
    apply List.ext_getElem
    · rw [hliftVec_len, List.length_map, List.length_flatten, List.map_map]
      have aux : ∀ n : ℕ, ((List.range n).map (List.length ∘ fun k =>
          mkIvBlockGads a b c d k
            (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩))).sum = blk * n := by
        intro n; induction n with
        | zero => simp [blk]
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
            List.sum_singleton, Function.comp_apply, mkIvBlockGads_len]
          dsimp [blk]; ring
      exact aux prob.system.gadgets.length
    · intro idx h1 h2
      have h2' : idx < blk * prob.system.gadgets.length := by rwa [hliftVec_len] at h2
      have hk : idx / blk < prob.system.gadgets.length := Nat.div_lt_of_lt_mul h2'
      have hoff : idx % blk < blk := Nat.mod_lt _ (by omega)
      have hidx : idx = blk * (idx / blk) + idx % blk := (Nat.div_add_mod idx blk).symm
      have hR : (liftVec (prob.system.initConfig prob.start).states)[idx]? =
          some (liftVec (prob.system.initConfig prob.start).states)[idx] :=
        List.getElem?_eq_getElem h2
      conv at hR => lhs; rw [hidx, hliftVec_get _ (idx / blk) (idx % blk) hk hoff]
      let g := prob.system.gadgets[idx / blk]
      have hgk : prob.system.gadgets[idx / blk]? = some g := List.getElem?_eq_getElem hk
      have hg_init : (prob.system.initConfig prob.start).states.getD (idx / blk) 0 = g.init := by
        simp [System.initConfig_eq, List.getD_eq_getElem?_getD, hgk]
      have hL : ((((compileDecNZPZToInterval a b c d prob).system.gadgets).map
          GadgetInst.init)[idx]?) =
          some ((compileDecNZPZToInterval a b c d prob).system.gadgets.map GadgetInst.init)[idx] :=
        List.getElem?_eq_getElem h1
      rw [List.getElem?_map] at hL
      have hEqOpt : ∀ v : ℕ,
          (compileDecNZPZToInterval a b c d prob).system.gadgets[idx]?.map
            GadgetInst.init = some v →
          (sc * (prob.system.initConfig prob.start).states.getD (idx / blk) 0 ::
            sc * (prob.system.initConfig prob.start).states.getD (idx / blk) 0 ::
            List.replicate (2 + 3 * M) 0)[idx % blk]? = some v →
          ((compileDecNZPZToInterval a b c d prob).system.gadgets.map GadgetInst.init)[idx] =
            (liftVec (prob.system.initConfig prob.start).states)[idx] := by
        intro v hv1 hv2
        have a1 : some ((compileDecNZPZToInterval a b c d prob).system.gadgets.map
            GadgetInst.init)[idx] = some v := hL.symm.trans hv1
        have a2 : some (liftVec (prob.system.initConfig prob.start).states)[idx] = some v :=
          hR.symm.trans hv2
        exact (Option.some.inj a1).trans (Option.some.inj a2).symm
      have hidx' : idx =
          (4 + 3 * (a * c * d + b * c * d + (a * b * d + a * b * c))) * (idx / blk) + idx % blk :=
        hidx
      by_cases h0 : idx % blk = 0
      · have hgad := (compileIv_gadget_at a b c d prob (idx := idx)).2
          ⟨idx / blk, hk, g, hgk, Or.inl ⟨by omega, rfl⟩⟩
        exact hEqOpt (sc * g.init) (by rw [hgad]; rfl) (by rw [h0, hg_init]; rfl)
      · by_cases h1' : idx % blk = 1
        · have hgad := (compileIv_gadget_at a b c d prob (idx := idx)).2
            ⟨idx / blk, hk, g, hgk, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
          exact hEqOpt (sc * g.init) (by rw [hgad]; rfl) (by rw [h1', hg_init]; rfl)
        · by_cases h2' : idx % blk = 2
          · have hgad := (compileIv_gadget_at a b c d prob (idx := idx)).2
              ⟨idx / blk, hk, g, hgk, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩
            exact hEqOpt 0 (by rw [hgad]; rfl) (by rw [h2']; simp)
          · by_cases h3' : idx % blk = 3
            · have hgad := (compileIv_gadget_at a b c d prob (idx := idx)).2
                ⟨idx / blk, hk, g, hgk, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))⟩
              exact hEqOpt 0 (by rw [hgad]; rfl)
                (by rw [h3']; simp [List.getElem?_replicate]; omega)
            · let pos := (idx % blk - 4) / 3
              have hp : pos < M := by omega
              have hv1 : (compileDecNZPZToInterval a b c d prob).system.gadgets[idx]?.map
                  GadgetInst.init = some 0 := by
                have hm3 : (idx % blk - 4) % 3 = 0 ∨ (idx % blk - 4) % 3 = 1 ∨
                    (idx % blk - 4) % 3 = 2 := by omega
                rcases hm3 with hrem | hrem | hrem
                · have hg := (compileIv_gadget_at a b c d prob (idx := idx)).2
                    ⟨idx / blk, hk, g, hgk,
                      Or.inr (Or.inr (Or.inr (Or.inr
                        ⟨pos, hp, Or.inl ⟨by omega, rfl⟩⟩)))⟩
                  rw [hg]; rfl
                · have hg := (compileIv_gadget_at a b c d prob (idx := idx)).2
                    ⟨idx / blk, hk, g, hgk,
                      Or.inr (Or.inr (Or.inr (Or.inr
                        ⟨pos, hp, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩)))⟩
                  rw [hg]; rfl
                · have hg := (compileIv_gadget_at a b c d prob (idx := idx)).2
                    ⟨idx / blk, hk, g, hgk,
                      Or.inr (Or.inr (Or.inr (Or.inr
                        ⟨pos, hp, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩)))⟩
                  rw [hg]; rfl
              have hm2 : idx % blk - 2 < 2 + 3 * M := by omega
              have hv2 : (sc * (prob.system.initConfig prob.start).states.getD (idx / blk) 0 ::
                  sc * (prob.system.initConfig prob.start).states.getD (idx / blk) 0 ::
                  List.replicate (2 + 3 * M) 0)[idx % blk]? = some 0 := by
                rcases hmo : idx % blk with _ | _ | m
                · omega
                · omega
                · simp only [List.getElem?_cons_succ, List.getElem?_replicate,
                    show m < 2 + 3 * M by omega, ↓reduceIte]
              exact hEqOpt 0 hv1 hv2
  rw [hinit_eq]
  exact hmain ⟨sfin, prob.goal⟩ hreach hlen_fin

end IntervalReduction

end Papers.arxiv_2405_10546
