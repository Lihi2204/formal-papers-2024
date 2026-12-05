module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.PSPACEMembership
public import CslibFrontier.Computability.Complexity.Problems.NCL.Hardness
import CslibFrontier.Computability.Complexity.Problems.NCL.Instance.StepPolyTime
import CslibFrontier.Computability.Complexity.Problems.NCL.Instance.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD

/-!
# PSPACE-Completeness of Transfers-Only EF1-Restoration (Problem 3.4 / Theorem 3.7)

This file proves unconditionally under standard Lean axioms that Problem 3.4
(`EF1RestorationLang`: `EF1-Restoration` for monotone binary valuations via valid single-item
transfers maintaining near-EF1 and pointwise non-increasing EF1-envy of the unhappy agent) is
`PSPACEComplete` via a direct polynomial-time reduction from `Cslib.Complexity.NCL.AndOrNCLEdge`:

* `andOrNCLEdgeToEF1`: polynomial-time reduction `AndOrNCLEdge.Instance → MonotoneBinaryInstance`.
* `polyTimeReducible_AndOrNCLEdge_EF1Restoration`: `PolyTimeReducible` certificate.
* `thm_pspace_transfers`: `PSPACEComplete encMonotoneBinaryInstance EF1RestorationLang`.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Complexity
open Cslib.Complexity.NCL
open _root_.Turing.MultiTapeTM

/-! ### Fixed YES and NO Gadget Instances -/

/-- Fixed YES-instance of `EF1RestorationLang`: 1 agent, 0 items (already EF1 in 0 steps). -/
@[expose] def yesEF1TransferInst : MonotoneBinaryInstance :=
  ⟨[[]], [], 0⟩

/-- Fixed NO-instance of `EF1RestorationLang`: 3 agents, 4 items, near-EF1 with unhappy agent `0`
and no valid single-item transfer. -/
@[expose] def noEF1TransferInst : MonotoneBinaryInstance :=
  ⟨[[[0], [1]], [[0, 1], [2], [3]], [[2, 3], [0], [1]]], [1, 1, 2, 2], 0⟩

theorem yesEF1TransferInst_mem : yesEF1TransferInst ∈ EF1RestorationLang := by
  refine ⟨by decide, ⟨rfl, by simp [yesEF1TransferInst]⟩, ?_, ?_, ?_⟩
  · simp [yesEF1TransferInst]
  · intro i hi0
    exfalso
    have hi : i.val < 1 := i.isLt
    exact hi0 (Fin.ext (by simp [yesEF1TransferInst]; omega))
  · refine ⟨_, .refl, ?_⟩
    rw [isEF1_iff_forall_isEF1Happy]
    intro i j ⟨⟨g, _⟩, _⟩
    exact Fin.elim0 g

theorem noEF1TransferInst_not_mem : noEF1TransferInst ∉ EF1RestorationLang := by
  rintro ⟨hu, hInit, _, _, B, hReach, hEF1⟩
  let A₀ := noEF1TransferInst.ownerToAlloc noEF1TransferInst.initial hInit
  have hNoStep : ∀ Y, ¬ IsValidTransfer noEF1TransferInst.valuation ⟨noEF1TransferInst.unhappy, hu⟩
      A₀ Y := by
    intro Y hStep
    have hCompY : Y.IsComplete :=
      hStep.2.1.isComplete (noEF1TransferInst.ownerToAlloc_isComplete _ hInit)
    let o' := noEF1TransferInst.allocToOwner Y hCompY
    have ho'V := noEF1TransferInst.allocToOwner_valid Y hCompY
    have hCheck : noEF1TransferInst.checkValidTransfer noEF1TransferInst.initial o' = true := by
      rw [noEF1TransferInst.checkValidTransfer_eq_true_iff hu]
      refine ⟨hInit, ho'V, ?_⟩
      rw [noEF1TransferInst.ownerToAlloc_allocToOwner]
      exact hStep
    -- Extract the single index `g < 4` where `o'` differs from `[1, 1, 2, 2]`.
    have hSingle : noEF1TransferInst.checkSingleTransfer noEF1TransferInst.initial o' = true := by
      simp only [MonotoneBinaryInstance.checkValidTransfer_eq, Bool.and_eq_true] at hCheck
      exact hCheck.1.1.1
    have hNear : noEF1TransferInst.checkIsNearEF1 o' 0 = true := by
      simp only [MonotoneBinaryInstance.checkValidTransfer_eq, Bool.and_eq_true] at hCheck
      exact hCheck.1.2
    obtain ⟨_, _, a, b, g, hg, hab, hEqY⟩ :=
      (noEF1TransferInst.checkSingleTransfer_eq_true_iff _ _).1 hSingle
    have hAll : ∀ (idx : Fin 4) (v : Fin 3),
        v.val ≠ noEF1TransferInst.initial[idx.val] →
        noEF1TransferInst.checkIsNearEF1
          (noEF1TransferInst.initial.set idx.val v.val) 0 = false := by
      decide
    have ho'_eq : o' = noEF1TransferInst.initial.set g.val b.val := by
      have hlen : o'.length = 4 := ho'V.1
      refine List.ext_getElem (by simp [noEF1TransferInst, hlen]) fun idx h1 h2 => ?_
      have hidx : idx < noEF1TransferInst.numItems := by
        rw [MonotoneBinaryInstance.numItems_eq]
        simpa [noEF1TransferInst] using (by omega : idx < 4)
      let xf : Fin noEF1TransferInst.numItems := ⟨idx, hidx⟩
      let cur : Fin noEF1TransferInst.numAgents := ⟨o'[idx], ho'V.2 _ (List.getElem_mem h1)⟩
      have hmem : xf ∈ (noEF1TransferInst.ownerToAlloc o' ho'V).bundle cur :=
        (noEF1TransferInst.mem_ownerToAlloc_iff o' ho'V cur xf).2 rfl
      rw [hEqY] at hmem
      by_cases hgx : idx = g.val
      · subst hgx
        rw [List.getElem_set_self]
        have hxf : xf = g := Fin.ext rfl
        have hgTarget : xf ∈ ((noEF1TransferInst.ownerToAlloc noEF1TransferInst.initial
            hInit).transferGood a b g hg).bundle b := by
          rw [hxf, BundleAllocation.transferGood_bundle_target]
          exact Finset.mem_insert_self _ _
        have hEq : cur = b := by
          by_contra hne
          exact Finset.disjoint_left.1
            (((noEF1TransferInst.ownerToAlloc noEF1TransferInst.initial hInit).transferGood
              a b g hg).pairwiseDisjoint hne) hmem hgTarget
        exact congrArg Fin.val hEq
      · rw [List.getElem_set_ne (Ne.symm hgx)]
        have hxf_ne : xf ≠ g := fun h => hgx (congrArg Fin.val h)
        let orig : Fin noEF1TransferInst.numAgents :=
          ⟨noEF1TransferInst.initial[idx], hInit.2 _ (List.getElem_mem hidx)⟩
        have horig : xf ∈ (noEF1TransferInst.ownerToAlloc noEF1TransferInst.initial
            hInit).bundle orig :=
          (noEF1TransferInst.mem_ownerToAlloc_iff _ hInit orig xf).2 rfl
        have horig2 : xf ∈ ((noEF1TransferInst.ownerToAlloc noEF1TransferInst.initial
            hInit).transferGood a b g hg).bundle orig := by
          rcases eq_or_ne orig b with rfl | hob
          · rw [BundleAllocation.transferGood_bundle_target]; exact Finset.mem_insert_of_mem horig
          · rcases eq_or_ne orig a with rfl | hoa
            · rw [BundleAllocation.transferGood_bundle_source _ _ hg hab]
              exact Finset.mem_sdiff.2 ⟨horig, by simp [hxf_ne]⟩
            · rw [BundleAllocation.transferGood_bundle_other _ _ hg hob hoa]; exact horig
        have hEq : cur = orig := by
          by_contra hne
          exact Finset.disjoint_left.1
            (((noEF1TransferInst.ownerToAlloc noEF1TransferInst.initial hInit).transferGood
              a b g hg).pairwiseDisjoint hne) hmem horig2
        exact congrArg Fin.val hEq
    have hba : b.val ≠ noEF1TransferInst.initial[g.val] := by
      have haEq := (noEF1TransferInst.mem_ownerToAlloc_iff _ hInit a g).1 hg
      intro hEq; exact hab (Fin.ext (haEq.symm.trans hEq.symm))
    have hg4 : g.val < 4 := g.isLt
    have hb3 : b.val < 3 := b.isLt
    rw [ho'_eq, hAll ⟨g.val, hg4⟩ ⟨b.val, hb3⟩ hba] at hNear
    exact Bool.noConfusion hNear
  have hEqB : B = A₀ := by
    cases hReach using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact absurd hstep (hNoStep _)
  subst hEqB
  have hEF1Check : noEF1TransferInst.checkIsEF1 noEF1TransferInst.initial = true :=
    (noEF1TransferInst.checkIsEF1_eq_true_iff _ hInit).2 hEF1
  have hFalse : noEF1TransferInst.checkIsEF1 noEF1TransferInst.initial = false := by decide
  rw [hFalse] at hEF1Check
  exact Bool.noConfusion hEF1Check

/-! ### Reduction Construction `AndOrNCLEdge → EF1RestorationLang` -/

/-- Find the vertex index hosting port `(e, d)` in an `AndOrGraph` (`0` fallback if absent). -/
@[expose] def nclEndOfDir (g : AndOrGraph) (e : ℕ) (d : Bool) : ℕ :=
  ((List.range g.vertices.length).find? fun v =>
    (g.vertices.getD v ⟨[], 0⟩).ports.any fun p =>
      decide (p.port.edge = e) && decide (p.port.dir = d)).getD 0

/-- Check whether `x : AndOrNCLEdge.Instance` is a valid, legal NCL edge-reversal input. -/
@[expose] def checkNCLEdgeInput (x : AndOrNCLEdge.Instance) : Bool :=
  x.graph.checkValid &&
    decide (x.edge < x.graph.edgeCount) &&
    decide (x.initial.length = x.graph.edgeCount) &&
    x.graph.checkLegal x.initial

/-- All 8 Boolean subsets of a 3-port AND/OR vertex. -/
@[expose] def masks3 : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- Whether edge `e` is a self-loop in `g`. -/
@[expose] def nclIsLoop (g : AndOrGraph) (e : ℕ) : Bool :=
  decide (nclEndOfDir g e false = nclEndOfDir g e true)

/-- Self-loop inflow contribution of a single port `p` (counted once on its `false` port). -/
@[expose] def portLoopWeight (g : AndOrGraph) (p : WeightedPort ℕ) : ℕ :=
  if nclIsLoop g p.port.edge && !p.port.dir then p.weight else 0

/-- Non-loop inflow contribution of port `p` when selected by `sel`. -/
@[expose] def portSelWeight (g : AndOrGraph) (sel : Bool) (p : WeightedPort ℕ) : ℕ :=
  if sel && !nclIsLoop g p.port.edge then p.weight else 0

/-- Non-loop edge item list for port `p` when selected by `sel`. -/
@[expose] def portSelItem (g : AndOrGraph) (offset : ℕ) (sel : Bool) (p : WeightedPort ℕ) :
    List ℕ :=
  if sel && !nclIsLoop g p.port.edge then [offset + p.port.edge] else []

/-- Satisfaction generators for vertex agent `1 + v` (`v < g.vertices.length`). -/
@[expose] def nclVertexGens (g : AndOrGraph) (v : ℕ) : List (List ℕ) :=
  let nv := g.vertices.length
  let N := nv + 4
  let lockAgent := nv + 1
  let vRec := g.vertices.getD v ⟨[], 0⟩
  let dummy : WeightedPort ℕ := ⟨⟨0, false⟩, 0⟩
  let p0 := vRec.ports.getD 0 dummy
  let p1 := vRec.ports.getD 1 dummy
  let p2 := vRec.ports.getD 2 dummy
  [[2 * lockAgent], [2 * lockAgent + 1]] ++
    masks3.flatMap fun m =>
      let w := portLoopWeight g p0 + portLoopWeight g p1 + portLoopWeight g p2 +
        portSelWeight g m.1 p0 + portSelWeight g m.2.1 p1 + portSelWeight g m.2.2 p2
      if vRec.minInflow ≤ w then
        [[2 * (1 + v)] ++
          portSelItem g (2 * N) m.1 p0 ++
          portSelItem g (2 * N) m.2.1 p1 ++
          portSelItem g (2 * N) m.2.2 p2]
      else []

/-- Whether item `gIdx` is allowed in agent `u`'s bundle in the transfer reduction. -/
@[expose] def nclIsAllowed (g : AndOrGraph) (ne u gIdx : ℕ) : Bool :=
  let N := g.vertices.length + 4
  let M := 2 * N + ne
  decide (gIdx = 2 * u) || decide (gIdx = 2 * u + 1) ||
    (decide (2 * N ≤ gIdx) && decide (gIdx < M) &&
      (decide (u = 1 + nclEndOfDir g (gIdx - 2 * N) false) ||
        decide (u = 1 + nclEndOfDir g (gIdx - 2 * N) true)))

/-- Generators for police agent `p ∈ {nv + 2, nv + 3}` enforcing clean ownership. -/
@[expose] def nclPoliceGens (g : AndOrGraph) (ne p : ℕ) : List (List ℕ) :=
  let N := g.vertices.length + 4
  let M := 2 * N + ne
  (List.range N).flatMap fun u =>
    if u = p then []
    else (List.range M).flatMap fun gIdx =>
      if nclIsAllowed g ne u gIdx then []
      else [[2 * u, 2 * u + 1], [2 * u, gIdx], [2 * u + 1, gIdx]]

/-- Core monotone binary EF1-Restoration instance built from a valid non-loop `AndOrNCLEdge`
input `x`. Uses `ne := x.initial.length` so all loop bounds are unary in the input size. -/
@[expose] def buildTransferInst (x : AndOrNCLEdge.Instance) : MonotoneBinaryInstance :=
  let g := x.graph
  let nv := g.vertices.length
  let ne := x.initial.length
  let N := nv + 4
  let vStart := if x.initial.getD x.edge false then nclEndOfDir g x.edge true
    else nclEndOfDir g x.edge false
  let aStart := 1 + vStart
  let g0 : List (List ℕ) := [[2 * aStart, 2 * aStart + 1], [2 * N + x.edge]]
  let gVerts : List (List (List ℕ)) := (List.range nv).map (nclVertexGens g)
  let gLock : List (List ℕ) := []
  let gP1 : List (List ℕ) := nclPoliceGens g ne (nv + 2)
  let gP2 : List (List ℕ) := nclPoliceGens g ne (nv + 3)
  let initTags : List ℕ := (List.range N).flatMap fun a => [a, a]
  let initEdges : List ℕ := (List.range ne).map fun e =>
    1 + if x.initial.getD e false then nclEndOfDir g e true else nclEndOfDir g e false
  { generators := g0 :: gVerts ++ [gLock, gP1, gP2]
    initial := initTags ++ initEdges
    unhappy := 0 }

/-- Complete polynomial-time reduction `AndOrNCLEdge → EF1RestorationLang`. -/
@[expose] def andOrNCLEdgeToEF1 (x : AndOrNCLEdge.Instance) : MonotoneBinaryInstance :=
  if !checkNCLEdgeInput x then
    noEF1TransferInst
  else if nclIsLoop x.graph x.edge then
    yesEF1TransferInst
  else
    buildTransferInst x

/-! ### Semantic Expansion APIs for Reduction Definitions -/

/-- Formula for `nclEndOfDir`. -/
theorem nclEndOfDir_eq (g : AndOrGraph) (e : ℕ) (d : Bool) :
    nclEndOfDir g e d =
      ((List.range g.vertices.length).find? fun v =>
        (g.vertices.getD v ⟨[], 0⟩).ports.any fun p =>
          decide (p.port.edge = e) && decide (p.port.dir = d)).getD 0 := rfl

/-- Formula for `masks3`. -/
theorem masks3_eq :
    masks3 = [(false, false, false), (false, false, true), (false, true, false),
      (false, true, true), (true, false, false), (true, false, true),
      (true, true, false), (true, true, true)] := rfl

/-- Formula for `nclIsLoop`. -/
theorem nclIsLoop_eq (g : AndOrGraph) (e : ℕ) :
    nclIsLoop g e = decide (nclEndOfDir g e false = nclEndOfDir g e true) := rfl

/-- Formula for `portLoopWeight`. -/
theorem portLoopWeight_eq (g : AndOrGraph) (p : WeightedPort ℕ) :
    portLoopWeight g p = if nclIsLoop g p.port.edge && !p.port.dir then p.weight else 0 := rfl

/-- Formula for `portSelWeight`. -/
theorem portSelWeight_eq (g : AndOrGraph) (sel : Bool) (p : WeightedPort ℕ) :
    portSelWeight g sel p = if sel && !nclIsLoop g p.port.edge then p.weight else 0 := rfl

/-- Formula for `portSelItem`. -/
theorem portSelItem_eq (g : AndOrGraph) (offset : ℕ) (sel : Bool) (p : WeightedPort ℕ) :
    portSelItem g offset sel p =
      if sel && !nclIsLoop g p.port.edge then [offset + p.port.edge] else [] := rfl

/-- Formula for `nclVertexGens`. -/
theorem nclVertexGens_eq (g : AndOrGraph) (v : ℕ) :
    nclVertexGens g v =
      let nv := g.vertices.length
      let N := nv + 4
      let lockAgent := nv + 1
      let vRec := g.vertices.getD v ⟨[], 0⟩
      let dummy : WeightedPort ℕ := ⟨⟨0, false⟩, 0⟩
      let p0 := vRec.ports.getD 0 dummy
      let p1 := vRec.ports.getD 1 dummy
      let p2 := vRec.ports.getD 2 dummy
      [[2 * lockAgent], [2 * lockAgent + 1]] ++
        masks3.flatMap fun m =>
          let w := portLoopWeight g p0 + portLoopWeight g p1 + portLoopWeight g p2 +
            portSelWeight g m.1 p0 + portSelWeight g m.2.1 p1 + portSelWeight g m.2.2 p2
          if vRec.minInflow ≤ w then
            [[2 * (1 + v)] ++
              portSelItem g (2 * N) m.1 p0 ++
              portSelItem g (2 * N) m.2.1 p1 ++
              portSelItem g (2 * N) m.2.2 p2]
          else [] := rfl

/-- Formula for `nclIsAllowed`. -/
theorem nclIsAllowed_eq (g : AndOrGraph) (ne u gIdx : ℕ) :
    nclIsAllowed g ne u gIdx =
      let N := g.vertices.length + 4
      let M := 2 * N + ne
      decide (gIdx = 2 * u) || decide (gIdx = 2 * u + 1) ||
        (decide (2 * N ≤ gIdx) && decide (gIdx < M) &&
          (decide (u = 1 + nclEndOfDir g (gIdx - 2 * N) false) ||
            decide (u = 1 + nclEndOfDir g (gIdx - 2 * N) true))) := rfl

/-- Formula for `nclPoliceGens`. -/
theorem nclPoliceGens_eq (g : AndOrGraph) (ne p : ℕ) :
    nclPoliceGens g ne p =
      let N := g.vertices.length + 4
      let M := 2 * N + ne
      (List.range N).flatMap fun u =>
        if u = p then []
        else (List.range M).flatMap fun gIdx =>
          if nclIsAllowed g ne u gIdx then []
          else [[2 * u, 2 * u + 1], [2 * u, gIdx], [2 * u + 1, gIdx]] := rfl

/-- Generators projection of `buildTransferInst`. -/
theorem buildTransferInst_generators (x : AndOrNCLEdge.Instance) :
    (buildTransferInst x).generators =
      let g := x.graph
      let nv := g.vertices.length
      let ne := x.initial.length
      let N := nv + 4
      let vStart := if x.initial.getD x.edge false then nclEndOfDir g x.edge true
        else nclEndOfDir g x.edge false
      let aStart := 1 + vStart
      [[2 * aStart, 2 * aStart + 1], [2 * N + x.edge]] ::
        (List.range nv).map (nclVertexGens g) ++
          [[], nclPoliceGens g ne (nv + 2), nclPoliceGens g ne (nv + 3)] := rfl

/-- Initial ownership list of `buildTransferInst`. -/
theorem buildTransferInst_initial (x : AndOrNCLEdge.Instance) :
    (buildTransferInst x).initial =
      ((List.range (x.graph.vertices.length + 4)).flatMap fun a => [a, a]) ++
        (List.range x.initial.length).map fun e =>
          1 + if x.initial.getD e false then nclEndOfDir x.graph e true
            else nclEndOfDir x.graph e false := rfl

/-- Unhappy agent index of `buildTransferInst`. -/
theorem buildTransferInst_unhappy (x : AndOrNCLEdge.Instance) :
    (buildTransferInst x).unhappy = 0 := rfl

/-- Formula for `andOrNCLEdgeToEF1`. -/
theorem andOrNCLEdgeToEF1_eq (x : AndOrNCLEdge.Instance) :
    andOrNCLEdgeToEF1 x =
      if !checkNCLEdgeInput x then noEF1TransferInst
      else if nclIsLoop x.graph x.edge then yesEF1TransferInst
      else buildTransferInst x := rfl

/-! ### Structural Lemmas on Valid AND/OR Graphs and `nclEndOfDir` -/

/-- `checkNCLEdgeInput` recognizes valid, legal NCL edge-reversal instances. -/
theorem checkNCLEdgeInput_eq_true_iff (x : AndOrNCLEdge.Instance) :
    checkNCLEdgeInput x = true ↔
      x.graph.Valid ∧ x.edge < x.graph.edgeCount ∧
        x.initial.length = x.graph.edgeCount ∧
        x.graph.graph.Legal (x.graph.config x.initial) := by
  simp only [checkNCLEdgeInput, Bool.and_eq_true, AndOrGraph.checkValid_eq_true_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hv, he⟩, hlen⟩, hleg⟩
    exact ⟨hv, he, hlen, (AndOrGraph.checkLegal_eq_true_iff x.graph hv.1 x.initial).1 hleg⟩
  · rintro ⟨hv, he, hlen, hleg⟩
    exact ⟨⟨⟨hv, he⟩, hlen⟩, (AndOrGraph.checkLegal_eq_true_iff x.graph hv.1 x.initial).2 hleg⟩

private theorem mem_finset_sum_multiset {ι α : Type*} (s : Finset ι)
    (f : ι → Multiset α) (x : α) :
    x ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨a, Finset.mem_insert_self _ _, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact Or.inl h
      · exact Or.inr ⟨i, hi', h⟩

private theorem ncl_filter_port_sum {g : AndOrGraph} (hv : g.Valid) {e : ℕ}
    (he : e < g.edgeCount) (d : Bool) :
    ∃ w : ℕ,
      (∑ i : Fin g.vertices.length,
        ((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
          fun p => p.port = ⟨e, d⟩)) = {⟨⟨e, d⟩, w⟩} := by
  obtain ⟨hBnd, _, weight, hMult⟩ := hv
  let ef : Fin g.edgeCount := ⟨e, he⟩
  refine ⟨weight ef, ?_⟩
  have hMap := AndOrGraph.graph_portMultiset g hBnd
  have h1 : (∑ i : Fin g.vertices.length,
      (↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ))) =
      Multiset.map (WeightedPort.map Fin.val) g.graph.portMultiset := by
    rw [hMap, ← ConstraintGraph.portMultiset_get]; rfl
  let F : Multiset (WeightedPort ℕ) →+ Multiset (WeightedPort ℕ) :=
    { toFun := Multiset.filter fun p => p.port = ⟨e, d⟩
      map_zero' := Multiset.filter_zero _
      map_add' := Multiset.filter_add _ }
  have h2 : (∑ i : Fin g.vertices.length,
      ((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
        fun p => p.port = ⟨e, d⟩)) =
      F (Multiset.map (WeightedPort.map Fin.val) g.graph.portMultiset) := by
    rw [← h1, map_sum]; rfl
  rw [h2, hMult, ← Multiset.coe_mapAddMonoidHom, map_sum, map_sum]
  simp_rw [Multiset.coe_mapAddMonoidHom]
  have hterm (x : Fin g.edgeCount) :
      F (Multiset.map (WeightedPort.map Fin.val)
        ({⟨⟨x, false⟩, weight x⟩} + {⟨⟨x, true⟩, weight x⟩})) =
        if x = ef then {⟨⟨e, d⟩, weight ef⟩} else 0 := by
    change Multiset.filter (fun p => p.port = ⟨e, d⟩)
        (Multiset.map (WeightedPort.map Fin.val)
          ({⟨⟨x, false⟩, weight x⟩} + {⟨⟨x, true⟩, weight x⟩})) = _
    rw [Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton,
      Multiset.filter_add, Multiset.filter_singleton, Multiset.filter_singleton]
    simp only [WeightedPort.map, Port.map, Port.mk.injEq]
    by_cases hxe : x = ef
    · subst hxe
      cases d <;> simp [ef]
    · have hne : x.val ≠ e := fun h => hxe (Fin.ext h)
      simp [hxe, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- In a valid `AndOrGraph`, every directed edge `(e, d)` (`e < edgeCount`) has a unique host vertex
`v < vertices.length` (with unique port weight `w`), and `nclEndOfDir g e d = v`. -/
theorem nclEndOfDir_spec {g : AndOrGraph} (hv : g.Valid) {e : ℕ} (he : e < g.edgeCount)
    (d : Bool) :
    ∃ (hvlt : nclEndOfDir g e d < g.vertices.length) (w : ℕ),
      (⟨⟨e, d⟩, w⟩ : WeightedPort ℕ) ∈ g.vertices[nclEndOfDir g e d].ports ∧
      ∀ (v' : Fin g.vertices.length) (w' : ℕ),
        (⟨⟨e, d⟩, w'⟩ : WeightedPort ℕ) ∈ g.vertices[v'.val].ports →
          v'.val = nclEndOfDir g e d ∧ w' = w := by
  obtain ⟨w, hCountSum⟩ := ncl_filter_port_sum hv he d
  have hex : ∃ v0 : Fin g.vertices.length,
      (⟨⟨e, d⟩, w⟩ : WeightedPort ℕ) ∈ g.vertices[v0.val].ports := by
    have hmem : (⟨⟨e, d⟩, w⟩ : WeightedPort ℕ) ∈
        ∑ i : Fin g.vertices.length,
          ((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
            fun p => p.port = ⟨e, d⟩) := by
      rw [hCountSum]; exact Multiset.mem_singleton_self _
    obtain ⟨v0, _, hv0⟩ := (mem_finset_sum_multiset _ _ _).1 hmem
    exact ⟨v0, (Multiset.mem_filter.1 hv0).1⟩
  obtain ⟨v0, hv0⟩ := hex
  have hUniq : ∀ (v' : Fin g.vertices.length) (w' : ℕ),
      (⟨⟨e, d⟩, w'⟩ : WeightedPort ℕ) ∈ g.vertices[v'.val].ports →
        v' = v0 ∧ w' = w := by
    intro v' w' hw'
    have hmem' : (⟨⟨e, d⟩, w'⟩ : WeightedPort ℕ) ∈
        (↑g.vertices[v'.val].ports : Multiset (WeightedPort ℕ)).filter
          (fun p => p.port = ⟨e, d⟩) :=
      Multiset.mem_filter.2 ⟨hw', rfl⟩
    have hcard1 : (∑ i : Fin g.vertices.length,
        (((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
          fun p => p.port = ⟨e, d⟩).card)) = 1 := by
      have := congrArg Multiset.card hCountSum
      simpa [Multiset.card_sum] using this
    have hv'Mem : (⟨⟨e, d⟩, w'⟩ : WeightedPort ℕ) ∈ ({⟨⟨e, d⟩, w⟩} : Multiset _) := by
      rw [← hCountSum]
      exact (mem_finset_sum_multiset _ _ _).2 ⟨v', Finset.mem_univ _, hmem'⟩
    have hwEq : w' = w := congrArg WeightedPort.weight (Multiset.mem_singleton.1 hv'Mem)
    refine ⟨?_, hwEq⟩
    by_contra hne
    have h1 : 1 ≤ ((↑g.vertices[v0.val].ports : Multiset (WeightedPort ℕ)).filter
        fun p => p.port = ⟨e, d⟩).card :=
      Multiset.card_pos_iff_exists_mem.2 ⟨_, Multiset.mem_filter.2 ⟨hv0, rfl⟩⟩
    have h2 : 1 ≤ ((↑g.vertices[v'.val].ports : Multiset (WeightedPort ℕ)).filter
        fun p => p.port = ⟨e, d⟩).card :=
      Multiset.card_pos_iff_exists_mem.2 ⟨_, hmem'⟩
    have hsum2 : 2 ≤ ∑ i : Fin g.vertices.length,
        (((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
          fun p => p.port = ⟨e, d⟩).card) := by
      have hsub : ({v0, v'} : Finset (Fin g.vertices.length)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun i : Fin g.vertices.length =>
        (((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
          fun p => p.port = ⟨e, d⟩).card))
      rw [Finset.sum_pair (Ne.symm hne)] at hle
      omega
    omega
  have hpred (v : ℕ) (hvlt : v < g.vertices.length) :
      ((g.vertices.getD v ⟨[], 0⟩).ports.any fun p =>
        decide (p.port.edge = e) && decide (p.port.dir = d)) = true ↔ v = v0.val := by
    rw [List.getD_eq_getElem _ _ hvlt, List.any_eq_true]
    constructor
    · rintro ⟨⟨⟨pe, pd⟩, pw⟩, hmem, hp⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact congrArg Fin.val (hUniq ⟨v, hvlt⟩ pw hmem).1
    · rintro rfl
      exact ⟨⟨⟨e, d⟩, w⟩, hv0, by simp⟩
  have hfind : (List.range g.vertices.length).find? (fun v =>
      (g.vertices.getD v ⟨[], 0⟩).ports.any fun p =>
        decide (p.port.edge = e) && decide (p.port.dir = d)) = some v0.val := by
    cases hf : (List.range g.vertices.length).find? (fun v =>
        (g.vertices.getD v ⟨[], 0⟩).ports.any fun p =>
          decide (p.port.edge = e) && decide (p.port.dir = d)) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.1 hf v0.val (List.mem_range.2 v0.isLt)
      exact hnone ((hpred v0.val v0.isLt).2 rfl)
    | some k =>
      have hkMem := List.mem_range.1 (List.mem_of_find?_eq_some hf)
      have hkPred := List.find?_some hf
      exact congrArg some ((hpred k hkMem).1 hkPred)
  have hEqEnd : nclEndOfDir g e d = v0.val := by
    unfold nclEndOfDir; rw [hfind]; rfl
  refine ⟨hEqEnd ▸ v0.isLt, w, ?_, ?_⟩
  · simpa [hEqEnd] using hv0
  · intro v' w' hw'
    obtain ⟨hvEq, hwEq⟩ := hUniq v' w' hw'
    exact ⟨by rw [hEqEnd, hvEq], hwEq⟩

/-- In a valid `AndOrGraph`, every vertex has a unique occurrence of each port `(e, d)` it hosts. -/
private theorem ncl_port_count_eq_one {g : AndOrGraph} (hv : g.Valid)
    (v : Fin g.vertices.length) {e : ℕ} (he : e < g.edgeCount) (d : Bool) :
    (g.vertices[v.val].ports.countP fun p => decide (p.port = ⟨e, d⟩)) =
      if nclEndOfDir g e d = v.val then 1 else 0 := by
  obtain ⟨hvlt, w, hmem, huniq⟩ := nclEndOfDir_spec hv he d
  obtain ⟨w', hsum⟩ := ncl_filter_port_sum hv he d
  have hGlobal :
      (∑ i : Fin g.vertices.length,
        (g.vertices[i.val].ports.countP fun p => decide (p.port = ⟨e, d⟩))) = 1 := by
    have h1 : ∀ i : Fin g.vertices.length,
        (g.vertices[i.val].ports.countP fun p => decide (p.port = ⟨e, d⟩)) =
          ((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
            fun p => p.port = ⟨e, d⟩).card := fun i => by
      rw [Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
    simp_rw [h1]
    have := congrArg Multiset.card hsum
    simpa [Multiset.card_sum] using this
  split_ifs with heq
  · have hpos : 1 ≤ g.vertices[v.val].ports.countP fun p => decide (p.port = ⟨e, d⟩) := by
      have hm : (⟨⟨e, d⟩, w⟩ : WeightedPort ℕ) ∈ g.vertices[v.val].ports := by
        simpa [heq] using hmem
      exact List.countP_pos_iff.2 ⟨⟨⟨e, d⟩, w⟩, hm, by simp⟩
    have hle : g.vertices[v.val].ports.countP (fun p => decide (p.port = ⟨e, d⟩)) ≤ 1 := by
      rw [← hGlobal]
      exact Finset.single_le_sum
        (f := fun i : Fin g.vertices.length =>
          g.vertices[i.val].ports.countP fun p => decide (p.port = ⟨e, d⟩))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  · rw [List.countP_eq_zero]
    rintro ⟨⟨pe, pd⟩, pw⟩ hpm hp
    simp only [decide_eq_true_eq, Port.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact heq (huniq v pw hpm).1.symm

/-- Exact decomposition of a vertex's inflow in a valid `AndOrGraph` into its `3` ports'
self-loop weights plus non-loop selected weights (matching `nclVertexGens`). -/
theorem ncl_inflow_eq_decomp {g : AndOrGraph} (hv : g.Valid)
    (v : Fin g.vertices.length) (s : Fin g.edgeCount → Bool) :
    let vRec := g.vertices[v.val]
    let dummy : WeightedPort ℕ := ⟨⟨0, false⟩, 0⟩
    let p0 := vRec.ports.getD 0 dummy
    let p1 := vRec.ports.getD 1 dummy
    let p2 := vRec.ports.getD 2 dummy
    let sel (p : WeightedPort ℕ) : Bool :=
      if h : p.port.edge < g.edgeCount then decide (s ⟨p.port.edge, h⟩ = p.port.dir) else false
    (g.graph v).inflow s =
      portLoopWeight g p0 + portLoopWeight g p1 + portLoopWeight g p2 +
      portSelWeight g (sel p0) p0 + portSelWeight g (sel p1) p1 + portSelWeight g (sel p2) p2 := by
  have hMap : g.vertices[v.val] = (g.graph v).map Fin.val := by
    have := congrFun (AndOrGraph.graph_map_val g hv.1) v
    simpa [ConstraintGraph.map] using this.symm
  have hLen3 : (g.graph v).ports.length = 3 := (hv.2.1 v).shape.1
  rcases hps : (g.graph v).ports with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | _⟩⟩⟩ <;>
    simp [hps] at hLen3
  have hvPorts : g.vertices[v.val].ports =
      [q0.map Fin.val, q1.map Fin.val, q2.map Fin.val] := by
    rw [hMap]; simp [Vertex.map, hps]
  have hin : (g.graph v).inflow s =
      (if s q0.port.edge = q0.port.dir then q0.weight else 0) +
      (if s q1.port.edge = q1.port.dir then q1.weight else 0) +
      (if s q2.port.edge = q2.port.dir then q2.weight else 0) := by
    simp only [Vertex.inflow, hps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Port.In]
    by_cases c0 : s q0.port.edge = q0.port.dir <;>
      by_cases c1 : s q1.port.edge = q1.port.dir <;>
      by_cases c2 : s q2.port.edge = q2.port.dir <;>
      simp [c0, c1, c2, Nat.add_assoc]
  -- Simplify `p0, p1, p2` to `q0.map Fin.val, q1.map Fin.val, q2.map Fin.val`.
  dsimp only
  rw [hvPorts, hin]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  -- Helper: any self-loop port `q` among `{q0, q1, q2}` has its opposite-direction twin also in
  -- `{q0, q1, q2}` with the same weight.
  have hLoopTwin : ∀ q ∈ [q0.map Fin.val, q1.map Fin.val, q2.map Fin.val],
      nclIsLoop g q.port.edge = true →
        ⟨⟨q.port.edge, !q.port.dir⟩, q.weight⟩ ∈
          [q0.map Fin.val, q1.map Fin.val, q2.map Fin.val] := by
    intro q hq hL
    have hqMem : q ∈ g.vertices[v.val].ports := by rwa [hvPorts]
    have hqLt : q.port.edge < g.edgeCount := hv.1 _ (List.getElem_mem v.isLt) q hqMem
    have hEqEnd : nclEndOfDir g q.port.edge false = nclEndOfDir g q.port.edge true :=
      of_decide_eq_true hL
    obtain ⟨_, w0, hm0, hu0⟩ := nclEndOfDir_spec hv hqLt q.port.dir
    obtain ⟨hv1, w1, hm1, hu1⟩ := nclEndOfDir_spec hv hqLt (!q.port.dir)
    have hEndSame :
        nclEndOfDir g q.port.edge (!q.port.dir) = nclEndOfDir g q.port.edge q.port.dir := by
      cases q.port.dir <;> simp [hEqEnd]
    have hvEq : v.val = nclEndOfDir g q.port.edge q.port.dir ∧ q.weight = w0 :=
      hu0 v q.weight hqMem
    -- Same edge has equal weights on both directions (from `WellFormed`).
    obtain ⟨weight, hMult⟩ := hv.2.2
    have hSameW : w1 = w0 := by
      -- Both `⟨⟨q.port.edge, q.port.dir⟩, w0⟩` and `⟨⟨q.port.edge, !q.port.dir⟩, w1⟩` appear in
      -- `graph_portMultiset`, hence both weights equal `weight ⟨q.port.edge, hqLt⟩`.
      have hMemMap (d' : Bool) (w' : ℕ) (v' : Fin g.vertices.length)
          (h' : (⟨⟨q.port.edge, d'⟩, w'⟩ : WeightedPort ℕ) ∈ g.vertices[v'.val].ports) :
          w' = weight ⟨q.port.edge, hqLt⟩ := by
        have hm : (⟨⟨q.port.edge, d'⟩, w'⟩ : WeightedPort ℕ) ∈
            Multiset.map (WeightedPort.map Fin.val) g.graph.portMultiset := by
          rw [AndOrGraph.graph_portMultiset g hv.1]
          exact Multiset.mem_coe.2 (List.mem_flatMap.2 ⟨g.vertices[v'.val],
            List.getElem_mem v'.isLt, h'⟩)
        rw [hMult, ← Multiset.coe_mapAddMonoidHom, map_sum] at hm
        obtain ⟨x, _, hx⟩ := (mem_finset_sum_multiset _ _ _).1 hm
        rw [Multiset.coe_mapAddMonoidHom, Multiset.map_add, Multiset.map_singleton,
          Multiset.map_singleton, Multiset.mem_add, Multiset.mem_singleton,
          Multiset.mem_singleton] at hx
        rcases hx with hx | hx
        · have hx1 : x.val = q.port.edge :=
            (congrArg (fun p : WeightedPort ℕ => p.port.edge) hx).symm
          have hx2 : w' = weight x := congrArg (fun p : WeightedPort ℕ => p.weight) hx
          have hxEq : x = ⟨q.port.edge, hqLt⟩ := Fin.ext hx1
          exact hxEq ▸ hx2
        · have hx1 : x.val = q.port.edge :=
            (congrArg (fun p : WeightedPort ℕ => p.port.edge) hx).symm
          have hx2 : w' = weight x := congrArg (fun p : WeightedPort ℕ => p.weight) hx
          have hxEq : x = ⟨q.port.edge, hqLt⟩ := Fin.ext hx1
          exact hxEq ▸ hx2
      have hw0 := hMemMap q.port.dir w0 ⟨nclEndOfDir g q.port.edge q.port.dir, by
        obtain ⟨hlt, _, _, _⟩ := nclEndOfDir_spec hv hqLt q.port.dir; exact hlt⟩ hm0
      have hw1 := hMemMap (!q.port.dir) w1 ⟨nclEndOfDir g q.port.edge (!q.port.dir), hv1⟩ hm1
      rw [hw0, hw1]
    have hm1' : ⟨⟨q.port.edge, !q.port.dir⟩, q.weight⟩ ∈ g.vertices[v.val].ports := by
      have hv1Eq : nclEndOfDir g q.port.edge (!q.port.dir) = v.val := by
        rw [hEndSame, ← hvEq.1]
      have hw1Eq : w1 = q.weight := by rw [hSameW, ← hvEq.2]
      simpa [hv1Eq, hw1Eq] using hm1
    rwa [← hvPorts]
  -- Helper: non-loop port contributes `portSelWeight`, loop port has `portSelWeight = 0`.
  have hNonLoop (q : WeightedPort (Fin g.edgeCount)) (hNL : nclIsLoop g q.port.edge.val = false) :
      portLoopWeight g (q.map Fin.val) = 0 ∧
      portSelWeight g
        (if h : (q.map Fin.val).port.edge < g.edgeCount then
          decide (s ⟨(q.map Fin.val).port.edge, h⟩ = (q.map Fin.val).port.dir) else false)
        (q.map Fin.val) = if s q.port.edge = q.port.dir then q.weight else 0 := by
    simp only [portLoopWeight, portSelWeight, WeightedPort.map, Port.map, hNL, Bool.false_and,
      Bool.not_false, Bool.and_true, q.port.edge.isLt, ↓reduceDIte]
    by_cases hs : s q.port.edge = q.port.dir <;> simp [hs]
  have hLoopZeroSel (q : WeightedPort (Fin g.edgeCount)) (hL : nclIsLoop g q.port.edge.val = true) :
      portSelWeight g
        (if h : (q.map Fin.val).port.edge < g.edgeCount then
          decide (s ⟨(q.map Fin.val).port.edge, h⟩ = (q.map Fin.val).port.dir) else false)
        (q.map Fin.val) = 0 := by
    simp [portSelWeight, WeightedPort.map, Port.map, hL]
  have hLoopPair (qa qb : WeightedPort (Fin g.edgeCount))
      (hL : nclIsLoop g qa.port.edge.val = true)
      (hTwin : qb.map Fin.val = ⟨⟨qa.port.edge.val, !qa.port.dir⟩, qa.weight⟩) :
      (if s qa.port.edge = qa.port.dir then qa.weight else 0) +
        (if s qb.port.edge = qb.port.dir then qb.weight else 0) =
        portLoopWeight g (qa.map Fin.val) + portLoopWeight g (qb.map Fin.val) := by
    have heqE : qb.port.edge = qa.port.edge :=
      Fin.ext (congrArg (fun x => x.port.edge) hTwin)
    have heqD : qb.port.dir = !qa.port.dir := congrArg (fun x => x.port.dir) hTwin
    have heqW : qb.weight = qa.weight :=
      congrArg (fun x : WeightedPort ℕ => x.weight) hTwin
    simp only [portLoopWeight, WeightedPort.map, Port.map, heqE, heqD, heqW, hL, Bool.true_and]
    cases hs : s qa.port.edge <;> cases hd : qa.port.dir <;> simp
  -- Distinctness of the 3 ports in `[q0, q1, q2]` for any self-loop (each `(e, d)` appears once!).
  have hNoDupLoop (qa : WeightedPort (Fin g.edgeCount))
      (hTwin : qa.map Fin.val = ⟨⟨qa.port.edge.val, !qa.port.dir⟩, qa.weight⟩) : False := by
    have := congrArg (fun x => x.port.dir) hTwin
    simp only [WeightedPort.map, Port.map] at this
    cases qa.port.dir <;> simp at this
  -- Case split on which of `q0, q1, q2` are self-loops!
  cases h0 : nclIsLoop g q0.port.edge.val
  · cases h1 : nclIsLoop g q1.port.edge.val
    · cases h2 : nclIsLoop g q2.port.edge.val
      · obtain ⟨hl0, hs0⟩ := hNonLoop q0 h0
        obtain ⟨hl1, hs1⟩ := hNonLoop q1 h1
        obtain ⟨hl2, hs2⟩ := hNonLoop q2 h2
        rw [hl0, hl1, hl2, hs0, hs1, hs2]; omega
      · -- `q2` is a loop, so its twin must be `q0` or `q1` — impossible since both are non-loops!
        exfalso
        have ht := hLoopTwin (q2.map Fin.val) (by simp) h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ht0 | ht1 | ht2
        · have heq := congrArg (fun x => x.port.edge) ht0
          simp only [WeightedPort.map, Port.map] at heq; rw [← heq] at h0; rw [h0] at h2; cases h2
        · have heq := congrArg (fun x => x.port.edge) ht1
          simp only [WeightedPort.map, Port.map] at heq; rw [← heq] at h1; rw [h1] at h2; cases h2
        · exact hNoDupLoop q2 ht2.symm
    · cases h2 : nclIsLoop g q2.port.edge.val
      · exfalso
        have ht := hLoopTwin (q1.map Fin.val) (by simp) h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ht0 | ht1 | ht2
        · have heq := congrArg (fun x => x.port.edge) ht0
          simp only [WeightedPort.map, Port.map] at heq; rw [← heq] at h0; rw [h0] at h1; cases h1
        · exact hNoDupLoop q1 ht1.symm
        · have heq := congrArg (fun x => x.port.edge) ht2
          simp only [WeightedPort.map, Port.map] at heq; rw [← heq] at h2; rw [h2] at h1; cases h1
      · -- `q1` and `q2` are twin self-loop ports, `q0` is non-loop!
        have ht := hLoopTwin (q1.map Fin.val) (by simp) h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ht0 | ht1 | ht2
        · exfalso; have heq := congrArg (fun x => x.port.edge) ht0
          simp only [WeightedPort.map, Port.map] at heq; rw [← heq] at h0; rw [h0] at h1; cases h1
        · exact absurd ht1.symm (hNoDupLoop q1)
        · obtain ⟨hl0, hs0⟩ := hNonLoop q0 h0
          have hs1 := hLoopZeroSel q1 h1
          have hs2 := hLoopZeroSel q2 h2
          have hp12 := hLoopPair q1 q2 h1 ht2.symm
          rw [hl0, hs0, hs1, hs2]; omega
  · cases h1 : nclIsLoop g q1.port.edge.val
    · cases h2 : nclIsLoop g q2.port.edge.val
      · exfalso
        have ht := hLoopTwin (q0.map Fin.val) (by simp) h0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ht0 | ht1 | ht2
        · exact hNoDupLoop q0 ht0.symm
        · have heq := congrArg (fun x => x.port.edge) ht1
          simp only [WeightedPort.map, Port.map] at heq; rw [← heq] at h1; rw [h1] at h0; cases h0
        · have heq := congrArg (fun x => x.port.edge) ht2
          simp only [WeightedPort.map, Port.map] at heq; rw [← heq] at h2; rw [h2] at h0; cases h0
      · -- `q0` and `q2` are twin self-loop ports, `q1` is non-loop!
        have ht := hLoopTwin (q0.map Fin.val) (by simp) h0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ht0 | ht1 | ht2
        · exact absurd ht0.symm (hNoDupLoop q0)
        · exfalso; have heq := congrArg (fun x => x.port.edge) ht1
          simp only [WeightedPort.map, Port.map] at heq; rw [← heq] at h1; rw [h1] at h0; cases h0
        · obtain ⟨hl1, hs1⟩ := hNonLoop q1 h1
          have hs0 := hLoopZeroSel q0 h0
          have hs2 := hLoopZeroSel q2 h2
          have hp02 := hLoopPair q0 q2 h0 ht2.symm
          rw [hl1, hs0, hs1, hs2]; omega
    · cases h2 : nclIsLoop g q2.port.edge.val
      · -- `q0` and `q1` are twin self-loop ports, `q2` is non-loop!
        have ht := hLoopTwin (q0.map Fin.val) (by simp) h0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ht0 | ht1 | ht2
        · exact absurd ht0.symm (hNoDupLoop q0)
        · obtain ⟨hl2, hs2⟩ := hNonLoop q2 h2
          have hs0 := hLoopZeroSel q0 h0
          have hs1 := hLoopZeroSel q1 h1
          have hp01 := hLoopPair q0 q1 h0 ht1.symm
          rw [hl2, hs0, hs1, hs2]; omega
        · exfalso; have heq := congrArg (fun x => x.port.edge) ht2
          simp only [WeightedPort.map, Port.map] at heq; rw [← heq] at h2; rw [h2] at h0; cases h0
      · -- All 3 ports are loops: impossible because each loop pairs 2 distinct ports at `v`!
        exfalso
        have ht0 := hLoopTwin (q0.map Fin.val) (by simp) h0
        have ht1 := hLoopTwin (q1.map Fin.val) (by simp) h1
        have ht2 := hLoopTwin (q2.map Fin.val) (by simp) h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht0 ht1 ht2
        -- Check `countP` for `(q0.edge, q0.dir)` vs `(q0.edge, !q0.dir)`: every port appears once!
        have hNe012 : ∀ {a b : WeightedPort (Fin g.edgeCount)},
            a.map Fin.val = ⟨⟨b.port.edge.val, !b.port.dir⟩, b.weight⟩ →
              a.port.edge = b.port.edge ∧ a.port.dir = !b.port.dir := fun h =>
          ⟨Fin.ext (congrArg (fun x => x.port.edge) h), congrArg (fun x => x.port.dir) h⟩
        have hCnt (q : WeightedPort (Fin g.edgeCount)) :
            (g.vertices[v.val].ports.countP fun p =>
              decide (p.port = (q.map Fin.val).port)) ≤ 1 := by
          have := ncl_port_count_eq_one hv v q.port.edge.isLt q.port.dir
          change (g.vertices[v.val].ports.countP fun p =>
            decide (p.port = ⟨q.port.edge.val, q.port.dir⟩)) ≤ 1
          split_ifs at this <;> omega
        rcases ht0 with h00 | h01 | h02
        · exact hNoDupLoop q0 h00.symm
        · obtain ⟨he01, hd01⟩ := hNe012 h01.symm
          rcases ht2 with h20 | h21 | h22
          · obtain ⟨he20, hd20⟩ := hNe012 h20.symm
            -- `q0` and `q2` are twins, AND `q0` and `q1` are twins, so `q1.port = q2.port`!
            have h12 : (q1.map Fin.val).port = (q2.map Fin.val).port := by
              simp only [WeightedPort.map, Port.map, he01, hd01, he20, hd20]
              cases q2.port.dir <;> rfl
            have hc := hCnt q1
            rw [hvPorts] at hc
            simp only [List.countP_cons, List.countP_nil, decide_true, h12] at hc
            split_ifs at hc <;> omega
          · obtain ⟨he21, hd21⟩ := hNe012 h21.symm
            have h02' : (q0.map Fin.val).port = (q2.map Fin.val).port := by
              simp only [WeightedPort.map, Port.map, Port.mk.injEq]
              refine ⟨congrArg Fin.val (he01.symm.trans he21), ?_⟩
              have hnot : (!q0.port.dir) = (!q2.port.dir) := hd01.symm.trans hd21
              cases hq0 : q0.port.dir <;> cases hq2 : q2.port.dir <;> simp_all
            have hc := hCnt q0
            rw [hvPorts] at hc
            simp only [List.countP_cons, List.countP_nil, decide_true, h02'] at hc
            split_ifs at hc <;> omega
          · exact hNoDupLoop q2 h22.symm
        · obtain ⟨he02, hd02⟩ := hNe012 h02.symm
          rcases ht1 with h10 | h11 | h12
          · obtain ⟨he10, hd10⟩ := hNe012 h10.symm
            have h12 : (q1.map Fin.val).port = (q2.map Fin.val).port := by
              simp only [WeightedPort.map, Port.map, he02, hd02, he10, hd10]
              cases q1.port.dir <;> rfl
            have hc := hCnt q1
            rw [hvPorts] at hc
            simp only [List.countP_cons, List.countP_nil, decide_true, h12] at hc
            split_ifs at hc <;> omega
          · exact hNoDupLoop q1 h11.symm
          · obtain ⟨he12, hd12⟩ := hNe012 h12.symm
            have h01' : (q0.map Fin.val).port = (q1.map Fin.val).port := by
              simp only [WeightedPort.map, Port.map, Port.mk.injEq]
              refine ⟨congrArg Fin.val (he02.symm.trans he12), ?_⟩
              have hnot : (!q0.port.dir) = (!q1.port.dir) := hd02.symm.trans hd12
              cases hq0 : q0.port.dir <;> cases hq1 : q1.port.dir <;> simp_all
            have hc := hCnt q0
            rw [hvPorts] at hc
            simp only [List.countP_cons, List.countP_nil, decide_true, h01'] at hc
            split_ifs at hc <;> omega

/-- Reversing a self-loop edge in a valid `AndOrGraph` always preserves legality (hence
`CanReverse` holds in 1 step). -/
theorem ncl_selfLoop_canReverse {g : AndOrGraph} (hv : g.Valid)
    {e : ℕ} (he : e < g.edgeCount) (hLoop : nclIsLoop g e = true)
    {s : Fin g.edgeCount → Bool} (hLeg : g.graph.Legal s) :
    g.graph.CanReverse s ⟨e, he⟩ := by
  let ef : Fin g.edgeCount := ⟨e, he⟩
  let t : Fin g.edgeCount → Bool := Function.update s ef (!s ef)
  have hSame : ∀ v : Fin g.vertices.length, (g.graph v).inflow t = (g.graph v).inflow s := by
    intro v
    rw [ncl_inflow_eq_decomp hv v t, ncl_inflow_eq_decomp hv v s]
    have hPortEq (p : WeightedPort ℕ) :
        portSelWeight g (if h : p.port.edge < g.edgeCount then
            decide (t ⟨p.port.edge, h⟩ = p.port.dir) else false) p =
        portSelWeight g (if h : p.port.edge < g.edgeCount then
            decide (s ⟨p.port.edge, h⟩ = p.port.dir) else false) p := by
      by_cases hpe : p.port.edge = e
      · simp [portSelWeight, hpe, hLoop]
      · simp only [portSelWeight]
        by_cases hlt : p.port.edge < g.edgeCount
        · have hne : (⟨p.port.edge, hlt⟩ : Fin g.edgeCount) ≠ ef :=
            fun h => hpe (congrArg Fin.val h)
          simp [hlt, t, Function.update_of_ne hne]
        · simp [hlt]
    rw [hPortEq, hPortEq, hPortEq]
  have hLegT : g.graph.Legal t := fun v => by
    change (g.graph v).minInflow ≤ (g.graph v).inflow t
    rw [hSame v]
    exact hLeg v
  have hStep : g.graph.Step s t := ⟨hLeg, hLegT, ef, rfl⟩
  exact ⟨t, Relation.ReflTransGen.single hStep, by simp [t, ef]⟩

/-! ### Polynomial-Time Computability of `andOrNCLEdgeToEF1` -/

private theorem range_nat_polyTime {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encNat) := by
  have h1 : ComputableInPolyTime (fun x => (List.range (f x)).map id) encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hf)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary))
  simpa only [List.map_id] using h1

private theorem andOrGraph_vertices_polyTime :
    ComputableInPolyTime AndOrGraph.vertices encAndOrGraph (encList (encVertex encNat)) := by
  fun_prop

private theorem vertex_ports_polyTime :
    ComputableInPolyTime (Vertex.ports (E := ℕ)) (encVertex encNat) (encWeightedPorts encNat) := by
  fun_prop

private theorem vertex_minInflow_polyTime :
    ComputableInPolyTime (Vertex.minInflow (E := ℕ)) (encVertex encNat) encNat := by
  fun_prop

private theorem weightedPort_edge_polyTime :
    ComputableInPolyTime (fun p : WeightedPort ℕ => p.port.edge)
      (encWeightedPort encNat) encNat := by
  fun_prop

private theorem weightedPort_dir_polyTime :
    ComputableInPolyTime (fun p : WeightedPort ℕ => p.port.dir)
      (encWeightedPort encNat) encBool := by
  fun_prop

private theorem weightedPort_weight_polyTime :
    ComputableInPolyTime (fun p : WeightedPort ℕ => p.weight)
      (encWeightedPort encNat) encNat := by
  fun_prop

private theorem monotoneBinaryInstance_mk_polyTime {α : Type} {encIn : α ↪ List Bool}
    {gens : α → List (List (List ℕ))} {init : α → List ℕ} {u : α → ℕ}
    (hg : ComputableInPolyTime gens encIn (encList (encList (encList encNat))))
    (hi : ComputableInPolyTime init encIn (encList encNat))
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun x => MonotoneBinaryInstance.mk (gens x) (init x) (u x))
      encIn encMonotoneBinaryInstance := by
  have hmk : ComputableInPolyTime
      (fun p : List (List (List ℕ)) × List ℕ × ℕ => MonotoneBinaryInstance.mk p.1 p.2.1 p.2.2)
      (encPair (encList (encList (encList encNat))) (encPair (encList encNat) encNat))
      encMonotoneBinaryInstance := by
    fun_prop
  exact hmk.comp (hg.prod (hi.prod hu))

private theorem nclEndOfDir_polyTime {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {e : α → ℕ} {d : α → Bool}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (he : ComputableInPolyTime e encIn encNat)
    (hd : ComputableInPolyTime d encIn encBool) :
    ComputableInPolyTime (fun x => nclEndOfDir (g x) (e x) (d x)) encIn encNat := by
  unfold nclEndOfDir
  have hlen : ComputableInPolyTime (fun x => (g x).vertices.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encVertex encNat)).comp
      (andOrGraph_vertices_polyTime.comp hg)
  have hrange := range_nat_polyTime hlen
  have hfind : ComputableInPolyTime
      (fun x => (List.range (g x).vertices.length).find? fun v =>
        ((g x).vertices.getD v ⟨[], 0⟩).ports.any fun p =>
          decide (p.port.edge = e x) && decide (p.port.dir = d x))
      encIn (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hrange ?_
    let encP := encPair encIn encNat
    have hvs : ComputableInPolyTime (fun q : α × ℕ => (g q.1).vertices)
        encP (encList (encVertex encNat)) :=
      andOrGraph_vertices_polyTime.comp (hg.comp (ComputableInPolyTime.fst encIn encNat))
    have hv : ComputableInPolyTime (fun q : α × ℕ => (g q.1).vertices.getD q.2 ⟨[], 0⟩)
        encP (encVertex encNat) :=
      ComputableInPolyTime.listGetD_binary (encA := encVertex encNat) ⟨[], 0⟩ hvs
        (ComputableInPolyTime.snd encIn encNat)
    have hps : ComputableInPolyTime (fun q : α × ℕ => ((g q.1).vertices.getD q.2 ⟨[], 0⟩).ports)
        encP (encWeightedPorts encNat) :=
      vertex_ports_polyTime.comp hv
    refine ComputableInPolyTime.anyWithInput hps ?_
    let encQ := encPair encP (encWeightedPort encNat)
    have hpe : ComputableInPolyTime (fun r : (α × ℕ) × WeightedPort ℕ => r.2.port.edge)
        encQ encNat := weightedPort_edge_polyTime.comp (ComputableInPolyTime.snd encP _)
    have hpd : ComputableInPolyTime (fun r : (α × ℕ) × WeightedPort ℕ => r.2.port.dir)
        encQ encBool := weightedPort_dir_polyTime.comp (ComputableInPolyTime.snd encP _)
    have he' : ComputableInPolyTime (fun r : (α × ℕ) × WeightedPort ℕ => e r.1.1) encQ encNat :=
      he.comp ((ComputableInPolyTime.fst encIn encNat).comp (ComputableInPolyTime.fst encP _))
    have hd' : ComputableInPolyTime (fun r : (α × ℕ) × WeightedPort ℕ => d r.1.1) encQ encBool :=
      hd.comp ((ComputableInPolyTime.fst encIn encNat).comp (ComputableInPolyTime.fst encP _))
    exact (hpe.decide_eq' he').bool_and' (hpd.decide_eq' hd')
  exact ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)

private theorem nclIsLoop_polyTime {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {e : α → ℕ}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun x => nclIsLoop (g x) (e x)) encIn encBool := by
  unfold nclIsLoop
  exact (nclEndOfDir_polyTime hg he (.const false)).decide_eq'
    (nclEndOfDir_polyTime hg he (.const true))

private theorem checkNCLEdgeInput_polyTime :
    ComputableInPolyTime checkNCLEdgeInput encAndOrNCLEdge encBool := by
  unfold checkNCLEdgeInput
  have hg : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.graph)
      encAndOrNCLEdge encAndOrGraph := by fun_prop
  have he : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.edge)
      encAndOrNCLEdge encNat := by fun_prop
  have hec : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.graph.edgeCount)
      encAndOrNCLEdge encNat := by fun_prop
  have hinitL : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.initial)
      encAndOrNCLEdge (encList encBool) := by fun_prop
  have hinitBits : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.initial)
      encAndOrNCLEdge encBits :=
    (bits_encList_polyTime encBool).2.comp hinitL
  have hlen : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.initial.length)
      encAndOrNCLEdge encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encBool).comp hinitL)
  have h1 := AndOrGraph.computableInPolyTime_checkValid.comp hg
  have h2 := ComputableInPolyTime.binary_lt' he hec
  have h3 := hlen.decide_eq' hec
  have h4 := AndOrGraph.computableInPolyTime_checkLegal hg hinitBits
  exact ((h1.bool_and' h2).bool_and' h3).bool_and' h4

private theorem portLoopWeight_polyTime {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {p : α → WeightedPort ℕ}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (hp : ComputableInPolyTime p encIn (encWeightedPort encNat)) :
    ComputableInPolyTime (fun x => portLoopWeight (g x) (p x)) encIn encNat := by
  unfold portLoopWeight
  have hpe := weightedPort_edge_polyTime.comp hp
  have hpd := weightedPort_dir_polyTime.comp hp
  have hpw := weightedPort_weight_polyTime.comp hp
  have hcond := (nclIsLoop_polyTime hg hpe).bool_and' (ComputableInPolyTime.bool_not.comp hpd)
  exact ComputableInPolyTime.ite hcond hpw (.const 0)

private theorem portSelWeight_polyTime {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {p : α → WeightedPort ℕ} (sel : Bool)
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (hp : ComputableInPolyTime p encIn (encWeightedPort encNat)) :
    ComputableInPolyTime (fun x => portSelWeight (g x) sel (p x)) encIn encNat := by
  unfold portSelWeight
  have hpe := weightedPort_edge_polyTime.comp hp
  have hpw := weightedPort_weight_polyTime.comp hp
  have hcond := (ComputableInPolyTime.const sel).bool_and'
    (ComputableInPolyTime.bool_not.comp (nclIsLoop_polyTime hg hpe))
  exact ComputableInPolyTime.ite hcond hpw (.const 0)

private theorem portSelItem_polyTime {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {off : α → ℕ} {p : α → WeightedPort ℕ} (sel : Bool)
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (hoff : ComputableInPolyTime off encIn encNat)
    (hp : ComputableInPolyTime p encIn (encWeightedPort encNat)) :
    ComputableInPolyTime (fun x => portSelItem (g x) (off x) sel (p x))
      encIn (encList encNat) := by
  unfold portSelItem
  have hpe := weightedPort_edge_polyTime.comp hp
  have hcond := (ComputableInPolyTime.const sel).bool_and'
    (ComputableInPolyTime.bool_not.comp (nclIsLoop_polyTime hg hpe))
  have hitem := (ComputableInPolyTime.cons encNat).comp
    ((hoff.binary_add' hpe).prod (.const []))
  exact ComputableInPolyTime.ite hcond hitem (.const [])

private theorem nclVertexGens_polyTime :
    ComputableInPolyTime (fun q : AndOrGraph × ℕ => nclVertexGens q.1 q.2)
      (encPair encAndOrGraph encNat) (encList (encList encNat)) := by
  let encQ := encPair encAndOrGraph encNat
  have hg : ComputableInPolyTime (fun q : AndOrGraph × ℕ => q.1) encQ encAndOrGraph :=
    ComputableInPolyTime.fst encAndOrGraph encNat
  have hv : ComputableInPolyTime (fun q : AndOrGraph × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.snd encAndOrGraph encNat
  have hnv : ComputableInPolyTime (fun q : AndOrGraph × ℕ => q.1.vertices.length) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list (encVertex encNat)).comp
        (andOrGraph_vertices_polyTime.comp hg))
  have hN := hnv.binary_add' (.const 4)
  have h2N := (ComputableInPolyTime.const 2).binary_mul' hN
  have hLock := hnv.binary_add' (.const 1)
  have h2Lock := (ComputableInPolyTime.const 2).binary_mul' hLock
  have h2Lock1 := h2Lock.binary_add' (.const 1)
  have hL0 := (ComputableInPolyTime.cons encNat).comp (h2Lock.prod (.const []))
  have hL1 := (ComputableInPolyTime.cons encNat).comp (h2Lock1.prod (.const []))
  have hHead := (ComputableInPolyTime.cons (encList encNat)).comp
    (hL0.prod ((ComputableInPolyTime.cons (encList encNat)).comp (hL1.prod (.const []))))
  have hvRec : ComputableInPolyTime (fun q : AndOrGraph × ℕ => q.1.vertices.getD q.2 ⟨[], 0⟩)
      encQ (encVertex encNat) :=
    ComputableInPolyTime.listGetD_binary (encA := encVertex encNat) ⟨[], 0⟩
      (andOrGraph_vertices_polyTime.comp hg) hv
  have hports := vertex_ports_polyTime.comp hvRec
  have hmin := vertex_minInflow_polyTime.comp hvRec
  let dummy : WeightedPort ℕ := ⟨⟨0, false⟩, 0⟩
  have hp0 := ComputableInPolyTime.listGetD_binary (encA := encWeightedPort encNat) dummy
    hports (.const 0)
  have hp1 := ComputableInPolyTime.listGetD_binary (encA := encWeightedPort encNat) dummy
    hports (.const 1)
  have hp2 := ComputableInPolyTime.listGetD_binary (encA := encWeightedPort encNat) dummy
    hports (.const 2)
  have hTagVal := (ComputableInPolyTime.const 2).binary_mul'
    ((ComputableInPolyTime.const 1).binary_add' hv)
  have hTag := (ComputableInPolyTime.cons encNat).comp (hTagVal.prod (.const []))
  have hMasks : ComputableInPolyTime
      (fun q : AndOrGraph × ℕ =>
        let vRec := q.1.vertices.getD q.2 ⟨[], 0⟩
        let p0 := vRec.ports.getD 0 dummy
        let p1 := vRec.ports.getD 1 dummy
        let p2 := vRec.ports.getD 2 dummy
        masks3.flatMap fun m =>
          let w := portLoopWeight q.1 p0 + portLoopWeight q.1 p1 + portLoopWeight q.1 p2 +
            portSelWeight q.1 m.1 p0 + portSelWeight q.1 m.2.1 p1 + portSelWeight q.1 m.2.2 p2
          if vRec.minInflow ≤ w then
            [[2 * (1 + q.2)] ++
              portSelItem q.1 (2 * (q.1.vertices.length + 4)) m.1 p0 ++
              portSelItem q.1 (2 * (q.1.vertices.length + 4)) m.2.1 p1 ++
              portSelItem q.1 (2 * (q.1.vertices.length + 4)) m.2.2 p2]
          else [])
      encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapConst masks3 fun m _ => ?_
    have hw0 := (portLoopWeight_polyTime hg hp0).binary_add' (portLoopWeight_polyTime hg hp1)
    have hw1 := hw0.binary_add' (portLoopWeight_polyTime hg hp2)
    have hw2 := hw1.binary_add' (portSelWeight_polyTime m.1 hg hp0)
    have hw3 := hw2.binary_add' (portSelWeight_polyTime m.2.1 hg hp1)
    have hw4 := hw3.binary_add' (portSelWeight_polyTime m.2.2 hg hp2)
    have hcond := ComputableInPolyTime.binary_le' hmin hw4
    have hlist0 := (ComputableInPolyTime.listAppend encNat).comp
      (hTag.prod (portSelItem_polyTime m.1 hg h2N hp0))
    have hlist1 := (ComputableInPolyTime.listAppend encNat).comp
      (hlist0.prod (portSelItem_polyTime m.2.1 hg h2N hp1))
    have hlist2 := (ComputableInPolyTime.listAppend encNat).comp
      (hlist1.prod (portSelItem_polyTime m.2.2 hg h2N hp2))
    have hsing := (ComputableInPolyTime.cons (encList encNat)).comp (hlist2.prod (.const []))
    exact (ComputableInPolyTime.ite hcond hsing (.const [])).of_enc_eq fun _ => by simp
  have hAll := (ComputableInPolyTime.listAppend (encList encNat)).comp (hHead.prod hMasks)
  exact hAll.of_enc_eq fun _ => rfl

private theorem nclIsAllowed_polyTime {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {ne u gIdx : α → ℕ}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (hne : ComputableInPolyTime ne encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat)
    (hgIdx : ComputableInPolyTime gIdx encIn encNat) :
    ComputableInPolyTime (fun x => nclIsAllowed (g x) (ne x) (u x) (gIdx x)) encIn encBool := by
  unfold nclIsAllowed
  have hnv : ComputableInPolyTime (fun x => (g x).vertices.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list (encVertex encNat)).comp
        (andOrGraph_vertices_polyTime.comp hg))
  have hN := hnv.binary_add' (.const 4)
  have h2N := (ComputableInPolyTime.const 2).binary_mul' hN
  have hM := h2N.binary_add' hne
  have h2u := (ComputableInPolyTime.const 2).binary_mul' hu
  have h2u1 := h2u.binary_add' (.const 1)
  have hsub := ComputableInPolyTime.binary_sub' hgIdx h2N
  have heF := (ComputableInPolyTime.const 1).binary_add'
    (nclEndOfDir_polyTime hg hsub (.const false))
  have heT := (ComputableInPolyTime.const 1).binary_add'
    (nclEndOfDir_polyTime hg hsub (.const true))
  have hc1 := hgIdx.decide_eq' h2u
  have hc2 := hgIdx.decide_eq' h2u1
  have hc3 := (ComputableInPolyTime.binary_le' h2N hgIdx).bool_and'
    (ComputableInPolyTime.binary_lt' hgIdx hM)
  have hc4 := (hu.decide_eq' heF).bool_or' (hu.decide_eq' heT)
  exact (hc1.bool_or' hc2).bool_or' (hc3.bool_and' hc4)

private theorem nclPoliceGens_polyTime {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {ne p : α → ℕ}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (hneU : ComputableInPolyTime ne encIn encUnary)
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => nclPoliceGens (g x) (ne x) (p x))
      encIn (encList (encList encNat)) := by
  unfold nclPoliceGens
  have hnvU : ComputableInPolyTime (fun x => (g x).vertices.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encVertex encNat)).comp
      (andOrGraph_vertices_polyTime.comp hg)
  have hNU : ComputableInPolyTime (fun x => (g x).vertices.length + 4) encIn encUnary :=
    hnvU.unary_add' (.const 4)
  have hrangeN := range_nat_polyTime hNU
  refine ComputableInPolyTime.flatMapWithInput hrangeN ?_
  let encP := encPair encIn encNat
  have hg' := hg.comp (ComputableInPolyTime.fst encIn encNat)
  have hneU' := hneU.comp (ComputableInPolyTime.fst encIn encNat)
  have hp' := hp.comp (ComputableInPolyTime.fst encIn encNat)
  have hu : ComputableInPolyTime (fun q : α × ℕ => q.2) encP encNat :=
    ComputableInPolyTime.snd encIn encNat
  have hMU : ComputableInPolyTime (fun q : α × ℕ => 2 * ((g q.1).vertices.length + 4) + ne q.1)
      encP encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul'
      (hNU.comp (ComputableInPolyTime.fst encIn encNat))).unary_add' hneU'
  have hrangeM := range_nat_polyTime hMU
  have hinner : ComputableInPolyTime
      (fun q : α × ℕ =>
        (List.range (2 * ((g q.1).vertices.length + 4) + ne q.1)).flatMap fun gIdx =>
          if nclIsAllowed (g q.1) (ne q.1) q.2 gIdx then []
          else [[2 * q.2, 2 * q.2 + 1], [2 * q.2, gIdx], [2 * q.2 + 1, gIdx]])
      encP (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrangeM ?_
    let encQ := encPair encP encNat
    have hg'' := hg'.comp (ComputableInPolyTime.fst encP encNat)
    have hne'' : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => ne r.1.1) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hneU'.comp (ComputableInPolyTime.fst encP encNat))
    have hu'' := hu.comp (ComputableInPolyTime.fst encP encNat)
    have hgIdx : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => r.2) encQ encNat :=
      ComputableInPolyTime.snd encP encNat
    have hall := nclIsAllowed_polyTime hg'' hne'' hu'' hgIdx
    have h2u := (ComputableInPolyTime.const 2).binary_mul' hu''
    have h2u1 := h2u.binary_add' (.const 1)
    have hP1 := (ComputableInPolyTime.cons encNat).comp
      (h2u.prod ((ComputableInPolyTime.cons encNat).comp (h2u1.prod (.const []))))
    have hP2 := (ComputableInPolyTime.cons encNat).comp
      (h2u.prod ((ComputableInPolyTime.cons encNat).comp (hgIdx.prod (.const []))))
    have hP3 := (ComputableInPolyTime.cons encNat).comp
      (h2u1.prod ((ComputableInPolyTime.cons encNat).comp (hgIdx.prod (.const []))))
    have h3 : ComputableInPolyTime
        (fun r : (α × ℕ) × ℕ =>
          [[2 * r.1.2, 2 * r.1.2 + 1], [2 * r.1.2, r.2], [2 * r.1.2 + 1, r.2]])
        encQ (encList (encList encNat)) :=
      (ComputableInPolyTime.cons (encList encNat)).comp
        (hP1.prod ((ComputableInPolyTime.cons (encList encNat)).comp
          (hP2.prod ((ComputableInPolyTime.cons (encList encNat)).comp (hP3.prod (.const []))))))
    exact ComputableInPolyTime.ite hall (.const []) h3
  exact (ComputableInPolyTime.ite (hu.decide_eq' hp') (.const []) hinner).of_enc_eq fun _ => by simp

private theorem buildTransferInst_polyTime :
    ComputableInPolyTime buildTransferInst encAndOrNCLEdge encMonotoneBinaryInstance := by
  have hg : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.graph)
      encAndOrNCLEdge encAndOrGraph := by fun_prop
  have he : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.edge)
      encAndOrNCLEdge encNat := by fun_prop
  have hinitL : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.initial)
      encAndOrNCLEdge (encList encBool) := by fun_prop
  have hnvU : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.graph.vertices.length)
      encAndOrNCLEdge encUnary :=
    (ComputableInPolyTime.length_list (encVertex encNat)).comp
      (andOrGraph_vertices_polyTime.comp hg)
  have hneU : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.initial.length)
      encAndOrNCLEdge encUnary :=
    (ComputableInPolyTime.length_list encBool).comp hinitL
  have hnvB := ComputableInPolyTime.unary_to_binary.comp hnvU
  have hNU := hnvU.unary_add' (.const 4)
  have hNB := hnvB.binary_add' (.const 4)
  have h2NB := (ComputableInPolyTime.const 2).binary_mul' hNB
  have hbit : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.initial.getD x.edge false)
      encAndOrNCLEdge encBool :=
    ComputableInPolyTime.listGetD_binary (encA := encBool) false hinitL he
  have hvStart := ComputableInPolyTime.ite hbit
    (nclEndOfDir_polyTime hg he (.const true))
    (nclEndOfDir_polyTime hg he (.const false))
  have haStart := (ComputableInPolyTime.const 1).binary_add' hvStart
  have h2a := (ComputableInPolyTime.const 2).binary_mul' haStart
  have h2a1 := h2a.binary_add' (.const 1)
  have hPair0 := (ComputableInPolyTime.cons encNat).comp
    (h2a.prod ((ComputableInPolyTime.cons encNat).comp (h2a1.prod (.const []))))
  have hSing0 := (ComputableInPolyTime.cons encNat).comp
    ((h2NB.binary_add' he).prod (.const []))
  have hg0 := (ComputableInPolyTime.cons (encList encNat)).comp
    (hPair0.prod ((ComputableInPolyTime.cons (encList encNat)).comp (hSing0.prod (.const []))))
  have hgVerts : ComputableInPolyTime
      (fun x : AndOrNCLEdge.Instance =>
        (List.range x.graph.vertices.length).map (nclVertexGens x.graph))
      encAndOrNCLEdge (encList (encList (encList encNat))) := by
    refine ComputableInPolyTime.mapWithInput (range_nat_polyTime hnvU) ?_
    have hm : ComputableInPolyTime (fun q : AndOrNCLEdge.Instance × ℕ => (q.1.graph, q.2))
        (encPair encAndOrNCLEdge encNat) (encPair encAndOrGraph encNat) :=
      (hg.comp (ComputableInPolyTime.fst encAndOrNCLEdge encNat)).prod
        (ComputableInPolyTime.snd encAndOrNCLEdge encNat)
    exact (nclVertexGens_polyTime.comp hm).of_enc_eq fun _ => rfl
  have hgP1 := nclPoliceGens_polyTime hg hneU (hnvB.binary_add' (.const 2))
  have hgP2 := nclPoliceGens_polyTime hg hneU (hnvB.binary_add' (.const 3))
  have hTail := (ComputableInPolyTime.cons (encList (encList encNat))).comp
    ((ComputableInPolyTime.const []).prod
      ((ComputableInPolyTime.cons (encList (encList encNat))).comp
        (hgP1.prod ((ComputableInPolyTime.cons (encList (encList encNat))).comp
          (hgP2.prod (.const []))))))
  have hGens := (ComputableInPolyTime.cons (encList (encList encNat))).comp
    (hg0.prod ((ComputableInPolyTime.listAppend (encList (encList encNat))).comp
      (hgVerts.prod hTail)))
  have hInitTags : ComputableInPolyTime
      (fun x : AndOrNCLEdge.Instance =>
        (List.range (x.graph.vertices.length + 4)).flatMap fun a => [a, a])
      encAndOrNCLEdge (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (range_nat_polyTime hNU) ?_
    have ha := ComputableInPolyTime.snd encAndOrNCLEdge encNat
    exact (ComputableInPolyTime.cons encNat).comp
      (ha.prod ((ComputableInPolyTime.cons encNat).comp (ha.prod (.const []))))
  have hInitEdges : ComputableInPolyTime
      (fun x : AndOrNCLEdge.Instance =>
        (List.range x.initial.length).map fun e =>
          1 + if x.initial.getD e false then nclEndOfDir x.graph e true
            else nclEndOfDir x.graph e false)
      encAndOrNCLEdge (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (range_nat_polyTime hneU) ?_
    let encP := encPair encAndOrNCLEdge encNat
    have hg' := hg.comp (ComputableInPolyTime.fst encAndOrNCLEdge encNat)
    have hinit' := hinitL.comp (ComputableInPolyTime.fst encAndOrNCLEdge encNat)
    have he' := ComputableInPolyTime.snd encAndOrNCLEdge encNat
    have hb' := ComputableInPolyTime.listGetD_binary (encA := encBool) false hinit' he'
    exact (ComputableInPolyTime.const 1).binary_add'
      (ComputableInPolyTime.ite hb'
        (nclEndOfDir_polyTime hg' he' (.const true))
        (nclEndOfDir_polyTime hg' he' (.const false)))
  have hInit := (ComputableInPolyTime.listAppend encNat).comp (hInitTags.prod hInitEdges)
  have hRes := monotoneBinaryInstance_mk_polyTime hGens hInit (.const 0)
  exact hRes.of_enc_eq fun _ => rfl

/-- The transfers-only reduction `andOrNCLEdgeToEF1` is computable in polynomial time. -/
theorem computableInPolyTime_andOrNCLEdgeToEF1 :
    ComputableInPolyTime andOrNCLEdgeToEF1 encAndOrNCLEdge encMonotoneBinaryInstance := by
  have hg : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.graph)
      encAndOrNCLEdge encAndOrGraph := by fun_prop
  have he : ComputableInPolyTime (fun x : AndOrNCLEdge.Instance => x.edge)
      encAndOrNCLEdge encNat := by fun_prop
  have hinner := ComputableInPolyTime.ite (nclIsLoop_polyTime hg he)
    (.const yesEF1TransferInst) buildTransferInst_polyTime
  have hall := ComputableInPolyTime.ite
    (ComputableInPolyTime.bool_not.comp checkNCLEdgeInput_polyTime)
    (.const noEF1TransferInst) hinner
  exact hall.of_enc_eq fun _ => rfl

end Papers.arxiv_2410_14421
