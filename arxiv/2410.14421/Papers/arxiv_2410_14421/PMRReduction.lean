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

public import Papers.arxiv_2410_14421.PMR
public import Papers.arxiv_2410_14421.PSPACETransfers
import CslibFrontier.Computability.Complexity.Problems.NCL.Instance.StepPolyTime
import CslibFrontier.Computability.Complexity.Problems.NCL.Instance.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Reduction `AndOrNCL → PMR`

This module constructs the polynomial-time reduction `andOrNCLToPMR : AndOrNCL.Instance →
PMRInstance` used in `Papers.arxiv_2410_14421.PMRHardness` to prove unconditionally under
standard Lean axioms that Perfect Matching Reconfiguration (`PMRLang`) is `PSPACEComplete`.

## Main definitions

* `noPMRInst`: fixed valid 6-cycle NO-instance of `PMRLang` (`n = 3`, zero 4-cycles).
* `checkNCLConfigInput`: polynomial-time recognizer of valid legal `AndOrNCL.Instance` inputs.
* `edgeClauses`: disjunctive normal form of legality constraints for reversing edge `e`.
* `buildPMRInst`: uniform-stride global-token + guarded private-rotator bipartite graph gadget.
* `andOrNCLToPMR`: complete reduction `AndOrNCL.Instance → PMRInstance`.

## Main results

* `noPMRInst_valid`, `noPMRInst_not_mem`: correctness of the fixed NO-instance.
* `checkNCLConfigInput_eq_true_iff`: semantic characterization of `checkNCLConfigInput`.
* `computableInPolyTime_andOrNCLToPMR`: polynomial-time certificate for `andOrNCLToPMR`.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.Complexity
open Cslib.Complexity.NCL
open _root_.Turing.MultiTapeTM

/-! ### Fixed NO-Instance of `PMRLang` (6-Cycle on `n = 3`) -/

/-- Fixed valid NO-instance of `PMRLang`: the 6-cycle on `3 + 3` vertices has exactly two perfect
matchings `[0, 1, 2]` and `[1, 2, 0]`, and zero 4-cycles between them. -/
@[expose] def noPMRInst : PMRInstance :=
  ⟨3, [(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (2, 0)], [0, 1, 2], [1, 2, 0]⟩

/-- `noPMRInst` is a structurally valid `PMRInstance`. -/
theorem noPMRInst_valid : noPMRInst.Valid :=
  (noPMRInst.checkValid_eq_true_iff).1 (by decide)

/-- `noPMRInst` is a NO-instance of `PMRLang`. -/
theorem noPMRInst_not_mem : noPMRInst ∉ PMRLang := by
  rintro ⟨_, hReach⟩
  have hNoStep : ∀ m, ¬ noPMRInst.PMRStep [0, 1, 2] m := by
    intro m ⟨_, hm, i, j, hi, hj, hij, hs1, hs2, _⟩
    have hmLen : m.length = 3 := hm.length_eq
    have hi3 : i < 3 := hi
    have hj3 : j < 3 := hj
    have hiLt : i < m.length := by omega
    have hjLt : j < m.length := by omega
    have hei : (i, m[i]) ∈ noPMRInst.edges := hm.2 i hiLt
    have hej : (j, m[j]) ∈ noPMRInst.edges := hm.2 j hjLt
    rw [← List.getD_eq_getElem _ 0 hiLt, hs1] at hei
    rw [← List.getD_eq_getElem _ 0 hjLt, hs2] at hej
    have hcases : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (j = 0 ∨ j = 1 ∨ j = 2) := by omega
    rcases hcases with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> simp [noPMRInst] at hij hei hej
  rcases Relation.ReflTransGen.cases_head hReach with hEq | ⟨m, hstep, _⟩
  · simp [noPMRInst] at hEq
  · exact hNoStep m hstep

/-! ### Input Validation and Edge-Reversal Clauses -/

/-- Check whether `x : AndOrNCL.Instance` is a valid graph with legal initial and target bit
vectors of length `edgeCount`. -/
@[expose] def checkNCLConfigInput (x : AndOrNCL.Instance) : Bool :=
  x.graph.checkValid &&
    decide (x.initial.length = x.graph.edgeCount) &&
    decide (x.target.length = x.graph.edgeCount) &&
    x.graph.checkLegal x.initial &&
    x.graph.checkLegal x.target

/-- `checkNCLConfigInput` recognizes valid legal `AndOrNCL` instances. -/
theorem checkNCLConfigInput_eq_true_iff (x : AndOrNCL.Instance) :
    checkNCLConfigInput x = true ↔
      x.graph.Valid ∧ x.initial.length = x.graph.edgeCount ∧
        x.target.length = x.graph.edgeCount ∧
        x.graph.graph.Legal (x.graph.config x.initial) ∧
        x.graph.graph.Legal (x.graph.config x.target) := by
  simp only [checkNCLConfigInput, Bool.and_eq_true, AndOrGraph.checkValid_eq_true_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hv, h1⟩, h2⟩, hl1⟩, hl2⟩
    exact ⟨hv, h1, h2, (AndOrGraph.checkLegal_eq_true_iff x.graph hv.1 x.initial).1 hl1,
      (AndOrGraph.checkLegal_eq_true_iff x.graph hv.1 x.target).1 hl2⟩
  · rintro ⟨hv, h1, h2, hl1, hl2⟩
    exact ⟨⟨⟨⟨hv, h1⟩, h2⟩, (AndOrGraph.checkLegal_eq_true_iff x.graph hv.1 x.initial).2 hl1⟩,
      (AndOrGraph.checkLegal_eq_true_iff x.graph hv.1 x.target).2 hl2⟩

/-- All 4 Boolean subsets of the 2 remaining ports of a 3-port vertex. -/
@[expose] def masks2 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- Remaining ports of `vRec` after removing port `(e, d)`. -/
@[expose] def otherPorts (vRec : Vertex ℕ) (e : ℕ) (d : Bool) : List (WeightedPort ℕ) :=
  vRec.ports.filter fun p => !(decide (p.port.edge = e) && decide (p.port.dir = d))

/-- Non-loop literal list `(edge, dir)` emitted for port `p` when selected by `sel`. -/
@[expose] def portLit (g : AndOrGraph) (sel : Bool) (p : WeightedPort ℕ) : List (ℕ × Bool) :=
  if sel && !nclIsLoop g p.port.edge then [(p.port.edge, p.port.dir)] else []

/-- Merge two literal lists with distinct edge indices into `[]` if they contain contradictory
literals on the same edge, or `[l0 ++ dedup l1]` with pairwise distinct edge indices otherwise. -/
@[expose] def mergeClause (l0 l1 : List (ℕ × Bool)) : List (List (ℕ × Bool)) :=
  if l0.any (fun a => l1.any (fun b => decide (a.1 = b.1) && !(decide (a.2 = b.2)))) then []
  else [l0 ++ l1.filter (fun b => !(l0.any (fun a => decide (a.1 = b.1))))]

/-- Clauses ensuring vertex `v` meets `minInflow` without port `(e, d)`. -/
@[expose] def vertexEdgeClauses (g : AndOrGraph) (v e : ℕ) (d : Bool) :
    List (List (ℕ × Bool)) :=
  let vRec := g.vertices.getD v ⟨[], 0⟩
  let rem := otherPorts vRec e d
  let dummy : WeightedPort ℕ := ⟨⟨0, false⟩, 0⟩
  let p0 := rem.getD 0 dummy
  let p1 := rem.getD 1 dummy
  masks2.flatMap fun m =>
    let w := portLoopWeight g p0 + portLoopWeight g p1 +
      portSelWeight g m.1 p0 + portSelWeight g m.2 p1
    if vRec.minInflow ≤ w then mergeClause (portLit g m.1 p0) (portLit g m.2 p1) else []

/-- Clauses ensuring both endpoints of edge `e` remain satisfied without edge `e` (or `[[]]` for
a self-loop, which is always legally reversible). -/
@[expose] def edgeClauses (g : AndOrGraph) (e : ℕ) : List (List (ℕ × Bool)) :=
  if nclIsLoop g e then [[]]
  else
    let c0 := vertexEdgeClauses g (nclEndOfDir g e false) e false
    let c1 := vertexEdgeClauses g (nclEndOfDir g e true) e true
    c0.flatMap fun l0 => c1.flatMap fun l1 => mergeClause l0 l1

/-! ### Uniform-Stride Guarded Private-Rotator `PMR` Gadget -/

/-- Uniform half-length `L = 192 * ne + 3` of every edge cycle `C_e`. -/
@[expose] def pmrCycleLen (ne : ℕ) : ℕ := 192 * ne + 3

/-- Total number of vertices per bipartition side: token `0`, `ne` cycles of length `L`,
`16 * ne` clause guards, and `16 * ne` clause rotators. -/
@[expose] def pmrNumVerts (ne : ℕ) : ℕ := 1 + ne * pmrCycleLen ne + 32 * ne

/-- Starting vertex index `base(e)` of cycle `C_e`. -/
@[expose] def pmrBase (ne e : ℕ) : ℕ := 1 + e * pmrCycleLen ne

/-- Guard vertex index `guard(e, ci)` for clause `ci < 16` of edge `e < ne`. -/
@[expose] def pmrGuard (ne e ci : ℕ) : ℕ := 1 + ne * pmrCycleLen ne + (e * 16 + ci)

/-- Rotator vertex index `rot(e, ci)` for clause `ci < 16` of edge `e < ne`. -/
@[expose] def pmrRot (ne e ci : ℕ) : ℕ := 1 + ne * pmrCycleLen ne + 16 * ne + (e * 16 + ci)

/-- Private offset `2 + 3 * slot` inside the referenced edge's cycle for literal `k < 4` of
clause `ci < 16` of edge `e < ne`. -/
@[expose] def pmrLitPos (e ci k : ℕ) : ℕ := 2 + 3 * ((e * 16 + ci) * 4 + k)

/-- Ordered list of `(p, q)` pairs `(guard, guard) :: lits ++ [(rot, rot)]` for clause `cl` at
`(e, ci)`. -/
@[expose] def pmrClausePQs (ne e ci : ℕ) (cl : List (ℕ × Bool)) : List (ℕ × ℕ) :=
  let gV := pmrGuard ne e ci
  let rV := pmrRot ne e ci
  let litPQs := (List.range cl.length).map fun k =>
    let lit := cl.getD k (0, false)
    let pos := pmrBase ne lit.1 + pmrLitPos e ci k
    (pos, if lit.2 then pos + 1 else pos)
  (gV, gV) :: litPQs ++ [(rV, rV)]

/-- Chain edges `(p, prev_q), (b, q), (b + L - 1, q)` for an active clause's `(p, q)` list. -/
@[expose] def pmrChainEdges (b L : ℕ) (pqs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let prevs := 0 :: pqs.map Prod.snd
  (prevs.zip pqs).flatMap fun r => [(r.2.1, r.1), (b, r.2.2), (b + (L - 1), r.2.2)]

/-- Cycle edges and token entry/exit edges for edge `e < ne`. -/
@[expose] def pmrCycleEdges (ne e : ℕ) : List (ℕ × ℕ) :=
  let L := pmrCycleLen ne
  let b := pmrBase ne e
  let cyc := (List.range L).flatMap fun r =>
    [(b + r, b + r), (b + r, b + if r + 1 < L then r + 1 else 0)]
  [(0, b), (b, 0), (b + (L - 1), 0)] ++ cyc

/-- All edges associated with clause slot `(e, ci)` (`ci < 16`): fixed self-loops on `guard`/`rot`,
plus chain edges and rotation edges `(b + r, rot)` whenever `ci < (edgeClauses g e).length`. -/
@[expose] def pmrClauseSlotEdges (g : AndOrGraph) (ne e ci : ℕ) : List (ℕ × ℕ) :=
  let L := pmrCycleLen ne
  let b := pmrBase ne e
  let gV := pmrGuard ne e ci
  let rV := pmrRot ne e ci
  let cls := edgeClauses g e
  if ci < cls.length then
    let pqs := pmrClausePQs ne e ci (cls.getD ci [])
    let rotEdges := (List.range L).map fun r => (b + r, rV)
    [(gV, gV), (rV, rV)] ++ pmrChainEdges b L pqs ++ rotEdges
  else
    [(gV, gV), (rV, rV)]

/-- Canonical idle perfect matching encoding bit vector `bits` (with `ne` edges). -/
@[expose] def pmrIdleMatching (ne : ℕ) (bits : List Bool) : List ℕ :=
  let L := pmrCycleLen ne
  let cycPart := (List.range ne).flatMap fun e =>
    let b := pmrBase ne e
    let dir := bits.getD e false
    (List.range L).map fun r =>
      if dir then b + if r + 1 < L then r + 1 else 0 else b + r
  let auxPart := (List.range (32 * ne)).map fun t => 1 + ne * L + t
  0 :: cycPart ++ auxPart

/-- Core `PMRInstance` constructed from an `AndOrNCL.Instance` (using `ne := x.initial.length` so
every `List.range` bound is unary in the input encoding). -/
@[expose] def buildPMRInst (x : AndOrNCL.Instance) : PMRInstance :=
  let g := x.graph
  let ne := x.initial.length
  let cycEdges := (List.range ne).flatMap (pmrCycleEdges ne)
  let clauseEdges := (List.range ne).flatMap fun e =>
    (List.range 16).flatMap fun ci => pmrClauseSlotEdges g ne e ci
  { n := pmrNumVerts ne
    edges := (0, 0) :: cycEdges ++ clauseEdges
    initial := pmrIdleMatching ne x.initial
    target := pmrIdleMatching ne x.target }

/-- Complete polynomial-time reduction `AndOrNCL → PMRLang`. -/
@[expose] def andOrNCLToPMR (x : AndOrNCL.Instance) : PMRInstance :=
  if checkNCLConfigInput x then buildPMRInst x else noPMRInst

/-- Expansion lemma for `masks2`. -/
theorem masks2_eq :
    masks2 = [(false, false), (false, true), (true, false), (true, true)] := rfl

/-- Expansion lemma for `otherPorts`. -/
theorem otherPorts_eq (vRec : Vertex ℕ) (e : ℕ) (d : Bool) :
    otherPorts vRec e d =
      vRec.ports.filter fun p => !(decide (p.port.edge = e) && decide (p.port.dir = d)) := rfl

/-- Expansion lemma for `portLit`. -/
theorem portLit_eq (g : AndOrGraph) (sel : Bool) (p : WeightedPort ℕ) :
    portLit g sel p =
      if sel && !nclIsLoop g p.port.edge then [(p.port.edge, p.port.dir)] else [] := rfl

/-- Expansion lemma for `mergeClause`. -/
theorem mergeClause_eq (l0 l1 : List (ℕ × Bool)) :
    mergeClause l0 l1 =
      if l0.any (fun a => l1.any (fun b => decide (a.1 = b.1) && !(decide (a.2 = b.2)))) then []
      else [l0 ++ l1.filter (fun b => !(l0.any (fun a => decide (a.1 = b.1))))] := rfl

/-- Expansion lemma for `vertexEdgeClauses`. -/
theorem vertexEdgeClauses_eq (g : AndOrGraph) (v e : ℕ) (d : Bool) :
    vertexEdgeClauses g v e d =
      let vRec := g.vertices.getD v ⟨[], 0⟩
      let rem := otherPorts vRec e d
      let dummy : WeightedPort ℕ := ⟨⟨0, false⟩, 0⟩
      let p0 := rem.getD 0 dummy
      let p1 := rem.getD 1 dummy
      masks2.flatMap fun m =>
        let w := portLoopWeight g p0 + portLoopWeight g p1 +
          portSelWeight g m.1 p0 + portSelWeight g m.2 p1
        if vRec.minInflow ≤ w then mergeClause (portLit g m.1 p0) (portLit g m.2 p1) else [] := rfl

/-- Expansion lemma for `edgeClauses`. -/
theorem edgeClauses_eq (g : AndOrGraph) (e : ℕ) :
    edgeClauses g e =
      if nclIsLoop g e then [[]]
      else
        let c0 := vertexEdgeClauses g (nclEndOfDir g e false) e false
        let c1 := vertexEdgeClauses g (nclEndOfDir g e true) e true
        c0.flatMap fun l0 => c1.flatMap fun l1 => mergeClause l0 l1 := rfl

/-- Expansion lemma for `pmrCycleLen`. -/
theorem pmrCycleLen_eq (ne : ℕ) : pmrCycleLen ne = 192 * ne + 3 := rfl

/-- Expansion lemma for `pmrNumVerts`. -/
theorem pmrNumVerts_eq (ne : ℕ) : pmrNumVerts ne = 1 + ne * pmrCycleLen ne + 32 * ne := rfl

/-- Expansion lemma for `pmrBase`. -/
theorem pmrBase_eq (ne e : ℕ) : pmrBase ne e = 1 + e * pmrCycleLen ne := rfl

/-- Expansion lemma for `pmrGuard`. -/
theorem pmrGuard_eq (ne e ci : ℕ) :
    pmrGuard ne e ci = 1 + ne * pmrCycleLen ne + (e * 16 + ci) := rfl

/-- Expansion lemma for `pmrRot`. -/
theorem pmrRot_eq (ne e ci : ℕ) :
    pmrRot ne e ci = 1 + ne * pmrCycleLen ne + 16 * ne + (e * 16 + ci) := rfl

/-- Expansion lemma for `pmrLitPos`. -/
theorem pmrLitPos_eq (e ci k : ℕ) : pmrLitPos e ci k = 2 + 3 * ((e * 16 + ci) * 4 + k) := rfl

/-- Expansion lemma for `pmrClausePQs`. -/
theorem pmrClausePQs_eq (ne e ci : ℕ) (cl : List (ℕ × Bool)) :
    pmrClausePQs ne e ci cl =
      let gV := pmrGuard ne e ci
      let rV := pmrRot ne e ci
      let litPQs := (List.range cl.length).map fun k =>
        let lit := cl.getD k (0, false)
        let pos := pmrBase ne lit.1 + pmrLitPos e ci k
        (pos, if lit.2 then pos + 1 else pos)
      (gV, gV) :: litPQs ++ [(rV, rV)] := rfl

/-- Expansion lemma for `pmrChainEdges`. -/
theorem pmrChainEdges_eq (b L : ℕ) (pqs : List (ℕ × ℕ)) :
    pmrChainEdges b L pqs =
      let prevs := 0 :: pqs.map Prod.snd
      (prevs.zip pqs).flatMap fun r =>
        [(r.2.1, r.1), (b, r.2.2), (b + (L - 1), r.2.2)] := rfl

/-- Expansion lemma for `pmrCycleEdges`. -/
theorem pmrCycleEdges_eq (ne e : ℕ) :
    pmrCycleEdges ne e =
      let L := pmrCycleLen ne
      let b := pmrBase ne e
      let cyc := (List.range L).flatMap fun r =>
        [(b + r, b + r), (b + r, b + if r + 1 < L then r + 1 else 0)]
      [(0, b), (b, 0), (b + (L - 1), 0)] ++ cyc := rfl

/-- Expansion lemma for `pmrClauseSlotEdges`. -/
theorem pmrClauseSlotEdges_eq (g : AndOrGraph) (ne e ci : ℕ) :
    pmrClauseSlotEdges g ne e ci =
      let L := pmrCycleLen ne
      let b := pmrBase ne e
      let gV := pmrGuard ne e ci
      let rV := pmrRot ne e ci
      let cls := edgeClauses g e
      if ci < cls.length then
        let pqs := pmrClausePQs ne e ci (cls.getD ci [])
        let rotEdges := (List.range L).map fun r => (b + r, rV)
        [(gV, gV), (rV, rV)] ++ pmrChainEdges b L pqs ++ rotEdges
      else
        [(gV, gV), (rV, rV)] := rfl

/-- Expansion lemma for `pmrIdleMatching`. -/
theorem pmrIdleMatching_eq (ne : ℕ) (bits : List Bool) :
    pmrIdleMatching ne bits =
      let L := pmrCycleLen ne
      let cycPart := (List.range ne).flatMap fun e =>
        let b := pmrBase ne e
        let dir := bits.getD e false
        (List.range L).map fun r =>
          if dir then b + if r + 1 < L then r + 1 else 0 else b + r
      let auxPart := (List.range (32 * ne)).map fun t => 1 + ne * L + t
      0 :: cycPart ++ auxPart := rfl

/-- Expansion lemma for `buildPMRInst`. -/
theorem buildPMRInst_eq (x : AndOrNCL.Instance) :
    buildPMRInst x =
      let g := x.graph
      let ne := x.initial.length
      let cycEdges := (List.range ne).flatMap (pmrCycleEdges ne)
      let clauseEdges := (List.range ne).flatMap fun e =>
        (List.range 16).flatMap fun ci => pmrClauseSlotEdges g ne e ci
      { n := pmrNumVerts ne
        edges := (0, 0) :: cycEdges ++ clauseEdges
        initial := pmrIdleMatching ne x.initial
        target := pmrIdleMatching ne x.target } := rfl

/-- Expansion lemma for `andOrNCLToPMR`. -/
theorem andOrNCLToPMR_eq (x : AndOrNCL.Instance) :
    andOrNCLToPMR x = if checkNCLConfigInput x then buildPMRInst x else noPMRInst := rfl

/-! ### Polynomial-Time Computability of `andOrNCLToPMR` -/

private theorem range_nat_poly {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encNat) := by
  have h1 : ComputableInPolyTime (fun x => (List.range (f x)).map id) encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hf)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary))
  simpa only [List.map_id] using h1

private theorem andOrGraph_verts_poly :
    ComputableInPolyTime AndOrGraph.vertices encAndOrGraph (encList (encVertex encNat)) := by
  fun_prop

private theorem vertex_ports_poly :
    ComputableInPolyTime (Vertex.ports (E := ℕ)) (encVertex encNat) (encWeightedPorts encNat) := by
  fun_prop

private theorem vertex_minInflow_poly :
    ComputableInPolyTime (Vertex.minInflow (E := ℕ)) (encVertex encNat) encNat := by
  fun_prop

private theorem wp_edge_poly :
    ComputableInPolyTime (fun p : WeightedPort ℕ => p.port.edge)
      (encWeightedPort encNat) encNat := by fun_prop

private theorem wp_dir_poly :
    ComputableInPolyTime (fun p : WeightedPort ℕ => p.port.dir)
      (encWeightedPort encNat) encBool := by fun_prop

private theorem wp_weight_poly :
    ComputableInPolyTime (fun p : WeightedPort ℕ => p.weight)
      (encWeightedPort encNat) encNat := by fun_prop

private theorem pmrInst_mk_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {edges : α → List (ℕ × ℕ)} {init tgt : α → List ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (he : ComputableInPolyTime edges encIn (encList (encPair encNat encNat)))
    (hi : ComputableInPolyTime init encIn (encList encNat))
    (ht : ComputableInPolyTime tgt encIn (encList encNat)) :
    ComputableInPolyTime (fun x => PMRInstance.mk (n x) (edges x) (init x) (tgt x))
      encIn encPMRInstance := by
  have hmk : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × List ℕ × List ℕ => PMRInstance.mk p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encNat (encPair (encList (encPair encNat encNat))
        (encPair (encList encNat) (encList encNat))))
      encPMRInstance := by fun_prop
  exact hmk.comp (hn.prod (he.prod (hi.prod ht)))

private theorem nclEndOfDir_poly {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {e : α → ℕ} {d : α → Bool}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (he : ComputableInPolyTime e encIn encNat)
    (hd : ComputableInPolyTime d encIn encBool) :
    ComputableInPolyTime (fun x => nclEndOfDir (g x) (e x) (d x)) encIn encNat := by
  simp_rw [nclEndOfDir_eq]
  have hlen : ComputableInPolyTime (fun x => (g x).vertices.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encVertex encNat)).comp (andOrGraph_verts_poly.comp hg)
  have hfind : ComputableInPolyTime
      (fun x => (List.range (g x).vertices.length).find? fun v =>
        ((g x).vertices.getD v ⟨[], 0⟩).ports.any fun p =>
          decide (p.port.edge = e x) && decide (p.port.dir = d x))
      encIn (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput (range_nat_poly hlen) ?_
    let encP := encPair encIn encNat
    have hvs := andOrGraph_verts_poly.comp (hg.comp (ComputableInPolyTime.fst encIn encNat))
    have hv := ComputableInPolyTime.listGetD_binary (encA := encVertex encNat) ⟨[], 0⟩ hvs
      (ComputableInPolyTime.snd encIn encNat)
    refine ComputableInPolyTime.anyWithInput (vertex_ports_poly.comp hv) ?_
    have hpe := wp_edge_poly.comp (ComputableInPolyTime.snd encP (encWeightedPort encNat))
    have hpd := wp_dir_poly.comp (ComputableInPolyTime.snd encP (encWeightedPort encNat))
    have he' := he.comp ((ComputableInPolyTime.fst encIn encNat).comp
      (ComputableInPolyTime.fst encP (encWeightedPort encNat)))
    have hd' := hd.comp ((ComputableInPolyTime.fst encIn encNat).comp
      (ComputableInPolyTime.fst encP (encWeightedPort encNat)))
    exact (hpe.decide_eq' he').bool_and' (hpd.decide_eq' hd')
  exact ComputableInPolyTime.optionGetDWithInput hfind (.const 0)

private theorem nclIsLoop_poly {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {e : α → ℕ}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun x => nclIsLoop (g x) (e x)) encIn encBool := by
  simp_rw [nclIsLoop_eq]
  exact (nclEndOfDir_poly hg he (.const false)).decide_eq' (nclEndOfDir_poly hg he (.const true))

private theorem checkNCLConfigInput_poly :
    ComputableInPolyTime checkNCLConfigInput encAndOrNCL encBool := by
  unfold checkNCLConfigInput
  have hg : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.graph)
      encAndOrNCL encAndOrGraph := by fun_prop
  have hec : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.graph.edgeCount)
      encAndOrNCL encNat := by fun_prop
  have hinitL : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.initial)
      encAndOrNCL (encList encBool) := by fun_prop
  have htgtL : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.target)
      encAndOrNCL (encList encBool) := by fun_prop
  have hinitBits := (bits_encList_polyTime encBool).2.comp hinitL
  have htgtBits := (bits_encList_polyTime encBool).2.comp htgtL
  have hlen1 := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encBool).comp hinitL)
  have hlen2 := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encBool).comp htgtL)
  exact ((((AndOrGraph.computableInPolyTime_checkValid.comp hg).bool_and'
    (hlen1.decide_eq' hec)).bool_and' (hlen2.decide_eq' hec)).bool_and'
    (AndOrGraph.computableInPolyTime_checkLegal hg hinitBits)).bool_and'
    (AndOrGraph.computableInPolyTime_checkLegal hg htgtBits)

private theorem portLoopWeight_poly {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {p : α → WeightedPort ℕ}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (hp : ComputableInPolyTime p encIn (encWeightedPort encNat)) :
    ComputableInPolyTime (fun x => portLoopWeight (g x) (p x)) encIn encNat := by
  simp_rw [portLoopWeight_eq]
  have hcond := (nclIsLoop_poly hg (wp_edge_poly.comp hp)).bool_and'
    (ComputableInPolyTime.bool_not.comp (wp_dir_poly.comp hp))
  exact ComputableInPolyTime.ite hcond (wp_weight_poly.comp hp) (.const 0)

private theorem portSelWeight_poly {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {p : α → WeightedPort ℕ} (sel : Bool)
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (hp : ComputableInPolyTime p encIn (encWeightedPort encNat)) :
    ComputableInPolyTime (fun x => portSelWeight (g x) sel (p x)) encIn encNat := by
  simp_rw [portSelWeight_eq]
  have hcond := (ComputableInPolyTime.const sel).bool_and'
    (ComputableInPolyTime.bool_not.comp (nclIsLoop_poly hg (wp_edge_poly.comp hp)))
  exact ComputableInPolyTime.ite hcond (wp_weight_poly.comp hp) (.const 0)

private theorem portLit_poly {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {p : α → WeightedPort ℕ} (sel : Bool)
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (hp : ComputableInPolyTime p encIn (encWeightedPort encNat)) :
    ComputableInPolyTime (fun x => portLit (g x) sel (p x))
      encIn (encList (encPair encNat encBool)) := by
  unfold portLit
  have hpe := wp_edge_poly.comp hp
  have hpd := wp_dir_poly.comp hp
  have hcond := (ComputableInPolyTime.const sel).bool_and'
    (ComputableInPolyTime.bool_not.comp (nclIsLoop_poly hg hpe))
  have hsing := (ComputableInPolyTime.cons (encPair encNat encBool)).comp
    ((hpe.prod hpd).prod (.const []))
  exact ComputableInPolyTime.ite hcond hsing (.const [])

private theorem mergeClause_poly {α : Type} {encIn : α ↪ List Bool}
    {l0 l1 : α → List (ℕ × Bool)}
    (h0 : ComputableInPolyTime l0 encIn (encList (encPair encNat encBool)))
    (h1 : ComputableInPolyTime l1 encIn (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun x => mergeClause (l0 x) (l1 x))
      encIn (encList (encList (encPair encNat encBool))) := by
  let encLit := encPair encNat encBool
  let encL := encList encLit
  have hbase : ComputableInPolyTime
      (fun p : List (ℕ × Bool) × List (ℕ × Bool) => mergeClause p.1 p.2)
      (encPair encL encL) (encList encL) := by
    let encP := encPair encL encL
    have hp1 : ComputableInPolyTime (fun p : List (ℕ × Bool) × List (ℕ × Bool) => p.1)
        encP encL := ComputableInPolyTime.fst encL encL
    have hp2 : ComputableInPolyTime (fun p : List (ℕ × Bool) × List (ℕ × Bool) => p.2)
        encP encL := ComputableInPolyTime.snd encL encL
    have hcontra : ComputableInPolyTime
        (fun p : List (ℕ × Bool) × List (ℕ × Bool) =>
          p.1.any fun a => p.2.any fun b => decide (a.1 = b.1) && !(decide (a.2 = b.2)))
        encP encBool := by
      refine ComputableInPolyTime.anyWithInput hp1 ?_
      let encPA := encPair encP encLit
      refine ComputableInPolyTime.anyWithInput (hp2.comp (ComputableInPolyTime.fst encP encLit)) ?_
      have ha := (ComputableInPolyTime.snd encP encLit).comp
        (ComputableInPolyTime.fst encPA encLit)
      have hb := ComputableInPolyTime.snd encPA encLit
      have ha1 := (ComputableInPolyTime.fst encNat encBool).comp ha
      have ha2 := (ComputableInPolyTime.snd encNat encBool).comp ha
      have hb1 := (ComputableInPolyTime.fst encNat encBool).comp hb
      have hb2 := (ComputableInPolyTime.snd encNat encBool).comp hb
      exact (ha1.decide_eq' hb1).bool_and' (ComputableInPolyTime.bool_not.comp (ha2.decide_eq' hb2))
    have hfilt : ComputableInPolyTime
        (fun p : List (ℕ × Bool) × List (ℕ × Bool) =>
          p.2.filter fun b => !(p.1.any fun a => decide (a.1 = b.1)))
        encP encL := by
      refine ComputableInPolyTime.filterWithInput hp2 ?_
      let encPB := encPair encP encLit
      refine ComputableInPolyTime.bool_not.comp ?_
      refine ComputableInPolyTime.anyWithInput (hp1.comp (ComputableInPolyTime.fst encP encLit)) ?_
      have hb := (ComputableInPolyTime.snd encP encLit).comp
        (ComputableInPolyTime.fst encPB encLit)
      have ha := ComputableInPolyTime.snd encPB encLit
      have ha1 := (ComputableInPolyTime.fst encNat encBool).comp ha
      have hb1 := (ComputableInPolyTime.fst encNat encBool).comp hb
      exact ha1.decide_eq' hb1
    have happ := (ComputableInPolyTime.listAppend encLit).comp (hp1.prod hfilt)
    have hsing := (ComputableInPolyTime.cons encL).comp (happ.prod (.const []))
    exact (ComputableInPolyTime.ite hcontra (.const []) hsing).of_enc_eq fun _ => rfl
  exact (hbase.comp (h0.prod h1)).of_enc_eq fun _ => rfl

private theorem vertexEdgeClauses_poly :
    ComputableInPolyTime
      (fun q : (AndOrGraph × ℕ) × ℕ × Bool => vertexEdgeClauses q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encAndOrGraph encNat) (encPair encNat encBool))
      (encList (encList (encPair encNat encBool))) := by
  let encQ := encPair (encPair encAndOrGraph encNat) (encPair encNat encBool)
  have hg : ComputableInPolyTime (fun q : (AndOrGraph × ℕ) × ℕ × Bool => q.1.1)
      encQ encAndOrGraph := by fun_prop
  have hv : ComputableInPolyTime (fun q : (AndOrGraph × ℕ) × ℕ × Bool => q.1.2)
      encQ encNat := by fun_prop
  have he : ComputableInPolyTime (fun q : (AndOrGraph × ℕ) × ℕ × Bool => q.2.1)
      encQ encNat := by fun_prop
  have hd : ComputableInPolyTime (fun q : (AndOrGraph × ℕ) × ℕ × Bool => q.2.2)
      encQ encBool := by fun_prop
  have hvRec := ComputableInPolyTime.listGetD_binary (encA := encVertex encNat) ⟨[], 0⟩
    (andOrGraph_verts_poly.comp hg) hv
  have hmin := vertex_minInflow_poly.comp hvRec
  have hrem : ComputableInPolyTime
      (fun q : (AndOrGraph × ℕ) × ℕ × Bool =>
        otherPorts (q.1.1.vertices.getD q.1.2 ⟨[], 0⟩) q.2.1 q.2.2)
      encQ (encWeightedPorts encNat) := by
    unfold otherPorts
    refine ComputableInPolyTime.filterWithInput (vertex_ports_poly.comp hvRec) ?_
    have hpe := wp_edge_poly.comp (ComputableInPolyTime.snd encQ (encWeightedPort encNat))
    have hpd := wp_dir_poly.comp (ComputableInPolyTime.snd encQ (encWeightedPort encNat))
    have he' := he.comp (ComputableInPolyTime.fst encQ (encWeightedPort encNat))
    have hd' := hd.comp (ComputableInPolyTime.fst encQ (encWeightedPort encNat))
    exact ComputableInPolyTime.bool_not.comp ((hpe.decide_eq' he').bool_and' (hpd.decide_eq' hd'))
  let dummy : WeightedPort ℕ := ⟨⟨0, false⟩, 0⟩
  have hp0 := ComputableInPolyTime.listGetD_binary (encA := encWeightedPort encNat) dummy
    hrem (.const 0)
  have hp1 := ComputableInPolyTime.listGetD_binary (encA := encWeightedPort encNat) dummy
    hrem (.const 1)
  have hAll : ComputableInPolyTime
      (fun q : (AndOrGraph × ℕ) × ℕ × Bool =>
        let vRec := q.1.1.vertices.getD q.1.2 ⟨[], 0⟩
        let rem := otherPorts vRec q.2.1 q.2.2
        let p0 := rem.getD 0 dummy
        let p1 := rem.getD 1 dummy
        masks2.flatMap fun m =>
          let w := portLoopWeight q.1.1 p0 + portLoopWeight q.1.1 p1 +
            portSelWeight q.1.1 m.1 p0 + portSelWeight q.1.1 m.2 p1
          if vRec.minInflow ≤ w then mergeClause (portLit q.1.1 m.1 p0) (portLit q.1.1 m.2 p1)
          else [])
      encQ (encList (encList (encPair encNat encBool))) := by
    refine ComputableInPolyTime.flatMapConst masks2 fun m _ => ?_
    have hw := (((portLoopWeight_poly hg hp0).binary_add'
      (portLoopWeight_poly hg hp1)).binary_add'
      (portSelWeight_poly m.1 hg hp0)).binary_add'
      (portSelWeight_poly m.2 hg hp1)
    have hcond := ComputableInPolyTime.binary_le' hmin hw
    have hm := mergeClause_poly (portLit_poly m.1 hg hp0) (portLit_poly m.2 hg hp1)
    exact (ComputableInPolyTime.ite hcond hm (.const [])).of_enc_eq fun _ => by simp
  exact hAll.of_enc_eq fun _ => rfl

private theorem edgeClauses_poly {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {e : α → ℕ}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun x => edgeClauses (g x) (e x))
      encIn (encList (encList (encPair encNat encBool))) := by
  have hloop := nclIsLoop_poly hg he
  have hv0 := nclEndOfDir_poly hg he (.const false)
  have hv1 := nclEndOfDir_poly hg he (.const true)
  have hc0 : ComputableInPolyTime
      (fun x => vertexEdgeClauses (g x) (nclEndOfDir (g x) (e x) false) (e x) false)
      encIn (encList (encList (encPair encNat encBool))) :=
    (vertexEdgeClauses_poly.comp ((hg.prod hv0).prod (he.prod (.const false)))).of_enc_eq
      fun _ => rfl
  have hc1 : ComputableInPolyTime
      (fun x => vertexEdgeClauses (g x) (nclEndOfDir (g x) (e x) true) (e x) true)
      encIn (encList (encList (encPair encNat encBool))) :=
    (vertexEdgeClauses_poly.comp ((hg.prod hv1).prod (he.prod (.const true)))).of_enc_eq
      fun _ => rfl
  have hprod : ComputableInPolyTime
      (fun x =>
        (vertexEdgeClauses (g x) (nclEndOfDir (g x) (e x) false) (e x) false).flatMap fun l0 =>
          (vertexEdgeClauses (g x) (nclEndOfDir (g x) (e x) true) (e x) true).flatMap fun l1 =>
            mergeClause l0 l1)
      encIn (encList (encList (encPair encNat encBool))) := by
    refine ComputableInPolyTime.flatMapWithInput hc0 ?_
    let encLit := encPair encNat encBool
    let encP := encPair encIn (encList encLit)
    refine ComputableInPolyTime.flatMapWithInput (hc1.comp (ComputableInPolyTime.fst encIn _)) ?_
    have hl0 := (ComputableInPolyTime.snd encIn (encList encLit)).comp
      (ComputableInPolyTime.fst encP (encList encLit))
    have hl1 := ComputableInPolyTime.snd encP (encList encLit)
    exact mergeClause_poly hl0 hl1
  exact (ComputableInPolyTime.ite hloop (.const [[]]) hprod).of_enc_eq fun _ => rfl

private theorem pmrClausePQs_poly {α : Type} {encIn : α ↪ List Bool}
    {ne e ci : α → ℕ} {cl : α → List (ℕ × Bool)}
    (hne : ComputableInPolyTime ne encIn encNat)
    (he : ComputableInPolyTime e encIn encNat)
    (hci : ComputableInPolyTime ci encIn encNat)
    (hcl : ComputableInPolyTime cl encIn (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun x => pmrClausePQs (ne x) (e x) (ci x) (cl x))
      encIn (encList (encPair encNat encNat)) := by
  have hL := ((ComputableInPolyTime.const 192).binary_mul' hne).binary_add' (.const 3)
  have hBase0 := (ComputableInPolyTime.const 1).binary_add' (hne.binary_mul' hL)
  have hSlotC := (he.binary_mul' (.const 16)).binary_add' hci
  have hgV := hBase0.binary_add' hSlotC
  have hrV := (hBase0.binary_add' ((ComputableInPolyTime.const 16).binary_mul' hne)).binary_add'
    hSlotC
  have hclLen : ComputableInPolyTime (fun x => (cl x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hcl
  have hLits : ComputableInPolyTime
      (fun x => (List.range (cl x).length).map fun k =>
        let lit := (cl x).getD k (0, false)
        let pos := pmrBase (ne x) lit.1 + pmrLitPos (e x) (ci x) k
        (pos, if lit.2 then pos + 1 else pos))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (range_nat_poly hclLen) ?_
    let encP := encPair encIn encNat
    have hcl' := hcl.comp (ComputableInPolyTime.fst encIn encNat)
    have hne' := hne.comp (ComputableInPolyTime.fst encIn encNat)
    have he' := he.comp (ComputableInPolyTime.fst encIn encNat)
    have hci' := hci.comp (ComputableInPolyTime.fst encIn encNat)
    have hk := ComputableInPolyTime.snd encIn encNat
    have hlit := ComputableInPolyTime.listGetD_binary (encA := encPair encNat encBool)
      (0, false) hcl' hk
    have hlit1 := (ComputableInPolyTime.fst encNat encBool).comp hlit
    have hlit2 := (ComputableInPolyTime.snd encNat encBool).comp hlit
    have hL' := ((ComputableInPolyTime.const 192).binary_mul' hne').binary_add' (.const 3)
    have hBaseLit := (ComputableInPolyTime.const 1).binary_add' (hlit1.binary_mul' hL')
    have hPosLit := (ComputableInPolyTime.const 2).binary_add'
      ((ComputableInPolyTime.const 3).binary_mul'
        ((((he'.binary_mul' (.const 16)).binary_add' hci').binary_mul' (.const 4)).binary_add' hk))
    have hpos := hBaseLit.binary_add' hPosLit
    have hq := ComputableInPolyTime.ite hlit2 (hpos.binary_add' (.const 1)) hpos
    exact (hpos.prod hq).of_enc_eq fun _ => rfl
  have hTail := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
    ((hrV.prod hrV).prod (.const []))
  have hRes := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
    ((hgV.prod hgV).prod
      ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hLits.prod hTail)))
  exact hRes.of_enc_eq fun _ => rfl

private theorem pmrChainEdges_poly {α : Type} {encIn : α ↪ List Bool}
    {b L : α → ℕ} {pqs : α → List (ℕ × ℕ)}
    (hb : ComputableInPolyTime b encIn encNat)
    (hL : ComputableInPolyTime L encIn encNat)
    (hpqs : ComputableInPolyTime pqs encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => pmrChainEdges (b x) (L x) (pqs x))
      encIn (encList (encPair encNat encNat)) := by
  have hsnds : ComputableInPolyTime (fun x => (pqs x).map Prod.snd) encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hpqs ?_
    exact (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd encIn _)
  have hprevs := (ComputableInPolyTime.cons encNat).comp
    ((ComputableInPolyTime.const 0).prod hsnds)
  have hzip := (ComputableInPolyTime.zip encNat (encPair encNat encNat)).comp
    (hprevs.prod hpqs)
  have hflat : ComputableInPolyTime
      (fun x => ((0 :: (pqs x).map Prod.snd).zip (pqs x)).flatMap fun r =>
        [(r.2.1, r.1), (b x, r.2.2), (b x + (L x - 1), r.2.2)])
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    let encR := encPair encNat (encPair encNat encNat)
    have hb' := hb.comp (ComputableInPolyTime.fst encIn encR)
    have hL' := hL.comp (ComputableInPolyTime.fst encIn encR)
    have hr := ComputableInPolyTime.snd encIn encR
    have hprev := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hr
    have hpq := (ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hr
    have hp := (ComputableInPolyTime.fst encNat encNat).comp hpq
    have hq := (ComputableInPolyTime.snd encNat encNat).comp hpq
    have hbEnd := hb'.binary_add' (ComputableInPolyTime.binary_sub' hL' (.const 1))
    have e1 := hp.prod hprev
    have e2 := hb'.prod hq
    have e3 := hbEnd.prod hq
    exact ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
      (e1.prod ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
        (e2.prod ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
          (e3.prod (.const []))))))).of_enc_eq fun _ => rfl
  exact hflat.of_enc_eq fun _ => rfl

private theorem pmrCycleEdges_poly {α : Type} {encIn : α ↪ List Bool}
    {ne e : α → ℕ}
    (hneU : ComputableInPolyTime ne encIn encUnary)
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun x => pmrCycleEdges (ne x) (e x))
      encIn (encList (encPair encNat encNat)) := by
  have hLU := ((ComputableInPolyTime.const 192).unary_mul' hneU).unary_add' (.const 3)
  have hLB := ComputableInPolyTime.unary_to_binary.comp hLU
  have hb := (ComputableInPolyTime.const 1).binary_add' (he.binary_mul' hLB)
  have hbEnd := hb.binary_add' (ComputableInPolyTime.binary_sub' hLB (.const 1))
  have hHead := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
    (((ComputableInPolyTime.const 0).prod hb).prod
      ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
        ((hb.prod (.const 0)).prod
          ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
            ((hbEnd.prod (.const 0)).prod (.const []))))))
  have hCyc : ComputableInPolyTime
      (fun x => (List.range (pmrCycleLen (ne x))).flatMap fun r =>
        [(pmrBase (ne x) (e x) + r, pmrBase (ne x) (e x) + r),
          (pmrBase (ne x) (e x) + r,
            pmrBase (ne x) (e x) + if r + 1 < pmrCycleLen (ne x) then r + 1 else 0)])
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (range_nat_poly hLU) ?_
    have hb' := hb.comp (ComputableInPolyTime.fst encIn encNat)
    have hLB' := hLB.comp (ComputableInPolyTime.fst encIn encNat)
    have hr := ComputableInPolyTime.snd encIn encNat
    have hr1 := hr.binary_add' (.const 1)
    have hnxt := ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hr1 hLB') hr1 (.const 0)
    have hbr := hb'.binary_add' hr
    have hbnxt := hb'.binary_add' hnxt
    exact ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hbr.prod hbr).prod ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
        ((hbr.prod hbnxt).prod (.const []))))).of_enc_eq fun _ => by simp [pmrCycleLen, pmrBase]
  exact ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (hHead.prod hCyc)).of_enc_eq fun _ => rfl

private theorem pmrClauseSlotEdges_poly {α : Type} {encIn : α ↪ List Bool}
    {g : α → AndOrGraph} {ne e ci : α → ℕ}
    (hg : ComputableInPolyTime g encIn encAndOrGraph)
    (hneU : ComputableInPolyTime ne encIn encUnary)
    (he : ComputableInPolyTime e encIn encNat)
    (hci : ComputableInPolyTime ci encIn encNat) :
    ComputableInPolyTime (fun x => pmrClauseSlotEdges (g x) (ne x) (e x) (ci x))
      encIn (encList (encPair encNat encNat)) := by
  have hneB := ComputableInPolyTime.unary_to_binary.comp hneU
  have hLU := ((ComputableInPolyTime.const 192).unary_mul' hneU).unary_add' (.const 3)
  have hLB := ComputableInPolyTime.unary_to_binary.comp hLU
  have hb := (ComputableInPolyTime.const 1).binary_add' (he.binary_mul' hLB)
  have hBase0 := (ComputableInPolyTime.const 1).binary_add' (hneB.binary_mul' hLB)
  have hSlotC := (he.binary_mul' (.const 16)).binary_add' hci
  have hgV := hBase0.binary_add' hSlotC
  have hrV := (hBase0.binary_add' ((ComputableInPolyTime.const 16).binary_mul' hneB)).binary_add'
    hSlotC
  have hFix := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
    ((hgV.prod hgV).prod ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hrV.prod hrV).prod (.const []))))
  have hcls := edgeClauses_poly hg he
  have hclsLen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encList (encPair encNat encBool))).comp hcls)
  have hcl := ComputableInPolyTime.listGetD_binary (encA := encList (encPair encNat encBool))
    [] hcls hci
  have hpqs := pmrClausePQs_poly hneB he hci hcl
  have hchain := pmrChainEdges_poly hb hLB hpqs
  have hrot : ComputableInPolyTime
      (fun x => (List.range (pmrCycleLen (ne x))).map fun r =>
        (pmrBase (ne x) (e x) + r, pmrRot (ne x) (e x) (ci x)))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (range_nat_poly hLU) ?_
    have hb' := hb.comp (ComputableInPolyTime.fst encIn encNat)
    have hrV' := hrV.comp (ComputableInPolyTime.fst encIn encNat)
    have hr := ComputableInPolyTime.snd encIn encNat
    exact ((hb'.binary_add' hr).prod hrV').of_enc_eq fun _ => rfl
  have hAct := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (hFix.prod hchain)).prod hrot)
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hci hclsLen)
    hAct hFix).of_enc_eq fun _ => by
      simp [pmrClauseSlotEdges, pmrCycleLen, pmrBase, pmrGuard, pmrRot]

private theorem pmrIdleMatching_poly {α : Type} {encIn : α ↪ List Bool}
    {ne : α → ℕ} {bits : α → List Bool}
    (hneU : ComputableInPolyTime ne encIn encUnary)
    (hbits : ComputableInPolyTime bits encIn (encList encBool)) :
    ComputableInPolyTime (fun x => pmrIdleMatching (ne x) (bits x))
      encIn (encList encNat) := by
  have hneB := ComputableInPolyTime.unary_to_binary.comp hneU
  have hLU := ((ComputableInPolyTime.const 192).unary_mul' hneU).unary_add' (.const 3)
  have hLB := ComputableInPolyTime.unary_to_binary.comp hLU
  have hCycPart : ComputableInPolyTime
      (fun x => (List.range (ne x)).flatMap fun e =>
        let b := pmrBase (ne x) e
        let dir := (bits x).getD e false
        (List.range (pmrCycleLen (ne x))).map fun r =>
          if dir then b + if r + 1 < pmrCycleLen (ne x) then r + 1 else 0 else b + r)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (range_nat_poly hneU) ?_
    let encP := encPair encIn encNat
    have hLU' := hLU.comp (ComputableInPolyTime.fst encIn encNat)
    have hLB' := hLB.comp (ComputableInPolyTime.fst encIn encNat)
    have hbits' := hbits.comp (ComputableInPolyTime.fst encIn encNat)
    have he := ComputableInPolyTime.snd encIn encNat
    have hb := (ComputableInPolyTime.const 1).binary_add' (he.binary_mul' hLB')
    have hdir := ComputableInPolyTime.listGetD_binary (encA := encBool) false hbits' he
    refine ComputableInPolyTime.mapWithInput (range_nat_poly hLU') ?_
    have hb' := hb.comp (ComputableInPolyTime.fst encP encNat)
    have hLB'' := hLB'.comp (ComputableInPolyTime.fst encP encNat)
    have hdir' := hdir.comp (ComputableInPolyTime.fst encP encNat)
    have hr := ComputableInPolyTime.snd encP encNat
    have hr1 := hr.binary_add' (.const 1)
    have hnxt := ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hr1 hLB'') hr1 (.const 0)
    exact (ComputableInPolyTime.ite hdir' (hb'.binary_add' hnxt) (hb'.binary_add' hr)).of_enc_eq
      fun _ => by simp [pmrCycleLen, pmrBase]
  have h32U := (ComputableInPolyTime.const 32).unary_mul' hneU
  have hBase0 := (ComputableInPolyTime.const 1).binary_add' (hneB.binary_mul' hLB)
  have hAuxPart : ComputableInPolyTime
      (fun x => (List.range (32 * ne x)).map fun t => 1 + ne x * pmrCycleLen (ne x) + t)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (range_nat_poly h32U) ?_
    exact ((hBase0.comp (ComputableInPolyTime.fst encIn encNat)).binary_add'
      (ComputableInPolyTime.snd encIn encNat)).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.cons encNat).comp
    ((ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.listAppend encNat).comp (hCycPart.prod hAuxPart)))).of_enc_eq
    fun _ => rfl

private theorem buildPMRInst_poly :
    ComputableInPolyTime buildPMRInst encAndOrNCL encPMRInstance := by
  have hg : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.graph)
      encAndOrNCL encAndOrGraph := by fun_prop
  have hinitL : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.initial)
      encAndOrNCL (encList encBool) := by fun_prop
  have htgtL : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.target)
      encAndOrNCL (encList encBool) := by fun_prop
  have hneU : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.initial.length)
      encAndOrNCL encUnary := (ComputableInPolyTime.length_list encBool).comp hinitL
  have hneB := ComputableInPolyTime.unary_to_binary.comp hneU
  have hLB := ((ComputableInPolyTime.const 192).binary_mul' hneB).binary_add' (.const 3)
  have hN := ((ComputableInPolyTime.const 1).binary_add' (hneB.binary_mul' hLB)).binary_add'
    ((ComputableInPolyTime.const 32).binary_mul' hneB)
  have hCycEdges : ComputableInPolyTime
      (fun x : AndOrNCL.Instance =>
        (List.range x.initial.length).flatMap (pmrCycleEdges x.initial.length))
      encAndOrNCL (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (range_nat_poly hneU) ?_
    exact pmrCycleEdges_poly (hneU.comp (ComputableInPolyTime.fst encAndOrNCL encNat))
      (ComputableInPolyTime.snd encAndOrNCL encNat)
  have hClauseEdges : ComputableInPolyTime
      (fun x : AndOrNCL.Instance =>
        (List.range x.initial.length).flatMap fun e =>
          (List.range 16).flatMap fun ci => pmrClauseSlotEdges x.graph x.initial.length e ci)
      encAndOrNCL (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (range_nat_poly hneU) ?_
    let encP := encPair encAndOrNCL encNat
    refine ComputableInPolyTime.flatMapWithInput
      (.const (encOut := encList encNat) (List.range 16)) ?_
    have hg'' := hg.comp ((ComputableInPolyTime.fst encAndOrNCL encNat).comp
      (ComputableInPolyTime.fst encP encNat))
    have hne'' := hneU.comp ((ComputableInPolyTime.fst encAndOrNCL encNat).comp
      (ComputableInPolyTime.fst encP encNat))
    have he'' := (ComputableInPolyTime.snd encAndOrNCL encNat).comp
      (ComputableInPolyTime.fst encP encNat)
    have hci'' := ComputableInPolyTime.snd encP encNat
    exact pmrClauseSlotEdges_poly hg'' hne'' he'' hci''
  have hEdges := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
    ((ComputableInPolyTime.const (0, 0)).prod
      ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
        (hCycEdges.prod hClauseEdges)))
  have hInit := pmrIdleMatching_poly hneU hinitL
  have hTgt := pmrIdleMatching_poly hneU htgtL
  exact (pmrInst_mk_poly hN hEdges hInit hTgt).of_enc_eq fun _ => rfl

/-- The reduction `andOrNCLToPMR` is computable in polynomial time. -/
theorem computableInPolyTime_andOrNCLToPMR :
    ComputableInPolyTime andOrNCLToPMR encAndOrNCL encPMRInstance :=
  (ComputableInPolyTime.ite checkNCLConfigInput_poly buildPMRInst_poly
    (.const noPMRInst)).of_enc_eq fun _ => rfl

end Papers.arxiv_2410_14421
