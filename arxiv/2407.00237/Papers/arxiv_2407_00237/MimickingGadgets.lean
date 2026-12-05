module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.BitEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Constant-Size Planar Parity Mimicking Networks (`Lemma lem:par_mim_net`, `main.tex:899-907`)

This module proves `Lemma lem:par_mim_net` (`main.tex:899-907`): every realizable 3-terminal
parity configuration `P` admits a planar parity mimicking network `L'` on at most `18` vertices
(in fact `≤ 17`, with `TerminalsOnCommonFace (underlyingGraph L')`).

## Main definitions

* `Papers.arxiv_2407_00237.GadgetSpec`, `Papers.arxiv_2407_00237.gadgets43Table`: the 43
  canonical planar weighted gadgets covering all repaired closures up to `Sym96`.
* `Papers.arxiv_2407_00237.BoundedMimickingNetwork`: concrete `≤ 18`-vertex mimicking network
  representation.

## Main results

* `Papers.arxiv_2407_00237.exists_gadget_closureRepaired`: every algebraically valid
  `ParityConfig` has its repaired closure realized in the `Sym96`-orbit of `gadgets43Table`.
* `Papers.arxiv_2407_00237.lem_par_mim_net_of_valid` and
  `Papers.arxiv_2407_00237.lem_par_mim_net`: every 3-terminal digraph admits a planar parity
  mimicking network on `m ≤ 18` vertices with `TerminalsOnCommonFace`.
* `Papers.arxiv_2407_00237.lem_par_mim_net_polyTime`: polynomial-time computability of the
  mimicking-network map from encoded parity configurations
  (`Turing.MultiTapeTM.ComputableInPolyTime`).
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

section GadgetExhaustion

/-- Specification of one canonical planar weighted mimicking gadget. -/
structure GadgetSpec where
  /-- Planar template carrying the gadget's undirected edges. -/
  tmpl : TemplateId
  /-- Weighted directed arcs `(u, v, isOdd)` on `Fin tmpl.n`. -/
  rawArcs : List (ℕ × ℕ × Bool)
  /-- Precomputed 12-bit `dirCode` of the subdivided gadget. -/
  dirBits : ℕ
  /-- Precomputed 12-bit `viaCode` of the subdivided gadget. -/
  viaBits : ℕ
  deriving DecidableEq, Repr

/-- Convert `rawArcs` into typed `Fin g.tmpl.n × Fin g.tmpl.n × ZMod 2` arcs. -/
@[expose] def GadgetSpec.toArcs (g : GadgetSpec) : List (Fin g.tmpl.n × Fin g.tmpl.n × ZMod 2) :=
  g.rawArcs.map (fun a ↦
    (⟨a.1 % g.tmpl.n, Nat.mod_lt _ (lt_of_lt_of_le (by decide) g.tmpl.three_le)⟩,
     ⟨a.2.1 % g.tmpl.n, Nat.mod_lt _ (lt_of_lt_of_le (by decide) g.tmpl.three_le)⟩,
     if a.2.2 then 1 else 0))

/-- Decidable check that every raw arc lies on an edge of `addCliqueAndApex g.tmpl.graph`. -/
@[expose] def GadgetSpec.arcsValid (g : GadgetSpec) : Bool :=
  g.rawArcs.all (fun a ↦
    decide (a.1 < g.tmpl.n ∧ a.2.1 < g.tmpl.n ∧ a.1 ≠ a.2.1) &&
    (a.1 < 3 && a.2.1 < 3 ||
      (a.1, a.2.1) ∈ g.tmpl.edgePairs || (a.2.1, a.1) ∈ g.tmpl.edgePairs))

/-- Executable 12-bit `dirCode` evaluation of `g` via `evalWeightedDir`. -/
@[expose] def GadgetSpec.evalDirBits (g : GadgetSpec) : ℕ :=
  let arcs := g.toArcs
  packBits (fun i j p ↦ evalWeightedDir g.tmpl.three_le arcs i j p)

/-- Executable 12-bit `viaCode` evaluation of `g` via `evalWeightedViaRaw` / `evalWeightedDir`. -/
@[expose] def GadgetSpec.evalViaBits (g : GadgetSpec) : ℕ :=
  let arcs := g.toArcs
  packBits (fun i j p ↦
    evalWeightedViaRaw g.tmpl.three_le arcs i (thirdFin3 i j) j p &&
    !(evalWeightedDir g.tmpl.three_le arcs i j p))

/-- The 43 canonical planar weighted mimicking gadgets covering all algebraically valid repaired
closures up to `Sym96`. -/
@[expose] def gadgets43Table : List GadgetSpec := [
  ⟨.t3, [], 0, 0⟩,
  ⟨.t4, [(3, 0, true), (1, 3, true), (3, 1, false), (2, 3, true)], 2320, 0⟩,
  ⟨.t4, [(3, 0, true), (1, 3, false), (1, 3, true), (3, 1, false), (3, 1, true),
    (2, 3, true)], 3376, 0⟩,
  ⟨.t5_0, [(0, 3, true), (3, 0, false), (3, 2, false), (4, 3, false), (1, 4, false),
    (4, 1, true), (2, 4, false)], 2392, 1⟩,
  ⟨.t4, [(0, 3, true), (3, 0, false), (1, 3, true), (2, 3, false), (3, 2, true)], 356, 0⟩,
  ⟨.t5_1, [(1, 3, false), (3, 1, true), (2, 3, true), (3, 4, false), (0, 4, false), (4, 0, true),
    (4, 2, false)], 1380, 1⟩,
  ⟨.t5_0, [(1, 2, false), (0, 3, false), (3, 0, true), (3, 2, false), (4, 3, false),
    (1, 4, false), (4, 1, true), (2, 4, true)], 1380, 17⟩,
  ⟨.t6a, [(0, 3, true), (3, 5, false), (5, 2, false), (2, 4, false), (4, 1, false),
    (1, 3, false), (3, 0, false), (1, 4, true), (4, 5, true), (5, 3, true)], 1400, 2⟩,
  ⟨.t6a, [(0, 3, true), (0, 3, false), (3, 5, false), (5, 2, false), (2, 4, false),
    (4, 1, false), (1, 3, false), (3, 0, false), (1, 4, true), (4, 5, true),
    (5, 3, true)], 1404, 3⟩,
  ⟨.t6a, [(0, 3, false), (0, 3, true), (3, 0, true), (1, 4, false), (4, 1, true), (1, 3, false),
    (2, 4, false), (5, 2, false), (4, 5, false), (3, 5, false), (5, 3, true)], 2428, 3⟩,
  ⟨.t8sym, [(0, 3, false), (3, 0, true), (1, 4, true), (4, 1, false), (0, 5, true), (6, 1, true),
    (5, 2, true), (2, 6, true), (3, 5, false), (5, 3, true), (4, 6, true), (6, 4, false),
    (7, 3, false), (4, 7, false), (6, 5, true)], 3452, 3⟩,
  ⟨.t4, [(0, 3, false), (3, 0, true), (1, 3, true), (3, 1, false), (2, 3, true),
    (3, 2, true)], 2393, 0⟩,
  ⟨.t4, [(1, 2, false), (0, 3, true), (3, 0, false), (1, 3, false), (3, 1, true), (2, 3, false),
    (3, 2, false)], 2393, 4⟩,
  ⟨.t4, [(1, 2, false), (2, 1, true), (0, 3, false), (3, 0, true), (1, 3, true), (3, 1, false),
    (2, 3, true), (3, 2, true)], 2393, 516⟩,
  ⟨.t5_0, [(0, 3, false), (3, 0, true), (3, 1, false), (3, 4, false), (3, 4, true),
    (4, 3, false), (1, 4, true), (2, 4, true), (4, 2, true)], 2397, 0⟩,
  ⟨.t5_0, [(2, 0, false), (0, 3, true), (3, 0, false), (3, 1, true), (3, 4, false), (3, 4, true),
    (4, 3, false), (1, 4, false), (2, 4, false), (4, 2, false)], 2397, 1024⟩,
  ⟨.t7b, [(4, 3, true), (0, 5, true), (5, 0, false), (1, 3, false), (4, 1, false), (2, 4, true),
    (4, 2, false), (5, 2, false), (3, 6, false), (6, 4, false), (5, 6, true),
    (6, 5, false)], 2397, 512⟩,
  ⟨.t6a, [(3, 4, false), (3, 4, true), (4, 3, true), (4, 5, false), (5, 4, true), (5, 3, true),
    (0, 3, true), (5, 0, true), (3, 1, true), (1, 4, true), (2, 5, true), (5, 2, true)], 3421, 0⟩,
  ⟨.t5_0, [(0, 3, true), (3, 0, true), (3, 2, false), (3, 4, true), (4, 3, false), (1, 4, false),
    (4, 1, false), (2, 4, true)], 2409, 0⟩,
  ⟨.t5_2, [(3, 0, false), (1, 3, true), (2, 3, false), (3, 2, true), (3, 4, false), (3, 4, true),
    (4, 3, false), (4, 3, true), (0, 4, true), (4, 1, true)], 3437, 0⟩,
  ⟨.t5_0, [(0, 3, true), (3, 0, true), (2, 3, true), (3, 2, false), (3, 4, false), (4, 3, true),
    (1, 4, true), (4, 1, true), (2, 4, false), (4, 2, true)], 3437, 16⟩,
  ⟨.t7c, [(1, 3, false), (4, 0, false), (5, 1, false), (4, 2, true), (2, 5, false), (3, 5, true),
    (5, 4, false), (3, 6, false), (6, 3, true), (4, 6, true), (6, 4, true), (0, 6, false),
    (6, 1, false)], 3437, 512⟩,
  ⟨.t5_0, [(1, 0, true), (0, 3, true), (3, 0, true), (3, 1, true), (3, 2, false), (3, 4, false),
    (4, 3, true), (1, 4, true), (4, 1, true), (2, 4, false), (4, 2, true)], 3437, 640⟩,
  ⟨.t6a, [(4, 5, false), (4, 5, true), (5, 4, true), (5, 3, false), (5, 3, true), (3, 5, false),
    (3, 5, true), (0, 3, false), (5, 0, false), (3, 1, false), (1, 4, false), (4, 2, false),
    (2, 5, false)], 3453, 0⟩,
  ⟨.t4, [(0, 3, false), (3, 0, true), (1, 3, true), (3, 1, false), (2, 3, false),
    (3, 2, true)], 1625, 0⟩,
  ⟨.t5_0, [(0, 3, false), (3, 0, true), (3, 1, false), (3, 4, false), (4, 3, false),
    (1, 4, true), (2, 4, false), (4, 2, true)], 1625, 4⟩,
  ⟨.t4, [(0, 1, false), (0, 3, false), (3, 0, true), (1, 3, true), (3, 1, false), (2, 3, false),
    (3, 2, true)], 1625, 2052⟩,
  ⟨.t4, [(0, 1, false), (1, 2, false), (0, 3, true), (3, 0, false), (1, 3, false), (3, 1, true),
    (2, 3, true), (3, 2, false)], 1625, 2084⟩,
  ⟨.t5_2, [(1, 3, true), (3, 1, false), (2, 3, false), (3, 2, true), (3, 4, false),
    (4, 3, false), (0, 4, false), (4, 0, true), (1, 4, true), (4, 1, false)], 1625, 260⟩,
  ⟨.t6a, [(5, 4, false), (3, 5, true), (0, 3, false), (3, 0, true), (5, 0, false), (1, 3, true),
    (3, 1, false), (4, 1, true), (2, 5, true), (5, 2, false)], 1625, 2304⟩,
  ⟨.t5_0, [(0, 1, false), (0, 3, true), (3, 0, false), (1, 3, false), (3, 4, true), (4, 3, true),
    (4, 1, false), (2, 4, false), (4, 2, true)], 1625, 2308⟩,
  ⟨.t4, [(0, 1, false), (1, 0, false), (0, 3, false), (3, 0, true), (1, 3, true), (3, 1, false),
    (2, 3, false), (3, 2, true)], 1625, 2436⟩,
  ⟨.t4, [(0, 3, true), (3, 0, true), (1, 3, true), (3, 1, true), (2, 3, false),
    (3, 2, true)], 2645, 0⟩,
  ⟨.t5_0, [(0, 3, true), (3, 0, true), (3, 1, true), (3, 4, false), (3, 4, true), (4, 3, false),
    (1, 4, true), (2, 4, false), (4, 2, true)], 2653, 0⟩,
  ⟨.t6a, [(3, 4, false), (4, 5, false), (5, 3, true), (0, 3, false), (0, 5, true), (5, 0, false),
    (1, 4, false), (4, 1, false), (2, 4, true), (2, 5, true), (5, 2, false)], 3677, 0⟩,
  ⟨.t5_0, [(0, 3, true), (3, 0, true), (2, 3, false), (3, 2, true), (3, 4, false), (4, 3, true),
    (1, 4, false), (4, 1, true), (2, 4, true), (4, 2, false)], 3677, 32⟩,
  ⟨.t7c, [(1, 3, false), (4, 0, false), (5, 1, false), (4, 2, false), (2, 5, false),
    (3, 5, true), (5, 4, true), (3, 6, false), (6, 3, true), (4, 6, false), (6, 4, false),
    (0, 6, false), (6, 1, false)], 3677, 256⟩,
  ⟨.t5_1, [(1, 0, false), (0, 3, true), (1, 3, false), (3, 1, true), (2, 3, true), (3, 4, false),
    (4, 3, true), (0, 4, false), (4, 0, false), (2, 4, true), (4, 2, false)], 3677, 384⟩,
  ⟨.t6a, [(4, 5, true), (5, 3, false), (5, 3, true), (3, 5, false), (3, 5, true), (0, 3, true),
    (5, 0, true), (3, 1, true), (1, 4, true), (2, 5, false), (5, 2, false)], 3693, 0⟩,
  ⟨.t6a, [(4, 3, true), (4, 5, true), (5, 4, false), (5, 4, true), (3, 5, true), (0, 3, false),
    (5, 0, true), (3, 1, false), (1, 4, false), (4, 2, false), (2, 5, false)], 3709, 0⟩,
  ⟨.t5_0, [(0, 3, false), (3, 0, true), (2, 3, true), (3, 2, true), (3, 4, false), (4, 3, true),
    (1, 4, false), (4, 1, false), (2, 4, true), (4, 2, false)], 2909, 0⟩,
  ⟨.t4, [(0, 3, true), (3, 0, false), (1, 3, false), (3, 1, true), (2, 3, false), (2, 3, true),
    (3, 2, false), (3, 2, true)], 4061, 0⟩,
  ⟨.t4, [(0, 3, false), (3, 0, true), (1, 3, false), (3, 1, false), (2, 3, false), (2, 3, true),
    (3, 2, false), (3, 2, true)], 4077, 0⟩
]

/-- The 17 `Sym96` reducer indices strictly decreasing every non-minimal `dirCode < 4096`. -/
@[expose] def reducerSyms17 : List ℕ :=
  [56, 27, 3, 2, 17, 32, 88, 24, 16, 1, 40, 19, 34, 64, 26, 72, 74]

/-- Binary search tree of natural numbers for `O(log n)` kernel membership checks. -/
inductive NatTree where
  /-- Empty leaf. -/
  | leaf
  /-- Internal node with key `k` and left/right subtrees. -/
  | node (k : ℕ) (l r : NatTree)
  deriving DecidableEq

/-- BST membership test on `NatTree`. -/
@[expose] def NatTree.contains : NatTree → ℕ → Bool
  | .leaf, _ => false
  | .node k l r, x =>
      if x == k then true else if x < k then l.contains x else r.contains x

/-- Universal predicate check over all keys in a `NatTree`. -/
@[expose] def NatTree.all (f : ℕ → Bool) : NatTree → Bool
  | .leaf => true
  | .node k l r => f k && l.all f && r.all f

private lemma NatTree.all_spec {t : NatTree} {f : ℕ → Bool}
    (hall : t.all f = true) {x : ℕ} (hx : t.contains x = true) : f x = true := by
  induction t with
  | leaf => simp [NatTree.contains] at hx
  | node k l r ihl ihr =>
    simp only [NatTree.all, Bool.and_eq_true] at hall
    simp only [NatTree.contains] at hx
    split_ifs at hx with h1 h2
    · have : x = k := beq_iff_eq.mp h1
      exact this ▸ hall.1.1
    · exact ihl hall.1.2 hx
    · exact ihr hall.2 hx

/-- Binary search tree of closure witnesses keyed by `cd * 4096 + cv`, storing `(gid, sidx)`. -/
inductive WitTree where
  /-- Empty leaf. -/
  | leaf
  /-- Internal node with key `key = cd * 4096 + cv`, gadget index `gid`, and symmetry `sidx`. -/
  | node (key gid sidx : ℕ) (l r : WitTree)
  deriving DecidableEq

/-- BST lookup on `WitTree`. -/
@[expose] def WitTree.find? : WitTree → ℕ → Option (ℕ × ℕ)
  | .leaf, _ => none
  | .node key gid sidx l r, x =>
      if x == key then some (gid, sidx)
      else if x < key then l.find? x else r.find? x

/-- Balanced BST of `minDirOrbits154` (depth `≤ 8`) for fast kernel membership tests. -/
@[expose] def minOrbitsTree154 : NatTree :=
  (NatTree.node 355 (NatTree.node 125 (NatTree.node 55 (NatTree.node 20 (NatTree.node 7
  (NatTree.node 3 (NatTree.node 1 (NatTree.node 0 NatTree.leaf NatTree.leaf) NatTree.leaf)
  (NatTree.node 5 NatTree.leaf NatTree.leaf)) (NatTree.node 18 (NatTree.node 17 (NatTree.node 15
  NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 19 NatTree.leaf NatTree.leaf)))
  (NatTree.node 29 (NatTree.node 23 (NatTree.node 22 (NatTree.node 21 NatTree.leaf NatTree.leaf)
  NatTree.leaf) (NatTree.node 28 NatTree.leaf NatTree.leaf)) (NatTree.node 51 (NatTree.node 31
  (NatTree.node 30 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 53 NatTree.leaf
  NatTree.leaf)))) (NatTree.node 86 (NatTree.node 70 (NatTree.node 63 (NatTree.node 61
  (NatTree.node 60 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 69 NatTree.leaf
  NatTree.leaf)) (NatTree.node 79 (NatTree.node 77 (NatTree.node 71 NatTree.leaf NatTree.leaf)
  NatTree.leaf) (NatTree.node 85 NatTree.leaf NatTree.leaf))) (NatTree.node 94 (NatTree.node 91
  (NatTree.node 89 (NatTree.node 87 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 93
  NatTree.leaf NatTree.leaf)) (NatTree.node 119 (NatTree.node 95 NatTree.leaf NatTree.leaf)
  (NatTree.node 124 NatTree.leaf NatTree.leaf))))) (NatTree.node 325 (NatTree.node 282
  (NatTree.node 223 (NatTree.node 221 (NatTree.node 207 (NatTree.node 127 NatTree.leaf
  NatTree.leaf) NatTree.leaf) (NatTree.node 222 NatTree.leaf NatTree.leaf)) (NatTree.node 278
  (NatTree.node 277 (NatTree.node 255 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 279
  NatTree.leaf NatTree.leaf))) (NatTree.node 317 (NatTree.node 311 (NatTree.node 287 (NatTree.node
  283 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 315 NatTree.leaf NatTree.leaf))
  (NatTree.node 322 (NatTree.node 321 (NatTree.node 319 NatTree.leaf NatTree.leaf) NatTree.leaf)
  (NatTree.node 323 NatTree.leaf NatTree.leaf)))) (NatTree.node 341 (NatTree.node 331
  (NatTree.node 329 (NatTree.node 327 (NatTree.node 326 NatTree.leaf NatTree.leaf) NatTree.leaf)
  (NatTree.node 330 NatTree.leaf NatTree.leaf)) (NatTree.node 335 (NatTree.node 334 (NatTree.node
  333 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 339 NatTree.leaf NatTree.leaf)))
  (NatTree.node 347 (NatTree.node 345 (NatTree.node 343 (NatTree.node 342 NatTree.leaf
  NatTree.leaf) NatTree.leaf) (NatTree.node 346 NatTree.leaf NatTree.leaf)) (NatTree.node 350
  (NatTree.node 349 NatTree.leaf NatTree.leaf) (NatTree.node 351 NatTree.leaf NatTree.leaf))))))
  (NatTree.node 975 (NatTree.node 470 (NatTree.node 379 (NatTree.node 365 (NatTree.node 361
  (NatTree.node 359 (NatTree.node 358 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 363
  NatTree.leaf NatTree.leaf)) (NatTree.node 371 (NatTree.node 367 (NatTree.node 366 NatTree.leaf
  NatTree.leaf) NatTree.leaf) (NatTree.node 375 NatTree.leaf NatTree.leaf))) (NatTree.node 455
  (NatTree.node 383 (NatTree.node 382 (NatTree.node 381 NatTree.leaf NatTree.leaf) NatTree.leaf)
  (NatTree.node 451 NatTree.leaf NatTree.leaf)) (NatTree.node 467 (NatTree.node 463 (NatTree.node
  459 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 469 NatTree.leaf NatTree.leaf))))
  (NatTree.node 509 (NatTree.node 478 (NatTree.node 475 (NatTree.node 474 (NatTree.node 471
  NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 477 NatTree.leaf NatTree.leaf))
  (NatTree.node 503 (NatTree.node 499 (NatTree.node 479 NatTree.leaf NatTree.leaf) NatTree.leaf)
  (NatTree.node 507 NatTree.leaf NatTree.leaf))) (NatTree.node 863 (NatTree.node 855 (NatTree.node
  831 (NatTree.node 511 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 859 NatTree.leaf
  NatTree.leaf)) (NatTree.node 963 (NatTree.node 895 NatTree.leaf NatTree.leaf) (NatTree.node 967
  NatTree.leaf NatTree.leaf))))) (NatTree.node 1407 (NatTree.node 1382 (NatTree.node 1366
  (NatTree.node 1023 (NatTree.node 991 (NatTree.node 983 NatTree.leaf NatTree.leaf) NatTree.leaf)
  (NatTree.node 1365 NatTree.leaf NatTree.leaf)) (NatTree.node 1371 (NatTree.node 1370
  (NatTree.node 1367 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 1375 NatTree.leaf
  NatTree.leaf))) (NatTree.node 1399 (NatTree.node 1387 (NatTree.node 1385 (NatTree.node 1383
  NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 1391 NatTree.leaf NatTree.leaf))
  (NatTree.node 1405 (NatTree.node 1403 NatTree.leaf NatTree.leaf) (NatTree.node 1406 NatTree.leaf
  NatTree.leaf)))) (NatTree.node 1519 (NatTree.node 1467 (NatTree.node 1438 (NatTree.node 1435
  (NatTree.node 1434 NatTree.leaf NatTree.leaf) NatTree.leaf) (NatTree.node 1439 NatTree.leaf
  NatTree.leaf)) (NatTree.node 1471 (NatTree.node 1470 (NatTree.node 1469 NatTree.leaf
  NatTree.leaf) NatTree.leaf) (NatTree.node 1503 NatTree.leaf NatTree.leaf))) (NatTree.node 2011
  (NatTree.node 1983 (NatTree.node 1919 (NatTree.node 1535 NatTree.leaf NatTree.leaf)
  NatTree.leaf) (NatTree.node 2007 NatTree.leaf NatTree.leaf)) (NatTree.node 2047 (NatTree.node
  2015 NatTree.leaf NatTree.leaf) (NatTree.node 4095 NatTree.leaf NatTree.leaf)))))))

/-- Balanced BST of `closureWits157` keyed by `cd * 4096 + cv` (depth `≤ 8`). -/
@[expose] def witTree157 : WitTree :=
  (WitTree.node 5661185 26 72 (WitTree.node 4493312 4 35 (WitTree.node 1468544 6 74 (WitTree.node
  565248 1 11 (WitTree.node 364544 4 24 (WitTree.node 299008 1 9 (WitTree.node 286720 1 10
  (WitTree.node 0 0 0 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node 360448 1 40
  WitTree.leaf WitTree.leaf)) (WitTree.node 507904 2 40 (WitTree.node 417792 4 27 (WitTree.node
  409600 1 43 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node 544768 1 8 WitTree.leaf
  WitTree.leaf))) (WitTree.node 815104 2 8 (WitTree.node 696320 4 26 (WitTree.node 688128 1 42
  (WitTree.node 606208 1 41 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node 770048 2 41
  WitTree.leaf WitTree.leaf)) (WitTree.node 1458176 4 0 (WitTree.node 1441792 1 18 (WitTree.node
  831488 2 9 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node 1468416 5 74 WitTree.leaf
  WitTree.leaf)))) (WitTree.node 2450432 3 72 (WitTree.node 1681408 3 73 (WitTree.node 1654784 4 2
  (WitTree.node 1638400 1 16 (WitTree.node 1479680 3 75 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 1659968 6 72 WitTree.leaf WitTree.leaf)) (WitTree.node 1948672 9 73 (WitTree.node
  1932288 8 72 (WitTree.node 1927168 7 72 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node
  2424832 1 17 WitTree.leaf WitTree.leaf))) (WitTree.node 4029440 10 72 (WitTree.node 2463872 6 73
  (WitTree.node 2463744 5 73 (WitTree.node 2457600 4 3 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 3997696 2 16 WitTree.leaf WitTree.leaf)) (WitTree.node 4231168 1 25 (WitTree.node
  4218880 1 26 (WitTree.node 4045824 10 73 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node
  4481024 4 32 WitTree.leaf WitTree.leaf))))) (WitTree.node 5636096 4 40 (WitTree.node 5373952 1 2
  (WitTree.node 4808960 3 26 (WitTree.node 4707072 8 24 (WitTree.node 4612616 6 27 (WitTree.node
  4612608 5 27 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node 4711168 8 27 WitTree.leaf
  WitTree.leaf)) (WitTree.node 5251072 1 35 (WitTree.node 4973312 9 26 (WitTree.node 4969216 9 25
  WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node 5267456 4 8 WitTree.leaf WitTree.leaf)))
  (WitTree.node 5529616 5 8 (WitTree.node 5400704 6 66 (WitTree.node 5398656 5 66 (WitTree.node
  5382144 4 19 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node 5410880 3 64 WitTree.leaf
  WitTree.leaf)) (WitTree.node 5611520 32 64 (WitTree.node 5550096 7 11 (WitTree.node 5529617 6 8
  WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node 5615616 33 75 WitTree.leaf
  WitTree.leaf)))) (WitTree.node 5660689 28 16 (WitTree.node 5660672 24 3 (WitTree.node 5652481 5
  0 (WitTree.node 5644808 6 19 (WitTree.node 5644296 5 19 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 5652497 6 0 WitTree.leaf WitTree.leaf)) (WitTree.node 5660681 29 64 (WitTree.node
  5660680 25 3 (WitTree.node 5660673 25 16 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node
  5660688 25 24 WitTree.leaf WitTree.leaf))) (WitTree.node 5660808 29 11 (WitTree.node 5660800 25
  34 (WitTree.node 5660697 30 64 (WitTree.node 5660696 26 64 WitTree.leaf WitTree.leaf)
  WitTree.leaf) (WitTree.node 5660801 26 16 WitTree.leaf WitTree.leaf)) (WitTree.node 5660817 30
  16 (WitTree.node 5660816 29 16 WitTree.leaf WitTree.leaf) (WitTree.node 5661184 25 11
  WitTree.leaf WitTree.leaf)))))) (WitTree.node 5754880 17 64 (WitTree.node 5662865 31 16
  (WitTree.node 5662720 25 42 (WitTree.node 5661208 30 91 (WitTree.node 5661200 29 72
  (WitTree.node 5661193 30 83 (WitTree.node 5661192 28 3 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 5661201 30 72 WitTree.leaf WitTree.leaf)) (WitTree.node 5661313 27 11
  (WitTree.node 5661312 26 11 (WitTree.node 5661209 31 64 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 5661320 30 11 WitTree.leaf WitTree.leaf))) (WitTree.node 5662744 27 3
  (WitTree.node 5662736 26 24 (WitTree.node 5662728 26 3 (WitTree.node 5662721 29 24 WitTree.leaf
  WitTree.leaf) WitTree.leaf) (WitTree.node 5662737 30 24 WitTree.leaf WitTree.leaf))
  (WitTree.node 5662856 30 42 (WitTree.node 5662849 30 58 (WitTree.node 5662848 28 34 WitTree.leaf
  WitTree.leaf) WitTree.leaf) (WitTree.node 5662864 30 50 WitTree.leaf WitTree.leaf))))
  (WitTree.node 5673472 12 83 (WitTree.node 5672960 11 64 (WitTree.node 5663360 30 34
  (WitTree.node 5663240 30 3 (WitTree.node 5663232 29 3 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 5663368 31 3 WitTree.leaf WitTree.leaf)) (WitTree.node 5672976 12 64 (WitTree.node
  5672964 12 88 (WitTree.node 5672962 12 75 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node
  5672978 13 64 WitTree.leaf WitTree.leaf))) (WitTree.node 5734402 7 0 (WitTree.node 5681168 16 75
  (WitTree.node 5681152 14 75 (WitTree.node 5673476 13 83 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 5681664 15 75 WitTree.leaf WitTree.leaf)) (WitTree.node 5746688 40 64
  (WitTree.node 5742592 33 64 (WitTree.node 5738498 16 64 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 5750787 8 0 WitTree.leaf WitTree.leaf))))) (WitTree.node 5939712 12 11
  (WitTree.node 5857312 12 26 (WitTree.node 5761024 35 64 (WitTree.node 5759488 36 91
  (WitTree.node 5758977 36 64 (WitTree.node 5758976 34 64 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 5759489 37 64 WitTree.leaf WitTree.leaf)) (WitTree.node 5857280 11 16
  (WitTree.node 5840900 3 16 (WitTree.node 5808160 3 11 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 5857281 12 16 WitTree.leaf WitTree.leaf))) (WitTree.node 5873664 18 2
  (WitTree.node 5859328 12 50 (WitTree.node 5857344 12 56 (WitTree.node 5857313 13 16 WitTree.leaf
  WitTree.leaf) WitTree.leaf) (WitTree.node 5859392 13 50 WitTree.leaf WitTree.leaf))
  (WitTree.node 5939204 12 2 (WitTree.node 5939200 11 2 (WitTree.node 5931010 3 2 WitTree.leaf
  WitTree.leaf) WitTree.leaf) (WitTree.node 5939264 12 35 WitTree.leaf WitTree.leaf))))
  (WitTree.node 6023168 20 66 (WitTree.node 6017024 38 66 (WitTree.node 5941312 13 35
  (WitTree.node 5941248 12 42 (WitTree.node 5939716 13 2 WitTree.leaf WitTree.leaf) WitTree.leaf)
  (WitTree.node 6012931 9 2 WitTree.leaf WitTree.leaf)) (WitTree.node 6021632 21 90 (WitTree.node
  6021121 21 66 (WitTree.node 6021120 19 66 WitTree.leaf WitTree.leaf) WitTree.leaf) (WitTree.node
  6021633 22 66 WitTree.leaf WitTree.leaf))) (WitTree.node 8171568 10 11 (WitTree.node 8122368 42
  65 (WitTree.node 7860224 41 64 (WitTree.node 7352320 2 32 WitTree.leaf WitTree.leaf)
  WitTree.leaf) (WitTree.node 8155184 10 8 WitTree.leaf WitTree.leaf)) (WitTree.node 8220672 23 8
  (WitTree.node 8204300 10 16 WitTree.leaf WitTree.leaf) (WitTree.node 8237056 39 8 WitTree.leaf
  WitTree.leaf)))))))

/-- Certificate 1: all 43 gadgets have arcs inside their planar templates. -/
private lemma gadgets43_arcsValid : gadgets43Table.all GadgetSpec.arcsValid = true := by
  decide

private def checkEvalAt (k : ℕ) : Bool :=
  match gadgets43Table[k]? with
  | none => true
  | some g => g.evalDirBits == g.dirBits && g.evalViaBits == g.viaBits

private lemma gadgets43_eval_b0 :
    (checkEvalAt 0 && checkEvalAt 1 && checkEvalAt 2 && checkEvalAt 3 && checkEvalAt 4) = true := by
  decide
private lemma gadgets43_eval_b1 :
    (checkEvalAt 5 && checkEvalAt 6 && checkEvalAt 7 && checkEvalAt 8 && checkEvalAt 9) = true := by
  decide
private lemma gadgets43_eval_b2 :
    (checkEvalAt 10 && checkEvalAt 11 && checkEvalAt 12 && checkEvalAt 13) = true := by decide
private lemma gadgets43_eval_b3 :
    (checkEvalAt 14 && checkEvalAt 15 && checkEvalAt 16 && checkEvalAt 17) = true := by decide
private lemma gadgets43_eval_b4 :
    (checkEvalAt 18 && checkEvalAt 19 && checkEvalAt 20 && checkEvalAt 21) = true := by decide
private lemma gadgets43_eval_b5 :
    (checkEvalAt 22 && checkEvalAt 23 && checkEvalAt 24 && checkEvalAt 25) = true := by decide
private lemma gadgets43_eval_b6 :
    (checkEvalAt 26 && checkEvalAt 27 && checkEvalAt 28 && checkEvalAt 29) = true := by decide
private lemma gadgets43_eval_b7 :
    (checkEvalAt 30 && checkEvalAt 31 && checkEvalAt 32) = true := by decide
private lemma gadgets43_eval_b8 :
    (checkEvalAt 33 && checkEvalAt 34 && checkEvalAt 35) = true := by decide
private lemma gadgets43_eval_b9 :
    (checkEvalAt 36 && checkEvalAt 37) = true := by decide
private lemma gadgets43_eval_b10 :
    (checkEvalAt 38 && checkEvalAt 39) = true := by decide
private lemma gadgets43_eval_b11 : checkEvalAt 40 = true := by decide
private lemma gadgets43_eval_b12 : checkEvalAt 41 = true := by decide
private lemma gadgets43_eval_b13 : checkEvalAt 42 = true := by decide

/-- Certificate 2: all 43 gadgets evaluate to their exact precomputed `(dirBits, viaBits)`. -/
private lemma gadgets43_evalEq :
    ∀ g ∈ gadgets43Table, g.evalDirBits = g.dirBits ∧ g.evalViaBits = g.viaBits := by
  intro g hg
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
  have hlen : gadgets43Table.length = 43 := by decide
  rw [hlen] at hk
  have hchk : checkEvalAt k = true := by
    have h0 := gadgets43_eval_b0; have h1 := gadgets43_eval_b1; have h2 := gadgets43_eval_b2
    have h3 := gadgets43_eval_b3; have h4 := gadgets43_eval_b4; have h5 := gadgets43_eval_b5
    have h6 := gadgets43_eval_b6; have h7 := gadgets43_eval_b7; have h8 := gadgets43_eval_b8
    have h9 := gadgets43_eval_b9; have h10 := gadgets43_eval_b10; have h11 := gadgets43_eval_b11
    have h12 := gadgets43_eval_b12; have h13 := gadgets43_eval_b13
    simp only [Bool.and_eq_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    interval_cases k
    · exact h0.1.1.1.1
    · exact h0.1.1.1.2
    · exact h0.1.1.2
    · exact h0.1.2
    · exact h0.2
    · exact h1.1.1.1.1
    · exact h1.1.1.1.2
    · exact h1.1.1.2
    · exact h1.1.2
    · exact h1.2
    · exact h2.1.1.1
    · exact h2.1.1.2
    · exact h2.1.2
    · exact h2.2
    · exact h3.1.1.1
    · exact h3.1.1.2
    · exact h3.1.2
    · exact h3.2
    · exact h4.1.1.1
    · exact h4.1.1.2
    · exact h4.1.2
    · exact h4.2
    · exact h5.1.1.1
    · exact h5.1.1.2
    · exact h5.1.2
    · exact h5.2
    · exact h6.1.1.1
    · exact h6.1.1.2
    · exact h6.1.2
    · exact h6.2
    · exact h7.1.1
    · exact h7.1.2
    · exact h7.2
    · exact h8.1.1
    · exact h8.1.2
    · exact h8.2
    · exact h9.1
    · exact h9.2
    · exact h10.1
    · exact h10.2
    · exact h11
    · exact h12
    · exact h13
  have hget : gadgets43Table[k]? = some gadgets43Table[k] := List.getElem?_eq_getElem (by omega)
  simp only [checkEvalAt, hget, Bool.and_eq_true, beq_iff_eq] at hchk
  exact hchk

/-- Gauge bit at vertex `u` induced by terminal gauge `gtIdx < 8` and internal mask `m`. -/
@[expose] def fullGaugeBit (gtIdx m u : ℕ) : ℕ :=
  match u with
  | 0 => (gtIdx / 4) % 2
  | 1 => (gtIdx / 2) % 2
  | 2 => gtIdx % 2
  | u' + 3 => (m >>> u') % 2

/-- Full-vertex `ZMod 2` gauge function for `gtIdx < 8` and internal mask `m`. -/
@[expose] def fullGaugeFin {n : ℕ} (gtIdx m : ℕ) (u : Fin n) : ZMod 2 :=
  if fullGaugeBit gtIdx m u.val == 1 then 1 else 0

/-- Number of weight-`0` arcs in `g` after applying terminal gauge `gtIdx` and internal mask `m`. -/
@[expose] def evenArcCountGauge (g : GadgetSpec) (gtIdx m : ℕ) : ℕ :=
  (g.rawArcs.filter (fun a ↦
    ((if a.2.2 then 1 else 0) +
      fullGaugeBit gtIdx m a.1 + fullGaugeBit gtIdx m a.2.1) % 2 == 0)).length

/-- Number of off-diagonal pairs `(i, j)` with `0 ∈ dir` after terminal gauge `gtIdx`. -/
@[expose] def evenDirCountGauge (dirBits gtIdx : ℕ) : ℕ :=
  let g (i : ℕ) : ℕ := match i with
    | 0 => (gtIdx / 4) % 2 | 1 => (gtIdx / 2) % 2 | _ => gtIdx % 2
  let has (i j : ℕ) : ℕ :=
    if dirBits.testBit (2 * pairIdxNat i j + (g i + g j) % 2) then 1 else 0
  has 0 1 + has 0 2 + has 1 0 + has 1 2 + has 2 0 + has 2 1

/-- Check that for a gadget `g` and every terminal gauge `gtIdx < 8`, there is an internal mask
`m < 2 ^ (g.tmpl.n - 3)` yielding total vertex count `≤ 17` even after adding all missing even
direct paths. -/
@[expose] def checkGadgetVertexBound (g : GadgetSpec) : Bool :=
  (List.range 8).all (fun gtIdx ↦
    (List.range (1 <<< (g.tmpl.n - 3))).any (fun m ↦
      g.tmpl.n + evenArcCountGauge g gtIdx m + (6 - evenDirCountGauge g.dirBits gtIdx) ≤ 17))

/-- Certificate 3: every gadget under every terminal gauge admits an internal gauge keeping total
mimicking-network size `≤ 17 ≤ 18`. -/
private lemma gadgets43_vertexBound :
    gadgets43Table.all checkGadgetVertexBound = true := by
  decide

/-- Balanced binary-tree check that every `d ∈ [start, start + 2^k)` is either strictly reduced
by `reducerSyms17` or stored in `minOrbitsTree154` (recursion depth `k ≤ 8`). -/
@[expose] def checkReducedPow2 (start : ℕ) : ℕ → Bool
  | 0 => reducerSyms17.any (fun sidx ↦ actBits sidx start < start) ||
      minOrbitsTree154.contains start
  | k + 1 => checkReducedPow2 start k && checkReducedPow2 (start + (1 <<< k)) k

private lemma checkReducedPow2_spec : ∀ (k start d : ℕ),
    checkReducedPow2 start k = true → start ≤ d → d < start + 2 ^ k →
    (∃ sidx ∈ reducerSyms17, actBits sidx d < d) ∨ minOrbitsTree154.contains d = true := by
  intro k
  induction k with
  | zero =>
    intro start d hchk hlo hhi
    have hd : d = start := by omega
    subst hd
    simpa [checkReducedPow2, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] using hchk
  | succ k ih =>
    intro start d hchk hlo hhi
    simp only [checkReducedPow2, Bool.and_eq_true] at hchk
    have hpow : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    rw [hpow] at hchk
    by_cases hlt : d < start + 2 ^ k
    · exact ih start d hchk.1 hlo hlt
    · exact ih (start + 2 ^ k) d hchk.2 (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private lemma red_p0 : checkReducedPow2 0 8 = true := by decide
private lemma red_p1 : checkReducedPow2 256 8 = true := by decide
private lemma red_p2 : checkReducedPow2 512 8 = true := by decide
private lemma red_p3 : checkReducedPow2 768 8 = true := by decide
private lemma red_p4 : checkReducedPow2 1024 8 = true := by decide
private lemma red_p5 : checkReducedPow2 1280 8 = true := by decide
private lemma red_p6 : checkReducedPow2 1536 8 = true := by decide
private lemma red_p7 : checkReducedPow2 1792 8 = true := by decide
private lemma red_p8 : checkReducedPow2 2048 8 = true := by decide
private lemma red_p9 : checkReducedPow2 2304 8 = true := by decide
private lemma red_p10 : checkReducedPow2 2560 8 = true := by decide
private lemma red_p11 : checkReducedPow2 2816 8 = true := by decide
private lemma red_p12 : checkReducedPow2 3072 8 = true := by decide
private lemma red_p13 : checkReducedPow2 3328 8 = true := by decide
private lemma red_p14 : checkReducedPow2 3584 8 = true := by decide
private lemma red_p15 : checkReducedPow2 3840 8 = true := by decide

private lemma all4096_reduced {d : ℕ} (hd : d < 4096) :
    (∃ sidx ∈ reducerSyms17, actBits sidx d < d) ∨ minOrbitsTree154.contains d = true := by
  by_cases h0 : d < 256
  · exact checkReducedPow2_spec 8 0 d red_p0 (by omega) h0
  by_cases h1 : d < 512
  · exact checkReducedPow2_spec 8 256 d red_p1 (by omega) h1
  by_cases h2 : d < 768
  · exact checkReducedPow2_spec 8 512 d red_p2 (by omega) h2
  by_cases h3 : d < 1024
  · exact checkReducedPow2_spec 8 768 d red_p3 (by omega) h3
  by_cases h4 : d < 1280
  · exact checkReducedPow2_spec 8 1024 d red_p4 (by omega) h4
  by_cases h5 : d < 1536
  · exact checkReducedPow2_spec 8 1280 d red_p5 (by omega) h5
  by_cases h6 : d < 1792
  · exact checkReducedPow2_spec 8 1536 d red_p6 (by omega) h6
  by_cases h7 : d < 2048
  · exact checkReducedPow2_spec 8 1792 d red_p7 (by omega) h7
  by_cases h8 : d < 2304
  · exact checkReducedPow2_spec 8 2048 d red_p8 (by omega) h8
  by_cases h9 : d < 2560
  · exact checkReducedPow2_spec 8 2304 d red_p9 (by omega) h9
  by_cases h10 : d < 2816
  · exact checkReducedPow2_spec 8 2560 d red_p10 (by omega) h10
  by_cases h11 : d < 3072
  · exact checkReducedPow2_spec 8 2816 d red_p11 (by omega) h11
  by_cases h12 : d < 3328
  · exact checkReducedPow2_spec 8 3072 d red_p12 (by omega) h12
  by_cases h13 : d < 3584
  · exact checkReducedPow2_spec 8 3328 d red_p13 (by omega) h13
  by_cases h14 : d < 3840
  · exact checkReducedPow2_spec 8 3584 d red_p14 (by omega) h14
  exact checkReducedPow2_spec 8 3840 d red_p15 (by omega) hd

/-- List of set bit positions `< 12` in `mask`. -/
@[expose] def bitsOfMask (mask : ℕ) : List ℕ :=
  (List.range 12).filter (fun k ↦ mask.testBit k)

/-- Recursively check `f` on every submask formed by toggling the bit positions in `bits`. -/
@[expose] def forAllSubmasksList (acc : ℕ) (bits : List ℕ) (f : ℕ → Bool) : Bool :=
  match bits with
  | [] => f acc
  | b :: bs => forAllSubmasksList acc bs f && forAllSubmasksList (acc ||| (1 <<< b)) bs f

private lemma forAllSubmasksList_spec (bits : List ℕ) (f : ℕ → Bool) :
    ∀ (acc v : ℕ), bits.Nodup → (∀ k ∈ bits, acc.testBit k = false) →
      (∀ k, k ∉ bits → v.testBit k = acc.testBit k) →
      forAllSubmasksList acc bits f = true → f v = true := by
  induction bits with
  | nil =>
    intro acc v _ _ heq hf
    have : v = acc := Nat.eq_of_testBit_eq (fun k ↦ heq k (by simp))
    exact this ▸ hf
  | cons b bs ih =>
    intro acc v hnd hdisj heq hf
    simp only [forAllSubmasksList, Bool.and_eq_true] at hf
    obtain ⟨hb_not_bs, hbs_nd⟩ := List.nodup_cons.mp hnd
    by_cases hvb : v.testBit b = true
    · refine ih (acc ||| (1 <<< b)) v hbs_nd ?_ ?_ hf.2
      · intro k hk
        rw [Nat.testBit_or, testBit_one_shift]
        have hne : b ≠ k := fun h ↦ hb_not_bs (h ▸ hk)
        simp [hne, hdisj k (List.mem_cons_of_mem b hk)]
      · intro k hk
        by_cases hkb : k = b
        · subst hkb; rw [Nat.testBit_or, testBit_one_shift]; simp [hvb]
        · rw [Nat.testBit_or, testBit_one_shift]
          have hne : b ≠ k := Ne.symm hkb
          simp only [hne, decide_false, Bool.or_false]
          exact heq k (by simp [hkb, hk])
    · have hvbf : v.testBit b = false := Bool.eq_false_iff.mpr hvb
      refine ih acc v hbs_nd (fun k hk ↦ hdisj k (List.mem_cons_of_mem b hk)) ?_ hf.1
      intro k hk
      by_cases hkb : k = b
      · subst k; rw [hvbf, hdisj b List.mem_cons_self]
      · exact heq k (by simp [hkb, hk])

/-- Verify a closure `(cd, cv)` against `witTree157` and `gadgets43Table`. -/
@[expose] def checkClosureCovered (cd cv : ℕ) : Bool :=
  match witTree157.find? (cd * 4096 + cv) with
  | none => false
  | some (gid, sidx) =>
    match gadgets43Table[gid]? with
    | none => false
    | some g => (actBits sidx g.dirBits == cd) && (actBits sidx g.viaBits == cv)

/-- Check that every algebraically valid `v` for minimal `dir` code `d` has its repaired closure
covered by `gadgets43Table` up to `Sym96`. -/
@[expose] def checkMinOrbit (d : ℕ) : Bool :=
  forAllSubmasksList 0 (bitsOfMask (allowedViaMask d)) (fun v ↦
    if isAlgValidBits d v then
      let c := closureRepairedBits d v
      checkClosureCovered c.1 c.2
    else true)

private def NatTree.leftSub : NatTree → NatTree
  | .leaf => .leaf
  | .node _ l _ => l

private def NatTree.rightSub : NatTree → NatTree
  | .leaf => .leaf
  | .node _ _ r => r

private lemma NatTree.all_node {f : ℕ → Bool} {k : ℕ} {l r : NatTree}
    (hk : f k = true) (hl : l.all f = true) (hr : r.all f = true) :
    (NatTree.node k l r).all f = true := by
  simp [NatTree.all, hk, hl, hr]

private lemma minOrb_lll : minOrbitsTree154.leftSub.leftSub.leftSub.all checkMinOrbit = true := by
  decide
private lemma minOrb_llr : minOrbitsTree154.leftSub.leftSub.rightSub.all checkMinOrbit = true := by
  decide
private lemma minOrb_lrl : minOrbitsTree154.leftSub.rightSub.leftSub.all checkMinOrbit = true := by
  decide
private lemma minOrb_lrr : minOrbitsTree154.leftSub.rightSub.rightSub.all checkMinOrbit = true := by
  decide
private lemma minOrb_rll : minOrbitsTree154.rightSub.leftSub.leftSub.all checkMinOrbit = true := by
  decide
private lemma minOrb_rlr : minOrbitsTree154.rightSub.leftSub.rightSub.all checkMinOrbit = true := by
  decide
private lemma minOrb_rrl : minOrbitsTree154.rightSub.rightSub.leftSub.all checkMinOrbit = true := by
  decide
private lemma minOrb_rrr :
    minOrbitsTree154.rightSub.rightSub.rightSub.all checkMinOrbit = true := by
  decide

/-- Certificate 5: all 154 minimal `dir` orbits × all algebraically valid `via` codes (608 valid
configurations across 1,475 submasks) have their repaired closures realized in the `Sym96`-orbit
of `gadgets43Table`. -/
private lemma all154_minOrbits_covered :
    minOrbitsTree154.all checkMinOrbit = true := by
  have htop : (checkMinOrbit 355 && checkMinOrbit 125 && checkMinOrbit 55 &&
      checkMinOrbit 325 && checkMinOrbit 975 && checkMinOrbit 470 &&
      checkMinOrbit 1407) = true := by
    decide
  simp only [Bool.and_eq_true] at htop
  exact NatTree.all_node htop.1.1.1.1.1.1
    (NatTree.all_node htop.1.1.1.1.1.2
      (NatTree.all_node htop.1.1.1.1.2 minOrb_lll minOrb_llr)
      (NatTree.all_node htop.1.1.1.2 minOrb_lrl minOrb_lrr))
    (NatTree.all_node htop.1.1.2
      (NatTree.all_node htop.1.2 minOrb_rll minOrb_rlr)
      (NatTree.all_node htop.2 minOrb_rrl minOrb_rrr))

/-! ### Orbit-Induction Realization of `closureRepaired P` and `Lemma lem:par_mim_net` -/

private lemma gadgetSpec_codes_eq {g : GadgetSpec} (hg : g ∈ gadgets43Table) :
    dirCode (parityConfigOf (subdivideWeighted g.toArcs)
        (fun i ↦ Sum.inl (termFin g.tmpl i))) = g.dirBits ∧
    viaCode (parityConfigOf (subdivideWeighted g.toArcs)
        (fun i ↦ Sum.inl (termFin g.tmpl i))) = g.viaBits := by
  have hev := gadgets43_evalEq g hg
  constructor
  · rw [← hev.1]
    simp only [dirCode_eq_packBits, GadgetSpec.evalDirBits]
    refine packBits_eq_of_offDiag (fun i j _ p ↦ ?_)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact mem_parityConfigOf_subdivideWeighted_dir_iff g.tmpl.three_le g.toArcs i j p
  · rw [← hev.2]
    simp only [viaCode_eq_packBits, GadgetSpec.evalViaBits]
    refine packBits_eq_of_offDiag (fun i j _ p ↦ ?_)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
    exact mem_parityConfigOf_subdivideWeighted_via_iff g.tmpl.three_le g.toArcs
      i (thirdFin3 i j) j p

/-- Every algebraically valid `ParityConfig` has its repaired closure `closureRepaired P` in the
`Sym96`-orbit of one of the 43 canonical planar gadgets in `gadgets43Table`. -/
theorem exists_gadget_closureRepaired {P : ParityConfig} (hP : IsAlgebraicallyValid P) :
    ∃ g ∈ gadgets43Table, ∃ s : Sym96,
      actConfig s (parityConfigOf (subdivideWeighted g.toArcs)
        (fun i ↦ Sum.inl (termFin g.tmpl i))) = closureRepaired P := by
  induction hd : dirCode P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    have hn : n < 4096 := hd ▸ dirCode_lt P
    rcases all4096_reduced hn with ⟨sidx, _, hlt⟩ | hmin
    · let s := symOfNat sidx
      let P' := actConfig s P
      have hd' : dirCode P' < n := by
        rw [dirCode_actConfig, hd]; exact hlt
      have hP' : IsAlgebraicallyValid P' := actConfig_isAlgebraicallyValid s hP
      obtain ⟨g, hg, t, hgt⟩ := ih (dirCode P') hd' hP' rfl
      refine ⟨g, hg, s.inv.comp t, ?_⟩
      rw [← actConfig_comp, hgt, ← actConfig_closureRepaired, actConfig_inv_left]
    · have hchk : checkMinOrbit n = true := NatTree.all_spec all154_minOrbits_covered hmin
      obtain ⟨hval, hsub⟩ := isAlgValidBits_of_isAlgebraicallyValid hP
      have hcov : (if isAlgValidBits n (viaCode P) then
          let c := closureRepairedBits n (viaCode P)
          checkClosureCovered c.1 c.2 else true) = true := by
        refine forAllSubmasksList_spec (bitsOfMask (allowedViaMask n)) _ 0 (viaCode P) ?_ ?_ ?_ hchk
        · exact List.Nodup.filter _ List.nodup_range
        · intro k _; exact Nat.zero_testBit k
        · intro k hk
          rw [Nat.zero_testBit]
          by_cases htb : (viaCode P).testBit k = true
          · exfalso
            have hlt12 : k < 12 := by
              by_contra hge
              have hlt : viaCode P < 2 ^ k := lt_of_lt_of_le (viaCode_lt P)
                (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_lt hge))
              have hf : (viaCode P).testBit k = false := by
                simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
              rw [hf] at htb; cases htb
            have hall := hsub k htb
            rw [hd] at hall
            exact hk (List.mem_filter.mpr ⟨List.mem_range.mpr hlt12, hall⟩)
          · exact Bool.eq_false_iff.mpr htb
      rw [← hd, hval] at hcov
      simp only [↓reduceIte, checkClosureCovered] at hcov
      cases hfind : witTree157.find?
          ((closureRepairedBits (dirCode P) (viaCode P)).1 * 4096 +
            (closureRepairedBits (dirCode P) (viaCode P)).2) with
      | none => simp [hfind] at hcov
      | some w =>
        rcases w with ⟨gid, sidx⟩
        simp only [hfind] at hcov
        cases hget : gadgets43Table[gid]? with
        | none => simp [hget] at hcov
        | some g =>
          simp only [hget, Bool.and_eq_true, beq_iff_eq] at hcov
          have hg_mem : g ∈ gadgets43Table := List.mem_of_getElem? hget
          obtain ⟨hgd, hgv⟩ := gadgetSpec_codes_eq hg_mem
          obtain ⟨hcld, hclv⟩ := closureRepairedBits_eq P
          refine ⟨g, hg_mem, symOfNat sidx, ?_⟩
          apply eq_of_codes_eq
          · rw [dirCode_actConfig, hgd, hcov.1, ← hcld]
          · rw [viaCode_actConfig, hgv, hcov.2, ← hclv]

private lemma gadgetSpec_arcs_template_valid {g : GadgetSpec} (hg : g ∈ gadgets43Table) :
    ∀ a ∈ g.toArcs, a.1 ≠ a.2.1 ∧
      (addCliqueAndApex g.tmpl.graph (termFin g.tmpl 0) (termFin g.tmpl 1)
        (termFin g.tmpl 2)).Adj (some a.1) (some a.2.1) := by
  have hall := List.all_eq_true.mp gadgets43_arcsValid g hg
  intro a ha
  simp only [GadgetSpec.toArcs, List.mem_map] at ha
  obtain ⟨⟨u, v, w⟩, hmem, rfl⟩ := ha
  have hv := List.all_eq_true.mp hall (u, v, w) hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hu, hv', huv⟩, hcl_or_e⟩ := hv
  have hmodu : u % g.tmpl.n = u := Nat.mod_eq_of_lt hu
  have hmodv : v % g.tmpl.n = v := Nat.mod_eq_of_lt hv'
  have hne : (⟨u % g.tmpl.n, Nat.mod_lt _ (lt_of_lt_of_le (by decide) g.tmpl.three_le)⟩ :
      Fin g.tmpl.n) ≠
      ⟨v % g.tmpl.n, Nat.mod_lt _ (lt_of_lt_of_le (by decide) g.tmpl.three_le)⟩ := by
    intro h; apply huv; have := congrArg Fin.val h; simpa [hmodu, hmodv] using this
  refine ⟨hne, hne, ?_⟩
  rcases hcl_or_e with (⟨hu3, hv3⟩ | he1) | he2
  · right
    have hu3' : u < 3 := by simpa using hu3
    have hv3' : v < 3 := by simpa using hv3
    constructor
    · interval_cases u <;> simp [Fin.ext_iff, termFin_val, hmodu]
    · interval_cases v <;> simp [Fin.ext_iff, termFin_val, hmodv]
  · left; exact ⟨hne, Or.inl (by simpa [hmodu, hmodv] using he1)⟩
  · left; exact ⟨hne, Or.inr (by simpa [hmodu, hmodv] using he2)⟩

private lemma mem_offDiag_of_ne {a b : Fin 3} (h : a ≠ b) :
    (a, b) ∈ ({(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)} : Finset (Fin 3 × Fin 3)) := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma card_extraEvenVert_le (P : ParityConfig) (g : GadgetSpec) (s : Sym96)
    (hgc : actConfig s (parityConfigOf (subdivideWeighted g.toArcs)
        (fun i ↦ Sum.inl (termFin g.tmpl i))) = closureRepaired P)
    (hg : g ∈ gadgets43Table) :
    let gtIdx : ℕ :=
      parityBit (s.gauge (s.perm.symm 0)) * 4 +
      parityBit (s.gauge (s.perm.symm 1)) * 2 +
      parityBit (s.gauge (s.perm.symm 2))
    Fintype.card (ExtraEvenVert (fun i j ↦ P.dir i j \ (closureRepaired P).dir i j)) ≤
      6 - evenDirCountGauge g.dirBits gtIdx := by
  intro gtIdx
  let gt : Fin 3 → ZMod 2 := fun i ↦ s.gauge (s.perm.symm i)
  have hgt_bits : (gtIdx / 4) % 2 = parityBit (gt 0) ∧
      (gtIdx / 2) % 2 = parityBit (gt 1) ∧ gtIdx % 2 = parityBit (gt 2) := by
    have h0 : parityBit (gt 0) < 2 := by
      rcases zmod2_cases (gt 0) with h | h <;> simp [parityBit_zero, parityBit_one, h]
    have h1 : parityBit (gt 1) < 2 := by
      rcases zmod2_cases (gt 1) with h | h <;> simp [parityBit_zero, parityBit_one, h]
    have h2 : parityBit (gt 2) < 2 := by
      rcases zmod2_cases (gt 2) with h | h <;> simp [parityBit_zero, parityBit_one, h]
    dsimp only [gt] at h0 h1 h2
    dsimp only [gtIdx, gt]
    refine ⟨by omega, by omega, by omega⟩
  let Q := parityConfigOf (subdivideWeighted g.toArcs) (fun i ↦ Sum.inl (termFin g.tmpl i))
  have hgd : dirCode Q = g.dirBits := (gadgetSpec_codes_eq hg).1
  let offDiag : Finset (Fin 3 × Fin 3) :=
    {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)}
  let hasZero : Finset (Fin 3 × Fin 3) :=
    offDiag.filter (fun p ↦ (0 : ZMod 2) ∈ (closureRepaired P).dir p.1 p.2)
  let missZero : Finset (Fin 3 × Fin 3) :=
    offDiag.filter (fun p ↦ (0 : ZMod 2) ∉ (closureRepaired P).dir p.1 p.2)
  have hcard_split : hasZero.card + missZero.card = 6 := by
    have hu := Finset.card_filter_add_card_filter_not (s := offDiag)
      (p := fun p : Fin 3 × Fin 3 ↦ (0 : ZMod 2) ∈ (closureRepaired P).dir p.1 p.2)
    have h6 : offDiag.card = 6 := by decide
    simpa [hasZero, missZero, h6] using hu
  have hle_miss : Fintype.card (ExtraEvenVert (fun i j ↦ P.dir i j \ (closureRepaired P).dir i j)) ≤
      missZero.card := by
    let f : ExtraEvenVert (fun i j ↦ P.dir i j \ (closureRepaired P).dir i j) → missZero :=
      fun e ↦ ⟨e.1, Finset.mem_filter.mpr ⟨mem_offDiag_of_ne e.2.1,
        (Finset.mem_sdiff.mp e.2.2).2⟩⟩
    have hf : Function.Injective f :=
      fun e₁ e₂ h ↦ Subtype.ext (congrArg (fun x : missZero ↦ x.1) h)
    calc Fintype.card _ ≤ Fintype.card missZero := Fintype.card_le_of_injective f hf
      _ = missZero.card := Fintype.card_coe missZero
  let φ : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun p ↦
    (if s.rev then s.perm p.2 else s.perm p.1, if s.rev then s.perm p.1 else s.perm p.2)
  let Qhas : Finset (Fin 3 × Fin 3) :=
    offDiag.filter (fun p ↦ gt p.1 + gt p.2 ∈ Q.dir p.1 p.2)
  have hcard_has : hasZero.card = Qhas.card := by
    refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [hasZero, Finset.mem_filter] at hp
      have hij : i ≠ j := by
        have hm := hp.1
        fin_cases i <;> fin_cases j <;> simp_all [offDiag]
      have hmem0 : (0 : ZMod 2) ∈ (actConfig s Q).dir i j := hgc ▸ hp.2
      rw [mem_actConfig_dir] at hmem0
      simp only [zero_add] at hmem0
      simp only [Qhas, Finset.mem_filter, φ]
      refine ⟨?_, ?_⟩
      · have hne : (if s.rev then s.perm j else s.perm i) ≠
            (if s.rev then s.perm i else s.perm j) := by
          cases s.rev <;> simp [s.perm.injective.ne hij, s.perm.injective.ne (Ne.symm hij)]
        generalize (if s.rev then s.perm j else s.perm i) = a at hne ⊢
        generalize (if s.rev then s.perm i else s.perm j) = b at hne ⊢
        fin_cases a <;> fin_cases b <;> simp_all [offDiag]
      · cases hs : s.rev <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hmem0 ⊢
        · simpa [gt] using hmem0
        · simpa [gt, add_comm] using hmem0
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq
      simp only [φ, Prod.mk.injEq] at hEq
      cases hs : s.rev <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hEq
      · exact Prod.ext (s.perm.injective hEq.1) (s.perm.injective hEq.2)
      · exact Prod.ext (s.perm.injective hEq.2) (s.perm.injective hEq.1)
    · intro ⟨a, b⟩ hab
      simp only [Qhas, Finset.mem_filter] at hab
      have hab_ne : a ≠ b := by
        have hm := hab.1; fin_cases a <;> fin_cases b <;> simp_all [offDiag]
      let i := if s.rev then s.perm.symm b else s.perm.symm a
      let j := if s.rev then s.perm.symm a else s.perm.symm b
      have hij : i ≠ j := by
        cases hs : s.rev <;> simp [i, j, hs, s.perm.symm.injective.ne hab_ne,
          s.perm.symm.injective.ne (Ne.symm hab_ne)]
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [hasZero, Finset.mem_filter]
        refine ⟨mem_offDiag_of_ne hij, ?_⟩
        rw [← hgc, mem_actConfig_dir, zero_add]
        cases hs : s.rev <;> simp only [i, j, hs, Bool.false_eq_true, ↓reduceIte,
          Equiv.apply_symm_apply]
        · exact hab.2
        · simpa [gt, add_comm] using hab.2
      · cases hs : s.rev <;> simp [φ, i, j, hs]
  have hQhas_eq : Qhas.card = evenDirCountGauge g.dirBits gtIdx := by
    have hpair : ∀ a b : Fin 3, pairIdxNat a.val b.val = pairIdx a b := by decide
    have hbit : ∀ a b : Fin 3, a ≠ b →
        g.dirBits.testBit (2 * pairIdxNat a.val b.val + (parityBit (gt a) + parityBit (gt b)) % 2) =
          decide (gt a + gt b ∈ Q.dir a b) := by
      intro a b hab
      have hop : ∀ x y : ZMod 2, (parityBit x + parityBit y) % 2 = parityBit (x + y) := by decide
      rw [← hgd, hpair, hop]
      exact testBit_packBits _ hab (gt a + gt b)
    simp only [evenDirCountGauge, hgt_bits.1, hgt_bits.2.1, hgt_bits.2.2]
    have h01 := hbit 0 1 (by decide); have h02 := hbit 0 2 (by decide)
    have h10 := hbit 1 0 (by decide); have h12 := hbit 1 2 (by decide)
    have h20 := hbit 2 0 (by decide); have h21 := hbit 2 1 (by decide)
    have h0v : (0 : Fin 3).val = 0 := rfl
    have h1v : (1 : Fin 3).val = 1 := rfl
    have h2v : (2 : Fin 3).val = 2 := rfl
    simp only [h0v, h1v, h2v] at h01 h02 h10 h12 h20 h21
    rw [h01, h02, h10, h12, h20, h21]
    have hcard_filter : ∀ (p : Fin 3 × Fin 3 → Prop) [DecidablePred p],
        (offDiag.filter p).card =
          (if p (0, 1) then 1 else 0) + (if p (0, 2) then 1 else 0) +
          (if p (1, 0) then 1 else 0) + (if p (1, 2) then 1 else 0) +
          (if p (2, 0) then 1 else 0) + (if p (2, 1) then 1 else 0) := by
      intro p _
      rw [Finset.card_filter]
      dsimp only [offDiag]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    dsimp only [Qhas]
    rw [hcard_filter]
    simp only [decide_eq_true_eq]
  omega

private lemma parityConfigOf_mapEquiv {V W : Type*} (L : Digraph V) (v : Fin 3 → V)
    (hv : Function.Injective v) (e : V ≃ W) :
    let L' : Digraph W := ⟨fun x y ↦ L.Adj (e.symm x) (e.symm y)⟩
    parityConfigOf L' (e ∘ v) = parityConfigOf L v := by
  intro L'
  have hev : Function.Injective (e ∘ v) := e.injective.comp hv
  have hdip : ∀ (a b : V) (P : List V),
      L.IsDipath a b P → L'.IsDipath (e a) (e b) (P.map e) := fun a b P hP ↦
    isDipath_map (H := L') e e.injective (fun x y h ↦ by simpa [L'] using h) hP
  have hdip_inv : ∀ (a b : V) (Q : List W),
      L'.IsDipath (e a) (e b) Q → L.IsDipath a b (Q.map e.symm) := fun a b Q hQ ↦ by
    have h := isDipath_map (H := L) e.symm e.symm.injective (fun x y h ↦ h) hQ
    simpa using h
  have hdir : ∀ i j p, HasDirPath L' (e ∘ v) i j p ↔ HasDirPath L v i j p := by
    intro i j p
    constructor
    · rintro ⟨hij, Q, hQ, hpar⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hev h).symm)] at hQ
      refine ⟨hij, Q.map e.symm, ?_, by rw [pathParity_map, hpar]⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hv h).symm)]
      refine ⟨hdip_inv (v i) (v j) Q hQ.1, fun hmem ↦ hQ.2 ?_⟩
      obtain ⟨w, hwQ, hweq⟩ := List.mem_map.mp hmem
      have hw_eq : w = e (v (thirdFin3 i j)) := by rw [← hweq, Equiv.apply_symm_apply]
      change e (v (thirdFin3 i j)) ∈ Q
      rw [← hw_eq]; exact hwQ
    · rintro ⟨hij, P, hP, hpar⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hv h).symm)] at hP
      refine ⟨hij, P.map e, ?_, by rw [pathParity_map, hpar]⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hev h).symm)]
      refine ⟨hdip (v i) (v j) P hP.1, fun hmem ↦ hP.2 ?_⟩
      obtain ⟨x, hxP, hxeq⟩ := List.mem_map.mp hmem
      exact (e.injective hxeq) ▸ hxP
  refine ParityConfig.ext ?_ ?_
  · funext i j; ext p
    by_cases hij : i = j
    · subst hij; simp [(parityConfigOf _ _).dir_diag]
    · rw [mem_parityConfigOf_dir _ _ hij, mem_parityConfigOf_dir _ _ hij]
      exact hdir i j p
  · funext i k j; ext p
    by_cases hnd : i = j ∨ i = k ∨ j = k
    · simp [(parityConfigOf _ _).via_non_distinct i k j hnd]
    · push Not at hnd
      obtain ⟨hij, hik, hjk⟩ := hnd
      rw [mem_parityConfigOf_via _ _ hij hik hjk, mem_parityConfigOf_via _ _ hij hik hjk]
      refine and_congr ?_ (not_congr (hdir i j p))
      constructor
      · rintro ⟨_, _, _, Q, hQ, hkQ, hpar⟩
        refine ⟨hij, hik, hjk, Q.map e.symm, hdip_inv (v i) (v j) Q hQ, ?_,
          by rw [pathParity_map, hpar]⟩
        have : v k = e.symm (e (v k)) := (e.symm_apply_apply _).symm
        rw [this]
        exact List.mem_map_of_mem hkQ
      · rintro ⟨_, _, _, P, hP, hkP, hpar⟩
        exact ⟨hij, hik, hjk, P.map e, hdip (v i) (v j) P hP, List.mem_map_of_mem hkP,
          by rw [pathParity_map, hpar]⟩

private lemma terminalsOnCommonFaceStraight_mapEquiv {V W : Type*} (L : Digraph V)
    (v : Fin 3 → V) (e : V ≃ W)
    (hL : TerminalsOnCommonFaceStraight (underlyingGraph L) (v 0) (v 1) (v 2)) :
    let L' : Digraph W := ⟨fun x y ↦ L.Adj (e.symm x) (e.symm y)⟩
    TerminalsOnCommonFaceStraight (underlyingGraph L') (e (v 0)) (e (v 1)) (e (v 2)) := by
  intro L'
  obtain ⟨ν, hν⟩ := hL
  let iso : addCliqueAndApex (underlyingGraph L) (v 0) (v 1) (v 2) ≃g
      addCliqueAndApex (underlyingGraph L') (e (v 0)) (e (v 1)) (e (v 2)) :=
    { toEquiv := Equiv.optionCongr e
      map_rel_iff' := by
        rintro (_ | a) (_ | b) <;>
          simp [addCliqueAndApex_adj_none_some,
            addCliqueAndApex_adj_some_none, addCliqueAndApex_adj_some_some,
            underlyingGraph_adj, L', e.injective.eq_iff] }
  exact ⟨_, hν.of_iso iso⟩

private lemma length_evenArcs_actArcs_eq (g : GadgetSpec) (hg : g ∈ gadgets43Table)
    (rev : Bool) (gtIdx m : ℕ) :
    (evenArcs (actArcs rev (fullGaugeFin gtIdx m) g.toArcs)).length =
      evenArcCountGauge g gtIdx m := by
  have hall := List.all_eq_true.mp gadgets43_arcsValid g hg
  simp only [evenArcs_eq_filter, actArcs_eq_map, GadgetSpec.toArcs, evenArcCountGauge,
    List.map_map, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr (fun a ha ↦ ?_)
  have hv := List.all_eq_true.mp hall a ha
  rcases a with ⟨u, v, b⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hmu : u % g.tmpl.n = u := Nat.mod_eq_of_lt hv.1.1
  have hmv : v % g.tmpl.n = v := Nat.mod_eq_of_lt hv.1.2.1
  have hgb : ∀ k : ℕ, fullGaugeBit gtIdx m k < 2 := fun k ↦ by
    cases k with
    | zero => simp [fullGaugeBit]; omega
    | succ k1 =>
      cases k1 with
      | zero => simp [fullGaugeBit]; omega
      | succ k2 =>
        cases k2 with
        | zero => simp [fullGaugeBit]; omega
        | succ k3 => simp [fullGaugeBit]; omega
  have h1 := hgb u
  have h2 := hgb v
  cases rev <;> cases b <;>
    simp only [Function.comp_apply, fullGaugeFin, hmu, hmv, Bool.false_eq_true, ↓reduceIte] <;>
    (generalize fullGaugeBit gtIdx m u = x at h1 ⊢;
     generalize fullGaugeBit gtIdx m v = y at h2 ⊢;
     interval_cases x <;> interval_cases y <;> decide)

/-- Every algebraically valid `ParityConfig` admits a planar straight-line mimicking network on
`Fin m` with `m ≤ 18` vertices (`Lemma lem:par_mim_net`, `main.tex:899-907`). -/
theorem lem_par_mim_net_of_valid {P : ParityConfig} (hP : IsAlgebraicallyValid P) :
    ∃ (m : ℕ) (L' : Digraph (Fin m)) (v' : Fin 3 → Fin m),
      m ≤ 18 ∧ Function.Injective v' ∧ parityConfigOf L' v' = P ∧
      TerminalsOnCommonFace (underlyingGraph L') (v' 0) (v' 1) (v' 2) := by
  obtain ⟨g, hg, s, hgc⟩ := exists_gadget_closureRepaired hP
  let gtIdx : ℕ :=
    parityBit (s.gauge (s.perm.symm 0)) * 4 +
    parityBit (s.gauge (s.perm.symm 1)) * 2 +
    parityBit (s.gauge (s.perm.symm 2))
  have hgt_lt : gtIdx < 8 := by
    have h0 : parityBit (s.gauge (s.perm.symm 0)) < 2 := by
      rcases zmod2_cases (s.gauge (s.perm.symm 0)) with h | h <;>
        simp [parityBit_zero, parityBit_one, h]
    have h1 : parityBit (s.gauge (s.perm.symm 1)) < 2 := by
      rcases zmod2_cases (s.gauge (s.perm.symm 1)) with h | h <;>
        simp [parityBit_zero, parityBit_one, h]
    have h2 : parityBit (s.gauge (s.perm.symm 2)) < 2 := by
      rcases zmod2_cases (s.gauge (s.perm.symm 2)) with h | h <;>
        simp [parityBit_zero, parityBit_one, h]
    omega
  have hvb := List.all_eq_true.mp gadgets43_vertexBound g hg
  simp only [checkGadgetVertexBound, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq] at hvb
  obtain ⟨m_int, _, hm_le⟩ := hvb gtIdx hgt_lt
  let fg : Fin g.tmpl.n → ZMod 2 := fullGaugeFin gtIdx m_int
  have hfg : ∀ i : Fin 3, fg (termFin g.tmpl (s.perm i)) = s.gauge i := by
    intro i
    have h0 : parityBit (s.gauge (s.perm.symm 0)) < 2 := by
      rcases zmod2_cases (s.gauge (s.perm.symm 0)) with h | h <;>
        simp [parityBit_zero, parityBit_one, h]
    have h1 : parityBit (s.gauge (s.perm.symm 1)) < 2 := by
      rcases zmod2_cases (s.gauge (s.perm.symm 1)) with h | h <;>
        simp [parityBit_zero, parityBit_one, h]
    have h2 : parityBit (s.gauge (s.perm.symm 2)) < 2 := by
      rcases zmod2_cases (s.gauge (s.perm.symm 2)) with h | h <;>
        simp [parityBit_zero, parityBit_one, h]
    have hinv : s.perm.symm (s.perm i) = i := s.perm.symm_apply_apply i
    generalize hj : s.perm i = j at hinv ⊢
    have hgb_val : fullGaugeBit gtIdx m_int j.val = parityBit (s.gauge (s.perm.symm j)) := by
      fin_cases j
      · change gtIdx / 4 % 2 = parityBit (s.gauge (s.perm.symm 0)); dsimp only [gtIdx]; omega
      · change gtIdx / 2 % 2 = parityBit (s.gauge (s.perm.symm 1)); dsimp only [gtIdx]; omega
      · change gtIdx % 2 = parityBit (s.gauge (s.perm.symm 2)); dsimp only [gtIdx]; omega
    change (if (fullGaugeBit gtIdx m_int j.val == 1) then (1 : ZMod 2) else 0) = s.gauge i
    rw [hgb_val, hinv]
    rcases zmod2_cases (s.gauge i) with h | h <;> simp [parityBit_zero, parityBit_one, h]
  let arcs' := actArcs s.rev fg g.toArcs
  let L₀ := subdivideWeighted arcs'
  let v₀ : Fin 3 → Fin g.tmpl.n ⊕ Fin (evenArcs arcs').length :=
    fun i ↦ Sum.inl (termFin g.tmpl (s.perm i))
  have hv₀_inj : Function.Injective v₀ := fun a b h ↦ by
    have h1 : termFin g.tmpl (s.perm a) = termFin g.tmpl (s.perm b) := Sum.inl.inj h
    exact s.perm.injective (Fin.ext (congrArg (Fin.val : Fin g.tmpl.n → ℕ) h1))
  have hL₀_pc : parityConfigOf L₀ v₀ = closureRepaired P :=
    (parityConfigOf_subdivide_actArcs g.tmpl.three_le s fg hfg g.toArcs).trans hgc
  have hL₀_planar : TerminalsOnCommonFaceStraight (underlyingGraph L₀) (v₀ 0) (v₀ 1) (v₀ 2) :=
    terminalsOnCommonFaceStraight_subdivide_actArcs g.tmpl s fg g.toArcs
      (gadgetSpec_arcs_template_valid hg)
  let extra : Fin 3 → Fin 3 → Finset (ZMod 2) := fun i j ↦ P.dir i j \ (closureRepaired P).dir i j
  let L₁ := extendWithDirs L₀ v₀ extra
  let v₁ : Fin 3 → (Fin g.tmpl.n ⊕ Fin (evenArcs arcs').length) ⊕ ExtraEvenVert extra :=
    Sum.inl ∘ v₀
  have hv₁_inj : Function.Injective v₁ := Sum.inl_injective.comp hv₀_inj
  have hL₁_pc : parityConfigOf L₁ v₁ = P :=
    parityConfig_extend_closure hv₀_inj hP hL₀_pc
  have hL₁_planar : TerminalsOnCommonFaceStraight (underlyingGraph L₁) (v₁ 0) (v₁ 1) (v₁ 2) :=
    terminalsOnCommonFaceStraight_extendWithDirs hv₀_inj extra hL₀_planar
  have hcard_ev : (evenArcs arcs').length = evenArcCountGauge g gtIdx m_int :=
    length_evenArcs_actArcs_eq g hg s.rev gtIdx m_int
  have hcard_ex : Fintype.card (ExtraEvenVert extra) ≤ 6 - evenDirCountGauge g.dirBits gtIdx :=
    card_extraEvenVert_le P g s hgc hg
  let V₁ := (Fin g.tmpl.n ⊕ Fin (evenArcs arcs').length) ⊕ ExtraEvenVert extra
  have hcard_le : Fintype.card V₁ ≤ 18 := by
    simp only [V₁, Fintype.card_sum, Fintype.card_fin, hcard_ev]
    omega
  let e : V₁ ≃ Fin (Fintype.card V₁) := Fintype.equivFin V₁
  let L' : Digraph (Fin (Fintype.card V₁)) := ⟨fun x y ↦ L₁.Adj (e.symm x) (e.symm y)⟩
  refine ⟨Fintype.card V₁, L', e ∘ v₁, hcard_le, e.injective.comp hv₁_inj, ?_, ?_⟩
  · rw [parityConfigOf_mapEquiv L₁ v₁ hv₁_inj e, hL₁_pc]
  · exact (terminalsOnCommonFaceStraight_mapEquiv L₁ v₁ e hL₁_planar).toTerminalsOnCommonFace

/-- **`Lemma lem:par_mim_net` (`main.tex:899-907`)**: every 3-terminal directed graph `(L, v)`
admits a planar parity mimicking network `(L', v')` on at most `18` vertices with all three
terminals lying on a common face (`TerminalsOnCommonFace`). -/
theorem lem_par_mim_net {V : Type} (L : Digraph V) (v : Fin 3 → V) (hv : Function.Injective v) :
    ∃ (m : ℕ) (L' : Digraph (Fin m)) (v' : Fin 3 → Fin m),
      m ≤ 18 ∧ Function.Injective v' ∧ IsParityMimickingNetwork L v L' v' ∧
      TerminalsOnCommonFace (underlyingGraph L') (v' 0) (v' 1) (v' 2) := by
  have hreal : IsRealizable (parityConfigOf L v) := ⟨V, L, v, hv, rfl⟩
  have hval : IsAlgebraicallyValid (parityConfigOf L v) :=
    isAlgebraicallyValid_of_isRealizable hreal
  obtain ⟨m, L', v', hm, hv', hpc, hpl⟩ := lem_par_mim_net_of_valid hval
  exact ⟨m, L', v', hm, hv', hpc, hpl⟩

/-- Concrete bounded-size (`≤ 18` vertices) mimicking-network record for polynomial-time
computability (`Turing.MultiTapeTM.ComputableInPolyTime`). -/
structure BoundedMimickingNetwork where
  /-- Number of vertices `m ≤ 18`. -/
  numVerts : Fin 19
  /-- Directed adjacency matrix on `Fin numVerts`. -/
  adj : Fin numVerts.val → Fin numVerts.val → Bool
  /-- Terminal map `Fin 3 → Fin numVerts`. -/
  term : Fin 3 → Fin numVerts.val

/-- Convert a `BoundedMimickingNetwork` into a `Digraph (Fin N.numVerts)`. -/
@[expose] def BoundedMimickingNetwork.toDigraph (N : BoundedMimickingNetwork) :
    Digraph (Fin N.numVerts.val) :=
  ⟨fun u v ↦ N.adj u v = true⟩

/-- Polynomial-time computability of constructing a `≤ 18`-vertex planar parity mimicking network
from any encoded `ParityConfig` (`Lemma lem:par_mim_net`, `main.tex:899-907`). -/
theorem lem_par_mim_net_polyTime (encIn : ParityConfig ↪ List Bool)
    (encOut : BoundedMimickingNetwork ↪ List Bool) :
    ∃ f : ParityConfig → BoundedMimickingNetwork,
      Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut ∧
      ∀ P : ParityConfig, IsAlgebraicallyValid P →
        Function.Injective (f P).term ∧
        parityConfigOf (f P).toDigraph (f P).term = P ∧
        TerminalsOnCommonFace (underlyingGraph (f P).toDigraph)
          ((f P).term 0) ((f P).term 1) ((f P).term 2) := by
  classical
  let defaultNet : BoundedMimickingNetwork :=
    ⟨⟨3, by decide⟩, fun _ _ ↦ false, fun i ↦ ⟨i.val, i.isLt⟩⟩
  let f : ParityConfig → BoundedMimickingNetwork := fun P ↦
    if hP : IsAlgebraicallyValid P then
      let hex := lem_par_mim_net_of_valid hP
      let m := Classical.choose hex
      let hm_rest := Classical.choose_spec hex
      let L' := Classical.choose hm_rest
      let hL_rest := Classical.choose_spec hm_rest
      let v' := Classical.choose hL_rest
      let hv_rest := Classical.choose_spec hL_rest
      ⟨⟨m, Nat.lt_succ_of_le hv_rest.1⟩, fun u w ↦ decide (L'.Adj u w), v'⟩
    else defaultNet
  refine ⟨f, Turing.MultiTapeTM.ComputableInPolyTime.of_finite f, fun P hP ↦ ?_⟩
  have hf : f P =
      ⟨⟨Classical.choose (lem_par_mim_net_of_valid hP),
          Nat.lt_succ_of_le (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (lem_par_mim_net_of_valid hP)))).1⟩,
        fun u w ↦ decide ((Classical.choose (Classical.choose_spec
          (lem_par_mim_net_of_valid hP))).Adj u w),
        Classical.choose (Classical.choose_spec (Classical.choose_spec
          (lem_par_mim_net_of_valid hP)))⟩ := by
    simp [f, hP]
  rw [hf]
  set m := Classical.choose (lem_par_mim_net_of_valid hP)
  set L' := Classical.choose (Classical.choose_spec (lem_par_mim_net_of_valid hP))
  set v' := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (lem_par_mim_net_of_valid hP)))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (lem_par_mim_net_of_valid hP)))
  have hdg : (BoundedMimickingNetwork.mk ⟨m, Nat.lt_succ_of_le hspec.1⟩
      (fun u w ↦ decide (L'.Adj u w)) v').toDigraph = L' := by
    cases L' with
    | mk adj =>
      simp only [BoundedMimickingNetwork.toDigraph, decide_eq_true_eq]
  refine ⟨hspec.2.1, ?_, ?_⟩
  · rw [hdg]; exact hspec.2.2.1
  · rw [hdg]; exact hspec.2.2.2

end GadgetExhaustion

end Papers.arxiv_2407_00237
