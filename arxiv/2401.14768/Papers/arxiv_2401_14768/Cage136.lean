module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Mirabel
   Mendoza-Cadena, "On Mixed Cages of Girth 6", arXiv:2401.14768,
   https://arxiv.org/abs/2401.14768v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14768.Defs
public import Papers.arxiv_2401_14768.AHMBound
public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.FieldTheory.Finite.Four

/-!
# The `[1, 3; 6]`-Mixed Cage Derived from `G_{(2, 4)}` (`arXiv:2401.14768v3`, Section 5, Theorem 9)

This module formalizes Section 5, Theorem 9 (`arxiv-OnMixedCages.tex:450-606`) of Gabriela
Araujo-Pardo and Mirabel Mendoza-Cadena, *On Mixed Cages of Girth 6* (`arXiv:2401.14768v3`),
proving that the `[1, 3; 6]`-mixed cage of order `30` can be derived from the projective plane
incidence graph $G_{(2, 4)}$ over any finite field `K` of order `4` (in particular Mathlib's
canonical `GaloisField 2 2`) with a primitive element `α` satisfying `α ^ 2 + α + 1 = 0`.

Concretely, we formalize:
- the `12` erased vertices `erasedVertices α`, surviving vertex subtype `Cage136Vertex α`, `13`
  oriented edges `orientedEdges α`, `2` removed edges `removedEdges α`, `17` added arcs
  `addedArcs α`, and added undirected edge `addedEdge α`, matching Steps 1–9 of
  `arxiv-OnMixedCages.tex:457-473`;
- the resulting `30`-vertex mixed graph `cage136 hcard α hα : MixedGraph (Cage136Vertex α)`;
- proofs that `cage136 hcard α hα` is `[1, 3]`-mixed regular (`MixedGraph.IsMixedRegular`), has
  extended mixed girth `6` (`MixedGraph.IsMixedRegularOfGirth`), satisfies
  `MixedGraph.mixedCageOrder 1 3 6 = 30` (combining with `ahm_lower_bound`), and is therefore a
  `[1, 3; 6]`-mixed cage (`MixedGraph.IsMixedCage`), together with its explicit instantiation on
  `GaloisField 2 2` (`theorem_cage136_derived_from_galoisField_2_2`).

Computational regularity and girth verification is carried out on an internal private `4`-element
field model and transported to arbitrary `K` via `gf4RingEquivOfAlpha` and `MixedGraph.Iso`.
All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_14768

open Finset Function SimpleGraph TauCeti

/-! ### 1. Internal Computational `4`-Element Field Model and `Fin 42` / `Fin 30` Verification -/

private def GF4 : Type := Fin 4

private def gf4EquivFin4 : GF4 ≃ Fin 4 := Equiv.refl (Fin 4)

private instance instDecidableEqGF4 : DecidableEq GF4 :=
  inferInstanceAs (DecidableEq (Fin 4))

private instance instFintypeGF4 : Fintype GF4 :=
  inferInstanceAs (Fintype (Fin 4))

private lemma card_gf4 : Fintype.card GF4 = 4 := by
  rw [Fintype.card_congr gf4EquivFin4, Fintype.card_fin]

private def gf4Zero : GF4 := (0 : Fin 4)
private def gf4One : GF4 := (1 : Fin 4)
private def gf4Alpha : GF4 := (2 : Fin 4)
private def gf4AlphaSq : GF4 := (3 : Fin 4)

private instance instFieldGF4 : Field GF4 :=
  let add : Fin 4 → Fin 4 → Fin 4
    | ⟨0, _⟩, y => y
    | x, ⟨0, _⟩ => x
    | ⟨1, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨2, _⟩ => 3
    | ⟨1, _⟩, ⟨3, _⟩ => 2
    | ⟨2, _⟩, ⟨1, _⟩ => 3
    | ⟨2, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨3, _⟩ => 1
    | ⟨3, _⟩, ⟨1, _⟩ => 2
    | ⟨3, _⟩, ⟨2, _⟩ => 1
    | ⟨3, _⟩, ⟨3, _⟩ => 0
    | ⟨_ + 4, h⟩, _ => absurd h (by omega)
    | _, ⟨_ + 4, h⟩ => absurd h (by omega)
  let mul : Fin 4 → Fin 4 → Fin 4
    | ⟨0, _⟩, _ => 0
    | _, ⟨0, _⟩ => 0
    | ⟨1, _⟩, y => y
    | x, ⟨1, _⟩ => x
    | ⟨2, _⟩, ⟨2, _⟩ => 3
    | ⟨2, _⟩, ⟨3, _⟩ => 1
    | ⟨3, _⟩, ⟨2, _⟩ => 1
    | ⟨3, _⟩, ⟨3, _⟩ => 2
    | ⟨_ + 4, h⟩, _ => absurd h (by omega)
    | _, ⟨_ + 4, h⟩ => absurd h (by omega)
  let inv : Fin 4 → Fin 4
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 2
    | ⟨_ + 4, h⟩ => absurd h (by omega)
  let _ : Zero GF4 := ⟨gf4Zero⟩
  let _ : One GF4 := ⟨gf4One⟩
  let _ : Add GF4 := ⟨add⟩
  let _ : Mul GF4 := ⟨mul⟩
  let _ : Neg GF4 := ⟨id⟩
  { add := add
    zero := gf4Zero
    neg := id
    sub := add
    mul := mul
    one := gf4One
    inv := inv
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec
    add_assoc := by decide
    zero_add := by decide
    add_zero := by decide
    add_comm := by decide
    neg_add_cancel := by decide
    sub_eq_add_neg := by decide
    mul_assoc := by decide
    one_mul := by decide
    mul_one := by decide
    mul_comm := by decide
    zero_mul := by decide
    mul_zero := by decide
    left_distrib := by decide
    right_distrib := by decide
    exists_pair_ne := ⟨gf4Zero, gf4One, by decide⟩
    mul_inv_cancel := fun a ha ↦ by
      fin_cases a
      · exact (ha rfl).elim
      · rfl
      · rfl
      · rfl
    inv_zero := rfl
    nnqsmul := _
    qsmul := _ }

private def erasedVerticesGF4 : Finset (ProjPlaneVertex GF4) :=
  { .ln gf4Zero gf4Zero, .ln gf4Zero gf4One, .ln gf4One gf4Zero, .ln gf4One gf4One,
    .ln gf4Alpha gf4Alpha, .ln gf4Alpha gf4AlphaSq,
    .pt gf4One gf4Zero, .pt gf4One gf4One, .pt gf4Alpha gf4Zero, .pt gf4Alpha gf4One,
    .pt gf4AlphaSq gf4Alpha, .pt gf4AlphaSq gf4AlphaSq }

private abbrev Cage136GF4Vertex := {v : ProjPlaneVertex GF4 // v ∉ erasedVerticesGF4}

private def orientedEdgesGF4 : Finset (ProjPlaneVertex GF4 × ProjPlaneVertex GF4) :=
  { (.ln gf4AlphaSq gf4Alpha, .pClass gf4AlphaSq),
    (.pClass gf4AlphaSq, .lInf),
    (.lInf, .pInf),
    (.pInf, .lClass gf4Zero),
    (.lClass gf4Zero, .pt gf4Zero gf4AlphaSq),
    (.ln gf4Alpha gf4Zero, .pt gf4One gf4Alpha),
    (.ln gf4Alpha gf4One, .pt gf4One gf4AlphaSq),
    (.pt gf4One gf4Alpha, .ln gf4Zero gf4Alpha),
    (.pt gf4One gf4AlphaSq, .ln gf4One gf4Alpha),
    (.pt gf4Alpha gf4Alpha, .ln gf4Alpha gf4One),
    (.pt gf4AlphaSq gf4One, .ln gf4Alpha gf4Zero),
    (.pt gf4Zero gf4Alpha, .ln gf4AlphaSq gf4Alpha),
    (.pt gf4Zero gf4AlphaSq, .ln gf4AlphaSq gf4AlphaSq) }

private def removedEdgesGF4 : Finset (ProjPlaneVertex GF4 × ProjPlaneVertex GF4) :=
  { (.pt gf4AlphaSq gf4Zero, .ln gf4One gf4AlphaSq),
    (.pt gf4Alpha gf4AlphaSq, .ln gf4Zero gf4AlphaSq) }

private def addedArcsGF4 : Finset (ProjPlaneVertex GF4 × ProjPlaneVertex GF4) :=
  { (.pClass gf4Zero, .lClass gf4AlphaSq),
    (.pClass gf4One, .lClass gf4Alpha),
    (.pClass gf4Alpha, .lClass gf4One),
    (.lClass gf4One, .pt gf4Zero gf4Alpha),
    (.lClass gf4Alpha, .pt gf4Zero gf4One),
    (.lClass gf4AlphaSq, .pt gf4Zero gf4Zero),
    (.ln gf4AlphaSq gf4Zero, .pClass gf4One),
    (.ln gf4AlphaSq gf4One, .pClass gf4Zero),
    (.ln gf4AlphaSq gf4AlphaSq, .pClass gf4Alpha),
    (.ln gf4Zero gf4Alpha, .pt gf4AlphaSq gf4Zero),
    (.ln gf4Zero gf4AlphaSq, .pt gf4AlphaSq gf4One),
    (.ln gf4One gf4Alpha, .pt gf4Alpha gf4AlphaSq),
    (.ln gf4One gf4AlphaSq, .pt gf4Alpha gf4Alpha),
    (.pt gf4Zero gf4One, .ln gf4Zero gf4AlphaSq),
    (.pt gf4Zero gf4Zero, .ln gf4One gf4AlphaSq),
    (.pt gf4AlphaSq gf4Zero, .ln gf4AlphaSq gf4Zero),
    (.pt gf4Alpha gf4AlphaSq, .ln gf4AlphaSq gf4One) }

private def addedEdgeGF4 : ProjPlaneVertex GF4 × ProjPlaneVertex GF4 :=
  (.ln gf4AlphaSq gf4Alpha, .pt gf4Zero gf4AlphaSq)

private def pvToFin42 : ProjPlaneVertex GF4 → Fin 42
  | .pInf => 0
  | .lInf => 1
  | .pClass ⟨0, _⟩ => 2
  | .pClass ⟨1, _⟩ => 3
  | .pClass ⟨2, _⟩ => 4
  | .pClass ⟨3, _⟩ => 5
  | .pClass ⟨_ + 4, h⟩ => absurd h (by omega)
  | .lClass ⟨0, _⟩ => 6
  | .lClass ⟨1, _⟩ => 7
  | .lClass ⟨2, _⟩ => 8
  | .lClass ⟨3, _⟩ => 9
  | .lClass ⟨_ + 4, h⟩ => absurd h (by omega)
  | .pt ⟨0, _⟩ ⟨0, _⟩ => 10
  | .pt ⟨0, _⟩ ⟨1, _⟩ => 11
  | .pt ⟨0, _⟩ ⟨2, _⟩ => 12
  | .pt ⟨0, _⟩ ⟨3, _⟩ => 13
  | .pt ⟨1, _⟩ ⟨2, _⟩ => 14
  | .pt ⟨1, _⟩ ⟨3, _⟩ => 15
  | .pt ⟨2, _⟩ ⟨2, _⟩ => 16
  | .pt ⟨2, _⟩ ⟨3, _⟩ => 17
  | .pt ⟨3, _⟩ ⟨0, _⟩ => 18
  | .pt ⟨3, _⟩ ⟨1, _⟩ => 19
  | .ln ⟨0, _⟩ ⟨2, _⟩ => 20
  | .ln ⟨0, _⟩ ⟨3, _⟩ => 21
  | .ln ⟨1, _⟩ ⟨2, _⟩ => 22
  | .ln ⟨1, _⟩ ⟨3, _⟩ => 23
  | .ln ⟨2, _⟩ ⟨0, _⟩ => 24
  | .ln ⟨2, _⟩ ⟨1, _⟩ => 25
  | .ln ⟨3, _⟩ ⟨0, _⟩ => 26
  | .ln ⟨3, _⟩ ⟨1, _⟩ => 27
  | .ln ⟨3, _⟩ ⟨2, _⟩ => 28
  | .ln ⟨3, _⟩ ⟨3, _⟩ => 29
  | .ln ⟨0, _⟩ ⟨0, _⟩ => 30
  | .ln ⟨0, _⟩ ⟨1, _⟩ => 31
  | .ln ⟨1, _⟩ ⟨0, _⟩ => 32
  | .ln ⟨1, _⟩ ⟨1, _⟩ => 33
  | .ln ⟨2, _⟩ ⟨2, _⟩ => 34
  | .ln ⟨2, _⟩ ⟨3, _⟩ => 35
  | .pt ⟨1, _⟩ ⟨0, _⟩ => 36
  | .pt ⟨1, _⟩ ⟨1, _⟩ => 37
  | .pt ⟨2, _⟩ ⟨0, _⟩ => 38
  | .pt ⟨2, _⟩ ⟨1, _⟩ => 39
  | .pt ⟨3, _⟩ ⟨2, _⟩ => 40
  | .pt ⟨3, _⟩ ⟨3, _⟩ => 41
  | .pt ⟨_ + 4, h⟩ _ | .pt _ ⟨_ + 4, h⟩ => absurd h (by omega)
  | .ln ⟨_ + 4, h⟩ _ | .ln _ ⟨_ + 4, h⟩ => absurd h (by omega)

private def fin42ToPV : Fin 42 → ProjPlaneVertex GF4
  | ⟨0, _⟩ => .pInf
  | ⟨1, _⟩ => .lInf
  | ⟨2, _⟩ => .pClass gf4Zero
  | ⟨3, _⟩ => .pClass gf4One
  | ⟨4, _⟩ => .pClass gf4Alpha
  | ⟨5, _⟩ => .pClass gf4AlphaSq
  | ⟨6, _⟩ => .lClass gf4Zero
  | ⟨7, _⟩ => .lClass gf4One
  | ⟨8, _⟩ => .lClass gf4Alpha
  | ⟨9, _⟩ => .lClass gf4AlphaSq
  | ⟨10, _⟩ => .pt gf4Zero gf4Zero
  | ⟨11, _⟩ => .pt gf4Zero gf4One
  | ⟨12, _⟩ => .pt gf4Zero gf4Alpha
  | ⟨13, _⟩ => .pt gf4Zero gf4AlphaSq
  | ⟨14, _⟩ => .pt gf4One gf4Alpha
  | ⟨15, _⟩ => .pt gf4One gf4AlphaSq
  | ⟨16, _⟩ => .pt gf4Alpha gf4Alpha
  | ⟨17, _⟩ => .pt gf4Alpha gf4AlphaSq
  | ⟨18, _⟩ => .pt gf4AlphaSq gf4Zero
  | ⟨19, _⟩ => .pt gf4AlphaSq gf4One
  | ⟨20, _⟩ => .ln gf4Zero gf4Alpha
  | ⟨21, _⟩ => .ln gf4Zero gf4AlphaSq
  | ⟨22, _⟩ => .ln gf4One gf4Alpha
  | ⟨23, _⟩ => .ln gf4One gf4AlphaSq
  | ⟨24, _⟩ => .ln gf4Alpha gf4Zero
  | ⟨25, _⟩ => .ln gf4Alpha gf4One
  | ⟨26, _⟩ => .ln gf4AlphaSq gf4Zero
  | ⟨27, _⟩ => .ln gf4AlphaSq gf4One
  | ⟨28, _⟩ => .ln gf4AlphaSq gf4Alpha
  | ⟨29, _⟩ => .ln gf4AlphaSq gf4AlphaSq
  | ⟨30, _⟩ => .ln gf4Zero gf4Zero
  | ⟨31, _⟩ => .ln gf4Zero gf4One
  | ⟨32, _⟩ => .ln gf4One gf4Zero
  | ⟨33, _⟩ => .ln gf4One gf4One
  | ⟨34, _⟩ => .ln gf4Alpha gf4Alpha
  | ⟨35, _⟩ => .ln gf4Alpha gf4AlphaSq
  | ⟨36, _⟩ => .pt gf4One gf4Zero
  | ⟨37, _⟩ => .pt gf4One gf4One
  | ⟨38, _⟩ => .pt gf4Alpha gf4Zero
  | ⟨39, _⟩ => .pt gf4Alpha gf4One
  | ⟨40, _⟩ => .pt gf4AlphaSq gf4Alpha
  | ⟨41, _⟩ => .pt gf4AlphaSq gf4AlphaSq
  | ⟨n + 42, h⟩ => absurd h (by omega)

private lemma fin42ToPV_pvToFin42 (v : ProjPlaneVertex GF4) : fin42ToPV (pvToFin42 v) = v := by
  cases v with
  | pInf | lInf => rfl
  | pClass i | lClass i => fin_cases i <;> rfl
  | pt x y | ln x y => fin_cases x <;> fin_cases y <;> rfl

private lemma pvToFin42_fin42ToPV : ∀ i : Fin 42, pvToFin42 (fin42ToPV i) = i := by
  decide

private lemma pvToFin42_injective : Function.Injective pvToFin42 :=
  Function.LeftInverse.injective fin42ToPV_pvToFin42

private lemma pvToFin42_eq_iff {u v : ProjPlaneVertex GF4} :
    u = v ↔ pvToFin42 u = pvToFin42 v :=
  pvToFin42_injective.eq_iff.symm

private def projAdjPV (u v : ProjPlaneVertex GF4) : Bool :=
  match u, v with
  | .pInf, .lInf | .lInf, .pInf => true
  | .lInf, .pClass _ | .pClass _, .lInf => true
  | .pInf, .lClass _ | .lClass _, .pInf => true
  | .lClass i, .pt x _ | .pt x _, .lClass i => decide (x = i)
  | .pClass i, .ln m _ | .ln m _, .pClass i => decide (m = i)
  | .pt x y, .ln m b | .ln m b, .pt x y => decide (y = m * x + b)
  | _, _ => false

private lemma projPlaneGraph_adj_iff_bool (u v : ProjPlaneVertex GF4) :
    (projPlaneGraph GF4).Adj u v ↔ projAdjPV u v = true := by
  rw [projPlaneGraph_adj_iff]
  cases u <;> cases v <;> simp [projAdjPV]

private def projAdj42 (i j : Fin 42) : Bool :=
  projAdjPV (fin42ToPV i) (fin42ToPV j)

private lemma projPlaneGraph_adj_iff_42 (u v : ProjPlaneVertex GF4) :
    (projPlaneGraph GF4).Adj u v ↔ projAdj42 (pvToFin42 u) (pvToFin42 v) = true := by
  rw [projPlaneGraph_adj_iff_bool, projAdj42, fin42ToPV_pvToFin42, fin42ToPV_pvToFin42]

private def orientedEdges42 : List (Fin 42 × Fin 42) :=
  [(28, 5), (5, 1), (1, 0), (0, 6), (6, 13), (24, 14), (25, 15),
   (14, 20), (15, 22), (16, 25), (19, 24), (12, 28), (13, 29)]

private def removedEdges42 : List (Fin 42 × Fin 42) :=
  [(18, 23), (17, 21)]

private def addedArcs42 : List (Fin 42 × Fin 42) :=
  [(2, 9), (3, 8), (4, 7), (7, 12), (8, 11), (9, 10), (26, 3), (27, 2), (29, 4),
   (20, 18), (21, 19), (22, 17), (23, 16), (11, 21), (10, 23), (18, 26), (17, 27)]

private lemma mem_erasedVerticesGF4_iff_42 (v : ProjPlaneVertex GF4) :
    v ∈ erasedVerticesGF4 ↔ 30 ≤ (pvToFin42 v).val := by
  have h1 : v ∈ erasedVerticesGF4 ↔
      pvToFin42 v ∈ ([30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] : List (Fin 42)) := by
    simp only [erasedVerticesGF4, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false, pvToFin42_eq_iff]
    rfl
  rw [h1]
  have h2 : ∀ i : Fin 42,
      (i ∈ ([30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] : List (Fin 42))) ↔ 30 ≤ i.val := by
    decide
  exact h2 (pvToFin42 v)

private lemma mem_orientedEdgesGF4_iff_42 (u v : ProjPlaneVertex GF4) :
    (u, v) ∈ orientedEdgesGF4 ↔ (pvToFin42 u, pvToFin42 v) ∈ orientedEdges42 := by
  simp only [orientedEdgesGF4, orientedEdges42, Finset.mem_insert, Finset.mem_singleton,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, pvToFin42_eq_iff]
  rfl

private lemma mem_removedEdgesGF4_iff_42 (u v : ProjPlaneVertex GF4) :
    (u, v) ∈ removedEdgesGF4 ↔ (pvToFin42 u, pvToFin42 v) ∈ removedEdges42 := by
  simp only [removedEdgesGF4, removedEdges42, Finset.mem_insert, Finset.mem_singleton,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, pvToFin42_eq_iff]
  rfl

private lemma mem_addedArcsGF4_iff_42 (u v : ProjPlaneVertex GF4) :
    (u, v) ∈ addedArcsGF4 ↔ (pvToFin42 u, pvToFin42 v) ∈ addedArcs42 := by
  simp only [addedArcsGF4, addedArcs42, Finset.mem_insert, Finset.mem_singleton,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, pvToFin42_eq_iff]
  rfl

private lemma orientedEdgesGF4_subset_projPlaneGraph :
    ∀ p ∈ orientedEdgesGF4,
      p.1 ∉ erasedVerticesGF4 ∧ p.2 ∉ erasedVerticesGF4 ∧ (projPlaneGraph GF4).Adj p.1 p.2 := by
  rintro ⟨u, v⟩ hp
  rw [mem_orientedEdgesGF4_iff_42] at hp
  rw [mem_erasedVerticesGF4_iff_42, mem_erasedVerticesGF4_iff_42, projPlaneGraph_adj_iff_42]
  have hcheck :
      orientedEdges42.all (fun q ↦
        decide (¬ 30 ≤ q.1.val ∧ ¬ 30 ≤ q.2.val ∧ projAdj42 q.1 q.2 = true)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hcheck _ hp)

private lemma removedEdgesGF4_subset_projPlaneGraph :
    ∀ p ∈ removedEdgesGF4,
      p.1 ∉ erasedVerticesGF4 ∧ p.2 ∉ erasedVerticesGF4 ∧ (projPlaneGraph GF4).Adj p.1 p.2 := by
  rintro ⟨u, v⟩ hp
  rw [mem_removedEdgesGF4_iff_42] at hp
  rw [mem_erasedVerticesGF4_iff_42, mem_erasedVerticesGF4_iff_42, projPlaneGraph_adj_iff_42]
  have hcheck :
      removedEdges42.all (fun q ↦
        decide (¬ 30 ≤ q.1.val ∧ ¬ 30 ≤ q.2.val ∧ projAdj42 q.1 q.2 = true)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hcheck _ hp)

private lemma addedArcsGF4_not_adj_projPlaneGraph :
    ∀ p ∈ addedArcsGF4,
      p.1 ∉ erasedVerticesGF4 ∧ p.2 ∉ erasedVerticesGF4 ∧ ¬ (projPlaneGraph GF4).Adj p.1 p.2 := by
  rintro ⟨u, v⟩ hp
  rw [mem_addedArcsGF4_iff_42] at hp
  rw [mem_erasedVerticesGF4_iff_42, mem_erasedVerticesGF4_iff_42, projPlaneGraph_adj_iff_42]
  have hcheck :
      addedArcs42.all (fun q ↦
        decide (¬ 30 ≤ q.1.val ∧ ¬ 30 ≤ q.2.val ∧ projAdj42 q.1 q.2 ≠ true)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hcheck _ hp)

private lemma addedEdgeGF4_not_adj_projPlaneGraph :
    addedEdgeGF4.1 ∉ erasedVerticesGF4 ∧ addedEdgeGF4.2 ∉ erasedVerticesGF4 ∧
      ¬ (projPlaneGraph GF4).Adj addedEdgeGF4.1 addedEdgeGF4.2 := by
  rw [mem_erasedVerticesGF4_iff_42, mem_erasedVerticesGF4_iff_42, projPlaneGraph_adj_iff_42]
  decide

private def isOrientedOrAdded42 (i j : Fin 42) : Bool :=
  orientedEdges42.contains (i, j) || addedArcs42.contains (i, j)

private lemma isOrientedOrAdded42_eq_true_iff (i j : Fin 42) :
    isOrientedOrAdded42 i j = true ↔ (i, j) ∈ orientedEdges42 ∨ (i, j) ∈ addedArcs42 := by
  simp only [isOrientedOrAdded42, Bool.or_eq_true, List.contains_iff_mem]

private lemma orientedEdgesGF4_union_addedArcsGF4_asymm :
    ∀ p ∈ orientedEdgesGF4 ∪ addedArcsGF4, (p.2, p.1) ∉ orientedEdgesGF4 ∪ addedArcsGF4 := by
  rintro ⟨u, v⟩ hp hrev
  rw [Finset.mem_union, mem_orientedEdgesGF4_iff_42, mem_addedArcsGF4_iff_42] at hp hrev
  have hcheck :
      (orientedEdges42 ++ addedArcs42).all (fun q ↦ !isOrientedOrAdded42 q.2 q.1) = true := by
    decide
  have hmem : (pvToFin42 u, pvToFin42 v) ∈ orientedEdges42 ++ addedArcs42 :=
    List.mem_append.mpr hp
  have hnot : (!isOrientedOrAdded42 (pvToFin42 v) (pvToFin42 u)) = true :=
    List.all_eq_true.mp hcheck _ hmem
  have htrue : isOrientedOrAdded42 (pvToFin42 v) (pvToFin42 u) = true :=
    (isOrientedOrAdded42_eq_true_iff _ _).mpr hrev
  rw [htrue] at hnot
  exact Bool.false_ne_true hnot

private lemma addedEdgeGF4_not_mem_arcs :
    (addedEdgeGF4.1, addedEdgeGF4.2) ∉ orientedEdgesGF4 ∪ addedArcsGF4 ∧
      (addedEdgeGF4.2, addedEdgeGF4.1) ∉ orientedEdgesGF4 ∪ addedArcsGF4 := by
  simp only [Finset.mem_union, mem_orientedEdgesGF4_iff_42, mem_addedArcsGF4_iff_42]
  have h1 : pvToFin42 addedEdgeGF4.1 = (28 : Fin 42) := rfl
  have h2 : pvToFin42 addedEdgeGF4.2 = (13 : Fin 42) := rfl
  rw [h1, h2, ← isOrientedOrAdded42_eq_true_iff, ← isOrientedOrAdded42_eq_true_iff]
  decide

private def cage136GF4 : MixedGraph Cage136GF4Vertex where
  digon :=
    { Adj u v :=
        (((projPlaneGraph GF4).induce {w : ProjPlaneVertex GF4 | w ∉ erasedVerticesGF4}).Adj u v ∧
          (u.1, v.1) ∉ orientedEdgesGF4 ∧ (v.1, u.1) ∉ orientedEdgesGF4 ∧
          (u.1, v.1) ∉ removedEdgesGF4 ∧ (v.1, u.1) ∉ removedEdgesGF4) ∨
        (u.1 = addedEdgeGF4.1 ∧ v.1 = addedEdgeGF4.2) ∨
        (u.1 = addedEdgeGF4.2 ∧ v.1 = addedEdgeGF4.1)
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨hadj, h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hadj.symm, h2, h1, h4, h3⟩
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨hadj, _, _, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hadj.ne rfl
        · have heq : addedEdgeGF4.1 = addedEdgeGF4.2 := h1.symm.trans h2
          have hfin : pvToFin42 addedEdgeGF4.1 = pvToFin42 addedEdgeGF4.2 := congrArg pvToFin42 heq
          exact absurd hfin (by decide)
        · have heq : addedEdgeGF4.2 = addedEdgeGF4.1 := h1.symm.trans h2
          have hfin : pvToFin42 addedEdgeGF4.2 = pvToFin42 addedEdgeGF4.1 := congrArg pvToFin42 heq
          exact absurd hfin (by decide)⟩ }
  arc u v := (u.1, v.1) ∈ orientedEdgesGF4 ∨ (u.1, v.1) ∈ addedArcsGF4
  arc_asymm := fun u v huv hvu ↦ by
    have h1 : (u.1, v.1) ∈ orientedEdgesGF4 ∪ addedArcsGF4 := Finset.mem_union.mpr huv
    have h2 : (v.1, u.1) ∈ orientedEdgesGF4 ∪ addedArcsGF4 := Finset.mem_union.mpr hvu
    exact orientedEdgesGF4_union_addedArcsGF4_asymm (u.1, v.1) h1 h2
  disjoint_digon_arc := fun u v hdig harc ↦ by
    rcases hdig with ⟨hadj, ho1, _, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases harc with ho | ha
      · exact ho1 ho
      · exact (addedArcsGF4_not_adj_projPlaneGraph (u.1, v.1) ha).2.2 hadj
    · have hm : (addedEdgeGF4.1, addedEdgeGF4.2) ∈ orientedEdgesGF4 ∪ addedArcsGF4 := by
        rw [← h1, ← h2]
        exact Finset.mem_union.mpr harc
      exact addedEdgeGF4_not_mem_arcs.1 hm
    · have hm : (addedEdgeGF4.2, addedEdgeGF4.1) ∈ orientedEdgesGF4 ∪ addedArcsGF4 := by
        rw [← h1, ← h2]
        exact Finset.mem_union.mpr harc
      exact addedEdgeGF4_not_mem_arcs.2 hm

private lemma cage136GF4_digon_adj (u v : Cage136GF4Vertex) :
    cage136GF4.digon.Adj u v ↔
      ((projPlaneGraph GF4).Adj u.1 v.1 ∧
        (u.1, v.1) ∉ orientedEdgesGF4 ∧ (v.1, u.1) ∉ orientedEdgesGF4 ∧
        (u.1, v.1) ∉ removedEdgesGF4 ∧ (v.1, u.1) ∉ removedEdgesGF4) ∨
      (u.1 = addedEdgeGF4.1 ∧ v.1 = addedEdgeGF4.2) ∨
      (u.1 = addedEdgeGF4.2 ∧ v.1 = addedEdgeGF4.1) := by
  rfl

private lemma cage136GF4_arc (u v : Cage136GF4Vertex) :
    cage136GF4.arc u v ↔ (u.1, v.1) ∈ orientedEdgesGF4 ∨ (u.1, v.1) ∈ addedArcsGF4 := by
  rfl

private instance instDecidableRelCage136GF4DigonAdj : DecidableRel cage136GF4.digon.Adj :=
  fun u v ↦ decidable_of_iff _ (cage136GF4_digon_adj u v).symm

private instance instDecidableRelCage136GF4Arc : DecidableRel cage136GF4.arc :=
  fun u v ↦ decidable_of_iff _ (cage136GF4_arc u v).symm

private def cage136GF4EquivFin30 : Cage136GF4Vertex ≃ Fin 30 where
  toFun v := ⟨(pvToFin42 v.1).val, by
    have hnot : ¬ 30 ≤ (pvToFin42 v.1).val := by
      rw [← mem_erasedVerticesGF4_iff_42]
      exact v.2
    omega⟩
  invFun i := ⟨fin42ToPV ⟨i.val, by omega⟩, by
    rw [mem_erasedVerticesGF4_iff_42, pvToFin42_fin42ToPV]
    dsimp only
    omega⟩
  left_inv v := by
    apply Subtype.ext
    dsimp only
    exact fin42ToPV_pvToFin42 v.1
  right_inv i := by
    apply Fin.ext
    dsimp only
    rw [pvToFin42_fin42ToPV]

private lemma card_cage136GF4Vertex : Fintype.card Cage136GF4Vertex = 30 := by
  rw [Fintype.card_congr cage136GF4EquivFin30, Fintype.card_fin]

private lemma pvToFin42_cage136GF4EquivFin30_symm (i : Fin 30) :
    pvToFin42 (cage136GF4EquivFin30.symm i).1 = ⟨i.val, by omega⟩ :=
  pvToFin42_fin42ToPV ⟨i.val, by omega⟩

private def outArc30 : Fin 30 → Fin 30
  | ⟨0, _⟩ => 6   | ⟨1, _⟩ => 0   | ⟨2, _⟩ => 9   | ⟨3, _⟩ => 8   | ⟨4, _⟩ => 7
  | ⟨5, _⟩ => 1   | ⟨6, _⟩ => 13  | ⟨7, _⟩ => 12  | ⟨8, _⟩ => 11  | ⟨9, _⟩ => 10
  | ⟨10, _⟩ => 23 | ⟨11, _⟩ => 21 | ⟨12, _⟩ => 28 | ⟨13, _⟩ => 29 | ⟨14, _⟩ => 20
  | ⟨15, _⟩ => 22 | ⟨16, _⟩ => 25 | ⟨17, _⟩ => 27 | ⟨18, _⟩ => 26 | ⟨19, _⟩ => 24
  | ⟨20, _⟩ => 18 | ⟨21, _⟩ => 19 | ⟨22, _⟩ => 17 | ⟨23, _⟩ => 16 | ⟨24, _⟩ => 14
  | ⟨25, _⟩ => 15 | ⟨26, _⟩ => 3  | ⟨27, _⟩ => 2  | ⟨28, _⟩ => 5  | ⟨29, _⟩ => 4
  | ⟨n + 30, h⟩ => absurd h (by omega)

private def inArc30 : Fin 30 → Fin 30
  | ⟨0, _⟩ => 1   | ⟨1, _⟩ => 5   | ⟨2, _⟩ => 27  | ⟨3, _⟩ => 26  | ⟨4, _⟩ => 29
  | ⟨5, _⟩ => 28  | ⟨6, _⟩ => 0   | ⟨7, _⟩ => 4   | ⟨8, _⟩ => 3   | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 9  | ⟨11, _⟩ => 8  | ⟨12, _⟩ => 7  | ⟨13, _⟩ => 6  | ⟨14, _⟩ => 24
  | ⟨15, _⟩ => 25 | ⟨16, _⟩ => 23 | ⟨17, _⟩ => 22 | ⟨18, _⟩ => 20 | ⟨19, _⟩ => 21
  | ⟨20, _⟩ => 14 | ⟨21, _⟩ => 11 | ⟨22, _⟩ => 15 | ⟨23, _⟩ => 10 | ⟨24, _⟩ => 19
  | ⟨25, _⟩ => 16 | ⟨26, _⟩ => 18 | ⟨27, _⟩ => 17 | ⟨28, _⟩ => 12 | ⟨29, _⟩ => 13
  | ⟨n + 30, h⟩ => absurd h (by omega)

private def digonNbrs30 : Fin 30 → List (Fin 30)
  | ⟨0, _⟩ => [7, 8, 9]    | ⟨1, _⟩ => [2, 3, 4]    | ⟨2, _⟩ => [1, 20, 21]
  | ⟨3, _⟩ => [1, 22, 23]  | ⟨4, _⟩ => [1, 24, 25]  | ⟨5, _⟩ => [26, 27, 29]
  | ⟨6, _⟩ => [10, 11, 12] | ⟨7, _⟩ => [0, 14, 15]  | ⟨8, _⟩ => [0, 16, 17]
  | ⟨9, _⟩ => [0, 18, 19]  | ⟨10, _⟩ => [6, 24, 26] | ⟨11, _⟩ => [6, 25, 27]
  | ⟨12, _⟩ => [6, 20, 22] | ⟨13, _⟩ => [21, 23, 28] | ⟨14, _⟩ => [7, 23, 27]
  | ⟨15, _⟩ => [7, 21, 26] | ⟨16, _⟩ => [8, 20, 29] | ⟨17, _⟩ => [8, 24, 28]
  | ⟨18, _⟩ => [9, 25, 28] | ⟨19, _⟩ => [9, 22, 29] | ⟨20, _⟩ => [2, 12, 16]
  | ⟨21, _⟩ => [2, 13, 15] | ⟨22, _⟩ => [3, 12, 19] | ⟨23, _⟩ => [3, 13, 14]
  | ⟨24, _⟩ => [4, 10, 17] | ⟨25, _⟩ => [4, 11, 18] | ⟨26, _⟩ => [5, 10, 15]
  | ⟨27, _⟩ => [5, 11, 14] | ⟨28, _⟩ => [13, 17, 18] | ⟨29, _⟩ => [5, 16, 19]
  | ⟨n + 30, h⟩ => absurd h (by omega)

private def outList30 (i : Fin 30) : List (Fin 30) :=
  outArc30 i :: digonNbrs30 i

private def cast30To42 (i : Fin 30) : Fin 42 :=
  ⟨i.val, by omega⟩

private lemma arc_iff_eq_outArc30 (i j : Fin 30) :
    cage136GF4.arc (cage136GF4EquivFin30.symm i) (cage136GF4EquivFin30.symm j) ↔
      j = outArc30 i := by
  rw [cage136GF4_arc, mem_orientedEdgesGF4_iff_42, mem_addedArcsGF4_iff_42,
    pvToFin42_cage136GF4EquivFin30_symm, pvToFin42_cage136GF4EquivFin30_symm]
  change (cast30To42 i, cast30To42 j) ∈ orientedEdges42 ∨
    (cast30To42 i, cast30To42 j) ∈ addedArcs42 ↔ j = outArc30 i
  rw [← isOrientedOrAdded42_eq_true_iff]
  have hcheck : (List.finRange 30).all (fun a ↦
      (List.finRange 30).all fun b ↦
        isOrientedOrAdded42 (cast30To42 a) (cast30To42 b) == (b == outArc30 a)) = true := by
    decide
  have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
  have hij := List.all_eq_true.mp hi j (List.mem_finRange j)
  rw [beq_iff_eq] at hij
  rw [hij, beq_iff_eq]

private lemma outArc30_eq_iff_eq_inArc30 :
    ∀ i j : Fin 30, j = outArc30 i ↔ i = inArc30 j := by
  decide

private def digonAdj30Bool (a b : Fin 30) : Bool :=
  let x := cast30To42 a
  let y := cast30To42 b
  (projAdj42 x y &&
    !orientedEdges42.contains (x, y) && !orientedEdges42.contains (y, x) &&
    !removedEdges42.contains (x, y) && !removedEdges42.contains (y, x)) ||
  (x == 28 && y == 13) || (x == 13 && y == 28)

private lemma digon_adj_iff_mem_digonNbrs30 (i j : Fin 30) :
    cage136GF4.digon.Adj (cage136GF4EquivFin30.symm i) (cage136GF4EquivFin30.symm j) ↔
      j ∈ digonNbrs30 i := by
  rw [cage136GF4_digon_adj, projPlaneGraph_adj_iff_42,
    mem_orientedEdgesGF4_iff_42, mem_orientedEdgesGF4_iff_42,
    mem_removedEdgesGF4_iff_42, mem_removedEdgesGF4_iff_42,
    pvToFin42_eq_iff, pvToFin42_eq_iff, pvToFin42_eq_iff, pvToFin42_eq_iff,
    pvToFin42_cage136GF4EquivFin30_symm, pvToFin42_cage136GF4EquivFin30_symm]
  have h1 : pvToFin42 addedEdgeGF4.1 = (28 : Fin 42) := rfl
  have h2 : pvToFin42 addedEdgeGF4.2 = (13 : Fin 42) := rfl
  rw [h1, h2]
  change ((projAdj42 (cast30To42 i) (cast30To42 j) = true ∧
        (cast30To42 i, cast30To42 j) ∉ orientedEdges42 ∧
        (cast30To42 j, cast30To42 i) ∉ orientedEdges42 ∧
        (cast30To42 i, cast30To42 j) ∉ removedEdges42 ∧
        (cast30To42 j, cast30To42 i) ∉ removedEdges42) ∨
      (cast30To42 i = (28 : Fin 42) ∧ cast30To42 j = (13 : Fin 42)) ∨
      (cast30To42 i = (13 : Fin 42) ∧ cast30To42 j = (28 : Fin 42))) ↔ j ∈ digonNbrs30 i
  have hbool :
      ((projAdj42 (cast30To42 i) (cast30To42 j) = true ∧
        (cast30To42 i, cast30To42 j) ∉ orientedEdges42 ∧
        (cast30To42 j, cast30To42 i) ∉ orientedEdges42 ∧
        (cast30To42 i, cast30To42 j) ∉ removedEdges42 ∧
        (cast30To42 j, cast30To42 i) ∉ removedEdges42) ∨
      (cast30To42 i = (28 : Fin 42) ∧ cast30To42 j = (13 : Fin 42)) ∨
      (cast30To42 i = (13 : Fin 42) ∧ cast30To42 j = (28 : Fin 42))) ↔
        digonAdj30Bool i j = true := by
    simp only [digonAdj30Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem, beq_iff_eq, and_assoc, or_assoc]
  rw [hbool]
  have hcheck : (List.finRange 30).all (fun a ↦
      (List.finRange 30).all fun b ↦
        digonAdj30Bool a b == (digonNbrs30 a).contains b) = true := by
    decide
  have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
  have hij := List.all_eq_true.mp hi j (List.mem_finRange j)
  rw [beq_iff_eq] at hij
  rw [hij, List.contains_iff_mem]

private lemma digonNbrs30_nodup : ∀ i : Fin 30, (digonNbrs30 i).Nodup := by decide

private lemma digonNbrs30_length : ∀ i : Fin 30, (digonNbrs30 i).length = 3 := by decide

private lemma toDigraph_adj_iff_mem_outList30 (i j : Fin 30) :
    cage136GF4.toDigraph.Adj (cage136GF4EquivFin30.symm i) (cage136GF4EquivFin30.symm j) ↔
      j ∈ outList30 i := by
  rw [MixedGraph.toDigraph_adj, digon_adj_iff_mem_digonNbrs30, arc_iff_eq_outArc30,
    outList30, List.mem_cons, or_comm]

private lemma isMixedRegular_cage136GF4 : cage136GF4.IsMixedRegular 1 3 := by
  rw [MixedGraph.isMixedRegular_iff]
  intro v
  set i : Fin 30 := cage136GF4EquivFin30 v
  have hv : cage136GF4EquivFin30.symm i = v := cage136GF4EquivFin30.symm_apply_apply v
  refine ⟨?_, ?_, ?_⟩
  · rw [MixedGraph.inArcDegree_def]
    have hcard :
        #(Finset.univ.filter fun u ↦ cage136GF4.arc u v) =
          #(Finset.univ.filter fun j : Fin 30 ↦ j = inArc30 i) := by
      refine Finset.card_bij (fun u _ ↦ cage136GF4EquivFin30 u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [← hv, ← cage136GF4EquivFin30.symm_apply_apply u, arc_iff_eq_outArc30,
          outArc30_eq_iff_eq_inArc30] at hu
        exact hu
      · intro u₁ _ u₂ _ h
        exact cage136GF4EquivFin30.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨cage136GF4EquivFin30.symm j, ?_, cage136GF4EquivFin30.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hv, arc_iff_eq_outArc30, outArc30_eq_iff_eq_inArc30]
        exact hj
    rw [hcard, Finset.filter_eq']
    simp
  · rw [MixedGraph.outArcDegree_def]
    have hcard :
        #(Finset.univ.filter fun u ↦ cage136GF4.arc v u) =
          #(Finset.univ.filter fun j : Fin 30 ↦ j = outArc30 i) := by
      refine Finset.card_bij (fun u _ ↦ cage136GF4EquivFin30 u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [← hv, ← cage136GF4EquivFin30.symm_apply_apply u, arc_iff_eq_outArc30] at hu
        exact hu
      · intro u₁ _ u₂ _ h
        exact cage136GF4EquivFin30.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨cage136GF4EquivFin30.symm j, ?_, cage136GF4EquivFin30.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hv, arc_iff_eq_outArc30]
        exact hj
    rw [hcard, Finset.filter_eq']
    simp
  · rw [MixedGraph.digonDegree_def, SimpleGraph.degree, SimpleGraph.neighborFinset]
    have hcard :
        #(Set.toFinset (cage136GF4.digon.neighborSet v)) = #(digonNbrs30 i).toFinset := by
      refine Finset.card_bij (fun u _ ↦ cage136GF4EquivFin30 u) ?_ ?_ ?_
      · intro u hu
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, List.mem_toFinset] at hu ⊢
        rw [← hv, ← cage136GF4EquivFin30.symm_apply_apply u, digon_adj_iff_mem_digonNbrs30] at hu
        exact hu
      · intro u₁ _ u₂ _ h
        exact cage136GF4EquivFin30.injective h
      · intro j hj
        simp only [List.mem_toFinset] at hj
        refine ⟨cage136GF4EquivFin30.symm j, ?_, cage136GF4EquivFin30.apply_symm_apply j⟩
        simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
        rw [← hv, digon_adj_iff_mem_digonNbrs30]
        exact hj
    rw [hcard, List.toFinset_card_of_nodup (digonNbrs30_nodup i), digonNbrs30_length i]

private def noCycle3Bool : Bool :=
  (List.finRange 30).all fun a ↦
    (outList30 a).all fun b ↦
      if b == a then true else
      (outList30 b).all fun c ↦
        if c == a || c == b then true else
        !(outList30 c).contains a

private def noCycle4Bool : Bool :=
  (List.finRange 30).all fun a ↦
    (outList30 a).all fun b ↦
      if b == a then true else
      (outList30 b).all fun c ↦
        if c == a || c == b then true else
        (outList30 c).all fun d ↦
          if d == a || d == b || d == c then true else
          !(outList30 d).contains a

private def noCycle5Bool : Bool :=
  (List.finRange 30).all fun a ↦
    (outList30 a).all fun b ↦
      if b == a then true else
      (outList30 b).all fun c ↦
        if c == a || c == b then true else
        (outList30 c).all fun d ↦
          if d == a || d == b || d == c then true else
          (outList30 d).all fun f ↦
            if f == a || f == b || f == c || f == d then true else
            !(outList30 f).contains a

private lemma noCycle3Bool_eq_true : noCycle3Bool = true := by decide

private lemma noCycle4Bool_eq_true : noCycle4Bool = true := by decide

private lemma noCycle5Bool_eq_true : noCycle5Bool = true := by decide

private lemma noCycle3 (a b c : Fin 30)
    (hab : b ∈ outList30 a) (hbc : c ∈ outList30 b) (hca : a ∈ outList30 c)
    (hnd : [b, c, a].Nodup) : False := by
  have h1 := List.all_eq_true.mp noCycle3Bool_eq_true a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b hab
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hba : (b == a) = false := beq_false_of_ne hnd.1.2
  simp only [hba, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 c hbc
  have hca_ne : (c == a) = false := beq_false_of_ne hnd.2.1
  have hcb_ne : (c == b) = false := beq_false_of_ne (Ne.symm hnd.1.1)
  simp only [hca_ne, hcb_ne, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h3
  have hmem : (outList30 c).contains a = true := List.contains_iff_mem.mpr hca
  rw [hmem] at h3
  exact Bool.false_ne_true h3

private lemma noCycle4 (a b c d : Fin 30)
    (hab : b ∈ outList30 a) (hbc : c ∈ outList30 b) (hcd : d ∈ outList30 c)
    (hda : a ∈ outList30 d) (hnd : [b, c, d, a].Nodup) : False := by
  have h1 := List.all_eq_true.mp noCycle4Bool_eq_true a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b hab
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hba : (b == a) = false := beq_false_of_ne hnd.1.2.2
  simp only [hba, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 c hbc
  have hca : (c == a) = false := beq_false_of_ne hnd.2.1.2
  have hcb : (c == b) = false := beq_false_of_ne (Ne.symm hnd.1.1)
  simp only [hca, hcb, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 d hcd
  have hda_ne : (d == a) = false := beq_false_of_ne hnd.2.2.1
  have hdb_ne : (d == b) = false := beq_false_of_ne (Ne.symm hnd.1.2.1)
  have hdc_ne : (d == c) = false := beq_false_of_ne (Ne.symm hnd.2.1.1)
  simp only [hda_ne, hdb_ne, hdc_ne, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h4
  have hmem : (outList30 d).contains a = true := List.contains_iff_mem.mpr hda
  rw [hmem] at h4
  exact Bool.false_ne_true h4

private lemma noCycle5 (a b c d f : Fin 30)
    (hab : b ∈ outList30 a) (hbc : c ∈ outList30 b) (hcd : d ∈ outList30 c)
    (hdf : f ∈ outList30 d) (hfa : a ∈ outList30 f) (hnd : [b, c, d, f, a].Nodup) : False := by
  have h1 := List.all_eq_true.mp noCycle5Bool_eq_true a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b hab
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hba : (b == a) = false := beq_false_of_ne hnd.1.2.2.2
  simp only [hba, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 c hbc
  have hca : (c == a) = false := beq_false_of_ne hnd.2.1.2.2
  have hcb : (c == b) = false := beq_false_of_ne (Ne.symm hnd.1.1)
  simp only [hca, hcb, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 d hcd
  have hda : (d == a) = false := beq_false_of_ne hnd.2.2.1.2
  have hdb : (d == b) = false := beq_false_of_ne (Ne.symm hnd.1.2.1)
  have hdc : (d == c) = false := beq_false_of_ne (Ne.symm hnd.2.1.1)
  simp only [hda, hdb, hdc, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h4
  have h5 := List.all_eq_true.mp h4 f hdf
  have hfa_ne : (f == a) = false := beq_false_of_ne hnd.2.2.2.1
  have hfb_ne : (f == b) = false := beq_false_of_ne (Ne.symm hnd.1.2.2.1)
  have hfc_ne : (f == c) = false := beq_false_of_ne (Ne.symm hnd.2.1.2.1)
  have hfd_ne : (f == d) = false := beq_false_of_ne (Ne.symm hnd.2.2.1.1)
  simp only [hfa_ne, hfb_ne, hfc_ne, hfd_ne, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h5
  have hmem : (outList30 f).contains a = true := List.contains_iff_mem.mpr hfa
  rw [hmem] at h5
  exact Bool.false_ne_true h5

private lemma adj_to_outList30 {u v : Cage136GF4Vertex} (h : cage136GF4.toDigraph.Adj u v) :
    cage136GF4EquivFin30 v ∈ outList30 (cage136GF4EquivFin30 u) := by
  rw [← toDigraph_adj_iff_mem_outList30, cage136GF4EquivFin30.symm_apply_apply,
    cage136GF4EquivFin30.symm_apply_apply]
  exact h

private lemma six_le_length_of_isMixedCycle_cage136GF4 {v : Cage136GF4Vertex}
    (c : ArrowWalk cage136GF4.toDigraph.AdjHom v v) (hc : cage136GF4.IsMixedCycle c) :
    6 ≤ c.length := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.vertices.tail.Nodup := (ArrowWalk.isCycle_def c).mp hc.isCycle |>.2
  by_contra hlt
  have hcases : c.length = 3 ∨ c.length = 4 ∨ c.length = 5 := by omega
  rcases hcases with hlen | hlen | hlen
  · cases c with
    | nil => simp at hlen
    | cons p₂ e₃ =>
      cases p₂ with
      | nil => simp at hlen
      | cons p₁ e₂ =>
        cases p₁ with
        | nil => simp at hlen
        | cons p₀ e₁ =>
          cases p₀ with
          | nil =>
            simp only [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
              List.cons_append, List.nil_append, List.tail_cons] at hnd
            have hnd' := hnd.map cage136GF4EquivFin30.injective
            simp only [List.map_cons, List.map_nil] at hnd'
            exact noCycle3 _ _ _ (adj_to_outList30 e₁.down) (adj_to_outList30 e₂.down)
              (adj_to_outList30 e₃.down) hnd'
          | cons _ _ => simp at hlen
  · cases c with
    | nil => simp at hlen
    | cons p₃ e₄ =>
      cases p₃ with
      | nil => simp at hlen
      | cons p₂ e₃ =>
        cases p₂ with
        | nil => simp at hlen
        | cons p₁ e₂ =>
          cases p₁ with
          | nil => simp at hlen
          | cons p₀ e₁ =>
            cases p₀ with
            | nil =>
              simp only [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
                List.cons_append, List.nil_append, List.tail_cons] at hnd
              have hnd' := hnd.map cage136GF4EquivFin30.injective
              simp only [List.map_cons, List.map_nil] at hnd'
              exact noCycle4 _ _ _ _ (adj_to_outList30 e₁.down) (adj_to_outList30 e₂.down)
                (adj_to_outList30 e₃.down) (adj_to_outList30 e₄.down) hnd'
            | cons _ _ => simp at hlen
  · cases c with
    | nil => simp at hlen
    | cons p₄ e₅ =>
      cases p₄ with
      | nil => simp at hlen
      | cons p₃ e₄ =>
        cases p₃ with
        | nil => simp at hlen
        | cons p₂ e₃ =>
          cases p₂ with
          | nil => simp at hlen
          | cons p₁ e₂ =>
            cases p₁ with
            | nil => simp at hlen
            | cons p₀ e₁ =>
              cases p₀ with
              | nil =>
                simp only [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
                  List.cons_append, List.nil_append, List.tail_cons] at hnd
                have hnd' := hnd.map cage136GF4EquivFin30.injective
                simp only [List.map_cons, List.map_nil] at hnd'
                exact noCycle5 _ _ _ _ _ (adj_to_outList30 e₁.down) (adj_to_outList30 e₂.down)
                  (adj_to_outList30 e₃.down) (adj_to_outList30 e₄.down)
                  (adj_to_outList30 e₅.down) hnd'
              | cons _ _ => simp at hlen

private def cage136GF4Cycle6 :
    ArrowWalk cage136GF4.toDigraph.AdjHom
      (cage136GF4EquivFin30.symm 0) (cage136GF4EquivFin30.symm 0) :=
  ((((((ArrowWalk.nil (cage136GF4EquivFin30.symm 0)).cons
    ⟨(toDigraph_adj_iff_mem_outList30 0 6).mpr (by decide)⟩).cons
    ⟨(toDigraph_adj_iff_mem_outList30 6 10).mpr (by decide)⟩).cons
    ⟨(toDigraph_adj_iff_mem_outList30 10 23).mpr (by decide)⟩).cons
    ⟨(toDigraph_adj_iff_mem_outList30 23 3).mpr (by decide)⟩).cons
    ⟨(toDigraph_adj_iff_mem_outList30 3 1).mpr (by decide)⟩).cons
    ⟨(toDigraph_adj_iff_mem_outList30 1 0).mpr (by decide)⟩

private lemma isMixedCycle_cage136GF4Cycle6 : cage136GF4.IsMixedCycle cage136GF4Cycle6 := by
  rw [MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def]
  have hlen : cage136GF4Cycle6.length = 6 := rfl
  refine ⟨⟨by omega, ?_⟩, by omega⟩
  simp only [cage136GF4Cycle6, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
    List.concat_eq_append, List.cons_append, List.nil_append, List.tail_cons]
  have hnd : ([6, 10, 23, 3, 1, 0] : List (Fin 30)).Nodup := by decide
  simpa only [List.map_cons, List.map_nil] using hnd.map cage136GF4EquivFin30.symm.injective

private lemma mixedEgirth_cage136GF4 : cage136GF4.mixedEgirth = (6 : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · exact isMixedCycle_cage136GF4Cycle6.mixedEgirth_le_length
  · rw [MixedGraph.le_mixedEgirth_iff]
    intro v c hc
    exact_mod_cast six_le_length_of_isMixedCycle_cage136GF4 c hc

private lemma isMixedRegularOfGirth_cage136GF4 : cage136GF4.IsMixedRegularOfGirth 1 3 6 := by
  rw [MixedGraph.isMixedRegularOfGirth_iff, MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by decide)]
  exact ⟨isMixedRegular_cage136GF4, mixedEgirth_cage136GF4⟩

/-! ### 2. Nine-Step Construction Over an Arbitrary Field `K` (`arxiv-OnMixedCages.tex:457-473`) -/

/-- Step 1 (`arxiv-OnMixedCages.tex:458-459`): the `12` vertices erased from $G_{(2, 4)}$ over a
field `K` with distinguished element `α`:
lines `[0, 0], [0, 1], [1, 0], [1, 1], [α, α], [α, α²]` and
points `(1, 0), (1, 1), (α, 0), (α, 1), (α², α), (α², α²)`. -/
def erasedVertices {K : Type*} [Field K] [DecidableEq K] (α : K) : Finset (ProjPlaneVertex K) :=
  { .ln 0 0, .ln 0 1, .ln 1 0, .ln 1 1,
    .ln α α, .ln α (α ^ 2),
    .pt 1 0, .pt 1 1, .pt α 0, .pt α 1,
    .pt (α ^ 2) α, .pt (α ^ 2) (α ^ 2) }

/-- Definitional unfolding of `erasedVertices`. -/
lemma erasedVertices_def {K : Type*} [Field K] [DecidableEq K] (α : K) :
    erasedVertices α =
      { .ln 0 0, .ln 0 1, .ln 1 0, .ln 1 1, .ln α α, .ln α (α ^ 2),
        .pt 1 0, .pt 1 1, .pt α 0, .pt α 1, .pt (α ^ 2) α, .pt (α ^ 2) (α ^ 2) } := by rfl

/-- Surviving vertices of the `[1, 3; 6]`-mixed cage derived from $G_{(2, 4)}$ over `K`. -/
abbrev Cage136Vertex {K : Type*} [Field K] [DecidableEq K] (α : K) :=
  {v : ProjPlaneVertex K // v ∉ erasedVertices α}

/-- Steps 2, 3, 4, and 6 (`arxiv-OnMixedCages.tex:460-469`): the `13` edges of $G_{(2, 4)}$ over
`K` directed into arcs (deleted as undirected edges and added as oriented arcs). -/
def orientedEdges {K : Type*} [Field K] [DecidableEq K] (α : K) :
    Finset (ProjPlaneVertex K × ProjPlaneVertex K) :=
  { (.ln (α ^ 2) α, .pClass (α ^ 2)), (.pClass (α ^ 2), .lInf), (.lInf, .pInf),
    (.pInf, .lClass 0), (.lClass 0, .pt 0 (α ^ 2)), (.ln α 0, .pt 1 α),
    (.ln α 1, .pt 1 (α ^ 2)), (.pt 1 α, .ln 0 α), (.pt 1 (α ^ 2), .ln 1 α),
    (.pt α α, .ln α 1), (.pt (α ^ 2) 1, .ln α 0), (.pt 0 α, .ln (α ^ 2) α),
    (.pt 0 (α ^ 2), .ln (α ^ 2) (α ^ 2)) }

/-- Definitional unfolding of `orientedEdges`. -/
lemma orientedEdges_def {K : Type*} [Field K] [DecidableEq K] (α : K) :
    orientedEdges α =
      { (.ln (α ^ 2) α, .pClass (α ^ 2)), (.pClass (α ^ 2), .lInf), (.lInf, .pInf),
        (.pInf, .lClass 0), (.lClass 0, .pt 0 (α ^ 2)), (.ln α 0, .pt 1 α),
        (.ln α 1, .pt 1 (α ^ 2)), (.pt 1 α, .ln 0 α), (.pt 1 (α ^ 2), .ln 1 α),
        (.pt α α, .ln α 1), (.pt (α ^ 2) 1, .ln α 0), (.pt 0 α, .ln (α ^ 2) α),
        (.pt 0 (α ^ 2), .ln (α ^ 2) (α ^ 2)) } := by rfl

/-- Step 6 (`arxiv-OnMixedCages.tex:468-469`): the `2` undirected edges removed from $G_{(2, 4)}$
over `K` without orientation. -/
def removedEdges {K : Type*} [Field K] [DecidableEq K] (α : K) :
    Finset (ProjPlaneVertex K × ProjPlaneVertex K) :=
  { (.pt (α ^ 2) 0, .ln 1 (α ^ 2)), (.pt α (α ^ 2), .ln 0 (α ^ 2)) }

/-- Definitional unfolding of `removedEdges`. -/
lemma removedEdges_def {K : Type*} [Field K] [DecidableEq K] (α : K) :
    removedEdges α =
      { (.pt (α ^ 2) 0, .ln 1 (α ^ 2)), (.pt α (α ^ 2), .ln 0 (α ^ 2)) } := by rfl

/-- Steps 3–8 (`arxiv-OnMixedCages.tex:462-471`): the `17` new arcs added between non-adjacent
surviving vertices of $G_{(2, 4)}$ over `K`. -/
def addedArcs {K : Type*} [Field K] [DecidableEq K] (α : K) :
    Finset (ProjPlaneVertex K × ProjPlaneVertex K) :=
  { (.pClass 0, .lClass (α ^ 2)), (.pClass 1, .lClass α), (.pClass α, .lClass 1),
    (.lClass 1, .pt 0 α), (.lClass α, .pt 0 1), (.lClass (α ^ 2), .pt 0 0),
    (.ln (α ^ 2) 0, .pClass 1), (.ln (α ^ 2) 1, .pClass 0), (.ln (α ^ 2) (α ^ 2), .pClass α),
    (.ln 0 α, .pt (α ^ 2) 0), (.ln 0 (α ^ 2), .pt (α ^ 2) 1), (.ln 1 α, .pt α (α ^ 2)),
    (.ln 1 (α ^ 2), .pt α α), (.pt 0 1, .ln 0 (α ^ 2)), (.pt 0 0, .ln 1 (α ^ 2)),
    (.pt (α ^ 2) 0, .ln (α ^ 2) 0), (.pt α (α ^ 2), .ln (α ^ 2) 1) }

/-- Definitional unfolding of `addedArcs`. -/
lemma addedArcs_def {K : Type*} [Field K] [DecidableEq K] (α : K) :
    addedArcs α =
      { (.pClass 0, .lClass (α ^ 2)), (.pClass 1, .lClass α), (.pClass α, .lClass 1),
        (.lClass 1, .pt 0 α), (.lClass α, .pt 0 1), (.lClass (α ^ 2), .pt 0 0),
        (.ln (α ^ 2) 0, .pClass 1), (.ln (α ^ 2) 1, .pClass 0),
        (.ln (α ^ 2) (α ^ 2), .pClass α), (.ln 0 α, .pt (α ^ 2) 0),
        (.ln 0 (α ^ 2), .pt (α ^ 2) 1), (.ln 1 α, .pt α (α ^ 2)),
        (.ln 1 (α ^ 2), .pt α α), (.pt 0 1, .ln 0 (α ^ 2)), (.pt 0 0, .ln 1 (α ^ 2)),
        (.pt (α ^ 2) 0, .ln (α ^ 2) 0), (.pt α (α ^ 2), .ln (α ^ 2) 1) } := by rfl

/-- Step 9 (`arxiv-OnMixedCages.tex:472`): the unique new undirected edge `{[α², α], (0, α²)}`
added in the final construction step over `K`. -/
def addedEdge {K : Type*} [Field K] (α : K) : ProjPlaneVertex K × ProjPlaneVertex K :=
  (.ln (α ^ 2) α, .pt 0 (α ^ 2))

/-- Definitional unfolding of `addedEdge`. -/
lemma addedEdge_def {K : Type*} [Field K] (α : K) :
    addedEdge α = (.ln (α ^ 2) α, .pt 0 (α ^ 2)) := by rfl

/-! ### 3. Ring Equivalence Bridge and Derived Mixed Graph Over `K` -/

private def gf4ToField {K : Type*} [Field K] (α : K) : GF4 → K
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => α
  | ⟨3, _⟩ => α ^ 2
  | ⟨_ + 4, h⟩ => absurd h (by omega)

private noncomputable def gf4RingEquivOfAlpha {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) : GF4 ≃+* K :=
  have hnat : Nat.card K = 4 := by rw [Nat.card_eq_fintype_card, hcard]
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hnat
  have hαsq : α ^ 2 = α + 1 := by
    calc α ^ 2 = (α ^ 2 + α + 1) + (α + 1) - (2 : K) * (α + 1) := by ring
      _ = α + 1 := by rw [hα, h2]; ring
  have hα3 : α ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hα
  have hα4 : α ^ 4 = α := by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hα3, one_mul]
  let f : GF4 →+* K :=
    { toFun := gf4ToField α
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun x y ↦ by
        fin_cases x <;> fin_cases y <;>
          simp only [gf4ToField, zero_mul, mul_zero, one_mul, mul_one]
        · exact pow_two α
        · rw [← hα3]; ring
        · rw [← hα3]; ring
        · calc α = α ^ 4 := hα4.symm
            _ = α ^ 2 * α ^ 2 := by ring
      map_add' := fun x y ↦ by
        fin_cases x <;> fin_cases y <;> simp only [gf4ToField, zero_add, add_zero]
        · exact (one_add_one_eq_two.trans h2).symm
        · exact hαsq.trans (add_comm α 1)
        · rw [hαsq]; calc α = α + (2 : K) := by rw [h2, add_zero]
            _ = 1 + (α + 1) := by ring
        · exact hαsq
        · calc (0 : K) = (2 : K) * α := by rw [h2, zero_mul]
            _ = α + α := by ring
        · rw [hαsq]; calc (1 : K) = (2 : K) * α + 1 := by rw [h2, zero_mul, zero_add]
            _ = α + (α + 1) := by ring
        · rw [hαsq]; calc α = α + (2 : K) := by rw [h2, add_zero]
            _ = α + 1 + 1 := by ring
        · rw [hαsq]; calc (1 : K) = (2 : K) * α + 1 := by rw [h2, zero_mul, zero_add]
            _ = α + 1 + α := by ring
        · calc (0 : K) = (2 : K) * α ^ 2 := by rw [h2, zero_mul]
            _ = α ^ 2 + α ^ 2 := by ring }
  RingEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [card_gf4, hcard]⟩)

private lemma gf4RingEquivOfAlpha_zero {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    gf4RingEquivOfAlpha hcard α hα gf4Zero = 0 := by rfl

private lemma gf4RingEquivOfAlpha_one {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    gf4RingEquivOfAlpha hcard α hα gf4One = 1 := by rfl

private lemma gf4RingEquivOfAlpha_alpha {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    gf4RingEquivOfAlpha hcard α hα gf4Alpha = α := by rfl

private lemma gf4RingEquivOfAlpha_alphaSq {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    gf4RingEquivOfAlpha hcard α hα gf4AlphaSq = α ^ 2 := by rfl

private lemma prod_projPlaneGraphIso_inj {K₁ K₂ : Type*} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂) :
    Function.Injective (Prod.map (projPlaneGraphIso e) (projPlaneGraphIso e)) :=
  (projPlaneGraphIso e).injective.prodMap (projPlaneGraphIso e).injective

private lemma erasedVertices_eq_image {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    erasedVertices α =
      erasedVerticesGF4.image (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)) := by
  simp only [erasedVerticesGF4, erasedVertices, Finset.image_insert, Finset.image_singleton,
    projPlaneGraphIso_ln, projPlaneGraphIso_pt,
    gf4RingEquivOfAlpha_zero, gf4RingEquivOfAlpha_one,
    gf4RingEquivOfAlpha_alpha, gf4RingEquivOfAlpha_alphaSq]

private lemma orientedEdges_eq_image {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    orientedEdges α =
      orientedEdgesGF4.image (Prod.map (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα))
        (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα))) := by
  simp only [orientedEdgesGF4, orientedEdges, Finset.image_insert, Finset.image_singleton,
    Prod.map_apply, projPlaneGraphIso_ln, projPlaneGraphIso_pt, projPlaneGraphIso_pClass,
    projPlaneGraphIso_lClass, projPlaneGraphIso_pInf, projPlaneGraphIso_lInf,
    gf4RingEquivOfAlpha_zero, gf4RingEquivOfAlpha_one,
    gf4RingEquivOfAlpha_alpha, gf4RingEquivOfAlpha_alphaSq]

private lemma removedEdges_eq_image {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    removedEdges α =
      removedEdgesGF4.image (Prod.map (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα))
        (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα))) := by
  simp only [removedEdgesGF4, removedEdges, Finset.image_insert, Finset.image_singleton,
    Prod.map_apply, projPlaneGraphIso_ln, projPlaneGraphIso_pt,
    gf4RingEquivOfAlpha_zero, gf4RingEquivOfAlpha_one,
    gf4RingEquivOfAlpha_alpha, gf4RingEquivOfAlpha_alphaSq]

private lemma addedArcs_eq_image {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    addedArcs α =
      addedArcsGF4.image (Prod.map (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα))
        (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα))) := by
  simp only [addedArcsGF4, addedArcs, Finset.image_insert, Finset.image_singleton,
    Prod.map_apply, projPlaneGraphIso_ln, projPlaneGraphIso_pt, projPlaneGraphIso_pClass,
    projPlaneGraphIso_lClass, gf4RingEquivOfAlpha_zero, gf4RingEquivOfAlpha_one,
    gf4RingEquivOfAlpha_alpha, gf4RingEquivOfAlpha_alphaSq]

private lemma addedEdge_fst_eq {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    (addedEdge α).1 =
      projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) addedEdgeGF4.1 := by
  simp only [addedEdgeGF4, addedEdge, projPlaneGraphIso_ln,
    gf4RingEquivOfAlpha_alpha, gf4RingEquivOfAlpha_alphaSq]

private lemma addedEdge_snd_eq {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    (addedEdge α).2 =
      projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) addedEdgeGF4.2 := by
  simp only [addedEdgeGF4, addedEdge, projPlaneGraphIso_pt,
    gf4RingEquivOfAlpha_zero, gf4RingEquivOfAlpha_alphaSq]

private lemma mem_erasedVertices_map_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) (v : ProjPlaneVertex GF4) :
    projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) v ∈ erasedVertices α ↔
      v ∈ erasedVerticesGF4 := by
  rw [erasedVertices_eq_image hcard α hα]
  exact (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)).injective.mem_finset_image

private lemma mem_orientedEdges_map_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0)
    (u v : ProjPlaneVertex GF4) :
    (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) u,
        projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) v) ∈ orientedEdges α ↔
      (u, v) ∈ orientedEdgesGF4 := by
  rw [orientedEdges_eq_image hcard α hα]
  exact (prod_projPlaneGraphIso_inj _).mem_finset_image (a := (u, v))

private lemma mem_removedEdges_map_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0)
    (u v : ProjPlaneVertex GF4) :
    (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) u,
        projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) v) ∈ removedEdges α ↔
      (u, v) ∈ removedEdgesGF4 := by
  rw [removedEdges_eq_image hcard α hα]
  exact (prod_projPlaneGraphIso_inj _).mem_finset_image (a := (u, v))

private lemma mem_addedArcs_map_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0)
    (u v : ProjPlaneVertex GF4) :
    (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) u,
        projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) v) ∈ addedArcs α ↔
      (u, v) ∈ addedArcsGF4 := by
  rw [addedArcs_eq_image hcard α hα]
  exact (prod_projPlaneGraphIso_inj _).mem_finset_image (a := (u, v))

private noncomputable def cage136VertexEquivGF4 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    Cage136GF4Vertex ≃ Cage136Vertex α :=
  Equiv.subtypeEquiv (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)).toEquiv fun v ↦ by
    change v ∉ erasedVerticesGF4 ↔
      projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα) v ∉ erasedVertices α
    rw [mem_erasedVertices_map_iff]

/-- The projective plane incidence graph $G_{(2, 4)}$ over any `4`-element field `K` has `42`
vertices (`arxiv-OnMixedCages.tex:448`). -/
theorem card_projPlaneVertex_of_card_four {K : Type*} [Fintype K]
    (hcard : Fintype.card K = 4) : Fintype.card (ProjPlaneVertex K) = 42 := by
  rw [card_projPlaneVertex, hcard]
  decide

/-- Exactly `12` vertices are erased from $G_{(2, 4)}$ (`arxiv-OnMixedCages.tex:455,458-459`). -/
theorem card_erasedVertices {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    (erasedVertices α).card = 12 := by
  rw [erasedVertices_eq_image hcard α hα,
    Finset.card_image_of_injective _ (projPlaneGraphIso _).injective,
    ← Finset.card_image_of_injective erasedVerticesGF4 pvToFin42_injective]
  have himg : erasedVerticesGF4.image pvToFin42 =
      ({30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41} : Finset (Fin 42)) := by
    simp only [erasedVerticesGF4, Finset.image_insert, Finset.image_singleton]
    rfl
  rw [himg]
  decide

/-- The derived mixed graph `cage136` over any `4`-element field `K` has `30` vertices. -/
theorem card_cage136Vertex {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    Fintype.card (Cage136Vertex α) = 30 := by
  rw [← Fintype.card_congr (cage136VertexEquivGF4 hcard α hα), card_cage136GF4Vertex]

/-- Every directed pair in `orientedEdges α` is an actual edge of `projPlaneGraph K` on
surviving vertices. -/
theorem orientedEdges_subset_projPlaneGraph {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    ∀ p ∈ orientedEdges α,
      p.1 ∉ erasedVertices α ∧ p.2 ∉ erasedVertices α ∧ (projPlaneGraph K).Adj p.1 p.2 := by
  rintro ⟨u, v⟩ hp
  rw [orientedEdges_eq_image hcard α hα] at hp
  obtain ⟨⟨u₀, v₀⟩, hp₀, hEq⟩ := Finset.mem_image.mp hp
  rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
  obtain ⟨h1, h2, hadj⟩ := orientedEdgesGF4_subset_projPlaneGraph _ hp₀
  exact ⟨by rwa [Prod.map_fst, mem_erasedVertices_map_iff],
    by rwa [Prod.map_snd, mem_erasedVertices_map_iff],
    (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)).map_rel_iff.mpr hadj⟩

/-- Both pairs in `removedEdges α` are actual edges of `projPlaneGraph K` on surviving
vertices. -/
theorem removedEdges_subset_projPlaneGraph {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    ∀ p ∈ removedEdges α,
      p.1 ∉ erasedVertices α ∧ p.2 ∉ erasedVertices α ∧ (projPlaneGraph K).Adj p.1 p.2 := by
  rintro ⟨u, v⟩ hp
  rw [removedEdges_eq_image hcard α hα] at hp
  obtain ⟨⟨u₀, v₀⟩, hp₀, hEq⟩ := Finset.mem_image.mp hp
  rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
  obtain ⟨h1, h2, hadj⟩ := removedEdgesGF4_subset_projPlaneGraph _ hp₀
  exact ⟨by rwa [Prod.map_fst, mem_erasedVertices_map_iff],
    by rwa [Prod.map_snd, mem_erasedVertices_map_iff],
    (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)).map_rel_iff.mpr hadj⟩

/-- Every pair in `addedArcs α` connects two surviving non-adjacent vertices of `projPlaneGraph K`.
-/
theorem addedArcs_not_adj_projPlaneGraph {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    ∀ p ∈ addedArcs α,
      p.1 ∉ erasedVertices α ∧ p.2 ∉ erasedVertices α ∧ ¬ (projPlaneGraph K).Adj p.1 p.2 := by
  rintro ⟨u, v⟩ hp
  rw [addedArcs_eq_image hcard α hα] at hp
  obtain ⟨⟨u₀, v₀⟩, hp₀, hEq⟩ := Finset.mem_image.mp hp
  rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
  obtain ⟨h1, h2, hadj⟩ := addedArcsGF4_not_adj_projPlaneGraph _ hp₀
  exact ⟨by rwa [Prod.map_fst, mem_erasedVertices_map_iff],
    by rwa [Prod.map_snd, mem_erasedVertices_map_iff],
    by rwa [Prod.map_fst, Prod.map_snd,
      (projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)).map_rel_iff]⟩

/-- The added edge `addedEdge α` connects two surviving non-adjacent vertices of
`projPlaneGraph K`. -/
theorem addedEdge_not_adj_projPlaneGraph {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    (addedEdge α).1 ∉ erasedVertices α ∧ (addedEdge α).2 ∉ erasedVertices α ∧
      ¬ (projPlaneGraph K).Adj (addedEdge α).1 (addedEdge α).2 := by
  rw [addedEdge_fst_eq hcard α hα, addedEdge_snd_eq hcard α hα]
  obtain ⟨h1, h2, hadj⟩ := addedEdgeGF4_not_adj_projPlaneGraph
  exact ⟨by rwa [mem_erasedVertices_map_iff], by rwa [mem_erasedVertices_map_iff],
    by rwa [(projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)).map_rel_iff]⟩

/-- The `[1, 3; 6]`-mixed cage derived from the projective plane incidence graph `projPlaneGraph K`
by erasing `erasedVertices α`, directing `orientedEdges α`, removing `removedEdges α`, adding
`addedArcs α`, and adding the undirected edge `addedEdge α` (`arxiv-OnMixedCages.tex:457-473`). -/
def cage136 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    MixedGraph (Cage136Vertex α) where
  digon :=
    { Adj u v :=
        (((projPlaneGraph K).induce {w : ProjPlaneVertex K | w ∉ erasedVertices α}).Adj u v ∧
          (u.1, v.1) ∉ orientedEdges α ∧ (v.1, u.1) ∉ orientedEdges α ∧
          (u.1, v.1) ∉ removedEdges α ∧ (v.1, u.1) ∉ removedEdges α) ∨
        (u.1 = (addedEdge α).1 ∧ v.1 = (addedEdge α).2) ∨
        (u.1 = (addedEdge α).2 ∧ v.1 = (addedEdge α).1)
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨hadj, h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hadj.symm, h2, h1, h4, h3⟩
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun u h ↦ by
        let φ := projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)
        rcases h with ⟨hadj, _, _, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hadj.ne rfl
        · have heq : (addedEdge α).1 = (addedEdge α).2 := h1.symm.trans h2
          rw [addedEdge_fst_eq hcard α hα, addedEdge_snd_eq hcard α hα] at heq
          exact absurd (congrArg pvToFin42 (φ.injective heq)) (by decide)
        · have heq : (addedEdge α).2 = (addedEdge α).1 := h1.symm.trans h2
          rw [addedEdge_fst_eq hcard α hα, addedEdge_snd_eq hcard α hα] at heq
          exact absurd (congrArg pvToFin42 (φ.injective heq)) (by decide)⟩ }
  arc u v := (u.1, v.1) ∈ orientedEdges α ∨ (u.1, v.1) ∈ addedArcs α
  arc_asymm := fun u v huv hvu ↦ by
    let φ := projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)
    have hu : u.1 = φ (φ.symm u.1) := (φ.apply_symm_apply u.1).symm
    have hv : v.1 = φ (φ.symm v.1) := (φ.apply_symm_apply v.1).symm
    rw [hu, hv, mem_orientedEdges_map_iff, mem_addedArcs_map_iff] at huv hvu
    exact orientedEdgesGF4_union_addedArcsGF4_asymm (φ.symm u.1, φ.symm v.1)
      (Finset.mem_union.mpr huv) (Finset.mem_union.mpr hvu)
  disjoint_digon_arc := fun u v hdig harc ↦ by
    rcases hdig with ⟨hadj, ho1, _, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases harc with ho | ha
      · exact ho1 ho
      · exact (addedArcs_not_adj_projPlaneGraph hcard α hα (u.1, v.1) ha).2.2 hadj
    · have hm : ((addedEdge α).1, (addedEdge α).2) ∈ orientedEdges α ∪ addedArcs α := by
        rw [← h1, ← h2]
        exact Finset.mem_union.mpr harc
      rw [addedEdge_fst_eq hcard α hα, addedEdge_snd_eq hcard α hα, Finset.mem_union,
        mem_orientedEdges_map_iff, mem_addedArcs_map_iff] at hm
      exact addedEdgeGF4_not_mem_arcs.1 (Finset.mem_union.mpr hm)
    · have hm : ((addedEdge α).2, (addedEdge α).1) ∈ orientedEdges α ∪ addedArcs α := by
        rw [← h1, ← h2]
        exact Finset.mem_union.mpr harc
      rw [addedEdge_fst_eq hcard α hα, addedEdge_snd_eq hcard α hα, Finset.mem_union,
        mem_orientedEdges_map_iff, mem_addedArcs_map_iff] at hm
      exact addedEdgeGF4_not_mem_arcs.2 (Finset.mem_union.mpr hm)

/-- Characterization of digon (undirected edge) adjacency in `cage136 hcard α hα`. -/
@[simp]
theorem cage136_digon_adj {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0)
    (u v : Cage136Vertex α) :
    (cage136 hcard α hα).digon.Adj u v ↔
      ((projPlaneGraph K).Adj u.1 v.1 ∧
        (u.1, v.1) ∉ orientedEdges α ∧ (v.1, u.1) ∉ orientedEdges α ∧
        (u.1, v.1) ∉ removedEdges α ∧ (v.1, u.1) ∉ removedEdges α) ∨
      (u.1 = (addedEdge α).1 ∧ v.1 = (addedEdge α).2) ∨
      (u.1 = (addedEdge α).2 ∧ v.1 = (addedEdge α).1) := by
  rfl

/-- Characterization of directed arc adjacency in `cage136 hcard α hα`. -/
@[simp]
theorem cage136_arc {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0)
    (u v : Cage136Vertex α) :
    (cage136 hcard α hα).arc u v ↔ (u.1, v.1) ∈ orientedEdges α ∨ (u.1, v.1) ∈ addedArcs α := by
  rfl

/-- Decidability of digon adjacency in `cage136 hcard α hα`. -/
instance instDecidableRelCage136DigonAdj {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    DecidableRel (cage136 hcard α hα).digon.Adj :=
  fun u v ↦ decidable_of_iff _ (cage136_digon_adj hcard α hα u v).symm

/-- Decidability of directed arc adjacency in `cage136 hcard α hα`. -/
instance instDecidableRelCage136Arc {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    DecidableRel (cage136 hcard α hα).arc :=
  fun u v ↦ decidable_of_iff _ (cage136_arc hcard α hα u v).symm

/-! ### 4. Regularity, Girth, Cage Optimality, and `GaloisField 2 2` Specialization -/

private noncomputable def cage136GF4Iso {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    cage136GF4.Iso (cage136 hcard α hα) where
  toEquiv := cage136VertexEquivGF4 hcard α hα
  map_digon_iff' {u v} := by
    let φ := projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)
    change (cage136 hcard α hα).digon.Adj ⟨φ u.1, _⟩ ⟨φ v.1, _⟩ ↔ cage136GF4.digon.Adj u v
    rw [cage136_digon_adj, cage136GF4_digon_adj, φ.map_rel_iff,
      mem_orientedEdges_map_iff, mem_orientedEdges_map_iff,
      mem_removedEdges_map_iff, mem_removedEdges_map_iff,
      addedEdge_fst_eq hcard α hα, addedEdge_snd_eq hcard α hα,
      φ.injective.eq_iff, φ.injective.eq_iff, φ.injective.eq_iff, φ.injective.eq_iff]
  map_arc_iff' {u v} := by
    let φ := projPlaneGraphIso (gf4RingEquivOfAlpha hcard α hα)
    change (cage136 hcard α hα).arc ⟨φ u.1, _⟩ ⟨φ v.1, _⟩ ↔ cage136GF4.arc u v
    rw [cage136_arc, cage136GF4_arc, mem_orientedEdges_map_iff, mem_addedArcs_map_iff]

/-- `cage136 hcard α hα` is `[1, 3]`-mixed regular: every vertex has `1` in-arc, `1` out-arc, and
`3` undirected edges. -/
theorem isMixedRegular_cage136 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    (cage136 hcard α hα).IsMixedRegular 1 3 :=
  (cage136GF4Iso hcard α hα).isMixedRegular_iff.mpr isMixedRegular_cage136GF4

/-- The extended mixed girth of `cage136 hcard α hα` is `6`. -/
theorem mixedEgirth_cage136 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    (cage136 hcard α hα).mixedEgirth = (6 : ℕ∞) := by
  rw [(cage136GF4Iso hcard α hα).mixedEgirth_eq, mixedEgirth_cage136GF4]

/-- `cage136 hcard α hα` is a `[1, 3; 6]`-mixed graph. -/
theorem isMixedRegularOfGirth_cage136 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    (cage136 hcard α hα).IsMixedRegularOfGirth 1 3 6 :=
  (cage136GF4Iso hcard α hα).isMixedRegularOfGirth_iff.mpr isMixedRegularOfGirth_cage136GF4

/-- The minimum order of a `[1, 3; 6]`-mixed graph is `30`. -/
theorem mixedCageOrder_one_three_six : MixedGraph.mixedCageOrder 1 3 6 = 30 := by
  have hne : Nonempty Cage136GF4Vertex := ⟨cage136GF4EquivFin30.symm 0⟩
  refine le_antisymm ?_ ?_
  · have hle := MixedGraph.mixedCageOrder_le_card isMixedRegularOfGirth_cage136GF4
    rw [card_cage136GF4Vertex] at hle
    exact hle
  · have hex : ∃ n, MixedGraph.ExistsMixedRegularGirthOfOrder 1 3 6 n :=
      ⟨_, MixedGraph.ExistsMixedRegularGirthOfOrder.of_fintype isMixedRegularOfGirth_cage136GF4⟩
    have hlb := ahm_lower_bound (r := 3) (g := 6) hex
    rw [ahmBound_three_six] at hlb
    exact hlb

/-- `cage136 hcard α hα` is a `[1, 3; 6]`-mixed cage. -/
theorem isMixedCage_cage136 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    (cage136 hcard α hα).IsMixedCage 1 3 6 := by
  rw [MixedGraph.isMixedCage_iff]
  have hne : Nonempty (Cage136Vertex α) := ⟨cage136GF4Iso hcard α hα (cage136GF4EquivFin30.symm 0)⟩
  refine ⟨hne, isMixedRegularOfGirth_cage136 hcard α hα, fun n hn ↦ ?_⟩
  rw [card_cage136Vertex hcard α hα, ← mixedCageOrder_one_three_six]
  exact MixedGraph.mixedCageOrder_le hn

/-- Section 5, Theorem 9 (`arxiv-OnMixedCages.tex:450-606`, Gabriela Araujo-Pardo and Mirabel
Mendoza-Cadena, `arXiv:2401.14768v3`): over any `4`-element field `K` with `α ^ 2 + α + 1 = 0`,
the `[1, 3; 6]`-mixed cage of order `30` can be derived from the projective plane incidence graph
`projPlaneGraph K` via the nine-step construction `cage136 hcard α hα`. -/
theorem theorem_cage136_derived_from_projPlaneGraph {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hcard : Fintype.card K = 4) (α : K) (hα : α ^ 2 + α + 1 = 0) :
    (cage136 hcard α hα).IsMixedCage 1 3 6 ∧
    Fintype.card (Cage136Vertex α) = 30 ∧
    Fintype.card (ProjPlaneVertex K) = 42 ∧
    (erasedVertices α).card = 12 ∧
    (∀ u v : Cage136Vertex α,
      (cage136 hcard α hα).digon.Adj u v ↔
        (((projPlaneGraph K).induce {w : ProjPlaneVertex K | w ∉ erasedVertices α}).Adj u v ∧
          (u.1, v.1) ∉ orientedEdges α ∧ (v.1, u.1) ∉ orientedEdges α ∧
          (u.1, v.1) ∉ removedEdges α ∧ (v.1, u.1) ∉ removedEdges α) ∨
        (u.1 = (addedEdge α).1 ∧ v.1 = (addedEdge α).2) ∨
        (u.1 = (addedEdge α).2 ∧ v.1 = (addedEdge α).1)) ∧
    (∀ u v : Cage136Vertex α,
      (cage136 hcard α hα).arc u v ↔ (u.1, v.1) ∈ orientedEdges α ∪ addedArcs α) := by
  refine ⟨isMixedCage_cage136 hcard α hα, card_cage136Vertex hcard α hα,
    card_projPlaneVertex_of_card_four hcard, card_erasedVertices hcard α hα,
    fun u v ↦ ?_, fun u v ↦ ?_⟩
  · simp [cage136_digon_adj]
  · simp [cage136_arc, Finset.mem_union]

/-- Mathlib's `GaloisField 2 2` contains a primitive element `α` satisfying `α ^ 2 + α + 1 = 0`. -/
theorem exists_primitive_galoisField_2_2 : ∃ α : GaloisField 2 2, α ^ 2 + α + 1 = 0 := by
  have hnat : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 two_ne_zero]
    norm_num
  exact TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hnat

/-- Instantiation of Section 5, Theorem 9 directly on Mathlib's canonical finite field
`GaloisField 2 2`: there exist `α : GaloisField 2 2` with `α ^ 2 + α + 1 = 0` such that the
nine-step construction on `projPlaneGraph (GaloisField 2 2)` produces a `[1, 3; 6]`-mixed cage of
order `30`. -/
theorem theorem_cage136_derived_from_galoisField_2_2 :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    ∃ (hcard : Fintype.card (GaloisField 2 2) = 4) (α : GaloisField 2 2)
      (hα : α ^ 2 + α + 1 = 0),
      (cage136 hcard α hα).IsMixedCage 1 3 6 ∧
      Fintype.card (Cage136Vertex α) = 30 ∧
      Fintype.card (ProjPlaneVertex (GaloisField 2 2)) = 42 ∧
      (erasedVertices α).card = 12 ∧
      (∀ u v : Cage136Vertex α,
        (cage136 hcard α hα).digon.Adj u v ↔
          (((projPlaneGraph (GaloisField 2 2)).induce
              {w : ProjPlaneVertex (GaloisField 2 2) | w ∉ erasedVertices α}).Adj u v ∧
            (u.1, v.1) ∉ orientedEdges α ∧ (v.1, u.1) ∉ orientedEdges α ∧
            (u.1, v.1) ∉ removedEdges α ∧ (v.1, u.1) ∉ removedEdges α) ∨
          (u.1 = (addedEdge α).1 ∧ v.1 = (addedEdge α).2) ∨
          (u.1 = (addedEdge α).2 ∧ v.1 = (addedEdge α).1)) ∧
      (∀ u v : Cage136Vertex α,
        (cage136 hcard α hα).arc u v ↔ (u.1, v.1) ∈ orientedEdges α ∪ addedArcs α) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  obtain ⟨α, hα⟩ := exists_primitive_galoisField_2_2
  exact ⟨hcard, α, hα, theorem_cage136_derived_from_projPlaneGraph hcard α hα⟩

end Papers.arxiv_2401_14768
