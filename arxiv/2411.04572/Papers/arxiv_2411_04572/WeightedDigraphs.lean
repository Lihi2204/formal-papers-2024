module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2411_04572.DigraphComplexes

/-!
# Weighted Digraphs, Shortest-Path Filtrations, Contractions, and Edge Subdivisions

This module formalizes Section 6.2 and Appendix B.1 foundations of Chaplin, Harrington, and
Tillmann (`arXiv:2411.04572v1`) under standard Lean axioms:

1. **Filtrations & entrance times** (`ms.tex` lines 2460–2489): `DigraphFiltration`, diagrams
   `toStDgrDiagram` / `toTcDgrDiagram`, `entranceTime`, `erealDist`, `entranceTimeSupDist`, and
   `(δ + ε)` filtration interleaving bounds.
2. **Weighted digraphs, shortest-path filtrations & DAGs** (`ms.tex` lines 2494–2522):
   `WeightedDigraph`, `WeightedWalk`, `shortestPathDigraph`, `shortestPathFiltration`,
   `WeightedDigraph.IsDAG`, and `IsDAG.isOriented_shortestPathDigraph`.
3. **Quasimetric, contractions, loop-erasure & path-collapsing maps** (`ms.tex` lines 3130–3155 &
   3244): `shortestPathDist`, `IsContraction`, `WeightedWalk.exists_nodup_le_length`,
   `IsContraction.isWeakDigraphMap_shortestPathDigraph`, and `IsPathCollapsing`.
4. **Edge subdivisions** (`ms.tex` lines 2525–2648): `SimplexInterior`, `DirEdge`,
   `EdgeSubdivision`, `SubdivVertex`, `WeightedDigraph.subdivide` (`O^s_S G`),
   `subdivide_isDAG_iff`, `subdivIncl`, `subdivRound`, and `subdivHalf`.

## Formalization Notes

- Appendix B.1, Definition B.1 (`arXiv:2411.04572v1`, `ms.tex` line 3143): on infinite `V(H)`, an
  infimum `d_H(f i, f j) ≤ t` need not be attained by a walk; `[Finite V₂]` ensures attainment via
  loop erasure (`IsContraction.isWeakDigraphMap_shortestPathDigraph`).
- Appendix B.1, Definitions B.2–B.3 (`arXiv:2411.04572v1`, `ms.tex` lines 3146 & 3154): omitting
  `i ≠ k` in `i ⇝ j ⇝ k` causes `id` on `compassDigraph`
  (`exists_transGen_id_eq_ne_compassDigraph`) to fail path-collapsing on `E ⇝ W ⇝ E`; requiring
  `i ≠ k` in `IsPathCollapsing` preserves all downstream implications while ensuring `id`/`comp`.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory PaperLib PaperLib.CategoryTheory Relation
open scoped NNReal ENNReal

universe u v w

/-! ### Filtrations of simple digraphs and entrance times -/

section Filtrations
variable {V : Type u}

/-- A filtration of simple (`IsLoopless`) digraphs on a fixed vertex type `V`, indexed by `ℝ`. -/
@[ext] structure DigraphFiltration (V : Type u) where
  /-- Underlying simple digraph at filtration parameter `t : ℝ`. -/
  digraph : ℝ → Digraph V
  /-- Absence of self-loops at each filtration parameter `t`. -/
  isLoopless : ∀ t : ℝ, (digraph t).IsLoopless
  /-- Monotonicity of edge sets with respect to `t`. -/
  mono : Monotone digraph

namespace DigraphFiltration
/-- View a filtration of simple digraphs as a functor `(ℝ, ≤) ⥤ StDgr`. -/
@[expose] def toStDgrDiagram (F : DigraphFiltration V) :
    CategoryTheory.Preorder.Diagram ℝ StDgr.{u} where
  obj t := ⟨V, F.digraph t, F.isLoopless t⟩
  map h := ⟨id, fun _ _ hadj ↦ F.mono h.le hadj⟩
@[simp, grind =] theorem toStDgrDiagram_obj_digraph (F : DigraphFiltration V) (t : ℝ) :
    (F.toStDgrDiagram.obj t).digraph = F.digraph t := rfl
@[simp, grind =] theorem toStDgrDiagram_map_toFun (F : DigraphFiltration V) {s t : ℝ}
    (h : s ⟶ t) : (F.toStDgrDiagram.map h).toFun = id := rfl
/-- View a filtration of simple digraphs as a functor `(ℝ, ≤) ⥤ TcDgr`. -/
@[expose] def toTcDgrDiagram (F : DigraphFiltration V) :
    CategoryTheory.Preorder.Diagram ℝ TcDgr.{u} :=
  F.toStDgrDiagram ⋙ stDgrToTcDgr.{u}
/-- Restriction of `toStDgrDiagram` to nonnegative filtration parameters `ℝ≥0`. -/
@[expose] def toNNRealStDgrDiagram (F : DigraphFiltration V) :
    CategoryTheory.Preorder.Diagram ℝ≥0 StDgr.{u} :=
  Monotone.functor (fun ⦃_ _ : ℝ≥0⦄ h ↦ Subtype.coe_le_coe.mpr h) ⋙ F.toStDgrDiagram
/-- Restriction of `toTcDgrDiagram` to nonnegative filtration parameters `ℝ≥0`. -/
@[expose] def toNNRealTcDgrDiagram (F : DigraphFiltration V) :
    CategoryTheory.Preorder.Diagram ℝ≥0 TcDgr.{u} :=
  F.toNNRealStDgrDiagram ⋙ stDgrToTcDgr.{u}
/-- The entrance time `ET(F)(v, w) ∈ [-∞, +∞]` at which the directed edge `(v, w)` enters `F`. -/
noncomputable def entranceTime (F : DigraphFiltration V) (v w : V) : EReal :=
  sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | (F.digraph t).Adj v w})
/-- If `(v, w)` is an edge of `F.digraph t`, then its entrance time is at most `t`. -/
theorem entranceTime_le_of_adj (F : DigraphFiltration V) {v w : V} {t : ℝ}
    (h : (F.digraph t).Adj v w) : F.entranceTime v w ≤ (t : EReal) := sInf_le ⟨t, h, rfl⟩
/-- If `F.entranceTime v w < t`, then `(v, w)` is already an edge of `F.digraph t`. -/
theorem adj_of_entranceTime_lt (F : DigraphFiltration V) {v w : V} {t : ℝ}
    (h : F.entranceTime v w < (t : EReal)) : (F.digraph t).Adj v w := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hst⟩ := sInf_lt_iff.mp h
  exact F.mono (EReal.coe_lt_coe_iff.mp hst).le hs
/-- Self-pairs never appear in a loopless filtration, so their entrance time is `⊤`. -/
@[simp] theorem entranceTime_self (F : DigraphFiltration V) (v : V) : F.entranceTime v v = ⊤ := by
  have hemp : {t : ℝ | (F.digraph t).Adj v v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ht ↦ F.isLoopless t v ht
  simp [entranceTime, hemp]
end DigraphFiltration

/-- Extended distance on `EReal` in `ℝ≥0∞`: `ENNReal.ofReal |a - b|` on finite reals, `0` on
`(⊤, ⊤)` and `(⊥, ⊥)`, and `⊤` otherwise. -/
@[expose] noncomputable def erealDist (x y : EReal) : ℝ≥0∞ :=
  EReal.rec (EReal.rec 0 (fun _ ↦ ⊤) ⊤) (fun a ↦ EReal.rec ⊤ (fun b ↦ ENNReal.ofReal |a - b|) ⊤)
    (EReal.rec ⊤ (fun _ ↦ ⊤) 0) x y
@[simp, grind =] theorem erealDist_coe_coe (a b : ℝ) :
    erealDist (a : EReal) (b : EReal) = ENNReal.ofReal |a - b| := rfl
@[simp, grind =] theorem erealDist_top_top : erealDist ⊤ ⊤ = 0 := rfl
@[simp, grind =] theorem erealDist_bot_bot : erealDist ⊥ ⊥ = 0 := rfl
/-- Reflexivity of `erealDist`. -/
@[simp] theorem erealDist_self (x : EReal) : erealDist x x = 0 := by
  induction x <;> simp [erealDist]
/-- Symmetry of `erealDist`. -/
theorem erealDist_comm (x y : EReal) : erealDist x y = erealDist y x := by
  induction x <;> induction y <;> simp [erealDist, abs_sub_comm]
/-- Triangle inequality for `erealDist`. -/
theorem erealDist_triangle (x y z : EReal) : erealDist x z ≤ erealDist x y + erealDist y z := by
  induction x <;> induction y <;> induction z <;>
    first | (simp [erealDist]; done) | simp only [erealDist_coe_coe]
  exact (ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)).trans_eq
    (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
/-- Supremum entrance-time distance `‖ET(F₁) - ET(F₂)‖_∞` between digraph filtrations on `V`. -/
noncomputable def entranceTimeSupDist (F₁ F₂ : DigraphFiltration V) : ℝ≥0∞ :=
  ⨆ p : V × V, erealDist (F₁.entranceTime p.1 p.2) (F₂.entranceTime p.1 p.2)
@[simp] theorem entranceTimeSupDist_self (F : DigraphFiltration V) :
    entranceTimeSupDist F F = 0 := by let _ := F.digraph; simp [entranceTimeSupDist]
theorem entranceTimeSupDist_comm (F₁ F₂ : DigraphFiltration V) :
    entranceTimeSupDist F₁ F₂ = entranceTimeSupDist F₂ F₁ := by
  simp only [entranceTimeSupDist, erealDist_comm]
theorem entranceTimeSupDist_triangle (F₁ F₂ F₃ : DigraphFiltration V) :
    entranceTimeSupDist F₁ F₃ ≤ entranceTimeSupDist F₁ F₂ + entranceTimeSupDist F₂ F₃ :=
  iSup_le fun p ↦ (erealDist_triangle _ (F₂.entranceTime p.1 p.2) _).trans
    (add_le_add (le_iSup_of_le p le_rfl) (le_iSup_of_le p le_rfl))
/-- Forward inclusion bound from `entranceTimeSupDist F₁ F₂ ≤ δ`: for every `ε > 0` and `t : ℝ`,
`F₁.digraph t ≤ F₂.digraph (t + (δ + ε))`. -/
theorem digraph_le_shift_of_entranceTimeSupDist_le {F₁ F₂ : DigraphFiltration V} {δ ε : ℝ≥0}
    (hδ : entranceTimeSupDist F₁ F₂ ≤ (δ : ℝ≥0∞)) (hε : 0 < ε) (t : ℝ) :
    F₁.digraph t ≤ F₂.digraph (t + ((δ + ε : ℝ≥0) : ℝ)) := by
  intro u v huv
  have hle : F₁.entranceTime u v ≤ (t : EReal) := F₁.entranceTime_le_of_adj huv
  have hdist : erealDist (F₁.entranceTime u v) (F₂.entranceTime u v) ≤ (δ : ℝ≥0∞) :=
    (le_iSup_of_le (u, v) le_rfl).trans hδ
  apply F₂.adj_of_entranceTime_lt
  generalize F₁.entranceTime u v = x at hle hdist; generalize F₂.entranceTime u v = y at hdist
  induction x generalizing y with
  | bot =>
    induction y with
    | bot => exact EReal.bot_lt_coe _
    | _ => exact absurd hdist (by simp [erealDist])
  | coe a =>
    have hat : a ≤ t := EReal.coe_le_coe_iff.mp hle
    induction y with
    | bot | top => exact absurd hdist (by simp [erealDist])
    | coe b =>
      have hab : |a - b| ≤ (δ : ℝ) := (ENNReal.ofReal_le_ofReal_iff δ.coe_nonneg).mp
        (by simpa [ENNReal.ofReal_coe_nnreal] using hdist)
      have hba : b - a ≤ (δ : ℝ) := (le_abs_self (b - a)).trans (abs_sub_comm a b ▸ hab)
      exact EReal.coe_lt_coe_iff.mpr <| calc
        b = a + (b - a) := (add_sub_cancel a b).symm
        _ ≤ t + (δ : ℝ) := add_le_add hat hba
        _ < t + (δ : ℝ) + (ε : ℝ) := lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)
        _ = t + ((δ + ε : ℝ≥0) : ℝ) := by push_cast; rw [add_assoc]
  | top => exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top t)
/-- Symmetric `(δ + ε)` filtration inclusions from `entranceTimeSupDist F₁ F₂ ≤ δ`. -/
theorem interleaving_le_of_entranceTimeSupDist_le {F₁ F₂ : DigraphFiltration V} {δ ε : ℝ≥0}
    (hδ : entranceTimeSupDist F₁ F₂ ≤ (δ : ℝ≥0∞)) (hε : 0 < ε) (t : ℝ) :
    F₁.digraph t ≤ F₂.digraph (t + ((δ + ε : ℝ≥0) : ℝ)) ∧
      F₂.digraph t ≤ F₁.digraph (t + ((δ + ε : ℝ≥0) : ℝ)) :=
  ⟨digraph_le_shift_of_entranceTimeSupDist_le hδ hε t,
    digraph_le_shift_of_entranceTimeSupDist_le (entranceTimeSupDist_comm F₁ F₂ ▸ hδ) hε t⟩
end Filtrations

/-! ### Weighted digraphs, walks, shortest-path filtrations, and DAGs -/

section WeightedDigraphs
/-- A simple directed graph equipped with strictly positive real edge weights. -/
structure WeightedDigraph (V : Type u) where
  /-- Underlying directed graph on `V`. -/
  digraph : Digraph V
  /-- Absence of self-loops (`simple` digraph assumption). -/
  isLoopless : digraph.IsLoopless
  /-- Strictly positive real weight of each directed edge. -/
  weight : ∀ {u v : V}, digraph.Adj u v → ℝ
  /-- Positivity of every edge weight. -/
  weight_pos : ∀ {u v : V} (h : digraph.Adj u v), 0 < weight h
/-- Nonnegativity of every edge weight in a `WeightedDigraph`. -/
theorem WeightedDigraph.weight_nonneg {V : Type u} (G : WeightedDigraph V) {u v : V}
    (h : G.digraph.Adj u v) : 0 ≤ G.weight h := (G.weight_pos h).le
/-- Directed walks in a weighted digraph `G`. -/
inductive WeightedWalk {V : Type u} (G : WeightedDigraph V) : V → V → Type u
  /-- Trivial zero-edge walk at `v`. -/
  | nil {v : V} : WeightedWalk G v v
  /-- Prepend a directed edge `u → v` to a walk `v ⇝ w`. -/
  | cons {u v w : V} (h : G.digraph.Adj u v) (p : WeightedWalk G v w) : WeightedWalk G u w

namespace WeightedWalk
variable {V : Type u} {G : WeightedDigraph V}
/-- Single-edge walk associated to `h : G.digraph.Adj u v`. -/
def single {u v : V} (h : G.digraph.Adj u v) : WeightedWalk G u v := .cons h .nil
/-- Total weighted length of a directed walk `p`. -/
@[expose] def length : ∀ {u v : V}, WeightedWalk G u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons h p => G.weight h + p.length
@[simp, grind =] theorem length_nil {v : V} : (.nil : WeightedWalk G v v).length = 0 := rfl
@[simp, grind =] theorem length_cons {u v w : V} (h : G.digraph.Adj u v)
    (p : WeightedWalk G v w) : (WeightedWalk.cons h p).length = G.weight h + p.length := rfl
@[simp, grind =] theorem length_single {u v : V} (h : G.digraph.Adj u v) :
    (single h).length = G.weight h := add_zero _
/-- Predicate asserting that a `WeightedWalk` traverses at least one edge. -/
@[expose] def IsNonempty : ∀ {u v : V}, WeightedWalk G u v → Prop
  | _, _, .nil => False
  | _, _, .cons _ _ => True
@[simp] theorem not_isNonempty_nil {v : V} : ¬ (.nil : WeightedWalk G v v).IsNonempty := id
@[simp] theorem isNonempty_cons {u v w : V} (h : G.digraph.Adj u v) (p : WeightedWalk G v w) :
    (WeightedWalk.cons h p).IsNonempty := trivial
/-- Every walk between distinct vertices traverses at least one edge. -/
theorem isNonempty_of_ne {u v : V} (hne : u ≠ v) (p : WeightedWalk G u v) : p.IsNonempty := by
  cases p with | nil => exact absurd rfl hne | cons _ _ => trivial
/-- Every `WeightedWalk` has nonnegative weighted length. -/
theorem length_nonneg {u v : V} (p : WeightedWalk G u v) : 0 ≤ p.length := by
  induction p with | nil => exact le_rfl | cons h _ ih => exact add_nonneg (G.weight_nonneg h) ih
/-- Every nonempty `WeightedWalk` has strictly positive weighted length. -/
theorem IsNonempty.length_pos {u v : V} {p : WeightedWalk G u v} (hp : p.IsNonempty) :
    0 < p.length := by
  cases p with
  | nil => exact hp.elim
  | cons h q => exact add_pos_of_pos_of_nonneg (G.weight_pos h) q.length_nonneg
/-- Every walk between distinct vertices has strictly positive weighted length. -/
theorem length_pos_of_ne {u v : V} (hne : u ≠ v) (p : WeightedWalk G u v) : 0 < p.length :=
  (isNonempty_of_ne hne p).length_pos
/-- Concatenation of directed walks. -/
@[expose] def append : ∀ {u v w : V}, WeightedWalk G u v → WeightedWalk G v w → WeightedWalk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)
@[simp, grind =] theorem length_append {u v w : V} (p : WeightedWalk G u v)
    (q : WeightedWalk G v w) : (p.append q).length = p.length + q.length := by
  induction p with | nil => simp [append] | cons h p ih => simp [append, ih, add_assoc]
/-- Existence of a `WeightedWalk` from `u` to `v` coincides with `ReflTransGen G.digraph.Adj`. -/
theorem nonempty_iff_reflTransGen {u v : V} :
    Nonempty (WeightedWalk G u v) ↔ ReflTransGen G.digraph.Adj u v := by
  constructor
  · rintro ⟨p⟩; induction p with | nil => exact .refl | cons h _ ih => exact .head h ih
  · intro h; induction h with
    | refl => exact ⟨.nil⟩
    | tail _ hadj ih => obtain ⟨p⟩ := ih; exact ⟨p.append (single hadj)⟩
/-- Existence of a nonempty `WeightedWalk` coincides with `TransGen G.digraph.Adj`. -/
theorem exists_isNonempty_iff_transGen {u v : V} :
    (∃ p : WeightedWalk G u v, p.IsNonempty) ↔ TransGen G.digraph.Adj u v := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases p with | nil => exact hp.elim | cons h q =>
      exact TransGen.head' h (nonempty_iff_reflTransGen.mp ⟨q⟩)
  · obtain ⟨w, huw, hwv⟩ := TransGen.head'_iff.mp h
    obtain ⟨q⟩ := nonempty_iff_reflTransGen.mpr hwv; exact ⟨.cons huw q, trivial⟩
/-- Ordered list of visited vertices of a `WeightedWalk`, starting at `u` and ending at `v`. -/
@[expose] def vertices : ∀ {u v : V}, WeightedWalk G u v → List V
  | _, v, .nil => [v]
  | u, _, .cons _ p => u :: p.vertices
theorem vertices_eq_cons :
    ∀ {u v : V} (p : WeightedWalk G u v), ∃ tl : List V, p.vertices = u :: tl
  | _, _, .nil => ⟨[], rfl⟩
  | _, _, .cons _ p => ⟨p.vertices, rfl⟩
/-- Two `WeightedWalk`s with identical vertex lists are equal. -/
theorem vertices_injective {u v : V} :
    Function.Injective (vertices (G := G) (u := u) (v := v)) := by
  intro p₁ p₂ h; induction p₁ with
  | nil => cases p₂ with
    | nil => rfl
    | cons _ q₂ => obtain ⟨tl, htl⟩ := vertices_eq_cons q₂; simp [vertices, htl] at h
  | @cons u w₁ _ _ q₁ ih => cases p₂ with
    | nil => obtain ⟨tl, htl⟩ := vertices_eq_cons q₁; simp [vertices, htl] at h
    | @cons _ w₂ _ _ q₂ =>
      obtain ⟨tl₁, htl₁⟩ := vertices_eq_cons q₁; obtain ⟨tl₂, htl₂⟩ := vertices_eq_cons q₂
      obtain ⟨rfl, htl⟩ := List.cons.inj (by simpa [vertices, htl₁, htl₂] using h)
      cases ih (htl₁.trans ((congrArg (w₁ :: ·) htl).trans htl₂.symm)); rfl
/-- Suffix of a walk starting from an interior visited vertex `x ∈ q.vertices`. -/
private noncomputable def dropUntil :
    ∀ {a b : V} (q : WeightedWalk G a b) (x : V), x ∈ q.vertices →
      {r : WeightedWalk G x b // r.vertices.Sublist q.vertices ∧ r.length ≤ q.length}
  | _, b, .nil, x, hx =>
    have hxb : x = b := by simpa [vertices] using hx
    ⟨hxb ▸ .nil, by subst hxb; exact .refl _, by subst hxb; exact le_rfl⟩
  | a, _, .cons h q₁, x, hx => by
    classical
    exact if hxa : x = a then
      ⟨hxa ▸ .cons h q₁, by subst hxa; exact .refl _, by subst hxa; exact le_rfl⟩
    else
      let ⟨r, hsub, hlen⟩ := dropUntil q₁ x ((List.mem_cons.mp hx).resolve_left hxa)
      ⟨r, hsub.cons _, hlen.trans (le_add_of_nonneg_left (G.weight_nonneg h))⟩
/-- **Loop erasure**: every `WeightedWalk` can be shortened to a `Nodup` walk of no greater
length. -/
theorem exists_nodup_le_length {u v : V} (p : WeightedWalk G u v) :
    ∃ q : WeightedWalk G u v, q.vertices.Nodup ∧ q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, List.nodup_singleton _, le_rfl⟩
  | @cons u _ _ h _ ih =>
    obtain ⟨q', hnodup, hlen⟩ := ih
    by_cases hu : u ∈ q'.vertices
    · obtain ⟨r, hsub, hrlen⟩ := dropUntil q' u hu
      exact ⟨r, hnodup.sublist hsub,
        hrlen.trans (hlen.trans (le_add_of_nonneg_left (G.weight_nonneg h)))⟩
    · exact ⟨.cons h q', List.nodup_cons.mpr ⟨hu, hnodup⟩, add_le_add_right hlen (G.weight h)⟩
end WeightedWalk

namespace WeightedDigraph
variable {V : Type u}
/-- Shortest-path digraph `SP(G)_t` at threshold `t : ℝ`, with a directed edge `i → j` (`i ≠ j`)
whenever there is a walk `p : i ⇝ j` of weighted length `p.length ≤ t`. -/
@[expose] def shortestPathDigraph (G : WeightedDigraph V) (t : ℝ) : Digraph V where
  Adj i j := i ≠ j ∧ ∃ p : WeightedWalk G i j, p.length ≤ t
@[simp, grind =] theorem shortestPathDigraph_adj (G : WeightedDigraph V) (t : ℝ) (i j : V) :
    (G.shortestPathDigraph t).Adj i j ↔ i ≠ j ∧ ∃ p : WeightedWalk G i j, p.length ≤ t := .rfl
/-- `G.shortestPathDigraph t` is loopless for every `t : ℝ`. -/
theorem isLoopless_shortestPathDigraph (G : WeightedDigraph V) (t : ℝ) :
    (G.shortestPathDigraph t).IsLoopless := fun _ (h : (G.shortestPathDigraph t).Adj _ _) ↦ h.1 rfl
/-- At thresholds `t ≤ 0`, `G.shortestPathDigraph t` has no edges. -/
theorem shortestPathDigraph_eq_bot_of_nonpos (G : WeightedDigraph V) {t : ℝ} (ht : t ≤ 0) :
    G.shortestPathDigraph t = ⊥ := by
  ext i j
  simp only [WeightedDigraph.shortestPathDigraph_adj G, Digraph.bot_adj, iff_false, not_and,
    not_exists]
  exact fun hne p hpt ↦ not_lt_of_ge (hpt.trans ht) (WeightedWalk.length_pos_of_ne hne p)
@[simp] theorem shortestPathDigraph_zero (G : WeightedDigraph V) : G.shortestPathDigraph 0 = ⊥ :=
  G.shortestPathDigraph_eq_bot_of_nonpos le_rfl
/-- Monotonicity of `G.shortestPathDigraph` in the threshold `t : ℝ`. -/
theorem monotone_shortestPathDigraph (G : WeightedDigraph V) : Monotone G.shortestPathDigraph :=
  fun _ _ hst _ _ ⟨hne, p, hp⟩ ↦ ⟨hne, p, hp.trans hst⟩
/-- Bundled shortest-path filtration `SP(G)` of a weighted digraph `G`. -/
@[expose] def shortestPathFiltration (G : WeightedDigraph V) : DigraphFiltration V where
  digraph := G.shortestPathDigraph
  isLoopless := G.isLoopless_shortestPathDigraph
  mono := G.monotone_shortestPathDigraph
@[simp, grind =] theorem shortestPathFiltration_digraph (G : WeightedDigraph V) (t : ℝ) :
    (G.shortestPathFiltration).digraph t = G.shortestPathDigraph t := rfl
/-- A weighted digraph `G` is a directed acyclic graph (DAG) if `G.digraph` is acyclic. -/
@[expose] def IsDAG (G : WeightedDigraph V) : Prop := G.digraph.IsAcyclic
lemma isDAG_def (G : WeightedDigraph V) : G.IsDAG = G.digraph.IsAcyclic := rfl
@[grind =] theorem isDAG_iff {G : WeightedDigraph V} : G.IsDAG ↔ G.digraph.IsAcyclic := .rfl
/-- `G` is a DAG iff no vertex admits a nonempty weighted walk back to itself. -/
theorem isDAG_iff_forall_not_isNonempty_self {G : WeightedDigraph V} :
    G.IsDAG ↔ ∀ v : V, ¬ ∃ p : WeightedWalk G v v, p.IsNonempty := by
  simp only [isDAG_iff, Digraph.isAcyclic_iff, WeightedWalk.exists_isNonempty_iff_transGen]
/-- `G` is a DAG iff nonempty reachability by weighted walks is asymmetric. -/
theorem isDAG_iff_asymmetric_isNonempty {G : WeightedDigraph V} :
    G.IsDAG ↔ ∀ v₀ v₁ : V, (∃ p : WeightedWalk G v₀ v₁, p.IsNonempty) →
      ¬ ∃ q : WeightedWalk G v₁ v₀, q.IsNonempty := by
  simp only [isDAG_iff, Digraph.isAcyclic_iff, WeightedWalk.exists_isNonempty_iff_transGen]
  exact ⟨fun h v₀ _ h01 h10 ↦ h v₀ (h01.trans h10), fun h v hvv ↦ h v v hvv hvv⟩

/-- For every weighted DAG `G` and `t : ℝ`, `G.shortestPathDigraph t` is acyclic. -/
theorem IsDAG.isAcyclic_shortestPathDigraph {G : WeightedDigraph V} (hG : G.IsDAG) (t : ℝ) :
    (G.shortestPathDigraph t).IsAcyclic := by
  have hstep : ∀ {x y : V}, (G.shortestPathDigraph t).Adj x y → TransGen G.digraph.Adj x y :=
    fun ⟨hne, p, _⟩ ↦ WeightedWalk.exists_isNonempty_iff_transGen.mp
      ⟨p, WeightedWalk.isNonempty_of_ne hne p⟩
  have hlift : ∀ {u v : V}, TransGen (G.shortestPathDigraph t).Adj u v →
      TransGen G.digraph.Adj u v := fun h ↦ by
    induction h with | single hxy => exact hstep hxy | tail _ hyz ih => exact ih.trans (hstep hyz)
  exact fun v hv ↦ hG v (hlift hv)
/-- For every weighted DAG `G` and `t : ℝ`, `G.shortestPathDigraph t` is oriented. -/
theorem IsDAG.isOriented_shortestPathDigraph {G : WeightedDigraph V} (hG : G.IsDAG) (t : ℝ) :
    (G.shortestPathDigraph t).IsOriented := (hG.isAcyclic_shortestPathDigraph t).isOriented
end WeightedDigraph
end WeightedDigraphs

/-! ### Quasimetric, contractions, loop-erasure attainment, and path-collapsing maps -/

section QuasimetricAndPathCollapsing
namespace WeightedDigraph
variable {V : Type u}
/-- Extended shortest-path quasimetric `d_G(i, j) ∈ [0, ∞]` on `V`. -/
@[expose] noncomputable def shortestPathDist (G : WeightedDigraph V) (i j : V) : ℝ≥0∞ :=
  ⨅ p : WeightedWalk G i j, ENNReal.ofReal p.length
theorem shortestPathDist_le_of_walk (G : WeightedDigraph V) {i j : V} (p : WeightedWalk G i j) :
    G.shortestPathDist i j ≤ ENNReal.ofReal p.length :=
  iInf_le (fun q : WeightedWalk G i j ↦ ENNReal.ofReal q.length) p
/-- Zero self-distance of the shortest-path quasimetric. -/
@[simp] theorem shortestPathDist_self (G : WeightedDigraph V) (i : V) :
    G.shortestPathDist i i = 0 :=
  le_zero_iff.mp (by simpa using G.shortestPathDist_le_of_walk (.nil : WeightedWalk G i i))
/-- Triangle inequality for `shortestPathDist`. -/
theorem shortestPathDist_triangle (G : WeightedDigraph V) (i j k : V) :
    G.shortestPathDist i k ≤ G.shortestPathDist i j + G.shortestPathDist j k := by
  by_cases hij : G.shortestPathDist i j = ⊤; · simp [hij]
  by_cases hjk : G.shortestPathDist j k = ⊤; · simp [hjk]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hpos : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
  let δ : ℝ≥0 := ⟨(ε : ℝ) / 2, hpos.le⟩
  have hδ : (δ : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr fun h0 ↦ hpos.ne' (congrArg NNReal.toReal h0)
  have hd : δ + δ = ε := Subtype.ext (add_halves (ε : ℝ))
  have hsum : (δ : ℝ≥0∞) + (δ : ℝ≥0∞) = (ε : ℝ≥0∞) := by rw [← ENNReal.coe_add, hd]
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hij hδ)
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hjk hδ)
  calc G.shortestPathDist i k
      ≤ ENNReal.ofReal (p.append q).length := G.shortestPathDist_le_of_walk (p.append q)
    _ = ENNReal.ofReal p.length + ENNReal.ofReal q.length := by
        rw [WeightedWalk.length_append, ENNReal.ofReal_add p.length_nonneg q.length_nonneg]
    _ ≤ (G.shortestPathDist i j + δ) + (G.shortestPathDist j k + δ) := add_le_add hp.le hq.le
    _ = G.shortestPathDist i j + G.shortestPathDist j k + ε := by rw [add_add_add_comm, hsum]
/-- On a finite vertex type `V`, vertex-simple (`Nodup`) weighted walks from `u` to `v` form a
finite type. -/
instance instFiniteNodupWeightedWalk [Finite V] (G : WeightedDigraph V) (u v : V) :
    Finite {q : WeightedWalk G u v // q.vertices.Nodup} := by
  cases nonempty_fintype V
  refine Finite.of_injective (fun q (i : Fin (Fintype.card V)) ↦ q.1.vertices[i.1]?)
    fun q₁ q₂ h ↦ Subtype.ext (WeightedWalk.vertices_injective (List.ext_getElem? fun n ↦ ?_))
  by_cases hn : n < Fintype.card V
  · exact congrFun h ⟨n, hn⟩
  · rw [List.getElem?_eq_none (q₁.2.length_le_card.trans (le_of_not_gt hn)),
      List.getElem?_eq_none (q₂.2.length_le_card.trans (le_of_not_gt hn))]
/-- On a finite vertex type `V`, every finite `G.shortestPathDist u v < ⊤` is attained by a
vertex-simple `WeightedWalk`. -/
theorem exists_walk_length_eq_shortestPathDist [Finite V] (G : WeightedDigraph V) {u v : V}
    (h : G.shortestPathDist u v < ⊤) :
    ∃ q : WeightedWalk G u v,
      q.vertices.Nodup ∧ ENNReal.ofReal q.length = G.shortestPathDist u v := by
  let S := {q : WeightedWalk G u v // q.vertices.Nodup}; cases nonempty_fintype S
  obtain ⟨p₀, -⟩ := iInf_lt_iff.mp h; obtain ⟨q₀, hq₀, _⟩ := p₀.exists_nodup_le_length
  obtain ⟨qmin, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset S)
    (fun q : S ↦ q.1.length) ⟨⟨q₀, hq₀⟩, Finset.mem_univ _⟩
  refine ⟨qmin.1, qmin.2, le_antisymm (le_iInf fun p ↦ ?_) (G.shortestPathDist_le_of_walk qmin.1)⟩
  obtain ⟨q, hnodup, hqp⟩ := p.exists_nodup_le_length
  exact ENNReal.ofReal_le_ofReal ((hmin ⟨q, hnodup⟩ (Finset.mem_univ _)).trans hqp)
end WeightedDigraph

variable {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
/-- A vertex map `f : V₁ → V₂` between weighted digraphs is a contraction if it does not increase
the shortest-path quasimetric. -/
@[expose] def IsContraction (G : WeightedDigraph V₁) (H : WeightedDigraph V₂)
    (f : V₁ → V₂) : Prop :=
  ∀ i j : V₁, H.shortestPathDist (f i) (f j) ≤ G.shortestPathDist i j
@[simp] theorem isContraction_id (G : WeightedDigraph V₁) : IsContraction G G id :=
  fun i j ↦ le_refl (G.shortestPathDist i j)
theorem IsContraction.comp {G₁ : WeightedDigraph V₁} {G₂ : WeightedDigraph V₂}
    {G₃ : WeightedDigraph V₃} {g : V₂ → V₃} {f : V₁ → V₂} (hg : IsContraction G₂ G₃ g)
    (hf : IsContraction G₁ G₂ f) : IsContraction G₁ G₃ (g ∘ f) :=
  fun i j ↦ (hg (f i) (f j)).trans (hf i j)
/-- Into a finite weighted digraph `H`, every contraction `f : G → H` induces a weak digraph map
`G.shortestPathDigraph t → H.shortestPathDigraph t` at every threshold `t : ℝ`. -/
theorem IsContraction.isWeakDigraphMap_shortestPathDigraph [Finite V₂] {G : WeightedDigraph V₁}
    {H : WeightedDigraph V₂} {f : V₁ → V₂} (hf : IsContraction G H f) (t : ℝ) :
    IsWeakDigraphMap (G.shortestPathDigraph t) (H.shortestPathDigraph t) f := by
  rintro i j ⟨_, p, hpt⟩
  by_cases hfij : f i = f j
  · exact .inl hfij
  · have hlt : H.shortestPathDist (f i) (f j) < ⊤ :=
      lt_of_le_of_lt ((hf i j).trans (G.shortestPathDist_le_of_walk p)) ENNReal.ofReal_lt_top
    obtain ⟨q, -, hq⟩ := H.exists_walk_length_eq_shortestPathDist hlt
    have hqle := hq.trans_le ((hf i j).trans (G.shortestPathDist_le_of_walk p))
    exact .inr ⟨hfij, q, ((ENNReal.ofReal_le_ofReal_iff p.length_nonneg).mp hqle).trans hpt⟩
/-- Weak digraph maps preserve reflexive-transitive directed reachability. -/
theorem IsWeakDigraphMap.reflTransGen {G : Digraph V₁} {H : Digraph V₂} {f : V₁ → V₂}
    (hf : IsWeakDigraphMap G H f) {u v : V₁} (h : ReflTransGen G.Adj u v) :
    ReflTransGen H.Adj (f u) (f v) := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact (hf hadj).elim (fun heq ↦ heq ▸ ih) ih.tail
/-- A weak digraph map `f : G → H` is path-collapsing if whenever `i ≠ k`, `i ⇝ j ⇝ k` in `G`, and
`f i = f k`, we have `f i = f j ∧ f j = f k`. -/
@[expose] def IsPathCollapsing (G : Digraph V₁) (H : Digraph V₂) (f : V₁ → V₂) : Prop :=
  IsWeakDigraphMap G H f ∧
    ∀ ⦃i j k : V₁⦄, i ≠ k → ReflTransGen G.Adj i j → ReflTransGen G.Adj j k →
      f i = f k → f i = f j ∧ f j = f k
/-- Equivalence of `IsPathCollapsing` with the formulation over nonempty directed paths. -/
@[grind =] theorem isPathCollapsing_iff_transGen {G : Digraph V₁} {H : Digraph V₂} {f : V₁ → V₂} :
    IsPathCollapsing G H f ↔
      IsWeakDigraphMap G H f ∧
        ∀ ⦃i j k : V₁⦄, i ≠ k → TransGen G.Adj i j → TransGen G.Adj j k →
          f i = f k → f i = f j ∧ f j = f k := by
  refine and_congr_right' ⟨fun h i j k hne hij hjk hik ↦
    h hne hij.to_reflTransGen hjk.to_reflTransGen hik, fun h i j k hne hij hjk hik ↦ ?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hij with rfl | hij'; · exact ⟨rfl, hik⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hjk with rfl | hjk'; · exact ⟨hik, rfl⟩
  exact h hne hij' hjk' hik
/-- On `compassDigraph`, `id` has nonempty paths `E ⇝ W ⇝ E` with `id E = id E` and `id E ≠ id W`,
witnessing why `i ≠ k` is needed in `IsPathCollapsing`. -/
theorem exists_transGen_id_eq_ne_compassDigraph :
    TransGen compassDigraph.Adj .E .W ∧ TransGen compassDigraph.Adj .W .E ∧
      (id CompassVertex.E : CompassVertex) = id CompassVertex.E ∧
      (id CompassVertex.E : CompassVertex) ≠ id CompassVertex.W :=
  ⟨.single (by simp), .single (by simp), rfl, by decide⟩
/-- Every injective weak digraph map is path-collapsing. -/
theorem IsWeakDigraphMap.isPathCollapsing_of_injective {G : Digraph V₁} {H : Digraph V₂}
    {f : V₁ → V₂} (hf : IsWeakDigraphMap G H f) (hinj : Function.Injective f) :
    IsPathCollapsing G H f := ⟨hf, fun _ _ _ hne _ _ hik ↦ absurd (hinj hik) hne⟩
/-- The identity vertex map on any digraph is path-collapsing. -/
@[simp] theorem isPathCollapsing_id (G : Digraph V₁) : IsPathCollapsing G G id :=
  (isWeakDigraphMap_id G).isPathCollapsing_of_injective Function.injective_id
/-- Path-collapsing digraph maps compose under function composition. -/
theorem IsPathCollapsing.comp {G₁ : Digraph V₁} {G₂ : Digraph V₂} {G₃ : Digraph V₃} {g : V₂ → V₃}
    {f : V₁ → V₂} (hg : IsPathCollapsing G₂ G₃ g) (hf : IsPathCollapsing G₁ G₂ f) :
    IsPathCollapsing G₁ G₃ (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun i j k hne hij hjk hgf ↦ ?_⟩
  by_cases hfik : f i = f k
  · obtain ⟨h1, h2⟩ := hf.2 hne hij hjk hfik; exact ⟨congrArg g h1, congrArg g h2⟩
  · exact hg.2 hfik (hf.1.reflTransGen hij) (hf.1.reflTransGen hjk) hgf
/-- Every path-collapsing digraph map is triangle-collapsing. -/
theorem IsPathCollapsing.isTriangleCollapsingDigraphMap {G : Digraph V₁} {H : Digraph V₂}
    {f : V₁ → V₂} (hf : IsPathCollapsing G H f) : IsTriangleCollapsingDigraphMap G H f :=
  ⟨hf.1, fun _ _ _ hp h02 ↦
    let ⟨_, h02_ne, _, hadj01, _, hadj12⟩ := triple_mem_dFl_iff.mp hp
    hf.2 h02_ne (.single hadj01) (.single hadj12) h02⟩
/-- Into an acyclic digraph `H`, every weak digraph map `f : G → H` is path-collapsing. -/
theorem IsWeakDigraphMap.isPathCollapsing_of_isAcyclic {G : Digraph V₁} {H : Digraph V₂}
    (hH : H.IsAcyclic) {f : V₁ → V₂} (hf : IsWeakDigraphMap G H f) : IsPathCollapsing G H f :=
  ⟨hf, fun _ _ _ _ hij hjk hik ↦
    let h := hH.eq_of_reflTransGen (hf.reflTransGen hij) (hik ▸ hf.reflTransGen hjk)
    ⟨h, h.symm.trans hik⟩⟩
/-- If `f : G → H` is path-collapsing and induces a weak digraph map on `shortestPathDigraph t`,
then that induced map is triangle-collapsing. -/
theorem IsPathCollapsing.isTriangleCollapsingDigraphMap_shortestPathDigraph
    {G : WeightedDigraph V₁} {H : WeightedDigraph V₂} {f : V₁ → V₂}
    (hf : IsPathCollapsing G.digraph H.digraph f) {t : ℝ}
    (hwk : IsWeakDigraphMap (G.shortestPathDigraph t) (H.shortestPathDigraph t) f) :
    IsTriangleCollapsingDigraphMap (G.shortestPathDigraph t) (H.shortestPathDigraph t) f := by
  refine ⟨hwk, fun v₀ v₁ v₂ hp h02 ↦ ?_⟩
  obtain ⟨_, h02_ne, _, ⟨-, p01, -⟩, _, ⟨-, p12, -⟩⟩ := triple_mem_dFl_iff.mp hp
  exact hf.2 h02_ne (WeightedWalk.nonempty_iff_reflTransGen.mp ⟨p01⟩)
    (WeightedWalk.nonempty_iff_reflTransGen.mp ⟨p12⟩) h02
end QuasimetricAndPathCollapsing

/-! ### Edge subdivisions of weighted digraphs -/

section EdgeSubdivisions

/-- Point in the open interior `int(Δ^d)` of the standard `d`-simplex. -/
@[ext] structure SimplexInterior (d : ℕ) where
  /-- Barycentric coordinates `(c₀, …, c_d)`. -/
  coords : Fin (d + 1) → ℝ
  /-- Strict positivity of every barycentric coordinate. -/
  coords_pos : ∀ i : Fin (d + 1), 0 < coords i
  /-- Unit sum of barycentric coordinates. -/
  sum_coords : ∑ i : Fin (d + 1), coords i = 1

/-- Bundled directed edge `(st, fn)` of a digraph `G`. -/
@[ext] structure DirEdge {V : Type u} (G : Digraph V) : Type u where
  /-- Start vertex `st(e)` of a directed edge `e`. -/
  st : V
  /-- Finish vertex `fn(e)` of a directed edge `e`. -/
  fn : V
  /-- Underlying adjacency witness `G.Adj st fn`. -/
  isAdj : G.Adj st fn

/-- Underlying adjacency witness `G.Adj e.st e.fn` of `e : DirEdge G`. -/
theorem DirEdge.adj {V : Type u} {G : Digraph V} (e : DirEdge G) : G.Adj e.st e.fn := e.isAdj

/-- Edge subdivision data `S` on a subset of directed edges `F ⊆ E(G)`. -/
structure EdgeSubdivision {V : Type u} (G : WeightedDigraph V) (F : Set (DirEdge G.digraph)) where
  /-- Number of newly inserted interior vertices `d(e)` along each edge `e ∈ F`. -/
  dim : F → ℕ
  /-- Barycentric weight-splitting coordinates `S(e) ∈ int(Δ^{d(e)})` for each `e ∈ F`. -/
  bary : ∀ e : F, SimplexInterior (dim e)

/-- Vertex type `V ⊕ Σ e : F, Fin (S.dim e)` of the subdivided weighted digraph `O^s_S G`. -/
abbrev SubdivVertex {V : Type u} (G : WeightedDigraph V) {F : Set (DirEdge G.digraph)}
    (S : EdgeSubdivision G F) : Type u := V ⊕ (Σ e : F, Fin (S.dim e))

namespace EdgeSubdivision
variable {V : Type u} {G : WeightedDigraph V} {F : Set (DirEdge G.digraph)}
  (S : EdgeSubdivision G F)

/-- The `(d(e) + 2)`-vertex chain `(st(e), v_{e,1}, …, v_{e,d(e)}, fn(e))` along `e ∈ F`. -/
@[expose] def chainVertex (e : F) : Fin (S.dim e + 2) → SubdivVertex G S :=
  Fin.cases (.inl e.1.st) (Fin.lastCases (.inl e.1.fn) fun i ↦ .inr ⟨e, i⟩)
@[simp] theorem chainVertex_zero (e : F) : S.chainVertex e 0 = .inl e.1.st := rfl
@[simp] theorem chainVertex_succ (e : F) (k : Fin (S.dim e + 1)) :
    S.chainVertex e k.succ = Fin.lastCases (.inl e.1.fn) (fun i ↦ .inr ⟨e, i⟩) k :=
  Fin.cases_succ k
@[simp] theorem chainVertex_last (e : F) :
    S.chainVertex e (.last (S.dim e + 1)) = .inl e.1.fn := by
  rw [← Fin.succ_last, S.chainVertex_succ, Fin.lastCases_last]
theorem chainVertex_interior (e : F) (i : Fin (S.dim e)) :
    S.chainVertex e i.castSucc.succ = .inr ⟨e, i⟩ := by
  rw [S.chainVertex_succ, Fin.lastCases_castSucc]
theorem chainVertex_succ_castSucc (e : F) (i : Fin (S.dim e)) :
    S.chainVertex e i.succ.castSucc = .inr ⟨e, i⟩ := by
  rw [← Fin.succ_castSucc, S.chainVertex_interior]
/-- Cumulative barycentric weight fraction `∑_{j ≤ i} S(e)_j` preceding `v_{e, i+1}`. -/
@[expose] def prefixBarySum (e : F) (i : Fin (S.dim e)) : ℝ :=
  ∑ j : Fin (S.dim e + 1) with j.1 ≤ i.1, (S.bary e).coords j
end EdgeSubdivision

section SubdivAPI
variable {V : Type u} (G : WeightedDigraph V) {F : Set (DirEdge G.digraph)}
  (S : EdgeSubdivision G F)

/-- Canonical edge-classification witness for a directed pair `(x, y)` in `O^s_S G`. -/
inductive SubdivEdgeSpec (x y : SubdivVertex G S) : Type u
  /-- Unsubdivided original edge `(u, v) ∈ E(G) \ F`. -/
  | unsubdiv (u v : V) (h : G.digraph.Adj u v)
      (hnF : (⟨u, v, h⟩ : DirEdge G.digraph) ∉ F) (hx : x = .inl u) (hy : y = .inl v)
  /-- `k`-th subdivided segment `τ_{e, k} = (v_{e, k}, v_{e, k+1})` of `e ∈ F`. -/
  | subdiv (e : F) (k : Fin (S.dim e + 1))
      (hx : x = S.chainVertex e k.castSucc) (hy : y = S.chainVertex e k.succ)

section SubdivPriv
variable {G} {S}
private theorem chainVertex_castSucc_eq_inl_iff (e : F) (k : Fin (S.dim e + 1)) (u : V) :
    S.chainVertex e k.castSucc = .inl u ↔ k = 0 ∧ e.1.st = u :=
  k.cases (by simp) fun _ ↦ by simp [Fin.succ_ne_zero]
private theorem chainVertex_succ_eq_inl_iff (e : F) (k : Fin (S.dim e + 1)) (v : V) :
    S.chainVertex e k.succ = .inl v ↔ k = .last (S.dim e) ∧ e.1.fn = v :=
  Fin.lastCases (by simp) (fun i ↦ by simp [(Fin.castSucc_lt_last i).ne]) k
private theorem not_unsubdiv_and_subdiv {u v : V} (h : G.digraph.Adj u v)
    (hnF : (⟨u, v, h⟩ : DirEdge G.digraph) ∉ F) (e : F) (k : Fin (S.dim e + 1))
    (hx : S.chainVertex e k.castSucc = .inl u) (hy : S.chainVertex e k.succ = .inl v) :
    False := by
  obtain ⟨_, hst⟩ := (chainVertex_castSucc_eq_inl_iff e k u).mp hx
  obtain ⟨_, hfn⟩ := (chainVertex_succ_eq_inl_iff e k v).mp hy
  have heq : (⟨u, v, h⟩ : DirEdge G.digraph) = e.1 := DirEdge.ext hst.symm hfn.symm
  exact hnF (heq ▸ e.2)
private theorem eq_of_st_eq_of_chainVertex_succ_eq {e₁ e₂ : F} (hst : e₁.1.st = e₂.1.st)
    (z₁ : Fin (S.dim e₁ + 1)) (z₂ : Fin (S.dim e₂ + 1))
    (hy : S.chainVertex e₁ z₁.succ = S.chainVertex e₂ z₂.succ) : e₁ = e₂ := by
  revert hy; refine Fin.lastCases ?_ (fun i₁ ↦ ?_) z₁ <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) z₂
  · intro hy; have hfn : e₁.1.fn = e₂.1.fn := by simpa using hy
    exact Subtype.ext (DirEdge.ext hst hfn)
  · intro hy; simp at hy
  · intro hy; simp at hy
  · intro hy; simp only [EdgeSubdivision.chainVertex_interior] at hy
    exact (Sigma.mk.inj (Sum.inr.inj hy)).1
end SubdivPriv

/-- Uniqueness of edge representations in `(E(G) \ F) ⊔ ⨆_{e ∈ F} {τ_{e, 0}, …, τ_{e, d(e)}}`. -/
instance instSubsingletonSubdivEdgeSpec (x y : SubdivVertex G S) :
    Subsingleton (SubdivEdgeSpec G S x y) where
  allEq s₁ s₂ := by
    cases s₁ with
    | unsubdiv _ _ h₁ hnF₁ hx₁ hy₁ => cases s₂ with
      | unsubdiv _ _ _ _ hx₂ hy₂ =>
        obtain rfl := Sum.inl.inj (hx₁.symm.trans hx₂)
        obtain rfl := Sum.inl.inj (hy₁.symm.trans hy₂); rfl
      | subdiv e k hx₂ hy₂ =>
        exact (not_unsubdiv_and_subdiv h₁ hnF₁ e k (hx₂.symm.trans hx₁) (hy₂.symm.trans hy₁)).elim
    | subdiv e₁ k₁ hx₁ hy₁ => cases s₂ with
      | unsubdiv _ _ h₂ hnF₂ hx₂ hy₂ =>
        exact
          (not_unsubdiv_and_subdiv h₂ hnF₂ e₁ k₁ (hx₁.symm.trans hx₂) (hy₁.symm.trans hy₂)).elim
      | subdiv e₂ k₂ hx₂ hy₂ =>
        have hxeq := hx₁.symm.trans hx₂; have hyeq := hy₁.symm.trans hy₂
        suffices hpair : ∃ he : e₁ = e₂, he ▸ k₁ = k₂ by obtain ⟨rfl, rfl⟩ := hpair; rfl
        revert hx₁ hy₁ hx₂ hy₂ hxeq hyeq
        refine k₁.cases ?_ (fun i₁ ↦ ?_) <;> refine k₂.cases ?_ (fun i₂ ↦ ?_)
        · intro _ _ _ _ hxeq hyeq
          have he := eq_of_st_eq_of_chainVertex_succ_eq (by simpa using hxeq) 0 0 hyeq
          subst he; exact ⟨rfl, rfl⟩
        · intro _ _ _ _ hxeq _; simp at hxeq
        · intro _ _ _ _ hxeq _; simp at hxeq
        · intro _ _ _ _ hxeq _
          simp only [EdgeSubdivision.chainVertex_succ_castSucc] at hxeq
          obtain ⟨rfl, hfin⟩ := Sigma.mk.inj (Sum.inr.inj hxeq)
          obtain rfl : i₁ = i₂ := eq_of_heq hfin; exact ⟨rfl, rfl⟩

/-- Edge weight assigned to a canonical `SubdivEdgeSpec` witness. -/
@[expose] def SubdivEdgeSpec.edgeWeight {G : WeightedDigraph V} {F : Set (DirEdge G.digraph)}
    {S : EdgeSubdivision G F} {x y : SubdivVertex G S} : SubdivEdgeSpec G S x y → ℝ
  | .unsubdiv _ _ h _ _ _ => G.weight h
  | .subdiv e k _ _ => (S.bary e).coords k * G.weight e.1.adj
theorem SubdivEdgeSpec.edgeWeight_pos {G : WeightedDigraph V} {F : Set (DirEdge G.digraph)}
    {S : EdgeSubdivision G F} {x y : SubdivVertex G S} (s : SubdivEdgeSpec G S x y) :
    0 < s.edgeWeight := by
  cases s with
  | unsubdiv _ _ h _ _ _ => exact G.weight_pos h
  | subdiv e k _ _ => exact mul_pos ((S.bary e).coords_pos k) (G.weight_pos e.1.adj)
/-- Subdivided weighted digraph `O^s_S G` obtained by subdividing every edge `e ∈ F` according to
`S(e) ∈ int(Δ^{d(e)})`. -/
@[expose] noncomputable def WeightedDigraph.subdivide : WeightedDigraph (SubdivVertex G S) where
  digraph := { Adj x y := Nonempty (SubdivEdgeSpec G S x y) }
  isLoopless x := by
    rintro ⟨s⟩; cases s with
    | unsubdiv u v h _ hx hy =>
      obtain rfl := Sum.inl.inj (hx.symm.trans hy); exact G.isLoopless u h
    | subdiv e k hx hy =>
      have heq := hx.symm.trans hy; clear hx hy
      revert heq; refine k.cases ?_ fun i heq ↦ ?_
      · intro heq
        obtain ⟨_, hfn⟩ := (chainVertex_succ_eq_inl_iff e 0 e.1.st).mp heq.symm
        exact G.isLoopless.ne_of_adj e.1.adj hfn.symm
      · obtain ⟨m, hm⟩ : ∃ m : Fin (S.dim e + 1), i.succ = m := ⟨i.succ, rfl⟩
        rw [S.chainVertex_succ_castSucc, hm] at heq
        revert hm heq; refine Fin.lastCases (fun h _ ↦ by simp at h) (fun j hch hsu ↦ ?_) m
        rw [S.chainVertex_interior] at hch
        obtain rfl : i = j := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hch)).2
        have hv := congrArg Fin.val hsu; simp at hv
  weight h := (Classical.choice h).edgeWeight
  weight_pos h := (Classical.choice h).edgeWeight_pos
theorem subdivide_adj_unsubdiv {u v : V} (h : G.digraph.Adj u v)
    (hnF : (⟨u, v, h⟩ : DirEdge G.digraph) ∉ F) :
    (G.subdivide S).digraph.Adj (.inl u) (.inl v) := ⟨.unsubdiv u v h hnF rfl rfl⟩
theorem subdivide_adj_subdiv (e : F) (k : Fin (S.dim e + 1)) :
    (G.subdivide S).digraph.Adj (S.chainVertex e k.castSucc) (S.chainVertex e k.succ) :=
  ⟨.subdiv e k rfl rfl⟩
/-- Unique edge-weight formula on unsubdivided edges `(u, v) ∈ E(G) \ F`. -/
@[simp] theorem subdivide_weight_unsubdiv {u v : V} (h : G.digraph.Adj u v)
    (hnF : (⟨u, v, h⟩ : DirEdge G.digraph) ∉ F)
    (hadj : (G.subdivide S).digraph.Adj (.inl u) (.inl v) := subdivide_adj_unsubdiv G S h hnF) :
    (G.subdivide S).weight hadj = G.weight h :=
  congrArg SubdivEdgeSpec.edgeWeight
    (Subsingleton.elim (Classical.choice hadj) (.unsubdiv u v h hnF rfl rfl))
/-- Unique edge-weight formula `S(e)_k · w(e)` on the `k`-th subdivided segment `τ_{e, k}`. -/
@[simp] theorem subdivide_weight_subdiv (e : F) (k : Fin (S.dim e + 1))
    (hadj : (G.subdivide S).digraph.Adj (S.chainVertex e k.castSucc) (S.chainVertex e k.succ) :=
      subdivide_adj_subdiv G S e k) :
    (G.subdivide S).weight hadj = (S.bary e).coords k * G.weight e.1.adj :=
  congrArg SubdivEdgeSpec.edgeWeight
    (Subsingleton.elim (Classical.choice hadj) (.subdiv e k rfl rfl))
/-- Walk in `G.subdivide S` traversing the first `m` subdivided segments of `e ∈ F`. -/
noncomputable def prefixSubdivWalk (e : F) : (m : ℕ) → (hm : m ≤ S.dim e + 1) →
    WeightedWalk (G.subdivide S) (.inl e.1.st) (S.chainVertex e ⟨m, Nat.lt_succ_of_le hm⟩)
  | 0, _ => .nil
  | m + 1, hm =>
    (prefixSubdivWalk e m (Nat.le_of_succ_le hm)).append
      (.single (subdivide_adj_subdiv G S e ⟨m, hm⟩))
/-- Subdividing any subset of edges preserves and reflects the DAG property. -/
@[simp] theorem subdivide_isDAG_iff : (G.subdivide S).IsDAG ↔ G.IsDAG := by
  constructor
  · intro hS
    have hstep : ∀ {u v : V}, G.digraph.Adj u v →
        TransGen (G.subdivide S).digraph.Adj (.inl u) (.inl v) := fun {u v} huv ↦ by
      by_cases he : (⟨u, v, huv⟩ : DirEdge G.digraph) ∈ F
      · let e : F := ⟨⟨u, v, huv⟩, he⟩
        have hp : WeightedWalk (G.subdivide S) (.inl u) (.inl v) :=
          S.chainVertex_last e ▸ prefixSubdivWalk G S e (S.dim e + 1) le_rfl
        have hne : (.inl u : SubdivVertex G S) ≠ .inl v :=
          Sum.inl_injective.ne (G.isLoopless.ne_of_adj huv)
        exact WeightedWalk.exists_isNonempty_iff_transGen.mp
          ⟨hp, WeightedWalk.isNonempty_of_ne hne hp⟩
      · exact .single (subdivide_adj_unsubdiv G S huv he)
    have hlift : ∀ {u v : V}, TransGen G.digraph.Adj u v →
        TransGen (G.subdivide S).digraph.Adj (.inl u) (.inl v) := fun h ↦ by
      induction h with | single ha => exact hstep ha | tail _ ha ih => exact ih.trans (hstep ha)
    exact fun v hv ↦ hS (.inl v) (hlift hv)
  · intro hG
    obtain ⟨l, hl⟩ := G.digraph.isAcyclic_iff_exists_linearOrder.mp hG
    let endV : SubdivVertex G S → V | .inl u => u | .inr ⟨e, _⟩ => e.1.fn
    let rem : SubdivVertex G S → ℕ | .inl _ => 0 | .inr ⟨e, i⟩ => S.dim e - i.1
    let ltSubdiv (x y : SubdivVertex G S) : Prop :=
      @LT.lt V l.toLT (endV x) (endV y) ∨ (endV x = endV y ∧ rem y < rem x)
    have htrans : ∀ {x y z}, ltSubdiv x y → ltSubdiv y z → ltSubdiv x z := by
      rintro x y z (hxy | ⟨hexy, hrxy⟩) (hyz | ⟨heyz, hryz⟩)
      · exact .inl (@lt_trans V l.toPreorder _ _ _ hxy hyz)
      · exact .inl (heyz ▸ hxy)
      · exact .inl (hexy.symm ▸ hyz)
      · exact .inr ⟨hexy.trans heyz, hryz.trans hrxy⟩
    have hsucc : ∀ (e : F) (k : Fin (S.dim e + 1)), endV (S.chainVertex e k.succ) = e.1.fn ∧
        rem (S.chainVertex e k.succ) = S.dim e - k.1 := fun e k ↦
      Fin.lastCases (by simp [endV, rem]) (fun _ ↦ by simp [endV, rem]) k
    have hedge : ∀ {x y}, (G.subdivide S).digraph.Adj x y → ltSubdiv x y := by
      rintro x y ⟨s⟩; cases s with
      | unsubdiv u v h _ hx hy => subst hx hy; exact .inl (hl h)
      | subdiv e k hx hy =>
        subst hx hy; refine k.cases (.inl ((hsucc e 0).1.symm ▸ hl e.1.adj)) fun i ↦ ?_
        have hx_end : endV (S.chainVertex e i.succ.castSucc) = e.1.fn := by
          rw [S.chainVertex_succ_castSucc]
        have hx_rem : rem (S.chainVertex e i.succ.castSucc) = S.dim e - i.1 := by
          rw [S.chainVertex_succ_castSucc]
        have hi : i.1 < S.dim e := i.isLt
        exact .inr ⟨hx_end.trans (hsucc e i.succ).1.symm, by
          rw [(hsucc e i.succ).2, hx_rem]; simp only [Fin.val_succ]; omega⟩
    have htr : ∀ {x y}, TransGen (G.subdivide S).digraph.Adj x y → ltSubdiv x y := fun h ↦ by
      induction h with | single ha => exact hedge ha | tail _ ha ih => exact htrans ih (hedge ha)
    intro x hxx
    exact (htr hxx).elim (@lt_irrefl V l.toPreorder _) fun ⟨_, hlt⟩ ↦ lt_irrefl _ hlt
/-- Canonical vertex inclusion `f : V → SubdivVertex G S` (`v ↦ Sum.inl v`). -/
@[expose] def subdivIncl : V → SubdivVertex G S := Sum.inl
@[simp] theorem subdivIncl_apply (v : V) : subdivIncl G S v = .inl v := rfl
theorem subdivIncl_injective : Function.Injective (subdivIncl G S) := Sum.inl_injective
/-- Midpoint-rounding vertex retraction `g : SubdivVertex G S → V`, sending interior vertices in
the first half (`prefixBarySum < 1 / 2`) to `st(e)` and in the second half (`≥ 1 / 2`) to
`fn(e)`. -/
@[expose] noncomputable def subdivRound : SubdivVertex G S → V
  | .inl v => v
  | .inr ⟨e, i⟩ => if S.prefixBarySum e i < 1 / 2 then e.1.st else e.1.fn
@[simp] theorem subdivRound_inl (v : V) : subdivRound G S (.inl v) = v := rfl
@[simp] theorem subdivRound_inr (e : F) (i : Fin (S.dim e)) :
    subdivRound G S (.inr ⟨e, i⟩) = if S.prefixBarySum e i < 1 / 2 then e.1.st else e.1.fn := rfl
@[simp] theorem subdivRound_comp_subdivIncl : subdivRound G S ∘ subdivIncl G S = id :=
  funext fun _ ↦ rfl
/-- Half-collapsing vertex endomap `h : SubdivVertex G S → SubdivVertex G S`, collapsing interior
vertices in the first half (`prefixBarySum < 1 / 2`) to `st(e)` and fixing all other vertices. -/
@[expose] noncomputable def subdivHalf : SubdivVertex G S → SubdivVertex G S
  | .inl v => .inl v
  | .inr ⟨e, i⟩ => if S.prefixBarySum e i < 1 / 2 then .inl e.1.st else .inr ⟨e, i⟩
@[simp] theorem subdivHalf_inl (v : V) : subdivHalf G S (.inl v) = .inl v := rfl
@[simp] theorem subdivHalf_inr (e : F) (i : Fin (S.dim e)) :
    subdivHalf G S (.inr ⟨e, i⟩) =
      if S.prefixBarySum e i < 1 / 2 then .inl e.1.st else .inr ⟨e, i⟩ := rfl
end SubdivAPI
end EdgeSubdivisions

end Papers.arxiv_2411_04572
