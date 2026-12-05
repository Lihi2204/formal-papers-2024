module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.DSeparation
public import Mathlib.Data.Fin.VecNotation

/-!
# Single World Intervention Graphs, Sequential Exchangeability, and Backward-Outcome DAG Surgery

Graphical theory for longitudinal causal adjustment sets on `Digraph V` under standard Lean axioms:
equivalence of active-trail and signed-walk $d$-separation on acyclic digraphs, Single World
Intervention Graph (`swigDigraph`) node-splitting and $d$-separation equivalence with surgical
outgoing-edge deletion (`Digraph.deleteOutEdges`), graphical sequential conditional exchangeability
(`IsSWIGSeqExchangeable`), and the backward-induction modified outcome DAG (`alg1ModifiedDAG`).

## Main declarations

- `Papers.«arxiv-2410.01000».dSeparated_iff_isDSeparated_of_isAcyclic`
- `Papers.«arxiv-2410.01000».swigDigraph`, `Papers.«arxiv-2410.01000».swigFoldHom`,
  `Papers.«arxiv-2410.01000».isAcyclic_swigDigraph`
- `Papers.«arxiv-2410.01000».dSeparated_swigDigraph_iff_deleteOutEdges`,
  `Papers.«arxiv-2410.01000».dSeparated_swigDigraph_singleton_iff_deleteOutEdges`
- `Papers.«arxiv-2410.01000».IsSWIGSeqExchangeable`,
  `Papers.«arxiv-2410.01000».isSWIGSeqExchangeable_iff_deleteOutEdges`
- `Papers.«arxiv-2410.01000».alg1ModifiedDAG`, `Papers.«arxiv-2410.01000».isAcyclic_alg1ModifiedDAG`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 2–3:
- Section 2 (`\label{fig1}`, `\label{dfn1}`): `swigDigraph`, `isAcyclic_swigDigraph`,
  `dSeparated_swigDigraph_iff_deleteOutEdges`, `IsSWIGSeqExchangeable`.
- Section 3 (`\label{alg:1}`, `\label{fig2}`): `alg1ModifiedDAG`, `isAcyclic_alg1ModifiedDAG`.
-/

public section

namespace Papers.arxiv_2410_01000

open Digraph Function Relation

/-! ### 1. Single World Intervention Graphs, Exchangeability, and Modified Outcome DAGs -/

section SWIGAndSurgery

variable {V ι : Type*}

/-- On any acyclic digraph `D`, active-trail `D.DSeparated A B C` coincides with signed-walk
`D.IsDSeparated A B C`. -/
theorem dSeparated_iff_isDSeparated_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic)
    (A B C : Set V) : D.DSeparated A B C ↔ D.IsDSeparated A B C := by
  have hanc : D.ancestralClosure (A ∪ B ∪ C) = D.ancestorSet (A ∪ B ∪ C) := by
    ext u; simp only [mem_ancestralClosure_iff, mem_ancestorSet_iff]
  rw [hD.dSeparated_iff_separates_moralGraph_induce_ancestralClosure,
    D.isDSeparated_iff_isMoralSeparated, isMoralSeparated_iff, hanc]
  unfold SimpleGraph.SetSeparates
  constructor
  · intro h x hx y hy hxA hyA p
    apply h <;> assumption
  · intro h ⟨x, hxA⟩ hx ⟨y, hyA⟩ hy p
    exact h hx hy hxA hyA p

/-- The Single World Intervention Graph (SWIG) on `V ⊕ ι` associated with a digraph `D` and
treatment nodes `trtNodes : ι → V`: every non-treatment outgoing arc `(u, v)` with
`u ∉ Set.range trtNodes` stays `(.inl u, .inl v)`, whereas every outgoing arc `(trtNodes k, v)`
from a treatment node is redirected to stem from the interventional node `.inr k` into `.inl v`. -/
def swigDigraph (D : Digraph V) (trtNodes : ι → V) : Digraph (V ⊕ ι) where
  Adj
    | .inl u, .inl v => u ∉ Set.range trtNodes ∧ D.Adj u v
    | .inr k, .inl v => D.Adj (trtNodes k) v
    | _, .inr _ => False

lemma swigDigraph_def (D : Digraph V) (trtNodes : ι → V) :
    swigDigraph D trtNodes =
      ⟨fun x y ↦ match x, y with
        | .inl u, .inl v => u ∉ Set.range trtNodes ∧ D.Adj u v
        | .inr k, .inl v => D.Adj (trtNodes k) v
        | _, .inr _ => False⟩ := by rfl

@[simp, grind =]
lemma swigDigraph_adj_inl_inl (D : Digraph V) (trtNodes : ι → V) (u v : V) :
    (swigDigraph D trtNodes).Adj (.inl u) (.inl v) ↔ u ∉ Set.range trtNodes ∧ D.Adj u v := by rfl

@[simp, grind =]
lemma swigDigraph_adj_inr_inl (D : Digraph V) (trtNodes : ι → V) (k : ι) (v : V) :
    (swigDigraph D trtNodes).Adj (.inr k) (.inl v) ↔ D.Adj (trtNodes k) v := by rfl

@[simp, grind =]
lemma swigDigraph_adj_inr (D : Digraph V) (trtNodes : ι → V) (x : V ⊕ ι) (k : ι) :
    (swigDigraph D trtNodes).Adj x (.inr k) ↔ False := by
  cases x <;> rfl

/-- Every interventional node `.inr k` in `swigDigraph D trtNodes` has no incoming arcs. -/
theorem isSource_swigDigraph_inr (D : Digraph V) (trtNodes : ι → V) (k : ι) :
    (swigDigraph D trtNodes).IsSource (.inr k) := by
  rw [isSource_iff]; intro x; simp

/-- Every observed treatment node `.inl (trtNodes k)` in `swigDigraph D trtNodes` has no outgoing
arcs. -/
theorem isSink_swigDigraph_inl_trt (D : Digraph V) (trtNodes : ι → V) (k : ι) :
    (swigDigraph D trtNodes).IsSink (.inl (trtNodes k)) := by
  rw [isSink_iff]; rintro (w | j)
  · simp only [swigDigraph_adj_inl_inl, not_and]; exact fun hnot _ ↦ hnot ⟨k, rfl⟩
  · simp

/-- The canonical vertex-folding homomorphism `swigDigraph D trtNodes → D` sending `.inl v ↦ v`
and `.inr k ↦ trtNodes k`. -/
def swigFoldHom (D : Digraph V) (trtNodes : ι → V) : (swigDigraph D trtNodes).Hom D where
  toFun := Sum.elim id trtNodes
  map_rel' {x y} h := by cases x <;> cases y; exacts [h.2, h.elim, h, h.elim]

lemma swigFoldHom_def (D : Digraph V) (trtNodes : ι → V) :
    (swigFoldHom D trtNodes : V ⊕ ι → V) = Sum.elim id trtNodes := by rfl

@[simp, grind =]
lemma swigFoldHom_apply_inl (D : Digraph V) (trtNodes : ι → V) (v : V) :
    swigFoldHom D trtNodes (.inl v) = v := by rfl

@[simp, grind =]
lemma swigFoldHom_apply_inr (D : Digraph V) (trtNodes : ι → V) (k : ι) :
    swigFoldHom D trtNodes (.inr k) = trtNodes k := by rfl

/-- Node-splitting a directed acyclic graph `D` into `swigDigraph D trtNodes` preserves directed
acyclicity. -/
theorem isAcyclic_swigDigraph {D : Digraph V} (hD : D.IsAcyclic) (trtNodes : ι → V) :
    (swigDigraph D trtNodes).IsAcyclic :=
  Hom.isAcyclic_of_codomain (swigFoldHom D trtNodes) hD

private lemma toSimpleGraphInclusive_adj_iff' {W : Type*} {E : Digraph W} {u v : W} :
    E.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (E.Adj u v ∨ E.Adj v u) := .rfl

private def swigInlSkelHom (D : Digraph V) (trtNodes : ι → V) :
    (D.deleteOutEdges (Set.range trtNodes)).toSimpleGraphInclusive →g
      (swigDigraph D trtNodes).toSimpleGraphInclusive where
  toFun := Sum.inl
  map_rel' {u v} huv := by
    obtain ⟨hne, hor⟩ := toSimpleGraphInclusive_adj_iff'.mp huv
    refine toSimpleGraphInclusive_adj_iff'.mpr ⟨Sum.inl_injective.ne hne, ?_⟩
    simpa only [swigDigraph_adj_inl_inl, deleteOutEdges_adj] using hor

private lemma inl_mem_swigCondSet_iff {C : Set V} {u : V} :
    (Sum.inl u : V ⊕ ι) ∈ (Sum.inl '' C ∪ Set.range (Sum.inr : ι → V ⊕ ι)) ↔ u ∈ C := by simp

private lemma reflTransGen_swigDigraph_inl {D : Digraph V} {trtNodes : ι → V} {u : V}
    {z : V ⊕ ι} (h : ReflTransGen (swigDigraph D trtNodes).Adj (.inl u) z) :
    ∃ v : V, z = .inl v ∧ ReflTransGen (D.deleteOutEdges (Set.range trtNodes)).Adj u v := by
  induction h with
  | refl => exact ⟨u, rfl, .refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨w, rfl, huw⟩ := ih
    cases c with
    | inl v => exact ⟨v, rfl, huw.tail hbc⟩
    | inr _ => exact (swigDigraph_adj_inr D trtNodes (.inl w) _).mp hbc |>.elim

private lemma inl_mem_ancestralClosure_swigDigraph_iff {D : Digraph V} {trtNodes : ι → V}
    {C : Set V} {u : V} :
    (Sum.inl u : V ⊕ ι) ∈
        (swigDigraph D trtNodes).ancestralClosure
          (Sum.inl '' C ∪ Set.range (Sum.inr : ι → V ⊕ ι)) ↔
      u ∈ (D.deleteOutEdges (Set.range trtNodes)).ancestralClosure C := by
  simp only [mem_ancestralClosure_iff]
  constructor
  · rintro ⟨z, hz, huz⟩
    obtain ⟨v, rfl, huv⟩ := reflTransGen_swigDigraph_inl huz
    exact ⟨v, inl_mem_swigCondSet_iff.mp hz, huv⟩
  · rintro ⟨v, hvC, huv⟩
    refine ⟨.inl v, .inl ⟨v, hvC, rfl⟩, ?_⟩
    clear hvC
    induction huv with
    | refl => exact .refl
    | tail _ hxy ih => exact ReflTransGen.tail ih hxy

private lemma isActiveTrail_map_swigInlSkelHom_iff {D : Digraph V} {trtNodes : ι → V} {C : Set V}
    {a b : V} (p : (D.deleteOutEdges (Set.range trtNodes)).toSimpleGraphInclusive.Walk a b) :
    (swigDigraph D trtNodes).IsActiveTrail
        (Sum.inl '' C ∪ Set.range (Sum.inr : ι → V ⊕ ι))
        (p.map (swigInlSkelHom D trtNodes)) ↔
      (D.deleteOutEdges (Set.range trtNodes)).IsActiveTrail C p := by
  have hlen : (p.map (swigInlSkelHom D trtNodes)).length = p.length := by
    induction p <;> simp [*]
  have hpath : (p.map (swigInlSkelHom D trtNodes)).IsPath ↔ p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact List.nodup_map_iff Sum.inl_injective
  rw [isActiveTrail_iff, isActiveTrail_iff, hpath]
  refine and_congr ?_ .rfl
  rw [isActiveWalk_iff, isActiveWalk_iff]
  refine and_congr (not_congr inl_mem_swigCondSet_iff)
    (and_congr (not_congr inl_mem_swigCondSet_iff) ?_)
  rw [hlen]
  refine forall₂_congr fun k _ ↦ ?_
  have hg : ∀ i : ℕ,
      (p.map (swigInlSkelHom D trtNodes)).getVert i = .inl (p.getVert i) := fun i ↦
    SimpleGraph.Walk.getVert_map (swigInlSkelHom D trtNodes) p i
  rw [hg k, hg (k + 1), hg (k + 2)]
  simp only [swigDigraph_adj_inl_inl, ← deleteOutEdges_adj,
    inl_mem_ancestralClosure_swigDigraph_iff, inl_mem_swigCondSet_iff]

private lemma lift_swigWalk_of_not_inr {D : Digraph V} {trtNodes : ι → V} {x y : V ⊕ ι}
    (q : (swigDigraph D trtNodes).toSimpleGraphInclusive.Walk x y) :
    (∀ z ∈ q.support, ∀ r : ι, z ≠ .inr r) →
    ∀ (u v : V) (hx : x = .inl u) (hy : y = .inl v),
      ∃ p : (D.deleteOutEdges (Set.range trtNodes)).toSimpleGraphInclusive.Walk u v,
        p.map (swigInlSkelHom D trtNodes) = q.copy hx hy := by
  induction q with
  | nil =>
    intro _ u v hx hy
    obtain rfl : u = v := Sum.inl_injective (hx.symm.trans hy)
    subst hx; exact ⟨.nil, rfl⟩
  | @cons _ w _ hxw q' ih =>
    intro hno u v hx hy
    subst hx hy
    cases w with
    | inr r =>
      exact (hno (.inr r) (List.mem_cons_of_mem _ q'.start_mem_support) r rfl).elim
    | inl m =>
      obtain ⟨hne, hor⟩ := toSimpleGraphInclusive_adj_iff'.mp hxw
      have hum : (D.deleteOutEdges (Set.range trtNodes)).toSimpleGraphInclusive.Adj u m := by
        refine toSimpleGraphInclusive_adj_iff'.mpr ⟨fun h ↦ hne (congrArg Sum.inl h), ?_⟩
        simpa only [swigDigraph_adj_inl_inl, deleteOutEdges_adj] using hor
      obtain ⟨p', hp'⟩ := ih (fun z hz r ↦ hno z (List.mem_cons_of_mem _ hz) r) m v rfl rfl
      refine ⟨.cons hum p', ?_⟩
      simp only [SimpleGraph.Walk.map_cons, hp', SimpleGraph.Walk.copy_rfl_rfl]
      rfl

/-- Subsets `Sum.inl '' A` and `Sum.inl '' B` are $d$-separated in `swigDigraph D trtNodes` given
`Sum.inl '' C ∪ Set.range Sum.inr` (blocking all fixed interventional nodes `.inr k`) if and only
if `A` and `B` are $d$-separated given `C` in `D.deleteOutEdges (Set.range trtNodes)`. -/
theorem dSeparated_swigDigraph_iff_deleteOutEdges (D : Digraph V) (trtNodes : ι → V)
    (A B C : Set V) :
    (swigDigraph D trtNodes).DSeparated (Sum.inl '' A) (Sum.inl '' B)
        (Sum.inl '' C ∪ Set.range Sum.inr) ↔
      (D.deleteOutEdges (Set.range trtNodes)).DSeparated A B C := by
  rw [dSeparated_iff, dSeparated_iff]
  constructor
  · intro h a ha b hb p hp
    exact h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (p.map (swigInlSkelHom D trtNodes))
      ((isActiveTrail_map_swigInlSkelHom_iff p).mpr hp)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ q hq
    have hno_inr : ∀ z ∈ q.support, ∀ r : ι, z ≠ .inr r := by
      intro z hz r hzr
      obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hz
      rw [SimpleGraph.Walk.support_getElem_eq_getVert] at hgi
      have hile : i ≤ q.length := by have := q.length_support; omega
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · rw [SimpleGraph.Walk.getVert_zero] at hgi; exact Sum.inl_ne_inr (hgi.trans hzr)
      rcases eq_or_lt_of_le hile with rfl | hilt
      · rw [SimpleGraph.Walk.getVert_length] at hgi; exact Sum.inl_ne_inr (hgi.trans hzr)
      have hklt : i - 1 + 1 < q.length := by omega
      have hgi' : q.getVert (i - 1 + 1) = .inr r := by
        rw [show i - 1 + 1 = i by omega]; exact hgi.trans hzr
      have hnot_col : ¬ ((swigDigraph D trtNodes).Adj (q.getVert (i - 1)) (q.getVert (i - 1 + 1)) ∧
          (swigDigraph D trtNodes).Adj (q.getVert (i - 1 + 2)) (q.getVert (i - 1 + 1))) := by
        rw [hgi']; simp
      exact ((hq.1.2.2 (i - 1) hklt).2 hnot_col) (hgi' ▸ .inr ⟨r, rfl⟩)
    obtain ⟨p, hp_eq⟩ := lift_swigWalk_of_not_inr q hno_inr a b rfl rfl
    rw [SimpleGraph.Walk.copy_rfl_rfl] at hp_eq
    exact h ha hb p ((isActiveTrail_map_swigInlSkelHom_iff p).mp (hp_eq.symm ▸ hq))

/-- Singleton specialization of `dSeparated_swigDigraph_iff_deleteOutEdges`. -/
theorem dSeparated_swigDigraph_singleton_iff_deleteOutEdges (D : Digraph V) (trtNodes : ι → V)
    (u v : V) (C : Set V) :
    (swigDigraph D trtNodes).DSeparated {Sum.inl u} {Sum.inl v}
        (Sum.inl '' C ∪ Set.range Sum.inr) ↔
      (D.deleteOutEdges (Set.range trtNodes)).DSeparated {u} {v} C := by
  simpa only [Set.image_singleton] using
    dSeparated_swigDigraph_iff_deleteOutEdges D trtNodes {u} {v} C

/-- Graphical sequential conditional exchangeability on `swigDigraph D trtNodes`: at every
treatment stage `k : Fin (p + 1)`, the counterfactual outcome `.inl outNode` is $d$-separated from
the observed treatment `.inl (trtNodes k)` given cumulative covariates `⋃ j ≤ k, Z0 j`, past
treatments `⋃ j < k, {trtNodes j}`, and fixed interventional nodes `Set.range Sum.inr`. -/
def IsSWIGSeqExchangeable {p : ℕ} (D : Digraph V) (trtNodes : Fin (p + 1) → V) (outNode : V)
    (Z0 : Fin (p + 1) → Set V) : Prop :=
  ∀ k : Fin (p + 1),
    (swigDigraph D trtNodes).DSeparated {Sum.inl outNode} {Sum.inl (trtNodes k)}
      (Sum.inl '' ((⋃ j ≤ k, Z0 j) ∪ (⋃ j < k, {trtNodes j})) ∪ Set.range Sum.inr)

lemma isSWIGSeqExchangeable_def {p : ℕ} (D : Digraph V) (trtNodes : Fin (p + 1) → V)
    (outNode : V) (Z0 : Fin (p + 1) → Set V) :
    IsSWIGSeqExchangeable D trtNodes outNode Z0 =
      ∀ k : Fin (p + 1),
        (swigDigraph D trtNodes).DSeparated {Sum.inl outNode} {Sum.inl (trtNodes k)}
          (Sum.inl '' ((⋃ j ≤ k, Z0 j) ∪ (⋃ j < k, {trtNodes j})) ∪ Set.range Sum.inr) := by rfl

@[simp, grind =]
lemma isSWIGSeqExchangeable_iff {p : ℕ} {D : Digraph V}
    {trtNodes : Fin (p + 1) → V} {outNode : V} {Z0 : Fin (p + 1) → Set V} :
    IsSWIGSeqExchangeable D trtNodes outNode Z0 ↔
      ∀ k : Fin (p + 1),
        (swigDigraph D trtNodes).DSeparated {Sum.inl outNode} {Sum.inl (trtNodes k)}
          (Sum.inl '' ((⋃ j ≤ k, Z0 j) ∪ (⋃ j < k, {trtNodes j})) ∪ Set.range Sum.inr) := by rfl

/-- Equivalence between `IsSWIGSeqExchangeable` on `swigDigraph D trtNodes` and stagewise
$d$-separation in `D.deleteOutEdges (Set.range trtNodes)`. -/
theorem isSWIGSeqExchangeable_iff_deleteOutEdges {p : ℕ} (D : Digraph V)
    (trtNodes : Fin (p + 1) → V) (outNode : V) (Z0 : Fin (p + 1) → Set V) :
    IsSWIGSeqExchangeable D trtNodes outNode Z0 ↔
      ∀ k : Fin (p + 1),
        (D.deleteOutEdges (Set.range trtNodes)).DSeparated {outNode} {trtNodes k}
          ((⋃ j ≤ k, Z0 j) ∪ (⋃ j < k, {trtNodes j})) :=
  forall_congr' fun k ↦ dSeparated_swigDigraph_singleton_iff_deleteOutEdges D trtNodes outNode
    (trtNodes k) ((⋃ j ≤ k, Z0 j) ∪ (⋃ j < k, {trtNodes j}))

/-- The modified directed graph constructed in a backward-elimination step replacing the outcome
node by `qNode` with incoming arcs exclusively from `{u ∈ retained | u ≠ qNode ∧ u ≠ trtK}`,
deleting all outgoing arcs from `qNode`, and deleting all arcs incident to `trtK`. -/
def alg1ModifiedDAG (D : Digraph V) (qNode trtK : V) (retained : Set V) : Digraph V where
  Adj u v :=
    u ≠ qNode ∧ u ≠ trtK ∧ v ≠ trtK ∧ ((v = qNode ∧ u ∈ retained) ∨ (v ≠ qNode ∧ D.Adj u v))

lemma alg1ModifiedDAG_def (D : Digraph V) (qNode trtK : V) (retained : Set V) :
    alg1ModifiedDAG D qNode trtK retained =
      ⟨fun u v ↦ u ≠ qNode ∧ u ≠ trtK ∧ v ≠ trtK ∧
        ((v = qNode ∧ u ∈ retained) ∨ (v ≠ qNode ∧ D.Adj u v))⟩ := by rfl

@[simp, grind =]
lemma alg1ModifiedDAG_adj (D : Digraph V) (qNode trtK : V) (retained : Set V) (u v : V) :
    (alg1ModifiedDAG D qNode trtK retained).Adj u v ↔
      u ≠ qNode ∧ u ≠ trtK ∧ v ≠ trtK ∧
        ((v = qNode ∧ u ∈ retained) ∨ (v ≠ qNode ∧ D.Adj u v)) := by rfl

/-- The conditional-outcome vertex `qNode` is a sink in `alg1ModifiedDAG D qNode trtK retained`. -/
theorem isSink_alg1ModifiedDAG_qNode (D : Digraph V) (qNode trtK : V) (retained : Set V) :
    (alg1ModifiedDAG D qNode trtK retained).IsSink qNode := by
  rw [isSink_iff]; intro w hw
  exact (alg1ModifiedDAG_adj D qNode trtK retained qNode w).mp hw |>.1 rfl

/-- The eliminated treatment vertex `trtK` is a source in
`alg1ModifiedDAG D qNode trtK retained`. -/
theorem isSource_alg1ModifiedDAG_trt (D : Digraph V) (qNode trtK : V) (retained : Set V) :
    (alg1ModifiedDAG D qNode trtK retained).IsSource trtK := by
  rw [isSource_iff]; intro u hu
  exact (alg1ModifiedDAG_adj D qNode trtK retained u trtK).mp hu |>.2.2.1 rfl

/-- The eliminated treatment vertex `trtK` is a sink in `alg1ModifiedDAG D qNode trtK retained`. -/
theorem isSink_alg1ModifiedDAG_trt (D : Digraph V) (qNode trtK : V) (retained : Set V) :
    (alg1ModifiedDAG D qNode trtK retained).IsSink trtK := by
  rw [isSink_iff]; intro w hw
  exact (alg1ModifiedDAG_adj D qNode trtK retained trtK w).mp hw |>.2.1 rfl

private lemma transGen_alg1ModifiedDAG {D : Digraph V} {qNode trtK : V} {retained : Set V}
    {u v : V} (huv : TransGen (alg1ModifiedDAG D qNode trtK retained).Adj u v) :
    v = qNode ∨ TransGen D.Adj u v := by
  induction huv with
  | single hadj => exact hadj.2.2.2.elim (fun h ↦ .inl h.1) (fun h ↦ .inr (.single h.2))
  | tail _ hbc ih =>
    have hub : TransGen D.Adj u _ := ih.resolve_left hbc.1
    exact hbc.2.2.2.elim (fun h ↦ .inl h.1) (fun h ↦ .inr (hub.tail h.2))

/-- Replacing incoming arcs into `qNode` while deleting outgoing arcs from `qNode` and isolating
`trtK` preserves directed acyclicity for any `retained : Set V`. -/
theorem isAcyclic_alg1ModifiedDAG {D : Digraph V} (hD : D.IsAcyclic) (qNode trtK : V)
    (retained : Set V) :
    (alg1ModifiedDAG D qNode trtK retained).IsAcyclic := by
  intro v hvv
  obtain ⟨w, hvw, -⟩ := TransGen.head'_iff.mp hvv
  exact hD v ((transGen_alg1ModifiedDAG hvv).resolve_left hvw.1)

end SWIGAndSurgery

/-! ### 2. Combinatorial Acyclicity and Ancestral Moral-Cut Criteria -/

section CombinatorialEngines

lemma isAcyclic_of_topoRank {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ ⦃u v : V⦄, D.Adj u v → f u < f v) : D.IsAcyclic := by
  have hlt : ∀ {u v : V}, TransGen D.Adj u v → f u < f v := by
    intro u v ht
    induction ht with
    | single h => exact hf h
    | tail _ h ih => exact ih.trans (hf h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)

lemma dSeparated_of_ancestral_moral_cut {V : Type*} {D : Digraph V} (hD : D.IsAcyclic)
    {A B C : Set V} (S₀ U R : Finset V)
    (hAU : A ⊆ (U : Set V)) (hBU : B ⊆ (U : Set V)) (hCU : C ⊆ (U : Set V))
    (hSC : (S₀ : Set V) ⊆ C) (hAR : ∀ a ∈ A, a ∉ S₀ → a ∈ R) (hBR : ∀ b ∈ B, b ∉ R)
    (hcut : (∀ v : V, v ∈ U → ∀ u : V, D.Adj u v → u ∈ U) ∧
      (∀ x : V, x ∈ U → x ∈ R → x ∉ S₀ → ∀ z : V, z ∈ U → z ∉ S₀ →
        (D.Adj x z ∨ D.Adj z x ∨ ∃ w : V, (D.Adj x w ∧ D.Adj z w) ∧ w ∈ U) → z ∈ R)) :
    D.DSeparated A B C := by
  rw [hD.dSeparated_iff_separates_moralGraph_induce_ancestralClosure]
  unfold SimpleGraph.SetSeparates
  let U₀ : Set V := D.ancestralClosure (A ∪ B ∪ C)
  have hU_anc : D.IsAncestral (U : Set V) := fun u v huv hv ↦ hcut.1 v hv u huv
  have hABCU : A ∪ B ∪ C ⊆ (U : Set V) := Set.union_subset (Set.union_subset hAU hBU) hCU
  have hU₀U : U₀ ⊆ (U : Set V) :=
    (ancestralClosure_mono hABCU).trans (isAncestral_iff_ancestralClosure_eq.mp hU_anc).le
  have hwalk : ∀ {x z : U₀} (p : (D.induce U₀).moralGraph.Walk x z),
      (∀ v ∈ p.support, v.1 ∉ S₀) → x.1 ∈ R → z.1 ∈ R := by
    intro x z p
    induction p with
    | nil => exact fun _ hx ↦ hx
    | @cons x m z hxm q ih =>
      intro hp hxR
      have hxS : x.1 ∉ S₀ := hp x (SimpleGraph.Walk.start_mem_support _)
      have hmS : m.1 ∉ S₀ := hp m (List.mem_cons_of_mem _ q.start_mem_support)
      have hmor :
          D.Adj x.1 m.1 ∨ D.Adj m.1 x.1 ∨ ∃ w : V, (D.Adj x.1 w ∧ D.Adj m.1 w) ∧ w ∈ U := by
        rcases (moralGraph_adj _ x m).mp hxm with ⟨-, h₁ | h₂ | ⟨w, hw₁, hw₂⟩⟩
        exacts [.inl (induce_adj.mp h₁), .inr (.inl (induce_adj.mp h₂)),
          .inr (.inr ⟨w.1, ⟨induce_adj.mp hw₁, induce_adj.mp hw₂⟩, hU₀U w.2⟩)]
      exact ih (fun v hv ↦ hp v (List.mem_cons_of_mem _ hv))
        (hcut.2 x.1 (hU₀U x.2) hxR hxS m.1 (hU₀U m.2) hmS hmor)
  intro a ha b hb p
  by_contra hno
  have hp : ∀ v ∈ p.support, v.1 ∉ S₀ := fun v hv hvS ↦ hno ⟨v, hv, hSC hvS⟩
  exact hBR b.1 hb (hwalk p hp (hAR a.1 ha (hp a p.start_mem_support)))

lemma dSeparated_of_moral_cut_subset {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {A B C : Set V} (S₀ R : Finset V) (hSC : (S₀ : Set V) ⊆ C)
    (hAR : ∀ a ∈ A, a ∉ S₀ → a ∈ R) (hBR : ∀ b ∈ B, b ∉ R)
    (hcut : ∀ x : V, x ∈ R → x ∉ S₀ → ∀ z : V, z ∉ S₀ →
      (D.Adj x z ∨ D.Adj z x ∨ ∃ w : V, D.Adj x w ∧ D.Adj z w) → z ∈ R) :
    D.DSeparated A B C := by
  let _ := Fintype.ofFinite V
  exact dSeparated_of_ancestral_moral_cut hD S₀ Finset.univ R
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    hSC hAR hBR ⟨fun _ _ _ _ ↦ Finset.mem_univ _,
      fun x _ hxR hxS z _ hzS hmor ↦ hcut x hxR hxS z hzS
        (hmor.imp id (Or.imp id fun ⟨w, hw, _⟩ ↦ ⟨w, hw⟩))⟩

end CombinatorialEngines

end Papers.arxiv_2410_01000
