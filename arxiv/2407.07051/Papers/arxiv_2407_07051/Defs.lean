module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Counting Small Induced Subgraphs

This module defines the fundamental graph-theoretic objects of Curticapean and Neuen,
*Counting Small Induced Subgraphs: Hardness via Fourier Analysis* (`arXiv:2407.07051v3`):

* Graph invariants (`GraphInvariant`), graph properties (`IsGraphProperty`), `k`-vertex graph
  invariants (`IsKVertexInvariant`), slices (`GraphInvariant.slice`), `k`-triviality
  (`IsKTrivial`), and meagerness (`IsMeager`), from Section 2.1.
* Support (`GraphInvariant.supp`), Hamming weight set (`GraphInvariant.hwSet`), avoided Hamming
  weights (`GraphInvariant.avoidedHW`, `β_Φ`), image-size parameter
  (`GraphInvariant.imageSizeSubOne`, `ι_Φ`), complementation (`GraphInvariant.compl`), pointwise
  product (`GraphInvariant.mul`), relabeling (`GraphInvariant.relabel`), edge-monotonicity
  (`IsMonotoneProp`, `IsMonotoneInv`), hereditariness (`IsHereditary`), full symmetry
  (`IsFullySymmetric`), and the all-even property (`allEvenProp`, `Φ_even`).
* Induced subgraph counts `#IndSub(Φ → G)` (`indSubCount`), unlabeled graph classes on `Fin k`
  (`UnlabeledGraph k`), and alternating enumerators `Φ↓(H)` (`altEnum`, Definition 3.1,
  `def:alt-enum`), together with Fact A.4 (`fact:slice-restriction`).
* Vertex-colored graphs (`ColoredGraph`), colorful and canonically colored graphs, color/edge
  deletions `G_{\setminus X, Y}`, `H`-colored graphs, colorful subgraph counts `#Sub(H → G)`
  (`colSubCount`), and Fact A.1 (`fact:colsub-preprocess`).
-/

public section

namespace Papers.arxiv_2407_07051

open SimpleGraph Finset

/-! ### Edge-Induced Spanning Subgraphs and Graph Isomorphism Classes -/

section GraphBasics

variable {V W : Type*}

/-- The spanning subgraph `G[S]` of a complete or arbitrary graph with vertex set `V` and edge set
`S : Finset (Sym2 V)` (ignoring any diagonal elements of `S`). For `S ⊆ E(H)`, this is the
edge-induced spanning subgraph `H[S] = (V(H), S)` of Section 2.1. -/
def edgeSubgraph (V : Type*) (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelEdgeSubgraph [DecidableEq V] (S : Finset (Sym2 V)) :
    DecidableRel (edgeSubgraph V S).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ S))

@[simp] theorem edgeSubgraph_adj {S : Finset (Sym2 V)} {u v : V} :
    (edgeSubgraph V S).Adj u v ↔ u ≠ v ∧ s(u, v) ∈ S := by
  rfl

theorem edgeSubgraph_le_iff {S : Finset (Sym2 V)} {G : SimpleGraph V} :
    edgeSubgraph V S ≤ G ↔ ∀ e ∈ S, ¬e.IsDiag → e ∈ G.edgeSet := by
  constructor
  · intro h e he hnd
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      exact h ⟨huv, he⟩
  · intro h u v ⟨huv, he⟩
    exact h s(u, v) he (by simpa [Sym2.mk_isDiag_iff] using huv)

theorem edgeFinset_edgeSubgraph_of_subset [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {S : Finset (Sym2 V)} (hS : S ⊆ H.edgeFinset) :
    (edgeSubgraph V S).edgeFinset = S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, edgeSubgraph_adj]
    constructor
    · exact fun h => h.2
    · intro he
      have hH : H.Adj u v := mem_edgeFinset.mp (hS he)
      exact ⟨hH.ne, he⟩

theorem edgeSubgraph_edgeFinset [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : edgeSubgraph V H.edgeFinset = H := by
  ext u v
  simp only [edgeSubgraph_adj, mem_edgeFinset, mem_edgeSet]
  exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩

theorem edgeSubgraph_le_of_subset {S T : Finset (Sym2 V)} (hST : S ⊆ T) :
    edgeSubgraph V S ≤ edgeSubgraph V T :=
  fun _ _ ⟨hne, hmem⟩ => ⟨hne, hST hmem⟩

theorem edgeSubgraph_empty (V : Type*) : edgeSubgraph V ∅ = ⊥ := by
  ext u v
  simp

theorem edgeSubgraph_top_edgeFinset [Fintype V] [DecidableEq V] :
    edgeSubgraph V (⊤ : SimpleGraph V).edgeFinset = ⊤ :=
  edgeSubgraph_edgeFinset ⊤

/-- Embedding `Sym2 V ↪ Sym2 W` induced by a vertex embedding `f : V ↪ W`. -/
def sym2MapEmbedding (f : V ↪ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

@[simp] theorem sym2MapEmbedding_apply (f : V ↪ W) (e : Sym2 V) :
    sym2MapEmbedding f e = Sym2.map f e := by
  rfl

/-- Mapping an edge set along a bijection `e : V ≃ W` yields an isomorphic spanning subgraph. -/
def edgeSubgraphIsoEquiv (e : V ≃ W) (S : Finset (Sym2 V)) :
    edgeSubgraph V S ≃g edgeSubgraph W (S.map (sym2MapEmbedding e.toEmbedding)) where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    simp only [edgeSubgraph_adj, Finset.mem_map, sym2MapEmbedding_apply]
    constructor
    · rintro ⟨hne, a, ha, hae⟩
      have hne' : u ≠ v := fun h => hne (congrArg e h)
      have ha_eq : a = s(u, v) := by
        apply Sym2.map.injective e.injective
        simpa using hae
      exact ⟨hne', ha_eq ▸ ha⟩
    · rintro ⟨hne, hmem⟩
      exact ⟨e.injective.ne hne, s(u, v), hmem, rfl⟩

/-- The setoid of graph isomorphism on `SimpleGraph (Fin k)`. -/
def isoSetoid (k : ℕ) : Setoid (SimpleGraph (Fin k)) where
  r G H := Nonempty (G ≃g H)
  iseqv :=
    ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

theorem isoSetoid_r_iff {k : ℕ} {G H : SimpleGraph (Fin k)} :
    (isoSetoid k).r G H ↔ Nonempty (G ≃g H) := by
  rfl

theorem isoSetoid_mk_eq_iff {k : ℕ} {G H : SimpleGraph (Fin k)} :
    Quotient.mk (isoSetoid k) G = Quotient.mk (isoSetoid k) H ↔ Nonempty (G ≃g H) := by
  rw [Quotient.eq]
  exact isoSetoid_r_iff

/-- Unlabeled `k`-vertex simple graphs: isomorphism classes of `SimpleGraph (Fin k)`. -/
abbrev UnlabeledGraph (k : ℕ) : Type := Quotient (isoSetoid k)

/-- The finite type of isomorphism classes of `k`-vertex graphs. -/
noncomputable instance instFintypeUnlabeledGraph (k : ℕ) : Fintype (UnlabeledGraph k) := by
  classical
  exact Quotient.fintype (isoSetoid k)

/-- The complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b` (Section 2.1). -/
def completeBipartiteGraph (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨fun _ _ h => h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

@[simp] theorem completeBipartiteGraph_adj {a b : ℕ} {u v : Fin a ⊕ Fin b} :
    (completeBipartiteGraph a b).Adj u v ↔
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  rfl

/-- The complete bipartite graph `K_{a, b}` has `a * b` edges. -/
theorem completeBipartiteGraph_card_edgeFinset (a b : ℕ)
    [DecidableRel (completeBipartiteGraph a b).Adj] :
    (completeBipartiteGraph a b).edgeFinset.card = a * b := by
  have hcard : (completeBipartiteGraph a b).edgeFinset.card =
      (Finset.univ : Finset (Fin a × Fin b)).card := by
    symm
    refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
    · intro p _
      simp [SimpleGraph.mem_edgeFinset]
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact (Sum.inl_ne_inr h1).elim
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : (completeBipartiteGraph a b).Adj u v := SimpleGraph.mem_edgeFinset.mp he
        cases u with
        | inl i =>
          cases v with
          | inl _ => simp at huv
          | inr j => exact ⟨(i, j), Finset.mem_univ _, rfl⟩
        | inr j =>
          cases v with
          | inl i => exact ⟨(i, j), Finset.mem_univ _, Sym2.eq_swap⟩
          | inr _ => simp at huv
  simpa using hcard

/-- A finite simple graph `F` is isomorphic to a subgraph of `G` (`F ⊆ G` up to isomorphism,
i.e., `Nonempty (SimpleGraph.Copy F G)`). -/
def HasSubgraphCopy (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  Nonempty (SimpleGraph.Copy F G)

theorem hasSubgraphCopy_iff_exists_emb {F : SimpleGraph W} {G : SimpleGraph V} :
    HasSubgraphCopy F G ↔ ∃ f : W ↪ V, ∀ u v, F.Adj u v → G.Adj (f u) (f v) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.toEmbedding, fun _ _ h => c.toHom.map_rel h⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨⟨f, fun {_ _} h => hf _ _ h⟩, f.injective⟩⟩

theorem HasSubgraphCopy.trans {U : Type*} {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} (h₁ : HasSubgraphCopy F H) (h₂ : HasSubgraphCopy H G) :
    HasSubgraphCopy F G := by
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  exact ⟨c₂.comp c₁⟩

theorem HasSubgraphCopy.of_le {F G : SimpleGraph V} (h : F ≤ G) : HasSubgraphCopy F G :=
  hasSubgraphCopy_iff_exists_emb.mpr ⟨Function.Embedding.refl V, fun _ _ hadj => h hadj⟩

theorem HasSubgraphCopy.of_iso_left {U : Type*} {F₁ : SimpleGraph U} {F₂ : SimpleGraph W}
    {G : SimpleGraph V} (e : F₁ ≃g F₂) (h : HasSubgraphCopy F₂ G) : HasSubgraphCopy F₁ G := by
  obtain ⟨c⟩ := h
  exact ⟨c.comp e.toCopy⟩

theorem HasSubgraphCopy.of_iso_right {U : Type*} {F : SimpleGraph W} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph U} (h : HasSubgraphCopy F G₁) (e : G₁ ≃g G₂) : HasSubgraphCopy F G₂ := by
  obtain ⟨c⟩ := h
  exact ⟨e.toCopy.comp c⟩

theorem HasSubgraphCopy.card_edgeFinset_le [Fintype W] [Fintype V] {F : SimpleGraph W}
    {G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj] (h : HasSubgraphCopy F G) :
    F.edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  obtain ⟨f, hf⟩ := hasSubgraphCopy_iff_exists_emb.mp h
  let φ : Sym2 W ↪ Sym2 V := sym2MapEmbedding f
  have hsub : F.edgeFinset.map φ ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
    induction a using Sym2.ind with
    | _ u v =>
      have huv : F.Adj u v := mem_edgeFinset.mp ha
      simpa [φ, mem_edgeFinset] using hf u v huv
  calc F.edgeFinset.card = (F.edgeFinset.map φ).card := (Finset.card_map φ).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub

/-- `F` appears as an induced subgraph of `G` (`H ⊴ G`, i.e., `Nonempty (F ↪g G)`). -/
def HasInducedCopy (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  Nonempty (F ↪g G)

theorem hasInducedCopy_iff {F : SimpleGraph W} {G : SimpleGraph V} :
    HasInducedCopy F G ↔ Nonempty (F ↪g G) := by
  rfl

theorem hasInducedCopy_iff_exists_finset [Finite V] {F : SimpleGraph W} {G : SimpleGraph V} :
    HasInducedCopy F G ↔ ∃ X : Finset V, Nonempty (F ≃g G.induce (X : Set V)) := by
  classical
  constructor
  · rintro ⟨e⟩
    have : Finite W := Finite.of_injective e e.injective
    let _ : Fintype W := Fintype.ofFinite W
    refine ⟨Finset.univ.image e, ⟨?_⟩⟩
    refine
      { toFun := fun w => ⟨e w, by simp⟩
        invFun := fun v => (Finset.mem_image.mp v.2).choose
        left_inv := fun w => e.injective (Finset.mem_image.mp (Finset.mem_image_of_mem e
          (Finset.mem_univ w))).choose_spec.2
        right_inv := fun v => Subtype.ext (Finset.mem_image.mp v.2).choose_spec.2
        map_rel_iff' := fun {a b} => e.map_rel_iff }
  · rintro ⟨X, ⟨e⟩⟩
    exact ⟨(SimpleGraph.Embedding.induce (X : Set V)).comp e.toEmbedding⟩

end GraphBasics

/-! ### Graph Invariants, Properties, and Slices (Section 2.1) -/

section GraphInvariants

/-- A *graph invariant* `Φ` over a coefficient type `R` assigns a value in `R` to every finite
simple graph on `Fin k` (`k : ℕ`) that is invariant under graph isomorphism (Section 2.1).
Evaluating `Φ` on an arbitrary finite simple graph `G : SimpleGraph V` is defined canonically via
`GraphInvariant.eval` and is independent of the choice of vertex enumeration. -/
@[ext]
structure GraphInvariant (R : Type*) where
  /-- Value on simple graphs with vertex set `Fin k`. -/
  toFun : (k : ℕ) → SimpleGraph (Fin k) → R
  /-- Invariance under graph isomorphism on `Fin k`. -/
  map_iso : ∀ {k : ℕ} {G H : SimpleGraph (Fin k)}, Nonempty (G ≃g H) → toFun k G = toFun k H

namespace GraphInvariant

variable {R S : Type*}

/-- Canonical evaluation of a graph invariant on any finite simple graph `G : SimpleGraph V`.
Because `Φ.map_iso` asserts isomorphism invariance, the result is independent of the chosen
equivalence `V ≃ Fin (Nat.card V)`. -/
noncomputable def eval {V : Type*} [Finite V] (Φ : GraphInvariant R) (G : SimpleGraph V) : R :=
  let e : V ≃ Fin (Nat.card V) := (Finite.equivFin V)
  Φ.toFun (Nat.card V) (G.map e.toEmbedding)

private theorem toFun_congr_finCongr (Φ : GraphInvariant R) {m n : ℕ} (h : m = n)
    (G : SimpleGraph (Fin m)) :
    Φ.toFun m G = Φ.toFun n (G.map (finCongr h).toEmbedding) := by
  subst h
  exact Φ.map_iso ⟨SimpleGraph.Iso.map (finCongr rfl) G⟩

/-- Evaluation is invariant under graph isomorphisms between arbitrary finite vertex types. -/
theorem eval_congr {V W : Type*} [Finite V] [Finite W] (Φ : GraphInvariant R)
    {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H) : Φ.eval G = Φ.eval H := by
  have hcard : Nat.card V = Nat.card W := Nat.card_congr iso.toEquiv
  let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let eW : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let hcast : Fin (Nat.card V) ≃ Fin (Nat.card W) := finCongr hcard
  have hG : G ≃g G.map eV.toEmbedding := SimpleGraph.Iso.map eV G
  have hH : H ≃g H.map eW.toEmbedding := SimpleGraph.Iso.map eW H
  have hmap : (G.map eV.toEmbedding).map hcast.toEmbedding ≃g H.map eW.toEmbedding :=
    ((SimpleGraph.Iso.map hcast _).symm.trans hG.symm).trans (iso.trans hH)
  exact (Φ.toFun_congr_finCongr hcard _).trans (Φ.map_iso ⟨hmap⟩)

/-- Evaluating on `SimpleGraph (Fin k)` agrees with `Φ.toFun k`. -/
@[simp] theorem eval_fin (Φ : GraphInvariant R) {k : ℕ} (G : SimpleGraph (Fin k)) :
    Φ.eval G = Φ.toFun k G := by
  have hcard : Nat.card (Fin k) = k := Nat.card_fin k
  let e : Fin k ≃ Fin (Nat.card (Fin k)) := Finite.equivFin (Fin k)
  unfold eval
  let hcast : Fin (Nat.card (Fin k)) ≃ Fin k := finCongr hcard
  have hiso : (G.map e.toEmbedding).map hcast.toEmbedding ≃g G :=
    (SimpleGraph.Iso.map hcast _).symm.trans (SimpleGraph.Iso.map e G).symm
  exact (Φ.toFun_congr_finCongr hcard _).trans (Φ.map_iso ⟨hiso⟩)

/-- Lift a `GraphInvariant R` to unlabeled `k`-vertex graphs `UnlabeledGraph k`. -/
def onUnlabeled (Φ : GraphInvariant R) (k : ℕ) : UnlabeledGraph k → R :=
  Quotient.lift (Φ.toFun k) fun _ _ h => Φ.map_iso h

@[simp] theorem onUnlabeled_mk (Φ : GraphInvariant R) {k : ℕ} (G : SimpleGraph (Fin k)) :
    Φ.onUnlabeled k (Quotient.mk (isoSetoid k) G) = Φ.toFun k G := by
  rfl

/-- `Φ` is a *graph property* if it takes values in `{0, 1}` (Section 2.1). -/
def IsGraphProperty [Zero R] [One R] (Φ : GraphInvariant R) : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), Φ.toFun k G = 0 ∨ Φ.toFun k G = 1

theorem isGraphProperty_iff [Zero R] [One R] {Φ : GraphInvariant R} :
    Φ.IsGraphProperty ↔ ∀ (k : ℕ) (G : SimpleGraph (Fin k)), Φ.toFun k G = 0 ∨ Φ.toFun k G = 1 := by
  rfl

/-- `Φ` is a *`k`-vertex graph invariant* if `Φ(G) = 0` whenever `|V(G)| ≠ k` (Section 2.1). -/
def IsKVertex [Zero R] (k : ℕ) (Φ : GraphInvariant R) : Prop :=
  ∀ (m : ℕ), m ≠ k → ∀ (G : SimpleGraph (Fin m)), Φ.toFun m G = 0

theorem isKVertex_iff [Zero R] {k : ℕ} {Φ : GraphInvariant R} :
    Φ.IsKVertex k ↔ ∀ (m : ℕ), m ≠ k → ∀ (G : SimpleGraph (Fin m)), Φ.toFun m G = 0 := by
  rfl

/-- The *`k`-th slice* `Φ^{(k)}` of a graph invariant `Φ` (Section 2.1). -/
def slice [Zero R] (Φ : GraphInvariant R) (k : ℕ) : GraphInvariant R where
  toFun m G := if m = k then Φ.toFun m G else 0
  map_iso {m} {G} {H} h := by
    split_ifs
    · exact Φ.map_iso h
    · rfl

@[simp] theorem slice_toFun_self [Zero R] (Φ : GraphInvariant R) {k : ℕ}
    (G : SimpleGraph (Fin k)) : (Φ.slice k).toFun k G = Φ.toFun k G := by
  simp [slice]

theorem slice_toFun_ne [Zero R] (Φ : GraphInvariant R) {k m : ℕ} (hm : m ≠ k)
    (G : SimpleGraph (Fin m)) : (Φ.slice k).toFun m G = 0 := by
  simp [slice, hm]

theorem slice_isKVertex [Zero R] (Φ : GraphInvariant R) (k : ℕ) :
    (Φ.slice k).IsKVertex k :=
  fun _ hm G => Φ.slice_toFun_ne hm G

theorem slice_eval_of_card_eq [Zero R] {V : Type*} [Finite V] (Φ : GraphInvariant R) {k : ℕ}
    (G : SimpleGraph V) (hk : Nat.card V = k) : (Φ.slice k).eval G = Φ.eval G := by
  unfold eval
  simp only [slice, hk, ↓reduceIte]

theorem slice_eval_of_card_ne [Zero R] {V : Type*} [Finite V] (Φ : GraphInvariant R) {k : ℕ}
    (G : SimpleGraph V) (hk : Nat.card V ≠ k) : (Φ.slice k).eval G = 0 := by
  unfold eval
  simp only [slice, hk, ↓reduceIte]

theorem IsGraphProperty.slice [Zero R] [One R] {Φ : GraphInvariant R} (hΦ : Φ.IsGraphProperty)
    (k : ℕ) : (Φ.slice k).IsGraphProperty := by
  intro m G
  by_cases hm : m = k
  · subst hm; simpa using hΦ m G
  · left; exact Φ.slice_toFun_ne hm G

/-- `Φ` is *`k`-trivial* if it is constant on all `k`-vertex graphs (Section 2.1). -/
def IsKTrivial (k : ℕ) (Φ : GraphInvariant R) : Prop :=
  ∃ c : R, ∀ G : SimpleGraph (Fin k), Φ.toFun k G = c

theorem isKTrivial_iff {k : ℕ} {Φ : GraphInvariant R} :
    Φ.IsKTrivial k ↔ ∃ c : R, ∀ G : SimpleGraph (Fin k), Φ.toFun k G = c := by
  rfl

/-- `Φ` is *meager* if it is `k`-trivial for all but finitely many `k` (Section 2.1). -/
def IsMeager (Φ : GraphInvariant R) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, Φ.IsKTrivial k

/-- Equivalence characterization of `GraphInvariant.IsMeager`. -/
theorem isMeager_iff {Φ : GraphInvariant R} :
    Φ.IsMeager ↔ ∃ k₀ : ℕ, ∀ k ≥ k₀, Φ.IsKTrivial k := by
  rfl

/-- A `k`-vertex graph invariant is *non-trivial* on `k`-vertex graphs iff two `k`-vertex graphs
receive distinct values. -/
theorem not_isKTrivial_iff {k : ℕ} {Φ : GraphInvariant R} :
    ¬Φ.IsKTrivial k ↔ ∃ G H : SimpleGraph (Fin k), Φ.toFun k G ≠ Φ.toFun k H := by
  constructor
  · intro h
    by_contra! hall
    exact h ⟨Φ.toFun k ⊥, fun G => hall G ⊥⟩
  · rintro ⟨G, H, hne⟩ ⟨c, hc⟩
    exact hne ((hc G).trans (hc H).symm)

/-- The *support* `supp_k(Φ)` of `Φ` on labeled `k`-vertex graphs (Section 4.1). -/
noncomputable def supp [Zero R] (Φ : GraphInvariant R) (k : ℕ) : Finset (SimpleGraph (Fin k)) := by
  classical
  exact Finset.univ.filter fun G => Φ.toFun k G ≠ 0

theorem mem_supp_iff [Zero R] {Φ : GraphInvariant R} {k : ℕ} {G : SimpleGraph (Fin k)} :
    G ∈ Φ.supp k ↔ Φ.toFun k G ≠ 0 := by
  classical
  simp [supp]

/-- The *Hamming weight set* `hw_k(Φ) = {|E(H)| | H on Fin k, Φ(H) ≠ 0}` (Section 4.4). -/
noncomputable def hwSet [Zero R] (Φ : GraphInvariant R) (k : ℕ) : Finset ℕ := by
  classical
  exact (Φ.supp k).image fun G => G.edgeFinset.card

theorem mem_hwSet_iff [Zero R] {Φ : GraphInvariant R} {k w : ℕ} :
    w ∈ Φ.hwSet k ↔ ∃ G : SimpleGraph (Fin k),
      Φ.toFun k G ≠ 0 ∧ (by classical exact G.edgeFinset.card) = w := by
  classical
  simp [hwSet, mem_supp_iff]

/-- The number `β_Φ(k)` of avoided Hamming weights on `k`-vertex graphs (`0` if `hw_k(Φ) = ∅`,
else `k.choose 2 + 1 - |hw_k(Φ)|`) (Section 4.4). -/
noncomputable def avoidedHW [Zero R] (Φ : GraphInvariant R) (k : ℕ) : ℕ :=
  if (Φ.hwSet k).card = 0 then 0 else k.choose 2 + 1 - (Φ.hwSet k).card

theorem avoidedHW_eq [Zero R] (Φ : GraphInvariant R) (k : ℕ) :
    Φ.avoidedHW k = if (Φ.hwSet k).card = 0 then 0 else k.choose 2 + 1 - (Φ.hwSet k).card := by
  rfl

/-- The image of `Φ` on `k`-vertex graphs (Section 4.5). -/
noncomputable def imageFinset (Φ : GraphInvariant R) (k : ℕ) : Finset R := by
  classical
  exact Finset.univ.image (Φ.toFun k)

theorem mem_imageFinset_iff {Φ : GraphInvariant R} {k : ℕ} {a : R} :
    a ∈ Φ.imageFinset k ↔ ∃ G : SimpleGraph (Fin k), Φ.toFun k G = a := by
  classical
  simp [imageFinset]

/-- The image-size parameter `ι_Φ(k) = |im(Φ^{(k)})| - 1` (Section 4.5). -/
noncomputable def imageSizeSubOne (Φ : GraphInvariant R) (k : ℕ) : ℕ :=
  (Φ.imageFinset k).card - 1

theorem imageSizeSubOne_eq (Φ : GraphInvariant R) (k : ℕ) :
    Φ.imageSizeSubOne k = (Φ.imageFinset k).card - 1 := by
  rfl

theorem imageSizeSubOne_pos_of_not_isKTrivial {Φ : GraphInvariant R} {k : ℕ}
    (h : ¬Φ.IsKTrivial k) : 0 < Φ.imageSizeSubOne k := by
  classical
  obtain ⟨G, H, hne⟩ := not_isKTrivial_iff.mp h
  have hsub : ({Φ.toFun k G, Φ.toFun k H} : Finset R) ⊆ Φ.imageFinset k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_imageFinset_iff.mpr ⟨_, rfl⟩
  have hcard : 2 ≤ (Φ.imageFinset k).card := by
    calc 2 = ({Φ.toFun k G, Φ.toFun k H} : Finset R).card := (Finset.card_pair hne).symm
      _ ≤ (Φ.imageFinset k).card := Finset.card_le_card hsub
  unfold imageSizeSubOne
  omega

/-- The complement invariant `Φ̄(H) = Φ(Hᶜ)` (Section 4.4). -/
def compl (Φ : GraphInvariant R) : GraphInvariant R where
  toFun k G := Φ.toFun k Gᶜ
  map_iso := fun ⟨e⟩ => Φ.map_iso ⟨{
    toEquiv := e.toEquiv
    map_rel_iff' := by
      intro u v
      simp [SimpleGraph.compl_adj, e.map_rel_iff, e.injective.eq_iff] }⟩

@[simp] theorem compl_toFun (Φ : GraphInvariant R) {k : ℕ} (G : SimpleGraph (Fin k)) :
    Φ.compl.toFun k G = Φ.toFun k Gᶜ := by
  rfl

/-- Pointwise product `Φ · Γ` of two graph invariants (Section 5.2). -/
def mul [Mul R] (Φ Γ : GraphInvariant R) : GraphInvariant R where
  toFun k G := Φ.toFun k G * Γ.toFun k G
  map_iso h := by rw [Φ.map_iso h, Γ.map_iso h]

@[simp] theorem mul_toFun [Mul R] (Φ Γ : GraphInvariant R) {k : ℕ} (G : SimpleGraph (Fin k)) :
    (Φ.mul Γ).toFun k G = Φ.toFun k G * Γ.toFun k G := by
  rfl

/-- Relabeling an invariant by `τ : R → S` (`(Φ ∘ τ)(G) = τ(Φ(G))`) (Section 4.5). -/
def relabel (Φ : GraphInvariant R) (τ : R → S) : GraphInvariant S where
  toFun k G := τ (Φ.toFun k G)
  map_iso h := congrArg τ (Φ.map_iso h)

@[simp] theorem relabel_toFun (Φ : GraphInvariant R) (τ : R → S) {k : ℕ}
    (G : SimpleGraph (Fin k)) : (Φ.relabel τ).toFun k G = τ (Φ.toFun k G) := by
  rfl

/-- Cast a `ℤ`- or `ℚ`-valued invariant (or `0-1` property) via any function `f : R → S`. -/
abbrev map (Φ : GraphInvariant R) (f : R → S) : GraphInvariant S :=
  Φ.relabel f

/-- Edge-monotonicity of a graph property on `k`-vertex graphs: closed under deleting edges
(Section 4.2). -/
def IsMonotonePropOn [One R] (k : ℕ) (Φ : GraphInvariant R) : Prop :=
  ∀ G H : SimpleGraph (Fin k), H ≤ G → Φ.toFun k G = 1 → Φ.toFun k H = 1

theorem isMonotonePropOn_iff [One R] {k : ℕ} {Φ : GraphInvariant R} :
    Φ.IsMonotonePropOn k ↔
      ∀ G H : SimpleGraph (Fin k), H ≤ G → Φ.toFun k G = 1 → Φ.toFun k H = 1 := by
  rfl

/-- Monotonicity of a real/rational-valued graph invariant on `k`-vertex graphs: `Φ(H) ≥ Φ(G)`
whenever `H ≤ G` (Section 4.5). -/
def IsMonotoneInvOn [LE R] (k : ℕ) (Φ : GraphInvariant R) : Prop :=
  ∀ G H : SimpleGraph (Fin k), H ≤ G → Φ.toFun k G ≤ Φ.toFun k H

theorem isMonotoneInvOn_iff [LE R] {k : ℕ} {Φ : GraphInvariant R} :
    Φ.IsMonotoneInvOn k ↔
      ∀ G H : SimpleGraph (Fin k), H ≤ G → Φ.toFun k G ≤ Φ.toFun k H := by
  rfl

/-- Hereditary graph property: closed under taking vertex-induced subgraphs (Section 4.1). -/
def IsHereditary [Zero R] [One R] (Φ : GraphInvariant R) : Prop :=
  Φ.IsGraphProperty ∧
    ∀ {k m : ℕ} (G : SimpleGraph (Fin k)) (H : SimpleGraph (Fin m)),
      HasInducedCopy H G → Φ.toFun k G = 1 → Φ.toFun m H = 1

theorem isHereditary_iff [Zero R] [One R] {Φ : GraphInvariant R} :
    Φ.IsHereditary ↔
      Φ.IsGraphProperty ∧
        ∀ {k m : ℕ} (G : SimpleGraph (Fin k)) (H : SimpleGraph (Fin m)),
          HasInducedCopy H G → Φ.toFun k G = 1 → Φ.toFun m H = 1 := by
  rfl

/-- Fully symmetric on `k`-vertex graphs: depends only on the number of edges (Section 4.3). -/
def IsFullySymmetricOn (k : ℕ) (Φ : GraphInvariant R) : Prop :=
  ∀ G H : SimpleGraph (Fin k),
    (by classical exact G.edgeFinset.card) = (by classical exact H.edgeFinset.card) →
      Φ.toFun k G = Φ.toFun k H

theorem isFullySymmetricOn_iff {k : ℕ} {Φ : GraphInvariant R} :
    Φ.IsFullySymmetricOn k ↔
      ∀ (G H : SimpleGraph (Fin k)) [DecidableRel G.Adj] [DecidableRel H.Adj],
        G.edgeFinset.card = H.edgeFinset.card → Φ.toFun k G = Φ.toFun k H := by
  classical
  unfold IsFullySymmetricOn
  constructor
  · intro h G H _ _ hcard
    exact h G H (by convert hcard)
  · intro h G H hcard
    exact h G H (by convert hcard)

/-- The all-even property `Φ_even`: `1` iff every vertex has even degree, `0` otherwise
(Section 5). -/
noncomputable def allEvenProp (R : Type*) [Zero R] [One R] : GraphInvariant R where
  toFun k G := by
    classical
    exact if ∀ v : Fin k, Even (G.degree v) then 1 else 0
  map_iso {k} {G} {H} h := by
    classical
    obtain ⟨e⟩ := h
    have hiff : (∀ v : Fin k, Even (G.degree v)) ↔ (∀ w : Fin k, Even (H.degree w)) := by
      constructor
      · intro hG w
        have hdeg : H.degree w = G.degree (e.symm w) := by
          simp
        rw [hdeg]
        exact hG (e.symm w)
      · intro hH v
        have hdeg : G.degree v = H.degree (e v) := (e.degree_eq v).symm
        rw [hdeg]
        exact hH (e v)
    simp only [hiff]

theorem allEvenProp_eval [Zero R] [One R] {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (allEvenProp R).eval G = if ∀ v : V, Even (G.degree v) then 1 else 0 := by
  classical
  have e : G ≃g G.map (Finite.equivFin V).toEmbedding := SimpleGraph.Iso.map _ G
  unfold eval allEvenProp
  dsimp only
  refine if_congr ?_ rfl rfl
  constructor
  · intro h v
    have hdeg : G.degree v = (G.map (Finite.equivFin V).toEmbedding).degree (e v) := by
      convert (e.degree_eq v).symm
    rw [hdeg]
    convert h (e v)
  · intro h w
    have hdeg : (G.map (Finite.equivFin V).toEmbedding).degree w = G.degree (e.symm w) := by
      convert (e.symm.degree_eq w).symm
    convert (show Even ((G.map (Finite.equivFin V).toEmbedding).degree w) by
      rw [hdeg]; exact h (e.symm w))

theorem allEvenProp_isGraphProperty [Zero R] [One R] : (allEvenProp R).IsGraphProperty := by
  intro k G
  classical
  unfold allEvenProp
  dsimp only
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ### Induced Subgraph Counts `#IndSub(Φ → G)` (Section 2.1) -/

/-- The induced subgraph count `#IndSub(Φ → G) = ∑_{X ⊆ V(G)} Φ(G[X])` (Section 2.1). -/
noncomputable def indSubCount [AddCommMonoid R] {V : Type*} [Fintype V]
    (Φ : GraphInvariant R) (G : SimpleGraph V) : R :=
  ∑ X : Finset V, Φ.eval (G.induce (X : Set V))

/-- For a `k`-vertex graph invariant `Φ`, `#IndSub(Φ → G)` sums only over `k`-element vertex
subsets `X ⊆ V(G)`. -/
theorem indSubCount_eq_sum_powersetCard [AddCommMonoid R] {V : Type*} [Fintype V]
    {Φ : GraphInvariant R} {k : ℕ} (hΦ : Φ.IsKVertex k) (G : SimpleGraph V) :
    Φ.indSubCount G =
      ∑ X ∈ (Finset.univ : Finset V).powersetCard k, Φ.eval (G.induce (X : Set V)) := by
  classical
  unfold indSubCount
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun X _ hX => ?_
  have hne : X.card ≠ k := by
    intro hcard
    exact hX (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hcard⟩)
  unfold eval
  have hcard : Nat.card (X : Set V) ≠ k := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact hne
  exact hΦ _ hcard _

/-- `#IndSub(Φ → G)` is invariant under graph isomorphism of `G`. -/
theorem indSubCount_congr [AddCommMonoid R] {V W : Type*} [Fintype V] [Fintype W]
    (Φ : GraphInvariant R) {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Φ.indSubCount G = Φ.indSubCount H := by
  classical
  unfold indSubCount
  refine Fintype.sum_equiv (Equiv.finsetCongr e.toEquiv) _ _ fun X => ?_
  refine Φ.eval_congr ?_
  exact
    { toFun := fun ⟨v, hv⟩ => ⟨e v, by
        simpa [Equiv.finsetCongr_apply, Finset.mem_map] using hv⟩
      invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
        have hw' : ∃ v ∈ X, e v = w := by simpa [Equiv.finsetCongr_apply] using hw
        rcases hw' with ⟨v, hv, rfl⟩
        simpa using hv⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
      map_rel_iff' := fun {a b} => e.map_rel_iff }

/-- On a `k`-vertex graph `G`, a `k`-vertex invariant `Φ` satisfies `#IndSub(Φ → G) = Φ(G)`. -/
theorem indSubCount_eq_eval_of_card_eq [AddCommMonoid R] {V : Type*} [Fintype V]
    {Φ : GraphInvariant R} {k : ℕ} (hΦ : Φ.IsKVertex k) (G : SimpleGraph V)
    (hcard : Fintype.card V = k) : Φ.indSubCount G = Φ.eval G := by
  classical
  rw [indSubCount_eq_sum_powersetCard hΦ G]
  have hpc : (Finset.univ : Finset V).powersetCard k = {Finset.univ} := by
    ext X
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Finset.eq_univ_of_card X (h.trans hcard.symm), fun h => h ▸ hcard⟩
  rw [hpc, Finset.sum_singleton]
  refine Φ.eval_congr ?_
  exact
    { toFun := fun v => v.1
      invFun := fun v => ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-- Induced subgraph count as a `GraphInvariant R` (`#IndSub(Φ → ⋆)`). -/
noncomputable def indSubInvariant [AddCommMonoid R] (Φ : GraphInvariant R) : GraphInvariant R where
  toFun _ G := Φ.indSubCount G
  map_iso := fun ⟨e⟩ => Φ.indSubCount_congr e

@[simp] theorem indSubInvariant_eval [AddCommMonoid R] {V : Type*} [Fintype V]
    (Φ : GraphInvariant R) (G : SimpleGraph V) :
    Φ.indSubInvariant.eval G = Φ.indSubCount G := by
  have e : G ≃g G.map (Finite.equivFin V).toEmbedding := SimpleGraph.Iso.map _ G
  unfold eval indSubInvariant
  dsimp only
  exact (Φ.indSubCount_congr e).symm

/-- Decomposition `#IndSub(Φ → G) = ∑_{X ∈ powersetCard k} #IndSub(Φ → G[X])` for a `k`-vertex
invariant `Φ` (used in Corollary 3.6, `cor:phi=sub`). -/
theorem indSubCount_eq_sum_induce [AddCommMonoid R] {V : Type*} [Fintype V]
    {Φ : GraphInvariant R} {k : ℕ} (hΦ : Φ.IsKVertex k) (G : SimpleGraph V) :
    Φ.indSubCount G =
      ∑ X ∈ (Finset.univ : Finset V).powersetCard k, Φ.indSubCount (G.induce (X : Set V)) := by
  rw [indSubCount_eq_sum_powersetCard hΦ G]
  refine Finset.sum_congr rfl fun X hX => ?_
  have hcard : Fintype.card (X : Set V) = k := by
    simpa using (Finset.mem_powersetCard.mp hX).2
  exact (indSubCount_eq_eval_of_card_eq hΦ (G.induce (X : Set V)) hcard).symm

/-! ### Alternating Enumerators (Definition 3.1, `def:alt-enum`) -/

/-- The *alternating enumerator* of a graph invariant `Φ` on a finite graph `H` (Definition 3.1,
`def:alt-enum`):
`Φ↓(H) = (-1)^|E(H)| ∑_{S ⊆ E(H)} (-1)^|S| · Φ(H[S])`. -/
noncomputable def altEnum [CommRing R] {V : Type*} [Fintype V]
    (Φ : GraphInvariant R) (H : SimpleGraph V) : R := by
  classical
  exact (-1 : R) ^ H.edgeFinset.card *
    ∑ S ∈ H.edgeFinset.powerset, (-1 : R) ^ S.card * Φ.eval (edgeSubgraph V S)

theorem altEnum_eq_sum_sub [CommRing R] {V : Type*} [Fintype V]
    (Φ : GraphInvariant R) (H : SimpleGraph V) [DecidableRel H.Adj] :
    Φ.altEnum H =
      ∑ S ∈ H.edgeFinset.powerset,
        (-1 : R) ^ (H.edgeFinset.card - S.card) * Φ.eval (edgeSubgraph V S) := by
  classical
  unfold altEnum
  have hfe : ∀ inst₁ inst₂ : Fintype H.edgeSet,
      @SimpleGraph.edgeFinset V H inst₁ = @SimpleGraph.edgeFinset V H inst₂ := fun _ _ => by
    congr 1
    exact Subsingleton.elim _ _
  rw [Finset.mul_sum]
  refine Finset.sum_congr (congrArg Finset.powerset (hfe _ _)) fun S hS => ?_
  rw [hfe _ (inferInstance : Fintype H.edgeSet)]
  have hle : S.card ≤ H.edgeFinset.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
  rw [← mul_assoc]
  congr 1
  rw [← pow_add]
  have hpar : H.edgeFinset.card + S.card = (H.edgeFinset.card - S.card) + 2 * S.card := by omega
  rw [hpar, pow_add, pow_mul]
  simp

/-- The alternating enumerator `Φ↓` is isomorphism-invariant. -/
theorem altEnum_congr [CommRing R] {V W : Type*} [Fintype V] [Fintype W]
    (Φ : GraphInvariant R) {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Φ.altEnum G = Φ.altEnum H := by
  classical
  unfold altEnum
  let φ : Sym2 V ↪ Sym2 W := sym2MapEmbedding e.toEquiv.toEmbedding
  let ψ : Sym2 W ↪ Sym2 V := sym2MapEmbedding e.symm.toEquiv.toEmbedding
  have hψφ : ∀ x : Sym2 V, ψ (φ x) = x := by
    intro x
    induction x using Sym2.ind with
    | _ u v => simp [φ, ψ]
  have hφψ : ∀ y : Sym2 W, φ (ψ y) = y := by
    intro y
    induction y using Sym2.ind with
    | _ u v => simp [φ, ψ]
  have hedge : G.edgeFinset.map φ = H.edgeFinset := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_map, mem_edgeFinset, mem_edgeSet, φ, sym2MapEmbedding_apply]
      constructor
      · rintro ⟨a, ha, hae⟩
        induction a using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := ha
          have hrel := e.map_rel_iff.mpr hxy
          have : s(e x, e y) = s(u, v) := by simpa using hae
          rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hrel
          · exact hrel.symm
      · intro huv
        refine ⟨s(e.symm u, e.symm v), e.symm.map_rel_iff.mpr huv, ?_⟩
        simp
  have hedge' : H.edgeFinset.map ψ = G.edgeFinset := by
    rw [← hedge, Finset.map_map]
    ext x
    simp [hψφ]
  have hcard : G.edgeFinset.card = H.edgeFinset.card := by
    rw [← hedge, Finset.card_map]
  rw [hcard]
  congr 1
  refine Finset.sum_nbij' (fun S => S.map φ) (fun T => T.map ψ) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    rw [← hedge]
    exact Finset.map_subset_map.mpr hS
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    rw [← hedge']
    exact Finset.map_subset_map.mpr hT
  · intro S _
    rw [Finset.map_map]
    ext x; simp [hψφ]
  · intro T _
    rw [Finset.map_map]
    ext y; simp [hφψ]
  · intro S _
    rw [Finset.card_map]
    congr 1
    exact Φ.eval_congr (edgeSubgraphIsoEquiv e.toEquiv S)

/-- The alternating enumerator `Φ↓` packaged as a `GraphInvariant R`. -/
noncomputable def altEnumInvariant [CommRing R] (Φ : GraphInvariant R) : GraphInvariant R where
  toFun _ H := Φ.altEnum H
  map_iso := fun ⟨e⟩ => Φ.altEnum_congr e

@[simp] theorem altEnumInvariant_eval [CommRing R] {V : Type*} [Fintype V]
    (Φ : GraphInvariant R) (H : SimpleGraph V) :
    Φ.altEnumInvariant.eval H = Φ.altEnum H := by
  have e : H ≃g H.map (Finite.equivFin V).toEmbedding := SimpleGraph.Iso.map _ H
  unfold eval altEnumInvariant
  dsimp only
  exact (Φ.altEnum_congr e).symm

/-- **Fact A.4 (`fact:slice-restriction`)**: For every graph invariant `Φ` and `k ≥ 1`,
`(Φ^{(k)})↓(H) = Φ↓(H)` for every `k`-vertex graph `H`. -/
theorem altEnum_slice_eq [CommRing R] {V : Type*} [Fintype V] (Φ : GraphInvariant R) {k : ℕ}
    (H : SimpleGraph V) (hcard : Fintype.card V = k) :
    (Φ.slice k).altEnum H = Φ.altEnum H := by
  classical
  unfold altEnum
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  exact Φ.slice_eval_of_card_eq (edgeSubgraph V S) (by rw [Nat.card_eq_fintype_card, hcard])

/-- Ring homomorphisms commute with the alternating enumerator. -/
theorem map_altEnum [CommRing R] [CommRing S] (f : R →+* S) {V : Type*} [Fintype V]
    (Φ : GraphInvariant R) (H : SimpleGraph V) :
    f (Φ.altEnum H) = (Φ.relabel f).altEnum H := by
  classical
  unfold altEnum
  simp only [map_mul, map_pow, map_neg, map_one, map_sum]
  rfl

/-- `Φ↓` on a `k`-vertex graph invariant is a `k`-vertex graph invariant. -/
theorem altEnumInvariant_isKVertex [CommRing R] {Φ : GraphInvariant R} {k : ℕ}
    (hΦ : Φ.IsKVertex k) : Φ.altEnumInvariant.IsKVertex k := by
  classical
  intro m hm H
  change Φ.altEnum H = 0
  unfold altEnum
  suffices hsum :
      ∑ S ∈ H.edgeFinset.powerset, (-1 : R) ^ S.card * Φ.eval (edgeSubgraph (Fin m) S) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [eval_fin, hΦ m hm, mul_zero]

end GraphInvariant

end GraphInvariants

/-! ### Vertex-Colored Graphs and Colorful Subgraph Counts (Appendix A.1) -/

section VertexColoredGraphs

/-- A *vertex-colored graph* with color set `C` is a simple graph `G` on `V` equipped with a
vertex coloring `color : V → C` (Appendix A.1). -/
@[ext]
structure ColoredGraph (C V : Type*) where
  /-- Underlying uncolored simple graph `G°`. -/
  graph : SimpleGraph V
  /-- Vertex coloring `c : V → C`. -/
  color : V → C

namespace ColoredGraph

variable {C V W : Type*}

/-- A colored graph is *colorful* if its coloring is a bijection (Appendix A.1). -/
def IsColorful (G : ColoredGraph C V) : Prop :=
  Function.Bijective G.color

/-- The *canonically colored* version `H^{can}` of an uncolored graph `H` (Appendix A.1):
color set `V` and identity coloring. -/
def canonColor (H : SimpleGraph V) : ColoredGraph V V where
  graph := H
  color := id

@[simp] theorem canonColor_graph (H : SimpleGraph V) : (canonColor H).graph = H := by rfl

@[simp] theorem canonColor_color (H : SimpleGraph V) (v : V) : (canonColor H).color v = v := by rfl

theorem canonColor_isColorful (H : SimpleGraph V) : (canonColor H).IsColorful :=
  Function.bijective_id

/-- A color-preserving graph isomorphism between vertex-colored graphs over color set `C`. -/
structure ColorIso (F : ColoredGraph C V) (H : ColoredGraph C W) where
  /-- Isomorphism of underlying simple graphs. -/
  toIso : F.graph ≃g H.graph
  /-- Color preservation: `c_H (π v) = c_F v`. -/
  map_color : ∀ v : V, H.color (toIso v) = F.color v

/-- A vertex-colored graph `G` on color set `V(H)` is *`H`-colored* if every edge of `G` has
endpoints whose colors are adjacent in `H` (Appendix A.1). -/
def IsHColored (H : SimpleGraph C) (G : ColoredGraph C V) : Prop :=
  ∀ u v : V, G.graph.Adj u v → H.Adj (G.color u) (G.color v)

theorem isHColored_iff {H : SimpleGraph C} {G : ColoredGraph C V} :
    G.IsHColored H ↔ ∀ u v : V, G.graph.Adj u v → H.Adj (G.color u) (G.color v) := by
  rfl

theorem IsHColored.adj {H : SimpleGraph C} {G : ColoredGraph C V} (h : G.IsHColored H)
    {u v : V} (huv : G.graph.Adj u v) : H.Adj (G.color u) (G.color v) :=
  h u v huv

/-- The colored graph `G_{\setminus X, Y}` obtained from `G` by deleting all vertices with colors
in `X ⊆ C` and all edges whose endpoint color-pair lies in `Y ⊆ Sym2 C` (Appendix A.1). -/
def deleteColors (G : ColoredGraph C V) (X : Set C) (Y : Set (Sym2 C)) :
    ColoredGraph C {v : V // G.color v ∉ X} where
  graph :=
    { Adj := fun u v => G.graph.Adj u.1 v.1 ∧ s(G.color u.1, G.color v.1) ∉ Y
      symm := ⟨fun _ _ ⟨hadj, hY⟩ => ⟨hadj.symm, by simpa [Sym2.eq_swap] using hY⟩⟩
      loopless := ⟨fun u h => G.graph.loopless.irrefl u.1 h.1⟩ }
  color := fun u => G.color u.1

@[simp] theorem deleteColors_adj (G : ColoredGraph C V) (X : Set C) (Y : Set (Sym2 C))
    (u v : {v : V // G.color v ∉ X}) :
    (G.deleteColors X Y).graph.Adj u v ↔
      G.graph.Adj u.1 v.1 ∧ s(G.color u.1, G.color v.1) ∉ Y := by rfl

@[simp] theorem deleteColors_color (G : ColoredGraph C V) (X : Set C) (Y : Set (Sym2 C))
    (u : {v : V // G.color v ∉ X}) :
    (G.deleteColors X Y).color u = G.color u.1 := by rfl

/-- For `H : SimpleGraph C`, removing all non-`H`-edges (`X = ∅`, `Y = E(H)ᶜ`) yields an
`H`-colored graph. -/
def restrictToHColors (H : SimpleGraph C) (G : ColoredGraph C V) : ColoredGraph C V where
  graph :=
    { Adj := fun u v => G.graph.Adj u v ∧ H.Adj (G.color u) (G.color v)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun u h => G.graph.loopless.irrefl u h.1⟩ }
  color := G.color

theorem restrictToHColors_isHColored (H : SimpleGraph C) (G : ColoredGraph C V) :
    (restrictToHColors H G).IsHColored H :=
  fun u v h => (h.2 : H.Adj (G.color u) (G.color v))

@[simp] theorem restrictToHColors_adj (H : SimpleGraph C) (G : ColoredGraph C V) (u v : V) :
    (restrictToHColors H G).graph.Adj u v ↔
      G.graph.Adj u v ∧ H.Adj (G.color u) (G.color v) := by rfl

@[simp] theorem restrictToHColors_color (H : SimpleGraph C) (G : ColoredGraph C V) (u : V) :
    (restrictToHColors H G).color u = G.color u := by rfl

/-- A subgraph of `G` (represented as a `SimpleGraph.Subgraph G.graph`) inherits the coloring
of `G` on its vertex subset. -/
def subgraphColored (G : ColoredGraph C V) (F : G.graph.Subgraph) : ColoredGraph C F.verts where
  graph := F.coe
  color := fun v => G.color v.1

@[simp] theorem subgraphColored_graph (G : ColoredGraph C V) (F : G.graph.Subgraph) :
    (G.subgraphColored F).graph = F.coe := by rfl

@[simp] theorem subgraphColored_color (G : ColoredGraph C V) (F : G.graph.Subgraph)
    (v : F.verts) : (G.subgraphColored F).color v = G.color v.1 := by rfl

theorem subgraphColored_adj (G : ColoredGraph C V) (F : G.graph.Subgraph)
    (u v : F.verts) : (G.subgraphColored F).graph.Adj u v ↔ F.Adj u.1 v.1 := by rfl

/-- The *colorful subgraph count* `#Sub(H → G)` for vertex-colored graphs `H` and `G` over the
same color set `C`: the number of subgraphs `F` of `G°` that are color-isomorphic to `H`
(Appendix A.1). -/
noncomputable def colSubCount (H : ColoredGraph C W) (G : ColoredGraph C V) : ℕ :=
  Nat.card {F : G.graph.Subgraph // Nonempty (ColorIso (G.subgraphColored F) H)}

theorem colSubCount_eq_card (H : ColoredGraph C W) (G : ColoredGraph C V) :
    colSubCount H G =
      Nat.card {F : G.graph.Subgraph // Nonempty (ColorIso (G.subgraphColored F) H)} := by rfl

private def colorHomSubgraph (H : SimpleGraph C) (G : ColoredGraph C V)
    (φ : C → V) (hφadj : ∀ c₁ c₂, H.Adj c₁ c₂ → G.graph.Adj (φ c₁) (φ c₂)) :
    G.graph.Subgraph where
  verts := Set.range φ
  Adj u v := ∃ c₁ c₂, φ c₁ = u ∧ φ c₂ = v ∧ H.Adj c₁ c₂
  adj_sub := by rintro u v ⟨c₁, c₂, rfl, rfl, h⟩; exact hφadj c₁ c₂ h
  edge_vert := by rintro u v ⟨c₁, c₂, rfl, rfl, _⟩; exact ⟨c₁, rfl⟩
  symm := ⟨by rintro u v ⟨c₁, c₂, rfl, rfl, h⟩; exact ⟨c₂, c₁, rfl, rfl, h.symm⟩⟩

private def colorHomSubgraphIso (H : SimpleGraph C) (G : ColoredGraph C V)
    (φ : C → V) (hφc : ∀ c, G.color (φ c) = c)
    (hφadj : ∀ c₁ c₂, H.Adj c₁ c₂ → G.graph.Adj (φ c₁) (φ c₂)) :
    ColorIso (G.subgraphColored (colorHomSubgraph H G φ hφadj)) (canonColor H) :=
  have hφinj : Function.Injective φ := fun a b hab => by
    have := congrArg G.color hab
    rwa [hφc a, hφc b] at this
  { toIso :=
      { toFun := fun u => G.color u.1
        invFun := fun c => ⟨φ c, ⟨c, rfl⟩⟩
        left_inv := fun u => Subtype.ext (by
          rcases u.2 with ⟨c, hc⟩
          dsimp only
          rw [← hc, hφc])
        right_inv := fun c => hφc c
        map_rel_iff' := by
          intro u₁ u₂
          rcases u₁ with ⟨v₁, c₁, hc₁⟩
          rcases u₂ with ⟨v₂, c₂, hc₂⟩
          subst hc₁; subst hc₂
          change H.Adj (G.color (φ c₁)) (G.color (φ c₂)) ↔
            ∃ a b, φ a = φ c₁ ∧ φ b = φ c₂ ∧ H.Adj a b
          rw [hφc c₁, hφc c₂]
          constructor
          · intro h
            exact ⟨c₁, c₂, rfl, rfl, h⟩
          · rintro ⟨a, b, ha, hb, hab⟩
            rw [hφinj ha, hφinj hb] at hab
            exact hab }
    map_color := fun _ => rfl }

/-- For a canonically colored graph `H` on `C` and any `C`-colored graph `G`, colorful copies of
`H` in `G` correspond bijectively to color-preserving graph homomorphisms `φ : H →g G°` (i.e.,
vertex-choosing maps `φ : C → V` with `G.color (φ c) = c` and `H.Adj c₁ c₂ → G.graph.Adj (φ c₁)
(φ c₂)`). -/
theorem colSubCount_eq_card_colorPreservingHom (H : SimpleGraph C) (G : ColoredGraph C V) :
    colSubCount (canonColor H) G =
      Nat.card {φ : C → V // (∀ c, G.color (φ c) = c) ∧
        ∀ c₁ c₂, H.Adj c₁ c₂ → G.graph.Adj (φ c₁) (φ c₂)} := by
  unfold colSubCount
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨F, hF⟩ =>
        let iso := Classical.choice hF
        ⟨fun c => (iso.toIso.symm c).1,
         fun c => by
           have hc := iso.map_color (iso.toIso.symm c)
           have hc' : G.color (iso.toIso.symm c).1 = iso.toIso (iso.toIso.symm c) := by
             simpa [canonColor, subgraphColored] using hc.symm
           simpa using hc',
         fun c₁ c₂ hadj =>
           F.adj_sub (iso.toIso.symm.map_rel_iff.mpr hadj)⟩
      invFun := fun ⟨φ, hφc, hφadj⟩ =>
        ⟨colorHomSubgraph H G φ hφadj, ⟨colorHomSubgraphIso H G φ hφc hφadj⟩⟩
      left_inv := fun ⟨F, hF⟩ => by
        dsimp only
        set iso := Classical.choice hF
        apply Subtype.ext
        apply SimpleGraph.Subgraph.ext
        · ext u
          change (∃ c, (iso.toIso.symm c).1 = u) ↔ u ∈ F.verts
          constructor
          · rintro ⟨c, rfl⟩
            exact (iso.toIso.symm c).2
          · intro hu
            exact ⟨iso.toIso ⟨u, hu⟩, by simp⟩
        · funext u v
          apply propext
          change (∃ c₁ c₂, (iso.toIso.symm c₁).1 = u ∧ (iso.toIso.symm c₂).1 = v ∧
            H.Adj c₁ c₂) ↔ F.Adj u v
          constructor
          · rintro ⟨c₁, c₂, rfl, rfl, h⟩
            exact iso.toIso.symm.map_rel_iff.mpr h
          · intro huv
            have hu : u ∈ F.verts := F.edge_vert huv
            have hv : v ∈ F.verts := F.edge_vert huv.symm
            refine ⟨iso.toIso ⟨u, hu⟩, iso.toIso ⟨v, hv⟩, by simp, by simp, ?_⟩
            exact iso.toIso.map_rel_iff.mpr huv
      right_inv := fun ⟨φ, hφc, hφadj⟩ => by
        dsimp only
        apply Subtype.ext
        funext c
        set iso := Classical.choice (⟨colorHomSubgraphIso H G φ hφc hφadj⟩ :
          Nonempty (ColorIso (G.subgraphColored (colorHomSubgraph H G φ hφadj)) (canonColor H)))
        change (iso.toIso.symm c).1 = φ c
        have hc : G.color (iso.toIso.symm c).1 = c := by
          have hmap := iso.map_color (iso.toIso.symm c)
          change (canonColor H).color (iso.toIso (iso.toIso.symm c)) =
            (G.subgraphColored (colorHomSubgraph H G φ hφadj)).color (iso.toIso.symm c) at hmap
          have hmap' : G.color (iso.toIso.symm c).1 = iso.toIso (iso.toIso.symm c) := by
            simpa [canonColor, subgraphColored] using hmap.symm
          simpa using hmap'
        rcases (iso.toIso.symm c).2 with ⟨c', hc'⟩
        have hcc' : c' = c := by rw [← hφc c', hc', hc]
        rw [← hc', hcc'] }

/-- **Fact A.1 (`fact:colsub-preprocess`)**: For canonically colored `H` and any `V(H)`-colored
graph `G`, deleting edges whose endpoint colors are not adjacent in `H` preserves `#Sub(H → G)`. -/
theorem colSubCount_restrictToHColors (H : SimpleGraph C) (G : ColoredGraph C V) :
    colSubCount (canonColor H) G = colSubCount (canonColor H) (restrictToHColors H G) := by
  rw [colSubCount_eq_card_colorPreservingHom, colSubCount_eq_card_colorPreservingHom]
  refine Nat.card_congr
    { toFun := fun ⟨φ, hφc, hφadj⟩ => ⟨φ, hφc, fun c₁ c₂ h =>
        ⟨hφadj c₁ c₂ h, by rwa [hφc c₁, hφc c₂]⟩⟩
      invFun := fun ⟨φ, hφc, hφadj⟩ => ⟨φ, hφc, fun c₁ c₂ h => (hφadj c₁ c₂ h).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Variant of Fact A.1 directly phrased with `deleteColors G ∅ H.edgeSetᶜ`
(`G_{\setminus \emptyset, \overline{E(H)}}`). -/
theorem colSubCount_deleteColors_compl (H : SimpleGraph C) (G : ColoredGraph C V) :
    colSubCount (canonColor H) G =
      colSubCount (canonColor H) (G.deleteColors ∅ H.edgeSetᶜ) := by
  rw [colSubCount_eq_card_colorPreservingHom, colSubCount_eq_card_colorPreservingHom]
  refine Nat.card_congr
    { toFun := fun ⟨φ, hφc, hφadj⟩ =>
        ⟨fun c => ⟨φ c, Set.notMem_empty _⟩, hφc, fun c₁ c₂ h =>
          ⟨hφadj c₁ c₂ h, by simp [hφc c₁, hφc c₂, h]⟩⟩
      invFun := fun ⟨φ, hφc, hφadj⟩ =>
        ⟨fun c => (φ c).1, hφc, fun c₁ c₂ h => (hφadj c₁ c₂ h).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end ColoredGraph

end VertexColoredGraphs

end Papers.arxiv_2407_07051
