module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Sym.Card

/-!
# Core Graph Definitions and Partial Injections

Foundational graph-theoretic definitions for the random graph embedding and common induced
subgraph phase transitions of Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214`), stated on
Mathlib's `SimpleGraph`, `SimpleGraph.Iso`, and `SimpleGraph.IsIndContained`:

1. Graph isomorphism (`AreIsomorphic`), embeddability (`IsEmbeddable`), `m`-isomorphism
   (`IsMIsomorphic`), non-diagonal vertex pairs (`EdgePair`, `pairFinset`), and embedding counts
   (`embedCount`).
2. Partial injections `PartialInj U V m` (`\mathscr{J}_{U,V,m}`), domain/range sets, inversion
   equivalence `PartialInj.symmEquiv`, embedding coercion `PartialInj.ofEmbedding`, partial
   isomorphism predicate `isPartialIso`, and `partialIsoCount`.

## Main declarations

- `AreIsomorphic`, `IsEmbeddable`, `IsMIsomorphic`, `EdgePair`, `mkEdgePair`, `mapEdgePair`,
  `edgePairEmb`, `pairFinset`, `isEmbedMap`, `embedCount`.
- `PartialInj`, `PartialInj.dom`, `PartialInj.ran`, `PartialInj.mapEdge?`, `PartialInj.symm`,
  `PartialInj.symmEquiv`, `PartialInj.ofEmbedding`, `isPartialIso`, `partialIsoCount`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{isodef}`: `AreIsomorphic`.
- `isomphasetr_arxivV2.tex` Def. (embeddability, L436): `IsEmbeddable`.
- `isomphasetr_arxivV2.tex` `\label{misodef}`: `IsMIsomorphic`.
- `isomphasetr_arxivV2.tex` Sec. 3 (`N`, `\II_{U,V}`): `isEmbedMap`, `embedCount`.
- `isomphasetr_arxivV2.tex` Sec. 4 (`\JJ_{U,V,m}`, `J_f`, `N`): `PartialInj`, `isPartialIso`,
  `partialIsoCount`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00214

open SimpleGraph
open scoped Finset

/-! ### 1. Graph isomorphism, embeddability, `m`-isomorphism, and edge pairs -/

section GraphDefs

/-- Two simple graphs are isomorphic when there exists a graph isomorphism `G ≃g H`. -/
@[expose] def AreIsomorphic {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (G ≃g H)

/-- Unfolding lemma for `AreIsomorphic`. -/
theorem areIsomorphic_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    AreIsomorphic G H = Nonempty (G ≃g H) := rfl

/-- Characterization of `AreIsomorphic` via existence of a graph isomorphism. -/
@[simp]
theorem areIsomorphic_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    AreIsomorphic G H ↔ Nonempty (G ≃g H) := Iff.rfl

/-- Characterization of graph isomorphism as a bijection preserving `Sym2` edges. -/
theorem areIsomorphic_iff_exists_equiv_edgeSet {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) :
    AreIsomorphic G H ↔
      ∃ f : V ≃ W, ∀ e : Sym2 V, e ∈ G.edgeSet ↔ Sym2.map f e ∈ H.edgeSet := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.toEquiv, fun e ↦ ?_⟩
    induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, mem_edgeSet]
    exact φ.map_rel_iff.symm
  · rintro ⟨f, hf⟩
    refine ⟨⟨f, ?_⟩⟩
    intro u v
    simpa [mem_edgeSet, Sym2.map_mk] using (hf s(u, v)).symm

/-- A simple graph `G` is embeddable in `H` when `G` is isomorphic to an induced subgraph of
`H` (`G ⊴ H`). -/
@[expose] def IsEmbeddable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  G ⊴ H

/-- Unfolding lemma for `IsEmbeddable`. -/
theorem isEmbeddable_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsEmbeddable G H = (G ⊴ H) := rfl

/-- Characterization of `IsEmbeddable` via graph embeddings `G ↪g H`. -/
@[simp]
theorem isEmbeddable_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsEmbeddable G H ↔ Nonempty (G ↪g H) := Iff.rfl

/-- Equivalence between `IsEmbeddable` and having an induced subgraph isomorphic to `G`. -/
theorem isEmbeddable_iff_exists_iso_induce {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) :
    IsEmbeddable G H ↔ ∃ s : Set W, Nonempty (G ≃g H.induce s) :=
  SimpleGraph.isIndContained_iff_exists_iso_induce

/-- Two simple graphs are `m`-isomorphic when they possess isomorphic `m`-vertex induced
subgraphs. -/
@[expose] def IsMIsomorphic (m : ℕ) {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : Prop :=
  ∃ (s : Finset V) (t : Finset W),
    s.card = m ∧ t.card = m ∧ Nonempty (G.induce (s : Set V) ≃g H.induce (t : Set W))

/-- Characterization lemma for `IsMIsomorphic`. -/
@[simp]
theorem isMIsomorphic_iff (m : ℕ) {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsMIsomorphic m G H ↔
      ∃ (s : Finset V) (t : Finset W),
        s.card = m ∧ t.card = m ∧ Nonempty (G.induce (s : Set V) ≃g H.induce (t : Set W)) :=
  Iff.rfl

/-- `IsMIsomorphic` is symmetric in the two graphs. -/
theorem isMIsomorphic_symm {m : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsMIsomorphic m G H) : IsMIsomorphic m H G := by
  rcases h with ⟨s, t, hs, ht, ⟨φ⟩⟩
  exact ⟨t, s, ht, hs, ⟨φ.symm⟩⟩

/-- Non-diagonal unordered pairs of vertices in `V`, representing potential edges `𝒫₂(V)`. -/
abbrev EdgePair (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

/-- Construct an `EdgePair V` from two distinct vertices. -/
@[expose] def mkEdgePair {V : Type*} {u v : V} (h : u ≠ v) : EdgePair V :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- Unfolding lemma for `mkEdgePair`. -/
@[simp]
theorem mkEdgePair_val {V : Type*} {u v : V} (h : u ≠ v) :
    (mkEdgePair h).1 = s(u, v) := rfl

/-- Push forward an `EdgePair U` along an embedding `f : U ↪ V`. -/
@[expose] def mapEdgePair {U V : Type*} (f : U ↪ V) (e : EdgePair U) : EdgePair V :=
  ⟨Sym2.map f e.1, by simpa [Sym2.isDiag_map f.injective] using e.2⟩

/-- Evaluation of `mapEdgePair` on `mkEdgePair`. -/
@[simp]
theorem mapEdgePair_mk {U V : Type*} (f : U ↪ V) {u v : U} (h : u ≠ v) :
    mapEdgePair f (mkEdgePair h) = mkEdgePair (f.injective.ne h) := by
  simp [mapEdgePair, mkEdgePair, Sym2.map_mk]

/-- `mapEdgePair f` is injective. -/
theorem mapEdgePair_injective {U V : Type*} (f : U ↪ V) :
    Function.Injective (mapEdgePair f) := by
  intro e₁ e₂ h
  apply Subtype.ext
  exact (Sym2.map.injective f.injective) (congrArg Subtype.val h)

/-- Bundled embedding of `EdgePair U` into `EdgePair V` induced by `f : U ↪ V`. -/
@[expose] def edgePairEmb {U V : Type*} (f : U ↪ V) : EdgePair U ↪ EdgePair V :=
  ⟨mapEdgePair f, mapEdgePair_injective f⟩

@[simp]
theorem edgePairEmb_apply {U V : Type*} (f : U ↪ V) (e : EdgePair U) :
    edgePairEmb f e = mapEdgePair f e := rfl

/-- The finset of all non-diagonal unordered pairs of elements of a finset `S`. -/
def pairFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset (EdgePair V) :=
  Finset.univ.filter (fun e ↦ ∀ v ∈ e.1, v ∈ S)

/-- Membership criterion for `pairFinset`. -/
@[simp]
theorem mem_pairFinset {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {e : EdgePair V} :
    e ∈ pairFinset S ↔ ∀ v ∈ e.1, v ∈ S := by
  unfold pairFinset
  simp

/-- Membership of `mkEdgePair huv` in `pairFinset S`. -/
theorem mkEdgePair_mem_pairFinset {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {u v : V} (huv : u ≠ v) :
    mkEdgePair huv ∈ pairFinset S ↔ u ∈ S ∧ v ∈ S := by
  simp [Sym2.mem_iff, or_imp, forall_and]

/-- `pairFinset` over `Finset.univ` equals `Finset.univ`. -/
@[simp]
theorem pairFinset_univ {V : Type*} [Fintype V] [DecidableEq V] :
    pairFinset (Finset.univ : Finset V) = Finset.univ := by
  ext e; simp

/-- `pairFinset` distributes over intersection. -/
@[simp]
theorem pairFinset_inter {V : Type*} [Fintype V] [DecidableEq V] (S T : Finset V) :
    pairFinset (S ∩ T) = pairFinset S ∩ pairFinset T := by
  ext e
  simp only [Finset.mem_inter, mem_pairFinset]
  exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩,
    fun ⟨h₁, h₂⟩ v hv ↦ ⟨h₁ v hv, h₂ v hv⟩⟩

/-- Cardinality of `EdgePair V` equals `(|V|).choose 2`. -/
theorem card_edgePair (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (EdgePair V) = (Fintype.card V).choose 2 :=
  Sym2.card_subtype_not_diag

/-- Cardinality of `pairFinset S` equals `S.card.choose 2`. -/
@[simp]
theorem card_pairFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (pairFinset S).card = S.card.choose 2 := by
  classical
  let ι : EdgePair S → EdgePair V := mapEdgePair ⟨Subtype.val, Subtype.val_injective⟩
  have hinj : Function.Injective ι := mapEdgePair_injective _
  have himg : (Finset.univ : Finset (EdgePair S)).image ι = pairFinset S := by
    ext ⟨e, he⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_pairFinset, Subtype.ext_iff,
      ι, mapEdgePair]
    constructor
    · rintro ⟨⟨x, _⟩, hx⟩ v hv
      dsimp at hx
      rw [← hx] at hv
      rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩
      exact w.2
    · intro hS
      induction e using Sym2.ind with | _ u v =>
      have hu : u ∈ S := hS u (by simp)
      have hv : v ∈ S := hS v (by simp)
      have huv : (⟨u, hu⟩ : S) ≠ ⟨v, hv⟩ := fun h ↦ by
        apply he
        have h' : u = v := congrArg Subtype.val h
        simp [h']
      refine ⟨mkEdgePair huv, ?_⟩
      simp [mkEdgePair, Sym2.map_mk]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, card_edgePair,
    Fintype.card_coe]

/-- Predicate asserting that an injection `f : U ↪ V` embeds graph `X` into `Y`. -/
def isEmbedMap {U V : Type*} (f : U ↪ V) (X : SimpleGraph U) (Y : SimpleGraph V) : Prop :=
  ∀ u v : U, X.Adj u v ↔ Y.Adj (f u) (f v)

/-- Characterization of `isEmbedMap`. -/
theorem isEmbedMap_iff {U V : Type*} (f : U ↪ V) (X : SimpleGraph U) (Y : SimpleGraph V) :
    isEmbedMap f X Y ↔ ∀ u v : U, X.Adj u v ↔ Y.Adj (f u) (f v) := by
  unfold isEmbedMap; rfl

/-- Characterization of `isEmbedMap` via `EdgePair` membership in edge sets. -/
theorem isEmbedMap_iff_forall_edgePair {U V : Type*} (f : U ↪ V) (X : SimpleGraph U)
    (Y : SimpleGraph V) :
    isEmbedMap f X Y ↔
      ∀ e : EdgePair U, (e.1 ∈ X.edgeSet ↔ (mapEdgePair f e).1 ∈ Y.edgeSet) := by
  rw [isEmbedMap_iff]
  constructor
  · intro hf ⟨e, _⟩
    induction e using Sym2.ind with | _ u v =>
    simpa [mapEdgePair, Sym2.map_mk, mem_edgeSet] using hf u v
  · intro hf u v
    by_cases huv : u = v
    · subst huv
      simp
    · have h := hf (mkEdgePair huv)
      rw [mapEdgePair_mk] at h
      simpa [mem_edgeSet] using h

/-- `IsEmbeddable X Y` holds iff there exists `f : U ↪ V` satisfying `isEmbedMap f X Y`. -/
theorem isEmbeddable_iff_exists_isEmbedMap {U V : Type*} (X : SimpleGraph U)
    (Y : SimpleGraph V) :
    IsEmbeddable X Y ↔ ∃ f : U ↪ V, isEmbedMap f X Y := by
  rw [isEmbeddable_iff]
  constructor
  · rintro ⟨φ⟩
    exact ⟨φ.toEmbedding, (isEmbedMap_iff _ _ _).mpr fun u v ↦ φ.map_rel_iff.symm⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨f, ((isEmbedMap_iff f X Y).mp hf _ _).symm⟩⟩

/-- Number of graph embeddings of `X` into `Y` (denoted `N` in Section 3). -/
noncomputable def embedCount (U V : Type*) [Fintype U] [Fintype V]
    (p : SimpleGraph U × SimpleGraph V) : ℕ := by
  classical
  exact #{f : U ↪ V | isEmbedMap f p.1 p.2}

/-- Formula for `embedCount` as a sum over injections. -/
theorem embedCount_eq_sum_nat (U V : Type*) [Fintype U] [Fintype V]
    (p : SimpleGraph U × SimpleGraph V) :
    embedCount U V p =
      ∑ f : U ↪ V, by classical exact if isEmbedMap f p.1 p.2 then 1 else 0 := by
  classical
  unfold embedCount
  rw [Finset.card_filter]

/-- `IsEmbeddable p.1 p.2` holds iff `0 < embedCount U V p`. -/
theorem isEmbeddable_iff_embedCount_pos {U V : Type*} [Fintype U] [Fintype V]
    (p : SimpleGraph U × SimpleGraph V) :
    IsEmbeddable p.1 p.2 ↔ 0 < embedCount U V p := by
  classical
  unfold embedCount
  rw [Finset.card_pos, isEmbeddable_iff_exists_isEmbedMap]
  simp [Finset.Nonempty]

end GraphDefs

/-! ### 2. Partial injections `PartialInj U V m` (`\mathscr{J}_{U,V,m}`) -/

section PartialInjs

/-- Partial injections from `U` to `V` with domain of cardinality `m` (`\mathscr{J}_{U,V,m}`). -/
@[ext]
structure PartialInj (U V : Type*) [Fintype U] [DecidableEq U] [DecidableEq V] (m : ℕ) where
  /-- Underlying partial map represented by `U → Option V`. -/
  toFun : U → Option V
  /-- Injectivity on the defined domain. -/
  injOn : ∀ ⦃u₁ u₂ : U⦄ ⦃v : V⦄, toFun u₁ = some v → toFun u₂ = some v → u₁ = u₂
  /-- Exact cardinality `m` of the domain. -/
  card_dom_eq : (Finset.univ.filter (fun u ↦ (toFun u).isSome)).card = m

namespace PartialInj

section API
variable {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}

/-- Finite domain of a partial injection `f`. -/
def dom (f : PartialInj U V m) : Finset U :=
  Finset.univ.filter (fun u ↦ (f.toFun u).isSome)

/-- Membership in `f.dom`. -/
@[simp]
theorem mem_dom_iff (f : PartialInj U V m) {u : U} :
    u ∈ f.dom ↔ (f.toFun u).isSome := by
  unfold dom; simp

/-- Cardinality of `f.dom` is `m`. -/
@[simp]
theorem card_dom (f : PartialInj U V m) : f.dom.card = m := by
  unfold dom; exact f.card_dom_eq

/-- Finite range of a partial injection `f`. -/
def ran (f : PartialInj U V m) : Finset V :=
  Finset.univ.filterMap f.toFun (fun _ _ _ ha hb ↦ f.injOn ha hb)

/-- Membership in `f.ran`. -/
@[simp]
theorem mem_ran_iff (f : PartialInj U V m) {v : V} :
    v ∈ f.ran ↔ ∃ u : U, f.toFun u = some v := by
  unfold ran; simp

/-- `f.dom` and `f.ran` have the same cardinality `m`. -/
@[simp]
theorem card_ran (f : PartialInj U V m) : f.ran.card = m := by
  classical
  have hbij : f.dom.card = f.ran.card := by
    refine Finset.card_bij (fun u hu ↦ (f.toFun u).get ((mem_dom_iff f).mp hu)) ?_ ?_ ?_
    · intro u hu
      rw [mem_ran_iff]
      exact ⟨u, by simp⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : f.toFun u₁ = some ((f.toFun u₁).get ((mem_dom_iff f).mp hu₁)) := by simp
      have h2 : f.toFun u₂ = some ((f.toFun u₂).get ((mem_dom_iff f).mp hu₂)) := by simp
      rw [← heq] at h2
      exact f.injOn h1 h2
    · intro v hv
      rcases (mem_ran_iff f).mp hv with ⟨u, hu⟩
      refine ⟨u, (mem_dom_iff f).mpr (by simp [hu]), ?_⟩
      simp [hu]
  rw [← hbij, card_dom]

instance [Finite V] : Finite (PartialInj U V m) :=
  Finite.of_injective (fun f ↦ f.toFun) (fun _ _ h ↦ PartialInj.ext (funext (congrFun h)))

noncomputable instance [Finite V] : Fintype (PartialInj U V m) :=
  Fintype.ofFinite (PartialInj U V m)

/-- Action of `f : PartialInj U V m` on `e ∈ pairFinset f.dom`, returning `none` off
`pairFinset f.dom`. -/
def mapEdge? (f : PartialInj U V m) (e : EdgePair U) : Option (EdgePair V) :=
  e.1.lift ⟨fun u v ↦
    match f.toFun u, f.toFun v with
    | some x, some y =>
        if h : x = y then none else some (mkEdgePair h)
    | _, _ => none, by
    intro u v
    dsimp only
    cases f.toFun u <;> cases f.toFun v
    · rfl
    · rfl
    · rfl
    · dsimp only
      rename_i x y
      by_cases h₁ : x = y
      · subst h₁; simp
      · have h₂ : y ≠ x := fun h ↦ h₁ h.symm
        simp only [h₁, ↓reduceDIte, h₂, mkEdgePair, Sym2.eq_swap]⟩

/-- Evaluation of `mapEdge?` on `mkEdgePair`. -/
theorem mapEdge?_mk (f : PartialInj U V m) {u v : U} (huv : u ≠ v) {x y : V}
    (hu : f.toFun u = some x) (hv : f.toFun v = some y) :
    f.mapEdge? (mkEdgePair huv) =
      some (mkEdgePair (fun (hxy : x = y) ↦ huv (f.injOn (hu.trans (congrArg some hxy)) hv))) := by
  unfold mapEdge?
  simp only [mkEdgePair_val, Sym2.lift_mk, hu, hv]
  split_ifs with hxy
  · exact False.elim (huv (f.injOn (hu.trans (congrArg some hxy)) hv))
  · rfl

/-- On `e ∈ pairFinset f.dom`, `f.mapEdge? e` is `some e'` with `e' ∈ pairFinset f.ran`. -/
theorem mapEdge?_eq_some_iff (f : PartialInj U V m) (e : EdgePair U) :
    (f.mapEdge? e).isSome ↔ e ∈ pairFinset f.dom := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa using he
  have hmem : (⟨s(u, v), he⟩ : EdgePair U) = mkEdgePair huv := rfl
  rw [hmem, mkEdgePair_mem_pairFinset huv, mem_dom_iff, mem_dom_iff]
  unfold mapEdge?
  simp only [mkEdgePair_val, Sym2.lift_mk]
  cases hu : f.toFun u <;> cases hv : f.toFun v
  · simp
  · simp
  · simp
  · simp only [Option.isSome_some, Option.isSome_dite', and_self, iff_true, ne_eq]
    rename_i x y
    exact fun hxy ↦ huv (f.injOn (hu.trans (congrArg some hxy)) hv)

/-- If `f.mapEdge? e = some e'`, then `e' ∈ pairFinset f.ran`. -/
theorem mapEdge?_mem_ran [Fintype V] {f : PartialInj U V m} {e : EdgePair U} {e' : EdgePair V}
    (h : f.mapEdge? e = some e') : e' ∈ pairFinset f.ran := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  unfold mapEdge? at h
  simp only [Sym2.lift_mk] at h
  cases hu : f.toFun u <;> cases hv : f.toFun v <;> simp only [hu, hv, reduceCtorEq] at h
  rename_i x y
  split_ifs at h with hxy
  obtain rfl : mkEdgePair hxy = e' := Option.some.inj h
  rw [mkEdgePair_mem_pairFinset hxy]
  exact ⟨(mem_ran_iff f).mpr ⟨u, hu⟩, (mem_ran_iff f).mpr ⟨v, hv⟩⟩

/-- `f.mapEdge?` is injective where it returns `some`. -/
theorem mapEdge?_inj {f : PartialInj U V m} {e₁ e₂ : EdgePair U} {e' : EdgePair V}
    (h₁ : f.mapEdge? e₁ = some e') (h₂ : f.mapEdge? e₂ = some e') : e₁ = e₂ := by
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  unfold mapEdge? at h₁ h₂
  simp only [Sym2.lift_mk] at h₁ h₂
  cases hu₁ : f.toFun u₁ <;> cases hv₁ : f.toFun v₁ <;> simp only [hu₁, hv₁, reduceCtorEq] at h₁
  cases hu₂ : f.toFun u₂ <;> cases hv₂ : f.toFun v₂ <;> simp only [hu₂, hv₂, reduceCtorEq] at h₂
  rename_i x₁ y₁ x₂ y₂
  split_ifs at h₁ with hxy₁
  split_ifs at h₂ with hxy₂
  have heq : mkEdgePair hxy₁ = mkEdgePair hxy₂ :=
    Option.some.inj (h₁.trans h₂.symm)
  have hs : s(x₁, y₁) = s(x₂, y₂) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := f.injOn hu₁ hu₂
    have := f.injOn hv₁ hv₂
    subst_vars; rfl
  · have := f.injOn hu₁ hv₂
    have := f.injOn hv₁ hu₂
    subst_vars
    exact Subtype.ext Sym2.eq_swap

/-- Every edge `e' ∈ pairFinset f.ran` has a preimage under `f.mapEdge?`. -/
theorem exists_mapEdge?_eq_of_mem_ran [Fintype V] (f : PartialInj U V m) {e' : EdgePair V}
    (he' : e' ∈ pairFinset f.ran) :
    ∃ e : EdgePair U, f.mapEdge? e = some e' := by
  rcases e' with ⟨e', hne'⟩
  induction e' using Sym2.ind with | _ x y =>
  have hxy : x ≠ y := by simpa using hne'
  have heq : (⟨s(x, y), hne'⟩ : EdgePair V) = mkEdgePair hxy := rfl
  rw [heq, mkEdgePair_mem_pairFinset hxy] at he'
  rcases (mem_ran_iff f).mp he'.1 with ⟨u, hu⟩
  rcases (mem_ran_iff f).mp he'.2 with ⟨v, hv⟩
  have huv : u ≠ v := fun h ↦ hxy (by rw [h] at hu; exact Option.some.inj (hu.symm.trans hv))
  refine ⟨mkEdgePair huv, ?_⟩
  rw [mapEdge?_mk f huv hu hv]
  rfl

/-- Inverse partial injection `f.symm : PartialInj V U m` (swapping `U` and `V`). -/
noncomputable def symm [Fintype V] (f : PartialInj U V m) : PartialInj V U m :=
  { toFun := fun v ↦ by
      classical
      exact if hv : ∃ u : U, f.toFun u = some v then some hv.choose else none
    injOn := by
      intro v₁ v₂ u hv₁ hv₂
      classical
      by_cases h₁ : ∃ u : U, f.toFun u = some v₁
      · by_cases h₂ : ∃ u : U, f.toFun u = some v₂
        · simp only [h₁, ↓reduceDIte, h₂, Option.some.injEq] at hv₁ hv₂
          exact Option.some.inj ((hv₁ ▸ h₁.choose_spec).symm.trans (hv₂ ▸ h₂.choose_spec))
        · simp only [h₂, ↓reduceDIte, reduceCtorEq] at hv₂
      · simp only [h₁, ↓reduceDIte, reduceCtorEq] at hv₁
    card_dom_eq := by
      classical
      have hdom : Finset.univ.filter (fun v : V ↦
          ((if hv : ∃ u : U, f.toFun u = some v then some hv.choose else none) :
            Option U).isSome) = f.ran := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ran_iff]
        split_ifs with h <;> simp [h]
      convert card_ran f }

@[simp]
theorem symm_toFun_eq_some [Fintype V] (f : PartialInj U V m) {v : V} {u : U} :
    f.symm.toFun v = some u ↔ f.toFun u = some v := by
  classical
  unfold symm
  dsimp
  split_ifs with h
  · constructor
    · intro hu
      rw [← Option.some.inj hu]
      exact h.choose_spec
    · intro hf
      congr 1
      exact f.injOn h.choose_spec hf
  · constructor
    · intro hc; cases hc
    · intro hf; exact False.elim (h ⟨u, hf⟩)

@[simp]
theorem symm_symm [Fintype V] (f : PartialInj U V m) : f.symm.symm = f := by
  ext u v
  simp [symm_toFun_eq_some]

@[simp]
theorem dom_symm [Fintype V] (f : PartialInj U V m) : f.symm.dom = f.ran := by
  ext v
  simp only [mem_dom_iff, mem_ran_iff, Option.isSome_iff_exists, symm_toFun_eq_some]

@[simp]
theorem ran_symm [Fintype V] (f : PartialInj U V m) : f.symm.ran = f.dom := by
  ext u
  simp only [mem_ran_iff, mem_dom_iff, Option.isSome_iff_exists, symm_toFun_eq_some]

/-- Action of `f.symm` on edges inverts `f.mapEdge?`. -/
theorem symm_mapEdge?_eq_some [Fintype V] (f : PartialInj U V m) {e : EdgePair U}
    {e' : EdgePair V} :
    f.symm.mapEdge? e' = some e ↔ f.mapEdge? e = some e' := by
  rcases e with ⟨e, he⟩
  rcases e' with ⟨e', he'⟩
  induction e using Sym2.ind with | _ u v =>
  induction e' using Sym2.ind with | _ x y =>
  have huv : u ≠ v := by simpa using he
  have hxy : x ≠ y := by simpa using he'
  constructor
  · intro h
    unfold mapEdge? at h
    simp only [Sym2.lift_mk] at h
    cases hx : f.symm.toFun x <;> cases hy : f.symm.toFun y <;>
      simp only [hx, hy, reduceCtorEq] at h
    rename_i u' v'
    split_ifs at h with hne
    have h1 := Option.some.inj h
    have hx' := (symm_toFun_eq_some f).mp hx
    have hy' := (symm_toFun_eq_some f).mp hy
    have hsu : s(u', v') = s(u, v) := congrArg Subtype.val h1
    rcases Sym2.eq_iff.mp hsu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := mapEdge?_mk f huv hx' hy'
      simpa [mkEdgePair] using this
    · have := mapEdge?_mk f huv hy' hx'
      simpa [mkEdgePair, Sym2.eq_swap] using this
  · intro h
    unfold mapEdge? at h
    simp only [Sym2.lift_mk] at h
    cases hu : f.toFun u <;> cases hv : f.toFun v <;>
      simp only [hu, hv, reduceCtorEq] at h
    rename_i x' y'
    split_ifs at h with hne
    have h1 := Option.some.inj h
    have hu' := (symm_toFun_eq_some f).mpr hu
    have hv' := (symm_toFun_eq_some f).mpr hv
    have hsx : s(x', y') = s(x, y) := congrArg Subtype.val h1
    rcases Sym2.eq_iff.mp hsx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := mapEdge?_mk f.symm hxy hu' hv'
      simpa [mkEdgePair] using this
    · have := mapEdge?_mk f.symm hxy hv' hu'
      simpa [mkEdgePair, Sym2.eq_swap] using this

/-- Equivalence between `PartialInj U V m` and `PartialInj V U m` via inversion. -/
noncomputable def symmEquiv [Fintype V] : PartialInj U V m ≃ PartialInj V U m where
  toFun := symm
  invFun := symm
  left_inv := symm_symm
  right_inv := symm_symm

/-- Embed a full injection `f : U ↪ V` into `PartialInj U V (Fintype.card U)`. -/
@[expose] def ofEmbedding (f : U ↪ V) : PartialInj U V (Fintype.card U) where
  toFun u := some (f u)
  injOn _ _ _ h₁ h₂ := f.injective (Option.some.inj (h₁.trans h₂.symm))
  card_dom_eq := by simp

@[simp]
theorem ofEmbedding_toFun (f : U ↪ V) (u : U) : (ofEmbedding f).toFun u = some (f u) := rfl

@[simp]
theorem ofEmbedding_dom (f : U ↪ V) : (ofEmbedding f).dom = Finset.univ := by
  ext u; simp [ofEmbedding]

@[simp]
theorem ofEmbedding_ran (f : U ↪ V) :
    (ofEmbedding f).ran = Finset.univ.image f := by
  ext v
  simp [mem_ran_iff, ofEmbedding, eq_comm]

@[simp]
theorem ofEmbedding_mapEdge? (f : U ↪ V) (e : EdgePair U) :
    (ofEmbedding f).mapEdge? e = some (mapEdgePair f e) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa using he
  have h1 : (⟨s(u, v), he⟩ : EdgePair U) = mkEdgePair huv := rfl
  rw [h1, mapEdge?_mk _ huv (ofEmbedding_toFun f u) (ofEmbedding_toFun f v), mapEdgePair_mk]

theorem ofEmbedding_injective : Function.Injective (ofEmbedding (U := U) (V := V)) := by
  intro f g h
  ext u
  exact Option.some.inj (congrArg (fun k ↦ k.toFun u) h)

end API

end PartialInj

/-- A partial injection `f : PartialInj U V m` is a partial graph isomorphism between `X` and `Y`
when it preserves adjacency on `f.dom`. -/
def isPartialIso {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f : PartialInj U V m) (X : SimpleGraph U) (Y : SimpleGraph V) : Prop :=
  ∀ e ∈ pairFinset f.dom,
    (e.1 ∈ X.edgeSet ↔ ∃ e', f.mapEdge? e = some e' ∧ e'.1 ∈ Y.edgeSet)

/-- Characterization of `isPartialIso`. -/
theorem isPartialIso_iff {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] {m : ℕ}
    (f : PartialInj U V m) (X : SimpleGraph U) (Y : SimpleGraph V) :
    isPartialIso f X Y ↔
      ∀ e ∈ pairFinset f.dom,
        (e.1 ∈ X.edgeSet ↔ ∃ e', f.mapEdge? e = some e' ∧ e'.1 ∈ Y.edgeSet) := by
  unfold isPartialIso; rfl

/-- `isPartialIso` commutes with graph and partial-injection inversion. -/
theorem isPartialIso_symm_iff {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f : PartialInj U V m)
    (X : SimpleGraph U) (Y : SimpleGraph V) :
    isPartialIso f.symm Y X ↔ isPartialIso f X Y := by
  rw [isPartialIso_iff, isPartialIso_iff]
  constructor
  · intro h e he
    obtain ⟨e', he'⟩ :=
      Option.isSome_iff_exists.mp ((PartialInj.mapEdge?_eq_some_iff f e).mpr he)
    have hsym := h e' (PartialInj.dom_symm f ▸ PartialInj.mapEdge?_mem_ran he')
    have he'_sym : f.symm.mapEdge? e' = some e := (PartialInj.symm_mapEdge?_eq_some f).mpr he'
    simp only [he', Option.some.injEq, exists_eq_left']
    constructor
    · intro hX
      exact (hsym.mpr ⟨e, he'_sym, hX⟩)
    · intro hY
      rcases hsym.mp hY with ⟨e₀, he₀, hX₀⟩
      have : e₀ = e := Option.some.inj (he₀.symm.trans he'_sym)
      exact this ▸ hX₀
  · intro h e' he'
    rw [PartialInj.dom_symm f] at he'
    obtain ⟨e, he⟩ := f.exists_mapEdge?_eq_of_mem_ran he'
    have he_dom : e ∈ pairFinset f.dom :=
      (PartialInj.mapEdge?_eq_some_iff f e).mp (by simp [he])
    have hfwd := h e he_dom
    have he'_sym : f.symm.mapEdge? e' = some e := (PartialInj.symm_mapEdge?_eq_some f).mpr he
    simp only [he'_sym, Option.some.injEq, exists_eq_left']
    constructor
    · intro hY
      exact (hfwd.mpr ⟨e', he, hY⟩)
    · intro hX
      rcases hfwd.mp hX with ⟨e₀, he₀, hY₀⟩
      have : e₀ = e' := Option.some.inj (he₀.symm.trans he)
      exact this ▸ hY₀

/-- Two graphs are `m`-isomorphic iff there exists a partial isomorphism `f : PartialInj U V m`. -/
theorem isMIsomorphic_iff_exists_partialIso {U V : Type*} [Fintype U] [Finite V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (X : SimpleGraph U) (Y : SimpleGraph V) :
    IsMIsomorphic m X Y ↔ ∃ f : PartialInj U V m, isPartialIso f X Y := by
  classical
  cases nonempty_fintype V
  constructor
  · rintro ⟨s, t, hs, _, ⟨φ⟩⟩
    let f : PartialInj U V m :=
      { toFun := fun u ↦ if hu : u ∈ s then some (φ ⟨u, hu⟩).1 else none
        injOn := by
          intro u₁ u₂ v h₁ h₂
          by_cases hu₁ : u₁ ∈ s <;> by_cases hu₂ : u₂ ∈ s <;> simp [hu₁, hu₂] at h₁ h₂
          have heq : (φ ⟨u₁, hu₁⟩ : t) = φ ⟨u₂, hu₂⟩ := Subtype.ext (h₁.trans h₂.symm)
          exact congrArg Subtype.val (φ.injective heq)
        card_dom_eq := by
          have hdom : Finset.univ.filter (fun u ↦
              ((if hu : u ∈ s then some (φ ⟨u, hu⟩).1 else none) : Option V).isSome) = s := by
            ext u; by_cases h : u ∈ s <;> simp [h]
          rw [hdom, hs] }
    refine ⟨f, (isPartialIso_iff _ _ _).mpr fun e he ↦ ?_⟩
    rcases e with ⟨e, hne⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa using hne
    have hdom_eq : f.dom = s := by
      ext x
      simp only [PartialInj.mem_dom_iff, f]
      by_cases h : x ∈ s <;> simp [h]
    have hpair : (⟨s(u, v), hne⟩ : EdgePair U) = mkEdgePair huv := rfl
    rw [hpair, mkEdgePair_mem_pairFinset huv, hdom_eq] at he
    have hfu : f.toFun u = some (φ ⟨u, he.1⟩).1 := by simp [f, he.1]
    have hfv : f.toFun v = some (φ ⟨v, he.2⟩).1 := by simp [f, he.2]
    change (mkEdgePair huv).1 ∈ X.edgeSet ↔
      ∃ e', f.mapEdge? (mkEdgePair huv) = some e' ∧ e'.1 ∈ Y.edgeSet
    rw [PartialInj.mapEdge?_mk f huv hfu hfv]
    simp only [Option.some.injEq, exists_eq_left', mkEdgePair_val, mem_edgeSet]
    exact (φ.map_rel_iff (a := ⟨u, he.1⟩) (b := ⟨v, he.2⟩)).symm
  · rintro ⟨f, hf⟩
    rw [isPartialIso_iff] at hf
    refine ⟨f.dom, f.ran, f.card_dom, f.card_ran, ?_⟩
    have hbij : ∀ u : f.dom, (f.toFun u.1).get ((PartialInj.mem_dom_iff f).mp u.2) ∈ f.ran := by
      intro u
      rw [PartialInj.mem_ran_iff]
      exact ⟨u.1, by simp⟩
    let toF : f.dom → f.ran :=
      fun u ↦ ⟨(f.toFun u.1).get ((PartialInj.mem_dom_iff f).mp u.2), hbij u⟩
    have hinj : Function.Injective toF := by
      intro u₁ u₂ heq
      apply Subtype.ext
      have h1 : f.toFun u₁.1 = some (toF u₁).1 := by simp [toF]
      have h2 : f.toFun u₂.1 = some (toF u₂).1 := by simp [toF]
      rw [congrArg Subtype.val heq] at h1
      exact f.injOn h1 h2
    have hsurj : Function.Surjective toF := by
      intro ⟨v, hv⟩
      rcases (PartialInj.mem_ran_iff f).mp hv with ⟨u, hu⟩
      refine ⟨⟨u, (PartialInj.mem_dom_iff f).mpr (by simp [hu])⟩, Subtype.ext ?_⟩
      simp [toF, hu]
    let eqv : f.dom ≃ f.ran := Equiv.ofBijective toF ⟨hinj, hsurj⟩
    refine ⟨⟨eqv, ?_⟩⟩
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    by_cases huv : u₁ = u₂
    · subst huv
      simp [eqv, toF]
    · have hmem : mkEdgePair huv ∈ pairFinset f.dom :=
        (mkEdgePair_mem_pairFinset huv).mpr ⟨hu₁, hu₂⟩
      have hpadj := hf (mkEdgePair huv) hmem
      have h1 : f.toFun u₁ = some (toF ⟨u₁, hu₁⟩).1 := by simp [toF]
      have h2 : f.toFun u₂ = some (toF ⟨u₂, hu₂⟩).1 := by simp [toF]
      rw [PartialInj.mapEdge?_mk f huv h1 h2] at hpadj
      simp only [Option.some.injEq, exists_eq_left', mkEdgePair_val, mem_edgeSet] at hpadj
      change Y.Adj (toF ⟨u₁, hu₁⟩).1 (toF ⟨u₂, hu₂⟩).1 ↔ X.Adj u₁ u₂
      exact hpadj.symm

/-- Number of `m`-isomorphisms between `X` and `Y` (`N` in Section 4). -/
noncomputable def partialIsoCount (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (m : ℕ) (p : SimpleGraph U × SimpleGraph V) : ℕ := by
  classical
  exact #{f : PartialInj U V m | isPartialIso f p.1 p.2}

/-- Sum representation of `partialIsoCount`. -/
theorem partialIsoCount_eq_sum_nat (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (m : ℕ) (p : SimpleGraph U × SimpleGraph V) :
    partialIsoCount U V m p =
      ∑ f : PartialInj U V m, by classical exact if isPartialIso f p.1 p.2 then 1 else 0 := by
  classical
  unfold partialIsoCount
  rw [Finset.card_filter]

/-- `IsMIsomorphic m p.1 p.2` holds iff `0 < partialIsoCount U V m p`. -/
theorem isMIsomorphic_iff_partialIsoCount_pos {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (m : ℕ) (p : SimpleGraph U × SimpleGraph V) :
    IsMIsomorphic m p.1 p.2 ↔ 0 < partialIsoCount U V m p := by
  classical
  unfold partialIsoCount
  rw [Finset.card_pos, isMIsomorphic_iff_exists_partialIso]
  simp [Finset.Nonempty]

end PartialInjs

end Papers.arxiv_2410_00214
