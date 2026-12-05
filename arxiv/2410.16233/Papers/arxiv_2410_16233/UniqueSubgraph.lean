module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domagoj Bradač, Micha Christoph, "Unique
   subgraphs are rare", arXiv:2410.16233, https://arxiv.org/abs/2410.16233, DOI:
   https://doi.org/10.1090/proc/17303. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Papers.arxiv_2410_16233.VeryDense

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Topology.MetricSpace.Basic

/-!
# Unique Subgraphs and Reduction to Random Labelled Graphs

This module formalizes unique subgraphs, the extremal unique-subgraph ratios `f(H)` and `f(n)`,
and the reduction from unlabelled unique subgraphs to unique embeddings of a uniform random
labelled graph `G ~ G(Fin n, 1 / 2)` from Sections 1 and 2.1 of Bradač and Christoph's paper
*"Unique subgraphs are rare"* (`arXiv:2410.16233`).

1. **Unique subgraphs (`Papers.arxiv_2410_16233.HasUniqueSubgraph`) and quotient descent**:
   the canonical predicate `Nonempty (Unique {H' : H.Subgraph // Nonempty (G ≃g H'.coe)})`,
   equivalence with `H.copyCount G = 1` on finite host graphs, isomorphism invariance in both
   arguments, descent to `SimpleGraph.UnlabeledGraph k` (`UnlabeledHasUniqueSubgraph` and
   `UnlabeledIsRigid`), vertex-count obstruction `not_hasUniqueSubgraph_of_lt_card`, and the
   fundamental equivalence `HasUniqueEmbedding G H ↔ HasUniqueSubgraph G H ∧ G.IsRigid`.
2. **Unique subgraph counting functions (`f(H)` and `f(n)`)**:
   the total count `Papers.arxiv_2410_16233.uniqueSubgraphCount H` of isomorphism classes of
   unique subgraphs of `H` on at most `|V|` vertices, the normalized ratio
   `Papers.arxiv_2410_16233.uniqueSubgraphRatio H` (`f(H)`), and the extremal maximum
   `Papers.arxiv_2410_16233.maxUniqueSubgraphRatio n` (`f(n)`) over all graphs on `Fin n`.
3. **Reduction to random labelled graphs**:
   asymptotic negligibility of non-rigid `n`-vertex unlabelled graphs
   (`tendsto_not_unlabeledIsRigid_div`) and lower-order unlabelled graphs
   (`tendsto_sum_unlabeledGraphCount_range_div`), exact orbit-stabilizer counting identity
   expressing `(G(Fin n, 1 / 2)).real {G | HasUniqueEmbedding G H}` as the normalized count of
   rigid `n`-vertex unlabelled unique subgraphs of `H`, two-sided sandwich bounds against
   `uniqueSubgraphRatio H`, and uniform as well as sequence `Filter.Tendsto` forms of the `o(1)`
   reduction.
4. **Concrete non-vacuity and benchmark witnesses**:
   uniqueness of the edgeless spanning subgraph `⊥` in any finite graph, and concrete evaluations
   on `Fin 2` distinguishing `HasUniqueSubgraph` from `HasUniqueEmbedding` and showing
   `0 < maxUniqueSubgraphRatio 2`.

## Main declarations

- `Papers.arxiv_2410_16233.HasUniqueSubgraph`,
  `Papers.arxiv_2410_16233.hasUniqueSubgraph_def`,
  `Papers.arxiv_2410_16233.hasUniqueSubgraph_iff`,
  `Papers.arxiv_2410_16233.hasUniqueSubgraph_iff_copyCount_eq_one`,
  `Papers.arxiv_2410_16233.hasUniqueSubgraph_iff_of_iso`,
  `Papers.arxiv_2410_16233.UnlabeledHasUniqueSubgraph`,
  `Papers.arxiv_2410_16233.unlabeledHasUniqueSubgraph_def`,
  `Papers.arxiv_2410_16233.unlabeledHasUniqueSubgraph_mk`,
  `Papers.arxiv_2410_16233.unlabeledHasUniqueSubgraph_iff_of_iso`,
  `Papers.arxiv_2410_16233.UnlabeledIsRigid`,
  `Papers.arxiv_2410_16233.unlabeledIsRigid_def`,
  `Papers.arxiv_2410_16233.unlabeledIsRigid_mk`,
  `Papers.arxiv_2410_16233.not_hasUniqueSubgraph_of_lt_card`,
  `Papers.arxiv_2410_16233.hasUniqueEmbedding_iff_hasUniqueSubgraph_and_isRigid`:
  unique subgraphs, isomorphism invariance, quotient descent, and equivalence with unique
  embeddings plus rigidity.
- `Papers.arxiv_2410_16233.uniqueSubgraphCount`,
  `Papers.arxiv_2410_16233.uniqueSubgraphCount_def`,
  `Papers.arxiv_2410_16233.uniqueSubgraphCount_eq_add`,
  `Papers.arxiv_2410_16233.uniqueSubgraphCount_eq_of_iso`,
  `Papers.arxiv_2410_16233.uniqueSubgraphRatio`,
  `Papers.arxiv_2410_16233.uniqueSubgraphRatio_def`,
  `Papers.arxiv_2410_16233.uniqueSubgraphRatio_nonneg`,
  `Papers.arxiv_2410_16233.uniqueSubgraphRatio_eq_of_iso`,
  `Papers.arxiv_2410_16233.maxUniqueSubgraphRatio`,
  `Papers.arxiv_2410_16233.maxUniqueSubgraphRatio_def`,
  `Papers.arxiv_2410_16233.uniqueSubgraphRatio_le_maxUniqueSubgraphRatio`,
  `Papers.arxiv_2410_16233.exists_uniqueSubgraphRatio_eq_maxUniqueSubgraphRatio`,
  `Papers.arxiv_2410_16233.maxUniqueSubgraphRatio_nonneg`:
  the unique subgraph count, normalized ratio `f(H)`, and extremal maximum `f(n)`.
- `Papers.arxiv_2410_16233.tendsto_not_unlabeledIsRigid_div`,
  `Papers.arxiv_2410_16233.tendsto_sum_unlabeledGraphCount_range_div`,
  `Papers.arxiv_2410_16233.binomialRandom_half_real_hasUniqueEmbedding_eq`,
  `Papers.arxiv_2410_16233.binomialRandom_half_real_hasUniqueEmbedding_le_uniqueSubgraphRatio`,
  `Papers.arxiv_2410_16233.uniqueSubgraphRatio_sub_binomialRandom_half_le`,
  `Papers.arxiv_2410_16233.exists_uniform_bound_uniqueSubgraphRatio_sub_binomialRandom`,
  `Papers.arxiv_2410_16233.tendsto_uniqueSubgraphRatio_sub_binomialRandom`:
  unlabeled non-rigidity and lower-order bounds, exact counting identity, sandwich bounds, and
  uniform / `Filter.Tendsto` reduction to random labelled graphs.
- `Papers.arxiv_2410_16233.hasUniqueSubgraph_bot_self`,
  `Papers.arxiv_2410_16233.hasUniqueSubgraph_top_top_fin_two`,
  `Papers.arxiv_2410_16233.not_hasUniqueEmbedding_top_top_fin_two`,
  `Papers.arxiv_2410_16233.maxUniqueSubgraphRatio_two_pos`:
  concrete non-vacuity and benchmark witnesses.

## Source correspondence

`main.tex` (`arXiv:2410.16233`):
- `\label{thm:polya}` (lines 236–238): formalized in
  `PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics` as
  `SimpleGraph.isEquivalent_unlabeledGraphCount` and `SimpleGraph.tendsto_unlabeledGraphCount_div`.
- Section 1 (`f(H)` and `f(n)`, lines 241–243): `Papers.arxiv_2410_16233.HasUniqueSubgraph`,
  `Papers.arxiv_2410_16233.UnlabeledHasUniqueSubgraph`,
  `Papers.arxiv_2410_16233.uniqueSubgraphCount`,
  `Papers.arxiv_2410_16233.uniqueSubgraphRatio`,
  `Papers.arxiv_2410_16233.maxUniqueSubgraphRatio`.
- `\label{eq:almost-all-have-one-auto}` (lines 286–288):
  `SimpleGraph.almostAllUnlabeled_isRigid` (in
  `PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics`) and
  `Papers.arxiv_2410_16233.tendsto_not_unlabeledIsRigid_div`.
- `\label{lem:can-look-at-random-graph}` (lines 277–300):
  `Papers.arxiv_2410_16233.tendsto_sum_unlabeledGraphCount_range_div`,
  `Papers.arxiv_2410_16233.hasUniqueEmbedding_iff_hasUniqueSubgraph_and_isRigid`,
  `Papers.arxiv_2410_16233.binomialRandom_half_real_hasUniqueEmbedding_eq`,
  `Papers.arxiv_2410_16233.binomialRandom_half_real_hasUniqueEmbedding_le_uniqueSubgraphRatio`,
  `Papers.arxiv_2410_16233.uniqueSubgraphRatio_sub_binomialRandom_half_le`,
  `Papers.arxiv_2410_16233.exists_uniform_bound_uniqueSubgraphRatio_sub_binomialRandom`,
  `Papers.arxiv_2410_16233.tendsto_uniqueSubgraphRatio_sub_binomialRandom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_16233

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Finset ProbabilityTheory Topology

/-! ### 1. Unique Subgraphs and Quotient Descent -/

section UniqueSubgraph

/-- A graph `G` is a **unique subgraph** of `H` if `H` contains a unique subgraph `H'` isomorphic
to `G`. -/
def HasUniqueSubgraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (Unique {H' : H.Subgraph // Nonempty (G ≃g H'.coe)})

/-- Definitional unfolding of `HasUniqueSubgraph`. -/
theorem hasUniqueSubgraph_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    HasUniqueSubgraph G H ↔ Nonempty (Unique {H' : H.Subgraph // Nonempty (G ≃g H'.coe)}) :=
  Iff.rfl

/-- `G` is a unique subgraph of `H` if and only if there exists a subgraph `H'` of `H` isomorphic
to `G` such that every subgraph of `H` isomorphic to `G` equals `H'`. -/
@[simp, grind =]
theorem hasUniqueSubgraph_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    HasUniqueSubgraph G H ↔
      ∃ H' : H.Subgraph, Nonempty (G ≃g H'.coe) ∧
        ∀ H'' : H.Subgraph, Nonempty (G ≃g H''.coe) → H'' = H' := by
  rw [hasUniqueSubgraph_def]
  constructor
  · rintro ⟨u⟩
    refine ⟨u.default.1, u.default.2, fun H'' hH'' ↦ ?_⟩
    exact congrArg Subtype.val (u.uniq ⟨H'', hH''⟩)
  · rintro ⟨H', hH', huniq⟩
    exact ⟨⟨⟨⟨H', hH'⟩⟩, fun ⟨H'', hH''⟩ ↦ Subtype.ext (huniq H'' hH'')⟩⟩

/-- On a finite host graph `H`, `HasUniqueSubgraph G H` holds if and only if `H.copyCount G = 1`.
-/
theorem hasUniqueSubgraph_iff_copyCount_eq_one {V W : Type*} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    HasUniqueSubgraph G H ↔ H.copyCount G = 1 := by
  classical
  have hcard : H.copyCount G = Fintype.card {H' : H.Subgraph // Nonempty (G ≃g H'.coe)} := by
    simp only [copyCount, Fintype.card_subtype]
  rw [hcard, hasUniqueSubgraph_def, Fintype.card_eq_one_iff]
  exact ⟨fun ⟨u⟩ ↦ ⟨u.default, u.uniq⟩, fun ⟨x, hx⟩ ↦ ⟨⟨⟨x⟩, hx⟩⟩⟩

private lemma subgraph_map_iso_coe {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (H' : H₁.Subgraph) : Nonempty (H'.coe ≃g (H'.map e.toHom).coe) :=
  ⟨e.toCopy.isoSubgraphMap H'⟩

private lemma subgraph_map_symm_map {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (H' : H₁.Subgraph) : (H'.map e.toHom).map e.symm.toHom = H' := by
  rw [← Subgraph.map_comp]
  have hcomp : e.symm.toHom.comp e.toHom = Hom.id := by
    ext x
    simp
  rw [hcomp, Subgraph.map_id]

private lemma hasUniqueSubgraph_mp_of_iso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) (h : HasUniqueSubgraph G₁ H₁) :
    HasUniqueSubgraph G₂ H₂ := by
  rw [hasUniqueSubgraph_iff] at h ⊢
  obtain ⟨H', ⟨isoH'⟩, huniq⟩ := h
  obtain ⟨isoMap⟩ := subgraph_map_iso_coe e₂ H'
  refine ⟨H'.map e₂.toHom, ⟨e₁.symm.trans (isoH'.trans isoMap)⟩, fun H'' ⟨isoH''⟩ ↦ ?_⟩
  obtain ⟨isoBack⟩ := subgraph_map_iso_coe e₂.symm H''
  have hback : H''.map e₂.symm.toHom = H' :=
    huniq (H''.map e₂.symm.toHom) ⟨e₁.trans (isoH''.trans isoBack)⟩
  have hmap := congrArg (fun S : H₁.Subgraph ↦ S.map e₂.toHom) hback
  have hcancel : (H''.map e₂.symm.toHom).map e₂.toHom = H'' := by
    simpa only [RelIso.symm_symm] using subgraph_map_symm_map e₂.symm H''
  exact hcancel.symm.trans hmap

/-- Being a unique subgraph is invariant under graph isomorphism in both arguments. -/
theorem hasUniqueSubgraph_iff_of_iso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    HasUniqueSubgraph G₁ H₁ ↔ HasUniqueSubgraph G₂ H₂ :=
  ⟨hasUniqueSubgraph_mp_of_iso e₁ e₂, hasUniqueSubgraph_mp_of_iso e₁.symm e₂.symm⟩

/-- Descent of `HasUniqueSubgraph` to unlabeled `k`-vertex simple graphs `UnlabeledGraph k`. -/
def UnlabeledHasUniqueSubgraph {k : ℕ} {W : Type*} (U : UnlabeledGraph k)
    (H : SimpleGraph W) : Prop :=
  Quotient.liftOn U (fun G : SimpleGraph (Fin k) ↦ HasUniqueSubgraph G H) fun _ _ ⟨e⟩ ↦
    propext (hasUniqueSubgraph_iff_of_iso e Iso.refl)

/-- Definitional unfolding of `UnlabeledHasUniqueSubgraph`. -/
theorem unlabeledHasUniqueSubgraph_def {k : ℕ} {W : Type*} (U : UnlabeledGraph k)
    (H : SimpleGraph W) :
    UnlabeledHasUniqueSubgraph U H =
      Quotient.liftOn U (fun G : SimpleGraph (Fin k) ↦ HasUniqueSubgraph G H) (fun _ _ ⟨e⟩ ↦
        propext (hasUniqueSubgraph_iff_of_iso e Iso.refl)) :=
  rfl

/-- An unlabeled isomorphism class `Quotient.mk (isoSetoid (Fin k)) G` is a unique subgraph of `H`
iff `G` is a unique subgraph of `H`. -/
@[simp, grind =]
theorem unlabeledHasUniqueSubgraph_mk {k : ℕ} {W : Type*}
    (G : SimpleGraph (Fin k)) (H : SimpleGraph W) :
    UnlabeledHasUniqueSubgraph (Quotient.mk (isoSetoid (Fin k)) G) H ↔ HasUniqueSubgraph G H :=
  Iff.rfl

/-- Isomorphism of host graphs preserves `UnlabeledHasUniqueSubgraph`. -/
theorem unlabeledHasUniqueSubgraph_iff_of_iso {k : ℕ} {W₁ W₂ : Type*}
    (U : UnlabeledGraph k) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    UnlabeledHasUniqueSubgraph U H₁ ↔ UnlabeledHasUniqueSubgraph U H₂ := by
  induction U using Quotient.inductionOn with
  | _ G =>
    rw [unlabeledHasUniqueSubgraph_mk, unlabeledHasUniqueSubgraph_mk]
    exact hasUniqueSubgraph_iff_of_iso Iso.refl e

/-- Descent of `SimpleGraph.IsRigid` to unlabeled `n`-vertex simple graphs `UnlabeledGraph n`. -/
def UnlabeledIsRigid {n : ℕ} (U : UnlabeledGraph n) : Prop :=
  Quotient.liftOn U (fun G : SimpleGraph (Fin n) ↦ G.IsRigid) fun _ _ ⟨e⟩ ↦
    propext e.isRigid_iff

/-- Definitional unfolding of `UnlabeledIsRigid`. -/
theorem unlabeledIsRigid_def {n : ℕ} (U : UnlabeledGraph n) :
    UnlabeledIsRigid U =
      Quotient.liftOn U (fun G : SimpleGraph (Fin n) ↦ G.IsRigid) (fun _ _ ⟨e⟩ ↦
        propext e.isRigid_iff) :=
  rfl

/-- An unlabeled isomorphism class `Quotient.mk (isoSetoid (Fin n)) G` is rigid iff `G` is rigid. -/
@[simp, grind =]
theorem unlabeledIsRigid_mk {n : ℕ} (G : SimpleGraph (Fin n)) :
    UnlabeledIsRigid (Quotient.mk (isoSetoid (Fin n)) G) ↔ G.IsRigid :=
  Iff.rfl

/-- No graph on strictly more vertices than `H` can be a unique subgraph of `H`. -/
theorem not_hasUniqueSubgraph_of_lt_card {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hlt : Fintype.card W < Fintype.card V) :
    ¬ HasUniqueSubgraph G H := by
  classical
  rw [hasUniqueSubgraph_iff]
  rintro ⟨H', ⟨e⟩, _⟩
  have hle : Fintype.card V ≤ Fintype.card W := by
    calc Fintype.card V = Fintype.card H'.verts := Fintype.card_congr e.toEquiv
      _ ≤ Fintype.card W := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  omega

/-- **Fundamental equivalence between unique embeddings and rigid unique subgraphs**:
`G` has a unique embedding into `H` if and only if `G` is a unique subgraph of `H` and `G` is
rigid (`∀ e : G ≃g G, e = Iso.refl`). -/
theorem hasUniqueEmbedding_iff_hasUniqueSubgraph_and_isRigid {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    HasUniqueEmbedding G H ↔ HasUniqueSubgraph G H ∧ G.IsRigid := by
  rw [hasUniqueEmbedding_iff, hasUniqueSubgraph_iff, isRigid_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨f.toSubgraph, ⟨f.isoToSubgraph⟩, fun H'' ⟨e⟩ ↦ ?_⟩, fun φ ↦ ?_⟩
    · let g : Copy G H := H''.coeCopy.comp e.toCopy
      have hgf : g = f := hf g
      have hsub : g.toSubgraph = H'' := by
        change Subgraph.map (H''.hom.comp e.toHom) ⊤ = H''
        rw [Subgraph.map_comp, Subgraph.map_iso_top, Subgraph.map_hom_top]
      rw [← hsub, hgf]
    · have hcomp : f.comp φ.toCopy = f := hf (f.comp φ.toCopy)
      refine RelIso.ext fun x ↦ f.injective ?_
      simpa using DFunLike.congr_fun hcomp x
  · rintro ⟨⟨H', ⟨e⟩, huniq⟩, hasym⟩
    let f : Copy G H := H'.coeCopy.comp e.toCopy
    refine ⟨f, fun g ↦ ?_⟩
    have hsub : g.toSubgraph = H' := huniq g.toSubgraph ⟨g.isoToSubgraph⟩
    have hverts : g.toSubgraph.verts = H'.verts := congrArg Subgraph.verts hsub
    let hsub_iso : g.toSubgraph.coe ≃g H'.coe :=
      { toFun := fun v ↦ ⟨v.1, hverts ▸ v.2⟩
        invFun := fun v ↦ ⟨v.1, hverts.symm ▸ v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro x y
          subst hsub
          rfl }
    have h_eq_val : ∀ x : V, ((hsub_iso (g.isoToSubgraph x) : H'.verts) : W) = g x := fun x ↦ rfl
    let φ : G ≃g G := (g.isoToSubgraph.trans hsub_iso).trans e.symm
    have hφ : φ = Iso.refl := hasym φ
    refine Copy.ext fun x ↦ ?_
    have hφx : φ x = x := DFunLike.congr_fun hφ x
    have hex : e (φ x) = e x := congrArg e hφx
    have happly : e (φ x) = hsub_iso (g.isoToSubgraph x) := by
      change e (e.symm (hsub_iso (g.isoToSubgraph x))) = _
      exact e.apply_symm_apply _
    have hfe : f x = (e x : W) := rfl
    rw [hfe, ← hex, happly, h_eq_val]

end UniqueSubgraph

/-! ### 2. Unique Subgraph Counting Functions `f(H)` and `f(n)` -/

section UniqueSubgraphCounts

/-- The number of non-isomorphic unique subgraphs of a finite graph `H` (summed over all vertex
counts `0 ≤ k ≤ |V|`). -/
noncomputable def uniqueSubgraphCount {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card V + 1),
    Nat.card {U : UnlabeledGraph k // UnlabeledHasUniqueSubgraph U H}

/-- Definitional unfolding of `uniqueSubgraphCount`. -/
theorem uniqueSubgraphCount_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    uniqueSubgraphCount H =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        Nat.card {U : UnlabeledGraph k // UnlabeledHasUniqueSubgraph U H} :=
  rfl

/-- Splitting `uniqueSubgraphCount H` into unique subgraphs on `< |V|` vertices plus unique
spanning (`|V|`-vertex) subgraphs. -/
theorem uniqueSubgraphCount_eq_add {V : Type*} [Fintype V] (H : SimpleGraph V) :
    uniqueSubgraphCount H =
      (∑ k ∈ Finset.range (Fintype.card V),
        Nat.card {U : UnlabeledGraph k // UnlabeledHasUniqueSubgraph U H}) +
      Nat.card {U : UnlabeledGraph (Fintype.card V) // UnlabeledHasUniqueSubgraph U H} := by
  rw [uniqueSubgraphCount_def, Finset.sum_range_succ]

/-- Isomorphic finite graphs have the same number of non-isomorphic unique subgraphs. -/
theorem uniqueSubgraphCount_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    uniqueSubgraphCount H₁ = uniqueSubgraphCount H₂ := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [uniqueSubgraphCount_def, uniqueSubgraphCount_def, hcard]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun U ↦ unlabeledHasUniqueSubgraph_iff_of_iso U e)

/-- The normalized unique subgraph ratio `f(H)` of a finite graph `H`: the number of
non-isomorphic unique subgraphs of `H` divided by `2 ^ (|V| choose 2) / |V|!`. -/
noncomputable def uniqueSubgraphRatio {V : Type*} [Fintype V] (H : SimpleGraph V) : ℝ :=
  (uniqueSubgraphCount H : ℝ) /
    ((2 : ℝ) ^ (Fintype.card V).choose 2 / ((Fintype.card V).factorial : ℝ))

/-- Definitional unfolding of `uniqueSubgraphRatio`. -/
theorem uniqueSubgraphRatio_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    uniqueSubgraphRatio H =
      (uniqueSubgraphCount H : ℝ) /
        ((2 : ℝ) ^ (Fintype.card V).choose 2 / ((Fintype.card V).factorial : ℝ)) :=
  rfl

/-- The unique subgraph ratio `f(H)` is always nonnegative. -/
theorem uniqueSubgraphRatio_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V) :
    0 ≤ uniqueSubgraphRatio H := by
  rw [uniqueSubgraphRatio_def]
  positivity

/-- Isomorphic finite graphs have the same unique subgraph ratio `f(H)`. -/
theorem uniqueSubgraphRatio_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    uniqueSubgraphRatio H₁ = uniqueSubgraphRatio H₂ := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [uniqueSubgraphRatio_def, uniqueSubgraphRatio_def, uniqueSubgraphCount_eq_of_iso e, hcard]

/-- The extremal maximum `f(n)` of `uniqueSubgraphRatio H` over all simple graphs `H` on `Fin n`.
-/
noncomputable def maxUniqueSubgraphRatio (n : ℕ) : ℝ :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).sup' Finset.univ_nonempty uniqueSubgraphRatio

/-- Definitional unfolding of `maxUniqueSubgraphRatio`. -/
theorem maxUniqueSubgraphRatio_def (n : ℕ) :
    maxUniqueSubgraphRatio n =
      (Finset.univ : Finset (SimpleGraph (Fin n))).sup' Finset.univ_nonempty
        uniqueSubgraphRatio :=
  rfl

/-- For every graph `H` on `Fin n`, `uniqueSubgraphRatio H ≤ maxUniqueSubgraphRatio n`. -/
theorem uniqueSubgraphRatio_le_maxUniqueSubgraphRatio {n : ℕ} (H : SimpleGraph (Fin n)) :
    uniqueSubgraphRatio H ≤ maxUniqueSubgraphRatio n :=
  Finset.le_sup' uniqueSubgraphRatio (Finset.mem_univ H)

/-- The maximum `maxUniqueSubgraphRatio n` is attained by some graph `H : SimpleGraph (Fin n)`. -/
theorem exists_uniqueSubgraphRatio_eq_maxUniqueSubgraphRatio (n : ℕ) :
    ∃ H : SimpleGraph (Fin n), uniqueSubgraphRatio H = maxUniqueSubgraphRatio n := by
  obtain ⟨H, _, hH⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (SimpleGraph (Fin n))))
      Finset.univ_nonempty uniqueSubgraphRatio
  exact ⟨H, hH.symm⟩

/-- `maxUniqueSubgraphRatio n` is nonnegative for every `n`. -/
theorem maxUniqueSubgraphRatio_nonneg (n : ℕ) : 0 ≤ maxUniqueSubgraphRatio n :=
  (uniqueSubgraphRatio_nonneg (⊥ : SimpleGraph (Fin n))).trans
    (uniqueSubgraphRatio_le_maxUniqueSubgraphRatio ⊥)

end UniqueSubgraphCounts

/-! ### 3. Reduction to Random Labelled Graphs -/

section ReductionToRandom

private lemma unlabeledIsRigid_iff_liftUnlabeled {n : ℕ} (U : UnlabeledGraph n) :
    UnlabeledIsRigid U ↔ liftUnlabeled (fun G ↦ G.IsRigid) U := by
  induction U using Quotient.inductionOn with
  | _ G =>
    rw [unlabeledIsRigid_mk, liftUnlabeled_mk (fun e ↦ e.isRigid_iff)]

/-- **Erdős–Rényi asymmetry theorem (unlabeled ratio form)**: the number of non-rigid unlabeled
simple graphs on `n` vertices divided by `2 ^ n.choose 2 / n!` tends to `0` as `n → ∞`. -/
theorem tendsto_not_unlabeledIsRigid_div :
    Tendsto
      (fun n : ℕ ↦
        (Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U} : ℝ) /
          ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n ↦ 2 *
      (((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) /
        (2 : ℝ) ^ n.choose 2)) atTop (𝓝 0) := by
    simpa using tendsto_sum_nonid_fix_div_two_pow.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards with n
  have hcard_eq :
      Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U} =
        unlabeledCount (fun C ↦ ¬ liftUnlabeled (fun G ↦ G.IsRigid) C) n := by
    rw [unlabeledCount_def]
    exact Nat.card_congr
      (Equiv.subtypeEquivRight fun U ↦ not_congr (unlabeledIsRigid_iff_liftUnlabeled U))
  have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2_ne : (2 : ℝ) ^ n.choose 2 ≠ 0 := by positivity
  have hnat : (n.factorial : ℝ) * (Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U} : ℝ) ≤
      2 * ((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) := by
    rw [hcard_eq]
    exact_mod_cast factorial_mul_unlabeledNonRigidCount_le n
  calc (Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U} : ℝ) /
        ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ))
      = (n.factorial : ℝ) *
          (Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U} : ℝ) /
          (2 : ℝ) ^ n.choose 2 := by field_simp [hn_fac, h2_ne]
    _ ≤ (2 * ((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ)) /
          (2 : ℝ) ^ n.choose 2 := div_le_div_of_nonneg_right hnat (by positivity)
    _ = 2 * (((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) /
          (2 : ℝ) ^ n.choose 2) := mul_div_assoc _ _ _

private lemma monotone_two_pow_choose_two_div_factorial :
    Monotone (fun k : ℕ ↦ (2 : ℝ) ^ k.choose 2 / (k.factorial : ℝ)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hch, pow_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_le_div_iff₀ hfac_pos (by positivity)]
  have hpow : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k) : k < 2 ^ k)
  calc (2 : ℝ) ^ k.choose 2 * ((k + 1 : ℝ) * (k.factorial : ℝ))
      = (k + 1 : ℝ) * ((2 : ℝ) ^ k.choose 2 * (k.factorial : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k.choose 2 * (k.factorial : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ k.choose 2 * (2 : ℝ) ^ k * (k.factorial : ℝ) := by ring

/-- Lower-order unlabeled simple graphs are negligible compared to order `n`:
`(∑ k < n, unlabeledGraphCount k) / (2 ^ n.choose 2 / n!) → 0` as `n → ∞`. -/
theorem tendsto_sum_unlabeledGraphCount_range_div :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, (unlabeledGraphCount k : ℝ)) /
        ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k.choose 2 / (k.factorial : ℝ)
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ by
    have : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    dsimp only [f]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_unlabeledGraphCount_div.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let M : ℝ := max 2 (∑ k ∈ Finset.range N, (unlabeledGraphCount k : ℝ) / f k)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hbound : ∀ k : ℕ, (unlabeledGraphCount k : ℝ) ≤ M * f k := fun k ↦ by
    rw [← div_le_iff₀ (hf_pos k)]
    by_cases hk : N ≤ k
    · exact (hN k hk).trans (le_max_left _ _)
    · refine (Finset.single_le_sum (f := fun j ↦ (unlabeledGraphCount j : ℝ) / f j)
        (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (hf_pos j).le)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))).trans (le_max_right _ _)
  have hupper : Tendsto (fun n : ℕ ↦ (2 * M) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_div_two_pow 2).const_mul (2 * M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (hf_pos n).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsum_le : ∑ k ∈ Finset.range n, (unlabeledGraphCount k : ℝ) ≤
      (n : ℝ) * (M * f (n - 1)) := by
    calc ∑ k ∈ Finset.range n, (unlabeledGraphCount k : ℝ)
        ≤ ∑ _k ∈ Finset.range n, (M * f (n - 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ (hbound k).trans ?_
          have hk' : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
          exact mul_le_mul_of_nonneg_left (monotone_two_pow_choose_two_div_factorial hk') hM_pos.le
      _ = (n : ℝ) * (M * f (n - 1)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hratio : f (n - 1) / f n = 2 * (n : ℝ) / (2 : ℝ) ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    dsimp only [f]
    rw [Nat.succ_sub_one, hch, pow_add, Nat.factorial_succ, pow_succ]
    have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    have h2ch : (2 : ℝ) ^ m.choose 2 ≠ 0 := by positivity
    push_cast
    field_simp [hm_fac, h2m, h2ch]
  calc (∑ k ∈ Finset.range n, (unlabeledGraphCount k : ℝ)) / f n
      ≤ ((n : ℝ) * (M * f (n - 1))) / f n :=
        div_le_div_of_nonneg_right hsum_le (hf_pos n).le
    _ = (n : ℝ) * M * (f (n - 1) / f n) := by ring
    _ = (n : ℝ) * M * (2 * (n : ℝ) / (2 : ℝ) ^ n) := by rw [hratio]
    _ = (2 * M) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n) := by ring

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma binomialRandom_half_real_apply {n : ℕ} (S : Set (SimpleGraph (Fin n))) :
    (G(Fin n, halfUnit)).real S =
      (Nat.card {G : SimpleGraph (Fin n) // G ∈ S} : ℝ) / (2 : ℝ) ^ n.choose 2 := by
  classical
  have hfin : S.Finite := Set.toFinite S
  have hcoe : S = (hfin.toFinset : Set (SimpleGraph (Fin n))) := (Set.Finite.coe_toFinset hfin).symm
  rw [hcoe, measureReal_def, ← MeasureTheory.sum_measure_singleton]
  have hsing : ∀ G : SimpleGraph (Fin n),
      (G(Fin n, halfUnit) {G}).toReal = (2 : ℝ) ^ (-(n.choose 2 : ℤ)) := fun G ↦ by
    have hreal := binomialRandom_real_singleton (V := Fin n) halfUnit G
    rw [measureReal_def] at hreal
    rw [hreal]
    have hle : G.edgeSet.ncard ≤ n.choose 2 := by
      have htop : (Sym2.diagSetᶜ : Set (Sym2 (Fin n))).ncard = n.choose 2 := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
          Fintype.card_fin]
      rw [← htop]
      exact Set.ncard_le_ncard G.edgeSet_subset_compl_diagSet (Set.toFinite _)
    have hhalf : (halfUnit : ℝ) = 1 / 2 := rfl
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, hsub, Fintype.card_fin, ← pow_add, Nat.add_sub_of_le hle, one_div, inv_pow,
      zpow_neg, zpow_natCast]
  rw [ENNReal.toReal_sum (fun G _ ↦ measure_ne_top _ _)]
  simp_rw [hsing, Finset.sum_const, nsmul_eq_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]
  congr 1
  have hcard : #hfin.toFinset = Nat.card {G : SimpleGraph (Fin n) // G ∈ S} := by
    rw [← Set.ncard_eq_toFinset_card S hfin, ← Nat.card_coe_set_eq]
  have hcard' :
      Nat.card {G : SimpleGraph (Fin n) // G ∈ (hfin.toFinset : Set (SimpleGraph (Fin n)))} =
      Nat.card {G : SimpleGraph (Fin n) // G ∈ S} := by
    rw [Set.Finite.coe_toFinset]
  rw [hcard']
  exact_mod_cast hcard

private lemma natCard_mk_eq_factorial_of_isRigid {n : ℕ} {G₀ : SimpleGraph (Fin n)}
    (hG₀ : G₀.IsRigid) :
    Nat.card {G : SimpleGraph (Fin n) //
      Quotient.mk (isoSetoid (Fin n)) G = Quotient.mk (isoSetoid (Fin n)) G₀} = n.factorial := by
  classical
  let φ : Equiv.Perm (Fin n) →
      {G : SimpleGraph (Fin n) //
        Quotient.mk (isoSetoid (Fin n)) G = Quotient.mk (isoSetoid (Fin n)) G₀} :=
    fun σ ↦ ⟨G₀.map σ.toEmbedding,
      Quotient.sound ((isoSetoid (Fin n)).symm ((isoSetoid_iff_exists_perm_map G₀ _).mpr ⟨σ, rfl⟩))⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun σ₁ σ₂ h ↦ ?_, fun ⟨G, hG⟩ ↦ ?_⟩
    · have hmap : G₀.map σ₁.toEmbedding = G₀.map σ₂.toEmbedding := congrArg Subtype.val h
      let e : G₀ ≃g G₀ :=
        { toEquiv := σ₁.trans σ₂.symm
          map_rel_iff' := fun {u v} ↦ by
            have h₁ : (G₀.map σ₁.toEmbedding).Adj (σ₁ u) (σ₁ v) ↔ G₀.Adj u v :=
              SimpleGraph.map_adj_apply
            have h₂ : (G₀.map σ₂.toEmbedding).Adj (σ₁ u) (σ₁ v) ↔
                G₀.Adj (σ₂.symm (σ₁ u)) (σ₂.symm (σ₁ v)) := by
              conv_lhs =>
                rw [show σ₁ u = σ₂ (σ₂.symm (σ₁ u)) from (σ₂.apply_symm_apply _).symm,
                  show σ₁ v = σ₂ (σ₂.symm (σ₁ v)) from (σ₂.apply_symm_apply _).symm]
              exact SimpleGraph.map_adj_apply
            rw [hmap] at h₁
            exact (h₁.symm.trans h₂).symm }
      have he : e = Iso.refl := hG₀ e
      refine Equiv.ext fun x ↦ ?_
      have hx : σ₂.symm (σ₁ x) = x := DFunLike.congr_fun he x
      exact (σ₂.apply_symm_apply (σ₁ x)).symm.trans (congrArg σ₂ hx)
    · obtain ⟨σ, hσ⟩ := (isoSetoid_iff_exists_perm_map G₀ G).mp
        ((isoSetoid (Fin n)).symm (Quotient.exact hG))
      exact ⟨σ, Subtype.ext hσ⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

private lemma natCard_fiber_eq_factorial_of_unlabeledIsRigid {n : ℕ} {U : UnlabeledGraph n}
    (hU : UnlabeledIsRigid U) :
    Nat.card {G : SimpleGraph (Fin n) // Quotient.mk (isoSetoid (Fin n)) G = U} =
      n.factorial := by
  induction U using Quotient.inductionOn with
  | _ G₀ => exact natCard_mk_eq_factorial_of_isRigid (unlabeledIsRigid_mk G₀ |>.mp hU)

private lemma natCard_hasUniqueEmbedding_eq_factorial_mul (n : ℕ) (H : SimpleGraph (Fin n)) :
    Nat.card {G : SimpleGraph (Fin n) // HasUniqueEmbedding G H} =
      n.factorial *
        Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H ∧ UnlabeledIsRigid U} := by
  classical
  let A := {G : SimpleGraph (Fin n) // HasUniqueEmbedding G H}
  let B := {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H ∧ UnlabeledIsRigid U}
  let f : A → B := fun G ↦
    ⟨Quotient.mk (isoSetoid (Fin n)) G.1, by
      rw [unlabeledHasUniqueSubgraph_mk, unlabeledIsRigid_mk]
      exact (hasUniqueEmbedding_iff_hasUniqueSubgraph_and_isRigid G.1 H).mp G.2⟩
  have hpart : A ≃ Σ U : B, {G : A // f G = U} := (Equiv.sigmaFiberEquiv f).symm
  have hsum : Nat.card A = ∑ U : B, Nat.card {G : A // f G = U} := by
    rw [Nat.card_congr hpart, ← Fintype.card_eq_nat_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_eq_nat_card
  have hfib : ∀ U : B, Nat.card {G : A // f G = U} = n.factorial := fun U ↦ by
    have heq : {G : A // f G = U} ≃
        {G : SimpleGraph (Fin n) // Quotient.mk (isoSetoid (Fin n)) G = U.1} :=
      { toFun := fun ⟨⟨G, _⟩, hG⟩ ↦ ⟨G, congrArg Subtype.val hG⟩
        invFun := fun ⟨G, hG⟩ ↦
          ⟨⟨G, by
              rw [hasUniqueEmbedding_iff_hasUniqueSubgraph_and_isRigid,
                ← unlabeledHasUniqueSubgraph_mk, ← unlabeledIsRigid_mk, hG]
              exact U.2⟩,
            Subtype.ext hG⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr heq]
    exact natCard_fiber_eq_factorial_of_unlabeledIsRigid U.2.2
  rw [hsum, Finset.sum_congr rfl fun U _ ↦ hfib U, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_eq_nat_card, mul_comm]

/-- **Exact orbit-stabilizer identity for random labelled unique embeddings**:
for every `n`-vertex host graph `H`, the probability that `G ~ G(Fin n, 1 / 2)` has a unique
embedding into `H` equals the number of rigid unlabelled `n`-vertex unique subgraphs of `H`
divided by `2 ^ (n choose 2) / n!`. -/
theorem binomialRandom_half_real_hasUniqueEmbedding_eq (n : ℕ) (H : SimpleGraph (Fin n)) :
    (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
        {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} =
      (Nat.card {U : UnlabeledGraph n //
          UnlabeledHasUniqueSubgraph U H ∧ UnlabeledIsRigid U} : ℝ) /
        ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)) := by
  change (G(Fin n, halfUnit)).real {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} = _
  rw [binomialRandom_half_real_apply]
  have hcard : Nat.card {G : SimpleGraph (Fin n) //
      G ∈ {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H}} =
      n.factorial *
        Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H ∧ UnlabeledIsRigid U} :=
    natCard_hasUniqueEmbedding_eq_factorial_mul n H
  rw [hcard, Nat.cast_mul, div_div_eq_mul_div, mul_comm]

/-- Lower sandwich bound: the random labelled unique-embedding probability never exceeds
`uniqueSubgraphRatio H`. -/
theorem binomialRandom_half_real_hasUniqueEmbedding_le_uniqueSubgraphRatio (n : ℕ)
    (H : SimpleGraph (Fin n)) :
    (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
        {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} ≤
      uniqueSubgraphRatio H := by
  classical
  rw [binomialRandom_half_real_hasUniqueEmbedding_eq, uniqueSubgraphRatio_def, Fintype.card_fin]
  have hden : 0 ≤ (2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ) := by positivity
  refine div_le_div_of_nonneg_right ?_ hden
  have hnat1 :
      Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H ∧ UnlabeledIsRigid U} ≤
      Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun U ↦ ⟨U.1, U.2.1⟩) fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
  have hnat2 :
      Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H} ≤
      uniqueSubgraphCount H := by
    rw [uniqueSubgraphCount_eq_add, Fintype.card_fin]
    exact Nat.le_add_left _ _
  exact_mod_cast hnat1.trans hnat2

/-- Upper sandwich bound: the gap `uniqueSubgraphRatio H - Pr[G →* H]` is bounded uniformly in `H`
by the normalized count of lower-order unlabelled graphs plus non-rigid `n`-vertex unlabelled
graphs. -/
theorem uniqueSubgraphRatio_sub_binomialRandom_half_le (n : ℕ) (H : SimpleGraph (Fin n)) :
    uniqueSubgraphRatio H -
        (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
          {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} ≤
      (∑ k ∈ Finset.range n, (unlabeledGraphCount k : ℝ)) /
          ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)) +
        (Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U} : ℝ) /
          ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)) := by
  classical
  rw [binomialRandom_half_real_hasUniqueEmbedding_eq, uniqueSubgraphRatio_def, Fintype.card_fin,
    ← sub_div, ← add_div]
  have hden : 0 ≤ (2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ) := by positivity
  refine div_le_div_of_nonneg_right ?_ hden
  have hlow : ∀ k ∈ Finset.range n,
      Nat.card {U : UnlabeledGraph k // UnlabeledHasUniqueSubgraph U H} ≤ unlabeledGraphCount k :=
    fun k _ ↦ by
      rw [unlabeledGraphCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hsplit_n :
      Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H} =
        Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H ∧ UnlabeledIsRigid U} +
        Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H ∧ ¬ UnlabeledIsRigid U} :=
    by
      simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hdisj :
          Disjoint
            (Finset.univ.filter fun U : UnlabeledGraph n ↦
              UnlabeledHasUniqueSubgraph U H ∧ UnlabeledIsRigid U)
            (Finset.univ.filter fun U : UnlabeledGraph n ↦
              UnlabeledHasUniqueSubgraph U H ∧ ¬ UnlabeledIsRigid U) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
  have hnonasym :
      Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H ∧ ¬ UnlabeledIsRigid U} ≤
      Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun U ↦ ⟨U.1, U.2.2⟩) fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
  have hsum_low :
      (∑ k ∈ Finset.range n, Nat.card {U : UnlabeledGraph k // UnlabeledHasUniqueSubgraph U H}) ≤
      ∑ k ∈ Finset.range n, unlabeledGraphCount k :=
    Finset.sum_le_sum hlow
  have hnat :
      uniqueSubgraphCount H ≤
        Nat.card {U : UnlabeledGraph n // UnlabeledHasUniqueSubgraph U H ∧ UnlabeledIsRigid U} +
          ((∑ k ∈ Finset.range n, unlabeledGraphCount k) +
            Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U}) := by
    rw [uniqueSubgraphCount_eq_add, Fintype.card_fin, hsplit_n]
    omega
  have hreal : (uniqueSubgraphCount H : ℝ) ≤
      (Nat.card {U : UnlabeledGraph n //
          UnlabeledHasUniqueSubgraph U H ∧ UnlabeledIsRigid U} : ℝ) +
        ((∑ k ∈ Finset.range n, (unlabeledGraphCount k : ℝ)) +
          (Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U} : ℝ)) := by
    exact_mod_cast hnat
  linarith

/-- **Reduction to random labelled graphs (uniform form)**: for every `ε > 0`, there exists `N₀`
such that for all `n ≥ N₀` and every `n`-vertex graph `H : SimpleGraph (Fin n)`,
`|uniqueSubgraphRatio H - (G(Fin n, 1 / 2)).real {G | HasUniqueEmbedding G H}| < ε`. -/
theorem exists_uniform_bound_uniqueSubgraphRatio_sub_binomialRandom {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : SimpleGraph (Fin n),
      |uniqueSubgraphRatio H -
        (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
          {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H}| < ε := by
  have htend :
      Tendsto
        (fun n : ℕ ↦
          (∑ k ∈ Finset.range n, (unlabeledGraphCount k : ℝ)) /
              ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)) +
            (Nat.card {U : UnlabeledGraph n // ¬ UnlabeledIsRigid U} : ℝ) /
              ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)))
        atTop (𝓝 0) := by
    simpa only [add_zero] using
      tendsto_sum_unlabeledGraphCount_range_div.add tendsto_not_unlabeledIsRigid_div
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun n hn H ↦ ?_⟩
  have hnonneg :
      0 ≤ uniqueSubgraphRatio H -
        (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
          {G : SimpleGraph (Fin n) | HasUniqueEmbedding G H} :=
    sub_nonneg.mpr (binomialRandom_half_real_hasUniqueEmbedding_le_uniqueSubgraphRatio n H)
  rw [abs_of_nonneg hnonneg]
  exact (uniqueSubgraphRatio_sub_binomialRandom_half_le n H).trans_lt (hN₀ n hn)

/-- **Reduction to random labelled graphs (`Filter.Tendsto` form)**: for any sequence of host
graphs `H n : SimpleGraph (Fin n)`, the difference
`uniqueSubgraphRatio (H n) - (G(Fin n, 1 / 2)).real {G | HasUniqueEmbedding G (H n)}` tends to
`0` as `n → ∞`. -/
theorem tendsto_uniqueSubgraphRatio_sub_binomialRandom (H : ∀ n : ℕ, SimpleGraph (Fin n)) :
    Tendsto
      (fun n : ℕ ↦
        uniqueSubgraphRatio (H n) -
          (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
            {G : SimpleGraph (Fin n) | HasUniqueEmbedding G (H n)})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_uniform_bound_uniqueSubgraphRatio_sub_binomialRandom hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact hN₀ n hn (H n)

end ReductionToRandom

/-! ### 4. Concrete Non-Vacuity and Benchmark Witnesses -/

section Witnesses

/-- The edgeless spanning graph `⊥` on `Fin n` is a unique subgraph of every graph
`H : SimpleGraph (Fin n)`. -/
theorem hasUniqueSubgraph_bot_self {n : ℕ} (H : SimpleGraph (Fin n)) :
    HasUniqueSubgraph (⊥ : SimpleGraph (Fin n)) H := by
  rw [hasUniqueSubgraph_iff_copyCount_eq_one, copyCount_bot]

/-- The complete graph `K₂` on `Fin 2` is a unique subgraph of itself. -/
theorem hasUniqueSubgraph_top_top_fin_two :
    HasUniqueSubgraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) := by
  rw [hasUniqueSubgraph_iff]
  refine ⟨⊤, ⟨Subgraph.topIso.symm⟩, fun H' ⟨e⟩ ↦ ?_⟩
  have hverts : H'.verts = Set.univ := by
    classical
    have hcard : Fintype.card H'.verts = Fintype.card (Fin 2) :=
      (Fintype.card_congr e.toEquiv).symm
    exact (set_fintype_card_eq_univ_iff H'.verts).mp hcard
  refine Subgraph.ext hverts ?_
  ext u v
  simp only [Subgraph.top_adj, top_adj]
  refine ⟨fun h ↦ H'.adj_sub h, fun huv ↦ ?_⟩
  have hu : u ∈ H'.verts := hverts ▸ Set.mem_univ u
  have hv : v ∈ H'.verts := hverts ▸ Set.mem_univ v
  have hne : (⟨u, hu⟩ : H'.verts) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
  have htop : (⊤ : SimpleGraph (Fin 2)).Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) :=
    e.symm.injective.ne hne
  have hcoe : H'.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    simpa using e.symm.map_rel_iff.mp htop
  exact hcoe

/-- The complete graph `K₂` on `Fin 2` does not have a unique embedding into itself, because it has
a nontrivial automorphism (swapping the two vertices). -/
theorem not_hasUniqueEmbedding_top_top_fin_two :
    ¬ HasUniqueEmbedding (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) := by
  rw [hasUniqueEmbedding_iff_hasUniqueSubgraph_and_isRigid]
  rintro ⟨_, hrig⟩
  let swapIso : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.swap 0 1
      map_rel_iff' := fun {u v} ↦ by simp }
  have h0 : swapIso 0 = 0 := DFunLike.congr_fun (hrig swapIso) 0
  simp [swapIso] at h0

/-- Non-vacuity witness for `maxUniqueSubgraphRatio`: on `Fin 2`, `maxUniqueSubgraphRatio 2 > 0`.
-/
theorem maxUniqueSubgraphRatio_two_pos : 0 < maxUniqueSubgraphRatio 2 := by
  have hpos_count : 0 < uniqueSubgraphCount (⊤ : SimpleGraph (Fin 2)) := by
    rw [uniqueSubgraphCount_eq_add, Fintype.card_fin]
    have h1 : 0 < Nat.card {U : UnlabeledGraph 2 //
        UnlabeledHasUniqueSubgraph U (⊤ : SimpleGraph (Fin 2))} := by
      have : Nonempty {U : UnlabeledGraph 2 //
          UnlabeledHasUniqueSubgraph U (⊤ : SimpleGraph (Fin 2))} :=
        ⟨⟨Quotient.mk (isoSetoid (Fin 2)) (⊤ : SimpleGraph (Fin 2)),
          hasUniqueSubgraph_top_top_fin_two⟩⟩
      exact Nat.card_pos
    omega
  have hpos_ratio : 0 < uniqueSubgraphRatio (⊤ : SimpleGraph (Fin 2)) := by
    rw [uniqueSubgraphRatio_def, Fintype.card_fin]
    have hnum : (0 : ℝ) < (uniqueSubgraphCount (⊤ : SimpleGraph (Fin 2)) : ℝ) :=
      Nat.cast_pos.mpr hpos_count
    positivity
  exact hpos_ratio.trans_le (uniqueSubgraphRatio_le_maxUniqueSubgraphRatio ⊤)

end Witnesses

end Papers.arxiv_2410_16233
