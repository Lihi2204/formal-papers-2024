module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Choi, Hojin Chu, Suh-Ryung Kim,
   "Competition-common enemy graphs of degree-bounded digraphs", arXiv:2405.13363,
   https://arxiv.org/abs/2405.13363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Competition
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2405_13363.Defs

import PaperLib.Combinatorics.SimpleGraph.MaxDegreeTwo
import Mathlib.Tactic.FinCases
import Papers.arxiv_2405_13363.CompetitionBackground
import Papers.arxiv_2405_13363.Preliminaries
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Forbidden Subdigraph Characterizations for `(2, 2)`-Interval Graphs (`arXiv:2405.13363v1`)

Section 1 forbidden-subdigraph characterizations (`thm:forbidden digraph` and its CCE analogue)
for finite acyclic `(2, 2)`-digraphs whose competition or CCE graphs are interval graphs, inside
`namespace Papers.arxiv_2405_13363`, under standard Lean axioms:

1. **Chordality iff intervality on `PathOrCycleComponents`**:
   `isIntervalGraph_iff_isChordal_of_pathOrCycleComponents`,
   `isIntervalGraph_cceGraph_iff_isChordal`, and
   `isIntervalGraph_competitionGraph_iff_isChordal`.
2. **Hereditary hole preservation and interval closure along `Digraph.Copy` and `≤`**:
   `competitionGraph_neighborSet_finite`, `ncard_competitionGraph_neighborSet_le_two`,
   `exists_cycleGraph_embedding_cceGraph_of_copy`, `exists_cycleGraph_embedding_cceGraph_of_le`,
   `exists_cycleGraph_embedding_competitionGraph_of_copy`,
   `exists_cycleGraph_embedding_competitionGraph_of_le`, `isIntervalGraph_cceGraph_of_copy`,
   `isIntervalGraph_cceGraph_of_le`, `isIntervalGraph_competitionGraph_of_copy`, and
   `isIntervalGraph_competitionGraph_of_le`.
3. **Minimal forbidden subdigraph characterizations and non-vacuity witnesses**:
   `IsMinimalForbiddenCCEDigraph`, `IsMinimalForbiddenCompDigraph`,
   `forbidden_subdigraph_characterization_cce`, `forbidden_subdigraph_characterization_cce_finite`,
   `forbidden_subdigraph_characterization_competition`,
   `forbidden_subdigraph_characterization_competition_finite`,
   `exists_isMinimalForbiddenCompDigraph`, and `exists_isMinimalForbiddenCCEDigraph`.
-/

public section

namespace Papers.arxiv_2405_13363

open SimpleGraph PaperLib.Combinatorics.IntervalGraph

section ChordalityIffIntervality

variable {V : Type*}

/-- A finite simple graph whose connected components are paths or cycles is an interval graph if
and only if it is chordal. -/
theorem isIntervalGraph_iff_isChordal_of_pathOrCycleComponents [Finite V] {G : SimpleGraph V}
    (h : PathOrCycleComponents G) : IsIntervalGraph G ↔ G.IsChordal := by
  refine ⟨IsIntervalGraph.isChordal, fun hch ↦ ?_⟩
  refine PathOrTriangleComponents.isIntervalGraph (pathOrTriangleComponents_iff.mpr fun c ↦ ?_)
  rcases pathOrCycleComponents_iff.mp h c with hp | hc
  · exact .inl hp
  · obtain ⟨n, hn, ⟨e⟩⟩ := isCycleComp_iff.mp hc
    have hle3 : n ≤ 3 := by
      by_contra! h4
      have hemb : cycleGraph n ↪g G := (Embedding.induce c.supp).comp e.symm.toEmbedding
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch n h4).false hemb
    obtain rfl : n = 3 := Nat.le_antisymm hle3 hn
    exact .inr (isTriangleComp_iff.mpr ⟨e⟩)

/-- The CCE graph of a finite `(2, 2)`-degree-bounded digraph is an interval graph if and only if
it is chordal. -/
theorem isIntervalGraph_cceGraph_iff_isChordal [Finite V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) : IsIntervalGraph D.cceGraph ↔ D.cceGraph.IsChordal :=
  isIntervalGraph_iff_isChordal_of_pathOrCycleComponents
    (pathOrCycleComponents_of_isDegreeBounded hD)

/-- The competition graph of a finite `(2, 2)`-degree-bounded digraph is an interval graph if and
only if it is chordal. -/
theorem isIntervalGraph_competitionGraph_iff_isChordal [Finite V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) :
    IsIntervalGraph D.competitionGraph ↔ D.competitionGraph.IsChordal := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hcomp : PathOrCycleComponents D.competitionGraph := pathOrCycleComponents_iff.mpr fun c ↦
    (forall_degree_le_two_iff_forall_connectedComponent.mp
      (fun v ↦ competitionGraph_degree_le_two hD v) c).imp isPathComp_iff.mpr isCycleComp_iff.mpr
  exact isIntervalGraph_iff_isChordal_of_pathOrCycleComponents hcomp

end ChordalityIffIntervality

section HereditaryIntervalClosure

variable {U V : Type*}

private lemma isDegreeBounded_of_copy {D' : Digraph U} {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (f : D'.Copy D) : D'.IsDegreeBounded 2 2 := by
  rw [Digraph.isDegreeBounded_iff]
  refine ⟨fun u hu ↦ hD.isLoopless.not_adj_self (f u) (f.map_adj hu), fun u ↦ ?_⟩
  have hin_sub : f '' D'.inNeighborSet u ⊆ D.inNeighborSet (f u) := by
    rintro _ ⟨w, hw, rfl⟩; exact f.map_adj hw
  have hout_sub : f '' D'.outNeighborSet u ⊆ D.outNeighborSet (f u) := by
    rintro _ ⟨w, hw, rfl⟩; exact f.map_adj hw
  refine ⟨((hD.inNeighborSet_finite (f u)).subset hin_sub).of_finite_image f.injective.injOn, ?_,
    ((hD.outNeighborSet_finite (f u)).subset hout_sub).of_finite_image f.injective.injOn, ?_⟩
  · rw [← Set.ncard_image_of_injective _ f.injective]
    exact (Set.ncard_le_ncard hin_sub (hD.inNeighborSet_finite (f u))).trans
      (hD.ncard_inNeighborSet_le (f u))
  · rw [← Set.ncard_image_of_injective _ f.injective]
    exact (Set.ncard_le_ncard hout_sub (hD.outNeighborSet_finite (f u))).trans
      (hD.ncard_outNeighborSet_le (f u))

private lemma competitionGraph_neighborSet_subset_biUnion [DecidableEq V] {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (v : V) :
    D.competitionGraph.neighborSet v ⊆
      (((hD.outNeighborSet_finite v).toFinset.biUnion
        fun x ↦ (hD.inNeighborSet_finite x).toFinset.erase v) : Set V) := by
  intro u hu
  rw [mem_neighborSet, Digraph.competitionGraph_adj] at hu
  obtain ⟨hne, x, hvx, hux⟩ := hu
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x,
    (Set.Finite.mem_toFinset _).mpr hvx,
    Finset.mem_erase.mpr ⟨hne.symm, (Set.Finite.mem_toFinset _).mpr hux⟩⟩)

/-- Every vertex in the competition graph of a `(2, 2)`-degree-bounded digraph has finitely many
neighbors. -/
theorem competitionGraph_neighborSet_finite {D : Digraph V} (hD : D.IsDegreeBounded 2 2) (v : V) :
    (D.competitionGraph.neighborSet v).Finite := by
  classical
  exact ((hD.outNeighborSet_finite v).toFinset.biUnion _).finite_toSet.subset
    (competitionGraph_neighborSet_subset_biUnion hD v)

/-- Every vertex in the competition graph of a `(2, 2)`-degree-bounded digraph has at most `2`
neighbors. -/
theorem ncard_competitionGraph_neighborSet_le_two {D : Digraph V} (hD : D.IsDegreeBounded 2 2)
    (v : V) : (D.competitionGraph.neighborSet v).ncard ≤ 2 := by
  classical
  let S : Finset V := (hD.outNeighborSet_finite v).toFinset
  let T : V → Finset V := fun x ↦ (hD.inNeighborSet_finite x).toFinset.erase v
  have hT : ∀ x ∈ S, (T x).card ≤ 1 := by
    intro x hx
    have hvx : D.Adj v x := (Set.Finite.mem_toFinset _).mp hx
    have hmem : v ∈ (hD.inNeighborSet_finite x).toFinset := (Set.Finite.mem_toFinset _).mpr hvx
    have hcard : (hD.inNeighborSet_finite x).toFinset.card ≤ 2 := by
      rw [← Set.ncard_coe_finset, (hD.inNeighborSet_finite x).coe_toFinset]
      exact hD.ncard_inNeighborSet_le x
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hS : S.card ≤ 2 := by
    rw [← Set.ncard_coe_finset]
    dsimp [S]
    rw [(hD.outNeighborSet_finite v).coe_toFinset]
    exact hD.ncard_outNeighborSet_le v
  calc (D.competitionGraph.neighborSet v).ncard
      ≤ (S.biUnion T : Set V).ncard :=
        Set.ncard_le_ncard (competitionGraph_neighborSet_subset_biUnion hD v)
          (S.biUnion T).finite_toSet
    _ = (S.biUnion T).card := Set.ncard_coe_finset _
    _ ≤ ∑ x ∈ S, (T x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, 1 := Finset.sum_le_sum hT
    _ = S.card := by simp
    _ ≤ 2 := hS

private def copy_cceGraph_of_copy {D' : Digraph U} {D : Digraph V} (f : D'.Copy D) :
    SimpleGraph.Copy D'.cceGraph D.cceGraph where
  toHom := ⟨f, fun {u v} hadj ↦ by
    rw [Digraph.cceGraph_adj] at hadj ⊢
    obtain ⟨hne, ⟨x, hux, hvx⟩, ⟨y, hyu, hyv⟩⟩ := hadj
    exact ⟨f.injective.ne hne, ⟨f x, f.map_adj hux, f.map_adj hvx⟩,
      ⟨f y, f.map_adj hyu, f.map_adj hyv⟩⟩⟩
  injective' := f.injective

private def copy_competitionGraph_of_copy {D' : Digraph U} {D : Digraph V} (f : D'.Copy D) :
    SimpleGraph.Copy D'.competitionGraph D.competitionGraph where
  toHom := ⟨f, fun {u v} hadj ↦ by
    rw [Digraph.competitionGraph_adj] at hadj ⊢
    obtain ⟨hne, x, hux, hvx⟩ := hadj
    exact ⟨f.injective.ne hne, f x, f.map_adj hux, f.map_adj hvx⟩⟩
  injective' := f.injective

private lemma exists_cycleGraph_embedding_of_copy_of_ncard_le_two {G : SimpleGraph U}
    {H : SimpleGraph V} (hH : ∀ v : V, (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard ≤ 2)
    (f : SimpleGraph.Copy G H) {m : ℕ} (c : cycleGraph m ↪g G) :
    Nonempty (cycleGraph m ↪g H) := by
  let g : Fin m → V := fun i ↦ f (c i)
  have hginj : Function.Injective g := f.injective.comp c.injective
  refine ⟨⟨⟨g, hginj⟩, fun {i j} ↦ ?_⟩⟩
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_adj (c.map_rel_iff.mpr hadj)⟩
  by_cases hm3 : m ≤ 3
  · rw [cycleGraph_eq_top_iff.mpr hm3, SimpleGraph.top_adj]
    exact fun hij ↦ hadj.ne (congrArg g hij)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have hpred_c : (cycleGraph (k + 3)).Adj i (i - 1) := by
      have h := TauCeti.cycleGraph_adj_add_one (m := k + 3) (by omega) (i - 1)
      rw [sub_add_cancel] at h
      exact h.symm
    have hsucc_c : (cycleGraph (k + 3)).Adj i (i + 1) :=
      TauCeti.cycleGraph_adj_add_one (m := k + 3) (by omega) i
    have hpred_adj : H.Adj (g i) (g (i - 1)) := f.toHom.map_adj (c.map_rel_iff.mpr hpred_c)
    have hsucc_adj : H.Adj (g i) (g (i + 1)) := f.toHom.map_adj (c.map_rel_iff.mpr hsucc_c)
    have hne_ps : g (i - 1) ≠ g (i + 1) := hginj.ne fun heq ↦ by
      have h2 := congrArg Fin.val (left_eq_add.mp (show i = i + (1 + 1) by
        calc i = i - 1 + 1 := (sub_add_cancel i 1).symm
          _ = i + 1 + 1 := by rw [heq]
          _ = i + (1 + 1) := add_assoc i 1 1))
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 3),
        Nat.mod_eq_of_lt (by omega : 2 < k + 3)] at h2
    have hmem : g j ∈ ({g (i - 1), g (i + 1)} : Set V) := by
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      have hsub : ({g j, g (i - 1), g (i + 1)} : Set V) ⊆ H.neighborSet (g i) := by
        rintro x (rfl | rfl | rfl) <;> assumption
      have h3 : ({g j, g (i - 1), g (i + 1)} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hnot.1, hnot.2]) (Set.toFinite _),
          Set.ncard_pair hne_ps]
      have := (Set.ncard_le_ncard hsub (hH (g i)).1).trans (hH (g i)).2
      omega
    rcases hmem with hj | hj <;> rwa [hginj hj]

/-- If `D` is `(2, 2)`-degree-bounded and `f : D'.Copy D`, every `cycleGraph m` embedding into
`D'.cceGraph` transfers to an induced embedding into `D.cceGraph`. -/
theorem exists_cycleGraph_embedding_cceGraph_of_copy {D' : Digraph U} {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (f : D'.Copy D) {m : ℕ} (c : cycleGraph m ↪g D'.cceGraph) :
    Nonempty (cycleGraph m ↪g D.cceGraph) :=
  exists_cycleGraph_embedding_of_copy_of_ncard_le_two
    (fun v ↦ ⟨cceGraph_neighborSet_finite hD v, ncard_cceGraph_neighborSet_le_two hD v⟩)
    (copy_cceGraph_of_copy f) c

/-- Spanning subdigraph version of `exists_cycleGraph_embedding_cceGraph_of_copy`. -/
theorem exists_cycleGraph_embedding_cceGraph_of_le {D' D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (hle : D' ≤ D) {m : ℕ} (c : cycleGraph m ↪g D'.cceGraph) :
    Nonempty (cycleGraph m ↪g D.cceGraph) :=
  exists_cycleGraph_embedding_cceGraph_of_copy hD (Digraph.Copy.ofLE hle) c

/-- If `D` is `(2, 2)`-degree-bounded and `f : D'.Copy D`, every `cycleGraph m` embedding into
`D'.competitionGraph` transfers to an induced embedding into `D.competitionGraph`. -/
theorem exists_cycleGraph_embedding_competitionGraph_of_copy {D' : Digraph U} {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (f : D'.Copy D) {m : ℕ}
    (c : cycleGraph m ↪g D'.competitionGraph) : Nonempty (cycleGraph m ↪g D.competitionGraph) :=
  exists_cycleGraph_embedding_of_copy_of_ncard_le_two
    (fun v ↦ ⟨competitionGraph_neighborSet_finite hD v,
      ncard_competitionGraph_neighborSet_le_two hD v⟩)
    (copy_competitionGraph_of_copy f) c

/-- Spanning subdigraph version of `exists_cycleGraph_embedding_competitionGraph_of_copy`. -/
theorem exists_cycleGraph_embedding_competitionGraph_of_le {D' D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (hle : D' ≤ D) {m : ℕ}
    (c : cycleGraph m ↪g D'.competitionGraph) : Nonempty (cycleGraph m ↪g D.competitionGraph) :=
  exists_cycleGraph_embedding_competitionGraph_of_copy hD (Digraph.Copy.ofLE hle) c

/-- If `D'` is finite, `D` is `(2, 2)`-degree-bounded with interval CCE graph, and
`f : D'.Copy D`, then `D'.cceGraph` is also an interval graph. -/
theorem isIntervalGraph_cceGraph_of_copy [Finite U] {D' : Digraph U} {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (f : D'.Copy D) (hInt : IsIntervalGraph D.cceGraph) :
    IsIntervalGraph D'.cceGraph := by
  have hD' : D'.IsDegreeBounded 2 2 := isDegreeBounded_of_copy hD f
  rw [isIntervalGraph_cceGraph_iff_isChordal hD',
    isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  exact fun m hm ↦ ⟨fun c ↦
    (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hInt.isChordal m hm).false
      (exists_cycleGraph_embedding_cceGraph_of_copy hD f c).some⟩

/-- If `D` is finite and `(2, 2)`-degree-bounded with interval CCE graph and `D' ≤ D`, then
`D'.cceGraph` is also an interval graph. -/
theorem isIntervalGraph_cceGraph_of_le [Finite V] {D' D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (hle : D' ≤ D) (hInt : IsIntervalGraph D.cceGraph) :
    IsIntervalGraph D'.cceGraph :=
  isIntervalGraph_cceGraph_of_copy hD (Digraph.Copy.ofLE hle) hInt

/-- If `D'` is finite, `D` is `(2, 2)`-degree-bounded with interval competition graph, and
`f : D'.Copy D`, then `D'.competitionGraph` is also an interval graph. -/
theorem isIntervalGraph_competitionGraph_of_copy [Finite U] {D' : Digraph U} {D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (f : D'.Copy D)
    (hInt : IsIntervalGraph D.competitionGraph) : IsIntervalGraph D'.competitionGraph := by
  have hD' : D'.IsDegreeBounded 2 2 := isDegreeBounded_of_copy hD f
  rw [isIntervalGraph_competitionGraph_iff_isChordal hD',
    isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  exact fun m hm ↦ ⟨fun c ↦
    (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hInt.isChordal m hm).false
      (exists_cycleGraph_embedding_competitionGraph_of_copy hD f c).some⟩

/-- If `D` is finite and `(2, 2)`-degree-bounded with interval competition graph and `D' ≤ D`, then
`D'.competitionGraph` is also an interval graph. -/
theorem isIntervalGraph_competitionGraph_of_le [Finite V] {D' D : Digraph V}
    (hD : D.IsDegreeBounded 2 2) (hle : D' ≤ D) (hInt : IsIntervalGraph D.competitionGraph) :
    IsIntervalGraph D'.competitionGraph :=
  isIntervalGraph_competitionGraph_of_copy hD (Digraph.Copy.ofLE hle) hInt

end HereditaryIntervalClosure

section MinimalForbiddenSubdigraphs

variable {U V : Type*}

/-- Minimal forbidden subdigraph for interval `(2, 2)`-CCE graphs: an acyclic `(2, 2)`-digraph
with no isolated vertices whose CCE graph is non-interval, while deleting any arc produces an
interval CCE graph. -/
def IsMinimalForbiddenCCEDigraph (F : Digraph V) : Prop :=
  F.IsAcyclicDegreeBounded 2 2 ∧
    ¬ IsIntervalGraph F.cceGraph ∧
    (∀ v : V, ¬ F.IsIsolatedVertex v) ∧
    (∀ u v : V, F.Adj u v → IsIntervalGraph (F.eraseArc u v).cceGraph)

lemma isMinimalForbiddenCCEDigraph_def (F : Digraph V) :
    IsMinimalForbiddenCCEDigraph F =
      (F.IsAcyclicDegreeBounded 2 2 ∧ ¬ IsIntervalGraph F.cceGraph ∧
        (∀ v : V, ¬ F.IsIsolatedVertex v) ∧
        (∀ u v : V, F.Adj u v → IsIntervalGraph (F.eraseArc u v).cceGraph)) := by
  rw [IsMinimalForbiddenCCEDigraph]

theorem isMinimalForbiddenCCEDigraph_iff {F : Digraph V} :
    IsMinimalForbiddenCCEDigraph F ↔
      F.IsAcyclicDegreeBounded 2 2 ∧ ¬ IsIntervalGraph F.cceGraph ∧
        (∀ v : V, ¬ F.IsIsolatedVertex v) ∧
        (∀ u v : V, F.Adj u v → IsIntervalGraph (F.eraseArc u v).cceGraph) := by
  rw [IsMinimalForbiddenCCEDigraph]

/-- Minimal forbidden subdigraph for interval `(2, 2)`-competition graphs: an acyclic
`(2, 2)`-digraph with no isolated vertices whose competition graph is non-interval, while deleting
any arc produces an interval competition graph. -/
def IsMinimalForbiddenCompDigraph (F : Digraph V) : Prop :=
  F.IsAcyclicDegreeBounded 2 2 ∧
    ¬ IsIntervalGraph F.competitionGraph ∧
    (∀ v : V, ¬ F.IsIsolatedVertex v) ∧
    (∀ u v : V, F.Adj u v → IsIntervalGraph (F.eraseArc u v).competitionGraph)

lemma isMinimalForbiddenCompDigraph_def (F : Digraph V) :
    IsMinimalForbiddenCompDigraph F =
      (F.IsAcyclicDegreeBounded 2 2 ∧ ¬ IsIntervalGraph F.competitionGraph ∧
        (∀ v : V, ¬ F.IsIsolatedVertex v) ∧
        (∀ u v : V, F.Adj u v → IsIntervalGraph (F.eraseArc u v).competitionGraph)) := by
  rw [IsMinimalForbiddenCompDigraph]

theorem isMinimalForbiddenCompDigraph_iff {F : Digraph V} :
    IsMinimalForbiddenCompDigraph F ↔
      F.IsAcyclicDegreeBounded 2 2 ∧ ¬ IsIntervalGraph F.competitionGraph ∧
        (∀ v : V, ¬ F.IsIsolatedVertex v) ∧
        (∀ u v : V, F.Adj u v → IsIntervalGraph (F.eraseArc u v).competitionGraph) := by
  rw [IsMinimalForbiddenCompDigraph]

private def eraseArcIso {F : Digraph U} {F' : Digraph V} (φ : F.Iso F') (u v : U) :
    (F.eraseArc u v).Iso (F'.eraseArc (φ u) (φ v)) where
  toEquiv := φ.toEquiv
  map_rel_iff' {a b} := by
    simp only [Digraph.eraseArc_adj, RelIso.coe_fn_toEquiv, φ.map_rel_iff, φ.injective.eq_iff]

private lemma forall_not_isIsolatedVertex_iff_of_iso {F : Digraph U} {F' : Digraph V}
    (φ : F.Iso F') : (∀ v : U, ¬ F.IsIsolatedVertex v) ↔ ∀ w : V, ¬ F'.IsIsolatedVertex w := by
  refine ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective w
    exact h u fun x ↦ ⟨fun h1 ↦ (hw (φ x)).1 (φ.map_rel_iff.mpr h1),
      fun h2 ↦ (hw (φ x)).2 (φ.map_rel_iff.mpr h2)⟩
  · exact h (φ u) fun y ↦ by
      obtain ⟨x, rfl⟩ := φ.surjective y
      exact ⟨fun h1 ↦ (hu x).1 (φ.map_rel_iff.mp h1), fun h2 ↦ (hu x).2 (φ.map_rel_iff.mp h2)⟩

/-- Minimal forbidden CCE-digraphs are invariant under digraph isomorphism. -/
theorem isMinimalForbiddenCCEDigraph_iff_of_iso {F : Digraph U} {F' : Digraph V} (φ : F.Iso F') :
    IsMinimalForbiddenCCEDigraph F ↔ IsMinimalForbiddenCCEDigraph F' := by
  simp only [isMinimalForbiddenCCEDigraph_iff]
  refine and_congr φ.isAcyclicDegreeBounded_iff
    (and_congr (not_congr
      (PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff φ.cceGraph))
      (and_congr (forall_not_isIsolatedVertex_iff_of_iso φ) ?_))
  refine ⟨fun h x y hxy ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    exact (PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff
      (eraseArcIso φ u v).cceGraph).mp (h u v (φ.map_rel_iff.mp hxy))
  · exact (PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff
      (eraseArcIso φ u v).cceGraph).mpr (h (φ u) (φ v) (φ.map_rel_iff.mpr huv))

/-- Minimal forbidden competition digraphs are invariant under digraph isomorphism. -/
theorem isMinimalForbiddenCompDigraph_iff_of_iso {F : Digraph U} {F' : Digraph V} (φ : F.Iso F') :
    IsMinimalForbiddenCompDigraph F ↔ IsMinimalForbiddenCompDigraph F' := by
  simp only [isMinimalForbiddenCompDigraph_iff]
  refine and_congr φ.isAcyclicDegreeBounded_iff
    (and_congr (not_congr
      (PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff φ.competitionGraph))
      (and_congr (forall_not_isIsolatedVertex_iff_of_iso φ) ?_))
  refine ⟨fun h x y hxy ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    exact (PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff
      (eraseArcIso φ u v).competitionGraph).mp (h u v (φ.map_rel_iff.mp hxy))
  · exact (PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff
      (eraseArcIso φ u v).competitionGraph).mpr (h (φ u) (φ v) (φ.map_rel_iff.mpr huv))

/-- Any finite minimal forbidden CCE-digraph is isomorphic to one on `Fin k`. -/
theorem IsMinimalForbiddenCCEDigraph.nonempty_iso_fin [Finite V] {F : Digraph V}
    (hF : IsMinimalForbiddenCCEDigraph F) :
    ∃ (k : ℕ) (F' : Digraph (Fin k)), IsMinimalForbiddenCCEDigraph F' ∧ Nonempty (F.Iso F') := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let F' : Digraph (Fin (Fintype.card V)) := { Adj := fun i j ↦ F.Adj (e.symm i) (e.symm j) }
  let φ : F.Iso F' := ⟨e, fun {a b} ↦ by simp [F']⟩
  exact ⟨Fintype.card V, F', (isMinimalForbiddenCCEDigraph_iff_of_iso φ).mp hF, ⟨φ⟩⟩

/-- Any finite minimal forbidden competition digraph is isomorphic to one on `Fin k`. -/
theorem IsMinimalForbiddenCompDigraph.nonempty_iso_fin [Finite V] {F : Digraph V}
    (hF : IsMinimalForbiddenCompDigraph F) :
    ∃ (k : ℕ) (F' : Digraph (Fin k)), IsMinimalForbiddenCompDigraph F' ∧ Nonempty (F.Iso F') := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let F' : Digraph (Fin (Fintype.card V)) := { Adj := fun i j ↦ F.Adj (e.symm i) (e.symm j) }
  let φ : F.Iso F' := ⟨e, fun {a b} ↦ by simp [F']⟩
  exact ⟨Fintype.card V, F', (isMinimalForbiddenCompDigraph_iff_of_iso φ).mp hF, ⟨φ⟩⟩

private lemma arcCount_eraseArc_lt [Fintype V] {D' : Digraph V} {u v : V} (huv : D'.Adj u v) :
    (D'.eraseArc u v).arcCount < D'.arcCount := by
  rw [Digraph.arcCount_def, Digraph.arcCount_def]
  have hsub : (D'.eraseArc u v).arcSet ⊂ D'.arcSet := by
    refine ⟨fun p hp ↦ (Digraph.eraseArc_adj D' u v p.1 p.2).mp hp |>.1, fun hsub' ↦ ?_⟩
    have hmem : (u, v) ∈ (D'.eraseArc u v).arcSet := hsub' (Digraph.mem_arcSet_iff.mpr huv)
    rw [Digraph.mem_arcSet_iff, Digraph.eraseArc_adj] at hmem
    exact hmem.2 ⟨rfl, rfl⟩
  exact Set.ncard_lt_ncard hsub (Set.toFinite _)

private lemma not_isIsolatedVertex_induce_nonIsolatedSet {D' : Digraph V} (x : D'.nonIsolatedSet) :
    ¬ (D'.induce D'.nonIsolatedSet).IsIsolatedVertex x := by
  intro hx
  apply Digraph.mem_nonIsolatedSet_iff.mp x.2
  intro w
  by_cases hw : w ∈ D'.nonIsolatedSet
  · simpa [Digraph.induce_adj] using hx ⟨w, hw⟩
  · rw [Digraph.mem_nonIsolatedSet_iff, not_not] at hw
    exact ⟨fun h ↦ (hw x.1).2 h, fun h ↦ (hw x.1).1 h⟩

private lemma cceGraph_iso_induce_nonIsolatedSet_sum_bot (D' : Digraph V) :
    Nonempty (D'.cceGraph ≃g
      ((D'.induce D'.nonIsolatedSet).cceGraph ⊕g
        (⊥ : SimpleGraph (D'.nonIsolatedSetᶜ : Set V)))) := by
  classical
  let S := D'.nonIsolatedSet
  refine ⟨⟨(Equiv.sumCompl (· ∈ S)).symm, fun {u v} ↦ ?_⟩⟩
  have hbot : ∀ a : V, a ∉ S → D'.cceGraph.IsIsolated a := by
    intro a ha b hadj
    rw [Digraph.mem_nonIsolatedSet_iff, not_not] at ha
    obtain ⟨_, ⟨x, hax, _⟩, _⟩ := (Digraph.cceGraph_adj D' a b).mp hadj
    exact (ha x).1 hax
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [Equiv.sumCompl_symm_apply_of_pos hu, Equiv.sumCompl_symm_apply_of_pos hv,
      sum_adj_inl, Digraph.cceGraph_adj, Digraph.induce_adj]
    refine ⟨fun ⟨hne, ⟨x, hux, hvx⟩, ⟨y, hyu, hyv⟩⟩ ↦
      ⟨fun h ↦ hne (Subtype.ext h), ⟨x.1, hux, hvx⟩, ⟨y.1, hyu, hyv⟩⟩,
      fun ⟨hne, ⟨x, hux, hvx⟩, ⟨y, hyu, hyv⟩⟩ ↦ ?_⟩
    exact ⟨fun h ↦ hne (congrArg Subtype.val h),
      ⟨⟨x, fun h ↦ (h u).2 hux⟩, hux, hvx⟩, ⟨⟨y, fun h ↦ (h u).1 hyu⟩, hyu, hyv⟩⟩
  · simp only [Equiv.sumCompl_symm_apply_of_pos hu, Equiv.sumCompl_symm_apply_of_neg hv, sum_adj]
    exact iff_of_false id fun hadj ↦ hbot v hv u hadj.symm
  · simp only [Equiv.sumCompl_symm_apply_of_neg hu, Equiv.sumCompl_symm_apply_of_pos hv, sum_adj]
    exact iff_of_false id fun hadj ↦ hbot u hu v hadj
  · simp only [Equiv.sumCompl_symm_apply_of_neg hu, Equiv.sumCompl_symm_apply_of_neg hv,
      sum_adj, bot_adj]
    exact iff_of_false id fun hadj ↦ hbot u hu v hadj

private lemma competitionGraph_iso_induce_nonIsolatedSet_sum_bot (D' : Digraph V) :
    Nonempty (D'.competitionGraph ≃g
      ((D'.induce D'.nonIsolatedSet).competitionGraph ⊕g
        (⊥ : SimpleGraph (D'.nonIsolatedSetᶜ : Set V)))) := by
  classical
  let S := D'.nonIsolatedSet
  refine ⟨⟨(Equiv.sumCompl (· ∈ S)).symm, fun {u v} ↦ ?_⟩⟩
  have hbot : ∀ a : V, a ∉ S → D'.competitionGraph.IsIsolated a := by
    intro a ha b hadj
    rw [Digraph.mem_nonIsolatedSet_iff, not_not] at ha
    obtain ⟨_, x, hax, _⟩ := (Digraph.competitionGraph_adj D' a b).mp hadj
    exact (ha x).1 hax
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [Equiv.sumCompl_symm_apply_of_pos hu, Equiv.sumCompl_symm_apply_of_pos hv,
      sum_adj_inl, Digraph.competitionGraph_adj, Digraph.induce_adj]
    refine ⟨fun ⟨hne, x, hux, hvx⟩ ↦ ⟨fun h ↦ hne (Subtype.ext h), x.1, hux, hvx⟩,
      fun ⟨hne, x, hux, hvx⟩ ↦ ?_⟩
    exact ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨x, fun h ↦ (h u).2 hux⟩, hux, hvx⟩
  · simp only [Equiv.sumCompl_symm_apply_of_pos hu, Equiv.sumCompl_symm_apply_of_neg hv, sum_adj]
    exact iff_of_false id fun hadj ↦ hbot v hv u hadj.symm
  · simp only [Equiv.sumCompl_symm_apply_of_neg hu, Equiv.sumCompl_symm_apply_of_pos hv, sum_adj]
    exact iff_of_false id fun hadj ↦ hbot u hu v hadj
  · simp only [Equiv.sumCompl_symm_apply_of_neg hu, Equiv.sumCompl_symm_apply_of_neg hv,
      sum_adj, bot_adj]
    exact iff_of_false id fun hadj ↦ hbot u hu v hadj

private def eraseArcInduceCopy (D' : Digraph V) (S : Set V) (x y : S) :
    ((D'.induce S).eraseArc x y).Copy (D'.eraseArc x.1 y.1) where
  toHom := ⟨Subtype.val, fun {_ _} ⟨hab, hne⟩ ↦
    ⟨Digraph.induce_adj.mp hab, fun ⟨ha, hb⟩ ↦ hne ⟨Subtype.ext ha, Subtype.ext hb⟩⟩⟩
  injective' := Subtype.val_injective

/-- Forbidden subdigraph characterization for `(2, 2)`-CCE graphs being interval graphs. -/
theorem forbidden_subdigraph_characterization_cce [Finite V] {D : Digraph V}
    (hD : D.IsAcyclicDegreeBounded 2 2) :
    IsIntervalGraph D.cceGraph ↔
      ∀ (k : ℕ) (F : Digraph (Fin k)), IsMinimalForbiddenCCEDigraph F → F.IsFree D := by
  refine ⟨fun hInt k F hF ⟨f⟩ ↦ (isMinimalForbiddenCCEDigraph_iff.mp hF).2.1
    (isIntervalGraph_cceGraph_of_copy hD.isDegreeBounded f hInt), fun hFree ↦ ?_⟩
  by_contra hNotInt
  classical
  have : Fintype V := Fintype.ofFinite V
  have hEx : ∃ n : ℕ, ∃ D' : Digraph V,
      D' ≤ D ∧ ¬ IsIntervalGraph D'.cceGraph ∧ D'.arcCount = n :=
    ⟨D.arcCount, D, le_rfl, hNotInt, rfl⟩
  obtain ⟨D', hD'_le, hD'_notInt, hD'_arc⟩ := Nat.find_spec hEx
  have hD'_acyc : D'.IsAcyclicDegreeBounded 2 2 := hD.anti hD'_le
  have hD'_min : ∀ u v : V, D'.Adj u v → IsIntervalGraph (D'.eraseArc u v).cceGraph := by
    intro u v huv; by_contra hnot
    exact Nat.find_min hEx (hD'_arc ▸ arcCount_eraseArc_lt huv)
      ⟨D'.eraseArc u v, (D'.eraseArc_le u v).trans hD'_le, hnot, rfl⟩
  let D'' := D'.induce D'.nonIsolatedSet
  have hD''_notInt : ¬ IsIntervalGraph D''.cceGraph := fun hInt'' ↦ by
    obtain ⟨e⟩ := cceGraph_iso_induce_nonIsolatedSet_sum_bot D'
    exact hD'_notInt ((PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff e).mpr
      (isIntervalGraph_sum_iff.mpr ⟨hInt'', isIntervalGraph_bot⟩))
  have hD''_min : IsMinimalForbiddenCCEDigraph D'' := by
    rw [isMinimalForbiddenCCEDigraph_iff]
    exact ⟨hD'_acyc.induce _, hD''_notInt, not_isIsolatedVertex_induce_nonIsolatedSet,
      fun x y hxy ↦ isIntervalGraph_cceGraph_of_copy
        (hD'_acyc.isDegreeBounded.anti (D'.eraseArc_le x.1 y.1))
        (eraseArcInduceCopy D' D'.nonIsolatedSet x y) (hD'_min x.1 y.1 (Digraph.induce_adj.mp hxy))⟩
  obtain ⟨k, F, hF_min, ⟨φ⟩⟩ := hD''_min.nonempty_iso_fin
  exact hFree k F hF_min
    ⟨((Digraph.Copy.ofLE hD'_le).comp (Digraph.Copy.induce D' _)).comp (Digraph.Copy.ofIso φ.symm)⟩

/-- Type-level finite-digraph form of `forbidden_subdigraph_characterization_cce`. -/
theorem forbidden_subdigraph_characterization_cce_finite [Finite V] {D : Digraph V}
    (hD : D.IsAcyclicDegreeBounded 2 2) :
    IsIntervalGraph D.cceGraph ↔
      ∀ (W : Type) [Finite W] (F : Digraph W), IsMinimalForbiddenCCEDigraph F → F.IsFree D := by
  rw [forbidden_subdigraph_characterization_cce hD]
  refine ⟨fun h W _ F hF ↦ ?_, fun h k F hF ↦ h (Fin k) F hF⟩
  obtain ⟨k, F', hF', ⟨φ⟩⟩ := hF.nonempty_iso_fin
  exact (Digraph.Iso.containsCopy_iff_left φ).not.mpr (h k F' hF')

/-- Forbidden subdigraph characterization for `(2, 2)`-competition graphs being interval graphs
(`thm:forbidden digraph`, `\cite{Hefner1991ic}`). -/
theorem forbidden_subdigraph_characterization_competition [Finite V] {D : Digraph V}
    (hD : D.IsAcyclicDegreeBounded 2 2) :
    IsIntervalGraph D.competitionGraph ↔
      ∀ (k : ℕ) (F : Digraph (Fin k)), IsMinimalForbiddenCompDigraph F → F.IsFree D := by
  refine ⟨fun hInt k F hF ⟨f⟩ ↦ (isMinimalForbiddenCompDigraph_iff.mp hF).2.1
    (isIntervalGraph_competitionGraph_of_copy hD.isDegreeBounded f hInt), fun hFree ↦ ?_⟩
  by_contra hNotInt
  classical
  have : Fintype V := Fintype.ofFinite V
  have hEx : ∃ n : ℕ, ∃ D' : Digraph V,
      D' ≤ D ∧ ¬ IsIntervalGraph D'.competitionGraph ∧ D'.arcCount = n :=
    ⟨D.arcCount, D, le_rfl, hNotInt, rfl⟩
  obtain ⟨D', hD'_le, hD'_notInt, hD'_arc⟩ := Nat.find_spec hEx
  have hD'_acyc : D'.IsAcyclicDegreeBounded 2 2 := hD.anti hD'_le
  have hD'_min : ∀ u v : V, D'.Adj u v → IsIntervalGraph (D'.eraseArc u v).competitionGraph := by
    intro u v huv; by_contra hnot
    exact Nat.find_min hEx (hD'_arc ▸ arcCount_eraseArc_lt huv)
      ⟨D'.eraseArc u v, (D'.eraseArc_le u v).trans hD'_le, hnot, rfl⟩
  let D'' := D'.induce D'.nonIsolatedSet
  have hD''_notInt : ¬ IsIntervalGraph D''.competitionGraph := fun hInt'' ↦ by
    obtain ⟨e⟩ := competitionGraph_iso_induce_nonIsolatedSet_sum_bot D'
    exact hD'_notInt ((PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff e).mpr
      (isIntervalGraph_sum_iff.mpr ⟨hInt'', isIntervalGraph_bot⟩))
  have hD''_min : IsMinimalForbiddenCompDigraph D'' := by
    rw [isMinimalForbiddenCompDigraph_iff]
    exact ⟨hD'_acyc.induce _, hD''_notInt, not_isIsolatedVertex_induce_nonIsolatedSet,
      fun x y hxy ↦ isIntervalGraph_competitionGraph_of_copy
        (hD'_acyc.isDegreeBounded.anti (D'.eraseArc_le x.1 y.1))
        (eraseArcInduceCopy D' D'.nonIsolatedSet x y) (hD'_min x.1 y.1 (Digraph.induce_adj.mp hxy))⟩
  obtain ⟨k, F, hF_min, ⟨φ⟩⟩ := hD''_min.nonempty_iso_fin
  exact hFree k F hF_min
    ⟨((Digraph.Copy.ofLE hD'_le).comp (Digraph.Copy.induce D' _)).comp (Digraph.Copy.ofIso φ.symm)⟩

/-- Type-level finite-digraph form of `forbidden_subdigraph_characterization_competition`. -/
theorem forbidden_subdigraph_characterization_competition_finite [Finite V] {D : Digraph V}
    (hD : D.IsAcyclicDegreeBounded 2 2) :
    IsIntervalGraph D.competitionGraph ↔
      ∀ (W : Type) [Finite W] (F : Digraph W), IsMinimalForbiddenCompDigraph F → F.IsFree D := by
  rw [forbidden_subdigraph_characterization_competition hD]
  refine ⟨fun h W _ F hF ↦ ?_, fun h k F hF ↦ h (Fin k) F hF⟩
  obtain ⟨k, F', hF', ⟨φ⟩⟩ := hF.nonempty_iso_fin
  exact (Digraph.Iso.containsCopy_iff_left φ).not.mpr (h k F' hF')

/-- Non-vacuity witness: there exists a finite minimal forbidden `(2, 2)`-competition digraph. -/
theorem exists_isMinimalForbiddenCompDigraph :
    ∃ (k : ℕ) (F : Digraph (Fin k)), IsMinimalForbiddenCompDigraph F := by
  have hacyc : (cycleTwoSinkGadget 4).IsAcyclicDegreeBounded 2 2 :=
    cycleTwoSinkGadget_isAcyclicDegreeBounded (by omega)
  have hnotInt : ¬ IsIntervalGraph (cycleTwoSinkGadget 4).competitionGraph := fun hInt ↦
    not_isIntervalGraph_cycleGraph le_rfl
      (isIntervalGraph_sum_iff.mp
        ((PaperLib.Combinatorics.IntervalGraph.Iso.isIntervalGraph_iff
          (cycleTwoSinkGadgetCompetitionIso (by omega))).mp hInt)).1
  by_contra hnone
  exact hnotInt
    ((forbidden_subdigraph_characterization_competition hacyc).mpr fun k F hF _ ↦
      hnone ⟨k, F, hF⟩)

private def d6Adj (a b : Fin 11) : Bool :=
  match a.val, b.val with
  | 0, 4 | 3, 4 | 4, 1 | 4, 2 => true
  | 0, 5 | 1, 5 | 1, 6 | 2, 6 | 2, 7 | 3, 7 => true
  | 8, 0 | 8, 1 | 9, 0 | 9, 3 | 10, 3 | 10, 2 => true
  | _, _ => false

private def d6Digraph : Digraph (Fin 11) where
  Adj a b := d6Adj a b = true

private instance instDecidableRelD6DigraphAdj : DecidableRel d6Digraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (d6Adj a b = true))

private lemma d6Digraph_isAcyclicDegreeBounded : d6Digraph.IsAcyclicDegreeBounded 2 2 := by
  let rank : Fin 11 → ℕ := ![1, 3, 3, 1, 2, 4, 4, 4, 0, 0, 0]
  have hrank : ∀ u v : Fin 11, d6Digraph.Adj u v → rank u < rank v := by decide
  have htrans : ∀ u v : Fin 11, Relation.TransGen d6Digraph.Adj u v → rank u < rank v := by
    intro u v h
    induction h with
    | single huv => exact hrank _ _ huv
    | tail _ hstep ih => exact ih.trans (hrank _ _ hstep)
  have hacyc : d6Digraph.IsAcyclic := fun v hv ↦ lt_irrefl (rank v) (htrans v v hv)
  rw [Digraph.isAcyclicDegreeBounded_iff, Digraph.isDegreeBounded_iff_degree]
  refine ⟨hacyc, hacyc.isLoopless, fun v ↦ ?_⟩
  rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  fin_cases v <;> decide

private def d6Cycle4Embedding : cycleGraph 4 ↪g d6Digraph.cceGraph where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (congrArg (Fin.val (n := 11)) h)
  map_rel_iff' {i j} := by
    change d6Digraph.cceGraph.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ (cycleGraph 4).Adj i j
    rw [Digraph.cceGraph_adj]
    fin_cases i <;> fin_cases j <;> decide

/-- Non-vacuity witness: there exists a finite minimal forbidden `(2, 2)`-CCE digraph. -/
theorem exists_isMinimalForbiddenCCEDigraph :
    ∃ (k : ℕ) (F : Digraph (Fin k)), IsMinimalForbiddenCCEDigraph F := by
  have hnotInt : ¬ IsIntervalGraph d6Digraph.cceGraph := fun hInt ↦
    not_isIntervalGraph_cycleGraph le_rfl
      (PaperLib.Combinatorics.IntervalGraph.Embedding.isIntervalGraph d6Cycle4Embedding hInt)
  by_contra hnone
  exact hnotInt
    ((forbidden_subdigraph_characterization_cce d6Digraph_isAcyclicDegreeBounded).mpr
      fun k F hF _ ↦ hnone ⟨k, F, hF⟩)

end MinimalForbiddenSubdigraphs

end Papers.arxiv_2405_13363
