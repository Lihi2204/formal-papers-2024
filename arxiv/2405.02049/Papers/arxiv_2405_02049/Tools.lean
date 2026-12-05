/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Hylasová, Tomáš Kaiser, "Hypertree
   shrinking avoiding low degree vertices", arXiv:2405.02049v2,
   https://arxiv.org/abs/2405.02049v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.RainbowSpanningTree
public import PaperLib.Combinatorics.Hypergraph.Shrinking
public import PaperLib.Combinatorics.Matroid.DilworthTruncation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hypertrees, Matroids, Hall Orientations, and Suzuki's Criterion

Formalization of Sections 1–3 and the degree-division orientation lemma (`\label{pomocna_veta}`)
of Karolína Hylasová and Tomáš Kaiser, *Hypertree shrinking avoiding low degree vertices*
(`hypertrees.tex`).

## Main declarations

- `SimpleGraph.paper_toHypergraph_isSparseHypertree_iff_isTree`,
  `SimpleGraph.paper_toHypergraph_isSparseHypertree_iff_finite_and_isTree`: graph specialization of
  hypertrees.
- `Hypergraph.hypertreeMatroid`, `Hypergraph.hypertreeMatroid_ground`,
  `Hypergraph.hypertreeMatroid_indep_iff`, `Hypergraph.hypertreeMatroid_indep_iff_of_nonempty`,
  `Hypergraph.IsSpanningHypertree.isBase_hypertreeMatroid`,
  `Hypergraph.isBase_hypertreeMatroid_iff_isSpanningHypertree`: matroid on `E(H)` whose bases (when
  spanning hypertrees exist) are the hyperedge sets of spanning hypertrees of `H` (Lorea /
  Frank–Királyi–Kriesell).
- `Hypergraph.paper_isSparseHypertree_iff_exists_shrinksTo`,
  `Hypergraph.paper_isSparseHypertree_exists_two_coloring`: Lovász's shrinking characterization and
  `2`-colorability theorem for sparse hypertrees.
- `Hypergraph.Orientation.paper_hyperarc_contribution_and_handshaking`: per-hyperarc head/tail
  counts (`1` and `|e| - 1`) and finite in-degree/out-degree handshaking identities.
- `Hypergraph.hall_orientation_iff_indegree`, `Hypergraph.hall_orientation_le_indegree_int`,
  `Hypergraph.hall_orientation_le_indegree_finset_int`,
  `Hypergraph.hall_orientation_le_indegree_nat`: Hall-type orientation existence with lower bounds
  on vertex in-degrees (`\label{L_orientace}`, repaired with `H.HasNonemptyEdges`).
- `Graph.suzuki_rainbowSpanningTree_iff_finset`, `Graph.suzuki_rainbowSpanningTree_iff_int_finset`,
  `Graph.suzuki_rainbowSpanningTree_iff_set`, `Graph.suzuki_zero_colors_iff_connected`: Suzuki's
  rainbow spanning tree characterization (`\label{HST}`, repaired with `V(G).Nonempty`) and its
  `r = 0` connectedness observation.
- `Hypergraph.degree_div_orientation_maxRank`, `Hypergraph.degree_div_orientation_forall`:
  degree-division orientation lower bound (`\label{pomocna_veta}`, repaired with
  `H.HasNonemptyEdges`).

## Source correspondence

- `hypertrees.tex`:
  - Section 1 (`lines 94–102`): `SimpleGraph.paper_toHypergraph_isSparseHypertree_iff_isTree`,
    `SimpleGraph.paper_toHypergraph_isSparseHypertree_iff_finite_and_isTree`.
  - Section 1 (`lines 104–109`): `Hypergraph.hypertreeMatroid`,
    `Hypergraph.IsSpanningHypertree.isBase_hypertreeMatroid`,
    `Hypergraph.isBase_hypertreeMatroid_iff_isSpanningHypertree`.
  - Section 1 (`lines 110–120`): `Hypergraph.paper_isSparseHypertree_iff_exists_shrinksTo`,
    `Hypergraph.paper_isSparseHypertree_exists_two_coloring`.
  - Section 2 (`lines 187–189`):
    `Hypergraph.Orientation.paper_hyperarc_contribution_and_handshaking`.
  - Section 3 (`\label{L_orientace}`, `lines 211–225`):
    `Hypergraph.hall_orientation_iff_indegree`, `Hypergraph.hall_orientation_le_indegree_int`,
    `Hypergraph.hall_orientation_le_indegree_finset_int`,
    `Hypergraph.hall_orientation_le_indegree_nat`.
  - Section 3 (`\label{HST}`, `lines 270–285`):
    `Graph.suzuki_rainbowSpanningTree_iff_finset`,
    `Graph.suzuki_rainbowSpanningTree_iff_int_finset`,
    `Graph.suzuki_rainbowSpanningTree_iff_set`, `Graph.suzuki_zero_colors_iff_connected`.
  - Section 4 (`\label{pomocna_veta}`, `lines 292–299`):
    `Hypergraph.degree_div_orientation_maxRank`, `Hypergraph.degree_div_orientation_forall`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2405_02049

namespace SimpleGraph

open scoped _root_.Hypergraph

/-- A finite simple graph `G`, viewed as the `2`-uniform hypergraph `G.toHypergraph`, is a sparse
hypertree if and only if `G` is a tree. -/
theorem paper_toHypergraph_isSparseHypertree_iff_isTree {U : Type*} [Finite U]
    (G : _root_.SimpleGraph U) : G.toHypergraph.IsSparseHypertree ↔ G.IsTree :=
  G.toHypergraph_isSparseHypertree_iff_isTree

/-- Without assuming `[Finite U]`, `G.toHypergraph` is a sparse hypertree if and only if `U` is
finite and `G` is a tree. -/
theorem paper_toHypergraph_isSparseHypertree_iff_finite_and_isTree {U : Type*}
    (G : _root_.SimpleGraph U) : G.toHypergraph.IsSparseHypertree ↔ Finite U ∧ G.IsTree :=
  G.toHypergraph_isSparseHypertree_iff_finite_and_isTree

end SimpleGraph

namespace Hypergraph

open _root_.Hypergraph

section MatroidAndLovasz

variable {V : Type*}

private noncomputable def hypertreeMatroidRank {V : Type*} (A : Finset (Set V)) : ℤ :=
  ((Set.sUnion (A : Set (Set V))).ncard : ℤ) - 1

private lemma hypertreeMatroidRank_mono {V : Type*} [DecidableEq (Set V)] {H : Hypergraph V}
    (hV : V(H).Finite) :
    let E₀ : Finset (Set V) := (H.finite_edgeSet_of_finite_vertexSet hV).toFinset.erase ∅
    ∀ ⦃X Y : Finset (Set V)⦄, X ⊆ Y → Y ⊆ E₀ → X.Nonempty →
      hypertreeMatroidRank X ≤ hypertreeMatroidRank Y := by
  intro E₀ X Y hXY hYE _
  have hYU : Set.sUnion (Y : Set (Set V)) ⊆ V(H) := by
    intro v ⟨e, heY, hve⟩
    have heE₀ : e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset :=
      Finset.erase_subset _ _ (hYE heY)
    have heH : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp heE₀
    exact H.mem_vertexSet_of_mem_edgeSet heH hve
  have hle : (Set.sUnion (X : Set (Set V))).ncard ≤ (Set.sUnion (Y : Set (Set V))).ncard :=
    Set.ncard_le_ncard (Set.sUnion_subset_sUnion (Finset.coe_subset.mpr hXY)) (hV.subset hYU)
  dsimp only [hypertreeMatroidRank]
  omega

private lemma hypertreeMatroidRank_submodular {V : Type*} [DecidableEq (Set V)] {H : Hypergraph V}
    (hV : V(H).Finite) :
    let E₀ : Finset (Set V) := (H.finite_edgeSet_of_finite_vertexSet hV).toFinset.erase ∅
    Matroid.IsIntersectingSubmodularOn (hypertreeMatroidRank (V := V)) E₀ := by
  intro E₀ X hXE Y hYE _
  have hXU_fin : (Set.sUnion (X : Set (Set V))).Finite := hV.subset fun v ⟨e, heX, hve⟩ ↦
    H.mem_vertexSet_of_mem_edgeSet
      ((Set.Finite.mem_toFinset _).mp (Finset.erase_subset _ _ (hXE heX))) hve
  have hYU_fin : (Set.sUnion (Y : Set (Set V))).Finite := hV.subset fun v ⟨e, heY, hve⟩ ↦
    H.mem_vertexSet_of_mem_edgeSet
      ((Set.Finite.mem_toFinset _).mp (Finset.erase_subset _ _ (hYE heY))) hve
  have hU_eq :
      Set.sUnion ((X ∪ Y : Finset (Set V)) : Set (Set V)) =
        Set.sUnion (X : Set (Set V)) ∪ Set.sUnion (Y : Set (Set V)) := by
    rw [Finset.coe_union, Set.sUnion_union]
  have hI_sub :
      Set.sUnion ((X ∩ Y : Finset (Set V)) : Set (Set V)) ⊆
        Set.sUnion (X : Set (Set V)) ∩ Set.sUnion (Y : Set (Set V)) := by
    intro v ⟨e, heI, hve⟩
    rw [Finset.coe_inter, Set.mem_inter_iff] at heI
    exact ⟨⟨e, heI.1, hve⟩, ⟨e, heI.2, hve⟩⟩
  have hle_I :
      (Set.sUnion ((X ∩ Y : Finset (Set V)) : Set (Set V))).ncard ≤
        (Set.sUnion (X : Set (Set V)) ∩ Set.sUnion (Y : Set (Set V))).ncard :=
    Set.ncard_le_ncard hI_sub (hXU_fin.inter_of_left _)
  have hid := Set.ncard_inter_add_ncard_union
    (Set.sUnion (X : Set (Set V))) (Set.sUnion (Y : Set (Set V))) hXU_fin hYU_fin
  dsimp only [hypertreeMatroidRank]
  rw [hU_eq]
  omega

private lemma hypertreeMatroidRank_nonneg {V : Type*} [DecidableEq (Set V)] {H : Hypergraph V}
    (hV : V(H).Finite) :
    let E₀ : Finset (Set V) := (H.finite_edgeSet_of_finite_vertexSet hV).toFinset.erase ∅
    ∀ ⦃X : Finset (Set V)⦄, X ⊆ E₀ → X.Nonempty → 0 ≤ hypertreeMatroidRank X := by
  intro E₀ X hXE ⟨e, heX⟩
  have he_ne_empty : e ≠ ∅ := (Finset.mem_erase.mp (hXE heX)).1
  have heH : e ∈ E(H) :=
    (Set.Finite.mem_toFinset _).mp (Finset.erase_subset _ _ (hXE heX))
  obtain ⟨v, hve⟩ := Set.nonempty_iff_ne_empty.mpr he_ne_empty
  have hXU_fin : (Set.sUnion (X : Set (Set V))).Finite := hV.subset fun w ⟨f, hfX, hwf⟩ ↦
    H.mem_vertexSet_of_mem_edgeSet
      ((Set.Finite.mem_toFinset _).mp (Finset.erase_subset _ _ (hXE hfX))) hwf
  have hpos : 1 ≤ (Set.sUnion (X : Set (Set V))).ncard :=
    (Set.ncard_pos hXU_fin).mpr ⟨v, e, heX, hve⟩
  dsimp only [hypertreeMatroidRank]
  omega

private noncomputable def hypertreeMatroidAux {V : Type*} [DecidableEq (Set V)]
    (H : Hypergraph V) (hV : V(H).Finite) : Matroid (Set V) :=
  Matroid.restrict
    (Matroid.ofIntersectingSubmodular ((H.finite_edgeSet_of_finite_vertexSet hV).toFinset.erase ∅)
      (hypertreeMatroidRank (V := V))
      (hypertreeMatroidRank_mono hV)
      (hypertreeMatroidRank_submodular hV)
      (hypertreeMatroidRank_nonneg hV))
    E(H)

/-- **Hypertree matroid** (Lorea; Frank–Királyi–Kriesell) of a finite hypergraph `H`: the matroid on
ground set `E(H)` whose independent sets are subcollections `I ⊆ E(H)` of nonempty hyperedges such
that every nonempty vertex subset `X ⊆ V(H)` spans at most `X.ncard - 1` hyperedges in `I` (with
`∅ ∈ E(H)`, if present, acting as a matroid loop). -/
noncomputable def hypertreeMatroid (H : Hypergraph V) (hV : V(H).Finite) : Matroid (Set V) :=
  @hypertreeMatroidAux V (Classical.decEq (Set V)) H hV

/-- The ground set of `hypertreeMatroid H hV` equals `E(H)`. -/
@[simp]
theorem hypertreeMatroid_ground (H : Hypergraph V) (hV : V(H).Finite) :
    (hypertreeMatroid H hV).E = E(H) := by
  let instDec : DecidableEq (Set V) := Classical.decEq (Set V)
  change (@hypertreeMatroidAux V instDec H hV).E = E(H)
  rw [hypertreeMatroidAux, Matroid.restrict_ground_eq]

/-- Independence in `hypertreeMatroid H hV` characterizes sparse subcollections of nonempty
hyperedges: `I` is independent iff `I ⊆ E(H)`, every `e ∈ I` is nonempty, and every nonempty
`X ⊆ V(H)` satisfies `((H.spanningSub I).induce X).size + 1 ≤ X.ncard`. -/
theorem hypertreeMatroid_indep_iff {H : Hypergraph V} (hV : V(H).Finite) {I : Set (Set V)} :
    (hypertreeMatroid H hV).Indep I ↔
      I ⊆ E(H) ∧ (∀ e ∈ I, e.Nonempty) ∧
        ∀ X ⊆ V(H), X.Nonempty → ((H.spanningSub I).induce X).size + 1 ≤ X.ncard := by
  let instDec : DecidableEq (Set V) := Classical.decEq (Set V)
  change (@hypertreeMatroidAux V instDec H hV).Indep I ↔ _
  rw [hypertreeMatroidAux, Matroid.restrict_indep_iff, Matroid.ofIntersectingSubmodular_indep_iff,
    Finset.coe_erase, Set.Finite.coe_toFinset]
  have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  refine ⟨fun ⟨⟨hI_sub, hbound⟩, hIE⟩ ↦ ?_, fun ⟨hIE, hne, hsparse⟩ ↦ ?_⟩
  · have hI_fin : I.Finite := hE_fin.subset hIE
    refine ⟨hIE, fun e heI ↦ Set.nonempty_iff_ne_empty.mpr (hI_sub heI).2, fun X hXV hXne ↦ ?_⟩
    let A_set : Set (Set V) := E((H.spanningSub I).induce X)
    have hA_subI : A_set ⊆ I := fun e he ↦ by
      rw [mem_induce_edgeSet_iff, spanningSub_edgeSet] at he
      exact he.1.1
    by_cases hAne : A_set.Nonempty
    · have hA_fin : A_set.Finite := hI_fin.subset hA_subI
      let A : Finset (Set V) := hA_fin.toFinset
      have hAI : (A : Set (Set V)) ⊆ I := by simpa [A] using hA_subI
      have hA_ne : A.Nonempty := by simpa [A, Set.Finite.toFinset_nonempty hA_fin] using hAne
      have hbd := hbound hAI hA_ne
      dsimp only [hypertreeMatroidRank] at hbd
      have hU_sub : Set.sUnion (A : Set (Set V)) ⊆ X := fun v ⟨e, heA, hve⟩ ↦ by
        have he_mem : e ∈ E((H.spanningSub I).induce X) := by simpa [A, A_set] using heA
        exact (mem_induce_edgeSet_iff.mp he_mem).2 hve
      have hU_le : (Set.sUnion (A : Set (Set V))).ncard ≤ X.ncard :=
        Set.ncard_le_ncard hU_sub (hV.subset hXV)
      have hA_card : A.card = ((H.spanningSub I).induce X).size := by
        rw [size_def, ← Set.ncard_coe_finset A]
        simp [A, A_set]
      omega
    · have hA_empty : A_set = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
      have hsz0 : ((H.spanningSub I).induce X).size = 0 := by
        rw [size_def]
        change A_set.ncard = 0
        rw [hA_empty, Set.ncard_empty]
      have hX_pos : 1 ≤ X.ncard := (Set.ncard_pos (hV.subset hXV)).mpr hXne
      omega
  · refine ⟨⟨fun e heI ↦ ⟨hIE heI, (hne e heI).ne_empty⟩, fun A hAI hAne ↦ ?_⟩, hIE⟩
    obtain ⟨e₀, he₀A⟩ := hAne
    obtain ⟨v₀, hv₀⟩ := hne e₀ (hAI he₀A)
    let X : Set V := Set.sUnion (A : Set (Set V))
    have hXV : X ⊆ V(H) := fun v ⟨e, heA, hve⟩ ↦
      H.mem_vertexSet_of_mem_edgeSet (hIE (hAI heA)) hve
    have hsp := hsparse X hXV ⟨v₀, e₀, he₀A, hv₀⟩
    have hA_sub : (A : Set (Set V)) ⊆ E((H.spanningSub I).induce X) := fun e heA ↦ by
      rw [mem_induce_edgeSet_iff, spanningSub_edgeSet]
      exact ⟨⟨hAI heA, hIE (hAI heA)⟩, fun v hve ↦ ⟨e, heA, hve⟩⟩
    have hInd_fin : E((H.spanningSub I).induce X).Finite :=
      hE_fin.subset fun _ he ↦ (mem_induce_edgeSet_iff.mp he).1.2
    have hcard_le : A.card ≤ ((H.spanningSub I).induce X).size := by
      rw [size_def, ← Set.ncard_coe_finset A]
      exact Set.ncard_le_ncard hA_sub hInd_fin
    dsimp only [X, hypertreeMatroidRank] at *
    omega

/-- When `V(H)` is nonempty, `I` is independent in `hypertreeMatroid H hV` iff `I ⊆ E(H)` and
every nonempty `X ⊆ V(H)` satisfies `((H.spanningSub I).induce X).size + 1 ≤ X.ncard`. -/
theorem hypertreeMatroid_indep_iff_of_nonempty {H : Hypergraph V} (hV : V(H).Finite)
    (hVne : V(H).Nonempty) {I : Set (Set V)} :
    (hypertreeMatroid H hV).Indep I ↔
      I ⊆ E(H) ∧ ∀ X ⊆ V(H), X.Nonempty → ((H.spanningSub I).induce X).size + 1 ≤ X.ncard := by
  rw [hypertreeMatroid_indep_iff]
  refine ⟨fun ⟨hIE, _, hsp⟩ ↦ ⟨hIE, hsp⟩, fun ⟨hIE, hsp⟩ ↦ ⟨hIE, fun e heI ↦ ?_, hsp⟩⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨v, hv⟩ := hVne
  have hle := hsp {v} (Set.singleton_subset_iff.mpr hv) (Set.singleton_nonempty v)
  have he_mem : (∅ : Set V) ∈ E((H.spanningSub I).induce {v}) := by
    rw [mem_induce_edgeSet_iff, spanningSub_edgeSet]
    exact ⟨⟨heI, hIE heI⟩, Set.empty_subset _⟩
  have hfin : E((H.spanningSub I).induce {v}).Finite :=
    (H.finite_edgeSet_of_finite_vertexSet hV).subset fun _ he ↦ (mem_induce_edgeSet_iff.mp he).1.2
  have hpos : 1 ≤ ((H.spanningSub I).induce {v}).size := by
    rw [size_def]
    exact (Set.ncard_pos hfin).mpr ⟨∅, he_mem⟩
  rw [Set.ncard_singleton] at hle
  omega

private lemma ncard_le_order_sub_one_of_indep_hypertreeMatroid {H : Hypergraph V}
    (hV : V(H).Finite) {I : Set (Set V)}
    (hI : (hypertreeMatroid H hV).Indep I) : I.ncard ≤ H.order - 1 := by
  by_cases hIne : I.Nonempty
  · obtain ⟨hIE, hne, hsp⟩ := (hypertreeMatroid_indep_iff hV).mp hI
    have hVne : V(H).Nonempty := by
      obtain ⟨e, heI⟩ := hIne
      obtain ⟨v, hve⟩ := hne e heI
      exact ⟨v, H.mem_vertexSet_of_mem_edgeSet (hIE heI) hve⟩
    have htop := hsp V(H) Set.Subset.rfl hVne
    have hInd_eq : (H.spanningSub I).induce V(H) = H.spanningSub I := by
      refine Hypergraph.ext (by simp) ?_
      rw [induce_edgeSet, spanningSub_edgeSet]
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨he, _⟩ ↦ he, fun ⟨heI, heE⟩ ↦
        ⟨⟨heI, heE⟩, H.subset_vertexSet_of_mem_edgeSet heE⟩⟩
    have hsz_eq : ((H.spanningSub I).induce V(H)).size = I.ncard := by
      rw [hInd_eq, size_def, spanningSub_eq_of_subset hIE]
    rw [hsz_eq, ← order_def] at htop
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hIne, Set.ncard_empty]
    exact Nat.zero_le _

/-- Every spanning hypertree `H'` of `H` gives a base `E(H')` of `hypertreeMatroid H hV`. -/
theorem IsSpanningHypertree.isBase_hypertreeMatroid {H H' : Hypergraph V} (hV : V(H).Finite)
    (hsp : H'.IsSpanningHypertree H) :
    (hypertreeMatroid H hV).IsBase E(H') := by
  rw [isSpanningHypertree_def, isSubhypergraph_iff] at hsp
  obtain ⟨⟨hVsub, hEsub⟩, hVeq, htree⟩ := hsp
  have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hEq_span : H.spanningSub E(H') = H' :=
    Hypergraph.ext hVeq.symm (spanningSub_eq_of_subset hEsub)
  have hInd : (hypertreeMatroid H hV).Indep E(H') := by
    rw [hypertreeMatroid_indep_iff]
    refine ⟨hEsub, htree.hasNonemptyEdges, fun X hXV hXne ↦ ?_⟩
    rw [hEq_span]
    exact htree.induce_size_add_one_le (hVeq ▸ hXV) hXne
  rw [Matroid.isBase_iff_maximal_indep, maximal_iff]
  refine ⟨hInd, fun J hJ hEJ ↦ ?_⟩
  have hJle := ncard_le_order_sub_one_of_indep_hypertreeMatroid hV hJ
  have hsz : E(H').ncard = H.order - 1 := by
    have hord := htree.size_add_one_eq_order
    rw [size_def, order_def, hVeq, ← order_def] at hord
    omega
  have hJfin : J.Finite := hE_fin.subset ((hypertreeMatroid_indep_iff hV).mp hJ).1
  exact Set.eq_of_subset_of_ncard_le hEJ (by omega) hJfin

/-- Whenever `H` admits at least one spanning hypertree, the bases of `hypertreeMatroid H hV`
are precisely the hyperedge subsets `B ⊆ E(H)` forming spanning hypertrees of `H`. -/
theorem isBase_hypertreeMatroid_iff_isSpanningHypertree {H : Hypergraph V} (hV : V(H).Finite)
    (hex : ∃ H₀ : Hypergraph V, H₀.IsSpanningHypertree H)
    {B : Set (Set V)} :
    (hypertreeMatroid H hV).IsBase B ↔ B ⊆ E(H) ∧ (H.spanningSub B).IsSpanningHypertree H := by
  constructor
  · intro hB
    obtain ⟨H₀, hH₀⟩ := hex
    have hB₀ := IsSpanningHypertree.isBase_hypertreeMatroid hV hH₀
    obtain ⟨hBE, -, hsp_B⟩ := (hypertreeMatroid_indep_iff hV).mp hB.indep
    have hH₀_sp : H₀.IsSubhypergraph H ∧ V(H₀) = V(H) ∧ H₀.IsSparseHypertree :=
      (isSpanningHypertree_def H₀ H).mp hH₀
    have hord_pos : 1 ≤ H.order := by
      have h := hH₀_sp.2.2.order_pos
      rwa [order_def, hH₀_sp.2.1, ← order_def] at h
    have hB₀_card : E(H₀).ncard = H.order - 1 := by
      have h := hH₀_sp.2.2.size_add_one_eq_order
      rw [size_def, order_def, hH₀_sp.2.1, ← order_def] at h
      omega
    have hB_card : B.ncard = H.order - 1 :=
      (hB.ncard_eq_rank.trans hB₀.ncard_eq_rank.symm).trans hB₀_card
    have hsz_eq : (H.spanningSub B).size + 1 = (H.spanningSub B).order := by
      rw [order_def, spanningSub_vertexSet, ← order_def, size_def, spanningSub_eq_of_subset hBE]
      omega
    refine ⟨hBE, (isSpanningHypertree_def _ _).mpr
      ⟨H.isSubhypergraph_spanningSub B, rfl, (isSparseHypertree_iff).mpr ⟨?_, hsz_eq⟩⟩⟩
    intro X hXV hXne
    exact hsp_B X (by simpa using hXV) hXne
  · rintro ⟨hBE, hsp⟩
    have hbase := IsSpanningHypertree.isBase_hypertreeMatroid hV hsp
    rwa [spanningSub_edgeSet, Set.inter_eq_left.mpr hBE] at hbase

/-- **Lovász's shrinking characterization**: when `V(H)` is finite, `H` is a sparse hypertree if
and only if `H` shrinks to a tree `T : Graph V (Sym2 V)`. -/
theorem paper_isSparseHypertree_iff_exists_shrinksTo {H : Hypergraph V} (hV : V(H).Finite) :
    H.IsSparseHypertree ↔ ∃ T : Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T :=
  isSparseHypertree_iff_exists_shrinksTo_sym2 hV

/-- **Lovász's `2`-colorability theorem**: every sparse hypertree admits a proper `Bool`-valued
vertex coloring. -/
theorem paper_isSparseHypertree_exists_two_coloring {H : Hypergraph V} (hH : H.IsSparseHypertree) :
    ∃ c : V → Bool, H.IsProperColoring c :=
  hH.exists_isProperColoring_bool

end MatroidAndLovasz

namespace Orientation

open _root_.Hypergraph.Orientation

/-- **Hyperarc contribution and handshaking identities**: in any orientation `o` of a hypergraph
`H` with finite vertex set `V(H)`, every hyperarc `e ∈ E(H)` contributes `1` to vertex in-degrees
(its head) and `e.ncard - 1` to vertex out-degrees (its tails), the total in-degree equals `H.size`,
and the total out-degree equals `∑ e ∈ E(H), (e.ncard - 1)`. -/
theorem paper_hyperarc_contribution_and_handshaking {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (o : H.Orientation) :
    (∀ e : E(H),
      {v ∈ V(H) | o.head e = v}.ncard = 1 ∧
        {v ∈ V(H) | v ∈ (e : Set V) ∧ o.head e ≠ v}.ncard = (e : Set V).ncard - 1) ∧
    ∑ v ∈ hV.toFinset, o.indegree v = H.size ∧
    ∑ v ∈ hV.toFinset, o.outdegree v =
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, (e.ncard - 1) := by
  refine ⟨fun e ↦ ?_, o.sum_indegree_eq_size hV, o.sum_outdegree_eq_sum_ncard_sub_one hV⟩
  have hhead_eq : {v ∈ V(H) | o.head e = v} = {o.head e} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, by rintro rfl; exact ⟨o.head_mem_vertexSet e, rfl⟩⟩
  have htail_eq : {v ∈ V(H) | v ∈ (e : Set V) ∧ o.head e ≠ v} = (e : Set V) \ {o.head e} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hve, hne⟩ ↦ ⟨hve, Ne.symm hne⟩,
      fun ⟨hve, hne⟩ ↦ ⟨H.mem_vertexSet_of_mem_edgeSet e.2 hve, hve, Ne.symm hne⟩⟩
  have he_fin : (e : Set V).Finite := H.finite_of_mem_edgeSet hV e.2
  refine ⟨by rw [hhead_eq, Set.ncard_singleton], ?_⟩
  rw [htail_eq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (o.head_mem e))
    (Set.finite_singleton _), Set.ncard_singleton]

end Orientation

section HallAndDegreeDivision

variable {V : Type*}

/-- **Necessary and sufficient Hall-type orientation theorem** (integer-valued lower bounds):
let `V(H)` be finite, `H.HasNonemptyEdges`, and `f : V → ℤ` with `0 ≤ f v` on `V(H)`. Then `H`
admits an orientation `o` with `f v ≤ o.indegree v` for all `v ∈ V(H)` if and only if
`∑ᶠ v ∈ F, f v ≤ H.incEdgeCount F` for all `F ⊆ V(H)`. -/
theorem hall_orientation_iff_indegree {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (f : V → ℤ) (hf0 : ∀ v ∈ V(H), 0 ≤ f v) :
    (∃ o : H.Orientation, ∀ v ∈ V(H), f v ≤ (o.indegree v : ℤ)) ↔
      ∀ F ⊆ V(H), (∑ᶠ v ∈ F, f v) ≤ (H.incEdgeCount F : ℤ) := by
  classical
  constructor
  · rintro ⟨o, ho⟩ F hFV
    have hF_fin : F.Finite := hV.subset hFV
    rw [finsum_mem_eq_finite_toFinset_sum f hF_fin]
    have hle_ind : ∑ v ∈ hF_fin.toFinset, f v ≤ ∑ v ∈ hF_fin.toFinset, (o.indegree v : ℤ) :=
      Finset.sum_le_sum fun v hv ↦ ho v (hFV (hF_fin.mem_toFinset.mp hv))
    have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
    have hE_sub : (Set.univ : Set E(H)).Finite := Set.finite_univ_iff.mpr hE_fin.to_subtype
    let E_sub : Finset E(H) := hE_sub.toFinset
    have hind : ∀ v ∈ hF_fin.toFinset, o.indegree v = #(E_sub.filter fun e ↦ o.head e = v) := by
      intro v _
      rw [Orientation.indegree_def,
        Set.ncard_eq_toFinset_card _ (hE_sub.subset (Set.subset_univ _))]
      congr 1
      ext e
      simp [E_sub]
    have hsum_nat : ∑ v ∈ hF_fin.toFinset, o.indegree v ≤ H.incEdgeCount F := by
      rw [Finset.sum_congr rfl hind]
      have hpart :
          ∑ v ∈ hF_fin.toFinset, #(E_sub.filter fun e ↦ o.head e = v) =
            #(E_sub.filter fun e ↦ o.head e ∈ hF_fin.toFinset) := by
        calc
          ∑ v ∈ hF_fin.toFinset, #(E_sub.filter fun e ↦ o.head e = v)
              = ∑ v ∈ hF_fin.toFinset, ∑ e ∈ E_sub with o.head e = v, 1 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.card_eq_sum_ones]
          _ = ∑ e ∈ E_sub with o.head e ∈ hF_fin.toFinset, 1 := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (s := E_sub.filter (fun e ↦ o.head e ∈ hF_fin.toFinset))
              (fun _ he ↦ (Finset.mem_filter.mp he).2) (fun _ ↦ 1)]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨he, h⟩ ↦ ⟨⟨he, h ▸ hv⟩, h⟩, fun ⟨⟨he, _⟩, h⟩ ↦ ⟨he, h⟩⟩
          _ = #(E_sub.filter fun e ↦ o.head e ∈ hF_fin.toFinset) := by
            rw [Finset.card_eq_sum_ones]
      rw [hpart, incEdgeCount_def, Set.ncard_eq_toFinset_card _ (H.finite_incEdgesSet hV F)]
      let imgMap : E(H) → Set V := Subtype.val
      refine Finset.card_le_card_of_injOn imgMap (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      have hheadF : o.head e ∈ F := hF_fin.mem_toFinset.mp (Finset.mem_filter.mp he).2
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_incEdgesSet_iff]
      exact ⟨e.2, o.head e, o.head_mem e, hheadF⟩
    have hsum_int :
        ∑ v ∈ hF_fin.toFinset, (o.indegree v : ℤ) ≤ (H.incEdgeCount F : ℤ) := by
      exact_mod_cast hsum_nat
    exact hle_ind.trans hsum_int
  · intro hf
    let g : V → ℕ := fun v ↦ if v ∈ V(H) then (f v).toNat else 0
    have hg_eq : ∀ v ∈ V(H), (g v : ℤ) = f v := fun v hv ↦ by
      simp [g, hv, Int.toNat_of_nonneg (hf0 v hv)]
    obtain ⟨o, ho⟩ := H.exists_orientation_le_indegree hV hne g fun F hFV ↦ by
      have hsum_eq : (∑ v ∈ F, (g v : ℤ)) = ∑ᶠ v ∈ (F : Set V), f v := by
        rw [finsum_mem_eq_finite_toFinset_sum f F.finite_toSet]
        have hF_eq : F.finite_toSet.toFinset = F := by ext v; simp
        rw [hF_eq]
        exact Finset.sum_congr rfl fun v hv ↦ hg_eq v (hFV hv)
      have hbd := hf (F : Set V) hFV
      rw [← hsum_eq] at hbd
      exact_mod_cast hbd
    refine ⟨o, fun v hv ↦ ?_⟩
    rw [← hg_eq v hv]
    exact_mod_cast ho v hv

/-- **Hall-type orientation lemma** (`\label{L_orientace}`, `Set` form): if `V(H)` is finite,
`H.HasNonemptyEdges`, `f : V → ℤ` is nonnegative on `V(H)`, and `∑ᶠ v ∈ F, f v ≤ H.incEdgeCount F`
for every `F ⊆ V(H)`, then `H` admits an orientation `o` with `f v ≤ o.indegree v` for every
`v ∈ V(H)`. -/
theorem hall_orientation_le_indegree_int {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (f : V → ℤ) (hf0 : ∀ v ∈ V(H), 0 ≤ f v)
    (hf : ∀ F ⊆ V(H), (∑ᶠ v ∈ F, f v) ≤ (H.incEdgeCount F : ℤ)) :
    ∃ o : H.Orientation, ∀ v ∈ V(H), f v ≤ (o.indegree v : ℤ) :=
  (hall_orientation_iff_indegree hV hne f hf0).mpr hf

/-- **Hall-type orientation lemma** (`\label{L_orientace}`, `Finset` form). -/
theorem hall_orientation_le_indegree_finset_int {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (f : V → ℤ) (hf0 : ∀ v ∈ V(H), 0 ≤ f v)
    (hf : ∀ F : Finset V, (F : Set V) ⊆ V(H) → ∑ v ∈ F, f v ≤ (H.incEdgeCount (F : Set V) : ℤ)) :
    ∃ o : H.Orientation, ∀ v ∈ V(H), f v ≤ (o.indegree v : ℤ) := by
  refine hall_orientation_le_indegree_int hV hne f hf0 fun F hFV ↦ ?_
  have hF_fin : F.Finite := hV.subset hFV
  rw [finsum_mem_eq_finite_toFinset_sum f hF_fin]
  have hbd := hf hF_fin.toFinset (by simpa using hFV)
  simpa using hbd

/-- **Hall-type orientation lemma** (`\label{L_orientace}`, `ℕ` form). -/
theorem hall_orientation_le_indegree_nat {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (f : V → ℕ)
    (hf : ∀ F ⊆ V(H), (∑ᶠ v ∈ F, f v) ≤ H.incEdgeCount F) :
    ∃ o : H.Orientation, ∀ v ∈ V(H), f v ≤ o.indegree v :=
  H.exists_orientation_le_indegree_set hV hne f hf

/-- **Degree-division orientation lemma** (`\label{pomocna_veta}`, `∀ e ∈ E(H), e.ncard ≤ k` form):
for a finite hypergraph `H` with nonempty hyperedges and every hyperedge of cardinality at most
`k`, there exists an orientation `o : H.Orientation` such that
`H.degree v / k ≤ o.indegree v` and `⌊(H.degree v : ℝ) / k⌋ ≤ o.indegree v` for all
`v ∈ V(H)`. Note that when `E(H).Nonempty`, `H.HasNonemptyEdges` forces `1 ≤ k`; when `k = 0`,
necessarily `E(H) = ∅` and every `H.degree v = 0`. -/
theorem degree_div_orientation_forall {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {k : ℕ} (hrank : ∀ e ∈ E(H), e.ncard ≤ k) :
    ∃ o : H.Orientation, ∀ v ∈ V(H),
      H.degree v / k ≤ o.indegree v ∧
        Int.floor ((H.degree v : ℝ) / (k : ℝ)) ≤ (o.indegree v : ℤ) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hE0 : E(H) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have hpos : 1 ≤ e.ncard := (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mpr (hne e he)
      have hle : e.ncard ≤ 0 := hrank e he
      omega
    refine ⟨Orientation.ofEmpty hE0, fun v _ ↦ ?_⟩
    have hinc0 : H.incEdges v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have heE := he.1
      rw [hE0] at heE
      exact heE
    have hdeg0 : H.degree v = 0 := by rw [degree_def, hinc0, Set.ncard_empty]
    simp [hdeg0]
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨o, ho⟩ := H.exists_orientation_div_le_indegree hV hne hk hrank
    refine ⟨o, fun v hv ↦ ?_⟩
    have hnat : H.degree v / k ≤ o.indegree v := ho v hv
    refine ⟨hnat, ?_⟩
    have hfl : Int.floor ((H.degree v : ℝ) / (k : ℝ)) = ((H.degree v / k : ℕ) : ℤ) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hkpos]
        exact_mod_cast Nat.div_mul_le_self (H.degree v) k
      · rw [div_lt_iff₀ hkpos]
        have hlt := Nat.lt_div_mul_add (a := H.degree v) hk
        have hlt' : H.degree v < (H.degree v / k + 1) * k := by linarith
        exact_mod_cast hlt'
    rw [hfl]
    exact_mod_cast hnat

/-- **Degree-division orientation lemma** (`\label{pomocna_veta}`, `H.maxRank ≤ k` form). -/
theorem degree_div_orientation_maxRank {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {k : ℕ} (hrank : H.maxRank ≤ k) :
    ∃ o : H.Orientation, ∀ v ∈ V(H),
      H.degree v / k ≤ o.indegree v ∧
        Int.floor ((H.degree v : ℝ) / (k : ℝ)) ≤ (o.indegree v : ℤ) :=
  degree_div_orientation_forall hV hne ((H.maxRank_le_iff_forall_ncard_le hV).mp hrank)

end HallAndDegreeDivision

end Hypergraph

namespace Graph

open _root_.Graph

section SuzukiCriterion

variable {α β ι : Type*} {G : Graph α β}

/-- **Suzuki's Rainbow Spanning Tree Theorem** (`\label{HST}`, `Finset` form with exact
`0 ≤ r ≤ n - 2` bound): a finite nonempty edge-colored multigraph `(G, c)` admits a rainbow
spanning tree if and only if for every `r ≤ V(G).ncard - 2` and every `r`-element finite color
subset `K`, deleting all edges of color in `K` leaves at most `r + 1` components. -/
theorem suzuki_rainbowSpanningTree_iff_finset [Finite V(G)] [Finite E(G)] (hV : V(G).Nonempty)
    (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ r : ℕ, r ≤ V(G).ncard - 2 → ∀ K : Finset ι, K.card = r →
        (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ r + 1 := by
  rw [G.exists_isRainbowSpanningTree_iff_deleteEdges_finset_card_add_two_le hV c]
  constructor
  · intro h r hr K hKr
    by_cases hn2 : 2 ≤ V(G).ncard
    · exact hKr ▸ h K (by omega)
    · have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hV
      have hn1 : V(G).ncard = 1 := by omega
      have hr0 : r = 0 := by omega
      subst hr0
      have hK0 : K = ∅ := Finset.card_eq_zero.mp hKr
      subst hK0
      have hdel_le : (G.deleteEdges (c ⁻¹' (∅ : Set ι))).componentCount ≤ V(G).ncard := by
        have _ : Finite V(G.deleteEdges (c ⁻¹' (∅ : Set ι))) := by
          rw [vertexSet_deleteEdges]; infer_instance
        simpa [vertexSet_deleteEdges] using
          (G.deleteEdges (c ⁻¹' (∅ : Set ι))).componentCount_le_ncard_vertexSet
      rw [Finset.coe_empty]
      omega
  · intro h K hKle
    exact h K.card (by omega) K rfl

/-- **Suzuki's Rainbow Spanning Tree Theorem** (`\label{HST}`, signed `ℤ`-bound `(r : ℤ) ≤ n - 2`
form). -/
theorem suzuki_rainbowSpanningTree_iff_int_finset [Finite V(G)] [Finite E(G)] (hV : V(G).Nonempty)
    (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ r : ℕ, (r : ℤ) ≤ (V(G).ncard : ℤ) - 2 → ∀ K : Finset ι, K.card = r →
        (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ r + 1 := by
  rw [suzuki_rainbowSpanningTree_iff_finset hV c]
  constructor
  · intro h r hr K hKr
    exact h r (by omega) K hKr
  · intro h r hr K hKr
    by_cases hn2 : 2 ≤ V(G).ncard
    · exact h r (by omega) K hKr
    · have _ : Finite V(G.deleteEdges (c ⁻¹' (K : Set ι))) := by
        rw [vertexSet_deleteEdges]; infer_instance
      have hdel_le : (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ V(G).ncard := by
        simpa [vertexSet_deleteEdges] using
          (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount_le_ncard_vertexSet
      have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hV
      omega

/-- **Suzuki's Rainbow Spanning Tree Theorem** (`\label{HST}`, `Set` color-subset form). -/
theorem suzuki_rainbowSpanningTree_iff_set [Finite V(G)] [Finite E(G)] (hV : V(G).Nonempty)
    (c : β → ι) :
    (∃ T : Graph α β, T.IsRainbowSpanningTree G c) ↔
      ∀ r : ℕ, r ≤ V(G).ncard - 2 → ∀ K ⊆ c '' E(G), K.ncard = r →
        (G.deleteEdges (c ⁻¹' K)).componentCount ≤ r + 1 := by
  rw [G.exists_isRainbowSpanningTree_iff_deleteEdges_color hV c]
  constructor
  · intro h r _ K hK hKr
    exact hKr ▸ h K hK
  · intro h K hK
    by_cases hle : K.ncard ≤ V(G).ncard - 2
    · exact h K.ncard hle K hK rfl
    · have _ : Finite V(G.deleteEdges (c ⁻¹' K)) := by
        rw [vertexSet_deleteEdges]; infer_instance
      have hdel_le : (G.deleteEdges (c ⁻¹' K)).componentCount ≤ V(G).ncard := by
        simpa [vertexSet_deleteEdges] using
          (G.deleteEdges (c ⁻¹' K)).componentCount_le_ncard_vertexSet
      omega

/-- **Zero-color case of Suzuki's condition** (`r = 0`): for a finite nonempty multigraph `G`,
removing zero colors leaves at most `1` component if and only if `G` is connected. -/
theorem suzuki_zero_colors_iff_connected [Finite V(G)] (hV : V(G).Nonempty) (c : β → ι) :
    (G.deleteEdges (c ⁻¹' (∅ : Set ι))).componentCount ≤ 1 ↔ G.Connected := by
  have hdel : G.deleteEdges (c ⁻¹' (∅ : Set ι)) = G := by
    rw [Set.preimage_empty]
    exact G.deleteEdges_empty
  rw [hdel, ← Graph.componentCount_eq_one_iff]
  have hne0 : G.componentCount ≠ 0 :=
    Graph.componentCount_eq_zero_iff.not.mpr hV.ne_empty
  omega

end SuzukiCriterion

end Graph

end Papers.arxiv_2405_02049
