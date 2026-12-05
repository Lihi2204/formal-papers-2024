module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurício Collares, Sahar Diskin, Joshua
   Erde, Michael Krivelevich, "Long Cycles in Percolated Expanders", arXiv:2407.11495,
   https://arxiv.org/abs/2407.11495, DOI: https://doi.org/10.37236/13219. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11495.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.ShiftedZarankiewicz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz

/-!
# K_{s,t}-Free Subgraph and Vertex-Expansion Lemmas

This module establishes the extremal graph theory and vertex-expansion lemmas for dense
$K_{s,t}$-free graphs used to deduce the Introduction Corollary of
*Long Cycles in Percolated Expanders* (`arXiv:2407.11495`) from the main theorem on long cycles in
percolated $(k, d)$-expanders, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_11495.card_edgeFinset_le_of_free_completeBipartiteGraph`:
  Kővári–Sós–Turán upper bound $|E(G)| \le t |V|^{2 - 1/s}$ for $K_{s,t}$-free graphs
  ($2 \le s \le t$).
- `Papers.arxiv_2407_11495.exists_induced_subgraph_minDegree_ge`:
  every nonempty graph with $|E(G)| \ge D |V|$ ($D > 0$) contains a nonempty induced subgraph of
  minimum degree at least $D$.
- `Papers.arxiv_2407_11495.card_minDegree_subgraph_ge`:
  a nonempty induced subgraph of a $K_{s,t}$-free graph with minimum degree at least
  $\alpha n^{1 - 1/s}$ has order at least $(\alpha / (2 t))^2 n$.
- `Papers.arxiv_2407_11495.edgeCountBetween_le_of_free_completeBipartiteGraph`:
  bipartite Zarankiewicz edge bound between disjoint vertex sets in a $K_{s,t}$-free graph.
- `Papers.arxiv_2407_11495.card_externalNeighborFinset_ge_of_edgeCountBetween`:
  vertex-expansion lower bound $|N_H(X)| \ge ((\gamma / 2)^2 / t) N$ from a lower bound on
  $e_H(X, N_H(X))$ in a $K_{s,t}$-free graph.
- `Papers.arxiv_2407_11495.kstFree_minDegree_subgraph_expander`:
  existence of a linear-order induced $(k, d)$-expander subgraph in every sufficiently large
  $K_{s,t}$-free graph with at least $\alpha n^{2 - 1/s}$ edges, with expansion and order constants
  depending only on $(\alpha, t)$.

## Source correspondence

Corresponds to `Long_cyles_in_expanders.tex` (`arXiv:2407.11495`),
Introduction, discussion preceding the Corollary (lines 103–114).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11495

open SimpleGraph
open scoped Finset

section PrivateHelpers

/-- If `G` is `H`-free and `f : G₀ →g G` is an injective graph homomorphism, then `G₀` is
`H`-free. -/
private theorem free_of_injective_hom {V₀ V W : Type*} {H : SimpleGraph W}
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} (hfree : H.Free G)
    (f : G₀ →g G) (hf : Function.Injective f) : H.Free G₀ := by
  intro ⟨c⟩
  exact hfree ⟨⟨f.comp c.toHom, hf.comp c.injective⟩⟩

/-- Induced subgraphs inherit `H`-freeness. -/
private theorem free_induce {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (hfree : H.Free G) (S : Set V) : H.Free (G.induce S) :=
  free_of_injective_hom hfree (SimpleGraph.Embedding.induce S).toHom Subtype.val_injective

/-- Deleting a vertex `v` from an induced subgraph removes at most `deg_{G[U]}(v)` edges. -/
private theorem card_edgeFinset_induce_le_erase_add_degree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : U) :
    (G.induce (U : Set V)).edgeFinset.card ≤
      (G.induce ((U.erase v.1 : Finset V) : Set V)).edgeFinset.card +
        (G.induce (U : Set V)).degree v := by
  let U' : Finset V := U.erase v.1
  let ι : ↥(U' : Set V) → ↥(U : Set V) := fun u ↦ ⟨u.1, Finset.mem_of_mem_erase u.2⟩
  have hsub : (G.induce (U : Set V)).edgeFinset ⊆
      ((G.induce (U' : Set V)).edgeFinset.image (Sym2.map ι)) ∪
        (G.induce (U : Set V)).incidenceFinset v := by
    intro e he
    by_cases hv : v ∈ e
    · exact Finset.mem_union_right _
        (SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp he, hv⟩)
    · apply Finset.mem_union_left
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a.1 ∈ U' := Finset.mem_erase.mpr
          ⟨fun hEq ↦ hv (by rw [show a = v from Subtype.ext hEq]; exact Sym2.mem_mk_left _ _), a.2⟩
        have hb : b.1 ∈ U' := Finset.mem_erase.mpr
          ⟨fun hEq ↦ hv (by rw [show b = v from Subtype.ext hEq]; exact Sym2.mem_mk_right _ _), b.2⟩
        refine Finset.mem_image.mpr ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact he
  calc
    (G.induce (U : Set V)).edgeFinset.card
        ≤ (((G.induce (U' : Set V)).edgeFinset.image (Sym2.map ι)) ∪
            (G.induce (U : Set V)).incidenceFinset v).card := Finset.card_le_card hsub
    _ ≤ ((G.induce (U' : Set V)).edgeFinset.image (Sym2.map ι)).card +
          ((G.induce (U : Set V)).incidenceFinset v).card := Finset.card_union_le _ _
    _ ≤ (G.induce (U' : Set V)).edgeFinset.card + (G.induce (U : Set V)).degree v := by
      rw [SimpleGraph.card_incidenceFinset_eq_degree]
      exact Nat.add_le_add_right Finset.card_image_le _

/-- The cardinality of the subtype of a finset coerced to a set equals the finset cardinality. -/
private theorem card_coe_set {α : Type*} (s : Finset α) [Fintype ↥(s : Set α)] :
    Fintype.card ↥(s : Set α) = s.card := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe), Fintype.card_coe]

/-- The sum of degrees of vertices in `X` is bounded by twice the number of internal edges in `X`
plus the number of edges between `X` and `H.externalNeighborFinset X`. -/
private theorem sum_degree_le_two_mul_induce_add_edgeCountBetween {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) :
    ∑ v ∈ X, H.degree v ≤
      2 * (H.induce (X : Set V)).edgeFinset.card +
        H.edgeCountBetween X (H.externalNeighborFinset X) := by
  classical
  set Y : Finset V := H.externalNeighborFinset X
  have hdeg_split : ∀ v ∈ X,
      H.degree v ≤ (H.neighborFinset v ∩ X).card + (H.neighborFinset v ∩ Y).card := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : H.neighborFinset v ⊆ (H.neighborFinset v ∩ X) ∪ (H.neighborFinset v ∩ Y) := by
      intro w hw
      by_cases hwX : w ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwX⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_inter.mpr ⟨hw, ?_⟩
        rw [SimpleGraph.mem_externalNeighborFinset_iff]
        exact ⟨hwX, v, hv, (SimpleGraph.mem_neighborFinset H v w).mp hw⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hint_eq : ∑ v ∈ X, (H.neighborFinset v ∩ X).card =
      2 * (H.induce (X : Set V)).edgeFinset.card := by
    rw [← (H.induce (X : Set V)).sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_attach (s := X) (f := fun v ↦ (H.neighborFinset v ∩ X).card)]
    refine Finset.sum_bij (fun v _ ↦ v) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ h) (fun v _ ↦ ⟨v, Finset.mem_attach _ _, rfl⟩) ?_
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ ↦ (w : V)) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H v.1 w.1).mpr hw, w.2⟩
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwN, hwX⟩
      refine ⟨⟨w, hwX⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact (SimpleGraph.mem_neighborFinset H v.1 w).mp hwN
  have hext_eq : ∑ v ∈ X, (H.neighborFinset v ∩ Y).card = H.edgeCountBetween X Y := by
    rw [edgeCountBetween_eq_card_interedges]
    have hbi : H.interedges X Y =
        X.biUnion fun v ↦ (H.neighborFinset v ∩ Y).image fun w ↦ (v, w) := by
      ext ⟨u, w⟩
      simp only [SimpleGraph.mem_interedges_iff, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hw, hadj⟩
        exact ⟨u, hu, w, ⟨hadj, hw⟩, rfl, rfl⟩
      · rintro ⟨v, hv, w', ⟨hadj, hw'⟩, rfl, rfl⟩
        exact ⟨hv, hw', hadj⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨w₂, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  calc
    ∑ v ∈ X, H.degree v
        ≤ ∑ v ∈ X, ((H.neighborFinset v ∩ X).card + (H.neighborFinset v ∩ Y).card) :=
      Finset.sum_le_sum hdeg_split
    _ = ∑ v ∈ X, (H.neighborFinset v ∩ X).card + ∑ v ∈ X, (H.neighborFinset v ∩ Y).card :=
      Finset.sum_add_distrib
    _ = 2 * (H.induce (X : Set V)).edgeFinset.card + H.edgeCountBetween X Y := by
      rw [hint_eq, hext_eq]

end PrivateHelpers

section KstBounds

/-- Kővári–Sós–Turán upper bound: any $K_{s,t}$-free graph on a finite vertex set $V$
(with $2 \le s \le t$) has at most $t |V|^{2 - 1/s}$ edges. -/
theorem card_edgeFinset_le_of_free_completeBipartiteGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s t : ℕ}
    (hs : 2 ≤ s) (ht : s ≤ t)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (G.edgeFinset.card : ℝ) ≤ (t : ℝ) * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) := by
  set m : ℕ := Fintype.card V
  by_cases hm0 : m = 0
  · have hVempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hm0
    have hE0 : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e _
      induction e using Sym2.ind with
      | _ u _ => exact hVempty.false u
    rw [hE0, Nat.cast_zero]
    positivity
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1_r
  have hs1 : 1 ≤ s := by omega
  have ht1 : 1 ≤ t := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht2_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_trans hs ht)
  have hst_r : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have h1 : G.edgeFinset.card ≤ extremalNumber m (completeBipartiteGraph (Fin s) (Fin t)) :=
    card_edgeFinset_le_extremalNumber hfree
  have h2 : 2 * extremalNumber m (completeBipartiteGraph (Fin s) (Fin t)) ≤
      zarankiewicz m m s t :=
    two_mul_extremalNumber_le_zarankiewicz_symm (Fintype.card_fin s) (Fintype.card_fin t)
  have h3 : (2 : ℝ) * (G.edgeFinset.card : ℝ) ≤ (zarankiewicz m m s t : ℝ) := by
    exact_mod_cast le_trans (Nat.mul_le_mul_left 2 h1) h2
  have hzar := zarankiewicz_le_max m m s t hs1 ht1
  have hmax : max ((m : ℝ) - (s : ℝ) + 1) 0 ≤ (m : ℝ) := max_le (by linarith) (le_of_lt hm_pos)
  have hinv_le : (1 : ℝ) / (s : ℝ) ≤ 1 := by
    rw [div_le_one hs_pos]
    linarith
  have htpow : ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) ≤ (t : ℝ) := by
    calc
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) ≤ ((t : ℝ) - 1) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hinv_le
      _ = (t : ℝ) - 1 := Real.rpow_one _
      _ ≤ (t : ℝ) := by linarith
  have hm_pow_eq : (m : ℝ) * (m : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) =
      (m : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) := by
    rw [show (2 : ℝ) - (1 : ℝ) / (s : ℝ) = 1 + (1 - (1 : ℝ) / (s : ℝ)) by ring,
      Real.rpow_add hm_pos, Real.rpow_one]
  have hm_le_pow : (m : ℝ) ≤ (m : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) := by
    calc
      (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hm1_r (by linarith)
  have hterm1 : ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * max ((m : ℝ) - (s : ℝ) + 1) 0 *
      (m : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤ (t : ℝ) * (m : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) := by
    calc
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * max ((m : ℝ) - (s : ℝ) + 1) 0 *
          (m : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))
          ≤ (t : ℝ) * (m : ℝ) * (m : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
        gcongr
      _ = (t : ℝ) * ((m : ℝ) * (m : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))) := by ring
      _ = (t : ℝ) * (m : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) := by rw [hm_pow_eq]
  have hterm2 : ((s : ℝ) - 1) * (m : ℝ) ≤ (t : ℝ) * (m : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) := by
    have hsm : (0 : ℝ) ≤ (s : ℝ) - 1 := by linarith
    calc
      ((s : ℝ) - 1) * (m : ℝ) ≤ (t : ℝ) * (m : ℝ) := by gcongr; linarith
      _ ≤ (t : ℝ) * (m : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) := by gcongr
  linarith

/-- Minimum-degree induced subgraph lemma: every graph on a nonempty finite vertex set $V$ with
$|E(G)| \ge D |V|$ ($D > 0$) contains a nonempty induced subgraph of minimum degree at least $D$. -/
theorem exists_induced_subgraph_minDegree_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℝ} (hD : 0 < D) (hV : 0 < Fintype.card V)
    (havg : D * (Fintype.card V : ℝ) ≤ (G.edgeFinset.card : ℝ)) :
    ∃ U : Finset V, U.Nonempty ∧
      ∀ v : U, D ≤ ((G.induce (U : Set V)).degree v : ℝ) := by
  classical
  let S : Finset (Finset V) := Finset.univ.filter fun U ↦
    U.Nonempty ∧ D * (U.card : ℝ) ≤ ((G.induce (U : Set V)).edgeFinset.card : ℝ)
  have huniv_card :
      G.edgeFinset.card ≤ (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card := by
    let ι : V → ↥((Finset.univ : Finset V) : Set V) := fun v ↦ ⟨v, Finset.mem_univ v⟩
    have hι : Function.Injective ι := fun _ _ h ↦ congrArg Subtype.val h
    refine Finset.card_le_card_of_injOn (Sym2.map ι) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective hι h)
    intro e he
    simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b => exact he
  have huniv_mem : (Finset.univ : Finset V) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hV), ?_⟩
    rw [Finset.card_univ]
    exact havg.trans (by exact_mod_cast huniv_card)
  obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image S Finset.card ⟨Finset.univ, huniv_mem⟩
  rcases (Finset.mem_filter.mp hU_mem).2 with ⟨hU_ne, hU_edges⟩
  refine ⟨U, hU_ne, fun v ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let U' : Finset V := U.erase v.1
  have hcard_erase : U'.card + 1 = U.card := Finset.card_erase_add_one v.2
  have hcard_real : (U'.card : ℝ) + 1 = (U.card : ℝ) := by exact_mod_cast hcard_erase
  have hedge_del : ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤
      ((G.induce (U' : Set V)).edgeFinset.card : ℝ) + ((G.induce (U : Set V)).degree v : ℝ) := by
    exact_mod_cast card_edgeFinset_induce_le_erase_add_degree G U v
  have hU'_edges : D * (U'.card : ℝ) < ((G.induce (U' : Set V)).edgeFinset.card : ℝ) := by
    nlinarith
  have hU'_pos : 0 < (G.induce (U' : Set V)).edgeFinset.card := by
    have hnn : 0 ≤ D * (U'.card : ℝ) := mul_nonneg (le_of_lt hD) (Nat.cast_nonneg _)
    exact_mod_cast lt_of_le_of_lt hnn hU'_edges
  have hU'_ne : U'.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hU'_pos
    induction e using Sym2.ind with
    | _ a _ => exact ⟨a.1, a.2⟩
  have hU'_mem : U' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'_ne, le_of_lt hU'_edges⟩
  have hle := hU_min U' hU'_mem
  omega

/-- Linear order of a minimum-degree subgraph of a $K_{s,t}$-free graph: if $G$ is $K_{s,t}$-free
($2 \le s \le t$) and $U \subseteq V(G)$ is nonempty with $\delta(G[U]) \ge \alpha |V|^{1 - 1/s}$,
then $|U| \ge (\alpha / (2 t))^2 |V|$. -/
theorem card_minDegree_subgraph_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s t : ℕ} {α : ℝ}
    (hs : 2 ≤ s) (ht : s ≤ t) (hα : 0 < α)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G)
    {U : Finset V} (hU : U.Nonempty)
    (hdeg : ∀ v : U, α * (Fintype.card V : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
      ((G.induce (U : Set V)).degree v : ℝ)) :
    (α / (2 * (t : ℝ))) ^ 2 * (Fintype.card V : ℝ) ≤ (U.card : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set u : ℝ := (U.card : ℝ)
  set G₀ : SimpleGraph ↥(U : Set V) := G.induce (U : Set V)
  have hu_pos : 0 < u := Nat.cast_pos.mpr hU.card_pos
  have hu_le_n : u ≤ n := Nat.cast_le.mpr (Finset.card_le_univ U)
  have hn_pos : 0 < n := lt_of_lt_of_le hu_pos hu_le_n
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < 1 - (1 : ℝ) / (s : ℝ) := by
    have : (1 : ℝ) / (s : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos zero_lt_two]; linarith
    linarith
  have hhand : u * (α * n ^ (1 - (1 : ℝ) / (s : ℝ))) ≤ 2 * (G₀.edgeFinset.card : ℝ) := by
    have hsum : (∑ v : ↥(U : Set V), (G₀.degree v : ℝ)) = 2 * (G₀.edgeFinset.card : ℝ) := by
      exact_mod_cast G₀.sum_degrees_eq_twice_card_edges
    rw [← hsum]
    calc
      u * (α * n ^ (1 - (1 : ℝ) / (s : ℝ)))
          = ∑ _v : ↥(U : Set V), α * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, card_coe_set, nsmul_eq_mul]
      _ ≤ ∑ v : ↥(U : Set V), (G₀.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦ hdeg v
  have hkst : (G₀.edgeFinset.card : ℝ) ≤ (t : ℝ) * u ^ (2 - (1 : ℝ) / (s : ℝ)) := by
    have h := card_edgeFinset_le_of_free_completeBipartiteGraph hs ht
      (free_induce hfree (U : Set V))
    rw [card_coe_set] at h
    exact h
  have hu_split : u ^ (2 - (1 : ℝ) / (s : ℝ)) = u * u ^ (1 - (1 : ℝ) / (s : ℝ)) := by
    rw [show (2 : ℝ) - (1 : ℝ) / (s : ℝ) = 1 + (1 - (1 : ℝ) / (s : ℝ)) by ring,
      Real.rpow_add hu_pos, Real.rpow_one]
  have hmid : (α / (2 * (t : ℝ))) * n ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
      u ^ (1 - (1 : ℝ) / (s : ℝ)) := by
    have h1 : u * (α * n ^ (1 - (1 : ℝ) / (s : ℝ))) ≤
        u * (2 * (t : ℝ) * u ^ (1 - (1 : ℝ) / (s : ℝ))) := by
      rw [hu_split] at hkst
      nlinarith
    have h2 : α * n ^ (1 - (1 : ℝ) / (s : ℝ)) ≤ 2 * (t : ℝ) * u ^ (1 - (1 : ℝ) / (s : ℝ)) :=
      le_of_mul_le_mul_left h1 hu_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hc_pos : 0 < α / (2 * (t : ℝ)) := by positivity
  have hc_le_one : α / (2 * (t : ℝ)) ≤ 1 := by
    have hup : u ^ (1 - (1 : ℝ) / (s : ℝ)) ≤ n ^ (1 - (1 : ℝ) / (s : ℝ)) :=
      Real.rpow_le_rpow (le_of_lt hu_pos) hu_le_n (le_of_lt hexp_pos)
    have h3 : (α / (2 * (t : ℝ))) * n ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
        1 * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
      rw [one_mul]; exact hmid.trans hup
    exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hn_pos _)
  set q : ℝ := (s : ℝ) / ((s : ℝ) - 1)
  have hq_pos : 0 < q := div_pos hs_pos (by linarith)
  have hq_le_two : q ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hmul_q : (1 - (1 : ℝ) / (s : ℝ)) * q = 1 := by
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hsm1_ne : (s : ℝ) - 1 ≠ 0 := by linarith
    dsimp [q]
    field_simp
  have hpow := Real.rpow_le_rpow (by positivity) hmid (le_of_lt hq_pos)
  rw [Real.mul_rpow (le_of_lt hc_pos) (le_of_lt (Real.rpow_pos_of_pos hn_pos _)),
    ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_mul (le_of_lt hu_pos),
    hmul_q, Real.rpow_one, Real.rpow_one] at hpow
  have hsq_le : (α / (2 * (t : ℝ))) ^ 2 ≤ (α / (2 * (t : ℝ))) ^ q := by
    rw [← Real.rpow_natCast (α / (2 * (t : ℝ))) 2]
    exact Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le_one (by norm_num; exact hq_le_two)
  calc
    (α / (2 * (t : ℝ))) ^ 2 * n ≤ (α / (2 * (t : ℝ))) ^ q * n := by gcongr
    _ ≤ u := hpow

/-- Bipartite Zarankiewicz upper bound on `H.edgeCountBetween X Y` for disjoint subsets `X, Y` of
a $K_{s,t}$-free graph $H$ ($2 \le s \le t$). -/
theorem edgeCountBetween_le_of_free_completeBipartiteGraph {V : Type*}
    {H : SimpleGraph V} {s t : ℕ}
    (hs : 2 ≤ s) (ht : s ≤ t)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free H)
    {X Y : Finset V} (hdisj : Disjoint X Y) :
    (H.edgeCountBetween X Y : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (X.card : ℝ) *
        (Y.card : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (Y.card : ℝ) := by
  classical
  let B : SimpleGraph (↥(X : Set V) ⊕ ↥(Y : Set V)) :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl x, Sum.inr y => H.Adj x.1 y.1
        | Sum.inr y, Sum.inl x => H.Adj y.1 x.1
        | _, _ => False
      symm := ⟨by
        rintro (x | y) (x' | y') h
        · exact h
        · exact H.symm.symm _ _ h
        · exact H.symm.symm _ _ h
        · exact h⟩
      loopless := ⟨by rintro (x | y) h <;> exact h⟩ }
  have hB_le : B ≤ completeBipartiteGraph ↥(X : Set V) ↥(Y : Set V) := by
    rintro (x | y) (x' | y') h
    · exact False.elim h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim h
  have hB_free : (completeBipartiteGraph (Fin s) (Fin t)).Free B := by
    let f : B →g H :=
      { toFun := Sum.elim Subtype.val Subtype.val
        map_rel' := by
          rintro (x | y) (x' | y') h
          · exact False.elim h
          · exact h
          · exact h
          · exact False.elim h }
    have hf : Function.Injective f := by
      rintro (x | y) (x' | y') hEq
      · exact congrArg Sum.inl (Subtype.ext hEq)
      · have hval : x.1 = y'.1 := hEq
        exact False.elim (Finset.disjoint_left.mp hdisj x.2 (hval ▸ y'.2))
      · have hval : x'.1 = y.1 := hEq.symm
        exact False.elim (Finset.disjoint_left.mp hdisj x'.2 (hval ▸ y.2))
      · exact congrArg Sum.inr (Subtype.ext hEq)
    exact free_of_injective_hom hfree f hf
  have he_le : H.edgeCountBetween X Y ≤ B.edgeFinset.card := by
    rw [edgeCountBetween_eq_card_interedges, ← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun p : ↥(H.interedges X Y) ↦
        let hp := (SimpleGraph.mem_interedges_iff H).mp p.2
        s(Sum.inl ⟨p.1.1, hp.1⟩, Sum.inr ⟨p.1.2, hp.2.1⟩)) ?_ ?_
    · intro p _
      have hp := (SimpleGraph.mem_interedges_iff H).mp p.2
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
      exact hp.2.2
    · intro p₁ _ p₂ _ hEq
      simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq,
        and_false, or_false] at hEq
      exact Subtype.ext (Prod.ext hEq.1 hEq.2)
  have hzar := card_edgeFinset_le_of_free_completeBipartiteGraph_max (by omega : 1 ≤ s)
    (by omega : 1 ≤ t) hB_le hB_free
  rw [card_coe_set, card_coe_set] at hzar
  have hmax : max ((X.card : ℝ) - (s : ℝ) + 1) 0 ≤ (X.card : ℝ) := by
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    exact max_le (by linarith) (Nat.cast_nonneg _)
  have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_trans hs ht)
    linarith
  have hzar' : (B.edgeFinset.card : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (X.card : ℝ) *
        (Y.card : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (Y.card : ℝ) := by
    have hmul : ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * max ((X.card : ℝ) - (s : ℝ) + 1) 0 *
        (Y.card : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
        ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (X.card : ℝ) *
        (Y.card : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
      gcongr
    linarith
  exact (Nat.cast_le.mpr he_le).trans hzar'

/-- Bipartite $K_{s,t}$-free vertex-expansion lower bound: if $H$ is $K_{s,t}$-free
($2 \le s \le t$), $X$ is nonempty with $|X| \ge N^{1/s} / 2$, and
$e_H(X, N_H(X)) \ge \gamma |X| N^{1 - 1/s}$ ($0 < \gamma \le 1$, $N > 0$), then
$|N_H(X)| \ge ((\gamma / 2)^2 / t) N$. -/
theorem card_externalNeighborFinset_ge_of_edgeCountBetween {V : Type*} [Fintype V]
    {H : SimpleGraph V} {s t : ℕ}
    (hs : 2 ≤ s) (ht : s ≤ t)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free H)
    {X : Finset V} (hX : X.Nonempty) {γ N : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hN : 0 < N)
    (hk : N ^ ((1 : ℝ) / (s : ℝ)) / 2 ≤ (X.card : ℝ))
    (he : γ * (X.card : ℝ) * N ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
      (H.edgeCountBetween X (H.externalNeighborFinset X) : ℝ)) :
    ((γ / 2) ^ 2 / (t : ℝ)) * N ≤ ((H.externalNeighborFinset X).card : ℝ) := by
  set Y : Finset V := H.externalNeighborFinset X
  set e : ℝ := (H.edgeCountBetween X Y : ℝ)
  set k : ℝ := (X.card : ℝ)
  set y : ℝ := (Y.card : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr hX.card_pos
  have hy_nn : 0 ≤ y := Nat.cast_nonneg _
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_trans (by omega : 1 ≤ s) ht)
  have hst_r : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hzar : e ≤ ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * k * y ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * y :=
    edgeCountBetween_le_of_free_completeBipartiteGraph hs ht hfree
      (H.disjoint_externalNeighborFinset X)
  by_cases hcase : e / 2 ≤ ((s : ℝ) - 1) * y
  · have hNprod : N ^ ((1 : ℝ) / (s : ℝ)) * N ^ (1 - (1 : ℝ) / (s : ℝ)) = N := by
      rw [← Real.rpow_add hN]
      have : (1 : ℝ) / (s : ℝ) + (1 - (1 : ℝ) / (s : ℝ)) = 1 := by ring
      rw [this, Real.rpow_one]
    have hstep1 : (γ / 4) * N ≤ e / 2 := by
      have hkN : N / 2 ≤ k * N ^ (1 - (1 : ℝ) / (s : ℝ)) := by
        calc
          N / 2 = (N ^ ((1 : ℝ) / (s : ℝ)) / 2) * N ^ (1 - (1 : ℝ) / (s : ℝ)) := by
            rw [div_mul_eq_mul_div, hNprod]
          _ ≤ k * N ^ (1 - (1 : ℝ) / (s : ℝ)) := by gcongr
      calc
        (γ / 4) * N = (γ / 2) * (N / 2) := by ring
        _ ≤ (γ / 2) * (k * N ^ (1 - (1 : ℝ) / (s : ℝ))) := by gcongr
        _ ≤ e / 2 := by linarith
    have hstep2 : ((s : ℝ) - 1) * y ≤ (t : ℝ) * y := by gcongr; linarith
    have hsq_le : (γ / 2) ^ 2 ≤ γ / 4 := by nlinarith
    have hstep3 : (γ / 2) ^ 2 * N ≤ (t : ℝ) * y := by
      calc
        (γ / 2) ^ 2 * N ≤ (γ / 4) * N := by gcongr
        _ ≤ (t : ℝ) * y := hstep1.trans (hcase.trans hstep2)
    rw [div_mul_eq_mul_div, div_le_iff₀ ht_pos]
    linarith
  · push Not at hcase
    have hmain : (γ / 2) * k * N ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
        ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * k * y ^ (1 - (1 : ℝ) / (s : ℝ)) := by
      linarith
    have ht_mono : ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) ≤ (t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have hmain2 : k * ((γ / 2) * N ^ (1 - (1 : ℝ) / (s : ℝ))) ≤
        k * ((t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * y ^ (1 - (1 : ℝ) / (s : ℝ))) := by
      calc
        k * ((γ / 2) * N ^ (1 - (1 : ℝ) / (s : ℝ)))
            = (γ / 2) * k * N ^ (1 - (1 : ℝ) / (s : ℝ)) := by ring
        _ ≤ ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * k * y ^ (1 - (1 : ℝ) / (s : ℝ)) := hmain
        _ ≤ (t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * k * y ^ (1 - (1 : ℝ) / (s : ℝ)) := by gcongr
        _ = k * ((t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * y ^ (1 - (1 : ℝ) / (s : ℝ))) := by ring
    have hcancel : (γ / 2) * N ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
        (t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * y ^ (1 - (1 : ℝ) / (s : ℝ)) :=
      le_of_mul_le_mul_left hmain2 hk_pos
    set q : ℝ := (s : ℝ) / ((s : ℝ) - 1)
    have hq_pos : 0 < q := div_pos hs_pos (by linarith)
    have hq_le_two : q ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hmul_q : (1 - (1 : ℝ) / (s : ℝ)) * q = 1 := by
      have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
      have hsm1_ne : (s : ℝ) - 1 ≠ 0 := by linarith
      dsimp [q]; field_simp
    have hinv_q : ((1 : ℝ) / (s : ℝ)) * q = 1 / ((s : ℝ) - 1) := by
      have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
      dsimp [q]; field_simp
    have hpow := Real.rpow_le_rpow (by positivity) hcancel (le_of_lt hq_pos)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (le_of_lt hN), ← Real.rpow_mul (le_of_lt ht_pos),
      ← Real.rpow_mul hy_nn, hmul_q, hinv_q, Real.rpow_one, Real.rpow_one] at hpow
    have ht_q_le : (t : ℝ) ^ (1 / ((s : ℝ) - 1)) ≤ (t : ℝ) := by
      have hexp_le : 1 / ((s : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      calc
        (t : ℝ) ^ (1 / ((s : ℝ) - 1)) ≤ (t : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1_r hexp_le
        _ = (t : ℝ) := Real.rpow_one _
    have hγ_pow : (γ / 2) ^ 2 ≤ (γ / 2) ^ q := by
      rw [← Real.rpow_natCast (γ / 2) 2]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith)
        (by norm_num; exact hq_le_two)
    have hfin : (γ / 2) ^ 2 * N ≤ (t : ℝ) * y := by
      calc
        (γ / 2) ^ 2 * N ≤ (γ / 2) ^ q * N := by gcongr
        _ ≤ (t : ℝ) ^ (1 / ((s : ℝ) - 1)) * y := hpow
        _ ≤ (t : ℝ) * y := by gcongr
    rw [div_mul_eq_mul_div, div_le_iff₀ ht_pos]
    linarith

/-- Dense $K_{s,t}$-free graphs contain a linear-order induced $(k, d)$-expander subgraph with
constants `c_exp` and `c_sub` depending only on `(α, t)` (independent of `s`). -/
theorem kstFree_minDegree_subgraph_expander.{u} {α : ℝ} (hα : 0 < α) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (c_exp c_sub : ℝ), 0 < c_exp ∧ c_exp < 1 / 2 ∧ 0 < c_sub ∧
      ∀ {s : ℕ}, 2 ≤ s → s ≤ t → ∃ n₀ : ℕ,
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          n₀ ≤ Fintype.card V →
          (completeBipartiteGraph (Fin s) (Fin t)).Free G →
          α * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) ≤ (G.edgeFinset.card : ℝ) →
          ∃ U : Finset V,
            c_sub * (Fintype.card V : ℝ) ≤ (U.card : ℝ) ∧
            let k : ℕ := ⌊(Fintype.card V : ℝ) ^ ((1 : ℝ) / (s : ℝ))⌋₊
            let d : ℕ := ⌊c_exp * (U.card : ℝ) / (k : ℝ)⌋₊
            1 ≤ k ∧ k ≤ U.card ∧ 1 ≤ d ∧
            c_exp * (U.card : ℝ) /
                (2 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ≤ (d : ℝ) ∧
            (c_exp * c_sub / 2) * (Fintype.card V : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤ (d : ℝ) ∧
            c_exp / 2 ≤ ((k : ℝ) * (d : ℝ)) / (U.card : ℝ) ∧
            ((k : ℝ) * (d : ℝ)) / (U.card : ℝ) ≤ c_exp ∧
            IsKDExpander (G.induce (U : Set V)) k d := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht2_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  set γ : ℝ := min (α / 2) 1
  have hγ_pos : 0 < γ := lt_min (by positivity) zero_lt_one
  have hγ_le_one : γ ≤ 1 := min_le_right _ _
  have hγ_le_half : γ ≤ α / 2 := min_le_left _ _
  set c_exp : ℝ := (γ / 2) ^ 2 / (t : ℝ)
  set c_sub : ℝ := (α / (2 * (t : ℝ))) ^ 2
  have hc_exp_pos : 0 < c_exp := by positivity
  have hc_sub_pos : 0 < c_sub := by positivity
  have hc_exp_lt : c_exp < 1 / 2 := by
    have hsq : (γ / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hdiv : c_exp ≤ (1 / 4) / 2 := by
      dsimp [c_exp]
      exact div_le_div₀ (by norm_num) hsq zero_lt_two ht2_r
    linarith
  refine ⟨c_exp, c_sub, hc_exp_pos, hc_exp_lt, hc_sub_pos, ?_⟩
  intro s hs hst
  refine ⟨max (2 ^ s) (max ⌈(2 / (c_exp * c_sub)) ^ 2⌉₊ ⌈(4 * (t : ℝ) / α) ^ 4⌉₊), ?_⟩
  intro V _ G _ hn₀ hfree hedges
  set n_nat : ℕ := Fintype.card V
  set n : ℝ := (n_nat : ℝ)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hn_ge_pow : 2 ^ s ≤ n_nat := le_trans (le_max_left _ _) hn₀
  have hn_ge_exp : ⌈(2 / (c_exp * c_sub)) ^ 2⌉₊ ≤ n_nat :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn₀
  have hn_ge_int : ⌈(4 * (t : ℝ) / α) ^ 4⌉₊ ≤ n_nat :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn₀
  have hn_pos_nat : 0 < n_nat := lt_of_lt_of_le (Nat.pow_pos zero_lt_two) hn_ge_pow
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn_pos_nat
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos_nat
  have h1_sub_ge : (1 : ℝ) / 2 ≤ 1 - (1 : ℝ) / (s : ℝ) := by
    have : (1 : ℝ) / (s : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos zero_lt_two]; linarith
    linarith
  -- Step 1: Extract a nonempty induced subgraph of minimum degree at least `α * n ^ (1 - 1 / s)`.
  set D : ℝ := α * n ^ (1 - (1 : ℝ) / (s : ℝ))
  have hD_pos : 0 < D := by positivity
  have hDn : D * n ≤ (G.edgeFinset.card : ℝ) := by
    have hmul : n ^ (1 - (1 : ℝ) / (s : ℝ)) * n = n ^ (2 - (1 : ℝ) / (s : ℝ)) := by
      rw [show (2 : ℝ) - (1 : ℝ) / (s : ℝ) = (1 - (1 : ℝ) / (s : ℝ)) + 1 by ring,
        Real.rpow_add hn_pos, Real.rpow_one]
    calc
      D * n = α * (n ^ (1 - (1 : ℝ) / (s : ℝ)) * n) := by dsimp [D]; ring
      _ = α * n ^ (2 - (1 : ℝ) / (s : ℝ)) := by rw [hmul]
      _ ≤ (G.edgeFinset.card : ℝ) := hedges
  obtain ⟨U, hU_ne, hU_deg⟩ := exists_induced_subgraph_minDegree_ge G hD_pos hn_pos_nat hDn
  have hU_card_ge : c_sub * n ≤ (U.card : ℝ) :=
    card_minDegree_subgraph_ge hs hst hα hfree hU_ne hU_deg
  have hu_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
  have hu_le_n : (U.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ U)
  -- Step 2: Bounds on `k = ⌊n ^ (1 / s)⌋₊` and `d = ⌊c_exp * |U| / k⌋₊`.
  set k : ℕ := ⌊n ^ ((1 : ℝ) / (s : ℝ))⌋₊
  set d : ℕ := ⌊c_exp * (U.card : ℝ) / (k : ℝ)⌋₊
  have hn_root_ge2 : (2 : ℝ) ≤ n ^ ((1 : ℝ) / (s : ℝ)) := by
    have h2s : (2 : ℝ) ^ (s : ℝ) ≤ n := by
      rw [Real.rpow_natCast]
      have hcast : ((2 ^ s : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hn_ge_pow
      simpa using hcast
    have h := Real.rpow_le_rpow (by positivity) h2s (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel (ne_of_gt hs_pos),
      Real.rpow_one] at h
    exact h
  have hk_ge2 : 2 ≤ k := Nat.le_floor hn_root_ge2
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le_root : (k : ℝ) ≤ n ^ ((1 : ℝ) / (s : ℝ)) := Nat.floor_le (by positivity)
  have hk_ge_half : n ^ ((1 : ℝ) / (s : ℝ)) / 2 ≤ (k : ℝ) := by
    have hlt : n ^ ((1 : ℝ) / (s : ℝ)) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hprod_n : n ^ ((1 : ℝ) / (s : ℝ)) * n ^ (1 - (1 : ℝ) / (s : ℝ)) = n := by
    rw [← Real.rpow_add hn_pos]
    have : (1 : ℝ) / (s : ℝ) + (1 - (1 : ℝ) / (s : ℝ)) = 1 := by ring
    rw [this, Real.rpow_one]
  have hn_half_ge : 2 / (c_exp * c_sub) ≤ n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
    have hsq_le : (2 / (c_exp * c_sub)) ^ 2 ≤ n :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_ge_exp)
    have hr := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (2 / (c_exp * c_sub)) 2, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le hn1 h1_sub_ge)
  have hx_ge2 : (2 : ℝ) ≤ c_exp * (U.card : ℝ) / (k : ℝ) := by
    have h1 : (2 : ℝ) ≤ c_exp * c_sub * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
      have := (div_le_iff₀ (mul_pos hc_exp_pos hc_sub_pos)).mp hn_half_ge
      linarith
    have h2 : c_exp * c_sub * n ^ (1 - (1 : ℝ) / (s : ℝ)) =
        c_exp * (c_sub * n) / n ^ ((1 : ℝ) / (s : ℝ)) := by
      rw [eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hn_pos _))]
      calc
        c_exp * c_sub * n ^ (1 - (1 : ℝ) / (s : ℝ)) * n ^ ((1 : ℝ) / (s : ℝ))
            = c_exp * c_sub * (n ^ ((1 : ℝ) / (s : ℝ)) * n ^ (1 - (1 : ℝ) / (s : ℝ))) := by ring
        _ = c_exp * (c_sub * n) := by rw [hprod_n]; ring
    calc
      (2 : ℝ) ≤ c_exp * (c_sub * n) / n ^ ((1 : ℝ) / (s : ℝ)) := h2 ▸ h1
      _ ≤ c_exp * (U.card : ℝ) / (k : ℝ) := by gcongr
  have hk_le_U : k ≤ U.card := by
    have hk_le_Ur : (k : ℝ) ≤ (U.card : ℝ) := by
      have hmul := (le_div_iff₀ hk_pos).mp hx_ge2
      nlinarith
    exact_mod_cast hk_le_Ur
  have hd_ge2 : 2 ≤ d := Nat.le_floor hx_ge2
  have hd1 : 1 ≤ d := by omega
  have hd_le_x : (d : ℝ) ≤ c_exp * (U.card : ℝ) / (k : ℝ) := Nat.floor_le (by positivity)
  have hd_ge_half_x : c_exp * (U.card : ℝ) / (2 * (k : ℝ)) ≤ (d : ℝ) := by
    have hlt : c_exp * (U.card : ℝ) / (k : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhalf : c_exp * (U.card : ℝ) / (2 * (k : ℝ)) = (c_exp * (U.card : ℝ) / (k : ℝ)) / 2 := by
      ring
    linarith
  have hd_ge_root : c_exp * (U.card : ℝ) / (2 * n ^ ((1 : ℝ) / (s : ℝ))) ≤ (d : ℝ) := by
    calc
      c_exp * (U.card : ℝ) / (2 * n ^ ((1 : ℝ) / (s : ℝ)))
          ≤ c_exp * (U.card : ℝ) / (2 * (k : ℝ)) := by gcongr
      _ ≤ (d : ℝ) := hd_ge_half_x
  have hd_ge_sub : (c_exp * c_sub / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ)) ≤ (d : ℝ) := by
    have hEq : (c_exp * c_sub / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ)) =
        c_exp * (c_sub * n) / (2 * n ^ ((1 : ℝ) / (s : ℝ))) := by
      rw [eq_div_iff (by positivity)]
      calc
        (c_exp * c_sub / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ)) * (2 * n ^ ((1 : ℝ) / (s : ℝ)))
            = c_exp * c_sub * (n ^ ((1 : ℝ) / (s : ℝ)) * n ^ (1 - (1 : ℝ) / (s : ℝ))) := by ring
        _ = c_exp * (c_sub * n) := by rw [hprod_n]; ring
    calc
      (c_exp * c_sub / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ))
          = c_exp * (c_sub * n) / (2 * n ^ ((1 : ℝ) / (s : ℝ))) := hEq
      _ ≤ c_exp * (U.card : ℝ) / (2 * n ^ ((1 : ℝ) / (s : ℝ))) := by gcongr
      _ ≤ (d : ℝ) := hd_ge_root
  have hkd_ge : c_exp / 2 ≤ ((k : ℝ) * (d : ℝ)) / (U.card : ℝ) := by
    rw [le_div_iff₀ hu_pos]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hd_ge_half_x
    linarith
  have hkd_le : ((k : ℝ) * (d : ℝ)) / (U.card : ℝ) ≤ c_exp := by
    rw [div_le_iff₀ hu_pos]
    have hmul := (le_div_iff₀ hk_pos).mp hd_le_x
    linarith
  -- Step 3: Verify `IsKDExpander (G.induce (U : Set V)) k d`.
  have hexp : IsKDExpander (G.induce (U : Set V)) k d := by
    rw [isKDExpander_iff]
    intro X hX_card
    set G₀ : SimpleGraph ↥(U : Set V) := G.induce (U : Set V)
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hG₀_free : (completeBipartiteGraph (Fin s) (Fin t)).Free G₀ :=
      free_induce hfree (U : Set V)
    -- Bound internal edges inside `X`.
    have hint_kst : ((G₀.induce (X : Set ↥(U : Set V))).edgeFinset.card : ℝ) ≤
        (t : ℝ) * (k : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) := by
      have h := card_edgeFinset_le_of_free_completeBipartiteGraph hs hst
        (free_induce hG₀_free (X : Set ↥(U : Set V)))
      rw [card_coe_set, hX_card] at h
      exact h
    have hk_pow_split : (k : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) =
        (k : ℝ) * (k : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
      rw [show (2 : ℝ) - (1 : ℝ) / (s : ℝ) = 1 + (1 - (1 : ℝ) / (s : ℝ)) by ring,
        Real.rpow_add hk_pos, Real.rpow_one]
    have hint_small : 2 * (t : ℝ) * (k : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
        (α / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
      have hk_rpow : (k : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
          n ^ ((1 - (1 : ℝ) / (s : ℝ)) / (s : ℝ)) := by
        calc
          (k : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))
              ≤ (n ^ ((1 : ℝ) / (s : ℝ))) ^ (1 - (1 : ℝ) / (s : ℝ)) :=
            Real.rpow_le_rpow (le_of_lt hk_pos) hk_le_root (by linarith)
          _ = n ^ (((1 : ℝ) / (s : ℝ)) * (1 - (1 : ℝ) / (s : ℝ))) :=
            (Real.rpow_mul (le_of_lt hn_pos) _ _).symm
          _ = n ^ ((1 - (1 : ℝ) / (s : ℝ)) / (s : ℝ)) := by congr 1; ring
      have h4_le : 4 * (t : ℝ) / α ≤ n ^ ((1 - (1 : ℝ) / (s : ℝ)) ^ 2) := by
        have hq4 : (4 * (t : ℝ) / α) ^ 4 ≤ n :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_ge_int)
        have hr := Real.rpow_le_rpow (by positivity) hq4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (4 * (t : ℝ) / α) 4, ← Real.rpow_mul (by positivity)] at hr
        norm_num at hr
        have hsq_ge : (1 : ℝ) / 4 ≤ (1 - (1 : ℝ) / (s : ℝ)) ^ 2 := by nlinarith
        exact hr.trans (Real.rpow_le_rpow_of_exponent_le hn1 hsq_ge)
      have hn_split : n ^ ((1 - (1 : ℝ) / (s : ℝ)) / (s : ℝ)) *
          n ^ ((1 - (1 : ℝ) / (s : ℝ)) ^ 2) = n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      have h4_mul : 2 * (t : ℝ) ≤ (α / 2) * n ^ ((1 - (1 : ℝ) / (s : ℝ)) ^ 2) := by
        have := (div_le_iff₀ hα).mp h4_le
        linarith
      calc
        2 * (t : ℝ) * (k : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))
            ≤ 2 * (t : ℝ) * n ^ ((1 - (1 : ℝ) / (s : ℝ)) / (s : ℝ)) := by gcongr
        _ ≤ ((α / 2) * n ^ ((1 - (1 : ℝ) / (s : ℝ)) ^ 2)) *
              n ^ ((1 - (1 : ℝ) / (s : ℝ)) / (s : ℝ)) := by gcongr
        _ = (α / 2) * (n ^ ((1 - (1 : ℝ) / (s : ℝ)) / (s : ℝ)) *
              n ^ ((1 - (1 : ℝ) / (s : ℝ)) ^ 2)) := by ring
        _ = (α / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by rw [hn_split]
    have hdeg_sum : (k : ℝ) * (α * n ^ (1 - (1 : ℝ) / (s : ℝ))) ≤
        ∑ v ∈ X, (G₀.degree v : ℝ) := by
      calc
        (k : ℝ) * (α * n ^ (1 - (1 : ℝ) / (s : ℝ)))
            = ∑ _v ∈ X, α * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
          rw [Finset.sum_const, hX_card, nsmul_eq_mul]
        _ ≤ ∑ v ∈ X, (G₀.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦ hU_deg v
    have hsplit : (∑ v ∈ X, (G₀.degree v : ℝ)) ≤
        2 * ((G₀.induce (X : Set ↥(U : Set V))).edgeFinset.card : ℝ) +
          (G₀.edgeCountBetween X (G₀.externalNeighborFinset X) : ℝ) := by
      exact_mod_cast sum_degree_le_two_mul_induce_add_edgeCountBetween G₀ X
    have hedge_between : γ * (X.card : ℝ) * n ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
        (G₀.edgeCountBetween X (G₀.externalNeighborFinset X) : ℝ) := by
      rw [hX_card]
      have h2int : 2 * ((G₀.induce (X : Set ↥(U : Set V))).edgeFinset.card : ℝ) ≤
          (α / 2) * (k : ℝ) * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by
        rw [hk_pow_split] at hint_kst
        calc
          2 * ((G₀.induce (X : Set ↥(U : Set V))).edgeFinset.card : ℝ)
              ≤ 2 * ((t : ℝ) * ((k : ℝ) * (k : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)))) := by linarith
          _ = (k : ℝ) * (2 * (t : ℝ) * (k : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))) := by ring
          _ ≤ (k : ℝ) * ((α / 2) * n ^ (1 - (1 : ℝ) / (s : ℝ))) := by gcongr
          _ = (α / 2) * (k : ℝ) * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by ring
      have hγ_step : γ * (k : ℝ) * n ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
          (α / 2) * (k : ℝ) * n ^ (1 - (1 : ℝ) / (s : ℝ)) := by gcongr
      linarith
    have hN_ge : c_exp * n ≤ ((G₀.externalNeighborFinset X).card : ℝ) := by
      have hk_X : n ^ ((1 : ℝ) / (s : ℝ)) / 2 ≤ (X.card : ℝ) := by rwa [hX_card]
      exact card_externalNeighborFinset_ge_of_edgeCountBetween hs hst hG₀_free hX_ne
        hγ_pos hγ_le_one hn_pos hk_X hedge_between
    have hkd_le_cn : ((k * d : ℕ) : ℝ) ≤ c_exp * n := by
      rw [Nat.cast_mul]
      have hmul := (le_div_iff₀ hk_pos).mp hd_le_x
      calc
        (k : ℝ) * (d : ℝ) ≤ c_exp * (U.card : ℝ) := by linarith
        _ ≤ c_exp * n := by gcongr
    exact_mod_cast hkd_le_cn.trans hN_ge
  exact ⟨U, hU_card_ge, hk1, hk_le_U, hd1, hd_ge_root, hd_ge_sub, hkd_ge, hkd_le, hexp⟩

end KstBounds

end Papers.arxiv_2407_11495
