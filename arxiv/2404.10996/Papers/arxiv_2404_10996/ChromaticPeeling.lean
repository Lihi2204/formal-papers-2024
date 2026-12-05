module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.HeawoodAndPetersen
public import Papers.arxiv_2404_10996.Trees
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Data.Set.Card
import Papers.arxiv_2404_10996.DiamBound
import Papers.arxiv_2404_10996.MaxDegT9
import Papers.arxiv_2404_10996.MooreAndPaths

/-!
# Sufficiency for $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$, Non-Vacuity Witnesses, and Peeling

This module establishes the sufficiency half of the main finiteness theorem, explicit non-vacuity
witnesses in $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$, and the chromatic-number vertex-peeling
reduction for Yoshimi Egawa and Michitaka Furuya, *Forbidden subgraphs generating a finite set of
graphs with minimum degree three and large girth* (`arXiv:2404.10996`), proved on `SimpleGraph`
carriers under standard Lean axioms:

- **Finiteness of $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ for subtrees of $T_8^{(1)}$,
  $T_8^{(2)}$, and $T_9$**: combines the Moore-type degree-diameter reduction
  (`isG3TildeFinite_of_diam_lt_of_maxDegree_lt`) with the diameter bounds (`prop_diambound`) and
  maximum-degree bounds (`prop_maxdegbound`) to establish `IsG3TildeFinite` for `treeT81`,
  `treeT82`, `treeT9`, and any tree contained in one of them.
- **Positive non-vacuity witnesses**: proves `pathGraph 8 ⊴ treeT81`, `pathGraph 8 ⊴ treeT82`,
  and `pathGraph 8 ⊴ treeT9`, deducing that `petersenGraph` (order $10$), `heawoodContracted`
  (order $13$), and `heawoodGraph` (order $14$) belong to `IsInG3Tilde · T` and yield at least
  three pairwise non-isomorphic graphs in `g3TildeClasses T` for every
  $T \in \{T_8^{(1)}, T_8^{(2)}, T_9\}$.
- **Chromatic-number peeling to a minimum-degree-three core**: proves that deleting a vertex of
  degree at most $2$ preserves $\max(\chi, 3)$, expresses the chromatic number of any graph as the
  supremum over its connected components, and constructs by induction on $|V(G)|$ a peeled subset
  $U \subseteq V(G)$ of minimum induced degree at least $3$ with
  $\chi(G) = \max(\chi(G[U]), 3)$ whose components lie in $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$
  and have uniformly bounded order $s = s(T)$ whenever `IsG3TildeFinite T` holds.

## Main declarations

- **Sufficiency**: `isG3TildeFinite_treeT81`, `isG3TildeFinite_treeT82`, `isG3TildeFinite_treeT9`,
  `isG3TildeFinite_of_isIndContained_main_trees`, `isG3TildeFinite_of_isContained_main_trees`.
- **Non-vacuity witnesses**: `isIndContained_pathGraph_eight_treeT81`,
  `isIndContained_pathGraph_eight_treeT82`, `isIndContained_pathGraph_eight_treeT9`,
  `isInG3Tilde_sporadic_of_pathGraph_eight`, `isInG3Tilde_sporadic_treeT81`,
  `isInG3Tilde_sporadic_treeT82`, `isInG3Tilde_sporadic_treeT9`,
  `three_le_ncard_g3TildeClasses_of_pathGraph_eight`, `three_le_ncard_g3TildeClasses_treeT81`,
  `three_le_ncard_g3TildeClasses_treeT82`, `three_le_ncard_g3TildeClasses_treeT9`.
- **Chromatic peeling**: `chromaticNumber_eq_max_three_of_ncard_neighborSet_le_two`,
  `chromaticNumber_eq_iSup_connectedComponent`, `exists_minDegree_three_core_chromaticNumber`,
  `exists_uniform_component_bound_chromatic_peeling`,
  `exists_uniform_component_bound_of_main_trees`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`):
  - Section 1 (`\label{thm-diam7-noncat}`, lines 533–565): sufficiency of
    $T \sqsubseteq T_8^{(1)}$, $T_8^{(2)}$, or $T_9$ for finiteness of
    $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$.
  - Section 1.1 (`\label{sec1-1}`, lines 602–630): Petersen, Heawood, and contracted Heawood
    witnesses in $\tilde{\mathcal{G}}_3(\{C_3, C_4, P_8\}) \subseteq
    \tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$, and the vertex-peeling reduction of $\chi(G)$ to
    components of order at most $s(T)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Sufficiency of Containment in $T_8^{(1)}$, $T_8^{(2)}$, or $T_9$ -/

section Sufficiency

/-- The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, T_8^{(1)}\})$ is finite up to isomorphism. -/
theorem isG3TildeFinite_treeT81 : IsG3TildeFinite treeT81 :=
  isG3TildeFinite_of_diam_lt_of_maxDegree_lt (D := 20) (Δ := 943218)
    (fun _ _ hconn hG hmin hdiam ↦ (prop_diambound hconn hG hmin).1 hdiam)
    (fun _ _ hconn hG hmin hmax ↦ (prop_maxdegbound hconn hG hmin).1 hmax)

/-- The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, T_8^{(2)}\})$ is finite up to isomorphism. -/
theorem isG3TildeFinite_treeT82 : IsG3TildeFinite treeT82 :=
  isG3TildeFinite_of_diam_lt_of_maxDegree_lt (D := 16) (Δ := 190375)
    (fun _ _ hconn hG hmin hdiam ↦ (prop_diambound hconn hG hmin).2.1 hdiam)
    (fun _ _ hconn hG hmin hmax ↦ (prop_maxdegbound hconn hG hmin).2.1 hmax)

/-- The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, T_9\})$ is finite up to isomorphism. -/
theorem isG3TildeFinite_treeT9 : IsG3TildeFinite treeT9 :=
  isG3TildeFinite_of_diam_lt_of_maxDegree_lt (D := 12) (Δ := 197433)
    (fun _ _ hconn hG hmin hdiam ↦ (prop_diambound hconn hG hmin).2.2 hdiam)
    (fun _ _ hconn hG hmin hmax ↦ (prop_maxdegbound hconn hG hmin).2.2 hmax)

/-- If `H` is an induced subgraph of `treeT81`, `treeT82`, or `treeT9`, then
$\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ is finite up to isomorphism. -/
theorem isG3TildeFinite_of_isIndContained_main_trees {W : Type*} {H : SimpleGraph W}
    (h : H ⊴ treeT81 ∨ H ⊴ treeT82 ∨ H ⊴ treeT9) :
    IsG3TildeFinite H := by
  rcases h with h81 | h82 | h9
  · exact isG3TildeFinite_of_isIndContained h81 isG3TildeFinite_treeT81
  · exact isG3TildeFinite_of_isIndContained h82 isG3TildeFinite_treeT82
  · exact isG3TildeFinite_of_isIndContained h9 isG3TildeFinite_treeT9

/-- If a tree `T` is a subgraph of `treeT81`, `treeT82`, or `treeT9`, then
$\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ is finite up to isomorphism. -/
theorem isG3TildeFinite_of_isContained_main_trees {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (h : T ⊑ treeT81 ∨ T ⊑ treeT82 ∨ T ⊑ treeT9) :
    IsG3TildeFinite T := by
  refine isG3TildeFinite_of_isIndContained_main_trees ?_
  rcases h with h81 | h82 | h9
  · exact Or.inl ((isContained_iff_isIndContained_of_connected_of_isAcyclic
      hT.connected isTree_treeT81.isAcyclic).mp h81)
  · exact Or.inr (Or.inl ((isContained_iff_isIndContained_of_connected_of_isAcyclic
      hT.connected isTree_treeT82.isAcyclic).mp h82))
  · exact Or.inr (Or.inr ((isContained_iff_isIndContained_of_connected_of_isAcyclic
      hT.connected isTree_treeT9.isAcyclic).mp h9))

end Sufficiency

/-! ### 2. Positive Non-Vacuity Witnesses in $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ -/

section NonVacuityWitnesses

/-- `pathGraph 8` embeds as an induced subgraph into `treeT81` along its 8-vertex spine. -/
theorem isIndContained_pathGraph_eight_treeT81 : pathGraph 8 ⊴ treeT81 :=
  ⟨{ toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }⟩

/-- `pathGraph 8` embeds as an induced subgraph into `treeT82` along its 8-vertex spine. -/
theorem isIndContained_pathGraph_eight_treeT82 : pathGraph 8 ⊴ treeT82 :=
  ⟨{ toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }⟩

/-- `pathGraph 8` embeds as an induced subgraph into `treeT9` along the initial 8 vertices of its
9-vertex spine. -/
theorem isIndContained_pathGraph_eight_treeT9 : pathGraph 8 ⊴ treeT9 :=
  ⟨{ toFun := fun i ↦ .inl i.castSucc
     inj' := fun _ _ h ↦ by simpa using h
     map_rel_iff' := by
       intro i j
       change treeT9.Adj (.inl i.castSucc) (.inl j.castSucc) ↔ (pathGraph 8).Adj i j
       simp [pathGraph_adj] }⟩

/-- Whenever `pathGraph 8 ⊴ H`, `petersenGraph`, `heawoodGraph`, and `heawoodContracted` all
belong to $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$. -/
theorem isInG3Tilde_sporadic_of_pathGraph_eight {W : Type*} {H : SimpleGraph W}
    (h : pathGraph 8 ⊴ H) :
    IsInG3Tilde petersenGraph H ∧
      IsInG3Tilde heawoodGraph H ∧
      IsInG3Tilde heawoodContracted H :=
  ⟨isInG3Tilde_mono_of_isIndContained h isInG3Tilde_petersenGraph_pathGraph_eight,
    isInG3Tilde_mono_of_isIndContained h isInG3Tilde_heawoodGraph_pathGraph_eight,
    isInG3Tilde_mono_of_isIndContained h isInG3Tilde_heawoodContracted_pathGraph_eight⟩

/-- `petersenGraph`, `heawoodGraph`, and `heawoodContracted` belong to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, T_8^{(1)}\})$. -/
theorem isInG3Tilde_sporadic_treeT81 :
    IsInG3Tilde petersenGraph treeT81 ∧
      IsInG3Tilde heawoodGraph treeT81 ∧
      IsInG3Tilde heawoodContracted treeT81 :=
  isInG3Tilde_sporadic_of_pathGraph_eight isIndContained_pathGraph_eight_treeT81

/-- `petersenGraph`, `heawoodGraph`, and `heawoodContracted` belong to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, T_8^{(2)}\})$. -/
theorem isInG3Tilde_sporadic_treeT82 :
    IsInG3Tilde petersenGraph treeT82 ∧
      IsInG3Tilde heawoodGraph treeT82 ∧
      IsInG3Tilde heawoodContracted treeT82 :=
  isInG3Tilde_sporadic_of_pathGraph_eight isIndContained_pathGraph_eight_treeT82

/-- `petersenGraph`, `heawoodGraph`, and `heawoodContracted` belong to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, T_9\})$. -/
theorem isInG3Tilde_sporadic_treeT9 :
    IsInG3Tilde petersenGraph treeT9 ∧
      IsInG3Tilde heawoodGraph treeT9 ∧
      IsInG3Tilde heawoodContracted treeT9 :=
  isInG3Tilde_sporadic_of_pathGraph_eight isIndContained_pathGraph_eight_treeT9

private lemma exists_mem_g3TildeClasses_order {V W : Type*} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : IsInG3Tilde G H) :
    ∃ c ∈ g3TildeClasses H, finGraphIsoOrder c = Nat.card V :=
  ⟨SimpleGraph.toFinGraphIso G, toFinGraphIso_mem_g3TildeClasses_iff.mpr hG, rfl⟩

/-- For any forbidden graph `H` satisfying `pathGraph 8 ⊴ H` and `IsG3TildeFinite H`, the finite
family `g3TildeClasses H` contains at least `3` pairwise non-isomorphic graphs (witnessed by
`petersenGraph` of order `10`, `heawoodContracted` of order `13`, and `heawoodGraph` of order
`14`). -/
theorem three_le_ncard_g3TildeClasses_of_pathGraph_eight {W : Type*} {H : SimpleGraph W}
    (hP : pathGraph 8 ⊴ H) (hfin : IsG3TildeFinite H) :
    3 ≤ (g3TildeClasses H).ncard := by
  obtain ⟨hpet, hhea, hcon⟩ := isInG3Tilde_sporadic_of_pathGraph_eight hP
  obtain ⟨c₁₀, hc₁₀_mem, hc₁₀_ord⟩ := exists_mem_g3TildeClasses_order hpet
  obtain ⟨c₁₃, hc₁₃_mem, hc₁₃_ord⟩ := exists_mem_g3TildeClasses_order hcon
  obtain ⟨c₁₄, hc₁₄_mem, hc₁₄_ord⟩ := exists_mem_g3TildeClasses_order hhea
  have hcard10 : Nat.card (Fin 5 × Bool) = 10 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hcard14 : Nat.card (ZMod 7 × Bool) = 14 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hcard13 : Nat.card (Quotient (edgeSetoid heawoodBaseEdge)) = 13 := by
    have hadd := Adj.natCard_quotient_edgeSetoid_add_one adj_heawoodBaseEdge
    change Nat.card (Quotient (edgeSetoid s((0, false), (1, true)))) = 13
    omega
  rw [hcard10] at hc₁₀_ord
  rw [hcard13] at hc₁₃_ord
  rw [hcard14] at hc₁₄_ord
  have hne10_13 : c₁₀ ≠ c₁₃ := fun h ↦ by have := congrArg finGraphIsoOrder h; omega
  have hne10_14 : c₁₀ ≠ c₁₄ := fun h ↦ by have := congrArg finGraphIsoOrder h; omega
  have hne13_14 : c₁₃ ≠ c₁₄ := fun h ↦ by have := congrArg finGraphIsoOrder h; omega
  have hsub : ({c₁₀, c₁₃, c₁₄} : Set SimpleGraph.FinGraphIso) ⊆ g3TildeClasses H := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hc₁₀_mem
    · exact hc₁₃_mem
    · exact hc₁₄_mem
  have hle := Set.ncard_le_ncard hsub (isG3TildeFinite_iff.mp hfin)
  rw [Set.ncard_insert_of_notMem (by simp [hne10_13, hne10_14]), Set.ncard_pair hne13_14] at hle
  exact hle

/-- The family `g3TildeClasses treeT81` contains at least `3` isomorphism classes. -/
theorem three_le_ncard_g3TildeClasses_treeT81 : 3 ≤ (g3TildeClasses treeT81).ncard :=
  three_le_ncard_g3TildeClasses_of_pathGraph_eight
    isIndContained_pathGraph_eight_treeT81 isG3TildeFinite_treeT81

/-- The family `g3TildeClasses treeT82` contains at least `3` isomorphism classes. -/
theorem three_le_ncard_g3TildeClasses_treeT82 : 3 ≤ (g3TildeClasses treeT82).ncard :=
  three_le_ncard_g3TildeClasses_of_pathGraph_eight
    isIndContained_pathGraph_eight_treeT82 isG3TildeFinite_treeT82

/-- The family `g3TildeClasses treeT9` contains at least `3` isomorphism classes. -/
theorem three_le_ncard_g3TildeClasses_treeT9 : 3 ≤ (g3TildeClasses treeT9).ncard :=
  three_le_ncard_g3TildeClasses_of_pathGraph_eight
    isIndContained_pathGraph_eight_treeT9 isG3TildeFinite_treeT9

end NonVacuityWitnesses

/-! ### 3. Chromatic-Number Vertex Peeling to a Minimum-Degree-Three Core -/

section ChromaticPeeling

private lemma max_chromaticNumber_three_eq_of_ncard_neighborSet_le_two
    {V : Type*} [Finite V] {G : SimpleGraph V} {v : V}
    (hv : (G.neighborSet v).ncard ≤ 2) :
    max G.chromaticNumber 3 = max (G.induce ({v}ᶜ : Set V)).chromaticNumber 3 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set G' : SimpleGraph ({v}ᶜ : Set V) := G.induce ({v}ᶜ : Set V)
  refine le_antisymm ?_ ?_
  · refine max_le ?_ (le_max_right _ _)
    have hne_top : G'.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) G'.chromaticNumber_le_card
    let k : ℕ := max G'.chromaticNumber.toNat 3
    have hk_ge3 : 3 ≤ k := le_max_right _ _
    have hk_le : (k : ℕ∞) ≤ max G'.chromaticNumber 3 := by
      rcases le_total G'.chromaticNumber.toNat 3 with hle | hle
      · have hk3 : k = 3 := max_eq_right hle
        rw [hk3]; exact le_max_right _ _
      · have hk0 : k = G'.chromaticNumber.toNat := max_eq_left hle
        rw [hk0, ENat.natCast_toNat hne_top]; exact le_max_left _ _
    refine le_trans ?_ hk_le
    have hc' : G'.Colorable k :=
      (colorable_chromaticNumber_of_fintype G').mono (le_max_left _ _)
    obtain ⟨c₀⟩ := hc'
    let g : V → Fin k := fun u ↦ if h : u ≠ v then c₀ ⟨u, h⟩ else ⟨0, by omega⟩
    have himg_le : (g '' G.neighborSet v).ncard ≤ 2 :=
      (Set.ncard_image_le (Set.toFinite _)).trans hv
    have huniv_card : (Set.univ : Set (Fin k)).ncard = k := by simp
    have hnot_univ : g '' G.neighborSet v ≠ Set.univ := fun heq ↦ by
      rw [heq, huniv_card] at himg_le; omega
    obtain ⟨col₀, hcol₀⟩ : ∃ col₀ : Fin k, col₀ ∉ g '' G.neighborSet v := by
      by_contra! hall
      exact hnot_univ (Set.eq_univ_of_forall hall)
    let c : V → Fin k := fun u ↦ if h : u ≠ v then c₀ ⟨u, h⟩ else col₀
    have hc : G.Colorable k := by
      refine ⟨Coloring.mk c fun {x y} hxy ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := hxy.ne'
        have hy_mem : g y ∈ g '' G.neighborSet x := ⟨y, hxy, rfl⟩
        have hcy : c y = g y := by simp [c, g, hyv]
        have hcx : c x = col₀ := by simp [c]
        rw [hcx, hcy]
        exact fun h ↦ hcol₀ (h ▸ hy_mem)
      · by_cases hyv : y = v
        · subst hyv
          have hy_mem : g x ∈ g '' G.neighborSet y := ⟨x, hxy.symm, rfl⟩
          have hcx : c x = g x := by simp [c, g, hxv]
          have hcy : c y = col₀ := by simp [c]
          rw [hcx, hcy]
          exact fun h ↦ hcol₀ (h.symm ▸ hy_mem)
        · have hcx : c x = c₀ ⟨x, hxv⟩ := by simp [c, hxv]
          have hcy : c y = c₀ ⟨y, hyv⟩ := by simp [c, hyv]
          rw [hcx, hcy]
          exact c₀.valid hxy
    exact hc.chromaticNumber_le
  · exact max_le_max_right 3
      (chromaticNumber_mono_of_hom (Embedding.induce ({v}ᶜ : Set V)).toHom)

/-- Deleting a vertex `v` of degree at most `2` from a finite graph `G` with
`3 ≤ G.chromaticNumber` satisfies
`G.chromaticNumber = max (G.induce {v}ᶜ).chromaticNumber 3`. -/
theorem chromaticNumber_eq_max_three_of_ncard_neighborSet_le_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hchi : 3 ≤ G.chromaticNumber) {v : V} (hv : (G.neighborSet v).ncard ≤ 2) :
    G.chromaticNumber = max (G.induce ({v}ᶜ : Set V)).chromaticNumber 3 := by
  rw [← max_eq_left hchi]
  exact max_chromaticNumber_three_eq_of_ncard_neighborSet_le_two hv

/-- The chromatic number of any simple graph equals the supremum of the chromatic numbers of its
connected components. -/
theorem chromaticNumber_eq_iSup_connectedComponent {V : Type*} (G : SimpleGraph V) :
    G.chromaticNumber = ⨆ C : G.ConnectedComponent, C.toSimpleGraph.chromaticNumber := by
  refine le_antisymm ?_ (iSup_le fun C ↦ chromaticNumber_mono_of_hom C.toSimpleGraph_hom)
  set M : ℕ∞ := ⨆ C : G.ConnectedComponent, C.toSimpleGraph.chromaticNumber
  by_cases htop : M = ⊤
  · rw [htop]; exact le_top
  · have hM : (M.toNat : ℕ∞) = M := ENat.natCast_toNat htop
    rw [← hM, chromaticNumber_le_iff_colorable, colorable_iff_forall_connectedComponent]
    intro C
    rw [← chromaticNumber_le_iff_colorable, hM]
    exact le_iSup (fun C : G.ConnectedComponent ↦ C.toSimpleGraph.chromaticNumber) C

private noncomputable def induceInduceIso {V : Type*} (G : SimpleGraph V) (S : Set V)
    (U' : Set S) :
    (G.induce S).induce U' ≃g G.induce (Subtype.val '' U') where
  toFun u := ⟨u.1.1, u.1, u.2, rfl⟩
  invFun w := ⟨w.2.choose, w.2.choose_spec.1⟩
  left_inv u := Subtype.ext (Subtype.ext (Exists.choose_spec (⟨u.1, u.2, rfl⟩ :
    ∃ x ∈ U', x.1 = u.1.1)).2)
  right_inv w := Subtype.ext w.2.choose_spec.2
  map_rel_iff' := Iff.rfl

private lemma iso_chromaticNumber_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : G₁.chromaticNumber = G₂.chromaticNumber :=
  le_antisymm (chromaticNumber_mono_of_hom e.toHom) (chromaticNumber_mono_of_hom e.symm.toHom)

private lemma iso_ncard_neighborSet {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (x : V₁) :
    (G₁.neighborSet x).ncard = (G₂.neighborSet (e x)).ncard := by
  rw [← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext y
  simp only [Set.mem_image, mem_neighborSet]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ e.map_rel_iff.mpr hz,
    fun hy ↦ ⟨e.symm y, by simpa using e.symm.map_rel_iff.mpr hy, by simp⟩⟩

private lemma exists_peeled_core_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      ∃ U : Set V,
        max G.chromaticNumber 3 = max (G.induce U).chromaticNumber 3 ∧
        ∀ u : U, 3 ≤ ((G.induce U).neighborSet u).ncard := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard
    classical
    by_cases hall : ∀ v : V, 3 ≤ (G.neighborSet v).ncard
    · refine ⟨Set.univ, ?_, ?_⟩
      · let isoU : G.induce Set.univ ≃g G :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, trivial⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        rw [iso_chromaticNumber_eq isoU]
      · intro u
        let isoU : G.induce Set.univ ≃g G :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, trivial⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        rw [iso_ncard_neighborSet isoU u]
        exact hall u.1
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      have hv_le : (G.neighborSet v).ncard ≤ 2 := by omega
      have hlt : Fintype.card ({v}ᶜ : Set V) < n := by
        subst hcard
        exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (by simp : v ∉ Set.range (Subtype.val : ({v}ᶜ : Set V) → V))
      obtain ⟨U', hmax', hdeg'⟩ := ih _ hlt (G.induce ({v}ᶜ : Set V)) rfl
      refine ⟨Subtype.val '' U', ?_, ?_⟩
      · rw [max_chromaticNumber_three_eq_of_ncard_neighborSet_le_two hv_le, hmax',
          iso_chromaticNumber_eq (induceInduceIso G ({v}ᶜ : Set V) U')]
      · intro u
        let e := (induceInduceIso G ({v}ᶜ : Set V) U').symm
        rw [iso_ncard_neighborSet e u]
        exact hdeg' (e u)

private lemma isInG3Tilde_toSimpleGraph_of_core {V W : Type*} [Finite V] {G : SimpleGraph V}
    {U : Set V} (hdeg : ∀ u : U, 3 ≤ ((G.induce U).neighborSet u).ncard)
    {T : SimpleGraph W} (hG : IsC3C4Free G) (hfree : ¬ (T ⊴ G))
    (C : (G.induce U).ConnectedComponent) :
    IsInG3Tilde C.toSimpleGraph T := by
  refine isInG3Tilde_iff.mpr ⟨inferInstance, C.connected_toSimpleGraph,
    (hG.induce U).induce C.supp, ?_, ?_⟩
  · intro hTC
    exact hfree ((hTC.trans (Embedding.induce C.supp).isIndContained).trans
      (Embedding.induce U).isIndContained)
  · intro ⟨u, hu⟩
    have heq : Subtype.val '' (C.toSimpleGraph.neighborSet ⟨u, hu⟩) =
        (G.induce U).neighborSet u := by
      ext w
      simp only [Set.mem_image, mem_neighborSet]
      refine ⟨fun ⟨⟨z, hz⟩, hadj, hzw⟩ ↦ hzw ▸ hadj, fun hadj ↦ ?_⟩
      exact ⟨⟨w, C.mem_supp_of_adj_mem_supp hu hadj⟩, hadj, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq]
    exact hdeg u

/-- Vertex-peeling core theorem: for any finite graph `G` with `3 ≤ G.chromaticNumber`, repeated
deletion of vertices of degree at most `2` yields a subset `U : Set V` such that
`G.chromaticNumber = max (G.induce U).chromaticNumber 3`, every vertex of `G.induce U` has at
least `3` neighbors in `G.induce U`, `U = ∅` forces `G.chromaticNumber = 3`, `(G.induce U)` has
chromatic number equal to the supremum over its connected components, and whenever `G` is
`{C_3, C_4, T}`-free every connected component of `G.induce U` belongs to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$. -/
theorem exists_minDegree_three_core_chromaticNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hchi : 3 ≤ G.chromaticNumber) :
    ∃ U : Set V,
      G.chromaticNumber = max (G.induce U).chromaticNumber 3 ∧
      (∀ u : U, 3 ≤ ((G.induce U).neighborSet u).ncard) ∧
      (U = ∅ → G.chromaticNumber = 3) ∧
      (U.Nonempty →
        (G.induce U).chromaticNumber =
          ⨆ C : (G.induce U).ConnectedComponent, C.toSimpleGraph.chromaticNumber) ∧
      (∀ {W : Type*} (T : SimpleGraph W), IsC3C4Free G → ¬ (T ⊴ G) →
        ∀ C : (G.induce U).ConnectedComponent, IsInG3Tilde C.toSimpleGraph T) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨U, hmax, hdeg⟩ := exists_peeled_core_aux (Fintype.card V) G rfl
  have hchi_eq : G.chromaticNumber = max (G.induce U).chromaticNumber 3 := by
    rw [← max_eq_left hchi, hmax]
  refine ⟨U, hchi_eq, hdeg, ?_, fun _ ↦ chromaticNumber_eq_iSup_connectedComponent _,
    fun T hG hfree C ↦ isInG3Tilde_toSimpleGraph_of_core hdeg hG hfree C⟩
  rintro rfl
  have hempty : IsEmpty ((∅ : Set V) : Type _) := Set.isEmpty_coe_sort.mpr rfl
  rw [hchi_eq, chromaticNumber_eq_zero_of_isEmpty]
  exact max_eq_right (zero_le : (0 : ℕ∞) ≤ 3)

/-- Uniform component-order peeling reduction: when `IsG3TildeFinite T` holds, there exists a
constant `s : ℕ` depending only on `T` (independent of `G`) such that every finite `{C_3, C_4}`-
and induced-`T`-free graph `G` with `3 ≤ G.chromaticNumber` admits an induced core `G.induce U`
of minimum degree at least `3` whose connected components lie in
$\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$, have at most `s` vertices each, and determine
`G.chromaticNumber` via `max (⨆ C, C.toSimpleGraph.chromaticNumber) 3`. -/
theorem exists_uniform_component_bound_chromatic_peeling.{u, w} {W : Type w} {T : SimpleGraph W}
    (hfin : IsG3TildeFinite T) :
    ∃ s : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      IsC3C4Free G → ¬ (T ⊴ G) → 3 ≤ G.chromaticNumber →
      ∃ U : Set V,
        G.chromaticNumber = max (G.induce U).chromaticNumber 3 ∧
        (∀ u : U, 3 ≤ ((G.induce U).neighborSet u).ncard) ∧
        (∀ C : (G.induce U).ConnectedComponent,
          IsInG3Tilde C.toSimpleGraph T ∧ Nat.card C ≤ s) ∧
        (U = ∅ → G.chromaticNumber = 3) ∧
        (U.Nonempty →
          (G.induce U).chromaticNumber =
            ⨆ C : (G.induce U).ConnectedComponent, C.toSimpleGraph.chromaticNumber) := by
  obtain ⟨s, hs⟩ := isG3TildeFinite_iff_exists_card_bound.mp hfin
  refine ⟨s, fun {V} _ G hG hfree hchi ↦ ?_⟩
  obtain ⟨U, hchi_eq, hdeg, hemp, hne, hcomp⟩ := exists_minDegree_three_core_chromaticNumber hchi
  refine ⟨U, hchi_eq, hdeg, fun C ↦ ?_, hemp, hne⟩
  have hC : IsInG3Tilde C.toSimpleGraph T := hcomp T hG hfree C
  refine ⟨hC, ?_⟩
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card]
  exact hs C C.toSimpleGraph hC

/-- Specialization of the uniform chromatic-peeling reduction to any forbidden graph `T`
inducingly contained in `treeT81`, `treeT82`, or `treeT9`. -/
theorem exists_uniform_component_bound_of_main_trees.{u, w} {W : Type w} {T : SimpleGraph W}
    (hT : T ⊴ treeT81 ∨ T ⊴ treeT82 ∨ T ⊴ treeT9) :
    ∃ s : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      IsC3C4Free G → ¬ (T ⊴ G) → 3 ≤ G.chromaticNumber →
      ∃ U : Set V,
        G.chromaticNumber = max (G.induce U).chromaticNumber 3 ∧
        (∀ u : U, 3 ≤ ((G.induce U).neighborSet u).ncard) ∧
        (∀ C : (G.induce U).ConnectedComponent,
          IsInG3Tilde C.toSimpleGraph T ∧ Nat.card C ≤ s) ∧
        (U = ∅ → G.chromaticNumber = 3) ∧
        (U.Nonempty →
          (G.induce U).chromaticNumber =
            ⨆ C : (G.induce U).ConnectedComponent, C.toSimpleGraph.chromaticNumber) :=
  exists_uniform_component_bound_chromatic_peeling (isG3TildeFinite_of_isIndContained_main_trees hT)

end ChromaticPeeling

end Papers.arxiv_2404_10996
