module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedMaxReduce

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Case 3.1 Claims (`partX0 G X = ∅`): Claims 4.11–4.13 and Helpers

Structural helpers and Claims 4.11–4.13 for Case 3.1 (`partX0 G (G.neighborFinset u) = ∅`) of
Theorem 1.2 in Xu and Zhou (`arXiv:2406.17820`, under standard Lean axioms):

* **Connected-component, split-`DCC₁`, and edge-weight helpers**: `compX` and its membership /
  structure lemmas on `partX1` and `partX2`, `not_hasDCC1_of_split_bipartite_like`,
  `sum_sym2_edge_image`, `two_mul_sum_edgeFinset_induce_lt_sum_mul`, and
  `exists_unit_norm_of_pos`.
* **Claim 4.11**: `path_meets_compX_of_partX0_empty`.
* **Claim 4.12**: `partY2Prime_eq_empty_of_partX0_empty`, plus the partition bound
  `part_ineq_of_partX0_empty`.
* **Claim 4.13**: `degree_eq_two_of_mem_pairY` and the Perron-weight consequence
  `weight_lt_max_of_degree_eq_two`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Walk, Component, Split-`DCC₁`, and Edge-Weight Helpers -/

section Helpers

private lemma ne_of_mem_X_mem_Y {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u x y : V} (hx : x ∈ G.neighborFinset u)
    (hy : y ∈ Finset.univ \ insert u (G.neighborFinset u)) : x ≠ y :=
  fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (h ▸ hx))

private lemma ne_u_of_mem_Y {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u y : V} (hy : y ∈ Finset.univ \ insert u (G.neighborFinset u)) :
    y ≠ u :=
  fun h ↦ (Finset.mem_sdiff.mp hy).2 (by rw [h]; exact Finset.mem_insert_self u _)

private lemma nodup_four_of {V : Type*} {a b c d : V} (h1 : a ≠ b ∧ a ≠ c ∧ a ≠ d)
    (h2 : b ≠ c ∧ b ≠ d) (h3 : c ≠ d) : [a, b, c, d].Nodup := by
  simpa [List.nodup_cons, not_or] using ⟨h1, h2, h3⟩

private lemma hasDCC1_of_isPath_four {V : Type*} {G : SimpleGraph V} {a y : V} {q : G.Walk a y}
    (hq : q.IsPath) (hlen : 2 ≤ q.length) (hya : G.Adj y a) (v : V) (hv : v ∈ q.support)
    {w₁ w₂ w₃ w₄ : V} (hnd : [w₁, w₂, w₃, w₄].Nodup) (hm₁ : w₁ ∈ q.support)
    (hm₂ : w₂ ∈ q.support) (hm₃ : w₃ ∈ q.support) (hm₄ : w₄ ∈ q.support) (ha₁ : G.Adj v w₁)
    (ha₂ : G.Adj v w₂) (ha₃ : G.Adj v w₃) (ha₄ : G.Adj v w₄) : HasDCC1 G := by
  classical
  refine hasDCC1_of_cycle_four_neighbors (v := v) (isCycle_cons_of_isPath hq hlen hya)
    (List.mem_cons_of_mem _ hv) [w₁, w₂, w₃, w₄].toFinset
    (by rw [List.toFinset_card_of_nodup hnd]; rfl) fun w hw ↦ ?_
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [⟨by simp [hm₁], ha₁⟩, ⟨by simp [hm₂], ha₂⟩, ⟨by simp [hm₃], ha₃⟩, ⟨by simp [hm₄], ha₄⟩]

private lemma exists_prefix_first_mem_of_isPath {V : Type*} {G : SimpleGraph V} {w u : V}
    {P : G.Walk w u} (hP : P.IsPath) (S : Finset V) (hw : w ∉ S) (hu : u ∉ S)
    (hhit : ∃ z ∈ S, z ∈ P.support) :
    ∃ (z : V) (p' : G.Walk w z), z ∈ S ∧ p'.IsPath ∧ 1 ≤ p'.length ∧ u ∉ p'.support ∧
      (∀ y ∈ p'.support, y ∈ P.support) ∧ (∀ y ∈ p'.support, y ∈ S → y = z) := by
  classical
  let I := (Finset.range (P.length + 1)).filter fun i ↦ P.getVert i ∈ S
  obtain ⟨_, hz₀S, hz₀sup⟩ := hhit
  obtain ⟨i₀, hi₀eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz₀sup
  have hI : I.Nonempty := ⟨i₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hi₀eq.symm ▸ hz₀S⟩⟩
  let i := I.min' hI; have hi := Finset.mem_filter.mp (I.min'_mem hI)
  have hi_lt := Finset.mem_range.mp hi.1
  have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦ hw (by simpa [i, h0] using hi.2)
  have hi_len : i < P.length := lt_of_le_of_ne (by omega) fun h ↦ hu (by simpa [i, h] using hi.2)
  have hget : ∀ {y}, y ∈ (P.take i).support → ∃ j ≤ i, P.getVert j = y := fun hy ↦ by
    obtain ⟨j, hjy, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    rw [Walk.take_length] at hjle
    exact ⟨j, by omega, by rwa [Walk.take_getVert, Nat.min_eq_right (by omega : j ≤ i)] at hjy⟩
  refine ⟨P.getVert i, P.take i, hi.2, hP.take i, by rw [Walk.take_length]; omega, fun hum ↦ ?_,
    fun y hy ↦ (P.isSubwalk_take i).support_subset hy, fun y hy hyS ↦ ?_⟩
  · obtain ⟨j, _, hju⟩ := hget hum
    have := hP.getVert_injOn (by simp; omega) (by simp) (hju.trans (Walk.getVert_length P).symm)
    omega
  · obtain ⟨j, _, hjy⟩ := hget hy
    have := I.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjy.symm ▸ hyS⟩)
    rw [← hjy, show j = i by omega]

/-- The vertex set of the connected component of `G[X]` containing `v` (empty if `v ∉ X`). -/
noncomputable def compX {V : Type*} (G : SimpleGraph V) (X : Finset V) (v : V) :
    Finset V := by
  classical
  exact X.filter fun z ↦
    ∃ (hv : v ∈ X) (hz : z ∈ X), (G.induce (X : Set V)).Reachable ⟨v, hv⟩ ⟨z, hz⟩

/-- Membership characterization of `compX G X v`. -/
lemma mem_compX_iff {V : Type*} {G : SimpleGraph V} {X : Finset V} {v z : V} :
    z ∈ compX G X v ↔
      z ∈ X ∧ ∃ (hv : v ∈ X) (hz : z ∈ X), (G.induce (X : Set V)).Reachable ⟨v, hv⟩ ⟨z, hz⟩ := by
  classical
  simp [compX]

/-- Every vertex `v ∈ X` belongs to its own component `compX G X v`. -/
lemma mem_compX_self {V : Type*} {G : SimpleGraph V} {X : Finset V} {v : V}
    (hv : v ∈ X) : v ∈ compX G X v :=
  mem_compX_iff.mpr ⟨hv, hv, hv, Reachable.refl _⟩

/-- If `a ∈ compX G X v` is adjacent to `b ∈ X`, then `b ∈ compX G X v`. -/
lemma mem_compX_of_adj {V : Type*} {G : SimpleGraph V} {X : Finset V} {v a b : V}
    (ha : a ∈ compX G X v) (hb : b ∈ X) (hab : G.Adj a b) : b ∈ compX G X v := by
  obtain ⟨_, hvX, _, hreach⟩ := mem_compX_iff.mp ha
  exact mem_compX_iff.mpr ⟨hb, hvX, hb, hreach.trans (Adj.reachable (G := G.induce _) hab)⟩

/-- Any subset `S` containing `v` and closed under `G`-adjacencies inside `X` contains
`compX G X v`. -/
lemma compX_subset_of_closed {V : Type*} {G : SimpleGraph V} {X S : Finset V} {v : V}
    (hvS : v ∈ S) (hclosed : ∀ ⦃a b : V⦄, a ∈ S → b ∈ X → G.Adj a b → b ∈ S) :
    compX G X v ⊆ S := fun z hz ↦ by
  obtain ⟨_, hvX, _, ⟨p⟩⟩ := mem_compX_iff.mp hz
  suffices h : ∀ {a b : (X : Set V)}, a.1 ∈ S → (G.induce (X : Set V)).Walk a b → b.1 ∈ S from
    h hvS p
  intro a b ha q
  induction q with
  | nil => exact ha
  | @cons x y c hxy _ ih => exact ih (hclosed ha y.2 hxy)

/-- For `v₁ ∈ partX1 G X` adjacent to `v₂ ∈ X`, the component of `v₁` in `G[X]` is `{v₁, v₂}`. -/
lemma compX_eq_pair_of_mem_partX1 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {v₁ v₂ : V} (hv₁ : v₁ ∈ partX1 G X)
    (hv₂X : v₂ ∈ X) (h12 : G.Adj v₁ v₂) : compX G X v₁ = {v₁, v₂} := by
  have hv₁X := (mem_partX1_iff.mp hv₁).1
  obtain ⟨_, hfv₁, hfv₂⟩ := mem_partX1_of_mem_partX1_adj hv₁ hv₂X h12
  refine Finset.Subset.antisymm (compX_subset_of_closed (Finset.mem_insert_self v₁ {v₂}) ?_) ?_
  · intro a b ha hbX hab
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Finset.mem_insert_of_mem (hfv₁ ▸ Finset.mem_filter.mpr ⟨hbX, hab⟩)
    · rw [Finset.mem_singleton.mp ha'] at hab
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp
        (hfv₂ ▸ Finset.mem_filter.mpr ⟨hbX, hab⟩)))
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact mem_compX_self hv₁X
    · rw [Finset.mem_singleton.mp hz']
      exact mem_compX_of_adj (mem_compX_self hv₁X) hv₂X h12

/-- For a star center `v₀ ∈ partX2Center G X` in a `P₄`-free induced subgraph `G[X]`, its
component is `insert v₀ (X.filter (G.Adj v₀))`. -/
lemma compX_eq_insert_of_mem_partX2Center {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} (hP4 : IsP4FreeOn G X) {v₀ : V}
    (hv₀ : v₀ ∈ partX2Center G X) :
    compX G X v₀ = insert v₀ (X.filter (G.Adj v₀)) := by
  have hv₀X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hv₀).1).1
  refine Finset.Subset.antisymm (compX_subset_of_closed (Finset.mem_insert_self _ _) ?_) ?_
  · intro a b ha hbX hab
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbX, hab⟩)
    · obtain ⟨_, ha_adj⟩ := Finset.mem_filter.mp ha'
      have ha_sd := mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hv₀
        (Finset.mem_filter.mp ha').1 ha_adj
      obtain ⟨hd1, _, _, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 ha_sd
      have hsing : X.filter (G.Adj a) = {v₀} := by
        obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (degIn_apply G X a ▸ hd1)
        have hv₀_in : v₀ ∈ ({c₀} : Finset V) := hc₀ ▸ Finset.mem_filter.mpr ⟨hv₀X, ha_adj.symm⟩
        exact hc₀.trans (congrArg singleton (Finset.mem_singleton.mp hv₀_in).symm)
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp
        (hsing ▸ Finset.mem_filter.mpr ⟨hbX, hab⟩)))
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact mem_compX_self hv₀X
    · exact mem_compX_of_adj (mem_compX_self hv₀X)
        (Finset.mem_filter.mp hz').1 (Finset.mem_filter.mp hz').2

/-- For a pendant `v₁` of a `K₁,₂`-component centered at `v₀` with leaves `{v₁, v₂}`,
`compX G X v₁ = {v₀, v₁, v₂}`. -/
lemma compX_eq_triple_of_mem_partX2PendantTwo {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} (hP4 : IsP4FreeOn G X) {v₀ v₁ v₂ : V}
    (hv₀ : v₀ ∈ partX2Center G X) (hv₁X : v₁ ∈ X) (h01 : G.Adj v₀ v₁)
    (hfilt : X.filter (G.Adj v₀) = {v₁, v₂}) :
    compX G X v₁ = {v₀, v₁, v₂} := by
  have hv₀X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hv₀).1).1
  have hreach10 : (G.induce (X : Set V)).Reachable ⟨v₁, hv₁X⟩ ⟨v₀, hv₀X⟩ :=
    Adj.reachable (G := G.induce _) h01.symm
  have heq : compX G X v₁ = compX G X v₀ := by
    ext z; simp only [mem_compX_iff]
    exact ⟨fun ⟨hzX, _, _, hr⟩ ↦ ⟨hzX, hv₀X, hzX, hreach10.symm.trans hr⟩,
      fun ⟨hzX, _, _, hr⟩ ↦ ⟨hzX, hv₁X, hzX, hreach10.trans hr⟩⟩
  rw [heq, compX_eq_insert_of_mem_partX2Center hP4 hv₀, hfilt]

/-- If `G'` agrees with a `DCC₁`-free graph `G` outside `B \ {u}`, has no edges between `B \ {u}`
and `Bᶜ`, and every edge inside `B` is incident to `u` or `a₀`, then `G'` is `DCC₁`-free. -/
lemma not_hasDCC1_of_split_bipartite_like {V : Type*} [Finite V]
    {G G' : SimpleGraph V} (hG : ¬ HasDCC1 G) {B : Finset V} {u a₀ : V}
    (huB : u ∈ B) (ha₀B : a₀ ∈ B) (hua₀ : u ≠ a₀)
    (hAgree : ∀ ⦃x y : V⦄, (x = u ∨ x ∉ B) → (y = u ∨ y ∉ B) → (G'.Adj x y ↔ G.Adj x y))
    (hNoCross : ∀ ⦃x y : V⦄, G'.Adj x y → x ∈ B → x ≠ u → y ∈ B)
    (hEdgesB : ∀ ⦃x y : V⦄, x ∈ B → y ∈ B → G'.Adj x y →
      x = u ∨ x = a₀ ∨ y = u ∨ y = a₀) : ¬ HasDCC1 G' := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let A : Set V := {y : V | y = u ∨ y ∉ B}
  have hinter : (A ∩ (B : Set V)).Subsingleton := fun x ⟨hxA, hxB⟩ y ⟨hyA, hyB⟩ ↦
    (hxA.resolve_right (not_not.mpr hxB)).trans (hyA.resolve_right (not_not.mpr hyB)).symm
  have hsep : ∀ ⦃x y : V⦄, G'.Adj x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ (B : Set V) ∧ y ∈ (B : Set V)) := fun {x y} hadj ↦ by
    by_cases hxB : x ∈ B
    · by_cases hxu : x = u
      · by_cases hyB : y ∈ B
        · exact Or.inr ⟨hxB, hyB⟩
        · exact Or.inl ⟨Or.inl hxu, Or.inr hyB⟩
      · exact Or.inr ⟨hxB, hNoCross hadj hxB hxu⟩
    · by_cases hyB : y ∈ B
      · by_cases hyu : y = u
        · exact Or.inl ⟨Or.inr hxB, Or.inl hyu⟩
        · exact absurd (hNoCross hadj.symm hyB hyu) hxB
      · exact Or.inl ⟨Or.inr hxB, Or.inr hyB⟩
  rw [hasDCC1_iff_of_subsingleton_inter hinter hsep]
  rintro (hA | hB)
  · have hA_eq : G'.induce A = G.induce A := by
      ext ⟨x, hx⟩ ⟨y, hy⟩; exact hAgree hx hy
    rw [hA_eq] at hA
    exact hG (HasDCC1.of_embedding (.induce A) hA)
  · let Hstar := SimpleGraph.join (⊤ : SimpleGraph Unit)
      (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V)))
    let eV := Fintype.equivFin V
    let f : ↥(B : Set V) → Unit ⊕ (Fin 1 ⊕ Fin (Fintype.card V)) := fun ⟨x, _⟩ ↦
      if x = u then Sum.inl ()
      else if x = a₀ then Sum.inr (Sum.inl 0)
      else Sum.inr (Sum.inr (eV x))
    have hf_inj : Function.Injective f := by
      rintro ⟨x, _⟩ ⟨y, _⟩ hxy
      dsimp only [f] at hxy
      by_cases hxu : x = u <;> by_cases hyu : y = u
      · exact Subtype.ext (hxu.trans hyu.symm)
      · simp only [hxu, ↓reduceIte, hyu] at hxy; split_ifs at hxy
      · simp only [hxu, ↓reduceIte, hyu] at hxy; split_ifs at hxy
      · by_cases hxa : x = a₀ <;> by_cases hya : y = a₀
        · exact Subtype.ext (hxa.trans hya.symm)
        · simp only [hyu, hxa, hya, hua₀.symm, ↓reduceIte] at hxy; cases hxy
        · simp only [hxu, hxa, hya, hua₀.symm, ↓reduceIte] at hxy; cases hxy
        · simp only [hxu, hyu, hxa, hya, ↓reduceIte, Sum.inr.injEq] at hxy
          exact Subtype.ext (eV.injective hxy)
    have hf_adj : ∀ {a b : ↥(B : Set V)},
        (G'.induce (B : Set V)).Adj a b → Hstar.Adj (f a) (f b) := by
      rintro ⟨x, hxB⟩ ⟨y, hyB⟩ hadj
      have hne : x ≠ y := G'.ne_of_adj hadj
      dsimp only [f]
      rcases hEdgesB hxB hyB hadj with rfl | rfl | rfl | rfl
      · simp only [↓reduceIte, hne.symm]
        split_ifs <;> simp [Hstar, SimpleGraph.join_adj_inl_inr]
      · by_cases hyu : y = u
        · simp only [hyu, ↓reduceIte, hua₀.symm, Hstar, SimpleGraph.join_adj_inr_inl]
        · simp only [hua₀.symm, hyu, hne.symm, ↓reduceIte, Hstar, SimpleGraph.join_adj_inr,
            completeBipartiteGraph_adj]
          simp
      · simp only [↓reduceIte, hne]
        split_ifs <;> simp [Hstar, SimpleGraph.join_adj_inr_inl]
      · by_cases hxu : x = u
        · simp only [hxu, ↓reduceIte, hua₀.symm, Hstar, SimpleGraph.join_adj_inl_inr]
        · simp only [hua₀.symm, hxu, hne, ↓reduceIte, Hstar, SimpleGraph.join_adj_inr,
            completeBipartiteGraph_adj]
          simp
    let φ : G'.induce (B : Set V) →g Hstar := ⟨f, hf_adj⟩
    obtain ⟨w₀, c, hc⟩ := hasDCC1_iff.mp hB
    exact not_hasDCC1_join_unit_star (Fintype.card V)
      (hasDCC1_iff.mpr ⟨φ w₀, c.map φ, hc.map_of_injective hf_inj⟩)

/-- Evaluates the symmetric edge-weight sum over the star edge set `{s(a, z) | z ∈ S}` when
`a ∉ S`. -/
lemma sum_sym2_edge_image {V : Type*} [DecidableEq V] (a : V) (S : Finset V) (ha : a ∉ S)
    (x : V → ℝ) :
    ∑ e ∈ S.image (fun z ↦ s(a, z)),
        Sym2.lift ⟨fun p q ↦ x p * x q, fun _ _ ↦ mul_comm _ _⟩ e =
      ∑ z ∈ S, x a * x z := by
  refine Finset.sum_image fun z₁ hz₁ z₂ hz₂ heq ↦ ?_
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
  rcases heq with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd (h ▸ hz₂) ha

/-- When every vertex in a nonempty set `S` has at most one neighbor inside `S` and weight
strictly less than `x u`, the edge-weight sum inside `G[S]` is strictly smaller than
`∑ z ∈ S, x u * x z`. -/
lemma two_mul_sum_edgeFinset_induce_lt_sum_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hSne : S.Nonempty) (x : V → ℝ)
    (u : V) (hxu : 0 < x u) (hx_pos : ∀ z ∈ S, 0 < x z) (hx_lt : ∀ z ∈ S, x z < x u)
    (hdeg : ∀ z ∈ S, degIn G S z ≤ 1) :
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ S),
        Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e <
      ∑ z ∈ S, x u * x z := by
  classical
  let H := G.induce (S : Set V)
  let xS : ↥(S : Set V) → ℝ := fun z ↦ x z.1
  let w : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩
  let ES := G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ S)
  have hquad := H.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset xS xS
  have hRHS :
      (∑ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun a b : ↥(S : Set V) ↦ xS a * xS b + xS b * xS a,
            fun _ _ ↦ add_comm _ _⟩ e) =
        2 * ∑ e ∈ ES, w e := by
    have hdouble :
        (∑ e ∈ H.edgeFinset,
            Sym2.lift ⟨fun a b : ↥(S : Set V) ↦ xS a * xS b + xS b * xS a,
              fun _ _ ↦ add_comm _ _⟩ e) =
          2 * ∑ e ∈ H.edgeFinset,
            Sym2.lift ⟨fun a b : ↥(S : Set V) ↦ x a.1 * x b.1,
              fun _ _ ↦ mul_comm _ _⟩ e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b
      simp only [Sym2.lift_mk, xS]; ring
    rw [hdouble]; congr 1
    refine Finset.sum_bij (fun e _ ↦ e.map Subtype.val) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
      fun e _ ↦ by induction e using Sym2.ind with | _ a b => simp [w]
    · induction e using Sym2.ind with | _ a b
      rw [Finset.mem_filter, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
      exact ⟨mem_edgeFinset.mp he, fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ a.2) (· ▸ b.2)⟩
    · induction e using Sym2.ind with | _ a b
      rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
      exact ⟨s(⟨a, he.2 a (Sym2.mem_mk_left a b)⟩, ⟨b, he.2 b (Sym2.mem_mk_right a b)⟩),
        mem_edgeFinset.mpr he.1, rfl⟩
  have hLHS : xS ⬝ᵥ (H.adjMatrix ℝ *ᵥ xS) < ∑ z ∈ S, x u * x z := by
    have hdot : xS ⬝ᵥ (H.adjMatrix ℝ *ᵥ xS) =
        ∑ z : ↥(S : Set V), x z.1 * ∑ y ∈ H.neighborFinset z, x y.1 := by
      simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply, xS]
    have hsum_eq : (∑ z : ↥(S : Set V), x z.1 * x u) = ∑ z ∈ S, x u * x z :=
      Finset.sum_bij (fun z _ ↦ z.1) (fun z _ ↦ z.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩) (fun z _ ↦ mul_comm _ _)
    rw [hdot, ← hsum_eq]
    have hne_univ : (Finset.univ : Finset ↥(S : Set V)).Nonempty :=
      ⟨⟨hSne.choose, hSne.choose_spec⟩, Finset.mem_univ _⟩
    refine Finset.sum_lt_sum_of_nonempty hne_univ fun z _ ↦ ?_
    refine mul_lt_mul_of_pos_left ?_ (hx_pos z.1 z.2)
    have hcard : (H.neighborFinset z).card ≤ 1 := by
      have hbij : (H.neighborFinset z).card = degIn G S z.1 := by
        rw [degIn_apply]
        refine Finset.card_bij (fun y _ ↦ y.1)
          (fun y hy ↦ Finset.mem_filter.mpr ⟨y.2, (H.mem_neighborFinset z y).mp hy⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦
            ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
              (H.mem_neighborFinset z _).mpr (Finset.mem_filter.mp hy).2, rfl⟩
      rw [hbij]; exact hdeg z.1 z.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact hxu
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      rw [hy, Finset.sum_singleton]; exact hx_lt y.1 y.2
  have hnonneg : 0 ≤ ∑ e ∈ ES, w e := Finset.sum_nonneg fun e he ↦ by
    induction e using Sym2.ind with | _ a b
    have hmem := (Finset.mem_filter.mp he).2
    exact mul_nonneg (hx_pos a (hmem a (Sym2.mem_mk_left a b))).le
      (hx_pos b (hmem b (Sym2.mem_mk_right a b))).le
  linarith

/-- Any entrywise positive vector on a nonempty finite type can be positively rescaled to unit
Euclidean norm. -/
lemma exists_unit_norm_of_pos {V : Type*} [Fintype V] [Nonempty V] {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) : ∃ c : ℝ, 0 < c ∧ (c • x) ⬝ᵥ (c • x) = 1 := by
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    rw [dotProduct]
    exact lt_of_lt_of_le (mul_pos (hx_pos i₀) (hx_pos i₀))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hx_pos i).le (hx_pos i).le)
        (Finset.mem_univ i₀))
  let c : ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹
  refine ⟨c, inv_pos.mpr (Real.sqrt_pos.mpr hxx), ?_⟩
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hsq : Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x) = x ⬝ᵥ x := Real.mul_self_sqrt hxx.le
  dsimp only [c]
  field_simp [hxx.ne']
  rw [sq, hsq]

end Helpers

/-! ### 2. Claims 4.11–4.13: Path Intersection, `Y₂' = ∅`, and Degree `2` on `Y_H` -/

section Claims411To413

/-- **Claim 4.11**: when `partX0 G X = ∅`, any path from `w ∈ Y` to `u` where
`w` is adjacent to `v ∈ X \ X₀` meets the connected component `compX G X v` of `G[X]`. -/
theorem path_meets_compX_of_partX0_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) {u w v : V}
    (hX0 : partX0 G (G.neighborFinset u) = ∅)
    (hw : w ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hvX : v ∈ G.neighborFinset u) (hv_not0 : v ∉ partX0 G (G.neighborFinset u))
    (hvw : G.Adj v w) {P : G.Walk w u} (hP : P.IsPath) :
    ∃ z ∈ compX G (G.neighborFinset u) v, z ∈ P.support := by
  let X := G.neighborFinset u
  suffices h : ∀ (n : ℕ) (P : G.Walk w u), P.length = n → P.IsPath →
      (∀ z ∈ compX G X v, z ∉ P.support) → False by
    by_contra hno
    push Not at hno
    exact h P.length P rfl hP hno
  intro n
  induction n using Nat.strong_induction_on with | ind n ih
  intro P hlen hP havoid
  have hwu : w ≠ u := ne_u_of_mem_Y hw
  have h2len : 2 ≤ P.length := by
    have hpos : 1 ≤ P.length := Nat.pos_of_ne_zero fun h0 ↦ hwu (Walk.eq_of_length_eq_zero h0)
    by_contra! hlt
    have h1 : P.length = 1 := by omega
    have hadj : G.Adj (P.getVert 0) (P.getVert 1) := P.adj_getVert_succ (by omega)
    rw [Walk.getVert_zero, ← h1, Walk.getVert_length] at hadj
    exact (Finset.mem_sdiff.mp hw).2
      (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr hadj.symm))
  let v₁ := P.getVert (P.length - 1)
  have hv₁_adj_u : G.Adj v₁ u := by
    simpa [v₁, show P.length - 1 + 1 = P.length by omega] using
      P.adj_getVert_succ (show P.length - 1 < P.length by omega)
  have hv₁X : v₁ ∈ X := (G.mem_neighborFinset u v₁).mpr hv₁_adj_u.symm
  have hv₁_mem : v₁ ∈ P.support := P.getVert_mem_support (P.length - 1)
  have hv₁_not0 : v₁ ∉ partX0 G X := fun hm ↦ (hX0 ▸ Finset.notMem_empty v₁) hm
  have hv₁_deg : 0 < degIn G X v₁ :=
    Nat.pos_of_ne_zero fun h0 ↦ hv₁_not0 (mem_partX0_iff.mpr ⟨hv₁X, h0⟩)
  obtain ⟨v₁', hv₁'X, hv₁v₁'⟩ := degIn_pos_iff.mp hv₁_deg
  have huv₁' : G.Adj u v₁' := (G.mem_neighborFinset u v₁').mp hv₁'X
  by_cases hv₁'_sup : v₁' ∈ P.support
  · obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv₁'_sup
    have hi_ne_len : i ≠ P.length := fun h ↦ huv₁'.ne (P.getVert_length ▸ h ▸ hi_eq)
    have hi_ne_pen : i ≠ P.length - 1 := fun h ↦ hv₁v₁'.ne' (by rw [← hi_eq, h])
    have hi_lt : i < P.length - 1 := by omega
    let p₀ := P.take i
    have hu_not_p₀ : u ∉ p₀.support := fun hu ↦ by
      obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      rw [Walk.take_length] at hj_le
      have hj_eq' : P.getVert j = u := by
        rwa [Walk.take_getVert, Nat.min_eq_right (by omega : j ≤ i)] at hj_eq
      have := hP.getVert_injOn (by simp; omega) (by simp) (hj_eq'.trans P.getVert_length.symm)
      omega
    let Q : G.Walk w u := p₀.concat (hi_eq.symm ▸ huv₁'.symm)
    have hQ_len : Q.length < n := by
      rw [← hlen]; simp only [Q, p₀, Walk.concat_eq_append, Walk.length_append, Walk.length_cons,
        Walk.length_nil, Walk.take_length]; omega
    have hQ_path : Q.IsPath := (Walk.isPath_concat _).mpr ⟨hP.take i, hu_not_p₀⟩
    have hQ_avoid : ∀ z ∈ compX G X v, z ∉ Q.support := fun z hz hzm ↦ by
      simp only [Q, Walk.support_concat, List.mem_append, List.mem_singleton] at hzm
      rcases hzm with hzm' | hzu
      · exact havoid z hz ((P.isSubwalk_take i).support_subset hzm')
      · have hzX := (mem_compX_iff.mp hz).1
        rw [hzu] at hzX
        exact G.notMem_neighborFinset_self u hzX
    exact ih Q.length hQ_len Q rfl hQ_path hQ_avoid
  · have hv_deg : 0 < degIn G X v :=
      Nat.pos_of_ne_zero fun h0 ↦ hv_not0 (mem_partX0_iff.mpr ⟨hvX, h0⟩)
    obtain ⟨v', hv'X, hvv'⟩ := degIn_pos_iff.mp hv_deg
    have huv := (G.mem_neighborFinset u v).mp hvX
    have huv' := (G.mem_neighborFinset u v').mp hv'X
    have hv_c : v ∈ compX G X v := mem_compX_self hvX
    have hv'_c : v' ∈ compX G X v := mem_compX_of_adj hv_c hv'X hvv'
    have hv₁_nc : v₁ ∉ compX G X v := fun h ↦ havoid v₁ h hv₁_mem
    have hv₁'_nc : v₁' ∉ compX G X v := fun h ↦
      hv₁_nc (mem_compX_of_adj h hv₁X hv₁v₁'.symm)
    let P₀ : G.Walk w v₁ := P.take (P.length - 1)
    have hP₀_len : P₀.length = P.length - 1 := by simp [P₀, Walk.take_length]
    have hu_not_P₀ : u ∉ P₀.support := fun hu ↦ by
      obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      rw [hP₀_len] at hj_le
      have hj_eq' : P.getVert j = u := by
        rwa [Walk.take_getVert, Nat.min_eq_right (by omega : j ≤ P.length - 1)] at hj_eq
      have := hP.getVert_injOn (by simp; omega) (by simp) (hj_eq'.trans P.getVert_length.symm)
      omega
    have hv₁'_not_P₀ : v₁' ∉ P₀.support :=
      fun h ↦ hv₁'_sup ((P.isSubwalk_take (P.length - 1)).support_subset h)
    let P₁ : G.Walk w v₁' := P₀.concat hv₁v₁'
    have hP₁_path : P₁.IsPath := (Walk.isPath_concat _).mpr ⟨hP.take _, hv₁'_not_P₀⟩
    have hP₁_sub : ∀ z ∈ P₁.support, z ∈ P₀.support ∨ z = v₁' := fun z hz ↦ by
      simp only [P₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      exact hz
    have hu_not_P₁ : u ∉ P₁.support := fun hm ↦
      (hP₁_sub u hm).elim hu_not_P₀ (fun h ↦ huv₁'.ne h)
    have hv_not_P₁ : v ∉ P₁.support := fun hm ↦ (hP₁_sub v hm).elim
      (fun h ↦ havoid v hv_c ((P.isSubwalk_take (P.length - 1)).support_subset h))
      (fun h ↦ hv₁'_nc (h ▸ hv_c))
    have hv'_not_P₁ : v' ∉ P₁.support := fun hm ↦ (hP₁_sub v' hm).elim
      (fun h ↦ havoid v' hv'_c ((P.isSubwalk_take (P.length - 1)).support_subset h))
      (fun h ↦ hv₁'_nc (h ▸ hv'_c))
    let q : G.Walk u v₁' := .cons huv' (.cons hvv'.symm (.cons hvw P₁))
    have hq_path : q.IsPath := (Walk.cons_isPath_iff _ _).mpr
      ⟨(Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hP₁_path, hv_not_P₁⟩,
        fun hm ↦ (List.mem_cons.mp hm).elim hvv'.ne.symm hv'_not_P₁⟩,
        fun hm ↦ (List.mem_cons.mp hm).elim huv'.ne
          fun hm' ↦ (List.mem_cons.mp hm').elim huv.ne hu_not_P₁⟩
    have hv₁_in_q : v₁ ∈ q.support :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (Walk.support_subset_support_concat P₀ hv₁v₁' (Walk.end_mem_support P₀))))
    have hv₁'_in_q : v₁' ∈ q.support :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (Walk.end_mem_support P₁)))
    have hnd : [v', v, v₁, v₁'].Nodup := nodup_four_of
      ⟨hvv'.ne.symm, fun h ↦ hv₁_nc (h ▸ hv'_c), fun h ↦ hv₁'_nc (h ▸ hv'_c)⟩
      ⟨fun h ↦ hv₁_nc (h ▸ hv_c), fun h ↦ hv₁'_nc (h ▸ hv_c)⟩ hv₁v₁'.ne
    exact hDCC1 (hasDCC1_of_isPath_four hq_path
      (by dsimp only [q]; simp only [Walk.length_cons]; omega)
      huv₁'.symm u List.mem_cons_self hnd
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      hv₁_in_q hv₁'_in_q huv' huv hv₁_adj_u.symm huv₁')

/-- **Claim 4.12**: when `partX0 G X = ∅` and no vertex other than `u` is a cut
vertex, `partY2Prime G X Y = ∅`. -/
theorem partY2Prime_eq_empty_of_partX0_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) (hX0 : partX0 G (G.neighborFinset u) = ∅) :
    partY2Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅ := by
  let X := G.neighborFinset u
  let Y := Finset.univ \ insert u X
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw2p
  obtain ⟨hwY, v, hvC, hvw⟩ := mem_partY2Prime_iff.mp hw2p
  have hv2 := mem_partX2Center_iff.mp hvC
  have hvX : v ∈ X := (mem_partX2_iff.mp hv2.1).1
  have hv_not0 : v ∉ partX0 G X := (mem_partX2_iff.mp hv2.1).2.1
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvX
  obtain ⟨P, hP, hv_not_P⟩ := exists_path_avoiding_of_not_isCutVertex hconn
    (hcut v huv.ne.symm) hvw.ne.symm huv.ne
  obtain ⟨z, hz_comp, hz_P⟩ :=
    path_meets_compX_of_partX0_empty hDCC1 hX0 hwY hvX hv_not0 hvw hP
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  rw [compX_eq_insert_of_mem_partX2Center hP4 hvC] at hz_comp
  have hz_filt : z ∈ X.filter (G.Adj v) :=
    (Finset.mem_insert.mp hz_comp).elim (fun h ↦ absurd (h ▸ hz_P) hv_not_P) id
  have hhit : ∃ a ∈ X.filter (G.Adj v), a ∈ P.support := ⟨z, hz_filt, hz_P⟩
  obtain ⟨vStar, p', hvStar_f, hp', _, hu_not_p', hp'_sub, hp'_uniq⟩ :=
    exists_prefix_first_mem_of_isPath hP (X.filter (G.Adj v))
      (fun h ↦ ne_of_mem_X_mem_Y (Finset.filter_subset _ _ h) hwY rfl)
      (fun h ↦ G.notMem_neighborFinset_self u (Finset.filter_subset _ _ h)) hhit
  obtain ⟨hvStarX, hvvStar⟩ := Finset.mem_filter.mp hvStar_f
  have huvStar : G.Adj u vStar := (G.mem_neighborFinset u vStar).mp hvStarX
  have he_pos : 0 < ((X.filter (G.Adj v)).erase vStar).card := by
    have hdeg2 : 2 ≤ (X.filter (G.Adj v)).card := by
      have h2 := hv2.2
      rw [← degIn_apply]
      exact h2
    rw [Finset.card_erase_of_mem hvStar_f]; omega
  obtain ⟨v', hv'e⟩ := Finset.card_pos.mp he_pos
  obtain ⟨hv'vStar, hv'f⟩ := Finset.mem_erase.mp hv'e
  obtain ⟨hv'X, hvv'⟩ := Finset.mem_filter.mp hv'f
  have huv' : G.Adj u v' := (G.mem_neighborFinset u v').mp hv'X
  have hv'_not_p' : v' ∉ p'.support := fun hm ↦ hv'vStar (hp'_uniq v' hm hv'f)
  have hv_not_p' : v ∉ p'.support := fun hm ↦ hv_not_P (hp'_sub v hm)
  let q : G.Walk u vStar := .cons huv' (.cons hvv'.symm (.cons hvw p'))
  have hq_path : q.IsPath := (Walk.cons_isPath_iff _ _).mpr
    ⟨(Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hp', hv_not_p'⟩,
      fun hm ↦ (List.mem_cons.mp hm).elim hvv'.ne.symm hv'_not_p'⟩,
      fun hm ↦ (List.mem_cons.mp hm).elim huv'.ne
        fun hm' ↦ (List.mem_cons.mp hm').elim huv.ne hu_not_p'⟩
  have hnd : [u, v', w, vStar].Nodup := nodup_four_of
    ⟨huv'.ne, (ne_u_of_mem_Y hwY).symm, huvStar.ne⟩
    ⟨ne_of_mem_X_mem_Y hv'X hwY, hv'vStar⟩
    (ne_of_mem_X_mem_Y hvStarX hwY).symm
  exact hDCC1 (hasDCC1_of_isPath_four hq_path
    (by dsimp only [q]; simp only [Walk.length_cons]; omega)
    huvStar.symm v
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hnd
    List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (Walk.start_mem_support p'))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (Walk.end_mem_support p'))))
    huv.symm hvv' hvw hvvStar)

/-- Partition cardinality inequality under `partX0 G X = ∅`: `partY2Prime = ∅`, `partY0Prime = ∅`,
every `w ∈ Y₁ ∪ Y₂` has `1` or `2` neighbors in `X`, and
`|X₁| + 2|X₂'| + 3|Y₀| + 2|S₁| + |S₂| ≤ 6`. -/
theorem part_ineq_of_partX0_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hxu : 0 < x u)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0 : partX0 G (G.neighborFinset u) = ∅) :
    let X := G.neighborFinset u
    let Y := Finset.univ \ insert u X
    let S := partY1 G X Y ∪ partY2 G X Y
    let S₁ := S.filter fun w ↦ degIn G X w = 1
    let S₂ := S.filter fun w ↦ degIn G X w = 2
    partY2Prime G X Y = ∅ ∧ partY0Prime G X Y = ∅ ∧
      (∀ w ∈ S, degIn G X w = 1 ∨ degIn G X w = 2) ∧
      S₁ ∪ S₂ = S ∧ Disjoint S₁ S₂ ∧
      (partX1 G X).card + 2 * (partX2Center G X).card + 3 * (partY0 G X Y).card +
        2 * S₁.card + S₂.card ≤ 6 := by
  intro X Y S S₁ S₂
  have hY2p : partY2Prime G X Y = ∅ := partY2Prime_eq_empty_of_partX0_empty hDCC1 hconn hcut hX0
  have hX0_card : (partX0 G X).card = 0 := by rw [show partX0 G X = ∅ from hX0, Finset.card_empty]
  have hX0s : partX0Star G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
    (hX0 ▸ Finset.notMem_empty v) (mem_partX0Star_iff.mp hv).1
  have hX0p : partX0Prime G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
    (hX0 ▸ Finset.notMem_empty v) (partX0Prime_subset_partX0 hv)
  have hY0p : partY0Prime G X Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
    obtain ⟨_, v, hv, _⟩ := mem_partY0Prime_iff_adj_partX0Prime.mp hw
    exact (hX0p ▸ Finset.notMem_empty v) hv
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hdegS : ∀ w ∈ S, degIn G X w = 1 ∨ degIn G X w = 2 := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · obtain ⟨hwY, v, hv1, hvw⟩ := mem_partY1_iff.mp hw1
      obtain ⟨v', ⟨hv'X, hvv'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv1
      have hsub := filter_adj_sdiff_subset_partX0_of_mem_partX1 hDCC1 hv1
        (mem_partX1_of_mem_partX1_adj hv1 hv'X hvv').1 hvv' hwY hvw
      rw [show partX0 G (G.neighborFinset u) = ∅ from hX0, Finset.subset_empty,
        Finset.sdiff_eq_empty_iff_subset] at hsub
      have hle2 : degIn G X w ≤ 2 := by
        rw [degIn_apply]; exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hpos : 0 < degIn G X w :=
        degIn_pos_iff.mpr ⟨v, (mem_partX1_iff.mp hv1).1, hvw.symm⟩
      omega
    · obtain ⟨hwY, v, hvP2, hvw⟩ := mem_partY2_iff.mp hw2
      obtain ⟨c, hcC, v', hvP2', hne, _, hfc, _, _⟩ :=
        exists_other_pendant_of_mem_partX2PendantTwo hP4 hvP2
      have hvc := (Finset.mem_filter.mp (hfc ▸ Finset.mem_insert_self v {v'})).2.symm
      have hv'c := (Finset.mem_filter.mp
        (hfc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))).2.symm
      have hsub := filter_adj_subset_of_mem_partX2PendantTwo hDCC1 hvP2 hvP2' hne
        ⟨c, hcC, hvc, hv'c⟩ hwY hvw
      have hle2 : degIn G X w ≤ 2 := by
        rw [degIn_apply]; exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hpos : 0 < degIn G X w := degIn_pos_iff.mpr
        ⟨v, (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hvP2).1).1, hvw.symm⟩
      omega
  have hS_union : S₁ ∪ S₂ = S := by
    ext w; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hw ↦ (hdegS w hw).imp (⟨hw, ·⟩) (⟨hw, ·⟩)⟩
  have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hS_card : S.card = S₁.card + S₂.card := by
    rw [← hS_union, Finset.card_union_of_disjoint hS_disj]
  have hY_eq : partY0 G X Y ∪ S = Y := by
    have hu := partY_union_eq G X Y
    rw [hY0p, hY2p, Finset.union_empty, Finset.union_empty, Finset.union_assoc] at hu
    exact hu
  have hY_disj : Disjoint (partY0 G X Y) S := by
    obtain ⟨_, d01, _, d02, _, _, _, _, _, _⟩ := disjoint_partY_five hDCC1 u
    exact Finset.disjoint_union_right.mpr ⟨d01, d02⟩
  have hY0_zero : ∀ w ∈ partY0 G X Y, degIn G X w = 0 := fun w hw0 ↦ by
    obtain ⟨hwY, hnot1, hnot2, hnot2p, _⟩ := mem_partY0_iff.mp hw0
    rw [degIn_eq_zero_iff]; intro v hvX hvw
    have hvmem := partX_union_eq G X ▸ hvX
    simp only [Finset.mem_union] at hvmem
    rcases hvmem with ((hv0 | hv1) | hv2) | hv3
    · exact (hX0 ▸ Finset.notMem_empty v) hv0
    · exact hnot1 (mem_partY1_iff.mpr ⟨hwY, v, hv1, hvw.symm⟩)
    · by_cases hvC : v ∈ partX2Center G X
      · exact hnot2p (mem_partY2Prime_iff.mpr ⟨hwY, v, hvC, hvw.symm⟩)
      · by_cases hvP2 : v ∈ partX2PendantTwo G X
        · exact hnot2 (mem_partY2_iff.mpr ⟨hwY, v, hvP2, hvw.symm⟩)
        · exact absurd hvw.symm (degIn_eq_zero_iff.mp
            (degIn_partY_eq_zero_of_mem_partX2_sdiff hDCC1 hconn hcut
              (Finset.mem_sdiff.mpr ⟨hv2, Finset.mem_union.not.mpr (not_or.mpr ⟨hvC, hvP2⟩)⟩))
            w hwY)
    · exact absurd hvw.symm
        (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX3 hDCC1 hconn hcut hv3) w hwY)
  have hcross : crossEdgeCount G X Y = S₁.card + 2 * S₂.card := by
    rw [crossEdgeCount_eq_sum_degIn_right, ← hY_eq, Finset.sum_union hY_disj,
      Finset.sum_eq_zero hY0_zero, zero_add, ← hS_union, Finset.sum_union hS_disj]
    have s1 : ∑ w ∈ S₁, degIn G X w = S₁.card :=
      (Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_one])
    have s2 : ∑ w ∈ S₂, degIn G X w = 2 * S₂.card :=
      (Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2).trans
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    rw [s1, s2]
  have hY_decomp : Y.card = (partY0 G X Y).card + S₁.card + S₂.card := by
    conv_lhs => rw [← hY_eq]
    rw [Finset.card_union_of_disjoint hY_disj, hS_card]; omega
  have hX_decomp :
      X.card = (partX1 G X).card + (partX2 G X).card + (partX3 G X).card := by
    rw [card_eq_sum_card_partX G X, hX0_card, zero_add]
  have hn : Fintype.card V = 1 + X.card + Y.card := by
    have hdisj : Disjoint (insert u X) Y := Finset.disjoint_sdiff
    have hunion : insert u X ∪ Y = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u : u ∉ X),
      Finset.card_univ] at hcard
    change (X.card + 1) + Y.card = Fintype.card V at hcard
    omega
  have heX : 2 * inducedEdgeCount G X = (partX1 G X).card + 2 * (partX2 G X).card -
      2 * (partX2Center G X).card + 2 * (partX3 G X).card := by
    obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X
    rw [inducedEdgeCount_eq_card_edgeFinset_induce, card_edgeFinset_induce_eq_partX hP4,
      hm, Nat.mul_div_cancel_left _ (by omega)]
    have hX2_le := three_mul_card_partX2Center_le_card_partX2 hP4
    change 3 * (partX2Center G X).card ≤ (partX2 G X).card at hX2_le
    change 2 * (m + ((partX2 G X).card - (partX2Center G X).card) + (partX3 G X).card) = _
    omega
  have hX2_le := three_mul_card_partX2Center_le_card_partX2 hP4
  change 3 * (partX2Center G X).card ≤ (partX2 G X).card at hX2_le
  have hspec_bd : 3 * (Fintype.card V - 3) ≤
      X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y :=
    three_mul_sub_three_le_neighborhood_bound h5 hspec hx_eig hxu hx_max
  refine ⟨hY2p, hY0p, hdegS, hS_union, hS_disj, by omega⟩

/-- Decomposes the `G[X]`-component of `v₁ ∈ partX1 G X ∪ partX2PendantTwo G X` as either a `K₂`
component `{v₁, v₂}` or a `K₁,₂` component `{v₀, v₁, v₂}` centered at `v₀ ∈ partX2Center G X`. -/
theorem exists_component_of_mem_partX1_or_partX2PendantTwo {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} (hP4 : IsP4FreeOn G X) {v₁ : V}
    (hv₁ : v₁ ∈ partX1 G X ∨ v₁ ∈ partX2PendantTwo G X) :
    (v₁ ∈ partX1 G X ∧ ∃ v₂ ∈ partX1 G X, v₁ ≠ v₂ ∧ G.Adj v₁ v₂ ∧
      compX G X v₁ = {v₁, v₂}) ∨
    (v₁ ∈ partX2PendantTwo G X ∧ ∃ v₀ ∈ partX2Center G X, ∃ v₂ ∈ partX2PendantTwo G X,
      v₁ ≠ v₂ ∧ v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧
      X.filter (G.Adj v₀) = {v₁, v₂} ∧ compX G X v₁ = {v₀, v₁, v₂}) := by
  rcases hv₁ with hv₁1 | hv₁2
  · obtain ⟨v₂, ⟨hv₂X, h12⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv₁1
    obtain ⟨hv₂1, _, _⟩ := mem_partX1_of_mem_partX1_adj hv₁1 hv₂X h12
    exact Or.inl ⟨hv₁1, v₂, hv₂1, h12.ne, h12, compX_eq_pair_of_mem_partX1 hv₁1 hv₂X h12⟩
  · obtain ⟨v₀, hv₀C, v₂, hv₂P2, hv21, _, hfc, _, _⟩ :=
      exists_other_pendant_of_mem_partX2PendantTwo hP4 hv₁2
    have hv₁X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hv₁2).1).1
    have h01 := (Finset.mem_filter.mp (hfc ▸ Finset.mem_insert_self v₁ {v₂})).2
    have h02 := (Finset.mem_filter.mp
      (hfc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))).2
    exact Or.inr ⟨hv₁2, v₀, hv₀C, v₂, hv₂P2, hv21.symm, h01.ne, h02.ne, h01, h02, hfc,
      compX_eq_triple_of_mem_partX2PendantTwo hP4 hv₀C hv₁X h01 hfc⟩

private lemma hasDCC1_of_two_nbr_path {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u z z' va vb b : V} {p' : G.Walk z' va}
    (hp' : p'.IsPath) (hp'_len : 1 ≤ p'.length)
    (hu_not_p' : u ∉ p'.support) (hz_not_p' : z ∉ p'.support)
    (hvb_not_p' : vb ∉ p'.support)
    (hb_sup : b ∈ p'.support) (hb_ne_u : b ≠ u) (hb_ne_z : b ≠ z) (hb_ne_vb : b ≠ vb)
    (hzY : z ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hzz' : G.Adj z z') (hvaX : va ∈ G.neighborFinset u) (hvbX : vb ∈ G.neighborFinset u)
    (hva_z : G.Adj va z) (hvb_z : G.Adj vb z) (h_vab : G.Adj va b)
    (hpair : G.Adj va vb ∨
      ∃ v₀ ∈ G.neighborFinset u, v₀ ∉ p'.support ∧ b ≠ v₀ ∧ G.Adj v₀ va ∧ G.Adj v₀ vb) :
    HasDCC1 G := by
  have huva := (G.mem_neighborFinset u va).mp hvaX
  have huvb := (G.mem_neighborFinset u vb).mp hvbX
  rcases hpair with hvab_adj | ⟨v₀, hv₀X, hv₀_not_p', hb_ne_v₀, hv₀_va, hv₀_vb⟩
  · let q : G.Walk u va := .cons huvb (.cons hvb_z (.cons hzz' p'))
    have hq_path : q.IsPath := (Walk.cons_isPath_iff _ _).mpr
      ⟨(Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hp', hz_not_p'⟩,
        fun hm ↦ (List.mem_cons.mp hm).elim hvb_z.ne hvb_not_p'⟩,
        fun hm ↦ (List.mem_cons.mp hm).elim huvb.ne fun hm' ↦
          (List.mem_cons.mp hm').elim (ne_u_of_mem_Y hzY).symm hu_not_p'⟩
    have hnd : [u, vb, z, b].Nodup := nodup_four_of
      ⟨huvb.ne, (ne_u_of_mem_Y hzY).symm, hb_ne_u.symm⟩
      ⟨ne_of_mem_X_mem_Y hvbX hzY, hb_ne_vb.symm⟩ hb_ne_z.symm
    exact hasDCC1_of_isPath_four hq_path
      (by dsimp only [q]; simp only [Walk.length_cons]; omega) huva.symm va
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (Walk.end_mem_support p'))))
      hnd List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb_sup)))
      huva.symm hvab_adj hva_z h_vab
  · have huv₀ := (G.mem_neighborFinset u v₀).mp hv₀X
    let q : G.Walk u va := .cons huv₀ (.cons hv₀_vb (.cons hvb_z (.cons hzz' p')))
    have hq_path : q.IsPath := (Walk.cons_isPath_iff _ _).mpr
      ⟨(Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr
        ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hp', hz_not_p'⟩,
          fun hm ↦ (List.mem_cons.mp hm).elim hvb_z.ne hvb_not_p'⟩,
        fun hm ↦ (List.mem_cons.mp hm).elim hv₀_vb.ne fun hm' ↦
          (List.mem_cons.mp hm').elim (ne_of_mem_X_mem_Y hv₀X hzY) hv₀_not_p'⟩,
        fun hm ↦ (List.mem_cons.mp hm).elim huv₀.ne fun hm' ↦
          (List.mem_cons.mp hm').elim huvb.ne fun hm'' ↦
            (List.mem_cons.mp hm'').elim (ne_u_of_mem_Y hzY).symm hu_not_p'⟩
    have hnd : [u, v₀, z, b].Nodup := nodup_four_of
      ⟨huv₀.ne, (ne_u_of_mem_Y hzY).symm, hb_ne_u.symm⟩
      ⟨ne_of_mem_X_mem_Y hv₀X hzY, hb_ne_v₀.symm⟩ hb_ne_z.symm
    exact hasDCC1_of_isPath_four hq_path
      (by dsimp only [q]; simp only [Walk.length_cons]; omega) huva.symm va
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (Walk.end_mem_support p')))))
      hnd List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hb_sup))))
      huva.symm hv₀_va.symm hva_z h_vab

private lemma degIn_partY_eq_zero_of_degIn_X_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v ≠ u, ¬ IsCutVertex G v) (hX0 : partX0 G (G.neighborFinset u) = ∅)
    (hY2p : partY2Prime G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    {v₁ v₂ z : V} (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u) ∨
      v₁ ∈ partX2PendantTwo G (G.neighborFinset u)) (hv12 : v₁ ≠ v₂)
    (hcomp_pair : (v₁ ∈ partX1 G (G.neighborFinset u) ∧ v₂ ∈ partX1 G (G.neighborFinset u) ∧
      G.Adj v₁ v₂ ∧ compX G (G.neighborFinset u) v₁ = {v₁, v₂}) ∨
      (∃ v₀ ∈ partX2Center G (G.neighborFinset u),
        v₁ ∈ partX2PendantTwo G (G.neighborFinset u) ∧
        v₂ ∈ partX2PendantTwo G (G.neighborFinset u) ∧ v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧
        G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧
        (G.neighborFinset u).filter (G.Adj v₀) = {v₁, v₂} ∧
        compX G (G.neighborFinset u) v₁ = {v₀, v₁, v₂}))
    (hzY : z ∈ Finset.univ \ insert u (G.neighborFinset u))
    (hv₁z : G.Adj v₁ z) (hv₂z : G.Adj v₂ z) :
    degIn G (Finset.univ \ insert u (G.neighborFinset u)) z = 0 := by
  let X := G.neighborFinset u
  let Y := Finset.univ \ insert u X
  have hv₁X : v₁ ∈ X := hv₁.elim (fun h ↦ (mem_partX1_iff.mp h).1)
    (fun h ↦ (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp h).1).1)
  have hv₂X : v₂ ∈ X := hcomp_pair.elim (fun h ↦ (mem_partX1_iff.mp h.2.1).1)
    (fun ⟨_, _, _, hv₂P2, _⟩ ↦ (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hv₂P2).1).1)
  have hv₁_not0 : v₁ ∉ partX0 G X := hv₁.elim
    (fun h ↦ fun h0 ↦ by
      have h1 := (mem_partX1_iff.mp h).2.1
      have h0' := (mem_partX0_iff.mp h0).2
      change degIn G X v₁ = 1 at h1; omega)
    (fun h ↦ (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp h).1).2.1)
  rw [degIn_eq_zero_iff]; intro z' hz'Y hzz'
  obtain ⟨P, hP, hz_not_P⟩ := exists_path_avoiding_of_not_isCutVertex hconn
    (hcut z (ne_u_of_mem_Y hzY)) hzz'.ne.symm (ne_u_of_mem_Y hzY).symm
  have hQ : (Walk.cons hzz' P).IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hP, hz_not_P⟩
  obtain ⟨a, ha_comp, ha_Q⟩ :=
    path_meets_compX_of_partX0_empty hDCC1 hX0 hzY hv₁X hv₁_not0 hv₁z hQ
  have ha_P : a ∈ P.support := by
    rcases List.mem_cons.mp ha_Q with rfl | haP
    · exact absurd (mem_compX_iff.mp ha_comp).1 (fun h ↦ ne_of_mem_X_mem_Y h hzY rfl)
    · exact haP
  obtain ⟨aStar, p', haStar_c, hp', hp'_len, hu_not_p', hp'_sub, hp'_uniq⟩ :=
    exists_prefix_first_mem_of_isPath hP (compX G X v₁)
      (fun h ↦ ne_of_mem_X_mem_Y (mem_compX_iff.mp h).1 hz'Y rfl)
      (fun h ↦ G.notMem_neighborFinset_self u (mem_compX_iff.mp h).1) ⟨a, ha_comp, ha_P⟩
  let b := p'.getVert (p'.length - 1)
  have hb_sup : b ∈ p'.support := p'.getVert_mem_support (p'.length - 1)
  have hb_adj_aStar : G.Adj aStar b := by
    have := p'.adj_getVert_succ (show p'.length - 1 < p'.length by omega)
    rw [show p'.length - 1 + 1 = p'.length by omega, Walk.getVert_length] at this
    exact this.symm
  have hb_ne_aStar : b ≠ aStar := hb_adj_aStar.ne.symm
  have hb_nc : b ∉ compX G X v₁ := fun hm ↦ hb_ne_aStar (hp'_uniq b hb_sup hm)
  have hb_ne_u : b ≠ u := fun h ↦ hu_not_p' (h ▸ hb_sup)
  have hb_ne_z : b ≠ z := fun h ↦ hz_not_P (hp'_sub z (h ▸ hb_sup))
  have hz_not_p' : z ∉ p'.support := fun hm ↦ hz_not_P (hp'_sub z hm)
  have kill_va_vb : ∀ {va vb : V}, va ∈ X → vb ∈ X → va ∈ ({v₁, v₂} : Finset V) →
      vb ∈ ({v₁, v₂} : Finset V) → va ≠ vb → G.Adj va z → G.Adj vb z → aStar = va → False := by
    intro va vb hvaX hvbX hva12 hvb12 hvab hva_z hvb_z haStar_eq
    have hb_adj_va : G.Adj va b := haStar_eq ▸ hb_adj_aStar
    let p'' : G.Walk z' va := p'.copy rfl haStar_eq
    have hp'' : p''.IsPath := (Walk.isPath_copy p' rfl haStar_eq).mpr hp'
    have hp''_len : 1 ≤ p''.length := by rw [Walk.length_copy]; exact hp'_len
    have hu_not_p'' : u ∉ p''.support := by rw [Walk.support_copy]; exact hu_not_p'
    have hz_not_p'' : z ∉ p''.support := by rw [Walk.support_copy]; exact hz_not_p'
    have hb_sup'' : b ∈ p''.support := by rw [Walk.support_copy]; exact hb_sup
    rcases hcomp_pair with ⟨_, _, h12, hcomp_eq⟩ |
        ⟨v₀, hv₀C, _, _, hv01, hv02, h01, h02, _, hcomp_eq⟩
    · have hvb_c : vb ∈ compX G X v₁ := hcomp_eq ▸ hvb12
      have hvb_not_p'' : vb ∉ p''.support := fun hm ↦ hvab.symm (haStar_eq ▸ hp'_uniq vb
        (by rw [Walk.support_copy] at hm; exact hm) hvb_c)
      have hvab_adj : G.Adj va vb := by
        rcases Finset.mem_insert.mp hva12 with rfl | h' <;>
          rcases Finset.mem_insert.mp hvb12 with rfl | h''
        · exact absurd rfl hvab
        · rw [Finset.mem_singleton.mp h'']; exact h12
        · rw [Finset.mem_singleton.mp h']; exact h12.symm
        · exact absurd
            ((Finset.mem_singleton.mp h').trans (Finset.mem_singleton.mp h'').symm) hvab
      exact hDCC1 (hasDCC1_of_two_nbr_path hp'' hp''_len hu_not_p'' hz_not_p''
        hvb_not_p'' hb_sup'' hb_ne_u hb_ne_z (fun h ↦ hb_nc (h ▸ hvb_c)) hzY hzz' hvaX hvbX
        hva_z hvb_z hb_adj_va (Or.inl hvab_adj))
    · have hv₀X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hv₀C).1).1
      have hvb_c : vb ∈ compX G X v₁ := hcomp_eq ▸ Finset.mem_insert_of_mem hvb12
      have hvb_not_p'' : vb ∉ p''.support := fun hm ↦ hvab.symm (haStar_eq ▸ hp'_uniq vb
        (by rw [Walk.support_copy] at hm; exact hm) hvb_c)
      have hv₀_not_p'' : v₀ ∉ p''.support := fun hm ↦ by
        rw [Walk.support_copy] at hm
        have hv₀_c : v₀ ∈ compX G X v₁ := hcomp_eq ▸ Finset.mem_insert_self v₀ _
        have heq := haStar_eq ▸ hp'_uniq v₀ hm hv₀_c
        rcases Finset.mem_insert.mp hva12 with rfl | h2
        · exact hv01 heq
        · rw [Finset.mem_singleton.mp h2] at heq; exact hv02 heq
      have hv₀_va : G.Adj v₀ va := by
        rcases Finset.mem_insert.mp hva12 with rfl | h2
        · exact h01
        · rw [Finset.mem_singleton.mp h2]; exact h02
      have hv₀_vb : G.Adj v₀ vb := by
        rcases Finset.mem_insert.mp hvb12 with rfl | h2
        · exact h01
        · rw [Finset.mem_singleton.mp h2]; exact h02
      have hv₀_c : v₀ ∈ compX G X v₁ := hcomp_eq ▸ Finset.mem_insert_self v₀ _
      exact hDCC1 (hasDCC1_of_two_nbr_path hp'' hp''_len hu_not_p'' hz_not_p''
        hvb_not_p'' hb_sup'' hb_ne_u hb_ne_z (fun h ↦ hb_nc (h ▸ hvb_c)) hzY hzz' hvaX hvbX
        hva_z hvb_z hb_adj_va
        (Or.inr ⟨v₀, hv₀X, hv₀_not_p'', fun h ↦ hb_nc (h ▸ hv₀_c), hv₀_va, hv₀_vb⟩))
  rcases hcomp_pair with ⟨_, _, _, hcomp_eq⟩ |
      ⟨v₀, hv₀C, _, _, _, _, _, _, hfv₀, hcomp_eq⟩
  · have ha_mem : aStar ∈ ({v₁, v₂} : Finset V) := hcomp_eq ▸ haStar_c
    rcases Finset.mem_insert.mp ha_mem with h1 | h2
    · exact kill_va_vb hv₁X hv₂X (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hv12 hv₁z hv₂z h1
    · exact kill_va_vb hv₂X hv₁X (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_insert_self _ _) hv12.symm hv₂z hv₁z (Finset.mem_singleton.mp h2)
  · have ha_mem : aStar ∈ ({v₀, v₁, v₂} : Finset V) := hcomp_eq ▸ haStar_c
    rcases Finset.mem_insert.mp ha_mem with rfl | ha12
    · by_cases hbX : b ∈ X
      · have hb_in : b ∈ ({v₁, v₂} : Finset V) := hfv₀ ▸ Finset.mem_filter.mpr ⟨hbX, hb_adj_aStar⟩
        rcases Finset.mem_insert.mp hb_in with rfl | hb2
        · exact hb_nc (hcomp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · rw [Finset.mem_singleton.mp hb2] at hb_nc
          exact hb_nc (hcomp_eq ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · have hbY : b ∈ Y := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ b, fun hm ↦ (Finset.mem_insert.mp hm).elim hb_ne_u hbX⟩
        exact (hY2p ▸ Finset.notMem_empty b)
          (mem_partY2Prime_iff.mpr ⟨hbY, aStar, hv₀C, hb_adj_aStar⟩)
    · rcases Finset.mem_insert.mp ha12 with h1 | h2
      · exact kill_va_vb hv₁X hv₂X (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hv12 hv₁z hv₂z h1
      · exact kill_va_vb hv₂X hv₁X (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _) hv12.symm hv₂z hv₁z (Finset.mem_singleton.mp h2)

/-- **Claim 4.13**: for a `K₂` or `K₁,₂` component of `G[X]` with pendants `v₁, v₂`
and `Y_H = N_Y(v₁) ∪ N_Y(v₂)`, every `z ∈ Y_H` satisfies `G.degree z = 2`, `degIn G Y_H z ≤ 1`,
`N_Y(z) ⊆ Y_H`, and `N_X(z) ⊆ {v₁, v₂}`. -/
theorem degree_eq_two_of_mem_pairY {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hxu : 0 < x u)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0 : partX0 G (G.neighborFinset u) = ∅) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u) ∨ v₁ ∈ partX2PendantTwo G (G.neighborFinset u))
    (hv12 : v₁ ≠ v₂)
    (hcomp_pair : (v₁ ∈ partX1 G (G.neighborFinset u) ∧ v₂ ∈ partX1 G (G.neighborFinset u) ∧
      G.Adj v₁ v₂ ∧ compX G (G.neighborFinset u) v₁ = {v₁, v₂}) ∨
      (∃ v₀ ∈ partX2Center G (G.neighborFinset u),
        v₁ ∈ partX2PendantTwo G (G.neighborFinset u) ∧
        v₂ ∈ partX2PendantTwo G (G.neighborFinset u) ∧ v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧
        G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧
        (G.neighborFinset u).filter (G.Adj v₀) = {v₁, v₂} ∧
        compX G (G.neighborFinset u) v₁ = {v₀, v₁, v₂})) :
    let X := G.neighborFinset u
    let Y := Finset.univ \ insert u X
    let YH := Y.filter (G.Adj v₁) ∪ Y.filter (G.Adj v₂)
    ∀ z ∈ YH, G.degree z = 2 ∧ degIn G YH z ≤ 1 ∧
      Y.filter (G.Adj z) ⊆ YH ∧ X.filter (G.Adj z) ⊆ {v₁, v₂} := by
  intro X Y YH
  obtain ⟨hY2p, hY0p, hdegS, hS_union, hS_disj, hineq⟩ :=
    part_ineq_of_partX0_empty h5 hDCC1 hconn hspec hx_eig hxu hx_max hcut hX0
  have hv₁X : v₁ ∈ X := hv₁.elim (fun h ↦ (mem_partX1_iff.mp h).1)
    (fun h ↦ (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp h).1).1)
  have hv₂X : v₂ ∈ X := hcomp_pair.elim (fun h ↦ (mem_partX1_iff.mp h.2.1).1)
    (fun ⟨_, _, _, hv₂P2, _⟩ ↦ (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hv₂P2).1).1)
  have hv₁_not0 : v₁ ∉ partX0 G X := hv₁.elim
    (fun h ↦ fun h0 ↦ by
      have h1 := (mem_partX1_iff.mp h).2.1
      have h0' := (mem_partX0_iff.mp h0).2
      change degIn G X v₁ = 1 at h1; omega)
    (fun h ↦ (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp h).1).2.1)
  have hv₂_not0 : v₂ ∉ partX0 G X := hcomp_pair.elim
    (fun h ↦ fun h0 ↦ by
      have h1 := (mem_partX1_iff.mp h.2.1).2.1
      have h0' := (mem_partX0_iff.mp h0).2
      change degIn G X v₂ = 1 at h1; omega)
    (fun ⟨_, _, _, hv₂P2, _⟩ ↦ (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hv₂P2).1).2.1)
  have hYH_sub_S : YH ⊆ partY1 G X Y ∪ partY2 G X Y := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨hzY, hv₁z⟩ := Finset.mem_filter.mp hz1
      exact hv₁.elim (fun h ↦ Finset.mem_union_left _ (mem_partY1_iff.mpr ⟨hzY, v₁, h, hv₁z⟩))
        (fun h ↦ Finset.mem_union_right _ (mem_partY2_iff.mpr ⟨hzY, v₁, h, hv₁z⟩))
    · obtain ⟨hzY, hv₂z⟩ := Finset.mem_filter.mp hz2
      exact hcomp_pair.elim
        (fun h ↦ Finset.mem_union_left _ (mem_partY1_iff.mpr ⟨hzY, v₂, h.2.1, hv₂z⟩))
        (fun ⟨_, _, _, hv₂P2, _⟩ ↦
          Finset.mem_union_right _ (mem_partY2_iff.mpr ⟨hzY, v₂, hv₂P2, hv₂z⟩))
  have hfilt_sub : ∀ z ∈ YH, X.filter (G.Adj z) ⊆ {v₁, v₂} := fun z hz ↦ by
    have hzY : z ∈ Y := (Finset.mem_union.mp hz).elim
      (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1)
    rcases hcomp_pair with ⟨hv₁1, hv₂1, h12, _⟩ |
        ⟨v₀, hv₀C, hv₁P2, hv₂P2, _, _, h01, h02, _, _⟩
    · rcases Finset.mem_union.mp hz with hz1 | hz2
      · have hsub := filter_adj_sdiff_subset_partX0_of_mem_partX1 hDCC1 hv₁1 hv₂1 h12 hzY
          (Finset.mem_filter.mp hz1).2
        rw [show partX0 G (G.neighborFinset u) = ∅ from hX0, Finset.subset_empty,
          Finset.sdiff_eq_empty_iff_subset] at hsub
        exact hsub
      · have hsub := filter_adj_sdiff_subset_partX0_of_mem_partX1 hDCC1 hv₂1 hv₁1 h12.symm hzY
          (Finset.mem_filter.mp hz2).2
        rw [show partX0 G (G.neighborFinset u) = ∅ from hX0, Finset.subset_empty,
          Finset.sdiff_eq_empty_iff_subset] at hsub
        exact hsub.trans (by rw [Finset.pair_comm])
    · rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact filter_adj_subset_of_mem_partX2PendantTwo hDCC1 hv₁P2 hv₂P2 hv12.symm
          ⟨v₀, hv₀C, h01.symm, h02.symm⟩ hzY (Finset.mem_filter.mp hz1).2
      · exact (filter_adj_subset_of_mem_partX2PendantTwo hDCC1 hv₂P2 hv₁P2 hv12
          ⟨v₀, hv₀C, h02.symm, h01.symm⟩ hzY (Finset.mem_filter.mp hz2).2).trans
          (by rw [Finset.pair_comm])
  have hYH_degY_two : ∀ z ∈ YH, degIn G X z = 2 → degIn G Y z = 0 := fun z hz hdeg2 ↦ by
    have hzY : z ∈ Y := (Finset.mem_union.mp hz).elim
      (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1)
    have hX_eq : X.filter (G.Adj z) = {v₁, v₂} := Finset.eq_of_subset_of_card_le
      (hfilt_sub z hz) (by rw [Finset.card_pair hv12, ← degIn_apply, hdeg2])
    have hv₁z : G.Adj v₁ z :=
      (Finset.mem_filter.mp (hX_eq ▸ Finset.mem_insert_self v₁ {v₂})).2.symm
    have hv₂z : G.Adj v₂ z := (Finset.mem_filter.mp
      (hX_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))).2.symm
    exact degIn_partY_eq_zero_of_degIn_X_eq_two hDCC1 hconn hcut hX0 hY2p hv₁ hv12
      hcomp_pair hzY hv₁z hv₂z
  intro z hzYH
  have hzY : z ∈ Y := (Finset.mem_union.mp hzYH).elim
    (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1)
  have hzS : z ∈ partY1 G X Y ∪ partY2 G X Y := hYH_sub_S hzYH
  have hdegX_12 : degIn G X z = 1 ∨ degIn G X z = 2 := hdegS z hzS
  have hdeg_split : G.degree z = degIn G X z + degIn G Y z := by
    rw [← G.card_neighborFinset_eq_degree, degIn_apply, degIn_apply]
    have hdisj : Disjoint (X.filter (G.Adj z)) (Y.filter (G.Adj z)) :=
      Finset.disjoint_sdiff.mono ((Finset.filter_subset _ _).trans (Finset.subset_insert u X))
        (Finset.filter_subset _ _)
    have hun : X.filter (G.Adj z) ∪ Y.filter (G.Adj z) = G.neighborFinset z := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset]
      refine ⟨fun h ↦ h.elim And.right And.right, fun hzy ↦ ?_⟩
      by_cases hyX : y ∈ X
      · exact Or.inl ⟨hyX, hzy⟩
      · have hyu : y ≠ u := fun h ↦ by
          rw [h] at hzy; exact (Finset.mem_sdiff.mp hzY).2
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset u z).mpr hzy.symm))
        exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyu, hyX]⟩, hzy⟩
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  rcases hdegX_12 with hd1 | hd2
  · have h2le_X : 2 ≤ (partX1 G X).card + 2 * (partX2Center G X).card := by
      rcases hv₁ with hv₁1 | hv₁2
      · obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X
        have hpos : 0 < (partX1 G X).card := Finset.card_pos.mpr ⟨v₁, hv₁1⟩
        omega
      · obtain ⟨c, hcC, _⟩ := (mem_partX2PendantTwo_iff.mp hv₁2).2.2
        have hpos : 1 ≤ (partX2Center G X).card := Finset.card_pos.mpr ⟨c, hcC⟩
        omega
    let S := partY1 G X Y ∪ partY2 G X Y
    let S₁ := S.filter fun w ↦ degIn G X w = 1
    let S₂ := S.filter fun w ↦ degIn G X w = 2
    change S₁ ∪ S₂ = S at hS_union
    change Disjoint S₁ S₂ at hS_disj
    change (partX1 G X).card + 2 * (partX2Center G X).card + 3 * (partY0 G X Y).card +
      2 * S₁.card + S₂.card ≤ 6 at hineq
    have hzS₁ : z ∈ S₁ := Finset.mem_filter.mpr ⟨hzS, hd1⟩
    have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨z, hzS₁⟩
    have hY0_e : partY0 G X Y = ∅ := by
      rw [← Finset.card_eq_zero]; omega
    have hsubYH : Y.filter (G.Adj z) ⊆ YH := fun z' hz' ↦ by
      obtain ⟨hz'Y, hzz'⟩ := Finset.mem_filter.mp hz'
      have hz'_in := partY_union_eq G X Y ▸ hz'Y
      simp only [Finset.mem_union] at hz'_in
      have hz'S : z' ∈ S := by
        rcases hz'_in with (((h0 | h0p) | h1) | h2p) | h2
        · exact absurd h0 (hY0_e ▸ Finset.notMem_empty z')
        · exact absurd h0p (hY0p ▸ Finset.notMem_empty z')
        · exact Finset.mem_union_left _ h1
        · exact absurd h2p (hY2p ▸ Finset.notMem_empty z')
        · exact Finset.mem_union_right _ h2
      by_contra hz'_notYH
      have hz'S_deg : degIn G X z' = 1 ∨ degIn G X z' = 2 := hdegS z' hz'S
      obtain ⟨a, haX, haz'⟩ := degIn_pos_iff.mp (by omega : 0 < degIn G X z')
      have ha_not12 : a ≠ v₁ ∧ a ≠ v₂ := ⟨fun h ↦ hz'_notYH (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hz'Y, h ▸ haz'.symm⟩)),
        fun h ↦ hz'_notYH (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hz'Y, h ▸ haz'.symm⟩))⟩
      have ha_not_comp : a ∉ compX G X v₁ := fun ha_c ↦ by
        rcases hcomp_pair with ⟨_, _, _, hcomp_eq⟩ |
            ⟨v₀, hv₀C, _, _, _, _, _, _, _, hcomp_eq⟩
        · have := hcomp_eq ▸ ha_c
          simp [ha_not12.1, ha_not12.2] at this
        · have := hcomp_eq ▸ ha_c
          simp only [Finset.mem_insert, Finset.mem_singleton, ha_not12.1, ha_not12.2,
            or_false] at this
          exact (hY2p ▸ Finset.notMem_empty z')
            (mem_partY2Prime_iff.mpr ⟨hz'Y, v₀, hv₀C, this ▸ haz'.symm⟩)
      have hua : G.Adj u a := (G.mem_neighborFinset u a).mp haX
      have hz'u : z' ≠ u := ne_u_of_mem_Y hz'Y
      have hzu : z ≠ u := ne_u_of_mem_Y hzY
      have haz : a ≠ z := ne_of_mem_X_mem_Y haX hzY
      have haz'_ne : a ≠ z' := ne_of_mem_X_mem_Y haX hz'Y
      let P : G.Walk z u := .cons hzz' (.cons haz' (.cons hua.symm .nil))
      have hP_path : P.IsPath := (Walk.cons_isPath_iff _ _).mpr
        ⟨(Walk.cons_isPath_iff _ _).mpr
          ⟨(Walk.cons_isPath_iff _ _).mpr
            ⟨.nil, fun hm ↦ hua.ne.symm (List.mem_singleton.mp hm)⟩,
            fun hm ↦ (List.mem_cons.mp hm).elim haz'_ne.symm
              (fun hm' ↦ hz'u (List.mem_singleton.mp hm'))⟩,
          fun hm ↦ (List.mem_cons.mp hm).elim hzz'.ne fun hm' ↦
            (List.mem_cons.mp hm').elim haz.symm
              fun hm'' ↦ hzu (List.mem_singleton.mp hm'')⟩
      have hva_adj_z : ∃ v ∈ ({v₁, v₂} : Finset V), G.Adj v z := by
        rcases Finset.mem_union.mp hzYH with hz1 | hz2
        · exact ⟨v₁, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hz1).2⟩
        · exact ⟨v₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            (Finset.mem_filter.mp hz2).2⟩
      obtain ⟨va, hva12, hvaz⟩ := hva_adj_z
      have hva_c : compX G X va = compX G X v₁ := by
        rcases Finset.mem_insert.mp hva12 with rfl | h2
        · rfl
        · rw [Finset.mem_singleton.mp h2]
          ext y; simp only [mem_compX_iff]
          have hv₂_c : v₂ ∈ compX G X v₁ := hcomp_pair.elim
            (fun h ↦ h.2.2.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (fun ⟨_, _, _, _, _, _, _, _, _, h⟩ ↦
              h ▸ Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          obtain ⟨_, _, _, hr⟩ := mem_compX_iff.mp hv₂_c
          exact ⟨fun ⟨hyX, _, _, hr'⟩ ↦ ⟨hyX, hv₁X, hyX, hr.trans hr'⟩,
            fun ⟨hyX, _, _, hr'⟩ ↦ ⟨hyX, hv₂X, hyX, hr.symm.trans hr'⟩⟩
      have hvaX : va ∈ X := (Finset.mem_insert.mp hva12).elim (· ▸ hv₁X)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ hv₂X)
      have hva_not0 : va ∉ partX0 G X := (Finset.mem_insert.mp hva12).elim (· ▸ hv₁_not0)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ hv₂_not0)
      obtain ⟨y, hy_c, hy_P⟩ :=
        path_meets_compX_of_partX0_empty hDCC1 hX0 hzY hvaX hva_not0 hvaz hP_path
      rw [hva_c] at hy_c
      simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hy_P
      rcases hy_P with rfl | rfl | rfl | hyu
      · exact ne_of_mem_X_mem_Y (mem_compX_iff.mp hy_c).1 hzY rfl
      · exact ne_of_mem_X_mem_Y (mem_compX_iff.mp hy_c).1 hz'Y rfl
      · exact ha_not_comp hy_c
      · have hyX := (mem_compX_iff.mp hy_c).1
        rw [hyu] at hyX
        exact G.notMem_neighborFinset_self u hyX
    have hdegY_le1 : degIn G Y z ≤ 1 := by
      rw [degIn_apply]
      by_cases hS₁_ge2 : 2 ≤ S₁.card
      · have hS_le2 : S.card ≤ 2 := by
          have hc : S.card = S₁.card + S₂.card := by
            rw [← hS_union, Finset.card_union_of_disjoint hS_disj]
          omega
        have hsub_er : Y.filter (G.Adj z) ⊆ S.erase z := fun w hw ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, hYH_sub_S (hsubYH hw)⟩
        have hcard_er : (S.erase z).card = S.card - 1 := Finset.card_erase_of_mem hzS
        have hle := Finset.card_le_card hsub_er
        omega
      · have hS₁_eq1 : S₁.card = 1 := by omega
        have hS₁_sing : S₁ = {z} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hzS₁, fun w hw ↦
          Finset.card_le_one.mp hS₁_eq1.le w hw z hzS₁⟩
        have h0 : Y.filter (G.Adj z) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
          have hwYH := hsubYH hw
          have hwS := hYH_sub_S hwYH
          have hw_ne : w ≠ z := (Finset.mem_filter.mp hw).2.ne.symm
          have hwS₂ : degIn G X w = 2 := by
            rcases hdegS w hwS with hw1 | hw2
            · have : w ∈ ({z} : Finset V) := hS₁_sing ▸ Finset.mem_filter.mpr ⟨hwS, hw1⟩
              exact absurd (Finset.mem_singleton.mp this) hw_ne
            · exact hw2
          exact degIn_eq_zero_iff.mp (hYH_degY_two w hwYH hwS₂) z hzY
            (Finset.mem_filter.mp hw).2.symm
        rw [h0, Finset.card_empty]; omega
    have hdegY_ge1 : 1 ≤ degIn G Y z := by
      have hsing_X : ∃ va ∈ ({v₁, v₂} : Finset V), X.filter (G.Adj z) = {va} := by
        obtain ⟨va, hva⟩ := Finset.card_eq_one.mp (degIn_apply G X z ▸ hd1)
        have hva_in : va ∈ X.filter (G.Adj z) := hva ▸ Finset.mem_singleton_self va
        exact ⟨va, hfilt_sub z hzYH hva_in, hva⟩
      obtain ⟨va, hva12, hX_sing⟩ := hsing_X
      have hvaX : va ∈ X := (Finset.mem_insert.mp hva12).elim (· ▸ hv₁X)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ hv₂X)
      have huva := (G.mem_neighborFinset u va).mp hvaX
      obtain ⟨P, hP, hva_not_P⟩ := exists_path_avoiding_of_not_isCutVertex hconn
        (hcut va huva.ne.symm) (fun h ↦ ne_of_mem_X_mem_Y hvaX hzY h.symm) huva.ne
      have hP_pos : 1 ≤ P.length := Nat.pos_of_ne_zero fun h0 ↦
        ne_u_of_mem_Y hzY (Walk.eq_of_length_eq_zero h0)
      let y := P.getVert 1
      have hzy : G.Adj z y := by
        simpa using P.adj_getVert_succ (show 0 < P.length by omega)
      have hy_not_va : y ≠ va := fun h ↦ hva_not_P (h ▸ P.getVert_mem_support 1)
      have hy_not_u : y ≠ u := fun h ↦ by
        rw [h] at hzy
        exact (Finset.mem_sdiff.mp hzY).2
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset u z).mpr hzy.symm))
      have hy_not_X : y ∉ X := fun hyX ↦ by
        have hy_in : y ∈ ({va} : Finset V) := hX_sing ▸ Finset.mem_filter.mpr ⟨hyX, hzy⟩
        exact hy_not_va (Finset.mem_singleton.mp hy_in)
      exact degIn_pos_iff.mpr ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by
        simp [hy_not_u, hy_not_X]⟩, hzy⟩
    have hdeg_YH : degIn G YH z ≤ 1 := (degIn_mono G
      (fun w hw ↦ (Finset.mem_union.mp (hYH_sub_S hw)).elim
        (fun h ↦ partY1_subset h) (fun h ↦ partY2_subset h)) z).trans hdegY_le1
    exact ⟨by omega, hdeg_YH, hsubYH, hfilt_sub z hzYH⟩
  · have hdegY0 := hYH_degY_two z hzYH hd2
    have hdeg_YH : degIn G YH z ≤ 1 := by
      have hle := (degIn_mono G
        (fun w hw ↦ (Finset.mem_union.mp (hYH_sub_S hw)).elim
          (fun h ↦ partY1_subset h) (fun h ↦ partY2_subset h)) z).trans hdegY0.le
      omega
    have hsubYH0 : Y.filter (G.Adj z) ⊆ YH := fun w hw ↦
      False.elim (degIn_eq_zero_iff.mp hdegY0 w (Finset.mem_filter.mp hw).1
        (Finset.mem_filter.mp hw).2)
    exact ⟨by omega, hdeg_YH, hsubYH0, hfilt_sub z hzYH⟩

private lemma three_lt_adjSpectralRadius_of_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) :
    3 < G.adjSpectralRadius := by
  rcases eq_or_lt_of_le h5 with h5eq | h5gt
  · rw [← h5eq, dcc1SpectralBound_five] at hspec
    linarith [graphF1_adjSpectralRadius_bounds.1]
  · by_cases h9 : Fintype.card V ≤ 9
    · rw [dcc1SpectralBound_of_six_le_le_nine (by omega) h9] at hspec
      have hlt : (5 / 2 : ℝ) < Real.sqrt (2 * (Fintype.card V : ℝ) - 15 / 4) := by
        refine Real.lt_sqrt_of_sq_lt ?_
        have h6 : (6 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 6 ≤ Fintype.card V)
        linarith
      linarith
    · rw [dcc1SpectralBound_of_ten_le (by omega)] at hspec
      have hlt : (3 : ℝ) < Real.sqrt (3 * ((Fintype.card V : ℝ) - 3)) := by
        refine Real.lt_sqrt_of_sq_lt ?_
        have h10 : (10 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 10 ≤ Fintype.card V)
        linarith
      linarith

/-- Any vertex `z` of degree `2` has Perron weight strictly smaller than the maximum weight `x u`
whenever `5 ≤ |V|` and `dcc1SpectralBound |V| ≤ G.adjSpectralRadius`. -/
theorem weight_lt_max_of_degree_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u z : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hdeg : G.degree z = 2) : x z < x u := by
  have h3 : 3 < G.adjSpectralRadius := three_lt_adjSpectralRadius_of_spec h5 hspec
  have hrow := adjMatrix_mulVec_eq_smul_apply hx_eig z
  have hsum_le : ∑ v ∈ G.neighborFinset z, x v ≤ 2 * x u := by
    have := Finset.sum_le_sum (s := G.neighborFinset z) (g := fun _ ↦ x u)
      fun v _ ↦ hx_max v
    simpa [Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg] using this
  nlinarith [hx_pos z]

end Claims411To413

end Papers.arxiv_2406_17820

end
