module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.EdgeExtremalP3

/-!
# Edge-Extremal Component Structure and `maximalUnion` Edit Classification

Bounded-degree, heavy-component, and `maximalUnion` edit classification theorems for joins `K_k + X`
supporting Byrne, Desai, and Tait (`arXiv:2401.07266`, `main2.tex`, Sections 1.2, 2.1, and 2.4).

## Main declarations

- `Papers.«arxiv-2401.07266».exists_maxDegree_le_of_not_familyFree_bipartite`,
  `Papers.«arxiv-2401.07266».exists_heavy_verts_le_of_exContains_bound`
- `Papers.«arxiv-2401.07266».exists_iso_edgeEditDist_maximalUnion_two_of_add_edge`,
  `Papers.«arxiv-2401.07266».exists_iso_edgeEditDist_maximalUnion_three_of_local_opt`,
  `Papers.«arxiv-2401.07266».exists_maximalUnion_edit_of_local_opt_join`
- `Papers.«arxiv-2401.07266».exists_maximalUnion_edit_of_exContains_join`,
  `Papers.«arxiv-2401.07266».exists_density_zero_half_two_thirds_of_case_d`,
  `Papers.«arxiv-2401.07266».edgeExtremalStructure_matching_witness`

## Source correspondence

Corresponds to `main2.tex` (`\label{matching argument 1}`, Section
2.1, lines 221–236; Section 1.2, line 127; and Section 2.4, lines 483–492).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

/-! ### 1. Bounded Degree and Uniform Heavy-Component Vertex Bound -/

/-- Family-level bounded-degree lemma for `K_k + Y` when `K_{k + 1, ∞}` is not `ℱ`-free while
`K_{k, n - k}` is eventually `ℱ`-free. -/
theorem exists_deg_bound_of_not_familyFree_bipartite {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hfree_bip :
      ∀ᶠ n in Filter.atTop, FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (n - k)))) :
    ∃ δ N₀ : ℕ, 1 ≤ δ ∧ ∀ {U : Type*} [Fintype U] (Y : SimpleGraph U) [DecidableRel Y.Adj],
      FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) → N₀ ≤ Fintype.card U →
        ∀ u : U, Y.degree u ≤ δ - 1 := by
  rw [familyFree_iff] at hnot_bip; push Not at hnot_bip; obtain ⟨F, hF, hsub⟩ := hnot_bip
  obtain ⟨δ, hδ1, _, hbound⟩ := exists_deg_bound_of_free_join_of_eventually hsub
    (hfree_bip.mono fun _ hn ↦ hn F hF)
  exact ⟨δ, F.1, hδ1, fun Y _ hY hN u ↦ hbound Y (hY F hF) (by rw [Fintype.card_fin]; omega) u⟩

/-- Uniform `maxDegree` bound across all finite `ℱ`-free joins `K_k + Y`. -/
theorem exists_maxDegree_le_of_not_familyFree_bipartite {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hfree_bip :
      ∀ᶠ n in Filter.atTop, FamilyFree ℱ (completeBipartiteGraph (Fin k) (Fin (n - k)))) :
    ∃ M_deg : ℕ, ∀ {U : Type*} [Fintype U] (Y : SimpleGraph U) [DecidableRel Y.Adj],
      FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) → Y.maxDegree ≤ M_deg := by
  obtain ⟨δ, N₀, _, hdeg⟩ := exists_deg_bound_of_not_familyFree_bipartite hnot_bip hfree_bip
  refine ⟨max (δ - 1) N₀, fun {U} _ Y _ hY ↦ maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_⟩
  by_cases hN : N₀ ≤ Fintype.card U
  exacts [(hdeg Y hY hN u).trans (le_max_left _ _), by have := Y.degree_lt_card_verts u; omega]

private noncomputable def compEdges {U : Type*} [Fintype U] {Y : SimpleGraph U}
    (c : Y.ConnectedComponent) : Finset (Sym2 U) := by
  classical
  exact c.toSimpleGraph.edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

private lemma card_compEdges {U : Type*} [Fintype U] {Y : SimpleGraph U}
    (c : Y.ConnectedComponent) : (compEdges c).card = c.toSimpleGraph.edgeSet.ncard := by
  classical dsimp only [compEdges]; rw [Finset.card_map, ← coe_edgeFinset, Set.ncard_coe_finset]

private lemma mem_compEdges_of_adj {U : Type*} [Fintype U] {Y : SimpleGraph U}
    {u v : U} (hadj : Y.Adj u v) : s(u, v) ∈ compEdges (Y.connectedComponentMk u) := by
  classical
  have huc : u ∈ (Y.connectedComponentMk u).supp := ConnectedComponent.connectedComponentMk_mem
  have hvc : v ∈ (Y.connectedComponentMk u).supp :=
    (ConnectedComponent.mem_supp_iff _ v).mpr (ConnectedComponent.eq.mpr hadj.symm.reachable)
  exact Finset.mem_map.mpr ⟨s(⟨u, huc⟩, ⟨v, hvc⟩),
    (Y.connectedComponentMk u).toSimpleGraph.mem_edgeFinset.mpr
      (show s(⟨u, huc⟩, ⟨v, hvc⟩) ∈ (Y.connectedComponentMk u).toSimpleGraph.edgeSet from hadj),
    rfl⟩

/-- Explicit universe-polymorphic heavy-component vertex bound from an `exContains` threshold. -/
theorem heavy_verts_le_of_exContains_bound_at {U : Type*} [Finite U] {k N₀ : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {Q C₀ : ℝ} (hQ : Q < 3 / 4)
    (hN₀ : ∀ n : ℕ, N₀ ≤ n →
      (exContains n (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ : ℝ) ≤
        (k.choose 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ) + Q * (n : ℝ) + C₀)
    (Y : SimpleGraph U) (hfree : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y)) :
    { u : U | ¬ (4 * (Y.connectedComponentMk u).toSimpleGraph.edgeSet.ncard <
        3 * Nat.card (Y.connectedComponentMk u)) }.ncard ≤
      max N₀ ⌈(|Q| * (k : ℝ) + max 0 C₀) / (3 / 4 - Q)⌉₊ := by
  classical
  have := Fintype.ofFinite U
  let Cheavy : Finset Y.ConnectedComponent := Finset.univ.filter fun c ↦
    3 * Nat.card c ≤ 4 * c.toSimpleGraph.edgeSet.ncard
  let W : Finset U := Finset.univ.filter fun u ↦ Y.connectedComponentMk u ∈ Cheavy
  rw [show { u : U | ¬ (4 * (Y.connectedComponentMk u).toSimpleGraph.edgeSet.ncard <
      3 * Nat.card (Y.connectedComponentMk u)) }.ncard = W.card by
    rw [← Set.ncard_coe_finset W]; congr 1; ext u; simp [W, Cheavy]]
  have hEc_disj : ∀ c₁ ∈ Cheavy, ∀ c₂ ∈ Cheavy, c₁ ≠ c₂ → Disjoint (compEdges c₁) (compEdges c₂) :=
    fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      dsimp only [compEdges] at he1 he2
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp he1; obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp he2
      induction e₁ using Sym2.ind with | _ x₁ y₁ => induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at heq
      have hx₁ : Y.connectedComponentMk x₁.1 = c₁ := (ConnectedComponent.mem_supp_iff _ _).mp x₁.2
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [
        exact hne (hx₁ ▸ h1 ▸ (ConnectedComponent.mem_supp_iff _ _).mp x₂.2);
        exact hne (hx₁ ▸ h2 ▸ (ConnectedComponent.mem_supp_iff _ _).mp y₂.2)]
  let embW : Sym2 (W : Set U) ↪ Sym2 U :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hEc_sub : Cheavy.biUnion compEdges ⊆ (Y.induce (W : Set U)).edgeFinset.map embW := by
    intro e he; obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.mp he
    dsimp only [compEdges] at hec; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hec
    induction e₀ using Sym2.ind with | _ x y =>
    have hxW : x.1 ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((ConnectedComponent.mem_supp_iff c x.1).mp x.2).symm ▸ hc⟩
    have hyW : y.1 ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((ConnectedComponent.mem_supp_iff c y.1).mp y.2).symm ▸ hc⟩
    exact Finset.mem_map.mpr ⟨s(⟨x.1, hxW⟩, ⟨y.1, hyW⟩),
      (Y.induce (W : Set U)).mem_edgeFinset.mpr (c.toSimpleGraph.mem_edgeFinset.mp he₀), rfl⟩
  have h3le4 : 3 * W.card ≤ 4 * (Y.induce (W : Set U)).edgeFinset.card := by
    have hsum1 : 3 * W.card = ∑ c ∈ Cheavy, 3 * Nat.card c := by
      rw [card_filter_connectedComponentMk_mem Cheavy, Finset.mul_sum]
    have hsum2 : ∑ c ∈ Cheavy, 3 * Nat.card c ≤ ∑ c ∈ Cheavy, 4 * c.toSimpleGraph.edgeSet.ncard :=
      Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2
    have hsum3 : (∑ c ∈ Cheavy, 4 * c.toSimpleGraph.edgeSet.ncard) =
        4 * (Cheavy.biUnion compEdges).card := by
      rw [Finset.card_biUnion hEc_disj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [card_compEdges]
    have hsum4 := (Finset.card_le_card hEc_sub).trans_eq (Finset.card_map embW); omega
  by_cases hleN : W.card ≤ N₀
  · exact hleN.trans (le_max_left _ _)
  · have hfreeW : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join (Y.induce (W : Set U))) :=
      hfree.of_isContained ⟨⟨⟨Sum.map id Subtype.val, fun {a b} hab ↦ by
        rcases a with x | x <;> rcases b with y | y
        exacts [hab, join_adj_inl_inr _ _, join_adj_inr_inl _ _,
          join_adj_inr.mpr (induce_adj.mp (join_adj_inr.mp hab))]⟩,
        Function.injective_id.sumMap Subtype.val_injective⟩⟩
    let n' : ℕ := k + W.card
    have hcardW : Fintype.card (W : Set U) = W.card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_coe)).trans (Fintype.card_coe W)
    have hcard_n' : Fintype.card (Fin k ⊕ (W : Set U)) = n' := by
      rw [Fintype.card_sum, Fintype.card_fin, hcardW]
    let eqW : Fin (n' - k) ≃ (W : Set U) := (finCongr (by omega)).trans
      (W.equivFin.symm.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe).symm)
    have hsub_bip : completeBipartiteGraph (Fin k) (Fin (n' - k)) ⊑
        (⊤ : SimpleGraph (Fin k)).join (Y.induce (W : Set U)) :=
      IsContained.trans ⟨⟨⟨Sum.map id eqW, fun {a b} hab ↦ by
        rcases a with x | x <;> rcases b with y | y <;> simp_all⟩,
        Function.injective_id.sumMap eqW.injective⟩⟩
        ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k _)⟩
    have hex_le := card_edgeFinset_le_exContains_of_fintype hsub_bip hfreeW
    rw [card_edgeFinset_join_top, hcardW, hcard_n'] at hex_le
    have hub_r := hN₀ n' (by omega)
    rw [show ((n' - k : ℕ) : ℝ) = (W.card : ℝ) by congr 1; omega,
        show (n' : ℝ) = (k : ℝ) + (W.card : ℝ) by exact_mod_cast rfl, mul_add] at hub_r
    have hex_r : ((k.choose 2 : ℝ) + (k : ℝ) * (W.card : ℝ) +
        ((Y.induce (W : Set U)).edgeFinset.card : ℝ)) ≤
        (exContains n' (completeBipartiteGraph (Fin k) (Fin (n' - k))) ℱ : ℝ) := by
      exact_mod_cast hex_le
    have h3le4_r : (3 : ℝ) * (W.card : ℝ) ≤ 4 * ((Y.induce (W : Set U)).edgeFinset.card : ℝ) := by
      exact_mod_cast h3le4
    have hQ_abs := mul_le_mul_of_nonneg_right (le_abs_self Q) (Nat.cast_nonneg (α := ℝ) k)
    have hC₀_max : C₀ ≤ max 0 C₀ := le_max_right 0 C₀
    have hw_div : (W.card : ℝ) ≤ (|Q| * (k : ℝ) + max 0 C₀) / (3 / 4 - Q) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact (Nat.cast_le.mp (hw_div.trans (Nat.le_ceil _))).trans (le_max_right _ _)

/-- **Uniform heavy-component vertex bound**: existential wrapper for
`heavy_verts_le_of_exContains_bound_at`. -/
theorem exists_heavy_verts_le_of_exContains_bound {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {Q : ℝ} (hQ : Q < 3 / 4)
    (hex_ub : ∃ C₀ : ℝ, ∀ᶠ n in Filter.atTop,
      (exContains n (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ : ℝ) ≤
        (k.choose 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ) + Q * (n : ℝ) + C₀) :
    ∃ B_heavy : ℕ, ∀ {U : Type*} [Finite U] (Y : SimpleGraph U),
      FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) →
        { u : U | ¬ (4 * (Y.connectedComponentMk u).toSimpleGraph.edgeSet.ncard <
            3 * Nat.card (Y.connectedComponentMk u)) }.ncard ≤ B_heavy := by
  obtain ⟨C₀, hev⟩ := hex_ub; obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨_, fun Y hfree ↦ heavy_verts_le_of_exContains_bound_at hQ hN₀ Y hfree⟩

/-! ### 2. Saturation Bridges and Reusable `maximalUnion` Edit Lemmas -/

/-- Every graph `G ∈ EX^{H₀}(n, ℱ)` is `ℱ`-saturated. -/
theorem familySaturated_of_isGraphInEXContains {V W : Type*} [Fintype V] {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V}
    (hEX : IsGraphInEXContains H₀ ℱ G) : IsFamilySaturated ℱ G := by
  classical
  obtain ⟨hH₀, hfree, hex_eq⟩ := isGraphInEXContains_iff.mp hEX
  refine ⟨hfree, fun u v huv hnadj hfree' ↦ ?_⟩
  have hnotMem : s(u, v) ∉ G.edgeFinset := by rw [mem_edgeFinset, mem_edgeSet]; exact hnadj
  have heF : (G ⊔ SimpleGraph.edge u v).edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, sup_adj, edge_adj, Finset.mem_insert, Sym2.eq_iff]
    constructor
    · rintro (hg | ⟨h1, _⟩)
      · exact .inr hg
      · exact .inl h1
    · rintro (h1 | hg)
      · exact .inr ⟨h1, by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]⟩
      · exact .inl hg
  have h := card_edgeFinset_le_exContains_of_fintype (hH₀.trans ⟨Copy.ofLE G _ le_sup_left⟩) hfree'
  have hcard : (insert s(u, v) G.edgeFinset).card ≤ exContains (Fintype.card V) H₀ ℱ := by
    rw [← heF]; convert h
  rw [Finset.card_insert_of_notMem hnotMem] at hcard; omega

/-- If `K_k + Y` is `ℱ`-saturated, then adjoining any missing edge inside `Y` destroys `ℱ`-freeness
of `K_k + Y`. -/
theorem not_familyFree_join_sup_edge_of_familySaturated {U : Type*} {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {Y : SimpleGraph U}
    (hsat : IsFamilySaturated ℱ ((⊤ : SimpleGraph (Fin k)).join Y)) :
    ∀ u v : U, u ≠ v → ¬ Y.Adj u v →
      ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join (Y ⊔ SimpleGraph.edge u v)) := by
  intro u v huv hnadj hfree
  refine hsat.not_familyFree_sup_edge (Sum.inr_injective.ne huv) (mt join_adj_inr.mp hnadj)
    (hfree.of_le fun x y hxy ↦ ?_)
  rcases hxy with hj | he
  · rcases x with a | b <;> rcases y with a' | b'
    exacts [hj, join_adj_inl_inr _ _, join_adj_inr_inl _ _,
      join_adj_inr.mpr (Or.inl (join_adj_inr.mp hj))]
  · rw [edge_adj] at he; rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact join_adj_inr.mpr (Or.inr (by rw [edge_adj]; exact ⟨.inl ⟨rfl, rfl⟩, huv⟩));
       exact join_adj_inr.mpr (Or.inr (by rw [edge_adj]; exact ⟨.inr ⟨rfl, rfl⟩, huv.symm⟩))]

/-- If `K_k + Y ∈ EX^{H₀}(n, ℱ)` for some `H₀ ⊑ K_{k, |U|}`, then no graph `Y'` on `U` with strictly
more edges than `Y` can keep `K_k + Y'` `ℱ`-free. -/
theorem not_familyFree_join_of_isGraphInEXContains_of_lt {U W : Type*} [Fintype U] {k : ℕ}
    {H₀ : SimpleGraph W} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {Y : SimpleGraph U}
    [DecidableRel Y.Adj] (hH₀ : H₀ ⊑ completeBipartiteGraph (Fin k) U)
    (hEX : IsGraphInEXContains H₀ ℱ ((⊤ : SimpleGraph (Fin k)).join Y)) :
    ∀ Y' : SimpleGraph U, ∀ [DecidableRel Y'.Adj], Y.edgeFinset.card < Y'.edgeFinset.card →
      ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y') := by
  classical
  obtain ⟨_, _, hex_eq⟩ := isGraphInEXContains_iff.mp hEX; intro Y' _ hlt hfree'
  have hle := card_edgeFinset_le_exContains_of_fintype
    (hH₀.trans ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k Y')⟩) hfree'
  have hcongr : ∀ {G : SimpleGraph (Fin k ⊕ U)} (d₁ d₂ : DecidableRel G.Adj),
      (@edgeFinset _ G (@fintypeEdgeSet _ G _ d₁)).card =
        (@edgeFinset _ G (@fintypeEdgeSet _ G _ d₂)).card :=
    fun d₁ d₂ ↦ Subsingleton.elim d₁ d₂ ▸ rfl
  rw [hcongr _ (instDecidableRelJoinAdj _ _), card_edgeFinset_join_top] at hex_eq hle; omega

private lemma light_component_counts {U : Type*} [Fintype U] (Y : SimpleGraph U)
    [DecidableRel Y.Adj] :
    let p_heavy := { u : U | ¬ (4 * (Y.connectedComponentMk u).toSimpleGraph.edgeSet.ncard <
        3 * Nat.card (Y.connectedComponentMk u)) }.ncard
    let c₁ := (Finset.univ.filter fun u : U ↦ Y.degree u = 0).card
    let p₂ := { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g pathGraph 2) }.ncard
    let p₃ := { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g pathGraph 3) }.ncard
    let v_lt3 := { u : U | Nat.card (Y.connectedComponentMk u) < 3 }.ncard
    { u : U | ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph 1) }.ncard ≤
        p_heavy + 2 * p₂ + 3 * p₃ ∧
      { u : U | ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph 2) }.ncard ≤
        p_heavy + c₁ + 3 * p₃ ∧
      { u : U | ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph 3) }.ncard ≤
        p_heavy + v_lt3 ∧
      Y.edgeFinset.card ≤ p_heavy * p_heavy + p₂ + 2 * p₃ ∧
      2 * Y.edgeFinset.card ≤ 2 * (p_heavy * p_heavy) + Fintype.card U + p₃ := by
  classical
  intro p_heavy c₁ p₂ p₃ v_lt3
  let isLight : Y.ConnectedComponent → Prop := fun c ↦
    4 * c.toSimpleGraph.edgeSet.ncard < 3 * Nat.card c
  let Cheavy : Finset Y.ConnectedComponent := Finset.univ.filter fun c ↦ ¬ isLight c
  let Ck : ℕ → Finset Y.ConnectedComponent := fun m ↦
    Finset.univ.filter fun c ↦ isLight c ∧ Nat.card c = m
  have hCk_le : ∀ m : ℕ, (Ck m).card ≤
      { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g pathGraph m) }.ncard := fun m ↦ by
    rw [← Set.ncard_coe_finset (Ck m)]; refine Set.ncard_le_ncard (fun c hc ↦ ?_) (Set.toFinite _)
    obtain ⟨hl, hm⟩ := (Finset.mem_filter.mp hc).2
    exact hm ▸ (nonempty_iso_pathGraph_of_light_connectedComponent c hl).2.2
  have hC2_le : (Ck 2).card ≤ p₂ := hCk_le 2; have hC3_le : (Ck 3).card ≤ p₃ := hCk_le 3
  let vertsOf : Finset Y.ConnectedComponent → Finset U :=
    fun S ↦ Finset.univ.filter fun u ↦ Y.connectedComponentMk u ∈ S
  have hWh : (vertsOf Cheavy).card = p_heavy := by
    dsimp [p_heavy]; rw [← Set.ncard_coe_finset (vertsOf Cheavy)]
    congr 1; ext u; simp [vertsOf, Cheavy, isLight]
  have hW1_iso : ∀ u ∈ vertsOf (Ck 1), Y.degree u = 0 := fun u hu ↦ by
    have hcard1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2.2
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv; have hadj := (Y.mem_neighborFinset u v).mp hv
    have := Fintype.ofFinite (Y.connectedComponentMk u)
    have hvu : v ∈ (Y.connectedComponentMk u).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hadj.symm.reachable)
    have huu : u ∈ (Y.connectedComponentMk u).supp := ConnectedComponent.connectedComponentMk_mem
    have hcard_ge := (Fintype.one_lt_card_iff (α := Y.connectedComponentMk u)).mpr
      ⟨⟨u, huu⟩, ⟨v, hvu⟩, fun h ↦ Y.ne_of_adj hadj (congrArg Subtype.val h)⟩
    rw [← Nat.card_eq_fintype_card] at hcard_ge; omega
  have hW1_le : (vertsOf (Ck 1)).card ≤ c₁ := Finset.card_le_card fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hW1_iso u hu⟩
  have hWm : ∀ m : ℕ, (vertsOf (Ck m)).card = m * (Ck m).card := fun m ↦ by
    rw [card_filter_connectedComponentMk_mem (Ck m), show (∑ c ∈ Ck m, Nat.card c) =
      ∑ _c ∈ Ck m, m from Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2.2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hU_ge : 2 * (Ck 2).card + 3 * (Ck 3).card ≤ Fintype.card U := by
    have hdisj : Disjoint (vertsOf (Ck 2)) (vertsOf (Ck 3)) := Finset.disjoint_filter.mpr
      fun _ _ h2 h3 ↦ by
        have := (Finset.mem_filter.mp h2).2.2; have := (Finset.mem_filter.mp h3).2.2; omega
    rw [← hWm 2, ← hWm 3, ← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hpart : ∀ u : U, u ∈ vertsOf Cheavy ∨
      (u ∈ vertsOf (Ck 1) ∧ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph 1)) ∨
      (u ∈ vertsOf (Ck 2) ∧ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph 2)) ∨
      (u ∈ vertsOf (Ck 3) ∧ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph 3)) :=
    fun u ↦ by
      let c := Y.connectedComponentMk u
      have mkCk : ∀ {m}, isLight c → Nat.card c = m → u ∈ vertsOf (Ck m) := fun hl hm ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hl, hm⟩⟩
      by_cases hl : isLight c
      · obtain ⟨hm, _, hi⟩ := nonempty_iso_pathGraph_of_light_connectedComponent c hl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; rcases hm with h1 | h2 | h3
        exacts [.inr (.inl ⟨mkCk hl h1, h1 ▸ hi⟩), .inr (.inr (.inl ⟨mkCk hl h2, h2 ▸ hi⟩)),
          .inr (.inr (.inr ⟨mkCk hl h3, h3 ▸ hi⟩))]
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, hl⟩⟩)
  have hrem_bound : ∀ (ν : ℕ) (S : Finset U),
      (∀ u : U, ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph ν) → u ∈ S) →
      { u : U | ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph ν) }.ncard ≤
        S.card := fun ν S hS ↦
    (Set.ncard_le_ncard (fun u hu ↦ Finset.mem_coe.mpr (hS u hu)) (Set.toFinite _)).trans_eq
      (Set.ncard_coe_finset S)
  have hr1 : { u | ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph 1) }.ncard ≤
      p_heavy + 2 * p₂ + 3 * p₃ :=
    (hrem_bound 1 (vertsOf Cheavy ∪ vertsOf (Ck 2) ∪ vertsOf (Ck 3)) fun u hu ↦ by
      rcases hpart u with hh | ⟨_, hi⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      exacts [Finset.mem_union_left _ (Finset.mem_union_left _ hh), (hu hi).elim,
        Finset.mem_union_left _ (Finset.mem_union_right _ h2), Finset.mem_union_right _ h3]).trans
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans
        (by rw [hWh, hWm 2, hWm 3]; omega)))
  have hr2 : { u | ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph 2) }.ncard ≤
      p_heavy + c₁ + 3 * p₃ :=
    (hrem_bound 2 (vertsOf Cheavy ∪ vertsOf (Ck 1) ∪ vertsOf (Ck 3)) fun u hu ↦ by
      rcases hpart u with hh | ⟨h1, _⟩ | ⟨_, hi⟩ | ⟨h3, _⟩
      exacts [Finset.mem_union_left _ (Finset.mem_union_left _ hh),
        Finset.mem_union_left _ (Finset.mem_union_right _ h1), (hu hi).elim,
        Finset.mem_union_right _ h3]).trans
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans
        (by rw [hWh, hWm 3]; omega)))
  let Wlt : Finset U := Finset.univ.filter fun u ↦ Nat.card (Y.connectedComponentMk u) < 3
  have hWlt : Wlt.card = v_lt3 := by
    dsimp [v_lt3]; rw [← Set.ncard_coe_finset Wlt]; congr 1; ext u; simp [Wlt]
  have hr3 : { u | ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph 3) }.ncard ≤
      p_heavy + v_lt3 :=
    (hrem_bound 3 (vertsOf Cheavy ∪ Wlt) fun u hu ↦ by
      rcases hpart u with hh | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hi⟩
      · exact Finset.mem_union_left _ hh
      · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2.2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩)
      · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩)
      · exact (hu hi).elim).trans ((Finset.card_union_le _ _).trans_eq (by rw [hWh, hWlt]))
  let Eheavy : Finset (Sym2 U) := (vertsOf Cheavy ×ˢ vertsOf Cheavy).image fun p ↦ s(p.1, p.2)
  have hE_sub : Y.edgeFinset ⊆ Eheavy ∪ (Ck 2).biUnion compEdges ∪ (Ck 3).biUnion compEdges := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    have hadj : Y.Adj u v := Y.mem_edgeFinset.mp he; have heEc := mem_compEdges_of_adj hadj
    rcases hpart u with hh | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · have hvW : v ∈ vertsOf Cheavy := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        ConnectedComponent.eq.mpr hadj.symm.reachable ▸ (Finset.mem_filter.mp hh).2⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hh, hvW⟩, rfl⟩))
    · have hpos := Finset.card_pos.mpr ⟨v, (Y.mem_neighborFinset u v).mpr hadj⟩
      rw [card_neighborFinset_eq_degree, hW1_iso u h1] at hpos; omega
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨_, (Finset.mem_filter.mp h2).2, heEc⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, (Finset.mem_filter.mp h3).2, heEc⟩)
  have hEh_le : Eheavy.card ≤ p_heavy * p_heavy :=
    Finset.card_image_le.trans_eq (by rw [Finset.card_product, hWh])
  have hEC_le : ∀ m : ℕ, ((Ck m).biUnion compEdges).card ≤ (m - 1) * (Ck m).card := fun m ↦
    Finset.card_biUnion_le.trans <| by
      rw [show (∑ c ∈ Ck m, (compEdges c).card) = ∑ _c ∈ Ck m, (m - 1) from
        Finset.sum_congr rfl fun c hc ↦ by
          obtain ⟨hl, hm⟩ := (Finset.mem_filter.mp hc).2
          have := (nonempty_iso_pathGraph_of_light_connectedComponent c hl).2.1
          rw [card_compEdges]; omega, Finset.sum_const, smul_eq_mul, mul_comm]
  have he2 := hEC_le 2; have he3 := hEC_le 3
  have he_le : Y.edgeFinset.card ≤ p_heavy * p_heavy + (Ck 2).card + 2 * (Ck 3).card :=
    (Finset.card_le_card hE_sub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega)))
  exact ⟨hr1, hr2, hr3, by omega, by omega⟩

/-- **`ν = 1` edit bound**: `Y` is within `(B_heavy + 5 * M)^2` edits of
`maximalUnion (pathGraph 1) |U|` up to isomorphism. -/
theorem exists_iso_edgeEditDist_maximalUnion_one_of_bounds {U : Type*} [Fintype U]
    {B_heavy M : ℕ} (Y : SimpleGraph U)
    (hheavy : { u : U | ¬ (4 * (Y.connectedComponentMk u).toSimpleGraph.edgeSet.ncard <
        3 * Nat.card (Y.connectedComponentMk u)) }.ncard ≤ B_heavy)
    (hp2 : { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g pathGraph 2) }.ncard ≤ M)
    (hp3 : { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g pathGraph 3) }.ncard ≤ M) :
    ∃ Y' : SimpleGraph (Fin (Fintype.card U)), ∃ _ : DecidableRel Y'.Adj, Nonempty (Y ≃g Y') ∧
      edgeEditDist Y' (maximalUnion (pathGraph 1) (Fintype.card U)) ≤
        (B_heavy + 5 * M) * (B_heavy + 5 * M) := by
  classical have ⟨hr1, _, _, _, _⟩ := light_component_counts Y
  exact exists_iso_edgeEditDist_maximalUnion_le (by decide) Y (by omega)

/-- **`ν = 2` edit bound (reusable for Section 2.4 `Q = 1/2`)**: under single-edge saturation inside
`Y` and `B_heavy^2 + 3 * M < e(Y)`, `Y` is within `(B_heavy + 3 * M + 1)^2` edits of
`maximalUnion (pathGraph 2) |U|`. -/
theorem exists_iso_edgeEditDist_maximalUnion_two_of_add_edge {U : Type*} [Fintype U] {k B_heavy : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite) {Y : SimpleGraph U}
    [DecidableRel Y.Adj] (hfree : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y))
    (hheavy : { u : U | ¬ (4 * (Y.connectedComponentMk u).toSimpleGraph.edgeSet.ncard <
        3 * Nat.card (Y.connectedComponentMk u)) }.ncard ≤ B_heavy)
    (hp3 : { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g pathGraph 3) }.ncard ≤
      familyMaxOrder ℱ hfin)
    (hadd : ∀ u v : U, u ≠ v → ¬ Y.Adj u v →
      ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join (Y ⊔ SimpleGraph.edge u v)))
    (he : B_heavy * B_heavy + 3 * familyMaxOrder ℱ hfin < Y.edgeFinset.card) :
    ∃ Y' : SimpleGraph (Fin (Fintype.card U)), ∃ _ : DecidableRel Y'.Adj, Nonempty (Y ≃g Y') ∧
      edgeEditDist Y' (maximalUnion (pathGraph 2) (Fintype.card U)) ≤
        (B_heavy + 3 * familyMaxOrder ℱ hfin + 1) * (B_heavy + 3 * familyMaxOrder ℱ hfin + 1) := by
  have ⟨_, hr2, _, he_ub, _⟩ := light_component_counts Y
  have hhh : _ ≤ B_heavy * B_heavy := Nat.mul_le_mul hheavy hheavy
  have hc1 := card_isolated_le_one_of_add_edge hfin hfree (by omega) hadd
  exact exists_iso_edgeEditDist_maximalUnion_le (by decide) Y (by omega)

/-- **`ν = 3` edit bound (reusable for Section 2.4 `Q = 2/3`)**: under `≤ 3`-edit local optimality
and `|U| + 2 * B_heavy^2 + 2 * (M + 1) ≤ 2 * e(Y)`, `Y` is within `(B_heavy + 5)^2` edits of
`maximalUnion (pathGraph 3) |U|`. -/
theorem exists_iso_edgeEditDist_maximalUnion_three_of_local_opt {U : Type*} [Fintype U]
    [DecidableEq U] {k B_heavy : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite)
    {Y : SimpleGraph U} [DecidableRel Y.Adj]
    (hfree : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y))
    (hheavy : { u : U | ¬ (4 * (Y.connectedComponentMk u).toSimpleGraph.edgeSet.ncard <
        3 * Nat.card (Y.connectedComponentMk u)) }.ncard ≤ B_heavy)
    (hloc : ∀ Y' : SimpleGraph U, ∀ [DecidableRel Y'.Adj], edgeEditDist Y Y' ≤ 3 →
      Y.edgeFinset.card < Y'.edgeFinset.card → ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y'))
    (he : Fintype.card U + 2 * (B_heavy * B_heavy) + 2 * (familyMaxOrder ℱ hfin + 1) ≤
      2 * Y.edgeFinset.card) :
    ∃ Y' : SimpleGraph (Fin (Fintype.card U)), ∃ _ : DecidableRel Y'.Adj, Nonempty (Y ≃g Y') ∧
      edgeEditDist Y' (maximalUnion (pathGraph 3) (Fintype.card U)) ≤
        (B_heavy + 5) * (B_heavy + 5) := by
  have ⟨_, _, hr3, _, he2_ub⟩ := light_component_counts Y
  have hhh : _ ≤ B_heavy * B_heavy := Nat.mul_le_mul hheavy hheavy
  have hvlt := ncard_lt_three_verts_le_five_of_local_opt hfin hfree (by omega) hloc
  exact exists_iso_edgeEditDist_maximalUnion_le (by decide) Y (by omega)

/-! ### 3. Synchronized Classification, Edge-Extremal Structure, and Non-Vacuity Witness -/

private noncomputable def caseDNu (k : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (hfin : ℱ.Finite) : ℕ :=
  let M := familyMaxOrder ℱ hfin
  @ite _ (FamilyFree ℱ
      ((⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : Fin (M + 1) ↦ pathGraph 3)))
    (Classical.propDecidable _) 3
    (@ite _ (FamilyFree ℱ
        ((⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : Fin (M + 1) ↦ pathGraph 2)))
      (Classical.propDecidable _) 2 1)

private noncomputable def caseDBound (k N₀ : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (hfin : ℱ.Finite) (Q C₀ : ℝ) : ℕ :=
  let Bh := max N₀ ⌈(|Q| * (k : ℝ) + max 0 C₀) / (3 / 4 - Q)⌉₊; let M := familyMaxOrder ℱ hfin
  max ((Bh + 5 * M + 5) * (Bh + 5 * M + 5)) (2 * (Bh * Bh) + 3 * M + 2)

private lemma caseD_edit_Y {U : Type*} [Fintype U] [DecidableEq U] {k N₀ : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite) {Q C₀ : ℝ} (hQ : Q < 3 / 4)
    (hN₀ : ∀ n : ℕ, N₀ ≤ n →
      (exContains n (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ : ℝ) ≤
        (k.choose 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ) + Q * (n : ℝ) + C₀)
    (Y : SimpleGraph U) [DecidableRel Y.Adj]
    (hfreeY : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y)) :
    let ν := caseDNu k ℱ hfin; let B := caseDBound k N₀ ℱ hfin Q C₀
    (ν = 1 → Y.edgeFinset.card ≤ B ∧ ∃ Y' : SimpleGraph (Fin (Fintype.card U)),
      ∃ _ : DecidableRel Y'.Adj, Nonempty (Y ≃g Y') ∧
        edgeEditDist Y' (maximalUnion (pathGraph 1) (Fintype.card U)) ≤ B) ∧
    (ν = 2 → IsFamilySaturated ℱ ((⊤ : SimpleGraph (Fin k)).join Y) → B < Y.edgeFinset.card →
      ∃ Y' : SimpleGraph (Fin (Fintype.card U)), ∃ _ : DecidableRel Y'.Adj, Nonempty (Y ≃g Y') ∧
        edgeEditDist Y' (maximalUnion (pathGraph 2) (Fintype.card U)) ≤ B) ∧
    (ν = 3 → (∀ Z : SimpleGraph U, ∀ [DecidableRel Z.Adj], edgeEditDist Y Z ≤ 3 →
        Y.edgeFinset.card < Z.edgeFinset.card → ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Z)) →
      Fintype.card U + B ≤ 2 * Y.edgeFinset.card →
      ∃ Y' : SimpleGraph (Fin (Fintype.card U)), ∃ _ : DecidableRel Y'.Adj, Nonempty (Y ≃g Y') ∧
        edgeEditDist Y' (maximalUnion (pathGraph 3) (Fintype.card U)) ≤ B) := by
  dsimp only
  set Bh : ℕ := max N₀ ⌈(|Q| * (k : ℝ) + max 0 C₀) / (3 / 4 - Q)⌉₊
  set M : ℕ := familyMaxOrder ℱ hfin; set B : ℕ := caseDBound k N₀ ℱ hfin Q C₀
  have hBh := heavy_verts_le_of_exContains_bound_at hQ hN₀ Y hfreeY
  have hB_max1 : (Bh + 5 * M + 5) * (Bh + 5 * M + 5) ≤ B := le_max_left _ _
  have hB_max2 : 2 * (Bh * Bh) + 3 * M + 2 ≤ B := le_max_right _ _
  by_cases hP3 : FamilyFree ℱ
      ((⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : Fin (M + 1) ↦ pathGraph 3))
  · have hν3 : caseDNu k ℱ hfin = 3 := by simp only [caseDNu, M, hP3, ↓reduceIte]
    refine ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ hloc he ↦ ?_⟩
    obtain ⟨Y', hdec, hiso, hdist⟩ := exists_iso_edgeEditDist_maximalUnion_three_of_local_opt
      (B_heavy := Bh) hfin hfreeY hBh hloc (by dsimp only [M] at hB_max2; omega)
    exact ⟨Y', hdec, hiso, hdist.trans ((Nat.mul_le_mul (by omega) (by omega)).trans hB_max1)⟩
  · by_cases hP2 : FamilyFree ℱ
        ((⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : Fin (M + 1) ↦ pathGraph 2))
    · have hν2 : caseDNu k ℱ hfin = 2 := by simp only [caseDNu, M, hP3, hP2, ↓reduceIte]
      refine ⟨fun _ ↦ by omega, fun _ hsat he ↦ ?_, fun _ ↦ by omega⟩
      obtain ⟨Y', hdec, hiso, hdist⟩ := exists_iso_edgeEditDist_maximalUnion_two_of_add_edge
        (B_heavy := Bh) hfin hfreeY hBh (ncard_components_iso_le_familyMaxOrder hfin hfreeY hP3)
        (not_familyFree_join_sup_edge_of_familySaturated hsat) (by dsimp only [M] at hB_max2; omega)
      exact ⟨Y', hdec, hiso, hdist.trans ((Nat.mul_le_mul (by dsimp only [M]; omega)
        (by dsimp only [M]; omega)).trans hB_max1)⟩
    · have hν1 : caseDNu k ℱ hfin = 1 := by simp only [caseDNu, M, hP3, hP2, ↓reduceIte]
      refine ⟨fun _ ↦ ?_, fun _ ↦ by omega, fun _ ↦ by omega⟩
      obtain ⟨Y', hdec, ⟨eY⟩, hdist⟩ := exists_iso_edgeEditDist_maximalUnion_one_of_bounds
        (B_heavy := Bh) (M := M) Y hBh (ncard_components_iso_le_familyMaxOrder hfin hfreeY hP2)
        (ncard_components_iso_le_familyMaxOrder hfin hfreeY hP3)
      have hdistB : edgeEditDist Y' (maximalUnion (pathGraph 1) (Fintype.card U)) ≤ B :=
        hdist.trans ((Nat.mul_le_mul (by omega) (by omega)).trans hB_max1)
      have hP1_e : (pathGraph 1).edgeFinset.card = 0 := by decide
      have hmu0 : (maximalUnion (pathGraph 1) (Fintype.card U)).edgeFinset.card = 0 := by
        rw [card_edgeFinset_maximalUnion (by decide) (pathGraph 1), hP1_e, mul_zero]
      have hle := card_edgeFinset_le_add_edgeEditDist Y'
        (maximalUnion (pathGraph 1) (Fintype.card U))
      exact ⟨by rw [eY.card_edgeFinset_eq]; omega, Y', hdec, ⟨eY⟩, hdistB⟩

/-- **Synchronized Section 2.1 + Section 2.4 classification**: under the finite-family sub-`3/4`
hypotheses on `X n` (`K_k + X n ∈ EX^{K_{k, n - k}}(n, ℱ)` and `e(X n) ≤ Q n + C₀` with `Q < 3/4`),
there exist a single fixed `ν ∈ {1, 2, 3}` and constant `B : ℕ` simultaneously bounding edits for
`X n` and for every finite `ℱ`-free join `K_k + Y`. -/
theorem exists_maximalUnion_edit_of_local_opt_join.{u} {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite) {Q : ℝ} (hQ : Q < 3 / 4)
    (X : ∀ n : ℕ, SimpleGraph (Fin (n - k))) [∀ n, DecidableRel (X n).Adj]
    (hEX : ∀ᶠ n in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n)))
    (hX_edges : ∃ C₀ : ℝ, ∀ᶠ n in Filter.atTop, ((X n).edgeFinset.card : ℝ) ≤ Q * (n : ℝ) + C₀) :
    ∃ ν ∈ ({1, 2, 3} : Set ℕ), ∃ B : ℕ,
      (∀ᶠ n in Filter.atTop, ∃ X' : SimpleGraph (Fin (n - k)), ∃ _ : DecidableRel X'.Adj,
        Nonempty (X n ≃g X') ∧ edgeEditDist X' (maximalUnion (pathGraph ν) (n - k)) ≤ B) ∧
      (∀ {U : Type u} [Fintype U] [DecidableEq U] (Y : SimpleGraph U) [DecidableRel Y.Adj],
        FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) →
          (ν = 1 → Y.edgeFinset.card ≤ B ∧ ∃ Y' : SimpleGraph (Fin (Fintype.card U)),
            ∃ _ : DecidableRel Y'.Adj, Nonempty (Y ≃g Y') ∧
              edgeEditDist Y' (maximalUnion (pathGraph 1) (Fintype.card U)) ≤ B) ∧
          (ν = 2 → IsFamilySaturated ℱ ((⊤ : SimpleGraph (Fin k)).join Y) → B < Y.edgeFinset.card →
            ∃ Y' : SimpleGraph (Fin (Fintype.card U)), ∃ _ : DecidableRel Y'.Adj,
              Nonempty (Y ≃g Y') ∧
                edgeEditDist Y' (maximalUnion (pathGraph 2) (Fintype.card U)) ≤ B) ∧
          (ν = 3 → (∀ Z : SimpleGraph U, ∀ [DecidableRel Z.Adj], edgeEditDist Y Z ≤ 3 →
            Y.edgeFinset.card < Z.edgeFinset.card →
              ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Z)) →
            Fintype.card U + B ≤ 2 * Y.edgeFinset.card →
            ∃ Y' : SimpleGraph (Fin (Fintype.card U)), ∃ _ : DecidableRel Y'.Adj,
              Nonempty (Y ≃g Y') ∧
                edgeEditDist Y' (maximalUnion (pathGraph 3) (Fintype.card U)) ≤ B)) := by
  obtain ⟨C₀, hC₀⟩ := hX_edges
  have hex_ub : ∀ᶠ n in Filter.atTop,
      (exContains n (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ : ℝ) ≤
        (k.choose 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ) + Q * (n : ℝ) + C₀ := by
    refine (hEX.and (hC₀.and (Filter.eventually_ge_atTop k))).mono fun n ⟨hexn, hcn, hkn⟩ ↦ ?_
    obtain ⟨_, _, heq⟩ := isGraphInEXContains_iff.mp hexn
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hkn,
      card_edgeFinset_join_top, Fintype.card_fin] at heq; rw [← heq]; push_cast; linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hex_ub
  set B := caseDBound k N₀ ℱ hfin Q C₀; set M := familyMaxOrder ℱ hfin
  have hmem : caseDNu k ℱ hfin ∈ ({1, 2, 3} : Set ℕ) := by dsimp [caseDNu]; split_ifs <;> simp
  refine ⟨caseDNu k ℱ hfin, hmem, B, ?_, fun Y _ hfreeY ↦ caseD_edit_Y hfin hQ hN₀ Y hfreeY⟩
  have hP2_e : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hP3_e : (pathGraph 3).edgeFinset.card = 2 := by decide
  refine (hEX.and (Filter.eventually_ge_atTop (k + 3 * B + 12))).mono fun n ⟨hexn, hn⟩ ↦ ?_
  have hY := caseD_edit_Y hfin hQ hN₀ (X n) (isGraphInEXContains_iff.mp hexn).2.1
  have hmu_bound : ∀ {ν : ℕ} (hν : 1 ≤ ν), FamilyFree ℱ
      ((⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : Fin (M + 1) ↦ pathGraph ν)) →
      (maximalUnion (pathGraph ν) (n - k)).edgeFinset.card ≤ (X n).edgeFinset.card := fun hν hP ↦ by
    by_contra! hlt; exact not_familyFree_join_of_isGraphInEXContains_of_lt ⟨Copy.id _⟩ hexn _ hlt
      (familyFree_join_maximalUnion_of_sigmaGraph hν hfin hP (n - k))
  by_cases hP3 : FamilyFree ℱ
      ((⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : Fin (M + 1) ↦ pathGraph 3))
  · have hν : caseDNu k ℱ hfin = 3 := by simp only [caseDNu, M, hP3, ↓reduceIte]
    have hmu_le := hmu_bound (by decide) hP3
    rw [card_edgeFinset_maximalUnion (by decide) (pathGraph 3) (n - k), hP3_e] at hmu_le
    have hres := hY.2.2 hν
      (fun Z _ _ hlt ↦ not_familyFree_join_of_isGraphInEXContains_of_lt ⟨Copy.id _⟩ hexn Z hlt)
      (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at hres; rwa [hν]
  · by_cases hP2 : FamilyFree ℱ
        ((⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : Fin (M + 1) ↦ pathGraph 2))
    · have hν : caseDNu k ℱ hfin = 2 := by simp only [caseDNu, M, hP3, hP2, ↓reduceIte]
      have hmu_le := hmu_bound (by decide) hP2
      rw [card_edgeFinset_maximalUnion (by decide) (pathGraph 2) (n - k), hP2_e, mul_one] at hmu_le
      have hres := hY.2.1 hν (familySaturated_of_isGraphInEXContains hexn) (by omega)
      rw [Fintype.card_fin] at hres; rwa [hν]
    · have hν : caseDNu k ℱ hfin = 1 := by simp only [caseDNu, M, hP3, hP2, ↓reduceIte]
      have hres := (hY.1 hν).2; rw [Fintype.card_fin] at hres; rwa [hν]

/-- **Edge-extremal `maximalUnion` structure**: under the finite-family sub-`3/4` assumptions
(`K_k + X n ∈ EX^{K_{k, n - k}}(n, ℱ)` eventually, `e(X n) ≤ Q * n + C₀` with `Q < 3 / 4`, and
`ℱ.Finite`), there exist `ν ∈ {1, 2, 3}` and `B : ℕ` such that for all sufficiently large `n`,
`X n` is isomorphic to a graph on `Fin (n - k)` within `B` edge edits of
`maximalUnion (pathGraph ν) (n - k)`. -/
theorem exists_maximalUnion_edit_of_exContains_join {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite) {Q : ℝ} (hQ : Q < 3 / 4)
    (X : ∀ n : ℕ, SimpleGraph (Fin (n - k))) [∀ n, DecidableRel (X n).Adj]
    (hEX : ∀ᶠ n in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n)))
    (hX_edges : ∃ C₀ : ℝ, ∀ᶠ n in Filter.atTop, ((X n).edgeFinset.card : ℝ) ≤ Q * (n : ℝ) + C₀) :
    ∃ ν ∈ ({1, 2, 3} : Set ℕ), ∃ B : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ X' : SimpleGraph (Fin (n - k)), ∃ _ : DecidableRel X'.Adj,
        Nonempty (X n ≃g X') ∧ edgeEditDist X' (maximalUnion (pathGraph ν) (n - k)) ≤ B := by
  obtain ⟨ν, hν, B, hX, _⟩ := exists_maximalUnion_edit_of_local_opt_join.{0} hfin hQ X hEX hX_edges
  exact ⟨ν, hν, B, hX⟩

/-- **Density quantization (`Q' ∈ {0, 1 / 2, 2 / 3}`)**: under the assumptions of
`exists_maximalUnion_edit_of_exContains_join`, there exist `Q' ∈ ({0, 1 / 2, 2 / 3} : Set ℝ)` and
`C₁ ≥ 0` such that `|((X n).edgeFinset.card : ℝ) - Q' * n| ≤ C₁` for all sufficiently large `n`. -/
theorem exists_density_zero_half_two_thirds_of_case_d {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite) {Q : ℝ} (hQ : Q < 3 / 4)
    (X : ∀ n : ℕ, SimpleGraph (Fin (n - k))) [∀ n, DecidableRel (X n).Adj]
    (hEX : ∀ᶠ n in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n)))
    (hX_edges : ∃ C₀ : ℝ, ∀ᶠ n in Filter.atTop, ((X n).edgeFinset.card : ℝ) ≤ Q * (n : ℝ) + C₀) :
    ∃ Q' ∈ ({0, 1 / 2, 2 / 3} : Set ℝ), ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ n in Filter.atTop,
      |((X n).edgeFinset.card : ℝ) - Q' * (n : ℝ)| ≤ C₁ := by
  obtain ⟨ν, hν, B, hev⟩ := exists_maximalUnion_edit_of_exContains_join hfin hQ X hEX hX_edges
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hν; have hν_pos : 1 ≤ ν := by omega
  have hPe : (pathGraph ν).edgeFinset.card = ν - 1 := by rcases hν with rfl | rfl | rfl <;> decide
  let Q' : ℝ := ((ν - 1 : ℕ) : ℝ) / (ν : ℝ)
  have hQ'_mem : Q' ∈ ({0, 1 / 2, 2 / 3} : Set ℝ) := by
    rcases hν with rfl | rfl | rfl <;> norm_num [Q']
  refine ⟨Q', hQ'_mem, (B : ℝ) + (k : ℝ) + (ν : ℝ), by positivity,
    (hev.and (Filter.eventually_ge_atTop k)).mono fun n ⟨⟨X', _, ⟨eX⟩, hdist⟩, hkn⟩ ↦ ?_⟩
  have habs := abs_sub_card_edgeFinset_le_edgeEditDist X' (maximalUnion (pathGraph ν) (n - k))
  rw [card_edgeFinset_maximalUnion hν_pos (pathGraph ν), hPe, abs_le] at habs
  have hdiv1 : ν * ((n - k) / ν) ≤ n - k := Nat.mul_div_le (n - k) ν
  have hdiv2 : n - k ≤ ν * ((n - k) / ν) + ν := by
    have := Nat.div_add_mod (n - k) ν; have := Nat.mod_lt (n - k) hν_pos; omega
  have hmul1 : ν * X'.edgeFinset.card ≤ (n - k) * (ν - 1) + ν * B :=
    (Nat.mul_le_mul_left ν (by omega : X'.edgeFinset.card ≤ ((n - k) / ν) * (ν - 1) + B)).trans
      (by rw [mul_add, ← mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hdiv1) _)
  have hmul2 : (n - k) * (ν - 1) ≤ ν * X'.edgeFinset.card + ν * B + ν * ν := by
    set q := (n - k) / ν; have h2 : q * (ν - 1) ≤ X'.edgeFinset.card + B := by omega
    refine (Nat.mul_le_mul_right _ hdiv2).trans ?_
    rw [show (ν * q + ν) * (ν - 1) = ν * (q * (ν - 1)) + ν * (ν - 1) by ring,
      show ν * X'.edgeFinset.card + ν * B + ν * ν = ν * (X'.edgeFinset.card + B) + ν * ν by ring]
    exact Nat.add_le_add (Nat.mul_le_mul_left ν h2) (Nat.mul_le_mul_left ν (Nat.sub_le ν 1))
  have hν_r : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
  have hν_le : ((ν - 1 : ℕ) : ℝ) ≤ (ν : ℝ) := by exact_mod_cast Nat.sub_le ν 1
  have hr1 : (ν : ℝ) * (X'.edgeFinset.card : ℝ) ≤
      ((n : ℝ) - (k : ℝ)) * ((ν - 1 : ℕ) : ℝ) + (ν : ℝ) * (B : ℝ) := by
    rw [← Nat.cast_sub hkn]; exact_mod_cast hmul1
  have hr2 : ((n : ℝ) - (k : ℝ)) * ((ν - 1 : ℕ) : ℝ) ≤
      (ν : ℝ) * (X'.edgeFinset.card : ℝ) + (ν : ℝ) * (B : ℝ) + (ν : ℝ) * (ν : ℝ) := by
    rw [← Nat.cast_sub hkn]; exact_mod_cast hmul2
  rw [eX.card_edgeFinset_eq, abs_le]
  have hQd : Q' * (n : ℝ) * (ν : ℝ) = (n : ℝ) * ((ν - 1 : ℕ) : ℝ) := by
    dsimp [Q']; field_simp [hν_r.ne']
  have hkmul := mul_le_mul_of_nonneg_left hν_le (Nat.cast_nonneg k)
  exact ⟨le_of_mul_le_mul_left (by nlinarith) hν_r, le_of_mul_le_mul_left (by nlinarith) hν_r⟩

private def witnessC4 : SimpleGraph (Fin 4) where
  Adj i j := i.val % 2 ≠ j.val % 2; symm.symm _ _ h := h.symm; loopless.irrefl _ h := h rfl

private instance instDecidableRelWitnessC4 : DecidableRel witnessC4.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val % 2 ≠ j.val % 2))

private lemma witnessC4_isContained_of_four {V : Type*} {G : SimpleGraph V} {v₀ x w₁ w₂ : V}
    (hv1 : G.Adj v₀ w₁) (hv2 : G.Adj v₀ w₂) (hx1 : G.Adj x w₁) (hx2 : G.Adj x w₂)
    (h02 : v₀ ≠ x) (h13 : w₁ ≠ w₂) : witnessC4 ⊑ G := by
  have h01 := G.ne_of_adj hv1; have h03 := G.ne_of_adj hv2
  have h21 := G.ne_of_adj hx1; have h23 := G.ne_of_adj hx2
  let f : Fin 4 → V | 0 => v₀ | 1 => w₁ | 2 => x | 3 => w₂
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun a b heq ↦ ?_⟩⟩
  · fin_cases a <;> fin_cases b <;> simp [witnessC4] at hab <;> dsimp [f]
    exacts [hv1, hv2, hv1.symm, hx1.symm, hx1, hx2, hv2.symm, hx2.symm]
  · fin_cases a <;> fin_cases b <;> dsimp [f] at heq <;> first
      | rfl | exact (h01 heq).elim | exact (h02 heq).elim | exact (h03 heq).elim
      | exact (h01 heq.symm).elim | exact (h02 heq.symm).elim | exact (h03 heq.symm).elim
      | exact (h21.symm heq).elim | exact (h13 heq).elim | exact (h21 heq).elim
      | exact (h23 heq).elim | exact (h13.symm heq).elim | exact (h23.symm heq).elim

/-- Non-vacuity witness on a non-degenerate matching family (`k = 1`, `Q = 1 / 2`, `ν = 2`):
`ℱ = {⟨4, C₄⟩}` and `X n = maximalUnion (pathGraph 2) (n - 1)` satisfy all Case (d) assumptions with
`e(X 5) = 2`. -/
theorem edgeExtremalStructure_matching_witness :
    ∃ ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)),
      let X : ∀ n : ℕ, SimpleGraph (Fin (n - 1)) := fun n ↦ maximalUnion (pathGraph 2) (n - 1)
      ℱ.Finite ∧ ¬ FamilyFree ℱ (completeBipartiteGraph (Fin 2) ℕ) ∧
        (∀ᶠ n in Filter.atTop, IsGraphInEXContains (completeBipartiteGraph (Fin 1) (Fin (n - 1)))
          ℱ ((⊤ : SimpleGraph (Fin 1)).join (X n))) ∧
        (∀ n : ℕ, ((X n).edgeFinset.card : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ)) ∧
        (X 5).edgeFinset.card = 2 := by
  refine ⟨{(⟨4, witnessC4⟩ : Σ m : ℕ, SimpleGraph (Fin m))}, ?_⟩; dsimp only
  have hP2_e : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hP2_d : (pathGraph 2).maxDegree ≤ 1 :=
    maxDegree_le_of_forall_degree_le _ _ fun v ↦ by fin_cases v <;> decide
  have hno2 : ∀ (n : ℕ) (u v₁ v₂ : Fin (n - 1)), v₁ ≠ v₂ →
      (maximalUnion (pathGraph 2) (n - 1)).Adj u v₁ →
      (maximalUnion (pathGraph 2) (n - 1)).Adj u v₂ → False := fun n u v₁ v₂ hv12 h1 h2 ↦ by
    have hcard2 := Finset.card_le_card (s := {v₁, v₂})
      (t := (maximalUnion (pathGraph 2) (n - 1)).neighborFinset u) fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with hx1 | hx'
        · rw [hx1]; exact ((maximalUnion (pathGraph 2) (n - 1)).mem_neighborFinset u v₁).mpr h1
        · rw [Finset.mem_singleton.mp hx']
          exact ((maximalUnion (pathGraph 2) (n - 1)).mem_neighborFinset u v₂).mpr h2
    rw [Finset.card_pair hv12, card_neighborFinset_eq_degree] at hcard2
    have := (degree_maximalUnion_le (pathGraph 2) (n - 1) u).trans hP2_d; omega
  have hfree_join : ∀ n : ℕ, FamilyFree {(⟨4, witnessC4⟩ : Σ m : ℕ, SimpleGraph (Fin m))}
      ((⊤ : SimpleGraph (Fin 1)).join (maximalUnion (pathGraph 2) (n - 1))) := by
    intro n; rw [familyFree_iff]; rintro F hF ⟨c⟩; rw [Set.mem_singleton_iff] at hF; subst hF
    have unInr : ∀ {w : Fin 4}, c w ≠ .inl 0 → ∃ u, c w = .inr u := fun {w} hw ↦ by
      cases hcw : c w with
      | inl z => exact (hw (hcw.trans (congrArg Sum.inl (Subsingleton.elim z 0)))).elim
      | inr u => exact ⟨u, rfl⟩
    have hno3 : ∀ a b₁ b₂ : Fin 4, b₁ ≠ b₂ → witnessC4.Adj a b₁ → witnessC4.Adj a b₂ →
        c a ≠ .inl 0 → c b₁ ≠ .inl 0 → c b₂ ≠ .inl 0 → False :=
      fun a b₁ b₂ hb had1 had2 ha hb1 hb2 ↦ by
        obtain ⟨u, hca⟩ := unInr ha; obtain ⟨v₁, hcb1⟩ := unInr hb1; obtain ⟨v₂, hcb2⟩ := unInr hb2
        have hv12 : v₁ ≠ v₂ :=
          fun h ↦ hb (c.injective (hcb1.trans (congrArg Sum.inr h) |>.trans hcb2.symm))
        have hu1 := c.toHom.map_adj had1
        have hu2 := c.toHom.map_adj had2
        simp only [Copy.toHom_apply, hca, hcb1, hcb2, join_adj_inr] at hu1 hu2
        exact hno2 n u v₁ v₂ hv12 hu1 hu2
    have hne : ∀ {x y : Fin 4}, x ≠ y → c y = .inl 0 → c x ≠ .inl 0 :=
      fun hxy hy hx ↦ hxy (c.injective (hx.trans hy.symm))
    by_cases hc0 : c 0 = .inl 0
    · exact hno3 2 1 3 (by decide) (by decide) (by decide) (hne (by decide) hc0)
        (hne (by decide) hc0) (hne (by decide) hc0)
    · by_cases hc2 : c 2 = .inl 0
      · exact hno3 0 1 3 (by decide) (by decide) (by decide) hc0 (hne (by decide) hc2)
          (hne (by decide) hc2)
      · by_cases hc1 : c 1 = .inl 0
        · exact hno3 3 0 2 (by decide) (by decide) (by decide) (hne (by decide) hc1) hc0 hc2
        · exact hno3 1 0 2 (by decide) (by decide) (by decide) hc1 hc0 hc2
  refine ⟨Set.finite_singleton _, fun hfree ↦ hfree ⟨4, witnessC4⟩ (Set.mem_singleton _)
    (witnessC4_isContained_of_four (v₀ := .inl 0) (x := .inl 1) (w₁ := .inr 0) (w₂ := .inr 1)
      (by simp) (by simp) (by simp) (by simp) (by decide) (by decide)), ?_, ?_, ?_⟩
  · refine (Filter.eventually_ge_atTop 2).mono fun n hn ↦ ?_
    classical
    rw [isGraphInEXContains_isExtremal_iff]
    refine ⟨⟨⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top 1 _)⟩, hfree_join n⟩, ?_⟩
    intro G _ ⟨⟨φ⟩, hGfree⟩
    let v₀ : Fin 1 ⊕ Fin (n - 1) := φ (.inl 0)
    let R : Finset (Fin 1 ⊕ Fin (n - 1)) := Finset.univ.erase v₀
    let Rset : Set (Fin 1 ⊕ Fin (n - 1)) := R
    have hR_card : R.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]; omega
    have hφ_surj : Function.Surjective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, rfl⟩ |>.2
    have hv₀_adj : ∀ u ∈ R, G.Adj v₀ u := fun u hu ↦ by
      obtain ⟨w, rfl⟩ := hφ_surj u; rcases w with z | _
      exacts [((Finset.mem_erase.mp hu).1 (congrArg φ (congrArg Sum.inl
        (Subsingleton.elim z 0)))).elim, φ.toHom.map_adj (by simp)]
    have hR_deg : ∀ x : Rset, (G.induce Rset).degree x ≤ 1 := fun x ↦ by
      by_contra! hgt; rw [← card_neighborFinset_eq_degree] at hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp hgt
      exact hGfree ⟨4, witnessC4⟩ (Set.mem_singleton _)
        (witnessC4_isContained_of_four (hv₀_adj w₁.1 w₁.2) (hv₀_adj w₂.1 w₂.2)
          (induce_adj.mp (((G.induce Rset).mem_neighborFinset x w₁).mp hw₁))
          (induce_adj.mp (((G.induce Rset).mem_neighborFinset x w₂).mp hw₂))
          (fun h ↦ (Finset.mem_erase.mp x.2).1 h.symm) (fun h ↦ hw12 (Subtype.ext h)))
    have hR_edges : 2 * (G.induce Rset).edgeFinset.card ≤ n - 1 := by
      have hhs := (G.induce Rset).sum_degrees_eq_twice_card_edges
      have hsum_le : ∑ x : Rset, (G.induce Rset).degree x ≤ ∑ _x : Rset, 1 :=
        Finset.sum_le_sum fun x _ ↦ hR_deg x
      have hcardR_coe : Fintype.card Rset = R.card :=
        (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)).trans
          (Fintype.card_coe R)
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, hcardR_coe, hR_card,
        hhs] at hsum_le; exact hsum_le
    let E₀ : Finset (Sym2 (Fin 1 ⊕ Fin (n - 1))) := G.edgeFinset.filter fun e ↦ v₀ ∈ e
    let E_R : Finset (Sym2 (Fin 1 ⊕ Fin (n - 1))) := (G.induce Rset).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hG_sub : G.edgeFinset ⊆ E₀ ∪ E_R := by
      intro e he; induction e using Sym2.ind with | _ u w =>
      by_cases hv : v₀ ∈ s(u, w)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hv⟩)
      · simp only [Sym2.mem_iff, not_or] at hv; exact Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨s(⟨u, Finset.mem_erase.mpr ⟨Ne.symm hv.1, Finset.mem_univ u⟩⟩,
             ⟨w, Finset.mem_erase.mpr ⟨Ne.symm hv.2, Finset.mem_univ w⟩⟩),
           (G.induce Rset).mem_edgeFinset.mpr (G.mem_edgeFinset.mp he), rfl⟩)
    have hE₀_le : E₀.card ≤ n - 1 := (Finset.card_le_card (s := E₀)
      (t := R.image fun u ↦ s(v₀, u)) fun e he ↦ by
        obtain ⟨heG, hv⟩ := Finset.mem_filter.mp he; induction e using Sym2.ind with | _ u w =>
        have hne := G.ne_of_adj (G.mem_edgeFinset.mp heG)
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [
          exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩, rfl⟩;
          exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩,
            Sym2.eq_swap⟩]).trans (Finset.card_image_le.trans_eq hR_card)
    have h1 := (Finset.card_le_card hG_sub).trans (Finset.card_union_le E₀ E_R)
    rw [Finset.card_map] at h1
    have hcongr : ∀ d₁ d₂ : DecidableRel
        ((⊤ : SimpleGraph (Fin 1)).join (maximalUnion (pathGraph 2) (n - 1))).Adj,
        (@edgeFinset _ _ (@fintypeEdgeSet _ _ _ d₁)).card =
          (@edgeFinset _ _ (@fintypeEdgeSet _ _ _ d₂)).card :=
      fun d₁ d₂ ↦ Subsingleton.elim d₁ d₂ ▸ rfl
    rw [hcongr _ (instDecidableRelJoinAdj _ _), card_edgeFinset_join_top, Fintype.card_fin,
      show (1 : ℕ).choose 2 = 0 from rfl, zero_add, one_mul,
      card_edgeFinset_maximalUnion (by decide) (pathGraph 2), hP2_e, mul_one]; omega
  · intro n; rw [card_edgeFinset_maximalUnion (by decide) (pathGraph 2), hP2_e, mul_one]
    have hcast : ((2 * ((n - 1) / 2) : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr ((Nat.mul_div_le (n - 1) 2).trans (Nat.sub_le n 1))
    push_cast at hcast; linarith
  · rw [card_edgeFinset_maximalUnion (by decide) (pathGraph 2), hP2_e, mul_one]

end Papers.arxiv_2401_07266
