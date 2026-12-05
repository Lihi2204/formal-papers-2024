module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.Defs
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Avoidability, Pair Density, and Berge-Acyclic 3-Graphs

This module formalizes Section 2.1 (avoidability, pair homomorphisms, `m_pair(H)`, and
`123`-inducibility), Lemma 2.7 (vertex-edge bound and shadow-cycle obstruction for connected
Berge-acyclic 3-graphs), and Proposition 4.4 / Lemma 4.5 (explicit construction of an 18-vertex,
22-edge 3-graph with `1 / 3 < m_pair(H) < 1 / 2`) from Conlon, Fox, Gunby, He, Mubayi, Suk, and
Verstraëte, *On Off-Diagonal Hypergraph Ramsey Numbers* (`arXiv:2404.02021`). All results use only
standard Lean axioms.
-/

namespace Papers.arxiv_2404_02021

open TauCeti.UniformHypergraph Finset

public section

/-! ## Section 1: Pair-Homomorphism & `mpair` API -/

/-- Support vertex set of a $3$-uniform hypergraph (all vertices lying in at least one edge). -/
def supportVerts {V : Type*} [DecidableEq V] (G : TauCeti.UniformHypergraph 3 V) : Finset V :=
  G.edges.biUnion id

lemma supportVerts_def {V : Type*} [DecidableEq V] (G : TauCeti.UniformHypergraph 3 V) :
    supportVerts G = G.edges.biUnion id := by rfl

/-- A $3$-uniform hypergraph is connected if it has at least one edge and its primal graph is
connected on its support vertices. -/
def IsConnectedThreeGraph {V : Type*} [DecidableEq V] (G : TauCeti.UniformHypergraph 3 V) : Prop :=
  G.edges.Nonempty ∧ ∀ u ∈ supportVerts G, ∀ v ∈ supportVerts G, G.primalGraph.Reachable u v

lemma isConnectedThreeGraph_iff {V : Type*} [DecidableEq V] {G : TauCeti.UniformHypergraph 3 V} :
    IsConnectedThreeGraph G ↔
      G.edges.Nonempty ∧
        ∀ u ∈ supportVerts G, ∀ v ∈ supportVerts G, G.primalGraph.Reachable u v := by rfl

private lemma finset_card_three_eq_orderEmb {V : Type*} [LinearOrder V] [DecidableEq V]
    (e : Finset V) (he : #e = 3) :
    e = {e.orderEmbOfFin he 0, e.orderEmbOfFin he 1, e.orderEmbOfFin he 2} := by
  ext x; simp only [mem_insert, mem_singleton]
  exact ⟨fun hx ↦ by
      rcases (range_orderEmbOfFin e he ▸ hx : x ∈ Set.range (e.orderEmbOfFin he)) with ⟨i, rfl⟩
      fin_cases i <;> simp,
    by rintro (rfl | rfl | rfl) <;> exact orderEmbOfFin_mem e he _⟩

private lemma sorted_triple_eq {V : Type*} [LinearOrder V] [DecidableEq V]
    {a b c x y z : V} (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (heq : ({a, b, c} : Finset V) = {x, y, z}) : a = x ∧ b = y ∧ c = z := by
  have h1 : a ∈ ({x, y, z} : Finset V) := heq ▸ by simp
  have h2 : b ∈ ({x, y, z} : Finset V) := heq ▸ by simp
  have h3 : c ∈ ({x, y, z} : Finset V) := heq ▸ by simp
  have h4 : x ∈ ({a, b, c} : Finset V) := heq.symm ▸ by simp
  have h5 : z ∈ ({a, b, c} : Finset V) := heq.symm ▸ by simp
  simp only [mem_insert, mem_singleton] at h1 h2 h3 h4 h5
  have hax : a = x := by
    rcases h1 with h | h | h <;> first | exact h | (exfalso; rcases h4 with h' | h' | h' <;> order)
  have hcz : c = z := by
    rcases h3 with h | h | h <;> first | exact h | (exfalso; rcases h5 with h' | h' | h' <;> order)
  exact ⟨hax, by rcases h2 with h | h | h <;> first | exact h | (exfalso; order), hcz⟩

private lemma pairHomEdgeOfFinset_eq_of_lt {V W : Type*} [LinearOrder V] [DecidableEq V]
    (f : Finset V → W) {u v w : V} (huv : u < v) (hvw : v < w)
    (he : #({u, v, w} : Finset V) = 3) :
    pairHomEdgeOfFinset f {u, v, w} he = (f {u, v}, f {v, w}, f {w, u}) := by
  set p := ({u, v, w} : Finset V).orderEmbOfFin he
  obtain ⟨h0, h1, h2⟩ := sorted_triple_eq (p.strictMono (by decide)) (p.strictMono (by decide))
    huv hvw (finset_card_three_eq_orderEmb _ he).symm
  rw [pairHomEdgeOfFinset_def]
  change (f {p 0, p 1}, f {p 1, p 2}, f {p 2, p 0}) = (f {u, v}, f {v, w}, f {w, u})
  rw [h0, h1, h2]

private lemma pairHomEdgeOfFinset_mem_edges {V W : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {G : OrientedThreeGraph W} {f : Finset V → W}
    (hf : IsPairHom H G f) {e : Finset V} (he : e ∈ H.edges) :
    pairHomEdgeOfFinset f e (H.edge_card e he) ∈ G.edges := by
  set hc := H.edge_card e he; set p := e.orderEmbOfFin hc; rw [pairHomEdgeOfFinset_def]
  exact (isPairHom_iff.mp hf) (p 0) (p 1) (p 2) (p.strictMono (by decide))
    (p.strictMono (by decide)) ((finset_card_three_eq_orderEmb e hc) ▸ he)

private lemma oriented_triple_eq_of_finset_eq {W : Type*} [DecidableEq W]
    {G : OrientedThreeGraph W} {t₁ t₂ : W × W × W}
    (ht₁ : t₁ ∈ G.edges) (ht₂ : t₂ ∈ G.edges)
    (heq : ({t₁.1, t₁.2.1, t₁.2.2} : Finset W) = {t₂.1, t₂.2.1, t₂.2.2}) : t₁ = t₂ := by
  rcases t₁ with ⟨a, b, c⟩; rcases t₂ with ⟨x, y, z⟩
  obtain ⟨hab, hbc, hac⟩ := G.distinct_coords (a, b, c) ht₁
  obtain ⟨hxy, hyz, hxz⟩ := G.distinct_coords (x, y, z) ht₂
  obtain ⟨h1, h2, h3, h4, h5⟩ := G.no_other_perm a b c ht₁
  have hx : x ∈ ({a, b, c} : Finset W) := heq ▸ by simp
  have hy : y ∈ ({a, b, c} : Finset W) := heq ▸ by simp
  have hz : z ∈ ({a, b, c} : Finset W) := heq ▸ by simp
  simp only [mem_insert, mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all

private lemma pair_mem_shadow_of_triple {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (he : ({a, b, c} : Finset V) ∈ H.edges) :
    ({a, b} : Finset V) ∈ H.shadow ∧ ({b, c} : Finset V) ∈ H.shadow ∧
      ({c, a} : Finset V) ∈ H.shadow := by
  refine ⟨?_, ?_, ?_⟩ <;> exact (mem_shadow_iff (by omega)).mpr
    ⟨by simp [hab, hbc, hac.symm], _, he, fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx ⊢; tauto⟩

/-- The unordered image $3$-graph `f(H) ⊆ G` of a pair homomorphism `f : ∂H → V(G)`. -/
def imageHypergraph {V W : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (G : OrientedThreeGraph W) (f : Finset V → W)
    (hf : IsPairHom H G f) : TauCeti.UniformHypergraph 3 W where
  edges := H.edges.attach.image fun e ↦
    let t := pairHomEdgeOfFinset f e.1 (H.edge_card e.1 e.2); ({t.1, t.2.1, t.2.2} : Finset W)
  edge_card := by
    intro e he; rcases mem_image.mp he with ⟨⟨e₀, he₀⟩, _, rfl⟩
    obtain ⟨h12, h23, h13⟩ := G.distinct_coords _ (pairHomEdgeOfFinset_mem_edges hf he₀)
    simp [card_insert_of_notMem, h12, h23, h13]

@[simp]
lemma imageHypergraph_edges {V W : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (G : OrientedThreeGraph W) (f : Finset V → W)
    (hf : IsPairHom H G f) :
    (imageHypergraph H G f hf).edges = H.edges.attach.image (fun e ↦
      let t := pairHomEdgeOfFinset f e.1 (H.edge_card e.1 e.2); ({t.1, t.2.1, t.2.2} : Finset W)) :=
  by rfl

private lemma erase_triple_eq {V : Type*} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ({a, b, c} : Finset V).erase c = {a, b} ∧ ({a, b, c} : Finset V).erase a = {b, c} ∧
    ({a, b, c} : Finset V).erase b = {c, a} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext y <;> simp only [mem_erase, mem_insert, mem_singleton] <;> grind

private lemma mem_shadow_three_iff {V : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {A : Finset V} :
    A ∈ H.shadow ↔ ∃ (e : Finset V) (he : e ∈ H.edges),
      let p := e.orderEmbOfFin (H.edge_card e he)
      A = {p 0, p 1} ∨ A = {p 1, p 2} ∨ A = {p 2, p 0} := by
  rw [mem_shadow_iff_exists_erase]; refine exists_congr fun e ↦ ?_
  by_cases he : e ∈ H.edges
  · simp only [he, true_and, exists_true_left]
    set p := e.orderEmbOfFin (H.edge_card e he)
    have heq : e = {p 0, p 1, p 2} := finset_card_three_eq_orderEmb e (H.edge_card e he)
    obtain ⟨h2, h0, h1⟩ := erase_triple_eq (p.strictMono (show (0 : Fin 3) < 1 by decide)).ne
      (p.strictMono (show (1 : Fin 3) < 2 by decide)).ne
      (p.strictMono (show (0 : Fin 3) < 2 by decide)).ne
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (by simpa [heq] using hx : x = p 0 ∨ x = p 1 ∨ x = p 2) with rfl | rfl | rfl <;>
        simp [heq, h0, h1, h2]
    · rintro (rfl | rfl | rfl)
      · exact ⟨p 2, by rw [heq]; simp, by rw [heq, h2]⟩
      · exact ⟨p 0, by rw [heq]; simp, by rw [heq, h0]⟩
      · exact ⟨p 1, by rw [heq]; simp, by rw [heq, h1]⟩
  · simp [he]

/-- The image $3$-graph `imageHypergraph H G f hf` is a subhypergraph of `G.toUniformHypergraph`
with edge count `#(pairHomEdges H f)` and support vertex set `pairHomVerts H f`. -/
theorem pairHom_map_subHypergraph {V W : Type*} [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (G : OrientedThreeGraph W) (f : Finset V → W)
    (hf : IsPairHom H G f) :
    (imageHypergraph H G f hf).edges ⊆ G.toUniformHypergraph.edges ∧
    #(imageHypergraph H G f hf).edges = #(pairHomEdges H f) ∧
    (imageHypergraph H G f hf).edges.biUnion id = pairHomVerts H f := by
  refine ⟨fun e he ↦ ?_, ?_, ?_⟩
  · rw [imageHypergraph_edges] at he; rcases mem_image.mp he with ⟨⟨e₀, he₀⟩, _, rfl⟩
    exact OrientedThreeGraph.mem_toUniformHypergraph_edges.mpr
      ⟨_, pairHomEdgeOfFinset_mem_edges hf he₀, rfl⟩
  · have hEq : (imageHypergraph H G f hf).edges =
        (pairHomEdges H f).image (fun t : W × W × W ↦ ({t.1, t.2.1, t.2.2} : Finset W)) := by
      rw [imageHypergraph_edges, pairHomEdges_def, Finset.image_image]; rfl
    rw [hEq, Finset.card_image_of_injOn]
    intro t₁ ht₁ t₂ ht₂ h12; rw [pairHomEdges_def] at ht₁ ht₂
    rcases mem_image.mp ht₁ with ⟨⟨e₁, he₁⟩, _, rfl⟩
    rcases mem_image.mp ht₂ with ⟨⟨e₂, he₂⟩, _, rfl⟩
    exact oriented_triple_eq_of_finset_eq
      (pairHomEdgeOfFinset_mem_edges hf he₁) (pairHomEdgeOfFinset_mem_edges hf he₂) h12
  · ext w; simp only [mem_biUnion, id_eq, imageHypergraph_edges, mem_image, mem_attach, true_and,
      Subtype.exists, pairHomVerts_def, mem_shadow_three_iff]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hw⟩
      simp only [pairHomEdgeOfFinset_def, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨_, ⟨e, he, by tauto⟩, rfl⟩
    · rintro ⟨A, ⟨e, he, hA⟩, rfl⟩
      refine ⟨_, ⟨e, he, rfl⟩, ?_⟩
      rw [pairHomEdgeOfFinset_def]; rcases hA with rfl | rfl | rfl <;> simp

private lemma card_pairHomVerts_le_three_mul_edges {V W : Type*}
    [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (f : Finset V → W) :
    #(pairHomVerts H f) ≤ 3 * #(pairHomEdges H f) := by
  have hsub : pairHomVerts H f ⊆
      (pairHomEdges H f).biUnion fun t ↦ ({t.1, t.2.1, t.2.2} : Finset W) := by
    intro w hw; rw [pairHomVerts_def] at hw
    rcases mem_image.mp hw with ⟨A, hA, rfl⟩; rcases mem_shadow_three_iff.mp hA with ⟨e, he, hAe⟩
    refine mem_biUnion.mpr ⟨pairHomEdgeOfFinset f e (H.edge_card e he),
      by rw [pairHomEdges_def]; exact mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, rfl⟩, ?_⟩
    rw [pairHomEdgeOfFinset_def]; rcases hAe with rfl | rfl | rfl <;> simp
  calc #(pairHomVerts H f)
      ≤ #((pairHomEdges H f).biUnion fun t ↦ ({t.1, t.2.1, t.2.2} : Finset W)) := card_le_card hsub
    _ ≤ ∑ t ∈ pairHomEdges H f, #({t.1, t.2.1, t.2.2} : Finset W) := card_biUnion_le
    _ ≤ ∑ _t ∈ pairHomEdges H f, 3 := sum_le_sum fun t _ ↦ (card_insert_le _ _).trans (by
        have := card_insert_le t.2.1 {t.2.2}; simp only [card_singleton] at this; omega)
    _ = 3 * #(pairHomEdges H f) := by simp [mul_comm]

private lemma shadow_nonempty_of_edges_nonempty {V : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} (hH : H.edges.Nonempty) : H.shadow.Nonempty := by
  rcases hH with ⟨e, he⟩; set p := e.orderEmbOfFin (H.edge_card e he)
  exact ⟨{p 0, p 1}, mem_shadow_three_iff.mpr ⟨e, he, Or.inl rfl⟩⟩

/-- For any nonempty ordered $3$-graph `H` and any map `f`, `pairHomMaxDensity H f ≥ 1 / 3`. -/
theorem one_third_le_pairHomMaxDensity {V W : Type*}
    [LinearOrder V] [DecidableEq V] [DecidableEq W]
    {H : TauCeti.UniformHypergraph 3 V} (hH : H.edges.Nonempty) (f : Finset V → W) :
    (1 / 3 : ℚ) ≤ pairHomMaxDensity H f := by
  have hHmem : H.edges ∈ H.edges.powerset.erase ∅ :=
    mem_erase.mpr ⟨hH.ne_empty, mem_powerset.mpr Subset.rfl⟩
  have hne : (H.edges.powerset.erase ∅).Nonempty := ⟨H.edges, hHmem⟩
  rw [pairHomMaxDensity_def]; simp only [hne, ↓reduceDIte]
  have hsub : subHypergraph H H.edges Subset.rfl = H := by ext; rw [subHypergraph_edges]
  refine le_trans ?_ (Finset.le_max' _ ((#(pairHomEdges H f) : ℚ) / (#(pairHomVerts H f) : ℚ))
    (mem_image.mpr ⟨⟨H.edges, hHmem⟩, mem_attach _ _, by simp [hsub]⟩))
  have hvpos : (0 : ℚ) < #(pairHomVerts H f) := by
    rw [pairHomVerts_def]; exact_mod_cast ((shadow_nonempty_of_edges_nonempty hH).image f).card_pos
  have hbound : (#(pairHomVerts H f) : ℚ) ≤ 3 * (#(pairHomEdges H f) : ℚ) := by
    exact_mod_cast card_pairHomVerts_le_three_mul_edges H f
  rw [div_le_div_iff₀ (by positivity) hvpos]; linarith

private lemma card_image_le_of_eq_imp {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ}
    (hfg : ∀ x ∈ s, ∀ y ∈ s, g x = g y → f x = f y) : #(s.image f) ≤ #(s.image g) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · refine Finset.card_le_card_of_injOn
      (fun b ↦ if hb : b ∈ s.image f then g (mem_image.mp hb).choose else g x₀)
      (fun b hb ↦ by
        have hb' := mem_coe.mp hb; simp only [hb', ↓reduceDIte, mem_coe]
        exact mem_image_of_mem g (mem_image.mp hb').choose_spec.1)
      (fun b₁ hb₁ b₂ hb₂ heq ↦ by
        have h1 := mem_coe.mp hb₁; have h2 := mem_coe.mp hb₂
        simp only [h1, h2, ↓reduceDIte] at heq
        rw [← (mem_image.mp h1).choose_spec.2, ← (mem_image.mp h2).choose_spec.2]
        exact hfg _ (mem_image.mp h1).choose_spec.1 _ (mem_image.mp h2).choose_spec.1 heq)

private lemma card_image_eq_of_eq_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) : #(s.image f) = #(s.image g) :=
  le_antisymm (card_image_le_of_eq_imp fun x hx y hy ↦ (h x hx y hy).mpr)
    (card_image_le_of_eq_imp fun x hx y hy ↦ (h x hx y hy).mp)

private lemma pairHomMaxDensity_congr_shadow {V W₁ W₂ : Type*}
    [LinearOrder V] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
    (H : TauCeti.UniformHypergraph 3 V) {f₁ : Finset V → W₁} {f₂ : Finset V → W₂}
    (hbij : ∀ A ∈ H.shadow, ∀ B ∈ H.shadow, f₁ A = f₁ B ↔ f₂ A = f₂ B) :
    pairHomMaxDensity H f₁ = pairHomMaxDensity H f₂ := by
  rw [pairHomMaxDensity_def, pairHomMaxDensity_def]; split_ifs with hne
  · congr 1; ext q; simp only [mem_image, mem_attach, true_and, Subtype.exists]
    refine exists_congr fun S ↦ exists_congr fun hS ↦ ?_
    have hSsub := mem_powerset.mp (mem_erase.mp hS).2; set H' := subHypergraph H S hSsub
    have hsh : H'.shadow ⊆ H.shadow :=
      TauCeti.UniformHypergraph.shadow_mono (by rw [subHypergraph_edges]; exact hSsub)
    have hV : #(pairHomVerts H' f₁) = #(pairHomVerts H' f₂) := by
      rw [pairHomVerts_def, pairHomVerts_def]
      exact card_image_eq_of_eq_iff fun A hA B hB ↦ hbij A (hsh hA) B (hsh hB)
    have hE : #(pairHomEdges H' f₁) = #(pairHomEdges H' f₂) := by
      rw [pairHomEdges_def, pairHomEdges_def]; refine card_image_eq_of_eq_iff fun e₁ _ e₂ _ ↦ ?_
      simp only [pairHomEdgeOfFinset_def, Prod.mk.injEq]
      have h1 : e₁.1 ∈ H.edges := hSsub (by simpa [H'] using e₁.2)
      have h2 : e₂.1 ∈ H.edges := hSsub (by simpa [H'] using e₂.2)
      have hm := fun {e : Finset V} (he : e ∈ H.edges) ↦
        (⟨mem_shadow_three_iff.mpr ⟨e, he, Or.inl rfl⟩,
          mem_shadow_three_iff.mpr ⟨e, he, Or.inr (Or.inl rfl)⟩,
          mem_shadow_three_iff.mpr ⟨e, he, Or.inr (Or.inr rfl)⟩⟩ : _ ∧ _ ∧ _)
      rw [hbij _ (hm h1).1 _ (hm h2).1, hbij _ (hm h1).2.1 _ (hm h2).2.1,
        hbij _ (hm h1).2.2 _ (hm h2).2.2]
    rw [hE, hV]
  · rfl

private lemma isValidPairMap_of_isPairHom {V W : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {G : OrientedThreeGraph W} {f : Finset V → W}
    (hf : IsPairHom H G f) : IsValidPairMap H f := by
  classical
  exact isValidPairMap_iff.mpr
    ⟨fun u v w huv hvw he ↦ G.distinct_coords _ (isPairHom_iff.mp hf u v w huv hvw he),
     fun u₁ v₁ w₁ u₂ v₂ w₂ h1 h2 h3 h4 he₁ he₂ hset ↦
       oriented_triple_eq_of_finset_eq (isPairHom_iff.mp hf u₁ v₁ w₁ h1 h2 he₁)
         (isPairHom_iff.mp hf u₂ v₂ w₂ h3 h4 he₂) (by ext x; simpa using Set.ext_iff.mp hset x)⟩

private def orientedThreeGraphOfValid {V W : Type*}
    [LinearOrder V] [DecidableEq V] [DecidableEq W]
    (H : TauCeti.UniformHypergraph 3 V) (f : Finset V → W) (hf : IsValidPairMap H f) :
    OrientedThreeGraph W where
  edges := pairHomEdges H f
  distinct_coords := by
    intro t ht; rw [pairHomEdges_def] at ht; rcases mem_image.mp ht with ⟨⟨e, he⟩, _, rfl⟩
    set hc := H.edge_card e he; set p := e.orderEmbOfFin hc; rw [pairHomEdgeOfFinset_def]
    exact (isValidPairMap_iff.mp hf).1 (p 0) (p 1) (p 2) (p.strictMono (by decide))
      (p.strictMono (by decide)) ((finset_card_three_eq_orderEmb e hc) ▸ he)
  no_other_perm := by
    intro a b c habc; rw [pairHomEdges_def] at habc
    rcases mem_image.mp habc with ⟨⟨e₁, he₁⟩, _, h1⟩
    set hc₁ := H.edge_card e₁ he₁; set p₁ := e₁.orderEmbOfFin hc₁
    have heq₁ := finset_card_three_eq_orderEmb e₁ hc₁; rw [pairHomEdgeOfFinset_def] at h1
    rcases Prod.mk.inj h1 with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
    have hd := (isValidPairMap_iff.mp hf).1 (p₁ 0) (p₁ 1) (p₁ 2)
      (p₁.strictMono (by decide)) (p₁.strictMono (by decide)) (heq₁ ▸ he₁)
    have hcontra : ∀ t : W × W × W, t ∈ pairHomEdges H f →
        ({f {p₁ 0, p₁ 1}, f {p₁ 1, p₁ 2}, f {p₁ 2, p₁ 0}} : Set W) = {t.1, t.2.1, t.2.2} →
        (f {p₁ 0, p₁ 1}, f {p₁ 1, p₁ 2}, f {p₁ 2, p₁ 0}) = t := fun t ht hset ↦ by
      rw [pairHomEdges_def] at ht; rcases mem_image.mp ht with ⟨⟨e₂, he₂⟩, _, rfl⟩
      set hc₂ := H.edge_card e₂ he₂; set p₂ := e₂.orderEmbOfFin hc₂
      rw [pairHomEdgeOfFinset_def] at hset ⊢
      exact (isValidPairMap_iff.mp hf).2 (p₁ 0) (p₁ 1) (p₁ 2) (p₂ 0) (p₂ 1) (p₂ 2)
        (p₁.strictMono (by decide)) (p₁.strictMono (by decide))
        (p₂.strictMono (by decide)) (p₂.strictMono (by decide))
        (heq₁ ▸ he₁) ((finset_card_three_eq_orderEmb e₂ hc₂) ▸ he₂) hset
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro h; have heq := hcontra _ h
        (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      simp only [Prod.mk.injEq] at heq; obtain ⟨h1, h2, h3⟩ := hd; grind

private lemma isValidPairMap_congr_shadow {V W₁ W₂ : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {f₁ : Finset V → W₁} {f₂ : Finset V → W₂}
    (hf₁ : IsValidPairMap H f₁)
    (hbij : ∀ A ∈ H.shadow, ∀ B ∈ H.shadow, f₁ A = f₁ B ↔ f₂ A = f₂ B) :
    IsValidPairMap H f₂ := by
  rw [isValidPairMap_iff] at hf₁ ⊢
  refine ⟨fun u v w huv hvw he ↦ ?_, fun u₁ v₁ w₁ u₂ v₂ w₂ h1 h2 h3 h4 he₁ he₂ hset ↦ ?_⟩
  · obtain ⟨ha, hb, hc⟩ := pair_mem_shadow_of_triple huv.ne hvw.ne (huv.trans hvw).ne he
    obtain ⟨h1, h2, h3⟩ := hf₁.1 u v w huv hvw he
    exact ⟨fun h ↦ h1 ((hbij _ ha _ hb).mpr h), fun h ↦ h2 ((hbij _ hb _ hc).mpr h),
      fun h ↦ h3 ((hbij _ ha _ hc).mpr h)⟩
  · obtain ⟨ha₁, hb₁, hc₁⟩ := pair_mem_shadow_of_triple h1.ne h2.ne (h1.trans h2).ne he₁
    obtain ⟨ha₂, hb₂, hc₂⟩ := pair_mem_shadow_of_triple h3.ne h4.ne (h3.trans h4).ne he₂
    have hmem : ∀ A ∈ H.shadow, ∀ B C D : Finset V, B ∈ H.shadow → C ∈ H.shadow → D ∈ H.shadow →
        (f₁ A ∈ ({f₁ B, f₁ C, f₁ D} : Set W₁) ↔ f₂ A ∈ ({f₂ B, f₂ C, f₂ D} : Set W₂)) :=
      fun A hA B C D hB hC hD ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
          hbij A hA B hB, hbij A hA C hC, hbij A hA D hD]
    have hset' : ({f₁ {u₁, v₁}, f₁ {v₁, w₁}, f₁ {w₁, u₁}} : Set W₁) =
        {f₁ {u₂, v₂}, f₁ {v₂, w₂}, f₁ {w₂, u₂}} := by
      ext x; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with rfl | rfl | rfl <;>
          exact (hmem _ (by assumption) _ _ _ ha₂ hb₂ hc₂).mpr (hset ▸ by simp)
      · rcases h with rfl | rfl | rfl <;>
          exact (hmem _ (by assumption) _ _ _ ha₁ hb₁ hc₁).mpr (hset.symm ▸ by simp)
    rcases Prod.mk.inj (hf₁.2 u₁ v₁ w₁ u₂ v₂ w₂ h1 h2 h3 h4 he₁ he₂ hset') with ⟨e1, e23⟩
    rcases Prod.mk.inj e23 with ⟨e2, e3⟩; rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨(hbij _ ha₁ _ ha₂).mp e1, (hbij _ hb₁ _ hb₂).mp e2, (hbij _ hc₁ _ hc₂).mp e3⟩

private lemma edges_eq_empty_of_not_shadow_pos {V : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} (h : ¬ 0 < #H.shadow) : H.edges = ∅ := by
  by_contra hne
  exact h (shadow_nonempty_of_edges_nonempty (nonempty_iff_ne_empty.mpr hne)).card_pos

/-- For any pair homomorphism `f` from `H` to `G`, `mpairOrd H ≤ pairHomMaxDensity H f`. -/
theorem mpairOrd_le_pairHomMaxDensity {V W : Type*}
    [LinearOrder V] [DecidableEq V] [DecidableEq W]
    {H : TauCeti.UniformHypergraph 3 V} {G : OrientedThreeGraph W} {f : Finset V → W}
    (hf : IsPairHom H G f) : mpairOrd H ≤ pairHomMaxDensity H f := by
  classical
  rw [mpairOrd_def]; split_ifs with hne
  · set d : Fin #H.shadow := ⟨0, hne⟩
    set S := (Finset.univ : Finset (H.shadow → Fin #H.shadow)).filter
      fun g ↦ IsValidPairMap H (extendShadowMap H d g)
    have hcard : #(pairHomVerts H f) ≤ #H.shadow := by rw [pairHomVerts_def]; exact card_image_le
    let eV : pairHomVerts H f ≃ Fin #(pairHomVerts H f) :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let g : H.shadow → Fin #H.shadow := fun A ↦
      Fin.castLE hcard (eV ⟨f A.1, by rw [pairHomVerts_def]; exact mem_image_of_mem f A.2⟩)
    have hbij : ∀ A ∈ H.shadow, ∀ B ∈ H.shadow,
        f A = f B ↔ extendShadowMap H d g A = extendShadowMap H d g B := fun A hA B hB ↦ by
      rw [extendShadowMap_of_mem _ _ _ hA, extendShadowMap_of_mem _ _ _ hB]
      simp only [g, Fin.castLE_inj, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    have hgS : g ∈ S :=
      mem_filter.mpr ⟨mem_univ _, isValidPairMap_congr_shadow (isValidPairMap_of_isPairHom hf) hbij⟩
    dsimp only; split_ifs with hS
    · rw [pairHomMaxDensity_congr_shadow H hbij]; exact Finset.min'_le _ _ (mem_image_of_mem _ hgS)
    · exact absurd ⟨g, hgS⟩ hS
  · have hHempty := edges_eq_empty_of_not_shadow_pos hne
    rw [pairHomMaxDensity_def]; split_ifs with hne'
    · exfalso; rcases hne' with ⟨T, hT⟩; simp [hHempty] at hT
    · exact le_rfl

private lemma isValidPairMap_id {V : Type*} [LinearOrder V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : IsValidPairMap H id := by
  rw [isValidPairMap_iff]; simp only [id_eq]
  have hm : ∀ {a b c d : V}, ({a, b} : Finset V) = {c, d} → a = c ∨ a = d := fun {a b c d} h ↦ by
    have : a ∈ ({c, d} : Finset V) := h ▸ mem_insert_self a {b}; simpa using this
  refine ⟨fun u v w huv hvw _ ↦ ⟨fun h ↦ by rcases hm h with rfl | rfl <;> order,
    fun h ↦ by rcases hm h with rfl | rfl <;> order,
    fun h ↦ by rcases hm h.symm with rfl | rfl <;> order⟩,
    fun u₁ v₁ w₁ u₂ v₂ w₂ h1 h2 h3 h4 he₁ he₂ hset ↦ ?_⟩
  · have hpair : ∀ {a b : V}, ({a, b} : Finset V) ∈
        ({({u₂, v₂} : Finset V), {v₂, w₂}, {w₂, u₂}} : Set _) →
        ({a, b} : Finset V) ⊆ {u₂, v₂, w₂} := fun hp ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with h | h | h <;> rw [h] <;>
        exact fun x hx ↦ by simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have hsub1 := hpair (hset ▸ by simp : ({u₁, v₁} : Finset V) ∈ _)
    have hsub2 := hpair (hset ▸ by simp : ({v₁, w₁} : Finset V) ∈ _)
    have hsets : ({u₁, v₁, w₁} : Finset V) = {u₂, v₂, w₂} :=
      Finset.eq_of_subset_of_card_le (fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hsub1 (by simp)
        · exact hsub1 (by simp)
        · exact hsub2 (by simp))
        (by rw [H.edge_card _ he₁, H.edge_card _ he₂])
    obtain ⟨rfl, rfl, rfl⟩ := sorted_triple_eq h1 h2 h3 h4 hsets; rfl

/-- Every ordered $3$-graph `H` admits a pair homomorphism to an oriented $3$-graph attaining
`mpairOrd H`. -/
theorem exists_pairHom_pairHomMaxDensity_eq_mpairOrd {V : Type*}
    [LinearOrder V] [DecidableEq V] (H : TauCeti.UniformHypergraph 3 V) :
    ∃ (n : ℕ) (G : OrientedThreeGraph (Fin n)) (f : Finset V → Fin n),
      IsPairHom H G f ∧ G.edges = pairHomEdges H f ∧ pairHomMaxDensity H f = mpairOrd H := by
  classical
  by_cases hne : 0 < #H.shadow
  · set d : Fin #H.shadow := ⟨0, hne⟩
    set S := (Finset.univ : Finset (H.shadow → Fin #H.shadow)).filter
      fun g ↦ IsValidPairMap H (extendShadowMap H d g)
    have hS : S.Nonempty := by
      let eS : H.shadow ≃ Fin #H.shadow := Fintype.equivFinOfCardEq (Fintype.card_coe _)
      refine ⟨eS, mem_filter.mpr ⟨mem_univ _, isValidPairMap_congr_shadow (isValidPairMap_id H)
        fun A hA B hB ↦ by
          rw [extendShadowMap_of_mem _ _ _ hA, extendShadowMap_of_mem _ _ _ hB]
          simp [EmbeddingLike.apply_eq_iff_eq]⟩⟩
    rcases mem_image.mp (Finset.min'_mem (S.image fun g ↦
      pairHomMaxDensity H (extendShadowMap H d g)) (hS.image _)) with ⟨g, hgS, hgEq⟩
    refine ⟨#H.shadow, orientedThreeGraphOfValid H (extendShadowMap H d g) (mem_filter.mp hgS).2,
      extendShadowMap H d g, isPairHom_iff.mpr fun u v w huv hvw he ↦ ?_, rfl, ?_⟩
    · change (extendShadowMap H d g {u, v}, extendShadowMap H d g {v, w},
        extendShadowMap H d g {w, u}) ∈ pairHomEdges H (extendShadowMap H d g)
      rw [pairHomEdges_def]; exact mem_image.mpr ⟨⟨{u, v, w}, he⟩, mem_attach _ _,
        pairHomEdgeOfFinset_eq_of_lt _ huv hvw (H.edge_card _ he)⟩
    · rw [mpairOrd_def]; simp only [hne, ↓reduceDIte]; split_ifs with hS'
      · exact hgEq
      · exact absurd hS hS'
  · have hHempty := edges_eq_empty_of_not_shadow_pos hne
    refine ⟨1, ⟨∅, by simp, by simp⟩, fun _ ↦ 0,
      by rw [isPairHom_iff]; intro u v w _ _ he; simp [hHempty] at he,
      by ext t; simp [pairHomEdges_def, hHempty], ?_⟩
    rw [mpairOrd_def, pairHomMaxDensity_def]; simp only [hne, ↓reduceDIte]; split_ifs with h1
    · exfalso; rcases h1 with ⟨T, hT⟩; simp [hHempty] at hT
    · rfl

private lemma pairHomEdgeOfFinset_congr_lt {V W : Type*} [DecidableEq V]
    (a b : LinearOrder V) (hab : ∀ x y : V, @LT.lt V a.toLT x y ↔ @LT.lt V b.toLT x y)
    (f : Finset V → W) (e : Finset V) (he : #e = 3) :
    @pairHomEdgeOfFinset V W a _ f e he = @pairHomEdgeOfFinset V W b _ f e he := by
  let p := @Finset.orderEmbOfFin V a e 3 he
  have h01 : @LT.lt V a.toLT (p 0) (p 1) :=
    (@OrderEmbedding.lt_iff_lt (Fin 3) V _ a.toPreorder p 0 1).mpr (by decide)
  have h12 : @LT.lt V a.toLT (p 1) (p 2) :=
    (@OrderEmbedding.lt_iff_lt (Fin 3) V _ a.toPreorder p 1 2).mpr (by decide)
  have heq : e = {p 0, p 1, p 2} := @finset_card_three_eq_orderEmb V a _ e he
  have h1 := @pairHomEdgeOfFinset_eq_of_lt V W a _ f (p 0) (p 1) (p 2) h01 h12 (heq ▸ he)
  have h2 := @pairHomEdgeOfFinset_eq_of_lt V W b _ f (p 0) (p 1) (p 2)
    ((hab _ _).mp h01) ((hab _ _).mp h12) (heq ▸ he)
  exact (show ∀ {e' : Finset V} (he' : #e' = 3), e' = {p 0, p 1, p 2} →
      @pairHomEdgeOfFinset V W a _ f e' he' = @pairHomEdgeOfFinset V W b _ f e' he' by
    rintro e' he' rfl; rw [h1, h2]) he heq

private lemma mpairOrd_congr_lt {V : Type*} [DecidableEq V] (lo₁ lo₂ : LinearOrder V)
    (hlt : ∀ x y : V, @LT.lt V lo₁.toLT x y ↔ @LT.lt V lo₂.toLT x y)
    (H : TauCeti.UniformHypergraph 3 V) : @mpairOrd V lo₁ _ H = @mpairOrd V lo₂ _ H := by
  have hle : ∀ (a b : LinearOrder V), (∀ x y : V, @LT.lt V a.toLT x y ↔ @LT.lt V b.toLT x y) →
      @mpairOrd V b _ H ≤ @mpairOrd V a _ H := fun a b hab ↦ by
    obtain ⟨n, G, f, hf, _, hdens⟩ := @exists_pairHom_pairHomMaxDensity_eq_mpairOrd V a _ H
    have hfb : @IsPairHom V (Fin n) b _ H G f := (@isPairHom_iff V (Fin n) b _ H G f).mpr
      fun u v w huv hvw he ↦ (@isPairHom_iff V (Fin n) a _ H G f).mp hf u v w
        ((hab u v).mpr huv) ((hab v w).mpr hvw) he
    have hEqDens : @pairHomMaxDensity V (Fin n) b _ _ H f =
        @pairHomMaxDensity V (Fin n) a _ _ H f := by
      rw [@pairHomMaxDensity_def V (Fin n) b _ _ H f, @pairHomMaxDensity_def V (Fin n) a _ _ H f]
      split_ifs with hne
      · congr 1; ext q; simp only [mem_image, mem_attach, true_and, Subtype.exists]
        refine exists_congr fun S ↦ exists_congr fun hS ↦ ?_
        set H' := subHypergraph H S (mem_powerset.mp (mem_erase.mp hS).2)
        have hE : @pairHomEdges V (Fin n) b _ _ H' f = @pairHomEdges V (Fin n) a _ _ H' f := by
          rw [@pairHomEdges_def V (Fin n) b _ _ H' f, @pairHomEdges_def V (Fin n) a _ _ H' f]
          congr 1; funext e
          exact (pairHomEdgeOfFinset_congr_lt a b hab f e.1 (H'.edge_card e.1 e.2)).symm
        rw [hE]
      · rfl
    exact (@mpairOrd_le_pairHomMaxDensity V (Fin n) b _ _ _ _ _ hfb).trans (hEqDens.trans hdens).le
  exact le_antisymm (hle lo₂ lo₁ fun x y ↦ (hlt x y).symm) (hle lo₁ lo₂ hlt)

/-- For any linear ordering on `V`, `mpair H ≤ mpairOrd H`. -/
theorem mpair_le_mpairOrd {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : mpair H ≤ mpairOrd H := by
  classical
  rw [mpair_def]
  let _ : Fintype (V ≃ Fin (Fintype.card V)) := Fintype.ofFinite _
  let σ : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq (α := V) rfl).symm
  have hS : (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).Nonempty := ⟨σ.toEquiv, mem_univ _⟩
  dsimp only; split_ifs with hS'
  · rw [← mpairOrd_congr_lt (LinearOrder.lift' σ.toEquiv σ.toEquiv.injective) _
      (fun x y ↦ σ.lt_iff_lt) H]
    exact Finset.min'_le _ _ (mem_image_of_mem _ (mem_univ σ.toEquiv))
  · exact absurd hS hS'

/-- There exists a linear ordering of `V` attaining `mpair H`. -/
theorem exists_linearOrder_mpairOrd_eq_mpair {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : ∃ lo : LinearOrder V, @mpairOrd V lo _ H = mpair H := by
  classical
  rw [mpair_def]
  let _ : Fintype (V ≃ Fin (Fintype.card V)) := Fintype.ofFinite _
  have hS : (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).Nonempty :=
    ⟨Fintype.equivFin V, mem_univ _⟩
  dsimp only; split_ifs with hS'
  · rcases mem_image.mp (Finset.min'_mem ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).image
      fun σ : V ≃ Fin (Fintype.card V) ↦
        let _ : LinearOrder V := LinearOrder.lift' σ σ.injective; mpairOrd H)
      (hS'.image _)) with ⟨σ, _, hσ⟩
    exact ⟨LinearOrder.lift' σ σ.injective, hσ⟩
  · exact absurd hS hS'

/-- Every nonempty finite $3$-graph `H` satisfies `1 / 3 ≤ mpair H`. -/
theorem one_third_le_mpair {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} (hH : H.edges.Nonempty) : (1 / 3 : ℚ) ≤ mpair H := by
  obtain ⟨lo, hlo⟩ := exists_linearOrder_mpairOrd_eq_mpair H
  obtain ⟨n, G, f, _, _, hf⟩ := @exists_pairHom_pairHomMaxDensity_eq_mpairOrd V lo _ H
  rw [← hlo, ← hf]; exact @one_third_le_pairHomMaxDensity V (Fin n) lo _ _ H hH f

/-- If `1 / 3 < mpair H`, then `H` has at least one edge. -/
theorem edges_nonempty_of_one_third_lt_mpair {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} (h : (1 / 3 : ℚ) < mpair H) : H.edges.Nonempty := by
  by_contra hne; have hE := not_nonempty_iff_eq_empty.mp hne
  obtain ⟨lo, hlo⟩ := exists_linearOrder_mpairOrd_eq_mpair H
  have hsh : H.shadow = ∅ := by rw [shadow_def, hE, Finset.shadow_empty]
  have hzero : @mpairOrd V lo _ H = 0 := by rw [@mpairOrd_def V lo _ H]; simp [hsh]
  rw [← hlo, hzero] at h; norm_num at h

/-! ## Section 2: Connected Berge-Acyclic 3-Graphs -/

private lemma mod_succ_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    i ≠ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  intro h; have hv := congrArg Fin.val h; dsimp at hv
  by_cases hi : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hv; omega

private lemma card_biUnion_bergeCycle_le {V : Type*} [DecidableEq V]
    {t : ℕ} (ht : 2 ≤ t) {v : Fin t → V} {e : Fin t → Finset V}
    (hv : Function.Injective v) (hcard : ∀ i, #(e i) = 3)
    (hinc : ∀ i : Fin t, v i ∈ e i ∧ v ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩ ∈ e i) :
    #((Finset.univ.image e).biUnion id) ≤ 2 * t := by
  let rest : Fin t → Finset V := fun i ↦ e i \ {v i, v ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩}
  have hsub : (univ.image e).biUnion id ⊆ univ.image v ∪ univ.biUnion rest := by
    intro x hx; simp only [mem_biUnion, mem_image, mem_univ, true_and, id_eq] at hx
    rcases hx with ⟨_, ⟨i, rfl⟩, hxi⟩; rw [mem_union]
    by_cases hxv : x ∈ Finset.univ.image v
    · exact Or.inl hxv
    · refine Or.inr (mem_biUnion.mpr ⟨i, mem_univ _, mem_sdiff.mpr ⟨hxi, ?_⟩⟩)
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h ↦ hxv (mem_image.mpr ⟨i, mem_univ _, h.symm⟩),
        fun h ↦ hxv (mem_image.mpr ⟨⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩, mem_univ _, h.symm⟩)⟩
  have hdiff : ∀ i : Fin t, #(rest i) = 1 := fun i ↦ by
    have hsub' : ({v i, v ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩} : Finset V) ⊆ e i :=
      fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx
        exact hx.elim (fun h ↦ h ▸ (hinc i).1) (fun h ↦ h ▸ (hinc i).2)
    rw [card_sdiff_of_subset hsub', hcard i, card_pair (hv.ne (mod_succ_ne_self ht i))]
  calc #((Finset.univ.image e).biUnion id)
      ≤ #(Finset.univ.image v ∪ Finset.univ.biUnion rest) := card_le_card hsub
    _ ≤ #(Finset.univ.image v) + #(Finset.univ.biUnion rest) := card_union_le _ _
    _ ≤ t + ∑ i : Fin t, #(rest i) := add_le_add (card_image_le.trans (by simp)) card_biUnion_le
    _ = 2 * t := by simp [hdiff, two_mul]

private lemma walk_crosses_set {V : Type*} {G : SimpleGraph V} {A : Finset V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) : ∃ x y : V, G.Adj x y ∧ x ∈ A ∧ y ∉ A := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b _ hadj _ ih =>
    exact Classical.byCases (fun hb : b ∈ A ↦ ih hb hv) (fun hb ↦ ⟨a, b, hadj, hu, hb⟩)

private lemma exists_edge_inter_nonempty_of_connected {V : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph 3 V} (hG : IsConnectedThreeGraph G)
    {S : Finset (Finset V)} (hSsub : S ⊆ G.edges) (hSne : S.Nonempty) (hSlt : S ≠ G.edges) :
    ∃ e ∈ G.edges \ S, (e ∩ S.biUnion id).Nonempty := by
  rcases (sdiff_nonempty.mpr fun h ↦ hSlt (Subset.antisymm hSsub h)) with ⟨e₁, he₁⟩
  by_cases hinter : (e₁ ∩ S.biUnion id).Nonempty
  · exact ⟨e₁, he₁, hinter⟩
  · rcases hSne with ⟨e₀, he₀⟩
    rcases card_pos.mp (by rw [G.edge_card e₀ (hSsub he₀)]; omega : 0 < #e₀) with ⟨u, hu⟩
    rcases card_pos.mp (by rw [G.edge_card e₁ (mem_sdiff.mp he₁).1]; omega : 0 < #e₁) with ⟨v, hv⟩
    obtain ⟨p⟩ := hG.2 u (mem_biUnion.mpr ⟨e₀, hSsub he₀, hu⟩)
      v (mem_biUnion.mpr ⟨e₁, (mem_sdiff.mp he₁).1, hv⟩)
    obtain ⟨x, y, hadj, hxS, hyS⟩ := walk_crosses_set p (mem_biUnion.mpr ⟨e₀, he₀, hu⟩)
      fun hv' ↦ hinter ⟨v, mem_inter.mpr ⟨hv, hv'⟩⟩
    obtain ⟨_, e, he, hxe, hye⟩ := primalGraph_adj.mp hadj
    exact ⟨e, mem_sdiff.mpr ⟨he, fun heS ↦ hyS (mem_biUnion.mpr ⟨e, heS, hye⟩)⟩,
      ⟨x, mem_inter.mpr ⟨hxe, hxS⟩⟩⟩

private lemma card_supportVerts_add_two_mul_le {V : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph 3 V} (hG : IsConnectedThreeGraph G)
    {S : Finset (Finset V)} (hSsub : S ⊆ G.edges) (hSne : S.Nonempty) :
    #(supportVerts G) + 2 * #S ≤ #(S.biUnion id) + 2 * #G.edges := by
  suffices ∀ k : ℕ, ∀ S : Finset (Finset V), S ⊆ G.edges → S.Nonempty → #(G.edges \ S) = k →
      #(supportVerts G) + 2 * #S ≤ #(S.biUnion id) + 2 * #G.edges from
    this #(G.edges \ S) S hSsub hSne rfl
  intro k; induction k with
  | zero =>
    intro S hSsub _ hk
    have hEq := Subset.antisymm hSsub (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk))
    subst hEq; rw [supportVerts_def]
  | succ k ih =>
    intro S hSsub hSne hk
    obtain ⟨e, heDiff, ⟨x, hx⟩⟩ := exists_edge_inter_nonempty_of_connected hG hSsub hSne
      (fun hEq ↦ by subst hEq; simp at hk)
    obtain ⟨heG, henotS⟩ := mem_sdiff.mp heDiff
    set S' := insert e S
    have hS'card : #S' = #S + 1 := card_insert_of_notMem henotS
    have hdiffEq : G.edges \ S' = (G.edges \ S).erase e := by
      ext f; simp only [S', mem_sdiff, mem_insert, mem_erase, not_or]; tauto
    have hIH := ih S' (insert_subset heG hSsub) (insert_nonempty e S)
      (by rw [hdiffEq, card_erase_of_mem heDiff, hk]; omega)
    have hunion : S'.biUnion id = S.biUnion id ∪ e := by
      rw [biUnion_insert, id_eq, Finset.union_comm]
    have hci := card_union_add_card_inter (S.biUnion id) e
    have hinter : 1 ≤ #(S.biUnion id ∩ e) :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩
    have hec := G.edge_card e heG; rw [hunion] at hIH; omega

/-- Every connected $3$-graph `G` satisfies `#(supportVerts G) ≤ 2 * #G.edges + 1`. -/
theorem card_supportVerts_le_two_mul_card_edges_add_one {V : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph 3 V} (hG : IsConnectedThreeGraph G) :
    #(supportVerts G) ≤ 2 * #G.edges + 1 := by
  rcases hG.1 with ⟨e₀, he₀⟩
  have h := card_supportVerts_add_two_mul_le hG (singleton_subset_iff.mpr he₀)
    (singleton_nonempty e₀)
  rw [card_singleton, Finset.singleton_biUnion, id_eq, G.edge_card e₀ he₀] at h; omega

private lemma card_supportVerts_le_two_mul_of_hasBergeCycle {V : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph 3 V} (hG : IsConnectedThreeGraph G)
    (hcyc : HasBergeCycle G) : #(supportVerts G) ≤ 2 * #G.edges := by
  rcases hasBergeCycle_iff.mp hcyc with ⟨t, ht, v, e, hv, heInj, heMem, hinc⟩
  set S := Finset.univ.image e
  have hSsub : S ⊆ G.edges := fun f hf ↦ by rcases mem_image.mp hf with ⟨i, _, rfl⟩; exact heMem i
  have hScard : #S = t := by rw [card_image_of_injective _ heInj, card_fin]
  have h1 := card_supportVerts_add_two_mul_le hG hSsub (card_pos.mp (by omega))
  have h2 : #(S.biUnion id) ≤ 2 * t :=
    card_biUnion_bergeCycle_le ht hv (fun i ↦ G.edge_card (e i) (heMem i)) hinc
  omega

private lemma exists_leaf_edge_of_isBergeAcyclic {V : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph 3 V} (hG : G.edges.Nonempty) (hA : IsBergeAcyclic G) :
    ∃ e ∈ G.edges, #(e ∩ (G.edges.erase e).biUnion id) ≤ 1 := by
  classical
  by_contra hno; push Not at hno
  let Valid (k : ℕ) : Prop :=
    ∃ (es : Fin (k + 1) → Finset V) (vs : Fin k → V),
      Function.Injective es ∧ Function.Injective vs ∧ (∀ i, es i ∈ G.edges) ∧
      ∀ i : Fin k, vs i ∈ es ⟨i.1, by omega⟩ ∧ vs i ∈ es ⟨i.1 + 1, by omega⟩
  set K := (Finset.range (#G.edges + 1)).filter Valid
  have hKne : K.Nonempty := by
    rcases hG with ⟨e₀, he₀⟩
    exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), fun _ ↦ e₀, Fin.elim0,
      fun i j _ ↦ Fin.ext (by omega), fun i ↦ i.elim0, fun _ ↦ he₀, fun i ↦ i.elim0⟩⟩
  set k := K.max' hKne
  obtain ⟨es, vs, hesInj, hvsInj, hesMem, hchain⟩ := (mem_filter.mp (Finset.max'_mem K hKne)).2
  set eLast := es ⟨k, by omega⟩
  have hdeg : 2 ≤ #(eLast ∩ (G.edges.erase eLast).biUnion id) := hno eLast (hesMem ⟨k, by omega⟩)
  obtain ⟨w, hwMem, hwNePrev⟩ : ∃ w ∈ eLast ∩ (G.edges.erase eLast).biUnion id,
      ∀ hk0 : 0 < k, w ≠ vs ⟨k - 1, by omega⟩ := by
    by_cases hk0 : 0 < k
    · rcases card_pos.mp (by
        have := pred_card_le_card_erase (s := eLast ∩ (G.edges.erase eLast).biUnion id)
          (a := vs ⟨k - 1, by omega⟩)
        omega : 0 < #((eLast ∩ (G.edges.erase eLast).biUnion id).erase (vs ⟨k - 1, by omega⟩))) with
        ⟨w, hw⟩
      exact ⟨w, (mem_erase.mp hw).2, fun _ ↦ (mem_erase.mp hw).1⟩
    · rcases card_pos.mp (by omega : 0 < #(eLast ∩ (G.edges.erase eLast).biUnion id)) with ⟨w, hw⟩
      exact ⟨w, hw, fun h ↦ absurd h hk0⟩
  obtain ⟨hwLast, hwOther⟩ := mem_inter.mp hwMem
  rw [isBergeAcyclic_iff] at hA
  by_cases hwin : ∃ j : Fin k, vs j = w
  · rcases hwin with ⟨j, rfl⟩
    have hk0 : 0 < k := by have := j.isLt; omega
    have hjlt : j.1 + 1 < k := by
      have := Fin.val_ne_of_ne (show j ≠
        ⟨k - 1, by omega⟩ from fun h ↦ hwNePrev hk0 (congrArg vs h))
      dsimp at this; omega
    apply hA; rw [hasBergeCycle_iff]
    refine ⟨k - j.1, by omega, fun i ↦ vs ⟨j.1 + i.1, by omega⟩,
      fun i ↦ es ⟨j.1 + 1 + i.1, by omega⟩,
      fun a b hab ↦ Fin.ext (by have := Fin.mk.inj (hvsInj hab); omega),
      fun a b hab ↦ Fin.ext (by have := Fin.mk.inj (hesInj hab); omega),
      fun i ↦ hesMem _, fun i ↦ ⟨?_, ?_⟩⟩
    · convert (hchain ⟨j.1 + i.1, by omega⟩).2 using 2; ext; dsimp; omega
    · by_cases hi : i.1 + 1 < k - j.1
      · have hmod := Nat.mod_eq_of_lt hi
        convert (hchain ⟨j.1 + 1 + i.1, by omega⟩).1 using 2; ext; dsimp; omega
      · have hmod : (i.1 + 1) % (k - j.1) = 0 := by
          rw [show i.1 + 1 = k - j.1 by omega, Nat.mod_self]
        dsimp only
        rw [show (⟨j.1 + (i.1 + 1) % (k - j.1), by omega⟩ : Fin k) =
            j from Fin.ext (by dsimp; omega),
          show (⟨j.1 + 1 + i.1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        exact hwLast
  · push Not at hwin
    rcases mem_biUnion.mp hwOther with ⟨e', he'Erase, hwe'⟩
    obtain ⟨he'Ne, he'G⟩ := mem_erase.mp he'Erase
    by_cases he'in : ∃ j : Fin (k + 1), es j = e'
    · rcases he'in with ⟨j, rfl⟩
      have hjlt : j.1 < k := by
        have := Fin.val_ne_of_ne (show j ≠ ⟨k, by omega⟩ from fun h ↦ he'Ne (congrArg es h))
        dsimp at this; omega
      apply hA; rw [hasBergeCycle_iff]; set t := k - j.1 + 1
      refine ⟨t, by omega, fun i ↦ if hi : i.1 = 0 then w else vs ⟨j.1 + i.1 - 1, by omega⟩,
        fun i ↦ es ⟨j.1 + i.1, by omega⟩, ?_,
        fun a b hab ↦ Fin.ext (by have := Fin.mk.inj (hesInj hab); omega),
        fun i ↦ hesMem _, fun i ↦ ?_⟩
      · intro a b hab
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp only [ha, hb, ↓reduceDIte] at hab
        · exact Fin.ext (by omega)
        · exact absurd hab.symm (hwin _)
        · exact absurd hab (hwin _)
        · exact Fin.ext (by have := Fin.mk.inj (hvsInj hab); omega)
      · dsimp only; by_cases hi0 : i.1 = 0
        · have hmod : (0 + 1) % t = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hi0, hmod, show ¬ (1 : ℕ) = 0 by decide, ↓reduceDIte]
          exact ⟨by convert hwe' using 2; ext; simp,
            by convert (hchain ⟨j.1, by omega⟩).1 using 2; ext; simp⟩
        · simp only [hi0, ↓reduceDIte]; refine ⟨?_, ?_⟩
          · convert (hchain ⟨j.1 + i.1 - 1, by omega⟩).2 using 2; ext; dsimp; omega
          · by_cases hilast : i.1 + 1 < t
            · have hmod := Nat.mod_eq_of_lt hilast
              simp only [show ¬ (i.1 + 1) % t = 0 by omega, ↓reduceDIte]
              convert (hchain ⟨j.1 + i.1, by omega⟩).1 using 2; ext; dsimp; omega
            · have hmod : (i.1 + 1) % t = 0 := by rw [show i.1 + 1 = t by omega, Nat.mod_self]
              simp only [hmod, ↓reduceDIte]
              convert hwLast using 2; ext; dsimp; omega
    · push Not at he'in
      have hk1Mem : k + 1 ∈ K := by
        have hlt : k + 1 < #G.edges + 1 := by
          have hcard : #(insert e' (Finset.univ.image es)) = k + 2 := by
            rw [card_insert_of_notMem, card_image_of_injective _ hesInj, card_fin]
            intro h; rcases mem_image.mp h with ⟨j, _, hj⟩; exact he'in j hj
          have hsub : insert e' (Finset.univ.image es) ⊆ G.edges := insert_subset he'G
            fun e he ↦ by rcases mem_image.mp he with ⟨j, _, rfl⟩; exact hesMem j
          linarith [card_le_card hsub]
        refine mem_filter.mpr ⟨mem_range.mpr hlt,
          fun i ↦ if hi : i.1 < k + 1 then es ⟨i.1, hi⟩ else e',
          fun i ↦ if hi : i.1 < k then vs ⟨i.1, hi⟩ else w, ?_, ?_,
          fun i ↦ by dsimp only; split_ifs <;> first | exact hesMem _ | exact he'G, fun i ↦ ?_⟩
        · intro a b hab
          by_cases ha : a.1 < k + 1 <;> by_cases hb : b.1 < k + 1 <;>
            simp only [ha, hb, ↓reduceDIte] at hab
          · exact Fin.ext (by have := Fin.mk.inj (hesInj hab); omega)
          · exact absurd hab (he'in _)
          · exact absurd hab.symm (he'in _)
          · exact Fin.ext (by omega)
        · intro a b hab
          by_cases ha : a.1 < k <;> by_cases hb : b.1 < k <;> simp only [ha, hb, ↓reduceDIte] at hab
          · exact Fin.ext (by have := Fin.mk.inj (hvsInj hab); omega)
          · exact absurd hab (hwin _)
          · exact absurd hab.symm (hwin _)
          · exact Fin.ext (by omega)
        · dsimp only; have hlt1 : i.1 < k + 1 := by omega
          by_cases hi : i.1 < k
          · simp only [hi, hlt1, show i.1 + 1 < k + 1 by omega, ↓reduceDIte]; exact hchain ⟨i.1, hi⟩
          · simp only [hi, hlt1, show ¬ i.1 + 1 < k + 1 by omega, ↓reduceDIte]
            exact ⟨by convert hwLast using 2; ext; dsimp; omega, hwe'⟩
      have := Finset.le_max' K (k + 1) hk1Mem; omega

private lemma two_mul_card_edges_add_one_le_card_supportVerts_of_isBergeAcyclic {V : Type*}
    [DecidableEq V] {G : TauCeti.UniformHypergraph 3 V}
    (hG : G.edges.Nonempty) (hA : IsBergeAcyclic G) :
    2 * #G.edges + 1 ≤ #(supportVerts G) := by
  suffices ∀ n : ℕ, ∀ G : TauCeti.UniformHypergraph 3 V,
      #G.edges = n → G.edges.Nonempty → IsBergeAcyclic G →
      2 * #G.edges + 1 ≤ #(supportVerts G) from this #G.edges G rfl hG hA
  intro n; induction n with
  | zero => intro G hn hne _; exact absurd (card_pos.mpr hne) (by omega)
  | succ m ih =>
    intro G hn hne hA; rcases m with _ | m
    · rcases card_eq_one.mp hn with ⟨e, he⟩
      rw [supportVerts_def, he, Finset.singleton_biUnion, id_eq,
        G.edge_card e (by rw [he]; exact mem_singleton_self e), card_singleton]
    · obtain ⟨e, heG, hleaf⟩ := exists_leaf_edge_of_isBergeAcyclic hne hA
      set G' := subHypergraph G (G.edges.erase e) (erase_subset _ _)
      have hG'card : #G'.edges = m + 1 := by
        rw [subHypergraph_edges, card_erase_of_mem heG, hn]; omega
      have hG'A : IsBergeAcyclic G' := isBergeAcyclic_iff.mpr fun hcyc ↦
        (isBergeAcyclic_iff.mp hA) (by
          rcases hasBergeCycle_iff.mp hcyc with ⟨t, ht, v, f, hv, hf, hfMem, hinc⟩
          exact hasBergeCycle_iff.mpr
            ⟨t, ht, v, f, hv, hf, fun i ↦ erase_subset _ _ (by simpa [G'] using hfMem i), hinc⟩)
      have hIH := ih G' hG'card (card_pos.mp (by omega)) hG'A
      have hunion : supportVerts G = supportVerts G' ∪ e := by
        rw [supportVerts_def, supportVerts_def, subHypergraph_edges]
        conv_lhs => rw [(insert_erase heG).symm]; rw [biUnion_insert, id_eq, Finset.union_comm]
      have hci := card_union_add_card_inter (supportVerts G') e
      have hinter : #(supportVerts G' ∩ e) ≤ 1 := by
        rw [inter_comm, supportVerts_def, subHypergraph_edges]; exact hleaf
      have hec := G.edge_card e heG; rw [hunion]; omega

/-- A connected $3$-graph `G` attains `#(supportVerts G) = 2 * #G.edges + 1` if and only if
`G` is Berge-acyclic. -/
theorem card_supportVerts_eq_two_mul_card_edges_add_one_iff {V : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph 3 V} (hG : IsConnectedThreeGraph G) :
    #(supportVerts G) = 2 * #G.edges + 1 ↔ IsBergeAcyclic G :=
  ⟨fun heq ↦ isBergeAcyclic_iff.mpr fun hcyc ↦ by
      have := card_supportVerts_le_two_mul_of_hasBergeCycle hG hcyc; omega,
    fun hA ↦ le_antisymm (card_supportVerts_le_two_mul_card_edges_add_one hG)
      (two_mul_card_edges_add_one_le_card_supportVerts_of_isBergeAcyclic hG.1 hA)⟩

/-- If the shadow `∂G` of a $3$-graph `G` contains a cycle of length at least `4`, then `G`
contains a Berge cycle. -/
theorem hasBergeCycle_of_shadow_cycle_ge_four {V : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph 3 V} {m : ℕ} (hm : 4 ≤ m) (w : Fin m → V)
    (hw : Function.Injective w)
    (hadj : ∀ i : Fin m,
      ({w i, w ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩} : Finset V) ∈ G.shadow) :
    HasBergeCycle G := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have : NeZero m := ⟨by omega⟩
    have hsucc : ∀ a : Fin m, (⟨(a.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a + 1 :=
      fun a ↦ Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m)])
    have hadj' : ∀ i : Fin m, ({w i, w (i + 1)} : Finset V) ∈ G.shadow := fun i ↦ hsucc i ▸ hadj i
    have hex : ∀ i : Fin m, ∃ e ∈ G.edges, ({w i, w (i + 1)} : Finset V) ⊆ e := fun i ↦
      ((mem_shadow_iff (by omega)).mp (hadj' i)).2
    let e : Fin m → Finset V := fun i ↦ (hex i).choose
    have heMem : ∀ i, e i ∈ G.edges := fun i ↦ (hex i).choose_spec.1
    have heSub : ∀ i, ({w i, w (i + 1)} : Finset V) ⊆ e i := fun i ↦ (hex i).choose_spec.2
    by_cases heInj : Function.Injective e
    · exact hasBergeCycle_iff.mpr ⟨m, by omega, w, e, hw, heInj, heMem, fun i ↦
        ⟨heSub i (by simp), by rw [hsucc]; exact heSub i (by simp)⟩⟩
    · unfold Function.Injective at heInj; push Not at heInj
      rcases heInj with ⟨i, j, heq, hij⟩
      have hne1 : ∀ a : Fin m, a ≠ a + 1 := fun a h ↦
        mod_succ_ne_self (by omega) a (by rw [hsucc]; exact h)
      have hne2 : ∀ a : Fin m, a ≠ a + 2 := fun a h ↦ by
        have h02 : (0 : Fin m) = 2 := by
          have := congrArg (· - a) h; simpa [sub_self, add_sub_cancel_left] using this
        have hv := congrArg Fin.val h02; simp [Nat.mod_eq_of_lt (by omega : 2 < m)] at hv
      have hadd2 : ∀ a : Fin m, a + 2 = a + 1 + 1 := fun a ↦ Fin.ext (by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
          Nat.mod_eq_of_lt (by omega : 2 < m), add_assoc])
      have hsub4 : ({w i, w (i + 1), w j, w (j + 1)} : Finset V) ⊆ e i := fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact heSub i (by simp)
        · exact heSub i (by simp)
        · exact heq ▸ heSub j (by simp)
        · exact heq ▸ heSub j (by simp)
      have hle3 : #({i, i + 1, j, j + 1} : Finset (Fin m)) ≤ 3 := by
        rw [← card_image_of_injective _ hw, show ({i, i + 1, j, j + 1} : Finset (Fin m)).image w =
          {w i, w (i + 1), w j, w (j + 1)} by simp]
        exact (card_le_card hsub4).trans (G.edge_card (e i) (heMem i)).le
      have hoverlap : i + 1 = j ∨ j + 1 = i := by
        by_contra hno; push Not at hno
        have h4 : #({i, i + 1, j, j + 1} : Finset (Fin m)) = 4 := by
          simp [card_insert_of_notMem, hne1 i, hij, hno.2.symm, hno.1, hne1 j]
        omega
      have hpair_eq : ∀ a : Fin m, e a = e (a + 1) →
          ∃ E ∈ G.edges, ({w a, w (a + 1), w (a + 2)} : Finset V) = E := fun a hab ↦
        ⟨e a, heMem a, Finset.eq_of_subset_of_card_le (fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact heSub a (by simp)
          · exact heSub a (by simp)
          · rw [hab, hadd2 a]; exact heSub (a + 1) (by simp)) (by
          rw [G.edge_card (e a) (heMem a)]
          simp [card_insert_of_notMem, hw.ne (hne1 a),
            hw.ne (show a + 1 ≠ a + 2 from by rw [hadd2 a]; exact hne1 _), hw.ne (hne2 a)])⟩
      obtain ⟨r, E, hEMem, hEeq⟩ : ∃ r : Fin m, ∃ E ∈ G.edges,
          ({w r, w (r + 1), w (r + 2)} : Finset V) = E :=
        hoverlap.elim (fun h ↦ ⟨i, hpair_eq i (h ▸ heq)⟩) (fun h ↦ ⟨j, hpair_eq j (h ▸ heq.symm)⟩)
      let wrot : Fin m → V := fun k ↦ w (r + 2 + k)
      have hwrotInj : Function.Injective wrot := fun a b hab ↦ add_left_cancel (hw hab)
      have hrotAdj : ∀ k : Fin m, ({wrot k, wrot (k + 1)} : Finset V) ∈ G.shadow := fun k ↦ by
        simpa only [wrot, add_assoc] using hadj' (r + 2 + k)
      have hErot : ({wrot ⟨m - 2, by omega⟩, wrot ⟨m - 1, by omega⟩, wrot 0} : Finset V) = E := by
        have h2v : (2 : Fin m).1 = 2 := Nat.mod_eq_of_lt (show 2 < m by omega)
        have h1v : (1 : Fin m).1 = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
        have hA : r + 2 + (⟨m - 2, by omega⟩ : Fin m) = r := by
          ext; simp only [Fin.val_add, Nat.mod_add_mod, h2v]
          rw [show r.1 + 2 + (m - 2) = r.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
        have hB : r + 2 + (⟨m - 1, by omega⟩ : Fin m) = r + 1 := by
          ext; simp only [Fin.val_add, Nat.mod_add_mod, h2v, h1v]
          rw [show r.1 + 2 + (m - 1) = r.1 + 1 + m by omega, Nat.add_mod_right]
        simpa only [wrot, hA, hB, add_zero] using hEeq
      by_cases hm5 : 5 ≤ m
      · apply ih (m - 1) (by omega) (by omega) (fun k : Fin (m - 1) ↦ wrot ⟨k.1, by omega⟩)
          (fun a b hab ↦ Fin.ext (by have := Fin.mk.inj (hwrotInj hab); omega))
        intro k; by_cases hk : k.1 + 1 < m - 1
        · have hmod := Nat.mod_eq_of_lt hk
          have h2 : (⟨k.1, by omega⟩ : Fin m) + 1 = ⟨k.1 + 1, by omega⟩ := by
            rw [← hsucc]; exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : k.1 + 1 < m)])
          simpa only [hmod, ← h2] using hrotAdj ⟨k.1, by omega⟩
        · have hmod : (k.1 + 1) % (m - 1) = 0 := by rw [show k.1 + 1 = m - 1 by omega, Nat.mod_self]
          have hidx : (⟨k.1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [mem_shadow_iff (by omega)]
          refine ⟨by simp only [hmod, hidx]; exact card_pair (hwrotInj.ne
              fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega), E, hEMem, fun x hx ↦ ?_⟩
          simp only [hmod, hidx, mem_insert, mem_singleton] at hx
          rw [← hErot]; simp only [mem_insert, mem_singleton]; tauto
      · have hm4 : m = 4 := by omega
        subst hm4
        obtain ⟨E₁, hE₁Mem, hE₁Sub⟩ := ((mem_shadow_iff (by omega)).mp (hrotAdj 0)).2
        obtain ⟨E₂, hE₂Mem, hE₂Sub⟩ := ((mem_shadow_iff (by omega)).mp (hrotAdj 1)).2
        have h0E : wrot 0 ∈ E := hErot ▸ by simp
        have h2E : wrot 2 ∈ E := hErot ▸ by simp
        have h1notE : wrot 1 ∉ E := by
          rw [← hErot]; simp only [mem_insert, mem_singleton, not_or]
          refine ⟨?_, ?_, ?_⟩ <;>
            exact hwrotInj.ne fun h ↦ by have := congrArg Fin.val h; simp at this
        have hE₁neE : E₁ ≠ E := fun h ↦ h1notE (h ▸ hE₁Sub (by simp))
        have hE₂neE : E₂ ≠ E := fun h ↦ h1notE (h ▸ hE₂Sub (by simp))
        rw [hasBergeCycle_iff]; by_cases h12 : E₁ = E₂
        · refine ⟨2, le_rfl, ![wrot 0, wrot 2], ![E₁, E], fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;>
                first | rfl | (exfalso; have := congrArg Fin.val (hwrotInj hab); simp at this),
            fun a b hab ↦ by fin_cases a <;> fin_cases b <;>
              first | rfl | exact absurd hab hE₁neE | exact absurd hab.symm hE₁neE,
            fun i ↦ by fin_cases i <;> assumption, fun i ↦ by
              fin_cases i
              · exact ⟨hE₁Sub (by simp), h12 ▸ hE₂Sub (by simp)⟩
              · exact ⟨h2E, h0E⟩⟩
        · refine ⟨3, by omega, ![wrot 0, wrot 1, wrot 2], ![E₁, E₂, E], fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;>
                first | rfl | (exfalso; have := congrArg Fin.val (hwrotInj hab); simp at this),
            fun a b hab ↦ by fin_cases a <;> fin_cases b <;>
              first | rfl | exact absurd hab h12 | exact absurd hab.symm h12 |
                exact absurd hab hE₁neE | exact absurd hab.symm hE₁neE |
                exact absurd hab hE₂neE | exact absurd hab.symm hE₂neE,
            fun i ↦ by fin_cases i <;> assumption, fun i ↦ by
              fin_cases i
              · exact ⟨hE₁Sub (by simp), hE₁Sub (by simp)⟩
              · exact ⟨hE₂Sub (by simp), hE₂Sub (by simp)⟩
              · exact ⟨h2E, h0E⟩⟩

/-! ## Section 3: Avoidability Characterization -/

private lemma one_half_le_pairHomMaxDensity_of_hasBergeCycle {V : Type*}
    [LinearOrder V] [DecidableEq V] {H : TauCeti.UniformHypergraph 3 V} {n : ℕ}
    {G : OrientedThreeGraph (Fin n)} {f : Finset V → Fin n}
    (hf : IsPairHom H G f) (hGedges : G.edges = pairHomEdges H f)
    (hcyc : HasBergeCycle G.toUniformHypergraph) : (1 / 2 : ℚ) ≤ pairHomMaxDensity H f := by
  classical
  rcases hasBergeCycle_iff.mp hcyc with ⟨t, ht, v, e, hv, heInj, heMem, hinc⟩
  have hexPre : ∀ i : Fin t, ∃ (h : Finset V) (hh : h ∈ H.edges),
      let tp := pairHomEdgeOfFinset f h (H.edge_card h hh)
      ({tp.1, tp.2.1, tp.2.2} : Finset (Fin n)) = e i := fun i ↦ by
    obtain ⟨tp, htp, htpEq⟩ := OrientedThreeGraph.mem_toUniformHypergraph_edges.mp (heMem i)
    rw [hGedges, pairHomEdges_def] at htp
    rcases mem_image.mp htp with ⟨⟨h, hh⟩, _, rfl⟩; exact ⟨h, hh, htpEq⟩
  let pre : Fin t → Finset V := fun i ↦ (hexPre i).choose
  have hpreMem : ∀ i, pre i ∈ H.edges := fun i ↦ (hexPre i).choose_spec.choose
  have hpreEq : ∀ i,
      let tp := pairHomEdgeOfFinset f (pre i) (H.edge_card _ (hpreMem i))
      ({tp.1, tp.2.1, tp.2.2} : Finset (Fin n)) = e i := fun i ↦ (hexPre i).choose_spec.choose_spec
  set S := Finset.univ.image pre
  have hSsub : S ⊆ H.edges := fun h hh ↦ by rcases mem_image.mp hh with ⟨i, _, rfl⟩; exact hpreMem i
  have hSne : S.Nonempty := ⟨pre ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩
  set H' := subHypergraph H S hSsub
  have hf' : IsPairHom H' G f := isPairHom_iff.mpr fun a b c hab hbc he ↦
    (isPairHom_iff.mp hf) a b c hab hbc (hSsub (by simpa [H'] using he))
  obtain ⟨_, hEcard, hVeq⟩ := pairHom_map_subHypergraph H' G f hf'
  have himgEq : (imageHypergraph H' G f hf').edges = univ.image e := by
    ext E
    simp only [imageHypergraph_edges, mem_image, mem_attach, true_and, Subtype.exists, mem_univ]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, hh, rfl⟩
      rcases mem_image.mp (by simpa [H'] using hh : h ∈ S) with ⟨i, _, rfl⟩
      exact ⟨i, (hpreEq i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨pre i, by rw [subHypergraph_edges]; exact mem_image_of_mem pre (mem_univ i), hpreEq i⟩
  have hEt : #(pairHomEdges H' f) = t := by
    rw [← hEcard, himgEq, card_image_of_injective _ heInj, card_fin]
  have hVle : #(pairHomVerts H' f) ≤ 2 * t := by
    rw [← hVeq, himgEq]
    exact card_biUnion_bergeCycle_le ht hv
      (fun i ↦ G.toUniformHypergraph.edge_card _ (heMem i)) hinc
  have hVpos : (0 : ℚ) < #(pairHomVerts H' f) := by
    rw [pairHomVerts_def]
    exact_mod_cast ((shadow_nonempty_of_edges_nonempty (by simpa [H'] using hSne)).image f).card_pos
  have hSmem : S ∈ H.edges.powerset.erase ∅ := mem_erase.mpr ⟨hSne.ne_empty, mem_powerset.mpr hSsub⟩
  refine le_trans ?_ (show (#(pairHomEdges H' f) : ℚ) / (#(pairHomVerts H' f) : ℚ) ≤
      pairHomMaxDensity H f from by
    rw [pairHomMaxDensity_def]; simp only [show (H.edges.powerset.erase ∅).Nonempty from ⟨S, hSmem⟩,
      ↓reduceDIte]
    exact Finset.le_max' _ ((#(pairHomEdges H' f) : ℚ) / (#(pairHomVerts H' f) : ℚ))
      (mem_image.mpr ⟨⟨S, hSmem⟩, mem_attach _ _, rfl⟩))
  rw [div_le_div_iff₀ (by positivity) hVpos, hEt]
  have hVleQ : (#(pairHomVerts H' f) : ℚ) ≤ 2 * (t : ℚ) := by exact_mod_cast hVle
  linarith

private lemma hasBergeCycle_of_one_half_le_pairHomMaxDensity {V : Type*}
    [LinearOrder V] [DecidableEq V] {H : TauCeti.UniformHypergraph 3 V} {n : ℕ}
    {G : OrientedThreeGraph (Fin n)} {f : Finset V → Fin n}
    (hf : IsPairHom H G f) (hdens : (1 / 2 : ℚ) ≤ pairHomMaxDensity H f) :
    HasBergeCycle G.toUniformHypergraph := by
  have hne : (H.edges.powerset.erase ∅).Nonempty := by
    by_contra h; rw [pairHomMaxDensity_def] at hdens; simp only [h, ↓reduceDIte] at hdens
    norm_num at hdens
  rw [pairHomMaxDensity_def] at hdens; simp only [hne, ↓reduceDIte] at hdens
  set vals := (H.edges.powerset.erase ∅).attach.image fun S ↦
    let H' := subHypergraph H S.1 (mem_powerset.mp (mem_erase.mp S.2).2)
    (#(pairHomEdges H' f) : ℚ) / (#(pairHomVerts H' f) : ℚ)
  rcases mem_image.mp (Finset.max'_mem vals (hne.attach.image _)) with ⟨⟨S, hS⟩, _, hSeq⟩
  have hSsub := mem_powerset.mp (mem_erase.mp hS).2
  set H' := subHypergraph H S hSsub
  have hSne := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
  have hf' : IsPairHom H' G f := isPairHom_iff.mpr fun a b c hab hbc he ↦
    (isPairHom_iff.mp hf) a b c hab hbc (hSsub (by simpa [H'] using he))
  set K := imageHypergraph H' G f hf'
  obtain ⟨hKsub, hKE, hKV⟩ := pairHom_map_subHypergraph H' G f hf'
  have hKne : K.edges.Nonempty := by
    rcases hSne with ⟨e₀, he₀⟩; rw [imageHypergraph_edges]
    exact ⟨_, mem_image.mpr ⟨⟨e₀, by simpa [H'] using he₀⟩, mem_attach _ _, rfl⟩⟩
  have hVpos : (0 : ℚ) < #(supportVerts K) := by
    rw [supportVerts_def, hKV, pairHomVerts_def]
    exact_mod_cast ((shadow_nonempty_of_edges_nonempty (by simpa [H'] using hSne)).image f).card_pos
  have hratio : (1 / 2 : ℚ) ≤ (#K.edges : ℚ) / (#(supportVerts K) : ℚ) := by
    rw [hKE, supportVerts_def, hKV]; exact hdens.trans (le_of_eq hSeq.symm)
  rw [div_le_div_iff₀ (by positivity) hVpos] at hratio
  have hle : #(supportVerts K) ≤ 2 * #K.edges := by
    exact_mod_cast (by linarith : (#(supportVerts K) : ℚ) ≤ 2 * (#K.edges : ℚ))
  have hKcyc : HasBergeCycle K := by
    by_contra hA
    have := two_mul_card_edges_add_one_le_card_supportVerts_of_isBergeAcyclic
      hKne (isBergeAcyclic_iff.mpr hA)
    omega
  rcases hasBergeCycle_iff.mp hKcyc with ⟨t, ht, v, e, hv, heInj, heMem, hinc⟩
  exact hasBergeCycle_iff.mpr ⟨t, ht, v, e, hv, heInj, fun i ↦ hKsub (heMem i), hinc⟩

/-- A finite $3$-graph `H` is avoidable if and only if `mpair H ≥ 1 / 2`. -/
theorem isAvoidable_iff_one_half_le_mpair {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) : IsAvoidable H ↔ (1 / 2 : ℚ) ≤ mpair H := by
  refine ⟨fun hAv ↦ ?_, fun hhalf ↦ isAvoidable_iff.mpr fun lo n G f hf ↦
    @hasBergeCycle_of_one_half_le_pairHomMaxDensity V lo _ H n G f hf
      (hhalf.trans ((@mpair_le_mpairOrd V _ lo _ H).trans
        (@mpairOrd_le_pairHomMaxDensity V (Fin n) lo _ _ H G f hf)))⟩
  obtain ⟨lo, hlo⟩ := exists_linearOrder_mpairOrd_eq_mpair H
  obtain ⟨n, G, f, hf, hGedges, hdens⟩ := @exists_pairHom_pairHomMaxDensity_eq_mpairOrd V lo _ H
  rw [← hlo, ← hdens]
  exact @one_half_le_pairHomMaxDensity_of_hasBergeCycle V lo _ H n G f hf hGedges
    ((isAvoidable_iff.mp hAv) lo n G f hf)

/-! ## Section 4: `123`-Inducibility Characterization -/

private lemma pairwiseDisjoint_of_sum_le_card_biUnion {α : Type*} [DecidableEq α]
    {S : Finset (Finset α)} (h : ∑ e ∈ S, #e ≤ #(S.biUnion id)) :
    (S : Set (Finset α)).PairwiseDisjoint id := by
  intro e₁ he₁ e₂ he₂ hne; change Disjoint e₁ e₂; rw [Finset.disjoint_left]; intro x hx₁ hx₂
  have he₁' := mem_coe.mp he₁; have he₂' := mem_coe.mp he₂
  have hunion : S.biUnion id = (S.erase e₁).biUnion id ∪ e₁ := by
    conv_lhs => rw [(insert_erase he₁').symm]; rw [biUnion_insert, id_eq, Finset.union_comm]
  have hinter : 1 ≤ #((S.erase e₁).biUnion id ∩ e₁) :=
    card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_biUnion.mpr ⟨e₂, mem_erase.mpr ⟨hne.symm, he₂'⟩, hx₂⟩, hx₁⟩⟩
  have hci := card_union_add_card_inter ((S.erase e₁).biUnion id) e₁
  have hbi : #((S.erase e₁).biUnion id) ≤ ∑ e ∈ S.erase e₁, #e := card_biUnion_le
  have hsum : ∑ e ∈ S.erase e₁, #e + #e₁ = ∑ e ∈ S, #e := sum_erase_add S _ he₁'
  rw [hunion] at h; omega

private lemma pairHomMaxDensity_le_one_third_of_123 {V : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {c : Finset V → Fin 3}
    (hc : ∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
      c {u, v} = 0 ∧ c {v, w} = 1 ∧ c {u, w} = 2) : mpairOrd H ≤ 1 / 3 := by
  let G0 : OrientedThreeGraph (Fin 3) :=
    { edges := {(0, 1, 2)}
      distinct_coords := by intro t ht; simp only [mem_singleton] at ht; subst ht; decide
      no_other_perm := by
        intro a b d h; simp only [mem_singleton] at h
        rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; decide }
  have hhom : IsPairHom H G0 c := isPairHom_iff.mpr fun u v w huv hvw he ↦ by
    obtain ⟨h1, h2, h3⟩ := hc u v w huv hvw he
    change (c {u, v}, c {v, w}, c {w, u}) ∈ ({(0, 1, 2)} : Finset _)
    rw [mem_singleton, Finset.pair_comm w u, h1, h2, h3]
  refine (mpairOrd_le_pairHomMaxDensity hhom).trans ?_; rw [pairHomMaxDensity_def]
  split_ifs with hne
  · refine Finset.max'_le _ _ _ fun q hq ↦ ?_
    rcases mem_image.mp hq with ⟨⟨S, hS⟩, _, rfl⟩
    set H' := subHypergraph H S (mem_powerset.mp (mem_erase.mp hS).2)
    rcases nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1 with ⟨e₀, he₀⟩
    have hEsub : pairHomEdges H' c ⊆ {(0, 1, 2)} := fun t ht ↦ by
      rw [pairHomEdges_def] at ht; rcases mem_image.mp ht with ⟨⟨e, he⟩, _, rfl⟩
      exact pairHomEdgeOfFinset_mem_edges hhom
        ((mem_powerset.mp (mem_erase.mp hS).2) (by simpa [H'] using he))
    have hEcard : #(pairHomEdges H' c) ≤ 1 := (card_le_card hEsub).trans (by simp)
    have hVeq : ({0, 1, 2} : Finset (Fin 3)) ⊆ pairHomVerts H' c := by
      have he₀' : e₀ ∈ H'.edges := by simpa [H'] using he₀
      have he₀H : e₀ ∈ H.edges := (mem_powerset.mp (mem_erase.mp hS).2) he₀
      set p := e₀.orderEmbOfFin (H.edge_card e₀ he₀H)
      have h01 : p 0 < p 1 := p.strictMono (by decide)
      have h12 : p 1 < p 2 := p.strictMono (by decide)
      have heq := finset_card_three_eq_orderEmb e₀ (H.edge_card e₀ he₀H)
      obtain ⟨hc0, hc1, hc2⟩ := hc (p 0) (p 1) (p 2) h01 h12 (heq ▸ he₀H)
      obtain ⟨ha, hb, hcc⟩ :=
        pair_mem_shadow_of_triple h01.ne h12.ne (h01.trans h12).ne (heq ▸ he₀')
      intro x hx; rw [pairHomVerts_def]; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_image.mpr ⟨{p 0, p 1}, ha, hc0⟩
      · exact mem_image.mpr ⟨{p 1, p 2}, hb, hc1⟩
      · exact mem_image.mpr ⟨{p 2, p 0}, hcc, by rw [Finset.pair_comm]; exact hc2⟩
    have hVcard : 3 ≤ #(pairHomVerts H' c) :=
      (show 3 = #({0, 1, 2} : Finset (Fin 3)) by decide).le.trans (card_le_card hVeq)
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < #(pairHomVerts H' c))) (by positivity)]
    have h1 : (#(pairHomEdges H' c) : ℚ) ≤ 1 := by exact_mod_cast hEcard
    have h3 : (3 : ℚ) ≤ #(pairHomVerts H' c) := by exact_mod_cast hVcard
    linarith
  · norm_num

private lemma exists_123_of_pairHomMaxDensity_eq_one_third {V : Type*}
    [LinearOrder V] [DecidableEq V] {H : TauCeti.UniformHypergraph 3 V}
    (hH : H.edges.Nonempty) {n : ℕ} {G : OrientedThreeGraph (Fin n)} {f : Finset V → Fin n}
    (hf : IsPairHom H G f) (hdens : pairHomMaxDensity H f = 1 / 3) :
    ∃ c : Finset V → Fin 3,
      ∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
        c {u, v} = 0 ∧ c {v, w} = 1 ∧ c {u, w} = 2 := by
  classical
  have hratio : (#(pairHomEdges H f) : ℚ) / (#(pairHomVerts H f) : ℚ) ≤ 1 / 3 := by
    rw [← hdens, pairHomMaxDensity_def]
    have hHmem : H.edges ∈ H.edges.powerset.erase ∅ :=
      mem_erase.mpr ⟨hH.ne_empty, mem_powerset.mpr Subset.rfl⟩
    have hne : (H.edges.powerset.erase ∅).Nonempty := ⟨H.edges, hHmem⟩
    simp only [hne, ↓reduceDIte]
    have hsub : subHypergraph H H.edges Subset.rfl = H := by ext; rw [subHypergraph_edges]
    exact Finset.le_max' _ _ (mem_image.mpr ⟨⟨H.edges, hHmem⟩, mem_attach _ _, by simp [hsub]⟩)
  set K := imageHypergraph H G f hf
  obtain ⟨_, hKE, hKV⟩ := pairHom_map_subHypergraph H G f hf
  have hVpos : (0 : ℚ) < #(pairHomVerts H f) := by
    rw [pairHomVerts_def]; exact_mod_cast ((shadow_nonempty_of_edges_nonempty hH).image f).card_pos
  rw [div_le_div_iff₀ hVpos (by positivity)] at hratio
  have h3le : 3 * #K.edges ≤ #(K.edges.biUnion id) := by
    rw [hKE, hKV]; have : 3 * (#(pairHomEdges H f) : ℚ) ≤ (#(pairHomVerts H f) : ℚ) := by linarith
    exact_mod_cast this
  have hdisj : (K.edges : Set (Finset (Fin n))).PairwiseDisjoint id :=
    pairwiseDisjoint_of_sum_le_card_biUnion <| by
      rw [sum_congr rfl fun e he ↦ K.edge_card e he]; simp [mul_comm, h3le]
  have huniq : ∀ t₁ ∈ pairHomEdges H f, ∀ t₂ ∈ pairHomEdges H f, ∀ x : Fin n,
      x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin n)) →
      x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin n)) → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ x hx₁ hx₂; rw [pairHomEdges_def] at ht₁ ht₂
    rcases mem_image.mp ht₁ with ⟨⟨e₁, he₁⟩, _, rfl⟩
    rcases mem_image.mp ht₂ with ⟨⟨e₂, he₂⟩, _, rfl⟩
    have hK : ∀ (e : Finset V) (he : e ∈ H.edges),
        let p := pairHomEdgeOfFinset f e (H.edge_card e he)
        ({p.1, p.2.1, p.2.2} : Finset (Fin n)) ∈ K.edges := fun e he ↦ by
      rw [imageHypergraph_edges]; exact mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, rfl⟩
    refine oriented_triple_eq_of_finset_eq
      (pairHomEdgeOfFinset_mem_edges hf he₁) (pairHomEdgeOfFinset_mem_edges hf he₂) ?_
    by_contra hne; exact Finset.disjoint_left.mp (hdisj (hK e₁ he₁) (hK e₂ he₂) hne) hx₁ hx₂
  let c : Finset V → Fin 3 := fun A ↦
    if ∃ t ∈ pairHomEdges H f, f A = t.1 then 0
    else if ∃ t ∈ pairHomEdges H f, f A = t.2.1 then 1 else 2
  refine ⟨c, fun u v w huv hvw he ↦ ?_⟩
  have htMem : (f {u, v}, f {v, w}, f {w, u}) ∈ pairHomEdges H f := by
    rw [pairHomEdges_def]; exact mem_image.mpr ⟨⟨{u, v, w}, he⟩, mem_attach _ _,
      pairHomEdgeOfFinset_eq_of_lt f huv hvw (H.edge_card _ he)⟩
  obtain ⟨h12, h23, h13⟩ := G.distinct_coords _ ((isPairHom_iff.mp hf) u v w huv hvw he)
  have hnot1 : ∀ {x : Fin n}, x ∈ ({f {u, v}, f {v, w}, f {w, u}} : Finset (Fin n)) →
      x ≠ f {u, v} → ¬ ∃ t ∈ pairHomEdges H f, x = t.1 := fun {x} hx hne ⟨t, ht, hxt⟩ ↦
    hne (by rw [← huniq _ htMem _ ht x hx (by rw [hxt]; simp)] at hxt; exact hxt)
  have hnot2 : ∀ {x : Fin n}, x ∈ ({f {u, v}, f {v, w}, f {w, u}} : Finset (Fin n)) →
      x ≠ f {v, w} → ¬ ∃ t ∈ pairHomEdges H f, x = t.2.1 := fun {x} hx hne ⟨t, ht, hxt⟩ ↦
    hne (by rw [← huniq _ htMem _ ht x hx (by rw [hxt]; simp)] at hxt; exact hxt)
  refine ⟨?_, ?_, ?_⟩
  · simp only [c]; rw [ite_eq_left_iff]; exact fun h ↦ absurd ⟨_, htMem, rfl⟩ h
  · simp only [c, hnot1 (by simp) h12.symm, ↓reduceIte]
    rw [ite_eq_left_iff]; exact fun h ↦ absurd ⟨_, htMem, rfl⟩ h
  · simp only [c, Finset.pair_comm u w, hnot1 (by simp) h13.symm, hnot2 (by simp) h23.symm,
    ↓reduceIte]

/-- A nonempty finite $3$-graph `H` is `123`-inducible if and only if `mpair H = 1 / 3`. -/
theorem is123Inducible_iff_mpair_eq_one_third {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} (hH : H.edges.Nonempty) :
    Is123Inducible H ↔ mpair H = 1 / 3 := by
  refine ⟨fun h123 ↦ ?_, fun hmp ↦ ?_⟩
  · rcases is123Inducible_iff.mp h123 with ⟨lo, c, hc⟩
    exact le_antisymm
      ((@mpair_le_mpairOrd V _ lo _ H).trans (@pairHomMaxDensity_le_one_third_of_123 V lo _ H c hc))
      (one_third_le_mpair hH)
  · obtain ⟨lo, hlo⟩ := exists_linearOrder_mpairOrd_eq_mpair H
    obtain ⟨n, G, f, hf, _, hdens⟩ := @exists_pairHom_pairHomMaxDensity_eq_mpairOrd V lo _ H
    obtain ⟨c, hc⟩ := @exists_123_of_pairHomMaxDensity_eq_one_third V lo _ H hH n G f hf
      (hdens.trans (hlo.trans hmp))
    exact is123Inducible_iff.mpr ⟨lo, c, hc⟩

/-- Any finite $3$-graph with `1 / 3 < mpair H` is not `123`-inducible. -/
theorem not_is123Inducible_of_one_third_lt_mpair {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} (h : (1 / 3 : ℚ) < mpair H) : ¬ Is123Inducible H := by
  intro h123
  have := (is123Inducible_iff_mpair_eq_one_third (edges_nonempty_of_one_third_lt_mpair h)).mp h123
  linarith

/-! ## Section 5: Explicit Construction with `1 / 3 < mpair H < 1 / 2` -/

private lemma link_123_same_side {V : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {c : Finset V → Fin 3}
    (hc : ∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
      c {u, v} = 0 ∧ c {v, w} = 1 ∧ c {u, w} = 2)
    {w b x y : V} (hx : ({w, b, x} : Finset V) ∈ H.edges) (hy : ({w, b, y} : Finset V) ∈ H.edges) :
    x < b ↔ y < b := by
  have hne3 : ∀ {a₁ a₂ a₃ : V}, ({a₁, a₂, a₃} : Finset V) ∈ H.edges →
      a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃ := fun {a₁ a₂ a₃} he ↦ by
    have hc3 := H.edge_card _ he
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> subst h
    · have := card_le_two (a := a₁) (b := a₃); simp only [insert_idem] at hc3; omega
    · have := card_le_two (a := a₁) (b := a₂)
      rw [show ({a₁, a₂, a₂} : Finset V) = {a₁, a₂} by ext z; simp] at hc3; omega
    · have := card_le_two (a := a₁) (b := a₂)
      rw [show ({a₁, a₂, a₁} : Finset V) = {a₁, a₂} by ext z; simp; tauto] at hc3; omega
  have hside : ∀ z : V, ({w, b, z} : Finset V) ∈ H.edges →
      (w < b → (z < b ↔ c {w, b} ≠ 0)) ∧ (b < w → (z < b ↔ c {w, b} = 1)) := by
    intro z hz; obtain ⟨_, hbz, hwz⟩ := hne3 hz
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · rcases lt_trichotomy z w with hzw | rfl | hwz'
      · simp [(hc z w b hzw hlt (by convert hz using 1; ext a; simp; tauto)).2.1, hzw.trans hlt]
      · exact absurd rfl hwz.symm
      · rcases lt_trichotomy z b with hzb | rfl | hbz'
        · simp [(hc w z b hwz' hzb (by convert hz using 1; ext a; simp; tauto)).2.2, hzb]
        · exact absurd rfl hbz.symm
        · simp [(hc w b z hlt hbz' hz).1, hbz'.not_gt]
    · rcases lt_trichotomy z b with hzb | rfl | hbz'
      · have h1 := (hc z b w hzb hlt (by convert hz using 1; ext a; simp; tauto)).2.1
        rw [Finset.pair_comm] at h1; simp [h1, hzb]
      · exact absurd rfl hbz.symm
      · rcases lt_trichotomy z w with hzw | rfl | hwz'
        · have h2 := (hc b z w hbz' hzw (by convert hz using 1; ext a; simp; tauto)).2.2
          rw [Finset.pair_comm] at h2; simp [h2, hbz'.not_gt]
        · exact absurd rfl hwz.symm
        · have h0 := (hc b w z hlt hwz' (by convert hz using 1; ext a; simp; tauto)).1
          rw [Finset.pair_comm] at h0; simp [h0, hbz'.not_gt]
  rcases lt_or_gt_of_ne (hne3 hx).1 with hlt | hlt
  · rw [(hside x hx).1 hlt, (hside y hy).1 hlt]
  · rw [(hside x hx).2 hlt, (hside y hy).2 hlt]

/-- In any `123`-colored $w$-link of a path `p 0, ..., p (k-1)`, the path vertices strictly
alternate in order (`p 0 < p 1 > p 2 < ...` or `p 0 > p 1 < p 2 > ...`). -/
theorem linkPath_123_alternating {V : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {c : Finset V → Fin 3}
    (hc : ∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
      c {u, v} = 0 ∧ c {v, w} = 1 ∧ c {u, w} = 2)
    {w : V} {k : ℕ} (p : Fin k → V)
    (hp : ∀ i : ℕ, (hi : i + 1 < k) →
      ({w, p ⟨i, by omega⟩, p ⟨i + 1, hi⟩} : Finset V) ∈ H.edges) :
    (∀ i : ℕ, (hi : i + 1 < k) →
      if Even i then p ⟨i, by omega⟩ < p ⟨i + 1, hi⟩
      else p ⟨i + 1, hi⟩ < p ⟨i, by omega⟩) ∨
    (∀ i : ℕ, (hi : i + 1 < k) →
      if Even i then p ⟨i + 1, hi⟩ < p ⟨i, by omega⟩
      else p ⟨i, by omega⟩ < p ⟨i + 1, hi⟩) := by
  have hne : ∀ i : ℕ, (hi : i + 1 < k) → p ⟨i, by omega⟩ ≠ p ⟨i + 1, hi⟩ := by
    intro i hi heq; have hcard := H.edge_card _ (hp i hi); rw [heq] at hcard
    rw [show ({w, p ⟨i + 1, hi⟩, p ⟨i + 1, hi⟩} : Finset V) =
      {w, p ⟨i + 1, hi⟩} by ext a; simp] at hcard
    have := card_le_two (a := w) (b := p ⟨i + 1, hi⟩); omega
  have hstep : ∀ i : ℕ, (hi : i + 2 < k) →
      (p ⟨i, by omega⟩ < p ⟨i + 1, by omega⟩ ↔ p ⟨i + 2, hi⟩ < p ⟨i + 1, by omega⟩) := fun i hi ↦
    link_123_same_side hc (by convert hp i (by omega) using 1; ext a; simp; tauto) (hp (i + 1) hi)
  by_cases hk : 1 < k
  · have halt : ∀ i : ℕ, (hi : i + 1 < k) →
        (p ⟨i, by omega⟩ < p ⟨i + 1, hi⟩ ↔ (Even i ↔ p ⟨0, by omega⟩ < p ⟨1, hk⟩)) := by
      intro i; induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hlt_iff : p ⟨i + 1, by omega⟩ < p ⟨i + 2, hi⟩ ↔
          ¬ p ⟨i + 2, hi⟩ < p ⟨i + 1, by omega⟩ :=
          ⟨fun h ↦ h.not_gt, fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hne (i + 1) hi)⟩
        rw [hlt_iff, ← hstep i hi, ih (by omega), Nat.even_add_one]; tauto
    rcases lt_or_gt_of_ne (hne 0 hk) with h0 | h0
    · left; intro i hi; split_ifs with he
      · exact (halt i hi).mpr (iff_of_true he h0)
      · exact lt_of_le_of_ne (not_lt.mp fun h ↦ he (((halt i hi).mp h).mpr h0)) (hne i hi).symm
    · right; intro i hi; split_ifs with he
      · refine lt_of_le_of_ne (not_lt.mp fun h ↦ h0.not_gt (((halt i hi).mp h).mp he)) ?_
        exact (hne i hi).symm
      · exact (halt i hi).mpr (iff_of_false he h0.not_gt)
  · left; intro i hi; omega

private lemma stepwise_card_shadow_ge {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {m : ℕ} (e : Fin m → Finset V)
    (hEdges : H.edges = Finset.univ.image e)
    (hStep : ∀ k : Fin m, 0 < k.1 →
      #((e k).powersetCard 2 ∩
        ((Finset.univ.filter fun j : Fin m ↦ j.1 < k.1).biUnion
          fun j ↦ (e j).powersetCard 2)) ≤ 1)
    {S : Finset (Finset V)} (hS : S ⊆ H.edges) (hSne : S.Nonempty) :
    2 * #S + 1 ≤ #(subHypergraph H S hS).shadow := by
  have heCard : ∀ i : Fin m, #(e i) = 3 := fun i ↦
    H.edge_card (e i) (hEdges ▸ mem_image_of_mem e (mem_univ i))
  have hshEq : ∀ (T : Finset (Finset V)) (hT : T ⊆ H.edges),
      (subHypergraph H T hT).shadow = T.biUnion (fun f ↦ f.powersetCard 2) := fun T hT ↦ by
    ext A; rw [mem_shadow_iff (by omega)]; simp only [subHypergraph_edges, mem_biUnion,
      mem_powersetCard]
    exact ⟨fun ⟨hA, f, hf, hsub⟩ ↦ ⟨f, hf, hsub, hA⟩, fun ⟨f, hf, hsub, hA⟩ ↦ ⟨hA, f, hf, hsub⟩⟩
  suffices ∀ n : ℕ, ∀ (T : Finset (Finset V)) (hT : T ⊆ H.edges), #T = n → T.Nonempty →
      2 * #T + 1 ≤ #(subHypergraph H T hT).shadow from this #S S hS rfl hSne
  intro n; induction n with
  | zero => intro T _ hn hne; exact absurd (card_pos.mpr hne) (by omega)
  | succ r ih =>
    intro T hT hcard hTne
    set I : Finset (Fin m) := Finset.univ.filter fun j ↦ e j ∈ T
    have hIne : I.Nonempty := by
      rcases hTne with ⟨f, hf⟩; rcases mem_image.mp (hEdges ▸ hT hf) with ⟨j, _, rfl⟩
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
    set k := I.max' hIne
    have hkT : e k ∈ T := (mem_filter.mp (Finset.max'_mem I hIne)).2
    have h3 : #((e k).powersetCard 2) = 3 := by rw [card_powersetCard, heCard k]; decide
    rcases r with _ | r
    · rcases card_eq_one.mp hcard with ⟨f, rfl⟩
      rw [hshEq, ← mem_singleton.mp hkT, Finset.singleton_biUnion, h3, card_singleton]
    · set T' := T.erase (e k)
      have hT'sub : T' ⊆ H.edges := (erase_subset _ _).trans hT
      have hT'card : #T' = r + 1 := by rw [card_erase_of_mem hkT, hcard]; omega
      have hT'ne : T'.Nonempty := card_pos.mp (by omega)
      have hIH := ih T' hT'sub hT'card hT'ne
      have hprev : ∀ g ∈ T', ∃ j : Fin m, j.1 < k.1 ∧ e j = g := fun g hg ↦ by
        obtain ⟨hgNe, hgT⟩ :=
          mem_erase.mp hg; rcases mem_image.mp (hEdges ▸ hT hgT) with ⟨j, _, rfl⟩
        exact ⟨j, lt_of_le_of_ne (Finset.le_max' I j (mem_filter.mpr ⟨mem_univ _, hgT⟩))
          (Fin.val_ne_of_ne fun h ↦ hgNe (congrArg e h)), rfl⟩
      have hkPos : 0 < k.1 := by rcases hT'ne with ⟨g, hg⟩; obtain ⟨j, hjk, _⟩ := hprev g hg; omega
      have hT'sh : (subHypergraph H T' hT'sub).shadow ⊆
          (Finset.univ.filter fun j : Fin m ↦ j.1 < k.1).biUnion fun j ↦ (e j).powersetCard 2 := by
        rw [hshEq]; intro A hA; rcases mem_biUnion.mp hA with ⟨g, hg, hAg⟩
        obtain ⟨j, hjk, rfl⟩ :=
          hprev g hg; exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hjk⟩, hAg⟩
      have hinter := (card_le_card (inter_subset_inter_left hT'sh)).trans (hStep k hkPos)
      have hunion : (subHypergraph H T hT).shadow =
          (e k).powersetCard 2 ∪ (subHypergraph H T' hT'sub).shadow := by
        rw [hshEq, hshEq]; conv_lhs => rw [(insert_erase hkT).symm]; rw [biUnion_insert]
      have hci := card_union_add_card_inter ((e k).powersetCard 2)
        (subHypergraph H T' hT'sub).shadow
      rw [hunion]; omega

/-- Stepwise edge-addition criterion: if a nonempty finite $3$-graph `H` can be built from a
single edge by iteratively adding edges that each share at most one shadow pair with the union of
previous edges, then `mpair H < 1 / 2`. -/
theorem exists_mpair_lt_one_half_of_stepwise {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {m : ℕ} (hm : 1 ≤ m) (e : Fin m → Finset V)
    (hEdges : H.edges = Finset.univ.image e)
    (hStep : ∀ k : Fin m, 0 < k.1 →
      #((e k).powersetCard 2 ∩
        ((Finset.univ.filter fun j : Fin m ↦ j.1 < k.1).biUnion
          fun j ↦ (e j).powersetCard 2)) ≤ 1) : mpair H < 1 / 2 := by
  let lo : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let G := @orientedThreeGraphOfValid V (Finset V) lo _ _ H id (@isValidPairMap_id V lo _ H)
  have hf : @IsPairHom V (Finset V) lo _ H G id := (@isPairHom_iff V (Finset V) lo _ H G id).mpr
    fun u v w huv hvw he ↦ by
      change ({u, v}, {v, w}, {w, u}) ∈ @pairHomEdges V (Finset V) lo _ _ H id
      rw [@pairHomEdges_def V (Finset V) lo _ _ H id]
      exact mem_image.mpr ⟨⟨{u, v, w}, he⟩, mem_attach _ _,
        @pairHomEdgeOfFinset_eq_of_lt V (Finset V) lo _ id u v w huv hvw (H.edge_card _ he)⟩
  have hneH : (H.edges.powerset.erase ∅).Nonempty :=
    ⟨{e ⟨0, hm⟩}, mem_erase.mpr ⟨singleton_ne_empty _,
      mem_powerset.mpr (singleton_subset_iff.mpr (hEdges ▸ mem_image_of_mem e (mem_univ _)))⟩⟩
  refine ((@mpair_le_mpairOrd V _ lo _ H).trans
    (@mpairOrd_le_pairHomMaxDensity V (Finset V) lo _ _ H G id hf)).trans_lt ?_
  rw [@pairHomMaxDensity_def V (Finset V) lo _ _ H id]; simp only [hneH, ↓reduceDIte]
  refine (Finset.max'_lt_iff _ _).mpr fun q hq ↦ ?_
  rcases mem_image.mp hq with ⟨⟨S, hS⟩, _, rfl⟩
  have hSsub := mem_powerset.mp (mem_erase.mp hS).2; set H' := subHypergraph H S hSsub
  have hsh : 2 * #S + 1 ≤ #H'.shadow := stepwise_card_shadow_ge e hEdges hStep hSsub
    (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
  have hVeq : #(pairHomVerts H' id) = #H'.shadow := by rw [pairHomVerts_def, Finset.image_id]
  have hEle : #(@pairHomEdges V (Finset V) lo _ _ H' id) ≤ #S := by
    rw [@pairHomEdges_def V (Finset V) lo _ _ H' id]; exact card_image_le.trans (by simp [H'])
  rw [div_lt_div_iff₀ (by exact_mod_cast (by omega : 0 < #(pairHomVerts H' id))) (by positivity)]
  have hbQ : 2 * (#(@pairHomEdges V (Finset V) lo _ _ H' id) : ℚ) + 1 ≤ #(pairHomVerts H' id) := by
    exact_mod_cast (by omega : 2 * _ + 1 ≤ _)
  linarith

private def mpairGapUPath (i : Fin 12) : Fin 18 := ⟨i.1 + 1, by omega⟩

private def mpairGapVPath (i : Fin 12) : Fin 18 :=
  match i.1 with
  | 0 => 2 | 1 => 5 | 2 => 14 | 3 => 15 | 4 => 6 | 5 => 1
  | 6 => 11 | 7 => 8 | 8 => 16 | 9 => 17 | 10 => 7 | _ => 12

private def mpairGapEdge (k : Fin 22) : Finset (Fin 18) :=
  if h : k.1 < 11 then {0, mpairGapUPath ⟨k.1, by omega⟩, mpairGapUPath ⟨k.1 + 1, by omega⟩}
  else {13, mpairGapVPath ⟨k.1 - 11, by omega⟩, mpairGapVPath ⟨k.1 - 10, by omega⟩}

/-- The explicit 18-vertex, 22-edge $3$-graph obtained by linearly gluing two 11-edge link paths,
witnessing `1 / 3 < mpair H < 1 / 2`. -/
def mpairGapWitness : TauCeti.UniformHypergraph 3 (Fin 18) where
  edges := Finset.univ.image mpairGapEdge
  edge_card := by intro E hE; rcases mem_image.mp hE with ⟨k, _, rfl⟩; fin_cases k <;> decide

private lemma not_123_of_glued_linkPaths {V : Type*} [LinearOrder V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {c : Finset V → Fin 3}
    (hc : ∀ u v w : V, u < v → v < w → ({u, v, w} : Finset V) ∈ H.edges →
      c {u, v} = 0 ∧ c {v, w} = 1 ∧ c {u, w} = 2)
    (u v : V) (uP vP : Fin 12 → V)
    (hu : ∀ i : ℕ, (hi : i + 1 < 12) →
      ({u, uP ⟨i, by omega⟩, uP ⟨i + 1, hi⟩} : Finset V) ∈ H.edges)
    (hv : ∀ i : ℕ, (hi : i + 1 < 12) →
      ({v, vP ⟨i, by omega⟩, vP ⟨i + 1, hi⟩} : Finset V) ∈ H.edges)
    (h1 : vP 0 = uP 1) (h2 : vP 1 = uP 4) (h3 : vP 4 = uP 5) (h4 : vP 5 = uP 0)
    (h5 : vP 6 = uP 10) (h6 : vP 7 = uP 7) (h7 : vP 10 = uP 6) (h8 : vP 11 = uP 11) : False := by
  have hp : ∀ {P : Fin 12 → V} (R : V → V → Prop),
      (∀ i : ℕ, (hi : i + 1 < 12) →
        if Even i then R (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)
        else R (P ⟨i + 1, hi⟩) (P ⟨i, by omega⟩)) →
      R (P 0) (P 1) ∧ R (P 4) (P 5) ∧ R (P 6) (P 7) ∧ R (P 10) (P 11) := fun _ h ↦
    ⟨by simpa [Even.zero] using h 0 (by omega),
     by simpa [show Even 4 by decide] using h 4 (by omega),
     by simpa [show Even 6 by decide] using h 6 (by omega),
     by simpa [show Even 10 by decide] using h 10 (by omega)⟩
  rcases linkPath_123_alternating hc uP hu with hU | hU <;>
    rcases linkPath_123_alternating hc vP hv with hV | hV
  · obtain ⟨_, _, _, _⟩ := hp (· < ·) hU; obtain ⟨_, _, _, _⟩ := hp (· < ·) hV; order
  · obtain ⟨_, _, _, _⟩ := hp (· < ·) hU; obtain ⟨_, _, _, _⟩ := hp (· > ·) hV; order
  · obtain ⟨_, _, _, _⟩ := hp (· > ·) hU; obtain ⟨_, _, _, _⟩ := hp (· < ·) hV; order
  · obtain ⟨_, _, _, _⟩ := hp (· > ·) hU; obtain ⟨_, _, _, _⟩ := hp (· > ·) hV; order

private lemma mpairGapWitness_not_is123Inducible : ¬ Is123Inducible mpairGapWitness := by
  intro h123; rcases is123Inducible_iff.mp h123 with ⟨lo, c, hc⟩
  exact @not_123_of_glued_linkPaths (Fin 18) lo _ mpairGapWitness c hc 0 13
    mpairGapUPath mpairGapVPath
    (fun i hi ↦ mem_image.mpr ⟨⟨i, by omega⟩, mem_univ _, by
      simp [mpairGapEdge, show i < 11 by omega]⟩)
    (fun i hi ↦ mem_image.mpr ⟨⟨i + 11, by omega⟩, mem_univ _, by
      simp [mpairGapEdge, show ¬ i + 11 < 11 by omega, show i + 11 - 10 = i + 1 by omega]⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl

private lemma mpairGapEdge_step (k : Fin 22) (hk : 0 < k.1) :
    #((mpairGapEdge k).powersetCard 2 ∩
      ((Finset.univ.filter fun j : Fin 22 ↦ j.1 < k.1).biUnion
        fun j ↦ (mpairGapEdge j).powersetCard 2)) ≤ 1 := by
  have haux : ∀ a b c : Fin 18, mpairGapEdge k = {a, b, c} →
      (∀ j : Fin 22, j.1 < k.1 → ¬ ({a, c} ⊆ mpairGapEdge j)) →
      (∀ j : Fin 22, j.1 < k.1 → ¬ ({b, c} ⊆ mpairGapEdge j)) →
      ∃ p : Finset (Fin 18), ∀ A ∈ (mpairGapEdge k).powersetCard 2,
        (∃ j : Fin 22, j.1 < k.1 ∧ A ⊆ mpairGapEdge j) → A = p := by
    intro a b c heq hac hbc; refine ⟨{a, b}, fun A hA ⟨j, hjk, hAj⟩ ↦ ?_⟩
    rw [heq, mem_powersetCard] at hA; obtain ⟨hsub, hcard2⟩ := hA
    by_cases hcin : c ∈ A
    · have hne : (A.erase c).Nonempty := card_pos.mp (by rw [card_erase_of_mem hcin, hcard2]; omega)
      rcases hne with ⟨x, hx⟩; obtain ⟨hxc, hxA⟩ := mem_erase.mp hx
      have hpairSub : ({x, c} : Finset (Fin 18)) ⊆ mpairGapEdge j := fun z hz ↦ by
        simp only [mem_insert, mem_singleton] at hz
        exact hz.elim (fun h ↦ h ▸ hAj hxA) (fun h ↦ h ▸ hAj hcin)
      rcases (by simpa using hsub hxA : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
      · exact (hac j hjk hpairSub).elim
      · exact (hbc j hjk hpairSub).elim
      · exact (hxc rfl).elim
    · refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hcard2]; exact card_le_two)
      have := hsub hz; simp only [mem_insert, mem_singleton] at this ⊢; grind
  obtain ⟨p, hp⟩ : ∃ p : Finset (Fin 18), ∀ A ∈ (mpairGapEdge k).powersetCard 2,
      (∃ j : Fin 22, j.1 < k.1 ∧ A ⊆ mpairGapEdge j) → A = p := by
    fin_cases k
    · exact absurd hk (by decide)
    all_goals exact haux _ _ _ rfl (by decide) (by decide)
  exact (card_le_card fun A hA ↦ by
    obtain ⟨hA1, hA2⟩ := mem_inter.mp hA; rcases mem_biUnion.mp hA2 with ⟨j, hj, hAj⟩
    exact mem_singleton.mpr (hp A hA1 ⟨j, (mem_filter.mp hj).2, (mem_powersetCard.mp hAj).1⟩)).trans
      (by simp)

/-- There exists a finite $3$-graph `H` satisfying `1 / 3 < mpair H < 1 / 2`. -/
theorem exists_one_third_lt_mpair_lt_one_half :
    ∃ (m : ℕ) (H : TauCeti.UniformHypergraph 3 (Fin m)),
      (1 / 3 : ℚ) < mpair H ∧ mpair H < 1 / 2 := by
  refine ⟨18, mpairGapWitness, ?_,
    exists_mpair_lt_one_half_of_stepwise (by omega) mpairGapEdge rfl mpairGapEdge_step⟩
  have hne : mpairGapWitness.edges.Nonempty := ⟨mpairGapEdge 0, mem_image_of_mem _ (mem_univ _)⟩
  exact lt_of_le_of_ne (one_third_le_mpair hne) fun h ↦
    mpairGapWitness_not_is123Inducible ((is123Inducible_iff_mpair_eq_one_third hne).mpr h.symm)

end

end Papers.arxiv_2404_02021
