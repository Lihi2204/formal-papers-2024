module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import PaperLib.Combinatorics.Hypergraph.Girth
public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Sunflowers, High-Girth `2`-Connected Obstructions, and Loose Hypergraph Cycles

This module formalizes the hypergraph sunflower, Berge-girth, and loose-cycle foundations from
Section 4 and the Appendix of Dhruv Mubayi and Jacques Verstraëte, *Erdős-Rogers functions for
arbitrary pairs of graphs* (`arXiv:2407.03121v1`, lines 366–370, 409, and 485):

1. **Erdős–Rado sunflower lemma for uniform hypergraphs**:
   `exists_sunflower_of_card_lt` and core-refined `exists_isSunflowerWithCore_of_card_lt`.
2. **`2`-connected embedding obstruction at high Berge girth**:
   `exists_mem_edgeSet_range_subset_of_isVertexConnected_two`,
   `exists_mem_edges_image_univ_subset_of_isVertexConnected_two`, and
   `free_of_isVertexConnected_two_of_card_eq_add_one`, proving that every subgraph copy of a
   `2`-vertex-connected graph `G` of order at most `k` inside a graph covered by hyperedges of a
   hypergraph of extended Berge girth at least `k + 1` must lie entirely inside a single hyperedge.
3. **Loose hypergraph cycles**: `HasLooseCycle` (for `ℓ = 2`, two distinct edges sharing at least
   two vertices; for `ℓ ≥ 3`, `ℓ` distinct edges forming a loose `ℓ`-cycle) and
   `not_hasLooseCycle_of_le_egirth` (extended Berge girth at least `g` precludes loose `ℓ`-cycles
   for `2 ≤ ℓ < g`).

## Main declarations

- `exists_sunflower_of_card_lt`, `exists_isSunflowerWithCore_of_card_lt`
- `exists_mem_edgeSet_range_subset_of_isVertexConnected_two`,
  `exists_mem_edges_image_univ_subset_of_isVertexConnected_two`,
  `free_of_isVertexConnected_two_of_card_eq_add_one`
- `HasLooseCycle`, `hasLooseCycle_def`, `not_hasLooseCycle_of_le_egirth`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Section 4 and Appendix):
  - `\label{ersun}` (Lemma 4, lines 368–370):
    `exists_sunflower_of_card_lt`, `exists_isSunflowerWithCore_of_card_lt`.
  - Line 409 (`2`-connected cycle-lifting obstruction in high-girth uniform hypergraphs):
    `exists_mem_edgeSet_range_subset_of_isVertexConnected_two`,
    `exists_mem_edges_image_univ_subset_of_isVertexConnected_two`,
    `free_of_isVertexConnected_two_of_card_eq_add_one`.
  - Line 485 (loose `2`-cycles and `ℓ`-cycles in `r`-uniform hypergraphs):
    `HasLooseCycle`, `not_hasLooseCycle_of_le_egirth`.

## Formalization Notes

None in this module.
-/

public section

/-- Compatibility alias for `PaperLib.Sunflower.IsSunflower` in the `Set` namespace. -/
abbrev Set.IsSunflower {L : Type*} [SemilatticeInf L] (s : Set L) : Prop :=
  PaperLib.Sunflower.IsSunflower s

/-- Compatibility alias for `PaperLib.Sunflower.IsSunflowerWithCore` in the `Set` namespace. -/
abbrev Set.IsSunflowerWithCore {L : Type*} [SemilatticeInf L] (s : Set L) (c : L) : Prop :=
  PaperLib.Sunflower.IsSunflowerWithCore c s

namespace Papers.arxiv_2407_03121

open Finset Hypergraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Erdős–Rado Sunflower Lemma for Uniform Hypergraphs -/

section Sunflower

variable {t m : ℕ} {V : Type*} [DecidableEq V]

/-- **Erdős–Rado sunflower lemma for uniform hypergraphs**: every `t`-uniform hypergraph `H` on `V`
with `t! * (m - 1) ^ t < #H.edges` contains a sunflower `𝒮 ⊆ H.edges` of cardinality `m`. -/
theorem exists_sunflower_of_card_lt (H : UniformHypergraph t V)
    (hcard : t.factorial * (m - 1) ^ t < #H.edges) :
    ∃ 𝒮 ⊆ H.edges, #𝒮 = m ∧ (𝒮 : Set (Finset V)).IsSunflower := by
  rw [Nat.mul_comm] at hcard
  exact PaperLib.Finset.exists_sunflower_of_sized_of_card_lt H.sized_edges hcard

/-- Core-refined Erdős–Rado sunflower lemma for `0 < t` and `0 < m`: every `t`-uniform hypergraph
`H` with `t! * (m - 1) ^ t < #H.edges` contains a sunflower `𝒮 ⊆ H.edges` of cardinality `m` with
a core `C` satisfying `C ⊆ e` for all `e ∈ 𝒮` and `#C < t`. -/
theorem exists_isSunflowerWithCore_of_card_lt (ht : 0 < t) (hm : 0 < m)
    (H : UniformHypergraph t V) (hcard : t.factorial * (m - 1) ^ t < #H.edges) :
    ∃ (𝒮 : Finset (Finset V)) (C : Finset V),
      𝒮 ⊆ H.edges ∧ #𝒮 = m ∧ (𝒮 : Set (Finset V)).IsSunflowerWithCore C ∧
        (∀ e ∈ 𝒮, C ⊆ e) ∧ #C < t := by
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
  · obtain ⟨e, he⟩ := card_pos.mp (Nat.zero_lt_of_lt hcard)
    refine ⟨{e}, ∅, singleton_subset_iff.mpr he, card_singleton e, ?_,
      fun _ _ ↦ empty_subset _, by simpa using ht⟩
    rw [coe_singleton]
    exact PaperLib.Sunflower.isSunflowerWithCore_singleton ∅ e
  · obtain ⟨𝒮, h𝒮H, h𝒮card, hsun⟩ := exists_sunflower_of_card_lt H hcard
    rw [Set.IsSunflower, PaperLib.Sunflower.isSunflower_def] at hsun
    obtain ⟨C, hC⟩ := hsun
    have h1 : 1 < #𝒮 := by omega
    obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := one_lt_card_iff.mp h1
    have hnt : (𝒮 : Set (Finset V)).Nontrivial := ⟨e₁, he₁, e₂, he₂, hne⟩
    have hsub : ∀ e ∈ 𝒮, C ⊆ e := fun e he ↦
      PaperLib.Sunflower.IsSunflowerWithCore.core_le_of_nontrivial hC hnt he
    have hlt : #C < t := by
      have hCe₁ : C ⊆ e₁ := hsub e₁ he₁
      have hCe₂ : C ⊆ e₂ := hsub e₂ he₂
      have he₁card : #e₁ = t := H.edge_card e₁ (h𝒮H he₁)
      by_contra! hge
      have hEq₁ : C = e₁ := eq_of_subset_of_card_le hCe₁ (he₁card ▸ hge)
      have hEq₂ : C = e₂ := eq_of_subset_of_card_le hCe₂ (H.edge_card e₂ (h𝒮H he₂) ▸ hge)
      exact hne (hEq₁.symm.trans hEq₂)
    exact ⟨𝒮, C, h𝒮H, h𝒮card, hC, hsub, hlt⟩

end Sunflower

/-! ### 2. `2`-Connected Embedding Obstruction at High Berge Girth -/

section TwoConnectedObstruction

private def liftTraceWalk {V : Type*} {H₀ H₁ : Hypergraph V} (hV : V(H₁) ⊆ V(H₀))
    (orig : Set V → Set V)
    (horig_mem : ∀ {f : Set V}, f ∈ E(H₁) → orig f ∈ E(H₀))
    (horig_sub : ∀ {f : Set V}, f ∈ E(H₁) → f ⊆ orig f) :
    ∀ {u v : V}, H₁.Walk u v → H₀.Walk u v
  | _, _, .nil hu => .nil (hV hu)
  | _, _, .cons f hf ha hb hne p =>
    .cons (orig f) (horig_mem hf) (horig_sub hf ha) (horig_sub hf hb) hne
      (liftTraceWalk hV orig horig_mem horig_sub p)

private lemma length_liftTraceWalk {V : Type*} {H₀ H₁ : Hypergraph V} (hV : V(H₁) ⊆ V(H₀))
    (orig : Set V → Set V)
    (horig_mem : ∀ {f : Set V}, f ∈ E(H₁) → orig f ∈ E(H₀))
    (horig_sub : ∀ {f : Set V}, f ∈ E(H₁) → f ⊆ orig f)
    {u v : V} (w : H₁.Walk u v) :
    (liftTraceWalk hV orig horig_mem horig_sub w).length = w.length := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ _ _ ih => simp [liftTraceWalk, ih]

private lemma vertices_liftTraceWalk {V : Type*} {H₀ H₁ : Hypergraph V} (hV : V(H₁) ⊆ V(H₀))
    (orig : Set V → Set V)
    (horig_mem : ∀ {f : Set V}, f ∈ E(H₁) → orig f ∈ E(H₀))
    (horig_sub : ∀ {f : Set V}, f ∈ E(H₁) → f ⊆ orig f)
    {u v : V} (w : H₁.Walk u v) :
    (liftTraceWalk hV orig horig_mem horig_sub w).vertices = w.vertices := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ _ _ ih => simp [liftTraceWalk, ih]

private lemma edges_liftTraceWalk {V : Type*} {H₀ H₁ : Hypergraph V} (hV : V(H₁) ⊆ V(H₀))
    (orig : Set V → Set V)
    (horig_mem : ∀ {f : Set V}, f ∈ E(H₁) → orig f ∈ E(H₀))
    (horig_sub : ∀ {f : Set V}, f ∈ E(H₁) → f ⊆ orig f)
    {u v : V} (w : H₁.Walk u v) :
    (liftTraceWalk hV orig horig_mem horig_sub w).edges = w.edges.map orig := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ _ _ ih => simp [liftTraceWalk, ih]

private lemma isAcyclic_of_trace_girth {V : Type*} {k : ℕ} {H₀ H₁ : Hypergraph V}
    (hgirth : ((k + 1 : ℕ) : ℕ∞) ≤ H₀.egirth) (hV : V(H₁) ⊆ V(H₀))
    (hV_fin : V(H₁).Finite) (hV_ncard : V(H₁).ncard ≤ k)
    (orig : Set V → Set V)
    (horig_mem : ∀ {f : Set V}, f ∈ E(H₁) → orig f ∈ E(H₀))
    (horig_sub : ∀ {f : Set V}, f ∈ E(H₁) → f ⊆ orig f)
    (horig_inj : Set.InjOn orig E(H₁)) :
    H₁.IsAcyclic := by
  classical
  intro u w hw
  let w₀ : H₀.Walk u u := liftTraceWalk hV orig horig_mem horig_sub w
  have hw₀_cyc : w₀.IsCycle := by
    rw [Walk.isCycle_iff, length_liftTraceWalk, vertices_liftTraceWalk, edges_liftTraceWalk]
    refine ⟨hw.1, hw.2.1, hw.2.2.map_on ?_⟩
    intro f₁ hf₁ f₂ hf₂ hEq
    exact horig_inj (w.mem_edgeSet_of_mem_edges hf₁) (w.mem_edgeSet_of_mem_edges hf₂) hEq
  have hlen_le : w.length ≤ k := by
    have hsub : w.vertices.tail.toFinset ⊆ hV_fin.toFinset := fun x hx ↦
      hV_fin.mem_toFinset.mpr
        (w.mem_vertexSet_of_mem_vertices (List.mem_of_mem_tail (List.mem_toFinset.mp hx)))
    have htail_len : w.vertices.tail.length = w.length := by
      rw [List.length_tail, w.length_vertices, Nat.add_sub_cancel]
    calc w.length = w.vertices.tail.length := htail_len.symm
      _ = #w.vertices.tail.toFinset := (List.toFinset_card_of_nodup hw.2.1).symm
      _ ≤ #hV_fin.toFinset := card_le_card hsub
      _ = V(H₁).ncard := (Set.ncard_eq_toFinset_card V(H₁) hV_fin).symm
      _ ≤ k := hV_ncard
  have hk1 := le_egirth.mp hgirth u w₀ hw₀_cyc
  rw [length_liftTraceWalk] at hk1
  omega

private lemma exists_step_mem_notMem_of_walk {W V : Type*} {G : SimpleGraph W}
    (ψ : W → V) {f : Set V} {s t : W} (p : G.Walk s t) (hs : ψ s ∈ f) (ht : ψ t ∉ f) :
    ∃ y₁ y₂ : W, y₁ ∈ p.support ∧ G.Adj y₁ y₂ ∧ ψ y₁ ∈ f ∧ ψ y₂ ∉ f := by
  induction p with
  | nil => exact absurd hs ht
  | @cons a b c hadj q ih =>
    by_cases hbf : ψ b ∈ f
    · obtain ⟨y₁, y₂, hy₁, hadj', h₁, h₂⟩ := ih hbf ht
      exact ⟨y₁, y₂, List.mem_cons_of_mem _ hy₁, hadj', h₁, h₂⟩
    · exact ⟨a, b, List.mem_cons_self, hadj, hs, hbf⟩

/-- **`2`-connected embedding obstruction at high Berge girth**: if `H₀ : Hypergraph V` has
extended Berge girth at least `k + 1`, every edge of `F₀ : SimpleGraph V` is contained in some
hyperedge of `H₀`, and `G : SimpleGraph W` is a `2`-vertex-connected finite graph on at most `k`
vertices, then the vertex image `Set.range ψ` of any subgraph copy `ψ : SimpleGraph.Copy G F₀` lies
inside a single hyperedge `e ∈ E(H₀)`. -/
theorem exists_mem_edgeSet_range_subset_of_isVertexConnected_two {V W : Type*} [Fintype W]
    {k : ℕ} {H₀ : Hypergraph V} (hgirth : ((k + 1 : ℕ) : ℕ∞) ≤ H₀.egirth)
    {F₀ : SimpleGraph V} (hcov : ∀ ⦃u v : V⦄, F₀.Adj u v → ∃ e ∈ E(H₀), u ∈ e ∧ v ∈ e)
    {G : SimpleGraph W} (hG : G.IsVertexConnected 2) (hW : Fintype.card W ≤ k)
    (ψ : SimpleGraph.Copy G F₀) :
    ∃ e ∈ E(H₀), Set.range ψ ⊆ e := by
  classical
  obtain ⟨hcard3, hconn, hcut⟩ := SimpleGraph.isVertexConnected_two_iff.mp hG
  have hW3 : 3 ≤ Fintype.card W := by
    rw [ENat.card_eq_coe_fintype_card] at hcard3
    exact_mod_cast hcard3
  have hψ_inj : Function.Injective (ψ : W → V) := fun _ _ h ↦ ψ.injective h
  set U : Set V := Set.range ψ
  have hU_fin : U.Finite := Set.finite_range ψ
  have hU_ncard : U.ncard = Fintype.card W := by
    rw [Set.ncard_range_of_injective hψ_inj, Nat.card_eq_fintype_card]
  have hU_sub_V₀ : U ⊆ V(H₀) := by
    rintro _ ⟨w, rfl⟩
    have hex_ne : ∃ w' : W, w' ≠ w := by
      by_contra! hall
      have hle1 : Fintype.card W ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    obtain ⟨w', hw'⟩ := hex_ne
    obtain ⟨p⟩ := hconn.preconnected w w'
    cases p with
    | nil => exact absurd rfl hw'
    | @cons _ w₁ _ hadj _ =>
      obtain ⟨e, he, hwe, -⟩ := hcov (ψ.toHom.map_adj hadj)
      exact H₀.mem_vertexSet_of_mem_edgeSet he hwe
  set E₁ : Set (Set V) := {f | ∃ e ∈ E(H₀), f = e ∩ U ∧ 2 ≤ f.ncard}
  let H₁ : Hypergraph V :=
    { vertexSet := U
      edgeSet := E₁
      subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, _, hf, _⟩ ↦ hf ▸ Set.inter_subset_right }
  let orig : Set V → Set V := fun f ↦ if hf : f ∈ E₁ then hf.choose else ∅
  have horig_spec : ∀ {f : Set V} (hf : f ∈ E₁),
      orig f ∈ E(H₀) ∧ f = orig f ∩ U ∧ 2 ≤ f.ncard := fun {f} hf ↦ by
    simpa [orig, hf] using hf.choose_spec
  have horig_inj : Set.InjOn orig E₁ := fun f₁ hf₁ f₂ hf₂ hEq ↦ by
    rw [(horig_spec hf₁).2.1, (horig_spec hf₂).2.1, hEq]
  have hH₁_acyc : H₁.IsAcyclic :=
    isAcyclic_of_trace_girth hgirth hU_sub_V₀ hU_fin (hU_ncard ▸ hW) orig
      (fun hf ↦ (horig_spec hf).1)
      (fun hf ↦ (horig_spec hf).2.1.trans_subset Set.inter_subset_left) horig_inj
  have hL_acyc : H₁.leviGraph.IsAcyclic := (isAcyclic_iff_leviGraph_isAcyclic H₁).mp hH₁_acyc
  have hE₁_ne : E₁.Nonempty := by
    obtain ⟨w₁, w₂, hw₁₂⟩ : ∃ w₁ w₂ : W, w₁ ≠ w₂ := by
      by_contra! hall
      have hle1 : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr hall
      omega
    obtain ⟨p⟩ := hconn.preconnected w₁ w₂
    cases p with
    | nil => exact absurd rfl hw₁₂
    | @cons _ w' _ hadj _ =>
      obtain ⟨e, he, h1, h2⟩ := hcov (ψ.toHom.map_adj hadj)
      have hpair_sub : ({ψ w₁, ψ w'} : Set V) ⊆ e ∩ U := by
        rintro x (rfl | rfl)
        · exact ⟨h1, w₁, rfl⟩
        · exact ⟨h2, w', rfl⟩
      have h2le : 2 ≤ (e ∩ U).ncard := by
        calc 2 = ({ψ w₁, ψ w'} : Set V).ncard := (Set.ncard_pair (hψ_inj.ne hadj.ne)).symm
          _ ≤ (e ∩ U).ncard :=
              Set.ncard_le_ncard hpair_sub (hU_fin.subset Set.inter_subset_right)
      exact ⟨e ∩ U, e, he, rfl, h2le⟩
  by_contra! hno
  let S' : Set (V(H₁) ⊕ E(H₁)) :=
    {z | match z with
      | Sum.inl u => ∃ f₁ f₂ : E(H₁), f₁ ≠ f₂ ∧ u.1 ∈ f₁.1 ∧ u.1 ∈ f₂.1
      | Sum.inr _ => True}
  have hV₁_fin : Fintype V(H₁) := hU_fin.fintype
  have hE₁_fin : Fintype E(H₁) := (H₁.finite_edgeSet_of_finite_vertexSet hU_fin).fintype
  have hS'_fin : Fintype S' := Set.Finite.fintype (Set.toFinite S')
  obtain ⟨f₀, hf₀⟩ := hE₁_ne
  have hS'_ne : Nonempty S' := ⟨⟨Sum.inr ⟨f₀, hf₀⟩, trivial⟩⟩
  let L' := H₁.leviGraph.induce S'
  have hL'_acyc : L'.IsAcyclic :=
    hL_acyc.embedding (SimpleGraph.Embedding.induce S')
  obtain ⟨z, hzdeg⟩ := hL'_acyc.exists_degree_le_one
  rcases z with ⟨z₀, hzS'⟩
  rcases z₀ with u | f
  · obtain ⟨f₁, f₂, hf₁₂, hu₁, hu₂⟩ := hzS'
    have huS' : Sum.inl u ∈ S' := ⟨f₁, f₂, hf₁₂, hu₁, hu₂⟩
    let z₁ : S' := ⟨Sum.inr f₁, trivial⟩
    let z₂ : S' := ⟨Sum.inr f₂, trivial⟩
    have hadj₁ : L'.Adj ⟨Sum.inl u, huS'⟩ z₁ :=
      SimpleGraph.induce_adj.mpr ((leviGraph_adj_inl_inr (H := H₁)).mpr hu₁)
    have hadj₂ : L'.Adj ⟨Sum.inl u, huS'⟩ z₂ :=
      SimpleGraph.induce_adj.mpr ((leviGraph_adj_inl_inr (H := H₁)).mpr hu₂)
    have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hf₁₂ (Sum.inr.inj (Subtype.mk.inj h))
    have hpair : ({z₁, z₂} : Finset S') ⊆ L'.neighborFinset ⟨Sum.inl u, huS'⟩ := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      exact (L'.mem_neighborFinset _ _).mpr (hy.elim (· ▸ hadj₁) (· ▸ hadj₂))
    have h2le : 2 ≤ L'.degree ⟨Sum.inl u, huS'⟩ := by
      rw [← L'.card_neighborFinset_eq_degree, ← card_pair hz₁₂]
      exact card_le_card hpair
    omega
  · have hf_fin : f.1.Finite := hU_fin.subset (H₁.subset_vertexSet_of_mem_edgeSet f.2)
    have hf_card2 : 2 ≤ f.1.ncard := (horig_spec f.2).2.2
    have hex_x : ∃ x ∈ f.1, ∀ y ∈ f.1, y ≠ x →
        ∀ f' : E(H₁), y ∈ f'.1 → f' = f := by
      by_cases hex_nb : ∃ y : S', L'.Adj ⟨Sum.inr f, trivial⟩ y
      · obtain ⟨y₀, hy₀⟩ := hex_nb
        rcases y₀ with ⟨y₀', hu₀S'⟩
        rcases y₀' with u₀ | e₀
        · have hu₀f : u₀.1 ∈ f.1 := (leviGraph_adj_inr_inl (H := H₁)).mp hy₀
          refine ⟨u₀.1, hu₀f, fun y hyf hyne f' hyf' ↦ ?_⟩
          by_contra hff'
          let u_y : V(H₁) := ⟨y, H₁.subset_vertexSet_of_mem_edgeSet f.2 hyf⟩
          have huyS' : Sum.inl u_y ∈ S' := ⟨f, f', Ne.symm hff', hyf, hyf'⟩
          let z_y : S' := ⟨Sum.inl u_y, huyS'⟩
          have hadj_y : L'.Adj ⟨Sum.inr f, trivial⟩ z_y :=
            SimpleGraph.induce_adj.mpr ((leviGraph_adj_inr_inl (H := H₁)).mpr hyf)
          have hne_zy : z_y ≠ ⟨Sum.inl u₀, hu₀S'⟩ :=
            fun h ↦ hyne (congrArg Subtype.val (Sum.inl.inj (Subtype.mk.inj h)))
          have hpair : ({z_y, ⟨Sum.inl u₀, hu₀S'⟩} : Finset S') ⊆
              L'.neighborFinset ⟨Sum.inr f, trivial⟩ := by
            intro q hq
            simp only [mem_insert, mem_singleton] at hq
            exact (L'.mem_neighborFinset _ _).mpr (hq.elim (· ▸ hadj_y) (· ▸ hy₀))
          have h2le : 2 ≤ L'.degree ⟨Sum.inr f, trivial⟩ := by
            rw [← L'.card_neighborFinset_eq_degree, ← card_pair hne_zy]
            exact card_le_card hpair
          omega
        · exact False.elim hy₀
      · push Not at hex_nb
        obtain ⟨x, hxf⟩ := (Set.ncard_pos hf_fin).mp (by omega)
        refine ⟨x, hxf, fun y hyf _ f' hyf' ↦ ?_⟩
        by_contra hff'
        let u_y : V(H₁) := ⟨y, H₁.subset_vertexSet_of_mem_edgeSet f.2 hyf⟩
        have huyS' : Sum.inl u_y ∈ S' := ⟨f, f', Ne.symm hff', hyf, hyf'⟩
        exact hex_nb ⟨Sum.inl u_y, huyS'⟩
          (SimpleGraph.induce_adj.mpr ((leviGraph_adj_inr_inl (H := H₁)).mpr hyf))
    obtain ⟨x, hxf, hx_uniq⟩ := hex_x
    have hsdiff_pos : 0 < (f.1 \ {x}).ncard := by
      have h1 := Set.ncard_sdiff_singleton_add_one hxf hf_fin
      omega
    obtain ⟨a, haf, hax⟩ := (Set.ncard_pos hf_fin.sdiff).mp hsdiff_pos
    have hnot_sub : ¬ U ⊆ f.1 := by
      intro hUf
      exact hno (orig f.1) (horig_spec f.2).1
        (hUf.trans ((horig_spec f.2).2.1.trans_subset Set.inter_subset_left))
    obtain ⟨b, hbU, hbf⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨wx, rfl⟩ := H₁.subset_vertexSet_of_mem_edgeSet f.2 hxf
    obtain ⟨wa, rfl⟩ := H₁.subset_vertexSet_of_mem_edgeSet f.2 haf
    obtain ⟨wb, rfl⟩ := hbU
    have hwa_wx : wa ≠ wx := fun h ↦ hax (congrArg ψ h)
    have hwb_wx : wb ≠ wx := fun h ↦ hbf (h ▸ hxf)
    obtain ⟨p, hp⟩ :=
      (hconn.preconnected wa wb).exists_walk_notMem_support_of_not_isCutVertex
        (hcut wx) hwa_wx hwb_wx
    obtain ⟨y₁, y₂, hy₁p, hadj_y, hy₁f, hy₂f⟩ :=
      exists_step_mem_notMem_of_walk ψ p haf hbf
    have hy₁_ne_wx : ψ y₁ ≠ ψ wx :=
      hψ_inj.ne (fun h ↦ hp (h ▸ hy₁p))
    obtain ⟨e', he', hy₁e', hy₂e'⟩ := hcov (ψ.toHom.map_adj hadj_y)
    have hpair_e' : ({ψ y₁, ψ y₂} : Set V) ⊆ e' ∩ U := by
      rintro q (rfl | rfl)
      · exact ⟨hy₁e', y₁, rfl⟩
      · exact ⟨hy₂e', y₂, rfl⟩
    have hf'_mem : e' ∩ U ∈ E₁ := ⟨e', he', rfl,
      (Set.ncard_pair (hψ_inj.ne hadj_y.ne)).symm.trans_le
        (Set.ncard_le_ncard hpair_e' (hU_fin.subset Set.inter_subset_right))⟩
    have hEq_f : (⟨e' ∩ U, hf'_mem⟩ : E(H₁)) = f :=
      hx_uniq (ψ y₁) hy₁f hy₁_ne_wx ⟨e' ∩ U, hf'_mem⟩ ⟨hy₁e', y₁, rfl⟩
    exact hy₂f (congrArg Subtype.val hEq_f ▸ ⟨hy₂e', y₂, rfl⟩)

/-- **`2`-connected embedding obstruction for `UniformHypergraph`**: if `H : UniformHypergraph r V`
has `((k + 1 : ℕ) : ℕ∞) ≤ H.toHypergraph.egirth`, every edge of `F₀ : SimpleGraph V` is contained
in some hyperedge `e ∈ H.edges`, and `G : SimpleGraph W` is `2`-vertex-connected on at most `k`
vertices, then the vertex image `univ.image ψ` of any `ψ : SimpleGraph.Copy G F₀` lies inside a
single hyperedge `e ∈ H.edges`. -/
theorem exists_mem_edges_image_univ_subset_of_isVertexConnected_two {r k : ℕ} {V W : Type*}
    [DecidableEq V] [Fintype W] (H : UniformHypergraph r V)
    (hgirth : ((k + 1 : ℕ) : ℕ∞) ≤ H.toHypergraph.egirth)
    {F₀ : SimpleGraph V} (hcov : ∀ ⦃u v : V⦄, F₀.Adj u v → ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e)
    {G : SimpleGraph W} (hG : G.IsVertexConnected 2) (hW : Fintype.card W ≤ k)
    (ψ : SimpleGraph.Copy G F₀) :
    ∃ e ∈ H.edges, univ.image ψ ⊆ e := by
  have hcov' : ∀ ⦃u v : V⦄, F₀.Adj u v → ∃ e ∈ H.toHypergraph.edgeSet, u ∈ e ∧ v ∈ e := by
    intro u v hadj
    obtain ⟨e, he, hu, hv⟩ := hcov hadj
    exact ⟨(e : Set V), coe_mem_toHypergraph_edgeSet.mpr he, hu, hv⟩
  obtain ⟨e₀, he₀, hsub⟩ :=
    exists_mem_edgeSet_range_subset_of_isVertexConnected_two hgirth hcov' hG hW ψ
  rw [toHypergraph_edgeSet] at he₀
  obtain ⟨e, heH, rfl⟩ := he₀
  refine ⟨e, heH, fun x hx ↦ ?_⟩
  obtain ⟨w, -, rfl⟩ := mem_image.mp hx
  exact hsub ⟨w, rfl⟩

/-- If `H : UniformHypergraph r V` has extended Berge girth at least `r + 2` and every edge of
`F₀ : SimpleGraph V` lies inside some hyperedge of `H`, then `F₀` is `G`-free for every
`2`-vertex-connected graph `G` on `r + 1` vertices. -/
theorem free_of_isVertexConnected_two_of_card_eq_add_one {r : ℕ} {V W : Type*} [Fintype W]
    (H : UniformHypergraph r V) (hgirth : ((r + 2 : ℕ) : ℕ∞) ≤ H.toHypergraph.egirth)
    {F₀ : SimpleGraph V} (hcov : ∀ ⦃u v : V⦄, F₀.Adj u v → ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e)
    {G : SimpleGraph W} (hG : G.IsVertexConnected 2) (hW : Fintype.card W = r + 1) :
    G.Free F₀ := by
  classical
  rintro ⟨ψ⟩
  obtain ⟨e, heH, hsub⟩ :=
    exists_mem_edges_image_univ_subset_of_isVertexConnected_two (k := r + 1)
      H hgirth hcov hG hW.le ψ
  have hψ_inj : Function.Injective (ψ : W → V) := fun _ _ h ↦ ψ.injective h
  have hcard_img : #(univ.image ψ) = r + 1 := by
    rw [card_image_of_injective _ hψ_inj, card_univ, hW]
  have hle : #(univ.image ψ) ≤ #e := card_le_card hsub
  rw [hcard_img, H.edge_card e heH] at hle
  omega

end TwoConnectedObstruction

/-! ### 3. Loose Cycles in Uniform Hypergraphs -/

section LooseCycles

/-- Existence of a hypergraph `ℓ`-cycle in the sense of Mubayi–Verstraëte: for `ℓ = 2`, two
distinct hyperedges sharing at least two vertices; for `ℓ ≥ 3`, `ℓ` distinct vertices
`v₀, …, v_{ℓ-1}` and `ℓ` distinct hyperedges `e₀, …, e_{ℓ-1}` with `e_i ∩ e_{i+1} = {v_{i+1}}`
(indices modulo `ℓ`) and `e_i ∩ e_j = ∅` for non-consecutive indices. -/
def HasLooseCycle {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) (ℓ : ℕ) : Prop :=
  if ℓ = 2 then
    ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, e₁ ≠ e₂ ∧ 2 ≤ #(e₁ ∩ e₂)
  else
    ∃ (hℓ3 : 3 ≤ ℓ) (v : Fin ℓ ↪ V) (e : Fin ℓ ↪ Finset V),
      (∀ i, e i ∈ H.edges) ∧
      (∀ i : Fin ℓ, e i ∩ e ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ =
        {v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩}) ∧
      (∀ i j : Fin ℓ, i ≠ j → (i.1 + 1) % ℓ ≠ j.1 → (j.1 + 1) % ℓ ≠ i.1 →
        Disjoint (e i) (e j))

/-- Definitional unfolding of `HasLooseCycle`. -/
lemma hasLooseCycle_def {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) (ℓ : ℕ) :
    HasLooseCycle H ℓ =
      if ℓ = 2 then
        ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, e₁ ≠ e₂ ∧ 2 ≤ #(e₁ ∩ e₂)
      else
        ∃ (hℓ3 : 3 ≤ ℓ) (v : Fin ℓ ↪ V) (e : Fin ℓ ↪ Finset V),
          (∀ i, e i ∈ H.edges) ∧
          (∀ i : Fin ℓ, e i ∩ e ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ =
            {v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩}) ∧
          (∀ i j : Fin ℓ, i ≠ j → (i.1 + 1) % ℓ ≠ j.1 → (j.1 + 1) % ℓ ≠ i.1 →
            Disjoint (e i) (e j)) := by rfl

private def walkCastEnd {V : Type*} {G : Hypergraph V} {a b₁ b₂ : V} (hb : b₁ = b₂)
    (w : G.Walk a b₁) : G.Walk a b₂ :=
  hb ▸ w

private lemma walkCastEnd_props {V : Type*} {G : Hypergraph V} {a b₁ b₂ : V} (hb : b₁ = b₂)
    (w : G.Walk a b₁) :
    (walkCastEnd hb w).length = w.length ∧
      (walkCastEnd hb w).vertices = w.vertices ∧
      (walkCastEnd hb w).edges = w.edges := by
  subst hb
  exact ⟨rfl, rfl, rfl⟩

private def cyclicWalkPrefix {r : ℕ} {V : Type*} (H : UniformHypergraph r V)
    (vp : ℕ → V) (ep : ℕ → Set V)
    (hep : ∀ m, ep m ∈ H.toHypergraph.edgeSet)
    (hcurr : ∀ m, vp m ∈ ep m) (hnext : ∀ m, vp (m + 1) ∈ ep m)
    (hne : ∀ m, vp m ≠ vp (m + 1)) :
    ∀ k : ℕ, H.toHypergraph.Walk (vp 0) (vp k)
  | 0 => .nil (H.toHypergraph_vertexSet ▸ Set.mem_univ (vp 0))
  | k + 1 =>
    (cyclicWalkPrefix H vp ep hep hcurr hnext hne k).append
      (.single (ep k) (hep k) (hcurr k) (hnext k) (hne k))

private lemma cyclicWalkPrefix_props {r : ℕ} {V : Type*} (H : UniformHypergraph r V)
    (vp : ℕ → V) (ep : ℕ → Set V)
    (hep : ∀ m, ep m ∈ H.toHypergraph.edgeSet)
    (hcurr : ∀ m, vp m ∈ ep m) (hnext : ∀ m, vp (m + 1) ∈ ep m)
    (hne : ∀ m, vp m ≠ vp (m + 1)) (k : ℕ) :
    (cyclicWalkPrefix H vp ep hep hcurr hnext hne k).length = k ∧
      (cyclicWalkPrefix H vp ep hep hcurr hnext hne k).vertices.tail =
        (List.range k).map (fun m ↦ vp (m + 1)) ∧
      (cyclicWalkPrefix H vp ep hep hcurr hnext hne k).edges =
        (List.range k).map ep := by
  induction k with
  | zero => simp [cyclicWalkPrefix]
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    simp only [cyclicWalkPrefix, Hypergraph.Walk.length_append, Hypergraph.Walk.length_single,
      Hypergraph.Walk.vertices_tail_append, Hypergraph.Walk.vertices_single, List.tail_cons,
      Hypergraph.Walk.edges_append, Hypergraph.Walk.edges_single, List.range_succ, List.map_append,
      List.map_singleton, ih1, ih2, ih3]
    exact ⟨trivial, trivial, trivial⟩

/-- Every uniform hypergraph `H` whose extended Berge girth is at least `g` contains no `2`-cycles
and no loose `ℓ`-cycles for any `2 ≤ ℓ < g`. -/
theorem not_hasLooseCycle_of_le_egirth {r g ℓ : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (hg : ((g : ℕ) : ℕ∞) ≤ H.toHypergraph.egirth)
    (hℓ2 : 2 ≤ ℓ) (hℓg : ℓ < g) :
    ¬ HasLooseCycle H ℓ := by
  rw [hasLooseCycle_def]
  split_ifs with h2
  · subst h2
    rintro ⟨e₁, he₁, e₂, he₂, hne, hcard2⟩
    have h3 : (3 : ℕ∞) ≤ H.toHypergraph.egirth :=
      (by exact_mod_cast (by omega : 3 ≤ g) : (3 : ℕ∞) ≤ ((g : ℕ) : ℕ∞)).trans hg
    have hlin : H.toHypergraph.IsLinear := Hypergraph.three_le_egirth_iff_isLinear.mp h3
    obtain ⟨u, v, hu, hv, huv⟩ := one_lt_card_iff.mp (by omega : 1 < #(e₁ ∩ e₂))
    exact huv (hlin.inter_subsingleton
      (coe_mem_toHypergraph_edgeSet.mpr he₁)
      (coe_mem_toHypergraph_edgeSet.mpr he₂)
      (Finset.coe_injective.ne hne)
      ⟨(mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
      ⟨(mem_inter.mp hv).1, (mem_inter.mp hv).2⟩)
  · rintro ⟨hℓ3, v, e, heH, hinter, -⟩
    have hℓ_pos : 0 < ℓ := by omega
    let vp : ℕ → V := fun m ↦ v ⟨m % ℓ, Nat.mod_lt _ hℓ_pos⟩
    let ep : ℕ → Set V := fun m ↦ (e ⟨m % ℓ, Nat.mod_lt _ hℓ_pos⟩ : Set V)
    have hep : ∀ m, ep m ∈ H.toHypergraph.edgeSet := fun m ↦
      coe_mem_toHypergraph_edgeSet.mpr (heH _)
    have hnext : ∀ m, vp (m + 1) ∈ ep m := fun m ↦ by
      let im : Fin ℓ := ⟨m % ℓ, Nat.mod_lt _ hℓ_pos⟩
      have hmod : (im.1 + 1) % ℓ = (m + 1) % ℓ := by simp [im, Nat.add_mod]
      have hfin : (⟨(im.1 + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩ : Fin ℓ) =
          ⟨(m + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩ := Fin.ext hmod
      have hmem : vp (m + 1) ∈ e im ∩ e ⟨(im.1 + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩ := by
        rw [hinter im, hfin]
        exact mem_singleton_self _
      exact (mem_inter.mp hmem).1
    have hcurr : ∀ m, vp m ∈ ep m := fun m ↦ by
      let im : Fin ℓ := ⟨m % ℓ, Nat.mod_lt _ hℓ_pos⟩
      let iprev : Fin ℓ := ⟨(im.1 + ℓ - 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩
      have hiprev_succ : (iprev.1 + 1) % ℓ = im.1 := by
        dsimp only [iprev]
        rcases Nat.eq_zero_or_pos im.1 with hi0 | hipos
        · have hlt_sub : 0 + ℓ - 1 < ℓ := by omega
          have h1 : (0 + ℓ - 1) % ℓ = ℓ - 1 := (Nat.mod_eq_of_lt hlt_sub).trans (by omega)
          rw [hi0, h1, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
        · have hlt_sub : im.1 - 1 < ℓ := by omega
          have h1 : (im.1 + ℓ - 1) % ℓ = im.1 - 1 := by
            rw [show im.1 + ℓ - 1 = (im.1 - 1) + ℓ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hlt_sub]
          rw [h1, show im.1 - 1 + 1 = im.1 by omega, Nat.mod_eq_of_lt im.2]
      have hfin : (⟨(iprev.1 + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩ : Fin ℓ) = im :=
        Fin.ext hiprev_succ
      have hmem : v im ∈ e iprev ∩ e im := by
        rw [← hfin, hinter iprev]
        exact mem_singleton_self _
      exact (mem_inter.mp hmem).2
    have hne : ∀ m, vp m ≠ vp (m + 1) := fun m hEq ↦ by
      have hval : m % ℓ = (m + 1) % ℓ := congrArg Fin.val (v.injective hEq)
      have hmod1 : (m + 1) % ℓ = (m % ℓ + 1) % ℓ := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      rw [hmod1] at hval
      have hlt : m % ℓ < ℓ := Nat.mod_lt m hℓ_pos
      by_cases htop : m % ℓ + 1 = ℓ
      · rw [htop, Nat.mod_self] at hval; omega
      · have hlt2 : m % ℓ + 1 < ℓ := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hval; omega
    have hvp_end : vp ℓ = vp 0 := by
      dsimp only [vp]
      congr 1
      exact Fin.ext (by simp)
    let w0 := cyclicWalkPrefix H vp ep hep hcurr hnext hne ℓ
    obtain ⟨hlen, hv_tail, he_list⟩ := cyclicWalkPrefix_props H vp ep hep hcurr hnext hne ℓ
    let w := walkCastEnd hvp_end w0
    obtain ⟨hw_len0, hw_vert0, hw_edge0⟩ := walkCastEnd_props hvp_end w0
    have hw_cyc : w.IsCycle := by
      rw [Hypergraph.Walk.isCycle_iff, hw_len0, hlen,
        congrArg List.tail hw_vert0, hv_tail, hw_edge0, he_list]
      refine ⟨hℓ2, ?_, ?_⟩
      · refine List.nodup_range.map_on fun m₁ hm₁ m₂ hm₂ hEq ↦ ?_
        rw [List.mem_range] at hm₁ hm₂
        have hfin : (m₁ + 1) % ℓ = (m₂ + 1) % ℓ := congrArg Fin.val (v.injective hEq)
        by_cases h1 : m₁ + 1 = ℓ <;> by_cases h2 : m₂ + 1 = ℓ
        · omega
        · have hlt2 : m₂ + 1 < ℓ := by omega
          rw [h1, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hfin; omega
        · have hlt1 : m₁ + 1 < ℓ := by omega
          rw [h2, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hfin; omega
        · have hlt1 : m₁ + 1 < ℓ := by omega
          have hlt2 : m₂ + 1 < ℓ := by omega
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hfin; omega
      · refine List.nodup_range.map_on fun m₁ hm₁ m₂ hm₂ hEq ↦ ?_
        rw [List.mem_range] at hm₁ hm₂
        have hfin : m₁ % ℓ = m₂ % ℓ := congrArg Fin.val (e.injective (Finset.coe_injective hEq))
        rwa [Nat.mod_eq_of_lt hm₁, Nat.mod_eq_of_lt hm₂] at hfin
    have hge := Hypergraph.le_egirth.mp hg (vp 0) w hw_cyc
    rw [hw_len0, hlen] at hge
    omega

end LooseCycles

end Papers.arxiv_2407_03121
