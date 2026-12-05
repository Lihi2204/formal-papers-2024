module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Guragain, Ravi Srivastava, "$k$-edge
   geodetic graphs", arXiv:2408.05519, https://arxiv.org/abs/2408.05519. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2408_05519.Defs

/-!
# Edge Geodeticity and Generator Bounds for Corona Products (`arXiv:2408.05519`)

Formalization of the characterization of $[2]$-edge geodeticity and geodesic generator bounds
for the Frucht--Harary corona product `G.corona H` from
`main.tex` (lines 183–211).

## Main declarations

* `isExactEdgeGeodetic_two_corona_iff` and `isExactEdgeGeodetic_two_corona_iff_card`:
  when `V` is nonempty, `G` has no isolated vertices, and `2 ≤ |E(H)|`, `G.corona H` is
  $[2]$-edge geodetic if and only if `H` is $2$-edge geodetic.
* `geodesicGenNum_two_corona_lower_bound`, `maxGeodesicGenNum_corona_lower_bound`, and
  `maxGeodesicGenNum_corona_lower_bound_weak`:
  $|\mathrm{gen}_2(H)| \cdot |V(G)| + \lceil (|E(G)| + |V(G)||V(H)|) / 2 \rceil \le
    |\mathrm{gen}(G \circ H)|$, which unconditionally implies both lower bounds of the corona
  generator corollary.
* `geodesicGenNum_two_corona_upper_bound` and `maxGeodesicGenNum_corona_upper_bound`:
  the valid general upper bound
  $|\mathrm{gen}(G \circ H)| \le |\mathrm{gen}_2(H)| \cdot |V(G)| + |E(G)| + |V(G)| \cdot |V(H)|$.

## Source correspondence

* `main.tex` (`arXiv:2408.05519`):
  * Lines 191–201 (Theorem on $G \circ H$): `isExactEdgeGeodetic_two_corona_iff`,
    `isExactEdgeGeodetic_two_corona_iff_card`.
  * Lines 202–211 (Corollary on $|gen(G \circ H)|$ bounds): generalized unconditional lower bounds
    in `geodesicGenNum_two_corona_lower_bound`, `maxGeodesicGenNum_corona_lower_bound`, and
    `maxGeodesicGenNum_corona_lower_bound_weak`; valid general upper bound in
    `maxGeodesicGenNum_corona_upper_bound`.

## Formalization Notes

* On lines 202–211, the claimed upper bounds in parts `(i)` and `(ii)` of the corona corollary
  fail on genuine graphs; this module proves the valid lower bounds and valid general upper bound.
-/

public section

namespace Papers.arxiv_2408_05519

open SimpleGraph

/-! ### 1. Structural Lemmas on Walks and Distances in `G.corona H` -/

section CoronaWalks

variable {V W : Type*}

private lemma isKGeodesic_two_of_ne_of_not_adj {U : Type*} {Γ : SimpleGraph U}
    {a b c : U} (h₁ : Γ.Adj a b) (h₂ : Γ.Adj b c) (hne : a ≠ c) (hnot : ¬ Γ.Adj a c) :
    IsKGeodesic (Walk.cons h₁ (Walk.cons h₂ Walk.nil)) 2 := by
  rw [isKGeodesic_iff]
  refine ⟨?_, rfl⟩
  rw [Walk.isGeodesic_iff]
  have hle : Γ.dist a c ≤ 2 := dist_le (Walk.cons h₁ (Walk.cons h₂ Walk.nil))
  have hpos : 0 < Γ.dist a c :=
    Reachable.pos_dist_of_ne ⟨Walk.cons h₁ (Walk.cons h₂ Walk.nil)⟩ hne
  have hne1 : Γ.dist a c ≠ 1 := fun h1 ↦ hnot (dist_eq_one_iff_adj.mp h1)
  have hlen : (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).length = 2 := rfl
  omega

private lemma corona_adj_fiber_cases {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {w : W} {b : V ⊕ (V × W)} (hab : (G.corona H).Adj (Sum.inr (u, w)) b) :
    b = Sum.inl u ∨ ∃ w' : W, b = Sum.inr (u, w') ∧ H.Adj w w' := by
  cases b with
  | inl v =>
    rw [corona_adj_inr_inl] at hab
    exact Or.inl (congrArg Sum.inl hab.symm)
  | inr q =>
    rw [corona_adj_inr_inr] at hab
    exact Or.inr ⟨q.2, congrArg Sum.inr (Prod.ext hab.1.symm rfl), hab.2⟩

private lemma corona_dist_fiber_le_two (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w₁ w₂ : W) :
    (G.corona H).dist (Sum.inr (u, w₁)) (Sum.inr (u, w₂)) ≤ 2 := by
  have h₁ : (G.corona H).Adj (Sum.inr (u, w₁)) (Sum.inl u) := corona_adj_inr_inl.mpr rfl
  have h₂ : (G.corona H).Adj (Sum.inl u) (Sum.inr (u, w₂)) := corona_adj_inl_inr.mpr rfl
  exact (dist_le (Walk.cons h₁ (Walk.cons h₂ Walk.nil))).trans (by simp)

private lemma corona_dist_fiber_inl_le_one (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) :
    (G.corona H).dist (Sum.inr (u, w)) (Sum.inl u) ≤ 1 := by
  have h₁ : (G.corona H).Adj (Sum.inr (u, w)) (Sum.inl u) := corona_adj_inr_inl.mpr rfl
  exact (dist_le (Walk.cons h₁ Walk.nil)).trans (by simp)

private lemma corona_dist_inl_fiber_le_one (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) :
    (G.corona H).dist (Sum.inl u) (Sum.inr (u, w)) ≤ 1 := by
  rw [dist_comm]
  exact corona_dist_fiber_inl_le_one G H u w

private lemma exists_fiberWalk_of_isKGeodesic_two {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {x y : V ⊕ (V × W)} (P : (G.corona H).Walk x y)
    (hP : IsKGeodesic P 2) {v₁ v₂ : W}
    (hed : s(Sum.inr (u, v₁), Sum.inr (u, v₂)) ∈ P.edges) :
    ∃ (a b : W) (q : H.Walk a b),
      IsKGeodesic q 2 ∧ (q.map (Embedding.coronaFiber G H u).toHom).toSubgraph = P.toSubgraph := by
  cases P with
  | nil => simp at hed
  | @cons _ x₁ _ h₀₁ P₁ =>
    cases P₁ with
    | nil =>
      have hlen := hP.length_eq
      simp at hlen
    | @cons _ _ _ h₁₂ P₂ =>
      have hnil : P₂.Nil := by simpa using hP.length_eq
      cases hnil
      have hdist : (G.corona H).dist x y = 2 := hP.dist_eq
      simp only [Walk.edges_cons, List.mem_cons] at hed
      have hverts : ∃ w₀ w₁ w₂ : W,
          x = Sum.inr (u, w₀) ∧ x₁ = Sum.inr (u, w₁) ∧ y = Sum.inr (u, w₂) := by
        rcases hed with heq | heq | hmem
        · have hx01 : ∃ w₀ w₁ : W, x = Sum.inr (u, w₀) ∧ x₁ = Sum.inr (u, w₁) := by
            rcases Sym2.eq_iff.mp heq with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact ⟨v₁, v₂, h0.symm, h1.symm⟩
            · exact ⟨v₂, v₁, h1.symm, h0.symm⟩
          obtain ⟨w₀, w₁, rfl, rfl⟩ := hx01
          rcases corona_adj_fiber_cases h₁₂ with rfl | ⟨w₂, rfl, _⟩
          · have h1 := corona_dist_fiber_inl_le_one G H u w₀
            omega
          · exact ⟨w₀, w₁, w₂, rfl, rfl, rfl⟩
        · have hx12 : ∃ w₁ w₂ : W, x₁ = Sum.inr (u, w₁) ∧ y = Sum.inr (u, w₂) := by
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨v₁, v₂, h1.symm, h2.symm⟩
            · exact ⟨v₂, v₁, h2.symm, h1.symm⟩
          obtain ⟨w₁, w₂, rfl, rfl⟩ := hx12
          rcases corona_adj_fiber_cases h₀₁.symm with rfl | ⟨w₀, rfl, _⟩
          · have h1 := corona_dist_inl_fiber_le_one G H u w₂
            omega
          · exact ⟨w₀, w₁, w₂, rfl, rfl, rfl⟩
        · simp at hmem
      obtain ⟨w₀, w₁, w₂, rfl, rfl, rfl⟩ := hverts
      have hw₀₁ : H.Adj w₀ w₁ := (corona_adj_inr_inr.mp h₀₁).2
      have hw₁₂ : H.Adj w₁ w₂ := (corona_adj_inr_inr.mp h₁₂).2
      have hne : w₀ ≠ w₂ := by
        intro heq
        subst heq
        simp at hdist
      have hnot : ¬ H.Adj w₀ w₂ := by
        intro hadj
        have hcadj : (G.corona H).Adj (Sum.inr (u, w₀)) (Sum.inr (u, w₂)) :=
          corona_adj_inr_inr.mpr ⟨rfl, hadj⟩
        have h1 : (G.corona H).dist (Sum.inr (u, w₀)) (Sum.inr (u, w₂)) = 1 :=
          dist_eq_one_iff_adj.mpr hcadj
        omega
      let q : H.Walk w₀ w₂ := Walk.cons hw₀₁ (Walk.cons hw₁₂ Walk.nil)
      refine ⟨w₀, w₂, q, isKGeodesic_two_of_ne_of_not_adj hw₀₁ hw₁₂ hne hnot, ?_⟩
      rfl

private lemma not_isKGeodesic_three_of_fst_snd_fiber {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {w₀ w₁ : W} {x₂ x₃ : V ⊕ (V × W)}
    (h₀₁ : (G.corona H).Adj (Sum.inr (u, w₀)) (Sum.inr (u, w₁)))
    (h₁₂ : (G.corona H).Adj (Sum.inr (u, w₁)) x₂)
    (h₂₃ : (G.corona H).Adj x₂ x₃)
    (hgeo : IsKGeodesic (Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃ Walk.nil))) 3) :
    False := by
  have hdist : (G.corona H).dist (Sum.inr (u, w₀)) x₃ = 3 := hgeo.dist_eq
  rcases corona_adj_fiber_cases h₁₂ with rfl | ⟨w₂, rfl, _⟩
  · have h2 : (G.corona H).dist (Sum.inr (u, w₀)) x₃ ≤ 2 :=
      (dist_le (Walk.cons (corona_adj_inr_inl.mpr rfl) (Walk.cons h₂₃ Walk.nil))).trans (by simp)
    omega
  · rcases corona_adj_fiber_cases h₂₃ with rfl | ⟨w₃, rfl, _⟩
    · have h1 := corona_dist_fiber_inl_le_one G H u w₀
      omega
    · have h2 := corona_dist_fiber_le_two G H u w₀ w₃
      omega

private lemma not_isKGeodesic_three_corona_fiberEdge {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {v₁ v₂ : W} {x y : V ⊕ (V × W)} (P : (G.corona H).Walk x y)
    (hP : IsKGeodesic P 3)
    (hed : s(Sum.inr (u, v₁), Sum.inr (u, v₂)) ∈ P.edges) : False := by
  cases P with
  | nil => simp at hed
  | @cons _ x₁ _ h₀₁ P₁ =>
    cases P₁ with
    | nil =>
      have hlen := hP.length_eq
      simp at hlen
    | @cons _ x₂ _ h₁₂ P₂ =>
      cases P₂ with
      | nil =>
        have hlen := hP.length_eq
        simp at hlen
      | @cons _ _ _ h₂₃ P₃ =>
        have hnil : P₃.Nil := by simpa using hP.length_eq
        cases hnil
        have hdist : (G.corona H).dist x y = 3 := hP.dist_eq
        simp only [Walk.edges_cons, List.mem_cons] at hed
        rcases hed with heq | heq | heq | hmem
        · have hx01 : ∃ w₀ w₁ : W, x = Sum.inr (u, w₀) ∧ x₁ = Sum.inr (u, w₁) := by
            rcases Sym2.eq_iff.mp heq with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact ⟨v₁, v₂, h0.symm, h1.symm⟩
            · exact ⟨v₂, v₁, h1.symm, h0.symm⟩
          obtain ⟨w₀, w₁, rfl, rfl⟩ := hx01
          exact not_isKGeodesic_three_of_fst_snd_fiber h₀₁ h₁₂ h₂₃ hP
        · have hx12 : ∃ w₁ w₂ : W, x₁ = Sum.inr (u, w₁) ∧ x₂ = Sum.inr (u, w₂) := by
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨v₁, v₂, h1.symm, h2.symm⟩
            · exact ⟨v₂, v₁, h2.symm, h1.symm⟩
          obtain ⟨w₁, w₂, rfl, rfl⟩ := hx12
          rcases corona_adj_fiber_cases h₀₁.symm with rfl | ⟨w₀, rfl, _⟩
          · rcases corona_adj_fiber_cases h₂₃ with rfl | ⟨w₃, rfl, _⟩
            · simp at hdist
            · have h1 := corona_dist_inl_fiber_le_one G H u w₃
              omega
          · rcases corona_adj_fiber_cases h₂₃ with rfl | ⟨w₃, rfl, _⟩
            · have h1 := corona_dist_fiber_inl_le_one G H u w₀
              omega
            · have h2 := corona_dist_fiber_le_two G H u w₀ w₃
              omega
        · have hx23 : ∃ w₂ w₃ : W, x₂ = Sum.inr (u, w₂) ∧ y = Sum.inr (u, w₃) := by
            rcases Sym2.eq_iff.mp heq with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exact ⟨v₁, v₂, h2.symm, h3.symm⟩
            · exact ⟨v₂, v₁, h3.symm, h2.symm⟩
          obtain ⟨w₂, w₃, rfl, rfl⟩ := hx23
          let Q := Walk.cons h₂₃.symm (Walk.cons h₁₂.symm (Walk.cons h₀₁.symm Walk.nil))
          have hQ : IsKGeodesic Q 3 := by
            rw [isKGeodesic_iff]
            refine ⟨?_, rfl⟩
            rw [Walk.isGeodesic_iff]
            have hd : (G.corona H).dist (Sum.inr (u, w₃)) x = 3 := by
              rw [dist_comm]
              exact hdist
            exact hd.symm
          exact not_isKGeodesic_three_of_fst_snd_fiber h₂₃.symm h₁₂.symm h₀₁.symm hQ
        · simp at hmem

private lemma isKGeodesic_two_coronaFiber_map {G : SimpleGraph V} {H : SimpleGraph W}
    (u : V) {a b : W} (q : H.Walk a b) (hq : IsKGeodesic q 2) :
    IsKGeodesic (q.map (Embedding.coronaFiber G H u).toHom) 2 := by
  cases q with
  | nil =>
    have hlen := hq.length_eq
    simp at hlen
  | @cons _ c _ h₁ q₁ =>
    cases q₁ with
    | nil =>
      have hlen := hq.length_eq
      simp at hlen
    | @cons _ _ _ h₂ q₂ =>
      have hnil : q₂.Nil := by simpa using hq.length_eq
      cases hnil
      have hdist : H.dist a b = 2 := hq.dist_eq
      have hne : a ≠ b := by
        intro heq
        subst heq
        simp at hdist
      have hnot : ¬ H.Adj a b := by
        intro hadj
        have h1 : H.dist a b = 1 := dist_eq_one_iff_adj.mpr hadj
        omega
      have h₁' : (G.corona H).Adj (Sum.inr (u, a)) (Sum.inr (u, c)) :=
        corona_adj_inr_inr.mpr ⟨rfl, h₁⟩
      have h₂' : (G.corona H).Adj (Sum.inr (u, c)) (Sum.inr (u, b)) :=
        corona_adj_inr_inr.mpr ⟨rfl, h₂⟩
      have hne' : (Sum.inr (u, a) : V ⊕ (V × W)) ≠ Sum.inr (u, b) := by
        intro h
        exact hne (Prod.mk.inj (Sum.inr.inj h)).2
      have hnot' : ¬ (G.corona H).Adj (Sum.inr (u, a)) (Sum.inr (u, b)) := by
        rw [corona_adj_inr_inr]
        exact fun ⟨_, hadj⟩ ↦ hnot hadj
      exact isKGeodesic_two_of_ne_of_not_adj h₁' h₂' hne' hnot'

end CoronaWalks

/-! ### 2. Exact $[2]$-Edge Geodeticity of `G.corona H` -/

section ExactTwoCorona

variable {V W : Type*}

/-- When `V` is nonempty, `G` has no isolated vertices, and `2 ≤ H.edgeSet.ncard`, the corona
product `G.corona H` is $[2]$-edge geodetic if and only if `H` is $2$-edge geodetic. -/
theorem isExactEdgeGeodetic_two_corona_iff [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHE : 2 ≤ H.edgeSet.ncard) :
    IsExactEdgeGeodetic (G.corona H) 2 ↔ IsEdgeGeodetic H 2 := by
  have hH_ne : H.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  rw [isExactEdgeGeodetic_iff]
  constructor
  · rintro ⟨hcor2, -⟩
    rw [isEdgeGeodetic_iff] at hcor2 ⊢
    intro e he
    induction e using Sym2.ind with | _ v₁ v₂ =>
    have hv12 : H.Adj v₁ v₂ := H.mem_edgeSet.mp he
    let u₀ : V := Classical.arbitrary V
    have he' : s(Sum.inr (u₀, v₁), Sum.inr (u₀, v₂)) ∈ (G.corona H).edgeSet :=
      (G.corona H).mem_edgeSet.mpr (corona_adj_inr_inr.mpr ⟨rfl, hv12⟩)
    obtain ⟨x, y, P, hP, hedP⟩ := hcor2 _ he'
    obtain ⟨a, b, q, hq, hq_sub⟩ := exists_fiberWalk_of_isKGeodesic_two P hP hedP
    refine ⟨a, b, q, hq, ?_⟩
    have he_mem_sub : s(Sum.inr (u₀, v₁), Sum.inr (u₀, v₂)) ∈
        (q.map (Embedding.coronaFiber G H u₀).toHom).toSubgraph.edgeSet := by
      rw [hq_sub, Walk.mem_edges_toSubgraph]
      exact hedP
    rw [Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map] at he_mem_sub
    obtain ⟨e₀, he₀, he₀_eq⟩ := he_mem_sub
    have hinj : Function.Injective (Sym2.map (Embedding.coronaFiber G H u₀).toHom) :=
      Sym2.map.injective (Embedding.coronaFiber G H u₀).injective
    have he_eq : e₀ = s(v₁, v₂) := hinj he₀_eq
    rwa [← he_eq]
  · intro hH2
    refine ⟨?_, ?_⟩
    · rw [isEdgeGeodetic_iff]
      intro e he
      induction e using Sym2.ind with | _ x y =>
      have hxy : (G.corona H).Adj x y := (G.corona H).mem_edgeSet.mp he
      rcases x with u | ⟨u, w₁⟩ <;> rcases y with v | ⟨v, w₂⟩
      · rw [corona_adj_inl_inl] at hxy
        obtain ⟨e₀, he₀⟩ := hH_ne
        induction e₀ using Sym2.ind with | _ w₀ _ =>
        have h₁ : (G.corona H).Adj (Sum.inl u) (Sum.inl v) := corona_adj_inl_inl.mpr hxy
        have h₂ : (G.corona H).Adj (Sum.inl v) (Sum.inr (v, w₀)) := corona_adj_inl_inr.mpr rfl
        have hne : (Sum.inl u : V ⊕ (V × W)) ≠ Sum.inr (v, w₀) := Sum.inl_ne_inr
        have hnot : ¬ (G.corona H).Adj (Sum.inl u) (Sum.inr (v, w₀)) := by
          rw [corona_adj_inl_inr]
          exact hxy.ne
        exact ⟨Sum.inl u, Sum.inr (v, w₀), Walk.cons h₁ (Walk.cons h₂ Walk.nil),
          isKGeodesic_two_of_ne_of_not_adj h₁ h₂ hne hnot, by simp⟩
      · rw [corona_adj_inl_inr] at hxy
        subst hxy
        have hne_iso : ¬ G.IsIsolated u := hGiso u
        have hex : ∃ u' : V, G.Adj u u' := by
          by_contra hall
          push Not at hall
          exact hne_iso hall
        obtain ⟨u', hu'⟩ := hex
        have h₁ : (G.corona H).Adj (Sum.inr (u, w₂)) (Sum.inl u) := corona_adj_inr_inl.mpr rfl
        have h₂ : (G.corona H).Adj (Sum.inl u) (Sum.inl u') := corona_adj_inl_inl.mpr hu'
        have hne : (Sum.inr (u, w₂) : V ⊕ (V × W)) ≠ Sum.inl u' := Sum.inr_ne_inl
        have hnot : ¬ (G.corona H).Adj (Sum.inr (u, w₂)) (Sum.inl u') := by
          rw [corona_adj_inr_inl]
          exact hu'.ne
        exact ⟨Sum.inr (u, w₂), Sum.inl u', Walk.cons h₁ (Walk.cons h₂ Walk.nil),
          isKGeodesic_two_of_ne_of_not_adj h₁ h₂ hne hnot, by simp [Sym2.eq_swap]⟩
      · rw [corona_adj_inr_inl] at hxy
        subst hxy
        have hne_iso : ¬ G.IsIsolated u := hGiso u
        have hex : ∃ u' : V, G.Adj u u' := by
          by_contra hall
          push Not at hall
          exact hne_iso hall
        obtain ⟨u', hu'⟩ := hex
        have h₁ : (G.corona H).Adj (Sum.inr (u, w₁)) (Sum.inl u) := corona_adj_inr_inl.mpr rfl
        have h₂ : (G.corona H).Adj (Sum.inl u) (Sum.inl u') := corona_adj_inl_inl.mpr hu'
        have hne : (Sum.inr (u, w₁) : V ⊕ (V × W)) ≠ Sum.inl u' := Sum.inr_ne_inl
        have hnot : ¬ (G.corona H).Adj (Sum.inr (u, w₁)) (Sum.inl u') := by
          rw [corona_adj_inr_inl]
          exact hu'.ne
        exact ⟨Sum.inr (u, w₁), Sum.inl u', Walk.cons h₁ (Walk.cons h₂ Walk.nil),
          isKGeodesic_two_of_ne_of_not_adj h₁ h₂ hne hnot, by simp⟩
      · rw [corona_adj_inr_inr] at hxy
        rcases hxy with ⟨rfl, hHadj⟩
        obtain ⟨a, b, q, hq, heq⟩ := (isEdgeGeodetic_iff H 2).mp hH2 s(w₁, w₂)
          (H.mem_edgeSet.mpr hHadj)
        refine ⟨_, _, q.map (Embedding.coronaFiber G H u).toHom,
          isKGeodesic_two_coronaFiber_map u q hq, ?_⟩
        rw [Walk.edges_map, List.mem_map]
        exact ⟨s(w₁, w₂), heq, rfl⟩
    · intro hcor3
      obtain ⟨e₀, he₀⟩ := hH_ne
      induction e₀ using Sym2.ind with | _ v₁ v₂ =>
      have hv12 : H.Adj v₁ v₂ := H.mem_edgeSet.mp he₀
      let u₀ : V := Classical.arbitrary V
      have he' : s(Sum.inr (u₀, v₁), Sum.inr (u₀, v₂)) ∈ (G.corona H).edgeSet :=
        (G.corona H).mem_edgeSet.mpr (corona_adj_inr_inr.mpr ⟨rfl, hv12⟩)
      obtain ⟨_, _, P, hP, hedP⟩ := (isEdgeGeodetic_iff _ _).mp hcor3 _ he'
      exact not_isKGeodesic_three_corona_fiberEdge P hP hedP

/-- Finite-graph `edgeFinset.card` specialization of `isExactEdgeGeodetic_two_corona_iff`. -/
theorem isExactEdgeGeodetic_two_corona_iff_card [Nonempty V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHE : 2 ≤ H.edgeFinset.card) :
    IsExactEdgeGeodetic (G.corona H) 2 ↔ IsEdgeGeodetic H 2 := by
  have hncard : 2 ≤ H.edgeSet.ncard := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
    exact hHE
  exact isExactEdgeGeodetic_two_corona_iff hGiso hncard

end ExactTwoCorona

/-! ### 3. Generator Lower and Upper Bounds for `G.corona H` -/

section CoronaGeneratorBounds

variable {V W : Type*}

/-- General lower bound for the $2$-geodesic generator number of `G.corona H`:
`geodesicGenNum H 2 * |V(G)| + (|E(G)| + |V(G)| * |V(H)| + 1) / 2 ≤
geodesicGenNum (G.corona H) 2`. -/
theorem geodesicGenNum_two_corona_lower_bound [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHE : 2 ≤ H.edgeFinset.card)
    (hH2 : IsEdgeGeodetic H 2) :
    geodesicGenNum H 2 * Fintype.card V +
        (G.edgeFinset.card + Fintype.card V * Fintype.card W + 1) / 2 ≤
      geodesicGenNum (G.corona H) 2 := by
  classical
  have hcor2 : IsEdgeGeodetic (G.corona H) 2 :=
    ((isExactEdgeGeodetic_two_corona_iff_card hGiso hHE).mpr hH2).isEdgeGeodetic
  obtain ⟨S, hS_cov, hS_card⟩ := hcor2.exists_finset_isKGeodesicEdgeCover
  have hS_cov' := (isKGeodesicEdgeCover_iff (G.corona H) 2 (S : Set _)).mp hS_cov
  let fiberEdge : V → Sym2 (V ⊕ (V × W)) → Prop := fun u e ↦
    ∃ w₁ w₂ : W, H.Adj w₁ w₂ ∧ e = s(Sum.inr (u, w₁), Sum.inr (u, w₂))
  let inFiber : V → (G.corona H).Subgraph → Prop := fun u K ↦
    ∃ e ∈ K.edgeSet, fiberEdge u e
  let S_H : V → Finset (G.corona H).Subgraph := fun u ↦ S.filter (fun K ↦ inFiber u K)
  let S_rest : Finset (G.corona H).Subgraph := S.filter (fun K ↦ ∀ u : V, ¬ inFiber u K)
  have hK_fiber : ∀ {u : V} {K : (G.corona H).Subgraph}, K ∈ S_H u →
      ∃ (a b : W) (q : H.Walk a b),
        IsKGeodesic q 2 ∧ (q.map (Embedding.coronaFiber G H u).toHom).toSubgraph = K := by
    intro u K hK
    obtain ⟨hKS, e, heK, w₁, w₂, _, rfl⟩ := Finset.mem_filter.mp hK
    obtain ⟨x, y, P, hP, rfl⟩ := (isKGeodesicSubgraph_iff _ _ _).mp (hS_cov'.1 K hKS)
    rw [Walk.mem_edges_toSubgraph] at heK
    exact exists_fiberWalk_of_isKGeodesic_two P hP heK
  have hK_edges_in_fiber : ∀ {u : V} {K : (G.corona H).Subgraph} {e : Sym2 (V ⊕ (V × W))},
      K ∈ S_H u → e ∈ K.edgeSet → ∃ w₁ w₂ : W, e = s(Sum.inr (u, w₁), Sum.inr (u, w₂)) := by
    intro u K e hK heK
    obtain ⟨a, b, q, _, hq_eq⟩ := hK_fiber hK
    rw [← hq_eq, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map] at heK
    obtain ⟨e₀, _, rfl⟩ := heK
    induction e₀ using Sym2.ind with | _ w₁ w₂ =>
    exact ⟨w₁, w₂, rfl⟩
  have hdisj_H : ∀ u₁ u₂ : V, u₁ ≠ u₂ → Disjoint (S_H u₁) (S_H u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro K hK₁ hK₂
    obtain ⟨_, e, heK, w₁, w₂, _, rfl⟩ := Finset.mem_filter.mp hK₂
    obtain ⟨z₁, z₂, heq⟩ := hK_edges_in_fiber hK₁ heK
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne (Prod.mk.inj (Sum.inr.inj h1)).1.symm
    · exact hne (Prod.mk.inj (Sum.inr.inj h1)).1.symm
  have hdisj_rest : Disjoint (Finset.univ.biUnion S_H) S_rest := by
    rw [Finset.disjoint_biUnion_left]
    intro u _
    rw [Finset.disjoint_left]
    intro K hKH hKR
    exact (Finset.mem_filter.mp hKR).2 u (Finset.mem_filter.mp hKH).2
  have hsum_le : (∑ u : V, (S_H u).card) + S_rest.card ≤ S.card := by
    have hcard_H : (Finset.univ.biUnion S_H).card = ∑ u : V, (S_H u).card :=
      Finset.card_biUnion (fun u _ v _ huv ↦ hdisj_H u v huv)
    have hsub : Finset.univ.biUnion S_H ∪ S_rest ⊆ S :=
      Finset.union_subset (Finset.biUnion_subset.mpr fun u _ ↦ Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    calc
      (∑ u : V, (S_H u).card) + S_rest.card
          = (Finset.univ.biUnion S_H).card + S_rest.card := by rw [hcard_H]
      _ = (Finset.univ.biUnion S_H ∪ S_rest).card := (Finset.card_union_of_disjoint hdisj_rest).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hSH_ge : ∀ u : V, geodesicGenNum H 2 ≤ (S_H u).card := by
    intro u
    let proj : (G.corona H).Subgraph → H.Subgraph := fun K ↦
      if h : ∃ (a b : W) (q : H.Walk a b),
          IsKGeodesic q 2 ∧ (q.map (Embedding.coronaFiber G H u).toHom).toSubgraph = K then
        (Classical.choose (Classical.choose_spec (Classical.choose_spec h))).toSubgraph
      else ⊥
    let Tu : Finset H.Subgraph := (S_H u).image proj
    have hTu_cov : IsKGeodesicEdgeCover H 2 (Tu : Set H.Subgraph) := by
      rw [isKGeodesicEdgeCover_iff]
      refine ⟨fun L hL ↦ ?_, fun e he ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_image] at hL
        obtain ⟨K, hKS, rfl⟩ := hL
        have hex := hK_fiber hKS
        simp only [proj, hex, ↓reduceDIte]
        rw [isKGeodesicSubgraph_iff]
        exact ⟨_, _, _,
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).1, rfl⟩
      · induction e using Sym2.ind with | _ w₁ w₂ =>
        have hw12 : H.Adj w₁ w₂ := H.mem_edgeSet.mp he
        let e' : Sym2 (V ⊕ (V × W)) := s(Sum.inr (u, w₁), Sum.inr (u, w₂))
        have he'_set : e' ∈ (G.corona H).edgeSet :=
          (G.corona H).mem_edgeSet.mpr (corona_adj_inr_inr.mpr ⟨rfl, hw12⟩)
        obtain ⟨K, hKS, heK⟩ := hS_cov'.2 e' he'_set
        have hKmem : K ∈ S_H u :=
          Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hKS, e', heK, w₁, w₂, hw12, rfl⟩
        have hex := hK_fiber hKmem
        refine ⟨proj K, Finset.mem_coe.mpr (Finset.mem_image_of_mem proj hKmem), ?_⟩
        simp only [proj, hex, ↓reduceDIte, Walk.mem_edges_toSubgraph]
        have hsub_eq :=
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2
        set q := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
        have he'_map : Sym2.map (Embedding.coronaFiber G H u).toHom s(w₁, w₂) ∈
            (q.map (Embedding.coronaFiber G H u).toHom).toSubgraph.edgeSet := by
          rw [hsub_eq]
          exact heK
        rw [Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map] at he'_map
        obtain ⟨e₀, he₀, he₀_eq⟩ := he'_map
        have hinj : Function.Injective (Sym2.map (Embedding.coronaFiber G H u).toHom) :=
          Sym2.map.injective (Embedding.coronaFiber G H u).injective
        rwa [← hinj he₀_eq]
    exact (geodesicGenNum_le_of_isKGeodesicEdgeCover hTu_cov).trans Finset.card_image_le
  have hH_sum : geodesicGenNum H 2 * Fintype.card V ≤ ∑ u : V, (S_H u).card := by
    calc
      geodesicGenNum H 2 * Fintype.card V
          = ∑ _u : V, geodesicGenNum H 2 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ u : V, (S_H u).card := Finset.sum_le_sum fun u _ ↦ hSH_ge u
  let baseEdges : Finset (Sym2 (V ⊕ (V × W))) :=
    G.edgeFinset.image (Sym2.map Sum.inl)
  let spokeEdges : Finset (Sym2 (V ⊕ (V × W))) :=
    (Finset.univ : Finset (V × W)).image (fun p ↦ s(Sum.inl p.1, Sum.inr p))
  let nonFiberEdges : Finset (Sym2 (V ⊕ (V × W))) := baseEdges ∪ spokeEdges
  have hbase_card : baseEdges.card = G.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
  have hspoke_inj : Function.Injective (fun p : V × W ↦ s(Sum.inl p.1, Sum.inr p)) := by
    intro p q hpq
    rcases Sym2.eq_iff.mp hpq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj h2
    · exact absurd h1 Sum.inl_ne_inr
  have hspoke_card : spokeEdges.card = Fintype.card V * Fintype.card W := by
    rw [Finset.card_image_of_injective _ hspoke_inj, Finset.card_univ, Fintype.card_prod]
  have hdisj_edges : Disjoint baseEdges spokeEdges := by
    rw [Finset.disjoint_left]
    intro e heB heS
    rw [Finset.mem_image] at heB heS
    obtain ⟨e₀, _, rfl⟩ := heB
    obtain ⟨p, _, hp_eq⟩ := heS
    induction e₀ using Sym2.ind with | _ a b =>
    rcases Sym2.eq_iff.mp hp_eq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Sum.inr_ne_inl h2
    · exact Sum.inl_ne_inr h2.symm
  have hnonFiber_card :
      nonFiberEdges.card = G.edgeFinset.card + Fintype.card V * Fintype.card W := by
    rw [Finset.card_union_of_disjoint hdisj_edges, hbase_card, hspoke_card]
  have hnonFiber_sub : nonFiberEdges ⊆ S_rest.biUnion (fun K ↦ K.edgeSet.toFinset) := by
    intro e he
    have he_cor : e ∈ (G.corona H).edgeSet := by
      rw [Finset.mem_union] at he
      rcases he with heB | heS
      · rw [Finset.mem_image] at heB
        obtain ⟨e₀, he₀, rfl⟩ := heB
        induction e₀ using Sym2.ind with | _ a b =>
        exact (G.corona H).mem_edgeSet.mpr (corona_adj_inl_inl.mpr (mem_edgeFinset.mp he₀))
      · rw [Finset.mem_image] at heS
        obtain ⟨p, _, rfl⟩ := heS
        exact (G.corona H).mem_edgeSet.mpr (corona_adj_inl_inr.mpr rfl)
    obtain ⟨K, hKS, heK⟩ := hS_cov'.2 e he_cor
    have hK_not_fiber : ∀ u : V, ¬ inFiber u K := by
      intro u hu
      have hK_mem : K ∈ S_H u := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hKS, hu⟩
      obtain ⟨w₁, w₂, he_eq⟩ := hK_edges_in_fiber hK_mem heK
      rw [Finset.mem_union] at he
      rcases he with heB | heS
      · rw [Finset.mem_image] at heB
        obtain ⟨e₀, _, he₀_eq⟩ := heB
        induction e₀ using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp (he₀_eq.trans he_eq) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl_ne_inr h1
        · exact Sum.inl_ne_inr h1
      · rw [Finset.mem_image] at heS
        obtain ⟨p, _, hp_eq⟩ := heS
        rcases Sym2.eq_iff.mp (hp_eq.trans he_eq) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inl_ne_inr h1
        · exact Sum.inl_ne_inr h1
    exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hKS, hK_not_fiber⟩,
      Set.mem_toFinset.mpr heK⟩
  have hrest_mul : G.edgeFinset.card + Fintype.card V * Fintype.card W ≤ 2 * S_rest.card := by
    calc
      G.edgeFinset.card + Fintype.card V * Fintype.card W
          = nonFiberEdges.card := hnonFiber_card.symm
      _ ≤ (S_rest.biUnion (fun K ↦ K.edgeSet.toFinset)).card := Finset.card_le_card hnonFiber_sub
      _ ≤ ∑ K ∈ S_rest, K.edgeSet.toFinset.card := Finset.card_biUnion_le
      _ = ∑ _K ∈ S_rest, 2 := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        rw [← Set.ncard_eq_toFinset_card']
        exact (hS_cov'.1 K (Finset.mem_filter.mp hK).1).ncard_edgeSet
      _ = 2 * S_rest.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hrest_div : (G.edgeFinset.card + Fintype.card V * Fintype.card W + 1) / 2 ≤ S_rest.card := by
    omega
  rw [← hS_card]
  exact (Nat.add_le_add hH_sum hrest_div).trans hsum_le

/-- Lower bound on the maximum geodesic generator number of `G.corona H`:
`geodesicGenNum H 2 * |V(G)| + (|E(G)| + |V(G)| * |V(H)| + 1) / 2 ≤
maxGeodesicGenNum (G.corona H)`. -/
theorem maxGeodesicGenNum_corona_lower_bound [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHE : 2 ≤ H.edgeFinset.card)
    (hH2 : IsEdgeGeodetic H 2) :
    geodesicGenNum H 2 * Fintype.card V +
        (G.edgeFinset.card + Fintype.card V * Fintype.card W + 1) / 2 ≤
      maxGeodesicGenNum (G.corona H) := by
  have hex := (isExactEdgeGeodetic_two_corona_iff_card hGiso hHE).mpr hH2
  rw [hex.maxGeodesicGenNum_eq]
  exact geodesicGenNum_two_corona_lower_bound hGiso hHE hH2

/-- Unconditional weak lower bound matching part `(ii)` of the corona generator corollary:
`geodesicGenNum H 2 * |V(G)| + (|E(G)| + 1) / 2 ≤ maxGeodesicGenNum (G.corona H)`. -/
theorem maxGeodesicGenNum_corona_lower_bound_weak [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHE : 2 ≤ H.edgeFinset.card)
    (hH2 : IsEdgeGeodetic H 2) :
    geodesicGenNum H 2 * Fintype.card V + (G.edgeFinset.card + 1) / 2 ≤
      maxGeodesicGenNum (G.corona H) := by
  have hbase := maxGeodesicGenNum_corona_lower_bound hGiso hHE hH2
  omega

/-- General upper bound for the $2$-geodesic generator number of `G.corona H`:
`geodesicGenNum (G.corona H) 2 ≤ geodesicGenNum H 2 * |V(G)| + |E(G)| + |V(G)| * |V(H)|`. -/
theorem geodesicGenNum_two_corona_upper_bound [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHE : 2 ≤ H.edgeFinset.card)
    (hH2 : IsEdgeGeodetic H 2) :
    geodesicGenNum (G.corona H) 2 ≤
      geodesicGenNum H 2 * Fintype.card V + G.edgeFinset.card +
        Fintype.card V * Fintype.card W := by
  classical
  have hH_nonempty : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀⟩ := hH_nonempty
  have w₀ : W := e₀.out.1
  obtain ⟨SH, hSH_cov, hSH_card⟩ := hH2.exists_finset_isKGeodesicEdgeCover
  have hSH_cov' := (isKGeodesicEdgeCover_iff H 2 (SH : Set H.Subgraph)).mp hSH_cov
  let hout : ∀ x : Sym2 V, s(x.out.1, x.out.2) = x := fun x ↦ Quot.out_eq x
  let fFib : V × H.Subgraph → (G.corona H).Subgraph := fun ⟨u, L⟩ ↦
    L.map (Embedding.coronaFiber G H u).toHom
  let fBase : Sym2 V → (G.corona H).Subgraph := fun e ↦
    if he : e ∈ G.edgeSet then
      have hadj : G.Adj e.out.1 e.out.2 := by rw [← G.mem_edgeSet, hout e]; exact he
      (Walk.cons (corona_adj_inl_inl.mpr hadj)
        (Walk.cons (corona_adj_inl_inr.mpr rfl :
          (G.corona H).Adj (Sum.inl e.out.2) (Sum.inr (e.out.2, w₀))) Walk.nil)).toSubgraph
    else ⊥
  let fSpoke : V × W → (G.corona H).Subgraph := fun ⟨u, w⟩ ↦
    let u' : V := Classical.choose (by
      by_contra hall
      push Not at hall
      exact hGiso u hall)
    have hu' : G.Adj u u' := Classical.choose_spec (by
      by_contra hall
      push Not at hall
      exact hGiso u hall)
    (Walk.cons (corona_adj_inr_inl.mpr rfl :
        (G.corona H).Adj (Sum.inr (u, w)) (Sum.inl u))
      (Walk.cons (corona_adj_inl_inl.mpr hu') Walk.nil)).toSubgraph
  let SFib : Finset (G.corona H).Subgraph :=
    ((Finset.univ : Finset V) ×ˢ SH).image fFib
  let SBase : Finset (G.corona H).Subgraph := G.edgeFinset.image fBase
  let SSpoke : Finset (G.corona H).Subgraph :=
    (Finset.univ : Finset (V × W)).image fSpoke
  let S : Finset (G.corona H).Subgraph := SFib ∪ SBase ∪ SSpoke
  have hS_cov : IsKGeodesicEdgeCover (G.corona H) 2 (S : Set (G.corona H).Subgraph) := by
    rw [isKGeodesicEdgeCover_iff]
    refine ⟨fun K hK ↦ ?_, fun e he ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at hK
      rw [isKGeodesicSubgraph_iff]
      rcases hK with (hKF | hKB) | hKS
      · rw [Finset.mem_image] at hKF
        obtain ⟨⟨u, L⟩, hUL, rfl⟩ := hKF
        have hL : L ∈ SH := (Finset.mem_product.mp hUL).2
        obtain ⟨a, b, q, hq, rfl⟩ := (isKGeodesicSubgraph_iff H 2 L).mp (hSH_cov'.1 L hL)
        exact ⟨_, _, _, isKGeodesic_two_coronaFiber_map u q hq, Walk.toSubgraph_map _ q⟩
      · rw [Finset.mem_image] at hKB
        obtain ⟨eB, heB, rfl⟩ := hKB
        have heB_set : eB ∈ G.edgeSet := mem_edgeFinset.mp heB
        have hadj : G.Adj eB.out.1 eB.out.2 := by
          rw [← G.mem_edgeSet, hout eB]; exact heB_set
        have h₁ : (G.corona H).Adj (Sum.inl eB.out.1) (Sum.inl eB.out.2) :=
          corona_adj_inl_inl.mpr hadj
        have h₂ : (G.corona H).Adj (Sum.inl eB.out.2) (Sum.inr (eB.out.2, w₀)) :=
          corona_adj_inl_inr.mpr rfl
        have hne : (Sum.inl eB.out.1 : V ⊕ (V × W)) ≠ Sum.inr (eB.out.2, w₀) := Sum.inl_ne_inr
        have hnot : ¬ (G.corona H).Adj (Sum.inl eB.out.1) (Sum.inr (eB.out.2, w₀)) := by
          rw [corona_adj_inl_inr]
          exact hadj.ne
        dsimp only [fBase]
        simp only [heB_set, ↓reduceDIte]
        exact ⟨_, _, _, isKGeodesic_two_of_ne_of_not_adj h₁ h₂ hne hnot, rfl⟩
      · rw [Finset.mem_image] at hKS
        obtain ⟨⟨u, w⟩, _, rfl⟩ := hKS
        have hex : ∃ u' : V, G.Adj u u' := by
          by_contra hall
          push Not at hall
          exact hGiso u hall
        let u' := Classical.choose hex
        have hu' : G.Adj u u' := Classical.choose_spec hex
        have h₁ : (G.corona H).Adj (Sum.inr (u, w)) (Sum.inl u) := corona_adj_inr_inl.mpr rfl
        have h₂ : (G.corona H).Adj (Sum.inl u) (Sum.inl u') := corona_adj_inl_inl.mpr hu'
        have hne : (Sum.inr (u, w) : V ⊕ (V × W)) ≠ Sum.inl u' := Sum.inr_ne_inl
        have hnot : ¬ (G.corona H).Adj (Sum.inr (u, w)) (Sum.inl u') := by
          rw [corona_adj_inr_inl]
          exact hu'.ne
        exact ⟨_, _, _, isKGeodesic_two_of_ne_of_not_adj h₁ h₂ hne hnot, rfl⟩
    · induction e using Sym2.ind with | _ x y =>
      have hxy : (G.corona H).Adj x y := (G.corona H).mem_edgeSet.mp he
      rcases x with u | ⟨u, w₁⟩ <;> rcases y with v | ⟨v, w₂⟩
      · rw [corona_adj_inl_inl] at hxy
        let eG : Sym2 V := s(u, v)
        have heG_set : eG ∈ G.edgeSet := G.mem_edgeSet.mpr hxy
        have heG_fin : eG ∈ G.edgeFinset := mem_edgeFinset.mpr heG_set
        refine ⟨fBase eG, ?_, ?_⟩
        · dsimp only [S, SBase]
          rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union]
          exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨eG, heG_fin, rfl⟩))
        · dsimp only [fBase]
          simp only [heG_set, ↓reduceDIte, Walk.mem_edges_toSubgraph, Walk.edges_cons,
            List.mem_cons]
          left
          change Sym2.map Sum.inl eG = Sym2.map Sum.inl s(eG.out.1, eG.out.2)
          rw [hout eG]
      · rw [corona_adj_inl_inr] at hxy
        subst hxy
        refine ⟨fSpoke (u, w₂), ?_, ?_⟩
        · dsimp only [S, SSpoke]
          rw [Finset.mem_coe, Finset.mem_union]
          exact Or.inr (Finset.mem_image.mpr ⟨(u, w₂), Finset.mem_univ _, rfl⟩)
        · dsimp only [fSpoke]
          simp [Sym2.eq_swap]
      · rw [corona_adj_inr_inl] at hxy
        subst hxy
        refine ⟨fSpoke (u, w₁), ?_, ?_⟩
        · dsimp only [S, SSpoke]
          rw [Finset.mem_coe, Finset.mem_union]
          exact Or.inr (Finset.mem_image.mpr ⟨(u, w₁), Finset.mem_univ _, rfl⟩)
        · dsimp only [fSpoke]
          simp
      · rw [corona_adj_inr_inr] at hxy
        rcases hxy with ⟨rfl, hHadj⟩
        obtain ⟨L, hLSH, heL⟩ := hSH_cov'.2 s(w₁, w₂) (H.mem_edgeSet.mpr hHadj)
        refine ⟨fFib (u, L), ?_, ?_⟩
        · dsimp only [S, SFib]
          rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union]
          exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(u, L),
            Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_coe.mp hLSH⟩, rfl⟩))
        · dsimp only [fFib]
          rw [Subgraph.edgeSet_map, Set.mem_image]
          exact ⟨s(w₁, w₂), heL, rfl⟩
  have hFib_card : SFib.card ≤ geodesicGenNum H 2 * Fintype.card V := by
    calc
      SFib.card ≤ ((Finset.univ : Finset V) ×ˢ SH).card := Finset.card_image_le
      _ = Fintype.card V * SH.card := by rw [Finset.card_product, Finset.card_univ]
      _ = geodesicGenNum H 2 * Fintype.card V := by rw [hSH_card, mul_comm]
  have hBase_card : SBase.card ≤ G.edgeFinset.card := Finset.card_image_le
  have hSpoke_card : SSpoke.card ≤ Fintype.card V * Fintype.card W := by
    calc
      SSpoke.card ≤ (Finset.univ : Finset (V × W)).card := Finset.card_image_le
      _ = Fintype.card V * Fintype.card W := by rw [Finset.card_univ, Fintype.card_prod]
  calc
    geodesicGenNum (G.corona H) 2 ≤ S.card := geodesicGenNum_le_of_isKGeodesicEdgeCover hS_cov
    _ ≤ (SFib ∪ SBase).card + SSpoke.card := Finset.card_union_le _ _
    _ ≤ SFib.card + SBase.card + SSpoke.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ geodesicGenNum H 2 * Fintype.card V + G.edgeFinset.card +
        Fintype.card V * Fintype.card W :=
      Nat.add_le_add (Nat.add_le_add hFib_card hBase_card) hSpoke_card

/-- Valid general upper bound for the maximum geodesic generator number of `G.corona H`:
`maxGeodesicGenNum (G.corona H) ≤ geodesicGenNum H 2 * |V(G)| + |E(G)| + |V(G)| * |V(H)|`. -/
theorem maxGeodesicGenNum_corona_upper_bound [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGiso : ∀ u : V, ¬ G.IsIsolated u) (hHE : 2 ≤ H.edgeFinset.card)
    (hH2 : IsEdgeGeodetic H 2) :
    maxGeodesicGenNum (G.corona H) ≤
      geodesicGenNum H 2 * Fintype.card V + G.edgeFinset.card +
        Fintype.card V * Fintype.card W := by
  have hex := (isExactEdgeGeodetic_two_corona_iff_card hGiso hHE).mpr hH2
  rw [hex.maxGeodesicGenNum_eq]
  exact geodesicGenNum_two_corona_upper_bound hGiso hHE hH2

end CoronaGeneratorBounds

end Papers.arxiv_2408_05519
