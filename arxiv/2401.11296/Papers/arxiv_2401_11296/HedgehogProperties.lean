module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Jakob Zimmermann, "Induced
   Tur\'an problem in bipartite graphs", arXiv:2401.11296, https://arxiv.org/abs/2401.11296v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11296.BipartiteDefs

/-!
# Induced Subgraph Embeddings into and of Hedgehogs and Augmented Hedgehogs

Structural embedding properties of the hedgehog graph $H(k, d, j)$ and the augmented hedgehog graph
$W(k, d, r)$ for *"Induced Turán problem in bipartite graphs"* by Maria Axenovich and Jakob
Zimmermann (`arXiv:2401.11296`, Section 2):

1. **Bounded-degree bipartite graphs embed into $H(k, d, d - r - 1)$ and $W(k, d, r)$**: if
   $r + 2 \le d$ and $G' = (V', U'; E)$ is a finite bipartite graph in which every vertex of $U'$
   has degree at most $d$ and there is no side-respecting copy of $K_{d, d - r}$ with $d$ vertices
   in $V'$ and $d - r$ vertices in $U'$, then for every $k \ge |V'| + d |U'|$, $H(k, d, d - r - 1)$
   and $W(k, d, r)$ contain side-respecting induced copies (and induced copies with $V'$ in the
   body) of $G'$.
2. **Powerset incidence graphs embed into $W(k, d, d - 2)$**: for every $d \ge 3$ and every
   $k \ge (d + 1) + d \cdot 2^{d + 1}$, the augmented hedgehog $W(k, d, d - 2)$ contains a
   side-respecting induced copy (and hence an induced copy with $[d + 1]$ in the body) of the
   incidence graph of $([d + 1], 2^{[d + 1]})$.
3. **Pairwise codegree criterion for induced copies of $H(k, d, s)$**: if $G = (V, U; E)$ has
   $|V| = k$ and every $d$-element subset $X \subseteq V$ has enough common right neighbors that are
   non-adjacent to all $y \in V \setminus X$ (in particular whenever $d < k$ and
   $|N(y) \cap N(X)| < (|N(X)| - s) / (k - d)$ for all $X \in \binom{V}{d}$ and
   $y \in V \setminus X$), then $G$ contains an induced copy of $H(k, d, s)$ with body $V$.

## Main declarations

* `hasSideRespectingInducedCopy_hedgehogGraph_of_degree_le`
* `exists_hedgehog_and_augmentedHedgehog_inducedCopy_of_degree_le`
* `hasSideRespectingInducedCopy_augmentedHedgehogGraph_powersetIncidenceGraph`
* `exists_augmentedHedgehog_inducedCopy_powersetIncidenceGraph`
* `hasSideRespectingInducedCopy_hedgehogGraph_of_commonNeighbors_mul_le`
* `hasInducedCopyWithBodyInLeft_hedgehogGraph_of_commonNeighbors_lt`
* `hasInducedCopyWithBodyInLeft_hedgehogGraph_three_two_one`

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 2,
(lines 245--284):
*  (, lines 248--249, 261--270):
  `hasSideRespectingInducedCopy_hedgehogGraph_of_degree_le`,
  `exists_hedgehog_and_augmentedHedgehog_inducedCopy_of_degree_le`.
*  (, lines 250--251, 272--274):
  `hasSideRespectingInducedCopy_augmentedHedgehogGraph_powersetIncidenceGraph`,
  `exists_augmentedHedgehog_inducedCopy_powersetIncidenceGraph`.
*  (, lines 252--255, 276--282):
  `hasSideRespectingInducedCopy_hedgehogGraph_of_commonNeighbors_mul_le`,
  `hasInducedCopyWithBodyInLeft_hedgehogGraph_of_commonNeighbors_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. Bounded-degree bipartite embeddings into hedgehogs and augmented hedgehogs -/

section BoundedDegreeEmbedding

private lemma eq_of_add_mul_add_eq {m d a₁ a₂ j₁ j₂ : ℕ} (hj₁ : j₁ < d) (hj₂ : j₂ < d)
    (heq : m + d * a₁ + j₁ = m + d * a₂ + j₂) : a₁ = a₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : d * (a₁ + 1) ≤ d * a₂ := Nat.mul_le_mul_left d hlt
    nlinarith
  · have hle : d * (a₂ + 1) ≤ d * a₁ := Nat.mul_le_mul_left d hgt
    nlinarith

private lemma card_fiber_bipartiteLeftNeighbors_le {V' U' : Type*} [Fintype V'] [Fintype U']
    {G' : SimpleGraph (V' ⊕ U')} [DecidableRel G'.Adj] {k d r : ℕ}
    (hrd : r + 2 ≤ d)
    (hfree : ¬ HasBipartiteCopy G' (completeBipartiteGraph (Fin d) (Fin (d - r))))
    (f₁ : V' ↪ Fin k) {u : U'} (hcard : #((bipartiteLeftNeighbors G' {u}).map f₁) = d) :
    #(Finset.univ.filter fun u' : U' ↦
        (bipartiteLeftNeighbors G' {u'}).map f₁ = (bipartiteLeftNeighbors G' {u}).map f₁) ≤
      d - r - 1 := by
  by_contra hgt
  have hge : d - r ≤ #(Finset.univ.filter fun u' : U' ↦
      (bipartiteLeftNeighbors G' {u'}).map f₁ = (bipartiteLeftNeighbors G' {u}).map f₁) := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
  let X : Finset V' := bipartiteLeftNeighbors G' {u}
  have hXcard : #X = d := by simpa [X] using hcard
  let e₁ : Fin d ≃ X := (Fintype.equivFinOfCardEq (by simp [hXcard])).symm
  let e₂ : Fin (d - r) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let g₁ : Fin d ↪ V' := e₁.toEmbedding.trans (Function.Embedding.subtype _)
  let g₂ : Fin (d - r) ↪ U' := e₂.toEmbedding.trans (Function.Embedding.subtype _)
  apply hfree
  rw [hasBipartiteCopy_iff]
  refine ⟨g₁, g₂, fun i j _ ↦ ?_⟩
  have hj : (bipartiteLeftNeighbors G' {g₂ j}).map f₁ = X.map f₁ :=
    (Finset.mem_filter.mp (hSsub (e₂ j).2)).2
  have hmem_map : f₁ (g₁ i) ∈ (bipartiteLeftNeighbors G' {g₂ j}).map f₁ := by
    rw [hj]
    exact Finset.mem_map_of_mem f₁ (e₁ i).2
  have hmem : g₁ i ∈ bipartiteLeftNeighbors G' {g₂ j} := (Finset.mem_map' f₁).mp hmem_map
  exact (mem_bipartiteLeftNeighbors.mp hmem) (g₂ j) (Finset.mem_singleton_self _)

private lemma card_filter_lt_of_mem {α : Type*} {n : ℕ} (S : Finset α)
    (e : α ≃ Fin n) {x : α} (hx : x ∈ S) :
    #(S.filter fun y ↦ e y < e x) < #S := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, ?_⟩)
  intro heq
  rw [← heq] at hx
  exact lt_irrefl (e x) (Finset.mem_filter.mp hx).2

private lemma eq_of_card_filter_lt_eq {α : Type*} {n : ℕ} (S : Finset α)
    (e : α ≃ Fin n) {x₁ x₂ : α} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (hcard : #(S.filter fun y ↦ e y < e x₁) = #(S.filter fun y ↦ e y < e x₂)) :
    x₁ = x₂ := by
  by_contra hne
  have he_ne : e x₁ ≠ e x₂ := fun h ↦ hne (e.injective h)
  rcases lt_or_gt_of_ne he_ne with hlt | hgt
  · have hssub : (S.filter fun y ↦ e y < e x₁) ⊂ (S.filter fun y ↦ e y < e x₂) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hyS, hyle⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hyS, hyle.trans hlt⟩
      · have hmem : x₁ ∈ S.filter (fun y ↦ e y < e x₂) := Finset.mem_filter.mpr ⟨hx₁, hlt⟩
        rw [← heq] at hmem
        exact lt_irrefl (e x₁) (Finset.mem_filter.mp hmem).2
    exact (Finset.card_lt_card hssub).ne hcard
  · have hssub : (S.filter fun y ↦ e y < e x₂) ⊂ (S.filter fun y ↦ e y < e x₁) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨hyS, hyle⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hyS, hyle.trans hgt⟩
      · have hmem : x₂ ∈ S.filter (fun y ↦ e y < e x₁) := Finset.mem_filter.mpr ⟨hx₂, hgt⟩
        rw [← heq] at hmem
        exact lt_irrefl (e x₂) (Finset.mem_filter.mp hmem).2
    exact (Finset.card_lt_card hssub).ne hcard.symm

/-- If `r + 2 ≤ d`, `Fintype.card V' + d * Fintype.card U' ≤ k`, `G' ≤ completeBipartiteGraph V' U'`
has degree at most `d` at every vertex of `U'`, and `G'` contains no side-respecting copy of
`completeBipartiteGraph (Fin d) (Fin (d - r))`, then `hedgehogGraph k d (d - r - 1)` contains a
side-respecting induced copy of `G'`. -/
theorem hasSideRespectingInducedCopy_hedgehogGraph_of_degree_le {V' U' : Type*}
    [Fintype V'] [Fintype U'] {G' : SimpleGraph (V' ⊕ U')} [DecidableRel G'.Adj]
    {k d r : ℕ} (hrd : r + 2 ≤ d) (hk : Fintype.card V' + d * Fintype.card U' ≤ k)
    (hG' : G' ≤ completeBipartiteGraph V' U') (hdeg : ∀ u : U', G'.degree (Sum.inr u) ≤ d)
    (hfree : ¬ HasBipartiteCopy G' (completeBipartiteGraph (Fin d) (Fin (d - r)))) :
    HasSideRespectingInducedCopy (hedgehogGraph k d (d - r - 1)) G' := by
  classical
  let m : ℕ := Fintype.card V'
  let n : ℕ := Fintype.card U'
  let eV : V' ≃ Fin m := Fintype.equivFin V'
  let eU : U' ≃ Fin n := Fintype.equivFin U'
  let f₁ : V' ↪ Fin k :=
    ⟨fun v ↦ ⟨(eV v).1, by have := (eV v).2; omega⟩,
      fun v₁ v₂ h ↦ eV.injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
  have hf₁_lt : ∀ v : V', (f₁ v).1 < m := fun v ↦ (eV v).2
  let N : U' → Finset (Fin k) := fun u ↦ (bipartiteLeftNeighbors G' {u}).map f₁
  have hN_lt : ∀ {u : U'} {x : Fin k}, x ∈ N u → x.1 < m := by
    intro u x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    exact hf₁_lt v
  have hN_card_le : ∀ u : U', #(N u) ≤ d := fun u ↦ by
    rw [Finset.card_map, card_bipartiteLeftNeighbors_singleton_eq_degree hG' u]
    exact hdeg u
  let fiber : Finset (Fin k) → Finset U' := fun E ↦ Finset.univ.filter fun u' ↦ N u' = E
  let padEmb (u : U') (hlt : #(N u) < d) : Fin (d - #(N u)) ↪ Fin k :=
    ⟨fun j ↦ ⟨m + d * (eU u).1 + j.1, by
        have hj : j.1 < d := lt_of_lt_of_le j.2 (Nat.sub_le d _)
        calc
          m + d * (eU u).1 + j.1 < m + d * (eU u).1 + d := by omega
          _ = m + d * ((eU u).1 + 1) := by ring
          _ ≤ m + d * n := Nat.add_le_add_left (Nat.mul_le_mul_left d (eU u).2) m
          _ ≤ k := hk⟩,
      fun j₁ j₂ h ↦ Fin.ext (by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega)⟩
  let padSet (u : U') (hlt : #(N u) < d) : Finset (Fin k) := Finset.univ.map (padEmb u hlt)
  have hpad_ge : ∀ {u : U'} (hlt : #(N u) < d) {x : Fin k}, x ∈ padSet u hlt → m ≤ x.1 := by
    intro u hlt x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    change m ≤ m + d * (eU u).1 + j.1
    omega
  have hdisj : ∀ (u : U') (hlt : #(N u) < d), Disjoint (N u) (padSet u hlt) := fun u hlt ↦
    Finset.disjoint_left.mpr fun x hxN hxP ↦
      (not_lt_of_ge (hpad_ge hlt hxP)) (hN_lt hxN)
  have hunion_card : ∀ (u : U') (hlt : #(N u) < d), #(N u ∪ padSet u hlt) = d := fun u hlt ↦ by
    have hpad_card : #(padSet u hlt) = d - #(N u) := by simp [padSet]
    rw [Finset.card_union_of_disjoint (hdisj u hlt), hpad_card]
    omega
  let edgeOf (u : U') : {E : Finset (Fin k) // #E = d} :=
    if h : #(N u) = d then ⟨N u, h⟩
    else ⟨N u ∪ padSet u (lt_of_le_of_ne (hN_card_le u) h),
      hunion_card u (lt_of_le_of_ne (hN_card_le u) h)⟩
  let idxOf (u : U') : Fin (d - r - 1) :=
    if h : #(N u) = d then
      ⟨#((fiber (N u)).filter fun u' ↦ eU u' < eU u),
        lt_of_lt_of_le
          (card_filter_lt_of_mem (fiber (N u)) eU (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩))
          (card_fiber_bipartiteLeftNeighbors_le hrd hfree f₁ h)⟩
    else ⟨0, by omega⟩
  let g₂ : U' → {E : Finset (Fin k) // #E = d} × Fin (d - r - 1) := fun u ↦ (edgeOf u, idxOf u)
  have hg₂_inj : Function.Injective g₂ := by
    intro u₁ u₂ heq
    have hE : (edgeOf u₁).1 = (edgeOf u₂).1 := congrArg (fun p ↦ p.1.1) heq
    have hI : (idxOf u₁).1 = (idxOf u₂).1 := congrArg (fun p ↦ p.2.1) heq
    by_cases h₁ : #(N u₁) = d <;> by_cases h₂ : #(N u₂) = d
    · simp only [edgeOf, idxOf, h₁, h₂, ↓reduceDIte] at hE hI
      have hfib : fiber (N u₂) = fiber (N u₁) := congrArg fiber hE.symm
      rw [hfib] at hI
      exact eq_of_card_filter_lt_eq (fiber (N u₁)) eU
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, rfl⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, hE.symm⟩) hI
    · simp only [edgeOf, h₁, h₂, ↓reduceDIte] at hE
      have hlt₂ : #(N u₂) < d := lt_of_le_of_ne (hN_card_le u₂) h₂
      let j₀ : Fin (d - #(N u₂)) := ⟨0, by omega⟩
      have hx_pad : padEmb u₂ hlt₂ j₀ ∈ padSet u₂ hlt₂ :=
        Finset.mem_map_of_mem (padEmb u₂ hlt₂) (Finset.mem_univ j₀)
      have hx_N₁ : padEmb u₂ hlt₂ j₀ ∈ N u₁ := hE ▸ Finset.mem_union_right _ hx_pad
      exact False.elim ((not_lt_of_ge (hpad_ge hlt₂ hx_pad)) (hN_lt hx_N₁))
    · simp only [edgeOf, h₁, h₂, ↓reduceDIte] at hE
      have hlt₁ : #(N u₁) < d := lt_of_le_of_ne (hN_card_le u₁) h₁
      let j₀ : Fin (d - #(N u₁)) := ⟨0, by omega⟩
      have hx_pad : padEmb u₁ hlt₁ j₀ ∈ padSet u₁ hlt₁ :=
        Finset.mem_map_of_mem (padEmb u₁ hlt₁) (Finset.mem_univ j₀)
      have hx_N₂ : padEmb u₁ hlt₁ j₀ ∈ N u₂ := hE ▸ Finset.mem_union_right _ hx_pad
      exact False.elim ((not_lt_of_ge (hpad_ge hlt₁ hx_pad)) (hN_lt hx_N₂))
    · simp only [edgeOf, h₁, h₂, ↓reduceDIte] at hE
      have hlt₁ : #(N u₁) < d := lt_of_le_of_ne (hN_card_le u₁) h₁
      have hlt₂ : #(N u₂) < d := lt_of_le_of_ne (hN_card_le u₂) h₂
      let j₀ : Fin (d - #(N u₁)) := ⟨0, by omega⟩
      have hx_pad₁ : padEmb u₁ hlt₁ j₀ ∈ padSet u₁ hlt₁ :=
        Finset.mem_map_of_mem (padEmb u₁ hlt₁) (Finset.mem_univ j₀)
      have hx_u₂ : padEmb u₁ hlt₁ j₀ ∈ N u₂ ∪ padSet u₂ hlt₂ :=
        hE ▸ Finset.mem_union_right _ hx_pad₁
      rcases Finset.mem_union.mp hx_u₂ with hxN₂ | hxP₂
      · exact False.elim ((not_lt_of_ge (hpad_ge hlt₁ hx_pad₁)) (hN_lt hxN₂))
      · obtain ⟨j₂, _, hj₂⟩ := Finset.mem_map.mp hxP₂
        have hval : m + d * (eU u₂).1 + j₂.1 = m + d * (eU u₁).1 + 0 := congrArg Fin.val hj₂
        have heU_eq : (eU u₂).1 = (eU u₁).1 :=
          eq_of_add_mul_add_eq (lt_of_lt_of_le j₂.2 (Nat.sub_le d _)) (by omega) hval
        exact eU.injective (Fin.ext heU_eq.symm)
  rw [hasSideRespectingInducedCopy_iff]
  refine ⟨f₁, ⟨g₂, hg₂_inj⟩, fun v u ↦ ?_⟩
  rw [hedgehogGraph_adj_inl_inr]
  have hmemN : G'.Adj (Sum.inl v) (Sum.inr u) ↔ f₁ v ∈ N u := by
    simp [N]
  rw [hmemN]
  change f₁ v ∈ N u ↔ f₁ v ∈ (edgeOf u).1
  dsimp only [edgeOf]
  split_ifs with h
  · rfl
  · rw [Finset.mem_union]
    refine ⟨Or.inl, fun hmem ↦ hmem.elim id fun hxP ↦ ?_⟩
    exact False.elim
      ((not_lt_of_ge (hpad_ge (lt_of_le_of_ne (hN_card_le u) h) hxP)) (hf₁_lt v))

/-- If `r + 2 ≤ d` and `G' ≤ completeBipartiteGraph V' U'` is a finite bipartite graph in which
every vertex of `U'` has degree at most `d` and there is no side-respecting copy of
`completeBipartiteGraph (Fin d) (Fin (d - r))`, then there exists `k₀ ≥ d` such that for all
`k ≥ k₀`, both `hedgehogGraph k d (d - r - 1)` and `augmentedHedgehogGraph k d r` contain
side-respecting induced copies of `G'` as well as induced copies of `G'` with `V'` mapped into
their left parts. -/
theorem exists_hedgehog_and_augmentedHedgehog_inducedCopy_of_degree_le {V' U' : Type*}
    [Fintype V'] [Fintype U'] {G' : SimpleGraph (V' ⊕ U')} [DecidableRel G'.Adj]
    {d r : ℕ} (hrd : r + 2 ≤ d) (hG' : G' ≤ completeBipartiteGraph V' U')
    (hdeg : ∀ u : U', G'.degree (Sum.inr u) ≤ d)
    (hfree : ¬ HasBipartiteCopy G' (completeBipartiteGraph (Fin d) (Fin (d - r)))) :
    ∃ k₀ : ℕ, d ≤ k₀ ∧ ∀ k ≥ k₀,
      HasSideRespectingInducedCopy (hedgehogGraph k d (d - r - 1)) G' ∧
      HasSideRespectingInducedCopy (augmentedHedgehogGraph k d r) G' ∧
      HasInducedCopyWithBodyInLeft (hedgehogGraph k d (d - r - 1)) G' ∧
      HasInducedCopyWithBodyInLeft (augmentedHedgehogGraph k d r) G' := by
  refine ⟨max d (Fintype.card V' + d * Fintype.card U'), le_max_left _ _, fun k hk ↦ ?_⟩
  have hH : HasSideRespectingInducedCopy (hedgehogGraph k d (d - r - 1)) G' :=
    hasSideRespectingInducedCopy_hedgehogGraph_of_degree_le hrd
      ((le_max_right _ _).trans hk) hG' hdeg hfree
  have hW : HasSideRespectingInducedCopy (augmentedHedgehogGraph k d r) G' :=
    (hasSideRespectingInducedCopy_hedgehogGraph_augmentedHedgehogGraph k d r).trans hH
  exact ⟨hH, hW,
    hH.hasInducedCopyWithBodyInLeft (hedgehogGraph_le_completeBipartiteGraph k d (d - r - 1)) hG',
    hW.hasInducedCopyWithBodyInLeft (augmentedHedgehogGraph_le_completeBipartiteGraph k d r) hG'⟩

end BoundedDegreeEmbedding

/-! ### 2. Powerset incidence graphs inside augmented hedgehogs -/

section PowersetIncidenceEmbedding

private lemma card_le_of_ne_univ {d : ℕ} {S : Finset (Fin (d + 1))} (hS : S ≠ Finset.univ) :
    #S ≤ d := by
  have hlt : #S < #(Finset.univ : Finset (Fin (d + 1))) :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  omega

/-- For `3 ≤ d` and `(d + 1) + d * 2 ^ (d + 1) ≤ k`, the augmented hedgehog
`augmentedHedgehogGraph k d (d - 2)` contains a side-respecting induced copy of
`powersetIncidenceGraph (d + 1)`. -/
theorem hasSideRespectingInducedCopy_augmentedHedgehogGraph_powersetIncidenceGraph
    {k d : ℕ} (hd : 3 ≤ d) (hk : (d + 1) + d * 2 ^ (d + 1) ≤ k) :
    HasSideRespectingInducedCopy (augmentedHedgehogGraph k d (d - 2))
      (powersetIncidenceGraph (d + 1)) := by
  let A' : Finset (Fin (d + 1)) := Finset.univ
  let B' : Finset (Finset (Fin (d + 1))) := Finset.univ.erase Finset.univ
  let G' : SimpleGraph (A' ⊕ B') := bipartiteSubgraph (powersetIncidenceGraph (d + 1)) A' B'
  have hG' : G' ≤ completeBipartiteGraph A' B' :=
    bipartiteSubgraph_le_completeBipartiteGraph _ A' B'
  have hk' : Fintype.card A' + d * Fintype.card B' ≤ k := by
    have hA : Fintype.card A' = d + 1 := by simp [A']
    have hB : Fintype.card B' ≤ 2 ^ (d + 1) := by
      calc
        Fintype.card B' ≤ Fintype.card (Finset (Fin (d + 1))) :=
          Fintype.card_subtype_le _
        _ = 2 ^ (d + 1) := by rw [Fintype.card_finset, Fintype.card_fin]
    calc
      Fintype.card A' + d * Fintype.card B'
        ≤ (d + 1) + d * 2 ^ (d + 1) := Nat.add_le_add (le_of_eq hA) (Nat.mul_le_mul_left d hB)
      _ ≤ k := hk
  have hdeg : ∀ u : B', G'.degree (Sum.inr u) ≤ d := fun u ↦ by
    rw [← card_bipartiteLeftNeighbors_singleton_eq_degree hG' u]
    have hsub : (bipartiteLeftNeighbors G' {u}).map (Function.Embedding.subtype _) ⊆ u.1 := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
      exact (mem_bipartiteLeftNeighbors.mp ha) u (Finset.mem_singleton_self u)
    calc
      #(bipartiteLeftNeighbors G' {u})
        = #((bipartiteLeftNeighbors G' {u}).map (Function.Embedding.subtype _)) :=
          (Finset.card_map _).symm
      _ ≤ #u.1 := Finset.card_le_card hsub
      _ ≤ d := card_le_of_ne_univ (Finset.mem_erase.mp u.2).1
  have hfree : ¬ HasBipartiteCopy G' (completeBipartiteGraph (Fin d) (Fin (d - (d - 2)))) := by
    rw [hasBipartiteCopy_iff]
    rintro ⟨g₁, g₂, hadj⟩
    let i₀ : Fin (d - (d - 2)) := ⟨0, by omega⟩
    let i₁ : Fin (d - (d - 2)) := ⟨1, by omega⟩
    have hi_ne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    let X : Finset (Fin (d + 1)) := Finset.univ.map (g₁.trans (Function.Embedding.subtype _))
    have hXcard : #X = d := by simp [X]
    have hX_eq : ∀ i : Fin (d - (d - 2)), X = (g₂ i).1 := fun i ↦ by
      have hsub : X ⊆ (g₂ i).1 := by
        intro v hv
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
        exact hadj j i (by simp)
      exact Finset.eq_of_subset_of_card_le hsub
        (by rw [hXcard]; exact card_le_of_ne_univ (Finset.mem_erase.mp (g₂ i).2).1)
    have hS_eq : (g₂ i₀).1 = (g₂ i₁).1 := (hX_eq i₀).symm.trans (hX_eq i₁)
    exact hi_ne (g₂.injective (Subtype.ext hS_eq))
  obtain ⟨f₁', f₂', hf'⟩ := hasSideRespectingInducedCopy_hedgehogGraph_of_degree_le
    (r := d - 2) (by omega) hk' hG' hdeg hfree
  let F₁ : Fin (d + 1) ↪ Fin k :=
    ⟨fun v ↦ f₁' ⟨v, Finset.mem_univ v⟩,
      fun v₁ v₂ h ↦ congrArg Subtype.val (f₁'.injective h)⟩
  let g₂ : Finset (Fin (d + 1)) →
      ({E : Finset (Fin k) // #E = d} × Fin (d - (d - 2) - 1)) ⊕ Fin (d - 2) := fun S ↦
    if hS : S = Finset.univ then Sum.inr ⟨0, by omega⟩
    else Sum.inl (f₂' ⟨S, Finset.mem_erase.mpr ⟨hS, Finset.mem_univ S⟩⟩)
  have hg₂_inj : Function.Injective g₂ := by
    intro S₁ S₂ heq
    dsimp only [g₂] at heq
    by_cases h₁ : S₁ = Finset.univ <;> by_cases h₂ : S₂ = Finset.univ
    · exact h₁.trans h₂.symm
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      exact False.elim (Sum.inr_ne_inl heq)
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      exact False.elim (Sum.inl_ne_inr heq)
    · simp only [h₁, h₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (f₂'.injective (Sum.inl.inj heq))
  rw [hasSideRespectingInducedCopy_iff]
  refine ⟨F₁, ⟨g₂, hg₂_inj⟩, fun v S ↦ ?_⟩
  dsimp only [F₁, g₂, Function.Embedding.coeFn_mk]
  by_cases hS : S = Finset.univ
  · subst hS
    simp
  · simp only [hS, ↓reduceDIte, powersetIncidenceGraph_adj_inl_inr,
      augmentedHedgehogGraph_adj_inl_inr_inl]
    exact hf' ⟨v, Finset.mem_univ v⟩ ⟨S, Finset.mem_erase.mpr ⟨hS, Finset.mem_univ S⟩⟩

/-- For `3 ≤ d`, there exists `k₀ ≥ d` such that for all `k ≥ k₀`, the augmented hedgehog
`augmentedHedgehogGraph k d (d - 2)` contains both a side-respecting induced copy and an induced
copy with left part inside `Fin k` of `powersetIncidenceGraph (d + 1)`. -/
theorem exists_augmentedHedgehog_inducedCopy_powersetIncidenceGraph {d : ℕ} (hd : 3 ≤ d) :
    ∃ k₀ : ℕ, d ≤ k₀ ∧ ∀ k ≥ k₀,
      HasSideRespectingInducedCopy (augmentedHedgehogGraph k d (d - 2))
        (powersetIncidenceGraph (d + 1)) ∧
      HasInducedCopyWithBodyInLeft (augmentedHedgehogGraph k d (d - 2))
        (powersetIncidenceGraph (d + 1)) := by
  refine ⟨(d + 1) + d * 2 ^ (d + 1), by omega, fun k hk ↦ ?_⟩
  have hside := hasSideRespectingInducedCopy_augmentedHedgehogGraph_powersetIncidenceGraph hd hk
  exact ⟨hside, hside.hasInducedCopyWithBodyInLeft
    (augmentedHedgehogGraph_le_completeBipartiteGraph k d (d - 2))
    (powersetIncidenceGraph_le_completeBipartiteGraph (d + 1))⟩

end PowersetIncidenceEmbedding

/-! ### 3. Codegree criterion for induced hedgehogs -/

section CodegreeHedgehog

private lemma mem_goodRightNeighbors_iff_adj {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {G : SimpleGraph (V ⊕ U)} [DecidableRel G.Adj]
    {X : Finset V} {u : U}
    (hu : u ∈ bipartiteRightNeighbors G X \
      (Finset.univ \ X).biUnion
        (fun y ↦ bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X))
    (v : V) : v ∈ X ↔ G.Adj (Sum.inl v) (Sum.inr u) := by
  obtain ⟨huX, hubad⟩ := Finset.mem_sdiff.mp hu
  refine ⟨fun hv ↦ (mem_bipartiteRightNeighbors.mp huX) v hv, fun hadj ↦ ?_⟩
  by_contra hv
  apply hubad
  refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, ?_⟩
  exact Finset.mem_inter.mpr
    ⟨mem_bipartiteRightNeighbors.mpr fun w hw ↦ by rwa [Finset.mem_singleton.mp hw], huX⟩

/-- Let `G` be a simple graph on `V ⊕ U` with `Fintype.card V = k`. If every `d`-element subset
`X` of `V` satisfies `s ≤ #(bipartiteRightNeighbors G X)` and every `y ∉ X` satisfies
`(k - d) * #(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) ≤
#(bipartiteRightNeighbors G X) - s`, then `G` contains a side-respecting induced copy of
`hedgehogGraph k d s`. -/
theorem hasSideRespectingInducedCopy_hedgehogGraph_of_commonNeighbors_mul_le {V U : Type*}
    [Fintype V] [Fintype U] [DecidableEq U] {G : SimpleGraph (V ⊕ U)} [DecidableRel G.Adj]
    {s k d : ℕ} (hk : Fintype.card V = k)
    (hcard : ∀ X : Finset V, #X = d → s ≤ #(bipartiteRightNeighbors G X))
    (hmul : ∀ (X : Finset V) (y : V), #X = d → y ∉ X →
      (k - d) * #(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) ≤
        #(bipartiteRightNeighbors G X) - s) :
    HasSideRespectingInducedCopy G (hedgehogGraph k d s) := by
  classical
  let eV : Fin k ≃ V := (Fintype.equivFinOfCardEq hk).symm
  let f₁ : Fin k ↪ V := eV.toEmbedding
  let bad (X : Finset V) : Finset U :=
    (Finset.univ \ X).biUnion fun y ↦ bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X
  let good (X : Finset V) : Finset U := bipartiteRightNeighbors G X \ bad X
  have hgood_card : ∀ {X : Finset V}, #X = d → s ≤ #(good X) := by
    intro X hX
    have hbad_sub : bad X ⊆ bipartiteRightNeighbors G X :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
    have hsdiff_good : #(good X) = #(bipartiteRightNeighbors G X) - #(bad X) :=
      Finset.card_sdiff_of_subset hbad_sub
    have hsdiff_V : #(Finset.univ \ X) = k - d := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hk, hX]
    have hs_le : s ≤ #(bipartiteRightNeighbors G X) := hcard X hX
    have hbad_le : #(bad X) ≤ #(bipartiteRightNeighbors G X) - s := by
      by_cases hkd : k - d = 0
      · have hempty : Finset.univ \ X = ∅ := Finset.card_eq_zero.mp (hsdiff_V.trans hkd)
        have hbad_empty : bad X = ∅ := by simp [bad, hempty]
        rw [hbad_empty, Finset.card_empty]
        exact Nat.zero_le _
      · have hmul_bad :
            (k - d) * #(bad X) ≤ (k - d) * (#(bipartiteRightNeighbors G X) - s) :=
          calc
            (k - d) * #(bad X)
              ≤ (k - d) * ∑ y ∈ Finset.univ \ X,
                  #(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) :=
                Nat.mul_le_mul_left _ Finset.card_biUnion_le
            _ = ∑ y ∈ Finset.univ \ X,
                  (k - d) * #(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) :=
                Finset.mul_sum ..
            _ ≤ ∑ _y ∈ Finset.univ \ X, (#(bipartiteRightNeighbors G X) - s) :=
                Finset.sum_le_sum fun y hy ↦ hmul X y hX (Finset.mem_sdiff.mp hy).2
            _ = (k - d) * (#(bipartiteRightNeighbors G X) - s) := by
                rw [Finset.sum_const, hsdiff_V, smul_eq_mul]
        exact Nat.le_of_mul_le_mul_left hmul_bad (Nat.pos_of_ne_zero hkd)
    omega
  let embGood (E : {E : Finset (Fin k) // #E = d}) : Fin s ↪ good (E.1.map f₁) := by
    let eG : good (E.1.map f₁) ≃ Fin #(good (E.1.map f₁)) :=
      Fintype.equivFinOfCardEq (Fintype.card_coe (good (E.1.map f₁)))
    have hge : s ≤ #(good (E.1.map f₁)) := hgood_card (by rw [Finset.card_map, E.2])
    exact ⟨fun i ↦ eG.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩, fun i₁ i₂ h ↦ by
      have hv := congrArg Fin.val (eG.symm.injective h)
      exact Fin.ext hv⟩
  let g₂ : ({E : Finset (Fin k) // #E = d} × Fin s) → U := fun p ↦ (embGood p.1 p.2).1
  have hg₂_inj : Function.Injective g₂ := by
    rintro ⟨E₁, i₁⟩ ⟨E₂, i₂⟩ heq
    have hu₁ : g₂ (E₁, i₁) ∈ good (E₁.1.map f₁) := (embGood E₁ i₁).2
    have hu₂ : g₂ (E₁, i₁) ∈ good (E₂.1.map f₁) := heq ▸ (embGood E₂ i₂).2
    have hmap_eq : E₁.1.map f₁ = E₂.1.map f₁ := by
      ext w
      exact (mem_goodRightNeighbors_iff_adj hu₁ w).trans
        (mem_goodRightNeighbors_iff_adj hu₂ w).symm
    have hE : E₁ = E₂ := Subtype.ext (Finset.map_injective f₁ hmap_eq)
    subst hE
    have hi : i₁ = i₂ := (embGood E₁).injective (Subtype.ext heq)
    rw [hi]
  rw [hasSideRespectingInducedCopy_iff]
  refine ⟨f₁, ⟨g₂, hg₂_inj⟩, fun v p ↦ ?_⟩
  dsimp only [Function.Embedding.coeFn_mk]
  rw [hedgehogGraph_adj_inl_inr]
  have hu : g₂ p ∈ good (p.1.1.map f₁) := (embGood p.1 p.2).2
  rw [← mem_goodRightNeighbors_iff_adj hu (f₁ v), Finset.mem_map' f₁]

/-- If `d < k`, `G ≤ completeBipartiteGraph V U` has `Fintype.card V = k`, and every `d`-element
subset `X` of `V` and every `y ∉ X` satisfy
`(#(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℝ) <
((#(bipartiteRightNeighbors G X) : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))`, then `G` contains an
induced copy of `hedgehogGraph k d s` with left part mapped into `V`. -/
theorem hasInducedCopyWithBodyInLeft_hedgehogGraph_of_commonNeighbors_lt {V U : Type*}
    [Fintype V] [Fintype U] [DecidableEq U] {G : SimpleGraph (V ⊕ U)} [DecidableRel G.Adj]
    {s k d : ℕ} (hdk : d < k) (hk : Fintype.card V = k)
    (hG : G ≤ completeBipartiteGraph V U)
    (hlt : ∀ (X : Finset V) (y : V), #X = d → y ∉ X →
      (#(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℝ) <
        ((#(bipartiteRightNeighbors G X) : ℝ) - (s : ℝ)) / ((k : ℝ) - (d : ℝ))) :
    HasInducedCopyWithBodyInLeft G (hedgehogGraph k d s) := by
  have hkd_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hdk)
  have hlt_mul : ∀ (X : Finset V) (y : V), #X = d → y ∉ X →
      (((k - d) * #(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℕ) : ℝ) <
        (#(bipartiteRightNeighbors G X) : ℝ) - (s : ℝ) := by
    intro X y hX hy
    have hmulR := (lt_div_iff₀ hkd_pos).mp (hlt X y hX hy)
    rw [Nat.cast_mul, Nat.cast_sub hdk.le]
    linarith
  have hcard : ∀ X : Finset V, #X = d → s ≤ #(bipartiteRightNeighbors G X) := by
    classical
    intro X hX
    have hsdiff_pos : 0 < #(Finset.univ \ X) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hk, hX]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hsdiff_pos
    have hnonneg :
        (0 : ℝ) ≤
          (((k - d) * #(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hlt_s : (s : ℝ) < (#(bipartiteRightNeighbors G X) : ℝ) := by
      linarith [hlt_mul X y hX (Finset.mem_sdiff.mp hy).2]
    exact (Nat.cast_lt.mp hlt_s).le
  have hmul : ∀ (X : Finset V) (y : V), #X = d → y ∉ X →
      (k - d) * #(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) ≤
        #(bipartiteRightNeighbors G X) - s := by
    intro X y hX hy
    have hlt_nat :
        (((k - d) * #(bipartiteRightNeighbors G {y} ∩ bipartiteRightNeighbors G X) : ℕ) : ℝ) <
          ((#(bipartiteRightNeighbors G X) - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hcard X hX)]
      exact hlt_mul X y hX hy
    exact (Nat.cast_lt.mp hlt_nat).le
  exact (hasSideRespectingInducedCopy_hedgehogGraph_of_commonNeighbors_mul_le hk hcard hmul
    |>.hasInducedCopyWithBodyInLeft hG (hedgehogGraph_le_completeBipartiteGraph k d s))

/-- Non-vacuity witness for the codegree criterion: on the 9-vertex, 12-edge hedgehog
`hedgehogGraph 3 2 2`, every `2`-subset `X` of `Fin 3` has `#(bipartiteRightNeighbors _ X) = 2` and
disjoint neighborhoods from `y ∉ X`, so
`hasInducedCopyWithBodyInLeft_hedgehogGraph_of_commonNeighbors_lt` yields an induced copy of
`hedgehogGraph 3 2 1` with body in `Fin 3`. -/
theorem hasInducedCopyWithBodyInLeft_hedgehogGraph_three_two_one :
    HasInducedCopyWithBodyInLeft (hedgehogGraph 3 2 2) (hedgehogGraph 3 2 1) := by
  refine hasInducedCopyWithBodyInLeft_hedgehogGraph_of_commonNeighbors_lt (by omega)
    (Fintype.card_fin 3) (hedgehogGraph_le_completeBipartiteGraph 3 2 2) ?_
  intro X y hX hy
  have hinter :
      bipartiteRightNeighbors (hedgehogGraph 3 2 2) {y} ∩
        bipartiteRightNeighbors (hedgehogGraph 3 2 2) X = ∅ := by
    ext p
    simp only [Finset.mem_inter, mem_bipartiteRightNeighbors, Finset.mem_singleton, forall_eq,
      hedgehogGraph_adj_inl_inr, Finset.notMem_empty, iff_false, not_and]
    intro hyp hXp
    have hsub : X ⊆ p.1.1 := fun x hx ↦ hXp x hx
    have heq : X = p.1.1 := Finset.eq_of_subset_of_card_le hsub (by rw [p.1.2, hX])
    exact hy (heq ▸ hyp)
  have hNX : #(bipartiteRightNeighbors (hedgehogGraph 3 2 2) X) = 2 := by
    let p₀ : {E : Finset (Fin 3) // #E = 2} × Fin 2 := (⟨X, hX⟩, 0)
    let p₁ : {E : Finset (Fin 3) // #E = 2} × Fin 2 := (⟨X, hX⟩, 1)
    have hp_ne : p₀ ≠ p₁ := fun h ↦ by simpa [p₀, p₁] using congrArg Prod.snd h
    have hset : bipartiteRightNeighbors (hedgehogGraph 3 2 2) X = {p₀, p₁} := by
      ext ⟨⟨E, hE⟩, i⟩
      simp only [mem_bipartiteRightNeighbors, hedgehogGraph_adj_inl_inr, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hsub ↦ ?_, fun hmem x hx ↦ ?_⟩
      · have hXE : X = E := Finset.eq_of_subset_of_card_le hsub (by rw [hE, hX])
        subst hXE
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hmem with h₀ | h₁
        · have hEX : E = X := congrArg (fun q ↦ q.1.1) h₀
          exact hEX ▸ hx
        · have hEX : E = X := congrArg (fun q ↦ q.1.1) h₁
          exact hEX ▸ hx
    rw [hset, Finset.card_pair hp_ne]
  rw [hinter, Finset.card_empty, hNX]
  norm_num

end CodegreeHedgehog

end Papers.arxiv_2401_11296
