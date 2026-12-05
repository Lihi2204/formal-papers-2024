module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang
   Zhou, "Piercing Independent Sets in Graphs without Large Induced Matching", arXiv:2403.19737,
   https://arxiv.org/abs/2403.19737, DOI: https://doi.org/10.37236/13469. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.FractionalTransversal
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Maximum-Independent-Set Piercing Sets and Transversal Number

This module defines the maximum-independent-set piercing (hitting) predicate and piercing number
`h(G)` for finite simple graphs `G : SimpleGraph V` on canonical Mathlib
`SimpleGraph.IsMaximumIndepSet` and `SimpleGraph.indepSetFinset`, and bridges them to the
`Finset`-hypergraph transversal API in `PaperLib.Combinatorics.SetFamily.FractionalTransversal`.

1. **Piercing sets (`Papers.arxiv_2403_19737.IsMaxIndepPiercingSet`)**: subsets `T : Finset V`
   intersecting every maximum independent set of `G`, upward closure under supersets, the
   `Finset.univ` witness when `[Nonempty V]`, the empty-vertex-type obstruction, and isomorphism
   invariance under `G ≃g H`.
2. **Extended piercing number (`Papers.arxiv_2403_19737.maxIndepPiercingENum`)**: the `ℕ∞`-valued
   minimum cardinality of a maximum-independent-set piercing set (`⊤` when `V` is empty) and
   isomorphism invariance.
3. **Natural piercing number (`Papers.arxiv_2403_19737.maxIndepPiercingNum`)**: the `ℕ`-valued
   piercing number `h(G)`, attainment on nonempty finite graphs, equality with
   `maxIndepPiercingENum`, lower and upper bounds `1 ≤ maxIndepPiercingNum G ≤ Fintype.card V`,
   isomorphism invariance, and exact values on `⊥` (`1`) and `⊤` (`Fintype.card V`).
4. **Set-system bridge (`Papers.arxiv_2403_19737.maxIndepFinsets`)**: the finite family of all
   maximum independent sets of `G`, identifying `(maxIndepFinsets G).IsTransversal`,
   `(maxIndepFinsets G).transversalENum`, and `(maxIndepFinsets G).transversalNatNum` with
   `IsMaxIndepPiercingSet G`, `maxIndepPiercingENum G`, and `maxIndepPiercingNum G`.

## Main declarations

- `Papers.arxiv_2403_19737.IsMaxIndepPiercingSet`,
  `Papers.arxiv_2403_19737.isMaxIndepPiercingSet_def`,
  `Papers.arxiv_2403_19737.isMaxIndepPiercingSet_iff`,
  `Papers.arxiv_2403_19737.isMaxIndepPiercingSet_iff_not_disjoint`,
  `Papers.arxiv_2403_19737.isMaxIndepPiercingSet_iff_inter_nonempty`,
  `Papers.arxiv_2403_19737.IsMaxIndepPiercingSet.superset`,
  `Papers.arxiv_2403_19737.isMaxIndepPiercingSet_univ`,
  `Papers.arxiv_2403_19737.not_isMaxIndepPiercingSet_of_isEmpty`,
  `Papers.arxiv_2403_19737.isMaxIndepPiercingSet_map_iff`.
- `Papers.arxiv_2403_19737.maxIndepPiercingENum`,
  `Papers.arxiv_2403_19737.maxIndepPiercingENum_def`,
  `Papers.arxiv_2403_19737.IsMaxIndepPiercingSet.maxIndepPiercingENum_le_card`,
  `Papers.arxiv_2403_19737.maxIndepPiercingENum_of_isEmpty`,
  `Papers.arxiv_2403_19737.maxIndepPiercingENum_congr`.
- `Papers.arxiv_2403_19737.maxIndepPiercingNum`,
  `Papers.arxiv_2403_19737.maxIndepPiercingNum_def`,
  `Papers.arxiv_2403_19737.IsMaxIndepPiercingSet.maxIndepPiercingNum_le_card`,
  `Papers.arxiv_2403_19737.exists_isMaxIndepPiercingSet_card_eq`,
  `Papers.arxiv_2403_19737.maxIndepPiercingENum_eq_coe_maxIndepPiercingNum`,
  `Papers.arxiv_2403_19737.one_le_maxIndepPiercingNum`,
  `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_card`,
  `Papers.arxiv_2403_19737.maxIndepPiercingNum_congr`,
  `Papers.arxiv_2403_19737.maxIndepPiercingNum_bot`,
  `Papers.arxiv_2403_19737.maxIndepPiercingNum_top`.
- `Papers.arxiv_2403_19737.maxIndepFinsets`,
  `Papers.arxiv_2403_19737.maxIndepFinsets_def`,
  `Papers.arxiv_2403_19737.mem_maxIndepFinsets_iff`,
  `Papers.arxiv_2403_19737.maxIndepFinsets_nonempty`,
  `Papers.arxiv_2403_19737.card_eq_indepNum_of_mem_maxIndepFinsets`,
  `Papers.arxiv_2403_19737.nonempty_of_mem_maxIndepFinsets`,
  `Papers.arxiv_2403_19737.isTransversal_maxIndepFinsets_iff`,
  `Papers.arxiv_2403_19737.transversalENum_maxIndepFinsets`,
  `Papers.arxiv_2403_19737.transversalNatNum_maxIndepFinsets`.

## Source correspondence

Corresponds to `main.tex` (Introduction and Section 2, "The proof"):
- `Papers.arxiv_2403_19737.maxIndepPiercingNum` formalizes the graph piercing number $h(G)$
  ("the smallest size of a subset of $V(G)$ intersecting every maximum independent set of $G$").
- `Papers.arxiv_2403_19737.maxIndepFinsets` formalizes the set system
  $\mathcal{F} \subseteq 2^{V(G)}$ consisting of all maximum independent sets of $G$, and
  `Papers.arxiv_2403_19737.transversalNatNum_maxIndepFinsets` gives $h(G) = \tau(\mathcal{F})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_19737

open SimpleGraph

/-! ### 1. Maximum-Independent-Set Piercing Sets -/

section IsMaxIndepPiercingSet

variable {V : Type*} [Finite V]

/-- A subset `T : Finset V` is a *maximum-independent-set piercing set* of `G : SimpleGraph V`
if `T` intersects every maximum independent set `I : Finset V` of `G`. -/
def IsMaxIndepPiercingSet (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v : V, v ∈ T ∧ v ∈ I

/-- Definitional unfolding of `Papers.arxiv_2403_19737.IsMaxIndepPiercingSet`. -/
lemma isMaxIndepPiercingSet_def (G : SimpleGraph V) (T : Finset V) :
    IsMaxIndepPiercingSet G T =
      ∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v : V, v ∈ T ∧ v ∈ I := by
  rfl

/-- Logical characterization of `Papers.arxiv_2403_19737.IsMaxIndepPiercingSet`. -/
@[simp, grind =]
theorem isMaxIndepPiercingSet_iff {G : SimpleGraph V} {T : Finset V} :
    IsMaxIndepPiercingSet G T ↔
      ∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v : V, v ∈ T ∧ v ∈ I := by
  rfl

/-- Characterization of `Papers.arxiv_2403_19737.IsMaxIndepPiercingSet` in terms of
non-disjointness with every maximum independent set. -/
theorem isMaxIndepPiercingSet_iff_not_disjoint {G : SimpleGraph V} {T : Finset V} :
    IsMaxIndepPiercingSet G T ↔ ∀ I : Finset V, G.IsMaximumIndepSet I → ¬ Disjoint T I := by
  simp only [isMaxIndepPiercingSet_iff, Finset.not_disjoint_iff]

/-- Characterization of `Papers.arxiv_2403_19737.IsMaxIndepPiercingSet` via nonempty intersection
with every maximum independent set. -/
theorem isMaxIndepPiercingSet_iff_inter_nonempty [DecidableEq V] {G : SimpleGraph V}
    {T : Finset V} :
    IsMaxIndepPiercingSet G T ↔ ∀ I : Finset V, G.IsMaximumIndepSet I → (T ∩ I).Nonempty := by
  simp only [isMaxIndepPiercingSet_iff, Finset.Nonempty, Finset.mem_inter]

/-- Any superset of a maximum-independent-set piercing set of `G` also pierces every maximum
independent set of `G`. -/
theorem IsMaxIndepPiercingSet.superset {G : SimpleGraph V} {T T' : Finset V}
    (hT : IsMaxIndepPiercingSet G T) (hsub : T ⊆ T') : IsMaxIndepPiercingSet G T' := by
  intro I hI
  obtain ⟨v, hvT, hvI⟩ := hT I hI
  exact ⟨v, hsub hvT, hvI⟩

end IsMaxIndepPiercingSet

section IsMaxIndepPiercingSetEdgeCases

/-- On a nonempty finite vertex type, `Finset.univ` pierces every maximum independent set of `G`. -/
theorem isMaxIndepPiercingSet_univ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    IsMaxIndepPiercingSet G Finset.univ := by
  intro I hI
  let v₀ : V := Classical.arbitrary V
  have hind : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
    simp
  have hcard : 1 ≤ I.card := by
    simpa using hI.maximum {v₀} hind
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  exact ⟨v, Finset.mem_univ v, hv⟩

/-- On an empty vertex type, no `T : Finset V` pierces every maximum independent set of `G`,
because `∅` is a maximum independent set. -/
theorem not_isMaxIndepPiercingSet_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V)
    (T : Finset V) : ¬ IsMaxIndepPiercingSet G T := by
  intro hT
  have hmax : G.IsMaximumIndepSet ∅ := by
    refine ⟨by simp, fun t _ ↦ ?_⟩
    simp [t.eq_empty_of_isEmpty]
  obtain ⟨v, _⟩ := hT ∅ hmax
  exact isEmptyElim v

end IsMaxIndepPiercingSetEdgeCases

section Iso

private lemma isIndepSet_map_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {I : Finset V} :
    H.IsIndepSet ((I.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔ G.IsIndepSet (I : Set V) := by
  simp only [isIndepSet_iff, Finset.coe_map, Set.Pairwise]
  constructor
  · intro h u hu v hv huv
    have heu : e u ∈ e '' (I : Set V) := ⟨u, hu, rfl⟩
    have hev : e v ∈ e '' (I : Set V) := ⟨v, hv, rfl⟩
    have hne : e u ≠ e v := fun heq ↦ huv (e.injective heq)
    simpa [e.map_adj_iff] using h heu hev hne
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have hne : u ≠ v := fun heq ↦ huv (congrArg e heq)
    simpa [e.map_adj_iff] using h hu hv hne

private lemma isMaximumIndepSet_map {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) : H.IsMaximumIndepSet (I.map e.toEquiv.toEmbedding) := by
  refine ⟨(isIndepSet_map_iff e).mpr hI.isIndepSet, fun J hJ ↦ ?_⟩
  have hJ' : G.IsIndepSet ((J.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
    have hback : (J.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = J := by
      ext w
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨v, ⟨w', hw', hww'⟩, rfl⟩
        simpa [← hww'] using hw'
      · intro hw
        exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
    rw [← hback] at hJ
    exact (isIndepSet_map_iff e).mp hJ
  have hle := hI.maximum (J.map e.symm.toEquiv.toEmbedding) hJ'
  simpa using hle

/-- Graph isomorphisms preserve maximum-independent-set piercing sets under `Finset.map`. -/
theorem isMaxIndepPiercingSet_map_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {T : Finset V} :
    IsMaxIndepPiercingSet G T ↔ IsMaxIndepPiercingSet H (T.map e.toEquiv.toEmbedding) := by
  constructor
  · intro hT J hJ
    have hJ' : G.IsMaximumIndepSet (J.map e.symm.toEquiv.toEmbedding) :=
      isMaximumIndepSet_map e.symm hJ
    obtain ⟨v, hvT, hvJ⟩ := hT (J.map e.symm.toEquiv.toEmbedding) hJ'
    rw [Finset.mem_map] at hvJ
    obtain ⟨w, hwJ, hwv⟩ := hvJ
    refine ⟨e v, Finset.mem_map.mpr ⟨v, hvT, rfl⟩, ?_⟩
    have hwev : w = e v := by
      have hsym : e.symm w = v := hwv
      simp [← hsym]
    exact hwev ▸ hwJ
  · intro hT I hI
    have hI' : H.IsMaximumIndepSet (I.map e.toEquiv.toEmbedding) := isMaximumIndepSet_map e hI
    obtain ⟨w, hwT, hwI⟩ := hT (I.map e.toEquiv.toEmbedding) hI'
    rw [Finset.mem_map] at hwT hwI
    obtain ⟨v₁, hv₁T, hv₁w⟩ := hwT
    obtain ⟨v₂, hv₂I, hv₂w⟩ := hwI
    have hv : v₁ = v₂ := e.injective (hv₁w.trans hv₂w.symm)
    exact ⟨v₁, hv₁T, hv ▸ hv₂I⟩

end Iso

/-! ### 2. Extended Piercing Number `maxIndepPiercingENum` -/

section MaxIndepPiercingENum

variable {V : Type*} [Finite V]

/-- The extended maximum-independent-set piercing number `h∞(G) : ℕ∞` of `G : SimpleGraph V`:
the infimum of `(T.card : ℕ∞)` over all maximum-independent-set piercing sets `T : Finset V` of
`G` (`⊤` when `V` is empty). -/
noncomputable def maxIndepPiercingENum (G : SimpleGraph V) : ℕ∞ :=
  sInf ((fun T : Finset V ↦ (T.card : ℕ∞)) '' {T : Finset V | IsMaxIndepPiercingSet G T})

/-- Definitional unfolding of `Papers.arxiv_2403_19737.maxIndepPiercingENum`. -/
lemma maxIndepPiercingENum_def (G : SimpleGraph V) :
    maxIndepPiercingENum G =
      sInf ((fun T : Finset V ↦ (T.card : ℕ∞)) '' {T : Finset V | IsMaxIndepPiercingSet G T}) := by
  rfl

/-- Every maximum-independent-set piercing set `T` of `G` satisfies
`maxIndepPiercingENum G ≤ T.card`. -/
theorem IsMaxIndepPiercingSet.maxIndepPiercingENum_le_card {G : SimpleGraph V} {T : Finset V}
    (hT : IsMaxIndepPiercingSet G T) : maxIndepPiercingENum G ≤ (T.card : ℕ∞) := by
  exact sInf_le ⟨T, hT, rfl⟩

end MaxIndepPiercingENum

/-- On an empty vertex type, no maximum-independent-set piercing set exists so
`maxIndepPiercingENum G = ⊤`. -/
@[simp]
theorem maxIndepPiercingENum_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    maxIndepPiercingENum G = ⊤ := by
  rw [maxIndepPiercingENum_def]
  have himg : ((fun T : Finset V ↦ (T.card : ℕ∞)) ''
      {T : Finset V | IsMaxIndepPiercingSet G T}) = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro T hT _
    exact not_isMaxIndepPiercingSet_of_isEmpty G T hT
  rw [himg, sInf_empty]

/-- Graph isomorphisms preserve `Papers.arxiv_2403_19737.maxIndepPiercingENum`. -/
theorem maxIndepPiercingENum_congr {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxIndepPiercingENum G = maxIndepPiercingENum H := by
  rw [maxIndepPiercingENum_def, maxIndepPiercingENum_def]
  refine congrArg sInf (Set.ext fun x ↦ ?_)
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T.map e.toEquiv.toEmbedding, (isMaxIndepPiercingSet_map_iff e).mp hT, by simp⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U.map e.symm.toEquiv.toEmbedding, (isMaxIndepPiercingSet_map_iff e.symm).mp hU,
      by simp⟩

/-! ### 3. Natural Piercing Number `maxIndepPiercingNum` -/

section MaxIndepPiercingNum

variable {V : Type*} [Finite V]

/-- The maximum-independent-set piercing number `h(G) : ℕ` of `G : SimpleGraph V`: the minimum
cardinality of a subset `T : Finset V` intersecting every maximum independent set of `G`
(defaulting to `0` when `V` is empty). -/
noncomputable def maxIndepPiercingNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset V, IsMaxIndepPiercingSet G T ∧ T.card = k}

/-- Definitional unfolding of `Papers.arxiv_2403_19737.maxIndepPiercingNum`. -/
lemma maxIndepPiercingNum_def (G : SimpleGraph V) :
    maxIndepPiercingNum G =
      sInf {k : ℕ | ∃ T : Finset V, IsMaxIndepPiercingSet G T ∧ T.card = k} := by
  rfl

/-- Every maximum-independent-set piercing set `T` of `G` satisfies
`maxIndepPiercingNum G ≤ T.card`. -/
theorem IsMaxIndepPiercingSet.maxIndepPiercingNum_le_card {G : SimpleGraph V} {T : Finset V}
    (hT : IsMaxIndepPiercingSet G T) : maxIndepPiercingNum G ≤ T.card := by
  exact Nat.sInf_le ⟨T, hT, rfl⟩

/-- On a nonempty finite vertex type, `G` admits a maximum-independent-set piercing set attaining
`maxIndepPiercingNum G`. -/
theorem exists_isMaxIndepPiercingSet_card_eq [Nonempty V] (G : SimpleGraph V) :
    ∃ T : Finset V, IsMaxIndepPiercingSet G T ∧ T.card = maxIndepPiercingNum G := by
  have _ := Fintype.ofFinite V
  have hS : {k : ℕ | ∃ T : Finset V, IsMaxIndepPiercingSet G T ∧ T.card = k}.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, isMaxIndepPiercingSet_univ G, rfl⟩
  exact Nat.sInf_mem hS

/-- On a nonempty finite vertex type, `maxIndepPiercingENum G = (maxIndepPiercingNum G : ℕ∞)`. -/
theorem maxIndepPiercingENum_eq_coe_maxIndepPiercingNum [Nonempty V] (G : SimpleGraph V) :
    maxIndepPiercingENum G = (maxIndepPiercingNum G : ℕ∞) := by
  obtain ⟨T, hT, hcard⟩ := exists_isMaxIndepPiercingSet_card_eq G
  refine le_antisymm ?_ ?_
  · exact hcard ▸ hT.maxIndepPiercingENum_le_card
  · refine le_sInf ?_
    rintro _ ⟨T', hT', rfl⟩
    exact Nat.cast_le.mpr hT'.maxIndepPiercingNum_le_card

/-- On a nonempty finite vertex type, `1 ≤ maxIndepPiercingNum G`. -/
theorem one_le_maxIndepPiercingNum [Nonempty V] (G : SimpleGraph V) :
    1 ≤ maxIndepPiercingNum G := by
  obtain ⟨T, hT, hcard⟩ := exists_isMaxIndepPiercingSet_card_eq G
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  obtain ⟨v, hvT, _⟩ := hT I hI
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨v, hvT⟩
  omega

/-- Graph isomorphisms preserve `Papers.arxiv_2403_19737.maxIndepPiercingNum`. -/
theorem maxIndepPiercingNum_congr {W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxIndepPiercingNum G = maxIndepPiercingNum H := by
  rw [maxIndepPiercingNum_def, maxIndepPiercingNum_def]
  refine congrArg sInf (Set.ext fun k ↦ ?_)
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T.map e.toEquiv.toEmbedding, (isMaxIndepPiercingSet_map_iff e).mp hT, by simp⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U.map e.symm.toEquiv.toEmbedding, (isMaxIndepPiercingSet_map_iff e.symm).mp hU,
      by simp⟩

/-- The empty graph `⊥` on a nonempty finite vertex type has maximum-independent-set piercing
number `1`. -/
theorem maxIndepPiercingNum_bot [Nonempty V] :
    maxIndepPiercingNum (⊥ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_maxIndepPiercingNum ⊥)
  let v₀ : V := Classical.arbitrary V
  have hv₀ : IsMaxIndepPiercingSet (⊥ : SimpleGraph V) {v₀} := by
    have _ := Fintype.ofFinite V
    intro I hI
    have hle : Finset.univ.card ≤ I.card :=
      hI.maximum Finset.univ (fun _ _ _ _ _ ↦ by simp)
    have hIuniv : I = Finset.univ :=
      Finset.eq_univ_of_card I (le_antisymm (Finset.card_le_univ I) hle)
    exact ⟨v₀, Finset.mem_singleton_self v₀, hIuniv ▸ Finset.mem_univ v₀⟩
  exact hv₀.maxIndepPiercingNum_le_card.trans_eq (Finset.card_singleton v₀)

end MaxIndepPiercingNum

section MaxIndepPiercingNumFintype

variable {V : Type*} [Fintype V] [Nonempty V]

/-- On a nonempty `Fintype V`, `maxIndepPiercingNum G ≤ Fintype.card V`. -/
theorem maxIndepPiercingNum_le_card (G : SimpleGraph V) :
    maxIndepPiercingNum G ≤ Fintype.card V := by
  exact (isMaxIndepPiercingSet_univ G).maxIndepPiercingNum_le_card.trans_eq Finset.card_univ

/-- The complete graph `⊤` on a nonempty `Fintype V` has maximum-independent-set piercing
number `Fintype.card V`. -/
theorem maxIndepPiercingNum_top :
    maxIndepPiercingNum (⊤ : SimpleGraph V) = Fintype.card V := by
  refine le_antisymm (maxIndepPiercingNum_le_card ⊤) ?_
  obtain ⟨T, hT, hcard⟩ := exists_isMaxIndepPiercingSet_card_eq (⊤ : SimpleGraph V)
  have huniv : Finset.univ ⊆ T := by
    intro v _
    have hmax : (⊤ : SimpleGraph V).IsMaximumIndepSet {v} := by
      refine ⟨by simp, fun t ht ↦ ?_⟩
      have hsub : (t : Set V).Subsingleton := by
        intro x hx y hy
        by_contra hne
        exact ht hx hy hne hne
      simpa using Finset.card_le_one.mpr hsub
    obtain ⟨w, hwT, hwv⟩ := hT {v} hmax
    rw [Finset.mem_singleton] at hwv
    exact hwv ▸ hwT
  rw [← hcard, ← Finset.card_univ]
  exact Finset.card_le_card huniv

end MaxIndepPiercingNumFintype

/-! ### 4. Bridge to Finite Set Systems and `Finset.transversalNatNum` -/

section SetSystemBridge

/-- The finite set family of all maximum independent sets of `G : SimpleGraph V`. -/
noncomputable def maxIndepFinsets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  @SimpleGraph.indepSetFinset V G _ (Classical.decEq V) (Classical.decRel G.Adj) G.indepNum

/-- Definitional unfolding of `Papers.arxiv_2403_19737.maxIndepFinsets`. -/
lemma maxIndepFinsets_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxIndepFinsets G =
      @SimpleGraph.indepSetFinset V G _ (Classical.decEq V) (Classical.decRel G.Adj)
        G.indepNum := by
  rfl

/-- Membership in `maxIndepFinsets G` is equivalent to being a maximum independent set of `G`. -/
@[simp, grind =]
theorem mem_maxIndepFinsets_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {I : Finset V} :
    I ∈ maxIndepFinsets G ↔ G.IsMaximumIndepSet I := by
  rw [maxIndepFinsets_def]
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  rw [mem_indepSetFinset_iff, isNIndepSet_iff]
  exact ⟨fun hI ↦ ⟨hI.1, fun t ht ↦ hI.2 ▸ ht.card_le_indepNum⟩,
    fun hI ↦ ⟨hI.isIndepSet, G.maximumIndepSet_card_eq_indepNum I hI⟩⟩

/-- Every finite graph has at least one maximum independent set, so `maxIndepFinsets G` is
nonempty. -/
theorem maxIndepFinsets_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (maxIndepFinsets G).Nonempty := by
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  exact ⟨I, mem_maxIndepFinsets_iff.mpr hI⟩

/-- Every member of `maxIndepFinsets G` has cardinality `G.indepNum`. -/
theorem card_eq_indepNum_of_mem_maxIndepFinsets {V : Type*} [Fintype V] {G : SimpleGraph V}
    {I : Finset V} (hI : I ∈ maxIndepFinsets G) : I.card = G.indepNum := by
  exact G.maximumIndepSet_card_eq_indepNum I (mem_maxIndepFinsets_iff.mp hI)

/-- On a nonempty finite vertex type, every maximum independent set in `maxIndepFinsets G` is
nonempty. -/
theorem nonempty_of_mem_maxIndepFinsets {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {I : Finset V} (hI : I ∈ maxIndepFinsets G) : I.Nonempty := by
  have hmax := mem_maxIndepFinsets_iff.mp hI
  let v₀ : V := Classical.arbitrary V
  have hcard : 1 ≤ I.card := by
    simpa using hmax.maximum {v₀} (by simp)
  exact Finset.card_pos.mp (by omega)

/-- Transversals of `maxIndepFinsets G` coincide with maximum-independent-set piercing sets of
`G`. -/
theorem isTransversal_maxIndepFinsets_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {T : Finset V} :
    (maxIndepFinsets G).IsTransversal T ↔ IsMaxIndepPiercingSet G T := by
  rw [Finset.isTransversal_iff, isMaxIndepPiercingSet_iff_inter_nonempty]
  simp only [mem_maxIndepFinsets_iff]

/-- The extended transversal number of `maxIndepFinsets G` equals `maxIndepPiercingENum G`. -/
theorem transversalENum_maxIndepFinsets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (maxIndepFinsets G).transversalENum = maxIndepPiercingENum G := by
  rw [Finset.transversalENum_def, maxIndepPiercingENum_def]
  simp_rw [isTransversal_maxIndepFinsets_iff]

/-- The transversal number of `maxIndepFinsets G` equals `maxIndepPiercingNum G`. -/
theorem transversalNatNum_maxIndepFinsets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (maxIndepFinsets G).transversalNatNum = maxIndepPiercingNum G := by
  rw [Finset.transversalNatNum_def, maxIndepPiercingNum_def]
  simp_rw [isTransversal_maxIndepFinsets_iff]

end SetSystemBridge

end Papers.arxiv_2403_19737
