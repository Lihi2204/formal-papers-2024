module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei, Rozhin Zarifian, "Exact double
   domination in subdivision, Mycielskian and middle graphs", arXiv:2408.05783,
   https://arxiv.org/abs/2408.05783v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei and Rozhin Zarifian,
"Exact double domination in subdivision, Mycielskian and middle graphs",
arXiv:2408.05783 (v1), https://arxiv.org/abs/2408.05783v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_05783/README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

/-!
# Domination Hierarchy: $k$-Domination, Paired, Double, Perfect, and Efficient Domination

Foundational definitions and structural properties for $k$-domination, perfect $k$-domination,
paired-domination, double domination, perfect domination, and efficient domination on simple
graphs, formalizing the introductory domination hierarchy in Section 1 of Ali Behtoei and Rozhin
Zarifian, *Exact double domination in subdivision, Mycielskian and middle graphs*
(arXiv:2408.05783v1).

## Main declarations

- **$k$-domination and $k$-domination number**:
  - `Papers.arxiv_2408_05783.IsKDominatingSet`,
    `Papers.arxiv_2408_05783.isKDominatingSet_one_iff_isDominatingSet`,
    `Papers.arxiv_2408_05783.kDominationNumber`,
    `Papers.arxiv_2408_05783.exists_isKDominatingSet_card_eq_kDominationNumber`,
    `Papers.arxiv_2408_05783.kDominationNumber_le_of_isKDominatingSet`,
    `Papers.arxiv_2408_05783.kDominationNumber_one_eq_dominationNumber`.
- **Perfect $k$-domination and star uniqueness**:
  - `Papers.arxiv_2408_05783.IsPerfectKDominatingSet`,
    `Papers.arxiv_2408_05783.isPerfectKDominatingSet_univ`,
    `Papers.arxiv_2408_05783.isPerfectKDominatingSet_completeBipartiteGraph_unit_iff`.
- **Paired-domination**:
  - `Papers.arxiv_2408_05783.IsPairedDominatingSet`,
    `Papers.arxiv_2408_05783.isPairedDominatingSet_iff_exists_isMatching`,
    `Papers.arxiv_2408_05783.isMatching_induce_top_iff_isPerfectMatching_top`.
- **Double domination and separation from $2$-domination**:
  - `Papers.arxiv_2408_05783.IsDoubleDominatingSet`,
    `Papers.arxiv_2408_05783.IsDoubleDominatingSet.isKDominatingSet_two`,
    `Papers.arxiv_2408_05783.exists_isKDominatingSet_two_not_isDoubleDominatingSet`.
- **Perfect and efficient domination**:
  - `Papers.arxiv_2408_05783.IsPerfectDominatingSet`,
    `Papers.arxiv_2408_05783.IsEfficientDominatingSet`,
    `Papers.arxiv_2408_05783.isEfficientDominatingSet_iff_closedNeighborSet`.

## Source correspondence

- Section 1 introductory domination definitions and observations (`main.tex`, lines 83–97):
  `IsKDominatingSet`, `kDominationNumber`, `kDominationNumber_one_eq_dominationNumber`,
  `IsPerfectKDominatingSet`, `isPerfectKDominatingSet_univ`,
  `isPerfectKDominatingSet_completeBipartiteGraph_unit_iff`, `IsPairedDominatingSet`,
  `IsDoubleDominatingSet`, `exists_isKDominatingSet_two_not_isDoubleDominatingSet`,
  `IsPerfectDominatingSet`, `IsEfficientDominatingSet`,
  `isEfficientDominatingSet_iff_closedNeighborSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_05783

open SimpleGraph

/-! ### 1. Neighborhood Helpers -/

section Helpers

variable {V W : Type*}

private lemma closedNeighborSet_inter_of_notMem (G : SimpleGraph V) {v : V} {D : Set V}
    (hv : v ∉ D) : G.closedNeighborSet v ∩ D = G.neighborSet v ∩ D := by
  ext w
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, mem_neighborSet]
  exact ⟨fun ⟨hw, hwD⟩ ↦ ⟨hw.resolve_left fun h ↦ hv (h ▸ hwD), hwD⟩,
    fun ⟨hadj, hwD⟩ ↦ ⟨Or.inr hadj, hwD⟩⟩

private lemma closedNeighborSet_inter_of_mem (G : SimpleGraph V) {v : V} {D : Set V}
    (hv : v ∈ D) : G.closedNeighborSet v ∩ D = insert v (G.neighborSet v ∩ D) := by
  ext w
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_insert_iff, mem_neighborSet]
  exact ⟨fun ⟨hw, hwD⟩ ↦ hw.elim Or.inl fun hadj ↦ Or.inr ⟨hadj, hwD⟩,
    fun hw ↦ hw.elim (fun h ↦ ⟨Or.inl h, h ▸ hv⟩) fun ⟨hadj, hwD⟩ ↦ ⟨Or.inr hadj, hwD⟩⟩

private lemma iso_image_neighborSet_inter {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (D : Set V) : H.neighborSet (e v) ∩ e '' D = e '' (G.neighborSet v ∩ D) := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨hadj, u, huD, rfl⟩
    exact ⟨u, ⟨e.map_adj_iff.mp hadj, huD⟩, rfl⟩
  · rintro ⟨u, ⟨hadj, huD⟩, rfl⟩
    exact ⟨e.map_adj_iff.mpr hadj, u, huD, rfl⟩

private lemma iso_encard_neighborSet_inter_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (D : Set V) :
    (H.neighborSet (e v) ∩ e '' D).encard = (G.neighborSet v ∩ D).encard := by
  rw [iso_image_neighborSet_inter e, e.injective.encard_image]

private lemma iso_image_closedNeighborSet_inter {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (D : Set V) :
    H.closedNeighborSet (e v) ∩ e '' D = e '' (G.closedNeighborSet v ∩ D) := by
  rw [Set.image_inter e.injective, e.image_closedNeighborSet]

private lemma iso_encard_closedNeighborSet_inter_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (D : Set V) :
    (H.closedNeighborSet (e v) ∩ e '' D).encard = (G.closedNeighborSet v ∩ D).encard := by
  rw [iso_image_closedNeighborSet_inter e, e.injective.encard_image]

private lemma encard_closedNeighborSet_inter_coe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (D : Finset V) :
    (G.closedNeighborSet v ∩ (D : Set V)).encard = ((G.closedNeighborFinset v ∩ D).card : ℕ∞) := by
  rw [← coe_closedNeighborFinset, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard]

end Helpers

/-! ### 2. $k$-Domination and $k$-Domination Number -/

section KDomination

variable {V W : Type*}

/-- A vertex subset `D` is a **$k$-dominating set** of `G` if every vertex outside `D` has at
least `k` neighbors in `D`. -/
def IsKDominatingSet (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  ∀ v ∉ D, (k : ℕ∞) ≤ (G.neighborSet v ∩ D).encard

lemma isKDominatingSet_def (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsKDominatingSet G k D = ∀ v ∉ D, (k : ℕ∞) ≤ (G.neighborSet v ∩ D).encard := rfl

-- `@[simp]` omitted so `isKDominatingSet_univ` and `isKDominatingSet_zero` stay in `simpNF`.
@[grind =]
lemma isKDominatingSet_iff (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsKDominatingSet G k D ↔ ∀ v ∉ D, (k : ℕ∞) ≤ (G.neighborSet v ∩ D).encard := Iff.rfl

@[simp]
lemma isKDominatingSet_univ (G : SimpleGraph V) (k : ℕ) : IsKDominatingSet G k Set.univ :=
  fun _ hv ↦ absurd (Set.mem_univ _) hv

@[simp]
lemma isKDominatingSet_zero (G : SimpleGraph V) (D : Set V) : IsKDominatingSet G 0 D :=
  fun _ _ ↦ by simp

lemma IsKDominatingSet.anti_left {G : SimpleGraph V} {k l : ℕ} {D : Set V}
    (h : IsKDominatingSet G k D) (hlk : l ≤ k) : IsKDominatingSet G l D :=
  fun v hv ↦ (Nat.cast_le.mpr hlk).trans (h v hv)

lemma IsKDominatingSet.mono {G : SimpleGraph V} {k : ℕ} {D₁ D₂ : Set V}
    (h : IsKDominatingSet G k D₁) (hsub : D₁ ⊆ D₂) : IsKDominatingSet G k D₂ :=
  fun v hv ↦ (h v fun hmem ↦ hv (hsub hmem)).trans
    (Set.encard_le_encard (Set.inter_subset_inter_right _ hsub))

/-- A $1$-dominating set is equivalently a classical dominating set. -/
theorem isKDominatingSet_one_iff_isDominatingSet (G : SimpleGraph V) (D : Set V) :
    IsKDominatingSet G 1 D ↔ G.IsDominatingSet D := by
  simp only [isKDominatingSet_iff, isDominatingSet_iff, Nat.cast_one,
    Set.one_le_encard_iff_nonempty]
  refine forall₂_congr fun v _ ↦ ⟨fun ⟨w, hadj, hwD⟩ ↦ ⟨w, hwD, hadj⟩,
    fun ⟨w, hwD, hadj⟩ ↦ ⟨w, hadj, hwD⟩⟩

lemma isKDominatingSet_iff_ncard [Finite V] (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsKDominatingSet G k D ↔ ∀ v ∉ D, k ≤ (G.neighborSet v ∩ D).ncard := by
  simp only [isKDominatingSet_iff]
  refine forall₂_congr fun v _ ↦ ?_
  rw [← (Set.toFinite _).cast_ncard_eq, Nat.cast_le]

lemma isKDominatingSet_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (D : Finset V) :
    IsKDominatingSet G k (D : Set V) ↔ ∀ v ∉ D, k ≤ (G.closedNeighborFinset v ∩ D).card := by
  simp only [isKDominatingSet_iff, Finset.mem_coe]
  refine forall₂_congr fun v hv ↦ ?_
  have hv' : v ∉ (D : Set V) := hv
  rw [← closedNeighborSet_inter_of_notMem G hv', encard_closedNeighborSet_inter_coe, Nat.cast_le]

lemma isKDominatingSet_iso_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (D : Set V) : IsKDominatingSet H k (e '' D) ↔ IsKDominatingSet G k D := by
  simp only [isKDominatingSet_iff]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hev : e v ∉ e '' D := fun ⟨u, hu, heu⟩ ↦ hv (e.injective heu ▸ hu)
    simpa [iso_encard_neighborSet_inter_image e] using h (e v) hev
  · obtain ⟨v, rfl⟩ := e.surjective w
    have hv : v ∉ D := fun hv ↦ hw ⟨v, hv, rfl⟩
    simpa [iso_encard_neighborSet_inter_image e] using h v hv

/-- The **$k$-domination number** $\gamma_k(G)$ of a finite graph `G`: the minimum cardinality of a
$k$-dominating set of `G`. Since `Finset.univ` is always $k$-dominating, the infimum is taken over
a nonempty set of natural numbers. -/
noncomputable def kDominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m | m ≤ Fintype.card V ∧ ∃ S : Finset V, IsKDominatingSet G k (S : Set V) ∧ S.card = m}

lemma kDominationNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    kDominationNumber G k =
      sInf {m | ∃ S : Finset V, IsKDominatingSet G k (S : Set V) ∧ S.card = m} := by
  rw [kDominationNumber]; congr 1; ext m
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a $k$-dominating finset achieving its $k$-domination number. -/
theorem exists_isKDominatingSet_card_eq_kDominationNumber [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    ∃ S : Finset V, IsKDominatingSet G k (S : Set V) ∧ S.card = kDominationNumber G k := by
  rw [kDominationNumber_def]
  exact Nat.sInf_mem (s := {m | ∃ S : Finset V, IsKDominatingSet G k (S : Set V) ∧ S.card = m})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma kDominationNumber_le_of_isKDominatingSet [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} (hS : IsKDominatingSet G k (S : Set V)) : kDominationNumber G k ≤ S.card := by
  rw [kDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma kDominationNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    kDominationNumber G k ≤ Fintype.card V :=
  (kDominationNumber_le_of_isKDominatingSet (S := Finset.univ) (by simp)).trans_eq
    Finset.card_univ

/-- The $1$-domination number coincides with the classical domination number $\gamma(G)$. -/
@[simp]
theorem kDominationNumber_one_eq_dominationNumber [Fintype V] (G : SimpleGraph V) :
    kDominationNumber G 1 = G.dominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    exact (kDominationNumber_le_of_isKDominatingSet
      ((isKDominatingSet_one_iff_isDominatingSet G _).mpr hS)).trans_eq hcard
  · obtain ⟨S, hS, hcard⟩ := exists_isKDominatingSet_card_eq_kDominationNumber G 1
    exact (G.dominationNumber_le_of_isDominatingSet
      ((isKDominatingSet_one_iff_isDominatingSet G _).mp hS)).trans_eq hcard

lemma kDominationNumber_iso_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : kDominationNumber G k = kDominationNumber H k := by
  rw [kDominationNumber_def, kDominationNumber_def]; congr 1; ext m
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (isKDominatingSet_iso_image_iff e k (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (isKDominatingSet_iso_image_iff e.symm k (T : Set W)).mpr hT

end KDomination

/-! ### 3. Perfect $k$-Domination and Stars -/

section PerfectKDomination

variable {V W : Type*}

/-- A vertex subset `D` is a **perfect $k$-dominating set** of `G` if every vertex outside `D` is
adjacent to exactly `k` vertices of `D`. -/
def IsPerfectKDominatingSet (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  ∀ v ∉ D, (G.neighborSet v ∩ D).encard = k

lemma isPerfectKDominatingSet_def (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsPerfectKDominatingSet G k D = ∀ v ∉ D, (G.neighborSet v ∩ D).encard = k := rfl

-- `@[simp]` omitted so `isPerfectKDominatingSet_univ` stays in `simpNF`.
@[grind =]
lemma isPerfectKDominatingSet_iff (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsPerfectKDominatingSet G k D ↔ ∀ v ∉ D, (G.neighborSet v ∩ D).encard = k := Iff.rfl

lemma IsPerfectKDominatingSet.isKDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (h : IsPerfectKDominatingSet G k D) : IsKDominatingSet G k D :=
  fun v hv ↦ (h v hv).ge

/-- The entire vertex set is a perfect $k$-dominating set of every graph. -/
@[simp]
theorem isPerfectKDominatingSet_univ (G : SimpleGraph V) (k : ℕ) :
    IsPerfectKDominatingSet G k Set.univ :=
  fun _ hv ↦ absurd (Set.mem_univ _) hv

lemma isPerfectKDominatingSet_iff_ncard [Finite V] (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    IsPerfectKDominatingSet G k D ↔ ∀ v ∉ D, (G.neighborSet v ∩ D).ncard = k := by
  simp only [isPerfectKDominatingSet_iff]
  refine forall₂_congr fun v _ ↦ ?_
  rw [← (Set.toFinite _).cast_ncard_eq, Nat.cast_inj]

lemma isPerfectKDominatingSet_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (D : Finset V) :
    IsPerfectKDominatingSet G k (D : Set V) ↔
      ∀ v ∉ D, (G.closedNeighborFinset v ∩ D).card = k := by
  simp only [isPerfectKDominatingSet_iff, Finset.mem_coe]
  refine forall₂_congr fun v hv ↦ ?_
  have hv' : v ∉ (D : Set V) := hv
  rw [← closedNeighborSet_inter_of_notMem G hv', encard_closedNeighborSet_inter_coe, Nat.cast_inj]

lemma isPerfectKDominatingSet_iso_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (D : Set V) :
    IsPerfectKDominatingSet H k (e '' D) ↔ IsPerfectKDominatingSet G k D := by
  simp only [isPerfectKDominatingSet_iff]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hev : e v ∉ e '' D := fun ⟨u, hu, heu⟩ ↦ hv (e.injective heu ▸ hu)
    simpa [iso_encard_neighborSet_inter_image e] using h (e v) hev
  · obtain ⟨v, rfl⟩ := e.surjective w
    have hv : v ∉ D := fun hv ↦ hw ⟨v, hv, rfl⟩
    simpa [iso_encard_neighborSet_inter_image e] using h v hv

/-- On the star graph $K_{1, t}$ (`completeBipartiteGraph Unit (Fin t)`) with $1 < k < t$, the
entire vertex set is the unique perfect $k$-dominating set. -/
theorem isPerfectKDominatingSet_completeBipartiteGraph_unit_iff {k t : ℕ} (hk : 1 < k)
    (hkt : k < t) (D : Set (Unit ⊕ Fin t)) :
    IsPerfectKDominatingSet (completeBipartiteGraph Unit (Fin t)) k D ↔ D = Set.univ := by
  refine ⟨fun hD ↦ ?_, fun h ↦ h ▸ isPerfectKDominatingSet_univ _ _⟩
  have hleaf : ∀ i : Fin t, Sum.inr i ∈ D := fun i ↦ by
    by_contra hi
    have hcard := ((isPerfectKDominatingSet_iff_ncard _ _ _).mp hD) (Sum.inr i) hi
    have hsub : (completeBipartiteGraph Unit (Fin t)).neighborSet (Sum.inr i) ∩ D ⊆
        {Sum.inl ()} := by
      rintro (⟨⟩ | j) ⟨hadj, _⟩
      · rfl
      · simp at hadj
    have hle : ((completeBipartiteGraph Unit (Fin t)).neighborSet (Sum.inr i) ∩ D).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton _)
    omega
  have hcenter : Sum.inl () ∈ D := by
    by_contra hc
    have hcard := ((isPerfectKDominatingSet_iff_ncard _ _ _).mp hD) (Sum.inl ()) hc
    have heq : (completeBipartiteGraph Unit (Fin t)).neighborSet (Sum.inl ()) ∩ D =
        Set.range Sum.inr := by
      ext x
      rcases x with ⟨⟩ | i
      · simp
      · simp [hleaf i]
    rw [heq, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hcard
    omega
  ext x
  rcases x with ⟨⟩ | i
  · simpa using hcenter
  · simpa using hleaf i

end PerfectKDomination

/-! ### 4. Paired-Domination, Double Domination, Perfect and Efficient Domination -/

section Variants

variable {V W : Type*}

/-- A vertex subset `D` is a **paired-dominating set** of `G` if `D` is a dominating set of `G`
whose induced subgraph admits a perfect matching. -/
def IsPairedDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsDominatingSet D ∧ ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching

lemma isPairedDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsPairedDominatingSet G D =
      (G.IsDominatingSet D ∧ ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) := rfl

@[simp, grind =]
lemma isPairedDominatingSet_iff (G : SimpleGraph V) (D : Set V) :
    IsPairedDominatingSet G D ↔
      G.IsDominatingSet D ∧ ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching := Iff.rfl

lemma IsPairedDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (h : IsPairedDominatingSet G D) : G.IsDominatingSet D := h.1

/-- An induced subgraph `G.induce D` is itself a 1-regular matching if and only if its top
subgraph is a perfect matching. -/
theorem isMatching_induce_top_iff_isPerfectMatching_top (G : SimpleGraph V) (D : Set V) :
    ((⊤ : G.Subgraph).induce D).IsMatching ↔ (⊤ : (G.induce D).Subgraph).IsPerfectMatching := by
  rw [Subgraph.IsMatching, Subgraph.isPerfectMatching_iff]
  refine ⟨fun h ⟨v, hv⟩ ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨w, ⟨_, hwD, hadj⟩, huniq⟩ := h hv
    refine ⟨⟨w, hwD⟩, by simpa using hadj, fun ⟨y, hyD⟩ hy ↦ Subtype.ext ?_⟩
    exact huniq y ⟨hv, hyD, by simpa using hy⟩
  · obtain ⟨⟨w, hwD⟩, hadj, huniq⟩ := h ⟨v, hv⟩
    refine ⟨w, ⟨hv, hwD, by simpa using hadj⟩, fun y ⟨_, hyD, hy⟩ ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨y, hyD⟩ (by simpa using hy))

/-- `D` is a paired-dominating set of `G` if and only if `D` dominates `G` and `G` contains a
matching subgraph with vertex set `D`. -/
theorem isPairedDominatingSet_iff_exists_isMatching (G : SimpleGraph V) (D : Set V) :
    IsPairedDominatingSet G D ↔
      G.IsDominatingSet D ∧ ∃ M : G.Subgraph, M.verts = D ∧ M.IsMatching := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨M, hM, hspan⟩
    refine ⟨M.map (Embedding.induce D).toHom, ?_, hM.map _ Subtype.val_injective⟩
    rw [Subgraph.map_verts, hspan.verts_eq_univ, Set.image_univ]
    ext x; simp
  · rintro ⟨M, rfl, hM⟩
    refine ⟨{
      verts := Set.univ
      Adj := fun x y ↦ M.Adj x.1 y.1
      adj_sub := fun h ↦ h.adj_sub
      edge_vert := fun _ ↦ trivial
      symm.symm := fun _ _ h ↦ h.symm }, ?_⟩
    rw [Subgraph.isPerfectMatching_iff]
    intro ⟨v, hv⟩
    obtain ⟨w, hvw, huniq⟩ := hM hv
    exact ⟨⟨w, M.edge_vert hvw.symm⟩, hvw, fun ⟨y, _⟩ hy ↦ Subtype.ext (huniq y hy)⟩

lemma isPairedDominatingSet_iso_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : IsPairedDominatingSet H (e '' D) ↔ IsPairedDominatingSet G D := by
  rw [isPairedDominatingSet_iff_exists_isMatching, isPairedDominatingSet_iff_exists_isMatching,
    e.isDominatingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨M, hverts, hM⟩
    refine ⟨M.map e.symm.toHom, ?_, hM.map _ e.symm.injective⟩
    rw [Subgraph.map_verts, hverts, ← Set.image_comp]
    ext v; simp
  · rintro ⟨M, rfl, hM⟩
    exact ⟨M.map e.toHom, Subgraph.map_verts _ _, hM.map _ e.injective⟩

/-- A vertex subset `D` is a **double dominating set** of `G` if every vertex of `G` has at least
two vertices of `D` in its closed neighborhood. -/
def IsDoubleDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v : V, (2 : ℕ∞) ≤ (G.closedNeighborSet v ∩ D).encard

lemma isDoubleDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsDoubleDominatingSet G D = ∀ v : V, (2 : ℕ∞) ≤ (G.closedNeighborSet v ∩ D).encard := rfl

@[simp, grind =]
lemma isDoubleDominatingSet_iff (G : SimpleGraph V) (D : Set V) :
    IsDoubleDominatingSet G D ↔ ∀ v : V, (2 : ℕ∞) ≤ (G.closedNeighborSet v ∩ D).encard := Iff.rfl

/-- Every double dominating set is a $2$-dominating set. -/
theorem IsDoubleDominatingSet.isKDominatingSet_two {G : SimpleGraph V} {D : Set V}
    (h : IsDoubleDominatingSet G D) : IsKDominatingSet G 2 D :=
  fun v hv ↦ by simpa [closedNeighborSet_inter_of_notMem G hv] using h v

lemma IsDoubleDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (h : IsDoubleDominatingSet G D) : G.IsDominatingSet D :=
  (isKDominatingSet_one_iff_isDominatingSet G D).mp
    (h.isKDominatingSet_two.anti_left (by decide))

lemma isDoubleDominatingSet_iff_ncard [Finite V] (G : SimpleGraph V) (D : Set V) :
    IsDoubleDominatingSet G D ↔ ∀ v : V, 2 ≤ (G.closedNeighborSet v ∩ D).ncard := by
  simp only [isDoubleDominatingSet_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.cast_ofNat, Nat.cast_le]

lemma isDoubleDominatingSet_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) :
    IsDoubleDominatingSet G (D : Set V) ↔ ∀ v : V, 2 ≤ (G.closedNeighborFinset v ∩ D).card := by
  rw [isDoubleDominatingSet_iff]
  exact forall_congr' fun v ↦ by rw [encard_closedNeighborSet_inter_coe]; norm_cast

lemma isDoubleDominatingSet_iso_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : IsDoubleDominatingSet H (e '' D) ↔ IsDoubleDominatingSet G D := by
  simp only [isDoubleDominatingSet_iff]
  refine ⟨fun h v ↦ by simpa [iso_encard_closedNeighborSet_inter_image e] using h (e v),
    fun h w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  simpa [iso_encard_closedNeighborSet_inter_image e] using h v

/-- Double domination is strictly stronger than $2$-domination: on $P_3$ (`pathGraph 3`), the
endpoint pair `{0, 2}` is $2$-dominating but not double dominating. -/
theorem exists_isKDominatingSet_two_not_isDoubleDominatingSet :
    ∃ D : Set (Fin 3),
      IsKDominatingSet (pathGraph 3) 2 D ∧ ¬ IsDoubleDominatingSet (pathGraph 3) D := by
  refine ⟨{0, 2}, ?_, ?_⟩
  · rw [isKDominatingSet_iff_ncard]
    intro v hv
    have hv1 : v = 1 := by
      fin_cases v
      · exact absurd (Set.mem_insert 0 _) hv
      · rfl
      · exact absurd (Set.mem_insert_of_mem 0 rfl) hv
    subst hv1
    have heq : (pathGraph 3).neighborSet 1 ∩ ({0, 2} : Set (Fin 3)) = {0, 2} := by
      ext x; fin_cases x <;> simp [pathGraph_adj]
    rw [heq, Set.ncard_pair (by decide)]
  · rw [isDoubleDominatingSet_iff_ncard]
    intro h
    have h0 := h 0
    have heq : (pathGraph 3).closedNeighborSet 0 ∩ ({0, 2} : Set (Fin 3)) = {0} := by
      ext x; fin_cases x <;> simp [pathGraph_adj]
    rw [heq, Set.ncard_singleton] at h0
    omega

/-- A vertex subset `D` is a **perfect dominating set** of `G` if every vertex outside `D` is
adjacent to exactly one vertex of `D`. -/
def IsPerfectDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  IsPerfectKDominatingSet G 1 D

lemma isPerfectDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsPerfectDominatingSet G D = IsPerfectKDominatingSet G 1 D := rfl

@[simp, grind =]
lemma isPerfectDominatingSet_iff (G : SimpleGraph V) (D : Set V) :
    IsPerfectDominatingSet G D ↔ ∀ v ∉ D, (G.neighborSet v ∩ D).encard = 1 := Iff.rfl

lemma IsPerfectDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (h : IsPerfectDominatingSet G D) : G.IsDominatingSet D :=
  (isKDominatingSet_one_iff_isDominatingSet G D).mp
    (IsPerfectKDominatingSet.isKDominatingSet h)

lemma isPerfectDominatingSet_iff_ncard [Finite V] (G : SimpleGraph V) (D : Set V) :
    IsPerfectDominatingSet G D ↔ ∀ v ∉ D, (G.neighborSet v ∩ D).ncard = 1 :=
  isPerfectKDominatingSet_iff_ncard G 1 D

lemma isPerfectDominatingSet_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) :
    IsPerfectDominatingSet G (D : Set V) ↔ ∀ v ∉ D, (G.closedNeighborFinset v ∩ D).card = 1 :=
  isPerfectKDominatingSet_coe_iff G 1 D

lemma isPerfectDominatingSet_iso_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : IsPerfectDominatingSet H (e '' D) ↔ IsPerfectDominatingSet G D :=
  isPerfectKDominatingSet_iso_image_iff e 1 D

/-- A vertex subset `D` is an **efficient dominating set** (or **perfect code**) of `G` if `D` is
both a perfect dominating set and an independent set in `G`. -/
def IsEfficientDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  IsPerfectDominatingSet G D ∧ G.IsIndepSet D

lemma isEfficientDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsEfficientDominatingSet G D = (IsPerfectDominatingSet G D ∧ G.IsIndepSet D) := rfl

@[simp, grind =]
lemma isEfficientDominatingSet_iff (G : SimpleGraph V) (D : Set V) :
    IsEfficientDominatingSet G D ↔ IsPerfectDominatingSet G D ∧ G.IsIndepSet D := Iff.rfl

lemma IsEfficientDominatingSet.isPerfectDominatingSet {G : SimpleGraph V} {D : Set V}
    (h : IsEfficientDominatingSet G D) : IsPerfectDominatingSet G D := h.1

lemma IsEfficientDominatingSet.isIndepSet {G : SimpleGraph V} {D : Set V}
    (h : IsEfficientDominatingSet G D) : G.IsIndepSet D := h.2

lemma IsEfficientDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (h : IsEfficientDominatingSet G D) : G.IsDominatingSet D :=
  h.1.isDominatingSet

/-- A vertex subset `D` is an efficient dominating set if and only if every vertex of `G` has
exactly one element of `D` in its closed neighborhood. -/
theorem isEfficientDominatingSet_iff_closedNeighborSet (G : SimpleGraph V) (D : Set V) :
    IsEfficientDominatingSet G D ↔ ∀ v : V, (G.closedNeighborSet v ∩ D).encard = 1 := by
  refine ⟨fun ⟨hperf, hindep⟩ v ↦ ?_, fun h ↦ ⟨fun v hv ↦ ?_, ?_⟩⟩
  · by_cases hv : v ∈ D
    · have heq : G.closedNeighborSet v ∩ D = {v} := by
        ext w
        simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_singleton_iff]
        refine ⟨fun ⟨hw, hwD⟩ ↦ hw.elim id fun hadj ↦ ?_, ?_⟩
        · exact absurd hadj (hindep hv hwD (G.ne_of_adj hadj))
        · rintro rfl; exact ⟨Or.inl rfl, hv⟩
      rw [heq, Set.encard_singleton]
    · rw [closedNeighborSet_inter_of_notMem G hv]
      exact hperf v hv
  · simpa [closedNeighborSet_inter_of_notMem G hv] using h v
  · rw [isIndepSet_iff]
    intro u hu w hw huw hadj
    have hsub : ({u, w} : Set V) ⊆ G.closedNeighborSet u ∩ D := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with hxu | hxw
      · rw [hxu]
        exact ⟨self_mem_closedNeighborSet G u, hu⟩
      · rw [Set.mem_singleton_iff.mp hxw]
        exact ⟨Or.inr hadj, hw⟩
    have hle := (Set.encard_pair huw).symm.trans_le ((Set.encard_le_encard hsub).trans_eq (h u))
    norm_num at hle

lemma isEfficientDominatingSet_iff_ncard [Finite V] (G : SimpleGraph V) (D : Set V) :
    IsEfficientDominatingSet G D ↔ ∀ v : V, (G.closedNeighborSet v ∩ D).ncard = 1 := by
  rw [isEfficientDominatingSet_iff_closedNeighborSet]
  refine forall_congr' fun v ↦ ?_
  rw [← (Set.toFinite _).cast_ncard_eq]
  norm_cast

lemma isEfficientDominatingSet_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) :
    IsEfficientDominatingSet G (D : Set V) ↔ ∀ v : V, (G.closedNeighborFinset v ∩ D).card = 1 := by
  rw [isEfficientDominatingSet_iff_closedNeighborSet]
  exact forall_congr' fun v ↦ by rw [encard_closedNeighborSet_inter_coe]; norm_cast

lemma isEfficientDominatingSet_iso_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : IsEfficientDominatingSet H (e '' D) ↔ IsEfficientDominatingSet G D := by
  simp only [isEfficientDominatingSet_iff_closedNeighborSet]
  refine ⟨fun h v ↦ by simpa [iso_encard_closedNeighborSet_inter_image e] using h (e v),
    fun h w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  simpa [iso_encard_closedNeighborSet_inter_image e] using h v

end Variants

end Papers.arxiv_2408_05783
