module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Chuet, Victor
   Falgas–Ravry, Amaury Jacques, Laure Morelle, "A note on locating-dominating sets in twin-free
   graphs", arXiv:2405.18162v2, https://arxiv.org/abs/2405.18162v2, DOI:
   https://doi.org/10.1016/j.disc.2024.114297. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18162.GoodSets
public import PaperLib.Combinatorics.SimpleGraph.TwinFree

/-!
# Good-Set Decomposition, Duality, and Twin-Free Union Separation

Formalization under standard Lean axioms of the good-set decomposition ($B, C, k(A), R_B$),
good-set duality with the bound $|A'| \le k$ on dual nontrivial vertices, and twin-free separation
by $A \cup C$ (Claim 2.3) from Section 2 (`lines 154–208`, Figure `\label{fig:good}` in
`good.pdf`) of Nicolas Bousquet, Quentin Chuet, Victor
Falgas–Ravry, Amaury Jacques, and Laure Morelle, *A note on locating-dominating sets in twin-free
graphs* (`rev.tex`, `arXiv:2405.18162v2`).

## Main declarations

- **Good-set decomposition and maximality of $k$**: `goodNontrivialPart`, `goodTrivialPart`,
  `goodNontrivialCount`, `IsGoodNontrivialRepSet`, `ncard_add_ncard_goodParts`,
  `locatingPartition_goodNontrivialPart`, `goodNontrivialCount_eq_zero_iff_isLocatingSet`,
  `goodNontrivialPart_eq_empty_iff_goodNontrivialCount_eq_zero`,
  `goodNontrivialPart_nonempty_iff_one_le_goodNontrivialCount`,
  `zero_lt_goodNontrivialCount_iff_goodNontrivialPart_nonempty`,
  `two_mul_goodNontrivialCount_le_ncard_goodNontrivialPart`, `exists_isGoodNontrivialRepSet`,
  `exists_isGoodLocatingSet_forall_goodNontrivialCount_le`.
- **Good-set duality and $A'$**: `IsGoodLocatingSet.dual_isGoodLocatingSet`,
  `IsGoodLocatingSet.isLocatingSet_union_goodNontrivialPart_sdiff`,
  `IsGoodLocatingSet.isLocatingSet_goodNontrivialPart_union_goodTrivialPart`,
  `goodDualNontrivialVertices`, `IsGoodLocatingSet.ncard_goodDualNontrivialVertices_le_dual`,
  `IsGoodLocatingSet.ncard_goodDualNontrivialVertices_le`.
- **Twin-free separation and witnesses**:
  `IsGoodLocatingSet.distinguishes_goodTrivialPart_of_locatingRel`,
  `IsGoodLocatingSet.isLocatingSet_self_union_goodTrivialPart`,
  `goodNontrivialCount_pathGraph_four_ends`, `goodNontrivialCount_top_fin_three_singleton`.

## Source correspondence

Read against `rev.tex` (`lines 154–208`) and
`good.pdf` (Figure `\label{fig:good}`):
- Setup of $B, C, R_B, k = k(A)$ and choice maximizing $k$ (`lines 154–160`):
  `goodNontrivialPart`, `goodTrivialPart`, `goodNontrivialCount`, `IsGoodNontrivialRepSet`,
  `exists_isGoodNontrivialRepSet`, `exists_isGoodLocatingSet_forall_goodNontrivialCount_le`.
- Duality for $R_B \cup C$, $A \cup (B \setminus R_B)$, $B \cup C$, and $|A'| \le k$
  (`lines 164–165`): `IsGoodLocatingSet.dual_isGoodLocatingSet`,
  `IsGoodLocatingSet.isLocatingSet_union_goodNontrivialPart_sdiff`,
  `IsGoodLocatingSet.isLocatingSet_goodNontrivialPart_union_goodTrivialPart`,
  `goodDualNontrivialVertices`, `IsGoodLocatingSet.ncard_goodDualNontrivialVertices_le`.
- `\label{claim: Acup C locating}` (Claim 2.3, `lines 186–208`):
  `IsGoodLocatingSet.distinguishes_goodTrivialPart_of_locatingRel`,
  `IsGoodLocatingSet.isLocatingSet_self_union_goodTrivialPart`.
-/

public section

namespace Papers.arxiv_2405_18162

open SimpleGraph
open scoped Finset

/-! ### 1. Good-Set Decomposition and Maximality of `k` -/

section GoodDecomposition

variable {V : Type*}

/-- The **nontrivial outside part** $\bigcup \mathcal{P}_A^{\ge 2}(V \setminus A)$ of a subset
`A`: all vertices outside `A` whose `A`-equivalence class on `Aᶜ` has size at least `2`. -/
def goodNontrivialPart (G : SimpleGraph V) (A : Set V) : Set V :=
  ⋃₀ G.nontrivialLocatingClasses A Aᶜ

theorem goodNontrivialPart_def (G : SimpleGraph V) (A : Set V) :
    goodNontrivialPart G A = ⋃₀ G.nontrivialLocatingClasses A Aᶜ := by rfl

/-- The **trivial outside part** $(V \setminus A) \setminus \mathrm{goodNontrivialPart}(A)$ of
a subset `A`: all vertices outside `A` whose `A`-equivalence class on `Aᶜ` is a singleton. -/
def goodTrivialPart (G : SimpleGraph V) (A : Set V) : Set V :=
  Aᶜ \ goodNontrivialPart G A

theorem goodTrivialPart_def (G : SimpleGraph V) (A : Set V) :
    goodTrivialPart G A = Aᶜ \ goodNontrivialPart G A := by rfl

/-- The **nontrivial class count** $|\mathcal{P}_A^{\ge 2}(V \setminus A)|$ of a subset `A` in
a finite graph `G`: the number of nontrivial classes in `G.locatingPartition A Aᶜ`. -/
noncomputable def goodNontrivialCount [Fintype V] (G : SimpleGraph V) (A : Set V) : ℕ := by
  classical exact (G.nontrivialLocatingClasses A Aᶜ).toFinset.card

theorem goodNontrivialCount_def [Fintype V] (G : SimpleGraph V) (A : Set V) :
    goodNontrivialCount G A = (G.nontrivialLocatingClasses A Aᶜ).ncard := by
  classical exact (Set.ncard_eq_toFinset_card' (G.nontrivialLocatingClasses A Aᶜ)).symm

/-- A subset `R_B` is a **set of representatives for the nontrivial locating classes** of `A` on
`Aᶜ` if `R_B ⊆ goodNontrivialPart G A` and `R_B` meets each class in
`G.nontrivialLocatingClasses A Aᶜ` in a unique vertex. -/
def IsGoodNontrivialRepSet (G : SimpleGraph V) (A R_B : Set V) : Prop :=
  R_B ⊆ goodNontrivialPart G A ∧
    ∀ U ∈ G.nontrivialLocatingClasses A Aᶜ, ∃! r, r ∈ R_B ∧ r ∈ U

theorem isGoodNontrivialRepSet_def (G : SimpleGraph V) (A R_B : Set V) :
    IsGoodNontrivialRepSet G A R_B =
      (R_B ⊆ goodNontrivialPart G A ∧
        ∀ U ∈ G.nontrivialLocatingClasses A Aᶜ, ∃! r, r ∈ R_B ∧ r ∈ U) := by rfl

@[grind =]
theorem isGoodNontrivialRepSet_iff {G : SimpleGraph V} {A R_B : Set V} :
    IsGoodNontrivialRepSet G A R_B ↔
      R_B ⊆ goodNontrivialPart G A ∧
        ∀ U ∈ G.nontrivialLocatingClasses A Aᶜ, ∃! r, r ∈ R_B ∧ r ∈ U := Iff.rfl

/-- `goodNontrivialPart G A` is contained in `Aᶜ`. -/
theorem goodNontrivialPart_subset_compl {G : SimpleGraph V} {A : Set V} :
    goodNontrivialPart G A ⊆ Aᶜ := fun _ hv ↦ by
  obtain ⟨U, hU, hvU⟩ := Set.mem_sUnion.mp (goodNontrivialPart_def G A ▸ hv)
  exact subset_of_mem_locatingPartition (nontrivialLocatingClasses_subset_locatingPartition hU) hvU

/-- `goodTrivialPart G A` is contained in `Aᶜ`. -/
theorem goodTrivialPart_subset_compl {G : SimpleGraph V} {A : Set V} :
    goodTrivialPart G A ⊆ Aᶜ := (goodTrivialPart_def G A).symm ▸ Set.sdiff_subset

/-- `goodNontrivialPart G A` and `goodTrivialPart G A` are disjoint. -/
theorem disjoint_goodNontrivialPart_goodTrivialPart {G : SimpleGraph V} {A : Set V} :
    Disjoint (goodNontrivialPart G A) (goodTrivialPart G A) :=
  (goodTrivialPart_def G A).symm ▸ disjoint_sdiff_self_right

/-- `goodNontrivialPart G A` and `goodTrivialPart G A` cover `Aᶜ`. -/
theorem goodNontrivialPart_union_goodTrivialPart {G : SimpleGraph V} {A : Set V} :
    goodNontrivialPart G A ∪ goodTrivialPart G A = Aᶜ :=
  (goodTrivialPart_def G A).symm ▸ Set.union_sdiff_cancel goodNontrivialPart_subset_compl

/-- A vertex `v` belongs to `goodNontrivialPart G A` if and only if `v ∈ Aᶜ` and some distinct
`w ∈ Aᶜ` is `A`-equivalent to `v`. -/
theorem mem_goodNontrivialPart_iff {G : SimpleGraph V} {A : Set V} {v : V} :
    v ∈ goodNontrivialPart G A ↔ v ∈ Aᶜ ∧ ∃ w ∈ Aᶜ, w ≠ v ∧ G.locatingRel A v w := by
  rw [goodNontrivialPart_def, Set.mem_sUnion]
  refine ⟨fun ⟨U, hU, hvU⟩ ↦ ?_, fun ⟨hvAc, w, hwAc, hwv, hrel⟩ ↦ ?_⟩
  · rw [mem_nontrivialLocatingClasses_iff] at hU
    obtain ⟨w, hwU, hwv⟩ := hU.2.exists_ne v
    exact ⟨subset_of_mem_locatingPartition hU.1 hvU, w, subset_of_mem_locatingPartition hU.1 hwU,
      hwv, locatingRel_of_mem_of_mem_locatingPartition hU.1 hvU hwU⟩
  · refine ⟨G.locatingClass A Aᶜ v, ?_, mem_locatingClass_self hvAc⟩
    rw [mem_nontrivialLocatingClasses_iff]
    exact ⟨locatingClass_mem_locatingPartition hvAc, w,
      mem_locatingClass_iff.mpr ⟨hwAc, LocatingRel.symm hrel⟩, v,
      mem_locatingClass_self hvAc, hwv⟩

/-- A vertex `v` belongs to `goodTrivialPart G A` if and only if `v ∈ Aᶜ` and no other vertex in
`Aᶜ` is `A`-equivalent to `v`. -/
theorem mem_goodTrivialPart_iff {G : SimpleGraph V} {A : Set V} {v : V} :
    v ∈ goodTrivialPart G A ↔ v ∈ Aᶜ ∧ ∀ w ∈ Aᶜ, G.locatingRel A v w → w = v := by
  rw [goodTrivialPart_def, Set.mem_sdiff, mem_goodNontrivialPart_iff]
  refine ⟨fun ⟨hvAc, hnot⟩ ↦ ⟨hvAc, fun w hwAc hrel ↦ by_contra fun hwv ↦
      hnot ⟨hvAc, w, hwAc, hwv, hrel⟩⟩,
    fun ⟨hvAc, hall⟩ ↦ ⟨hvAc, fun ⟨_, w, hwAc, hwv, hrel⟩ ↦ hwv (hall w hwAc hrel)⟩⟩

/-- The cardinalities of `A`, `goodNontrivialPart G A`, and `goodTrivialPart G A` sum to
`Fintype.card V`. -/
theorem ncard_add_ncard_goodParts [Fintype V] (G : SimpleGraph V) (A : Set V) :
    A.ncard + (goodNontrivialPart G A).ncard + (goodTrivialPart G A).ncard = Fintype.card V := by
  have hunion : (goodNontrivialPart G A).ncard + (goodTrivialPart G A).ncard = Aᶜ.ncard := by
    rw [← Set.ncard_union_eq disjoint_goodNontrivialPart_goodTrivialPart,
      goodNontrivialPart_union_goodTrivialPart]
  have hcompl : A.ncard + Aᶜ.ncard = Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl A
  omega

private lemma locatingClass_goodNontrivialPart_eq {G : SimpleGraph V} {A : Set V} {b : V}
    (hb : b ∈ goodNontrivialPart G A) :
    G.locatingClass A (goodNontrivialPart G A) b = G.locatingClass A Aᶜ b := by
  ext x
  simp only [mem_locatingClass_iff]
  refine ⟨fun ⟨hxB, hrel⟩ ↦ ⟨goodNontrivialPart_subset_compl hxB, hrel⟩, fun ⟨hxAc, hrel⟩ ↦
    ⟨?_, hrel⟩⟩
  rcases eq_or_ne x b with rfl | hxb
  · exact hb
  · exact mem_goodNontrivialPart_iff.mpr
      ⟨hxAc, b, goodNontrivialPart_subset_compl hb, hxb.symm, hrel⟩

/-- The `A`-partition of `goodNontrivialPart G A` is precisely the collection
`G.nontrivialLocatingClasses A Aᶜ`. -/
theorem locatingPartition_goodNontrivialPart (G : SimpleGraph V) (A : Set V) :
    G.locatingPartition A (goodNontrivialPart G A) = G.nontrivialLocatingClasses A Aᶜ := by
  ext U
  rw [mem_locatingPartition_iff]
  refine ⟨fun ⟨b, hbB, hUb⟩ ↦ ?_, fun hU ↦ ?_⟩
  · rw [← hUb, locatingClass_goodNontrivialPart_eq hbB]
    obtain ⟨W, hW, hbW⟩ := Set.mem_sUnion.mp (goodNontrivialPart_def G A ▸ hbB)
    rwa [locatingClass_eq_of_mem_of_mem_locatingPartition
      (nontrivialLocatingClasses_subset_locatingPartition hW) hbW]
  · obtain ⟨b, hbU⟩ := (mem_nontrivialLocatingClasses_iff.mp hU).2.nonempty
    have hbB : b ∈ goodNontrivialPart G A :=
      goodNontrivialPart_def G A ▸ Set.mem_sUnion.mpr ⟨U, hU, hbU⟩
    refine ⟨b, hbB, ?_⟩
    rw [locatingClass_goodNontrivialPart_eq hbB]
    exact locatingClass_eq_of_mem_of_mem_locatingPartition
      (nontrivialLocatingClasses_subset_locatingPartition hU) hbU

/-- The number of classes in `G.locatingPartition A (goodNontrivialPart G A)` equals
`goodNontrivialCount G A`. -/
theorem ncard_locatingPartition_goodNontrivialPart [Fintype V] (G : SimpleGraph V) (A : Set V) :
    (G.locatingPartition A (goodNontrivialPart G A)).ncard = goodNontrivialCount G A := by
  rw [locatingPartition_goodNontrivialPart, goodNontrivialCount_def]

/-- `goodNontrivialCount G A = 0` if and only if `A` is a locating set of `G`. -/
theorem goodNontrivialCount_eq_zero_iff_isLocatingSet [Fintype V] {G : SimpleGraph V}
    {A : Set V} : goodNontrivialCount G A = 0 ↔ G.IsLocatingSet A := by
  rw [goodNontrivialCount_def, Set.ncard_eq_zero,
    isLocatingSet_iff_nontrivialLocatingClasses_eq_empty]

/-- `goodNontrivialPart G A = ∅` if and only if `goodNontrivialCount G A = 0`. -/
theorem goodNontrivialPart_eq_empty_iff_goodNontrivialCount_eq_zero [Fintype V]
    {G : SimpleGraph V} {A : Set V} :
    goodNontrivialPart G A = ∅ ↔ goodNontrivialCount G A = 0 := by
  rw [goodNontrivialPart_def, goodNontrivialCount_def, Set.ncard_eq_zero, Set.sUnion_eq_empty]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · exact (mem_nontrivialLocatingClasses_iff.mp hU).2.nonempty.ne_empty (h U hU)
  · simp [h] at hU

/-- `(goodNontrivialPart G A).Nonempty` if and only if `1 ≤ goodNontrivialCount G A`. -/
theorem goodNontrivialPart_nonempty_iff_one_le_goodNontrivialCount [Fintype V]
    {G : SimpleGraph V} {A : Set V} :
    (goodNontrivialPart G A).Nonempty ↔ 1 ≤ goodNontrivialCount G A := by
  rw [Set.nonempty_iff_ne_empty, ne_eq,
    goodNontrivialPart_eq_empty_iff_goodNontrivialCount_eq_zero]
  omega

/-- `0 < goodNontrivialCount G A` if and only if `(goodNontrivialPart G A).Nonempty`. -/
theorem zero_lt_goodNontrivialCount_iff_goodNontrivialPart_nonempty [Fintype V]
    {G : SimpleGraph V} {A : Set V} :
    0 < goodNontrivialCount G A ↔ (goodNontrivialPart G A).Nonempty := by
  rw [goodNontrivialPart_nonempty_iff_one_le_goodNontrivialCount]
  omega

/-- Because every nontrivial class contains at least two vertices,
`2 * goodNontrivialCount G A ≤ (goodNontrivialPart G A).ncard`. -/
theorem two_mul_goodNontrivialCount_le_ncard_goodNontrivialPart [Fintype V] (G : SimpleGraph V)
    (A : Set V) : 2 * goodNontrivialCount G A ≤ (goodNontrivialPart G A).ncard := by
  classical
  let F : Finset (Set V) := (G.nontrivialLocatingClasses A Aᶜ).toFinset
  have hcount : goodNontrivialCount G A = F.card := by
    rw [goodNontrivialCount_def, Set.ncard_eq_toFinset_card']
  have hbiUnion : (goodNontrivialPart G A).toFinset = F.biUnion fun U ↦ U.toFinset := by
    ext v; simp only [Set.mem_toFinset, Finset.mem_biUnion, F, goodNontrivialPart_def,
      Set.mem_sUnion]
  have hdisj : (F : Set (Set V)).PairwiseDisjoint fun U ↦ U.toFinset := fun U₁ h₁ U₂ h₂ hne ↦
    Set.disjoint_toFinset.mpr ((G.pairwiseDisjoint_locatingPartition A Aᶜ)
      (nontrivialLocatingClasses_subset_locatingPartition (Set.mem_toFinset.mp h₁))
      (nontrivialLocatingClasses_subset_locatingPartition (Set.mem_toFinset.mp h₂)) hne)
  have htwo : ∀ U ∈ F, 2 ≤ U.toFinset.card := fun U hU ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := (mem_nontrivialLocatingClasses_iff.mp (Set.mem_toFinset.mp hU)).2
    exact Finset.one_lt_card.mpr ⟨x, Set.mem_toFinset.mpr hx, y, Set.mem_toFinset.mpr hy, hxy⟩
  have hsum : 2 * F.card ≤ ∑ U ∈ F, U.toFinset.card := by
    calc 2 * F.card = ∑ _U ∈ F, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ U ∈ F, U.toFinset.card := Finset.sum_le_sum htwo
  rwa [hcount, Set.ncard_eq_toFinset_card', hbiUnion, Finset.card_biUnion hdisj]

/-- Every subset `A` admits a set of representatives for its nontrivial locating classes on
`Aᶜ`. -/
theorem exists_isGoodNontrivialRepSet (G : SimpleGraph V) (A : Set V) :
    ∃ R_B, IsGoodNontrivialRepSet G A R_B := by
  obtain ⟨R_B, hRB⟩ := G.exists_isLocatingRepSet A (goodNontrivialPart G A)
  rw [isLocatingRepSet_iff, locatingPartition_goodNontrivialPart] at hRB
  exact ⟨R_B, isGoodNontrivialRepSet_iff.mpr hRB⟩

/-- Any set of representatives `R_B` for `G.nontrivialLocatingClasses A Aᶜ` is contained in
`goodNontrivialPart G A`. -/
theorem IsGoodNontrivialRepSet.subset {G : SimpleGraph V} {A R_B : Set V}
    (hRB : IsGoodNontrivialRepSet G A R_B) : R_B ⊆ goodNontrivialPart G A :=
  (isGoodNontrivialRepSet_iff.mp hRB).1

/-- Any set of representatives `R_B` for `G.nontrivialLocatingClasses A Aᶜ` is a set of
representatives for `G.locatingPartition A (goodNontrivialPart G A)`. -/
theorem IsGoodNontrivialRepSet.isLocatingRepSet_goodNontrivialPart {G : SimpleGraph V}
    {A R_B : Set V} (hRB : IsGoodNontrivialRepSet G A R_B) :
    G.IsLocatingRepSet A (goodNontrivialPart G A) R_B := by
  rw [isLocatingRepSet_iff, locatingPartition_goodNontrivialPart]
  exact isGoodNontrivialRepSet_iff.mp hRB

/-- Every set of representatives `R_B` for `G.nontrivialLocatingClasses A Aᶜ` has cardinality
`goodNontrivialCount G A`. -/
theorem IsGoodNontrivialRepSet.ncard_eq [Fintype V] {G : SimpleGraph V} {A R_B : Set V}
    (hRB : IsGoodNontrivialRepSet G A R_B) : R_B.ncard = goodNontrivialCount G A := by
  rw [hRB.isLocatingRepSet_goodNontrivialPart.ncard_eq,
    ncard_locatingPartition_goodNontrivialPart G A]

/-- Adjoining `goodTrivialPart G A` to a nontrivial-class representative set `R_B` produces a
full set of representatives for `G.locatingPartition A Aᶜ`. -/
theorem IsGoodNontrivialRepSet.isLocatingRepSet_union_goodTrivialPart {G : SimpleGraph V}
    {A R_B : Set V} (hRB : IsGoodNontrivialRepSet G A R_B) :
    G.IsLocatingRepSet A Aᶜ (R_B ∪ goodTrivialPart G A) := by
  rw [isLocatingRepSet_iff]
  refine ⟨Set.union_subset (hRB.subset.trans goodNontrivialPart_subset_compl)
    goodTrivialPart_subset_compl, fun U hU ↦ ?_⟩
  by_cases hnt : U.Nontrivial
  · have hUnt : U ∈ G.nontrivialLocatingClasses A Aᶜ :=
      mem_nontrivialLocatingClasses_iff.mpr ⟨hU, hnt⟩
    obtain ⟨r, ⟨hrRB, hrU⟩, huniq⟩ := (isGoodNontrivialRepSet_iff.mp hRB).2 U hUnt
    refine ⟨r, ⟨Or.inl hrRB, hrU⟩, fun x ⟨hx_union, hxU⟩ ↦ huniq x ⟨?_, hxU⟩⟩
    refine hx_union.resolve_right fun hxC ↦ ?_
    rw [goodTrivialPart_def, Set.mem_sdiff, goodNontrivialPart_def, Set.mem_sUnion] at hxC
    exact hxC.2 ⟨U, hUnt, hxU⟩
  · obtain ⟨c, hcU⟩ := nonempty_of_mem_locatingPartition hU
    have hsub : U.Subsingleton := Set.not_nontrivial_iff.mp hnt
    have hcC : c ∈ goodTrivialPart G A := by
      rw [goodTrivialPart_def, Set.mem_sdiff, goodNontrivialPart_def, Set.mem_sUnion]
      refine ⟨subset_of_mem_locatingPartition hU hcU, fun ⟨W, hW, hcW⟩ ↦ hnt ?_⟩
      have hUW : U = W := (G.pairwiseDisjoint_locatingPartition A Aᶜ).elim hU
        (nontrivialLocatingClasses_subset_locatingPartition hW)
        (Set.not_disjoint_iff.mpr ⟨c, hcU, hcW⟩)
      exact hUW ▸ (mem_nontrivialLocatingClasses_iff.mp hW).2
    exact ⟨c, ⟨Or.inr hcC, hcU⟩, fun x ⟨_, hxU⟩ ↦ hsub hxU hcU⟩

/-- For any nontrivial-class representative set `R_B` of `A`, the complement of
`R_B ∪ goodTrivialPart G A` equals `A ∪ (goodNontrivialPart G A \ R_B)`. -/
theorem IsGoodNontrivialRepSet.compl_union_goodTrivialPart {G : SimpleGraph V} {A R_B : Set V}
    (hRB : IsGoodNontrivialRepSet G A R_B) :
    (R_B ∪ goodTrivialPart G A)ᶜ = A ∪ (goodNontrivialPart G A \ R_B) := by
  ext x
  have hxR : x ∈ R_B → x ∉ A := fun h hxA ↦ goodNontrivialPart_subset_compl (hRB.subset h) hxA
  rw [goodTrivialPart_def]
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not]
  tauto

/-- Every finite graph `G` possesses a good locating set `A` maximizing `goodNontrivialCount G`
among all good locating sets of `G`. -/
theorem exists_isGoodLocatingSet_forall_goodNontrivialCount_le [Fintype V] (G : SimpleGraph V) :
    ∃ A : Set V, IsGoodLocatingSet G A ∧
      ∀ A' : Set V, IsGoodLocatingSet G A' →
        goodNontrivialCount G A' ≤ goodNontrivialCount G A := by
  classical
  let goodFinsets : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ IsGoodLocatingSet G (S : Set V)
  obtain ⟨A₀, hA₀⟩ := exists_isGoodLocatingSet G
  have hne : goodFinsets.Nonempty :=
    ⟨A₀.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hA₀⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ :=
    Finset.exists_max_image goodFinsets
      (fun T : Finset V ↦ goodNontrivialCount G (T : Set V)) hne
  refine ⟨(S : Set V), (Finset.mem_filter.mp hS_mem).2, fun A' hA' ↦ ?_⟩
  simpa only [Set.coe_toFinset] using
    hS_max A'.toFinset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hA'⟩)

end GoodDecomposition

/-! ### 2. Good-Set Duality and Dual Nontrivial Vertices -/

section GoodDuality

variable {V : Type*}

/-- **Good-set duality**: if `A` is a good locating set of `G` and `R_B` is a set of
representatives for `G.nontrivialLocatingClasses A Aᶜ`, then `R_B ∪ goodTrivialPart G A` is
also a good locating set of `G`. -/
theorem IsGoodLocatingSet.dual_isGoodLocatingSet [Fintype V] {G : SimpleGraph V} {A R_B : Set V}
    (hA : IsGoodLocatingSet G A) (hRB : IsGoodNontrivialRepSet G A R_B) :
    IsGoodLocatingSet G (R_B ∪ goodTrivialPart G A) :=
  isGoodLocatingSet_of_isLocatingRepSet hA.bipartitionLocatingPower_eq
    hRB.isLocatingRepSet_union_goodTrivialPart

/-- For any good locating set `A` and nontrivial-class representative set `R_B`, the union
`A ∪ (goodNontrivialPart G A \ R_B)` is a locating set of `G`. -/
theorem IsGoodLocatingSet.isLocatingSet_union_goodNontrivialPart_sdiff [Fintype V]
    {G : SimpleGraph V} {A R_B : Set V} (hA : IsGoodLocatingSet G A)
    (hRB : IsGoodNontrivialRepSet G A R_B) :
    G.IsLocatingSet (A ∪ (goodNontrivialPart G A \ R_B)) := by
  rw [← hRB.compl_union_goodTrivialPart]
  exact (hA.dual_isGoodLocatingSet hRB).isLocatingSet_compl

/-- For any good locating set `A`, the outside union
`goodNontrivialPart G A ∪ goodTrivialPart G A` is a locating set of `G`. -/
theorem IsGoodLocatingSet.isLocatingSet_goodNontrivialPart_union_goodTrivialPart [Fintype V]
    {G : SimpleGraph V} {A : Set V} (hA : IsGoodLocatingSet G A) :
    G.IsLocatingSet (goodNontrivialPart G A ∪ goodTrivialPart G A) := by
  rw [goodNontrivialPart_union_goodTrivialPart]
  exact hA.isLocatingSet_compl

/-- The subset of `A` consisting of vertices lying in nontrivial classes of the dual good set
`R_B ∪ goodTrivialPart G A`. -/
def goodDualNontrivialVertices (G : SimpleGraph V) (A R_B : Set V) : Set V :=
  A ∩ goodNontrivialPart G (R_B ∪ goodTrivialPart G A)

theorem goodDualNontrivialVertices_def (G : SimpleGraph V) (A R_B : Set V) :
    goodDualNontrivialVertices G A R_B =
      A ∩ goodNontrivialPart G (R_B ∪ goodTrivialPart G A) := by rfl

/-- `goodDualNontrivialVertices G A R_B` is contained in `A`. -/
theorem goodDualNontrivialVertices_subset {G : SimpleGraph V} {A R_B : Set V} :
    goodDualNontrivialVertices G A R_B ⊆ A :=
  (goodDualNontrivialVertices_def G A R_B).symm ▸ Set.inter_subset_left

/-- For a good locating set `A` and nontrivial-class representative set `R_B`, distinct vertices of
`A` lie in distinct `(R_B ∪ goodTrivialPart G A)`-classes, so
`(goodDualNontrivialVertices G A R_B).ncard ≤
goodNontrivialCount G (R_B ∪ goodTrivialPart G A)`. -/
theorem IsGoodLocatingSet.ncard_goodDualNontrivialVertices_le_dual [Fintype V]
    {G : SimpleGraph V} {A R_B : Set V} (hA : IsGoodLocatingSet G A)
    (hRB : IsGoodNontrivialRepSet G A R_B) :
    (goodDualNontrivialVertices G A R_B).ncard ≤
      goodNontrivialCount G (R_B ∪ goodTrivialPart G A) := by
  let D : Set V := R_B ∪ goodTrivialPart G A
  rw [goodDualNontrivialVertices_def, goodNontrivialCount_def]
  refine Set.ncard_le_ncard_of_injOn (G.locatingClass D Dᶜ) (fun a ⟨_, haD⟩ ↦ ?_)
    fun a₁ ⟨ha₁A, ha₁D⟩ a₂ ⟨ha₂A, ha₂D⟩ heq ↦ by_contra fun hne ↦ ?_
  · obtain ⟨W, hW, haW⟩ := Set.mem_sUnion.mp (goodNontrivialPart_def G D ▸ haD)
    rwa [locatingClass_eq_of_mem_of_mem_locatingPartition
      (nontrivialLocatingClasses_subset_locatingPartition hW) haW]
  · have hrelD : G.locatingRel D a₁ a₂ :=
      (locatingClass_eq_iff (goodNontrivialPart_subset_compl ha₁D)).mp heq
    have hdistAc : G.Distinguishes Aᶜ a₁ a₂ :=
      isLocatingSet_iff_distinguishes.mp hA.isLocatingSet_compl
        (fun h ↦ h ha₁A) (fun h ↦ h ha₂A) hne
    obtain ⟨w, hwAc, hw_adj⟩ := distinguishes_iff_exists.mp hdistAc
    obtain ⟨r, hrD, hrw⟩ := hRB.isLocatingRepSet_union_goodTrivialPart.exists_mem_locatingRel hwAc
    have h1 := Set.ext_iff.mp (locatingRel_iff.mp hrw) a₁
    have h2 := Set.ext_iff.mp (locatingRel_iff.mp hrw) a₂
    simp only [Set.mem_inter_iff, mem_neighborSet, ha₁A, ha₂A, and_true] at h1 h2
    exact not_locatingRel_iff_distinguishes.mpr
      (distinguishes_iff_exists.mpr ⟨r, hrD, by rwa [h1, h2]⟩) hrelD

/-- When a good locating set `A` maximizes `goodNontrivialCount G` over all good locating sets of
`G`, `(goodDualNontrivialVertices G A R_B).ncard ≤ goodNontrivialCount G A` for every
nontrivial-class representative set `R_B`. -/
theorem IsGoodLocatingSet.ncard_goodDualNontrivialVertices_le [Fintype V]
    {G : SimpleGraph V} {A R_B : Set V} (hA : IsGoodLocatingSet G A)
    (hkmax : ∀ A₂ : Set V, IsGoodLocatingSet G A₂ →
      goodNontrivialCount G A₂ ≤ goodNontrivialCount G A)
    (hRB : IsGoodNontrivialRepSet G A R_B) :
    (goodDualNontrivialVertices G A R_B).ncard ≤ goodNontrivialCount G A :=
  (hA.ncard_goodDualNontrivialVertices_le_dual hRB).trans
    (hkmax (R_B ∪ goodTrivialPart G A) (hA.dual_isGoodLocatingSet hRB))

end GoodDuality

/-! ### 3. Twin-Free Separation by the Trivial Outside Part -/

section TwinFreeUnion

variable {V : Type*}

private lemma locatingPower_lt_locatingPower_insert [Fintype V] {G : SimpleGraph V}
    {A U_v : Set V} {v b b' : V}
    (hUv : U_v ∈ G.nontrivialLocatingClasses A Aᶜ) (hvUv : v ∈ U_v)
    (hbAc : b ∈ Aᶜ) (hb'Ac : b' ∈ Aᶜ) (hvb : v ≠ b) (hvb' : v ≠ b')
    (hrel : G.locatingRel A b b') (hv_adj : ¬ (G.Adj v b ↔ G.Adj v b')) :
    G.locatingPower A < G.locatingPower (insert v A) := by
  obtain ⟨u₀, hu₀Uv, hu₀v⟩ := (mem_nontrivialLocatingClasses_iff.mp hUv).2.exists_ne v
  obtain ⟨R, hR, hRUv⟩ := exists_isLocatingRepSet_inter_eq_singleton
    (nontrivialLocatingClasses_subset_locatingPartition hUv) hu₀Uv
  have hvR : v ∉ R := fun hvR ↦ hu₀v (Set.mem_singleton_iff.mp (hRUv ▸ ⟨hvR, hvUv⟩)).symm
  have hR_sub : R ⊆ (insert v A)ᶜ := by
    rintro r hr (rfl | hrA); exacts [hvR hr, hR.subset hr hrA]
  have hb_ins : b ∈ (insert v A)ᶜ := by
    rintro (rfl | hbA); exacts [hvb rfl, hbAc hbA]
  have hb'_ins : b' ∈ (insert v A)ᶜ := by
    rintro (rfl | hb'A); exacts [hvb' rfl, hb'Ac hb'A]
  obtain ⟨r_b, hr_bR, hr_b_rel⟩ := hR.exists_mem_locatingRel hbAc
  have hnot_both : ¬ (G.locatingRel (insert v A) r_b b ∧ G.locatingRel (insert v A) r_b b') :=
    fun ⟨h1, h2⟩ ↦ not_locatingRel_iff_distinguishes.mpr
      (distinguishes_iff_exists.mpr ⟨v, Set.mem_insert v A, hv_adj⟩)
      (LocatingRel.trans (LocatingRel.symm h1) h2)
  have hex_w : ∃ w ∈ (insert v A)ᶜ, ∀ r ∈ R, ¬ G.locatingRel (insert v A) r w := by
    by_cases hrb_b : G.locatingRel (insert v A) r_b b
    · have hrb_b' : ¬ G.locatingRel (insert v A) r_b b' := fun h2 ↦ hnot_both ⟨hrb_b, h2⟩
      refine ⟨b', hb'_ins, fun r hr hrel_ins ↦ ?_⟩
      rcases eq_or_ne r r_b with rfl | hne_r
      · exact hrb_b' hrel_ins
      · exact not_locatingRel_iff_distinguishes.mpr (hR.distinguishes_of_ne hr hr_bR hne_r)
          (LocatingRel.trans (LocatingRel.anti (Set.subset_insert v A) hrel_ins)
            (LocatingRel.trans (LocatingRel.symm hrel) (LocatingRel.symm hr_b_rel)))
    · refine ⟨b, hb_ins, fun r hr hrel_ins ↦ ?_⟩
      rcases eq_or_ne r r_b with rfl | hne_r
      · exact hrb_b hrel_ins
      · exact not_locatingRel_iff_distinguishes.mpr (hR.distinguishes_of_ne hr hr_bR hne_r)
          (LocatingRel.trans (LocatingRel.anti (Set.subset_insert v A) hrel_ins)
            (LocatingRel.symm hr_b_rel))
  obtain ⟨w, hw_ins, hw_sep⟩ := hex_w
  have hwR : w ∉ R := fun hwR ↦ hw_sep w hwR (G.locatingRel_refl _ w)
  have hins_sub : insert w R ⊆ (insert v A)ᶜ := Set.insert_subset hw_ins hR_sub
  have hinj : (insert w R).ncard ≤ (G.locatingPartition (insert v A) (insert v A)ᶜ).ncard := by
    refine Set.ncard_le_ncard_of_injOn (G.locatingClass (insert v A) (insert v A)ᶜ)
      (fun x hx ↦ locatingClass_mem_locatingPartition (hins_sub hx)) fun x hx y hy heq ↦ ?_
    have hrel_xy : G.locatingRel (insert v A) x y := (locatingClass_eq_iff (hins_sub hx)).mp heq
    rcases Set.mem_insert_iff.mp hx with rfl | hxR <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyR
    · rfl
    · exact (hw_sep y hyR (LocatingRel.symm hrel_xy)).elim
    · exact (hw_sep x hxR hrel_xy).elim
    · exact by_contra fun hxy ↦ not_locatingRel_iff_distinguishes.mpr
        (hR.distinguishes_of_ne hxR hyR hxy) (LocatingRel.anti (Set.subset_insert v A) hrel_xy)
  rw [locatingPower_def, ← hR.ncard_eq, locatingPower_def]
  have hcard : (insert w R).ncard = R.ncard + 1 := Set.ncard_insert_of_notMem hwR
  omega

/-- In a finite twin-free graph `G`, if `A` is a good locating set and `b ≠ b'` in
`goodNontrivialPart G A` satisfy `G.locatingRel A b b'`, then `goodTrivialPart G A` distinguishes
`b` from `b'`. -/
theorem IsGoodLocatingSet.distinguishes_goodTrivialPart_of_locatingRel [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) {A : Set V} (hA : IsGoodLocatingSet G A)
    {b b' : V} (hb : b ∈ goodNontrivialPart G A) (hb' : b' ∈ goodNontrivialPart G A)
    (hne : b ≠ b') (hrel : G.locatingRel A b b') :
    G.Distinguishes (goodTrivialPart G A) b b' := by
  have hbAc : b ∈ Aᶜ := goodNontrivialPart_subset_compl hb
  have hb'Ac : b' ∈ Aᶜ := goodNontrivialPart_subset_compl hb'
  have hnot_eq : G.neighborSet b \ {b'} ≠ G.neighborSet b' \ {b} :=
    fun heq ↦ hne (isTwinFreeGraph_iff.mp hG heq)
  obtain ⟨v, hv_diff⟩ := not_forall.mp (Set.ext_iff.not.mp hnot_eq)
  have hvb : v ≠ b := by rintro rfl; exact hv_diff (by simp)
  have hvb' : v ≠ b' := by rintro rfl; exact hv_diff (by simp)
  have hv_adj : ¬ (G.Adj v b ↔ G.Adj v b') := by
    simpa only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, hvb, hvb',
      not_false_eq_true, and_true, G.adj_comm] using hv_diff
  have hvAc : v ∈ Aᶜ := fun hvA ↦
    not_locatingRel_iff_distinguishes.mpr (distinguishes_iff_exists.mpr ⟨v, hvA, hv_adj⟩) hrel
  by_cases hvB : v ∈ goodNontrivialPart G A
  · obtain ⟨U_v, hUv, hvUv⟩ := Set.mem_sUnion.mp (goodNontrivialPart_def G A ▸ hvB)
    have hlt := locatingPower_lt_locatingPower_insert hUv hvUv hbAc hb'Ac hvb hvb' hrel hv_adj
    have hcompl_eq : (insert v A)ᶜ = Aᶜ \ {v} := by ext x; simp [and_comm]
    have hle_compl : G.locatingPower Aᶜ ≤ G.locatingPower (insert v A)ᶜ :=
      hcompl_eq ▸
        locatingPower_compl_le_locatingPower_compl_sdiff_singleton_of_mem_nontrivial hUv hvUv
    have hmax := bipartitionLocatingPower_le_maxBipartitionLocatingPower G (insert v A)
    have hA_max := hA.bipartitionLocatingPower_eq
    rw [bipartitionLocatingPower_def] at hmax hA_max
    omega
  · exact distinguishes_iff_exists.mpr ⟨v, goodTrivialPart_def G A ▸ ⟨hvAc, hvB⟩, hv_adj⟩

/-- In a finite twin-free graph `G`, for every good locating set `A`, the union
`A ∪ goodTrivialPart G A` is a locating set of `G`. -/
theorem IsGoodLocatingSet.isLocatingSet_self_union_goodTrivialPart [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTwinFreeGraph) {A : Set V} (hA : IsGoodLocatingSet G A) :
    G.IsLocatingSet (A ∪ goodTrivialPart G A) := by
  refine isLocatingSet_iff_distinguishes.mpr fun b hb b' hb' hne ↦ ?_
  rw [Set.mem_union, not_or] at hb hb'
  have hbB : b ∈ goodNontrivialPart G A :=
    by_contra fun h ↦ hb.2 (goodTrivialPart_def G A ▸ ⟨hb.1, h⟩)
  have hb'B : b' ∈ goodNontrivialPart G A :=
    by_contra fun h ↦ hb'.2 (goodTrivialPart_def G A ▸ ⟨hb'.1, h⟩)
  by_cases hrel : G.locatingRel A b b'
  · exact (hA.distinguishes_goodTrivialPart_of_locatingRel hG hbB hb'B hne hrel).mono
      Set.subset_union_right
  · exact (not_locatingRel_iff_distinguishes.mp hrel).mono Set.subset_union_left

end TwinFreeUnion

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- On `pathGraph 4`, the good locating set `{0, 3}` has `goodNontrivialCount = 0`. -/
theorem goodNontrivialCount_pathGraph_four_ends :
    goodNontrivialCount (pathGraph 4) ({0, 3} : Set (Fin 4)) = 0 :=
  goodNontrivialCount_eq_zero_iff_isLocatingSet.mpr isLocatingSet_pathGraph_four_ends.1

/-- On `⊤ : SimpleGraph (Fin 3)`, the good locating set `{0}` has `goodNontrivialCount = 1`,
witnessing `goodNontrivialCount > 0` on a good locating set. -/
theorem goodNontrivialCount_top_fin_three_singleton :
    goodNontrivialCount (⊤ : SimpleGraph (Fin 3)) ({0} : Set (Fin 3)) = 1 := by
  have hcompl_card : ({0} : Set (Fin 3))ᶜ.ncard = 2 := by
    have hsum : ({0} : Set (Fin 3)).ncard + ({0} : Set (Fin 3))ᶜ.ncard = 3 := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
        Set.ncard_add_ncard_compl ({0} : Set (Fin 3))
    rw [Set.ncard_singleton] at hsum; omega
  have hle :
      2 * goodNontrivialCount (⊤ : SimpleGraph (Fin 3)) ({0} : Set (Fin 3)) ≤ 2 :=
    (two_mul_goodNontrivialCount_le_ncard_goodNontrivialPart
        (⊤ : SimpleGraph (Fin 3)) {0}).trans
      ((Set.ncard_le_ncard goodNontrivialPart_subset_compl).trans_eq hcompl_card)
  have hne0 :
      goodNontrivialCount (⊤ : SimpleGraph (Fin 3)) ({0} : Set (Fin 3)) ≠ 0 := fun h0 ↦ by
    have hloc := goodNontrivialCount_eq_zero_iff_isLocatingSet.mp h0
    have hbp :
        bipartitionLocatingPower (⊤ : SimpleGraph (Fin 3)) ({0} : Set (Fin 3)) = 3 := by
      simpa only [Fintype.card_fin] using bipartitionLocatingPower_eq_card_iff.mpr
        ⟨hloc, (⊤ : SimpleGraph (Fin 3)).isLocatingSet_compl_singleton 0⟩
    have hmax := isGoodLocatingSet_top_fin_three_singleton.bipartitionLocatingPower_eq
    rw [hbp, maxBipartitionLocatingPower_top_fin_three] at hmax; omega
  omega

end ConcreteWitnesses

end Papers.arxiv_2405_18162
