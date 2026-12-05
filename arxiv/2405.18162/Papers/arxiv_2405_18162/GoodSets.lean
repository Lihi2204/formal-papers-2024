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

public import PaperLib.Combinatorics.Domination.Locating
public import PaperLib.Combinatorics.Domination.LocatingPartition
public import PaperLib.Combinatorics.Domination.LocatingPower

/-!
# Bipartition Locating Power and Good Locating Sets

Formalization under standard Lean axioms of the bipartition locating power functional, maximum
bipartition locating power, good locating sets, subset-thinning monotonicity (Claim 2.1), and
existence of good locating sets (Claim 2.2) from Section 2 (`lines 101–152`, together with the
bipartition questions at `lines 75–77` and `278–281`) of Nicolas Bousquet, Quentin Chuet,
Victor Falgas–Ravry, Amaury Jacques, and Laure Morelle, *A note on locating-dominating sets in
twin-free graphs* (`rev.tex`, `arXiv:2405.18162v2`).

## Main declarations

- **Bipartition locating power and maximum**:
  `bipartitionLocatingPower`, `bipartitionLocatingPower_def`, `bipartitionLocatingPower_compl`,
  `bipartitionLocatingPower_image_eq_of_iso`, `bipartitionLocatingPower_le_card`,
  `bipartitionLocatingPower_eq_card_iff`, `maxBipartitionLocatingPower`,
  `maxBipartitionLocatingPower_def`, `bipartitionLocatingPower_le_maxBipartitionLocatingPower`,
  `exists_bipartitionLocatingPower_eq_maxBipartitionLocatingPower`,
  `maxBipartitionLocatingPower_eq_of_iso`, `maxBipartitionLocatingPower_le_card`,
  `maxBipartitionLocatingPower_eq_card_iff_hasLocatingBipartition`,
  `maxBipartitionLocatingPower_pathGraph_four`.
- **Good locating sets, class thinning, and existence**:
  `IsGoodLocatingSet`, `isGoodLocatingSet_def`, `isGoodLocatingSet_iff`,
  `IsGoodLocatingSet.bipartitionLocatingPower_eq`,
  `IsGoodLocatingSet.locatingPower_compl_eq_ncard`, `IsGoodLocatingSet.isLocatingSet_compl`,
  `isGoodLocatingSet_iff_isLocatingSet_compl`,
  `isGoodLocatingSet_iff_nontrivialLocatingClasses_compl_eq_empty`,
  `locatingPower_le_of_mem_nontrivialLocatingClasses`,
  `bipartitionLocatingPower_le_insert_of_mem_nontrivialLocatingClasses`,
  `isGoodLocatingSet_of_isLocatingRepSet`, `exists_isGoodLocatingSet`.
- **Concrete witnesses**:
  `isLocatingSet_pathGraph_four_ends`, `isGoodLocatingSet_pathGraph_four_ends`,
  `two_le_bipartitionLocatingPower_top_fin_three_singleton`,
  `maxBipartitionLocatingPower_top_fin_three`, `isGoodLocatingSet_top_fin_three_singleton`.

## Source correspondence

Read against `rev.tex` (`lines 75–77`, `101–152`, `278–281`):
- `\label{question: partition locating sets}` (Question 1.4, `lines 75–77`),
  `\label{question: maximising locating powers over bipartitions}` (Question 3.1,
  `lines 278–281`), and $s(A) + s(\overline{A})$ with
  $S = \max_{A \subseteq V(G)} (s(A) + s(\overline{A}))$ (`lines 101–105`):
  `bipartitionLocatingPower`, `maxBipartitionLocatingPower`, `bipartitionLocatingPower_le_card`,
  `bipartitionLocatingPower_eq_card_iff`, `maxBipartitionLocatingPower_le_card`,
  `maxBipartitionLocatingPower_eq_card_iff_hasLocatingBipartition`,
  `maxBipartitionLocatingPower_pathGraph_four`.
- Good sets (`lines 108–113`): `IsGoodLocatingSet`,
  `IsGoodLocatingSet.bipartitionLocatingPower_eq`,
  `IsGoodLocatingSet.locatingPower_compl_eq_ncard`, `IsGoodLocatingSet.isLocatingSet_compl`,
  `isGoodLocatingSet_iff_isLocatingSet_compl`,
  `isGoodLocatingSet_iff_nontrivialLocatingClasses_compl_eq_empty`.
- `\label{claim: potato thinning}` (Claim 2.1, `lines 122–138`, together with the single-vertex
  insertion bound): `locatingPower_le_of_mem_nontrivialLocatingClasses`,
  `bipartitionLocatingPower_le_insert_of_mem_nontrivialLocatingClasses`.
- `\label{claim: there exist good sets}` (Claim 2.2, `lines 140–152`):
  `isGoodLocatingSet_of_isLocatingRepSet`, `exists_isGoodLocatingSet`.
-/

public section

namespace Papers.arxiv_2405_18162

open SimpleGraph
open scoped Finset

/-! ### 1. Bipartition Locating Power and Maximum -/

section BipartitionLocatingPower

variable {V W : Type*}

/-- The **bipartition locating power** $s_G(A) + s_G(V \setminus A)$ of a vertex subset `A` in a
finite graph `G`. -/
noncomputable def bipartitionLocatingPower [Fintype V] (G : SimpleGraph V) (A : Set V) : ℕ :=
  G.locatingPower A + G.locatingPower Aᶜ

theorem bipartitionLocatingPower_def [Fintype V] (G : SimpleGraph V) (A : Set V) :
    bipartitionLocatingPower G A = G.locatingPower A + G.locatingPower Aᶜ := by rfl

/-- Bipartition locating power is symmetric under set complementation. -/
@[simp]
theorem bipartitionLocatingPower_compl [Fintype V] (G : SimpleGraph V) (A : Set V) :
    bipartitionLocatingPower G Aᶜ = bipartitionLocatingPower G A := by
  rw [bipartitionLocatingPower_def, compl_compl, add_comm, bipartitionLocatingPower_def]

/-- Graph isomorphisms preserve bipartition locating power under direct image. -/
theorem bipartitionLocatingPower_image_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (A : Set V) :
    bipartitionLocatingPower H (e '' A) = bipartitionLocatingPower G A := by
  have hcompl : ((e : V → W) '' A)ᶜ = (e : V → W) '' Aᶜ := by
    ext w; obtain ⟨v, rfl⟩ := e.surjective w; simp [e.injective.eq_iff]
  rw [bipartitionLocatingPower_def, bipartitionLocatingPower_def, hcompl,
    e.locatingPower_image_eq, e.locatingPower_image_eq]

/-- For every subset `A` of a finite graph `G`,
`bipartitionLocatingPower G A ≤ Fintype.card V`. -/
theorem bipartitionLocatingPower_le_card [Fintype V] (G : SimpleGraph V) (A : Set V) :
    bipartitionLocatingPower G A ≤ Fintype.card V := by
  have h1 := G.locatingPower_le_ncard_compl A
  have h2 : G.locatingPower Aᶜ ≤ A.ncard := by
    simpa only [compl_compl] using G.locatingPower_le_ncard_compl Aᶜ
  have hsum : Aᶜ.ncard + A.ncard = Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_compl_add_ncard A
  rw [bipartitionLocatingPower_def]
  omega

/-- A subset `A` achieves `bipartitionLocatingPower G A = Fintype.card V` if and only if both `A`
and `Aᶜ` are locating sets of `G`. -/
theorem bipartitionLocatingPower_eq_card_iff [Fintype V] {G : SimpleGraph V} {A : Set V} :
    bipartitionLocatingPower G A = Fintype.card V ↔ G.IsLocatingSet A ∧ G.IsLocatingSet Aᶜ := by
  have h1 := G.locatingPower_le_ncard_compl A
  have h2 : G.locatingPower Aᶜ ≤ A.ncard := by
    simpa only [compl_compl] using G.locatingPower_le_ncard_compl Aᶜ
  have hsum : Aᶜ.ncard + A.ncard = Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_compl_add_ncard A
  rw [bipartitionLocatingPower_def, ← locatingPower_eq_ncard_compl_iff_isLocatingSet,
    ← locatingPower_eq_ncard_compl_iff_isLocatingSet, compl_compl]
  omega

/-- The **maximum bipartition locating power**
$\max_{A \subseteq V} (s_G(A) + s_G(V \setminus A))$ of a finite graph `G`. -/
noncomputable def maxBipartitionLocatingPower [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ : Finset (Finset V)).sup fun S ↦ bipartitionLocatingPower G (S : Set V)

theorem maxBipartitionLocatingPower_def [Fintype V] (G : SimpleGraph V) :
    maxBipartitionLocatingPower G =
      (Finset.univ : Finset (Finset V)).sup fun S ↦ bipartitionLocatingPower G (S : Set V) := by
  rfl

/-- Every vertex subset `A` has bipartition locating power at most
`maxBipartitionLocatingPower G`. -/
theorem bipartitionLocatingPower_le_maxBipartitionLocatingPower [Fintype V] (G : SimpleGraph V)
    (A : Set V) : bipartitionLocatingPower G A ≤ maxBipartitionLocatingPower G := by
  classical
  rw [maxBipartitionLocatingPower_def]
  simpa only [Set.coe_toFinset] using
    Finset.le_sup (f := fun S : Finset V ↦ bipartitionLocatingPower G (S : Set V))
      (Finset.mem_univ A.toFinset)

/-- Every finite graph `G` admits a vertex subset `A` attaining
`maxBipartitionLocatingPower G`. -/
theorem exists_bipartitionLocatingPower_eq_maxBipartitionLocatingPower [Fintype V]
    (G : SimpleGraph V) :
    ∃ A : Set V, bipartitionLocatingPower G A = maxBipartitionLocatingPower G := by
  rw [maxBipartitionLocatingPower_def]
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset V))
    ⟨∅, Finset.mem_univ ∅⟩ fun S : Finset V ↦ bipartitionLocatingPower G (S : Set V)
  exact ⟨(S : Set V), hS.symm⟩

/-- Graph isomorphisms preserve the maximum bipartition locating power. -/
theorem maxBipartitionLocatingPower_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    maxBipartitionLocatingPower G = maxBipartitionLocatingPower H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA⟩ := exists_bipartitionLocatingPower_eq_maxBipartitionLocatingPower G
    rw [← hA, ← bipartitionLocatingPower_image_eq_of_iso e A]
    exact bipartitionLocatingPower_le_maxBipartitionLocatingPower H (e '' A)
  · obtain ⟨B, hB⟩ := exists_bipartitionLocatingPower_eq_maxBipartitionLocatingPower H
    rw [← hB, ← bipartitionLocatingPower_image_eq_of_iso e.symm B]
    exact bipartitionLocatingPower_le_maxBipartitionLocatingPower G (e.symm '' B)

/-- The maximum bipartition locating power of a finite graph `G` never exceeds `Fintype.card V`. -/
theorem maxBipartitionLocatingPower_le_card [Fintype V] (G : SimpleGraph V) :
    maxBipartitionLocatingPower G ≤ Fintype.card V := by
  rw [maxBipartitionLocatingPower_def]
  exact Finset.sup_le fun S _ ↦ bipartitionLocatingPower_le_card G (S : Set V)

/-- A finite graph `G` satisfies `maxBipartitionLocatingPower G = Fintype.card V` if and only if
`G` admits a locating bipartition. -/
theorem maxBipartitionLocatingPower_eq_card_iff_hasLocatingBipartition [Fintype V]
    {G : SimpleGraph V} :
    maxBipartitionLocatingPower G = Fintype.card V ↔ G.HasLocatingBipartition := by
  rw [hasLocatingBipartition_iff]
  refine ⟨fun h ↦ ?_, fun ⟨A, hA, hAc⟩ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := exists_bipartitionLocatingPower_eq_maxBipartitionLocatingPower G
    exact ⟨A, bipartitionLocatingPower_eq_card_iff.mp (hA.trans h)⟩
  · exact le_antisymm (maxBipartitionLocatingPower_le_card G)
      ((bipartitionLocatingPower_eq_card_iff.mpr ⟨hA, hAc⟩).symm.trans_le
        (bipartitionLocatingPower_le_maxBipartitionLocatingPower G A))

/-- The `4`-vertex path graph `pathGraph 4` has maximum bipartition locating power `4`. -/
theorem maxBipartitionLocatingPower_pathGraph_four :
    maxBipartitionLocatingPower (pathGraph 4) = 4 := by
  simpa only [Fintype.card_fin] using
    maxBipartitionLocatingPower_eq_card_iff_hasLocatingBipartition.mpr
      hasLocatingBipartition_pathGraph_four

end BipartitionLocatingPower

/-! ### 2. Good Locating Sets, Class Thinning, and Existence -/

section GoodLocatingSets

variable {V : Type*}

/-- A vertex subset `A` of a finite graph `G` is a **good locating set** if `A` attains
`maxBipartitionLocatingPower G` and `G.locatingPower Aᶜ = A.ncard`. -/
def IsGoodLocatingSet [Fintype V] (G : SimpleGraph V) (A : Set V) : Prop :=
  bipartitionLocatingPower G A = maxBipartitionLocatingPower G ∧ G.locatingPower Aᶜ = A.ncard

theorem isGoodLocatingSet_def [Fintype V] (G : SimpleGraph V) (A : Set V) :
    IsGoodLocatingSet G A =
      (bipartitionLocatingPower G A = maxBipartitionLocatingPower G ∧
        G.locatingPower Aᶜ = A.ncard) := by rfl

@[grind =]
theorem isGoodLocatingSet_iff [Fintype V] {G : SimpleGraph V} {A : Set V} :
    IsGoodLocatingSet G A ↔
      bipartitionLocatingPower G A = maxBipartitionLocatingPower G ∧
        G.locatingPower Aᶜ = A.ncard := Iff.rfl

/-- Every good locating set `A` attains `maxBipartitionLocatingPower G`. -/
theorem IsGoodLocatingSet.bipartitionLocatingPower_eq [Fintype V] {G : SimpleGraph V}
    {A : Set V} (hA : IsGoodLocatingSet G A) :
    bipartitionLocatingPower G A = maxBipartitionLocatingPower G := hA.1

/-- For every good locating set `A`, the complement `Aᶜ` has locating power `A.ncard`. -/
theorem IsGoodLocatingSet.locatingPower_compl_eq_ncard [Fintype V] {G : SimpleGraph V}
    {A : Set V} (hA : IsGoodLocatingSet G A) : G.locatingPower Aᶜ = A.ncard := hA.2

/-- For every good locating set `A` of `G`, its complement `Aᶜ` is a locating set of `G`. -/
theorem IsGoodLocatingSet.isLocatingSet_compl [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hA : IsGoodLocatingSet G A) : G.IsLocatingSet Aᶜ := by
  rw [← locatingPower_eq_ncard_compl_iff_isLocatingSet, compl_compl]
  exact hA.locatingPower_compl_eq_ncard

/-- A subset `A` is a good locating set of `G` if and only if `A` attains
`maxBipartitionLocatingPower G` and `Aᶜ` is a locating set of `G`. -/
theorem isGoodLocatingSet_iff_isLocatingSet_compl [Fintype V] {G : SimpleGraph V}
    {A : Set V} :
    IsGoodLocatingSet G A ↔
      bipartitionLocatingPower G A = maxBipartitionLocatingPower G ∧ G.IsLocatingSet Aᶜ := by
  rw [isGoodLocatingSet_iff, ← locatingPower_eq_ncard_compl_iff_isLocatingSet, compl_compl]

/-- A subset `A` is a good locating set of `G` if and only if `A` attains
`maxBipartitionLocatingPower G` and `G.locatingPartition Aᶜ A` has no nontrivial classes. -/
theorem isGoodLocatingSet_iff_nontrivialLocatingClasses_compl_eq_empty [Fintype V]
    {G : SimpleGraph V} {A : Set V} :
    IsGoodLocatingSet G A ↔
      bipartitionLocatingPower G A = maxBipartitionLocatingPower G ∧
        G.nontrivialLocatingClasses Aᶜ A = ∅ := by
  rw [isGoodLocatingSet_iff_isLocatingSet_compl,
    isLocatingSet_iff_nontrivialLocatingClasses_eq_empty, compl_compl]

/-- Moving all vertices except `u` out of a nontrivial class
`U ∈ G.nontrivialLocatingClasses A Aᶜ` from `Aᶜ` into `A` decreases neither `G.locatingPower Aᶜ`
nor `G.locatingPower A`. -/
theorem locatingPower_le_of_mem_nontrivialLocatingClasses [Fintype V] {G : SimpleGraph V}
    {A U : Set V} {u : V} (hU : U ∈ G.nontrivialLocatingClasses A Aᶜ) (hu : u ∈ U) :
    G.locatingPower Aᶜ ≤ G.locatingPower (Aᶜ \ (U \ {u})) ∧
      G.locatingPower A ≤ G.locatingPower (A ∪ (U \ {u})) :=
  ⟨locatingPower_compl_le_locatingPower_compl_sdiff
      (nontrivialLocatingClasses_subset_locatingPartition hU) hu,
    locatingPower_le_locatingPower_union_sdiff_singleton
      (nontrivialLocatingClasses_subset_locatingPartition hU) hu⟩

/-- Inserting a single vertex `u` from a nontrivial class `U ∈ G.nontrivialLocatingClasses A Aᶜ`
into `A` does not decrease `bipartitionLocatingPower G`. -/
theorem bipartitionLocatingPower_le_insert_of_mem_nontrivialLocatingClasses [Fintype V]
    {G : SimpleGraph V} {A U : Set V} {u : V}
    (hU : U ∈ G.nontrivialLocatingClasses A Aᶜ) (hu : u ∈ U) :
    bipartitionLocatingPower G A ≤ bipartitionLocatingPower G (insert u A) := by
  have hcompl : (insert u A)ᶜ = Aᶜ \ {u} := by ext x; simp [and_comm]
  rw [bipartitionLocatingPower_def, bipartitionLocatingPower_def, hcompl]
  exact Nat.add_le_add (locatingPower_le_locatingPower_insert_of_mem_nontrivial hU hu)
    (locatingPower_compl_le_locatingPower_compl_sdiff_singleton_of_mem_nontrivial hU hu)

/-- If `A` attains `maxBipartitionLocatingPower G` and `R` is any set of representatives for
`G.locatingPartition A Aᶜ`, then `R` is a good locating set of `G`. -/
theorem isGoodLocatingSet_of_isLocatingRepSet [Fintype V]
    {G : SimpleGraph V} {A R : Set V}
    (hmax : bipartitionLocatingPower G A = maxBipartitionLocatingPower G)
    (hR : G.IsLocatingRepSet A Aᶜ R) : IsGoodLocatingSet G R := by
  refine isGoodLocatingSet_iff_isLocatingSet_compl.mpr ⟨?_, hR.isLocatingSet_compl⟩
  refine le_antisymm (bipartitionLocatingPower_le_maxBipartitionLocatingPower G R) ?_
  have h1 := hR.locatingPower_compl_eq
  have h2 := hR.locatingPower_compl_le_locatingPower
  rw [← hmax, bipartitionLocatingPower_def, bipartitionLocatingPower_def]
  omega

/-- Every finite graph `G` possesses at least one good locating set. -/
theorem exists_isGoodLocatingSet [Fintype V] (G : SimpleGraph V) :
    ∃ A : Set V, IsGoodLocatingSet G A := by
  obtain ⟨A₀, hmax⟩ := exists_bipartitionLocatingPower_eq_maxBipartitionLocatingPower G
  obtain ⟨R, hR⟩ := G.exists_isLocatingRepSet A₀ A₀ᶜ
  exact ⟨R, isGoodLocatingSet_of_isLocatingRepSet hmax hR⟩

end GoodLocatingSets

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- In `pathGraph 4`, both `{0, 3}` and `{0, 3}ᶜ` are locating sets. -/
theorem isLocatingSet_pathGraph_four_ends :
    (pathGraph 4).IsLocatingSet ({0, 3} : Set (Fin 4)) ∧
      (pathGraph 4).IsLocatingSet ({0, 3} : Set (Fin 4))ᶜ := by
  refine ⟨isLocatingSet_iff_distinguishes.mpr fun u hu v hv huv ↦ ?_, ?_⟩
  · fin_cases u <;> fin_cases v <;>
      simp_all only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, or_true, true_or, not_true_eq_false, ne_eq]
    · exact distinguishes_iff_exists.mpr ⟨0, by simp, by simp [pathGraph_adj]⟩
    · exact distinguishes_iff_exists.mpr ⟨0, by simp, by simp [pathGraph_adj]⟩
  · have hcompl : ({0, 3} : Set (Fin 4))ᶜ = ({1, 2} : Set (Fin 4)) := by
      ext i; fin_cases i <;> simp
    rw [hcompl, isLocatingSet_iff_distinguishes]
    intro u hu v hv huv
    fin_cases u <;> fin_cases v <;>
      simp_all only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, or_true, true_or, not_true_eq_false, ne_eq]
    · exact distinguishes_iff_exists.mpr ⟨1, by simp, by simp [pathGraph_adj]⟩
    · exact distinguishes_iff_exists.mpr ⟨1, by simp, by simp [pathGraph_adj]⟩

/-- On the twin-free graph `pathGraph 4`, the endpoint pair `{0, 3}` is a good locating set. -/
theorem isGoodLocatingSet_pathGraph_four_ends :
    IsGoodLocatingSet (pathGraph 4) ({0, 3} : Set (Fin 4)) := by
  have ⟨hloc, hloc_compl⟩ := isLocatingSet_pathGraph_four_ends
  refine isGoodLocatingSet_iff_isLocatingSet_compl.mpr ⟨?_, hloc_compl⟩
  rw [maxBipartitionLocatingPower_pathGraph_four]
  simpa only [Fintype.card_fin] using bipartitionLocatingPower_eq_card_iff.mpr ⟨hloc, hloc_compl⟩

/-- On the complete graph `⊤ : SimpleGraph (Fin 3)`, the singleton `{0}` has bipartition locating
power at least `2`. -/
theorem two_le_bipartitionLocatingPower_top_fin_three_singleton :
    2 ≤ bipartitionLocatingPower (⊤ : SimpleGraph (Fin 3)) ({0} : Set (Fin 3)) := by
  have hcompl_loc : (⊤ : SimpleGraph (Fin 3)).IsLocatingSet ({0} : Set (Fin 3))ᶜ :=
    (⊤ : SimpleGraph (Fin 3)).isLocatingSet_compl_singleton 0
  have hpow_compl : (⊤ : SimpleGraph (Fin 3)).locatingPower ({0} : Set (Fin 3))ᶜ = 1 := by
    rw [hcompl_loc.locatingPower_eq, compl_compl, Set.ncard_singleton]
  have hne_univ : ({0} : Set (Fin 3)) ≠ Set.univ := fun heq ↦ by
    have hmem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := heq ▸ Set.mem_univ 1
    simp at hmem
  have hpow_pos : 0 < (⊤ : SimpleGraph (Fin 3)).locatingPower ({0} : Set (Fin 3)) :=
    Nat.pos_of_ne_zero (locatingPower_eq_zero_iff.not.mpr hne_univ)
  rw [bipartitionLocatingPower_def, hpow_compl]
  omega

/-- The complete graph `⊤ : SimpleGraph (Fin 3)` has maximum bipartition locating power `2`. -/
theorem maxBipartitionLocatingPower_top_fin_three :
    maxBipartitionLocatingPower (⊤ : SimpleGraph (Fin 3)) = 2 := by
  have hle3 : maxBipartitionLocatingPower (⊤ : SimpleGraph (Fin 3)) ≤ 3 := by
    simpa only [Fintype.card_fin] using
      maxBipartitionLocatingPower_le_card (⊤ : SimpleGraph (Fin 3))
  have hne3 : maxBipartitionLocatingPower (⊤ : SimpleGraph (Fin 3)) ≠ 3 := fun h3 ↦ by
    have hbp : (⊤ : SimpleGraph (Fin 3)).HasLocatingBipartition :=
      maxBipartitionLocatingPower_eq_card_iff_hasLocatingBipartition.mp
        (by simpa only [Fintype.card_fin] using h3)
    have hln := hbp.two_mul_locatingNumber_le
    rw [locatingNumber_top, Fintype.card_fin] at hln
    omega
  have hge2 : 2 ≤ maxBipartitionLocatingPower (⊤ : SimpleGraph (Fin 3)) :=
    two_le_bipartitionLocatingPower_top_fin_three_singleton.trans
      (bipartitionLocatingPower_le_maxBipartitionLocatingPower (⊤ : SimpleGraph (Fin 3)) {0})
  omega

/-- On the complete graph `⊤ : SimpleGraph (Fin 3)`, the singleton `{0}` is a good locating set. -/
theorem isGoodLocatingSet_top_fin_three_singleton :
    IsGoodLocatingSet (⊤ : SimpleGraph (Fin 3)) ({0} : Set (Fin 3)) := by
  refine isGoodLocatingSet_iff_isLocatingSet_compl.mpr
    ⟨?_, (⊤ : SimpleGraph (Fin 3)).isLocatingSet_compl_singleton 0⟩
  have hle :=
    bipartitionLocatingPower_le_maxBipartitionLocatingPower (⊤ : SimpleGraph (Fin 3)) {0}
  have hge := two_le_bipartitionLocatingPower_top_fin_three_singleton
  rw [maxBipartitionLocatingPower_top_fin_three] at hle ⊢
  omega

end ConcreteWitnesses

end Papers.arxiv_2405_18162
