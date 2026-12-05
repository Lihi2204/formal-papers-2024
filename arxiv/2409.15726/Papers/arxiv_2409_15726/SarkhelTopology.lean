module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Sun, "Some properties of selectively
   star-ccc spaces", arXiv:2409.15726, https://arxiv.org/abs/2409.15726. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Metacompact
public import Mathlib.Topology.WithTopology
public import Papers.arxiv_2409_15726.Defs

/-!
# General Sarkhel Refinement Topologies

This module develops the general Sarkhel-type refinement constructions $\tau_n$ (for $2n + 1$ dense
pieces) and $\tau_1'$ (for $2$ dense pieces) over an arbitrary base topological space `Z`, used in
Section 3 of Yuan Sun, *Some properties of selectively star-ccc spaces* (`arXiv:2409.15726`).

## Main declarations

- `Papers.arxiv_2409_15726.IsDensePartition`: dense pairwise-disjoint cover `Fin m → Set Z`.
- `Papers.arxiv_2409_15726.sarkhelEnvelope`, `Papers.arxiv_2409_15726.sarkhelBasis`,
  `Papers.arxiv_2409_15726.sarkhelTopology`, `Papers.arxiv_2409_15726.SarkhelSpace`: the
  $(2n + 1)$-piece Sarkhel refinement topology $\tau_n$ on `Z`, topological-basis proof,
  equivalence with open-interval generation on linearly ordered spaces, and transfer of `T2Space`
  and `FirstCountableTopology`.
- `Papers.arxiv_2409_15726.sarkhelPrimeOneEnvelope`,
  `Papers.arxiv_2409_15726.sarkhelPrimeOneBasis`,
  `Papers.arxiv_2409_15726.sarkhelPrimeOneTopology`,
  `Papers.arxiv_2409_15726.SarkhelPrimeOneSpace`: the $2$-piece Sarkhel refinement topology
  $\tau_1'$ and its basis, order-interval equivalence, and separation/countability transfer.
- `Papers.arxiv_2409_15726.isStarLindelof_one_sarkhelSpace`,
  `Papers.arxiv_2409_15726.isStarLindelof_two_sarkhelSpace`: positive $1$-SL and $2$-SL
  theorems over Lindelöf (in particular compact) base spaces.
- `Papers.arxiv_2409_15726.isSelectivelyStarCCC_one_of_ssl_sarkhelPrimeOneSpace`: general
  criterion deducing selective $1$-star-ccc from strong $1$-star-Lindelöfness on
  `SarkhelPrimeOneSpace Z A` when neighborhoods of countable subsets avoiding a distinguished point
  are refined by countable nonempty open families.
- `Papers.arxiv_2409_15726.not_isSelectivelyStarCCC_one_sarkhelPrimeOneSpace`,
  `Papers.arxiv_2409_15726.not_isStronglyStarLindelof_one_sarkhelPrimeOneSpace`,
  `Papers.arxiv_2409_15726.not_isSelectivelyStarCCC_one_sarkhelSpace`,
  `Papers.arxiv_2409_15726.not_isStronglyStarLindelof_one_sarkhelSpace`,
  `Papers.arxiv_2409_15726.not_isSelectivelyStarCCC_two_sarkhelSpace`,
  `Papers.arxiv_2409_15726.not_isWeaklyStronglyStarLindelof_one_sarkhelSpace`,
  `Papers.arxiv_2409_15726.not_hasDCCC_sarkhelSpace`: general negative star-covering theorems
  from uncountable pairwise disjoint open families covering the complement of the final piece.

## Source correspondence

- Section 3 (`main.tex`, lines 242–291): general framework underlying Examples 3.3 and 3.4.
  Concrete witnesses on
  `TopologicalSpace.LexUnitSquare`, `OpenLongRay`, and `ClosedLongLine` live in
  `Papers/arxiv_2409_15726/SarkhelExamples.lean`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

open scoped Function

namespace Papers.arxiv_2409_15726

/-! ### Dense partitions and abstract envelope refinement topologies -/

section DensePartition

variable {Z : Type*} [TopologicalSpace Z] {m : ℕ}

/-- A family `A : Fin m → Set Z` is a **dense partition** of a topological space `Z` if its pieces
cover `Z`, are pairwise disjoint, and are each dense in `Z`. -/
def IsDensePartition (A : Fin m → Set Z) : Prop :=
  (⋃ k, A k) = Set.univ ∧ Pairwise (Disjoint on A) ∧ ∀ k, Dense (A k)

/-- Definitional equation for `IsDensePartition`. -/
theorem isDensePartition_def (A : Fin m → Set Z) :
    IsDensePartition A = ((⋃ k, A k) = Set.univ ∧ Pairwise (Disjoint on A) ∧ ∀ k, Dense (A k)) :=
  rfl

/-- Logical characterization of `IsDensePartition`. -/
@[simp, grind =]
theorem isDensePartition_iff {A : Fin m → Set Z} :
    IsDensePartition A ↔ (⋃ k, A k) = Set.univ ∧ Pairwise (Disjoint on A) ∧ ∀ k, Dense (A k) :=
  Iff.rfl

/-- The pieces of a dense partition cover `Z`. -/
theorem IsDensePartition.iUnion_eq_univ {A : Fin m → Set Z} (hA : IsDensePartition A) :
    (⋃ k, A k) = Set.univ := hA.1

/-- The pieces of a dense partition are pairwise disjoint. -/
theorem IsDensePartition.pairwiseDisjoint {A : Fin m → Set Z} (hA : IsDensePartition A) :
    Pairwise (Disjoint on A) := hA.2.1

/-- Every piece of a dense partition is dense in `Z`. -/
theorem IsDensePartition.dense {A : Fin m → Set Z} (hA : IsDensePartition A) (k : Fin m) :
    Dense (A k) := hA.2.2 k

/-- Every point of `Z` belongs to some piece of a dense partition. -/
theorem IsDensePartition.exists_mem {A : Fin m → Set Z} (hA : IsDensePartition A) (x : Z) :
    ∃ k, x ∈ A k :=
  mem_iUnion.mp (hA.iUnion_eq_univ ▸ mem_univ x)

/-- Distinct pieces of a dense partition cannot both contain the same point. -/
theorem IsDensePartition.eq_of_mem {A : Fin m → Set Z} (hA : IsDensePartition A) {j k : Fin m}
    {x : Z} (hj : x ∈ A j) (hk : x ∈ A k) : j = k :=
  by_contra fun hne ↦ (hA.pairwiseDisjoint hne).le_bot ⟨hj, hk⟩

end DensePartition

section EnvelopeAux

variable {Z : Type*} [τ : TopologicalSpace Z] {ι : Type*}

private def envelopeBasis (E : ι → Set Z) : Set (Set Z) :=
  {S : Set Z | ∃ (U : Set Z) (k : ι), IsOpen U ∧ S = U ∩ E k}

private lemma isTopologicalBasis_envelopeBasis {A E : ι → Set Z}
    (hcov : (⋃ k, A k) = Set.univ) (hAE : ∀ k, A k ⊆ E k)
    (htrans : ∀ {k j : ι} {x : Z}, x ∈ E k → x ∈ A j → E j ⊆ E k) :
    @TopologicalSpace.IsTopologicalBasis Z
      (TopologicalSpace.generateFrom (envelopeBasis E)) (envelopeBasis E) := by
  refine @TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds Z
    (TopologicalSpace.generateFrom (envelopeBasis E)) (envelopeBasis E)
    (fun S hS ↦ @TopologicalSpace.isOpen_generateFrom_of_mem Z (envelopeBasis E) S hS) ?_
  intro x W hxW hW
  induction hW generalizing x with
  | basic S hS =>
    exact ⟨S, hS, hxW, Subset.rfl⟩
  | univ =>
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    exact ⟨Set.univ ∩ E j, ⟨Set.univ, j, @isOpen_univ Z τ, rfl⟩, ⟨trivial, hAE j hxj⟩,
      subset_univ _⟩
  | inter W₁ W₂ _ _ ih₁ ih₂ =>
    obtain ⟨B₁, ⟨U₁, k₁, hU₁, rfl⟩, ⟨hxU₁, hxE₁⟩, hB₁⟩ := ih₁ x hxW.1
    obtain ⟨B₂, ⟨U₂, k₂, hU₂, rfl⟩, ⟨hxU₂, hxE₂⟩, hB₂⟩ := ih₂ x hxW.2
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    refine ⟨(U₁ ∩ U₂) ∩ E j, ⟨U₁ ∩ U₂, j, hU₁.inter hU₂, rfl⟩, ⟨⟨hxU₁, hxU₂⟩, hAE j hxj⟩, ?_⟩
    intro y ⟨⟨hyU₁, hyU₂⟩, hyEj⟩
    exact ⟨hB₁ ⟨hyU₁, htrans hxE₁ hxj hyEj⟩, hB₂ ⟨hyU₂, htrans hxE₂ hxj hyEj⟩⟩
  | sUnion 𝒮 _ ih =>
    obtain ⟨S, hS𝒮, hxS⟩ := mem_sUnion.mp hxW
    obtain ⟨B, hB, hxB, hBS⟩ := ih S hS𝒮 x hxS
    exact ⟨B, hB, hxB, hBS.trans (subset_sUnion_of_mem hS𝒮)⟩

private lemma generateFrom_envelopeBasis_le {A E : ι → Set Z}
    (hcov : (⋃ k, A k) = Set.univ) (hAE : ∀ k, A k ⊆ E k) :
    TopologicalSpace.generateFrom (envelopeBasis E) ≤ τ := by
  intro U hU
  have heq : U = ⋃ k, U ∩ E k := by
    refine Subset.antisymm (fun x hxU ↦ ?_) (iUnion_subset fun _ ↦ inter_subset_left)
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨k, hxU, hAE k hxk⟩
  rw [heq]
  exact @isOpen_iUnion Z ι (TopologicalSpace.generateFrom (envelopeBasis E)) _ fun k ↦
    @TopologicalSpace.isOpen_generateFrom_of_mem Z (envelopeBasis E) (U ∩ E k) ⟨U, k, hU, rfl⟩

private lemma generateFrom_envelopeBasis_eq_pointed {A E : ι → Set Z}
    (hcov : (⋃ k, A k) = Set.univ) (hAE : ∀ k, A k ⊆ E k)
    (htrans : ∀ {k j : ι} {x : Z}, x ∈ E k → x ∈ A j → E j ⊆ E k) :
    TopologicalSpace.generateFrom (envelopeBasis E) =
      TopologicalSpace.generateFrom
        {S : Set Z | ∃ (x : Z) (U : Set Z) (k : ι), IsOpen U ∧ x ∈ U ∧ x ∈ A k ∧ S = U ∩ E k} := by
  let Bp : Set (Set Z) :=
    {S : Set Z | ∃ (x : Z) (U : Set Z) (k : ι), IsOpen U ∧ x ∈ U ∧ x ∈ A k ∧ S = U ∩ E k}
  refine le_antisymm
    (@TopologicalSpace.generateFrom_anti Z Bp (envelopeBasis E) fun S ⟨_, U, k, hU, _, _, hS⟩ ↦
      ⟨U, k, hU, hS⟩) ?_
  rw [@TopologicalSpace.le_generateFrom_iff_subset_isOpen Z (envelopeBasis E)
    (TopologicalSpace.generateFrom Bp)]
  rintro S ⟨U, k, hU, rfl⟩
  have heq : U ∩ E k = ⋃ y : ↥(U ∩ E k),
      U ∩ E (Classical.choose (mem_iUnion.mp (hcov ▸ mem_univ y.1))) := by
    refine Subset.antisymm (fun x ⟨hxU, hxEk⟩ ↦ ?_) ?_
    · let y : ↥(U ∩ E k) := ⟨x, hxU, hxEk⟩
      have hyA := Classical.choose_spec (mem_iUnion.mp (hcov ▸ mem_univ y.1))
      exact mem_iUnion.mpr ⟨y, hxU, hAE _ hyA⟩
    · refine iUnion_subset fun y z ⟨hzU, hzE⟩ ↦ ⟨hzU, ?_⟩
      have hyA := Classical.choose_spec (mem_iUnion.mp (hcov ▸ mem_univ y.1))
      exact htrans y.2.2 hyA hzE
  change @IsOpen Z (TopologicalSpace.generateFrom Bp) (U ∩ E k)
  rw [heq]
  refine @isOpen_iUnion Z _ (TopologicalSpace.generateFrom Bp) _ fun y ↦ ?_
  have hyA := Classical.choose_spec (mem_iUnion.mp (hcov ▸ mem_univ y.1))
  exact @TopologicalSpace.isOpen_generateFrom_of_mem Z Bp _ ⟨y.1, U, _, hU, y.2.1, hyA, rfl⟩

private lemma ordConnected_sInter_subbasis {α : Type*} [LinearOrder α] {f : Set (Set α)}
    (hf : f ⊆ {s : Set α | ∃ a : α, s = Ioi a ∨ s = Iio a}) : (⋂₀ f).OrdConnected := by
  refine ⟨fun x hx y hy z hxz ↦ mem_sInter.mpr fun s hsf ↦ ?_⟩
  rcases hf hsf with ⟨a, rfl | rfl⟩
  · exact ordConnected_Ioi.out (mem_sInter.mp hx _ hsf) (mem_sInter.mp hy _ hsf) hxz
  · exact ordConnected_Iio.out (mem_sInter.mp hx _ hsf) (mem_sInter.mp hy _ hsf) hxz

private lemma exists_isOpen_ordConnected_subset {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {U : Set α} (hU : IsOpen U) {x : α} (hxU : x ∈ U) :
    ∃ I : Set α, IsOpen I ∧ I.OrdConnected ∧ x ∈ I ∧ I ⊆ U := by
  have hsub := TopologicalSpace.isTopologicalBasis_of_subbasis
    (OrderTopology.topology_eq_generate_intervals (α := α))
  obtain ⟨I, ⟨f, hff, rfl⟩, hxI, hIU⟩ :=
    TopologicalSpace.IsTopologicalBasis.mem_nhds_iff hsub |>.mp (hU.mem_nhds hxU)
  exact ⟨⋂₀ f, hsub.isOpen ⟨f, hff, rfl⟩, ordConnected_sInter_subbasis hff.2, hxI, hIU⟩

private lemma generateFrom_envelopeBasis_eq_ordConnected {α : Type*} [LinearOrder α]
    [τa : TopologicalSpace α] [OrderTopology α] {A E : ι → Set α}
    (hcov : (⋃ k, A k) = Set.univ) (hAE : ∀ k, A k ⊆ E k)
    (htrans : ∀ {k j : ι} {x : α}, x ∈ E k → x ∈ A j → E j ⊆ E k) :
    @TopologicalSpace.generateFrom α (@envelopeBasis α τa ι E) =
      TopologicalSpace.generateFrom {S : Set α | ∃ (x : α) (I : Set α) (k : ι),
        IsOpen I ∧ I.OrdConnected ∧ x ∈ I ∧ x ∈ A k ∧ S = I ∩ E k} := by
  let Bi : Set (Set α) := {S : Set α | ∃ (x : α) (I : Set α) (k : ι),
    IsOpen I ∧ I.OrdConnected ∧ x ∈ I ∧ x ∈ A k ∧ S = I ∩ E k}
  refine le_antisymm
    (@TopologicalSpace.generateFrom_anti α Bi (@envelopeBasis α τa ι E)
      fun S ⟨_, I, k, hI, _, _, _, hS⟩ ↦ ⟨I, k, hI, hS⟩) ?_
  rw [@TopologicalSpace.le_generateFrom_iff_subset_isOpen α (@envelopeBasis α τa ι E)
    (TopologicalSpace.generateFrom Bi)]
  rintro S ⟨U, k, hU, rfl⟩
  have hmem : ∀ y : ↥(U ∩ E k), ∃ V : Set α,
      TopologicalSpace.GenerateOpen Bi V ∧ y.1 ∈ V ∧ V ⊆ U ∩ E k := by
    intro y
    obtain ⟨j, hyAj⟩ := mem_iUnion.mp (hcov ▸ mem_univ y.1)
    obtain ⟨I, hIo, hIord, hyI, hIU⟩ := exists_isOpen_ordConnected_subset hU y.2.1
    refine ⟨I ∩ E j, TopologicalSpace.GenerateOpen.basic _ ⟨y.1, I, j, hIo, hIord, hyI, hyAj, rfl⟩,
      ⟨hyI, hAE j hyAj⟩, fun z ⟨hzI, hzEj⟩ ↦ ⟨hIU hzI, htrans y.2.2 hyAj hzEj⟩⟩
  choose V hVo hyV hVsub using hmem
  have heq : U ∩ E k = ⋃ y : ↥(U ∩ E k), V y :=
    Subset.antisymm (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hyV ⟨x, hx⟩⟩) (iUnion_subset hVsub)
  change @IsOpen α (TopologicalSpace.generateFrom Bi) (U ∩ E k)
  rw [heq]
  exact @isOpen_iUnion α _ (TopologicalSpace.generateFrom Bi) _ hVo

private lemma t2Space_withTopology_of_le (ht2 : T2Space Z) {t : TopologicalSpace Z} (hle : t ≤ τ) :
    T2Space (WithTopology Z t) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hne : x.ofTopology ≠ y.ofTopology := fun h ↦ hxy ((WithTopology.ofTopology_inj t).mp h)
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := @t2_separation Z τ ht2 _ _ hne
  refine ⟨WithTopology.ofTopology ⁻¹' U, WithTopology.ofTopology ⁻¹' V, ?_, ?_, hxU, hyV, ?_⟩
  · rw [WithTopology.isOpen_iff]
    exact hle U hUo
  · rw [WithTopology.isOpen_iff]
    exact hle V hVo
  · exact hdisj.preimage WithTopology.ofTopology

private lemma nhds_withTopology_envelope_eq {A E : ι → Set Z}
    (hcov : (⋃ k, A k) = Set.univ) (hAE : ∀ k, A k ⊆ E k)
    (htrans : ∀ {k j : ι} {x : Z}, x ∈ E k → x ∈ A j → E j ⊆ E k)
    (y : WithTopology Z (TopologicalSpace.generateFrom (envelopeBasis E))) {k : ι}
    (hyk : y.ofTopology ∈ A k) :
    𝓝 y = Filter.comap WithTopology.ofTopology (@nhds Z τ y.ofTopology ⊓ 𝓟 (E k)) := by
  have hbasis := isTopologicalBasis_envelopeBasis hcov hAE htrans
  ext W
  rw [mem_nhds_iff, Filter.mem_comap]
  have hmem_inf : ∀ S : Set Z,
      S ∈ @nhds Z τ y.ofTopology ⊓ 𝓟 (E k) ↔
        ∃ U, U ∈ @nhds Z τ y.ofTopology ∧ U ∩ E k ⊆ S := by
    intro S
    rw [@Filter.mem_inf_principal Z (@nhds Z τ y.ofTopology) S (E k)]
    constructor
    · intro hS
      refine ⟨{x | x ∈ E k → x ∈ S}, hS, fun z ⟨hz1, hz2⟩ ↦ hz1 hz2⟩
    · rintro ⟨U, hU, hUS⟩
      exact Filter.mem_of_superset hU fun z hzU hzEk ↦ hUS ⟨hzU, hzEk⟩
  constructor
  · rintro ⟨V, hVW, hVo, hyV⟩
    rw [WithTopology.isOpen_iff] at hVo
    let W₀ : Set Z :=
      WithTopology.toTopology (TopologicalSpace.generateFrom (envelopeBasis E)) ⁻¹' V
    have hW₀_nhds : W₀ ∈ @nhds Z (TopologicalSpace.generateFrom (envelopeBasis E)) y.ofTopology :=
      @IsOpen.mem_nhds Z (TopologicalSpace.generateFrom (envelopeBasis E)) _ _ hVo hyV
    obtain ⟨B, ⟨U, m, hUo, rfl⟩, ⟨hyU, hyEm⟩, hBV⟩ :=
      (@TopologicalSpace.IsTopologicalBasis.mem_nhds_iff Z
        (TopologicalSpace.generateFrom (envelopeBasis E)) y.ofTopology W₀ (envelopeBasis E)
        hbasis).mp hW₀_nhds
    refine ⟨U ∩ E k, ?_, fun x ⟨hxU, hxEk⟩ ↦
      hVW (hBV ⟨hxU, htrans hyEm hyk hxEk⟩)⟩
    rw [hmem_inf]
    exact ⟨U, @IsOpen.mem_nhds Z τ _ _ hUo hyU, Subset.rfl⟩
  · rintro ⟨M, hM, hMW⟩
    rw [hmem_inf] at hM
    obtain ⟨U, hUM, hUE⟩ := hM
    obtain ⟨U₀, hU₀U, hU₀o, hyU₀⟩ := (@mem_nhds_iff Z τ _ _).mp hUM
    refine ⟨WithTopology.ofTopology ⁻¹' (U₀ ∩ E k),
      fun z ⟨hzU₀, hzEk⟩ ↦ hMW (hUE ⟨hU₀U hzU₀, hzEk⟩), ?_, ⟨hyU₀, hAE k hyk⟩⟩
    rw [WithTopology.isOpen_iff]
    exact @TopologicalSpace.isOpen_generateFrom_of_mem Z (envelopeBasis E) _ ⟨U₀, k, hU₀o, rfl⟩

private lemma firstCountableTopology_withTopology_envelope (hfc : FirstCountableTopology Z)
    {A E : ι → Set Z} (hcov : (⋃ k, A k) = Set.univ) (hAE : ∀ k, A k ⊆ E k)
    (htrans : ∀ {k j : ι} {x : Z}, x ∈ E k → x ∈ A j → E j ⊆ E k) :
    FirstCountableTopology (WithTopology Z (TopologicalSpace.generateFrom (envelopeBasis E))) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨k, hyk⟩ := mem_iUnion.mp (hcov ▸ mem_univ y.ofTopology)
  rw [nhds_withTopology_envelope_eq hcov hAE htrans y hyk]
  have := hfc.nhds_generated_countable y.ofTopology
  exact Filter.comap.isCountablyGenerated _ _

private lemma isMaximalPairwiseDisjointOpenFamily_range_lift {m : ℕ}
    {A E : Fin (m + 2) → Set Z} (hA : IsDensePartition A) (hAE : ∀ k, A k ⊆ E k)
    (htrans : ∀ {k j : Fin (m + 2)} {x : Z}, x ∈ E k → x ∈ A j → E j ⊆ E k)
    {κ : Type*} {J : κ → Set Z} (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty)
    (hJdisj : Pairwise (Disjoint on J)) (hJcov : (A (Fin.last (m + 1)))ᶜ ⊆ ⋃ i, J i) :
    @IsMaximalPairwiseDisjointOpenFamily
      (WithTopology Z (TopologicalSpace.generateFrom (envelopeBasis E))) _
      (Set.range fun i ↦ WithTopology.ofTopology ⁻¹' J i) := by
  have hle : TopologicalSpace.generateFrom (envelopeBasis E) ≤ τ :=
    generateFrom_envelopeBasis_le hA.iUnion_eq_univ hAE
  have hbasis := isTopologicalBasis_envelopeBasis hA.iUnion_eq_univ hAE htrans
  rw [@isMaximalPairwiseDisjointOpenFamily_iff_dense
    (WithTopology Z (TopologicalSpace.generateFrom (envelopeBasis E))) _]
  refine ⟨?_, ?_⟩
  · rw [@isPairwiseDisjointOpenFamily_iff
      (WithTopology Z (TopologicalSpace.generateFrom (envelopeBasis E))) _]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := (hJopen i).2
      refine ⟨?_, ⟨WithTopology.toTopology
        (TopologicalSpace.generateFrom (envelopeBasis E)) x, hx⟩⟩
      rw [WithTopology.isOpen_iff]
      exact hle (J i) (hJopen i).1
    · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
      have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg (fun j ↦ WithTopology.ofTopology ⁻¹' J j) h)
      exact (hJdisj hi).preimage WithTopology.ofTopology
  · rw [@dense_iff_inter_open
      (WithTopology Z (TopologicalSpace.generateFrom (envelopeBasis E))) _]
    intro W hWo ⟨y, hyW⟩
    rw [WithTopology.isOpen_iff] at hWo
    let W₀ : Set Z :=
      WithTopology.toTopology (TopologicalSpace.generateFrom (envelopeBasis E)) ⁻¹' W
    have hW₀_nhds : W₀ ∈ @nhds Z (TopologicalSpace.generateFrom (envelopeBasis E)) y.ofTopology :=
      @IsOpen.mem_nhds Z (TopologicalSpace.generateFrom (envelopeBasis E)) _ _ hWo hyW
    obtain ⟨B, ⟨U, k, hUo, rfl⟩, ⟨hyU, _⟩, hBW⟩ :=
      (@TopologicalSpace.IsTopologicalBasis.mem_nhds_iff Z
        (TopologicalSpace.generateFrom (envelopeBasis E)) y.ofTopology W₀ (envelopeBasis E)
        hbasis).mp hW₀_nhds
    have hA0_sub : A 0 ⊆ ⋃ i, J i := fun z hz0 ↦ hJcov fun hzlast ↦
      Nat.succ_ne_zero m (congrArg Fin.val (hA.eq_of_mem hz0 hzlast)).symm
    have hO_open : @IsOpen Z τ (⋃ i, J i) := @isOpen_iUnion Z κ τ _ fun i ↦ (hJopen i).1
    have hO_dense : @Dense Z τ (⋃ i, J i) := (hA.dense 0).mono hA0_sub
    obtain ⟨z₀, hz₀U, hz₀O⟩ :=
      @Dense.inter_open_nonempty Z τ (⋃ i, J i) hO_dense U hUo ⟨y.ofTopology, hyU⟩
    obtain ⟨z, ⟨hzU, hzO⟩, hzk⟩ :=
      @Dense.inter_open_nonempty Z τ (A k) (hA.dense k) (U ∩ ⋃ i, J i)
        (@IsOpen.inter Z τ U (⋃ i, J i) hUo hO_open) ⟨z₀, hz₀U, hz₀O⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hzO
    have hzW : WithTopology.toTopology (TopologicalSpace.generateFrom (envelopeBasis E)) z ∈ W :=
      hBW ⟨hzU, hAE k hzk⟩
    exact ⟨WithTopology.toTopology (TopologicalSpace.generateFrom (envelopeBasis E)) z, hzW,
      mem_sUnion.mpr ⟨_, ⟨i, rfl⟩, hzi⟩⟩

omit τ in
private lemma exists_index_disjoint_of_countable {κ : Type*} (hcnt : ¬ Countable κ)
    {J : κ → Set Z} (hJdisj : Pairwise (Disjoint on J)) {C : Set Z} (hC : C.Countable) :
    ∃ i₀ : κ, Disjoint (J i₀) C := by
  by_contra! hmeet
  have : Countable C := hC.to_subtype
  have hmeet' : ∀ i : κ, ∃ x, x ∈ J i ∧ x ∈ C := fun i ↦ Set.not_disjoint_iff.mp (hmeet i)
  choose f hfJ hfC using hmeet'
  let g : κ → C := fun i ↦ ⟨f i, hfC i⟩
  have hginj : Function.Injective g := by
    intro i₁ i₂ h
    by_contra hne
    have hfeq : f i₁ = f i₂ := congrArg Subtype.val h
    exact (hJdisj hne).le_bot ⟨hfJ i₁, hfeq ▸ hfJ i₂⟩
  exact hcnt (Function.Injective.countable hginj)

omit τ in
private lemma exists_index_not_mem_range {κ : Type*} (hcnt : ¬ Countable κ) (f : ℕ → κ) :
    ∃ i₀ : κ, ∀ n, i₀ ≠ f n := by
  by_contra! hsurj
  exact hcnt (Function.Surjective.countable fun i ↦ ⟨(hsurj i).choose, (hsurj i).choose_spec.symm⟩)

end EnvelopeAux

/-! ### The $(2n + 1)$-piece Sarkhel topologies $\tau_n$ -/

section SarkhelTopology

variable {Z : Type*}

/-- The $k$-th **Sarkhel envelope** $E_k \subseteq Z$ associated with a $(2n + 1)$-piece family
`A : Fin (2 * n + 1) → Set Z` ($0$-indexed): when `k.1` is even ($1$-indexed odd position
$2i + 1$), $E_k$ is the union of `A j` over indices within distance $1$ of `k`; when `k.1` is odd
($1$-indexed even position $2i$), $E_k = A_k$. -/
def sarkhelEnvelope (n : ℕ) (A : Fin (2 * n + 1) → Set Z) (k : Fin (2 * n + 1)) : Set Z :=
  if k.1 % 2 = 0 then ⋃ (j : Fin (2 * n + 1)) (_ : j.1 ≤ k.1 + 1 ∧ k.1 ≤ j.1 + 1), A j else A k

/-- Definitional equation for `sarkhelEnvelope`. -/
theorem sarkhelEnvelope_def (n : ℕ) (A : Fin (2 * n + 1) → Set Z) (k : Fin (2 * n + 1)) :
    sarkhelEnvelope n A k =
      if k.1 % 2 = 0 then ⋃ (j : Fin (2 * n + 1)) (_ : j.1 ≤ k.1 + 1 ∧ k.1 ≤ j.1 + 1), A j
      else A k := rfl

/-- Every piece `A k` is contained in its Sarkhel envelope `sarkhelEnvelope n A k`. -/
theorem subset_sarkhelEnvelope_self (n : ℕ) (A : Fin (2 * n + 1) → Set Z) (k : Fin (2 * n + 1)) :
    A k ⊆ sarkhelEnvelope n A k := by
  rw [sarkhelEnvelope_def]
  split_ifs with hk
  · intro x hx
    exact mem_iUnion₂.mpr ⟨k, ⟨Nat.le_succ k.1, Nat.le_succ k.1⟩, hx⟩
  · exact Subset.rfl

/-- Envelope transitivity for `sarkhelEnvelope`: if `A` is pairwise disjoint and a point `x` lies in
both `sarkhelEnvelope n A k` and `A j`, then `sarkhelEnvelope n A j ⊆ sarkhelEnvelope n A k`. -/
theorem sarkhelEnvelope_subset_of_mem {n : ℕ} {A : Fin (2 * n + 1) → Set Z}
    (hdisj : Pairwise (Disjoint on A)) {k j : Fin (2 * n + 1)} {x : Z}
    (hxE : x ∈ sarkhelEnvelope n A k) (hxA : x ∈ A j) :
    sarkhelEnvelope n A j ⊆ sarkhelEnvelope n A k := by
  by_cases hjk : j = k
  · rw [hjk]
  · rw [sarkhelEnvelope_def] at hxE
    split_ifs at hxE with hk
    · obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp hxE
      have hmj : m = j := by
        by_contra hne
        exact (hdisj hne).le_bot ⟨hxm, hxA⟩
      subst hmj
      have hjodd : m.1 % 2 ≠ 0 := by
        have hval_ne : m.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
        omega
      rw [sarkhelEnvelope_def, ite_eq_right hjodd, sarkhelEnvelope_def, ite_eq_left hk]
      intro y hy
      exact mem_iUnion₂.mpr ⟨m, hm, hy⟩
    · exfalso
      exact (hdisj hjk).le_bot ⟨hxA, hxE⟩

/-- For $n = 1$ ($3$ pieces), `sarkhelEnvelope 1 A 0 = A 0 ∪ A 1`. -/
@[simp, grind =]
theorem sarkhelEnvelope_one_zero (A : Fin 3 → Set Z) :
    sarkhelEnvelope 1 A 0 = A 0 ∪ A 1 := by
  ext x
  simp only [sarkhelEnvelope_def, Fin.val_zero, Nat.zero_mod, ↓reduceIte, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, ⟨hj1, _⟩, hxj⟩
    fin_cases j
    · exact Or.inl hxj
    · exact Or.inr hxj
    · simp at hj1
  · rintro (hx0 | hx1)
    · exact ⟨0, by decide, hx0⟩
    · exact ⟨1, by decide, hx1⟩

/-- For $n = 1$ ($3$ pieces), `sarkhelEnvelope 1 A 1 = A 1`. -/
@[simp, grind =]
theorem sarkhelEnvelope_one_one (A : Fin 3 → Set Z) :
    sarkhelEnvelope 1 A 1 = A 1 := rfl

/-- For $n = 1$ ($3$ pieces), `sarkhelEnvelope 1 A 2 = A 1 ∪ A 2`. -/
@[simp, grind =]
theorem sarkhelEnvelope_one_two (A : Fin 3 → Set Z) :
    sarkhelEnvelope 1 A 2 = A 1 ∪ A 2 := by
  ext x
  simp only [sarkhelEnvelope_def, Fin.val_two, Nat.mod_self, ↓reduceIte, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, ⟨_, hj2⟩, hxj⟩
    fin_cases j
    · simp at hj2
    · exact Or.inl hxj
    · exact Or.inr hxj
  · rintro (hx1 | hx2)
    · exact ⟨1, by decide, hx1⟩
    · exact ⟨2, by decide, hx2⟩

/-- For $n = 2$ ($5$ pieces), `sarkhelEnvelope 2 A 0 = A 0 ∪ A 1`. -/
@[simp, grind =]
theorem sarkhelEnvelope_two_zero (A : Fin 5 → Set Z) :
    sarkhelEnvelope 2 A 0 = A 0 ∪ A 1 := by
  ext x
  simp only [sarkhelEnvelope_def, Fin.val_zero, Nat.zero_mod, ↓reduceIte, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, ⟨hj1, _⟩, hxj⟩
    fin_cases j
    · exact Or.inl hxj
    · exact Or.inr hxj
    · simp at hj1
    · simp at hj1
    · simp at hj1
  · rintro (hx0 | hx1)
    · exact ⟨0, by decide, hx0⟩
    · exact ⟨1, by decide, hx1⟩

/-- For $n = 2$ ($5$ pieces), `sarkhelEnvelope 2 A 1 = A 1`. -/
@[simp, grind =]
theorem sarkhelEnvelope_two_one (A : Fin 5 → Set Z) :
    sarkhelEnvelope 2 A 1 = A 1 := rfl

/-- For $n = 2$ ($5$ pieces), `sarkhelEnvelope 2 A 2 = A 1 ∪ A 2 ∪ A 3`. -/
@[simp, grind =]
theorem sarkhelEnvelope_two_two (A : Fin 5 → Set Z) :
    sarkhelEnvelope 2 A 2 = A 1 ∪ A 2 ∪ A 3 := by
  ext x
  simp only [sarkhelEnvelope_def, Fin.val_two, Nat.mod_self, ↓reduceIte, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, hxj⟩
    fin_cases j
    · simp at hj2
    · exact Or.inl (Or.inl hxj)
    · exact Or.inl (Or.inr hxj)
    · exact Or.inr hxj
    · simp at hj1
  · rintro ((hx1 | hx2) | hx3)
    · exact ⟨1, by decide, hx1⟩
    · exact ⟨2, by decide, hx2⟩
    · exact ⟨3, by decide, hx3⟩

/-- For $n = 2$ ($5$ pieces), `sarkhelEnvelope 2 A 3 = A 3`. -/
@[simp, grind =]
theorem sarkhelEnvelope_two_three (A : Fin 5 → Set Z) :
    sarkhelEnvelope 2 A 3 = A 3 := by
  rw [sarkhelEnvelope_def]
  have hmod : ((3 : Fin 5) : ℕ) % 2 ≠ 0 := by decide
  exact ite_eq_right hmod

/-- For $n = 2$ ($5$ pieces), `sarkhelEnvelope 2 A 4 = A 3 ∪ A 4`. -/
@[simp, grind =]
theorem sarkhelEnvelope_two_four (A : Fin 5 → Set Z) :
    sarkhelEnvelope 2 A 4 = A 3 ∪ A 4 := by
  ext x
  have hmod : ((4 : Fin 5) : ℕ) % 2 = 0 := rfl
  rw [sarkhelEnvelope_def, ite_eq_left hmod]
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, ⟨_, hj2⟩, hxj⟩
    fin_cases j
    · simp at hj2
    · simp at hj2
    · simp at hj2
    · exact Or.inl hxj
    · exact Or.inr hxj
  · rintro (hx3 | hx4)
    · exact ⟨3, by decide, hx3⟩
    · exact ⟨4, by decide, hx4⟩

variable [TopologicalSpace Z]

/-- Generating family `{U ∩ E_k | IsOpen U, k}` for the $(2n + 1)$-piece Sarkhel topology. -/
def sarkhelBasis (n : ℕ) (A : Fin (2 * n + 1) → Set Z) : Set (Set Z) :=
  {S : Set Z | ∃ (U : Set Z) (k : Fin (2 * n + 1)), IsOpen U ∧ S = U ∩ sarkhelEnvelope n A k}

/-- Definitional equation for `sarkhelBasis`. -/
theorem sarkhelBasis_def (n : ℕ) (A : Fin (2 * n + 1) → Set Z) :
    sarkhelBasis n A =
      {S : Set Z | ∃ (U : Set Z) (k : Fin (2 * n + 1)), IsOpen U ∧ S = U ∩ sarkhelEnvelope n A k} :=
  rfl

/-- Membership characterization for `sarkhelBasis`. -/
@[simp, grind =]
theorem mem_sarkhelBasis {n : ℕ} {A : Fin (2 * n + 1) → Set Z} {S : Set Z} :
    S ∈ sarkhelBasis n A ↔
      ∃ (U : Set Z) (k : Fin (2 * n + 1)), IsOpen U ∧ S = U ∩ sarkhelEnvelope n A k :=
  Iff.rfl

/-- The $n$-th **Sarkhel refinement topology** $\tau_n$ generated by `sarkhelBasis n A`. -/
@[instance_reducible]
def sarkhelTopology (n : ℕ) (A : Fin (2 * n + 1) → Set Z) : TopologicalSpace Z :=
  TopologicalSpace.generateFrom (sarkhelBasis n A)

/-- Definitional equation for `sarkhelTopology`. -/
theorem sarkhelTopology_def (n : ℕ) (A : Fin (2 * n + 1) → Set Z) :
    sarkhelTopology n A = TopologicalSpace.generateFrom (sarkhelBasis n A) := rfl

/-- Type synonym `WithTopology Z (sarkhelTopology n A)` equipping `Z` with $\tau_n$. -/
abbrev SarkhelSpace (n : ℕ) (Z' : Type*) [TopologicalSpace Z']
    (A : Fin (2 * n + 1) → Set Z') : Type _ :=
  WithTopology Z' (sarkhelTopology n A)

/-- Definitional equation for `SarkhelSpace`. -/
theorem sarkhelSpace_def (n : ℕ) (Z' : Type*) [TopologicalSpace Z']
    (A : Fin (2 * n + 1) → Set Z') :
    SarkhelSpace n Z' A = WithTopology Z' (sarkhelTopology n A) := rfl

/-- When `A` is a pairwise disjoint cover of `Z`, `sarkhelBasis n A` is a topological basis for
`sarkhelTopology n A`. -/
theorem isTopologicalBasis_sarkhelBasis {n : ℕ} {A : Fin (2 * n + 1) → Set Z}
    (hcov : (⋃ k, A k) = Set.univ) (hdisj : Pairwise (Disjoint on A)) :
    @TopologicalSpace.IsTopologicalBasis Z (sarkhelTopology n A) (sarkhelBasis n A) :=
  isTopologicalBasis_envelopeBasis hcov (subset_sarkhelEnvelope_self n A)
    (sarkhelEnvelope_subset_of_mem hdisj)

/-- Equivalence between `sarkhelTopology n A` and the pointed neighborhood-generator formulation
`{U ∩ E_{n(x)} | IsOpen U, x ∈ U ∩ A_{n(x)}}`. -/
theorem sarkhelTopology_eq_generateFrom_pointed {n : ℕ} {A : Fin (2 * n + 1) → Set Z}
    (hcov : (⋃ k, A k) = Set.univ) (hdisj : Pairwise (Disjoint on A)) :
    sarkhelTopology n A =
      TopologicalSpace.generateFrom {S : Set Z | ∃ (x : Z) (U : Set Z) (k : Fin (2 * n + 1)),
        IsOpen U ∧ x ∈ U ∧ x ∈ A k ∧ S = U ∩ sarkhelEnvelope n A k} :=
  generateFrom_envelopeBasis_eq_pointed hcov (subset_sarkhelEnvelope_self n A)
    (sarkhelEnvelope_subset_of_mem hdisj)

/-- On any linearly ordered topological space `(Z, τ)`, `sarkhelTopology n A` coincides with the
topology generated by intersections `I ∩ E_{n(x)}` over open intervals (`IsOpen I ∧ I.OrdConnected`)
containing `x ∈ A_{n(x)}`. -/
theorem sarkhelTopology_eq_generateFrom_ordConnected {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {n : ℕ} {A : Fin (2 * n + 1) → Set α}
    (hcov : (⋃ k, A k) = Set.univ) (hdisj : Pairwise (Disjoint on A)) :
    sarkhelTopology n A =
      TopologicalSpace.generateFrom {S : Set α | ∃ (x : α) (I : Set α) (k : Fin (2 * n + 1)),
        IsOpen I ∧ I.OrdConnected ∧ x ∈ I ∧ x ∈ A k ∧ S = I ∩ sarkhelEnvelope n A k} :=
  generateFrom_envelopeBasis_eq_ordConnected hcov (subset_sarkhelEnvelope_self n A)
    (sarkhelEnvelope_subset_of_mem hdisj)

/-- Whenever `A` covers `Z`, `sarkhelTopology n A` refines the ambient topology (`≤`). -/
theorem sarkhelTopology_le {n : ℕ} {A : Fin (2 * n + 1) → Set Z} (hcov : (⋃ k, A k) = Set.univ) :
    sarkhelTopology n A ≤ ‹TopologicalSpace Z› :=
  generateFrom_envelopeBasis_le hcov (subset_sarkhelEnvelope_self n A)

/-- Hausdorff separation (`T2Space`) transfers from `Z` to `SarkhelSpace n Z A`. -/
theorem t2Space_sarkhelSpace [ht2 : T2Space Z] {n : ℕ} {A : Fin (2 * n + 1) → Set Z}
    (hcov : (⋃ k, A k) = Set.univ) : T2Space (SarkhelSpace n Z A) :=
  t2Space_withTopology_of_le ht2 (sarkhelTopology_le hcov)

/-- First-countability transfers from `Z` to `SarkhelSpace n Z A`. -/
theorem firstCountableTopology_sarkhelSpace [hfc : FirstCountableTopology Z] {n : ℕ}
    {A : Fin (2 * n + 1) → Set Z} (hcov : (⋃ k, A k) = Set.univ)
    (hdisj : Pairwise (Disjoint on A)) : FirstCountableTopology (SarkhelSpace n Z A) :=
  firstCountableTopology_withTopology_envelope hfc hcov (subset_sarkhelEnvelope_self n A)
    (sarkhelEnvelope_subset_of_mem hdisj)

end SarkhelTopology

/-! ### The $2$-piece Sarkhel topology $\tau_1'$ -/

section SarkhelPrimeOne

variable {Z : Type*}

/-- The $k$-th envelope $E'_k \subseteq Z$ for the $2$-piece Sarkhel topology $\tau_1'$:
`E' 0 = A 0 ∪ A 1` and `E' 1 = A 1`. -/
def sarkhelPrimeOneEnvelope (A : Fin 2 → Set Z) (k : Fin 2) : Set Z :=
  if k = 0 then A 0 ∪ A 1 else A 1

/-- Definitional equation for `sarkhelPrimeOneEnvelope`. -/
theorem sarkhelPrimeOneEnvelope_def (A : Fin 2 → Set Z) (k : Fin 2) :
    sarkhelPrimeOneEnvelope A k = if k = 0 then A 0 ∪ A 1 else A 1 := rfl

/-- At `k = 0`, `sarkhelPrimeOneEnvelope A 0 = A 0 ∪ A 1`. -/
@[simp, grind =]
theorem sarkhelPrimeOneEnvelope_zero (A : Fin 2 → Set Z) :
    sarkhelPrimeOneEnvelope A 0 = A 0 ∪ A 1 := rfl

/-- At `k = 1`, `sarkhelPrimeOneEnvelope A 1 = A 1`. -/
@[simp, grind =]
theorem sarkhelPrimeOneEnvelope_one (A : Fin 2 → Set Z) :
    sarkhelPrimeOneEnvelope A 1 = A 1 := rfl

/-- Each piece `A k` lies in `sarkhelPrimeOneEnvelope A k`. -/
theorem subset_sarkhelPrimeOneEnvelope_self (A : Fin 2 → Set Z) (k : Fin 2) :
    A k ⊆ sarkhelPrimeOneEnvelope A k := by
  fin_cases k
  · exact subset_union_left
  · exact Subset.rfl

/-- Envelope transitivity for `sarkhelPrimeOneEnvelope`. -/
theorem sarkhelPrimeOneEnvelope_subset_of_mem {A : Fin 2 → Set Z}
    (hdisj : Pairwise (Disjoint on A)) {k j : Fin 2} {x : Z}
    (hxE : x ∈ sarkhelPrimeOneEnvelope A k) (hxA : x ∈ A j) :
    sarkhelPrimeOneEnvelope A j ⊆ sarkhelPrimeOneEnvelope A k := by
  fin_cases k <;> fin_cases j
  · exact Subset.rfl
  · exact subset_union_right
  · exfalso
    exact (hdisj (by decide : (0 : Fin 2) ≠ 1)).le_bot ⟨hxA, hxE⟩
  · exact Subset.rfl

variable [TopologicalSpace Z]

/-- Generating family `{U ∩ E'_k | IsOpen U, k}` for $\tau_1'$. -/
def sarkhelPrimeOneBasis (A : Fin 2 → Set Z) : Set (Set Z) :=
  {S : Set Z | ∃ (U : Set Z) (k : Fin 2), IsOpen U ∧ S = U ∩ sarkhelPrimeOneEnvelope A k}

/-- Definitional equation for `sarkhelPrimeOneBasis`. -/
theorem sarkhelPrimeOneBasis_def (A : Fin 2 → Set Z) :
    sarkhelPrimeOneBasis A =
      {S : Set Z | ∃ (U : Set Z) (k : Fin 2), IsOpen U ∧ S = U ∩ sarkhelPrimeOneEnvelope A k} :=
  rfl

/-- Membership characterization for `sarkhelPrimeOneBasis`. -/
@[simp, grind =]
theorem mem_sarkhelPrimeOneBasis {A : Fin 2 → Set Z} {S : Set Z} :
    S ∈ sarkhelPrimeOneBasis A ↔
      ∃ (U : Set Z) (k : Fin 2), IsOpen U ∧ S = U ∩ sarkhelPrimeOneEnvelope A k := Iff.rfl

/-- The $2$-piece **Sarkhel refinement topology** $\tau_1'$ generated by
`sarkhelPrimeOneBasis A`. -/
@[instance_reducible]
def sarkhelPrimeOneTopology (A : Fin 2 → Set Z) : TopologicalSpace Z :=
  TopologicalSpace.generateFrom (sarkhelPrimeOneBasis A)

/-- Definitional equation for `sarkhelPrimeOneTopology`. -/
theorem sarkhelPrimeOneTopology_def (A : Fin 2 → Set Z) :
    sarkhelPrimeOneTopology A = TopologicalSpace.generateFrom (sarkhelPrimeOneBasis A) := rfl

/-- Type synonym `WithTopology Z (sarkhelPrimeOneTopology A)` equipping `Z` with $\tau_1'$. -/
abbrev SarkhelPrimeOneSpace (Z' : Type*) [TopologicalSpace Z'] (A : Fin 2 → Set Z') : Type _ :=
  WithTopology Z' (sarkhelPrimeOneTopology A)

/-- Definitional equation for `SarkhelPrimeOneSpace`. -/
theorem sarkhelPrimeOneSpace_def (Z' : Type*) [TopologicalSpace Z'] (A : Fin 2 → Set Z') :
    SarkhelPrimeOneSpace Z' A = WithTopology Z' (sarkhelPrimeOneTopology A) := rfl

/-- Topological-basis property for `sarkhelPrimeOneBasis A`. -/
theorem isTopologicalBasis_sarkhelPrimeOneBasis {A : Fin 2 → Set Z}
    (hcov : (⋃ k, A k) = Set.univ) (hdisj : Pairwise (Disjoint on A)) :
    @TopologicalSpace.IsTopologicalBasis Z
      (sarkhelPrimeOneTopology A) (sarkhelPrimeOneBasis A) :=
  isTopologicalBasis_envelopeBasis hcov (subset_sarkhelPrimeOneEnvelope_self A)
    (sarkhelPrimeOneEnvelope_subset_of_mem hdisj)

/-- Equivalence of `sarkhelPrimeOneTopology A` with open-interval generation on any linearly ordered
topological space. -/
theorem sarkhelPrimeOneTopology_eq_generateFrom_ordConnected {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {A : Fin 2 → Set α}
    (hcov : (⋃ k, A k) = Set.univ) (hdisj : Pairwise (Disjoint on A)) :
    sarkhelPrimeOneTopology A =
      TopologicalSpace.generateFrom {S : Set α | ∃ (x : α) (I : Set α) (k : Fin 2),
        IsOpen I ∧ I.OrdConnected ∧ x ∈ I ∧ x ∈ A k ∧ S = I ∩ sarkhelPrimeOneEnvelope A k} :=
  generateFrom_envelopeBasis_eq_ordConnected hcov (subset_sarkhelPrimeOneEnvelope_self A)
    (sarkhelPrimeOneEnvelope_subset_of_mem hdisj)

/-- Whenever `A` covers `Z`, `sarkhelPrimeOneTopology A` refines the ambient topology (`≤`). -/
theorem sarkhelPrimeOneTopology_le {A : Fin 2 → Set Z} (hcov : (⋃ k, A k) = Set.univ) :
    sarkhelPrimeOneTopology A ≤ ‹TopologicalSpace Z› :=
  generateFrom_envelopeBasis_le hcov (subset_sarkhelPrimeOneEnvelope_self A)

/-- Hausdorff separation (`T2Space`) transfers from `Z` to `SarkhelPrimeOneSpace Z A`. -/
theorem t2Space_sarkhelPrimeOneSpace [ht2 : T2Space Z] {A : Fin 2 → Set Z}
    (hcov : (⋃ k, A k) = Set.univ) : T2Space (SarkhelPrimeOneSpace Z A) :=
  t2Space_withTopology_of_le ht2 (sarkhelPrimeOneTopology_le hcov)

/-- First-countability transfers from `Z` to `SarkhelPrimeOneSpace Z A`. -/
theorem firstCountableTopology_sarkhelPrimeOneSpace [hfc : FirstCountableTopology Z]
    {A : Fin 2 → Set Z} (hcov : (⋃ k, A k) = Set.univ) (hdisj : Pairwise (Disjoint on A)) :
    FirstCountableTopology (SarkhelPrimeOneSpace Z A) :=
  firstCountableTopology_withTopology_envelope hfc hcov (subset_sarkhelPrimeOneEnvelope_self A)
    (sarkhelPrimeOneEnvelope_subset_of_mem hdisj)

end SarkhelPrimeOne

/-! ### Positive and negative theorems for Sarkhel refinement spaces -/

section GeneralSarkhelTheorems

variable {Z : Type*} [τ : TopologicalSpace Z]

/-- Every $3$-piece Sarkhel envelope `sarkhelEnvelope 1 A k` contains the middle piece `A 1`. -/
theorem subset_sarkhelEnvelope_one {Z' : Type*} (A : Fin 3 → Set Z') (k : Fin 3) :
    A 1 ⊆ sarkhelEnvelope 1 A k := by
  fin_cases k
  · change A 1 ⊆ sarkhelEnvelope 1 A 0
    rw [sarkhelEnvelope_one_zero]
    exact subset_union_right
  · exact subset_sarkhelEnvelope_self 1 A 1
  · change A 1 ⊆ sarkhelEnvelope 1 A 2
    rw [sarkhelEnvelope_one_two]
    exact subset_union_left

private lemma exists_dense_subset_inter_sarkhelEnvelope_two {A : Fin 5 → Set Z}
    (hA : IsDensePartition A) (k : Fin 5) :
    ∃ j : Fin 5, A j ⊆ sarkhelEnvelope 2 A k ∩ sarkhelEnvelope 2 A 2 ∧ Dense (A j) := by
  fin_cases k
  · refine ⟨1, fun x hx ↦ ⟨?_, ?_⟩, hA.dense 1⟩
    · change x ∈ sarkhelEnvelope 2 A 0; rw [sarkhelEnvelope_two_zero]; exact Or.inr hx
    · rw [sarkhelEnvelope_two_two]; exact Or.inl (Or.inl hx)
  · refine ⟨1, fun x hx ↦ ⟨?_, ?_⟩, hA.dense 1⟩
    · change x ∈ sarkhelEnvelope 2 A 1; rw [sarkhelEnvelope_two_one]; exact hx
    · rw [sarkhelEnvelope_two_two]; exact Or.inl (Or.inl hx)
  · refine ⟨2, fun x hx ↦ ⟨?_, ?_⟩, hA.dense 2⟩
    · change x ∈ sarkhelEnvelope 2 A 2; rw [sarkhelEnvelope_two_two]; exact Or.inl (Or.inr hx)
    · rw [sarkhelEnvelope_two_two]; exact Or.inl (Or.inr hx)
  · refine ⟨3, fun x hx ↦ ⟨?_, ?_⟩, hA.dense 3⟩
    · change x ∈ sarkhelEnvelope 2 A 3; rw [sarkhelEnvelope_two_three]; exact hx
    · rw [sarkhelEnvelope_two_two]; exact Or.inr hx
  · refine ⟨3, fun x hx ↦ ⟨?_, ?_⟩, hA.dense 3⟩
    · change x ∈ sarkhelEnvelope 2 A 4; rw [sarkhelEnvelope_two_four]; exact Or.inl hx
    · rw [sarkhelEnvelope_two_two]; exact Or.inr hx

/-- Over any Lindelöf base space `Z` and dense $3$-piece partition `A`, `SarkhelSpace 1 Z A` is
$1$-star-Lindelöf (`IsStarLindelof 1`). -/
theorem isStarLindelof_one_sarkhelSpace [LindelofSpace Z] {A : Fin 3 → Set Z}
    (hA : IsDensePartition A) : IsStarLindelof 1 (SarkhelSpace 1 Z A) := by
  rw [@isStarLindelof_iff 1 (SarkhelSpace 1 Z A) _]
  intro 𝒰 h𝒰
  rw [@Topology.isOpenCover_iff (SarkhelSpace 1 Z A) _] at h𝒰
  have hbasis := @isTopologicalBasis_sarkhelBasis Z τ 1 A hA.iUnion_eq_univ hA.pairwiseDisjoint
  have hex : ∀ x : Z, ∃ (W : Set (SarkhelSpace 1 Z A)) (U : Set Z) (k : Fin 3),
      W ∈ 𝒰 ∧ IsOpen U ∧ x ∈ U ∧ x ∈ A k ∧
      WithTopology.ofTopology ⁻¹' (U ∩ sarkhelEnvelope 1 A k) ⊆ W := by
    intro x
    obtain ⟨k, hxk⟩ := hA.exists_mem x
    obtain ⟨W, hW𝒰, hxW⟩ :=
      mem_sUnion.mp (h𝒰.2 ▸ mem_univ (WithTopology.toTopology (sarkhelTopology 1 A) x))
    have hWo : IsOpen[sarkhelTopology 1 A]
        (WithTopology.toTopology (sarkhelTopology 1 A) ⁻¹' W) :=
      (WithTopology.isOpen_iff (sarkhelTopology 1 A)).mp (h𝒰.1 W hW𝒰)
    let W₀ : Set Z := WithTopology.toTopology (sarkhelTopology 1 A) ⁻¹' W
    have hW₀_nhds : W₀ ∈ @nhds Z (sarkhelTopology 1 A) x :=
      @IsOpen.mem_nhds Z (sarkhelTopology 1 A) _ _ hWo hxW
    obtain ⟨B, ⟨U, m, hUo, rfl⟩, ⟨hxU, hxEm⟩, hBW⟩ :=
      (@TopologicalSpace.IsTopologicalBasis.mem_nhds_iff Z (sarkhelTopology 1 A) x W₀
        (sarkhelBasis 1 A) hbasis).mp hW₀_nhds
    refine ⟨W, U, k, hW𝒰, hUo, hxU, hxk, fun y ⟨hyU, hyEk⟩ ↦ ?_⟩
    have hmem : y.ofTopology ∈ WithTopology.toTopology (sarkhelTopology 1 A) ⁻¹' W :=
      hBW ⟨hyU, sarkhelEnvelope_subset_of_mem hA.pairwiseDisjoint hxEm hxk hyEk⟩
    simpa using hmem
  choose W U k hW𝒰 hUo hxU hxk hUW using hex
  obtain ⟨s, hscnt, hscov⟩ := isLindelof_univ.elim_countable_subcover U hUo
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨W '' s, image_subset_iff.mpr fun x _ ↦ hW𝒰 x, hscnt.image W, ?_⟩
  rw [eq_univ_iff_forall]
  intro y
  obtain ⟨x₀, hx₀s, hyUx₀⟩ := mem_iUnion₂.mp (hscov (mem_univ y.ofTopology))
  obtain ⟨z, ⟨hzUy, hzUx₀⟩, hzA1⟩ :=
    @Dense.inter_open_nonempty Z τ (A 1) (hA.dense 1) (U y.ofTopology ∩ U x₀)
      (@IsOpen.inter Z τ (U y.ofTopology) (U x₀) (hUo y.ofTopology) (hUo x₀))
      ⟨y.ofTopology, hxU y.ofTopology, hyUx₀⟩
  let wz : SarkhelSpace 1 Z A := WithTopology.toTopology (sarkhelTopology 1 A) z
  have hwz_y : wz ∈ W y.ofTopology :=
    hUW y.ofTopology ⟨hzUy, subset_sarkhelEnvelope_one A (k y.ofTopology) hzA1⟩
  have hwz_x₀ : wz ∈ W x₀ :=
    hUW x₀ ⟨hzUx₀, subset_sarkhelEnvelope_one A (k x₀) hzA1⟩
  rw [@iteratedStar_one (SarkhelSpace 1 Z A), @Topology.mem_starOf (SarkhelSpace 1 Z A)]
  exact ⟨W y.ofTopology, hW𝒰 y.ofTopology,
    ⟨wz, hwz_y, mem_sUnion.mpr ⟨W x₀, ⟨x₀, hx₀s, rfl⟩, hwz_x₀⟩⟩,
    hUW y.ofTopology ⟨hxU y.ofTopology,
      subset_sarkhelEnvelope_self 1 A (k y.ofTopology) (hxk y.ofTopology)⟩⟩

/-- Over any compact base space `Z` and dense $3$-piece partition `A`, `SarkhelSpace 1 Z A` is
$1$-star-Lindelöf. -/
theorem isStarLindelof_one_sarkhelSpace_of_compactSpace [CompactSpace Z] {A : Fin 3 → Set Z}
    (hA : IsDensePartition A) : IsStarLindelof 1 (SarkhelSpace 1 Z A) :=
  isStarLindelof_one_sarkhelSpace hA

/-- Over any nonempty compact base space `Z` and dense $3$-piece partition `A`, `SarkhelSpace 1 Z A`
is selectively $2$-star-ccc. -/
theorem isSelectivelyStarCCC_two_sarkhelSpace [CompactSpace Z] [Nonempty Z] {A : Fin 3 → Set Z}
    (hA : IsDensePartition A) : IsSelectivelyStarCCC 2 (SarkhelSpace 1 Z A) :=
  (isStarLindelof_one_sarkhelSpace_of_compactSpace hA).isSelectivelyStarCCC_two

/-- Over any Lindelöf base space `Z` and dense $5$-piece partition `A`, `SarkhelSpace 2 Z A` is
$2$-star-Lindelöf (`IsStarLindelof 2`). -/
theorem isStarLindelof_two_sarkhelSpace [LindelofSpace Z] {A : Fin 5 → Set Z}
    (hA : IsDensePartition A) : IsStarLindelof 2 (SarkhelSpace 2 Z A) := by
  rw [@isStarLindelof_iff 2 (SarkhelSpace 2 Z A) _]
  intro 𝒰 h𝒰
  rw [@Topology.isOpenCover_iff (SarkhelSpace 2 Z A) _] at h𝒰
  have hbasis := @isTopologicalBasis_sarkhelBasis Z τ 2 A hA.iUnion_eq_univ hA.pairwiseDisjoint
  have hex : ∀ x : Z, ∃ (W : Set (SarkhelSpace 2 Z A)) (U : Set Z) (k : Fin 5),
      W ∈ 𝒰 ∧ IsOpen U ∧ x ∈ U ∧ x ∈ A k ∧
      WithTopology.ofTopology ⁻¹' (U ∩ sarkhelEnvelope 2 A k) ⊆ W := by
    intro x
    obtain ⟨k, hxk⟩ := hA.exists_mem x
    obtain ⟨W, hW𝒰, hxW⟩ :=
      mem_sUnion.mp (h𝒰.2 ▸ mem_univ (WithTopology.toTopology (sarkhelTopology 2 A) x))
    have hWo : IsOpen[sarkhelTopology 2 A]
        (WithTopology.toTopology (sarkhelTopology 2 A) ⁻¹' W) :=
      (WithTopology.isOpen_iff (sarkhelTopology 2 A)).mp (h𝒰.1 W hW𝒰)
    let W₀ : Set Z := WithTopology.toTopology (sarkhelTopology 2 A) ⁻¹' W
    have hW₀_nhds : W₀ ∈ @nhds Z (sarkhelTopology 2 A) x :=
      @IsOpen.mem_nhds Z (sarkhelTopology 2 A) _ _ hWo hxW
    obtain ⟨B, ⟨U, m, hUo, rfl⟩, ⟨hxU, hxEm⟩, hBW⟩ :=
      (@TopologicalSpace.IsTopologicalBasis.mem_nhds_iff Z (sarkhelTopology 2 A) x W₀
        (sarkhelBasis 2 A) hbasis).mp hW₀_nhds
    refine ⟨W, U, k, hW𝒰, hUo, hxU, hxk, fun y ⟨hyU, hyEk⟩ ↦ ?_⟩
    have hmem : y.ofTopology ∈ WithTopology.toTopology (sarkhelTopology 2 A) ⁻¹' W :=
      hBW ⟨hyU, sarkhelEnvelope_subset_of_mem hA.pairwiseDisjoint hxEm hxk hyEk⟩
    simpa using hmem
  choose W U k hW𝒰 hUo hxU hxk hUW using hex
  obtain ⟨s, hscnt, hscov⟩ := isLindelof_univ.elim_countable_subcover U hUo
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨W '' s, image_subset_iff.mpr fun x _ ↦ hW𝒰 x, hscnt.image W, ?_⟩
  rw [eq_univ_iff_forall]
  intro y
  obtain ⟨x₀, hx₀s, hyUx₀⟩ := mem_iUnion₂.mp (hscov (mem_univ y.ofTopology))
  obtain ⟨m, ⟨hmUy, hmUx₀⟩, hmA2⟩ :=
    @Dense.inter_open_nonempty Z τ (A 2) (hA.dense 2) (U y.ofTopology ∩ U x₀)
      (@IsOpen.inter Z τ (U y.ofTopology) (U x₀) (hUo y.ofTopology) (hUo x₀))
      ⟨y.ofTopology, hxU y.ofTopology, hyUx₀⟩
  have hkm : k m = 2 := hA.eq_of_mem (hxk m) hmA2
  let V : Set Z := U y.ofTopology ∩ U x₀ ∩ U m
  have hVo : IsOpen V :=
    @IsOpen.inter Z τ _ _ (@IsOpen.inter Z τ _ _ (hUo y.ofTopology) (hUo x₀)) (hUo m)
  have hVne : V.Nonempty := ⟨m, ⟨hmUy, hmUx₀⟩, hxU m⟩
  obtain ⟨j₁, hj₁sub, hj₁d⟩ := exists_dense_subset_inter_sarkhelEnvelope_two hA (k x₀)
  obtain ⟨z₁, ⟨⟨_, hz₁Ux₀⟩, hz₁Um⟩, hz₁A⟩ :=
    @Dense.inter_open_nonempty Z τ (A j₁) hj₁d V hVo hVne
  obtain ⟨j₂, hj₂sub, hj₂d⟩ := exists_dense_subset_inter_sarkhelEnvelope_two hA (k y.ofTopology)
  obtain ⟨z₂, ⟨⟨hz₂Uy, _⟩, hz₂Um⟩, hz₂A⟩ :=
    @Dense.inter_open_nonempty Z τ (A j₂) hj₂d V hVo hVne
  let wz₁ : SarkhelSpace 2 Z A := WithTopology.toTopology (sarkhelTopology 2 A) z₁
  let wz₂ : SarkhelSpace 2 Z A := WithTopology.toTopology (sarkhelTopology 2 A) z₂
  have hwz₂_st1 : wz₂ ∈ iteratedStar 1 (⋃₀ (W '' s)) 𝒰 := by
    rw [@iteratedStar_one (SarkhelSpace 2 Z A), @Topology.mem_starOf (SarkhelSpace 2 Z A)]
    refine ⟨W m, hW𝒰 m, ⟨wz₁, ?_, ?_⟩, ?_⟩
    · exact hUW m ⟨hz₁Um, hkm ▸ (hj₁sub hz₁A).2⟩
    · exact mem_sUnion.mpr ⟨W x₀, ⟨x₀, hx₀s, rfl⟩, hUW x₀ ⟨hz₁Ux₀, (hj₁sub hz₁A).1⟩⟩
    · exact hUW m ⟨hz₂Um, hkm ▸ (hj₂sub hz₂A).2⟩
  rw [@mem_iteratedStar_succ (SarkhelSpace 2 Z A)]
  exact ⟨W y.ofTopology, hW𝒰 y.ofTopology,
    ⟨wz₂, hUW y.ofTopology ⟨hz₂Uy, (hj₂sub hz₂A).1⟩, hwz₂_st1⟩,
    hUW y.ofTopology ⟨hxU y.ofTopology,
      subset_sarkhelEnvelope_self 2 A (k y.ofTopology) (hxk y.ofTopology)⟩⟩

/-- Over any compact base space `Z` and dense $5$-piece partition `A`, `SarkhelSpace 2 Z A` is
$2$-star-Lindelöf. -/
theorem isStarLindelof_two_sarkhelSpace_of_compactSpace [CompactSpace Z] {A : Fin 5 → Set Z}
    (hA : IsDensePartition A) : IsStarLindelof 2 (SarkhelSpace 2 Z A) :=
  isStarLindelof_two_sarkhelSpace hA

/-- Over any nonempty compact base space `Z` and dense $5$-piece partition `A`, `SarkhelSpace 2 Z A`
is selectively $3$-star-ccc. -/
theorem isSelectivelyStarCCC_three_sarkhelSpace [CompactSpace Z] [Nonempty Z] {A : Fin 5 → Set Z}
    (hA : IsDensePartition A) : IsSelectivelyStarCCC 3 (SarkhelSpace 2 Z A) :=
  (isStarLindelof_two_sarkhelSpace_of_compactSpace hA).isSelectivelyStarCCC_succ

private lemma primeOneCover_isOpenCover {A : Fin 2 → Set Z} {κ : Type*} {J : κ → Set Z}
    (hA : IsDensePartition A) (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty)
    (hJcov : (A 1)ᶜ ⊆ ⋃ i, J i) :
    @Topology.IsOpenCover (SarkhelPrimeOneSpace Z A) _
      (insert (WithTopology.ofTopology ⁻¹' A 1 : Set (SarkhelPrimeOneSpace Z A))
        (Set.range fun i ↦ WithTopology.ofTopology ⁻¹' J i)) := by
  have hle : sarkhelPrimeOneTopology A ≤ τ := sarkhelPrimeOneTopology_le hA.iUnion_eq_univ
  rw [@Topology.isOpenCover_iff (SarkhelPrimeOneSpace Z A) _]
  refine ⟨?_, ?_⟩
  · rintro V (rfl | ⟨i, rfl⟩)
    · rw [WithTopology.isOpen_iff]
      have heq : WithTopology.toTopology (sarkhelPrimeOneTopology A) ⁻¹'
          (WithTopology.ofTopology ⁻¹' A 1) =
          Set.univ ∩ sarkhelPrimeOneEnvelope A 1 := (univ_inter (A 1)).symm
      rw [heq]
      exact @TopologicalSpace.isOpen_generateFrom_of_mem Z (sarkhelPrimeOneBasis A) _
        ⟨Set.univ, 1, @isOpen_univ Z τ, rfl⟩
    · rw [WithTopology.isOpen_iff]
      exact hle (J i) (hJopen i).1
  · rw [eq_univ_iff_forall]
    intro y
    by_cases hy1 : y.ofTopology ∈ A 1
    · exact mem_sUnion.mpr ⟨_, mem_insert _ _, hy1⟩
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp (hJcov hy1)
      exact mem_sUnion.mpr ⟨_, mem_insert_of_mem _ ⟨i, rfl⟩, hyi⟩

/-- If `Z` admits an uncountable pairwise disjoint family `J` of nonempty open sets covering
`(A 1)ᶜ` for a dense $2$-piece partition `A`, then `SarkhelPrimeOneSpace Z A` is not selectively
$1$-star-ccc. -/
theorem not_isSelectivelyStarCCC_one_sarkhelPrimeOneSpace {A : Fin 2 → Set Z}
    (hA : IsDensePartition A) {κ : Type*} (hcnt : ¬ Countable κ) {J : κ → Set Z}
    (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty) (hJdisj : Pairwise (Disjoint on J))
    (hJcov : (A 1)ᶜ ⊆ ⋃ i, J i) : ¬ IsSelectivelyStarCCC 1 (SarkhelPrimeOneSpace Z A) := by
  intro hsel
  rw [@isSelectivelyStarCCC_iff 1 (SarkhelPrimeOneSpace Z A) _] at hsel
  let 𝒜 : Set (Set (SarkhelPrimeOneSpace Z A)) :=
    Set.range fun i ↦ WithTopology.ofTopology ⁻¹' J i
  have h𝒜 : @IsMaximalPairwiseDisjointOpenFamily (SarkhelPrimeOneSpace Z A) _ 𝒜 :=
    isMaximalPairwiseDisjointOpenFamily_range_lift (m := 0) hA
      (subset_sarkhelPrimeOneEnvelope_self A)
      (sarkhelPrimeOneEnvelope_subset_of_mem hA.pairwiseDisjoint) hJopen hJdisj hJcov
  let 𝒰 : Set (Set (SarkhelPrimeOneSpace Z A)) := insert (WithTopology.ofTopology ⁻¹' A 1) 𝒜
  have h𝒰 : @Topology.IsOpenCover (SarkhelPrimeOneSpace Z A) _ 𝒰 :=
    primeOneCover_isOpenCover hA hJopen hJcov
  obtain ⟨S, hS, hcov⟩ := hsel 𝒰 h𝒰 (fun _ ↦ 𝒜) (fun _ ↦ h𝒜)
  have hS' : ∀ n, ∃ i, WithTopology.ofTopology ⁻¹' J i = S n := fun n ↦ hS n
  choose f hf using hS'
  obtain ⟨i₀, hi₀⟩ := exists_index_not_mem_range hcnt f
  obtain ⟨a, haJ, ha0⟩ :=
    @Dense.inter_open_nonempty Z τ (A 0) (hA.dense 0) (J i₀) (hJopen i₀).1 (hJopen i₀).2
  have ha_mem : WithTopology.toTopology (sarkhelPrimeOneTopology A) a ∈
      iteratedStar 1 (⋃ n, S n) 𝒰 :=
    hcov.symm ▸ mem_univ _
  rw [@iteratedStar_one (SarkhelPrimeOneSpace Z A),
    @Topology.mem_starOf (SarkhelPrimeOneSpace Z A)] at ha_mem
  obtain ⟨V, hV𝒰, ⟨w, hwV, hwU⟩, haV⟩ := ha_mem
  obtain ⟨n, hwn⟩ := mem_iUnion.mp hwU
  rw [← hf n] at hwn
  rcases hV𝒰 with rfl | ⟨j, rfl⟩
  · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)).le_bot ⟨ha0, haV⟩
  · have hji₀ : j = i₀ := by
      by_contra hne
      exact (hJdisj hne).le_bot ⟨haV, haJ⟩
    subst hji₀
    exact (hJdisj (hi₀ n)).le_bot ⟨hwV, hwn⟩

/-- Under the same hypotheses as `not_isSelectivelyStarCCC_one_sarkhelPrimeOneSpace`, the space
`SarkhelPrimeOneSpace Z A` is also not strongly $1$-star-Lindelöf (`¬ IsStronglyStarLindelof 1`). -/
theorem not_isStronglyStarLindelof_one_sarkhelPrimeOneSpace {A : Fin 2 → Set Z}
    (hA : IsDensePartition A) {κ : Type*} (hcnt : ¬ Countable κ) {J : κ → Set Z}
    (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty) (hJdisj : Pairwise (Disjoint on J))
    (hJcov : (A 1)ᶜ ⊆ ⋃ i, J i) : ¬ IsStronglyStarLindelof 1 (SarkhelPrimeOneSpace Z A) := by
  intro hssl
  rw [@isStronglyStarLindelof_iff 1 (SarkhelPrimeOneSpace Z A) _] at hssl
  let 𝒰 : Set (Set (SarkhelPrimeOneSpace Z A)) :=
    insert (WithTopology.ofTopology ⁻¹' A 1) (Set.range fun i ↦ WithTopology.ofTopology ⁻¹' J i)
  have h𝒰 : @Topology.IsOpenCover (SarkhelPrimeOneSpace Z A) _ 𝒰 :=
    primeOneCover_isOpenCover hA hJopen hJcov
  obtain ⟨C, hCcnt, hcov⟩ := hssl 𝒰 h𝒰
  obtain ⟨i₀, hi₀⟩ :=
    exists_index_disjoint_of_countable hcnt hJdisj (hCcnt.image WithTopology.ofTopology)
  obtain ⟨a, haJ, ha0⟩ :=
    @Dense.inter_open_nonempty Z τ (A 0) (hA.dense 0) (J i₀) (hJopen i₀).1 (hJopen i₀).2
  have ha_mem : WithTopology.toTopology (sarkhelPrimeOneTopology A) a ∈
      iteratedStar 1 C 𝒰 :=
    hcov.symm ▸ mem_univ _
  rw [@iteratedStar_one (SarkhelPrimeOneSpace Z A),
    @Topology.mem_starOf (SarkhelPrimeOneSpace Z A)] at ha_mem
  obtain ⟨V, hV𝒰, ⟨w, hwV, hwC⟩, haV⟩ := ha_mem
  rcases hV𝒰 with rfl | ⟨j, rfl⟩
  · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)).le_bot ⟨ha0, haV⟩
  · have hji₀ : j = i₀ := by
      by_contra hne
      exact (hJdisj hne).le_bot ⟨haV, haJ⟩
    subst hji₀
    exact hi₀.le_bot ⟨hwV, ⟨w, hwC, rfl⟩⟩

/-- For any Hausdorff base space `Z`, $2$-piece dense partition `A`, and distinguished point
`z₀ : Z`, if every countable subset avoiding `z₀` has its open neighborhoods in `Z` refined by a
countable family of nonempty open subsets of `Z`, then `IsStronglyStarLindelof 1` implies
`IsSelectivelyStarCCC 1` on `SarkhelPrimeOneSpace Z A`. -/
theorem isSelectivelyStarCCC_one_of_ssl_sarkhelPrimeOneSpace [T2Space Z]
    {A : Fin 2 → Set Z} (hA : IsDensePartition A) (z₀ : Z)
    (href : ∀ C₀ : Set Z, C₀.Countable → C₀ ⊆ {z : Z | z ≠ z₀} →
      ∃ ℬ : ℕ → Set Z, (∀ n, IsOpen (ℬ n) ∧ (ℬ n).Nonempty) ∧
        ∀ c ∈ C₀, ∀ V : Set Z, IsOpen V → c ∈ V → ∃ n, ℬ n ⊆ V)
    (hssl : IsStronglyStarLindelof 1 (SarkhelPrimeOneSpace Z A)) :
    IsSelectivelyStarCCC 1 (SarkhelPrimeOneSpace Z A) := by
  have : T2Space (SarkhelPrimeOneSpace Z A) := t2Space_sarkhelPrimeOneSpace hA.iUnion_eq_univ
  have hbasis :=
    @isTopologicalBasis_sarkhelPrimeOneBasis Z τ A hA.iUnion_eq_univ hA.pairwiseDisjoint
  intro 𝒰 h𝒰 𝒜 h𝒜
  let topPt : SarkhelPrimeOneSpace Z A :=
    WithTopology.toTopology (sarkhelPrimeOneTopology A) z₀
  obtain ⟨U₀, hU₀, htopU₀⟩ := h𝒰.exists_mem topPt
  obtain ⟨x₀, hx₀U₀, hx₀A₀⟩ :=
    (h𝒜 0).dense_sUnion.inter_open_nonempty U₀ (h𝒰.isOpen hU₀) ⟨topPt, htopU₀⟩
  obtain ⟨M₀, hM₀, hx₀M₀⟩ := mem_sUnion.mp hx₀A₀
  let 𝒲 : Set (Set (SarkhelPrimeOneSpace Z A)) := insert U₀ ((fun U ↦ U \ {topPt}) '' 𝒰)
  have h𝒲 : Topology.IsOpenCover 𝒲 := by
    rw [Topology.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · rintro W (rfl | ⟨U, hU, rfl⟩)
      · exact h𝒰.isOpen hU₀
      · exact (h𝒰.isOpen hU).sdiff isClosed_singleton
    · by_cases hy : y = topPt
      · exact mem_sUnion.mpr ⟨U₀, mem_insert _ _, hy ▸ htopU₀⟩
      · obtain ⟨U, hU, hyU⟩ := h𝒰.exists_mem y
        exact mem_sUnion.mpr ⟨U \ {topPt}, mem_insert_of_mem _ ⟨U, hU, rfl⟩, hyU, hy⟩
  obtain ⟨C, hCcnt, hCcov⟩ := hssl 𝒲 h𝒲
  let C₀ : Set Z := WithTopology.ofTopology '' (C \ {topPt})
  obtain ⟨ℬ, hℬo, hℬref⟩ := href C₀ ((hCcnt.mono sdiff_subset).image WithTopology.ofTopology)
    (by rintro _ ⟨w, ⟨_, hw⟩, rfl⟩ h; exact hw ((WithTopology.ofTopology_inj _).mp h))
  let G : ℕ → Set (SarkhelPrimeOneSpace Z A) :=
    fun n ↦ WithTopology.ofTopology ⁻¹' (ℬ n ∩ A 1)
  have hGmeet : ∀ n, ∃ M ∈ 𝒜 (n + 1), (G n ∩ M).Nonempty := fun n ↦ by
    have hGo : IsOpen (G n) := (WithTopology.isOpen_iff _).mpr <|
      @TopologicalSpace.isOpen_generateFrom_of_mem Z (sarkhelPrimeOneBasis A) _
        ⟨ℬ n, 1, (hℬo n).1, rfl⟩
    obtain ⟨z, hzB, hz1⟩ :=
      @Dense.inter_open_nonempty Z τ (A 1) (hA.dense 1) (ℬ n) (hℬo n).1 (hℬo n).2
    obtain ⟨w, hwG, hwA⟩ := (h𝒜 (n + 1)).dense_sUnion.inter_open_nonempty (G n) hGo
      ⟨WithTopology.toTopology (sarkhelPrimeOneTopology A) z, hzB, hz1⟩
    obtain ⟨M, hM, hwM⟩ := mem_sUnion.mp hwA
    exact ⟨M, hM, ⟨w, hwG, hwM⟩⟩
  choose M' hM'𝒜 hM'meet using hGmeet
  let M : ℕ → Set (SarkhelPrimeOneSpace Z A)
    | 0 => M₀
    | n + 1 => M' n
  refine ⟨M, fun k ↦ by cases k with | zero => exact hM₀ | succ n => exact hM'𝒜 n, ?_⟩
  rw [eq_univ_iff_forall]
  intro y
  have hy : y ∈ iteratedStar 1 C 𝒲 := hCcov.symm ▸ mem_univ y
  obtain ⟨W, hW𝒲, ⟨c, hcW, hcC⟩, hyW⟩ := Topology.mem_starOf.mp hy
  rw [iteratedStar_one, Topology.mem_starOf]
  rcases eq_or_mem_of_mem_insert hW𝒲 with hWU₀ | ⟨U, hU𝒰, rfl⟩
  · exact ⟨U₀, hU₀, ⟨x₀, hx₀U₀, mem_iUnion.mpr ⟨0, hx₀M₀⟩⟩, hWU₀ ▸ hyW⟩
  · have hUo : IsOpen[sarkhelPrimeOneTopology A]
        (WithTopology.toTopology (sarkhelPrimeOneTopology A) ⁻¹' U) :=
      (WithTopology.isOpen_iff _).mp (h𝒰.isOpen hU𝒰)
    obtain ⟨_, ⟨V, m, hVo, rfl⟩, ⟨hcV, _⟩, hBV⟩ :=
      (@TopologicalSpace.IsTopologicalBasis.mem_nhds_iff Z (sarkhelPrimeOneTopology A)
        c.ofTopology _ (sarkhelPrimeOneBasis A) hbasis).mp
        (@IsOpen.mem_nhds Z (sarkhelPrimeOneTopology A) _ _ hUo hcW.1)
    obtain ⟨n, hn⟩ := hℬref c.ofTopology ⟨c, ⟨hcC, hcW.2⟩, rfl⟩ V hVo hcV
    obtain ⟨w, hwG, hwM⟩ := hM'meet n
    have hA1m : A 1 ⊆ sarkhelPrimeOneEnvelope A m := by
      fin_cases m
      · exact subset_union_right
      · exact Subset.rfl
    exact ⟨U, hU𝒰, ⟨w, hBV ⟨hn hwG.1, hA1m hwG.2⟩, mem_iUnion.mpr ⟨n + 1, hwM⟩⟩, hyW.1⟩

private lemma sarkhelOneCover_isOpenCover {A : Fin 3 → Set Z} {κ : Type*} {J : κ → Set Z}
    (hA : IsDensePartition A) (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty)
    (hJcov : (A 2)ᶜ ⊆ ⋃ i, J i) :
    @Topology.IsOpenCover (SarkhelSpace 1 Z A) _
      (insert (WithTopology.ofTopology ⁻¹' sarkhelEnvelope 1 A 2 : Set (SarkhelSpace 1 Z A))
        (Set.range fun i ↦ WithTopology.ofTopology ⁻¹' J i)) := by
  have hle : sarkhelTopology 1 A ≤ τ := sarkhelTopology_le hA.iUnion_eq_univ
  rw [@Topology.isOpenCover_iff (SarkhelSpace 1 Z A) _]
  refine ⟨?_, ?_⟩
  · rintro V (rfl | ⟨i, rfl⟩)
    · rw [WithTopology.isOpen_iff]
      have heq : WithTopology.toTopology (sarkhelTopology 1 A) ⁻¹'
          (WithTopology.ofTopology ⁻¹' sarkhelEnvelope 1 A 2) =
          Set.univ ∩ sarkhelEnvelope 1 A 2 := (univ_inter _).symm
      rw [heq]
      exact @TopologicalSpace.isOpen_generateFrom_of_mem Z (sarkhelBasis 1 A) _
        ⟨Set.univ, 2, @isOpen_univ Z τ, rfl⟩
    · rw [WithTopology.isOpen_iff]
      exact hle (J i) (hJopen i).1
  · rw [eq_univ_iff_forall]
    intro y
    by_cases hy2 : y.ofTopology ∈ A 2
    · exact mem_sUnion.mpr ⟨_, mem_insert _ _, subset_sarkhelEnvelope_self 1 A 2 hy2⟩
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp (hJcov hy2)
      exact mem_sUnion.mpr ⟨_, mem_insert_of_mem _ ⟨i, rfl⟩, hyi⟩

/-- If `Z` admits an uncountable pairwise disjoint family `J` of nonempty open sets covering
`(A 2)ᶜ` for a dense $3$-piece partition `A`, then `SarkhelSpace 1 Z A` is not selectively
$1$-star-ccc. -/
theorem not_isSelectivelyStarCCC_one_sarkhelSpace {A : Fin 3 → Set Z}
    (hA : IsDensePartition A) {κ : Type*} (hcnt : ¬ Countable κ) {J : κ → Set Z}
    (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty) (hJdisj : Pairwise (Disjoint on J))
    (hJcov : (A 2)ᶜ ⊆ ⋃ i, J i) : ¬ IsSelectivelyStarCCC 1 (SarkhelSpace 1 Z A) := by
  intro hsel
  rw [@isSelectivelyStarCCC_iff 1 (SarkhelSpace 1 Z A) _] at hsel
  let 𝒜 : Set (Set (SarkhelSpace 1 Z A)) :=
    Set.range fun i ↦ WithTopology.ofTopology ⁻¹' J i
  have h𝒜 : @IsMaximalPairwiseDisjointOpenFamily (SarkhelSpace 1 Z A) _ 𝒜 :=
    isMaximalPairwiseDisjointOpenFamily_range_lift (m := 1) hA
      (subset_sarkhelEnvelope_self 1 A)
      (sarkhelEnvelope_subset_of_mem hA.pairwiseDisjoint) hJopen hJdisj hJcov
  let 𝒱 : Set (Set (SarkhelSpace 1 Z A)) :=
    insert (WithTopology.ofTopology ⁻¹' sarkhelEnvelope 1 A 2) 𝒜
  have h𝒱 : @Topology.IsOpenCover (SarkhelSpace 1 Z A) _ 𝒱 :=
    sarkhelOneCover_isOpenCover hA hJopen hJcov
  obtain ⟨S, hS, hcov⟩ := hsel 𝒱 h𝒱 (fun _ ↦ 𝒜) (fun _ ↦ h𝒜)
  have hS' : ∀ n, ∃ i, WithTopology.ofTopology ⁻¹' J i = S n := fun n ↦ hS n
  choose f hf using hS'
  obtain ⟨i₀, hi₀⟩ := exists_index_not_mem_range hcnt f
  obtain ⟨a, haJ, ha0⟩ :=
    @Dense.inter_open_nonempty Z τ (A 0) (hA.dense 0) (J i₀) (hJopen i₀).1 (hJopen i₀).2
  have ha_mem : WithTopology.toTopology (sarkhelTopology 1 A) a ∈
      iteratedStar 1 (⋃ n, S n) 𝒱 :=
    hcov.symm ▸ mem_univ _
  rw [@iteratedStar_one (SarkhelSpace 1 Z A),
    @Topology.mem_starOf (SarkhelSpace 1 Z A)] at ha_mem
  obtain ⟨V, hV𝒱, ⟨w, hwV, hwU⟩, haV⟩ := ha_mem
  obtain ⟨n, hwn⟩ := mem_iUnion.mp hwU
  rw [← hf n] at hwn
  rcases hV𝒱 with rfl | ⟨j, rfl⟩
  · have haE2 : a ∈ A 1 ∪ A 2 := by simpa [sarkhelEnvelope_one_two] using haV
    rcases haE2 with ha1 | ha2
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 1)).le_bot ⟨ha0, ha1⟩
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 2)).le_bot ⟨ha0, ha2⟩
  · have hji₀ : j = i₀ := by
      by_contra hne
      exact (hJdisj hne).le_bot ⟨haV, haJ⟩
    subst hji₀
    exact (hJdisj (hi₀ n)).le_bot ⟨hwV, hwn⟩

/-- Under the same hypotheses as `not_isSelectivelyStarCCC_one_sarkhelSpace`, the space
`SarkhelSpace 1 Z A` is also not strongly $1$-star-Lindelöf. -/
theorem not_isStronglyStarLindelof_one_sarkhelSpace {A : Fin 3 → Set Z}
    (hA : IsDensePartition A) {κ : Type*} (hcnt : ¬ Countable κ) {J : κ → Set Z}
    (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty) (hJdisj : Pairwise (Disjoint on J))
    (hJcov : (A 2)ᶜ ⊆ ⋃ i, J i) : ¬ IsStronglyStarLindelof 1 (SarkhelSpace 1 Z A) := by
  intro hssl
  rw [@isStronglyStarLindelof_iff 1 (SarkhelSpace 1 Z A) _] at hssl
  let 𝒱 : Set (Set (SarkhelSpace 1 Z A)) :=
    insert (WithTopology.ofTopology ⁻¹' sarkhelEnvelope 1 A 2)
      (Set.range fun i ↦ WithTopology.ofTopology ⁻¹' J i)
  have h𝒱 : @Topology.IsOpenCover (SarkhelSpace 1 Z A) _ 𝒱 :=
    sarkhelOneCover_isOpenCover hA hJopen hJcov
  obtain ⟨C, hCcnt, hcov⟩ := hssl 𝒱 h𝒱
  obtain ⟨i₀, hi₀⟩ :=
    exists_index_disjoint_of_countable hcnt hJdisj (hCcnt.image WithTopology.ofTopology)
  obtain ⟨a, haJ, ha0⟩ :=
    @Dense.inter_open_nonempty Z τ (A 0) (hA.dense 0) (J i₀) (hJopen i₀).1 (hJopen i₀).2
  have ha_mem : WithTopology.toTopology (sarkhelTopology 1 A) a ∈ iteratedStar 1 C 𝒱 :=
    hcov.symm ▸ mem_univ _
  rw [@iteratedStar_one (SarkhelSpace 1 Z A),
    @Topology.mem_starOf (SarkhelSpace 1 Z A)] at ha_mem
  obtain ⟨V, hV𝒱, ⟨w, hwV, hwC⟩, haV⟩ := ha_mem
  rcases hV𝒱 with rfl | ⟨j, rfl⟩
  · have haE2 : a ∈ A 1 ∪ A 2 := by simpa [sarkhelEnvelope_one_two] using haV
    rcases haE2 with ha1 | ha2
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 1)).le_bot ⟨ha0, ha1⟩
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 2)).le_bot ⟨ha0, ha2⟩
  · have hji₀ : j = i₀ := by
      by_contra hne
      exact (hJdisj hne).le_bot ⟨haV, haJ⟩
    subst hji₀
    exact hi₀.le_bot ⟨hwV, ⟨w, hwC, rfl⟩⟩

private def sarkhelTwoCover (A : Fin 5 → Set Z) {κ : Type*} (J : κ → Set Z) :
    Set (Set (SarkhelSpace 2 Z A)) :=
  insert (WithTopology.ofTopology ⁻¹' sarkhelEnvelope 2 A 4)
    {S | ∃ (i : κ) (k : Fin 5), k ≠ 4 ∧
      S = WithTopology.ofTopology ⁻¹' (J i ∩ sarkhelEnvelope 2 A k)}

private lemma sarkhelTwoCover_isOpenCover {A : Fin 5 → Set Z} {κ : Type*} {J : κ → Set Z}
    (hA : IsDensePartition A) (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty)
    (hJcov : (A 4)ᶜ ⊆ ⋃ i, J i) :
    @Topology.IsOpenCover (SarkhelSpace 2 Z A) _ (sarkhelTwoCover A J) := by
  rw [@Topology.isOpenCover_iff (SarkhelSpace 2 Z A) _]
  refine ⟨?_, ?_⟩
  · rintro V (rfl | ⟨i, k, _, rfl⟩)
    · rw [WithTopology.isOpen_iff]
      have heq : WithTopology.toTopology (sarkhelTopology 2 A) ⁻¹'
          (WithTopology.ofTopology ⁻¹' sarkhelEnvelope 2 A 4) =
          Set.univ ∩ sarkhelEnvelope 2 A 4 := (univ_inter _).symm
      rw [heq]
      exact @TopologicalSpace.isOpen_generateFrom_of_mem Z (sarkhelBasis 2 A) _
        ⟨Set.univ, 4, @isOpen_univ Z τ, rfl⟩
    · rw [WithTopology.isOpen_iff]
      exact @TopologicalSpace.isOpen_generateFrom_of_mem Z (sarkhelBasis 2 A) _
        ⟨J i, k, (hJopen i).1, rfl⟩
  · rw [eq_univ_iff_forall]
    intro y
    obtain ⟨k, hyk⟩ := hA.exists_mem y.ofTopology
    by_cases hk4 : k = 4
    · subst hk4
      exact mem_sUnion.mpr ⟨_, mem_insert _ _, subset_sarkhelEnvelope_self 2 A 4 hyk⟩
    · have hnot4 : y.ofTopology ∉ A 4 := fun hy4 ↦ hk4 (hA.eq_of_mem hyk hy4)
      obtain ⟨i, hyi⟩ := mem_iUnion.mp (hJcov hnot4)
      exact mem_sUnion.mpr ⟨_, mem_insert_of_mem _ ⟨i, k, hk4, rfl⟩,
        hyi, subset_sarkhelEnvelope_self 2 A k hyk⟩

private lemma disjoint_starOf_sarkhelTwoCover {A : Fin 5 → Set Z} {κ : Type*} {J : κ → Set Z}
    (hA : @IsDensePartition Z τ 5 A) (hJdisj : Pairwise (Disjoint on J))
    {B : Set (SarkhelSpace 2 Z A)} {i₀ : κ}
    (hBdisj : Disjoint (J i₀) (WithTopology.ofTopology '' B)) :
    Disjoint (iteratedStar 1 B (sarkhelTwoCover A J))
      (WithTopology.ofTopology ⁻¹' (J i₀ ∩ sarkhelEnvelope 2 A 0)) := by
  refine disjoint_left.mpr fun y hy1 ⟨hyJ0, hyE0⟩ ↦ ?_
  rw [@iteratedStar_one (SarkhelSpace 2 Z A),
    @Topology.mem_starOf (SarkhelSpace 2 Z A)] at hy1
  obtain ⟨V, hV, ⟨w, hwV, hwB⟩, hyV⟩ := hy1
  have hy01 : y.ofTopology ∈ A 0 ∪ A 1 := by simpa [sarkhelEnvelope_two_zero] using hyE0
  rcases hV with rfl | ⟨j, k, _, rfl⟩
  · have hy34 : y.ofTopology ∈ A 3 ∪ A 4 := by simpa [sarkhelEnvelope_two_four] using hyV
    rcases hy01 with hy0 | hy1' <;> rcases hy34 with hy3 | hy4
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 3)).le_bot ⟨hy0, hy3⟩
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 4)).le_bot ⟨hy0, hy4⟩
    · exact (hA.pairwiseDisjoint (by decide : (1 : Fin 5) ≠ 3)).le_bot ⟨hy1', hy3⟩
    · exact (hA.pairwiseDisjoint (by decide : (1 : Fin 5) ≠ 4)).le_bot ⟨hy1', hy4⟩
  · have hji₀ : j = i₀ := by
      by_contra hne
      exact (hJdisj hne).le_bot ⟨hyV.1, hyJ0⟩
    subst hji₀
    exact hBdisj.le_bot ⟨hwV.1, ⟨w, hwB, rfl⟩⟩

/-- For a dense $5$-piece partition `A`, no point of `A 0` lies in `sarkhelEnvelope 2 A k` when
`k ≠ 0`. -/
theorem not_mem_sarkhelEnvelope_two_of_mem_zero {A : Fin 5 → Set Z}
    (hA : IsDensePartition A) {a : Z} (ha0 : a ∈ A 0) {k : Fin 5} (hk0 : k ≠ 0) :
    a ∉ sarkhelEnvelope 2 A k := by
  intro haE
  fin_cases k
  · exact hk0 rfl
  · change a ∈ sarkhelEnvelope 2 A 1 at haE
    rw [sarkhelEnvelope_two_one] at haE
    exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 1)).le_bot ⟨ha0, haE⟩
  · change a ∈ sarkhelEnvelope 2 A 2 at haE
    rw [sarkhelEnvelope_two_two] at haE
    rcases haE with (ha1 | ha2) | ha3
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 1)).le_bot ⟨ha0, ha1⟩
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 2)).le_bot ⟨ha0, ha2⟩
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 3)).le_bot ⟨ha0, ha3⟩
  · change a ∈ sarkhelEnvelope 2 A 3 at haE
    rw [sarkhelEnvelope_two_three] at haE
    exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 3)).le_bot ⟨ha0, haE⟩
  · change a ∈ sarkhelEnvelope 2 A 4 at haE
    rw [sarkhelEnvelope_two_four] at haE
    rcases haE with ha3 | ha4
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 3)).le_bot ⟨ha0, ha3⟩
    · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 4)).le_bot ⟨ha0, ha4⟩

/-- If `Z` admits an uncountable pairwise disjoint family `J` of nonempty open sets covering
`(A 4)ᶜ` for a dense $5$-piece partition `A`, then `SarkhelSpace 2 Z A` is not selectively
$2$-star-ccc. -/
theorem not_isSelectivelyStarCCC_two_sarkhelSpace {A : Fin 5 → Set Z}
    (hA : IsDensePartition A) {κ : Type*} (hcnt : ¬ Countable κ) {J : κ → Set Z}
    (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty) (hJdisj : Pairwise (Disjoint on J))
    (hJcov : (A 4)ᶜ ⊆ ⋃ i, J i) : ¬ IsSelectivelyStarCCC 2 (SarkhelSpace 2 Z A) := by
  intro hsel
  rw [@isSelectivelyStarCCC_iff 2 (SarkhelSpace 2 Z A) _] at hsel
  let 𝒜 : Set (Set (SarkhelSpace 2 Z A)) :=
    Set.range fun i ↦ WithTopology.ofTopology ⁻¹' J i
  have h𝒜 : @IsMaximalPairwiseDisjointOpenFamily (SarkhelSpace 2 Z A) _ 𝒜 :=
    isMaximalPairwiseDisjointOpenFamily_range_lift (m := 3) hA
      (subset_sarkhelEnvelope_self 2 A)
      (sarkhelEnvelope_subset_of_mem hA.pairwiseDisjoint) hJopen hJdisj hJcov
  let 𝒱 := sarkhelTwoCover A J
  have h𝒱 : @Topology.IsOpenCover (SarkhelSpace 2 Z A) _ 𝒱 :=
    sarkhelTwoCover_isOpenCover hA hJopen hJcov
  obtain ⟨S, hS, hcov⟩ := hsel 𝒱 h𝒱 (fun _ ↦ 𝒜) (fun _ ↦ h𝒜)
  have hS' : ∀ n, ∃ i, WithTopology.ofTopology ⁻¹' J i = S n := fun n ↦ hS n
  choose f hf using hS'
  obtain ⟨i₀, hi₀⟩ := exists_index_not_mem_range hcnt f
  have hBdisj : Disjoint (J i₀) (WithTopology.ofTopology '' (⋃ n, S n)) := by
    refine disjoint_left.mpr fun z hz0 ⟨w, hw, hwz⟩ ↦ ?_
    obtain ⟨n, hwn⟩ := mem_iUnion.mp hw
    rw [← hf n] at hwn
    exact (hJdisj (hi₀ n)).le_bot ⟨hz0, hwz ▸ hwn⟩
  have hst1_disj := disjoint_starOf_sarkhelTwoCover hA hJdisj hBdisj
  obtain ⟨a, haJ0, ha0⟩ :=
    @Dense.inter_open_nonempty Z τ (A 0) (hA.dense 0) (J i₀) (hJopen i₀).1 (hJopen i₀).2
  have ha_mem : WithTopology.toTopology (sarkhelTopology 2 A) a ∈
      iteratedStar 2 (⋃ n, S n) 𝒱 :=
    hcov.symm ▸ mem_univ _
  rw [@mem_iteratedStar_succ (SarkhelSpace 2 Z A)] at ha_mem
  obtain ⟨V, hV, ⟨y, hyV, hyst1⟩, haV⟩ := ha_mem
  rcases hV with rfl | ⟨j, k, _, rfl⟩
  · exact not_mem_sarkhelEnvelope_two_of_mem_zero hA ha0 (by decide : (4 : Fin 5) ≠ 0) haV
  · have hji₀ : j = i₀ := by
      by_contra hne
      exact (hJdisj hne).le_bot ⟨haV.1, haJ0⟩
    have hk0 : k = 0 := by
      by_contra hne
      exact not_mem_sarkhelEnvelope_two_of_mem_zero hA ha0 hne haV.2
    subst hji₀ hk0
    exact hst1_disj.le_bot ⟨hyst1, hyV⟩

/-- Under the same hypotheses as `not_isSelectivelyStarCCC_two_sarkhelSpace`, the space
`SarkhelSpace 2 Z A` is not weakly strongly $1$-star-Lindelöf (`¬ IsWeaklyStronglyStarLindelof 1`).
-/
theorem not_isWeaklyStronglyStarLindelof_one_sarkhelSpace {A : Fin 5 → Set Z}
    (hA : IsDensePartition A) {κ : Type*} (hcnt : ¬ Countable κ) {J : κ → Set Z}
    (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty) (hJdisj : Pairwise (Disjoint on J))
    (hJcov : (A 4)ᶜ ⊆ ⋃ i, J i) : ¬ IsWeaklyStronglyStarLindelof 1 (SarkhelSpace 2 Z A) := by
  intro hwssl
  rw [@isWeaklyStronglyStarLindelof_iff 1 (SarkhelSpace 2 Z A) _] at hwssl
  let 𝒱 := sarkhelTwoCover A J
  have h𝒱 : @Topology.IsOpenCover (SarkhelSpace 2 Z A) _ 𝒱 :=
    sarkhelTwoCover_isOpenCover hA hJopen hJcov
  obtain ⟨C, hCcnt, hcl⟩ := hwssl 𝒱 h𝒱
  obtain ⟨i₀, hi₀⟩ :=
    exists_index_disjoint_of_countable hcnt hJdisj (hCcnt.image WithTopology.ofTopology)
  have hst1_disj := disjoint_starOf_sarkhelTwoCover hA hJdisj hi₀
  obtain ⟨a, haJ0, ha0⟩ :=
    @Dense.inter_open_nonempty Z τ (A 0) (hA.dense 0) (J i₀) (hJopen i₀).1 (hJopen i₀).2
  let W : Set (SarkhelSpace 2 Z A) :=
    WithTopology.ofTopology ⁻¹' (J i₀ ∩ sarkhelEnvelope 2 A 0)
  have hWo : @IsOpen (SarkhelSpace 2 Z A) _ W := by
    rw [WithTopology.isOpen_iff]
    exact @TopologicalSpace.isOpen_generateFrom_of_mem Z (sarkhelBasis 2 A) _
      ⟨J i₀, 0, (hJopen i₀).1, rfl⟩
  have haW : WithTopology.toTopology (sarkhelTopology 2 A) a ∈ W :=
    ⟨haJ0, subset_sarkhelEnvelope_self 2 A 0 ha0⟩
  have ha_cl : WithTopology.toTopology (sarkhelTopology 2 A) a ∈
      @closure (SarkhelSpace 2 Z A) _ (iteratedStar 1 C 𝒱) :=
    hcl.symm ▸ mem_univ _
  obtain ⟨y, hyW, hyst1⟩ := (@mem_closure_iff (SarkhelSpace 2 Z A) _ _ _).mp ha_cl W hWo haW
  exact hst1_disj.le_bot ⟨hyst1, hyW⟩

/-- Under the same hypotheses as `not_isSelectivelyStarCCC_two_sarkhelSpace`, the space
`SarkhelSpace 2 Z A` does not satisfy the discrete countable chain condition (`¬ HasDCCC`). -/
theorem not_hasDCCC_sarkhelSpace {A : Fin 5 → Set Z}
    (hA : IsDensePartition A) {κ : Type*} (hcnt : ¬ Countable κ) {J : κ → Set Z}
    (hJopen : ∀ i, IsOpen (J i) ∧ (J i).Nonempty) (hJdisj : Pairwise (Disjoint on J))
    (hJcov : (A 4)ᶜ ⊆ ⋃ i, J i) : ¬ HasDCCC (SarkhelSpace 2 Z A) := by
  intro hdccc
  rw [@hasDCCC_iff (SarkhelSpace 2 Z A) _] at hdccc
  have hle : sarkhelTopology 2 A ≤ τ := sarkhelTopology_le hA.iUnion_eq_univ
  let D : κ → Set (SarkhelSpace 2 Z A) :=
    fun i ↦ WithTopology.ofTopology ⁻¹' (J i ∩ sarkhelEnvelope 2 A 0)
  have hDne : ∀ i, (D i).Nonempty := fun i ↦ by
    obtain ⟨a, haJ, ha0⟩ :=
      @Dense.inter_open_nonempty Z τ (A 0) (hA.dense 0) (J i) (hJopen i).1 (hJopen i).2
    exact ⟨WithTopology.toTopology (sarkhelTopology 2 A) a, haJ,
      subset_sarkhelEnvelope_self 2 A 0 ha0⟩
  have hDopen : ∀ i, @IsOpen (SarkhelSpace 2 Z A) _ (D i) := fun i ↦ by
    rw [WithTopology.isOpen_iff]
    exact @TopologicalSpace.isOpen_generateFrom_of_mem Z (sarkhelBasis 2 A) _
      ⟨J i, 0, (hJopen i).1, rfl⟩
  have hDinj : Function.Injective D := by
    intro i₁ i₂ heq
    by_contra hne
    obtain ⟨w, hw₁⟩ := hDne i₁
    have hw₂ : w ∈ D i₂ := heq ▸ hw₁
    exact (hJdisj hne).le_bot ⟨hw₁.1, hw₂.1⟩
  have h𝒟 : @IsDiscreteOpenFamily (SarkhelSpace 2 Z A) _ (Set.range D) := by
    rw [@isDiscreteOpenFamily_iff (SarkhelSpace 2 Z A) _]
    refine ⟨?_, fun y ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨hDopen i, hDne i⟩
    · by_cases hy4 : y.ofTopology ∈ A 4
      · let W : Set (SarkhelSpace 2 Z A) := WithTopology.ofTopology ⁻¹' sarkhelEnvelope 2 A 4
        have hWo : @IsOpen (SarkhelSpace 2 Z A) _ W := by
          rw [WithTopology.isOpen_iff]
          have heq : WithTopology.toTopology (sarkhelTopology 2 A) ⁻¹' W =
              Set.univ ∩ sarkhelEnvelope 2 A 4 := (univ_inter _).symm
          rw [heq]
          exact @TopologicalSpace.isOpen_generateFrom_of_mem Z (sarkhelBasis 2 A) _
            ⟨Set.univ, 4, @isOpen_univ Z τ, rfl⟩
        refine ⟨W, @IsOpen.mem_nhds (SarkhelSpace 2 Z A) _ _ _ hWo
          (subset_sarkhelEnvelope_self 2 A 4 hy4), ?_⟩
        rintro _ ⟨i₁, rfl⟩ _ ⟨_, rfl⟩ ⟨z, ⟨_, hz0⟩, hz4⟩ _
        exfalso
        have hz01 : z.ofTopology ∈ A 0 ∪ A 1 := by simpa [sarkhelEnvelope_two_zero] using hz0
        have hz34 : z.ofTopology ∈ A 3 ∪ A 4 := by
          have hz4' : z.ofTopology ∈ sarkhelEnvelope 2 A 4 := hz4
          simpa [sarkhelEnvelope_two_four] using hz4'
        rcases hz01 with h0 | h1 <;> rcases hz34 with h3 | h4
        · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 3)).le_bot ⟨h0, h3⟩
        · exact (hA.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 4)).le_bot ⟨h0, h4⟩
        · exact (hA.pairwiseDisjoint (by decide : (1 : Fin 5) ≠ 3)).le_bot ⟨h1, h3⟩
        · exact (hA.pairwiseDisjoint (by decide : (1 : Fin 5) ≠ 4)).le_bot ⟨h1, h4⟩
      · obtain ⟨i₀, hyi₀⟩ := mem_iUnion.mp (hJcov hy4)
        let W : Set (SarkhelSpace 2 Z A) := WithTopology.ofTopology ⁻¹' J i₀
        have hWo : @IsOpen (SarkhelSpace 2 Z A) _ W := by
          rw [WithTopology.isOpen_iff]
          exact hle (J i₀) (hJopen i₀).1
        refine ⟨W, @IsOpen.mem_nhds (SarkhelSpace 2 Z A) _ _ _ hWo hyi₀, ?_⟩
        rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ ⟨z₁, ⟨hz₁, _⟩, hz₁0⟩ ⟨z₂, ⟨hz₂, _⟩, hz₂0⟩
        have h₁ : i₁ = i₀ := by
          by_contra hne
          exact (hJdisj hne).le_bot ⟨hz₁, hz₁0⟩
        have h₂ : i₂ = i₀ := by
          by_contra hne
          exact (hJdisj hne).le_bot ⟨hz₂, hz₂0⟩
        rw [h₁, h₂]
  have hrcnt : (Set.range D).Countable := hdccc (Set.range D) h𝒟
  have huniv_cnt : (Set.univ : Set κ).Countable := by
    have hpre : D ⁻¹' Set.range D = Set.univ := eq_univ_iff_forall.mpr mem_range_self
    rw [← hpre]
    exact hrcnt.preimage hDinj
  exact hcnt (countable_univ_iff.mp huniv_cnt)

end GeneralSarkhelTheorems

end Papers.arxiv_2409_15726
