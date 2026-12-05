module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.ComponentsAndNBO
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Topology.ConnectedComponents

/-!
# Vietoris Basis Properties and $G_\delta$ Borel Class of Non-$n$-Cut Hyperspaces

Establishes closedness of $\langle X_1, \dots, X_m \rangle$ for closed $X_i$ and the basic open
Vietoris basis on `NonemptyCompacts X`, proves that $M(X)$ (`meagerCompacts X`) is $G_\delta$, and
proves countable-intersection formulas and $G_\delta$ membership for $CC_n(X)$, $NBO_n(X)$,
$S_n(X)$, $NSC_n(X)$, and their intersections with $M(X)$ under standard Lean axioms.

## Main declarations

- **Vietoris & $M(X)$**: `isClosed_vietorisBasic_of_isClosed`, `isTopologicalBasis_vietorisBasic`,
  `supersetCompacts`, `isClosed_supersetCompacts`,
  `compl_meagerCompacts_eq_biUnion_supersetCompacts`,
  `isGDelta_meagerCompacts_of_secondCountable`, `isGDelta_meagerCompacts`.
- **$G_\delta$ slices & Borel classes**: `nboOpenSlice`, `shoreOpenSlice`, `ccOpenSlice`,
  `nboHyperspace_eq_iInter_nboOpenSlice`, `shoreHyperspace_eq_iInter_shoreOpenSlice`,
  `nscHyperspace_eq_iInter_shoreOpenSlice`, `ccHyperspace_eq_iInter_ccOpenSlice`,
  `isDegQ1_iff_of_compactSpace`, `isGDelta_ccHyperspace`, `isGDelta_nboHyperspace`,
  `isGDelta_shoreHyperspace`, `isGDelta_nscHyperspace`, `isGDelta_hyperspaces`,
  `isGDelta_inter_meagerCompacts`, `isGDelta_meagerShore`.

## Source correspondence & errata

- `arXiv:2403.15595v1`: `main.tex` L114–122, Proposition L644(i)–(iv) (L644–681), Theorem L695
  (L695–700), and Corollary L704 (L704–713). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace

/-! ### Part 1: Vietoris Closedness and Basis on `NonemptyCompacts X` (`main.tex` L114–122) -/

section VietorisPreliminaries
variable {X : Type*} [TopologicalSpace X]

/-- If $F_1, \dots, F_m$ are closed subsets of $X$, then $\langle F_1, \dots, F_m \rangle$ is
closed in `NonemptyCompacts X`. -/
theorem isClosed_vietorisBasic_of_isClosed {m : ℕ} {F : Fin m → Set X}
    (hF : ∀ i, IsClosed (F i)) : IsClosed (NonemptyCompacts.vietorisBasic F) := by
  have hEq : NonemptyCompacts.vietorisBasic F =
      NonemptyCompacts.vietorisUpper (⋃ i, F i) ∩ ⋂ i, NonemptyCompacts.vietorisLower (F i) := by
    ext A; simp only [NonemptyCompacts.mem_vietorisBasic_iff, mem_inter_iff,
      NonemptyCompacts.mem_vietorisUpper_iff, mem_iInter, NonemptyCompacts.mem_vietorisLower_iff]
  rw [hEq]
  exact (NonemptyCompacts.isClosed_vietorisUpper (isClosed_iUnion_of_finite hF)).inter
    (isClosed_iInter fun i ↦ NonemptyCompacts.isClosed_vietorisLower (hF i))

variable (X) in
/-- The collection of all basic Vietoris sets $\langle U_1, \dots, U_m \rangle$ with $U_i$ open in
$X$ forms a topological basis for `NonemptyCompacts X`. -/
theorem isTopologicalBasis_vietorisBasic :
    IsTopologicalBasis {B : Set (NonemptyCompacts X) |
      ∃ (m : ℕ) (U : Fin m → Set X), (∀ i, IsOpen (U i)) ∧
        B = NonemptyCompacts.vietorisBasic U} := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨_, _, hU, rfl⟩; exact NonemptyCompacts.isOpen_vietorisBasic hU)
    fun K W hKW hW ↦ ?_
  obtain ⟨B, ⟨m, -, U, hU, rfl⟩, hKB, hBW⟩ :=
    NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis.exists_subset_of_mem_open hKW hW
  exact ⟨NonemptyCompacts.vietorisBasic U, ⟨m, U, hU, rfl⟩, hKB, hBW⟩
end VietorisPreliminaries

/-! ### Part 2: $M(X)$ is a $G_\delta$ Subset of $2^X$ (`main.tex` L695–700) -/

section MeagerCompactsGDelta

/-- Family $\mathcal{U}_U = \{A \in 2^X \mid U \subseteq A\}$ of nonempty compacts containing a
given subset $U \subseteq X$. -/
def supersetCompacts (X : Type*) [TopologicalSpace X] (U : Set X) : Set (NonemptyCompacts X) :=
  {A | U ⊆ (A : Set X)}

lemma supersetCompacts_def (X : Type*) [TopologicalSpace X] (U : Set X) :
    supersetCompacts X U = {A : NonemptyCompacts X | U ⊆ (A : Set X)} := by rfl

@[simp, grind =] lemma mem_supersetCompacts_iff {X : Type*} [TopologicalSpace X] {U : Set X}
    {A : NonemptyCompacts X} : A ∈ supersetCompacts X U ↔ U ⊆ (A : Set X) := by
  rw [supersetCompacts_def]; rfl

/-- In a $T_1$ space $X$, `supersetCompacts X U` is closed in `NonemptyCompacts X` for every
$U \subseteq X$. -/
theorem isClosed_supersetCompacts {X : Type*} [TopologicalSpace X] [T1Space X] (U : Set X) :
    IsClosed (supersetCompacts X U) := by
  have hEq : supersetCompacts X U = ⋂ x ∈ U, NonemptyCompacts.vietorisLower ({x} : Set X) := by
    ext A; simp [Set.subset_def]
  rw [hEq]
  exact isClosed_biInter fun x _ ↦ NonemptyCompacts.isClosed_vietorisLower isClosed_singleton

/-- In a second-countable space $X$, the complement of `meagerCompacts X` is the countable union
of `supersetCompacts X U` over $U \in \mathrm{countableBasis}(X)$. -/
theorem compl_meagerCompacts_eq_biUnion_supersetCompacts {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] :
    (meagerCompacts X)ᶜ = ⋃ U ∈ countableBasis X, supersetCompacts X U := by
  ext A
  simp only [mem_compl_iff, mem_meagerCompacts_iff, ← nonempty_iff_ne_empty, mem_iUnion₂,
    mem_supersetCompacts_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨U, hU, hUA⟩ ↦ ?_⟩
  · obtain ⟨U, hUb, -, hUi⟩ :=
      (isBasis_countableBasis X).exists_subset_of_mem_open hx isOpen_interior
    exact ⟨U, hUb, hUi.trans interior_subset⟩
  · exact (nonempty_of_mem_countableBasis hU).mono
      (interior_maximal hUA (isOpen_of_mem_countableBasis hU))

/-- In any second-countable $T_1$ space $X$, `meagerCompacts X` is a $G_\delta$ set. -/
theorem isGDelta_meagerCompacts_of_secondCountable {X : Type*} [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] : IsGδ (meagerCompacts X) := by
  have hEq : meagerCompacts X = ⋂ U ∈ countableBasis X, (supersetCompacts X U)ᶜ := by
    rw [← compl_iUnion₂, ← compl_meagerCompacts_eq_biUnion_supersetCompacts, compl_compl]
  rw [hEq]
  exact IsGδ.biInter_of_isOpen (countable_countableBasis X)
    fun U _ ↦ (isClosed_supersetCompacts U).isOpen_compl

/-- In any compact metric space $X$, $M(X)$ (`meagerCompacts X`) is a $G_\delta$ set in $2^X$. -/
theorem isGDelta_meagerCompacts {X : Type*} [MetricSpace X] [CompactSpace X] :
    IsGδ (meagerCompacts X) :=
  isGDelta_meagerCompacts_of_secondCountable
end MeagerCompactsGDelta

/-! ### Part 3: $G_\delta$ Class of $NBO_n(X)$, $S_n(X)$, and $NSC_n(X)$
(`main.tex` L644–681, items (ii)–(iv)) -/

section SecondCountableBorelSlices

/-- Open Vietoris slice $NBO_{\mathcal{U}}$ for a finite family $\mathcal{U}$ of basis sets. -/
def nboOpenSlice (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] (n : ℕ)
    (ℱ : Finset (countableBasis X)) : Set (NonemptyCompacts X) :=
  (⋃ K ∈ {K ∈ compactsLeComponents X n | ∀ U ∈ ℱ, (interior (K : Set X) ∩ U.1).Nonempty},
    NonemptyCompacts.vietorisUpper ((K : Set X)ᶜ)) ∪ ⋃ U ∈ ℱ, NonemptyCompacts.vietorisLower U.1

lemma nboOpenSlice_def (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] (n : ℕ)
    (ℱ : Finset (countableBasis X)) : nboOpenSlice X n ℱ =
      (⋃ K ∈ {K ∈ compactsLeComponents X n | ∀ U ∈ ℱ, (interior (K : Set X) ∩ U.1).Nonempty},
        NonemptyCompacts.vietorisUpper ((K : Set X)ᶜ)) ∪
      ⋃ U ∈ ℱ, NonemptyCompacts.vietorisLower U.1 := by rfl

@[simp, grind =] lemma mem_nboOpenSlice_iff {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {n : ℕ} {ℱ : Finset (countableBasis X)} {A : NonemptyCompacts X} :
    A ∈ nboOpenSlice X n ℱ ↔
      (∃ K ∈ compactsLeComponents X n,
        (∀ U ∈ ℱ, (interior (K : Set X) ∩ U.1).Nonempty) ∧ (A : Set X) ⊆ (K : Set X)ᶜ) ∨
      ∃ U ∈ ℱ, ((A : Set X) ∩ U.1).Nonempty := by
  rw [nboOpenSlice_def]; simp only [mem_union, mem_iUnion, mem_sep_iff,
    NonemptyCompacts.mem_vietorisUpper_iff, NonemptyCompacts.mem_vietorisLower_iff, exists_prop]
  exact or_congr ⟨fun ⟨K, ⟨hK, hU⟩, hAK⟩ ↦ ⟨K, hK, hU, hAK⟩,
    fun ⟨K, hK, hU, hAK⟩ ↦ ⟨K, ⟨hK, hU⟩, hAK⟩⟩ Iff.rfl

/-- Open Vietoris slice $S_{\mathcal{U}}$ for a finite family $\mathcal{U}$ of basic open sets. -/
def shoreOpenSlice (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] (n : ℕ)
    (ℱ : Finset (countableBasis X)) : Set (NonemptyCompacts X) :=
  (⋃ K ∈ {K ∈ compactsLeComponents X n | ∀ U ∈ ℱ, ((K : Set X) ∩ U.1).Nonempty},
    NonemptyCompacts.vietorisUpper ((K : Set X)ᶜ)) ∪ ⋃ U ∈ ℱ, NonemptyCompacts.vietorisLower U.1

lemma shoreOpenSlice_def (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] (n : ℕ)
    (ℱ : Finset (countableBasis X)) : shoreOpenSlice X n ℱ =
      (⋃ K ∈ {K ∈ compactsLeComponents X n | ∀ U ∈ ℱ, ((K : Set X) ∩ U.1).Nonempty},
        NonemptyCompacts.vietorisUpper ((K : Set X)ᶜ)) ∪
      ⋃ U ∈ ℱ, NonemptyCompacts.vietorisLower U.1 := by rfl

@[simp, grind =] lemma mem_shoreOpenSlice_iff {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {n : ℕ} {ℱ : Finset (countableBasis X)} {A : NonemptyCompacts X} :
    A ∈ shoreOpenSlice X n ℱ ↔
      (∃ K ∈ compactsLeComponents X n,
        (∀ U ∈ ℱ, ((K : Set X) ∩ U.1).Nonempty) ∧ (A : Set X) ⊆ (K : Set X)ᶜ) ∨
      ∃ U ∈ ℱ, ((A : Set X) ∩ U.1).Nonempty := by
  rw [shoreOpenSlice_def]; simp only [mem_union, mem_iUnion, mem_sep_iff,
    NonemptyCompacts.mem_vietorisUpper_iff, NonemptyCompacts.mem_vietorisLower_iff, exists_prop]
  exact or_congr ⟨fun ⟨K, ⟨hK, hU⟩, hAK⟩ ↦ ⟨K, hK, hU, hAK⟩,
    fun ⟨K, hK, hU, hAK⟩ ↦ ⟨K, ⟨hK, hU⟩, hAK⟩⟩ Iff.rfl

section SliceTheorems
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]

omit [T2Space X] in
private lemma exists_countableBasis_subset {V : Set X} (hVo : IsOpen V) (hVne : V.Nonempty) :
    ∃ B : countableBasis X, B.1 ⊆ V := by
  obtain ⟨x, hx⟩ := hVne
  obtain ⟨B, hBb, -, hBV⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hVo
  exact ⟨⟨B, hBb⟩, hBV⟩

/-- In a second-countable Hausdorff space $X$, every `nboOpenSlice X n ℱ` is open. -/
theorem isOpen_nboOpenSlice (n : ℕ) (ℱ : Finset (countableBasis X)) :
    IsOpen (nboOpenSlice X n ℱ) := by
  rw [nboOpenSlice_def]; exact (isOpen_biUnion fun K _ ↦
    NonemptyCompacts.isOpen_vietorisUpper K.isCompact.isClosed.isOpen_compl).union
      (isOpen_biUnion fun U _ ↦
        NonemptyCompacts.isOpen_vietorisLower (isOpen_of_mem_countableBasis U.2))

/-- In a second-countable Hausdorff space $X$, every `shoreOpenSlice X n ℱ` is open. -/
theorem isOpen_shoreOpenSlice (n : ℕ) (ℱ : Finset (countableBasis X)) :
    IsOpen (shoreOpenSlice X n ℱ) := by
  rw [shoreOpenSlice_def]; exact (isOpen_biUnion fun K _ ↦
    NonemptyCompacts.isOpen_vietorisUpper K.isCompact.isClosed.isOpen_compl).union
      (isOpen_biUnion fun U _ ↦
        NonemptyCompacts.isOpen_vietorisLower (isOpen_of_mem_countableBasis U.2))

/-- Countable intersection representation $NBO_n(X) = \bigcap_{\mathcal{U} \in \mathcal{C}}
NBO_{\mathcal{U}}$ over nonempty finite subsets of `countableBasis X`. -/
theorem nboHyperspace_eq_iInter_nboOpenSlice (n : ℕ) :
    nboHyperspace X n =
      ⋂ (ℱ : {ℱ : Finset (countableBasis X) // ℱ.Nonempty}), nboOpenSlice X n ℱ.1 := by
  ext A; rw [lemanbo_compactsLeComponents, mem_iInter]
  refine ⟨fun hA ⟨ℱ, hℱ_ne⟩ ↦ ?_, fun hA 𝒱 h𝒱_fin h𝒱_ne h𝒱 ↦ ?_⟩
  · rw [mem_nboOpenSlice_iff]
    by_cases hhit : ∃ U ∈ ℱ, ((A : Set X) ∩ U.1).Nonempty
    · exact Or.inr hhit
    · push Not at hhit
      obtain ⟨K, hK, hKA, hKU⟩ := hA (Subtype.val '' (ℱ : Set (countableBasis X)))
        (ℱ.finite_toSet.image _) (hℱ_ne.to_set.image _)
        (by rintro _ ⟨U, hUℱ, rfl⟩
            exact ⟨isOpen_of_mem_countableBasis U.2, nonempty_of_mem_countableBasis U.2,
              fun x hxU hxA ↦ not_nonempty_iff_eq_empty.mpr (hhit U hUℱ) ⟨x, hxA, hxU⟩⟩)
      exact Or.inl ⟨K, hK, fun U hU ↦ hKU U.1 ⟨U, hU, rfl⟩, subset_compl_comm.mp hKA⟩
  · classical
    have : Finite 𝒱 := h𝒱_fin.to_subtype
    let _ : Fintype 𝒱 := Fintype.ofFinite _
    have : Nonempty 𝒱 := h𝒱_ne.to_subtype
    choose B hBV using fun V : 𝒱 ↦
      exists_countableBasis_subset (h𝒱 V.1 V.2).1 (h𝒱 V.1 V.2).2.1
    let ℱ : Finset (countableBasis X) := Finset.univ.image B
    rcases mem_nboOpenSlice_iff.mp (hA ⟨ℱ, Finset.univ_nonempty.image B⟩) with
      ⟨K, hK, hKU, hAK⟩ | ⟨U, hUℱ, x, hxA, hxU⟩
    · exact ⟨K, hK, subset_compl_comm.mp hAK, fun V hV ↦
        (hKU (B ⟨V, hV⟩) (Finset.mem_image_of_mem B (Finset.mem_univ _))).mono
          (inter_subset_inter_right _ (hBV ⟨V, hV⟩))⟩
    · obtain ⟨V, -, rfl⟩ := Finset.mem_image.mp hUℱ
      exact False.elim ((h𝒱 V.1 V.2).2.2 (hBV V hxU) hxA)

/-- Countable intersection representation $S_n(X) = \bigcap_{\mathcal{U} \in \mathcal{C}}
S_{\mathcal{U}}$ over nonempty finite subsets of `countableBasis X`. -/
theorem shoreHyperspace_eq_iInter_shoreOpenSlice (n : ℕ) :
    shoreHyperspace X n =
      ⋂ (ℱ : {ℱ : Finset (countableBasis X) // ℱ.Nonempty}), shoreOpenSlice X n ℱ.1 := by
  ext A
  have hAo : IsOpen (A : Set X)ᶜ := A.isCompact.isClosed.isOpen_compl
  rw [mem_shoreHyperspace_iff, isDegQ5_subtype_iff_of_isOpen hAo, mem_iInter]
  refine ⟨fun hA ⟨ℱ, hℱ_ne⟩ ↦ ?_, fun hA ↦ ?_⟩
  · rw [mem_shoreOpenSlice_iff]
    rcases hA with hAu | ⟨_, hQ5⟩
    · obtain ⟨U₀, hU₀⟩ := hℱ_ne
      exact Or.inr ⟨U₀, hU₀, by simpa [hAu] using nonempty_of_mem_countableBasis U₀.2⟩
    · by_cases hhit : ∃ U ∈ ℱ, ((A : Set X) ∩ U.1).Nonempty
      · exact Or.inr hhit
      · push Not at hhit
        obtain ⟨D, h1, h2, hDA, h3, h4⟩ := hQ5 (Subtype.val '' (ℱ : Set (countableBasis X)))
          (ℱ.finite_toSet.image _)
          (by rintro _ ⟨U, hUℱ, rfl⟩
              exact ⟨isOpen_of_mem_countableBasis U.2, nonempty_of_mem_countableBasis U.2,
                fun x hxU hxA ↦ not_nonempty_iff_eq_empty.mpr (hhit U hUℱ) ⟨x, hxA, hxU⟩⟩)
        exact Or.inl ⟨⟨⟨D, h2⟩, h1⟩, mem_compactsLeComponents_iff.mpr h3,
          fun U hU ↦ h4 U.1 ⟨U, hU, rfl⟩, subset_compl_comm.mp hDA⟩
  · by_cases hAu : (A : Set X) = univ
    · exact Or.inl hAu
    · refine Or.inr ⟨nonempty_compl.mpr hAu, fun 𝒱 h𝒱_fin h𝒱 ↦ ?_⟩
      have hne_case : ∀ 𝒲 : Set (Set X), 𝒲.Finite → 𝒲.Nonempty →
          (∀ V ∈ 𝒲, IsOpen V ∧ V.Nonempty ∧ V ⊆ (A : Set X)ᶜ) →
          ∃ D : Set X, D.Nonempty ∧ IsCompact D ∧ D ⊆ (A : Set X)ᶜ ∧
            ENat.card (ConnectedComponents D) ≤ n ∧ ∀ V ∈ 𝒲, (D ∩ V).Nonempty := by
        intro 𝒲 h𝒲_fin h𝒲_ne h𝒲; classical
        have : Finite 𝒲 := h𝒲_fin.to_subtype
        let _ : Fintype 𝒲 := Fintype.ofFinite _
        have : Nonempty 𝒲 := h𝒲_ne.to_subtype
        choose B hBV using fun V : 𝒲 ↦
          exists_countableBasis_subset (h𝒲 V.1 V.2).1 (h𝒲 V.1 V.2).2.1
        let ℱ : Finset (countableBasis X) := Finset.univ.image B
        rcases mem_shoreOpenSlice_iff.mp (hA ⟨ℱ, Finset.univ_nonempty.image B⟩) with
          ⟨K, hK, hKU, hAK⟩ | ⟨U, hUℱ, x, hxA, hxU⟩
        · exact ⟨K, K.nonempty, K.isCompact, subset_compl_comm.mp hAK,
            mem_compactsLeComponents_iff.mp hK, fun V hV ↦
              (hKU (B ⟨V, hV⟩) (Finset.mem_image_of_mem B (Finset.mem_univ _))).mono
                (inter_subset_inter_right _ (hBV ⟨V, hV⟩))⟩
        · obtain ⟨V, -, rfl⟩ := Finset.mem_image.mp hUℱ
          exact False.elim ((h𝒲 V.1 V.2).2.2 (hBV V hxU) hxA)
      rcases eq_empty_or_nonempty 𝒱 with rfl | h𝒱_ne
      · obtain ⟨D, h1, h2, h3, h4, -⟩ := hne_case {(A : Set X)ᶜ} (finite_singleton _)
          (singleton_nonempty _) (by simp [hAo, nonempty_compl.mpr hAu])
        exact ⟨D, h1, h2, h3, h4, fun _ h ↦ h.elim⟩
      · exact hne_case 𝒱 h𝒱_fin h𝒱_ne h𝒱

/-- Countable intersection representation of $NSC_n(X)$ over nonempty finite subsets of
`countableBasis X` of cardinality at most $n + 1$. -/
theorem nscHyperspace_eq_iInter_shoreOpenSlice (n : ℕ) :
    nscHyperspace X n =
      ⋂ (ℱ : {ℱ : Finset (countableBasis X) // ℱ.Nonempty ∧ ℱ.card ≤ n + 1}),
        shoreOpenSlice X n ℱ.1 := by
  ext A
  have hAo : IsOpen (A : Set X)ᶜ := A.isCompact.isClosed.isOpen_compl
  rw [mem_nscHyperspace_iff, isDegQ6_subtype_iff_of_isOpen hAo, mem_iInter]
  refine ⟨fun hA ⟨ℱ, hℱ_ne, hℱ_card⟩ ↦ ?_, fun hA ↦ ?_⟩
  · rw [mem_shoreOpenSlice_iff]
    rcases hA with hAu | ⟨_, hQ6⟩
    · obtain ⟨U₀, hU₀⟩ := hℱ_ne
      exact Or.inr ⟨U₀, hU₀, by simpa [hAu] using nonempty_of_mem_countableBasis U₀.2⟩
    · by_cases hhit : ∃ U ∈ ℱ, ((A : Set X) ∩ U.1).Nonempty
      · exact Or.inr hhit
      · push Not at hhit; obtain ⟨U₀, hU₀⟩ := hℱ_ne
        let e : Fin ℱ.card ≃ ℱ := ℱ.equivFin.symm
        let V : Fin (n + 1) → countableBasis X := fun i ↦
          if hi : i.1 < ℱ.card then (e ⟨i.1, hi⟩).1 else U₀
        have hV_mem : ∀ i, V i ∈ ℱ := fun i ↦ by
          dsimp only [V]; split_ifs with hi
          · exact (e ⟨i.1, hi⟩).2
          · exact hU₀
        obtain ⟨D, h1, h2, hDA, h3, h4⟩ := hQ6 (fun i ↦ (V i).1) fun i ↦
          ⟨isOpen_of_mem_countableBasis (V i).2, nonempty_of_mem_countableBasis (V i).2,
            fun x hxV hxA ↦ not_nonempty_iff_eq_empty.mpr (hhit (V i) (hV_mem i)) ⟨x, hxA, hxV⟩⟩
        refine Or.inl ⟨⟨⟨D, h2⟩, h1⟩, mem_compactsLeComponents_iff.mpr h3, fun U hU ↦ ?_,
          subset_compl_comm.mp hDA⟩
        let idx : Fin ℱ.card := e.symm ⟨U, hU⟩
        let i : Fin (n + 1) := ⟨idx.1, idx.2.trans_le hℱ_card⟩
        have hVi : V i = U := by
          dsimp only [V]; split_ifs with hi
          · exact congrArg Subtype.val (e.apply_symm_apply ⟨U, hU⟩)
          · exact False.elim (hi idx.2)
        change (D ∩ U.1).Nonempty; rw [← hVi]; exact h4 i
  · by_cases hAu : (A : Set X) = univ
    · exact Or.inl hAu
    · refine Or.inr ⟨nonempty_compl.mpr hAu, fun V hV ↦ ?_⟩; classical
      choose B hBV using fun i : Fin (n + 1) ↦
        exists_countableBasis_subset (hV i).1 (hV i).2.1
      let ℱ : Finset (countableBasis X) := Finset.univ.image B
      rcases mem_shoreOpenSlice_iff.mp
        (hA ⟨ℱ, Finset.univ_nonempty.image B, Finset.card_image_le.trans (by simp)⟩) with
        ⟨K, hK, hKU, hAK⟩ | ⟨U, hUℱ, x, hxA, hxU⟩
      · exact ⟨K, K.nonempty, K.isCompact, subset_compl_comm.mp hAK,
          mem_compactsLeComponents_iff.mp hK, fun i ↦
            (hKU (B i) (Finset.mem_image_of_mem B (Finset.mem_univ i))).mono
              (inter_subset_inter_right _ (hBV i))⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hUℱ
        exact False.elim ((hV i).2.2 (hBV i hxU) hxA)

/-- In a second-countable Hausdorff space $X$, $NBO_n(X)$ is a $G_\delta$ set. -/
theorem isGDelta_nboHyperspace_of_secondCountable (n : ℕ) : IsGδ (nboHyperspace X n) := by
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  rw [nboHyperspace_eq_iInter_nboOpenSlice]
  exact IsGδ.iInter_of_isOpen fun ℱ ↦ isOpen_nboOpenSlice n ℱ.1

/-- In a second-countable Hausdorff space $X$, $S_n(X)$ is a $G_\delta$ set. -/
theorem isGDelta_shoreHyperspace_of_secondCountable (n : ℕ) : IsGδ (shoreHyperspace X n) := by
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  rw [shoreHyperspace_eq_iInter_shoreOpenSlice]
  exact IsGδ.iInter_of_isOpen fun ℱ ↦ isOpen_shoreOpenSlice n ℱ.1

/-- In a second-countable Hausdorff space $X$, $NSC_n(X)$ is a $G_\delta$ set. -/
theorem isGDelta_nscHyperspace_of_secondCountable (n : ℕ) : IsGδ (nscHyperspace X n) := by
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  rw [nscHyperspace_eq_iInter_shoreOpenSlice]
  exact IsGδ.iInter_of_isOpen fun ℱ ↦ isOpen_shoreOpenSlice n ℱ.1
end SliceTheorems
end SecondCountableBorelSlices

/-! ### Part 4: $G_\delta$ Class of $CC_n(X)$ and Meager Intersections
(`main.tex` L644–660, L704–713) -/

section MetricCCHyperspaceAndCorollaries

private lemma ncard_range_le_card_aux {ι α : Type*} [Fintype ι] (f : ι → α) :
    (range f).ncard ≤ Fintype.card ι := by
  rw [← image_univ]; exact (Set.ncard_image_le (toFinite univ)).trans (by simp)

/-- On any compact topological space $E$, `IsDegQ1 E n` holds if and only if $E$ is nonempty and
has at most $n$ connected components. -/
theorem isDegQ1_iff_of_compactSpace {E : Type*} [TopologicalSpace E] [CompactSpace E] {n : ℕ} :
    IsDegQ1 E n ↔ Nonempty E ∧ ENat.card (ConnectedComponents E) ≤ n := by
  refine ⟨fun h ↦
      ⟨h.nonempty, (isDegQ7_iff.mp h.isDegQ2.isDegQ3.isDegQ4.isDegQ5.isDegQ6.isDegQ7).2⟩,
    fun ⟨hne, hcard⟩ ↦ ?_⟩
  classical
  have : Finite (ConnectedComponents E) :=
    ENat.card_lt_top.mp (hcard.trans_lt (WithTop.coe_lt_top n))
  have : DiscreteTopology (ConnectedComponents E) := Finite.instDiscreteTopology
  let _ : Fintype (ConnectedComponents E) := Fintype.ofFinite _
  have hF_le : Fintype.card (ConnectedComponents E) ≤ n := by
    simpa [ENat.card_eq_coe_fintype_card] using hcard
  choose rep hrep using ConnectedComponents.surjective_coe (α := E)
  have : Nonempty (ConnectedComponents E) := ConnectedComponents.nonempty_iff_nonempty.mpr hne
  refine isDegQ1_iff.mpr ⟨range rep, range_nonempty rep, finite_range rep,
    (ncard_range_le_card_aux rep).trans hF_le, fun z ↦ ?_⟩
  have hcomp_open : IsOpen (connectedComponent z) := by
    have heq : connectedComponent z = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z} :=
      Set.ext fun _ ↦ ⟨ConnectedComponents.coe_eq_coe'.mpr, ConnectedComponents.coe_eq_coe'.mp⟩
    exact heq ▸ (isOpen_discrete _).preimage ConnectedComponents.continuous_coe
  exact ⟨connectedComponent z, isContinuum_iff.mpr
      ⟨⟨z, mem_connectedComponent⟩, isClosed_connectedComponent.isCompact,
        isConnected_connectedComponent⟩,
    hcomp_open.interior_eq.symm ▸ mem_connectedComponent,
    ⟨rep (ConnectedComponents.mk z), mem_range_self _,
      ConnectedComponents.coe_eq_coe'.mp (hrep _)⟩⟩

/-- Open Vietoris cover slice $CC_n^k(X)$ of finite tuples of nonempty open sets of diameter
$< 1 / k$ whose complement is empty or $n$-$Q1$. -/
def ccOpenSlice (X : Type*) [PseudoMetricSpace X] (n k : ℕ) : Set (NonemptyCompacts X) :=
  ⋃ (m : ℕ) (U : Fin m → Set X)
    (_ : ∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Metric.diam (U i) < 1 / (k : ℝ))
    (_ : (⋃ i, U i) = univ ∨ IsDegQ1 ↥(⋃ i, U i)ᶜ n),
    NonemptyCompacts.vietorisBasic U

lemma ccOpenSlice_def (X : Type*) [PseudoMetricSpace X] (n k : ℕ) :
    ccOpenSlice X n k =
      ⋃ (m : ℕ) (U : Fin m → Set X)
        (_ : ∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Metric.diam (U i) < 1 / (k : ℝ))
        (_ : (⋃ i, U i) = univ ∨ IsDegQ1 ↥(⋃ i, U i)ᶜ n),
        NonemptyCompacts.vietorisBasic U := by rfl

@[simp, grind =] lemma mem_ccOpenSlice_iff {X : Type*} [PseudoMetricSpace X] {n k : ℕ}
    {A : NonemptyCompacts X} :
    A ∈ ccOpenSlice X n k ↔
      ∃ (m : ℕ) (U : Fin m → Set X),
        (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Metric.diam (U i) < 1 / (k : ℝ)) ∧
        ((⋃ i, U i) = univ ∨ IsDegQ1 ↥(⋃ i, U i)ᶜ n) ∧
        A ∈ NonemptyCompacts.vietorisBasic U := by
  rw [ccOpenSlice_def]; simp only [mem_iUnion, exists_prop]

/-- Every slice `ccOpenSlice X n k` is open in `NonemptyCompacts X`. -/
theorem isOpen_ccOpenSlice {X : Type*} [PseudoMetricSpace X] (n k : ℕ) :
    IsOpen (ccOpenSlice X n k) := by
  rw [ccOpenSlice_def]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun hU ↦
    isOpen_iUnion fun _ ↦ NonemptyCompacts.isOpen_vietorisBasic fun i ↦ (hU i).1

section CompactMetricBorel
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Countable intersection representation $CC_n(X) = \bigcap_{k \ge 1} CC_n^k(X)$ on any compact
metric space $X$. -/
theorem ccHyperspace_eq_iInter_ccOpenSlice (n : ℕ) :
    ccHyperspace X n = ⋂ (k : {k : ℕ // 1 ≤ k}), ccOpenSlice X n k.1 := by
  ext A; rw [mem_iInter]
  refine ⟨fun hA ⟨k, hk⟩ ↦ ?_, fun hA ↦ ?_⟩
  · have hinv_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
    rw [mem_ccOpenSlice_iff]
    by_cases hAu : (A : Set X) = univ
    · let r : ℝ := 1 / (3 * (k : ℝ))
      have hr_pos : 0 < r := by positivity
      obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x r)
        (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr_pos⟩)
      let e : Fin t.card ≃ t := t.equivFin.symm
      let U : Fin t.card → Set X := fun i ↦ Metric.ball (e i).1 r
      have hU_univ : (⋃ i, U i) = univ := eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
        exact mem_iUnion.mpr ⟨e.symm ⟨y, hyt⟩, by simpa [U] using hxy⟩
      refine ⟨t.card, U, fun i ↦ ⟨Metric.isOpen_ball, ⟨(e i).1, Metric.mem_ball_self hr_pos⟩,
        (Metric.diam_ball hr_pos.le).trans_lt ?_⟩, Or.inl hU_univ,
        NonemptyCompacts.mem_vietorisBasic_iff.mpr
          ⟨hU_univ.symm ▸ subset_univ _, fun i ↦ by
            rw [hAu, univ_inter]; exact ⟨(e i).1, Metric.mem_ball_self hr_pos⟩⟩⟩
      have : 2 * r = (2 / 3 : ℝ) * (1 / (k : ℝ)) := by dsimp only [r]; ring
      linarith
    · let r : ℝ := 1 / (10 * (k : ℝ))
      have hr_pos : 0 < r := by positivity
      let U₀ : Set X := ⋃ a ∈ (A : Set X), Metric.ball a r
      obtain ⟨V, hVo, hAV, hVU₀, hVc_ne, hVc_n⟩ := lemacc.mp ⟨hA, hAu⟩ U₀
        (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
        (fun a ha ↦ mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self hr_pos⟩)
      obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x r)
        (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr_pos⟩)
      classical
      let S : Finset X := t.filter fun y ↦ (V ∩ Metric.ball y r).Nonempty
      choose x_ hx_ using fun y : S ↦ (Finset.mem_filter.mp y.2).2
      choose a_ ha_A hxa_ using fun y : S ↦ mem_iUnion₂.mp (hVU₀ (hx_ y).1)
      let W : S → Set X := fun y ↦ (V ∩ Metric.ball y.1 r) ∪ (V ∩ Metric.ball (a_ y) r)
      let e : Fin S.card ≃ S := S.equivFin.symm
      let U : Fin S.card → Set X := fun i ↦ W (e i)
      have hUV : (⋃ i, U i) = V := by
        refine Subset.antisymm (iUnion_subset fun _ ↦
          union_subset inter_subset_left inter_subset_left) fun v hv ↦ ?_
        obtain ⟨y, hyt, hvy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ v))
        have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hyt, ⟨v, hv, hvy⟩⟩
        refine mem_iUnion.mpr ⟨e.symm ⟨y, hyS⟩, ?_⟩
        dsimp only [U, W]; rw [Equiv.apply_symm_apply]
        exact Or.inl ⟨hv, hvy⟩
      have hW_diam : ∀ y : S, Metric.diam (W y) < 1 / (k : ℝ) := fun y ↦ by
        have hsub : W y ⊆ Metric.ball (a_ y) (3 * r) := by
          rintro z (⟨-, hzy⟩ | ⟨-, hza⟩)
          · rw [Metric.mem_ball] at hzy ⊢
            have hxy : dist (x_ y) y.1 < r := Metric.mem_ball.mp (hx_ y).2
            have hxa : dist (x_ y) (a_ y) < r := Metric.mem_ball.mp (hxa_ y)
            have htri := (dist_triangle z y.1 (a_ y)).trans
              (add_le_add le_rfl (dist_triangle y.1 (x_ y) (a_ y)))
            rw [dist_comm y.1 (x_ y)] at htri; linarith
          · exact Metric.ball_subset_ball (by linarith) hza
        refine (Metric.diam_mono hsub Metric.isBounded_ball).trans_lt
          ((Metric.diam_ball (by positivity)).trans_lt ?_)
        have : 2 * (3 * r) = (3 / 5 : ℝ) * (1 / (k : ℝ)) := by dsimp only [r]; ring
        linarith
      have : CompactSpace ↥(⋃ i, U i)ᶜ :=
        isCompact_iff_compactSpace.mp (hUV ▸ hVo.isClosed_compl.isCompact)
      refine ⟨S.card, U, fun i ↦ ⟨(hVo.inter Metric.isOpen_ball).union
          (hVo.inter Metric.isOpen_ball),
        ⟨a_ (e i), Or.inr ⟨hAV (ha_A (e i)), Metric.mem_ball_self hr_pos⟩⟩, hW_diam (e i)⟩,
        Or.inr (isDegQ1_iff_of_compactSpace.mpr ⟨(hUV ▸ hVc_ne).to_subtype, hUV ▸ hVc_n⟩),
        NonemptyCompacts.mem_vietorisBasic_iff.mpr ⟨hUV ▸ hAV, fun i ↦
          ⟨a_ (e i), ha_A (e i), Or.inr ⟨hAV (ha_A (e i)), Metric.mem_ball_self hr_pos⟩⟩⟩⟩
  · by_cases hAu : (A : Set X) = univ
    · exact mem_ccHyperspace_iff.mpr (Or.inl hAu)
    · refine (lemacc.mpr fun G hGo hAG ↦ ?_).1
      obtain ⟨p, hp⟩ := nonempty_compl.mpr hAu
      let G' : Set X := G \ {p}
      have hG'o : IsOpen G' := hGo.sdiff isClosed_singleton
      have hAG' : (A : Set X) ⊆ G' := subset_sdiff.mpr ⟨hAG, disjoint_singleton_right.mpr hp⟩
      choose rad hrad_pos hrad_sub using fun a : (A : Set X) ↦
        Metric.isOpen_iff.mp hG'o a.1 (hAG' a.2)
      obtain ⟨t, ht_cov⟩ := A.isCompact.elim_finite_subcover
        (fun a : (A : Set X) ↦ Metric.ball a.1 (rad a / 2)) (fun _ ↦ Metric.isOpen_ball)
        (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrad_pos ⟨x, hx⟩))⟩)
      obtain ⟨x₀, hx₀⟩ := A.nonempty
      obtain ⟨a₀, ha₀, -⟩ := mem_iUnion₂.mp (ht_cov hx₀)
      have ht_ne : t.Nonempty := ⟨a₀, ha₀⟩
      let δ : ℝ := t.inf' ht_ne (fun a ↦ rad a / 2)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun a _ ↦ half_pos (hrad_pos a)
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ_pos
      have hk₀' : 1 / ((k₀ + 1 : ℕ) : ℝ) < δ := by push_cast; exact hk₀
      obtain ⟨m, U, hU, hdeg, hAU⟩ := mem_ccOpenSlice_iff.mp (hA ⟨k₀ + 1, Nat.succ_pos k₀⟩)
      obtain ⟨hA_sub, hA_hit⟩ := NonemptyCompacts.mem_vietorisBasic_iff.mp hAU
      let V : Set X := ⋃ i, U i
      have hVG' : V ⊆ G' := fun z hz ↦ by
        obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
        obtain ⟨x, hxA, hxi⟩ := hA_hit i
        obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.mp (ht_cov hxA)
        have hzx : dist z x < δ :=
          (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ (U i)))
            hzi hxi).trans_lt ((hU i).2.2.trans hk₀')
        have hδ_le : δ ≤ rad a / 2 := Finset.inf'_le (fun b ↦ rad b / 2) hat
        have hza : dist z a.1 < rad a := by
          have := dist_triangle z x a.1
          have := Metric.mem_ball.mp hxa
          linarith
        exact hrad_sub a (Metric.mem_ball.mp hza)
      have hpV : p ∈ Vᶜ := fun hpV' ↦ (hVG' hpV').2 rfl
      have hQ1 : IsDegQ1 ↥Vᶜ n := hdeg.resolve_left fun hVu ↦
        hpV (show p ∈ V by dsimp only [V]; rw [hVu]; exact mem_univ p)
      exact ⟨V, isOpen_iUnion fun i ↦ (hU i).1, hA_sub, hVG'.trans sdiff_subset, ⟨p, hpV⟩,
        (isDegQ7_iff.mp hQ1.isDegQ2.isDegQ3.isDegQ4.isDegQ5.isDegQ6.isDegQ7).2⟩

/-- In any compact metric space $X$, $CC_n(X)$ is a $G_\delta$ set in $2^X$. -/
theorem isGDelta_ccHyperspace (n : ℕ) : IsGδ (ccHyperspace X n) := by
  rw [ccHyperspace_eq_iInter_ccOpenSlice]
  exact IsGδ.iInter_of_isOpen fun k ↦ isOpen_ccOpenSlice n k.1

/-- In any compact metric space $X$, $NBO_n(X)$ is a $G_\delta$ set in $2^X$. -/
theorem isGDelta_nboHyperspace (n : ℕ) : IsGδ (nboHyperspace X n) :=
  isGDelta_nboHyperspace_of_secondCountable n

/-- In any compact metric space $X$, $S_n(X)$ is a $G_\delta$ set in $2^X$. -/
theorem isGDelta_shoreHyperspace (n : ℕ) : IsGδ (shoreHyperspace X n) :=
  isGDelta_shoreHyperspace_of_secondCountable n

/-- In any compact metric space $X$, $NSC_n(X)$ is a $G_\delta$ set in $2^X$. -/
theorem isGDelta_nscHyperspace (n : ℕ) : IsGδ (nscHyperspace X n) :=
  isGDelta_nscHyperspace_of_secondCountable n

/-- Combined $G_\delta$ membership for $CC_n(X)$, $NBO_n(X)$, $S_n(X)$, and $NSC_n(X)$. -/
theorem isGDelta_hyperspaces (n : ℕ) :
    IsGδ (ccHyperspace X n) ∧ IsGδ (nboHyperspace X n) ∧
    IsGδ (shoreHyperspace X n) ∧ IsGδ (nscHyperspace X n) :=
  ⟨isGDelta_ccHyperspace n, isGDelta_nboHyperspace n,
    isGDelta_shoreHyperspace n, isGDelta_nscHyperspace n⟩

/-- In any compact metric space $X$, $CC_n(X) \cap M(X)$ is a $G_\delta$ set. -/
theorem isGDelta_ccHyperspace_inter_meagerCompacts (n : ℕ) :
    IsGδ (ccHyperspace X n ∩ meagerCompacts X) :=
  (isGDelta_ccHyperspace n).inter isGDelta_meagerCompacts

/-- In any compact metric space $X$, $NBO_n(X) \cap M(X)$ is a $G_\delta$ set. -/
theorem isGDelta_nboHyperspace_inter_meagerCompacts (n : ℕ) :
    IsGδ (nboHyperspace X n ∩ meagerCompacts X) :=
  (isGDelta_nboHyperspace n).inter isGDelta_meagerCompacts

/-- In any compact metric space $X$, $S_n(X) \cap M(X)$ is a $G_\delta$ set. -/
theorem isGDelta_shoreHyperspace_inter_meagerCompacts (n : ℕ) :
    IsGδ (shoreHyperspace X n ∩ meagerCompacts X) :=
  (isGDelta_shoreHyperspace n).inter isGDelta_meagerCompacts

/-- In any compact metric space $X$, $NSC_n(X) \cap M(X)$ is a $G_\delta$ set. -/
theorem isGDelta_nscHyperspace_inter_meagerCompacts (n : ℕ) :
    IsGδ (nscHyperspace X n ∩ meagerCompacts X) :=
  (isGDelta_nscHyperspace n).inter isGDelta_meagerCompacts

/-- Combined $G_\delta$ membership for $H_n(X) \cap M(X)$ across $CC_n, NBO_n, S_n, NSC_n$. -/
theorem isGDelta_inter_meagerCompacts (n : ℕ) :
    IsGδ (ccHyperspace X n ∩ meagerCompacts X) ∧ IsGδ (nboHyperspace X n ∩ meagerCompacts X) ∧
    IsGδ (shoreHyperspace X n ∩ meagerCompacts X) ∧ IsGδ (nscHyperspace X n ∩ meagerCompacts X) :=
  ⟨isGDelta_ccHyperspace_inter_meagerCompacts n, isGDelta_nboHyperspace_inter_meagerCompacts n,
    isGDelta_shoreHyperspace_inter_meagerCompacts n,
    isGDelta_nscHyperspace_inter_meagerCompacts n⟩

/-- The classical meager shore hyperspace `meagerShore X` is $G_\delta$ in any compact metric
space $X$. -/
theorem isGDelta_meagerShore : IsGδ (meagerShore X) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have : IsEmpty (NonemptyCompacts X) := ⟨fun A ↦ A.nonempty.elim (isEmptyElim ·)⟩
    rw [eq_empty_of_isEmpty (meagerShore X)]; exact IsGδ.empty
  · rw [meagerShore_eq]; exact isGDelta_shoreHyperspace_inter_meagerCompacts 1
end CompactMetricBorel
end MetricCCHyperspaceAndCorollaries

end Papers.arxiv_2403_15595
