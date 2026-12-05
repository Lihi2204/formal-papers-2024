module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AliReza Olfati and Eliza Wajch,
   "Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the
   absence of the axiom of choice", arXiv:2408.01461 (v1), https://arxiv.org/abs/2408.01461.
   Original paper copyright (c) 2024 AliReza Olfati and Eliza Wajch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.MeasureTheory.Measure.SetUltrafilter
public import PaperLib.Topology.Compactification.Realcompact
public import PaperLib.Topology.Dimension.ZeroDimensional

import Mathlib.Topology.Algebra.Indicator

/-!
# Set-Family $\delta$-Closures, Functional Accessibility, and $\mathbf{E}$-Compactness

This module formalizes the set-theoretic and topological definitions from Section 1 and Section 2.1
of Olfati and Wajch (`arXiv:2408.01461v1`):

1. **Set-family $\delta$-closures and c.i.p.**: `deltaFamily` ($\mathcal{A}_\delta$), binary and
   finite union/intersection closures, and countable-subfamily characterizations of
   `Set.HasCountableIntersectionProperty`.
2. **Clopen sets, $c_\delta$-sets, functional accessibility, and weak c.i.p.**: `clopenSets`,
   `cDeltaSets`, `IsFunctionallyAccessible`, and `HasWeakCountableIntersectionProperty`.
3. **$\mathbf{E}$-completely regular, $\mathbf{E}$-compact, $\mathbb{N}$-compact, and strongly
   zero-dimensional spaces**: `IsECompletelyRegular`, `IsECompact`, `IsNCompactSpace`, and
   `IsStronglyZeroDimensionalSpace`, with bridges to `IsRealcompactSpace`, `T35Space`,
   `CompletelyRegularSpace`, `ZeroDimensionalSpace`, `UltranormalSpace`, and `LindelofSpace`.

## Main declarations

- `deltaFamily`, `mem_deltaFamily_iff_exists_nat_iInter`, `inter_mem_deltaFamily`,
  `union_mem_deltaFamily`, `hasCountableIntersectionProperty_iff_forall_countable_nonempty`
- `clopenSets`, `cDeltaSets`, `IsFunctionallyAccessible`,
  `HasWeakCountableIntersectionProperty`
- `IsECompletelyRegular`, `IsECompact`, `IsNCompactSpace`, `IsStronglyZeroDimensionalSpace`,
  `isECompact_real_iff_isRealcompactSpace`, `IsNCompactSpace.isRealcompactSpace`,
  `isECompletelyRegular_real_iff_t35Space`,
  `isECompletelyRegular_nat_iff_zeroDimensional_and_t1`

## Source correspondence

- `main.tex` (Section 1 preliminaries, lines 99--113):
  `deltaFamily`, `mem_deltaFamily_iff_exists_nat_iInter`, `subset_deltaFamily`,
  `deltaFamily_mono`, `inter_mem_deltaFamily`, `union_mem_deltaFamily`,
  `hasCountableIntersectionProperty_iff_forall_countable_nonempty`, `clopenSets`, `cDeltaSets`.
- `\label{s1:d1}` / `\label{s3;d6}`: `IsFunctionallyAccessible`,
  `isFunctionallyAccessible_iff_exists_unitInterval`, `HasWeakCountableIntersectionProperty`,
  `hasWeakCountableIntersectionProperty_iff_forall_seq`,
  `hasWeakCountableIntersectionProperty_iff_forall_seq_unitInterval`.
- `\label{s1:d2}` & `\label{s2:d1}`: `IsECompletelyRegular`, `IsECompact`, `IsNCompactSpace`,
  `isECompact_real_iff_isRealcompactSpace`, `IsNCompactSpace.isRealcompactSpace`,
  `completelyRegularSpace_iff_isTopologicalBasis_cozeroSets`,
  `t35Space_iff_completelyRegularSpace_and_t1Space`,
  `zeroDimensionalSpace_iff_isTopologicalBasis_clopenSets`,
  `isECompletelyRegular_real_iff_t35Space`,
  `isECompletelyRegular_nat_iff_zeroDimensional_and_t1`,
  `IsStronglyZeroDimensionalSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01461

open Filter Function Set Topology TopologicalSpace unitInterval
open scoped OnePoint Papers.arxiv_2408_01461

universe u v w

/-! ### 1. Set-family $\delta$-closure and the countable intersection property -/

section DeltaFamily

variable {X : Type*}

/-- The *$\delta$-closure* $\mathcal{A}_\delta := \{\bigcap \mathcal{U} \mid \mathcal{U} \subseteq
\mathcal{A},\ \mathcal{U}\text{ countable and nonempty}\}$ of a family $\mathcal{A}$ of subsets of
$X$. -/
def deltaFamily (𝒜 : Set (Set X)) : Set (Set X) :=
  {B | ∃ 𝒰 : Set (Set X), 𝒰 ⊆ 𝒜 ∧ 𝒰.Countable ∧ 𝒰.Nonempty ∧ B = ⋂₀ 𝒰}
theorem deltaFamily_def (𝒜 : Set (Set X)) :
    deltaFamily 𝒜 = {B | ∃ 𝒰 : Set (Set X), 𝒰 ⊆ 𝒜 ∧ 𝒰.Countable ∧ 𝒰.Nonempty ∧ B = ⋂₀ 𝒰} := rfl
@[simp, grind =] theorem mem_deltaFamily_iff {𝒜 : Set (Set X)} {B : Set X} :
    B ∈ deltaFamily 𝒜 ↔ ∃ 𝒰 : Set (Set X), 𝒰 ⊆ 𝒜 ∧ 𝒰.Countable ∧ 𝒰.Nonempty ∧ B = ⋂₀ 𝒰 :=
  Iff.rfl

/-- A set $B$ belongs to `deltaFamily 𝒜` if and only if $B = \bigcap_{n \in \mathbb{N}} U_n$
for some sequence $U : \mathbb{N} \to \mathcal{P}(X)$ of members of $\mathcal{A}$. -/
theorem mem_deltaFamily_iff_exists_nat_iInter {𝒜 : Set (Set X)} {B : Set X} :
    B ∈ deltaFamily 𝒜 ↔ ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒜) ∧ B = ⋂ n, U n := by
  refine ⟨fun ⟨𝒰, h𝒰, hcnt, hne, hB⟩ ↦ ?_, fun ⟨U, hU, hB⟩ ↦
    ⟨range U, range_subset_iff.mpr hU, countable_range U, range_nonempty U,
      hB.trans (sInter_range U).symm⟩⟩
  obtain ⟨f, hf⟩ := hcnt.exists_eq_range hne
  exact ⟨f, fun n ↦ h𝒰 (hf ▸ mem_range_self n), by rw [hB, hf, sInter_range]⟩

/-- Every countable `ℕ`-indexed intersection of members of `𝒜` belongs to `deltaFamily 𝒜`. -/
theorem iInter_mem_deltaFamily {𝒜 : Set (Set X)} {U : ℕ → Set X} (hU : ∀ n, U n ∈ 𝒜) :
    (⋂ n, U n) ∈ deltaFamily 𝒜 := mem_deltaFamily_iff_exists_nat_iInter.mpr ⟨U, hU, rfl⟩

/-- Every family `𝒜` is contained in its $\delta$-closure `deltaFamily 𝒜`. -/
theorem subset_deltaFamily (𝒜 : Set (Set X)) : 𝒜 ⊆ deltaFamily 𝒜 := fun A hA ↦
  ⟨{A}, singleton_subset_iff.mpr hA, countable_singleton A, singleton_nonempty A,
    (sInter_singleton A).symm⟩

/-- Monotonicity of `deltaFamily` with respect to inclusion of set families. -/
@[mono, gcongr] theorem deltaFamily_mono {𝒜 ℬ : Set (Set X)} (h : 𝒜 ⊆ ℬ) :
    deltaFamily 𝒜 ⊆ deltaFamily ℬ := fun _ ⟨𝒰, h𝒰, hcnt, hne, hB⟩ ↦ ⟨𝒰, h𝒰.trans h, hcnt, hne, hB⟩

/-- For any family `𝒜`, `deltaFamily 𝒜` is closed under binary intersections. -/
theorem inter_mem_deltaFamily {𝒜 : Set (Set X)} {A B : Set X}
    (hA : A ∈ deltaFamily 𝒜) (hB : B ∈ deltaFamily 𝒜) : A ∩ B ∈ deltaFamily 𝒜 := by
  rcases hA with ⟨𝒰₁, h₁, hcnt₁, hne₁, rfl⟩; rcases hB with ⟨𝒰₂, h₂, hcnt₂, hne₂, rfl⟩
  exact ⟨𝒰₁ ∪ 𝒰₂, union_subset h₁ h₂, hcnt₁.union hcnt₂, hne₁.mono subset_union_left,
    (sInter_union 𝒰₁ 𝒰₂).symm⟩

/-- If `𝒜` is closed under binary unions, then `deltaFamily 𝒜` is closed under binary unions. -/
theorem union_mem_deltaFamily {𝒜 : Set (Set X)} (h𝒜 : ∀ C ∈ 𝒜, ∀ D ∈ 𝒜, C ∪ D ∈ 𝒜)
    {A B : Set X} (hA : A ∈ deltaFamily 𝒜) (hB : B ∈ deltaFamily 𝒜) : A ∪ B ∈ deltaFamily 𝒜 := by
  rcases hA with ⟨𝒰₁, h₁, hcnt₁, hne₁, rfl⟩; rcases hB with ⟨𝒰₂, h₂, hcnt₂, hne₂, rfl⟩
  refine ⟨image2 (· ∪ ·) 𝒰₁ 𝒰₂, ?_, hcnt₁.image2 hcnt₂ _, hne₁.image2 hne₂, ?_⟩
  · rintro _ ⟨C, hC, D, hD, rfl⟩; exact h𝒜 C (h₁ hC) D (h₂ hD)
  · ext x; simp only [mem_union, mem_sInter, mem_image2, forall_exists_index, and_imp]
    refine ⟨fun h _ C hC D hD hCD ↦ hCD ▸ h.imp (· C hC) (· D hD), fun hx ↦ ?_⟩
    by_cases hx₁ : ∀ C ∈ 𝒰₁, x ∈ C
    · exact Or.inl hx₁
    · push Not at hx₁; obtain ⟨C, hC, hxC⟩ := hx₁
      exact Or.inr fun D hD ↦ (hx (C ∪ D) C hC D hD rfl).resolve_left hxC

/-- A binary-union-closed family `𝒜` is closed under nonempty `Finset`-indexed unions. -/
theorem biUnion_mem_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜)
    {f : ι → Set X} (hf : ∀ i ∈ s, f i ∈ 𝒜) : (⋃ i ∈ s, f i) ∈ 𝒜 := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat _ ih =>
    rw [show (⋃ i ∈ Finset.cons a t hat, f i) = f a ∪ ⋃ i ∈ t, f i by ext; simp]
    exact h𝒜 (f a) (hf a (Finset.mem_cons_self a t)) _
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- A binary-intersection-closed family `𝒜` is closed under nonempty `Finset`-indexed
intersections. -/
theorem biInter_mem_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {𝒜 : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B ∈ 𝒜)
    {f : ι → Set X} (hf : ∀ i ∈ s, f i ∈ 𝒜) : (⋂ i ∈ s, f i) ∈ 𝒜 := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat _ ih =>
    rw [show (⋂ i ∈ Finset.cons a t hat, f i) = f a ∩ ⋂ i ∈ t, f i by ext; simp]
    exact h𝒜 (f a) (hf a (Finset.mem_cons_self a t)) _
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- A binary-union-closed family `𝒜` is closed under unions of nonempty finite subfamilies. -/
theorem sUnion_mem_of_finite {𝒜 ℱ : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜)
    (hfin : ℱ.Finite) (hne : ℱ.Nonempty) (hsub : ℱ ⊆ 𝒜) : ⋃₀ ℱ ∈ 𝒜 := by
  simpa [hfin.mem_toFinset, sUnion_eq_biUnion] using
    biUnion_mem_of_nonempty (hfin.toFinset_nonempty.mpr hne) h𝒜 (f := id)
      (fun A hA ↦ hsub (hfin.mem_toFinset.mp hA))

/-- A binary-intersection-closed family `𝒜` is closed under intersections of nonempty finite
subfamilies. -/
theorem sInter_mem_of_finite {𝒜 ℱ : Set (Set X)} (h𝒜 : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B ∈ 𝒜)
    (hfin : ℱ.Finite) (hne : ℱ.Nonempty) (hsub : ℱ ⊆ 𝒜) : ⋂₀ ℱ ∈ 𝒜 := by
  simpa [hfin.mem_toFinset, sInter_eq_biInter] using
    biInter_mem_of_nonempty (hfin.toFinset_nonempty.mpr hne) h𝒜 (f := id)
      (fun A hA ↦ hsub (hfin.mem_toFinset.mp hA))

/-- A family `ℱ` of subsets of `X` has the countable intersection property if and only if every
nonempty countable subfamily `𝒰 ⊆ ℱ` has nonempty intersection. -/
theorem hasCountableIntersectionProperty_iff_forall_countable_nonempty {ℱ : Set (Set X)} :
    HasCountableIntersectionProperty ℱ ↔
      ∀ 𝒰 : Set (Set X), 𝒰 ⊆ ℱ → 𝒰.Countable → 𝒰.Nonempty → (⋂₀ 𝒰).Nonempty := by
  rw [hasCountableIntersectionProperty_iff]
  refine ⟨fun hcip 𝒰 h𝒰 hcnt hne ↦ ?_, fun h F hF ↦ ?_⟩
  · obtain ⟨U, hU, heq⟩ := mem_deltaFamily_iff_exists_nat_iInter.mp ⟨𝒰, h𝒰, hcnt, hne, rfl⟩
    exact heq ▸ hcip U hU
  · rw [← sInter_range]
    exact h (range F) (range_subset_iff.mpr hF) (countable_range F) (range_nonempty F)

/-- A family `ℱ` has the countable intersection property if and only if every member of
`deltaFamily ℱ` is nonempty. -/
theorem hasCountableIntersectionProperty_iff_forall_mem_deltaFamily_nonempty {ℱ : Set (Set X)} :
    HasCountableIntersectionProperty ℱ ↔ ∀ B ∈ deltaFamily ℱ, B.Nonempty := by
  rw [hasCountableIntersectionProperty_iff_forall_countable_nonempty]
  exact ⟨fun h _ ⟨𝒰, h𝒰, hcnt, hne, hB⟩ ↦ hB ▸ h 𝒰 h𝒰 hcnt hne,
    fun h 𝒰 h𝒰 hcnt hne ↦ h (⋂₀ 𝒰) ⟨𝒰, h𝒰, hcnt, hne, rfl⟩⟩

end DeltaFamily

/-! ### 2. Clopen sets, $c_\delta$-sets, functional accessibility, and weak c.i.p. -/

section ClopenAndCDeltaSets

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- The family $\mathcal{CO}(\mathbf{X}) := \{A \subseteq X \mid \mathrm{IsClopen}\,A\}$ of all
clopen subsets of a topological space $X$. -/
def clopenSets : Set (Set X) := {A : Set X | IsClopen A}
variable (X) in
theorem clopenSets_def : clopenSets X = {A : Set X | IsClopen A} := rfl
@[simp, grind =] theorem mem_clopenSets_iff {A : Set X} : A ∈ clopenSets X ↔ IsClopen A := Iff.rfl

/-- The empty set belongs to `clopenSets`. -/
theorem empty_mem_clopenSets : (∅ : Set X) ∈ clopenSets X := isClopen_empty
/-- The whole space belongs to `clopenSets`. -/
theorem univ_mem_clopenSets : (univ : Set X) ∈ clopenSets X := isClopen_univ
/-- Complements preserve membership in `clopenSets`. -/
theorem compl_mem_clopenSets {A : Set X} (hA : A ∈ clopenSets X) : Aᶜ ∈ clopenSets X := hA.compl
/-- A complement `Aᶜ` belongs to `clopenSets X` iff `A` does. -/
theorem compl_mem_clopenSets_iff {A : Set X} : Aᶜ ∈ clopenSets X ↔ A ∈ clopenSets X :=
  isClopen_compl_iff

/-- Binary unions preserve membership in `clopenSets`. -/
theorem union_mem_clopenSets {A B : Set X} (hA : A ∈ clopenSets X) (hB : B ∈ clopenSets X) :
    A ∪ B ∈ clopenSets X := hA.union hB
/-- Binary intersections preserve membership in `clopenSets`. -/
theorem inter_mem_clopenSets {A B : Set X} (hA : A ∈ clopenSets X) (hB : B ∈ clopenSets X) :
    A ∩ B ∈ clopenSets X := hA.inter hB
/-- Set differences preserve membership in `clopenSets`. -/
theorem sdiff_mem_clopenSets {A B : Set X} (hA : A ∈ clopenSets X) (hB : B ∈ clopenSets X) :
    A \ B ∈ clopenSets X := hA.diff hB
/-- Preimages of clopen sets along continuous maps are clopen. -/
theorem preimage_mem_clopenSets_of_continuous {f : X → Y} (hf : Continuous f) {B : Set Y}
    (hB : B ∈ clopenSets Y) : f ⁻¹' B ∈ clopenSets X := hB.preimage hf
/-- Every clopen subset of `X` is a zero set (`clopenSets X ⊆ zeroSets X`). -/
theorem clopenSets_subset_zeroSets : clopenSets X ⊆ zeroSets X := fun _ ↦ mem_zeroSets_of_isClopen
/-- Every clopen subset of `X` is a cozero set (`clopenSets X ⊆ cozeroSets X`). -/
theorem clopenSets_subset_cozeroSets : clopenSets X ⊆ cozeroSets X :=
  fun _ ↦ mem_cozeroSets_of_isClopen

variable (X) in
/-- The family $\mathcal{CO}_\delta(\mathbf{X}) := \mathcal{CO}(\mathbf{X})_\delta$ of all
*$c_\delta$-sets* (nonempty countable intersections of clopen sets) in a topological space $X$. -/
def cDeltaSets : Set (Set X) := deltaFamily (clopenSets X)
variable (X) in
theorem cDeltaSets_def : cDeltaSets X = deltaFamily (clopenSets X) := rfl
@[simp, grind =] theorem mem_cDeltaSets_iff {B : Set X} :
    B ∈ cDeltaSets X ↔
      ∃ 𝒰 : Set (Set X), 𝒰 ⊆ clopenSets X ∧ 𝒰.Countable ∧ 𝒰.Nonempty ∧ B = ⋂₀ 𝒰 := Iff.rfl

/-- Sequence characterization of $c_\delta$-sets via `ℕ`-indexed clopen intersections. -/
theorem mem_cDeltaSets_iff_exists_nat_isClopen {B : Set X} :
    B ∈ cDeltaSets X ↔ ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ B = ⋂ n, U n := by
  rw [cDeltaSets_def, mem_deltaFamily_iff_exists_nat_iInter]; rfl

/-- Every clopen set is a $c_\delta$-set (`clopenSets X ⊆ cDeltaSets X`). -/
theorem clopenSets_subset_cDeltaSets : clopenSets X ⊆ cDeltaSets X :=
  subset_deltaFamily (clopenSets X)
/-- The empty set belongs to `cDeltaSets`. -/
theorem empty_mem_cDeltaSets : (∅ : Set X) ∈ cDeltaSets X :=
  clopenSets_subset_cDeltaSets empty_mem_clopenSets
/-- The whole space belongs to `cDeltaSets`. -/
theorem univ_mem_cDeltaSets : (univ : Set X) ∈ cDeltaSets X :=
  clopenSets_subset_cDeltaSets univ_mem_clopenSets
/-- Binary intersections of $c_\delta$-sets are $c_\delta$-sets. -/
theorem inter_mem_cDeltaSets {A B : Set X} (hA : A ∈ cDeltaSets X) (hB : B ∈ cDeltaSets X) :
    A ∩ B ∈ cDeltaSets X := inter_mem_deltaFamily hA hB
/-- Binary unions of $c_\delta$-sets are $c_\delta$-sets. -/
theorem union_mem_cDeltaSets {A B : Set X} (hA : A ∈ cDeltaSets X) (hB : B ∈ cDeltaSets X) :
    A ∪ B ∈ cDeltaSets X :=
  union_mem_deltaFamily (fun _ hC _ hD ↦ union_mem_clopenSets hC hD) hA hB
/-- Preimages of $c_\delta$-sets along continuous maps are $c_\delta$-sets. -/
theorem preimage_mem_cDeltaSets_of_continuous {f : X → Y} (hf : Continuous f) {B : Set Y}
    (hB : B ∈ cDeltaSets Y) : f ⁻¹' B ∈ cDeltaSets X := by
  obtain ⟨U, hU, rfl⟩ := mem_cDeltaSets_iff_exists_nat_isClopen.mp hB
  exact mem_cDeltaSets_iff_exists_nat_isClopen.mpr
    ⟨fun n ↦ f ⁻¹' U n, fun n ↦ (hU n).preimage hf, preimage_iInter⟩
/-- Every $c_\delta$-set is closed. -/
theorem isClosed_of_mem_cDeltaSets {B : Set X} (hB : B ∈ cDeltaSets X) : IsClosed B := by
  obtain ⟨U, hU, rfl⟩ := mem_cDeltaSets_iff_exists_nat_isClopen.mp hB
  exact isClosed_iInter fun n ↦ (hU n).isClosed
/-- Every $c_\delta$-set is a zero set (`cDeltaSets X ⊆ zeroSets X`). -/
theorem cDeltaSets_subset_zeroSets : cDeltaSets X ⊆ zeroSets X := fun _ hB ↦ by
  obtain ⟨U, hU, rfl⟩ := mem_cDeltaSets_iff_exists_nat_isClopen.mp hB
  exact iInter_mem_zeroSets fun n ↦ mem_zeroSets_of_isClopen (hU n)

end ClopenAndCDeltaSets

section FunctionallyAccessibleAndWeakCIP

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{F}$ of subsets of a topological space $X$ is *functionally accessible* if
$\mathcal{F} \subseteq \mathcal{Z}(X)$ and there exists $f : \mathcal{F} \to C(X, \mathbb{R})$ with
$Z(f_Z) = Z$ for every $Z \in \mathcal{F}$. -/
def IsFunctionallyAccessible (ℱ : Set (Set X)) : Prop :=
  ℱ ⊆ zeroSets X ∧ ∃ f : ℱ → C(X, ℝ), ∀ Z : ℱ, (f Z).zeroSet = Z.1
theorem isFunctionallyAccessible_def (ℱ : Set (Set X)) :
    IsFunctionallyAccessible ℱ =
      (ℱ ⊆ zeroSets X ∧ ∃ f : ℱ → C(X, ℝ), ∀ Z : ℱ, (f Z).zeroSet = Z.1) := rfl
@[simp, grind =] theorem isFunctionallyAccessible_iff {ℱ : Set (Set X)} :
    IsFunctionallyAccessible ℱ ↔
      ℱ ⊆ zeroSets X ∧ ∃ f : ℱ → C(X, ℝ), ∀ Z : ℱ, (f Z).zeroSet = Z.1 := Iff.rfl

/-- Functional accessibility is equivalent to the existence of `f : ℱ → C(X, ℝ)` with
`(f Z).zeroSet = Z.1`. -/
theorem isFunctionallyAccessible_iff_exists {ℱ : Set (Set X)} :
    IsFunctionallyAccessible ℱ ↔ ∃ f : ℱ → C(X, ℝ), ∀ Z : ℱ, (f Z).zeroSet = Z.1 :=
  ⟨fun h ↦ h.2, fun ⟨f, hf⟩ ↦ ⟨fun Z hZ ↦ mem_zeroSets_iff.mpr ⟨f ⟨Z, hZ⟩, hf ⟨Z, hZ⟩⟩, f, hf⟩⟩

private lemma min_one_abs_eq_zero {r : ℝ} : min 1 |r| = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨hr, _⟩
  · exact False.elim (one_ne_zero h1)
  · exact abs_eq_zero.mp hr

/-- A family $\mathcal{F}$ is functionally accessible if and only if there is an assignment
$f : \mathcal{F} \to C(X, [0, 1])$ with $Z = f_Z^{-1}(\{0\})$ for every $Z \in \mathcal{F}$. -/
theorem isFunctionallyAccessible_iff_exists_unitInterval {ℱ : Set (Set X)} :
    IsFunctionallyAccessible ℱ ↔ ∃ f : ℱ → C(X, unitInterval), ∀ Z : ℱ, Z.1 = f Z ⁻¹' {0} := by
  rw [isFunctionallyAccessible_iff_exists]; refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · refine ⟨fun Z ↦ ⟨fun x ↦ ⟨min 1 |f Z x|, le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩,
      Continuous.subtype_mk (continuous_const.min (f Z).continuous.abs) _⟩, fun Z ↦ ?_⟩
    rw [← hf Z, ContinuousMap.zeroSet_def]; ext x
    exact ⟨fun hx ↦ Subtype.ext (min_one_abs_eq_zero.mpr hx),
      fun hx ↦ min_one_abs_eq_zero.mp (congrArg Subtype.val hx)⟩
  · refine ⟨fun Z ↦ ⟨fun x ↦ (f Z x : ℝ), continuous_subtype_val.comp (f Z).continuous⟩, fun Z ↦ ?_⟩
    rw [hf Z, ContinuousMap.zeroSet_def]; ext x
    exact ⟨fun hx ↦ Subtype.ext hx, fun hx ↦ congrArg Subtype.val hx⟩

/-- Every subfamily of a functionally accessible family is functionally accessible. -/
theorem IsFunctionallyAccessible.mono {ℱ 𝒢 : Set (Set X)} (h𝒢ℱ : 𝒢 ⊆ ℱ)
    (hℱ : IsFunctionallyAccessible ℱ) : IsFunctionallyAccessible 𝒢 :=
  let ⟨hsub, f, hf⟩ := hℱ; ⟨h𝒢ℱ.trans hsub, fun Z ↦ f ⟨Z.1, h𝒢ℱ Z.2⟩, fun Z ↦ hf ⟨Z.1, h𝒢ℱ Z.2⟩⟩

/-- The range of zero sets of any `ℕ`-indexed sequence in `C(X, ℝ)` is functionally accessible. -/
theorem isFunctionallyAccessible_range_nat (f : ℕ → C(X, ℝ)) :
    IsFunctionallyAccessible (range fun n ↦ (f n).zeroSet) := by
  classical
  exact isFunctionallyAccessible_iff_exists.mpr
    ⟨fun Z ↦ f (Nat.find (mem_range.mp Z.2)), fun Z ↦ Nat.find_spec (mem_range.mp Z.2)⟩

/-- Every family of clopen sets in `X` is functionally accessible via indicator functions. -/
theorem isFunctionallyAccessible_of_subset_clopenSets {ℱ : Set (Set X)}
    (hℱ : ℱ ⊆ clopenSets X) : IsFunctionallyAccessible ℱ := by
  refine isFunctionallyAccessible_iff_exists.mpr
    ⟨fun Z ↦ ⟨Z.1ᶜ.indicator (1 : X → ℝ), (hℱ Z.2).compl.continuous_indicator continuous_one⟩,
      fun Z ↦ ?_⟩
  rw [ContinuousMap.zeroSet_def]; ext x; by_cases hx : x ∈ Z.1 <;> simp [hx]

/-- On a pseudo-metric space `Y`, every family of zero sets is functionally accessible via
`Metric.infDist`. -/
theorem isFunctionallyAccessible_of_pseudoMetricSpace {Y : Type*} [PseudoMetricSpace Y]
    {ℱ : Set (Set Y)} (hℱ : ℱ ⊆ zeroSets Y) : IsFunctionallyAccessible ℱ := by
  classical
  refine ⟨hℱ, fun Z ↦ if Z.1 = ∅ then ContinuousMap.const Y 1
    else ⟨fun y ↦ Metric.infDist y Z.1, Metric.continuous_infDist_pt Z.1⟩, fun Z ↦ ?_⟩
  by_cases hZ : Z.1 = ∅
  · rw [ContinuousMap.zeroSet_def]; ext y; simp [hZ]
  · have hne : Z.1.Nonempty := nonempty_iff_ne_empty.mpr hZ
    have hcl : IsClosed Z.1 := isClosed_of_mem_zeroSets (hℱ Z.2)
    ext y; simp only [hZ, ↓reduceIte, ContinuousMap.mem_zeroSet_iff, ContinuousMap.coe_mk]
    exact (hcl.mem_iff_infDist_zero hne).symm

/-- A family $\mathcal{F}$ of subsets of $X$ has the *weak countable intersection property* if every
nonempty countable functionally accessible subfamily $\mathcal{F}^\ast \subseteq \mathcal{F}$ has
nonempty intersection. -/
def HasWeakCountableIntersectionProperty (ℱ : Set (Set X)) : Prop :=
  ∀ ℱs : Set (Set X), ℱs ⊆ ℱ → ℱs.Nonempty → ℱs.Countable →
    IsFunctionallyAccessible ℱs → (⋂₀ ℱs).Nonempty
theorem hasWeakCountableIntersectionProperty_def (ℱ : Set (Set X)) :
    HasWeakCountableIntersectionProperty ℱ =
      (∀ ℱs : Set (Set X), ℱs ⊆ ℱ → ℱs.Nonempty → ℱs.Countable →
        IsFunctionallyAccessible ℱs → (⋂₀ ℱs).Nonempty) := rfl
@[simp, grind =] theorem hasWeakCountableIntersectionProperty_iff {ℱ : Set (Set X)} :
    HasWeakCountableIntersectionProperty ℱ ↔
      ∀ ℱs : Set (Set X), ℱs ⊆ ℱ → ℱs.Nonempty → ℱs.Countable →
        IsFunctionallyAccessible ℱs → (⋂₀ ℱs).Nonempty := Iff.rfl

/-- Sequence characterization of `HasWeakCountableIntersectionProperty` via `C(X, ℝ)`. -/
theorem hasWeakCountableIntersectionProperty_iff_forall_seq {ℱ : Set (Set X)} :
    HasWeakCountableIntersectionProperty ℱ ↔
      ∀ f : ℕ → C(X, ℝ), (∀ n, (f n).zeroSet ∈ ℱ) → (⋂ n, (f n).zeroSet).Nonempty := by
  refine ⟨fun hwcip f hf ↦ ?_, fun h ℱs hsub hne hcnt hacc ↦ ?_⟩
  · rw [← sInter_range]
    exact hwcip (range fun n ↦ (f n).zeroSet) (range_subset_iff.mpr hf) (range_nonempty _)
      (countable_range _) (isFunctionallyAccessible_range_nat f)
  · obtain ⟨e, he⟩ := hcnt.exists_surjective hne; obtain ⟨g, hg⟩ := hacc.2
    obtain ⟨x, hx⟩ := h (fun n ↦ g (e n)) fun n ↦ hg (e n) ▸ hsub (e n).2
    refine ⟨x, mem_sInter.mpr fun Z hZ ↦ ?_⟩
    obtain ⟨n, hn⟩ := he ⟨Z, hZ⟩; have hxn := mem_iInter.mp hx n; rwa [hg (e n), hn] at hxn

/-- Sequence characterization of `HasWeakCountableIntersectionProperty` via `C(X, unitInterval)`. -/
theorem hasWeakCountableIntersectionProperty_iff_forall_seq_unitInterval {ℱ : Set (Set X)} :
    HasWeakCountableIntersectionProperty ℱ ↔
      ∀ f : ℕ → C(X, unitInterval), (∀ n, f n ⁻¹' {0} ∈ ℱ) → (⋂ n, f n ⁻¹' {0}).Nonempty := by
  rw [hasWeakCountableIntersectionProperty_iff_forall_seq]
  refine ⟨fun h f hf ↦ ?_, fun h g hg ↦ ?_⟩
  · let g : ℕ → C(X, ℝ) := fun n ↦ ⟨fun x ↦ (f n x : ℝ), continuous_subtype_val.comp (f n).2⟩
    have hgz : ∀ n, (g n).zeroSet = f n ⁻¹' {0} := fun n ↦ by
      rw [ContinuousMap.zeroSet_def]; ext x
      exact ⟨fun hx ↦ Subtype.ext hx, fun hx ↦ congrArg Subtype.val hx⟩
    have hne := h g fun n ↦ (hgz n).symm ▸ hf n; rwa [iInter_congr hgz] at hne
  · let f : ℕ → C(X, unitInterval) := fun n ↦
      ⟨fun x ↦ ⟨min 1 |g n x|, le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩,
        Continuous.subtype_mk (continuous_const.min (g n).continuous.abs) _⟩
    have hfz : ∀ n, f n ⁻¹' {0} = (g n).zeroSet := fun n ↦ by
      rw [ContinuousMap.zeroSet_def]; ext x
      exact ⟨fun hx ↦ min_one_abs_eq_zero.mp (congrArg Subtype.val hx),
        fun hx ↦ Subtype.ext (min_one_abs_eq_zero.mpr hx)⟩
    have hne := h f fun n ↦ (hfz n).symm ▸ hg n; rwa [iInter_congr hfz] at hne

/-- The countable intersection property implies the weak countable intersection property. -/
theorem hasWeakCountableIntersectionProperty_of_cip {ℱ : Set (Set X)}
    (h : HasCountableIntersectionProperty ℱ) :
    HasWeakCountableIntersectionProperty ℱ :=
  fun ℱs hsub hne hcnt _ ↦
    hasCountableIntersectionProperty_iff_forall_countable_nonempty.mp h ℱs hsub hcnt hne

end FunctionallyAccessibleAndWeakCIP

/-! ### 3. $\mathbf{E}$-completely regular, $\mathbf{E}$-compact, $\mathbb{N}$-compact, and
strongly zero-dimensional spaces -/

section ECompactAndSpaces

/-- A topological space $X : \mathrm{Type}\ u$ is *$\mathbf{E}$-completely regular* (for
$E : \mathrm{Type}\ v$) if there exists a nonempty index type $J : \mathrm{Type}\ (\max u\ v)$ and
a topological embedding $f : X \to (J \to E)$. -/
def IsECompletelyRegular (E : Type v) [TopologicalSpace E] (X : Type u) [TopologicalSpace X] :
    Prop := ∃ (J : Type (max u v)) (_ : Nonempty J) (f : X → (J → E)), IsEmbedding f
theorem isECompletelyRegular_def (E : Type v) [TopologicalSpace E]
    (X : Type u) [TopologicalSpace X] :
    IsECompletelyRegular E X =
      ∃ (J : Type (max u v)) (_ : Nonempty J) (f : X → (J → E)), IsEmbedding f := rfl
@[simp, grind =] theorem isECompletelyRegular_iff {E : Type v} [TopologicalSpace E]
    {X : Type u} [TopologicalSpace X] :
    IsECompletelyRegular E X ↔
      ∃ (J : Type (max u v)) (_ : Nonempty J) (f : X → (J → E)), IsEmbedding f := Iff.rfl

/-- A topological space $X : \mathrm{Type}\ u$ is *$\mathbf{E}$-compact* (for
$E : \mathrm{Type}\ v$) if there exists a nonempty index type $J : \mathrm{Type}\ (\max u\ v)$ and
a closed topological embedding $f : X \to (J \to E)$. -/
def IsECompact (E : Type v) [TopologicalSpace E] (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (J : Type (max u v)) (_ : Nonempty J) (f : X → (J → E)), IsClosedEmbedding f
theorem isECompact_def (E : Type v) [TopologicalSpace E] (X : Type u) [TopologicalSpace X] :
    IsECompact E X =
      ∃ (J : Type (max u v)) (_ : Nonempty J) (f : X → (J → E)), IsClosedEmbedding f := rfl
@[simp, grind =] theorem isECompact_iff {E : Type v} [TopologicalSpace E]
    {X : Type u} [TopologicalSpace X] :
    IsECompact E X ↔
      ∃ (J : Type (max u v)) (_ : Nonempty J) (f : X → (J → E)), IsClosedEmbedding f := Iff.rfl

/-- Every $\mathbf{E}$-compact space is $\mathbf{E}$-completely regular. -/
theorem IsECompact.isECompletelyRegular {E : Type v} [TopologicalSpace E]
    {X : Type u} [TopologicalSpace X] (h : IsECompact E X) : IsECompletelyRegular E X :=
  let ⟨J, hJ, f, hf⟩ := h; ⟨J, hJ, f, hf.isEmbedding⟩

/-- Every $\mathbf{E}$-completely regular space is Hausdorff whenever $E$ is Hausdorff. -/
theorem IsECompletelyRegular.t2Space {E : Type v} [TopologicalSpace E] [T2Space E]
    {X : Type u} [TopologicalSpace X] (h : IsECompletelyRegular E X) : T2Space X :=
  let ⟨_, _, _, hf⟩ := h; hf.t2Space

/-- Every $\mathbf{E}$-compact space is Hausdorff whenever $E$ is Hausdorff. -/
theorem IsECompact.t2Space {E : Type v} [TopologicalSpace E] [T2Space E]
    {X : Type u} [TopologicalSpace X] (h : IsECompact E X) : T2Space X :=
  h.isECompletelyRegular.t2Space

/-- Same-universe subspace embeddings preserve $\mathbf{E}$-complete regularity. -/
theorem IsECompletelyRegular.of_isEmbedding {E : Type v} [TopologicalSpace E]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hY : IsECompletelyRegular E Y) {g : X → Y} (hg : IsEmbedding g) : IsECompletelyRegular E X :=
  let ⟨J, hJ, f, hf⟩ := hY; ⟨J, hJ, f ∘ g, hf.comp hg⟩

/-- Same-universe closed embeddings preserve $\mathbf{E}$-compactness. -/
theorem IsECompact.of_isClosedEmbedding {E : Type v} [TopologicalSpace E]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hY : IsECompact E Y) {g : X → Y} (hg : IsClosedEmbedding g) : IsECompact E X :=
  let ⟨J, hJ, f, hf⟩ := hY; ⟨J, hJ, f ∘ g, hf.comp hg⟩

/-- Same-universe homeomorphisms preserve $\mathbf{E}$-complete regularity. -/
theorem isECompletelyRegular_iff_of_homeomorph {E : Type v} [TopologicalSpace E]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsECompletelyRegular E X ↔ IsECompletelyRegular E Y :=
  ⟨fun h ↦ h.of_isEmbedding e.symm.isEmbedding, fun h ↦ h.of_isEmbedding e.isEmbedding⟩

/-- Same-universe homeomorphisms preserve $\mathbf{E}$-compactness. -/
theorem isECompact_iff_of_homeomorph {E : Type v} [TopologicalSpace E]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsECompact E X ↔ IsECompact E Y :=
  ⟨fun h ↦ h.of_isClosedEmbedding e.symm.isClosedEmbedding,
    fun h ↦ h.of_isClosedEmbedding e.isClosedEmbedding⟩

/-- Every topological space `E` is `E`-compact. -/
theorem isECompact_self (E : Type v) [TopologicalSpace E] : IsECompact E E := by
  have he : E ≃ₜ (ULift.{v} PUnit → E) := (Homeomorph.piUnique fun _ : ULift.{v} PUnit ↦ E).symm
  exact ⟨ULift.{v} PUnit, ⟨ULift.up PUnit.unit⟩, he, he.isClosedEmbedding⟩

/-- Every empty topological space is $\mathbf{E}$-compact for any topological space $E$. -/
theorem IsECompact.of_isEmpty (E : Type v) [TopologicalSpace E]
    (X : Type u) [TopologicalSpace X] [IsEmpty X] : IsECompact E X :=
  ⟨ULift.{max u v} PUnit, ⟨ULift.up PUnit.unit⟩, isEmptyElim,
    ⟨⟨isInducing_iff_nhds.mpr fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩,
      by rw [range_eq_empty]; exact isClosed_empty⟩⟩

private lemma isClosedEmbedding_const_of_subsingleton {X : Type u} [TopologicalSpace X]
    [Subsingleton X] {Y : Type w} [TopologicalSpace Y] [T1Space Y] (y₀ : Y) :
    IsClosedEmbedding (fun _ : X ↦ y₀) := by
  refine ⟨⟨isInducing_iff_nhds.mpr fun x ↦ le_antisymm
    (Filter.Tendsto.le_comap continuous_const.continuousAt) ?_,
    fun x₁ x₂ _ ↦ Subsingleton.elim x₁ x₂⟩, ?_⟩
  · rw [le_nhds_iff]; intro U hxU _
    have hU : U = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hxU
    rw [hU]; exact Filter.univ_mem
  · rcases isEmpty_or_nonempty X with _ | _
    · rw [range_eq_empty]; exact isClosed_empty
    · rw [range_const]; exact isClosed_singleton

/-- Every subsingleton topological space is $\mathbf{E}$-compact whenever $E$ is nonempty $T_1$. -/
theorem IsECompact.of_subsingleton (E : Type v) [TopologicalSpace E] [Nonempty E] [T1Space E]
    (X : Type u) [TopologicalSpace X] [Subsingleton X] : IsECompact E X :=
  let ⟨e₀⟩ := ‹Nonempty E›
  ⟨ULift.{max u v} PUnit, ⟨ULift.up PUnit.unit⟩, fun _ _ ↦ e₀,
    isClosedEmbedding_const_of_subsingleton (fun _ ↦ e₀)⟩

/-- A topological space $X : \mathrm{Type}\ u$ is *$\mathbb{N}$-compact* if it is homeomorphic to a
closed subspace of $\mathbb{N}^J$ for some nonempty index type $J : \mathrm{Type}\ u$. -/
def IsNCompactSpace (X : Type u) [TopologicalSpace X] : Prop := IsECompact ℕ X
theorem isNCompactSpace_def (X : Type u) [TopologicalSpace X] :
    IsNCompactSpace X = IsECompact ℕ X := rfl
@[simp, grind =] theorem isNCompactSpace_iff {X : Type u} [TopologicalSpace X] :
    IsNCompactSpace X ↔ IsECompact ℕ X := Iff.rfl

/-- Explicit closed-embedding characterization of `IsNCompactSpace`. -/
theorem isNCompactSpace_iff_exists_closedEmbedding {X : Type u} [TopologicalSpace X] :
    IsNCompactSpace X ↔
      ∃ (J : Type u) (_ : Nonempty J) (f : X → (J → ℕ)), IsClosedEmbedding f := Iff.rfl

/-- Same-universe closed subspaces of $\mathbb{N}$-compact spaces are $\mathbb{N}$-compact. -/
theorem IsNCompactSpace.of_isClosedEmbedding {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (hY : IsNCompactSpace Y) {g : X → Y} (hg : IsClosedEmbedding g) :
    IsNCompactSpace X := IsECompact.of_isClosedEmbedding hY hg

/-- Same-universe homeomorphisms preserve $\mathbb{N}$-compactness. -/
theorem isNCompactSpace_iff_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsNCompactSpace X ↔ IsNCompactSpace Y :=
  isECompact_iff_of_homeomorph e

/-- Bridge between Engelking--Mrówka $\mathbb{R}$-compactness and `IsRealcompactSpace`. -/
theorem isECompact_real_iff_isRealcompactSpace (X : Type u) [TopologicalSpace X] :
    IsECompact ℝ X ↔ IsRealcompactSpace X := by
  rw [isECompact_iff, isRealcompactSpace_iff]
  refine ⟨fun ⟨J, _, f, hf⟩ ↦ ⟨J, f, hf⟩, fun ⟨ι, f, hf⟩ ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with _ | hN
  · have : Subsingleton (ι → ℝ) := inferInstance
    have : Subsingleton X := hf.injective.subsingleton
    exact IsECompact.of_subsingleton ℝ X
  · exact ⟨ι, hN, f, hf⟩

/-- Every $\mathbb{N}$-compact space is realcompact. -/
theorem IsNCompactSpace.isRealcompactSpace {X : Type u} [TopologicalSpace X]
    (h : IsNCompactSpace X) : IsRealcompactSpace X := by
  obtain ⟨J, hJ, f, hf⟩ := h
  exact (isECompact_real_iff_isRealcompactSpace X).mp
    ⟨J, hJ, (fun p j ↦ (p j : ℝ)) ∘ f,
      (IsClosedEmbedding.piMap fun _ : J ↦ Nat.isClosedEmbedding_coe_real).comp hf⟩

/-- Every $\mathbb{N}$-compact space is Hausdorff. -/
theorem IsNCompactSpace.t2Space {X : Type u} [TopologicalSpace X]
    (h : IsNCompactSpace X) : T2Space X := IsECompact.t2Space h

/-- A topological space is completely regular iff `cozeroSets X` is a topological basis. -/
theorem completelyRegularSpace_iff_isTopologicalBasis_cozeroSets (X : Type u)
    [TopologicalSpace X] : CompletelyRegularSpace X ↔ IsTopologicalBasis (cozeroSets X) := by
  refine ⟨fun _ ↦ isTopologicalBasis_of_isOpen_of_nhds (fun _ ↦ isOpen_of_mem_cozeroSets)
    fun x U hxU hUo ↦ exists_cozeroSet_mem_subset_of_isOpen hUo hxU, fun hbasis ↦ ?_⟩
  rw [completelyRegularSpace_iff_isOpen]; intro x U hUo hxU
  obtain ⟨C, hC, hxC, hCU⟩ := hbasis.mem_nhds_iff.mp (hUo.mem_nhds hxU)
  obtain ⟨f, rfl⟩ := mem_cozeroSets_iff_exists_unitInterval.mp hC
  have hfx_pos : 0 < (f x : ℝ) := lt_of_le_of_ne (f x).2.1 (Subtype.coe_ne_coe.mpr hxC).symm
  let g : X → unitInterval := fun y ↦ ⟨min 1 (max 0 (1 - (f y : ℝ) / (f x : ℝ))),
    le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hgc : Continuous g := Continuous.subtype_mk (continuous_const.min (continuous_const.max
    (continuous_const.sub ((continuous_subtype_val.comp f.continuous).div_const _)))) _
  refine ⟨g, hgc, Subtype.ext ?_, fun y hy ↦ Subtype.ext ?_⟩
  · change min 1 (max 0 (1 - (f x : ℝ) / (f x : ℝ))) = 0
    rw [div_self hfx_pos.ne', sub_self, max_self, min_eq_right zero_le_one]
  · have hfy : f y = 0 := not_not.mp fun hne ↦ hy (hCU hne)
    change min 1 (max 0 (1 - (f y : ℝ) / (f x : ℝ))) = 1
    rw [show (f y : ℝ) = 0 from congrArg Subtype.val hfy, zero_div, sub_zero,
      max_eq_right zero_le_one, min_self]

/-- A topological space is Tychonoff (`T35Space`) iff it is completely regular and $T_1$. -/
theorem t35Space_iff_completelyRegularSpace_and_t1Space (X : Type u) [TopologicalSpace X] :
    T35Space X ↔ CompletelyRegularSpace X ∧ T1Space X :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- A topological space is zero-dimensional iff `clopenSets X` is a topological basis. -/
theorem zeroDimensionalSpace_iff_isTopologicalBasis_clopenSets (X : Type u)
    [TopologicalSpace X] : ZeroDimensionalSpace X ↔ IsTopologicalBasis (clopenSets X) :=
  zeroDimensionalSpace_iff_isTopologicalBasis_isClopen

/-- A topological space is $\mathbb{R}$-completely regular iff it is Tychonoff (`T35Space`). -/
theorem isECompletelyRegular_real_iff_t35Space (X : Type u) [TopologicalSpace X] :
    IsECompletelyRegular ℝ X ↔ T35Space X := by
  refine ⟨fun ⟨_, _, _, hf⟩ ↦ hf.t35Space, fun _ ↦ ?_⟩
  let J : Type u := C(StoneCech X, ℝ)
  let ev : StoneCech X → (J → ℝ) := fun p φ ↦ φ p
  have hev_cont : Continuous ev := continuous_pi fun φ ↦ φ.continuous
  have hev_inj : Function.Injective ev := fun p q hpq ↦ by
    by_contra hne
    have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
    obtain ⟨φ, hφp, hφq, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
      isClosed_singleton (disjoint_singleton.mpr hne)
    exact zero_ne_one ((hφp (mem_singleton p)).symm.trans
      ((congrFun hpq φ).trans (hφq (mem_singleton q))))
  exact ⟨J, ⟨ContinuousMap.const (StoneCech X) 0⟩, ev ∘ stoneCechUnit,
    (hev_cont.isClosedEmbedding hev_inj).isEmbedding.comp isEmbedding_stoneCechUnit⟩

private lemma zeroDimensionalSpace_of_isInducing {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    {f : X → Y} (hf : IsInducing f) : ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_forall_isOpen]; intro x U hUo hxU
  obtain ⟨W, hWo, rfl⟩ := hf.isOpen_iff.mp hUo
  obtain ⟨V, hVc, hfxV, hVW⟩ := exists_isClopen_mem_of_isOpen hWo hxU
  exact ⟨f ⁻¹' V, hVc.preimage hf.continuous, hfxV, preimage_mono hVW⟩

/-- A topological space is $\mathbb{N}$-completely regular iff it is zero-dimensional and $T_1$. -/
theorem isECompletelyRegular_nat_iff_zeroDimensional_and_t1 (X : Type u) [TopologicalSpace X] :
    IsECompletelyRegular ℕ X ↔ ZeroDimensionalSpace X ∧ T1Space X := by
  refine ⟨fun ⟨_, _, _, hf⟩ ↦ ⟨zeroDimensionalSpace_of_isInducing hf.isInducing, hf.t1Space⟩,
    fun ⟨_, _⟩ ↦ ?_⟩
  let J : Type u := C(X, ℕ)
  let ev : X → (J → ℕ) := fun x φ ↦ φ x
  have hev_cont : Continuous ev := continuous_pi fun φ ↦ φ.continuous
  have hind_clopen : ∀ {V : Set X}, IsClopen V →
      ∃ φ : C(X, ℕ), φ ⁻¹' {1} = V ∧ ∀ x ∉ V, φ x = 0 := fun {V} hVc ↦ by
    classical
    refine ⟨⟨V.indicator (1 : X → ℕ), hVc.continuous_indicator continuous_one⟩, ?_,
      fun x hx ↦ indicator_of_notMem hx _⟩
    ext x; by_cases hx : x ∈ V <;> simp [hx]
  refine ⟨J, ⟨ContinuousMap.const X 0⟩, ev,
    ⟨isInducing_iff_nhds.mpr fun x ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · refine le_antisymm (Filter.Tendsto.le_comap hev_cont.continuousAt) ?_
    rw [le_nhds_iff]; intro U hxU hUo
    obtain ⟨V, hVc, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen hUo hxU
    obtain ⟨φ, hφ1, _⟩ := hind_clopen hVc
    have hx1 : φ x = 1 := show x ∈ φ ⁻¹' {1} from hφ1.symm ▸ hxV
    exact Filter.mem_comap.mpr ⟨(fun p : J → ℕ ↦ p φ) ⁻¹' {1},
      ((isOpen_discrete ({1} : Set ℕ)).preimage (continuous_apply φ)).mem_nhds hx1,
      fun y hy ↦ hVU (hφ1 ▸ (hy : y ∈ φ ⁻¹' {1}))⟩
  · by_contra hne
    obtain ⟨V, hVc, hxV, hVy⟩ := exists_isClopen_mem_of_isOpen isClosed_singleton.isOpen_compl hne
    obtain ⟨φ, hφ1, hφ0⟩ := hind_clopen hVc
    have h1 : φ x = 1 := show x ∈ φ ⁻¹' {1} from hφ1.symm ▸ hxV
    exact one_ne_zero (h1.symm.trans ((congrFun hxy φ).trans (hφ0 y fun hyV ↦ hVy hyV rfl)))

/-- Every $\mathbb{N}$-compact space is zero-dimensional. -/
theorem IsNCompactSpace.zeroDimensionalSpace {X : Type u} [TopologicalSpace X]
    (h : IsNCompactSpace X) : ZeroDimensionalSpace X :=
  ((isECompletelyRegular_nat_iff_zeroDimensional_and_t1 X).mp h.isECompletelyRegular).1

/-- Discrete `ℕ` is $\mathbb{N}$-compact. -/
theorem isNCompactSpace_nat : IsNCompactSpace ℕ := isECompact_self ℕ

/-- A topological space $X$ is *strongly zero-dimensional* if it is completely regular and every
pair of disjoint zero sets $A, B \in \mathcal{Z}(X)$ is separated by a clopen set
$C \in \mathcal{CO}(X)$ with $A \subseteq C \subseteq B^c$. -/
class IsStronglyZeroDimensionalSpace (X : Type u) [TopologicalSpace X] : Prop
    extends CompletelyRegularSpace X where
  /-- Disjoint zero sets in `X` can be separated by a clopen set. -/
  exists_clopen_of_disjoint_zeroSets :
    ∀ ⦃A B : Set X⦄, A ∈ zeroSets X → B ∈ zeroSets X → Disjoint A B →
      ∃ C ∈ clopenSets X, A ⊆ C ∧ C ⊆ Bᶜ

/-- Equivalence characterization of `IsStronglyZeroDimensionalSpace`. -/
theorem isStronglyZeroDimensionalSpace_iff (X : Type u) [TopologicalSpace X] :
    IsStronglyZeroDimensionalSpace X ↔
      CompletelyRegularSpace X ∧
        ∀ ⦃A B : Set X⦄, A ∈ zeroSets X → B ∈ zeroSets X → Disjoint A B →
          ∃ C ∈ clopenSets X, A ⊆ C ∧ C ⊆ Bᶜ :=
  ⟨fun h ↦ ⟨h.toCompletelyRegularSpace, h.exists_clopen_of_disjoint_zeroSets⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsStronglyZeroDimensionalSpace.mk X _ h₁ h₂⟩

/-- Every strongly zero-dimensional space is zero-dimensional. -/
instance (priority := 100) IsStronglyZeroDimensionalSpace.instZeroDimensionalSpace
    (X : Type u) [TopologicalSpace X] [IsStronglyZeroDimensionalSpace X] :
    ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_forall_isOpen]; intro x U hUo hxU
  obtain ⟨f, hfc, hfx, hfU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hUo hxU
  let φ : C(X, ℝ) := ⟨fun y ↦ (f y : ℝ), continuous_subtype_val.comp hfc⟩
  have hAB : Disjoint (φ ⁻¹' Iic (1 / 3)) (φ ⁻¹' Ici (2 / 3)) :=
    Set.disjoint_iff.mpr fun _ ⟨hy₁, hy₂⟩ ↦ by
      have hle : (2 / 3 : ℝ) ≤ 1 / 3 := le_trans hy₂ hy₁; norm_num at hle
  obtain ⟨C, hCc, hAC, hCB⟩ := IsStronglyZeroDimensionalSpace.exists_clopen_of_disjoint_zeroSets
    (preimage_Iic_mem_zeroSets φ (1 / 3)) (preimage_Ici_mem_zeroSets φ (2 / 3)) hAB
  refine ⟨C, hCc, hAC (by change (f x : ℝ) ≤ 1 / 3; rw [hfx]; norm_num), fun y hyC ↦ ?_⟩
  by_contra hyU; have hf1 : (f y : ℝ) = 1 := congrArg Subtype.val (hfU hyU)
  exact hCB hyC (show (2 / 3 : ℝ) ≤ (f y : ℝ) by rw [hf1]; norm_num)

/-- Every ultranormal $R_0$ space is strongly zero-dimensional. -/
instance (priority := 100) IsStronglyZeroDimensionalSpace.instOfUltranormalSpace
    (X : Type u) [TopologicalSpace X] [UltranormalSpace X] [R0Space X] :
    IsStronglyZeroDimensionalSpace X where
  exists_clopen_of_disjoint_zeroSets _ _ hA hB hAB := by
    obtain ⟨C, hCc, hAC, hCB⟩ := UltranormalSpace.exists_isClopen_of_disjoint
      (isClosed_of_mem_zeroSets hA) (isClosed_of_mem_zeroSets hB) hAB
    exact ⟨C, hCc, hAC, hCB.subset_compl_right⟩

/-- Every Lindelöf zero-dimensional space is strongly zero-dimensional. -/
instance (priority := 100) instIsStronglyZeroDimensionalSpaceOfLindelofZeroDim
    (X : Type u) [TopologicalSpace X] [LindelofSpace X] [ZeroDimensionalSpace X] :
    IsStronglyZeroDimensionalSpace X := by
  have : UltranormalSpace X := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
  infer_instance

private theorem isStronglyZeroDimensionalSpace_of_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) [IsStronglyZeroDimensionalSpace A] :
    IsStronglyZeroDimensionalSpace B := by
  have : CompletelyRegularSpace B := h.symm.isEmbedding.isInducing.completelyRegularSpace
  refine ⟨fun Z₁ Z₂ hZ₁ hZ₂ hdisj ↦ ?_⟩
  obtain ⟨C, hCc, hC₁, hC₂⟩ := IsStronglyZeroDimensionalSpace.exists_clopen_of_disjoint_zeroSets
    (preimage_mem_zeroSets_of_continuous h.continuous hZ₁)
    (preimage_mem_zeroSets_of_continuous h.continuous hZ₂) (hdisj.preimage h)
  exact ⟨h.symm ⁻¹' C, hCc.preimage h.symm.continuous, fun y hy ↦ hC₁ (by simpa using hy),
    fun y hy hy₂ ↦ hC₂ hy (by simpa using hy₂)⟩

/-- Homeomorphisms preserve strong zero-dimensionality. -/
theorem isStronglyZeroDimensionalSpace_iff_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsStronglyZeroDimensionalSpace X ↔ IsStronglyZeroDimensionalSpace Y :=
  ⟨fun _ ↦ isStronglyZeroDimensionalSpace_of_homeomorph e,
    fun _ ↦ isStronglyZeroDimensionalSpace_of_homeomorph e.symm⟩

/-- Positive witness: discrete `ℕ` is strongly zero-dimensional. -/
theorem isStronglyZeroDimensionalSpace_nat : IsStronglyZeroDimensionalSpace ℕ := inferInstance

/-- Positive witness: the Alexandroff compactification `OnePoint ℕ` is strongly zero-dimensional. -/
theorem isStronglyZeroDimensionalSpace_onePoint_nat :
    IsStronglyZeroDimensionalSpace (OnePoint ℕ) := by
  have : ZeroDimensionalSpace (OnePoint ℕ) := by
    rw [zeroDimensionalSpace_iff_forall_isOpen]; intro x U hUo hxU
    cases x using OnePoint.rec with
    | infty =>
      let K : Set ℕ := ((↑) ⁻¹' U : Set ℕ)ᶜ
      have hcpt : IsCompact K := ((OnePoint.isOpen_iff_of_mem' hxU).mp hUo).1
      refine ⟨((↑) '' K)ᶜ, ⟨isClosed_compl_iff.mpr
        (OnePoint.isOpen_image_coe.mpr (isOpen_discrete K)),
        OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_discrete K, hcpt⟩⟩,
        fun ⟨n, _, hne⟩ ↦ OnePoint.coe_ne_infty n hne, fun y hy ↦ ?_⟩
      cases y using OnePoint.rec with
      | infty => exact hxU
      | coe n => by_contra hnU; exact hy ⟨n, hnU, rfl⟩
    | coe n =>
      exact ⟨{(n : OnePoint ℕ)},
        ⟨isClosed_singleton, by simpa using OnePoint.isOpen_image_coe.mpr (isOpen_discrete {n})⟩,
        rfl, singleton_subset_iff.mpr hxU⟩
  infer_instance

/-- Negative witness: `ℝ` is not strongly zero-dimensional. -/
theorem not_isStronglyZeroDimensionalSpace_real : ¬ IsStronglyZeroDimensionalSpace ℝ :=
  fun h ↦ not_zeroDimensionalSpace_real (have := h; inferInstance)

end ECompactAndSpaces

end Papers.arxiv_2408_01461
