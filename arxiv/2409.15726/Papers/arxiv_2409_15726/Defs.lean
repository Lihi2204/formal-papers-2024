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

public import PaperLib.Topology.Cardinal.Defs
public import PaperLib.Topology.SelectionPrinciples.Star
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.LocallyFinite

import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Iterated Star Operations, Chain Conditions, and Selectively Star-CCC Spaces

This module formalizes under standard Lean axioms the foundational definitions, elementary
implication hierarchy, homeomorphism transfers, and general theorems from Sections 1 and 2 of
Yuan Sun, *Some properties of selectively star-ccc spaces* (`arXiv:2409.15726`).

## Main declarations

- `Papers.arxiv_2409_15726.iteratedStar`, `Papers.arxiv_2409_15726.iteratedStarFamily`:
  the $k$-fold iterated star $\mathrm{st}^k(A, \mathcal{U})$ and star subfamily
  $\mathrm{ST}^k(A, \mathcal{U})$, with recursion, addition, monotonicity, openness, closure, and
  homeomorphism laws.
- `Papers.arxiv_2409_15726.IsPairwiseDisjointOpenFamily`, `Papers.arxiv_2409_15726.HasCCC`,
  `Papers.arxiv_2409_15726.IsDiscreteOpenFamily`, `Papers.arxiv_2409_15726.HasDCCC`:
  pairwise disjoint and discrete nonempty open families, the countable chain condition (CCC), and
  the discrete countable chain condition (DCCC), bridged to
  `TopologicalSpace.IsCellularFamily`, `TopologicalSpace.HasSuslinProperty`, and `LocallyFinite`.
- `Papers.arxiv_2409_15726.IsStarLindelof`, `Papers.arxiv_2409_15726.IsStronglyStarLindelof`,
  `Papers.arxiv_2409_15726.IsWeaklyLindelof`, `Papers.arxiv_2409_15726.IsWeaklyStarLindelof`,
  `Papers.arxiv_2409_15726.IsWeaklyStronglyStarLindelof`,
  `Papers.arxiv_2409_15726.IsOmegaStarLindelof`: star-Lindelöf, strongly star-Lindelöf, weakly
  Lindelöf, weakly (strongly) $k$-star-Lindelöf, and $\omega$-star-Lindelöf spaces.
- `Papers.arxiv_2409_15726.IsMaximalPairwiseDisjointOpenFamily`,
  `Papers.arxiv_2409_15726.isMaximalPairwiseDisjointOpenFamily_iff_dense`,
  `Papers.arxiv_2409_15726.exists_isMaximalPairwiseDisjointOpenFamily_refinement`:
  maximal pairwise disjoint nonempty open families, their dense-union characterization, and
  Zorn refinement inside any open family with dense union.
- `Papers.arxiv_2409_15726.IsSelectivelyCCC`,
  `Papers.arxiv_2409_15726.IsSelectivelyStarCCC`,
  `Papers.arxiv_2409_15726.IsSelectivelyOmegaStarCCC`:
  selectively ccc, selectively $k$-star-ccc, and selectively $\omega$-star-ccc spaces.
- `Papers.arxiv_2409_15726.HasCCC.isWeaklyLindelof`,
  `Papers.arxiv_2409_15726.IsSelectivelyStarCCC.isStarLindelof`,
  `Papers.arxiv_2409_15726.IsStarLindelof.isSelectivelyStarCCC_succ`,
  `Papers.arxiv_2409_15726.HasCCC.isSelectivelyStarCCC_two`,
  `Papers.arxiv_2409_15726.isSelectivelyOmegaStarCCC_iff_isOmegaStarLindelof`:
  general theorems connecting CCC, $k$-star-Lindelöf, selectively $k$-star-ccc,
  $\omega$-star-Lindelöf, and selectively $\omega$-star-ccc spaces, with positive witnesses on
  $\mathbb{R}$ and negative witnesses on uncountable discrete spaces.

## Source correspondence

- Section 1 (`main.tex`, lines 56–127):
  - Iterated stars (`line 56`): `iteratedStar`, `iteratedStarFamily`.
  - Definition 1.1: `IsPairwiseDisjointOpenFamily`, `HasCCC`,
    `IsDiscreteOpenFamily`, `HasDCCC`.
  - Definition 1.2: `IsStarLindelof`.
  - Definition 1.3: `IsStronglyStarLindelof`.
  - Elementary hierarchy (`lines 71, 78, 84, 90`): `isStarLindelof_zero_iff_lindelofSpace`,
    `isStronglyStarLindelof_one_of_lindelofSpace`, `IsStronglyStarLindelof.isStarLindelof`,
    `IsStarLindelof.isStronglyStarLindelof_succ`,
    `isStarLindelof_one_of_exists_isLindelof_starOf`, `isWeaklyLindelof_of_lindelofSpace`,
    `IsWeaklyLindelof.isStarLindelof_one`, `IsWeaklyStarLindelof.isStarLindelof_succ`,
    `IsWeaklyStarLindelof.isWeaklyStronglyStarLindelof_succ`,
    `IsWeaklyStronglyStarLindelof.isStronglyStarLindelof_succ`,
    `IsStarLindelof.isOmegaStarLindelof`, `IsStronglyStarLindelof.isOmegaStarLindelof`.
  - Definition 1.4: `IsWeaklyLindelof`.
  - Definition 1.5: `IsWeaklyStarLindelof`, `IsWeaklyStronglyStarLindelof`.
  - Definition 1.6: `IsOmegaStarLindelof`.
  - Theorem 1.7(1a): `HasCCC.isWeaklyLindelof`.
  - Definition 1.8: `IsMaximalPairwiseDisjointOpenFamily`, `IsSelectivelyCCC`.
  - Definition 1.9: `IsSelectivelyStarCCC`.
- Section 2 (`main.tex`, lines 142–183):
  - Theorem 2.1: `IsSelectivelyStarCCC.isStarLindelof`,
    `IsSelectivelyStarCCC.isStarLindelof_one`.
  - Theorem 2.2: `IsStarLindelof.isSelectivelyStarCCC_succ`,
    `IsStarLindelof.isSelectivelyStarCCC_two`, `IsWeaklyLindelof.isSelectivelyStarCCC_two`.
  - Corollary 2.3 (, also Theorem 1.10(1) ):
    `HasCCC.isSelectivelyStarCCC_two`.
  - Definition 2.4: `IsSelectivelyOmegaStarCCC`.
  - Theorem 2.5: `IsSelectivelyOmegaStarCCC.isOmegaStarLindelof`,
    `IsOmegaStarLindelof.isSelectivelyOmegaStarCCC`,
    `isSelectivelyOmegaStarCCC_iff_isOmegaStarLindelof`.

## Formalization Notes

None. Standard general-topology nonemptiness `[Nonempty X]` is made explicit on theorems producing
a sequence of members of maximal pairwise disjoint nonempty open families (`IsSelectivelyStarCCC`,
`IsSelectivelyOmegaStarCCC`), as on an empty space the unique pairwise disjoint nonempty open
family is empty (`not_isSelectivelyStarCCC_of_isEmpty`,
`hasCCC_and_isStarLindelof_and_not_isSelectivelyStarCCC_empty`).
-/

@[expose] public section

open Set Filter Topology Cardinal

namespace Papers.arxiv_2409_15726

/-! ### Iterated star operations -/

section IteratedStar

variable {X : Type*}

/-- The $k$-fold iterated star $\mathrm{st}^k(A, \mathcal{U})$ of a subset $A \subseteq X$ with
respect to a family $\mathcal{U} \subseteq \mathcal{P}(X)$, defined recursively by
$\mathrm{st}^0(A, \mathcal{U}) = A$ and
$\mathrm{st}^{k+1}(A, \mathcal{U}) = \mathrm{St}(\mathrm{st}^k(A, \mathcal{U}), \mathcal{U})$. -/
def iteratedStar : ℕ → Set X → Set (Set X) → Set X
  | 0, A, _ => A
  | k + 1, A, 𝒰 => Topology.starOf (iteratedStar k A 𝒰) 𝒰

/-- Structural unfolding equation for `iteratedStar`. -/
theorem iteratedStar_def (k : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    iteratedStar k A 𝒰 =
      match k with | 0 => A | n + 1 => Topology.starOf (iteratedStar n A 𝒰) 𝒰 := by
  cases k <;> rfl

/-- The $0$-fold iterated star of $A$ is $A$. -/
@[simp, grind =]
theorem iteratedStar_zero (A : Set X) (𝒰 : Set (Set X)) : iteratedStar 0 A 𝒰 = A := rfl

/-- The $(k + 1)$-fold iterated star is the star of the $k$-fold iterated star. -/
@[simp, grind =]
theorem iteratedStar_succ (k : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    iteratedStar (k + 1) A 𝒰 = Topology.starOf (iteratedStar k A 𝒰) 𝒰 := rfl

/-- The $1$-fold iterated star agrees with `Topology.starOf`. -/
theorem iteratedStar_one (A : Set X) (𝒰 : Set (Set X)) :
    iteratedStar 1 A 𝒰 = Topology.starOf A 𝒰 := rfl

/-- The $k$-th star subfamily $\mathrm{ST}^k(A, \mathcal{U}) \subseteq \mathcal{U}$ associated with
$A \subseteq X$ and $\mathcal{U} \subseteq \mathcal{P}(X)$, set to $\emptyset$ at $k = 0$ and to
$\{U \in \mathcal{U} \mid (U \cap \mathrm{st}^n(A, \mathcal{U})).\mathrm{Nonempty}\}$ at
$k = n + 1$. -/
def iteratedStarFamily : ℕ → Set X → Set (Set X) → Set (Set X)
  | 0, _, _ => ∅
  | k + 1, A, 𝒰 => {U ∈ 𝒰 | (U ∩ iteratedStar k A 𝒰).Nonempty}

/-- Structural unfolding equation for `iteratedStarFamily`. -/
theorem iteratedStarFamily_def (k : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    iteratedStarFamily k A 𝒰 =
      match k with | 0 => ∅ | n + 1 => {U ∈ 𝒰 | (U ∩ iteratedStar n A 𝒰).Nonempty} := by
  cases k <;> rfl

/-- At $k = 0$, `iteratedStarFamily` is the empty family. -/
@[simp, grind =]
theorem iteratedStarFamily_zero (A : Set X) (𝒰 : Set (Set X)) :
    iteratedStarFamily 0 A 𝒰 = ∅ := rfl

/-- At $k + 1$, `iteratedStarFamily` consists of members of $\mathcal{U}$ meeting
`iteratedStar k A 𝒰`. -/
@[simp, grind =]
theorem iteratedStarFamily_succ (k : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    iteratedStarFamily (k + 1) A 𝒰 = {U ∈ 𝒰 | (U ∩ iteratedStar k A 𝒰).Nonempty} := rfl

/-- At $k = 1$, `iteratedStarFamily` consists of members of $\mathcal{U}$ meeting $A$. -/
theorem iteratedStarFamily_one (A : Set X) (𝒰 : Set (Set X)) :
    iteratedStarFamily 1 A 𝒰 = {U ∈ 𝒰 | (U ∩ A).Nonempty} := rfl

/-- For every positive $k$, the union of $\mathrm{ST}^k(A, \mathcal{U})$ equals
$\mathrm{st}^k(A, \mathcal{U})$. -/
theorem sUnion_iteratedStarFamily {k : ℕ} (hk : 0 < k) (A : Set X) (𝒰 : Set (Set X)) :
    ⋃₀ iteratedStarFamily k A 𝒰 = iteratedStar k A 𝒰 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [iteratedStarFamily_succ, iteratedStar_succ, Topology.starOf_def]

/-- Membership in $\mathrm{st}^{k+1}(A, \mathcal{U})$ unpacked through `Topology.mem_starOf`. -/
theorem mem_iteratedStar_succ {k : ℕ} {A : Set X} {𝒰 : Set (Set X)} {x : X} :
    x ∈ iteratedStar (k + 1) A 𝒰 ↔ ∃ U ∈ 𝒰, (U ∩ iteratedStar k A 𝒰).Nonempty ∧ x ∈ U := by
  rw [iteratedStar_succ, Topology.mem_starOf]

/-- Inner-step recursion $\mathrm{st}^{k+1}(A, \mathcal{U}) =
\mathrm{st}^k(\mathrm{St}(A, \mathcal{U}), \mathcal{U})$. -/
theorem iteratedStar_succ' (k : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    iteratedStar (k + 1) A 𝒰 = iteratedStar k (Topology.starOf A 𝒰) 𝒰 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedStar_succ, ih, ← iteratedStar_succ]

/-- Addition law $\mathrm{st}^{m+k}(A, \mathcal{U}) =
\mathrm{st}^m(\mathrm{st}^k(A, \mathcal{U}), \mathcal{U})$. -/
theorem iteratedStar_add (m k : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    iteratedStar (m + k) A 𝒰 = iteratedStar m (iteratedStar k A 𝒰) 𝒰 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iteratedStar_succ, ih, iteratedStar_succ]

/-- The iterated star of the empty set is empty for all $k$. -/
@[simp, grind =]
theorem iteratedStar_empty (k : ℕ) (𝒰 : Set (Set X)) : iteratedStar k (∅ : Set X) 𝒰 = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedStar_succ, ih, Topology.starOf_empty]

/-- `iteratedStar` is monotone in its subset argument. -/
theorem iteratedStar_mono_left {k : ℕ} {A B : Set X} (hAB : A ⊆ B) (𝒰 : Set (Set X)) :
    iteratedStar k A 𝒰 ⊆ iteratedStar k B 𝒰 := by
  induction k with
  | zero => exact hAB
  | succ k ih => exact Topology.starOf_mono_left ih 𝒰

/-- `iteratedStar` is monotone in its cover-family argument. -/
theorem iteratedStar_mono_right {k : ℕ} (A : Set X) {𝒰 𝒱 : Set (Set X)} (h𝒰𝒱 : 𝒰 ⊆ 𝒱) :
    iteratedStar k A 𝒰 ⊆ iteratedStar k A 𝒱 := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    exact (Topology.starOf_mono_left ih 𝒰).trans (Topology.starOf_mono_right _ h𝒰𝒱)

/-- If $\bigcup \mathcal{U} = X$, then $A \subseteq \mathrm{st}^k(A, \mathcal{U})$ for every $k$. -/
theorem subset_iteratedStar_of_sUnion_eq_univ {k : ℕ} {A : Set X} {𝒰 : Set (Set X)}
    (hcov : ⋃₀ 𝒰 = Set.univ) : A ⊆ iteratedStar k A 𝒰 := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans (Topology.subset_starOf_of_sUnion_eq_univ hcov)

/-- If $\bigcup \mathcal{U} = X$ and $k \le m$, then
$\mathrm{st}^k(A, \mathcal{U}) \subseteq \mathrm{st}^m(A, \mathcal{U})$. -/
theorem iteratedStar_mono_step {k m : ℕ} {A : Set X} {𝒰 : Set (Set X)}
    (hcov : ⋃₀ 𝒰 = Set.univ) (hkm : k ≤ m) :
    iteratedStar k A 𝒰 ⊆ iteratedStar m A 𝒰 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [Nat.add_comm k d, iteratedStar_add]
  exact subset_iteratedStar_of_sUnion_eq_univ hcov

private lemma starOf_univ_eq_univ {𝒰 : Set (Set X)} (hcov : ⋃₀ 𝒰 = Set.univ) :
    Topology.starOf Set.univ 𝒰 = Set.univ :=
  eq_univ_of_univ_subset (Topology.subset_starOf_of_sUnion_eq_univ hcov)

end IteratedStar

section TopologicalIteratedStar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For $k > 0$ and any family $\mathcal{U}$ of open sets, $\mathrm{st}^k(A, \mathcal{U})$ is
open. -/
theorem isOpen_iteratedStar {k : ℕ} (hk : 0 < k) (A : Set X) {𝒰 : Set (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) : IsOpen (iteratedStar k A 𝒰) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact Topology.isOpen_starOf _ h𝒰

/-- For any family $\mathcal{U}$ of open sets, taking the closure of $A$ does not change
$\mathrm{St}(A, \mathcal{U})$. -/
theorem starOf_closure_eq {A : Set X} {𝒰 : Set (Set X)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) :
    Topology.starOf (closure A) 𝒰 = Topology.starOf A 𝒰 := by
  refine Subset.antisymm ?_ (Topology.starOf_mono_left subset_closure 𝒰)
  intro y hy
  obtain ⟨U, hU, ⟨x, hxU, hxcl⟩, hyU⟩ := Topology.mem_starOf.mp hy
  exact Topology.mem_starOf.mpr ⟨U, hU, mem_closure_iff.mp hxcl U (h𝒰 U hU) hxU, hyU⟩

/-- Direct image of an iterated star under a homeomorphism. -/
theorem iteratedStar_image_homeomorph (e : X ≃ₜ Y) (k : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    e '' iteratedStar k A 𝒰 = iteratedStar k (e '' A) ((Set.image e) '' 𝒰) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedStar_succ, Topology.starOf_image_homeomorph, ih, iteratedStar_succ]

/-- Preimage of an iterated star under a homeomorphism. -/
theorem preimage_homeomorph_iteratedStar (e : X ≃ₜ Y) (k : ℕ) (B : Set Y) (𝒱 : Set (Set Y)) :
    e ⁻¹' iteratedStar k B 𝒱 = iteratedStar k (e ⁻¹' B) ((Set.preimage e) '' 𝒱) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedStar_succ, Topology.preimage_homeomorph_starOf, ih, iteratedStar_succ]

end TopologicalIteratedStar

/-! ### Chain conditions and open families -/

section PairwiseDisjointOpenFamily

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{A}$ of subsets of $X$ is a **pairwise disjoint open family** if every member
of $\mathcal{A}$ is open and nonempty and distinct members of $\mathcal{A}$ are disjoint. -/
def IsPairwiseDisjointOpenFamily (𝒜 : Set (Set X)) : Prop :=
  (∀ A ∈ 𝒜, IsOpen A ∧ A.Nonempty) ∧ 𝒜.Pairwise Disjoint

/-- Definitional equality unfolding `IsPairwiseDisjointOpenFamily`. -/
theorem isPairwiseDisjointOpenFamily_def (𝒜 : Set (Set X)) :
    IsPairwiseDisjointOpenFamily 𝒜 = ((∀ A ∈ 𝒜, IsOpen A ∧ A.Nonempty) ∧ 𝒜.Pairwise Disjoint) :=
  rfl

/-- Logical characterization of `IsPairwiseDisjointOpenFamily`. -/
@[simp, grind =]
theorem isPairwiseDisjointOpenFamily_iff {𝒜 : Set (Set X)} :
    IsPairwiseDisjointOpenFamily 𝒜 ↔ (∀ A ∈ 𝒜, IsOpen A ∧ A.Nonempty) ∧ 𝒜.Pairwise Disjoint :=
  Iff.rfl

/-- Equivalence between `IsPairwiseDisjointOpenFamily` and `TopologicalSpace.IsCellularFamily`. -/
theorem isPairwiseDisjointOpenFamily_iff_isCellularFamily {𝒜 : Set (Set X)} :
    IsPairwiseDisjointOpenFamily 𝒜 ↔ TopologicalSpace.IsCellularFamily 𝒜 := by
  rw [isPairwiseDisjointOpenFamily_iff, TopologicalSpace.isCellularFamily_iff]

/-- Every member of a pairwise disjoint open family is open. -/
theorem IsPairwiseDisjointOpenFamily.isOpen {𝒜 : Set (Set X)}
    (h𝒜 : IsPairwiseDisjointOpenFamily 𝒜) {A : Set X} (hA : A ∈ 𝒜) : IsOpen A := (h𝒜.1 A hA).1

/-- Every member of a pairwise disjoint open family is nonempty. -/
theorem IsPairwiseDisjointOpenFamily.nonempty {𝒜 : Set (Set X)}
    (h𝒜 : IsPairwiseDisjointOpenFamily 𝒜) {A : Set X} (hA : A ∈ 𝒜) : A.Nonempty := (h𝒜.1 A hA).2

/-- Distinct members of a pairwise disjoint open family are disjoint. -/
theorem IsPairwiseDisjointOpenFamily.pairwiseDisjoint {𝒜 : Set (Set X)}
    (h𝒜 : IsPairwiseDisjointOpenFamily 𝒜) : 𝒜.Pairwise Disjoint := h𝒜.2

/-- Any subfamily of a pairwise disjoint open family is a pairwise disjoint open family. -/
theorem IsPairwiseDisjointOpenFamily.mono {𝒜₁ 𝒜₂ : Set (Set X)}
    (h𝒜₂ : IsPairwiseDisjointOpenFamily 𝒜₂) (hsub : 𝒜₁ ⊆ 𝒜₂) :
    IsPairwiseDisjointOpenFamily 𝒜₁ :=
  ⟨fun A hA ↦ h𝒜₂.1 A (hsub hA), h𝒜₂.2.mono hsub⟩

end PairwiseDisjointOpenFamily

/-- A topological space $X$ satisfies the **countable chain condition** (CCC) if every pairwise
disjoint open family in $X$ is countable. -/
def HasCCC (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒜 : Set (Set X), IsPairwiseDisjointOpenFamily 𝒜 → 𝒜.Countable

/-- Definitional equality unfolding `HasCCC`. -/
theorem hasCCC_def (X : Type*) [TopologicalSpace X] :
    HasCCC X = ∀ 𝒜 : Set (Set X), IsPairwiseDisjointOpenFamily 𝒜 → 𝒜.Countable := rfl

/-- Logical characterization of `HasCCC`. -/
@[simp, grind =]
theorem hasCCC_iff {X : Type*} [TopologicalSpace X] :
    HasCCC X ↔ ∀ 𝒜 : Set (Set X), IsPairwiseDisjointOpenFamily 𝒜 → 𝒜.Countable := Iff.rfl

/-- In a CCC space, any pairwise disjoint open family is countable. -/
theorem HasCCC.countable {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)} (hX : HasCCC X)
    (h𝒜 : IsPairwiseDisjointOpenFamily 𝒜) : 𝒜.Countable := hX 𝒜 h𝒜

/-- Equivalence between `HasCCC` and `TopologicalSpace.HasSuslinProperty`. -/
theorem hasCCC_iff_hasSuslinProperty {Z : Type*} [TopologicalSpace Z] :
    HasCCC Z ↔ TopologicalSpace.HasSuslinProperty Z := by
  rw [hasCCC_iff, TopologicalSpace.hasSuslinProperty_iff]
  constructor
  · intro h
    rw [TopologicalSpace.cellularity_def Z]
    refine csSup_le (TopologicalSpace.nonempty_cellularity_set Z) ?_
    rintro κ ⟨𝒜, h𝒜, rfl⟩
    have hcnt : 𝒜.Countable := h 𝒜 (isPairwiseDisjointOpenFamily_iff_isCellularFamily.mpr h𝒜)
    have : Countable 𝒜 := hcnt.to_subtype
    exact Cardinal.mk_le_aleph0
  · intro hle 𝒜 h𝒜
    have hcell : TopologicalSpace.IsCellularFamily 𝒜 :=
      isPairwiseDisjointOpenFamily_iff_isCellularFamily.mp h𝒜
    have hcard : #𝒜 ≤ Cardinal.aleph0 :=
      (TopologicalSpace.card_le_cellularity_of_isCellularFamily hcell).trans hle
    have : Countable 𝒜 := Cardinal.mk_le_aleph0_iff.mp hcard
    exact to_countable 𝒜

section DiscreteOpenFamily

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{D}$ of subsets of $X$ is a **discrete open family** if every member of
$\mathcal{D}$ is open and nonempty and every point $x \in X$ has a neighborhood meeting at most one
member of $\mathcal{D}$. -/
def IsDiscreteOpenFamily (𝒟 : Set (Set X)) : Prop :=
  (∀ D ∈ 𝒟, IsOpen D ∧ D.Nonempty) ∧
    ∀ x : X, ∃ W ∈ 𝓝 x, ∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, (D₁ ∩ W).Nonempty → (D₂ ∩ W).Nonempty → D₁ = D₂

/-- Definitional equality unfolding `IsDiscreteOpenFamily`. -/
theorem isDiscreteOpenFamily_def (𝒟 : Set (Set X)) :
    IsDiscreteOpenFamily 𝒟 =
      ((∀ D ∈ 𝒟, IsOpen D ∧ D.Nonempty) ∧
        ∀ x : X, ∃ W ∈ 𝓝 x, ∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟,
          (D₁ ∩ W).Nonempty → (D₂ ∩ W).Nonempty → D₁ = D₂) := rfl

/-- Logical characterization of `IsDiscreteOpenFamily`. -/
@[simp, grind =]
theorem isDiscreteOpenFamily_iff {𝒟 : Set (Set X)} :
    IsDiscreteOpenFamily 𝒟 ↔
      (∀ D ∈ 𝒟, IsOpen D ∧ D.Nonempty) ∧
        ∀ x : X, ∃ W ∈ 𝓝 x, ∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟,
          (D₁ ∩ W).Nonempty → (D₂ ∩ W).Nonempty → D₁ = D₂ := Iff.rfl

/-- Every member of a discrete open family is open. -/
theorem IsDiscreteOpenFamily.isOpen {𝒟 : Set (Set X)} (h𝒟 : IsDiscreteOpenFamily 𝒟) {D : Set X}
    (hD : D ∈ 𝒟) : IsOpen D := (h𝒟.1 D hD).1

/-- Every member of a discrete open family is nonempty. -/
theorem IsDiscreteOpenFamily.nonempty {𝒟 : Set (Set X)} (h𝒟 : IsDiscreteOpenFamily 𝒟) {D : Set X}
    (hD : D ∈ 𝒟) : D.Nonempty := (h𝒟.1 D hD).2

/-- Neighborhood-uniqueness witness for a discrete open family at a point $x \in X$. -/
theorem IsDiscreteOpenFamily.exists_nhds_unique {𝒟 : Set (Set X)} (h𝒟 : IsDiscreteOpenFamily 𝒟)
    (x : X) :
    ∃ W ∈ 𝓝 x, ∀ D₁ ∈ 𝒟, ∀ D₂ ∈ 𝒟, (D₁ ∩ W).Nonempty → (D₂ ∩ W).Nonempty → D₁ = D₂ := h𝒟.2 x

/-- Any subfamily of a discrete open family is a discrete open family. -/
theorem IsDiscreteOpenFamily.mono {𝒟₁ 𝒟₂ : Set (Set X)} (h𝒟₂ : IsDiscreteOpenFamily 𝒟₂)
    (hsub : 𝒟₁ ⊆ 𝒟₂) : IsDiscreteOpenFamily 𝒟₁ :=
  ⟨fun D hD ↦ h𝒟₂.1 D (hsub hD), fun x ↦
    let ⟨W, hW, huniq⟩ := h𝒟₂.2 x
    ⟨W, hW, fun D₁ h₁ D₂ h₂ ↦ huniq D₁ (hsub h₁) D₂ (hsub h₂)⟩⟩

/-- Every discrete open family is a pairwise disjoint open family. -/
theorem IsDiscreteOpenFamily.isPairwiseDisjointOpenFamily {𝒟 : Set (Set X)}
    (h𝒟 : IsDiscreteOpenFamily 𝒟) : IsPairwiseDisjointOpenFamily 𝒟 := by
  refine ⟨h𝒟.1, fun D₁ h₁ D₂ h₂ hne ↦ not_not.mp fun hndisj ↦ ?_⟩
  obtain ⟨x, hx₁, hx₂⟩ := not_disjoint_iff.mp hndisj
  obtain ⟨W, hW, huniq⟩ := h𝒟.2 x
  have hxW : x ∈ W := mem_of_mem_nhds hW
  exact hne (huniq D₁ h₁ D₂ h₂ ⟨x, hx₁, hxW⟩ ⟨x, hx₂, hxW⟩)

/-- Every discrete open family is locally finite when indexed by its subtype. -/
theorem IsDiscreteOpenFamily.locallyFinite {𝒟 : Set (Set X)} (h𝒟 : IsDiscreteOpenFamily 𝒟) :
    LocallyFinite (fun D : 𝒟 ↦ (D : Set X)) := by
  intro x
  obtain ⟨W, hW, huniq⟩ := h𝒟.2 x
  exact ⟨W, hW, Set.Subsingleton.finite fun D₁ h₁ D₂ h₂ ↦
    Subtype.ext (huniq D₁.1 D₁.2 D₂.1 D₂.2 h₁ h₂)⟩

end DiscreteOpenFamily

/-- A topological space $X$ satisfies the **discrete countable chain condition** (DCCC) if every
discrete open family in $X$ is countable. -/
def HasDCCC (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒟 : Set (Set X), IsDiscreteOpenFamily 𝒟 → 𝒟.Countable

/-- Definitional equality unfolding `HasDCCC`. -/
theorem hasDCCC_def (X : Type*) [TopologicalSpace X] :
    HasDCCC X = ∀ 𝒟 : Set (Set X), IsDiscreteOpenFamily 𝒟 → 𝒟.Countable := rfl

/-- Logical characterization of `HasDCCC`. -/
@[simp, grind =]
theorem hasDCCC_iff {X : Type*} [TopologicalSpace X] :
    HasDCCC X ↔ ∀ 𝒟 : Set (Set X), IsDiscreteOpenFamily 𝒟 → 𝒟.Countable := Iff.rfl

/-- In a DCCC space, any discrete open family is countable. -/
theorem HasDCCC.countable {X : Type*} [TopologicalSpace X] {𝒟 : Set (Set X)} (hX : HasDCCC X)
    (h𝒟 : IsDiscreteOpenFamily 𝒟) : 𝒟.Countable := hX 𝒟 h𝒟

/-- Every CCC space satisfies the DCCC. -/
theorem HasCCC.hasDCCC {X : Type*} [TopologicalSpace X] (h : HasCCC X) : HasDCCC X :=
  fun 𝒟 h𝒟 ↦ h 𝒟 h𝒟.isPairwiseDisjointOpenFamily

/-! ### Star-Lindelöf and weakly star-Lindelöf covering properties -/

/-- A topological space $X$ is **$k$-star-Lindelöf** ($k$-SL) if for every open cover $\mathcal{U}$
of $X$ there exists a countable subfamily $\mathcal{U}' \subseteq \mathcal{U}$ such that
$\mathrm{st}^k(\bigcup \mathcal{U}', \mathcal{U}) = X$. -/
def IsStarLindelof (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
    ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ iteratedStar k (⋃₀ 𝒰') 𝒰 = Set.univ

/-- Definitional equality unfolding `IsStarLindelof`. -/
theorem isStarLindelof_def (k : ℕ) (X : Type*) [TopologicalSpace X] :
    IsStarLindelof k X = (∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ iteratedStar k (⋃₀ 𝒰') 𝒰 = Set.univ) := rfl

/-- Logical characterization of `IsStarLindelof`. -/
@[simp, grind =]
theorem isStarLindelof_iff {k : ℕ} {X : Type*} [TopologicalSpace X] :
    IsStarLindelof k X ↔ ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ iteratedStar k (⋃₀ 𝒰') 𝒰 = Set.univ := Iff.rfl

/-- Witness projection for `IsStarLindelof`. -/
theorem IsStarLindelof.exists_countable_subfamily {X : Type*} [TopologicalSpace X] {k : ℕ}
    (h : IsStarLindelof k X) {𝒰 : Set (Set X)} (h𝒰 : Topology.IsOpenCover 𝒰) :
    ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ iteratedStar k (⋃₀ 𝒰') 𝒰 = Set.univ := h 𝒰 h𝒰

/-- A topological space $X$ is **strongly $k$-star-Lindelöf** ($k$-SSL) if for every open cover
$\mathcal{U}$ of $X$ there exists a countable subset $A \subseteq X$ such that
$\mathrm{st}^k(A, \mathcal{U}) = X$. -/
def IsStronglyStarLindelof (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
    ∃ A : Set X, A.Countable ∧ iteratedStar k A 𝒰 = Set.univ

/-- Definitional equality unfolding `IsStronglyStarLindelof`. -/
theorem isStronglyStarLindelof_def (k : ℕ) (X : Type*) [TopologicalSpace X] :
    IsStronglyStarLindelof k X = (∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ A : Set X, A.Countable ∧ iteratedStar k A 𝒰 = Set.univ) := rfl

/-- Logical characterization of `IsStronglyStarLindelof`. -/
@[simp, grind =]
theorem isStronglyStarLindelof_iff {k : ℕ} {X : Type*} [TopologicalSpace X] :
    IsStronglyStarLindelof k X ↔ ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ A : Set X, A.Countable ∧ iteratedStar k A 𝒰 = Set.univ := Iff.rfl

/-- Witness projection for `IsStronglyStarLindelof`. -/
theorem IsStronglyStarLindelof.exists_countable_set {X : Type*} [TopologicalSpace X] {k : ℕ}
    (h : IsStronglyStarLindelof k X) {𝒰 : Set (Set X)} (h𝒰 : Topology.IsOpenCover 𝒰) :
    ∃ A : Set X, A.Countable ∧ iteratedStar k A 𝒰 = Set.univ := h 𝒰 h𝒰

/-- A topological space $X$ is **weakly Lindelöf** if every open cover $\mathcal{U}$ of $X$ admits
a countable subfamily $\mathcal{U}' \subseteq \mathcal{U}$ whose union has closure $X$. -/
def IsWeaklyLindelof (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
    ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ closure (⋃₀ 𝒰') = Set.univ

/-- Definitional equality unfolding `IsWeaklyLindelof`. -/
theorem isWeaklyLindelof_def (X : Type*) [TopologicalSpace X] :
    IsWeaklyLindelof X = (∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ closure (⋃₀ 𝒰') = Set.univ) := rfl

/-- Logical characterization of `IsWeaklyLindelof`. -/
@[simp, grind =]
theorem isWeaklyLindelof_iff {X : Type*} [TopologicalSpace X] :
    IsWeaklyLindelof X ↔ ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ closure (⋃₀ 𝒰') = Set.univ := Iff.rfl

/-- Witness projection for `IsWeaklyLindelof`. -/
theorem IsWeaklyLindelof.exists_countable_subfamily {X : Type*} [TopologicalSpace X]
    (h : IsWeaklyLindelof X) {𝒰 : Set (Set X)} (h𝒰 : Topology.IsOpenCover 𝒰) :
    ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ closure (⋃₀ 𝒰') = Set.univ := h 𝒰 h𝒰

/-- A topological space $X$ is **weakly $k$-star-Lindelöf** if for every open cover $\mathcal{U}$
of $X$ there exists a countable subfamily $\mathcal{U}' \subseteq \mathcal{U}$ such that
$\overline{\mathrm{st}^k(\bigcup \mathcal{U}', \mathcal{U})} = X$. -/
def IsWeaklyStarLindelof (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
    ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ closure (iteratedStar k (⋃₀ 𝒰') 𝒰) = Set.univ

/-- Definitional equality unfolding `IsWeaklyStarLindelof`. -/
theorem isWeaklyStarLindelof_def (k : ℕ) (X : Type*) [TopologicalSpace X] :
    IsWeaklyStarLindelof k X = (∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ closure (iteratedStar k (⋃₀ 𝒰') 𝒰) = Set.univ) := rfl

/-- Logical characterization of `IsWeaklyStarLindelof`. -/
@[simp, grind =]
theorem isWeaklyStarLindelof_iff {k : ℕ} {X : Type*} [TopologicalSpace X] :
    IsWeaklyStarLindelof k X ↔ ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ closure (iteratedStar k (⋃₀ 𝒰') 𝒰) = Set.univ := Iff.rfl

/-- Witness projection for `IsWeaklyStarLindelof`. -/
theorem IsWeaklyStarLindelof.exists_countable_subfamily {X : Type*} [TopologicalSpace X] {k : ℕ}
    (h : IsWeaklyStarLindelof k X) {𝒰 : Set (Set X)} (h𝒰 : Topology.IsOpenCover 𝒰) :
    ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ closure (iteratedStar k (⋃₀ 𝒰') 𝒰) = Set.univ := h 𝒰 h𝒰

/-- A topological space $X$ is **weakly strongly $k$-star-Lindelöf** (weakly $k$-SSL) if for every
open cover $\mathcal{U}$ of $X$ there exists a countable subset $A \subseteq X$ such that
$\overline{\mathrm{st}^k(A, \mathcal{U})} = X$. -/
def IsWeaklyStronglyStarLindelof (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
    ∃ A : Set X, A.Countable ∧ closure (iteratedStar k A 𝒰) = Set.univ

/-- Definitional equality unfolding `IsWeaklyStronglyStarLindelof`. -/
theorem isWeaklyStronglyStarLindelof_def (k : ℕ) (X : Type*) [TopologicalSpace X] :
    IsWeaklyStronglyStarLindelof k X = (∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ A : Set X, A.Countable ∧ closure (iteratedStar k A 𝒰) = Set.univ) := rfl

/-- Logical characterization of `IsWeaklyStronglyStarLindelof`. -/
@[simp, grind =]
theorem isWeaklyStronglyStarLindelof_iff {k : ℕ} {X : Type*} [TopologicalSpace X] :
    IsWeaklyStronglyStarLindelof k X ↔ ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ A : Set X, A.Countable ∧ closure (iteratedStar k A 𝒰) = Set.univ := Iff.rfl

/-- Witness projection for `IsWeaklyStronglyStarLindelof`. -/
theorem IsWeaklyStronglyStarLindelof.exists_countable_set {X : Type*} [TopologicalSpace X] {k : ℕ}
    (h : IsWeaklyStronglyStarLindelof k X) {𝒰 : Set (Set X)} (h𝒰 : Topology.IsOpenCover 𝒰) :
    ∃ A : Set X, A.Countable ∧ closure (iteratedStar k A 𝒰) = Set.univ := h 𝒰 h𝒰

/-- A topological space $X$ is **$\omega$-star-Lindelöf** ($\omega$-SL) if for every open cover
$\mathcal{U}$ of $X$ there exist $k > 0$ and a countable subfamily $\mathcal{U}' \subseteq
\mathcal{U}$ such that $\mathrm{st}^k(\bigcup \mathcal{U}', \mathcal{U}) = X$. -/
def IsOmegaStarLindelof (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
    ∃ k > 0, ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ iteratedStar k (⋃₀ 𝒰') 𝒰 = Set.univ

/-- Definitional equality unfolding `IsOmegaStarLindelof`. -/
theorem isOmegaStarLindelof_def (X : Type*) [TopologicalSpace X] :
    IsOmegaStarLindelof X = (∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ k > 0, ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ iteratedStar k (⋃₀ 𝒰') 𝒰 = Set.univ) := rfl

/-- Logical characterization of `IsOmegaStarLindelof`. -/
@[simp, grind =]
theorem isOmegaStarLindelof_iff {X : Type*} [TopologicalSpace X] :
    IsOmegaStarLindelof X ↔ ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ k > 0, ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ iteratedStar k (⋃₀ 𝒰') 𝒰 = Set.univ := Iff.rfl

/-- Witness projection for `IsOmegaStarLindelof`. -/
theorem IsOmegaStarLindelof.exists_pos_countable_subfamily {X : Type*} [TopologicalSpace X]
    (h : IsOmegaStarLindelof X) {𝒰 : Set (Set X)} (h𝒰 : Topology.IsOpenCover 𝒰) :
    ∃ k > 0, ∃ 𝒰' ⊆ 𝒰, 𝒰'.Countable ∧ iteratedStar k (⋃₀ 𝒰') 𝒰 = Set.univ := h 𝒰 h𝒰

/-! ### Maximal pairwise disjoint open families and selective star-CCC properties -/

section SelectiveCCCDefs

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{A}$ of subsets of $X$ is a **maximal pairwise disjoint open family** if it
is a pairwise disjoint open family and is maximal under inclusion among all pairwise disjoint open
families in $X$. -/
def IsMaximalPairwiseDisjointOpenFamily (𝒜 : Set (Set X)) : Prop :=
  IsPairwiseDisjointOpenFamily 𝒜 ∧
    ∀ ℬ : Set (Set X), IsPairwiseDisjointOpenFamily ℬ → 𝒜 ⊆ ℬ → ℬ ⊆ 𝒜

/-- Definitional equality unfolding `IsMaximalPairwiseDisjointOpenFamily`. -/
theorem isMaximalPairwiseDisjointOpenFamily_def (𝒜 : Set (Set X)) :
    IsMaximalPairwiseDisjointOpenFamily 𝒜 = (IsPairwiseDisjointOpenFamily 𝒜 ∧
      ∀ ℬ : Set (Set X), IsPairwiseDisjointOpenFamily ℬ → 𝒜 ⊆ ℬ → ℬ ⊆ 𝒜) := rfl

/-- Logical characterization of `IsMaximalPairwiseDisjointOpenFamily`. -/
@[simp, grind =]
theorem isMaximalPairwiseDisjointOpenFamily_iff {𝒜 : Set (Set X)} :
    IsMaximalPairwiseDisjointOpenFamily 𝒜 ↔ IsPairwiseDisjointOpenFamily 𝒜 ∧
      ∀ ℬ : Set (Set X), IsPairwiseDisjointOpenFamily ℬ → 𝒜 ⊆ ℬ → ℬ ⊆ 𝒜 := Iff.rfl

/-- Every maximal pairwise disjoint open family is a pairwise disjoint open family. -/
theorem IsMaximalPairwiseDisjointOpenFamily.isPairwiseDisjointOpenFamily {𝒜 : Set (Set X)}
    (h𝒜 : IsMaximalPairwiseDisjointOpenFamily 𝒜) : IsPairwiseDisjointOpenFamily 𝒜 := h𝒜.1

/-- Maximality equality projection for `IsMaximalPairwiseDisjointOpenFamily`. -/
theorem IsMaximalPairwiseDisjointOpenFamily.eq_of_subset {𝒜 ℬ : Set (Set X)}
    (h𝒜 : IsMaximalPairwiseDisjointOpenFamily 𝒜) (hℬ : IsPairwiseDisjointOpenFamily ℬ)
    (hsub : 𝒜 ⊆ ℬ) : ℬ = 𝒜 :=
  Subset.antisymm (h𝒜.2 ℬ hℬ hsub) hsub

/-- A pairwise disjoint open family is maximal if and only if its union is dense in $X$. -/
theorem isMaximalPairwiseDisjointOpenFamily_iff_dense {𝒜 : Set (Set X)} :
    IsMaximalPairwiseDisjointOpenFamily 𝒜 ↔ IsPairwiseDisjointOpenFamily 𝒜 ∧ Dense (⋃₀ 𝒜) := by
  refine ⟨fun ⟨h𝒜, hmax⟩ ↦ ⟨h𝒜, dense_iff_inter_open.mpr fun U hU hUne ↦ ?_⟩,
    fun ⟨h𝒜, hdense⟩ ↦ ⟨h𝒜, fun ℬ hℬ hsub B hB ↦ ?_⟩⟩
  · by_contra hdisj
    have hdisj' : Disjoint U (⋃₀ 𝒜) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hdisj)
    have hUnot : U ∉ 𝒜 := fun hU𝒜 ↦ by
      obtain ⟨x, hxU⟩ := hUne
      exact hdisj ⟨x, hxU, mem_sUnion.mpr ⟨U, hU𝒜, hxU⟩⟩
    have hℬ : IsPairwiseDisjointOpenFamily (insert U 𝒜) :=
      ⟨by rintro B (rfl | hB); exacts [⟨hU, hUne⟩, h𝒜.1 B hB],
       by rintro B₁ (rfl | h₁) B₂ (rfl | h₂) hne
          · exact (hne rfl).elim
          · exact hdisj'.mono_right (subset_sUnion_of_mem h₂)
          · exact (hdisj'.mono_right (subset_sUnion_of_mem h₁)).symm
          · exact h𝒜.2 h₁ h₂ hne⟩
    exact hUnot (hmax (insert U 𝒜) hℬ (subset_insert U 𝒜) (mem_insert U 𝒜))
  · obtain ⟨x, hxB, hxU⟩ := dense_iff_inter_open.mp hdense B (hℬ.isOpen hB) (hℬ.nonempty hB)
    obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp hxU
    have hBA : B = A := by_contra fun hne ↦
      (hℬ.pairwiseDisjoint hB (hsub hA𝒜) hne).le_bot ⟨hxB, hxA⟩
    exact hBA ▸ hA𝒜

/-- The union of any maximal pairwise disjoint open family is dense in $X$. -/
theorem IsMaximalPairwiseDisjointOpenFamily.dense_sUnion {𝒜 : Set (Set X)}
    (h𝒜 : IsMaximalPairwiseDisjointOpenFamily 𝒜) : Dense (⋃₀ 𝒜) :=
  (isMaximalPairwiseDisjointOpenFamily_iff_dense.mp h𝒜).2

/-- Every family $\mathcal{U}$ of open subsets of $X$ whose union is dense in $X$ admits a maximal
pairwise disjoint open family $\mathcal{A}$ refining $\mathcal{U}$. -/
theorem exists_isMaximalPairwiseDisjointOpenFamily_refinement {𝒰 : Set (Set X)}
    (hopen : ∀ U ∈ 𝒰, IsOpen U) (hdense : Dense (⋃₀ 𝒰)) :
    ∃ (𝒜 : Set (Set X)), IsMaximalPairwiseDisjointOpenFamily 𝒜 ∧ ∀ A ∈ 𝒜, ∃ U ∈ 𝒰, A ⊆ U := by
  let S : Set (Set (Set X)) :=
    {𝒜 | IsPairwiseDisjointOpenFamily 𝒜 ∧ ∀ A ∈ 𝒜, ∃ U ∈ 𝒰, A ⊆ U}
  obtain ⟨𝒜, hmax⟩ := zorn_subset S fun c hcs hc ↦ by
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro A ⟨ℬ, hℬc, hAℬ⟩
      exact (hcs hℬc).1.1 A hAℬ
    · rintro A₁ ⟨ℬ₁, h₁c, hA₁⟩ A₂ ⟨ℬ₂, h₂c, hA₂⟩ hne
      rcases eq_or_ne ℬ₁ ℬ₂ with rfl | hℬne
      · exact (hcs h₁c).1.2 hA₁ hA₂ hne
      · rcases hc h₁c h₂c hℬne with h₁₂ | h₂₁
        · exact (hcs h₂c).1.2 (h₁₂ hA₁) hA₂ hne
        · exact (hcs h₁c).1.2 hA₁ (h₂₁ hA₂) hne
    · rintro A ⟨ℬ, hℬc, hAℬ⟩
      exact (hcs hℬc).2 A hAℬ
  refine ⟨𝒜, isMaximalPairwiseDisjointOpenFamily_iff_dense.mpr ⟨hmax.prop.1, ?_⟩, hmax.prop.2⟩
  refine dense_iff_inter_open.mpr fun V hV hVne ↦ ?_
  by_contra hdisj
  have hdisj' : Disjoint V (⋃₀ 𝒜) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hdisj)
  obtain ⟨x, hxV, hx𝒰⟩ := dense_iff_inter_open.mp hdense V hV hVne
  obtain ⟨U, hU𝒰, hxU⟩ := mem_sUnion.mp hx𝒰
  let W : Set X := V ∩ U
  have hWdisj : Disjoint W (⋃₀ 𝒜) := hdisj'.mono_left inter_subset_left
  have hWnot : W ∉ 𝒜 := fun hW𝒜 ↦ hWdisj.le_bot ⟨⟨hxV, hxU⟩, mem_sUnion.mpr ⟨W, hW𝒜, hxV, hxU⟩⟩
  have hinsert : insert W 𝒜 ∈ S :=
    ⟨⟨by rintro B (rfl | hB); exacts [⟨hV.inter (hopen U hU𝒰), ⟨x, hxV, hxU⟩⟩, hmax.prop.1.1 B hB],
      by rintro B₁ (rfl | h₁) B₂ (rfl | h₂) hne
         · exact (hne rfl).elim
         · exact hWdisj.mono_right (subset_sUnion_of_mem h₂)
         · exact (hWdisj.mono_right (subset_sUnion_of_mem h₁)).symm
         · exact hmax.prop.1.2 h₁ h₂ hne⟩,
     by rintro B (rfl | hB); exacts [⟨U, hU𝒰, inter_subset_right⟩, hmax.prop.2 B hB]⟩
  exact hWnot (hmax.le_of_ge hinsert (subset_insert W 𝒜) (mem_insert W 𝒜))

/-- Every open cover $\mathcal{U}$ of $X$ admits a maximal pairwise disjoint open family refining
$\mathcal{U}$. -/
theorem exists_isMaximalPairwiseDisjointOpenFamily_refinement_of_isOpenCover {𝒰 : Set (Set X)}
    (h𝒰 : Topology.IsOpenCover 𝒰) :
    ∃ (𝒜 : Set (Set X)), IsMaximalPairwiseDisjointOpenFamily 𝒜 ∧ ∀ A ∈ 𝒜, ∃ U ∈ 𝒰, A ⊆ U :=
  exists_isMaximalPairwiseDisjointOpenFamily_refinement (fun _ hU ↦ h𝒰.isOpen hU)
    (h𝒰.sUnion_eq_univ.symm ▸ dense_univ)

end SelectiveCCCDefs

/-- A topological space $X$ is **selectively ccc** if for every sequence
$(\mathcal{A}_n)_{n \in \mathbb{N}}$ of maximal pairwise disjoint open families in $X$, there
exists a selection $(A_n \in \mathcal{A}_n)_{n \in \mathbb{N}}$ whose union has closure $X$. -/
def IsSelectivelyCCC (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) →
    ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ closure (⋃ n, A n) = Set.univ

/-- Definitional equality unfolding `IsSelectivelyCCC`. -/
theorem isSelectivelyCCC_def (X : Type*) [TopologicalSpace X] :
    IsSelectivelyCCC X = (∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) →
      ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ closure (⋃ n, A n) = Set.univ) := rfl

/-- Logical characterization of `IsSelectivelyCCC`. -/
@[simp, grind =]
theorem isSelectivelyCCC_iff {X : Type*} [TopologicalSpace X] :
    IsSelectivelyCCC X ↔ ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) →
      ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ closure (⋃ n, A n) = Set.univ := Iff.rfl

/-- Selection projection for `IsSelectivelyCCC`. -/
theorem IsSelectivelyCCC.exists_selection_closure_eq_univ {X : Type*} [TopologicalSpace X]
    (h : IsSelectivelyCCC X) {𝒜 : ℕ → Set (Set X)}
    (h𝒜 : ∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) :
    ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ closure (⋃ n, A n) = Set.univ := h 𝒜 h𝒜

/-- A topological space $X$ is **selectively $k$-star-ccc** if for every open cover $\mathcal{U}$
of $X$ and every sequence $(\mathcal{A}_n)_{n \in \mathbb{N}}$ of maximal pairwise disjoint open
families in $X$, there exists $(A_n \in \mathcal{A}_n)_{n \in \mathbb{N}}$ such that
$\mathrm{st}^k(\bigcup_n A_n, \mathcal{U}) = X$. -/
def IsSelectivelyStarCCC (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
    ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) →
      ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ iteratedStar k (⋃ n, A n) 𝒰 = Set.univ

/-- Definitional equality unfolding `IsSelectivelyStarCCC`. -/
theorem isSelectivelyStarCCC_def (k : ℕ) (X : Type*) [TopologicalSpace X] :
    IsSelectivelyStarCCC k X = (∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) →
        ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ iteratedStar k (⋃ n, A n) 𝒰 = Set.univ) := rfl

/-- Logical characterization of `IsSelectivelyStarCCC`. -/
@[simp, grind =]
theorem isSelectivelyStarCCC_iff {k : ℕ} {X : Type*} [TopologicalSpace X] :
    IsSelectivelyStarCCC k X ↔ ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) →
        ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ iteratedStar k (⋃ n, A n) 𝒰 = Set.univ := Iff.rfl

/-- Selection projection for `IsSelectivelyStarCCC`. -/
theorem IsSelectivelyStarCCC.exists_selection_iteratedStar_eq_univ {X : Type*}
    [TopologicalSpace X] {k : ℕ} (h : IsSelectivelyStarCCC k X) {𝒰 : Set (Set X)}
    (h𝒰 : Topology.IsOpenCover 𝒰) {𝒜 : ℕ → Set (Set X)}
    (h𝒜 : ∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) :
    ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ iteratedStar k (⋃ n, A n) 𝒰 = Set.univ := h 𝒰 h𝒰 𝒜 h𝒜

/-- A topological space $X$ is **selectively $\omega$-star-ccc** if for every open cover
$\mathcal{U}$ of $X$ and every sequence $(\mathcal{A}_n)_{n \in \mathbb{N}}$ of maximal pairwise
disjoint open families in $X$, there exist $(A_n \in \mathcal{A}_n)_{n \in \mathbb{N}}$ and
$k > 0$ such that $\mathrm{st}^k(\bigcup_n A_n, \mathcal{U}) = X$. -/
def IsSelectivelyOmegaStarCCC (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
    ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) →
      ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ ∃ k > 0, iteratedStar k (⋃ n, A n) 𝒰 = Set.univ

/-- Definitional equality unfolding `IsSelectivelyOmegaStarCCC`. -/
theorem isSelectivelyOmegaStarCCC_def (X : Type*) [TopologicalSpace X] :
    IsSelectivelyOmegaStarCCC X = (∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) →
        ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ ∃ k > 0, iteratedStar k (⋃ n, A n) 𝒰 = Set.univ) :=
  rfl

/-- Logical characterization of `IsSelectivelyOmegaStarCCC`. -/
@[simp, grind =]
theorem isSelectivelyOmegaStarCCC_iff {X : Type*} [TopologicalSpace X] :
    IsSelectivelyOmegaStarCCC X ↔ ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) →
        ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ ∃ k > 0, iteratedStar k (⋃ n, A n) 𝒰 = Set.univ :=
  Iff.rfl

/-- Selection projection for `IsSelectivelyOmegaStarCCC`. -/
theorem IsSelectivelyOmegaStarCCC.exists_selection_pos_iteratedStar_eq_univ {X : Type*}
    [TopologicalSpace X] (h : IsSelectivelyOmegaStarCCC X) {𝒰 : Set (Set X)}
    (h𝒰 : Topology.IsOpenCover 𝒰) {𝒜 : ℕ → Set (Set X)}
    (h𝒜 : ∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) :
    ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ ∃ k > 0, iteratedStar k (⋃ n, A n) 𝒰 = Set.univ :=
  h 𝒰 h𝒰 𝒜 h𝒜

/-! ### Elementary hierarchy implications -/

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- A topological space $X$ is $0$-star-Lindelöf if and only if $X$ is a Lindelöf space. -/
theorem isStarLindelof_zero_iff_lindelofSpace : IsStarLindelof 0 X ↔ LindelofSpace X := by
  rw [isStarLindelof_iff, ← isLindelof_univ_iff]
  refine ⟨fun h ↦ isLindelof_of_countable_subcover fun U hUo hsU ↦ ?_, fun h 𝒰 h𝒰 ↦ ?_⟩
  · have h𝒰 : Topology.IsOpenCover (Set.range U) := Topology.isOpenCover_iff.mpr
      ⟨by rintro _ ⟨i, rfl⟩; exact hUo i, by rw [sUnion_range]; exact eq_univ_of_univ_subset hsU⟩
    obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := h (Set.range U) h𝒰
    rw [iteratedStar_zero] at hcov
    have : Countable 𝒰' := h𝒰'cnt.to_subtype
    choose idx hidx using fun V : 𝒰' ↦ h𝒰'sub V.2
    refine ⟨Set.range idx, countable_range idx, fun x _ ↦ ?_⟩
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
    exact mem_iUnion₂.mpr ⟨idx ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩, (hidx ⟨V, hV⟩).symm ▸ hxV⟩
  · obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ :=
      h.elim_countable_subcover_image (b := 𝒰) (c := id) (fun _ hU ↦ h𝒰.isOpen hU)
        (by simpa [← sUnion_eq_biUnion] using h𝒰.sUnion_eq_univ.symm.subset)
    exact ⟨𝒰', h𝒰'sub, h𝒰'cnt, by
      rw [iteratedStar_zero, sUnion_eq_biUnion]; exact eq_univ_of_univ_subset hcov⟩

/-- Every $k$-SL space is $(k + 1)$-SSL. -/
theorem IsStarLindelof.isStronglyStarLindelof_succ {k : ℕ} (h : IsStarLindelof k X) :
    IsStronglyStarLindelof (k + 1) X := fun 𝒰 h𝒰 ↦ by
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := h 𝒰 h𝒰
  let 𝒱 : Set (Set X) := {U ∈ 𝒰' | U.Nonempty}
  have h𝒱cnt : 𝒱.Countable := h𝒰'cnt.mono fun _ hU ↦ hU.1
  have : Countable 𝒱 := h𝒱cnt.to_subtype
  choose pt hpt using fun U : 𝒱 ↦ U.2.2
  have hsub : ⋃₀ 𝒰' ⊆ Topology.starOf (Set.range pt) 𝒰 := fun x hx ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    let u : 𝒱 := ⟨U, hU, x, hxU⟩
    exact Topology.mem_starOf.mpr ⟨U, h𝒰'sub hU, ⟨pt u, hpt u, ⟨u, rfl⟩⟩, hxU⟩
  refine ⟨Set.range pt, countable_range pt, ?_⟩
  rw [iteratedStar_succ']
  exact eq_univ_of_univ_subset (hcov ▸ iteratedStar_mono_left hsub 𝒰)

/-- Every Lindelöf space is strongly $1$-star-Lindelöf. -/
theorem isStronglyStarLindelof_one_of_lindelofSpace [LindelofSpace X] :
    IsStronglyStarLindelof 1 X :=
  (isStarLindelof_zero_iff_lindelofSpace.mpr inferInstance).isStronglyStarLindelof_succ

/-- Every strongly $k$-star-Lindelöf space is $k$-star-Lindelöf. -/
theorem IsStronglyStarLindelof.isStarLindelof {k : ℕ} (h : IsStronglyStarLindelof k X) :
    IsStarLindelof k X := fun 𝒰 h𝒰 ↦ by
  obtain ⟨A, hAcnt, hcov⟩ := h 𝒰 h𝒰
  have : Countable A := hAcnt.to_subtype
  choose U hU_mem hxU using fun a : A ↦ h𝒰.exists_mem a.1
  have hA_sub : A ⊆ ⋃₀ Set.range U := fun x hx ↦
    mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxU ⟨x, hx⟩⟩
  exact ⟨Set.range U, range_subset_iff.mpr hU_mem, countable_range U,
    eq_univ_of_univ_subset (hcov ▸ iteratedStar_mono_left hA_sub 𝒰)⟩

/-- Every Lindelöf space is weakly Lindelöf. -/
theorem isWeaklyLindelof_of_lindelofSpace [LindelofSpace X] : IsWeaklyLindelof X := fun 𝒰 h𝒰 ↦ by
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ :=
    (isStarLindelof_zero_iff_lindelofSpace.mpr inferInstance) 𝒰 h𝒰
  exact ⟨𝒰', h𝒰'sub, h𝒰'cnt, by rw [iteratedStar_zero] at hcov; rw [hcov, closure_univ]⟩

/-- Every weakly Lindelöf space is $1$-star-Lindelöf. -/
theorem IsWeaklyLindelof.isStarLindelof_one (h : IsWeaklyLindelof X) : IsStarLindelof 1 X :=
  fun 𝒰 h𝒰 ↦ by
    obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcl⟩ := h 𝒰 h𝒰
    refine ⟨𝒰', h𝒰'sub, h𝒰'cnt, ?_⟩
    rw [iteratedStar_one, ← starOf_closure_eq (fun _ hU ↦ h𝒰.isOpen hU), hcl,
      starOf_univ_eq_univ h𝒰.sUnion_eq_univ]

/-- Every $k$-star-Lindelöf space is weakly $k$-star-Lindelöf. -/
theorem IsStarLindelof.isWeaklyStarLindelof {k : ℕ} (h : IsStarLindelof k X) :
    IsWeaklyStarLindelof k X := fun 𝒰 h𝒰 ↦
  let ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := h 𝒰 h𝒰
  ⟨𝒰', h𝒰'sub, h𝒰'cnt, by rw [hcov, closure_univ]⟩

/-- Every strongly $k$-star-Lindelöf space is weakly strongly $k$-star-Lindelöf. -/
theorem IsStronglyStarLindelof.isWeaklyStronglyStarLindelof {k : ℕ}
    (h : IsStronglyStarLindelof k X) : IsWeaklyStronglyStarLindelof k X := fun 𝒰 h𝒰 ↦
  let ⟨A, hAcnt, hcov⟩ := h 𝒰 h𝒰
  ⟨A, hAcnt, by rw [hcov, closure_univ]⟩

/-- Every weakly strongly $k$-star-Lindelöf space is weakly $k$-star-Lindelöf. -/
theorem IsWeaklyStronglyStarLindelof.isWeaklyStarLindelof {k : ℕ}
    (h : IsWeaklyStronglyStarLindelof k X) : IsWeaklyStarLindelof k X := fun 𝒰 h𝒰 ↦ by
  obtain ⟨A, hAcnt, hcl⟩ := h 𝒰 h𝒰
  have : Countable A := hAcnt.to_subtype
  choose U hU_mem hxU using fun a : A ↦ h𝒰.exists_mem a.1
  have hA_sub : A ⊆ ⋃₀ Set.range U := fun x hx ↦
    mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxU ⟨x, hx⟩⟩
  exact ⟨Set.range U, range_subset_iff.mpr hU_mem, countable_range U,
    eq_univ_of_univ_subset (hcl ▸ closure_mono (iteratedStar_mono_left hA_sub 𝒰))⟩

/-- If every open cover $\mathcal{U}$ of $X$ admits a Lindelöf subset $A \subseteq X$ with
$\mathrm{St}(A, \mathcal{U}) = X$ (the stronger star-Lindelöf notion of Xuan and Song), then $X$ is
$1$-star-Lindelöf (`IsStarLindelof 1 X`). -/
theorem isStarLindelof_one_of_exists_isLindelof_starOf
    (h : ∀ 𝒰 : Set (Set X), Topology.IsOpenCover 𝒰 →
      ∃ A : Set X, IsLindelof A ∧ Topology.starOf A 𝒰 = Set.univ) :
    IsStarLindelof 1 X := by
  intro 𝒰 h𝒰
  obtain ⟨A, hAL, hcov⟩ := h 𝒰 h𝒰
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hA_sub⟩ :=
    hAL.elim_countable_subcover_image (b := 𝒰) (c := id) (fun _ hU ↦ h𝒰.isOpen hU)
      (by simpa [← sUnion_eq_biUnion] using (subset_univ A).trans h𝒰.sUnion_eq_univ.symm.subset)
  have hA_sUnion : A ⊆ ⋃₀ 𝒰' := by simpa [← sUnion_eq_biUnion] using hA_sub
  exact ⟨𝒰', h𝒰'sub, h𝒰'cnt, eq_univ_of_univ_subset (hcov ▸ Topology.starOf_mono_left hA_sUnion 𝒰)⟩

/-- Every weakly $k$-star-Lindelöf space is weakly strongly $(k + 1)$-star-Lindelöf. -/
theorem IsWeaklyStarLindelof.isWeaklyStronglyStarLindelof_succ {k : ℕ}
    (h : IsWeaklyStarLindelof k X) : IsWeaklyStronglyStarLindelof (k + 1) X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcl⟩ := h 𝒰 h𝒰
  let 𝒱 : Set (Set X) := {U ∈ 𝒰' | U.Nonempty}
  have h𝒱cnt : 𝒱.Countable := h𝒰'cnt.mono fun _ hU ↦ hU.1
  have : Countable 𝒱 := h𝒱cnt.to_subtype
  choose pt hpt using fun U : 𝒱 ↦ U.2.2
  have hsub : ⋃₀ 𝒰' ⊆ Topology.starOf (Set.range pt) 𝒰 := fun x hx ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    let u : 𝒱 := ⟨U, hU, x, hxU⟩
    exact Topology.mem_starOf.mpr ⟨U, h𝒰'sub hU, ⟨pt u, hpt u, ⟨u, rfl⟩⟩, hxU⟩
  refine ⟨Set.range pt, countable_range pt, ?_⟩
  rw [iteratedStar_succ']
  exact eq_univ_of_univ_subset (hcl ▸ closure_mono (iteratedStar_mono_left hsub 𝒰))

/-- Every weakly $k$-star-Lindelöf space is $(k + 1)$-star-Lindelöf. -/
theorem IsWeaklyStarLindelof.isStarLindelof_succ {k : ℕ} (h : IsWeaklyStarLindelof k X) :
    IsStarLindelof (k + 1) X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcl⟩ := h 𝒰 h𝒰
  refine ⟨𝒰', h𝒰'sub, h𝒰'cnt, ?_⟩
  rw [iteratedStar_succ, ← starOf_closure_eq (fun _ hU ↦ h𝒰.isOpen hU), hcl,
    starOf_univ_eq_univ h𝒰.sUnion_eq_univ]

/-- Every weakly strongly $k$-star-Lindelöf space is strongly $(k + 1)$-star-Lindelöf. -/
theorem IsWeaklyStronglyStarLindelof.isStronglyStarLindelof_succ {k : ℕ}
    (h : IsWeaklyStronglyStarLindelof k X) : IsStronglyStarLindelof (k + 1) X := by
  intro 𝒰 h𝒰
  obtain ⟨A, hAcnt, hcl⟩ := h 𝒰 h𝒰
  refine ⟨A, hAcnt, ?_⟩
  rw [iteratedStar_succ, ← starOf_closure_eq (fun _ hU ↦ h𝒰.isOpen hU), hcl,
    starOf_univ_eq_univ h𝒰.sUnion_eq_univ]

/-- Upward index monotonicity for `IsStarLindelof`. -/
theorem IsStarLindelof.mono {k m : ℕ} (hkm : k ≤ m) (h : IsStarLindelof k X) :
    IsStarLindelof m X := fun 𝒰 h𝒰 ↦
  let ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := h 𝒰 h𝒰
  ⟨𝒰', h𝒰'sub, h𝒰'cnt,
    eq_univ_of_univ_subset (hcov ▸ iteratedStar_mono_step h𝒰.sUnion_eq_univ hkm)⟩

/-- Upward index monotonicity for `IsStronglyStarLindelof`. -/
theorem IsStronglyStarLindelof.mono {k m : ℕ} (hkm : k ≤ m) (h : IsStronglyStarLindelof k X) :
    IsStronglyStarLindelof m X := fun 𝒰 h𝒰 ↦
  let ⟨A, hAcnt, hcov⟩ := h 𝒰 h𝒰
  ⟨A, hAcnt, eq_univ_of_univ_subset (hcov ▸ iteratedStar_mono_step h𝒰.sUnion_eq_univ hkm)⟩

/-- Upward index monotonicity for `IsWeaklyStarLindelof`. -/
theorem IsWeaklyStarLindelof.mono {k m : ℕ} (hkm : k ≤ m) (h : IsWeaklyStarLindelof k X) :
    IsWeaklyStarLindelof m X := fun 𝒰 h𝒰 ↦
  let ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcl⟩ := h 𝒰 h𝒰
  ⟨𝒰', h𝒰'sub, h𝒰'cnt,
    eq_univ_of_univ_subset (hcl ▸ closure_mono (iteratedStar_mono_step h𝒰.sUnion_eq_univ hkm))⟩

/-- Upward index monotonicity for `IsWeaklyStronglyStarLindelof`. -/
theorem IsWeaklyStronglyStarLindelof.mono {k m : ℕ} (hkm : k ≤ m)
    (h : IsWeaklyStronglyStarLindelof k X) : IsWeaklyStronglyStarLindelof m X := fun 𝒰 h𝒰 ↦
  let ⟨A, hAcnt, hcl⟩ := h 𝒰 h𝒰
  ⟨A, hAcnt,
    eq_univ_of_univ_subset (hcl ▸ closure_mono (iteratedStar_mono_step h𝒰.sUnion_eq_univ hkm))⟩

/-- For $k > 0$, every $k$-star-Lindelöf space is $\omega$-star-Lindelöf. -/
theorem IsStarLindelof.isOmegaStarLindelof {k : ℕ} (hk : 0 < k) (h : IsStarLindelof k X) :
    IsOmegaStarLindelof X :=
  fun 𝒰 h𝒰 ↦ ⟨k, hk, h 𝒰 h𝒰⟩

/-- For $k > 0$, every strongly $k$-star-Lindelöf space is $\omega$-star-Lindelöf. -/
theorem IsStronglyStarLindelof.isOmegaStarLindelof {k : ℕ} (hk : 0 < k)
    (h : IsStronglyStarLindelof k X) : IsOmegaStarLindelof X :=
  h.isStarLindelof.isOmegaStarLindelof hk

/-- Every selectively ccc space is selectively $1$-star-ccc. -/
theorem IsSelectivelyCCC.isSelectivelyStarCCC_one (h : IsSelectivelyCCC X) :
    IsSelectivelyStarCCC 1 X := by
  intro 𝒰 h𝒰 𝒜 h𝒜
  obtain ⟨A, hA, hcl⟩ := h 𝒜 h𝒜
  refine ⟨A, hA, ?_⟩
  rw [iteratedStar_one, ← starOf_closure_eq (fun _ hU ↦ h𝒰.isOpen hU), hcl,
    starOf_univ_eq_univ h𝒰.sUnion_eq_univ]

/-- Every selectively ccc space is weakly Lindelöf. -/
theorem IsSelectivelyCCC.isWeaklyLindelof (h : IsSelectivelyCCC X) : IsWeaklyLindelof X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒜, h𝒜, href⟩ := exists_isMaximalPairwiseDisjointOpenFamily_refinement_of_isOpenCover h𝒰
  obtain ⟨A, hA, hcl⟩ := h (fun _ ↦ 𝒜) (fun _ ↦ h𝒜)
  choose U hU_mem hAU using fun n ↦ href (A n) (hA n)
  have hsub : ⋃ n, A n ⊆ ⋃₀ Set.range U :=
    iUnion_subset fun n x hx ↦ mem_sUnion.mpr ⟨U n, ⟨n, rfl⟩, hAU n hx⟩
  exact ⟨Set.range U, range_subset_iff.mpr hU_mem, countable_range U,
    eq_univ_of_univ_subset (hcl ▸ closure_mono hsub)⟩

/-- Upward index monotonicity for `IsSelectivelyStarCCC`. -/
theorem IsSelectivelyStarCCC.mono {k m : ℕ} (hkm : k ≤ m) (h : IsSelectivelyStarCCC k X) :
    IsSelectivelyStarCCC m X := by
  intro 𝒰 h𝒰 𝒜 h𝒜
  obtain ⟨A, hA, hcov⟩ := h 𝒰 h𝒰 𝒜 h𝒜
  exact ⟨A, hA, eq_univ_of_univ_subset (hcov ▸ iteratedStar_mono_step h𝒰.sUnion_eq_univ hkm)⟩

/-- For $k > 0$, every selectively $k$-star-ccc space is selectively $\omega$-star-ccc. -/
theorem IsSelectivelyStarCCC.isSelectivelyOmegaStarCCC {k : ℕ} (hk : 0 < k)
    (h : IsSelectivelyStarCCC k X) : IsSelectivelyOmegaStarCCC X := by
  intro 𝒰 h𝒰 𝒜 h𝒜
  obtain ⟨A, hA, hcov⟩ := h 𝒰 h𝒰 𝒜 h𝒜
  exact ⟨A, hA, k, hk, hcov⟩

/-- Every CCC space is weakly Lindelöf. -/
theorem HasCCC.isWeaklyLindelof (h : HasCCC X) : IsWeaklyLindelof X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒜, h𝒜max, href⟩ :=
    exists_isMaximalPairwiseDisjointOpenFamily_refinement_of_isOpenCover h𝒰
  have hcnt : 𝒜.Countable := h 𝒜 h𝒜max.isPairwiseDisjointOpenFamily
  have : Countable 𝒜 := hcnt.to_subtype
  choose U hU_mem hAU using fun A : 𝒜 ↦ href A.1 A.2
  have hsub : ⋃₀ 𝒜 ⊆ ⋃₀ Set.range U := fun x hx ↦ by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨U ⟨A, hA⟩, ⟨⟨A, hA⟩, rfl⟩, hAU ⟨A, hA⟩ hxA⟩
  exact ⟨Set.range U, range_subset_iff.mpr hU_mem, countable_range U,
    eq_univ_of_univ_subset (h𝒜max.dense_sUnion.closure_eq ▸ closure_mono hsub)⟩

end Hierarchy

/-! ### Homeomorphism transfer equivalences -/

section HomeomorphTransfers

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma image_symm_image_family (e : X ≃ₜ Y) (𝒜 : Set (Set X)) :
    (Set.image e.symm) '' ((Set.image e) '' 𝒜) = 𝒜 := by
  have hcomp : Set.image e.symm ∘ Set.image e = id := by funext s; ext x; simp
  rw [← image_comp, hcomp, image_id]

private lemma image_preimage_family (e : X ≃ₜ Y) (𝒱 : Set (Set Y)) :
    (Set.image e) '' ((Set.preimage e) '' 𝒱) = 𝒱 := by
  have hcomp : Set.image e ∘ Set.preimage e = id := by funext s; ext y; simp
  rw [← image_comp, hcomp, image_id]

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma sUnion_image_eq (f : X → Y) (𝒰 : Set (Set X)) :
    ⋃₀ ((Set.image f) '' 𝒰) = f '' ⋃₀ 𝒰 := by
  rw [sUnion_image, ← image_iUnion₂, sUnion_eq_biUnion]

/-- Direct image of a pairwise disjoint open family under a homeomorphism. -/
theorem IsPairwiseDisjointOpenFamily.image_homeomorph (e : X ≃ₜ Y) {𝒜 : Set (Set X)}
    (h𝒜 : IsPairwiseDisjointOpenFamily 𝒜) :
    IsPairwiseDisjointOpenFamily ((Set.image e) '' 𝒜) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨e.isOpen_image.mpr (h𝒜.isOpen hA), (h𝒜.nonempty hA).image e⟩
  · rintro _ ⟨A₁, h₁, rfl⟩ _ ⟨A₂, h₂, rfl⟩ hne
    exact disjoint_image_of_injective e.injective
      (h𝒜.pairwiseDisjoint h₁ h₂ fun h ↦ hne (congrArg (Set.image e) h))

/-- Direct image of a discrete open family under a homeomorphism. -/
theorem IsDiscreteOpenFamily.image_homeomorph (e : X ≃ₜ Y) {𝒟 : Set (Set X)}
    (h𝒟 : IsDiscreteOpenFamily 𝒟) : IsDiscreteOpenFamily ((Set.image e) '' 𝒟) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact ⟨e.isOpen_image.mpr (h𝒟.isOpen hD), (h𝒟.nonempty hD).image e⟩
  · obtain ⟨W, hW, huniq⟩ := h𝒟.exists_nhds_unique (e.symm y)
    obtain ⟨U, hUW, hUopen, hxyU⟩ := mem_nhds_iff.mp hW
    refine ⟨e '' U, (e.isOpen_image.mpr hUopen).mem_nhds ⟨e.symm y, hxyU, e.apply_symm_apply y⟩,
      ?_⟩
    rintro _ ⟨D₁, h₁, rfl⟩ _ ⟨D₂, h₂, rfl⟩ ⟨z₁, ⟨a₁, ha₁, rfl⟩, ⟨b₁, hb₁, hba₁⟩⟩
      ⟨z₂, ⟨a₂, ha₂, rfl⟩, ⟨b₂, hb₂, hba₂⟩⟩
    have hab₁ : a₁ = b₁ := e.injective hba₁.symm
    have hab₂ : a₂ = b₂ := e.injective hba₂.symm
    exact congrArg (Set.image e)
      (huniq D₁ h₁ D₂ h₂ ⟨a₁, ha₁, hUW (hab₁ ▸ hb₁)⟩ ⟨a₂, ha₂, hUW (hab₂ ▸ hb₂)⟩)

/-- Direct image of a maximal pairwise disjoint open family under a homeomorphism. -/
theorem IsMaximalPairwiseDisjointOpenFamily.image_homeomorph (e : X ≃ₜ Y) {𝒜 : Set (Set X)}
    (h𝒜 : IsMaximalPairwiseDisjointOpenFamily 𝒜) :
    IsMaximalPairwiseDisjointOpenFamily ((Set.image e) '' 𝒜) := by
  rw [isMaximalPairwiseDisjointOpenFamily_iff_dense]
  refine ⟨h𝒜.isPairwiseDisjointOpenFamily.image_homeomorph e, ?_⟩
  rw [sUnion_image_eq, dense_iff_closure_eq, ← e.image_closure, h𝒜.dense_sUnion.closure_eq,
    image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `HasCCC`. -/
theorem Homeomorph.hasCCC_iff (e : X ≃ₜ Y) : HasCCC X ↔ HasCCC Y := by
  refine ⟨fun hX 𝒜 h𝒜 ↦ ?_, fun hY 𝒜 h𝒜 ↦ ?_⟩
  · rw [← image_symm_image_family e.symm 𝒜]
    exact (hX _ (h𝒜.image_homeomorph e.symm)).image (Set.image e.symm.symm)
  · rw [← image_symm_image_family e 𝒜]
    exact (hY _ (h𝒜.image_homeomorph e)).image (Set.image e.symm)

/-- Homeomorphism invariance of `HasDCCC`. -/
theorem Homeomorph.hasDCCC_iff (e : X ≃ₜ Y) : HasDCCC X ↔ HasDCCC Y := by
  refine ⟨fun hX 𝒟 h𝒟 ↦ ?_, fun hY 𝒟 h𝒟 ↦ ?_⟩
  · rw [← image_symm_image_family e.symm 𝒟]
    exact (hX _ (h𝒟.image_homeomorph e.symm)).image (Set.image e.symm.symm)
  · rw [← image_symm_image_family e 𝒟]
    exact (hY _ (h𝒟.image_homeomorph e)).image (Set.image e.symm)

private lemma image_sub_of_preimage_sub (e : X ≃ₜ Y) {𝒰' : Set (Set X)} {𝒱 : Set (Set Y)}
    (hsub : 𝒰' ⊆ (Set.preimage e) '' 𝒱) : (Set.image e) '' 𝒰' ⊆ 𝒱 := by
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨V, hV, rfl⟩ := hsub hU
  rwa [e.image_preimage]

private lemma isStarLindelof_of_homeomorph (e : X ≃ₜ Y) {k : ℕ} (hX : IsStarLindelof k X) :
    IsStarLindelof k Y := fun 𝒱 h𝒱 ↦ by
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := hX _ (h𝒱.preimage_homeomorph e)
  refine ⟨(Set.image e) '' 𝒰', image_sub_of_preimage_sub e h𝒰'sub, h𝒰'cnt.image _, ?_⟩
  rw [sUnion_image_eq, ← image_preimage_family e 𝒱, ← iteratedStar_image_homeomorph, hcov,
    image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `IsStarLindelof`. -/
theorem Homeomorph.isStarLindelof_iff (e : X ≃ₜ Y) {k : ℕ} :
    IsStarLindelof k X ↔ IsStarLindelof k Y :=
  ⟨isStarLindelof_of_homeomorph e, isStarLindelof_of_homeomorph e.symm⟩

private lemma isStronglyStarLindelof_of_homeomorph (e : X ≃ₜ Y) {k : ℕ}
    (hX : IsStronglyStarLindelof k X) : IsStronglyStarLindelof k Y := fun 𝒱 h𝒱 ↦ by
  obtain ⟨A, hAcnt, hcov⟩ := hX _ (h𝒱.preimage_homeomorph e)
  refine ⟨e '' A, hAcnt.image e, ?_⟩
  rw [← image_preimage_family e 𝒱, ← iteratedStar_image_homeomorph, hcov,
    image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `IsStronglyStarLindelof`. -/
theorem Homeomorph.isStronglyStarLindelof_iff (e : X ≃ₜ Y) {k : ℕ} :
    IsStronglyStarLindelof k X ↔ IsStronglyStarLindelof k Y :=
  ⟨isStronglyStarLindelof_of_homeomorph e, isStronglyStarLindelof_of_homeomorph e.symm⟩

private lemma isWeaklyLindelof_of_homeomorph (e : X ≃ₜ Y) (hX : IsWeaklyLindelof X) :
    IsWeaklyLindelof Y := fun 𝒱 h𝒱 ↦ by
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcl⟩ := hX _ (h𝒱.preimage_homeomorph e)
  refine ⟨(Set.image e) '' 𝒰', image_sub_of_preimage_sub e h𝒰'sub, h𝒰'cnt.image _, ?_⟩
  rw [sUnion_image_eq, ← e.image_closure, hcl, image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `IsWeaklyLindelof`. -/
theorem Homeomorph.isWeaklyLindelof_iff (e : X ≃ₜ Y) : IsWeaklyLindelof X ↔ IsWeaklyLindelof Y :=
  ⟨isWeaklyLindelof_of_homeomorph e, isWeaklyLindelof_of_homeomorph e.symm⟩

private lemma isWeaklyStarLindelof_of_homeomorph (e : X ≃ₜ Y) {k : ℕ}
    (hX : IsWeaklyStarLindelof k X) : IsWeaklyStarLindelof k Y := fun 𝒱 h𝒱 ↦ by
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcl⟩ := hX _ (h𝒱.preimage_homeomorph e)
  refine ⟨(Set.image e) '' 𝒰', image_sub_of_preimage_sub e h𝒰'sub, h𝒰'cnt.image _, ?_⟩
  rw [sUnion_image_eq, ← image_preimage_family e 𝒱, ← iteratedStar_image_homeomorph,
    ← e.image_closure, hcl, image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `IsWeaklyStarLindelof`. -/
theorem Homeomorph.isWeaklyStarLindelof_iff (e : X ≃ₜ Y) {k : ℕ} :
    IsWeaklyStarLindelof k X ↔ IsWeaklyStarLindelof k Y :=
  ⟨isWeaklyStarLindelof_of_homeomorph e, isWeaklyStarLindelof_of_homeomorph e.symm⟩

private lemma isWeaklyStronglyStarLindelof_of_homeomorph (e : X ≃ₜ Y) {k : ℕ}
    (hX : IsWeaklyStronglyStarLindelof k X) : IsWeaklyStronglyStarLindelof k Y := fun 𝒱 h𝒱 ↦ by
  obtain ⟨A, hAcnt, hcl⟩ := hX _ (h𝒱.preimage_homeomorph e)
  refine ⟨e '' A, hAcnt.image e, ?_⟩
  rw [← image_preimage_family e 𝒱, ← iteratedStar_image_homeomorph, ← e.image_closure, hcl,
    image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `IsWeaklyStronglyStarLindelof`. -/
theorem Homeomorph.isWeaklyStronglyStarLindelof_iff (e : X ≃ₜ Y) {k : ℕ} :
    IsWeaklyStronglyStarLindelof k X ↔ IsWeaklyStronglyStarLindelof k Y :=
  ⟨isWeaklyStronglyStarLindelof_of_homeomorph e,
    isWeaklyStronglyStarLindelof_of_homeomorph e.symm⟩

private lemma isOmegaStarLindelof_of_homeomorph (e : X ≃ₜ Y) (hX : IsOmegaStarLindelof X) :
    IsOmegaStarLindelof Y := fun 𝒱 h𝒱 ↦ by
  obtain ⟨k, hk, 𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := hX _ (h𝒱.preimage_homeomorph e)
  refine ⟨k, hk, (Set.image e) '' 𝒰', image_sub_of_preimage_sub e h𝒰'sub, h𝒰'cnt.image _, ?_⟩
  rw [sUnion_image_eq, ← image_preimage_family e 𝒱, ← iteratedStar_image_homeomorph, hcov,
    image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `IsOmegaStarLindelof`. -/
theorem Homeomorph.isOmegaStarLindelof_iff (e : X ≃ₜ Y) :
    IsOmegaStarLindelof X ↔ IsOmegaStarLindelof Y :=
  ⟨isOmegaStarLindelof_of_homeomorph e, isOmegaStarLindelof_of_homeomorph e.symm⟩

private lemma mem_family_of_image_symm (e : X ≃ₜ Y) {ℬ : Set (Set Y)} {A : Set X}
    (hA : A ∈ (Set.image e.symm) '' ℬ) : e '' A ∈ ℬ := by
  obtain ⟨B, hB, rfl⟩ := hA
  have heq : e '' (e.symm '' B) = B := by ext y; simp
  rwa [heq]

private lemma isSelectivelyCCC_of_homeomorph (e : X ≃ₜ Y) (hX : IsSelectivelyCCC X) :
    IsSelectivelyCCC Y := fun 𝒜 h𝒜 ↦ by
  obtain ⟨A, hA, hcl⟩ := hX (fun n ↦ (Set.image e.symm) '' 𝒜 n)
    (fun n ↦ (h𝒜 n).image_homeomorph e.symm)
  refine ⟨fun n ↦ e '' A n, fun n ↦ mem_family_of_image_symm e (hA n), ?_⟩
  rw [← image_iUnion, ← e.image_closure, hcl, image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `IsSelectivelyCCC`. -/
theorem Homeomorph.isSelectivelyCCC_iff (e : X ≃ₜ Y) : IsSelectivelyCCC X ↔ IsSelectivelyCCC Y :=
  ⟨isSelectivelyCCC_of_homeomorph e, isSelectivelyCCC_of_homeomorph e.symm⟩

private lemma isSelectivelyStarCCC_of_homeomorph (e : X ≃ₜ Y) {k : ℕ}
    (hX : IsSelectivelyStarCCC k X) : IsSelectivelyStarCCC k Y := fun 𝒱 h𝒱 𝒜 h𝒜 ↦ by
  obtain ⟨A, hA, hcov⟩ := hX _ (h𝒱.preimage_homeomorph e)
    (fun n ↦ (Set.image e.symm) '' 𝒜 n) (fun n ↦ (h𝒜 n).image_homeomorph e.symm)
  refine ⟨fun n ↦ e '' A n, fun n ↦ mem_family_of_image_symm e (hA n), ?_⟩
  rw [← image_iUnion, ← image_preimage_family e 𝒱, ← iteratedStar_image_homeomorph, hcov,
    image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `IsSelectivelyStarCCC`. -/
theorem Homeomorph.isSelectivelyStarCCC_iff (e : X ≃ₜ Y) {k : ℕ} :
    IsSelectivelyStarCCC k X ↔ IsSelectivelyStarCCC k Y :=
  ⟨isSelectivelyStarCCC_of_homeomorph e, isSelectivelyStarCCC_of_homeomorph e.symm⟩

private lemma isSelectivelyOmegaStarCCC_of_homeomorph (e : X ≃ₜ Y)
    (hX : IsSelectivelyOmegaStarCCC X) : IsSelectivelyOmegaStarCCC Y := fun 𝒱 h𝒱 𝒜 h𝒜 ↦ by
  obtain ⟨A, hA, k, hk, hcov⟩ := hX _ (h𝒱.preimage_homeomorph e)
    (fun n ↦ (Set.image e.symm) '' 𝒜 n) (fun n ↦ (h𝒜 n).image_homeomorph e.symm)
  refine ⟨fun n ↦ e '' A n, fun n ↦ mem_family_of_image_symm e (hA n), k, hk, ?_⟩
  rw [← image_iUnion, ← image_preimage_family e 𝒱, ← iteratedStar_image_homeomorph, hcov,
    image_univ_of_surjective e.surjective]

/-- Homeomorphism invariance of `IsSelectivelyOmegaStarCCC`. -/
theorem Homeomorph.isSelectivelyOmegaStarCCC_iff (e : X ≃ₜ Y) :
    IsSelectivelyOmegaStarCCC X ↔ IsSelectivelyOmegaStarCCC Y :=
  ⟨isSelectivelyOmegaStarCCC_of_homeomorph e, isSelectivelyOmegaStarCCC_of_homeomorph e.symm⟩

end HomeomorphTransfers

/-! ### General results on selectively star-CCC spaces -/

section GeneralResults

variable {X : Type*} [TopologicalSpace X]

/-- Theorem 2.1: every selectively $k$-star-ccc space is $k$-star-Lindelöf. -/
theorem IsSelectivelyStarCCC.isStarLindelof {k : ℕ} (h : IsSelectivelyStarCCC k X) :
    IsStarLindelof k X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒜, h𝒜, href⟩ := exists_isMaximalPairwiseDisjointOpenFamily_refinement_of_isOpenCover h𝒰
  obtain ⟨A, hA, hcov⟩ := h 𝒰 h𝒰 (fun _ ↦ 𝒜) (fun _ ↦ h𝒜)
  choose U hU_mem hAU using fun n ↦ href (A n) (hA n)
  have hsub : ⋃ n, A n ⊆ ⋃₀ Set.range U :=
    iUnion_subset fun n x hx ↦ mem_sUnion.mpr ⟨U n, ⟨n, rfl⟩, hAU n hx⟩
  exact ⟨Set.range U, range_subset_iff.mpr hU_mem, countable_range U,
    eq_univ_of_univ_subset (hcov ▸ iteratedStar_mono_left hsub 𝒰)⟩

/-- Every selectively $1$-star-ccc space is $1$-star-Lindelöf. -/
theorem IsSelectivelyStarCCC.isStarLindelof_one (h : IsSelectivelyStarCCC 1 X) :
    IsStarLindelof 1 X :=
  h.isStarLindelof

private lemma exists_seq_iteratedStar_succ_eq_univ [Nonempty X] {k : ℕ} {𝒰 : Set (Set X)}
    (h𝒰 : Topology.IsOpenCover 𝒰) {𝒰' : Set (Set X)} (h𝒰'sub : 𝒰' ⊆ 𝒰)
    (h𝒰'cnt : 𝒰'.Countable) (hcov : iteratedStar k (⋃₀ 𝒰') 𝒰 = Set.univ)
    {𝒜 : ℕ → Set (Set X)} (h𝒜 : ∀ n, IsMaximalPairwiseDisjointOpenFamily (𝒜 n)) :
    ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ iteratedStar (k + 1) (⋃ n, A n) 𝒰 = Set.univ := by
  let 𝒱 : Set (Set X) := {U ∈ 𝒰' | U.Nonempty}
  have hsUnion_eq : ⋃₀ 𝒱 = ⋃₀ 𝒰' := by
    refine Subset.antisymm (sUnion_mono fun _ hU ↦ hU.1) fun x hx ↦ ?_
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨U, ⟨hU, ⟨x, hxU⟩⟩, hxU⟩
  have h𝒱cnt : 𝒱.Countable := h𝒰'cnt.mono fun _ hU ↦ hU.1
  have h𝒱ne : 𝒱.Nonempty := by
    by_contra h𝒱emp
    have hemp : ⋃₀ 𝒰' = ∅ := by
      rw [← hsUnion_eq, not_nonempty_iff_eq_empty.mp h𝒱emp, sUnion_empty]
    have huniv_emp : (Set.univ : Set X) = ∅ := by
      rw [← hcov, hemp, iteratedStar_empty]
    exact univ_nonempty.ne_empty huniv_emp
  obtain ⟨U, hU_range⟩ := h𝒱cnt.exists_eq_range h𝒱ne
  have hU_mem_𝒱 : ∀ n, U n ∈ 𝒱 := fun n ↦ hU_range ▸ mem_range_self n
  have hpick : ∀ n, ∃ A ∈ 𝒜 n, (U n ∩ A).Nonempty := fun n ↦ by
    obtain ⟨x, hxU, hx𝒜⟩ := dense_iff_inter_open.mp (h𝒜 n).dense_sUnion (U n)
      (h𝒰.isOpen (h𝒰'sub (hU_mem_𝒱 n).1)) (hU_mem_𝒱 n).2
    obtain ⟨A, hA_mem, hxA⟩ := mem_sUnion.mp hx𝒜
    exact ⟨A, hA_mem, ⟨x, hxU, hxA⟩⟩
  choose A hA_mem hUA using hpick
  refine ⟨A, hA_mem, ?_⟩
  have hsub : ⋃₀ 𝒰' ⊆ Topology.starOf (⋃ m, A m) 𝒰 := by
    rw [← hsUnion_eq, hU_range, sUnion_range]
    exact iUnion_subset fun n x hxU ↦ Topology.mem_starOf.mpr
      ⟨U n, h𝒰'sub (hU_mem_𝒱 n).1,
        (hUA n).mono (inter_subset_inter_right _ (subset_iUnion A n)), hxU⟩
  rw [iteratedStar_succ']
  exact eq_univ_of_univ_subset (hcov ▸ iteratedStar_mono_left hsub 𝒰)

/-- Every nonempty $k$-star-Lindelöf space is selectively $(k + 1)$-star-ccc. -/
theorem IsStarLindelof.isSelectivelyStarCCC_succ [Nonempty X] {k : ℕ} (h : IsStarLindelof k X) :
    IsSelectivelyStarCCC (k + 1) X := by
  intro 𝒰 h𝒰 𝒜 h𝒜
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := h 𝒰 h𝒰
  exact exists_seq_iteratedStar_succ_eq_univ h𝒰 h𝒰'sub h𝒰'cnt hcov h𝒜

/-- Every nonempty $1$-star-Lindelöf space is selectively $2$-star-ccc. -/
theorem IsStarLindelof.isSelectivelyStarCCC_two [Nonempty X] (h : IsStarLindelof 1 X) :
    IsSelectivelyStarCCC 2 X :=
  h.isSelectivelyStarCCC_succ

/-- Every nonempty weakly Lindelöf space is selectively $2$-star-ccc. -/
theorem IsWeaklyLindelof.isSelectivelyStarCCC_two [Nonempty X] (h : IsWeaklyLindelof X) :
    IsSelectivelyStarCCC 2 X :=
  h.isStarLindelof_one.isSelectivelyStarCCC_two

/-- Every nonempty CCC space is selectively $2$-star-ccc. -/
theorem HasCCC.isSelectivelyStarCCC_two [Nonempty X] (h : HasCCC X) :
    IsSelectivelyStarCCC 2 X :=
  h.isWeaklyLindelof.isSelectivelyStarCCC_two

/-- Every nonempty second-countable space is selectively ccc. -/
theorem isSelectivelyCCC_of_secondCountableTopology [Nonempty X]
    [SecondCountableTopology X] : IsSelectivelyCCC X := by
  intro 𝒜 h𝒜
  obtain ⟨ℬ, hℬcnt, -, hbasis⟩ := TopologicalSpace.exists_countable_basis X
  let 𝒱 : Set (Set X) := {B ∈ ℬ | B.Nonempty}
  have h𝒱cnt : 𝒱.Countable := hℬcnt.mono fun _ hB ↦ hB.1
  have h𝒱ne : 𝒱.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨B, hB, hxB, -⟩ := hbasis.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨B, hB, x, hxB⟩
  obtain ⟨B, hB_range⟩ := h𝒱cnt.exists_eq_range h𝒱ne
  have hB_mem : ∀ n, B n ∈ 𝒱 := fun n ↦ hB_range ▸ mem_range_self n
  have hpick : ∀ n, ∃ A ∈ 𝒜 n, (B n ∩ A).Nonempty := fun n ↦ by
    obtain ⟨x, hxB, hx𝒜⟩ := dense_iff_inter_open.mp (h𝒜 n).dense_sUnion (B n)
      (hbasis.isOpen (hB_mem n).1) (hB_mem n).2
    obtain ⟨A, hA_mem, hxA⟩ := mem_sUnion.mp hx𝒜
    exact ⟨A, hA_mem, x, hxB, hxA⟩
  choose A hA_mem hBA using hpick
  refine ⟨A, hA_mem, dense_iff_closure_eq.mp (dense_iff_inter_open.mpr fun W hW ⟨y, hyW⟩ ↦ ?_)⟩
  obtain ⟨V, hV, hyV, hVW⟩ := hbasis.exists_subset_of_mem_open hyW hW
  have hV𝒱 : V ∈ 𝒱 := ⟨hV, y, hyV⟩
  obtain ⟨n, rfl⟩ : ∃ n, B n = V := by rwa [← mem_range, ← hB_range]
  obtain ⟨z, hzB, hzA⟩ := hBA n
  exact ⟨z, hVW hzB, mem_iUnion.mpr ⟨n, hzA⟩⟩

/-- Every selectively $\omega$-star-ccc space is $\omega$-star-Lindelöf. -/
theorem IsSelectivelyOmegaStarCCC.isOmegaStarLindelof (h : IsSelectivelyOmegaStarCCC X) :
    IsOmegaStarLindelof X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒜, h𝒜, href⟩ := exists_isMaximalPairwiseDisjointOpenFamily_refinement_of_isOpenCover h𝒰
  obtain ⟨A, hA, k, hk, hcov⟩ := h 𝒰 h𝒰 (fun _ ↦ 𝒜) (fun _ ↦ h𝒜)
  choose U hU_mem hAU using fun n ↦ href (A n) (hA n)
  have hsub : ⋃ n, A n ⊆ ⋃₀ Set.range U :=
    iUnion_subset fun n x hx ↦ mem_sUnion.mpr ⟨U n, ⟨n, rfl⟩, hAU n hx⟩
  exact ⟨k, hk, Set.range U, range_subset_iff.mpr hU_mem, countable_range U,
    eq_univ_of_univ_subset (hcov ▸ iteratedStar_mono_left hsub 𝒰)⟩

/-- Every nonempty $\omega$-star-Lindelöf space is selectively $\omega$-star-ccc. -/
theorem IsOmegaStarLindelof.isSelectivelyOmegaStarCCC [Nonempty X] (h : IsOmegaStarLindelof X) :
    IsSelectivelyOmegaStarCCC X := by
  intro 𝒰 h𝒰 𝒜 h𝒜
  obtain ⟨k, -, 𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := h 𝒰 h𝒰
  obtain ⟨A, hA, hcov'⟩ := exists_seq_iteratedStar_succ_eq_univ h𝒰 h𝒰'sub h𝒰'cnt hcov h𝒜
  exact ⟨A, hA, k + 1, Nat.succ_pos k, hcov'⟩

/-- For any nonempty topological space $X$, $X$ is selectively $\omega$-star-ccc if and only if $X$
is $\omega$-star-Lindelöf. -/
theorem isSelectivelyOmegaStarCCC_iff_isOmegaStarLindelof [Nonempty X] :
    IsSelectivelyOmegaStarCCC X ↔ IsOmegaStarLindelof X :=
  ⟨IsSelectivelyOmegaStarCCC.isOmegaStarLindelof, IsOmegaStarLindelof.isSelectivelyOmegaStarCCC⟩

/-- Every nonempty Lindelöf space is selectively $1$-star-ccc. -/
theorem isSelectivelyStarCCC_one_of_lindelofSpace [Nonempty X] [LindelofSpace X] :
    IsSelectivelyStarCCC 1 X :=
  (isStarLindelof_zero_iff_lindelofSpace.mpr inferInstance).isSelectivelyStarCCC_succ

end GeneralResults

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness: $\mathbb{R}$ with the Euclidean topology satisfies `HasCCC`. -/
theorem hasCCC_real : HasCCC ℝ :=
  hasCCC_iff_hasSuslinProperty.mpr TopologicalSpace.hasSuslinProperty_real

/-- Concrete positive witness: $\mathbb{R}$ with the Euclidean topology is selectively ccc. -/
theorem isSelectivelyCCC_real : IsSelectivelyCCC ℝ :=
  isSelectivelyCCC_of_secondCountableTopology

/-- Concrete positive witness: $\mathbb{R}$ with the Euclidean topology is selectively
$1$-star-ccc. -/
theorem isSelectivelyStarCCC_one_real : IsSelectivelyStarCCC 1 ℝ :=
  isSelectivelyStarCCC_one_of_lindelofSpace

/-- On an empty topological space, `IsSelectivelyStarCCC k X` is false because the unique maximal
pairwise disjoint nonempty open family is `∅`. -/
theorem not_isSelectivelyStarCCC_of_isEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X] (k : ℕ) :
    ¬ IsSelectivelyStarCCC k X := by
  intro h
  have h𝒰 : Topology.IsOpenCover (∅ : Set (Set X)) :=
    Topology.isOpenCover_iff.mpr ⟨fun _ hU ↦ hU.elim, eq_univ_of_forall isEmptyElim⟩
  have h𝒜 : IsMaximalPairwiseDisjointOpenFamily (∅ : Set (Set X)) :=
    ⟨⟨fun _ hA ↦ hA.elim, pairwise_empty _⟩,
      fun _ hℬ _ _ hB ↦ (hℬ.nonempty hB).elim isEmptyElim⟩
  obtain ⟨A, hA, -⟩ := h ∅ h𝒰 (fun _ ↦ ∅) (fun _ ↦ h𝒜)
  exact hA 0

/-- Sharpness of `[Nonempty X]` in Theorems 2.2, 2.5, and Corollary 2.3: the empty space `Empty`
satisfies `HasCCC`, `IsStarLindelof k` for all $k$, and `IsOmegaStarLindelof`, yet fails
`IsSelectivelyStarCCC k` for all $k$ and `IsSelectivelyOmegaStarCCC`. -/
theorem hasCCC_and_isStarLindelof_and_not_isSelectivelyStarCCC_empty :
    HasCCC Empty ∧ (∀ k, IsStarLindelof k Empty) ∧ IsOmegaStarLindelof Empty ∧
      (∀ k, ¬ IsSelectivelyStarCCC k Empty) ∧ ¬ IsSelectivelyOmegaStarCCC Empty := by
  refine ⟨fun ℬ hℬ ↦ ?_, fun _ _ _ ↦ ⟨∅, empty_subset _, countable_empty,
    eq_univ_of_forall isEmptyElim⟩, fun _ _ ↦ ⟨1, Nat.one_pos, ∅, empty_subset _, countable_empty,
    eq_univ_of_forall isEmptyElim⟩, not_isSelectivelyStarCCC_of_isEmpty, ?_⟩
  · have hemp : ℬ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hB ↦ (hℬ.nonempty hB).elim isEmptyElim
    exact hemp ▸ countable_empty
  · intro h
    have h𝒰 : Topology.IsOpenCover (∅ : Set (Set Empty)) :=
      Topology.isOpenCover_iff.mpr ⟨fun _ hU ↦ hU.elim, eq_univ_of_forall isEmptyElim⟩
    have h𝒜 : IsMaximalPairwiseDisjointOpenFamily (∅ : Set (Set Empty)) :=
      ⟨⟨fun _ hA ↦ hA.elim, pairwise_empty _⟩,
        fun _ hℬ _ _ hB ↦ (hℬ.nonempty hB).elim isEmptyElim⟩
    obtain ⟨A, hA, -⟩ := h ∅ h𝒰 (fun _ ↦ ∅) (fun _ ↦ h𝒜)
    exact hA 0

/-- No uncountable discrete topological space is $\omega$-star-Lindelöf. -/
theorem not_isOmegaStarLindelof_of_discrete_uncountable (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] (h : ¬ Countable X) : ¬ IsOmegaStarLindelof X := by
  intro hω
  let 𝒰 : Set (Set X) := Set.range fun x : X ↦ ({x} : Set X)
  have h𝒰 : Topology.IsOpenCover 𝒰 := Topology.isOpenCover_iff.mpr
    ⟨by rintro _ ⟨x, rfl⟩; exact isOpen_discrete {x},
     eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩
  have hstar_one : ∀ B : Set X, Topology.starOf B 𝒰 = B := fun B ↦ by
    ext y; simp only [Topology.mem_starOf, 𝒰, mem_range]
    exact ⟨by rintro ⟨_, ⟨x, rfl⟩, ⟨z, hz, hzB⟩, hy⟩
              rwa [mem_singleton_iff.mp hy, ← mem_singleton_iff.mp hz],
      fun hyB ↦ ⟨{y}, ⟨y, rfl⟩, ⟨y, rfl, hyB⟩, rfl⟩⟩
  have hstar : ∀ (k : ℕ) (B : Set X), iteratedStar k B 𝒰 = B := fun k B ↦ by
    induction k with | zero => rfl | succ k ih => rw [iteratedStar_succ, ih, hstar_one]
  obtain ⟨k, -, 𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := hω 𝒰 h𝒰
  rw [hstar] at hcov
  have huniv_cnt : (Set.univ : Set X).Countable := hcov ▸ h𝒰'cnt.sUnion fun U hU ↦ by
    obtain ⟨x, rfl⟩ := h𝒰'sub hU; exact countable_singleton x
  exact h (countable_univ_iff.mp huniv_cnt)

/-- No uncountable discrete topological space satisfies `HasDCCC`. -/
theorem not_hasDCCC_of_discrete_uncountable (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] (h : ¬ Countable X) : ¬ HasDCCC X := by
  intro hDCCC
  let 𝒟 : Set (Set X) := Set.range fun x : X ↦ ({x} : Set X)
  have h𝒟 : IsDiscreteOpenFamily 𝒟 :=
    ⟨by rintro _ ⟨x, rfl⟩; exact ⟨isOpen_discrete {x}, singleton_nonempty x⟩,
     fun x ↦ ⟨{x}, (isOpen_discrete {x}).mem_nhds rfl, by
       rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ ⟨z₁, hz₁, hzx₁⟩ ⟨z₂, hz₂, hzx₂⟩
       rw [(mem_singleton_iff.mp hz₁).symm.trans (mem_singleton_iff.mp hzx₁),
           (mem_singleton_iff.mp hz₂).symm.trans (mem_singleton_iff.mp hzx₂)]⟩⟩
  have hpre : (fun x : X ↦ ({x} : Set X)) ⁻¹' 𝒟 = Set.univ :=
    eq_univ_iff_forall.mpr mem_range_self
  exact h (countable_univ_iff.mp (hpre ▸ (hDCCC 𝒟 h𝒟).preimage singleton_injective))

private lemma not_countable_nat_fun_bool : ¬ Countable (ℕ → Bool) := by
  intro _
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n ↦ !(f n n)
  obtain ⟨n, hn⟩ := hf g
  have hgn := congrFun hn n
  change f n n = !(f n n) at hgn
  cases hval : f n n <;> simp [hval] at hgn

private lemma not_countable_discrete_nat_fun_bool :
    ¬ Countable (WithTopology (ℕ → Bool) ⊥) := by
  intro h
  have : Countable (ℕ → Bool) :=
    Function.Surjective.countable (f := WithTopology.ofTopology (t := (⊥ : TopologicalSpace _)))
      fun x ↦ ⟨WithTopology.toTopology ⊥ x, rfl⟩
  exact not_countable_nat_fun_bool inferInstance

/-- Concrete negative witness: `WithTopology (ℕ → Bool) ⊥` is not $\omega$-star-Lindelöf. -/
theorem not_isOmegaStarLindelof_discrete_nat_fun_bool :
    ¬ IsOmegaStarLindelof (WithTopology (ℕ → Bool) ⊥) := by
  have : DiscreteTopology (WithTopology (ℕ → Bool) ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  exact not_isOmegaStarLindelof_of_discrete_uncountable _ not_countable_discrete_nat_fun_bool

/-- Concrete negative witness: `WithTopology (ℕ → Bool) ⊥` does not satisfy `HasDCCC`. -/
theorem not_hasDCCC_discrete_nat_fun_bool :
    ¬ HasDCCC (WithTopology (ℕ → Bool) ⊥) := by
  have : DiscreteTopology (WithTopology (ℕ → Bool) ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  exact not_hasDCCC_of_discrete_uncountable _ not_countable_discrete_nat_fun_bool

/-- Concrete negative witness: `WithTopology (ℕ → Bool) ⊥` is not selectively $\omega$-star-ccc. -/
theorem not_isSelectivelyOmegaStarCCC_discrete_nat_fun_bool :
    ¬ IsSelectivelyOmegaStarCCC (WithTopology (ℕ → Bool) ⊥) := by
  have : Nonempty (WithTopology (ℕ → Bool) ⊥) :=
    ⟨WithTopology.toTopology ⊥ fun _ ↦ false⟩
  rw [isSelectivelyOmegaStarCCC_iff_isOmegaStarLindelof]
  exact not_isOmegaStarLindelof_discrete_nat_fun_bool

end Witnesses

end Papers.arxiv_2409_15726
