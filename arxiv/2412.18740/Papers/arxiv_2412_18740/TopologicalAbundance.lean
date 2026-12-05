module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory H. Colbert, "Chain Conditions and
   Optimal Elements in Generalized Union-Closed Families of Sets", arXiv:2412.18740,
   https://arxiv.org/abs/2412.18740, DOI: https://doi.org/10.1007/s11083-025-09717-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Separation.Basic
public import Papers.arxiv_2412_18740.ChainConditions
public import Papers.arxiv_2412_18740.LowDimAbundance
public import Papers.arxiv_2412_18740.SeparatingQuotient

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Topological Abundance under the Descending Chain Condition

This module formalizes Section 1 Theorem 2 (`ManuscriptOrder-3.tex:159-161`) and Section 3.6
(`ManuscriptOrder-3.tex:439-466`) of Cory H. Colbert, *Chain Conditions and Optimal Elements in
Generalized Union-Closed Families of Sets* (`arXiv:2412.18740`), working over standard Lean
axioms.

Given a topological space $(X, \tau)$, we encode its family of open sets as `opensFamily X`, prove
that nontriviality corresponds to $\tau \ne \{\emptyset\}$ (equivalently `Nonempty X`) and the
separating property corresponds to `T0Space X`, establish Arenas' characterization of
`AlexandrovDiscrete X` in terms of minimal open neighborhoods, and show that `WellFoundedLT` on
`opensFamily X` forces `AlexandrovDiscrete X`.

In the $T_0$ case, every optimal point $x$ has $\{x\} \in \tau$ and is therefore abundant; passing
to the separating quotient topology `separatingTopologicalSpace X` on `SeparatingCarrier
(opensFamily X)` yields abundance for every topological space satisfying DCC on its open sets and
$\tau \ne \{\emptyset\}$ (recovering Mehr's finite topological space theorem as a corollary).
Finally, we formalize the two Section 3.6 examples: the cofinite-ray topology
`poonenRayTopology` on `ℕ` (failing DCC and having no abundant elements) and the lower-ray
topology `lowerRayTopology` on `ℝ` (failing DCC while every real number is abundant).

## Main declarations

- `Papers.arxiv_2412_18740.opensFamily`,
  `Papers.arxiv_2412_18740.isNontrivialFamily_opensFamily_iff_ne_singleton_empty`,
  `Papers.arxiv_2412_18740.opensFamily_ne_singleton_empty_iff_nonempty`,
  `Papers.arxiv_2412_18740.isSeparatingFamily_opensFamily_iff_t0Space`: open-set family of a
  topological space, nontriviality, and equivalence between separating and `T0Space`.
- `Papers.arxiv_2412_18740.arenas_alexandrovDiscrete_iff`,
  `Papers.arxiv_2412_18740.alexandrovDiscrete_of_wellFoundedLT_opensFamily`: Arenas' minimal
  open neighborhood characterization of Alexandrov-discrete spaces and derivation from DCC.
- `Papers.arxiv_2412_18740.singleton_mem_opensFamily_of_isOptimal`,
  `Papers.arxiv_2412_18740.isAbundant_of_isOptimal_of_t0Space_of_wellFoundedLT`,
  `Papers.arxiv_2412_18740.isAbundant_of_t0Space_of_wellFoundedLT_opensFamily`,
  `Papers.arxiv_2412_18740.separatingTopologicalSpace`,
  `Papers.arxiv_2412_18740.exists_isAbundant_opensFamily_of_wellFoundedLT`,
  `Papers.arxiv_2412_18740.exists_isAbundant_opensFamily_of_wellFoundedLT_of_nonempty`:
  topological abundance under DCC via the $T_0$ separating quotient topology.
- `Papers.arxiv_2412_18740.exists_isAbundant_opensFamily_of_finite_opens`,
  `Papers.arxiv_2412_18740.exists_isAbundant_opensFamily_of_finite`: finite-space corollaries.
- `Papers.arxiv_2412_18740.poonenRayTopology`,
  `Papers.arxiv_2412_18740.not_wellFoundedLT_insert_empty_poonenRayFamily`,
  `Papers.arxiv_2412_18740.not_isAbundant_insert_empty_poonenRayFamily`: ray topology on `ℕ`
  failing DCC and abundance.
- `Papers.arxiv_2412_18740.lowerRayTopology`,
  `Papers.arxiv_2412_18740.not_wellFoundedLT_opensFamily_lowerRayTopology`,
  `Papers.arxiv_2412_18740.mk_containingSubfamily_opensFamily_lowerRayTopology`,
  `Papers.arxiv_2412_18740.mk_opensFamily_lowerRayTopology`,
  `Papers.arxiv_2412_18740.isAbundant_opensFamily_lowerRayTopology`: lower-ray topology on `ℝ`
  failing DCC in which every element is abundant.

## Source correspondence

- `ManuscriptOrder-3.tex`, Section 1, unnumbered Theorem 2
  (lines 159–161), and Section 3.6, Theorem `\label{topologicalAbundance}` (lines 439–450):
  `opensFamily`, `isNontrivialFamily_opensFamily_iff_ne_singleton_empty`,
  `opensFamily_ne_singleton_empty_iff_nonempty`, `isSeparatingFamily_opensFamily_iff_t0Space`,
  `arenas_alexandrovDiscrete_iff`, `alexandrovDiscrete_of_wellFoundedLT_opensFamily`,
  `singleton_mem_opensFamily_of_isOptimal`,
  `isAbundant_of_isOptimal_of_t0Space_of_wellFoundedLT`,
  `isAbundant_of_t0Space_of_wellFoundedLT_opensFamily`, `separatingTopologicalSpace`,
  `t0Space_separatingTopologicalSpace`, `wellFoundedLT_opensFamily_separatingTopologicalSpace`,
  `exists_isAbundant_opensFamily_of_wellFoundedLT`,
  `exists_isAbundant_opensFamily_of_wellFoundedLT_of_nonempty`.
- Section 3.6, Corollary (lines 452–460): `exists_isAbundant_opensFamily_of_finite_opens`,
  `exists_isAbundant_opensFamily_of_finite`.
- Section 3.6, Example `\label{nonDCCExamples}` (lines 462–463): `poonenRayTopology`,
  `opensFamily_poonenRayTopology`, `infinite_insert_empty_poonenRayFamily`,
  `not_wellFoundedLT_insert_empty_poonenRayFamily`,
  `insert_empty_poonenRayFamily_ne_singleton_empty`,
  `finite_containingSubfamily_insert_empty_poonenRayFamily`,
  `not_isAbundant_insert_empty_poonenRayFamily`.
- Section 3.6, final Example (lines 465–466): `lowerRayTopology`, `opensFamily_lowerRayTopology`,
  `not_wellFoundedLT_opensFamily_lowerRayTopology`,
  `mk_containingSubfamily_opensFamily_lowerRayTopology`, `mk_opensFamily_lowerRayTopology`,
  `isAbundant_opensFamily_lowerRayTopology`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2412_18740

open Set Order

section OpensFamilyAndAlexandrov

/-- The family of open sets of a topological space `(X, τ)`. -/
def opensFamily (X : Type u) [TopologicalSpace X] : Set (Set X) :=
  {U : Set X | IsOpen U}

theorem opensFamily_def (X : Type u) [TopologicalSpace X] :
    opensFamily X = {U : Set X | IsOpen U} := by
  rfl

@[simp, grind =]
theorem mem_opensFamily {X : Type u} [TopologicalSpace X] {U : Set X} :
    U ∈ opensFamily X ↔ IsOpen U := by
  rfl

/-- The union of all open sets of a topological space `X` is `Set.univ`. -/
@[simp]
theorem sUnion_opensFamily (X : Type u) [TopologicalSpace X] :
    ⋃₀ opensFamily X = Set.univ := by
  ext x
  simp only [mem_sUnion, mem_opensFamily, mem_univ, iff_true]
  exact ⟨Set.univ, isOpen_univ, mem_univ x⟩

/-- The family of open sets of any topological space is arbitrarily union-closed. -/
theorem isArbitrarilyUnionClosed_opensFamily (X : Type u) [TopologicalSpace X] :
    IsArbitrarilyUnionClosed (opensFamily X) :=
  isArbitrarilyUnionClosed_def.mpr fun _ hS _ ↦ isOpen_sUnion fun _ hU ↦ hS hU

/-- The family of open sets of any topological space is countably union-closed. -/
theorem isCountablyUnionClosed_opensFamily (X : Type u) [TopologicalSpace X] :
    IsCountablyUnionClosed (opensFamily X) :=
  (isArbitrarilyUnionClosed_opensFamily X).isCountablyUnionClosed

/-- The family of open sets of any topological space is binary union-closed. -/
theorem isUnionClosed_opensFamily (X : Type u) [TopologicalSpace X] :
    IsUnionClosed (opensFamily X) :=
  (isArbitrarilyUnionClosed_opensFamily X).isUnionClosed

/-- For any topological space `X`, `opensFamily X` is nontrivial if and only if
`opensFamily X ≠ {∅}`. -/
theorem isNontrivialFamily_opensFamily_iff_ne_singleton_empty {X : Type u} [TopologicalSpace X] :
    IsNontrivialFamily (opensFamily X) ↔ opensFamily X ≠ {∅} := by
  have hne : (opensFamily X).Nonempty := ⟨Set.univ, isOpen_univ⟩
  simpa [hne] using isNontrivialFamily_iff_nonempty_and_ne_singleton_empty (ℱ := opensFamily X)

/-- For any topological space `X`, `opensFamily X ≠ {∅}` if and only if `X` is nonempty. -/
theorem opensFamily_ne_singleton_empty_iff_nonempty {X : Type u} [TopologicalSpace X] :
    opensFamily X ≠ {∅} ↔ Nonempty X := by
  rw [← isNontrivialFamily_opensFamily_iff_ne_singleton_empty, isNontrivialFamily_iff,
    sUnion_opensFamily]
  exact ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, mem_univ x⟩⟩

/-- The open-set family `opensFamily X` is separating if and only if `X` is a `T0Space`. -/
theorem isSeparatingFamily_opensFamily_iff_t0Space {X : Type u} [TopologicalSpace X] :
    IsSeparatingFamily (opensFamily X) ↔ T0Space X := by
  rw [isSeparatingFamily_iff, sUnion_opensFamily, t0Space_iff_inseparable]
  constructor
  · intro h x y hxy
    refine h (mem_univ x) (mem_univ y) ?_
    ext U
    simp only [mem_containingSubfamily, mem_opensFamily]
    exact and_congr_right fun hU ↦ inseparable_iff_forall_isOpen.mp hxy U hU
  · intro h x _ y _ hxy
    refine h x y (inseparable_iff_forall_isOpen.mpr fun U hU ↦ ?_)
    have hmem :
        U ∈ containingSubfamily (opensFamily X) x ↔
          U ∈ containingSubfamily (opensFamily X) y := by
      rw [hxy]
    simpa [mem_containingSubfamily, hU] using hmem

/-- Arenas' characterization: a topological space `X` is `AlexandrovDiscrete` if and only if every
point `a : X` has a least open neighborhood. -/
theorem arenas_alexandrovDiscrete_iff {X : Type u} [TopologicalSpace X] :
    AlexandrovDiscrete X ↔
      ∀ a : X, ∃ U, IsOpen U ∧ a ∈ U ∧ ∀ V, IsOpen V → a ∈ V → U ⊆ V := by
  constructor
  · intro h a
    have : AlexandrovDiscrete X := h
    refine ⟨⋂₀ containingSubfamily (opensFamily X) a, ?_, ?_, fun V hV haV ↦ ?_⟩
    · exact isOpen_sInter fun U hU ↦ (mem_containingSubfamily.mp hU).1
    · exact fun U hU ↦ (mem_containingSubfamily.mp hU).2
    · exact sInter_subset_of_mem (mem_containingSubfamily.mpr ⟨hV, haV⟩)
  · intro h
    refine ⟨fun S hS ↦ isOpen_iff_forall_mem_open.mpr fun a ha ↦ ?_⟩
    obtain ⟨U, hU_open, haU, hU_least⟩ := h a
    refine ⟨U, fun x hx s hs ↦ hU_least s (hS s hs) (ha s hs) hx, hU_open, haU⟩

/-- Every topological space satisfying the descending chain condition (`WellFoundedLT`) on its
family of open sets is `AlexandrovDiscrete`. -/
theorem alexandrovDiscrete_of_wellFoundedLT_opensFamily {X : Type u} [TopologicalSpace X]
    [WellFoundedLT (opensFamily X)] : AlexandrovDiscrete X := by
  refine arenas_alexandrovDiscrete_iff.mpr fun a ↦ ?_
  have hne : (containingSubfamily (opensFamily X) a).Nonempty :=
    ⟨Set.univ, mem_containingSubfamily.mpr ⟨isOpen_univ, mem_univ a⟩⟩
  have : WellFoundedLT (containingSubfamily (opensFamily X) a) :=
    InvImage.wf (Set.inclusion containingSubfamily_subset) wellFounded_lt
  obtain ⟨U, hU_min⟩ := exists_minimal_mem_of_wellFoundedLT hne
  obtain ⟨hU_open, haU⟩ := mem_containingSubfamily.mp hU_min.prop
  refine ⟨U, hU_open, haU, fun V hV haV ↦ ?_⟩
  have hUV_mem : U ∩ V ∈ containingSubfamily (opensFamily X) a :=
    mem_containingSubfamily.mpr ⟨hU_open.inter hV, ⟨haU, haV⟩⟩
  exact (hU_min.2 hUV_mem inter_subset_left).trans inter_subset_right

end OpensFamilyAndAlexandrov

section TopologicalAbundance

/-- In a `T0Space` with `WellFoundedLT (opensFamily X)`, every optimal element `x` has open
singleton `{x}`. -/
theorem singleton_mem_opensFamily_of_isOptimal {X : Type u} [TopologicalSpace X] [T0Space X]
    [WellFoundedLT (opensFamily X)] {x : X} (hx : IsOptimal (opensFamily X) x) :
    {x} ∈ opensFamily X := by
  have : AlexandrovDiscrete X := alexandrovDiscrete_of_wellFoundedLT_opensFamily
  have hsep : IsSeparatingFamily (opensFamily X) :=
    isSeparatingFamily_opensFamily_iff_t0Space.mpr inferInstance
  have hsInter_open : ⋂₀ containingSubfamily (opensFamily X) x ∈ opensFamily X :=
    isOpen_sInter fun U hU ↦ (mem_containingSubfamily.mp hU).1
  rwa [sInter_containingSubfamily_eq_singleton_of_isOptimal hsep hx] at hsInter_open

/-- In a `T0Space` with `WellFoundedLT (opensFamily X)`, every optimal element `x` is abundant in
`opensFamily X`. -/
theorem isAbundant_of_isOptimal_of_t0Space_of_wellFoundedLT {X : Type u} [TopologicalSpace X]
    [T0Space X] [WellFoundedLT (opensFamily X)] {x : X} (hx : IsOptimal (opensFamily X) x) :
    IsAbundant (opensFamily X) x :=
  isAbundant_of_singleton_mem (isUnionClosed_opensFamily X)
    (singleton_mem_opensFamily_of_isOptimal hx)

/-- Every `T0Space` with `WellFoundedLT (opensFamily X)` and `opensFamily X ≠ {∅}` has an abundant
element of `opensFamily X`. -/
theorem isAbundant_of_t0Space_of_wellFoundedLT_opensFamily {X : Type u} [TopologicalSpace X]
    [T0Space X] [WellFoundedLT (opensFamily X)] (hne : opensFamily X ≠ {∅}) :
    ∃ x : X, IsAbundant (opensFamily X) x := by
  have hnt : IsNontrivialFamily (opensFamily X) :=
    isNontrivialFamily_opensFamily_iff_ne_singleton_empty.mpr hne
  obtain ⟨x, hx⟩ :=
    exists_isOptimal_of_wellFoundedLT (isCountablyUnionClosed_opensFamily X) hnt
  exact ⟨x, isAbundant_of_isOptimal_of_t0Space_of_wellFoundedLT hx⟩

/-- The induced topology on the separating quotient `SeparatingCarrier (opensFamily X)` whose open
sets are `separatingQuotFamily (opensFamily X)`. -/
@[instance_reducible]
def separatingTopologicalSpace (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (SeparatingCarrier (opensFamily X)) where
  IsOpen S := S ∈ separatingQuotFamily (opensFamily X)
  isOpen_univ := by
    rw [univ_mem_separatingQuotFamily_iff, sUnion_opensFamily]
    exact isOpen_univ
  isOpen_inter s t hs ht :=
    forall_inter_mem_separatingQuotFamily_iff.mpr
      (fun _ hA _ hB ↦ IsOpen.inter hA hB) hs ht
  isOpen_sUnion S hS := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [sUnion_empty]
      exact empty_mem_separatingQuotFamily_iff.mpr isOpen_empty
    · exact (isArbitrarilyUnionClosed_separatingQuotFamily_iff.mpr
        (isArbitrarilyUnionClosed_opensFamily X)).sUnion_mem hS hne

@[simp]
theorem isOpen_separatingTopologicalSpace_iff {X : Type u} [TopologicalSpace X]
    {S : Set (SeparatingCarrier (opensFamily X))} :
    @IsOpen _ (separatingTopologicalSpace X) S ↔ S ∈ separatingQuotFamily (opensFamily X) := by
  rfl

theorem opensFamily_separatingTopologicalSpace (X : Type u) [TopologicalSpace X] :
    @opensFamily _ (separatingTopologicalSpace X) = separatingQuotFamily (opensFamily X) := by
  rfl

/-- The separating quotient topology `separatingTopologicalSpace X` is `T0Space`. -/
theorem t0Space_separatingTopologicalSpace (X : Type u) [TopologicalSpace X] :
    @T0Space _ (separatingTopologicalSpace X) := by
  let _ : TopologicalSpace (SeparatingCarrier (opensFamily X)) := separatingTopologicalSpace X
  refine isSeparatingFamily_opensFamily_iff_t0Space.mp ?_
  rw [opensFamily_separatingTopologicalSpace]
  exact isSeparatingFamily_separatingQuotFamily (opensFamily X)

/-- If `(opensFamily X, ⊆)` satisfies `WellFoundedLT`, then so does the open-set family of
`separatingTopologicalSpace X`. -/
theorem wellFoundedLT_opensFamily_separatingTopologicalSpace (X : Type u) [TopologicalSpace X]
    [WellFoundedLT (opensFamily X)] :
    WellFoundedLT (@opensFamily _ (separatingTopologicalSpace X)) := by
  change WellFoundedLT (separatingQuotFamily (opensFamily X))
  exact wellFoundedLT_separatingQuotFamily_iff.mpr inferInstance

/-- Section 1 Theorem 2 / Theorem `\label{topologicalAbundance}`: every topological space `(X, τ)`
satisfying `WellFoundedLT` on its open sets and `opensFamily X ≠ {∅}` has an abundant element. -/
theorem exists_isAbundant_opensFamily_of_wellFoundedLT {X : Type u} [TopologicalSpace X]
    [WellFoundedLT (opensFamily X)] (hne : opensFamily X ≠ {∅}) :
    ∃ x : X, IsAbundant (opensFamily X) x := by
  let _ : TopologicalSpace (SeparatingCarrier (opensFamily X)) := separatingTopologicalSpace X
  have : T0Space (SeparatingCarrier (opensFamily X)) :=
    t0Space_separatingTopologicalSpace X
  have : WellFoundedLT (opensFamily (SeparatingCarrier (opensFamily X))) :=
    wellFoundedLT_opensFamily_separatingTopologicalSpace X
  have hnt : IsNontrivialFamily (opensFamily X) :=
    isNontrivialFamily_opensFamily_iff_ne_singleton_empty.mpr hne
  have hneQ : opensFamily (SeparatingCarrier (opensFamily X)) ≠ {∅} := by
    refine isNontrivialFamily_opensFamily_iff_ne_singleton_empty.mp ?_
    rw [opensFamily_separatingTopologicalSpace]
    exact isNontrivialFamily_separatingQuotFamily_iff.mpr hnt
  obtain ⟨v, hv⟩ := isAbundant_of_t0Space_of_wellFoundedLT_opensFamily hneQ
  rw [opensFamily_separatingTopologicalSpace] at hv
  exact exists_isAbundant_separatingQuotFamily_iff.mp ⟨v, hv⟩

/-- Every nonempty topological space satisfying `WellFoundedLT` on its open sets has an abundant
element. -/
theorem exists_isAbundant_opensFamily_of_wellFoundedLT_of_nonempty {X : Type u}
    [TopologicalSpace X] [Nonempty X] [WellFoundedLT (opensFamily X)] :
    ∃ x : X, IsAbundant (opensFamily X) x :=
  exists_isAbundant_opensFamily_of_wellFoundedLT
    (opensFamily_ne_singleton_empty_iff_nonempty.mpr inferInstance)

/-- Every topological space with finitely many open sets and `opensFamily X ≠ {∅}` has an abundant
element. -/
theorem exists_isAbundant_opensFamily_of_finite_opens {X : Type u} [TopologicalSpace X]
    (hfin : (opensFamily X).Finite) (hne : opensFamily X ≠ {∅}) :
    ∃ x : X, IsAbundant (opensFamily X) x := by
  have : Finite (opensFamily X) := hfin.to_subtype
  have : WellFoundedLT (opensFamily X) := Finite.to_wellFoundedLT
  exact exists_isAbundant_opensFamily_of_wellFoundedLT hne

/-- Corollary (recovering Mehr): every finite topological space `(X, τ)` with
`opensFamily X ≠ {∅}` has an abundant element. -/
theorem exists_isAbundant_opensFamily_of_finite {X : Type u} [TopologicalSpace X] [Finite X]
    (hne : opensFamily X ≠ {∅}) : ∃ x : X, IsAbundant (opensFamily X) x :=
  exists_isAbundant_opensFamily_of_finite_opens (Set.toFinite _) hne

end TopologicalAbundance

section TopologicalExamples

private lemma ray_nat_inj : Function.Injective (fun i : ℕ ↦ ({n : ℕ | i ≤ n} : Set ℕ)) := by
  intro i j hEq
  dsimp only at hEq
  have hi : j ∈ ({n : ℕ | i ≤ n} : Set ℕ) := by rw [hEq]; exact mem_ofPred.mpr le_rfl
  have hj : i ∈ ({n : ℕ | j ≤ n} : Set ℕ) := by rw [← hEq]; exact mem_ofPred.mpr le_rfl
  rw [mem_ofPred] at hi hj
  lia

/-- The cofinite-ray topology on `ℕ` whose open sets are `insert ∅ poonenRayFamily`
(`{∅} ∪ {{n : ℕ | i ≤ n} : i ∈ ℕ}`). -/
@[instance_reducible]
def poonenRayTopology : TopologicalSpace ℕ where
  IsOpen S := S ∈ insert ∅ poonenRayFamily
  isOpen_univ := by
    refine Or.inr (mem_poonenRayFamily.mpr ⟨0, ?_⟩)
    ext n
    simp
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · simp
    · rcases ht with rfl | ht
      · simp
      · obtain ⟨i, rfl⟩ := mem_poonenRayFamily.mp hs
        obtain ⟨j, rfl⟩ := mem_poonenRayFamily.mp ht
        refine Or.inr (mem_poonenRayFamily.mpr ⟨max i j, ?_⟩)
        ext n
        simp [max_le_iff]
  isOpen_sUnion S hS := by
    classical
    by_cases hne : ∃ i : ℕ, {n : ℕ | i ≤ n} ∈ S
    · let k : ℕ := Nat.find hne
      have hk_mem : {n : ℕ | k ≤ n} ∈ S := Nat.find_spec hne
      have hk_min : ∀ i : ℕ, {n : ℕ | i ≤ n} ∈ S → k ≤ i := fun i hi ↦ Nat.find_min' hne hi
      refine Or.inr (mem_poonenRayFamily.mpr ⟨k, ?_⟩)
      ext n
      simp only [mem_ofPred, mem_sUnion]
      constructor
      · intro hn
        exact ⟨{m : ℕ | k ≤ m}, hk_mem, mem_ofPred.mpr hn⟩
      · rintro ⟨A, hAS, hnA⟩
        rcases hS A hAS with rfl | hA
        · exact False.elim hnA
        · obtain ⟨i, rfl⟩ := mem_poonenRayFamily.mp hA
          exact (hk_min i hAS).trans (mem_ofPred.mp hnA)
    · refine Or.inl ?_
      ext n
      simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A hAS hnA
      rcases hS A hAS with rfl | hA
      · exact hnA
      · obtain ⟨i, rfl⟩ := mem_poonenRayFamily.mp hA
        exact hne ⟨i, hAS⟩

@[simp]
theorem isOpen_poonenRayTopology_iff {A : Set ℕ} :
    @IsOpen ℕ poonenRayTopology A ↔ A ∈ insert ∅ poonenRayFamily := by
  rfl

theorem opensFamily_poonenRayTopology :
    @opensFamily ℕ poonenRayTopology = insert ∅ poonenRayFamily := by
  rfl

/-- The open-set family `insert ∅ poonenRayFamily` of `poonenRayTopology` is infinite. -/
theorem infinite_insert_empty_poonenRayFamily :
    Infinite (insert (∅ : Set ℕ) poonenRayFamily : Set (Set ℕ)) :=
  (Set.infinite_of_injective_forall_mem ray_nat_inj fun i ↦
    Or.inr (mem_poonenRayFamily.mpr ⟨i, rfl⟩)).to_subtype

/-- The open-set family `insert ∅ poonenRayFamily` fails `WellFoundedLT`. -/
theorem not_wellFoundedLT_insert_empty_poonenRayFamily :
    ¬ WellFoundedLT (insert (∅ : Set ℕ) poonenRayFamily : Set (Set ℕ)) := by
  intro hwf
  have : WellFoundedLT poonenRayFamily :=
    InvImage.wf (Set.inclusion (Set.subset_insert (∅ : Set ℕ) poonenRayFamily)) wellFounded_lt
  exact not_wellFoundedLT_poonenRayFamily this

/-- The open-set family of `poonenRayTopology` fails `WellFoundedLT`. -/
theorem not_wellFoundedLT_opensFamily_poonenRayTopology :
    ¬ WellFoundedLT (@opensFamily ℕ poonenRayTopology) :=
  not_wellFoundedLT_insert_empty_poonenRayFamily

/-- The open-set family `insert ∅ poonenRayFamily` is distinct from `{∅}`. -/
theorem insert_empty_poonenRayFamily_ne_singleton_empty :
    insert ∅ poonenRayFamily ≠ {∅} :=
  @opensFamily_ne_singleton_empty_iff_nonempty ℕ poonenRayTopology |>.mpr inferInstance

/-- For every `m : ℕ`, `containingSubfamily (insert ∅ poonenRayFamily) m` is finite. -/
theorem finite_containingSubfamily_insert_empty_poonenRayFamily (m : ℕ) :
    (containingSubfamily (insert ∅ poonenRayFamily) m).Finite := by
  have hsub :
      containingSubfamily (insert ∅ poonenRayFamily) m ⊆
        (fun i : ℕ ↦ ({n : ℕ | i ≤ n} : Set ℕ)) '' Set.Iic m := by
    intro A hA
    obtain ⟨hA_mem, hmA⟩ := mem_containingSubfamily.mp hA
    rcases hA_mem with rfl | hA_ray
    · exact False.elim hmA
    · obtain ⟨i, rfl⟩ := mem_poonenRayFamily.mp hA_ray
      exact ⟨i, hmA, rfl⟩
  exact ((Set.finite_Iic m).image _).subset hsub

/-- No natural number `m : ℕ` is abundant in `insert ∅ poonenRayFamily`. -/
theorem not_isAbundant_insert_empty_poonenRayFamily (m : ℕ) :
    ¬ IsAbundant (insert ∅ poonenRayFamily) m := by
  intro hm
  obtain ⟨f⟩ := hm.nonempty_embedding
  have hav_inf : (avoidingSubfamily (insert ∅ poonenRayFamily) m).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ ({n : ℕ | m + 1 + k ≤ n} : Set ℕ)) ?_ ?_
    · intro k₁ k₂ hEq
      have h := ray_nat_inj hEq
      lia
    · intro k
      refine mem_avoidingSubfamily.mpr ⟨Or.inr (mem_poonenRayFamily.mpr ⟨m + 1 + k, rfl⟩), ?_⟩
      intro hm_mem
      rw [mem_ofPred] at hm_mem
      lia
  have : Finite (containingSubfamily (insert ∅ poonenRayFamily) m) :=
    (finite_containingSubfamily_insert_empty_poonenRayFamily m).to_subtype
  have : Finite (avoidingSubfamily (insert ∅ poonenRayFamily) m) :=
    Finite.of_injective f f.injective
  have : Infinite (avoidingSubfamily (insert ∅ poonenRayFamily) m) := hav_inf.to_subtype
  exact not_finite (avoidingSubfamily (insert ∅ poonenRayFamily) m)

/-- No natural number `m : ℕ` is abundant in `opensFamily` of `poonenRayTopology`. -/
theorem not_isAbundant_opensFamily_poonenRayTopology (m : ℕ) :
    ¬ IsAbundant (@opensFamily ℕ poonenRayTopology) m :=
  not_isAbundant_insert_empty_poonenRayFamily m

private lemma iio_real_injective : Function.Injective (Set.Iio : ℝ → Set ℝ) := by
  intro x y hEq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have : x ∈ Set.Iio x := hEq ▸ hxy
    exact absurd this (lt_irrefl x)
  · rfl
  · have : y ∈ Set.Iio y := hEq.symm ▸ hyx
    exact absurd this (lt_irrefl y)

private lemma iio_real_ne_univ (x : ℝ) : Set.Iio x ≠ Set.univ := by
  intro hEq
  have : x ∈ Set.Iio x := hEq ▸ mem_univ x
  exact lt_irrefl x this

private lemma iio_real_ne_empty (x : ℝ) : Set.Iio x ≠ ∅ := by
  intro hEq
  have hx : x - 1 ∈ Set.Iio x := sub_one_lt x
  rw [hEq] at hx
  exact hx

/-- The lower-ray topology on `ℝ` whose open sets are `Set.range Set.Iio ∪ {Set.univ, ∅}`. -/
@[instance_reducible]
def lowerRayTopology : TopologicalSpace ℝ where
  IsOpen U := U ∈ Set.range (Set.Iio : ℝ → Set ℝ) ∪ {Set.univ, ∅}
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter s t hs ht := by
    rcases hs with ⟨x, rfl⟩ | rfl | rfl
    · rcases ht with ⟨y, rfl⟩ | rfl | rfl
      · refine Or.inl ⟨min x y, ?_⟩
        ext z
        simp [lt_min_iff]
      · exact Or.inl ⟨x, (inter_univ _).symm⟩
      · exact Or.inr (Or.inr (inter_empty _))
    · rwa [univ_inter]
    · exact Or.inr (Or.inr (empty_inter _))
  isOpen_sUnion S hS := by
    by_cases huniv : Set.univ ∈ S
    · refine Or.inr (Or.inl ?_)
      exact Subset.antisymm (subset_univ _) (subset_sUnion_of_mem huniv)
    · let T : Set ℝ := {x : ℝ | Set.Iio x ∈ S}
      by_cases hTne : T.Nonempty
      · by_cases hBdd : BddAbove T
        · refine Or.inl ⟨sSup T, ?_⟩
          ext r
          simp only [mem_Iio, mem_sUnion]
          constructor
          · intro hr
            obtain ⟨x, hxT, hrx⟩ := (lt_csSup_iff hBdd hTne).mp hr
            exact ⟨Set.Iio x, hxT, hrx⟩
          · rintro ⟨U, hUS, hrU⟩
            rcases hS U hUS with ⟨x, rfl⟩ | hU
            · exact lt_of_lt_of_le hrU (le_csSup hBdd hUS)
            · rcases hU with rfl | rfl
              · exact False.elim (huniv hUS)
              · exact False.elim hrU
        · refine Or.inr (Or.inl ?_)
          ext r
          simp only [mem_sUnion, mem_univ, iff_true]
          obtain ⟨x, hxT, hrx⟩ := not_bddAbove_iff.mp hBdd r
          exact ⟨Set.Iio x, hxT, hrx⟩
      · refine Or.inr (Or.inr ?_)
        ext r
        simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro U hUS hrU
        rcases hS U hUS with ⟨x, rfl⟩ | hU
        · exact hTne ⟨x, hUS⟩
        · rcases hU with rfl | rfl
          · exact huniv hUS
          · exact hrU

@[simp]
theorem isOpen_lowerRayTopology_iff {U : Set ℝ} :
    @IsOpen ℝ lowerRayTopology U ↔ U ∈ Set.range (Set.Iio : ℝ → Set ℝ) ∪ {Set.univ, ∅} := by
  rfl

theorem opensFamily_lowerRayTopology :
    @opensFamily ℝ lowerRayTopology = Set.range (Set.Iio : ℝ → Set ℝ) ∪ {Set.univ, ∅} := by
  rfl

/-- The open-set family `Set.range Set.Iio ∪ {Set.univ, ∅}` fails `WellFoundedLT`. -/
theorem not_wellFoundedLT_lowerRay :
    ¬ WellFoundedLT (Set.range (Set.Iio : ℝ → Set ℝ) ∪ {Set.univ, ∅} : Set (Set ℝ)) := by
  intro hwf
  let f : ℕ → (Set.range (Set.Iio : ℝ → Set ℝ) ∪ {Set.univ, ∅} : Set (Set ℝ)) :=
    fun n ↦ ⟨Set.Iio (-(n : ℝ)), Or.inl ⟨-(n : ℝ), rfl⟩⟩
  have hf : ∀ n : ℕ, f (n + 1) < f n := by
    intro n
    change Set.Iio (-(↑(n + 1) : ℝ)) ⊂ Set.Iio (-(↑n : ℝ))
    have hlt : -(↑(n + 1) : ℝ) < -(↑n : ℝ) := by
      push_cast
      linarith
    refine ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ (mem_Iio.mp hz).trans hlt, fun hEq ↦ ?_⟩
    have hmem : -(↑(n + 1) : ℝ) ∈ Set.Iio (-(↑n : ℝ)) := hlt
    rw [← hEq, mem_Iio] at hmem
    exact lt_irrefl _ hmem
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨f, hf⟩

/-- The open-set family of `lowerRayTopology` fails `WellFoundedLT`. -/
theorem not_wellFoundedLT_opensFamily_lowerRayTopology :
    ¬ WellFoundedLT (@opensFamily ℝ lowerRayTopology) :=
  not_wellFoundedLT_lowerRay

private noncomputable def lowerRaySumEquiv :
    ℝ ⊕ Bool ≃ (@opensFamily ℝ lowerRayTopology) where
  toFun
    | Sum.inl x => ⟨Set.Iio x, Or.inl ⟨x, rfl⟩⟩
    | Sum.inr true => ⟨Set.univ, Or.inr (Or.inl rfl)⟩
    | Sum.inr false => ⟨∅, Or.inr (Or.inr rfl)⟩
  invFun U := by
    classical
    exact
      if hI : ∃ x : ℝ, Set.Iio x = U.1 then Sum.inl hI.choose
      else if U.1 = Set.univ then Sum.inr true
      else Sum.inr false
  left_inv z := by
    classical
    rcases z with x | b
    · dsimp only
      split_ifs with hI hU
      · exact congrArg Sum.inl (iio_real_injective hI.choose_spec)
      · exact False.elim (hI ⟨x, rfl⟩)
      · exact False.elim (hI ⟨x, rfl⟩)
    · cases b
      · dsimp only
        split_ifs with hI hU
        · exact False.elim (iio_real_ne_empty hI.choose hI.choose_spec)
        · exact False.elim (empty_ne_univ hU)
        · rfl
      · dsimp only
        split_ifs with hI hU
        · exact False.elim (iio_real_ne_univ hI.choose hI.choose_spec)
        · rfl
        · exact False.elim (hU rfl)
  right_inv U := by
    classical
    rcases U with ⟨U, hU⟩
    dsimp only
    split_ifs with hI hu
    · exact Subtype.ext hI.choose_spec
    · exact Subtype.ext hu.symm
    · rcases hU with ⟨x, rfl⟩ | hU'
      · exact False.elim (hI ⟨x, rfl⟩)
      · rcases hU' with rfl | rfl
        · exact False.elim (hu rfl)
        · rfl

/-- The open-set family of `lowerRayTopology` has cardinality `Cardinal.mk ℝ`. -/
theorem mk_opensFamily_lowerRayTopology :
    Cardinal.mk (@opensFamily ℝ lowerRayTopology) = Cardinal.mk ℝ := by
  simp [← lowerRaySumEquiv.cardinal_eq, Cardinal.mk_real]

/-- For every `a : ℝ`, the containing subfamily
`containingSubfamily (@opensFamily ℝ lowerRayTopology) a` has cardinality `Cardinal.mk ℝ`. -/
theorem mk_containingSubfamily_opensFamily_lowerRayTopology (a : ℝ) :
    Cardinal.mk (containingSubfamily (@opensFamily ℝ lowerRayTopology) a) = Cardinal.mk ℝ := by
  refine le_antisymm ?_ ?_
  · calc
      Cardinal.mk (containingSubfamily (@opensFamily ℝ lowerRayTopology) a)
          ≤ Cardinal.mk (@opensFamily ℝ lowerRayTopology) :=
        Cardinal.mk_le_mk_of_subset containingSubfamily_subset
      _ = Cardinal.mk ℝ := mk_opensFamily_lowerRayTopology
  · let f : Set.Ioi a → containingSubfamily (@opensFamily ℝ lowerRayTopology) a :=
      fun x ↦ ⟨Set.Iio x.1, mem_containingSubfamily.mpr ⟨Or.inl ⟨x.1, rfl⟩, x.2⟩⟩
    have hf : Function.Injective f := by
      intro x y hxy
      exact Subtype.ext (iio_real_injective (congrArg Subtype.val hxy))
    calc
      Cardinal.mk ℝ = Cardinal.continuum := Cardinal.mk_real
      _ = Cardinal.mk (Set.Ioi a) := (Cardinal.mk_Ioi_real a).symm
      _ ≤ Cardinal.mk (containingSubfamily (@opensFamily ℝ lowerRayTopology) a) :=
        Cardinal.mk_le_of_injective hf

/-- Every real number `a : ℝ` is abundant in `opensFamily` of `lowerRayTopology`. -/
theorem isAbundant_opensFamily_lowerRayTopology (a : ℝ) :
    IsAbundant (@opensFamily ℝ lowerRayTopology) a := by
  refine isAbundant_iff_cardinal_le.mpr ⟨?_, ?_⟩
  · rw [sUnion_opensFamily]
    exact mem_univ a
  · calc
      Cardinal.mk (avoidingSubfamily (@opensFamily ℝ lowerRayTopology) a)
          ≤ Cardinal.mk (@opensFamily ℝ lowerRayTopology) :=
        Cardinal.mk_le_mk_of_subset avoidingSubfamily_subset
      _ = Cardinal.mk ℝ := mk_opensFamily_lowerRayTopology
      _ = Cardinal.mk (containingSubfamily (@opensFamily ℝ lowerRayTopology) a) :=
        (mk_containingSubfamily_opensFamily_lowerRayTopology a).symm

end TopologicalExamples

end Papers.arxiv_2412_18740
