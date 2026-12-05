module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Tomasz Natkaniec, Piotr
   Szuca, "Point-set games and functions with the hereditary small oscillation property",
   arXiv:2405.15263, https://arxiv.org/abs/2405.15263. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2405_15263.Oscillation

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2405_15263.DescriptivePrelims
import TauCeti.MeasureTheory.Constructions.Polish.Perfect

/-!
# Countably Continuous Functions, Sierpiński–Zygmund Functions, and `[X]^𝔠` Games

This module formalizes Section 6 ("Countably continuous functions and SZ-functions", lines 537–586)
of Marek Balcerzak, Tomasz Natkaniec, and Piotr Szuca, *Point-set games and functions with the
hereditary small oscillation property* (`arXiv:2405.15263v1`), under standard Lean axioms.

We define `[X]^𝔠` (`continuumSubsets X`), `κ`-continuity, countable continuity, `< κ`-continuity,
and Sierpiński–Zygmund / somewhere SZ predicates, prove the equivalence of `< 𝔠`-continuity,
`HasHCRP` on `[X]^𝔠`, and `¬ IsSomewhereSZ` on separable metric spaces under regularity of `𝔠`
(with `(2) ↔ (3)` and `(2) → (1)` unconditional), prove universal `HasHSOP` on `[X]^𝔠` and its
separation from `HasHCRP` via SZ functions when `𝔠 ≤ #X`, and construct Player II's winning
strategy in `G_1([X]^𝔠, f)` and `G_{<ω}([X]^𝔠, f)` on Polish spaces.

## Main declarations

* `Papers.«arxiv-2405.15263».continuumSubsets`, `IsCardContinuous`,
  `isCardContinuous_iff_exists_cover`, `isCardContinuous_iff_exists_ord_partition`,
  `IsCountablyContinuous`, `isCountablyContinuous_iff_exists_nat_partition`, `IsLtCardContinuous`,
  `isLtCardContinuous_continuum_iff_isCountablyContinuous`, `IsSierpinskiZygmundOn`,
  `IsSierpinskiZygmund`, `IsSomewhereSZ`, `isSierpinskiZygmundOn_iff_domRestrict`.
* `Papers.«arxiv-2405.15263».singletonZeroIndicator`,
  `isCountablyContinuous_singletonZeroIndicator`,
  `isLtCardContinuous_continuum_singletonZeroIndicator`,
  `hasHCRP_continuumSubsets_singletonZeroIndicator`, `not_isSomewhereSZ_singletonZeroIndicator`,
  `not_forall_lt_continuum_isCardContinuous_singletonZeroIndicator`: counterexample on `ℝ` to the
  literal universal reading (`∀ λ < κ`) of `< κ`-continuity.
* `Papers.«arxiv-2405.15263».hasHCRP_continuumSubsets_iff_not_isSomewhereSZ`,
  `HasHCRP.isLtCardContinuous_continuum`, `IsLtCardContinuous.hasHCRP_continuumSubsets`,
  `fact_6_1_tfae`, `hasHSOP_continuumSubsets`, `proposition_6_2_part1`,
  `exists_isSierpinskiZygmund_hasHSOP_not_hasHCRP`: characterization of `< 𝔠`-continuity and
  separation of `HasHSOP` from `HasHCRP` on `[X]^𝔠`.
* `Papers.«arxiv-2405.15263».hasWinningStrategyIIG1_continuumSubsets`,
  `isDeterminedG1_continuumSubsets`, `hasWinningStrategyIIGFin_continuumSubsets`, `corollary_6_3`,
  `isRegular_continuum_of_continuumHypothesis`, `not_countable_univ_real`, `fact_6_1_real_tfae`,
  `proposition_6_2_real`, `corollary_6_3_real`: Player II's winning strategy in `G_1([X]^𝔠, f)` on
  Polish spaces and concrete instantiations on `ℝ`.

## Source correspondence

* Lines 538–553 (`κ`-continuous, `< κ`-continuous, `ω`-continuous, SZ, somewhere SZ, CH remark):
  `continuumSubsets`, `IsCardContinuous`, `isCardContinuous_iff_exists_cover`,
  `isCardContinuous_iff_exists_ord_partition`, `IsCountablyContinuous`,
  `isCountablyContinuous_iff_exists_nat_partition`, `IsLtCardContinuous`,
  `isLtCardContinuous_continuum_iff_isCountablyContinuous`, `IsSierpinskiZygmundOn`,
  `IsSierpinskiZygmund`, `IsSomewhereSZ`.
* Fact 6.1 (`\label{cc}`, lines 554–563): `hasHCRP_continuumSubsets_iff_not_isSomewhereSZ`,
  `HasHCRP.isLtCardContinuous_continuum`, `IsLtCardContinuous.hasHCRP_continuumSubsets`,
  `isLtCardContinuous_continuum_iff_hasHCRP`, `isLtCardContinuous_continuum_iff_not_isSomewhereSZ`,
  `fact_6_1_tfae`.
* Proposition 6.2 (`\label{p}`, lines 565–572) and Corollary 6.3 (lines 574–585):
  `hasHSOP_continuumSubsets`, `proposition_6_2_part1`,
  `exists_isSierpinskiZygmund_hasHSOP_not_hasHCRP`,
  `not_forall_hasHSOP_iff_hasHCRP_continuumSubsets`, `hasWinningStrategyIIG1_continuumSubsets`,
  `isDeterminedG1_continuumSubsets`, `hasWinningStrategyIIGFin_continuumSubsets`,
  `isDeterminedGFin_continuumSubsets`, `corollary_6_3`.
-/

public section

namespace Papers.arxiv_2405_15263

open Set Filter Function TopologicalSpace
open scoped Cardinal Topology

universe u

/-! ### 1. Continuum-sized subsets, `κ`-continuity, `< κ`-continuity, and SZ-functions -/

section DefinitionsAndCharacterizations

/-- The family `[X]^𝔠` of all subsets of `X` whose cardinality equals `Cardinal.continuum`. -/
def continuumSubsets (X : Type u) : Set (Set X) := {A : Set X | #A = Cardinal.continuum.{u}}
theorem continuumSubsets_def (X : Type u) :
    continuumSubsets X = {A : Set X | #A = Cardinal.continuum.{u}} := by rfl
@[simp, grind =] theorem mem_continuumSubsets_iff {X : Type u} {A : Set X} :
    A ∈ continuumSubsets X ↔ #A = Cardinal.continuum.{u} := by rfl

/-- Every subset belonging to `continuumSubsets X` is nonempty. -/
theorem nonempty_of_mem_continuumSubsets {X : Type u} {A : Set X}
    (hA : A ∈ continuumSubsets X) : A.Nonempty := by
  rw [nonempty_iff_ne_empty]; rintro rfl
  exact Cardinal.continuum_ne_zero (by simpa using hA.symm)

/-- `continuumSubsets X` is nonempty if and only if `Cardinal.continuum ≤ #X`. -/
theorem continuumSubsets_nonempty_iff {X : Type u} :
    (continuumSubsets X).Nonempty ↔ Cardinal.continuum.{u} ≤ #X := by
  refine ⟨fun ⟨A, hA⟩ ↦ hA ▸ Cardinal.mk_set_le A, fun hX ↦ ?_⟩
  obtain ⟨A, _, hA⟩ := Cardinal.le_mk_iff_exists_subset.mp
    (by simpa using hX : Cardinal.continuum.{u} ≤ #(Set.univ : Set X))
  exact ⟨A, hA⟩

/-- A function `f : X → ℝ` is `κ`-continuous when `X` admits a pairwise-disjoint cover `P` of
cardinality `#P ≤ κ` such that `f` is continuous on every member of `P`. -/
def IsCardContinuous {X : Type u} [TopologicalSpace X] (κ : Cardinal.{u}) (f : X → ℝ) : Prop :=
  ∃ P : Set (Set X), #P ≤ κ ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
    ∀ A ∈ P, ContinuousOn f A
theorem isCardContinuous_def {X : Type u} [TopologicalSpace X] (κ : Cardinal.{u}) (f : X → ℝ) :
    IsCardContinuous κ f = (∃ P : Set (Set X), #P ≤ κ ∧ P.PairwiseDisjoint id ∧
      ⋃₀ P = Set.univ ∧ ∀ A ∈ P, ContinuousOn f A) := by rfl
@[simp, grind =] theorem isCardContinuous_iff {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} {f : X → ℝ} :
    IsCardContinuous κ f ↔ ∃ P : Set (Set X), #P ≤ κ ∧ P.PairwiseDisjoint id ∧
      ⋃₀ P = Set.univ ∧ ∀ A ∈ P, ContinuousOn f A := by rfl

/-- Monotonicity of `IsCardContinuous` in the cardinal bound `κ`. -/
theorem IsCardContinuous.mono {X : Type u} [TopologicalSpace X] {κ₁ κ₂ : Cardinal.{u}}
    {f : X → ℝ} (h : κ₁ ≤ κ₂) (hf : IsCardContinuous κ₁ f) : IsCardContinuous κ₂ f :=
  let ⟨P, hP, hdisj, huniv, hcont⟩ := hf; ⟨P, hP.trans h, hdisj, huniv, hcont⟩

/-- A function is `0`-continuous if and only if its domain `X` is empty. -/
theorem isCardContinuous_zero_iff {X : Type u} [TopologicalSpace X] {f : X → ℝ} :
    IsCardContinuous 0 f ↔ IsEmpty X := by
  refine ⟨fun ⟨P, hP, _, huniv, _⟩ ↦ ?_, fun hX ↦ ⟨∅, by simp, pairwiseDisjoint_empty,
    eq_empty_of_isEmpty (Set.univ : Set X) ▸ sUnion_empty, fun _ h ↦ h.elim⟩⟩
  have hP_emp : IsEmpty P := Cardinal.mk_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hP)
  have hP_eq : P = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ hP_emp.false ⟨A, hA⟩
  rw [hP_eq, sUnion_empty] at huniv
  exact isEmpty_iff.mpr fun x ↦ by simpa [← huniv] using mem_univ x

/-- On a nonempty topological space, `1`-continuity is equivalent to global continuity. -/
theorem isCardContinuous_one_iff_continuous {X : Type u} [TopologicalSpace X] [Nonempty X]
    {f : X → ℝ} : IsCardContinuous 1 f ↔ Continuous f := by
  refine ⟨fun ⟨P, hP, _, huniv, hcont⟩ ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨A₀, hA₀P, _⟩ := sUnion_eq_univ_iff.mp huniv x₀
    have hsub : P.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp hP
    have hA₀_univ : A₀ = Set.univ := Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
      let ⟨A, hAP, hxA⟩ := sUnion_eq_univ_iff.mp huniv x; (hsub hAP hA₀P) ▸ hxA⟩
    exact continuousOn_univ.mp (hA₀_univ ▸ hcont A₀ hA₀P)
  · refine ⟨{Set.univ}, by simp, pairwiseDisjoint_singleton Set.univ id,
      sUnion_singleton Set.univ, fun A hA ↦ (mem_singleton_iff.mp hA) ▸ hf.continuousOn⟩

/-- Every cover of `X` of size `≤ κ` by sets of continuity refines via well-ordering to a
pairwise-disjoint cover of size `≤ κ`; hence `IsCardContinuous κ f` is equivalent to the existence
of a (not necessarily disjoint) cover of size `≤ κ` by sets on which `f` is continuous. -/
theorem isCardContinuous_iff_exists_cover {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} {f : X → ℝ} :
    IsCardContinuous κ f ↔
      ∃ P : Set (Set X), #P ≤ κ ∧ ⋃₀ P = Set.univ ∧ ∀ A ∈ P, ContinuousOn f A := by
  refine ⟨fun ⟨P, hP, _, huniv, hcont⟩ ↦ ⟨P, hP, huniv, hcont⟩,
    fun ⟨C, hC, huniv, hcont⟩ ↦ ?_⟩
  let r : C → C → Prop := WellOrderingRel
  have hr_wf : WellFounded r := WellOrderingRel.isWellOrder.wf
  let D : C → Set X := fun i ↦ i.1 \ ⋃ (j : C) (_ : r j i), j.1
  refine ⟨range D, Cardinal.mk_range_le.trans hC, ?_, ?_, ?_⟩
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    rcases trichotomous_of r i₁ i₂ with h12 | rfl | h21
    · exact disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (mem_iUnion₂.mpr ⟨i₁, h12, hx₁.1⟩)
    · exact False.elim (hne rfl)
    · exact disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (mem_iUnion₂.mpr ⟨i₂, h21, hx₂.1⟩)
  · refine sUnion_eq_univ_iff.mpr fun x ↦ ?_
    obtain ⟨A, hAC, hxA⟩ := sUnion_eq_univ_iff.mp huniv x
    let Sx : Set C := {i : C | x ∈ i.1}
    have hSx_ne : Sx.Nonempty := ⟨⟨A, hAC⟩, hxA⟩
    refine ⟨D (hr_wf.min Sx hSx_ne), mem_range_self _, hr_wf.min_mem Sx hSx_ne, ?_⟩
    rw [mem_iUnion₂]; rintro ⟨j, hji₀, hxj⟩; exact hr_wf.not_lt_min Sx hxj hji₀
  · rintro _ ⟨i, rfl⟩; exact (hcont i.1 i.2).mono sdiff_subset

private lemma exists_indexed_partition_of_injective {X : Type u} [TopologicalSpace X] {ι : Type*}
    {f : X → ℝ} {Q : Set (Set X)} (hdisj : Q.PairwiseDisjoint id) (huniv : ⋃₀ Q = Set.univ)
    (hcont : ∀ A ∈ Q, ContinuousOn f A) {e : Q → ι} (he : Injective e) :
    ∃ P : ι → Set X,
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧ ∀ i, ContinuousOn f (P i) := by
  classical
  let P : ι → Set X := fun i ↦ if h : ∃ A : Q, e A = i then h.choose.1 else ∅
  refine ⟨P, fun i₁ i₂ hne ↦ ?_, eq_univ_iff_forall.mpr fun x ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [Function.onFun, P]; split_ifs with h₁ h₂
    · exact hdisj h₁.choose.2 h₂.choose.2 fun heq ↦
        hne (h₁.choose_spec.symm.trans ((congrArg e (Subtype.ext heq)).trans h₂.choose_spec))
    exacts [disjoint_empty _, empty_disjoint _, disjoint_empty _]
  · obtain ⟨A, hAQ, hxA⟩ := sUnion_eq_univ_iff.mp huniv x
    have hex : ∃ B : Q, e B = e ⟨A, hAQ⟩ := ⟨⟨A, hAQ⟩, rfl⟩
    refine mem_iUnion.mpr ⟨e ⟨A, hAQ⟩, ?_⟩
    dsimp only [P]; rw [dite_eq_left_of_eq_true (eq_true hex), he hex.choose_spec]; exact hxA
  · dsimp only [P]; split_ifs with h; exacts [hcont h.choose.1 h.choose.2, continuousOn_empty f]

/-- Equivalence between `IsCardContinuous κ f` and an ordinal-indexed partition
`(P α)_{α < κ}` (`α : κ.ord.ToType`) of `X` into sets on which `f` is continuous. -/
theorem isCardContinuous_iff_exists_ord_partition {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} {f : X → ℝ} :
    IsCardContinuous κ f ↔
      ∃ P : κ.ord.ToType → Set X,
        Pairwise (Disjoint on P) ∧ (⋃ α, P α) = Set.univ ∧ ∀ α, ContinuousOn f (P α) := by
  refine ⟨fun ⟨Q, hQ, hdisj, huniv, hcont⟩ ↦ ?_, fun ⟨P, _, huniv, hcont⟩ ↦ ?_⟩
  · have hQ_ord : #Q ≤ #(κ.ord.ToType) := by rwa [Cardinal.mk_ord_toType]
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hQ_ord
    exact exists_indexed_partition_of_injective hdisj huniv hcont emb.injective
  · exact isCardContinuous_iff_exists_cover.mpr
      ⟨range P, Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ),
        (sUnion_range P).trans huniv, by rintro _ ⟨α, rfl⟩; exact hcont α⟩

/-- A function `f : X → ℝ` is countably continuous (`ω`-continuous) when it is `ℵ₀`-continuous. -/
def IsCountablyContinuous {X : Type u} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  IsCardContinuous Cardinal.aleph0 f
theorem isCountablyContinuous_def {X : Type u} [TopologicalSpace X] (f : X → ℝ) :
    IsCountablyContinuous f = IsCardContinuous Cardinal.aleph0 f := by rfl
@[simp, grind =] theorem isCountablyContinuous_iff {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} : IsCountablyContinuous f ↔ IsCardContinuous Cardinal.aleph0 f := by rfl

/-- Every globally continuous function `f : X → ℝ` is countably continuous. -/
theorem Continuous.isCountablyContinuous {X : Type u} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : IsCountablyContinuous f := by
  rw [isCountablyContinuous_iff, isCardContinuous_iff_exists_cover]
  exact ⟨{Set.univ}, by simp, sUnion_singleton Set.univ,
    fun A hA ↦ (mem_singleton_iff.mp hA) ▸ hf.continuousOn⟩

private lemma card_range_nat_le_aleph0 {α : Type u} (P : ℕ → α) : #(range P) ≤ ℵ₀ := by
  have h_eq : range P = range (fun k : ULift.{u} ℕ ↦ P k.down) := Set.ext fun A ↦
    ⟨fun ⟨n, hn⟩ ↦ ⟨ULift.up n, hn⟩, fun ⟨k, hk⟩ ↦ ⟨k.down, hk⟩⟩
  exact h_eq ▸ Cardinal.mk_range_le.trans_eq (by simp)

/-- Equivalence between `IsCountablyContinuous f` and a `ℕ`-indexed pairwise-disjoint partition of
`X` into sets on which `f` is continuous. -/
theorem isCountablyContinuous_iff_exists_nat_partition {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} :
    IsCountablyContinuous f ↔
      ∃ P : ℕ → Set X,
        Pairwise (Disjoint on P) ∧ (⋃ n, P n) = Set.univ ∧ ∀ n, ContinuousOn f (P n) := by
  rw [isCountablyContinuous_iff]
  refine ⟨fun ⟨Q, hQ, hdisj, huniv, hcont⟩ ↦ ?_, fun ⟨P, _, huniv, hcont⟩ ↦ ?_⟩
  · have _ : Countable Q := (Cardinal.le_aleph0_iff_set_countable.mp hQ).to_subtype
    obtain ⟨e, he_inj⟩ := exists_injective_nat Q
    exact exists_indexed_partition_of_injective hdisj huniv hcont he_inj
  · exact isCardContinuous_iff_exists_cover.mpr ⟨range P, card_range_nat_le_aleph0 P,
      (sUnion_range P).trans huniv, by rintro _ ⟨n, rfl⟩; exact hcont n⟩

/-- Equivalence between `IsCountablyContinuous f` and a `ℕ`-indexed cover of `X` by sets on which
`f` is continuous. -/
theorem isCountablyContinuous_iff_exists_nat_cover {X : Type u} [TopologicalSpace X] {f : X → ℝ} :
    IsCountablyContinuous f ↔
      ∃ P : ℕ → Set X, (⋃ n, P n) = Set.univ ∧ ∀ n, ContinuousOn f (P n) :=
  ⟨fun h ↦ let ⟨P, _, huniv, hcont⟩ := isCountablyContinuous_iff_exists_nat_partition.mp h
      ⟨P, huniv, hcont⟩,
    fun ⟨P, huniv, hcont⟩ ↦ isCountablyContinuous_iff.mpr <| isCardContinuous_iff_exists_cover.mpr
      ⟨range P, card_range_nat_le_aleph0 P, (sUnion_range P).trans huniv,
        by rintro _ ⟨n, rfl⟩; exact hcont n⟩⟩

/-- A function `f : X → ℝ` is `< κ`-continuous when it is `λ`-continuous for some cardinal
`λ < κ`. -/
def IsLtCardContinuous {X : Type u} [TopologicalSpace X] (κ : Cardinal.{u}) (f : X → ℝ) : Prop :=
  ∃ lam < κ, IsCardContinuous lam f
theorem isLtCardContinuous_def {X : Type u} [TopologicalSpace X] (κ : Cardinal.{u}) (f : X → ℝ) :
    IsLtCardContinuous κ f = (∃ lam < κ, IsCardContinuous lam f) := by rfl
@[simp, grind =] theorem isLtCardContinuous_iff {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} {f : X → ℝ} :
    IsLtCardContinuous κ f ↔ ∃ lam < κ, IsCardContinuous lam f := by rfl

/-- `< κ`-continuity is equivalent to the existence of a pairwise-disjoint cover `P` of `X` of
cardinality `#P < κ` into sets on which `f` is continuous. -/
theorem isLtCardContinuous_iff_exists_partition {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} {f : X → ℝ} :
    IsLtCardContinuous κ f ↔
      ∃ P : Set (Set X), #P < κ ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
        ∀ A ∈ P, ContinuousOn f A :=
  ⟨fun ⟨_, hlam, P, hP, hdisj, huniv, hcont⟩ ↦ ⟨P, hP.trans_lt hlam, hdisj, huniv, hcont⟩,
    fun ⟨P, hP, hdisj, huniv, hcont⟩ ↦ ⟨#P, hP, P, le_rfl, hdisj, huniv, hcont⟩⟩

/-- `< κ`-continuity is equivalent to the existence of a cover `P` of `X` of cardinality `#P < κ`
by sets on which `f` is continuous. -/
theorem isLtCardContinuous_iff_exists_cover {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} {f : X → ℝ} :
    IsLtCardContinuous κ f ↔
      ∃ P : Set (Set X), #P < κ ∧ ⋃₀ P = Set.univ ∧ ∀ A ∈ P, ContinuousOn f A :=
  ⟨fun h ↦ let ⟨P, hP, _, huniv, hcont⟩ := isLtCardContinuous_iff_exists_partition.mp h
      ⟨P, hP, huniv, hcont⟩,
    fun ⟨P, hP, huniv, hcont⟩ ↦
      ⟨#P, hP, isCardContinuous_iff_exists_cover.mpr ⟨P, le_rfl, huniv, hcont⟩⟩⟩

/-- Every countably continuous function is unconditionally `< 𝔠`-continuous. -/
theorem IsCountablyContinuous.isLtCardContinuous_continuum {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hf : IsCountablyContinuous f) :
    IsLtCardContinuous Cardinal.continuum.{u} f :=
  ⟨Cardinal.aleph0, Cardinal.aleph0_lt_continuum, hf⟩

/-- Under `Cardinal.ContinuumHypothesis`, `< 𝔠`-continuity coincides with countable continuity. -/
theorem isLtCardContinuous_continuum_iff_isCountablyContinuous
    (hCH : Cardinal.ContinuumHypothesis) {X : Type u} [TopologicalSpace X] {f : X → ℝ} :
    IsLtCardContinuous Cardinal.continuum.{u} f ↔ IsCountablyContinuous f := by
  refine ⟨fun ⟨lam, hlam, hcont⟩ ↦ ?_, IsCountablyContinuous.isLtCardContinuous_continuum⟩
  rw [Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH,
    Cardinal.lt_aleph_one_iff] at hlam
  exact hcont.mono hlam

/-- A function `f : X → ℝ` is Sierpiński–Zygmund on `X₀ ⊆ X` when `f` is not continuous on any
subset `A ⊆ X₀` of cardinality `𝔠`. -/
def IsSierpinskiZygmundOn {X : Type u} [TopologicalSpace X] (f : X → ℝ) (X₀ : Set X) : Prop :=
  ∀ A ⊆ X₀, #A = Cardinal.continuum.{u} → ¬ ContinuousOn f A
theorem isSierpinskiZygmundOn_def {X : Type u} [TopologicalSpace X] (f : X → ℝ) (X₀ : Set X) :
    IsSierpinskiZygmundOn f X₀ =
      (∀ A ⊆ X₀, #A = Cardinal.continuum.{u} → ¬ ContinuousOn f A) := by rfl
@[simp, grind =] theorem isSierpinskiZygmundOn_iff {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} {X₀ : Set X} :
    IsSierpinskiZygmundOn f X₀ ↔
      ∀ A ⊆ X₀, #A = Cardinal.continuum.{u} → ¬ ContinuousOn f A := by rfl

/-- Downward monotonicity of `IsSierpinskiZygmundOn` with respect to the ambient subset. -/
theorem IsSierpinskiZygmundOn.mono {X : Type u} [TopologicalSpace X] {f : X → ℝ}
    {X₁ X₂ : Set X} (hsub : X₁ ⊆ X₂) (hf : IsSierpinskiZygmundOn f X₂) :
    IsSierpinskiZygmundOn f X₁ :=
  fun A hA hcard ↦ hf A (hA.trans hsub) hcard

/-- A function `f : X → ℝ` is Sierpiński–Zygmund (`SZ`) when `f` has no continuous restriction to
any subset of `X` of cardinality `𝔠`. -/
def IsSierpinskiZygmund {X : Type u} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  IsSierpinskiZygmundOn f Set.univ
theorem isSierpinskiZygmund_def {X : Type u} [TopologicalSpace X] (f : X → ℝ) :
    IsSierpinskiZygmund f = IsSierpinskiZygmundOn f Set.univ := by rfl
@[simp, grind =] theorem isSierpinskiZygmund_iff {X : Type u} [TopologicalSpace X] {f : X → ℝ} :
    IsSierpinskiZygmund f ↔ ∀ A : Set X, #A = Cardinal.continuum.{u} → ¬ ContinuousOn f A :=
  ⟨fun h A hA ↦ h A (subset_univ A) hA, fun h A _ hA ↦ h A hA⟩

/-- Subtype equivalence: `f` is Sierpiński–Zygmund on `X₀` if and only if its domain restriction
`X₀.domRestrict f : X₀ → ℝ` is Sierpiński–Zygmund on `X₀`. -/
theorem isSierpinskiZygmundOn_iff_domRestrict {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} {X₀ : Set X} :
    IsSierpinskiZygmundOn f X₀ ↔ IsSierpinskiZygmund (X₀.domRestrict f) := by
  rw [isSierpinskiZygmundOn_iff, isSierpinskiZygmund_iff]
  have hdom : X₀.domRestrict f = f ∘ Subtype.val := rfl
  refine ⟨fun h B hB hcont ↦ ?_, fun h A hAX₀ hA hcont ↦ ?_⟩
  · have himg_sub : Subtype.val '' B ⊆ X₀ := by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
    have himg_card : #(Subtype.val '' B : Set X) = Cardinal.continuum.{u} :=
      (Cardinal.mk_image_eq Subtype.val_injective).trans hB
    exact h (Subtype.val '' B) himg_sub himg_card
      (Topology.IsInducing.subtypeVal.continuousOn_image_iff.mpr (hdom ▸ hcont))
  · let B : Set X₀ := Subtype.val ⁻¹' A
    have himg_eq : (Subtype.val '' B : Set X) = A :=
      Subtype.image_preimage_coe X₀ A ▸ inter_eq_self_of_subset_right hAX₀
    have hB_card : #B = Cardinal.continuum.{u} := by
      rw [← Cardinal.mk_image_eq (f := (Subtype.val : X₀ → X)) Subtype.val_injective, himg_eq]
      exact hA
    exact h B hB_card (hdom ▸ Topology.IsInducing.subtypeVal.continuousOn_image_iff.mp
      (himg_eq.symm ▸ hcont))

/-- A function `f : X → ℝ` is somewhere Sierpiński–Zygmund when there exists `X₀ ⊆ X` of
cardinality `𝔠` on which `f` is Sierpiński–Zygmund. -/
def IsSomewhereSZ {X : Type u} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  ∃ X₀ : Set X, #X₀ = Cardinal.continuum.{u} ∧ IsSierpinskiZygmundOn f X₀
theorem isSomewhereSZ_def {X : Type u} [TopologicalSpace X] (f : X → ℝ) :
    IsSomewhereSZ f =
      (∃ X₀ : Set X, #X₀ = Cardinal.continuum.{u} ∧ IsSierpinskiZygmundOn f X₀) := by rfl
@[simp, grind =] theorem isSomewhereSZ_iff {X : Type u} [TopologicalSpace X] {f : X → ℝ} :
    IsSomewhereSZ f ↔
      ∃ X₀ : Set X, #X₀ = Cardinal.continuum.{u} ∧ IsSierpinskiZygmundOn f X₀ := by rfl

/-- On any space of cardinality at least `𝔠`, every Sierpiński–Zygmund function is somewhere
Sierpiński–Zygmund. -/
theorem IsSierpinskiZygmund.isSomewhereSZ {X : Type u} [TopologicalSpace X] {f : X → ℝ}
    (hX : Cardinal.continuum.{u} ≤ #X) (hf : IsSierpinskiZygmund f) : IsSomewhereSZ f :=
  let ⟨X₀, hX₀⟩ := continuumSubsets_nonempty_iff.mpr hX; ⟨X₀, hX₀, hf.mono (subset_univ X₀)⟩

/-- On any space of cardinality at least `𝔠`, no Sierpiński–Zygmund function is countably
continuous (unconditionally, by König's cofinality theorem). -/
theorem IsSierpinskiZygmund.not_isCountablyContinuous {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hX : Cardinal.continuum.{u} ≤ #X) (hf : IsSierpinskiZygmund f) :
    ¬ IsCountablyContinuous f := by
  intro hcc
  obtain ⟨P, huniv, hcont⟩ := isCountablyContinuous_iff_exists_nat_cover.mp hcc
  obtain ⟨A, hA⟩ := continuumSubsets_nonempty_iff.mpr hX
  have hA_eq : (⋃ n : ℕ, A ∩ P n) = A := by rw [← inter_iUnion, huniv, inter_univ]
  have hex : ∃ n : ℕ, #(A ∩ P n : Set X) = Cardinal.continuum.{u} := by
    by_contra! hne
    have hunion_lt := card_iUnion_lt_continuum_of_countable fun n ↦
      lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset inter_subset_left).trans_eq hA) (hne n)
    exact lt_irrefl _ (hA ▸ hA_eq ▸ hunion_lt)
  obtain ⟨n, hn⟩ := hex
  exact isSierpinskiZygmund_iff.mp hf (A ∩ P n) hn ((hcont n).mono inter_subset_right)

end DefinitionsAndCharacterizations

/-! ### 2. Counterexample to literal universal `< κ`-continuity on `ℝ` -/

section ErrataCounterexample

/-- Indicator function `1_{0} : ℝ → ℝ` equal to `1` at `0` and `0` everywhere else on `ℝ`. -/
noncomputable def singletonZeroIndicator : ℝ → ℝ :=
  Set.indicator {(0 : ℝ)} (fun _ ↦ (1 : ℝ))
theorem singletonZeroIndicator_def :
    singletonZeroIndicator = Set.indicator {(0 : ℝ)} (fun _ ↦ (1 : ℝ)) := by rfl
@[simp, grind =] theorem singletonZeroIndicator_zero : singletonZeroIndicator 0 = 1 := by
  simp [singletonZeroIndicator]

/-- `singletonZeroIndicator` vanishes at every nonzero real number. -/
theorem singletonZeroIndicator_of_ne {x : ℝ} (hx : x ≠ 0) : singletonZeroIndicator x = 0 :=
  Set.indicator_of_notMem (by simpa using hx) _

/-- `singletonZeroIndicator` is discontinuous on `ℝ`. -/
theorem not_continuous_singletonZeroIndicator : ¬ Continuous singletonZeroIndicator := by
  intro hcont
  have hf_lim : Tendsto (fun n : ℕ ↦ singletonZeroIndicator (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (singletonZeroIndicator 0)) :=
    (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_zero : (fun n : ℕ ↦ singletonZeroIndicator (1 / ((n : ℝ) + 1))) = fun _ ↦ 0 :=
    funext fun _ ↦ singletonZeroIndicator_of_ne (by positivity)
  rw [hf_zero, singletonZeroIndicator_zero] at hf_lim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hf_lim)

/-- `singletonZeroIndicator` is `2`-continuous, witnessed by the partition `{{0}, {0}ᶜ}`. -/
theorem isCardContinuous_two_singletonZeroIndicator :
    IsCardContinuous 2 singletonZeroIndicator := by
  let P : Set (Set ℝ) := {{(0 : ℝ)}, {(0 : ℝ)}ᶜ}
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · calc
      #P ≤ #({{(0 : ℝ)}ᶜ} : Set (Set ℝ)) + 1 := Cardinal.mk_insert_le
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num
  · intro A hA B hB hAB
    rcases hA with rfl | hA' <;> rcases hB with rfl | hB'
    · exact False.elim (hAB rfl)
    · exact (mem_singleton_iff.mp hB') ▸ disjoint_compl_right
    · exact (mem_singleton_iff.mp hA') ▸ disjoint_compl_left
    · exact False.elim (hAB ((mem_singleton_iff.mp hA').trans (mem_singleton_iff.mp hB').symm))
  · ext x; simp [P]
  · intro A hA; rcases hA with rfl | hA'
    · exact continuousOn_singleton singletonZeroIndicator 0
    · rw [mem_singleton_iff.mp hA']
      exact continuousOn_const.congr fun _ hx ↦ singletonZeroIndicator_of_ne hx

/-- `singletonZeroIndicator` is countably continuous on `ℝ`. -/
theorem isCountablyContinuous_singletonZeroIndicator :
    IsCountablyContinuous singletonZeroIndicator :=
  isCardContinuous_two_singletonZeroIndicator.mono Cardinal.ofNat_lt_aleph0.le

/-- `singletonZeroIndicator` is `< 𝔠`-continuous on `ℝ`. -/
theorem isLtCardContinuous_continuum_singletonZeroIndicator :
    IsLtCardContinuous Cardinal.continuum.{0} singletonZeroIndicator :=
  isCountablyContinuous_singletonZeroIndicator.isLtCardContinuous_continuum

/-- `singletonZeroIndicator` satisfies `HasHCRP` with respect to `continuumSubsets ℝ`. -/
theorem hasHCRP_continuumSubsets_singletonZeroIndicator :
    HasHCRP (continuumSubsets ℝ) singletonZeroIndicator := by
  rw [hasHCRP_iff]; intro U hU
  let V : Set ℝ := U \ {(0 : ℝ)}
  have hV_card : #V = Cardinal.continuum.{0} := by
    refine le_antisymm ((Cardinal.mk_le_mk_of_subset sdiff_subset).trans_eq hU) ?_
    by_contra! hlt
    have hsub : U ⊆ V ∪ {(0 : ℝ)} := fun x hx ↦
      (em (x = 0)).elim (fun hx0 ↦ Or.inr (mem_singleton_iff.mpr hx0)) (fun hx0 ↦ Or.inl ⟨hx, hx0⟩)
    have h1_lt : (#({(0 : ℝ)} : Set ℝ)) < Cardinal.continuum.{0} := by
      simpa using Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum
    exact (hU ▸ (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt h1_lt))).false
  exact ⟨V, hV_card, sdiff_subset,
    continuousOn_const.congr fun _ hx ↦ singletonZeroIndicator_of_ne hx.2⟩

/-- `singletonZeroIndicator` is not somewhere Sierpiński–Zygmund on `ℝ`. -/
theorem not_isSomewhereSZ_singletonZeroIndicator :
    ¬ IsSomewhereSZ singletonZeroIndicator :=
  fun ⟨X₀, hX₀, hSZ⟩ ↦
    let ⟨V, hV_card, hVX₀, hV_cont⟩ :=
      (hasHCRP_iff _ _).mp hasHCRP_continuumSubsets_singletonZeroIndicator X₀ hX₀
    hSZ V hVX₀ hV_card hV_cont

/-- `singletonZeroIndicator` is neither `0`-continuous nor `1`-continuous on `ℝ`. -/
theorem not_isCardContinuous_zero_and_one_singletonZeroIndicator :
    ¬ IsCardContinuous 0 singletonZeroIndicator ∧
      ¬ IsCardContinuous 1 singletonZeroIndicator :=
  ⟨fun h0 ↦ (isCardContinuous_zero_iff.mp h0).false (0 : ℝ),
    fun h1 ↦ not_continuous_singletonZeroIndicator (isCardContinuous_one_iff_continuous.mp h1)⟩

/-- `singletonZeroIndicator` refutes the literal universal quantifier `∀ λ < 𝔠, IsCardContinuous λ`
even though it is countably continuous, `< 𝔠`-continuous, satisfies `HasHCRP (continuumSubsets ℝ)`,
and is not somewhere Sierpiński–Zygmund. -/
theorem not_forall_lt_continuum_isCardContinuous_singletonZeroIndicator :
    ¬ (∀ lam < Cardinal.continuum.{0}, IsCardContinuous lam singletonZeroIndicator) :=
  fun hall ↦ not_isCardContinuous_zero_and_one_singletonZeroIndicator.2
    (hall 1 (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))

end ErrataCounterexample

/-! ### 3. Characterizing `< 𝔠`-continuous functions on separable metric spaces -/

section Fact61

/-- Unconditional equivalence `(2) ↔ (3)`: `f` has the hereditary continuous restriction property
with respect to `[X]^𝔠` if and only if `f` is not somewhere Sierpiński–Zygmund. -/
theorem hasHCRP_continuumSubsets_iff_not_isSomewhereSZ {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} :
    HasHCRP (continuumSubsets X) f ↔ ¬ IsSomewhereSZ f := by
  rw [hasHCRP_iff, isSomewhereSZ_iff]
  refine ⟨fun hhcrp ⟨X₀, hX₀, hSZ⟩ ↦ ?_, fun hnSZ U hU ↦ ?_⟩
  · obtain ⟨V, hV_card, hVU, hV_cont⟩ := hhcrp X₀ hX₀
    exact hSZ V hVU hV_card hV_cont
  · by_contra! hnone
    exact hnSZ ⟨U, hU, fun V hVU hV_card ↦ hnone V hV_card hVU⟩

/-- Unconditional implication `(2) → (1)`: on any separable metric space `X`, if `f : X → ℝ`
satisfies `HasHCRP (continuumSubsets X) f`, then `f` is `< 𝔠`-continuous. -/
theorem HasHCRP.isLtCardContinuous_continuum {X : Type u} [MetricSpace X] [SeparableSpace X]
    {f : X → ℝ} (hf : HasHCRP (continuumSubsets X) f) :
    IsLtCardContinuous Cardinal.continuum.{u} f := by
  classical
  rcases lt_or_eq_of_le (card_le_continuum_of_separableSpace X) with hX_lt | _
  · refine isLtCardContinuous_iff_exists_cover.mpr
      ⟨range (fun x : X ↦ ({x} : Set X)), Cardinal.mk_range_le.trans_lt hX_lt,
        by ext x; simp, by rintro _ ⟨x, rfl⟩; exact continuousOn_singleton f x⟩
  · let ι := Cardinal.continuum.{u}.ord.ToType
    have hIio_lt (α : ι) : #(Set.Iio α) < Cardinal.continuum.{u} :=
      (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
        (Cardinal.mk_ord_toType _)
    have hIic_lt (α : ι) : #(Set.Iic α) < Cardinal.continuum.{u} := by
      refine (Cardinal.mk_Iic_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
        ?_).trans_eq (Cardinal.mk_ord_toType _)
      rw [Cardinal.mk_ord_toType]; exact Cardinal.aleph0_le_continuum
    obtain ⟨G, g, hGg, hext⟩ := exists_continuum_family_isGδ_continuousOn X
    let E : ι → Set X := fun α ↦ {x ∈ G α | g α x = f x}
    have hE_cont (α : ι) : ContinuousOn f (E α) :=
      ((hGg α).2.mono (sep_subset _ _)).congr fun _ hx ↦ hx.2.symm
    let R : ι → Set X := fun α ↦ Set.univ \ ⋃ β < α, E β
    by_cases hex : ∃ α : ι, #(R α) < Cardinal.continuum.{u}
    · obtain ⟨α, hR_lt⟩ := hex
      let P : Set (Set X) := (E '' Set.Iio α) ∪ ((fun x : X ↦ ({x} : Set X)) '' R α)
      have hP_lt : #P < Cardinal.continuum.{u} :=
        (Cardinal.mk_union_le _ _).trans_lt <|
          Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
            (Cardinal.mk_image_le.trans_lt (hIio_lt α))
            (Cardinal.mk_image_le.trans_lt hR_lt)
      refine isLtCardContinuous_iff_exists_cover.mpr ⟨P, hP_lt, ?_, ?_⟩
      · refine sUnion_eq_univ_iff.mpr fun x ↦ ?_
        by_cases hx : x ∈ ⋃ β < α, E β
        · obtain ⟨β, hβα, hxβ⟩ := mem_iUnion₂.mp hx
          exact ⟨E β, Or.inl ⟨β, hβα, rfl⟩, hxβ⟩
        · exact ⟨{x}, Or.inr ⟨x, ⟨trivial, hx⟩, rfl⟩, rfl⟩
      · rintro A (⟨β, _, rfl⟩ | ⟨x, _, rfl⟩)
        exacts [hE_cont β, continuousOn_singleton f x]
    · push Not at hex
      have hstep_ne (α : ι) (prev : ∀ β < α, X) :
          (R α \ range (fun β : Set.Iio α ↦ prev β.1 β.2)).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro hemp
        have hlt : #(R α) < Cardinal.continuum.{u} :=
          (Cardinal.mk_le_mk_of_subset (sdiff_eq_empty.mp hemp)).trans_lt
            (Cardinal.mk_range_le.trans_lt (hIio_lt α))
        exact not_lt_of_ge (hex α) hlt
      let u : ι → X := WellFounded.fix wellFounded_lt (fun α prev ↦ (hstep_ne α prev).some)
      have hu_mem (α : ι) : u α ∈ R α \ range (fun β : Set.Iio α ↦ u β.1) := by
        have hfix : u α = (hstep_ne α (fun β _ ↦ u β)).some :=
          WellFounded.fix_eq wellFounded_lt _ α
        exact hfix ▸ (hstep_ne α (fun β _ ↦ u β)).some_mem
      have hu_inj : Injective u := fun α₁ α₂ heq ↦ by
        rcases lt_trichotomy α₁ α₂ with h12 | rfl | h21
        · exact False.elim ((hu_mem α₂).2 ⟨⟨α₁, h12⟩, heq⟩)
        · rfl
        · exact False.elim ((hu_mem α₁).2 ⟨⟨α₂, h21⟩, heq.symm⟩)
      have hU_card : #(range u) = Cardinal.continuum.{u} :=
        (Cardinal.mk_range_eq u hu_inj).trans (Cardinal.mk_ord_toType _)
      obtain ⟨V, hV_card, hVU, hV_cont⟩ := (hasHCRP_iff _ _).mp hf (range u) hU_card
      obtain ⟨α₀, hVG, hVg⟩ := hext V f hV_cont
      have hV_sub_Iic : V ⊆ u '' Set.Iic α₀ := fun x hxV ↦ by
        obtain ⟨β, rfl⟩ := hVU hxV
        refine ⟨β, mem_Iic.mpr ?_, rfl⟩
        by_contra! hlt
        exact (hu_mem β).1.2 (mem_iUnion₂.mpr ⟨α₀, hlt, hVG hxV, hVg (u β) hxV⟩)
      have hV_lt : #V < Cardinal.continuum.{u} :=
        (Cardinal.mk_le_mk_of_subset hV_sub_Iic).trans_lt
          (Cardinal.mk_image_le.trans_lt (hIic_lt α₀))
      exact False.elim ((hV_card ▸ hV_lt).false)

/-- Implication `(1) → (2)` under regularity of `𝔠`: on any topological space `X`, if `𝔠` is a
regular cardinal and `f : X → ℝ` is `< 𝔠`-continuous, then `f` satisfies
`HasHCRP (continuumSubsets X) f`. -/
theorem IsLtCardContinuous.hasHCRP_continuumSubsets {X : Type u} [TopologicalSpace X]
    {f : X → ℝ} (hreg : Cardinal.continuum.{u}.IsRegular)
    (hf : IsLtCardContinuous Cardinal.continuum.{u} f) :
    HasHCRP (continuumSubsets X) f := by
  obtain ⟨P, hP_lt, _, huniv, hcont⟩ := isLtCardContinuous_iff_exists_partition.mp hf
  rw [hasHCRP_iff]; intro U hU
  have hU_eq : (⋃ A : P, U ∩ A.1) = U := Set.ext fun x ↦ by
    simp only [mem_iUnion, mem_inter_iff, Subtype.exists]
    exact ⟨fun ⟨_, _, hxU, _⟩ ↦ hxU, fun hxU ↦
      let ⟨A, hAP, hxA⟩ := sUnion_eq_univ_iff.mp huniv x; ⟨A, hAP, hxU, hxA⟩⟩
  have hex : ∃ A : P, #(U ∩ A.1 : Set X) = Cardinal.continuum.{u} := by
    by_contra! hne
    have hunion_lt : #(⋃ A : P, U ∩ A.1 : Set X) < Cardinal.continuum.{u} :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg hP_lt).mpr fun A ↦
        lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset inter_subset_left).trans_eq hU) (hne A)
    exact lt_irrefl _ (hU ▸ hU_eq ▸ hunion_lt)
  obtain ⟨A, hA_card⟩ := hex
  exact ⟨U ∩ A.1, hA_card, inter_subset_left, (hcont A.1 A.2).mono inter_subset_right⟩

/-- On a separable metric space `X` under `Cardinal.continuum.IsRegular`, `< 𝔠`-continuity is
equivalent to `HasHCRP (continuumSubsets X) f`. -/
theorem isLtCardContinuous_continuum_iff_hasHCRP {X : Type u} [MetricSpace X] [SeparableSpace X]
    (hreg : Cardinal.continuum.{u}.IsRegular) {f : X → ℝ} :
    IsLtCardContinuous Cardinal.continuum.{u} f ↔ HasHCRP (continuumSubsets X) f :=
  ⟨IsLtCardContinuous.hasHCRP_continuumSubsets hreg, HasHCRP.isLtCardContinuous_continuum⟩

/-- On a separable metric space `X` under `Cardinal.continuum.IsRegular`, `< 𝔠`-continuity is
equivalent to `¬ IsSomewhereSZ f`. -/
theorem isLtCardContinuous_continuum_iff_not_isSomewhereSZ {X : Type u} [MetricSpace X]
    [SeparableSpace X] (hreg : Cardinal.continuum.{u}.IsRegular) {f : X → ℝ} :
    IsLtCardContinuous Cardinal.continuum.{u} f ↔ ¬ IsSomewhereSZ f :=
  (isLtCardContinuous_continuum_iff_hasHCRP hreg).trans
    hasHCRP_continuumSubsets_iff_not_isSomewhereSZ

/-- On a separable metric space `X` assuming `Cardinal.continuum.IsRegular`, the three conditions
`IsLtCardContinuous Cardinal.continuum f`, `HasHCRP (continuumSubsets X) f`, and
`¬ IsSomewhereSZ f` are pairwise equivalent. -/
theorem fact_6_1_tfae {X : Type u} [MetricSpace X] [SeparableSpace X]
    (hreg : Cardinal.continuum.{u}.IsRegular) (f : X → ℝ) :
    List.TFAE [IsLtCardContinuous Cardinal.continuum.{u} f,
      HasHCRP (continuumSubsets X) f, ¬ IsSomewhereSZ f] := by
  tfae_have 1 → 2 := IsLtCardContinuous.hasHCRP_continuumSubsets hreg
  tfae_have 2 → 3 := hasHCRP_continuumSubsets_iff_not_isSomewhereSZ.mp
  tfae_have 3 → 1 := fun h ↦
    (hasHCRP_continuumSubsets_iff_not_isSomewhereSZ.mpr h).isLtCardContinuous_continuum
  tfae_finish

end Fact61

/-! ### 4. Universal `HasHSOP` on `[X]^𝔠` and separation from `HasHCRP` -/

section Proposition62

private lemma mem_Ico_div_floor {N : ℝ} (hN : 0 < N) (y : ℝ) :
    y ∈ Set.Ico ((⌊N * y⌋ : ℝ) / N) (((⌊N * y⌋ : ℝ) + 1) / N) :=
  ⟨(div_le_iff₀ hN).mpr (mul_comm N y ▸ Int.floor_le (N * y)),
    (lt_div_iff₀ hN).mpr (mul_comm N y ▸ Int.lt_floor_add_one (N * y))⟩

private lemma abs_sub_le_inv_of_mem_Ico {m : ℤ} {N y z : ℝ}
    (hy : y ∈ Set.Ico ((m : ℝ) / N) (((m : ℝ) + 1) / N))
    (hz : z ∈ Set.Ico ((m : ℝ) / N) (((m : ℝ) + 1) / N)) :
    |y - z| ≤ 1 / N := by
  have hdiv : ((m : ℝ) + 1) / N = (m : ℝ) / N + 1 / N := add_div (m : ℝ) 1 N
  rcases hy with ⟨hy₁, hy₂⟩; rcases hz with ⟨hz₁, hz₂⟩
  rw [hdiv] at hy₂ hz₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Every real-valued function `f : X → ℝ` on any topological space `X` satisfies the hereditary
small oscillation property `HasHSOP` with respect to `continuumSubsets X`. -/
theorem hasHSOP_continuumSubsets {X : Type u} [TopologicalSpace X] (f : X → ℝ) :
    HasHSOP (continuumSubsets X) f := by
  rw [hasHSOP_iff]; intro α hα A hA
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hα)
  let N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let B : ℤ → Set X := fun k ↦ A ∩ f ⁻¹' Set.Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)
  have hA_eq : (⋃ k : ℤ, B k) = A := Set.ext fun x ↦ by
    simp only [B, mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨_, hxA, _⟩ ↦ hxA, fun hxA ↦ ⟨⌊N * f x⌋, hxA, mem_Ico_div_floor hN_pos (f x)⟩⟩
  have hex : ∃ k : ℤ, #(B k) = Cardinal.continuum.{u} := by
    by_contra! hne
    have hunion_lt := card_iUnion_lt_continuum_of_countable fun k ↦
      lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset inter_subset_left).trans_eq hA) (hne k)
    exact lt_irrefl _ (hA ▸ hA_eq ▸ hunion_lt)
  obtain ⟨k, hk⟩ := hex
  refine ⟨B k, hk, inter_subset_left, fun x _ ↦ ?_⟩
  exact oscillationWithin_lt_of_forall_abs_sub_le (A := B k) (by positivity)
    (hn.trans (half_lt_self hα)) (fun _ hy _ hz ↦ abs_sub_le_inv_of_mem_Ico hy.2 hz.2) x

/-- The family of all functions `X → ℝ` satisfies `FamilyHasHSOP` on `continuumSubsets X`. -/
theorem familyHasHSOP_continuumSubsets (X : Type u) [TopologicalSpace X] :
    FamilyHasHSOP (continuumSubsets X) Set.univ :=
  (familyHasHSOP_iff _ _).mpr fun f _ ↦ hasHSOP_continuumSubsets f

/-- On any metric space `X` with `Cardinal.continuum ≤ #X`, the family `[X]^𝔠` is nonempty and
every function `f : X → ℝ` has the hereditary small oscillation property with respect to `[X]^𝔠`. -/
theorem proposition_6_2_part1 {X : Type u} [MetricSpace X]
    (hX : Cardinal.continuum.{u} ≤ #X) :
    (continuumSubsets X).Nonempty ∧ ∀ f : X → ℝ, HasHSOP (continuumSubsets X) f :=
  ⟨continuumSubsets_nonempty_iff.mpr hX, hasHSOP_continuumSubsets⟩

/-- On any separable metric space `X` with `Cardinal.continuum ≤ #X`, there exists a
Sierpiński–Zygmund function `f : X → ℝ` that satisfies `HasHSOP (continuumSubsets X) f` while
failing `HasHCRP (continuumSubsets X) f`. -/
theorem exists_isSierpinskiZygmund_hasHSOP_not_hasHCRP {X : Type u} [MetricSpace X]
    [SeparableSpace X] (hX : Cardinal.continuum.{u} ≤ #X) :
    ∃ f : X → ℝ, IsSierpinskiZygmund f ∧ HasHSOP (continuumSubsets X) f ∧
      ¬ HasHCRP (continuumSubsets X) f := by
  obtain ⟨f, hfSZ⟩ := exists_sierpinskiZygmund_of_continuum_le hX
  obtain ⟨P, hP⟩ := continuumSubsets_nonempty_iff.mpr hX
  refine ⟨f, isSierpinskiZygmund_iff.mpr hfSZ, hasHSOP_continuumSubsets f, fun hhcrp ↦ ?_⟩
  obtain ⟨Q, hQ_card, _, hQ_cont⟩ := (hasHCRP_iff _ _).mp hhcrp P hP
  exact hfSZ Q hQ_card hQ_cont

/-- On any separable metric space `X` with `Cardinal.continuum ≤ #X`, the properties `HasHSOP` and
`HasHCRP` with respect to `continuumSubsets X` are not equivalent across `f : X → ℝ`. -/
theorem not_forall_hasHSOP_iff_hasHCRP_continuumSubsets {X : Type u} [MetricSpace X]
    [SeparableSpace X] (hX : Cardinal.continuum.{u} ≤ #X) :
    ¬ (∀ f : X → ℝ, HasHSOP (continuumSubsets X) f ↔ HasHCRP (continuumSubsets X) f) := by
  intro hall
  obtain ⟨f, _, hhsop, hnhcrp⟩ := exists_isSierpinskiZygmund_hasHSOP_not_hasHCRP hX
  exact hnhcrp ((hall f).mp hhsop)

end Proposition62

/-! ### 5. Winning strategy for Player II in `G_1([X]^𝔠, f)` on Polish spaces and `ℝ` benchmarks -/

section Corollary63AndRealBenchmarks

private lemma hasWinningStrategyIIG1_continuumSubsets_of_union_bound {X : Type u}
    [TopologicalSpace X] [PolishSpace X]
    (hbound : ∀ B : ℕ × ℤ → Set X, (∀ p, #(B p) < Cardinal.continuum.{u}) →
      #(⋃ p, B p : Set X) < Cardinal.continuum.{u})
    (f : X → ℝ) : HasWinningStrategyIIG1 (continuumSubsets X) f := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have hX_le : #X ≤ Cardinal.continuum.{u} := card_le_continuum_of_separableSpace X
  let slice : Set X → ℕ → ℤ → Set X := fun P n m ↦
    P ∩ f ⁻¹' Set.Ico ((m : ℝ) / ((n : ℝ) + 1)) (((m : ℝ) + 1) / ((n : ℝ) + 1))
  let kern : Set X → ℕ → ℤ → Set X := fun P n m ↦ continuumCondensation (slice P n m)
  let bad : Set X → Set X := fun P ↦ ⋃ p : ℕ × ℤ, (slice P p.1 p.2 \ kern P p.1 p.2)
  have hgood_ne : ∀ P ∈ continuumSubsets X, (P \ bad P).Nonempty := fun P hP ↦ by
    rw [nonempty_iff_ne_empty]; intro hemp
    have hbad_lt : #(bad P) < Cardinal.continuum.{u} :=
      hbound _ fun p ↦ card_sdiff_continuumCondensation_lt_continuum (slice P p.1 p.2)
    exact (hP ▸ (Cardinal.mk_le_mk_of_subset (sdiff_eq_empty.mp hemp)).trans_lt hbad_lt).false
  let center : ∀ P ∈ continuumSubsets X, X := fun P hP ↦ (hgood_ne P hP).some
  have hcenter_mem (P : Set X) (hP : P ∈ continuumSubsets X) : center P hP ∈ P \ bad P :=
    (hgood_ne P hP).some_mem
  have hcenter_kern (P : Set X) (hP : P ∈ continuumSubsets X) (k : ℕ) :
      center P hP ∈ kern P k ⌊((k : ℝ) + 1) * f (center P hP)⌋ := by
    have hc := hcenter_mem P hP
    have hslice : center P hP ∈ slice P k ⌊((k : ℝ) + 1) * f (center P hP)⌋ :=
      ⟨hc.1, mem_Ico_div_floor (by positivity) (f (center P hP))⟩
    exact by_contra fun hnk ↦
      hc.2 (mem_iUnion.mpr ⟨(k, ⌊((k : ℝ) + 1) * f (center P hP)⌋), hslice, hnk⟩)
  let moveSet (P : Set X) (hP : P ∈ continuumSubsets X) (k : ℕ) : Set X :=
    kern P k ⌊((k : ℝ) + 1) * f (center P hP)⌋ ∩
      Metric.ball (center P hP) (1 / ((k : ℝ) + 1))
  have hmove_valid (P : Set X) (hP : P ∈ continuumSubsets X) (k : ℕ) :
      moveSet P hP k ∈ continuumSubsets X ∧ moveSet P hP k ⊆ P :=
    ⟨le_antisymm ((Cardinal.mk_set_le _).trans hX_le)
      (continuum_le_card_continuumCondensation_inter (hcenter_kern P hP k)
        (Metric.ball_mem_nhds _ (by positivity))),
      inter_subset_left.trans ((continuumCondensation_subset _).trans inter_subset_left)⟩
  let τ : Set X → List X → Set X := fun P xs ↦
    if hP : P ∈ continuumSubsets X then moveSet P hP xs.length else P
  rw [hasWinningStrategyIIG1_iff]
  refine ⟨τ, (isWinningStrategyIIG1_iff _ _ _).mpr
    ⟨(isValidStrategyIIG1_iff _ _).mpr fun P hP xs ↦ ?_, fun P hP x hleg ↦ ?_⟩⟩
  · dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hP)]; exact hmove_valid P hP xs.length
  · let x₀ : X := center P hP
    have hmem_move (k : ℕ) : x k ∈ moveSet P hP k := by
      have hk := (isLegalPlayIIG1_iff _ _ _).mp hleg k
      dsimp only [τ] at hk
      rwa [dite_eq_left_of_eq_true (eq_true hP), List.length_ofFn] at hk
    have htend {g : ℕ → X} {y : X} {d : X → X → ℝ}
        (hd : ∀ k, d (g k) y ≤ 1 / ((k : ℝ) + 1)) {ε : ℝ} (hε : 0 < ε) :
        ∃ N : ℕ, ∀ k ≥ N, d (g k) y < ε := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ lt_of_le_of_lt ((hd k).trans ?_) hN⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    rw [winsPlayII_iff]
    refine ⟨x₀, Metric.tendsto_atTop.mpr fun ε hε ↦ htend (d := dist)
      (fun k ↦ (Metric.mem_ball.mp (hmem_move k).2).le) hε,
      Metric.tendsto_atTop.mpr fun ε hε ↦ htend (d := fun a b ↦ dist (f a) (f b)) (fun k ↦ ?_) hε⟩
    rw [Real.dist_eq]
    exact abs_sub_le_inv_of_mem_Ico (continuumCondensation_subset _ (hmem_move k).1).2
      (mem_Ico_div_floor (N := (k : ℝ) + 1) (by positivity) (f x₀))

/-- On any Polish space `X` (without assuming `𝔠` is regular or `X` is uncountable), Player II has
a winning strategy in `G_1(continuumSubsets X, f)` for every `f : X → ℝ`. -/
theorem hasWinningStrategyIIG1_continuumSubsets {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (f : X → ℝ) : HasWinningStrategyIIG1 (continuumSubsets X) f :=
  hasWinningStrategyIIG1_continuumSubsets_of_union_bound
    (fun _ hB ↦ card_iUnion_lt_continuum_of_countable hB) f

/-- On any Polish space `X`, the single-point game `G_1(continuumSubsets X, f)` is determined for
every `f : X → ℝ`. -/
theorem isDeterminedG1_continuumSubsets {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (f : X → ℝ) : IsDeterminedG1 (continuumSubsets X) f :=
  (isDeterminedG1_iff _ _).mpr (Or.inr (hasWinningStrategyIIG1_continuumSubsets f))

/-- On any Polish space `X`, Player II has a winning strategy in the finite-block game
`G_{<ω}(continuumSubsets X, f)` for every `f : X → ℝ`. -/
theorem hasWinningStrategyIIGFin_continuumSubsets {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (f : X → ℝ) : HasWinningStrategyIIGFin (continuumSubsets X) f := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact (hasWinningStrategyIIG1_continuumSubsets f).hasWinningStrategyIIGFin

/-- On any Polish space `X`, the finite-block game `G_{<ω}(continuumSubsets X, f)` is determined
for every `f : X → ℝ`. -/
theorem isDeterminedGFin_continuumSubsets {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (f : X → ℝ) : IsDeterminedGFin (continuumSubsets X) f :=
  (isDeterminedGFin_iff _ _).mpr (Or.inr (hasWinningStrategyIIGFin_continuumSubsets f))

/-- Assuming `Cardinal.continuum.IsRegular` and that `X` is an uncountable Polish space, the family
`[X]^𝔠` is nonempty, `G_1([X]^𝔠, f)` is determined, and Player II has a winning strategy in
`G_1([X]^𝔠, f)` for every `f : X → ℝ`. -/
theorem corollary_6_3 {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (hreg : Cardinal.continuum.{u}.IsRegular) (hunc : ¬ (Set.univ : Set X).Countable)
    (f : X → ℝ) :
    (continuumSubsets X).Nonempty ∧ IsDeterminedG1 (continuumSubsets X) f ∧
      HasWinningStrategyIIG1 (continuumSubsets X) f := by
  have hne : (continuumSubsets X).Nonempty := by
    borelize X; exact ⟨Set.univ, MeasurableSet.univ.mk_eq_continuum_of_not_countable hunc⟩
  have hwin : HasWinningStrategyIIG1 (continuumSubsets X) f := by
    refine hasWinningStrategyIIG1_continuumSubsets_of_union_bound (fun B hB ↦ ?_) f
    have hidx_lt : #(ULift.{u} (ℕ × ℤ)) < Cardinal.continuum.{u} := by
      have hcnt : #(ULift.{u} (ℕ × ℤ)) ≤ Cardinal.aleph0 := by
        rw [Cardinal.mk_uLift, Cardinal.lift_le_aleph0]; exact Cardinal.mk_le_aleph0
      exact hcnt.trans_lt Cardinal.aleph0_lt_continuum
    have heq : (⋃ p : ℕ × ℤ, B p) = ⋃ q : ULift.{u} (ℕ × ℤ), B q.down := Set.ext fun x ↦
      ⟨fun h ↦ let ⟨p, hp⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨ULift.up p, hp⟩,
        fun h ↦ let ⟨q, hq⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨q.down, hq⟩⟩
    rw [heq]
    exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg hidx_lt).mpr fun q ↦ hB q.down
  exact ⟨hne, (isDeterminedG1_iff _ _).mpr (Or.inr hwin), hwin⟩

/-- `Cardinal.ContinuumHypothesis` implies that `Cardinal.continuum` is a regular cardinal in every
universe `u`. -/
theorem isRegular_continuum_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) :
    Cardinal.continuum.{u}.IsRegular :=
  (Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH) ▸ Cardinal.isRegular_aleph_one

/-- Under `Cardinal.ContinuumHypothesis` on any separable metric space `X`, countable continuity,
`< 𝔠`-continuity, `HasHCRP (continuumSubsets X) f`, and `¬ IsSomewhereSZ f` are all equivalent. -/
theorem isCountablyContinuous_tfae_of_continuumHypothesis {X : Type u} [MetricSpace X]
    [SeparableSpace X] (hCH : Cardinal.ContinuumHypothesis) (f : X → ℝ) :
    List.TFAE [IsCountablyContinuous f, IsLtCardContinuous Cardinal.continuum.{u} f,
      HasHCRP (continuumSubsets X) f, ¬ IsSomewhereSZ f] := by
  tfae_have 1 ↔ 2 := (isLtCardContinuous_continuum_iff_isCountablyContinuous hCH).symm
  tfae_have 2 → 3 :=
    IsLtCardContinuous.hasHCRP_continuumSubsets (isRegular_continuum_of_continuumHypothesis hCH)
  tfae_have 3 → 4 := hasHCRP_continuumSubsets_iff_not_isSomewhereSZ.mp
  tfae_have 4 → 2 := fun h ↦
    (hasHCRP_continuumSubsets_iff_not_isSomewhereSZ.mpr h).isLtCardContinuous_continuum
  tfae_finish

/-- `(Set.univ : Set ℝ)` is uncountable. -/
theorem not_countable_univ_real : ¬ (Set.univ : Set ℝ).Countable := Cardinal.not_countable_real

/-- Concrete specialization on `ℝ`: under `Cardinal.continuum.{0}.IsRegular`, `< 𝔠`-continuity,
`HasHCRP (continuumSubsets ℝ) f`, and `¬ IsSomewhereSZ f` are equivalent for every `f : ℝ → ℝ`. -/
theorem fact_6_1_real_tfae (hreg : Cardinal.continuum.{0}.IsRegular) (f : ℝ → ℝ) :
    List.TFAE [IsLtCardContinuous Cardinal.continuum.{0} f,
      HasHCRP (continuumSubsets ℝ) f, ¬ IsSomewhereSZ f] :=
  fact_6_1_tfae hreg f

/-- Concrete specialization on `ℝ`: `[ℝ]^𝔠` is nonempty, every `f : ℝ → ℝ` satisfies
`HasHSOP (continuumSubsets ℝ) f`, and there exists a Sierpiński–Zygmund function `f : ℝ → ℝ`
satisfying `HasHSOP (continuumSubsets ℝ) f` and `¬ HasHCRP (continuumSubsets ℝ) f`. -/
theorem proposition_6_2_real :
    (continuumSubsets ℝ).Nonempty ∧ (∀ f : ℝ → ℝ, HasHSOP (continuumSubsets ℝ) f) ∧
      ∃ f : ℝ → ℝ, IsSierpinskiZygmund f ∧ HasHSOP (continuumSubsets ℝ) f ∧
        ¬ HasHCRP (continuumSubsets ℝ) f :=
  ⟨(proposition_6_2_part1 Cardinal.mk_real.symm.le).1, hasHSOP_continuumSubsets,
    exists_isSierpinskiZygmund_hasHSOP_not_hasHCRP Cardinal.mk_real.symm.le⟩

/-- Concrete specialization on `ℝ` under `Cardinal.continuum.{0}.IsRegular`: `[ℝ]^𝔠` is nonempty,
`G_1([ℝ]^𝔠, f)` is determined, and Player II has a winning strategy in `G_1([ℝ]^𝔠, f)` for every
`f : ℝ → ℝ`. -/
theorem corollary_6_3_real (hreg : Cardinal.continuum.{0}.IsRegular) (f : ℝ → ℝ) :
    (continuumSubsets ℝ).Nonempty ∧ IsDeterminedG1 (continuumSubsets ℝ) f ∧
      HasWinningStrategyIIG1 (continuumSubsets ℝ) f :=
  corollary_6_3 hreg not_countable_univ_real f

/-- Concrete specialization on `ℝ` under `Cardinal.ContinuumHypothesis`, discharging regularity of
`𝔠` via `ℵ₁`. -/
theorem corollary_6_3_real_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis)
    (f : ℝ → ℝ) :
    (continuumSubsets ℝ).Nonempty ∧ IsDeterminedG1 (continuumSubsets ℝ) f ∧
      HasWinningStrategyIIG1 (continuumSubsets ℝ) f :=
  corollary_6_3 (isRegular_continuum_of_continuumHypothesis hCH) not_countable_univ_real f

end Corollary63AndRealBenchmarks

end Papers.arxiv_2405_15263

end
