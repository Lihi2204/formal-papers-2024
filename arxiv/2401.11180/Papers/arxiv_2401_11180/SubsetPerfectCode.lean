module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, "Generalized
   Cayley graphs and perfect code", arXiv:2401.11180, https://arxiv.org/abs/2401.11180. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.PerfectCode
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedCayley
public import PaperLib.Combinatorics.TotalDomination.PerfectCode
public import Mathlib.GroupTheory.Complement

/-!
# Subset and Subgroup Perfect Codes in Generalized Cayley Graphs

Formalization of Sections 1 and 2 (initial characterizations and subgroup transversals) of
Liao Qianfen and Liu Weijun, *Generalized Cayley graphs and perfect code* (`arXiv:2401.11180`),
over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Subgroup code predicates and generalized Cayley transversals**:
  `Papers.«arxiv-2401.11180».IsSubgroupPerfectCode`,
  `Papers.«arxiv-2401.11180».IsSubgroupTotalPerfectCode`,
  `Papers.«arxiv-2401.11180».IsGenCayleyTransversal`.
- **Subset characterizations**:
  `Papers.«arxiv-2401.11180».atMostOneAdj_tfae`,
  `Papers.«arxiv-2401.11180».atMostOneAdj_tfae_of_nonempty`,
  `Papers.«arxiv-2401.11180».exists_adj_compl_iff_subset_iUnion`,
  `Papers.«arxiv-2401.11180».isIndepSet_genCayley_tfae`,
  `Papers.«arxiv-2401.11180».isPerfectCode_genCayley_iff_partition`,
  `Papers.«arxiv-2401.11180».isPerfectCode_genCayley_tfae_of_finite`,
  `Papers.«arxiv-2401.11180».isPerfectCode_genCayley_tfae_of_finite_nonempty`.
- **Subgroup invariance and coset representatives**:
  `Papers.«arxiv-2401.11180».disjoint_image_subgroup_of_isPerfectCode`,
  `Papers.«arxiv-2401.11180».map_subgroup_eq_of_isPerfectCode`,
  `Papers.«arxiv-2401.11180».isPerfectCode_subgroup_iff`,
  `Papers.«arxiv-2401.11180».isComplement_left_of_isPerfectCode_subgroup`,
  `Papers.«arxiv-2401.11180».isSubgroupPerfectCode_iff_exists_transversal`,
  `Papers.«arxiv-2401.11180».notMem_subgroup_of_mem_genCayleyNonInvolutiveSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.11180`):
- Section 1 (`main.tex:81-95`): `IsSubgroupPerfectCode`, `IsSubgroupTotalPerfectCode`.
- Lemma 2.1 (`\label{lem1}`, `main.tex:101-137`): `atMostOneAdj_tfae`,
  `atMostOneAdj_tfae_of_nonempty`.
- Lemma 2.2 (`\label{lem2}`, `main.tex:139-142`): `exists_adj_compl_iff_subset_iUnion`.
- Lemma 2.3 (`\label{lem3}`, `main.tex:144-147`): `isIndepSet_genCayley_tfae`.
- Lemma 2.4 (`\label{lem4}`, `main.tex:151-172`): `isPerfectCode_genCayley_iff_partition`,
  `isPerfectCode_genCayley_tfae_of_finite`, `isPerfectCode_genCayley_tfae_of_finite_nonempty`.
- Proposition 2.5 (`\label{pro1}`, `main.tex:176-189`):
  `disjoint_image_subgroup_of_isPerfectCode`, `map_subgroup_eq_of_isPerfectCode`.
- Corollary 2.6 (`\label{cor1}`, `main.tex:191-194`): `isPerfectCode_subgroup_iff`.
- Remark 2.7 (`main.tex:197-209`): `isComplement_left_of_isPerfectCode_subgroup`.
- Definition 2.8 (`main.tex:211-213`): `IsGenCayleyTransversal`,
  `isSubgroupPerfectCode_iff_exists_transversal`.
- Remark 2.9 (`main.tex:217-221`): `notMem_subgroup_of_mem_genCayleyNonInvolutiveSet`.

## Formalization notes

1. Lemma 2.1(iii) (`main.tex:110`) states `(\alpha(X^{-1})\alpha(X))\cap(SS^{-1})=\{e\}`, which
   fails when `X` or `S` is empty (`\emptyset \ne \{e\}`). `atMostOneAdj_tfae` uses
   `\subseteq \{1\}` unconditionally, and `atMostOneAdj_tfae_of_nonempty` proves `= \{1\}` when `X`
   and `S` are nonempty.
2. Lemma 2.4(iii) (`main.tex:160`) states `(\alpha(X^{-1})\alpha(X))\cap(SS^{-1})=\emptyset`, which
   fails whenever `X` and `S` are nonempty because `1` lies in both factors. The repaired
   characterization replaces `= \emptyset` with `\subseteq \{1\}` (equivalently `= \{1\}` when `X`
   and `S` are nonempty); compiling counterexamples are proved in `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2401_11180

open Pointwise SimpleGraph

/-! ### 1. Definitions and Basic Pointwise Helpers -/

section Definitions

variable {G : Type*} [Group G]

/-- A subgroup `H ≤ G` is a **subgroup perfect code** of `G` with respect to `α : MulAut G` if
there exists an `α`-generalized Cayley subset `S` such that `(H : Set G)` is a perfect code of
`SimpleGraph.genCayley S α`. -/
def IsSubgroupPerfectCode (α : MulAut G) (H : Subgroup G) : Prop :=
  ∃ S : Set G, MulAut.IsGenCayleySubset α S ∧ (genCayley S α).IsPerfectCode (H : Set G)

@[simp, grind =]
theorem isSubgroupPerfectCode_iff {α : MulAut G} {H : Subgroup G} :
    IsSubgroupPerfectCode α H ↔
      ∃ S : Set G, MulAut.IsGenCayleySubset α S ∧ (genCayley S α).IsPerfectCode (H : Set G) :=
  Iff.rfl

/-- Definitional unfolding of `IsSubgroupPerfectCode`. -/
theorem isSubgroupPerfectCode_def (α : MulAut G) (H : Subgroup G) :
    IsSubgroupPerfectCode α H =
      (∃ S : Set G, MulAut.IsGenCayleySubset α S ∧ (genCayley S α).IsPerfectCode (H : Set G)) :=
  propext isSubgroupPerfectCode_iff

/-- A subgroup `H ≤ G` is a **subgroup total perfect code** of `G` with respect to `α : MulAut G`
if there exists an `α`-generalized Cayley subset `S` such that `(H : Set G)` is a total perfect
code of `SimpleGraph.genCayley S α`. -/
def IsSubgroupTotalPerfectCode (α : MulAut G) (H : Subgroup G) : Prop :=
  ∃ S : Set G, MulAut.IsGenCayleySubset α S ∧ (genCayley S α).IsTotalPerfectCode (H : Set G)

@[simp, grind =]
theorem isSubgroupTotalPerfectCode_iff {α : MulAut G} {H : Subgroup G} :
    IsSubgroupTotalPerfectCode α H ↔
      ∃ S : Set G,
        MulAut.IsGenCayleySubset α S ∧ (genCayley S α).IsTotalPerfectCode (H : Set G) :=
  Iff.rfl

/-- Definitional unfolding of `IsSubgroupTotalPerfectCode`. -/
theorem isSubgroupTotalPerfectCode_def (α : MulAut G) (H : Subgroup G) :
    IsSubgroupTotalPerfectCode α H =
      (∃ S : Set G,
        MulAut.IsGenCayleySubset α S ∧ (genCayley S α).IsTotalPerfectCode (H : Set G)) :=
  propext isSubgroupTotalPerfectCode_iff

/-- A subset `T ⊆ G` is a **generalized Cayley transversal** of a subgroup `H ≤ G` with respect
to `α : MulAut G` if `1 ∈ T`, `T \ {1}` is an `α`-generalized Cayley subset, and `T` is a right
transversal (`Subgroup.IsComplement (H : Set G) T`) of `H` in `G`. -/
def IsGenCayleyTransversal (α : MulAut G) (H : Subgroup G) (T : Set G) : Prop :=
  (1 : G) ∈ T ∧ MulAut.IsGenCayleySubset α (T \ {1}) ∧ Subgroup.IsComplement (H : Set G) T

@[simp, grind =]
theorem isGenCayleyTransversal_iff {α : MulAut G} {H : Subgroup G} {T : Set G} :
    IsGenCayleyTransversal α H T ↔
      (1 : G) ∈ T ∧ MulAut.IsGenCayleySubset α (T \ {1}) ∧ Subgroup.IsComplement (H : Set G) T :=
  Iff.rfl

/-- Definitional unfolding of `IsGenCayleyTransversal`. -/
theorem isGenCayleyTransversal_def (α : MulAut G) (H : Subgroup G) (T : Set G) :
    IsGenCayleyTransversal α H T =
      ((1 : G) ∈ T ∧ MulAut.IsGenCayleySubset α (T \ {1}) ∧
        Subgroup.IsComplement (H : Set G) T) :=
  propext isGenCayleyTransversal_iff

/-- For an `α`-generalized Cayley subset `S`, `insert 1 S` is a generalized Cayley transversal of
`H` if and only if `Subgroup.IsComplement (H : Set G) (insert 1 S)`. -/
theorem isGenCayleyTransversal_insert_one_iff {α : MulAut G} {H : Subgroup G} {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) :
    IsGenCayleyTransversal α H (insert 1 S) ↔ Subgroup.IsComplement (H : Set G) (insert 1 S) := by
  have hsdiff : insert (1 : G) S \ {1} = S := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hx, hne⟩
      · exact absurd rfl hne
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun h1 ↦ hs.one_notMem (h1 ▸ hx)⟩
  rw [isGenCayleyTransversal_iff, hsdiff]
  exact ⟨fun ⟨_, _, hcomp⟩ ↦ hcomp, fun hcomp ↦ ⟨Set.mem_insert 1 S, hs, hcomp⟩⟩

end Definitions

section PointwiseHelpers

variable {G : Type*} [Group G]

private lemma mem_alpha_mul_singleton_iff (α : MulAut G) (X : Set G) (s v : G) :
    v ∈ (α '' X) * {s} ↔ ∃ x ∈ X, α x * s = v := by
  simp only [Set.mem_mul, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨α x, ⟨x, hx, rfl⟩, s, rfl, rfl⟩

private lemma alpha_mul_singleton_eq_image (α : MulAut G) (X : Set G) (s : G) :
    (α '' X) * {s} = (fun x ↦ α x * s) '' X := by
  ext v
  rw [mem_alpha_mul_singleton_iff, Set.mem_image]

private lemma card_alpha_mul_singleton (α : MulAut G) (X : Set G) (s : G) :
    Nat.card ((α '' X) * ({s} : Set G)) = Nat.card X := by
  rw [alpha_mul_singleton_eq_image]
  refine Nat.card_congr (Equiv.Set.imageOfInjOn (fun x ↦ α x * s) X ?_).symm
  intro x _ y _ hxy
  exact α.injective (mul_right_cancel hxy)

private lemma mem_alpha_inv_mul_alpha_iff (α : MulAut G) (X : Set G) (z : G) :
    z ∈ (α '' X⁻¹) * (α '' X) ↔ ∃ x₁ ∈ X, ∃ x₂ ∈ X, (α x₁)⁻¹ * α x₂ = z := by
  simp only [Set.mem_mul, Set.mem_image, Set.mem_inv]
  constructor
  · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
    refine ⟨y₁⁻¹, hy₁, x₂, hx₂, ?_⟩
    rw [map_inv, inv_inv]
  · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    refine ⟨α x₁⁻¹, ⟨x₁⁻¹, by simpa using hx₁, rfl⟩, α x₂, ⟨x₂, hx₂, rfl⟩, ?_⟩
    rw [map_inv]

private lemma mem_alpha_inv_mul_self_iff (α : MulAut G) (X : Set G) (z : G) :
    z ∈ (α '' X⁻¹) * X ↔ ∃ x₁ ∈ X, ∃ x₂ ∈ X, (α x₁)⁻¹ * x₂ = z := by
  simp only [Set.mem_mul, Set.mem_image, Set.mem_inv]
  constructor
  · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, x₂, hx₂, rfl⟩
    refine ⟨y₁⁻¹, hy₁, x₂, hx₂, ?_⟩
    rw [map_inv, inv_inv]
  · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    refine ⟨α x₁⁻¹, ⟨x₁⁻¹, by simpa using hx₁, rfl⟩, x₂, hx₂, ?_⟩
    rw [map_inv]

private lemma mem_mul_inv_iff (S : Set G) (z : G) :
    z ∈ S * S⁻¹ ↔ ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ * s₂⁻¹ = z := by
  simp only [Set.mem_mul, Set.mem_inv]
  constructor
  · rintro ⟨s₁, hs₁, y, hy, rfl⟩
    exact ⟨s₁, hs₁, y⁻¹, hy, by rw [inv_inv]⟩
  · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact ⟨s₁, hs₁, s₂⁻¹, by simpa using hs₂, rfl⟩

end PointwiseHelpers

/-! ### 2. Subset Perfect Code Characterizations -/

section SubsetCharacterizations

variable {G : Type*} [Group G]

/-- For an involution `α` (`α ^ 2 = 1`) and `α`-generalized Cayley subset `S`, every vertex of
`genCayley S α` has at most one neighbor in `X` iff the coset translates `α(X) * {s}` (`s ∈ S`)
are pairwise disjoint, iff `((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1}`. -/
theorem atMostOneAdj_tfae {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) (X : Set G) :
    List.TFAE
      [ ∀ g : G, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
          (genCayley S α).Adj g x₁ → (genCayley S α).Adj g x₂ → x₁ = x₂,
        ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint ((α '' X) * {s₁}) ((α '' X) * {s₂}),
        ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1} ] := by
  tfae_have 1 → 2 := by
    intro h s₁ hs₁ s₂ hs₂ hne
    rw [Set.disjoint_left]
    intro g hg₁ hg₂
    rw [mem_alpha_mul_singleton_iff] at hg₁ hg₂
    obtain ⟨x₁, hx₁, hgx₁⟩ := hg₁
    obtain ⟨x₂, hx₂, hgx₂⟩ := hg₂
    have hadj₁ : (genCayley S α).Adj g x₁ := by
      rw [adj_comm, genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs]
      exact ⟨s₁, hs₁, hgx₁.symm⟩
    have hadj₂ : (genCayley S α).Adj g x₂ := by
      rw [adj_comm, genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs]
      exact ⟨s₂, hs₂, hgx₂.symm⟩
    have hx_eq : x₁ = x₂ := h g x₁ hx₁ x₂ hx₂ hadj₁ hadj₂
    subst hx_eq
    exact hne (mul_left_cancel (hgx₁.trans hgx₂.symm))
  tfae_have 2 → 3 := by
    intro h z ⟨hzX, hzS⟩
    rw [mem_alpha_inv_mul_alpha_iff] at hzX
    rw [mem_mul_inv_iff] at hzS
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hzX
    obtain ⟨s₁, hs₁, s₂, hs₂, hEq⟩ := hzS
    have hmul : α x₁ * s₁ = α x₂ * s₂ := by
      calc α x₁ * s₁ = α x₁ * ((s₁ * s₂⁻¹) * s₂) := by simp [mul_assoc]
        _ = α x₁ * (((α x₁)⁻¹ * α x₂) * s₂) := by rw [hEq]
        _ = α x₂ * s₂ := by simp [← mul_assoc]
    have hs_eq : s₁ = s₂ := by
      by_contra hne
      have hmem₁ : α x₁ * s₁ ∈ (α '' X) * {s₁} :=
        (mem_alpha_mul_singleton_iff α X s₁ (α x₁ * s₁)).mpr ⟨x₁, hx₁, rfl⟩
      have hmem₂ : α x₁ * s₁ ∈ (α '' X) * {s₂} :=
        (mem_alpha_mul_singleton_iff α X s₂ (α x₁ * s₁)).mpr ⟨x₂, hx₂, hmul.symm⟩
      exact Set.disjoint_left.mp (h s₁ hs₁ s₂ hs₂ hne) hmem₁ hmem₂
    subst hs_eq
    simp only [Set.mem_singleton_iff, ← hEq, mul_inv_cancel]
  tfae_have 3 → 1 := by
    intro h g x₁ hx₁ x₂ hx₂ hadj₁ hadj₂
    rw [adj_comm, genCayley_adj_of_isGenCayleySubset hα hs] at hadj₁ hadj₂
    have hmemX : (α x₁)⁻¹ * α x₂ ∈ (α '' X⁻¹) * (α '' X) :=
      (mem_alpha_inv_mul_alpha_iff α X _).mpr ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have hmemS : (α x₁)⁻¹ * α x₂ ∈ S * S⁻¹ := by
      refine (mem_mul_inv_iff S _).mpr ⟨(α x₁)⁻¹ * g, hadj₁, (α x₂)⁻¹ * g, hadj₂, ?_⟩
      simp [mul_assoc]
    have h1 : (α x₁)⁻¹ * α x₂ = 1 := Set.mem_singleton_iff.mp (h ⟨hmemX, hmemS⟩)
    exact α.injective (inv_mul_eq_one.mp h1)
  tfae_finish

/-- When `X` and `S` are nonempty, the intersection condition in `atMostOneAdj_tfae` strengthens to
exact equality `((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = {1}`. -/
theorem atMostOneAdj_tfae_of_nonempty {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) {X : Set G} (hX : X.Nonempty) (hS : S.Nonempty) :
    List.TFAE
      [ ∀ g : G, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
          (genCayley S α).Adj g x₁ → (genCayley S α).Adj g x₂ → x₁ = x₂,
        ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint ((α '' X) * {s₁}) ((α '' X) * {s₂}),
        ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = {1} ] := by
  have h13 := (atMostOneAdj_tfae hα hs X).out 1 3
  have h12 := (atMostOneAdj_tfae hα hs X).out 1 2
  have hsub : (1 : G) ∈ ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨s, hs0⟩ := hS
    refine ⟨(mem_alpha_inv_mul_alpha_iff α X 1).mpr ⟨x, hx, x, hx, inv_mul_cancel _⟩,
      (mem_mul_inv_iff S 1).mpr ⟨s, hs0, s, hs0, mul_inv_cancel _⟩⟩
  have heq_iff :
      ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1} ↔
        ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = {1} :=
    ⟨fun h ↦ Set.Subset.antisymm h (Set.singleton_subset_iff.mpr hsub), fun h ↦ h.subset⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13.trans heq_iff
  tfae_finish

/-- Every vertex in `Xᶜ` is adjacent to at least one vertex in `X` in `genCayley S α` (for
`α ^ 2 = 1` and `IsGenCayleySubset α S`) iff `Xᶜ ⊆ ⋃ s ∈ S, (α '' X) * {s}`. -/
theorem exists_adj_compl_iff_subset_iUnion {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) (X : Set G) :
    (∀ v ∈ Xᶜ, ∃ x ∈ X, (genCayley S α).Adj v x) ↔ Xᶜ ⊆ ⋃ s ∈ S, (α '' X) * {s} := by
  refine forall₂_congr fun v _ ↦ ?_
  simp only [Set.mem_iUnion, mem_alpha_mul_singleton_iff]
  constructor
  · rintro ⟨x, hx, hadj⟩
    rw [adj_comm, genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs] at hadj
    obtain ⟨s, hs0, hvs⟩ := hadj
    exact ⟨s, hs0, x, hx, hvs.symm⟩
  · rintro ⟨s, hs0, x, hx, hvx⟩
    refine ⟨x, hx, ?_⟩
    rw [adj_comm, genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs]
    exact ⟨s, hs0, hvx.symm⟩

/-- For `α ^ 2 = 1` and `IsGenCayleySubset α S`, `X` is an independent set of `genCayley S α` iff
`Disjoint X ((α '' X) * {s})` for all `s ∈ S`, iff `Disjoint ((α '' X⁻¹) * X) S`. -/
theorem isIndepSet_genCayley_tfae {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) (X : Set G) :
    List.TFAE
      [ (genCayley S α).IsIndepSet X,
        ∀ s ∈ S, Disjoint X ((α '' X) * {s}),
        Disjoint ((α '' X⁻¹) * X) S ] := by
  tfae_have 1 → 2 := by
    intro hindep s hs0
    rw [Set.disjoint_left]
    intro v hvX hvs
    rw [mem_alpha_mul_singleton_iff] at hvs
    obtain ⟨x, hx, rfl⟩ := hvs
    have hadj : (genCayley S α).Adj x (α x * s) :=
      (genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs x _).mpr ⟨s, hs0, rfl⟩
    exact hindep hx hvX hadj.ne hadj
  tfae_have 2 → 3 := by
    intro h
    rw [Set.disjoint_left]
    intro s hsX hsS
    rw [mem_alpha_inv_mul_self_iff] at hsX
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hsX
    have hmem : x₂ ∈ (α '' X) * {((α x₁)⁻¹ * x₂)} :=
      (mem_alpha_mul_singleton_iff α X _ x₂).mpr ⟨x₁, hx₁, mul_inv_cancel_left (α x₁) x₂⟩
    exact Set.disjoint_left.mp (h _ hsS) hx₂ hmem
  tfae_have 3 → 1 := by
    intro h x₁ hx₁ x₂ hx₂ _ hadj
    rw [genCayley_adj_of_isGenCayleySubset hα hs] at hadj
    have hmem : (α x₁)⁻¹ * x₂ ∈ (α '' X⁻¹) * X :=
      (mem_alpha_inv_mul_self_iff α X _).mpr ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    exact Set.disjoint_left.mp h hmem hadj
  tfae_finish

/-- Over an arbitrary group `G` with `α ^ 2 = 1` and `IsGenCayleySubset α S`, `X` is a perfect code
of `genCayley S α` iff `X` and the translates `(α '' X) * {s}` (`s ∈ S`) are pairwise disjoint and
cover `G`. -/
theorem isPerfectCode_genCayley_iff_partition {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) (X : Set G) :
    (genCayley S α).IsPerfectCode X ↔
      (∀ s ∈ S, Disjoint X ((α '' X) * {s})) ∧
        S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) ∧
        (X ∪ ⋃ s ∈ S, (α '' X) * {s}) = Set.univ := by
  have hAtMost := (atMostOneAdj_tfae hα hs X).out 1 2
  have hIndep := (isIndepSet_genCayley_tfae hα hs X).out 1 2
  have hCov := exists_adj_compl_iff_subset_iUnion hα hs X
  rw [isPerfectCode_iff]
  constructor
  · rintro ⟨hind, huniq⟩
    have hdisjX : ∀ s ∈ S, Disjoint X ((α '' X) * {s}) := hIndep.mp hind
    have hatmost : ∀ g : G, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
        (genCayley S α).Adj g x₁ → (genCayley S α).Adj g x₂ → x₁ = x₂ :=
        fun g x₁ hx₁ x₂ hx₂ h₁ h₂ ↦ by
      by_cases hg : g ∈ X
      · exact absurd h₁ fun ha ↦ hind hg hx₁ ha.ne ha
      · obtain ⟨c, -, hcuniq⟩ := huniq g hg
        exact (hcuniq x₁ ⟨hx₁, h₁⟩).trans (hcuniq x₂ ⟨hx₂, h₂⟩).symm
    have hdisjS : S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) :=
      fun s₁ hs₁ s₂ hs₂ hne ↦ hAtMost.mp hatmost s₁ hs₁ s₂ hs₂ hne
    have hcov_compl : Xᶜ ⊆ ⋃ s ∈ S, (α '' X) * {s} := hCov.mp fun v hv ↦ by
      obtain ⟨c, ⟨hc, hadj⟩, -⟩ := huniq v hv
      exact ⟨c, hc, hadj⟩
    refine ⟨hdisjX, hdisjS, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
    by_cases hv : v ∈ X
    · exact Or.inl hv
    · exact Or.inr (hcov_compl hv)
  · rintro ⟨hdisjX, hdisjS, huniv⟩
    refine ⟨hIndep.mpr hdisjX, fun v hv ↦ ?_⟩
    have hv' : v ∈ ⋃ s ∈ S, (α '' X) * {s} := by
      have hu : v ∈ X ∪ ⋃ s ∈ S, (α '' X) * {s} := huniv ▸ Set.mem_univ v
      exact hu.resolve_left hv
    obtain ⟨x, hx, hadj⟩ := hCov.mpr (fun w hw ↦ by
      have hu : w ∈ X ∪ ⋃ s ∈ S, (α '' X) * {s} := huniv ▸ Set.mem_univ w
      exact hu.resolve_left hw) v hv
    refine ⟨x, ⟨hx, hadj⟩, fun y ⟨hy, hyadj⟩ ↦ ?_⟩
    exact hAtMost.mpr (fun s₁ hs₁ s₂ hs₂ hne ↦ hdisjS hs₁ hs₂ hne) v y hy x hx hyadj hadj

private lemma ncard_union_iUnion_eq_of_partition {α : MulAut G} [Finite G] {S X : Set G}
    (hdisjX : ∀ s ∈ S, Disjoint X ((α '' X) * {s}))
    (hdisjS : S.PairwiseDisjoint (fun s ↦ (α '' X) * {s})) :
    (X ∪ ⋃ s ∈ S, (α '' X) * {s}).ncard = X.ncard * (S.ncard + 1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let SF : Finset G := S.toFinset
  have hSF : (SF : Set G) = S := Set.coe_toFinset S
  have hdisjU : Disjoint X (⋃ s ∈ S, (α '' X) * {s}) := by
    rw [Set.disjoint_iUnion₂_right]
    exact hdisjX
  have hU_coe : (⋃ s ∈ S, (α '' X) * {s}) =
      ((SF.biUnion fun s ↦ ((α '' X) * {s}).toFinset : Finset G) : Set G) := by
    ext v
    simp [SF]
  have hncardU : (⋃ s ∈ S, (α '' X) * {s}).ncard = X.ncard * S.ncard := by
    rw [hU_coe, Set.ncard_coe_finset, Finset.card_biUnion]
    · have hconst : ∀ s ∈ SF, ((α '' X) * ({s} : Set G)).toFinset.card = X.ncard := fun s _ ↦ by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, card_alpha_mul_singleton,
          Nat.card_coe_set_eq]
      have hSFcard : SF.card = S.ncard := by rw [← Set.ncard_coe_finset SF, hSF]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hSFcard, mul_comm]
    · intro s hs t ht hne
      dsimp only [Function.onFun]
      rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
      exact hdisjS (hSF ▸ hs) (hSF ▸ ht) hne
  rw [Set.ncard_union_eq hdisjU, hncardU]
  ring

/-- On a finite group `G` (with `α ^ 2 = 1` and `IsGenCayleySubset α S`), equivalence between
`X` being a perfect code of `genCayley S α`, `{X, α(X)s | s ∈ S}` partitioning `G`, and
`Nat.card G = Nat.card X * (S.ncard + 1) ∧ Disjoint ((α '' X⁻¹) * X) S ∧
((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1}`. -/
theorem isPerfectCode_genCayley_tfae_of_finite [Finite G] {α : MulAut G} (hα : α ^ 2 = 1)
    {S : Set G} (hs : MulAut.IsGenCayleySubset α S) (X : Set G) :
    List.TFAE
      [ (genCayley S α).IsPerfectCode X,
        (∀ s ∈ S, Disjoint X ((α '' X) * {s})) ∧
          S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) ∧
          (X ∪ ⋃ s ∈ S, (α '' X) * {s}) = Set.univ,
        Nat.card G = Nat.card X * (S.ncard + 1) ∧
          Disjoint ((α '' X⁻¹) * X) S ∧
          ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1} ] := by
  have h12 := isPerfectCode_genCayley_iff_partition hα hs X
  have hInd := (isIndepSet_genCayley_tfae hα hs X).out 2 3
  have hDis := (atMostOneAdj_tfae hα hs X).out 2 3
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 3 := by
    rintro ⟨hdisjX, hdisjS, huniv⟩
    have hcard : Nat.card G = Nat.card X * (S.ncard + 1) := by
      rw [← Set.ncard_univ (α := G), ← huniv, ncard_union_iUnion_eq_of_partition hdisjX hdisjS,
        Nat.card_coe_set_eq]
    have hdsj : S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) := hdisjS
    refine ⟨hcard, hInd.mp hdisjX, hDis.mp fun s₁ hs₁ s₂ hs₂ hne ↦ hdsj hs₁ hs₂ hne⟩
  tfae_have 3 → 2 := by
    rintro ⟨hcard, hdisj_ind, hsub_one⟩
    have hdisjX : ∀ s ∈ S, Disjoint X ((α '' X) * {s}) := hInd.mpr hdisj_ind
    have hdisjS : S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) :=
      fun s₁ hs₁ s₂ hs₂ hne ↦ hDis.mpr hsub_one s₁ hs₁ s₂ hs₂ hne
    refine ⟨hdisjX, hdisjS, ?_⟩
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [ncard_union_iUnion_eq_of_partition hdisjX hdisjS, Set.ncard_univ, ← Nat.card_coe_set_eq,
      hcard]
  tfae_finish

/-- On a finite group `G`, when `X.Nonempty` and `S.Nonempty`, the intersection condition in
`isPerfectCode_genCayley_tfae_of_finite` sharpens to `((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = {1}`. -/
theorem isPerfectCode_genCayley_tfae_of_finite_nonempty [Finite G] {α : MulAut G}
    (hα : α ^ 2 = 1) {S : Set G} (hs : MulAut.IsGenCayleySubset α S) {X : Set G}
    (hX : X.Nonempty) (hS : S.Nonempty) :
    List.TFAE
      [ (genCayley S α).IsPerfectCode X,
        (∀ s ∈ S, Disjoint X ((α '' X) * {s})) ∧
          S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) ∧
          (X ∪ ⋃ s ∈ S, (α '' X) * {s}) = Set.univ,
        Nat.card G = Nat.card X * (S.ncard + 1) ∧
          Disjoint ((α '' X⁻¹) * X) S ∧
          ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = {1} ] := by
  have hBase := isPerfectCode_genCayley_tfae_of_finite hα hs X
  have hsub : (1 : G) ∈ ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨s, hs0⟩ := hS
    exact ⟨(mem_alpha_inv_mul_alpha_iff α X 1).mpr ⟨x, hx, x, hx, inv_mul_cancel _⟩,
      (mem_mul_inv_iff S 1).mpr ⟨s, hs0, s, hs0, mul_inv_cancel _⟩⟩
  have heq :
      (((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1}) ↔
        (((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = {1}) :=
    ⟨fun h ↦ Set.Subset.antisymm h (Set.singleton_subset_iff.mpr hsub), fun h ↦ h.subset⟩
  tfae_have 1 ↔ 2 := hBase.out 1 2
  tfae_have 1 ↔ 3 := (hBase.out 1 3).trans (and_congr_right fun _ ↦ and_congr_right fun _ ↦ heq)
  tfae_finish

end SubsetCharacterizations

/-! ### 3. Subgroup Perfect Codes, Transversals, and Non-Involutive Edges -/

section SubgroupPerfectCodes

variable {G : Type*} [Group G]

/-- If a subgroup `H ≤ G` is a perfect code of `genCayley S α` (with `α ^ 2 = 1` and
`IsGenCayleySubset α S`), then `S` is disjoint from `α(H)`. -/
theorem disjoint_image_subgroup_of_isPerfectCode {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsPerfectCode (H : Set G)) :
    Disjoint S ((α : G → G) '' (H : Set G)) := by
  have hpart := (isPerfectCode_genCayley_iff_partition hα hs (H : Set G)).mp hH
  rw [Set.disjoint_left]
  rintro s hs0 ⟨h, hh, rfl⟩
  have hmemH : h⁻¹ ∈ (H : Set G) := H.inv_mem hh
  have hs' : h⁻¹ ∈ S := by
    have himg := hs.inv_apply_mem hs0
    rwa [MulAut.apply_apply_of_sq_eq_one hα] at himg
  have hdisj := hpart.1 h⁻¹ hs'
  have h2 : h⁻¹ ∈ (α '' (H : Set G)) * {h⁻¹} :=
    (mem_alpha_mul_singleton_iff α (H : Set G) h⁻¹ h⁻¹).mpr
      ⟨1, H.one_mem, by rw [map_one, one_mul]⟩
  exact Set.disjoint_left.mp hdisj hmemH h2

/-- If a subgroup `H ≤ G` is a perfect code of `genCayley S α` (with `α ^ 2 = 1` and
`IsGenCayleySubset α S`), then `H.map (α : G →* G) = H`. -/
theorem map_subgroup_eq_of_isPerfectCode {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsPerfectCode (H : Set G)) :
    H.map (α : G →* G) = H := by
  have hpart := (isPerfectCode_genCayley_iff_partition hα hs (H : Set G)).mp hH
  have hdisj := disjoint_image_subgroup_of_isPerfectCode hα hs hH
  have hsub : H.map (α : G →* G) ≤ H := by
    rintro _ ⟨h, hh, rfl⟩
    have huniv : α h ∈ (H : Set G) ∪ ⋃ s ∈ S, (α '' (H : Set G)) * {s} :=
      hpart.2.2 ▸ Set.mem_univ (α h)
    rcases huniv with hmem | hmem
    · exact hmem
    · simp only [Set.mem_iUnion, mem_alpha_mul_singleton_iff] at hmem
      obtain ⟨s, hs0, h', hh', hEq⟩ := hmem
      have hs_in : s ∈ (α : G → G) '' (H : Set G) := by
        refine ⟨h'⁻¹ * h, H.mul_mem (H.inv_mem hh') hh, ?_⟩
        rw [map_mul, map_inv]
        exact (eq_inv_mul_of_mul_eq hEq).symm
      exact False.elim (Set.disjoint_left.mp hdisj hs0 hs_in)
  refine le_antisymm hsub fun h hh ↦ ?_
  refine ⟨α h, hsub ⟨h, hh, rfl⟩, MulAut.apply_apply_of_sq_eq_one hα h⟩

/-- A subgroup `H ≤ G` is a perfect code of `genCayley S α` (with `α ^ 2 = 1` and
`IsGenCayleySubset α S`) if and only if `H.map (α : G →* G) = H` and `insert 1 S` is a right
transversal (`Subgroup.IsComplement (H : Set G) (insert 1 S)`) of `H` in `G`. -/
theorem isPerfectCode_subgroup_iff {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) (H : Subgroup G) :
    (genCayley S α).IsPerfectCode (H : Set G) ↔
      H.map (α : G →* G) = H ∧ Subgroup.IsComplement (H : Set G) (insert 1 S) := by
  constructor
  · intro hH
    have hmap := map_subgroup_eq_of_isPerfectCode hα hs hH
    have himg : (α : G → G) '' (H : Set G) = (H : Set G) := by
      ext x; simpa [Subgroup.mem_map] using SetLike.ext_iff.mp hmap x
    have hpart := (isPerfectCode_genCayley_iff_partition hα hs (H : Set G)).mp hH
    rw [himg] at hpart
    refine ⟨hmap, Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mpr fun g ↦ ?_⟩
    have huniv : g ∈ (H : Set G) ∪ ⋃ s ∈ S, (H : Set G) * {s} := hpart.2.2 ▸ Set.mem_univ g
    have huniq_coset : ∀ t₁ ∈ insert (1 : G) S, ∀ t₂ ∈ insert (1 : G) S,
        g * t₁⁻¹ ∈ H → g * t₂⁻¹ ∈ H → t₁ = t₂ := by
      rintro t₁ (rfl | ht₁) t₂ (rfl | ht₂) hg₁ hg₂
      · rfl
      · exfalso
        have hmem1 : g ∈ (H : Set G) := by simpa using hg₁
        have hmem2 : g ∈ (H : Set G) * {t₂} :=
          Set.mem_mul.mpr ⟨g * t₂⁻¹, hg₂, t₂, rfl, inv_mul_cancel_right g t₂⟩
        exact Set.disjoint_left.mp (hpart.1 t₂ ht₂) hmem1 hmem2
      · exfalso
        have hmem2 : g ∈ (H : Set G) := by simpa using hg₂
        have hmem1 : g ∈ (H : Set G) * {t₁} :=
          Set.mem_mul.mpr ⟨g * t₁⁻¹, hg₁, t₁, rfl, inv_mul_cancel_right g t₁⟩
        exact Set.disjoint_left.mp (hpart.1 t₁ ht₁) hmem2 hmem1
      · by_contra hne
        have hmem1 : g ∈ (H : Set G) * {t₁} :=
          Set.mem_mul.mpr ⟨g * t₁⁻¹, hg₁, t₁, rfl, inv_mul_cancel_right g t₁⟩
        have hmem2 : g ∈ (H : Set G) * {t₂} :=
          Set.mem_mul.mpr ⟨g * t₂⁻¹, hg₂, t₂, rfl, inv_mul_cancel_right g t₂⟩
        exact Set.disjoint_left.mp (hpart.2.1 ht₁ ht₂ hne) hmem1 hmem2
    rcases huniv with hgH | hgS
    · refine ⟨⟨1, Set.mem_insert 1 S⟩, by simpa using hgH, fun ⟨t, ht⟩ hgt ↦ Subtype.ext ?_⟩
      exact huniq_coset t ht 1 (Set.mem_insert 1 S) hgt (by simpa using hgH)
    · simp only [Set.mem_iUnion, Set.mem_mul, Set.mem_singleton_iff] at hgS
      obtain ⟨s, hs0, h, hh, x, hx, hEq⟩ := hgS
      rw [hx] at hEq
      have hgx : g * s⁻¹ ∈ H := by rw [← hEq, mul_inv_cancel_right]; exact hh
      refine ⟨⟨s, Set.mem_insert_of_mem 1 hs0⟩, hgx, fun ⟨t, ht⟩ hgt ↦ Subtype.ext ?_⟩
      exact huniq_coset t ht s (Set.mem_insert_of_mem 1 hs0) hgt hgx
  · rintro ⟨hmap, hcomp⟩
    have himg : (α : G → G) '' (H : Set G) = (H : Set G) := by
      ext x; simpa [Subgroup.mem_map] using SetLike.ext_iff.mp hmap x
    rw [isPerfectCode_genCayley_iff_partition hα hs (H : Set G), himg]
    have hdisj_pair : ∀ t₁ ∈ insert (1 : G) S, ∀ t₂ ∈ insert (1 : G) S,
        t₁ ≠ t₂ → Disjoint ((H : Set G) * {t₁}) ((H : Set G) * {t₂}) := by
      intro t₁ ht₁ t₂ ht₂ hne
      rw [Set.disjoint_left]
      rintro g ⟨h₁, hh₁, x₁, hx₁, hEq₁⟩ ⟨h₂, hh₂, x₂, hx₂, hEq₂⟩
      rw [Set.mem_singleton_iff] at hx₁ hx₂
      subst x₁ x₂
      have huniq := Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hcomp g
      have hg₁ : g * t₁⁻¹ ∈ H := by rw [← hEq₁, mul_inv_cancel_right]; exact hh₁
      have hg₂ : g * t₂⁻¹ ∈ H := by rw [← hEq₂, mul_inv_cancel_right]; exact hh₂
      have ht_eq : (⟨t₁, ht₁⟩ : (insert (1 : G) S : Set G)) = ⟨t₂, ht₂⟩ := huniq.unique hg₁ hg₂
      exact hne (congrArg Subtype.val ht_eq)
    refine ⟨fun s hs0 ↦ ?_, fun s₁ hs₁ s₂ hs₂ hne ↦ ?_, Set.eq_univ_iff_forall.mpr fun g ↦ ?_⟩
    · simpa using hdisj_pair 1 (Set.mem_insert 1 S) s (Set.mem_insert_of_mem 1 hs0)
        (fun h1 ↦ hs.one_notMem (h1 ▸ hs0))
    · exact hdisj_pair s₁ (Set.mem_insert_of_mem 1 hs₁) s₂ (Set.mem_insert_of_mem 1 hs₂) hne
    · obtain ⟨⟨t, ht⟩, hgt, -⟩ :=
        Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hcomp g
      rcases ht with rfl | hs0
      · exact Or.inl (by simpa using hgt)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, hs0, Set.mem_mul.mpr
          ⟨g * t⁻¹, hgt, t, rfl, inv_mul_cancel_right g t⟩⟩)

/-- If a subgroup `H ≤ G` is a perfect code of `genCayley S α` (with `α ^ 2 = 1` and
`IsGenCayleySubset α S`), then `insert 1 S` is also a set of left coset representatives
(`Subgroup.IsComplement (insert 1 S) (H : Set G)`). -/
theorem isComplement_left_of_isPerfectCode_subgroup {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsPerfectCode (H : Set G)) :
    Subgroup.IsComplement (insert 1 S) (H : Set G) := by
  obtain ⟨hmap, hcomp⟩ := (isPerfectCode_subgroup_iff hα hs H).mp hH
  rw [Subgroup.isComplement_iff_existsUnique_inv_mul_mem]
  intro g
  obtain ⟨⟨t, ht⟩, hgt, htuniq⟩ :=
    Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hcomp (α g⁻¹)
  have ht' : (α t)⁻¹ ∈ insert (1 : G) S := by
    rcases ht with rfl | hs0
    · simp
    · exact Set.mem_insert_of_mem 1 (hs.inv_apply_mem hs0)
  have hmem : ((α t)⁻¹)⁻¹ * g ∈ H := by
    have hαinv : α (α g⁻¹ * t⁻¹) ∈ H := hmap ▸ ⟨α g⁻¹ * t⁻¹, hgt, rfl⟩
    have heq : α (α g⁻¹ * t⁻¹) = g⁻¹ * α t⁻¹ := by
      rw [map_mul, MulAut.apply_apply_of_sq_eq_one hα]
    rw [heq] at hαinv
    have hinv := H.inv_mem hαinv
    simpa [mul_inv_rev, map_inv] using hinv
  refine ⟨⟨(α t)⁻¹, ht'⟩, hmem, fun ⟨s, hs_ins⟩ hgs ↦ Subtype.ext ?_⟩
  have hs_in_α : (α s)⁻¹ ∈ insert (1 : G) S := by
    rcases hs_ins with rfl | hs0
    · simp
    · exact Set.mem_insert_of_mem 1 (hs.inv_apply_mem hs0)
  have hgs' : α g⁻¹ * ((α s)⁻¹)⁻¹ ∈ H := by
    have hαinv : α (s⁻¹ * g) ∈ H := hmap ▸ ⟨s⁻¹ * g, hgs, rfl⟩
    have heq : α (s⁻¹ * g) = (α s)⁻¹ * α g := by rw [map_mul, map_inv]
    rw [heq] at hαinv
    have hinv := H.inv_mem hαinv
    simpa [mul_inv_rev, map_inv] using hinv
  have heq_t : (α s)⁻¹ = t := congrArg Subtype.val (htuniq ⟨(α s)⁻¹, hs_in_α⟩ hgs')
  have heq_α : α s = t⁻¹ := by rw [← heq_t, inv_inv]
  have heq_s : s = α t⁻¹ := by rw [← MulAut.apply_apply_of_sq_eq_one hα s, heq_α]
  rwa [map_inv] at heq_s

/-- Characterization of subgroup perfect codes via generalized Cayley transversals. -/
theorem isSubgroupPerfectCode_iff_exists_transversal {α : MulAut G} (hα : α ^ 2 = 1)
    {H : Subgroup G} :
    IsSubgroupPerfectCode α H ↔
      H.map (α : G →* G) = H ∧ ∃ T : Set G, IsGenCayleyTransversal α H T := by
  constructor
  · rintro ⟨S, hs, hH⟩
    obtain ⟨hmap, hcomp⟩ := (isPerfectCode_subgroup_iff hα hs H).mp hH
    exact ⟨hmap, insert 1 S, (isGenCayleyTransversal_insert_one_iff hs).mpr hcomp⟩
  · rintro ⟨hmap, T, h1, hs, hcomp⟩
    refine ⟨T \ {1}, hs, (isPerfectCode_subgroup_iff hα hs H).mpr ⟨hmap, ?_⟩⟩
    rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h1]

/-- For `α ^ 2 = 1`, `IsGenCayleySubset α S`, and a subgroup perfect code `H` of `genCayley S α`,
any non-involutive generator `s ∈ S ∩ MulAut.genCayleyNonInvolutiveSet α` is adjacent to both `1`
and `α s * s`, so `α s * s ∉ H`, `s * α s ∉ H`, and `(H : Set G) * {α s⁻¹} ≠ (H : Set G) * {s}`. -/
theorem notMem_subgroup_of_mem_genCayleyNonInvolutiveSet {α : MulAut G} (hα : α ^ 2 = 1)
    {S : Set G} (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsPerfectCode (H : Set G)) {s : G} (hs0 : s ∈ S)
    (hnoninv : s ∈ MulAut.genCayleyNonInvolutiveSet α) :
    (genCayley S α).Adj s 1 ∧
      (genCayley S α).Adj s (α s * s) ∧
      α s * s ∉ H ∧
      s * α s ∉ H ∧
      (H : Set G) * {α s⁻¹} ≠ (H : Set G) * {s} := by
  have hadj1 : (genCayley S α).Adj s 1 := by
    rw [adj_comm, genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs]
    exact ⟨s, hs0, by simp⟩
  have hadj2 : (genCayley S α).Adj s (α s * s) :=
    (genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs s (α s * s)).mpr ⟨s, hs0, rfl⟩
  have hnot_αss : α s * s ∉ H := by
    intro hmem
    have hs_not_H : s ∉ H := by
      intro hsH
      exact hH.isIndepSet (H.one_mem) hsH hadj1.symm.ne hadj1.symm
    obtain ⟨c, -, hcuniq⟩ := hH.existsUnique_adj hs_not_H
    have h1_eq : (1 : G) = α s * s :=
      (hcuniq 1 ⟨H.one_mem, hadj1⟩).trans (hcuniq (α s * s) ⟨hmem, hadj2⟩).symm
    rw [MulAut.mem_genCayleyNonInvolutiveSet_iff] at hnoninv
    exact hnoninv (eq_inv_of_mul_eq_one_left h1_eq.symm)
  have hnot_sαs : s * α s ∉ H := by
    intro hmem
    have hmap := map_subgroup_eq_of_isPerfectCode hα hs hH
    have hαmem : α (s * α s) ∈ H := hmap ▸ ⟨s * α s, hmem, rfl⟩
    rw [map_mul, MulAut.apply_apply_of_sq_eq_one hα] at hαmem
    exact hnot_αss hαmem
  have hcoset : (H : Set G) * {α s⁻¹} ≠ (H : Set G) * {s} := by
    intro heq
    have hmem : α s⁻¹ ∈ (H : Set G) * {s} :=
      heq ▸ Set.mem_mul.mpr ⟨1, H.one_mem, α s⁻¹, rfl, one_mul _⟩
    obtain ⟨h, hh, x, hx, hEq⟩ := Set.mem_mul.mp hmem
    rw [Set.mem_singleton_iff] at hx
    subst x
    have hinv : s * α s ∈ H := by
      have : (h : G)⁻¹ = s * α s := by
        calc h⁻¹ = (α s⁻¹ * s⁻¹)⁻¹ := by
              congr 1; exact eq_mul_inv_of_mul_eq hEq
          _ = s * (α s⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
          _ = s * α s := by rw [map_inv, inv_inv]
      exact this ▸ H.inv_mem hh
    exact hnot_sαs hinv
  exact ⟨hadj1, hadj2, hnot_αss, hnot_sαs, hcoset⟩

end SubgroupPerfectCodes

end Papers.arxiv_2401_11180
