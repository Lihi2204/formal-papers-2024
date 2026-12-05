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

public import Papers.arxiv_2412_18740.ChainConditions
public import Papers.arxiv_2412_18740.SeparatingQuotient

/-!
# Low-Dimensional Abundance and the Cover Lemma

This module formalizes Section 3.5 (up to the first dimension-two example) and the unnumbered
dimension-two theorem in Section 1 of Cory H. Colbert, *Chain Conditions and Optimal Elements in
Generalized Union-Closed Families of Sets* (`arXiv:2412.18740`), working over standard Lean axioms
on arbitrary set families ordered by inclusion.

## Main declarations

- `Papers.arxiv_2412_18740.eq_singleton_sUnion_of_krullDim_eq_zero`,
  `Papers.arxiv_2412_18740.subsingleton_avoidingSubfamily_of_krullDim_le_one`,
  `Papers.arxiv_2412_18740.ncard_avoidingSubfamily_le_one_of_krullDim_le_one`,
  `Papers.arxiv_2412_18740.isAbundant_of_krullDim_le_one`,
  `Papers.arxiv_2412_18740.exists_isAbundant_of_krullDim_le_one`: dimension `≤ 1` abundance.
- `Papers.arxiv_2412_18740.sInter_containingSubfamily_eq_singleton_of_isOptimal`,
  `Papers.arxiv_2412_18740.sUnion_eq_union_singleton_of_isOptimal`,
  `Papers.arxiv_2412_18740.isOptimal_of_ncard_max`: intersection property of optimal elements
  and finite maximum-cardinality criterion.
- `Papers.arxiv_2412_18740.eq_of_isElemCover`,
  `Papers.arxiv_2412_18740.injective_of_forall_isElemCover`,
  `Papers.arxiv_2412_18740.isAbundant_of_forall_exists_isElemCover`,
  `Papers.arxiv_2412_18740.isAbundant_of_singleton_mem`: cover lemma, singleton corollary, and
  counterexamples `Papers.arxiv_2412_18740.nonUnionClosedCoverExample` and
  `Papers.arxiv_2412_18740.coverNotUnionSingletonExample`.
- `Papers.arxiv_2412_18740.isAbundant_of_isOptimal_of_krullDim_le_two`,
  `Papers.arxiv_2412_18740.isAbundant_separatingQuotMap_of_isOptimal_of_krullDim_le_two`,
  `Papers.arxiv_2412_18740.IsOptimal.isAbundant_of_krullDim_le_two`,
  `Papers.arxiv_2412_18740.exists_isAbundant_of_krullDim_le_two`,
  `Papers.arxiv_2412_18740.isNontrivialFamily_of_one_le_krullDim`,
  `Papers.arxiv_2412_18740.exists_isAbundant_of_krullDim_eq_two`: dimension `≤ 2` abundance and
  distinguishing example `Papers.arxiv_2412_18740.dimTwoOptimalVsNonOptimalFamily`.

## Source correspondence

- `ManuscriptOrder-3.tex`, Section 3.5 `\label{dimAtMostOne}` and
  `\label{allButOne}` (lines 286–295): `eq_singleton_sUnion_of_krullDim_eq_zero`,
  `subsingleton_avoidingSubfamily_of_krullDim_le_one`,
  `ncard_avoidingSubfamily_le_one_of_krullDim_le_one`, `isAbundant_of_krullDim_le_one`,
  `exists_isAbundant_of_krullDim_le_one`.
- Section 3.5 `\label{Ix}` and `\label{whyOptimalsAreImportant}` (lines 297–305):
  `sInter_containingSubfamily_eq_singleton_of_isOptimal`,
  `sUnion_eq_union_singleton_of_isOptimal`, `isOptimal_of_ncard_max`.
- Section 3.5 `\label{coverLemma}`, Remark, and `\label{containsASingleton}` (lines 312–332):
  `eq_of_isElemCover`, `injective_of_forall_isElemCover`,
  `isAbundant_of_forall_exists_isElemCover`, `nonUnionClosedCoverExample`,
  `coverNotUnionSingletonExample`, `isAbundant_of_singleton_mem`.
- Section 1 `\begin{thm*}` (lines 153–155) and Section 3.5 `\label{dim2}` and Example
  (lines 335–361): `isAbundant_of_isOptimal_of_krullDim_le_two`,
  `isAbundant_separatingQuotMap_of_isOptimal_of_krullDim_le_two`,
  `IsOptimal.isAbundant_of_krullDim_le_two`, `exists_isAbundant_of_krullDim_le_two`,
  `isNontrivialFamily_of_one_le_krullDim`, `exists_isAbundant_of_krullDim_eq_two`,
  `dimTwoOptimalVsNonOptimalFamily`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2412_18740

open Set Order

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ z : Fin 4, P z
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

section DimensionAtMostOne

variable {α : Type u} {ℱ : Set (Set α)}

private lemma krullDim_ne_top_of_le_one (hdim : Order.krullDim ℱ ≤ (1 : WithBot ℕ∞)) :
    Order.krullDim ℱ ≠ ⊤ := by
  intro htop
  rw [htop] at hdim
  exact absurd hdim (by decide)

/-- If `ℱ` is a nonempty union-closed family of Krull dimension `0`, then `ℱ = {⋃₀ ℱ}`. -/
theorem eq_singleton_sUnion_of_krullDim_eq_zero (hne : ℱ.Nonempty) (hℱ : IsUnionClosed ℱ)
    (hdim : Order.krullDim ℱ = 0) : ℱ = {⋃₀ ℱ} := by
  have hne_top : Order.krullDim ℱ ≠ ⊤ := krullDim_ne_top_of_le_one (hdim.le.trans (by decide))
  have : WellFoundedGT ℱ := wellFoundedGT_of_krullDim_ne_top hne_top
  have hsU : ⋃₀ ℱ ∈ ℱ := sUnion_mem_of_wellFoundedGT_of_isUnionClosed hℱ hne
  ext A
  refine ⟨fun hA ↦ mem_singleton_iff.mpr ?_, fun hA ↦ mem_singleton_iff.mp hA ▸ hsU⟩
  have hmax : IsMax (⟨A, hA⟩ : ℱ) := Order.krullDim_nonpos_iff_forall_isMax.mp hdim.le ⟨A, hA⟩
  have hle : (⟨A, hA⟩ : ℱ) ≤ ⟨⋃₀ ℱ, hsU⟩ := subset_sUnion_of_mem hA
  exact Subset.antisymm hle (hmax hle)

/-- In a union-closed family `ℱ` of Krull dimension at most `1`, every `x ∈ ⋃₀ ℱ` avoids at
most one member of `ℱ` (`(avoidingSubfamily ℱ x).Subsingleton`). -/
theorem subsingleton_avoidingSubfamily_of_krullDim_le_one (hℱ : IsUnionClosed ℱ)
    (hdim : Order.krullDim ℱ ≤ (1 : WithBot ℕ∞)) {x : α} (hx : x ∈ ⋃₀ ℱ) :
    (avoidingSubfamily ℱ x).Subsingleton := by
  intro A hA B hB
  have hne_top : Order.krullDim ℱ ≠ ⊤ := krullDim_ne_top_of_le_one hdim
  have : WellFoundedGT ℱ := wellFoundedGT_of_krullDim_ne_top hne_top
  have hℱ_ne : ℱ.Nonempty := ⟨A, avoidingSubfamily_subset hA⟩
  have hsU : ⋃₀ ℱ ∈ ℱ := sUnion_mem_of_wellFoundedGT_of_isUnionClosed hℱ hℱ_ne
  have hM_av : ⋃₀ avoidingSubfamily ℱ x ∈ avoidingSubfamily ℱ x :=
    sUnion_avoidingSubfamily_mem_of_wellFoundedGT_of_isUnionClosed hℱ ⟨A, hA⟩
  obtain ⟨hM_mem, hxM⟩ := mem_avoidingSubfamily.mp hM_av
  have hM_lt : (⟨⋃₀ avoidingSubfamily ℱ x, hM_mem⟩ : ℱ) < ⟨⋃₀ ℱ, hsU⟩ :=
    Subtype.mk_lt_mk.mpr
      (ssubset_iff_subset_ne.mpr ⟨subset_sUnion_of_mem hM_mem, fun heq ↦ hxM (heq ▸ hx)⟩)
  have hmin : IsMin (⟨⋃₀ avoidingSubfamily ℱ x, hM_mem⟩ : ℱ) := by
    rcases Order.krullDim_le_one_iff.mp hdim ⟨⋃₀ avoidingSubfamily ℱ x, hM_mem⟩ with hm | hM
    · exact hm
    · exact absurd hM (not_isMax_of_lt hM_lt)
  have hA_eq : A = ⋃₀ avoidingSubfamily ℱ x := by
    have hAM : (⟨A, avoidingSubfamily_subset hA⟩ : ℱ) ≤ ⟨⋃₀ avoidingSubfamily ℱ x, hM_mem⟩ :=
      subset_sUnion_of_mem hA
    exact Subset.antisymm hAM (hmin hAM)
  have hB_eq : B = ⋃₀ avoidingSubfamily ℱ x := by
    have hBM : (⟨B, avoidingSubfamily_subset hB⟩ : ℱ) ≤ ⟨⋃₀ avoidingSubfamily ℱ x, hM_mem⟩ :=
      subset_sUnion_of_mem hB
    exact Subset.antisymm hBM (hmin hBM)
  exact hA_eq.trans hB_eq.symm

/-- In a union-closed family `ℱ` of Krull dimension at most `1`, every element `x ∈ ⋃₀ ℱ` belongs
to all but at most one member of `ℱ` (`(avoidingSubfamily ℱ x).ncard ≤ 1`). -/
theorem ncard_avoidingSubfamily_le_one_of_krullDim_le_one (hℱ : IsUnionClosed ℱ)
    (hdim : Order.krullDim ℱ ≤ (1 : WithBot ℕ∞)) {x : α} (hx : x ∈ ⋃₀ ℱ) :
    (avoidingSubfamily ℱ x).ncard ≤ 1 := by
  have hsub := subsingleton_avoidingSubfamily_of_krullDim_le_one hℱ hdim hx
  exact (Set.ncard_le_one hsub.finite).mpr fun _ ha _ hb ↦ hsub ha hb

/-- Every element `x ∈ ⋃₀ ℱ` of a union-closed family `ℱ` of Krull dimension at most `1` is
abundant in `ℱ`. -/
theorem isAbundant_of_krullDim_le_one (hℱ : IsUnionClosed ℱ)
    (hdim : Order.krullDim ℱ ≤ (1 : WithBot ℕ∞)) {x : α} (hx : x ∈ ⋃₀ ℱ) :
    IsAbundant ℱ x := by
  obtain ⟨B, hB⟩ := containingSubfamily_nonempty.mpr hx
  have : Subsingleton (avoidingSubfamily ℱ x) :=
    (subsingleton_avoidingSubfamily_of_krullDim_le_one hℱ hdim hx).coe_sort
  exact isAbundant_iff.mpr ⟨hx, ⟨⟨fun _ ↦ ⟨B, hB⟩, Function.injective_of_subsingleton _⟩⟩⟩

/-- Every nontrivial union-closed family of Krull dimension at most `1` has an abundant
element. -/
theorem exists_isAbundant_of_krullDim_le_one (hnt : IsNontrivialFamily ℱ) (hℱ : IsUnionClosed ℱ)
    (hdim : Order.krullDim ℱ ≤ (1 : WithBot ℕ∞)) : ∃ x, IsAbundant ℱ x :=
  let ⟨x, hx⟩ := hnt.sUnion_nonempty
  ⟨x, isAbundant_of_krullDim_le_one hℱ hdim hx⟩

end DimensionAtMostOne

section OptimalIntersection

variable {α : Type u} {ℱ : Set (Set α)}

/-- In a separating family `ℱ`, if `x` is optimal in `ℱ`, then the intersection of all members of
`containingSubfamily ℱ x` is `{x}`. -/
theorem sInter_containingSubfamily_eq_singleton_of_isOptimal (hsep : IsSeparatingFamily ℱ)
    {x : α} (hx : IsOptimal ℱ x) : ⋂₀ containingSubfamily ℱ x = {x} := by
  ext y
  rw [mem_sInter, mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy A hA ↦ hy ▸ (mem_containingSubfamily.mp hA).2⟩
  obtain ⟨F₀, hF₀⟩ := containingSubfamily_nonempty.mpr hx.mem_sUnion
  have hy_mem : y ∈ ⋃₀ ℱ := mem_sUnion.mpr ⟨F₀, (mem_containingSubfamily.mp hF₀).1, hy F₀ hF₀⟩
  have hsub : containingSubfamily ℱ x ⊆ containingSubfamily ℱ y := fun F hF ↦
    mem_containingSubfamily.mpr ⟨(mem_containingSubfamily.mp hF).1, hy F hF⟩
  have heq : containingSubfamily ℱ x = containingSubfamily ℱ y :=
    hx.containingSubfamily_eq_of_subset hy_mem hsub
  exact (hsep.eq_of_containingSubfamily_eq hx.mem_sUnion hy_mem heq).symm

/-- In a separating family `ℱ`, if `x` is optimal and `A ∈ avoidingSubfamily ℱ x` satisfies
`A ∪ X = ⋃₀ ℱ` for every `X ∈ containingSubfamily ℱ x`, then `⋃₀ ℱ = A ∪ {x}`. -/
theorem sUnion_eq_union_singleton_of_isOptimal (hsep : IsSeparatingFamily ℱ)
    {x : α} (hx : IsOptimal ℱ x) {A : Set α} (hA : A ∈ avoidingSubfamily ℱ x)
    (hunion : ∀ X ∈ containingSubfamily ℱ x, A ∪ X = ⋃₀ ℱ) : ⋃₀ ℱ = A ∪ {x} := by
  have hsInter := sInter_containingSubfamily_eq_singleton_of_isOptimal hsep hx
  have hdiff : ⋃₀ ℱ \ A ⊆ {x} := by
    rw [← hsInter]
    intro y hy X hX
    have hyU : y ∈ A ∪ X := (hunion X hX).symm ▸ hy.1
    exact hyU.resolve_left hy.2
  refine Subset.antisymm (fun y hyU ↦ ?_)
    (union_subset (subset_sUnion_of_mem (avoidingSubfamily_subset hA))
      (singleton_subset_iff.mpr hx.mem_sUnion))
  by_cases hyA : y ∈ A
  · exact mem_union_left _ hyA
  · exact mem_union_right _ (hdiff ⟨hyU, hyA⟩)

/-- In a finite family `ℱ`, any `x ∈ ⋃₀ ℱ` whose containing subfamily has maximum cardinality
among elements of `⋃₀ ℱ` is optimal in `ℱ`. -/
theorem isOptimal_of_ncard_max (hℱ : ℱ.Finite) {x : α} (hx : x ∈ ⋃₀ ℱ)
    (hmax : ∀ y ∈ ⋃₀ ℱ, (containingSubfamily ℱ y).ncard ≤ (containingSubfamily ℱ x).ncard) :
    IsOptimal ℱ x := by
  refine isOptimal_iff.mpr ⟨hx, fun y hy hsub ↦ ?_⟩
  have hfin : (containingSubfamily ℱ y).Finite := hℱ.subset containingSubfamily_subset
  exact eq_of_subset_of_ncard_le hsub (hmax y hy) hfin

end OptimalIntersection

section CoverLemma

variable {α : Type u} {ℱ : Set (Set α)}

/-- In a union-closed family `ℱ`, every member `B ∈ containingSubfamily ℱ x` is an `x`-cover of
at most one member of `avoidingSubfamily ℱ x`. -/
theorem eq_of_isElemCover (hℱ : IsUnionClosed ℱ) {x : α} {B A₁ A₂ : Set α}
    (hB : B ∈ containingSubfamily ℱ x) (hA₁ : A₁ ∈ avoidingSubfamily ℱ x)
    (hA₂ : A₂ ∈ avoidingSubfamily ℱ x) (hcov₁ : IsElemCover ℱ x A₁ B)
    (hcov₂ : IsElemCover ℱ x A₂ B) : A₁ = A₂ := by
  by_contra hne
  have hcov₁' := isElemCover_iff.mp hcov₁
  have hcov₂' := isElemCover_iff.mp hcov₂
  have hU_mem : A₁ ∪ A₂ ∈ ℱ := hℱ.union_mem hcov₁'.1 hcov₂'.1
  have hU_sub : A₁ ∪ A₂ ⊆ B := union_subset hcov₁'.2.2.1.subset hcov₂'.2.2.1.subset
  rcases hcov₁'.2.2.2 hU_mem subset_union_left hU_sub with hEq₁ | hEqB
  · have hA₂_sub : A₂ ⊆ A₁ := hEq₁ ▸ subset_union_right
    rcases hcov₂'.2.2.2 hcov₁'.1 hA₂_sub hcov₁'.2.2.1.subset with hEq₂ | hEqB'
    · exact hne hEq₂
    · exact hcov₁'.2.2.1.ne hEqB'
  · have hxU : x ∈ A₁ ∪ A₂ := hEqB ▸ (mem_containingSubfamily.mp hB).2
    rcases hxU with hx₁ | hx₂
    · exact (mem_avoidingSubfamily.mp hA₁).2 hx₁
    · exact (mem_avoidingSubfamily.mp hA₂).2 hx₂

/-- Choosing a fixed `x`-cover `B A` for each `A ∈ avoidingSubfamily ℱ x` in a union-closed family
yields an injective map from `avoidingSubfamily ℱ x` into `containingSubfamily ℱ x`. -/
theorem injective_of_forall_isElemCover (hℱ : IsUnionClosed ℱ) {x : α}
    {B : avoidingSubfamily ℱ x → Set α} (hcov : ∀ A, IsElemCover ℱ x A.1 (B A)) :
    Function.Injective
      (fun A : avoidingSubfamily ℱ x ↦
        (⟨B A, (hcov A).mem_containingSubfamily⟩ : containingSubfamily ℱ x)) := by
  intro A₁ A₂ hEq
  have hBeq : B A₁ = B A₂ := congrArg Subtype.val hEq
  have hcov₂ : IsElemCover ℱ x A₂.1 (B A₁) := hBeq ▸ hcov A₂
  exact Subtype.ext
    (eq_of_isElemCover hℱ (hcov A₁).mem_containingSubfamily A₁.2 A₂.2 (hcov A₁) hcov₂)

/-- If `ℱ` is union-closed, `x ∈ ⋃₀ ℱ`, and every member of `avoidingSubfamily ℱ x` has an
`x`-cover in `ℱ`, then `x` is abundant in `ℱ`. -/
theorem isAbundant_of_forall_exists_isElemCover (hℱ : IsUnionClosed ℱ) {x : α} (hx : x ∈ ⋃₀ ℱ)
    (hcov : ∀ ⦃A⦄, A ∈ avoidingSubfamily ℱ x → ∃ B, IsElemCover ℱ x A B) :
    IsAbundant ℱ x := by
  classical
  let B : avoidingSubfamily ℱ x → Set α := fun A ↦ (hcov A.2).choose
  have hB : ∀ A, IsElemCover ℱ x A.1 (B A) := fun A ↦ (hcov A.2).choose_spec
  exact isAbundant_iff.mpr
    ⟨hx, ⟨⟨fun A ↦ ⟨B A, (hB A).mem_containingSubfamily⟩, injective_of_forall_isElemCover hℱ hB⟩⟩⟩

/-- Non-union-closed family `{{0}, {1}, {2}, {0, 1, 2}}` on `Fin 3` in which `{0, 1, 2}` is a
`2`-cover of both `{0}` and `{1}`. -/
def nonUnionClosedCoverExample : Set (Set (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1, 2}}

theorem nonUnionClosedCoverExample_def :
    nonUnionClosedCoverExample = {{0}, {1}, {2}, {0, 1, 2}} := by
  rfl

@[simp, grind =]
theorem mem_nonUnionClosedCoverExample {A : Set (Fin 3)} :
    A ∈ nonUnionClosedCoverExample ↔ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1, 2} := by
  simp [nonUnionClosedCoverExample]

/-- The family `nonUnionClosedCoverExample` is not union-closed. -/
theorem not_isUnionClosed_nonUnionClosedCoverExample :
    ¬ IsUnionClosed nonUnionClosedCoverExample := by
  intro hℱ
  have hmem : ({0} : Set (Fin 3)) ∪ {1} ∈ nonUnionClosedCoverExample :=
    hℱ.union_mem (by simp) (by simp)
  rw [mem_nonUnionClosedCoverExample] at hmem
  rcases hmem with h | h | h | h <;>
    · simp only [Set.ext_iff, mem_union, mem_insert_iff, mem_singleton_iff] at h
      revert h; decide

/-- In `nonUnionClosedCoverExample`, `{0, 1, 2}` is a `2`-cover of `{0}`. -/
theorem isElemCover_nonUnionClosedCoverExample_zero :
    IsElemCover nonUnionClosedCoverExample 2 {0} {0, 1, 2} := by
  refine isElemCover_iff.mpr
    ⟨by simp, mem_containingSubfamily.mpr ⟨by simp, by simp⟩, ?_, ?_⟩
  · refine ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ by simp_all, ?_⟩
    simp only [ne_eq, Set.ext_iff, mem_insert_iff, mem_singleton_iff]
    decide
  · intro C hC h0C _
    rw [mem_nonUnionClosedCoverExample] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · have : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h0C (by simp); simp at this
    · have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h0C (by simp); simp at this
    · exact Or.inr rfl

/-- In `nonUnionClosedCoverExample`, `{0, 1, 2}` is a `2`-cover of `{1}`. -/
theorem isElemCover_nonUnionClosedCoverExample_one :
    IsElemCover nonUnionClosedCoverExample 2 {1} {0, 1, 2} := by
  refine isElemCover_iff.mpr
    ⟨by simp, mem_containingSubfamily.mpr ⟨by simp, by simp⟩, ?_, ?_⟩
  · refine ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ by simp_all, ?_⟩
    simp only [ne_eq, Set.ext_iff, mem_insert_iff, mem_singleton_iff]
    decide
  · intro C hC h1C _
    rw [mem_nonUnionClosedCoverExample] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h1C (by simp); simp at this
    · exact Or.inl rfl
    · have : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h1C (by simp); simp at this
    · exact Or.inr rfl

/-- Union-closed family `{{0}, {0, 1, 2}}` on `Fin 3` in which `{0, 1, 2}` is a `1`-cover of
`{0}`, showing that an `x`-cover of `A` need not equal `A ∪ {x}`. -/
def coverNotUnionSingletonExample : Set (Set (Fin 3)) :=
  {{0}, {0, 1, 2}}

theorem coverNotUnionSingletonExample_def :
    coverNotUnionSingletonExample = {{0}, {0, 1, 2}} := by
  rfl

@[simp, grind =]
theorem mem_coverNotUnionSingletonExample {A : Set (Fin 3)} :
    A ∈ coverNotUnionSingletonExample ↔ A = {0} ∨ A = {0, 1, 2} := by
  simp [coverNotUnionSingletonExample]

/-- The family `coverNotUnionSingletonExample` is union-closed. -/
theorem isUnionClosed_coverNotUnionSingletonExample :
    IsUnionClosed coverNotUnionSingletonExample := by
  rw [isUnionClosed_def]
  intro A hA B hB
  rw [mem_coverNotUnionSingletonExample] at hA hB ⊢
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact Or.inl (union_self _)
  · exact Or.inr (Subset.antisymm (union_subset (fun z hz ↦ by simp_all) Subset.rfl)
      subset_union_right)
  · exact Or.inr (Subset.antisymm (union_subset Subset.rfl (fun z hz ↦ by simp_all))
      subset_union_left)
  · exact Or.inr (union_self _)

/-- In `coverNotUnionSingletonExample`, `{0, 1, 2}` is a `1`-cover of `{0}`. -/
theorem isElemCover_coverNotUnionSingletonExample :
    IsElemCover coverNotUnionSingletonExample 1 {0} {0, 1, 2} := by
  refine isElemCover_iff.mpr
    ⟨by simp, mem_containingSubfamily.mpr ⟨by simp, by simp⟩, ?_, ?_⟩
  · refine ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ by simp_all, fun heq ↦ ?_⟩
    have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := heq ▸ by simp
    simp at this
  · intro C hC _ _
    exact mem_coverNotUnionSingletonExample.mp hC

/-- In `coverNotUnionSingletonExample`, the `1`-cover `{0, 1, 2}` of `{0}` is not `{0} ∪ {1}`. -/
theorem ne_union_singleton_coverNotUnionSingletonExample :
    ({0, 1, 2} : Set (Fin 3)) ≠ {0} ∪ {1} := by
  intro heq
  have : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) ∪ {1} := heq ▸ by simp
  simp at this

/-- If `ℱ` is union-closed and `{x} ∈ ℱ`, then `x` is abundant in `ℱ`. -/
theorem isAbundant_of_singleton_mem (hℱ : IsUnionClosed ℱ) {x : α} (hx : {x} ∈ ℱ) :
    IsAbundant ℱ x := by
  have hxU : x ∈ ⋃₀ ℱ := mem_sUnion.mpr ⟨{x}, hx, mem_singleton x⟩
  refine isAbundant_of_forall_exists_isElemCover hℱ hxU fun A hA ↦ ⟨A ∪ {x}, ?_⟩
  obtain ⟨hA_mem, hxA⟩ := mem_avoidingSubfamily.mp hA
  refine isElemCover_iff.mpr
    ⟨hA_mem, mem_containingSubfamily.mpr ⟨hℱ.union_mem hA_mem hx, mem_union_right _ rfl⟩,
    ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦ hxA (heq ▸ mem_union_right _ rfl)⟩,
    fun C _ hAC hCAx ↦ ?_⟩
  by_cases hxC : x ∈ C
  · exact Or.inr (Subset.antisymm hCAx (union_subset hAC (singleton_subset_iff.mpr hxC)))
  · refine Or.inl (Subset.antisymm (fun y hyC ↦ ?_) hAC)
    rcases hCAx hyC with hyA | hyx
    · exact hyA
    · exact absurd (mem_singleton_iff.mp hyx ▸ hyC) hxC

end CoverLemma

section DimensionTwo

variable {α : Type u} {ℱ : Set (Set α)}

private lemma krullDim_ne_top_of_le_two (hdim : Order.krullDim ℱ ≤ (2 : WithBot ℕ∞)) :
    Order.krullDim ℱ ≠ ⊤ := by
  intro htop
  rw [htop] at hdim
  exact absurd hdim (by decide)

private lemma krullDim_lt_three_of_le_two (hdim : Order.krullDim ℱ ≤ (2 : WithBot ℕ∞)) :
    Order.krullDim ℱ < ((3 : ℕ) : WithBot ℕ∞) :=
  lt_of_le_of_lt hdim (by decide)

/-- In a separating union-closed family `ℱ` of Krull dimension at most `2`, every optimal element
is abundant. -/
theorem isAbundant_of_isOptimal_of_krullDim_le_two (hsep : IsSeparatingFamily ℱ)
    (hℱ : IsUnionClosed ℱ) (hdim : Order.krullDim ℱ ≤ (2 : WithBot ℕ∞)) {x : α}
    (hx : IsOptimal ℱ x) : IsAbundant ℱ x := by
  have hne_top : Order.krullDim ℱ ≠ ⊤ := krullDim_ne_top_of_le_two hdim
  have : WellFoundedGT ℱ := wellFoundedGT_of_krullDim_ne_top hne_top
  obtain ⟨A₀, hA₀, -⟩ := mem_sUnion.mp hx.mem_sUnion
  have hsU : ⋃₀ ℱ ∈ ℱ := sUnion_mem_of_wellFoundedGT_of_isUnionClosed hℱ ⟨A₀, hA₀⟩
  refine isAbundant_of_forall_exists_isElemCover hℱ hx.mem_sUnion fun A hA ↦ ?_
  obtain ⟨hA_mem, hxA⟩ := mem_avoidingSubfamily.mp hA
  by_cases hcovU : IsElemCover ℱ x A (⋃₀ ℱ)
  · exact ⟨⋃₀ ℱ, hcovU⟩
  · have hex : ∃ X ∈ containingSubfamily ℱ x, A ∪ X ≠ ⋃₀ ℱ := by
      by_contra hall
      push Not at hall
      have hU_eq : ⋃₀ ℱ = A ∪ {x} := sUnion_eq_union_singleton_of_isOptimal hsep hx hA hall
      apply hcovU
      refine isElemCover_iff.mpr ⟨hA_mem, mem_containingSubfamily.mpr ⟨hsU, hx.mem_sUnion⟩,
        ssubset_iff_subset_ne.mpr
          ⟨subset_sUnion_of_mem hA_mem, fun heq ↦ hxA (heq ▸ hx.mem_sUnion)⟩,
        fun C _ hAC hCU ↦ ?_⟩
      rw [hU_eq] at hCU
      by_cases hxC : x ∈ C
      · exact Or.inr
          (hU_eq ▸ Subset.antisymm hCU (union_subset hAC (singleton_subset_iff.mpr hxC)))
      · refine Or.inl (Subset.antisymm (fun y hyC ↦ ?_) hAC)
        rcases hCU hyC with hyA | hyx
        · exact hyA
        · exact absurd (mem_singleton_iff.mp hyx ▸ hyC) hxC
    obtain ⟨X, hX, hAX_ne⟩ := hex
    obtain ⟨hX_mem, hxX⟩ := mem_containingSubfamily.mp hX
    have hB_mem : A ∪ X ∈ ℱ := hℱ.union_mem hA_mem hX_mem
    have hAB : A ⊂ A ∪ X :=
      ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦ hxA (heq ▸ mem_union_right _ hxX)⟩
    have hBU : A ∪ X ⊂ ⋃₀ ℱ :=
      ssubset_iff_subset_ne.mpr ⟨subset_sUnion_of_mem hB_mem, hAX_ne⟩
    refine ⟨A ∪ X, isElemCover_iff.mpr
      ⟨hA_mem, mem_containingSubfamily.mpr ⟨hB_mem, mem_union_right _ hxX⟩, hAB,
      fun C hC hAC hCB ↦ ?_⟩⟩
    by_contra hnot
    push Not at hnot
    have hAC_lt : (⟨A, hA_mem⟩ : ℱ) < ⟨C, hC⟩ :=
      Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr ⟨hAC, fun heq ↦ hnot.1 heq.symm⟩)
    have hCB_lt : (⟨C, hC⟩ : ℱ) < ⟨A ∪ X, hB_mem⟩ :=
      Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr ⟨hCB, hnot.2⟩)
    have hBU_lt : (⟨A ∪ X, hB_mem⟩ : ℱ) < ⟨⋃₀ ℱ, hsU⟩ := Subtype.mk_lt_mk.mpr hBU
    let l : LTSeries ℱ :=
      ⟨3, ![⟨A, hA_mem⟩, ⟨C, hC⟩, ⟨A ∪ X, hB_mem⟩, ⟨⋃₀ ℱ, hsU⟩],
        fin3_cases hAC_lt hCB_lt hBU_lt⟩
    have hlt := Order.krullDim_lt_coe_iff.mp (krullDim_lt_three_of_le_two hdim) l
    exact absurd hlt (Nat.not_lt.mpr le_rfl)

/-- For any union-closed family `ℱ` of Krull dimension at most `2` and any optimal `x` in `ℱ`,
the image `separatingQuotMap ℱ ⟨x, hx.mem_sUnion⟩` is abundant in `separatingQuotFamily ℱ`. -/
theorem isAbundant_separatingQuotMap_of_isOptimal_of_krullDim_le_two (hℱ : IsUnionClosed ℱ)
    (hdim : Order.krullDim ℱ ≤ (2 : WithBot ℕ∞)) {x : α} (hx : IsOptimal ℱ x) :
    IsAbundant (separatingQuotFamily ℱ) (separatingQuotMap ℱ ⟨x, hx.mem_sUnion⟩) :=
  isAbundant_of_isOptimal_of_krullDim_le_two (isSeparatingFamily_separatingQuotFamily ℱ)
    (isUnionClosed_separatingQuotFamily_iff.mpr hℱ)
    ((krullDim_separatingQuotFamily ℱ).symm ▸ hdim)
    ((isOptimal_separatingQuotFamily_iff ⟨x, hx.mem_sUnion⟩).mpr hx)

/-- Every optimal element of a union-closed family `ℱ` of Krull dimension at most `2` (without
assuming `ℱ` is separating) is abundant in `ℱ`. -/
theorem IsOptimal.isAbundant_of_krullDim_le_two (hℱ : IsUnionClosed ℱ)
    (hdim : Order.krullDim ℱ ≤ (2 : WithBot ℕ∞)) {x : α} (hx : IsOptimal ℱ x) :
    IsAbundant ℱ x :=
  (isAbundant_separatingQuotFamily_iff ⟨x, hx.mem_sUnion⟩).mp
    (isAbundant_separatingQuotMap_of_isOptimal_of_krullDim_le_two hℱ hdim hx)

/-- Every nontrivial union-closed family of Krull dimension at most `2` has an abundant
element. -/
theorem exists_isAbundant_of_krullDim_le_two (hnt : IsNontrivialFamily ℱ) (hℱ : IsUnionClosed ℱ)
    (hdim : Order.krullDim ℱ ≤ (2 : WithBot ℕ∞)) : ∃ x, IsAbundant ℱ x := by
  have hntQ : IsNontrivialFamily (separatingQuotFamily ℱ) :=
    isNontrivialFamily_separatingQuotFamily_iff.mpr hnt
  have hℱQ : IsUnionClosed (separatingQuotFamily ℱ) :=
    isUnionClosed_separatingQuotFamily_iff.mpr hℱ
  have hdimQ : Order.krullDim (separatingQuotFamily ℱ) ≤ (2 : WithBot ℕ∞) := by
    rw [krullDim_separatingQuotFamily]; exact hdim
  obtain ⟨v, hv_opt⟩ :=
    exists_isOptimal_of_krullDim_ne_top (krullDim_ne_top_of_le_two hdimQ) hntQ hℱQ
  have hv_ab : IsAbundant (separatingQuotFamily ℱ) v :=
    isAbundant_of_isOptimal_of_krullDim_le_two (isSeparatingFamily_separatingQuotFamily ℱ)
      hℱQ hdimQ hv_opt
  exact exists_isAbundant_separatingQuotFamily_iff.mp ⟨v, hv_ab⟩

/-- Any family of sets `ℱ` with `1 ≤ Order.krullDim ℱ` is nontrivial. -/
theorem isNontrivialFamily_of_one_le_krullDim (hdim : (1 : WithBot ℕ∞) ≤ Order.krullDim ℱ) :
    IsNontrivialFamily ℱ := by
  obtain ⟨A, B, hAB⟩ := Order.one_le_krullDim_iff.mp hdim
  obtain ⟨x, hxB, -⟩ := exists_of_ssubset hAB
  exact isNontrivialFamily_iff.mpr ⟨x, mem_sUnion.mpr ⟨B.1, B.2, hxB⟩⟩

/-- Every union-closed family of Krull dimension `2` has an abundant element. -/
theorem exists_isAbundant_of_krullDim_eq_two (hℱ : IsUnionClosed ℱ)
    (hdim : Order.krullDim ℱ = (2 : WithBot ℕ∞)) : ∃ x, IsAbundant ℱ x :=
  exists_isAbundant_of_krullDim_le_two
    (isNontrivialFamily_of_one_le_krullDim (hdim ▸ (by decide : (1 : WithBot ℕ∞) ≤ 2)))
    hℱ hdim.le

/-- Dimension-two separating union-closed family on `Fin 4`
(`{{0, 1}, {1, 2}, {2, 3}, {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}}`) in which `0` is abundant but not
optimal, whereas `1` is optimal and lies in `5` of the `6` sets. -/
def dimTwoOptimalVsNonOptimalFamily : Set (Set (Fin 4)) :=
  {{0, 1}, {1, 2}, {2, 3}, {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}}

theorem dimTwoOptimalVsNonOptimalFamily_def :
    dimTwoOptimalVsNonOptimalFamily =
      {{0, 1}, {1, 2}, {2, 3}, {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}} := by
  rfl

@[simp, grind =]
theorem mem_dimTwoOptimalVsNonOptimalFamily {A : Set (Fin 4)} :
    A ∈ dimTwoOptimalVsNonOptimalFamily ↔
      A = {0, 1} ∨ A = {1, 2} ∨ A = {2, 3} ∨
        A = {0, 1, 2} ∨ A = {1, 2, 3} ∨ A = {0, 1, 2, 3} := by
  simp [dimTwoOptimalVsNonOptimalFamily]

@[simp]
theorem sUnion_dimTwoOptimalVsNonOptimalFamily :
    ⋃₀ dimTwoOptimalVsNonOptimalFamily = Set.univ := by
  ext z
  simp only [mem_sUnion, mem_dimTwoOptimalVsNonOptimalFamily, mem_univ, iff_true]
  refine ⟨{0, 1, 2, 3}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
  exact fin4_cases (by simp) (by simp) (by simp) (by simp) z

/-- The family `dimTwoOptimalVsNonOptimalFamily` is nontrivial. -/
theorem isNontrivialFamily_dimTwoOptimalVsNonOptimalFamily :
    IsNontrivialFamily dimTwoOptimalVsNonOptimalFamily := by
  rw [isNontrivialFamily_iff, sUnion_dimTwoOptimalVsNonOptimalFamily]
  exact ⟨0, mem_univ 0⟩

/-- The family `dimTwoOptimalVsNonOptimalFamily` is separating. -/
theorem isSeparatingFamily_dimTwoOptimalVsNonOptimalFamily :
    IsSeparatingFamily dimTwoOptimalVsNonOptimalFamily := by
  rw [isSeparatingFamily_iff]
  intro x _ y _ hxy
  have h01 : ({0, 1} : Set (Fin 4)) ∈ containingSubfamily dimTwoOptimalVsNonOptimalFamily x ↔
      ({0, 1} : Set (Fin 4)) ∈ containingSubfamily dimTwoOptimalVsNonOptimalFamily y := by
    rw [hxy]
  have h12 : ({1, 2} : Set (Fin 4)) ∈ containingSubfamily dimTwoOptimalVsNonOptimalFamily x ↔
      ({1, 2} : Set (Fin 4)) ∈ containingSubfamily dimTwoOptimalVsNonOptimalFamily y := by
    rw [hxy]
  have h23 : ({2, 3} : Set (Fin 4)) ∈ containingSubfamily dimTwoOptimalVsNonOptimalFamily x ↔
      ({2, 3} : Set (Fin 4)) ∈ containingSubfamily dimTwoOptimalVsNonOptimalFamily y := by
    rw [hxy]
  simp only [mem_containingSubfamily, mem_dimTwoOptimalVsNonOptimalFamily] at h01 h12 h23
  revert h01 h12 h23
  revert y
  refine fin4_cases ?_ ?_ ?_ ?_
  all_goals
    revert x
    refine fin4_cases ?_ ?_ ?_ ?_
    all_goals
      intro h01 h12 h23
      simp_all

/-- The family `dimTwoOptimalVsNonOptimalFamily` is union-closed. -/
theorem isUnionClosed_dimTwoOptimalVsNonOptimalFamily :
    IsUnionClosed dimTwoOptimalVsNonOptimalFamily := by
  rw [isUnionClosed_def]
  intro A hA B hB
  rw [mem_dimTwoOptimalVsNonOptimalFamily] at hA hB ⊢
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Set.ext_iff, mem_union, mem_insert_iff, mem_singleton_iff]
    first
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inl (by decide))
    | exact Or.inr (Or.inr (Or.inl (by decide)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))

private lemma two_le_ncard_of_mem_ne {a b : Fin 4} (hab : a ≠ b) {S : Set (Fin 4)}
    (ha : a ∈ S) (hb : b ∈ S) : 2 ≤ S.ncard := by
  have hsub : ({a} : Set (Fin 4)) ⊂ S :=
    ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr ha, fun h ↦ hab (h ▸ hb).symm⟩
  have hlt := Set.ncard_lt_ncard hsub (Set.toFinite S)
  rwa [ncard_singleton] at hlt

private lemma ncard_mem_dimTwoOptimalVsNonOptimalFamily {A : Set (Fin 4)}
    (hA : A ∈ dimTwoOptimalVsNonOptimalFamily) : 2 ≤ A.ncard ∧ A.ncard ≤ 4 := by
  have hle : A.ncard ≤ 4 := by
    simpa using Set.ncard_le_ncard (subset_univ A) (Set.toFinite (Set.univ : Set (Fin 4)))
  refine ⟨?_, hle⟩
  rcases mem_dimTwoOptimalVsNonOptimalFamily.mp hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
    solve
    | refine two_le_ncard_of_mem_ne (by decide : (0 : Fin 4) ≠ 1) ?_ ?_ <;> simp
    | refine two_le_ncard_of_mem_ne (by decide : (1 : Fin 4) ≠ 2) ?_ ?_ <;> simp
    | refine two_le_ncard_of_mem_ne (by decide : (2 : Fin 4) ≠ 3) ?_ ?_ <;> simp

/-- The family `dimTwoOptimalVsNonOptimalFamily` has Krull dimension `2`. -/
theorem krullDim_dimTwoOptimalVsNonOptimalFamily :
    Order.krullDim dimTwoOptimalVsNonOptimalFamily = 2 := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ ?_
    have hstep : ∀ i : Fin (p.length + 1), 2 + i.1 ≤ (p i).1.ncard := by
      intro i
      induction i using Fin.induction with
      | zero => exact (ncard_mem_dimTwoOptimalVsNonOptimalFamily (p 0).2).1
      | succ j ih =>
          have hlt : (p j.castSucc).1.ncard < (p j.succ).1.ncard :=
            Set.ncard_lt_ncard (p.strictMono j.castSucc_lt_succ) (Set.toFinite _)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
    have hlast := hstep (Fin.last p.length)
    have hmax := (ncard_mem_dimTwoOptimalVsNonOptimalFamily (p (Fin.last p.length)).2).2
    have hlen : p.length ≤ 2 := by simp at hlast; lia
    exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hlen)
  · have h01 : (⟨({0, 1} : Set (Fin 4)), by simp⟩ : dimTwoOptimalVsNonOptimalFamily) <
        ⟨{0, 1, 2}, by simp⟩ :=
      Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr
        ⟨fun z hz ↦ by
          simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢
          rcases hz with rfl | rfl <;> simp, by
          simp only [ne_eq, Set.ext_iff, mem_insert_iff, mem_singleton_iff]; decide⟩)
    have h12 : (⟨({0, 1, 2} : Set (Fin 4)), by simp⟩ : dimTwoOptimalVsNonOptimalFamily) <
        ⟨{0, 1, 2, 3}, by simp⟩ :=
      Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr
        ⟨fun z hz ↦ by
          simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢
          rcases hz with rfl | rfl | rfl <;> simp, by
          simp only [ne_eq, Set.ext_iff, mem_insert_iff, mem_singleton_iff]; decide⟩)
    exact Order.le_krullDim_iff.mpr
      ⟨⟨2, ![⟨{0, 1}, by simp⟩, ⟨{0, 1, 2}, by simp⟩, ⟨{0, 1, 2, 3}, by simp⟩],
        fin2_cases h01 h12⟩, rfl⟩

/-- In `dimTwoOptimalVsNonOptimalFamily`, `containingSubfamily · 0 ⊂ containingSubfamily · 1`. -/
theorem containingSubfamily_dimTwoOptimalVsNonOptimalFamily_zero_ssubset_one :
    containingSubfamily dimTwoOptimalVsNonOptimalFamily 0 ⊂
      containingSubfamily dimTwoOptimalVsNonOptimalFamily 1 := by
  refine ssubset_iff_subset_ne.mpr ⟨fun A hA ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨hA_mem, h0A⟩ := mem_containingSubfamily.mp hA
    refine mem_containingSubfamily.mpr ⟨hA_mem, ?_⟩
    rcases mem_dimTwoOptimalVsNonOptimalFamily.mp hA_mem with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · have hmem : ({1, 2} : Set (Fin 4)) ∈
        containingSubfamily dimTwoOptimalVsNonOptimalFamily 1 := by
      simp
    rw [← heq, mem_containingSubfamily] at hmem
    simp at hmem

/-- In `dimTwoOptimalVsNonOptimalFamily`, `0` is not optimal. -/
theorem not_isOptimal_dimTwoOptimalVsNonOptimalFamily_zero :
    ¬ IsOptimal dimTwoOptimalVsNonOptimalFamily 0 := by
  intro h0
  have hssub := containingSubfamily_dimTwoOptimalVsNonOptimalFamily_zero_ssubset_one
  have h1 : (1 : Fin 4) ∈ ⋃₀ dimTwoOptimalVsNonOptimalFamily :=
    sUnion_dimTwoOptimalVsNonOptimalFamily ▸ mem_univ 1
  exact hssub.ne (h0.containingSubfamily_eq_of_subset h1 hssub.subset)

/-- In `dimTwoOptimalVsNonOptimalFamily`, `0` is abundant (belonging to `3` of the `6` sets). -/
theorem isAbundant_dimTwoOptimalVsNonOptimalFamily_zero :
    IsAbundant dimTwoOptimalVsNonOptimalFamily 0 := by
  classical
  have h0U : (0 : Fin 4) ∈ ⋃₀ dimTwoOptimalVsNonOptimalFamily :=
    sUnion_dimTwoOptimalVsNonOptimalFamily ▸ mem_univ 0
  let f : avoidingSubfamily dimTwoOptimalVsNonOptimalFamily 0 →
      containingSubfamily dimTwoOptimalVsNonOptimalFamily 0 := fun A ↦
    if (3 : Fin 4) ∉ A.1 then ⟨{0, 1}, by simp⟩
    else if (1 : Fin 4) ∉ A.1 then ⟨{0, 1, 2}, by simp⟩
    else ⟨{0, 1, 2, 3}, by simp⟩
  refine isAbundant_iff.mpr ⟨h0U, ⟨⟨f, fun A B hAB ↦ ?_⟩⟩⟩
  have hA_mem : A.1 = {1, 2} ∨ A.1 = {2, 3} ∨ A.1 = {1, 2, 3} := by
    obtain ⟨hAm, h0A⟩ := mem_avoidingSubfamily.mp A.2
    rcases mem_dimTwoOptimalVsNonOptimalFamily.mp hAm with h | h | h | h | h | h <;>
      simp [h] at h0A ⊢
  have hB_mem : B.1 = {1, 2} ∨ B.1 = {2, 3} ∨ B.1 = {1, 2, 3} := by
    obtain ⟨hBm, h0B⟩ := mem_avoidingSubfamily.mp B.2
    rcases mem_dimTwoOptimalVsNonOptimalFamily.mp hBm with h | h | h | h | h | h <;>
      simp [h] at h0B ⊢
  have h2 : (2 : Fin 4) ∈ (f A).1 ↔ (2 : Fin 4) ∈ (f B).1 := by rw [hAB]
  have h3 : (3 : Fin 4) ∈ (f A).1 ↔ (3 : Fin 4) ∈ (f B).1 := by rw [hAB]
  rcases hA_mem with hA | hA | hA <;> rcases hB_mem with hB | hB | hB <;>
    first | exact Subtype.ext (hA.trans hB.symm) | simp [f, hA, hB] at h2 h3

/-- In `dimTwoOptimalVsNonOptimalFamily`, `1` is optimal. -/
theorem isOptimal_dimTwoOptimalVsNonOptimalFamily_one :
    IsOptimal dimTwoOptimalVsNonOptimalFamily 1 := by
  have h1U : (1 : Fin 4) ∈ ⋃₀ dimTwoOptimalVsNonOptimalFamily :=
    sUnion_dimTwoOptimalVsNonOptimalFamily ▸ mem_univ 1
  refine isOptimal_iff.mpr ⟨h1U, fun y _ hsub ↦ ?_⟩
  have hy01 : ({0, 1} : Set (Fin 4)) ∈ containingSubfamily dimTwoOptimalVsNonOptimalFamily y :=
    hsub (by simp)
  have hy12 : ({1, 2} : Set (Fin 4)) ∈ containingSubfamily dimTwoOptimalVsNonOptimalFamily y :=
    hsub (by simp)
  rw [mem_containingSubfamily] at hy01 hy12
  have hy1 : y = 1 := by
    revert hy01 hy12
    revert y
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  rw [hy1]

/-- In `dimTwoOptimalVsNonOptimalFamily`, `1` is abundant. -/
theorem isAbundant_dimTwoOptimalVsNonOptimalFamily_one :
    IsAbundant dimTwoOptimalVsNonOptimalFamily 1 :=
  isAbundant_of_isOptimal_of_krullDim_le_two isSeparatingFamily_dimTwoOptimalVsNonOptimalFamily
    isUnionClosed_dimTwoOptimalVsNonOptimalFamily
    krullDim_dimTwoOptimalVsNonOptimalFamily.le
    isOptimal_dimTwoOptimalVsNonOptimalFamily_one

/-- In `dimTwoOptimalVsNonOptimalFamily`, `containingSubfamily · 1` has cardinality `5`. -/
theorem ncard_containingSubfamily_dimTwoOptimalVsNonOptimalFamily_one :
    (containingSubfamily dimTwoOptimalVsNonOptimalFamily 1).ncard = 5 := by
  have heq :
      containingSubfamily dimTwoOptimalVsNonOptimalFamily 1 =
        {({0, 1} : Set (Fin 4)), {1, 2}, {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}} := by
    ext A
    rw [mem_containingSubfamily, mem_dimTwoOptimalVsNonOptimalFamily]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h1A⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · simp at h1A
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  rw [heq]
  repeat first
    | rw [ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, Set.ext_iff, not_or]; decide)]
    | rw [ncard_singleton]

end DimensionTwo

end Papers.arxiv_2412_18740
