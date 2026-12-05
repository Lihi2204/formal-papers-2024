module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, Naufil Sakran,
   "Irreducible Unipotent Numerical Monoids", arXiv:2407.06319,
   https://arxiv.org/abs/2407.06319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06319.PseudoFrobenius
public import Papers.arxiv_2407_06319.RelativeIdeals

/-!
# Special Gaps and Lattice-Theoretic Irreducibility Characterizations

This module defines the special gaps `SG(S) = {A ∈ PF_t(S) | A^2 ∈ S}` of a unipotent
numerical monoid `S ≤ G(ℕ)`, proves the adjunction criterion `A ∈ SG(S) ↔ (S ∪ {A}) is UNM`,
establishes `F_t(S) = SG(S)` and `|F_t(S)| = 1` for proper irreducible monoids (`intro:T6`),
and proves the lattice-theoretic characterization of irreducibility in the torsion monoid
`Rel_T(S, ⊆)` (`intro:T2`). All results are proved under standard Lean axioms.

## Main declarations

* `specialGaps`, `specialGaps_subset_twoSidedPseudoFrobenius`,
  `twoSidedFrobenius_subset_specialGaps`: special gaps and containment from `F_t(S)`.
* `adjoinSpecialGap`, `isUnipotentNumericalMonoid_adjoinSpecialGap`,
  `mem_specialGaps_iff_adjoin_unm`: overmonoids `S ∪ {A}` for special gaps (Lemma
  `L:specialgaps+1`).
* `twoSidedFrobenius_eq_specialGaps_of_isIrreducible`,
  `twoSidedFrobenius_ncard_eq_one_of_isIrreducible`, `theorem_intro_T6`:
  Theorem `C:irreducibleimpliesF=1` / Introduction Theorem `intro:T6`.
* `theorem_intro_T2`: Introduction Theorem `intro:T2` characterizing irreducibility via unique
  minimal nontrivial idempotent in `Rel_T(S, ⊆)` and `F_t(S) = SG(S)`.

## Source correspondence

Formalizes the special-gaps subsection of Section `S:Pseudo` (`L:specialgaps+1`,
`C:irreducibleimpliesF=1`) together with Introduction Theorems `intro:T6` and `intro:T2` of
Mahir Bilen Can and Naufil Sakran, *Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`.

## Formalization Notes

In Theorems `C:irreducibleimpliesF=1` (`intro:T6`) and `intro:T2`, the degenerate improper monoid
`S = G(ℕ)` is trivially irreducible (having no proper overmonoids in `G(ℕ)`) and satisfies
`F_t(G(ℕ)) = ∅` (so `|F_t(G(ℕ))| = 0 ≠ 1`), and its torsion monoid has no nontrivial idempotents.
We explicitly require `S ≠ natPoints G` (which is implicitly intended throughout the paper).
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

section SpecialGaps

variable {n : ℕ}
variable {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
variable {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
variable {A : upperUnitriangularGroup (Fin n) ℤ}

/-- The set of special gaps `SG(S) = {A ∈ PF_t(S) | A * A ∈ S}`. -/
def specialGaps (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A ∈ twoSidedPseudoFrobenius G S (S : Set _) | A * A ∈ S}

theorem specialGaps_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    specialGaps G S = {A ∈ twoSidedPseudoFrobenius G S (S : Set _) | A * A ∈ S} := by rfl

@[simp]
theorem mem_specialGaps :
    A ∈ specialGaps G S ↔
      A ∈ twoSidedPseudoFrobenius G S (S : Set _) ∧ A * A ∈ S := Iff.rfl

theorem specialGaps_subset_twoSidedPseudoFrobenius
    (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    specialGaps G S ⊆ twoSidedPseudoFrobenius G S (S : Set _) := fun _ h ↦ h.1

theorem specialGaps_subset_gaps
    (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    specialGaps G S ⊆ gaps G S :=
  (specialGaps_subset_twoSidedPseudoFrobenius G S).trans (twoSidedPseudoFrobenius_subset_gaps G S)

/-- Every two-sided Frobenius element of `S` is a special gap of `S`. -/
theorem twoSidedFrobenius_subset_specialGaps (hS : S ≤ natPoints G) :
    twoSidedFrobenius G (S : Set _) ⊆ specialGaps G S := by
  intro A hA
  have hA' := mem_twoSidedFrobenius.mp hA
  refine ⟨twoSidedFrobenius_subset_twoSidedPseudoFrobenius hS (S : Set _) hA, ?_⟩
  exact hA'.2.2.1 A (mem_starSet.mpr ⟨hA'.1, fun h1 ↦ hA'.2.1 (h1 ▸ S.one_mem)⟩)

/-- The overmonoid `S ∪ {A}` obtained by adjoining a special gap `A ∈ SG(S)` to `S`. -/
def adjoinSpecialGap (_hS : IsUnipotentNumericalMonoid G S)
    {A : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ specialGaps G S) :
    Submonoid (upperUnitriangularGroup (Fin n) ℤ) where
  carrier := (S : Set _) ∪ {A}
  one_mem' := Or.inl S.one_mem
  mul_mem' := by
    rintro X Y (hX | rfl) (hY | rfl)
    · exact Or.inl (S.mul_mem hX hY)
    · by_cases hX1 : X = 1
      · subst hX1; simpa only [one_mul] using Set.mem_union_right _ (Set.mem_singleton _)
      · exact Or.inl ((mem_twoSidedPseudoFrobenius.mp hA.1).2.2.2 X (mem_starSet.mpr ⟨hX, hX1⟩))
    · by_cases hY1 : Y = 1
      · subst hY1; simpa only [mul_one] using Set.mem_union_right _ (Set.mem_singleton _)
      · exact Or.inl ((mem_twoSidedPseudoFrobenius.mp hA.1).2.2.1 Y (mem_starSet.mpr ⟨hY, hY1⟩))
    · exact Or.inl hA.2

@[simp]
theorem mem_adjoinSpecialGap (hS : IsUnipotentNumericalMonoid G S)
    {A X : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ specialGaps G S) :
    X ∈ adjoinSpecialGap hS hA ↔ X ∈ S ∨ X = A := Iff.rfl

theorem coe_adjoinSpecialGap (hS : IsUnipotentNumericalMonoid G S)
    {A : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ specialGaps G S) :
    (adjoinSpecialGap hS hA : Set _) = (S : Set _) ∪ {A} := by rfl

theorem le_adjoinSpecialGap (hS : IsUnipotentNumericalMonoid G S)
    {A : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ specialGaps G S) :
    S ≤ adjoinSpecialGap hS hA := fun _ hX ↦ Or.inl hX

/-- For `A ∈ SG(S)`, `S ∪ {A}` is a unipotent numerical monoid in `G`. -/
theorem isUnipotentNumericalMonoid_adjoinSpecialGap (hS : IsUnipotentNumericalMonoid G S)
    {A : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ specialGaps G S) :
    IsUnipotentNumericalMonoid G (adjoinSpecialGap hS hA) :=
  isUnipotentNumericalMonoid_of_le hS (le_adjoinSpecialGap hS hA) fun _ hX ↦
    hX.elim (fun h ↦ hS.le_natPoints h) (fun h ↦ h ▸ (mem_twoSidedPseudoFrobenius.mp hA.1).1)

/-- A gap `A ∈ G(ℕ) \ S` is a special gap of `S` if and only if `S ∪ {A}` is a unipotent
numerical monoid in `G`. -/
theorem mem_specialGaps_iff_adjoin_unm (hS : IsUnipotentNumericalMonoid G S)
    (hA : A ∈ gaps G S) :
    A ∈ specialGaps G S ↔
      ∃ T : Submonoid (upperUnitriangularGroup (Fin n) ℤ),
        (T : Set _) = (S : Set _) ∪ {A} ∧ IsUnipotentNumericalMonoid G T := by
  constructor
  · intro hSG
    exact ⟨adjoinSpecialGap hS hSG, coe_adjoinSpecialGap hS hSG,
      isUnipotentNumericalMonoid_adjoinSpecialGap hS hSG⟩
  · rintro ⟨T, hTcoe, _⟩
    rcases mem_gaps.mp hA with ⟨hAN, hAnotS⟩
    have hAT : A ∈ T := show A ∈ (T : Set _) from hTcoe ▸ Or.inr rfl
    have hST : S ≤ T := fun X hX ↦ show X ∈ (T : Set _) from hTcoe ▸ Or.inl hX
    refine ⟨mem_twoSidedPseudoFrobenius.mpr ⟨hAN, hAnotS, fun C hC ↦ ?_, fun C hC ↦ ?_⟩, ?_⟩
    · rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
      rcases (show A * C ∈ (S : Set _) ∪ {A} from hTcoe ▸ T.mul_mem hAT (hST hCS)) with
        hACS | hACA
      · exact hACS
      · exact absurd (mul_left_cancel (a := A)
          (by simpa only [mul_one] using Set.mem_singleton_iff.mp hACA)) hC1
    · rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
      rcases (show C * A ∈ (S : Set _) ∪ {A} from hTcoe ▸ T.mul_mem (hST hCS) hAT) with
        hCAS | hCAA
      · exact hCAS
      · exact absurd (mul_right_cancel (b := A)
          (by simpa only [one_mul] using Set.mem_singleton_iff.mp hCAA)) hC1
    · rcases (show A * A ∈ (S : Set _) ∪ {A} from hTcoe ▸ T.mul_mem hAT hAT) with
        hAAS | hAAA
      · exact hAAS
      · have hA1 : A = 1 := mul_left_cancel (a := A)
          (by simpa only [mul_one] using Set.mem_singleton_iff.mp hAAA)
        exact absurd (hA1 ▸ S.one_mem) hAnotS

/-- If `S` is an irreducible unipotent numerical monoid in `G`, then `F_t(S) = SG(S)`. -/
theorem twoSidedFrobenius_eq_specialGaps_of_isIrreducible (hIrr : IsIrreducible G S) :
    twoSidedFrobenius G (S : Set _) = specialGaps G S := by
  rcases (isIrreducible_def G S).mp hIrr with ⟨hS, hno⟩
  refine Set.Subset.antisymm (twoSidedFrobenius_subset_specialGaps hS.le_natPoints)
    fun D hD ↦ ?_
  by_contra hDnotF
  have hD' := mem_twoSidedPseudoFrobenius.mp hD.1
  let T₁ := adjoinSpecialGap hS hD
  let T₂ := adjoinTwoSidedFrobenius hS
  have hFne : (twoSidedFrobenius G (S : Set _)).Nonempty :=
    twoSidedFrobenius_nonempty hS fun hEq ↦ hD'.2.1 (hEq ▸ hD'.1)
  rcases hFne with ⟨F₀, hF₀⟩
  have hF₀' := mem_twoSidedFrobenius.mp hF₀
  have hST₁ : S < T₁ := lt_of_le_of_ne (le_adjoinSpecialGap hS hD) fun hEq ↦
    hD'.2.1 (hEq ▸ (mem_adjoinSpecialGap hS hD).mpr (Or.inr rfl))
  have hST₂ : S < T₂ := lt_of_le_of_ne (le_adjoinTwoSidedFrobenius hS) fun hEq ↦
    hF₀'.2.1 (hEq ▸ (mem_adjoinTwoSidedFrobenius hS).mpr (Or.inr hF₀))
  have hinf : T₁ ⊓ T₂ = S := by
    refine le_antisymm ?_ (le_inf hST₁.le hST₂.le)
    rintro X ⟨hX1, hX2⟩
    rcases (mem_adjoinSpecialGap hS hD).mp hX1 with hXS | rfl
    · exact hXS
    · rcases (mem_adjoinTwoSidedFrobenius hS).mp hX2 with hXS | hXF
      · exact hXS
      · exact absurd hXF hDnotF
  exact hno T₁ T₂ (isUnipotentNumericalMonoid_adjoinSpecialGap hS hD)
    (isUnipotentNumericalMonoid_adjoinTwoSidedFrobenius hS) hST₁ hST₂ hinf

/-- If `S` is a proper irreducible unipotent numerical monoid in `G`, then `|F_t(S)| = 1`. -/
theorem twoSidedFrobenius_ncard_eq_one_of_isIrreducible
    (hIrr : IsIrreducible G S) (hproper : S ≠ natPoints G) :
    (twoSidedFrobenius G (S : Set _)).ncard = 1 := by
  rcases (isIrreducible_def G S).mp hIrr with ⟨hS, hno⟩
  rcases twoSidedFrobenius_nonempty hS hproper with ⟨A₁, hA₁⟩
  refine Set.ncard_eq_one.mpr ⟨A₁, Set.eq_singleton_iff_unique_mem.mpr ⟨hA₁, fun A₂ hA₂ ↦ ?_⟩⟩
  have hA₁' := mem_twoSidedFrobenius.mp hA₁
  have hA₂' := mem_twoSidedFrobenius.mp hA₂
  by_contra hne
  let T₁ := adjoinSubsetTwoSidedFrobenius hS (Set.singleton_subset_iff.mpr hA₁)
  let T₂ := adjoinSubsetTwoSidedFrobenius hS (Set.singleton_subset_iff.mpr hA₂)
  have hST₁ : S < T₁ := lt_of_le_of_ne (le_adjoinSubsetTwoSidedFrobenius hS _) fun hEq ↦
    hA₁'.2.1 (hEq ▸ (mem_adjoinSubsetTwoSidedFrobenius hS _).mpr (Or.inr rfl))
  have hST₂ : S < T₂ := lt_of_le_of_ne (le_adjoinSubsetTwoSidedFrobenius hS _) fun hEq ↦
    hA₂'.2.1 (hEq ▸ (mem_adjoinSubsetTwoSidedFrobenius hS _).mpr (Or.inr rfl))
  have hinf : T₁ ⊓ T₂ = S := by
    refine le_antisymm ?_ (le_inf hST₁.le hST₂.le)
    rintro X ⟨hX1, hX2⟩
    rcases (mem_adjoinSubsetTwoSidedFrobenius hS _).mp hX1 with hXS | hXA₁
    · exact hXS
    · rw [Set.mem_singleton_iff] at hXA₁; subst hXA₁
      rcases (mem_adjoinSubsetTwoSidedFrobenius hS _).mp hX2 with hXS | hXA₂
      · exact hXS
      · rw [Set.mem_singleton_iff] at hXA₂
        exact absurd hXA₂.symm hne
  exact hno T₁ T₂ (isUnipotentNumericalMonoid_adjoinSubsetTwoSidedFrobenius hS _)
    (isUnipotentNumericalMonoid_adjoinSubsetTwoSidedFrobenius hS _) hST₁ hST₂ hinf

/-- Theorem `C:irreducibleimpliesF=1` / Introduction Theorem `intro:T6`: for a proper irreducible
unipotent numerical monoid `S`, `F_t(S) = SG(S)` and `|F_t(S)| = 1`. -/
theorem theorem_intro_T6 (hIrr : IsIrreducible G S) (hproper : S ≠ natPoints G) :
    twoSidedFrobenius G (S : Set _) = specialGaps G S ∧
      (twoSidedFrobenius G (S : Set _)).ncard = 1 :=
  ⟨twoSidedFrobenius_eq_specialGaps_of_isIrreducible hIrr,
    twoSidedFrobenius_ncard_eq_one_of_isIrreducible hIrr hproper⟩

private theorem mem_idempotentTorsion_val {I : IdempotentTorsion G S}
    {X : upperUnitriangularGroup (Fin n) ℤ} : X ∈ I ↔ X ∈ I.1 := by
  rcases I with ⟨v, h⟩; rw [IdempotentTorsion.mem_mk]

private theorem mem_torsionIdeal_val {I : TorsionIdeal G S}
    {X : upperUnitriangularGroup (Fin n) ℤ} : X ∈ I ↔ X ∈ I.1 := by
  rcases I with ⟨v, h⟩; rw [TorsionIdeal.mem_mk]

private theorem mem_selfTwoSidedIdeal_iff (hS : S ≤ natPoints G)
    {X : upperUnitriangularGroup (Fin n) ℤ} : X ∈ selfTwoSidedIdeal hS ↔ X ∈ S := by
  rw [← SetLike.mem_coe, coe_selfTwoSidedIdeal]; rfl

private def idempotentTorsionOfSubmonoid {T : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hST : S ≤ T) (hTG : T ≤ natPoints G) : IdempotentTorsion G S where
  val :=
    { val :=
        { carrier := (T : Set _)
          subset_natPoints' := hTG
          mul_right_mem' := fun _ _ hA hB ↦ T.mul_mem hA (hST hB)
          mul_left_mem' := fun _ _ hA hB ↦ T.mul_mem (hST hA) hB }
      subset_val := hST }
  isIdempotent := by
    change _ * _ = _
    ext X; rw [RelTwoSidedIdeal.mem_mul]
    exact ⟨fun ⟨_, hA, _, hB, h⟩ ↦ h ▸ T.mul_mem hA hB,
      fun hX ↦ ⟨X, hX, 1, T.one_mem, mul_one X⟩⟩

private theorem mem_idempotentTorsionOfSubmonoid
    {T : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hST : S ≤ T) (hTG : T ≤ natPoints G) {X : upperUnitriangularGroup (Fin n) ℤ} :
    X ∈ idempotentTorsionOfSubmonoid hST hTG ↔ X ∈ T := Iff.rfl

private def submonoidOfIdempotentTorsion (I : IdempotentTorsion G S) :
    Submonoid (upperUnitriangularGroup (Fin n) ℤ) where
  carrier := (I : Set _)
  one_mem' := one_mem_torsionIdeal I.1
  mul_mem' {A B} hA hB := by
    have hA' := mem_torsionIdeal_val.mp (mem_idempotentTorsion_val.mp hA)
    have hB' := mem_torsionIdeal_val.mp (mem_idempotentTorsion_val.mp hB)
    have hAB : A * B ∈ I.1.1 * I.1.1 := RelTwoSidedIdeal.mem_mul.mpr ⟨A, hA', B, hB', rfl⟩
    rw [I.isIdempotent.eq] at hAB
    exact mem_idempotentTorsion_val.mpr (mem_torsionIdeal_val.mpr hAB)

private theorem mem_submonoidOfIdempotentTorsion (I : IdempotentTorsion G S)
    {X : upperUnitriangularGroup (Fin n) ℤ} :
    X ∈ submonoidOfIdempotentTorsion I ↔ X ∈ I := Iff.rfl

private theorem exists_minimal_nontrivial_idempotentTorsion
    (hS : IsUnipotentNumericalMonoid G S) {I : IdempotentTorsion G S}
    (hIne : I.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints) :
    ∃ M : IdempotentTorsion G S,
      Minimal (fun J : IdempotentTorsion G S ↦ J.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints) M ∧
        M ≤ I := by
  classical
  have : Finite (TorsionIdeal G S) := finite_torsionIdeal hS
  have : Finite (IdempotentTorsion G S) :=
    Finite.of_injective (fun J : IdempotentTorsion G S ↦ J.1) fun J₁ J₂ h ↦ by
      ext X; exact SetLike.ext_iff.mp h X
  let P : Set (IdempotentTorsion G S) :=
    {J | J.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints ∧ J ≤ I}
  have hPfin : P.Finite := Set.toFinite P
  have hPne : hPfin.toFinset.Nonempty := ⟨I, hPfin.mem_toFinset.mpr ⟨hIne, le_rfl⟩⟩
  rcases Finset.exists_min_image hPfin.toFinset
    (fun J : IdempotentTorsion G S ↦
      ((J : Set _) \ (S : Set (upperUnitriangularGroup (Fin n) ℤ))).ncard) hPne with
    ⟨M, hM_fin, hM_min⟩
  rcases hPfin.mem_toFinset.mp hM_fin with ⟨hMne, hMI⟩
  refine ⟨M, ⟨hMne, fun K hKne hKM ↦ ?_⟩, hMI⟩
  by_contra hnot
  have hss : (K : Set (upperUnitriangularGroup (Fin n) ℤ)) \ (S : Set _) ⊂
      (M : Set (upperUnitriangularGroup (Fin n) ℤ)) \ (S : Set _) := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun X ⟨hXK, hXS⟩ ↦ ⟨hKM hXK, hXS⟩, fun hEq ↦ hnot ?_⟩
    intro X hXM
    by_cases hXS : X ∈ S
    · exact mem_idempotentTorsion_val.mpr (K.1.subset_val hXS)
    · exact (hEq.symm ▸ (show X ∈ (M : Set _) \ (S : Set _) from ⟨hXM, hXS⟩)).1
  have hMdiff_fin : ((M : Set (upperUnitriangularGroup (Fin n) ℤ)) \ (S : Set _)).Finite :=
    hS.finite_gaps.subset fun X ⟨hXM, hXS⟩ ↦
      ⟨M.1.1.subset_natPoints (mem_torsionIdeal_val.mp (mem_idempotentTorsion_val.mp hXM)), hXS⟩
  have hlt := Set.ncard_lt_ncard hss hMdiff_fin
  have hle := hM_min K (hPfin.mem_toFinset.mpr ⟨hKne, hKM.trans hMI⟩)
  omega

/-- Introduction Theorem `intro:T2`: a proper unipotent numerical monoid `S` in `G` is irreducible
if and only if `Rel_T(S, ⊆)` has a unique minimal nontrivial idempotent and `F_t(S) = SG(S)`. -/
theorem theorem_intro_T2 (hS : IsUnipotentNumericalMonoid G S) (hproper : S ≠ natPoints G) :
    IsIrreducible G S ↔
      (∃! M : IdempotentTorsion G S,
        Minimal (fun I : IdempotentTorsion G S ↦
          I.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints) M) ∧
      twoSidedFrobenius G (S : Set _) = specialGaps G S := by
  constructor
  · intro hIrr
    rcases theorem_intro_T6 hIrr hproper with ⟨hFSG, hFcard⟩
    refine ⟨?_, hFSG⟩
    rcases Set.ncard_eq_one.mp hFcard with ⟨F₀, hF₀eq⟩
    have hF₀ : F₀ ∈ twoSidedFrobenius G (S : Set _) := hF₀eq ▸ Set.mem_singleton F₀
    have hF₀' := mem_twoSidedFrobenius.mp hF₀
    let MF := idempotentTorsionOfSubmonoid (le_adjoinTwoSidedFrobenius hS)
      (isUnipotentNumericalMonoid_adjoinTwoSidedFrobenius hS).le_natPoints
    have hMF_ne : MF.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints := fun hEq ↦ by
      have hF₀_mem : F₀ ∈ MF.1.1 := mem_torsionIdeal_val.mp (mem_idempotentTorsion_val.mp
        ((mem_idempotentTorsionOfSubmonoid _ _).mpr ((mem_adjoinTwoSidedFrobenius hS).mpr
          (Or.inr hF₀))))
      exact hF₀'.2.1 ((mem_selfTwoSidedIdeal_iff hS.le_natPoints).mp (hEq ▸ hF₀_mem))
    have hle_every : ∀ I : IdempotentTorsion G S,
        I.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints → MF ≤ I := by
      intro I hIne
      let TI := submonoidOfIdempotentTorsion I
      have hTI_unm : IsUnipotentNumericalMonoid G TI :=
        isUnipotentNumericalMonoid_of_le hS
          (fun _ hX ↦ mem_idempotentTorsion_val.mpr (I.1.subset_val hX))
          (fun _ hX ↦ I.1.1.subset_natPoints
            (mem_torsionIdeal_val.mp (mem_idempotentTorsion_val.mp hX)))
      have hSTI_ne : TI ≠ S := fun hEq ↦ hIne (RelTwoSidedIdeal.ext fun X ↦
        ⟨fun hXI ↦ (mem_selfTwoSidedIdeal_iff hS.le_natPoints).mpr
            (hEq ▸ (mem_submonoidOfIdempotentTorsion I).mpr
              (mem_idempotentTorsion_val.mpr (mem_torsionIdeal_val.mpr hXI))),
         fun hXS ↦ mem_torsionIdeal_val.mp
            (I.1.subset_val ((mem_selfTwoSidedIdeal_iff hS.le_natPoints).mp hXS))⟩)
      have hF₀_mem : F₀ ∈ TI := by
        by_contra hF₀not
        have hDisj : Disjoint (twoSidedFrobenius G (S : Set _)) (TI : Set _) :=
          hF₀eq ▸ Set.disjoint_singleton_left.mpr hF₀not
        exact hSTI_ne ((isIrreducible_iff_maximal_disjoint_twoSidedFrobenius hS hFcard).mp hIrr
          TI hTI_unm (fun _ hX ↦ mem_idempotentTorsion_val.mpr (I.1.subset_val hX)) hDisj)
      intro X hX
      rcases (mem_adjoinTwoSidedFrobenius hS).mp ((mem_idempotentTorsionOfSubmonoid _ _).mp hX) with
        hXS | hXF
      · exact mem_idempotentTorsion_val.mpr (I.1.subset_val hXS)
      · have hEqF : X = F₀ := Set.mem_singleton_iff.mp (hF₀eq ▸ hXF)
        exact hEqF ▸ hF₀_mem
    have hMF_min : Minimal (fun I : IdempotentTorsion G S ↦
        I.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints) MF :=
      ⟨hMF_ne, fun I hIne _ ↦ hle_every I hIne⟩
    refine ⟨MF, hMF_min, fun J hJmin ↦ ?_⟩
    exact le_antisymm (hJmin.le_of_le hMF_ne (hle_every J hJmin.prop)) (hle_every J hJmin.prop)
  · rintro ⟨⟨M₀, hM₀min, hM₀uniq⟩, hFSG⟩
    have hFcard : (twoSidedFrobenius G (S : Set _)).ncard = 1 := by
      rcases twoSidedFrobenius_nonempty hS hproper with ⟨C₁, hC₁⟩
      refine Set.ncard_eq_one.mpr ⟨C₁, Set.eq_singleton_iff_unique_mem.mpr ⟨hC₁, fun C₂ hC₂ ↦ ?_⟩⟩
      have hC₂' := mem_twoSidedFrobenius.mp hC₂
      by_contra hne
      let I₁ := idempotentTorsionOfSubmonoid
        (le_adjoinSubsetTwoSidedFrobenius hS (Set.singleton_subset_iff.mpr hC₁))
        (isUnipotentNumericalMonoid_adjoinSubsetTwoSidedFrobenius hS
          (Set.singleton_subset_iff.mpr hC₁)).le_natPoints
      let I₂ := idempotentTorsionOfSubmonoid
        (le_adjoinSubsetTwoSidedFrobenius hS (Set.singleton_subset_iff.mpr hC₂))
        (isUnipotentNumericalMonoid_adjoinSubsetTwoSidedFrobenius hS
          (Set.singleton_subset_iff.mpr hC₂)).le_natPoints
      have hMinSingle : ∀ {C : upperUnitriangularGroup (Fin n) ℤ}
          (hC : C ∈ twoSidedFrobenius G (S : Set _)),
          let IC := idempotentTorsionOfSubmonoid (le_adjoinSubsetTwoSidedFrobenius hS
            (Set.singleton_subset_iff.mpr hC))
            (isUnipotentNumericalMonoid_adjoinSubsetTwoSidedFrobenius hS
              (Set.singleton_subset_iff.mpr hC)).le_natPoints
          Minimal (fun J : IdempotentTorsion G S ↦
            J.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints) IC := by
        intro C hC IC
        have hC' := mem_twoSidedFrobenius.mp hC
        refine ⟨fun hEq ↦ ?_, fun J hJne hJle X hX ↦ ?_⟩
        · have hC_mem : C ∈ IC.1.1 := mem_torsionIdeal_val.mp (mem_idempotentTorsion_val.mp
            ((mem_idempotentTorsionOfSubmonoid _ _).mpr
              ((mem_adjoinSubsetTwoSidedFrobenius hS _).mpr (Or.inr rfl))))
          exact hC'.2.1 ((mem_selfTwoSidedIdeal_iff hS.le_natPoints).mp (hEq ▸ hC_mem))
        · rcases (mem_adjoinSubsetTwoSidedFrobenius hS _).mp
              ((mem_idempotentTorsionOfSubmonoid _ _).mp hX) with hXS | rfl
          · exact mem_idempotentTorsion_val.mpr (J.1.subset_val hXS)
          · by_contra hCJ
            refine hJne (RelTwoSidedIdeal.ext fun Y ↦ ⟨fun hYJ ↦ ?_, fun hYS ↦
              mem_torsionIdeal_val.mp
                (J.1.subset_val ((mem_selfTwoSidedIdeal_iff hS.le_natPoints).mp hYS))⟩)
            have hY_in := (mem_adjoinSubsetTwoSidedFrobenius hS _).mp
              ((mem_idempotentTorsionOfSubmonoid _ _).mp
                (hJle (mem_idempotentTorsion_val.mpr (mem_torsionIdeal_val.mpr hYJ))))
            rcases hY_in with hYS | hYC
            · exact (mem_selfTwoSidedIdeal_iff hS.le_natPoints).mpr hYS
            · rw [Set.mem_singleton_iff] at hYC; subst hYC
              exact absurd (mem_idempotentTorsion_val.mpr (mem_torsionIdeal_val.mpr hYJ)) hCJ
      have hEq1 : I₁ = M₀ := hM₀uniq I₁ (hMinSingle hC₁)
      have hEq2 : I₂ = M₀ := hM₀uniq I₂ (hMinSingle hC₂)
      have hC₂_in_I₂ : C₂ ∈ I₂ := (mem_idempotentTorsionOfSubmonoid _ _).mpr
        ((mem_adjoinSubsetTwoSidedFrobenius hS _).mpr (Or.inr rfl))
      have hC₂_in_I₁ : C₂ ∈ I₁ := hEq1.symm ▸ hEq2 ▸ hC₂_in_I₂
      rcases (mem_adjoinSubsetTwoSidedFrobenius hS _).mp
          ((mem_idempotentTorsionOfSubmonoid _ _).mp hC₂_in_I₁) with hC₂S | hC₂C₁
      · exact hC₂'.2.1 hC₂S
      · exact hne (Set.mem_singleton_iff.mp hC₂C₁)
    refine (isIrreducible_def G S).mpr ⟨hS, fun T₁ T₂ hT₁ hT₂ hST₁ hST₂ hinf ↦ ?_⟩
    let I₁ := idempotentTorsionOfSubmonoid hST₁.le hT₁.le_natPoints
    let I₂ := idempotentTorsionOfSubmonoid hST₂.le hT₂.le_natPoints
    have hI₁ne : I₁.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints := fun hEq ↦
      hST₁.ne' (Submonoid.ext fun X ↦
        ⟨fun hX ↦ (mem_selfTwoSidedIdeal_iff hS.le_natPoints).mp
            (hEq ▸ mem_torsionIdeal_val.mp (mem_idempotentTorsion_val.mp
              ((mem_idempotentTorsionOfSubmonoid _ _).mpr hX))),
         fun hX ↦ hST₁.le hX⟩)
    have hI₂ne : I₂.1.1 ≠ selfTwoSidedIdeal hS.le_natPoints := fun hEq ↦
      hST₂.ne' (Submonoid.ext fun X ↦
        ⟨fun hX ↦ (mem_selfTwoSidedIdeal_iff hS.le_natPoints).mp
            (hEq ▸ mem_torsionIdeal_val.mp (mem_idempotentTorsion_val.mp
              ((mem_idempotentTorsionOfSubmonoid _ _).mpr hX))),
         fun hX ↦ hST₂.le hX⟩)
    rcases exists_minimal_nontrivial_idempotentTorsion hS hI₁ne with ⟨M₁, hM₁min, hM₁le⟩
    rcases exists_minimal_nontrivial_idempotentTorsion hS hI₂ne with ⟨M₂, hM₂min, hM₂le⟩
    rw [hM₀uniq M₁ hM₁min] at hM₁le
    rw [hM₀uniq M₂ hM₂min] at hM₂le
    have hM₀sub : (M₀ : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ (S : Set _) := fun X hX ↦ by
      have hXM₀ : X ∈ M₀ := hX
      have h1 : X ∈ T₁ :=
        (mem_idempotentTorsionOfSubmonoid hST₁.le hT₁.le_natPoints).mp (hM₁le hXM₀)
      have h2 : X ∈ T₂ :=
        (mem_idempotentTorsionOfSubmonoid hST₂.le hT₂.le_natPoints).mp (hM₂le hXM₀)
      have h12 : X ∈ (T₁ ⊓ T₂ : Submonoid _) := ⟨h1, h2⟩
      rwa [hinf] at h12
    exact hM₀min.prop (RelTwoSidedIdeal.ext fun X ↦
      ⟨fun hX ↦ (mem_selfTwoSidedIdeal_iff hS.le_natPoints).mpr
          (hM₀sub (mem_idempotentTorsion_val.mpr (mem_torsionIdeal_val.mpr hX))),
       fun hX ↦ mem_torsionIdeal_val.mp
          (M₀.1.subset_val ((mem_selfTwoSidedIdeal_iff hS.le_natPoints).mp hX))⟩)

end SpecialGaps

end Papers.arxiv_2407_06319
