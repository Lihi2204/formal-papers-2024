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

public import Papers.arxiv_2407_06319.UnipotentMonoid

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# Frobenius Sets and Irreducibility Criteria

Defines the left, right, and two-sided Frobenius sets `F_l(I)`, `F_r(I)`, and `F_t(I)` relative
to a subgroup `G ≤ U(n, ℤ)`, proves their finiteness, nonemptiness, incomparability, and closure
under adjunction to a unipotent numerical monoid `S`, and establishes the irreducibility
characterizations and sufficient criteria when `|F(S)| = 1`.

## Main declarations

* `leftFrobenius`, `rightFrobenius`, `twoSidedFrobenius`: Frobenius sets `F_l`, `F_r`, `F_t`.
* `mem_twoSidedFrobenius_of_maximal_gaps`, `exists_entrywiseLE_maximal_gaps`,
  `twoSidedFrobenius_nonempty`, `leftFrobenius_nonempty`, `rightFrobenius_nonempty`,
  `leftFrobenius_eq_rightFrobenius_of_comm`: nonemptiness and commutative coincidence.
* `not_exists_mul_of_mem_leftFrobenius`, `not_exists_mul_of_mem_rightFrobenius`,
  `not_exists_mul_of_mem_twoSidedFrobenius`: incomparability (Remark `R:absurd`).
* `adjoinLeftFrobenius`, `adjoinRightFrobenius`, `adjoinSubsetTwoSidedFrobenius`,
  `adjoinTwoSidedFrobenius`: overmonoids `S ∪ F` and `S ∪ C` (Proposition `P:SunionF`).
* `isIrreducible_iff_maximal_disjoint_*Frobenius`, `maximal_eq_*Frobenius_iff_maximal_disjoint`,
  `isIrreducible_iff_maximal_eq_*Frobenius`: irreducibility characterizations
  (Theorems `T:twocharacterizationsofirr` and `T:threecharacterizationsofirr3`).
* `isIrreducible_of_*Frobenius_card_one`, `theorem_intro_T5`: sufficient irreducibility criteria
  (Theorem `T:irreducibility` and Introduction Theorem `intro:T5`).

## Source correspondence

Formalizes Section `S:Frobenius` and Introduction Theorem `intro:T5` of Mahir Bilen Can and
Naufil Sakran, *Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`. In the two-sided
case of Theorem `T:threecharacterizationsofirr3`, `(2) → (3)` is proved via a maximal overmonoid
avoiding the unique element of `F_t(S)` and singleton adjunction `adjoinSubsetTwoSidedFrobenius`.

## Formalization Notes

None in the formalized theorem statements.
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

/-! ### Frobenius Sets and Basic Properties -/

/-- The left Frobenius set `F_l(I) = {A ∈ G(ℕ) | A ∉ I ∧ A · G(ℕ)* ⊆ I}`. -/
def leftFrobenius {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A | A ∈ natPoints G ∧ A ∉ I ∧ ∀ X ∈ starSet (natPoints G : Set _), A * X ∈ I}

/-- The right Frobenius set `F_r(I) = {A ∈ G(ℕ) | A ∉ I ∧ G(ℕ)* · A ⊆ I}`. -/
def rightFrobenius {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A | A ∈ natPoints G ∧ A ∉ I ∧ ∀ X ∈ starSet (natPoints G : Set _), X * A ∈ I}

/-- The two-sided Frobenius set `F_t(I) = {A ∈ G(ℕ) | A ∉ I ∧ A · G(ℕ)* ⊆ I ∧ G(ℕ)* · A ⊆ I}`. -/
def twoSidedFrobenius {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A | A ∈ natPoints G ∧ A ∉ I ∧
    (∀ X ∈ starSet (natPoints G : Set _), A * X ∈ I) ∧
    (∀ X ∈ starSet (natPoints G : Set _), X * A ∈ I)}

variable {n : ℕ}
variable {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
variable {S T : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
variable {I : Set (upperUnitriangularGroup (Fin n) ℤ)}
variable {A B : upperUnitriangularGroup (Fin n) ℤ}

@[simp]
theorem mem_leftFrobenius :
    A ∈ leftFrobenius G I ↔
      A ∈ natPoints G ∧ A ∉ I ∧ ∀ X ∈ starSet (natPoints G : Set _), A * X ∈ I := by rfl

@[simp]
theorem mem_rightFrobenius :
    A ∈ rightFrobenius G I ↔
      A ∈ natPoints G ∧ A ∉ I ∧ ∀ X ∈ starSet (natPoints G : Set _), X * A ∈ I := by rfl

@[simp]
theorem mem_twoSidedFrobenius :
    A ∈ twoSidedFrobenius G I ↔
      A ∈ natPoints G ∧ A ∉ I ∧
        (∀ X ∈ starSet (natPoints G : Set _), A * X ∈ I) ∧
        (∀ X ∈ starSet (natPoints G : Set _), X * A ∈ I) := by rfl

/-- The two-sided Frobenius set is the intersection of the left and right Frobenius sets. -/
theorem twoSidedFrobenius_eq_inter (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedFrobenius G I = leftFrobenius G I ∩ rightFrobenius G I := by
  ext A
  simp only [mem_twoSidedFrobenius, Set.mem_inter_iff, mem_leftFrobenius, mem_rightFrobenius]
  tauto

theorem twoSidedFrobenius_subset_leftFrobenius (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedFrobenius G I ⊆ leftFrobenius G I := by
  rw [twoSidedFrobenius_eq_inter]; exact Set.inter_subset_left

theorem twoSidedFrobenius_subset_rightFrobenius (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedFrobenius G I ⊆ rightFrobenius G I := by
  rw [twoSidedFrobenius_eq_inter]; exact Set.inter_subset_right

theorem disjoint_leftFrobenius (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) : Disjoint (leftFrobenius G I) I :=
  Set.disjoint_left.mpr fun _ hA ↦ hA.2.1

theorem disjoint_rightFrobenius (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) : Disjoint (rightFrobenius G I) I :=
  Set.disjoint_left.mpr fun _ hA ↦ hA.2.1

theorem disjoint_twoSidedFrobenius (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) : Disjoint (twoSidedFrobenius G I) I :=
  Set.disjoint_left.mpr fun _ hA ↦ hA.2.1

theorem leftFrobenius_subset_gaps (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    leftFrobenius G (S : Set _) ⊆ gaps G S := fun _ hA ↦ mem_gaps.mpr ⟨hA.1, hA.2.1⟩

theorem rightFrobenius_subset_gaps (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    rightFrobenius G (S : Set _) ⊆ gaps G S := fun _ hA ↦ mem_gaps.mpr ⟨hA.1, hA.2.1⟩

theorem twoSidedFrobenius_subset_gaps (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedFrobenius G (S : Set _) ⊆ gaps G S := fun _ hA ↦ mem_gaps.mpr ⟨hA.1, hA.2.1⟩

private theorem gaps_finite (hS : IsUnipotentNumericalMonoid G S) : (gaps G S).Finite :=
  hS.finite_gaps.subset fun _ h ↦ mem_gaps.mp h

theorem leftFrobenius_finite (hS : IsUnipotentNumericalMonoid G S) :
    (leftFrobenius G (S : Set _)).Finite :=
  (gaps_finite hS).subset (leftFrobenius_subset_gaps G S)

theorem rightFrobenius_finite (hS : IsUnipotentNumericalMonoid G S) :
    (rightFrobenius G (S : Set _)).Finite :=
  (gaps_finite hS).subset (rightFrobenius_subset_gaps G S)

theorem twoSidedFrobenius_finite (hS : IsUnipotentNumericalMonoid G S) :
    (twoSidedFrobenius G (S : Set _)).Finite :=
  (gaps_finite hS).subset (twoSidedFrobenius_subset_gaps G S)

/-- Every `entrywiseLE`-maximal element of `gaps G S` lies in `F_t(S)`. -/
theorem mem_twoSidedFrobenius_of_maximal_gaps
    (hA : A ∈ gaps G S) (hmax : ∀ B ∈ gaps G S, entrywiseLE A B → B = A) :
    A ∈ twoSidedFrobenius G (S : Set _) := by
  rcases mem_gaps.mp hA with ⟨hAN, hAnotS⟩
  refine ⟨hAN, hAnotS, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
    by_contra hnot
    have hEq := hmax (A * X) (mem_gaps.mpr ⟨mul_mem hAN hXN, hnot⟩)
      (entrywiseLE_mul_right (mem_natPoints.mp hAN).2 (mem_natPoints.mp hXN).2)
    exact hX1 (mul_left_cancel (a := A) (by simpa using hEq))
  · rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
    by_contra hnot
    have hEq := hmax (X * A) (mem_gaps.mpr ⟨mul_mem hXN hAN, hnot⟩)
      (entrywiseLE_mul_left (mem_natPoints.mp hXN).2 (mem_natPoints.mp hAN).2)
    exact hX1 (mul_right_cancel (b := A) (by simpa using hEq))

private theorem eq_of_entrywiseLE_of_weight_le
    (hA : A ∈ unipotentNatMonoid n) (hB : B ∈ unipotentNatMonoid n)
    (hle : entrywiseLE A B) (hw : weight B ≤ weight A) : B = A := by
  have hle' := (entrywiseLE_def A B).mp hle
  apply ext_entry
  intro i j hij
  by_contra hne
  have hterm_le : ∀ r s : Fin n,
      (if r < s then (entry A r s).toNat else 0) ≤
        (if r < s then (entry B r s).toNat else 0) := by
    intro r s
    split_ifs
    · have := hle' r s; have := mem_unipotentNatMonoid.mp hA r s
      have := mem_unipotentNatMonoid.mp hB r s; omega
    · exact le_rfl
  have hrow_lt : (∑ s : Fin n, if i < s then (entry A i s).toNat else 0) <
      (∑ s : Fin n, if i < s then (entry B i s).toNat else 0) := by
    refine Finset.sum_lt_sum (fun s _ ↦ hterm_le i s) ⟨j, Finset.mem_univ j, ?_⟩
    have := hle' i j; have := mem_unipotentNatMonoid.mp hA i j
    have := mem_unipotentNatMonoid.mp hB i j
    simp only [hij, ↓reduceIte]; omega
  have hw_lt : weight A < weight B := by
    rw [weight_def, weight_def]
    exact Finset.sum_lt_sum (fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hterm_le r s)
      ⟨i, Finset.mem_univ i, hrow_lt⟩
  omega

private theorem gaps_nonempty_of_ne (hSle : S ≤ natPoints G) (hproper : S ≠ natPoints G) :
    (gaps G S).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  refine hproper (le_antisymm hSle fun A hA ↦ ?_)
  by_contra hnot
  exact Set.notMem_empty A (h ▸ mem_gaps.mpr ⟨hA, hnot⟩)

/-- Every proper unipotent numerical monoid has an `entrywiseLE`-maximal gap. -/
theorem exists_entrywiseLE_maximal_gaps
    (hS : IsUnipotentNumericalMonoid G S) (hproper : S ≠ natPoints G) :
    ∃ A ∈ gaps G S, ∀ B ∈ gaps G S, entrywiseLE A B → B = A := by
  classical
  have hfin := gaps_finite hS
  have hne : hfin.toFinset.Nonempty := by
    rcases gaps_nonempty_of_ne hS.le_natPoints hproper with ⟨X, hX⟩
    exact ⟨X, hfin.mem_toFinset.mpr hX⟩
  rcases Finset.exists_max_image hfin.toFinset weight hne with ⟨A, hA_fin, hA_max⟩
  have hA : A ∈ gaps G S := hfin.mem_toFinset.mp hA_fin
  refine ⟨A, hA, fun B hB hle ↦ eq_of_entrywiseLE_of_weight_le
    (mem_natPoints.mp (mem_gaps.mp hA).1).2 (mem_natPoints.mp (mem_gaps.mp hB).1).2 hle
    (hA_max B (hfin.mem_toFinset.mpr hB))⟩

/-- For a proper unipotent numerical monoid `S`, `F_t(S)` is nonempty. -/
theorem twoSidedFrobenius_nonempty
    (hS : IsUnipotentNumericalMonoid G S) (hproper : S ≠ natPoints G) :
    (twoSidedFrobenius G (S : Set _)).Nonempty := by
  rcases exists_entrywiseLE_maximal_gaps hS hproper with ⟨A, hA, hmax⟩
  exact ⟨A, mem_twoSidedFrobenius_of_maximal_gaps hA hmax⟩

/-- For a proper unipotent numerical monoid `S`, `F_l(S)` is nonempty. -/
theorem leftFrobenius_nonempty
    (hS : IsUnipotentNumericalMonoid G S) (hproper : S ≠ natPoints G) :
    (leftFrobenius G (S : Set _)).Nonempty :=
  (twoSidedFrobenius_nonempty hS hproper).mono (twoSidedFrobenius_subset_leftFrobenius G _)

/-- For a proper unipotent numerical monoid `S`, `F_r(S)` is nonempty. -/
theorem rightFrobenius_nonempty
    (hS : IsUnipotentNumericalMonoid G S) (hproper : S ≠ natPoints G) :
    (rightFrobenius G (S : Set _)).Nonempty :=
  (twoSidedFrobenius_nonempty hS hproper).mono (twoSidedFrobenius_subset_rightFrobenius G _)

/-- If a unipotent numerical monoid `S` is commutative, then `F_l(S) = F_r(S)`. -/
theorem leftFrobenius_eq_rightFrobenius_of_comm
    (hS : IsUnipotentNumericalMonoid G S) (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    leftFrobenius G (S : Set _) = rightFrobenius G (S : Set _) := by
  have hGcomm := comm_natPoints_of_comm hS hcomm
  ext A
  simp only [mem_leftFrobenius, mem_rightFrobenius]
  refine and_congr_right fun hA ↦ and_congr_right fun _ ↦ forall₂_congr fun X hX ↦ ?_
  rw [hGcomm A hA X (mem_starSet.mp hX).1]

/-- If a unipotent numerical monoid `S` is commutative, then `F_t(S) = F_l(S)`. -/
theorem twoSidedFrobenius_eq_leftFrobenius_of_comm
    (hS : IsUnipotentNumericalMonoid G S) (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    twoSidedFrobenius G (S : Set _) = leftFrobenius G (S : Set _) := by
  rw [twoSidedFrobenius_eq_inter, ← leftFrobenius_eq_rightFrobenius_of_comm hS hcomm,
    Set.inter_self]

/-- If a unipotent numerical monoid `S` is commutative, then `F_t(S) = F_r(S)`. -/
theorem twoSidedFrobenius_eq_rightFrobenius_of_comm
    (hS : IsUnipotentNumericalMonoid G S) (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    twoSidedFrobenius G (S : Set _) = rightFrobenius G (S : Set _) := by
  rw [twoSidedFrobenius_eq_leftFrobenius_of_comm hS hcomm,
    leftFrobenius_eq_rightFrobenius_of_comm hS hcomm]

/-! ### Incomparability inside Frobenius Sets -/

/-- No element of `F_l(I)` is a right `G(ℕ)*`-multiple of another element of `F_l(I)`. -/
theorem not_exists_mul_of_mem_leftFrobenius
    (hA : A ∈ leftFrobenius G I) (hB : B ∈ leftFrobenius G I) :
    ¬ ∃ C ∈ starSet (natPoints G : Set _), A = B * C := by
  rintro ⟨C, hC, rfl⟩; exact hA.2.1 (hB.2.2 C hC)

/-- No element of `F_r(I)` is a left `G(ℕ)*`-multiple of another element of `F_r(I)`. -/
theorem not_exists_mul_of_mem_rightFrobenius
    (hA : A ∈ rightFrobenius G I) (hB : B ∈ rightFrobenius G I) :
    ¬ ∃ C ∈ starSet (natPoints G : Set _), A = C * B := by
  rintro ⟨C, hC, rfl⟩; exact hA.2.1 (hB.2.2 C hC)

/-- Elements of `F_t(I)` are incomparable under both left and right `G(ℕ)*`-multiplication. -/
theorem not_exists_mul_of_mem_twoSidedFrobenius
    (hA : A ∈ twoSidedFrobenius G I) (hB : B ∈ twoSidedFrobenius G I) :
    (¬ ∃ C ∈ starSet (natPoints G : Set _), A = B * C) ∧
      (¬ ∃ D ∈ starSet (natPoints G : Set _), A = D * B) :=
  ⟨not_exists_mul_of_mem_leftFrobenius (twoSidedFrobenius_subset_leftFrobenius G I hA)
      (twoSidedFrobenius_subset_leftFrobenius G I hB),
    not_exists_mul_of_mem_rightFrobenius (twoSidedFrobenius_subset_rightFrobenius G I hA)
      (twoSidedFrobenius_subset_rightFrobenius G I hB)⟩

/-! ### Adjoining Frobenius Sets -/

/-- The overmonoid `S ∪ F_l(S)` obtained by adjoining the left Frobenius set to `S`. -/
def adjoinLeftFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    Submonoid (upperUnitriangularGroup (Fin n) ℤ) where
  carrier := (S : Set _) ∪ leftFrobenius G (S : Set _)
  one_mem' := Or.inl S.one_mem
  mul_mem' := by
    rintro A B (hA | hA) (hB | hB)
    · exact Or.inl (S.mul_mem hA hB)
    · by_cases hAB : A * B ∈ S
      · exact Or.inl hAB
      · refine Or.inr ⟨mul_mem (hS.le_natPoints hA) hB.1, hAB, fun C hC ↦ ?_⟩
        rw [mul_assoc]; exact S.mul_mem hA (hB.2.2 C hC)
    · by_cases hB1 : B = 1
      · subst hB1; simpa using Or.inr hA
      · exact Or.inl (hA.2.2 B (mem_starSet.mpr ⟨hS.le_natPoints hB, hB1⟩))
    · exact Or.inl (hA.2.2 B (mem_starSet.mpr ⟨hB.1, fun h1 ↦ hB.2.1 (h1 ▸ S.one_mem)⟩))

@[simp]
theorem mem_adjoinLeftFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    A ∈ adjoinLeftFrobenius hS ↔ A ∈ S ∨ A ∈ leftFrobenius G (S : Set _) := by rfl

theorem coe_adjoinLeftFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    (adjoinLeftFrobenius hS : Set _) = (S : Set _) ∪ leftFrobenius G (S : Set _) := by rfl

theorem le_adjoinLeftFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    S ≤ adjoinLeftFrobenius hS := fun _ hA ↦ Or.inl hA

/-- `S ∪ F_l(S)` is a unipotent numerical monoid in `G`. -/
theorem isUnipotentNumericalMonoid_adjoinLeftFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    IsUnipotentNumericalMonoid G (adjoinLeftFrobenius hS) :=
  isUnipotentNumericalMonoid_of_le hS (le_adjoinLeftFrobenius hS) fun _ hA ↦
    hA.elim (fun h ↦ hS.le_natPoints h) (fun h ↦ h.1)

/-- The overmonoid `S ∪ F_r(S)` obtained by adjoining the right Frobenius set to `S`. -/
def adjoinRightFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    Submonoid (upperUnitriangularGroup (Fin n) ℤ) where
  carrier := (S : Set _) ∪ rightFrobenius G (S : Set _)
  one_mem' := Or.inl S.one_mem
  mul_mem' := by
    rintro A B (hA | hA) (hB | hB)
    · exact Or.inl (S.mul_mem hA hB)
    · by_cases hA1 : A = 1
      · subst hA1; simpa using Or.inr hB
      · exact Or.inl (hB.2.2 A (mem_starSet.mpr ⟨hS.le_natPoints hA, hA1⟩))
    · by_cases hAB : A * B ∈ S
      · exact Or.inl hAB
      · refine Or.inr ⟨mul_mem hA.1 (hS.le_natPoints hB), hAB, fun C hC ↦ ?_⟩
        rw [← mul_assoc]; exact S.mul_mem (hA.2.2 C hC) hB
    · exact Or.inl (hB.2.2 A (mem_starSet.mpr ⟨hA.1, fun h1 ↦ hA.2.1 (h1 ▸ S.one_mem)⟩))

@[simp]
theorem mem_adjoinRightFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    A ∈ adjoinRightFrobenius hS ↔ A ∈ S ∨ A ∈ rightFrobenius G (S : Set _) := by rfl

theorem coe_adjoinRightFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    (adjoinRightFrobenius hS : Set _) = (S : Set _) ∪ rightFrobenius G (S : Set _) := by rfl

theorem le_adjoinRightFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    S ≤ adjoinRightFrobenius hS := fun _ hA ↦ Or.inl hA

/-- `S ∪ F_r(S)` is a unipotent numerical monoid in `G`. -/
theorem isUnipotentNumericalMonoid_adjoinRightFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    IsUnipotentNumericalMonoid G (adjoinRightFrobenius hS) :=
  isUnipotentNumericalMonoid_of_le hS (le_adjoinRightFrobenius hS) fun _ hA ↦
    hA.elim (fun h ↦ hS.le_natPoints h) (fun h ↦ h.1)

/-- The overmonoid `S ∪ C` obtained by adjoining any subset `C ⊆ F_t(S)` to `S`. -/
def adjoinSubsetTwoSidedFrobenius (hS : IsUnipotentNumericalMonoid G S)
    {C : Set (upperUnitriangularGroup (Fin n) ℤ)}
    (hC : C ⊆ twoSidedFrobenius G (S : Set _)) :
    Submonoid (upperUnitriangularGroup (Fin n) ℤ) where
  carrier := (S : Set _) ∪ C
  one_mem' := Or.inl S.one_mem
  mul_mem' := by
    rintro A B (hA | hA) (hB | hB)
    · exact Or.inl (S.mul_mem hA hB)
    · by_cases hA1 : A = 1
      · subst hA1; simpa using Or.inr hB
      · exact Or.inl ((hC hB).2.2.2 A (mem_starSet.mpr ⟨hS.le_natPoints hA, hA1⟩))
    · by_cases hB1 : B = 1
      · subst hB1; simpa using Or.inr hA
      · exact Or.inl ((hC hA).2.2.1 B (mem_starSet.mpr ⟨hS.le_natPoints hB, hB1⟩))
    · have hB' := hC hB
      exact Or.inl ((hC hA).2.2.1 B (mem_starSet.mpr ⟨hB'.1, fun h1 ↦ hB'.2.1 (h1 ▸ S.one_mem)⟩))

@[simp]
theorem mem_adjoinSubsetTwoSidedFrobenius (hS : IsUnipotentNumericalMonoid G S)
    {C : Set (upperUnitriangularGroup (Fin n) ℤ)} (hC : C ⊆ twoSidedFrobenius G (S : Set _)) :
    A ∈ adjoinSubsetTwoSidedFrobenius hS hC ↔ A ∈ S ∨ A ∈ C := by rfl

theorem coe_adjoinSubsetTwoSidedFrobenius (hS : IsUnipotentNumericalMonoid G S)
    {C : Set (upperUnitriangularGroup (Fin n) ℤ)} (hC : C ⊆ twoSidedFrobenius G (S : Set _)) :
    (adjoinSubsetTwoSidedFrobenius hS hC : Set _) = (S : Set _) ∪ C := by rfl

theorem le_adjoinSubsetTwoSidedFrobenius (hS : IsUnipotentNumericalMonoid G S)
    {C : Set (upperUnitriangularGroup (Fin n) ℤ)} (hC : C ⊆ twoSidedFrobenius G (S : Set _)) :
    S ≤ adjoinSubsetTwoSidedFrobenius hS hC := fun _ hA ↦ Or.inl hA

/-- `S ∪ C` is a unipotent numerical monoid in `G` for any `C ⊆ F_t(S)`. -/
theorem isUnipotentNumericalMonoid_adjoinSubsetTwoSidedFrobenius
    (hS : IsUnipotentNumericalMonoid G S) {C : Set (upperUnitriangularGroup (Fin n) ℤ)}
    (hC : C ⊆ twoSidedFrobenius G (S : Set _)) :
    IsUnipotentNumericalMonoid G (adjoinSubsetTwoSidedFrobenius hS hC) :=
  isUnipotentNumericalMonoid_of_le hS (le_adjoinSubsetTwoSidedFrobenius hS hC) fun _ hA ↦
    hA.elim (fun h ↦ hS.le_natPoints h) (fun h ↦ (hC h).1)

/-- The overmonoid `S ∪ F_t(S)` obtained by adjoining the two-sided Frobenius set to `S`. -/
def adjoinTwoSidedFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    Submonoid (upperUnitriangularGroup (Fin n) ℤ) :=
  adjoinSubsetTwoSidedFrobenius hS Set.Subset.rfl

@[simp]
theorem mem_adjoinTwoSidedFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    A ∈ adjoinTwoSidedFrobenius hS ↔ A ∈ S ∨ A ∈ twoSidedFrobenius G (S : Set _) := by rfl

theorem coe_adjoinTwoSidedFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    (adjoinTwoSidedFrobenius hS : Set _) = (S : Set _) ∪ twoSidedFrobenius G (S : Set _) := by rfl

theorem le_adjoinTwoSidedFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    S ≤ adjoinTwoSidedFrobenius hS := le_adjoinSubsetTwoSidedFrobenius hS Set.Subset.rfl

/-- `S ∪ F_t(S)` is a unipotent numerical monoid in `G`. -/
theorem isUnipotentNumericalMonoid_adjoinTwoSidedFrobenius (hS : IsUnipotentNumericalMonoid G S) :
    IsUnipotentNumericalMonoid G (adjoinTwoSidedFrobenius hS) :=
  isUnipotentNumericalMonoid_adjoinSubsetTwoSidedFrobenius hS Set.Subset.rfl

/-! ### Two-Way Characterization of Irreducibility -/

private theorem isIrreducible_iff_maximal_disjoint_aux
    (hS : IsUnipotentNumericalMonoid G S) {F : Set (upperUnitriangularGroup (Fin n) ℤ)}
    (hDisjS : Disjoint F (S : Set _)) (hcard : F.ncard = 1)
    {M : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hM : IsUnipotentNumericalMonoid G M) (hMcoe : (M : Set _) = (S : Set _) ∪ F) :
    IsIrreducible G S ↔
      ∀ T, IsUnipotentNumericalMonoid G T → S ≤ T → Disjoint F (T : Set _) → T = S := by
  rcases Set.ncard_eq_one.mp hcard with ⟨C, hFC⟩
  have hCF : C ∈ F := hFC ▸ Set.mem_singleton C
  have hCnotS : C ∉ S := Set.disjoint_left.mp hDisjS hCF
  constructor
  · intro hIrr T hT hST hDisj
    by_contra hne
    have hSM_le : S ≤ M := fun A hA ↦ show A ∈ (M : Set _) from hMcoe ▸ Or.inl hA
    have hCM : C ∈ M := show C ∈ (M : Set _) from hMcoe ▸ Or.inr hCF
    have hinf : T ⊓ M = S := le_antisymm (fun A ⟨hAT, hAM⟩ ↦
      (show A ∈ (S : Set _) ∪ F from hMcoe ▸ hAM).elim id
        fun hAF ↦ absurd hAT (Set.disjoint_left.mp hDisj hAF)) (le_inf hST hSM_le)
    exact ((isIrreducible_def G S).mp hIrr).2 T M hT hM (lt_of_le_of_ne hST (Ne.symm hne))
      (lt_of_le_of_ne hSM_le fun hEq ↦ hCnotS (hEq ▸ hCM)) hinf
  · intro hmax
    refine (isIrreducible_def G S).mpr ⟨hS, fun T₁ T₂ hT₁ hT₂ hST₁ hST₂ hinf ↦ ?_⟩
    have hCnot : C ∉ T₁ ⊓ T₂ := hinf.symm ▸ hCnotS
    by_cases hC1 : C ∈ T₁
    · exact hST₂.ne' (hmax T₂ hT₂ hST₂.le
        (hFC ▸ Set.disjoint_singleton_left.mpr fun hC2 ↦ hCnot ⟨hC1, hC2⟩))
    · exact hST₁.ne' (hmax T₁ hT₁ hST₁.le (hFC ▸ Set.disjoint_singleton_left.mpr hC1))

/-- Irreducibility characterization via maximality among overmonoids disjoint from `F_l(S)`. -/
theorem isIrreducible_iff_maximal_disjoint_leftFrobenius
    (hS : IsUnipotentNumericalMonoid G S) (hcard : (leftFrobenius G (S : Set _)).ncard = 1) :
    IsIrreducible G S ↔
      ∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        Disjoint (leftFrobenius G (S : Set _)) (T : Set _) → T = S :=
  isIrreducible_iff_maximal_disjoint_aux hS (disjoint_leftFrobenius G _) hcard
    (isUnipotentNumericalMonoid_adjoinLeftFrobenius hS) (coe_adjoinLeftFrobenius hS)

/-- Irreducibility characterization via maximality among overmonoids disjoint from `F_r(S)`. -/
theorem isIrreducible_iff_maximal_disjoint_rightFrobenius
    (hS : IsUnipotentNumericalMonoid G S) (hcard : (rightFrobenius G (S : Set _)).ncard = 1) :
    IsIrreducible G S ↔
      ∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        Disjoint (rightFrobenius G (S : Set _)) (T : Set _) → T = S :=
  isIrreducible_iff_maximal_disjoint_aux hS (disjoint_rightFrobenius G _) hcard
    (isUnipotentNumericalMonoid_adjoinRightFrobenius hS) (coe_adjoinRightFrobenius hS)

/-- Irreducibility characterization via maximality among overmonoids disjoint from `F_t(S)`. -/
theorem isIrreducible_iff_maximal_disjoint_twoSidedFrobenius
    (hS : IsUnipotentNumericalMonoid G S)
    (hcard : (twoSidedFrobenius G (S : Set _)).ncard = 1) :
    IsIrreducible G S ↔
      ∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        Disjoint (twoSidedFrobenius G (S : Set _)) (T : Set _) → T = S :=
  isIrreducible_iff_maximal_disjoint_aux hS (disjoint_twoSidedFrobenius G _) hcard
    (isUnipotentNumericalMonoid_adjoinTwoSidedFrobenius hS) (coe_adjoinTwoSidedFrobenius hS)

/-! ### Three-Way Characterization of Irreducibility -/

/-- If `S ≤ T` with `F_l(S) ∩ T = ∅`, then `F_l(T) = F_l(S)`. -/
theorem leftFrobenius_eq_of_le_of_disjoint
    (hS : IsUnipotentNumericalMonoid G S) (hST : S ≤ T)
    (hDisj : Disjoint (leftFrobenius G (S : Set _)) (T : Set _)) :
    leftFrobenius G (T : Set _) = leftFrobenius G (S : Set _) := by
  classical
  have hsub : leftFrobenius G (S : Set _) ⊆ leftFrobenius G (T : Set _) := fun A hA ↦
    ⟨hA.1, Set.disjoint_left.mp hDisj hA, fun X hX ↦ hST (hA.2.2 X hX)⟩
  refine Set.Subset.antisymm (fun A hA ↦ ?_) hsub
  by_contra hnot
  have hexC : ∃ C ∈ starSet (natPoints G : Set _), A * C ∉ S := by
    by_contra hall; push Not at hall; exact hnot ⟨hA.1, fun hAS ↦ hA.2.1 (hST hAS), hall⟩
  let M : Set (upperUnitriangularGroup (Fin n) ℤ) :=
    {X | X ∈ gaps G S ∧ ∃ C ∈ starSet (natPoints G : Set _), X = A * C}
  have hMfin : M.Finite := (gaps_finite hS).subset fun _ hX ↦ hX.1
  have hMne : hMfin.toFinset.Nonempty := by
    rcases hexC with ⟨C, hC, hACnotS⟩
    exact ⟨A * C, hMfin.mem_toFinset.mpr
      ⟨mem_gaps.mpr ⟨mul_mem hA.1 (mem_starSet.mp hC).1, hACnotS⟩, C, hC, rfl⟩⟩
  rcases Finset.exists_max_image hMfin.toFinset weight hMne with ⟨_, hY_fin, hY_max⟩
  rcases hMfin.mem_toFinset.mp hY_fin with ⟨hYgap, C₀, hC₀, rfl⟩
  rcases mem_gaps.mp hYgap with ⟨hYN, hYnotS⟩
  have hFlS : A * C₀ ∈ leftFrobenius G (S : Set _) := by
    refine ⟨hYN, hYnotS, fun E hE ↦ ?_⟩
    rcases mem_starSet.mp hE with ⟨hEN, hE1⟩
    by_contra hnotS
    have hCE := mul_mem_starSet_right (fun _ h ↦ (mem_natPoints.mp h).2) hC₀ hEN
    have hle := hY_max _ (hMfin.mem_toFinset.mpr
      ⟨mem_gaps.mpr ⟨mul_mem hYN hEN, hnotS⟩, C₀ * E, hCE, by rw [mul_assoc]⟩)
    have hlt := weight_lt_weight_mul_right (mem_natPoints.mp hYN).2 (mem_natPoints.mp hEN).2 hE1
    omega
  exact not_exists_mul_of_mem_leftFrobenius (hsub hFlS) hA ⟨C₀, hC₀, rfl⟩

/-- If `S ≤ T` with `F_r(S) ∩ T = ∅`, then `F_r(T) = F_r(S)`. -/
theorem rightFrobenius_eq_of_le_of_disjoint
    (hS : IsUnipotentNumericalMonoid G S) (hST : S ≤ T)
    (hDisj : Disjoint (rightFrobenius G (S : Set _)) (T : Set _)) :
    rightFrobenius G (T : Set _) = rightFrobenius G (S : Set _) := by
  classical
  have hsub : rightFrobenius G (S : Set _) ⊆ rightFrobenius G (T : Set _) := fun A hA ↦
    ⟨hA.1, Set.disjoint_left.mp hDisj hA, fun X hX ↦ hST (hA.2.2 X hX)⟩
  refine Set.Subset.antisymm (fun A hA ↦ ?_) hsub
  by_contra hnot
  have hexC : ∃ C ∈ starSet (natPoints G : Set _), C * A ∉ S := by
    by_contra hall; push Not at hall; exact hnot ⟨hA.1, fun hAS ↦ hA.2.1 (hST hAS), hall⟩
  let M : Set (upperUnitriangularGroup (Fin n) ℤ) :=
    {X | X ∈ gaps G S ∧ ∃ C ∈ starSet (natPoints G : Set _), X = C * A}
  have hMfin : M.Finite := (gaps_finite hS).subset fun _ hX ↦ hX.1
  have hMne : hMfin.toFinset.Nonempty := by
    rcases hexC with ⟨C, hC, hCAnotS⟩
    exact ⟨C * A, hMfin.mem_toFinset.mpr
      ⟨mem_gaps.mpr ⟨mul_mem (mem_starSet.mp hC).1 hA.1, hCAnotS⟩, C, hC, rfl⟩⟩
  rcases Finset.exists_max_image hMfin.toFinset weight hMne with ⟨_, hY_fin, hY_max⟩
  rcases hMfin.mem_toFinset.mp hY_fin with ⟨hYgap, C₀, hC₀, rfl⟩
  rcases mem_gaps.mp hYgap with ⟨hYN, hYnotS⟩
  have hFrS : C₀ * A ∈ rightFrobenius G (S : Set _) := by
    refine ⟨hYN, hYnotS, fun E hE ↦ ?_⟩
    rcases mem_starSet.mp hE with ⟨hEN, hE1⟩
    by_contra hnotS
    have hEC := mul_mem_starSet_left (fun _ h ↦ (mem_natPoints.mp h).2) hEN hC₀
    have hle := hY_max _ (hMfin.mem_toFinset.mpr
      ⟨mem_gaps.mpr ⟨mul_mem hEN hYN, hnotS⟩, E * C₀, hEC, by rw [mul_assoc]⟩)
    have hlt := weight_lt_weight_mul_left (mem_natPoints.mp hEN).2 (mem_natPoints.mp hYN).2 hE1
    omega
  exact not_exists_mul_of_mem_rightFrobenius (hsub hFrS) hA ⟨C₀, hC₀, rfl⟩

/-- Equivalence of maximality conditions `(2)` and `(3)` for the left Frobenius set. -/
theorem maximal_eq_leftFrobenius_iff_maximal_disjoint (hS : IsUnipotentNumericalMonoid G S) :
    (∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        leftFrobenius G (T : Set _) = leftFrobenius G (S : Set _) → T = S) ↔
      (∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        Disjoint (leftFrobenius G (S : Set _)) (T : Set _) → T = S) :=
  ⟨fun h2 T hT hST hDisj ↦ h2 T hT hST (leftFrobenius_eq_of_le_of_disjoint hS hST hDisj),
   fun h3 T hT hST hEq ↦ h3 T hT hST (hEq ▸ disjoint_leftFrobenius G _)⟩

/-- Equivalence of maximality conditions `(2)` and `(3)` for the right Frobenius set. -/
theorem maximal_eq_rightFrobenius_iff_maximal_disjoint (hS : IsUnipotentNumericalMonoid G S) :
    (∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        rightFrobenius G (T : Set _) = rightFrobenius G (S : Set _) → T = S) ↔
      (∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        Disjoint (rightFrobenius G (S : Set _)) (T : Set _) → T = S) :=
  ⟨fun h2 T hT hST hDisj ↦ h2 T hT hST (rightFrobenius_eq_of_le_of_disjoint hS hST hDisj),
   fun h3 T hT hST hEq ↦ h3 T hT hST (hEq ▸ disjoint_rightFrobenius G _)⟩

/-- Equivalence of maximality conditions `(2)` and `(3)` for `F_t(S)` when `|F_t(S)| = 1`. -/
theorem maximal_eq_twoSidedFrobenius_iff_maximal_disjoint
    (hcard : (twoSidedFrobenius G (S : Set _)).ncard = 1) :
    (∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        twoSidedFrobenius G (T : Set _) = twoSidedFrobenius G (S : Set _) → T = S) ↔
      (∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        Disjoint (twoSidedFrobenius G (S : Set _)) (T : Set _) → T = S) := by
  classical
  refine ⟨fun h2 T hT hST hDisj ↦ ?_,
    fun h3 T hT hST hEq ↦ h3 T hT hST (hEq ▸ disjoint_twoSidedFrobenius G _)⟩
  rcases Set.ncard_eq_one.mp hcard with ⟨C, hFtS⟩
  have hCS : C ∈ twoSidedFrobenius G (S : Set _) := hFtS ▸ Set.mem_singleton C
  let P : ℕ → Prop := fun k ↦
    ∃ U : Submonoid (upperUnitriangularGroup (Fin n) ℤ),
      IsUnipotentNumericalMonoid G U ∧ T ≤ U ∧ C ∉ U ∧ (gaps G U).ncard = k
  have hexP : ∃ k, P k := ⟨(gaps G T).ncard, T, hT, le_rfl, Set.disjoint_left.mp hDisj hCS, rfl⟩
  rcases Nat.find_spec hexP with ⟨U, hU, hTU, hCnotU, hcardU⟩
  have hUmax : ∀ V, IsUnipotentNumericalMonoid G V → U ≤ V → C ∉ V → V = U := by
    intro V hV hUV hCnotV
    by_contra hne
    have hexV : ∃ A ∈ V, A ∉ U := by
      by_contra hall; push Not at hall; exact hne (le_antisymm hall hUV)
    rcases hexV with ⟨A, hAV, hAnotU⟩
    have hss : gaps G V ⊂ gaps G U := Set.ssubset_iff_subset_ne.mpr
      ⟨fun X hX ↦ mem_gaps.mpr ⟨(mem_gaps.mp hX).1, fun hXU ↦ (mem_gaps.mp hX).2 (hUV hXU)⟩,
        fun hEq ↦ (mem_gaps.mp (hEq ▸ mem_gaps.mpr ⟨hV.le_natPoints hAV, hAnotU⟩)).2 hAV⟩
    have hlt := Set.ncard_lt_ncard hss (gaps_finite hU)
    have hle := Nat.find_min' hexP ⟨V, hV, hTU.trans hUV, hCnotV, rfl⟩
    omega
  have hSU : S ≤ U := hST.trans hTU
  have hFtU : twoSidedFrobenius G (U : Set _) = twoSidedFrobenius G (S : Set _) := by
    rw [hFtS]; ext D; simp only [Set.mem_singleton_iff]
    refine ⟨fun hD ↦ ?_, ?_⟩
    · by_contra hDC
      let V := adjoinSubsetTwoSidedFrobenius hU (Set.singleton_subset_iff.mpr hD)
      have hCnotV : C ∉ V := by
        rw [mem_adjoinSubsetTwoSidedFrobenius, Set.mem_singleton_iff]
        rintro (hCU | rfl)
        · exact hCnotU hCU
        · exact hDC rfl
      have hVU := hUmax V (isUnipotentNumericalMonoid_adjoinSubsetTwoSidedFrobenius hU _)
        (le_adjoinSubsetTwoSidedFrobenius hU _) hCnotV
      exact hD.2.1 (hVU ▸ (mem_adjoinSubsetTwoSidedFrobenius hU _).mpr (Or.inr rfl))
    · rintro rfl
      exact ⟨hCS.1, hCnotU, fun X hX ↦ hSU (hCS.2.2.1 X hX), fun X hX ↦ hSU (hCS.2.2.2 X hX)⟩
  exact le_antisymm ((h2 U hU hSU hFtU) ▸ hTU) hST

/-- Irreducibility characterization via maximality among overmonoids with the same `F_l`. -/
theorem isIrreducible_iff_maximal_eq_leftFrobenius
    (hS : IsUnipotentNumericalMonoid G S) (hcard : (leftFrobenius G (S : Set _)).ncard = 1) :
    IsIrreducible G S ↔
      ∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        leftFrobenius G (T : Set _) = leftFrobenius G (S : Set _) → T = S :=
  (isIrreducible_iff_maximal_disjoint_leftFrobenius hS hcard).trans
    (maximal_eq_leftFrobenius_iff_maximal_disjoint hS).symm

/-- Irreducibility characterization via maximality among overmonoids with the same `F_r`. -/
theorem isIrreducible_iff_maximal_eq_rightFrobenius
    (hS : IsUnipotentNumericalMonoid G S) (hcard : (rightFrobenius G (S : Set _)).ncard = 1) :
    IsIrreducible G S ↔
      ∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        rightFrobenius G (T : Set _) = rightFrobenius G (S : Set _) → T = S :=
  (isIrreducible_iff_maximal_disjoint_rightFrobenius hS hcard).trans
    (maximal_eq_rightFrobenius_iff_maximal_disjoint hS).symm

/-- Irreducibility characterization via maximality among overmonoids with the same `F_t`. -/
theorem isIrreducible_iff_maximal_eq_twoSidedFrobenius
    (hS : IsUnipotentNumericalMonoid G S)
    (hcard : (twoSidedFrobenius G (S : Set _)).ncard = 1) :
    IsIrreducible G S ↔
      ∀ T, IsUnipotentNumericalMonoid G T → S ≤ T →
        twoSidedFrobenius G (T : Set _) = twoSidedFrobenius G (S : Set _) → T = S :=
  (isIrreducible_iff_maximal_disjoint_twoSidedFrobenius hS hcard).trans
    (maximal_eq_twoSidedFrobenius_iff_maximal_disjoint hcard).symm

/-! ### Sufficient Conditions for Irreducibility -/

private theorem maximal_disjoint_of_gap_hit {F : Set (upperUnitriangularGroup (Fin n) ℤ)}
    (h : ∀ A ∈ gaps G S,
      (F ∩ ({A} * (S : Set _))).Nonempty ∨ (F ∩ ((S : Set _) * {A})).Nonempty) :
    ∀ T, IsUnipotentNumericalMonoid G T → S ≤ T → Disjoint F (T : Set _) → T = S := by
  intro T hT hST hDisj
  by_contra hne
  have hex : ∃ A ∈ T, A ∉ S := by
    by_contra hall; push Not at hall; exact hne (le_antisymm hall hST)
  rcases hex with ⟨A, hAT, hAnotS⟩
  rcases h A (mem_gaps.mpr ⟨hT.le_natPoints hAT, hAnotS⟩) with
    ⟨_, hXF, hXmul⟩ | ⟨_, hXF, hXmul⟩
  · rcases Set.mem_mul.mp hXmul with ⟨A', hA', B, hBS, rfl⟩
    rw [Set.mem_singleton_iff] at hA'; subst hA'
    exact Set.disjoint_left.mp hDisj hXF (T.mul_mem hAT (hST hBS))
  · rcases Set.mem_mul.mp hXmul with ⟨B, hBS, A', hA', rfl⟩
    rw [Set.mem_singleton_iff] at hA'; subst hA'
    exact Set.disjoint_left.mp hDisj hXF (T.mul_mem (hST hBS) hAT)

/-- Sufficient irreducibility condition via `|F_l(S)| = 1` and gap hits in `A S` or `S A`. -/
theorem isIrreducible_of_leftFrobenius_card_one
    (hS : IsUnipotentNumericalMonoid G S) (hcard : (leftFrobenius G (S : Set _)).ncard = 1)
    (h : ∀ A ∈ gaps G S,
      (leftFrobenius G (S : Set _) ∩ ({A} * (S : Set _))).Nonempty ∨
        (leftFrobenius G (S : Set _) ∩ ((S : Set _) * {A})).Nonempty) :
    IsIrreducible G S :=
  (isIrreducible_iff_maximal_disjoint_leftFrobenius hS hcard).mpr (maximal_disjoint_of_gap_hit h)

/-- Sufficient irreducibility condition via `|F_r(S)| = 1` and gap hits in `A S` or `S A`. -/
theorem isIrreducible_of_rightFrobenius_card_one
    (hS : IsUnipotentNumericalMonoid G S) (hcard : (rightFrobenius G (S : Set _)).ncard = 1)
    (h : ∀ A ∈ gaps G S,
      (rightFrobenius G (S : Set _) ∩ ({A} * (S : Set _))).Nonempty ∨
        (rightFrobenius G (S : Set _) ∩ ((S : Set _) * {A})).Nonempty) :
    IsIrreducible G S :=
  (isIrreducible_iff_maximal_disjoint_rightFrobenius hS hcard).mpr (maximal_disjoint_of_gap_hit h)

/-- Sufficient irreducibility condition via `|F_t(S)| = 1` and gap hits in `A S` or `S A`. -/
theorem isIrreducible_of_twoSidedFrobenius_card_one
    (hS : IsUnipotentNumericalMonoid G S) (hcard : (twoSidedFrobenius G (S : Set _)).ncard = 1)
    (h : ∀ A ∈ gaps G S,
      (twoSidedFrobenius G (S : Set _) ∩ ({A} * (S : Set _))).Nonempty ∨
        (twoSidedFrobenius G (S : Set _) ∩ ((S : Set _) * {A})).Nonempty) :
    IsIrreducible G S :=
  (isIrreducible_iff_maximal_disjoint_twoSidedFrobenius hS hcard).mpr
    (maximal_disjoint_of_gap_hit h)

/-- Introduction sufficient criterion for irreducibility of a unipotent numerical monoid. -/
theorem theorem_intro_T5 (hS : IsUnipotentNumericalMonoid G S)
    (h : ((leftFrobenius G (S : Set _)).ncard = 1 ∧
        ∀ A ∈ gaps G S, (leftFrobenius G (S : Set _) ∩ ({A} * (S : Set _))).Nonempty) ∨
      ((rightFrobenius G (S : Set _)).ncard = 1 ∧
        ∀ A ∈ gaps G S, (rightFrobenius G (S : Set _) ∩ ((S : Set _) * {A})).Nonempty) ∨
      ((twoSidedFrobenius G (S : Set _)).ncard = 1 ∧
        ∀ A ∈ gaps G S,
          (twoSidedFrobenius G (S : Set _) ∩ ((S : Set _) * {A}) ∩
            ({A} * (S : Set _))).Nonempty)) :
    IsIrreducible G S := by
  rcases h with ⟨hcard, hgap⟩ | ⟨hcard, hgap⟩ | ⟨hcard, hgap⟩
  · exact isIrreducible_of_leftFrobenius_card_one hS hcard fun A hA ↦ Or.inl (hgap A hA)
  · exact isIrreducible_of_rightFrobenius_card_one hS hcard fun A hA ↦ Or.inr (hgap A hA)
  · exact isIrreducible_of_twoSidedFrobenius_card_one hS hcard fun A hA ↦
      Or.inr ((hgap A hA).mono Set.inter_subset_left)

end Papers.arxiv_2407_06319
