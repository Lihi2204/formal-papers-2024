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

public import Papers.arxiv_2407_06319.Apery
public import Papers.arxiv_2407_06319.Frobenius

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudo-Frobenius Sets and Apéry Characterizations

This module defines the left, right, and two-sided pseudo-Frobenius sets `PF_l`, `PF_r`, `PF_t`
of a subset `I ⊆ U(n, ℤ)` relative to a submonoid `S ≤ G(ℕ)`, establishes their maximal-element
characterizations under the `S`-orders, proves the inclusions `F ⊆ PF` from Frobenius sets,
and relates pseudo-Frobenius sets to maximal elements of Apéry sets. All results are proved under
standard Lean axioms.

## Main declarations

* `leftPseudoFrobenius`, `rightPseudoFrobenius`, `twoSidedPseudoFrobenius`: left, right, and
  two-sided pseudo-Frobenius sets, with intersection identity, finiteness, and commutative
  coincidence.
* `maxLeft`, `maxRight`, `maxTwoSided`, `inter_maxLeft_maxRight_subset_maxTwoSided`,
  `leftPseudoFrobenius_eq_maxLeft`, `rightPseudoFrobenius_eq_maxRight`,
  `twoSidedPseudoFrobenius_eq_inter_maxLeft_maxRight`: order-theoretic maximal characterizations.
* `leftFrobenius_subset_leftPseudoFrobenius`, `rightFrobenius_subset_rightPseudoFrobenius`,
  `twoSidedFrobenius_subset_twoSidedPseudoFrobenius`: inclusions from Frobenius sets.
* `inv_mul_maxLeft_apery_inter_eq`, `maxRight_apery_mul_inv_inter_eq`,
  `twoSidedPseudoFrobenius_eq_apery_inter`, `twoSidedPseudoFrobenius_eq_apery_top`,
  `leftPseudoFrobenius_eq_inv_mul_maxLeft_apery_parabolic`,
  `rightPseudoFrobenius_eq_maxRight_apery_mul_inv_parabolic`,
  `twoSidedPseudoFrobenius_eq_apery_parabolic`,
  `leftPseudoFrobenius_eq_inv_mul_maxLeft_apery_inter`,
  `rightPseudoFrobenius_eq_maxRight_apery_mul_inv_inter`,
  `leftPseudoFrobenius_eq_inv_mul_maxLeft_apery_top`,
  `rightPseudoFrobenius_eq_maxRight_apery_mul_inv_top`: Apéry-set characterizations.

## Source correspondence

Formalizes Section `S:Pseudo` up to the Apéry-set theorems (`P:leftrightPFS`,
`L:leftrightintheintersection`, `P:PFisinF`, `T:PF_Apery`, and the sharp one-sided Apéry
identities) of Mahir Bilen Can and Naufil Sakran, *Irreducible Unipotent Numerical Monoids*,
`arXiv:2407.06319`. Counterexamples to the non-commutative one-sided equality are formalized in
`Errata.lean`.

## Formalization Notes

1. In Section `S:Pseudo`, the opening display formulas write `A ∉ I*` rather than `A ∉ I`; the
   proofs, examples, and introduction consistently use `A ∉ I` (so `1 ∉ PF(S)`), which we adopt.
2. In Theorem `T:PF_Apery`, for general closed subgroups `G ≤ U(n, ℂ)` (even when `S ≠ G(ℕ)`,
   disproved in `SubgroupErrata.lean` via `disproof_theorem_PF_apery_proper_subgroup`) or when
   `S = G(ℕ)` (`Errata.lean`), an element of `A⁻¹ · maxLeft Ap_l(S, A)` need not lie in `G(ℕ)`,
   so the general statement intersects with `G(ℕ)`; for proper unipotent numerical monoids in
   `U(n, ℤ)` and `P(n, ℤ)`, the verbatim equality holds without intersecting with `G(ℕ)`.
3. The unnumbered theorem immediately following `T:PF_Apery` claims
   `PF_l(S) = A⁻¹ · maxLeft Ap_l(S, A)` and `PF_r(S) = maxRight Ap_r(S, A) · A⁻¹` for arbitrary
   `A ∈ S*`. In non-commutative `U(3, ℕ)`, an element `Z ∈ PF_l(S)` satisfies `Z * A ∈ S` but need
   not satisfy `A * Z ∈ S`, so `A * Z` can fail to lie in `Ap_l(S, A)`. We prove the sharp
   identities characterizing `{Z ∈ PF_l(S) | A * Z ∈ S}` and `{Z ∈ PF_r(S) | Z * A ∈ S}` and
   the verbatim equalities in the commutative parabolic case `P(n, ℤ)`.
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

/-! ### Pseudo-Frobenius Sets and Basic Properties -/

/-- The left pseudo-Frobenius set `PF_l(I) = {A ∈ G(ℕ) | A ∉ I ∧ A · S* ⊆ I}`. -/
def leftPseudoFrobenius {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A ∈ natPoints G | A ∉ I ∧ ∀ C ∈ starSet (S : Set _), A * C ∈ I}

/-- The right pseudo-Frobenius set `PF_r(I) = {A ∈ G(ℕ) | A ∉ I ∧ S* · A ⊆ I}`. -/
def rightPseudoFrobenius {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A ∈ natPoints G | A ∉ I ∧ ∀ C ∈ starSet (S : Set _), C * A ∈ I}

/-- The two-sided pseudo-Frobenius set
`PF_t(I) = {A ∈ G(ℕ) | A ∉ I ∧ A · S* ⊆ I ∧ S* · A ⊆ I}`. -/
def twoSidedPseudoFrobenius {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A ∈ natPoints G | A ∉ I ∧
    (∀ C ∈ starSet (S : Set _), A * C ∈ I) ∧
    (∀ C ∈ starSet (S : Set _), C * A ∈ I)}

section BasicAPI

variable {n : ℕ}
variable {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
variable {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
variable {I : Set (upperUnitriangularGroup (Fin n) ℤ)}
variable {A B : upperUnitriangularGroup (Fin n) ℤ}

theorem leftPseudoFrobenius_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    leftPseudoFrobenius G S I =
      {A ∈ natPoints G | A ∉ I ∧ ∀ C ∈ starSet (S : Set _), A * C ∈ I} := by rfl

theorem rightPseudoFrobenius_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    rightPseudoFrobenius G S I =
      {A ∈ natPoints G | A ∉ I ∧ ∀ C ∈ starSet (S : Set _), C * A ∈ I} := by rfl

theorem twoSidedPseudoFrobenius_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedPseudoFrobenius G S I =
      {A ∈ natPoints G | A ∉ I ∧
        (∀ C ∈ starSet (S : Set _), A * C ∈ I) ∧
        (∀ C ∈ starSet (S : Set _), C * A ∈ I)} := by rfl

@[simp]
theorem mem_leftPseudoFrobenius :
    A ∈ leftPseudoFrobenius G S I ↔
      A ∈ natPoints G ∧ A ∉ I ∧ ∀ C ∈ starSet (S : Set _), A * C ∈ I := Iff.rfl

@[simp]
theorem mem_rightPseudoFrobenius :
    A ∈ rightPseudoFrobenius G S I ↔
      A ∈ natPoints G ∧ A ∉ I ∧ ∀ C ∈ starSet (S : Set _), C * A ∈ I := Iff.rfl

@[simp]
theorem mem_twoSidedPseudoFrobenius :
    A ∈ twoSidedPseudoFrobenius G S I ↔
      A ∈ natPoints G ∧ A ∉ I ∧
        (∀ C ∈ starSet (S : Set _), A * C ∈ I) ∧
        (∀ C ∈ starSet (S : Set _), C * A ∈ I) := Iff.rfl

/-- The two-sided pseudo-Frobenius set is the intersection of the left and right sets. -/
theorem twoSidedPseudoFrobenius_eq_inter (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedPseudoFrobenius G S I =
      leftPseudoFrobenius G S I ∩ rightPseudoFrobenius G S I := by
  ext A
  simp only [mem_twoSidedPseudoFrobenius, Set.mem_inter_iff, mem_leftPseudoFrobenius,
    mem_rightPseudoFrobenius]
  tauto

theorem twoSidedPseudoFrobenius_subset_leftPseudoFrobenius
    (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedPseudoFrobenius G S I ⊆ leftPseudoFrobenius G S I := by
  rw [twoSidedPseudoFrobenius_eq_inter]; exact Set.inter_subset_left

theorem twoSidedPseudoFrobenius_subset_rightPseudoFrobenius
    (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedPseudoFrobenius G S I ⊆ rightPseudoFrobenius G S I := by
  rw [twoSidedPseudoFrobenius_eq_inter]; exact Set.inter_subset_right

theorem leftPseudoFrobenius_subset_gaps (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    leftPseudoFrobenius G S (S : Set _) ⊆ gaps G S := fun _ hA ↦ mem_gaps.mpr ⟨hA.1, hA.2.1⟩

theorem rightPseudoFrobenius_subset_gaps (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    rightPseudoFrobenius G S (S : Set _) ⊆ gaps G S := fun _ hA ↦ mem_gaps.mpr ⟨hA.1, hA.2.1⟩

theorem twoSidedPseudoFrobenius_subset_gaps (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedPseudoFrobenius G S (S : Set _) ⊆ gaps G S := fun _ hA ↦ mem_gaps.mpr ⟨hA.1, hA.2.1⟩

private theorem pf_gaps_finite (hS : IsUnipotentNumericalMonoid G S) : (gaps G S).Finite :=
  hS.finite_gaps.subset fun _ h ↦ mem_gaps.mp h

theorem leftPseudoFrobenius_finite (hS : IsUnipotentNumericalMonoid G S) :
    (leftPseudoFrobenius G S (S : Set _)).Finite :=
  (pf_gaps_finite hS).subset (leftPseudoFrobenius_subset_gaps G S)

theorem rightPseudoFrobenius_finite (hS : IsUnipotentNumericalMonoid G S) :
    (rightPseudoFrobenius G S (S : Set _)).Finite :=
  (pf_gaps_finite hS).subset (rightPseudoFrobenius_subset_gaps G S)

theorem twoSidedPseudoFrobenius_finite (hS : IsUnipotentNumericalMonoid G S) :
    (twoSidedPseudoFrobenius G S (S : Set _)).Finite :=
  (pf_gaps_finite hS).subset (twoSidedPseudoFrobenius_subset_gaps G S)

/-- If a unipotent numerical monoid `S` is commutative, then `PF_l(I) = PF_r(I)`. -/
theorem leftPseudoFrobenius_eq_rightPseudoFrobenius_of_comm
    (hS : IsUnipotentNumericalMonoid G S) (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    leftPseudoFrobenius G S I = rightPseudoFrobenius G S I := by
  have hGcomm := comm_natPoints_of_comm hS hcomm
  ext A
  simp only [mem_leftPseudoFrobenius, mem_rightPseudoFrobenius]
  refine and_congr_right fun hA ↦ and_congr_right fun _ ↦ forall₂_congr fun C hC ↦ ?_
  rw [hGcomm A hA C (hS.le_natPoints (mem_starSet.mp hC).1)]

/-- If a unipotent numerical monoid `S` is commutative, then `PF_t(I) = PF_l(I)`. -/
theorem twoSidedPseudoFrobenius_eq_leftPseudoFrobenius_of_comm
    (hS : IsUnipotentNumericalMonoid G S) (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedPseudoFrobenius G S I = leftPseudoFrobenius G S I := by
  rw [twoSidedPseudoFrobenius_eq_inter,
    ← leftPseudoFrobenius_eq_rightPseudoFrobenius_of_comm hS hcomm I, Set.inter_self]

/-- If a unipotent numerical monoid `S` is commutative, then `PF_t(I) = PF_r(I)`. -/
theorem twoSidedPseudoFrobenius_eq_rightPseudoFrobenius_of_comm
    (hS : IsUnipotentNumericalMonoid G S) (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedPseudoFrobenius G S I = rightPseudoFrobenius G S I := by
  rw [twoSidedPseudoFrobenius_eq_leftPseudoFrobenius_of_comm hS hcomm I,
    leftPseudoFrobenius_eq_rightPseudoFrobenius_of_comm hS hcomm I]

/-! ### Order-Theoretic Maximal Characterizations -/

/-- The set of `leftOrder S`-maximal elements of a subset `T ⊆ U(n, ℤ)`. -/
def maxLeft (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (T : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A ∈ T | ∀ B ∈ T, leftOrder S A B → B = A}

/-- The set of `rightOrder S`-maximal elements of a subset `T ⊆ U(n, ℤ)`. -/
def maxRight (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (T : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A ∈ T | ∀ B ∈ T, rightOrder S A B → B = A}

/-- The set of `twoSidedOrder S`-maximal elements of a subset `T ⊆ U(n, ℤ)`. -/
def maxTwoSided (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (T : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A ∈ T | ∀ B ∈ T, twoSidedOrder S A B → B = A}

@[simp]
theorem mem_maxLeft {T : Set (upperUnitriangularGroup (Fin n) ℤ)} :
    A ∈ maxLeft S T ↔ A ∈ T ∧ ∀ B ∈ T, leftOrder S A B → B = A := Iff.rfl

@[simp]
theorem mem_maxRight {T : Set (upperUnitriangularGroup (Fin n) ℤ)} :
    A ∈ maxRight S T ↔ A ∈ T ∧ ∀ B ∈ T, rightOrder S A B → B = A := Iff.rfl

@[simp]
theorem mem_maxTwoSided {T : Set (upperUnitriangularGroup (Fin n) ℤ)} :
    A ∈ maxTwoSided S T ↔ A ∈ T ∧ ∀ B ∈ T, twoSidedOrder S A B → B = A := Iff.rfl

/-- Elements maximal for both `leftOrder S` and `rightOrder S` are maximal for
`twoSidedOrder S`. -/
theorem inter_maxLeft_maxRight_subset_maxTwoSided
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (T : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    maxLeft S T ∩ maxRight S T ⊆ maxTwoSided S T := by
  rintro A ⟨hL, _⟩
  exact ⟨hL.1, fun B hB hord ↦ hL.2 B hB (leftOrder_iff.mpr (twoSidedOrder_iff.mp hord).1)⟩

/-- Left pseudo-Frobenius elements are the `leftOrder S`-maximal elements of `G(ℕ) \ I`. -/
theorem leftPseudoFrobenius_eq_maxLeft (hS : S ≤ natPoints G)
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    leftPseudoFrobenius G S I = maxLeft S ((natPoints G : Set _) \ I) := by
  ext A
  simp only [mem_leftPseudoFrobenius, mem_maxLeft, Set.mem_sdiff, SetLike.mem_coe]
  refine ⟨fun ⟨hAN, hAnotI, hmul⟩ ↦ ⟨⟨hAN, hAnotI⟩, fun B ⟨_, hBnotI⟩ hord ↦ ?_⟩,
    fun ⟨⟨hAN, hAnotI⟩, hmax⟩ ↦ ⟨hAN, hAnotI, fun C hC ↦ ?_⟩⟩
  · by_contra hne
    have hinv : A⁻¹ * B ∈ starSet (S : Set _) :=
      mem_starSet.mpr ⟨(leftOrder_iff.mp hord), fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm⟩
    have hB : A * (A⁻¹ * B) ∈ I := hmul (A⁻¹ * B) hinv
    rw [mul_inv_cancel_left] at hB
    exact hBnotI hB
  · rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
    by_contra hnotI
    have hEq := hmax (A * C) ⟨mul_mem hAN (hS hCS), hnotI⟩
      (leftOrder_iff.mpr (by rw [inv_mul_cancel_left]; exact hCS))
    exact hC1 (mul_left_cancel (a := A) (by simpa only [mul_one] using hEq))

/-- Right pseudo-Frobenius elements are the `rightOrder S`-maximal elements of `G(ℕ) \ I`. -/
theorem rightPseudoFrobenius_eq_maxRight (hS : S ≤ natPoints G)
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    rightPseudoFrobenius G S I = maxRight S ((natPoints G : Set _) \ I) := by
  ext A
  simp only [mem_rightPseudoFrobenius, mem_maxRight, Set.mem_sdiff, SetLike.mem_coe]
  refine ⟨fun ⟨hAN, hAnotI, hmul⟩ ↦ ⟨⟨hAN, hAnotI⟩, fun B ⟨_, hBnotI⟩ hord ↦ ?_⟩,
    fun ⟨⟨hAN, hAnotI⟩, hmax⟩ ↦ ⟨hAN, hAnotI, fun C hC ↦ ?_⟩⟩
  · by_contra hne
    have hinv : B * A⁻¹ ∈ starSet (S : Set _) :=
      mem_starSet.mpr ⟨(rightOrder_iff.mp hord), fun h1 ↦ hne (mul_inv_eq_one.mp h1)⟩
    have hB : (B * A⁻¹) * A ∈ I := hmul (B * A⁻¹) hinv
    rw [inv_mul_cancel_right] at hB
    exact hBnotI hB
  · rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
    by_contra hnotI
    have hEq := hmax (C * A) ⟨mul_mem (hS hCS) hAN, hnotI⟩
      (rightOrder_iff.mpr (by rw [mul_inv_cancel_right]; exact hCS))
    exact hC1 (mul_right_cancel (b := A) (by simpa only [one_mul] using hEq))

/-- Two-sided pseudo-Frobenius elements are the intersection of the left- and right-maximal
elements of `G(ℕ) \ I`. -/
theorem twoSidedPseudoFrobenius_eq_inter_maxLeft_maxRight (hS : S ≤ natPoints G)
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedPseudoFrobenius G S I =
      maxLeft S ((natPoints G : Set _) \ I) ∩ maxRight S ((natPoints G : Set _) \ I) := by
  rw [twoSidedPseudoFrobenius_eq_inter, leftPseudoFrobenius_eq_maxLeft hS,
    rightPseudoFrobenius_eq_maxRight hS]

/-! ### Frobenius Sets Inside Pseudo-Frobenius Sets -/

/-- Every left Frobenius element is a left pseudo-Frobenius element. -/
theorem leftFrobenius_subset_leftPseudoFrobenius (hS : S ≤ natPoints G)
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    leftFrobenius G I ⊆ leftPseudoFrobenius G S I := fun _ hA ↦ by
  have hA' := mem_leftFrobenius.mp hA
  exact ⟨hA'.1, hA'.2.1, fun C hC ↦
    hA'.2.2 C (mem_starSet.mpr ⟨hS (mem_starSet.mp hC).1, (mem_starSet.mp hC).2⟩)⟩

/-- Every right Frobenius element is a right pseudo-Frobenius element. -/
theorem rightFrobenius_subset_rightPseudoFrobenius (hS : S ≤ natPoints G)
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    rightFrobenius G I ⊆ rightPseudoFrobenius G S I := fun _ hA ↦ by
  have hA' := mem_rightFrobenius.mp hA
  exact ⟨hA'.1, hA'.2.1, fun C hC ↦
    hA'.2.2 C (mem_starSet.mpr ⟨hS (mem_starSet.mp hC).1, (mem_starSet.mp hC).2⟩)⟩

/-- Every two-sided Frobenius element is a two-sided pseudo-Frobenius element. -/
theorem twoSidedFrobenius_subset_twoSidedPseudoFrobenius (hS : S ≤ natPoints G)
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedFrobenius G I ⊆ twoSidedPseudoFrobenius G S I := by
  rw [twoSidedFrobenius_eq_inter, twoSidedPseudoFrobenius_eq_inter]
  exact Set.inter_subset_inter (leftFrobenius_subset_leftPseudoFrobenius hS I)
    (rightFrobenius_subset_rightPseudoFrobenius hS I)

end BasicAPI

/-! ### Pseudo-Frobenius Sets via Apéry Sets -/

section AperyCharacterization

variable {n : ℕ}
variable {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
variable {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
variable {A : upperUnitriangularGroup (Fin n) ℤ}

/-- Sharp characterization of `(A⁻¹ · maxLeft Ap_l(S, A)) ∩ G(ℕ)` as the elements
`Z ∈ PF_l(S)` satisfying `A * Z ∈ S`. -/
theorem inv_mul_maxLeft_apery_inter_eq
    (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    ((fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A)) ∩ (natPoints G : Set _) =
      {Z ∈ leftPseudoFrobenius G S (S : Set _) | A * Z ∈ S} := by
  ext Z
  simp only [Set.mem_inter_iff, Set.mem_image, mem_maxLeft, mem_leftApery, SetLike.mem_coe,
    Set.mem_ofPred_eq, mem_leftPseudoFrobenius]
  constructor
  · rintro ⟨⟨B, ⟨⟨hBS, hAinvB⟩, hmax⟩, rfl⟩, hZN⟩
    have hAZ : A * (A⁻¹ * B) = B := mul_inv_cancel_left A B
    refine ⟨⟨hZN, hAinvB, fun C hC ↦ ?_⟩, hAZ.symm ▸ hBS⟩
    rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
    by_contra hnotS
    have hBC_ap : B * C ∈ S ∧ A⁻¹ * (B * C) ∉ S :=
      ⟨S.mul_mem hBS hCS, by rwa [← mul_assoc]⟩
    have hord : leftOrder S B (B * C) :=
      leftOrder_iff.mpr (by rw [inv_mul_cancel_left]; exact hCS)
    exact hC1 (mul_left_cancel (a := B) (by simpa only [mul_one] using hmax (B * C) hBC_ap hord))
  · rintro ⟨⟨hZN, hZnotS, hZmul⟩, hAZS⟩
    refine ⟨⟨A * Z, ⟨⟨hAZS, by simpa only [inv_mul_cancel_left] using hZnotS⟩, ?_⟩,
      inv_mul_cancel_left A Z⟩, hZN⟩
    intro Y ⟨_, hAinvY⟩ hord
    by_contra hne
    have hC : (A * Z)⁻¹ * Y ∈ starSet (S : Set _) :=
      mem_starSet.mpr ⟨leftOrder_iff.mp hord, fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm⟩
    have hEq : A⁻¹ * Y = Z * ((A * Z)⁻¹ * Y) := by group
    exact hAinvY (hEq ▸ hZmul _ hC)

/-- Sharp characterization of `(maxRight Ap_r(S, A) · A⁻¹) ∩ G(ℕ)` as the elements
`Z ∈ PF_r(S)` satisfying `Z * A ∈ S`. -/
theorem maxRight_apery_mul_inv_inter_eq
    (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    ((fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A)) ∩ (natPoints G : Set _) =
      {Z ∈ rightPseudoFrobenius G S (S : Set _) | Z * A ∈ S} := by
  ext Z
  simp only [Set.mem_inter_iff, Set.mem_image, mem_maxRight, mem_rightApery, SetLike.mem_coe,
    Set.mem_ofPred_eq, mem_rightPseudoFrobenius]
  constructor
  · rintro ⟨⟨B, ⟨⟨hBS, hBAinv⟩, hmax⟩, rfl⟩, hZN⟩
    have hZA : (B * A⁻¹) * A = B := inv_mul_cancel_right B A
    refine ⟨⟨hZN, hBAinv, fun C hC ↦ ?_⟩, hZA.symm ▸ hBS⟩
    rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
    by_contra hnotS
    have hCB_ap : C * B ∈ S ∧ (C * B) * A⁻¹ ∉ S :=
      ⟨S.mul_mem hCS hBS, by rwa [mul_assoc]⟩
    have hord : rightOrder S B (C * B) :=
      rightOrder_iff.mpr (by rw [mul_inv_cancel_right]; exact hCS)
    exact hC1 (mul_right_cancel (b := B) (by simpa only [one_mul] using hmax (C * B) hCB_ap hord))
  · rintro ⟨⟨hZN, hZnotS, hZmul⟩, hZAS⟩
    refine ⟨⟨Z * A, ⟨⟨hZAS, by simpa only [mul_inv_cancel_right] using hZnotS⟩, ?_⟩,
      mul_inv_cancel_right Z A⟩, hZN⟩
    intro Y ⟨_, hYAinv⟩ hord
    by_contra hne
    have hC : Y * (Z * A)⁻¹ ∈ starSet (S : Set _) :=
      mem_starSet.mpr ⟨rightOrder_iff.mp hord, fun h1 ↦ hne (mul_inv_eq_one.mp h1)⟩
    have hEq : Y * A⁻¹ = (Y * (Z * A)⁻¹) * Z := by group
    exact hYAinv (hEq ▸ hZmul _ hC)

/-- General two-sided Apéry characterization of `PF_t(S)` for any `G ≤ U(n, ℤ)` and `A ∈ S*`. -/
theorem twoSidedPseudoFrobenius_eq_apery_inter
    (hA : A ∈ starSet (S : Set _)) :
    twoSidedPseudoFrobenius G S (S : Set _) =
      ((fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A)) ∩
        ((fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A)) ∩ (natPoints G : Set _) := by
  have hEq : ((fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A)) ∩
      ((fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A)) ∩ (natPoints G : Set _) =
      (((fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A)) ∩ (natPoints G : Set _)) ∩
        (((fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A)) ∩ (natPoints G : Set _)) := by
    ext Z; simp only [Set.mem_inter_iff]; tauto
  rw [hEq, inv_mul_maxLeft_apery_inter_eq, maxRight_apery_mul_inv_inter_eq]
  ext Z
  simp only [mem_twoSidedPseudoFrobenius, Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_leftPseudoFrobenius, mem_rightPseudoFrobenius, SetLike.mem_coe]
  exact ⟨fun ⟨hZN, hZnotS, hL, hR⟩ ↦ ⟨⟨⟨hZN, hZnotS, hL⟩, hR A hA⟩, ⟨⟨hZN, hZnotS, hR⟩, hL A hA⟩⟩,
    fun ⟨⟨⟨hZN, hZnotS, hL⟩, _⟩, ⟨⟨_, _, hR⟩, _⟩⟩ ↦ ⟨hZN, hZnotS, hL, hR⟩⟩

/-- Left Apéry characterization of `PF_l(S)` (intersected with `G(ℕ)`) when `S` is commutative. -/
theorem leftPseudoFrobenius_eq_inv_mul_maxLeft_apery_inter_of_comm
    (hS : IsUnipotentNumericalMonoid G S) (hcomm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (hA : A ∈ starSet (S : Set _)) :
    leftPseudoFrobenius G S (S : Set _) =
      ((fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A)) ∩ (natPoints G : Set _) := by
  have hGcomm := comm_natPoints_of_comm hS hcomm
  rw [inv_mul_maxLeft_apery_inter_eq]
  ext Z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hZ ↦ ⟨hZ, ?_⟩, fun hZ ↦ hZ.1⟩
  rw [hGcomm A (hS.le_natPoints (mem_starSet.mp hA).1) Z hZ.1]
  exact hZ.2.2 A hA

/-- Right Apéry characterization of `PF_r(S)` (intersected with `G(ℕ)`) when `S` is
commutative. -/
theorem rightPseudoFrobenius_eq_maxRight_apery_mul_inv_inter_of_comm
    (hS : IsUnipotentNumericalMonoid G S) (hcomm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (hA : A ∈ starSet (S : Set _)) :
    rightPseudoFrobenius G S (S : Set _) =
      ((fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A)) ∩ (natPoints G : Set _) := by
  have hGcomm := comm_natPoints_of_comm hS hcomm
  rw [maxRight_apery_mul_inv_inter_eq]
  ext Z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hZ ↦ ⟨hZ, ?_⟩, fun hZ ↦ hZ.1⟩
  rw [hGcomm Z hZ.1 A (hS.le_natPoints (mem_starSet.mp hA).1)]
  exact hZ.2.2 A hA

private theorem upperUnitriangular_two_le_parabolic
    (X : upperUnitriangularGroup (Fin 2) ℤ) : X ∈ parabolicSubgroup 2 :=
  mem_parabolicSubgroup.mpr fun i j hi hij ↦ by
    exfalso; have := i.2; have := j.2; have : i.1 < j.1 := hij; omega

private theorem elemMatrix_pow_entry {i j : Fin n} (hij : i < j) (k : ℕ) (r s : Fin n) :
    entry (elemMatrix i j hij ^ k) r s =
      if r = s then 1 else if r = i ∧ s = j then (k : ℤ) else 0 := by
  induction k generalizing r s with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [pow_succ', entry_mul]
    have hterm : ∀ t : Fin n, entry (elemMatrix i j hij) r t * entry (elemMatrix i j hij ^ k) t s =
        (if t = r then entry (elemMatrix i j hij ^ k) r s else 0) +
          (if r = i ∧ t = j then entry (elemMatrix i j hij ^ k) j s else 0) := by
      intro t
      rw [entry_elemMatrix]
      by_cases hrt : r = t
      · subst hrt
        have hnot : ¬ (r = i ∧ r = j) := fun h ↦ hij.ne (h.1.symm.trans h.2)
        simp [hnot]
      · by_cases hp : r = i ∧ t = j
        · rcases hp with ⟨rfl, rfl⟩; simp [hrt, Ne.symm hrt]
        · simp [hrt, Ne.symm hrt, hp]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ r]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hri : r = i
    · subst hri
      simp only [true_and, Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ, ↓reduceIte]
      rw [ih r s, ih j s]
      by_cases hrs : r = s
      · subst hrs; simp [hij.ne, hij.ne']
      · by_cases hjs : j = s
        · subst hjs; simp [hij.ne]
        · simp [hrs, hjs, Ne.symm hjs]
    · simp [hri, ih r s]

private theorem mul_elemMatrix_pow_entry_of_ne (Z : upperUnitriangularGroup (Fin n) ℤ)
    {p q : Fin n} (hpq : p < q) (k : ℕ) {i j : Fin n} (hqj : q ≠ j) :
    entry (Z * elemMatrix p q hpq ^ k) i j = entry Z i j := by
  rw [entry_mul, Finset.sum_eq_single j]
  · simp
  · intro t _ htj
    rw [elemMatrix_pow_entry]
    have htq : ¬ (t = p ∧ j = q) := fun h ↦ hqj h.2.symm
    simp [htj, htq]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem elemMatrix_pow_mul_entry_of_ne (Z : upperUnitriangularGroup (Fin n) ℤ)
    {p q : Fin n} (hpq : p < q) (k : ℕ) {i j : Fin n} (hpi : p ≠ i) :
    entry (elemMatrix p q hpq ^ k * Z) i j = entry Z i j := by
  rw [entry_mul, Finset.sum_eq_single i]
  · simp
  · intro t _ hti
    rw [elemMatrix_pow_entry]
    have hip : ¬ (i = p ∧ t = q) := fun h ↦ hpi h.1.symm
    simp [Ne.symm hti, hip]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem elemMatrix_pow_mem_starSet_of_generatingNumber
    (hS : IsUnipotentNumericalMonoid G S) {p q : Fin n} (hpq : p < q)
    (heG : elemMatrix p q hpq ∈ G) :
    elemMatrix p q hpq ^ generatingNumber G S ∈ starSet (S : Set _) := by
  let r := generatingNumber G S
  have hrpos : 0 < r := generatingNumber_pos hS
  have hepowU : elemMatrix p q hpq ^ r ∈ unipotentNatMonoid n :=
    pow_mem (elemMatrix_mem_unipotentNatMonoid p q hpq) r
  have hepowF : elemMatrix p q hpq ^ r ∈ fundamentalMonoid n r := by
    refine mem_fundamentalMonoid.mpr ⟨hepowU, Or.inr ⟨p, q, ?_⟩⟩
    rw [elemMatrix_pow_entry]
    simp [hpq.ne]
  have hepowS : elemMatrix p q hpq ^ r ∈ S :=
    fundamentalMonoid_inf_le_of_generatingNumber hS ⟨hepowF, pow_mem heG r⟩
  refine mem_starSet.mpr ⟨hepowS, fun h1 ↦ ?_⟩
  have hent := congrArg (fun M ↦ entry M p q) h1
  rw [elemMatrix_pow_entry, entry_one] at hent
  simp only [hpq.ne, ↓reduceIte, and_self] at hent
  omega

private theorem inv_mul_maxLeft_mem_natPoints_of_two
    (hS : IsUnipotentNumericalMonoid G S) (hproper : S ≠ natPoints G) (hn : n = 2)
    {B : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ starSet (S : Set _))
    (hB : B ∈ maxLeft S (leftApery S A)) : A⁻¹ * B ∈ natPoints G := by
  subst hn
  have hB' := mem_maxLeft.mp hB
  have hBap := mem_leftApery.mp hB'.1
  have hAG : A ∈ G := (mem_natPoints.mp (hS.le_natPoints (mem_starSet.mp hA).1)).1
  have hBG : B ∈ G := (mem_natPoints.mp (hS.le_natPoints hBap.1)).1
  have hZG : A⁻¹ * B ∈ G := mul_mem (inv_mem hAG) hBG
  refine mem_natPoints.mpr ⟨hZG, ?_⟩
  by_contra hnotU
  rw [mem_unipotentNatMonoid_iff_lt] at hnotU
  push Not at hnotU
  rcases hnotU with ⟨i, j, hij, hneg⟩
  have hi_lt : i.1 < 2 := i.2
  have hj_lt : j.1 < 2 := j.2
  have hij_lt : i.1 < j.1 := hij
  have hi0 : i = (0 : Fin 2) := Fin.ext (by omega)
  have hj1 : j = (1 : Fin 2) := Fin.ext (by omega)
  subst hi0 hj1
  let Z := A⁻¹ * B
  have hZ_neg : entry Z 0 1 < 0 := hneg
  have hZP : Z ∈ parabolicSubgroup 2 := upperUnitriangular_two_le_parabolic Z
  have hZinvU : Z⁻¹ ∈ unipotentNatMonoid 2 := by
    rw [mem_unipotentNatMonoid_iff_lt]
    intro r s hrs
    have hr_lt : r.1 < 2 := r.2
    have hs_lt : s.1 < 2 := s.2
    have hrs_lt : r.1 < s.1 := hrs
    have hr0 : r = (0 : Fin 2) := Fin.ext (by omega)
    have hs1 : s = (1 : Fin 2) := Fin.ext (by omega)
    subst hr0 hs1
    rw [parabolic_inv_entry hZP hrs]
    omega
  have hZinv1 : Z⁻¹ ≠ 1 := by
    intro h1
    have hent := congrArg (fun M ↦ entry M (0 : Fin 2) (1 : Fin 2)) h1
    rw [parabolic_inv_entry hZP hij, entry_one] at hent
    simp only [hij.ne, ↓reduceIte] at hent
    omega
  rcases twoSidedFrobenius_nonempty hS hproper with ⟨F, hF⟩
  rcases mem_twoSidedFrobenius.mp hF with ⟨hFN, hFnotS, hFL, _⟩
  have hZinv_star : Z⁻¹ ∈ starSet (natPoints G : Set _) :=
    mem_starSet.mpr ⟨mem_natPoints.mpr ⟨inv_mem hZG, hZinvU⟩, hZinv1⟩
  let C := F * Z⁻¹
  have hCS : C ∈ S := hFL Z⁻¹ hZinv_star
  have hC1 : C ≠ 1 := by
    intro h1
    have hFZ : F = Z := mul_inv_eq_one.mp h1
    have hFnn := mem_unipotentNatMonoid.mp (mem_natPoints.mp hFN).2 (0 : Fin 2) (1 : Fin 2)
    rw [hFZ] at hFnn
    omega
  have hZC : Z * C = F := by
    calc Z * (F * Z⁻¹) = (F * Z⁻¹) * Z :=
          parabolicSubgroup_comm hZP (upperUnitriangular_two_le_parabolic _)
      _ = F := inv_mul_cancel_right F Z
  have hBC_ap : B * C ∈ leftApery S A := by
    refine mem_leftApery.mpr ⟨S.mul_mem hBap.1 hCS, ?_⟩
    have hEq : A⁻¹ * (B * C) = F := by rw [← mul_assoc]; exact hZC
    rw [hEq]
    exact hFnotS
  have hord : leftOrder S B (B * C) :=
    leftOrder_iff.mpr (by rw [inv_mul_cancel_left]; exact hCS)
  exact hC1 (mul_left_cancel (a := B) (by simpa only [mul_one] using hB'.2 (B * C) hBC_ap hord))

private theorem maxRight_mul_inv_mem_natPoints_of_two
    (hS : IsUnipotentNumericalMonoid G S) (hproper : S ≠ natPoints G) (hn : n = 2)
    {B : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ starSet (S : Set _))
    (hB : B ∈ maxRight S (rightApery S A)) : B * A⁻¹ ∈ natPoints G := by
  subst hn
  have hB' := mem_maxRight.mp hB
  have hBap := mem_rightApery.mp hB'.1
  have hBA : B * A⁻¹ = A⁻¹ * B :=
    parabolicSubgroup_comm (upperUnitriangular_two_le_parabolic B)
      (upperUnitriangular_two_le_parabolic A⁻¹)
  rw [hBA]
  refine inv_mul_maxLeft_mem_natPoints_of_two hS hproper rfl hA ?_
  refine mem_maxLeft.mpr ⟨mem_leftApery.mpr ⟨hBap.1, hBA ▸ hBap.2⟩, fun Y hY hord ↦ ?_⟩
  rcases mem_leftApery.mp hY with ⟨hYS, hAY⟩
  refine hB'.2 Y (mem_rightApery.mpr ⟨hYS, ?_⟩) ?_
  · rwa [parabolicSubgroup_comm (upperUnitriangular_two_le_parabolic Y)
      (upperUnitriangular_two_le_parabolic A⁻¹)]
  · rw [rightOrder_iff]
    rw [leftOrder_iff] at hord
    rwa [parabolicSubgroup_comm (upperUnitriangular_two_le_parabolic Y)
      (upperUnitriangular_two_le_parabolic B⁻¹)]

private theorem inv_mul_maxLeft_mem_unipotentNatMonoid_top
    (hS : IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin n) ℤ)) S)
    (hproper : S ≠ natPoints ⊤) (hA : A ∈ starSet (S : Set _))
    {B : upperUnitriangularGroup (Fin n) ℤ} (hB : B ∈ maxLeft S (leftApery S A)) :
    A⁻¹ * B ∈ unipotentNatMonoid n := by
  rcases lt_trichotomy n 2 with hn1 | rfl | hn3
  · rw [mem_unipotentNatMonoid_iff_lt]
    intro i j hij; exfalso; have := i.2; have := j.2; have : i.1 < j.1 := hij; omega
  · exact (mem_natPoints.mp (inv_mul_maxLeft_mem_natPoints_of_two hS hproper rfl hA hB)).2
  · have hB' := mem_maxLeft.mp hB
    have hBap := mem_leftApery.mp hB'.1
    by_contra hnotU
    rw [mem_unipotentNatMonoid_iff_lt] at hnotU
    push Not at hnotU
    rcases hnotU with ⟨i, j, hij, hneg⟩
    let s : Fin n := if j.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hs0 : (⟨0, by omega⟩ : Fin n) < s := by
      simp only [s]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
    have hsj : s ≠ j := by
      intro hEq
      have hv : s.1 = j.1 := congrArg Fin.val hEq
      by_cases hj1 : j.1 = 1
      · simp [s, hj1] at hv
      · simp [s, hj1] at hv; omega
    let C := elemMatrix ⟨0, by omega⟩ s hs0 ^ generatingNumber ⊤ S
    have hC : C ∈ starSet (S : Set _) :=
      elemMatrix_pow_mem_starSet_of_generatingNumber hS hs0 (Subgroup.mem_top _)
    rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
    have hent : entry ((A⁻¹ * B) * C) i j < 0 := by
      rw [mul_elemMatrix_pow_entry_of_ne (A⁻¹ * B) hs0 _ hsj]
      exact hneg
    have hnotS : A⁻¹ * (B * C) ∉ S := by
      intro hmem
      have hU : (A⁻¹ * B) * C ∈ unipotentNatMonoid n := by
        simpa only [mul_assoc] using (mem_natPoints.mp (hS.le_natPoints hmem)).2
      have hnn := mem_unipotentNatMonoid.mp hU i j
      omega
    have hBC_ap : B * C ∈ leftApery S A := mem_leftApery.mpr ⟨S.mul_mem hBap.1 hCS, hnotS⟩
    have hord : leftOrder S B (B * C) :=
      leftOrder_iff.mpr (by rw [inv_mul_cancel_left]; exact hCS)
    exact hC1 (mul_left_cancel (a := B) (by simpa only [mul_one] using hB'.2 (B * C) hBC_ap hord))

private theorem maxRight_mul_inv_mem_unipotentNatMonoid_top
    (hS : IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin n) ℤ)) S)
    (hproper : S ≠ natPoints ⊤) (hA : A ∈ starSet (S : Set _))
    {B : upperUnitriangularGroup (Fin n) ℤ} (hB : B ∈ maxRight S (rightApery S A)) :
    B * A⁻¹ ∈ unipotentNatMonoid n := by
  rcases lt_trichotomy n 2 with hn1 | rfl | hn3
  · rw [mem_unipotentNatMonoid_iff_lt]
    intro i j hij; exfalso; have := i.2; have := j.2; have : i.1 < j.1 := hij; omega
  · exact (mem_natPoints.mp (maxRight_mul_inv_mem_natPoints_of_two hS hproper rfl hA hB)).2
  · have hB' := mem_maxRight.mp hB
    have hBap := mem_rightApery.mp hB'.1
    by_contra hnotU
    rw [mem_unipotentNatMonoid_iff_lt] at hnotU
    push Not at hnotU
    rcases hnotU with ⟨i, j, hij, hneg⟩
    let r : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hrn : r < ⟨n - 1, by omega⟩ := by
      simp only [r]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
    have hri : r ≠ i := by
      intro hEq
      have hv : r.1 = i.1 := congrArg Fin.val hEq
      by_cases hi0 : i.1 = 0
      · simp [r, hi0] at hv
      · simp [r, hi0] at hv; omega
    let C := elemMatrix r ⟨n - 1, by omega⟩ hrn ^ generatingNumber ⊤ S
    have hC : C ∈ starSet (S : Set _) :=
      elemMatrix_pow_mem_starSet_of_generatingNumber hS hrn (Subgroup.mem_top _)
    rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
    have hent : entry (C * (B * A⁻¹)) i j < 0 := by
      rw [elemMatrix_pow_mul_entry_of_ne (B * A⁻¹) hrn _ hri]
      exact hneg
    have hnotS : (C * B) * A⁻¹ ∉ S := by
      intro hmem
      have hU : C * (B * A⁻¹) ∈ unipotentNatMonoid n := by
        simpa only [← mul_assoc] using (mem_natPoints.mp (hS.le_natPoints hmem)).2
      have hnn := mem_unipotentNatMonoid.mp hU i j
      omega
    have hCB_ap : C * B ∈ rightApery S A := mem_rightApery.mpr ⟨S.mul_mem hCS hBap.1, hnotS⟩
    have hord : rightOrder S B (C * B) :=
      rightOrder_iff.mpr (by rw [mul_inv_cancel_right]; exact hCS)
    exact hC1 (mul_right_cancel (b := B) (by simpa only [one_mul] using hB'.2 (C * B) hCB_ap hord))

/-- Verbatim Theorem `T:PF_Apery` on `U(n, ℕ)` (`G = ⊤`) for a proper unipotent numerical monoid
`S` and `A ∈ S*`. -/
theorem twoSidedPseudoFrobenius_eq_apery_top
    (hS : IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin n) ℤ)) S)
    (hproper : S ≠ natPoints ⊤) (hA : A ∈ starSet (S : Set _)) :
    twoSidedPseudoFrobenius ⊤ S (S : Set _) =
      ((fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A)) ∩
        ((fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A)) := by
  rw [twoSidedPseudoFrobenius_eq_apery_inter hA]
  refine Set.inter_eq_left.mpr ?_
  rintro Z ⟨⟨B, hB, rfl⟩, _⟩
  exact mem_natPoints.mpr ⟨Subgroup.mem_top _,
    inv_mul_maxLeft_mem_unipotentNatMonoid_top hS hproper hA hB⟩

private theorem inv_mul_maxLeft_mem_natPoints_parabolic
    (hS : IsUnipotentNumericalMonoid (parabolicSubgroup n) S)
    (hproper : S ≠ natPoints (parabolicSubgroup n)) (hA : A ∈ starSet (S : Set _))
    {B : upperUnitriangularGroup (Fin n) ℤ} (hB : B ∈ maxLeft S (leftApery S A)) :
    A⁻¹ * B ∈ natPoints (parabolicSubgroup n) := by
  have hB' := mem_maxLeft.mp hB
  have hBap := mem_leftApery.mp hB'.1
  have hAP : A ∈ parabolicSubgroup n := (mem_natPoints.mp (hS.le_natPoints (mem_starSet.mp hA).1)).1
  have hBP : B ∈ parabolicSubgroup n := (mem_natPoints.mp (hS.le_natPoints hBap.1)).1
  have hZP : A⁻¹ * B ∈ parabolicSubgroup n := mul_mem (inv_mem hAP) hBP
  rcases lt_trichotomy n 2 with hn1 | rfl | hn3
  · refine mem_natPoints.mpr ⟨hZP, ?_⟩
    rw [mem_unipotentNatMonoid_iff_lt]
    intro i j hij; exfalso; have := i.2; have := j.2; have : i.1 < j.1 := hij; omega
  · exact inv_mul_maxLeft_mem_natPoints_of_two hS hproper rfl hA hB
  · refine mem_natPoints.mpr ⟨hZP, ?_⟩
    by_contra hnotU
    rw [mem_unipotentNatMonoid_iff_lt] at hnotU
    push Not at hnotU
    rcases hnotU with ⟨i, j, hij, hneg⟩
    have hi0 : i.1 = 0 := by
      by_contra hpos
      have h0 := mem_parabolicSubgroup.mp hZP i j (Nat.pos_of_ne_zero hpos) hij
      omega
    let s : Fin n := if j.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hs0 : (⟨0, by omega⟩ : Fin n) < s := by
      simp only [s]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
    have hsj : s ≠ j := by
      intro hEq
      have hv : s.1 = j.1 := congrArg Fin.val hEq
      by_cases hj1 : j.1 = 1
      · simp [s, hj1] at hv
      · simp [s, hj1] at hv; omega
    have heP : elemMatrix ⟨0, by omega⟩ s hs0 ∈ parabolicSubgroup n := by
      refine mem_parabolicSubgroup.mpr fun r t hr hrt ↦ ?_
      rw [entry_elemMatrix]
      have hr0 : r ≠ ⟨0, by omega⟩ := fun h ↦ Nat.ne_of_gt hr (congrArg Fin.val h)
      simp [hrt.ne, hr0]
    let C := elemMatrix ⟨0, by omega⟩ s hs0 ^ generatingNumber (parabolicSubgroup n) S
    have hC : C ∈ starSet (S : Set _) :=
      elemMatrix_pow_mem_starSet_of_generatingNumber hS hs0 heP
    rcases mem_starSet.mp hC with ⟨hCS, hC1⟩
    have hent : entry ((A⁻¹ * B) * C) i j < 0 := by
      rw [mul_elemMatrix_pow_entry_of_ne (A⁻¹ * B) hs0 _ hsj]
      exact hneg
    have hnotS : A⁻¹ * (B * C) ∉ S := by
      intro hmem
      have hU : (A⁻¹ * B) * C ∈ unipotentNatMonoid n := by
        simpa only [mul_assoc] using (mem_natPoints.mp (hS.le_natPoints hmem)).2
      have hnn := mem_unipotentNatMonoid.mp hU i j
      omega
    have hBC_ap : B * C ∈ leftApery S A := mem_leftApery.mpr ⟨S.mul_mem hBap.1 hCS, hnotS⟩
    have hord : leftOrder S B (B * C) :=
      leftOrder_iff.mpr (by rw [inv_mul_cancel_left]; exact hCS)
    exact hC1 (mul_left_cancel (a := B) (by simpa only [mul_one] using hB'.2 (B * C) hBC_ap hord))

private theorem maxRight_mul_inv_mem_natPoints_parabolic
    (hS : IsUnipotentNumericalMonoid (parabolicSubgroup n) S)
    (hproper : S ≠ natPoints (parabolicSubgroup n)) (hA : A ∈ starSet (S : Set _))
    {B : upperUnitriangularGroup (Fin n) ℤ} (hB : B ∈ maxRight S (rightApery S A)) :
    B * A⁻¹ ∈ natPoints (parabolicSubgroup n) := by
  have hB' := mem_maxRight.mp hB
  have hBap := mem_rightApery.mp hB'.1
  have hAP : A ∈ parabolicSubgroup n := (mem_natPoints.mp (hS.le_natPoints (mem_starSet.mp hA).1)).1
  have hBP : B ∈ parabolicSubgroup n := (mem_natPoints.mp (hS.le_natPoints hBap.1)).1
  have hBA : B * A⁻¹ = A⁻¹ * B := parabolicSubgroup_comm hBP (inv_mem hAP)
  rw [hBA]
  refine inv_mul_maxLeft_mem_natPoints_parabolic hS hproper hA ?_
  refine mem_maxLeft.mpr ⟨mem_leftApery.mpr ⟨hBap.1, hBA ▸ hBap.2⟩, fun Y hY hord ↦ ?_⟩
  rcases mem_leftApery.mp hY with ⟨hYS, hAY⟩
  refine hB'.2 Y (mem_rightApery.mpr ⟨hYS, ?_⟩) ?_
  · have hYP : Y ∈ parabolicSubgroup n := (mem_natPoints.mp (hS.le_natPoints hYS)).1
    rwa [parabolicSubgroup_comm hYP (inv_mem hAP)]
  · rw [rightOrder_iff]
    rw [leftOrder_iff] at hord
    have hYP : Y ∈ parabolicSubgroup n := (mem_natPoints.mp (hS.le_natPoints hYS)).1
    rwa [parabolicSubgroup_comm hYP (inv_mem hBP)]

/-- Verbatim left Apéry characterization of `PF_l(S)` on the commutative parabolic subgroup
`P(n, ℤ)` for a proper unipotent numerical monoid `S` and `A ∈ S*`. -/
theorem leftPseudoFrobenius_eq_inv_mul_maxLeft_apery_parabolic
    (hS : IsUnipotentNumericalMonoid (parabolicSubgroup n) S)
    (hproper : S ≠ natPoints (parabolicSubgroup n)) (hA : A ∈ starSet (S : Set _)) :
    leftPseudoFrobenius (parabolicSubgroup n) S (S : Set _) =
      (fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A) := by
  have hcomm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X := fun X hX Y hY ↦
    parabolicSubgroup_comm (mem_natPoints.mp (hS.le_natPoints hX)).1
      (mem_natPoints.mp (hS.le_natPoints hY)).1
  rw [leftPseudoFrobenius_eq_inv_mul_maxLeft_apery_inter_of_comm hS hcomm hA]
  refine Set.inter_eq_left.mpr ?_
  rintro Z ⟨B, hB, rfl⟩
  exact inv_mul_maxLeft_mem_natPoints_parabolic hS hproper hA hB

/-- Verbatim right Apéry characterization of `PF_r(S)` on the commutative parabolic subgroup
`P(n, ℤ)` for a proper unipotent numerical monoid `S` and `A ∈ S*`. -/
theorem rightPseudoFrobenius_eq_maxRight_apery_mul_inv_parabolic
    (hS : IsUnipotentNumericalMonoid (parabolicSubgroup n) S)
    (hproper : S ≠ natPoints (parabolicSubgroup n)) (hA : A ∈ starSet (S : Set _)) :
    rightPseudoFrobenius (parabolicSubgroup n) S (S : Set _) =
      (fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A) := by
  have hcomm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X := fun X hX Y hY ↦
    parabolicSubgroup_comm (mem_natPoints.mp (hS.le_natPoints hX)).1
      (mem_natPoints.mp (hS.le_natPoints hY)).1
  rw [rightPseudoFrobenius_eq_maxRight_apery_mul_inv_inter_of_comm hS hcomm hA]
  refine Set.inter_eq_left.mpr ?_
  rintro Z ⟨B, hB, rfl⟩
  exact maxRight_mul_inv_mem_natPoints_parabolic hS hproper hA hB

/-- Verbatim Theorem `T:PF_Apery` on the parabolic subgroup `P(n, ℤ)` for a proper unipotent
numerical monoid `S` and `A ∈ S*`. -/
theorem twoSidedPseudoFrobenius_eq_apery_parabolic
    (hS : IsUnipotentNumericalMonoid (parabolicSubgroup n) S)
    (hproper : S ≠ natPoints (parabolicSubgroup n)) (hA : A ∈ starSet (S : Set _)) :
    twoSidedPseudoFrobenius (parabolicSubgroup n) S (S : Set _) =
      ((fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A)) ∩
        ((fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A)) := by
  rw [twoSidedPseudoFrobenius_eq_inter,
    leftPseudoFrobenius_eq_inv_mul_maxLeft_apery_parabolic hS hproper hA,
    rightPseudoFrobenius_eq_maxRight_apery_mul_inv_parabolic hS hproper hA]

end AperyCharacterization

/-! ### Sharp One-Sided Apéry Identities -/

section AperySpecAliases

variable {n : ℕ}
variable {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
variable {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
variable {A : upperUnitriangularGroup (Fin n) ℤ}

/-- General left Apéry identity characterizing the `A`-left-compatible subset of `PF_l(S)`. -/
theorem leftPseudoFrobenius_eq_inv_mul_maxLeft_apery_inter :
    {Z ∈ leftPseudoFrobenius G S (S : Set _) | A * Z ∈ S} =
      ((fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A)) ∩ (natPoints G : Set _) :=
  (inv_mul_maxLeft_apery_inter_eq G S A).symm

/-- General right Apéry identity characterizing the `A`-right-compatible subset of `PF_r(S)`. -/
theorem rightPseudoFrobenius_eq_maxRight_apery_mul_inv_inter :
    {Z ∈ rightPseudoFrobenius G S (S : Set _) | Z * A ∈ S} =
      ((fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A)) ∩ (natPoints G : Set _) :=
  (maxRight_apery_mul_inv_inter_eq G S A).symm

/-- Left Apéry characterization on `U(n, ℕ)` (`G = ⊤`) for a proper unipotent numerical monoid
`S` and `A ∈ S*` (`Z ∈ PF_l(S)` with `A * Z ∈ S`). -/
theorem leftPseudoFrobenius_eq_inv_mul_maxLeft_apery_top
    (hS : IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin n) ℤ)) S)
    (hproper : S ≠ natPoints ⊤) (hA : A ∈ starSet (S : Set _)) :
    {Z ∈ leftPseudoFrobenius ⊤ S (S : Set _) | A * Z ∈ S} =
      (fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A) := by
  rw [← inv_mul_maxLeft_apery_inter_eq]
  refine Set.inter_eq_left.mpr ?_
  rintro Z ⟨B, hB, rfl⟩
  exact mem_natPoints.mpr ⟨Subgroup.mem_top _,
    inv_mul_maxLeft_mem_unipotentNatMonoid_top hS hproper hA hB⟩

/-- Right Apéry characterization on `U(n, ℕ)` (`G = ⊤`) for a proper unipotent numerical monoid
`S` and `A ∈ S*` (`Z ∈ PF_r(S)` with `Z * A ∈ S`). -/
theorem rightPseudoFrobenius_eq_maxRight_apery_mul_inv_top
    (hS : IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin n) ℤ)) S)
    (hproper : S ≠ natPoints ⊤) (hA : A ∈ starSet (S : Set _)) :
    {Z ∈ rightPseudoFrobenius ⊤ S (S : Set _) | Z * A ∈ S} =
      (fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A) := by
  rw [← maxRight_apery_mul_inv_inter_eq]
  refine Set.inter_eq_left.mpr ?_
  rintro Z ⟨B, hB, rfl⟩
  exact mem_natPoints.mpr ⟨Subgroup.mem_top _,
    maxRight_mul_inv_mem_unipotentNatMonoid_top hS hproper hA hB⟩

end AperySpecAliases

end Papers.arxiv_2407_06319
