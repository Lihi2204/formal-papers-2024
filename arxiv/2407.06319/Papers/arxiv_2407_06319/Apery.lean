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

public import Mathlib.Order.Minimal
public import Papers.arxiv_2407_06319.UnipotentMonoid

import Mathlib.Tactic.Group

/-!
# Apéry Sets and Unique Minimal Generating Sets of Unipotent Numerical Monoids

This module defines the left, right, and two-sided Apéry sets of a submonoid `S ≤ U(n, ℤ)`
relative to an element `A`, establishes descent decompositions and generation of a unipotent
numerical monoid by its left and right Apéry sets together with `A`, characterizes the unique
minimal generating set `minGenSet S = S* \ (S* * S*)` and its finiteness, and deduces generation
by the two-sided Apéry set together with `A`.

## Main declarations

* `leftApery`, `rightApery`, `twoSidedApery`: left, right, and two-sided Apéry sets of `(S, A)`.
* `exists_pow_mul_mem_leftApery`, `exists_mul_pow_mem_rightApery`: descent decompositions
  `B = A ^ k * C` and `B = C * A ^ k` with uniqueness (`pow_mul_leftApery_unique`,
  `mul_pow_rightApery_unique`).
* `closure_leftApery_union`, `closure_rightApery_union`: generation of a unipotent numerical
  monoid `S` by `leftApery S A ∪ {A}` and `rightApery S A ∪ {A}` for `A ∈ S*`.
* `minGenSet`, `closure_minGenSet`, `minGenSet_subset_of_closure_eq`, `minimal_genSet_iff`,
  `finite_minGenSet`: characterization and finiteness of the unique minimal generating set.
* `closure_twoSidedApery_union`: generation of `S` by `{A} ∪ twoSidedApery S A` for `A ∈ S*`.

## Source correspondence

Formalizes Section `S:Apery` (Theorems `T:Aperygenerates` and `T:uniquemgs`, and the concluding
corollary on the two-sided Apéry set) of Mahir Bilen Can and Naufil Sakran,
*Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`.
-/

public section

namespace Papers.arxiv_2407_06319

open TauCeti
open scoped Pointwise

/-! ### Left, right, and two-sided Apéry sets -/

/-- The left Apéry set `Ap_l(S, A) = {B ∈ S | A⁻¹ * B ∉ S}`. -/
def leftApery {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) : Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {B ∈ S | A⁻¹ * B ∉ S}

/-- The right Apéry set `Ap_r(S, A) = {B ∈ S | B * A⁻¹ ∉ S}`. -/
def rightApery {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) : Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {B ∈ S | B * A⁻¹ ∉ S}

/-- The two-sided Apéry set `Ap_t(S, A) = {B ∈ S | A⁻¹ * B ∉ S ∧ B * A⁻¹ ∉ S}`. -/
def twoSidedApery {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) : Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {B ∈ S | A⁻¹ * B ∉ S ∧ B * A⁻¹ ∉ S}

theorem leftApery_def {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    leftApery S A = {B ∈ S | A⁻¹ * B ∉ S} := by rfl

theorem rightApery_def {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    rightApery S A = {B ∈ S | B * A⁻¹ ∉ S} := by rfl

theorem twoSidedApery_def {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    twoSidedApery S A = {B ∈ S | A⁻¹ * B ∉ S ∧ B * A⁻¹ ∉ S} := by rfl

@[simp]
theorem mem_leftApery {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    B ∈ leftApery S A ↔ B ∈ S ∧ A⁻¹ * B ∉ S := Iff.rfl

@[simp]
theorem mem_rightApery {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    B ∈ rightApery S A ↔ B ∈ S ∧ B * A⁻¹ ∉ S := Iff.rfl

@[simp]
theorem mem_twoSidedApery {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    B ∈ twoSidedApery S A ↔ B ∈ S ∧ A⁻¹ * B ∉ S ∧ B * A⁻¹ ∉ S := Iff.rfl

/-- The two-sided Apéry set is the intersection of the left and right Apéry sets. -/
theorem twoSidedApery_eq_inter {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    twoSidedApery S A = leftApery S A ∩ rightApery S A := by
  ext B
  simp only [mem_twoSidedApery, Set.mem_inter_iff, mem_leftApery, mem_rightApery]
  tauto

theorem leftApery_subset {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    leftApery S A ⊆ (S : Set (upperUnitriangularGroup (Fin n) ℤ)) :=
  fun _ h ↦ h.1

theorem rightApery_subset {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    rightApery S A ⊆ (S : Set (upperUnitriangularGroup (Fin n) ℤ)) :=
  fun _ h ↦ h.1

theorem twoSidedApery_subset {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    twoSidedApery S A ⊆ (S : Set (upperUnitriangularGroup (Fin n) ℤ)) :=
  fun _ h ↦ h.1

theorem mem_leftApery_iff_not_leftOrder {n : ℕ}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    B ∈ leftApery S A ↔ B ∈ S ∧ ¬ leftOrder S A B := by
  simp [leftOrder_iff]

theorem mem_rightApery_iff_not_rightOrder {n : ℕ}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    B ∈ rightApery S A ↔ B ∈ S ∧ ¬ rightOrder S A B := by
  simp [rightOrder_iff]

/-- The inverse of a non-identity element of `U(n, ℕ)` does not belong to `U(n, ℕ)`. -/
theorem inv_not_mem_unipotentNatMonoid {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hA1 : A ≠ 1) : A⁻¹ ∉ unipotentNatMonoid n := by
  intro hinv
  exact hA1 ((mul_eq_one_iff hA hinv).mp (mul_inv_cancel A)).1

/-- The inverse of a non-identity element of `U(n, ℕ)` has at least one negative entry. -/
theorem exists_entry_inv_neg {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hA1 : A ≠ 1) : ∃ i j : Fin n, entry A⁻¹ i j < 0 := by
  have hnot := inv_not_mem_unipotentNatMonoid hA hA1
  rw [mem_unipotentNatMonoid] at hnot
  push Not at hnot
  exact hnot

/-- The identity matrix belongs to `leftApery S A` whenever `S ≤ U(n, ℕ)` and `A ∈ S*`. -/
theorem one_mem_leftApery {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ starSet (S : Set _)) : (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ leftApery S A := by
  rcases mem_starSet.mp hA with ⟨hAS, hA1⟩
  refine ⟨S.one_mem, ?_⟩
  rw [mul_one]
  exact fun hinv ↦ inv_not_mem_unipotentNatMonoid (hS hAS) hA1 (hS hinv)

/-- The identity matrix belongs to `rightApery S A` whenever `S ≤ U(n, ℕ)` and `A ∈ S*`. -/
theorem one_mem_rightApery {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ starSet (S : Set _)) :
    (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ rightApery S A := by
  rcases mem_starSet.mp hA with ⟨hAS, hA1⟩
  refine ⟨S.one_mem, ?_⟩
  rw [one_mul]
  exact fun hinv ↦ inv_not_mem_unipotentNatMonoid (hS hAS) hA1 (hS hinv)

/-- The identity matrix belongs to `twoSidedApery S A` whenever `S ≤ U(n, ℕ)` and `A ∈ S*`. -/
theorem one_mem_twoSidedApery {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ starSet (S : Set _)) :
    (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ twoSidedApery S A := by
  rw [twoSidedApery_eq_inter]
  exact ⟨one_mem_leftApery hS hA, one_mem_rightApery hS hA⟩

/-! ### Descent decompositions and generation by one-sided Apéry sets -/

private theorem le_unipotentNatMonoid_of_isUnipotentNumericalMonoid {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S) : S ≤ unipotentNatMonoid n :=
  hS.le_natPoints.trans fun _ h ↦ (mem_natPoints.mp h).2

/-- Every element `B ∈ S` (for `S ≤ U(n, ℕ)` and `A ∈ S*`) decomposes as `B = A ^ k * C` with
`C ∈ leftApery S A`. -/
theorem exists_pow_mul_mem_leftApery {n : ℕ}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : S ≤ unipotentNatMonoid n)
    {A B : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ starSet (S : Set _)) (hB : B ∈ S) :
    ∃ k : ℕ, ∃ C ∈ leftApery S A, B = A ^ k * C := by
  rcases mem_starSet.mp hA with ⟨hAS, hA1⟩
  have hind : ∀ (m : ℕ) (X : upperUnitriangularGroup (Fin n) ℤ),
      X ∈ S → weight X ≤ m → ∃ k : ℕ, ∃ C ∈ leftApery S A, X = A ^ k * C := by
    intro m
    induction m with
    | zero =>
      intro X hX hw
      have hX1 : X = 1 := (weight_eq_zero_iff (hS hX)).mp (Nat.eq_zero_of_le_zero hw)
      exact ⟨0, 1, one_mem_leftApery hS hA, by simp [hX1]⟩
    | succ m ih =>
      intro X hX hw
      by_cases hmem : A⁻¹ * X ∈ S
      · have hmul : A * (A⁻¹ * X) = X := by group
        have hlt : weight (A⁻¹ * X) < weight X := by
          have h := weight_lt_weight_mul_left (hS hAS) (hS hmem) hA1
          rwa [hmul] at h
        rcases ih (A⁻¹ * X) hmem (by omega) with ⟨k, C, hC, hEq⟩
        exact ⟨k + 1, C, hC, by rw [pow_succ', mul_assoc, ← hEq, hmul]⟩
      · exact ⟨0, X, ⟨hX, hmem⟩, by simp⟩
  exact hind (weight B) B hB le_rfl

/-- Every element `B ∈ S` (for `S ≤ U(n, ℕ)` and `A ∈ S*`) decomposes as `B = C * A ^ k` with
`C ∈ rightApery S A`. -/
theorem exists_mul_pow_mem_rightApery {n : ℕ}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : S ≤ unipotentNatMonoid n)
    {A B : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ starSet (S : Set _)) (hB : B ∈ S) :
    ∃ k : ℕ, ∃ C ∈ rightApery S A, B = C * A ^ k := by
  rcases mem_starSet.mp hA with ⟨hAS, hA1⟩
  have hind : ∀ (m : ℕ) (X : upperUnitriangularGroup (Fin n) ℤ),
      X ∈ S → weight X ≤ m → ∃ k : ℕ, ∃ C ∈ rightApery S A, X = C * A ^ k := by
    intro m
    induction m with
    | zero =>
      intro X hX hw
      have hX1 : X = 1 := (weight_eq_zero_iff (hS hX)).mp (Nat.eq_zero_of_le_zero hw)
      exact ⟨0, 1, one_mem_rightApery hS hA, by simp [hX1]⟩
    | succ m ih =>
      intro X hX hw
      by_cases hmem : X * A⁻¹ ∈ S
      · have hmul : (X * A⁻¹) * A = X := by group
        have hlt : weight (X * A⁻¹) < weight X := by
          have h := weight_lt_weight_mul_right (hS hmem) (hS hAS) hA1
          rwa [hmul] at h
        rcases ih (X * A⁻¹) hmem (by omega) with ⟨k, C, hC, hEq⟩
        exact ⟨k + 1, C, hC, by rw [pow_succ, ← mul_assoc, ← hEq, hmul]⟩
      · exact ⟨0, X, ⟨hX, hmem⟩, by simp⟩
  exact hind (weight B) B hB le_rfl

/-- The left Apéry decomposition `B = A ^ k * C` with `C ∈ leftApery S A` is unique. -/
theorem pow_mul_leftApery_unique {n : ℕ}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A C₁ C₂ : upperUnitriangularGroup (Fin n) ℤ} {k₁ k₂ : ℕ}
    (hA : A ∈ S) (hC₁ : C₁ ∈ leftApery S A) (hC₂ : C₂ ∈ leftApery S A)
    (hEq : A ^ k₁ * C₁ = A ^ k₂ * C₂) : k₁ = k₂ ∧ C₁ = C₂ := by
  have hle : ∀ {m₁ m₂ : ℕ} {D₁ D₂ : upperUnitriangularGroup (Fin n) ℤ},
      D₁ ∈ leftApery S A → D₂ ∈ leftApery S A → A ^ m₁ * D₁ = A ^ m₂ * D₂ → m₁ ≤ m₂ →
      m₁ = m₂ := by
    intro m₁ m₂ D₁ D₂ hD₁ hD₂ heq hmn
    by_contra hne
    have hlt : m₁ < m₂ := lt_of_le_of_ne hmn hne
    obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + (d + 1) := ⟨m₂ - m₁ - 1, by omega⟩
    rw [pow_add, pow_succ', mul_assoc, mul_assoc] at heq
    have hD1eq : D₁ = A * (A ^ d * D₂) := mul_left_cancel heq
    have hmem : A⁻¹ * D₁ ∈ S := by
      rw [hD1eq, inv_mul_cancel_left]
      exact mul_mem (pow_mem hA d) hD₂.1
    exact hD₁.2 hmem
  have hk : k₁ = k₂ := by
    rcases le_total k₁ k₂ with h | h
    · exact hle hC₁ hC₂ hEq h
    · exact (hle hC₂ hC₁ hEq.symm h).symm
  subst hk
  exact ⟨rfl, mul_left_cancel hEq⟩

/-- The right Apéry decomposition `B = C * A ^ k` with `C ∈ rightApery S A` is unique. -/
theorem mul_pow_rightApery_unique {n : ℕ}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A C₁ C₂ : upperUnitriangularGroup (Fin n) ℤ} {k₁ k₂ : ℕ}
    (hA : A ∈ S) (hC₁ : C₁ ∈ rightApery S A) (hC₂ : C₂ ∈ rightApery S A)
    (hEq : C₁ * A ^ k₁ = C₂ * A ^ k₂) : k₁ = k₂ ∧ C₁ = C₂ := by
  have hle : ∀ {m₁ m₂ : ℕ} {D₁ D₂ : upperUnitriangularGroup (Fin n) ℤ},
      D₁ ∈ rightApery S A → D₂ ∈ rightApery S A → D₁ * A ^ m₁ = D₂ * A ^ m₂ → m₁ ≤ m₂ →
      m₁ = m₂ := by
    intro m₁ m₂ D₁ D₂ hD₁ hD₂ heq hmn
    by_contra hne
    have hlt : m₁ < m₂ := lt_of_le_of_ne hmn hne
    obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + (d + 1) := ⟨m₂ - m₁ - 1, by omega⟩
    rw [add_comm m₁ (d + 1), pow_add, pow_succ, ← mul_assoc, ← mul_assoc] at heq
    have hD1eq : D₁ = (D₂ * A ^ d) * A := mul_right_cancel heq
    have hmem : D₁ * A⁻¹ ∈ S := by
      rw [hD1eq, mul_inv_cancel_right]
      exact mul_mem hD₂.1 (pow_mem hA d)
    exact hD₁.2 hmem
  have hk : k₁ = k₂ := by
    rcases le_total k₁ k₂ with h | h
    · exact hle hC₁ hC₂ hEq h
    · exact (hle hC₂ hC₁ hEq.symm h).symm
  subst hk
  exact ⟨rfl, mul_right_cancel hEq⟩

/-- For a unipotent numerical monoid `S` and `A ∈ S*`, `leftApery S A ∪ {A}` generates `S`. -/
theorem closure_leftApery_union {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S)
    {A : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ starSet (S : Set _)) :
    Submonoid.closure (leftApery S A ∪ {A}) = S := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro B (hB | rfl)
    · exact hB.1
    · exact (mem_starSet.mp hA).1
  · intro B hB
    have hSle := le_unipotentNatMonoid_of_isUnipotentNumericalMonoid hS
    rcases exists_pow_mul_mem_leftApery hSle hA hB with ⟨k, C, hC, rfl⟩
    exact mul_mem (pow_mem (Submonoid.subset_closure (Or.inr rfl)) k)
      (Submonoid.subset_closure (Or.inl hC))

/-- For a unipotent numerical monoid `S` and `A ∈ S*`, `rightApery S A ∪ {A}` generates `S`. -/
theorem closure_rightApery_union {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S)
    {A : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ starSet (S : Set _)) :
    Submonoid.closure (rightApery S A ∪ {A}) = S := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro B (hB | rfl)
    · exact hB.1
    · exact (mem_starSet.mp hA).1
  · intro B hB
    have hSle := le_unipotentNatMonoid_of_isUnipotentNumericalMonoid hS
    rcases exists_mul_pow_mem_rightApery hSle hA hB with ⟨k, C, hC, rfl⟩
    exact mul_mem (Submonoid.subset_closure (Or.inl hC))
      (pow_mem (Submonoid.subset_closure (Or.inr rfl)) k)

/-! ### Minimal generating set -/

/-- The canonical minimal generating set `S* \ (S* * S*)` of atoms of a submonoid `S`. -/
def minGenSet {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  starSet (S : Set _) \ (starSet (S : Set _) * starSet (S : Set _))

theorem minGenSet_def {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    minGenSet S = starSet (S : Set _) \ (starSet (S : Set _) * starSet (S : Set _)) := by rfl

@[simp]
theorem mem_minGenSet {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ minGenSet S ↔
      A ∈ S ∧ A ≠ 1 ∧ A ∉ starSet (S : Set _) * starSet (S : Set _) := by
  simp [minGenSet, and_assoc]

theorem minGenSet_subset {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    minGenSet S ⊆ (S : Set (upperUnitriangularGroup (Fin n) ℤ)) :=
  fun _ h ↦ (mem_minGenSet.mp h).1

/-- Every submonoid `S ≤ U(n, ℕ)` is generated by `minGenSet S`. -/
theorem closure_minGenSet {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) : Submonoid.closure (minGenSet S) = S :=
  closure_atoms_eq hS

/-- Every generating set of `S` contains `minGenSet S`. -/
theorem minGenSet_subset_of_closure_eq {n : ℕ}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {B : Set (upperUnitriangularGroup (Fin n) ℤ)}
    (hB : Submonoid.closure B = S) : minGenSet S ⊆ B := by
  intro A hA
  have hmem : A ∈ Submonoid.closure B := hB.symm ▸ (mem_minGenSet.mp hA).1
  refine Submonoid.closure_induction
    (motive := fun X _ ↦ X ∈ minGenSet S → X ∈ B)
    (fun x hx _ ↦ hx)
    (fun h1 ↦ absurd rfl (mem_minGenSet.mp h1).2.1)
    ?_ hmem hA
  intro x y hx hy ihx ihy hxy
  have hxS : x ∈ S := hB ▸ hx
  have hyS : y ∈ S := hB ▸ hy
  by_cases hx1 : x = 1
  · subst hx1; rw [one_mul] at hxy ⊢; exact ihy hxy
  · by_cases hy1 : y = 1
    · subst hy1; rw [mul_one] at hxy ⊢; exact ihx hxy
    · exact absurd
        (Set.mem_mul.mpr ⟨x, mem_starSet.mpr ⟨hxS, hx1⟩, y, mem_starSet.mpr ⟨hyS, hy1⟩, rfl⟩)
        (mem_minGenSet.mp hxy).2.2

/-- Removing any non-atom from a generating set of `S ≤ U(n, ℕ)` preserves generation of `S`. -/
theorem closure_sdiff_singleton_eq {n : ℕ}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : S ≤ unipotentNatMonoid n)
    {B : Set (upperUnitriangularGroup (Fin n) ℤ)} (hB : Submonoid.closure B = S)
    {x : upperUnitriangularGroup (Fin n) ℤ} (hx : x ∉ minGenSet S) :
    Submonoid.closure (B \ {x}) = S := by
  apply le_antisymm
  · exact (Submonoid.closure_mono Set.sdiff_subset).trans hB.le
  · rw [← closure_minGenSet hS]
    refine Submonoid.closure_mono fun A hA ↦ ⟨minGenSet_subset_of_closure_eq hB hA, ?_⟩
    rintro rfl
    exact hx hA

/-- For any submonoid `S ≤ U(n, ℕ)`, `minGenSet S` is the unique minimal generating set of `S`. -/
theorem minimal_genSet_iff_of_le {n : ℕ}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : S ≤ unipotentNatMonoid n)
    {B : Set (upperUnitriangularGroup (Fin n) ℤ)} :
    Minimal (fun C : Set (upperUnitriangularGroup (Fin n) ℤ) ↦ Submonoid.closure C = S) B ↔
      B = minGenSet S := by
  constructor
  · intro hmin
    have hsub : minGenSet S ⊆ B := minGenSet_subset_of_closure_eq hmin.prop
    exact Set.Subset.antisymm (hmin.le_of_le (closure_minGenSet hS) hsub) hsub
  · rintro rfl
    exact ⟨closure_minGenSet hS, fun _ hC _ ↦ minGenSet_subset_of_closure_eq hC⟩

/-- For a unipotent numerical monoid `S`, `minGenSet S = S* \ (S* * S*)` is the unique minimal
generating set of `S`. -/
theorem minimal_genSet_iff {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S)
    {B : Set (upperUnitriangularGroup (Fin n) ℤ)} :
    Minimal (fun C : Set (upperUnitriangularGroup (Fin n) ℤ) ↦ Submonoid.closure C = S) B ↔
      B = minGenSet S :=
  minimal_genSet_iff_of_le (le_unipotentNatMonoid_of_isUnipotentNumericalMonoid hS)

/-- The minimal generating set of a unipotent numerical monoid is finite. -/
theorem finite_minGenSet {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S) : (minGenSet S).Finite := by
  have hfg := hS.fg
  rw [Submonoid.fg_iff] at hfg
  rcases hfg with ⟨E, hE, hEfin⟩
  exact hEfin.subset (minGenSet_subset_of_closure_eq hE)

/-- The minimal generating set of `U(n, ℕ)` is precisely the set of elementary matrices. -/
theorem minGenSet_unipotentNatMonoid (n : ℕ) :
    minGenSet (unipotentNatMonoid n) = elemMatrixSet n := by
  rcases unique_min_gen_unipotentNatMonoid n with ⟨hcl, hmin⟩
  exact Set.Subset.antisymm (minGenSet_subset_of_closure_eq hcl)
    (hmin (minGenSet (unipotentNatMonoid n)) (closure_minGenSet le_rfl))

/-! ### Generation by the two-sided Apéry set -/

/-- `{A} ∪ twoSidedApery S A` equals `(leftApery S A ∪ {A}) ∩ (rightApery S A ∪ {A})`. -/
theorem singleton_union_twoSidedApery_eq_inter {n : ℕ}
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    {A} ∪ twoSidedApery S A = (leftApery S A ∪ {A}) ∩ (rightApery S A ∪ {A}) := by
  ext B
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_inter_iff, mem_twoSidedApery,
    mem_leftApery, mem_rightApery]
  tauto

/-- For a unipotent numerical monoid `S` and `A ∈ S*`, `minGenSet S ⊆ {A} ∪ twoSidedApery S A`. -/
theorem minGenSet_subset_singleton_union_twoSidedApery {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S)
    {A : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ starSet (S : Set _)) :
    minGenSet S ⊆ {A} ∪ twoSidedApery S A := by
  rw [singleton_union_twoSidedApery_eq_inter]
  exact Set.subset_inter
    (minGenSet_subset_of_closure_eq (closure_leftApery_union hS hA))
    (minGenSet_subset_of_closure_eq (closure_rightApery_union hS hA))

/-- For a unipotent numerical monoid `S` and `A ∈ S*`, `{A} ∪ twoSidedApery S A` generates `S`. -/
theorem closure_twoSidedApery_union {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S)
    {A : upperUnitriangularGroup (Fin n) ℤ} (hA : A ∈ starSet (S : Set _)) :
    Submonoid.closure ({A} ∪ twoSidedApery S A) = S := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro B (rfl | hB)
    · exact (mem_starSet.mp hA).1
    · exact hB.1
  · have hSle := le_unipotentNatMonoid_of_isUnipotentNumericalMonoid hS
    calc S = Submonoid.closure (minGenSet S) := (closure_minGenSet hSle).symm
      _ ≤ Submonoid.closure ({A} ∪ twoSidedApery S A) :=
        Submonoid.closure_mono (minGenSet_subset_singleton_union_twoSidedApery hS hA)

end Papers.arxiv_2407_06319
