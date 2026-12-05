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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Unipotent Numerical Monoids

This module sets up the ambient upper-unitriangular group `U(n, ℤ)` via
`TauCeti.upperUnitriangularGroup (Fin n) ℤ`, its nonnegative submonoid `U(n, ℕ)`, subgroups
`G ≤ U(n, ℤ)` (and integer points of complex subgroups `G ≤ U(n, ℂ)`), the entrywise partial
order, the weight function, elementary matrices `E_{i,j}`, and injectivity of squaring.

## Main declarations

* `entry`, `ofMatrix`: matrix entry accessor and constructor for
  `TauCeti.upperUnitriangularGroup (Fin n) ℤ`.
* `unipotentNatMonoid`: the nonnegative submonoid `U(n, ℕ)` of `U(n, ℤ)`.
* `natPoints`: the nonnegative monoid `G(ℕ) = G ∩ U(n, ℕ)` for a subgroup `G ≤ U(n, ℤ)`.
* `intPoints`: the integer-point subgroup `G_ℤ ≤ U(n, ℤ)` of a complex subgroup `G ≤ U(n, ℂ)`.
* `weight`: sum of strictly upper-triangular entries (superadditive on `U(n, ℕ)`).
* `entrywiseLE`, `starSet`: entrywise order `≤_e` and punctured set `X* = X \ {1}`.
* `elemMatrix`, `elemMatrixSet`, `unique_min_gen_unipotentNatMonoid`, `fg_unipotentNatMonoid`:
  elementary matrices and their unique minimal generation of `U(n, ℕ)`.
* `sq_injective`: injectivity of squaring on `U(n, ℤ)`.

## Source correspondence

Formalizes the ambient setup in Section 1 and Section 2 (`S:Preliminaries`, including
Proposition `P:mgforUn`) of Mahir Bilen Can and Naufil Sakran,
*Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

/-- Matrix entry `(i, j)` of an integer upper-unitriangular group element. -/
def entry {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ) (i j : Fin n) : ℤ :=
  ((A : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) i j

theorem entry_def {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ) (i j : Fin n) :
    entry A i j = ((A : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) i j := by rfl

@[simp]
theorem entry_one {n : ℕ} (i j : Fin n) :
    entry (1 : upperUnitriangularGroup (Fin n) ℤ) i j = if i = j then 1 else 0 := by
  simp [entry, Matrix.one_apply]

@[simp]
theorem entry_diag {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ) (i : Fin n) :
    entry A i i = 1 :=
  UpperUnitriangularGroup.apply_diag A i

/-- Entries strictly below the diagonal of an upper-unitriangular matrix vanish. -/
theorem entry_of_gt {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ) {i j : Fin n} (h : j < i) :
    entry A i j = 0 :=
  (UpperUnitriangularGroup.isUpperTriangular A) h

/-- Two elements of `U(n, ℤ)` coincide when all strictly upper-triangular entries agree. -/
theorem ext_entry {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (h : ∀ i j : Fin n, i < j → entry A i j = entry B i j) : A = B :=
  UpperUnitriangularGroup.ext h

/-- Multiplication formula for matrix entries of elements of `U(n, ℤ)`. -/
theorem entry_mul {n : ℕ} (A B : upperUnitriangularGroup (Fin n) ℤ) (i j : Fin n) :
    entry (A * B) i j = ∑ k : Fin n, entry A i k * entry B k j := by
  simp [entry, Matrix.mul_apply]

/-- For `i < j`, `(A * B)_{i,j} = A_{i,j} + B_{i,j} + ∑_{i < k < j} A_{i,k} B_{k,j}`. -/
theorem entry_mul_upper {n : ℕ} (A B : upperUnitriangularGroup (Fin n) ℤ) {i j : Fin n}
    (hij : i < j) :
    entry (A * B) i j =
      entry A i j + entry B i j + ∑ k ∈ Finset.Ioo i j, entry A i k * entry B k j := by
  rw [entry_mul]
  have hsub : ∑ k : Fin n, entry A i k * entry B k j =
      ∑ k ∈ Finset.Icc i j, entry A i k * entry B k j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    push Not at hk
    by_cases hki : k < i
    · rw [entry_of_gt A hki, zero_mul]
    · have hjk : j < k := hk (not_lt.mp hki)
      rw [entry_of_gt B hjk, mul_zero]
  rw [hsub]
  have hIcc : Finset.Icc i j = insert i (insert j (Finset.Ioo i j)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · rintro ⟨hik, hkj⟩
      rcases eq_or_lt_of_le hik with rfl | hik'
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hkj with rfl | hkj'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hik', hkj'⟩)
    · rintro (rfl | rfl | ⟨hik, hkj⟩)
      · exact ⟨le_rfl, hij.le⟩
      · exact ⟨hij.le, le_rfl⟩
      · exact ⟨hik.le, hkj.le⟩
  have hi_not : i ∉ insert j (Finset.Ioo i j) := by
    simp [hij.ne]
  have hj_not : j ∉ Finset.Ioo i j := by
    simp
  rw [hIcc, Finset.sum_insert hi_not, Finset.sum_insert hj_not, entry_diag A i, entry_diag B j,
    one_mul, mul_one]
  ring

/-- Package an integer upper-unitriangular matrix as an element of `U(n, ℤ)`. -/
noncomputable def ofMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.IsUpperUnitriangular) :
    upperUnitriangularGroup (Fin n) ℤ :=
  ⟨hM.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM⟩

@[simp]
theorem entry_ofMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.IsUpperUnitriangular)
    (i j : Fin n) : entry (ofMatrix M hM) i j = M i j := by
  simp [ofMatrix, entry]

/-- The nonnegative submonoid `U(n, ℕ)` of `U(n, ℤ)`. -/
def unipotentNatMonoid (n : ℕ) : Submonoid (upperUnitriangularGroup (Fin n) ℤ) where
  carrier := {A | ∀ i j : Fin n, 0 ≤ entry A i j}
  one_mem' := by
    intro i j
    simp only [entry_one]
    split_ifs <;> omega
  mul_mem' := by
    intro A B hA hB i j
    rw [entry_mul]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

@[simp]
theorem mem_unipotentNatMonoid {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ unipotentNatMonoid n ↔ ∀ i j : Fin n, 0 ≤ entry A i j := Iff.rfl

/-- Membership in `U(n, ℕ)` only requires nonnegativity strictly above the diagonal. -/
theorem mem_unipotentNatMonoid_iff_lt {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ unipotentNatMonoid n ↔ ∀ i j : Fin n, i < j → 0 ≤ entry A i j := by
  rw [mem_unipotentNatMonoid]
  constructor
  · intro h i j _; exact h i j
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h i j hij
    · rw [entry_diag]; omega
    · rw [entry_of_gt A hji]

/-- The nonnegative submonoid `G(ℕ) = G ∩ U(n, ℕ)` associated to a subgroup `G ≤ U(n, ℤ)`. -/
def natPoints {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)) :
    Submonoid (upperUnitriangularGroup (Fin n) ℤ) :=
  G.toSubmonoid ⊓ unipotentNatMonoid n

@[simp]
theorem mem_natPoints {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ natPoints G ↔ A ∈ G ∧ A ∈ unipotentNatMonoid n := Iff.rfl

@[simp]
theorem natPoints_top (n : ℕ) :
    natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin n) ℤ)) = unipotentNatMonoid n := by
  ext A
  simp

/-- The integer points `G_ℤ ≤ U(n, ℤ)` of a complex subgroup `G ≤ U(n, ℂ)`. -/
def intPoints {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℂ)) :
    Subgroup (upperUnitriangularGroup (Fin n) ℤ) :=
  G.comap (UpperUnitriangularGroup.map (Int.castRingHom ℂ))

@[simp]
theorem mem_intPoints {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℂ)}
    {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ intPoints G ↔ UpperUnitriangularGroup.map (Int.castRingHom ℂ) A ∈ G := Iff.rfl

/-- For `A, B ∈ U(n, ℕ)` and `i < j`, `(A * B)_{i,j} ≥ A_{i,j} + B_{i,j}`. -/
theorem entry_mul_ge_add {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hB : B ∈ unipotentNatMonoid n) {i j : Fin n} (hij : i < j) :
    entry A i j + entry B i j ≤ entry (A * B) i j := by
  rw [entry_mul_upper A B hij]
  have hsum : 0 ≤ ∑ k ∈ Finset.Ioo i j, entry A i k * entry B k j :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)
  linarith

/-- Sum of strictly upper-triangular entries (clipped to `ℕ`) of an element of `U(n, ℤ)`. -/
def weight {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then (entry A i j).toNat else 0

theorem weight_def {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ) :
    weight A = ∑ i : Fin n, ∑ j : Fin n, if i < j then (entry A i j).toNat else 0 := by rfl

@[simp]
theorem weight_one (n : ℕ) : weight (1 : upperUnitriangularGroup (Fin n) ℤ) = 0 := by
  simp only [weight_def, entry_one]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact absurd h2 h1.ne
  · rfl
  · rfl

/-- Weight is superadditive on `U(n, ℕ)`: `weight A + weight B ≤ weight (A * B)`. -/
theorem weight_mul_ge {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hB : B ∈ unipotentNatMonoid n) :
    weight A + weight B ≤ weight (A * B) := by
  simp only [weight_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hij
  · have hge := entry_mul_ge_add hA hB hij
    have hAi := hA i j
    have hBi := hB i j
    omega
  · simp

/-- An element of `U(n, ℕ)` has weight `0` if and only if it is the identity matrix. -/
theorem weight_eq_zero_iff {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) : weight A = 0 ↔ A = 1 := by
  constructor
  · intro h
    apply ext_entry
    intro i j hij
    simp only [weight_def, Finset.sum_eq_zero_iff] at h
    have hij0 := h i (Finset.mem_univ i) j (Finset.mem_univ j)
    simp only [hij, ↓reduceIte] at hij0
    have hnn := hA i j
    simp only [entry_one, hij.ne, ↓reduceIte]
    omega
  · rintro rfl
    exact weight_one n

/-- An element of `U(n, ℕ)` has positive weight if and only if it is non-identity. -/
theorem weight_pos_iff {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) : 0 < weight A ↔ A ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, weight_eq_zero_iff hA]

/-- In `U(n, ℕ)`, `A * B = 1` if and only if `A = 1` and `B = 1`. -/
theorem mul_eq_one_iff {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hB : B ∈ unipotentNatMonoid n) :
    A * B = 1 ↔ A = 1 ∧ B = 1 := by
  constructor
  · intro h
    have hw := weight_mul_ge hA hB
    rw [h, weight_one] at hw
    have hwA : weight A = 0 := by omega
    have hwB : weight B = 0 := by omega
    exact ⟨(weight_eq_zero_iff hA).mp hwA, (weight_eq_zero_iff hB).mp hwB⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Right multiplication by a non-identity element of `U(n, ℕ)` strictly increases weight. -/
theorem weight_lt_weight_mul_right {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hB : B ∈ unipotentNatMonoid n) (hB1 : B ≠ 1) :
    weight A < weight (A * B) := by
  have hpos := (weight_pos_iff hB).mpr hB1
  have hge := weight_mul_ge hA hB
  omega

/-- Left multiplication by a non-identity element of `U(n, ℕ)` strictly increases weight. -/
theorem weight_lt_weight_mul_left {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hB : B ∈ unipotentNatMonoid n) (hA1 : A ≠ 1) :
    weight B < weight (A * B) := by
  have hpos := (weight_pos_iff hA).mpr hA1
  have hge := weight_mul_ge hA hB
  omega

/-- Powers of a non-identity element `A ∈ U(n, ℕ)` satisfy `k ≤ weight (A ^ k)`. -/
theorem pow_weight_ge {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hA1 : A ≠ 1) (k : ℕ) : k ≤ weight (A ^ k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hAm : A ^ m ∈ unipotentNatMonoid n := pow_mem hA m
    have hlt := weight_lt_weight_mul_right hAm hA hA1
    omega

/-- Any single strictly upper-triangular entry of `A ∈ U(n, ℕ)` is bounded by `weight A`. -/
theorem entry_toNat_le_weight {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ) {i j : Fin n}
    (hij : i < j) : (entry A i j).toNat ≤ weight A := by
  rw [weight_def]
  have h1 : (entry A i j).toNat ≤ ∑ j' : Fin n, if i < j' then (entry A i j').toNat else 0 := by
    have hmem : j ∈ Finset.univ := Finset.mem_univ j
    have hle := Finset.single_le_sum (f := fun j' : Fin n ↦
      if i < j' then (entry A i j').toNat else 0) (fun _ _ ↦ Nat.zero_le _) hmem
    simpa [hij] using hle
  exact h1.trans (Finset.single_le_sum
    (f := fun i' : Fin n ↦ ∑ j' : Fin n, if i' < j' then (entry A i' j').toNat else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

/-- Only finitely many elements of `U(n, ℕ)` have weight at most `W`. -/
theorem finite_weight_le (n W : ℕ) :
    {A : upperUnitriangularGroup (Fin n) ℤ | A ∈ unipotentNatMonoid n ∧ weight A ≤ W}.Finite := by
  let f : upperUnitriangularGroup (Fin n) ℤ → Fin n → Fin n → Fin (W + 1) :=
    fun A i j ↦ ⟨min (entry A i j).toNat W, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  intro A hA B hB hEq
  apply ext_entry
  intro i j hij
  have hAij : (entry A i j).toNat ≤ W := (entry_toNat_le_weight A hij).trans hA.2
  have hBij : (entry B i j).toNat ≤ W := (entry_toNat_le_weight B hij).trans hB.2
  have hval := congrArg (fun g ↦ (g i j).1) hEq
  simp only [f, Nat.min_eq_left hAij, Nat.min_eq_left hBij] at hval
  have hAnn := hA.1 i j
  have hBnn := hB.1 i j
  omega

/-- Entrywise partial order `A ≤_e B` on `U(n, ℤ)`. -/
def entrywiseLE {n : ℕ} (A B : upperUnitriangularGroup (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, entry A i j ≤ entry B i j

theorem entrywiseLE_def {n : ℕ} (A B : upperUnitriangularGroup (Fin n) ℤ) :
    entrywiseLE A B ↔ ∀ i j : Fin n, entry A i j ≤ entry B i j := Iff.rfl

theorem entrywiseLE_refl {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ) : entrywiseLE A A :=
  fun _ _ ↦ le_rfl

theorem entrywiseLE_trans {n : ℕ} {A B C : upperUnitriangularGroup (Fin n) ℤ}
    (h1 : entrywiseLE A B) (h2 : entrywiseLE B C) : entrywiseLE A C :=
  fun i j ↦ (h1 i j).trans (h2 i j)

theorem entrywiseLE_antisymm {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (h1 : entrywiseLE A B) (h2 : entrywiseLE B A) : A = B :=
  ext_entry fun i j _ ↦ le_antisymm (h1 i j) (h2 i j)

/-- For `A, B ∈ U(n, ℕ)`, `A ≤_e A * B`. -/
theorem entrywiseLE_mul_right {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hB : B ∈ unipotentNatMonoid n) :
    entrywiseLE A (A * B) := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hge := entry_mul_ge_add hA hB hij
    have hBnn := hB i j
    linarith
  · simp
  · rw [entry_of_gt A hji, entry_of_gt (A * B) hji]

/-- For `A, B ∈ U(n, ℕ)`, `B ≤_e A * B`. -/
theorem entrywiseLE_mul_left {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hB : B ∈ unipotentNatMonoid n) :
    entrywiseLE B (A * B) := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hge := entry_mul_ge_add hA hB hij
    have hAnn := hA i j
    linarith
  · simp
  · rw [entry_of_gt B hji, entry_of_gt (A * B) hji]

/-- On `U(n, ℕ)`, `A ≤_e B` implies `weight A ≤ weight B`. -/
theorem weight_le_of_entrywiseLE {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (hB : B ∈ unipotentNatMonoid n) (h : entrywiseLE A B) :
    weight A ≤ weight B := by
  simp only [weight_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hij
  · have hle := h i j
    have hAnn := hA i j
    have hBnn := hB i j
    omega
  · rfl

/-- Only finitely many elements of `U(n, ℕ)` lie entrywise below a fixed `B ∈ U(n, ℕ)`. -/
theorem finite_entrywiseLE {n : ℕ} {B : upperUnitriangularGroup (Fin n) ℤ}
    (hB : B ∈ unipotentNatMonoid n) :
    {A : upperUnitriangularGroup (Fin n) ℤ |
      A ∈ unipotentNatMonoid n ∧ entrywiseLE A B}.Finite := by
  refine (finite_weight_le n (weight B)).subset ?_
  rintro A ⟨hA, hAB⟩
  exact ⟨hA, weight_le_of_entrywiseLE hA hB hAB⟩

/-- Punctured set `X* := X \ {1}` of non-identity elements. -/
def starSet {n : ℕ} (X : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  X \ {1}

@[simp]
theorem mem_starSet {n : ℕ} {X : Set (upperUnitriangularGroup (Fin n) ℤ)}
    {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ starSet X ↔ A ∈ X ∧ A ≠ 1 := Iff.rfl

theorem starSet_subset {n : ℕ} (X : Set (upperUnitriangularGroup (Fin n) ℤ)) :
    starSet X ⊆ X := Set.sdiff_subset

/-- Multiplying a non-identity element of `S ≤ U(n, ℕ)` on the right stays in `S*`. -/
theorem mul_mem_starSet_right {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ starSet (S : Set _)) (hB : B ∈ S) : A * B ∈ starSet (S : Set _) := by
  refine ⟨S.mul_mem hA.1 hB, fun hEq ↦ hA.2 ?_⟩
  exact ((mul_eq_one_iff (hS hA.1) (hS hB)).mp hEq).1

/-- Multiplying a non-identity element of `S ≤ U(n, ℕ)` on the left stays in `S*`. -/
theorem mul_mem_starSet_left {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ S) (hB : B ∈ starSet (S : Set _)) : A * B ∈ starSet (S : Set _) := by
  refine ⟨S.mul_mem hA hB.1, fun hEq ↦ hB.2 ?_⟩
  exact ((mul_eq_one_iff (hS hA) (hS hB.1)).mp hEq).2

/-- The elementary upper-unitriangular matrix `E_{i,j}` with `1` at `(i, j)` (`i < j`). -/
noncomputable def elemMatrix {n : ℕ} (i j : Fin n) (hij : i < j) :
    upperUnitriangularGroup (Fin n) ℤ :=
  ofMatrix (Matrix.of fun r s ↦ if r = s then 1 else if r = i ∧ s = j then 1 else 0) (by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨?_, fun r ↦ by simp⟩
    intro r s hsr
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · exact absurd h1 hsr.ne'
    · rcases h2 with ⟨rfl, rfl⟩
      exact absurd (lt_trans hij hsr) (lt_irrefl _)
    · rfl)

/-- Entry formula for the elementary matrix `E_{i,j}`. -/
theorem entry_elemMatrix {n : ℕ} (i j : Fin n) (hij : i < j) (r s : Fin n) :
    entry (elemMatrix i j hij) r s = if r = s then 1 else if r = i ∧ s = j then 1 else 0 := by
  simp [elemMatrix]

theorem elemMatrix_mem_unipotentNatMonoid {n : ℕ} (i j : Fin n) (hij : i < j) :
    elemMatrix i j hij ∈ unipotentNatMonoid n := by
  intro r s
  rw [entry_elemMatrix]
  split_ifs <;> omega

theorem elemMatrix_ne_one {n : ℕ} (i j : Fin n) (hij : i < j) :
    elemMatrix i j hij ≠ 1 := by
  intro h
  have h1 := congrArg (fun M ↦ entry M i j) h
  simp only [entry_elemMatrix, entry_one, hij.ne, ↓reduceIte, and_self] at h1
  omega

theorem weight_elemMatrix {n : ℕ} (i j : Fin n) (hij : i < j) :
    weight (elemMatrix i j hij) = 1 := by
  rw [weight_def]
  have hinner : ∀ r : Fin n,
      (∑ s : Fin n, if r < s then (entry (elemMatrix i j hij) r s).toNat else 0) =
      if r = i then 1 else 0 := by
    intro r
    split_ifs with hr
    · subst hr
      rw [Finset.sum_eq_single j]
      · simp [entry_elemMatrix, hij, hij.ne]
      · intro s _ hsj
        split_ifs with hrs
        · simp [entry_elemMatrix, hrs.ne, hsj]
        · rfl
      · intro h; exact absurd (Finset.mem_univ j) h
    · refine Finset.sum_eq_zero fun s _ ↦ ?_
      split_ifs with hrs
      · simp [entry_elemMatrix, hrs.ne, hr]
      · rfl
  simp [hinner]

/-- The set `{E_{i,j} : 1 ≤ i < j ≤ n}` of all elementary matrices in `U(n, ℕ)`. -/
def elemMatrixSet (n : ℕ) : Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {A | ∃ i j : Fin n, ∃ hij : i < j, A = elemMatrix i j hij}

theorem mem_elemMatrixSet {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ elemMatrixSet n ↔ ∃ i j : Fin n, ∃ hij : i < j, A = elemMatrix i j hij := Iff.rfl

private theorem elemMatrix_mul_entry {n : ℕ} (B : upperUnitriangularGroup (Fin n) ℤ)
    {p q : Fin n} (hpq : p < q) (hzero : ∀ s : Fin n, q < s → entry B q s = 0) (r s : Fin n) :
    entry (elemMatrix p q hpq * B) r s =
      entry B r s + if r = p ∧ s = q then 1 else 0 := by
  rw [entry_mul]
  have hterm : ∀ t : Fin n, entry (elemMatrix p q hpq) r t * entry B t s =
      (if t = r then entry B r s else 0) +
      (if r = p ∧ t = q then entry B q s else 0) := by
    intro t
    rw [entry_elemMatrix]
    by_cases hrt : r = t
    · subst hrt
      by_cases hp : r = p ∧ r = q
      · exact absurd (hp.1.symm.trans hp.2) hpq.ne
      · simp [hp]
    · by_cases hp : r = p ∧ t = q
      · rcases hp with ⟨rfl, rfl⟩
        simp [hrt, Ne.symm hrt]
      · simp [hrt, Ne.symm hrt, hp]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ r]
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  by_cases hrp : r = p
  · subst hrp
    simp only [true_and, Finset.sum_ite_eq' Finset.univ q, Finset.mem_univ, ↓reduceIte]
    rcases lt_trichotomy s q with hsq | rfl | hqs
    · simp [entry_of_gt B hsq, hsq.ne]
    · simp
    · simp [hzero s hqs, hqs.ne']
  · simp [hrp]

private theorem mem_closure_elemMatrixSet_of_rows {n : ℕ} :
    ∀ (k : ℕ) (A : upperUnitriangularGroup (Fin n) ℤ),
      A ∈ unipotentNatMonoid n →
      (∀ i j : Fin n, i < j → k ≤ i.1 → entry A i j = 0) →
      A ∈ Submonoid.closure (elemMatrixSet n) := by
  intro k
  induction k with
  | zero =>
    intro A _ hzero
    have h1 : A = 1 := ext_entry fun i j hij ↦ by
      simp [hzero i j hij (Nat.zero_le _), hij.ne]
    rw [h1]
    exact one_mem _
  | succ k ih =>
    have hrow : ∀ (m : ℕ) (A : upperUnitriangularGroup (Fin n) ℤ),
        A ∈ unipotentNatMonoid n →
        (∀ i j : Fin n, i < j → k + 1 ≤ i.1 → entry A i j = 0) →
        (∑ j : Fin n, if hk : k < j.1 then
          (entry A ⟨k, lt_trans hk j.2⟩ j).toNat else 0) = m →
        A ∈ Submonoid.closure (elemMatrixSet n) := by
      intro m
      induction m with
      | zero =>
        intro A hA hhi hsum
        refine ih A hA fun i j hij hki ↦ ?_
        rcases eq_or_lt_of_le hki with hEq | hlt
        · have hkj : k < j.1 := hEq ▸ hij
          simp only [Finset.sum_eq_zero_iff] at hsum
          have hj := hsum j (Finset.mem_univ j)
          simp only [hkj, ↓reduceDIte] at hj
          have hi_eq : (⟨k, lt_trans hkj j.2⟩ : Fin n) = i := Fin.ext hEq
          rw [hi_eq] at hj
          have hnn := hA i j
          omega
        · exact hhi i j hij hlt
      | succ m ihm =>
        intro A hA hhi hsum
        have hex : ∃ j : Fin n, ∃ hk : k < j.1, 0 < entry A ⟨k, lt_trans hk j.2⟩ j := by
          by_contra hno
          push Not at hno
          have h0 : (∑ j : Fin n, if hk : k < j.1 then
              (entry A ⟨k, lt_trans hk j.2⟩ j).toNat else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hk
            · have hle := hno j hk
              omega
            · rfl
          omega
        rcases hex with ⟨j, hkj, hpos⟩
        let p : Fin n := ⟨k, lt_trans hkj j.2⟩
        have hpj : p < j := hkj
        have hpos' : 0 < entry A p j := hpos
        let M : Matrix (Fin n) (Fin n) ℤ :=
          Matrix.of fun r s ↦ entry A r s - if r = p ∧ s = j then 1 else 0
        have hM : M.IsUpperUnitriangular := by
          rw [Matrix.isUpperUnitriangular_def]
          refine ⟨?_, fun r ↦ ?_⟩
          · intro r s hsr
            simp only [M, Matrix.of_apply]
            have h0 : entry A r s = 0 := entry_of_gt A hsr
            rw [h0]
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩
              exact absurd (lt_trans hpj hsr) (lt_irrefl _)
            · omega
          · simp only [M, Matrix.of_apply, entry_diag]
            split_ifs with h
            · exact absurd (h.1.symm.trans h.2) hpj.ne
            · omega
        let B := ofMatrix M hM
        have hB_entry : ∀ r s : Fin n,
            entry B r s = entry A r s - if r = p ∧ s = j then 1 else 0 := fun r s ↦ by
          simp [B, M]
        have hB : B ∈ unipotentNatMonoid n := by
          intro r s
          rw [hB_entry]
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; omega
          · have := hA r s; omega
        have hBhi : ∀ i' j' : Fin n, i' < j' → k + 1 ≤ i'.1 → entry B i' j' = 0 := by
          intro i' j' hij' hki'
          rw [hB_entry, hhi i' j' hij' hki']
          split_ifs with h
          · exfalso
            have : i'.1 = k := congrArg Fin.val h.1
            omega
          · rfl
        have hmul : elemMatrix p j hpj * B = A := by
          apply ext_entry
          intro r s _
          rw [elemMatrix_mul_entry B hpj (fun s' hjs' ↦ hBhi j s' hjs' hkj), hB_entry]
          omega
        have hBsum : (∑ j' : Fin n, if hk : k < j'.1 then
            (entry B ⟨k, lt_trans hk j'.2⟩ j').toNat else 0) = m := by
          have hstep : (∑ j' : Fin n, if hk : k < j'.1 then
              (entry B ⟨k, lt_trans hk j'.2⟩ j').toNat else 0) + 1 =
              (∑ j' : Fin n, if hk : k < j'.1 then
              (entry A ⟨k, lt_trans hk j'.2⟩ j').toNat else 0) := by
            have h1 : (1 : ℕ) = ∑ j' : Fin n, if j' = j then 1 else 0 := by simp
            rw [h1, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            by_cases hjj' : j' = j
            · subst hjj'
              simp only [hkj, ↓reduceDIte, ↓reduceIte]
              change (entry B p j').toNat + 1 = (entry A p j').toNat
              rw [hB_entry]
              simp only [and_self, ↓reduceIte]
              omega
            · simp only [hjj', ↓reduceIte, add_zero]
              split_ifs with hk
              · rw [hB_entry]
                simp [hjj']
              · rfl
          omega
        rw [← hmul]
        exact mul_mem (Submonoid.subset_closure ⟨p, j, hpj, rfl⟩) (ihm B hB hBhi hBsum)
    intro A hA hhi
    exact hrow _ A hA hhi rfl

/-- The elementary matrices `{E_{i,j} : i < j}` generate `U(n, ℕ)`. -/
theorem closure_elemMatrixSet (n : ℕ) :
    Submonoid.closure (elemMatrixSet n) = unipotentNatMonoid n := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro A ⟨i, j, hij, rfl⟩
    exact elemMatrix_mem_unipotentNatMonoid i j hij
  · intro A hA
    exact mem_closure_elemMatrixSet_of_rows n A hA fun i _ _ hni ↦ absurd i.2 (not_lt.mpr hni)

/-- Proposition `P:mgforUn`: `{E_{i,j} : 1 ≤ i < j ≤ n}` is the unique minimal generating set
for `U(n, ℕ)`. -/
theorem unique_min_gen_unipotentNatMonoid (n : ℕ) :
    Submonoid.closure (elemMatrixSet n) = unipotentNatMonoid n ∧
      ∀ E : Set (upperUnitriangularGroup (Fin n) ℤ),
        Submonoid.closure E = unipotentNatMonoid n → elemMatrixSet n ⊆ E := by
  refine ⟨closure_elemMatrixSet n, fun E hE A hA ↦ ?_⟩
  rcases hA with ⟨i, j, hij, rfl⟩
  have hmem : elemMatrix i j hij ∈ Submonoid.closure E :=
    hE.symm ▸ elemMatrix_mem_unipotentNatMonoid i j hij
  have hrec : ∀ X ∈ Submonoid.closure E, weight X = 1 → X ∈ E := by
    intro X hX
    refine Submonoid.closure_induction (motive := fun Y _ ↦ weight Y = 1 → Y ∈ E)
      (fun y hy _ ↦ hy) (fun h0 ↦ by rw [weight_one] at h0; omega) ?_ hX
    intro x y hx hy ihx ihy hxy
    have hxU : x ∈ unipotentNatMonoid n := hE ▸ hx
    have hyU : y ∈ unipotentNatMonoid n := hE ▸ hy
    have hge := weight_mul_ge hxU hyU
    by_cases hx1 : x = 1
    · subst hx1; rw [one_mul] at hxy ⊢; exact ihy hxy
    · by_cases hy1 : y = 1
      · subst hy1; rw [mul_one] at hxy ⊢; exact ihx hxy
      · have hpx := (weight_pos_iff hxU).mpr hx1
        have hpy := (weight_pos_iff hyU).mpr hy1
        omega
  exact hrec (elemMatrix i j hij) hmem (weight_elemMatrix i j hij)

/-- `U(n, ℕ)` is finitely generated. -/
theorem fg_unipotentNatMonoid (n : ℕ) : (unipotentNatMonoid n).FG := by
  rw [Submonoid.fg_iff]
  refine ⟨elemMatrixSet n, closure_elemMatrixSet n, ?_⟩
  refine (finite_weight_le n 1).subset ?_
  rintro A ⟨i, j, hij, rfl⟩
  exact ⟨elemMatrix_mem_unipotentNatMonoid i j hij, (weight_elemMatrix i j hij).le⟩

/-- Squaring is injective on `U(n, ℤ)`: if `A ^ 2 = B ^ 2`, then `A = B`. -/
theorem sq_injective (n : ℕ) :
    Function.Injective (fun A : upperUnitriangularGroup (Fin n) ℤ ↦ A ^ 2) := by
  intro A B hEq
  have hdiag : ∀ d : ℕ, ∀ i j : Fin n, i < j → j.1 - i.1 ≤ d → entry A i j = entry B i j := by
    intro d
    induction d with
    | zero =>
      intro i j hij hle
      exact absurd hle (by omega)
    | succ d ih =>
      intro i j hij hle
      have hsq : entry (A * A) i j = entry (B * B) i j := by
        simpa only [sq] using congrArg (fun M ↦ entry M i j) hEq
      rw [entry_mul_upper A A hij, entry_mul_upper B B hij] at hsq
      have hsum : ∑ k ∈ Finset.Ioo i j, entry A i k * entry A k j =
          ∑ k ∈ Finset.Ioo i j, entry B i k * entry B k j := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ioo] at hk
        have h1 : entry A i k = entry B i k := ih i k hk.1 (by have := hk.2; omega)
        have h2 : entry A k j = entry B k j := ih k j hk.2 (by have := hk.1; omega)
        rw [h1, h2]
      linarith
  exact ext_entry fun i j hij ↦ hdiag n i j hij (by omega)

end Papers.arxiv_2407_06319
