module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Carolina Haase, Stefan
   Hoffmann, Mikhail Volkov, "Winning Strategies for the Synchronization Game on Subclasses of
   Finite Automata", arXiv:2409.06971, https://arxiv.org/abs/2409.06971, DOI:
   https://doi.org/10.4204/EPTCS.407.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Data.Matrix.Mul
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_06971.DSDecomp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subsemigroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-! # Pseudovarieties of Finite Semigroups and the Brandt Semigroup `B₂`

This module formalizes the semigroup pseudovariety theory of Section 4.2 of Fernau, Haase,
Hoffmann, and Volkov, *Winning Strategies for the Synchronization Game on Subclasses of Finite
Automata* (`arXiv:2409.06971`, DOI `10.4204/EPTCS.407.6`).

## Main definitions

* `IsPseudovariety`: a class of finite semigroups closed under isomorphism, subsemigroups,
  surjective homomorphic images, and finite direct products.
* `brandtE00`, `brandtE01`, `brandtE10`, `brandtE11`, `brandtZero`: the five `2 × 2` matrix
  elements of the Brandt semigroup `B₂` inside `Matrix (Fin 2) (Fin 2) ℕ`.
* `brandtB2`, `brandtB2One`: the 5-element Brandt semigroup `B₂` and the 6-element monoid `B₂¹`
  obtained by adjoining the `2 × 2` identity matrix.

## Main results

* `isPseudovariety_isDS`: `DS` is a pseudovariety of finite semigroups (Section 4.2).
* `card_brandtB2`, `card_brandtB2One`, `not_isDS_brandtB2`, `not_isDS_brandtB2One`: exact
  cardinalities and non-membership of `B₂` and `B₂¹` in `DS`.
* `brandtB2_mem_of_not_subset_isDS` ([Almeida 1994, Exercise 8.1.6]; [Margolis 1981, Theorem 3]):
  every pseudovariety of finite semigroups not contained in `DS` contains an isomorphic copy of
  the Brandt semigroup `B₂`.
-/

public section

namespace Papers.arxiv_2409_06971

universe u

/-! ### Pseudovarieties and Closure of `DS` -/

section Pseudovariety

/-- A pseudovariety of finite semigroups (in universe `u`) is a class of finite semigroups closed
under isomorphism, subsemigroups, surjective homomorphic images, and finite direct products. -/
structure IsPseudovariety (P : ∀ (S : Type u) [Semigroup S], Prop) : Prop where
  /-- Closure under semigroup isomorphism. -/
  of_mulEquiv : ∀ {S T : Type u} [Semigroup S] [Semigroup T] [Finite S],
    P S → (S ≃* T) → P T
  /-- Closure under taking subsemigroups. -/
  subsemigroup : ∀ {S : Type u} [Semigroup S] [Finite S],
    P S → ∀ (T : Subsemigroup S), P T
  /-- Closure under taking surjective homomorphic images. -/
  quotient : ∀ {S T : Type u} [Semigroup S] [Semigroup T] [Finite S] [Finite T],
    P S → ∀ (f : S →ₙ* T), Function.Surjective f → P T
  /-- Closure under finite direct products. -/
  pi : ∀ {ι : Type u} [Finite ι] (F : ι → Type u) [∀ i, Semigroup (F i)] [∀ i, Finite (F i)],
    (∀ i, P (F i)) → P (∀ i, F i)

private theorem isDS_of_mulHom_surjective {S T : Type*} [Semigroup S] [Semigroup T]
    [Finite S] [Finite T] (hS : IsDS S) (f : S →ₙ* T) (hf : Function.Surjective f) :
    IsDS T := by
  rw [isDS_iff_pseudoidentity] at hS ⊢
  intro u v
  obtain ⟨x, rfl⟩ := hf u
  obtain ⟨y, rfl⟩ := hf v
  have h := congrArg f (hS x y)
  simpa only [map_idempotentPow, map_mul] using h

private theorem isDS_subsemigroup {S : Type*} [Semigroup S] [Finite S]
    (hS : IsDS S) (T : Subsemigroup S) : IsDS T := by
  rw [isDS_iff_pseudoidentity] at hS ⊢
  intro x y
  let ι : T →ₙ* S := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  apply Subtype.ext
  have h := hS x.1 y.1
  have hmap : ∀ z : T, (idempotentPow z).1 = idempotentPow z.1 :=
    fun z ↦ map_idempotentPow ι z
  have hmul : ∀ a b : T, (a * b).1 = a.1 * b.1 := fun _ _ ↦ rfl
  simpa only [hmap, hmul] using h

private theorem isDS_pi {ι : Type*} [Finite ι] (F : ι → Type*) [∀ i, Semigroup (F i)]
    [∀ i, Finite (F i)] (hF : ∀ i, IsDS (F i)) : IsDS (∀ i, F i) := by
  have : Finite (∀ i, F i) := inferInstance
  rw [isDS_iff_pseudoidentity]
  intro x y
  funext i
  let eval : (∀ j, F j) →ₙ* F i := ⟨fun g ↦ g i, fun _ _ ↦ rfl⟩
  have h := (isDS_iff_pseudoidentity.mp (hF i)) (x i) (y i)
  have hmap : ∀ z : ∀ j, F j, (idempotentPow z) i = idempotentPow (z i) :=
    fun z ↦ map_idempotentPow eval z
  simpa only [hmap, Pi.mul_apply] using h

/-- `DS` is a pseudovariety of finite semigroups (Section 4.2). -/
theorem isPseudovariety_isDS : IsPseudovariety (fun (S : Type u) _ ↦ IsDS S) where
  of_mulEquiv hS e := by
    have : Finite _ := Finite.of_equiv _ e.toEquiv
    exact isDS_of_mulHom_surjective hS e.toMulHom e.surjective
  subsemigroup hS T := isDS_subsemigroup hS T
  quotient hS f hf := isDS_of_mulHom_surjective hS f hf
  pi := fun F _ _ hF ↦ isDS_pi F hF

/-- Every pseudovariety is closed under binary direct products `S × T`. -/
theorem IsPseudovariety.prod {P : ∀ (S : Type u) [Semigroup S], Prop} (hP : IsPseudovariety P)
    {S T : Type u} [Semigroup S] [Semigroup T] [Finite S] [Finite T]
    (hS : P S) (hT : P T) : P (S × T) := by
  let F : ULift.{u} Bool → Type u := fun b ↦ if b.down then S else T
  let instSemi : ∀ b : ULift.{u} Bool, Semigroup (F b) := fun b ↦
    match b with
    | ⟨true⟩ => ‹Semigroup S›
    | ⟨false⟩ => ‹Semigroup T›
  let instFin : ∀ b : ULift.{u} Bool, Finite (F b) := fun b ↦
    match b with
    | ⟨true⟩ => ‹Finite S›
    | ⟨false⟩ => ‹Finite T›
  have hFinIdx : Finite (ULift.{u} Bool) := Finite.of_equiv Bool Equiv.ulift.symm
  have hPi : P (∀ b : ULift.{u} Bool, F b) := by
    refine @IsPseudovariety.pi P hP (ULift.{u} Bool) hFinIdx F instSemi instFin ?_
    rintro ⟨b⟩
    cases b
    · exact hT
    · exact hS
  let e : (∀ b : ULift.{u} Bool, F b) ≃* (S × T) :=
    { toFun := fun g ↦ (g ⟨true⟩, g ⟨false⟩)
      invFun := fun p b ↦
        match b with
        | ⟨true⟩ => p.1
        | ⟨false⟩ => p.2
      left_inv := fun g ↦ by
        funext ⟨b⟩
        cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact @IsPseudovariety.of_mulEquiv P hP (∀ b : ULift.{u} Bool, F b) (S × T)
    (@Pi.semigroup (ULift.{u} Bool) F instSemi) _
    (@Pi.finite (ULift.{u} Bool) F hFinIdx instFin) hPi e

end Pseudovariety

/-! ### The 5-Element Brandt Semigroup `B₂` and Monoid `B₂¹` -/

section BrandtSemigroup

/-- Matrix unit `E₀₀ = [[1, 0], [0, 0]]` in `Matrix (Fin 2) (Fin 2) ℕ`. -/
def brandtE00 : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Matrix unit `E₀₁ = [[0, 1], [0, 0]]` in `Matrix (Fin 2) (Fin 2) ℕ`. -/
def brandtE01 : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Matrix unit `E₁₀ = [[0, 0], [1, 0]]` in `Matrix (Fin 2) (Fin 2) ℕ`. -/
def brandtE10 : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Matrix unit `E₁₁ = [[0, 0], [0, 1]]` in `Matrix (Fin 2) (Fin 2) ℕ`. -/
def brandtE11 : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Zero matrix `0 = [[0, 0], [0, 0]]` in `Matrix (Fin 2) (Fin 2) ℕ`. -/
def brandtZero : Matrix (Fin 2) (Fin 2) ℕ := 0

/-- Identity matrix `I₂ = [[1, 0], [0, 1]]` in `Matrix (Fin 2) (Fin 2) ℕ`. -/
def brandtOne : Matrix (Fin 2) (Fin 2) ℕ := 1

/-- Entry characterization of `brandtE00`. -/
@[simp]
theorem brandtE00_apply (i j : Fin 2) :
    brandtE00 i j = if i = 0 ∧ j = 0 then 1 else 0 := by rfl

/-- Entry characterization of `brandtE01`. -/
@[simp]
theorem brandtE01_apply (i j : Fin 2) :
    brandtE01 i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Entry characterization of `brandtE10`. -/
@[simp]
theorem brandtE10_apply (i j : Fin 2) :
    brandtE10 i j = if i = 1 ∧ j = 0 then 1 else 0 := by rfl

/-- Entry characterization of `brandtE11`. -/
@[simp]
theorem brandtE11_apply (i j : Fin 2) :
    brandtE11 i j = if i = 1 ∧ j = 1 then 1 else 0 := by rfl

/-- Entry characterization of `brandtZero`. -/
@[simp]
theorem brandtZero_apply (i j : Fin 2) : brandtZero i j = 0 := by rfl

/-- `brandtZero` equals the zero matrix `0`. -/
theorem brandtZero_eq_zero : brandtZero = 0 := by rfl

/-- `brandtOne` equals the identity matrix `1`. -/
theorem brandtOne_eq_one : brandtOne = 1 := by rfl

/-- Entry characterization of `brandtOne`. -/
@[simp]
theorem brandtOne_apply (i j : Fin 2) : brandtOne i j = if i = j then 1 else 0 := by
  simp [brandtOne, Matrix.one_apply]

private theorem brandt_mul_table :
    brandtE00 * brandtE00 = brandtE00 ∧
    brandtE00 * brandtE01 = brandtE01 ∧
    brandtE00 * brandtE10 = brandtZero ∧
    brandtE00 * brandtE11 = brandtZero ∧
    brandtE01 * brandtE00 = brandtZero ∧
    brandtE01 * brandtE01 = brandtZero ∧
    brandtE01 * brandtE10 = brandtE00 ∧
    brandtE01 * brandtE11 = brandtE01 ∧
    brandtE10 * brandtE00 = brandtE10 ∧
    brandtE10 * brandtE01 = brandtE11 ∧
    brandtE10 * brandtE10 = brandtZero ∧
    brandtE10 * brandtE11 = brandtZero ∧
    brandtE11 * brandtE00 = brandtZero ∧
    brandtE11 * brandtE01 = brandtZero ∧
    brandtE11 * brandtE10 = brandtE10 ∧
    brandtE11 * brandtE11 = brandtE11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [brandtE00, brandtE01, brandtE10, brandtE11, brandtZero, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.zero_apply]
      decide

/-- The 5-element Brandt semigroup `B₂` as a subsemigroup of `Matrix (Fin 2) (Fin 2) ℕ`. -/
def brandtB2 : Subsemigroup (Matrix (Fin 2) (Fin 2) ℕ) where
  carrier := {brandtE00, brandtE01, brandtE10, brandtE11, brandtZero}
  mul_mem' := by
    intro a b ha hb
    have ht := brandt_mul_table
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp [ht, brandtZero]

/-- The 6-element monoid `B₂¹` obtained by adjoining the identity matrix `1` to `B₂`. -/
def brandtB2One : Submonoid (Matrix (Fin 2) (Fin 2) ℕ) where
  carrier := {brandtE00, brandtE01, brandtE10, brandtE11, brandtZero, brandtOne}
  one_mem' := by simp [brandtOne]
  mul_mem' := by
    intro a b ha hb
    have ht := brandt_mul_table
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ht, brandtZero, brandtOne]

/-- Membership characterization of `brandtB2One`. -/
theorem mem_brandtB2One_iff {m : Matrix (Fin 2) (Fin 2) ℕ} :
    m ∈ brandtB2One ↔
      m = brandtE00 ∨ m = brandtE01 ∨ m = brandtE10 ∨ m = brandtE11 ∨
        m = brandtZero ∨ m = brandtOne := by
  change m ∈ ({brandtE00, brandtE01, brandtE10, brandtE11, brandtZero, brandtOne} : Set _) ↔ _
  simp

/-- Multiplication table of the six matrices in `brandtB2One`. -/
theorem brandt_mul_table_public :
    brandtE00 * brandtE00 = brandtE00 ∧
    brandtE00 * brandtE01 = brandtE01 ∧
    brandtE00 * brandtE10 = brandtZero ∧
    brandtE00 * brandtE11 = brandtZero ∧
    brandtE01 * brandtE00 = brandtZero ∧
    brandtE01 * brandtE01 = brandtZero ∧
    brandtE01 * brandtE10 = brandtE00 ∧
    brandtE01 * brandtE11 = brandtE01 ∧
    brandtE10 * brandtE00 = brandtE10 ∧
    brandtE10 * brandtE01 = brandtE11 ∧
    brandtE10 * brandtE10 = brandtZero ∧
    brandtE10 * brandtE11 = brandtZero ∧
    brandtE11 * brandtE00 = brandtZero ∧
    brandtE11 * brandtE01 = brandtZero ∧
    brandtE11 * brandtE10 = brandtE10 ∧
    brandtE11 * brandtE11 = brandtE11 :=
  brandt_mul_table

/-- Membership of `brandtE00` in `brandtB2`. -/
theorem brandtE00_mem_brandtB2 : brandtE00 ∈ brandtB2 := by
  change brandtE00 ∈ ({brandtE00, brandtE01, brandtE10, brandtE11, brandtZero} : Set _)
  simp

/-- Membership of `brandtE01` in `brandtB2`. -/
theorem brandtE01_mem_brandtB2 : brandtE01 ∈ brandtB2 := by
  change brandtE01 ∈ ({brandtE00, brandtE01, brandtE10, brandtE11, brandtZero} : Set _)
  simp

/-- Membership of `brandtE10` in `brandtB2`. -/
theorem brandtE10_mem_brandtB2 : brandtE10 ∈ brandtB2 := by
  change brandtE10 ∈ ({brandtE00, brandtE01, brandtE10, brandtE11, brandtZero} : Set _)
  simp

/-- Membership of `brandtE11` in `brandtB2`. -/
theorem brandtE11_mem_brandtB2 : brandtE11 ∈ brandtB2 := by
  change brandtE11 ∈ ({brandtE00, brandtE01, brandtE10, brandtE11, brandtZero} : Set _)
  simp

/-- Membership of `brandtZero` in `brandtB2`. -/
theorem brandtZero_mem_brandtB2 : brandtZero ∈ brandtB2 := by
  change brandtZero ∈ ({brandtE00, brandtE01, brandtE10, brandtE11, brandtZero} : Set _)
  simp

private def brandtB2EquivFin5 : Fin 5 ≃ brandtB2 where
  toFun
    | 0 => ⟨brandtE00, brandtE00_mem_brandtB2⟩
    | 1 => ⟨brandtE01, brandtE01_mem_brandtB2⟩
    | 2 => ⟨brandtE10, brandtE10_mem_brandtB2⟩
    | 3 => ⟨brandtE11, brandtE11_mem_brandtB2⟩
    | 4 => ⟨brandtZero, brandtZero_mem_brandtB2⟩
  invFun x :=
    if x.1 0 0 = 1 then 0
    else if x.1 0 1 = 1 then 1
    else if x.1 1 0 = 1 then 2
    else if x.1 1 1 = 1 then 3
    else 4
  left_inv i := by
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨m, hm⟩
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `brandtB2` is a finite semigroup. -/
theorem finite_brandtB2 : Finite brandtB2 :=
  Finite.of_equiv (Fin 5) brandtB2EquivFin5

/-- The Brandt semigroup `B₂` has exactly 5 elements. -/
theorem card_brandtB2 : Nat.card brandtB2 = 5 := by
  rw [Nat.card_congr brandtB2EquivFin5.symm, Nat.card_fin]

private def brandtB2OneEquivFin6 : Fin 6 ≃ brandtB2One where
  toFun
    | 0 => ⟨brandtE00, by change _ ∈ ({_, _, _, _, _, _} : Set _); simp⟩
    | 1 => ⟨brandtE01, by change _ ∈ ({_, _, _, _, _, _} : Set _); simp⟩
    | 2 => ⟨brandtE10, by change _ ∈ ({_, _, _, _, _, _} : Set _); simp⟩
    | 3 => ⟨brandtE11, by change _ ∈ ({_, _, _, _, _, _} : Set _); simp⟩
    | 4 => ⟨brandtZero, by change _ ∈ ({_, _, _, _, _, _} : Set _); simp⟩
    | 5 => ⟨brandtOne, by change _ ∈ ({_, _, _, _, _, _} : Set _); simp⟩
  invFun x :=
    if x.1 0 0 = 1 ∧ x.1 1 1 = 1 then 5
    else if x.1 0 0 = 1 then 0
    else if x.1 0 1 = 1 then 1
    else if x.1 1 0 = 1 then 2
    else if x.1 1 1 = 1 then 3
    else 4
  left_inv i := by
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨m, hm⟩
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `brandtB2One` is a finite monoid. -/
theorem finite_brandtB2One : Finite brandtB2One :=
  Finite.of_equiv (Fin 6) brandtB2OneEquivFin6

/-- The monoid `B₂¹` has exactly 6 elements. -/
theorem card_brandtB2One : Nat.card brandtB2One = 6 := by
  rw [Nat.card_congr brandtB2OneEquivFin6.symm, Nat.card_fin]

/-- The Brandt semigroup `B₂` does not belong to `DS`. -/
theorem not_isDS_brandtB2 : ¬ IsDS brandtB2 := by
  have : Finite brandtB2 := finite_brandtB2
  rw [isDS_iff_pseudoidentity]
  intro hid
  let x : brandtB2 := ⟨brandtE01, brandtE01_mem_brandtB2⟩
  let y : brandtB2 := ⟨brandtE10, brandtE10_mem_brandtB2⟩
  let e00 : brandtB2 := ⟨brandtE00, brandtE00_mem_brandtB2⟩
  let e11 : brandtB2 := ⟨brandtE11, brandtE11_mem_brandtB2⟩
  let z0 : brandtB2 := ⟨brandtZero, brandtZero_mem_brandtB2⟩
  have ht := brandt_mul_table
  have hxy : x * y = e00 := Subtype.ext ht.2.2.2.2.2.2.1
  have hyx : y * x = e11 := Subtype.ext ht.2.2.2.2.2.2.2.2.2.1
  have he00_id : IsIdempotentElem e00 := Subtype.ext ht.1
  have he11_id : IsIdempotentElem e11 := Subtype.ext ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hz0_id : IsIdempotentElem z0 := Subtype.ext (by
    change brandtZero * brandtZero = brandtZero
    simp [brandtZero])
  have hprod : e00 * e11 * e00 = z0 := Subtype.ext (by
    change brandtE00 * brandtE11 * brandtE00 = brandtZero
    rw [ht.2.2.2.1]
    simp [brandtZero])
  have hspec := hid x y
  rw [hxy, hyx, idempotentPow_eq_of_isIdempotentElem he00_id,
    idempotentPow_eq_of_isIdempotentElem he11_id, hprod,
    idempotentPow_eq_of_isIdempotentElem hz0_id] at hspec
  have hval := congrArg (fun m : brandtB2 ↦ m.1 0 0) hspec
  simp [z0, e00, brandtZero, brandtE00] at hval

/-- The monoid `B₂¹` does not belong to `DS`. -/
theorem not_isDS_brandtB2One : ¬ IsDS brandtB2One := by
  have : Finite brandtB2One := finite_brandtB2One
  intro hDS
  let sub : Subsemigroup brandtB2One :=
    { carrier := {x : brandtB2One | x.1 ∈ brandtB2}
      mul_mem' := fun ha hb ↦ brandtB2.mul_mem ha hb }
  have hsubDS : IsDS sub := isDS_subsemigroup hDS sub
  let e : sub ≃* brandtB2 :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun ⟨m, hm⟩ ↦ ⟨⟨m, by
        rcases hm with rfl | rfl | rfl | rfl | rfl <;>
          (change _ ∈ ({_, _, _, _, _, _} : Set _); simp)⟩, hm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have : Finite brandtB2 := finite_brandtB2
  have : Finite sub := Finite.of_equiv brandtB2 e.symm.toEquiv
  exact not_isDS_brandtB2 (isDS_of_mulHom_surjective hsubDS e.toMulHom e.surjective)

/-- **[Almeida 1994, Exercise 8.1.6] / [Margolis 1981, Theorem 3]** (Section 4.2): every
pseudovariety `P` of finite semigroups that is not contained in `DS` contains an isomorphic copy
of the 5-element Brandt semigroup `B₂` (specifically `ULift.{u} brandtB2`). -/
theorem brandtB2_mem_of_not_subset_isDS {P : ∀ (S : Type u) [Semigroup S], Prop}
    (hP : IsPseudovariety P) {S : Type u} [Semigroup S] [Finite S]
    (hPS : P S) (hnotDS : ¬ IsDS S) :
    P (ULift.{u} brandtB2) := by
  classical
  -- Step 1: Extract two `D`-related idempotents `e, f` in `S` with `¬ GreenJLe e (e * f)`.
  have hex_idem : ∃ e f : S, IsIdempotentElem e ∧ IsIdempotentElem f ∧
      GreenD e f ∧ ¬ GreenJLe e (e * f) := by
    by_contra hno
    push Not at hno
    apply hnotDS
    rw [isDS_iff_pseudoidentity]
    intro x y
    -- Show `S ∈ DS` directly from closure of `D`-classes on idempotents.
    exfalso
    apply hnotDS
    rw [isDS_iff]
    intro a ha b c hab hac
    have hb_reg := isRegularElem_of_greenD ha hab
    have hc_reg := isRegularElem_of_greenD ha hac
    obtain ⟨s, hs⟩ := isRegularElem_iff.mp hb_reg
    obtain ⟨t, ht⟩ := isRegularElem_iff.mp hc_reg
    let e : S := s * b
    let f : S := c * t
    have he : IsIdempotentElem e := by
      change (s * b) * (s * b) = s * b
      rw [mul_assoc, ← mul_assoc b s b, hs]
    have hf : IsIdempotentElem f := by
      change (c * t) * (c * t) = c * t
      rw [← mul_assoc (c * t) c t, ht]
    have heL : GreenL e b := greenL_iff_greenLLe.mpr
      ⟨greenLLe_iff.mpr ⟨s, by simp [e, WithOne.coe_mul]⟩,
       greenLLe_iff.mpr ⟨b, by simp [e, ← WithOne.coe_mul, ← mul_assoc, hs]⟩⟩
    have hfR : GreenR f c := greenR_iff_greenRLe.mpr
      ⟨greenRLe_iff.mpr ⟨t, by simp [f, WithOne.coe_mul]⟩,
       greenRLe_iff.mpr ⟨c, by simp [f, ← WithOne.coe_mul, ht]⟩⟩
    have hae : GreenD a e := greenD_trans hab (greenD_symm (greenD_of_greenL heL))
    have haf : GreenD a f := greenD_trans hac (greenD_symm (greenD_of_greenR hfR))
    have hef_le : GreenJLe e (e * f) := hno e f he hf (greenD_trans (greenD_symm hae) haf)
    have hbcJ : GreenJ e (b * c) := by
      rw [greenJ_iff_greenJLe]
      refine ⟨greenJLe_trans hef_le (greenJLe_iff.mpr ⟨s, t, ?_⟩), ?_⟩
      · simp [e, f, WithOne.coe_mul, mul_assoc]
      · exact greenJLe_trans (greenJLe_mul_left b c)
          (greenJ_iff_greenJLe.mp (greenJ_of_greenD (greenD_symm (greenD_of_greenL heL)))).1
    exact greenD_trans hae (greenJ_iff_greenD.mp hbcJ)
  obtain ⟨e, f, he, hf, hefD, hnot_le⟩ := hex_idem
  have hefJ : GreenJ e f := greenJ_of_greenD hefD
  -- Step 2: Obtain mutually inverse elements `c, d` connecting `e` and `f`.
  obtain ⟨c, hR, hL⟩ := greenD_iff.mp hefD
  obtain ⟨hR1, hR2⟩ := greenR_iff_greenRLe.mp hR
  obtain ⟨u, hu⟩ := greenRLe_iff.mp hR1
  obtain ⟨v, hv⟩ := greenRLe_iff.mp hR2
  obtain ⟨hL1, hL2⟩ := greenL_iff_greenLLe.mp hL
  obtain ⟨x, hx⟩ := greenLLe_iff.mp hL1
  obtain ⟨y, hy⟩ := greenLLe_iff.mp hL2
  have hec : e * c = c := by
    apply WithOne.coe_injective
    calc
      WithOne.coe (e * c) = e * (e * v) := by rw [WithOne.coe_mul, hv]
      _ = WithOne.coe (e * e) * v := by simp only [WithOne.coe_mul, mul_assoc]
      _ = e * v := by rw [he.eq]
      _ = c := hv.symm
  have hcf : c * f = c := by
    apply WithOne.coe_injective
    calc
      WithOne.coe (c * f) = (x * f) * f := by rw [WithOne.coe_mul, hx]
      _ = x * WithOne.coe (f * f) := by simp only [WithOne.coe_mul, mul_assoc]
      _ = x * f := by rw [hf.eq]
      _ = c := hx.symm
  obtain ⟨d, hd⟩ := coe_mul_withOne_exists f u
  have hd_alt : (d : WithOne S) = y * e := by
    calc
      (d : WithOne S) = f * u := hd
      _ = (y * c) * u := by rw [hy]
      _ = y * (c * u) := by rw [mul_assoc]
      _ = y * e := by rw [← hu]
  have hcd : c * d = e := by
    apply WithOne.coe_injective
    calc
      WithOne.coe (c * d) = c * (f * u) := by rw [WithOne.coe_mul, hd]
      _ = WithOne.coe (c * f) * u := by simp only [WithOne.coe_mul, mul_assoc]
      _ = c * u := by rw [hcf]
      _ = e := hu.symm
  have hdc : d * c = f := by
    apply WithOne.coe_injective
    calc
      WithOne.coe (d * c) = (y * e) * c := by rw [WithOne.coe_mul, hd_alt]
      _ = y * WithOne.coe (e * c) := by simp only [WithOne.coe_mul, mul_assoc]
      _ = y * c := by rw [hec]
      _ = f := hy.symm
  have hfd : f * d = d := by
    apply WithOne.coe_injective
    calc
      WithOne.coe (f * d) = f * (f * u) := by rw [WithOne.coe_mul, hd]
      _ = WithOne.coe (f * f) * u := by simp only [WithOne.coe_mul, mul_assoc]
      _ = f * u := by rw [hf.eq]
      _ = d := hd.symm
  have hde : d * e = d := by
    apply WithOne.coe_injective
    calc
      WithOne.coe (d * e) = (y * e) * e := by rw [WithOne.coe_mul, hd_alt]
      _ = y * WithOne.coe (e * e) := by simp only [WithOne.coe_mul, mul_assoc]
      _ = y * e := by rw [he.eq]
      _ = d := hd_alt.symm
  -- Step 3: Build the subsemigroup `T = ⟨(c, d), (d, c)⟩ ⊆ S × S` and map onto `B₂`.
  let e₁ : S × S := (e, f)
  let f₁ : S × S := (f, e)
  let c₁ : S × S := (c, d)
  let d₁ : S × S := (d, c)
  let T : Subsemigroup (S × S) := Subsemigroup.closure ({c₁, d₁} : Set (S × S))
  let bad : S × S → Prop := fun p ↦ ¬ GreenJLe e p.1 ∨ ¬ GreenJLe f p.2
  have hnot_f_ef : ¬ GreenJLe f (e * f) :=
    fun h ↦ hnot_le (greenJLe_trans (greenJ_iff_greenJLe.mp hefJ).1 h)
  have hnot_e_ed : ¬ GreenJLe e (e * d) := fun h ↦ by
    apply hnot_le
    refine greenJLe_trans h ?_
    rw [← hfd, ← mul_assoc]
    exact greenJLe_mul_left (e * f) d
  have hnot_f_ed : ¬ GreenJLe f (e * d) :=
    fun h ↦ hnot_e_ed (greenJLe_trans (greenJ_iff_greenJLe.mp hefJ).1 h)
  have hnot_e_df : ¬ GreenJLe e (d * f) := fun h ↦ by
    apply hnot_le
    refine greenJLe_trans h ?_
    rw [← hde, mul_assoc]
    exact greenJLe_mul_right d (e * f)
  have hnot_f_df : ¬ GreenJLe f (d * f) :=
    fun h ↦ hnot_e_df (greenJLe_trans (greenJ_iff_greenJLe.mp hefJ).1 h)
  have hnot_e_dd : ¬ GreenJLe e (d * d) := fun h ↦ by
    apply hnot_le
    refine greenJLe_trans h ?_
    have hdd : d * d = d * (e * f) * d := by
      calc
        d * d = (d * e) * (f * d) := by rw [hde, hfd]
        _ = d * (e * f) * d := by simp only [mul_assoc]
    rw [hdd]
    exact greenJLe_trans (greenJLe_mul_left (d * (e * f)) d) (greenJLe_mul_right d (e * f))
  have hnot_f_dd : ¬ GreenJLe f (d * d) :=
    fun h ↦ hnot_e_dd (greenJLe_trans (greenJ_iff_greenJLe.mp hefJ).1 h)
  have hbad_mul_left : ∀ p q : S × S, bad p → bad (p * q) := by
    rintro p q (h1 | h2)
    · exact Or.inl fun h ↦ h1 (greenJLe_trans h (greenJLe_mul_left p.1 q.1))
    · exact Or.inr fun h ↦ h2 (greenJLe_trans h (greenJLe_mul_left p.2 q.2))
  have hbad_mul_right : ∀ p q : S × S, bad q → bad (p * q) := by
    rintro p q (h1 | h2)
    · exact Or.inl fun h ↦ h1 (greenJLe_trans h (greenJLe_mul_right p.1 q.1))
    · exact Or.inr fun h ↦ h2 (greenJLe_trans h (greenJLe_mul_right p.2 q.2))
  have he₁_good : ¬ bad e₁ := by
    rintro (h | h)
    · exact h (greenJLe_refl e)
    · exact h (greenJLe_refl f)
  have hf₁_good : ¬ bad f₁ := by
    rintro (h | h)
    · exact h (greenJ_iff_greenJLe.mp hefJ).1
    · exact h (greenJ_iff_greenJLe.mp hefJ).2
  have hc₁_good : ¬ bad c₁ := by
    rintro (h | h)
    · exact h (greenJ_iff_greenJLe.mp (greenJ_of_greenD (greenD_of_greenR hR))).1
    · exact h (greenJLe_iff.mpr ⟨1, c, by simp [c₁, ← WithOne.coe_mul, hdc]⟩)
  have hd₁_good : ¬ bad d₁ := by
    rintro (h | h)
    · exact h (greenJLe_iff.mpr ⟨c, 1, by simp [d₁, ← WithOne.coe_mul, hcd]⟩)
    · exact h (greenJ_iff_greenJLe.mp (greenJ_of_greenD (greenD_symm (greenD_of_greenL hL)))).1
  -- Multiplication table on `{e₁, f₁, c₁, d₁}`.
  have hm_e₁e₁ : e₁ * e₁ = e₁ := Prod.ext he.eq hf.eq
  have hm_e₁c₁ : e₁ * c₁ = c₁ := Prod.ext hec hfd
  have hm_e₁d₁ : bad (e₁ * d₁) := Or.inl hnot_e_ed
  have hm_e₁f₁ : bad (e₁ * f₁) := Or.inl hnot_le
  have hm_c₁e₁ : bad (c₁ * e₁) := Or.inr hnot_f_df
  have hm_c₁c₁ : bad (c₁ * c₁) := Or.inr hnot_f_dd
  have hm_c₁d₁ : c₁ * d₁ = e₁ := Prod.ext hcd hdc
  have hm_c₁f₁ : c₁ * f₁ = c₁ := Prod.ext hcf hde
  have hm_d₁e₁ : d₁ * e₁ = d₁ := Prod.ext hde hcf
  have hm_d₁c₁ : d₁ * c₁ = f₁ := Prod.ext hdc hcd
  have hm_d₁d₁ : bad (d₁ * d₁) := Or.inl hnot_e_dd
  have hm_d₁f₁ : bad (d₁ * f₁) := Or.inl hnot_e_df
  have hm_f₁e₁ : bad (f₁ * e₁) := Or.inr hnot_f_ef
  have hm_f₁c₁ : bad (f₁ * c₁) := Or.inr hnot_f_ed
  have hm_f₁d₁ : f₁ * d₁ = d₁ := Prod.ext hfd hec
  have hm_f₁f₁ : f₁ * f₁ = f₁ := Prod.ext hf.eq he.eq
  -- Pairwise distinctness of `e₁, f₁, c₁, d₁`.
  have hne_ef : e₁ ≠ f₁ := fun h ↦ he₁_good (by have := hm_e₁f₁; rwa [← h, hm_e₁e₁] at this)
  have hne_ec : e₁ ≠ c₁ := fun h ↦ hc₁_good (by have := hm_c₁c₁; rwa [← h, hm_e₁e₁, h] at this)
  have hne_ed : e₁ ≠ d₁ := fun h ↦ hd₁_good (by have := hm_d₁d₁; rwa [← h, hm_e₁e₁, h] at this)
  have hne_fc : f₁ ≠ c₁ := fun h ↦ hc₁_good (by have := hm_c₁c₁; rwa [← h, hm_f₁f₁, h] at this)
  have hne_fd : f₁ ≠ d₁ := fun h ↦ hd₁_good (by have := hm_d₁d₁; rwa [← h, hm_f₁f₁, h] at this)
  have hne_cd : c₁ ≠ d₁ := fun h ↦ he₁_good (by rw [← hm_c₁d₁, ← h]; exact hm_c₁c₁)
  -- Every element of `T` is either one of `{e₁, f₁, c₁, d₁}` or satisfies `bad`.
  have hT_cases : ∀ p : S × S, p ∈ T → p = e₁ ∨ p = c₁ ∨ p = d₁ ∨ p = f₁ ∨ bad p := by
    intro p hp
    refine Subsemigroup.closure_induction
      (p := fun q _ ↦ q = e₁ ∨ q = c₁ ∨ q = d₁ ∨ q = f₁ ∨ bad q) ?_ ?_ hp
    · rintro q (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · intro a b _ _ ha hb
      rcases ha with rfl | rfl | rfl | rfl | ha
      · rcases hb with rfl | rfl | rfl | rfl | hb
        · exact Or.inl hm_e₁e₁
        · exact Or.inr (Or.inl hm_e₁c₁)
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm_e₁d₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm_e₁f₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hbad_mul_right _ _ hb))))
      · rcases hb with rfl | rfl | rfl | rfl | hb
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm_c₁e₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm_c₁c₁)))
        · exact Or.inl hm_c₁d₁
        · exact Or.inr (Or.inl hm_c₁f₁)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hbad_mul_right _ _ hb))))
      · rcases hb with rfl | rfl | rfl | rfl | hb
        · exact Or.inr (Or.inr (Or.inl hm_d₁e₁))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hm_d₁c₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm_d₁d₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm_d₁f₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hbad_mul_right _ _ hb))))
      · rcases hb with rfl | rfl | rfl | rfl | hb
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm_f₁e₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm_f₁c₁)))
        · exact Or.inr (Or.inr (Or.inl hm_f₁d₁))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hm_f₁f₁)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hbad_mul_right _ _ hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hbad_mul_left _ _ ha))))
  let toB2 : S × S → brandtB2 := fun p ↦
    if p = e₁ then ⟨brandtE00, brandtE00_mem_brandtB2⟩
    else if p = c₁ then ⟨brandtE01, brandtE01_mem_brandtB2⟩
    else if p = d₁ then ⟨brandtE10, brandtE10_mem_brandtB2⟩
    else if p = f₁ then ⟨brandtE11, brandtE11_mem_brandtB2⟩
    else ⟨brandtZero, brandtZero_mem_brandtB2⟩
  have htoB2_bad : ∀ {p : S × S}, bad p → toB2 p = ⟨brandtZero, brandtZero_mem_brandtB2⟩ := by
    intro p hp
    have h1 : p ≠ e₁ := fun h ↦ he₁_good (h ▸ hp)
    have h2 : p ≠ c₁ := fun h ↦ hc₁_good (h ▸ hp)
    have h3 : p ≠ d₁ := fun h ↦ hd₁_good (h ▸ hp)
    have h4 : p ≠ f₁ := fun h ↦ hf₁_good (h ▸ hp)
    simp [toB2, h1, h2, h3, h4]
  have htoB2_e₁ : toB2 e₁ = ⟨brandtE00, brandtE00_mem_brandtB2⟩ := by simp [toB2]
  have htoB2_c₁ : toB2 c₁ = ⟨brandtE01, brandtE01_mem_brandtB2⟩ := by simp [toB2, hne_ec.symm]
  have htoB2_d₁ : toB2 d₁ = ⟨brandtE10, brandtE10_mem_brandtB2⟩ := by
    simp [toB2, hne_ed.symm, hne_cd.symm]
  have htoB2_f₁ : toB2 f₁ = ⟨brandtE11, brandtE11_mem_brandtB2⟩ := by
    simp [toB2, hne_ef.symm, hne_fc, hne_fd]
  have ht := brandt_mul_table
  let φ : T →ₙ* ULift.{u} brandtB2 :=
    { toFun := fun z ↦ ULift.up (toB2 z.1)
      map_mul' := fun a b ↦ by
        apply ULift.down_injective
        change toB2 (a.1 * b.1) = toB2 a.1 * toB2 b.1
        rcases hT_cases a.1 a.2 with ha | ha | ha | ha | ha <;>
          rcases hT_cases b.1 b.2 with hb | hb | hb | hb | hb
        · rw [ha, hb, hm_e₁e₁, htoB2_e₁]; exact Subtype.ext ht.1.symm
        · rw [ha, hb, hm_e₁c₁, htoB2_e₁, htoB2_c₁]; exact Subtype.ext ht.2.1.symm
        · rw [ha, hb, htoB2_bad hm_e₁d₁, htoB2_e₁, htoB2_d₁]; exact Subtype.ext ht.2.2.1.symm
        · rw [ha, hb, htoB2_bad hm_e₁f₁, htoB2_e₁, htoB2_f₁]; exact Subtype.ext ht.2.2.2.1.symm
        · rw [ha, htoB2_bad (hbad_mul_right _ _ hb), htoB2_e₁, htoB2_bad hb]
          exact Subtype.ext (by simp [brandtZero])
        · rw [ha, hb, htoB2_bad hm_c₁e₁, htoB2_c₁, htoB2_e₁]
          exact Subtype.ext ht.2.2.2.2.1.symm
        · rw [ha, hb, htoB2_bad hm_c₁c₁, htoB2_c₁]
          exact Subtype.ext ht.2.2.2.2.2.1.symm
        · rw [ha, hb, hm_c₁d₁, htoB2_e₁, htoB2_c₁, htoB2_d₁]
          exact Subtype.ext ht.2.2.2.2.2.2.1.symm
        · rw [ha, hb, hm_c₁f₁, htoB2_c₁, htoB2_f₁]
          exact Subtype.ext ht.2.2.2.2.2.2.2.1.symm
        · rw [ha, htoB2_bad (hbad_mul_right _ _ hb), htoB2_c₁, htoB2_bad hb]
          exact Subtype.ext (by simp [brandtZero])
        · rw [ha, hb, hm_d₁e₁, htoB2_d₁, htoB2_e₁]
          exact Subtype.ext ht.2.2.2.2.2.2.2.2.1.symm
        · rw [ha, hb, hm_d₁c₁, htoB2_f₁, htoB2_d₁, htoB2_c₁]
          exact Subtype.ext ht.2.2.2.2.2.2.2.2.2.1.symm
        · rw [ha, hb, htoB2_bad hm_d₁d₁, htoB2_d₁]
          exact Subtype.ext ht.2.2.2.2.2.2.2.2.2.2.1.symm
        · rw [ha, hb, htoB2_bad hm_d₁f₁, htoB2_d₁, htoB2_f₁]
          exact Subtype.ext ht.2.2.2.2.2.2.2.2.2.2.2.1.symm
        · rw [ha, htoB2_bad (hbad_mul_right _ _ hb), htoB2_d₁, htoB2_bad hb]
          exact Subtype.ext (by simp [brandtZero])
        · rw [ha, hb, htoB2_bad hm_f₁e₁, htoB2_f₁, htoB2_e₁]
          exact Subtype.ext ht.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
        · rw [ha, hb, htoB2_bad hm_f₁c₁, htoB2_f₁, htoB2_c₁]
          exact Subtype.ext ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
        · rw [ha, hb, hm_f₁d₁, htoB2_d₁, htoB2_f₁]
          exact Subtype.ext ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
        · rw [ha, hb, hm_f₁f₁, htoB2_f₁]
          exact Subtype.ext ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
        · rw [ha, htoB2_bad (hbad_mul_right _ _ hb), htoB2_f₁, htoB2_bad hb]
          exact Subtype.ext (by simp [brandtZero])
        · rw [hb, htoB2_bad (hbad_mul_left _ _ ha), htoB2_bad ha, htoB2_e₁]
          exact Subtype.ext (by simp [brandtZero])
        · rw [hb, htoB2_bad (hbad_mul_left _ _ ha), htoB2_bad ha, htoB2_c₁]
          exact Subtype.ext (by simp [brandtZero])
        · rw [hb, htoB2_bad (hbad_mul_left _ _ ha), htoB2_bad ha, htoB2_d₁]
          exact Subtype.ext (by simp [brandtZero])
        · rw [hb, htoB2_bad (hbad_mul_left _ _ ha), htoB2_bad ha, htoB2_f₁]
          exact Subtype.ext (by simp [brandtZero])
        · rw [htoB2_bad (hbad_mul_left _ _ ha), htoB2_bad ha, htoB2_bad hb]
          exact Subtype.ext (by simp [brandtZero]) }
  have hc₁T : c₁ ∈ T := Subsemigroup.subset_closure (by simp)
  have hd₁T : d₁ ∈ T := Subsemigroup.subset_closure (by simp)
  have he₁T : e₁ ∈ T := hm_c₁d₁ ▸ T.mul_mem hc₁T hd₁T
  have hf₁T : f₁ ∈ T := hm_d₁c₁ ▸ T.mul_mem hd₁T hc₁T
  have hccT : c₁ * c₁ ∈ T := T.mul_mem hc₁T hc₁T
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨m, hm⟩⟩
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨e₁, he₁T⟩, congrArg ULift.up htoB2_e₁⟩
    · exact ⟨⟨c₁, hc₁T⟩, congrArg ULift.up htoB2_c₁⟩
    · exact ⟨⟨d₁, hd₁T⟩, congrArg ULift.up htoB2_d₁⟩
    · exact ⟨⟨f₁, hf₁T⟩, congrArg ULift.up htoB2_f₁⟩
    · exact ⟨⟨c₁ * c₁, hccT⟩, congrArg ULift.up (htoB2_bad hm_c₁c₁)⟩
  have hPSS : P (S × S) := hP.prod hPS hPS
  have hPT : P T := hP.subsemigroup hPSS T
  have : Finite brandtB2 := finite_brandtB2
  have : Finite (ULift.{u} brandtB2) := Finite.of_equiv brandtB2 Equiv.ulift.symm
  exact hP.quotient hPT φ hφ_surj

end BrandtSemigroup

end Papers.arxiv_2409_06971
