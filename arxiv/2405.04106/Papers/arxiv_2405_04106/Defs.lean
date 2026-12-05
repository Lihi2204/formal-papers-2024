module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.TFAE

/-!
# Null ideals, core sets, and minimal polynomial classes for matrix rings

This module formalizes the foundational definitions and structural criteria for null ideals of
matrix sets and core sets from Rissner and Werner, "Counting core sets in matrix rings over finite
fields" (`arXiv:2405.04106`), working over standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.nullIdeal`: the null ideal `N(S)` of polynomials in `M_n(R)[X]`
  vanishing under right evaluation on every `A ∈ S`.
* `Papers.arxiv_2405_04106.IsCore`: a subset `S ⊆ M_n(R)` whose null ideal is two-sided.
* `Papers.arxiv_2405_04106.scalarPoly` and `Papers.arxiv_2405_04106.phiPoly`: the scalar
  embedding `F[X] →+* M_n(F)[X]` and the monic LCM `φ_S` of minimal polynomials of matrices in
  `S`.
* `Papers.arxiv_2405_04106.isCore_tfae`: the four-way equivalence characterizing core sets via
  `φ_S` (`Fact \ref{fact:Phi}`).
* `Papers.arxiv_2405_04106.not_isCore_iff_exists_natDegree_eq_one`: linear-polynomial
  criterion for noncore subsets of quadratic minimal polynomial classes (`Lemma \ref{lem:deg 1}`).
* `Papers.arxiv_2405_04106.minpolyClass`, `IsLin`, `IsIRR`, `IsSQR`, `IsSQD`, `IsPurelyCore`,
  and `lModule`: minimal polynomial classes, the four polynomial types in `M_2(F_q)`, purely core
  sets, and `L`-modules.

## Source correspondence

* `introduction.tex:21-36`: `nullIdeal`, `IsCore`.
* `section-results.tex:6-26, 80-93`: `minpolyClass`, `IsLin`, `IsIRR`, `IsSQR`, `IsSQD`,
  `IsPurelyCore`, union/scalar/conjugation/translation properties.
* `section-prelim_and_sizes.tex:8-34, 70-78`: `phiPoly`, `lem:deg 1`, `def:L-modules`.
* `section-examples.tex:63-74`: `fact:Phi`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section NullIdeal

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Ring R]

private lemma eval_left_mul_eq_zero (g f : (Matrix n n R)[X]) {A : Matrix n n R}
    (hf : f.eval A = 0) : (g * f).eval A = 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_mul, eval_add, hp, hq, add_zero]
  | monomial k B =>
    have hcomm : (X : (Matrix n n R)[X]) ^ k * f = f * X ^ k :=
      (commute_X f).pow_left k |>.eq
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, hcomm, ← mul_assoc, eval_mul_X_pow,
      eval_C_mul, hf, mul_zero, zero_mul]

/-- The null ideal `N(S)` of a subset `S ⊆ M_n(R)`, consisting of all polynomials in
`M_n(R)[X]` vanishing under right evaluation on every `A ∈ S`. -/
def nullIdeal (S : Set (Matrix n n R)) : Ideal (Matrix n n R)[X] where
  carrier := { f | ∀ A ∈ S, f.eval A = 0 }
  zero_mem' _ _ := eval_zero
  add_mem' hf hg A hA := by rw [eval_add, hf A hA, hg A hA, add_zero]
  smul_mem' g f hf A hA := eval_left_mul_eq_zero g f (hf A hA)

@[simp]
theorem mem_nullIdeal_iff {S : Set (Matrix n n R)} {f : (Matrix n n R)[X]} :
    f ∈ nullIdeal S ↔ ∀ A ∈ S, f.eval A = 0 := Iff.rfl

theorem nullIdeal_def (S : Set (Matrix n n R)) :
    (nullIdeal S : Set (Matrix n n R)[X]) = { f | ∀ A ∈ S, f.eval A = 0 } :=
  Set.ext fun _ => mem_nullIdeal_iff

@[simp]
theorem nullIdeal_empty : nullIdeal (∅ : Set (Matrix n n R)) = ⊤ := by
  ext f; simp

theorem nullIdeal_antitone : Antitone (nullIdeal (n := n) (R := R)) :=
  fun _ _ h _ hf A hA => hf A (h hA)

theorem nullIdeal_union (S T : Set (Matrix n n R)) :
    nullIdeal (S ∪ T) = nullIdeal S ⊓ nullIdeal T := by
  ext f
  simp only [mem_nullIdeal_iff, Set.mem_union, Ideal.mem_inf]
  exact ⟨fun h => ⟨fun A hA => h A (.inl hA), fun A hA => h A (.inr hA)⟩,
    fun ⟨hS, hT⟩ A h => h.elim (hS A) (hT A)⟩

theorem nullIdeal_iUnion {ι : Type*} (S : ι → Set (Matrix n n R)) :
    nullIdeal (⋃ i, S i) = ⨅ i, nullIdeal (S i) := by
  ext f
  simp only [mem_nullIdeal_iff, Set.mem_iUnion, Ideal.mem_iInf]
  exact ⟨fun h i A hA => h A ⟨i, hA⟩, fun h A ⟨i, hA⟩ => h i A hA⟩

theorem nullIdeal_sUnion (C : Set (Set (Matrix n n R))) :
    nullIdeal (⋃₀ C) = ⨅ S ∈ C, nullIdeal S := by
  ext f
  simp only [mem_nullIdeal_iff, Set.mem_sUnion, Ideal.mem_iInf]
  exact ⟨fun h S hS A hA => h A ⟨S, hS, hA⟩, fun h A ⟨S, hS, hA⟩ => h S hS A hA⟩

/-- A subset `S ⊆ M_n(R)` is *core* if its null ideal `N(S)` is a two-sided ideal of
`M_n(R)[X]`. -/
def IsCore (S : Set (Matrix n n R)) : Prop :=
  (nullIdeal S).IsTwoSided

theorem isCore_def (S : Set (Matrix n n R)) :
    IsCore S ↔ (nullIdeal S).IsTwoSided := Iff.rfl

theorem isCore_iff_mul_right {S : Set (Matrix n n R)} :
    IsCore S ↔ ∀ f ∈ nullIdeal S, ∀ g : (Matrix n n R)[X], f * g ∈ nullIdeal S := by
  rw [isCore_def, Ideal.isTwoSided_iff]
  exact ⟨fun h f hf g => h g hf, fun h f g hf => h f hf g⟩

theorem isCore_iff_mul_C_right {S : Set (Matrix n n R)} :
    IsCore S ↔ ∀ f ∈ nullIdeal S, ∀ M : Matrix n n R, f * C M ∈ nullIdeal S := by
  rw [isCore_iff_mul_right]
  refine ⟨fun h f hf M => h f hf (C M), fun h f hf g => ?_⟩
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add]
    exact (nullIdeal S).add_mem hp hq
  | monomial k M =>
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc]
    intro A hA
    rw [eval_mul_X_pow]
    have hM := h f hf M A hA
    rw [hM, zero_mul]

@[simp]
theorem isCore_empty : IsCore (∅ : Set (Matrix n n R)) := by
  rw [isCore_def, nullIdeal_empty]
  infer_instance

theorem isCore_union {S T : Set (Matrix n n R)} (hS : IsCore S) (hT : IsCore T) :
    IsCore (S ∪ T) := by
  rw [isCore_iff_mul_right] at hS hT ⊢
  intro f hf g
  rw [nullIdeal_union, Ideal.mem_inf] at hf ⊢
  exact ⟨hS f hf.1 g, hT f hf.2 g⟩

theorem isCore_iUnion {ι : Type*} {S : ι → Set (Matrix n n R)} (hS : ∀ i, IsCore (S i)) :
    IsCore (⋃ i, S i) := by
  rw [isCore_iff_mul_right]
  intro f hf g
  rw [nullIdeal_iUnion, Ideal.mem_iInf] at hf ⊢
  intro i
  exact (isCore_iff_mul_right.mp (hS i)) f (hf i) g

theorem isCore_sUnion {C : Set (Set (Matrix n n R))} (hC : ∀ S ∈ C, IsCore S) :
    IsCore (⋃₀ C) := by
  rw [Set.sUnion_eq_iUnion]
  exact isCore_iUnion fun S => hC S.1 S.2

end NullIdeal

section ConjugationAndScalar

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

private lemma units_val_mul_inv {A : Type*} [Monoid A] (U : Aˣ) :
    (U : A) * ((U⁻¹ : Aˣ) : A) = 1 := U.mul_inv

private lemma units_inv_mul_val {A : Type*} [Monoid A] (U : Aˣ) :
    ((U⁻¹ : Aˣ) : A) * (U : A) = 1 := U.inv_mul

private def conjMatrixRingHom (U : (Matrix n n R)ˣ) :
    Matrix n n R →+* Matrix n n R where
  toFun A := (U : Matrix n n R) * A * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)
  map_one' := by rw [mul_one, units_val_mul_inv]
  map_mul' A B := by
    calc
      (U : Matrix n n R) * (A * B) * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) =
          ((U : Matrix n n R) * A * 1) * (B * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by
            simp only [mul_one, mul_assoc]
      _ = ((U : Matrix n n R) * A *
            (((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * (U : Matrix n n R))) *
            (B * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by
            rw [units_inv_mul_val]
      _ = ((U : Matrix n n R) * A * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) *
            ((U : Matrix n n R) * B * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by
            simp only [mul_assoc]
  map_zero' := by simp
  map_add' A B := by simp [mul_add, add_mul]

private lemma conjMatrixRingHom_comp_inv (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    conjMatrixRingHom U (conjMatrixRingHom U⁻¹ A) = A := by
  simp only [conjMatrixRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv]
  calc
    (U : Matrix n n R) * (((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A * (U : Matrix n n R)) *
        ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) =
        ((U : Matrix n n R) * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) * A *
          ((U : Matrix n n R) * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by
          simp only [mul_assoc]
    _ = A := by rw [units_val_mul_inv, one_mul, mul_one]

private lemma eval_mul_unit_right (f : (Matrix n n R)[X]) (U : (Matrix n n R)ˣ)
    (A : Matrix n n R) :
    (f * C (U : Matrix n n R)).eval A =
      f.eval ((U : Matrix n n R) * A * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) *
        (U : Matrix n n R) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_mul, eval_add, hp, hq]
  | monomial k B =>
    have hpow : (U : Matrix n n R) * A ^ k * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) =
        ((U : Matrix n n R) * A * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        calc
          (U : Matrix n n R) * (A ^ k * A) * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) =
              ((U : Matrix n n R) * A ^ k * 1) *
                (A * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by
                simp only [mul_one, mul_assoc]
          _ = ((U : Matrix n n R) * A ^ k *
                (((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * (U : Matrix n n R))) *
                (A * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by
                rw [units_inv_mul_val]
          _ = ((U : Matrix n n R) * A ^ k * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) *
                ((U : Matrix n n R) * A * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by
                simp only [mul_assoc]
    have hcomm : (X : (Matrix n n R)[X]) ^ k * C (U : Matrix n n R) =
        C (U : Matrix n n R) * X ^ k :=
      ((commute_X (C (U : Matrix n n R))).pow_left k).eq
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, hcomm, ← mul_assoc, ← map_mul, eval_mul_X_pow,
      eval_C, eval_C_mul, eval_X_pow, ← hpow, mul_assoc, mul_assoc]
    rw [mul_assoc _ ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R), units_inv_mul_val, mul_one]

private lemma eval_conj (f : (Matrix n n R)[X]) (U : (Matrix n n R)ˣ) (A : Matrix n n R) :
    (f.map (conjMatrixRingHom U)).eval A =
      (U : Matrix n n R) *
        f.eval (((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A * (U : Matrix n n R)) *
        ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add, hp, hq, mul_add, add_mul]
  | monomial k B =>
    have hpow : ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A ^ k * (U : Matrix n n R) =
        (((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A * (U : Matrix n n R)) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        calc
          ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * (A ^ k * A) * (U : Matrix n n R) =
              (((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A ^ k * 1) *
                (A * (U : Matrix n n R)) := by simp only [mul_one, mul_assoc]
          _ = (((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A ^ k *
                ((U : Matrix n n R) * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R))) *
                (A * (U : Matrix n n R)) := by rw [units_val_mul_inv]
          _ = (((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A ^ k * (U : Matrix n n R)) *
                (((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) * A * (U : Matrix n n R)) := by
                simp only [mul_assoc]
    simp only [Polynomial.map_monomial, eval_monomial, conjMatrixRingHom, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← hpow]
    simp only [mul_assoc, units_val_mul_inv, mul_one]

/-- Conjugation by `U : GL n R` preserves core sets. -/
theorem isCore_conj_iff (U : GL n R) (S : Set (Matrix n n R)) :
    IsCore ((fun A => (U : Matrix n n R) * A * ((U⁻¹ : GL n R) : Matrix n n R)) '' S) ↔
      IsCore S := by
  suffices h : ∀ (V : GL n R) (T : Set (Matrix n n R)), IsCore T →
      IsCore ((fun A => (V : Matrix n n R) * A * ((V⁻¹ : GL n R) : Matrix n n R)) '' T) by
    refine ⟨fun hc => ?_, h U S⟩
    have hc' := h U⁻¹ _ hc
    have himg : (fun A => ((U⁻¹ : GL n R) : Matrix n n R) * A * (U : Matrix n n R)) ''
        ((fun A => (U : Matrix n n R) * A * ((U⁻¹ : GL n R) : Matrix n n R)) '' S) = S := by
      ext A
      simp only [Set.mem_image, exists_exists_and_eq_and]
      refine ⟨fun ⟨B, hB, hBA⟩ => ?_, fun hA => ⟨A, hA, ?_⟩⟩
      · have hcancel : ((U⁻¹ : GL n R) : Matrix n n R) *
            ((U : Matrix n n R) * B * ((U⁻¹ : GL n R) : Matrix n n R)) *
            (U : Matrix n n R) = B := by
          simp only [mul_assoc, units_inv_mul_val, mul_one]
          rw [← mul_assoc, units_inv_mul_val, one_mul]
        rw [hcancel] at hBA
        exact hBA ▸ hB
      · simp only [mul_assoc, units_inv_mul_val, mul_one]
        rw [← mul_assoc, units_inv_mul_val, one_mul]
    have himg2 : (fun A => ((U⁻¹ : GL n R) : Matrix n n R) * A *
        (((U⁻¹⁻¹ : GL n R) : GL n R) : Matrix n n R)) ''
        ((fun A => (U : Matrix n n R) * A * ((U⁻¹ : GL n R) : Matrix n n R)) '' S) = S := by
      simpa [inv_inv] using himg
    rwa [himg2] at hc'
  intro V T hT
  rw [isCore_iff_mul_C_right] at hT ⊢
  intro f hf M B hB
  rcases hB with ⟨A, hA, rfl⟩
  let f' : (Matrix n n R)[X] := f.map (conjMatrixRingHom V⁻¹)
  have hf' : f' ∈ nullIdeal T := by
    intro C hC
    have hC' : f.eval ((V : Matrix n n R) * C * ((V⁻¹ : GL n R) : Matrix n n R)) = 0 :=
      hf _ ⟨C, hC, rfl⟩
    rw [show f' = f.map (conjMatrixRingHom V⁻¹) from rfl, eval_conj]
    simp only [inv_inv]
    rw [hC', mul_zero, zero_mul]
  have hM := hT f' hf' (((V⁻¹ : GL n R) : Matrix n n R) * M * (V : Matrix n n R)) A hA
  have hconj : f = f'.map (conjMatrixRingHom V) := by
    simp only [f', Polynomial.map_map]
    have hcomp : (conjMatrixRingHom V).comp (conjMatrixRingHom V⁻¹) = RingHom.id _ :=
      RingHom.ext (conjMatrixRingHom_comp_inv V)
    rw [hcomp, Polynomial.map_id]
  rw [hconj]
  have hm : f'.map (conjMatrixRingHom V) * C M =
      (f' * C (((V⁻¹ : GL n R) : Matrix n n R) * M * (V : Matrix n n R))).map
        (conjMatrixRingHom V) := by
    rw [Polynomial.map_mul, Polynomial.map_C]
    congr 2
    simp only [conjMatrixRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_assoc,
      units_val_mul_inv, mul_one]
    rw [← mul_assoc, units_val_mul_inv, one_mul]
  rw [hm, eval_conj]
  have harg : ((V⁻¹ : GL n R) : Matrix n n R) *
      ((V : Matrix n n R) * A * ((V⁻¹ : GL n R) : Matrix n n R)) *
      (V : Matrix n n R) = A := by
    simp only [mul_assoc, units_inv_mul_val, mul_one]
    rw [← mul_assoc, units_inv_mul_val, one_mul]
  rw [harg, hM, mul_zero, zero_mul]

/-- Any set of scalar matrices is core (`[Werner 2022, Lemma 3.3]`). -/
theorem isCore_of_subset_range_scalar {S : Set (Matrix n n R)}
    (hS : S ⊆ Set.range (Matrix.scalar n)) : IsCore S := by
  rw [isCore_iff_mul_C_right]
  intro f hf M A hA
  obtain ⟨a, rfl⟩ := hS hA
  have hcomm : Commute M (Matrix.scalar n a) :=
    (Matrix.scalar_commute a (Commute.all a) M).symm
  rw [eval_mul_C_of_commute hcomm, hf (Matrix.scalar n a) hA, zero_mul]

private lemma single_mul_single_eq (a b c d : n) (x y : R) :
    Matrix.single a b x * Matrix.single c d y =
      if b = c then Matrix.single a d (x * y) else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  split_ifs with hbc
  · subst hbc
    simp only [Matrix.single]
    rw [Finset.sum_eq_single b]
    · by_cases hai : a = i <;> by_cases hdj : d = j <;> simp [hai, hdj]
    · intro k _ hk; simp [hk.symm]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  · simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.single]
    by_cases hbk : b = k <;> by_cases hck : c = k
    · exact (hbc (hbk.trans hck.symm)).elim
    · simp [hck]
    · simp [hbk]
    · simp [hbk]

private lemma one_add_single_isUnit {i j : n} (hij : i ≠ j) :
    IsUnit (1 + Matrix.single i j (1 : R)) := by
  refine ⟨⟨1 + Matrix.single i j 1, 1 - Matrix.single i j 1, ?_, ?_⟩, rfl⟩
  · rw [mul_sub, add_mul, add_mul, one_mul, mul_one, single_mul_single_eq]
    split_ifs with h
    · exact (hij.symm h).elim
    · simp [add_sub_cancel_right]
  · rw [sub_mul, mul_add, mul_add, one_mul, mul_one, single_mul_single_eq]
    split_ifs with h
    · exact (hij.symm h).elim
    · simp

/-- The full matrix ring `M_n(R)` is always core (`[Werner 2022]`). -/
@[simp]
theorem isCore_univ : IsCore (Set.univ : Set (Matrix n n R)) := by
  rw [isCore_iff_mul_C_right]
  intro f hf M A _
  have hunit : ∀ (g : (Matrix n n R)[X]), g ∈ nullIdeal Set.univ →
      ∀ U : (Matrix n n R)ˣ, g * C (U : Matrix n n R) ∈ nullIdeal Set.univ := by
    intro g hg U B _
    rw [eval_mul_unit_right, hg _ trivial, zero_mul]
  have hsingle_off : ∀ (g : (Matrix n n R)[X]), g ∈ nullIdeal Set.univ →
      ∀ {a b : n}, a ≠ b → g * C (Matrix.single a b (1 : R)) ∈ nullIdeal Set.univ := by
    intro g hg a b hab
    obtain ⟨U, hU⟩ := one_add_single_isUnit (R := R) hab
    have h1 : Matrix.single a b (1 : R) = (U : Matrix n n R) - 1 := by
      rw [hU]; abel
    intro B _
    rw [h1, map_sub, map_one, mul_sub, mul_one, eval_sub, hunit g hg U B trivial, hg B trivial,
      sub_zero]
  have hsingle : ∀ (a b : n), f * C (Matrix.single a b (1 : R)) ∈ nullIdeal Set.univ := by
    intro a b
    by_cases hab : a = b
    · subst hab
      by_cases hsub : ∃ c : n, a ≠ c
      · obtain ⟨c, hac⟩ := hsub
        have hmul : Matrix.single a a (1 : R) =
            Matrix.single a c 1 * Matrix.single c a 1 := by
          rw [single_mul_single_eq]
          simp [mul_one]
        rw [hmul, map_mul, ← mul_assoc]
        exact hsingle_off _ (hsingle_off f hf hac) hac.symm
      · push Not at hsub
        intro B _
        have hcommB : Commute (Matrix.single a a (1 : R)) B := by
          have hall : ∀ u : n, u = a := fun u => (hsub u).symm
          ext x y
          rw [hall x, hall y]
          simp only [Matrix.mul_apply, Matrix.single]
          rw [Finset.sum_eq_single a]
          · simp [mul_comm]
          · intro k _ hk; exact (hk (hall k)).elim
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [eval_mul_C_of_commute hcommB, hf B trivial, zero_mul]
    · exact hsingle_off f hf hab
  have hM : M = ∑ a : n, ∑ b : n, Matrix.scalar n (M a b) * Matrix.single a b 1 := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.single]
    rw [Finset.sum_eq_single x]
    · by_cases hax : a = x <;> by_cases hby : b = y <;> simp [hax, hby]
    · intro k _ hk; simp [hk.symm]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hfM : f * C M ∈ nullIdeal Set.univ := by
    rw [hM, map_sum, Finset.mul_sum]
    refine Ideal.sum_mem (nullIdeal Set.univ) fun a _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Ideal.sum_mem (nullIdeal Set.univ) fun b _ => ?_
    rw [map_mul]
    have hcomm : C (Matrix.scalar n (M a b)) * f = f * C (Matrix.scalar n (M a b)) := by
      ext k i j
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
      have hc := (Matrix.scalar_commute (M a b) (Commute.all _) (f.coeff k)).eq
      exact congrFun₂ hc i j
    rw [← mul_assoc, ← hcomm, mul_assoc]
    exact Ideal.mul_mem_left (nullIdeal Set.univ) _ (hsingle a b)
  exact hfM A trivial

private lemma eval_comp_X_add_scalar (f : (Matrix n n R)[X]) (a : R) (A : Matrix n n R) :
    (f.comp (X + C (Matrix.scalar n a))).eval A = f.eval (A + Matrix.scalar n a) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, eval_add, hp, hq]
  | monomial k B =>
    simp only [monomial_comp, eval_C_mul]
    rw [← C_mul_X_pow_eq_monomial, eval_mul_X_pow, eval_C]
    have hpow : ((X + C (Matrix.scalar n a) : (Matrix n n R)[X]) ^ k).eval A =
        (A + Matrix.scalar n a) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_add, eval_add, eval_mul_X, eval_mul_C_of_commute
          (Matrix.scalar_commute a (Commute.all a) A), ih, pow_succ, mul_add]
    rw [hpow]

/-- Translation by a scalar matrix preserves core sets (`[Werner 2022, Proposition 3.4]`). -/
theorem isCore_image_add_scalar_iff (a : R) (S : Set (Matrix n n R)) :
    IsCore ((fun A => A + Matrix.scalar n a) '' S) ↔ IsCore S := by
  suffices h : ∀ (c : R) (T : Set (Matrix n n R)),
      IsCore T → IsCore ((fun A => A + Matrix.scalar n c) '' T) by
    refine ⟨fun hc => ?_, h a S⟩
    have hc' := h (-a) _ hc
    have himg : (fun A => A + Matrix.scalar n (-a)) ''
        ((fun A => A + Matrix.scalar n a) '' S) = S := by
      ext A
      simp only [Set.mem_image, exists_exists_and_eq_and, map_neg, add_neg_cancel_right]
      exact ⟨fun ⟨B, hB, hBA⟩ => hBA ▸ hB, fun hA => ⟨A, hA, rfl⟩⟩
    rwa [himg] at hc'
  intro c T hT
  rw [isCore_iff_mul_C_right] at hT ⊢
  intro f hf M B hB
  rcases hB with ⟨A, hA, rfl⟩
  have hcomp_mul : ∀ p q : (Matrix n n R)[X],
      (p * q).comp (X + C (Matrix.scalar n c)) =
        p.comp (X + C (Matrix.scalar n c)) * q.comp (X + C (Matrix.scalar n c)) := by
    intro p q
    refine eval₂_mul_noncomm C (X + C (Matrix.scalar n c)) fun k => ?_
    refine (commute_X (C (q.coeff k))).symm.add_right ?_
    exact (Matrix.scalar_commute c (Commute.all c) (q.coeff k)).symm.map C
  have hfc : f.comp (X + C (Matrix.scalar n c)) ∈ nullIdeal T := by
    intro C hC
    rw [eval_comp_X_add_scalar]
    exact hf _ ⟨C, hC, rfl⟩
  have hM := hT _ hfc M A hA
  rw [← eval_comp_X_add_scalar, hcomp_mul, C_comp]
  exact hM

end ConjugationAndScalar

section ScalarPoly

variable (n : Type*) [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- Scalar embedding `F[X] →+* M_n(F)[X]` sending `p` to `p.map (Matrix.scalar n)`. -/
noncomputable def scalarPoly (p : F[X]) : (Matrix n n F)[X] :=
  p.map (Matrix.scalar n)

theorem scalarPoly_def (p : F[X]) : scalarPoly n p = p.map (Matrix.scalar n) := by
  rw [scalarPoly]

@[simp]
theorem scalarPoly_zero : scalarPoly n (0 : F[X]) = 0 :=
  Polynomial.map_zero _

@[simp]
theorem scalarPoly_one : scalarPoly n (1 : F[X]) = 1 :=
  Polynomial.map_one _

@[simp]
theorem scalarPoly_C (a : F) : scalarPoly n (C a) = C (Matrix.scalar n a) :=
  Polynomial.map_C _

@[simp]
theorem scalarPoly_X : scalarPoly n (X : F[X]) = X :=
  Polynomial.map_X _

@[simp]
theorem scalarPoly_add (p q : F[X]) :
    scalarPoly n (p + q) = scalarPoly n p + scalarPoly n q :=
  Polynomial.map_add _

@[simp]
theorem scalarPoly_sub (p q : F[X]) :
    scalarPoly n (p - q) = scalarPoly n p - scalarPoly n q :=
  Polynomial.map_sub _

@[simp]
theorem scalarPoly_mul (p q : F[X]) :
    scalarPoly n (p * q) = scalarPoly n p * scalarPoly n q :=
  Polynomial.map_mul _

@[simp]
theorem scalarPoly_pow (p : F[X]) (k : ℕ) :
    scalarPoly n (p ^ k) = (scalarPoly n p) ^ k := by
  rw [scalarPoly_def]
  exact Polynomial.map_pow _ k

theorem scalarPoly_monic {p : F[X]} (hp : p.Monic) : (scalarPoly n p).Monic := by
  rw [scalarPoly_def]
  exact hp.map (Matrix.scalar n)

theorem scalarPoly_natDegree [Nonempty n] (p : F[X]) :
    (scalarPoly n p).natDegree = p.natDegree := by
  have hinj : Function.Injective (Matrix.scalar n : F → Matrix n n F) := fun a b h => by
    have h0 := congrFun₂ h (Classical.arbitrary n) (Classical.arbitrary n)
    simpa [Matrix.scalar_apply] using h0
  exact Polynomial.natDegree_map_eq_of_injective hinj p

theorem commute_scalarPoly (p : F[X]) (g : (Matrix n n F)[X]) :
    Commute (scalarPoly n p) g := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [scalarPoly_add]
    exact hp.add_left hq
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, scalarPoly_mul, scalarPoly_C, scalarPoly_pow, scalarPoly_X]
    refine Commute.mul_left ?_ ((commute_X g).pow_left k)
    rw [commute_iff_eq]
    ext m i j
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
    exact congrFun₂ (Matrix.scalar_commute a (Commute.all a) (g.coeff m)).eq i j

theorem eval_scalarPoly (p : F[X]) (A : Matrix n n F) :
    (scalarPoly n p).eval A = aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [scalarPoly_add, eval_add, map_add, hp, hq]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, scalarPoly_mul, scalarPoly_C, scalarPoly_pow, scalarPoly_X,
      eval_mul_X_pow, eval_C, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
    simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

private lemma scalarPoly_eq_map_algebraMap (p : F[X]) :
    scalarPoly n p = p.map (algebraMap F (Matrix n n F)) := by
  rw [scalarPoly_def]
  congr 1

theorem matPolyEquiv_symm_scalarPoly (p : F[X]) :
    matPolyEquiv.symm (scalarPoly n p) = p • (1 : Matrix n n F[X]) := by
  apply matPolyEquiv.injective
  rw [AlgEquiv.apply_symm_apply, matPolyEquiv_smul_one]
  exact (scalarPoly_eq_map_algebraMap n p).symm

end ScalarPoly

section PhiPoly

/-- For a subset `S ⊆ M_n(F)` over a finite field `F`, `phiPoly F S` is the monic least common
multiple of the minimal polynomials of matrices in `S`. -/
noncomputable def phiPoly (F : Type*) [Field F] [Finite F] {n : Type*} [Fintype n] [DecidableEq n]
    (S : Set (Matrix n n F)) : F[X] := by
  classical
  exact (Set.toFinite S).toFinset.lcm (minpoly F)

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

@[simp]
theorem phiPoly_empty [Finite F] : phiPoly F (∅ : Set (Matrix n n F)) = 1 := by
  classical
  change (Set.toFinite (∅ : Set (Matrix n n F))).toFinset.lcm (minpoly F) = 1
  have h : (Set.toFinite (∅ : Set (Matrix n n F))).toFinset = ∅ := by ext x; simp
  rw [h, Finset.lcm_empty]

theorem phiPoly_ne_zero [Finite F] (S : Set (Matrix n n F)) : phiPoly F S ≠ 0 := by
  classical
  change (Set.toFinite S).toFinset.lcm (minpoly F) ≠ 0
  rw [Finset.lcm_ne_zero_iff]
  intro A _
  exact minpoly.ne_zero (Matrix.isIntegral A)

theorem phiPoly_monic [Finite F] (S : Set (Matrix n n F)) : (phiPoly F S).Monic := by
  classical
  change ((Set.toFinite S).toFinset.lcm (minpoly F)).Monic
  have hind : ∀ s : Finset (Matrix n n F), (s.lcm (minpoly F)).Monic := by
    intro s
    induction s using Finset.induction with
    | empty => simp [monic_one]
    | insert A s hA ih =>
      rw [Finset.lcm_insert]
      have hlcm : GCDMonoid.lcm (minpoly F A) (s.lcm (minpoly F)) ≠ 0 := by
        rw [Ne, lcm_eq_zero_iff, not_or]
        exact ⟨minpoly.ne_zero (Matrix.isIntegral A),
          Finset.lcm_ne_zero_iff.mpr fun B _ => minpoly.ne_zero (Matrix.isIntegral B)⟩
      have hnorm : normalize (GCDMonoid.lcm (minpoly F A) (s.lcm (minpoly F))) =
          GCDMonoid.lcm (minpoly F A) (s.lcm (minpoly F)) :=
        normalize_lcm _ _
      rw [← hnorm]
      exact monic_normalize hlcm
  exact hind _

theorem minpoly_dvd_phiPoly [Finite F] {S : Set (Matrix n n F)} {A : Matrix n n F} (hA : A ∈ S) :
    minpoly F A ∣ phiPoly F S := by
  classical
  exact Finset.dvd_lcm (f := minpoly F) ((Set.Finite.mem_toFinset _).mpr hA)

theorem phiPoly_dvd_iff [Finite F] {S : Set (Matrix n n F)} {p : F[X]} :
    phiPoly F S ∣ p ↔ ∀ A ∈ S, minpoly F A ∣ p := by
  classical
  change (Set.toFinite S).toFinset.lcm (minpoly F) ∣ p ↔ ∀ A ∈ S, minpoly F A ∣ p
  rw [Finset.lcm_dvd_iff]
  simp only [Set.Finite.mem_toFinset]

/-- The polynomial `φ_S` lies in `N(S)` (`[Werner 2022, Theorem 4.4(1)]`). -/
theorem scalarPoly_phiPoly_mem_nullIdeal [Finite F] (S : Set (Matrix n n F)) :
    scalarPoly n (phiPoly F S) ∈ nullIdeal S := by
  intro A hA
  rw [eval_scalarPoly]
  obtain ⟨q, hq⟩ := minpoly_dvd_phiPoly hA
  rw [hq, map_mul, minpoly.aeval, zero_mul]

private lemma twoSidedIdeal_span_singleton_asIdeal {A : Type*} [Ring A] {z : A}
    (hz : ∀ r : A, Commute r z) :
    (TwoSidedIdeal.span {z}).asIdeal = Ideal.span {z} := by
  apply le_antisymm
  · have htwo : (Ideal.span {z}).IsTwoSided := by
      refine ⟨fun {a} b ha => ?_⟩
      rw [Submodule.mem_span_singleton] at ha ⊢
      simp only [smul_eq_mul] at ha ⊢
      obtain ⟨c, rfl⟩ := ha
      refine ⟨c * b, (calc
        (c * z) * b = c * (z * b) := mul_assoc _ _ _
        _ = c * (b * z) := by rw [(hz b).eq]
        _ = (c * b) * z := (mul_assoc _ _ _).symm).symm⟩
    let J := (Ideal.span {z}).toTwoSided
    have hle : TwoSidedIdeal.span {z} ≤ J :=
      TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
        ((Ideal.mem_toTwoSided).mpr (Ideal.mem_span_singleton_self z)))
    intro x hx
    exact (Ideal.mem_toTwoSided).mp (hle (TwoSidedIdeal.mem_asIdeal.mp hx))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change z ∈ TwoSidedIdeal.asIdeal (TwoSidedIdeal.span {z})
    rw [TwoSidedIdeal.mem_asIdeal]
    exact TwoSidedIdeal.subset_span (Set.mem_singleton z)

/-- Characterization of core sets via `φ_S` (`Fact \ref{fact:Phi}`,
`[Werner 2022, Corollary 4.6]`). -/
theorem isCore_tfae [Finite F] [Nonempty n] (S : Set (Matrix n n F)) :
    List.TFAE
      [IsCore S,
       nullIdeal S = (TwoSidedIdeal.span {scalarPoly n (phiPoly F S)}).asIdeal,
       ∀ f ∈ nullIdeal S, f ≠ 0 → (phiPoly F S).natDegree ≤ f.natDegree,
       ∀ A ∈ S, ∀ f ∈ nullIdeal S, scalarPoly n (minpoly F A) ∣ f] := by
  have hcentral : ∀ r, Commute r (scalarPoly n (phiPoly F S)) := fun r =>
    (commute_scalarPoly (n := n) (phiPoly F S) r).symm
  tfae_have 1 → 3 := by
    intro hcore f hf hf0
    rw [isCore_def] at hcore
    let M : Matrix n n F[X] := matPolyEquiv.symm f
    have hM0 : M ≠ 0 := fun h => hf0 (by simpa [M] using congrArg matPolyEquiv h)
    obtain ⟨i, j, hij⟩ : ∃ i j : n, M i j ≠ 0 := by
      by_contra! hzero
      exact hM0 (Matrix.ext hzero)
    have hmem : scalarPoly n (M i j) ∈ nullIdeal S := by
      have hsum : (M i j) • (1 : Matrix n n F[X]) =
          ∑ c : n, Matrix.single c i (1 : F[X]) * M * Matrix.single j c 1 := by
        refine Matrix.ext fun a b => ?_
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.sum_apply,
          Matrix.mul_apply, Matrix.single, mul_ite, mul_zero, mul_one]
        split_ifs with hab
        · subst hab
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hc; simp [hc]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · symm
          refine Finset.sum_eq_zero (s := Finset.univ) fun c _ => ?_
          by_cases hac : c = a
          · subst hac
            refine Finset.sum_eq_zero (s := Finset.univ) fun k _ => ?_
            simp [hab]
          · refine Finset.sum_eq_zero (s := Finset.univ) fun k _ => ?_
            simp [hac]
      have hsc : scalarPoly n (M i j) = matPolyEquiv (M i j • (1 : Matrix n n F[X])) :=
        (matPolyEquiv_symm_scalarPoly n (M i j) ▸ AlgEquiv.apply_symm_apply _ _).symm
      rw [hsc, hsum, map_sum]
      refine Ideal.sum_mem (nullIdeal S) fun c _ => ?_
      have hterm : matPolyEquiv (Matrix.single c i (1 : F[X]) * M * Matrix.single j c 1) =
          C (Matrix.single c i (1 : F)) * f * C (Matrix.single j c 1) := by
        rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
        have h1 : matPolyEquiv (Matrix.single c i (1 : F[X])) =
            C (Matrix.single c i (1 : F)) := by
          rw [← matPolyEquiv_map_C]; congr 1; ext x y; simp [Matrix.single]
        have h2 : matPolyEquiv (Matrix.single j c (1 : F[X])) =
            C (Matrix.single j c (1 : F)) := by
          rw [← matPolyEquiv_map_C]; congr 1; ext x y; simp [Matrix.single]
        rw [h1, h2]
      rw [hterm]
      exact Ideal.mul_mem_right _ (nullIdeal S) (Ideal.mul_mem_left (nullIdeal S) _ hf)
    have hdvd : phiPoly F S ∣ M i j := by
      rw [phiPoly_dvd_iff]
      intro A hA
      exact minpoly.dvd F A (by rw [← eval_scalarPoly]; exact hmem A hA)
    refine (Polynomial.natDegree_le_of_dvd hdvd hij).trans ?_
    refine Polynomial.natDegree_le_of_degree_le ?_
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro k hk
    rw [matPolyEquiv_symm_apply_coeff]
    have hkf : f.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.cast_lt.mp hk)
    simp [hkf]
  tfae_have 3 → 2 := by
    intro hdeg
    rw [twoSidedIdeal_span_singleton_asIdeal hcentral]
    apply le_antisymm
    · intro f hf
      let p := scalarPoly n (phiPoly F S)
      have hp : p.Monic := scalarPoly_monic n (phiPoly_monic S)
      have hdiv := Polynomial.modByMonic_add_div f p
      have hcomm_pq : p * (f /ₘ p) = (f /ₘ p) * p :=
        (commute_scalarPoly (n := n) (phiPoly F S) (f /ₘ p)).eq
      have hr : f %ₘ p ∈ nullIdeal S := by
        have hqp : p * (f /ₘ p) ∈ nullIdeal S := by
          rw [hcomm_pq]
          exact Ideal.mul_mem_left (nullIdeal S) _ (scalarPoly_phiPoly_mem_nullIdeal S)
        have : f %ₘ p = f - p * (f /ₘ p) := eq_sub_of_add_eq hdiv
        rw [this]
        exact Ideal.sub_mem (nullIdeal S) hf hqp
      have hr0 : f %ₘ p = 0 := by
        by_contra hne
        have hlt := Polynomial.degree_modByMonic_lt f hp
        have hnat : (f %ₘ p).natDegree < p.natDegree := by
          rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hp.ne_zero] at hlt
          exact Nat.cast_lt.mp hlt
        rw [scalarPoly_natDegree] at hnat
        exact absurd (hdeg (f %ₘ p) hr hne) (not_le_of_gt hnat)
      rw [hr0, zero_add, hcomm_pq] at hdiv
      rw [← hdiv, Submodule.mem_span_singleton]
      exact ⟨f /ₘ p, smul_eq_mul _ _⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact scalarPoly_phiPoly_mem_nullIdeal S
  tfae_have 2 → 1 := by
    intro heq
    rw [isCore_def, heq]
    infer_instance
  tfae_have 2 → 4 := by
    intro heq A hA f hf
    rw [heq, twoSidedIdeal_span_singleton_asIdeal hcentral, Submodule.mem_span_singleton] at hf
    simp only [smul_eq_mul] at hf
    obtain ⟨q, rfl⟩ := hf
    obtain ⟨r, hr⟩ := minpoly_dvd_phiPoly hA
    refine ⟨scalarPoly n r * q, ?_⟩
    rw [hr, scalarPoly_mul]
    have hc1 := (commute_scalarPoly (n := n) (minpoly F A) q).eq
    have hc2 := (commute_scalarPoly (n := n) r q).eq
    calc
      q * (scalarPoly n (minpoly F A) * scalarPoly n r) =
          (q * scalarPoly n (minpoly F A)) * scalarPoly n r := (mul_assoc _ _ _).symm
      _ = scalarPoly n (minpoly F A) * (q * scalarPoly n r) := by rw [← hc1, mul_assoc]
      _ = scalarPoly n (minpoly F A) * (scalarPoly n r * q) := by rw [← hc2]
  tfae_have 4 → 3 := by
    intro hdvd f hf hf0
    let M : Matrix n n F[X] := matPolyEquiv.symm f
    have hM0 : M ≠ 0 := fun h => hf0 (by simpa [M] using congrArg matPolyEquiv h)
    obtain ⟨i, j, hij⟩ : ∃ i j : n, M i j ≠ 0 := by
      by_contra! hzero
      exact hM0 (Matrix.ext hzero)
    have hphi : phiPoly F S ∣ M i j := by
      rw [phiPoly_dvd_iff]
      intro A hA
      obtain ⟨q, hq⟩ := hdvd A hA f hf
      have hM_eq : M = minpoly F A • matPolyEquiv.symm q := by
        apply matPolyEquiv.injective
        rw [AlgEquiv.apply_symm_apply, matPolyEquiv_map_smul, AlgEquiv.apply_symm_apply,
          ← scalarPoly_eq_map_algebraMap]
        exact hq
      have hij_eq := congrFun₂ hM_eq i j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij_eq
      exact ⟨matPolyEquiv.symm q i j, hij_eq⟩
    refine (Polynomial.natDegree_le_of_dvd hphi hij).trans ?_
    refine Polynomial.natDegree_le_of_degree_le ?_
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro k hk
    rw [matPolyEquiv_symm_apply_coeff]
    have hkf : f.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.cast_lt.mp hk)
    simp [hkf]
  tfae_finish

theorem isCore_iff_nullIdeal_eq_span [Finite F] [Nonempty n] (S : Set (Matrix n n F)) :
    IsCore S ↔ nullIdeal S = (TwoSidedIdeal.span {scalarPoly n (phiPoly F S)}).asIdeal :=
  (isCore_tfae S).out 1 2

theorem isCore_iff_forall_natDegree_ge [Finite F] [Nonempty n] (S : Set (Matrix n n F)) :
    IsCore S ↔ ∀ f ∈ nullIdeal S, f ≠ 0 → (phiPoly F S).natDegree ≤ f.natDegree :=
  (isCore_tfae S).out 1 3

theorem isCore_iff_forall_minpoly_dvd [Finite F] [Nonempty n] (S : Set (Matrix n n F)) :
    IsCore S ↔ ∀ A ∈ S, ∀ f ∈ nullIdeal S, scalarPoly n (minpoly F A) ∣ f :=
  (isCore_tfae S).out 1 4

end PhiPoly

section MatrixTwoClasses

/-- The minimal polynomial class `C(m)` of all `2 × 2` matrices over `F` with minimal polynomial
`m`. -/
def minpolyClass (F : Type*) [Field F] (m : F[X]) : Set (Matrix (Fin 2) (Fin 2) F) :=
  { A | minpoly F A = m }

@[simp]
theorem mem_minpolyClass_iff {F : Type*} [Field F] {m : F[X]} {A : Matrix (Fin 2) (Fin 2) F} :
    A ∈ minpolyClass F m ↔ minpoly F A = m := Iff.rfl

theorem minpolyClass_def (F : Type*) [Field F] (m : F[X]) :
    minpolyClass F m = { A | minpoly F A = m } :=
  Set.ext fun _ => mem_minpolyClass_iff

variable {F : Type*} [Field F]

/-- Type LIN: monic linear polynomials in `F[X]`. -/
def IsLin (m : F[X]) : Prop :=
  m.Monic ∧ m.natDegree = 1

/-- Type IRR: monic irreducible quadratic polynomials in `F[X]`. -/
def IsIRR (m : F[X]) : Prop :=
  m.Monic ∧ m.natDegree = 2 ∧ Irreducible m

/-- Type SQR: split quadratic polynomials `(X - a)^2` with a repeated root. -/
def IsSQR (m : F[X]) : Prop :=
  ∃ a : F, m = (X - C a) ^ 2

/-- Type SQD: split quadratic polynomials `(X - a)(X - b)` with distinct roots `a ≠ b`. -/
def IsSQD (m : F[X]) : Prop :=
  ∃ a b : F, a ≠ b ∧ m = (X - C a) * (X - C b)

theorem isLin_iff {m : F[X]} : IsLin m ↔ m.Monic ∧ m.natDegree = 1 := Iff.rfl
theorem isIRR_iff {m : F[X]} : IsIRR m ↔ m.Monic ∧ m.natDegree = 2 ∧ Irreducible m := Iff.rfl
theorem isSQR_iff {m : F[X]} : IsSQR m ↔ ∃ a : F, m = (X - C a) ^ 2 := Iff.rfl
theorem isSQD_iff {m : F[X]} : IsSQD m ↔ ∃ a b : F, a ≠ b ∧ m = (X - C a) * (X - C b) := Iff.rfl

theorem IsLin.monic {m : F[X]} (hm : IsLin m) : m.Monic := hm.1
theorem IsLin.natDegree_eq {m : F[X]} (hm : IsLin m) : m.natDegree = 1 := hm.2

theorem IsIRR.monic {m : F[X]} (hm : IsIRR m) : m.Monic := hm.1
theorem IsIRR.natDegree_eq {m : F[X]} (hm : IsIRR m) : m.natDegree = 2 := hm.2.1
theorem IsIRR.irreducible {m : F[X]} (hm : IsIRR m) : Irreducible m := hm.2.2

theorem IsSQR.monic {m : F[X]} (hm : IsSQR m) : m.Monic := by
  obtain ⟨a, rfl⟩ := hm; exact (monic_X_sub_C a).pow 2

theorem IsSQR.natDegree_eq {m : F[X]} (hm : IsSQR m) : m.natDegree = 2 := by
  obtain ⟨a, rfl⟩ := hm; simp [natDegree_pow]

theorem IsSQD.monic {m : F[X]} (hm : IsSQD m) : m.Monic := by
  obtain ⟨a, b, _, rfl⟩ := hm; exact (monic_X_sub_C a).mul (monic_X_sub_C b)

theorem IsSQD.natDegree_eq {m : F[X]} (hm : IsSQD m) : m.natDegree = 2 := by
  obtain ⟨a, b, _, rfl⟩ := hm
  rw [natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
    natDegree_X_sub_C, natDegree_X_sub_C]

/-- Every monic quadratic polynomial over a field is exclusively IRR, SQR, or SQD. -/
theorem quad_monic_trichotomy {m : F[X]} (hm : m.Monic) (hdeg : m.natDegree = 2) :
    IsIRR m ∨ IsSQR m ∨ IsSQD m := by
  by_cases hirr : Irreducible m
  · exact .inl ⟨hm, hdeg, hirr⟩
  · have hns : ¬ IsUnit m := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    rw [irreducible_iff, not_and] at hirr
    have hfac := hirr hns
    push Not at hfac
    obtain ⟨p, q, hpq, hpu, hqu⟩ := hfac
    have hp0 : p ≠ 0 := fun h => hm.ne_zero (by simp [hpq, h])
    have hq0 : q ≠ 0 := fun h => hm.ne_zero (by simp [hpq, h])
    have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero fun h => hpu (by
      have hc0 : p.coeff 0 ≠ 0 := fun hc => hp0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      rw [Polynomial.eq_C_of_natDegree_eq_zero h]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit hc0))
    have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero fun h => hqu (by
      have hc0 : q.coeff 0 ≠ 0 := fun hc => hq0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      rw [Polynomial.eq_C_of_natDegree_eq_zero h]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit hc0))
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    have hp1 : p.natDegree = 1 := by omega
    have hq1 : q.natDegree = 1 := by omega
    set a := -p.coeff 0 / p.leadingCoeff
    set b := -q.coeff 0 / q.leadingCoeff
    have hp_eq : p = C p.leadingCoeff * (X - C a) := by
      have hp_deg := Polynomial.eq_X_add_C_of_natDegree_le_one hp1.le
      have hlc : p.coeff 1 = p.leadingCoeff := by rw [← hp1]; rfl
      conv_lhs => rw [hp_deg, hlc]
      ext k
      simp only [coeff_add, coeff_C_mul, coeff_sub, coeff_C, mul_sub]
      rcases k with _ | _ | k <;> simp [a]
      field_simp [p.leadingCoeff_ne_zero.mpr hp0]
    have hq_eq : q = C q.leadingCoeff * (X - C b) := by
      have hq_deg := Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le
      have hlc : q.coeff 1 = q.leadingCoeff := by rw [← hq1]; rfl
      conv_lhs => rw [hq_deg, hlc]
      ext k
      simp only [coeff_add, coeff_C_mul, coeff_sub, coeff_C, mul_sub]
      rcases k with _ | _ | k <;> simp [b]
      field_simp [q.leadingCoeff_ne_zero.mpr hq0]
    have hlc1 : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hpq, hm.leadingCoeff]
    have hm_eq : m = (X - C a) * (X - C b) := by
      rw [hpq, hp_eq, hq_eq]
      calc
        C p.leadingCoeff * (X - C a) * (C q.leadingCoeff * (X - C b)) =
            (C p.leadingCoeff * C q.leadingCoeff) * ((X - C a) * (X - C b)) := by ring
        _ = C (p.leadingCoeff * q.leadingCoeff) * ((X - C a) * (X - C b)) := by rw [map_mul]
        _ = (X - C a) * (X - C b) := by rw [hlc1, map_one, one_mul]
    by_cases hab : a = b
    · rw [hab] at hm_eq; exact .inr (.inl ⟨b, by rw [hm_eq, sq]⟩)
    · exact .inr (.inr ⟨a, b, hab, hm_eq⟩)

theorem not_isIRR_of_isSQR {m : F[X]} (h : IsSQR m) : ¬ IsIRR m := by
  rintro ⟨_, _, hirr⟩
  obtain ⟨a, rfl⟩ := h
  rw [sq] at hirr
  have hu : IsUnit (X - C a) := (hirr.isUnit_or_isUnit rfl).elim id id
  exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)

theorem not_isIRR_of_isSQD {m : F[X]} (h : IsSQD m) : ¬ IsIRR m := by
  rintro ⟨_, _, hirr⟩
  obtain ⟨a, b, _, rfl⟩ := h
  rcases hirr.isUnit_or_isUnit rfl with hu | hu <;>
    exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)

theorem not_isSQR_of_isSQD {m : F[X]} (h : IsSQD m) : ¬ IsSQR m := by
  rintro ⟨c, hsq⟩
  obtain ⟨a, b, hab, rfl⟩ := h
  have hroot : ((X - C a) * (X - C b)).IsRoot b := by simp
  rw [hsq, IsRoot, eval_pow, eval_sub, eval_X, eval_C, sq_eq_zero_iff, sub_eq_zero] at hroot
  subst hroot
  have hroota : ((X - C b) ^ 2).IsRoot a := by rw [← hsq]; simp
  rw [IsRoot, eval_pow, eval_sub, eval_X, eval_C, sq_eq_zero_iff, sub_eq_zero] at hroota
  exact hab hroota

/-- A subset `S ⊆ M_2(F)` is *purely core* if `S ∩ C(m)` is core for every minimal polynomial
class `C(m)`. -/
def IsPurelyCore (S : Set (Matrix (Fin 2) (Fin 2) F)) : Prop :=
  ∀ m : F[X], IsCore (S ∩ minpolyClass F m)

theorem isPurelyCore_def (S : Set (Matrix (Fin 2) (Fin 2) F)) :
    IsPurelyCore S ↔ ∀ m : F[X], IsCore (S ∩ minpolyClass F m) := Iff.rfl

theorem isCore_of_isPurelyCore {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : IsPurelyCore S) :
    IsCore S := by
  have hunion : S = ⋃ m : F[X], S ∩ minpolyClass F m := by
    ext A
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_minpolyClass_iff]
    exact ⟨fun hA => ⟨minpoly F A, hA, rfl⟩, fun ⟨_, hA, _⟩ => hA⟩
  rw [hunion]
  exact isCore_iUnion hS

/-- Linear-polynomial criterion for noncore subsets of quadratic minimal polynomial classes
(`Lemma \ref{lem:deg 1}`). -/
theorem not_isCore_iff_exists_natDegree_eq_one [Finite F] {m : F[X]}
    (hm : m.Monic) (hdeg : m.natDegree = 2)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F m) (hne : S.Nonempty) :
    ¬ IsCore S ↔ ∃ f ∈ nullIdeal S, f.natDegree = 1 := by
  have hphi : phiPoly F S = m := by
    apply Polynomial.eq_of_monic_of_associated (phiPoly_monic S) hm
    rw [← dvd_dvd_iff_associated]
    refine ⟨?_, ?_⟩
    · rw [phiPoly_dvd_iff]
      intro A hA
      rw [mem_minpolyClass_iff.mp (hS hA)]
    · obtain ⟨A, hA⟩ := hne
      have h1 := minpoly_dvd_phiPoly hA
      rwa [mem_minpolyClass_iff.mp (hS hA)] at h1
  rw [isCore_iff_forall_natDegree_ge, hphi, hdeg]
  push Not
  constructor
  · rintro ⟨f, hf, hf0, hlt⟩
    refine ⟨f, hf, ?_⟩
    have h0 : f.natDegree ≠ 0 := by
      intro hz
      obtain ⟨B, hB⟩ := Polynomial.natDegree_eq_zero.mp hz
      have hB0 : B = 0 := by
        obtain ⟨A, hA⟩ := hne
        have := hf A hA
        rw [← hB, eval_C] at this
        exact this
      exact hf0 (by rw [← hB, hB0, C_0])
    omega
  · rintro ⟨f, hf, hf1⟩
    refine ⟨f, hf, ?_, by omega⟩
    intro h0
    simp [h0] at hf1

/-- The `L`-module `L(S, a) = { α ∈ M_2(F) | α(X - a) ∈ N(S) }` of a set `S ⊆ M_2(F)` at
`a : F` (`Definition \ref{def:L-modules}`). -/
def lModule (S : Set (Matrix (Fin 2) (Fin 2) F)) (a : F) : Ideal (Matrix (Fin 2) (Fin 2) F) where
  carrier := { α | ∀ B ∈ S, α * (B - a • 1) = 0 }
  zero_mem' B _ := zero_mul _
  add_mem' h1 h2 B hB := by rw [add_mul, h1 B hB, h2 B hB, add_zero]
  smul_mem' c α hα B hB := by rw [smul_eq_mul, mul_assoc, hα B hB, mul_zero]

@[simp]
theorem mem_lModule_iff {S : Set (Matrix (Fin 2) (Fin 2) F)} {a : F}
    {α : Matrix (Fin 2) (Fin 2) F} :
    α ∈ lModule S a ↔ ∀ B ∈ S, α * (B - a • 1) = 0 := Iff.rfl

theorem lModule_def (S : Set (Matrix (Fin 2) (Fin 2) F)) (a : F) :
    (lModule S a : Set (Matrix (Fin 2) (Fin 2) F)) = { α | ∀ B ∈ S, α * (B - a • 1) = 0 } :=
  Set.ext fun _ => mem_lModule_iff

theorem mem_lModule_iff_nullIdeal {S : Set (Matrix (Fin 2) (Fin 2) F)} {a : F}
    {α : Matrix (Fin 2) (Fin 2) F} :
    α ∈ lModule S a ↔ C α * (X - C (Matrix.scalar (Fin 2) a)) ∈ nullIdeal S := by
  simp only [mem_lModule_iff, mem_nullIdeal_iff, mul_sub, eval_sub, eval_C_mul, eval_X, eval_C,
    ← Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

theorem lModule_iUnion {ι : Type*} (S : ι → Set (Matrix (Fin 2) (Fin 2) F)) (a : F) :
    lModule (⋃ i, S i) a = ⨅ i, lModule (S i) a := by
  ext α
  simp only [Ideal.mem_iInf, mem_lModule_iff, Set.mem_iUnion]
  exact ⟨fun h i B hB => h B ⟨i, hB⟩, fun h B ⟨i, hB⟩ => h i B hB⟩

theorem lModule_union (S T : Set (Matrix (Fin 2) (Fin 2) F)) (a : F) :
    lModule (S ∪ T) a = lModule S a ⊓ lModule T a := by
  ext α
  simp only [Ideal.mem_inf, mem_lModule_iff, Set.mem_union]
  exact ⟨fun h => ⟨fun B hB => h B (.inl hB), fun B hB => h B (.inr hB)⟩,
    fun ⟨hS, hT⟩ B h => h.elim (hS B) (hT B)⟩

end MatrixTwoClasses

end Papers.arxiv_2405_04106
