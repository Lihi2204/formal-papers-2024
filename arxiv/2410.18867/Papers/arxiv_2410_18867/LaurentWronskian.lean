module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Hermoso, Juan Gerardo Alcázar,
   "Nonzero Constant Wronskians of Polynomials and Laurent Polynomials, and Geometric
   Consequences", arXiv:2410.18867 (v1), https://arxiv.org/abs/2410.18867. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.LaurentWronskian
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonzero Constant Wronskians of Laurent Polynomials

This module formalizes Section 3 (`\label{laurent}`, lines 375–531) of
*Nonzero Constant Wronskians of Polynomials and Laurent Polynomials, and Geometric Consequences*
by Carlos Hermoso and Juan Gerardo Alcázar (`arXiv:2410.18867v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_18867.example11_laurent_wronskian_neg_fifty_six`,
  `Papers.arxiv_2410_18867.example11_typo_one_over_t_cubed`: Section 3 opening example
  `W(t ^ 6, 1 / t, 1 / t ^ 2) = -56` and verification that the source's inline `1 / t ^ 3` typo
  gives `-126 * t ^ (-1) ≠ -56`.
* `Papers.arxiv_2410_18867.proposition12_distinct_degrees`: max-degree and min-degree
  column-reduction theorem.
* `Papers.arxiv_2410_18867.example13_laurent_reductions`: explicit computation and max/min
  reductions for `\label{exlau}`, including verification of the true Wronskian coefficients
  against the halved coefficients in the source.
* `Papers.arxiv_2410_18867.proposition14_wronskian_degrees`: exact Wronskian `degree` and
  `minDegree` formulas for distinct-exponent Laurent tuples.
* `Papers.arxiv_2410_18867.lemma15_coupled_distinct_degrees`: coupled max/min reduction lemma.
* `Papers.arxiv_2410_18867.proposition16_sum_and_eq_degrees`: exponent sum `n.choose 2` and
  degree matching `d i = e i`.
* `Papers.arxiv_2410_18867.proposition17_monomial_basis`,
  `Papers.arxiv_2410_18867.proposition17_exists_monomial_basis`: monomial basis theorem for
  nonzero constant Laurent Wronskians.
* `Papers.arxiv_2410_18867.theorem18_constant_laurent_wronskian_iff`: full characterization
  `p i = ∑ j, C (A i j) * T (r j)` with `A` invertible and `∑ r i = n.choose 2`.
* `Papers.arxiv_2410_18867.example19_laurent_exponent_sum`: Section 3 exponent-sum verification
  `6 + (-1) + (-2) = 3 = 3.choose 2`.
* `Papers.arxiv_2410_18867.remark20_toric_unbounded_nonhyperplane`: sign-change necessity,
  arbitrarily large degree constructions for `n ≥ 2`, and failure of hyperplane containment for
  `t ↦ (t ^ 6, t ^ (-1), t ^ (-2))`.

## Source correspondence

All references are to `Constant_Wronskian.tex`
(`arXiv:2410.18867v1`), Section 3 (`\label{laurent}`, lines 375–531):

* Inline Example (lines 383–394): `example11_laurent_wronskian_neg_fifty_six`,
  `example11_typo_one_over_t_cubed`.
* Proposition 12 (`\label{prop2}`, lines 406–408): `proposition12_distinct_degrees`.
* Example 13 (`\label{exlau}`, lines 410–429): `example13_laurent_reductions`.
* Proposition 14 (`\label{propdeg2}`, lines 433–438): `proposition14_wronskian_degrees`.
* Lemma 15 (`\label{now2}`, lines 446–448): `lemma15_coupled_distinct_degrees`.
* Proposition 16 (`\label{essential}`, lines 456–462): `proposition16_sum_and_eq_degrees`.
* Proposition 17 (`\label{essential2}`, lines 470–476): `proposition17_monomial_basis`,
  `proposition17_exists_monomial_basis`.
* Theorem 18 (`\label{th-main2}`, lines 487–507): `theorem18_constant_laurent_wronskian_iff`.
* Example 19 (lines 519–525): `example19_laurent_exponent_sum`.
* Remark 20 (lines 528–530): `remark20_toric_unbounded_nonhyperplane`.

## Formalization Notes

1. **Section 3 inline example (`arXiv:2410.18867v1`, Section 3, line 386)**:
   The LHS writes `W(t^6, 1/t, 1/t^3)`, whereas the matrix in lines 388–390 and Example 19
   (line 520) use `1/t^2`. The true value of `W(t^6, 1/t, 1/t^2)` is `-56`
   (`example11_laurent_wronskian_neg_fifty_six`), while `W(t^6, 1/t, 1/t^3) = -126 t^{-1} ≠ -56`
   (`example11_typo_one_over_t_cubed`).
2. **Example 13 (`\label{exlau}`, `arXiv:2410.18867v1`, Section 3, lines 415, 418)**:
   In the Wronskian matrix, the `(2, 2)` entry writes `2t + 1 + 2t^{-2}` instead of
   `(t^2 + t - t^{-2})' = 2t + 1 + 2t^{-3}`, and the printed Wronskian
   `2 - 3t^{-1} - 12t^{-2} - 8t^{-3} + 6t^{-5}` halves all nonconstant coefficients of the true
   determinant `2 - 6t^{-1} - 24t^{-2} - 16t^{-3} + 12t^{-5}` (`example13_laurent_reductions`).
-/

public section

open scoped LaurentPolynomial Matrix

namespace Papers.arxiv_2410_18867

private lemma laurent_wronskian_fin_three {K : Type*} [CommRing K] (p : Fin 3 → K[T;T⁻¹]) :
    (LaurentPolynomial.derivative' K).wronskian p =
      (p 0 * ((LaurentPolynomial.derivative (p 1)) *
          (LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 2))) -
        (LaurentPolynomial.derivative (p 2)) *
          (LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 1)))) -
        p 1 * ((LaurentPolynomial.derivative (p 0)) *
            (LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 2))) -
          (LaurentPolynomial.derivative (p 2)) *
            (LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 0))))) +
        p 2 * ((LaurentPolynomial.derivative (p 0)) *
            (LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 1))) -
          (LaurentPolynomial.derivative (p 1)) *
            (LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 0)))) := by
  rw [← Derivation.det_wronskianMatrix, Matrix.det_fin_three]
  simp only [Derivation.wronskianMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Function.iterate_zero_apply, Function.iterate_succ_apply',
    LaurentPolynomial.derivative'_apply]
  ring

private lemma wronskian_column_sub {K : Type*} [Field K] {n : ℕ} (p : Fin n → K[T;T⁻¹])
    {i j : Fin n} (hij : i ≠ j) :
    (LaurentPolynomial.derivative' K).wronskian (Function.update p j (p j - p i)) =
      (LaurentPolynomial.derivative' K).wronskian p := by
  classical
  have htrans : Function.update p j (p j - p i) =
      fun k : Fin n ↦ ∑ r : Fin n, (Matrix.transvection i j (-1 : K)) r k • p r := by
    funext k
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self,
        ← Finset.add_sum_erase Finset.univ
          (fun r : Fin n ↦ (Matrix.transvection i k (-1 : K)) r k • p r) (Finset.mem_univ k),
        ← Finset.add_sum_erase (Finset.univ.erase k)
          (fun r : Fin n ↦ (Matrix.transvection i k (-1 : K)) r k • p r)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
      have hrest : (∑ r ∈ (Finset.univ.erase k).erase i,
          (Matrix.transvection i k (-1 : K)) r k • p r) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hri : r ≠ i := Finset.ne_of_mem_erase hr
        have hrk : r ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
        simp [Matrix.transvection, hrk, hri.symm]
      have hkk : (Matrix.transvection i k (-1 : K)) k k = 1 := by simp [Matrix.transvection, hij]
      have hik : (Matrix.transvection i k (-1 : K)) i k = -1 := by simp [Matrix.transvection, hij]
      rw [hkk, hik, hrest, one_smul, neg_one_smul, add_zero, ← sub_eq_add_neg]
    · rw [Function.update_of_ne hk]
      have hkk : (Matrix.transvection i j (-1 : K)) k k = 1 := by
        simp [Matrix.transvection, Ne.symm hk]
      have hlhs : p k = (Matrix.transvection i j (-1 : K)) k k • p k := by rw [hkk, one_smul]
      rw [hlhs]
      refine (Finset.sum_eq_single
        (f := fun r : Fin n ↦ (Matrix.transvection i j (-1 : K)) r k • p r)
        k (fun r _ hrk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)).symm
      have hjk : ¬ (i = r ∧ j = k) := fun h ↦ hk h.2.symm
      simp [Matrix.transvection, hrk, hjk]
  rw [htrans, Derivation.wronskian_sum_smul, Matrix.det_transvection_of_ne i j hij (-1),
    map_one, mul_one]

private lemma wronskian_column_add {K : Type*} [Field K] {n : ℕ} (p : Fin n → K[T;T⁻¹])
    {i j : Fin n} (hij : i ≠ j) :
    (LaurentPolynomial.derivative' K).wronskian (Function.update p j (p j + p i)) =
      (LaurentPolynomial.derivative' K).wronskian p := by
  let p' := Function.update p j (p j + p i)
  have h := wronskian_column_sub p' hij
  have hhi : p' i = p i := Function.update_of_ne hij _ p
  have hhj : p' j = p j + p i := Function.update_self j _ p
  have hupd : Function.update p' j (p' j - p' i) = p := by
    funext k
    by_cases hk : k = j
    · subst hk; rw [Function.update_self, hhj, hhi]; ring
    · rw [Function.update_of_ne hk]; exact Function.update_of_ne hk _ p
  rw [hupd] at h
  exact h.symm

private lemma span_update_sub {K : Type*} [Field K] {n : ℕ} (p : Fin n → K[T;T⁻¹])
    {i j : Fin n} (hij : i ≠ j) :
    Submodule.span K (Set.range (Function.update p j (p j - p i))) =
      Submodule.span K (Set.range p) := by
  let p' := Function.update p j (p j - p i)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]
      exact Submodule.sub_mem (p := Submodule.span K (Set.range p))
        (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Function.update_of_ne hk]; exact Submodule.subset_span ⟨k, rfl⟩
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k = j
    · subst hk
      have hfk : p k = p' k + p' i := by simp [p', Function.update_of_ne hij]
      have hmem : p' k + p' i ∈ Submodule.span K (Set.range p') :=
        Submodule.add_mem (p := Submodule.span K (Set.range p'))
          (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
      rw [← hfk] at hmem
      exact hmem
    · rw [← Function.update_of_ne hk (p j - p i) p]; exact Submodule.subset_span ⟨k, rfl⟩

private lemma span_update_add {K : Type*} [Field K] {n : ℕ} (p : Fin n → K[T;T⁻¹])
    {i j : Fin n} (hij : i ≠ j) :
    Submodule.span K (Set.range (Function.update p j (p j + p i))) =
      Submodule.span K (Set.range p) := by
  let p' := Function.update p j (p j + p i)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]
      exact Submodule.add_mem (p := Submodule.span K (Set.range p))
        (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Function.update_of_ne hk]; exact Submodule.subset_span ⟨k, rfl⟩
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k = j
    · subst hk
      have hfk : p k = p' k - p' i := by simp [p', Function.update_of_ne hij]
      have hmem : p' k - p' i ∈ Submodule.span K (Set.range p') :=
        Submodule.sub_mem (p := Submodule.span K (Set.range p'))
          (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
      rw [← hfk] at hmem
      exact hmem
    · rw [← Function.update_of_ne hk (p j + p i) p]; exact Submodule.subset_span ⟨k, rfl⟩

/-! ### Section 3: Laurent polynomial Wronskians, examples, and characterization -/

/-- Section 3 opening example: over any commutative ring `K`,
`W(T 6, T (-1), T (-2)) = C (-56)`. -/
theorem example11_laurent_wronskian_neg_fifty_six (K : Type*) [CommRing K] :
    (LaurentPolynomial.derivative' K).wronskian
      ![LaurentPolynomial.T 6, LaurentPolynomial.T (-1), LaurentPolynomial.T (-2)] =
      LaurentPolynomial.C (-56) := by
  have hp : (fun j : Fin 3 ↦ (LaurentPolynomial.T (![6, -1, -2] j) : K[T;T⁻¹])) =
      ![LaurentPolynomial.T 6, LaurentPolynomial.T (-1), LaurentPolynomial.T (-2)] := by
    ext j; fin_cases j <;> rfl
  rw [← hp, LaurentPolynomial.wronskian_T]
  have hprod : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
      ((((![6, -1, -2] : Fin 3 → ℤ) j : ℤ) : K) -
        (((![6, -1, -2] : Fin 3 → ℤ) i : ℤ) : K))) = (-56 : K) := by
    have hz : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
        ((![6, -1, -2] j : ℤ) - (![6, -1, -2] i : ℤ))) = -56 := by decide
    simpa using congrArg (Int.cast : ℤ → K) hz
  have hexp : (∑ j : Fin 3, (![6, -1, -2] j : ℤ)) - ((3 : ℕ).choose 2 : ℤ) = 0 := by
    simp [Fin.sum_univ_three]
  rw [hprod, hexp, LaurentPolynomial.T_zero, mul_one]

/-- Verification of the Section 3 line-386 typo: replacing `1 / t ^ 2` by `1 / t ^ 3` yields
`W(T 6, T (-1), T (-3)) = C (-126) * T (-1)`, which is not equal to `C (-56)` over any
characteristic-zero field `K`. -/
theorem example11_typo_one_over_t_cubed (K : Type*) [Field K] [CharZero K] :
    (LaurentPolynomial.derivative' K).wronskian
      ![LaurentPolynomial.T 6, LaurentPolynomial.T (-1), LaurentPolynomial.T (-3)] =
      LaurentPolynomial.C (-126) * LaurentPolynomial.T (-1) ∧
    (LaurentPolynomial.derivative' K).wronskian
      ![LaurentPolynomial.T 6, LaurentPolynomial.T (-1), LaurentPolynomial.T (-3)] ≠
      LaurentPolynomial.C (-56) := by
  have hp : (fun j : Fin 3 ↦ (LaurentPolynomial.T (![6, -1, -3] j) : K[T;T⁻¹])) =
      ![LaurentPolynomial.T 6, LaurentPolynomial.T (-1), LaurentPolynomial.T (-3)] := by
    ext j; fin_cases j <;> rfl
  have hw : (LaurentPolynomial.derivative' K).wronskian
      ![LaurentPolynomial.T 6, LaurentPolynomial.T (-1), LaurentPolynomial.T (-3)] =
      LaurentPolynomial.C (-126) * LaurentPolynomial.T (-1) := by
    rw [← hp, LaurentPolynomial.wronskian_T]
    have hprod : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
        ((((![6, -1, -3] : Fin 3 → ℤ) j : ℤ) : K) -
          (((![6, -1, -3] : Fin 3 → ℤ) i : ℤ) : K))) = (-126 : K) := by
      have hz : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
          ((![6, -1, -3] j : ℤ) - (![6, -1, -3] i : ℤ))) = -126 := by decide
      simpa using congrArg (Int.cast : ℤ → K) hz
    have hexp : (∑ j : Fin 3, (![6, -1, -3] j : ℤ)) - ((3 : ℕ).choose 2 : ℤ) = -1 := by
      simp [Fin.sum_univ_three]
    rw [hprod, hexp]
  refine ⟨hw, fun heq ↦ ?_⟩
  rw [hw] at heq
  have hcoeff := congrArg (fun f : K[T;T⁻¹] ↦ f.coeff (-1)) heq
  simp only [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
    LaurentPolynomial.C_apply, ↓reduceIte, mul_one] at hcoeff
  have hzero : (0 : K) = -126 := by
    simpa [show ((-1 : ℤ) = 0) ↔ False by decide] using hcoeff.symm
  norm_num at hzero

/-- **Proposition 12**: over any field `K`, any `K`-linearly independent Laurent
tuple `p : Fin n → K[T;T⁻¹]` admits both a column-reduced tuple `q` with pairwise distinct
`maxIntDegree`s (preserving supremum degree, Wronskian, and span) and a column-reduced tuple
`qtilde` with pairwise distinct `minIntDegree`s (preserving infimum minimum degree, Wronskian, and
span). -/
theorem proposition12_distinct_degrees {K : Type*} [Field K] {n : ℕ} {p : Fin n → K[T;T⁻¹]}
    (hp : LinearIndependent K p) :
    (∃ q : Fin n → K[T;T⁻¹],
      Finset.univ.sup (fun i ↦ (q i).degree) = Finset.univ.sup (fun i ↦ (p i).degree) ∧
      (∀ i, q i ≠ 0) ∧
      Function.Injective (fun i ↦ (q i).maxIntDegree) ∧
      (LaurentPolynomial.derivative' K).wronskian q =
        (LaurentPolynomial.derivative' K).wronskian p ∧
      Submodule.span K (Set.range q) = Submodule.span K (Set.range p)) ∧
    (∃ qtilde : Fin n → K[T;T⁻¹],
      Finset.univ.inf (fun i ↦ (qtilde i).minDegree) =
        Finset.univ.inf (fun i ↦ (p i).minDegree) ∧
      (∀ i, qtilde i ≠ 0) ∧
      Function.Injective (fun i ↦ (qtilde i).minIntDegree) ∧
      (LaurentPolynomial.derivative' K).wronskian qtilde =
        (LaurentPolynomial.derivative' K).wronskian p ∧
      Submodule.span K (Set.range qtilde) = Submodule.span K (Set.range p)) :=
  ⟨LaurentPolynomial.exists_distinct_degree_wronskian_eq hp,
    LaurentPolynomial.exists_distinct_minDegree_wronskian_eq hp⟩

private lemma example13_coeff_C_mul_T {K : Type*} [CommRing K] (k : ℤ) (a : K) (m : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T m : K[T;T⁻¹]).coeff k =
      if m = k then a else 0 := by
  rw [LaurentPolynomial.coeff_C_mul, ← mul_one (LaurentPolynomial.T m : K[T;T⁻¹]),
    LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_one]
  by_cases hm : m = k
  · simp [hm]
  · have hne : k - m ≠ 0 := by omega
    simp [hm, hne]

private lemma example13_p_wronskian (K : Type*) [Field K] [CharZero K] :
    let p : Fin 3 → K[T;T⁻¹] :=
      ![LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-1),
        LaurentPolynomial.T 2 + LaurentPolynomial.T 1 - LaurentPolynomial.T (-2),
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-2)]
    (LaurentPolynomial.derivative' K).wronskian p =
      2 - 6 * LaurentPolynomial.T (-1) - 24 * LaurentPolynomial.T (-2) -
        16 * LaurentPolynomial.T (-3) + 12 * LaurentPolynomial.T (-5) ∧
    (LaurentPolynomial.derivative' K).wronskian p ≠
      2 - 3 * LaurentPolynomial.T (-1) - 12 * LaurentPolynomial.T (-2) -
        8 * LaurentPolynomial.T (-3) + 6 * LaurentPolynomial.T (-5) ∧
    LaurentPolynomial.derivative (p 1) =
      2 * LaurentPolynomial.T 1 + 1 + 2 * LaurentPolynomial.T (-3) ∧
    LaurentPolynomial.derivative (p 1) ≠
      2 * LaurentPolynomial.T 1 + 1 + 2 * LaurentPolynomial.T (-2) ∧
    LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 1)) =
      2 - 6 * LaurentPolynomial.T (-4) := by
  intro p
  have hp0_eq : p 0 = LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-1) := rfl
  have hp1_eq : p 1 =
      LaurentPolynomial.T 2 + LaurentPolynomial.T 1 - LaurentPolynomial.T (-2) := rfl
  have hp2_eq : p 2 = LaurentPolynomial.T 1 + LaurentPolynomial.T (-2) := rfl
  have hd_C_mul_T : ∀ (a : K) (m : ℤ),
      LaurentPolynomial.derivative (LaurentPolynomial.C a * LaurentPolynomial.T m) =
        LaurentPolynomial.C (a * (m : K)) * LaurentPolynomial.T (m - 1) :=
    fun a m ↦ LaurentPolynomial.derivative_C_mul_T a m
  have hd0 : LaurentPolynomial.derivative (p 0) =
      LaurentPolynomial.C 2 * LaurentPolynomial.T 1 -
        LaurentPolynomial.C 1 * LaurentPolynomial.T (-2) := by
    rw [hp0_eq, map_add, map_sub, LaurentPolynomial.derivative_T,
      LaurentPolynomial.derivative_one, LaurentPolynomial.derivative_T]
    simp only [Int.reduceSub, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
      map_ofNat, map_one, one_mul, sub_zero]
    ring
  have hdd0 : LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 0)) =
      LaurentPolynomial.C 2 + LaurentPolynomial.C 2 * LaurentPolynomial.T (-3) := by
    rw [hd0, map_sub, hd_C_mul_T, hd_C_mul_T]
    simp only [Int.reduceSub, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      one_mul, mul_one, LaurentPolynomial.T_zero, map_neg]
    ring
  have hd1 : LaurentPolynomial.derivative (p 1) =
      LaurentPolynomial.C 2 * LaurentPolynomial.T 1 + LaurentPolynomial.C 1 +
        LaurentPolynomial.C 2 * LaurentPolynomial.T (-3) := by
    rw [hp1_eq, map_sub, map_add, LaurentPolynomial.derivative_T,
      LaurentPolynomial.derivative_T, LaurentPolynomial.derivative_T]
    simp only [Int.reduceSub, Int.cast_ofNat, Int.cast_one, Int.cast_neg,
      LaurentPolynomial.T_zero, map_ofNat, map_one]
    ring
  have hp1_d : LaurentPolynomial.derivative (p 1) =
      2 * LaurentPolynomial.T 1 + 1 + 2 * LaurentPolynomial.T (-3) := by
    rw [hd1, map_ofNat LaurentPolynomial.C 2, map_one LaurentPolynomial.C]
  have hp1_d_ne : LaurentPolynomial.derivative (p 1) ≠
      2 * LaurentPolynomial.T 1 + 1 + 2 * LaurentPolynomial.T (-2) := by
    intro heq
    rw [hp1_d] at heq
    have hcoeff := congrArg (fun f : K[T;T⁻¹] ↦ f.coeff (-3)) heq
    have hC1 : (1 : K[T;T⁻¹]).coeff (-3) = 0 := by
      rw [LaurentPolynomial.coeff_one]
      simp
    rw [← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 2] at hcoeff
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff
    rw [hC1, example13_coeff_C_mul_T (-3) 2 1, example13_coeff_C_mul_T (-3) 2 (-3),
      example13_coeff_C_mul_T (-3) 2 (-2)] at hcoeff
    norm_num at hcoeff
  have hdd1 : LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 1)) =
      2 - 6 * LaurentPolynomial.T (-4) := by
    rw [hd1, map_add, map_add, hd_C_mul_T, LaurentPolynomial.derivative_C, hd_C_mul_T]
    simp only [Int.reduceSub, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      add_zero, LaurentPolynomial.T_zero, mul_one, mul_neg, map_neg, map_mul, map_ofNat]
    ring
  have hd2 : LaurentPolynomial.derivative (p 2) =
      LaurentPolynomial.C 1 - LaurentPolynomial.C 2 * LaurentPolynomial.T (-3) := by
    rw [hp2_eq, map_add, LaurentPolynomial.derivative_T, LaurentPolynomial.derivative_T]
    simp only [Int.reduceSub, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      LaurentPolynomial.T_zero, map_one, map_ofNat]
    ring
  have hdd2 : LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 2)) =
      LaurentPolynomial.C 6 * LaurentPolynomial.T (-4) := by
    rw [hd2, map_sub, LaurentPolynomial.derivative_C, zero_sub, hd_C_mul_T]
    simp only [Int.reduceSub, Int.cast_neg, Int.cast_ofNat, mul_neg, map_neg, map_mul, map_ofNat]
    ring
  have hp_w : (LaurentPolynomial.derivative' K).wronskian p =
      2 - 6 * LaurentPolynomial.T (-1) - 24 * LaurentPolynomial.T (-2) -
        16 * LaurentPolynomial.T (-3) + 12 * LaurentPolynomial.T (-5) := by
    rw [laurent_wronskian_fin_three, hdd0, hd0, hdd1, hd1, hdd2, hd2,
      hp0_eq, hp1_eq, hp2_eq]
    rw [map_ofNat LaurentPolynomial.C 2, map_ofNat LaurentPolynomial.C 6,
      map_one LaurentPolynomial.C]
    ring_nf
    simp only [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    ring_nf
  have hp_ne_halved : (LaurentPolynomial.derivative' K).wronskian p ≠
      2 - 3 * LaurentPolynomial.T (-1) - 12 * LaurentPolynomial.T (-2) -
        8 * LaurentPolynomial.T (-3) + 6 * LaurentPolynomial.T (-5) := by
    intro heq
    rw [hp_w] at heq
    have hcoeff := congrArg (fun f : K[T;T⁻¹] ↦ f.coeff (-1)) heq
    have hC_const : ∀ (a : K), (LaurentPolynomial.C a : K[T;T⁻¹]).coeff (-1) = 0 := fun a ↦ by
      rw [← mul_one (LaurentPolynomial.C a : K[T;T⁻¹]), LaurentPolynomial.coeff_C_mul,
        LaurentPolynomial.coeff_one]
      simp
    rw [← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 2,
      ← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 6,
      ← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 24,
      ← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 16,
      ← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 12,
      ← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 3,
      ← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 8] at hcoeff
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply] at hcoeff
    rw [hC_const 2, example13_coeff_C_mul_T (-1) 6 (-1),
      example13_coeff_C_mul_T (-1) 24 (-2), example13_coeff_C_mul_T (-1) 16 (-3),
      example13_coeff_C_mul_T (-1) 12 (-5), example13_coeff_C_mul_T (-1) 3 (-1),
      example13_coeff_C_mul_T (-1) 12 (-2), example13_coeff_C_mul_T (-1) 8 (-3),
      example13_coeff_C_mul_T (-1) 6 (-5)] at hcoeff
    norm_num at hcoeff
  exact ⟨hp_w, hp_ne_halved, hp1_d, hp1_d_ne, hdd1⟩

private lemma example13_q_max (K : Type*) [Field K] [CharZero K] :
    let p : Fin 3 → K[T;T⁻¹] :=
      ![LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-1),
        LaurentPolynomial.T 2 + LaurentPolynomial.T 1 - LaurentPolynomial.T (-2),
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-2)]
    let q : Fin 3 → K[T;T⁻¹] :=
      ![LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-1),
        LaurentPolynomial.T 1 + 1 - LaurentPolynomial.T (-1) - LaurentPolynomial.T (-2),
        -1 + LaurentPolynomial.T (-1) + 2 * LaurentPolynomial.T (-2)]
    (q 1 = p 1 - p 0 ∧ q 2 = p 2 - q 1) ∧
    (LaurentPolynomial.derivative' K).wronskian q =
      (LaurentPolynomial.derivative' K).wronskian p ∧
    (∀ i : Fin 3, (q i).maxIntDegree = ![2, 1, 0] i) ∧
    Function.Injective (fun i ↦ (q i).maxIntDegree) ∧
    Submodule.span K (Set.range q) = Submodule.span K (Set.range p) := by
  intro p q
  have hq1_eq : q 1 = p 1 - p 0 := by simp [p, q]; ring
  have hq2_eq : q 2 = p 2 - q 1 := by simp [p, q]; ring
  let s1 : Fin 3 → K[T;T⁻¹] := Function.update p 1 (p 1 - p 0)
  have hq_step : q = Function.update s1 2 (s1 2 - s1 1) := by
    ext i; fin_cases i <;> simp [s1, p, q, hq1_eq, hq2_eq]
  have hq_w : (LaurentPolynomial.derivative' K).wronskian q =
      (LaurentPolynomial.derivative' K).wronskian p := by
    rw [hq_step, wronskian_column_sub s1 (by decide : (1 : Fin 3) ≠ 2)]
    exact wronskian_column_sub p (by decide : (0 : Fin 3) ≠ 1)
  have hq_span : Submodule.span K (Set.range q) = Submodule.span K (Set.range p) := by
    rw [hq_step, span_update_sub s1 (by decide : (1 : Fin 3) ≠ 2)]
    exact span_update_sub p (by decide : (0 : Fin 3) ≠ 1)
  have hq_max : ∀ i : Fin 3, (q i).maxIntDegree = ![2, 1, 0] i := by
    have hdeg_split : ∀ {f g : K[T;T⁻¹]} {m : ℤ} (hm : g.degree < (m : WithBot ℤ))
        (hf : f.degree = (m : WithBot ℤ)), (f + g).maxIntDegree = m := by
      intro f g m hm hf
      have hfg : (f + g).degree = (m : WithBot ℤ) := by
        rw [LaurentPolynomial.degree_add_eq_left_of_lt (hm.trans_eq hf.symm), hf]
      have hne : f + g ≠ 0 := fun h0 ↦ by
        rw [h0, LaurentPolynomial.degree_zero] at hfg; exact WithBot.bot_ne_coe hfg
      exact WithBot.coe_injective ((LaurentPolynomial.degree_eq_maxIntDegree hne).symm.trans hfg)
    intro i; fin_cases i
    · change (q 0).maxIntDegree = 2
      have hq0 : q 0 = LaurentPolynomial.T 2 + (-1 + LaurentPolynomial.T (-1)) := by
        simp [q]; ring
      have hlt : ((-1 + LaurentPolynomial.T (-1) : K[T;T⁻¹])).degree < (2 : WithBot ℤ) := by
        refine (LaurentPolynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · rw [LaurentPolynomial.degree_neg]
          exact (LaurentPolynomial.degree_C_le 1).trans_lt (by decide)
        · rw [LaurentPolynomial.degree_T]; exact by decide
      rw [hq0]; exact hdeg_split hlt (LaurentPolynomial.degree_T (R := K) 2)
    · change (q 1).maxIntDegree = 1
      have hq1' : q 1 =
          LaurentPolynomial.T 1 + (1 - LaurentPolynomial.T (-1) - LaurentPolynomial.T (-2)) := by
        simp [q]; ring
      have hlt : ((1 - LaurentPolynomial.T (-1) - LaurentPolynomial.T (-2) : K[T;T⁻¹])).degree <
          (1 : WithBot ℤ) := by
        refine (LaurentPolynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · refine (LaurentPolynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
          · exact (LaurentPolynomial.degree_C_le 1).trans_lt (by decide)
          · rw [LaurentPolynomial.degree_T]; exact by decide
        · rw [LaurentPolynomial.degree_T]; exact by decide
      rw [hq1']; exact hdeg_split hlt (LaurentPolynomial.degree_T (R := K) 1)
    · change (q 2).maxIntDegree = 0
      have hq2' : q 2 = -1 + (LaurentPolynomial.T (-1) + 2 * LaurentPolynomial.T (-2)) := by
        simp [q]; ring
      have hdeg0 : ((-1 : K[T;T⁻¹])).degree = ((0 : ℤ) : WithBot ℤ) := by
        rw [LaurentPolynomial.degree_neg, ← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T]
      have hlt : ((LaurentPolynomial.T (-1) + 2 * LaurentPolynomial.T (-2) : K[T;T⁻¹])).degree <
          (0 : WithBot ℤ) := by
        refine (LaurentPolynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · rw [LaurentPolynomial.degree_T]; exact by decide
        · rw [← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 2,
            LaurentPolynomial.degree_C_mul_T (-2) 2 (by norm_num)]
          exact by decide
      rw [hq2']; exact hdeg_split hlt hdeg0
  have hq_inj : Function.Injective (fun i ↦ (q i).maxIntDegree) := by
    intro i j hij
    dsimp only at hij
    rw [hq_max i, hq_max j] at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact ⟨⟨hq1_eq, hq2_eq⟩, hq_w, hq_max, hq_inj, hq_span⟩

private lemma example13_qtilde_min (K : Type*) [Field K] [CharZero K] :
    let p : Fin 3 → K[T;T⁻¹] :=
      ![LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-1),
        LaurentPolynomial.T 2 + LaurentPolynomial.T 1 - LaurentPolynomial.T (-2),
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-2)]
    let qtilde : Fin 3 → K[T;T⁻¹] :=
      ![LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-1),
        2 * LaurentPolynomial.T 1 + LaurentPolynomial.T 2,
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-2)]
    qtilde 1 = p 1 + p 2 ∧
    (LaurentPolynomial.derivative' K).wronskian qtilde =
      (LaurentPolynomial.derivative' K).wronskian p ∧
    (∀ i : Fin 3, (qtilde i).minIntDegree = ![-1, 1, -2] i) ∧
    Function.Injective (fun i ↦ (qtilde i).minIntDegree) ∧
    Submodule.span K (Set.range qtilde) = Submodule.span K (Set.range p) := by
  intro p qtilde
  have hqt1_eq : qtilde 1 = p 1 + p 2 := by simp [p, qtilde]; ring
  have hqt_step : qtilde = Function.update p 1 (p 1 + p 2) := by
    ext i; fin_cases i <;> simp [p, qtilde, hqt1_eq]
  have hqt_w : (LaurentPolynomial.derivative' K).wronskian qtilde =
      (LaurentPolynomial.derivative' K).wronskian p := by
    rw [hqt_step]; exact wronskian_column_add p (by decide : (2 : Fin 3) ≠ 1)
  have hqt_span : Submodule.span K (Set.range qtilde) = Submodule.span K (Set.range p) := by
    rw [hqt_step]; exact span_update_add p (by decide : (2 : Fin 3) ≠ 1)
  have hqt_min : ∀ i : Fin 3, (qtilde i).minIntDegree = ![-1, 1, -2] i := by
    have hmin_split : ∀ {f g : K[T;T⁻¹]} {m : ℤ} (hm : (m : WithTop ℤ) < g.minDegree)
        (hf : f.minDegree = (m : WithTop ℤ)), (f + g).minIntDegree = m := by
      intro f g m hm hf
      have hfg : (f + g).minDegree = (m : WithTop ℤ) := by
        rw [LaurentPolynomial.minDegree_add_eq_left_of_lt (hf.trans_lt hm), hf]
      have hne : f + g ≠ 0 := fun h0 ↦ by
        rw [h0, LaurentPolynomial.minDegree_zero] at hfg; exact WithTop.top_ne_coe hfg
      exact WithTop.coe_injective ((LaurentPolynomial.minDegree_eq_minIntDegree hne).symm.trans hfg)
    intro i; fin_cases i
    · have hgt : ((-1 : ℤ) : WithTop ℤ) <
          ((LaurentPolynomial.T 2 - 1 : K[T;T⁻¹])).minDegree := by
        refine lt_of_lt_of_le ?_ (LaurentPolynomial.le_minDegree_sub _ _)
        refine lt_min ?_ ?_
        · rw [LaurentPolynomial.minDegree_T]; exact by decide
        · rw [LaurentPolynomial.minDegree_one]; exact by decide
      simpa [qtilde, add_comm] using
        hmin_split hgt (LaurentPolynomial.minDegree_T (R := K) (-1))
    · have hmin1 : ((2 : K[T;T⁻¹]) * LaurentPolynomial.T 1).minDegree = ((1 : ℤ) : WithTop ℤ) := by
        rw [← map_ofNat (LaurentPolynomial.C : K →+* K[T;T⁻¹]) 2,
          LaurentPolynomial.minDegree_C_mul_T 1 2 (by norm_num)]
      have hgt : ((1 : ℤ) : WithTop ℤ) < (LaurentPolynomial.T 2 : K[T;T⁻¹]).minDegree := by
        rw [LaurentPolynomial.minDegree_T]; exact by decide
      simpa [qtilde] using hmin_split hgt hmin1
    · have hgt : ((-2 : ℤ) : WithTop ℤ) < (LaurentPolynomial.T 1 : K[T;T⁻¹]).minDegree := by
        rw [LaurentPolynomial.minDegree_T]; exact by decide
      simpa [qtilde, add_comm] using
        hmin_split hgt (LaurentPolynomial.minDegree_T (R := K) (-2))
  have hqt_inj : Function.Injective (fun i ↦ (qtilde i).minIntDegree) := by
    intro i j hij
    dsimp only at hij
    rw [hqt_min i, hqt_min j] at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact ⟨hqt1_eq, hqt_w, hqt_min, hqt_inj, hqt_span⟩

/-- **Example 13**: for
`p = ![T 2 - 1 + T (-1), T 2 + T 1 - T (-2), T 1 + T (-2)]` over a characteristic-zero field `K`:
the true Wronskian is `2 - 6 * T (-1) - 24 * T (-2) - 16 * T (-3) + 12 * T (-5)` (disagreeing with
the source's halved nonconstant terms), the max-degree reduction `q` has distinct `maxIntDegree`s
`![2, 1, 0]`, and the min-degree reduction `qtilde` has distinct `minIntDegree`s `![-1, 1, -2]`. -/
theorem example13_laurent_reductions (K : Type*) [Field K] [CharZero K] :
    let p : Fin 3 → K[T;T⁻¹] :=
      ![LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-1),
        LaurentPolynomial.T 2 + LaurentPolynomial.T 1 - LaurentPolynomial.T (-2),
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-2)]
    let q : Fin 3 → K[T;T⁻¹] :=
      ![LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-1),
        LaurentPolynomial.T 1 + 1 - LaurentPolynomial.T (-1) - LaurentPolynomial.T (-2),
        -1 + LaurentPolynomial.T (-1) + 2 * LaurentPolynomial.T (-2)]
    let qtilde : Fin 3 → K[T;T⁻¹] :=
      ![LaurentPolynomial.T 2 - 1 + LaurentPolynomial.T (-1),
        2 * LaurentPolynomial.T 1 + LaurentPolynomial.T 2,
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-2)]
    (LaurentPolynomial.derivative' K).wronskian p =
      2 - 6 * LaurentPolynomial.T (-1) - 24 * LaurentPolynomial.T (-2) -
        16 * LaurentPolynomial.T (-3) + 12 * LaurentPolynomial.T (-5) ∧
    (LaurentPolynomial.derivative' K).wronskian p ≠
      2 - 3 * LaurentPolynomial.T (-1) - 12 * LaurentPolynomial.T (-2) -
        8 * LaurentPolynomial.T (-3) + 6 * LaurentPolynomial.T (-5) ∧
    LaurentPolynomial.derivative (p 1) =
      2 * LaurentPolynomial.T 1 + 1 + 2 * LaurentPolynomial.T (-3) ∧
    LaurentPolynomial.derivative (p 1) ≠
      2 * LaurentPolynomial.T 1 + 1 + 2 * LaurentPolynomial.T (-2) ∧
    LaurentPolynomial.derivative (LaurentPolynomial.derivative (p 1)) =
      2 - 6 * LaurentPolynomial.T (-4) ∧
    (q 1 = p 1 - p 0 ∧ q 2 = p 2 - q 1) ∧
    (LaurentPolynomial.derivative' K).wronskian q =
      (LaurentPolynomial.derivative' K).wronskian p ∧
    (∀ i : Fin 3, (q i).maxIntDegree = ![2, 1, 0] i) ∧
    Function.Injective (fun i ↦ (q i).maxIntDegree) ∧
    Submodule.span K (Set.range q) = Submodule.span K (Set.range p) ∧
    qtilde 1 = p 1 + p 2 ∧
    (LaurentPolynomial.derivative' K).wronskian qtilde =
      (LaurentPolynomial.derivative' K).wronskian p ∧
    (∀ i : Fin 3, (qtilde i).minIntDegree = ![-1, 1, -2] i) ∧
    Function.Injective (fun i ↦ (qtilde i).minIntDegree) ∧
    Submodule.span K (Set.range qtilde) = Submodule.span K (Set.range p) := by
  obtain ⟨hp_w, hp_ne, hp1_d, hp1_d_ne, hp1_dd⟩ := example13_p_wronskian K
  obtain ⟨hq_eq, hq_w, hq_max, hq_inj, hq_span⟩ := example13_q_max K
  obtain ⟨hqt1_eq, hqt_w, hqt_min, hqt_inj, hqt_span⟩ := example13_qtilde_min K
  exact ⟨hp_w, hp_ne, hp1_d, hp1_d_ne, hp1_dd, hq_eq, hq_w, hq_max, hq_inj, hq_span,
    hqt1_eq, hqt_w, hqt_min, hqt_inj, hqt_span⟩

/-- **Proposition 14**: over a characteristic-zero field `K`, for any
tuple `q : Fin n → K[T;T⁻¹]`, pairwise distinct `degree`s `d i` yield exact Wronskian `degree`
`∑ i, d i - n.choose 2`, and pairwise distinct `minDegree`s `e i` yield exact Wronskian
`minDegree` `∑ i, e i - n.choose 2`. -/
theorem proposition14_wronskian_degrees {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (q : Fin n → K[T;T⁻¹]) :
    (∀ d : Fin n → ℤ, (∀ i, (q i).degree = (d i : WithBot ℤ)) → Function.Injective d →
      ((LaurentPolynomial.derivative' K).wronskian q).degree =
        ((∑ i, d i - (n.choose 2 : ℤ) : ℤ) : WithBot ℤ)) ∧
    (∀ e : Fin n → ℤ, (∀ i, (q i).minDegree = (e i : WithTop ℤ)) → Function.Injective e →
      ((LaurentPolynomial.derivative' K).wronskian q).minDegree =
        ((∑ i, e i - (n.choose 2 : ℤ) : ℤ) : WithTop ℤ)) :=
  ⟨fun _ hd hinj ↦ LaurentPolynomial.degree_wronskian_of_injective hd hinj,
    fun _ he hinj ↦ LaurentPolynomial.minDegree_wronskian_of_injective he hinj⟩

private lemma degree_le_of_mem_span {K : Type*} [Field K] {s : Set K[T;T⁻¹]} {m : WithBot ℤ}
    (hs : ∀ g ∈ s, g.degree ≤ m) {w : K[T;T⁻¹]} (hw : w ∈ Submodule.span K s) :
    w.degree ≤ m := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => simp
  | add _ _ _ _ ha hb => exact (LaurentPolynomial.degree_add_le _ _).trans (max_le ha hb)
  | smul c _ _ ha =>
    rw [LaurentPolynomial.smul_eq_C_mul]
    exact (LaurentPolynomial.degree_mul_le _ _).trans
      (by simpa using add_le_add (LaurentPolynomial.degree_C_le c) ha)

private lemma le_minDegree_of_mem_span {K : Type*} [Field K] {s : Set K[T;T⁻¹]} {m : WithTop ℤ}
    (hs : ∀ g ∈ s, m ≤ g.minDegree) {w : K[T;T⁻¹]} (hw : w ∈ Submodule.span K s) :
    m ≤ w.minDegree := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => simp
  | add _ _ _ _ ha hb => exact (le_min ha hb).trans (LaurentPolynomial.le_minDegree_add _ _)
  | smul c _ _ ha =>
    rw [LaurentPolynomial.smul_eq_C_mul]
    exact le_trans (by simpa using add_le_add (LaurentPolynomial.zero_le_minDegree_C c) ha)
      (LaurentPolynomial.le_minDegree_mul _ _)

/-- **Lemma 15**: over any field `K`, any `K`-linearly independent Laurent
tuple `p : Fin n → K[T;T⁻¹]` yields coupled column-reduced tuples `q` and `qtilde` with all
properties of Proposition 12 (including equal `sup` maximum degree and `inf` minimum degree,
distinct `maxIntDegree`s, distinct `minIntDegree`s, preserved Wronskians, and preserved `K`-span)
satisfying `(qtilde i).minIntDegree ≤ (qtilde i).maxIntDegree ≤ (q i).maxIntDegree` for all `i`.
-/
theorem lemma15_coupled_distinct_degrees {K : Type*} [Field K] {n : ℕ}
    {p : Fin n → K[T;T⁻¹]} (hp : LinearIndependent K p) :
    ∃ q qtilde : Fin n → K[T;T⁻¹],
      Finset.univ.sup (fun i ↦ (q i).degree) = Finset.univ.sup (fun i ↦ (p i).degree) ∧
      Finset.univ.inf (fun i ↦ (qtilde i).minDegree) =
        Finset.univ.inf (fun i ↦ (p i).minDegree) ∧
      (∀ i, q i ≠ 0) ∧
      (∀ i, qtilde i ≠ 0) ∧
      Function.Injective (fun i ↦ (q i).maxIntDegree) ∧
      Function.Injective (fun i ↦ (qtilde i).minIntDegree) ∧
      (∀ i, (qtilde i).minIntDegree ≤ (qtilde i).maxIntDegree) ∧
      (∀ i, (qtilde i).maxIntDegree ≤ (q i).maxIntDegree) ∧
      (LaurentPolynomial.derivative' K).wronskian q =
        (LaurentPolynomial.derivative' K).wronskian p ∧
      (LaurentPolynomial.derivative' K).wronskian qtilde =
        (LaurentPolynomial.derivative' K).wronskian p ∧
      Submodule.span K (Set.range q) = Submodule.span K (Set.range p) ∧
      Submodule.span K (Set.range qtilde) = Submodule.span K (Set.range p) := by
  obtain ⟨q, qtilde, hq_ne, hqt_ne, hq_inj, hqt_inj, hle1, hle2, hw_q, hw_qt,
    hspan_q, hspan_qt⟩ := LaurentPolynomial.exists_coupled_degree_minDegree_wronskian_eq hp
  have hsup : Finset.univ.sup (fun i ↦ (q i).degree) = Finset.univ.sup (fun i ↦ (p i).degree) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
    · have hmem : q i ∈ Submodule.span K (Set.range p) :=
        hspan_q ▸ Submodule.subset_span (Set.mem_range.mpr ⟨i, rfl⟩)
      refine degree_le_of_mem_span (fun _ hy ↦ ?_) hmem
      obtain ⟨j, rfl⟩ := hy
      exact Finset.le_sup (f := fun k ↦ (p k).degree) (Finset.mem_univ j)
    · have hmem : p i ∈ Submodule.span K (Set.range q) :=
        hspan_q.symm ▸ Submodule.subset_span (Set.mem_range.mpr ⟨i, rfl⟩)
      refine degree_le_of_mem_span (fun _ hy ↦ ?_) hmem
      obtain ⟨j, rfl⟩ := hy
      exact Finset.le_sup (f := fun k ↦ (q k).degree) (Finset.mem_univ j)
  have hinf : Finset.univ.inf (fun i ↦ (qtilde i).minDegree) =
      Finset.univ.inf (fun i ↦ (p i).minDegree) := by
    refine le_antisymm (Finset.le_inf fun i _ ↦ ?_) (Finset.le_inf fun i _ ↦ ?_)
    · have hmem : p i ∈ Submodule.span K (Set.range qtilde) :=
        hspan_qt.symm ▸ Submodule.subset_span (Set.mem_range.mpr ⟨i, rfl⟩)
      refine le_minDegree_of_mem_span (fun _ hy ↦ ?_) hmem
      obtain ⟨j, rfl⟩ := hy
      exact Finset.inf_le (f := fun k ↦ (qtilde k).minDegree) (Finset.mem_univ j)
    · have hmem : qtilde i ∈ Submodule.span K (Set.range p) :=
        hspan_qt ▸ Submodule.subset_span (Set.mem_range.mpr ⟨i, rfl⟩)
      refine le_minDegree_of_mem_span (fun _ hy ↦ ?_) hmem
      obtain ⟨j, rfl⟩ := hy
      exact Finset.inf_le (f := fun k ↦ (p k).minDegree) (Finset.mem_univ j)
  exact ⟨q, qtilde, hsup, hinf, hq_ne, hqt_ne, hq_inj, hqt_inj, hle1, hle2,
    hw_q, hw_qt, hspan_q, hspan_qt⟩

/-- **Proposition 16**: over a characteristic-zero field `K`, if
`p : Fin n → K[T;T⁻¹]` has nonzero constant Wronskian `C c` and `q, qtilde` are reduced tuples
with distinct `maxIntDegree`s and distinct `minIntDegree`s satisfying
`(qtilde i).minIntDegree ≤ (q i).maxIntDegree` and preserving the Wronskian, then
`∑ i, (q i).maxIntDegree = n.choose 2`, `∑ i, (qtilde i).minIntDegree = n.choose 2`, and
`(q i).maxIntDegree = (qtilde i).minIntDegree` for every `i`. -/
theorem proposition16_sum_and_eq_degrees {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (p q qtilde : Fin n → K[T;T⁻¹]) {c : K} (hc : c ≠ 0)
    (hw : (LaurentPolynomial.derivative' K).wronskian p = LaurentPolynomial.C c)
    (hq_ne : ∀ i, q i ≠ 0) (hqt_ne : ∀ i, qtilde i ≠ 0)
    (hq_inj : Function.Injective (fun i ↦ (q i).maxIntDegree))
    (hqt_inj : Function.Injective (fun i ↦ (qtilde i).minIntDegree))
    (hle : ∀ i, (qtilde i).minIntDegree ≤ (q i).maxIntDegree)
    (hw_q : (LaurentPolynomial.derivative' K).wronskian q =
      (LaurentPolynomial.derivative' K).wronskian p)
    (hw_qt : (LaurentPolynomial.derivative' K).wronskian qtilde =
      (LaurentPolynomial.derivative' K).wronskian p) :
    (∑ i : Fin n, (q i).maxIntDegree = (n.choose 2 : ℤ) ∧
      ∑ i : Fin n, (qtilde i).minIntDegree = (n.choose 2 : ℤ)) ∧
    ∀ i : Fin n, (q i).maxIntDegree = (qtilde i).minIntDegree := by
  have hdeg := (proposition14_wronskian_degrees q).1 (fun i ↦ (q i).maxIntDegree)
    (fun i ↦ LaurentPolynomial.degree_eq_maxIntDegree (hq_ne i)) hq_inj
  rw [hw_q, hw, LaurentPolynomial.degree_C hc] at hdeg
  have hsum_d : ∑ i : Fin n, (q i).maxIntDegree = (n.choose 2 : ℤ) :=
    sub_eq_zero.mp (by exact_mod_cast hdeg.symm)
  have hmin := (proposition14_wronskian_degrees qtilde).2 (fun i ↦ (qtilde i).minIntDegree)
    (fun i ↦ LaurentPolynomial.minDegree_eq_minIntDegree (hqt_ne i)) hqt_inj
  rw [hw_qt, hw, LaurentPolynomial.minDegree_C hc] at hmin
  have hsum_e : ∑ i : Fin n, (qtilde i).minIntDegree = (n.choose 2 : ℤ) :=
    sub_eq_zero.mp (by exact_mod_cast hmin.symm)
  have heq_sum : ∑ i : Fin n, (qtilde i).minIntDegree = ∑ i : Fin n, (q i).maxIntDegree :=
    hsum_e.trans hsum_d.symm
  refine ⟨⟨hsum_d, hsum_e⟩, fun i ↦ ?_⟩
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp heq_sum i (Finset.mem_univ i)).symm

private lemma linearIndependent_of_injective_maxIntDegree {K : Type*} [Field K] {n : ℕ}
    {q : Fin n → K[T;T⁻¹]} (hq_ne : ∀ i, q i ≠ 0)
    (hq_inj : Function.Injective (fun i ↦ (q i).maxIntDegree)) :
    LinearIndependent K q := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra! hne
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hs_ne : s.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hne
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
    Finset.exists_max_image s (fun i ↦ (q i).maxIntDegree) hs_ne
  have ha₀ : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hsum_s : (∑ i ∈ s, a i • q i) = 0 := by
    rw [← ha]
    exact Finset.sum_subset (Finset.filter_subset (fun i ↦ a i ≠ 0) Finset.univ) fun i _ his ↦ by
      have hai : a i = 0 := by
        by_contra h
        exact his (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [hai]
  rw [← Finset.add_sum_erase s (fun i ↦ a i • q i) hi₀_mem] at hsum_s
  have hlead_deg : (a i₀ • q i₀).degree = ((q i₀).maxIntDegree : WithBot ℤ) := by
    by_cases h0 : a i₀ • q i₀ = 0
    · exfalso; exact ha₀ (smul_eq_zero.mp h0 |>.resolve_right (hq_ne i₀))
    · have hmax : (a i₀ • q i₀).maxIntDegree = (q i₀).maxIntDegree := by
        rw [LaurentPolynomial.smul_eq_C_mul]
        have heq_supp : ((LaurentPolynomial.C (a i₀) * q i₀).coeff).support =
            (q i₀).coeff.support := by
          ext k
          simp only [Finsupp.mem_support_iff, LaurentPolynomial.coeff_C_mul, ne_eq,
            mul_eq_zero, not_or]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨ha₀, h⟩⟩
        change ((LaurentPolynomial.C (a i₀) * q i₀).coeff).support.max.unbotD 0 =
          ((q i₀).coeff).support.max.unbotD 0
        rw [heq_supp]
      exact (LaurentPolynomial.degree_eq_maxIntDegree h0).trans (by rw [hmax])
  have hrest_lt : (∑ i ∈ s.erase i₀, a i • q i).degree < ((q i₀).maxIntDegree : WithBot ℤ) := by
    refine (LaurentPolynomial.degree_sum_le (s.erase i₀) _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi ↦ ?_
    have hi_s : i ∈ s := Finset.mem_of_mem_erase hi
    have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hai : a i ≠ 0 := (Finset.mem_filter.mp hi_s).2
    have hle_deg : (a i • q i).degree ≤ ((q i).maxIntDegree : WithBot ℤ) := by
      rw [LaurentPolynomial.smul_eq_C_mul]
      refine (LaurentPolynomial.degree_mul_le _ _).trans ?_
      rw [LaurentPolynomial.degree_eq_maxIntDegree (hq_ne i)]
      simpa using add_le_add (LaurentPolynomial.degree_C_le (a i)) le_rfl
    have hlt_max : (q i).maxIntDegree < (q i₀).maxIntDegree :=
      lt_of_le_of_ne (hi₀_max i hi_s) (hq_inj.ne hne_i)
    exact hle_deg.trans_lt (WithBot.coe_lt_coe.mpr hlt_max)
  have hdeg_sum : (a i₀ • q i₀ + ∑ i ∈ s.erase i₀, a i • q i).degree =
      ((q i₀).maxIntDegree : WithBot ℤ) :=
    (LaurentPolynomial.degree_add_eq_left_of_lt (hrest_lt.trans_eq hlead_deg.symm)).trans hlead_deg
  rw [hsum_s, LaurentPolynomial.degree_zero] at hdeg_sum
  exact WithBot.bot_ne_coe hdeg_sum

private lemma linearIndependent_of_injective_minIntDegree {K : Type*} [Field K] {n : ℕ}
    {q : Fin n → K[T;T⁻¹]} (hq_ne : ∀ i, q i ≠ 0)
    (hq_inj : Function.Injective (fun i ↦ (q i).minIntDegree)) :
    LinearIndependent K q := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra! hne
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hs_ne : s.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hne
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
    Finset.exists_min_image s (fun i ↦ (q i).minIntDegree) hs_ne
  have ha₀ : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hsum_s : (∑ i ∈ s, a i • q i) = 0 := by
    rw [← ha]
    exact Finset.sum_subset (Finset.filter_subset (fun i ↦ a i ≠ 0) Finset.univ) fun i _ his ↦ by
      have hai : a i = 0 := by
        by_contra h
        exact his (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [hai]
  rw [← Finset.add_sum_erase s (fun i ↦ a i • q i) hi₀_mem] at hsum_s
  have htrail_deg : (a i₀ • q i₀).minDegree = ((q i₀).minIntDegree : WithTop ℤ) := by
    by_cases h0 : a i₀ • q i₀ = 0
    · exfalso; exact ha₀ (smul_eq_zero.mp h0 |>.resolve_right (hq_ne i₀))
    · have hmin : (a i₀ • q i₀).minIntDegree = (q i₀).minIntDegree := by
        rw [LaurentPolynomial.smul_eq_C_mul]
        have heq_supp : ((LaurentPolynomial.C (a i₀) * q i₀).coeff).support =
            (q i₀).coeff.support := by
          ext k
          simp only [Finsupp.mem_support_iff, LaurentPolynomial.coeff_C_mul, ne_eq,
            mul_eq_zero, not_or]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨ha₀, h⟩⟩
        rw [LaurentPolynomial.minIntDegree_def, LaurentPolynomial.minIntDegree_def,
          LaurentPolynomial.minDegree_def, LaurentPolynomial.minDegree_def, heq_supp]
      exact (LaurentPolynomial.minDegree_eq_minIntDegree h0).trans (by rw [hmin])
  have hrest_gt : ((q i₀).minIntDegree : WithTop ℤ) < (∑ i ∈ s.erase i₀, a i • q i).minDegree := by
    refine lt_of_lt_of_le ?_ (LaurentPolynomial.le_minDegree_sum (s.erase i₀) _)
    refine (Finset.lt_inf_iff (WithTop.coe_lt_top _)).2 fun i hi ↦ ?_
    have hi_s : i ∈ s := Finset.mem_of_mem_erase hi
    have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hai : a i ≠ 0 := (Finset.mem_filter.mp hi_s).2
    have hge_deg : ((q i).minIntDegree : WithTop ℤ) ≤ (a i • q i).minDegree := by
      rw [LaurentPolynomial.smul_eq_C_mul]
      refine le_trans ?_ (LaurentPolynomial.le_minDegree_mul _ _)
      rw [LaurentPolynomial.minDegree_eq_minIntDegree (hq_ne i)]
      simpa using add_le_add (LaurentPolynomial.zero_le_minDegree_C (a i)) le_rfl
    have hlt_min : (q i₀).minIntDegree < (q i).minIntDegree :=
      lt_of_le_of_ne (hi₀_min i hi_s) (hq_inj.ne hne_i).symm
    exact (WithTop.coe_lt_coe.mpr hlt_min).trans_le hge_deg
  have hmin_sum : (a i₀ • q i₀ + ∑ i ∈ s.erase i₀, a i • q i).minDegree =
      ((q i₀).minIntDegree : WithTop ℤ) :=
    (LaurentPolynomial.minDegree_add_eq_left_of_lt (htrail_deg.symm ▸ hrest_gt)).trans htrail_deg
  rw [hsum_s, LaurentPolynomial.minDegree_zero] at hmin_sum
  exact WithTop.top_ne_coe hmin_sum

/-- **Proposition 17**: if `q, qtilde : Fin n → K[T;T⁻¹]` span the same
`K`-subspace as a `K`-linearly independent tuple `p` and have pairwise distinct matching
`maxIntDegree`s and `minIntDegree`s `d i`, then `{T (d i) | i : Fin n}` is a `K`-basis of
`Submodule.span K (Set.range p)`. -/
theorem proposition17_monomial_basis {K : Type*} [Field K] {n : ℕ}
    (p q qtilde : Fin n → K[T;T⁻¹]) (hp : LinearIndependent K p) (d : Fin n → ℤ)
    (hq_ne : ∀ i, q i ≠ 0) (hqt_ne : ∀ i, qtilde i ≠ 0)
    (hq_deg : ∀ i, (q i).maxIntDegree = d i) (hqt_deg : ∀ i, (qtilde i).minIntDegree = d i)
    (hd_inj : Function.Injective d)
    (hspan_q : Submodule.span K (Set.range q) = Submodule.span K (Set.range p))
    (hspan_qt : Submodule.span K (Set.range qtilde) = Submodule.span K (Set.range p)) :
    LinearIndependent K (fun i : Fin n ↦ (LaurentPolynomial.T (d i) : K[T;T⁻¹])) ∧
    Submodule.span K (Set.range fun i : Fin n ↦ (LaurentPolynomial.T (d i) : K[T;T⁻¹])) =
      Submodule.span K (Set.range p) := by
  classical
  have hT_li : LinearIndependent K (fun i : Fin n ↦ (LaurentPolynomial.T (d i) : K[T;T⁻¹])) :=
    LaurentPolynomial.linearIndependent_T_of_injective hd_inj
  let V : Submodule K K[T;T⁻¹] := Submodule.span K (Set.range p)
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range p)
  have hV_dim : Module.finrank K V = n := by
    simpa [V] using finrank_span_eq_card hp
  have hq_li : LinearIndependent K q :=
    linearIndependent_of_injective_maxIntDegree hq_ne fun i j hij ↦
      hd_inj (by dsimp only at hij; rw [← hq_deg i, ← hq_deg j, hij])
  have hqt_li : LinearIndependent K qtilde :=
    linearIndependent_of_injective_minIntDegree hqt_ne fun i j hij ↦
      hd_inj (by dsimp only at hij; rw [← hqt_deg i, ← hqt_deg j, hij])
  have hT_mem : ∀ k : Fin n, (LaurentPolynomial.T (d k) : K[T;T⁻¹]) ∈ V := by
    intro k
    let S₁ : Finset (Fin n) := Finset.univ.filter fun j ↦ d j ≤ d k
    let S₂ : Finset (Fin n) := Finset.univ.filter fun j ↦ d k ≤ d j
    let A : Submodule K K[T;T⁻¹] := Submodule.span K (q '' (S₁ : Set (Fin n)))
    let B : Submodule K K[T;T⁻¹] := Submodule.span K (qtilde '' (S₂ : Set (Fin n)))
    have hA_le : A ≤ V := by
      dsimp only [V]
      rw [← hspan_q]
      exact Submodule.span_mono (Set.image_subset_range q _)
    have hB_le : B ≤ V := by
      dsimp only [V]
      rw [← hspan_qt]
      exact Submodule.span_mono (Set.image_subset_range qtilde _)
    have hAB_le : A ⊔ B ≤ V := sup_le hA_le hB_le
    have : FiniteDimensional K A := Submodule.finiteDimensional_of_le hA_le
    have : FiniteDimensional K B := Submodule.finiteDimensional_of_le hB_le
    have hA_dim : Module.finrank K A = S₁.card := by
      have hsub := hq_li.comp (Subtype.val : S₁ → Fin n) Subtype.val_injective
      have hrange : Set.range (q ∘ (Subtype.val : S₁ → Fin n)) = q '' (S₁ : Set (Fin n)) := by
        ext x; simp
      have hA_eq : A = Submodule.span K (Set.range (q ∘ (Subtype.val : S₁ → Fin n))) := by
        simp [A, hrange]
      rw [hA_eq, finrank_span_eq_card hsub, Fintype.card_coe]
    have hB_dim : Module.finrank K B = S₂.card := by
      have hsub := hqt_li.comp (Subtype.val : S₂ → Fin n) Subtype.val_injective
      have hrange :
          Set.range (qtilde ∘ (Subtype.val : S₂ → Fin n)) = qtilde '' (S₂ : Set (Fin n)) := by
        ext x; simp
      have hB_eq : B = Submodule.span K (Set.range (qtilde ∘ (Subtype.val : S₂ → Fin n))) := by
        simp [B, hrange]
      rw [hB_eq, finrank_span_eq_card hsub, Fintype.card_coe]
    have hcards : S₁.card + S₂.card = n + 1 := by
      have hunion : S₁ ∪ S₂ = Finset.univ := by
        ext j; simp [S₁, S₂, le_total]
      have hinter : S₁ ∩ S₂ = {k} := by
        ext j; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ hd_inj (le_antisymm h1 h2), fun hj ↦ hj ▸ ⟨le_rfl, le_rfl⟩⟩
      have h := Finset.card_union_add_card_inter S₁ S₂
      rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h
      exact h.symm
    have hsup_dim : Module.finrank K ↥(A ⊔ B) ≤ n :=
      (Submodule.finrank_mono hAB_le).trans_eq hV_dim
    have hdim_eq := Submodule.finrank_sup_add_finrank_inf_eq A B
    have hinf_pos : 0 < Module.finrank K ↥(A ⊓ B) := by omega
    have hinf_ne : A ⊓ B ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hinf_pos; exact Nat.lt_irrefl 0 hinf_pos
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have hv_A : v ∈ A := (Submodule.mem_inf.mp hv_mem).1
    have hv_B : v ∈ B := (Submodule.mem_inf.mp hv_mem).2
    have hA_deg : ∀ w ∈ A, w.degree ≤ (d k : WithBot ℤ) := fun w hwA ↦ by
      refine degree_le_of_mem_span (fun _ hy ↦ ?_) hwA
      obtain ⟨j, hj, rfl⟩ := hy
      have hjk : d j ≤ d k := (Finset.mem_filter.mp hj).2
      rw [LaurentPolynomial.degree_eq_maxIntDegree (hq_ne j), hq_deg j]
      exact WithBot.coe_le_coe.mpr hjk
    have hv_max : v.maxIntDegree ≤ d k := by
      have hdeg_le := hA_deg v hv_A
      rwa [LaurentPolynomial.degree_eq_maxIntDegree hv_ne, WithBot.coe_le_coe] at hdeg_le
    have hB_min : ∀ w ∈ B, (d k : WithTop ℤ) ≤ w.minDegree := fun w hwB ↦ by
      refine le_minDegree_of_mem_span (fun _ hy ↦ ?_) hwB
      obtain ⟨j, hj, rfl⟩ := hy
      have hkj : d k ≤ d j := (Finset.mem_filter.mp hj).2
      rw [LaurentPolynomial.minDegree_eq_minIntDegree (hqt_ne j), hqt_deg j]
      exact WithTop.coe_le_coe.mpr hkj
    have hv_min : d k ≤ v.minIntDegree := by
      have hdeg_ge := hB_min v hv_B
      rwa [LaurentPolynomial.minDegree_eq_minIntDegree hv_ne, WithTop.coe_le_coe] at hdeg_ge
    have hmin_eq : v.minIntDegree = d k :=
      le_antisymm ((LaurentPolynomial.minIntDegree_le_maxIntDegree v).trans hv_max) hv_min
    have hmax_eq : v.maxIntDegree = d k :=
      le_antisymm hv_max (hv_min.trans (LaurentPolynomial.minIntDegree_le_maxIntDegree v))
    have hv_mono := LaurentPolynomial.eq_C_mul_T_of_minIntDegree_eq_maxIntDegree hmin_eq hmax_eq
    have hvc_ne : v.coeff (d k) ≠ 0 :=
      hmax_eq ▸ LaurentPolynomial.coeff_maxIntDegree_ne_zero hv_ne
    have hT_eq : (LaurentPolynomial.T (d k) : K[T;T⁻¹]) = (v.coeff (d k))⁻¹ • v := by
      have hvc : (v.coeff (d k))⁻¹ •
          (LaurentPolynomial.C (v.coeff (d k)) * LaurentPolynomial.T (d k)) =
          LaurentPolynomial.T (d k) := by
        rw [LaurentPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hvc_ne, map_one, one_mul]
      calc
        (LaurentPolynomial.T (d k) : K[T;T⁻¹])
          = (v.coeff (d k))⁻¹ •
              (LaurentPolynomial.C (v.coeff (d k)) * LaurentPolynomial.T (d k)) := hvc.symm
        _ = (v.coeff (d k))⁻¹ • v := by rw [← hv_mono]
    rw [hT_eq]
    exact V.smul_mem _ (hA_le hv_A)
  refine ⟨hT_li, ?_⟩
  let W : Submodule K K[T;T⁻¹] :=
    Submodule.span K (Set.range fun i : Fin n ↦ (LaurentPolynomial.T (d i) : K[T;T⁻¹]))
  have hWV : W ≤ V := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hT_mem i)
  have hW_dim : Module.finrank K W = n := by simpa [W] using finrank_span_eq_card hT_li
  exact Submodule.eq_of_le_of_finrank_eq hWV (hW_dim.trans hV_dim.symm)

/-- Existential monomial-basis corollary of `proposition16_sum_and_eq_degrees` and
`proposition17_monomial_basis`: if `p : Fin n → K[T;T⁻¹]` is `K`-linearly independent with nonzero
constant Wronskian `C c`, then there exists an injective exponent tuple `d : Fin n → ℤ` summing to
`n.choose 2` such that `{T (d i)}` is a `K`-basis of `Submodule.span K (Set.range p)`. -/
theorem proposition17_exists_monomial_basis {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {p : Fin n → K[T;T⁻¹]} (hp : LinearIndependent K p) {c : K} (hc : c ≠ 0)
    (hw : (LaurentPolynomial.derivative' K).wronskian p = LaurentPolynomial.C c) :
    ∃ d : Fin n → ℤ,
      Function.Injective d ∧
      ∑ i, d i = (n.choose 2 : ℤ) ∧
      LinearIndependent K (fun i : Fin n ↦ (LaurentPolynomial.T (d i) : K[T;T⁻¹])) ∧
      Submodule.span K (Set.range fun i : Fin n ↦ (LaurentPolynomial.T (d i) : K[T;T⁻¹])) =
        Submodule.span K (Set.range p) := by
  obtain ⟨q, qtilde, _, _, hq_ne, hqt_ne, hq_inj, hqt_inj, hqt_le, hqt_max,
    hw_q, hw_qt, hspan_q, hspan_qt⟩ := lemma15_coupled_distinct_degrees hp
  obtain ⟨⟨hsum_d, _⟩, hed⟩ := proposition16_sum_and_eq_degrees p q qtilde hc hw
    hq_ne hqt_ne hq_inj hqt_inj (fun i ↦ (hqt_le i).trans (hqt_max i)) hw_q hw_qt
  obtain ⟨hli, hspan⟩ := proposition17_monomial_basis p q qtilde hp
    (fun i ↦ (q i).maxIntDegree) hq_ne hqt_ne (fun _ ↦ rfl) (fun i ↦ (hed i).symm)
    hq_inj hspan_q hspan_qt
  exact ⟨fun i ↦ (q i).maxIntDegree, hq_inj, hsum_d, hli, hspan⟩

/-- **Theorem 18**: over a field `K` of
characteristic zero, a `K`-linearly independent tuple `p : Fin n → K[T;T⁻¹]` has a nonzero constant
Wronskian if and only if `p i = ∑ j, C (A i j) * T (r j)` for an invertible matrix `A` and
injective integer exponents `r : Fin n → ℤ` satisfying `∑ i, r i = n.choose 2`. -/
theorem theorem18_constant_laurent_wronskian_iff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {p : Fin n → K[T;T⁻¹]} (hp : LinearIndependent K p) :
    (∃ c : K, c ≠ 0 ∧
      (LaurentPolynomial.derivative' K).wronskian p = LaurentPolynomial.C c) ↔
      ∃ (A : Matrix (Fin n) (Fin n) K) (r : Fin n → ℤ),
        IsUnit A.det ∧
        Function.Injective r ∧
        ∑ i, r i = (n.choose 2 : ℤ) ∧
        ∀ i : Fin n, p i = ∑ j : Fin n, LaurentPolynomial.C (A i j) * LaurentPolynomial.T (r j) :=
  LaurentPolynomial.exists_C_ne_zero_wronskian_iff hp

/-- **Example 19**: the Laurent triple `![T 6, T (-1), T (-2)]` has pairwise distinct exponents
`![6, -1, -2]` summing to `6 + (-1) + (-2) = 3 = 3.choose 2`, is `K`-linearly independent, and has
nonzero constant Wronskian `C (-56)`. -/
theorem example19_laurent_exponent_sum (K : Type*) [Field K] [CharZero K] :
    let r : Fin 3 → ℤ := ![6, -1, -2]
    let p : Fin 3 → K[T;T⁻¹] := fun i ↦ LaurentPolynomial.T (r i)
    Function.Injective r ∧
    ∑ i : Fin 3, r i = ((3 : ℕ).choose 2 : ℤ) ∧
    LinearIndependent K p ∧
    (LaurentPolynomial.derivative' K).wronskian p = LaurentPolynomial.C (-56) ∧
    (-56 : K) ≠ 0 := by
  intro r p
  have hp_eq : p =
      ![LaurentPolynomial.T 6, LaurentPolynomial.T (-1), LaurentPolynomial.T (-2)] := by
    ext i; fin_cases i <;> rfl
  refine ⟨by decide, by simp [r, Fin.sum_univ_three], ?_, ?_, by norm_num⟩
  · exact LaurentPolynomial.linearIndependent_T_of_injective (by decide)
  · rw [hp_eq]
    exact example11_laurent_wronskian_neg_fifty_six K

private lemma remark20_pos_exponent {n : ℕ} (hn : 2 ≤ n) (r : Fin n → ℤ)
    (hr_sum : ∑ i, r i = (n.choose 2 : ℤ)) :
    (∃ j, 0 < r j) ∧ ((∃ i, r i < 0) → (∃ i, r i < 0) ∧ (∃ j, 0 < r j)) := by
  have hpos_sum : 0 < ∑ i : Fin n, r i := by
    rw [hr_sum]
    exact_mod_cast Nat.choose_pos hn
  have hex_pos : ∃ j : Fin n, 0 < r j := by
    by_contra! hle
    have hsum_le : ∑ i : Fin n, r i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
    omega
  exact ⟨hex_pos, fun hneg ↦ ⟨hneg, hex_pos⟩⟩

private lemma remark20_large_degree (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    (M : ℤ) :
    ∃ p : Fin n → K[T;T⁻¹],
      LinearIndependent K p ∧
      (∃ c : K, c ≠ 0 ∧ (LaurentPolynomial.derivative' K).wronskian p = LaurentPolynomial.C c) ∧
      ∃ i : Fin n, M ≤ (p i).maxIntDegree := by
  let m : ℤ := max M (n : ℤ)
  have hm_n : (n : ℤ) ≤ m := le_max_right M (n : ℤ)
  have hm_M : M ≤ m := le_max_left M (n : ℤ)
  let r : Fin n → ℤ := fun i ↦
    if i.1 = 0 then m else if i.1 = n - 1 then (n - 1 : ℤ) - m else (i.1 : ℤ)
  have hr_inj : Function.Injective r := by
    intro i j hij
    dsimp only [r] at hij
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · by_cases hjL : j.1 = n - 1
      · simp only [hi0, hjL, ↓reduceIte] at hij; omega
      · simp only [hi0, hj0, hjL, ↓reduceIte] at hij
        have hj_lt := j.isLt; omega
    · by_cases hiL : i.1 = n - 1
      · simp only [hiL, hj0, ↓reduceIte] at hij; omega
      · simp only [hi0, hiL, hj0, ↓reduceIte] at hij
        have hi_lt := i.isLt; omega
    · by_cases hiL : i.1 = n - 1 <;> by_cases hjL : j.1 = n - 1
      · exact Fin.ext (hiL.trans hjL.symm)
      · simp only [hiL, hj0, hjL, ↓reduceIte] at hij; omega
      · simp only [hi0, hiL, hjL, ↓reduceIte] at hij; omega
      · simp only [hi0, hiL, hj0, hjL, ↓reduceIte] at hij
        exact Fin.ext (by omega)
  have hr_sum : ∑ i : Fin n, r i = (n.choose 2 : ℤ) := by
    let f0 : Fin n := ⟨0, by omega⟩
    let fL : Fin n := ⟨n - 1, by omega⟩
    have hf0L : f0 ≠ fL := by intro h; have := congrArg Fin.val h; simp [f0, fL] at this; omega
    have hdiff : ∑ i : Fin n, (r i - (i.1 : ℤ)) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ r i - (i.1 : ℤ))
          (Finset.mem_univ f0),
        ← Finset.add_sum_erase (Finset.univ.erase f0) (fun i : Fin n ↦ r i - (i.1 : ℤ))
          (Finset.mem_erase.mpr ⟨hf0L.symm, Finset.mem_univ fL⟩)]
      have h0 : r f0 - (f0.1 : ℤ) = m := by simp [r, f0]
      have hL : r fL - (fL.1 : ℤ) = -m := by
        have hne0 : fL.1 ≠ 0 := by simp [fL]; omega
        simp only [r, fL, hne0, ↓reduceIte]
        omega
      have hrest : (∑ i ∈ (Finset.univ.erase f0).erase fL, (r i - (i.1 : ℤ))) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiL : i ≠ fL := Finset.ne_of_mem_erase hi
        have hi0 : i ≠ f0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        have h1 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have h2 : i.1 ≠ n - 1 := fun h ↦ hiL (Fin.ext h)
        simp [r, h1, h2]
      rw [h0, hL, hrest]; ring
    have hnat : (∑ i : Fin n, (i.1 : ℤ)) = (n.choose 2 : ℤ) := by
      have hs : (∑ i : Fin n, i.1) = n.choose 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id,
          Nat.choose_two_right]
      exact_mod_cast hs
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
    exact hdiff.trans hnat
  let p : Fin n → K[T;T⁻¹] := fun i ↦ LaurentPolynomial.T (r i)
  have hp_li : LinearIndependent K p := LaurentPolynomial.linearIndependent_T_of_injective hr_inj
  have hp_w : ∃ c : K, c ≠ 0 ∧
      (LaurentPolynomial.derivative' K).wronskian p = LaurentPolynomial.C c :=
    (theorem18_constant_laurent_wronskian_iff hp_li).mpr ⟨1, r, by simp, hr_inj, hr_sum, by
      intro i; simp [p, Matrix.one_apply]⟩
  refine ⟨p, hp_li, hp_w, ⟨0, by omega⟩, ?_⟩
  change M ≤ (LaurentPolynomial.T (r ⟨0, by omega⟩) : K[T;T⁻¹]).maxIntDegree
  rw [LaurentPolynomial.maxIntDegree_T]
  simpa [r] using hm_M

private lemma remark20_not_hyperplane (K : Type*) [Field K] [CharZero K] :
    ¬ ∃ H : AffineSubspace K (Fin 3 → K), H ≠ ⊤ ∧
      ∀ t : K, t ≠ 0 → ![t ^ (6 : ℤ), t ^ (-1 : ℤ), t ^ (-2 : ℤ)] ∈ H := by
  rintro ⟨H, hH_ne, hmem⟩
  let y : K → Fin 3 → K := fun t ↦ ![t ^ (6 : ℤ), t ^ (-1 : ℤ), t ^ (-2 : ℤ)]
  have hy1 : y 1 ∈ H := hmem 1 one_ne_zero
  have hy_m1 : y (-1) ∈ H := hmem (-1) (by norm_num)
  have hy2 : y 2 ∈ H := hmem 2 (by norm_num)
  have hy3 : y 3 ∈ H := hmem 3 (by norm_num)
  let v₁ : Fin 3 → K := y (-1) -ᵥ y 1
  let v₂ : Fin 3 → K := y 2 -ᵥ y 1
  let v₃ : Fin 3 → K := y 3 -ᵥ y 1
  have hv₁_dir : v₁ ∈ H.direction := AffineSubspace.vsub_mem_direction hy_m1 hy1
  have hv₂_dir : v₂ ∈ H.direction := AffineSubspace.vsub_mem_direction hy2 hy1
  have hv₃_dir : v₃ ∈ H.direction := AffineSubspace.vsub_mem_direction hy3 hy1
  have hv₁_eq : v₁ = ![0, -2, 0] := by ext i; fin_cases i <;> simp [v₁, y] <;> norm_num
  have hv₂_eq : v₂ = ![63, -(1 / 2 : K), -(3 / 4 : K)] := by
    ext i; fin_cases i <;> simp [v₂, y] <;> norm_num
  have hv₃_eq : v₃ = ![728, -(2 / 3 : K), -(8 / 9 : K)] := by
    ext i; fin_cases i <;> simp [v₃, y] <;> norm_num
  have he1 : (Pi.single 1 (1 : K) : Fin 3 → K) ∈ H.direction := by
    have hcomb : (Pi.single 1 (1 : K) : Fin 3 → K) = (-(1 / 2 : K)) • v₁ := by
      rw [hv₁_eq]; funext i; fin_cases i <;> simp
    rw [hcomb]; exact H.direction.smul_mem _ hv₁_dir
  let w₂ : Fin 3 → K := v₂ + (1 / 2 : K) • (Pi.single 1 (1 : K) : Fin 3 → K)
  let w₃ : Fin 3 → K := v₃ + (2 / 3 : K) • (Pi.single 1 (1 : K) : Fin 3 → K)
  have hw₂_dir : w₂ ∈ H.direction := H.direction.add_mem hv₂_dir (H.direction.smul_mem _ he1)
  have hw₃_dir : w₃ ∈ H.direction := H.direction.add_mem hv₃_dir (H.direction.smul_mem _ he1)
  have hw₂_eq : w₂ = ![63, (0 : K), -(3 / 4 : K)] := by
    funext i; fin_cases i <;>
      simp only [w₂, hv₂_eq, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> simp
  have hw₃_eq : w₃ = ![728, (0 : K), -(8 / 9 : K)] := by
    funext i; fin_cases i <;>
      simp only [w₃, hv₃_eq, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> simp
  have he0 : (Pi.single 0 (1 : K) : Fin 3 → K) ∈ H.direction := by
    have hcomb : (Pi.single 0 (1 : K) : Fin 3 → K) =
        (-(1 / 490 : K)) • ((8 / 9 : K) • w₂ - (3 / 4 : K) • w₃) := by
      rw [hw₂_eq, hw₃_eq]; funext i; fin_cases i <;>
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> simp <;> norm_num
    rw [hcomb]
    exact H.direction.smul_mem _ (H.direction.sub_mem
      (H.direction.smul_mem _ hw₂_dir) (H.direction.smul_mem _ hw₃_dir))
  have he2 : (Pi.single 2 (1 : K) : Fin 3 → K) ∈ H.direction := by
    have hcomb : (Pi.single 2 (1 : K) : Fin 3 → K) =
        (-(4 / 3 : K)) • (w₂ - (63 : K) • (Pi.single 0 (1 : K) : Fin 3 → K)) := by
      rw [hw₂_eq]; funext i; fin_cases i <;>
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> simp
    rw [hcomb]
    exact H.direction.smul_mem _ (H.direction.sub_mem hw₂_dir (H.direction.smul_mem _ he0))
  have hdir_top : H.direction = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz_eq : z = z 0 • (Pi.single 0 (1 : K) : Fin 3 → K) +
        z 1 • (Pi.single 1 (1 : K) : Fin 3 → K) +
        z 2 • (Pi.single 2 (1 : K) : Fin 3 → K) := by
      ext i; fin_cases i <;> simp
    rw [hz_eq]
    exact H.direction.add_mem
      (H.direction.add_mem (H.direction.smul_mem _ he0) (H.direction.smul_mem _ he1))
      (H.direction.smul_mem _ he2)
  exact hH_ne ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨y 1, hy1⟩).mp hdir_top)

/-- **Remark 20**: geometric consequences of `theorem18_constant_laurent_wronskian_iff`:
1. For `n ≥ 2`, any injective exponent tuple `r : Fin n → ℤ` summing to `n.choose 2` must have a
   strictly positive exponent (so non-polynomial tuples with some `r i < 0` have both positive and
   negative exponents, giving a branch at infinity).
2. Unlike the polynomial case (`theorem5_degree_eq_and_hyperplane`), for any `n ≥ 2` and any
   degree bound `M : ℤ`, there exists a `K`-linearly independent Laurent tuple
   `p : Fin n → K[T;T⁻¹]` with nonzero constant Wronskian and `∃ i, M ≤ (p i).maxIntDegree`.
3. Unlike the polynomial case (`corollary6_hyperplane_of_constant_wronskian`), the curve
   `t ↦ (t ^ 6, t ^ (-1), t ^ (-2))` lies in no proper affine hyperplane of `K ^ 3`. -/
theorem remark20_toric_unbounded_nonhyperplane (K : Type*) [Field K] [CharZero K] :
    (∀ {n : ℕ}, 2 ≤ n → ∀ r : Fin n → ℤ,
      Function.Injective r → ∑ i, r i = (n.choose 2 : ℤ) →
      (∃ j, 0 < r j) ∧ ((∃ i, r i < 0) → (∃ i, r i < 0) ∧ (∃ j, 0 < r j))) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ M : ℤ, ∃ p : Fin n → K[T;T⁻¹],
      LinearIndependent K p ∧
      (∃ c : K, c ≠ 0 ∧ (LaurentPolynomial.derivative' K).wronskian p = LaurentPolynomial.C c) ∧
      ∃ i : Fin n, M ≤ (p i).maxIntDegree) ∧
    (¬ ∃ H : AffineSubspace K (Fin 3 → K), H ≠ ⊤ ∧
      ∀ t : K, t ≠ 0 → ![t ^ (6 : ℤ), t ^ (-1 : ℤ), t ^ (-2 : ℤ)] ∈ H) :=
  ⟨fun hn r _ hr_sum ↦ remark20_pos_exponent hn r hr_sum,
    fun hn M ↦ remark20_large_degree K hn M,
    remark20_not_hyperplane K⟩

end Papers.arxiv_2410_18867
