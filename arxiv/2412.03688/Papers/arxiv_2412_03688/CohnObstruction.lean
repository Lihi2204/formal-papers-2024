module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Chapovskyi, O. Kozachok, A. Petravchuk,
   "Decomposition of matrices from $SL_ 2(K[x, y])$", arXiv:2412.03688 (v1),
   https://arxiv.org/abs/2412.03688. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03688.UnimodularRows

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Operations
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Cohn's Word Obstruction, Counterexample Matrix, and Unscaled Lemma 7 Counterexample

This module formalizes P. M. Cohn's word-reduction obstruction in `SL(2, K[x, y])`, the classical
counterexample matrix `[[x^2, x y - 1], [x y + 1, y^2]]` cited in Section 1 of Chapovskyi,
Kozachok, and Petravchuk, *Decomposition of matrices from `SL_2(K[x, y])`* (`arXiv:2412.03688v1`),
and the genuine-carrier counterexample showing that Lemma 7 requires nonzero constant scaling on
the monomial target entry.

## Main declarations

* `Papers.«arxiv-2412.03688».sl2CohnGen`,
  `Papers.«arxiv-2412.03688».sl2CohnGen_mem_sl2ElementarySubgroup`,
  `Papers.«arxiv-2412.03688».exists_sl2CohnGen_reduced_word`: Cohn's generator `[[a, 1], [-1, 0]]`
  in `SL(2, R)` and reduced words in `sl2ElementarySubgroup (MvPolynomial (Fin 2) K)` whose
  internal entries have positive total degree.
* `Papers.«arxiv-2412.03688».homogeneousComponent_dvd_of_elementaryRowEquiv_one_zero`: top
  homogeneous component divisibility for rows in the elementary orbit of `![1, 0]` over `K[x, y]`.
* `Papers.«arxiv-2412.03688».cohnMatrix`,
  `Papers.«arxiv-2412.03688».cohnMatrix_notMem_sl2ElementarySubgroup`: P. M. Cohn's matrix in
  `SL(2, K[x, y])` and proof that it lies outside
  `sl2ElementarySubgroup (MvPolynomial (Fin 2) K)`.
* `Papers.«arxiv-2412.03688».errata_not_elementaryRowEquiv_X_mul_Y_sub_one_two_X_sq`:
  counterexample showing `(x y - 1, 2 x^2)` is unimodular over any characteristic-zero field `K`
  yet not elementarily row-equivalent to `(1, 0)`, `(x y - 1, x^k)`, or `(x y - 1, y^k)` for any
  `k ≥ 2`.

## Source correspondence

* Section 1 (`main.tex`, lines 88–89): `sl2CohnGen`,
  `homogeneousComponent_dvd_of_elementaryRowEquiv_one_zero`, `cohnMatrix`,
  `cohnMatrix_notMem_sl2ElementarySubgroup`.
* Section 3, Lemma 7 (`\label{lem7}`, lines 197–200 and 211):
  `errata_not_elementaryRowEquiv_X_mul_Y_sub_one_two_X_sq`.
-/

public section

namespace Papers.arxiv_2412_03688

open Matrix Matrix.SpecialLinearGroup MvPolynomial

/-! ## Cohn's generator `[[a, 1], [-1, 0]]` and word reduction -/

section CohnWordReduction

variable {R : Type*} [CommRing R]

/-- P. M. Cohn's generator `E(a) = [[a, 1], [-1, 0]]` in `SL(2, R)`. -/
def sl2CohnGen (a : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![a, 1], ![-1, 0]], by simp [Matrix.det_fin_two_of]⟩

/-- Definitional unfolding of `sl2CohnGen`. -/
theorem sl2CohnGen_def (a : R) :
    sl2CohnGen a = ⟨Matrix.of ![![a, 1], ![-1, 0]], by simp [Matrix.det_fin_two_of]⟩ := by rfl

@[simp, grind =] theorem sl2CohnGen_apply_zero_zero (a : R) :
    (sl2CohnGen a : Matrix (Fin 2) (Fin 2) R) 0 0 = a := by rfl
@[simp, grind =] theorem sl2CohnGen_apply_zero_one (a : R) :
    (sl2CohnGen a : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 := by rfl
@[simp, grind =] theorem sl2CohnGen_apply_one_zero (a : R) :
    (sl2CohnGen a : Matrix (Fin 2) (Fin 2) R) 1 0 = -1 := by rfl
@[simp, grind =] theorem sl2CohnGen_apply_one_one (a : R) :
    (sl2CohnGen a : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := by rfl

private lemma sl2CohnGen_eq_transvection_mul_weyl (a : R) :
    sl2CohnGen a = transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-a) * sl2Weyl R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, transvection_coe, Matrix.one_apply]

/-- Every Cohn generator `[[a, 1], [-1, 0]]` belongs to `sl2ElementarySubgroup R`. -/
theorem sl2CohnGen_mem_sl2ElementarySubgroup (a : R) :
    sl2CohnGen a ∈ sl2ElementarySubgroup R := by
  rw [sl2CohnGen_eq_transvection_mul_weyl]
  exact mul_mem (transvection_mem_sl2ElementarySubgroup _ (-a)) sl2Weyl_mem_sl2ElementarySubgroup

private lemma transvection_zero_one_eq_sl2CohnGen (h : R) :
    transvection (zero_ne_one : (0 : Fin 2) ≠ 1) h =
      sl2DiagUnit (-1) * sl2CohnGen (-h) * sl2CohnGen 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, transvection_coe]

private lemma transvection_one_zero_eq_sl2CohnGen (h : R) :
    transvection (one_ne_zero : (1 : Fin 2) ≠ 0) h =
      sl2DiagUnit (-1) * sl2CohnGen 0 * sl2CohnGen h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, transvection_coe]

private lemma sl2CohnGen_mul_sl2DiagUnit (x : R) (u : Rˣ) :
    sl2CohnGen x * sl2DiagUnit u = sl2DiagUnit u⁻¹ * sl2CohnGen ((u : R) ^ 2 * x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (u : R) * x * u.inv_mul.symm

private lemma sl2CohnGen_mul_zero_mul (a b : R) :
    sl2CohnGen a * sl2CohnGen 0 * sl2CohnGen b = sl2DiagUnit (-1) * sl2CohnGen (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2CohnGen_mul_unit_mul (a b : R) (u : Rˣ) :
    sl2CohnGen a * sl2CohnGen (u : R) * sl2CohnGen b =
      sl2DiagUnit u⁻¹ * sl2CohnGen ((u : R) ^ 2 * a - u) *
        sl2CohnGen (b - ((u⁻¹ : Rˣ) : R)) := by
  have hu : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := u.inv_mul
  have hu' : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination
      (a * (u : R) * b - b - a * (u : R) * ((u⁻¹ : Rˣ) : R) + ((u⁻¹ : Rˣ) : R)) * hu.symm -
        a * hu'.symm
  · linear_combination (a * (u : R) - 1) * hu.symm
  · linear_combination -hu'

private lemma prod_map_sl2CohnGen_mul_sl2DiagUnit {K : Type*} [CommRing K] (f : K →* R)
    (xs : List R) (c : Kˣ) :
    ∃ (c' : Kˣ) (ys : List R),
      ys.length = xs.length ∧
        (xs.map sl2CohnGen).prod * sl2DiagUnit (Units.map f c) =
          sl2DiagUnit (Units.map f c') * (ys.map sl2CohnGen).prod := by
  induction xs with
  | nil =>
    exact ⟨c, [], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨c₁, ys, hlen, hEq⟩ := ih
    refine ⟨c₁⁻¹, (((Units.map f c₁ : Rˣ) : R) ^ 2 * x) :: ys, by simp [hlen], ?_⟩
    calc
      ((x :: xs).map sl2CohnGen).prod * sl2DiagUnit (Units.map f c)
        = sl2CohnGen x * ((xs.map sl2CohnGen).prod * sl2DiagUnit (Units.map f c)) := by
          simp [mul_assoc]
      _ = (sl2CohnGen x * sl2DiagUnit (Units.map f c₁)) * (ys.map sl2CohnGen).prod := by
          rw [hEq, mul_assoc]
      _ = sl2DiagUnit (Units.map f c₁⁻¹) *
            ((((Units.map f c₁ : Rˣ) : R) ^ 2 * x :: ys).map sl2CohnGen).prod := by
          rw [sl2CohnGen_mul_sl2DiagUnit, ← map_inv, List.map_cons, List.prod_cons, mul_assoc]

private lemma sl2DiagUnit_mul_assoc (u v : Rˣ) (A : SpecialLinearGroup (Fin 2) R) :
    sl2DiagUnit u * (sl2DiagUnit v * A) = sl2DiagUnit (u * v) * A := by
  rw [← mul_assoc, sl2DiagUnit_mul]

private lemma exists_sl2CohnGen_word {K : Type*} [Field K]
    {A : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)}
    (hA : A ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K)) :
    ∃ (c : Kˣ) (as : List (MvPolynomial (Fin 2) K)),
      A = sl2DiagUnit (Units.map C.toMonoidHom c) * (as.map sl2CohnGen).prod := by
  obtain ⟨Bs, hBs, rfl⟩ := mem_sl2ElementarySubgroup_iff_exists_list'.mp hA
  clear hA
  induction Bs with
  | nil =>
    exact ⟨1, [], by simp⟩
  | cons B Bs ih =>
    obtain ⟨c₂, as₂, hEq₂⟩ := ih fun B' hB' ↦ hBs B' (List.mem_cons_of_mem B hB')
    have hB : IsSl2Elementary B := hBs B List.mem_cons_self
    have hB_word : ∃ (c₁ : Kˣ) (as₁ : List (MvPolynomial (Fin 2) K)),
        B = sl2DiagUnit (Units.map C.toMonoidHom c₁) * (as₁.map sl2CohnGen).prod := by
      have hneg1 : Units.map (C.toMonoidHom : K →* MvPolynomial (Fin 2) K) (-1 : Kˣ) = -1 := by
        ext; simp
      rw [isSl2Elementary_iff] at hB
      rcases hB with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · refine ⟨-1, [-h, 0], ?_⟩
        rw [transvection_zero_one_eq_sl2CohnGen, hneg1]; simp [mul_assoc]
      · refine ⟨-1, [0, h], ?_⟩
        rw [transvection_one_zero_eq_sl2CohnGen, hneg1]; simp [mul_assoc]
    obtain ⟨c₁, as₁, hEq₁⟩ := hB_word
    obtain ⟨c₃, ys₁, -, hcomm⟩ :=
      prod_map_sl2CohnGen_mul_sl2DiagUnit C.toMonoidHom as₁ c₂
    refine ⟨c₁ * c₃, ys₁ ++ as₂, ?_⟩
    rw [List.prod_cons, hEq₁, hEq₂, mul_assoc (sl2DiagUnit _),
      ← mul_assoc (as₁.map sl2CohnGen).prod, hcomm, map_mul]
    simp [mul_assoc, sl2DiagUnit_mul_assoc]

/-- Every matrix `A ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K)` over a field `K` admits a
reduced Cohn factorization `sl2DiagUnit (Units.map C.toMonoidHom c) * (as.map sl2CohnGen).prod`
in which every internal polynomial `as[i]` (`0 < i` and `i + 1 < as.length`) has
`1 ≤ (as[i]).totalDegree`. -/
theorem exists_sl2CohnGen_reduced_word {K : Type*} [Field K]
    {A : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)}
    (hA : A ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K)) :
    ∃ (c : Kˣ) (as : List (MvPolynomial (Fin 2) K)),
      A = sl2DiagUnit (Units.map C.toMonoidHom c) * (as.map sl2CohnGen).prod ∧
        ∀ (i : ℕ) (hi : i < as.length), 0 < i → i + 1 < as.length →
          1 ≤ (as[i]).totalDegree := by
  obtain ⟨c₀, as₀, rfl⟩ := exists_sl2CohnGen_word hA
  suffices ∀ (n : ℕ) (c : Kˣ) (as : List (MvPolynomial (Fin 2) K)), as.length = n →
      ∃ (c' : Kˣ) (as' : List (MvPolynomial (Fin 2) K)),
        sl2DiagUnit (Units.map C.toMonoidHom c) * (as.map sl2CohnGen).prod =
          sl2DiagUnit (Units.map C.toMonoidHom c') * (as'.map sl2CohnGen).prod ∧
          ∀ (i : ℕ) (hi : i < as'.length), 0 < i → i + 1 < as'.length →
            1 ≤ (as'[i]).totalDegree from
    this as₀.length c₀ as₀ rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c as hlen
    by_cases hred :
        ∀ (i : ℕ) (hi : i < as.length), 0 < i → i + 1 < as.length → 1 ≤ (as[i]).totalDegree
    · exact ⟨c, as, rfl, hred⟩
    · push Not at hred
      obtain ⟨i, hi, hi0, hi1, hdeg_lt⟩ := hred
      have hdeg0 : (as[i]).totalDegree = 0 := Nat.lt_one_iff.mp hdeg_lt
      set l₁ := as.take (i - 1)
      set a := as[i - 1]
      set m := as[i]
      set b := as[i + 1]
      set l₂ := as.drop (i + 2)
      have hsplit : as = l₁ ++ [a, m, b] ++ l₂ := by
        have hdrop : as = as.take (i - 1) ++ as.drop (i - 1) := (List.take_append_drop _ _).symm
        conv_lhs => rw [hdrop]
        rw [List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega)]
        have h1 : i - 1 + 1 = i := by omega
        simp only [l₁, a, m, b, l₂, h1, List.append_assoc, List.cons_append, List.nil_append]
      have hmC : m = C (constantCoeff m) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
      rcases eq_or_ne (constantCoeff m) 0 with hc0 | hc0
      · have hm0 : m = 0 := by rw [hmC, hc0, map_zero]
        have hneg1 : Units.map (C.toMonoidHom : K →* MvPolynomial (Fin 2) K) (-1 : Kˣ) = -1 := by
          ext; simp
        obtain ⟨c₁, ys₁, hlen₁, hcomm⟩ :=
          prod_map_sl2CohnGen_mul_sl2DiagUnit C.toMonoidHom l₁ (-1 : Kˣ)
        let as_next := ys₁ ++ (a + b) :: l₂
        have hlen_lt : as_next.length < n := by
          have hlen_as := congrArg List.length hsplit
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen_as
          simp only [as_next, List.length_append, List.length_cons, hlen₁]
          omega
        have hstep :
            sl2DiagUnit (Units.map C.toMonoidHom c) * (as.map sl2CohnGen).prod =
              sl2DiagUnit (Units.map C.toMonoidHom (c * c₁)) *
                (as_next.map sl2CohnGen).prod := by
          rw [hsplit, hm0]
          simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one]
          have hmid :
              sl2CohnGen a * (sl2CohnGen 0 * sl2CohnGen b) =
                sl2DiagUnit (Units.map C.toMonoidHom (-1 : Kˣ)) * sl2CohnGen (a + b) := by
            rw [← mul_assoc, sl2CohnGen_mul_zero_mul, hneg1]
          calc
            sl2DiagUnit (Units.map C.toMonoidHom c) *
                ((l₁.map sl2CohnGen).prod * (sl2CohnGen a * (sl2CohnGen 0 * sl2CohnGen b)) *
                  (l₂.map sl2CohnGen).prod)
              = sl2DiagUnit (Units.map C.toMonoidHom c) *
                  (((l₁.map sl2CohnGen).prod * sl2DiagUnit (Units.map C.toMonoidHom (-1 : Kˣ))) *
                    (sl2CohnGen (a + b) * (l₂.map sl2CohnGen).prod)) := by
                rw [hmid]; simp [mul_assoc]
            _ = sl2DiagUnit (Units.map C.toMonoidHom (c * c₁)) *
                  (as_next.map sl2CohnGen).prod := by
                rw [hcomm, map_mul]
                simp [as_next, mul_assoc, sl2DiagUnit_mul_assoc]
        rw [hstep]
        exact ih as_next.length hlen_lt (c * c₁) as_next rfl
      · let u₀ : Kˣ := Units.mk0 (constantCoeff m) hc0
        let u : (MvPolynomial (Fin 2) K)ˣ := Units.map C.toMonoidHom u₀
        have hmu : m = (u : MvPolynomial (Fin 2) K) := hmC
        obtain ⟨c₁, ys₁, hlen₁, hcomm⟩ :=
          prod_map_sl2CohnGen_mul_sl2DiagUnit C.toMonoidHom l₁ u₀⁻¹
        let p₁ : MvPolynomial (Fin 2) K := (u : MvPolynomial (Fin 2) K) ^ 2 * a - u
        let p₂ : MvPolynomial (Fin 2) K := b - ((u⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : _)
        let as_next := ys₁ ++ p₁ :: p₂ :: l₂
        have hlen_lt : as_next.length < n := by
          have hlen_as := congrArg List.length hsplit
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen_as
          simp only [as_next, List.length_append, List.length_cons, hlen₁]
          omega
        have hstep :
            sl2DiagUnit (Units.map C.toMonoidHom c) * (as.map sl2CohnGen).prod =
              sl2DiagUnit (Units.map C.toMonoidHom (c * c₁)) *
                (as_next.map sl2CohnGen).prod := by
          rw [hsplit, hmu]
          simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one]
          have hmid :
              sl2CohnGen a * (sl2CohnGen (u : MvPolynomial (Fin 2) K) * sl2CohnGen b) =
                sl2DiagUnit (Units.map C.toMonoidHom u₀⁻¹) *
                  (sl2CohnGen p₁ * sl2CohnGen p₂) := by
            rw [← mul_assoc, sl2CohnGen_mul_unit_mul, map_inv, mul_assoc]
          calc
            sl2DiagUnit (Units.map C.toMonoidHom c) *
                ((l₁.map sl2CohnGen).prod *
                  (sl2CohnGen a * (sl2CohnGen (u : MvPolynomial (Fin 2) K) * sl2CohnGen b)) *
                  (l₂.map sl2CohnGen).prod)
              = sl2DiagUnit (Units.map C.toMonoidHom c) *
                  (((l₁.map sl2CohnGen).prod * sl2DiagUnit (Units.map C.toMonoidHom u₀⁻¹)) *
                    (sl2CohnGen p₁ * (sl2CohnGen p₂ * (l₂.map sl2CohnGen).prod))) := by
                rw [hmid]; simp [mul_assoc]
            _ = sl2DiagUnit (Units.map C.toMonoidHom (c * c₁)) *
                  (as_next.map sl2CohnGen).prod := by
                rw [hcomm, map_mul]
                simp [as_next, mul_assoc, sl2DiagUnit_mul_assoc]
        rw [hstep]
        exact ih as_next.length hlen_lt (c * c₁) as_next rfl

end CohnWordReduction

/-! ## Top homogeneous divisibility obstruction (Cohn 1966, Proposition 7.3) -/

section TopHomogeneousObstruction

variable {K : Type*} [Field K]

private lemma totalDegree_homogeneousComponent_le {σ : Type*} (i : ℕ) (p : MvPolynomial σ K) :
    (homogeneousComponent i p).totalDegree ≤ i := by
  rcases eq_or_ne (homogeneousComponent i p) 0 with h0 | hne
  · simp [h0]
  · exact le_of_eq ((homogeneousComponent_isHomogeneous i p).totalDegree hne)

private lemma homogeneousComponent_mul_top {σ : Type*} (p q : MvPolynomial σ K) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  classical
  set m := p.totalDegree with hm_def
  set n := q.totalDegree
  conv_lhs => rw [← sum_homogeneousComponent p, ← hm_def]
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single m]
  · have hp_hom : (homogeneousComponent m p).IsHomogeneous m :=
      homogeneousComponent_isHomogeneous m p
    rw [mul_comm, hp_hom.homogeneousComponent_mul_right, ite_eq_left_iff.mpr fun h ↦
      absurd (Nat.le_add_right m n) h, Nat.add_sub_cancel_left, mul_comm]
  · intro i hi hne
    have hi_lt : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    have hdeg_le : (homogeneousComponent i p * q).totalDegree ≤ i + n :=
      (totalDegree_mul _ _).trans
        (Nat.add_le_add_right (totalDegree_homogeneousComponent_le i p) _)
    exact homogeneousComponent_eq_zero _ _ (by omega)
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hmem

private lemma isUnit_of_ne_zero_of_totalDegree_zero {σ : Type*} {p : MvPolynomial σ K}
    (hp0 : p ≠ 0) (hp : p.totalDegree = 0) : IsUnit p := by
  have hpC : p = C (constantCoeff p) := totalDegree_eq_zero_iff_eq_C.mp hp
  have hc0 : constantCoeff p ≠ 0 := fun hc ↦ hp0 (hpC.trans (by simp [hc]))
  exact hpC ▸ (Ne.isUnit hc0).map C

private lemma homogeneousComponent_zero_of_totalDegree_zero {σ : Type*} {p : MvPolynomial σ K}
    (hp : p.totalDegree = 0) : homogeneousComponent 0 p = p := by
  have hpC : p = C (constantCoeff p) := totalDegree_eq_zero_iff_eq_C.mp hp
  conv_rhs => rw [hpC]
  rw [hpC]
  simp [homogeneousComponent_of_mem (m := 0) (isHomogeneous_C σ (constantCoeff p))]

private lemma homogeneousComponent_zero_one {σ : Type*} :
    homogeneousComponent 0 (1 : MvPolynomial σ K) = 1 :=
  homogeneousComponent_zero_of_totalDegree_zero totalDegree_one

private lemma totalDegree_sub_eq_left_of_lt {σ : Type*} {p q : MvPolynomial σ K}
    (hlt : q.totalDegree < p.totalDegree) : (p - q).totalDegree = p.totalDegree := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hlt
  refine le_antisymm ((totalDegree_sub p q).trans (max_le le_rfl hlt.le)) ?_
  by_contra! hsub_lt
  have hcomp : homogeneousComponent p.totalDegree (p - q) = 0 :=
    homogeneousComponent_eq_zero _ _ hsub_lt
  rw [map_sub, homogeneousComponent_eq_zero _ _ hlt, sub_zero] at hcomp
  exact homogeneousComponent_totalDegree_ne_zero p hp0 hcomp

private lemma homogeneousComponent_sub_of_lt {σ : Type*} {p q : MvPolynomial σ K}
    (hlt : q.totalDegree < p.totalDegree) :
    homogeneousComponent (p - q).totalDegree (p - q) =
      homogeneousComponent p.totalDegree p := by
  rw [totalDegree_sub_eq_left_of_lt hlt, map_sub, homogeneousComponent_eq_zero _ _ hlt, sub_zero]

private lemma totalDegree_C_unit_mul {σ : Type*} (c : Kˣ) (p : MvPolynomial σ K) :
    (C (c : K) * p).totalDegree = p.totalDegree := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hc0 : (C (c : K) : MvPolynomial σ K) ≠ 0 := by simp [c.ne_zero]
    rw [totalDegree_mul_of_isDomain hc0 hp0, totalDegree_C, zero_add]

private lemma homogeneousComponent_C_mul {σ : Type*} (c : K) (d : ℕ) (p : MvPolynomial σ K) :
    homogeneousComponent d (C c * p) = C c * homogeneousComponent d p := by
  rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul]

private def cohnRowStep {R : Type*} [CommRing R] (v : Fin 2 → R) (b : R) : Fin 2 → R :=
  ![v 0 * b - v 1, v 0]

private lemma vecMul_sl2CohnGen {R : Type*} [CommRing R] (v : Fin 2 → R) (b : R) :
    v ᵥ* (sl2CohnGen b : Matrix (Fin 2) (Fin 2) R) = cohnRowStep v b := by
  funext j
  fin_cases j <;> simp [cohnRowStep, vecMul, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private lemma vecMul_prod_map_sl2CohnGen {R : Type*} [CommRing R] (v : Fin 2 → R) (bs : List R) :
    v ᵥ* (((bs.map sl2CohnGen).prod : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      bs.foldl cohnRowStep v := by
  induction bs generalizing v with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul, ← vecMul_vecMul,
      vecMul_sl2CohnGen, List.foldl_cons, ih]

private def cohnRowInv (v : Fin 2 → MvPolynomial (Fin 2) K) : Prop :=
  v 1 ≠ 0 ∧ (v 1).totalDegree < (v 0).totalDegree ∧
    homogeneousComponent (v 1).totalDegree (v 1) ∣ homogeneousComponent (v 0).totalDegree (v 0)

private lemma cohnRowInv_step {v : Fin 2 → MvPolynomial (Fin 2) K} {b : MvPolynomial (Fin 2) K}
    (hv : cohnRowInv v) (hb : 1 ≤ b.totalDegree) :
    cohnRowInv (cohnRowStep v b) := by
  rcases hv with ⟨hv1_ne, hlt, _⟩
  have hv0_deg : 1 ≤ (v 0).totalDegree := by omega
  have hv0_ne : v 0 ≠ 0 := by intro h; simp [h] at hv0_deg
  have hb_ne : b ≠ 0 := by intro h; simp [h] at hb
  have hmul_deg : (v 0 * b).totalDegree = (v 0).totalDegree + b.totalDegree :=
    totalDegree_mul_of_isDomain hv0_ne hb_ne
  have hlt_mul : (v 1).totalDegree < (v 0 * b).totalDegree := by omega
  refine ⟨hv0_ne, ?_, ?_⟩
  · simp only [cohnRowStep, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [totalDegree_sub_eq_left_of_lt hlt_mul, hmul_deg]
    omega
  · simp only [cohnRowStep, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [homogeneousComponent_sub_of_lt hlt_mul, hmul_deg, homogeneousComponent_mul_top]
    exact dvd_mul_right _ _

private lemma cohnRowInv_foldl {v : Fin 2 → MvPolynomial (Fin 2) K}
    {bs : List (MvPolynomial (Fin 2) K)} (hv : cohnRowInv v)
    (hbs : ∀ b ∈ bs, 1 ≤ b.totalDegree) :
    cohnRowInv (bs.foldl cohnRowStep v) := by
  induction bs generalizing v with
  | nil => exact hv
  | cons b bs ih =>
    exact ih (cohnRowInv_step hv (hbs b List.mem_cons_self))
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')

private lemma dvd_of_cohnRowInv_last {v : Fin 2 → MvPolynomial (Fin 2) K}
    (hv : cohnRowInv v) (aᵣ : MvPolynomial (Fin 2) K) :
    let w := cohnRowStep v aᵣ
    ((w 0).totalDegree ≤ (w 1).totalDegree →
      homogeneousComponent (w 0).totalDegree (w 0) ∣
        homogeneousComponent (w 1).totalDegree (w 1)) ∧
    ((w 1).totalDegree ≤ (w 0).totalDegree →
      homogeneousComponent (w 1).totalDegree (w 1) ∣
        homogeneousComponent (w 0).totalDegree (w 0)) := by
  rcases hv with ⟨hv1_ne, hlt, hdvd⟩
  have hv0_deg : 1 ≤ (v 0).totalDegree := by omega
  have hv0_ne : v 0 ≠ 0 := by intro h; simp [h] at hv0_deg
  dsimp only
  simp only [cohnRowStep, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases eq_or_ne aᵣ 0 with rfl | haᵣ0
  · simp only [mul_zero, zero_sub, totalDegree_neg, map_neg]
    exact ⟨fun _ ↦ hdvd.neg_left, fun hle ↦ absurd hle (by omega)⟩
  · have hmul_deg : (v 0 * aᵣ).totalDegree = (v 0).totalDegree + aᵣ.totalDegree :=
      totalDegree_mul_of_isDomain hv0_ne haᵣ0
    have hlt_mul : (v 1).totalDegree < (v 0 * aᵣ).totalDegree := by omega
    rw [homogeneousComponent_sub_of_lt hlt_mul, totalDegree_sub_eq_left_of_lt hlt_mul, hmul_deg,
      homogeneousComponent_mul_top]
    rcases eq_or_ne aᵣ.totalDegree 0 with ha0 | ha_pos
    · rw [ha0, add_zero, homogeneousComponent_zero_of_totalDegree_zero ha0]
      have hu : IsUnit aᵣ := isUnit_of_ne_zero_of_totalDegree_zero haᵣ0 ha0
      refine ⟨fun _ ↦ ?_, fun _ ↦ dvd_mul_right _ _⟩
      exact ⟨((hu.unit⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : _),
        by rw [mul_assoc, hu.mul_val_inv, mul_one]⟩
    · exact ⟨fun hle ↦ absurd hle (by omega), fun _ ↦ dvd_mul_right _ _⟩

/-- **Cohn's top-homogeneous divisibility obstruction** (Cohn 1966, Proposition 7.3): over a field
`K`, if a pair `![u, v]` of nonconstant polynomials in `MvPolynomial (Fin 2) K` lies in the
elementary row orbit of `![1, 0]`, then the top homogeneous component of the entry of smaller (or
equal) total degree divides the top homogeneous component of the other entry. -/
theorem homogeneousComponent_dvd_of_elementaryRowEquiv_one_zero
    {u v : MvPolynomial (Fin 2) K}
    (h : ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![1, 0] ![u, v])
    (hu : 1 ≤ u.totalDegree) (hv : 1 ≤ v.totalDegree) :
    (u.totalDegree ≤ v.totalDegree →
      homogeneousComponent u.totalDegree u ∣ homogeneousComponent v.totalDegree v) ∧
    (v.totalDegree ≤ u.totalDegree →
      homogeneousComponent v.totalDegree v ∣ homogeneousComponent u.totalDegree u) := by
  obtain ⟨E, hE, hrow⟩ := elementaryRowEquiv_fin_two_iff_exists_sl2.mp h
  obtain ⟨c, as, rfl, hred⟩ := exists_sl2CohnGen_reduced_word hE
  set w := as.foldl cohnRowStep (![1, 0] : Fin 2 → MvPolynomial (Fin 2) K)
  have hrow_diag :
      (![1, 0] : Fin 2 → MvPolynomial (Fin 2) K) ᵥ*
        ((sl2DiagUnit (Units.map C.toMonoidHom c) :
            SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
          Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) =
        ![C (c : K), 0] := by
    funext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  have hscale_fold :
      as.foldl cohnRowStep (![C (c : K), 0] : Fin 2 → MvPolynomial (Fin 2) K) =
        fun j ↦ C (c : K) * w j := by
    have hinit : (![C (c : K), 0] : Fin 2 → MvPolynomial (Fin 2) K) =
        fun j ↦ C (c : K) * (![1, 0] : Fin 2 → MvPolynomial (Fin 2) K) j := by
      funext j; fin_cases j <;> simp
    suffices ∀ (x : Fin 2 → MvPolynomial (Fin 2) K) (bs : List (MvPolynomial (Fin 2) K)),
        bs.foldl cohnRowStep (fun j ↦ C (c : K) * x j) =
          fun j ↦ C (c : K) * (bs.foldl cohnRowStep x j) by
      rw [hinit]; exact this ![1, 0] as
    intro x bs
    induction bs generalizing x with
    | nil => rfl
    | cons b bs ih =>
      have hstep_eq :
          cohnRowStep (fun j ↦ C (c : K) * x j) b =
            fun j ↦ C (c : K) * cohnRowStep x b j := by
        funext j; fin_cases j <;> simp [cohnRowStep]; ring
      rw [List.foldl_cons, List.foldl_cons, hstep_eq, ih]
  have huv_eq : ![u, v] = fun j ↦ C (c : K) * w j := by
    rw [SpecialLinearGroup.coe_mul, ← vecMul_vecMul, hrow_diag, vecMul_prod_map_sl2CohnGen,
      hscale_fold] at hrow
    exact hrow.symm
  have hu_eq : u = C (c : K) * w 0 := congrFun huv_eq 0
  have hv_eq : v = C (c : K) * w 1 := congrFun huv_eq 1
  have hw0_deg : (w 0).totalDegree = u.totalDegree := by
    rw [hu_eq, totalDegree_C_unit_mul]
  have hw1_deg : (w 1).totalDegree = v.totalDegree := by
    rw [hv_eq, totalDegree_C_unit_mul]
  have hw0 : 1 ≤ (w 0).totalDegree := hw0_deg ▸ hu
  have hw1 : 1 ≤ (w 1).totalDegree := hw1_deg ▸ hv
  suffices
      ((w 0).totalDegree ≤ (w 1).totalDegree →
        homogeneousComponent (w 0).totalDegree (w 0) ∣
          homogeneousComponent (w 1).totalDegree (w 1)) ∧
      ((w 1).totalDegree ≤ (w 0).totalDegree →
        homogeneousComponent (w 1).totalDegree (w 1) ∣
          homogeneousComponent (w 0).totalDegree (w 0)) by
    rw [hu_eq, hv_eq, totalDegree_C_unit_mul, totalDegree_C_unit_mul, homogeneousComponent_C_mul,
      homogeneousComponent_C_mul]
    exact ⟨fun hle ↦ mul_dvd_mul_left (C (c : K)) (this.1 hle),
      fun hle ↦ mul_dvd_mul_left (C (c : K)) (this.2 hle)⟩
  rcases as with _ | ⟨a₁, tail⟩
  · simp [w] at hw1
  · rcases eq_or_ne tail [] with rfl | htail
    · simp [w, cohnRowStep] at hw1
    · have htail_split : tail = tail.dropLast ++ [tail.getLast htail] :=
        (List.dropLast_append_getLast htail).symm
      set mid := tail.dropLast
      set aᵣ := tail.getLast htail
      have hmid_deg : ∀ b ∈ mid, 1 ≤ b.totalDegree := by
        intro b hb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        have hj_tail : j + 1 < tail.length := by
          have hlen_tail := congrArg List.length htail_split
          simp only [List.length_append, List.length_singleton] at hlen_tail
          change j < mid.length at hj
          omega
        have hi : j + 1 < (a₁ :: tail).length := by simp only [List.length_cons]; omega
        have hi1 : j + 1 + 1 < (a₁ :: tail).length := by simp only [List.length_cons]; omega
        have h1 : 1 ≤ ((a₁ :: tail)[j + 1]).totalDegree :=
          hred (j + 1) hi (Nat.succ_pos j) hi1
        have hget : (a₁ :: tail)[j + 1] = mid[j] := by
          simp only [List.getElem_cons_succ, mid, List.getElem_dropLast]
        rwa [← hget]
      have hw_split :
          w = cohnRowStep (mid.foldl cohnRowStep (cohnRowStep ![1, 0] a₁)) aᵣ := by
        simp only [w, List.foldl_cons]
        rw [htail_split, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases eq_or_ne a₁ 0 with rfl | ha₁0
      · rcases mid with _ | ⟨b₁, mid₁⟩
        · simp [hw_split, cohnRowStep] at hw0
        · rcases mid₁ with _ | ⟨b₂, mid₂⟩
          · simp [hw_split, cohnRowStep] at hw1
          · have hb₂ : 1 ≤ b₂.totalDegree :=
              hmid_deg b₂ (List.mem_cons_of_mem b₁ List.mem_cons_self)
            have hstart :
                cohnRowStep (cohnRowStep (cohnRowStep ![1, 0] 0) b₁) b₂ = ![-b₂, -1] := by
              funext j; fin_cases j <;> simp [cohnRowStep]
            have hinv0 : cohnRowInv ![-b₂, -1] := by
              refine ⟨neg_ne_zero.mpr one_ne_zero, ?_, ?_⟩
              · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, totalDegree_neg,
                  totalDegree_one]
                omega
              · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, totalDegree_neg,
                  totalDegree_one, map_neg, homogeneousComponent_zero_one]
                exact isUnit_one.neg.dvd
            have hinv :
                cohnRowInv (mid₂.foldl cohnRowStep ![-b₂, -1]) :=
              cohnRowInv_foldl hinv0 fun b hb ↦
                hmid_deg b (List.mem_cons_of_mem b₁ (List.mem_cons_of_mem b₂ hb))
            rw [hw_split]
            simp only [List.foldl_cons, hstart]
            exact dvd_of_cohnRowInv_last hinv aᵣ
      · rcases eq_or_ne a₁.totalDegree 0 with ha₁_deg0 | ha₁_pos
        · rcases mid with _ | ⟨b₁, mid₁⟩
          · simp only [hw_split, List.foldl_nil, cohnRowStep, Matrix.cons_val_zero,
              Matrix.cons_val_one, one_mul, sub_zero] at hw1
            omega
          · have hb₁ : 1 ≤ b₁.totalDegree := hmid_deg b₁ List.mem_cons_self
            have hb₁_ne : b₁ ≠ 0 := by intro hb0; simp [hb0] at hb₁
            have hstart :
                cohnRowStep (cohnRowStep ![1, 0] a₁) b₁ = ![a₁ * b₁ - 1, a₁] := by
              funext j; fin_cases j <;> simp [cohnRowStep]
            have hmul_deg : (a₁ * b₁).totalDegree = b₁.totalDegree := by
              rw [totalDegree_mul_of_isDomain ha₁0 hb₁_ne, ha₁_deg0, zero_add]
            have hlt1 : (1 : MvPolynomial (Fin 2) K).totalDegree < (a₁ * b₁).totalDegree := by
              rw [totalDegree_one, hmul_deg]; exact hb₁
            have hinv0 : cohnRowInv ![a₁ * b₁ - 1, a₁] := by
              refine ⟨ha₁0, ?_, ?_⟩
              · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                rw [totalDegree_sub_eq_left_of_lt hlt1, hmul_deg, ha₁_deg0]
                exact hb₁
              · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ha₁_deg0,
                  homogeneousComponent_zero_of_totalDegree_zero ha₁_deg0]
                exact (isUnit_of_ne_zero_of_totalDegree_zero ha₁0 ha₁_deg0).dvd
            have hinv : cohnRowInv (mid₁.foldl cohnRowStep ![a₁ * b₁ - 1, a₁]) :=
              cohnRowInv_foldl hinv0 fun b hb ↦ hmid_deg b (List.mem_cons_of_mem b₁ hb)
            rw [hw_split]
            simp only [List.foldl_cons, hstart]
            exact dvd_of_cohnRowInv_last hinv aᵣ
        · have ha₁_ge : 1 ≤ a₁.totalDegree := Nat.pos_of_ne_zero ha₁_pos
          have hstart : cohnRowStep ![1, 0] a₁ = ![a₁, 1] := by
            funext j; fin_cases j <;> simp [cohnRowStep]
          have hinv0 : cohnRowInv ![a₁, 1] := by
            refine ⟨one_ne_zero, ?_, ?_⟩
            · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, totalDegree_one]
              exact ha₁_ge
            · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, totalDegree_one,
                homogeneousComponent_zero_one]
              exact one_dvd _
          have hinv : cohnRowInv (mid.foldl cohnRowStep ![a₁, 1]) :=
            cohnRowInv_foldl hinv0 hmid_deg
          rw [hw_split, hstart]
          exact dvd_of_cohnRowInv_last hinv aᵣ

end TopHomogeneousObstruction

/-! ## P. M. Cohn's counterexample matrix in `SL(2, K[x, y])` -/

section CohnCounterexampleMatrix

/-- P. M. Cohn's matrix `[[x^2, x y - 1], [x y + 1, y^2]]` in
`SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)`. -/
noncomputable def cohnMatrix (K : Type*) [CommRing K] :
    SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K) :=
  ⟨Matrix.of ![![X 0 ^ 2, X 0 * X 1 - 1], ![X 0 * X 1 + 1, X 1 ^ 2]], by
    rw [Matrix.det_fin_two_of]; ring⟩

/-- Definitional unfolding of `cohnMatrix`. -/
theorem cohnMatrix_def (K : Type*) [CommRing K] :
    (cohnMatrix K : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) =
      Matrix.of ![![X 0 ^ 2, X 0 * X 1 - 1], ![X 0 * X 1 + 1, X 1 ^ 2]] := by rfl

@[simp, grind =] theorem cohnMatrix_apply_zero_zero (K : Type*) [CommRing K] :
    (cohnMatrix K : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0 = X 0 ^ 2 := by rfl
@[simp, grind =] theorem cohnMatrix_apply_zero_one (K : Type*) [CommRing K] :
    (cohnMatrix K : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 1 = X 0 * X 1 - 1 := by rfl
@[simp, grind =] theorem cohnMatrix_apply_one_zero (K : Type*) [CommRing K] :
    (cohnMatrix K : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 0 = X 0 * X 1 + 1 := by rfl
@[simp, grind =] theorem cohnMatrix_apply_one_one (K : Type*) [CommRing K] :
    (cohnMatrix K : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 1 = X 1 ^ 2 := by rfl

private lemma totalDegree_X_pow {K : Type*} [Field K] (i : Fin 2) (k : ℕ) :
    ((X i : MvPolynomial (Fin 2) K) ^ k).totalDegree = k := by
  have hhom : ((X i : MvPolynomial (Fin 2) K) ^ k).IsHomogeneous k := by
    simpa only [one_mul] using (isHomogeneous_X (R := K) i).pow k
  have hne : (X i : MvPolynomial (Fin 2) K) ^ k ≠ 0 := pow_ne_zero k (X_ne_zero i)
  exact hhom.totalDegree hne

private lemma homogeneousComponent_X_pow {K : Type*} [Field K] (i : Fin 2) (k : ℕ) :
    homogeneousComponent k ((X i : MvPolynomial (Fin 2) K) ^ k) = X i ^ k := by
  have hhom : ((X i : MvPolynomial (Fin 2) K) ^ k).IsHomogeneous k := by
    simpa only [one_mul] using (isHomogeneous_X (R := K) i).pow k
  simpa using homogeneousComponent_of_mem (m := k) hhom

private lemma totalDegree_X_zero_mul_X_one {K : Type*} [Field K] :
    ((X 0 * X 1 : MvPolynomial (Fin 2) K)).totalDegree = 2 := by
  have hhom : (X 0 * X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 2 :=
    (isHomogeneous_X (R := K) (0 : Fin 2)).mul (isHomogeneous_X (R := K) (1 : Fin 2))
  have hne : (X 0 * X 1 : MvPolynomial (Fin 2) K) ≠ 0 :=
    mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  exact hhom.totalDegree hne

private lemma homogeneousComponent_X_zero_mul_X_one {K : Type*} [Field K] :
    homogeneousComponent 2 (X 0 * X 1 : MvPolynomial (Fin 2) K) = X 0 * X 1 := by
  have hhom : (X 0 * X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 2 :=
    (isHomogeneous_X (R := K) (0 : Fin 2)).mul (isHomogeneous_X (R := K) (1 : Fin 2))
  simpa using homogeneousComponent_of_mem (m := 2) hhom

private lemma totalDegree_X_zero_mul_X_one_sub_one {K : Type*} [Field K] :
    ((X 0 * X 1 - 1 : MvPolynomial (Fin 2) K)).totalDegree = 2 := by
  have hlt : (1 : MvPolynomial (Fin 2) K).totalDegree <
      (X 0 * X 1 : MvPolynomial (Fin 2) K).totalDegree := by
    rw [totalDegree_one, totalDegree_X_zero_mul_X_one]; decide
  rw [totalDegree_sub_eq_left_of_lt hlt, totalDegree_X_zero_mul_X_one]

private lemma homogeneousComponent_X_zero_mul_X_one_sub_one {K : Type*} [Field K] :
    homogeneousComponent 2 (X 0 * X 1 - 1 : MvPolynomial (Fin 2) K) = X 0 * X 1 := by
  have hlt : (1 : MvPolynomial (Fin 2) K).totalDegree <
      (X 0 * X 1 : MvPolynomial (Fin 2) K).totalDegree := by
    rw [totalDegree_one, totalDegree_X_zero_mul_X_one]; decide
  have h := homogeneousComponent_sub_of_lt hlt
  rwa [totalDegree_X_zero_mul_X_one_sub_one, totalDegree_X_zero_mul_X_one,
    homogeneousComponent_X_zero_mul_X_one] at h

/-- **Cohn's theorem** for `[[x^2, x y - 1], [x y + 1, y^2]]`: over any field `K`, P. M. Cohn's
matrix `cohnMatrix K` does not belong to `sl2ElementarySubgroup (MvPolynomial (Fin 2) K)`. -/
theorem cohnMatrix_notMem_sl2ElementarySubgroup (K : Type*) [Field K] :
    cohnMatrix K ∉ sl2ElementarySubgroup (MvPolynomial (Fin 2) K) := by
  intro hmem
  have hrow : ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![1, 0] ![X 0 ^ 2, X 0 * X 1 - 1] := by
    rw [elementaryRowEquiv_fin_two_iff_exists_sl2]
    refine ⟨cohnMatrix K, hmem, ?_⟩
    funext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  have hu_deg : (X 0 ^ 2 : MvPolynomial (Fin 2) K).totalDegree = 2 := totalDegree_X_pow 0 2
  have hv_deg : (X 0 * X 1 - 1 : MvPolynomial (Fin 2) K).totalDegree = 2 :=
    totalDegree_X_zero_mul_X_one_sub_one
  have hdvd := (homogeneousComponent_dvd_of_elementaryRowEquiv_one_zero hrow
    (by omega) (by omega)).1 (by omega)
  rw [hu_deg, hv_deg, homogeneousComponent_X_pow, homogeneousComponent_X_zero_mul_X_one_sub_one]
    at hdvd
  obtain ⟨q, hq⟩ := hdvd
  let φ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![Polynomial.X, 1]
  have hφ := congrArg φ hq
  simp only [φ, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    at hφ
  rcases eq_or_ne (aeval (![Polynomial.X, 1] : Fin 2 → Polynomial K) q) 0 with hq0 | hq0
  · rw [hq0, mul_zero] at hφ
    exact Polynomial.X_ne_zero hφ
  · have hdeg := congrArg Polynomial.natDegree hφ
    rw [Polynomial.natDegree_X,
      Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hq0,
      Polynomial.natDegree_X_pow] at hdeg
    omega

end CohnCounterexampleMatrix

/-! ## Counterexample to unscaled Lemma 7 (`(x y - 1, 2 x^2)`) -/

section UnscaledLemma7Counterexample

private lemma bezout_X_mul_Y_sub_one_two_X_sq {K : Type*} [Field K] [CharZero K] :
    (-(X 0 * X 1 + 1) : MvPolynomial (Fin 2) K) * (X 0 * X 1 + C (-1)) +
      (C (2⁻¹ : K) * X 1 ^ 2) * (C 2 * X 0 ^ 2) = 1 := by
  have h2 : (C (2⁻¹ : K) : MvPolynomial (Fin 2) K) * C 2 = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one]
  have hneg1 : (C (-1 : K) : MvPolynomial (Fin 2) K) = -1 := by rw [map_neg, map_one]
  rw [hneg1]
  linear_combination (X 0 ^ 2 * X 1 ^ 2) * h2

private lemma totalDegree_C_two_mul_X_zero_sq {K : Type*} [Field K] [CharZero K] :
    ((C 2 * X 0 ^ 2 : MvPolynomial (Fin 2) K)).totalDegree = 2 := by
  have hc0 : (C (2 : K) : MvPolynomial (Fin 2) K) ≠ 0 := by simp
  rw [totalDegree_mul_of_isDomain hc0 (pow_ne_zero 2 (X_ne_zero 0)), totalDegree_C, zero_add,
    totalDegree_X_pow]

private lemma homogeneousComponent_C_two_mul_X_zero_sq {K : Type*} [Field K] :
    homogeneousComponent 2 (C 2 * X 0 ^ 2 : MvPolynomial (Fin 2) K) = C 2 * X 0 ^ 2 := by
  rw [homogeneousComponent_C_mul, homogeneousComponent_X_pow]

/-- Over any field `K` of characteristic zero, the row `(f, g) = (x y - 1, 2 x^2)` in
`MvPolynomial (Fin 2) K` is unimodular, yet it is not elementarily row-equivalent to `(1, 0)`,
to `(f, x^k)` for any `k ≥ 2`, or to `(f, (-(-1)⁻¹ y)^k)` for any `k ≥ 2`. -/
theorem errata_not_elementaryRowEquiv_X_mul_Y_sub_one_two_X_sq {K : Type*} [Field K]
    [CharZero K] :
    let f : MvPolynomial (Fin 2) K := X 0 * X 1 + C (-1)
    let g : MvPolynomial (Fin 2) K := C 2 * X 0 ^ 2
    Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g] ∧
      ¬ ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![f, g] ![1, 0] ∧
      (∀ k : ℕ, 2 ≤ k →
        ¬ ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![f, g] ![f, X 0 ^ k]) ∧
      (∀ k : ℕ, 2 ≤ k →
        ¬ ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![f, g]
          ![f, (C (-((-1 : K)⁻¹)) * X 1) ^ k]) := by
  intro f g
  have hf_sub : f = X 0 * X 1 - 1 := by
    simp [f, sub_eq_add_neg]
  have huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g] :=
    isUnimodular_pair_iff.mpr ⟨-(X 0 * X 1 + 1), C (2⁻¹ : K) * X 1 ^ 2,
      bezout_X_mul_Y_sub_one_two_X_sq⟩
  have hf_deg : f.totalDegree = 2 := by
    rw [hf_sub]; exact totalDegree_X_zero_mul_X_one_sub_one
  have hf_top : homogeneousComponent 2 f = X 0 * X 1 := by
    rw [hf_sub]; exact homogeneousComponent_X_zero_mul_X_one_sub_one
  have hg_deg : g.totalDegree = 2 := totalDegree_C_two_mul_X_zero_sq
  have hg_top : homogeneousComponent 2 g = C 2 * X 0 ^ 2 :=
    homogeneousComponent_C_two_mul_X_zero_sq
  have hf_ne : f ≠ 0 := by intro h0; simp [h0] at hf_deg
  have hC2_ne : (C (2 : K) : MvPolynomial (Fin 2) K) ≠ 0 := by simp
  have hrel : IsRelPrime f g := (isUnimodular_pair_iff_isCoprime.mp huni).isRelPrime
  refine ⟨huni, ?_, ?_, ?_⟩
  · intro h10
    have hdvd := (homogeneousComponent_dvd_of_elementaryRowEquiv_one_zero h10.symm
      (by omega) (by omega)).1 (by omega)
    rw [hf_deg, hg_deg, hf_top, hg_top] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) hq
    simp only [map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, one_pow, mul_one] at hev
    exact (two_ne_zero : (2 : K) ≠ 0) hev
  · intro k hk hEk
    obtain ⟨E, hE, hvec⟩ := elementaryRowEquiv_fin_two_iff_exists_sl2.mp hEk
    set e₀₀ := (E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0
    set e₀₁ := (E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 1
    set e₁₀ := (E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 0
    set e₁₁ := (E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 1
    have hrowE : ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![1, 0] ![e₀₀, e₀₁] := by
      rw [elementaryRowEquiv_fin_two_iff_exists_sl2]
      refine ⟨E, hE, ?_⟩
      funext j; fin_cases j <;> simp [e₀₀, e₀₁, vecMul, dotProduct, Fin.sum_univ_two]
    have heq0 : f * e₀₀ + g * e₁₀ = f := by
      simpa [e₀₀, e₁₀, vecMul, dotProduct, Fin.sum_univ_two] using congrFun hvec 0
    have heq1 : f * e₀₁ + g * e₁₁ = X 0 ^ k := by
      simpa [e₀₁, e₁₁, vecMul, dotProduct, Fin.sum_univ_two] using congrFun hvec 1
    have hdet : e₀₀ * e₁₁ - e₀₁ * e₁₀ = 1 := by
      rw [← Matrix.det_fin_two]; exact E.det_coe
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_eq_mul_of_relPrime_of_mul_add_mul_eq_zero (Or.inl hf_ne) hrel
      (show (e₀₀ - 1) * f + e₁₀ * g = 0 by linear_combination heq0)
    set p := -ψ
    have he₁₀ : e₁₀ = f * p := by simp only [p]; linear_combination hψ1
    have he₀₀ : e₀₀ = 1 - g * p := by simp only [p]; linear_combination hψ0
    have hcop_x2_f : IsCoprime (X 0 ^ 2 : MvPolynomial (Fin 2) K) f := by
      refine ⟨X 1 ^ 2, -(X 0 * X 1 + 1), ?_⟩
      have h2 : (C (2⁻¹ : K) : MvPolynomial (Fin 2) K) * C 2 = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one]
      have hb : (-(X 0 * X 1 + 1)) * f + (C (2⁻¹ : K) * X 1 ^ 2) * (C 2 * X 0 ^ 2) = 1 :=
        bezout_X_mul_Y_sub_one_two_X_sq
      linear_combination hb - (X 0 ^ 2 * X 1 ^ 2) * h2
    have hxpow : (X 0 : MvPolynomial (Fin 2) K) ^ k = X 0 ^ 2 * X 0 ^ (k - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hdvd_e₀₁ : (X 0 ^ 2 : MvPolynomial (Fin 2) K) ∣ e₀₁ := by
      refine hcop_x2_f.dvd_of_dvd_mul_left ⟨X 0 ^ (k - 2) - C 2 * e₁₁, ?_⟩
      have heq1' : f * e₀₁ + C 2 * X 0 ^ 2 * e₁₁ = X 0 ^ 2 * X 0 ^ (k - 2) := by
        simpa [g, hxpow] using heq1
      linear_combination heq1'
    obtain ⟨q, he₀₁⟩ := hdvd_e₀₁
    have hqe₁₁ : f * q + C 2 * e₁₁ = X 0 ^ (k - 2) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (0 : Fin 2))) ?_
      have heq1' : f * (X 0 ^ 2 * q) + C 2 * X 0 ^ 2 * e₁₁ = X 0 ^ 2 * X 0 ^ (k - 2) := by
        simpa [g, he₀₁, hxpow] using heq1
      linear_combination heq1'
    have hmain : f * q + C 2 * X 0 ^ k * p = X 0 ^ (k - 2) - C 2 := by
      have hdet' : (1 - C 2 * X 0 ^ 2 * p) * e₁₁ - X 0 ^ 2 * q * (f * p) = 1 := by
        simpa [g, he₀₀, he₁₀, he₀₁] using hdet
      linear_combination (1 - C 2 * X 0 ^ 2 * p) * hqe₁₁ - C 2 * hdet' +
        C 2 * p * hxpow
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hp0, mul_zero, add_zero] at hmain
      rcases eq_or_ne q 0 with rfl | hq_ne
      · rw [mul_zero] at hmain
        have hc := congrArg constantCoeff hmain
        rcases eq_or_lt_of_le hk with rfl | hk_gt
        · simp only [Nat.sub_self, pow_zero, map_zero, map_sub, map_one, constantCoeff_C] at hc
          exact (one_ne_zero : (1 : K) ≠ 0) (by linear_combination hc)
        · have hksub : k - 2 ≠ 0 := by omega
          have hhom_xk : ((X 0 : MvPolynomial (Fin 2) K) ^ (k - 2)).IsHomogeneous (k - 2) := by
            simpa only [one_mul] using (isHomogeneous_X (R := K) (0 : Fin 2)).pow (k - 2)
          rw [map_zero, map_sub, constantCoeff_C, hhom_xk.constantCoeff_eq_zero hksub] at hc
          exact (two_ne_zero : (2 : K) ≠ 0) (by linear_combination hc)
      · have hlhs_deg : (f * q).totalDegree = 2 + q.totalDegree := by
          rw [totalDegree_mul_of_isDomain hf_ne hq_ne, hf_deg]
        have hrhs_le : (X 0 ^ (k - 2) - C 2 : MvPolynomial (Fin 2) K).totalDegree ≤ k - 2 :=
          (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X_pow]) (by simp))
        have hdeg_eq_le : 2 + q.totalDegree ≤ k - 2 := by
          rw [← hlhs_deg, hmain]; exact hrhs_le
        have hlt_c2 : (C 2 : MvPolynomial (Fin 2) K).totalDegree <
            (X 0 ^ (k - 2) : MvPolynomial (Fin 2) K).totalDegree := by
          rw [totalDegree_C, totalDegree_X_pow]; omega
        have hdeg_eq : 2 + q.totalDegree = k - 2 := by
          rw [← hlhs_deg, hmain, totalDegree_sub_eq_left_of_lt hlt_c2, totalDegree_X_pow]
        have hcomp := congrArg (homogeneousComponent (f.totalDegree + q.totalDegree)) hmain
        rw [homogeneousComponent_mul_top, hf_deg, hf_top] at hcomp
        have hcomp_rhs :
            homogeneousComponent (2 + q.totalDegree)
              (X 0 ^ (k - 2) - C 2 : MvPolynomial (Fin 2) K) = X 0 ^ (k - 2) := by
          rw [hdeg_eq, map_sub, homogeneousComponent_X_pow,
            homogeneousComponent_eq_zero _ _ (by rw [totalDegree_C]; omega), sub_zero]
        rw [hcomp_rhs] at hcomp
        have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) hcomp
        simp only [map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_mul, one_pow] at hev
        exact zero_ne_one hev
    have hterm_deg : (C 2 * X 0 ^ k * p).totalDegree = k + p.totalDegree := by
      have hc2x_ne : (C 2 * X 0 ^ k : MvPolynomial (Fin 2) K) ≠ 0 :=
        mul_ne_zero hC2_ne (pow_ne_zero k (X_ne_zero 0))
      rw [totalDegree_mul_of_isDomain hc2x_ne hp_ne,
        totalDegree_mul_of_isDomain hC2_ne (pow_ne_zero k (X_ne_zero 0)),
        totalDegree_C, zero_add, totalDegree_X_pow]
    have hrhs_lt : (X 0 ^ (k - 2) - C 2 : MvPolynomial (Fin 2) K).totalDegree <
        (C 2 * X 0 ^ k * p).totalDegree := by
      have hrhs_le : (X 0 ^ (k - 2) - C 2 : MvPolynomial (Fin 2) K).totalDegree ≤ k - 2 :=
        (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X_pow]) (by simp))
      omega
    have hfq_deg : (f * q).totalDegree = k + p.totalDegree := by
      have hneg_deg : (C 2 * X 0 ^ k * p - (X 0 ^ (k - 2) - C 2)).totalDegree =
          k + p.totalDegree := by
        rw [totalDegree_sub_eq_left_of_lt hrhs_lt, hterm_deg]
      have hfq_neg : f * q = -(C 2 * X 0 ^ k * p - (X 0 ^ (k - 2) - C 2)) := by
        linear_combination hmain
      rw [hfq_neg, totalDegree_neg, hneg_deg]
    have hq_ne : q ≠ 0 := by
      rintro rfl; rw [mul_zero, totalDegree_zero] at hfq_deg; omega
    have hdeg_rel : 2 + q.totalDegree = k + p.totalDegree := by
      rw [← hfq_deg, totalDegree_mul_of_isDomain hf_ne hq_ne, hf_deg]
    have htop_sum :
        X 0 * X 1 * homogeneousComponent q.totalDegree q +
          C 2 * X 0 ^ k * homogeneousComponent p.totalDegree p = 0 := by
      have hcomp := congrArg (homogeneousComponent (k + p.totalDegree)) hmain
      rw [map_add, homogeneousComponent_eq_zero _ _ (hrhs_lt.trans_eq hterm_deg)] at hcomp
      have h1 : homogeneousComponent (k + p.totalDegree) (f * q) =
          X 0 * X 1 * homogeneousComponent q.totalDegree q := by
        have hmul := homogeneousComponent_mul_top f q
        rw [hf_deg, hf_top, hdeg_rel] at hmul
        exact hmul
      have h2 : homogeneousComponent (k + p.totalDegree) (C 2 * X 0 ^ k * p) =
          C 2 * X 0 ^ k * homogeneousComponent p.totalDegree p := by
        have hc2xk_deg : (C 2 * X 0 ^ k : MvPolynomial (Fin 2) K).totalDegree = k := by
          rw [totalDegree_mul_of_isDomain hC2_ne (pow_ne_zero k (X_ne_zero 0)),
            totalDegree_C, zero_add, totalDegree_X_pow]
        have hmul := homogeneousComponent_mul_top (C 2 * X 0 ^ k) p
        rw [hc2xk_deg, homogeneousComponent_C_mul, homogeneousComponent_X_pow] at hmul
        exact hmul
      rwa [h1, h2] at hcomp
    have hxpow1 : (X 0 : MvPolynomial (Fin 2) K) ^ k = X 0 * X 0 ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    have htop_rel :
        X 1 * homogeneousComponent q.totalDegree q =
          -C 2 * X 0 ^ (k - 1) * homogeneousComponent p.totalDegree p := by
      have hmul0 :
          (X 0 : MvPolynomial (Fin 2) K) *
            (X 1 * homogeneousComponent q.totalDegree q +
              C 2 * X 0 ^ (k - 1) * homogeneousComponent p.totalDegree p) = 0 := by
        linear_combination htop_sum - C 2 * homogeneousComponent p.totalDegree p * hxpow1
      have hzero := (mul_eq_zero.mp hmul0).resolve_left (X_ne_zero 0)
      linear_combination hzero
    have hgp_deg : (g * p).totalDegree = 2 + p.totalDegree := by
      rw [totalDegree_mul_of_isDomain (by intro h0; simp [h0] at hg_deg) hp_ne, hg_deg]
    have hlt1 : (1 : MvPolynomial (Fin 2) K).totalDegree < (g * p).totalDegree := by
      rw [totalDegree_one, hgp_deg]; omega
    have he₀₀_deg : e₀₀.totalDegree = 2 + p.totalDegree := by
      have he₀₀_neg : e₀₀ = -(g * p - 1) := by linear_combination he₀₀
      rw [he₀₀_neg, totalDegree_neg, totalDegree_sub_eq_left_of_lt hlt1, hgp_deg]
    have he₀₀_top :
        homogeneousComponent e₀₀.totalDegree e₀₀ =
          -C 2 * X 0 ^ 2 * homogeneousComponent p.totalDegree p := by
      have hsub := homogeneousComponent_sub_of_lt hlt1
      rw [totalDegree_sub_eq_left_of_lt hlt1, hgp_deg] at hsub
      have hmul := homogeneousComponent_mul_top g p
      rw [hg_deg, hg_top] at hmul
      rw [he₀₀_deg, show e₀₀ = -(g * p - 1) by linear_combination he₀₀, map_neg, hsub, hmul]
      ring
    have he₀₁_deg : e₀₁.totalDegree = 2 + q.totalDegree := by
      rw [he₀₁, totalDegree_mul_of_isDomain (pow_ne_zero 2 (X_ne_zero 0)) hq_ne,
        totalDegree_X_pow]
    have he₀₁_top :
        homogeneousComponent e₀₁.totalDegree e₀₁ =
          X 0 ^ 2 * homogeneousComponent q.totalDegree q := by
      have hmul := homogeneousComponent_mul_top (X 0 ^ 2 : MvPolynomial (Fin 2) K) q
      rw [totalDegree_X_pow, homogeneousComponent_X_pow] at hmul
      rw [he₀₁_deg, he₀₁, hmul]
    have hdvd_top := (homogeneousComponent_dvd_of_elementaryRowEquiv_one_zero hrowE
      (by omega) (by omega)).1 (by omega)
    rw [he₀₀_top, he₀₁_top] at hdvd_top
    obtain ⟨r, hr⟩ := hdvd_top
    have hq_top_eq :
        homogeneousComponent q.totalDegree q =
          -C 2 * homogeneousComponent p.totalDegree p * r := by
      refine mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (0 : Fin 2))) ?_
      linear_combination hr
    have hp_top_ne : homogeneousComponent p.totalDegree p ≠ 0 :=
      homogeneousComponent_totalDegree_ne_zero p hp_ne
    have hxr : X 1 * r = X 0 ^ (k - 1) := by
      refine mul_left_cancel₀
        (mul_ne_zero (neg_ne_zero.mpr hC2_ne) hp_top_ne) ?_
      linear_combination htop_rel - X 1 * hq_top_eq
    have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) hxr
    simp only [map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_pow] at hev
    exact zero_ne_one hev
  · intro k hk hEk
    have hY : (C (-((-1 : K)⁻¹)) * X 1 : MvPolynomial (Fin 2) K) = X 1 := by
      rw [inv_neg, inv_one, neg_neg, map_one, one_mul]
    rw [hY] at hEk
    obtain ⟨E, hE, hvec⟩ := elementaryRowEquiv_fin_two_iff_exists_sl2.mp hEk
    set e₀₀ := (E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0
    set e₀₁ := (E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 1
    set e₁₀ := (E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 0
    set e₁₁ := (E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 1
    have hrowE : ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![1, 0] ![e₀₀, e₀₁] := by
      rw [elementaryRowEquiv_fin_two_iff_exists_sl2]
      refine ⟨E, hE, ?_⟩
      funext j; fin_cases j <;> simp [e₀₀, e₀₁, vecMul, dotProduct, Fin.sum_univ_two]
    have heq0 : f * e₀₀ + g * e₁₀ = f := by
      simpa [e₀₀, e₁₀, vecMul, dotProduct, Fin.sum_univ_two] using congrFun hvec 0
    have heq1 : f * e₀₁ + g * e₁₁ = X 1 ^ k := by
      simpa [e₀₁, e₁₁, vecMul, dotProduct, Fin.sum_univ_two] using congrFun hvec 1
    have hdet : e₀₀ * e₁₁ - e₀₁ * e₁₀ = 1 := by
      rw [← Matrix.det_fin_two]; exact E.det_coe
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_eq_mul_of_relPrime_of_mul_add_mul_eq_zero (Or.inl hf_ne) hrel
      (show (e₀₀ - 1) * f + e₁₀ * g = 0 by linear_combination heq0)
    set p := -ψ
    have he₁₀ : e₁₀ = f * p := by simp only [p]; linear_combination hψ1
    have he₀₀ : e₀₀ = 1 - g * p := by simp only [p]; linear_combination hψ0
    have hmain : f * e₀₁ + C 2 * X 0 ^ 2 * X 1 ^ k * p = X 1 ^ k - C 2 * X 0 ^ 2 := by
      have hdet' : (1 - g * p) * e₁₁ - e₀₁ * (f * p) = 1 := by
        simpa [he₀₀, he₁₀] using hdet
      have hmain_g : f * e₀₁ + g * X 1 ^ k * p = X 1 ^ k - g := by
        linear_combination (1 - g * p) * heq1 - g * hdet'
      simpa [g, mul_assoc] using hmain_g
    have hrhs_le : (X 1 ^ k - C 2 * X 0 ^ 2 : MvPolynomial (Fin 2) K).totalDegree ≤ k :=
      (totalDegree_sub _ _).trans
        (max_le (by rw [totalDegree_X_pow]) (by rw [totalDegree_C_two_mul_X_zero_sq]; exact hk))
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hp0, mul_zero, add_zero] at hmain
      have hlhs_ev :
          MvPolynomial.eval (![0, 1] : Fin 2 → K) (homogeneousComponent k (f * e₀₁)) = 0 := by
        rcases eq_or_ne e₀₁ 0 with h0 | hne0
        · simp [h0]
        · have hdeg_le : 2 + e₀₁.totalDegree ≤ k := by
            have hd : (f * e₀₁).totalDegree = 2 + e₀₁.totalDegree := by
              rw [totalDegree_mul_of_isDomain hf_ne hne0, hf_deg]
            rw [← hd, hmain]; exact hrhs_le
          rcases lt_or_eq_of_le hdeg_le with hlt | heq
          · have hd : (f * e₀₁).totalDegree < k := by
              rw [totalDegree_mul_of_isDomain hf_ne hne0, hf_deg]; exact hlt
            rw [homogeneousComponent_eq_zero _ _ hd]; simp
          · have hmul := homogeneousComponent_mul_top f e₀₁
            rw [hf_deg, hf_top, heq] at hmul
            rw [hmul]; simp
      have hrhs_ev :
          MvPolynomial.eval (![0, 1] : Fin 2 → K)
            (homogeneousComponent k (X 1 ^ k - C 2 * X 0 ^ 2 : MvPolynomial (Fin 2) K)) = 1 := by
        rw [map_sub, homogeneousComponent_X_pow]
        rcases eq_or_ne k 2 with rfl | hk2
        · rw [homogeneousComponent_C_two_mul_X_zero_sq]; simp
        · rw [homogeneousComponent_eq_zero _ _
            (by rw [totalDegree_C_two_mul_X_zero_sq]; omega)]
          simp
      rw [hmain, hrhs_ev] at hlhs_ev
      exact one_ne_zero hlhs_ev
    have hc2x2y_deg : (C 2 * X 0 ^ 2 * X 1 ^ k : MvPolynomial (Fin 2) K).totalDegree = 2 + k := by
      have hc2x2_ne : (C 2 * X 0 ^ 2 : MvPolynomial (Fin 2) K) ≠ 0 :=
        mul_ne_zero hC2_ne (pow_ne_zero 2 (X_ne_zero 0))
      rw [totalDegree_mul_of_isDomain hc2x2_ne (pow_ne_zero k (X_ne_zero 1)),
        totalDegree_C_two_mul_X_zero_sq, totalDegree_X_pow]
    have hterm_deg : (C 2 * X 0 ^ 2 * X 1 ^ k * p).totalDegree = 2 + k + p.totalDegree := by
      have hc2x2y_ne : (C 2 * X 0 ^ 2 * X 1 ^ k : MvPolynomial (Fin 2) K) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hC2_ne (pow_ne_zero 2 (X_ne_zero 0)))
          (pow_ne_zero k (X_ne_zero 1))
      rw [totalDegree_mul_of_isDomain hc2x2y_ne hp_ne, hc2x2y_deg]
    have hrhs_lt : (X 1 ^ k - C 2 * X 0 ^ 2 : MvPolynomial (Fin 2) K).totalDegree <
        (C 2 * X 0 ^ 2 * X 1 ^ k * p).totalDegree := by omega
    have hfe₀₁_deg : (f * e₀₁).totalDegree = 2 + k + p.totalDegree := by
      have hfe₀₁_neg :
          f * e₀₁ = -(C 2 * X 0 ^ 2 * X 1 ^ k * p - (X 1 ^ k - C 2 * X 0 ^ 2)) := by
        linear_combination hmain
      rw [hfe₀₁_neg, totalDegree_neg, totalDegree_sub_eq_left_of_lt hrhs_lt, hterm_deg]
    have he₀₁_ne : e₀₁ ≠ 0 := by
      intro h0; rw [h0, mul_zero, totalDegree_zero] at hfe₀₁_deg; omega
    have he₀₁_deg : e₀₁.totalDegree = k + p.totalDegree := by
      have hd : (f * e₀₁).totalDegree = 2 + e₀₁.totalDegree := by
        rw [totalDegree_mul_of_isDomain hf_ne he₀₁_ne, hf_deg]
      omega
    have htop_sum :
        X 0 * X 1 * homogeneousComponent e₀₁.totalDegree e₀₁ +
          C 2 * X 0 ^ 2 * X 1 ^ k * homogeneousComponent p.totalDegree p = 0 := by
      have hcomp := congrArg (homogeneousComponent (2 + k + p.totalDegree)) hmain
      rw [map_add, homogeneousComponent_eq_zero _ _ (hrhs_lt.trans_eq hterm_deg)] at hcomp
      have h1 : homogeneousComponent (2 + k + p.totalDegree) (f * e₀₁) =
          X 0 * X 1 * homogeneousComponent e₀₁.totalDegree e₀₁ := by
        have hmul := homogeneousComponent_mul_top f e₀₁
        have hd_eq : f.totalDegree + e₀₁.totalDegree = 2 + k + p.totalDegree := by omega
        rw [hd_eq, hf_deg, hf_top] at hmul
        exact hmul
      have h2 : homogeneousComponent (2 + k + p.totalDegree) (C 2 * X 0 ^ 2 * X 1 ^ k * p) =
          C 2 * X 0 ^ 2 * X 1 ^ k * homogeneousComponent p.totalDegree p := by
        have hmul := homogeneousComponent_mul_top (C 2 * X 0 ^ 2 * X 1 ^ k) p
        have h2a := homogeneousComponent_mul_top
          (C 2 * X 0 ^ 2 : MvPolynomial (Fin 2) K) (X 1 ^ k)
        rw [totalDegree_C_two_mul_X_zero_sq, totalDegree_X_pow,
          homogeneousComponent_C_two_mul_X_zero_sq, homogeneousComponent_X_pow] at h2a
        rw [hc2x2y_deg, h2a] at hmul
        exact hmul
      rwa [h1, h2] at hcomp
    have hypow1 : (X 1 : MvPolynomial (Fin 2) K) ^ k = X 1 * X 1 ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    have he₀₁_top :
        homogeneousComponent e₀₁.totalDegree e₀₁ =
          -C 2 * X 0 * X 1 ^ (k - 1) * homogeneousComponent p.totalDegree p := by
      have hmul0 :
          (X 0 * X 1 : MvPolynomial (Fin 2) K) *
            (homogeneousComponent e₀₁.totalDegree e₀₁ +
              C 2 * X 0 * X 1 ^ (k - 1) * homogeneousComponent p.totalDegree p) = 0 := by
        have hx2 : (X 0 : MvPolynomial (Fin 2) K) ^ 2 = X 0 * X 0 := sq (X 0)
        linear_combination htop_sum -
          C 2 * (X 0 ^ 2) * homogeneousComponent p.totalDegree p * hypow1 -
          C 2 * X 1 * X 1 ^ (k - 1) * homogeneousComponent p.totalDegree p * hx2
      have hzero := (mul_eq_zero.mp hmul0).resolve_left
        (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
      linear_combination hzero
    have hgp_deg : (g * p).totalDegree = 2 + p.totalDegree := by
      rw [totalDegree_mul_of_isDomain (by intro h0; simp [h0] at hg_deg) hp_ne, hg_deg]
    have hlt1 : (1 : MvPolynomial (Fin 2) K).totalDegree < (g * p).totalDegree := by
      rw [totalDegree_one, hgp_deg]; omega
    have he₀₀_deg : e₀₀.totalDegree = 2 + p.totalDegree := by
      have he₀₀_neg : e₀₀ = -(g * p - 1) := by linear_combination he₀₀
      rw [he₀₀_neg, totalDegree_neg, totalDegree_sub_eq_left_of_lt hlt1, hgp_deg]
    have he₀₀_top :
        homogeneousComponent e₀₀.totalDegree e₀₀ =
          -C 2 * X 0 ^ 2 * homogeneousComponent p.totalDegree p := by
      have hsub := homogeneousComponent_sub_of_lt hlt1
      rw [totalDegree_sub_eq_left_of_lt hlt1, hgp_deg] at hsub
      have hmul := homogeneousComponent_mul_top g p
      rw [hg_deg, hg_top] at hmul
      rw [he₀₀_deg, show e₀₀ = -(g * p - 1) by linear_combination he₀₀, map_neg, hsub, hmul]
      ring
    have hdvd_top := (homogeneousComponent_dvd_of_elementaryRowEquiv_one_zero hrowE
      (by omega) (by omega)).1 (by omega)
    rw [he₀₀_top, he₀₁_top] at hdvd_top
    obtain ⟨r, hr⟩ := hdvd_top
    have hp_top_ne : homogeneousComponent p.totalDegree p ≠ 0 :=
      homogeneousComponent_totalDegree_ne_zero p hp_ne
    have hxr : X 1 ^ (k - 1) = X 0 * r := by
      refine mul_left_cancel₀
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hC2_ne) (X_ne_zero 0)) hp_top_ne) ?_
      linear_combination hr
    have hev := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) hxr
    simp only [map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_pow] at hev
    exact one_ne_zero hev

end UnscaledLemma7Counterexample

end Papers.arxiv_2412_03688
