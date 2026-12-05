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

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2412_03688.CohnObstruction
public import Papers.arxiv_2412_03688.UnimodularRows

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Rat.Cast.CharZero
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Decomposition of Matrices in `SL(2, K[x, y])` with a Quadratic Entry

This module formalizes Section 3 (*The main theorem*: Lemma 7 and Theorem 1) of Chapovskyi,
Kozachok, and Petravchuk, *Decomposition of matrices from `SL_2(K[x, y])`* (`arXiv:2412.03688v1`).

## Main declarations

* `Papers.«arxiv-2412.03688».elementaryRowEquiv_X_mul_Y_add_C`,
  `Papers.«arxiv-2412.03688».exists_list_isSl2Elementary_X_mul_Y_add_C`: elementary row reduction
  of unimodular pairs `(x y + γ, g)` over any field `K` to `(1, 0)`, `(x y + γ, α x^k)`, or
  `(x y + γ, α (-γ⁻¹ y)^k)` with `γ ≠ 0`, `α ≠ 0`, and `2 ≤ k`.
* `Papers.«arxiv-2412.03688».parabolicCoreMatrix`,
  `Papers.«arxiv-2412.03688».hyperbolicQuotientPoly`,
  `Papers.«arxiv-2412.03688».hyperbolicCoreMatrix`,
  `Papers.«arxiv-2412.03688».hyperbolicSwapAut`: canonical parabolic and hyperbolic core matrices
  in `SL(2, K[x, y])` and the dual hyperbolic coordinate-swap automorphism
  `x ↦ -γ⁻¹ y, y ↦ -γ x`.
* `Papers.«arxiv-2412.03688».exists_aut_sl2_decomposition_of_totalDegree_le_two`,
  `Papers.«arxiv-2412.03688».exists_aut_sl2_decomposition_of_totalDegree_eq_two`: subgroup
  formulations of the main decomposition theorem for matrices in `SL(2, K[x, y])` having an entry
  of total degree `≤ 2` (respectively `= 2`) over an algebraically closed field `K` of
  characteristic zero.
* `Papers.«arxiv-2412.03688».exists_aut_list_sl2_decomposition_of_totalDegree_le_two`,
  `Papers.«arxiv-2412.03688».exists_aut_list_sl2_decomposition_of_totalDegree_eq_two`: explicit
  nonempty elementary-matrix list formulations of the main decomposition theorem.
* `Papers.«arxiv-2412.03688».main_decomposition_core_witness`,
  `Papers.«arxiv-2412.03688».cohnMatrix_algebraicClosure_rat_decomposition_witness`: non-vacuity
  verification that both canonical core matrix families satisfy the degree-`2` hypothesis and that
  `cohnMatrix (AlgebraicClosure ℚ)` genuinely inhabits the non-elementary branch.

## Source correspondence

* Lemma 7 (`\label{lem7}`, `main.tex`, lines 197–221):
  `elementaryRowEquiv_X_mul_Y_add_C`, `exists_list_isSl2Elementary_X_mul_Y_add_C`.
* Theorem 1 (`\label{th1}`, lines 223–259; Abstract line 78; Introduction line 89):
  `parabolicCoreMatrix`, `hyperbolicQuotientPoly`, `hyperbolicCoreMatrix`, `hyperbolicSwapAut`,
  `exists_aut_sl2_decomposition_of_totalDegree_le_two`,
  `exists_aut_sl2_decomposition_of_totalDegree_eq_two`,
  `exists_aut_list_sl2_decomposition_of_totalDegree_le_two`,
  `exists_aut_list_sl2_decomposition_of_totalDegree_eq_two`,
  `main_decomposition_core_witness`,
  `cohnMatrix_algebraicClosure_rat_decomposition_witness`.
-/

public section

namespace Papers.arxiv_2412_03688

open Matrix Matrix.SpecialLinearGroup MvPolynomial

/-! ## Elementary reduction of `(x y + γ, g)` -/

section HyperbolicRowReduction

private lemma exists_X_mul_Y_pow_mod_X_mul_Y_add_C {K : Type*} [CommRing K]
    (γ : K) (m : ℕ) :
    ∃ q : MvPolynomial (Fin 2) K,
      (X 0 * X 1 : MvPolynomial (Fin 2) K) ^ m =
        C ((-γ) ^ m) + q * (X 0 * X 1 + C γ) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨X 0 * X 1 * q + C ((-γ) ^ m), ?_⟩
    rw [pow_succ', pow_succ', hq, map_mul, map_neg]
    ring

private lemma exists_monomial_mod_X_mul_Y_add_C {K : Type*} [CommRing K]
    (γ : K) (s : Fin 2 →₀ ℕ) (c : K) :
    ∃ (φ ψ : Polynomial K) (h : MvPolynomial (Fin 2) K),
      ψ.coeff 0 = 0 ∧
        monomial s c =
          φ.toMvPolynomial 0 + ψ.toMvPolynomial 1 + h * (X 0 * X 1 + C γ) := by
  have hmon :
      (monomial s c : MvPolynomial (Fin 2) K) = C c * (X 0 ^ s 0 * X 1 ^ s 1) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  by_cases hs : s 1 ≤ s 0
  · obtain ⟨q, hq⟩ := exists_X_mul_Y_pow_mod_X_mul_Y_add_C γ (s 1)
    refine ⟨Polynomial.C (c * (-γ) ^ s 1) * Polynomial.X ^ (s 0 - s 1), 0,
      C c * X 0 ^ (s 0 - s 1) * q, Polynomial.coeff_zero 0, ?_⟩
    have hs0 : s 0 = s 0 - s 1 + s 1 := (Nat.sub_add_cancel hs).symm
    conv_lhs => rw [hmon, hs0, pow_add]
    simp only [map_mul, map_pow, map_zero, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, add_zero]
    calc
      C c * (X 0 ^ (s 0 - s 1) * X 0 ^ s 1 * X 1 ^ s 1) =
          C c * X 0 ^ (s 0 - s 1) * (X 0 * X 1) ^ s 1 := by rw [mul_pow]; ring
      _ = C c * X 0 ^ (s 0 - s 1) * (C ((-γ) ^ s 1) + q * (X 0 * X 1 + C γ)) := by rw [hq]
      _ = C c * C (-γ) ^ s 1 * X 0 ^ (s 0 - s 1) +
          C c * X 0 ^ (s 0 - s 1) * q * (X 0 * X 1 + C γ) := by rw [map_pow]; ring
  · obtain ⟨q, hq⟩ := exists_X_mul_Y_pow_mod_X_mul_Y_add_C γ (s 0)
    have hne : (0 : ℕ) ≠ s 1 - s 0 := by omega
    refine ⟨0, Polynomial.C (c * (-γ) ^ s 0) * Polynomial.X ^ (s 1 - s 0),
      C c * X 1 ^ (s 1 - s 0) * q, ?_, ?_⟩
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        mul_zero]
    · have hs1 : s 1 = s 0 + (s 1 - s 0) := by omega
      conv_lhs => rw [hmon, hs1, pow_add]
      simp only [map_mul, map_pow, map_zero, Polynomial.toMvPolynomial_C,
        Polynomial.toMvPolynomial_X, zero_add]
      calc
        C c * (X 0 ^ s 0 * (X 1 ^ s 0 * X 1 ^ (s 1 - s 0))) =
            C c * X 1 ^ (s 1 - s 0) * (X 0 * X 1) ^ s 0 := by rw [mul_pow]; ring
        _ = C c * X 1 ^ (s 1 - s 0) * (C ((-γ) ^ s 0) + q * (X 0 * X 1 + C γ)) := by rw [hq]
        _ = C c * C (-γ) ^ s 0 * X 1 ^ (s 1 - s 0) +
            C c * X 1 ^ (s 1 - s 0) * q * (X 0 * X 1 + C γ) := by rw [map_pow]; ring

private lemma exists_elementaryRowEquiv_mod_X_mul_Y_add_C {K : Type*} [CommRing K]
    (γ : K) (g : MvPolynomial (Fin 2) K) :
    ∃ φ ψ : Polynomial K, ψ.coeff 0 = 0 ∧
      ElementaryRowEquiv (MvPolynomial (Fin 2) K)
        ![X 0 * X 1 + C γ, g]
        ![X 0 * X 1 + C γ, φ.toMvPolynomial 0 + ψ.toMvPolynomial 1] := by
  classical
  have hdiv :
      ∃ (φ ψ : Polynomial K) (h : MvPolynomial (Fin 2) K),
        ψ.coeff 0 = 0 ∧
          g = φ.toMvPolynomial 0 + ψ.toMvPolynomial 1 + h * (X 0 * X 1 + C γ) := by
    choose φs ψs hs hψ0 hmon using fun s ↦ exists_monomial_mod_X_mul_Y_add_C γ s (g.coeff s)
    refine ⟨∑ s ∈ g.support, φs s, ∑ s ∈ g.support, ψs s, ∑ s ∈ g.support, hs s, ?_, ?_⟩
    · change (Polynomial.lcoeff K 0) (∑ s ∈ g.support, ψs s) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero fun s _ ↦ hψ0 s
    · conv_lhs => rw [g.as_sum]
      rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ hmon s
  obtain ⟨φ, ψ, h, hψ0, hg_eq⟩ := hdiv
  refine ⟨φ, ψ, hψ0, ?_⟩
  have hstep := elementaryRowEquiv_pair_add_right (X 0 * X 1 + C γ) g (-h)
  have hrow :
      g + -h * (X 0 * X 1 + C γ) = φ.toMvPolynomial 0 + ψ.toMvPolynomial 1 := by
    linear_combination hg_eq
  rwa [hrow] at hstep

private lemma coeff_laurent_C_mul_T {K : Type*} [Semiring K] (a : K) (k m : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T k).coeff m = if k = m then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma coeff_laurent_aeval_T_one {K : Type*} [CommRing K]
    (φ : Polynomial K) (m : ℤ) :
    (Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial K) φ).coeff m =
      if 0 ≤ m then φ.coeff m.toNat else 0 := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.T_pow,
      mul_one, coeff_laurent_C_mul_T, Polynomial.coeff_monomial]
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      simp [Nat.cast_inj, Finsupp.single_apply]
    · rw [ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm]

private lemma coeff_laurent_aeval_C_mul_T_neg_one {K : Type*} [CommRing K]
    (γ : K) (ψ : Polynomial K) (m : ℤ) :
    (Polynomial.aeval
        (LaurentPolynomial.C (-γ) * LaurentPolynomial.T (-1) : LaurentPolynomial K) ψ).coeff m =
      if m ≤ 0 then ψ.coeff (-m).toNat * (-γ) ^ (-m).toNat else 0 := by
  induction ψ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← LaurentPolynomial.C_eq_algebraMap, mul_pow,
      LaurentPolynomial.T_pow, mul_neg_one, ← map_pow, ← mul_assoc, ← map_mul,
      coeff_laurent_C_mul_T, Polynomial.coeff_monomial]
    by_cases hm : m ≤ 0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
      by_cases hnk : n = k <;> simp [hm, hnk]
    · rw [ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm]

private lemma elementaryRowEquiv_one_zero_of_right_totalDegree_le_one {K : Type*} [Field K]
    {f g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g])
    (hg : g.totalDegree ≤ 1) :
    ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![f, g] ![1, 0] := by
  have hswap := elementaryRowEquiv_pair_swap_neg f g
  have huni_swap : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![-g, f] :=
    hswap.isUnimodular_iff.mp huni
  exact hswap.trans
    (elementaryRowEquiv_one_zero_of_totalDegree_le_one huni_swap (by rwa [totalDegree_neg]))

/-- Over `K[x, y]` for any field `K`, every unimodular row `![X 0 * X 1 + C γ, g]` is elementarily
row-equivalent to `![1, 0]`, to `![X 0 * X 1 + C γ, C α * X 0 ^ k]`, or to
`![X 0 * X 1 + C γ, C α * (C (-γ⁻¹) * X 1) ^ k]` for some `α ≠ 0` in `K` and `2 ≤ k` (with
`γ ≠ 0` in the latter two cases). -/
theorem elementaryRowEquiv_X_mul_Y_add_C {K : Type*} [Field K]
    {γ : K} {g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![X 0 * X 1 + C γ, g]) :
    ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![X 0 * X 1 + C γ, g] ![1, 0] ∨
      (∃ (α : K) (k : ℕ), γ ≠ 0 ∧ α ≠ 0 ∧ 2 ≤ k ∧
        ElementaryRowEquiv (MvPolynomial (Fin 2) K)
          ![X 0 * X 1 + C γ, g] ![X 0 * X 1 + C γ, C α * X 0 ^ k]) ∨
      ∃ (α : K) (k : ℕ), γ ≠ 0 ∧ α ≠ 0 ∧ 2 ≤ k ∧
        ElementaryRowEquiv (MvPolynomial (Fin 2) K)
          ![X 0 * X 1 + C γ, g]
          ![X 0 * X 1 + C γ, C α * (C (-γ⁻¹) * X 1) ^ k] := by
  obtain ⟨φ, ψ, hψ0, hred⟩ := exists_elementaryRowEquiv_mod_X_mul_Y_add_C γ g
  set f : MvPolynomial (Fin 2) K := X 0 * X 1 + C γ
  set g' : MvPolynomial (Fin 2) K := φ.toMvPolynomial 0 + ψ.toMvPolynomial 1
  have huni' : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g'] :=
    hred.isUnimodular_iff.mp huni
  obtain ⟨P, Q, hPQ⟩ := isUnimodular_pair_iff.mp huni'
  by_cases hγ : γ = 0
  · let τ₁ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![0, Polynomial.X]
    have hτ₁f : τ₁ f = 0 := by simp [τ₁, f, hγ]
    have hφ_zero : Polynomial.aeval (0 : Polynomial K) φ = Polynomial.C (φ.coeff 0) := by
      rw [← Polynomial.comp_eq_aeval, Polynomial.comp_zero, Polynomial.coeff_zero_eq_eval_zero]
    have hτ₁g' : τ₁ g' = Polynomial.C (φ.coeff 0) + ψ := by
      simp [τ₁, g', hφ_zero]
    have hψ_unit : IsUnit (Polynomial.C (φ.coeff 0) + ψ) := by
      have heval := congrArg τ₁ hPQ
      simp only [map_add, map_mul, map_one, hτ₁f, mul_zero, zero_add, hτ₁g'] at heval
      exact isUnit_iff_exists_inv'.mpr ⟨τ₁ Q, heval⟩
    obtain ⟨c₁, -, hc₁⟩ := Polynomial.isUnit_iff.mp hψ_unit
    have hψ_eq_zero : ψ = 0 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using hψ0
      · have hc := congrArg (fun p : Polynomial K ↦ p.coeff n) hc₁.symm
        simpa [Polynomial.coeff_C, hn] using hc
    let τ₀ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![Polynomial.X, 0]
    have hτ₀f : τ₀ f = 0 := by simp [τ₀, f, hγ]
    have hτ₀g' : τ₀ g' = φ := by simp [τ₀, g', hψ_eq_zero]
    have hφ_unit : IsUnit φ := by
      have heval := congrArg τ₀ hPQ
      simp only [map_add, map_mul, map_one, hτ₀f, mul_zero, zero_add, hτ₀g'] at heval
      exact isUnit_iff_exists_inv'.mpr ⟨τ₀ Q, heval⟩
    obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hφ_unit
    have hg'_eq : g' = C c := by simp [g', ← hc_eq, hψ_eq_zero]
    rw [hg'_eq] at hred
    exact Or.inl (hred.trans (elementaryRowEquiv_pair_one_zero_of_isUnit_right (hc_unit.map C)))
  · let Φ : MvPolynomial (Fin 2) K →ₐ[K] LaurentPolynomial K :=
      aeval ![LaurentPolynomial.T 1, LaurentPolynomial.C (-γ) * LaurentPolynomial.T (-1)]
    have hΦf : Φ f = 0 := by
      simp only [Φ, f, map_add, map_mul, aeval_X, aeval_C,
        ← LaurentPolynomial.C_eq_algebraMap, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc, neg_add_cancel,
        LaurentPolynomial.T_zero, mul_one, ← map_add, neg_add_cancel, map_zero]
    have hΦg' :
        Φ g' =
          Polynomial.aeval (LaurentPolynomial.T 1) φ +
            Polynomial.aeval (LaurentPolynomial.C (-γ) * LaurentPolynomial.T (-1)) ψ := by
      simp [Φ, g']
    have hunit : IsUnit (Φ g') := by
      have heval := congrArg Φ hPQ
      simp only [map_add, map_mul, map_one, hΦf, mul_zero, zero_add] at heval
      exact isUnit_iff_exists_inv'.mpr ⟨Φ Q, heval⟩
    obtain ⟨α, hαu, m, hm_eq⟩ := LaurentPolynomial.isUnit_iff.mp hunit
    have hα0 : α ≠ 0 := hαu.ne_zero
    have hcoeff_nonneg : ∀ n : ℕ, (Φ g').coeff (n : ℤ) = φ.coeff n := fun n ↦ by
      rw [hΦg', AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_laurent_aeval_T_one,
        coeff_laurent_aeval_C_mul_T_neg_one]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hψ0]
      · simp [hn]
    have hcoeff_neg :
        ∀ j : ℕ, 1 ≤ j → (Φ g').coeff (-(j : ℤ)) = ψ.coeff j * (-γ) ^ j := fun j hj ↦ by
      rw [hΦg', AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_laurent_aeval_T_one,
        coeff_laurent_aeval_C_mul_T_neg_one]
      have hj0 : j ≠ 0 := by omega
      simp [hj0]
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      have hψ_zero : ψ = 0 := by
        ext j
        rcases eq_or_ne j 0 with rfl | hj0
        · simpa using hψ0
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          have hc := hcoeff_neg j hj1
          rw [← hm_eq, coeff_laurent_C_mul_T,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hc
          exact (mul_eq_zero.mp hc.symm).resolve_right (pow_ne_zero j (neg_ne_zero.mpr hγ))
      have hφ_eq : φ = Polynomial.C α * Polynomial.X ^ m := by
        ext n
        have hc := hcoeff_nonneg n
        rw [← hm_eq, coeff_laurent_C_mul_T] at hc
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
        simpa [Nat.cast_inj, eq_comm] using hc.symm
      have hg'_eq : g' = C α * X 0 ^ m := by
        simp [g', hφ_eq, hψ_zero]
      rw [hg'_eq] at hred huni'
      by_cases hm2 : 2 ≤ m
      · exact Or.inr (Or.inl ⟨α, m, hγ, hα0, hm2, hred⟩)
      · have hdeg : (C α * X 0 ^ m : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
          (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow]; omega)
        exact Or.inl
          (hred.trans (elementaryRowEquiv_one_zero_of_right_totalDegree_le_one huni' hdeg))
    · have hk_ex : ∃ k : ℕ, 1 ≤ k ∧ m = -(k : ℤ) := ⟨(-m).toNat, by omega, by omega⟩
      obtain ⟨k, hk1, rfl⟩ := hk_ex
      have hφ_zero : φ = 0 := by
        ext n
        have hc := hcoeff_nonneg n
        rw [← hm_eq, coeff_laurent_C_mul_T,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hc
        simpa using hc.symm
      have hψ_eq : ψ = Polynomial.C (α * (-γ⁻¹) ^ k) * Polynomial.X ^ k := by
        ext j
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [hψ0, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          have hc := hcoeff_neg j hj1
          rw [← hm_eq, coeff_laurent_C_mul_T] at hc
          by_cases hjk : k = j
          · subst hjk
            simp only [ite_true] at hc ⊢
            have hpow_mul : ((-γ) ^ k) * (-γ⁻¹) ^ k = 1 := by
              rw [← mul_pow, neg_mul_neg, mul_inv_cancel₀ hγ, one_pow]
            calc
              ψ.coeff k = ψ.coeff k * ((-γ) ^ k * (-γ⁻¹) ^ k) := by rw [hpow_mul, mul_one]
              _ = α * (-γ⁻¹) ^ k := by rw [← mul_assoc, ← hc]
          · have hneq : (-(k : ℤ)) ≠ -(j : ℤ) := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneq] at hc
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk]
            exact (mul_eq_zero.mp hc.symm).resolve_right (pow_ne_zero j (neg_ne_zero.mpr hγ))
      have hg'_eq : g' = C α * (C (-γ⁻¹) * X 1) ^ k := by
        simp only [g', hφ_zero, hψ_eq, map_zero, zero_add, map_mul, map_pow,
          Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X, mul_pow]
        ring
      rw [hg'_eq] at hred huni'
      by_cases hk2 : 2 ≤ k
      · exact Or.inr (Or.inr ⟨α, k, hγ, hα0, hk2, hred⟩)
      · have hk_eq_one : k = 1 := by omega
        rw [hk_eq_one, pow_one] at hred huni'
        have hdeg : (C α * (C (-γ⁻¹) * X 1) : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
          rw [← mul_assoc, ← map_mul]
          exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
        exact Or.inl
          (hred.trans (elementaryRowEquiv_one_zero_of_right_totalDegree_le_one huni' hdeg))

/-- Explicit nonempty elementary-matrix list formulation of `elementaryRowEquiv_X_mul_Y_add_C`. -/
theorem exists_list_isSl2Elementary_X_mul_Y_add_C {K : Type*} [Field K]
    {γ : K} {g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![X 0 * X 1 + C γ, g]) :
    (∃ Bs : List (SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)),
        Bs ≠ [] ∧ (∀ B ∈ Bs, IsSl2Elementary B) ∧
          (![X 0 * X 1 + C γ, g] : Fin 2 → MvPolynomial (Fin 2) K) ᵥ*
            ((Bs.prod : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
              Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) = ![1, 0]) ∨
      (∃ (α : K) (k : ℕ) (Bs : List (SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K))),
        γ ≠ 0 ∧ α ≠ 0 ∧ 2 ≤ k ∧ Bs ≠ [] ∧ (∀ B ∈ Bs, IsSl2Elementary B) ∧
          (![X 0 * X 1 + C γ, g] : Fin 2 → MvPolynomial (Fin 2) K) ᵥ*
            ((Bs.prod : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
              Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) =
            ![X 0 * X 1 + C γ, C α * X 0 ^ k]) ∨
      ∃ (α : K) (k : ℕ) (Bs : List (SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K))),
        γ ≠ 0 ∧ α ≠ 0 ∧ 2 ≤ k ∧ Bs ≠ [] ∧ (∀ B ∈ Bs, IsSl2Elementary B) ∧
          (![X 0 * X 1 + C γ, g] : Fin 2 → MvPolynomial (Fin 2) K) ᵥ*
            ((Bs.prod : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
              Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) =
            ![X 0 * X 1 + C γ, C α * (C (-γ⁻¹) * X 1) ^ k] := by
  rcases elementaryRowEquiv_X_mul_Y_add_C huni with h0 | ⟨α, k, hγ, hα, hk, h1⟩ |
      ⟨α, k, hγ, hα, hk, h2⟩
  · exact Or.inl (elementaryRowEquiv_fin_two_iff_exists_list.mp h0)
  · obtain ⟨Bs, hne, hBs, hprod⟩ := elementaryRowEquiv_fin_two_iff_exists_list.mp h1
    exact Or.inr (Or.inl ⟨α, k, Bs, hγ, hα, hk, hne, hBs, hprod⟩)
  · obtain ⟨Bs, hne, hBs, hprod⟩ := elementaryRowEquiv_fin_two_iff_exists_list.mp h2
    exact Or.inr (Or.inr ⟨α, k, Bs, hγ, hα, hk, hne, hBs, hprod⟩)

end HyperbolicRowReduction

/-! ## Canonical parabolic and hyperbolic core matrices in `SL(2, K[x, y])` -/

section CoreMatrices

private lemma det_parabolicCoreMatrix_aux {K : Type*} [Field K] {δ : K} (hδ : δ ≠ 0)
    (ψ : Polynomial K) :
    (Matrix.of
      ![![(X 0 : MvPolynomial (Fin 2) K) ^ 2, X 0 * ψ.toMvPolynomial 1 + C δ],
        ![C (δ ^ 2)⁻¹ * (X 0 * ψ.toMvPolynomial 1 - C δ),
          C (δ ^ 2)⁻¹ * (ψ.toMvPolynomial 1) ^ 2]]).det = 1 := by
  rw [Matrix.det_fin_two_of]
  calc
    (X 0 : MvPolynomial (Fin 2) K) ^ 2 * (C (δ ^ 2)⁻¹ * (ψ.toMvPolynomial 1) ^ 2) -
        (X 0 * ψ.toMvPolynomial 1 + C δ) *
          (C (δ ^ 2)⁻¹ * (X 0 * ψ.toMvPolynomial 1 - C δ)) =
        C (δ ^ 2)⁻¹ * (C δ) ^ 2 := by ring
    _ = C ((δ ^ 2)⁻¹ * δ ^ 2) := by rw [← map_pow, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hδ), map_one]

/-- The canonical parabolic core matrix
`[[x^2, x ψ(y) + δ], [δ⁻² (x ψ(y) - δ), δ⁻² ψ(y)^2]] ∈ SL(2, K[x, y])` for `δ ≠ 0`. -/
noncomputable def parabolicCoreMatrix {K : Type*} [Field K] (δ : K) (hδ : δ ≠ 0)
    (ψ : Polynomial K) : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K) :=
  ⟨Matrix.of
    ![![X 0 ^ 2, X 0 * ψ.toMvPolynomial 1 + C δ],
      ![C (δ ^ 2)⁻¹ * (X 0 * ψ.toMvPolynomial 1 - C δ),
        C (δ ^ 2)⁻¹ * (ψ.toMvPolynomial 1) ^ 2]],
    det_parabolicCoreMatrix_aux hδ ψ⟩

/-- Definitional matrix unfolding of `parabolicCoreMatrix`. -/
theorem parabolicCoreMatrix_def {K : Type*} [Field K] (δ : K) (hδ : δ ≠ 0)
    (ψ : Polynomial K) :
    (parabolicCoreMatrix δ hδ ψ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) =
      Matrix.of
        ![![X 0 ^ 2, X 0 * ψ.toMvPolynomial 1 + C δ],
          ![C (δ ^ 2)⁻¹ * (X 0 * ψ.toMvPolynomial 1 - C δ),
            C (δ ^ 2)⁻¹ * (ψ.toMvPolynomial 1) ^ 2]] := by rfl

@[simp, grind =]
theorem parabolicCoreMatrix_apply_zero_zero {K : Type*} [Field K] (δ : K) (hδ : δ ≠ 0)
    (ψ : Polynomial K) :
    (parabolicCoreMatrix δ hδ ψ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0 =
      X 0 ^ 2 := by rfl

@[simp, grind =]
theorem parabolicCoreMatrix_apply_zero_one {K : Type*} [Field K] (δ : K) (hδ : δ ≠ 0)
    (ψ : Polynomial K) :
    (parabolicCoreMatrix δ hδ ψ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 1 =
      X 0 * ψ.toMvPolynomial 1 + C δ := by rfl

@[simp, grind =]
theorem parabolicCoreMatrix_apply_one_zero {K : Type*} [Field K] (δ : K) (hδ : δ ≠ 0)
    (ψ : Polynomial K) :
    (parabolicCoreMatrix δ hδ ψ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 0 =
      C (δ ^ 2)⁻¹ * (X 0 * ψ.toMvPolynomial 1 - C δ) := by rfl

@[simp, grind =]
theorem parabolicCoreMatrix_apply_one_one {K : Type*} [Field K] (δ : K) (hδ : δ ≠ 0)
    (ψ : Polynomial K) :
    (parabolicCoreMatrix δ hδ ψ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 1 =
      C (δ ^ 2)⁻¹ * (ψ.toMvPolynomial 1) ^ 2 := by rfl

/-- The geometric-series polynomial
`γ⁻¹ ∑_{j=0}^{k-1} (-γ⁻¹ x y)^j = (1 - (-γ⁻¹ x y)^k) / (γ + x y)` in `K[x, y]`. -/
noncomputable def hyperbolicQuotientPoly {K : Type*} [Field K] (γ : K) (k : ℕ) :
    MvPolynomial (Fin 2) K :=
  C γ⁻¹ * ∑ j ∈ Finset.range k, (C (-γ⁻¹) * X 0 * X 1) ^ j

/-- Definitional unfolding of `hyperbolicQuotientPoly`. -/
theorem hyperbolicQuotientPoly_def {K : Type*} [Field K] (γ : K) (k : ℕ) :
    hyperbolicQuotientPoly γ k =
      C γ⁻¹ * ∑ j ∈ Finset.range k, (C (-γ⁻¹) * X 0 * X 1) ^ j := by rfl

/-- Polynomial quotient identity `(x y + γ) * hyperbolicQuotientPoly γ k = 1 - (-γ⁻¹ x y)^k` for
`γ ≠ 0`. -/
theorem mul_hyperbolicQuotientPoly {K : Type*} [Field K] {γ : K} (hγ : γ ≠ 0) (k : ℕ) :
    (X 0 * X 1 + C γ) * hyperbolicQuotientPoly γ k =
      1 - (C (-γ⁻¹) * X 0 * X 1) ^ k := by
  induction k with
  | zero => simp [hyperbolicQuotientPoly_def]
  | succ k ih =>
    rw [hyperbolicQuotientPoly_def, Finset.sum_range_succ, mul_add, mul_add,
      ← hyperbolicQuotientPoly_def, ih, pow_succ]
    have hγ_inv : (C γ : MvPolynomial (Fin 2) K) * C γ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hγ, map_one]
    have hγ_neg : (C γ⁻¹ : MvPolynomial (Fin 2) K) + C (-γ⁻¹) = 0 := by
      rw [← map_add, add_neg_cancel, map_zero]
    linear_combination
      (C (-γ⁻¹) * X 0 * X 1) ^ k * hγ_inv +
        (C (-γ⁻¹) * X 0 * X 1) ^ k * (X 0 * X 1) * hγ_neg

private lemma det_hyperbolicCoreMatrix_aux {K : Type*} [Field K] {γ : K} (hγ : γ ≠ 0)
    (k : ℕ) :
    (Matrix.of
      ![![X 0 * X 1 + C γ, (X 0 : MvPolynomial (Fin 2) K) ^ k],
        ![-(C (-γ⁻¹) * X 1) ^ k, hyperbolicQuotientPoly γ k]]).det = 1 := by
  rw [Matrix.det_fin_two_of, mul_hyperbolicQuotientPoly hγ k]
  have hpow :
      (X 0 : MvPolynomial (Fin 2) K) ^ k * (C (-γ⁻¹) * X 1) ^ k =
        (C (-γ⁻¹) * X 0 * X 1) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  linear_combination hpow

/-- The canonical hyperbolic core matrix
`[[x y + γ, x^k], [-(-γ⁻¹ y)^k, (1 - (-γ⁻¹ x y)^k) / (γ + x y)]] ∈ SL(2, K[x, y])` for `γ ≠ 0`. -/
noncomputable def hyperbolicCoreMatrix {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) (k : ℕ) :
    SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K) :=
  ⟨Matrix.of
    ![![X 0 * X 1 + C γ, X 0 ^ k],
      ![-(C (-γ⁻¹) * X 1) ^ k, hyperbolicQuotientPoly γ k]],
    det_hyperbolicCoreMatrix_aux hγ k⟩

/-- Definitional matrix unfolding of `hyperbolicCoreMatrix`. -/
theorem hyperbolicCoreMatrix_def {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) (k : ℕ) :
    (hyperbolicCoreMatrix γ hγ k : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) =
      Matrix.of
        ![![X 0 * X 1 + C γ, X 0 ^ k],
          ![-(C (-γ⁻¹) * X 1) ^ k, hyperbolicQuotientPoly γ k]] := by rfl

@[simp, grind =]
theorem hyperbolicCoreMatrix_apply_zero_zero {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0)
    (k : ℕ) :
    (hyperbolicCoreMatrix γ hγ k : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0 =
      X 0 * X 1 + C γ := by rfl

@[simp, grind =]
theorem hyperbolicCoreMatrix_apply_zero_one {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0)
    (k : ℕ) :
    (hyperbolicCoreMatrix γ hγ k : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 1 =
      X 0 ^ k := by rfl

@[simp, grind =]
theorem hyperbolicCoreMatrix_apply_one_zero {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0)
    (k : ℕ) :
    (hyperbolicCoreMatrix γ hγ k : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 0 =
      -(C (-γ⁻¹) * X 1) ^ k := by rfl

@[simp, grind =]
theorem hyperbolicCoreMatrix_apply_one_one {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0)
    (k : ℕ) :
    (hyperbolicCoreMatrix γ hγ k : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 1 =
      hyperbolicQuotientPoly γ k := by rfl

private lemma isUnit_det_hyperbolicSwapAut {K : Type*} [Field K] {γ : K} (hγ : γ ≠ 0) :
    IsUnit ((0 : K) * 0 - -γ⁻¹ * -γ) := by
  have h : (0 : K) * 0 - -γ⁻¹ * -γ = -1 := by
    rw [zero_mul, neg_mul_neg, inv_mul_cancel₀ hγ, zero_sub]
  rw [h]
  exact isUnit_one.neg

/-- The bivariate affine `K`-algebra automorphism `x ↦ -γ⁻¹ y, y ↦ -γ x` fixing `x y + γ` and
exchanging `x` with `-γ⁻¹ y`. -/
noncomputable def hyperbolicSwapAut {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  bivariateAffineAut 0 (-γ⁻¹) 0 (-γ) 0 0 (isUnit_det_hyperbolicSwapAut hγ)

/-- Action of `hyperbolicSwapAut` as `aeval` on `![C (-γ⁻¹) * X 1, C (-γ) * X 0]`. -/
theorem hyperbolicSwapAut_def {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0)
    (p : MvPolynomial (Fin 2) K) :
    hyperbolicSwapAut γ hγ p =
      aeval ![C (-γ⁻¹) * X 1, C (-γ) * X 0] p := by
  change bivariateAffineAut 0 (-γ⁻¹) 0 (-γ) 0 0 (isUnit_det_hyperbolicSwapAut hγ) p = _
  rw [bivariateAffineAut_def]
  congr 2
  funext j
  fin_cases j <;> simp

@[simp, grind =]
theorem hyperbolicSwapAut_X_zero {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) :
    hyperbolicSwapAut γ hγ (X 0) = C (-γ⁻¹) * X 1 := by
  simp [hyperbolicSwapAut_def]

@[simp, grind =]
theorem hyperbolicSwapAut_X_one {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) :
    hyperbolicSwapAut γ hγ (X 1) = C (-γ) * X 0 := by
  simp [hyperbolicSwapAut_def]

@[simp, grind =]
theorem hyperbolicSwapAut_C {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) (c : K) :
    hyperbolicSwapAut γ hγ (C c) = C c := by
  simp [hyperbolicSwapAut_def]

/-- `hyperbolicSwapAut γ hγ` is a bivariate affine automorphism. -/
theorem isBivariateAffineAut_hyperbolicSwapAut {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) :
    IsBivariateAffineAut (hyperbolicSwapAut γ hγ) :=
  isBivariateAffineAut_bivariateAffineAut ..

/-- `hyperbolicSwapAut γ hγ` fixes `x y + γ`. -/
theorem hyperbolicSwapAut_X_mul_Y_add_C {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) :
    hyperbolicSwapAut γ hγ (X 0 * X 1 + C γ) = X 0 * X 1 + C γ := by
  simp only [map_add, map_mul, hyperbolicSwapAut_X_zero, hyperbolicSwapAut_X_one,
    hyperbolicSwapAut_C]
  calc
    (C (-γ⁻¹) : MvPolynomial (Fin 2) K) * X 1 * (C (-γ) * X 0) + C γ =
        C (-γ⁻¹ * -γ) * (X 0 * X 1) + C γ := by rw [map_mul]; ring
    _ = X 0 * X 1 + C γ := by rw [neg_mul_neg, inv_mul_cancel₀ hγ, map_one, one_mul]

/-- `hyperbolicSwapAut γ hγ` maps `α (-γ⁻¹ y)^k` to `α x^k`. -/
theorem hyperbolicSwapAut_scaled_Y_pow {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0)
    (α : K) (k : ℕ) :
    hyperbolicSwapAut γ hγ (C α * (C (-γ⁻¹) * X 1) ^ k) = C α * X 0 ^ k := by
  simp only [map_mul, map_pow, hyperbolicSwapAut_C, hyperbolicSwapAut_X_one]
  have h1 : (C (-γ⁻¹) : MvPolynomial (Fin 2) K) * (C (-γ) * X 0) = X 0 := by
    rw [← mul_assoc, ← map_mul, neg_mul_neg, inv_mul_cancel₀ hγ, map_one, one_mul]
  rw [h1]

private lemma exists_sl2DiagUnit_row_zero_hyperbolicCoreMatrix
    {K : Type*} [Field K] [IsAlgClosed K]
    {γ α : K} (hγ : γ ≠ 0) (hα : α ≠ 0) (k : ℕ) :
    ∃ D ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
      ((D⁻¹ * hyperbolicCoreMatrix γ hγ k * D :
          SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
          Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 =
        ![X 0 * X 1 + C γ, C α * X 0 ^ k] := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq α⁻¹ zero_lt_two
  have hs0 : s ≠ 0 := fun h ↦ inv_ne_zero hα (by simpa [h] using hs.symm)
  let u : (MvPolynomial (Fin 2) K)ˣ := Units.map C.toMonoidHom (Units.mk0 s hs0)
  have hu_val : (u : MvPolynomial (Fin 2) K) = C s := rfl
  have hu_inv : ((u⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) = C s⁻¹ := rfl
  refine ⟨sl2DiagUnit u, sl2DiagUnit_mem_sl2ElementarySubgroup u, ?_⟩
  rw [sl2DiagUnit_inv]
  funext j
  fin_cases j
  · simp only [Fin.zero_eta, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2DiagUnit_apply_zero_zero, sl2DiagUnit_apply_zero_one, sl2DiagUnit_apply_one_zero,
      hu_val, hu_inv, hyperbolicCoreMatrix_apply_zero_zero, Matrix.cons_val_zero, zero_mul,
      mul_zero, add_zero]
    calc
      (C s⁻¹ : MvPolynomial (Fin 2) K) * (X 0 * X 1 + C γ) * C s =
          C (s⁻¹ * s) * (X 0 * X 1 + C γ) := by rw [map_mul]; ring
      _ = X 0 * X 1 + C γ := by rw [inv_mul_cancel₀ hs0, map_one, one_mul]
  · simp only [Fin.mk_one, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      sl2DiagUnit_apply_zero_zero, sl2DiagUnit_apply_zero_one, sl2DiagUnit_apply_one_one,
      hu_inv, hyperbolicCoreMatrix_apply_zero_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, zero_mul, mul_zero, add_zero, zero_add]
    have hs_inv_sq : s⁻¹ * s⁻¹ = α := by
      calc
        s⁻¹ * s⁻¹ = (s ^ 2)⁻¹ := by rw [sq, mul_inv]
        _ = (α⁻¹)⁻¹ := by rw [hs]
        _ = α := inv_inv α
    calc
      (C s⁻¹ : MvPolynomial (Fin 2) K) * X 0 ^ k * C s⁻¹ =
          C (s⁻¹ * s⁻¹) * X 0 ^ k := by rw [map_mul]; ring
      _ = C α * X 0 ^ k := by rw [hs_inv_sq]

end CoreMatrices

/-! ## Decomposition of `SL(2, K[x, y])` matrices with an entry of degree `≤ 2` -/

section MainDecomposition

private lemma isUnimodular_row_zero_sl2 {R : Type*} [CommRing R]
    (M : SpecialLinearGroup (Fin 2) R) :
    Module.IsUnimodular R ![(M : Matrix (Fin 2) (Fin 2) R) 0 0, M 0 1] := by
  refine isUnimodular_pair_iff.mpr ⟨M 1 1, -M 1 0, ?_⟩
  have hdet := M.det_coe
  rw [Matrix.det_fin_two] at hdet
  linear_combination hdet

private lemma row_zero_mul_eq_vecMul {R : Type*} [CommRing R]
    (M E : SpecialLinearGroup (Fin 2) R) :
    ((M * E : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 =
      ![(M : Matrix (Fin 2) (Fin 2) R) 0 0, M 0 1] ᵥ* (E : Matrix (Fin 2) (Fin 2) R) := by
  ext j
  simp [Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]

private lemma mem_sl2ElementarySubgroup_of_row_zero_equiv_one_zero {R : Type*} [CommRing R]
    {M : SpecialLinearGroup (Fin 2) R}
    (h : ElementaryRowEquiv R ![(M : Matrix (Fin 2) (Fin 2) R) 0 0, M 0 1] ![1, 0]) :
    M ∈ sl2ElementarySubgroup R := by
  obtain ⟨E, hE, hEv⟩ := elementaryRowEquiv_fin_two_iff_exists_sl2.mp h
  rw [← row_zero_mul_eq_vecMul] at hEv
  have hME : M * E ∈ sl2ElementarySubgroup R :=
    mem_sl2ElementarySubgroup_of_row_zero_eq_one_zero hEv
  have hEq : M = M * E * E⁻¹ := by simp
  rw [hEq]
  exact mul_mem hME (inv_mem hE)

private lemma exists_sl2Elementary_mul_of_row_zero_equiv {R : Type*} [CommRing R]
    {M C : SpecialLinearGroup (Fin 2) R}
    (h : ElementaryRowEquiv R
      ![(M : Matrix (Fin 2) (Fin 2) R) 0 0, M 0 1]
      ![(C : Matrix (Fin 2) (Fin 2) R) 0 0, C 0 1]) :
    ∃ L ∈ sl2ElementarySubgroup R, ∃ R' ∈ sl2ElementarySubgroup R, M = L * C * R' := by
  obtain ⟨E, hE, hEv⟩ := elementaryRowEquiv_fin_two_iff_exists_sl2.mp h
  have hC0 : ![(C : Matrix (Fin 2) (Fin 2) R) 0 0, C 0 1] = C 0 := by
    ext j; fin_cases j <;> rfl
  rw [← row_zero_mul_eq_vecMul, hC0] at hEv
  obtain ⟨b, hb⟩ := exists_eq_transvection_mul_of_row_zero_eq hEv
  refine ⟨transvection (one_ne_zero : (1 : Fin 2) ≠ 0) b,
    transvection_mem_sl2ElementarySubgroup _ b, E⁻¹, inv_mem hE, ?_⟩
  calc
    M = M * E * E⁻¹ := by simp
    _ = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) b * C * E⁻¹ := by rw [hb]

private lemma elementaryRowEquiv_map_pair {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {u₀ u₁ v₀ v₁ : R}
    (h : ElementaryRowEquiv R ![u₀, u₁] ![v₀, v₁]) :
    ElementaryRowEquiv S ![f u₀, f u₁] ![f v₀, f v₁] := by
  obtain ⟨E, hE, hEv⟩ := elementaryRowEquiv_fin_two_iff_exists_sl2.mp h
  refine elementaryRowEquiv_fin_two_iff_exists_sl2.mpr
    ⟨SpecialLinearGroup.map f E, mem_sl2ElementarySubgroup_map f hE, ?_⟩
  ext j
  have hj := congrArg f (congrFun hEv j)
  fin_cases j <;>
    simpa [vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul] using hj

private lemma exists_weyl_mul_totalDegree_zero_zero_le_two {K : Type*} [CommRing K]
    (A : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K))
    (hdeg : ∃ i j : Fin 2,
      ((A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) i j).totalDegree ≤ 2) :
    ∃ W₁ ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
      ∃ W₂ ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
        (∀ f : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K,
          SpecialLinearGroup.map f W₁ = W₁ ∧ SpecialLinearGroup.map f W₂ = W₂) ∧
          (((W₁ * A * W₂ : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
            Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0).totalDegree ≤ 2 := by
  obtain ⟨i, j, hij⟩ := hdeg
  fin_cases i <;> fin_cases j
  · refine ⟨1, one_mem _, 1, one_mem _, fun _ ↦ ⟨map_one _, map_one _⟩, ?_⟩
    simpa using hij
  · refine ⟨1, one_mem _, sl2Weyl _, sl2Weyl_mem_sl2ElementarySubgroup,
      fun f ↦ ⟨map_one _, map_sl2Weyl f⟩, ?_⟩
    have h00 :
        (((1 * A * sl2Weyl (MvPolynomial (Fin 2) K) :
            SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
            Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0) =
          -(A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rwa [h00, totalDegree_neg]
  · refine ⟨sl2Weyl _, sl2Weyl_mem_sl2ElementarySubgroup, 1, one_mem _,
      fun f ↦ ⟨map_sl2Weyl f, map_one _⟩, ?_⟩
    have h00 :
        (((sl2Weyl (MvPolynomial (Fin 2) K) * A * 1 :
            SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
            Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0) =
          (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rwa [h00]
  · refine ⟨sl2Weyl _, sl2Weyl_mem_sl2ElementarySubgroup,
      sl2Weyl _, sl2Weyl_mem_sl2ElementarySubgroup,
      fun f ↦ ⟨map_sl2Weyl f, map_sl2Weyl f⟩, ?_⟩
    have h00 :
        (((sl2Weyl (MvPolynomial (Fin 2) K) * A * sl2Weyl (MvPolynomial (Fin 2) K) :
            SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
            Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0) =
          -(A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rwa [h00, totalDegree_neg]

private lemma exists_hyperbolic_sl2_factorization
    {K : Type*} [Field K] [IsAlgClosed K]
    {M : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)}
    {γ α : K} {k : ℕ} (hγ : γ ≠ 0) (hα : α ≠ 0)
    (hrow : ElementaryRowEquiv (MvPolynomial (Fin 2) K)
      ![(M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0, M 0 1]
      ![X 0 * X 1 + C γ, C α * X 0 ^ k]) :
    ∃ L ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
      ∃ R ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
        M = L * hyperbolicCoreMatrix γ hγ k * R := by
  obtain ⟨D, hD, hDrow⟩ := exists_sl2DiagUnit_row_zero_hyperbolicCoreMatrix hγ hα k
  set C' := D⁻¹ * hyperbolicCoreMatrix γ hγ k * D
  have hC'00 : (C' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0 = X 0 * X 1 + C γ :=
    congrFun hDrow 0
  have hC'01 : (C' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 1 = C α * X 0 ^ k :=
    congrFun hDrow 1
  rw [← hC'00, ← hC'01] at hrow
  obtain ⟨L₀, hL₀, R₀, hR₀, hMC'⟩ := exists_sl2Elementary_mul_of_row_zero_equiv hrow
  refine ⟨L₀ * D⁻¹, mul_mem hL₀ (inv_mem hD), D * R₀, mul_mem hD hR₀, ?_⟩
  rw [hMC']
  simp only [C', mul_assoc]

/-- Over an algebraically closed field `K` of characteristic zero, for every matrix
`A ∈ SL(2, K[x, y])` having at least one entry of total degree `≤ 2`, there exists a bivariate
affine `K`-algebra automorphism `θ` of `K[x, y]` such that `A^θ` either lies in
`sl2ElementarySubgroup (K[x, y])` or factors as `L * C * R` with
`L, R ∈ sl2ElementarySubgroup (K[x, y])` and `C` equal to `parabolicCoreMatrix δ hδ ψ`
(`δ ≠ 0`, `1 ≤ ψ.natDegree`) or `hyperbolicCoreMatrix γ hγ k` (`γ ≠ 0`, `2 ≤ k`). -/
theorem exists_aut_sl2_decomposition_of_totalDegree_le_two
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (A : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K))
    (hdeg : ∃ i j : Fin 2,
      ((A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) i j).totalDegree ≤ 2) :
    ∃ θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      IsBivariateAffineAut θ ∧
        (SpecialLinearGroup.map (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A ∈
            sl2ElementarySubgroup (MvPolynomial (Fin 2) K) ∨
          ∃ L ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
            ∃ R ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
              (∃ (δ : K) (hδ : δ ≠ 0) (ψ : Polynomial K),
                1 ≤ ψ.natDegree ∧
                  SpecialLinearGroup.map
                    (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A =
                    L * parabolicCoreMatrix δ hδ ψ * R) ∨
              ∃ (γ : K) (hγ : γ ≠ 0) (k : ℕ),
                2 ≤ k ∧
                  SpecialLinearGroup.map
                    (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A =
                    L * hyperbolicCoreMatrix γ hγ k * R) := by
  obtain ⟨W₁, hW₁, W₂, hW₂, hWmap, hdeg₁⟩ :=
    exists_weyl_mul_totalDegree_zero_zero_le_two A hdeg
  set A₁ := W₁ * A * W₂
  have hconj :
      ∀ θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
        SpecialLinearGroup.map (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A =
          W₁⁻¹ *
            SpecialLinearGroup.map (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A₁ *
            W₂⁻¹ := fun θ ↦ by
    obtain ⟨h₁, h₂⟩ := hWmap (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K)
    simp [A₁, map_mul, h₁, h₂, mul_assoc]
  by_cases hle1 :
      (((A₁ : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
        Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0).totalDegree ≤ 1
  · refine ⟨AlgEquiv.refl, IsBivariateAffineAut.refl, Or.inl ?_⟩
    have hrow :=
      elementaryRowEquiv_one_zero_of_totalDegree_le_one (isUnimodular_row_zero_sl2 A₁) hle1
    have hA₁ := mem_sl2ElementarySubgroup_of_row_zero_equiv_one_zero hrow
    rw [hconj AlgEquiv.refl]
    have hid_map :
        SpecialLinearGroup.map
            ((AlgEquiv.refl : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
              MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A₁ = A₁ := by
      ext i j; simp
    rw [hid_map]
    exact mul_mem (mul_mem (inv_mem hW₁) hA₁) (inv_mem hW₂)
  · have heq2 :
        (((A₁ : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
          Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0).totalDegree = 2 := by
      omega
    obtain ⟨θ₀, hθ₀, hnorm⟩ := exists_bivariateAffineAut_quadratic_normal_form heq2
    set M := SpecialLinearGroup.map (θ₀ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A₁
    have hM00 :
        (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0 =
          θ₀ ((A₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0) := by simp [M]
    have huniM :
        Module.IsUnimodular (MvPolynomial (Fin 2) K)
          ![(M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0, M 0 1] :=
      isUnimodular_row_zero_sl2 M
    rcases hnorm with ⟨γ, hγ_eq⟩ | hpar_eq | ⟨γ, hhyp_eq⟩
    · rw [← hM00] at hγ_eq
      rw [hγ_eq] at huniM
      rcases elementaryRowEquiv_X_sq_add_C huniM with h0 | ⟨δ, ψ, rfl, hδ, hψdeg, hrow⟩
      · rw [← hγ_eq] at h0
        refine ⟨θ₀, hθ₀, Or.inl ?_⟩
        rw [hconj θ₀]
        exact mul_mem (mul_mem (inv_mem hW₁)
          (mem_sl2ElementarySubgroup_of_row_zero_equiv_one_zero h0)) (inv_mem hW₂)
      · simp only [map_zero, add_zero] at hγ_eq hrow
        have hrowM :
            ElementaryRowEquiv (MvPolynomial (Fin 2) K)
              ![(M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0, M 0 1]
              ![(parabolicCoreMatrix δ hδ ψ :
                  Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0,
                (parabolicCoreMatrix δ hδ ψ :
                  Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 1] := by
          simpa [hγ_eq] using hrow
        obtain ⟨L₀, hL₀, R₀, hR₀, hMfac⟩ := exists_sl2Elementary_mul_of_row_zero_equiv hrowM
        refine ⟨θ₀, hθ₀, Or.inr ⟨W₁⁻¹ * L₀, mul_mem (inv_mem hW₁) hL₀,
          R₀ * W₂⁻¹, mul_mem hR₀ (inv_mem hW₂), Or.inl ⟨δ, hδ, ψ, hψdeg, ?_⟩⟩⟩
        rw [hconj θ₀]
        change W₁⁻¹ * M * W₂⁻¹ = _
        rw [hMfac]
        simp only [mul_assoc]
    · rw [← hM00] at hpar_eq
      rw [hpar_eq] at huniM
      have h0 := elementaryRowEquiv_X_sq_add_Y huniM
      rw [← hpar_eq] at h0
      refine ⟨θ₀, hθ₀, Or.inl ?_⟩
      rw [hconj θ₀]
      exact mul_mem (mul_mem (inv_mem hW₁)
        (mem_sl2ElementarySubgroup_of_row_zero_equiv_one_zero h0)) (inv_mem hW₂)
    · rw [← hM00] at hhyp_eq
      rw [hhyp_eq] at huniM
      rcases elementaryRowEquiv_X_mul_Y_add_C huniM with h0 |
          ⟨α, k, hγ, hα, hk, hrow⟩ | ⟨α, k, hγ, hα, hk, hrow⟩
      · rw [← hhyp_eq] at h0
        refine ⟨θ₀, hθ₀, Or.inl ?_⟩
        rw [hconj θ₀]
        exact mul_mem (mul_mem (inv_mem hW₁)
          (mem_sl2ElementarySubgroup_of_row_zero_equiv_one_zero h0)) (inv_mem hW₂)
      · have hrowM :
            ElementaryRowEquiv (MvPolynomial (Fin 2) K)
              ![(M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0, M 0 1]
              ![X 0 * X 1 + C γ, C α * X 0 ^ k] := by
          rwa [hhyp_eq]
        obtain ⟨L₀, hL₀, R₀, hR₀, hMfac⟩ := exists_hyperbolic_sl2_factorization hγ hα hrowM
        refine ⟨θ₀, hθ₀, Or.inr ⟨W₁⁻¹ * L₀, mul_mem (inv_mem hW₁) hL₀,
          R₀ * W₂⁻¹, mul_mem hR₀ (inv_mem hW₂), Or.inr ⟨γ, hγ, k, hk, ?_⟩⟩⟩
        rw [hconj θ₀]
        change W₁⁻¹ * M * W₂⁻¹ = _
        rw [hMfac]
        simp only [mul_assoc]
      · let σ := hyperbolicSwapAut γ hγ
        let θ := θ₀.trans σ
        have hθ : IsBivariateAffineAut θ :=
          hθ₀.trans (isBivariateAffineAut_hyperbolicSwapAut γ hγ)
        set M' := SpecialLinearGroup.map (σ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) M
        have hmap_θ :
            SpecialLinearGroup.map (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A₁ =
              M' := by
          ext i j; simp [θ, M', M]
        have hrow' :=
          elementaryRowEquiv_map_pair (σ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) hrow
        have hσ00 :
            ((σ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) (X 0 * X 1 + C γ)) =
              X 0 * X 1 + C γ :=
          hyperbolicSwapAut_X_mul_Y_add_C γ hγ
        have hσ01 :
            ((σ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K)
                (C α * (C (-γ⁻¹) * X 1) ^ k)) =
              C α * X 0 ^ k :=
          hyperbolicSwapAut_scaled_Y_pow γ hγ α k
        have hM'00 :
            (M' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0 = X 0 * X 1 + C γ := by
          simpa [M', hhyp_eq] using hσ00
        have hM'01 :
            (M' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 1 =
              (σ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) (M 0 1) := by
          simp [M']
        rw [hσ00, hσ01, ← hM'01] at hrow'
        have hrowM' :
            ElementaryRowEquiv (MvPolynomial (Fin 2) K)
              ![(M' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0, M' 0 1]
              ![X 0 * X 1 + C γ, C α * X 0 ^ k] := by
          rwa [hM'00]
        obtain ⟨L₀, hL₀, R₀, hR₀, hM'fac⟩ := exists_hyperbolic_sl2_factorization hγ hα hrowM'
        refine ⟨θ, hθ, Or.inr ⟨W₁⁻¹ * L₀, mul_mem (inv_mem hW₁) hL₀,
          R₀ * W₂⁻¹, mul_mem hR₀ (inv_mem hW₂), Or.inr ⟨γ, hγ, k, hk, ?_⟩⟩⟩
        rw [hconj θ, hmap_θ, hM'fac]
        simp only [mul_assoc]

/-- Exact degree-`2` specialization of `exists_aut_sl2_decomposition_of_totalDegree_le_two`. -/
theorem exists_aut_sl2_decomposition_of_totalDegree_eq_two
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (A : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K))
    (hdeg : ∃ i j : Fin 2,
      ((A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) i j).totalDegree = 2) :
    ∃ θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      IsBivariateAffineAut θ ∧
        (SpecialLinearGroup.map (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A ∈
            sl2ElementarySubgroup (MvPolynomial (Fin 2) K) ∨
          ∃ L ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
            ∃ R ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
              (∃ (δ : K) (hδ : δ ≠ 0) (ψ : Polynomial K),
                1 ≤ ψ.natDegree ∧
                  SpecialLinearGroup.map
                    (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A =
                    L * parabolicCoreMatrix δ hδ ψ * R) ∨
              ∃ (γ : K) (hγ : γ ≠ 0) (k : ℕ),
                2 ≤ k ∧
                  SpecialLinearGroup.map
                    (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A =
                    L * hyperbolicCoreMatrix γ hγ k * R) := by
  obtain ⟨i, j, hij⟩ := hdeg
  exact exists_aut_sl2_decomposition_of_totalDegree_le_two A ⟨i, j, hij.le⟩

/-- Explicit nonempty elementary-matrix list formulation of
`exists_aut_sl2_decomposition_of_totalDegree_le_two`. -/
theorem exists_aut_list_sl2_decomposition_of_totalDegree_le_two
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (A : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K))
    (hdeg : ∃ i j : Fin 2,
      ((A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) i j).totalDegree ≤ 2) :
    ∃ θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      IsBivariateAffineAut θ ∧
        ((∃ Bs : List (SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)),
            Bs ≠ [] ∧ (∀ B ∈ Bs, IsSl2Elementary B) ∧
              SpecialLinearGroup.map
                (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A = Bs.prod) ∨
          ∃ Bs₁ Bs₂ : List (SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)),
            Bs₁ ≠ [] ∧ Bs₂ ≠ [] ∧
              (∀ B ∈ Bs₁, IsSl2Elementary B) ∧ (∀ B ∈ Bs₂, IsSl2Elementary B) ∧
              ((∃ (δ : K) (hδ : δ ≠ 0) (ψ : Polynomial K),
                  1 ≤ ψ.natDegree ∧
                    SpecialLinearGroup.map
                      (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A =
                      Bs₁.prod * parabolicCoreMatrix δ hδ ψ * Bs₂.prod) ∨
                ∃ (γ : K) (hγ : γ ≠ 0) (k : ℕ),
                  2 ≤ k ∧
                    SpecialLinearGroup.map
                      (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A =
                      Bs₁.prod * hyperbolicCoreMatrix γ hγ k * Bs₂.prod)) := by
  obtain ⟨θ, hθ, hmem | ⟨L, hL, R, hR, hcore⟩⟩ :=
    exists_aut_sl2_decomposition_of_totalDegree_le_two A hdeg
  · exact ⟨θ, hθ, Or.inl (mem_sl2ElementarySubgroup_iff_exists_list.mp hmem)⟩
  · obtain ⟨Bs₁, hne₁, hBs₁, rfl⟩ := mem_sl2ElementarySubgroup_iff_exists_list.mp hL
    obtain ⟨Bs₂, hne₂, hBs₂, rfl⟩ := mem_sl2ElementarySubgroup_iff_exists_list.mp hR
    exact ⟨θ, hθ, Or.inr ⟨Bs₁, Bs₂, hne₁, hne₂, hBs₁, hBs₂, hcore⟩⟩

/-- Explicit nonempty elementary-matrix list formulation of
`exists_aut_sl2_decomposition_of_totalDegree_eq_two`. -/
theorem exists_aut_list_sl2_decomposition_of_totalDegree_eq_two
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (A : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K))
    (hdeg : ∃ i j : Fin 2,
      ((A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) i j).totalDegree = 2) :
    ∃ θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      IsBivariateAffineAut θ ∧
        ((∃ Bs : List (SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)),
            Bs ≠ [] ∧ (∀ B ∈ Bs, IsSl2Elementary B) ∧
              SpecialLinearGroup.map
                (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A = Bs.prod) ∨
          ∃ Bs₁ Bs₂ : List (SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)),
            Bs₁ ≠ [] ∧ Bs₂ ≠ [] ∧
              (∀ B ∈ Bs₁, IsSl2Elementary B) ∧ (∀ B ∈ Bs₂, IsSl2Elementary B) ∧
              ((∃ (δ : K) (hδ : δ ≠ 0) (ψ : Polynomial K),
                  1 ≤ ψ.natDegree ∧
                    SpecialLinearGroup.map
                      (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A =
                      Bs₁.prod * parabolicCoreMatrix δ hδ ψ * Bs₂.prod) ∨
                ∃ (γ : K) (hγ : γ ≠ 0) (k : ℕ),
                  2 ≤ k ∧
                    SpecialLinearGroup.map
                      (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) A =
                      Bs₁.prod * hyperbolicCoreMatrix γ hγ k * Bs₂.prod)) := by
  obtain ⟨i, j, hij⟩ := hdeg
  exact exists_aut_list_sl2_decomposition_of_totalDegree_le_two A ⟨i, j, hij.le⟩

/-- Non-vacuity check: both Cohn's parabolic core matrix `[[x^2, x y - 1], [x y + 1, y^2]]` and
the canonical hyperbolic core matrix `[[x y + 1, x^2], [-y^2, 1 - x y]]` have top-left entry of
exact total degree `2`. -/
theorem main_decomposition_core_witness {K : Type*} [Field K] :
    (((parabolicCoreMatrix (-1 : K) (neg_ne_zero.mpr one_ne_zero) Polynomial.X :
        SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
        Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0).totalDegree = 2 ∧
      (((hyperbolicCoreMatrix (1 : K) one_ne_zero 2 :
          SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
          Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) 0 0).totalDegree = 2 := by
  refine ⟨by simp [totalDegree_X_pow], ?_⟩
  rw [hyperbolicCoreMatrix_apply_zero_zero]
  have hxy : ((X 0 : MvPolynomial (Fin 2) K) * X 1).totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 1), totalDegree_X, totalDegree_X]
  have hle : ((X 0 : MvPolynomial (Fin 2) K) * X 1 + C 1).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le hxy.le (by simp))
  have hge : 2 ≤ ((X 0 : MvPolynomial (Fin 2) K) * X 1 + C 1).totalDegree := by
    have hne :
        ((X 0 : MvPolynomial (Fin 2) K) * X 1 + C 1).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
        ite_eq_right_iff.mpr fun h ↦ by
          have h0 := Finsupp.ext_iff.mp h.symm 0
          simp at h0]
      have hmon :
          ((X 0 : MvPolynomial (Fin 2) K) * X 1) =
            monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        simp [monomial_eq,
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      rw [hmon, coeff_monomial]
      simp
    have hdeg := le_totalDegree (mem_support_iff.mpr hne)
    have hsum :
        ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum fun _ e ↦ e) = 2 := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      simp
    rwa [hsum] at hdeg
  omega

/-- Joint non-vacuity on `AlgebraicClosure ℚ`: P. M. Cohn's matrix over `AlgebraicClosure ℚ`
satisfies all hypotheses of `exists_aut_sl2_decomposition_of_totalDegree_eq_two` and, because no
automorphism image of `cohnMatrix` lies in `sl2ElementarySubgroup`, genuinely inhabits the
non-elementary `L * C * R` branch. -/
theorem cohnMatrix_algebraicClosure_rat_decomposition_witness :
    let K := AlgebraicClosure ℚ
    (∃ i j : Fin 2,
      ((cohnMatrix K : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) i j).totalDegree = 2) ∧
    (∀ θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      SpecialLinearGroup.map (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K)
        (cohnMatrix K) ∉ sl2ElementarySubgroup (MvPolynomial (Fin 2) K)) ∧
    ∃ θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      IsBivariateAffineAut θ ∧
        ∃ L ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
          ∃ R ∈ sl2ElementarySubgroup (MvPolynomial (Fin 2) K),
            (∃ (δ : K) (hδ : δ ≠ 0) (ψ : Polynomial K),
              1 ≤ ψ.natDegree ∧
                SpecialLinearGroup.map
                  (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) (cohnMatrix K) =
                  L * parabolicCoreMatrix δ hδ ψ * R) ∨
            ∃ (γ : K) (hγ : γ ≠ 0) (k : ℕ),
              2 ≤ k ∧
                SpecialLinearGroup.map
                  (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) (cohnMatrix K) =
                  L * hyperbolicCoreMatrix γ hγ k * R := by
  intro K
  have hdeg : ∃ i j : Fin 2,
      ((cohnMatrix K : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) i j).totalDegree = 2 :=
    ⟨0, 0, by simp⟩
  have hnot_elem : ∀ θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      SpecialLinearGroup.map (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K)
        (cohnMatrix K) ∉ sl2ElementarySubgroup (MvPolynomial (Fin 2) K) := by
    intro θ hmem
    have hback := mem_sl2ElementarySubgroup_map
      (θ.symm : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K) hmem
    have hid :
        SpecialLinearGroup.map (θ.symm : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K)
          (SpecialLinearGroup.map (θ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K)
            (cohnMatrix K)) = cohnMatrix K := by
      ext i j; simp
    rw [hid] at hback
    exact cohnMatrix_notMem_sl2ElementarySubgroup K hback
  obtain ⟨θ, hθ, hmem | hcore⟩ :=
    exists_aut_sl2_decomposition_of_totalDegree_eq_two (cohnMatrix K) hdeg
  · exact absurd hmem (hnot_elem θ)
  · exact ⟨hdeg, hnot_elem, θ, hθ, hcore⟩

end MainDecomposition

end Papers.arxiv_2412_03688
