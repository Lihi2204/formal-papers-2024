module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jinwoo Choi and Dohyeong Kim, "On a weak form of Ennola's conjecture about certain cubic number
fields", arXiv:2410.21158 (published in Research in Number Theory, 2025, DOI:
10.1007/s40993-025-00627-9), https://arxiv.org/abs/2410.21158. Original paper copyright (c)
2024-2025 Jinwoo Choi and Dohyeong Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_21158.NewtonPolynomials
public import Papers.arxiv_2410_21158.PowerAsymptotics

/-!
# Proposition 1 and the General Laurent Non-Power Criterion (`arXiv:2410.21158`, Section 2)

This module formalizes in Lean with standard Lean axioms the Laurent polynomials `E_{a,b}(T)` and
`R_{a,b,m}(T)`, weighted-degree bounds for the Louboutin polynomials `P_d(X, Y)` and the Table 1
polynomials `F_{a,b}(X, Y)`, the general Laurent-degree non-power criterion, and Proposition 1
(Proposition 19 of Louboutin) of Jinwoo Choi and Dohyeong Kim, *On a weak form of Ennola's
conjecture about certain cubic number fields* (`arXiv:2410.21158`, *Research in Number Theory*,
2025, DOI `10.1007/s40993-025-00627-9`).

## Main declarations

* **Subleading Laurent polynomials and real evaluation**:
  `Ennola.laurentE`, `Ennola.laurentE_def`, `Ennola.laurentRm`, `Ennola.laurentRm_def`,
  `Ennola.laurentRm_eq_add_laurentE`, `Ennola.laurentR_neg_eq`, `Ennola.laurentE_neg_eq`,
  `Ennola.laurentRm_neg_eq`, `Ennola.eval₂_laurentRm_eq_approxRmReal`.
* **Weighted-degree bounds and Table 1 / Table 2 data**:
  `Ennola.louboutinPoly_weightedDeg`, `Ennola.bind₁_swap_weightedDeg`,
  `Ennola.bind₁_neg_weightedDeg`, `Ennola.bind₁_neg_swap_weightedDeg`,
  `Ennola.tableOneF`, `Ennola.tableOneF_def`, `Ennola.tableOneF_case1`, `Ennola.tableOneF_case2`,
  `Ennola.tableOneF_case3`, `Ennola.aeval_tableOneF_case1`, `Ennola.aeval_tableOneF_case2`,
  `Ennola.aeval_tableOneF_case3`, `Ennola.tableTwoM`, `Ennola.tableTwoM_def`,
  `Ennola.tableOneF_weightedDeg`.
* **General Laurent non-power criterion and Proposition 1**:
  `Ennola.isUnit_ringOfIntegers_of_pow_eq_unit`,
  `Ennola.not_isPow_unit_of_laurentDeg_weightedDeg`,
  `Ennola.not_isPow_of_laurentDeg_weightedDeg`, `Ennola.prop1`.

## Source correspondence

* `ennola_conjecture.tex`, `\section{Louboutin's conjectures}`:
  * Proposition 1 (`\label{prop1}`, lines 132--138; citing Proposition 19 of `\cite{Lou21}`):
    `Ennola.laurentE`, `Ennola.laurentRm`, `Ennola.not_isPow_of_laurentDeg_weightedDeg`,
    `Ennola.not_isPow_unit_of_laurentDeg_weightedDeg`, `Ennola.prop1`.
  * Table 1 (`\label{table:1}`, lines 142--157): `Ennola.tableOneF`, `Ennola.tableOneF_case1`,
    `Ennola.tableOneF_case2`, `Ennola.tableOneF_case3`, `Ennola.aeval_tableOneF_case1`,
    `Ennola.aeval_tableOneF_case2`, `Ennola.aeval_tableOneF_case3`.
  * Table 2 (`\label{table:2}`, lines 167--179): `Ennola.tableTwoM`,
    `Ennola.tableOneF_weightedDeg`.

## Formalization Notes

None. (Uses the repaired leading Laurent polynomial `Ennola.laurentR` from
`Papers.arxiv_2410_21158.NewtonPolynomials`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2410_21158

open MvPolynomial
open scoped LaurentPolynomial NumberField

namespace Ennola

/-! ### 1. Laurent Polynomials `laurentE` and `laurentRm` -/

section LaurentRm

private lemma neg_one_zpow_neg {R : Type*} [DivisionRing R] (k : ℤ) :
    (-1 : R) ^ (-k) = (-1 : R) ^ k := by
  rw [zpow_neg]
  rcases Int.even_or_odd k with he | ho
  · rw [he.neg_one_zpow, inv_one]
  · rw [ho.neg_one_zpow, inv_neg, inv_one]

/-- The subleading Laurent polynomial
`E_{a,b}(T) = (b - a) T^{-a} + (-1)^{a+b}(a - 2b) T^{-b} + b T^{a+b} ∈ ℚ[T;T⁻¹]`. -/
def laurentE (a b : ℤ) : ℚ[T;T⁻¹] :=
  LaurentPolynomial.C (b - a : ℚ) * LaurentPolynomial.T (-a) +
    LaurentPolynomial.C ((-1 : ℚ) ^ (a + b) * (a - 2 * b : ℚ)) * LaurentPolynomial.T (-b) +
    LaurentPolynomial.C (b : ℚ) * LaurentPolynomial.T (a + b)

/-- Unfolding formula for `Ennola.laurentE`. -/
theorem laurentE_def (a b : ℤ) :
    laurentE a b =
      LaurentPolynomial.C (b - a : ℚ) * LaurentPolynomial.T (-a) +
        LaurentPolynomial.C ((-1 : ℚ) ^ (a + b) * (a - 2 * b : ℚ)) * LaurentPolynomial.T (-b) +
        LaurentPolynomial.C (b : ℚ) * LaurentPolynomial.T (a + b) := by
  rw [laurentE]

/-- The two-term Laurent polynomial approximation
`R_{a,b,m}(T) = R_{a,b}(T) + (b - a)/m * T^{-a-m} + (-1)^{a+b}(a - 2b)/m * T^{-b-m} +`
`b/m * T^{a+b-m} ∈ ℚ[T;T⁻¹]`. -/
def laurentRm (a b m : ℤ) : ℚ[T;T⁻¹] :=
  laurentR a b +
    LaurentPolynomial.C ((b - a : ℚ) / m) * LaurentPolynomial.T (-a - m) +
    LaurentPolynomial.C ((-1 : ℚ) ^ (a + b) * (a - 2 * b : ℚ) / m) *
      LaurentPolynomial.T (-b - m) +
    LaurentPolynomial.C ((b : ℚ) / m) * LaurentPolynomial.T (a + b - m)

/-- Unfolding formula for `Ennola.laurentRm`. -/
theorem laurentRm_def (a b m : ℤ) :
    laurentRm a b m =
      laurentR a b +
        LaurentPolynomial.C ((b - a : ℚ) / m) * LaurentPolynomial.T (-a - m) +
        LaurentPolynomial.C ((-1 : ℚ) ^ (a + b) * (a - 2 * b : ℚ) / m) *
          LaurentPolynomial.T (-b - m) +
        LaurentPolynomial.C ((b : ℚ) / m) * LaurentPolynomial.T (a + b - m) := by
  rw [laurentRm]

/-- Factored form `R_{a,b,m}(T) = R_{a,b}(T) + m⁻¹ * T^{-m} * E_{a,b}(T)`. -/
theorem laurentRm_eq_add_laurentE (a b m : ℤ) :
    laurentRm a b m =
      laurentR a b +
        LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-m) * laurentE a b := by
  have hterm (r : ℚ) (n : ℤ) :
      LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-m) *
          (LaurentPolynomial.C r * LaurentPolynomial.T n) =
        LaurentPolynomial.C (r / m) * LaurentPolynomial.T (n - m) := by
    calc LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-m) *
          (LaurentPolynomial.C r * LaurentPolynomial.T n)
        = (LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.C r) *
            (LaurentPolynomial.T (-m) * LaurentPolynomial.T n) := by ring
      _ = LaurentPolynomial.C (r / m) * LaurentPolynomial.T (n - m) := by
          rw [← map_mul, ← LaurentPolynomial.T_add, mul_comm ((m : ℚ)⁻¹) r, ← div_eq_mul_inv,
            show -m + n = n - m by ring]
  rw [laurentRm_def, laurentE_def, mul_add, mul_add, hterm, hterm, hterm]; ring

/-- Negating both indices of `Ennola.laurentR` agrees with substituting `T ↦ T⁻¹`. -/
theorem laurentR_neg_eq (a b : ℤ) : laurentR (-a) (-b) = substInvPow 1 (laurentR a b) := by
  rw [laurentR_def, laurentR_def, map_add, map_add, map_mul, substInvPow_C, substInvPow_T,
    substInvPow_T, substInvPow_T]
  simp only [Nat.cast_one, mul_one, neg_neg, show -a + -b = -(a + b) by ring, neg_one_zpow_neg]

/-- Negating both indices of `Ennola.laurentE` negates `substInvPow 1 (laurentE a b)`. -/
theorem laurentE_neg_eq (a b : ℤ) : laurentE (-a) (-b) = -substInvPow 1 (laurentE a b) := by
  rw [laurentE_def, laurentE_def]
  simp only [map_add, map_mul, substInvPow_C, substInvPow_T, Nat.cast_one, mul_one, neg_neg,
    show -a + -b = -(a + b) by ring, neg_one_zpow_neg, Int.cast_neg]
  have h1 : ((-b : ℚ) - (-a : ℚ)) = -((b : ℚ) - a) := by ring
  have h2 : (-a : ℚ) - 2 * (-b : ℚ) = -((a : ℚ) - 2 * b) := by ring
  rw [h1, h2, map_neg, map_neg, map_neg]; ring

/-- Negating the indices `(a, b)` in `Ennola.laurentRm` inverts `T` in both `laurentR` and
`laurentE` and flips the sign of the subleading term. -/
theorem laurentRm_neg_eq (a b m : ℤ) :
    laurentRm (-a) (-b) m =
      substInvPow 1 (laurentR a b) -
        LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-m) *
          substInvPow 1 (laurentE a b) := by
  rw [laurentRm_eq_add_laurentE, laurentR_neg_eq, laurentE_neg_eq, mul_neg, sub_eq_add_neg]

/-- Evaluating `Ennola.laurentRm a b m` at a nonzero real number `T` recovers
`Ennola.approxRmReal a b m T`. -/
theorem eval₂_laurentRm_eq_approxRmReal (a b m : ℤ) {T : ℝ} (hT : T ≠ 0) :
    LaurentPolynomial.eval₂ (algebraMap ℚ ℝ) (Units.mk0 T hT) (laurentRm a b m) =
      approxRmReal a b m T := by
  have hT_pow (n : ℤ) :
      TauCeti.laurentEval (R := ℚ) (Units.mk0 T hT) (LaurentPolynomial.T n) = T ^ n := by
    rw [TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [← TauCeti.laurentEval_eq_eval₂, laurentRm_def, laurentR_def, approxRmReal_def]
  simp only [map_add, map_mul, map_div₀, map_sub, map_zpow₀, map_neg, map_one, map_ofNat,
    map_intCast, AlgHom.apply_laurentPolynomial_C, hT_pow]

end LaurentRm

/-! ### 2. Weighted-Degree Bounds and Table 1 / Table 2 Polynomials -/

section WeightedDegree

private lemma weightedDeg_C {c : ℤ} {dX dY M : ℤ} (hM : 0 ≤ M) :
    ∀ α ∈ (C c : MvPolynomial (Fin 2) ℤ).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := by
  intro α hα
  have hα0 : α = 0 := by
    by_contra hne
    rw [mem_support_iff, coeff_C, ite_eq_right (Ne.symm hne)] at hα
    exact hα rfl
  subst hα0; simpa using hM

private lemma weightedDeg_X (i : Fin 2) {dX dY M : ℤ} (hM : ![dX, dY] i ≤ M) :
    ∀ α ∈ (X i : MvPolynomial (Fin 2) ℤ).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := by
  intro α hα
  have hαeq : Finsupp.single i 1 = α := by
    by_contra hne
    rw [mem_support_iff, coeff_X, ite_eq_right hne] at hα
    exact hα rfl
  subst hαeq; fin_cases i <;> simpa using hM

private lemma weightedDeg_neg {F : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M) :
    ∀ α ∈ (-F).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := fun α hα ↦
  hF α (mem_support_iff.mpr (by simpa [mem_support_iff] using hα))

private lemma weightedDeg_C_mul {c : ℤ} {F : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M) :
    ∀ α ∈ (C c * F).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := fun α hα ↦
  hF α (mem_support_iff.mpr (right_ne_zero_of_mul (by rwa [mem_support_iff, coeff_C_mul] at hα)))

private lemma weightedDeg_add {F G : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M)
    (hG : ∀ α ∈ G.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M) :
    ∀ α ∈ (F + G).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := fun α hα ↦
  (Finset.mem_union.mp (support_add hα)).elim (hF α) (hG α)

private lemma weightedDeg_sub {F G : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M)
    (hG : ∀ α ∈ G.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M) :
    ∀ α ∈ (F - G).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := by
  rw [sub_eq_add_neg]; exact weightedDeg_add hF (weightedDeg_neg hG)

private lemma weightedDeg_sum {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) ℤ) {dX dY M : ℤ}
    (hg : ∀ i ∈ s, ∀ α ∈ (g i).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M) :
    ∀ α ∈ (∑ i ∈ s, g i).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedDeg_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma weightedDeg_mul {F G : MvPolynomial (Fin 2) ℤ} {dX dY M₁ M₂ : ℤ}
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M₁)
    (hG : ∀ α ∈ G.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M₂) :
    ∀ α ∈ (F * G).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M₁ + M₂ := by
  intro α hα
  rw [mem_support_iff, coeff_mul] at hα
  obtain ⟨⟨β, γ⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  rw [Finset.mem_antidiagonal] at hmem
  have hβ := hF β (mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have hγ := hG γ (mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← hmem]; simp only [Finsupp.add_apply, Nat.cast_add]; linarith

private lemma weightedDeg_pow {F : MvPolynomial (Fin 2) ℤ} {dX dY w : ℤ}
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ w) (n : ℕ) :
    ∀ α ∈ (F ^ n).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ (n : ℤ) * w := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : MvPolynomial (Fin 2) ℤ) = C 1 from rfl]
    exact weightedDeg_C (by simp)
  | succ n ih =>
    rw [pow_succ]
    exact fun α hα ↦ by have h := weightedDeg_mul ih hF α hα; push_cast; linarith

private lemma weightedDeg_bind₁ (v : Fin 2 → MvPolynomial (Fin 2) ℤ)
    {F : MvPolynomial (Fin 2) ℤ} {dX dY w₀ w₁ M : ℤ}
    (hv₀ : ∀ β ∈ (v 0).support, (β 0 : ℤ) * dX + (β 1 : ℤ) * dY ≤ w₀)
    (hv₁ : ∀ β ∈ (v 1).support, (β 0 : ℤ) * dX + (β 1 : ℤ) * dY ≤ w₁)
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * w₀ + (α 1 : ℤ) * w₁ ≤ M) :
    ∀ α ∈ (bind₁ v F).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := by
  rw [F.as_sum, map_sum]
  refine weightedDeg_sum F.support _ fun β hβ ↦ ?_
  have hmon : bind₁ v (monomial β (F.coeff β)) = C (F.coeff β) * (v 0 ^ β 0 * v 1 ^ β 1) := by
    rw [monomial_eq, map_mul, bind₁_C_right, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, map_mul, map_pow, map_pow, bind₁_X_right, bind₁_X_right]
  rw [hmon]
  exact fun α hα ↦ (weightedDeg_C_mul
    (weightedDeg_mul (weightedDeg_pow hv₀ (β 0)) (weightedDeg_pow hv₁ (β 1))) α hα).trans (hF β hβ)

/-- Weighted-degree upper bound for the Louboutin polynomial `Ennola.louboutinPoly d`:
whenever `0 ≤ dX`, `0 ≤ dY`, and `dX ≤ 2 * dY`, every monomial `X^i Y^j` in its support satisfies
`i * dX + j * dY ≤ d * dY`. -/
theorem louboutinPoly_weightedDeg (d : ℕ) {dX dY : ℤ} (hdX : 0 ≤ dX) (hdY : 0 ≤ dY)
    (h2 : dX ≤ 2 * dY) :
    ∀ α ∈ (louboutinPoly d).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ (d : ℤ) * dY := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      rw [louboutinPoly_zero, show (-3 : MvPolynomial (Fin 2) ℤ) = C (-3) from by simp]
      exact weightedDeg_C (by simp)
    | 1 =>
      rw [louboutinPoly_one]
      exact weightedDeg_neg (weightedDeg_X 1 (by simp))
    | 2 =>
      rw [louboutinPoly_two]
      refine weightedDeg_add
        (weightedDeg_neg (weightedDeg_pow (dX := dX) (dY := dY)
          (weightedDeg_X 1 (M := dY) (by simp)) 2)) ?_
      rw [show (2 : MvPolynomial (Fin 2) ℤ) * X 0 = C 2 * X 0 by simp]
      exact weightedDeg_C_mul (weightedDeg_X 0 (by simpa using h2))
    | n + 3 =>
      rw [louboutinPoly_add_three]
      refine weightedDeg_add (weightedDeg_sub ?_ ?_) ?_
      · exact fun α hα ↦ by
          have h := weightedDeg_mul (weightedDeg_X 1 (dX := dX) (dY := dY) (M := dY) (by simp))
            (ih (n + 2) (by omega)) α hα
          push_cast at h ⊢; linarith
      · exact fun α hα ↦ by
          have h := weightedDeg_mul
            (weightedDeg_X 0 (dX := dX) (dY := dY) (M := 2 * dY) (by simpa using h2))
            (ih (n + 1) (by omega)) α hα
          push_cast at h ⊢; linarith
      · exact fun α hα ↦ by
          have h := ih n (by omega) α hα
          have hstep : (n : ℤ) * dY + dY + dX ≤ (n : ℤ) * dY + 3 * dY := by linarith [h2]
          have hnn : (n : ℤ) * dY ≤ (n : ℤ) * dY + dY + dX := by
            exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hdY) hdX
          push_cast; linarith

/-- Weighted-degree transfer under swapping `(X, Y) ↦ (Y, X)`. -/
theorem bind₁_swap_weightedDeg {F : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (h : ∀ α ∈ F.support, (α 0 : ℤ) * dY + (α 1 : ℤ) * dX ≤ M) :
    ∀ α ∈ (bind₁ ![(X 1 : MvPolynomial (Fin 2) ℤ), X 0] F).support,
      (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M :=
  weightedDeg_bind₁ ![X 1, X 0] (dX := dX) (dY := dY)
    (weightedDeg_X 1 (dX := dX) (dY := dY) (M := dY) (by simp))
    (weightedDeg_X 0 (dX := dX) (dY := dY) (M := dX) (by simp)) h

/-- Weighted-degree preservation under sign flip `(X, Y) ↦ (-X, -Y)`. -/
theorem bind₁_neg_weightedDeg {F : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (h : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M) :
    ∀ α ∈ (bind₁ ![(-X 0 : MvPolynomial (Fin 2) ℤ), -X 1] F).support,
      (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M :=
  weightedDeg_bind₁ ![-X 0, -X 1] (dX := dX) (dY := dY)
    (weightedDeg_neg (weightedDeg_X 0 (dX := dX) (dY := dY) (M := dX) (by simp)))
    (weightedDeg_neg (weightedDeg_X 1 (dX := dX) (dY := dY) (M := dY) (by simp))) h

/-- Weighted-degree transfer under signed swap `(X, Y) ↦ (-Y, -X)`. -/
theorem bind₁_neg_swap_weightedDeg {F : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (h : ∀ α ∈ F.support, (α 0 : ℤ) * dY + (α 1 : ℤ) * dX ≤ M) :
    ∀ α ∈ (bind₁ ![(-X 1 : MvPolynomial (Fin 2) ℤ), -X 0] F).support,
      (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M :=
  weightedDeg_bind₁ ![-X 1, -X 0] (dX := dX) (dY := dY)
    (weightedDeg_neg (weightedDeg_X 1 (dX := dX) (dY := dY) (M := dY) (by simp)))
    (weightedDeg_neg (weightedDeg_X 0 (dX := dX) (dY := dY) (M := dX) (by simp))) h

/-- The Table 1 bivariate integer polynomial `F_{a,b}(X, Y)` for the three parity cases of
positive integers `(a, b)`. -/
def tableOneF (a b : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if a % 2 = 1 ∧ b % 2 = 1 then
    -bind₁ ![X 1, X 0] (louboutinPoly a) -
      bind₁ ![X 1, X 0] (louboutinPoly b) +
      louboutinPoly (a + b)
  else if a % 2 = 1 ∧ b % 2 = 0 then
    -bind₁ ![-X 1, -X 0] (louboutinPoly a) -
      bind₁ ![-X 1, -X 0] (louboutinPoly b) +
      bind₁ ![-X 0, -X 1] (louboutinPoly (a + b))
  else
    -bind₁ ![-X 1, -X 0] (louboutinPoly a) -
      bind₁ ![-X 1, -X 0] (louboutinPoly b) -
      bind₁ ![-X 0, -X 1] (louboutinPoly (a + b))

/-- Definitional unfolding of `Ennola.tableOneF`. -/
theorem tableOneF_def (a b : ℕ) :
    tableOneF a b =
      if a % 2 = 1 ∧ b % 2 = 1 then
        -bind₁ ![X 1, X 0] (louboutinPoly a) -
          bind₁ ![X 1, X 0] (louboutinPoly b) +
          louboutinPoly (a + b)
      else if a % 2 = 1 ∧ b % 2 = 0 then
        -bind₁ ![-X 1, -X 0] (louboutinPoly a) -
          bind₁ ![-X 1, -X 0] (louboutinPoly b) +
          bind₁ ![-X 0, -X 1] (louboutinPoly (a + b))
      else
        -bind₁ ![-X 1, -X 0] (louboutinPoly a) -
          bind₁ ![-X 1, -X 0] (louboutinPoly b) -
          bind₁ ![-X 0, -X 1] (louboutinPoly (a + b)) := by
  rw [tableOneF]

/-- Explicit formula for `Ennola.tableOneF a b` in Case 1 (`a` odd, `b` odd). -/
theorem tableOneF_case1 {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    tableOneF a b =
      -bind₁ ![X 1, X 0] (louboutinPoly a) -
        bind₁ ![X 1, X 0] (louboutinPoly b) +
        louboutinPoly (a + b) := by
  rw [tableOneF_def, ite_eq_left_iff.mpr fun h ↦
    absurd ⟨Nat.odd_iff.mp ha, Nat.odd_iff.mp hb⟩ h]

/-- Explicit formula for `Ennola.tableOneF a b` in Case 2 (`a` odd, `b` even). -/
theorem tableOneF_case2 {a b : ℕ} (ha : Odd a) (hb : Even b) :
    tableOneF a b =
      -bind₁ ![-X 1, -X 0] (louboutinPoly a) -
        bind₁ ![-X 1, -X 0] (louboutinPoly b) +
        bind₁ ![-X 0, -X 1] (louboutinPoly (a + b)) := by
  have ha1 : a % 2 = 1 := Nat.odd_iff.mp ha
  have hb0 : b % 2 = 0 := Nat.even_iff.mp hb
  rw [tableOneF_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha1, hb0⟩ h]

/-- Explicit formula for `Ennola.tableOneF a b` in Case 3 (`a` even, `b` odd). -/
theorem tableOneF_case3 {a b : ℕ} (ha : Even a) (hb : Odd b) :
    tableOneF a b =
      -bind₁ ![-X 1, -X 0] (louboutinPoly a) -
        bind₁ ![-X 1, -X 0] (louboutinPoly b) -
        bind₁ ![-X 0, -X 1] (louboutinPoly (a + b)) := by
  have ha0 : a % 2 = 0 := Nat.even_iff.mp ha
  have hb1 : b % 2 = 1 := Nat.odd_iff.mp hb
  rw [tableOneF_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Evaluation of `Ennola.tableOneF a b` in Case 1 (`a` odd, `b` odd). -/
theorem aeval_tableOneF_case1 {R : Type*} [CommRing R] {a b : ℕ}
    (ha : Odd a) (hb : Odd b) (x y : R) :
    aeval ![x, y] (tableOneF a b) =
      -aeval ![y, x] (louboutinPoly a) - aeval ![y, x] (louboutinPoly b) +
        aeval ![x, y] (louboutinPoly (a + b)) := by
  rw [tableOneF_case1 ha hb, map_add, map_sub, map_neg, aeval_bind₁, aeval_bind₁]
  rw [show (fun i : Fin 2 ↦ aeval ![x, y] (![(X 1 : MvPolynomial (Fin 2) ℤ), X 0] i)) =
    ![y, x] by funext i; fin_cases i <;> simp]

/-- Evaluation of `Ennola.tableOneF a b` in Case 2 (`a` odd, `b` even). -/
theorem aeval_tableOneF_case2 {R : Type*} [CommRing R] {a b : ℕ}
    (ha : Odd a) (hb : Even b) (x y : R) :
    aeval ![x, y] (tableOneF a b) =
      -aeval ![-y, -x] (louboutinPoly a) - aeval ![-y, -x] (louboutinPoly b) +
        aeval ![-x, -y] (louboutinPoly (a + b)) := by
  rw [tableOneF_case2 ha hb, map_add, map_sub, map_neg, aeval_bind₁, aeval_bind₁, aeval_bind₁]
  rw [show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 1 : MvPolynomial (Fin 2) ℤ), -X 0] i)) =
      ![-y, -x] by funext i; fin_cases i <;> simp,
    show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 0 : MvPolynomial (Fin 2) ℤ), -X 1] i)) =
      ![-x, -y] by funext i; fin_cases i <;> simp]

/-- Evaluation of `Ennola.tableOneF a b` in Case 3 (`a` even, `b` odd). -/
theorem aeval_tableOneF_case3 {R : Type*} [CommRing R] {a b : ℕ}
    (ha : Even a) (hb : Odd b) (x y : R) :
    aeval ![x, y] (tableOneF a b) =
      -aeval ![-y, -x] (louboutinPoly a) - aeval ![-y, -x] (louboutinPoly b) -
        aeval ![-x, -y] (louboutinPoly (a + b)) := by
  rw [tableOneF_case3 ha hb, map_sub, map_sub, map_neg, aeval_bind₁, aeval_bind₁, aeval_bind₁]
  rw [show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 1 : MvPolynomial (Fin 2) ℤ), -X 0] i)) =
      ![-y, -x] by funext i; fin_cases i <;> simp,
    show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 0 : MvPolynomial (Fin 2) ℤ), -X 1] i)) =
      ![-x, -y] by funext i; fin_cases i <;> simp]

/-- The Table 2 weighted-degree bound `M_{a,b} = (a + b) * max a b`. -/
def tableTwoM (a b : ℕ) : ℕ := (a + b) * max a b

/-- Definitional unfolding of `Ennola.tableTwoM`. -/
theorem tableTwoM_def (a b : ℕ) : tableTwoM a b = (a + b) * max a b := by
  rw [tableTwoM]

/-- Weighted-degree bound for the Table 1 polynomial `Ennola.tableOneF a b` with weights
`maxExp a b` and `maxExp (-a) (-b)`, bounded by `Ennola.tableTwoM a b`. -/
theorem tableOneF_weightedDeg (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ α ∈ (tableOneF a b).support,
      (α 0 : ℤ) * maxExp a b + (α 1 : ℤ) * maxExp (-(a : ℤ)) (-(b : ℤ)) ≤ (tableTwoM a b : ℤ) := by
  have hdX : maxExp (a : ℤ) (b : ℤ) = (a : ℤ) + (b : ℤ) := by rw [maxExp_def]; omega
  have hdY : maxExp (-(a : ℤ)) (-(b : ℤ)) = (max a b : ℤ) := by rw [maxExp_def]; omega
  have hM_eq : (tableTwoM a b : ℤ) = ((a : ℤ) + (b : ℤ)) * (max a b : ℤ) := by
    rw [tableTwoM_def]; push_cast; ring
  have hP_le (k : ℕ) (hk : k ≤ max a b) : ∀ α ∈ (louboutinPoly k).support,
      (α 0 : ℤ) * maxExp (-(a : ℤ)) (-(b : ℤ)) + (α 1 : ℤ) * maxExp (a : ℤ) (b : ℤ) ≤
        (tableTwoM a b : ℤ) := fun α hα ↦ by
    have h := louboutinPoly_weightedDeg k
      (dX := maxExp (-(a : ℤ)) (-(b : ℤ))) (dY := maxExp (a : ℤ) (b : ℤ))
      (by rw [hdY]; omega) (by rw [hdX]; omega) (by rw [hdX, hdY]; omega) α hα
    rw [hdX] at h ⊢
    rw [hM_eq, mul_comm ((a : ℤ) + (b : ℤ))]
    exact h.trans (mul_le_mul_of_nonneg_right (by omega) (by omega))
  have hPc : ∀ α ∈ (louboutinPoly (a + b)).support,
      (α 0 : ℤ) * maxExp (a : ℤ) (b : ℤ) + (α 1 : ℤ) * maxExp (-(a : ℤ)) (-(b : ℤ)) ≤
        (tableTwoM a b : ℤ) := fun α hα ↦ by
    have h := louboutinPoly_weightedDeg (a + b)
      (dX := maxExp (a : ℤ) (b : ℤ)) (dY := maxExp (-(a : ℤ)) (-(b : ℤ)))
      (by rw [hdX]; omega) (by rw [hdY]; omega) (by rw [hdX, hdY]; omega) α hα
    exact h.trans_eq (by rw [hdY, hM_eq]; push_cast; ring)
  rw [tableOneF_def]
  split_ifs
  · exact weightedDeg_add
      (weightedDeg_sub (weightedDeg_neg (bind₁_swap_weightedDeg (hP_le a (le_max_left a b))))
        (bind₁_swap_weightedDeg (hP_le b (le_max_right a b)))) hPc
  · exact weightedDeg_add
      (weightedDeg_sub (weightedDeg_neg (bind₁_neg_swap_weightedDeg (hP_le a (le_max_left a b))))
        (bind₁_neg_swap_weightedDeg (hP_le b (le_max_right a b)))) (bind₁_neg_weightedDeg hPc)
  · exact weightedDeg_sub
      (weightedDeg_sub (weightedDeg_neg (bind₁_neg_swap_weightedDeg (hP_le a (le_max_left a b))))
        (bind₁_neg_swap_weightedDeg (hP_le b (le_max_right a b)))) (bind₁_neg_weightedDeg hPc)

end WeightedDegree

/-! ### 3. General Laurent Non-Power Criterion and Proposition 1 -/

section PropositionOne

/-- Any `m`-th root (`m ≥ 1`) in `K` of a unit of `𝓞 K` is itself a unit of `𝓞 K`. -/
theorem isUnit_ringOfIntegers_of_pow_eq_unit {K : Type*} [Field K]
    {m : ℕ} (hm : 1 ≤ m) {u : (𝓞 K)ˣ} {x : K} (hx : x ^ m = ((u : 𝓞 K) : K)) :
    ∃ η : (𝓞 K)ˣ, ((η : 𝓞 K) : K) = x ∧ η ^ m = u := by
  have hx_int : IsIntegral ℤ x := IsIntegral.of_pow (by omega : 0 < m) (hx ▸ (u : 𝓞 K).2)
  have hu_mul : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    norm_cast; exact Units.mul_inv u
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, zero_pow (by omega : m ≠ 0)] at hx
    rw [← hx, zero_mul] at hu_mul; exact zero_ne_one hu_mul
  have hxinv_pow : (x⁻¹) ^ m = (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
    rw [inv_pow, hx]; exact inv_eq_of_mul_eq_one_right hu_mul
  have hxinv_int : IsIntegral ℤ x⁻¹ :=
    IsIntegral.of_pow (by omega : 0 < m) (hxinv_pow ▸ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2)
  let η₀ : 𝓞 K := ⟨x, hx_int⟩
  let η₁ : 𝓞 K := ⟨x⁻¹, hxinv_int⟩
  have hmul : η₀ * η₁ = 1 := NumberField.RingOfIntegers.coe_injective (by
    change x * x⁻¹ = 1; exact mul_inv_cancel₀ hx_ne)
  refine ⟨⟨η₀, η₁, hmul, mul_comm η₀ η₁ ▸ hmul⟩, rfl,
    Units.ext (NumberField.RingOfIntegers.coe_injective (by change x ^ m = _; exact hx))⟩

private lemma eval₂_laurent_asymptotic (G : ℚ[T;T⁻¹]) {d : ℤ}
    (hdeg : G.degree = (d : WithBot ℤ)) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∃ T₁ ≥ (1 : ℝ), ∀ (T : ℝ), T₁ ≤ T → ∀ (hT0 : T ≠ 0),
      let val : ℝ := LaurentPolynomial.eval₂ (algebraMap ℚ ℝ) (Units.mk0 T hT0) G
      c_lo * T ^ d ≤ |val| ∧ |val| ≤ c_hi * T ^ d := by
  have hd_mem : d ∈ G.coeff.support := Finset.mem_of_max hdeg
  have hd_max : ∀ k ∈ G.coeff.support, k ≤ d := fun k hk ↦
    WithBot.coe_le_coe.mp (hdeg ▸ Finset.le_max hk)
  set c₀ : ℝ := |(G.coeff d : ℝ)|
  have hc₀_pos : 0 < c₀ :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hd_mem))
  set S_rest : ℝ := ∑ k ∈ G.coeff.support.erase d, |(G.coeff k : ℝ)|
  refine ⟨c₀ / 2, half_pos hc₀_pos, 3 * c₀ / 2, by positivity, max 1 (2 * S_rest / c₀),
    le_max_left _ _, fun T hT hT0 ↦ ?_⟩
  dsimp only
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hG_sum : G = ∑ k ∈ G.coeff.support,
      LaurentPolynomial.C (G.coeff k) * LaurentPolynomial.T k := by
    ext n
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    exact congrArg (fun f : ℤ →₀ ℚ ↦ f n) (Finsupp.sum_single G.coeff).symm
  have hT_eval (n : ℤ) :
      TauCeti.laurentEval (R := ℚ) (Units.mk0 T hT0) (LaurentPolynomial.T n) = T ^ n := by
    rw [TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hcast (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := by simp
  have hval_eq : LaurentPolynomial.eval₂ (algebraMap ℚ ℝ) (Units.mk0 T hT0) G =
      (G.coeff d : ℝ) * T ^ d +
        ∑ k ∈ G.coeff.support.erase d, (G.coeff k : ℝ) * T ^ k := by
    rw [← TauCeti.laurentEval_eq_eval₂]
    conv_lhs => rw [hG_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hd_mem]
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, hT_eval, hcast]
  set rest : ℝ := ∑ k ∈ G.coeff.support.erase d, (G.coeff k : ℝ) * T ^ k
  have hrest_le : |rest| ≤ S_rest * T ^ (d - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
    have hk_le : k ≤ d - 1 := by
      have := hd_max k (Finset.mem_of_mem_erase hk)
      have := Finset.ne_of_mem_erase hk
      omega
    rw [abs_mul, abs_of_pos (zpow_pos hT_pos k)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hT1 hk_le) (abs_nonneg _)
  have hrest_half : |rest| ≤ (c₀ / 2) * T ^ d := by
    have hS_div : S_rest / T ≤ c₀ / 2 := by
      rw [div_le_iff₀ hT_pos]
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hT) (half_pos hc₀_pos).le
      have hlhs : c₀ / 2 * (2 * S_rest / c₀) = S_rest := by field_simp [hc₀_pos.ne']
      linarith
    have hTd_sub : T ^ (d - 1) = T⁻¹ * T ^ d := by
      rw [← zpow_neg_one, ← zpow_add₀ hT0]; congr 1; ring
    calc |rest| ≤ S_rest * T ^ (d - 1) := hrest_le
      _ = (S_rest / T) * T ^ d := by rw [hTd_sub, div_eq_mul_inv]; ring
      _ ≤ (c₀ / 2) * T ^ d := mul_le_mul_of_nonneg_right hS_div (zpow_pos hT_pos d).le
  have hlead : |(G.coeff d : ℝ) * T ^ d| = c₀ * T ^ d := by
    rw [abs_mul, abs_of_pos (zpow_pos hT_pos d)]
  rw [hval_eq]
  refine ⟨?_, ?_⟩
  · have hrev := abs_sub_abs_le_abs_sub ((G.coeff d : ℝ) * T ^ d) (-rest)
    rw [sub_neg_eq_add, abs_neg, hlead] at hrev; linarith
  · calc |(G.coeff d : ℝ) * T ^ d + rest| ≤ |(G.coeff d : ℝ) * T ^ d| + |rest| := abs_add_le _ _
      _ ≤ (3 * c₀ / 2) * T ^ d := by rw [hlead]; linarith

private lemma eval₂_aeval_laurentRm_eq (a b m : ℤ) (F : MvPolynomial (Fin 2) ℤ)
    {T : ℝ} (hT : T ≠ 0) :
    LaurentPolynomial.eval₂ (algebraMap ℚ ℝ) (Units.mk0 T hT)
        (aeval ![laurentRm a b m, laurentRm (-a) (-b) m] F) =
      aeval ![approxRmReal a b m T, approxRmReal (-a) (-b) m T] F := by
  let φ : ℚ[T;T⁻¹] →+* ℝ := LaurentPolynomial.eval₂ (algebraMap ℚ ℝ) (Units.mk0 T hT)
  change φ (aeval ![laurentRm a b m, laurentRm (-a) (-b) m] F) = _
  rw [map_aeval, RingHom.ext_int (φ.comp (algebraMap ℤ ℚ[T;T⁻¹])) (algebraMap ℤ ℝ),
    ← aeval_eq_eval₂Hom,
    show (fun i ↦ φ (![laurentRm a b m, laurentRm (-a) (-b) m] i)) =
      ![approxRmReal a b m T, approxRmReal (-a) (-b) m T] by
        funext i; fin_cases i
        · exact eval₂_laurentRm_eq_approxRmReal a b m hT
        · exact eval₂_laurentRm_eq_approxRmReal (-a) (-b) m hT]

private lemma abs_int_cast_not_in_Ioo {n : ℤ} (hpos : 0 < |(n : ℝ)|) (hlt : |(n : ℝ)| < 1) :
    False := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast hn)]; exact_mod_cast (by omega : 1 ≤ -n)
    linarith
  · simp at hpos
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [abs_of_pos (by exact_mod_cast hn)]; exact_mod_cast (by omega : 1 ≤ n)
    linarith

/-- General Laurent-degree non-power criterion (unit form): if an integer polynomial `F(X, Y)`
has weighted degree at most `M` with respect to `(maxExp a b, maxExp (-a) (-b))`, and
`F(R_{a,b,m}(T), R_{-a,-b,m}(T))` has negative degree `-N` with `M + N + 1 ≤ 2m`, then for all
sufficiently large `l` the unit `(-1)^(a+b) * ε^a * (ε - 1)^b` is not an `m`-th power in
`(𝓞 K)ˣ`. -/
theorem not_isPow_unit_of_laurentDeg_weightedDeg
    (a b : ℤ) (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m)
    (F : MvPolynomial (Fin 2) ℤ) (M : ℤ)
    (hM : ∀ α ∈ F.support, (α 0 : ℤ) * maxExp a b + (α 1 : ℤ) * maxExp (-a) (-b) ≤ M)
    (N : ℕ) (hN : 1 ≤ N)
    (hdeg : (aeval ![laurentRm a b m, laurentRm (-a) (-b) m] F).degree =
      ((-(N : ℤ) : ℤ) : WithBot ℤ))
    (hB : M + (N : ℤ) + 1 ≤ 2 * (m : ℤ)) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ,
            η ^ m = (-1 : (𝓞 K)ˣ) ^ (a + b) * ennolaUnit ε hε ^ a *
              ennolaUnitSubOne ε hε ^ b := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨C_X, hCX, hX_le⟩ := abs_approxRmReal_le a b m (by omega)
  obtain ⟨C_Y, hCY, hY_le⟩ := abs_approxRmReal_le (-a) (-b) m (by omega)
  obtain ⟨E, hE, L₁, hL₁, htr_app⟩ := trace_eta_approx a b m hm
  obtain ⟨C_F, hCF, hLip⟩ := abs_aeval_sub_aeval_le_of_weightedDeg F
    (maxExp a b) (maxExp (-a) (-b)) M hM C_X C_Y E E hCX.le hCY.le hE.le hE.le
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, T₁, hT₁, hasymp⟩ :=
    eval₂_laurent_asymptotic (aeval ![laurentRm a b m, laurentRm (-a) (-b) m] F) hdeg
  let T_th : ℝ := max T₁ (max (2 * (C_F + 1) / c_lo) (max (4 * c_hi) (4 * (C_F + 1))))
  refine ⟨max L₁ (Nat.ceil (T_th ^ m) + 1),
    (by omega : 3 ≤ 5).trans (hL₁.trans (le_max_left _ _)), fun l hl K _ _ hfin ε hε ⟨η, hη⟩ ↦ ?_⟩
  have hl1 : L₁ ≤ l := (le_max_left _ _).trans hl
  have hlT : Nat.ceil (T_th ^ m) + 1 ≤ l := (le_max_right _ _).trans hl
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  set T : ℝ := (l : ℝ) ^ (1 / (m : ℝ))
  have hT_ge_th : T_th ≤ T := by
    refine le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (Real.rpow_nonneg hlpos.le _) ?_
    rw [show T ^ m = (l : ℝ) by
      rw [show T = (l : ℝ) ^ (1 / (m : ℝ)) from rfl, ← Real.rpow_natCast,
        ← Real.rpow_mul hlpos.le, one_div_mul_cancel hmpos.ne', Real.rpow_one]]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (T_th ^ m) ≤ l))
  have hT_ge_T₁ : T₁ ≤ T := (le_max_left _ _).trans hT_ge_th
  have hT_ge_1 : 1 ≤ T := hT₁.trans hT_ge_T₁
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge_1
  obtain ⟨hval_lo, hval_hi⟩ := hasymp T hT_ge_T₁ hT_pos.ne'
  rw [eval₂_aeval_laurentRm_eq] at hval_lo hval_hi
  obtain ⟨hη_tr, hηinv_tr⟩ := htr_app l hl1 hfin ε hε η hη
  let t₁ : ℤ := Algebra.trace ℤ (𝓞 K) (η : 𝓞 K)
  let t₂ : ℤ := Algebra.trace ℤ (𝓞 K) ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  let n : ℤ := aeval ![t₁, t₂] F
  have ht₁ : (t₁ : ℝ) = (Algebra.trace ℚ K ((η : 𝓞 K) : K) : ℝ) := by
    exact_mod_cast Algebra.coe_trace_int (η : 𝓞 K)
  have ht₂ : (t₂ : ℝ) = (Algebra.trace ℚ K (((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) : ℝ) := by
    exact_mod_cast Algebra.coe_trace_int ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  have hn_cast : (n : ℝ) = aeval ![(t₁ : ℝ), (t₂ : ℝ)] F := by
    change (Int.castRingHom ℝ) (aeval ![t₁, t₂] F) = _
    rw [map_aeval, RingHom.ext_int ((Int.castRingHom ℝ).comp (algebraMap ℤ ℤ)) (algebraMap ℤ ℝ),
      ← aeval_eq_eval₂Hom,
      show (fun i ↦ (Int.castRingHom ℝ) (![t₁, t₂] i)) = ![(t₁ : ℝ), (t₂ : ℝ)] by
        funext i; fin_cases i <;> rfl]
  let X₀ : ℝ := approxRmReal a b m T
  let Y₀ : ℝ := approxRmReal (-a) (-b) m T
  have hdiff : |(n : ℝ) - aeval ![X₀, Y₀] F| ≤ C_F * T ^ (M - 2 * (m : ℤ)) := by
    have hlip := hLip m T X₀ Y₀ ((t₁ : ℝ) - X₀) ((t₂ : ℝ) - Y₀) hT_ge_1
      (hX_le T hT_ge_1) (hY_le T hT_ge_1)
      (by rw [ht₁]; exact hη_tr) (by rw [ht₂]; exact hηinv_tr)
    rwa [show ![X₀ + ((t₁ : ℝ) - X₀), Y₀ + ((t₂ : ℝ) - Y₀)] = ![(t₁ : ℝ), (t₂ : ℝ)] by
      funext i; fin_cases i <;> simp, ← hn_cast] at hlip
  have hCF_div_lo : C_F * T ^ (M - 2 * (m : ℤ)) ≤ (c_lo / 2) * T ^ (-(N : ℤ)) := by
    have hCF_le : C_F / T ≤ c_lo / 2 := by
      rw [div_le_iff₀ hT_pos]
      have hmul := mul_le_mul_of_nonneg_left
        (((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge_th) (half_pos hc_lo).le
      have hlhs : c_lo / 2 * (2 * (C_F + 1) / c_lo) = C_F + 1 := by field_simp [hc_lo.ne']
      linarith
    have hexp : T ^ (M - 2 * (m : ℤ)) ≤ T ^ (-1 : ℤ) * T ^ (-(N : ℤ)) := by
      rw [← zpow_add₀ hT_pos.ne']; exact zpow_le_zpow_right₀ hT_ge_1 (by omega)
    calc C_F * T ^ (M - 2 * (m : ℤ))
        ≤ C_F * (T ^ (-1 : ℤ) * T ^ (-(N : ℤ))) := mul_le_mul_of_nonneg_left hexp hCF
      _ = (C_F / T) * T ^ (-(N : ℤ)) := by rw [zpow_neg_one, div_eq_mul_inv]; ring
      _ ≤ (c_lo / 2) * T ^ (-(N : ℤ)) :=
          mul_le_mul_of_nonneg_right hCF_le (zpow_pos hT_pos _).le
  have hn_pos : 0 < |(n : ℝ)| := by
    have hrev := abs_sub_abs_le_abs_sub (aeval ![X₀, Y₀] F) (n : ℝ)
    rw [abs_sub_comm] at hrev
    exact lt_of_lt_of_le (mul_pos (half_pos hc_lo) (zpow_pos hT_pos (-(N : ℤ)))) (by linarith)
  have hval_q : |aeval ![X₀, Y₀] F| ≤ 1 / 4 := by
    have hT_ge : 4 * c_hi ≤ T :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT_ge_th
    calc |aeval ![X₀, Y₀] F| ≤ c_hi * T ^ (-(N : ℤ)) := hval_hi
      _ ≤ c_hi * T ^ (-1 : ℤ) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hT_ge_1 (by omega)) hc_hi.le
      _ = c_hi / T := by rw [zpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 4 := (div_le_iff₀ hT_pos).mpr (by linarith)
  have herr_q : |(n : ℝ) - aeval ![X₀, Y₀] F| ≤ 1 / 4 := by
    have hT_ge : 4 * (C_F + 1) ≤ T :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT_ge_th
    calc |(n : ℝ) - aeval ![X₀, Y₀] F| ≤ C_F * T ^ (M - 2 * (m : ℤ)) := hdiff
      _ ≤ C_F * T ^ (-1 : ℤ) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hT_ge_1 (by omega)) hCF
      _ = C_F / T := by rw [zpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 4 := (div_le_iff₀ hT_pos).mpr (by linarith)
  have hn_lt : |(n : ℝ)| < 1 := by
    have htri := abs_add_le (aeval ![X₀, Y₀] F) ((n : ℝ) - aeval ![X₀, Y₀] F)
    rw [show aeval ![X₀, Y₀] F + ((n : ℝ) - aeval ![X₀, Y₀] F) = (n : ℝ) by ring] at htri
    linarith
  exact abs_int_cast_not_in_Ioo hn_pos hn_lt

/-- General Laurent-degree non-power criterion (field form): under the weighted-degree and
negative-Laurent-degree hypotheses, the unit `(-1)^(a+b) * ε^a * (ε - 1)^b` is not an `m`-th power
in the cubic number field `K` for all sufficiently large `l`. -/
theorem not_isPow_of_laurentDeg_weightedDeg
    (a b : ℤ) (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m)
    (F : MvPolynomial (Fin 2) ℤ) (M : ℤ)
    (hM : ∀ α ∈ F.support, (α 0 : ℤ) * maxExp a b + (α 1 : ℤ) * maxExp (-a) (-b) ≤ M)
    (N : ℕ) (hN : 1 ≤ N)
    (hdeg : (aeval ![laurentRm a b m, laurentRm (-a) (-b) m] F).degree =
      ((-(N : ℤ) : ℤ) : WithBot ℤ))
    (hB : M + (N : ℤ) + 1 ≤ 2 * (m : ℤ)) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ x : K, x ^ m =
            ((((-1 : (𝓞 K)ˣ) ^ (a + b) * ennolaUnit ε hε ^ a *
              ennolaUnitSubOne ε hε ^ b : (𝓞 K)ˣ) : 𝓞 K) : K) := by
  obtain ⟨L₀, hL₀, hunit⟩ :=
    not_isPow_unit_of_laurentDeg_weightedDeg a b m hm3 hm F M hM N hN hdeg hB
  refine ⟨L₀, hL₀, fun l hl K _ _ hfin ε hε ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨η, -, hη⟩ := isUnit_ringOfIntegers_of_pow_eq_unit (by omega : 1 ≤ m) hx
  exact hunit l hl hfin ε hε ⟨η, hη⟩

/-- Proposition 1 (Proposition 19 of Louboutin): for positive integers `a, b ≥ 1` and odd `m ≥ 3`,
if `G_{a,b,m}(T) = F_{a,b}(R_{a,b,m}(T), R_{-a,-b,m}(T))` has negative degree `-N` (`N ≥ 1`) and
`B_{a,b,m} = (M_{a,b} + N + 1) / 2 ≤ m`, then for all sufficiently large `l` the unit
`(-1)^(a+b) * ε^a * (ε - 1)^b` is not an `m`-th power in any cubic number field `K` containing a
root `ε` of `Ennola.ennolaPoly l`. -/
theorem prop1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℕ) (hm3 : 3 ≤ m) (hm : Odd m)
    (N : ℕ) (hN : 1 ≤ N)
    (hdeg : (aeval ![laurentRm a b m, laurentRm (-(a : ℤ)) (-(b : ℤ)) m]
      (tableOneF a b)).degree = ((-(N : ℤ) : ℤ) : WithBot ℤ))
    (hB : (tableTwoM a b + N + 1 : ℚ) / 2 ≤ m) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ x : K, x ^ m =
            ((((-1 : (𝓞 K)ˣ) ^ ((a : ℤ) + b) * ennolaUnit ε hε ^ (a : ℤ) *
              ennolaUnitSubOne ε hε ^ (b : ℤ) : (𝓞 K)ˣ) : 𝓞 K) : K) := by
  have hB_int : (tableTwoM a b : ℤ) + (N : ℤ) + 1 ≤ 2 * (m : ℤ) := by
    have hq : ((tableTwoM a b : ℚ) + (N : ℚ) + 1) ≤ 2 * (m : ℚ) := by linarith
    exact_mod_cast hq
  exact not_isPow_of_laurentDeg_weightedDeg (a : ℤ) (b : ℤ) m hm3 hm (tableOneF a b)
    (tableTwoM a b : ℤ) (tableOneF_weightedDeg a b ha hb) N hN hdeg hB_int

end PropositionOne

end Ennola

end Papers.arxiv_2410_21158
