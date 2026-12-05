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

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Newton and Louboutin Polynomials (`arXiv:2410.21158`, Sections 2–3)

Formalization under standard Lean axioms of Sections 2 and 3 of Jinwoo Choi and Dohyeong Kim,
*On a weak form of Ennola's conjecture about certain cubic number fields* (`arXiv:2410.21158`,
*Research in Number Theory*, 2025, DOI `10.1007/s40993-025-00627-9`).

## Main declarations

- **Three-variable Newton polynomials and Newton's identities**:
  - `Ennola.newtonPoly`, `Ennola.newtonPoly_zero`, `Ennola.newtonPoly_one`,
    `Ennola.newtonPoly_two`, `Ennola.newtonPoly_three`, `Ennola.newtonPoly_four`,
    `Ennola.newtonPoly_add_three`, `Ennola.newtonPoly_add_four`.
  - `Ennola.psum_three_recurrence`, `Ennola.psum_three_eq_aeval_newtonPoly`.
- **Louboutin polynomials (binomial and Newton forms)**:
  - `Ennola.louboutinPolyRat`, `Ennola.louboutinPolyRat_zero`, `Ennola.louboutinPolyRat_def`,
    `Ennola.louboutinPolyRat_one`, `Ennola.louboutinPolyRat_two`,
    `Ennola.louboutinPolyRat_three`, `Ennola.louboutinPolyRat_four`,
    `Ennola.louboutinPolyRat_add_three`.
  - `Ennola.louboutinPoly`, `Ennola.louboutinPoly_def`, `Ennola.louboutinPoly_zero`,
    `Ennola.louboutinPoly_one`, `Ennola.louboutinPoly_two`, `Ennola.louboutinPoly_three`,
    `Ennola.louboutinPoly_four`, `Ennola.louboutinPoly_add_three`.
  - `Ennola.louboutinPolyRat_eq_map_louboutinPoly`,
    `Ennola.aeval_louboutinPolyRat_eq_aeval_louboutinPoly`.
- **Evaluations at units and Laurent polynomials**:
  - `Ennola.aeval_louboutinPoly_eq_neg_sum_inv_pow`,
    `Ennola.aeval_louboutinPoly_eq_neg_sum_inv_pow_field`,
    `Ennola.mul_aeval_louboutinPoly_eq_neg_sum_inv_pow`,
    `Ennola.mul_aeval_louboutinPoly_eq_neg_sum_pow`.
  - `Ennola.laurentS`, `Ennola.laurentS_def`, `Ennola.laurentROrig`, `Ennola.laurentROrig_def`,
    `Ennola.laurentR`, `Ennola.laurentR_def`, `Ennola.substInvPow`, `Ennola.substInvPow_C`,
    `Ennola.substInvPow_T`, `Ennola.substInvPow_one_eq_invert`.
  - `Ennola.aeval_louboutinPoly_laurentS`, `Ennola.aeval_louboutinPolyRat_laurentS`,
    `Ennola.not_aeval_louboutinPoly_laurentROrig`, `Ennola.aeval_louboutinPoly_laurentR`,
    `Ennola.aeval_louboutinPolyRat_laurentR`.

## Source correspondence

- `ennola_conjecture.tex`:
  - Section 2, Definition 1: `Ennola.louboutinPolyRat`.
  - Section 2, Example 1: `Ennola.louboutinPolyRat_one`–`four` and
    `Ennola.louboutinPoly_one`–`four`.
  - Section 2, Conjecture 1 (`\label{conj1}`, eqs. `\eqref{eq:2}` and `\eqref{eq:3}`):
    `Ennola.laurentS`, `Ennola.laurentROrig`, `Ennola.laurentR`, `Ennola.substInvPow`,
    `Ennola.aeval_louboutinPoly_laurentS`, `Ennola.not_aeval_louboutinPoly_laurentROrig`,
    `Ennola.aeval_louboutinPoly_laurentR`.
  - Section 3, Theorem 2 (`\label{thm2}`, eqs. `\eqref{eq:4}` and `\eqref{eq:5}`):
    `Ennola.psum_three_recurrence`, `Ennola.psum_three_eq_aeval_newtonPoly`,
    `Ennola.newtonPoly_add_three`, `Ennola.newtonPoly_add_four`.
  - Section 3, Example 2: `Ennola.newtonPoly_one`–`four`.
  - Section 3, Proposition 2: `Ennola.louboutinPolyRat_eq_map_louboutinPoly`.
  - Section 3, Corollary 1: `Ennola.aeval_louboutinPoly_eq_neg_sum_inv_pow`
    and `Ennola.aeval_louboutinPoly_eq_neg_sum_inv_pow_field`.

## Formalization Notes

- In `ennola_conjecture.tex` (Section 2, Conjecture 1, line 117),
  $R_{a,b}(T)$ is printed as $T^{-a} - (-1)^{a+b} T^{-b} + T^{a+b}$ (`Ennola.laurentROrig`).
  With that sign, eq. `\eqref{eq:3}` fails at $a = 2, b = 1, d = 2$
  (`Ennola.not_aeval_louboutinPoly_laurentROrig`). Replacing `- (-1)^{a+b}` by `+ (-1)^{a+b}`
  (`Ennola.laurentR`) matches Proposition 1 (`\label{prop1}`, line 134), the proof of
  Conjecture 1 (line 357), and Section 4, and yields `Ennola.aeval_louboutinPoly_laurentR`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_21158

open MvPolynomial
open scoped LaurentPolynomial

namespace Ennola

section NewtonPoly

/-- The three-variable integer Newton polynomial expressing the degree-`d` power sum
`x₁^d + x₂^d + x₃^d` in terms of the elementary symmetric polynomials `X 0` (`σ₁`), `X 1` (`σ₂`),
and `X 2` (`σ₃`). -/
def newtonPoly : ℕ → MvPolynomial (Fin 3) ℤ
  | 0 => 3
  | 1 => X 0
  | 2 => X 0 ^ 2 - 2 * X 1
  | 3 => X 0 ^ 3 - 3 * X 0 * X 1 + 3 * X 2
  | n + 4 => X 0 * newtonPoly (n + 3) - X 1 * newtonPoly (n + 2) + X 2 * newtonPoly (n + 1)

@[simp] theorem newtonPoly_zero : newtonPoly 0 = 3 := by rw [newtonPoly]

/-- Explicit linear three-variable Newton polynomial `f₁(σ₁, σ₂, σ₃) = σ₁`. -/
@[simp] theorem newtonPoly_one : newtonPoly 1 = X 0 := by rw [newtonPoly]

/-- Explicit quadratic three-variable Newton polynomial `f₂(σ₁, σ₂, σ₃) = σ₁² - 2σ₂`. -/
@[simp] theorem newtonPoly_two : newtonPoly 2 = X 0 ^ 2 - 2 * X 1 := by rw [newtonPoly]

/-- Explicit cubic three-variable Newton polynomial `f₃(σ₁, σ₂, σ₃) = σ₁³ - 3σ₁σ₂ + 3σ₃`. -/
@[simp] theorem newtonPoly_three : newtonPoly 3 = X 0 ^ 3 - 3 * X 0 * X 1 + 3 * X 2 := by
  rw [newtonPoly]

/-- Recurrence relation for the three-variable Newton polynomial in degrees `n + 4`. -/
theorem newtonPoly_add_four (n : ℕ) :
    newtonPoly (n + 4) =
      X 0 * newtonPoly (n + 3) - X 1 * newtonPoly (n + 2) + X 2 * newtonPoly (n + 1) := by
  rw [newtonPoly]

/-- Recurrence relation for the three-variable Newton polynomial valid for all `n : ℕ`. -/
theorem newtonPoly_add_three (n : ℕ) :
    newtonPoly (n + 3) =
      X 0 * newtonPoly (n + 2) - X 1 * newtonPoly (n + 1) + X 2 * newtonPoly n := by
  cases n with
  | zero => rw [newtonPoly_three, newtonPoly_two, newtonPoly_one, newtonPoly_zero]; ring
  | succ m => exact newtonPoly_add_four m

/-- Explicit formula for the degree-`4` three-variable Newton polynomial. -/
theorem newtonPoly_four :
    newtonPoly 4 = X 0 ^ 4 - 4 * X 0 ^ 2 * X 1 + 2 * X 1 ^ 2 + 4 * X 0 * X 2 := by
  rw [newtonPoly_add_four 0, newtonPoly_three, newtonPoly_two, newtonPoly_one]; ring

private lemma esymm_fin_three_one (R : Type*) [CommRing R] :
    esymm (Fin 3) R 1 = X 0 + X 1 + X 2 := by
  rw [esymm_one, Fin.sum_univ_three]

private lemma esymm_fin_three_two (R : Type*) [CommRing R] :
    esymm (Fin 3) R 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
  have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  rw [esymm, h2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]
  ring

private lemma esymm_fin_three_three (R : Type*) [CommRing R] :
    esymm (Fin 3) R 3 = X 0 * X 1 * X 2 := by
  have h3 : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {Finset.univ} := by decide
  rw [esymm, h3, Finset.sum_singleton, Fin.prod_univ_three]

private lemma esymm_fin_three_of_gt_three (R : Type*) [CommRing R] {k : ℕ} (hk : 3 < k) :
    esymm (Fin 3) R k = 0 := by
  rw [esymm, Finset.powersetCard_eq_empty.mpr (by simp [hk]), Finset.sum_empty]

/-- Three-variable Newton recurrence for power sums in degree `d > 3`:
`p_d = e₁ p_{d-1} - e₂ p_{d-2} + e₃ p_{d-3}`. -/
theorem psum_three_recurrence {R : Type*} [CommRing R] (d : ℕ) (hd : 3 < d) :
    psum (Fin 3) R d =
      esymm (Fin 3) R 1 * psum (Fin 3) R (d - 1) -
        esymm (Fin 3) R 2 * psum (Fin 3) R (d - 2) +
        esymm (Fin 3) R 3 * psum (Fin 3) R (d - 3) := by
  have h := psum_eq_mul_esymm_sub_sum (Fin 3) R d (by omega)
  rw [esymm_fin_three_of_gt_three R hd, mul_zero, zero_sub] at h
  have hsum : (∑ a ∈ Finset.antidiagonal d with a.1 ∈ Set.Ioo 0 d,
      (-1) ^ a.1 * esymm (Fin 3) R a.1 * psum (Fin 3) R a.2) =
      ∑ a ∈ ({(1, d - 1), (2, d - 2), (3, d - 3)} : Finset (ℕ × ℕ)),
        (-1) ^ a.1 * esymm (Fin 3) R a.1 * psum (Fin 3) R a.2 := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;>
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] <;> omega
    · intro a ha hna
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna
      have ha1 : 3 < a.1 := by
        by_contra hle
        rcases (by omega : a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3) with h1 | h2 | h3
        · exact hna.1 (Prod.ext h1 (by omega))
        · exact hna.2.1 (Prod.ext h2 (by omega))
        · exact hna.2.2 (Prod.ext h3 (by omega))
      rw [esymm_fin_three_of_gt_three R ha1, mul_zero, zero_mul]
  have h12 : ((1, d - 1) : ℕ × ℕ) ∉ ({(2, d - 2), (3, d - 3)} : Finset (ℕ × ℕ)) := by simp
  have h23 : ((2, d - 2) : ℕ × ℕ) ∉ ({(3, d - 3)} : Finset (ℕ × ℕ)) := by simp
  rw [h, hsum, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
  ring

/-- Every three-variable power sum `x₁^d + x₂^d + x₃^d` (`d ≥ 1`) equals `newtonPoly d`
evaluated at the three elementary symmetric polynomials `e₁, e₂, e₃`. -/
theorem psum_three_eq_aeval_newtonPoly {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) :
    psum (Fin 3) R d =
      aeval ![esymm (Fin 3) R 1, esymm (Fin 3) R 2, esymm (Fin 3) R 3] (newtonPoly d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => omega
    | 1 => simp [psum_one]
    | 2 =>
      rw [newtonPoly_two, map_sub, map_pow, map_mul, map_ofNat, aeval_X, aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, psum, Fin.sum_univ_three,
        esymm_fin_three_one, esymm_fin_three_two]
      ring
    | 3 =>
      rw [newtonPoly_three, map_add, map_sub, map_pow, map_mul, map_mul, map_mul, map_ofNat,
        aeval_X, aeval_X, aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, psum,
        Fin.sum_univ_three, esymm_fin_three_one, esymm_fin_three_two, esymm_fin_three_three]
      ring
    | n + 4 =>
      rw [psum_three_recurrence (n + 4) (by omega), newtonPoly_add_four,
        map_add, map_sub, map_mul, map_mul, map_mul, aeval_X, aeval_X, aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show n + 4 - 1 = n + 3 by rfl, show n + 4 - 2 = n + 2 by rfl,
        show n + 4 - 3 = n + 1 by rfl, ih (n + 3) (by omega) (by omega),
        ih (n + 2) (by omega) (by omega), ih (n + 1) (by omega) (by omega)]

end NewtonPoly

section LouboutinPoly

/-- Explicit rational double-sum polynomial `P_d(X, Y) ∈ ℚ[X, Y]` for `d ≥ 1` (and `0` at
`d = 0`), where `X 0` represents `X` and `X 1` represents `Y`. -/
def louboutinPolyRat (d : ℕ) : MvPolynomial (Fin 2) ℚ :=
  if d = 0 then 0 else
    C (d : ℚ) *
      ∑ kl ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter
          (fun kl ↦ 2 * kl.1 + 3 * kl.2 ≤ d),
        C ((-1 : ℚ) ^ ((kl.1 : ℤ) - 1) * ((kl.1 + kl.2).choose kl.1 : ℚ) *
          ((d - kl.1 - 2 * kl.2).choose (kl.1 + kl.2) : ℚ) /
          ((d - kl.1 - 2 * kl.2 : ℕ) : ℚ)) *
        (X 0 ^ kl.1 * X 1 ^ (d - 2 * kl.1 - 3 * kl.2))

@[simp]
theorem louboutinPolyRat_zero : louboutinPolyRat 0 = 0 := by
  rw [louboutinPolyRat, ite_eq_left rfl]

/-- Unfolding formula for `louboutinPolyRat d` when `d ≥ 1`. -/
theorem louboutinPolyRat_def {d : ℕ} (hd : 1 ≤ d) :
    louboutinPolyRat d =
      C (d : ℚ) *
        ∑ kl ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter
            (fun kl ↦ 2 * kl.1 + 3 * kl.2 ≤ d),
          C ((-1 : ℚ) ^ ((kl.1 : ℤ) - 1) * ((kl.1 + kl.2).choose kl.1 : ℚ) *
            ((d - kl.1 - 2 * kl.2).choose (kl.1 + kl.2) : ℚ) /
            ((d - kl.1 - 2 * kl.2 : ℕ) : ℚ)) *
          (X 0 ^ kl.1 * X 1 ^ (d - 2 * kl.1 - 3 * kl.2)) := by
  rw [louboutinPolyRat, ite_eq_right (by omega)]

/-- Explicit value `P₁(X, Y) = -Y`. -/
theorem louboutinPolyRat_one : louboutinPolyRat 1 = -X 1 := by
  have hs : ((Finset.range 2 ×ˢ Finset.range 2).filter
      (fun kl ↦ 2 * kl.1 + 3 * kl.2 ≤ 1)) = {(0, 0)} := by decide
  rw [louboutinPolyRat_def (by omega), hs, Finset.sum_singleton]
  simp only [Nat.cast_one, map_one, one_mul, zero_add, Nat.choose_zero_right, Nat.sub_zero,
    mul_zero, pow_zero, pow_one, mul_one]
  norm_num

/-- Explicit value `P₂(X, Y) = -Y² + 2X`. -/
theorem louboutinPolyRat_two : louboutinPolyRat 2 = -X 1 ^ 2 + 2 * X 0 := by
  have hs : ((Finset.range 3 ×ˢ Finset.range 3).filter
      (fun kl ↦ 2 * kl.1 + 3 * kl.2 ≤ 2)) = {(0, 0), (1, 0)} := by decide
  rw [louboutinPolyRat_def (by omega), hs, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [zpow_neg_one]
  have h12 : (C (2 : ℚ) : MvPolynomial (Fin 2) ℚ) * C (1 / 2) = 1 := by
    rw [← C_mul]
    norm_num
  rw [mul_add, mul_neg, ← mul_assoc (C 2), h12, one_mul]
  simp only [map_ofNat]

/-- Explicit value `P₃(X, Y) = -Y³ + 3XY - 3`. -/
theorem louboutinPolyRat_three : louboutinPolyRat 3 = -X 1 ^ 3 + 3 * X 0 * X 1 - 3 := by
  have hs : ((Finset.range 4 ×ˢ Finset.range 4).filter
      (fun kl ↦ 2 * kl.1 + 3 * kl.2 ≤ 3)) = {(0, 0), (1, 0), (0, 1)} := by decide
  rw [louboutinPolyRat_def (by omega), hs, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [zpow_neg_one]
  have h13 : (C (3 : ℚ) : MvPolynomial (Fin 2) ℚ) * C (1 / 3) = 1 := by
    rw [← C_mul]
    norm_num
  rw [mul_add, mul_add, mul_neg, mul_neg, ← mul_assoc (C 3), h13, one_mul]
  simp only [map_ofNat]
  ring

private def louboutinCoeff (d k l : ℕ) : ℚ :=
  if 1 ≤ d ∧ 2 * k + 3 * l ≤ d then
    (d : ℚ) * (-1 : ℚ) ^ ((k : ℤ) - 1) * ((k + l).choose k : ℚ) *
      ((d - k - 2 * l).choose (k + l) : ℚ) / ((d - k - 2 * l : ℕ) : ℚ)
  else 0

private lemma louboutinPolyRat_eq_sum_box {n B : ℕ} (hnB : n ≤ B) :
    louboutinPolyRat n =
      ∑ kl ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1),
        C (louboutinCoeff n kl.1 kl.2) * (X 0 ^ kl.1 * X 1 ^ (n - 2 * kl.1 - 3 * kl.2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [louboutinCoeff]
  rw [louboutinPolyRat_def hn, Finset.mul_sum]
  trans ∑ kl ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun kl ↦ 2 * kl.1 + 3 * kl.2 ≤ n),
    C (louboutinCoeff n kl.1 kl.2) * (X 0 ^ kl.1 * X 1 ^ (n - 2 * kl.1 - 3 * kl.2))
  · refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    simp only [Finset.mem_filter] at hkl
    rw [← mul_assoc, ← map_mul, louboutinCoeff, ite_eq_left ⟨hn, hkl.2⟩]
    congr 2
    ring
  · refine Finset.sum_subset ?_ ?_
    · intro kl hkl
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkl ⊢
      omega
    · intro kl _ hkl
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hkl
      have hnot : ¬ (1 ≤ n ∧ 2 * kl.1 + 3 * kl.2 ≤ n) := by
        rintro ⟨_, h23⟩
        exact hkl ⟨by omega, by omega⟩ h23
      simp [louboutinCoeff, hnot]

private lemma louboutinCoeff_eq_factorial {n k l : ℕ} (hn : 1 ≤ n) (hkl : 2 * k + 3 * l ≤ n) :
    louboutinCoeff n k l =
      (-1 : ℚ) ^ ((k : ℤ) - 1) * (n : ℚ) * ((n - 1 - k - 2 * l).factorial : ℚ) /
        ((k.factorial : ℚ) * (l.factorial : ℚ) * ((n - 2 * k - 3 * l).factorial : ℚ)) := by
  rw [louboutinCoeff, ite_eq_left ⟨hn, hkl⟩]
  have hpos : n - k - 2 * l ≠ 0 := by omega
  have hc1 : ((k + l).choose k : ℚ) * (k.factorial : ℚ) * (l.factorial : ℚ) =
      ((k + l).factorial : ℚ) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    rw [Nat.add_sub_cancel_left] at hch
    exact_mod_cast hch
  have hc2 : ((n - k - 2 * l).choose (k + l) : ℚ) * ((k + l).factorial : ℚ) *
      ((n - 2 * k - 3 * l).factorial : ℚ) = ((n - k - 2 * l).factorial : ℚ) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (n := n - k - 2 * l) (k := k + l) (by omega)
    rw [show n - k - 2 * l - (k + l) = n - 2 * k - 3 * l by omega] at hch
    exact_mod_cast hch
  have hfac : ((n - k - 2 * l).factorial : ℚ) =
      ((n - k - 2 * l : ℕ) : ℚ) * ((n - 1 - k - 2 * l).factorial : ℚ) := by
    have hmul := Nat.mul_factorial_pred hpos
    rw [show n - k - 2 * l - 1 = n - 1 - k - 2 * l by omega] at hmul
    exact_mod_cast hmul.symm
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : ((n - 2 * k - 3 * l).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkl0 : ((k + l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr0 : ((n - k - 2 * l : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
  rw [div_eq_div_iff hr0 (mul_ne_zero (mul_ne_zero hk0 hl0) hm0)]
  calc (n : ℚ) * (-1 : ℚ) ^ ((k : ℤ) - 1) * ((k + l).choose k : ℚ) *
        ((n - k - 2 * l).choose (k + l) : ℚ) *
        ((k.factorial : ℚ) * (l.factorial : ℚ) * ((n - 2 * k - 3 * l).factorial : ℚ))
    _ = (-1 : ℚ) ^ ((k : ℤ) - 1) * (n : ℚ) *
          (((k + l).choose k : ℚ) * (k.factorial : ℚ) * (l.factorial : ℚ)) *
          ((n - k - 2 * l).choose (k + l) : ℚ) * ((n - 2 * k - 3 * l).factorial : ℚ) := by ring
    _ = (-1 : ℚ) ^ ((k : ℤ) - 1) * (n : ℚ) *
          (((n - k - 2 * l).choose (k + l) : ℚ) * ((k + l).factorial : ℚ) *
            ((n - 2 * k - 3 * l).factorial : ℚ)) := by rw [hc1]; ring
    _ = (-1 : ℚ) ^ ((k : ℤ) - 1) * (n : ℚ) * ((n - 1 - k - 2 * l).factorial : ℚ) *
          ((n - k - 2 * l : ℕ) : ℚ) := by rw [hc2, hfac]; ring

private lemma neg_one_zpow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    -((-1 : ℚ) ^ (((k - 1 : ℕ) : ℤ) - 1)) = (-1 : ℚ) ^ ((k : ℤ) - 1) := by
  have heq : ((k - 1 : ℕ) : ℤ) - 1 + 1 = (k : ℤ) - 1 := by omega
  rw [← heq, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_one]; ring

private def louboutinScale (d k l : ℕ) : ℚ :=
  (-1 : ℚ) ^ ((k : ℤ) - 1) * ((d + 1 - k - 2 * l).factorial : ℚ) /
    ((k.factorial : ℚ) * (l.factorial : ℚ) * ((d + 3 - 2 * k - 3 * l).factorial : ℚ))

private lemma louboutinCoeff_add_three_eq {d k l : ℕ} (hd : 1 ≤ d) (hkl : 2 * k + 3 * l ≤ d + 3) :
    louboutinCoeff (d + 3) k l =
      louboutinScale d k l * ((d : ℚ) + 3) * ((d : ℚ) + 2 - (k : ℚ) - 2 * (l : ℚ)) := by
  rw [louboutinCoeff_eq_factorial (by omega) hkl, louboutinScale]
  have hfa : ((d + 3 - 1 - k - 2 * l).factorial : ℚ) =
      ((d + 2 - k - 2 * l : ℕ) : ℚ) * ((d + 1 - k - 2 * l).factorial : ℚ) := by
    rw [show d + 3 - 1 - k - 2 * l = d + 2 - k - 2 * l by omega]
    have hmul := Nat.mul_factorial_pred (by omega : d + 2 - k - 2 * l ≠ 0)
    rw [show d + 2 - k - 2 * l - 1 = d + 1 - k - 2 * l by omega] at hmul
    exact_mod_cast hmul.symm
  have hsub : ((d + 2 - k - 2 * l : ℕ) : ℚ) = (d : ℚ) + 2 - (k : ℚ) - 2 * (l : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hfa, hsub]; push_cast; ring

private lemma louboutinCoeff_add_two_eq {d k l : ℕ} (hd : 1 ≤ d) (hkl : 2 * k + 3 * l ≤ d + 3) :
    louboutinCoeff (d + 2) k l =
      louboutinScale d k l * ((d : ℚ) + 2) * ((d : ℚ) + 3 - 2 * (k : ℚ) - 3 * (l : ℚ)) := by
  by_cases hlt : 2 * k + 3 * l ≤ d + 2
  · rw [louboutinCoeff_eq_factorial (by omega) hlt, louboutinScale]
    have hmpos : d + 3 - 2 * k - 3 * l ≠ 0 := by omega
    have hfm : ((d + 3 - 2 * k - 3 * l).factorial : ℚ) =
        ((d + 3 - 2 * k - 3 * l : ℕ) : ℚ) * ((d + 2 - 2 * k - 3 * l).factorial : ℚ) := by
      have hmul := Nat.mul_factorial_pred hmpos
      rw [show d + 3 - 2 * k - 3 * l - 1 = d + 2 - 2 * k - 3 * l by omega] at hmul
      exact_mod_cast hmul.symm
    have hsub : ((d + 3 - 2 * k - 3 * l : ℕ) : ℚ) =
        (d : ℚ) + 3 - 2 * (k : ℚ) - 3 * (l : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmp0 : ((d + 2 - 2 * k - 3 * l).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmq0 : (d : ℚ) + 3 - 2 * (k : ℚ) - 3 * (l : ℚ) ≠ 0 := by
      rw [← hsub]; exact Nat.cast_ne_zero.mpr hmpos
    rw [show d + 2 - 1 - k - 2 * l = d + 1 - k - 2 * l by omega, hfm, hsub]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hk0 hl0) hmp0)
        (mul_ne_zero (mul_ne_zero hk0 hl0) (mul_ne_zero hmq0 hmp0))]
    ring
  · have h0 : louboutinCoeff (d + 2) k l = 0 := by rw [louboutinCoeff, ite_eq_right (by omega)]
    have hrhs : (d : ℚ) + 3 - 2 * (k : ℚ) - 3 * (l : ℚ) = 0 := by
      have hq : 2 * (k : ℚ) + 3 * (l : ℚ) = (d : ℚ) + 3 := by
        exact_mod_cast (by omega : 2 * k + 3 * l = d + 3)
      linarith
    rw [h0, hrhs, mul_zero]

private lemma louboutinCoeff_add_one_sub_eq {d k l : ℕ} (hd : 1 ≤ d)
    (hkl : 2 * k + 3 * l ≤ d + 3) :
    (if k = 0 then 0 else -louboutinCoeff (d + 1) (k - 1) l) =
      louboutinScale d k l * ((d : ℚ) + 1) * (k : ℚ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
    rw [ite_eq_right hk_ne, louboutinCoeff_eq_factorial (by omega) (by omega), louboutinScale]
    have hfk : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred hk_ne).symm
    have hsgn : (-1 : ℚ) ^ (((k - 1 : ℕ) : ℤ) - 1) = -((-1 : ℚ) ^ ((k : ℤ) - 1)) := by
      rw [← neg_one_zpow_sub_one hk, neg_neg]
    have hkp0 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm0 : ((d + 3 - 2 * k - 3 * l).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkq0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
    rw [show d + 1 - 1 - (k - 1) - 2 * l = d + 1 - k - 2 * l by omega,
      show d + 1 - 2 * (k - 1) - 3 * l = d + 3 - 2 * k - 3 * l by omega,
      ← neg_div, ← neg_mul, ← neg_mul, hsgn, hfk]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hkp0 hl0) hm0)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hkq0 hkp0) hl0) hm0)]
    ring

private lemma louboutinCoeff_sub_eq {d k l : ℕ} (hd : 1 ≤ d) (hkl : 2 * k + 3 * l ≤ d + 3) :
    (if l = 0 then 0 else louboutinCoeff d k (l - 1)) =
      louboutinScale d k l * (d : ℚ) * (l : ℚ) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have hl_ne : l ≠ 0 := Nat.ne_of_gt hl
    rw [ite_eq_right hl_ne, louboutinCoeff_eq_factorial hd (by omega), louboutinScale]
    have hfl : (l.factorial : ℚ) = (l : ℚ) * ((l - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred hl_ne).symm
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlp0 : ((l - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm0 : ((d + 3 - 2 * k - 3 * l).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlq0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl_ne
    rw [show d - 1 - k - 2 * (l - 1) = d + 1 - k - 2 * l by omega,
      show d - 2 * k - 3 * (l - 1) = d + 3 - 2 * k - 3 * l by omega, hfl,
      div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hk0 hlp0) hm0)
        (mul_ne_zero (mul_ne_zero hk0 (mul_ne_zero hlq0 hlp0)) hm0)]
    ring

private lemma louboutinCoeff_recurrence {d : ℕ} (hd : 1 ≤ d) (k l : ℕ) :
    louboutinCoeff (d + 3) k l =
      louboutinCoeff (d + 2) k l +
        (if k = 0 then 0 else -louboutinCoeff (d + 1) (k - 1) l) +
        (if l = 0 then 0 else louboutinCoeff d k (l - 1)) := by
  by_cases hbound : 2 * k + 3 * l ≤ d + 3
  · rw [louboutinCoeff_add_three_eq hd hbound, louboutinCoeff_add_two_eq hd hbound,
      louboutinCoeff_add_one_sub_eq hd hbound, louboutinCoeff_sub_eq hd hbound]
    rcases Nat.eq_zero_or_pos k with rfl | _hk <;> rcases Nat.eq_zero_or_pos l with rfl | _hl
    · simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero]; ring
    · simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero]; ring
    · simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]; ring
    · ring
  · have h1 : louboutinCoeff (d + 3) k l = 0 := by rw [louboutinCoeff, ite_eq_right (by omega)]
    have h2 : louboutinCoeff (d + 2) k l = 0 := by rw [louboutinCoeff, ite_eq_right (by omega)]
    have h3 : (if k = 0 then (0 : ℚ) else -louboutinCoeff (d + 1) (k - 1) l) = 0 := by
      split_ifs with hk <;> [rfl; (rw [louboutinCoeff, ite_eq_right (by omega), neg_zero])]
    have h4 : (if l = 0 then (0 : ℚ) else louboutinCoeff d k (l - 1)) = 0 := by
      split_ifs with hl <;> [rfl; (rw [louboutinCoeff, ite_eq_right (by omega)])]
    rw [h1, h2, h3, h4, add_zero, add_zero]

/-- Recurrence relation `P_{d+3}(X, Y) = Y P_{d+2}(X, Y) - X P_{d+1}(X, Y) + P_d(X, Y)` for
`d ≥ 1`. -/
theorem louboutinPolyRat_add_three {d : ℕ} (hd : 1 ≤ d) :
    louboutinPolyRat (d + 3) =
      X 1 * louboutinPolyRat (d + 2) - X 0 * louboutinPolyRat (d + 1) + louboutinPolyRat d := by
  let D := d + 3
  have hLHS : louboutinPolyRat D =
      ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
        C (louboutinCoeff D k l) * (X 0 ^ k * X 1 ^ (D - 2 * k - 3 * l)) := by
    rw [louboutinPolyRat_eq_sum_box (le_refl D), Finset.sum_product]
  have h1 : X 1 * louboutinPolyRat (d + 2) =
      ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
        C (louboutinCoeff (d + 2) k l) * (X 0 ^ k * X 1 ^ (D - 2 * k - 3 * l)) := by
    rw [louboutinPolyRat_eq_sum_box (show d + 2 ≤ D by omega), Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h23 : 2 * k + 3 * l ≤ d + 2
    · rw [← show d + 2 - 2 * k - 3 * l + 1 = D - 2 * k - 3 * l by omega, pow_succ]; ring
    · have h0 : louboutinCoeff (d + 2) k l = 0 := by rw [louboutinCoeff, ite_eq_right (by omega)]
      simp [h0]
  have h2 : -X 0 * louboutinPolyRat (d + 1) =
      ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
        C (if k = 0 then 0 else -louboutinCoeff (d + 1) (k - 1) l) *
          (X 0 ^ k * X 1 ^ (D - 2 * k - 3 * l)) := by
    rw [louboutinPolyRat_eq_sum_box (show d + 1 ≤ D by omega), Finset.sum_product]
    dsimp only; rw [Finset.mul_sum, Finset.sum_range_succ]
    have hD : (-X 0 : MvPolynomial (Fin 2) ℚ) * ∑ l ∈ Finset.range (D + 1),
        C (louboutinCoeff (d + 1) D l) * (X 0 ^ D * X 1 ^ (d + 1 - 2 * D - 3 * l)) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have h0 : louboutinCoeff (d + 1) D l = 0 := by rw [louboutinCoeff, ite_eq_right (by omega)]
      simp [h0]
    rw [hD, add_zero]; symm; rw [Finset.sum_range_succ']
    simp only [↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_one_sub_one,
      map_neg]
    rw [show d + 1 - 2 * k - 3 * l = D - 2 * (k + 1) - 3 * l by omega, pow_succ]; ring
  have h3 : louboutinPolyRat d =
      ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
        C (if l = 0 then 0 else louboutinCoeff d k (l - 1)) *
          (X 0 ^ k * X 1 ^ (D - 2 * k - 3 * l)) := by
    rw [louboutinPolyRat_eq_sum_box (show d ≤ D by omega), Finset.sum_product]
    dsimp only
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_range_succ]
    have hD0 : louboutinCoeff d k D = 0 := by rw [louboutinCoeff, ite_eq_right (by omega)]
    simp only [hD0, map_zero, zero_mul, add_zero]; symm; rw [Finset.sum_range_succ']
    simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_one_sub_one]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show d - 2 * k - 3 * l = D - 2 * k - 3 * (l + 1) by omega]
  rw [show X 1 * louboutinPolyRat (d + 2) - X 0 * louboutinPolyRat (d + 1) +
      louboutinPolyRat d =
      X 1 * louboutinPolyRat (d + 2) + (-X 0 * louboutinPolyRat (d + 1)) +
      louboutinPolyRat d by ring, hLHS, h1, h2, h3]
  simp only [← Finset.sum_add_distrib, ← add_mul, ← map_add]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [louboutinCoeff_recurrence hd k l]

/-- Explicit value `P₄(X, Y) = -Y⁴ + 4XY² - 2X² - 4Y`. -/
theorem louboutinPolyRat_four :
    louboutinPolyRat 4 = -X 1 ^ 4 + 4 * X 0 * X 1 ^ 2 - 2 * X 0 ^ 2 - 4 * X 1 := by
  rw [louboutinPolyRat_add_three (by omega), louboutinPolyRat_three, louboutinPolyRat_two,
    louboutinPolyRat_one]
  ring

/-- The integer Louboutin polynomial `-f_d(Y, X, 1) ∈ ℤ[X, Y]`, defined from `newtonPoly d` by
substituting `σ₁ ↦ Y = X 1`, `σ₂ ↦ X = X 0`, `σ₃ ↦ 1` and negating. -/
def louboutinPoly (d : ℕ) : MvPolynomial (Fin 2) ℤ :=
  -bind₁ ![X 1, X 0, 1] (newtonPoly d)

/-- Unfolding formula for `louboutinPoly d`. -/
theorem louboutinPoly_def (d : ℕ) :
    louboutinPoly d = -bind₁ ![X 1, X 0, 1] (newtonPoly d) := by rw [louboutinPoly]

@[simp] theorem louboutinPoly_zero : louboutinPoly 0 = -3 := by
  rw [louboutinPoly_def, newtonPoly_zero, map_ofNat]

/-- Explicit value `louboutinPoly 1 = -Y`. -/
theorem louboutinPoly_one : louboutinPoly 1 = -X 1 := by simp [louboutinPoly_def]

/-- Explicit value `louboutinPoly 2 = -Y² + 2X`. -/
theorem louboutinPoly_two : louboutinPoly 2 = -X 1 ^ 2 + 2 * X 0 := by
  simp only [louboutinPoly_def, newtonPoly_two, map_sub, map_pow, map_mul, map_ofNat,
    bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Explicit value `louboutinPoly 3 = -Y³ + 3XY - 3`. -/
theorem louboutinPoly_three : louboutinPoly 3 = -X 1 ^ 3 + 3 * X 0 * X 1 - 3 := by
  simp only [louboutinPoly_def, newtonPoly_three, map_add, map_sub, map_pow, map_mul, map_ofNat,
    bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Explicit value `louboutinPoly 4 = -Y⁴ + 4XY² - 2X² - 4Y`. -/
theorem louboutinPoly_four :
    louboutinPoly 4 = -X 1 ^ 4 + 4 * X 0 * X 1 ^ 2 - 2 * X 0 ^ 2 - 4 * X 1 := by
  simp only [louboutinPoly_def, newtonPoly_four, map_add, map_sub, map_pow, map_mul, map_ofNat,
    bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Recurrence relation
`louboutinPoly (d + 3) = Y * louboutinPoly (d + 2) - X * louboutinPoly (d + 1) + louboutinPoly d`.
-/
theorem louboutinPoly_add_three (d : ℕ) :
    louboutinPoly (d + 3) =
      X 1 * louboutinPoly (d + 2) - X 0 * louboutinPoly (d + 1) + louboutinPoly d := by
  simp only [louboutinPoly_def, newtonPoly_add_three, map_add, map_sub, map_mul, bind₁_X_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- For every `d ≥ 1`, the binomial double-sum polynomial `louboutinPolyRat d` equals the cast
integer polynomial `louboutinPoly d`. -/
theorem louboutinPolyRat_eq_map_louboutinPoly (d : ℕ) (hd : 1 ≤ d) :
    louboutinPolyRat d = map (Int.castRingHom ℚ) (louboutinPoly d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => omega
    | 1 => simp [louboutinPolyRat_one, louboutinPoly_one]
    | 2 => simp [louboutinPolyRat_two, louboutinPoly_two]
    | 3 => simp [louboutinPolyRat_three, louboutinPoly_three]
    | n + 4 =>
      rw [louboutinPolyRat_add_three (by omega), louboutinPoly_add_three (n + 1), map_add, map_sub,
        map_mul, map_mul, map_X, map_X, ih (n + 3) (by omega) (by omega),
        ih (n + 2) (by omega) (by omega), ih (n + 1) (by omega) (by omega)]

/-- Evaluating `louboutinPolyRat d` over any commutative `ℚ`-algebra agrees with evaluating
`louboutinPoly d` when `d ≥ 1`. -/
theorem aeval_louboutinPolyRat_eq_aeval_louboutinPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (v : Fin 2 → R) {d : ℕ} (hd : 1 ≤ d) :
    aeval v (louboutinPolyRat d) = aeval v (louboutinPoly d) := by
  rw [louboutinPolyRat_eq_map_louboutinPoly d hd, aeval_def, eval₂_map, aeval_def]
  congr 1; exact RingHom.ext_int _ _

end LouboutinPoly

section CorollaryOne

/-- Evaluation of `louboutinPoly d` (`d ≥ 1`) at elementary symmetric sums of three units with
unit product `x₁ * x₂ * x₃ = 1` gives `-(x₁⁻¹ ^ d + x₂⁻¹ ^ d + x₃⁻¹ ^ d)`. -/
theorem aeval_louboutinPoly_eq_neg_sum_inv_pow {R : Type*} [CommRing R]
    {x₁ x₂ x₃ : Rˣ} (hprod : x₁ * x₂ * x₃ = 1) {d : ℕ} (hd : 1 ≤ d) :
    -(((x₁⁻¹ : Rˣ) : R) ^ d + ((x₂⁻¹ : Rˣ) : R) ^ d + ((x₃⁻¹ : Rˣ) : R) ^ d) =
      aeval ![(x₁ : R) + x₂ + x₃, ((x₁⁻¹ : Rˣ) : R) + ((x₂⁻¹ : Rˣ) : R) + ((x₃⁻¹ : Rˣ) : R)]
        (louboutinPoly d) := by
  have hinv_pair {u v w : Rˣ} (huvw : u * v * w = 1) :
      ((u⁻¹ : Rˣ) : R) * ((v⁻¹ : Rˣ) : R) = w := by
    have hu : u⁻¹ * v⁻¹ = w := by
      calc u⁻¹ * v⁻¹ = u⁻¹ * v⁻¹ * (u * v * w) := by rw [huvw, mul_one]
        _ = (u⁻¹ * u) * (v⁻¹ * v) * w := by ac_rfl
        _ = w := by simp
    simpa using congrArg (Units.val : Rˣ → R) hu
  have h12 := hinv_pair hprod
  have h13 : ((x₁⁻¹ : Rˣ) : R) * ((x₃⁻¹ : Rˣ) : R) = x₂ := hinv_pair (by rw [← hprod]; ac_rfl)
  have h23 : ((x₂⁻¹ : Rˣ) : R) * ((x₃⁻¹ : Rˣ) : R) = x₁ := hinv_pair (by rw [← hprod]; ac_rfl)
  have hinvs : ((x₁⁻¹ : Rˣ) : R) * ((x₂⁻¹ : Rˣ) : R) * ((x₃⁻¹ : Rˣ) : R) = 1 := by
    rw [h12, mul_comm (x₃ : R) ((x₃⁻¹ : Rˣ) : R), Units.inv_mul]
  let y : Fin 3 → R := ![((x₁⁻¹ : Rˣ) : R), ((x₂⁻¹ : Rˣ) : R), ((x₃⁻¹ : Rˣ) : R)]
  let φ : MvPolynomial (Fin 3) R →+* R := (aeval y : MvPolynomial (Fin 3) R →ₐ[R] R)
  have hp : φ (psum (Fin 3) R d) =
      φ (aeval ![esymm (Fin 3) R 1, esymm (Fin 3) R 2, esymm (Fin 3) R 3] (newtonPoly d)) :=
    congrArg φ (psum_three_eq_aeval_newtonPoly (R := R) d hd)
  have hpsum : φ (psum (Fin 3) R d) =
      ((x₁⁻¹ : Rˣ) : R) ^ d + ((x₂⁻¹ : Rˣ) : R) ^ d + ((x₃⁻¹ : Rˣ) : R) ^ d := by
    simp [φ, psum, Fin.sum_univ_three, y]
  have he : (fun i : Fin 3 ↦
      φ (![esymm (Fin 3) R 1, esymm (Fin 3) R 2, esymm (Fin 3) R 3] i)) =
      ![((x₁⁻¹ : Rˣ) : R) + ((x₂⁻¹ : Rˣ) : R) + ((x₃⁻¹ : Rˣ) : R),
        (x₁ : R) + x₂ + x₃, 1] := by
    funext i
    match i with
    | 0 => simp [φ, y, Fin.sum_univ_three]
    | 1 =>
      simp only [φ, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
        esymm_fin_three_two, RingHom.coe_coe, map_add, map_mul, aeval_X, y]
      rw [h12, h13, h23]; ring
    | 2 =>
      simp only [φ, Matrix.cons_val, esymm_fin_three_three, RingHom.coe_coe, map_mul, aeval_X, y,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hinvs
  rw [hpsum, map_aeval] at hp
  have hring : (φ.comp (algebraMap ℤ (MvPolynomial (Fin 3) R))) = algebraMap ℤ R :=
    RingHom.ext_int _ _
  rw [hring, ← aeval_eq_eval₂Hom, he] at hp
  rw [louboutinPoly_def, map_neg, aeval_bind₁]
  have hcomp :
      (fun i : Fin 3 ↦
        aeval ![(x₁ : R) + x₂ + x₃, ((x₁⁻¹ : Rˣ) : R) + ((x₂⁻¹ : Rˣ) : R) + ((x₃⁻¹ : Rˣ) : R)]
          (![(X 1 : MvPolynomial (Fin 2) ℤ), X 0, 1] i)) =
        ![((x₁⁻¹ : Rˣ) : R) + ((x₂⁻¹ : Rˣ) : R) + ((x₃⁻¹ : Rˣ) : R),
          (x₁ : R) + x₂ + x₃, 1] := by
    funext i; match i with | 0 | 1 | 2 => simp
  rw [hcomp, ← hp]

/-- Field version of `aeval_louboutinPoly_eq_neg_sum_inv_pow` for nonzero elements with product
`x₁ * x₂ * x₃ = 1`. -/
theorem aeval_louboutinPoly_eq_neg_sum_inv_pow_field {F : Type*} [Field F]
    {x₁ x₂ x₃ : F} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hprod : x₁ * x₂ * x₃ = 1) {d : ℕ} (hd : 1 ≤ d) :
    -(x₁⁻¹ ^ d + x₂⁻¹ ^ d + x₃⁻¹ ^ d) =
      aeval ![x₁ + x₂ + x₃, x₁⁻¹ + x₂⁻¹ + x₃⁻¹] (louboutinPoly d) := by
  have hu : Units.mk0 x₁ hx₁ * Units.mk0 x₂ hx₂ * Units.mk0 x₃ hx₃ = 1 :=
    Units.ext (by simpa using hprod)
  simpa using aeval_louboutinPoly_eq_neg_sum_inv_pow hu hd

/-- Signed-product generalization of `aeval_louboutinPoly_eq_neg_sum_inv_pow` for units with
`x₁ * x₂ * x₃ = σ` and `σ ^ 2 = 1`: inverse powers. -/
theorem mul_aeval_louboutinPoly_eq_neg_sum_inv_pow {R : Type*} [CommRing R]
    {x₁ x₂ x₃ σ : Rˣ} (hσ : σ ^ 2 = 1) (hprod : x₁ * x₂ * x₃ = σ) {d : ℕ} (hd : 1 ≤ d) :
    -(((x₁⁻¹ : Rˣ) : R) ^ d + ((x₂⁻¹ : Rˣ) : R) ^ d + ((x₃⁻¹ : Rˣ) : R) ^ d) =
      (σ : R) ^ d *
        aeval ![(σ : R) * (x₁ + x₂ + x₃),
          (σ : R) * (((x₁⁻¹ : Rˣ) : R) + ((x₂⁻¹ : Rˣ) : R) + ((x₃⁻¹ : Rˣ) : R))]
          (louboutinPoly d) := by
  have hσ_inv : σ⁻¹ = σ := by calc σ⁻¹ = σ⁻¹ * σ ^ 2 := by rw [hσ, mul_one]
    _ = σ := by simp [sq]
  have hσ_val_sq : (σ : R) ^ 2 = 1 := by simpa using congrArg (Units.val : Rˣ → R) hσ
  have hy : (σ * x₁) * (σ * x₂) * (σ * x₃) = 1 := by
    calc (σ * x₁) * (σ * x₂) * (σ * x₃) = σ ^ 2 * (σ * (x₁ * x₂ * x₃)) := by rw [sq]; ac_rfl
      _ = 1 := by rw [hσ, hprod, one_mul, ← sq, hσ]
  have heval := aeval_louboutinPoly_eq_neg_sum_inv_pow hy hd
  have hinv_y (x : Rˣ) : (((σ * x)⁻¹ : Rˣ) : R) = (σ : R) * ((x⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, Units.val_mul, hσ_inv, mul_comm (x⁻¹ : Rˣ).val (σ : R)]
  have harg1 : ((σ * x₁ : Rˣ) : R) + (σ * x₂ : Rˣ) + (σ * x₃ : Rˣ) =
      (σ : R) * (x₁ + x₂ + x₃) := by simp only [Units.val_mul]; ring
  have harg2 : (((σ * x₁)⁻¹ : Rˣ) : R) + (((σ * x₂)⁻¹ : Rˣ) : R) + (((σ * x₃)⁻¹ : Rˣ) : R) =
      (σ : R) * (((x₁⁻¹ : Rˣ) : R) + ((x₂⁻¹ : Rˣ) : R) + ((x₃⁻¹ : Rˣ) : R)) := by
    rw [hinv_y, hinv_y, hinv_y]; ring
  rw [harg1, harg2, hinv_y, hinv_y, hinv_y] at heval
  have hlhs : -(((σ : R) * ((x₁⁻¹ : Rˣ) : R)) ^ d + ((σ : R) * ((x₂⁻¹ : Rˣ) : R)) ^ d +
      ((σ : R) * ((x₃⁻¹ : Rˣ) : R)) ^ d) =
      (σ : R) ^ d * -(((x₁⁻¹ : Rˣ) : R) ^ d + ((x₂⁻¹ : Rˣ) : R) ^ d +
        ((x₃⁻¹ : Rˣ) : R) ^ d) := by rw [mul_pow, mul_pow, mul_pow]; ring
  rw [hlhs] at heval
  have hpow2 : (σ : R) ^ d * (σ : R) ^ d = 1 := by rw [← mul_pow, ← sq, hσ_val_sq, one_pow]
  calc -(((x₁⁻¹ : Rˣ) : R) ^ d + ((x₂⁻¹ : Rˣ) : R) ^ d + ((x₃⁻¹ : Rˣ) : R) ^ d)
    _ = (σ : R) ^ d * ((σ : R) ^ d *
        -(((x₁⁻¹ : Rˣ) : R) ^ d + ((x₂⁻¹ : Rˣ) : R) ^ d + ((x₃⁻¹ : Rˣ) : R) ^ d)) := by
      rw [← mul_assoc, hpow2, one_mul]
    _ = (σ : R) ^ d *
        aeval ![(σ : R) * (x₁ + x₂ + x₃),
          (σ : R) * (((x₁⁻¹ : Rˣ) : R) + ((x₂⁻¹ : Rˣ) : R) + ((x₃⁻¹ : Rˣ) : R))]
          (louboutinPoly d) := by rw [heval]

/-- Signed-product generalization of `aeval_louboutinPoly_eq_neg_sum_inv_pow` for units with
`x₁ * x₂ * x₃ = σ` and `σ ^ 2 = 1`: direct powers. -/
theorem mul_aeval_louboutinPoly_eq_neg_sum_pow {R : Type*} [CommRing R]
    {x₁ x₂ x₃ σ : Rˣ} (hσ : σ ^ 2 = 1) (hprod : x₁ * x₂ * x₃ = σ) {d : ℕ} (hd : 1 ≤ d) :
    -((x₁ : R) ^ d + (x₂ : R) ^ d + (x₃ : R) ^ d) =
      (σ : R) ^ d *
        aeval ![(σ : R) * (((x₁⁻¹ : Rˣ) : R) + ((x₂⁻¹ : Rˣ) : R) + ((x₃⁻¹ : Rˣ) : R)),
          (σ : R) * (x₁ + x₂ + x₃)] (louboutinPoly d) := by
  have hσ_inv : σ⁻¹ = σ := by calc σ⁻¹ = σ⁻¹ * σ ^ 2 := by rw [hσ, mul_one]
    _ = σ := by simp [sq]
  have hinv_prod : x₁⁻¹ * x₂⁻¹ * x₃⁻¹ = σ := by
    calc x₁⁻¹ * x₂⁻¹ * x₃⁻¹ = (x₃ * x₂ * x₁)⁻¹ := by simp [mul_assoc]
      _ = (x₁ * x₂ * x₃)⁻¹ := by congr 1; ac_rfl
      _ = σ := by rw [hprod, hσ_inv]
  simpa only [inv_inv] using mul_aeval_louboutinPoly_eq_neg_sum_inv_pow hσ hinv_prod hd

end CorollaryOne

section ConjectureOne

/-- The Laurent polynomial `S_{a,b}(T) = T^{-a} + T^{-b} + T^{a+b} ∈ ℚ[T;T⁻¹]`. -/
def laurentS (a b : ℤ) : ℚ[T;T⁻¹] :=
  LaurentPolynomial.T (-a) + LaurentPolynomial.T (-b) + LaurentPolynomial.T (a + b)

/-- Unfolding formula for `laurentS a b`. -/
theorem laurentS_def (a b : ℤ) :
    laurentS a b =
      LaurentPolynomial.T (-a) + LaurentPolynomial.T (-b) + LaurentPolynomial.T (a + b) := by
  rw [laurentS]

/-- The Laurent polynomial `T^{-a} - (-1)^{a+b} T^{-b} + T^{a+b} ∈ ℚ[T;T⁻¹]` with the literal
sign from the printed conjecture statement. -/
def laurentROrig (a b : ℤ) : ℚ[T;T⁻¹] :=
  LaurentPolynomial.T (-a) -
    LaurentPolynomial.C ((-1 : ℚ) ^ (a + b)) * LaurentPolynomial.T (-b) +
    LaurentPolynomial.T (a + b)

/-- Unfolding formula for `laurentROrig a b`. -/
theorem laurentROrig_def (a b : ℤ) :
    laurentROrig a b =
      LaurentPolynomial.T (-a) -
        LaurentPolynomial.C ((-1 : ℚ) ^ (a + b)) * LaurentPolynomial.T (-b) +
        LaurentPolynomial.T (a + b) := by
  rw [laurentROrig]

/-- The corrected Laurent polynomial
`R_{a,b}(T) = T^{-a} + (-1)^{a+b} T^{-b} + T^{a+b} ∈ ℚ[T;T⁻¹]`. -/
def laurentR (a b : ℤ) : ℚ[T;T⁻¹] :=
  LaurentPolynomial.T (-a) +
    LaurentPolynomial.C ((-1 : ℚ) ^ (a + b)) * LaurentPolynomial.T (-b) +
    LaurentPolynomial.T (a + b)

/-- Unfolding formula for `laurentR a b`. -/
theorem laurentR_def (a b : ℤ) :
    laurentR a b =
      LaurentPolynomial.T (-a) +
        LaurentPolynomial.C ((-1 : ℚ) ^ (a + b)) * LaurentPolynomial.T (-b) +
        LaurentPolynomial.T (a + b) := by
  rw [laurentR]

/-- Substitution `T ↦ T^{-d}` as a `ℚ`-algebra endomorphism of `ℚ[T;T⁻¹]`, sending `f(T)` to
`f(1 / T^d)`. -/
def substInvPow (d : ℕ) : ℚ[T;T⁻¹] →ₐ[ℚ] ℚ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.mulRight (-(d : ℤ)))

@[simp] theorem substInvPow_C (d : ℕ) (q : ℚ) :
    substInvPow d (LaurentPolynomial.C q) = LaurentPolynomial.C q := by
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]

@[simp] theorem substInvPow_T (d : ℕ) (n : ℤ) :
    substInvPow d (LaurentPolynomial.T n) = LaurentPolynomial.T (-(n * d)) := by
  rw [substInvPow, LaurentPolynomial.mapDomainAlgHom_mulRight_T, mul_neg]

/-- Substituting `T ↦ T⁻¹` agrees with `LaurentPolynomial.invert`. -/
theorem substInvPow_one_eq_invert (f : ℚ[T;T⁻¹]) :
    substInvPow 1 f = LaurentPolynomial.invert f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n r => simp

private lemma aeval_int_eq_eval₂ {R : Type*} [CommRing R] [Algebra ℤ R]
    (v : Fin 2 → R) (p : MvPolynomial (Fin 2) ℤ) :
    aeval v p = eval₂ (Int.castRingHom R) v p := by
  rw [aeval_def]; congr 1; exact RingHom.ext_int _ _

private lemma substInvPow_laurentS (a b : ℤ) (m : ℕ) :
    substInvPow m (laurentS a b) =
      LaurentPolynomial.T (a * m) + LaurentPolynomial.T (b * m) +
        LaurentPolynomial.T (-(a + b) * m) := by
  rw [laurentS_def, map_add, map_add, substInvPow_T, substInvPow_T, substInvPow_T]
  simp [neg_mul]; ring_nf

private lemma laurentR_of_even_odd {a b : ℤ} (ha : Even a) (hb : Odd b) :
    laurentR a b =
      LaurentPolynomial.T (-a) - LaurentPolynomial.T (-b) + LaurentPolynomial.T (a + b) := by
  rw [laurentR_def, (ha.add_odd hb).neg_one_zpow, map_neg, map_one]; ring

private lemma substInvPow_laurentR_of_even_odd {a b : ℤ} (ha : Even a) (hb : Odd b) (m : ℕ) :
    substInvPow m (laurentR a b) =
      LaurentPolynomial.T (a * m) - LaurentPolynomial.T (b * m) +
        LaurentPolynomial.T (-(a + b) * m) := by
  rw [laurentR_of_even_odd ha hb, map_add, map_sub, substInvPow_T, substInvPow_T, substInvPow_T]
  simp [neg_mul]; ring_nf

private lemma unit_T_inv_val (k : ℤ) :
    (((LaurentPolynomial.isUnit_T (R := ℚ) k).unit⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) =
      LaurentPolynomial.T (-k) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [IsUnit.unit_spec, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

private lemma neg_unit_T_inv_val (k : ℤ) :
    (((-(LaurentPolynomial.isUnit_T (R := ℚ) k).unit)⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) =
      -LaurentPolynomial.T (-k) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [Units.val_neg, IsUnit.unit_spec, neg_mul_neg, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero]

/-- First part of the Laurent polynomial identity: for nonzero `a, b, a + b` and
`d ∈ {a, b, a + b}`, `P_{|d|}(S_{a,b}(T), S_{a,b}(1/T)) = -S_{a,b}(1/T^{|d|})`
(integer-polynomial form). -/
theorem aeval_louboutinPoly_laurentS {a b d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0)
    (hd : d = a ∨ d = b ∨ d = a + b) :
    aeval ![laurentS a b, substInvPow 1 (laurentS a b)] (louboutinPoly d.natAbs) =
      -substInvPow d.natAbs (laurentS a b) := by
  have hd_pos : 1 ≤ d.natAbs := by rcases hd with rfl | rfl | rfl <;> omega
  let x₁ : ℚ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℚ) (-a)).unit
  let x₂ : ℚ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℚ) (-b)).unit
  let x₃ : ℚ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℚ) (a + b)).unit
  have hx1_inv : ((x₁⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = LaurentPolynomial.T a := by
    simpa [x₁] using unit_T_inv_val (-a)
  have hx2_inv : ((x₂⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = LaurentPolynomial.T b := by
    simpa [x₂] using unit_T_inv_val (-b)
  have hx3_inv : ((x₃⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = LaurentPolynomial.T (-(a + b)) :=
    unit_T_inv_val (a + b)
  have hprod : x₁ * x₂ * x₃ = 1 := Units.ext <| by
    simp only [x₁, x₂, x₃, Units.val_mul, IsUnit.unit_spec, ← LaurentPolynomial.T_add,
      Units.val_one]
    rw [show -a + -b + (a + b) = 0 by ring, LaurentPolynomial.T_zero]
  have hcor := aeval_louboutinPoly_eq_neg_sum_inv_pow hprod hd_pos
  have harg1 : (x₁ : ℚ[T;T⁻¹]) + x₂ + x₃ = laurentS a b := by simp [x₁, x₂, x₃, laurentS_def]
  have harg2 : ((x₁⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) + ((x₂⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) +
      ((x₃⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = substInvPow 1 (laurentS a b) := by
    rw [hx1_inv, hx2_inv, hx3_inv, substInvPow_laurentS]; simp
  have hlhs : -(((x₁⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ d.natAbs +
      ((x₂⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ d.natAbs +
      ((x₃⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ d.natAbs) = -substInvPow d.natAbs (laurentS a b) := by
    rw [hx1_inv, hx2_inv, hx3_inv, substInvPow_laurentS,
      LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
    simp only [mul_comm (d.natAbs : ℤ), neg_mul]
  rw [harg1, harg2, hlhs, aeval_int_eq_eval₂] at hcor
  rw [aeval_int_eq_eval₂, ← hcor]

/-- First part of the Laurent polynomial identity in terms of `louboutinPolyRat`. -/
theorem aeval_louboutinPolyRat_laurentS {a b d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0)
    (hd : d = a ∨ d = b ∨ d = a + b) :
    aeval ![laurentS a b, substInvPow 1 (laurentS a b)] (louboutinPolyRat d.natAbs) =
      -substInvPow d.natAbs (laurentS a b) := by
  have hd_pos : 1 ≤ d.natAbs := by rcases hd with rfl | rfl | rfl <;> omega
  rw [aeval_louboutinPolyRat_eq_aeval_louboutinPoly _ hd_pos]
  exact aeval_louboutinPoly_laurentS ha hb hc hd

/-- Counterexample showing that the literal sign in `laurentROrig` violates the signed Laurent
polynomial identity at `a = 2, b = 1, d = 2`. -/
theorem not_aeval_louboutinPoly_laurentROrig :
    aeval ![-(laurentROrig 2 1), -(substInvPow 1 (laurentROrig 2 1))] (louboutinPoly 2) ≠
      -substInvPow 2 (laurentS 2 1) := by
  intro h
  have hc := congrArg (fun p : ℚ[T;T⁻¹] ↦ p.coeff 3) h
  have hR : laurentROrig 2 1 =
      LaurentPolynomial.T (-2) + LaurentPolynomial.T (-1) + LaurentPolynomial.T 3 := by
    rw [laurentROrig_def]; norm_num
  have hR1 : substInvPow 1 (laurentROrig 2 1) =
      LaurentPolynomial.T 2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-3) := by
    rw [hR, map_add, map_add, substInvPow_T, substInvPow_T, substInvPow_T]; norm_num
  have hS2 : substInvPow 2 (laurentS 2 1) =
      LaurentPolynomial.T 4 + LaurentPolynomial.T 2 + LaurentPolynomial.T (-6) := by
    rw [substInvPow_laurentS]; norm_num
  rw [hR1, hR, hS2] at hc
  simp only [louboutinPoly_two, map_add, map_neg, map_pow, map_mul, aeval_ofNat, aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hc
  have hexp :
      -((-(LaurentPolynomial.T 2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-3) :
          ℚ[T;T⁻¹])) ^ 2) +
        2 * -(LaurentPolynomial.T (-2) + LaurentPolynomial.T (-1) + LaurentPolynomial.T 3) =
      -(LaurentPolynomial.T 4 + LaurentPolynomial.T 2 + LaurentPolynomial.T (-6) +
        4 * LaurentPolynomial.T 3 + 4 * LaurentPolynomial.T (-1) +
        4 * LaurentPolynomial.T (-2)) := by
    rw [neg_sq, sq]; simp only [add_mul, mul_add, ← LaurentPolynomial.T_add]; norm_num; ring
  rw [hexp, show (4 : ℚ[T;T⁻¹]) = LaurentPolynomial.C 4 from
    (map_ofNat (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]) 4).symm] at hc
  simp only [AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_add,
    ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single] at hc
  norm_num at hc

/-- Second part of the Laurent polynomial identity (repaired `laurentR`): for `a` even, `b` odd,
`a, b, a + b ≠ 0`, and `d ∈ {a, b, a + b}`, `P_{|d|}(-R_{a,b}(T), -R_{a,b}(1/T))` equals
`-S_{a,b}(1/T^{|d|})` when `d = a` and `R_{a,b}(1/T^{|d|})` when `d ∈ {b, a + b}`. -/
theorem aeval_louboutinPoly_laurentR {a b d : ℤ} (ha_even : Even a) (hb_odd : Odd b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) (hd : d = a ∨ d = b ∨ d = a + b) :
    aeval ![-(laurentR a b), -(substInvPow 1 (laurentR a b))] (louboutinPoly d.natAbs) =
      if d = a then -substInvPow d.natAbs (laurentS a b)
      else substInvPow d.natAbs (laurentR a b) := by
  have hd_pos : 1 ≤ d.natAbs := by rcases hd with rfl | rfl | rfl <;> omega
  let x₁ : ℚ[T;T⁻¹]ˣ := -(LaurentPolynomial.isUnit_T (R := ℚ) (-a)).unit
  let x₂ : ℚ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℚ) (-b)).unit
  let x₃ : ℚ[T;T⁻¹]ˣ := -(LaurentPolynomial.isUnit_T (R := ℚ) (a + b)).unit
  have hx1_inv : ((x₁⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = -LaurentPolynomial.T a := by
    simpa [x₁] using neg_unit_T_inv_val (-a)
  have hx2_inv : ((x₂⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = LaurentPolynomial.T b := by
    simpa [x₂] using unit_T_inv_val (-b)
  have hx3_inv : ((x₃⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = -LaurentPolynomial.T (-(a + b)) :=
    neg_unit_T_inv_val (a + b)
  have hprod : x₁ * x₂ * x₃ = 1 := Units.ext <| by
    simp only [x₁, x₂, x₃, Units.val_mul, Units.val_neg, IsUnit.unit_spec, Units.val_one]
    have hmul : (-LaurentPolynomial.T (-a) : ℚ[T;T⁻¹]) * LaurentPolynomial.T (-b) *
        (-LaurentPolynomial.T (a + b)) =
        LaurentPolynomial.T (-a) * LaurentPolynomial.T (-b) * LaurentPolynomial.T (a + b) := by
      ring
    rw [hmul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
      show -a + -b + (a + b) = 0 by ring, LaurentPolynomial.T_zero]
  have hcor := aeval_louboutinPoly_eq_neg_sum_inv_pow hprod hd_pos
  have harg1 : (x₁ : ℚ[T;T⁻¹]) + x₂ + x₃ = -laurentR a b := by
    simp only [x₁, x₂, x₃, Units.val_neg, IsUnit.unit_spec, laurentR_of_even_odd ha_even hb_odd]
    ring
  have harg2 : ((x₁⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) + ((x₂⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) +
      ((x₃⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = -substInvPow 1 (laurentR a b) := by
    rw [hx1_inv, hx2_inv, hx3_inv, substInvPow_laurentR_of_even_odd ha_even hb_odd 1]
    simp only [Nat.cast_one, mul_one]; ring
  rw [harg1, harg2, aeval_int_eq_eval₂] at hcor
  rw [aeval_int_eq_eval₂, ← hcor, hx1_inv, hx2_inv, hx3_inv]
  simp only [neg_pow (LaurentPolynomial.T (R := ℚ) _), LaurentPolynomial.T_pow,
    mul_comm (d.natAbs : ℤ)]
  rcases hd with rfl | rfl | rfl
  · simp only [↓reduceIte, substInvPow_laurentS, ha_even.natAbs.neg_one_pow, one_mul]
  · have hne : d ≠ a := fun heq ↦ (Int.not_even_iff_odd.mpr hb_odd) (heq ▸ ha_even)
    simp only [ite_eq_right hne, substInvPow_laurentR_of_even_odd ha_even hb_odd,
      hb_odd.natAbs.neg_one_pow]
    ring
  · have hne : a + b ≠ a := by omega
    simp only [ite_eq_right hne, substInvPow_laurentR_of_even_odd ha_even hb_odd,
      (ha_even.add_odd hb_odd).natAbs.neg_one_pow]
    ring

/-- Second part of the Laurent polynomial identity in terms of `louboutinPolyRat`. -/
theorem aeval_louboutinPolyRat_laurentR {a b d : ℤ} (ha_even : Even a) (hb_odd : Odd b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b ≠ 0) (hd : d = a ∨ d = b ∨ d = a + b) :
    aeval ![-(laurentR a b), -(substInvPow 1 (laurentR a b))] (louboutinPolyRat d.natAbs) =
      if d = a then -substInvPow d.natAbs (laurentS a b)
      else substInvPow d.natAbs (laurentR a b) := by
  have hd_pos : 1 ≤ d.natAbs := by rcases hd with rfl | rfl | rfl <;> omega
  rw [aeval_louboutinPolyRat_eq_aeval_louboutinPoly _ hd_pos]
  exact aeval_louboutinPoly_laurentR ha_even hb_odd ha hb hc hd

end ConjectureOne

end Ennola

end Papers.arxiv_2410_21158
