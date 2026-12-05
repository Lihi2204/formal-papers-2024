module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Modjtaba Shokrian Zini,
   Juan Miguel Arrazola, Nathan Wiebe, "Ground State Preparation via Dynamical Cooling",
   arXiv:2404.05810, https://arxiv.org/abs/2404.05810. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2404_05810.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Quantum Signal Processing (Theorem 1)

This module proves the Fejér–Riesz factorization on the complex unit circle, the polynomial
Generalized Quantum Signal Processing (GQSP) decomposition by degree induction, and Theorem 1
(`thm:GQSP`, `main.tex:142-159`) of *Ground State Preparation via Dynamical Cooling*
(`arXiv:2404.05810`) under standard Lean axioms.

## Main definitions

* `evalLaurentAtUnitary` — evaluation `P(U) = ∑_{n} a_n U^n` of a complex Laurent polynomial at a
  unitary matrix `U` (using `Uᴴ` for negative powers).
* `evalLaurentUnitCircle` — evaluation `P(e^{ix})` of a complex Laurent polynomial on the unit
  circle.
* `gqspPoly2x2` — the `2 × 2` scalar polynomial GQSP product of degree `d`.
* `gqspCircuit` — the GQSP circuit
  `(∏_{j=1}^k R(θ_{m+j}, φ_{m+j}) diag(I, U†)) (∏_{j=1}^m R(θ_j, φ_j) diag(U, I)) R(θ_0, φ_0, λ)`.

## Main results

* `fejer_riesz_unitCircle` — for any `P : ℂ[X]` of degree `≤ d` with `‖P(e^{ix})‖² ≤ 1` for all
  `x : ℝ`, there exists `Q : ℂ[X]` of degree `≤ d` with `‖P(e^{ix})‖² + ‖Q(e^{ix})‖² = 1`.
* `gqsp_poly_pair` — exact `2 × 2` GQSP synthesis for complementary pairs `(P, Q)`.
* `gqsp_laurent_representation` — Theorem 1 (`thm:GQSP`): any Laurent polynomial
  `P(x) = ∑_{n=-k}^m a_n x^n` with `‖P(e^{ix})‖² ≤ 1` is block-encoded in the top-left `(0, 0)`
  block of `gqspCircuit k m θ φ lam U` for every unitary matrix `U`.
-/

public section

noncomputable section

open Matrix Complex Polynomial Filter
open scoped Topology

namespace Papers.arxiv_2404_05810

/-! ### Laurent Polynomial Evaluation and GQSP Circuit -/

/-- Evaluate a complex Laurent polynomial `P` at a matrix `U`, using `Uᴴ` for negative powers. -/
def evalLaurentAtUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (P : LaurentPolynomial ℂ) : Matrix ι ι ℂ :=
  ∑ n ∈ P.coeff.support, P.coeff n • (if 0 ≤ n then U ^ n.toNat else Uᴴ ^ (-n).toNat)

/-- Evaluate a complex Laurent polynomial `P` at `e^{ix}` on the complex unit circle. -/
def evalLaurentUnitCircle (P : LaurentPolynomial ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ P.coeff.support, P.coeff n * Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I)

/-- Formula for `evalLaurentUnitCircle`. -/
theorem evalLaurentUnitCircle_eq (P : LaurentPolynomial ℂ) (x : ℝ) :
    evalLaurentUnitCircle P x =
      ∑ n ∈ P.coeff.support, P.coeff n * Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I) := by
  simp [evalLaurentUnitCircle]

/-- The `2 × 2` scalar polynomial GQSP product of degree `d` evaluated at `z : ℂ`. -/
def gqspPoly2x2 : ∀ (d : ℕ), (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ → ℂ →
    Matrix (Fin 2) (Fin 2) ℂ
  | 0, θ, φ, lam, _ => su2Rotation (θ 0) (φ 0) lam
  | d + 1, θ, φ, lam, z =>
      su2Rotation (θ (Fin.last (d + 1))) (φ (Fin.last (d + 1))) 0 *
        Matrix.of (fun i j => match i, j with | 0, 0 => z | 1, 1 => 1 | _, _ => 0) *
        gqspPoly2x2 d (fun i => θ i.castSucc) (fun i => φ i.castSucc) lam z

/-- The GQSP circuit from Theorem 1 (`thm:GQSP`, `main.tex:148-154`):
`(∏_{j=1}^k R(θ_{m+j}, φ_{m+j}) diag(I, U†)) (∏_{j=1}^m R(θ_j, φ_j) diag(U, I)) R(θ_0, φ_0, λ)`.
Products are ordered with higher index `j` acting on the left (`List.reverse.prod`). -/
def gqspCircuit {ι : Type*} [Fintype ι] [DecidableEq ι] (k m : ℕ)
    (θ φ : Fin (k + m + 1) → ℝ) (lam : ℝ) (U : Matrix ι ι ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  (List.ofFn fun j : Fin k =>
      gqspRotation (θ ⟨m + 1 + j.val, by omega⟩) (φ ⟨m + 1 + j.val, by omega⟩) 0 *
        ctrlUAdj U).reverse.prod *
  (List.ofFn fun j : Fin m =>
      gqspRotation (θ ⟨1 + j.val, by omega⟩) (φ ⟨1 + j.val, by omega⟩) 0 *
        ctrlU U).reverse.prod *
  gqspRotation (θ ⟨0, by omega⟩) (φ ⟨0, by omega⟩) lam

/-! ### Part 1: Reciprocal Polynomials and Fejér–Riesz Factorization -/

private def polyRecipConj (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (star (P.coeff j)) * Polynomial.X ^ (d - j)

private theorem natDegree_polyRecipConj_le (d : ℕ) (P : ℂ[X]) :
    (polyRecipConj d P).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le d j)

private theorem coeff_polyRecipConj (d : ℕ) (P : ℂ[X]) (i : ℕ) :
    (polyRecipConj d P).coeff i = if i ≤ d then star (P.coeff (d - i)) else 0 := by
  rw [polyRecipConj]
  change (Polynomial.lcoeff ℂ i)
    (∑ j ∈ Finset.range (d + 1), Polynomial.C (star (P.coeff j)) * Polynomial.X ^ (d - j)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ≤ d
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (d - i)]
    · have hsub : d - (d - i) = i := Nat.sub_sub_self hi
      simp [hsub]
    · intro j hj hne
      have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne' : i ≠ d - j := by omega
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne' : i ≠ d - j := by omega
    simp [hne']

private theorem eval_polyRecipConj_ne_zero {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    (polyRecipConj d P).eval z = z ^ d * star (P.eval (star z)⁻¹) := by
  have hev_sum : (polyRecipConj d P).eval z =
      ∑ j ∈ Finset.range (d + 1),
        (Polynomial.C (star (P.coeff j)) * Polynomial.X ^ (d - j)).eval z := by
    rw [polyRecipConj]
    exact map_sum (Polynomial.evalRingHom z) _ _
  rw [hev_sum, Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le hP)]
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    star_mul', star_pow, star_inv₀, star_star]
  have hpow : z ^ d = z ^ (d - j) * z ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  rw [hpow]
  have hinv : z ^ j * (z⁻¹) ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
  calc
    star (P.coeff j) * z ^ (d - j)
      = z ^ (d - j) * (z ^ j * (z⁻¹) ^ j) * star (P.coeff j) := by rw [hinv, mul_one]; ring
    _ = z ^ (d - j) * z ^ j * (star (P.coeff j) * (z⁻¹) ^ j) := by ring

private theorem star_exp_mul_I (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (-(x : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_ofReal]

private theorem inv_star_exp_mul_I (x : ℝ) :
    (star (Complex.exp ((x : ℂ) * Complex.I)))⁻¹ = Complex.exp ((x : ℂ) * Complex.I) := by
  rw [star_exp_mul_I, ← Complex.exp_neg]
  congr 1; ring

private theorem eval_polyRecipConj_unit {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) (x : ℝ) :
    (polyRecipConj d P).eval (Complex.exp ((x : ℂ) * Complex.I)) =
      Complex.exp ((d : ℂ) * (x : ℂ) * Complex.I) *
        star (P.eval (Complex.exp ((x : ℂ) * Complex.I))) := by
  rw [eval_polyRecipConj_ne_zero hP (Complex.exp_ne_zero _), inv_star_exp_mul_I,
    ← Complex.exp_nat_mul]
  congr 2; ring

private theorem poly_eq_zero_of_eval_unitCircle {P : ℂ[X]}
    (h : ∀ x : ℝ, P.eval (Complex.exp ((x : ℂ) * Complex.I)) = 0) : P = 0 := by
  by_contra hP
  have hinj : Function.Injective (fun n : ℕ =>
      Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) := by
    intro a b hab
    have hre : Real.cos (1 / ((a : ℝ) + 1)) = Real.cos (1 / ((b : ℝ) + 1)) := by
      have := congrArg Complex.re hab
      simp only [Complex.exp_ofReal_mul_I_re] at this
      exact this
    have ha0 : 0 ≤ (1 : ℝ) / ((a : ℝ) + 1) := by positivity
    have hb0 : 0 ≤ (1 : ℝ) / ((b : ℝ) + 1) := by positivity
    have ha1 : (1 : ℝ) / ((a : ℝ) + 1) ≤ Real.pi := by
      calc (1 : ℝ) / ((a : ℝ) + 1) ≤ 1 / 1 := by
            gcongr; linarith [Nat.cast_nonneg (α := ℝ) a]
        _ = 1 := by norm_num
        _ ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hb1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ Real.pi := by
      calc (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / 1 := by
            gcongr; linarith [Nat.cast_nonneg (α := ℝ) b]
        _ = 1 := by norm_num
        _ ≤ Real.pi := by linarith [Real.pi_gt_three]
    have heq : (1 : ℝ) / ((a : ℝ) + 1) = 1 / ((b : ℝ) + 1) :=
      Real.injOn_cos ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hre
    have hcast : ((a : ℝ) + 1) = ((b : ℝ) + 1) := by
      have ha' : (a : ℝ) + 1 ≠ 0 := by positivity
      have hb' : (b : ℝ) + 1 ≠ 0 := by positivity
      field_simp at heq
      linarith
    exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
  have hsub : ∀ n : ℕ, Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ∈
      P.roots.toFinset := by
    intro n
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact h (1 / ((n : ℝ) + 1))
  have hcard : ∀ N : ℕ, N ≤ P.roots.toFinset.card := by
    intro N
    have hmap : (Finset.range N).image
        (fun n : ℕ => Complex.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) ⊆
        P.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
      exact hsub n
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image _).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hmap
  linarith [hcard (P.roots.toFinset.card + 1)]

private theorem poly_eq_of_eval_unitCircle {P Q : ℂ[X]}
    (h : ∀ x : ℝ, P.eval (Complex.exp ((x : ℂ) * Complex.I)) =
      Q.eval (Complex.exp ((x : ℂ) * Complex.I))) : P = Q := by
  have hsub : P - Q = 0 := poly_eq_zero_of_eval_unitCircle fun x => by
    simp [Polynomial.eval_sub, h x]
  exact sub_eq_zero.mp hsub

private theorem palindromic_of_real_on_unitCircle {k : ℕ} {R : ℂ[X]}
    (hdeg : R.natDegree ≤ 2 * k)
    (hreal : ∀ x : ℝ, ∃ r : ℝ,
      R.eval (Complex.exp ((x : ℂ) * Complex.I)) =
        Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (r : ℂ)) :
    polyRecipConj (2 * k) R = R := by
  refine poly_eq_of_eval_unitCircle fun x => ?_
  rcases hreal x with ⟨r, hr⟩
  rw [eval_polyRecipConj_unit hdeg x, hr, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hconj : starRingEnd ℂ (Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) =
      Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  rw [hconj, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem dvd_sq_of_unitCircle_root {k : ℕ} {R : ℂ[X]}
    (hnonneg : ∀ x : ℝ, ∃ r : ℝ, 0 ≤ r ∧
      R.eval (Complex.exp ((x : ℂ) * Complex.I)) =
        Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (r : ℂ))
    {θ : ℝ} (hroot : R.eval (Complex.exp ((θ : ℂ) * Complex.I)) = 0) :
    (Polynomial.X - Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 ∣ R := by
  set α : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hdvd1 : Polynomial.X - Polynomial.C α ∣ R :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd1 with ⟨R₁, hR₁⟩
  have hR₁_root : R₁.eval α = 0 := by
    set w : ℂ := Complex.I * Complex.exp (-(((k : ℂ) - 1) * (θ : ℂ) * Complex.I)) * R₁.eval α
    have hrel : ∀ h : ℝ, h ≠ 0 → |h| < Real.pi →
        ∃ r : ℝ, 0 ≤ r ∧
          Complex.I * Complex.exp (-(((k : ℂ) - 1) * (θ : ℂ) * Complex.I)) *
            R₁.eval (Complex.exp (((θ + h : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((((k : ℝ) - 1 / 2) * h : ℝ) : ℂ) * Complex.I) *
            ((r / (2 * Real.sin (h / 2)) : ℝ) : ℂ) := by
      intro h hh hpi
      rcases hnonneg (θ + h) with ⟨r, hr0, hr⟩
      refine ⟨r, hr0, ?_⟩
      have hdiff : Complex.exp (((θ + h : ℝ) : ℂ) * Complex.I) - α =
          Complex.exp (((θ + h / 2 : ℝ) : ℂ) * Complex.I) *
            (2 * Complex.I * (Real.sin (h / 2) : ℂ)) := by
        have hsin : (2 : ℂ) * Complex.I * (Real.sin (h / 2) : ℂ) =
            Complex.exp (((h / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (-((h / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_sin, Complex.sin]
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          calc
            2 * Complex.I *
                ((Complex.exp (-((h / 2 : ℝ) : ℂ) * Complex.I) -
                    Complex.exp (((h / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2)
              = (Complex.I * Complex.I) *
                  (Complex.exp (-((h / 2 : ℝ) : ℂ) * Complex.I) -
                    Complex.exp (((h / 2 : ℝ) : ℂ) * Complex.I)) := by ring
            _ = (-1) * (Complex.exp (-((h / 2 : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (((h / 2 : ℝ) : ℂ) * Complex.I)) := by rw [hI2]
            _ = Complex.exp (((h / 2 : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (-((h / 2 : ℝ) : ℂ) * Complex.I) := by ring
        rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        simp only [α]
        congr 2 <;> (push_cast; ring)
      have hsin_ne : Real.sin (h / 2) ≠ 0 := by
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · have h1 : -Real.pi < h / 2 := by linarith [(abs_lt.mp hpi).1]
          have h2 : h / 2 < 0 := by linarith
          exact (Real.sin_neg_of_neg_of_neg_pi_lt h2 h1).ne
        · have h1 : 0 < h / 2 := by linarith
          have h2 : h / 2 < Real.pi := by linarith [(abs_lt.mp hpi).2]
          exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
      have hsinC_ne : (Real.sin (h / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
      have hdiff_ne : Complex.exp (((θ + h : ℝ) : ℂ) * Complex.I) - α ≠ 0 := by
        rw [hdiff]
        exact mul_ne_zero (Complex.exp_ne_zero _)
          (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsinC_ne)
      have heval : R.eval (Complex.exp (((θ + h : ℝ) : ℂ) * Complex.I)) =
          (Complex.exp (((θ + h : ℝ) : ℂ) * Complex.I) - α) *
            R₁.eval (Complex.exp (((θ + h : ℝ) : ℂ) * Complex.I)) := by
        rw [hR₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hR1_eq : R₁.eval (Complex.exp (((θ + h : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((k : ℂ) * ((θ + h : ℝ) : ℂ) * Complex.I) * (r : ℂ) /
            (Complex.exp (((θ + h / 2 : ℝ) : ℂ) * Complex.I) *
              (2 * Complex.I * (Real.sin (h / 2) : ℂ))) := by
        rw [← hdiff, ← hr, heval, mul_div_cancel_left₀ _ hdiff_ne]
      rw [hR1_eq]
      have h2s : (2 : ℂ) * (Real.sin (h / 2) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hsinC_ne
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hexp_comb :
          Complex.exp (-(((k : ℂ) - 1) * (θ : ℂ) * Complex.I)) *
            Complex.exp ((k : ℂ) * ((θ + h : ℝ) : ℂ) * Complex.I) /
            Complex.exp (((θ + h / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((((k : ℝ) - 1 / 2) * h : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_sub]
        congr 1; push_cast; ring
      have hdiv_cast : ((r / (2 * Real.sin (h / 2)) : ℝ) : ℂ) =
          (r : ℂ) / (2 * (Real.sin (h / 2) : ℂ)) := by
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [hdiv_cast]
      calc
        Complex.I * Complex.exp (-(((k : ℂ) - 1) * ↑θ * Complex.I)) *
            (Complex.exp (↑k * ↑(θ + h) * Complex.I) * ↑r /
              (Complex.exp (↑(θ + h / 2) * Complex.I) * (2 * Complex.I * ↑(Real.sin (h / 2)))))
          = (Complex.exp (-(((k : ℂ) - 1) * ↑θ * Complex.I)) *
              Complex.exp (↑k * ↑(θ + h) * Complex.I) /
              Complex.exp (↑(θ + h / 2) * Complex.I)) *
              (↑r / (2 * ↑(Real.sin (h / 2)))) := by
            field_simp [h2s, hI, Complex.exp_ne_zero]
        _ = Complex.exp (↑(((k : ℝ) - 1 / 2) * h) * Complex.I) *
              (↑r / (2 * ↑(Real.sin (h / 2)))) := by
            rw [hexp_comb]
    -- Sequence approaching 0 from the right and from the left
    let g : ℝ → ℂ := fun h =>
      Complex.I * Complex.exp (-(((k : ℂ) - 1) * (θ : ℂ) * Complex.I)) *
        R₁.eval (Complex.exp (((θ + h : ℝ) : ℂ) * Complex.I))
    have hg_cont : Continuous g := by
      dsimp only [g]
      exact continuous_const.mul (R₁.continuous.comp
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id')).mul
            continuous_const)))
    have hg_zero : g 0 = w := by simp [g, w, α]
    have htend_pos : Tendsto (fun n : ℕ => g (1 / ((n : ℝ) + 1))) atTop (𝓝 w) := by
      rw [← hg_zero]
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact hg_cont.continuousAt.tendsto.comp h0
    have htend_neg : Tendsto (fun n : ℕ => g (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 w) := by
      rw [← hg_zero]
      have h0 : Tendsto (fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      exact hg_cont.continuousAt.tendsto.comp h0
    have hsmall : ∀ᶠ n : ℕ in atTop,
        (1 : ℝ) / ((n : ℝ) + 1) < Real.pi ∧
        |((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))| < Real.pi / 2 := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => |((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))|) atTop (𝓝 0) := by
        simpa using (h1.const_mul ((k : ℝ) - 1 / 2)).abs
      exact (h1.eventually (gt_mem_nhds Real.pi_pos)).and
        (h2.eventually (gt_mem_nhds (by positivity)))
    have hw_re_nonneg : 0 ≤ w.re := by
      refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp htend_pos) ?_
      filter_upwards [hsmall] with n ⟨hpi, hcos_lt⟩
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rcases hrel (1 / ((n : ℝ) + 1)) hn.ne' (by rwa [abs_of_pos hn]) with ⟨r, hr0, heq⟩
      dsimp only [Function.comp_apply, g] at heq ⊢
      rw [heq, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hcos : 0 < Real.cos (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))) :=
        Real.cos_pos_of_mem_Ioo (abs_lt.mp hcos_lt)
      have hsin : 0 < Real.sin ((1 / ((n : ℝ) + 1)) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
      exact mul_nonneg hcos.le (div_nonneg hr0 (by positivity))
    have hw_re_nonpos : w.re ≤ 0 := by
      refine le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp htend_neg) ?_
      filter_upwards [hsmall] with n ⟨hpi, hcos_lt⟩
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rcases hrel (-(1 / ((n : ℝ) + 1))) (neg_ne_zero.mpr hn.ne')
          (by rw [abs_neg, abs_of_pos hn]; exact hpi) with ⟨r, hr0, heq⟩
      dsimp only [Function.comp_apply, g] at heq ⊢
      rw [heq, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hcos : 0 < Real.cos (((k : ℝ) - 1 / 2) * -(1 / ((n : ℝ) + 1))) := by
        rw [mul_neg, Real.cos_neg]
        exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hcos_lt)
      have hsin : Real.sin (-(1 / ((n : ℝ) + 1)) / 2) < 0 := by
        rw [neg_div, Real.sin_neg]
        linarith [Real.sin_pos_of_pos_of_lt_pi (x := (1 / ((n : ℝ) + 1)) / 2)
          (by positivity) (by linarith)]
      exact mul_nonpos_of_nonneg_of_nonpos hcos.le
        (div_nonpos_of_nonneg_of_nonpos hr0 (by linarith))
    have hw_re : w.re = 0 := le_antisymm hw_re_nonpos hw_re_nonneg
    have hw_im : w.im = 0 := by
      have him_tend : Tendsto (fun n : ℕ => (g (1 / ((n : ℝ) + 1))).im) atTop (𝓝 w.im) :=
        Complex.continuous_im.continuousAt.tendsto.comp htend_pos
      have hre_tend : Tendsto (fun n : ℕ => (g (1 / ((n : ℝ) + 1))).re) atTop (𝓝 0) := by
        rw [← hw_re]
        exact Complex.continuous_re.continuousAt.tendsto.comp htend_pos
      have htan_tend : Tendsto (fun n : ℕ =>
          Real.sin (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))) /
            Real.cos (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
        have harg : Tendsto (fun n : ℕ => ((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1)))
            atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((k : ℝ) - 1 / 2)
        have hsin0 : Tendsto (fun n : ℕ => Real.sin (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))))
            atTop (𝓝 0) := by
          have h := Real.continuous_sin.continuousAt.tendsto.comp harg
          rwa [Real.sin_zero] at h
        have hcos1 : Tendsto (fun n : ℕ => Real.cos (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))))
            atTop (𝓝 1) := by
          have h := Real.continuous_cos.continuousAt.tendsto.comp harg
          rwa [Real.cos_zero] at h
        have hdiv := hsin0.div hcos1 one_ne_zero
        rw [zero_div] at hdiv
        exact hdiv
      have hprod_tend : Tendsto (fun n : ℕ =>
          (Real.sin (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))) /
            Real.cos (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1)))) *
          (g (1 / ((n : ℝ) + 1))).re) atTop (𝓝 0) := by
        have hm := htan_tend.mul hre_tend
        simpa only [mul_zero] using hm
      have hev_eq : (fun n : ℕ => (g (1 / ((n : ℝ) + 1))).im) =ᶠ[atTop]
          (fun n : ℕ =>
            (Real.sin (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))) /
              Real.cos (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1)))) *
            (g (1 / ((n : ℝ) + 1))).re) := by
        filter_upwards [hsmall] with n ⟨hpi, hcos_lt⟩
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rcases hrel (1 / ((n : ℝ) + 1)) hn.ne' (by rwa [abs_of_pos hn]) with ⟨r, _, heq⟩
        have hcos_ne : Real.cos (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))) ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo (abs_lt.mp hcos_lt)).ne'
        dsimp only [g] at heq ⊢
        rw [heq]
        simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          zero_add]
        have hmul_cancel :
            Real.sin (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))) /
                Real.cos (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))) *
              (Real.cos (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))) *
                (r / (2 * Real.sin (1 / ((n : ℝ) + 1) / 2)))) =
            Real.sin (((k : ℝ) - 1 / 2) * (1 / ((n : ℝ) + 1))) *
              (r / (2 * Real.sin (1 / ((n : ℝ) + 1) / 2))) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hcos_ne]
        exact hmul_cancel.symm
      exact tendsto_nhds_unique him_tend (hprod_tend.congr' hev_eq.symm)
    have hw0 : w = 0 := Complex.ext hw_re hw_im
    have hcoeff_ne : Complex.I * Complex.exp (-(((k : ℂ) - 1) * (θ : ℂ) * Complex.I)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp hw0).resolve_left hcoeff_ne
  rcases Polynomial.dvd_iff_isRoot.mpr hR₁_root with ⟨R₂, hR₂⟩
  refine ⟨R₂, ?_⟩
  rw [hR₁, hR₂, sq, mul_assoc]

private theorem fejer_riesz_induction :
    ∀ k : ℕ, ∀ R : ℂ[X], R.natDegree ≤ 2 * k →
      (∀ x : ℝ, ∃ r : ℝ, 0 ≤ r ∧
        R.eval (Complex.exp ((x : ℂ) * Complex.I)) =
          Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (r : ℂ)) →
      ∃ Q : ℂ[X], Q.natDegree ≤ k ∧
        ∀ x : ℝ, R.eval (Complex.exp ((x : ℂ) * Complex.I)) =
          Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) *
            ((‖Q.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero =>
    intro R hdeg hnonneg
    have hR0 : R = Polynomial.C (R.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rcases hnonneg 0 with ⟨r, hr0, hr⟩
    rw [hR0, Polynomial.eval_C] at hr
    simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, one_mul] at hr
    refine ⟨Polynomial.C ((Real.sqrt r : ℝ) : ℂ), by simp, fun x => ?_⟩
    rw [hR0, hr, Polynomial.eval_C, Polynomial.eval_C]
    simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr0]
  | succ k ih =>
    intro R hdeg hnonneg
    by_cases hR0 : R = 0
    · refine ⟨0, by simp, fun x => ?_⟩
      simp [hR0]
    have hpal : polyRecipConj (2 * (k + 1)) R = R :=
      palindromic_of_real_on_unitCircle hdeg fun x => by
        rcases hnonneg x with ⟨r, _, hr⟩; exact ⟨r, hr⟩
    by_cases hzero : R.eval 0 = 0
    · -- Case `X ∣ R`: then top coefficient `2(k+1)` also vanishes by palindromic symmetry
      rcases Polynomial.dvd_iff_isRoot.mpr hzero with ⟨R₁, hR₁⟩
      rw [map_zero, sub_zero] at hR₁
      have hR₁_ne : R₁ ≠ 0 := by
        intro h0; exact hR0 (by simp [hR₁, h0])
      have hc0 : R.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
      have hctop : R.coeff (2 * (k + 1)) = 0 := by
        have h := congrArg (fun p : ℂ[X] => p.coeff (2 * (k + 1))) hpal
        rw [coeff_polyRecipConj] at h
        simp only [le_refl, ↓reduceIte, Nat.sub_self, hc0, star_zero] at h
        exact h.symm
      have hdeg_lt : R.natDegree < 2 * (k + 1) := by
        refine lt_of_le_of_ne hdeg fun heq => ?_
        have hlc : R.coeff R.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
        rw [heq] at hlc
        exact hlc hctop
      have hdeg1 : R₁.natDegree ≤ 2 * k := by
        have hsum : R.natDegree = 1 + R₁.natDegree := by
          rw [hR₁, Polynomial.natDegree_mul Polynomial.X_ne_zero hR₁_ne, Polynomial.natDegree_X]
        omega
      have hnonneg1 : ∀ x : ℝ, ∃ r : ℝ, 0 ≤ r ∧
          R₁.eval (Complex.exp ((x : ℂ) * Complex.I)) =
            Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (r : ℂ) := by
        intro x
        rcases hnonneg x with ⟨r, hr0, hr⟩
        refine ⟨r, hr0, ?_⟩
        rw [hR₁, Polynomial.eval_mul, Polynomial.eval_X] at hr
        have hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I) =
            Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, mul_assoc] at hr
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) hr
      rcases ih R₁ hdeg1 hnonneg1 with ⟨Q₁, hQ₁deg, hQ₁⟩
      refine ⟨Q₁, hQ₁deg.trans (Nat.le_succ k), fun x => ?_⟩
      rw [hR₁, Polynomial.eval_mul, Polynomial.eval_X, hQ₁ x, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · -- Case `R.eval 0 ≠ 0`: `R` has a nonzero root `α`
      have hdeg_pos : 0 < R.natDegree := by
        by_contra h0
        have hdeg0 : R.natDegree = 0 := Nat.eq_zero_of_not_pos h0
        have hRc : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0_ne : R.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
        rcases hnonneg 0 with ⟨r0, hr0, h0eq⟩
        rcases hnonneg (Real.pi / (k + 1 : ℝ)) with ⟨r1, hr1, h1eq⟩
        rw [hRc, Polynomial.eval_C] at h0eq h1eq
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h0eq
        have hkpos : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
        have harg : ((k + 1 : ℕ) : ℂ) * ((Real.pi / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I =
            (Real.pi : ℂ) * Complex.I := by
          push_cast; field_simp [hkpos]
        rw [harg, Complex.exp_pi_mul_I] at h1eq
        have heq_r : (r0 : ℂ) = -(r1 : ℂ) := by
          calc (r0 : ℂ) = R.coeff 0 := h0eq.symm
            _ = -1 * (r1 : ℂ) := h1eq
            _ = -(r1 : ℂ) := by ring
        have hreal_eq : r0 = -r1 := by
          have := congrArg Complex.re heq_r; simpa using this
        have hr0_zero : r0 = 0 := by linarith
        rw [hr0_zero, Complex.ofReal_zero] at h0eq
        exact hc0_ne h0eq
      have hdeg_gt0 : 0 < R.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos
      rcases IsAlgClosed.exists_root R (ne_of_gt hdeg_gt0) with ⟨α, hα⟩
      have hα_eval : R.eval α = 0 := hα
      have hα_ne : α ≠ 0 := fun h => hzero (h ▸ hα_eval)
      set β : ℂ := (star α)⁻¹
      set S : ℂ[X] := Polynomial.C (-star α) * ((Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C β))
      have hS_eval : ∀ x : ℝ, S.eval (Complex.exp ((x : ℂ) * Complex.I)) =
          Complex.exp ((x : ℂ) * Complex.I) *
            ((‖Complex.exp ((x : ℂ) * Complex.I) - α‖ ^ 2 : ℝ) : ℂ) := by
        intro x
        set u : ℂ := Complex.exp ((x : ℂ) * Complex.I)
        have hu_star : star u = u⁻¹ := by
          rw [star_exp_mul_I, ← Complex.exp_neg]; congr 1; ring
        have hnorm_sq : ((‖u - α‖ ^ 2 : ℝ) : ℂ) = (u - α) * (u⁻¹ - star α) := by
          rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sub, hu_star]
        rw [hnorm_sq]
        simp only [S, β, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X]
        have hsa : star α ≠ 0 := star_ne_zero.mpr hα_ne
        have hu0 : u ≠ 0 := Complex.exp_ne_zero _
        field_simp [hsa, hu0]
        ring
      have hS_dvd : S ∣ R := by
        have hfact : (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) ∣ R := by
          by_cases hnorm : ‖α‖ = 1
          · have hβ_eq : β = α := by
              have h1 : α * star α = 1 := by
                rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
              have h2 : star α * α = 1 := by rw [mul_comm]; exact h1
              exact inv_eq_of_mul_eq_one_right h2
            have hα_exp : α = Complex.exp ((Complex.arg α : ℂ) * Complex.I) := by
              have h := Complex.norm_mul_exp_arg_mul_I α
              rw [hnorm, Complex.ofReal_one, one_mul] at h
              exact h.symm
            rw [hβ_eq, ← sq, hα_exp]
            exact dvd_sq_of_unitCircle_root hnonneg (by rwa [← hα_exp])
          · have hβ_ne : β ≠ α := by
              intro hEq
              have h1 : star α * α = 1 := by
                calc star α * α = star α * β := by rw [hEq]
                  _ = star α * (star α)⁻¹ := rfl
                  _ = 1 := mul_inv_cancel₀ (star_ne_zero.mpr hα_ne)
              have hsq : ‖α‖ ^ 2 = 1 := by
                have h2 : ((‖α‖ ^ 2 : ℝ) : ℂ) = 1 := by
                  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, mul_comm]
                  exact h1
                exact Complex.ofReal_injective (by simpa using h2)
              have : ‖α‖ = 1 := by nlinarith [norm_nonneg α]
              exact hnorm this
            have hβ_root : R.eval β = 0 := by
              have h1 := congrArg (fun p : ℂ[X] => p.eval β) hpal
              rw [eval_polyRecipConj_ne_zero hdeg (inv_ne_zero (star_ne_zero.mpr hα_ne))] at h1
              have hstar_β : (star β)⁻¹ = α := by simp [β]
              rw [hstar_β, hα_eval, star_zero, mul_zero] at h1
              exact h1.symm
            have hd1 : Polynomial.X - Polynomial.C α ∣ R := Polynomial.dvd_iff_isRoot.mpr hα_eval
            have hd2 : Polynomial.X - Polynomial.C β ∣ R := Polynomial.dvd_iff_isRoot.mpr hβ_root
            have hcop : IsCoprime (Polynomial.X - Polynomial.C α)
                (Polynomial.X - Polynomial.C β) := by
              refine ⟨Polynomial.C ((β - α)⁻¹), Polynomial.C (-((β - α)⁻¹)), ?_⟩
              have hba : β - α ≠ 0 := sub_ne_zero.mpr hβ_ne
              have hcal : Polynomial.C (β - α)⁻¹ * (Polynomial.X - Polynomial.C α) +
                  Polynomial.C (-(β - α)⁻¹) * (Polynomial.X - Polynomial.C β) =
                  Polynomial.C ((β - α)⁻¹ * (β - α)) := by
                simp only [map_sub, map_mul, map_neg]; ring
              rw [hcal, inv_mul_cancel₀ hba, map_one]
            exact hcop.mul_dvd hd1 hd2
        rcases hfact with ⟨R₁, hR₁⟩
        refine ⟨Polynomial.C ((-star α)⁻¹) * R₁, ?_⟩
        have hnsa : -star α ≠ 0 := neg_ne_zero.mpr (star_ne_zero.mpr hα_ne)
        simp only [S]
        calc
          R = ((Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)) * R₁ := hR₁
          _ = (Polynomial.C (-star α) * Polynomial.C (-star α)⁻¹) *
                (((Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)) * R₁) := by
              rw [← map_mul, mul_inv_cancel₀ hnsa, map_one, one_mul]
          _ = Polynomial.C (-star α) * ((Polynomial.X - Polynomial.C α) *
                (Polynomial.X - Polynomial.C β)) * (Polynomial.C (-star α)⁻¹ * R₁) := by ring
      rcases hS_dvd with ⟨R₂, hR₂⟩
      have hS_deg : S.natDegree = 2 := by
        have hnsa : -star α ≠ 0 := neg_ne_zero.mpr (star_ne_zero.mpr hα_ne)
        simp only [S]
        rw [Polynomial.natDegree_C_mul hnsa,
          Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) (Polynomial.X_sub_C_ne_zero β),
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
      have hR₂_ne : R₂ ≠ 0 := fun h0 => hR0 (by simp [hR₂, h0])
      have hS_ne : S ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hS_deg; omega
      have hdeg2 : R₂.natDegree ≤ 2 * k := by
        have hsum : R.natDegree = S.natDegree + R₂.natDegree := by
          rw [hR₂, Polynomial.natDegree_mul hS_ne hR₂_ne]
        omega
      have hnonneg2 : ∀ x : ℝ, ∃ r : ℝ, 0 ≤ r ∧
          R₂.eval (Complex.exp ((x : ℂ) * Complex.I)) =
            Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (r : ℂ) := by
        let f : ℝ → ℂ := fun x =>
          Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I)) *
            R₂.eval (Complex.exp ((x : ℂ) * Complex.I))
        have hf_cont : Continuous f := by
          dsimp only [f]
          exact (Complex.continuous_exp.comp
            (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)).mul
            (R₂.continuous.comp (Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const)))
        have hf_ne : ∀ y : ℝ, Complex.exp ((y : ℂ) * Complex.I) ≠ α →
            0 ≤ (f y).re ∧ (f y).im = 0 := by
          intro y hy
          rcases hnonneg y with ⟨r, hr0, hr⟩
          rw [hR₂, Polynomial.eval_mul, hS_eval y] at hr
          have hnorm_pos : 0 < ‖Complex.exp ((y : ℂ) * Complex.I) - α‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
          have hfy : f y = ((r / ‖Complex.exp ((y : ℂ) * Complex.I) - α‖ ^ 2 : ℝ) : ℂ) := by
            dsimp only [f]
            have hexp_eq : Complex.exp (((k + 1 : ℕ) : ℂ) * (y : ℂ) * Complex.I) =
                Complex.exp ((y : ℂ) * Complex.I) *
                  Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [hexp_eq] at hr
            have hmul : ((‖Complex.exp ((y : ℂ) * Complex.I) - α‖ ^ 2 : ℝ) : ℂ) *
                R₂.eval (Complex.exp ((y : ℂ) * Complex.I)) =
                Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I) * (r : ℂ) := by
              apply mul_left_cancel₀ (Complex.exp_ne_zero ((y : ℂ) * Complex.I))
              calc
                Complex.exp ((y : ℂ) * Complex.I) *
                    (((‖Complex.exp ((y : ℂ) * Complex.I) - α‖ ^ 2 : ℝ) : ℂ) *
                      R₂.eval (Complex.exp ((y : ℂ) * Complex.I)))
                  = Complex.exp ((y : ℂ) * Complex.I) *
                      ((‖Complex.exp ((y : ℂ) * Complex.I) - α‖ ^ 2 : ℝ) : ℂ) *
                      R₂.eval (Complex.exp ((y : ℂ) * Complex.I)) := by ring
                _ = Complex.exp ((y : ℂ) * Complex.I) *
                      Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I) * (r : ℂ) := hr
                _ = Complex.exp ((y : ℂ) * Complex.I) *
                      (Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I) * (r : ℂ)) := by ring
            have hneC : ((‖Complex.exp ((y : ℂ) * Complex.I) - α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
            have hR2y : R₂.eval (Complex.exp ((y : ℂ) * Complex.I)) =
                Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I) * (r : ℂ) /
                  ((‖Complex.exp ((y : ℂ) * Complex.I) - α‖ ^ 2 : ℝ) : ℂ) := by
              rw [← hmul, mul_div_cancel_left₀ _ hneC]
            rw [hR2y, ← mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
            simp [Complex.ofReal_div]
          rw [hfy, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨div_nonneg hr0 hnorm_pos.le, rfl⟩
        intro x
        have hfx : 0 ≤ (f x).re ∧ (f x).im = 0 := by
          by_cases hx : Complex.exp ((x : ℂ) * Complex.I) ≠ α
          · exact hf_ne x hx
          · push Not at hx
            have hseq : ∀ n : ℕ, Complex.exp (((x + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ≠
                α := by
              intro n heq
              rw [← hx] at heq
              have h1 : Complex.exp ((((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) * Complex.I) = 1 := by
                apply mul_left_cancel₀ (Complex.exp_ne_zero ((x : ℂ) * Complex.I))
                rw [← Complex.exp_add, mul_one]
                convert heq using 2; push_cast; ring
              have hsin := congrArg Complex.im h1
              simp only [Complex.exp_ofReal_mul_I_im, Complex.one_im] at hsin
              have hpos : 0 < Real.sin (1 / ((n : ℝ) + 1)) :=
                Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
                  calc (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
                        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
                    _ < Real.pi := by linarith [Real.pi_gt_three])
              linarith
            have ht : Tendsto (fun n : ℕ => f (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (f x)) := by
              have hx0 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
                simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
              exact hf_cont.continuousAt.tendsto.comp hx0
            refine ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
                (Eventually.of_forall fun n => (hf_ne _ (hseq n)).1), ?_⟩
            exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht)
              (tendsto_const_nhds.congr fun n => (hf_ne _ (hseq n)).2.symm)
        refine ⟨(f x).re, hfx.1, ?_⟩
        have hfc : f x = ((f x).re : ℂ) := Complex.ext rfl (by simp [hfx.2])
        calc
          R₂.eval (Complex.exp ((x : ℂ) * Complex.I))
            = Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * f x := by
              dsimp only [f]
              rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
          _ = Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * ((f x).re : ℂ) := by
              rw [← hfc]
      rcases ih R₂ hdeg2 hnonneg2 with ⟨Q₂, hQ₂deg, hQ₂⟩
      refine ⟨(Polynomial.X - Polynomial.C α) * Q₂, ?_, fun x => ?_⟩
      · calc
          ((Polynomial.X - Polynomial.C α) * Q₂).natDegree
            ≤ (Polynomial.X - Polynomial.C α).natDegree + Q₂.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 + k := by rw [Polynomial.natDegree_X_sub_C]; omega
          _ = k + 1 := by omega
      · rw [hR₂, Polynomial.eval_mul, hS_eval x, hQ₂ x]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          norm_mul, mul_pow, Complex.ofReal_mul]
        have hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I) =
            Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]
        ring

/-- **Fejér–Riesz Complement Theorem on the Unit Circle**:
For any complex polynomial `P` of degree at most `d` bounded by `1` on the unit circle, there
exists a complementary complex polynomial `Q` of degree at most `d` such that
`‖P(e^{ix})‖² + ‖Q(e^{ix})‖² = 1` for every `x : ℝ`. -/
theorem fejer_riesz_unitCircle {d : ℕ} {P : ℂ[X]} (hdeg : P.natDegree ≤ d)
    (hbound : ∀ x : ℝ, ‖P.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 ≤ 1) :
    ∃ Q : ℂ[X], Q.natDegree ≤ d ∧
      ∀ x : ℝ,
        ‖P.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 +
          ‖Q.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 = 1 := by
  let R : ℂ[X] := Polynomial.X ^ d - P * polyRecipConj d P
  have hR_deg : R.natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]; omega
    · exact Polynomial.natDegree_mul_le.trans (by
        linarith [natDegree_polyRecipConj_le d P])
  have hR_eval : ∀ x : ℝ, R.eval (Complex.exp ((x : ℂ) * Complex.I)) =
      Complex.exp ((d : ℂ) * (x : ℂ) * Complex.I) *
        ((1 - ‖P.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    simp only [R, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      eval_polyRecipConj_unit hdeg x, ← Complex.exp_nat_mul]
    rw [show ((d : ℂ) * ((x : ℂ) * Complex.I)) = (d : ℂ) * (x : ℂ) * Complex.I by ring]
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.mul_conj',
      ← Complex.star_def]
    ring
  rcases fejer_riesz_induction d R hR_deg (fun x =>
      ⟨1 - ‖P.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2, sub_nonneg.mpr (hbound x),
        hR_eval x⟩) with ⟨Q, hQdeg, hQ⟩
  refine ⟨Q, hQdeg, fun x => ?_⟩
  have heq := (hR_eval x).symm.trans (hQ x)
  have hcancel := mul_left_cancel₀ (Complex.exp_ne_zero ((d : ℂ) * (x : ℂ) * Complex.I)) heq
  have hreal : 1 - ‖P.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 =
      ‖Q.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 :=
    Complex.ofReal_injective hcancel
  linarith

/-! ### Part 2: Polynomial GQSP Induction -/

private theorem exists_su2_first_col {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∃ θ φ lam : ℝ, su2Rotation θ φ lam 0 0 = a ∧ su2Rotation θ φ lam 1 0 = b := by
  let θ : ℝ := Real.arccos ‖a‖
  let lam : ℝ := Complex.arg b
  let φ : ℝ := Complex.arg a - Complex.arg b
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hcos : Real.cos θ = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) ha_le
  have hsin : Real.sin θ = ‖b‖ := by
    rw [Real.sin_arccos]
    have hb_sq : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [hb_sq, Real.sqrt_sq (norm_nonneg b)]
  refine ⟨θ, φ, lam, ?_, ?_⟩
  · simp only [su2Rotation_zero_zero, hcos, φ, lam]
    have hsum : Complex.arg b + (Complex.arg a - Complex.arg b) = Complex.arg a := by ring
    rw [hsum, mul_comm (Complex.I : ℂ), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I a
  · simp only [su2Rotation_one_zero, hsin, lam]
    rw [mul_comm (Complex.I : ℂ), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I b

private theorem exists_rotation_step {a0 b0 ad bd : ℂ}
    (horth : ad * star a0 + bd * star b0 = 0) :
    ∃ θ φ : ℝ,
      Complex.exp (-Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) * a0 + (Real.sin θ : ℂ) * b0 = 0 ∧
      Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ) * ad - (Real.cos θ : ℂ) * bd = 0 := by
  by_cases htop : ad = 0 ∧ bd = 0
  · rcases htop with ⟨had, hbd⟩
    by_cases hbot : a0 = 0 ∧ b0 = 0
    · refine ⟨0, 0, ?_, ?_⟩ <;> simp [had, hbd, hbot.1, hbot.2]
    · set na0 : ℝ := ‖a0‖
      set nb0 : ℝ := ‖b0‖
      let s : ℝ := Real.sqrt (na0 ^ 2 + nb0 ^ 2)
      have hs_pos : 0 < s := by
        apply Real.sqrt_pos.mpr
        by_contra hle
        push Not at hle
        have ha0 : na0 = 0 := by nlinarith [norm_nonneg a0, norm_nonneg b0]
        have hb0 : nb0 = 0 := by nlinarith [norm_nonneg a0, norm_nonneg b0]
        exact hbot ⟨norm_eq_zero.mp ha0, norm_eq_zero.mp hb0⟩
      let θ : ℝ := Real.arccos (nb0 / s)
      let φ : ℝ := Complex.arg a0 - Complex.arg b0 + Real.pi
      have hbs_le : nb0 / s ≤ 1 := by
        rw [div_le_one hs_pos]
        exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg a0])
      have hcos : Real.cos θ = nb0 / s :=
        Real.cos_arccos (by linarith [div_nonneg (norm_nonneg b0) hs_pos.le]) hbs_le
      have hsin : Real.sin θ = na0 / s := by
        rw [Real.sin_arccos]
        have hsq : 1 - (nb0 / s) ^ 2 = (na0 / s) ^ 2 := by
          have hs2 : s ^ 2 = na0 ^ 2 + nb0 ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hs_pos.ne']
          linarith
        rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg a0) hs_pos.le)]
      refine ⟨θ, φ, ?_, by simp [had, hbd]⟩
      rw [hcos, hsin]
      have ha_pol : a0 = (na0 : ℂ) * Complex.exp ((Complex.arg a0 : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I a0).symm
      have hb_pol : b0 = (nb0 : ℂ) * Complex.exp ((Complex.arg b0 : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I b0).symm
      have hexp : Complex.exp (-Complex.I * (φ : ℂ)) *
          Complex.exp ((Complex.arg a0 : ℂ) * Complex.I) =
          -Complex.exp ((Complex.arg b0 : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        have harg : -Complex.I * (φ : ℂ) + (Complex.arg a0 : ℂ) * Complex.I =
            (Complex.arg b0 : ℂ) * Complex.I + -((Real.pi : ℂ) * Complex.I) := by
          simp only [φ]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
        ring
      calc
        Complex.exp (-Complex.I * ↑φ) * ↑(nb0 / s) * a0 + ↑(na0 / s) * b0
          = Complex.exp (-Complex.I * ↑φ) * ↑(nb0 / s) *
              (↑na0 * Complex.exp (↑(Complex.arg a0) * Complex.I)) +
            ↑(na0 / s) * (↑nb0 * Complex.exp (↑(Complex.arg b0) * Complex.I)) := by
            rw [← ha_pol, ← hb_pol]
        _ = (Complex.exp (-Complex.I * ↑φ) * Complex.exp (↑(Complex.arg a0) * Complex.I)) *
              (↑(nb0 / s) * ↑na0) +
            Complex.exp (↑(Complex.arg b0) * Complex.I) * (↑(na0 / s) * ↑nb0) := by ring
        _ = -Complex.exp (↑(Complex.arg b0) * Complex.I) * (↑(nb0 / s) * ↑na0) +
            Complex.exp (↑(Complex.arg b0) * Complex.I) * (↑(na0 / s) * ↑nb0) := by
            rw [hexp]
        _ = 0 := by push_cast; ring
  · set nad : ℝ := ‖ad‖
    set nbd : ℝ := ‖bd‖
    let r : ℝ := Real.sqrt (nad ^ 2 + nbd ^ 2)
    have hr_pos : 0 < r := by
      apply Real.sqrt_pos.mpr
      by_contra hle
      push Not at hle
      have had0 : nad = 0 := by nlinarith [norm_nonneg ad, norm_nonneg bd]
      have hbd0 : nbd = 0 := by nlinarith [norm_nonneg ad, norm_nonneg bd]
      exact htop ⟨norm_eq_zero.mp had0, norm_eq_zero.mp hbd0⟩
    let θ : ℝ := Real.arccos (nad / r)
    let φ : ℝ := Complex.arg ad - Complex.arg bd
    have har_le : nad / r ≤ 1 := by
      rw [div_le_one hr_pos]
      exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg bd])
    have hcos : Real.cos θ = nad / r :=
      Real.cos_arccos (by linarith [div_nonneg (norm_nonneg ad) hr_pos.le]) har_le
    have hsin : Real.sin θ = nbd / r := by
      rw [Real.sin_arccos]
      have hsq : 1 - (nad / r) ^ 2 = (nbd / r) ^ 2 := by
        have hr2 : r ^ 2 = nad ^ 2 + nbd ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hr_pos.ne']
        linarith
      rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg bd) hr_pos.le)]
    have had_pol : ad = (nad : ℂ) * Complex.exp ((Complex.arg ad : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I ad).symm
    have hbd_pol : bd = (nbd : ℂ) * Complex.exp ((Complex.arg bd : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I bd).symm
    have hstar_ad : star ad = (nad : ℂ) * Complex.exp (-(Complex.arg ad : ℂ) * Complex.I) := by
      conv_lhs => rw [had_pol]
      rw [star_mul', star_exp_mul_I, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hstar_bd : star bd = (nbd : ℂ) * Complex.exp (-(Complex.arg bd : ℂ) * Complex.I) := by
      conv_lhs => rw [hbd_pol]
      rw [star_mul', star_exp_mul_I, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hcos_eq : Complex.exp (-Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) =
        Complex.exp ((Complex.arg bd : ℂ) * Complex.I) * star ad / (r : ℂ) := by
      rw [hcos, hstar_ad]
      have hexp : Complex.exp (-Complex.I * (φ : ℂ)) =
          Complex.exp ((Complex.arg bd : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg ad : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; simp only [φ]; push_cast; ring
      rw [hexp]; push_cast; ring
    have hsin_eq : (Real.sin θ : ℂ) =
        Complex.exp ((Complex.arg bd : ℂ) * Complex.I) * star bd / (r : ℂ) := by
      rw [hsin, hstar_bd]
      have hcancel : Complex.exp ((Complex.arg bd : ℂ) * Complex.I) *
          ((nbd : ℂ) * Complex.exp (-(Complex.arg bd : ℂ) * Complex.I)) = (nbd : ℂ) := by
        calc
          Complex.exp (↑(Complex.arg bd) * Complex.I) *
              (↑nbd * Complex.exp (-↑(Complex.arg bd) * Complex.I))
            = ↑nbd * (Complex.exp (↑(Complex.arg bd) * Complex.I) *
                Complex.exp (-↑(Complex.arg bd) * Complex.I)) := by ring
          _ = ↑nbd * 1 := by rw [← Complex.exp_add]; simp
          _ = ↑nbd := mul_one _
      rw [hcancel]; push_cast; rfl
    refine ⟨θ, φ, ?_, ?_⟩
    · rw [hcos_eq, hsin_eq]
      have hconj_orth : star ad * a0 + star bd * b0 = 0 := by
        have h := congrArg star horth
        simpa [star_add, star_mul, mul_comm] using h
      calc
        Complex.exp (↑(Complex.arg bd) * Complex.I) * star ad / ↑r * a0 +
          Complex.exp (↑(Complex.arg bd) * Complex.I) * star bd / ↑r * b0
          = (Complex.exp (↑(Complex.arg bd) * Complex.I) / ↑r) * (star ad * a0 + star bd * b0) := by
            ring
        _ = 0 := by rw [hconj_orth, mul_zero]
    · rw [hcos, hsin]
      have hexp : Complex.exp (-Complex.I * (φ : ℂ)) *
          Complex.exp ((Complex.arg ad : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg bd : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; simp only [φ]; push_cast; ring
      calc
        Complex.exp (-Complex.I * ↑φ) * ↑(nbd / r) * ad - ↑(nad / r) * bd
          = Complex.exp (-Complex.I * ↑φ) * ↑(nbd / r) *
              (↑nad * Complex.exp (↑(Complex.arg ad) * Complex.I)) -
            ↑(nad / r) * (↑nbd * Complex.exp (↑(Complex.arg bd) * Complex.I)) := by
            rw [← had_pol, ← hbd_pol]
        _ = (Complex.exp (-Complex.I * ↑φ) * Complex.exp (↑(Complex.arg ad) * Complex.I)) *
              (↑(nbd / r) * ↑nad) -
            Complex.exp (↑(Complex.arg bd) * Complex.I) * (↑(nad / r) * ↑nbd) := by ring
        _ = 0 := by rw [hexp]; push_cast; ring

/-- **Polynomial GQSP Synthesis**:
Any pair of complex polynomials `(P, Q)` of degree at most `d` satisfying
`‖P(e^{ix})‖² + ‖Q(e^{ix})‖² = 1` for all `x : ℝ` is the first column of a degree-`d` GQSP
polynomial matrix `gqspPoly2x2 d θ φ lam z`. -/
theorem gqsp_poly_pair :
    ∀ d : ℕ, ∀ P Q : ℂ[X], P.natDegree ≤ d → Q.natDegree ≤ d →
      (∀ x : ℝ,
        ‖P.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 +
          ‖Q.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 = 1) →
      ∃ (θ φ : Fin (d + 1) → ℝ) (lam : ℝ),
        ∀ z : ℂ,
          gqspPoly2x2 d θ φ lam z 0 0 = P.eval z ∧
          gqspPoly2x2 d θ φ lam z 1 0 = Q.eval z := by
  intro d
  induction d with
  | zero =>
    intro P Q hP hQ hnorm
    have hP0 : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
    have hQ0 : Q = Polynomial.C (Q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)
    have h0 := hnorm 0
    rw [hP0, hQ0, Polynomial.eval_C, Polynomial.eval_C] at h0
    rcases exists_su2_first_col h0 with ⟨θ0, φ0, lam, h1, h2⟩
    refine ⟨fun _ => θ0, fun _ => φ0, lam, fun z => ?_⟩
    rw [gqspPoly2x2, hP0, hQ0, Polynomial.eval_C, Polynomial.eval_C]
    exact ⟨h1, h2⟩
  | succ d ih =>
    intro P Q hP hQ hnorm
    have hpoly_id : P * polyRecipConj (d + 1) P + Q * polyRecipConj (d + 1) Q =
        Polynomial.X ^ (d + 1) := by
      refine poly_eq_of_eval_unitCircle fun x => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        eval_polyRecipConj_unit hP x, eval_polyRecipConj_unit hQ x, ← Complex.exp_nat_mul]
      rw [show ((d + 1 : ℕ) : ℂ) * ((x : ℂ) * Complex.I) =
          ((d + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I by ring]
      have h1 : P.eval (Complex.exp ((x : ℂ) * Complex.I)) *
          (Complex.exp (((d + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I) *
            star (P.eval (Complex.exp ((x : ℂ) * Complex.I)))) +
          Q.eval (Complex.exp ((x : ℂ) * Complex.I)) *
          (Complex.exp (((d + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I) *
            star (Q.eval (Complex.exp ((x : ℂ) * Complex.I)))) =
          Complex.exp (((d + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I) *
            (((‖P.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 +
              ‖Q.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj',
          ← Complex.mul_conj']
        simp only [Complex.star_def]
        ring
      rw [h1, hnorm x, Complex.ofReal_one, mul_one]
    have horth : P.coeff (d + 1) * star (P.coeff 0) + Q.coeff (d + 1) * star (Q.coeff 0) = 0 := by
      have hc := congrArg (fun p : ℂ[X] => p.coeff (2 * (d + 1))) hpoly_id
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow] at hc
      have hne_deg : 2 * (d + 1) ≠ d + 1 := by omega
      simp only [hne_deg, ↓reduceIte] at hc
      have htop_prod : ∀ A : ℂ[X], A.natDegree ≤ d + 1 →
          (A * polyRecipConj (d + 1) A).coeff (2 * (d + 1)) = A.coeff (d + 1) * star (A.coeff 0) :=
        fun A hA => by
          rw [Polynomial.coeff_mul]
          rw [Finset.sum_eq_single (d + 1, d + 1)]
          · rw [coeff_polyRecipConj]
            simp
          · intro p hp hne
            have hsum : p.1 + p.2 = 2 * (d + 1) := Finset.mem_antidiagonal.mp hp
            by_cases h1 : p.1 > d + 1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA h1), zero_mul]
            · have h2 : ¬(p.2 ≤ d + 1) := by
                intro hle
                have : p.1 = d + 1 ∧ p.2 = d + 1 := by omega
                exact hne (Prod.ext this.1 this.2)
              rw [coeff_polyRecipConj]
              simp [h2]
          · intro hmem
            exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
      rw [htop_prod P hP, htop_prod Q hQ] at hc
      exact hc
    rcases exists_rotation_step horth with ⟨θd, φd, hbot, htop⟩
    let c00 : ℂ := Complex.exp (-Complex.I * (φd : ℂ)) * (Real.cos θd : ℂ)
    let c01 : ℂ := (Real.sin θd : ℂ)
    let c10 : ℂ := Complex.exp (-Complex.I * (φd : ℂ)) * (Real.sin θd : ℂ)
    let c11 : ℂ := -(Real.cos θd : ℂ)
    let P' : ℂ[X] := Polynomial.C c00 * P + Polynomial.C c01 * Q
    let Q' : ℂ[X] := Polynomial.C c10 * P + Polynomial.C c11 * Q
    have hP'_zero : P'.eval 0 = 0 := by
      simp only [P', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, c00, c01,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact hbot
    rcases Polynomial.dvd_iff_isRoot.mpr hP'_zero with ⟨P₁, hP₁⟩
    rw [map_zero, sub_zero] at hP₁
    have hP'_deg : P'.natDegree ≤ d + 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_C_mul_le _ _ |>.trans hP)
        (Polynomial.natDegree_C_mul_le _ _ |>.trans hQ))
    have hP₁_deg : P₁.natDegree ≤ d := by
      by_cases h0 : P₁ = 0
      · simp [h0]
      · have hsum : P'.natDegree = 1 + P₁.natDegree := by
          rw [hP₁, Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
        omega
    have hQ'_deg_le : Q'.natDegree ≤ d + 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_C_mul_le _ _ |>.trans hP)
        (Polynomial.natDegree_C_mul_le _ _ |>.trans hQ))
    have hQ'_top : Q'.coeff (d + 1) = 0 := by
      simp only [Q', Polynomial.coeff_add, Polynomial.coeff_C_mul, c10, c11, neg_mul]
      simpa [sub_eq_add_neg] using htop
    have hQ'_deg : Q'.natDegree ≤ d := by
      by_cases h0 : Q' = 0
      · simp [h0]
      · have hne : Q'.natDegree ≠ d + 1 := fun heq =>
          Polynomial.leadingCoeff_ne_zero.mpr h0
            (by rw [Polynomial.leadingCoeff, heq]; exact hQ'_top)
        omega
    have hstep_norm : ∀ x : ℝ,
        ‖P₁.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 +
          ‖Q'.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 = 1 := by
      intro x
      set u : ℂ := Complex.exp ((x : ℂ) * Complex.I)
      have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I x
      have hP'u : P'.eval u = u * P₁.eval u := by
        rw [hP₁, Polynomial.eval_mul, Polynomial.eval_X]
      have hnormP₁ : ‖P₁.eval u‖ ^ 2 = ‖P'.eval u‖ ^ 2 := by
        rw [hP'u, norm_mul, hu_norm, one_mul]
      rw [hnormP₁]
      set p := P.eval u
      set q := Q.eval u
      have hcalc : ((‖P'.eval u‖ ^ 2 + ‖Q'.eval u‖ ^ 2 : ℝ) : ℂ) =
          ((‖p‖ ^ 2 + ‖q‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj', P', Q',
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, c00,
          c01, c10, c11, map_add, map_mul, map_neg, Complex.conj_ofReal]
        have hexp_conj : starRingEnd ℂ (Complex.exp (-Complex.I * (φd : ℂ))) =
            Complex.exp (Complex.I * (φd : ℂ)) := by
          rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
        have hexp_mul : Complex.exp (-Complex.I * (φd : ℂ)) * Complex.exp (Complex.I * (φd : ℂ)) =
            1 := by
          rw [← Complex.exp_add]; simp
        have hcs : ((Real.cos θd : ℂ) ^ 2 + (Real.sin θd : ℂ) ^ 2) = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq θd
        rw [hexp_conj]
        calc
          (Complex.exp (-Complex.I * ↑φd) * ↑(Real.cos θd) * p + ↑(Real.sin θd) * q) *
              (Complex.exp (Complex.I * ↑φd) * ↑(Real.cos θd) * (starRingEnd ℂ) p +
                ↑(Real.sin θd) * (starRingEnd ℂ) q) +
            (Complex.exp (-Complex.I * ↑φd) * ↑(Real.sin θd) * p + -↑(Real.cos θd) * q) *
              (Complex.exp (Complex.I * ↑φd) * ↑(Real.sin θd) * (starRingEnd ℂ) p +
                -↑(Real.cos θd) * (starRingEnd ℂ) q)
            = (Complex.exp (-Complex.I * ↑φd) * Complex.exp (Complex.I * ↑φd)) *
                ((Real.cos θd : ℂ) ^ 2 + (Real.sin θd : ℂ) ^ 2) * (p * (starRingEnd ℂ) p) +
              ((Real.cos θd : ℂ) ^ 2 + (Real.sin θd : ℂ) ^ 2) * (q * (starRingEnd ℂ) q) := by ring
          _ = p * (starRingEnd ℂ) p + q * (starRingEnd ℂ) q := by rw [hexp_mul, hcs]; ring
      have hreal := Complex.ofReal_injective hcalc
      rw [hreal]
      exact hnorm x
    rcases ih P₁ Q' hP₁_deg hQ'_deg hstep_norm with ⟨θ', φ', lam, hih⟩
    let θ : Fin (d + 2) → ℝ := Fin.snoc θ' θd
    let φ : Fin (d + 2) → ℝ := Fin.snoc φ' φd
    refine ⟨θ, φ, lam, fun z => ?_⟩
    have hlast_θ : θ (Fin.last (d + 1)) = θd := Fin.snoc_last _ _
    have hlast_φ : φ (Fin.last (d + 1)) = φd := Fin.snoc_last _ _
    have hcast_θ : (fun i : Fin (d + 1) => θ i.castSucc) = θ' := by
      ext i; exact Fin.snoc_castSucc _ _ i
    have hcast_φ : (fun i : Fin (d + 1) => φ i.castSucc) = φ' := by
      ext i; exact Fin.snoc_castSucc _ _ i
    have hM := hih z
    have hcs : ((Real.cos θd : ℂ) ^ 2 + (Real.sin θd : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θd
    have hexp_mul : Complex.exp (Complex.I * (φd : ℂ)) * Complex.exp (-Complex.I * (φd : ℂ)) =
        1 := by
      rw [← Complex.exp_add]; simp
    have hP'z : z * P₁.eval z = c00 * P.eval z + c01 * Q.eval z := by
      have := congrArg (Polynomial.eval z) hP₁
      simp only [P', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at this
      exact this.symm
    have hQ'z : Q'.eval z = c10 * P.eval z + c11 * Q.eval z := by
      simp only [Q', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    constructor
    · simp only [gqspPoly2x2, hlast_θ, hlast_φ, hcast_θ, hcast_φ, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, su2Rotation_zero_zero, su2Rotation_zero_one,
        zero_add, hM.1, hM.2]
      simp only [mul_zero, add_zero, mul_one, zero_add]
      calc
        Complex.exp (Complex.I * ↑φd) * ↑(Real.cos θd) * z * P₁.eval z +
          Complex.exp (Complex.I * ↑φd) * ↑(Real.sin θd) * Q'.eval z
          = Complex.exp (Complex.I * ↑φd) * ↑(Real.cos θd) * (z * P₁.eval z) +
            Complex.exp (Complex.I * ↑φd) * ↑(Real.sin θd) * Q'.eval z := by ring
        _ = Complex.exp (Complex.I * ↑φd) * ↑(Real.cos θd) * (c00 * P.eval z + c01 * Q.eval z) +
            Complex.exp (Complex.I * ↑φd) * ↑(Real.sin θd) * (c10 * P.eval z + c11 * Q.eval z) := by
            rw [hP'z, hQ'z]
        _ = (Complex.exp (Complex.I * ↑φd) * Complex.exp (-Complex.I * ↑φd)) *
              ((Real.cos θd : ℂ) ^ 2 + (Real.sin θd : ℂ) ^ 2) * P.eval z := by
            simp only [c00, c01, c10, c11]; ring
        _ = P.eval z := by rw [hexp_mul, hcs, one_mul, one_mul]
    · simp only [gqspPoly2x2, hlast_θ, hlast_φ, hcast_θ, hcast_φ, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, su2Rotation_one_zero, su2Rotation_one_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hM.1, hM.2]
      simp only [add_zero, mul_one, zero_add]
      calc
        ↑(Real.sin θd) * z * P₁.eval z + -↑(Real.cos θd) * Q'.eval z
          = ↑(Real.sin θd) * (z * P₁.eval z) + -↑(Real.cos θd) * Q'.eval z := by ring
        _ = ↑(Real.sin θd) * (c00 * P.eval z + c01 * Q.eval z) +
            -↑(Real.cos θd) * (c10 * P.eval z + c11 * Q.eval z) := by
            rw [hP'z, hQ'z]
        _ = ((Real.cos θd : ℂ) ^ 2 + (Real.sin θd : ℂ) ^ 2) * Q.eval z := by
            simp only [c00, c01, c10, c11]; ring
        _ = Q.eval z := by rw [hcs, one_mul]

/-! ### Part 3: Lifting to Unitary Matrices and Theorem 1 (`thm:GQSP`) -/

private def gqspPolyMat {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) :
    ∀ (d : ℕ), (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ → Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ
  | 0, θ, φ, lam => gqspRotation (θ 0) (φ 0) lam
  | d + 1, θ, φ, lam =>
      gqspRotation (θ (Fin.last (d + 1))) (φ (Fin.last (d + 1))) 0 * ctrlU U *
        gqspPolyMat U d (fun i => θ i.castSucc) (fun i => φ i.castSucc) lam

private theorem gqspPolyMat_eq_block2x2_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) :
    ∀ (d : ℕ) (θ φ : Fin (d + 1) → ℝ) (lam : ℝ),
      ∃ A B C D : ℂ[X],
        (∀ z : ℂ,
          A.eval z = gqspPoly2x2 d θ φ lam z 0 0 ∧
          B.eval z = gqspPoly2x2 d θ φ lam z 0 1 ∧
          C.eval z = gqspPoly2x2 d θ φ lam z 1 0 ∧
          D.eval z = gqspPoly2x2 d θ φ lam z 1 1) ∧
        gqspPolyMat U d θ φ lam =
          block2x2 (Polynomial.aeval U A) (Polynomial.aeval U B)
            (Polynomial.aeval U C) (Polynomial.aeval U D) := by
  intro d
  induction d with
  | zero =>
    intro θ φ lam
    let R := su2Rotation (θ 0) (φ 0) lam
    refine ⟨Polynomial.C (R 0 0), Polynomial.C (R 0 1),
      Polynomial.C (R 1 0), Polynomial.C (R 1 1), fun z => by simp [gqspPoly2x2, R], ?_⟩
    rw [gqspPolyMat, gqspRotation_eq_block2x2]
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, R]
  | succ d ih =>
    intro θ φ lam
    rcases ih (fun i => θ i.castSucc) (fun i => φ i.castSucc) lam with ⟨A, B, C, D, hpoly, hmat⟩
    let R := su2Rotation (θ (Fin.last (d + 1))) (φ (Fin.last (d + 1))) 0
    refine ⟨Polynomial.C (R 0 0) * Polynomial.X * A + Polynomial.C (R 0 1) * C,
      Polynomial.C (R 0 0) * Polynomial.X * B + Polynomial.C (R 0 1) * D,
      Polynomial.C (R 1 0) * Polynomial.X * A + Polynomial.C (R 1 1) * C,
      Polynomial.C (R 1 0) * Polynomial.X * B + Polynomial.C (R 1 1) * D, ?_, ?_⟩
    · intro z
      rcases hpoly z with ⟨hA, hB, hC, hD⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp only [gqspPoly2x2, R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          hA, hB, hC, hD]; ring)
    · rw [gqspPolyMat, hmat, gqspRotation_eq_block2x2, ctrlU_eq_block2x2,
        block2x2_mul, block2x2_mul]
      simp only [R, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, mul_zero, add_zero, zero_add, mul_one,
        smul_mul_assoc, one_mul]

private theorem gqspPolyMat_eq_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (d : ℕ) (θ φ : Fin (d + 1) → ℝ) (lam : ℝ) :
    gqspPolyMat U d θ φ lam =
      (List.ofFn fun j : Fin d =>
          gqspRotation (θ ⟨1 + j.val, by omega⟩) (φ ⟨1 + j.val, by omega⟩) 0 *
            ctrlU U).reverse.prod *
        gqspRotation (θ ⟨0, by omega⟩) (φ ⟨0, by omega⟩) lam := by
  induction d with
  | zero =>
    simp [gqspPolyMat]
  | succ d ih =>
    rw [gqspPolyMat, ih, ← mul_assoc]
    congr 1
    have hlist : (List.ofFn fun j : Fin (d + 1) =>
        gqspRotation (ι := ι) (θ ⟨1 + j.val, by omega⟩) (φ ⟨1 + j.val, by omega⟩) 0 * ctrlU U) =
        (List.ofFn fun j : Fin d =>
          gqspRotation (ι := ι) (θ ⟨1 + j.val, by omega⟩) (φ ⟨1 + j.val, by omega⟩) 0 * ctrlU U) ++
          [gqspRotation (ι := ι) (θ (Fin.last (d + 1))) (φ (Fin.last (d + 1))) 0 * ctrlU U] := by
      rw [List.ofFn_succ']
      have hlast : (⟨1 + d, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := by
        ext; simp [Nat.add_comm]
      simp [hlast]
    rw [hlist, List.reverse_append, List.reverse_singleton, List.prod_append, List.prod_singleton]
    rfl

private theorem gqspCircuit_eq_shift_mul_gqspPolyMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k m : ℕ) (θ φ : Fin (k + m + 1) → ℝ) (lam : ℝ)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    gqspCircuit k m θ φ lam U =
      block2x2 (Uᴴ ^ k) 0 0 (Uᴴ ^ k) * gqspPolyMat U (k + m) θ φ lam := by
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hU_mul' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hU)
  have hW_ctrl : ctrlUAdj U = block2x2 Uᴴ 0 0 Uᴴ * ctrlU U := by
    rw [ctrlUAdj_eq_block2x2, ctrlU_eq_block2x2, block2x2_mul]
    simp [hU_mul]
  have hW_comm_rot : ∀ a b c : ℝ,
      gqspRotation (ι := ι) a b c * block2x2 Uᴴ 0 0 Uᴴ =
        block2x2 Uᴴ 0 0 Uᴴ * gqspRotation (ι := ι) a b c := by
    intro a b c
    rw [gqspRotation_eq_block2x2, block2x2_mul, block2x2_mul]
    simp
  have hW_comm_ctrl : ctrlU U * block2x2 Uᴴ 0 0 Uᴴ = block2x2 Uᴴ 0 0 Uᴴ * ctrlU U := by
    rw [ctrlU_eq_block2x2, block2x2_mul, block2x2_mul]
    simp [hU_mul, hU_mul']
  have hW_pow : ∀ r : ℕ, (block2x2 Uᴴ 0 0 Uᴴ) ^ r = block2x2 (Uᴴ ^ r) 0 0 (Uᴴ ^ r) := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, block2x2_one]
    | succ r ihr =>
      rw [pow_succ, ihr, block2x2_mul, pow_succ]
      simp
  have hpull : ∀ (L : List (ℝ × ℝ)),
      (L.map fun p => gqspRotation (ι := ι) p.1 p.2 0 * ctrlUAdj U).prod =
        (block2x2 Uᴴ 0 0 Uᴴ) ^ L.length *
          (L.map fun p => gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U).prod := by
    intro L
    induction L with
    | nil => simp
    | cons p ps ihL =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      rw [ihL, hW_ctrl]
      have hcomm1 : gqspRotation (ι := ι) p.1 p.2 0 * (block2x2 Uᴴ 0 0 Uᴴ * ctrlU U) =
          block2x2 Uᴴ 0 0 Uᴴ * (gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U) := by
        rw [← mul_assoc, hW_comm_rot, mul_assoc]
      have hcomm_pow : ∀ r : ℕ, (gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U) *
          (block2x2 Uᴴ 0 0 Uᴴ) ^ r =
          (block2x2 Uᴴ 0 0 Uᴴ) ^ r * (gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ, ← mul_assoc, ihr, mul_assoc, mul_assoc, hW_comm_ctrl, hcomm1, ← mul_assoc]
      calc
        gqspRotation (ι := ι) p.1 p.2 0 * (block2x2 Uᴴ 0 0 Uᴴ * ctrlU U) *
            ((block2x2 Uᴴ 0 0 Uᴴ) ^ ps.length *
              (ps.map fun p => gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U).prod)
          = block2x2 Uᴴ 0 0 Uᴴ * ((gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U) *
              (block2x2 Uᴴ 0 0 Uᴴ) ^ ps.length) *
              (ps.map fun p => gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U).prod := by
            rw [hcomm1]; simp only [mul_assoc]
        _ = block2x2 Uᴴ 0 0 Uᴴ * (block2x2 Uᴴ 0 0 Uᴴ) ^ ps.length *
              (gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U *
                (ps.map fun p => gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U).prod) := by
            rw [hcomm_pow]; simp only [mul_assoc]
  rw [gqspCircuit, gqspPolyMat_eq_list_prod]
  let L₁ : List (ℝ × ℝ) := (List.ofFn fun j : Fin k =>
    (θ ⟨m + 1 + j.val, by omega⟩, φ ⟨m + 1 + j.val, by omega⟩)).reverse
  have hL₁_eq : (List.ofFn fun j : Fin k =>
      gqspRotation (ι := ι) (θ ⟨m + 1 + j.val, by omega⟩) (φ ⟨m + 1 + j.val, by omega⟩) 0 *
        ctrlUAdj U).reverse =
      L₁.map fun p => gqspRotation (ι := ι) p.1 p.2 0 * ctrlUAdj U := by
    simp [L₁, List.map_reverse, List.map_ofFn, Function.comp_def]
  have hL₁_ctrl : L₁.map (fun p => gqspRotation (ι := ι) p.1 p.2 0 * ctrlU U) =
      (List.ofFn fun j : Fin k =>
        gqspRotation (ι := ι) (θ ⟨m + 1 + j.val, by omega⟩) (φ ⟨m + 1 + j.val, by omega⟩) 0 *
          ctrlU U).reverse := by
    simp [L₁, List.map_reverse, List.map_ofFn, Function.comp_def]
  have hL₁_len : L₁.length = k := by simp [L₁]
  rw [hL₁_eq, hpull L₁, hL₁_len, hW_pow, hL₁_ctrl]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, ← List.prod_append]
  congr 1
  rw [← List.reverse_append]
  congr 1
  congr 1
  refine List.ext_getElem (by simp [Nat.add_comm]) fun i hi₁ hi₂ => ?_
  rw [List.getElem_append]
  simp only [List.length_ofFn, List.getElem_ofFn]
  split_ifs with hlt
  · rfl
  · congr 1; congr 1 <;> (congr 1; ext; dsimp; omega)

/-- **Theorem 1 (`thm:GQSP`, `main.tex:142-159`)**:
For any Laurent polynomial `P(x) = ∑_{n=-k}^m a_n x^n` (`P : LaurentPolynomial ℂ` supported in
`[-k, m]`) satisfying `‖P(e^{ix})‖² ≤ 1` for all `x : ℝ`, there exist angles
`θ, φ : Fin (k + m + 1) → ℝ` and `λ : ℝ` such that for every finite-dimensional unitary matrix
`U ∈ Matrix.unitaryGroup ι ℂ`, the top-left `(0, 0)` block of the GQSP circuit `gqspCircuit`
equals `P(U)`. -/
theorem gqsp_laurent_representation (k m : ℕ) (P : LaurentPolynomial ℂ)
    (hsupp : ∀ n ∈ P.coeff.support, -(k : ℤ) ≤ n ∧ n ≤ m)
    (hbound : ∀ x : ℝ, ‖evalLaurentUnitCircle P x‖ ^ 2 ≤ 1) :
    ∃ (θ φ : Fin (k + m + 1) → ℝ) (lam : ℝ),
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ),
        U ∈ Matrix.unitaryGroup ι ℂ →
        topLeftBlock (gqspCircuit k m θ φ lam U) = evalLaurentAtUnitary U P := by
  let Ptilde : ℂ[X] :=
    ∑ j ∈ Finset.range (k + m + 1), Polynomial.C (P.coeff ((j : ℤ) - k)) * Polynomial.X ^ j
  have hPtilde_deg : Ptilde.natDegree ≤ k + m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj' : j ≤ k + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hj'
  have hPtilde_unit : ∀ x : ℝ,
      Ptilde.eval (Complex.exp ((x : ℂ) * Complex.I)) =
        Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * evalLaurentUnitCircle P x := by
    intro x
    rw [evalLaurentUnitCircle_eq, Finset.mul_sum]
    have hev : Ptilde.eval (Complex.exp ((x : ℂ) * Complex.I)) =
        ∑ j ∈ Finset.range (k + m + 1),
          P.coeff ((j : ℤ) - k) * Complex.exp ((x : ℂ) * Complex.I) ^ j := by
      have h := map_sum (Polynomial.evalRingHom (Complex.exp ((x : ℂ) * Complex.I)))
        (fun j : ℕ => Polynomial.C (P.coeff ((j : ℤ) - k)) * Polynomial.X ^ j)
        (Finset.range (k + m + 1))
      simpa only [Ptilde, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using h
    rw [hev]
    have hsub : P.coeff.support ⊆
        (Finset.range (k + m + 1)).image (fun j : ℕ => (j : ℤ) - k) := by
      intro n hn
      rcases hsupp n hn with ⟨hlo, hhi⟩
      refine Finset.mem_image.mpr ⟨(n + k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    rw [Finset.sum_subset hsub (fun n _ hnot => by
      have h0 : P.coeff n = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [h0])]
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul]
    calc
      P.coeff ((j : ℤ) - k) * Complex.exp ((j : ℂ) * ((x : ℂ) * Complex.I))
        = P.coeff ((j : ℤ) - k) * (Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * (x : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) *
            (P.coeff ((j : ℤ) - k) * Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * (x : ℂ) * Complex.I)) :=
          by ring
  have hPtilde_bound : ∀ x : ℝ,
      ‖Ptilde.eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 ≤ 1 := by
    intro x
    rw [hPtilde_unit x, norm_mul,
      show ‖Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)‖ = 1 by
        rw [show (k : ℂ) * (x : ℂ) * Complex.I = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I ((k : ℝ) * x),
      one_mul]
    exact hbound x
  rcases fejer_riesz_unitCircle hPtilde_deg hPtilde_bound with ⟨Q, hQdeg, hPQ⟩
  rcases gqsp_poly_pair (k + m) Ptilde Q hPtilde_deg hQdeg hPQ with ⟨θ, φ, lam, hpair⟩
  refine ⟨θ, φ, lam, fun {ι} _ _ U hU => ?_⟩
  rw [gqspCircuit_eq_shift_mul_gqspPolyMat k m θ φ lam hU]
  rcases gqspPolyMat_eq_block2x2_aeval U (k + m) θ φ lam with ⟨A, B, C, D, hABCD, hmat⟩
  have hA_eq : A = Ptilde := by
    refine Polynomial.funext fun z => ?_
    rw [(hABCD z).1, (hpair z).1]
  rw [hmat, block2x2_mul, topLeftBlock_block2x2, zero_mul, add_zero, hA_eq]
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hcancel : ∀ r : ℕ, Uᴴ ^ r * U ^ r = 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc Uᴴ U, hU_mul, one_mul, ihr]
  have hpow_shift : ∀ j : ℕ, Uᴴ ^ k * U ^ j =
      if 0 ≤ (j : ℤ) - k then U ^ ((j : ℤ) - k).toNat else Uᴴ ^ (-((j : ℤ) - k)).toNat := by
    intro j
    by_cases hjk : k ≤ j
    · have hnonneg : (0 : ℤ) ≤ (j : ℤ) - k := by omega
      simp only [hnonneg, ↓reduceIte]
      have hto : ((j : ℤ) - k).toNat = j - k := by omega
      rw [hto]
      conv_lhs => rw [show j = k + (j - k) by omega]
      rw [pow_add, ← mul_assoc, hcancel k, one_mul]
    · have hneg : ¬((0 : ℤ) ≤ (j : ℤ) - k) := by omega
      simp only [hneg, ↓reduceIte]
      have hto : (-((j : ℤ) - k)).toNat = k - j := by omega
      rw [hto]
      conv_lhs => rw [show k = (k - j) + j by omega]
      rw [pow_add, mul_assoc, hcancel j, mul_one]
  simp only [Ptilde, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
    Algebra.algebraMap_eq_smul_one, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, one_mul,
    hpow_shift]
  rw [evalLaurentAtUnitary]
  have hsub : P.coeff.support ⊆
      (Finset.range (k + m + 1)).image (fun j : ℕ => (j : ℤ) - k) := by
    intro n hn
    rcases hsupp n hn with ⟨hlo, hhi⟩
    refine Finset.mem_image.mpr ⟨(n + k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  rw [Finset.sum_subset hsub (fun n _ hnot => by
    have h0 : P.coeff n = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [h0])]
  rw [Finset.sum_image (fun a _ b _ hab => by omega)]

end Papers.arxiv_2404_05810

end
