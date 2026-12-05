module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Moles, "Non-Abelian extensions of
   degree $p^3$ and $p^4$ in characteristic $p>2$", arXiv:2403.02442 (v1),
   https://arxiv.org/abs/2403.02442v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Witt Polynomials, Trace-One Normalizers, and Artin–Schreier Automorphism Lifting

This module constructs the quadratic binomial polynomial $\binom{x}{2}$ in odd characteristic, the
level-$1$ and level-$2$ Witt polynomials $C_1, D_1, C_2, D_2$ over $\mathbb{Z}$ and
$\mathbb{F}_p$, their Artin–Schreier cocycle and trace-one identities in characteristic $p$, and a
tower automorphism-extension construction for simple Artin–Schreier steps. All results are proved
under standard Lean axioms.

## Main declarations

* `binomTwoPoly`, `binomTwoPoly_def`, `binomTwoEval`, `binomTwoEval_def`, `map_binomTwoEval`,
  `two_mul_binomTwoEval`, `binomTwoEval_add_one_sub`: $\binom{x}{2} = 2^{-1} x (x - 1)$ in
  characteristic $p \neq 2$, ring-homomorphism naturality, and $\binom{x + 1}{2} - \binom{x}{2} =
  x$.
* `wittC₁Int`, `wittC₁Int_def`, `wittD₁BivarInt`, `wittD₁BivarInt_def`, `wittD₁Int`,
  `wittD₁Int_def`, `wittC₁Poly`, `wittC₁Poly_def`, `wittD₁BivarPoly`, `wittD₁BivarPoly_def`,
  `wittD₁Poly`, `wittD₁Poly_def`, `wittC₁Eval`, `wittC₁Eval_def`, `wittD₁Eval`, `wittD₁Eval_def`:
  level-$1$ Witt polynomials over $\mathbb{Z}$ and $\mathrm{ZMod}\, p$, exact numerator
  equations, binomial expansions, and characteristic-$p$ evaluations.
* `sum_range_wittC₁Eval_add_natCast`, `wp_wittC₁Eval`, `trace_wittC₁Eval_eq_one`,
  `sum_pow_aut_wittC₁Eval_eq_one`, `wp_wittC₁Eval_eq_sub_wittD₁Eval`, `lemma_2_1`: trace-one and
  Artin–Schreier shift identities for $C_1, D_1$ in cyclic degree-$p$ Galois extensions.
* `wittD₂ParamInt`, `wittD₂ParamInt_def`, `wittC₂Int`, `wittC₂Int_def`, `wittD₂Int`,
  `wittD₂Int_def`, `wittD₂ParamPoly`, `wittD₂ParamPoly_def`, `wittC₂Poly`, `wittC₂Poly_def`,
  `wittD₂Poly`, `wittD₂Poly_def`, `wittC₂Eval`, `wittC₂Eval_def`, `wittD₂Eval`, `wittD₂Eval_def`:
  level-$2$ Witt polynomials over $\mathbb{Z}$ and $\mathrm{ZMod}\, p$ and exact $p^2$ numerator
  equations.
* `sum_range_wittC₂Eval_eq_one`, `wp_wittC₂Eval`, `trace_wittC₂Eval_eq_one`,
  `sum_pow_aut_wittC₂Eval_eq_one`, `wp_wittC₂Eval_eq_sub_wittD₂Eval`, `lemma_3_2`: trace-one and
  Artin–Schreier shift identities for $C_2, D_2$ in cyclic degree-$p^2$ Galois extensions.
* `liftAutArtinSchreier`, `liftAutArtinSchreier_algebraMap`, `liftAutArtinSchreier_gen`,
  `eq_liftAutArtinSchreier_of_eq_on_base_and_gen`: lifting $\tau \in \mathrm{Gal}(E / K_0)$ across
  a simple Artin–Schreier step $L = E(x)$ (all inside `namespace Papers.arxiv_2403_02442`).

## Source correspondence

* `GaloisResearchPaper.tex`:
  * Section 1, Theorem 1.1: $D_1(x)$ (`wittD₁Int`, `wittD₁Poly`, `wittD₁Eval`, `mul_wittD₁Int`),
    $D_2(x_1, x_3)$ (`wittD₂ParamInt`, `wittD₂Int`, `wittD₂ParamPoly`, `wittD₂Poly`, `wittD₂Eval`,
    `p_sq_mul_wittD₂ParamInt`, `p_sq_mul_wittD₂Int`), and $\binom{x_1}{2}$ (`binomTwoPoly`,
    `binomTwoEval`, `two_mul_binomTwoEval`, `binomTwoEval_add_one_sub`).
  * Section 2, Lemma 2.1: `wittC₁Int`, `wittD₁BivarInt`, `wittC₁Poly`, `wittD₁BivarPoly`,
    `wittC₁Eval`, `wittC₁Poly_eq_neg_sum`, `wittD₁BivarPoly_eq_neg_sum`,
    `sum_range_wittC₁Eval_add_natCast`, `wp_wittC₁Eval`, `trace_wittC₁Eval_eq_one`,
    `sum_pow_aut_wittC₁Eval_eq_one`, `wp_wittC₁Eval_eq_sub_wittD₁Eval`, `lemma_2_1`.
  * Section 2–3 converse lifting steps: `liftAutArtinSchreier`,
    `liftAutArtinSchreier_algebraMap`, `liftAutArtinSchreier_gen`,
    `eq_liftAutArtinSchreier_of_eq_on_base_and_gen`.
  * Section 3, Lemma 3.2: `wittC₂Int`, `wittC₂Poly`, `wittC₂Eval`, `p_sq_mul_wittC₂Int`,
    `sum_range_wittC₂Eval_eq_one`, `wp_wittC₂Eval`, `trace_wittC₂Eval_eq_one`,
    `sum_pow_aut_wittC₂Eval_eq_one`, `wp_wittC₂Eval_eq_sub_wittD₂Eval`, `lemma_3_2`.

## Formalization Notes

None.
-/

public section

open Polynomial IntermediateField

namespace Papers.arxiv_2403_02442

/-! ### 1. Quadratic Binomial Polynomial in Odd Characteristic -/

/-- The quadratic binomial polynomial $\binom{X}{2} = 2^{-1} X (X - 1)$ over $\mathrm{ZMod}\, p$. -/
@[expose] noncomputable def binomTwoPoly (p : ℕ) : (ZMod p)[X] :=
  Polynomial.C ((2 : ZMod p)⁻¹) * (Polynomial.X * (Polynomial.X - 1))

/-- Explicit formula for `binomTwoPoly`. -/
theorem binomTwoPoly_def (p : ℕ) :
    binomTwoPoly p = Polynomial.C ((2 : ZMod p)⁻¹) * (Polynomial.X * (Polynomial.X - 1)) := rfl

/-- Evaluation of $\binom{x}{2}$ in any commutative ring $R$ of characteristic $p$. -/
@[expose] noncomputable def binomTwoEval (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x : R) : R :=
  (binomTwoPoly p).eval₂ (ZMod.castHom dvd_rfl R) x

/-- Explicit formula for `binomTwoEval` via `Polynomial.eval₂`. -/
theorem binomTwoEval_def (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x : R) :
    binomTwoEval p x = (binomTwoPoly p).eval₂ (ZMod.castHom dvd_rfl R) x := rfl

/-- Pointwise expansion of `binomTwoEval p x` in terms of `ZMod.cast`. -/
theorem binomTwoEval_apply (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x : R) :
    binomTwoEval p x = (ZMod.cast ((2 : ZMod p)⁻¹) : R) * (x * (x - 1)) := by
  simp [binomTwoEval, binomTwoPoly]

/-- Evaluating `binomTwoEval` at `0` yields `0`. -/
@[simp, grind =]
theorem binomTwoEval_zero (p : ℕ) {R : Type*} [CommRing R] [CharP R p] :
    binomTwoEval p (0 : R) = 0 := by simp [binomTwoEval_apply]

/-- Evaluating `binomTwoEval` at `1` yields `0`. -/
@[simp, grind =]
theorem binomTwoEval_one (p : ℕ) {R : Type*} [CommRing R] [CharP R p] :
    binomTwoEval p (1 : R) = 0 := by simp [binomTwoEval_apply]

/-- Ring homomorphisms between commutative rings of characteristic $p$ preserve `binomTwoEval`. -/
@[simp, grind =]
theorem map_binomTwoEval (p : ℕ) {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    (f : R →+* S) (x : R) :
    f (binomTwoEval p x) = binomTwoEval p (f x) := by
  rw [binomTwoEval_def, binomTwoEval_def, Polynomial.hom_eval₂]
  exact congrArg (fun g ↦ (binomTwoPoly p).eval₂ g (f x)) (RingHom.ext_zmod _ _)

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  rcases Nat.prime_two.eq_one_or_self_of_dvd p hdvd with hp1 | rfl
  · exact (Fact.out : Nat.Prime p).ne_one hp1
  · exact hp rfl

/-- In prime characteristic $p \neq 2$, twice $\binom{x}{2}$ equals $x (x - 1)$. -/
theorem two_mul_binomTwoEval {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {R : Type*} [CommRing R]
    [CharP R p] (x : R) :
    2 * binomTwoEval p x = x * (x - 1) := by
  have hmul : (2 : R) * (ZMod.cast ((2 : ZMod p)⁻¹) : R) = 1 := by
    rw [show (2 : R) = ZMod.castHom dvd_rfl R (2 : ZMod p) from (map_ofNat _ 2).symm,
      ← ZMod.castHom_apply (h := dvd_rfl) ((2 : ZMod p)⁻¹), ← map_mul,
      mul_inv_cancel₀ (two_ne_zero_zmod hp), map_one]
  rw [binomTwoEval_apply, ← mul_assoc, hmul, one_mul]

/-- Forward difference identity $\binom{x + 1}{2} - \binom{x}{2} = x$ in prime characteristic
$p \neq 2$. -/
@[simp, grind =]
theorem binomTwoEval_add_one_sub {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {R : Type*} [CommRing R]
    [CharP R p] (x : R) :
    binomTwoEval p (x + 1) - binomTwoEval p x = x := by
  have hinv : (ZMod.cast ((2 : ZMod p)⁻¹) : R) * 2 = 1 := by
    rw [show (2 : R) = ZMod.castHom dvd_rfl R (2 : ZMod p) from (map_ofNat _ 2).symm,
      ← ZMod.castHom_apply (h := dvd_rfl) ((2 : ZMod p)⁻¹), ← map_mul,
      inv_mul_cancel₀ (two_ne_zero_zmod hp), map_one]
  calc
    binomTwoEval p (x + 1) - binomTwoEval p x
      = (ZMod.cast ((2 : ZMod p)⁻¹) : R) * ((x + 1) * x - x * (x - 1)) := by
        simp only [binomTwoEval_apply, add_sub_cancel_right, ← mul_sub]
    _ = ((ZMod.cast ((2 : ZMod p)⁻¹) : R) * 2) * x := by ring
    _ = x := by rw [hinv, one_mul]

/-! ### 2. Level-1 Witt Polynomials $C_1$ and $D_1$ -/

/-- The level-$1$ Witt carry polynomial $C_1(X) = -\sum_{i=1}^{p-1} \frac{\binom{p}{i}}{p} X^i$
over $\mathbb{Z}$. -/
@[expose] noncomputable def wittC₁Int (p : ℕ) : ℤ[X] :=
  -∑ i ∈ Finset.Ico 1 p, Polynomial.C ((p.choose i / p : ℕ) : ℤ) * Polynomial.X ^ i

/-- Explicit formula for `wittC₁Int`. -/
theorem wittC₁Int_def (p : ℕ) :
    wittC₁Int p =
      -∑ i ∈ Finset.Ico 1 p, Polynomial.C ((p.choose i / p : ℕ) : ℤ) * Polynomial.X ^ i := rfl

/-- The bivariate level-$1$ Witt carry polynomial
$D_1(X_0, X_1) = -\sum_{i=1}^{p-1} \frac{\binom{p}{i}}{p} X_0^i X_1^{p-i}$ over $\mathbb{Z}$. -/
@[expose] noncomputable def wittD₁BivarInt (p : ℕ) : MvPolynomial (Fin 2) ℤ :=
  -∑ i ∈ Finset.Ico 1 p,
    MvPolynomial.C ((p.choose i / p : ℕ) : ℤ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (p - i)

/-- Explicit formula for `wittD₁BivarInt`. -/
theorem wittD₁BivarInt_def (p : ℕ) :
    wittD₁BivarInt p =
      -∑ i ∈ Finset.Ico 1 p,
        MvPolynomial.C ((p.choose i / p : ℕ) : ℤ) *
          MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (p - i) := rfl

/-- The univariate level-$1$ Witt polynomial $D_1(X) = D_1(X, X^p - X)$ over $\mathbb{Z}$. -/
@[expose] noncomputable def wittD₁Int (p : ℕ) : ℤ[X] :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ p - Polynomial.X] (wittD₁BivarInt p)

/-- Explicit formula for `wittD₁Int`. -/
theorem wittD₁Int_def (p : ℕ) :
    wittD₁Int p =
      MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ p - Polynomial.X] (wittD₁BivarInt p) := rfl

private lemma p_mul_div_choose_int {p i : ℕ} (hp : p.Prime) (hi : i ∈ Finset.Ico 1 p) :
    (p : ℤ) * ((p.choose i / p : ℕ) : ℤ) = (p.choose i : ℤ) := by
  rw [Finset.mem_Ico] at hi
  exact_mod_cast Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hi.2)

private lemma pow_add_prime_sub_eq_sum_Ico {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (a b : R) :
    a ^ p + b ^ p - (a + b) ^ p =
      -∑ i ∈ Finset.Ico 1 p, (p.choose i : R) * (a ^ i * b ^ (p - i)) := by
  have h1 : 1 ≤ p := hp.one_le
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, tsub_self, pow_zero,
    mul_one, mul_one]
  have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero, tsub_zero, one_mul, Nat.choose_zero_right,
    Nat.cast_one, mul_one, Finset.sum_congr rfl fun i _ ↦ mul_comm (a ^ i * b ^ (p - i)) _]
  ring

/-- Exact integer numerator identity $p \cdot D_1(X_0, X_1) = X_0^p + X_1^p - (X_0 + X_1)^p$. -/
theorem mul_wittD₁BivarInt (p : ℕ) [Fact p.Prime] :
    (p : MvPolynomial (Fin 2) ℤ) * wittD₁BivarInt p =
      MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ p - (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p := by
  rw [wittD₁BivarInt_def, mul_neg, Finset.mul_sum,
    pow_add_prime_sub_eq_sum_Ico (Fact.out : p.Prime)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcoeff := congrArg (MvPolynomial.C (σ := Fin 2))
    (p_mul_div_choose_int (Fact.out : p.Prime) hi)
  rw [map_mul] at hcoeff
  rw [show (p : MvPolynomial (Fin 2) ℤ) *
      (MvPolynomial.C ((p.choose i / p : ℕ) : ℤ) * MvPolynomial.X 0 ^ i *
        MvPolynomial.X 1 ^ (p - i)) =
      (MvPolynomial.C (p : ℤ) * MvPolynomial.C ((p.choose i / p : ℕ) : ℤ)) *
        (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (p - i)) by
      simp only [MvPolynomial.C_eq_natCast]; ring, hcoeff, MvPolynomial.C_eq_natCast]

/-- Exact integer numerator identity $p \cdot C_1(X) = X^p + 1 - (X + 1)^p$. -/
theorem mul_wittC₁Int (p : ℕ) [Fact p.Prime] :
    (p : ℤ[X]) * wittC₁Int p = Polynomial.X ^ p + 1 - (Polynomial.X + 1) ^ p := by
  rw [wittC₁Int_def, mul_neg, Finset.mul_sum]
  have hrhs := pow_add_prime_sub_eq_sum_Ico (Fact.out : p.Prime) (Polynomial.X : ℤ[X]) 1
  simp only [one_pow, mul_one] at hrhs
  rw [hrhs]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcoeff := congrArg Polynomial.C (p_mul_div_choose_int (Fact.out : p.Prime) hi)
  rw [map_mul] at hcoeff
  rw [show (p : ℤ[X]) * (Polynomial.C ((p.choose i / p : ℕ) : ℤ) * Polynomial.X ^ i) =
      (Polynomial.C (p : ℤ) * Polynomial.C ((p.choose i / p : ℕ) : ℤ)) * Polynomial.X ^ i by
      simp only [Polynomial.C_eq_natCast]; ring, hcoeff, Polynomial.C_eq_natCast]

/-- Exact integer numerator identity
$p \cdot D_1(X) = X^p + (X^p - X)^p - (X + (X^p - X))^p$. -/
theorem mul_wittD₁Int (p : ℕ) [Fact p.Prime] :
    (p : ℤ[X]) * wittD₁Int p =
      Polynomial.X ^ p + (Polynomial.X ^ p - Polynomial.X) ^ p -
        (Polynomial.X + (Polynomial.X ^ p - Polynomial.X)) ^ p := by
  have h := congrArg
    (MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ p - Polynomial.X] :
      MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℤ[X])
    (mul_wittD₁BivarInt p)
  simpa [wittD₁Int_def, map_mul, map_sub, map_add, map_pow] using h

private lemma aeval_one_wittD₁BivarInt (p : ℕ) :
    MvPolynomial.aeval ![Polynomial.X, 1] (wittD₁BivarInt p) = wittC₁Int p := by
  simp [wittD₁BivarInt_def, wittC₁Int_def, map_sum]

/-- Reduction of $C_1$ modulo $p$ in $(\mathrm{ZMod}\, p)[X]$. -/
@[expose] noncomputable def wittC₁Poly (p : ℕ) : (ZMod p)[X] :=
  (wittC₁Int p).map (Int.castRingHom (ZMod p))

/-- Explicit formula for `wittC₁Poly`. -/
theorem wittC₁Poly_def (p : ℕ) :
    wittC₁Poly p = (wittC₁Int p).map (Int.castRingHom (ZMod p)) := rfl

/-- Reduction of $D_1(X_0, X_1)$ modulo $p$ in $\mathrm{MvPolynomial}\, (\mathrm{Fin}\, 2)\,
(\mathrm{ZMod}\, p)$. -/
@[expose] noncomputable def wittD₁BivarPoly (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) (wittD₁BivarInt p)

/-- Explicit formula for `wittD₁BivarPoly`. -/
theorem wittD₁BivarPoly_def (p : ℕ) :
    wittD₁BivarPoly p = MvPolynomial.map (Int.castRingHom (ZMod p)) (wittD₁BivarInt p) := rfl

/-- Reduction of $D_1(X)$ modulo $p$ in $(\mathrm{ZMod}\, p)[X]$. -/
@[expose] noncomputable def wittD₁Poly (p : ℕ) : (ZMod p)[X] :=
  (wittD₁Int p).map (Int.castRingHom (ZMod p))

/-- Explicit formula for `wittD₁Poly`. -/
theorem wittD₁Poly_def (p : ℕ) :
    wittD₁Poly p = (wittD₁Int p).map (Int.castRingHom (ZMod p)) := rfl

/-- Explicit binomial sum formula for `wittC₁Poly`. -/
theorem wittC₁Poly_eq_neg_sum (p : ℕ) :
    wittC₁Poly p =
      -∑ i ∈ Finset.Ico 1 p, Polynomial.C ((p.choose i / p : ℕ) : ZMod p) * Polynomial.X ^ i := by
  simp only [wittC₁Poly_def, wittC₁Int_def, Polynomial.map_neg, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_natCast,
    Polynomial.C_eq_natCast]

/-- Explicit binomial sum formula for `wittD₁BivarPoly`. -/
theorem wittD₁BivarPoly_eq_neg_sum (p : ℕ) :
    wittD₁BivarPoly p = -∑ i ∈ Finset.Ico 1 p,
      MvPolynomial.C ((p.choose i / p : ℕ) : ZMod p) * MvPolynomial.X 0 ^ i *
        MvPolynomial.X 1 ^ (p - i) := by
  simp only [wittD₁BivarPoly_def, wittD₁BivarInt_def, map_neg, map_sum, map_mul,
    map_pow, MvPolynomial.map_X, map_natCast]

/-- Evaluation of the Witt polynomial $C_1(x)$ in a commutative ring $R$ of characteristic $p$. -/
@[expose] noncomputable def wittC₁Eval (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x : R) : R :=
  (wittC₁Poly p).eval₂ (ZMod.castHom dvd_rfl R) x

/-- Explicit formula for `wittC₁Eval`. -/
theorem wittC₁Eval_def (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x : R) :
    wittC₁Eval p x = (wittC₁Poly p).eval₂ (ZMod.castHom dvd_rfl R) x := rfl

/-- Evaluation of the Witt polynomial $D_1(x)$ in a commutative ring $R$ of characteristic $p$. -/
@[expose] noncomputable def wittD₁Eval (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x : R) : R :=
  (wittD₁Poly p).eval₂ (ZMod.castHom dvd_rfl R) x

/-- Explicit formula for `wittD₁Eval`. -/
theorem wittD₁Eval_def (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x : R) :
    wittD₁Eval p x = (wittD₁Poly p).eval₂ (ZMod.castHom dvd_rfl R) x := rfl

/-- Evaluating `wittC₁Eval` via the integer lift `wittC₁Int`. -/
theorem wittC₁Eval_eq_eval₂_int (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x : R) :
    wittC₁Eval p x = (wittC₁Int p).eval₂ (Int.castRingHom R) x := by
  rw [wittC₁Eval_def, wittC₁Poly_def, Polynomial.eval₂_map]
  exact congrArg (fun g ↦ (wittC₁Int p).eval₂ g x) (RingHom.ext_int _ _)

/-- Evaluating `wittD₁Eval` via the integer lift `wittD₁Int`. -/
theorem wittD₁Eval_eq_eval₂_int (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x : R) :
    wittD₁Eval p x = (wittD₁Int p).eval₂ (Int.castRingHom R) x := by
  rw [wittD₁Eval_def, wittD₁Poly_def, Polynomial.eval₂_map]
  exact congrArg (fun g ↦ (wittD₁Int p).eval₂ g x) (RingHom.ext_int _ _)

/-- Ring homomorphisms between commutative rings of characteristic $p$ preserve `wittC₁Eval`. -/
@[simp, grind =]
theorem map_wittC₁Eval (p : ℕ) {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    (f : R →+* S) (x : R) : f (wittC₁Eval p x) = wittC₁Eval p (f x) := by
  rw [wittC₁Eval_def, wittC₁Eval_def, Polynomial.hom_eval₂]
  exact congrArg (fun g ↦ (wittC₁Poly p).eval₂ g (f x)) (RingHom.ext_zmod _ _)

/-- Ring homomorphisms between commutative rings of characteristic $p$ preserve `wittD₁Eval`. -/
@[simp, grind =]
theorem map_wittD₁Eval (p : ℕ) {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    (f : R →+* S) (x : R) : f (wittD₁Eval p x) = wittD₁Eval p (f x) := by
  rw [wittD₁Eval_def, wittD₁Eval_def, Polynomial.hom_eval₂]
  exact congrArg (fun g ↦ (wittD₁Poly p).eval₂ g (f x)) (RingHom.ext_zmod _ _)

/-- Frobenius commutes with `wittC₁Eval` in prime characteristic $p$. -/
theorem wittC₁Eval_pow_char (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] (x : R) :
    (wittC₁Eval p x) ^ p = wittC₁Eval p (x ^ p) := map_wittC₁Eval p (frobenius R p) x

/-- Compatibility of `wittD₁Eval p x` with `wittD₁BivarPoly p` when $x^p - x = b$. -/
theorem wittD₁Eval_eq_bivar_of_pow_sub_eq (p : ℕ) {R : Type*} [CommRing R] [CharP R p] {x b : R}
    (hb : x ^ p - x = b) :
    wittD₁Eval p x = MvPolynomial.eval₂ (ZMod.castHom dvd_rfl R) ![x, b] (wittD₁BivarPoly p) := by
  rw [wittD₁Eval_eq_eval₂_int, wittD₁Int_def, wittD₁BivarPoly_def, MvPolynomial.eval₂_map,
    show (ZMod.castHom dvd_rfl R).comp (Int.castRingHom (ZMod p)) = algebraMap ℤ R from
      RingHom.ext_int _ _,
    show Int.castRingHom R = algebraMap ℤ R from RingHom.ext_int _ _,
    ← MvPolynomial.aeval_def, ← Polynomial.aeval_def]
  change (Polynomial.aeval x) ((MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ p - Polynomial.X])
      (wittD₁BivarInt p)) = MvPolynomial.aeval ![x, b] (wittD₁BivarInt p)
  rw [← AlgHom.comp_apply (Polynomial.aeval x), MvPolynomial.comp_aeval]
  exact DFunLike.congr_fun (congrArg MvPolynomial.aeval (by ext i; fin_cases i <;> simp [hb])) _

/-- Compatibility of `wittD₁Eval p (x + 1)` with `wittD₁BivarPoly p` when $x^p - x = b$ in prime
characteristic $p$. -/
theorem wittD₁Eval_add_one_eq_bivar_of_pow_sub_eq (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] {x b : R} (hb : x ^ p - x = b) :
    wittD₁Eval p (x + 1) =
      MvPolynomial.eval₂ (ZMod.castHom dvd_rfl R) ![x + 1, b] (wittD₁BivarPoly p) :=
  wittD₁Eval_eq_bivar_of_pow_sub_eq p (by rw [add_pow_char, one_pow, add_sub_add_right_eq_sub, hb])

private lemma p_dvd_sum_range_wittC₁Int_sub_one (p : ℕ) [Fact p.Prime] :
    (p : ℤ[X]) ∣
      (∑ j ∈ Finset.range p, (wittC₁Int p).comp (Polynomial.X + Polynomial.C (j : ℤ))) - 1 := by
  have hp_ne : (p : ℤ[X]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hmul : (p : ℤ[X]) *
      ((∑ j ∈ Finset.range p, (wittC₁Int p).comp (Polynomial.X + Polynomial.C (j : ℤ))) - 1) =
      -((Polynomial.X + (p : ℤ[X])) ^ p - Polynomial.X ^ p) := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    have hterm : ∀ j : ℕ,
        (p : ℤ[X]) * (wittC₁Int p).comp (Polynomial.X + Polynomial.C (j : ℤ)) =
          1 - ((Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℤ)) ^ p -
            (Polynomial.X + Polynomial.C (j : ℤ)) ^ p) := fun j ↦ by
      have hcomp := congrArg (·.comp (Polynomial.X + Polynomial.C (j : ℤ))) (mul_wittC₁Int p)
      simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.natCast_comp, Polynomial.one_comp, add_assoc] at hcomp
      rw [hcomp, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
    simp_rw [hterm]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one,
      Finset.sum_range_sub (fun j : ℕ ↦ (Polynomial.X + Polynomial.C (j : ℤ)) ^ p)]
    simp only [Nat.cast_zero, map_zero, add_zero, Polynomial.C_eq_natCast]; ring
  have hdvd_p2 : ((p : ℤ[X]) ^ 2) ∣ (p : ℤ[X]) *
      ((∑ j ∈ Finset.range p, (wittC₁Int p).comp (Polynomial.X + Polynomial.C (j : ℤ))) - 1) := by
    rw [hmul]; have hd : (p : ℤ[X]) ∣ (Polynomial.X + (p : ℤ[X])) - Polynomial.X := ⟨1, by ring⟩
    simpa [pow_one] using (dvd_sub_pow_of_dvd_sub hd 1).neg_right
  rcases hdvd_p2 with ⟨q, hq⟩; exact ⟨q, mul_left_cancel₀ hp_ne (by linear_combination hq)⟩

/-- Sum of $p$ consecutive $\mathbb{F}_p$-translates of $C_1$:
$\sum_{j=0}^{p-1} C_1(x + j) = 1$ in any commutative ring of prime characteristic $p$. -/
theorem sum_range_wittC₁Eval_add_natCast (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] (x : R) :
    ∑ j ∈ Finset.range p, wittC₁Eval p (x + j) = 1 := by
  rcases p_dvd_sum_range_wittC₁Int_sub_one p with ⟨q, hq⟩
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom R) x) hq
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
    Polynomial.eval₂_natCast, CharP.cast_eq_zero R p, zero_mul, sub_eq_zero] at heval
  rw [← heval]
  change ∑ j ∈ Finset.range p, wittC₁Eval p (x + j) =
    (Polynomial.eval₂RingHom (Int.castRingHom R) x)
      (∑ j ∈ Finset.range p, (wittC₁Int p).comp (Polynomial.X + Polynomial.C (j : ℤ)))
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [wittC₁Eval_eq_eval₂_int, Polynomial.eval₂_comp]

/-- Integer bivariate identity encoding $\wp(C_1(x)) = D_1(x + 1, y) - D_1(x, y)$:
$C_1(X_0 + X_1) - C_1(X_0) = D_1(X_0 + 1, X_1) - D_1(X_0, X_1)$ over $\mathbb{Z}$. -/
theorem wittC₁Int_shift_eq_wittD₁BivarInt_diff (p : ℕ) [Fact p.Prime] :
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) (wittC₁Int p) -
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p) =
      MvPolynomial.aeval ![MvPolynomial.X 0 + 1, MvPolynomial.X 1] (wittD₁BivarInt p) -
        wittD₁BivarInt p := by
  have hp_ne : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp_ne
  have hc1_a := congrArg (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) :
    ℤ[X] →ₐ[ℤ] MvPolynomial (Fin 2) ℤ) (mul_wittC₁Int p)
  have hc1_b := congrArg (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) :
    ℤ[X] →ₐ[ℤ] MvPolynomial (Fin 2) ℤ) (mul_wittC₁Int p)
  have hd1_a := congrArg (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + 1, MvPolynomial.X 1] :
    MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ) (mul_wittD₁BivarInt p)
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_natCast, Polynomial.aeval_X,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hc1_a hc1_b hd1_a
  rw [mul_sub, mul_sub, hc1_a, hc1_b, hd1_a, mul_wittD₁BivarInt p]; ring

private lemma eval₂_algHom_int {R S : Type*} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S]
    (φ : R →ₐ[ℤ] S) (x : R) (q : ℤ[X]) :
    φ (Polynomial.aeval x q) = Polynomial.aeval (φ x) q := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  exact congrArg (fun g ↦ q.eval₂ g (φ x)) (RingHom.ext_int _ _)

private lemma mv_comp_aeval_eval {σ τ A : Type*} [CommRing A] [Algebra ℤ A]
    (g : σ → A) (h : τ → MvPolynomial σ ℤ) (q : MvPolynomial τ ℤ) :
    (MvPolynomial.aeval g) ((MvPolynomial.aeval h) q) =
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval g (h i))) q := by
  rw [← AlgHom.comp_apply (MvPolynomial.aeval g), MvPolynomial.comp_aeval]

private lemma congr_mv_aeval {σ A : Type*} [CommRing A] [Algebra ℤ A] {v₁ v₂ : σ → A}
    (h : ∀ i, v₁ i = v₂ i) (q : MvPolynomial σ ℤ) :
    MvPolynomial.aeval v₁ q = MvPolynomial.aeval v₂ q :=
  congrArg (fun v ↦ MvPolynomial.aeval v q) (funext h)

private lemma poly_aeval_zero_mv_aeval {A : Type*} [CommRing A] [Algebra ℤ A]
    (g : Fin 2 → A) (p : ℕ) :
    (MvPolynomial.aeval g : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] A)
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) =
      Polynomial.aeval (g 0) (wittC₁Int p) := by
  let ψ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] A := MvPolynomial.aeval g
  change ψ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) = _
  rw [eval₂_algHom_int ψ]; simp [ψ]

/-- Artin–Schreier cocycle identity for $C_1$ and $D_1$ in prime characteristic $p$:
$(C_1(x))^p - C_1(x) = D_1(x + 1) - D_1(x)$. -/
theorem wp_wittC₁Eval (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] (x : R) :
    (wittC₁Eval p x) ^ p - wittC₁Eval p x = wittD₁Eval p (x + 1) - wittD₁Eval p x := by
  let b : R := x ^ p - x
  have hxp : x ^ p = x + b := by simp [b]
  have hring : (ZMod.castHom dvd_rfl R).comp (Int.castRingHom (ZMod p)) = algebraMap ℤ R :=
    RingHom.ext_int _ _
  have hring2 : Int.castRingHom R = algebraMap ℤ R := RingHom.ext_int _ _
  rw [wittC₁Eval_pow_char, hxp, wittC₁Eval_eq_eval₂_int, wittC₁Eval_eq_eval₂_int,
    wittD₁Eval_add_one_eq_bivar_of_pow_sub_eq p (rfl : x ^ p - x = b),
    wittD₁Eval_eq_bivar_of_pow_sub_eq p (rfl : x ^ p - x = b),
    wittD₁BivarPoly_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_map, hring, hring2,
    ← Polynomial.aeval_def, ← MvPolynomial.aeval_def]
  let ψ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R := MvPolynomial.aeval ![x, b]
  have hid := congrArg ψ (wittC₁Int_shift_eq_wittD₁BivarInt_diff p)
  have hlhs : ψ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1)
      (wittC₁Int p)) = Polynomial.aeval (x + b) (wittC₁Int p) := by
    rw [eval₂_algHom_int ψ]; simp [ψ]
  have hrhs0 : ψ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) =
      Polynomial.aeval x (wittC₁Int p) := poly_aeval_zero_mv_aeval ![x, b] p
  have hd11 : ψ (MvPolynomial.aeval ![MvPolynomial.X 0 + 1, MvPolynomial.X 1]
      (wittD₁BivarInt p)) = MvPolynomial.aeval ![x + 1, b] (wittD₁BivarInt p) := by
    rw [mv_comp_aeval_eval ![x, b]]
    exact congr_mv_aeval (fun i ↦ by fin_cases i <;> simp) _
  have hd10 : ψ (wittD₁BivarInt p) = MvPolynomial.aeval ![x, b] (wittD₁BivarInt p) := rfl
  rw [map_sub, map_sub, hlhs, hrhs0, hd11, hd10] at hid; exact hid

/-! ### 3. Level-1 Galois Extension Identities (Section 2) -/

private lemma cyclic_aut_pow_sum_eq_trace {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {n : ℕ} (hdeg : Module.finrank K L = n)
    (σ : Gal(L/K)) (hgen : Subgroup.zpowers σ = ⊤) (z : L) :
    algebraMap K L (Algebra.trace K L z) = ∑ j ∈ Finset.range n, (σ ^ j) z := by
  classical
  have hcard : Nat.card Gal(L/K) = n := (IsGalois.card_aut_eq_finrank K L).trans hdeg
  have hord : orderOf σ = n := by rw [← Nat.card_zpowers, hgen, Subgroup.card_top, hcard]
  have hinj : Set.InjOn (fun j : ℕ ↦ σ ^ j) (Finset.range n) := fun i hi j hj hij ↦
    (pow_injOn_Iio_orderOf (x := σ)) (by simpa [hord] using Finset.mem_range.mp hi)
      (by simpa [hord] using Finset.mem_range.mp hj) hij
  have himg : (Finset.range n).image (fun j : ℕ ↦ σ ^ j) = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, ← Nat.card_eq_fintype_card, hcard])
  rw [trace_eq_sum_automorphisms, ← himg, Finset.sum_image (fun i hi j hj hij ↦ hinj hi hj hij)]

private lemma aut_pow_apply_of_shift_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : Gal(L/K)) {x : L} (hσx : σ x - x = 1) (j : ℕ) : (σ ^ j) x = x + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, AlgEquiv.mul_apply, eq_add_of_sub_eq' hσx, map_add, map_one, ih, Nat.cast_add,
      Nat.cast_one, add_assoc]

/-- In a cyclic Galois extension $L/K$ of prime degree $p$ in characteristic $p$ generated by
$\sigma_1$ with $\sigma_1(x_1) - x_1 = 1$, the Galois orbit sum of $C_1(x_1)$ equals $1$. -/
theorem sum_pow_aut_wittC₁Eval_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}
    [Fact p.Prime] [CharP K p] (σ₁ : Gal(L/K)) {x₁ : L} (hσx₁ : σ₁ x₁ - x₁ = 1) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    ∑ j ∈ Finset.range p, (σ₁ ^ j) (wittC₁Eval p x₁) = 1 := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hterm : ∀ j ∈ Finset.range p,
      (σ₁ ^ j) (wittC₁Eval p x₁) = wittC₁Eval p (x₁ + j) := fun j _ ↦ by
    have hev : (σ₁ ^ j) (wittC₁Eval p x₁) = (σ₁ ^ j).toRingHom (wittC₁Eval p x₁) := rfl
    have hevx : (σ₁ ^ j).toRingHom x₁ = (σ₁ ^ j) x₁ := rfl
    rw [hev, map_wittC₁Eval p (σ₁ ^ j).toRingHom, hevx, aut_pow_apply_of_shift_one σ₁ hσx₁ j]
  exact (Finset.sum_congr rfl hterm).trans (sum_range_wittC₁Eval_add_natCast p x₁)

/-- In a cyclic Galois extension $L/K$ of prime degree $p$ in characteristic $p$ with
$\mathrm{Gal}(L/K) = \langle \sigma_1 \rangle$ and $\sigma_1(x_1) - x_1 = 1$, the field trace
$\mathrm{Tr}_{L/K}(C_1(x_1))$ equals $1$. -/
theorem trace_wittC₁Eval_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}
    [Fact p.Prime] [CharP K p] [IsGalois K L] (hdeg : Module.finrank K L = p) (σ₁ : Gal(L/K))
    (hgen : Subgroup.zpowers σ₁ = ⊤) {x₁ : L} (hσx₁ : σ₁ x₁ - x₁ = 1) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    Algebra.trace K L (wittC₁Eval p x₁) = 1 := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let _ : FiniteDimensional K L := Module.finite_of_finrank_pos (hdeg ▸ (Fact.out : p.Prime).pos)
  exact (algebraMap K L).injective
    (by rw [map_one, cyclic_aut_pow_sum_eq_trace hdeg σ₁ hgen,
      sum_pow_aut_wittC₁Eval_eq_one σ₁ hσx₁])

/-- In a field extension $L/K$ of prime characteristic $p$, any automorphism $\sigma_1$ satisfying
$\sigma_1(x_1) - x_1 = 1$ intertwines $\wp(C_1(x_1))$ with $(\sigma_1 - 1) D_1(x_1)$. -/
theorem wp_wittC₁Eval_eq_sub_wittD₁Eval {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}
    [Fact p.Prime] [CharP K p] (σ₁ : Gal(L/K)) {x₁ : L} (hσx₁ : σ₁ x₁ - x₁ = 1) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    (wittC₁Eval p x₁) ^ p - wittC₁Eval p x₁ = σ₁ (wittD₁Eval p x₁) - wittD₁Eval p x₁ := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  change (wittC₁Eval p x₁) ^ p - wittC₁Eval p x₁ =
    σ₁.toRingHom (wittD₁Eval p x₁) - wittD₁Eval p x₁
  have hevx : σ₁.toRingHom x₁ = σ₁ x₁ := rfl
  rw [wp_wittC₁Eval p x₁, map_wittD₁Eval p σ₁.toRingHom, hevx, eq_add_of_sub_eq' hσx₁]

/-- Combined trace-one and Artin–Schreier cocycle identities for $C_1(x_1)$ and $D_1(x_1)$ in a
cyclic Galois extension $L/K$ of prime degree $p$ in characteristic $p$. -/
theorem lemma_2_1 {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime]
    [CharP K p] [IsGalois K L] (hdeg : Module.finrank K L = p) (σ₁ : Gal(L/K))
    (hgen : Subgroup.zpowers σ₁ = ⊤) (x₁ : L) (β₁ : K)
    (hL : (K⟮x₁⟯ : IntermediateField K L) = ⊤) (hσx₁ : σ₁ x₁ - x₁ = 1)
    (hwp : x₁ ^ p - x₁ = algebraMap K L β₁) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    Algebra.trace K L (wittC₁Eval p x₁) = 1 ∧
      ∑ j ∈ Finset.range p, (σ₁ ^ j) (wittC₁Eval p x₁) = 1 ∧
      (wittC₁Eval p x₁) ^ p - wittC₁Eval p x₁ = σ₁ (wittD₁Eval p x₁) - wittD₁Eval p x₁ ∧
      wittD₁Eval p x₁ =
        MvPolynomial.eval₂ (ZMod.castHom dvd_rfl L) ![x₁, algebraMap K L β₁]
          (wittD₁BivarPoly p) := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let _ : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top
      (Fact.out : p.Prime).one_lt ((Polynomial.aeval_artinSchreier_eq_zero_iff p β₁ x₁).mpr hwp) hL
  have hsum := sum_pow_aut_wittC₁Eval_eq_one σ₁ hσx₁
  have htr : Algebra.trace K L (wittC₁Eval p x₁) = 1 :=
    (algebraMap K L).injective (by rw [map_one, cyclic_aut_pow_sum_eq_trace hdeg σ₁ hgen, hsum])
  exact ⟨htr, hsum, wp_wittC₁Eval_eq_sub_wittD₁Eval σ₁ hσx₁,
    wittD₁Eval_eq_bivar_of_pow_sub_eq p hwp⟩

/-! ### 4. Level-2 Witt Polynomials $C_2$ and $D_2$ -/

/-- Numerator of the parameterized level-$2$ Witt carry polynomial
$X_0^{p^2} + X_1^{p^2} - (X_0 + X_1)^{p^2} + p (X_2^p + X_3^p - (X_2 + D_1(X_0, X_1) + X_3)^p)$
over $\mathbb{Z}$. -/
@[expose] noncomputable def wittD₂ParamNumInt (p : ℕ) : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 0 ^ (p ^ 2) + MvPolynomial.X 1 ^ (p ^ 2) -
    (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (p ^ 2) +
    (p : MvPolynomial (Fin 4) ℤ) *
      (MvPolynomial.X 2 ^ p + MvPolynomial.X 3 ^ p -
        (MvPolynomial.X 2 +
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (wittD₁BivarInt p) +
          MvPolynomial.X 3) ^ p)

private lemma mvPoly_dvd_expand_sub_pow {σ : Type*} (p : ℕ) [Fact p.Prime] (f : MvPolynomial σ ℤ) :
    (p : MvPolynomial σ ℤ) ∣ MvPolynomial.expand p f - f ^ p := by
  rw [← MvPolynomial.C_eq_natCast, MvPolynomial.C_dvd_iff_zmod, map_sub, sub_eq_zero,
    MvPolynomial.map_expand, map_pow, MvPolynomial.expand_zmod]

private lemma p_sq_dvd_wittD₂ParamNumInt (p : ℕ) [Fact p.Prime] :
    MvPolynomial.C ((p : ℤ) ^ 2) ∣ wittD₂ParamNumInt p := by
  let D1 : MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (wittD₁BivarInt p)
  let Q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2 + D1 + MvPolynomial.X 3
  have hd1 := congrArg (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 4), MvPolynomial.X 1] :
      MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 4) ℤ) (mul_wittD₁BivarInt p)
  simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_natCast] at hd1
  have h1 : MvPolynomial.X 0 ^ (p ^ 2) + MvPolynomial.X 1 ^ (p ^ 2) -
      (MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ p) ^ p =
      (p : MvPolynomial (Fin 4) ℤ) * MvPolynomial.expand p D1 := by
    have hexp := congrArg (MvPolynomial.expand p) hd1
    simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.expand_X, ← pow_mul, ← sq] at hexp
    rwa [show MvPolynomial.expand p (p : MvPolynomial (Fin 4) ℤ) = (p : MvPolynomial (Fin 4) ℤ) by
      rw [← MvPolynomial.C_eq_natCast, MvPolynomial.expand_C], eq_comm] at hexp
  have hdvd_d1 : ((p : MvPolynomial (Fin 4) ℤ) ^ 2) ∣
      (p : MvPolynomial (Fin 4) ℤ) * (MvPolynomial.expand p D1 - D1 ^ p) := by
    rw [sq]; exact mul_dvd_mul_left _ (mvPoly_dvd_expand_sub_pow p D1)
  have hdvd_first : ((p : MvPolynomial (Fin 4) ℤ) ^ 2) ∣
      ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ (p ^ 2) -
        (MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ p) ^ p) := by
    have hsum_eq : (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p -
        (MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ p) =
        -((p : MvPolynomial (Fin 4) ℤ) * D1) := by
      change _ = -((p : MvPolynomial (Fin 4) ℤ) *
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]) (wittD₁BivarInt p))
      rw [hd1]; ring
    have hdvd_base : (p : MvPolynomial (Fin 4) ℤ) ∣
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p -
          (MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ p) := ⟨-D1, by rw [hsum_eq]; ring⟩
    simpa [pow_one, ← pow_mul, ← sq] using dvd_sub_pow_of_dvd_sub hdvd_base 1
  have hp_frob : ∀ A B : MvPolynomial (Fin 4) ℤ,
      (p : MvPolynomial (Fin 4) ℤ) ∣ (A + B) ^ p - (A ^ p + B ^ p) := fun A B ↦ by
    rw [← MvPolynomial.C_eq_natCast, MvPolynomial.C_dvd_iff_zmod, map_sub, sub_eq_zero,
      map_pow, map_add, map_add, map_pow, map_pow, add_pow_char]
  have hdvd_second : ((p : MvPolynomial (Fin 4) ℤ) ^ 2) ∣
      (p : MvPolynomial (Fin 4) ℤ) *
        ((MvPolynomial.X 2 ^ p + MvPolynomial.X 3 ^ p - Q ^ p) + D1 ^ p) := by
    rw [sq]; refine mul_dvd_mul_left (p : MvPolynomial (Fin 4) ℤ) ?_
    have heq : (MvPolynomial.X 2 ^ p + MvPolynomial.X 3 ^ p - Q ^ p) + D1 ^ p =
        -(((MvPolynomial.X 2 + MvPolynomial.X 3) + D1) ^ p -
          ((MvPolynomial.X 2 + MvPolynomial.X 3) ^ p + D1 ^ p)) -
          ((MvPolynomial.X 2 + MvPolynomial.X 3) ^ p -
            (MvPolynomial.X 2 ^ p + MvPolynomial.X 3 ^ p)) := by dsimp [Q]; ring
    rw [heq]; exact dvd_sub (hp_frob _ _).neg_right (hp_frob _ _)
  rw [show (MvPolynomial.C ((p : ℤ) ^ 2) : MvPolynomial (Fin 4) ℤ) =
    (p : MvPolynomial (Fin 4) ℤ) ^ 2 by simp]
  have hdecomp : wittD₂ParamNumInt p =
      (p : MvPolynomial (Fin 4) ℤ) * (MvPolynomial.expand p D1 - D1 ^ p) -
        ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ (p ^ 2) -
          (MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ p) ^ p) +
        (p : MvPolynomial (Fin 4) ℤ) *
          ((MvPolynomial.X 2 ^ p + MvPolynomial.X 3 ^ p - Q ^ p) + D1 ^ p) := by
    dsimp only [wittD₂ParamNumInt, D1, Q]; rw [mul_sub, mul_sub, ← h1]; ring
  rw [hdecomp]; exact dvd_add (dvd_sub hdvd_d1 hdvd_first) hdvd_second

/-- The parameterized level-$2$ Witt carry polynomial $D_2(X_0, X_1, X_2, X_3)$ over $\mathbb{Z}$.
-/
@[expose] noncomputable def wittD₂ParamInt (p : ℕ) : MvPolynomial (Fin 4) ℤ :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (· / ((p : ℤ) ^ 2)) (Int.zero_ediv _)
      (AddMonoidAlgebra.coeff (wittD₂ParamNumInt p)))

/-- Explicit coefficientwise formula for `wittD₂ParamInt`. -/
theorem wittD₂ParamInt_def (p : ℕ) :
    wittD₂ParamInt p =
      AddMonoidAlgebra.ofCoeff
        (Finsupp.mapRange (· / ((p : ℤ) ^ 2)) (Int.zero_ediv _)
          (AddMonoidAlgebra.coeff (wittD₂ParamNumInt p))) := rfl

/-- Exact integer numerator identity for `wittD₂ParamInt`:
$p^2 \cdot D_2(X_0, X_1, X_2, X_3) = X_0^{p^2} + X_1^{p^2} - (X_0 + X_1)^{p^2} +
p (X_2^p + X_3^p - (X_2 + D_1(X_0, X_1) + X_3)^p)$. -/
theorem p_sq_mul_wittD₂ParamInt (p : ℕ) [Fact p.Prime] :
    ((p : MvPolynomial (Fin 4) ℤ) ^ 2) * wittD₂ParamInt p =
      MvPolynomial.X 0 ^ (p ^ 2) + MvPolynomial.X 1 ^ (p ^ 2) -
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (p ^ 2) +
        (p : MvPolynomial (Fin 4) ℤ) *
          (MvPolynomial.X 2 ^ p + MvPolynomial.X 3 ^ p -
            (MvPolynomial.X 2 +
              MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (wittD₁BivarInt p) +
              MvPolynomial.X 3) ^ p) := by
  obtain ⟨q, hq⟩ := p_sq_dvd_wittD₂ParamNumInt p
  change ((p : MvPolynomial (Fin 4) ℤ) ^ 2) * wittD₂ParamInt p = wittD₂ParamNumInt p
  have hq' : MvPolynomial.C ((p : ℤ) ^ 2) * q = wittD₂ParamNumInt p := hq.symm
  ext m
  have hcm : (wittD₂ParamNumInt p).coeff m = (p : ℤ) ^ 2 * q.coeff m := by
    rw [← hq', MvPolynomial.coeff_C_mul]
  rw [show ((p : MvPolynomial (Fin 4) ℤ) ^ 2) = MvPolynomial.C ((p : ℤ) ^ 2) by simp,
    MvPolynomial.coeff_C_mul]
  change (p : ℤ) ^ 2 * ((wittD₂ParamNumInt p).coeff m / ((p : ℤ) ^ 2)) = _
  have hcm' : q.coeff m = (wittD₂ParamNumInt p).coeff m / ((p : ℤ) ^ 2) := by
    rw [hcm, Int.mul_ediv_cancel_left _
      (pow_ne_zero 2 (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]
  rw [← hcm', hcm]

/-- The level-$2$ Witt carry polynomial $C_2(X_0, X_1) = D_2(X_0, 1, X_1, 0)$ over $\mathbb{Z}$. -/
@[expose] noncomputable def wittC₂Int (p : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 1, 0] (wittD₂ParamInt p)

/-- Explicit formula for `wittC₂Int`. -/
theorem wittC₂Int_def (p : ℕ) :
    wittC₂Int p =
      MvPolynomial.aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 1, 0] (wittD₂ParamInt p) := rfl

/-- Exact integer numerator identity for `wittC₂Int`:
$p^2 \cdot C_2(X_0, X_1) = X_0^{p^2} + 1 - (X_0 + 1)^{p^2} + p (X_1^p - (X_1 + C_1(X_0))^p)$. -/
theorem p_sq_mul_wittC₂Int (p : ℕ) [Fact p.Prime] :
    ((p : MvPolynomial (Fin 2) ℤ) ^ 2) * wittC₂Int p =
      MvPolynomial.X 0 ^ (p ^ 2) + 1 - (MvPolynomial.X 0 + 1) ^ (p ^ 2) +
        (p : MvPolynomial (Fin 2) ℤ) *
          (MvPolynomial.X 1 ^ p -
            (MvPolynomial.X 1 +
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) ^ p) := by
  let ψ : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), 1, MvPolynomial.X 1, 0]
  have h := congrArg ψ (p_sq_mul_wittD₂ParamInt p)
  have hd1' : ψ (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1] :
      Fin 2 → MvPolynomial (Fin 4) ℤ) (wittD₁BivarInt p)) =
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (wittC₁Int p) := by
    rw [mv_comp_aeval_eval ![MvPolynomial.X (0 : Fin 2), 1, MvPolynomial.X 1, 0],
      congr_mv_aeval (v₂ := ![MvPolynomial.X 0, 1]) (fun i ↦ by fin_cases i <;> simp),
      ← aeval_one_wittD₁BivarInt p]
    let φ : ℤ[X] →ₐ[ℤ] MvPolynomial (Fin 2) ℤ := Polynomial.aeval (MvPolynomial.X 0)
    change _ = (φ.comp (MvPolynomial.aeval ![Polynomial.X, 1] :
      MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℤ[X])) (wittD₁BivarInt p)
    rw [MvPolynomial.comp_aeval]; exact congr_mv_aeval (fun i ↦ by fin_cases i <;> simp [φ]) _
  have heq : ψ (((p : MvPolynomial (Fin 4) ℤ) ^ 2) * wittD₂ParamInt p) =
      ((p : MvPolynomial (Fin 2) ℤ) ^ 2) * wittC₂Int p := by simp [wittC₂Int_def, ψ]
  have hv0 : ψ (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [ψ]
  have hv1 : ψ (MvPolynomial.X 1) = 1 := by simp [ψ]
  have hv2 : ψ (MvPolynomial.X 2) = MvPolynomial.X 1 := by simp [ψ]
  have hv3 : ψ (MvPolynomial.X 3) = 0 := by simp [ψ]
  rw [heq] at h
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, hv0, hv1, hv2, hv3, hd1',
    one_pow, zero_pow (Fact.out : p.Prime).ne_zero, add_zero] at h
  exact h

/-- The bivariate level-$2$ Witt polynomial
$D_2(X_0, X_1) = D_2(X_0, X_0^p - X_0, X_1, X_1^p - X_1 - D_1(X_0))$ over $\mathbb{Z}$. -/
@[expose] noncomputable def wittD₂Int (p : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 0 ^ p - MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.X 1 ^ p - MvPolynomial.X 1 -
        Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittD₁Int p)]
    (wittD₂ParamInt p)

/-- Explicit formula for `wittD₂Int`. -/
theorem wittD₂Int_def (p : ℕ) :
    wittD₂Int p =
      MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 0 ^ p - MvPolynomial.X 0, MvPolynomial.X 1,
          MvPolynomial.X 1 ^ p - MvPolynomial.X 1 -
            Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittD₁Int p)]
        (wittD₂ParamInt p) := rfl

/-- Exact integer numerator identity for `wittD₂Int` with $\beta_1 = X_0^p - X_0$ and
$\beta_3 = X_1^p - X_1 - D_1(X_0)$. -/
theorem p_sq_mul_wittD₂Int (p : ℕ) [Fact p.Prime] :
    ((p : MvPolynomial (Fin 2) ℤ) ^ 2) * wittD₂Int p =
      MvPolynomial.X 0 ^ (p ^ 2) + (MvPolynomial.X 0 ^ p - MvPolynomial.X 0) ^ (p ^ 2) -
        (MvPolynomial.X 0 + (MvPolynomial.X 0 ^ p - MvPolynomial.X 0)) ^ (p ^ 2) +
        (p : MvPolynomial (Fin 2) ℤ) *
          (MvPolynomial.X 1 ^ p +
            (MvPolynomial.X 1 ^ p - MvPolynomial.X 1 -
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittD₁Int p)) ^ p -
            (MvPolynomial.X 1 +
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittD₁Int p) +
              (MvPolynomial.X 1 ^ p - MvPolynomial.X 1 -
                Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittD₁Int p))) ^ p) := by
  let v : Fin 4 → MvPolynomial (Fin 2) ℤ :=
    ![MvPolynomial.X 0, MvPolynomial.X 0 ^ p - MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.X 1 ^ p - MvPolynomial.X 1 -
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (wittD₁Int p)]
  let ψ : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ := MvPolynomial.aeval v
  have hd1 : ψ (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1] :
      Fin 2 → MvPolynomial (Fin 4) ℤ) (wittD₁BivarInt p)) =
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (wittD₁Int p) := by
    rw [mv_comp_aeval_eval v,
      congr_mv_aeval (v₂ := ![MvPolynomial.X 0, MvPolynomial.X 0 ^ p - MvPolynomial.X 0])
        (fun i ↦ by fin_cases i <;> simp [v]),
      wittD₁Int_def]
    let φ : ℤ[X] →ₐ[ℤ] MvPolynomial (Fin 2) ℤ := Polynomial.aeval (MvPolynomial.X 0)
    change _ = (φ.comp (MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ p - Polynomial.X] :
      MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℤ[X])) (wittD₁BivarInt p)
    rw [MvPolynomial.comp_aeval]; exact congr_mv_aeval (fun i ↦ by fin_cases i <;> simp [φ]) _
  have h := congrArg ψ (p_sq_mul_wittD₂ParamInt p)
  have heq : ψ (((p : MvPolynomial (Fin 4) ℤ) ^ 2) * wittD₂ParamInt p) =
      ((p : MvPolynomial (Fin 2) ℤ) ^ 2) * wittD₂Int p := by simp [wittD₂Int_def, ψ, v]
  have hv0 : ψ (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [ψ, v]
  have hv1 : ψ (MvPolynomial.X 1) = MvPolynomial.X 0 ^ p - MvPolynomial.X 0 := by simp [ψ, v]
  have hv2 : ψ (MvPolynomial.X 2) = MvPolynomial.X 1 := by simp [ψ, v]
  have hv3 : ψ (MvPolynomial.X 3) = MvPolynomial.X 1 ^ p - MvPolynomial.X 1 -
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (wittD₁Int p) := by simp [ψ, v]
  rw [heq] at h
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, hv0, hv1, hv2, hv3, hd1] at h
  exact h

/-- Reduction of `wittD₂ParamInt` modulo $p$. -/
@[expose] noncomputable def wittD₂ParamPoly (p : ℕ) : MvPolynomial (Fin 4) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) (wittD₂ParamInt p)

/-- Explicit formula for `wittD₂ParamPoly`. -/
theorem wittD₂ParamPoly_def (p : ℕ) :
    wittD₂ParamPoly p = MvPolynomial.map (Int.castRingHom (ZMod p)) (wittD₂ParamInt p) := rfl

/-- Reduction of `wittC₂Int` modulo $p$. -/
@[expose] noncomputable def wittC₂Poly (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) (wittC₂Int p)

/-- Explicit formula for `wittC₂Poly`. -/
theorem wittC₂Poly_def (p : ℕ) :
    wittC₂Poly p = MvPolynomial.map (Int.castRingHom (ZMod p)) (wittC₂Int p) := rfl

/-- Reduction of `wittD₂Int` modulo $p$. -/
@[expose] noncomputable def wittD₂Poly (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) (wittD₂Int p)

/-- Explicit formula for `wittD₂Poly`. -/
theorem wittD₂Poly_def (p : ℕ) :
    wittD₂Poly p = MvPolynomial.map (Int.castRingHom (ZMod p)) (wittD₂Int p) := rfl

/-- Evaluation of $C_2(x_1, x_3)$ in any commutative ring $R$ of characteristic $p$. -/
@[expose] noncomputable def wittC₂Eval (p : ℕ) {R : Type*} [CommRing R] [CharP R p]
    (x₁ x₃ : R) : R := MvPolynomial.eval₂ (ZMod.castHom dvd_rfl R) ![x₁, x₃] (wittC₂Poly p)

/-- Explicit formula for `wittC₂Eval`. -/
theorem wittC₂Eval_def (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x₁ x₃ : R) :
    wittC₂Eval p x₁ x₃ = MvPolynomial.eval₂ (ZMod.castHom dvd_rfl R) ![x₁, x₃] (wittC₂Poly p) := rfl

/-- Evaluation of $D_2(x_1, x_3)$ in any commutative ring $R$ of characteristic $p$. -/
@[expose] noncomputable def wittD₂Eval (p : ℕ) {R : Type*} [CommRing R] [CharP R p]
    (x₁ x₃ : R) : R := MvPolynomial.eval₂ (ZMod.castHom dvd_rfl R) ![x₁, x₃] (wittD₂Poly p)

/-- Explicit formula for `wittD₂Eval`. -/
theorem wittD₂Eval_def (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x₁ x₃ : R) :
    wittD₂Eval p x₁ x₃ = MvPolynomial.eval₂ (ZMod.castHom dvd_rfl R) ![x₁, x₃] (wittD₂Poly p) := rfl

/-- Evaluating `wittC₂Eval` via the integer lift `wittC₂Int`. -/
theorem wittC₂Eval_eq_aeval_int (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x₁ x₃ : R) :
    wittC₂Eval p x₁ x₃ = MvPolynomial.aeval ![x₁, x₃] (wittC₂Int p) := by
  rw [wittC₂Eval_def, wittC₂Poly_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  exact congrArg (fun g ↦ MvPolynomial.eval₂ g ![x₁, x₃] (wittC₂Int p)) (RingHom.ext_int _ _)

/-- Evaluating `wittD₂Eval` via the integer lift `wittD₂Int`. -/
theorem wittD₂Eval_eq_aeval_int (p : ℕ) {R : Type*} [CommRing R] [CharP R p] (x₁ x₃ : R) :
    wittD₂Eval p x₁ x₃ = MvPolynomial.aeval ![x₁, x₃] (wittD₂Int p) := by
  rw [wittD₂Eval_def, wittD₂Poly_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  exact congrArg (fun g ↦ MvPolynomial.eval₂ g ![x₁, x₃] (wittD₂Int p)) (RingHom.ext_int _ _)

/-- Ring homomorphisms between commutative rings of characteristic $p$ preserve `wittC₂Eval`. -/
@[simp, grind =]
theorem map_wittC₂Eval (p : ℕ) {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    (f : R →+* S) (x₁ x₃ : R) : f (wittC₂Eval p x₁ x₃) = wittC₂Eval p (f x₁) (f x₃) := by
  rw [wittC₂Eval_eq_aeval_int, wittC₂Eval_eq_aeval_int, MvPolynomial.aeval_def,
    MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  exact MvPolynomial.eval₂Hom_congr (RingHom.ext_int _ _) (by ext i; fin_cases i <;> rfl) rfl

/-- Ring homomorphisms between commutative rings of characteristic $p$ preserve `wittD₂Eval`. -/
@[simp, grind =]
theorem map_wittD₂Eval (p : ℕ) {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    (f : R →+* S) (x₁ x₃ : R) : f (wittD₂Eval p x₁ x₃) = wittD₂Eval p (f x₁) (f x₃) := by
  rw [wittD₂Eval_eq_aeval_int, wittD₂Eval_eq_aeval_int, MvPolynomial.aeval_def,
    MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  exact MvPolynomial.eval₂Hom_congr (RingHom.ext_int _ _) (by ext i; fin_cases i <;> rfl) rfl

/-- Frobenius commutes with `wittC₂Eval` in prime characteristic $p$. -/
theorem wittC₂Eval_pow_char (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (x₁ x₃ : R) : (wittC₂Eval p x₁ x₃) ^ p = wittC₂Eval p (x₁ ^ p) (x₃ ^ p) :=
  map_wittC₂Eval p (frobenius R p) x₁ x₃

/-- Agreement of `wittD₂Eval p x₁ x₃` with `wittD₂ParamPoly p` when $x_1^p - x_1 = b_1$ and
$x_3^p - x_3 = D_1(x_1) + b_3$. -/
theorem wittD₂Eval_eq_param_of_pow_sub_eq (p : ℕ) {R : Type*} [CommRing R] [CharP R p]
    {x₁ b₁ x₃ b₃ : R} (hb₁ : x₁ ^ p - x₁ = b₁) (hb₃ : x₃ ^ p - x₃ = wittD₁Eval p x₁ + b₃) :
    wittD₂Eval p x₁ x₃ =
      MvPolynomial.eval₂ (ZMod.castHom dvd_rfl R) ![x₁, b₁, x₃, b₃] (wittD₂ParamPoly p) := by
  rw [wittD₂Eval_eq_aeval_int, wittD₂Int_def, wittD₂ParamPoly_def, MvPolynomial.eval₂_map,
    show (ZMod.castHom dvd_rfl R).comp (Int.castRingHom (ZMod p)) = algebraMap ℤ R from
      RingHom.ext_int _ _, ← MvPolynomial.aeval_def, mv_comp_aeval_eval ![x₁, x₃]]
  let ψ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R := MvPolynomial.aeval ![x₁, x₃]
  have hd1 : ψ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittD₁Int p)) = wittD₁Eval p x₁ := by
    rw [wittD₁Eval_eq_eval₂_int, show Int.castRingHom R = algebraMap ℤ R from RingHom.ext_int _ _,
      ← Polynomial.aeval_def, eval₂_algHom_int ψ]; simp [ψ]
  refine DFunLike.congr_fun (congrArg MvPolynomial.aeval ?_) _
  ext i; fin_cases i <;> simp [hb₁, hb₃, hd1, ψ]

/-- Agreement of `wittD₂Eval p (x₁ + 1) (x₃ + wittC₁Eval p x₁)` with `wittD₂ParamPoly p` when
$x_1^p - x_1 = b_1$ and $x_3^p - x_3 = D_1(x_1) + b_3$ in prime characteristic $p$. -/
theorem wittD₂Eval_shift_eq_param_of_pow_sub_eq (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] {x₁ b₁ x₃ b₃ : R} (hb₁ : x₁ ^ p - x₁ = b₁)
    (hb₃ : x₃ ^ p - x₃ = wittD₁Eval p x₁ + b₃) :
    wittD₂Eval p (x₁ + 1) (x₃ + wittC₁Eval p x₁) =
      MvPolynomial.eval₂ (ZMod.castHom dvd_rfl R)
        ![x₁ + 1, b₁, x₃ + wittC₁Eval p x₁, b₃] (wittD₂ParamPoly p) := by
  refine wittD₂Eval_eq_param_of_pow_sub_eq p
    (by rw [add_pow_char, one_pow, add_sub_add_right_eq_sub, hb₁]) ?_
  calc (x₃ + wittC₁Eval p x₁) ^ p - (x₃ + wittC₁Eval p x₁)
      = (x₃ ^ p - x₃) + ((wittC₁Eval p x₁) ^ p - wittC₁Eval p x₁) := by rw [add_pow_char]; ring
    _ = wittD₁Eval p (x₁ + 1) + b₃ := by rw [hb₃, wp_wittC₁Eval]; ring

/-! ### 5. Level-2 Cocycle, Trace-One Identities, and Galois Lemma (Section 3) -/

/-- Exact integer polynomial identity underlying $\wp(C_2) = (\sigma_1 - 1) D_2$:
$C_2(X_0 + X_1, X_2 + D_1(X_0, X_1) + X_3) - C_2(X_0, X_2) =
D_2(X_0 + 1, X_1, X_2 + C_1(X_0), X_3) - D_2(X_0, X_1, X_2, X_3)$. -/
theorem wittC₂Int_shift_eq_wittD₂ParamInt_diff (p : ℕ) [Fact p.Prime] :
    MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.X 1,
          MvPolynomial.X 2 +
            MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (wittD₁BivarInt p) +
            MvPolynomial.X 3]
        (wittC₂Int p) -
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 2] (wittC₂Int p) =
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + 1, MvPolynomial.X 1,
          MvPolynomial.X 2 + Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (wittC₁Int p),
          MvPolynomial.X 3]
        (wittD₂ParamInt p) -
        wittD₂ParamInt p := by
  have hp2_ne : ((p : MvPolynomial (Fin 4) ℤ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  apply mul_left_cancel₀ hp2_ne
  let D1_01 : MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (wittD₁BivarInt p)
  let D1_11 : MvPolynomial (Fin 4) ℤ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 + 1, MvPolynomial.X 1] (wittD₁BivarInt p)
  let C1_0 : MvPolynomial (Fin 4) ℤ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (wittC₁Int p)
  let C1_01 : MvPolynomial (Fin 4) ℤ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 4) + MvPolynomial.X 1) (wittC₁Int p)
  have heval_c1 : ∀ (v : Fin 2 → MvPolynomial (Fin 4) ℤ),
      (MvPolynomial.aeval v) (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) =
        Polynomial.aeval (v 0) (wittC₁Int p) := fun v ↦ by
    let ψ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 4) ℤ := MvPolynomial.aeval v
    change ψ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) = _
    rw [eval₂_algHom_int ψ]; simp [ψ]
  have hc1_rel : C1_01 - C1_0 = D1_11 - D1_01 := by
    let ψ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 4) ℤ :=
      MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 4), MvPolynomial.X 1]
    have hid := congrArg ψ (wittC₁Int_shift_eq_wittD₁BivarInt_diff p)
    have h01 : ψ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1)
        (wittC₁Int p)) = C1_01 := by
      rw [eval₂_algHom_int ψ]; simp [ψ, C1_01]
    have h0 : ψ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) = C1_0 :=
      heval_c1 _
    have hd11 : ψ (MvPolynomial.aeval ![MvPolynomial.X 0 + 1, MvPolynomial.X 1]
        (wittD₁BivarInt p)) = D1_11 := by
      rw [mv_comp_aeval_eval ![MvPolynomial.X (0 : Fin 4), MvPolynomial.X 1]]
      exact DFunLike.congr_fun (congrArg MvPolynomial.aeval (by ext i; fin_cases i <;> simp)) _
    have hd01 : ψ (wittD₁BivarInt p) = D1_01 := rfl
    rw [map_sub, map_sub, h01, h0, hd11, hd01] at hid
    exact hid
  have hsum_eq : MvPolynomial.X 2 + D1_01 + MvPolynomial.X 3 + C1_01 =
      MvPolynomial.X 2 + C1_0 + D1_11 + MvPolynomial.X 3 := by linear_combination hc1_rel
  let vL : Fin 2 → MvPolynomial (Fin 4) ℤ :=
    ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 2 + D1_01 + MvPolynomial.X 3]
  let vL0 : Fin 2 → MvPolynomial (Fin 4) ℤ := ![MvPolynomial.X 0, MvPolynomial.X 2]
  let vR : Fin 4 → MvPolynomial (Fin 4) ℤ :=
    ![MvPolynomial.X 0 + 1, MvPolynomial.X 1, MvPolynomial.X 2 + C1_0, MvPolynomial.X 3]
  have eqL1 := congrArg (MvPolynomial.aeval vL) (p_sq_mul_wittC₂Int p)
  have eqL2 := congrArg (MvPolynomial.aeval vL0) (p_sq_mul_wittC₂Int p)
  have eqR1 := congrArg (MvPolynomial.aeval vR) (p_sq_mul_wittD₂ParamInt p)
  have hvL_c1 : MvPolynomial.aeval vL
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) = C1_01 := heval_c1 vL
  have hvL0_c1 : MvPolynomial.aeval vL0
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) = C1_0 := heval_c1 vL0
  have hvR_d1 : MvPolynomial.aeval vR
      (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 4) ℤ) (wittD₁BivarInt p)) = D1_11 := by
    rw [mv_comp_aeval_eval vR]
    exact congr_mv_aeval (v₂ := ![MvPolynomial.X 0 + 1, MvPolynomial.X 1])
      (fun i ↦ by fin_cases i <;> simp [vR]) _
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_natCast, MvPolynomial.aeval_X,
    hvL_c1, hvL0_c1, hvR_d1] at eqL1 eqL2 eqR1
  have hvl0 : vL 0 = MvPolynomial.X 0 + MvPolynomial.X 1 := rfl
  have hvl1 : vL 1 = MvPolynomial.X 2 + D1_01 + MvPolynomial.X 3 := rfl
  have hvl00 : vL0 0 = MvPolynomial.X 0 := rfl
  have hvl01 : vL0 1 = MvPolynomial.X 2 := rfl
  have hvr0 : vR 0 = MvPolynomial.X 0 + 1 := rfl
  have hvr1 : vR 1 = MvPolynomial.X 1 := rfl
  have hvr2 : vR 2 = MvPolynomial.X 2 + C1_0 := rfl
  have hvr3 : vR 3 = MvPolynomial.X 3 := rfl
  rw [hvl0, hvl1] at eqL1; rw [hvl00, hvl01] at eqL2; rw [hvr0, hvr1, hvr2, hvr3] at eqR1
  rw [mul_sub, mul_sub]
  change ((p : MvPolynomial (Fin 4) ℤ) ^ 2) * MvPolynomial.aeval vL (wittC₂Int p) -
      ((p : MvPolynomial (Fin 4) ℤ) ^ 2) * MvPolynomial.aeval vL0 (wittC₂Int p) =
    ((p : MvPolynomial (Fin 4) ℤ) ^ 2) * MvPolynomial.aeval vR (wittD₂ParamInt p) -
      ((p : MvPolynomial (Fin 4) ℤ) ^ 2) * wittD₂ParamInt p
  rw [eqL1, eqL2, eqR1, p_sq_mul_wittD₂ParamInt p]
  have hid_p : MvPolynomial.X 2 + D1_01 + MvPolynomial.X 3 + C1_01 =
      MvPolynomial.X 2 + C1_0 + D1_11 + MvPolynomial.X 3 := hsum_eq
  rw [hid_p]; dsimp only [D1_01, C1_0, C1_01, D1_11]; ring

/-- Artin–Schreier cocycle identity for $C_2$ and $D_2$ in prime characteristic $p$:
$(C_2(x_1, x_3))^p - C_2(x_1, x_3) = D_2(x_1 + 1, x_3 + C_1(x_1)) - D_2(x_1, x_3)$. -/
theorem wp_wittC₂Eval (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] (x₁ x₃ : R) :
    (wittC₂Eval p x₁ x₃) ^ p - wittC₂Eval p x₁ x₃ =
      wittD₂Eval p (x₁ + 1) (x₃ + wittC₁Eval p x₁) - wittD₂Eval p x₁ x₃ := by
  let b₁ : R := x₁ ^ p - x₁
  let b₃ : R := x₃ ^ p - x₃ - wittD₁Eval p x₁
  have hb₁ : x₁ ^ p - x₁ = b₁ := rfl
  have hb₃ : x₃ ^ p - x₃ = wittD₁Eval p x₁ + b₃ := by simp [b₃]
  have hx₁p : x₁ ^ p = x₁ + b₁ := by simp [b₁]
  have hx₃p : x₃ ^ p = x₃ + wittD₁Eval p x₁ + b₃ := by dsimp [b₃]; ring
  have hring : (ZMod.castHom dvd_rfl R).comp (Int.castRingHom (ZMod p)) = algebraMap ℤ R :=
    RingHom.ext_int _ _
  rw [wittC₂Eval_pow_char, hx₁p, hx₃p, wittC₂Eval_eq_aeval_int, wittC₂Eval_eq_aeval_int,
    wittD₂Eval_shift_eq_param_of_pow_sub_eq p hb₁ hb₃,
    wittD₂Eval_eq_param_of_pow_sub_eq p hb₁ hb₃,
    wittD₂ParamPoly_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_map, hring,
    ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def]
  let ψ : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] R := MvPolynomial.aeval ![x₁, b₁, x₃, b₃]
  have hid := congrArg ψ (wittC₂Int_shift_eq_wittD₂ParamInt_diff p)
  have hψ0 : ψ (MvPolynomial.X 0) = x₁ := by simp [ψ]
  have hψ1 : ψ (MvPolynomial.X 1) = b₁ := by simp [ψ]
  have hψ2 : ψ (MvPolynomial.X 2) = x₃ := by simp [ψ]
  have hψ3 : ψ (MvPolynomial.X 3) = b₃ := by simp [ψ]
  have hd1 : ψ (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1] :
      Fin 2 → MvPolynomial (Fin 4) ℤ) (wittD₁BivarInt p)) = wittD₁Eval p x₁ := by
    rw [wittD₁Eval_eq_bivar_of_pow_sub_eq p hb₁, wittD₁BivarPoly_def, MvPolynomial.eval₂_map,
      hring, ← MvPolynomial.aeval_def, mv_comp_aeval_eval ![x₁, b₁, x₃, b₃]]
    exact congr_mv_aeval (fun i ↦ by fin_cases i <;> simp) _
  have hc1 : ψ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) (wittC₁Int p)) =
      wittC₁Eval p x₁ := by
    rw [wittC₁Eval_eq_eval₂_int, show Int.castRingHom R = algebraMap ℤ R from RingHom.ext_int _ _,
      ← Polynomial.aeval_def, eval₂_algHom_int ψ]; simp [ψ]
  have hL1 : ψ (MvPolynomial.aeval
      ![MvPolynomial.X 0 + MvPolynomial.X 1,
        MvPolynomial.X 2 +
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (wittD₁BivarInt p) +
          MvPolynomial.X 3]
      (wittC₂Int p)) =
      MvPolynomial.aeval ![x₁ + b₁, x₃ + wittD₁Eval p x₁ + b₃] (wittC₂Int p) := by
    rw [mv_comp_aeval_eval ![x₁, b₁, x₃, b₃]]; refine congr_mv_aeval (fun i ↦ ?_) _
    fin_cases i
    · change ψ (MvPolynomial.X 0 + MvPolynomial.X 1) = _; rw [map_add, hψ0, hψ1]; rfl
    · change ψ (MvPolynomial.X 2 + MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
        (wittD₁BivarInt p) + MvPolynomial.X 3) = _
      rw [map_add, map_add, hd1, hψ2, hψ3]; rfl
  have hL2 : ψ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 2] (wittC₂Int p)) =
      MvPolynomial.aeval ![x₁, x₃] (wittC₂Int p) := by
    rw [mv_comp_aeval_eval ![x₁, b₁, x₃, b₃]]
    exact congr_mv_aeval (fun i ↦ by fin_cases i <;> simp) _
  have hR1 : ψ (MvPolynomial.aeval
      ![MvPolynomial.X 0 + 1, MvPolynomial.X 1,
        MvPolynomial.X 2 + Polynomial.aeval (MvPolynomial.X (0 : Fin 4)) (wittC₁Int p),
        MvPolynomial.X 3]
      (wittD₂ParamInt p)) =
      MvPolynomial.aeval ![x₁ + 1, b₁, x₃ + wittC₁Eval p x₁, b₃] (wittD₂ParamInt p) := by
    rw [mv_comp_aeval_eval ![x₁, b₁, x₃, b₃]]; refine congr_mv_aeval (fun i ↦ ?_) _
    fin_cases i
    · change ψ (MvPolynomial.X 0 + 1) = _; rw [map_add, map_one, hψ0]; rfl
    · exact hψ1
    · change ψ (MvPolynomial.X 2 + Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ)
        (wittC₁Int p)) = _
      rw [map_add, hc1, hψ2]; rfl
    · exact hψ3
  have hR0 : ψ (wittD₂ParamInt p) = MvPolynomial.aeval ![x₁, b₁, x₃, b₃] (wittD₂ParamInt p) := rfl
  rw [map_sub, map_sub, hL1, hL2, hR1, hR0] at hid; exact hid

private lemma p_cube_dvd_sum_range_wittC₂Int (p : ℕ) [Fact p.Prime] :
    ((p : MvPolynomial (Fin 2) ℤ) ^ 3) ∣
      ((p : MvPolynomial (Fin 2) ℤ) ^ 2) *
        ((∑ k ∈ Finset.range (p ^ 2),
          MvPolynomial.aeval
            ![MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ),
              MvPolynomial.X 1 +
                ∑ j ∈ Finset.range k,
                  Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + (j : MvPolynomial (Fin 2) ℤ))
                    (wittC₁Int p)]
            (wittC₂Int p)) - 1) := by
  let S : ℕ → MvPolynomial (Fin 2) ℤ := fun k ↦ MvPolynomial.X 1 + ∑ j ∈ Finset.range k,
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + (j : MvPolynomial (Fin 2) ℤ)) (wittC₁Int p)
  have hS_succ : ∀ k : ℕ, S (k + 1) = S k +
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ)) (wittC₁Int p) :=
    fun k ↦ by dsimp only [S]; rw [Finset.sum_range_succ, add_assoc]
  have heval_c1 : ∀ (k : ℕ),
      (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ), S k])
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (wittC₁Int p)) =
        Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ))
          (wittC₁Int p) := fun k ↦ poly_aeval_zero_mv_aeval _ p
  have hterm : ∀ k : ℕ, ((p : MvPolynomial (Fin 2) ℤ) ^ 2) *
        MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ), S k]
          (wittC₂Int p) =
      1 - (((MvPolynomial.X (0 : Fin 2) + ((k + 1 : ℕ) : MvPolynomial (Fin 2) ℤ)) ^ (p ^ 2) -
          (MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ)) ^ (p ^ 2)) +
        (p : MvPolynomial (Fin 2) ℤ) * ((S (k + 1)) ^ p - (S k) ^ p)) := fun k ↦ by
    have hk := congrArg
      (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ), S k] :
        MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ) (p_sq_mul_wittC₂Int p)
    simp only [map_mul, map_sub, map_add, map_pow, map_one, map_natCast, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, heval_c1 k, ← hS_succ k] at hk
    rw [hk, Nat.cast_add, Nat.cast_one]; ring
  have htel : ((p : MvPolynomial (Fin 2) ℤ) ^ 2) *
      ((∑ k ∈ Finset.range (p ^ 2),
        MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ), S k]
          (wittC₂Int p)) - 1) =
      -((MvPolynomial.X (0 : Fin 2) + ((p ^ 2 : ℕ) : MvPolynomial (Fin 2) ℤ)) ^ (p ^ 2) -
          MvPolynomial.X (0 : Fin 2) ^ (p ^ 2)) -
        (p : MvPolynomial (Fin 2) ℤ) * ((S (p ^ 2)) ^ p - MvPolynomial.X 1 ^ p) := by
    rw [mul_sub, mul_one, Finset.mul_sum]; simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_one, Nat.cast_pow, ← Finset.mul_sum,
      Finset.sum_range_sub
        (fun k : ℕ ↦ (MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ)) ^ (p ^ 2)),
      Finset.sum_range_sub (fun k : ℕ ↦ (S k) ^ p)]
    simp only [Nat.cast_zero, add_zero, S, Finset.range_zero, Finset.sum_empty, Nat.cast_pow]; ring
  change ((p : MvPolynomial (Fin 2) ℤ) ^ 3) ∣ ((p : MvPolynomial (Fin 2) ℤ) ^ 2) *
      ((∑ k ∈ Finset.range (p ^ 2),
        MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ), S k]
          (wittC₂Int p)) - 1)
  rw [htel]
  have hd_p2 : (p : MvPolynomial (Fin 2) ℤ) ∣
      (MvPolynomial.X (0 : Fin 2) + ((p ^ 2 : ℕ) : MvPolynomial (Fin 2) ℤ)) -
        MvPolynomial.X 0 := ⟨(p : MvPolynomial (Fin 2) ℤ), by push_cast; ring⟩
  have hdvd1 : ((p : MvPolynomial (Fin 2) ℤ) ^ 3) ∣
      (MvPolynomial.X (0 : Fin 2) + ((p ^ 2 : ℕ) : MvPolynomial (Fin 2) ℤ)) ^ (p ^ 2) -
        MvPolynomial.X 0 ^ (p ^ 2) := by simpa using dvd_sub_pow_of_dvd_sub hd_p2 2
  have hdvd_S : (p : MvPolynomial (Fin 2) ℤ) ∣ S (p ^ 2) - MvPolynomial.X 1 := by
    have hp_ne : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hmul_sum : (p : MvPolynomial (Fin 2) ℤ) * (S (p ^ 2) - MvPolynomial.X 1) =
        (p : MvPolynomial (Fin 2) ℤ) ^ 2 -
          ((MvPolynomial.X (0 : Fin 2) + ((p ^ 2 : ℕ) : MvPolynomial (Fin 2) ℤ)) ^ p -
            MvPolynomial.X 0 ^ p) := by
      dsimp only [S]; rw [add_sub_cancel_left, Finset.mul_sum]
      have hc1_j : ∀ j : ℕ, (p : MvPolynomial (Fin 2) ℤ) *
            Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + (j : MvPolynomial (Fin 2) ℤ))
              (wittC₁Int p) =
          1 - ((MvPolynomial.X (0 : Fin 2) + ((j + 1 : ℕ) : MvPolynomial (Fin 2) ℤ)) ^ p -
            (MvPolynomial.X (0 : Fin 2) + (j : MvPolynomial (Fin 2) ℤ)) ^ p) := fun j ↦ by
        have hj := congrArg
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + (j : MvPolynomial (Fin 2) ℤ)) :
            ℤ[X] →ₐ[ℤ] MvPolynomial (Fin 2) ℤ) (mul_wittC₁Int p)
        simp only [map_mul, map_sub, map_add, map_pow, map_one, map_natCast, Polynomial.aeval_X]
          at hj
        rw [hj, Nat.cast_add, Nat.cast_one]; ring
      simp_rw [hc1_j]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one,
        Finset.sum_range_sub
          (fun j : ℕ ↦ (MvPolynomial.X (0 : Fin 2) + (j : MvPolynomial (Fin 2) ℤ)) ^ p)]
      simp only [Nat.cast_zero, add_zero, Nat.cast_pow]
    rcases (hmul_sum ▸ dvd_sub dvd_rfl (by simpa [pow_one] using dvd_sub_pow_of_dvd_sub hd_p2 1) :
      ((p : MvPolynomial (Fin 2) ℤ) ^ 2) ∣
        (p : MvPolynomial (Fin 2) ℤ) * (S (p ^ 2) - MvPolynomial.X 1)) with ⟨q, hq⟩
    exact ⟨q, mul_left_cancel₀ hp_ne (by linear_combination hq)⟩
  have hdvd2 : ((p : MvPolynomial (Fin 2) ℤ) ^ 3) ∣
      (p : MvPolynomial (Fin 2) ℤ) * ((S (p ^ 2)) ^ p - MvPolynomial.X 1 ^ p) := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
    exact mul_dvd_mul_left _ (by simpa [pow_one] using dvd_sub_pow_of_dvd_sub hdvd_S 1)
  exact dvd_sub hdvd1.neg_right hdvd2

/-- Integer divisibility identity for the $p^2$-fold sum of $C_2$ along Witt translates. -/
theorem p_dvd_sum_range_wittC₂Int (p : ℕ) [Fact p.Prime] :
    (p : MvPolynomial (Fin 2) ℤ) ∣
      (∑ k ∈ Finset.range (p ^ 2),
        MvPolynomial.aeval
          ![MvPolynomial.X (0 : Fin 2) + (k : MvPolynomial (Fin 2) ℤ),
            MvPolynomial.X 1 +
              ∑ j ∈ Finset.range k,
                Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + (j : MvPolynomial (Fin 2) ℤ))
                  (wittC₁Int p)]
          (wittC₂Int p)) - 1 := by
  have hp2_ne : ((p : MvPolynomial (Fin 2) ℤ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rcases p_cube_dvd_sum_range_wittC₂Int p with ⟨q, hq⟩
  exact ⟨q, mul_left_cancel₀ hp2_ne (by rw [hq]; ring)⟩

/-- The $p^2$-step Witt-translate sum of $C_2$ equals $1$ in any commutative ring of prime
characteristic $p$:
$\sum_{k=0}^{p^2-1} C_2\bigl(x_1 + k,\, x_3 + \sum_{j=0}^{k-1} C_1(x_1 + j)\bigr) = 1$. -/
theorem sum_range_wittC₂Eval_eq_one (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (x₁ x₃ : R) :
    ∑ k ∈ Finset.range (p ^ 2),
      wittC₂Eval p (x₁ + k) (x₃ + ∑ j ∈ Finset.range k, wittC₁Eval p (x₁ + j)) = 1 := by
  rcases p_dvd_sum_range_wittC₂Int p with ⟨q, hq⟩
  let ψ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R := MvPolynomial.aeval ![x₁, x₃]
  have heval := congrArg ψ hq
  simp only [map_sub, map_sum, map_one, map_mul, map_natCast, CharP.cast_eq_zero R p,
    zero_mul, sub_eq_zero] at heval
  rw [← heval]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wittC₂Eval_eq_aeval_int, mv_comp_aeval_eval ![x₁, x₃]]
  refine congr_mv_aeval (fun i ↦ ?_) _
  fin_cases i
  · simp
  · dsimp; simp only [map_add, MvPolynomial.aeval_X, Matrix.cons_val_one, map_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [wittC₁Eval_eq_eval₂_int, show Int.castRingHom R = algebraMap ℤ R from RingHom.ext_int _ _,
      ← Polynomial.aeval_def, eval₂_algHom_int ψ]; simp [ψ]

private lemma aut_pow_apply_of_shift_wittC₁ {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : ℕ} [CharP K p] (σ₁ : Gal(L/K)) {x₁ x₃ : L} (hσx₁ : σ₁ x₁ - x₁ = 1)
    (hσx₃ : have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      σ₁ x₃ - x₃ = wittC₁Eval p x₁) (k : ℕ) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    (σ₁ ^ k) x₃ = x₃ + ∑ j ∈ Finset.range k, wittC₁Eval p (x₁ + j) := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, eq_add_of_sub_eq' hσx₃, map_sum]
    have hshift : ∀ j ∈ Finset.range k,
        σ₁ (wittC₁Eval p (x₁ + j)) = wittC₁Eval p (x₁ + ((j + 1 : ℕ) : L)) := fun j _ ↦ by
      have hev : σ₁ (wittC₁Eval p (x₁ + j)) = σ₁.toRingHom (wittC₁Eval p (x₁ + j)) := rfl
      have hevx : σ₁.toRingHom x₁ = σ₁ x₁ := rfl
      rw [hev, map_wittC₁Eval p σ₁.toRingHom, map_add, map_natCast, hevx, eq_add_of_sub_eq' hσx₁,
        Nat.cast_add, Nat.cast_one]; ring_nf
    rw [Finset.sum_congr rfl hshift, add_assoc]
    have hsum : wittC₁Eval p x₁ + ∑ j ∈ Finset.range k, wittC₁Eval p (x₁ + ((j + 1 : ℕ) : L)) =
        ∑ j ∈ Finset.range (k + 1), wittC₁Eval p (x₁ + (j : L)) := by
      rw [Finset.sum_range_succ' (fun j ↦ wittC₁Eval p (x₁ + (j : L))) k]
      simp only [Nat.cast_zero, add_zero, add_comm]
    rw [hsum]

/-- In a field extension $L/K$ of prime characteristic $p$, if $\sigma_1 \in \mathrm{Gal}(L/K)$
satisfies $\sigma_1(x_1) - x_1 = 1$ and $\sigma_1(x_3) - x_3 = C_1(x_1)$, then
$\sum_{j=0}^{p^2-1} \sigma_1^j(C_2(x_1, x_3)) = 1$. -/
theorem sum_pow_aut_wittC₂Eval_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}
    [Fact p.Prime] [CharP K p] (σ₁ : Gal(L/K)) {x₁ x₃ : L} (hσx₁ : σ₁ x₁ - x₁ = 1)
    (hσx₃ : have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      σ₁ x₃ - x₃ = wittC₁Eval p x₁) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    ∑ j ∈ Finset.range (p ^ 2), (σ₁ ^ j) (wittC₂Eval p x₁ x₃) = 1 := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hterm : ∀ j ∈ Finset.range (p ^ 2), (σ₁ ^ j) (wittC₂Eval p x₁ x₃) =
        wittC₂Eval p (x₁ + j) (x₃ + ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + i)) := fun j _ ↦ by
    have hev : (σ₁ ^ j) (wittC₂Eval p x₁ x₃) = (σ₁ ^ j).toRingHom (wittC₂Eval p x₁ x₃) := rfl
    have hevx1 : (σ₁ ^ j).toRingHom x₁ = (σ₁ ^ j) x₁ := rfl
    have hevx3 : (σ₁ ^ j).toRingHom x₃ = (σ₁ ^ j) x₃ := rfl
    rw [hev, map_wittC₂Eval p (σ₁ ^ j).toRingHom, hevx1, hevx3,
      aut_pow_apply_of_shift_one σ₁ hσx₁ j, aut_pow_apply_of_shift_wittC₁ σ₁ hσx₁ hσx₃ j]
  exact (Finset.sum_congr rfl hterm).trans (sum_range_wittC₂Eval_eq_one p x₁ x₃)

/-- In a cyclic Galois extension $L/K$ of degree $p^2$ in characteristic $p$ with
$\mathrm{Gal}(L/K) = \langle \sigma_1 \rangle$, $\sigma_1(x_1) - x_1 = 1$, and
$\sigma_1(x_3) - x_3 = C_1(x_1)$, the field trace $\mathrm{Tr}_{L/K}(C_2(x_1, x_3))$ equals $1$. -/
theorem trace_wittC₂Eval_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}
    [Fact p.Prime] [CharP K p] [IsGalois K L] (hdeg : Module.finrank K L = p ^ 2)
    (σ₁ : Gal(L/K)) (hgen : Subgroup.zpowers σ₁ = ⊤) {x₁ x₃ : L} (hσx₁ : σ₁ x₁ - x₁ = 1)
    (hσx₃ : have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      σ₁ x₃ - x₃ = wittC₁Eval p x₁) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    Algebra.trace K L (wittC₂Eval p x₁ x₃) = 1 := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let _ : FiniteDimensional K L :=
    Module.finite_of_finrank_pos (hdeg ▸ pow_pos (Fact.out : p.Prime).pos 2)
  exact (algebraMap K L).injective <| by
    rw [map_one, cyclic_aut_pow_sum_eq_trace hdeg σ₁ hgen,
      sum_pow_aut_wittC₂Eval_eq_one σ₁ hσx₁ hσx₃]

/-- In a field extension $L/K$ of prime characteristic $p$, any automorphism $\sigma_1$ satisfying
$\sigma_1(x_1) - x_1 = 1$ and $\sigma_1(x_3) - x_3 = C_1(x_1)$ intertwines
$\wp(C_2(x_1, x_3))$ with $(\sigma_1 - 1) D_2(x_1, x_3)$. -/
theorem wp_wittC₂Eval_eq_sub_wittD₂Eval {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}
    [Fact p.Prime] [CharP K p] (σ₁ : Gal(L/K)) {x₁ x₃ : L} (hσx₁ : σ₁ x₁ - x₁ = 1)
    (hσx₃ : have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      σ₁ x₃ - x₃ = wittC₁Eval p x₁) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    (wittC₂Eval p x₁ x₃) ^ p - wittC₂Eval p x₁ x₃ =
      σ₁ (wittD₂Eval p x₁ x₃) - wittD₂Eval p x₁ x₃ := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  change (wittC₂Eval p x₁ x₃) ^ p - wittC₂Eval p x₁ x₃ =
    σ₁.toRingHom (wittD₂Eval p x₁ x₃) - wittD₂Eval p x₁ x₃
  have hevx1 : σ₁.toRingHom x₁ = σ₁ x₁ := rfl
  have hevx3 : σ₁.toRingHom x₃ = σ₁ x₃ := rfl
  rw [wp_wittC₂Eval p x₁ x₃, map_wittD₂Eval p σ₁.toRingHom, hevx1, hevx3,
    eq_add_of_sub_eq' hσx₁, eq_add_of_sub_eq' hσx₃]

/-- Combined trace-one and Artin–Schreier cocycle identities for $C_2(x_1, x_3)$ and
$D_2(x_1, x_3)$ in a cyclic Galois extension $L/K$ of degree $p^2$ in characteristic $p$. -/
theorem lemma_3_2 {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime]
    [CharP K p] [IsGalois K L] (hdeg : Module.finrank K L = p ^ 2) (σ₁ : Gal(L/K))
    (hgen : Subgroup.zpowers σ₁ = ⊤) (x₁ x₃ : L) (β₁ β₃ : K)
    (hL : IntermediateField.adjoin K ({x₁, x₃} : Set L) = ⊤) (hσx₁ : σ₁ x₁ - x₁ = 1)
    (hσx₃ : have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      σ₁ x₃ - x₃ = wittC₁Eval p x₁)
    (hwp₁ : x₁ ^ p - x₁ = algebraMap K L β₁)
    (hwp₃ : have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K L β₃) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    Algebra.trace K L (wittC₂Eval p x₁ x₃) = 1 ∧
      ∑ j ∈ Finset.range (p ^ 2), (σ₁ ^ j) (wittC₂Eval p x₁ x₃) = 1 ∧
      (wittC₂Eval p x₁ x₃) ^ p - wittC₂Eval p x₁ x₃ =
        σ₁ (wittD₂Eval p x₁ x₃) - wittD₂Eval p x₁ x₃ ∧
      wittD₂Eval p x₁ x₃ = MvPolynomial.eval₂ (ZMod.castHom dvd_rfl L)
          ![x₁, algebraMap K L β₁, x₃, algebraMap K L β₃] (wittD₂ParamPoly p) := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let E₁ : IntermediateField K L := K⟮x₁⟯
  let _ : CharP E₁ p := charP_of_injective_algebraMap (algebraMap K E₁).injective p
  have hx₁_int : IsIntegral K x₁ := IntermediateField.isIntegral_of_aeval_artinSchreier_eq_zero hp1
    ((Polynomial.aeval_artinSchreier_eq_zero_iff p β₁ x₁).mpr hwp₁)
  let _ : FiniteDimensional K E₁ := IntermediateField.adjoin.finiteDimensional hx₁_int
  let u₃ : E₁ := wittD₁Eval p (IntermediateField.AdjoinSimple.gen K x₁) + algebraMap K E₁ β₃
  have hu₃_val : algebraMap E₁ L u₃ = wittD₁Eval p x₁ + algebraMap K L β₃ := by
    change E₁.val.toRingHom (wittD₁Eval p (IntermediateField.AdjoinSimple.gen K x₁)) +
      E₁.val ((algebraMap K E₁) β₃) = _
    rw [map_wittD₁Eval p E₁.val.toRingHom]; rfl
  have hx₃_int : IsIntegral K x₃ := isIntegral_trans x₃ <|
    IntermediateField.isIntegral_of_aeval_artinSchreier_eq_zero hp1
      ((Polynomial.aeval_artinSchreier_eq_zero_iff p u₃ x₃).mpr (hwp₃.trans hu₃_val.symm))
  have hfin_adj : FiniteDimensional K (IntermediateField.adjoin K ({x₁, x₃} : Set L)) :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact hx₁_int
      · exact Set.mem_singleton_iff.mp hz' ▸ hx₃_int
  let _ : FiniteDimensional K (⊤ : IntermediateField K L) := hL ▸ hfin_adj
  let _ : FiniteDimensional K L :=
    Module.Finite.equiv (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv
  have hsum := sum_pow_aut_wittC₂Eval_eq_one σ₁ hσx₁ hσx₃
  have htr : Algebra.trace K L (wittC₂Eval p x₁ x₃) = 1 :=
    (algebraMap K L).injective (by rw [map_one, cyclic_aut_pow_sum_eq_trace hdeg σ₁ hgen, hsum])
  exact ⟨htr, hsum, wp_wittC₂Eval_eq_sub_wittD₂Eval σ₁ hσx₁ hσx₃,
    wittD₂Eval_eq_param_of_pow_sub_eq p hwp₁ hwp₃⟩

/-! ### 6. Automorphism Extension Across Simple Artin–Schreier Steps -/

private noncomputable def adjoinRootASEquiv {E L : Type*} [Field E] [Field L] [Algebra E L]
    {p : ℕ} [Fact p.Prime] [CharP E p] {u : E} {x : L} (hx_wp : x ^ p - x = algebraMap E L u)
    (hx_not_bot : x ∉ (⊥ : IntermediateField E L)) (htop : (E⟮x⟯ : IntermediateField E L) = ⊤) :
    AdjoinRoot (Polynomial.artinSchreier p u) ≃ₐ[E] L :=
  have hx_root : Polynomial.aeval x (Polynomial.artinSchreier p u) = 0 :=
    (Polynomial.aeval_artinSchreier_eq_zero_iff p u x).mpr hx_wp
  have hint_x : IsIntegral E x := IntermediateField.isIntegral_of_aeval_artinSchreier_eq_zero
    (Fact.out : p.Prime).one_lt hx_root
  have hminpoly : minpoly E x = Polynomial.artinSchreier p u :=
    IntermediateField.minpoly_eq_artinSchreier_of_notMem_bot p hx_root hx_not_bot
  ((AdjoinRoot.algEquivOfEq E (Polynomial.artinSchreier p u) (minpoly E x) hminpoly.symm).trans
    (IntermediateField.adjoinRootEquivAdjoin E hint_x)).trans
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)

private noncomputable def liftEndAS {K₀ E L : Type*} [Field K₀] [Field E] [Field L]
    [Algebra K₀ E] [Algebra K₀ L] [Algebra E L] [IsScalarTower K₀ E L] {p : ℕ} [Fact p.Prime]
    [CharP K₀ p] {u : E} {x : L} (hx_wp : x ^ p - x = algebraMap E L u)
    (hx_not_bot : x ∉ (⊥ : IntermediateField E L)) (htop : (E⟮x⟯ : IntermediateField E L) = ⊤)
    (τ : Gal(E/K₀)) {y : L} (hy_wp : y ^ p - y = algebraMap E L (τ u)) : L →ₐ[K₀] L :=
  let _ : CharP E p := charP_of_injective_algebraMap (algebraMap K₀ E).injective p
  let eRoot := adjoinRootASEquiv hx_wp hx_not_bot htop
  have hy_eval : (Polynomial.artinSchreier p u).eval₂ ((algebraMap E L).comp τ.toRingHom) y =
      0 := by rw [Polynomial.eval₂_artinSchreier, RingHom.comp_apply]; exact sub_eq_zero.mpr hy_wp
  { (AdjoinRoot.lift ((algebraMap E L).comp τ.toRingHom) y hy_eval).comp eRoot.symm.toRingHom with
    commutes' := fun k ↦ by
      rw [IsScalarTower.algebraMap_apply K₀ E L]
      have he : eRoot.symm (algebraMap E L (algebraMap K₀ E k)) =
          AdjoinRoot.of (Polynomial.artinSchreier p u) (algebraMap K₀ E k) := by
        rw [AlgEquiv.symm_apply_eq]; exact (eRoot.commutes _).symm
      change AdjoinRoot.lift ((algebraMap E L).comp τ.toRingHom) y hy_eval
        (eRoot.symm (algebraMap E L (algebraMap K₀ E k))) = _
      rw [he, AdjoinRoot.lift_of hy_eval, RingHom.comp_apply]
      change algebraMap E L (τ (algebraMap K₀ E k)) = _
      rw [τ.commutes, ← IsScalarTower.algebraMap_apply K₀ E L] }

private lemma liftEndAS_algebraMap {K₀ E L : Type*} [Field K₀] [Field E] [Field L]
    [Algebra K₀ E] [Algebra K₀ L] [Algebra E L] [IsScalarTower K₀ E L] {p : ℕ} [Fact p.Prime]
    [CharP K₀ p] {u : E} {x : L} (hx_wp : x ^ p - x = algebraMap E L u)
    (hx_not_bot : x ∉ (⊥ : IntermediateField E L)) (htop : (E⟮x⟯ : IntermediateField E L) = ⊤)
    (τ : Gal(E/K₀)) {y : L} (hy_wp : y ^ p - y = algebraMap E L (τ u)) (e : E) :
    liftEndAS hx_wp hx_not_bot htop τ hy_wp (algebraMap E L e) = algebraMap E L (τ e) := by
  let _ : CharP E p := charP_of_injective_algebraMap (algebraMap K₀ E).injective p
  let eRoot := adjoinRootASEquiv hx_wp hx_not_bot htop
  have hy_eval : (Polynomial.artinSchreier p u).eval₂ ((algebraMap E L).comp τ.toRingHom) y =
      0 := by rw [Polynomial.eval₂_artinSchreier, RingHom.comp_apply]; exact sub_eq_zero.mpr hy_wp
  have he : eRoot.symm (algebraMap E L e) = AdjoinRoot.of (Polynomial.artinSchreier p u) e := by
    rw [AlgEquiv.symm_apply_eq]; exact (eRoot.commutes e).symm
  change AdjoinRoot.lift ((algebraMap E L).comp τ.toRingHom) y hy_eval
    (eRoot.symm (algebraMap E L e)) = algebraMap E L (τ e)
  rw [he, AdjoinRoot.lift_of hy_eval, RingHom.comp_apply]; rfl

private lemma liftEndAS_gen {K₀ E L : Type*} [Field K₀] [Field E] [Field L]
    [Algebra K₀ E] [Algebra K₀ L] [Algebra E L] [IsScalarTower K₀ E L] {p : ℕ} [Fact p.Prime]
    [CharP K₀ p] {u : E} {x : L} (hx_wp : x ^ p - x = algebraMap E L u)
    (hx_not_bot : x ∉ (⊥ : IntermediateField E L)) (htop : (E⟮x⟯ : IntermediateField E L) = ⊤)
    (τ : Gal(E/K₀)) {y : L} (hy_wp : y ^ p - y = algebraMap E L (τ u)) :
    liftEndAS hx_wp hx_not_bot htop τ hy_wp x = y := by
  let _ : CharP E p := charP_of_injective_algebraMap (algebraMap K₀ E).injective p
  let eRoot := adjoinRootASEquiv hx_wp hx_not_bot htop
  have hy_eval : (Polynomial.artinSchreier p u).eval₂ ((algebraMap E L).comp τ.toRingHom) y =
      0 := by rw [Polynomial.eval₂_artinSchreier, RingHom.comp_apply]; exact sub_eq_zero.mpr hy_wp
  have hx_symm : eRoot.symm x = AdjoinRoot.root (Polynomial.artinSchreier p u) := by
    rw [AlgEquiv.symm_apply_eq]
    simp only [eRoot, adjoinRootASEquiv, AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root,
      IntermediateField.adjoinRootEquivAdjoin_apply_root]; rfl
  change AdjoinRoot.lift ((algebraMap E L).comp τ.toRingHom) y hy_eval (eRoot.symm x) = y
  rw [hx_symm, AdjoinRoot.lift_root hy_eval]

private lemma algHom_eq_of_eq_on_base_and_gen {K₀ E L : Type*} [Field K₀] [Field E] [Field L]
    [Algebra K₀ L] [Algebra E L]
    {x : L} (htop : (E⟮x⟯ : IntermediateField E L) = ⊤) {f₁ f₂ : L →ₐ[K₀] L}
    (hE : ∀ e : E, f₁ (algebraMap E L e) = f₂ (algebraMap E L e)) (hx : f₁ x = f₂ x) :
    f₁ = f₂ := by
  have hext : ∀ z ∈ (E⟮x⟯ : IntermediateField E L), f₁ z = f₂ z := fun z hz ↦ by
    induction hz using IntermediateField.adjoin_induction with
    | mem _ ha => exact Set.mem_singleton_iff.mp ha ▸ hx
    | algebraMap e => exact hE e
    | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
    | inv _ _ ha => rw [map_inv₀, map_inv₀, ha]
    | mul _ _ _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  exact AlgHom.ext fun z ↦ hext z (htop ▸ IntermediateField.mem_top)

private lemma liftEndAS_bijective {K₀ E L : Type*} [Field K₀] [Field E] [Field L]
    [Algebra K₀ E] [Algebra K₀ L] [Algebra E L] [IsScalarTower K₀ E L] {p : ℕ} [Fact p.Prime]
    [CharP K₀ p] {u : E} {x : L} (hx_wp : x ^ p - x = algebraMap E L u)
    (hx_not_bot : x ∉ (⊥ : IntermediateField E L)) (htop : (E⟮x⟯ : IntermediateField E L) = ⊤)
    (τ : Gal(E/K₀)) {y : L} (hy_wp : y ^ p - y = algebraMap E L (τ u)) :
    Function.Bijective (liftEndAS hx_wp hx_not_bot htop τ hy_wp) := by
  let _ : CharP E p := charP_of_injective_algebraMap (algebraMap K₀ E).injective p
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  let φ : L →ₐ[K₀] L := liftEndAS hx_wp hx_not_bot htop τ hy_wp
  have hx_root : Polynomial.aeval x (Polynomial.artinSchreier p u) = 0 :=
    (Polynomial.aeval_artinSchreier_eq_zero_iff p u x).mpr hx_wp
  let _ : FiniteDimensional E L :=
    IntermediateField.finiteDimensional_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top
      (Fact.out : p.Prime).one_lt hx_root htop
  have hy_not_bot : y ∉ (⊥ : IntermediateField E L) := fun hy_mem ↦ by
    rcases IntermediateField.mem_bot.mp hy_mem with ⟨e, rfl⟩; rw [← map_pow, ← map_sub] at hy_wp
    have he'_eq : (τ.symm e) ^ p - τ.symm e = u := τ.injective <| by
      rw [map_sub, map_pow, τ.apply_symm_apply, (algebraMap E L).injective hy_wp]
    have hx_root' : Polynomial.aeval (algebraMap E L (τ.symm e))
        (Polynomial.artinSchreier p u) = 0 := by
      rw [Polynomial.aeval_artinSchreier_eq_zero_iff, ← map_pow, ← map_sub, he'_eq]
    obtain ⟨c, hc⟩ :=
      (Polynomial.aeval_artinSchreier_eq_zero_iff_exists_zmod p hx_root' x).mp hx_root
    have hc' : x = algebraMap E L (τ.symm e) + (c.val : L) := by simpa [ZMod.natCast_val] using hc
    exact hx_not_bot (hc' ▸ (⊥ : IntermediateField E L).add_mem
      (IntermediateField.algebraMap_mem _ _) (IntermediateField.natCast_mem _ _))
  have hy_root : Polynomial.aeval y (Polynomial.artinSchreier p (τ u)) = 0 :=
    (Polynomial.aeval_artinSchreier_eq_zero_iff p (τ u) y).mpr hy_wp
  have htop_y : (E⟮y⟯ : IntermediateField E L) = ⊤ := by
    have hfin_eq : Module.finrank E (E⟮y⟯ : IntermediateField E L).toSubmodule =
        Module.finrank E L := by
      change Module.finrank E (E⟮y⟯ : IntermediateField E L) = Module.finrank E L
      rw [IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p hy_root hy_not_bot,
        IntermediateField.finrank_eq_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top p hx_root
          hx_not_bot htop]
    exact SetLike.coe_injective
      (congrArg (fun S : Submodule E L ↦ (S : Set L)) (Submodule.eq_top_of_finrank_eq hfin_eq))
  refine ⟨φ.injective, fun z ↦ ?_⟩
  have hsub : IntermediateField.adjoin K₀ (Set.insert y (Set.range (algebraMap E L))) ≤
      φ.fieldRange := by
    rw [IntermediateField.adjoin_le_iff]; rintro w (rfl | ⟨e, rfl⟩)
    · exact ⟨x, liftEndAS_gen hx_wp hx_not_bot htop τ hy_wp⟩
    · exact ⟨algebraMap E L (τ.symm e),
        (liftEndAS_algebraMap hx_wp hx_not_bot htop τ hy_wp (τ.symm e)).trans
          (congrArg (algebraMap E L) (τ.apply_symm_apply e))⟩
  apply hsub; have hw : z ∈ (E⟮y⟯ : IntermediateField E L) := htop_y ▸ IntermediateField.mem_top
  induction hw using IntermediateField.adjoin_induction with
  | mem _ ha =>
    exact Set.mem_singleton_iff.mp ha ▸ IntermediateField.subset_adjoin K₀ _ (Set.mem_insert _ _)
  | algebraMap e => exact IntermediateField.subset_adjoin K₀ _ (Set.mem_insert_of_mem y ⟨e, rfl⟩)
  | add _ _ _ _ iha ihb => exact add_mem iha ihb
  | inv _ _ iha => exact inv_mem iha
  | mul _ _ _ _ iha ihb => exact mul_mem iha ihb

/-- Lift a base automorphism $\tau \in \mathrm{Gal}(E / K_0)$ across a simple Artin–Schreier
extension $L = E(x)$ (with $x^p - x = u$ and $x \notin E$) to an automorphism
$\tilde{\tau} \in \mathrm{Gal}(L / K_0)$ sending $x$ to a prescribed root $y \in L$ of
$Y^p - Y = \tau(u)$. -/
noncomputable def liftAutArtinSchreier {K₀ E L : Type*} [Field K₀] [Field E] [Field L]
    [Algebra K₀ E] [Algebra K₀ L] [Algebra E L] [IsScalarTower K₀ E L] {p : ℕ} [Fact p.Prime]
    [CharP K₀ p] {u : E} {x : L} (hx_wp : x ^ p - x = algebraMap E L u)
    (hx_not_bot : x ∉ (⊥ : IntermediateField E L)) (htop : (E⟮x⟯ : IntermediateField E L) = ⊤)
    (τ : Gal(E/K₀)) {y : L} (hy_wp : y ^ p - y = algebraMap E L (τ u)) : Gal(L/K₀) :=
  AlgEquiv.ofBijective (liftEndAS hx_wp hx_not_bot htop τ hy_wp)
    (liftEndAS_bijective hx_wp hx_not_bot htop τ hy_wp)

/-- `liftAutArtinSchreier` extends $\tau$ on `algebraMap E L`. -/
@[simp, grind =]
theorem liftAutArtinSchreier_algebraMap {K₀ E L : Type*} [Field K₀] [Field E] [Field L]
    [Algebra K₀ E] [Algebra K₀ L] [Algebra E L] [IsScalarTower K₀ E L] {p : ℕ} [Fact p.Prime]
    [CharP K₀ p] {u : E} {x : L} (hx_wp : x ^ p - x = algebraMap E L u)
    (hx_not_bot : x ∉ (⊥ : IntermediateField E L)) (htop : (E⟮x⟯ : IntermediateField E L) = ⊤)
    (τ : Gal(E/K₀)) {y : L} (hy_wp : y ^ p - y = algebraMap E L (τ u)) (e : E) :
    liftAutArtinSchreier hx_wp hx_not_bot htop τ hy_wp (algebraMap E L e) =
      algebraMap E L (τ e) := liftEndAS_algebraMap hx_wp hx_not_bot htop τ hy_wp e

/-- `liftAutArtinSchreier` sends the Artin–Schreier generator $x$ to $y$. -/
@[simp, grind =]
theorem liftAutArtinSchreier_gen {K₀ E L : Type*} [Field K₀] [Field E] [Field L]
    [Algebra K₀ E] [Algebra K₀ L] [Algebra E L] [IsScalarTower K₀ E L] {p : ℕ} [Fact p.Prime]
    [CharP K₀ p] {u : E} {x : L} (hx_wp : x ^ p - x = algebraMap E L u)
    (hx_not_bot : x ∉ (⊥ : IntermediateField E L)) (htop : (E⟮x⟯ : IntermediateField E L) = ⊤)
    (τ : Gal(E/K₀)) {y : L} (hy_wp : y ^ p - y = algebraMap E L (τ u)) :
    liftAutArtinSchreier hx_wp hx_not_bot htop τ hy_wp x = y :=
  liftEndAS_gen hx_wp hx_not_bot htop τ hy_wp

/-- Uniqueness of `liftAutArtinSchreier`: any $\sigma \in \mathrm{Gal}(L / K_0)$ extending $\tau$
on $E$ and sending $x$ to $y$ equals `liftAutArtinSchreier`. -/
theorem eq_liftAutArtinSchreier_of_eq_on_base_and_gen {K₀ E L : Type*} [Field K₀] [Field E]
    [Field L] [Algebra K₀ E] [Algebra K₀ L] [Algebra E L] [IsScalarTower K₀ E L] {p : ℕ}
    [Fact p.Prime] [CharP K₀ p] {u : E} {x : L} (hx_wp : x ^ p - x = algebraMap E L u)
    (hx_not_bot : x ∉ (⊥ : IntermediateField E L)) (htop : (E⟮x⟯ : IntermediateField E L) = ⊤)
    (τ : Gal(E/K₀)) {y : L} (hy_wp : y ^ p - y = algebraMap E L (τ u))
    (σ : Gal(L/K₀)) (hE : ∀ e : E, σ (algebraMap E L e) = algebraMap E L (τ e))
    (hx : σ x = y) : σ = liftAutArtinSchreier hx_wp hx_not_bot htop τ hy_wp := by
  apply AlgEquiv.coe_toAlgHom_injective; exact algHom_eq_of_eq_on_base_and_gen htop
    (fun e ↦ (hE e).trans (liftAutArtinSchreier_algebraMap hx_wp hx_not_bot htop τ hy_wp e).symm)
    (hx.trans (liftAutArtinSchreier_gen hx_wp hx_not_bot htop τ hy_wp).symm)

end Papers.arxiv_2403_02442
