module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "On Generalized
   Bihyperbolic Third-order Jacobsthal Polynomials", arXiv:2404.05738 (v1),
   https://arxiv.org/abs/2404.05738v1, DOI: https://doi.org/10.21136/MB.2024.0037-24. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.Bihyperbolic
public import PaperLib.NumberTheory.FibonacciPolynomial.ThirdOrderJacobsthal

/-!
# Generalized Bihyperbolic Third-Order Jacobsthal Polynomials: Definitions and Recurrences

This module formalizes Section 2 of Gamaliel Cerda-Morales, *"On Generalized
Bihyperbolic Third-order Jacobsthal Polynomials"* (`arXiv:2404.05738v1`).

Over any commutative ring `R`, for shift parameters `a b c : ℕ` and index `n : ℕ`, the `n`-th
generalized bihyperbolic third-order Jacobsthal polynomial is defined by
`genBihyperbolicJacobsthal x a b c n = J^{(3)}_n(x) + J^{(3)}_{n+a}(x) j₁ + J^{(3)}_{n+b}(x) j₂ +
J^{(3)}_{n+c}(x) j₃` in `Bihyperbolic R`, with the standard bihyperbolic third-order Jacobsthal
polynomial `bihyperbolicJacobsthal x n` obtained at `(a, b, c) = (1, 2, 3)`.

## Main declarations

* `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal`: generalized bihyperbolic third-order
  Jacobsthal polynomial over a commutative ring `R`, with basis expansions
  `genBihyperbolicJacobsthal_def`, `genBihyperbolicJacobsthal_eq_smul`, `@[simp, grind =]`
  coordinate projections `coord₀_genBihyperbolicJacobsthal` through
  `coord₃_genBihyperbolicJacobsthal`, and base-change functoriality
  `map_genBihyperbolicJacobsthal`.
* `Papers.arxiv_2404_05738.bihyperbolicJacobsthal`: specialization `(a, b, c) = (1, 2, 3)` with
  `@[simp] bihyperbolicJacobsthal_def`.
* `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal_zero`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal_one`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal_two`: initial value formulas at
  `n = 0, 1, 2`.
* `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal_add_three`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal_recurrence`: fourth-order linear recurrence.
* `Papers.arxiv_2404_05738.thirdOrderJacobsthal_add_two`: inhomogeneous two-step relation for
  evaluated third-order Jacobsthal polynomials over any commutative ring `R`.
* `Papers.arxiv_2404_05738.thetaElem`: auxiliary element `1 + x ^ a j₁ + x ^ b j₂ + x ^ c j₃`
  with `thetaElem_def` and `@[simp, grind =]` coordinate lemmas `coord₀_thetaElem` through
  `coord₃_thetaElem`.
* `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal_three_term_sum`: three-term power identity.

## Source correspondence

Formalizes `main.tex` (`arXiv:2404.05738v1`), Section 2:
* Equation `\eqref{e2}`: `genBihyperbolicJacobsthal`, `genBihyperbolicJacobsthal_def`,
  `genBihyperbolicJacobsthal_eq_smul`.
* Equation `\eqref{e3}` and specialization `(1, 2, 3)`: `genBihyperbolicJacobsthal_zero`,
  `genBihyperbolicJacobsthal_one`, `genBihyperbolicJacobsthal_two`, `bihyperbolicJacobsthal`,
  `bihyperbolicJacobsthal_def`.
* Theorem 2.1 (`\eqref{rec}`): `genBihyperbolicJacobsthal_add_three`,
  `genBihyperbolicJacobsthal_recurrence`.
* Lemma 2.2 (`\ref{lem1}`): `thirdOrderJacobsthal_add_two` (generalized from `x ^ 3 ≠ 1` to any
  commutative ring `R`).
* Theorem 2.3: `thetaElem`, `genBihyperbolicJacobsthal_three_term_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_05738

/-! ### Definitions and coordinate API -/

/-- The `n`-th generalized bihyperbolic third-order Jacobsthal polynomial
`BJ^{(a,b,c)}_n(x) = J^{(3)}_n(x) + J^{(3)}_{n+a}(x) j₁ + J^{(3)}_{n+b}(x) j₂ +
J^{(3)}_{n+c}(x) j₃` over a commutative ring `R`. -/
noncomputable def genBihyperbolicJacobsthal {R : Type*} [CommRing R]
    (x : R) (a b c n : ℕ) : Bihyperbolic R :=
  Bihyperbolic.mk₄
    ((Polynomial.thirdOrderJacobsthalPoly R n).eval x)
    ((Polynomial.thirdOrderJacobsthalPoly R (n + a)).eval x)
    ((Polynomial.thirdOrderJacobsthalPoly R (n + b)).eval x)
    ((Polynomial.thirdOrderJacobsthalPoly R (n + c)).eval x)

/-- Expansion of `genBihyperbolicJacobsthal x a b c n` in the canonical basis `(1, j₁, j₂, j₃)`
via `algebraMap R (Bihyperbolic R)`. -/
theorem genBihyperbolicJacobsthal_def {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    genBihyperbolicJacobsthal x a b c n =
      algebraMap R (Bihyperbolic R) ((Polynomial.thirdOrderJacobsthalPoly R n).eval x) +
        algebraMap R (Bihyperbolic R)
          ((Polynomial.thirdOrderJacobsthalPoly R (n + a)).eval x) * Bihyperbolic.j₁ +
        algebraMap R (Bihyperbolic R)
          ((Polynomial.thirdOrderJacobsthalPoly R (n + b)).eval x) * Bihyperbolic.j₂ +
        algebraMap R (Bihyperbolic R)
          ((Polynomial.thirdOrderJacobsthalPoly R (n + c)).eval x) * Bihyperbolic.j₃ :=
  Bihyperbolic.mk₄_eq_algebraMap_add _ _ _ _

/-- Expansion of `genBihyperbolicJacobsthal x a b c n` as an `R`-linear combination of
`(1, j₁, j₂, j₃)`. -/
theorem genBihyperbolicJacobsthal_eq_smul {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    genBihyperbolicJacobsthal x a b c n =
      (Polynomial.thirdOrderJacobsthalPoly R n).eval x • (1 : Bihyperbolic R) +
        (Polynomial.thirdOrderJacobsthalPoly R (n + a)).eval x • Bihyperbolic.j₁ +
        (Polynomial.thirdOrderJacobsthalPoly R (n + b)).eval x • Bihyperbolic.j₂ +
        (Polynomial.thirdOrderJacobsthalPoly R (n + c)).eval x • Bihyperbolic.j₃ :=
  Bihyperbolic.mk₄_eq_smul_add _ _ _ _

/-- Zeroth coordinate of `genBihyperbolicJacobsthal x a b c n`. -/
@[simp, grind =]
theorem coord₀_genBihyperbolicJacobsthal {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    Bihyperbolic.coord₀ (genBihyperbolicJacobsthal x a b c n) =
      (Polynomial.thirdOrderJacobsthalPoly R n).eval x := rfl

/-- First coordinate of `genBihyperbolicJacobsthal x a b c n`. -/
@[simp, grind =]
theorem coord₁_genBihyperbolicJacobsthal {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    Bihyperbolic.coord₁ (genBihyperbolicJacobsthal x a b c n) =
      (Polynomial.thirdOrderJacobsthalPoly R (n + a)).eval x := rfl

/-- Second coordinate of `genBihyperbolicJacobsthal x a b c n`. -/
@[simp, grind =]
theorem coord₂_genBihyperbolicJacobsthal {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    Bihyperbolic.coord₂ (genBihyperbolicJacobsthal x a b c n) =
      (Polynomial.thirdOrderJacobsthalPoly R (n + b)).eval x := rfl

/-- Third coordinate of `genBihyperbolicJacobsthal x a b c n`. -/
@[simp, grind =]
theorem coord₃_genBihyperbolicJacobsthal {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    Bihyperbolic.coord₃ (genBihyperbolicJacobsthal x a b c n) =
      (Polynomial.thirdOrderJacobsthalPoly R (n + c)).eval x := rfl

/-- Ring homomorphisms commute with `genBihyperbolicJacobsthal`. -/
theorem map_genBihyperbolicJacobsthal {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (a b c n : ℕ) :
    Bihyperbolic.mapRingHom f (genBihyperbolicJacobsthal x a b c n) =
      genBihyperbolicJacobsthal (f x) a b c n := by
  ext <;> simp [← Polynomial.eval_map_apply]

/-- The `n`-th bihyperbolic third-order Jacobsthal polynomial `BJ_n(x) = BJ^{(1,2,3)}_n(x)`. -/
noncomputable def bihyperbolicJacobsthal {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    Bihyperbolic R :=
  genBihyperbolicJacobsthal x 1 2 3 n

/-- Unfolding equation `bihyperbolicJacobsthal x n = genBihyperbolicJacobsthal x 1 2 3 n`. -/
@[simp]
theorem bihyperbolicJacobsthal_def {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    bihyperbolicJacobsthal x n = genBihyperbolicJacobsthal x 1 2 3 n := rfl

/-! ### Initial value formulas -/

/-- Initial value at `n = 0`:
`BJ^{(a,b,c)}_0(x) = J^{(3)}_a(x) j₁ + J^{(3)}_b(x) j₂ + J^{(3)}_c(x) j₃`. -/
theorem genBihyperbolicJacobsthal_zero {R : Type*} [CommRing R] (x : R) (a b c : ℕ) :
    genBihyperbolicJacobsthal x a b c 0 =
      (Polynomial.thirdOrderJacobsthalPoly R a).eval x • Bihyperbolic.j₁ +
        (Polynomial.thirdOrderJacobsthalPoly R b).eval x • Bihyperbolic.j₂ +
        (Polynomial.thirdOrderJacobsthalPoly R c).eval x • Bihyperbolic.j₃ := by
  ext <;> simp

/-- Initial value at `n = 1`:
`BJ^{(a,b,c)}_1(x) = 1 + J^{(3)}_{a+1}(x) j₁ + J^{(3)}_{b+1}(x) j₂ + J^{(3)}_{c+1}(x) j₃`. -/
theorem genBihyperbolicJacobsthal_one {R : Type*} [CommRing R] (x : R) (a b c : ℕ) :
    genBihyperbolicJacobsthal x a b c 1 =
      1 + (Polynomial.thirdOrderJacobsthalPoly R (a + 1)).eval x • Bihyperbolic.j₁ +
        (Polynomial.thirdOrderJacobsthalPoly R (b + 1)).eval x • Bihyperbolic.j₂ +
        (Polynomial.thirdOrderJacobsthalPoly R (c + 1)).eval x • Bihyperbolic.j₃ := by
  ext <;> simp [Nat.add_comm]

/-- Initial value at `n = 2`:
`BJ^{(a,b,c)}_2(x) = (x - 1) + J^{(3)}_{a+2}(x) j₁ + J^{(3)}_{b+2}(x) j₂ +
J^{(3)}_{c+2}(x) j₃`. -/
theorem genBihyperbolicJacobsthal_two {R : Type*} [CommRing R] (x : R) (a b c : ℕ) :
    genBihyperbolicJacobsthal x a b c 2 =
      (x - 1) • (1 : Bihyperbolic R) +
        (Polynomial.thirdOrderJacobsthalPoly R (a + 2)).eval x • Bihyperbolic.j₁ +
        (Polynomial.thirdOrderJacobsthalPoly R (b + 2)).eval x • Bihyperbolic.j₂ +
        (Polynomial.thirdOrderJacobsthalPoly R (c + 2)).eval x • Bihyperbolic.j₃ := by
  ext <;> simp [Nat.add_comm]

/-! ### Linear recurrence and three-term power sum identity -/

private lemma eval_thirdOrderJacobsthalPoly_add_three {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (Polynomial.thirdOrderJacobsthalPoly R (k + 3)).eval x =
      (x - 1) * (Polynomial.thirdOrderJacobsthalPoly R (k + 2)).eval x +
        (x - 1) * (Polynomial.thirdOrderJacobsthalPoly R (k + 1)).eval x +
        x * (Polynomial.thirdOrderJacobsthalPoly R k).eval x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.thirdOrderJacobsthalPoly_add_three R k)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one] using h

/-- Fourth-order linear recurrence in shifted-index form:
`BJ^{(a,b,c)}_{n+3}(x) = (x - 1) • BJ^{(a,b,c)}_{n+2}(x) + (x - 1) • BJ^{(a,b,c)}_{n+1}(x) +
x • BJ^{(a,b,c)}_n(x)`. -/
theorem genBihyperbolicJacobsthal_add_three {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    genBihyperbolicJacobsthal x a b c (n + 3) =
      (x - 1) • genBihyperbolicJacobsthal x a b c (n + 2) +
        (x - 1) • genBihyperbolicJacobsthal x a b c (n + 1) +
        x • genBihyperbolicJacobsthal x a b c n := by
  ext <;>
    simp only [map_add, map_smul, smul_eq_mul, coord₀_genBihyperbolicJacobsthal,
      coord₁_genBihyperbolicJacobsthal, coord₂_genBihyperbolicJacobsthal,
      coord₃_genBihyperbolicJacobsthal, Nat.add_right_comm _ _ a, Nat.add_right_comm _ _ b,
      Nat.add_right_comm _ _ c, eval_thirdOrderJacobsthalPoly_add_three]

/-- Fourth-order linear recurrence for `3 ≤ n`:
`BJ^{(a,b,c)}_n(x) = (x - 1) • BJ^{(a,b,c)}_{n-1}(x) + (x - 1) • BJ^{(a,b,c)}_{n-2}(x) +
x • BJ^{(a,b,c)}_{n-3}(x)`. -/
theorem genBihyperbolicJacobsthal_recurrence {R : Type*} [CommRing R] (x : R) (a b c : ℕ)
    {n : ℕ} (hn : 3 ≤ n) :
    genBihyperbolicJacobsthal x a b c n =
      (x - 1) • genBihyperbolicJacobsthal x a b c (n - 1) +
        (x - 1) • genBihyperbolicJacobsthal x a b c (n - 2) +
        x • genBihyperbolicJacobsthal x a b c (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel] using genBihyperbolicJacobsthal_add_three x a b c m

/-- Inhomogeneous two-step identity for evaluated third-order Jacobsthal polynomials over any
commutative ring `R`: `J^{(3)}_{n+2}(x) = -J^{(3)}_{n+1}(x) - J^{(3)}_n(x) + x ^ (n + 1)`. -/
theorem thirdOrderJacobsthal_add_two {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (Polynomial.thirdOrderJacobsthalPoly R (n + 2)).eval x =
      -(Polynomial.thirdOrderJacobsthalPoly R (n + 1)).eval x -
        (Polynomial.thirdOrderJacobsthalPoly R n).eval x + x ^ (n + 1) :=
  Polynomial.eval_thirdOrderJacobsthalPoly_add_two x n

/-- The bihyperbolic element `Θ(x) = 1 + x ^ a j₁ + x ^ b j₂ + x ^ c j₃`. -/
def thetaElem {R : Type*} [CommRing R] (x : R) (a b c : ℕ) : Bihyperbolic R :=
  1 + x ^ a • Bihyperbolic.j₁ + x ^ b • Bihyperbolic.j₂ + x ^ c • Bihyperbolic.j₃

/-- Unfolding equation for `thetaElem`. -/
theorem thetaElem_def {R : Type*} [CommRing R] (x : R) (a b c : ℕ) :
    thetaElem x a b c =
      1 + x ^ a • Bihyperbolic.j₁ + x ^ b • Bihyperbolic.j₂ + x ^ c • Bihyperbolic.j₃ := rfl

/-- Zeroth coordinate of `thetaElem x a b c`. -/
@[simp, grind =]
theorem coord₀_thetaElem {R : Type*} [CommRing R] (x : R) (a b c : ℕ) :
    Bihyperbolic.coord₀ (thetaElem x a b c) = 1 := by
  simp [thetaElem_def]

/-- First coordinate of `thetaElem x a b c`. -/
@[simp, grind =]
theorem coord₁_thetaElem {R : Type*} [CommRing R] (x : R) (a b c : ℕ) :
    Bihyperbolic.coord₁ (thetaElem x a b c) = x ^ a := by
  simp [thetaElem_def]

/-- Second coordinate of `thetaElem x a b c`. -/
@[simp, grind =]
theorem coord₂_thetaElem {R : Type*} [CommRing R] (x : R) (a b c : ℕ) :
    Bihyperbolic.coord₂ (thetaElem x a b c) = x ^ b := by
  simp [thetaElem_def]

/-- Third coordinate of `thetaElem x a b c`. -/
@[simp, grind =]
theorem coord₃_thetaElem {R : Type*} [CommRing R] (x : R) (a b c : ℕ) :
    Bihyperbolic.coord₃ (thetaElem x a b c) = x ^ c := by
  simp [thetaElem_def]

private lemma eval_thirdOrderJacobsthalPoly_three_term_sum {R : Type*} [CommRing R]
    (x : R) (k : ℕ) :
    (Polynomial.thirdOrderJacobsthalPoly R (k + 2)).eval x +
        (Polynomial.thirdOrderJacobsthalPoly R (k + 1)).eval x +
        (Polynomial.thirdOrderJacobsthalPoly R k).eval x =
      x ^ (k + 1) := by
  rw [thirdOrderJacobsthal_add_two]
  abel

/-- Three-term power sum identity:
`BJ^{(a,b,c)}_{n+2}(x) + BJ^{(a,b,c)}_{n+1}(x) + BJ^{(a,b,c)}_n(x) =
x ^ (n + 1) • (1 + x ^ a j₁ + x ^ b j₂ + x ^ c j₃)`. -/
theorem genBihyperbolicJacobsthal_three_term_sum {R : Type*} [CommRing R] (x : R) (a b c n : ℕ) :
    genBihyperbolicJacobsthal x a b c (n + 2) +
        genBihyperbolicJacobsthal x a b c (n + 1) +
        genBihyperbolicJacobsthal x a b c n =
      x ^ (n + 1) • thetaElem x a b c := by
  ext <;>
    simp only [map_add, map_smul, smul_eq_mul, coord₀_genBihyperbolicJacobsthal,
      coord₁_genBihyperbolicJacobsthal, coord₂_genBihyperbolicJacobsthal,
      coord₃_genBihyperbolicJacobsthal, coord₀_thetaElem, coord₁_thetaElem, coord₂_thetaElem,
      coord₃_thetaElem, Nat.add_right_comm _ _ a, Nat.add_right_comm _ _ b,
      Nat.add_right_comm _ _ c, eval_thirdOrderJacobsthalPoly_three_term_sum, mul_one, ← pow_add]

end Papers.arxiv_2404_05738
