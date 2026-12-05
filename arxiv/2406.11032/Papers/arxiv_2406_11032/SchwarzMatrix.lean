module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, "$a$-potent Schwarz matrices and
Bessel-like Jacobi polynomials", arXiv:2406.11032, https://arxiv.org/abs/2406.11032. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11032/README.md. -/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

/-!
# Schwarz Matrices, Three-Term Recurrences, Parity Splitting, and Resolvent Formula

This module formalizes the foundational algebraic constructions and identities for Schwarz matrices
from Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, *$a$-potent Schwarz matrices
and Bessel-like Jacobi polynomials* (`arXiv:2406.11032`):

1. **Schwarz matrices and scaled similarity variant**: `schwarzMatrix` (`J_n`) and
   `schwarzTildeMatrix` (`\tilde{J}_n`), built via `Matrix.tridiagonalMatrix` with definitional
   equations, `@[simp, grind =]` entry evaluations, leading-principal-submatrix stability,
   `Matrix.map` naturality, and trace evaluation.
2. **Three-term recurrence polynomials and characteristic polynomials**: `schwarzRecPoly` (`P_k`),
   its monicity, exact degree, `Polynomial.map` naturality, equivalence with
   `Polynomial.monicThreeTerm`, and identification with `(schwarzMatrix b k).charpoly` and its
   leading principal minors.
3. **Parity splitting and binomial expansion**: `schwarzQPart` (`Q(z)`), `schwarzqPart` (`q(z)`),
   the decomposition `charpoly = Q + q`, parity under `X ↦ -X`, extraction of `C 2 * q`, the
   odd-binomial sum expansion when `charpoly = (X - C a)^n`, and the first parameter `b 0 = -a * n`.
4. **Resolvent formula**: both the pointwise field identity
   `b 0 * ((z • 1 - J_n)⁻¹ 0 0) = q(z) / p(z)` and the rational-function identity in `RatFunc K`.

## Main declarations

* `schwarzMatrix`, `schwarzMatrix_def`, `schwarzMatrix_apply`, `submatrix_castLE_schwarzMatrix`,
  `map_schwarzMatrix`, `trace_schwarzMatrix`
* `schwarzTildeMatrix`, `schwarzTildeMatrix_def`, `schwarzTildeMatrix_apply`,
  `isTridiagonal_schwarzTildeMatrix`, `isUpperHessenberg_schwarzTildeMatrix`,
  `schwarzTildeMatrix_superdiag_eq`, `trace_schwarzTildeMatrix`
* `schwarzRecPoly`, `schwarzRecPoly_def`, `schwarzRecPoly_zero`, `schwarzRecPoly_one`,
  `schwarzRecPoly_add_two`, `monic_schwarzRecPoly`, `natDegree_schwarzRecPoly`,
  `map_schwarzRecPoly`, `schwarzRecPoly_eq_monicThreeTerm`
* `charpoly_schwarzMatrix_eq_schwarzRecPoly`, `charpoly_submatrix_castLE_schwarzMatrix`
* `schwarzQPart`, `schwarzqPart`, `charpoly_schwarzMatrix_eq_add`, `schwarzQPart_comp_neg_X`,
  `schwarzqPart_comp_neg_X`, `two_mul_schwarzqPart_eq`, `X_sub_C_pow_eq_sum`,
  `two_mul_schwarzqPart_eq_of_charpoly_eq_X_sub_C_pow`,
  `schwarzqPart_eq_neg_sum_of_charpoly_eq_X_sub_C_pow`, `b_zero_eq_neg_mul_natCast`
* `mul_inv_scalar_sub_schwarzMatrix_zero_zero`, `mul_inv_X_sub_schwarzMatrix_ratFunc_zero_zero`,
  `schwarzMatrix_fin_three_one_witness`, `schwarzTildeMatrix_fin_three_one_witness`

## Source correspondence

* Section 1:
  - `\eqref{main.matrix}` -> `schwarzMatrix`
  - `\eqref{main.poly}` -> `X_sub_C_pow_eq_sum`
  - `\eqref{three-term.rec.rel.general}` -> `schwarzRecPoly`,
    `charpoly_schwarzMatrix_eq_schwarzRecPoly`, `charpoly_submatrix_castLE_schwarzMatrix`
* Section 2:
  - `\eqref{rat.func.general}` -> `mul_inv_scalar_sub_schwarzMatrix_zero_zero`,
    `mul_inv_X_sub_schwarzMatrix_ratFunc_zero_zero`
  - `\eqref{even.odd.parts}` -> `schwarzQPart`, `schwarzqPart`, `charpoly_schwarzMatrix_eq_add`
  - `\eqref{poly.q}` -> `two_mul_schwarzqPart_eq`
  - `\eqref{second.poly}` -> `schwarzqPart_eq_neg_sum_of_charpoly_eq_X_sub_C_pow`
  - `\eqref{coeff.0}` -> `b_zero_eq_neg_mul_natCast`
  - `\tilde{J}_n` (Section 2 end) -> `schwarzTildeMatrix`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11032

open Matrix PaperLib.Polynomial Polynomial
open scoped Polynomial

/-! ### 1. Schwarz matrices and scaled variant -/

section SchwarzMatrix

variable {R : Type*}

/-- The `n × n` Schwarz matrix `J_n` with `(0, 0)`-entry `-b 0`, remaining diagonal entries `0`,
superdiagonal entries `1`, and subdiagonal entries `-b (j + 1)` at `(j + 1, j)`. -/
def schwarzMatrix [Zero R] [One R] [Neg R] (b : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  tridiagonalMatrix (fun j ↦ -b (j + 1)) (fun i ↦ if i = 0 then -b 0 else 0) (fun _ ↦ 1) n

/-- Definitional equation for `Matrix.schwarzMatrix`. -/
theorem schwarzMatrix_def [Zero R] [One R] [Neg R] (b : ℕ → R) (n : ℕ) :
    schwarzMatrix b n =
      tridiagonalMatrix (fun j ↦ -b (j + 1)) (fun i ↦ if i = 0 then -b 0 else 0) (fun _ ↦ 1) n :=
  rfl

/-- Entrywise evaluation of `Matrix.schwarzMatrix`. -/
@[simp, grind =]
theorem schwarzMatrix_apply [Zero R] [One R] [Neg R] (b : ℕ → R) {n : ℕ} (i j : Fin n) :
    schwarzMatrix b n i j =
      if (i : ℕ) = j then (if (i : ℕ) = 0 then -b 0 else 0)
      else if (i : ℕ) + 1 = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then -b (j + 1)
      else 0 := rfl

/-- Every `Matrix.schwarzMatrix` is tridiagonal. -/
@[simp]
theorem isTridiagonal_schwarzMatrix [Zero R] [One R] [Neg R] (b : ℕ → R) (n : ℕ) :
    (schwarzMatrix b n).IsTridiagonal :=
  isTridiagonal_tridiagonalMatrix _ _ _ n

/-- Every `Matrix.schwarzMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_schwarzMatrix [Zero R] [One R] [Neg R] (b : ℕ → R) (n : ℕ) :
    (schwarzMatrix b n).IsUpperHessenberg :=
  isUpperHessenberg_tridiagonalMatrix _ _ _ n

/-- Leading `k × k` principal submatrix stability for `Matrix.schwarzMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_schwarzMatrix [Zero R] [One R] [Neg R] (b : ℕ → R) {k n : ℕ}
    (h : k ≤ n) :
    (schwarzMatrix b n).submatrix (Fin.castLE h) (Fin.castLE h) = schwarzMatrix b k :=
  submatrix_castLE_tridiagonalMatrix _ _ _ h

/-- Ring-homomorphism naturality of `Matrix.schwarzMatrix` under `Matrix.map`. -/
@[simp, grind =]
theorem map_schwarzMatrix {S : Type*} [Ring R] [Ring S] (f : R →+* S) (b : ℕ → R) (n : ℕ) :
    (schwarzMatrix b n).map f = schwarzMatrix (fun i ↦ f (b i)) n := by
  rw [schwarzMatrix_def, map_tridiagonalMatrix, schwarzMatrix_def]
  congr 1
  · ext j; simp
  · ext i; split_ifs <;> simp
  · ext _; simp

/-- Trace of a nonempty `Matrix.schwarzMatrix`: for `1 ≤ n`, `trace (schwarzMatrix b n) = -b 0`. -/
@[simp]
theorem trace_schwarzMatrix [AddCommMonoid R] [One R] [Neg R] (b : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (schwarzMatrix b n).trace = -b 0 := by
  simp only [trace, diag_apply]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    simp [hi0]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) hmem

/-- Deleting row `0` and column `0` from `schwarzMatrix b (m + 1)` yields a Schwarz matrix of size
`m` with leading parameter `0` and shifted tail `b (i + 1)`. -/
@[simp]
theorem submatrix_succ_schwarzMatrix [AddGroup R] [One R] (b : ℕ → R) (m : ℕ) :
    (schwarzMatrix b (m + 1)).submatrix Fin.succ Fin.succ =
      schwarzMatrix (fun i ↦ if i = 0 then 0 else b (i + 1)) m := by
  ext i j
  simp only [submatrix_apply, schwarzMatrix_apply, Fin.val_succ, add_left_inj]
  rw [ite_eq_right (Nat.succ_ne_zero _)]
  by_cases hij : (i : ℕ) = j
  · rw [ite_eq_left hij, ite_eq_left hij]
    split_ifs <;> simp
  · rw [ite_eq_right hij, ite_eq_right hij]
    by_cases hij1 : (i : ℕ) + 1 = j
    · rw [ite_eq_left hij1, ite_eq_left hij1]
    · rw [ite_eq_right hij1, ite_eq_right hij1]
      by_cases hij2 : (i : ℕ) = (j : ℕ) + 1
      · rw [ite_eq_left hij2, ite_eq_left hij2, ite_eq_right (Nat.succ_ne_zero _)]
      · rw [ite_eq_right hij2, ite_eq_right hij2]

end SchwarzMatrix

section SchwarzTildeMatrix

variable {K : Type*} [Field K]

/-- The scaled `n × n` tridiagonal matrix `\tilde{J}_n` associated with `a : K`, having `(0, 0)`
entry `a * n`, remaining diagonal entries `0`, superdiagonal entries
`a * (n - 1 - i) / (2 * i + 1)`, and subdiagonal entries `-a * (n + 1 + j) / (2 * j + 3)`. -/
noncomputable def schwarzTildeMatrix (a : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  tridiagonalMatrix
    (fun j ↦ -a * ((n + 1 + j : ℕ) : K) / (2 * (j : K) + 3))
    (fun i ↦ if i = 0 then a * (n : K) else 0)
    (fun i ↦ a * ((n : K) - 1 - (i : K)) / (2 * (i : K) + 1))
    n

/-- Definitional equation for `Matrix.schwarzTildeMatrix`. -/
theorem schwarzTildeMatrix_def (a : K) (n : ℕ) :
    schwarzTildeMatrix a n =
      tridiagonalMatrix
        (fun j ↦ -a * ((n + 1 + j : ℕ) : K) / (2 * (j : K) + 3))
        (fun i ↦ if i = 0 then a * (n : K) else 0)
        (fun i ↦ a * ((n : K) - 1 - (i : K)) / (2 * (i : K) + 1))
        n := rfl

/-- Entrywise evaluation of `Matrix.schwarzTildeMatrix`. -/
@[simp, grind =]
theorem schwarzTildeMatrix_apply (a : K) {n : ℕ} (i j : Fin n) :
    schwarzTildeMatrix a n i j =
      if (i : ℕ) = j then (if (i : ℕ) = 0 then a * (n : K) else 0)
      else if (i : ℕ) + 1 = j then a * ((n : K) - 1 - (i : K)) / (2 * (i : K) + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then -a * ((n + 1 + j : ℕ) : K) / (2 * (j : K) + 3)
      else 0 := rfl

/-- Every `Matrix.schwarzTildeMatrix` is tridiagonal. -/
@[simp]
theorem isTridiagonal_schwarzTildeMatrix (a : K) (n : ℕ) :
    (schwarzTildeMatrix a n).IsTridiagonal :=
  isTridiagonal_tridiagonalMatrix _ _ _ n

/-- Every `Matrix.schwarzTildeMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_schwarzTildeMatrix (a : K) (n : ℕ) :
    (schwarzTildeMatrix a n).IsUpperHessenberg :=
  isUpperHessenberg_tridiagonalMatrix _ _ _ n

/-- Over an index with `(i : ℕ) + 1 < n`, the superdiagonal numerator `(n : K) - 1 - i` agrees
with the un-underflowed natural subtraction `((n - 1 - i : ℕ) : K)`. -/
theorem schwarzTildeMatrix_superdiag_eq (a : K) {n : ℕ} {i j : Fin n} (hij : (i : ℕ) + 1 = j) :
    schwarzTildeMatrix a n i j =
      a * ((n - 1 - (i : ℕ) : ℕ) : K) / (2 * (i : K) + 1) := by
  have hi_le : 1 + (i : ℕ) ≤ n := by omega
  have hne : (i : ℕ) ≠ j := by omega
  rw [schwarzTildeMatrix_apply, ite_eq_right hne, ite_eq_left hij]
  congr 2
  rw [Nat.sub_sub, Nat.cast_sub hi_le, Nat.cast_add, Nat.cast_one]
  ring

/-- Trace of a nonempty `Matrix.schwarzTildeMatrix`: for `1 ≤ n`,
`trace (schwarzTildeMatrix a n) = a * n`. -/
@[simp]
theorem trace_schwarzTildeMatrix (a : K) {n : ℕ} (hn : 1 ≤ n) :
    (schwarzTildeMatrix a n).trace = a * (n : K) := by
  simp only [trace, diag_apply]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    simp [hi0]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) hmem

end SchwarzTildeMatrix

/-! ### 2. Three-term recurrence polynomials -/

section RecPoly

variable {R : Type*}

/-- The three-term recurrence polynomial sequence `P_k(X)` attached to parameters `b : ℕ → R`:
`P_0 = 1`, `P_1 = X + C (b 0)`, and `P_{k + 2} = X * P_{k + 1} + C (b (k + 1)) * P_k`. -/
noncomputable def schwarzRecPoly [CommRing R] (b : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => X + C (b 0)
  | k + 2 => X * schwarzRecPoly b (k + 1) + C (b (k + 1)) * schwarzRecPoly b k

/-- Definitional equation for `schwarzRecPoly`. -/
theorem schwarzRecPoly_def [CommRing R] (b : ℕ → R) (k : ℕ) :
    schwarzRecPoly b k = match k with
      | 0 => 1
      | 1 => X + C (b 0)
      | m + 2 => X * schwarzRecPoly b (m + 1) + C (b (m + 1)) * schwarzRecPoly b m :=
  match k with | 0 => rfl | 1 => rfl | _ + 2 => rfl

/-- Value of `schwarzRecPoly` at `0`. -/
@[simp, grind =]
theorem schwarzRecPoly_zero [CommRing R] (b : ℕ → R) : schwarzRecPoly b 0 = 1 := rfl

/-- Value of `schwarzRecPoly` at `1`. -/
@[simp, grind =]
theorem schwarzRecPoly_one [CommRing R] (b : ℕ → R) : schwarzRecPoly b 1 = X + C (b 0) := rfl

/-- Three-term recurrence step for `schwarzRecPoly` at `k + 2`. -/
@[simp, grind =]
theorem schwarzRecPoly_add_two [CommRing R] (b : ℕ → R) (k : ℕ) :
    schwarzRecPoly b (k + 2) =
      X * schwarzRecPoly b (k + 1) + C (b (k + 1)) * schwarzRecPoly b k := rfl

/-- Identification of `schwarzRecPoly b k` with `Polynomial.monicThreeTerm`. -/
theorem schwarzRecPoly_eq_monicThreeTerm [CommRing R] (b : ℕ → R) (k : ℕ) :
    schwarzRecPoly b k =
      monicThreeTerm (fun i ↦ if i = 0 then -b 0 else 0) (fun j ↦ -b j) k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [schwarzRecPoly_zero, monicThreeTerm_zero]
  | one => rw [schwarzRecPoly_one, monicThreeTerm_one]; simp [sub_eq_add_neg]
  | more m ih0 ih1 =>
    rw [schwarzRecPoly_add_two, monicThreeTerm_add_two, ih0, ih1]
    simp [sub_eq_add_neg]

/-- Every polynomial `schwarzRecPoly b k` is monic. -/
theorem monic_schwarzRecPoly [CommRing R] (b : ℕ → R) (k : ℕ) : (schwarzRecPoly b k).Monic := by
  rw [schwarzRecPoly_eq_monicThreeTerm]
  exact monic_monicThreeTerm _ _ k

/-- Over a nontrivial commutative ring, `(schwarzRecPoly b k).natDegree = k`. -/
@[simp, grind =]
theorem natDegree_schwarzRecPoly [CommRing R] [Nontrivial R] (b : ℕ → R) (k : ℕ) :
    (schwarzRecPoly b k).natDegree = k := by
  rw [schwarzRecPoly_eq_monicThreeTerm]
  exact natDegree_monicThreeTerm _ _ k

/-- Ring-homomorphism naturality of `schwarzRecPoly` under `Polynomial.map`. -/
@[simp, grind =]
theorem map_schwarzRecPoly {S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b : ℕ → R)
    (k : ℕ) :
    (schwarzRecPoly b k).map f = schwarzRecPoly (fun i ↦ f (b i)) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 => simp [ih0, ih1]

private theorem schwarzRecPoly_comp_neg_X_of_zero [CommRing R] {b : ℕ → R} (hb0 : b 0 = 0)
    (k : ℕ) :
    (schwarzRecPoly b k).comp (-X) = C ((-1 : R) ^ k) * schwarzRecPoly b k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hb0]
  | more m ih0 ih1 =>
    rw [schwarzRecPoly_add_two]
    simp only [add_comp, mul_comp, X_comp, C_comp, ih1, ih0]
    have hpow : (-1 : R) ^ (m + 2) = (-1 : R) ^ m := by
      rw [pow_add, neg_one_sq, mul_one]
    rw [pow_succ (-1 : R) (m + 1), pow_succ (-1 : R) m]
    simp only [map_mul, map_neg, map_one, map_pow]
    ring

end RecPoly

/-! ### 3. Characteristic polynomial identity -/

section Charpoly

variable {R : Type*} [CommRing R]

private theorem charmatrix_schwarzMatrix (b : ℕ → R) (k : ℕ) :
    (schwarzMatrix b k).charmatrix =
      tridiagonalMatrix (fun j ↦ Polynomial.C (b (j + 1)))
        (fun i ↦ if i = 0 then Polynomial.X + Polynomial.C (b 0) else Polynomial.X)
        (fun _ ↦ (-1 : R[X])) k := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [charmatrix_apply_eq, schwarzMatrix_apply, tridiagonalMatrix_apply]
    simp only [↓reduceIte]
    split_ifs <;> simp [sub_eq_add_neg]
  · have hij' : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
    rw [charmatrix_apply_ne _ _ _ hij, schwarzMatrix_apply, tridiagonalMatrix_apply,
      ite_eq_right hij']
    split_ifs <;> simp

/-- **Characteristic polynomial of a Schwarz matrix.** For every `k : ℕ` and parameter sequence
`b : ℕ → R`, `(schwarzMatrix b k).charpoly = schwarzRecPoly b k`. -/
theorem charpoly_schwarzMatrix_eq_schwarzRecPoly (b : ℕ → R) (k : ℕ) :
    (schwarzMatrix b k).charpoly = schwarzRecPoly b k := by
  simp_rw [charpoly, charmatrix_schwarzMatrix]
  induction k using Nat.twoStepInduction with
  | zero => rw [det_tridiagonalMatrix_zero, schwarzRecPoly_zero]
  | one => rw [det_tridiagonalMatrix_one, schwarzRecPoly_one]; simp
  | more m ih0 ih1 =>
    rw [det_tridiagonalMatrix_add_two, ih1, ih0, schwarzRecPoly_add_two]
    simp [sub_eq_add_neg]

/-- **Leading principal minor characteristic polynomials.** For any `k ≤ n`, the characteristic
polynomial of the leading `k × k` principal submatrix of `schwarzMatrix b n` equals
`schwarzRecPoly b k`. -/
theorem charpoly_submatrix_castLE_schwarzMatrix (b : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    ((schwarzMatrix b n).submatrix (Fin.castLE h) (Fin.castLE h)).charpoly =
      schwarzRecPoly b k := by
  rw [submatrix_castLE_schwarzMatrix, charpoly_schwarzMatrix_eq_schwarzRecPoly]

end Charpoly

/-! ### 4. Parity splitting and binomial expansion -/

section Parity

variable {R : Type*} [CommRing R]

/-- The `Q(z)` parity component of `(schwarzMatrix b n).charpoly`, obtained by setting `b 0`
to `0` in `schwarzMatrix`. -/
noncomputable def schwarzQPart (b : ℕ → R) (n : ℕ) : R[X] :=
  (schwarzMatrix (fun i ↦ if i = 0 then 0 else b i) n).charpoly

/-- Definitional equation for `schwarzQPart`. -/
theorem schwarzQPart_def (b : ℕ → R) (n : ℕ) :
    schwarzQPart b n =
      (schwarzMatrix (fun i ↦ if i = 0 then 0 else b i) n).charpoly := rfl

/-- Characterization of `schwarzQPart` via `schwarzRecPoly`. -/
theorem schwarzQPart_eq_schwarzRecPoly (b : ℕ → R) (n : ℕ) :
    schwarzQPart b n = schwarzRecPoly (fun i ↦ if i = 0 then 0 else b i) n := by
  rw [schwarzQPart_def, charpoly_schwarzMatrix_eq_schwarzRecPoly]

/-- The `q(z)` parity component of `(schwarzMatrix b n).charpoly`: `0` at `n = 0`, and
`C (b 0)` times the characteristic polynomial of the `(0, 0)`-deleted principal submatrix of
`schwarzMatrix b (m + 1)` at `n = m + 1`. -/
noncomputable def schwarzqPart (b : ℕ → R) : ℕ → R[X]
  | 0 => 0
  | m + 1 => C (b 0) * ((schwarzMatrix b (m + 1)).submatrix Fin.succ Fin.succ).charpoly

/-- Definitional equation for `schwarzqPart`. -/
theorem schwarzqPart_def (b : ℕ → R) (n : ℕ) :
    schwarzqPart b n = match n with
      | 0 => 0
      | m + 1 =>
          C (b 0) * ((schwarzMatrix b (m + 1)).submatrix Fin.succ Fin.succ).charpoly :=
  match n with | 0 => rfl | _ + 1 => rfl

@[simp, grind =]
theorem schwarzqPart_zero (b : ℕ → R) : schwarzqPart b 0 = 0 := rfl

@[simp, grind =]
theorem schwarzqPart_succ (b : ℕ → R) (m : ℕ) :
    schwarzqPart b (m + 1) =
      C (b 0) * ((schwarzMatrix b (m + 1)).submatrix Fin.succ Fin.succ).charpoly := rfl

/-- Characterization of `schwarzqPart` at `m + 1` via `schwarzRecPoly`. -/
theorem schwarzqPart_succ_eq_schwarzRecPoly (b : ℕ → R) (m : ℕ) :
    schwarzqPart b (m + 1) =
      C (b 0) * schwarzRecPoly (fun i ↦ if i = 0 then 0 else b (i + 1)) m := by
  rw [schwarzqPart_succ, submatrix_succ_schwarzMatrix,
    charpoly_schwarzMatrix_eq_schwarzRecPoly]

/-- Parity of `schwarzQPart`: `(schwarzQPart b n).comp (-X) = (-1)^n * schwarzQPart b n`.
-/
theorem schwarzQPart_comp_neg_X (b : ℕ → R) (n : ℕ) :
    (schwarzQPart b n).comp (-X) = C ((-1 : R) ^ n) * schwarzQPart b n := by
  rw [schwarzQPart_eq_schwarzRecPoly]
  exact schwarzRecPoly_comp_neg_X_of_zero (by simp) n

/-- Parity of `schwarzqPart`: for `1 ≤ n`,
`(schwarzqPart b n).comp (-X) = (-1)^(n - 1) * schwarzqPart b n`. -/
theorem schwarzqPart_comp_neg_X (b : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (schwarzqPart b n).comp (-X) = C ((-1 : R) ^ (n - 1)) * schwarzqPart b n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [schwarzqPart_succ_eq_schwarzRecPoly, mul_comp, C_comp,
    schwarzRecPoly_comp_neg_X_of_zero (by simp), Nat.add_sub_cancel]
  ring

end Parity

section EvenOddSplit

variable {R : Type*} [CommRing R]

private theorem schwarzRecPoly_eq_add_succ (b : ℕ → R) (m : ℕ) :
    schwarzRecPoly b (m + 1) =
      schwarzRecPoly (fun i ↦ if i = 0 then 0 else b i) (m + 1) +
        Polynomial.C (b 0) *
          schwarzRecPoly (fun i ↦ if i = 0 then 0 else b (i + 1)) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more k ih0 ih1 =>
    rw [schwarzRecPoly_add_two b (k + 1),
      schwarzRecPoly_add_two (fun i ↦ if i = 0 then 0 else b i) (k + 1),
      schwarzRecPoly_add_two (fun i ↦ if i = 0 then 0 else b (i + 1)) k]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [ih1, ih0]
    ring

/-- **Even-odd parity splitting of Schwarz characteristic polynomials.** For `1 ≤ n`,
`(schwarzMatrix b n).charpoly = schwarzQPart b n + schwarzqPart b n`. -/
theorem charpoly_schwarzMatrix_eq_add (b : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (schwarzMatrix b n).charpoly = schwarzQPart b n + schwarzqPart b n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [charpoly_schwarzMatrix_eq_schwarzRecPoly, schwarzQPart_eq_schwarzRecPoly,
    schwarzqPart_succ_eq_schwarzRecPoly]
  exact schwarzRecPoly_eq_add_succ b m

end EvenOddSplit

section BinomialExpansion

variable {R : Type*} [CommRing R]

/-- **Cleared parity extraction for `q(z)`.** For `1 ≤ n`,
`C 2 * schwarzqPart b n = charpoly - (-1)^n * charpoly.comp (-X)`. -/
theorem two_mul_schwarzqPart_eq (b : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    C 2 * schwarzqPart b n =
      (schwarzMatrix b n).charpoly -
        C ((-1 : R) ^ n) * ((schwarzMatrix b n).charpoly).comp (-X) := by
  rw [charpoly_schwarzMatrix_eq_add b hn, add_comp, schwarzQPart_comp_neg_X,
    schwarzqPart_comp_neg_X b hn]
  have h1 : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h2 : (-1 : R) ^ n * (-1 : R) ^ (n - 1) = -1 := by
    rw [← pow_add, show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul, pow_one]
  calc
    C 2 * schwarzqPart b n =
        (schwarzQPart b n + schwarzqPart b n) -
          (C ((-1 : R) ^ n * (-1 : R) ^ n) * schwarzQPart b n +
            C ((-1 : R) ^ n * (-1 : R) ^ (n - 1)) * schwarzqPart b n) := by
      rw [h1, h2]; simp only [map_one, one_mul, map_neg, map_ofNat]; ring
    _ = schwarzQPart b n + schwarzqPart b n -
          C ((-1 : R) ^ n) *
            (C ((-1 : R) ^ n) * schwarzQPart b n + C ((-1 : R) ^ (n - 1)) * schwarzqPart b n) := by
      simp only [map_mul]; ring

/-- Binomial expansion of `(X - C a) ^ n` over any commutative ring `R`. -/
theorem X_sub_C_pow_eq_sum (a : R) (n : ℕ) :
    (X - C a) ^ n =
      ∑ i ∈ Finset.range (n + 1),
        C ((-1 : R) ^ (n - i) * (n.choose i : R) * a ^ (n - i)) * X ^ i := by
  rw [sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← C_neg, ← map_pow, ← C_eq_natCast, neg_eq_neg_one_mul, mul_pow]
  simp only [map_mul, map_pow]
  ring

private theorem X_sub_C_pow_sub_X_add_C_pow (a : R) {n : ℕ} (hn : 1 ≤ n) :
    (X - C a) ^ n - (X + C a) ^ n =
      -(C 2 * ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        C ((n.choose (2 * j + 1) : R) * a ^ (2 * j + 1)) * X ^ (n - 2 * j - 1)) := by
  have hsub : (X - C a) ^ n =
      ∑ m ∈ Finset.range (n + 1),
        C ((-1 : R) ^ m * (n.choose m : R) * a ^ m) * X ^ (n - m) := by
    rw [X_sub_C_pow_eq_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hidx : n + 1 - 1 - m = n - m := by omega
    rw [hidx, Nat.sub_sub_self hm_le, Nat.choose_symm hm_le]
  have hadd : (X + C a) ^ n =
      ∑ m ∈ Finset.range (n + 1),
        C ((n.choose m : R) * a ^ m) * X ^ (n - m) := by
    rw [add_pow, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hidx : n + 1 - 1 - m = n - m := by omega
    rw [hidx, Nat.sub_sub_self hm_le, Nat.choose_symm hm_le, ← C_eq_natCast, ← map_pow]
    simp only [map_mul]
    ring
  rw [hsub, hadd, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ m ∈ Finset.range (n + 1),
        (C ((-1 : R) ^ m * (n.choose m : R) * a ^ m) * X ^ (n - m) -
          C ((n.choose m : R) * a ^ m) * X ^ (n - m))) =
        ∑ m ∈ (Finset.range (n + 1)).filter Odd,
          -(C 2 * (C ((n.choose m : R) * a ^ m) * X ^ (n - m))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Odd]
    have heven :
        (∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ ¬Odd m),
          (C ((-1 : R) ^ m * (n.choose m : R) * a ^ m) * X ^ (n - m) -
            C ((n.choose m : R) * a ^ m) * X ^ (n - m))) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmev : Even m := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hm).2
      rw [hmev.neg_one_pow, one_mul, sub_self]
    rw [heven, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmodd : Odd m := (Finset.mem_filter.mp hm).2
    rw [hmodd.neg_one_pow]
    simp only [neg_mul, one_mul, map_neg, map_mul, map_ofNat]
    ring
  rw [hdiff, Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 2
  refine (Finset.sum_bij (fun j _ ↦ 2 * j + 1) ?_ ?_ ?_ ?_).symm
  · intro j hj
    have hj' : j < (n - 1) / 2 + 1 := Finset.mem_range.mp hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨j, rfl⟩⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmr, ⟨j, rfl⟩⟩
    have hm_le : 2 * j + 1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmr)
    exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  · intro j _
    rw [Nat.sub_add_eq]

/-- Cleared binomial formula for `schwarzqPart` when `(schwarzMatrix b n).charpoly =
(X - C a) ^ n` (`1 ≤ n`). -/
theorem two_mul_schwarzqPart_eq_of_charpoly_eq_X_sub_C_pow {b : ℕ → R} {n : ℕ} {a : R}
    (hn : 1 ≤ n) (hp : (schwarzMatrix b n).charpoly = (X - C a) ^ n) :
    C 2 * schwarzqPart b n = (X - C a) ^ n - C ((-1 : R) ^ n) * (-X - C a) ^ n := by
  rw [two_mul_schwarzqPart_eq b hn, hp]
  simp only [pow_comp, sub_comp, X_comp, C_comp]

/-- Explicit odd-degree polynomial formula for `schwarzqPart` when
`(schwarzMatrix b n).charpoly = (X - C a) ^ n` (`1 ≤ n`, `(2 : K) ≠ 0`). -/
theorem schwarzqPart_eq_neg_sum_of_charpoly_eq_X_sub_C_pow {K : Type*} [Field K] {b : ℕ → K}
    {n : ℕ} {a : K} (hn : 1 ≤ n) (h2 : (2 : K) ≠ 0)
    (hp : (schwarzMatrix b n).charpoly = (X - C a) ^ n) :
    schwarzqPart b n =
      -∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        C ((n.choose (2 * j + 1) : K) * a ^ (2 * j + 1)) * X ^ (n - 2 * j - 1) := by
  have hcl := two_mul_schwarzqPart_eq_of_charpoly_eq_X_sub_C_pow hn hp
  have hneg : C ((-1 : K) ^ n) * (-X - C a) ^ n = (X + C a) ^ n := by
    rw [show -X - C a = (-1 : K[X]) * (X + C a) by ring, mul_pow, ← mul_assoc,
      show C ((-1 : K) ^ n) * (-1 : K[X]) ^ n = C ((-1 : K) ^ n * (-1 : K) ^ n) by simp,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, C_1, one_mul]
  rw [hneg, X_sub_C_pow_sub_X_add_C_pow a hn] at hcl
  have hC2 : (C (2 : K)) ≠ 0 := C_ne_zero.mpr h2
  exact mul_left_cancel₀ hC2 (by linear_combination hcl)

end BinomialExpansion

/-! ### 5. Initial entry `b 0 = -a * n` and resolvent formula -/

section CoeffZero

variable {R : Type*} [CommRing R]

/-- **First recurrence parameter for an `a`-potent Schwarz matrix.** If `1 ≤ n` and
`(schwarzMatrix b n).charpoly = (X - C a) ^ n`, then `b 0 = -a * n`. -/
theorem b_zero_eq_neg_mul_natCast {b : ℕ → R} {n : ℕ} {a : R} (hn : 1 ≤ n)
    (hp : (schwarzMatrix b n).charpoly = (Polynomial.X - Polynomial.C a) ^ n) :
    b 0 = -a * (n : R) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htr : (schwarzMatrix b n).trace = -b 0 := trace_schwarzMatrix b hn
  have hdiag : (diagonal (fun _ : Fin n ↦ a)).charpoly = (Polynomial.X - Polynomial.C a) ^ n := by
    rw [charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htr_diag : (diagonal (fun _ : Fin n ↦ a)).trace = (n : R) * a := by
    simp [trace, Finset.sum_const, nsmul_eq_mul]
  rw [trace_eq_neg_charpoly_coeff, hp, ← hdiag, ← trace_eq_neg_charpoly_coeff, htr_diag] at htr
  linear_combination htr

end CoeffZero

section Resolvent

variable {K : Type*} [Field K]

/-- Equivalence between invertibility of `z • 1 - schwarzMatrix b n` and nonvanishing of the
characteristic polynomial at `z`. -/
theorem det_scalar_sub_schwarzMatrix_ne_zero_iff (b : ℕ → K) (n : ℕ) (z : K) :
    (z • (1 : Matrix (Fin n) (Fin n) K) - schwarzMatrix b n).det ≠ 0 ↔
      (schwarzMatrix b n).charpoly.eval z ≠ 0 := by
  have hsc : z • (1 : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) z := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsc, ← eval_charpoly]

/-- **Resolvent `(0, 0)`-entry identity (pointwise over a field `K`).** For `n = m + 1` and any
`z : K` with `(z • 1 - schwarzMatrix b (m + 1)).det ≠ 0`,
`b 0 * ((z • 1 - schwarzMatrix b (m + 1))⁻¹ 0 0) = q(z) / p(z)`. -/
theorem mul_inv_scalar_sub_schwarzMatrix_zero_zero (b : ℕ → K) (m : ℕ) (z : K)
    (hdet : (z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - schwarzMatrix b (m + 1)).det ≠ 0) :
    b 0 * ((z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - schwarzMatrix b (m + 1))⁻¹ 0 0) =
      (schwarzqPart b (m + 1)).eval z /
        (schwarzMatrix b (m + 1)).charpoly.eval z := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - schwarzMatrix b (m + 1)
  have hMdet : M.det = (schwarzMatrix b (m + 1)).charpoly.eval z := by
    have hsc : z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) = Matrix.scalar (Fin (m + 1)) z := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    dsimp [M]
    rw [hsc, eval_charpoly]
  have hinv : M⁻¹ = M.det⁻¹ • M.adjugate := by
    rw [nonsing_inv_apply M (IsUnit.mk0 M.det hdet)]
    simp
  have hadj : M.adjugate 0 0 =
      ((schwarzMatrix b (m + 1)).submatrix Fin.succ Fin.succ).charpoly.eval z := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [M, hij, Fin.succ_inj]
  rw [hinv, Matrix.smul_apply, smul_eq_mul, hadj, hMdet, schwarzqPart_succ,
    Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- **Resolvent `(0, 0)`-entry identity for general `[NeZero n]`.** -/
theorem mul_inv_scalar_sub_schwarzMatrix_zero_zero' (b : ℕ → K) (n : ℕ) [NeZero n] (z : K)
    (hdet : (z • (1 : Matrix (Fin n) (Fin n) K) - schwarzMatrix b n).det ≠ 0) :
    b 0 * ((z • (1 : Matrix (Fin n) (Fin n) K) - schwarzMatrix b n)⁻¹ 0 0) =
      (schwarzqPart b n).eval z / (schwarzMatrix b n).charpoly.eval z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact mul_inv_scalar_sub_schwarzMatrix_zero_zero b m z hdet

/-- **Resolvent `(0, 0)`-entry identity in `RatFunc K`.** Over any field `K` and for `n = m + 1`,
`b 0 * ((X • 1 - J_n)⁻¹ 0 0) = q(X) / p(X)` inside `RatFunc K`. -/
theorem mul_inv_X_sub_schwarzMatrix_ratFunc_zero_zero (b : ℕ → K) (m : ℕ) :
    algebraMap K (RatFunc K) (b 0) *
        ((algebraMap K[X] (RatFunc K) Polynomial.X •
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc K)) -
          (schwarzMatrix b (m + 1)).map (algebraMap K (RatFunc K)))⁻¹ 0 0) =
      algebraMap K[X] (RatFunc K) (schwarzqPart b (m + 1)) /
        algebraMap K[X] (RatFunc K) (schwarzMatrix b (m + 1)).charpoly := by
  let φ : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  let ψ : K →+* RatFunc K := algebraMap K (RatFunc K)
  have hcomp : ψ = φ.comp Polynomial.C := by
    ext x
    change algebraMap K (RatFunc K) x = algebraMap K[X] (RatFunc K) (Polynomial.C x)
    rw [← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc K) :=
    φ Polynomial.X • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc K)) -
      (schwarzMatrix b (m + 1)).map ψ
  have hM : M = ((schwarzMatrix b (m + 1)).charmatrix).map φ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [M, charmatrix_apply_eq, hcomp]
    · simp [M, hcomp, hij]
  have hMdet : M.det = φ (schwarzMatrix b (m + 1)).charpoly := by
    rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, charpoly]
  have hdet_ne : M.det ≠ 0 := by
    rw [hMdet]
    have hmonic := (schwarzMatrix b (m + 1)).charpoly_monic
    exact (map_ne_zero_iff φ (IsFractionRing.injective K[X] (RatFunc K))).mpr hmonic.ne_zero
  have hinv : M⁻¹ = M.det⁻¹ • M.adjugate := by
    rw [nonsing_inv_apply M (IsUnit.mk0 M.det hdet_ne)]
    simp
  have hadj :
      M.adjugate 0 0 =
        φ ((schwarzMatrix b (m + 1)).submatrix Fin.succ Fin.succ).charpoly := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have hsub :
        M.submatrix Fin.succ Fin.succ =
          (((schwarzMatrix b (m + 1)).submatrix Fin.succ Fin.succ).charmatrix).map φ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [M, charmatrix_apply_eq, hcomp]
      · simp [M, hcomp, Fin.succ_inj, hij]
    rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det, charpoly]
  change ψ (b 0) * (M⁻¹ 0 0) = _
  rw [hinv, Matrix.smul_apply, smul_eq_mul, hadj, hMdet, hcomp, RingHom.comp_apply,
    schwarzqPart_succ, map_mul]
  ring

/-- **Resolvent `(0, 0)`-entry identity in `RatFunc K` for general `[NeZero n]`.** -/
theorem mul_inv_X_sub_schwarzMatrix_ratFunc_zero_zero' (b : ℕ → K) (n : ℕ) [NeZero n] :
    algebraMap K (RatFunc K) (b 0) *
        ((algebraMap K[X] (RatFunc K) Polynomial.X •
            (1 : Matrix (Fin n) (Fin n) (RatFunc K)) -
          (schwarzMatrix b n).map (algebraMap K (RatFunc K)))⁻¹ 0 0) =
      algebraMap K[X] (RatFunc K) (schwarzqPart b n) /
        algebraMap K[X] (RatFunc K) (schwarzMatrix b n).charpoly := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact mul_inv_X_sub_schwarzMatrix_ratFunc_zero_zero b m

end Resolvent

/-! ### 6. Non-vacuity witness over `ℚ` -/

section Witness

/-- Non-vacuity witness over `ℚ`: for `n = 3` and `a = 1`, the parameter sequence
`b = ![-3, 8/3, 1/3]` gives `(schwarzMatrix b 3).charpoly = (X - 1)^3`, `b 0 = -1 * 3`, and
`schwarzqPart b 3 = -(3 * X^2 + 1)`. -/
theorem schwarzMatrix_fin_three_one_witness :
    let b : ℕ → ℚ := fun | 0 => -3 | 1 => 8 / 3 | 2 => 1 / 3 | _ => 0
    (schwarzMatrix b 3).charpoly = (Polynomial.X - Polynomial.C (1 : ℚ)) ^ 3 ∧
      b 0 = -(1 : ℚ) * (3 : ℕ) ∧
      schwarzqPart b 3 = -(3 * Polynomial.X ^ 2 + 1) := by
  intro b
  have hchar : (schwarzMatrix b 3).charpoly = (Polynomial.X - Polynomial.C (1 : ℚ)) ^ 3 := by
    rw [charpoly_schwarzMatrix_eq_schwarzRecPoly, schwarzRecPoly_add_two,
      schwarzRecPoly_add_two, schwarzRecPoly_one,
      schwarzRecPoly_zero]
    simp only [b, Polynomial.C_1, mul_one, mul_add, ← mul_assoc]
    have h83 : Polynomial.C (8 / 3 : ℚ) + Polynomial.C (1 / 3 : ℚ) = 3 := by
      rw [← Polynomial.C_add]
      norm_num
      exact Polynomial.C_ofNat 3
    have hm3 : Polynomial.C (-3 : ℚ) = -3 := by
      rw [Polynomial.C_neg]
      exact congrArg Neg.neg (Polynomial.C_ofNat 3)
    have hmul : Polynomial.C (1 / 3 : ℚ) * Polynomial.C (-3 : ℚ) = -1 := by
      rw [← Polynomial.C_mul]
      norm_num
    rw [hmul, hm3]
    linear_combination Polynomial.X * h83
  refine ⟨hchar, b_zero_eq_neg_mul_natCast (by decide) hchar, ?_⟩
  rw [schwarzqPart_eq_neg_sum_of_charpoly_eq_X_sub_C_pow (by decide) (by norm_num) hchar]
  simp [Finset.sum_range_succ]

/-- Non-vacuity witness for `schwarzTildeMatrix` over `ℚ`: for `n = 3` and `a = 1`,
`(schwarzTildeMatrix 1 3).charpoly = (X - 1)^3` and `(schwarzTildeMatrix 1 3).trace = 3`. -/
theorem schwarzTildeMatrix_fin_three_one_witness :
    (schwarzTildeMatrix (1 : ℚ) 3).charpoly = (Polynomial.X - Polynomial.C (1 : ℚ)) ^ 3 ∧
      (schwarzTildeMatrix (1 : ℚ) 3).trace = 3 := by
  refine ⟨?_, by simp⟩
  have hcm : (schwarzTildeMatrix (1 : ℚ) 3).charmatrix =
      tridiagonalMatrix
        (fun j ↦ Polynomial.C (((3 + 1 + j : ℕ) : ℚ) / (2 * (j : ℚ) + 3)))
        (fun i ↦ if i = 0 then Polynomial.X - Polynomial.C (3 : ℚ) else Polynomial.X)
        (fun i ↦ -Polynomial.C (((3 : ℚ) - 1 - (i : ℚ)) / (2 * (i : ℚ) + 1))) 3 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [charmatrix_apply_eq, schwarzTildeMatrix_apply, tridiagonalMatrix_apply]
      simp only [↓reduceIte]
      split_ifs <;> simp
    · have hij' : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
      rw [charmatrix_apply_ne _ _ _ hij, schwarzTildeMatrix_apply, tridiagonalMatrix_apply,
        ite_eq_right hij']
      split_ifs
      · simp
      · rw [← Polynomial.C_neg]
        refine congrArg (Polynomial.C (R := ℚ)) ?_
        ring
      · simp
  rw [charpoly, hcm, det_tridiagonalMatrix_add_two, det_tridiagonalMatrix_add_two,
    det_tridiagonalMatrix_one, det_tridiagonalMatrix_zero]
  simp only [mul_one, mul_neg, sub_neg_eq_add, ↓reduceIte,
    show (1 : ℕ) + 1 ≠ 0 by decide, show (0 : ℕ) + 1 ≠ 0 by decide]
  have hc43 : Polynomial.C (((3 + 1 + 0 : ℕ) : ℚ) / (2 * ((0 : ℕ) : ℚ) + 3)) =
      Polynomial.C (4 / 3) := by norm_num
  have hc21 : Polynomial.C (((3 : ℚ) - 1 - ((0 : ℕ) : ℚ)) / (2 * ((0 : ℕ) : ℚ) + 1)) =
      Polynomial.C 2 := by norm_num
  have hc53 : Polynomial.C (((3 + 1 + 1 : ℕ) : ℚ) / (2 * ((1 : ℕ) : ℚ) + 3)) =
      Polynomial.C 1 := by norm_num
  have hc13 : Polynomial.C (((3 : ℚ) - 1 - ((1 : ℕ) : ℚ)) / (2 * ((1 : ℕ) : ℚ) + 1)) =
      Polynomial.C (1 / 3) := by norm_num
  rw [hc43, hc21, hc53, hc13]
  have h1 : Polynomial.C ((4 : ℚ) / 3) * Polynomial.C (2 : ℚ) = Polynomial.C (8 / 3 : ℚ) := by
    rw [← Polynomial.C_mul]; norm_num
  have h2 : Polynomial.C (1 : ℚ) * Polynomial.C ((1 : ℚ) / 3) = Polynomial.C (1 / 3 : ℚ) := by
    rw [← Polynomial.C_mul]; norm_num
  have h83 : Polynomial.C (8 / 3 : ℚ) + Polynomial.C (1 / 3 : ℚ) = 3 := by
    rw [← Polynomial.C_add]; norm_num; exact Polynomial.C_ofNat 3
  have hc3 : Polynomial.C (3 : ℚ) = 3 := Polynomial.C_ofNat 3
  have hm3 : Polynomial.C (1 / 3 : ℚ) * (3 : ℚ[X]) = 1 := by
    rw [← hc3, ← Polynomial.C_mul]; norm_num
  rw [h1, h2, Polynomial.C_1, hc3]
  linear_combination Polynomial.X * h83 - hm3

end Witness

end Papers.arxiv_2406_11032
