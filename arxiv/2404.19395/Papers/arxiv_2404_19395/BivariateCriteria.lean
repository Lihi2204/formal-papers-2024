module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Polynomial Divided Difference
   Operators Satisfying the Braid Relations", arXiv:2404.19395,
   https://arxiv.org/abs/2404.19395, DOI: https://doi.org/10.1007/s10801-026-01552-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19395.CanonicalForms
public import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Defs
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Bivariate Polynomial Criteria for Braid Divided Difference Operators (`BivariateCriteria`)

This module establishes the bivariate and trivariate polynomial criteria used in Sections
`\ref{NonDeg}` and `\ref{WithVanQ0}` of *Polynomial Divided Difference Operators Satisfying the
Braid Relations* (`arXiv:2404.19395`):
1. `vanprod` (`\ref{vanprod}`): characterization of when `A * (A + B)` has variable degree
   strictly below `varDeg B + (m + 1) / 2` and non-existence of solutions to
   `A * (A + B) + C = 0`.
2. `coeffT` (`\ref{coeffT}`): trivariate algebraic factorization for `\eqref{relswithT}` and
   exact equivalence with `a * d = b * c`.
3. `RandDEq`, `restonQR` (`\ref{restonQR}`), `valofnu` (`\ref{valofnu}`), and Case (1) purity
   and irreducibility of $Q_0$ across all characteristics.
4. `fromsym` (`\ref{fromsym}`), its `swap2` dual `fromsym_right` (`\ref{Qdegen}`), `eqsymprod`
   (`\ref{eqsymprod}`), and quadratic factorization/factor classification for $Q_0 \cdot s Q_0$
   including existence/non-existence of $\zeta^2 - \zeta + 1 = 0$ and characteristic 3 reduction.

## Source correspondence

* `main.tex`:
  - Section `\ref{NonDeg}`: Lemma `\ref{vanprod}`, Lemma `\ref{coeffT}`, Lemma `\ref{restonQR}`,
    Remark `\ref{valofnu}`, and Theorem `\ref{main}` (Case (1) purity and irreducibility of
    $Q_0$).
  - Section `\ref{WithVanQ0}`: Lemma `\ref{fromsym}`, Lemma `\ref{eqsymprod}`, Proposition
    `\ref{degenQ}`, and Remark `\ref{Qdegen}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial

/-! ### 1. Vanishing Product Variable-Degree Criterion (`\ref{vanprod}`) -/

section VanProd

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Lemma (`\ref{vanprod}`, general characterization)**: For symmetric homogeneous polynomials
`A` and `B` of degree `m` in two variables over a domain, `A * (A + B) = 0` or
`varDeg (A * (A + B)) < varDeg B + (m + 1) / 2` holds if and only if `A = 0` or `A = -B`. -/
theorem vanprod {m : ℕ} {A B : MvPolynomial (Fin 2) R}
    (hBsym : B.IsSymmetric) (hBhom : B.IsHomogeneous m)
    (hAsym : A.IsSymmetric) (hAhom : A.IsHomogeneous m) :
    (A * (A + B) = 0 ∨ varDeg (A * (A + B)) < varDeg B + (m + 1) / 2) ↔
      A = 0 ∨ A = -B := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨hA0, hAnB⟩ := hnot
    have hAB0 : A + B ≠ 0 := fun h0 ↦ hAnB (eq_neg_of_add_eq_zero_left h0)
    have hprod0 : A * (A + B) ≠ 0 := mul_ne_zero hA0 hAB0
    have hlt : varDeg (A * (A + B)) < varDeg B + (m + 1) / 2 := h.resolve_left hprod0
    have hmul : varDeg (A * (A + B)) = varDeg A + varDeg (A + B) := by
      simp only [varDeg_def]
      exact MvPolynomial.degreeOf_mul_eq hA0 hAB0
    have hmA : m ≤ 2 * varDeg A := homog_le_two_mul_varDeg hAsym hAhom hA0
    have hmAB : m ≤ 2 * varDeg (A + B) :=
      homog_le_two_mul_varDeg (hAsym.add hBsym) (hAhom.add hBhom) hAB0
    rw [hmul] at hlt
    by_cases hBA : varDeg B ≤ varDeg A
    · omega
    · have hltdeg : A.degreeOf 0 < B.degreeOf 0 := by
        simpa only [varDeg_def, not_le] using hBA
      have heqB : varDeg (A + B) = varDeg B := by
        simp only [varDeg_def, add_comm A B]
        exact MvPolynomial.degreeOf_add_eq_of_degreeOf_lt hltdeg
      omega
  · rintro (rfl | rfl)
    · left; simp
    · left; simp

/-- **Lemma (`\ref{vanprod}`, strict `<` form for `0 < m`)**: When `0 < m`, the condition
`varDeg (A * (A + B)) < varDeg B + (m + 1) / 2` is equivalent to `A = 0 ∨ A = -B`. -/
theorem vanprod_lt_iff {m : ℕ} (hm : 0 < m) {A B : MvPolynomial (Fin 2) R}
    (hBsym : B.IsSymmetric) (hBhom : B.IsHomogeneous m)
    (hAsym : A.IsSymmetric) (hAhom : A.IsHomogeneous m) :
    varDeg (A * (A + B)) < varDeg B + (m + 1) / 2 ↔ A = 0 ∨ A = -B := by
  rw [← vanprod hBsym hBhom hAsym hAhom]
  refine ⟨fun h ↦ Or.inr h, fun h ↦ ?_⟩
  rcases h with h0 | hlt
  · rw [h0, varDeg_def, degreeOf_zero]; omega
  · exact hlt

/-- **Lemma (`\ref{vanprod}`, non-existence part)**: If `C ≠ 0` has
`varDeg C < varDeg B + (m + 1) / 2`, then `A * (A + B) + C ≠ 0` for every symmetric
homogeneous `A` of degree `m`. -/
theorem vanprod_add_ne_zero {m : ℕ} {A B C : MvPolynomial (Fin 2) R}
    (hBsym : B.IsSymmetric) (hBhom : B.IsHomogeneous m)
    (hAsym : A.IsSymmetric) (hAhom : A.IsHomogeneous m)
    (hCne : C ≠ 0) (hCdeg : varDeg C < varDeg B + (m + 1) / 2) :
    A * (A + B) + C ≠ 0 := by
  intro heq
  have hprod : A * (A + B) = -C := eq_neg_of_add_eq_zero_left heq
  have hne : A * (A + B) ≠ 0 := by rw [hprod]; exact neg_ne_zero.mpr hCne
  have hvar : varDeg (A * (A + B)) = varDeg C := by
    have hneg : -C = MvPolynomial.C (-1 : R) * C := by simp
    rw [hprod, hneg, varDeg_def, varDeg_def]
    exact MvPolynomial.degreeOf_C_mul 0 (-1 : R)
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))
  have hdisj : A * (A + B) = 0 ∨ varDeg (A * (A + B)) < varDeg B + (m + 1) / 2 :=
    Or.inr (hvar ▸ hCdeg)
  rcases (vanprod hBsym hBhom hAsym hAhom).mp hdisj with rfl | rfl
  · exact hne (zero_mul _)
  · exact hne (by simp)

/-- **Lemma (`\ref{vanprod}`, homogeneous degree `2 * r` form)**: Non-existence of solutions to
`A * (A + B) + C = 0` for nonzero symmetric `C` homogeneous of degree `2 * varDeg B`. -/
theorem vanprod_add_ne_zero_of_isHomogeneous_two_mul_varDeg {m : ℕ}
    {A B C : MvPolynomial (Fin 2) R}
    (hBsym : B.IsSymmetric) (hBhom : B.IsHomogeneous m)
    (hAsym : A.IsSymmetric) (hAhom : A.IsHomogeneous m)
    (_hCsym : C.IsSymmetric) (_hChom : C.IsHomogeneous (2 * varDeg B))
    (hCne : C ≠ 0) (hCdeg : varDeg C < varDeg B + (m + 1) / 2) :
    A * (A + B) + C ≠ 0 :=
  vanprod_add_ne_zero hBsym hBhom hAsym hAhom hCne hCdeg

/-- **Lemma (`\ref{vanprod}`, homogeneous degree `2 * m` form)**: Non-existence of solutions to
`A * (A + B) + C = 0` for nonzero symmetric `C` homogeneous of degree `2 * m`. -/
theorem vanprod_add_ne_zero_of_isHomogeneous_two_mul {m : ℕ}
    {A B C : MvPolynomial (Fin 2) R}
    (hBsym : B.IsSymmetric) (hBhom : B.IsHomogeneous m)
    (hAsym : A.IsSymmetric) (hAhom : A.IsHomogeneous m)
    (_hCsym : C.IsSymmetric) (_hChom : C.IsHomogeneous (2 * m))
    (hCne : C ≠ 0) (hCdeg : varDeg C < varDeg B + (m + 1) / 2) :
    A * (A + B) + C ≠ 0 :=
  vanprod_add_ne_zero hBsym hBhom hAsym hAhom hCne hCdeg

end VanProd

/-! ### 2. Trivariate `T`-Relation Identity (`\ref{coeffT}`) -/

section CoeffT

private lemma mul_vandermonde_eq_zero {R : Type*} [CommRing R] {c : R}
    (h : -(C c : MvPolynomial (Fin 3) R) * (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) = 0) :
    c = 0 := by
  let f : Fin 3 → Polynomial R := ![Polynomial.X, 1, 0]
  have h0 : f 0 = Polynomial.X := rfl
  have h1 : f 1 = 1 := rfl
  have h2 : f 2 = 0 := rfl
  have hev := congrArg (MvPolynomial.eval₂Hom (Polynomial.C : R →+* Polynomial R) f) h
  simp only [map_neg, map_mul, map_sub, coe_eval₂Hom, eval₂_C, eval₂_X, h0, h1, h2,
    map_zero] at hev
  have hev' : Polynomial.C c * Polynomial.X - Polynomial.C c * Polynomial.X ^ 2 = 0 := by
    linear_combination hev
  have hc2 :
      (Polynomial.C c * Polynomial.X - Polynomial.C c * Polynomial.X ^ 2).coeff 2 = 0 := by
    rw [hev', Polynomial.coeff_zero]
  simpa [Polynomial.coeff_X] using hc2

/-- Algebraic difference identity for the left-hand bracket of Equation `\eqref{relswithT}` when
$T(x, y) = a x y + b x + c y + d$. -/
theorem coeffT_left_sub_eq {R : Type*} [CommRing R] (a b c d : R) :
    let Txy : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    rename ![0, 2] Txy * (rename ![1, 0] Txy * (X 1 - X 2) +
        rename ![1, 2] Txy * (X 0 - X 1)) -
      rename ![0, 1] Txy * rename ![1, 2] Txy * (X 0 - X 2) =
      (-(C (a * d - b * c)) * (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) :
        MvPolynomial (Fin 3) R) := by
  intro Txy
  simp only [Txy, map_add, map_mul, rename_C, rename_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_sub]
  ring

/-- Algebraic difference identity for the right-hand bracket of Equation `\eqref{relswithT}` when
$T(x, y) = a x y + b x + c y + d$. -/
theorem coeffT_right_sub_eq {R : Type*} [CommRing R] (a b c d : R) :
    let Txy : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    rename ![0, 2] Txy * (rename ![2, 1] Txy * (X 0 - X 1) +
        rename ![0, 1] Txy * (X 1 - X 2)) -
      rename ![0, 1] Txy * rename ![1, 2] Txy * (X 0 - X 2) =
      (-(C (a * d - b * c)) * (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) :
        MvPolynomial (Fin 3) R) := by
  intro Txy
  simp only [Txy, map_add, map_mul, rename_C, rename_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_sub]
  ring

/-- **Lemma (`\ref{coeffT}`, single-side equivalence)**: Over a commutative ring, the left-hand
equality of `\eqref{relswithT}` for $T(x, y) = a x y + b x + c y + d$ holds iff $a d = b c$. -/
theorem coeffT_left_iff {R : Type*} [CommRing R] (a b c d : R) :
    let Txy : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    (rename ![0, 2] Txy * (rename ![1, 0] Txy * (X 1 - X 2) +
        rename ![1, 2] Txy * (X 0 - X 1)) =
      (rename ![0, 1] Txy * rename ![1, 2] Txy * (X 0 - X 2) :
        MvPolynomial (Fin 3) R)) ↔
      a * d = b * c := by
  intro Txy
  have hl := coeffT_left_sub_eq a b c d
  dsimp only at hl
  constructor
  · intro heq
    dsimp only [Txy] at heq
    exact sub_eq_zero.mp (mul_vandermonde_eq_zero (hl.symm.trans (sub_eq_zero.mpr heq)))
  · intro had
    dsimp only [Txy]
    apply sub_eq_zero.mp
    rw [hl, sub_eq_zero.mpr had, C_0, neg_zero, zero_mul, zero_mul, zero_mul]

/-- **Lemma (`\ref{coeffT}`)**: Over a commutative ring, Equation `\eqref{relswithT}` for
$T(x, y) = a x y + b x + c y + d$ holds if and only if $a d = b c$. -/
theorem coeffT {R : Type*} [CommRing R] (a b c d : R) :
    let Txy : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    (rename ![0, 2] Txy * (rename ![1, 0] Txy * (X 1 - X 2) +
        rename ![1, 2] Txy * (X 0 - X 1)) =
      (rename ![0, 1] Txy * rename ![1, 2] Txy * (X 0 - X 2) :
        MvPolynomial (Fin 3) R) ∧
      (rename ![0, 1] Txy * rename ![1, 2] Txy * (X 0 - X 2) :
        MvPolynomial (Fin 3) R) =
      rename ![0, 2] Txy * (rename ![2, 1] Txy * (X 0 - X 1) +
        rename ![0, 1] Txy * (X 1 - X 2))) ↔
      a * d = b * c := by
  intro Txy
  have hl := coeffT_left_sub_eq a b c d
  have hr' := coeffT_right_sub_eq a b c d
  dsimp only at hl hr'
  have hr : (rename ![0, 2] Txy * (rename ![1, 0] Txy * (X 1 - X 2) +
        rename ![1, 2] Txy * (X 0 - X 1)) : MvPolynomial (Fin 3) R) =
      rename ![0, 2] Txy * (rename ![2, 1] Txy * (X 0 - X 1) +
        rename ![0, 1] Txy * (X 1 - X 2)) := by
    dsimp only [Txy]
    linear_combination hl - hr'
  constructor
  · rintro ⟨h1, _⟩; exact (coeffT_left_iff a b c d).mp h1
  · intro had
    have h1 := (coeffT_left_iff a b c d).mpr had
    exact ⟨h1, h1.symm.trans hr⟩

end CoeffT

/-! ### 3. Restrictions on `Q, R` (`\ref{restonQR}`, `\ref{valofnu}`) & Case (1) `Q0` -/

section RestOnQR

/-- Equation `\eqref{RanddQ}` in terms of `T`, `Q` (with $\partial Q$ entering $R_0$),
$\partial$-positive `RPlus`, and constant `ν`. -/
def RandDEq {R : Type*} [CommRing R] (T Q RPlus : MvPolynomial (Fin 2) R) (ν : R) : Prop :=
  divDiff2 ((RPlus + divDiff2 Q) * swap2 T) +
    (RPlus + divDiff2 Q) * swap2 (RPlus + divDiff2 Q) = C ν

/-- Definitional unfolding of `RandDEq`. -/
lemma RandDEq_def {R : Type*} [CommRing R] (T Q RPlus : MvPolynomial (Fin 2) R) (ν : R) :
    RandDEq T Q RPlus ν ↔
      divDiff2 ((RPlus + divDiff2 Q) * swap2 T) +
        (RPlus + divDiff2 Q) * swap2 (RPlus + divDiff2 Q) = C ν :=
  Iff.rfl

/-- Canonical $R_0$ form of Equation `\eqref{RanddQ}`:
$\partial(R_0 \cdot s T) + R_0 \cdot s R_0 = \nu$. -/
def RandDEq_R0 {R : Type*} [CommRing R] (T R0 : MvPolynomial (Fin 2) R) (ν : R) : Prop :=
  divDiff2 (R0 * swap2 T) + R0 * swap2 R0 = C ν

/-- Definitional unfolding of `RandDEq_R0`. -/
lemma RandDEq_R0_def {R : Type*} [CommRing R] (T R0 : MvPolynomial (Fin 2) R) (ν : R) :
    RandDEq_R0 T R0 ν ↔ divDiff2 (R0 * swap2 T) + R0 * swap2 R0 = C ν :=
  Iff.rfl

/-- Polynomial expansion of the left-hand side of `\eqref{RanddQ}` when
$T = a x y + b x + c y + d$, $R_+ = \alpha x$, and $\partial Q = \beta(x + y) + e$. -/
theorem RandDEq_lhs_eq {R : Type*} [CommRing R] (a b c d α β e : R)
    {Q : MvPolynomial (Fin 2) R} (hQ : divDiff2 Q = C β * (X 0 + X 1) + C e) :
    let T : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    let RPlus : MvPolynomial (Fin 2) R := C α * X 0
    divDiff2 ((RPlus + divDiff2 Q) * swap2 T) +
        (RPlus + divDiff2 Q) * swap2 (RPlus + divDiff2 Q) =
      C (β * (α + β)) * (X 0 + X 1) ^ 2 + C (α * (a + α)) * (X 0 * X 1) +
        C (b * α + (α + β) * (c - b) + e * (α + 2 * β)) * (X 0 + X 1) +
        C (d * α + e * (e + c - b)) := by
  intro T RPlus
  have hswapT : swap2 T = C a * X 0 * X 1 + C c * X 0 + C b * X 1 + C d := by
    simp only [T, map_add, map_mul, swap2_C, swap2_X_zero, swap2_X_one]; ring
  have hR0 : RPlus + divDiff2 Q = C (α + β) * X 0 + C β * X 1 + C e := by
    rw [hQ]; simp only [RPlus, map_add]; ring
  have hswapR0 : swap2 (RPlus + divDiff2 Q) = C β * X 0 + C (α + β) * X 1 + C e := by
    rw [hR0]; simp only [map_add, map_mul, swap2_C, swap2_X_zero, swap2_X_one]; ring
  have hdiv : divDiff2 ((RPlus + divDiff2 Q) * swap2 T) =
      C (α * a) * (X 0 * X 1) + C (α * c) * X 0 + C (α * b) * X 1 +
        C (β * (c - b)) * X 0 + C ((α + β) * (c - b)) * X 1 + C (e * (c - b) + α * d) := by
    rw [divDiff2_eq_iff, hR0, hswapT]
    simp only [map_add, map_mul, swap2_C, swap2_X_zero, swap2_X_one, map_sub]
    ring
  rw [hdiv, hswapR0, hR0]
  simp only [map_add, map_mul, map_sub, map_ofNat]
  ring

private lemma coeff_add' {R : Type*} [CommRing R] (p q : MvPolynomial (Fin 2) R)
    (d : Fin 2 →₀ ℕ) : (p + q).coeff d = p.coeff d + q.coeff d :=
  AddMonoidAlgebra.coeff_add p q ▸ rfl

private lemma coeff_sub' {R : Type*} [CommRing R] (p q : MvPolynomial (Fin 2) R)
    (d : Fin 2 →₀ ℕ) : (p - q).coeff d = p.coeff d - q.coeff d :=
  rfl

private lemma single_add_single_eq_iff (a b i j : ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 i + Finsupp.single 1 j ↔ a = i ∧ b = j :=
  ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

private lemma coeff_C_mul_X_pow {R : Type*} [CommRing R] (c : R) (a b i j : ℕ) :
    (C c * X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 i + Finsupp.single 1 j) =
      if a = i ∧ b = j then c else 0 := by
  have h : (C c * X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
    rw [mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      C_mul_monomial, mul_one]
  simp only [h, coeff_monomial, single_add_single_eq_iff]

private lemma RandDEq_expanded_iff {R : Type*} [CommRing R]
    (a b c d α β e ν : R) :
    (C (β * (α + β)) * (X 0 + X 1) ^ 2 + C (α * (a + α)) * (X 0 * X 1) +
        C (b * α + (α + β) * (c - b) + e * (α + 2 * β)) * (X 0 + X 1) +
        C (d * α + e * (e + c - b)) : MvPolynomial (Fin 2) R) = C ν ↔
      β * (α + β) = 0 ∧ α * (a + α) = 0 ∧
        b * α + (α + β) * (c - b) + e * (α + 2 * β) = 0 ∧
        ν = d * α + e * (e + c - b) := by
  constructor
  · intro heq
    set q2 := β * (α + β)
    set q1 := α * (a + α)
    set l1 := b * α + (α + β) * (c - b) + e * (α + 2 * β)
    set c0 := d * α + e * (e + c - b)
    have hPeq : (C q2 * (X 0 + X 1) ^ 2 + C q1 * (X 0 * X 1) + C l1 * (X 0 + X 1) + C c0 :
        MvPolynomial (Fin 2) R) =
        C q2 * X 0 ^ 2 * X 1 ^ 0 + C q2 * X 0 ^ 0 * X 1 ^ 2 +
          C (2 * q2 + q1) * X 0 ^ 1 * X 1 ^ 1 +
          C l1 * X 0 ^ 1 * X 1 ^ 0 + C l1 * X 0 ^ 0 * X 1 ^ 1 +
          C c0 * X 0 ^ 0 * X 1 ^ 0 := by
      simp only [map_add, map_mul, map_ofNat]; ring
    have hCν : (C ν : MvPolynomial (Fin 2) R) = C ν * X 0 ^ 0 * X 1 ^ 0 := by simp
    have hcoeff (i j : ℕ) := congrArg (fun p : MvPolynomial (Fin 2) R ↦
      p.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) (hPeq.symm.trans (heq.trans hCν))
    simp only [coeff_add', coeff_C_mul_X_pow] at hcoeff
    have h20 : q2 = 0 := by simpa using hcoeff 2 0
    have h11 : q1 = 0 := by simpa [Nat.reduceEqDiff, h20] using hcoeff 1 1
    have h10 : l1 = 0 := by simpa using hcoeff 1 0
    have h00 : ν = c0 := by simpa using (hcoeff 0 0).symm
    exact ⟨h20, h11, h10, h00⟩
  · rintro ⟨h1, h2, h3, rfl⟩
    rw [h1, h2, h3]
    simp

/-- **Lemma (`\ref{restonQR}`)**: Over a domain of arbitrary characteristic, when
$T = a x y + b x + c y + d$, $R_+ = \alpha x$, and $\partial Q = \beta(x + y) + e$, Equation
`\eqref{RanddQ}` (`RandDEq T Q (C α * X 0) ν`) holds iff either `α = β = 0`, or
`α = -a ∧ β = 0 ∧ e = -c`, or `α = -a ∧ β = a ∧ e = b`, together with
`ν = d * α + e * (e + c - b)`. -/
theorem restonQR {R : Type*} [CommRing R] [IsDomain R] (a b c d α β e ν : R)
    {Q : MvPolynomial (Fin 2) R} (hQ : divDiff2 Q = C β * (X 0 + X 1) + C e) :
    let T : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    RandDEq T Q (C α * X 0) ν ↔
      ((α = 0 ∧ β = 0) ∨ (α = -a ∧ β = 0 ∧ e = -c) ∨ (α = -a ∧ β = a ∧ e = b)) ∧
        ν = d * α + e * (e + c - b) := by
  intro T
  rw [RandDEq_def, RandDEq_lhs_eq a b c d α β e hQ, RandDEq_expanded_iff]
  constructor
  · rintro ⟨h1, h2, h3, rfl⟩
    refine ⟨?_, rfl⟩
    rcases mul_eq_zero.mp h2 with rfl | ha
    · rw [zero_add, mul_self_eq_zero] at h1
      exact Or.inl ⟨rfl, h1⟩
    · have hα : α = -a := eq_neg_of_add_eq_zero_right ha
      rw [hα] at h1 h3
      rcases mul_eq_zero.mp h1 with rfl | hβ
      · have hlin : -a * (c + e) = 0 := by linear_combination h3
        rcases mul_eq_zero.mp hlin with ha0 | hce
        · have ha0' : a = 0 := neg_eq_zero.mp ha0
          rw [ha0', neg_zero] at hα
          exact Or.inl ⟨hα, rfl⟩
        · exact Or.inr (Or.inl ⟨hα, rfl, eq_neg_of_add_eq_zero_right hce⟩)
      · have hβ' : β = a := by linear_combination hβ
        rw [hβ'] at h3
        have hlin : a * (e - b) = 0 := by linear_combination h3
        rcases mul_eq_zero.mp hlin with rfl | heb
        · rw [neg_zero] at hα
          exact Or.inl ⟨hα, hβ'⟩
        · exact Or.inr (Or.inr ⟨hα, hβ', sub_eq_zero.mp heb⟩)
  · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩), rfl⟩ <;>
      refine ⟨by ring, by ring, by ring, rfl⟩

/-- Existential `ν` formulation of Lemma `\ref{restonQR}`. -/
theorem restonQR_exists {R : Type*} [CommRing R] [IsDomain R] (a b c d α β e : R)
    {Q : MvPolynomial (Fin 2) R} (hQ : divDiff2 Q = C β * (X 0 + X 1) + C e) :
    let T : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    (∃ ν : R, RandDEq T Q (C α * X 0) ν) ↔
      (α = 0 ∧ β = 0) ∨ (α = -a ∧ β = 0 ∧ e = -c) ∨ (α = -a ∧ β = a ∧ e = b) := by
  intro T
  constructor
  · rintro ⟨ν, h⟩; exact ((restonQR a b c d α β e ν hQ).mp h).1
  · intro h; exact ⟨d * α + e * (e + c - b), (restonQR a b c d α β e _ hQ).mpr ⟨h, rfl⟩⟩

/-- **Remark (`\ref{valofnu}`)**: If `RandDEq T Q (C α * X 0) ν` holds, then
`ν = d * α + e * (e + c - b)`. -/
theorem valofnu {R : Type*} [CommRing R] [IsDomain R] (a b c d α β e ν : R)
    {Q : MvPolynomial (Fin 2) R} (hQ : divDiff2 Q = C β * (X 0 + X 1) + C e)
    (h : RandDEq (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d) Q (C α * X 0) ν) :
    ν = d * α + e * (e + c - b) :=
  ((restonQR a b c d α β e ν hQ).mp h).2

/-- **Remark (`\ref{valofnu}`, branch values)**: Branch-by-branch value of `ν`, showing
`ν = e * (e + c - b)` when `α = 0` and `ν = b * c - a * d` (vanishing when `a * d = b * c`)
in the other two cases. -/
theorem valofnu_cases {R : Type*} [CommRing R] [IsDomain R] (a b c d α β e ν : R)
    {Q : MvPolynomial (Fin 2) R} (hQ : divDiff2 Q = C β * (X 0 + X 1) + C e)
    (h : RandDEq (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d) Q (C α * X 0) ν) :
    (α = 0 ∧ β = 0 ∧ ν = e * (e + c - b)) ∨
      (α = -a ∧ β = 0 ∧ e = -c ∧ ν = b * c - a * d) ∨
      (α = -a ∧ β = a ∧ e = b ∧ ν = b * c - a * d) := by
  obtain ⟨hcases, rfl⟩ := (restonQR a b c d α β e ν hQ).mp h
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, by ring⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by ring⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, by ring⟩)

/-- Third-canonical-form variant of `restonQR` used in Theorem `\ref{main}`: when
$R_+ = \alpha x$ and $Q_+ = \beta x^2 + e x$, setting $P^+ = T - Q_+ - (x - y) R_+$ yields
the exact same triples `(\alpha, \beta, e)` as `restonQR`. -/
theorem restonQR_thirdForm {R : Type*} [CommRing R] [IsDomain R] (a b c d α β e ν : R) :
    let T : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    let PSup : MvPolynomial (Fin 2) R := T - (C β * X 0 ^ 2 + C e * X 0) -
      (X 0 - X 1) * (C α * X 0)
    RandDEq T PSup (C α * X 0) ν ↔
      ((α = 0 ∧ β = 0) ∨ (α = -a ∧ β = 0 ∧ e = -c) ∨ (α = -a ∧ β = a ∧ e = b)) ∧
        ν = d * α + e * (e + c - b) := by
  intro T PSup
  have hdivP : divDiff2 PSup = C (-(α + β)) * (X 0 + X 1) + C (b - c - e) := by
    rw [divDiff2_eq_iff]
    simp only [PSup, T, map_sub, map_add, map_mul, map_pow, swap2_C, swap2_X_zero, swap2_X_one,
      map_neg]
    ring
  have hres := restonQR a b c d α (-(α + β)) (b - c - e) ν hdivP
  dsimp only at hres
  rw [hres]
  constructor
  · rintro ⟨hcases, rfl⟩
    rcases hcases with ⟨rfl, hβ⟩ | ⟨rfl, hβ, he⟩ | ⟨rfl, hβ, he⟩
    · obtain rfl : β = 0 := by linear_combination -hβ
      exact ⟨Or.inl ⟨rfl, rfl⟩, by ring⟩
    · obtain rfl : β = a := by linear_combination -hβ
      obtain rfl : e = b := by linear_combination -he
      exact ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), by ring⟩
    · obtain rfl : β = 0 := by linear_combination -hβ
      obtain rfl : e = -c := by linear_combination -he
      exact ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by ring⟩
  · rintro ⟨hcases, rfl⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨Or.inl ⟨rfl, by ring⟩, by ring⟩
    · exact ⟨Or.inr (Or.inr ⟨rfl, by ring, by ring⟩), by ring⟩
    · exact ⟨Or.inr (Or.inl ⟨rfl, by ring, by ring⟩), by ring⟩

private lemma totalDegree_linear_eq_one {K : Type*} [Field K] {α β γ : K}
    (h : α ≠ 0 ∨ β ≠ 0) :
    (C α * X 0 + C β * X 1 + C γ : MvPolynomial (Fin 2) K).totalDegree = 1 := by
  set p : MvPolynomial (Fin 2) K := C α * X 0 + C β * X 1 + C γ
  have hp_rew : p = C α * X 0 ^ 1 * X 1 ^ 0 + C β * X 0 ^ 0 * X 1 ^ 1 +
      C γ * X 0 ^ 0 * X 1 ^ 0 := by
    simp [p]
  apply le_antisymm
  · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
  · rcases h with hα | hβ
    · have hc : p.coeff (Finsupp.single 0 1) = α := by
        have h0 : p.coeff (Finsupp.single 0 1 + Finsupp.single 1 0) = α := by
          rw [hp_rew]; simp only [coeff_add', coeff_C_mul_X_pow]; simp
        simpa using h0
      have hle := le_totalDegree (mem_support_iff.mpr (hc ▸ hα))
      rwa [Finsupp.sum_single_index rfl] at hle
    · have hc : p.coeff (Finsupp.single 1 1) = β := by
        have h0 : p.coeff (Finsupp.single 0 0 + Finsupp.single 1 1) = β := by
          rw [hp_rew]; simp only [coeff_add', coeff_C_mul_X_pow]; simp
        simpa using h0
      have hle := le_totalDegree (mem_support_iff.mpr (hc ▸ hβ))
      rwa [Finsupp.sum_single_index rfl] at hle

private lemma irreducible_of_totalDegree_eq_one_field {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K} (hp : p.totalDegree = 1) : Irreducible p := by
  refine MvPolynomial.irreducible_of_totalDegree_eq_one hp fun x hx ↦ ?_
  have hp0 : p ≠ 0 := by intro h0; simp [h0] at hp
  obtain ⟨d, hd⟩ := support_nonempty.mpr hp0
  have hcd : p.coeff d ≠ 0 := mem_support_iff.mp hd
  have hx0 : x ≠ 0 := fun h0 ↦ hcd (zero_dvd_iff.mp (h0 ▸ hx d))
  exact isUnit_iff_ne_zero.mpr hx0

/-- **Theorem (`\ref{main}`, Case (1) purity)**: When $a d = b c$, $e \neq 0$, and
$e \neq b - c$, the polynomial $Q_0(x, y) = a x y + (c + e) x + (b - e) y + d$ depends
nontrivially on both variables (`0 ∈ Q0.vars ∧ 1 ∈ Q0.vars`). -/
theorem Q0_case1_vars {K : Type*} [Field K] {a b c d e : K}
    (hadbc : a * d = b * c) (he0 : e ≠ 0) (hebc : e ≠ b - c) :
    let Q0 : MvPolynomial (Fin 2) K :=
      C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d
    0 ∈ Q0.vars ∧ 1 ∈ Q0.vars := by
  intro Q0
  have hQ0_rew : Q0 = C a * X 0 ^ 1 * X 1 ^ 1 + C (c + e) * X 0 ^ 1 * X 1 ^ 0 +
      C (b - e) * X 0 ^ 0 * X 1 ^ 1 + C d * X 0 ^ 0 * X 1 ^ 0 := by
    simp [Q0]
  have hprod : (c + e) * (b - e) - a * d = e * (b - c - e) := by
    calc (c + e) * (b - e) - a * d = b * c - c * e + b * e - e ^ 2 - b * c := by
          rw [hadbc]; ring
      _ = e * (b - c - e) := by ring
  have hne : e * (b - c - e) ≠ 0 := mul_ne_zero he0 (sub_ne_zero.mpr hebc.symm)
  by_cases ha : a = 0
  · rw [ha, zero_mul, sub_zero] at hprod
    have hce : c + e ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hne)
    have hbe : b - e ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hne)
    have hc0 : Q0.coeff (Finsupp.single 0 1) = c + e := by
      have h0 : Q0.coeff (Finsupp.single 0 1 + Finsupp.single 1 0) = c + e := by
        rw [hQ0_rew]; simp only [coeff_add', coeff_C_mul_X_pow]; simp
      simpa using h0
    have hc1 : Q0.coeff (Finsupp.single 1 1) = b - e := by
      have h1 : Q0.coeff (Finsupp.single 0 0 + Finsupp.single 1 1) = b - e := by
        rw [hQ0_rew]; simp only [coeff_add', coeff_C_mul_X_pow]; simp
      simpa using h1
    exact ⟨(mem_vars_iff_mem_support 0).mpr ⟨Finsupp.single 0 1,
        mem_support_iff.mpr (hc0 ▸ hce), by simp⟩,
      (mem_vars_iff_mem_support 1).mpr ⟨Finsupp.single 1 1,
        mem_support_iff.mpr (hc1 ▸ hbe), by simp⟩⟩
  · have hc11 : Q0.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = a := by
      rw [hQ0_rew]; simp only [coeff_add', coeff_C_mul_X_pow]; simp
    have hmem : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ∈ Q0.support :=
      mem_support_iff.mpr (hc11 ▸ ha)
    exact ⟨(mem_vars_iff_mem_support 0).mpr ⟨_, hmem, by simp⟩,
      (mem_vars_iff_mem_support 1).mpr ⟨_, hmem, by simp⟩⟩

/-- **Theorem (`\ref{main}`, Case (1) irreducibility)**: When $a d = b c$, $e \neq 0$, and
$e \neq b - c$, the polynomial $Q_0(x, y) = a x y + (c + e) x + (b - e) y + d$ is irreducible
in `MvPolynomial (Fin 2) K`. -/
theorem Q0_case1_irreducible {K : Type*} [Field K] {a b c d e : K}
    (hadbc : a * d = b * c) (he0 : e ≠ 0) (hebc : e ≠ b - c) :
    Irreducible (C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d :
      MvPolynomial (Fin 2) K) := by
  have hprod : (c + e) * (b - e) - a * d = e * (b - c - e) := by
    calc (c + e) * (b - e) - a * d = b * c - c * e + b * e - e ^ 2 - b * c := by
          rw [hadbc]; ring
      _ = e * (b - c - e) := by ring
  have hne : e * (b - c - e) ≠ 0 := mul_ne_zero he0 (sub_ne_zero.mpr hebc.symm)
  by_cases ha : a = 0
  · rw [ha, zero_mul, sub_zero] at hprod
    have hce : c + e ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hne)
    rw [show (C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d :
        MvPolynomial (Fin 2) K) = C (c + e) * X 0 + C (b - e) * X 1 + C d by
      simp [ha]]
    exact irreducible_of_totalDegree_eq_one_field (totalDegree_linear_eq_one (Or.inl hce))
  · set f : MvPolynomial (Fin 2) K := C a * X 0 + C (b - e)
    set g : MvPolynomial (Fin 2) K := C (c + e) * X 0 + C d
    have hEq : (C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d :
        MvPolynomial (Fin 2) K) = f * X 1 + g := by
      simp only [f, g]; ring
    rw [hEq]
    refine MvPolynomial.irreducible_mul_X_add f g 1 ?_ ?_ ?_ ?_
    · intro hf0
      have hf_rew : f = C a * X 0 ^ 1 * X 1 ^ 0 + C (b - e) * X 0 ^ 0 * X 1 ^ 0 := by simp [f]
      have hc := congrArg (fun p : MvPolynomial (Fin 2) K ↦
        p.coeff (Finsupp.single 0 1 + Finsupp.single 1 0)) hf0
      rw [hf_rew, coeff_add', coeff_C_mul_X_pow, coeff_C_mul_X_pow] at hc
      simp only [add_zero, and_self, ↓reduceIte, zero_ne_one, false_and] at hc
      exact ha (by simpa using hc)
    · rw [mem_vars_iff_degreeOf_ne_zero, not_not]
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le 1 _ _).trans
        (max_le ((degreeOf_mul_le 1 _ _).trans ?_) (by rw [degreeOf_C])))
      simp only [degreeOf_C, degreeOf_X_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, le_refl]
    · rw [mem_vars_iff_degreeOf_ne_zero, not_not]
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le 1 _ _).trans
        (max_le ((degreeOf_mul_le 1 _ _).trans ?_) (by rw [degreeOf_C])))
      simp only [degreeOf_C, degreeOf_X_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, le_refl]
    · intro h hdf hdg
      have hdvd : h ∣ C (c + e) * f - C a * g :=
        dvd_sub (hdf.mul_left _) (hdg.mul_left _)
      have hcomb : (C (c + e) : MvPolynomial (Fin 2) K) * f - C a * g =
          C (e * (b - c - e)) := by
        calc (C (c + e) : MvPolynomial (Fin 2) K) * f - C a * g =
              C ((c + e) * (b - e) - a * d) := by
                simp only [f, g, map_sub, map_mul, map_add]; ring
          _ = C (e * (b - c - e)) := by rw [hprod]
      rw [hcomb] at hdvd
      exact isUnit_of_dvd_unit hdvd ((IsUnit.mk0 _ hne).map MvPolynomial.C)

end RestOnQR

/-! ### 4. Symmetry Criteria (`\ref{fromsym}`, `\ref{eqsymprod}`) & Quadratic Factoring -/

section VanishingQ0Criteria

section FromSym

variable {K : Type*} [Field K]

private noncomputable def evalX0Poly {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R →+* Polynomial (Polynomial R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X, Polynomial.C Polynomial.X]

private lemma evalX0Poly_univar0 {R : Type*} [CommRing R] (q : Polynomial R) :
    evalX0Poly (univar0 q) = Polynomial.map Polynomial.C q := by
  have hhom : evalX0Poly.comp (univar0 (R := R)).toRingHom =
      Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R) := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · simp [evalX0Poly, univar0_C]
    · simp [evalX0Poly, univar0_X]
  exact DFunLike.congr_fun hhom q

private lemma evalX0Poly_univar1 {R : Type*} [CommRing R] (q : Polynomial R) :
    evalX0Poly (univar1 q) = Polynomial.C q := by
  have hhom : evalX0Poly.comp (univar1 (R := R)).toRingHom =
      (Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)) := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · simp [evalX0Poly, univar1_C]
    · simp [evalX0Poly, univar1_X]
  exact DFunLike.congr_fun hhom q

private lemma modByMonic_C_mul {R : Type*} [CommRing R] [Nontrivial R] (a : R)
    (g P : Polynomial R) (hP : P.Monic) :
    (Polynomial.C a * g) %ₘ P = Polynomial.C a * (g %ₘ P) := by
  refine (Polynomial.div_modByMonic_unique (Polynomial.C a * (g /ₘ P))
    (Polynomial.C a * (g %ₘ P)) hP ⟨?_, ?_⟩).2
  · calc Polynomial.C a * (g %ₘ P) + P * (Polynomial.C a * (g /ₘ P)) =
          Polynomial.C a * (g %ₘ P + P * (g /ₘ P)) := by ring
      _ = Polynomial.C a * g := by rw [Polynomial.modByMonic_add_div]
  · refine (Polynomial.degree_mul_le (Polynomial.C a) (g %ₘ P)).trans_lt ?_
    refine (add_le_add (Polynomial.degree_C_le (R := R) (a := a)) le_rfl).trans_lt ?_
    rw [zero_add]
    exact Polynomial.degree_modByMonic_lt g hP

/-- **Lemma (`\ref{fromsym}`, degree bound)**: If `univar0 rt * That - X 0` is symmetric, then
`rt.natDegree ≤ 1`. -/
theorem fromsym_natDegree_le_one (rt : Polynomial K) (That : MvPolynomial (Fin 2) K)
    (hsym : (univar0 rt * That - X 0).IsSymmetric) : rt.natDegree ≤ 1 := by
  by_contra hlt
  have hd : 2 ≤ rt.natDegree := by omega
  have hrt0 : rt ≠ 0 := fun h0 ↦ by simp [h0] at hd
  have hlc : rt.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hrt0
  have hswap := (isSymmetric_finTwo_iff _).mp hsym
  simp only [map_sub, map_mul, swap2_univar0, swap2_X_zero] at hswap
  have heq : X 0 - X 1 = univar0 rt * That - univar1 rt * swap2 That := by
    linear_combination hswap
  have hE := congrArg evalX0Poly heq
  simp only [map_sub, map_mul, evalX0Poly_univar0, evalX0Poly_univar1] at hE
  have hX0 : evalX0Poly (X 0 : MvPolynomial (Fin 2) K) = Polynomial.X := by simp [evalX0Poly]
  have hX1 : evalX0Poly (X 1 : MvPolynomial (Fin 2) K) = Polynomial.C Polynomial.X := by
    simp [evalX0Poly]
  rw [hX0, hX1] at hE
  set rt' : Polynomial K := rt * Polynomial.C rt.leadingCoeff⁻¹
  have hrt'_monic : rt'.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact mul_inv_cancel₀ hlc
  set P : Polynomial (Polynomial K) := Polynomial.map Polynomial.C rt'
  have hP_monic : P.Monic := hrt'_monic.map Polynomial.C
  have hP_dvd : P ∣ Polynomial.map Polynomial.C rt := by
    refine ⟨Polynomial.C (Polynomial.C rt.leadingCoeff), ?_⟩
    rw [← Polynomial.map_C, ← Polynomial.map_mul]
    congr 1
    simp [rt', mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hlc]
  have hrt'_deg : rt'.natDegree = rt.natDegree := by
    simpa [rt'] using Polynomial.natDegree_mul_C (p := rt) (inv_ne_zero hlc)
  have hP_deg : P.natDegree = rt.natDegree := by
    rw [← hrt'_deg]
    exact Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective _
  have hdeg_lt : (Polynomial.X - Polynomial.C Polynomial.X :
      Polynomial (Polynomial K)).degree < P.degree := by
    have hPne : P ≠ 0 := hP_monic.ne_zero
    have h1 : (Polynomial.X - Polynomial.C Polynomial.X :
        Polynomial (Polynomial K)).degree ≤ 1 := by
      refine (Polynomial.degree_sub_le _ _).trans (max_le Polynomial.degree_X_le ?_)
      exact (Polynomial.degree_C_le (R := Polynomial K) (a := Polynomial.X)).trans (by decide)
    have h2 : (2 : WithBot ℕ) ≤ P.degree := by
      rw [Polynomial.degree_eq_natDegree hPne, hP_deg]
      exact WithBot.coe_le_coe.mpr hd
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by decide) h2)
  have hmod := congrArg (fun p ↦ p %ₘ P) hE
  rw [(Polynomial.modByMonic_eq_self_iff hP_monic).mpr hdeg_lt, Polynomial.sub_modByMonic] at hmod
  have hmod_zero : (Polynomial.map Polynomial.C rt * evalX0Poly That) %ₘ P = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hP_monic).mpr (hP_dvd.mul_right _)
  rw [hmod_zero, zero_sub, modByMonic_C_mul _ _ _ hP_monic] at hmod
  have hc1 := congrArg (fun p : Polynomial (Polynomial K) ↦ p.coeff 1) hmod
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero,
    Polynomial.coeff_neg, Polynomial.coeff_C_mul] at hc1
  have hu : IsUnit rt := by
    refine isUnit_iff_exists_inv.mpr ⟨-(evalX0Poly (swap2 That) %ₘ P).coeff 1, ?_⟩
    linear_combination -hc1
  have hd0 : rt.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

private lemma linear_split_of_natDegree_eq_one {p : Polynomial K} (hp : p.natDegree = 1) :
    ∃ a b : K, a ≠ 0 ∧ p = Polynomial.C a * (Polynomial.X + Polynomial.C b) := by
  have ha : p.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hp)
  refine ⟨p.leadingCoeff, p.coeff 0 / p.leadingCoeff, ha, ?_⟩
  ext n
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
    simp [mul_div_cancel₀ _ ha]
  · simp [Polynomial.leadingCoeff, hp]
  · have hdeg2 : (Polynomial.C p.leadingCoeff * (Polynomial.X +
        Polynomial.C (p.coeff 0 / p.leadingCoeff))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg2 hn1)]

/-- **Lemma (`\ref{fromsym}`)**: Over a field `K`, the polynomials `univar0 rt * That - X 0` and
`univar0 rt ^ 2 * That ^ 2 - univar1 rt * That * (X 0 - X 1)` are both symmetric if and only
if either `rt = C a * (X + C b)` with `a ≠ 0` and `That = C a⁻¹`, or `rt = C μ` with `μ ≠ 0`
and `univar0 rt * That - X 0` is symmetric. -/
theorem fromsym (rt : Polynomial K) (That : MvPolynomial (Fin 2) K) :
    ((univar0 rt * That - X 0).IsSymmetric ∧
      (univar0 rt ^ 2 * That ^ 2 - univar1 rt * That * (X 0 - X 1)).IsSymmetric) ↔
      (∃ a b : K, a ≠ 0 ∧ rt = Polynomial.C a * (Polynomial.X + Polynomial.C b) ∧
        That = C a⁻¹) ∨
      (∃ μ : K, μ ≠ 0 ∧ rt = Polynomial.C μ ∧ (univar0 rt * That - X 0).IsSymmetric) := by
  constructor
  · rintro ⟨hs1, hs2⟩
    have hdeg : rt.natDegree ≤ 1 := fromsym_natDegree_le_one rt That hs1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
    · right
      have hrtC : rt = Polynomial.C (rt.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      refine ⟨rt.coeff 0, ?_, hrtC, hs1⟩
      intro hμ0
      have hrt0 : rt = 0 := by rw [hrtC, hμ0, map_zero]
      rw [hrt0, map_zero, zero_mul, zero_sub] at hs1
      have hc := congrArg (MvPolynomial.eval ![0, 1]) ((isSymmetric_finTwo_iff _).mp hs1)
      simp only [map_neg, swap2_X_zero, eval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, neg_inj] at hc
      exact one_ne_zero hc
    · left
      obtain ⟨a, b, ha0, rfl⟩ := linear_split_of_natDegree_eq_one h1
      refine ⟨a, b, ha0, rfl, ?_⟩
      have hu0 : univar0 (Polynomial.C a * (Polynomial.X + Polynomial.C b)) =
          C a * (X 0 + C b) := by
        simp [map_mul, map_add, univar0_C, univar0_X]
      have hu1 : univar1 (Polynomial.C a * (Polynomial.X + Polynomial.C b)) =
          C a * (X 1 + C b) := by
        simp [map_mul, map_add, univar1_C, univar1_X]
      rw [hu0] at hs1
      rw [hu0, hu1] at hs2
      have hca : (C a : MvPolynomial (Fin 2) K) * C a⁻¹ = 1 := by
        rw [← C_mul, mul_inv_cancel₀ ha0, C_1]
      have hs1' : (C a * (X 0 + C b) * (That - C a⁻¹)).IsSymmetric := by
        have heq : C a * (X 0 + C b) * (That - C a⁻¹) =
            (C a * (X 0 + C b) * That - X 0) - C b := by
          linear_combination -(X 0 + C b) * hca
        rw [heq]; exact hs1.sub (IsSymmetric.C b)
      have hdvd1 : (X 1 + C b : MvPolynomial (Fin 2) K) ∣
          C a * (X 0 + C b) * (That - C a⁻¹) := by
        have hsw := (isSymmetric_finTwo_iff _).mp hs1'
        rw [← hsw]; simp only [map_mul, map_add, swap2_C, swap2_X_zero]
        exact ⟨C a * swap2 (That - C a⁻¹), by ring⟩
      have hdeg1 : (X 1 + C b : MvPolynomial (Fin 2) K).totalDegree = 1 := by
        simpa using
          totalDegree_linear_eq_one (α := (0 : K)) (β := 1) (γ := b) (Or.inr one_ne_zero)
      have hpr1 : Prime (X 1 + C b : MvPolynomial (Fin 2) K) :=
        irreducible_iff_prime.mp (irreducible_of_totalDegree_eq_one_field hdeg1)
      have hndvd_a : ¬(X 1 + C b : MvPolynomial (Fin 2) K) ∣ C a := by
        intro ⟨q, hq⟩
        have hev := congrArg (MvPolynomial.eval ![0, -b]) hq
        simp only [eval_mul, eval_add, eval_X, eval_C, Matrix.cons_val_one,
          Matrix.cons_val_zero, neg_add_cancel, zero_mul] at hev
        exact ha0 hev
      have hndvd_x0 : ¬(X 1 + C b : MvPolynomial (Fin 2) K) ∣ X 0 + C b := by
        intro ⟨q, hq⟩
        have hev := congrArg (MvPolynomial.eval ![1 - b, -b]) hq
        simp only [eval_add, eval_X, eval_C, eval_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, neg_add_cancel, zero_mul] at hev
        exact one_ne_zero (by linear_combination hev)
      have hdvd_diff : (X 1 + C b : MvPolynomial (Fin 2) K) ∣ That - C a⁻¹ :=
        (hpr1.dvd_or_dvd hdvd1).elim
          (fun hca' ↦ (hpr1.dvd_or_dvd hca').elim (absurd · hndvd_a) (absurd · hndvd_x0)) id
      obtain ⟨U, hUeq⟩ := hdvd_diff
      have hT : That = (X 1 + C b) * U + C a⁻¹ := by linear_combination hUeq
      have hUsym : U.IsSymmetric := by
        rw [hUeq] at hs1'
        have heqU : C a * (X 0 + C b) * ((X 1 + C b) * U) =
            (C a * ((X 0 + C b) * (X 1 + C b))) * U := by ring
        rw [heqU] at hs1'
        have hsw := (isSymmetric_finTwo_iff _).mp hs1'
        have hfac_sym : swap2 (C a * ((X 0 + C b) * (X 1 + C b))) =
            C a * ((X 0 + C b) * (X 1 + C b)) := by
          simp only [map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one]; ring
        rw [map_mul, hfac_sym] at hsw
        have hfac_ne : C a * ((X 0 + C b) * (X 1 + C b)) ≠ (0 : MvPolynomial (Fin 2) K) := by
          intro h0
          have hev := congrArg (MvPolynomial.eval ![1 - b, 1 - b]) h0
          simp only [eval_mul, eval_add, eval_C, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, map_zero] at hev
          exact ha0 (by linear_combination hev)
        exact (isSymmetric_finTwo_iff U).mpr (mul_left_cancel₀ hfac_ne hsw)
      have hU0 : U = 0 := by
        set u : MvPolynomial (Fin 2) K := X 0 + C b
        set v : MvPolynomial (Fin 2) K := X 1 + C b
        set V : MvPolynomial (Fin 2) K := C a * U
        set S : MvPolynomial (Fin 2) K :=
          (C a * u) ^ 2 * That ^ 2 - C a * v * That * (X 0 - X 1)
        have hsub : X 0 - X 1 = u - v := by simp only [u, v]; ring
        have hW : C a * That = v * V + 1 := by
          rw [hT]; simp only [v, V]; linear_combination hca
        have hS_eq : S = u ^ 2 * v ^ 2 * V ^ 2 +
            (2 * u ^ 2 * v - u * v ^ 2 + v ^ 3) * V + (u ^ 2 - u * v + v ^ 2) := by
          calc S = u ^ 2 * (C a * That) ^ 2 - v * (C a * That) * (u - v) := by
                simp only [S, hsub]; ring
            _ = u ^ 2 * (v * V + 1) ^ 2 - v * (v * V + 1) * (u - v) := by rw [hW]
            _ = _ := by ring
        have hsw_u : swap2 u = v := by simp only [u, v, map_add, swap2_X_zero, swap2_C]
        have hsw_v : swap2 v = u := by simp only [u, v, map_add, swap2_X_one, swap2_C]
        have hsw_V : swap2 V = V := by
          simp only [V, map_mul, swap2_C, (isSymmetric_finTwo_iff U).mp hUsym]
        have hsw_S : swap2 S = v ^ 2 * u ^ 2 * V ^ 2 +
            (2 * v ^ 2 * u - v * u ^ 2 + u ^ 3) * V + (v ^ 2 - v * u + u ^ 2) := by
          rw [hS_eq]
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hsw_u, hsw_v, hsw_V]
        have hdiff : swap2 S - S = (X 0 - X 1) ^ 3 * (C a * U) := by
          rw [hsw_S, hS_eq, hsub]; simp only [V]; ring
        have h0 : swap2 S - S = 0 := sub_eq_zero.mpr ((isSymmetric_finTwo_iff S).mp hs2)
        rw [h0] at hdiff
        have hx01 : (X 0 - X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
          intro h; have := congrArg (MvPolynomial.eval ![1, 0]) h; simp at this
        have hca0 : (C a : MvPolynomial (Fin 2) K) ≠ 0 := by simp [ha0]
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left
          (pow_ne_zero 3 hx01))).resolve_left hca0
      rw [hU0, mul_zero, zero_add] at hT
      exact hT
  · rintro (⟨a, b, ha0, rfl, rfl⟩ | ⟨μ, _, rfl, hs1⟩)
    · have hu0 : univar0 (Polynomial.C a * (Polynomial.X + Polynomial.C b)) =
          C a * (X 0 + C b) := by
        simp [map_mul, map_add, univar0_C, univar0_X]
      have hu1 : univar1 (Polynomial.C a * (Polynomial.X + Polynomial.C b)) =
          C a * (X 1 + C b) := by
        simp [map_mul, map_add, univar1_C, univar1_X]
      have hca : (C a : MvPolynomial (Fin 2) K) * C a⁻¹ = 1 := by
        rw [← C_mul, mul_inv_cancel₀ ha0, C_1]
      have h1 : univar0 (Polynomial.C a * (Polynomial.X + Polynomial.C b)) * C a⁻¹ - X 0 =
          C b := by
        rw [hu0]; linear_combination (X 0 + C b) * hca
      have h2 : univar0 (Polynomial.C a * (Polynomial.X + Polynomial.C b)) ^ 2 * C a⁻¹ ^ 2 -
          univar1 (Polynomial.C a * (Polynomial.X + Polynomial.C b)) * C a⁻¹ * (X 0 - X 1) =
          X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2) := by
        rw [hu0, hu1]
        have hca2 : (C a : MvPolynomial (Fin 2) K) ^ 2 * C a⁻¹ ^ 2 = 1 := by
          rw [← mul_pow, hca, one_pow]
        simp only [C_pow]
        linear_combination (X 0 + C b) ^ 2 * hca2 - (X 1 + C b) * (X 0 - X 1) * hca
      refine ⟨by rw [h1]; exact IsSymmetric.C b, ?_⟩
      rw [h2, isSymmetric_finTwo_iff]
      simp only [map_add, map_sub, map_mul, map_pow, swap2_C, swap2_X_zero, swap2_X_one]; ring
    · refine ⟨hs1, ?_⟩
      set U : MvPolynomial (Fin 2) K := univar0 (Polynomial.C μ) * That - X 0
      have hU0 : univar0 (Polynomial.C μ) * That = X 0 + U := by simp [U]
      have hU1 : univar1 (Polynomial.C μ) * That = X 0 + U := by
        simpa [univar0_C, univar1_C] using hU0
      have hprod : univar0 (Polynomial.C μ) ^ 2 * That ^ 2 -
          univar1 (Polynomial.C μ) * That * (X 0 - X 1) = (X 0 + U) * (X 1 + U) := by
        linear_combination (univar0 (Polynomial.C μ) * That + X 0 + U) * hU0 -
          (X 0 - X 1) * hU1
      rw [hprod, isSymmetric_finTwo_iff]
      simp only [map_mul, map_add, swap2_X_zero, swap2_X_one, (isSymmetric_finTwo_iff U).mp hs1]
      ring

private lemma isSymmetric_swap2_iff {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    (swap2 p).IsSymmetric ↔ p.IsSymmetric := by
  rw [isSymmetric_finTwo_iff, isSymmetric_finTwo_iff, swap2_swap2, eq_comm]

/-- **Remark (`\ref{Qdegen}`, dual degree bound)**: If `univar1 r * That + X 1` is symmetric,
then `r.natDegree ≤ 1`. -/
theorem fromsym_right_natDegree_le_one (r : Polynomial K) (That : MvPolynomial (Fin 2) K)
    (hsym : (univar1 r * That + X 1).IsSymmetric) : r.natDegree ≤ 1 := by
  have h1 : (univar0 r * (-swap2 That) - X 0).IsSymmetric := by
    have hsw : swap2 (univar1 r * That + X 1) = -(univar0 r * (-swap2 That) - X 0) := by
      simp only [map_add, map_mul, swap2_univar1, swap2_X_one]; ring
    have hsym' := (isSymmetric_swap2_iff _).mpr hsym
    rw [hsw] at hsym'
    simpa [sub_eq_add_neg] using hsym'.neg
  exact fromsym_natDegree_le_one r (-swap2 That) h1

/-- **Remark (`\ref{Qdegen}`, dual `fromsym`)**: Over a field `K`, `univar1 r * That + X 1` and
`univar1 r ^ 2 * That ^ 2 - univar0 r * That * (X 0 - X 1)` are both symmetric iff either
`r = -(C a * (X + C b))` with `a ≠ 0` and `That = C a⁻¹`, or `r = C μ` with `μ ≠ 0` and
`univar1 r * That + X 1` is symmetric. -/
theorem fromsym_right (r : Polynomial K) (That : MvPolynomial (Fin 2) K) :
    ((univar1 r * That + X 1).IsSymmetric ∧
      (univar1 r ^ 2 * That ^ 2 - univar0 r * That * (X 0 - X 1)).IsSymmetric) ↔
      (∃ a b : K, a ≠ 0 ∧ r = -(Polynomial.C a * (Polynomial.X + Polynomial.C b)) ∧
        That = C a⁻¹) ∨
      (∃ μ : K, μ ≠ 0 ∧ r = Polynomial.C μ ∧ (univar1 r * That + X 1).IsSymmetric) := by
  have hsw1 : swap2 (univar1 r * That + X 1) = -(univar0 r * (-swap2 That) - X 0) := by
    simp only [map_add, map_mul, swap2_univar1, swap2_X_one]; ring
  have h1_iff : (univar1 r * That + X 1).IsSymmetric ↔
      (univar0 r * (-swap2 That) - X 0).IsSymmetric := by
    rw [← isSymmetric_swap2_iff, hsw1]
    exact ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩
  have hsw2 : swap2 (univar1 r ^ 2 * That ^ 2 - univar0 r * That * (X 0 - X 1)) =
      univar0 r ^ 2 * (-swap2 That) ^ 2 - univar1 r * (-swap2 That) * (X 0 - X 1) := by
    simp only [map_sub, map_mul, map_pow, swap2_univar1, swap2_univar0, swap2_X_zero, swap2_X_one]
    ring
  have h2_iff : (univar1 r ^ 2 * That ^ 2 - univar0 r * That * (X 0 - X 1)).IsSymmetric ↔
      (univar0 r ^ 2 * (-swap2 That) ^ 2 -
        univar1 r * (-swap2 That) * (X 0 - X 1)).IsSymmetric := by
    rw [← isSymmetric_swap2_iff, hsw2]
  rw [h1_iff, h2_iff, fromsym r (-swap2 That)]
  constructor
  · rintro (⟨a, b, ha0, hr, hT⟩ | ⟨μ, hμ0, hr, hs⟩)
    · refine Or.inl ⟨-a, b, neg_ne_zero.mpr ha0, by rw [hr, map_neg]; ring, ?_⟩
      have hsw := congrArg swap2 hT
      rw [map_neg, swap2_swap2, swap2_C] at hsw
      have h' : That = -C a⁻¹ := by linear_combination -hsw
      rw [h', ← map_neg, inv_neg]
    · exact Or.inr ⟨μ, hμ0, hr, hs⟩
  · rintro (⟨a, b, ha0, hr, hT⟩ | ⟨μ, hμ0, hr, hs⟩)
    · exact Or.inl ⟨-a, b, neg_ne_zero.mpr ha0, by rw [hr, map_neg]; ring,
        by rw [hT, swap2_C, inv_neg, map_neg]⟩
    · exact Or.inr ⟨μ, hμ0, hr, hs⟩

end FromSym

section EqSymProd

/-- **Lemma (`\ref{eqsymprod}`)**: Over a field `K`, if nonzero polynomials `T, Q0` are both
divisible by `X 0 - X 1` and satisfy `T * swap2 T = Q0 * swap2 Q0`, then there exist `φ, ψ`
such that `T = φ * ψ` and `Q0 = φ * swap2 ψ`. -/
theorem eqsymprod {K : Type*} [Field K] {T Q0 : MvPolynomial (Fin 2) K}
    (hT0 : T ≠ 0) (hQ0 : Q0 ≠ 0)
    (hdT : (X 0 - X 1) ∣ T) (hdQ : (X 0 - X 1) ∣ Q0)
    (heq : T * swap2 T = Q0 * swap2 Q0) :
    ∃ φ ψ : MvPolynomial (Fin 2) K, T = φ * ψ ∧ Q0 = φ * swap2 ψ := by
  let _ : NormalizationMonoid (MvPolynomial (Fin 2) K) := Classical.arbitrary _
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin 2) K) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  set φt := gcd T Q0
  have hφt0 : φt ≠ 0 := gcd_ne_zero_of_left hT0
  have hdφt : (X 0 - X 1) ∣ φt := dvd_gcd hdT hdQ
  obtain ⟨ψt, hT⟩ := gcd_dvd_left T Q0
  obtain ⟨η, hQ⟩ := gcd_dvd_right T Q0
  have hunit_gcd : IsUnit (gcd ψt η) := isUnit_gcd_of_eq_mul_gcd hT hQ hφt0
  have hη0 : η ≠ 0 := fun h0 ↦ hQ0 (by rw [hQ, h0, mul_zero])
  have hswφt0 : swap2 φt ≠ 0 := fun h0 ↦ hφt0 (by simpa using congrArg swap2 h0)
  have hswη0 : swap2 η ≠ 0 := fun h0 ↦ hη0 (by simpa using congrArg swap2 h0)
  have hprod : ψt * swap2 ψt = η * swap2 η := by
    have hmul : (φt * swap2 φt) * (ψt * swap2 ψt) = (φt * swap2 φt) * (η * swap2 η) := by
      calc (φt * swap2 φt) * (ψt * swap2 ψt) = (φt * ψt) * swap2 (φt * ψt) := by
            rw [map_mul]; ring
        _ = T * swap2 T := by rw [← hT]
        _ = Q0 * swap2 Q0 := heq
        _ = (φt * η) * swap2 (φt * η) := by rw [hQ]
        _ = (φt * swap2 φt) * (η * swap2 η) := by rw [map_mul]; ring
    exact mul_left_cancel₀ (mul_ne_zero hφt0 hswφt0) hmul
  have hdvd2 : η ∣ swap2 ψt := by
    have h1 : η ∣ ψt * swap2 ψt := ⟨swap2 η, hprod⟩
    have h2 : η ∣ gcd η ψt * swap2 ψt := dvd_gcd_mul_of_dvd_mul h1
    have hu2 : IsUnit (gcd η ψt) := (gcd_comm' ψt η).isUnit_iff.mp hunit_gcd
    exact h2.trans ((mul_dvd_mul hu2.dvd dvd_rfl).trans (by rw [one_mul]))
  obtain ⟨δ, hδ⟩ := hdvd2
  have hε_eq : δ * swap2 δ = 1 := by
    have hmul : (η * swap2 η) * (δ * swap2 δ) = (η * swap2 η) * 1 := by
      calc (η * swap2 η) * (δ * swap2 δ) = (η * δ) * swap2 (η * δ) := by
            rw [map_mul]; ring
        _ = swap2 ψt * ψt := by rw [← hδ, swap2_swap2]
        _ = (η * swap2 η) * 1 := by rw [mul_comm, hprod, mul_one]
    exact mul_left_cancel₀ (mul_ne_zero hη0 hswη0) hmul
  have hδ0 : δ ≠ 0 := fun h0 ↦ by simp [h0] at hε_eq
  have huδ : IsUnit δ := ⟨⟨δ, swap2 δ, hε_eq, mul_comm δ _ ▸ hε_eq⟩, rfl⟩
  have htdδ : δ.totalDegree = 0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hδ0).mp huδ
  have hc : δ = C (δ.coeff 0) := (totalDegree_eq_zero_iff_eq_C (p := δ)).mp htdδ
  set c := δ.coeff 0
  have hc_sq : c ^ 2 = 1 := by
    have h1 : (C (c ^ 2) : MvPolynomial (Fin 2) K) = C 1 := by
      rw [C_pow, sq]
      nth_rw 2 [← swap2_C c]
      rw [← hc]
      simpa [C_1] using hε_eq
    simpa using congrArg MvPolynomial.constantCoeff h1
  have hpm : c = 1 ∨ c = -1 := by
    have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc_sq
    rcases mul_eq_zero.mp hfac with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
  rcases hpm with hc1 | hcm1
  · refine ⟨φt, ψt, hT, ?_⟩
    rw [hQ, hδ, hc, hc1, C_1, mul_one]
  · obtain ⟨φ, hφ⟩ := hdφt
    dsimp only [φt] at hφ
    refine ⟨φ, (X 0 - X 1) * ψt, ?_, ?_⟩
    · rw [hT, hφ]; ring
    · rw [hQ, hφ, map_mul, hδ, hc, hcm1, map_sub, swap2_X_zero, swap2_X_one]
      have hCm1 : (C (-1 : K) : MvPolynomial (Fin 2) K) = -1 := by simp
      rw [hCm1]; ring

end EqSymProd

section QuadSym

variable {K : Type*} [Field K]

/-- Quadratic factorization of $x^2 - xy + y^2 + b(x + y) + b^2$ over `K` whenever
`ζ ^ 2 - ζ + 1 = 0`. -/
theorem quadSym_eq_mul_of_root (b ζ : K) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2) :
      MvPolynomial (Fin 2) K) =
      (C ζ * X 0 + C (1 - ζ) * X 1 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b) := by
  have h1 : (C (ζ * (1 - ζ)) : MvPolynomial (Fin 2) K) = 1 := by
    have h : ζ * (1 - ζ) = 1 := by linear_combination -hζ
    rw [h, C_1]
  have h2 : (C (ζ ^ 2 + (1 - ζ) ^ 2) : MvPolynomial (Fin 2) K) = -1 := by
    have h : ζ ^ 2 + (1 - ζ) ^ 2 = -1 := by linear_combination 2 * hζ
    rw [h, map_neg, C_1]
  calc (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2) :
        MvPolynomial (Fin 2) K) =
        C (ζ * (1 - ζ)) * X 0 ^ 2 + C (ζ ^ 2 + (1 - ζ) ^ 2) * X 0 * X 1 +
          C (ζ * (1 - ζ)) * X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2) := by
        rw [h1, h2]; ring
    _ = (C ζ * X 0 + C (1 - ζ) * X 1 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b) := by
        simp only [map_add, map_sub, map_mul, map_pow, C_1]; ring

private noncomputable def shiftB (b : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + C b, X 1 + C b])
    (MvPolynomial.aeval ![X 0 - C b, X 1 - C b])
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)

private lemma shiftB_X_zero (b : K) : shiftB b (X 0) = X 0 + C b := by
  change (MvPolynomial.aeval ![X 0 + C b, X 1 + C b]) (X 0) = X 0 + C b; simp

private lemma shiftB_X_one (b : K) : shiftB b (X 1) = X 1 + C b := by
  change (MvPolynomial.aeval ![X 0 + C b, X 1 + C b]) (X 1) = X 1 + C b; simp

private lemma shiftB_C (b c : K) : shiftB b (C c) = C c := by
  change (shiftB b).toAlgHom (C c) = C c
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

private lemma shiftB_swap2 (b : K) (p : MvPolynomial (Fin 2) K) :
    swap2 (shiftB b p) = shiftB b (swap2 p) := by
  have hhom : swap2.comp (shiftB b).toAlgHom = (shiftB b).toAlgHom.comp swap2 := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i <;> simp [shiftB_X_zero, shiftB_X_one, swap2_X_zero, swap2_X_one]
  exact DFunLike.congr_fun hhom p

private lemma totalDegree_le_one_decomp {p : MvPolynomial (Fin 2) K}
    (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + C (p.coeff (Finsupp.single 0 1)) * X 0 +
      C (p.coeff (Finsupp.single 1 1)) * X 1 := by
  ext d
  set q : MvPolynomial (Fin 2) K :=
    C (p.coeff 0) + C (p.coeff (Finsupp.single 0 1)) * X 0 +
      C (p.coeff (Finsupp.single 1 1)) * X 1
  have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
    ext i; fin_cases i <;> simp
  have hq : q = C (p.coeff 0) * X 0 ^ 0 * X 1 ^ 0 +
      C (p.coeff (Finsupp.single 0 1)) * X 0 ^ 1 * X 1 ^ 0 +
      C (p.coeff (Finsupp.single 1 1)) * X 0 ^ 0 * X 1 ^ 1 := by
    simp [q]
  have hqc : q.coeff d =
      (if (0 : ℕ) = d 0 ∧ 0 = d 1 then p.coeff 0 else 0) +
      (if (1 : ℕ) = d 0 ∧ 0 = d 1 then p.coeff (Finsupp.single 0 1) else 0) +
      (if (0 : ℕ) = d 0 ∧ 1 = d 1 then p.coeff (Finsupp.single 1 1) else 0) := by
    conv_lhs => rw [hq, hd_eq]
    simp only [coeff_add', coeff_C_mul_X_pow]
  rw [hqc]
  by_cases hsum : d 0 + d 1 ≤ 1
  · have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hd0 : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hd0]
    · have hd10 : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hd10]
    · have hd01 : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hd01]
  · have hnmem : d ∉ p.support := by
      intro hmem
      have hle : d.sum (fun _ e ↦ e) ≤ 1 := (le_totalDegree hmem).trans hp
      have hsumd : d.sum (fun _ e ↦ e) = d 0 + d 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      rw [hsumd] at hle
      omega
    rw [notMem_support_iff.mp hnmem]
    simp [show ¬(0 = d 0 ∧ 0 = d 1) by omega,
      show ¬(1 = d 0 ∧ 0 = d 1) by omega, show ¬(0 = d 0 ∧ 1 = d 1) by omega]

private lemma quadSym0_ne_zero :
    (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) K) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
  simp at hev

private lemma quadSym0_totalDegree :
    (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) K).totalDegree = 2 := by
  apply le_antisymm
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_pow _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_pow _ _).trans (by simp)
  · have hrew : (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) K) =
        C 1 * X 0 ^ 2 * X 1 ^ 0 - C 1 * X 0 ^ 1 * X 1 ^ 1 + C 1 * X 0 ^ 0 * X 1 ^ 2 := by
      simp
    have hc : (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) K).coeff
        (Finsupp.single 0 2) = 1 := by
      have h0 : (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) K).coeff
          (Finsupp.single 0 2 + Finsupp.single 1 0) = 1 := by
        rw [hrew, coeff_add', coeff_sub',
          coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
        simp
      simpa using h0
    have hmem : Finsupp.single (0 : Fin 2) 2 ∈
        (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) K).support := by
      rw [mem_support_iff, hc]; exact one_ne_zero
    have hle := le_totalDegree hmem
    rwa [Finsupp.sum_single_index rfl] at hle

private lemma quadSym0_irreducible_of_no_root
    (hno : ¬∃ ζ : K, ζ ^ 2 - ζ + 1 = 0) :
    Irreducible (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) K) := by
  set R0 : MvPolynomial (Fin 2) K := X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2
  have hR0_ne : R0 ≠ 0 := quadSym0_ne_zero
  have hR0_deg : R0.totalDegree = 2 := quadSym0_totalDegree
  refine ⟨fun hu ↦ by have := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hR0_ne).mp hu; omega,
    fun p q hpq ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hnp, hnq⟩ := hnot
  have hp0 : p ≠ 0 := fun h0 ↦ hR0_ne (by rw [hpq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 ↦ hR0_ne (by rw [hpq, h0, mul_zero])
  have hp_pos : 1 ≤ p.totalDegree := by
    by_contra hle; exact hnp ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hp0).mpr (by omega))
  have hq_pos : 1 ≤ q.totalDegree := by
    by_contra hle; exact hnq ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hq0).mpr (by omega))
  have hsum : p.totalDegree + q.totalDegree = 2 := by
    rw [← totalDegree_mul_of_isDomain hp0 hq0, ← hpq, hR0_deg]
  have hp_eq := totalDegree_le_one_decomp (show p.totalDegree ≤ 1 by omega)
  have hq_eq := totalDegree_le_one_decomp (show q.totalDegree ≤ 1 by omega)
  set ev0 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := MvPolynomial.aeval ![Polynomial.X, 0]
  have hev := congrArg ev0 hpq
  have hevR0 : ev0 R0 = Polynomial.X ^ 2 := by simp [R0, ev0]
  have hevp : ev0 p = Polynomial.C (p.coeff 0) +
      Polynomial.C (p.coeff (Finsupp.single 0 1)) * Polynomial.X := by
    conv_lhs => rw [hp_eq]; simp [ev0]
  have hevq : ev0 q = Polynomial.C (q.coeff 0) +
      Polynomial.C (q.coeff (Finsupp.single 0 1)) * Polynomial.X := by
    conv_lhs => rw [hq_eq]; simp [ev0]
  rw [map_mul, hevR0, hevp, hevq] at hev
  have hc0 := congrArg (fun u : Polynomial K ↦ u.coeff 0) hev
  have hc1 := congrArg (fun u : Polynomial K ↦ u.coeff 1) hev
  have hc2 := congrArg (fun u : Polynomial K ↦ u.coeff 2) hev
  simp only [Polynomial.coeff_X_pow, add_mul, mul_add, ← Polynomial.C_mul, mul_assoc,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_zero,
    Polynomial.coeff_C_succ, Polynomial.coeff_X, zero_add] at hc0 hc1 hc2
  have hc2' : (1 : K) = p.coeff (Finsupp.single 0 1) * q.coeff (Finsupp.single 0 1) := by
    simpa [← sq, Polynomial.coeff_X_pow] using hc2
  have ha1 : p.coeff (Finsupp.single 0 1) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by rw [hc2', h0, zero_mul])
  have hb1 : q.coeff (Finsupp.single 0 1) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by rw [hc2', h0, mul_zero])
  have ha0 : p.coeff 0 = 0 := by
    by_contra ha0_ne
    have hc0' : 0 = p.coeff 0 * q.coeff 0 := by simpa using hc0
    have hb0 : q.coeff 0 = 0 := (mul_eq_zero.mp hc0'.symm).resolve_left ha0_ne
    have hc1' : 0 = p.coeff (Finsupp.single 0 1) * q.coeff 0 +
        p.coeff 0 * q.coeff (Finsupp.single 0 1) := by simpa using hc1
    rw [hb0, mul_zero, zero_add] at hc1'
    exact (mul_eq_zero.mp hc1'.symm).elim ha0_ne hb1
  set ζ : K := -(p.coeff (Finsupp.single 1 1) / p.coeff (Finsupp.single 0 1))
  have hp_root : p.eval ![ζ, 1] = 0 := by
    conv_lhs => rw [hp_eq]
    simp only [eval_add, eval_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      ha0, zero_add, ζ]
    field_simp [ha1]; ring
  have hR0_root := congrArg (MvPolynomial.eval ![ζ, 1]) hpq
  rw [eval_mul, hp_root, zero_mul] at hR0_root
  simp only [R0, eval_add, eval_sub, eval_pow, eval_mul, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, one_pow] at hR0_root
  exact hno ⟨ζ, hR0_root⟩

/-- **Proposition (`\ref{degenQ}`, non-existence of `ζ`)**: If no root of `ζ ^ 2 - ζ + 1 = 0`
exists in `K`, then `X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2)` is
irreducible in `MvPolynomial (Fin 2) K`. -/
theorem quadSym_irreducible_of_no_root (b : K) (hno : ¬∃ ζ : K, ζ ^ 2 - ζ + 1 = 0) :
    Irreducible (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2) :
      MvPolynomial (Fin 2) K) := by
  have himg : shiftB b (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2) =
      X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2) := by
    simp only [map_add, map_sub, map_pow, map_mul, shiftB_X_zero, shiftB_X_one]
    ring
  rw [← himg]
  exact (quadSym0_irreducible_of_no_root hno).map (shiftB b).toRingEquiv

private lemma quadSym0_rem_factor {a : K} (ha : a ≠ 0) {ζ : K} (hζ : ζ ^ 2 - ζ + 1 = 0)
    {Q' : MvPolynomial (Fin 2) K}
    (hQ' : Q' * swap2 Q' =
      C (a ^ 2) * ((C ζ * X 0 + C (1 - ζ) * X 1) * (C (1 - ζ) * X 0 + C ζ * X 1))) :
    ∃ c : K, Q' = C c * (C ζ * X 0 + C (1 - ζ) * X 1) ∨
      Q' = C c * (C (1 - ζ) * X 0 + C ζ * X 1) := by
  set L₁ : MvPolynomial (Fin 2) K := C ζ * X 0 + C (1 - ζ) * X 1
  set L₂ : MvPolynomial (Fin 2) K := C (1 - ζ) * X 0 + C ζ * X 1
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  have hL₁_deg : L₁.totalDegree = 1 := by
    have h' := totalDegree_linear_eq_one (α := ζ) (β := 1 - ζ) (γ := 0) (Or.inl hζ0)
    simpa [L₁] using h'
  have hL₂_deg : L₂.totalDegree = 1 := by
    have h1ζ0 : 1 - ζ ≠ 0 := fun h0 ↦ by
      have h1 : ζ = 1 := by linear_combination -h0
      simp [h1] at hζ
    have h' := totalDegree_linear_eq_one (α := 1 - ζ) (β := ζ) (γ := 0) (Or.inl h1ζ0)
    simpa [L₂] using h'
  have hL₁_irr : Irreducible L₁ := irreducible_of_totalDegree_eq_one_field hL₁_deg
  have hL₁_pr : Prime L₁ := irreducible_iff_prime.mp hL₁_irr
  have hR0_fac : L₁ * L₂ = X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 := by
    simpa [L₁, L₂] using (quadSym_eq_mul_of_root 0 ζ hζ).symm
  have hne : C (a ^ 2) * (L₁ * L₂) ≠ 0 := by
    rw [hR0_fac]; exact mul_ne_zero (by simp [ha]) quadSym0_ne_zero
  have hQ'0 : Q' ≠ 0 := fun h0 ↦ hne (by rw [← hQ', h0, zero_mul])
  have hswQ'0 : swap2 Q' ≠ 0 := fun h0 ↦ hne (by rw [← hQ', h0, mul_zero])
  have htd_sw : (swap2 Q').totalDegree = Q'.totalDegree := by
    apply le_antisymm
    · rw [swap2_def]; exact totalDegree_rename_le _ _
    · calc Q'.totalDegree = (swap2 (swap2 Q')).totalDegree := by rw [swap2_swap2]
        _ ≤ (swap2 Q').totalDegree := by rw [swap2_def]; exact totalDegree_rename_le _ _
  have htd_rhs : (C (a ^ 2) * (L₁ * L₂)).totalDegree = 2 := by
    rw [hR0_fac, totalDegree_mul_of_isDomain (by simp [ha]) quadSym0_ne_zero, totalDegree_C,
      zero_add, quadSym0_totalDegree]
  have htdQ' : Q'.totalDegree = 1 := by
    have h1 := congrArg MvPolynomial.totalDegree hQ'
    rw [totalDegree_mul_of_isDomain hQ'0 hswQ'0, htd_sw, htd_rhs] at h1
    omega
  have hdvd1 : L₁ ∣ Q' * swap2 Q' := ⟨C (a ^ 2) * L₂, by rw [hQ']; ring⟩
  have hswL₁ : swap2 L₁ = L₂ := by
    simp only [L₁, L₂, map_add, map_mul, swap2_C, swap2_X_zero, swap2_X_one]; ring
  rcases hL₁_pr.dvd_or_dvd hdvd1 with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hu0 : u ≠ 0 := fun h0 ↦ hQ'0 (by rw [hu, h0, mul_zero])
    have h1 : Q'.totalDegree = L₁.totalDegree + u.totalDegree := by
      rw [hu]; exact totalDegree_mul_of_isDomain hL₁_pr.ne_zero hu0
    rw [htdQ', hL₁_deg] at h1
    have hc : u = C (u.coeff 0) := (totalDegree_eq_zero_iff_eq_C (p := u)).mp (by omega)
    exact ⟨u.coeff 0, Or.inl (by rw [hu, mul_comm]; nth_rw 1 [hc])⟩
  · have hsw := congrArg swap2 hu
    rw [swap2_swap2, map_mul, hswL₁] at hsw
    have hswu0 : swap2 u ≠ 0 := fun h0 ↦ hQ'0 (by rw [hsw, h0, mul_zero])
    have h1 : Q'.totalDegree = L₂.totalDegree + (swap2 u).totalDegree := by
      rw [hsw]; exact totalDegree_mul_of_isDomain (by intro h0; simp [h0] at hL₂_deg) hswu0
    rw [htdQ', hL₂_deg] at h1
    have hc : swap2 u = C ((swap2 u).coeff 0) :=
      (totalDegree_eq_zero_iff_eq_C (p := swap2 u)).mp (by omega)
    exact ⟨(swap2 u).coeff 0, Or.inr (by rw [hsw, mul_comm]; nth_rw 1 [hc])⟩

private lemma quadSym0_prod_classification {a : K} (ha : a ≠ 0) (Q0 : MvPolynomial (Fin 2) K)
    (hprod : Q0 * swap2 Q0 =
      C (a ^ 2) * X 0 * X 1 * (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2))
    (hdvd : (X 0 - X 1) ∣ C a * X 0 ^ 2 - Q0) :
    ∃ ζ : K, ζ ^ 2 - ζ + 1 = 0 ∧
      (Q0 = C a * X 0 * (C ζ * X 0 + C (1 - ζ) * X 1) ∨
       Q0 = C a * X 0 * (C (1 - ζ) * X 0 + C ζ * X 1) ∨
       Q0 = C a * X 1 * (C ζ * X 0 + C (1 - ζ) * X 1) ∨
       Q0 = C a * X 1 * (C (1 - ζ) * X 0 + C ζ * X 1)) := by
  set R0 : MvPolynomial (Fin 2) K := X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2
  have hzeta : ∃ ζ : K, ζ ^ 2 - ζ + 1 = 0 := by
    by_contra hno
    have hR0_irr : Irreducible R0 := quadSym0_irreducible_of_no_root hno
    have hR0_pr : Prime R0 := irreducible_iff_prime.mp hR0_irr
    have hR0_dvd_prod : R0 ∣ Q0 * swap2 Q0 := ⟨C (a ^ 2) * X 0 * X 1, by rw [hprod]; ring⟩
    have hR0_sym : swap2 R0 = R0 := by
      simp only [R0, map_add, map_sub, map_pow, map_mul, swap2_X_zero, swap2_X_one]; ring
    have hR0_both : R0 ∣ Q0 ∧ R0 ∣ swap2 Q0 := by
      rcases hR0_pr.dvd_or_dvd hR0_dvd_prod with h | h
      · exact ⟨h, by have hs := map_dvd swap2 h; rwa [hR0_sym] at hs⟩
      · exact ⟨by have hs := map_dvd swap2 h; rwa [hR0_sym, swap2_swap2] at hs, h⟩
    have hsq_dvd : R0 * R0 ∣ C (a ^ 2) * X 0 * X 1 * R0 := by
      rw [← hprod]; exact mul_dvd_mul hR0_both.1 hR0_both.2
    obtain ⟨u, hu⟩ := (mul_dvd_mul_iff_right quadSym0_ne_zero).mp hsq_dvd
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hu
      have hev := congrArg (MvPolynomial.eval ![1, 1]) hu
      simp only [eval_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
        map_zero] at hev
      exact pow_ne_zero 2 ha hev
    have htd_lhs : (C (a ^ 2) * X 0 * X 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 2 := by
      refine (totalDegree_mul (C (a ^ 2) * X 0) (X 1)).trans ?_
      refine (add_le_add (totalDegree_mul (C (a ^ 2)) (X 0)) le_rfl).trans ?_
      rw [totalDegree_C, totalDegree_X, totalDegree_X]
    have htd_u : u.totalDegree = 0 := by
      have h1 := congrArg MvPolynomial.totalDegree hu
      rw [totalDegree_mul_of_isDomain quadSym0_ne_zero hu0, quadSym0_totalDegree] at h1
      omega
    have hc : u = C (u.coeff 0) := (totalDegree_eq_zero_iff_eq_C (p := u)).mp htd_u
    rw [hc] at hu
    have hev10 := congrArg (MvPolynomial.eval ![1, 0]) hu
    simp only [R0, eval_mul, eval_C, eval_X, eval_add, eval_sub, eval_pow,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero, one_mul] at hev10
    have hc0 : u.coeff 0 = 0 := hev10.symm
    rw [hc0, C_0, mul_zero] at hu
    have hev11 := congrArg (MvPolynomial.eval ![1, 1]) hu
    simp [ha] at hev11
  obtain ⟨ζ, hζ⟩ := hzeta
  refine ⟨ζ, hζ, ?_⟩
  set L₁ : MvPolynomial (Fin 2) K := C ζ * X 0 + C (1 - ζ) * X 1
  set L₂ : MvPolynomial (Fin 2) K := C (1 - ζ) * X 0 + C ζ * X 1
  have hR0_fac : R0 = L₁ * L₂ := by simpa [R0, L₁, L₂] using quadSym_eq_mul_of_root 0 ζ hζ
  have hX0_pr : Prime (X 0 : MvPolynomial (Fin 2) K) :=
    irreducible_iff_prime.mp (irreducible_of_totalDegree_eq_one_field (by simp))
  have hX01ne : (X 0 * X 1 : MvPolynomial (Fin 2) K) ≠ 0 := mul_ne_zero (by simp) (by simp)
  have hdvdX0 : (X 0 : MvPolynomial (Fin 2) K) ∣ Q0 * swap2 Q0 :=
    ⟨C (a ^ 2) * X 1 * R0, by rw [hprod]; ring⟩
  have hcases_Q' : ∃ Q' : MvPolynomial (Fin 2) K,
      Q' * swap2 Q' = C (a ^ 2) * (L₁ * L₂) ∧ (Q0 = X 0 * Q' ∨ Q0 = X 1 * Q') := by
    have step : ∀ {x Q' : MvPolynomial (Fin 2) K}, x = X 0 ∨ x = X 1 → Q0 = x * Q' →
        Q' * swap2 Q' = C (a ^ 2) * (L₁ * L₂) := by
      intro x Q' hx hQ'
      have hxsw : x * swap2 x = X 0 * X 1 := by
        rcases hx with rfl | rfl <;> simp [mul_comm]
      have hmul : (X 0 * X 1) * (Q' * swap2 Q') = (X 0 * X 1) * (C (a ^ 2) * (L₁ * L₂)) := by
        calc (X 0 * X 1) * (Q' * swap2 Q') = (x * swap2 x) * (Q' * swap2 Q') := by rw [hxsw]
          _ = (x * Q') * swap2 (x * Q') := by rw [map_mul]; ring
          _ = Q0 * swap2 Q0 := by rw [← hQ']
          _ = (X 0 * X 1) * (C (a ^ 2) * (L₁ * L₂)) := by rw [hprod, hR0_fac]; ring
      exact mul_left_cancel₀ hX01ne hmul
    rcases hX0_pr.dvd_or_dvd hdvdX0 with ⟨Q', hQ'⟩ | hswX0
    · exact ⟨Q', step (Or.inl rfl) hQ', Or.inl hQ'⟩
    · have hX1Q0 : (X 1 : MvPolynomial (Fin 2) K) ∣ Q0 := by
        simpa [swap2_swap2] using map_dvd swap2 hswX0
      obtain ⟨Q', hQ'⟩ := hX1Q0
      exact ⟨Q', step (Or.inr rfl) hQ', Or.inr hQ'⟩
  obtain ⟨Q', hQ'prod, hQ0_branch⟩ := hcases_Q'
  obtain ⟨c, hc⟩ := quadSym0_rem_factor ha hζ hQ'prod
  have hca : c = a := by
    obtain ⟨q, hq⟩ := hdvd
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : K))) hq
    have hQ'_eval : Q'.eval (fun _ : Fin 2 ↦ (1 : K)) = c := by
      rcases hc with h | h <;> simp [h]
    have hQ0_eval : Q0.eval (fun _ : Fin 2 ↦ (1 : K)) = c := by
      rcases hQ0_branch with h | h <;> simp [h, hQ'_eval]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_self, zero_mul, one_pow,
      mul_one, hQ0_eval] at hev
    exact (sub_eq_zero.mp hev).symm
  subst hca
  rcases hQ0_branch with h0 | h1 <;> rcases hc with hL1 | hL2
  · left; rw [h0, hL1]; ring
  · right; left; rw [h0, hL2]; ring
  · right; right; left; rw [h1, hL1]; ring
  · right; right; right; rw [h1, hL2]; ring

/-- **Proposition (`\ref{degenQ}`, Case (2) factor classification)**: Over a field `K`, if
`a ≠ 0`, `Q0 * swap2 Q0 = C (a ^ 2) * (X 0 + C b) * (X 1 + C b) * (X 0 ^ 2 - X 0 * X 1 +
X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2))`, and `(X 0 - X 1) ∣ C a * (X 0 + C b) ^ 2 - Q0`,
then there exists `ζ : K` with `ζ ^ 2 - ζ + 1 = 0` and `Q0` equals one of the four explicit
factored products. -/
theorem quadSym_prod_classification {a b : K} (ha : a ≠ 0) (Q0 : MvPolynomial (Fin 2) K)
    (hprod : Q0 * swap2 Q0 = C (a ^ 2) * (X 0 + C b) * (X 1 + C b) *
      (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2)))
    (hdvd : (X 0 - X 1) ∣ C a * (X 0 + C b) ^ 2 - Q0) :
    ∃ ζ : K, ζ ^ 2 - ζ + 1 = 0 ∧
      (Q0 = C a * (X 0 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b) ∨
       Q0 = C a * (X 0 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b) ∨
       Q0 = C a * (X 1 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b) ∨
       Q0 = C a * (X 1 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)) := by
  set Q0' : MvPolynomial (Fin 2) K := (shiftB b).symm Q0
  have hQ0_eq : Q0 = shiftB b Q0' := by simp [Q0']
  have himg_prod : shiftB b (C (a ^ 2) * X 0 * X 1 * (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2)) =
      C (a ^ 2) * (X 0 + C b) * (X 1 + C b) *
        (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2)) := by
    simp only [map_mul, map_add, map_sub, map_pow, shiftB_C, shiftB_X_zero, shiftB_X_one]
    ring
  have hprod' : Q0' * swap2 Q0' =
      C (a ^ 2) * X 0 * X 1 * (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2) := by
    apply (shiftB b).injective
    rw [map_mul, ← shiftB_swap2, ← hQ0_eq, himg_prod, hprod]
  have hdvd' : (X 0 - X 1) ∣ C a * X 0 ^ 2 - Q0' := by
    have himg_sub : shiftB b (X 0 - X 1) = X 0 - X 1 := by
      simp only [map_sub, shiftB_X_zero, shiftB_X_one]; ring
    have himg_T : shiftB b (C a * X 0 ^ 2 - Q0') = C a * (X 0 + C b) ^ 2 - Q0 := by
      simp only [map_sub, map_mul, map_pow, shiftB_C, shiftB_X_zero, ← hQ0_eq]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(shiftB b).symm q, (shiftB b).injective ?_⟩
    rw [map_mul, himg_T, himg_sub, AlgEquiv.apply_symm_apply, hq]
  obtain ⟨ζ, hζ, hopt⟩ := quadSym0_prod_classification ha Q0' hprod' hdvd'
  refine ⟨ζ, hζ, ?_⟩
  have hL1' : shiftB b (C ζ * X 0 + C (1 - ζ) * X 1) =
      C ζ * X 0 + C (1 - ζ) * X 1 + C b := by
    simp only [map_add, map_mul, shiftB_C, shiftB_X_zero, shiftB_X_one]
    simp only [C_sub, C_1]; ring
  have hL2' : shiftB b (C (1 - ζ) * X 0 + C ζ * X 1) =
      C (1 - ζ) * X 0 + C ζ * X 1 + C b := by
    simp only [map_add, map_mul, shiftB_C, shiftB_X_zero, shiftB_X_one]
    simp only [C_sub, C_1]; ring
  rcases hopt with h | h | h | h
  · left
    simpa only [← hQ0_eq, map_mul, shiftB_C, shiftB_X_zero, hL1'] using congrArg (shiftB b) h
  · right; left
    simpa only [← hQ0_eq, map_mul, shiftB_C, shiftB_X_zero, hL2'] using congrArg (shiftB b) h
  · right; right; left
    simpa only [← hQ0_eq, map_mul, shiftB_C, shiftB_X_one, hL1'] using congrArg (shiftB b) h
  · right; right; right
    simpa only [← hQ0_eq, map_mul, shiftB_C, shiftB_X_one, hL2'] using congrArg (shiftB b) h

/-- **Proposition (`\ref{degenQ}`, Case (2) converse & exact quotients)**: For any `ζ : K` with
`ζ ^ 2 - ζ + 1 = 0`, all four factored candidates for `Q0` satisfy the product equation and the
explicit `(X 0 - X 1)` quotient identities for `C a * (X 0 + C b) ^ 2 - Q0`. -/
theorem quadSym_prod_options_satisfy (a b ζ : K) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    let Q1 : MvPolynomial (Fin 2) K :=
      C a * (X 0 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)
    let Q2 : MvPolynomial (Fin 2) K :=
      C a * (X 0 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)
    let Q3 : MvPolynomial (Fin 2) K :=
      C a * (X 1 + C b) * (C ζ * X 0 + C (1 - ζ) * X 1 + C b)
    let Q4 : MvPolynomial (Fin 2) K :=
      C a * (X 1 + C b) * (C (1 - ζ) * X 0 + C ζ * X 1 + C b)
    let P : MvPolynomial (Fin 2) K :=
      C (a ^ 2) * (X 0 + C b) * (X 1 + C b) *
        (X 0 ^ 2 - X 0 * X 1 + X 1 ^ 2 + C b * X 0 + C b * X 1 + C (b ^ 2))
    (Q1 * swap2 Q1 = P ∧ Q2 * swap2 Q2 = P ∧ Q3 * swap2 Q3 = P ∧ Q4 * swap2 Q4 = P) ∧
      (C a * (X 0 + C b) ^ 2 - Q1 = (X 0 - X 1) * (C (a * (1 - ζ)) * (X 0 + C b)) ∧
       C a * (X 0 + C b) ^ 2 - Q2 = (X 0 - X 1) * (C (a * ζ) * (X 0 + C b)) ∧
       C a * (X 0 + C b) ^ 2 - Q3 =
         (X 0 - X 1) * (C a * (X 0 + C (1 - ζ) * X 1 + C ((2 - ζ) * b))) ∧
       C a * (X 0 + C b) ^ 2 - Q4 =
         (X 0 - X 1) * (C a * (X 0 + C ζ * X 1 + C ((1 + ζ) * b)))) := by
  intro Q1 Q2 Q3 Q4 P
  have hfac := quadSym_eq_mul_of_root b ζ hζ
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [P, Q1, Q2, Q3, Q4]; rw [hfac]
        simp only [map_mul, map_add, swap2_C, swap2_X_zero, swap2_X_one, C_pow]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Q1, C_sub, C_mul, C_1]; ring
    · simp only [Q2, C_sub, C_mul, C_1]; ring
    · simp only [Q3, C_sub, C_mul, C_1, map_ofNat]; ring
    · simp only [Q4, C_sub, C_mul, C_add, C_1]; ring

/-- **Proposition (`\ref{degenQ}`, characteristic 3 reduction)**: In characteristic `3`, any root
`ζ` of `ζ ^ 2 - ζ + 1 = 0` satisfies `ζ = -1` and `1 - ζ = -1`, collapsing the two conjugate
linear factors `C ζ * X 0 + C (1 - ζ) * X 1 + C b` and `C (1 - ζ) * X 0 + C ζ * X 1 + C b`
to `C b - X 0 - X 1`. -/
theorem quadSym_charThree_reduction (hchar : ringChar K = 3) (b ζ : K)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ζ = -1 ∧ 1 - ζ = -1 ∧
      (C ζ * X 0 + C (1 - ζ) * X 1 + C b : MvPolynomial (Fin 2) K) = C b - X 0 - X 1 ∧
      (C (1 - ζ) * X 0 + C ζ * X 1 + C b : MvPolynomial (Fin 2) K) = C b - X 0 - X 1 := by
  have h3 : (3 : K) = 0 := by
    have hnat := ringChar.Nat.cast_ringChar (R := K)
    rwa [hchar] at hnat
  have hsq : (ζ + 1) ^ 2 = 0 := by linear_combination hζ + ζ * h3
  have hζm1 : ζ = -1 := by linear_combination eq_zero_of_pow_eq_zero hsq
  have h1ζm1 : 1 - ζ = -1 := by linear_combination -hζm1 + h3
  refine ⟨hζm1, h1ζm1, ?_, ?_⟩ <;>
    · rw [h1ζm1, hζm1]; simp only [map_neg, C_1]; ring

end QuadSym

end VanishingQ0Criteria

end Papers.arxiv_2404_19395
