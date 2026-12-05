module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selime Beyza Özçevik, Abdullah Dertli,
   Savaş Karaahmetoğlu, "Fibonacci-Lucas Spinors Obtained from Hybrid Numbers", arXiv:2406.15393
   (v1), https://arxiv.org/abs/2406.15393v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15393.PolySpinor

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Witnesses for `arXiv:2406.15393v1`

This module provides compiling witnesses on the canonical carriers `QuaternionAlgebra.HybridNumber`,
`SplitComplex`, `HybridSpinor`, and `ℝ[X]` demonstrating each typographical discrepancy between
the literal expressions in `Manuscript.tex` (`arXiv:2406.15393v1`)
and the repaired statements formalized in `HybridSpinor.lean`, `FibLucasSpinor.lean`, and
`PolySpinor.lean`.

## Main declarations

* `Papers.arxiv_2406_15393.erratum_hybrid_unit_relation`: `I * H = I + eps ≠ eps + I ^ 2`.
* `Papers.arxiv_2406_15393.erratum_spinor_matrix_sign`: `(-hUnit • (spinorMatrix 1 * pauliH ℝ)) *ᵥ
  ![1, 0] ≠ chi ℝ 1`.
* `Papers.arxiv_2406_15393.erratum_spinorConjFibSpinor_sign`: the second component of
  `spinorConjFibSpinor ℝ 1` has hyperbolic part `1 = F_3 - F_2`, whereas `F_2 - F_3 = -1`.
* `Papers.arxiv_2406_15393.erratum_fibSpinor_gf_zero`: constant term of `fibSpinorSeries` at
  $x = 0$ is `fibSpinor ℝ 0 ≠ ![1 + 3 h, 1 + 5 h]`.
* `Papers.arxiv_2406_15393.erratum_lucasSpinor_gf_zero`: constant term of `lucasSpinorSeries`
  at $x = 0$ is `lucasSpinor ℝ 0 ≠ ![3 + 7 h, 3 + 11 h]`.
* `Papers.arxiv_2406_15393.erratum_fibPolySpinor_rec_one`: at $n = 1$,
  `fibPolySpinor ℝ 3 ≠ fibPolySpinor ℝ 2 + fibPolySpinor ℝ 1` (missing factor `X`).
* `Papers.arxiv_2406_15393.erratum_poly_identity_iii_sign`: at $n = 2$,
  `(X^2 + 4) • fibPolySpinor ℝ 2 ≠ lucasPolySpinor ℝ 3 + (-1 : ℝ[X]) ^ 3 • lucasPolySpinor ℝ 1`.

## Source correspondence

* `Manuscript.tex` lines 120, 186, 261, 339–342, 433–439, 548, 630.

## Formalization Notes

All items in this file document the source discrepancies listed in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2406_15393

open QuaternionAlgebra HybridNumber Polynomial
open scoped Matrix

/-- Section 2 (line 120): in `HybridNumber ℝ`, `I * H = I + eps`, which differs from
`eps + I ^ 2 = eps - 1`. -/
theorem erratum_hybrid_unit_relation :
    (I : HybridNumber ℝ) * H ≠ eps + I ^ 2 := by
  intro h
  have him : ((I : HybridNumber ℝ) * H).imI = ((eps + I ^ 2 : HybridNumber ℝ)).imI :=
    congrArg HybridNumber.imI h
  simp [sq] at him

/-- Section 3 (line 186): at $p = 1$, `(-hUnit • (spinorMatrix 1 * pauliH ℝ)) *ᵥ ![1, 0] =
-hUnit • chi ℝ 1 ≠ chi ℝ 1`. -/
theorem erratum_spinor_matrix_sign :
    (-(hUnit : SplitComplex ℝ) • (spinorMatrix (1 : HybridNumber ℝ) * pauliH ℝ)) *ᵥ
      ![(1 : SplitComplex ℝ), 0] ≠ chi ℝ 1 := by
  intro h
  have h0 :
      (((-(hUnit : SplitComplex ℝ) • (spinorMatrix (1 : HybridNumber ℝ) * pauliH ℝ)) *ᵥ
        ![(1 : SplitComplex ℝ), 0]) 0).re = (chi ℝ 1 0).re :=
    congrArg (fun s ↦ (s 0).re) h
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, QuadraticAlgebra.re_one]
    at h0

/-- Definition 4.1 (line 261): for $n = 1$, the imaginary part of `(spinorConjFibSpinor ℝ 1) 1` is
`(F_1 : ℝ) = 1 = F_3 - F_2`, whereas `F_2 - F_3 = -1`. -/
theorem erratum_spinorConjFibSpinor_sign :
    ((spinorConjFibSpinor ℝ 1) 1).im ≠ (Nat.fib 2 : ℝ) - (Nat.fib 3 : ℝ) := by
  have h3 : Nat.fib 3 = 2 := rfl
  simp [h3]
  norm_num

/-- Definition 4.1 (line 270): for $n = 1$, the real part of `(mateFibSpinor ℝ 1) 1` is
`-(F_1 : ℝ) = -1 = F_2 - F_3`, whereas `F_3 - F_2 = 1`. -/
theorem erratum_mateFibSpinor_sign :
    ((mateFibSpinor ℝ 1) 1).re ≠ (Nat.fib 3 : ℝ) - (Nat.fib 2 : ℝ) := by
  have h3 : Nat.fib 3 = 2 := rfl
  simp [QuadraticAlgebra.re_one, h3]
  norm_num

/-- Theorem 4.4 (lines 339–342): at $x = 0$, the generating function value is `fibSpinor ℝ 0`,
whose scalar part at index `0` is `0`, whereas `[1 + 3h, 1 + 5h]` has scalar part `1`. -/
theorem erratum_fibSpinor_gf_zero :
    fibSpinor ℝ 0 ≠
      ![1 + (3 : ℝ) • (hUnit : SplitComplex ℝ), 1 + (5 : ℝ) • (hUnit : SplitComplex ℝ)] := by
  intro h
  have h0 : (fibSpinor ℝ 0 0).re =
      ((![1 + (3 : ℝ) • (hUnit : SplitComplex ℝ), 1 + (5 : ℝ) • (hUnit : SplitComplex ℝ)] :
        HybridSpinor ℝ) 0).re :=
    congrArg (fun s ↦ (s 0).re) h
  simp [QuadraticAlgebra.re_one] at h0

/-- Theorem 4.7 (lines 433–439): at $x = 0$, the generating function value is `lucasSpinor ℝ 0`,
whose scalar part at index `0` is `2`, whereas `[3 + 7h, 3 + 11h]` has scalar part `3`. -/
theorem erratum_lucasSpinor_gf_zero :
    lucasSpinor ℝ 0 ≠
      ![(3 : SplitComplex ℝ) + (7 : ℝ) • (hUnit : SplitComplex ℝ),
        (3 : SplitComplex ℝ) + (11 : ℝ) • (hUnit : SplitComplex ℝ)] := by
  intro h
  have h0 : (lucasSpinor ℝ 0 0).re =
      ((![(3 : SplitComplex ℝ) + (7 : ℝ) • (hUnit : SplitComplex ℝ),
        (3 : SplitComplex ℝ) + (11 : ℝ) • (hUnit : SplitComplex ℝ)] : HybridSpinor ℝ) 0).re :=
    congrArg (fun s ↦ (s 0).re) h
  have h3 : ((3 : SplitComplex ℝ)).re = 3 := rfl
  simp [h3] at h0

/-- Section 5 (line 548): at $n = 1$, `fibPolySpinor ℝ 3 ≠ fibPolySpinor ℝ 2 + fibPolySpinor ℝ 1`
because the recurrence requires a factor of `Polynomial.X` (evaluating at $X = 2$ gives $5 \ne 3$).
-/
theorem erratum_fibPolySpinor_rec_one :
    fibPolySpinor ℝ 3 ≠ fibPolySpinor ℝ 2 + fibPolySpinor ℝ 1 := by
  intro h
  have h0 : ((fibPolySpinor ℝ 3 0).re).eval 2 =
      (((fibPolySpinor ℝ 2 + fibPolySpinor ℝ 1) 0).re).eval 2 :=
    congrArg (fun s ↦ ((s 0).re).eval 2) h
  simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at h0

/-- Theorem 5.5(iii) (line 630): at $n = 2$, `(X^2 + 4) • fibPolySpinor ℝ 2` differs from
`lucasPolySpinor ℝ 3 + (-1)^3 • lucasPolySpinor ℝ 1`. -/
theorem erratum_poly_identity_iii_sign :
    ((Polynomial.X : ℝ[X]) ^ 2 + 4) • fibPolySpinor ℝ 2 ≠
      lucasPolySpinor ℝ 3 + ((-1 : ℝ[X]) ^ 3) • lucasPolySpinor ℝ 1 := by
  intro h
  have h0 : ((((Polynomial.X : ℝ[X]) ^ 2 + 4) • fibPolySpinor ℝ 2) 0).re.eval 1 =
      ((lucasPolySpinor ℝ 3 + ((-1 : ℝ[X]) ^ 3) • lucasPolySpinor ℝ 1) 0).re.eval 1 :=
    congrArg (fun s ↦ ((s 0).re).eval 1) h
  simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at h0
  norm_num at h0

end Papers.arxiv_2406_15393
