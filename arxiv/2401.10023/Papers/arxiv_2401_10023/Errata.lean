module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Niño, María Camila Ramírez, and Armando Reyes, "A first approach to the Burchnall-Chaundy
theory for quadratic algebras having PBW bases", arXiv:2401.10023 (v1),
https://arxiv.org/abs/2401.10023. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.10023/README.md. -/

public import Papers.arxiv_2401_10023.Examples
public import Papers.arxiv_2401_10023.Sylvester

/-!
# Compiled-Source Counterexamples for `arXiv:2401.10023v1`

This module formalizes compiling Lean 4 counterexamples on genuine `QuadraticSkewAlgebra`
carriers (satisfying every standing and local hypothesis of `arXiv:2401.10023v1`) for the
compiled-source discrepancies documented in `Papers/arxiv-2401.10023/README.md`
(`## Formalization Notes`).

## Main declarations

- `QuadraticSkewAlgebra.erratum_prop_2_3_odd_odd_sign`,
  `QuadraticSkewAlgebra.erratum_prop_2_3_missing_mixed_parity`: counterexamples in
  $Q_{\mathbb{Z}}(0, -1, 0)$ ($1 - a c = 1$ invertible) to the odd-odd sign and omitted mixed-parity
  sums in Proposition 2.3.
- `QuadraticSkewAlgebra.erratum_prop_2_4_cor_y_mul_y`: counterexample $y \cdot y = y^2 \ne x y$
  in $Q_{\mathbb{Z}}(1, 0, 0)$ to the unguarded $j = n$ boundary terms in Proposition 2.4 and
  Corollary 2.5.
- `QuadraticSkewAlgebra.erratum_sec_3_1_1_matrix_and_res`: counterexample $f = x^2 + y^2$, $g = x y$
  in $Q_{\mathbb{Z}}(0, -1, 0)$ to the $(2, 3)$ matrix entry ($0$ vs. $1$) in Example 3.2
  (Section 3.1.1), showing $\mathrm{Res}_{Q_{\mathbb{Z}}(0, -1, 0)}(f, g) = -1 \ne 0$.
- `QuadraticSkewAlgebra.erratum_sec_3_2_example_one_res_zero`: counterexample
  $f = (x - y)(x + y)$, $g = (x + y)^2$ in $Q_{\mathbb{Z}}(0, 2, 0)$ to the nonzero resultant
  $-4 b^2 (b - 1)$ ($= -16$ at $b = 2$) computed in Example 3.4(i).
- `QuadraticSkewAlgebra.erratum_sec_3_2_example_three`: counterexamples in
  $Q_{\mathbb{Z}}(0, -1, 0)$ to the expansion
  $(x - y)(x + y) = (1 - a) x^2 + 2 x y + (1 - c) y^2$ (giving $x^2 + 2 x y + y^2$ at $a = c = 0$),
  the nonzero resultant $-4(a + a c + c + 1)$ ($= -4$ at $a = c = 0$), and the absence of common
  right factors between $x^2$ and $x y$ in Example 3.4(iii).
- `QuadraticSkewAlgebra.erratum_sec_3_2_theorem_n_eq_one`: counterexample $f = x, g = y$ ($n = 1$)
  in $Q_{\mathbb{Z}}(0, 0, 0)$ showing Theorem 3.5 (Section 3.2) requires $n \ge 2$.
- `QuadraticSkewAlgebra.erratum_sec_4_bcResultant_non_scalar`: counterexample $f = x, g = y$ in
  $Q_{\mathbb{Z}}(0, 1, 0)$ showing $\mathrm{Res}(f - s, g - t) = x - s \notin \mathbb{Z}[s, t]$
  (Theorem 4.7).
- `QuadraticSkewAlgebra.erratum_sec_5_example_2_noncomm_and_deg`,
  `QuadraticSkewAlgebra.erratum_sec_5_prop_5_3_sign_and_deg`,
  `QuadraticSkewAlgebra.erratum_sec_5_theorem_n_eq_one`: counterexamples in
  $Q_{\mathbb{Z}}(0, 0, 0)$ to Example 5.2, Proposition 5.3, and Theorem 5.6 at $n = 1$.
-/

public section

namespace Papers.arxiv_2401_10023

namespace QuadraticSkewAlgebra

/-! ### 1. Proposition 2.3 (Section 2.1.1) -/

/-- Counterexample in $Q_{\mathbb{Z}}(0, -1, 0)$ ($1 - a c = 1$ invertible) to the `+` sign on the
odd-odd term in Proposition 2.3(1): for $f = x y$ and $g = x y$, $(x y)(x y) = -x^2 y^2$, so the
PBW coefficient of $x^2 y^2$ is $-1 \ne 1$. -/
theorem erratum_prop_2_3_odd_odd_sign :
    let hpbw := hasPBWBasis_a_negOne_c (isUnit_one : IsUnit (1 - (0 : ℤ) * 0))
    let X := x ℤ 0 (-1) 0
    let Y := y ℤ 0 (-1) 0
    gamma hpbw 2 2 ((X * Y) * (X * Y)) = -1 ∧
      gamma hpbw 2 2 ((X * Y) * (X * Y)) ≠ 1 := by
  intro hpbw X Y
  have hyx : Y * X = -(X * Y) := by
    dsimp only [X, Y]
    rw [y_mul_x]
    simp [Algebra.smul_def]
  have hprod : (X * Y) * (X * Y) = -(X ^ 2 * Y ^ 2) := by
    calc
      (X * Y) * (X * Y) = X * (Y * X) * Y := by simp only [mul_assoc]
      _ = X * (-(X * Y)) * Y := by rw [hyx]
      _ = -(X ^ 2 * Y ^ 2) := by simp only [mul_neg, neg_mul, sq, mul_assoc]
  have hcoeff : gamma hpbw 2 2 ((X * Y) * (X * Y)) = -1 := by
    rw [hprod, map_neg]
    dsimp only [X, Y]
    rw [gamma_pbwMonomial]
    simp
  exact ⟨hcoeff, by rw [hcoeff]; decide⟩

/-- Counterexample in $Q_{\mathbb{Z}}(0, -1, 0)$ ($1 - a c = 1$ invertible) to omitting the
mixed-parity `(even, odd)` and `(odd, even)` blocks in Proposition 2.3(2): for $f = x + y$ ($m = 1$)
and $g = x^2 + x y + y^2$ ($n = 2$), $(x + y)(x^2 + x y + y^2) = x^3 + 2 x^2 y + y^3$, whose
$x y^2$-coefficient is $0 \ne 1$. -/
theorem erratum_prop_2_3_missing_mixed_parity :
    let hpbw := hasPBWBasis_a_negOne_c (isUnit_one : IsUnit (1 - (0 : ℤ) * 0))
    let X := x ℤ 0 (-1) 0
    let Y := y ℤ 0 (-1) 0
    let f := X + Y
    let g := X ^ 2 + X * Y + Y ^ 2
    gamma hpbw 1 2 (f * g) = 0 ∧ gamma hpbw 1 2 (f * g) ≠ 1 := by
  intro hpbw X Y f g
  have hyx : Y * X = -(X * Y) := by
    dsimp only [X, Y]
    rw [y_mul_x]
    simp [Algebra.smul_def]
  have hyx2 : Y * X ^ 2 = X ^ 2 * Y := by
    calc
      Y * X ^ 2 = (Y * X) * X := by rw [sq, mul_assoc]
      _ = (-(X * Y)) * X := by rw [hyx]
      _ = -(X * (Y * X)) := by simp only [neg_mul, mul_assoc]
      _ = X ^ 2 * Y := by rw [hyx, mul_neg, neg_neg, sq, mul_assoc]
  have hyxy : Y * (X * Y) = -(X * Y ^ 2) := by
    calc
      Y * (X * Y) = (Y * X) * Y := by rw [mul_assoc]
      _ = (-(X * Y)) * Y := by rw [hyx]
      _ = -(X * Y ^ 2) := by simp only [neg_mul, sq, mul_assoc]
  have hprod : f * g = X ^ 3 + (2 : ℤ) • (X ^ 2 * Y) + Y ^ 3 := by
    have hcalc : (X + Y) * (X ^ 2 + X * Y + Y ^ 2) =
        X ^ 3 + (X ^ 2 * Y + Y * X ^ 2) + (X * Y ^ 2 + Y * (X * Y)) + Y ^ 3 := by
      simp only [add_mul, mul_add, ← pow_succ', ← mul_assoc, ← sq]
      abel
    rw [show f * g = (X + Y) * (X ^ 2 + X * Y + Y ^ 2) from rfl, hcalc, hyx2, hyxy,
      add_neg_cancel, add_zero, two_zsmul]
  have hcoeff : gamma hpbw 1 2 (f * g) = 0 := by
    rw [hprod, map_add, map_add, map_zsmul]
    dsimp only [X, Y]
    have hm30 : x ℤ 0 (-1) 0 ^ 3 = x ℤ 0 (-1) 0 ^ 3 * y ℤ 0 (-1) 0 ^ 0 := by
      rw [pow_zero, mul_one]
    have hm21 : x ℤ 0 (-1) 0 ^ 2 * y ℤ 0 (-1) 0 =
        x ℤ 0 (-1) 0 ^ 2 * y ℤ 0 (-1) 0 ^ 1 := by rw [pow_one]
    have hm03 : y ℤ 0 (-1) 0 ^ 3 = x ℤ 0 (-1) 0 ^ 0 * y ℤ 0 (-1) 0 ^ 3 := by
      rw [pow_zero, one_mul]
    rw [hm30, hm21, hm03, gamma_pbwMonomial, gamma_pbwMonomial, gamma_pbwMonomial]
    simp
  exact ⟨hcoeff, by rw [hcoeff]; decide⟩

/-! ### 2. Proposition 2.4 and Corollary 2.5 (Section 2.1.2) -/

/-- Counterexample in $Q_{\mathbb{Z}}(1, 0, 0)$ to the unguarded $j = n$ boundary terms in
Proposition 2.4 and Corollary 2.5: for $f = y$ and $g = y$, $y \cdot y = y^2 \ne x y$. -/
theorem erratum_prop_2_4_cor_y_mul_y :
    y ℤ 1 0 0 * y ℤ 1 0 0 ≠ (1 : ℤ) • (x ℤ 1 0 0 * y ℤ 1 0 0) := by
  intro h
  let hpbw := hasPBWBasis_a_zero_zero ℤ 1
  have hc := congrArg (gamma hpbw 0 2) h
  have hy2 : y ℤ 1 0 0 * y ℤ 1 0 0 = x ℤ 1 0 0 ^ 0 * y ℤ 1 0 0 ^ 2 := by
    rw [pow_zero, one_mul, sq]
  have hxy : x ℤ 1 0 0 * y ℤ 1 0 0 = x ℤ 1 0 0 ^ 1 * y ℤ 1 0 0 ^ 1 := by
    rw [pow_one, pow_one]
  rw [hy2, hxy, one_zsmul, gamma_pbwMonomial, gamma_pbwMonomial] at hc
  simp at hc

/-! ### 3. Example 3.2 (Section 3.1.1, `Q(a, -1, c)`) -/

/-- Counterexample in $Q_{\mathbb{Z}}(0, -1, 0)$ ($1 - a c = 1$ invertible) to Example 3.2
(Section 3.1.1): for $f = x^2 + y^2$ and $g = x y$ ($m = n = 2$), the $(2, 3)$ entry (0-indexed
`(1, 2)`) of the Sylvester matrix is $1 \ne 0$ and the Sylvester resultant is $-1 \ne 0$. -/
theorem erratum_sec_3_1_1_matrix_and_res :
    let hpbw := hasPBWBasis_a_negOne_c (isUnit_one : IsUnit (1 - (0 : ℤ) * 0))
    let f := x ℤ 0 (-1) 0 ^ 2 + y ℤ 0 (-1) 0 ^ 2
    let g := x ℤ 0 (-1) 0 * y ℤ 0 (-1) 0
    sylvesterMatrix hpbw (m := 2) (n := 2) (by omega) (by omega) f g 1 2 = 1 ∧
      sylvesterResultant hpbw (m := 2) (n := 2) (by omega) (by omega) f g = -1 := by
  intro hpbw f g
  refine ⟨?_, sylvesterResultant_x_sq_add_y_sq_x_mul_y
    (isUnit_one : IsUnit (1 - (0 : ℤ) * 0))⟩
  rw [sylvesterMatrix_x_sq_add_y_sq_x_mul_y (isUnit_one : IsUnit (1 - (0 : ℤ) * 0))]
  decide

/-! ### 4. Example 3.4(i), Example 3.4(iii), and Theorem 3.5 (Section 3.2) -/

/-- Counterexample in $Q_{\mathbb{Z}}(0, 2, 0)$ ($b = 2$) to Example 3.4(i): for the true
products $f = (x - y)(x + y)$ and $g = (x + y)^2$, $\mathrm{Res}_{Q_{\mathbb{Z}}(0, 2, 0)}(f, g) =
0 \ne -16$. -/
theorem erratum_sec_3_2_example_one_res_zero :
    sylvesterResultant (hasPBWBasis_zero_b_zero ℤ 2) (m := 2) (n := 2) (by omega) (by omega)
      ((x ℤ 0 2 0 - y ℤ 0 2 0) * (x ℤ 0 2 0 + y ℤ 0 2 0))
      ((x ℤ 0 2 0 + y ℤ 0 2 0) ^ 2) = 0 :=
  sylvesterResultant_sub_mul_add_add_sq_zero_b_zero 2

/-- Counterexamples in $Q_{\mathbb{Z}}(0, -1, 0)$ ($1 - a c = 1$ invertible) to Example 3.4(iii):
1. $(x - y)(x + y) = x^2 + 2 x y - y^2 \ne x^2 + 2 x y + y^2$;
2. $\mathrm{Res}_{Q_{\mathbb{Z}}(0, -1, 0)}((x + y)^2, (x - y)(x + y)) = 0 \ne -4$;
3. $x^2$ and $x y$ share the degree-$1$ homogeneous common right factor $x$ (since
   $x y = (-y) x$). -/
theorem erratum_sec_3_2_example_three :
    let hpbw := hasPBWBasis_a_negOne_c (isUnit_one : IsUnit (1 - (0 : ℤ) * 0))
    let X := x ℤ 0 (-1) 0
    let Y := y ℤ 0 (-1) 0
    (X - Y) * (X + Y) = X ^ 2 + (2 : ℤ) • (X * Y) - Y ^ 2 ∧
      sylvesterResultant hpbw (m := 2) (n := 2) (by omega) (by omega)
        ((X + Y) ^ 2) ((X - Y) * (X + Y)) = 0 ∧
      HasHomogCommonRightFactor ℤ 0 (-1) 0 (X ^ 2) (X * Y) := by
  intro hpbw X Y
  have hyx : Y * X = -(X * Y) := by
    dsimp only [X, Y]
    rw [y_mul_x]
    simp [Algebra.smul_def]
  have hprod : (X - Y) * (X + Y) = X ^ 2 + (2 : ℤ) • (X * Y) - Y ^ 2 := by
    rw [sub_mul, mul_add, mul_add, ← sq, ← sq, hyx, two_zsmul]
    abel
  refine ⟨hprod,
    sylvesterResultant_add_sq_sub_mul_add_a_negOne_c
      (isUnit_one : IsUnit (1 - (0 : ℤ) * 0)), ?_⟩
  rw [hasHomogCommonRightFactor_iff]
  refine ⟨1, le_rfl, X, x_mem_totalDegSubmodule_one 0 (-1) 0, ?_, X, -Y, sq X, ?_⟩
  · intro h0
    have hc := congrArg (gamma hpbw 1 0) h0
    have hx1 : X = x ℤ 0 (-1) 0 ^ 1 * y ℤ 0 (-1) 0 ^ 0 := by simp [X]
    rw [map_zero, hx1, gamma_pbwMonomial] at hc
    simp at hc
  · rw [neg_mul, hyx, neg_neg]

/-- Counterexample in $Q_{\mathbb{Z}}(0, 0, 0)$ at $n = 1$ to Theorem 3.5 (Section 3.2):
$f = x$ and $g = y$ are homogeneous of total degree $1$, yet
$\mathrm{Res}_{Q_{\mathbb{Z}}(0, 0, 0)}(x, y) = 1 \ne 0$ (requiring $2 \le n$). -/
theorem erratum_sec_3_2_theorem_n_eq_one :
    x ℤ 0 0 0 ∈ totalDegSubmodule ℤ 0 0 0 1 ∧
      y ℤ 0 0 0 ∈ totalDegSubmodule ℤ 0 0 0 1 ∧
      sylvesterResultant (hasPBWBasis_zero_b_zero ℤ 0) (m := 1) (n := 1) le_rfl le_rfl
        (x ℤ 0 0 0) (y ℤ 0 0 0) = 1 := by
  refine ⟨x_mem_totalDegSubmodule_one 0 0 0, y_mem_totalDegSubmodule_one 0 0 0, ?_⟩
  let hpbw := hasPBWBasis_zero_b_zero ℤ 0
  let e : ℕ → ℤ := fun i ↦ match i with | 0 => 1 | _ => 0
  let l : ℕ → ℤ := fun j ↦ match j with | 1 => 1 | _ => 0
  have hf : x ℤ 0 0 0 =
      ∑ i ∈ Finset.range (1 + 1), e i • (x ℤ 0 0 0 ^ (1 - i) * y ℤ 0 0 0 ^ i) := by
    simp [Finset.sum_range_succ, e]
  have hg : y ℤ 0 0 0 =
      ∑ j ∈ Finset.range (1 + 1), l j • (x ℤ 0 0 0 ^ (1 - j) * y ℤ 0 0 0 ^ j) := by
    simp [Finset.sum_range_succ, l]
  have hmat : sylvesterMatrix (hasPBWBasis_zero_b_zero ℤ 0) (m := 1) (n := 1) le_rfl le_rfl
      (x ℤ 0 0 0) (y ℤ 0 0 0) =
      Matrix.of fun row col : Fin (1 + 1) ↦
        if col.1 < 1 then
          if col.1 ≤ row.1 ∧ row.1 ≤ col.1 + 1 then
            e (row.1 - col.1) * (0 : ℤ) ^ (col.1 * (1 - (row.1 - col.1)))
          else 0
        else
          if col.1 - 1 ≤ row.1 ∧ row.1 ≤ (col.1 - 1) + 1 then
            l (row.1 - (col.1 - 1)) * (0 : ℤ) ^ ((col.1 - 1) * (1 - (row.1 - (col.1 - 1))))
          else 0 := by
    ext row col
    rw [show sylvesterMatrix (hasPBWBasis_zero_b_zero ℤ 0) (m := 1) (n := 1) le_rfl le_rfl
        (x ℤ 0 0 0) (y ℤ 0 0 0) row col =
      sylvesterMatrix (hasPBWBasis_zero_b_zero ℤ 0) (m := 1) (n := 1) le_rfl le_rfl
        (∑ i ∈ Finset.range (1 + 1), e i • (x ℤ 0 0 0 ^ (1 - i) * y ℤ 0 0 0 ^ i))
        (∑ j ∈ Finset.range (1 + 1), l j • (x ℤ 0 0 0 ^ (1 - j) * y ℤ 0 0 0 ^ j)) row col
      from congrArg₂ (fun u v ↦ sylvesterMatrix (hasPBWBasis_zero_b_zero ℤ 0) (m := 1) (n := 1)
        le_rfl le_rfl u v row col) hf hg]
    exact sylvesterMatrix_zero_b_zero (0 : ℤ) le_rfl le_rfl e l row col
  rw [sylvesterResultant_def, hmat, Matrix.det_fin_two]
  simp [e, l]

/-! ### 5. Section 4 and Section 5 Examples & Degree Thresholds -/

/-- Counterexample in $Q_{\mathbb{Z}}(0, 1, 0) \cong \mathbb{Z}[x, y]$ to scalar-coefficient
readings of Theorem 4.7: for the commuting pair $f = x, g = y$,
$\mathrm{Res}(f - s, g - t) = x - s$, which involves $x$ nontrivially. -/
theorem erratum_sec_4_bcResultant_non_scalar :
    Commute (x ℤ 0 1 0) (y ℤ 0 1 0) ∧
      bcResultant (hasPBWBasis_zero_b_zero ℤ 1) (x ℤ 0 1 0) (y ℤ 0 1 0) =
        stEmbed ℤ 0 1 0 (x ℤ 0 1 0) -
          algebraMap (MvPolynomial (Fin 2) ℤ) (StPoly ℤ 0 1 0) (varS ℤ) := by
  refine ⟨?_, ?_⟩
  · have hyx := y_mul_x ℤ 0 1 0
    simp [Algebra.smul_def] at hyx
    exact hyx.symm
  · let hpbw := hasPBWBasis_zero_b_zero ℤ 1
    let hpbwSt := hasPBWBasis_stPoly hpbw
    let sA := algebraMap (MvPolynomial (Fin 2) ℤ) (StPoly ℤ 0 1 0) (varS ℤ)
    let tA := algebraMap (MvPolynomial (Fin 2) ℤ) (StPoly ℤ 0 1 0) (varT ℤ)
    have hfx : yDeg hpbw (x ℤ 0 1 0) = 0 := by
      have hx : x ℤ 0 1 0 = xAlgHom ℤ 0 1 0 Polynomial.X := by simp
      rw [hx, yDeg_xAlgHom]
    have hgy : yDeg hpbw (y ℤ 0 1 0) = 1 := by
      have hy : y ℤ 0 1 0 = xAlgHom ℤ 0 1 0 1 * y ℤ 0 1 0 ^ 1 := by simp
      rw [hy]
      apply le_antisymm
      · refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
        rw [yCoeff_xAlgHom_mul_y_pow]; simp [show 1 ≠ j by omega]
      · by_contra hlt
        have h0 := yCoeff_eq_zero_of_yDeg_lt hpbw
          (show yDeg hpbw (xAlgHom ℤ 0 1 0 1 * y ℤ 0 1 0 ^ 1) < 1 by omega)
        rw [yCoeff_xAlgHom_mul_y_pow] at h0
        simp at h0
    have hfs_deg : yDeg hpbwSt (stEmbed ℤ 0 1 0 (x ℤ 0 1 0) - sA) = 0 := by
      rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hfx]
    have hgt_deg : yDeg hpbwSt (stEmbed ℤ 0 1 0 (y ℤ 0 1 0) - tA) = 1 := by
      rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hgy]
    rw [bcResultant_def, yResultant_def]
    have hpos : 0 < yDeg hpbwSt (stEmbed ℤ 0 1 0 (y ℤ 0 1 0) - tA) +
        yDeg hpbwSt (stEmbed ℤ 0 1 0 (x ℤ 0 1 0) - sA) := by omega
    rw [dite_eq_left_of_eq_true (eq_true hpos), seqDetPoly_eq_lastColDet]
    have h1 : yDeg hpbwSt (stEmbed ℤ 0 1 0 (x ℤ 0 1 0) - sA) = 0 := hfs_deg
    have h2 : yDeg hpbwSt (stEmbed ℤ 0 1 0 (y ℤ 0 1 0) - tA) = 1 := hgt_deg
    revert hpos h1 h2
    generalize yDeg hpbwSt (stEmbed ℤ 0 1 0 (x ℤ 0 1 0) - sA) = d1
    generalize yDeg hpbwSt (stEmbed ℤ 0 1 0 (y ℤ 0 1 0) - tA) = d2
    rintro hpos rfl rfl
    set seq := resSeq (stEmbed ℤ 0 1 0 (x ℤ 0 1 0) - sA)
      (stEmbed ℤ 0 1 0 (y ℤ 0 1 0) - tA) 1 0
    have hs0 : seq 0 = stEmbed ℤ 0 1 0 (x ℤ 0 1 0) - sA := by
      have : (0 : Fin (1 + 0)) = Fin.castAdd 0 ⟨0, by omega⟩ := Fin.ext rfl
      dsimp only [seq]; rw [this, resSeq_castAdd]; simp only [pow_zero, one_mul]
    have hmax : seqMaxYDeg hpbwSt seq = 0 := by
      apply le_antisymm
      · rw [seqMaxYDeg_def]
        refine Finset.sup_le fun r _ ↦ ?_
        have hr0 : r = 0 := Fin.ext (by omega)
        subst hr0
        change yDeg hpbwSt (seq 0) ≤ 0
        rw [hs0, hfs_deg]
      · exact Nat.zero_le _
    have hw : seqColWidth hpbwSt seq = 1 := by
      rw [seqColWidth_def, hmax]; rfl
    have hcol0 : (⟨1 + 0 - 1, by omega⟩ : Fin (1 + 0)) = 0 := Fin.ext rfl
    rw [lastColDet_def, Fin.sum_univ_one, lastColCofactor_def, Matrix.cramer_apply,
      Matrix.det_fin_one, hcol0, Matrix.updateCol_self, Pi.single_eq_same]
    simp only [Fin.isValue, hs0, sA, stEmbed_x, map_one, one_mul]

/-- Counterexample in $Q_{\mathbb{Z}}(0, 0, 0)$ to Example 5.2 (Section 5):
$f = y^2$ and $g = (x^2 + 1) y^2 + 1$ do not commute, and $\mathrm{Res}(f - s, g - t)$ has
$y$-degree $0$ (not divisible by $y^3$). -/
theorem erratum_sec_5_example_2_noncomm_and_deg :
    let hpbw := hasPBWBasis_a_zero_zero ℤ 0
    let X := x ℤ 0 0 0
    let Y := y ℤ 0 0 0
    let f := Y ^ 2
    let g := (X ^ 2 + 1) * Y ^ 2 + 1
    ¬ Commute f g ∧ yDeg (hasPBWBasis_stPoly hpbw) (bcResultant hpbw f g) = 0 := by
  intro hpbw X Y f g
  refine ⟨?_, ?_⟩
  · intro hcomm
    have hyx : Y * X = 0 := by
      dsimp only [X, Y]
      rw [y_mul_x]
      simp [Algebra.smul_def]
    have hy2x2 : Y ^ 2 * X ^ 2 = 0 := by
      calc
        Y ^ 2 * X ^ 2 = Y * (Y * X) * X := by simp only [sq, mul_assoc]
        _ = 0 := by rw [hyx, mul_zero, zero_mul]
    have hfg : f * g = x ℤ 0 0 0 ^ 0 * y ℤ 0 0 0 ^ 4 + x ℤ 0 0 0 ^ 0 * y ℤ 0 0 0 ^ 2 := by
      calc
        Y ^ 2 * ((X ^ 2 + 1) * Y ^ 2 + 1)
            = (Y ^ 2 * X ^ 2) * Y ^ 2 + Y ^ 2 * Y ^ 2 + Y ^ 2 * 1 := by
                simp only [add_mul, mul_add, one_mul, mul_assoc]
        _ = x ℤ 0 0 0 ^ 0 * y ℤ 0 0 0 ^ 4 + x ℤ 0 0 0 ^ 0 * y ℤ 0 0 0 ^ 2 := by
                rw [hy2x2, zero_mul, zero_add, mul_one, ← pow_add, pow_zero]
                dsimp only [Y]
                norm_num
    have hgf : g * f = x ℤ 0 0 0 ^ 2 * y ℤ 0 0 0 ^ 4 +
        x ℤ 0 0 0 ^ 0 * y ℤ 0 0 0 ^ 4 + x ℤ 0 0 0 ^ 0 * y ℤ 0 0 0 ^ 2 := by
      calc
        ((X ^ 2 + 1) * Y ^ 2 + 1) * Y ^ 2
            = X ^ 2 * (Y ^ 2 * Y ^ 2) + Y ^ 2 * Y ^ 2 + 1 * Y ^ 2 := by
                simp only [add_mul, one_mul, mul_assoc]
        _ = x ℤ 0 0 0 ^ 2 * y ℤ 0 0 0 ^ 4 +
              x ℤ 0 0 0 ^ 0 * y ℤ 0 0 0 ^ 4 + x ℤ 0 0 0 ^ 0 * y ℤ 0 0 0 ^ 2 := by
                rw [← pow_add, pow_zero]
                dsimp only [X, Y]
                norm_num
    have hc := congrArg (gamma hpbw 2 4) hcomm.eq
    change gamma hpbw 2 4 (f * g) = gamma hpbw 2 4 (g * f) at hc
    rw [hfg, hgf, map_add, map_add, map_add,
      gamma_pbwMonomial, gamma_pbwMonomial, gamma_pbwMonomial] at hc
    norm_num at hc
  · rw [bcResultant_y_sq_x_sq_add_one_y_sq_add_one (R := ℤ) (0 : ℤ), yDeg_xAlgHom]

/-- Counterexample in $Q_{\mathbb{Z}}(0, 0, 0)$ to the sign and $y$-factor in Proposition 5.3:
for $f = 1 + y$ and $g = y$,
$\mathrm{Res}(f - s, g - t) = -(t - s + 1)$, which has $y$-degree $0$ and opposite sign to
$+(p_1 t - q_1 s + p_0 q_1 - q_0 p_1) y$. -/
theorem erratum_sec_5_prop_5_3_sign_and_deg :
    let hpbw := hasPBWBasis_a_zero_zero ℤ 0
    let f := (1 : QuadraticSkewAlgebra ℤ 0 0 0) + y ℤ 0 0 0
    let g := y ℤ 0 0 0
    bcResultant hpbw f g =
        -xAlgHom (MvPolynomial (Fin 2) ℤ) (MvPolynomial.C 0) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (Polynomial.C (varT ℤ - varS ℤ + 1)) ∧
      yDeg (hasPBWBasis_stPoly hpbw) (bcResultant hpbw f g) = 0 := by
  intro hpbw f g
  have hf_eq : f = xAlgHom ℤ 0 0 0 1 + xAlgHom ℤ 0 0 0 1 * y ℤ 0 0 0 := by simp [f]
  have hg_eq : g = xAlgHom ℤ 0 0 0 0 + xAlgHom ℤ 0 0 0 1 * y ℤ 0 0 0 := by simp [g]
  have hres : bcResultant hpbw f g =
      -xAlgHom (MvPolynomial (Fin 2) ℤ) (MvPolynomial.C 0) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (Polynomial.C (varT ℤ - varS ℤ + 1)) := by
    rw [hf_eq, hg_eq, bcResultant_linear_a_zero_zero (R := ℤ) (0 : ℤ) one_ne_zero one_ne_zero]
    simp only [Polynomial.map_one, one_mul, zero_mul, sub_zero, map_sub, map_add, map_one]
  refine ⟨hres, ?_⟩
  rw [hres, ← map_neg, yDeg_xAlgHom]

/-- Counterexample in $Q_{\mathbb{Z}}(0, 0, 0)$ at $y$-degree $1$ to Theorem 5.6 (Section 5):
$f = 1 + x y$ ($y$-degree $1$) and $g = x y^2 + y$ ($y$-degree $2$) both have leading
$y$-coefficient divisible by $x$, yet $\mathrm{Res}(f, g) = -x \ne 0$ (requiring $1 < n$ and
$1 < m$). -/
theorem erratum_sec_5_theorem_n_eq_one :
    let hpbw := hasPBWBasis_a_zero_zero ℤ 0
    let X := x ℤ 0 0 0
    let Y := y ℤ 0 0 0
    let f := 1 + X * Y
    let g := X * Y ^ 2 + Y
    yDeg hpbw f = 1 ∧ yDeg hpbw g = 2 ∧
      Polynomial.X ∣ yCoeff hpbw 1 f ∧ Polynomial.X ∣ yCoeff hpbw 2 g ∧
      yResultant hpbw f g = -X ∧ yResultant hpbw f g ≠ 0 := by
  intro hpbw X Y f g
  have hf_eq : f = xAlgHom ℤ 0 0 0 Polynomial.X * Y ^ 1 + xAlgHom ℤ 0 0 0 1 := by
    simp [f, X, Y, add_comm]
  have hg_eq : g = xAlgHom ℤ 0 0 0 Polynomial.X * Y ^ 2 +
      xAlgHom ℤ 0 0 0 1 * Y ^ 1 := by
    simp [g, X, Y]
  have hcf : yCoeff hpbw 1 f = Polynomial.X := by
    rw [hf_eq, map_add, yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]
    simp
  have hcg : yCoeff hpbw 2 g = Polynomial.X := by
    rw [hg_eq, map_add, yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom_mul_y_pow]
    simp
  have hdf : yDeg hpbw f = 1 := by
    apply le_antisymm
    · refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
      rw [hf_eq, map_add, yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]
      simp [show 1 ≠ j by omega, show j ≠ 0 by omega]
    · by_contra hlt
      exact Polynomial.X_ne_zero (hcf ▸ yCoeff_eq_zero_of_yDeg_lt hpbw (by omega))
  have hdg : yDeg hpbw g = 2 := by
    apply le_antisymm
    · refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
      rw [hg_eq, map_add, yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom_mul_y_pow]
      simp [show 2 ≠ j by omega, show 1 ≠ j by omega]
    · by_contra hlt
      exact Polynomial.X_ne_zero (hcg ▸ yCoeff_eq_zero_of_yDeg_lt hpbw (by omega))
  have hres : yResultant hpbw f g = -X := by
    rw [yResultant_def]
    have hpos : 0 < yDeg hpbw g + yDeg hpbw f := by omega
    rw [dite_eq_left_of_eq_true (eq_true hpos), seqDetPoly_def, detPoly_def]
    have h1 : yDeg hpbw f = 1 := hdf
    have h2 : yDeg hpbw g = 2 := hdg
    revert hpos h1 h2
    generalize yDeg hpbw f = d1
    generalize yDeg hpbw g = d2
    rintro hpos rfl rfl
    set seq := resSeq f g 2 1
    have hyx : Y * X = 0 := by
      dsimp only [X, Y]
      rw [y_mul_x]
      simp [Algebra.smul_def]
    have hs0 : seq 0 = f := by
      have : (0 : Fin (2 + 1)) = Fin.castAdd 1 ⟨0, by omega⟩ := Fin.ext rfl
      dsimp only [seq]; rw [this, resSeq_castAdd]; simp only [pow_zero, one_mul]
    have hs1 : seq 1 = Y * f := by
      have : (1 : Fin (2 + 1)) = Fin.castAdd 1 ⟨1, by omega⟩ := Fin.ext rfl
      dsimp only [seq, Y]; rw [this, resSeq_castAdd]; simp only [pow_one]
    have hs2 : seq 2 = g := by
      have : (2 : Fin (2 + 1)) = Fin.natAdd 2 (⟨0, by omega⟩ : Fin 1) := Fin.ext rfl
      dsimp only [seq]; rw [this, resSeq_natAdd]; simp only [pow_zero, one_mul]
    have hrow1 : Y * f = xAlgHom ℤ 0 0 0 1 * Y ^ 1 := by
      calc
        Y * (1 + X * Y) = Y * 1 + (Y * X) * Y := by simp only [mul_add, mul_assoc]
        _ = xAlgHom ℤ 0 0 0 1 * Y ^ 1 := by rw [hyx, zero_mul, add_zero, mul_one, map_one,
              one_mul, pow_one]
    have hmax : seqMaxYDeg hpbw seq = 2 := by
      apply le_antisymm
      · rw [seqMaxYDeg_def]
        refine Finset.sup_le fun r _ ↦ ?_
        rcases r with ⟨_ | _ | _ | r, hr⟩
        · have h0 : (⟨0, hr⟩ : Fin 3) = 0 := rfl
          change yDeg hpbw (seq ⟨0, hr⟩) ≤ 2; rw [h0, hs0, hdf]; omega
        · have h1 : (⟨1, hr⟩ : Fin 3) = 1 := rfl
          change yDeg hpbw (seq ⟨1, hr⟩) ≤ 2; rw [h1, hs1, hrow1]
          refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
          rw [yCoeff_xAlgHom_mul_y_pow]; simp [show 1 ≠ j by omega]
        · have h2 : (⟨2, hr⟩ : Fin 3) = 2 := rfl
          change yDeg hpbw (seq ⟨2, hr⟩) ≤ 2; rw [h2, hs2, hdg]
        · dsimp at hr; omega
      · have hle := yDeg_le_seqMaxYDeg hpbw seq 2
        rw [hs2, hdg] at hle
        exact hle
    have hw : seqColWidth hpbw seq = 3 := by
      rw [seqColWidth_def, hmax]; rfl
    have hle' : 3 ≤ seqColWidth hpbw seq := le_seqColWidth hpbw seq
    have hcol0 : (Fin.castLE hle' 0 : Fin (seqColWidth hpbw seq)).1 = 0 := rfl
    have hcol1 : (Fin.castLE hle' 1 : Fin (seqColWidth hpbw seq)).1 = 1 := rfl
    have hcol2 : (Fin.castLE hle' 2 : Fin (seqColWidth hpbw seq)).1 = 2 := rfl
    have hm00 : seqMatrix hpbw seq (seqColWidth hpbw seq) 0 (Fin.castLE hle' 0) = 0 := by
      rw [seqMatrix_apply, hcol0, hw, hs0, hf_eq, map_add,
        yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]; simp
    have hm01 : seqMatrix hpbw seq (seqColWidth hpbw seq) 0 (Fin.castLE hle' 1) = Polynomial.X := by
      rw [seqMatrix_apply, hcol1, hw, hs0, hf_eq, map_add,
        yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]; simp
    have hm02 : seqMatrix hpbw seq (seqColWidth hpbw seq) 0 (Fin.castLE hle' 2) = 1 := by
      rw [seqMatrix_apply, hcol2, hw, hs0, hf_eq, map_add,
        yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]; simp
    have hm10 : seqMatrix hpbw seq (seqColWidth hpbw seq) 1 (Fin.castLE hle' 0) = 0 := by
      rw [seqMatrix_apply, hcol0, hw, hs1, hrow1, yCoeff_xAlgHom_mul_y_pow]; simp
    have hm11 : seqMatrix hpbw seq (seqColWidth hpbw seq) 1 (Fin.castLE hle' 1) = 1 := by
      rw [seqMatrix_apply, hcol1, hw, hs1, hrow1, yCoeff_xAlgHom_mul_y_pow]; simp
    have hm12 : seqMatrix hpbw seq (seqColWidth hpbw seq) 1 (Fin.castLE hle' 2) = 0 := by
      rw [seqMatrix_apply, hcol2, hw, hs1, hrow1, yCoeff_xAlgHom_mul_y_pow]; simp
    have hm20 : seqMatrix hpbw seq (seqColWidth hpbw seq) 2 (Fin.castLE hle' 0) = Polynomial.X := by
      rw [seqMatrix_apply, hcol0, hw, hs2, hg_eq, map_add,
        yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom_mul_y_pow]; simp
    have hm21 : seqMatrix hpbw seq (seqColWidth hpbw seq) 2 (Fin.castLE hle' 1) = 1 := by
      rw [seqMatrix_apply, hcol1, hw, hs2, hg_eq, map_add,
        yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom_mul_y_pow]; simp
    have hm22 : seqMatrix hpbw seq (seqColWidth hpbw seq) 2 (Fin.castLE hle' 2) = 0 := by
      rw [seqMatrix_apply, hcol2, hw, hs2, hg_eq, map_add,
        yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom_mul_y_pow]; simp
    have hsum : seqColWidth hpbw seq - (2 + 1) + 1 = 1 := by omega
    have hcol2' : (⟨seqColWidth hpbw seq - 1 - 0, by omega⟩ : Fin (seqColWidth hpbw seq)) =
        Fin.castLE hle' 2 := by
      ext; dsimp [Fin.castLE]; omega
    have hdet0 : (detPolySubmatrix (seqMatrix hpbw seq (seqColWidth hpbw seq))
        (by decide : 0 < 2 + 1) hle' ⟨0, by omega⟩).det = -Polynomial.X := by
      rw [Matrix.det_fin_three]
      simp only [detPolySubmatrix_apply, Fin.isValue, show (0 : Fin 3).1 < 2 + 1 - 1 by decide,
        show (1 : Fin 3).1 < 2 + 1 - 1 by decide,
        show ¬ (2 : Fin 3).1 < 2 + 1 - 1 by decide, ↓reduceIte, hcol2',
        hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22]
      ring
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [hdet0, map_neg, xAlgHom_X, pow_zero, mul_one, X]
    · rintro ⟨i, hi⟩ _ hne
      exfalso; apply hne; ext; dsimp; omega
    · intro hnot
      exfalso; exact hnot (Finset.mem_univ _)
  refine ⟨hdf, hdg, ⟨1, by rw [hcf, mul_one]⟩, ⟨1, by rw [hcg, mul_one]⟩, hres, ?_⟩
  rw [hres]
  intro h0
  have hc := congrArg (gamma hpbw 1 0) h0
  have hx1 : X = x ℤ 0 0 0 ^ 1 * y ℤ 0 0 0 ^ 0 := by simp [X]
  rw [map_neg, map_zero, hx1, gamma_pbwMonomial] at hc
  simp at hc

end QuadraticSkewAlgebra

end Papers.arxiv_2401_10023

end
