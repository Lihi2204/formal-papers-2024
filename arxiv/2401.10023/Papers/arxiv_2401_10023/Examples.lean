module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Niño, María Camila Ramírez, and Armando Reyes, "A first approach to the Burchnall-Chaundy
theory for quadratic algebras having PBW bases", arXiv:2401.10023 (v1),
https://arxiv.org/abs/2401.10023. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.10023/README.md. -/

public import Papers.arxiv_2401_10023.BurchnallChaundy
public import Papers.arxiv_2401_10023.PBWBases
public import Papers.arxiv_2401_10023.Products

/-!
# Illustrative Examples and Degree-Vanishing Criteria for Resultants

This module formalizes Section 5 of `arXiv:2401.10023v1`:
- Explicit Burchnall-Chaundy resultant and subresultant computations on concrete commuting and
  non-commuting pairs in $Q(a, 0, 0)$, the quantum plane $Q(0, b, 0)$, and $Q(a, -1, c)$, together
  with annihilating polynomials in $R[s, t]$ and $R[x][s, t]$.
- Non-vanishing of $\mathrm{Res}(f - s, g - t)$ for $y$-linear elements in $Q(a, 0, 0)$ and
  construction of the linear annihilating polynomial $p_1 t - q_1 s + p_0 q_1 - q_0 p_1$.
- Reduction of $y$-degree under left multiplication by $y^m$ ($m \ge 1$) when $x$ divides the
  leading $y$-coefficient in $Q(a, 0, 0)$, and vanishing of $\mathrm{Res}(f, g)$ when $x$ divides
  the leading $y$-coefficients of two elements $f, g \in Q(a, 0, 0)$ of $y$-degrees $n, m > 1$.

## Main declarations

- `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.commute_x_sq_y_sq_x_cube_add_x_y_sq`,
  `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.bcResultant_x_sq_y_sq_x_cube_add_x_y_sq`:
  vanishing of $\mathrm{Res}(f - s, g - t)$ for the commuting pair $f = x^2 y^2$,
  $g = (x^3 + x) y^2$ in $Q(a, 0, 0)$.
- `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.bcResultant_y_sq_x_sq_add_one_y_sq_add_one`:
  explicit formula for $\mathrm{Res}(y^2 - s, (x^2 + 1) y^2 + 1 - t)$ in $Q(a, 0, 0)$.
- `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.bcResultant_linear_a_zero_zero`,
  `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.bcResultant_linear_ne_zero_a_zero_zero`,
  `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.evalBivarXPoly_linear_annihilator_a_zero_zero`:
  exact formula and non-vanishing of $\mathrm{Res}(f - s, g - t)$ for $y$-degree-$1$ elements in
  $Q(a, 0, 0)$, and vanishing of the linear annihilator at commuting $(f, g)$.
- `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.yDeg_y_pow_mul_lt_of_X_dvd`,
  `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.yResultant_eq_zero_of_X_dvd_leading_a_zero_zero`:
  degree drop of $y^m f$ and vanishing of $\mathrm{Res}(f, g)$ when $x$ divides the leading
  $y$-coefficients in $Q(a, 0, 0)$ with $\deg_y f > 1$ and $\deg_y g > 1$.
- `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.commute_x_sq_y_sq_add_x_y_x_y_zero_b_zero`,
  `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.evalBivar_ex56_zero_b_zero`:
  Burchnall-Chaundy polynomial $t^2 - b s + b t$ for $f = x^2 y^2 + x y$ and $g = x y$ in
  $Q(0, b, 0)$.
- `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.commute_y_sq_x_sq_y_sq_add_x_sq_y_a_negOne_c`,
  `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.bcSubresultant_one_y_sq_x_sq_y_sq_add_x_sq_y`,
  `Papers.«arxiv-2401.10023».QuadraticSkewAlgebra.evalBivarXPoly_ex57_a_negOne_c`:
  commutativity, $1$-st subresultant, and $R[x][s, t]$-annihilator for $f = y^2$ and
  $g = x^2 y^2 + x^2 y$ in $Q(a, -1, c)$.

## Source correspondence

- Section 5:
  - Example 5.1 ($f = x^2 y^2$, $g = (x^3 + x) y^2$ in $Q(a, 0, 0)$):
    `commute_x_sq_y_sq_x_cube_add_x_y_sq`, `bcResultant_x_sq_y_sq_x_cube_add_x_y_sq`.
  - Example 5.2 ($f = y^2$, $g = (x^2 + 1) y^2 + 1$ in $Q(a, 0, 0)$):
    `bcResultant_y_sq_x_sq_add_one_y_sq_add_one`.
  - Proposition 5.3: `bcResultant_linear_a_zero_zero`,
    `bcResultant_linear_ne_zero_a_zero_zero`, `evalBivarXPoly_linear_annihilator_a_zero_zero`.
  - Lemma 5.5: `yDeg_y_pow_mul_lt_of_X_dvd`.
  - Theorem 5.6: `yResultant_eq_zero_of_X_dvd_leading_a_zero_zero`.
  - Example 5.7 ($f = x^2 y^2 + x y$, $g = x y$ in $Q(0, b, 0)$):
    `commute_x_sq_y_sq_add_x_y_x_y_zero_b_zero`, `evalBivar_ex56_zero_b_zero`.
  - Example 5.8 ($f = y^2$, $g = x^2 y^2 + x^2 y$ in $Q(a, -1, c)$):
    `commute_y_sq_x_sq_y_sq_add_x_sq_y_a_negOne_c`,
    `bcSubresultant_one_y_sq_x_sq_y_sq_add_x_sq_y`, `evalBivarXPoly_ex57_a_negOne_c`.

## Formalization notes

- In Example 5.2 (Section 5) of `arXiv:2401.10023v1`, $f = y^2$ and
  $g = (x^2 + 1) y^2 + 1$ do not commute in $Q(a, 0, 0)$ over any nontrivial commutative ring
  (since $y^2 x^2 = a^2 x^4 \ne x^2 y^2$), and $\mathrm{Res}(f - s, g - t)$ equals
  $(1 - t + s)((x^2 + 1) s + 1 - t)$ rather than a multiple of $y^3$.
- In Lemma 5.5, `yDeg_y_pow_mul_lt_of_X_dvd` resolves the $m$/$n$ variable collision
  ($\deg_y f = n$) and requires $1 \le m$ (at $m = 0$, $y^0 f = f$ has $y$-degree $n$).
- In Theorem 5.6, the hypothesis $m > 1$ alone does not rule out $n = 1$, where $g$ itself sits in
  the $(m + 1)$-st row with nonzero leading $y^m$-coefficient $q_m(x)$; here
  `yResultant_eq_zero_of_X_dvd_leading_a_zero_zero` requires both $1 < \deg_y f$ and
  $1 < \deg_y g$ (counterexamples for $n = 1$, $m = 2$ and for Example 5.2 are formalized in
  `Papers/arxiv-2401.10023/Errata.lean`).
-/

public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2401_10023

namespace QuadraticSkewAlgebra

section Helpers

variable {R : Type*} [CommRing R] {a b c : R}

private theorem yCoeff_xAlgHom_mul_y_pow_self (hpbw : HasPBWBasis R a b c) (k : ℕ) (p : R[X]) :
    yCoeff hpbw k (xAlgHom R a b c p * y R a b c ^ k) = p := by
  simp [yCoeff_xAlgHom_mul_y_pow]

private theorem yDeg_xAlgHom_mul_y_pow_le (hpbw : HasPBWBasis R a b c) (p : R[X]) (k : ℕ) :
    yDeg hpbw (xAlgHom R a b c p * y R a b c ^ k) ≤ k := by
  refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
  rw [yCoeff_xAlgHom_mul_y_pow]
  simp [show k ≠ j by omega]

private theorem yDeg_xAlgHom_mul_y_le (hpbw : HasPBWBasis R a b c) (p : R[X]) :
    yDeg hpbw (xAlgHom R a b c p * y R a b c) ≤ 1 := by
  simpa only [pow_one] using yDeg_xAlgHom_mul_y_pow_le hpbw p 1

private theorem le_yDeg_of_yCoeff_ne_zero (hpbw : HasPBWBasis R a b c)
    {q : QuadraticSkewAlgebra R a b c} {k : ℕ} (hk : yCoeff hpbw k q ≠ 0) :
    k ≤ yDeg hpbw q := by
  by_contra hlt
  exact hk (yCoeff_eq_zero_of_yDeg_lt hpbw (by omega))

private theorem yDeg_xAlgHom_mul_y_pow (hpbw : HasPBWBasis R a b c) {p : R[X]} (hp : p ≠ 0)
    (k : ℕ) : yDeg hpbw (xAlgHom R a b c p * y R a b c ^ k) = k := by
  apply le_antisymm (yDeg_xAlgHom_mul_y_pow_le hpbw p k)
  refine le_yDeg_of_yCoeff_ne_zero hpbw ?_
  rw [yCoeff_xAlgHom_mul_y_pow_self]
  exact hp

private theorem yDeg_add_le (hpbw : HasPBWBasis R a b c)
    (p q : QuadraticSkewAlgebra R a b c) :
    yDeg hpbw (p + q) ≤ max (yDeg hpbw p) (yDeg hpbw q) := by
  refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
  rw [map_add, yCoeff_eq_zero_of_yDeg_lt hpbw (by omega),
    yCoeff_eq_zero_of_yDeg_lt hpbw (by omega), add_zero]

private theorem yDeg_finsetSum_le {ι : Type*} (hpbw : HasPBWBasis R a b c) (s : Finset ι)
    (f : ι → QuadraticSkewAlgebra R a b c) {N : ℕ} (hN : ∀ i ∈ s, yDeg hpbw (f i) ≤ N) :
    yDeg hpbw (∑ i ∈ s, f i) ≤ N := by
  refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  exact yCoeff_eq_zero_of_yDeg_lt hpbw (lt_of_le_of_lt (hN i hi) hj)

private theorem y_pow_mul_x_pow_a_zero_zero_aux (a : R) (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    y R a 0 0 ^ i * x R a 0 0 ^ k = a ^ i • x R a 0 0 ^ (i + k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    calc
      y R a 0 0 ^ (i + 1) * x R a 0 0 ^ (k' + 1)
          = y R a 0 0 * (y R a 0 0 ^ i * x R a 0 0 ^ (k' + 1)) := by rw [pow_succ', mul_assoc]
      _ = a ^ i • (y R a 0 0 * x R a 0 0 ^ (i + (k' + 1))) := by rw [ih, mul_smul_comm]
      _ = a ^ i • ((y R a 0 0 * x R a 0 0) * x R a 0 0 ^ (i + k')) := by
          have hexp : i + (k' + 1) = 1 + (i + k') := by omega
          rw [hexp, pow_add, pow_one, mul_assoc]
      _ = a ^ (i + 1) • x R a 0 0 ^ (i + 1 + (k' + 1)) := by
          have hyx : y R a 0 0 * x R a 0 0 = a • x R a 0 0 ^ 2 := by simpa using y_mul_x R a 0 0
          have hexp : 2 + (i + k') = i + 1 + (k' + 1) := by omega
          rw [hyx, smul_mul_assoc, smul_smul, ← pow_add, hexp, pow_succ]

private theorem lastColDet_fin_four {w : ℕ} (M : Matrix (Fin 4) (Fin w) R[X]) (hrw : 4 ≤ w)
    (H : Fin 4 → QuadraticSkewAlgebra R a b c) :
    lastColDet R a b c M (by decide : 0 < 4) hrw H =
      xAlgHom R a b c (-(M.submatrix ![1, 2, 3] ![Fin.castLE hrw 0, Fin.castLE hrw 1,
        Fin.castLE hrw 2]).det) * H 0 +
      xAlgHom R a b c ((M.submatrix ![0, 2, 3] ![Fin.castLE hrw 0, Fin.castLE hrw 1,
        Fin.castLE hrw 2]).det) * H 1 +
      xAlgHom R a b c (-(M.submatrix ![0, 1, 3] ![Fin.castLE hrw 0, Fin.castLE hrw 1,
        Fin.castLE hrw 2]).det) * H 2 +
      xAlgHom R a b c ((M.submatrix ![0, 1, 2] ![Fin.castLE hrw 0, Fin.castLE hrw 1,
        Fin.castLE hrw 2]).det) * H 3 := by
  rw [lastColDet_def, Fin.sum_univ_four]
  have hc0 : lastColCofactor M (by decide : 0 < 4) hrw 0 =
      -(M.submatrix ![1, 2, 3] ![Fin.castLE hrw 0, Fin.castLE hrw 1,
        Fin.castLE hrw 2]).det := by
    simp only [lastColCofactor_def, Matrix.cramer_apply, Matrix.det_succ_column_zero,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.det_isEmpty, Matrix.updateCol_apply, Pi.single_apply, baseLastZero_apply,
      Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
    dsimp
    ring
  have hc1 : lastColCofactor M (by decide : 0 < 4) hrw 1 =
      (M.submatrix ![0, 2, 3] ![Fin.castLE hrw 0, Fin.castLE hrw 1,
        Fin.castLE hrw 2]).det := by
    simp only [lastColCofactor_def, Matrix.cramer_apply, Matrix.det_succ_column_zero,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.det_isEmpty, Matrix.updateCol_apply, Pi.single_apply, baseLastZero_apply,
      Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
    dsimp
    ring
  have hc2 : lastColCofactor M (by decide : 0 < 4) hrw 2 =
      -(M.submatrix ![0, 1, 3] ![Fin.castLE hrw 0, Fin.castLE hrw 1,
        Fin.castLE hrw 2]).det := by
    simp only [lastColCofactor_def, Matrix.cramer_apply, Matrix.det_succ_column_zero,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.det_isEmpty, Matrix.updateCol_apply, Pi.single_apply, baseLastZero_apply,
      Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
    dsimp
    ring
  have hc3 : lastColCofactor M (by decide : 0 < 4) hrw 3 =
      (M.submatrix ![0, 1, 2] ![Fin.castLE hrw 0, Fin.castLE hrw 1,
        Fin.castLE hrw 2]).det := by
    simp only [lastColCofactor_def, Matrix.cramer_apply, Matrix.det_succ_column_zero,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.det_isEmpty, Matrix.updateCol_apply, Pi.single_apply, baseLastZero_apply,
      Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
    dsimp
    ring
  rw [hc0, hc1, hc2, hc3]

end Helpers

/-! ### Section 5 examples in $Q(a, 0, 0)$ -/

section ExamplesAZeroZero

variable {R : Type*} [CommRing R] (a : R)

/-- In $Q(a, 0, 0)$, the elements $f = x^2 y^2$ and $g = (x^3 + x) y^2$ commute. -/
theorem commute_x_sq_y_sq_x_cube_add_x_y_sq :
    Commute (x R a 0 0 ^ 2 * y R a 0 0 ^ 2)
      ((x R a 0 0 ^ 3 + x R a 0 0) * y R a 0 0 ^ 2) := by
  let X := x R a 0 0
  let Y := y R a 0 0
  have hy2x : ∀ k : ℕ, Y ^ 2 * X ^ (k + 1) = a ^ 2 • X ^ (k + 3) := fun k ↦ by
    have h := y_pow_mul_x_pow_a_zero_zero_aux (R := R) a 2 (k := k + 1) (by omega)
    have hexp : 2 + (k + 1) = k + 3 := by omega
    simpa [X, Y, hexp] using h
  have h1 : (X ^ 2 * Y ^ 2) * ((X ^ 3 + X) * Y ^ 2) =
      a ^ 2 • (X ^ 7 * Y ^ 2) + a ^ 2 • (X ^ 5 * Y ^ 2) := by
    calc
      (X ^ 2 * Y ^ 2) * ((X ^ 3 + X) * Y ^ 2)
          = X ^ 2 * (Y ^ 2 * X ^ 3) * Y ^ 2 + X ^ 2 * (Y ^ 2 * X ^ 1) * Y ^ 2 := by
              simp only [add_mul, mul_add, pow_one, mul_assoc]
      _ = X ^ 2 * (a ^ 2 • X ^ 5) * Y ^ 2 + X ^ 2 * (a ^ 2 • X ^ 3) * Y ^ 2 := by
              rw [hy2x 2, hy2x 0]
      _ = a ^ 2 • (X ^ 7 * Y ^ 2) + a ^ 2 • (X ^ 5 * Y ^ 2) := by
              simp only [mul_smul_comm, smul_mul_assoc, ← pow_add]
  have h2 : ((X ^ 3 + X) * Y ^ 2) * (X ^ 2 * Y ^ 2) =
      a ^ 2 • (X ^ 7 * Y ^ 2) + a ^ 2 • (X ^ 5 * Y ^ 2) := by
    calc
      ((X ^ 3 + X) * Y ^ 2) * (X ^ 2 * Y ^ 2)
          = (X ^ 3 + X) * (Y ^ 2 * X ^ 2) * Y ^ 2 := by simp only [mul_assoc]
      _ = (X ^ 3 + X) * (a ^ 2 • X ^ 4) * Y ^ 2 := by rw [hy2x 1]
      _ = a ^ 2 • (X ^ 7 * Y ^ 2) + a ^ 2 • (X ^ 5 * Y ^ 2) := by
              simp only [add_mul, mul_smul_comm, smul_mul_assoc, ← pow_add]
              rw [← pow_succ' X 4, smul_add]
  exact h1.trans h2.symm

/-- For the commuting pair $f = x^2 y^2$, $g = (x^3 + x) y^2$ in $Q(a, 0, 0)$, the Burchnall-Chaundy
resultant $\mathrm{Res}(f - s, g - t)$ vanishes identically. -/
theorem bcResultant_x_sq_y_sq_x_cube_add_x_y_sq [Nontrivial R] :
    bcResultant (hasPBWBasis_a_zero_zero R a)
      (x R a 0 0 ^ 2 * y R a 0 0 ^ 2)
      ((x R a 0 0 ^ 3 + x R a 0 0) * y R a 0 0 ^ 2) = 0 := by
  let hpbw := hasPBWBasis_a_zero_zero R a
  let hpbwSt := hasPBWBasis_stPoly hpbw
  let X := x R a 0 0
  let Y := y R a 0 0
  let Xs := x (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
  let Ys := y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
  let sA := algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varS R)
  let tA := algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varT R)
  let f := X ^ 2 * Y ^ 2
  let g := (X ^ 3 + X) * Y ^ 2
  have hf_deg : yDeg hpbw f = 2 := by
    have heq : f = xAlgHom R a 0 0 (Polynomial.X ^ 2) * Y ^ 2 := by simp [f, X, Y]
    rw [heq]
    refine yDeg_xAlgHom_mul_y_pow hpbw (fun h0 ↦ ?_) 2
    have h1 := congrArg (fun p : R[X] ↦ p.coeff 2) h0
    simp at h1
  have hg_deg : yDeg hpbw g = 2 := by
    have heq : g = xAlgHom R a 0 0 (Polynomial.X ^ 3 + Polynomial.X) * Y ^ 2 := by
      simp [g, X, Y, add_mul]
    rw [heq]
    refine yDeg_xAlgHom_mul_y_pow hpbw (fun h0 ↦ ?_) 2
    have h1 := congrArg (fun p : R[X] ↦ p.coeff 1) h0
    simp at h1
  have hfs_deg : yDeg hpbwSt (stEmbed R a 0 0 f - sA) = 2 := by
    rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hf_deg]
  have hgt_deg : yDeg hpbwSt (stEmbed R a 0 0 g - tA) = 2 := by
    rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hg_deg]
  have hyx_s : Ys * Xs = (MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 2 := by
    simpa [Xs, Ys] using y_mul_x (MvPolynomial (Fin 2) R)
      (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
  have hrow0 : stEmbed R a 0 0 f - sA =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (Polynomial.X ^ 2) * Ys ^ 2 +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (-Polynomial.C (varS R)) := by
    simp [f, X, Y, Ys, sA, sub_eq_add_neg]
  have hrow1 : Ys * (stEmbed R a 0 0 f - sA) =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (Polynomial.C (MvPolynomial.C a) * Polynomial.X ^ 3) * Ys ^ 2 +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (-Polynomial.C (varS R)) * Ys := by
    rw [hrow0, mul_add]
    have ht1 : Ys * (xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0)
        (MvPolynomial.C 0) (Polynomial.X ^ 2) * Ys ^ 2) =
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (Polynomial.C (MvPolynomial.C a) * Polynomial.X ^ 3) * Ys ^ 2 := by
      have hyx2 : Ys * Xs ^ 2 = (MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 3 := by
        calc
          Ys * Xs ^ 2 = (Ys * Xs) * Xs := by rw [sq, mul_assoc]
          _ = ((MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 2) * Xs := by rw [hyx_s]
          _ = (MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 3 := by
            rw [smul_mul_assoc, ← pow_succ]
      have hyx2' := hyx2
      dsimp only [Xs] at hyx2'
      simp only [map_pow, xAlgHom_X, map_mul, xAlgHom_C, ← mul_assoc, hyx2',
        smul_mul_assoc, ← Algebra.smul_def]
    have ht2 : Ys * xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0)
        (MvPolynomial.C 0) (-Polynomial.C (varS R)) =
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (-Polynomial.C (varS R)) * Ys := by
      simp only [map_neg, xAlgHom_C, mul_neg, neg_mul, Algebra.commutes]
    rw [ht1, ht2]
  have hrow2 : stEmbed R a 0 0 g - tA =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (Polynomial.X ^ 3 + Polynomial.X) * Ys ^ 2 +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (-Polynomial.C (varT R)) := by
    simp [g, X, Y, Ys, tA, add_mul, sub_eq_add_neg]
  have hrow3 : Ys * (stEmbed R a 0 0 g - tA) =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (Polynomial.C (MvPolynomial.C a) * (Polynomial.X ^ 4 + Polynomial.X ^ 2)) * Ys ^ 2 +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (-Polynomial.C (varT R)) * Ys := by
    rw [hrow2, mul_add]
    have ht1 : Ys * (xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0)
        (MvPolynomial.C 0) (Polynomial.X ^ 3 + Polynomial.X) * Ys ^ 2) =
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (Polynomial.C (MvPolynomial.C a) * (Polynomial.X ^ 4 + Polynomial.X ^ 2)) * Ys ^ 2 := by
      have hyx3 : Ys * Xs ^ 3 = (MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 4 := by
        calc
          Ys * Xs ^ 3 = (Ys * Xs) * Xs ^ 2 := by
            rw [show Xs ^ 3 = Xs * Xs ^ 2 by rw [← pow_succ'], mul_assoc]
          _ = ((MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 2) * Xs ^ 2 := by rw [hyx_s]
          _ = (MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 4 := by
            rw [smul_mul_assoc, ← pow_add]
      have hyx3' := hyx3
      have hyx_s' := hyx_s
      dsimp only [Xs] at hyx3' hyx_s'
      simp only [map_add, map_pow, xAlgHom_X, map_mul, xAlgHom_C, add_mul, mul_add, ← mul_assoc,
        hyx3', hyx_s', smul_mul_assoc, ← Algebra.smul_def]
    have ht2 : Ys * xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0)
        (MvPolynomial.C 0) (-Polynomial.C (varT R)) =
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (-Polynomial.C (varT R)) * Ys := by
      simp only [map_neg, xAlgHom_C, mul_neg, neg_mul, Algebra.commutes]
    rw [ht1, ht2]
  rw [bcResultant_def, yResultant_def]
  have hpos : 0 < yDeg hpbwSt (stEmbed R a 0 0 g - tA) +
      yDeg hpbwSt (stEmbed R a 0 0 f - sA) := by omega
  rw [dite_eq_left_of_eq_true (eq_true hpos)]
  have h1 : yDeg hpbwSt (stEmbed R a 0 0 f - sA) = 2 := hfs_deg
  have h2 : yDeg hpbwSt (stEmbed R a 0 0 g - tA) = 2 := hgt_deg
  revert hpos h1 h2
  generalize yDeg hpbwSt (stEmbed R a 0 0 f - sA) = d1
  generalize yDeg hpbwSt (stEmbed R a 0 0 g - tA) = d2
  rintro hpos rfl rfl
  set seq := resSeq (stEmbed R a 0 0 f - sA) (stEmbed R a 0 0 g - tA) 2 2
  have hs0 : seq 0 = stEmbed R a 0 0 f - sA := by
    have : (0 : Fin 4) = Fin.castAdd 2 (⟨0, by omega⟩ : Fin 2) := Fin.ext rfl
    dsimp only [seq]; rw [this, resSeq_castAdd]; simp only [pow_zero, one_mul]
  have hs1 : seq 1 = Ys * (stEmbed R a 0 0 f - sA) := by
    have : (1 : Fin 4) = Fin.castAdd 2 (⟨1, by omega⟩ : Fin 2) := Fin.ext rfl
    dsimp only [seq, Ys]; rw [this, resSeq_castAdd]; simp only [pow_one]
  have hs2 : seq 2 = stEmbed R a 0 0 g - tA := by
    have : (2 : Fin 4) = Fin.natAdd (m := 2) 2 (⟨0, by omega⟩ : Fin 2) := Fin.ext rfl
    dsimp only [seq]; rw [this, resSeq_natAdd]; simp only [pow_zero, one_mul]
  have hs3 : seq 3 = Ys * (stEmbed R a 0 0 g - tA) := by
    have : (3 : Fin 4) = Fin.natAdd (m := 2) 2 (⟨1, by omega⟩ : Fin 2) := Fin.ext rfl
    dsimp only [seq, Ys]; rw [this, resSeq_natAdd]; simp only [pow_one]
  have hmax : seqMaxYDeg hpbwSt seq ≤ 2 := by
    rw [seqMaxYDeg_def]
    refine Finset.sup_le fun r _ ↦ ?_
    rcases r with ⟨r, hr⟩
    have hr4 : r < 4 := hr
    rcases r with _ | _ | _ | _ | r
    · have h0 : (⟨0, hr⟩ : Fin 4) = 0 := rfl
      change yDeg hpbwSt (seq ⟨0, hr⟩) ≤ 2; rw [h0, hs0, hfs_deg]
    · have h1 : (⟨1, hr⟩ : Fin 4) = 1 := rfl
      change yDeg hpbwSt (seq ⟨1, hr⟩) ≤ 2; rw [h1, hs1, hrow1]
      exact (yDeg_add_le hpbwSt _ _).trans (max_le
        ((yDeg_xAlgHom_mul_y_pow_le hpbwSt _ 2).trans le_rfl)
        ((yDeg_xAlgHom_mul_y_le hpbwSt _).trans (by omega)))
    · have h2 : (⟨2, hr⟩ : Fin 4) = 2 := rfl
      change yDeg hpbwSt (seq ⟨2, hr⟩) ≤ 2; rw [h2, hs2, hgt_deg]
    · have h3 : (⟨3, hr⟩ : Fin 4) = 3 := rfl
      change yDeg hpbwSt (seq ⟨3, hr⟩) ≤ 2; rw [h3, hs3, hrow3]
      exact (yDeg_add_le hpbwSt _ _).trans (max_le
        ((yDeg_xAlgHom_mul_y_pow_le hpbwSt _ 2).trans le_rfl)
        ((yDeg_xAlgHom_mul_y_le hpbwSt _).trans (by omega)))
    · omega
  exact seqDetPoly_eq_zero_of_maxYDeg_add_one_lt hpbwSt seq hpos (by omega) (by omega)

private theorem ex52_row0 :
    stEmbed R a 0 0 (y R a 0 0 ^ 2) -
      algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varS R) =
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) 1 *
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) ^ 2 +
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
      (-Polynomial.C (varS R)) := by
  simp [sub_eq_add_neg]

private theorem ex52_row1 :
    y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) *
      (stEmbed R a 0 0 (y R a 0 0 ^ 2) -
        algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varS R)) =
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) 1 *
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) ^ 3 +
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
      (-Polynomial.C (varS R)) *
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) := by
  rw [ex52_row0, mul_add]
  have ht1 : y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) *
      (xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) 1 *
        y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) ^ 2) =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) 1 *
        y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0)
          (MvPolynomial.C 0) ^ 3 := by
    simp [pow_succ']
  have ht2 : y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) *
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (-Polynomial.C (varS R)) =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (-Polynomial.C (varS R)) *
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) := by
    simp only [map_neg, xAlgHom_C, mul_neg, neg_mul, Algebra.commutes]
  rw [ht1, ht2]

private theorem ex52_row2 :
    stEmbed R a 0 0 ((x R a 0 0 ^ 2 + 1) * y R a 0 0 ^ 2 + 1) -
      algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varT R) =
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
      (Polynomial.X ^ 2 + 1) *
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) ^ 2 +
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
      (Polynomial.C (1 - varT R)) := by
  simp [add_mul, sub_eq_add_neg, add_assoc, add_left_comm]

private theorem ex52_row3 :
    y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) *
      (stEmbed R a 0 0 ((x R a 0 0 ^ 2 + 1) * y R a 0 0 ^ 2 + 1) -
        algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varT R)) =
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) 1 *
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) ^ 3 +
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
      (Polynomial.C (MvPolynomial.C a) * Polynomial.X ^ 3) *
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) ^ 2 +
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
      (Polynomial.C (1 - varT R)) *
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) := by
  rw [ex52_row2, mul_add]
  let Xs := x (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
  let Ys := y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
  have hyx_s : Ys * Xs = (MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 2 := by
    have h := y_mul_x (MvPolynomial (Fin 2) R)
      (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
    dsimp only [Xs, Ys] at h ⊢
    rw [h]; simp only [map_zero, zero_smul, add_zero]
  have ht1 : Ys *
      (xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (Polynomial.X ^ 2 + 1) * Ys ^ 2) =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) 1 *
        Ys ^ 3 +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (Polynomial.C (MvPolynomial.C a) * Polynomial.X ^ 3) * Ys ^ 2 := by
    have hyx2 : Ys * Xs ^ 2 = (MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 3 := by
      calc
        Ys * Xs ^ 2 = (Ys * Xs) * Xs := by rw [sq, mul_assoc]
        _ = ((MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 2) * Xs := by rw [hyx_s]
        _ = (MvPolynomial.C a : MvPolynomial (Fin 2) R) • Xs ^ 3 := by
          rw [smul_mul_assoc, ← pow_succ]
    have hyx2' : Ys *
        x (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) ^ 2 =
        (MvPolynomial.C a : MvPolynomial (Fin 2) R) •
          x (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0)
            (MvPolynomial.C 0) ^ 3 := hyx2
    dsimp only [Ys] at hyx2' ⊢
    simp only [map_add, map_pow, xAlgHom_X, map_one, map_mul, xAlgHom_C, add_mul, mul_add,
      ← mul_assoc, hyx2', smul_mul_assoc, ← Algebra.smul_def, one_mul, ← pow_succ']
    abel
  have ht2 : Ys *
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (Polynomial.C (1 - varT R)) =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (Polynomial.C (1 - varT R)) * Ys := by
    dsimp only [Ys]
    simp only [xAlgHom_C, Algebra.commutes]
  dsimp only [Ys] at ht1 ht2
  rw [ht1, ht2, add_assoc]

/-- Explicit Burchnall-Chaundy resultant for $f = y^2$ and $g = (x^2 + 1) y^2 + 1$ in
$Q(a, 0, 0)$: $\mathrm{Res}(f - s, g - t) = (1 - t + s)((x^2 + 1) s + 1 - t)$. -/
theorem bcResultant_y_sq_x_sq_add_one_y_sq_add_one [Nontrivial R] :
    bcResultant (hasPBWBasis_a_zero_zero R a) (y R a 0 0 ^ 2)
      ((x R a 0 0 ^ 2 + 1) * y R a 0 0 ^ 2 + 1) =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        ((Polynomial.C (1 - varT R + varS R)) *
          ((Polynomial.X ^ 2 + 1) * Polynomial.C (varS R) + Polynomial.C (1 - varT R))) := by
  let hpbw := hasPBWBasis_a_zero_zero R a
  let hpbwSt := hasPBWBasis_stPoly hpbw
  let X := x R a 0 0
  let Y := y R a 0 0
  let Ys := y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
  let sA := algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varS R)
  let tA := algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varT R)
  let f := Y ^ 2
  let g := (X ^ 2 + 1) * Y ^ 2 + 1
  have hf_deg : yDeg hpbw f = 2 := by
    have heq : f = xAlgHom R a 0 0 1 * Y ^ 2 := by simp [f, Y]
    rw [heq]
    exact yDeg_xAlgHom_mul_y_pow hpbw one_ne_zero 2
  have hg_deg : yDeg hpbw g = 2 := by
    have heq : g = xAlgHom R a 0 0 (Polynomial.X ^ 2 + 1) * Y ^ 2 + xAlgHom R a 0 0 1 := by
      simp [g, X, Y, add_mul]
    have hle : yDeg hpbw g ≤ 2 := by
      rw [heq]
      exact (yDeg_add_le hpbw _ _).trans (max_le
        ((yDeg_xAlgHom_mul_y_pow_le hpbw _ 2).trans le_rfl)
        (by rw [yDeg_xAlgHom]; omega))
    have hge : 2 ≤ yDeg hpbw g := by
      refine le_yDeg_of_yCoeff_ne_zero hpbw ?_
      rw [heq, map_add, yCoeff_xAlgHom_mul_y_pow_self, yCoeff_xAlgHom]
      simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero]
      intro h0
      have hc := congrArg (fun p : R[X] ↦ p.coeff 2) h0
      simp [Polynomial.coeff_one] at hc
    omega
  have hfs_deg : yDeg hpbwSt (stEmbed R a 0 0 f - sA) = 2 := by
    rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hf_deg]
  have hgt_deg : yDeg hpbwSt (stEmbed R a 0 0 g - tA) = 2 := by
    rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hg_deg]
  have hrow0 := ex52_row0 (R := R) (a := a)
  have hrow1 := ex52_row1 (R := R) (a := a)
  have hrow2 := ex52_row2 (R := R) (a := a)
  have hrow3 := ex52_row3 (R := R) (a := a)
  rw [bcResultant_def, yResultant_def]
  have hpos : 0 < yDeg hpbwSt (stEmbed R a 0 0 g - tA) +
      yDeg hpbwSt (stEmbed R a 0 0 f - sA) := by omega
  rw [dite_eq_left_of_eq_true (eq_true hpos), seqDetPoly_eq_lastColDet]
  have h1 : yDeg hpbwSt (stEmbed R a 0 0 f - sA) = 2 := hfs_deg
  have h2 : yDeg hpbwSt (stEmbed R a 0 0 g - tA) = 2 := hgt_deg
  revert hpos h1 h2
  generalize yDeg hpbwSt (stEmbed R a 0 0 f - sA) = d1
  generalize yDeg hpbwSt (stEmbed R a 0 0 g - tA) = d2
  rintro hpos rfl rfl
  set seq := resSeq (stEmbed R a 0 0 f - sA) (stEmbed R a 0 0 g - tA) 2 2
  have hs0 : seq 0 = stEmbed R a 0 0 f - sA := by
    have : (0 : Fin 4) = Fin.castAdd 2 (⟨0, by omega⟩ : Fin 2) := Fin.ext rfl
    dsimp only [seq]; rw [this, resSeq_castAdd]; simp only [pow_zero, one_mul]
  have hs1 : seq 1 = Ys * (stEmbed R a 0 0 f - sA) := by
    have : (1 : Fin 4) = Fin.castAdd 2 (⟨1, by omega⟩ : Fin 2) := Fin.ext rfl
    dsimp only [seq, Ys]; rw [this, resSeq_castAdd]; simp only [pow_one]
  have hs2 : seq 2 = stEmbed R a 0 0 g - tA := by
    have : (2 : Fin 4) = Fin.natAdd (m := 2) 2 (⟨0, by omega⟩ : Fin 2) := Fin.ext rfl
    dsimp only [seq]; rw [this, resSeq_natAdd]; simp only [pow_zero, one_mul]
  have hs3 : seq 3 = Ys * (stEmbed R a 0 0 g - tA) := by
    have : (3 : Fin 4) = Fin.natAdd (m := 2) 2 (⟨1, by omega⟩ : Fin 2) := Fin.ext rfl
    dsimp only [seq, Ys]; rw [this, resSeq_natAdd]; simp only [pow_one]
  have hmax : seqMaxYDeg hpbwSt seq = 3 := by
    apply le_antisymm
    · rw [seqMaxYDeg_def]
      refine Finset.sup_le fun r _ ↦ ?_
      rcases r with ⟨r, hr⟩
      have hr4 : r < 4 := hr
      rcases r with _ | _ | _ | _ | r
      · have h0 : (⟨0, hr⟩ : Fin 4) = 0 := rfl
        change yDeg hpbwSt (seq ⟨0, hr⟩) ≤ 3; rw [h0, hs0, hfs_deg]; omega
      · have h1 : (⟨1, hr⟩ : Fin 4) = 1 := rfl
        change yDeg hpbwSt (seq ⟨1, hr⟩) ≤ 3; rw [h1, hs1, hrow1]
        exact (yDeg_add_le hpbwSt _ _).trans (max_le
          ((yDeg_xAlgHom_mul_y_pow_le hpbwSt _ 3).trans le_rfl)
          ((yDeg_xAlgHom_mul_y_le hpbwSt _).trans (by omega)))
      · have h2 : (⟨2, hr⟩ : Fin 4) = 2 := rfl
        change yDeg hpbwSt (seq ⟨2, hr⟩) ≤ 3; rw [h2, hs2, hgt_deg]; omega
      · have h3 : (⟨3, hr⟩ : Fin 4) = 3 := rfl
        change yDeg hpbwSt (seq ⟨3, hr⟩) ≤ 3; rw [h3, hs3, hrow3]
        exact (yDeg_add_le hpbwSt _ _).trans (max_le
          ((yDeg_add_le hpbwSt _ _).trans (max_le
            ((yDeg_xAlgHom_mul_y_pow_le hpbwSt _ 3).trans le_rfl)
            ((yDeg_xAlgHom_mul_y_pow_le hpbwSt _ 2).trans (by omega))))
          ((yDeg_xAlgHom_mul_y_le hpbwSt _).trans (by omega)))
      · omega
    · have hle := yDeg_le_seqMaxYDeg hpbwSt seq 1
      rw [hs1] at hle
      have hy3 : yDeg hpbwSt (Ys * (stEmbed R a 0 0 f - sA)) = 3 := by
        rw [hrow1]
        apply le_antisymm
        · exact (yDeg_add_le hpbwSt _ _).trans (max_le
            ((yDeg_xAlgHom_mul_y_pow_le hpbwSt _ 3).trans le_rfl)
            ((yDeg_xAlgHom_mul_y_le hpbwSt _).trans (by omega)))
        · refine le_yDeg_of_yCoeff_ne_zero hpbwSt ?_
          rw [map_add, yCoeff_xAlgHom_mul_y_pow_self]
          conv_lhs => rhs; rw [← pow_one (y _ _ _ _), yCoeff_xAlgHom_mul_y_pow]
          simp
      omega
  have hw_eq : seqColWidth hpbwSt seq = 4 := by
    rw [seqColWidth_def, hmax]; rfl
  have hle' : 4 ≤ seqColWidth hpbwSt seq := le_seqColWidth hpbwSt seq
  have hcol0 : (Fin.castLE hle' 0 : Fin (seqColWidth hpbwSt seq)).1 = 0 := rfl
  have hcol1 : (Fin.castLE hle' 1 : Fin (seqColWidth hpbwSt seq)).1 = 1 := rfl
  have hcol2 : (Fin.castLE hle' 2 : Fin (seqColWidth hpbwSt seq)).1 = 2 := rfl
  rw [lastColDet_fin_four]
  have hm00 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 0 (Fin.castLE hle' 0) = 0 := by
    rw [seqMatrix_apply, hcol0, hw_eq, hs0, hrow0, map_add,
      yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]; simp
  have hm01 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 0 (Fin.castLE hle' 1) = 1 := by
    rw [seqMatrix_apply, hcol1, hw_eq, hs0, hrow0, map_add,
      yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]; simp
  have hm02 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 0 (Fin.castLE hle' 2) = 0 := by
    rw [seqMatrix_apply, hcol2, hw_eq, hs0, hrow0, map_add,
      yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]; simp
  have hm10 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 1 (Fin.castLE hle' 0) = 1 := by
    rw [seqMatrix_apply, hcol0, hw_eq, hs1, hrow1, map_add, yCoeff_xAlgHom_mul_y_pow]
    conv_lhs => rhs; rw [← pow_one (y _ _ _ _), yCoeff_xAlgHom_mul_y_pow]
    simp
  have hm11 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 1 (Fin.castLE hle' 1) = 0 := by
    rw [seqMatrix_apply, hcol1, hw_eq, hs1, hrow1, map_add, yCoeff_xAlgHom_mul_y_pow]
    conv_lhs => rhs; rw [← pow_one (y _ _ _ _), yCoeff_xAlgHom_mul_y_pow]
    simp
  have hm12 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 1 (Fin.castLE hle' 2) =
      -Polynomial.C (varS R) := by
    rw [seqMatrix_apply, hcol2, hw_eq, hs1, hrow1, map_add, yCoeff_xAlgHom_mul_y_pow]
    conv_lhs => rhs; rw [← pow_one (y _ _ _ _), yCoeff_xAlgHom_mul_y_pow]
    simp
  have hm20 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 2 (Fin.castLE hle' 0) = 0 := by
    rw [seqMatrix_apply, hcol0, hw_eq, hs2, hrow2, map_add,
      yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]; simp
  have hm21 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 2 (Fin.castLE hle' 1) =
      Polynomial.X ^ 2 + 1 := by
    rw [seqMatrix_apply, hcol1, hw_eq, hs2, hrow2, map_add,
      yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]; simp
  have hm22 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 2 (Fin.castLE hle' 2) = 0 := by
    rw [seqMatrix_apply, hcol2, hw_eq, hs2, hrow2, map_add,
      yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom]; simp
  have hm30 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 3 (Fin.castLE hle' 0) = 1 := by
    rw [seqMatrix_apply, hcol0, hw_eq, hs3, hrow3, map_add, map_add,
      yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom_mul_y_pow]
    conv_lhs => rhs; rw [← pow_one (y _ _ _ _), yCoeff_xAlgHom_mul_y_pow]
    simp
  have hm32 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 3 (Fin.castLE hle' 2) =
      Polynomial.C (1 - varT R) := by
    rw [seqMatrix_apply, hcol2, hw_eq, hs3, hrow3, map_add, map_add,
      yCoeff_xAlgHom_mul_y_pow, yCoeff_xAlgHom_mul_y_pow]
    conv_lhs => rhs; rw [← pow_one (y _ _ _ _), yCoeff_xAlgHom_mul_y_pow]
    simp
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  dsimp
  simp only [hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22, hm30, hm32]
  rw [hs0, hs2, hrow0, hrow2]
  simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, sub_zero, zero_sub,
    map_zero, mul_add, ← mul_assoc, ← map_neg, ← map_add, ← map_mul]
  have hcomb : ∀ p q : (MvPolynomial (Fin 2) R)[X],
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) p *
        y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) ^ 2 +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) q *
        y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0) ^ 2 =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (p + q) *
        y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0)
          (MvPolynomial.C 0) ^ 2 := by
    intro p q; rw [← add_mul, map_add]
  rw [add_assoc, add_left_comm _ (_ * _ ^ 2), ← add_assoc, hcomb]
  have hpq : -((Polynomial.X ^ 2 + 1) * Polynomial.C (1 - varT R) -
      (Polynomial.C (-varS R) * Polynomial.X ^ 2 + Polynomial.C (-varS R))) +
      (Polynomial.C (-(-(1 - varT R) + -varS R)) * Polynomial.X ^ 2 +
        Polynomial.C (-(-(1 - varT R) + -varS R))) = 0 := by
    simp only [map_add, map_sub, map_neg]
    ring
  simp only [hpq, map_zero, zero_mul, zero_add, ← map_add]
  congr 1
  simp only [map_add, map_sub, map_neg, map_mul]
  ring

/-! ### Linear case in $Q(a, 0, 0)$ -/

/-- Exact resultant $\mathrm{Res}(f - s, g - t)$ for $y$-degree-$1$ elements $f = p_0 + p_1 y$ and
$g = q_0 + q_1 y$ in $Q(a, 0, 0)$ ($p_1 \ne 0$, $q_1 \ne 0$) under descending $y$-degree column
ordering: $\mathrm{Res}(f - s, g - t) = -(p_1 t - q_1 s + p_0 q_1 - q_0 p_1)$. -/
theorem bcResultant_linear_a_zero_zero {p₀ p₁ q₀ q₁ : R[X]} (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) :
    let hpbw := hasPBWBasis_a_zero_zero R a
    let f := xAlgHom R a 0 0 p₀ + xAlgHom R a 0 0 p₁ * y R a 0 0
    let g := xAlgHom R a 0 0 q₀ + xAlgHom R a 0 0 q₁ * y R a 0 0
    bcResultant hpbw f g =
      -xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (p₁.map MvPolynomial.C * Polynomial.C (varT R) -
          q₁.map MvPolynomial.C * Polynomial.C (varS R) +
          (p₀ * q₁ - q₀ * p₁).map MvPolynomial.C) := by
  intro hpbw f g
  have hy1_0 : y R a 0 0 = y R a 0 0 ^ 1 := (pow_one _).symm
  have hf_deg : yDeg hpbw f = 1 := by
    apply le_antisymm
    · refine (yDeg_add_le hpbw _ _).trans (max_le
        (by rw [yDeg_xAlgHom]; omega) ?_)
      conv_lhs => arg 2; rw [hy1_0]
      exact (yDeg_xAlgHom_mul_y_pow_le hpbw _ 1).trans le_rfl
    · refine le_yDeg_of_yCoeff_ne_zero hpbw ?_
      rw [map_add, yCoeff_xAlgHom]
      conv_lhs => arg 2; rw [hy1_0, yCoeff_xAlgHom_mul_y_pow_self]
      simpa using hp₁
  have hg_deg : yDeg hpbw g = 1 := by
    apply le_antisymm
    · refine (yDeg_add_le hpbw _ _).trans (max_le
        (by rw [yDeg_xAlgHom]; omega) ?_)
      conv_lhs => arg 2; rw [hy1_0]
      exact (yDeg_xAlgHom_mul_y_pow_le hpbw _ 1).trans le_rfl
    · refine le_yDeg_of_yCoeff_ne_zero hpbw ?_
      rw [map_add, yCoeff_xAlgHom]
      conv_lhs => arg 2; rw [hy1_0, yCoeff_xAlgHom_mul_y_pow_self]
      simpa using hq₁
  let hpbwSt := hasPBWBasis_stPoly hpbw
  let Ys := y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
  let sA := algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varS R)
  let tA := algebraMap (MvPolynomial (Fin 2) R) (StPoly R a 0 0) (varT R)
  have hfs_deg : yDeg hpbwSt (stEmbed R a 0 0 f - sA) = 1 := by
    rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hf_deg]
  have hgt_deg : yDeg hpbwSt (stEmbed R a 0 0 g - tA) = 1 := by
    rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hg_deg]
  rw [bcResultant_def, yResultant_def]
  have hpos : 0 < yDeg hpbwSt (stEmbed R a 0 0 g - tA) +
      yDeg hpbwSt (stEmbed R a 0 0 f - sA) := by omega
  rw [dite_eq_left hpos, seqDetPoly_eq_lastColDet]
  have h1 : yDeg hpbwSt (stEmbed R a 0 0 f - sA) = 1 := hfs_deg
  have h2 : yDeg hpbwSt (stEmbed R a 0 0 g - tA) = 1 := hgt_deg
  revert hpos h1 h2
  generalize yDeg hpbwSt (stEmbed R a 0 0 f - sA) = d1
  generalize yDeg hpbwSt (stEmbed R a 0 0 g - tA) = d2
  rintro hpos rfl rfl
  set seq := resSeq (stEmbed R a 0 0 f - sA) (stEmbed R a 0 0 g - tA) 1 1
  have hmax : seqMaxYDeg hpbwSt seq = 1 := by
    apply le_antisymm
    · rw [seqMaxYDeg_def]
      refine Finset.sup_le fun r _ ↦ ?_
      refine Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) r
      · have hk0 : k.1 = 0 := by omega
        have hseqk : seq (Fin.castAdd 1 k) = stEmbed R a 0 0 f - sA := by
          dsimp only [seq]
          rw [resSeq_castAdd, hk0, pow_zero, one_mul]
        rw [hseqk, hfs_deg]
      · have hj0 : j.1 = 0 := by omega
        have hseqj : seq (Fin.natAdd 1 j) = stEmbed R a 0 0 g - tA := by
          dsimp only [seq]
          rw [resSeq_natAdd, hj0, pow_zero, one_mul]
        rw [hseqj, hgt_deg]
    · have hle := yDeg_le_seqMaxYDeg hpbwSt seq (Fin.castAdd 1 ⟨0, by omega⟩)
      have hseq0 : seq (Fin.castAdd 1 ⟨0, by omega⟩) = stEmbed R a 0 0 f - sA := by
        dsimp only [seq]
        rw [resSeq_castAdd]; simp only [pow_zero, one_mul]
      rw [hseq0] at hle
      rw [hfs_deg] at hle
      exact hle
  have hw_eq : seqColWidth hpbwSt seq = 2 := by
    rw [seqColWidth_def, hmax]; rfl
  have hle' : 2 ≤ seqColWidth hpbwSt seq := le_seqColWidth hpbwSt seq
  rw [lastColDet_fin_two]
  have hcol0 : (Fin.castLE hle' 0 : Fin (seqColWidth hpbwSt seq)).1 = 0 := rfl
  have hfs_nf : stEmbed R a 0 0 f - sA =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (p₁.map MvPolynomial.C) * Ys +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (p₀.map MvPolynomial.C - Polynomial.C (varS R)) := by
    simp only [f, Ys, sA, map_add, map_mul, map_neg, stEmbed_xAlgHom, stEmbed_y, sub_eq_add_neg,
      ← xAlgHom_C (a := MvPolynomial.C a) (b := MvPolynomial.C 0) (c := MvPolynomial.C 0)]
    abel
  have hgt_nf : stEmbed R a 0 0 g - tA =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (q₁.map MvPolynomial.C) * Ys +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
        (q₀.map MvPolynomial.C - Polynomial.C (varT R)) := by
    simp only [g, Ys, tA, map_add, map_mul, map_neg, stEmbed_xAlgHom, stEmbed_y, sub_eq_add_neg,
      ← xAlgHom_C (a := MvPolynomial.C a) (b := MvPolynomial.C 0) (c := MvPolynomial.C 0)]
    abel
  have hs0 : seq 0 = stEmbed R a 0 0 f - sA := by
    have : (0 : Fin 2) = Fin.castAdd 1 (⟨0, by omega⟩ : Fin 1) := Fin.ext rfl
    dsimp only [seq]
    rw [this, resSeq_castAdd]; simp
  have hs1 : seq 1 = stEmbed R a 0 0 g - tA := by
    have : (1 : Fin 2) = Fin.natAdd 1 (⟨0, by omega⟩ : Fin 1) := Fin.ext rfl
    dsimp only [seq]
    rw [this, resSeq_natAdd]; simp
  have hy1 : Ys = Ys ^ 1 := (pow_one Ys).symm
  have hm00 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 0 (Fin.castLE hle' 0) =
      p₁.map MvPolynomial.C := by
    rw [seqMatrix_apply, hcol0, hw_eq, hs0, hfs_nf, map_add, yCoeff_xAlgHom]
    conv_lhs => rw [hy1, show 2 - 1 - 0 = 1 by decide, yCoeff_xAlgHom_mul_y_pow_self]
    simp
  have hm10 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 1 (Fin.castLE hle' 0) =
      q₁.map MvPolynomial.C := by
    rw [seqMatrix_apply, hcol0, hw_eq, hs1, hgt_nf, map_add, yCoeff_xAlgHom]
    conv_lhs => rw [hy1, show 2 - 1 - 0 = 1 by decide, yCoeff_xAlgHom_mul_y_pow_self]
    simp
  rw [hm00, hm10, hs0, hs1, hfs_nf, hgt_nf]
  simp only [mul_add, ← mul_assoc, ← map_mul]
  have halg :
      p₁.map MvPolynomial.C * (q₀.map MvPolynomial.C - Polynomial.C (varT R)) -
        q₁.map MvPolynomial.C * (p₀.map MvPolynomial.C - Polynomial.C (varS R)) =
      -(p₁.map MvPolynomial.C * Polynomial.C (varT R) -
          q₁.map MvPolynomial.C * Polynomial.C (varS R) +
          (p₀ * q₁ - q₀ * p₁).map MvPolynomial.C) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul]
    ring
  rw [mul_comm (q₁.map MvPolynomial.C) (p₁.map MvPolynomial.C)]
  calc
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (p₁.map MvPolynomial.C * q₁.map MvPolynomial.C) * Ys +
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (p₁.map MvPolynomial.C * (q₀.map MvPolynomial.C - Polynomial.C (varT R))) -
      (xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (p₁.map MvPolynomial.C * q₁.map MvPolynomial.C) * Ys +
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (q₁.map MvPolynomial.C * (p₀.map MvPolynomial.C - Polynomial.C (varS R))))
      = xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (p₁.map MvPolynomial.C * (q₀.map MvPolynomial.C - Polynomial.C (varT R))) -
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (q₁.map MvPolynomial.C * (p₀.map MvPolynomial.C - Polynomial.C (varS R))) := by abel
    _ = -xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C 0) (MvPolynomial.C 0)
          (p₁.map MvPolynomial.C * Polynomial.C (varT R) -
            q₁.map MvPolynomial.C * Polynomial.C (varS R) +
            (p₀ * q₁ - q₀ * p₁).map MvPolynomial.C) := by
        rw [← map_sub, halg, map_neg]

/-- Over any commutative ring `R`, the resultant $\mathrm{Res}(f - s, g - t)$ of two
$y$-degree-$1$ elements $f = p_0 + p_1 y$ and $g = q_0 + q_1 y$ in $Q(a, 0, 0)$ ($p_1 \ne 0$,
$q_1 \ne 0$) is nonzero. -/
theorem bcResultant_linear_ne_zero_a_zero_zero
    {p₀ p₁ q₀ q₁ : R[X]} (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) :
    bcResultant (hasPBWBasis_a_zero_zero R a)
      (xAlgHom R a 0 0 p₀ + xAlgHom R a 0 0 p₁ * y R a 0 0)
      (xAlgHom R a 0 0 q₀ + xAlgHom R a 0 0 q₁ * y R a 0 0) ≠ 0 := by
  intro hzero
  rw [bcResultant_linear_a_zero_zero a hp₁ hq₁, neg_eq_zero] at hzero
  let hpbwSt := hasPBWBasis_stPoly (hasPBWBasis_a_zero_zero R a)
  have h1 := congrArg (yCoeff hpbwSt 0) hzero
  rw [yCoeff_xAlgHom, ite_eq_left (rfl : (0 : ℕ) = 0), map_zero] at h1
  obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr hq₁
  rw [Polynomial.mem_support_iff] at hm
  have hc := congrArg
    (fun P : (MvPolynomial (Fin 2) R)[X] ↦ (P.coeff m).coeff (Finsupp.single 0 1)) h1
  simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_map,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply, Finsupp.zero_apply,
    MvPolynomial.coeff_C] at hc
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    Finsupp.add_apply, Finsupp.neg_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hc
  have hne_st : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
    intro h
    have hv := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    simp at hv
  have hne_0s : (Finsupp.single (0 : Fin 2) 1) ≠ 0 := by
    intro h
    have hv := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    simp at hv
  have ht0 : (varT R).coeff (Finsupp.single 0 1) = 0 := by
    rw [varT_def, MvPolynomial.coeff_X, ite_eq_right (fun h ↦ hne_st h.symm)]
  have hs1 : (varS R).coeff (Finsupp.single 0 1) = 1 := by
    rw [varS_def, MvPolynomial.coeff_X]
    simp
  rw [ht0, hs1, ite_eq_right (fun h ↦ hne_0s h.symm)] at hc
  simp only [mul_zero, mul_one, zero_add, add_zero, neg_eq_zero] at hc
  exact hm hc

private theorem y_pow_mul_xAlgHom_a_zero_zero (a : R) (m : ℕ) (p : R[X]) :
    ∃ (q₀ q₁ : R[X]),
      y R a 0 0 ^ m * xAlgHom R a 0 0 p =
        xAlgHom R a 0 0 q₀ * y R a 0 0 ^ m + xAlgHom R a 0 0 q₁ := by
  refine Polynomial.induction_on' p (fun p q ⟨p₀, p₁, hp⟩ ⟨q₀, q₁, hq⟩ ↦ ?_) (fun k r ↦ ?_)
  · refine ⟨p₀ + q₀, p₁ + q₁, ?_⟩
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  · cases k with
    | zero =>
      refine ⟨Polynomial.C r, 0, ?_⟩
      simp [Algebra.commutes]
    | succ k =>
      refine ⟨0, Polynomial.C (r * a ^ m) * Polynomial.X ^ (m + (k + 1)), ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_zero, zero_mul, zero_add, map_mul, xAlgHom_C, map_pow, xAlgHom_X,
        ← Algebra.smul_def, mul_smul_comm]
      rw [y_pow_mul_x_pow_a_zero_zero (R := R) a m (Nat.succ_pos k), smul_smul]
      simp only [Algebra.smul_def, map_mul, map_pow, mul_assoc]

/-- For any $y$-linear elements $f = p_0 + p_1 y$ and $g = q_0 + q_1 y$ in $Q(a, 0, 0)$, the linear
bivariate polynomial $F_0(s, t) = p_1 t - q_1 s + (p_0 q_1 - q_0 p_1) \in R[x][s, t]$ satisfies
$F_0(f, g) = 0$. -/
theorem evalBivarXPoly_linear_annihilator_a_zero_zero (p₀ p₁ q₀ q₁ : R[X]) :
    let f := xAlgHom R a 0 0 p₀ + xAlgHom R a 0 0 p₁ * y R a 0 0
    let g := xAlgHom R a 0 0 q₀ + xAlgHom R a 0 0 q₁ * y R a 0 0
    let F₀ : MvPolynomial (Fin 2) R[X] :=
      MvPolynomial.C p₁ * MvPolynomial.X 1 - MvPolynomial.C q₁ * MvPolynomial.X 0 +
        MvPolynomial.C (p₀ * q₁ - q₀ * p₁)
    evalBivarXPoly R a 0 0 f g F₀ = 0 := by
  intro f g F₀
  simp only [F₀, map_add, map_sub, evalBivarXPoly_C_mul, evalBivarXPoly_X_one,
    evalBivarXPoly_X_zero, evalBivarXPoly_C]
  have hxpq : xAlgHom R a 0 0 p₁ * xAlgHom R a 0 0 q₀ =
      xAlgHom R a 0 0 q₀ * xAlgHom R a 0 0 p₁ := by
    rw [← map_mul, ← map_mul, mul_comm p₁ q₀]
  have hxqp : xAlgHom R a 0 0 q₁ * xAlgHom R a 0 0 p₀ =
      xAlgHom R a 0 0 p₀ * xAlgHom R a 0 0 q₁ := by
    rw [← map_mul, ← map_mul, mul_comm q₁ p₀]
  have hlead : xAlgHom R a 0 0 p₁ * xAlgHom R a 0 0 q₁ =
      xAlgHom R a 0 0 q₁ * xAlgHom R a 0 0 p₁ := by
    rw [← map_mul, ← map_mul, mul_comm]
  have htop : xAlgHom R a 0 0 p₁ * xAlgHom R a 0 0 q₁ * y R a 0 0 =
      xAlgHom R a 0 0 q₁ * xAlgHom R a 0 0 p₁ * y R a 0 0 := by rw [hlead]
  dsimp only [f, g]
  simp only [mul_add, ← mul_assoc, hxpq, hxqp, htop, map_mul]
  abel

/-! ### Degree drop and resultant vanishing in $Q(a, 0, 0)$ -/

/-- In $Q(a, 0, 0)$, if $x$ divides the leading $y$-coefficient $p_n(x)$ of $f$ (where
$n = \deg_y f$), then for every $m \ge 1$, $y^m f$ has $y$-degree strictly less than $m + n$. -/
theorem yDeg_y_pow_mul_lt_of_X_dvd {m n : ℕ} (hm : 1 ≤ m)
    {f : QuadraticSkewAlgebra R a 0 0}
    (hdeg : yDeg (hasPBWBasis_a_zero_zero R a) f = n)
    (hdvd : Polynomial.X ∣ yCoeff (hasPBWBasis_a_zero_zero R a) n f) :
    yDeg (hasPBWBasis_a_zero_zero R a) (y R a 0 0 ^ m * f) < m + n := by
  let hpbw := hasPBWBasis_a_zero_zero R a
  let X := x R a 0 0
  let Y := y R a 0 0
  have hle_pred : yDeg hpbw (Y ^ m * f) ≤ m + n - 1 := by
    have hf_sum : f = ∑ i ∈ Finset.range (n + 1),
        xAlgHom R a 0 0 (yCoeff hpbw i f) * Y ^ i := by
      refine (sum_range_xAlgHom_yCoeff_eq hpbw fun j hj ↦ ?_).symm
      rw [← hdeg] at hj
      exact yCoeff_eq_zero_of_yDeg_lt hpbw hj
    rw [hf_sum, Finset.mul_sum]
    refine yDeg_finsetSum_le hpbw _ _ fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    by_cases hin : i = n
    · subst hin
      rcases hdvd with ⟨r, hr⟩
      have hyx : Y ^ m * X = a ^ m • X ^ (m + 1) := by
        simpa [X, Y] using y_pow_mul_x_pow_a_zero_zero (R := R) a m (k := 1) le_rfl
      have hterm : Y ^ m * (xAlgHom R a 0 0 (yCoeff hpbw i f) * Y ^ i) =
          xAlgHom R a 0 0 (Polynomial.C (a ^ m) * Polynomial.X ^ (m + 1) * r) * Y ^ i := by
        rw [hr, map_mul, xAlgHom_X, ← mul_assoc, ← mul_assoc, hyx]
        simp only [map_mul, xAlgHom_C, map_pow, xAlgHom_X, Algebra.smul_def, mul_assoc]
        rfl
      rw [hterm]
      exact (yDeg_xAlgHom_mul_y_pow_le hpbw _ i).trans (by omega)
    · obtain ⟨q₀, q₁, hq⟩ := y_pow_mul_xAlgHom_a_zero_zero a m (yCoeff hpbw i f)
      have hterm : Y ^ m * (xAlgHom R a 0 0 (yCoeff hpbw i f) * Y ^ i) =
          xAlgHom R a 0 0 q₀ * Y ^ (m + i) + xAlgHom R a 0 0 q₁ * Y ^ i := by
        rw [← mul_assoc, hq, add_mul, mul_assoc, ← pow_add]
      rw [hterm]
      exact (yDeg_add_le hpbw _ _).trans (max_le
        ((yDeg_xAlgHom_mul_y_pow_le hpbw _ (m + i)).trans (by omega))
        ((yDeg_xAlgHom_mul_y_pow_le hpbw _ i).trans (by omega)))
  exact Nat.lt_of_le_of_lt hle_pred (by omega)

/-- Over any commutative ring `R`, if $f, g \in Q(a, 0, 0)$ satisfy $\deg_y f > 1$,
$\deg_y g > 1$, and $x$ divides both leading $y$-coefficients, then $\mathrm{Res}(f, g) = 0$. -/
theorem yResultant_eq_zero_of_X_dvd_leading_a_zero_zero
    {f g : QuadraticSkewAlgebra R a 0 0}
    (hn : 1 < yDeg (hasPBWBasis_a_zero_zero R a) f)
    (hm : 1 < yDeg (hasPBWBasis_a_zero_zero R a) g)
    (hdvd_f : Polynomial.X ∣ yCoeff (hasPBWBasis_a_zero_zero R a)
      (yDeg (hasPBWBasis_a_zero_zero R a) f) f)
    (hdvd_g : Polynomial.X ∣ yCoeff (hasPBWBasis_a_zero_zero R a)
      (yDeg (hasPBWBasis_a_zero_zero R a) g) g) :
    yResultant (hasPBWBasis_a_zero_zero R a) f g = 0 := by
  let hpbw := hasPBWBasis_a_zero_zero R a
  refine yResultant_eq_zero_of_maxYDeg_lt hpbw (by omega) fun idx ↦ ?_
  refine Fin.addCases (fun k : Fin (yDeg hpbw g) ↦ ?_) (fun j : Fin (yDeg hpbw f) ↦ ?_) idx
  · rw [resSeq_castAdd]
    rcases eq_or_lt_of_le (Nat.zero_le k.1) with hk0 | hk_pos
    · rw [← hk0, pow_zero, one_mul]
      omega
    · have hlt := yDeg_y_pow_mul_lt_of_X_dvd a hk_pos rfl hdvd_f
      have hk_le : k.1 + 1 ≤ yDeg hpbw g := k.2
      omega
  · rw [resSeq_natAdd]
    rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hj_pos
    · rw [← hj0, pow_zero, one_mul]
      omega
    · have hlt := yDeg_y_pow_mul_lt_of_X_dvd a hj_pos rfl hdvd_g
      have hj_le : j.1 + 1 ≤ yDeg hpbw f := j.2
      omega

end ExamplesAZeroZero

/-! ### Quantum-plane example in $Q(0, b, 0)$ -/

section ExampleZeroBZero

variable {R : Type*} [CommRing R] (b : R)

/-- In $Q(0, b, 0)$, $(x^2 y^2 + x y)(x y) = b^2 x^3 y^3 + b x^2 y^2$. -/
theorem mul_x_sq_y_sq_add_x_y_x_y_zero_b_zero :
    (x R 0 b 0 ^ 2 * y R 0 b 0 ^ 2 + x R 0 b 0 * y R 0 b 0) * (x R 0 b 0 * y R 0 b 0) =
      b ^ 2 • (x R 0 b 0 ^ 3 * y R 0 b 0 ^ 3) + b • (x R 0 b 0 ^ 2 * y R 0 b 0 ^ 2) := by
  let X := x R 0 b 0
  let Y := y R 0 b 0
  have hyx : Y * X = b • (X * Y) := by simpa [X, Y] using y_mul_x R 0 b 0
  have hy2x : Y ^ 2 * X = b ^ 2 • (X * Y ^ 2) := by
    calc
      Y ^ 2 * X = Y * (Y * X) := by rw [sq, mul_assoc]
      _ = Y * (b • (X * Y)) := by rw [hyx]
      _ = b • ((Y * X) * Y) := by rw [mul_smul_comm, mul_assoc]
      _ = b • ((b • (X * Y)) * Y) := by rw [hyx]
      _ = b ^ 2 • (X * Y ^ 2) := by rw [smul_mul_assoc, smul_smul, ← sq, mul_assoc, ← sq]
  calc
    (X ^ 2 * Y ^ 2 + X * Y) * (X * Y)
        = X ^ 2 * (Y ^ 2 * X) * Y + X * (Y * X) * Y := by simp only [add_mul, mul_assoc]
    _ = X ^ 2 * (b ^ 2 • (X * Y ^ 2)) * Y + X * (b • (X * Y)) * Y := by rw [hy2x, hyx]
    _ = b ^ 2 • (X ^ 3 * Y ^ 3) + b • (X ^ 2 * Y ^ 2) := by
        simp only [mul_smul_comm, smul_mul_assoc]
        have hx3 : X ^ 2 * (X * Y ^ 2) * Y = X ^ 3 * Y ^ 3 := by
          calc
            X ^ 2 * (X * Y ^ 2) * Y = (X ^ 2 * X) * (Y ^ 2 * Y) := by simp only [mul_assoc]
            _ = X ^ 3 * Y ^ 3 := by rw [← pow_succ, ← pow_succ]
        have hx2 : X * (X * Y) * Y = X ^ 2 * Y ^ 2 := by
          calc
            X * (X * Y) * Y = (X * X) * (Y * Y) := by simp only [mul_assoc]
            _ = X ^ 2 * Y ^ 2 := by rw [← sq, ← sq]
        rw [hx3, hx2]

/-- In $Q(0, b, 0)$, $(x y)(x^2 y^2 + x y) = b^2 x^3 y^3 + b x^2 y^2$. -/
theorem mul_x_y_x_sq_y_sq_add_x_y_zero_b_zero :
    (x R 0 b 0 * y R 0 b 0) * (x R 0 b 0 ^ 2 * y R 0 b 0 ^ 2 + x R 0 b 0 * y R 0 b 0) =
      b ^ 2 • (x R 0 b 0 ^ 3 * y R 0 b 0 ^ 3) + b • (x R 0 b 0 ^ 2 * y R 0 b 0 ^ 2) := by
  let X := x R 0 b 0
  let Y := y R 0 b 0
  have hyx : Y * X = b • (X * Y) := by simpa [X, Y] using y_mul_x R 0 b 0
  have hyx2 : Y * X ^ 2 = b ^ 2 • (X ^ 2 * Y) := by
    calc
      Y * X ^ 2 = (Y * X) * X := by rw [sq, mul_assoc]
      _ = (b • (X * Y)) * X := by rw [hyx]
      _ = b • (X * (Y * X)) := by rw [smul_mul_assoc, mul_assoc]
      _ = b • (X * (b • (X * Y))) := by rw [hyx]
      _ = b ^ 2 • (X ^ 2 * Y) := by rw [mul_smul_comm, smul_smul, ← sq, ← mul_assoc, ← sq]
  calc
    (X * Y) * (X ^ 2 * Y ^ 2 + X * Y)
        = X * (Y * X ^ 2) * Y ^ 2 + X * (Y * X) * Y := by simp only [mul_add, mul_assoc]
    _ = X * (b ^ 2 • (X ^ 2 * Y)) * Y ^ 2 + X * (b • (X * Y)) * Y := by rw [hyx2, hyx]
    _ = b ^ 2 • (X ^ 3 * Y ^ 3) + b • (X ^ 2 * Y ^ 2) := by
        simp only [mul_smul_comm, smul_mul_assoc]
        have hx3 : X * (X ^ 2 * Y) * Y ^ 2 = X ^ 3 * Y ^ 3 := by
          calc
            X * (X ^ 2 * Y) * Y ^ 2 = (X * X ^ 2) * (Y * Y ^ 2) := by simp only [mul_assoc]
            _ = X ^ 3 * Y ^ 3 := by rw [← pow_succ', ← pow_succ']
        have hx2 : X * (X * Y) * Y = X ^ 2 * Y ^ 2 := by
          calc
            X * (X * Y) * Y = (X * X) * (Y * Y) := by simp only [mul_assoc]
            _ = X ^ 2 * Y ^ 2 := by rw [← sq, ← sq]
        rw [hx3, hx2]

/-- In $Q(0, b, 0)$, $f = x^2 y^2 + x y$ and $g = x y$ commute. -/
theorem commute_x_sq_y_sq_add_x_y_x_y_zero_b_zero :
    Commute (x R 0 b 0 ^ 2 * y R 0 b 0 ^ 2 + x R 0 b 0 * y R 0 b 0) (x R 0 b 0 * y R 0 b 0) :=
  (mul_x_sq_y_sq_add_x_y_x_y_zero_b_zero b).trans
    (mul_x_y_x_sq_y_sq_add_x_y_zero_b_zero b).symm

/-- For $f = x^2 y^2 + x y$ and $g = x y$ in $Q(0, b, 0)$, the bivariate polynomial
$F_0(s, t) = t^2 - b s + b t \in R[s, t]$ satisfies $F_0(f, g) = 0$. -/
theorem evalBivar_ex56_zero_b_zero :
    evalBivar (x R 0 b 0 ^ 2 * y R 0 b 0 ^ 2 + x R 0 b 0 * y R 0 b 0) (x R 0 b 0 * y R 0 b 0)
      (commute_x_sq_y_sq_add_x_y_x_y_zero_b_zero b)
      (varT R ^ 2 - b • varS R + b • varT R) = 0 := by
  simp only [map_add, map_sub, map_smul, map_pow, evalBivar_varS, evalBivar_varT]
  let X := x R 0 b 0
  let Y := y R 0 b 0
  have hxy2 : (X * Y) ^ 2 = b • (X ^ 2 * Y ^ 2) := by
    calc
      (X * Y) ^ 2 = X * (Y * X) * Y := by rw [pow_two]; simp only [mul_assoc]
      _ = X * (b • (X * Y)) * Y := by rw [y_mul_x R 0 b 0]; simp [X, Y]
      _ = b • (X ^ 2 * Y ^ 2) := by
        rw [mul_smul_comm, smul_mul_assoc]
        simp only [← mul_assoc, ← sq]
        rw [mul_assoc (X ^ 2) Y Y, ← sq]
  change (X * Y) ^ 2 - b • (X ^ 2 * Y ^ 2 + X * Y) + b • (X * Y) = 0
  rw [hxy2, smul_add]
  abel

end ExampleZeroBZero

/-! ### Example in $Q(a, -1, c)$ with $1 - a c$ invertible -/

section ExampleANegOneC

variable {R : Type*} [CommRing R] {a c : R}

/-- In $Q(a, -1, c)$ with $1 - a c$ invertible, $y^2 (x^2 y^2 + x^2 y) = x^2 y^4 + x^2 y^3$. -/
theorem mul_y_sq_x_sq_y_sq_add_x_sq_y_a_negOne_c (hac : IsUnit (1 - a * c)) :
    y R a (-1) c ^ 2 * (x R a (-1) c ^ 2 * y R a (-1) c ^ 2 + x R a (-1) c ^ 2 * y R a (-1) c) =
      x R a (-1) c ^ 2 * y R a (-1) c ^ 4 + x R a (-1) c ^ 2 * y R a (-1) c ^ 3 := by
  let X := x R a (-1) c
  let Y := y R a (-1) c
  have hy2x2 : Y ^ 2 * X ^ 2 = X ^ 2 * Y ^ 2 := by
    simpa [X, Y] using y_pow_mul_x_pow_of_even hac (m := 2) (n := 2) (Or.inl ⟨1, rfl⟩)
  calc
    Y ^ 2 * (X ^ 2 * Y ^ 2 + X ^ 2 * Y)
        = (Y ^ 2 * X ^ 2) * Y ^ 2 + (Y ^ 2 * X ^ 2) * Y := by simp only [mul_add, mul_assoc]
    _ = X ^ 2 * (Y ^ 2 * Y ^ 2) + X ^ 2 * (Y ^ 2 * Y) := by rw [hy2x2, mul_assoc, mul_assoc]
    _ = X ^ 2 * Y ^ 4 + X ^ 2 * Y ^ 3 := by rw [← pow_add, ← pow_succ]

/-- In $Q(a, -1, c)$, $(x^2 y^2 + x^2 y) y^2 = x^2 y^4 + x^2 y^3$. -/
theorem mul_x_sq_y_sq_add_x_sq_y_y_sq_a_negOne_c :
    (x R a (-1) c ^ 2 * y R a (-1) c ^ 2 + x R a (-1) c ^ 2 * y R a (-1) c) * y R a (-1) c ^ 2 =
      x R a (-1) c ^ 2 * y R a (-1) c ^ 4 + x R a (-1) c ^ 2 * y R a (-1) c ^ 3 := by
  let X := x R a (-1) c
  let Y := y R a (-1) c
  calc
    (X ^ 2 * Y ^ 2 + X ^ 2 * Y) * Y ^ 2
        = X ^ 2 * (Y ^ 2 * Y ^ 2) + X ^ 2 * (Y * Y ^ 2) := by simp only [add_mul, mul_assoc]
    _ = X ^ 2 * Y ^ 4 + X ^ 2 * Y ^ 3 := by
        rw [← pow_add, ← pow_succ']

/-- In $Q(a, -1, c)$ with $1 - a c$ invertible, $f = y^2$ and $g = x^2 y^2 + x^2 y$ commute. -/
theorem commute_y_sq_x_sq_y_sq_add_x_sq_y_a_negOne_c (hac : IsUnit (1 - a * c)) :
    Commute (y R a (-1) c ^ 2)
      (x R a (-1) c ^ 2 * y R a (-1) c ^ 2 + x R a (-1) c ^ 2 * y R a (-1) c) :=
  (mul_y_sq_x_sq_y_sq_add_x_sq_y_a_negOne_c hac).trans
    (mul_x_sq_y_sq_add_x_sq_y_y_sq_a_negOne_c).symm

/-- Over any nontrivial commutative ring `R`, the first subresultant
$\mathrm{sRes}_1(f - s, g - t)$ for $f = y^2$ and $g = x^2 y^2 + x^2 y$ in $Q(a, -1, c)$
($1 - a c$ invertible) is $\mathrm{sRes}_1(f - s, g - t) = x^2 y + s x^2 - t$. -/
theorem bcSubresultant_one_y_sq_x_sq_y_sq_add_x_sq_y [Nontrivial R] (hac : IsUnit (1 - a * c)) :
    bcSubresultant (hasPBWBasis_a_negOne_c hac) (y R a (-1) c ^ 2)
      (x R a (-1) c ^ 2 * y R a (-1) c ^ 2 + x R a (-1) c ^ 2 * y R a (-1) c) 1 =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
        (Polynomial.X ^ 2) *
        y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c) +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
        (Polynomial.X ^ 2 * Polynomial.C (varS R) - Polynomial.C (varT R)) := by
  let hpbw := hasPBWBasis_a_negOne_c hac
  let hpbwSt := hasPBWBasis_stPoly hpbw
  let X := x R a (-1) c
  let Y := y R a (-1) c
  let Ys := y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
  let sA := algebraMap (MvPolynomial (Fin 2) R) (StPoly R a (-1) c) (varS R)
  let tA := algebraMap (MvPolynomial (Fin 2) R) (StPoly R a (-1) c) (varT R)
  let f := Y ^ 2
  let g := X ^ 2 * Y ^ 2 + X ^ 2 * Y
  have hf_deg : yDeg hpbw f = 2 := by
    have heq : f = xAlgHom R a (-1) c 1 * Y ^ 2 := by simp [f, Y]
    rw [heq]
    exact yDeg_xAlgHom_mul_y_pow hpbw one_ne_zero 2
  have hg_deg : yDeg hpbw g = 2 := by
    have heq : g = xAlgHom R a (-1) c (Polynomial.X ^ 2) * Y ^ 2 +
        xAlgHom R a (-1) c (Polynomial.X ^ 2) * Y := by simp [g, X, Y]
    apply le_antisymm
    · rw [heq]
      have hy1 : Y = Y ^ 1 := (pow_one Y).symm
      refine (yDeg_add_le hpbw _ _).trans (max_le
        ((yDeg_xAlgHom_mul_y_pow_le hpbw _ 2).trans le_rfl) ?_)
      conv_lhs => arg 2; rw [hy1]
      exact (yDeg_xAlgHom_mul_y_pow_le hpbw _ 1).trans (Nat.le_succ 1)
    · refine le_yDeg_of_yCoeff_ne_zero hpbw ?_
      have hy1 : Y = Y ^ 1 := (pow_one Y).symm
      rw [heq, map_add, yCoeff_xAlgHom_mul_y_pow_self]
      conv_lhs => rw [hy1, yCoeff_xAlgHom_mul_y_pow]
      simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero]
      intro h0
      have hc := congrArg (fun p : R[X] ↦ p.coeff 2) h0
      simp at hc
  have hfs_deg : yDeg hpbwSt (stEmbed R a (-1) c f - sA) = 2 := by
    rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hf_deg]
  have hgt_deg : yDeg hpbwSt (stEmbed R a (-1) c g - tA) = 2 := by
    rw [yDeg_stEmbed_sub_algebraMap (hpbw := hpbw), hg_deg]
  have hpos : 0 < yDeg hpbwSt (stEmbed R a (-1) c g - tA) - 1 +
      (yDeg hpbwSt (stEmbed R a (-1) c f - sA) - 1) := by
    rw [hfs_deg, hgt_deg]; omega
  rw [bcSubresultant_def, subresultant_def, dite_eq_left hpos]
  have h1 : yDeg hpbwSt (stEmbed R a (-1) c f - sA) = 2 := hfs_deg
  have h2 : yDeg hpbwSt (stEmbed R a (-1) c g - tA) = 2 := hgt_deg
  revert hpos h1 h2
  generalize yDeg hpbwSt (stEmbed R a (-1) c f - sA) = d1
  generalize yDeg hpbwSt (stEmbed R a (-1) c g - tA) = d2
  rintro hpos rfl rfl
  rw [seqDetPoly_eq_lastColDet]
  set seq := subresSeq (stEmbed R a (-1) c f - sA) (stEmbed R a (-1) c g - tA) 2 2 1
  have hfs_nf : stEmbed R a (-1) c f - sA =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
        1 * Ys ^ 2 +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
        (-Polynomial.C (varS R)) := by
    simp [f, Y, Ys, sA, sub_eq_add_neg]
  have hgt_nf : stEmbed R a (-1) c g - tA =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
        (Polynomial.X ^ 2) * Ys ^ 2 +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
        (Polynomial.X ^ 2) * Ys +
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
        (-Polynomial.C (varT R)) := by
    simp [g, X, Y, Ys, tA, sub_eq_add_neg]
  have hs0 : seq 0 = stEmbed R a (-1) c f - sA := by
    have : (0 : Fin (2 - 1 + (2 - 1))) = Fin.castAdd (2 - 1) ⟨0, by omega⟩ := Fin.ext rfl
    dsimp only [seq]
    rw [this, subresSeq_castAdd]; simp
  have hs1 : seq 1 = stEmbed R a (-1) c g - tA := by
    have : (1 : Fin (2 - 1 + (2 - 1))) = Fin.natAdd (2 - 1) ⟨0, by omega⟩ := Fin.ext rfl
    dsimp only [seq]
    rw [this, subresSeq_natAdd]; simp
  have hmax : seqMaxYDeg hpbwSt seq = 2 := by
    apply le_antisymm
    · rw [seqMaxYDeg_def]
      refine Finset.sup_le fun r _ ↦ ?_
      fin_cases r
      · change yDeg hpbwSt (seq 0) ≤ 2; rw [hs0, hfs_deg]
      · change yDeg hpbwSt (seq 1) ≤ 2; rw [hs1, hgt_deg]
    · have hle := yDeg_le_seqMaxYDeg hpbwSt seq 0
      rw [hs0, hfs_deg] at hle
      exact hle
  have hw_eq : seqColWidth hpbwSt seq = 3 := by
    rw [seqColWidth_def, hmax]; rfl
  have hle' : 2 - 1 + (2 - 1) ≤ seqColWidth hpbwSt seq := le_seqColWidth hpbwSt seq
  rw [lastColDet_fin_two]
  have hcol0 : (Fin.castLE hle' 0 : Fin (seqColWidth hpbwSt seq)).1 = 0 := rfl
  have hm00 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 0 (Fin.castLE hle' 0) = 1 := by
    rw [seqMatrix_apply, hcol0, hw_eq, hs0, hfs_nf, map_add, yCoeff_xAlgHom_mul_y_pow_self,
      yCoeff_xAlgHom]
    simp
  have hm10 : seqMatrix hpbwSt seq (seqColWidth hpbwSt seq) 1 (Fin.castLE hle' 0) =
      Polynomial.X ^ 2 := by
    rw [seqMatrix_apply, hcol0, hw_eq, hs1, hgt_nf, map_add, map_add, yCoeff_xAlgHom_mul_y_pow_self]
    have hy1 : Ys = Ys ^ 1 := (pow_one Ys).symm
    conv_lhs => rw [hy1, yCoeff_xAlgHom_mul_y_pow]
    rw [yCoeff_xAlgHom]
    simp
  rw [hm00, hm10, hs0, hs1, hfs_nf, hgt_nf]
  simp only [map_one, one_mul, mul_add, ← mul_assoc, ← map_mul]
  have halg : -Polynomial.C (varT R) - Polynomial.X ^ 2 * (-Polynomial.C (varS R)) =
      Polynomial.X ^ 2 * Polynomial.C (varS R) - Polynomial.C (varT R) := by ring
  calc
    xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
          (Polynomial.X ^ 2) * Ys ^ 2 +
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
          (Polynomial.X ^ 2) * Ys +
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
          (-Polynomial.C (varT R)) -
      (xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
          (Polynomial.X ^ 2) * Ys ^ 2 +
        xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
          (Polynomial.X ^ 2 * -Polynomial.C (varS R)))
      = xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
            (Polynomial.X ^ 2) * Ys +
          (xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a)
              (MvPolynomial.C (-1)) (MvPolynomial.C c) (-Polynomial.C (varT R)) -
            xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a)
              (MvPolynomial.C (-1)) (MvPolynomial.C c)
              (Polynomial.X ^ 2 * -Polynomial.C (varS R))) := by abel
    _ = xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C (-1)) (MvPolynomial.C c)
            (Polynomial.X ^ 2) * Ys +
          xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a)
            (MvPolynomial.C (-1)) (MvPolynomial.C c)
            (Polynomial.X ^ 2 * Polynomial.C (varS R) - Polynomial.C (varT R)) := by
        rw [← map_sub, halg]

/-- For $f = y^2$ and $g = x^2 y^2 + x^2 y$ in $Q(a, -1, c)$ ($1 - a c$ invertible), the bivariate
polynomial $F_0(s, t) = t^2 - 2 x^2 s t + x^4 s^2 - x^4 s \in R[x][s, t]$ annihilates $(f, g)$. -/
theorem evalBivarXPoly_ex57_a_negOne_c (hac : IsUnit (1 - a * c)) :
    let f := y R a (-1) c ^ 2
    let g := x R a (-1) c ^ 2 * y R a (-1) c ^ 2 + x R a (-1) c ^ 2 * y R a (-1) c
    let F₀ : MvPolynomial (Fin 2) R[X] :=
      MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C ((2 : R[X]) * Polynomial.X ^ 2) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (Polynomial.X ^ 4) * MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C (Polynomial.X ^ 4) * MvPolynomial.X 0
    evalBivarXPoly R a (-1) c f g F₀ = 0 := by
  intro f g F₀
  let X := x R a (-1) c
  let Y := y R a (-1) c
  have hx2y : X ^ 2 * Y = Y * X ^ 2 := by
    simpa [X, Y] using (y_pow_mul_x_pow_of_even hac (m := 2) (n := 1) (Or.inl ⟨1, rfl⟩)).symm
  have hx2y2 : X ^ 2 * Y ^ 2 = Y ^ 2 * X ^ 2 := by
    simpa [X, Y] using (y_pow_mul_x_pow_of_even hac (m := 2) (n := 2) (Or.inl ⟨1, rfl⟩)).symm
  have hX1sq : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R[X]) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hX0X1 : (MvPolynomial.C ((2 : R[X]) * Polynomial.X ^ 2) : MvPolynomial (Fin 2) R[X]) *
      MvPolynomial.X 0 * MvPolynomial.X 1 =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1)
        ((2 : R[X]) * Polynomial.X ^ 2) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one]
  have hX0sq : (MvPolynomial.C (Polynomial.X ^ 4) : MvPolynomial (Fin 2) R[X]) *
      MvPolynomial.X 0 ^ 2 =
      MvPolynomial.monomial (Finsupp.single 0 2) (Polynomial.X ^ 4) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have hX0 : (MvPolynomial.C (Polynomial.X ^ 4) : MvPolynomial (Fin 2) R[X]) *
      MvPolynomial.X 0 =
      MvPolynomial.monomial (Finsupp.single 0 1) (Polynomial.X ^ 4) := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  have heval : evalBivarXPoly R a (-1) c f g F₀ =
      g ^ 2 - (2 : R) • (X ^ 2 * (f * g)) + X ^ 4 * f ^ 2 - X ^ 4 * f := by
    dsimp only [F₀]
    rw [hX1sq, hX0X1, hX0sq, hX0]
    simp only [map_add, map_sub, evalBivarXPoly_monomial, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add,
      pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_ofNat, map_pow, xAlgHom_X]
    have h2 : (2 : QuadraticSkewAlgebra R a (-1) c) * x R a (-1) c ^ 2 * (f * g) =
        (2 : R) • (X ^ 2 * (f * g)) := by
      rw [two_mul, add_mul, two_smul]
    rw [h2]
  rw [heval]
  have hfg : f * g = X ^ 2 * Y ^ 4 + X ^ 2 * Y ^ 3 :=
    mul_y_sq_x_sq_y_sq_add_x_sq_y_a_negOne_c hac
  have hg2 : g ^ 2 = X ^ 4 * Y ^ 4 + (2 : R) • (X ^ 4 * Y ^ 3) + X ^ 4 * Y ^ 2 := by
    calc
      g ^ 2 = (X ^ 2 * Y ^ 2 + X ^ 2 * Y) * (X ^ 2 * Y ^ 2 + X ^ 2 * Y) := sq g
      _ = X ^ 2 * (Y ^ 2 * X ^ 2) * Y ^ 2 + X ^ 2 * (Y ^ 2 * X ^ 2) * Y +
            X ^ 2 * (Y * X ^ 2) * Y ^ 2 + X ^ 2 * (Y * X ^ 2) * Y := by
          simp only [add_mul, mul_add, ← mul_assoc]
          abel
      _ = X ^ 2 * (X ^ 2 * Y ^ 2) * Y ^ 2 + X ^ 2 * (X ^ 2 * Y ^ 2) * Y +
            X ^ 2 * (X ^ 2 * Y) * Y ^ 2 + X ^ 2 * (X ^ 2 * Y) * Y := by
          rw [← hx2y2, ← hx2y]
      _ = X ^ 4 * Y ^ 4 + (2 : R) • (X ^ 4 * Y ^ 3) + X ^ 4 * Y ^ 2 := by
          rw [two_smul]
          have h44 : X ^ 2 * (X ^ 2 * Y ^ 2) * Y ^ 2 = X ^ 4 * Y ^ 4 := by
            calc
              X ^ 2 * (X ^ 2 * Y ^ 2) * Y ^ 2 = (X ^ 2 * X ^ 2) * (Y ^ 2 * Y ^ 2) := by
                simp only [mul_assoc]
              _ = X ^ 4 * Y ^ 4 := by rw [← pow_add, ← pow_add]
          have h43a : X ^ 2 * (X ^ 2 * Y ^ 2) * Y = X ^ 4 * Y ^ 3 := by
            calc
              X ^ 2 * (X ^ 2 * Y ^ 2) * Y = (X ^ 2 * X ^ 2) * (Y ^ 2 * Y) := by
                simp only [mul_assoc]
              _ = X ^ 4 * Y ^ 3 := by rw [← pow_add, ← pow_succ]
          have h43b : X ^ 2 * (X ^ 2 * Y) * Y ^ 2 = X ^ 4 * Y ^ 3 := by
            calc
              X ^ 2 * (X ^ 2 * Y) * Y ^ 2 = (X ^ 2 * X ^ 2) * (Y * Y ^ 2) := by
                simp only [mul_assoc]
              _ = X ^ 4 * Y ^ 3 := by rw [← pow_add, ← pow_succ']
          have h42 : X ^ 2 * (X ^ 2 * Y) * Y = X ^ 4 * Y ^ 2 := by
            calc
              X ^ 2 * (X ^ 2 * Y) * Y = (X ^ 2 * X ^ 2) * (Y * Y) := by
                simp only [mul_assoc]
              _ = X ^ 4 * Y ^ 2 := by rw [← pow_add, ← sq]
          rw [h44, h43a, h43b, h42]
          abel
  have hf2 : f ^ 2 = Y ^ 4 := by
    calc
      f ^ 2 = Y ^ 2 * Y ^ 2 := sq f
      _ = Y ^ 4 := (pow_add Y 2 2).symm
  rw [hg2, hfg, hf2]
  change X ^ 4 * Y ^ 4 + (2 : R) • (X ^ 4 * Y ^ 3) + X ^ 4 * Y ^ 2 -
      (2 : R) • (X ^ 2 * (X ^ 2 * Y ^ 4 + X ^ 2 * Y ^ 3)) +
      X ^ 4 * Y ^ 4 - X ^ 4 * Y ^ 2 = 0
  have h1 : X ^ 2 * (X ^ 2 * Y ^ 4 + X ^ 2 * Y ^ 3) = X ^ 4 * Y ^ 4 + X ^ 4 * Y ^ 3 := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_add]
  rw [h1, smul_add, two_smul, two_smul]
  abel

end ExampleANegOneC

end QuadraticSkewAlgebra

end Papers.arxiv_2401_10023
