module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Miaosen Jiao, Yongle Liu,
   Kailiang Wu, "Bound-preserving Point-Average-Moment PolynomiAl-interpreted (PAMPA) scheme:
   One-dimensional case", arXiv:2410.14292 (v4), https://arxiv.org/abs/2410.14292. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimization of Quadratic Ratios via the Generalized Rayleigh Quotient

This module formalizes the analytical minimization of the ratio of two real quadratic polynomials
$$\varphi(\nu) = \frac{Q(\nu)}{|P(\nu)|}, \qquad
  Q(\nu) = a_1 \nu^2 - 2 b_1 \nu + 2 c_1, \quad
  P(\nu) = a_2 \nu^2 - 2 b_2 \nu + 2 c_2,$$
over $\nu \in \mathbb{R}$ when $Q$ is strictly positive with positive leading coefficient
($a_1 > 0$ and $2 a_1 c_1 - b_1^2 > 0$). Such ratios govern the optimal positivity-preserving
blending coefficients for internal energy in the Geometric Quasilinearization (GQL) representation
of the one-dimensional compressible Euler equations.

Homogenizing $\nu = p / q$ associates $Q$ and $P$ with the $2 \times 2$ real symmetric matrices
$$B = \begin{pmatrix} a_1 & -b_1 \\ -b_1 & 2 c_1 \end{pmatrix}, \qquad
  A = \begin{pmatrix} a_2 & -b_2 \\ -b_2 & 2 c_2 \end{pmatrix}.$$
When $B$ is positive definite, the change of variables $w = B^{1/2} u$ transforms the generalized
Rayleigh quotient $|\langle u, A u\rangle| / \langle u, B u\rangle$ into the standard Rayleigh
quotient of the symmetric whitened matrix $C = B^{-1/2} A B^{-1/2}$, whose supremum over nonzero
vectors equals the spectral radius $\rho(C) = \max(|\lambda_0|, |\lambda_1|)$. By projective
homogenization and asymptotic evaluation as $|\nu| \to \infty$, the scalar supremum
$\sup_{\nu \in \mathbb{R}} |P(\nu)| / Q(\nu)$ also equals $\rho(C)$, and when $P \not\equiv 0$ the
reciprocal infimum $\inf_{P(\nu) \neq 0} Q(\nu) / |P(\nu)|$ equals $\rho(C)^{-1}$ in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2410_14292.quadPoly`: the quadratic polynomial
  $Q(\nu) = a \nu^2 - 2 b \nu + 2 c$, together with its inner-product link to the GQL vector
  $(\nu^2 / 2, -\nu, 1)^T$ (`two_mul_dotProduct_gqlVec`).
* `Papers.arxiv_2410_14292.quadMatrix`: the associated $2 \times 2$ symmetric matrix
  $\begin{pmatrix} a & -b \\ -b & 2 c \end{pmatrix}$, its homogenization identities, and the
  positive-definiteness characterizations `posDef_quadMatrix_iff`,
  `posDef_quadMatrix_iff_forall_quadPoly_pos`, and `posDef_quadMatrix_tfae`.
* `Papers.arxiv_2410_14292.whitenedMatrix`: the symmetric whitened matrix
  $C = B^{-1/2} A B^{-1/2}$ defined via `CFC.sqrt`, together with `sqrt_mul_sqrt_of_posDef`,
  `isUnit_sqrt_of_posDef`, `posDef_sqrt`, `isHermitian_sqrt_of_posDef`, `posDef_inv_sqrt`,
  `inv_sqrt_mul_inv_sqrt`, `isHermitian_whitenedMatrix`, `trace_whitenedMatrix`, and
  `det_whitenedMatrix`.
* `Papers.arxiv_2410_14292.hermitianSpectralRadius`: the spectral radius
  $\rho(M) = \max(|\lambda_0|, |\lambda_1|)$ of a $2 \times 2$ real Hermitian matrix and its
  closed-form trace-determinant formula `hermitianSpectralRadius_eq_trace_det`.
* `Papers.arxiv_2410_14292.sSup_abs_rayleigh_eq_spectralRadius` and
  `Papers.arxiv_2410_14292.sSup_abs_genRayleigh_eq_spectralRadius`: standard and generalized
  Rayleigh quotient maximization theorems.
* `Papers.arxiv_2410_14292.sSup_abs_quadRatio_eq_spectralRadius` and
  `Papers.arxiv_2410_14292.sInf_quadRatio_eq_inv_spectralRadius`: exact scalar supremum of
  $|P(\nu)| / Q(\nu)$ and reciprocal infimum of $Q(\nu) / |P(\nu)|$ over $\nu \in \mathbb{R}$.
* `Papers.arxiv_2410_14292.optimalGqlRatio`, `Papers.arxiv_2410_14292.optimalGqlBlend`, and
  `Papers.arxiv_2410_14292.gql_blend_bound_iff`: optimal GQL blending ratio and largest
  blending factor in $[0, 1]$ preserving uniform quadratic dominance.

## Source correspondence

* Subsection 3.4 (`\label{EulerGQL}`, lines 573–593 of `PAMPA_blending.tex`, `arXiv:2410.14292v4`):
  reduction of GQL internal-energy blending constraints to minimizing $Q(\nu) / |P(\nu)|$ and
  optimality characterization (`two_mul_dotProduct_gqlVec`, `gql_blend_bound_iff`,
  `optimalGqlRatio`, `optimalGqlBlend`, `isGreatest_optimalGqlBlend`).
* Appendix A (`\label{appendix:A}`, lines 904–939 of `PAMPA_blending.tex`, `arXiv:2410.14292v4`):
  homogenization into $2 \times 2$ symmetric matrices (`quadMatrix`,
  `quadPoly_div_abs_eq_dotProduct_div_abs`), positive definiteness (`posDef_quadMatrix_iff`),
  whitening $C = B^{-1/2} A B^{-1/2}$ (`whitenedMatrix`, `isHermitian_whitenedMatrix`), Rayleigh
  quotient maximization (`sSup_abs_rayleigh_eq_spectralRadius`,
  `sSup_abs_genRayleigh_eq_spectralRadius`), and scalar quadratic-ratio optimization
  (`sSup_abs_quadRatio_eq_spectralRadius`, `sInf_quadRatio_eq_inv_spectralRadius`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_14292

open Matrix
open scoped MatrixOrder

/-! ### 1. Quadratic Polynomials and Associated $2 \times 2$ Symmetric Matrices -/

/-- The real quadratic polynomial $Q(\nu) = a \nu^2 - 2 b \nu + 2 c$. -/
def quadPoly (a b c ν : ℝ) : ℝ :=
  a * ν ^ 2 - 2 * b * ν + 2 * c

theorem quadPoly_def (a b c ν : ℝ) :
    quadPoly a b c ν = a * ν ^ 2 - 2 * b * ν + 2 * c :=
  rfl

@[simp, grind =]
theorem quadPoly_zero_right (a b c : ℝ) : quadPoly a b c 0 = 2 * c := by
  simp [quadPoly]

@[simp, grind =]
theorem quadPoly_zero_coeffs (ν : ℝ) : quadPoly 0 0 0 ν = 0 := by
  simp [quadPoly]

/-- Twice the Euclidean dot product of a 3-vector $w = (w_0, w_1, w_2)$ with the GQL auxiliary
vector $(\nu^2 / 2, -\nu, 1)$ equals `quadPoly (w 0) (w 1) (w 2) ν`. -/
theorem two_mul_dotProduct_gqlVec (w : Fin 3 → ℝ) (ν : ℝ) :
    2 * (w ⬝ᵥ ![ν ^ 2 / 2, -ν, 1]) = quadPoly (w 0) (w 1) (w 2) ν := by
  simp [Fin.sum_univ_three, dotProduct, quadPoly]
  ring

/-- Symmetric form of `two_mul_dotProduct_gqlVec` with the GQL auxiliary vector on the left. -/
theorem two_mul_gqlVec_dotProduct (w : Fin 3 → ℝ) (ν : ℝ) :
    2 * (![ν ^ 2 / 2, -ν, 1] ⬝ᵥ w) = quadPoly (w 0) (w 1) (w 2) ν := by
  rw [dotProduct_comm, two_mul_dotProduct_gqlVec]

/-- The dot product $w \cdot (\nu^2 / 2, -\nu, 1)$ equals half of `quadPoly (w 0) (w 1) (w 2) ν`. -/
theorem dotProduct_gqlVec (w : Fin 3 → ℝ) (ν : ℝ) :
    w ⬝ᵥ ![ν ^ 2 / 2, -ν, 1] = quadPoly (w 0) (w 1) (w 2) ν / 2 := by
  linarith [two_mul_dotProduct_gqlVec w ν]

/-- Rescaling numerator and denominator by $2$ identifies the GQL inner-product ratio
$(w_1 \cdot \boldsymbol{\nu}) / |w_2 \cdot \boldsymbol{\nu}|$ with the `quadPoly` ratio. -/
theorem dotProduct_gqlVec_div_abs_eq_quadPoly_div_abs (w₁ w₂ : Fin 3 → ℝ) (ν : ℝ) :
    (w₁ ⬝ᵥ ![ν ^ 2 / 2, -ν, 1]) / |w₂ ⬝ᵥ ![ν ^ 2 / 2, -ν, 1]| =
      quadPoly (w₁ 0) (w₁ 1) (w₁ 2) ν / |quadPoly (w₂ 0) (w₂ 1) (w₂ 2) ν| := by
  rw [dotProduct_gqlVec, dotProduct_gqlVec, abs_div, abs_of_pos (zero_lt_two' ℝ),
    div_div_div_cancel_right₀ (two_ne_zero' ℝ)]

/-- A quadratic polynomial `quadPoly a b c` vanishes identically on $\mathbb{R}$ if and only if
all three parameters $a, b, c$ vanish. -/
@[simp]
theorem forall_quadPoly_eq_zero_iff (a b c : ℝ) :
    (∀ ν : ℝ, quadPoly a b c ν = 0) ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hm1 := h (-1)
    simp only [quadPoly] at h0 h1 hm1
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ ν
    simp

/-- Completing-the-square identity $a \cdot Q(\nu) = (a \nu - b)^2 + (2 a c - b^2)$. -/
theorem mul_quadPoly_eq_sq_add_disc (a b c ν : ℝ) :
    a * quadPoly a b c ν = (a * ν - b) ^ 2 + (2 * a * c - b ^ 2) := by
  rw [quadPoly]
  ring

/-- The $2 \times 2$ real symmetric matrix $\begin{pmatrix} a & -b \\ -b & 2 c \end{pmatrix}$
representing the homogenized quadratic form of `quadPoly a b c`. -/
def quadMatrix (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, -b], ![-b, 2 * c]]

theorem quadMatrix_def (a b c : ℝ) :
    quadMatrix a b c = Matrix.of ![![a, -b], ![-b, 2 * c]] :=
  rfl

@[simp, grind =]
theorem quadMatrix_apply_zero_zero (a b c : ℝ) : quadMatrix a b c 0 0 = a :=
  rfl

@[simp, grind =]
theorem quadMatrix_apply_zero_one (a b c : ℝ) : quadMatrix a b c 0 1 = -b :=
  rfl

@[simp, grind =]
theorem quadMatrix_apply_one_zero (a b c : ℝ) : quadMatrix a b c 1 0 = -b :=
  rfl

@[simp, grind =]
theorem quadMatrix_apply_one_one (a b c : ℝ) : quadMatrix a b c 1 1 = 2 * c :=
  rfl

/-- Every `quadMatrix a b c` is symmetric. -/
theorem isSymm_quadMatrix (a b c : ℝ) : (quadMatrix a b c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Every `quadMatrix a b c` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_quadMatrix (a b c : ℝ) : (quadMatrix a b c).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_quadMatrix a b c)

@[simp, grind =]
theorem transpose_quadMatrix (a b c : ℝ) : (quadMatrix a b c)ᵀ = quadMatrix a b c :=
  isSymm_quadMatrix a b c

/-- The conjugate transpose of `quadMatrix a b c` over $\mathbb{R}$ equals `quadMatrix a b c`. -/
@[grind =]
theorem conjTranspose_quadMatrix (a b c : ℝ) : (quadMatrix a b c)ᴴ = quadMatrix a b c :=
  isHermitian_quadMatrix a b c

/-- The trace of `quadMatrix a b c` is $a + 2 c$. -/
@[simp, grind =]
theorem trace_quadMatrix (a b c : ℝ) : (quadMatrix a b c).trace = a + 2 * c := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- The determinant of `quadMatrix a b c` is $2 a c - b^2$. -/
@[simp, grind =]
theorem det_quadMatrix (a b c : ℝ) : (quadMatrix a b c).det = 2 * a * c - b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- The matrix `quadMatrix a b c` is zero if and only if $a = 0$, $b = 0$, and $c = 0$. -/
@[simp, grind =]
theorem quadMatrix_eq_zero_iff (a b c : ℝ) :
    quadMatrix a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congr_fun (congr_fun h 0) 0,
      by simpa using congr_fun (congr_fun h 0) 1,
      by simpa using congr_fun (congr_fun h 1) 1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- At zero coefficients $(0, 0, 0)$, `quadMatrix` vanishes. -/
theorem quadMatrix_zero : quadMatrix 0 0 0 = 0 := by
  simp

/-- Quadratic form expansion $\langle u, \mathrm{quadMatrix}(a,b,c) u \rangle$ for an arbitrary
vector $u \in \mathbb{R}^2$. -/
theorem dotProduct_quadMatrix_mulVec_vec (a b c : ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (quadMatrix a b c *ᵥ u) = a * u 0 ^ 2 - 2 * b * u 0 * u 1 + 2 * c * u 1 ^ 2 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- Quadratic form expansion
$\langle (p, q)^T, \mathrm{quadMatrix}(a,b,c) (p, q)^T \rangle = a p^2 - 2 b p q + 2 c q^2$. -/
@[grind =]
theorem dotProduct_quadMatrix_mulVec (a b c p q : ℝ) :
    ![p, q] ⬝ᵥ (quadMatrix a b c *ᵥ ![p, q]) = a * p ^ 2 - 2 * b * p * q + 2 * c * q ^ 2 := by
  rw [dotProduct_quadMatrix_mulVec_vec]
  simp

/-- Evaluating the quadratic form of `quadMatrix a b c` at $(\nu, 1)^T$ recovers
`quadPoly a b c ν`. -/
theorem dotProduct_quadMatrix_mulVec_one (a b c ν : ℝ) :
    ![ν, 1] ⬝ᵥ (quadMatrix a b c *ᵥ ![ν, 1]) = quadPoly a b c ν := by
  rw [dotProduct_quadMatrix_mulVec, quadPoly]
  ring

/-- Projective homogenization identity: for $q \neq 0$,
$\langle (p, q)^T, \mathrm{quadMatrix}(a, b, c) (p, q)^T \rangle = q^2 Q(p / q)$. -/
theorem dotProduct_quadMatrix_mulVec_eq_sq_mul_quadPoly (a b c p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    ![p, q] ⬝ᵥ (quadMatrix a b c *ᵥ ![p, q]) = q ^ 2 * quadPoly a b c (p / q) := by
  rw [dotProduct_quadMatrix_mulVec, quadPoly]
  field_simp

/-- Projective homogenization of the quadratic ratio: for $q \neq 0$, the scalar ratio at
$\nu = p / q$ agrees with the ratio of $2 \times 2$ quadratic forms at $u = (p, q)^T$. -/
theorem quadPoly_div_abs_eq_dotProduct_div_abs (a₁ b₁ c₁ a₂ b₂ c₂ p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    quadPoly a₁ b₁ c₁ (p / q) / |quadPoly a₂ b₂ c₂ (p / q)| =
      (![p, q] ⬝ᵥ (quadMatrix a₁ b₁ c₁ *ᵥ ![p, q])) /
        |![p, q] ⬝ᵥ (quadMatrix a₂ b₂ c₂ *ᵥ ![p, q])| := by
  rw [dotProduct_quadMatrix_mulVec_eq_sq_mul_quadPoly _ _ _ _ hq,
    dotProduct_quadMatrix_mulVec_eq_sq_mul_quadPoly _ _ _ _ hq,
    abs_mul, abs_of_pos (sq_pos_of_ne_zero hq), mul_div_mul_left _ _ (pow_ne_zero 2 hq)]

/-! ### 2. Positive Definiteness of `quadMatrix` -/

/-- Sylvester criterion for `quadMatrix`: $\mathrm{quadMatrix}(a_1, b_1, c_1)$ is positive definite
if and only if $a_1 > 0$ and $2 a_1 c_1 - b_1^2 > 0$. -/
theorem posDef_quadMatrix_iff (a₁ b₁ c₁ : ℝ) :
    (quadMatrix a₁ b₁ c₁).PosDef ↔ 0 < a₁ ∧ 0 < 2 * a₁ * c₁ - b₁ ^ 2 := by
  constructor
  · intro hB
    have ha₁ : 0 < a₁ := by simpa using hB.diag_pos (i := 0)
    have hdet : 0 < 2 * a₁ * c₁ - b₁ ^ 2 := by simpa using hB.det_pos
    exact ⟨ha₁, hdet⟩
  · rintro ⟨ha₁, hdet⟩
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_quadMatrix a₁ b₁ c₁) fun u hu ↦ ?_
    change 0 < u ⬝ᵥ (quadMatrix a₁ b₁ c₁ *ᵥ u)
    rw [dotProduct_quadMatrix_mulVec_vec]
    have hmul : a₁ * (a₁ * u 0 ^ 2 - 2 * b₁ * u 0 * u 1 + 2 * c₁ * u 1 ^ 2) =
        (a₁ * u 0 - b₁ * u 1) ^ 2 + (2 * a₁ * c₁ - b₁ ^ 2) * u 1 ^ 2 := by ring
    suffices 0 < a₁ * (a₁ * u 0 ^ 2 - 2 * b₁ * u 0 * u 1 + 2 * c₁ * u 1 ^ 2) from
      pos_of_mul_pos_right this ha₁.le
    rw [hmul]
    by_cases hu1 : u 1 = 0
    · have hu0 : u 0 ≠ 0 := by
        intro hu0
        apply hu
        ext i
        fin_cases i <;> assumption
      have hsq : 0 < (a₁ * u 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha₁.ne' hu0)
      simpa [hu1] using hsq
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hu1))

/-- Positive definiteness of `quadMatrix a₁ b₁ c₁` is equivalent to $a_1 > 0$ together with
strict positivity of `quadPoly a₁ b₁ c₁ ν` for all $\nu \in \mathbb{R}$. -/
theorem posDef_quadMatrix_iff_forall_quadPoly_pos (a₁ b₁ c₁ : ℝ) :
    (quadMatrix a₁ b₁ c₁).PosDef ↔ 0 < a₁ ∧ ∀ ν : ℝ, 0 < quadPoly a₁ b₁ c₁ ν := by
  rw [posDef_quadMatrix_iff]
  refine and_congr_right fun ha₁ ↦ ⟨fun hdet ν ↦ ?_, fun hpos ↦ ?_⟩
  · have hmul : 0 < a₁ * quadPoly a₁ b₁ c₁ ν := by
      rw [mul_quadPoly_eq_sq_add_disc]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hdet
    exact pos_of_mul_pos_right hmul ha₁.le
  · have h := mul_pos ha₁ (hpos (b₁ / a₁))
    rw [mul_quadPoly_eq_sq_add_disc, mul_div_cancel₀ _ ha₁.ne', sub_self] at h
    linarith

/-- Three-way equivalence characterizing positive definiteness of `quadMatrix a₁ b₁ c₁` via
Sylvester's criterion and global positivity of `quadPoly a₁ b₁ c₁`. -/
theorem posDef_quadMatrix_tfae (a₁ b₁ c₁ : ℝ) :
    List.TFAE
      [(quadMatrix a₁ b₁ c₁).PosDef,
       0 < a₁ ∧ 0 < 2 * a₁ * c₁ - b₁ ^ 2,
       0 < a₁ ∧ ∀ ν : ℝ, 0 < quadPoly a₁ b₁ c₁ ν] := by
  tfae_have 1 ↔ 2 := posDef_quadMatrix_iff a₁ b₁ c₁
  tfae_have 1 ↔ 3 := posDef_quadMatrix_iff_forall_quadPoly_pos a₁ b₁ c₁
  tfae_finish

/-- If `quadMatrix a₁ b₁ c₁` is positive definite, then `quadPoly a₁ b₁ c₁ ν > 0` for all
$\nu \in \mathbb{R}$. -/
theorem quadPoly_pos_of_posDef {a₁ b₁ c₁ : ℝ} (hB : (quadMatrix a₁ b₁ c₁).PosDef) (ν : ℝ) :
    0 < quadPoly a₁ b₁ c₁ ν :=
  ((posDef_quadMatrix_iff_forall_quadPoly_pos a₁ b₁ c₁).mp hB).2 ν

/-- Sharpness of the $0 < a_1$ condition in `posDef_quadMatrix_iff_forall_quadPoly_pos`: for
$(a_1, b_1, c_1) = (0, 0, 1)$, the polynomial $Q(\nu) = 2$ is strictly positive on all of
$\mathbb{R}$, yet `quadMatrix 0 0 1` has kernel spanned by $(1, 0)^T$ and is only positive
semidefinite, not positive definite. -/
theorem quadPoly_zero_zero_one_pos_and_not_posDef :
    (∀ ν : ℝ, 0 < quadPoly 0 0 1 ν) ∧
      (quadMatrix 0 0 1).PosSemidef ∧ ¬(quadMatrix 0 0 1).PosDef := by
  refine ⟨fun ν ↦ by norm_num [quadPoly], ?_, ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_quadMatrix 0 0 1) fun u ↦ ?_
    change 0 ≤ u ⬝ᵥ (quadMatrix 0 0 1 *ᵥ u)
    rw [dotProduct_quadMatrix_mulVec_vec]
    nlinarith [sq_nonneg (u 1)]
  · rw [posDef_quadMatrix_iff]
    norm_num

/-! ### 3. Whitened Symmetric Matrix $C = B^{-1/2} A B^{-1/2}$ and Spectral Radius -/

/-- The whitened matrix $C = B^{-1/2} A B^{-1/2}$ defined via the matrix square root `CFC.sqrt`. -/
noncomputable def whitenedMatrix (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹

theorem whitenedMatrix_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    whitenedMatrix A B = (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ :=
  rfl

/-- For a positive definite $2 \times 2$ real matrix $B$, its square root `CFC.sqrt B` satisfies
`CFC.sqrt B * CFC.sqrt B = B`. -/
theorem sqrt_mul_sqrt_of_posDef {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    CFC.sqrt B * CFC.sqrt B = B :=
  CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg

/-- For a positive definite $2 \times 2$ real matrix $B$, `CFC.sqrt B` is invertible. -/
theorem isUnit_sqrt_of_posDef {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    IsUnit (CFC.sqrt B) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hsq := congr_arg Matrix.det (sqrt_mul_sqrt_of_posDef hB)
  rw [det_mul, hdet, zero_mul] at hsq
  exact hB.det_pos.ne hsq

/-- For a positive definite $2 \times 2$ real matrix $B$, `CFC.sqrt B` is positive definite. -/
theorem posDef_sqrt {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    (CFC.sqrt B).PosDef :=
  (CFC.sqrt_nonneg B).posSemidef.posDef_iff_isUnit.mpr (isUnit_sqrt_of_posDef hB)

/-- For a positive definite $2 \times 2$ real matrix $B$, `CFC.sqrt B` is Hermitian. -/
theorem isHermitian_sqrt_of_posDef {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    (CFC.sqrt B).IsHermitian :=
  (posDef_sqrt hB).isHermitian

/-- For a positive definite $2 \times 2$ real matrix $B$, `(CFC.sqrt B)⁻¹` is positive definite. -/
theorem posDef_inv_sqrt {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹.PosDef :=
  (posDef_sqrt hB).inv

/-- For positive definite $B$, `(CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹`. -/
theorem inv_sqrt_mul_inv_sqrt {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
  rw [hB.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self B⁻¹ hB.posSemidef.inv.nonneg]

private theorem sqrt_mul_inv_sqrt {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    CFC.sqrt B * (CFC.sqrt B)⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hB))

private theorem inv_sqrt_mul_sqrt {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * CFC.sqrt B = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hB))

/-- Conjugating `whitenedMatrix A B` back by `CFC.sqrt B` recovers $A$. -/
theorem sqrt_mul_whitenedMatrix_mul_sqrt {A B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    CFC.sqrt B * whitenedMatrix A B * CFC.sqrt B = A := by
  calc
    CFC.sqrt B * ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * CFC.sqrt B
        = (CFC.sqrt B * (CFC.sqrt B)⁻¹) * A * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) := by
          simp only [Matrix.mul_assoc]
    _ = A := by rw [sqrt_mul_inv_sqrt hB, inv_sqrt_mul_sqrt hB, one_mul, mul_one]

/-- When $A$ is Hermitian and $B$ is positive definite, the whitened matrix
$C = B^{-1/2} A B^{-1/2}$ is Hermitian (symmetric). -/
theorem isHermitian_whitenedMatrix {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    (whitenedMatrix A B).IsHermitian := by
  have hS : (CFC.sqrt B)⁻¹ᴴ = (CFC.sqrt B)⁻¹ := (posDef_inv_sqrt hB).isHermitian
  simpa only [whitenedMatrix, hS] using isHermitian_conjTranspose_mul_mul (CFC.sqrt B)⁻¹ hA

/-- For positive definite $B$, the whitened matrix $B^{-1/2} A B^{-1/2}$ vanishes if and only if
$A = 0$. -/
@[simp, grind =]
theorem whitenedMatrix_eq_zero_iff {A B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    whitenedMatrix A B = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [whitenedMatrix, h]⟩
  rw [← sqrt_mul_whitenedMatrix_mul_sqrt (A := A) hB, h, mul_zero, zero_mul]

/-- Cyclic trace invariance identifies $\mathrm{tr}(B^{-1/2} A B^{-1/2})$ with
$\mathrm{tr}(B^{-1} A)$. -/
theorem trace_whitenedMatrix {A B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    (whitenedMatrix A B).trace = (B⁻¹ * A).trace := by
  rw [whitenedMatrix, Matrix.trace_mul_cycle, inv_sqrt_mul_inv_sqrt hB]

/-- Multiplicativity of the determinant identifies $\det(B^{-1/2} A B^{-1/2})$ with
$\det(A) / \det(B)$. -/
theorem det_whitenedMatrix {A B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    (whitenedMatrix A B).det = A.det / B.det := by
  have hdetB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  calc
    (whitenedMatrix A B).det
        = (CFC.sqrt B)⁻¹.det * A.det * (CFC.sqrt B)⁻¹.det := by
          simp [whitenedMatrix, det_mul]
    _ = ((CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹).det * A.det := by
          rw [det_mul]
          ring
    _ = B⁻¹.det * A.det := by rw [inv_sqrt_mul_inv_sqrt hB]
    _ = A.det / B.det := by
          rw [det_nonsing_inv, Ring.inverse_of_isUnit hdetB]
          simp [div_eq_mul_inv, mul_comm]

/-- Explicit trace formula
$\mathrm{tr}(B^{-1} A) = 2(a_1 c_2 + c_1 a_2 - b_1 b_2) / (2 a_1 c_1 - b_1^2)$ for
$B = \mathrm{quadMatrix}(a_1, b_1, c_1)$ positive definite and
$A = \mathrm{quadMatrix}(a_2, b_2, c_2)$. -/
theorem trace_inv_quadMatrix_mul_quadMatrix {a₁ b₁ c₁ : ℝ} (a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) :
    ((quadMatrix a₁ b₁ c₁)⁻¹ * quadMatrix a₂ b₂ c₂).trace =
      2 * (a₁ * c₂ + c₁ * a₂ - b₁ * b₂) / (2 * a₁ * c₁ - b₁ ^ 2) := by
  have hdet : (quadMatrix a₁ b₁ c₁).det ≠ 0 := hB.det_pos.ne'
  have hunit : IsUnit (quadMatrix a₁ b₁ c₁).det := isUnit_iff_ne_zero.mpr hdet
  rw [Matrix.inv_def, Ring.inverse_of_isUnit hunit, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.adjugate_fin_two]
  simp [Matrix.trace, Fin.sum_univ_two, vecMul, dotProduct]
  field_simp
  ring

/-- The spectral radius $\rho(M) = \max(|\lambda_0|, |\lambda_1|)$ of a $2 \times 2$ real
Hermitian (symmetric) matrix $M$. -/
noncomputable def hermitianSpectralRadius {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  max |hM.eigenvalues 0| |hM.eigenvalues 1|

theorem hermitianSpectralRadius_def {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    hermitianSpectralRadius hM = max |hM.eigenvalues 0| |hM.eigenvalues 1| :=
  rfl

/-- The spectral radius of a $2 \times 2$ Hermitian matrix is nonnegative. -/
theorem hermitianSpectralRadius_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    0 ≤ hermitianSpectralRadius hM := by
  simp [hermitianSpectralRadius]

/-- Every eigenvalue of $M$ has absolute value at most `hermitianSpectralRadius hM`. -/
theorem abs_eigenvalues_le_hermitianSpectralRadius {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) (i : Fin 2) :
    |hM.eigenvalues i| ≤ hermitianSpectralRadius hM := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- At least one eigenvalue of $M$ attains `hermitianSpectralRadius hM` in absolute value. -/
theorem exists_abs_eigenvalues_eq_hermitianSpectralRadius {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) :
    ∃ i : Fin 2, |hM.eigenvalues i| = hermitianSpectralRadius hM := by
  rcases le_total |hM.eigenvalues 0| |hM.eigenvalues 1| with h | h
  · exact ⟨1, (max_eq_right h).symm⟩
  · exact ⟨0, (max_eq_left h).symm⟩

/-- Equivalence of `hermitianSpectralRadius hM` with the indexed supremum
$\sup_{i \in \mathrm{Fin}\,2} |\lambda_i|$. -/
theorem hermitianSpectralRadius_eq_ciSup {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    hermitianSpectralRadius hM = ⨆ i : Fin 2, |hM.eigenvalues i| := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_abs_eigenvalues_eq_hermitianSpectralRadius hM
    rw [← hi]
    exact le_ciSup (f := fun j : Fin 2 ↦ |hM.eigenvalues j|) (Set.finite_range _).bddAbove i
  · exact ciSup_le (abs_eigenvalues_le_hermitianSpectralRadius hM)

/-- Equivalence of `hermitianSpectralRadius hM` with
$\sup_{\lambda \in \sigma_{\mathbb{R}}(M)} |\lambda|$. -/
theorem hermitianSpectralRadius_eq_sSup_spectrum {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) :
    hermitianSpectralRadius hM = sSup ((abs : ℝ → ℝ) '' spectrum ℝ M) := by
  rw [hM.spectrum_real_eq_range_eigenvalues, ← Set.range_comp, sSup_range,
    hermitianSpectralRadius_eq_ciSup]
  rfl

/-- The spectral radius of a $2 \times 2$ Hermitian matrix vanishes if and only if $M = 0$. -/
@[simp, grind =]
theorem hermitianSpectralRadius_eq_zero_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    hermitianSpectralRadius hM = 0 ↔ M = 0 := by
  rw [← hM.eigenvalues_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hi : |hM.eigenvalues i| ≤ 0 := h ▸ abs_eigenvalues_le_hermitianSpectralRadius hM i
    exact abs_nonpos_iff.mp hi
  · intro h
    simp [hermitianSpectralRadius, h]

/-- The spectral radius of a $2 \times 2$ Hermitian matrix is strictly positive if and only if
$M \neq 0$. -/
theorem hermitianSpectralRadius_pos_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    0 < hermitianSpectralRadius hM ↔ M ≠ 0 := by
  rw [(hermitianSpectralRadius_nonneg hM).lt_iff_ne', ne_eq, hermitianSpectralRadius_eq_zero_iff]

/-- The characteristic discriminant $\mathrm{tr}(M)^2 - 4 \det(M)$ of a $2 \times 2$ real
Hermitian matrix is nonnegative and equals $(\lambda_0 - \lambda_1)^2$. -/
theorem trace_sq_sub_four_mul_det_eq_sq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    M.trace ^ 2 - 4 * M.det = (hM.eigenvalues 0 - hM.eigenvalues 1) ^ 2 := by
  have htr : M.trace = hM.eigenvalues 0 + hM.eigenvalues 1 := by
    simpa [Fin.sum_univ_two] using hM.trace_eq_sum_eigenvalues
  have hdet : M.det = hM.eigenvalues 0 * hM.eigenvalues 1 := by
    simpa [Fin.prod_univ_two] using hM.det_eq_prod_eigenvalues
  rw [htr, hdet]
  ring

theorem trace_sq_sub_four_mul_det_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    0 ≤ M.trace ^ 2 - 4 * M.det := by
  rw [trace_sq_sub_four_mul_det_eq_sq hM]
  exact sq_nonneg _

/-- Unordered closed-form formula for the two eigenvalues of a $2 \times 2$ real Hermitian matrix
in terms of its trace and determinant:
$\{\lambda_0, \lambda_1\} = \{(\mathrm{tr}(M) \pm \sqrt{\mathrm{tr}(M)^2 - 4 \det(M)}) / 2\}$. -/
theorem eigenvalues_eq_trace_det_or {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    (hM.eigenvalues 0 = (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 ∧
      hM.eigenvalues 1 = (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2) ∨
    (hM.eigenvalues 0 = (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 ∧
      hM.eigenvalues 1 = (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2) := by
  have htr : M.trace = hM.eigenvalues 0 + hM.eigenvalues 1 := by
    simpa [Fin.sum_univ_two] using hM.trace_eq_sum_eigenvalues
  have hsqrt : Real.sqrt (M.trace ^ 2 - 4 * M.det) = |hM.eigenvalues 0 - hM.eigenvalues 1| := by
    rw [trace_sq_sub_four_mul_det_eq_sq hM, Real.sqrt_sq_eq_abs]
  rw [hsqrt, htr]
  rcases le_total (hM.eigenvalues 1) (hM.eigenvalues 0) with hle | hle
  · left
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ⟨by ring, by ring⟩
  · right
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨by ring, by ring⟩

/-- Closed-form formula for the spectral radius of any $2 \times 2$ real Hermitian matrix via its
trace and determinant:
$$\rho(M) = \frac{|\mathrm{tr}(M)| + \sqrt{\mathrm{tr}(M)^2 - 4 \det(M)}}{2}.$$ -/
theorem hermitianSpectralRadius_eq_trace_det {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    hermitianSpectralRadius hM = (|M.trace| + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 := by
  set d := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hpair : hermitianSpectralRadius hM =
      max |(M.trace + d) / 2| |(M.trace - d) / 2| := by
    rcases eigenvalues_eq_trace_det_or hM with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [hermitianSpectralRadius, h0, h1]
    · rw [hermitianSpectralRadius, h0, h1, max_comm]
  rw [hpair]
  rcases le_total 0 M.trace with ht | ht
  · have h1 : |(M.trace + d) / 2| = (M.trace + d) / 2 :=
      abs_of_nonneg (by positivity)
    have h2 : |(M.trace - d) / 2| ≤ (M.trace + d) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_of_nonneg ht, max_eq_left (h1.symm ▸ h2), h1]
  · have h1 : |(M.trace - d) / 2| = (-M.trace + d) / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two' ℝ), abs_of_nonpos (by linarith)]
      ring
    have h2 : |(M.trace + d) / 2| ≤ (-M.trace + d) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_of_nonpos ht, max_eq_right (h1.symm ▸ h2), h1]

/-- Closed-form spectral radius of the whitened matrix $C = B^{-1/2} A B^{-1/2}$ directly in terms
of $\mathrm{tr}(B^{-1} A)$ and $\det(A) / \det(B)$. -/
theorem hermitianSpectralRadius_whitenedMatrix_eq_trace_det {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    hermitianSpectralRadius (isHermitian_whitenedMatrix hA hB) =
      (|(B⁻¹ * A).trace| + Real.sqrt ((B⁻¹ * A).trace ^ 2 - 4 * (A.det / B.det))) / 2 := by
  rw [hermitianSpectralRadius_eq_trace_det, trace_whitenedMatrix hB, det_whitenedMatrix hB]

/-! ### 4. Rayleigh Quotient Maximization and Quadratic-Ratio Optimization -/

private theorem dotProduct_transpose_mulVec_left (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : Fin 2 → ℝ) :
    (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  ring

private theorem dotProduct_mulVec_left (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : Fin 2 → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- Pointwise Rayleigh quotient bound for a $2 \times 2$ real Hermitian matrix:
$|\langle u, M u \rangle| \le \rho(M) \langle u, u \rangle$ for all $u \in \mathbb{R}^2$. -/
theorem abs_dotProduct_mulVec_le_spectralRadius_mul {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) (u : Fin 2 → ℝ) :
    |u ⬝ᵥ (M *ᵥ u)| ≤ hermitianSpectralRadius hM * (u ⬝ᵥ u) := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := hM.eigenvectorUnitary
  let y : Fin 2 → ℝ := Uᵀ *ᵥ u
  have hU_unit : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hy_norm : y ⬝ᵥ y = u ⬝ᵥ u := by
    dsimp only [y]
    rw [dotProduct_transpose_mulVec_left, mulVec_mulVec, hU_unit, one_mulVec]
  have hquad : u ⬝ᵥ (M *ᵥ u) = y ⬝ᵥ (diagonal hM.eigenvalues *ᵥ y) := by
    have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hM.spectral_theorem
    have hMu : M *ᵥ u = U *ᵥ (diagonal hM.eigenvalues *ᵥ y) := by
      conv_lhs => rw [hspec, Matrix.mul_assoc]
      simp only [y, ← mulVec_mulVec]
    rw [hMu, ← dotProduct_transpose_mulVec_left]
  have hdiag : y ⬝ᵥ (diagonal hM.eigenvalues *ᵥ y) =
      hM.eigenvalues 0 * y 0 ^ 2 + hM.eigenvalues 1 * y 1 ^ 2 := by
    simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two]
    ring
  have hy_sum : y ⬝ᵥ y = y 0 ^ 2 + y 1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have h0 := abs_eigenvalues_le_hermitianSpectralRadius hM 0
  have h1 := abs_eigenvalues_le_hermitianSpectralRadius hM 1
  rw [hquad, hdiag, ← hy_norm, hy_sum]
  calc
    |hM.eigenvalues 0 * y 0 ^ 2 + hM.eigenvalues 1 * y 1 ^ 2|
        ≤ |hM.eigenvalues 0 * y 0 ^ 2| + |hM.eigenvalues 1 * y 1 ^ 2| := abs_add_le _ _
    _ = |hM.eigenvalues 0| * y 0 ^ 2 + |hM.eigenvalues 1| * y 1 ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (y 0)), abs_of_nonneg (sq_nonneg (y 1))]
    _ ≤ hermitianSpectralRadius hM * y 0 ^ 2 + hermitianSpectralRadius hM * y 1 ^ 2 := by
        gcongr
    _ = hermitianSpectralRadius hM * (y 0 ^ 2 + y 1 ^ 2) := by ring

/-- Attainment of the Rayleigh quotient bound on the unit sphere in $\mathbb{R}^2$. -/
theorem exists_unit_abs_dotProduct_mulVec_eq_spectralRadius {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) :
    ∃ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧ |u ⬝ᵥ (M *ᵥ u)| = hermitianSpectralRadius hM := by
  obtain ⟨i, hi⟩ := exists_abs_eigenvalues_eq_hermitianSpectralRadius hM
  let U : Matrix (Fin 2) (Fin 2) ℝ := hM.eigenvectorUnitary
  let u : Fin 2 → ℝ := U *ᵥ Pi.single i 1
  have hU_star : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hu_norm : u ⬝ᵥ u = 1 := by
    dsimp only [u]
    rw [dotProduct_mulVec_left, mulVec_mulVec, hU_star, one_mulVec]
    simp
  have hu_eig : M *ᵥ u = hM.eigenvalues i • u := by
    simpa only [u, U, hM.eigenvectorUnitary_mulVec i] using hM.mulVec_eigenvectorBasis i
  refine ⟨u, hu_norm, ?_⟩
  rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, hi]

/-- Existence of a nonzero vector $u \in \mathbb{R}^2$ attaining
$|\langle u, M u \rangle| = \rho(M) \langle u, u \rangle$. -/
theorem exists_ne_zero_abs_dotProduct_mulVec_eq_spectralRadius_mul {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) :
    ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ |u ⬝ᵥ (M *ᵥ u)| = hermitianSpectralRadius hM * (u ⬝ᵥ u) := by
  obtain ⟨u, hu1, hval⟩ := exists_unit_abs_dotProduct_mulVec_eq_spectralRadius hM
  refine ⟨u, ?_, ?_⟩
  · rintro rfl
    simp at hu1
  · rw [hval, hu1, mul_one]

/-- Rayleigh quotient maximization for $2 \times 2$ real Hermitian matrices:
$$\sup_{u \neq 0} \frac{|\langle u, M u \rangle|}{\langle u, u \rangle} = \rho(M).$$ -/
theorem sSup_abs_rayleigh_eq_spectralRadius {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    sSup {r : ℝ | ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ r = |u ⬝ᵥ (M *ᵥ u)| / (u ⬝ᵥ u)} =
      hermitianSpectralRadius hM := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨u, hu1, hval⟩ := exists_unit_abs_dotProduct_mulVec_eq_spectralRadius hM
    refine ⟨u, ?_, ?_⟩
    · rintro rfl
      simp at hu1
    · rw [hval, hu1, div_one]
  · rintro r ⟨u, hu, rfl⟩
    have hu_pos : 0 < u ⬝ᵥ u :=
      lt_of_le_of_ne (dotProduct_self_star_nonneg u)
        (fun h ↦ hu (dotProduct_self_eq_zero.mp h.symm))
    exact (div_le_iff₀ hu_pos).mpr (abs_dotProduct_mulVec_le_spectralRadius_mul hM u)

/-- Whitening identity for the $B$-norm:
$\langle B^{1/2} u, B^{1/2} u \rangle = \langle u, B u \rangle$. -/
theorem dotProduct_sqrt_mulVec_self {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef)
    (u : Fin 2 → ℝ) :
    (CFC.sqrt B *ᵥ u) ⬝ᵥ (CFC.sqrt B *ᵥ u) = u ⬝ᵥ (B *ᵥ u) := by
  have hS_symm : (CFC.sqrt B)ᵀ = CFC.sqrt B :=
    isHermitian_iff_isSymm.mp (isHermitian_sqrt_of_posDef hB)
  rw [dotProduct_mulVec_left, hS_symm, mulVec_mulVec, sqrt_mul_sqrt_of_posDef hB]

/-- Whitening identity for the $A$-pairing:
$\langle B^{1/2} u, C (B^{1/2} u) \rangle = \langle u, A u \rangle$ where
$C = B^{-1/2} A B^{-1/2}$. -/
theorem dotProduct_whitenedMatrix_sqrt_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) (u : Fin 2 → ℝ) :
    (CFC.sqrt B *ᵥ u) ⬝ᵥ (whitenedMatrix A B *ᵥ (CFC.sqrt B *ᵥ u)) = u ⬝ᵥ (A *ᵥ u) := by
  have hS_symm : (CFC.sqrt B)ᵀ = CFC.sqrt B :=
    isHermitian_iff_isSymm.mp (isHermitian_sqrt_of_posDef hB)
  rw [dotProduct_mulVec_left, hS_symm, mulVec_mulVec, mulVec_mulVec,
    sqrt_mul_whitenedMatrix_mul_sqrt hB]

/-- Pointwise generalized Rayleigh quotient bound: for Hermitian $A$ and positive definite $B$,
$|\langle u, A u \rangle| \le \rho(B^{-1/2} A B^{-1/2}) \langle u, B u \rangle$ for all
$u \in \mathbb{R}^2$. -/
theorem abs_dotProduct_mulVec_le_spectralRadius_whitenedMatrix {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) (u : Fin 2 → ℝ) :
    |u ⬝ᵥ (A *ᵥ u)| ≤
      hermitianSpectralRadius (isHermitian_whitenedMatrix hA hB) * (u ⬝ᵥ (B *ᵥ u)) := by
  rw [← dotProduct_whitenedMatrix_sqrt_mulVec A hB u, ← dotProduct_sqrt_mulVec_self hB u]
  exact abs_dotProduct_mulVec_le_spectralRadius_mul (isHermitian_whitenedMatrix hA hB)
    (CFC.sqrt B *ᵥ u)

/-- Attainment of the generalized Rayleigh quotient bound: there exists $u \neq 0$ with
$|\langle u, A u \rangle| = \rho(B^{-1/2} A B^{-1/2}) \langle u, B u \rangle$. -/
theorem exists_ne_zero_abs_dotProduct_eq_spectralRadius_whitenedMatrix
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ u : Fin 2 → ℝ, u ≠ 0 ∧
      |u ⬝ᵥ (A *ᵥ u)| =
        hermitianSpectralRadius (isHermitian_whitenedMatrix hA hB) * (u ⬝ᵥ (B *ᵥ u)) := by
  let hC := isHermitian_whitenedMatrix hA hB
  obtain ⟨w, hw1, hval⟩ := exists_unit_abs_dotProduct_mulVec_eq_spectralRadius hC
  let u : Fin 2 → ℝ := (CFC.sqrt B)⁻¹ *ᵥ w
  have hSu : CFC.sqrt B *ᵥ u = w := by
    simp only [u, mulVec_mulVec, sqrt_mul_inv_sqrt hB, one_mulVec]
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    rw [hu0, mulVec_zero] at hSu
    rw [← hSu] at hw1
    simp at hw1
  · rw [← dotProduct_whitenedMatrix_sqrt_mulVec A hB u, ← dotProduct_sqrt_mulVec_self hB u,
      hSu, hval, hw1, mul_one]

/-- Exact set equality between the generalized Rayleigh quotient values of $(A, B)$ and the
standard Rayleigh quotient values of $C = B^{-1/2} A B^{-1/2}$. -/
theorem genRayleigh_set_eq_rayleigh_set_whitenedMatrix (A : Matrix (Fin 2) (Fin 2) ℝ)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef) :
    {r : ℝ | ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ r = |u ⬝ᵥ (A *ᵥ u)| / (u ⬝ᵥ (B *ᵥ u))} =
      {r : ℝ | ∃ w : Fin 2 → ℝ, w ≠ 0 ∧
        r = |w ⬝ᵥ (whitenedMatrix A B *ᵥ w)| / (w ⬝ᵥ w)} := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨CFC.sqrt B *ᵥ u, ?_, ?_⟩
    · intro hw
      apply hu
      calc
        u = ((CFC.sqrt B)⁻¹ * CFC.sqrt B) *ᵥ u := by rw [inv_sqrt_mul_sqrt hB, one_mulVec]
        _ = (CFC.sqrt B)⁻¹ *ᵥ (CFC.sqrt B *ᵥ u) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hw, mulVec_zero]
    · rw [dotProduct_whitenedMatrix_sqrt_mulVec A hB u, dotProduct_sqrt_mulVec_self hB u]
  · rintro ⟨w, hw, rfl⟩
    let u : Fin 2 → ℝ := (CFC.sqrt B)⁻¹ *ᵥ w
    have hSu : CFC.sqrt B *ᵥ u = w := by
      simp only [u, mulVec_mulVec, sqrt_mul_inv_sqrt hB, one_mulVec]
    refine ⟨u, ?_, ?_⟩
    · intro hu
      apply hw
      rw [← hSu, hu, mulVec_zero]
    · rw [← dotProduct_whitenedMatrix_sqrt_mulVec A hB u, ← dotProduct_sqrt_mulVec_self hB u, hSu]

/-- Generalized Rayleigh quotient maximization: for Hermitian $A$ and positive definite $B$,
$$\sup_{u \neq 0} \frac{|\langle u, A u \rangle|}{\langle u, B u \rangle} =
  \rho(B^{-1/2} A B^{-1/2}).$$ -/
theorem sSup_abs_genRayleigh_eq_spectralRadius {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) :
    sSup {r : ℝ | ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ r = |u ⬝ᵥ (A *ᵥ u)| / (u ⬝ᵥ (B *ᵥ u))} =
      hermitianSpectralRadius (isHermitian_whitenedMatrix hA hB) := by
  rw [genRayleigh_set_eq_rayleigh_set_whitenedMatrix A hB,
    sSup_abs_rayleigh_eq_spectralRadius (isHermitian_whitenedMatrix hA hB)]

/-- Pointwise quadratic-polynomial dominance bound: for positive definite
$B = \mathrm{quadMatrix}(a_1, b_1, c_1)$ and any $(a_2, b_2, c_2)$,
$$|P(\nu)| \le \rho(B^{-1/2} A B^{-1/2}) \, Q(\nu), \qquad \forall \nu \in \mathbb{R}.$$ -/
theorem abs_quadPoly_le_spectralRadius_mul {a₁ b₁ c₁ : ℝ} (a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) (ν : ℝ) :
    |quadPoly a₂ b₂ c₂ ν| ≤
      hermitianSpectralRadius
        (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB) *
          quadPoly a₁ b₁ c₁ ν := by
  rw [← dotProduct_quadMatrix_mulVec_one a₂ b₂ c₂ ν,
    ← dotProduct_quadMatrix_mulVec_one a₁ b₁ c₁ ν]
  exact abs_dotProduct_mulVec_le_spectralRadius_whitenedMatrix
    (isHermitian_quadMatrix a₂ b₂ c₂) hB ![ν, 1]

/-- Asymptotic leading-coefficient bound: if $|P(\nu)| \le M Q(\nu)$ for all $\nu \in \mathbb{R}$
with $a_1 > 0$, then $|a_2| / a_1 \le M$. -/
theorem abs_lead_div_le_of_forall_abs_quadPoly_le {a₁ b₁ c₁ a₂ b₂ c₂ M : ℝ}
    (ha₁ : 0 < a₁)
    (hbound : ∀ ν : ℝ, |quadPoly a₂ b₂ c₂ ν| ≤ M * quadPoly a₁ b₁ c₁ ν) :
    |a₂| / a₁ ≤ M := by
  rw [div_le_iff₀ ha₁]
  by_contra! hlt
  set d := |a₂| - M * a₁
  have hd : 0 < d := sub_pos.mpr hlt
  set K := max 0 (2 * M * c₁ + 2 * |c₂|)
  have hK0 : 0 ≤ K := le_max_left _ _
  have hKc : 2 * M * c₁ + 2 * |c₂| ≤ K := le_max_right _ _
  let ν : ℝ := (K + 1) / d + 1
  have hν_gt_one : 1 < ν := by
    have : 0 < (K + 1) / d := div_pos (by linarith) hd
    linarith
  have hν_sq_gt : (K + 1) / d < ν ^ 2 := by
    have h1 : (K + 1) / d < ν := by linarith
    have h2 : ν < ν ^ 2 := by nlinarith
    exact h1.trans h2
  have hp := hbound ν
  have hm := hbound (-ν)
  have hsum : 2 * |a₂| * ν ^ 2 ≤ |quadPoly a₂ b₂ c₂ ν| + |quadPoly a₂ b₂ c₂ (-ν)| + 4 * |c₂| := by
    have hlin : 2 * a₂ * ν ^ 2 =
        quadPoly a₂ b₂ c₂ ν + quadPoly a₂ b₂ c₂ (-ν) - 4 * c₂ := by
      simp only [quadPoly]
      ring
    have habs : |2 * a₂ * ν ^ 2| = 2 * |a₂| * ν ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_of_nonneg (sq_nonneg ν)]
    calc
      2 * |a₂| * ν ^ 2 = |(quadPoly a₂ b₂ c₂ ν + quadPoly a₂ b₂ c₂ (-ν)) - 4 * c₂| := by
        rw [← habs, hlin]
      _ ≤ |quadPoly a₂ b₂ c₂ ν + quadPoly a₂ b₂ c₂ (-ν)| + |4 * c₂| := abs_sub _ _
      _ ≤ |quadPoly a₂ b₂ c₂ ν| + |quadPoly a₂ b₂ c₂ (-ν)| + 4 * |c₂| := by
        have h4 : |4 * c₂| = 4 * |c₂| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [abs_add_le (quadPoly a₂ b₂ c₂ ν) (quadPoly a₂ b₂ c₂ (-ν))]
  have hqsum : quadPoly a₁ b₁ c₁ ν + quadPoly a₁ b₁ c₁ (-ν) = 2 * a₁ * ν ^ 2 + 4 * c₁ := by
    simp only [quadPoly]
    ring
  have hineq : d * ν ^ 2 ≤ K := by
    have hcomb : 2 * |a₂| * ν ^ 2 ≤ M * (2 * a₁ * ν ^ 2 + 4 * c₁) + 4 * |c₂| := by
      linarith [hsum, hp, hm, mul_add M (quadPoly a₁ b₁ c₁ ν) (quadPoly a₁ b₁ c₁ (-ν)),
        congr_arg (M * ·) hqsum]
    have hhalf : d * ν ^ 2 ≤ 2 * M * c₁ + 2 * |c₂| := by
      dsimp only [d]
      nlinarith
    exact hhalf.trans hKc
  have hcontra : K + 1 < ν ^ 2 * d := (div_lt_iff₀ hd).mp hν_sq_gt
  nlinarith

/-- Exact scalar supremum over $\nu \in \mathbb{R}$: for positive definite
$B = \mathrm{quadMatrix}(a_1, b_1, c_1)$ and any $A = \mathrm{quadMatrix}(a_2, b_2, c_2)$,
$$\sup_{\nu \in \mathbb{R}} \frac{|P(\nu)|}{Q(\nu)} = \rho(B^{-1/2} A B^{-1/2}).$$ -/
theorem sSup_abs_quadRatio_eq_spectralRadius {a₁ b₁ c₁ : ℝ} (a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) :
    sSup (Set.range fun ν : ℝ ↦ |quadPoly a₂ b₂ c₂ ν| / quadPoly a₁ b₁ c₁ ν) =
      hermitianSpectralRadius
        (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB) := by
  let hA := isHermitian_quadMatrix a₂ b₂ c₂
  let hC := isHermitian_whitenedMatrix hA hB
  let R := Set.range fun ν : ℝ ↦ |quadPoly a₂ b₂ c₂ ν| / quadPoly a₁ b₁ c₁ ν
  have hR_ne : R.Nonempty := Set.range_nonempty _
  have hR_ub : ∀ r ∈ R, r ≤ hermitianSpectralRadius hC := by
    rintro _ ⟨ν, rfl⟩
    exact (div_le_iff₀ (quadPoly_pos_of_posDef hB ν)).mpr
      (abs_quadPoly_le_spectralRadius_mul a₂ b₂ c₂ hB ν)
  have hR_bdd : BddAbove R := ⟨hermitianSpectralRadius hC, hR_ub⟩
  apply le_antisymm (csSup_le hR_ne hR_ub)
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_ne_zero_abs_dotProduct_eq_spectralRadius_whitenedMatrix hA hB
  have hu_eta : ![u 0, u 1] = u := by
    ext i
    fin_cases i <;> rfl
  by_cases hq : u 1 ≠ 0
  · have hmem : hermitianSpectralRadius hC ∈ R := by
      refine ⟨u 0 / u 1, ?_⟩
      have hQ_pos : 0 < quadPoly a₁ b₁ c₁ (u 0 / u 1) := quadPoly_pos_of_posDef hB (u 0 / u 1)
      have hA_hom := dotProduct_quadMatrix_mulVec_eq_sq_mul_quadPoly a₂ b₂ c₂ (u 0) hq
      have hB_hom := dotProduct_quadMatrix_mulVec_eq_sq_mul_quadPoly a₁ b₁ c₁ (u 0) hq
      rw [hu_eta] at hA_hom hB_hom
      rw [hA_hom, hB_hom, abs_mul, abs_of_pos (sq_pos_of_ne_zero hq)] at hu_eq
      have hcancel : |quadPoly a₂ b₂ c₂ (u 0 / u 1)| =
          hermitianSpectralRadius hC * quadPoly a₁ b₁ c₁ (u 0 / u 1) := by
        have hq2 : u 1 ^ 2 ≠ 0 := pow_ne_zero 2 hq
        exact mul_left_cancel₀ hq2 (by linarith)
      dsimp only
      rw [hcancel, mul_div_cancel_right₀ _ hQ_pos.ne']
    exact le_csSup hR_bdd hmem
  · push Not at hq
    have hp : u 0 ≠ 0 := by
      intro hp
      apply hu_ne
      ext i
      fin_cases i <;> assumption
    have ha₁ : 0 < a₁ := ((posDef_quadMatrix_iff a₁ b₁ c₁).mp hB).1
    have hρ_eq : hermitianSpectralRadius hC = |a₂| / a₁ := by
      rw [dotProduct_quadMatrix_mulVec_vec, dotProduct_quadMatrix_mulVec_vec, hq] at hu_eq
      simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, abs_mul, abs_of_pos (sq_pos_of_ne_zero hp)] at hu_eq
      have hp2 : u 0 ^ 2 ≠ 0 := pow_ne_zero 2 hp
      have ha2 : |a₂| = hermitianSpectralRadius hC * a₁ :=
        mul_right_cancel₀ hp2 (by linarith)
      rw [ha2, mul_div_cancel_right₀ _ ha₁.ne']
    have hforall : ∀ ν : ℝ, |quadPoly a₂ b₂ c₂ ν| ≤ sSup R * quadPoly a₁ b₁ c₁ ν := fun ν ↦
      (div_le_iff₀ (quadPoly_pos_of_posDef hB ν)).mp (le_csSup hR_bdd ⟨ν, rfl⟩)
    rw [hρ_eq]
    exact abs_lead_div_le_of_forall_abs_quadPoly_le ha₁ hforall

/-- Vector reciprocal infimum: for Hermitian $A \neq 0$ and positive definite $B$,
$$\inf_{\langle u, A u \rangle \neq 0} \frac{\langle u, B u \rangle}{|\langle u, A u \rangle|} =
  \rho(B^{-1/2} A B^{-1/2})^{-1}.$$ -/
theorem sInf_genRayleigh_inv_eq_inv_spectralRadius {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) (hA_ne : A ≠ 0) :
    sInf {r : ℝ | ∃ u : Fin 2 → ℝ, u ⬝ᵥ (A *ᵥ u) ≠ 0 ∧
      r = (u ⬝ᵥ (B *ᵥ u)) / |u ⬝ᵥ (A *ᵥ u)|} =
        (hermitianSpectralRadius (isHermitian_whitenedMatrix hA hB))⁻¹ := by
  let hC := isHermitian_whitenedMatrix hA hB
  have hC_ne : whitenedMatrix A B ≠ 0 := (whitenedMatrix_eq_zero_iff hB).not.mpr hA_ne
  have hρ_pos : 0 < hermitianSpectralRadius hC := (hermitianSpectralRadius_pos_iff hC).mpr hC_ne
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨u, hu_ne, hu_eq⟩ := exists_ne_zero_abs_dotProduct_eq_spectralRadius_whitenedMatrix hA hB
    have hBu_pos : 0 < u ⬝ᵥ (B *ᵥ u) := hB.dotProduct_mulVec_pos hu_ne
    have hAu_abs_pos : 0 < |u ⬝ᵥ (A *ᵥ u)| := by
      rw [hu_eq]
      exact mul_pos hρ_pos hBu_pos
    refine ⟨u, abs_pos.mp hAu_abs_pos, ?_⟩
    rw [hu_eq, mul_comm, div_mul_eq_div_div, div_self hBu_pos.ne', one_div]
  · rintro r ⟨u, hAu_ne, rfl⟩
    have hAu_pos : 0 < |u ⬝ᵥ (A *ᵥ u)| := abs_pos.mpr hAu_ne
    have hbound := abs_dotProduct_mulVec_le_spectralRadius_whitenedMatrix hA hB u
    rw [inv_eq_one_div, div_le_div_iff₀ hρ_pos hAu_pos, one_mul, mul_comm]
    exact hbound

/-- Exact scalar reciprocal infimum over $\nu \in \mathbb{R}$: when
$(a_2, b_2, c_2) \neq (0, 0, 0)$ and $B = \mathrm{quadMatrix}(a_1, b_1, c_1)$ is positive definite,
$$\inf_{\substack{\nu \in \mathbb{R} \\ P(\nu) \neq 0}} \frac{Q(\nu)}{|P(\nu)|} =
  \rho(B^{-1/2} A B^{-1/2})^{-1}.$$ -/
theorem sInf_quadRatio_eq_inv_spectralRadius {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) (hP : (a₂, b₂, c₂) ≠ (0, 0, 0)) :
    sInf {r : ℝ | ∃ ν : ℝ, quadPoly a₂ b₂ c₂ ν ≠ 0 ∧
      r = quadPoly a₁ b₁ c₁ ν / |quadPoly a₂ b₂ c₂ ν|} =
        (hermitianSpectralRadius
          (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB))⁻¹ := by
  let hA := isHermitian_quadMatrix a₂ b₂ c₂
  let hC := isHermitian_whitenedMatrix hA hB
  have hnot_all_zero : ¬(a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact hP rfl
  have hA_ne : quadMatrix a₂ b₂ c₂ ≠ 0 :=
    (quadMatrix_eq_zero_iff a₂ b₂ c₂).not.mpr hnot_all_zero
  have hC_ne : whitenedMatrix (quadMatrix a₂ b₂ c₂) (quadMatrix a₁ b₁ c₁) ≠ 0 :=
    (whitenedMatrix_eq_zero_iff hB).not.mpr hA_ne
  have hρ_pos : 0 < hermitianSpectralRadius hC :=
    (hermitianSpectralRadius_pos_iff hC).mpr hC_ne
  let S := {r : ℝ | ∃ ν : ℝ, quadPoly a₂ b₂ c₂ ν ≠ 0 ∧
    r = quadPoly a₁ b₁ c₁ ν / |quadPoly a₂ b₂ c₂ ν|}
  have hS_ne : S.Nonempty := by
    have hex : ∃ ν : ℝ, quadPoly a₂ b₂ c₂ ν ≠ 0 := by
      by_contra! hall
      exact hnot_all_zero ((forall_quadPoly_eq_zero_iff a₂ b₂ c₂).mp hall)
    obtain ⟨ν₀, hν₀⟩ := hex
    exact ⟨quadPoly a₁ b₁ c₁ ν₀ / |quadPoly a₂ b₂ c₂ ν₀|, ν₀, hν₀, rfl⟩
  have hS_lb : ∀ r ∈ S, (hermitianSpectralRadius hC)⁻¹ ≤ r := by
    rintro _ ⟨ν, hν, rfl⟩
    have hP_pos : 0 < |quadPoly a₂ b₂ c₂ ν| := abs_pos.mpr hν
    have hbound := abs_quadPoly_le_spectralRadius_mul a₂ b₂ c₂ hB ν
    rw [inv_eq_one_div, div_le_div_iff₀ hρ_pos hP_pos, one_mul, mul_comm]
    exact hbound
  have hS_bdd : BddBelow S := ⟨(hermitianSpectralRadius hC)⁻¹, hS_lb⟩
  have hle_sInf : (hermitianSpectralRadius hC)⁻¹ ≤ sInf S := le_csInf hS_ne hS_lb
  have hsInf_pos : 0 < sInf S := (inv_pos.mpr hρ_pos).trans_le hle_sInf
  apply le_antisymm _ hle_sInf
  have hsup_le : hermitianSpectralRadius hC ≤ (sInf S)⁻¹ := by
    rw [← sSup_abs_quadRatio_eq_spectralRadius a₂ b₂ c₂ hB]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ν, rfl⟩
    have hQ_pos : 0 < quadPoly a₁ b₁ c₁ ν := quadPoly_pos_of_posDef hB ν
    by_cases hν : quadPoly a₂ b₂ c₂ ν = 0
    · simp [hν, inv_nonneg.mpr hsInf_pos.le]
    · have hmem : quadPoly a₁ b₁ c₁ ν / |quadPoly a₂ b₂ c₂ ν| ∈ S := ⟨ν, hν, rfl⟩
      have hm_le := csInf_le hS_bdd hmem
      have hP_pos : 0 < |quadPoly a₂ b₂ c₂ ν| := abs_pos.mpr hν
      rw [inv_eq_one_div, div_le_div_iff₀ hQ_pos hsInf_pos, one_mul, mul_comm]
      exact (le_div_iff₀ hP_pos).mp hm_le
  exact (le_inv_comm₀ hρ_pos hsInf_pos).mp hsup_le

/-! ### 5. Optimal GQL Blending Characterization -/

/-- Equivalence between uniform scalar quadratic dominance
$\eta |P(\nu)| \le \alpha Q(\nu)$ for all $\nu \in \mathbb{R}$ and the spectral-radius inequality
$\eta \rho(B^{-1/2} A B^{-1/2}) \le \alpha$ for $\alpha \ge 0$ and $\eta \ge 0$. -/
theorem gql_blend_bound_iff {a₁ b₁ c₁ : ℝ} (a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η) :
    (∀ ν : ℝ, η * |quadPoly a₂ b₂ c₂ ν| ≤ α * quadPoly a₁ b₁ c₁ ν) ↔
      η * hermitianSpectralRadius
        (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB) ≤ α := by
  let hC := isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB
  constructor
  · intro h
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · simpa using hα
    · rw [← le_div_iff₀' hη_pos, ← sSup_abs_quadRatio_eq_spectralRadius a₂ b₂ c₂ hB]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨ν, rfl⟩
      have hQ_pos : 0 < quadPoly a₁ b₁ c₁ ν := quadPoly_pos_of_posDef hB ν
      rw [div_le_div_iff₀ hQ_pos hη_pos]
      linarith [h ν]
  · intro h ν
    have hQ_pos : 0 < quadPoly a₁ b₁ c₁ ν := quadPoly_pos_of_posDef hB ν
    calc
      η * |quadPoly a₂ b₂ c₂ ν|
          ≤ η * (hermitianSpectralRadius hC * quadPoly a₁ b₁ c₁ ν) :=
            mul_le_mul_of_nonneg_left (abs_quadPoly_le_spectralRadius_mul a₂ b₂ c₂ hB ν) hη
      _ = (η * hermitianSpectralRadius hC) * quadPoly a₁ b₁ c₁ ν := by ring
      _ ≤ α * quadPoly a₁ b₁ c₁ ν := mul_le_mul_of_nonneg_right h hQ_pos.le

/-- Strict uniform scalar quadratic dominance: if $\eta \ge 0$ and
$\eta \rho(B^{-1/2} A B^{-1/2}) < \alpha$, then $\eta |P(\nu)| < \alpha Q(\nu)$ for all
$\nu \in \mathbb{R}$. -/
theorem gql_blend_strict_bound_of_lt {a₁ b₁ c₁ : ℝ} (a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) {α η : ℝ} (hη : 0 ≤ η)
    (hlt : η * hermitianSpectralRadius
      (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB) < α)
    (ν : ℝ) :
    η * |quadPoly a₂ b₂ c₂ ν| < α * quadPoly a₁ b₁ c₁ ν := by
  let hC := isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB
  have hQ_pos : 0 < quadPoly a₁ b₁ c₁ ν := quadPoly_pos_of_posDef hB ν
  calc
    η * |quadPoly a₂ b₂ c₂ ν|
        ≤ (η * hermitianSpectralRadius hC) * quadPoly a₁ b₁ c₁ ν := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_quadPoly_le_spectralRadius_mul a₂ b₂ c₂ hB ν) hη
    _ < α * quadPoly a₁ b₁ c₁ ν := mul_lt_mul_of_pos_right hlt hQ_pos

/-- Unclamped GQL ratio $\alpha \rho(B^{-1/2} A B^{-1/2})^{-1}$, defaulting to $1$ when
$A = \mathrm{quadMatrix}(a_2, b_2, c_2) = 0$ (where $P \equiv 0$ imposes no upper bound). -/
noncomputable def optimalGqlRatio (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) (α : ℝ) : ℝ :=
  if quadMatrix a₂ b₂ c₂ = 0 then 1
  else α * (hermitianSpectralRadius
    (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB))⁻¹

theorem optimalGqlRatio_def (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) (α : ℝ) :
    optimalGqlRatio a₁ b₁ c₁ a₂ b₂ c₂ hB α =
      if quadMatrix a₂ b₂ c₂ = 0 then 1
      else α * (hermitianSpectralRadius
        (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB))⁻¹ :=
  rfl

/-- Reformulation of `optimalGqlRatio` branching directly on whether the spectral radius
vanishes. -/
theorem optimalGqlRatio_eq_ite_spectralRadius (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) (α : ℝ) :
    optimalGqlRatio a₁ b₁ c₁ a₂ b₂ c₂ hB α =
      if hermitianSpectralRadius
          (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB) = 0
        then 1
        else α / hermitianSpectralRadius
          (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB) := by
  have hiff : hermitianSpectralRadius
      (isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB) = 0 ↔
        quadMatrix a₂ b₂ c₂ = 0 := by
    rw [hermitianSpectralRadius_eq_zero_iff, whitenedMatrix_eq_zero_iff hB]
  simp only [optimalGqlRatio, hiff, div_eq_mul_inv]

/-- For $\alpha \ge 0$, `optimalGqlRatio` is nonnegative. -/
theorem optimalGqlRatio_nonneg (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ optimalGqlRatio a₁ b₁ c₁ a₂ b₂ c₂ hB α := by
  unfold optimalGqlRatio
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg hα (inv_nonneg.mpr (hermitianSpectralRadius_nonneg _))

/-- Optimal $[0, 1]$-clamped GQL blending coefficient
$\eta = \min(1, \mathrm{optimalGqlRatio})$. -/
noncomputable def optimalGqlBlend (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) (α : ℝ) : ℝ :=
  min 1 (optimalGqlRatio a₁ b₁ c₁ a₂ b₂ c₂ hB α)

theorem optimalGqlBlend_def (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) (α : ℝ) :
    optimalGqlBlend a₁ b₁ c₁ a₂ b₂ c₂ hB α =
      min 1 (optimalGqlRatio a₁ b₁ c₁ a₂ b₂ c₂ hB α) :=
  rfl

/-- For $\alpha \ge 0$, `optimalGqlBlend` lies in $[0, 1]$. -/
theorem optimalGqlBlend_mem_Icc (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) {α : ℝ} (hα : 0 ≤ α) :
    optimalGqlBlend a₁ b₁ c₁ a₂ b₂ c₂ hB α ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (optimalGqlRatio_nonneg a₁ b₁ c₁ a₂ b₂ c₂ hB hα), min_le_left _ _⟩

/-- Characterization of admissible $[0, 1]$ blending factors via `optimalGqlBlend`: for
$\alpha \ge 0$ and $\eta \in [0, 1]$, $\eta$ satisfies the uniform dominance bound
$\forall \nu,\, \eta |P(\nu)| \le \alpha Q(\nu)$ if and only if
$\eta \le \mathrm{optimalGqlBlend}$. -/
theorem le_optimalGqlBlend_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) {α η : ℝ} (hα : 0 ≤ α) (hη : η ∈ Set.Icc 0 1) :
    η ≤ optimalGqlBlend a₁ b₁ c₁ a₂ b₂ c₂ hB α ↔
      ∀ ν : ℝ, η * |quadPoly a₂ b₂ c₂ ν| ≤ α * quadPoly a₁ b₁ c₁ ν := by
  let hC := isHermitian_whitenedMatrix (isHermitian_quadMatrix a₂ b₂ c₂) hB
  rw [gql_blend_bound_iff a₂ b₂ c₂ hB hα hη.1, optimalGqlBlend,
    optimalGqlRatio_eq_ite_spectralRadius, le_min_iff, and_iff_right hη.2]
  split_ifs with hρ
  · simp [hρ, hα, hη.2]
  · have hρ_pos : 0 < hermitianSpectralRadius hC :=
      lt_of_le_of_ne (hermitianSpectralRadius_nonneg hC) (Ne.symm hρ)
    exact le_div_iff₀ hρ_pos

/-- `optimalGqlBlend` satisfies the uniform quadratic dominance bound
$\mathrm{optimalGqlBlend} \cdot |P(\nu)| \le \alpha Q(\nu)$ for all $\nu \in \mathbb{R}$. -/
theorem optimalGqlBlend_mul_abs_quadPoly_le (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) {α : ℝ} (hα : 0 ≤ α) (ν : ℝ) :
    optimalGqlBlend a₁ b₁ c₁ a₂ b₂ c₂ hB α * |quadPoly a₂ b₂ c₂ ν| ≤
      α * quadPoly a₁ b₁ c₁ ν :=
  (le_optimalGqlBlend_iff a₁ b₁ c₁ a₂ b₂ c₂ hB hα
    (optimalGqlBlend_mem_Icc a₁ b₁ c₁ a₂ b₂ c₂ hB hα)).mp le_rfl ν

/-- Optimality of `optimalGqlBlend`: for $\alpha \ge 0$, `optimalGqlBlend` is the greatest
blending coefficient in $[0, 1]$ satisfying $\eta |P(\nu)| \le \alpha Q(\nu)$ for all
$\nu \in \mathbb{R}$. -/
theorem isGreatest_optimalGqlBlend (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hB : (quadMatrix a₁ b₁ c₁).PosDef) {α : ℝ} (hα : 0 ≤ α) :
    IsGreatest
      {η : ℝ | η ∈ Set.Icc 0 1 ∧
        ∀ ν : ℝ, η * |quadPoly a₂ b₂ c₂ ν| ≤ α * quadPoly a₁ b₁ c₁ ν}
      (optimalGqlBlend a₁ b₁ c₁ a₂ b₂ c₂ hB α) :=
  ⟨⟨optimalGqlBlend_mem_Icc a₁ b₁ c₁ a₂ b₂ c₂ hB hα,
    optimalGqlBlend_mul_abs_quadPoly_le a₁ b₁ c₁ a₂ b₂ c₂ hB hα⟩,
   fun _ h ↦ (le_optimalGqlBlend_iff a₁ b₁ c₁ a₂ b₂ c₂ hB hα h.1).mpr h.2⟩

end Papers.arxiv_2410_14292
