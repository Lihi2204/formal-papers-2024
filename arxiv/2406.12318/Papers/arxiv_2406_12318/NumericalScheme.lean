module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka, M. Zafar, "Intrinsic phenomena of
   delta shock waves in a more realistic Chaplygin Aw-Rascle model", arXiv:2406.12318,
   https://arxiv.org/abs/2406.12318, DOI: https://doi.org/10.1080/00036811.2025.2537681.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12318.DeltaShockLimit
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split-Coefficient Matrix Factorization, Upwind Scheme, and Benchmark Regimes

This module formalizes Section 4 of Priyanka and M. Zafar (`arXiv:2406.12318`):

1. The Split-Coefficient Matrix (SCM) eigendecomposition $B = R \Lambda L$ (`\eqref{p103}`–
   `\eqref{p104}`) of the quasilinear Aw–Rascle Jacobian $B(\varrho, \upsilon)$ (`\eqref{p102}`),
   verification that $L = R^{-1}$ on $(0, 1/a)$, and proof that $R \Lambda L = B$.
2. The absolute Jacobian $|B| = R |\Lambda| L$ and flux-splitting matrices
   $B^\pm = \frac{1}{2}(B \pm |B|)$ (`\eqref{p106}`), together with the first-order upwind
   update $U_j^{n+1} = U_j^n - \frac{\Delta t}{\Delta x}(B_j^-(U_{j+1}^n - U_j^n) +
   B_j^+(U_j^n - U_{j-1}^n))$ (`\eqref{p105}`).
3. Exact phase-plane regime classification for the three Riemann initial-data configurations
   `\eqref{p107}` (Case (i), Region $I(a)$), `\eqref{p108}` (Case (ii), Region $I(b)$), and
   `\eqref{p109}` (Case (iii), Region $II$).

## Main declarations

* `Papers.arxiv_2406_12318.scmRightMatrix`, `Papers.arxiv_2406_12318.scmEigenMatrix`,
  `Papers.arxiv_2406_12318.scmLeftMatrix`: eigenvector and eigenvalue matrices $R, \Lambda, L$
  in `\eqref{p104}`.
* `Papers.arxiv_2406_12318.scmLeftMatrix_mul_scmRightMatrix`,
  `Papers.arxiv_2406_12318.scmRightMatrix_mul_scmLeftMatrix`,
  `Papers.arxiv_2406_12318.scm_factorization`: proof of $L R = I$, $R L = I$, and $B = R\Lambda L$
  (`\eqref{p103}`).
* `Papers.arxiv_2406_12318.scmAbsEigenMatrix`, `Papers.arxiv_2406_12318.scmAbsMatrix`,
  `Papers.arxiv_2406_12318.scmMatrixNeg`, `Papers.arxiv_2406_12318.scmMatrixPos`,
  `Papers.arxiv_2406_12318.scmMatrixPos_add_scmMatrixNeg`,
  `Papers.arxiv_2406_12318.scmMatrixPos_sub_scmMatrixNeg`: matrix splitting `\eqref{p106}`.
* `Papers.arxiv_2406_12318.scmUpwindStep`,
  `Papers.arxiv_2406_12318.scmUpwindStep_const`: first-order SCM upwind scheme `\eqref{p105}`
  and constant-state preservation.
* `Papers.arxiv_2406_12318.benchmark_case1_inRegionIa`,
  `Papers.arxiv_2406_12318.benchmark_case2_inRegionIb`,
  `Papers.arxiv_2406_12318.benchmark_case3_inRegionII`: exact regime membership for the
  three Riemann test cases `\eqref{p107}`, `\eqref{p108}`, and `\eqref{p109}`.

## Source correspondence

* `Aw_Rascle_Delta_Shock.tex` (`arXiv:2406.12318`):
  * `\eqref{p101}`–`\eqref{p104}`: `scmRightMatrix`, `scmEigenMatrix`, `scmLeftMatrix`,
    `scm_factorization`.
  * `\eqref{p105}`–`\eqref{p106}`: `scmAbsEigenMatrix`, `scmAbsMatrix`, `scmMatrixNeg`,
    `scmMatrixPos`, `scmUpwindStep`.
  * `\eqref{p107}`–`\eqref{p109}`: `benchmark_case1_inRegionIa`, `benchmark_case2_inRegionIb`,
    `benchmark_case3_inRegionII`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_12318

/-! ### 1. Split-Coefficient Matrix Factorization $B = R \Lambda L$ (`\eqref{p103}`–`\eqref{p104}`)
-/

section SCMFactorization

/-- Right eigenvector matrix $R = \begin{bmatrix} 1/p'(\varrho) & -1/p'(\varrho) \\ 0 & 1
\end{bmatrix}$ from `\eqref{p104}`. -/
def scmRightMatrix (P : ModelParams) (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / chaplyginPressureDeriv P ρ, -(1 / chaplyginPressureDeriv P ρ)], ![0, 1]]

/-- Diagonal eigenvalue matrix $\Lambda = \begin{bmatrix} \upsilon & 0 \\ 0 &
\upsilon - \varrho p'(\varrho) \end{bmatrix}$ from `\eqref{p104}`. -/
def scmEigenMatrix (P : ModelParams) (ρ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![v, 0], ![0, v - ρ * chaplyginPressureDeriv P ρ]]

/-- Left eigenvector matrix $L = \begin{bmatrix} p'(\varrho) & 1 \\ 0 & 1 \end{bmatrix}$ from
`\eqref{p104}`. -/
def scmLeftMatrix (P : ModelParams) (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![chaplyginPressureDeriv P ρ, 1], ![0, 1]]

/-- Left and right eigenvector matrices satisfy $L R = I$ for every admissible density
$\varrho \in (0, 1/a)$. -/
theorem scmLeftMatrix_mul_scmRightMatrix {P : ModelParams} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    scmLeftMatrix P ρ * scmRightMatrix P ρ = 1 := by
  have hp' : chaplyginPressureDeriv P ρ ≠ 0 :=
    (chaplyginPressureDeriv_pos P hρ_pos hρ_lt).ne'
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [scmLeftMatrix, scmRightMatrix, Fin.sum_univ_two, hp']

/-- Right and left eigenvector matrices satisfy $R L = I$ for every admissible density
$\varrho \in (0, 1/a)$. -/
theorem scmRightMatrix_mul_scmLeftMatrix {P : ModelParams} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    scmRightMatrix P ρ * scmLeftMatrix P ρ = 1 := by
  have hp' : chaplyginPressureDeriv P ρ ≠ 0 :=
    (chaplyginPressureDeriv_pos P hρ_pos hρ_lt).ne'
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [scmLeftMatrix, scmRightMatrix, Fin.sum_univ_two, hp']

/-- **Split-Coefficient Matrix factorization (`\eqref{p103}`)**: $B = R \Lambda L$ for every
admissible density $\varrho \in (0, 1/a)$ and velocity $\upsilon$. -/
theorem scm_factorization {P : ModelParams} {ρ v : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1) :
    scmRightMatrix P ρ * scmEigenMatrix P ρ v * scmLeftMatrix P ρ =
      awRascleJacobian P ρ v := by
  have hp' : chaplyginPressureDeriv P ρ ≠ 0 :=
    (chaplyginPressureDeriv_pos P hρ_pos hρ_lt).ne'
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [scmRightMatrix, scmEigenMatrix, scmLeftMatrix]
  all_goals field_simp [hp']
  ring

end SCMFactorization

/-! ### 2. Flux-Splitting Matrices $B^\pm$ and First-Order Upwind Scheme
(`\eqref{p105}`–`\eqref{p106}`) -/

section UpwindScheme

/-- Diagonal matrix of eigenvalue magnitudes $|\Lambda| = \mathrm{diag}(|\upsilon|,
|\upsilon - \varrho p'(\varrho)|)$. -/
def scmAbsEigenMatrix (P : ModelParams) (ρ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![|v|, 0], ![0, |v - ρ * chaplyginPressureDeriv P ρ|]]

/-- Absolute Jacobian $|B| = R |\Lambda| L$ from `\eqref{p106}`. -/
def scmAbsMatrix (P : ModelParams) (ρ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  scmRightMatrix P ρ * scmAbsEigenMatrix P ρ v * scmLeftMatrix P ρ

/-- Negative split Jacobian $B^- = \frac{1}{2}(B - |B|)$ from `\eqref{p106}`. -/
def scmMatrixNeg (P : ModelParams) (ρ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (awRascleJacobian P ρ v - scmAbsMatrix P ρ v)

/-- Positive split Jacobian $B^+ = \frac{1}{2}(B + |B|)$ from `\eqref{p106}`. -/
def scmMatrixPos (P : ModelParams) (ρ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (awRascleJacobian P ρ v + scmAbsMatrix P ρ v)

/-- The split Jacobians reconstruct $B = B^+ + B^-$. -/
theorem scmMatrixPos_add_scmMatrixNeg (P : ModelParams) (ρ v : ℝ) :
    scmMatrixPos P ρ v + scmMatrixNeg P ρ v = awRascleJacobian P ρ v := by
  ext i j
  simp only [scmMatrixPos, scmMatrixNeg, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring

/-- The split Jacobians satisfy $B^+ - B^- = |B|$. -/
theorem scmMatrixPos_sub_scmMatrixNeg (P : ModelParams) (ρ v : ℝ) :
    scmMatrixPos P ρ v - scmMatrixNeg P ρ v = scmAbsMatrix P ρ v := by
  ext i j
  simp only [scmMatrixPos, scmMatrixNeg, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  ring

/-- When both characteristic speeds $\lambda_2 = \upsilon \ge 0$ and
$\lambda_1 = \upsilon - \varrho p' \ge 0$ are nonnegative, $|B| = B$, $B^+ = B$, and $B^- = 0$. -/
theorem scm_supersonic_right {P : ModelParams} {ρ v : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : P.a * ρ < 1)
    (hv_nonneg : 0 ≤ v) (hlam1_nonneg : 0 ≤ v - ρ * chaplyginPressureDeriv P ρ) :
    scmAbsMatrix P ρ v = awRascleJacobian P ρ v ∧
      scmMatrixPos P ρ v = awRascleJacobian P ρ v ∧
      scmMatrixNeg P ρ v = 0 := by
  have habs_eig : scmAbsEigenMatrix P ρ v = scmEigenMatrix P ρ v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scmAbsEigenMatrix, scmEigenMatrix, abs_of_nonneg hv_nonneg, abs_of_nonneg hlam1_nonneg]
  have habsB : scmAbsMatrix P ρ v = awRascleJacobian P ρ v := by
    rw [scmAbsMatrix, habs_eig, scm_factorization hρ_pos hρ_lt]
  refine ⟨habsB, ?_, ?_⟩
  · ext i j
    simp only [scmMatrixPos, habsB, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [scmMatrixNeg, habsB, Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring

/-- **First-order SCM upwind update (`\eqref{p105}`)**:
$U_j^{n+1} = U_j^n - \frac{\Delta t}{\Delta x}\bigl(B_j^-(U_{j+1}^n - U_j^n) +
B_j^+(U_j^n - U_{j-1}^n)\bigr)$. -/
def scmUpwindStep (P : ModelParams) (dt dx : ℝ) (uLeft uCenter uRight : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  let ρ := uCenter 0
  let v := uCenter 1
  uCenter - (dt / dx) •
    ((scmMatrixNeg P ρ v).mulVec (uRight - uCenter) +
      (scmMatrixPos P ρ v).mulVec (uCenter - uLeft))

/-- Constant-state preservation of the first-order SCM upwind scheme `\eqref{p105}`. -/
theorem scmUpwindStep_const (P : ModelParams) (dt dx : ℝ) (u : Fin 2 → ℝ) :
    scmUpwindStep P dt dx u u u = u := by
  ext i
  simp [scmUpwindStep]

end UpwindScheme

/-! ### 3. Benchmark Initial-Data Regimes (`\eqref{p107}`–`\eqref{p109}`) -/

section Benchmarks

/-- **Section 4 Case (i) (`\eqref{p107}`)**: the Riemann data $(\varrho_l, \upsilon_l) = (1, 5)$,
$(\varrho_r, \upsilon_r) = (1, 2)$ with $B = 1$ lies in Region $I(a)$ for every
$\kappa \in \mathbb{R}$, confirming delta-shock formation as $(a, A) \to (0^+, 0^+)$
(including $\kappa = 0.25, \Gamma = 2$ and $\kappa = 0.75, \Gamma = 3$). -/
theorem benchmark_case1_inRegionIa (κ : ℝ) :
    InRegionIa 1 κ 1 5 1 2 := by
  refine ⟨zero_lt_one, zero_lt_one, by norm_num, ?_⟩
  rw [Real.one_rpow]
  norm_num

/-- **Section 4 Case (ii) (`\eqref{p108}`)**: the Riemann data $(\varrho_l, \upsilon_l) = (2, 5)$,
$(\varrho_r, \upsilon_r) = (1, 4.5)$ with $B = 1$ lies in Region $I(b)$ for every
$\kappa < 1$ (covering both $\kappa = 0.5, \Gamma = 2$ and $\kappa = 0.25, \Gamma = 1$). -/
theorem benchmark_case2_inRegionIb {κ : ℝ} (hκ₁ : κ < 1) :
    InRegionIb 1 κ 2 5 1 (4.5 : ℝ) := by
  refine ⟨by norm_num, zero_lt_one, by norm_num, ?_, by norm_num⟩
  have hpow_lt : (2 : ℝ) ^ κ < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hκ₁
  have hpow_pos : 0 < (2 : ℝ) ^ κ := Real.rpow_pos_of_pos (by norm_num) κ
  have hdiv_gt : (0.5 : ℝ) < 1 / (2 : ℝ) ^ κ := by
    rw [lt_div_iff₀ hpow_pos]
    linarith
  linarith

/-- **Section 4 Case (iii) (`\eqref{p109}`)**: the Riemann data $(\varrho_l, \upsilon_l) = (1, 5)$,
$(\varrho_r, \upsilon_r) = (2, 7)$ lies in Region $II$ for every parameter bundle $P$ with
$2 a < 1$. -/
theorem benchmark_case3_inRegionII {P : ModelParams} (ha : P.a * 2 < 1) :
    InRegionII P 1 5 2 7 :=
  ⟨zero_lt_one, by linarith [P.ha], by norm_num, ha, by norm_num⟩

end Benchmarks

end Papers.arxiv_2406_12318
