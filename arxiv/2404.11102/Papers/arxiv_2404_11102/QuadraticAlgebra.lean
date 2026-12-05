module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Existence of Solutions to Systems of General Quadratic Functional Equations in
   $\mathbb{C}^n$", arXiv:2404.11102, https://arxiv.org/abs/2404.11102. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Companion Matrices and Diagonalization of General Quadratic Forms over $\mathbb{C}$

This module formalizes under standard Lean axioms the algebraic foundations for general
bivariate quadratic polynomials
$$\mathcal{A}(u, v) = a u^2 + 2\alpha u v + b v^2 + 2\beta u + 2\gamma v + C$$
over $\mathbb{C}$, their $3 \times 3$ and $2 \times 2$ companion matrices and determinants,
principal complex square roots, signed and canonical (`+`-branch) orthogonal diagonalization
coefficients, circular-coordinate equivalences, exponential ratio identities, homogeneous
specializations ($\beta = \gamma = 0$, $C = -1$), and universal root factorization.

## Main declarations

* `Papers.«arxiv-2404.11102».quadPoly`: general bivariate quadratic polynomial $\mathcal{A}(u, v)$.
* `Papers.«arxiv-2404.11102».companionMatrix`, `Papers.«arxiv-2404.11102».companionDet`:
  the $3 \times 3$ companion matrix and its determinant $\Delta$.
* `Papers.«arxiv-2404.11102».quadSubMatrix`, `Papers.«arxiv-2404.11102».quadDiscr`:
  the $2 \times 2$ homogeneous submatrix and its determinant $D = ab - \alpha^2$.
* `Papers.«arxiv-2404.11102».symEigenDiscr`: eigenvalue discriminant $(a - b)^2 + 4\alpha^2$.
* `Papers.«arxiv-2404.11102».csqrt`: principal complex square root $w^{1/2}$.
* `Papers.«arxiv-2404.11102».coeffD11Signed`–`Papers.«arxiv-2404.11102».coeffE12Signed`,
  `Papers.«arxiv-2404.11102».shiftT1`, `Papers.«arxiv-2404.11102».shiftT2`:
  diagonalization amplitudes and translation shifts, together with canonical `+`-branch forms,
  homogeneous coefficients $A_{ij}, B_{ij}$, and exponential ratios $R_{1j}, R_{2j}$.
* `Papers.«arxiv-2404.11102».exists_circular_coords_iff`: equivalence between
  $\mathcal{A}(f, g) = 0$ and circular parameterization $u^2 + v^2 = 1$ when
  $(a - b)^2 + 4\alpha^2 \neq 0$.
* `Papers.«arxiv-2404.11102».trig_eq_iff_exp_sum_one`,
  `Papers.«arxiv-2404.11102».deriv_trig_eq_iff_exp_sum_one`: exponential three-term sum-to-one
  rewritings of trigonometric difference and partial differential compatibility equations.
* `Papers.«arxiv-2404.11102».exists_distinct_roots_quadPoly`: universal linear-factor product
  decomposition of $\mathcal{A}(f, g) = 0$ valid without assuming $(a - b)^2 + 4\alpha^2 \neq 0$.

## Source correspondence

* Section 1 (`\mathcal{A}(f, g)` display, line 368): `quadPoly`.
* Section 2 (notations displays, lines 415–444): `companionMatrix`, `companionDet`,
  `quadSubMatrix`, `quadDiscr`, `xi1Signed`, `eta1Signed`, `eigASigned`, `eigBSigned`,
  `coeffD11Signed`–`coeffE12Signed`, `shiftT1`, `shiftT2`, `coeffK11Signed`–`coeffK14Signed`,
  `coeffA11Signed`–`coeffB12Signed`, and their canonical `+`-branch specializations.
* Section 3 (`\eqref{eq-44.2}`, `\eqref{eq-3.6}`, `\eqref{eq-3.7}`, `\eqref{eq-3.21}`,
  `\eqref{eq-3.22}`, `\eqref{eq-3.32}`, Corollaries `\ref{cor-2.1}` and `\ref{cor-2.3}`):
  `quadPoly_add_shiftT`, `exists_circular_coords_iff`, `trig_eq_iff_exp_sum_one`,
  `deriv_trig_eq_iff_exp_sum_one`, and homogeneous specialization theorems.

## Formalization notes

* In Section 2 (lines 425–427), the denominator
  $K_{12} = \sqrt{((b - a) \pm \sqrt{(a - b)^2 + 4\alpha^2})^2 + 4\alpha^2}$ of $\xi_1^{\pm}$
  and $\eta_1^{\pm}$ vanishes whenever $(a - b)^2 + 4\alpha^2 = 0$ (for example $a = 1$, $b = -1$,
  $\alpha = 1$), even though $ab \neq 0$, $\Delta \neq 0$, and $\alpha^2 \neq 0, ab$ all hold; see
  `coeffK12Signed_eq_zero_of_symEigenDiscr_eq_zero`. Orthogonal circular diagonalization requires
  `symEigenDiscr a α b ≠ 0`, whereas `exists_distinct_roots_quadPoly` holds unconditionally under
  the standing hypotheses.
-/

public section

namespace Papers.arxiv_2404_11102

open Complex

/-! ### 1. General Quadratic Polynomial, Companion Matrices, and Principal Square Root -/

/-- General bivariate quadratic polynomial
$\mathcal{A}(u, v) = a u^2 + 2\alpha u v + b v^2 + 2\beta u + 2\gamma v + C$ over $\mathbb{C}$. -/
def quadPoly (a α b β γ C u v : ℂ) : ℂ :=
  a * u ^ 2 + 2 * α * u * v + b * v ^ 2 + 2 * β * u + 2 * γ * v + C
theorem quadPoly_def (a α b β γ C u v : ℂ) :
    quadPoly a α b β γ C u v =
      a * u ^ 2 + 2 * α * u * v + b * v ^ 2 + 2 * β * u + 2 * γ * v + C := by rfl
@[simp, grind =]
theorem quadPoly_zero_zero (a α b β γ C : ℂ) : quadPoly a α b β γ C 0 0 = C := by simp [quadPoly]

/-- The $3 \times 3$ symmetric companion matrix associated with $\mathcal{A}(u, v)$. -/
def companionMatrix (a α b β γ C : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a | 0, 1 => α | 0, 2 => β
    | 1, 0 => α | 1, 1 => b | 1, 2 => γ
    | 2, 0 => β | 2, 1 => γ | 2, 2 => C
theorem companionMatrix_def (a α b β γ C : ℂ) :
    companionMatrix a α b β γ C =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => a | 0, 1 => α | 0, 2 => β
        | 1, 0 => α | 1, 1 => b | 1, 2 => γ
        | 2, 0 => β | 2, 1 => γ | 2, 2 => C := by rfl
@[simp, grind =]
theorem companionMatrix_apply (a α b β γ C : ℂ) (i j : Fin 3) :
    companionMatrix a α b β γ C i j =
      match i, j with
      | 0, 0 => a | 0, 1 => α | 0, 2 => β
      | 1, 0 => α | 1, 1 => b | 1, 2 => γ
      | 2, 0 => β | 2, 1 => γ | 2, 2 => C := by rfl

/-- Companion determinant $\Delta = abC + 2\alpha\beta\gamma - a\gamma^2 - b\beta^2 - C\alpha^2$. -/
def companionDet (a α b β γ C : ℂ) : ℂ :=
  a * b * C + 2 * α * β * γ - a * γ ^ 2 - b * β ^ 2 - C * α ^ 2
theorem companionDet_def (a α b β γ C : ℂ) :
    companionDet a α b β γ C =
      a * b * C + 2 * α * β * γ - a * γ ^ 2 - b * β ^ 2 - C * α ^ 2 := by rfl

/-- The determinant of `companionMatrix` equals `companionDet`. -/
@[simp, grind =]
theorem det_companionMatrix (a α b β γ C : ℂ) :
    (companionMatrix a α b β γ C).det = companionDet a α b β γ C := by
  rw [Matrix.det_fin_three]; simp only [companionMatrix_apply, companionDet]; ring

/-- The $2 \times 2$ leading homogeneous symmetric submatrix with entries $a, \alpha, b$. -/
def quadSubMatrix (a α b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => α | 1, 0 => α | 1, 1 => b
theorem quadSubMatrix_def (a α b : ℂ) :
    quadSubMatrix a α b =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => α | 1, 0 => α | 1, 1 => b := by rfl
@[simp, grind =]
theorem quadSubMatrix_apply (a α b : ℂ) (i j : Fin 2) :
    quadSubMatrix a α b i j =
      match i, j with | 0, 0 => a | 0, 1 => α | 1, 0 => α | 1, 1 => b := by rfl

/-- Leading quadratic determinant $D = ab - \alpha^2$. -/
def quadDiscr (a α b : ℂ) : ℂ := a * b - α ^ 2
theorem quadDiscr_def (a α b : ℂ) : quadDiscr a α b = a * b - α ^ 2 := by rfl

/-- The determinant of `quadSubMatrix` equals `quadDiscr`. -/
@[simp, grind =]
theorem det_quadSubMatrix (a α b : ℂ) :
    (quadSubMatrix a α b).det = quadDiscr a α b := by
  rw [Matrix.det_fin_two]; simp only [quadSubMatrix_apply, quadDiscr]; ring

/-- Eigenvalue discriminant $(a - b)^2 + 4\alpha^2$ of $a u^2 + 2\alpha u v + b v^2$. -/
def symEigenDiscr (a α b : ℂ) : ℂ := (a - b) ^ 2 + 4 * α ^ 2
theorem symEigenDiscr_def (a α b : ℂ) : symEigenDiscr a α b = (a - b) ^ 2 + 4 * α ^ 2 := by rfl
@[simp, grind =]
theorem symEigenDiscr_zero_mid (a b : ℂ) : symEigenDiscr a 0 b = (a - b) ^ 2 := by
  simp [symEigenDiscr]

/-- Principal complex square root $w^{1/2}$ defined via `Complex.cpow`. -/
noncomputable def csqrt (w : ℂ) : ℂ := w ^ (1 / 2 : ℂ)
theorem csqrt_def (w : ℂ) : csqrt w = w ^ (1 / 2 : ℂ) := by rfl
@[simp, grind =] theorem csqrt_zero : csqrt 0 = 0 := by rw [csqrt_def, zero_cpow]; norm_num
@[simp, grind =] theorem csqrt_one : csqrt 1 = 1 := by rw [csqrt_def, one_cpow]

/-- Squaring the principal complex square root recovers the input complex number. -/
@[simp, grind =]
theorem csqrt_sq (w : ℂ) : csqrt w ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [csqrt_def, sq, ← cpow_add _ _ hw]; norm_num

/-- The principal complex square root vanishes if and only if its argument vanishes. -/
@[simp, grind =]
theorem csqrt_eq_zero_iff {w : ℂ} : csqrt w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ csqrt_zero⟩
  have hsq : csqrt w ^ 2 = 0 := by simp [h]
  rwa [csqrt_sq] at hsq

/-- On nonnegative real inputs, `csqrt` agrees with `Real.sqrt`. -/
theorem csqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : csqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [csqrt_def, Real.sqrt_eq_rpow, ofReal_cpow hx]; push_cast; rfl

/-- Dividing a complex number by a positive real scalar commutes with `csqrt` via `Real.sqrt`. -/
theorem csqrt_div_ofReal_pos (w : ℂ) {r : ℝ} (hr : 0 < r) :
    csqrt (w / (r : ℂ)) = csqrt w / (Real.sqrt r : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  by_cases hw : w = 0
  · subst hw; simp
  · have hwr : w / (r : ℂ) ≠ 0 := div_ne_zero hw hr0
    have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
    have harg : (w / (r : ℂ)).arg = w.arg := by
      have hmul : w / (r : ℂ) = (r⁻¹ : ℝ) * w := by rw [ofReal_inv, div_eq_mul_inv, mul_comm]
      rw [hmul, arg_real_mul w hrinv]
    have hlog : Complex.log (w / (r : ℂ)) = Complex.log w + Complex.log ((r⁻¹ : ℝ) : ℂ) := by
      rw [Complex.log, Complex.log, Complex.log, harg, arg_ofReal_of_nonneg hrinv.le]
      simp only [ofReal_zero, zero_mul, add_zero]
      rw [norm_div, Complex.norm_of_nonneg hr.le, Real.log_div (norm_ne_zero_iff.mpr hw) hr.ne',
        Complex.norm_of_nonneg hrinv.le, Real.log_inv]
      push_cast; ring
    rw [csqrt_def, csqrt_def, cpow_def_of_ne_zero hwr, cpow_def_of_ne_zero hw, hlog, add_mul,
      Complex.exp_add, ← cpow_def_of_ne_zero (ofReal_ne_zero.mpr hrinv.ne')]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, ← ofReal_cpow hrinv.le, Real.inv_rpow hr.le, ← Real.sqrt_eq_rpow, ofReal_inv,
      ← div_eq_mul_inv]

/-! ### 2. Signed and Canonical (`+`-Branch) Diagonalization Coefficients -/

/-- Signed auxiliary term $K_{14}^{\varepsilon} = (b - a) + \varepsilon\sqrt{(a-b)^2+4\alpha^2}$. -/
noncomputable def coeffK14Signed (ε a α b : ℂ) : ℂ := (b - a) + ε * csqrt (symEigenDiscr a α b)
theorem coeffK14Signed_def (ε a α b : ℂ) :
    coeffK14Signed ε a α b = (b - a) + ε * csqrt (symEigenDiscr a α b) := by rfl
/-- Canonical `+`-branch auxiliary term $K_{14}$. -/
noncomputable def coeffK14 (a α b : ℂ) : ℂ := coeffK14Signed 1 a α b
theorem coeffK14_def (a α b : ℂ) : coeffK14 a α b = coeffK14Signed 1 a α b := by rfl
@[simp, grind =] theorem coeffK14Signed_one (a α b : ℂ) :
    coeffK14Signed 1 a α b = coeffK14 a α b := by rfl

/-- Signed denominator $K_{12}^{\varepsilon} = \sqrt{(K_{14}^{\varepsilon})^2 + 4\alpha^2}$. -/
noncomputable def coeffK12Signed (ε a α b : ℂ) : ℂ :=
  csqrt (coeffK14Signed ε a α b ^ 2 + 4 * α ^ 2)
theorem coeffK12Signed_def (ε a α b : ℂ) :
    coeffK12Signed ε a α b = csqrt (coeffK14Signed ε a α b ^ 2 + 4 * α ^ 2) := by rfl
/-- Canonical `+`-branch denominator $K_{12}$. -/
noncomputable def coeffK12 (a α b : ℂ) : ℂ := coeffK12Signed 1 a α b
theorem coeffK12_def (a α b : ℂ) : coeffK12 a α b = coeffK12Signed 1 a α b := by rfl
@[simp, grind =] theorem coeffK12Signed_one (a α b : ℂ) :
    coeffK12Signed 1 a α b = coeffK12 a α b := by rfl

/-- Signed factor $K_{11}^{\varepsilon} = \sqrt{(a+b)+\varepsilon\sqrt{(a-b)^2+4\alpha^2}}$. -/
noncomputable def coeffK11Signed (ε a α b : ℂ) : ℂ :=
  csqrt ((a + b) + ε * csqrt (symEigenDiscr a α b))
theorem coeffK11Signed_def (ε a α b : ℂ) :
    coeffK11Signed ε a α b = csqrt ((a + b) + ε * csqrt (symEigenDiscr a α b)) := by rfl
/-- Canonical `+`-branch factor $K_{11}$. -/
noncomputable def coeffK11 (a α b : ℂ) : ℂ := coeffK11Signed 1 a α b
theorem coeffK11_def (a α b : ℂ) : coeffK11 a α b = coeffK11Signed 1 a α b := by rfl
@[simp, grind =] theorem coeffK11Signed_one (a α b : ℂ) :
    coeffK11Signed 1 a α b = coeffK11 a α b := by rfl

/-- Signed factor $K_{13}^{\varepsilon} = \sqrt{(a+b)-\varepsilon\sqrt{(a-b)^2+4\alpha^2}}$. -/
noncomputable def coeffK13Signed (ε a α b : ℂ) : ℂ :=
  csqrt ((a + b) - ε * csqrt (symEigenDiscr a α b))
theorem coeffK13Signed_def (ε a α b : ℂ) :
    coeffK13Signed ε a α b = csqrt ((a + b) - ε * csqrt (symEigenDiscr a α b)) := by rfl
/-- Canonical `+`-branch factor $K_{13}$. -/
noncomputable def coeffK13 (a α b : ℂ) : ℂ := coeffK13Signed 1 a α b
theorem coeffK13_def (a α b : ℂ) : coeffK13 a α b = coeffK13Signed 1 a α b := by rfl
@[simp, grind =] theorem coeffK13Signed_one (a α b : ℂ) :
    coeffK13Signed 1 a α b = coeffK13 a α b := by rfl

/-- Signed orthogonal rotation entry $\xi_1^{\varepsilon} = 2\alpha / K_{12}^{\varepsilon}$. -/
noncomputable def xi1Signed (ε a α b : ℂ) : ℂ := 2 * α / coeffK12Signed ε a α b
theorem xi1Signed_def (ε a α b : ℂ) : xi1Signed ε a α b = 2 * α / coeffK12Signed ε a α b := by rfl
/-- Canonical `+`-branch orthogonal rotation entry $\xi_1$. -/
noncomputable def xi1 (a α b : ℂ) : ℂ := xi1Signed 1 a α b
theorem xi1_def (a α b : ℂ) : xi1 a α b = xi1Signed 1 a α b := by rfl
@[simp, grind =] theorem xi1Signed_one (a α b : ℂ) : xi1Signed 1 a α b = xi1 a α b := by rfl

/-- Signed orthogonal rotation entry $\eta_1^{\varepsilon} =
K_{14}^{\varepsilon} / K_{12}^{\varepsilon}$. -/
noncomputable def eta1Signed (ε a α b : ℂ) : ℂ := coeffK14Signed ε a α b / coeffK12Signed ε a α b
theorem eta1Signed_def (ε a α b : ℂ) :
    eta1Signed ε a α b = coeffK14Signed ε a α b / coeffK12Signed ε a α b := by rfl
/-- Canonical `+`-branch orthogonal rotation entry $\eta_1$. -/
noncomputable def eta1 (a α b : ℂ) : ℂ := eta1Signed 1 a α b
theorem eta1_def (a α b : ℂ) : eta1 a α b = eta1Signed 1 a α b := by rfl
@[simp, grind =] theorem eta1Signed_one (a α b : ℂ) : eta1Signed 1 a α b = eta1 a α b := by rfl

/-- Signed first eigenvalue $A^{\varepsilon} = ((a+b)+\varepsilon\sqrt{(a-b)^2+4\alpha^2})/2$. -/
noncomputable def eigASigned (ε a α b : ℂ) : ℂ := ((a + b) + ε * csqrt (symEigenDiscr a α b)) / 2
theorem eigASigned_def (ε a α b : ℂ) :
    eigASigned ε a α b = ((a + b) + ε * csqrt (symEigenDiscr a α b)) / 2 := by rfl
/-- Canonical `+`-branch first eigenvalue $A^+$. -/
noncomputable def eigA (a α b : ℂ) : ℂ := eigASigned 1 a α b
theorem eigA_def (a α b : ℂ) : eigA a α b = eigASigned 1 a α b := by rfl
@[simp, grind =] theorem eigASigned_one (a α b : ℂ) : eigASigned 1 a α b = eigA a α b := by rfl

/-- Signed second eigenvalue $B^{-\varepsilon} = ((a+b)-\varepsilon\sqrt{(a-b)^2+4\alpha^2})/2$. -/
noncomputable def eigBSigned (ε a α b : ℂ) : ℂ := ((a + b) - ε * csqrt (symEigenDiscr a α b)) / 2
theorem eigBSigned_def (ε a α b : ℂ) :
    eigBSigned ε a α b = ((a + b) - ε * csqrt (symEigenDiscr a α b)) / 2 := by rfl
/-- Canonical `+`-branch second eigenvalue $B^-$. -/
noncomputable def eigB (a α b : ℂ) : ℂ := eigBSigned 1 a α b
theorem eigB_def (a α b : ℂ) : eigB a α b = eigBSigned 1 a α b := by rfl
@[simp, grind =] theorem eigBSigned_one (a α b : ℂ) : eigBSigned 1 a α b = eigB a α b := by rfl

/-- First centering translation shift $T_1 = (\alpha\gamma - b\beta) / (ab - \alpha^2)$. -/
noncomputable def shiftT1 (a α b β γ : ℂ) : ℂ := (α * γ - b * β) / (a * b - α ^ 2)
theorem shiftT1_def (a α b β γ : ℂ) : shiftT1 a α b β γ = (α * γ - b * β) / (a * b - α ^ 2) := by
  rfl
@[simp, grind =] theorem shiftT1_zero_zero (a α b : ℂ) : shiftT1 a α b 0 0 = 0 := by simp [shiftT1]

/-- Second centering translation shift $T_2 = (\alpha\beta - a\gamma) / (ab - \alpha^2)$. -/
noncomputable def shiftT2 (a α b β γ : ℂ) : ℂ := (α * β - a * γ) / (a * b - α ^ 2)
theorem shiftT2_def (a α b β γ : ℂ) : shiftT2 a α b β γ = (α * β - a * γ) / (a * b - α ^ 2) := by
  rfl
@[simp, grind =] theorem shiftT2_zero_zero (a α b : ℂ) : shiftT2 a α b 0 0 = 0 := by simp [shiftT2]

/-- Signed circular parameterization coefficient $D_{11}^{\varepsilon}$. -/
noncomputable def coeffD11Signed (ε a α b β γ C : ℂ) : ℂ :=
  xi1Signed ε a α b / csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C))
theorem coeffD11Signed_def (ε a α b β γ C : ℂ) :
    coeffD11Signed ε a α b β γ C =
      xi1Signed ε a α b /
        csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C)) := by rfl
/-- Canonical `+`-branch circular parameterization coefficient $D_{11}$. -/
noncomputable def coeffD11 (a α b β γ C : ℂ) : ℂ := coeffD11Signed 1 a α b β γ C
theorem coeffD11_def (a α b β γ C : ℂ) :
    coeffD11 a α b β γ C = coeffD11Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem coeffD11Signed_one (a α b β γ C : ℂ) :
    coeffD11Signed 1 a α b β γ C = coeffD11 a α b β γ C := by rfl

/-- Signed circular parameterization coefficient $D_{12}^{\varepsilon}$. -/
noncomputable def coeffD12Signed (ε a α b β γ C : ℂ) : ℂ :=
  eta1Signed ε a α b / csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C))
theorem coeffD12Signed_def (ε a α b β γ C : ℂ) :
    coeffD12Signed ε a α b β γ C =
      eta1Signed ε a α b /
        csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C)) := by rfl
/-- Canonical `+`-branch circular parameterization coefficient $D_{12}$. -/
noncomputable def coeffD12 (a α b β γ C : ℂ) : ℂ := coeffD12Signed 1 a α b β γ C
theorem coeffD12_def (a α b β γ C : ℂ) :
    coeffD12 a α b β γ C = coeffD12Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem coeffD12Signed_one (a α b β γ C : ℂ) :
    coeffD12Signed 1 a α b β γ C = coeffD12 a α b β γ C := by rfl

/-- Signed circular parameterization coefficient $E_{11}^{\varepsilon}$. -/
noncomputable def coeffE11Signed (ε a α b β γ C : ℂ) : ℂ :=
  eta1Signed ε a α b / csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C))
theorem coeffE11Signed_def (ε a α b β γ C : ℂ) :
    coeffE11Signed ε a α b β γ C =
      eta1Signed ε a α b /
        csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C)) := by rfl
/-- Canonical `+`-branch circular parameterization coefficient $E_{11}$. -/
noncomputable def coeffE11 (a α b β γ C : ℂ) : ℂ := coeffE11Signed 1 a α b β γ C
theorem coeffE11_def (a α b β γ C : ℂ) :
    coeffE11 a α b β γ C = coeffE11Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem coeffE11Signed_one (a α b β γ C : ℂ) :
    coeffE11Signed 1 a α b β γ C = coeffE11 a α b β γ C := by rfl

/-- Signed circular parameterization coefficient $E_{12}^{\varepsilon}$. -/
noncomputable def coeffE12Signed (ε a α b β γ C : ℂ) : ℂ :=
  xi1Signed ε a α b / csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C))
theorem coeffE12Signed_def (ε a α b β γ C : ℂ) :
    coeffE12Signed ε a α b β γ C =
      xi1Signed ε a α b /
        csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C)) := by rfl
/-- Canonical `+`-branch circular parameterization coefficient $E_{12}$. -/
noncomputable def coeffE12 (a α b β γ C : ℂ) : ℂ := coeffE12Signed 1 a α b β γ C
theorem coeffE12_def (a α b β γ C : ℂ) :
    coeffE12 a α b β γ C = coeffE12Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem coeffE12Signed_one (a α b β γ C : ℂ) :
    coeffE12Signed 1 a α b β γ C = coeffE12 a α b β γ C := by rfl

/-- Signed homogeneous amplitude $A_{11}^{\varepsilon} =
2\sqrt{2}\alpha / (K_{11}^{\varepsilon} K_{12}^{\varepsilon})$. -/
noncomputable def coeffA11Signed (ε a α b : ℂ) : ℂ :=
  2 * (Real.sqrt 2 : ℂ) * α / (coeffK11Signed ε a α b * coeffK12Signed ε a α b)
theorem coeffA11Signed_def (ε a α b : ℂ) :
    coeffA11Signed ε a α b =
      2 * (Real.sqrt 2 : ℂ) * α / (coeffK11Signed ε a α b * coeffK12Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous amplitude $A_{11}$. -/
noncomputable def coeffA11 (a α b : ℂ) : ℂ := coeffA11Signed 1 a α b
theorem coeffA11_def (a α b : ℂ) : coeffA11 a α b = coeffA11Signed 1 a α b := by rfl
@[simp, grind =] theorem coeffA11Signed_one (a α b : ℂ) :
    coeffA11Signed 1 a α b = coeffA11 a α b := by rfl

/-- Signed homogeneous amplitude $A_{12}^{\varepsilon} =
\sqrt{2} K_{14}^{\varepsilon} / (K_{12}^{\varepsilon} K_{13}^{\varepsilon})$. -/
noncomputable def coeffA12Signed (ε a α b : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) * coeffK14Signed ε a α b / (coeffK12Signed ε a α b * coeffK13Signed ε a α b)
theorem coeffA12Signed_def (ε a α b : ℂ) :
    coeffA12Signed ε a α b =
      (Real.sqrt 2 : ℂ) * coeffK14Signed ε a α b /
        (coeffK12Signed ε a α b * coeffK13Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous amplitude $A_{12}$. -/
noncomputable def coeffA12 (a α b : ℂ) : ℂ := coeffA12Signed 1 a α b
theorem coeffA12_def (a α b : ℂ) : coeffA12 a α b = coeffA12Signed 1 a α b := by rfl
@[simp, grind =] theorem coeffA12Signed_one (a α b : ℂ) :
    coeffA12Signed 1 a α b = coeffA12 a α b := by rfl

/-- Signed homogeneous amplitude $B_{11}^{\varepsilon} =
\sqrt{2} K_{14}^{\varepsilon} / (K_{11}^{\varepsilon} K_{12}^{\varepsilon})$. -/
noncomputable def coeffB11Signed (ε a α b : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) * coeffK14Signed ε a α b / (coeffK11Signed ε a α b * coeffK12Signed ε a α b)
theorem coeffB11Signed_def (ε a α b : ℂ) :
    coeffB11Signed ε a α b =
      (Real.sqrt 2 : ℂ) * coeffK14Signed ε a α b /
        (coeffK11Signed ε a α b * coeffK12Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous amplitude $B_{11}$. -/
noncomputable def coeffB11 (a α b : ℂ) : ℂ := coeffB11Signed 1 a α b
theorem coeffB11_def (a α b : ℂ) : coeffB11 a α b = coeffB11Signed 1 a α b := by rfl
@[simp, grind =] theorem coeffB11Signed_one (a α b : ℂ) :
    coeffB11Signed 1 a α b = coeffB11 a α b := by rfl

/-- Signed homogeneous amplitude $B_{12}^{\varepsilon} =
2\sqrt{2}\alpha / (K_{12}^{\varepsilon} K_{13}^{\varepsilon})$. -/
noncomputable def coeffB12Signed (ε a α b : ℂ) : ℂ :=
  2 * (Real.sqrt 2 : ℂ) * α / (coeffK12Signed ε a α b * coeffK13Signed ε a α b)
theorem coeffB12Signed_def (ε a α b : ℂ) :
    coeffB12Signed ε a α b =
      2 * (Real.sqrt 2 : ℂ) * α / (coeffK12Signed ε a α b * coeffK13Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous amplitude $B_{12}$. -/
noncomputable def coeffB12 (a α b : ℂ) : ℂ := coeffB12Signed 1 a α b
theorem coeffB12_def (a α b : ℂ) : coeffB12 a α b = coeffB12Signed 1 a α b := by rfl
@[simp, grind =] theorem coeffB12Signed_one (a α b : ℂ) :
    coeffB12Signed 1 a α b = coeffB12 a α b := by rfl

/-- Signed difference-system ratio $R_{11}^{\varepsilon}$. -/
noncomputable def ratioR11Signed (ε a α b β γ C : ℂ) : ℂ :=
  (I * coeffD11Signed ε a α b β γ C - coeffD12Signed ε a α b β γ C) /
    (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C)
theorem ratioR11Signed_def (ε a α b β γ C : ℂ) :
    ratioR11Signed ε a α b β γ C =
      (I * coeffD11Signed ε a α b β γ C - coeffD12Signed ε a α b β γ C) /
        (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) := by rfl
/-- Canonical `+`-branch difference-system ratio $R_{11}$. -/
noncomputable def ratioR11 (a α b β γ C : ℂ) : ℂ := ratioR11Signed 1 a α b β γ C
theorem ratioR11_def (a α b β γ C : ℂ) :
    ratioR11 a α b β γ C = ratioR11Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem ratioR11Signed_one (a α b β γ C : ℂ) :
    ratioR11Signed 1 a α b β γ C = ratioR11 a α b β γ C := by rfl

/-- Signed difference-system ratio $R_{12}^{\varepsilon}$. -/
noncomputable def ratioR12Signed (ε a α b β γ C : ℂ) : ℂ :=
  (I * coeffD11Signed ε a α b β γ C + coeffD12Signed ε a α b β γ C) /
    (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C)
theorem ratioR12Signed_def (ε a α b β γ C : ℂ) :
    ratioR12Signed ε a α b β γ C =
      (I * coeffD11Signed ε a α b β γ C + coeffD12Signed ε a α b β γ C) /
        (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) := by rfl
/-- Canonical `+`-branch difference-system ratio $R_{12}$. -/
noncomputable def ratioR12 (a α b β γ C : ℂ) : ℂ := ratioR12Signed 1 a α b β γ C
theorem ratioR12_def (a α b β γ C : ℂ) :
    ratioR12 a α b β γ C = ratioR12Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem ratioR12Signed_one (a α b β γ C : ℂ) :
    ratioR12Signed 1 a α b β γ C = ratioR12 a α b β γ C := by rfl

/-- Signed difference-system ratio $R_{13}^{\varepsilon}$. -/
noncomputable def ratioR13Signed (ε a α b β γ C : ℂ) : ℂ :=
  (I * coeffE11Signed ε a α b β γ C + coeffE12Signed ε a α b β γ C) /
    (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C)
theorem ratioR13Signed_def (ε a α b β γ C : ℂ) :
    ratioR13Signed ε a α b β γ C =
      (I * coeffE11Signed ε a α b β γ C + coeffE12Signed ε a α b β γ C) /
        (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) := by rfl
/-- Canonical `+`-branch difference-system ratio $R_{13}$. -/
noncomputable def ratioR13 (a α b β γ C : ℂ) : ℂ := ratioR13Signed 1 a α b β γ C
theorem ratioR13_def (a α b β γ C : ℂ) :
    ratioR13 a α b β γ C = ratioR13Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem ratioR13Signed_one (a α b β γ C : ℂ) :
    ratioR13Signed 1 a α b β γ C = ratioR13 a α b β γ C := by rfl

/-- Signed difference-system shift ratio $R_{14}^{\varepsilon}$. -/
noncomputable def ratioR14Signed (ε a α b β γ C : ℂ) : ℂ :=
  2 * I * (shiftT2 a α b β γ - shiftT1 a α b β γ) /
    (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C)
theorem ratioR14Signed_def (ε a α b β γ C : ℂ) :
    ratioR14Signed ε a α b β γ C =
      2 * I * (shiftT2 a α b β γ - shiftT1 a α b β γ) /
        (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) := by rfl
/-- Canonical `+`-branch difference-system shift ratio $R_{14}$. -/
noncomputable def ratioR14 (a α b β γ C : ℂ) : ℂ := ratioR14Signed 1 a α b β γ C
theorem ratioR14_def (a α b β γ C : ℂ) :
    ratioR14 a α b β γ C = ratioR14Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem ratioR14Signed_one (a α b β γ C : ℂ) :
    ratioR14Signed 1 a α b β γ C = ratioR14 a α b β γ C := by rfl

/-- Signed homogeneous difference-system ratio $R_{11}^{\mathrm{hom},\varepsilon}$. -/
noncomputable def homRatioR11Signed (ε a α b : ℂ) : ℂ :=
  (I * coeffA11Signed ε a α b - coeffA12Signed ε a α b) /
    (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b)
theorem homRatioR11Signed_def (ε a α b : ℂ) :
    homRatioR11Signed ε a α b =
      (I * coeffA11Signed ε a α b - coeffA12Signed ε a α b) /
        (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous difference-system ratio $R_{11}^{\mathrm{hom}}$. -/
noncomputable def homRatioR11 (a α b : ℂ) : ℂ := homRatioR11Signed 1 a α b
theorem homRatioR11_def (a α b : ℂ) : homRatioR11 a α b = homRatioR11Signed 1 a α b := by rfl
@[simp, grind =] theorem homRatioR11Signed_one (a α b : ℂ) :
    homRatioR11Signed 1 a α b = homRatioR11 a α b := by rfl

/-- Signed homogeneous difference-system ratio $R_{12}^{\mathrm{hom},\varepsilon}$. -/
noncomputable def homRatioR12Signed (ε a α b : ℂ) : ℂ :=
  (I * coeffA11Signed ε a α b + coeffA12Signed ε a α b) /
    (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b)
theorem homRatioR12Signed_def (ε a α b : ℂ) :
    homRatioR12Signed ε a α b =
      (I * coeffA11Signed ε a α b + coeffA12Signed ε a α b) /
        (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous difference-system ratio $R_{12}^{\mathrm{hom}}$. -/
noncomputable def homRatioR12 (a α b : ℂ) : ℂ := homRatioR12Signed 1 a α b
theorem homRatioR12_def (a α b : ℂ) : homRatioR12 a α b = homRatioR12Signed 1 a α b := by rfl
@[simp, grind =] theorem homRatioR12Signed_one (a α b : ℂ) :
    homRatioR12Signed 1 a α b = homRatioR12 a α b := by rfl

/-- Signed homogeneous difference-system ratio $R_{13}^{\mathrm{hom},\varepsilon}$. -/
noncomputable def homRatioR13Signed (ε a α b : ℂ) : ℂ :=
  (I * coeffB11Signed ε a α b + coeffB12Signed ε a α b) /
    (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b)
theorem homRatioR13Signed_def (ε a α b : ℂ) :
    homRatioR13Signed ε a α b =
      (I * coeffB11Signed ε a α b + coeffB12Signed ε a α b) /
        (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous difference-system ratio $R_{13}^{\mathrm{hom}}$. -/
noncomputable def homRatioR13 (a α b : ℂ) : ℂ := homRatioR13Signed 1 a α b
theorem homRatioR13_def (a α b : ℂ) : homRatioR13 a α b = homRatioR13Signed 1 a α b := by rfl
@[simp, grind =] theorem homRatioR13Signed_one (a α b : ℂ) :
    homRatioR13Signed 1 a α b = homRatioR13 a α b := by rfl

/-- Signed differential-system ratio $R_{21}^{\varepsilon}$. -/
noncomputable def ratioR21Signed (ε a α b β γ C : ℂ) : ℂ :=
  (-coeffD11Signed ε a α b β γ C - I * coeffD12Signed ε a α b β γ C) /
    (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C)
theorem ratioR21Signed_def (ε a α b β γ C : ℂ) :
    ratioR21Signed ε a α b β γ C =
      (-coeffD11Signed ε a α b β γ C - I * coeffD12Signed ε a α b β γ C) /
        (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) := by rfl
/-- Canonical `+`-branch differential-system ratio $R_{21}$. -/
noncomputable def ratioR21 (a α b β γ C : ℂ) : ℂ := ratioR21Signed 1 a α b β γ C
theorem ratioR21_def (a α b β γ C : ℂ) :
    ratioR21 a α b β γ C = ratioR21Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem ratioR21Signed_one (a α b β γ C : ℂ) :
    ratioR21Signed 1 a α b β γ C = ratioR21 a α b β γ C := by rfl

/-- Signed differential-system ratio $R_{22}^{\varepsilon}$. -/
noncomputable def ratioR22Signed (ε a α b β γ C : ℂ) : ℂ :=
  (coeffD11Signed ε a α b β γ C - I * coeffD12Signed ε a α b β γ C) /
    (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C)
theorem ratioR22Signed_def (ε a α b β γ C : ℂ) :
    ratioR22Signed ε a α b β γ C =
      (coeffD11Signed ε a α b β γ C - I * coeffD12Signed ε a α b β γ C) /
        (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) := by rfl
/-- Canonical `+`-branch differential-system ratio $R_{22}$. -/
noncomputable def ratioR22 (a α b β γ C : ℂ) : ℂ := ratioR22Signed 1 a α b β γ C
theorem ratioR22_def (a α b β γ C : ℂ) :
    ratioR22 a α b β γ C = ratioR22Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem ratioR22Signed_one (a α b β γ C : ℂ) :
    ratioR22Signed 1 a α b β γ C = ratioR22 a α b β γ C := by rfl

/-- Signed differential-system ratio $R_{23}^{\varepsilon}$. -/
noncomputable def ratioR23Signed (ε a α b β γ C : ℂ) : ℂ :=
  (I * coeffE11Signed ε a α b β γ C + coeffE12Signed ε a α b β γ C) /
    (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C)
theorem ratioR23Signed_def (ε a α b β γ C : ℂ) :
    ratioR23Signed ε a α b β γ C =
      (I * coeffE11Signed ε a α b β γ C + coeffE12Signed ε a α b β γ C) /
        (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) := by rfl
/-- Canonical `+`-branch differential-system ratio $R_{23}$. -/
noncomputable def ratioR23 (a α b β γ C : ℂ) : ℂ := ratioR23Signed 1 a α b β γ C
theorem ratioR23_def (a α b β γ C : ℂ) :
    ratioR23 a α b β γ C = ratioR23Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem ratioR23Signed_one (a α b β γ C : ℂ) :
    ratioR23Signed 1 a α b β γ C = ratioR23 a α b β γ C := by rfl

/-- Signed differential-system shift ratio $R_{24}^{\varepsilon}$. -/
noncomputable def ratioR24Signed (ε a α b β γ C : ℂ) : ℂ :=
  2 * I * shiftT2 a α b β γ /
    (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C)
theorem ratioR24Signed_def (ε a α b β γ C : ℂ) :
    ratioR24Signed ε a α b β γ C =
      2 * I * shiftT2 a α b β γ /
        (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) := by rfl
/-- Canonical `+`-branch differential-system shift ratio $R_{24}$. -/
noncomputable def ratioR24 (a α b β γ C : ℂ) : ℂ := ratioR24Signed 1 a α b β γ C
theorem ratioR24_def (a α b β γ C : ℂ) :
    ratioR24 a α b β γ C = ratioR24Signed 1 a α b β γ C := by rfl
@[simp, grind =] theorem ratioR24Signed_one (a α b β γ C : ℂ) :
    ratioR24Signed 1 a α b β γ C = ratioR24 a α b β γ C := by rfl

/-- Signed homogeneous differential-system ratio $R_{21}^{\mathrm{hom},\varepsilon}$. -/
noncomputable def homRatioR21Signed (ε a α b : ℂ) : ℂ :=
  (-coeffA11Signed ε a α b - I * coeffA12Signed ε a α b) /
    (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b)
theorem homRatioR21Signed_def (ε a α b : ℂ) :
    homRatioR21Signed ε a α b =
      (-coeffA11Signed ε a α b - I * coeffA12Signed ε a α b) /
        (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous differential-system ratio $R_{21}^{\mathrm{hom}}$. -/
noncomputable def homRatioR21 (a α b : ℂ) : ℂ := homRatioR21Signed 1 a α b
theorem homRatioR21_def (a α b : ℂ) : homRatioR21 a α b = homRatioR21Signed 1 a α b := by rfl
@[simp, grind =] theorem homRatioR21Signed_one (a α b : ℂ) :
    homRatioR21Signed 1 a α b = homRatioR21 a α b := by rfl

/-- Signed homogeneous differential-system ratio $R_{22}^{\mathrm{hom},\varepsilon}$. -/
noncomputable def homRatioR22Signed (ε a α b : ℂ) : ℂ :=
  (coeffA11Signed ε a α b - I * coeffA12Signed ε a α b) /
    (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b)
theorem homRatioR22Signed_def (ε a α b : ℂ) :
    homRatioR22Signed ε a α b =
      (coeffA11Signed ε a α b - I * coeffA12Signed ε a α b) /
        (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous differential-system ratio $R_{22}^{\mathrm{hom}}$. -/
noncomputable def homRatioR22 (a α b : ℂ) : ℂ := homRatioR22Signed 1 a α b
theorem homRatioR22_def (a α b : ℂ) : homRatioR22 a α b = homRatioR22Signed 1 a α b := by rfl
@[simp, grind =] theorem homRatioR22Signed_one (a α b : ℂ) :
    homRatioR22Signed 1 a α b = homRatioR22 a α b := by rfl

/-- Signed homogeneous differential-system ratio $R_{23}^{\mathrm{hom},\varepsilon}$. -/
noncomputable def homRatioR23Signed (ε a α b : ℂ) : ℂ :=
  (I * coeffB11Signed ε a α b + coeffB12Signed ε a α b) /
    (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b)
theorem homRatioR23Signed_def (ε a α b : ℂ) :
    homRatioR23Signed ε a α b =
      (I * coeffB11Signed ε a α b + coeffB12Signed ε a α b) /
        (I * coeffB11Signed ε a α b - coeffB12Signed ε a α b) := by rfl
/-- Canonical `+`-branch homogeneous differential-system ratio $R_{23}^{\mathrm{hom}}$. -/
noncomputable def homRatioR23 (a α b : ℂ) : ℂ := homRatioR23Signed 1 a α b
theorem homRatioR23_def (a α b : ℂ) : homRatioR23 a α b = homRatioR23Signed 1 a α b := by rfl
@[simp, grind =] theorem homRatioR23Signed_one (a α b : ℂ) :
    homRatioR23Signed 1 a α b = homRatioR23 a α b := by rfl

/-! ### 3. Centering, Orthogonal Diagonalization, and Exponential Identities -/

/-- Translating $(F, G)$ by `(shiftT1, shiftT2)` eliminates linear terms and leaves $\Delta / D$. -/
theorem quadPoly_add_shiftT {a α b β γ C : ℂ} (hD : a * b - α ^ 2 ≠ 0) (F G : ℂ) :
    quadPoly a α b β γ C (F + shiftT1 a α b β γ) (G + shiftT2 a α b β γ) =
      a * F ^ 2 + 2 * α * F * G + b * G ^ 2 + companionDet a α b β γ C / quadDiscr a α b := by
  rw [quadPoly_def, shiftT1_def, shiftT2_def, companionDet_def, quadDiscr_def]
  field_simp [hD]; ring

/-- Factorization $(K_{14}^{\varepsilon})^2 + 4\alpha^2 =
2 \varepsilon \sqrt{(a - b)^2 + 4\alpha^2} \, K_{14}^{\varepsilon}$ for $\varepsilon^2 = 1$. -/
theorem coeffK14Signed_sq_add_four_alpha_sq {ε : ℂ} (hε : ε ^ 2 = 1) (a α b : ℂ) :
    coeffK14Signed ε a α b ^ 2 + 4 * α ^ 2 =
      2 * (ε * csqrt (symEigenDiscr a α b)) * coeffK14Signed ε a α b := by
  have hs : csqrt (symEigenDiscr a α b) ^ 2 = (a - b) ^ 2 + 4 * α ^ 2 := by
    rw [csqrt_sq, symEigenDiscr_def]
  rw [coeffK14Signed_def]; linear_combination -ε ^ 2 * hs - ((a - b) ^ 2 + 4 * α ^ 2) * hε

/-- Whenever $(a - b)^2 + 4\alpha^2 = 0$, $K_{12}^{\varepsilon} = 0$ for all $\varepsilon$. -/
theorem coeffK12Signed_eq_zero_of_symEigenDiscr_eq_zero (ε : ℂ) {a α b : ℂ}
    (hsym : symEigenDiscr a α b = 0) : coeffK12Signed ε a α b = 0 := by
  rw [coeffK12Signed_def, coeffK14Signed_def, hsym, csqrt_zero, mul_zero, add_zero,
    csqrt_eq_zero_iff]
  rw [symEigenDiscr_def] at hsym; linear_combination hsym

/-- Whenever $(a - b)^2 + 4\alpha^2 = 0$, the `+`-branch denominator $K_{12}$ vanishes. -/
theorem coeffK12_eq_zero_of_symEigenDiscr_eq_zero {a α b : ℂ} (hsym : symEigenDiscr a α b = 0) :
    coeffK12 a α b = 0 := coeffK12Signed_eq_zero_of_symEigenDiscr_eq_zero 1 hsym

/-- Under $\alpha^2 \neq 0$ and $\varepsilon^2 = 1$, $K_{14}^{\varepsilon}$ is nonzero. -/
theorem coeffK14Signed_ne_zero {ε a α b : ℂ} (hα0 : α ^ 2 ≠ 0) (hε : ε ^ 2 = 1) :
    coeffK14Signed ε a α b ≠ 0 := by
  intro h0; rw [coeffK14Signed_def] at h0
  have hs : csqrt (symEigenDiscr a α b) ^ 2 = (a - b) ^ 2 + 4 * α ^ 2 := by
    rw [csqrt_sq, symEigenDiscr_def]
  have h4 : 4 * α ^ 2 = 0 := by
    linear_combination -ε ^ 2 * hs - ((a - b) ^ 2 + 4 * α ^ 2) * hε -
      ((b - a) - ε * csqrt (symEigenDiscr a α b)) * h0
  exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hα0 h4

/-- Under $\alpha^2 \neq 0$, $(a-b)^2+4\alpha^2 \neq 0$, and $\varepsilon^2 = 1$,
$K_{12}^{\varepsilon}$ is nonzero. -/
theorem coeffK12Signed_ne_zero {ε a α b : ℂ} (hα0 : α ^ 2 ≠ 0)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) : coeffK12Signed ε a α b ≠ 0 := by
  rw [coeffK12Signed_def, ne_eq, csqrt_eq_zero_iff, ← ne_eq, coeffK14Signed_sq_add_four_alpha_sq hε]
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hε0 (csqrt_eq_zero_iff.not.mpr hsym)))
    (coeffK14Signed_ne_zero hα0 hε)

/-- Under $\alpha^2 \neq 0$ and $(a-b)^2+4\alpha^2 \neq 0$, $K_{12}$ is nonzero. -/
theorem coeffK12_ne_zero {a α b : ℂ} (hα0 : α ^ 2 ≠ 0) (hsym : symEigenDiscr a α b ≠ 0) :
    coeffK12 a α b ≠ 0 := coeffK12Signed_ne_zero hα0 hsym (by norm_num)

/-- Product of the signed eigenvalues equals $D = ab - \alpha^2$. -/
theorem eigASigned_mul_eigBSigned {ε : ℂ} (hε : ε ^ 2 = 1) (a α b : ℂ) :
    eigASigned ε a α b * eigBSigned ε a α b = quadDiscr a α b := by
  have hs : csqrt (symEigenDiscr a α b) ^ 2 = (a - b) ^ 2 + 4 * α ^ 2 := by
    rw [csqrt_sq, symEigenDiscr_def]
  rw [eigASigned_def, eigBSigned_def, quadDiscr_def]
  linear_combination (-ε ^ 2 / 4) * hs - ((a - b) ^ 2 + 4 * α ^ 2) / 4 * hε

/-- Product of the canonical `+`-branch eigenvalues equals $D = ab - \alpha^2$. -/
theorem eigA_mul_eigB (a α b : ℂ) : eigA a α b * eigB a α b = quadDiscr a α b :=
  eigASigned_mul_eigBSigned (by norm_num) a α b

/-- Under $\alpha^2 \neq ab$ and $\varepsilon^2 = 1$, $A^{\varepsilon}$ is nonzero. -/
theorem eigASigned_ne_zero {ε a α b : ℂ} (hαab : α ^ 2 ≠ a * b) (hε : ε ^ 2 = 1) :
    eigASigned ε a α b ≠ 0 := fun h0 ↦ by
  have hmul := eigASigned_mul_eigBSigned hε a α b
  rw [h0, zero_mul, quadDiscr_def] at hmul; exact hαab (sub_eq_zero.mp hmul.symm).symm

/-- Under $\alpha^2 \neq ab$ and $\varepsilon^2 = 1$, $B^{-\varepsilon}$ is nonzero. -/
theorem eigBSigned_ne_zero {ε a α b : ℂ} (hαab : α ^ 2 ≠ a * b) (hε : ε ^ 2 = 1) :
    eigBSigned ε a α b ≠ 0 := fun h0 ↦ by
  have hmul := eigASigned_mul_eigBSigned hε a α b
  rw [h0, mul_zero, quadDiscr_def] at hmul; exact hαab (sub_eq_zero.mp hmul.symm).symm

/-- Unit-norm orthogonality $(\xi_1^{\varepsilon})^2 + (\eta_1^{\varepsilon})^2 = 1$. -/
theorem xi1Signed_sq_add_eta1Signed_sq {ε a α b : ℂ} (hα0 : α ^ 2 ≠ 0)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    xi1Signed ε a α b ^ 2 + eta1Signed ε a α b ^ 2 = 1 := by
  have hK12 := coeffK12Signed_ne_zero hα0 hsym hε
  have hK12sq : coeffK12Signed ε a α b ^ 2 = coeffK14Signed ε a α b ^ 2 + 4 * α ^ 2 := by
    rw [coeffK12Signed_def, csqrt_sq]
  rw [xi1Signed_def, eta1Signed_def]
  have hdiv : (2 * α / coeffK12Signed ε a α b) ^ 2 +
      (coeffK14Signed ε a α b / coeffK12Signed ε a α b) ^ 2 =
      (coeffK14Signed ε a α b ^ 2 + 4 * α ^ 2) / coeffK12Signed ε a α b ^ 2 := by ring
  rw [hdiv, ← hK12sq, div_self (pow_ne_zero 2 hK12)]

/-- Unit-norm orthogonality $\xi_1^2 + \eta_1^2 = 1$ on the canonical `+`-branch. -/
theorem xi1_sq_add_eta1_sq {a α b : ℂ} (hα0 : α ^ 2 ≠ 0) (hsym : symEigenDiscr a α b ≠ 0) :
    xi1 a α b ^ 2 + eta1 a α b ^ 2 = 1 :=
  xi1Signed_sq_add_eta1Signed_sq hα0 hsym (by norm_num)

private lemma eigenvec_identities {ε a α b : ℂ} (hα0 : α ^ 2 ≠ 0)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    (a * xi1Signed ε a α b + α * eta1Signed ε a α b = eigASigned ε a α b * xi1Signed ε a α b) ∧
    (α * xi1Signed ε a α b + b * eta1Signed ε a α b = eigASigned ε a α b * eta1Signed ε a α b) ∧
    (-a * eta1Signed ε a α b + α * xi1Signed ε a α b = -eigBSigned ε a α b * eta1Signed ε a α b) ∧
    (-α * eta1Signed ε a α b + b * xi1Signed ε a α b = eigBSigned ε a α b * xi1Signed ε a α b) := by
  have hK12 := coeffK12Signed_ne_zero hα0 hsym hε
  have hs : csqrt (symEigenDiscr a α b) ^ 2 = (a - b) ^ 2 + 4 * α ^ 2 := by
    rw [csqrt_sq, symEigenDiscr_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [xi1Signed_def, eta1Signed_def, coeffK14Signed_def, eigASigned_def]
    field_simp [hK12]; ring
  · simp only [xi1Signed_def, eta1Signed_def, coeffK14Signed_def, eigASigned_def]
    have hnum : α * (2 * α) + b * (b - a + ε * csqrt (symEigenDiscr a α b)) =
        (a + b + ε * csqrt (symEigenDiscr a α b)) / 2 *
          (b - a + ε * csqrt (symEigenDiscr a α b)) := by
      linear_combination (-ε ^ 2 / 2) * hs - ((a - b) ^ 2 + 4 * α ^ 2) / 2 * hε
    calc α * (2 * α / coeffK12Signed ε a α b) +
          b * ((b - a + ε * csqrt (symEigenDiscr a α b)) / coeffK12Signed ε a α b)
        = (α * (2 * α) + b * (b - a + ε * csqrt (symEigenDiscr a α b))) /
            coeffK12Signed ε a α b := by ring
      _ = (a + b + ε * csqrt (symEigenDiscr a α b)) / 2 *
            ((b - a + ε * csqrt (symEigenDiscr a α b)) / coeffK12Signed ε a α b) := by
          rw [hnum, mul_div_assoc]
  · simp only [xi1Signed_def, eta1Signed_def, coeffK14Signed_def, eigBSigned_def]
    have hnum : -a * (b - a + ε * csqrt (symEigenDiscr a α b)) + α * (2 * α) =
        -((a + b - ε * csqrt (symEigenDiscr a α b)) / 2) *
          (b - a + ε * csqrt (symEigenDiscr a α b)) := by
      linear_combination (-ε ^ 2 / 2) * hs - ((a - b) ^ 2 + 4 * α ^ 2) / 2 * hε
    calc -a * ((b - a + ε * csqrt (symEigenDiscr a α b)) / coeffK12Signed ε a α b) +
          α * (2 * α / coeffK12Signed ε a α b)
        = (-a * (b - a + ε * csqrt (symEigenDiscr a α b)) + α * (2 * α)) /
            coeffK12Signed ε a α b := by ring
      _ = -((a + b - ε * csqrt (symEigenDiscr a α b)) / 2) *
            ((b - a + ε * csqrt (symEigenDiscr a α b)) / coeffK12Signed ε a α b) := by
          rw [hnum, mul_div_assoc]
  · simp only [xi1Signed_def, eta1Signed_def, coeffK14Signed_def, eigBSigned_def]
    field_simp [hK12]; ring

/-- First explicit inverse linear circular coordinate $u$ associated with $(f, g)$. -/
noncomputable def circularCoordUSigned (ε a α b β γ C f g : ℂ) : ℂ :=
  csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C)) *
    (xi1Signed ε a α b * (f - shiftT1 a α b β γ) + eta1Signed ε a α b * (g - shiftT2 a α b β γ))
theorem circularCoordUSigned_def (ε a α b β γ C f g : ℂ) :
    circularCoordUSigned ε a α b β γ C f g =
      csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C)) *
        (xi1Signed ε a α b * (f - shiftT1 a α b β γ) +
          eta1Signed ε a α b * (g - shiftT2 a α b β γ)) := by rfl
/-- Canonical `+`-branch first inverse linear circular coordinate $u$. -/
noncomputable def circularCoordU (a α b β γ C f g : ℂ) : ℂ :=
  circularCoordUSigned 1 a α b β γ C f g
theorem circularCoordU_def (a α b β γ C f g : ℂ) :
    circularCoordU a α b β γ C f g = circularCoordUSigned 1 a α b β γ C f g := by rfl
@[simp, grind =] theorem circularCoordUSigned_one (a α b β γ C f g : ℂ) :
    circularCoordUSigned 1 a α b β γ C f g = circularCoordU a α b β γ C f g := by rfl

/-- Second explicit inverse linear circular coordinate $v$ associated with $(f, g)$. -/
noncomputable def circularCoordVSigned (ε a α b β γ C f g : ℂ) : ℂ :=
  csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C)) *
    (-eta1Signed ε a α b * (f - shiftT1 a α b β γ) + xi1Signed ε a α b * (g - shiftT2 a α b β γ))
theorem circularCoordVSigned_def (ε a α b β γ C f g : ℂ) :
    circularCoordVSigned ε a α b β γ C f g =
      csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C)) *
        (-eta1Signed ε a α b * (f - shiftT1 a α b β γ) +
          xi1Signed ε a α b * (g - shiftT2 a α b β γ)) := by rfl
/-- Canonical `+`-branch second inverse linear circular coordinate $v$. -/
noncomputable def circularCoordV (a α b β γ C f g : ℂ) : ℂ :=
  circularCoordVSigned 1 a α b β γ C f g
theorem circularCoordV_def (a α b β γ C f g : ℂ) :
    circularCoordV a α b β γ C f g = circularCoordVSigned 1 a α b β γ C f g := by rfl
@[simp, grind =] theorem circularCoordVSigned_one (a α b β γ C f g : ℂ) :
    circularCoordVSigned 1 a α b β γ C f g = circularCoordV a α b β γ C f g := by rfl

/-- Explicit linear circular-coordinate inversion and quadratic identity reducing
$\mathcal{A}(f, g) = 0$ to $u^2 + v^2 = 1$. -/
theorem circular_coords_specSigned {ε a α b β γ C : ℂ} (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    (f g : ℂ) :
    let u := circularCoordUSigned ε a α b β γ C f g
    let v := circularCoordVSigned ε a α b β γ C f g
    f = coeffD11Signed ε a α b β γ C * u - coeffD12Signed ε a α b β γ C * v + shiftT1 a α b β γ ∧
    g = coeffE11Signed ε a α b β γ C * u + coeffE12Signed ε a α b β γ C * v + shiftT2 a α b β γ ∧
    (quadPoly a α b β γ C f g = 0 ↔ u ^ 2 + v ^ 2 = 1) := by
  have hDsub : a * b - α ^ 2 ≠ 0 := sub_ne_zero.mpr hαab.symm
  have hD : quadDiscr a α b ≠ 0 := by rwa [quadDiscr_def]
  have hA := eigASigned_ne_zero hαab hε
  have hB := eigBSigned_ne_zero hαab hε
  set qA := csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C))
  set qB := csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C))
  have hqA : qA ≠ 0 :=
    csqrt_eq_zero_iff.not.mpr (div_ne_zero (mul_ne_zero hD hA) (neg_ne_zero.mpr hΔ))
  have hqB : qB ≠ 0 :=
    csqrt_eq_zero_iff.not.mpr (div_ne_zero (mul_ne_zero hD hB) (neg_ne_zero.mpr hΔ))
  have hcA (x y : ℂ) : x / qA * (qA * y) = x * y := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hqA]
  have hcB (x y : ℂ) : x / qB * (qB * y) = x * y := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hqB]
  have horth := xi1Signed_sq_add_eta1Signed_sq hα0 hsym hε
  obtain ⟨he1, he2, he3, he4⟩ := eigenvec_identities hα0 hsym hε
  dsimp only
  have hf : f = coeffD11Signed ε a α b β γ C * circularCoordUSigned ε a α b β γ C f g -
      coeffD12Signed ε a α b β γ C * circularCoordVSigned ε a α b β γ C f g +
      shiftT1 a α b β γ := by
    rw [coeffD11Signed_def, coeffD12Signed_def, circularCoordUSigned_def, circularCoordVSigned_def,
      hcA, hcB]
    linear_combination -(f - shiftT1 a α b β γ) * horth
  have hg : g = coeffE11Signed ε a α b β γ C * circularCoordUSigned ε a α b β γ C f g +
      coeffE12Signed ε a α b β γ C * circularCoordVSigned ε a α b β γ C f g +
      shiftT2 a α b β γ := by
    rw [coeffE11Signed_def, coeffE12Signed_def, circularCoordUSigned_def, circularCoordVSigned_def,
      hcA, hcB]
    linear_combination -(g - shiftT2 a α b β γ) * horth
  refine ⟨hf, hg, ?_⟩
  set u := circularCoordUSigned ε a α b β γ C f g
  set v := circularCoordVSigned ε a α b β γ C f g
  set U := u / qA; set V := v / qB
  have hF : f = (U * xi1Signed ε a α b - V * eta1Signed ε a α b) + shiftT1 a α b β γ := by
    rw [hf, coeffD11Signed_def, coeffD12Signed_def]; ring
  have hG : g = (U * eta1Signed ε a α b + V * xi1Signed ε a α b) + shiftT2 a α b β γ := by
    rw [hg, coeffE11Signed_def, coeffE12Signed_def]; ring
  have hdiag : a * (U * xi1Signed ε a α b - V * eta1Signed ε a α b) ^ 2 +
      2 * α * (U * xi1Signed ε a α b - V * eta1Signed ε a α b) *
        (U * eta1Signed ε a α b + V * xi1Signed ε a α b) +
      b * (U * eta1Signed ε a α b + V * xi1Signed ε a α b) ^ 2 =
      eigASigned ε a α b * U ^ 2 + eigBSigned ε a α b * V ^ 2 := by
    linear_combination (U * (U * xi1Signed ε a α b - V * eta1Signed ε a α b)) * he1 +
      (U * (U * eta1Signed ε a α b + V * xi1Signed ε a α b)) * he2 +
      (V * (U * xi1Signed ε a α b - V * eta1Signed ε a α b)) * he3 +
      (V * (U * eta1Signed ε a α b + V * xi1Signed ε a α b)) * he4 +
      (eigASigned ε a α b * U ^ 2 + eigBSigned ε a α b * V ^ 2) * horth
  have hpoly : quadPoly a α b β γ C f g =
      (-companionDet a α b β γ C / quadDiscr a α b) * (u ^ 2 + v ^ 2 - 1) := by
    conv_lhs => rw [hF, hG]
    rw [quadPoly_add_shiftT hDsub, hdiag]; dsimp [U, V]
    rw [div_pow, div_pow, csqrt_sq, csqrt_sq]; field_simp [hD, hA, hB, hΔ]; ring
  rw [hpoly, mul_eq_zero, sub_eq_zero]; simp [div_ne_zero (neg_ne_zero.mpr hΔ) hD]

/-- Canonical `+`-branch explicit linear circular-coordinate inversion and quadratic identity. -/
theorem circular_coords_spec {a α b β γ C : ℂ} (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (f g : ℂ) :
    let u := circularCoordU a α b β γ C f g
    let v := circularCoordV a α b β γ C f g
    f = coeffD11 a α b β γ C * u - coeffD12 a α b β γ C * v + shiftT1 a α b β γ ∧
    g = coeffE11 a α b β γ C * u + coeffE12 a α b β γ C * v + shiftT2 a α b β γ ∧
    (quadPoly a α b β γ C f g = 0 ↔ u ^ 2 + v ^ 2 = 1) :=
  circular_coords_specSigned hΔ hα0 hαab hsym (by norm_num) f g

/-- Forward and converse circular-coordinate characterization of $\mathcal{A}(f, g) = 0$. -/
theorem exists_circular_coords_iff {ε a α b β γ C : ℂ} (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    (f g : ℂ) :
    quadPoly a α b β γ C f g = 0 ↔
      ∃ u v : ℂ, u ^ 2 + v ^ 2 = 1 ∧
        f = coeffD11Signed ε a α b β γ C * u - coeffD12Signed ε a α b β γ C * v +
          shiftT1 a α b β γ ∧
        g = coeffE11Signed ε a α b β γ C * u + coeffE12Signed ε a α b β γ C * v +
          shiftT2 a α b β γ := by
  obtain ⟨hf0, hg0, hiff0⟩ := circular_coords_specSigned hΔ hα0 hαab hsym hε f g
  refine ⟨fun h ↦ ⟨_, _, hiff0.mp h, hf0, hg0⟩, ?_⟩
  rintro ⟨u, v, huv, rfl, rfl⟩
  have hD : quadDiscr a α b ≠ 0 := by rw [quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  set qA := csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C))
  set qB := csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C))
  have hqA : qA ≠ 0 := csqrt_eq_zero_iff.not.mpr
    (div_ne_zero (mul_ne_zero hD (eigASigned_ne_zero hαab hε)) (neg_ne_zero.mpr hΔ))
  have hqB : qB ≠ 0 := csqrt_eq_zero_iff.not.mpr
    (div_ne_zero (mul_ne_zero hD (eigBSigned_ne_zero hαab hε)) (neg_ne_zero.mpr hΔ))
  have horth := xi1Signed_sq_add_eta1Signed_sq hα0 hsym hε
  set f' := coeffD11Signed ε a α b β γ C * u - coeffD12Signed ε a α b β γ C * v + shiftT1 a α b β γ
  set g' := coeffE11Signed ε a α b β γ C * u + coeffE12Signed ε a α b β γ C * v + shiftT2 a α b β γ
  have hu : circularCoordUSigned ε a α b β γ C f' g' = u := by
    dsimp [f', g']; rw [circularCoordUSigned_def, coeffD11Signed_def, coeffD12Signed_def,
      coeffE11Signed_def, coeffE12Signed_def]
    have h1 : xi1Signed ε a α b * (xi1Signed ε a α b / qA * u - eta1Signed ε a α b / qB * v +
          shiftT1 a α b β γ - shiftT1 a α b β γ) +
        eta1Signed ε a α b * (eta1Signed ε a α b / qA * u + xi1Signed ε a α b / qB * v +
          shiftT2 a α b β γ - shiftT2 a α b β γ) =
        (xi1Signed ε a α b ^ 2 + eta1Signed ε a α b ^ 2) * (u / qA) := by ring
    rw [h1, horth, one_mul, mul_div_cancel₀ _ hqA]
  have hv : circularCoordVSigned ε a α b β γ C f' g' = v := by
    dsimp [f', g']; rw [circularCoordVSigned_def, coeffD11Signed_def, coeffD12Signed_def,
      coeffE11Signed_def, coeffE12Signed_def]
    have h1 : -eta1Signed ε a α b * (xi1Signed ε a α b / qA * u - eta1Signed ε a α b / qB * v +
          shiftT1 a α b β γ - shiftT1 a α b β γ) +
        xi1Signed ε a α b * (eta1Signed ε a α b / qA * u + xi1Signed ε a α b / qB * v +
          shiftT2 a α b β γ - shiftT2 a α b β γ) =
        (xi1Signed ε a α b ^ 2 + eta1Signed ε a α b ^ 2) * (v / qB) := by ring
    rw [h1, horth, one_mul, mul_div_cancel₀ _ hqB]
  exact (circular_coords_specSigned hΔ hα0 hαab hsym hε f' g').2.2.mpr (by rw [hu, hv]; exact huv)

/-- Canonical `+`-branch circular-coordinate characterization of $\mathcal{A}(f, g) = 0$. -/
theorem quadPoly_eq_zero_iff_exists_circular_coords {a α b β γ C : ℂ}
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (f g : ℂ) :
    quadPoly a α b β γ C f g = 0 ↔
      ∃ u v : ℂ, u ^ 2 + v ^ 2 = 1 ∧
        f = coeffD11 a α b β γ C * u - coeffD12 a α b β γ C * v + shiftT1 a α b β γ ∧
        g = coeffE11 a α b β γ C * u + coeffE12 a α b β γ C * v + shiftT2 a α b β γ :=
  exists_circular_coords_iff hΔ hα0 hαab hsym (by norm_num) f g

private lemma quad_inv_comb {ε a α b β γ C : ℂ} (hΔ : companionDet a α b β γ C ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hε : ε ^ 2 = 1) (x y : ℂ) :
    x / csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C)) ^ 2 +
      y / csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C)) ^ 2 =
      -companionDet a α b β γ C * (x * eigBSigned ε a α b + y * eigASigned ε a α b) /
        quadDiscr a α b ^ 2 := by
  have hD : quadDiscr a α b ≠ 0 := by rw [quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  have hA := eigASigned_ne_zero hαab hε
  have hB := eigBSigned_ne_zero hαab hε
  rw [csqrt_sq, csqrt_sq]
  have hcomb : x / (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C)) +
      y / (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C)) =
      -companionDet a α b β γ C * (x * eigBSigned ε a α b + y * eigASigned ε a α b) /
        (quadDiscr a α b * (eigASigned ε a α b * eigBSigned ε a α b)) := by
    field_simp [hD, hA, hB, hΔ]; ring
  rw [hcomb, eigASigned_mul_eigBSigned hε, sq]

/-- Quadratic-inverse identity $(D_{11}^{\varepsilon})^2 + (D_{12}^{\varepsilon})^2 =
-\Delta b / D^2$. -/
theorem coeffD11Signed_sq_add_coeffD12Signed_sq {ε a α b β γ C : ℂ}
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    coeffD11Signed ε a α b β γ C ^ 2 + coeffD12Signed ε a α b β γ C ^ 2 =
      -companionDet a α b β γ C * b / quadDiscr a α b ^ 2 := by
  obtain ⟨_, he2, _, he4⟩ := eigenvec_identities hα0 hsym hε
  have hb : xi1Signed ε a α b ^ 2 * eigBSigned ε a α b +
      eta1Signed ε a α b ^ 2 * eigASigned ε a α b = b := by
    linear_combination -eta1Signed ε a α b * he2 - xi1Signed ε a α b * he4 +
      b * xi1Signed_sq_add_eta1Signed_sq hα0 hsym hε
  rw [coeffD11Signed_def, coeffD12Signed_def, div_pow, div_pow, quad_inv_comb hΔ hαab hε, hb]

/-- Quadratic-inverse identity $(E_{11}^{\varepsilon})^2 + (E_{12}^{\varepsilon})^2 =
-\Delta a / D^2$. -/
theorem coeffE11Signed_sq_add_coeffE12Signed_sq {ε a α b β γ C : ℂ}
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    coeffE11Signed ε a α b β γ C ^ 2 + coeffE12Signed ε a α b β γ C ^ 2 =
      -companionDet a α b β γ C * a / quadDiscr a α b ^ 2 := by
  obtain ⟨he1, _, he3, _⟩ := eigenvec_identities hα0 hsym hε
  have ha : eta1Signed ε a α b ^ 2 * eigBSigned ε a α b +
      xi1Signed ε a α b ^ 2 * eigASigned ε a α b = a := by
    linear_combination -xi1Signed ε a α b * he1 + eta1Signed ε a α b * he3 +
      a * xi1Signed_sq_add_eta1Signed_sq hα0 hsym hε
  rw [coeffE11Signed_def, coeffE12Signed_def, div_pow, div_pow, quad_inv_comb hΔ hαab hε, ha]

/-- Off-diagonal quadratic-inverse identity
$D_{11}^{\varepsilon} E_{11}^{\varepsilon} - D_{12}^{\varepsilon} E_{12}^{\varepsilon} =
\Delta \alpha / D^2$. -/
theorem coeffD11Signed_mul_coeffE11Signed_sub {ε a α b β γ C : ℂ}
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    coeffD11Signed ε a α b β γ C * coeffE11Signed ε a α b β γ C -
        coeffD12Signed ε a α b β γ C * coeffE12Signed ε a α b β γ C =
      companionDet a α b β γ C * α / quadDiscr a α b ^ 2 := by
  obtain ⟨he1, _, he3, _⟩ := eigenvec_identities hα0 hsym hε
  have hα : xi1Signed ε a α b * eta1Signed ε a α b * eigBSigned ε a α b +
      -(eta1Signed ε a α b * xi1Signed ε a α b) * eigASigned ε a α b = -α := by
    linear_combination eta1Signed ε a α b * he1 + xi1Signed ε a α b * he3 -
      α * xi1Signed_sq_add_eta1Signed_sq hα0 hsym hε
  rw [coeffD11Signed_def, coeffE11Signed_def, coeffD12Signed_def, coeffE12Signed_def,
    div_mul_div_comm, div_mul_div_comm, ← sq, ← sq, sub_eq_add_neg, ← neg_div,
    quad_inv_comb hΔ hαab hε, hα]
  ring

private lemma prod_I_coeffE_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) *
      (I * coeffE11Signed ε a α b β γ C + coeffE12Signed ε a α b β γ C) ≠ 0 := by
  have hprod : (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) *
      (I * coeffE11Signed ε a α b β γ C + coeffE12Signed ε a α b β γ C) =
      companionDet a α b β γ C * a / quadDiscr a α b ^ 2 := by
    linear_combination coeffE11Signed ε a α b β γ C ^ 2 * I_sq -
      coeffE11Signed_sq_add_coeffE12Signed_sq hΔ hα0 hαab hsym hε
  rw [hprod]
  have hD : quadDiscr a α b ≠ 0 := by rw [quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  exact div_ne_zero (mul_ne_zero hΔ (left_ne_zero_of_mul hab)) (pow_ne_zero 2 hD)

private lemma prod_I_coeffD_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    (I * coeffD11Signed ε a α b β γ C - coeffD12Signed ε a α b β γ C) *
      (I * coeffD11Signed ε a α b β γ C + coeffD12Signed ε a α b β γ C) ≠ 0 := by
  have hprod : (I * coeffD11Signed ε a α b β γ C - coeffD12Signed ε a α b β γ C) *
      (I * coeffD11Signed ε a α b β γ C + coeffD12Signed ε a α b β γ C) =
      companionDet a α b β γ C * b / quadDiscr a α b ^ 2 := by
    linear_combination coeffD11Signed ε a α b β γ C ^ 2 * I_sq -
      coeffD11Signed_sq_add_coeffD12Signed_sq hΔ hα0 hαab hsym hε
  rw [hprod]
  have hD : quadDiscr a α b ≠ 0 := by rw [quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  exact div_ne_zero (mul_ne_zero hΔ (right_ne_zero_of_mul hab)) (pow_ne_zero 2 hD)

/-- Nonvanishing of $i E_{11}^{\varepsilon} - E_{12}^{\varepsilon}$. -/
theorem I_mul_coeffE11Signed_sub_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C ≠ 0 :=
  left_ne_zero_of_mul (prod_I_coeffE_ne_zero hab hΔ hα0 hαab hsym hε)

/-- Nonvanishing of $i E_{11}^{\varepsilon} + E_{12}^{\varepsilon}$. -/
theorem I_mul_coeffE11Signed_add_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    I * coeffE11Signed ε a α b β γ C + coeffE12Signed ε a α b β γ C ≠ 0 :=
  right_ne_zero_of_mul (prod_I_coeffE_ne_zero hab hΔ hα0 hαab hsym hε)

/-- Nonvanishing of $i D_{11}^{\varepsilon} - D_{12}^{\varepsilon}$. -/
theorem I_mul_coeffD11Signed_sub_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    I * coeffD11Signed ε a α b β γ C - coeffD12Signed ε a α b β γ C ≠ 0 :=
  left_ne_zero_of_mul (prod_I_coeffD_ne_zero hab hΔ hα0 hαab hsym hε)

/-- Nonvanishing of $i D_{11}^{\varepsilon} + D_{12}^{\varepsilon}$. -/
theorem I_mul_coeffD11Signed_add_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    I * coeffD11Signed ε a α b β γ C + coeffD12Signed ε a α b β γ C ≠ 0 :=
  right_ne_zero_of_mul (prod_I_coeffD_ne_zero hab hΔ hα0 hαab hsym hε)

/-- Nonvanishing of $-D_{11}^{\varepsilon} - i D_{12}^{\varepsilon}$. -/
theorem neg_coeffD11Signed_sub_I_mul_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    -coeffD11Signed ε a α b β γ C - I * coeffD12Signed ε a α b β γ C ≠ 0 := fun h0 ↦
  I_mul_coeffD11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε
    (by linear_combination -I * h0 - coeffD12Signed ε a α b β γ C * I_sq)

/-- Nonvanishing of $D_{11}^{\varepsilon} - i D_{12}^{\varepsilon}$. -/
theorem coeffD11Signed_sub_I_mul_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    coeffD11Signed ε a α b β γ C - I * coeffD12Signed ε a α b β γ C ≠ 0 := fun h0 ↦
  I_mul_coeffD11Signed_add_ne_zero hab hΔ hα0 hαab hsym hε
    (by linear_combination I * h0 + coeffD12Signed ε a α b β γ C * I_sq)

/-- Nonvanishing of $R_{11}^{\varepsilon}$. -/
theorem ratioR11Signed_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR11Signed ε a α b β γ C ≠ 0 :=
  div_ne_zero (I_mul_coeffD11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε)
    (I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε)

/-- Nonvanishing of $R_{12}^{\varepsilon}$. -/
theorem ratioR12Signed_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR12Signed ε a α b β γ C ≠ 0 :=
  div_ne_zero (I_mul_coeffD11Signed_add_ne_zero hab hΔ hα0 hαab hsym hε)
    (I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε)

/-- Nonvanishing of $R_{13}^{\varepsilon}$. -/
theorem ratioR13Signed_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR13Signed ε a α b β γ C ≠ 0 :=
  div_ne_zero (I_mul_coeffE11Signed_add_ne_zero hab hΔ hα0 hαab hsym hε)
    (I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε)

/-- Nonvanishing of $R_{21}^{\varepsilon}$. -/
theorem ratioR21Signed_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR21Signed ε a α b β γ C ≠ 0 :=
  div_ne_zero (neg_coeffD11Signed_sub_I_mul_ne_zero hab hΔ hα0 hαab hsym hε)
    (I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε)

/-- Nonvanishing of $R_{22}^{\varepsilon}$. -/
theorem ratioR22Signed_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR22Signed ε a α b β γ C ≠ 0 :=
  div_ne_zero (coeffD11Signed_sub_I_mul_ne_zero hab hΔ hα0 hαab hsym hε)
    (I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε)

/-- Nonvanishing of $R_{23}^{\varepsilon}$. -/
theorem ratioR23Signed_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR23Signed ε a α b β γ C ≠ 0 :=
  ratioR13Signed_ne_zero hab hΔ hα0 hαab hsym hε

/-- Difference-system ratio quotient identity $R_{11}^{\varepsilon} R_{12}^{\varepsilon} /
R_{13}^{\varepsilon} = b / a$. -/
theorem ratioR11Signed_mul_ratioR12Signed_div_ratioR13Signed {ε a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR11Signed ε a α b β γ C * ratioR12Signed ε a α b β γ C /
      ratioR13Signed ε a α b β γ C = b / a := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hD : quadDiscr a α b ≠ 0 := by rw [quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  have hEm := I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε
  have hEp := I_mul_coeffE11Signed_add_ne_zero hab hΔ hα0 hαab hsym hε
  set D11 := coeffD11Signed ε a α b β γ C; set D12 := coeffD12Signed ε a α b β γ C
  set E11 := coeffE11Signed ε a α b β γ C; set E12 := coeffE12Signed ε a α b β γ C
  have hnum : (I * D11 - D12) * (I * D11 + D12) =
      companionDet a α b β γ C * b / quadDiscr a α b ^ 2 := by
    linear_combination D11 ^ 2 * I_sq - coeffD11Signed_sq_add_coeffD12Signed_sq hΔ hα0 hαab hsym hε
  have hden : (I * E11 - E12) * (I * E11 + E12) =
      companionDet a α b β γ C * a / quadDiscr a α b ^ 2 := by
    linear_combination E11 ^ 2 * I_sq - coeffE11Signed_sq_add_coeffE12Signed_sq hΔ hα0 hαab hsym hε
  rw [ratioR11Signed_def, ratioR12Signed_def, ratioR13Signed_def]
  have hsimp : (I * D11 - D12) / (I * E11 - E12) * ((I * D11 + D12) / (I * E11 - E12)) /
      ((I * E11 + E12) / (I * E11 - E12)) =
      ((I * D11 - D12) * (I * D11 + D12)) / ((I * E11 - E12) * (I * E11 + E12)) := by
    field_simp [hEm, hEp]
  rw [hsimp, hnum, hden]; field_simp [ha, hΔ, hD]

/-- Canonical `+`-branch ratio quotient identity $R_{11} R_{12} / R_{13} = b / a$. -/
theorem ratioR11_mul_ratioR12_div_ratioR13 {a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) :
    ratioR11 a α b β γ C * ratioR12 a α b β γ C / ratioR13 a α b β γ C = b / a :=
  ratioR11Signed_mul_ratioR12Signed_div_ratioR13Signed hab hΔ hα0 hαab hsym (by norm_num)

/-- Equivalence $R_{11}^{\varepsilon} R_{12}^{\varepsilon} = R_{13}^{\varepsilon} \iff a = b$. -/
theorem ratioR11Signed_mul_ratioR12Signed_eq_ratioR13Signed_iff {ε a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR11Signed ε a α b β γ C * ratioR12Signed ε a α b β γ C =
      ratioR13Signed ε a α b β γ C ↔ a = b := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hR13 := ratioR13Signed_ne_zero hab hΔ hα0 hαab hsym hε
  rw [← div_eq_one_iff_eq hR13,
    ratioR11Signed_mul_ratioR12Signed_div_ratioR13Signed hab hΔ hα0 hαab hsym hε,
    div_eq_one_iff_eq ha, eq_comm]

/-- Canonical `+`-branch equivalence $R_{11} R_{12} = R_{13} \iff a = b$. -/
theorem ratioR11_mul_ratioR12_eq_ratioR13_iff {a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) :
    ratioR11 a α b β γ C * ratioR12 a α b β γ C = ratioR13 a α b β γ C ↔ a = b :=
  ratioR11Signed_mul_ratioR12Signed_eq_ratioR13Signed_iff hab hΔ hα0 hαab hsym (by norm_num)

/-- Differential-system ratio quotient identity $R_{23}^{\varepsilon} /
(R_{21}^{\varepsilon} R_{22}^{\varepsilon}) = a / b$. -/
theorem ratioR23Signed_div_mul {ε a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR23Signed ε a α b β γ C /
      (ratioR21Signed ε a α b β γ C * ratioR22Signed ε a α b β γ C) = a / b := by
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hD : quadDiscr a α b ≠ 0 := by rw [quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  have hEm := I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε
  have hDm := neg_coeffD11Signed_sub_I_mul_ne_zero hab hΔ hα0 hαab hsym hε
  have hDp := coeffD11Signed_sub_I_mul_ne_zero hab hΔ hα0 hαab hsym hε
  set D11 := coeffD11Signed ε a α b β γ C; set D12 := coeffD12Signed ε a α b β γ C
  set E11 := coeffE11Signed ε a α b β γ C; set E12 := coeffE12Signed ε a α b β γ C
  have hnum : (I * E11 - E12) * (I * E11 + E12) =
      companionDet a α b β γ C * a / quadDiscr a α b ^ 2 := by
    linear_combination E11 ^ 2 * I_sq - coeffE11Signed_sq_add_coeffE12Signed_sq hΔ hα0 hαab hsym hε
  have hden : (-D11 - I * D12) * (D11 - I * D12) =
      companionDet a α b β γ C * b / quadDiscr a α b ^ 2 := by
    linear_combination D12 ^ 2 * I_sq - coeffD11Signed_sq_add_coeffD12Signed_sq hΔ hα0 hαab hsym hε
  rw [ratioR21Signed_def, ratioR22Signed_def, ratioR23Signed_def]
  have hsimp : (I * E11 + E12) / (I * E11 - E12) /
      ((-D11 - I * D12) / (I * E11 - E12) * ((D11 - I * D12) / (I * E11 - E12))) =
      ((I * E11 - E12) * (I * E11 + E12)) / ((-D11 - I * D12) * (D11 - I * D12)) := by
    field_simp [hEm, hDm, hDp]
  rw [hsimp, hnum, hden]; field_simp [hb, hΔ, hD]

/-- Canonical `+`-branch ratio quotient identity $R_{23} / (R_{21} R_{22}) = a / b$. -/
theorem ratioR23_div_mul {a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) :
    ratioR23 a α b β γ C / (ratioR21 a α b β γ C * ratioR22 a α b β γ C) = a / b :=
  ratioR23Signed_div_mul hab hΔ hα0 hαab hsym (by norm_num)

/-- Under the standing hypotheses, $R_{22}^{\varepsilon} R_{23}^{\varepsilon} \neq
R_{21}^{\varepsilon}$. -/
theorem ratioR22Signed_mul_ratioR23Signed_ne_ratioR21Signed {ε a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    ratioR22Signed ε a α b β γ C * ratioR23Signed ε a α b β γ C ≠
      ratioR21Signed ε a α b β γ C := by
  intro heq
  have hEm := I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε
  have hDE := coeffD11Signed_mul_coeffE11Signed_sub hΔ hα0 hαab hsym hε
  rw [ratioR22Signed_def, ratioR23Signed_def, ratioR21Signed_def] at heq
  have hclear : (coeffD11Signed ε a α b β γ C - I * coeffD12Signed ε a α b β γ C) *
      (I * coeffE11Signed ε a α b β γ C + coeffE12Signed ε a α b β γ C) =
      (-coeffD11Signed ε a α b β γ C - I * coeffD12Signed ε a α b β γ C) *
      (I * coeffE11Signed ε a α b β γ C - coeffE12Signed ε a α b β γ C) := by
    field_simp [hEm] at heq; linear_combination heq
  have hlin : 2 * I * (coeffD11Signed ε a α b β γ C * coeffE11Signed ε a α b β γ C -
      coeffD12Signed ε a α b β γ C * coeffE12Signed ε a α b β γ C) = 0 := by
    linear_combination hclear
  rw [hDE] at hlin
  have hD : quadDiscr a α b ≠ 0 := by rw [quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  have hα : α ≠ 0 := fun h ↦ hα0 (by simp [h])
  exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
    (div_ne_zero (mul_ne_zero hΔ hα) (pow_ne_zero 2 hD)) hlin

/-- Canonical `+`-branch non-coincidence $R_{22} R_{23} \neq R_{21}$. -/
theorem ratioR22_mul_ratioR23_ne_ratioR21 {a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) :
    ratioR22 a α b β γ C * ratioR23 a α b β γ C ≠ ratioR21 a α b β γ C :=
  ratioR22Signed_mul_ratioR23Signed_ne_ratioR21Signed hab hΔ hα0 hαab hsym (by norm_num)

private lemma cos_sin_exp_pair (θ : ℂ) :
    Complex.cos θ = (Complex.exp (I * θ) + (Complex.exp (I * θ))⁻¹) / 2 ∧
    Complex.sin θ = ((Complex.exp (I * θ))⁻¹ - Complex.exp (I * θ)) * I / 2 := by
  refine ⟨?_, ?_⟩
  · rw [Complex.cos, mul_comm θ I, neg_mul, mul_comm θ I, Complex.exp_neg]
  · rw [Complex.sin, mul_comm θ I, neg_mul, mul_comm θ I, Complex.exp_neg]

private lemma clear_exp_iff {E u₁ u₂ L₁ L₂ R : ℂ} (hE : E ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (heq : 2 * I * u₁ * u₂ * (L₁ - L₂) = u₁ * E * (R - 1)) :
    L₁ = L₂ ↔ R = 1 := by
  have h1 : L₁ = L₂ ↔ 2 * I * u₁ * u₂ * (L₁ - L₂) = 0 := by
    rw [mul_eq_zero, sub_eq_zero]
    simp [mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hu₁) hu₂]
  have h2 : R = 1 ↔ u₁ * E * (R - 1) = 0 := by
    rw [mul_eq_zero, sub_eq_zero]; simp [mul_ne_zero hu₁ hE]
  rw [h1, h2, heq]

/-- Signed exponential three-term sum-to-one rewriting of the difference compatibility equation. -/
theorem trig_eq_iff_exp_sum_oneSigned {ε a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) (θ₁ θ₂ : ℂ) :
    coeffD11Signed ε a α b β γ C * Complex.cos θ₁ -
        coeffD12Signed ε a α b β γ C * Complex.sin θ₁ + shiftT1 a α b β γ =
      coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
        coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ ↔
    ratioR11Signed ε a α b β γ C * Complex.exp (I * (θ₁ + θ₂)) +
        ratioR12Signed ε a α b β γ C * Complex.exp (I * (θ₂ - θ₁)) -
        (ratioR13Signed ε a α b β γ C * Complex.exp (I * θ₂) +
          ratioR14Signed ε a α b β γ C) * Complex.exp (I * θ₂) = 1 := by
  have hEm := I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε
  obtain ⟨hc₁, hs₁⟩ := cos_sin_exp_pair θ₁; obtain ⟨hc₂, hs₂⟩ := cos_sin_exp_pair θ₂
  have hexp_add : Complex.exp (I * (θ₁ + θ₂)) = Complex.exp (I * θ₁) * Complex.exp (I * θ₂) := by
    rw [mul_add, Complex.exp_add]
  have hexp_sub : Complex.exp (I * (θ₂ - θ₁)) =
      Complex.exp (I * θ₂) * (Complex.exp (I * θ₁))⁻¹ := by
    rw [mul_sub, Complex.exp_sub, div_eq_mul_inv]
  rw [hc₁, hs₁, hc₂, hs₂, hexp_add, hexp_sub, ratioR11Signed_def, ratioR12Signed_def,
    ratioR13Signed_def, ratioR14Signed_def]
  have hu₁ := Complex.exp_ne_zero (I * θ₁); have hu₂ := Complex.exp_ne_zero (I * θ₂)
  refine clear_exp_iff hEm hu₁ hu₂ ?_
  field_simp [hEm, hu₁, hu₂]
  linear_combination (coeffD12Signed ε a α b β γ C * Complex.exp (I * θ₂) *
      (Complex.exp (I * θ₁) ^ 2 - 1) +
    coeffE12Signed ε a α b β γ C * Complex.exp (I * θ₁) *
      (Complex.exp (I * θ₂) ^ 2 - 1)) * I_sq

/-- Canonical `+`-branch exponential three-term sum-to-one rewriting of the difference
compatibility equation. -/
theorem trig_eq_iff_exp_sum_one {a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (θ₁ θ₂ : ℂ) :
    coeffD11 a α b β γ C * Complex.cos θ₁ -
        coeffD12 a α b β γ C * Complex.sin θ₁ + shiftT1 a α b β γ =
      coeffE11 a α b β γ C * Complex.cos θ₂ +
        coeffE12 a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ ↔
    ratioR11 a α b β γ C * Complex.exp (I * (θ₁ + θ₂)) +
        ratioR12 a α b β γ C * Complex.exp (I * (θ₂ - θ₁)) -
        (ratioR13 a α b β γ C * Complex.exp (I * θ₂) +
          ratioR14 a α b β γ C) * Complex.exp (I * θ₂) = 1 :=
  trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym (by norm_num) θ₁ θ₂

/-- Signed exponential three-term sum-to-one rewriting of the partial differential compatibility
equation. -/
theorem deriv_trig_eq_iff_exp_sum_oneSigned {ε a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) (dθ₁ θ₁ θ₂ : ℂ) :
    (-coeffD11Signed ε a α b β γ C * Complex.sin θ₁ -
        coeffD12Signed ε a α b β γ C * Complex.cos θ₁) * dθ₁ =
      coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
        coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ ↔
    ratioR21Signed ε a α b β γ C * dθ₁ * Complex.exp (I * (θ₁ + θ₂)) +
        ratioR22Signed ε a α b β γ C * dθ₁ * Complex.exp (I * (θ₂ - θ₁)) -
        (ratioR23Signed ε a α b β γ C * Complex.exp (I * θ₂) +
          ratioR24Signed ε a α b β γ C) * Complex.exp (I * θ₂) = 1 := by
  have hEm := I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε
  obtain ⟨hc₁, hs₁⟩ := cos_sin_exp_pair θ₁; obtain ⟨hc₂, hs₂⟩ := cos_sin_exp_pair θ₂
  have hexp_add : Complex.exp (I * (θ₁ + θ₂)) = Complex.exp (I * θ₁) * Complex.exp (I * θ₂) := by
    rw [mul_add, Complex.exp_add]
  have hexp_sub : Complex.exp (I * (θ₂ - θ₁)) =
      Complex.exp (I * θ₂) * (Complex.exp (I * θ₁))⁻¹ := by
    rw [mul_sub, Complex.exp_sub, div_eq_mul_inv]
  rw [hc₁, hs₁, hc₂, hs₂, hexp_add, hexp_sub, ratioR21Signed_def, ratioR22Signed_def,
    ratioR23Signed_def, ratioR24Signed_def]
  have hu₁ := Complex.exp_ne_zero (I * θ₁); have hu₂ := Complex.exp_ne_zero (I * θ₂)
  refine clear_exp_iff hEm hu₁ hu₂ ?_
  field_simp [hEm, hu₁, hu₂]
  linear_combination (coeffD11Signed ε a α b β γ C * dθ₁ * Complex.exp (I * θ₂) *
      (Complex.exp (I * θ₁) ^ 2 - 1) +
    coeffE12Signed ε a α b β γ C * Complex.exp (I * θ₁) *
      (Complex.exp (I * θ₂) ^ 2 - 1)) * I_sq

/-- Canonical `+`-branch exponential three-term sum-to-one rewriting of the partial differential
compatibility equation. -/
theorem deriv_trig_eq_iff_exp_sum_one {a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (dθ₁ θ₁ θ₂ : ℂ) :
    (-coeffD11 a α b β γ C * Complex.sin θ₁ -
        coeffD12 a α b β γ C * Complex.cos θ₁) * dθ₁ =
      coeffE11 a α b β γ C * Complex.cos θ₂ +
        coeffE12 a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ ↔
    ratioR21 a α b β γ C * dθ₁ * Complex.exp (I * (θ₁ + θ₂)) +
        ratioR22 a α b β γ C * dθ₁ * Complex.exp (I * (θ₂ - θ₁)) -
        (ratioR23 a α b β γ C * Complex.exp (I * θ₂) +
          ratioR24 a α b β γ C) * Complex.exp (I * θ₂) = 1 :=
  deriv_trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym (by norm_num) dθ₁ θ₁ θ₂

/-! ### 4. Homogeneous Specialization and Universal Root Factorization -/

/-- For $\beta = 0$, $\gamma = 0$, $C = -1$, the companion determinant equals $-D$. -/
@[simp, grind =]
theorem companionDet_hom (a α b : ℂ) : companionDet a α b 0 0 (-1) = -quadDiscr a α b := by
  rw [companionDet_def, quadDiscr_def]; ring

private lemma hom_denom_eq {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) (w : ℂ) :
    csqrt (quadDiscr a α b * (w / 2) / (-companionDet a α b 0 0 (-1))) =
      csqrt w / (Real.sqrt 2 : ℂ) := by
  have hD : quadDiscr a α b ≠ 0 := by rw [quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [companionDet_hom, neg_neg, mul_div_cancel_left₀ _ hD, htwo, csqrt_div_ofReal_pos _ two_pos]

/-- Homogeneous specialization $D_{11}^{\varepsilon} = A_{11}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem coeffD11Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    coeffD11Signed ε a α b 0 0 (-1) = coeffA11Signed ε a α b := by
  rw [coeffD11Signed_def, eigASigned_def, hom_denom_eq hαab, ← coeffK11Signed_def, xi1Signed_def,
    coeffA11Signed_def]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Homogeneous specialization $D_{12}^{\varepsilon} = A_{12}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem coeffD12Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    coeffD12Signed ε a α b 0 0 (-1) = coeffA12Signed ε a α b := by
  rw [coeffD12Signed_def, eigBSigned_def, hom_denom_eq hαab, ← coeffK13Signed_def, eta1Signed_def,
    coeffA12Signed_def]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Homogeneous specialization $E_{11}^{\varepsilon} = B_{11}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem coeffE11Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    coeffE11Signed ε a α b 0 0 (-1) = coeffB11Signed ε a α b := by
  rw [coeffE11Signed_def, eigASigned_def, hom_denom_eq hαab, ← coeffK11Signed_def, eta1Signed_def,
    coeffB11Signed_def]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Homogeneous specialization $E_{12}^{\varepsilon} = B_{12}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem coeffE12Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    coeffE12Signed ε a α b 0 0 (-1) = coeffB12Signed ε a α b := by
  rw [coeffE12Signed_def, eigBSigned_def, hom_denom_eq hαab, ← coeffK13Signed_def, xi1Signed_def,
    coeffB12Signed_def]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Canonical `+`-branch homogeneous specialization $D_{11} = A_{11}$. -/
theorem coeffD11_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    coeffD11 a α b 0 0 (-1) = coeffA11 a α b := coeffD11Signed_hom 1 hαab
/-- Canonical `+`-branch homogeneous specialization $D_{12} = A_{12}$. -/
theorem coeffD12_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    coeffD12 a α b 0 0 (-1) = coeffA12 a α b := coeffD12Signed_hom 1 hαab
/-- Canonical `+`-branch homogeneous specialization $E_{11} = B_{11}$. -/
theorem coeffE11_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    coeffE11 a α b 0 0 (-1) = coeffB11 a α b := coeffE11Signed_hom 1 hαab
/-- Canonical `+`-branch homogeneous specialization $E_{12} = B_{12}$. -/
theorem coeffE12_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    coeffE12 a α b 0 0 (-1) = coeffB12 a α b := coeffE12Signed_hom 1 hαab

/-- Signed homogeneous specialization of $R_{11}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem ratioR11Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR11Signed ε a α b 0 0 (-1) = homRatioR11Signed ε a α b := by
  rw [ratioR11Signed_def, homRatioR11Signed_def, coeffD11Signed_hom ε hαab,
    coeffD12Signed_hom ε hαab, coeffE11Signed_hom ε hαab, coeffE12Signed_hom ε hαab]
/-- Signed homogeneous specialization of $R_{12}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem ratioR12Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR12Signed ε a α b 0 0 (-1) = homRatioR12Signed ε a α b := by
  rw [ratioR12Signed_def, homRatioR12Signed_def, coeffD11Signed_hom ε hαab,
    coeffD12Signed_hom ε hαab, coeffE11Signed_hom ε hαab, coeffE12Signed_hom ε hαab]
/-- Signed homogeneous specialization of $R_{13}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem ratioR13Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR13Signed ε a α b 0 0 (-1) = homRatioR13Signed ε a α b := by
  rw [ratioR13Signed_def, homRatioR13Signed_def, coeffE11Signed_hom ε hαab,
    coeffE12Signed_hom ε hαab]
/-- Signed homogeneous specialization of $R_{21}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem ratioR21Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR21Signed ε a α b 0 0 (-1) = homRatioR21Signed ε a α b := by
  rw [ratioR21Signed_def, homRatioR21Signed_def, coeffD11Signed_hom ε hαab,
    coeffD12Signed_hom ε hαab, coeffE11Signed_hom ε hαab, coeffE12Signed_hom ε hαab]
/-- Signed homogeneous specialization of $R_{22}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem ratioR22Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR22Signed ε a α b 0 0 (-1) = homRatioR22Signed ε a α b := by
  rw [ratioR22Signed_def, homRatioR22Signed_def, coeffD11Signed_hom ε hαab,
    coeffD12Signed_hom ε hαab, coeffE11Signed_hom ε hαab, coeffE12Signed_hom ε hαab]
/-- Signed homogeneous specialization of $R_{23}^{\varepsilon}$ at $(0, 0, -1)$. -/
theorem ratioR23Signed_hom (ε : ℂ) {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR23Signed ε a α b 0 0 (-1) = homRatioR23Signed ε a α b := by
  rw [ratioR23Signed_def, homRatioR23Signed_def, coeffE11Signed_hom ε hαab,
    coeffE12Signed_hom ε hαab]

/-- Canonical `+`-branch homogeneous specialization of $R_{11}$. -/
theorem ratioR11_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR11 a α b 0 0 (-1) = homRatioR11 a α b := ratioR11Signed_hom 1 hαab
/-- Canonical `+`-branch homogeneous specialization of $R_{12}$. -/
theorem ratioR12_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR12 a α b 0 0 (-1) = homRatioR12 a α b := ratioR12Signed_hom 1 hαab
/-- Canonical `+`-branch homogeneous specialization of $R_{13}$. -/
theorem ratioR13_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR13 a α b 0 0 (-1) = homRatioR13 a α b := ratioR13Signed_hom 1 hαab
/-- Canonical `+`-branch homogeneous specialization of $R_{21}$. -/
theorem ratioR21_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR21 a α b 0 0 (-1) = homRatioR21 a α b := ratioR21Signed_hom 1 hαab
/-- Canonical `+`-branch homogeneous specialization of $R_{22}$. -/
theorem ratioR22_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR22 a α b 0 0 (-1) = homRatioR22 a α b := ratioR22Signed_hom 1 hαab
/-- Canonical `+`-branch homogeneous specialization of $R_{23}$. -/
theorem ratioR23_hom {a α b : ℂ} (hαab : α ^ 2 ≠ a * b) :
    ratioR23 a α b 0 0 (-1) = homRatioR23 a α b := ratioR23Signed_hom 1 hαab

/-- Universal linear-factor root decomposition of $\mathcal{A}(f, g) = 0$ valid whenever
$ab \neq 0$, $\Delta \neq 0$, and $\alpha^2 \neq ab$ (including $(a - b)^2 + 4\alpha^2 = 0$). -/
theorem exists_distinct_roots_quadPoly {a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hαab : α ^ 2 ≠ a * b) :
    ∃ r₁ r₂ s : ℂ,
      r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₁ ≠ r₂ ∧
      r₁ + r₂ = -2 * α / b ∧ r₁ * r₂ = a / b ∧
      s ≠ 0 ∧ b * s ^ 2 = -companionDet a α b β γ C / quadDiscr a α b ∧
      ∀ f g : ℂ,
        quadPoly a α b β γ C f g = 0 ↔
          (g - shiftT2 a α b β γ - r₁ * (f - shiftT1 a α b β γ)) *
            (g - shiftT2 a α b β γ - r₂ * (f - shiftT1 a α b β γ)) = s ^ 2 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hDsub : a * b - α ^ 2 ≠ 0 := sub_ne_zero.mpr hαab.symm
  have hD : quadDiscr a α b ≠ 0 := by rwa [quadDiscr_def]
  set d := csqrt (α ^ 2 - a * b)
  have hd_ne : d ≠ 0 := csqrt_eq_zero_iff.not.mpr (sub_ne_zero.mpr hαab)
  have hd_sq : d ^ 2 = α ^ 2 - a * b := csqrt_sq _
  let r₁ := (-α + d) / b; let r₂ := (-α - d) / b
  let s := csqrt (-companionDet a α b β γ C / (b * quadDiscr a α b))
  have hsum : r₁ + r₂ = -2 * α / b := by dsimp [r₁, r₂]; field_simp [hb]; ring
  have hprod : r₁ * r₂ = a / b := by
    have hnum : (-α + d) * (-α - d) = a * b := by linear_combination -hd_sq
    dsimp [r₁, r₂]; rw [div_mul_div_comm, hnum, mul_div_mul_right _ _ hb]
  have hr_prod_ne : r₁ * r₂ ≠ 0 := by rw [hprod]; exact div_ne_zero ha hb
  have hr₁₂ : r₁ ≠ r₂ := fun heq ↦ by
    have hdiff : r₁ - r₂ = 2 * d / b := by dsimp [r₁, r₂]; field_simp [hb]; ring
    rw [heq, sub_self] at hdiff; exact div_ne_zero (mul_ne_zero two_ne_zero hd_ne) hb hdiff.symm
  have hs_ne : s ≠ 0 :=
    csqrt_eq_zero_iff.not.mpr (div_ne_zero (neg_ne_zero.mpr hΔ) (mul_ne_zero hb hD))
  have hbs : b * s ^ 2 = -companionDet a α b β γ C / quadDiscr a α b := by
    dsimp [s]; rw [csqrt_sq]; field_simp [hb, hD]
  refine ⟨r₁, r₂, s, left_ne_zero_of_mul hr_prod_ne, right_ne_zero_of_mul hr_prod_ne, hr₁₂,
    hsum, hprod, hs_ne, hbs, fun f g ↦ ?_⟩
  set F := f - shiftT1 a α b β γ; set G := g - shiftT2 a α b β γ
  have hfF : f = F + shiftT1 a α b β γ := by simp [F]
  have hgG : g = G + shiftT2 a α b β γ := by simp [G]
  have hquad : quadPoly a α b β γ C f g = b * ((G - r₁ * F) * (G - r₂ * F) - s ^ 2) := by
    conv_lhs => rw [hfF, hgG]
    rw [quadPoly_add_shiftT hDsub]
    have hfac : b * ((G - r₁ * F) * (G - r₂ * F)) = a * F ^ 2 + 2 * α * F * G + b * G ^ 2 := by
      have hexp : (G - r₁ * F) * (G - r₂ * F) = G ^ 2 - (r₁ + r₂) * F * G + r₁ * r₂ * F ^ 2 := by
        ring
      rw [hexp, hsum, hprod]; field_simp [hb]; ring
    linear_combination -hfac + hbs
  rw [hquad, mul_eq_zero, sub_eq_zero]; simp [hb]

end Papers.arxiv_2404_11102
