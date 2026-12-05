module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Igor Kliakhandler, Alexander
   Kurganov, "On the Gelfand Problem and Viscosity Matrices for Two-Dimensional Hyperbolic
   Systems of Conservation Laws", arXiv:2405.04214 (v1), https://arxiv.org/abs/2405.04214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04214.ConvectionDiffusion
public import Papers.arxiv_2405_04214.SaintVenant2D
public import Papers.arxiv_2405_04214.EigenvaluePerturbation

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Viscous Approximations of the 2-D Saint-Venant System and Oblique Instability

This module formalizes under standard Lean axioms Section 3 (`\label{sec3}`, Equations
`(3.1)`--`(3.2)`) of Chu, Kliakhandler, and Kurganov (`arXiv:2405.04214v1`):

* The specific viscosity matrices $C = \varepsilon I_3$ and $D$ (`viscousC`, `viscousD`),
  their positive real eigenvalues, and symmetric-part positive definiteness for
  $\Delta^2 < 2\varepsilon^2$.
* The directional linear dispersion matrix $E$ (`dispersionMatrixE`), its equivalence with
  the plane-wave ansatz `(3.2)`
  (`isComplexSolutionConvectionDiffusion2D_planeWave2DDir_iff_mulVec_E`), and its cubic
  characteristic polynomial (`det_dispersionMatrixE_eq`).
* Unconditional strict modal stability of all four axis-paired 1-D operators
  $\Omega_1(k) = -ikA - k^2 C$, $\Omega_2(k) = -ikA - k^2 D$, $\Omega_3(k) = -ikB - k^2 C$,
  and $\Omega_4(k) = -ikB - k^2 D$ whenever $g, h_0, \varepsilon > 0$ and
  $\Delta^2 < 4\varepsilon^2 g h_0$ (covering both $\varepsilon = 1$ and $\varepsilon = 5$ at
  $g = 10, h_0 = 1, \Delta = 5$).
* Exact first-order shift
  $\lambda_{0,1} = \varepsilon - \Delta \gamma (1 - \gamma^2)^{3/2}$ of the zero mode
  (`firstOrderEigenvalueShift_saintVenantDir_zero`), proving oblique linear instability and
  exponential blow-up for $\varepsilon = 1, \Delta = 5, g = 10, h_0 = 1, \gamma = 1/2$
  (`not_isModallyStable2D_saintVenant_eps_one`), and global 2-D strict modal stability across
  all wavevectors for $\varepsilon = 5$ (`isStrictlyModallyStable2D_saintVenant_eps_five`).

## Main declarations

* `Papers.«arxiv-2405.04214».viscousC`, `Papers.«arxiv-2405.04214».viscousD`:
  specific $3 \times 3$ viscosity matrices `(3.1)`.
* `Papers.«arxiv-2405.04214».dispersionMatrixE`,
  `Papers.«arxiv-2405.04214».det_dispersionMatrixE_eq`:
  directional dispersion matrix $E$ and its exact cubic determinant identity.
* `Papers.«arxiv-2405.04214».isStrictlyModallyStable1D_saintVenant_x`,
  `Papers.«arxiv-2405.04214».isStrictlyModallyStable1D_saintVenant_x_viscousD`,
  `Papers.«arxiv-2405.04214».isStrictlyModallyStable1D_saintVenant_y_viscousC`,
  `Papers.«arxiv-2405.04214».isStrictlyModallyStable1D_saintVenant_y`:
  strict modal stability of all four axis-paired 1-D operators.
* `Papers.«arxiv-2405.04214».firstOrderEigenvalueShift_saintVenantDir_zero`,
  `Papers.«arxiv-2405.04214».not_isModallyStable2D_saintVenant_eps_one`,
  `Papers.«arxiv-2405.04214».exists_exp_growth_saintVenant_eps_one`,
  `Papers.«arxiv-2405.04214».isStrictlyModallyStable2D_saintVenant_eps_five`:
  analytic proof of oblique instability in the $\varepsilon = 1$ regime and global 2-D strict
  modal stability in the $\varepsilon = 5$ regime.

## Source correspondence

* Section 3, Equations `(3.1)`--`(3.2)` (`Chu_Kliakhandler_Kurganov_Final.tex`, lines 308--359):
  `viscousC`, `viscousD`, `dispersionMatrixE`, `det_dispersionMatrixE_eq`,
  `not_isModallyStable2D_saintVenant_eps_one`, `exists_exp_growth_saintVenant_eps_one`,
  `isStrictlyModallyStable2D_saintVenant_eps_five`.

## Formalization notes

* In Figure 1's caption (`Chu_Kliakhandler_Kurganov_Final.tex`, line 358), `$w$` is a typographical
  variant for the growth rate $\mathrm{Re}(\omega)$ (or complex frequency $\omega$) as a function of
  wavenumber $k$.
-/

@[expose] public section

namespace Papers.arxiv_2405_04214

open Matrix Polynomial

/-! ### 1. Specific Viscosity Matrices `(3.1)` -/

section ViscosityMatrices

/-- Isotropic diagonal viscosity matrix $C = \mathrm{diag}(\varepsilon, \varepsilon, \varepsilon)$
from Equation `(3.1)`. -/
def viscousC (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![ε, ε, ε]

@[simp, grind =]
lemma viscousC_apply (ε : ℝ) (i j : Fin 3) :
    viscousC ε i j = if i = j then ε else 0 := by
  fin_cases i <;> fin_cases j <;> simp [viscousC]

lemma viscousC_eq_smul_one (ε : ℝ) :
    viscousC ε = ε • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Non-diagonal lower-triangular viscosity matrix $D$ with off-diagonal entries $D_{31} = D_{32} =
\Delta$ and diagonal $(\varepsilon, \varepsilon, \varepsilon)$ from Equation `(3.1)`. -/
def viscousD (ε Δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then ε else if i = 2 ∧ (j = 0 ∨ j = 1) then Δ else 0

@[simp, grind =]
lemma viscousD_apply (ε Δ : ℝ) (i j : Fin 3) :
    viscousD ε Δ i j = if i = j then ε else if i = 2 ∧ (j = 0 ∨ j = 1) then Δ else 0 := rfl

/-- Characteristic polynomial of `viscousC ε` is $(X - \varepsilon)^3$. -/
theorem charpoly_viscousC (ε : ℝ) :
    (viscousC ε).charpoly = (X - C ε) ^ 3 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, viscousC_apply]
  norm_num [Fin.ext_iff]
  ring

/-- Characteristic polynomial of `viscousD ε Δ` is $(X - \varepsilon)^3$. -/
theorem charpoly_viscousD (ε Δ : ℝ) :
    (viscousD ε Δ).charpoly = (X - C ε) ^ 3 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, viscousD_apply]
  norm_num [Fin.ext_iff]
  ring

/-- For $\varepsilon > 0$, `viscousC ε` has strictly positive real eigenvalues. -/
theorem hasPositiveRealEigenvalues_viscousC {ε : ℝ} (hε : 0 < ε) :
    HasPositiveRealEigenvalues (viscousC ε) := by
  rw [hasPositiveRealEigenvalues_iff, charpoly_viscousC]
  refine ⟨(Splits.X_sub_C ε).pow 3, fun μ hμ ↦ ?_⟩
  rw [Polynomial.mem_roots (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero ε)), Polynomial.IsRoot.def,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    pow_eq_zero_iff (by decide), sub_eq_zero] at hμ
  rwa [hμ]

/-- For $\varepsilon > 0$ and any $\Delta \in \mathbb R$, `viscousD ε Δ` has strictly positive real
eigenvalues (all equal to $\varepsilon$). -/
theorem hasPositiveRealEigenvalues_viscousD {ε : ℝ} (hε : 0 < ε) (Δ : ℝ) :
    HasPositiveRealEigenvalues (viscousD ε Δ) := by
  rw [hasPositiveRealEigenvalues_iff, charpoly_viscousD]
  refine ⟨(Splits.X_sub_C ε).pow 3, fun μ hμ ↦ ?_⟩
  rw [Polynomial.mem_roots (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero ε)), Polynomial.IsRoot.def,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    pow_eq_zero_iff (by decide), sub_eq_zero] at hμ
  rwa [hμ]

/-- Symmetric-part quadratic form positivity for `viscousD ε Δ` when $\varepsilon > 0$ and
$\Delta^2 < 2\varepsilon^2$ (covering e.g. $\varepsilon = 5, \Delta = 5$). -/
theorem viscousD_quadForm_pos {ε Δ : ℝ} (hε : 0 < ε) (hΔ : Δ ^ 2 < 2 * ε ^ 2)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (viscousD ε Δ *ᵥ v) := by
  have hdot : dotProduct v (viscousD ε Δ *ᵥ v) =
      ε * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + Δ * (v 0 + v 1) * v 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_three, viscousD_apply]
    norm_num [Fin.ext_iff]
    ring
  rw [hdot]
  have hid : ε * (ε * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + Δ * (v 0 + v 1) * v 2) =
      (ε * v 0 + Δ * v 2 / 2) ^ 2 + (ε * v 1 + Δ * v 2 / 2) ^ 2 +
        ((2 * ε ^ 2 - Δ ^ 2) / 2) * v 2 ^ 2 := by ring
  have hprod_pos : 0 < ε * (ε * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + Δ * (v 0 + v 1) * v 2) := by
    rw [hid]
    by_cases hv2 : v 2 = 0
    · rw [hv2]
      simp only [mul_zero, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0)]
      have h01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h0; push Not at h0; apply hv; ext i; fin_cases i <;> simp [h0, hv2]
      rcases h01 with h0 | h1
      · linarith [sq_pos_of_ne_zero (mul_ne_zero hε.ne' h0), sq_nonneg (ε * v 1)]
      · linarith [sq_nonneg (ε * v 0), sq_pos_of_ne_zero (mul_ne_zero hε.ne' h1)]
    · have hterm3 : 0 < ((2 * ε ^ 2 - Δ ^ 2) / 2) * v 2 ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero hv2)
      linarith [sq_nonneg (ε * v 0 + Δ * v 2 / 2), sq_nonneg (ε * v 1 + Δ * v 2 / 2)]
  exact pos_of_mul_pos_right hprod_pos hε.le

end ViscosityMatrices

/-! ### 2. Directional Dispersion Matrix $E$ and Characteristic Equation -/

section DispersionMatrixE

/-- Directional dispersion matrix $E(\omega, k, \gamma)$ from Section 3 (`\label{sec3}`). -/
noncomputable def dispersionMatrixE (g h₀ ε Δ k γ : ℝ) (ω : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    let s : ℂ := ω + (ε : ℂ) * (k : ℂ) ^ 2 * (γ : ℂ) ^ 2 +
      (ε : ℂ) * (k : ℂ) ^ 2 * (1 - (γ : ℂ) ^ 2)
    if i = j then s
    else if i = 0 ∧ j = 1 then Complex.I * (k : ℂ) * (γ : ℂ)
    else if i = 0 ∧ j = 2 then Complex.I * (k : ℂ) * (Real.sqrt (1 - γ ^ 2) : ℂ)
    else if i = 1 ∧ j = 0 then Complex.I * (k : ℂ) * (γ : ℂ) * (g : ℂ) * (h₀ : ℂ)
    else if i = 2 ∧ j = 0 then
      Complex.I * (k : ℂ) * (Real.sqrt (1 - γ ^ 2) : ℂ) * (g : ℂ) * (h₀ : ℂ) +
        (Δ : ℂ) * (k : ℂ) ^ 2 * (1 - (γ : ℂ) ^ 2)
    else if i = 2 ∧ j = 1 then (Δ : ℂ) * (k : ℂ) ^ 2 * (1 - (γ : ℂ) ^ 2)
    else 0

@[simp, grind =]
lemma dispersionMatrixE_apply (g h₀ ε Δ k γ : ℝ) (ω : ℂ) (i j : Fin 3) :
    dispersionMatrixE g h₀ ε Δ k γ ω i j =
      let s : ℂ := ω + (ε : ℂ) * (k : ℂ) ^ 2 * (γ : ℂ) ^ 2 +
        (ε : ℂ) * (k : ℂ) ^ 2 * (1 - (γ : ℂ) ^ 2)
      if i = j then s
      else if i = 0 ∧ j = 1 then Complex.I * (k : ℂ) * (γ : ℂ)
      else if i = 0 ∧ j = 2 then Complex.I * (k : ℂ) * (Real.sqrt (1 - γ ^ 2) : ℂ)
      else if i = 1 ∧ j = 0 then Complex.I * (k : ℂ) * (γ : ℂ) * (g : ℂ) * (h₀ : ℂ)
      else if i = 2 ∧ j = 0 then
        Complex.I * (k : ℂ) * (Real.sqrt (1 - γ ^ 2) : ℂ) * (g : ℂ) * (h₀ : ℂ) +
          (Δ : ℂ) * (k : ℂ) ^ 2 * (1 - (γ : ℂ) ^ 2)
      else if i = 2 ∧ j = 1 then (Δ : ℂ) * (k : ℂ) ^ 2 * (1 - (γ : ℂ) ^ 2)
      else 0 := rfl

/-- Exact matrix identity $E = \omega I_3 - \Omega_{\mathrm{dir}}(k, \gamma)$ for
$\gamma \in [-1, 1]$. -/
theorem dispersionMatrixE_eq_scalar_sub_stabilityOp2DDir
    (g h₀ ε Δ k : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (ω : ℂ) :
    dispersionMatrixE g h₀ ε Δ k γ ω =
      Matrix.scalar (Fin 3) ω -
        stabilityOp2DDir (saintVenantMatrixA g h₀) (saintVenantMatrixB g h₀)
          (viscousC ε) (viscousD ε Δ) k γ := by
  have h1g : 0 ≤ 1 - γ ^ 2 := by rcases hγ with ⟨hlo, hhi⟩; nlinarith
  have hβ_sq : (Real.sqrt (1 - γ ^ 2) : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt h1g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dispersionMatrixE_apply, stabilityOp2DDir_def, stabilityOp2D_apply,
      saintVenantMatrixA_apply, saintVenantMatrixB_apply, viscousC_apply, viscousD_apply,
      mul_pow, hβ_sq]
  all_goals ring

/-- The directional plane-wave ansatz `(3.2)` solves the viscous linearized shallow-water system
if and only if $E\hat{\bm u} = \bm 0$ for $\gamma \in [-1, 1]$. -/
theorem isComplexSolutionConvectionDiffusion2D_planeWave2DDir_iff_mulVec_E
    (g h₀ ε Δ k : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (uHat : Fin 3 → ℂ) (ω : ℂ) :
    IsComplexSolutionConvectionDiffusion2D
        (saintVenantMatrixA g h₀) (saintVenantMatrixB g h₀)
        (viscousC ε) (viscousD ε Δ) (planeWave2DDir uHat k γ ω) ↔
      dispersionMatrixE g h₀ ε Δ k γ ω *ᵥ uHat = 0 := by
  have hsc : Matrix.scalar (Fin 3) ω *ᵥ uHat = ω • uHat := by
    ext i; fin_cases i <;> simp [Matrix.scalar_apply, mulVec, dotProduct, Fin.sum_univ_three]
  rw [isComplexSolutionConvectionDiffusion2D_planeWave2DDir_iff,
    dispersionMatrixE_eq_scalar_sub_stabilityOp2DDir g h₀ ε Δ k hγ ω, Matrix.sub_mulVec, hsc]
  constructor
  · intro h; ext i; have hi := congr_fun h i; simp at hi ⊢; linear_combination -hi
  · intro h; ext i; have hi := congr_fun h i; simp at hi ⊢; linear_combination -hi

/-- Exact cubic characteristic determinant of $E$ from Section 3 (`\label{sec3}`, lines 342--346)
for any direction $\gamma \in [-1, 1]$. -/
theorem det_dispersionMatrixE_eq (g h₀ ε Δ k : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1)
    (ω : ℂ) :
    (dispersionMatrixE g h₀ ε Δ k γ ω).det =
      (ε : ℂ) ^ 3 * (k : ℂ) ^ 6 -
      (Δ : ℂ) * (k : ℂ) ^ 3 * ((Real.sqrt (1 - γ ^ 2) : ℂ) ^ 3) *
        ((g : ℂ) * (h₀ : ℂ) * (k : ℂ) * (γ : ℂ) + Complex.I * ω) +
      (ε : ℂ) * (k : ℂ) ^ 2 *
        ((g : ℂ) * (h₀ : ℂ) * (k : ℂ) ^ 2 -
          Complex.I * (Δ : ℂ) * (k : ℂ) ^ 3 * ((Real.sqrt (1 - γ ^ 2) : ℂ) ^ 3) +
          3 * ω ^ 2) +
      3 * (ε : ℂ) ^ 2 * (k : ℂ) ^ 4 * ω +
      ((g : ℂ) * (h₀ : ℂ) * (k : ℂ) ^ 2 + ω ^ 2) * ω := by
  have h1g : 0 ≤ 1 - γ ^ 2 := by rcases hγ with ⟨hlo, hhi⟩; nlinarith
  have hβ_sq : (Real.sqrt (1 - γ ^ 2) : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt h1g
  have hβ_cube : (Real.sqrt (1 - γ ^ 2) : ℂ) ^ 3 =
      (Real.sqrt (1 - γ ^ 2) : ℂ) * (1 - (γ : ℂ) ^ 2) := by
    calc (Real.sqrt (1 - γ ^ 2) : ℂ) ^ 3
        = (Real.sqrt (1 - γ ^ 2) : ℂ) * (Real.sqrt (1 - γ ^ 2) : ℂ) ^ 2 := by ring
      _ = (Real.sqrt (1 - γ ^ 2) : ℂ) * (1 - (γ : ℂ) ^ 2) := by rw [hβ_sq]
  rw [Matrix.det_fin_three]
  simp only [dispersionMatrixE_apply]
  norm_num [Fin.ext_iff]
  rw [hβ_cube]
  ring_nf
  rw [Complex.I_sq, hβ_sq]
  ring

/-- Membership of $\omega$ in the spectrum of the directional stability operator is equivalent to
vanishing of $\det(E)$ for $\gamma \in [-1, 1]$. -/
theorem mem_spectrum_stabilityOp2DDir_iff_det_E_eq_zero
    (g h₀ ε Δ k : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (ω : ℂ) :
    ω ∈ spectrum ℂ (stabilityOp2DDir (saintVenantMatrixA g h₀) (saintVenantMatrixB g h₀)
      (viscousC ε) (viscousD ε Δ) k γ) ↔
      (dispersionMatrixE g h₀ ε Δ k γ ω).det = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    ← dispersionMatrixE_eq_scalar_sub_stabilityOp2DDir g h₀ ε Δ k hγ ω]

end DispersionMatrixE

/-! ### 3. Strict Modal Stability Along Both Coordinate Axes -/

section AxisStability

private lemma re_lt_zero_of_cubic_axis {ε c k : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hk : k ≠ 0)
    {ω : ℂ} (hroot : (ω + (ε : ℂ) * (k : ℂ) ^ 2) *
      ((ω + (ε : ℂ) * (k : ℂ) ^ 2) ^ 2 + (c : ℂ) * (k : ℂ) ^ 2) = 0) :
    ω.re < 0 := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  rcases mul_eq_zero.mp hroot with h1 | h2
  · have hω : ω = -((ε : ℂ) * (k : ℂ) ^ 2) := eq_neg_of_add_eq_zero_left h1
    rw [hω]
    have hre : (-((ε : ℂ) * (k : ℂ) ^ 2)).re = -(ε * k ^ 2) := by
      norm_cast
    rw [hre]
    exact neg_lt_zero.mpr (mul_pos hε hk2)
  · set z : ℂ := ω + (ε : ℂ) * (k : ℂ) ^ 2
    have hre_eq : z.re ^ 2 - z.im ^ 2 = -c * k ^ 2 := by
      have hr := congr_arg Complex.re h2
      simp [sq] at hr; linarith
    have him_eq : 2 * z.re * z.im = 0 := by
      have hi := congr_arg Complex.im h2
      simp [sq] at hi; linarith
    have hz_re : z.re = 0 := by
      by_contra hne
      have hz_im : z.im = 0 := by
        rcases mul_eq_zero.mp him_eq with h2z | him
        · exact absurd (mul_eq_zero.mp h2z |>.resolve_left (by norm_num)) hne
        · exact him
      rw [hz_im] at hre_eq
      nlinarith [sq_pos_of_ne_zero hne, mul_nonneg hc hk2.le]
    have hω_re : ω.re = -(ε * k ^ 2) := by
      have hzr : z.re = ω.re + ε * k ^ 2 := by simp [z, sq]
      linarith
    rw [hω_re]
    exact neg_lt_zero.mpr (mul_pos hε hk2)

/-- Waves propagating along the $x$-axis are strictly modally stable for `(A, C)` whenever
$g h_0 \ge 0$ and $\varepsilon > 0$. -/
theorem isStrictlyModallyStable1D_saintVenant_x {g h₀ ε : ℝ} (hgh : 0 ≤ g * h₀) (hε : 0 < ε) :
    IsStrictlyModallyStable1D (saintVenantMatrixA g h₀) (viscousC ε) := by
  intro k hk ω hω
  rw [← stabilityOp2DDir_one (saintVenantMatrixA g h₀) (saintVenantMatrixB g h₀)
    (viscousC ε) (viscousD ε 0) k,
    mem_spectrum_stabilityOp2DDir_iff_det_E_eq_zero g h₀ ε 0 k ⟨by norm_num, by norm_num⟩ ω,
    det_dispersionMatrixE_eq g h₀ ε 0 k ⟨by norm_num, by norm_num⟩ ω] at hω
  have hfac :
      (ω + (ε : ℂ) * (k : ℂ) ^ 2) *
        ((ω + (ε : ℂ) * (k : ℂ) ^ 2) ^ 2 + ((g * h₀ : ℝ) : ℂ) * (k : ℂ) ^ 2) = 0 := by
    convert hω using 1; simp; ring
  exact re_lt_zero_of_cubic_axis hε hgh hk hfac

/-- The cross-paired $x$-convection / $y$-viscosity operator $\Omega_2(k) = -ikA - k^2 D$ is
strictly modally stable for all $g h_0 \ge 0$, $\varepsilon > 0$, and $\Delta \in \mathbb R$. -/
theorem isStrictlyModallyStable1D_saintVenant_x_viscousD
    {g h₀ ε : ℝ} (hgh : 0 ≤ g * h₀) (hε : 0 < ε) (Δ : ℝ) :
    IsStrictlyModallyStable1D (saintVenantMatrixA g h₀) (viscousD ε Δ) := by
  intro k hk ω hω
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    Matrix.det_fin_three] at hω
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, stabilityOp1D_apply,
    saintVenantMatrixA_apply, viscousD_apply] at hω
  norm_num [Fin.ext_iff] at hω
  have hfac :
      (ω + (ε : ℂ) * (k : ℂ) ^ 2) *
        ((ω + (ε : ℂ) * (k : ℂ) ^ 2) ^ 2 + ((g * h₀ : ℝ) : ℂ) * (k : ℂ) ^ 2) = 0 := by
    calc (ω + (ε : ℂ) * (k : ℂ) ^ 2) *
          ((ω + (ε : ℂ) * (k : ℂ) ^ 2) ^ 2 + ((g * h₀ : ℝ) : ℂ) * (k : ℂ) ^ 2)
        = (ω + (k : ℂ) ^ 2 * (ε : ℂ)) * (ω + (k : ℂ) ^ 2 * (ε : ℂ)) *
            (ω + (k : ℂ) ^ 2 * (ε : ℂ)) -
            Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * ((g : ℂ) * (h₀ : ℂ))) *
              (ω + (k : ℂ) ^ 2 * (ε : ℂ)) := by
          push_cast; linear_combination Complex.I_sq * (k ^ 2 * g * h₀ * (ω + ε * k ^ 2))
      _ = 0 := hω
  exact re_lt_zero_of_cubic_axis hε hgh hk hfac

/-- The cross-paired $y$-convection / $x$-viscosity operator $\Omega_3(k) = -ikB - k^2 C$ is
strictly modally stable for all $g h_0 \ge 0$ and $\varepsilon > 0$. -/
theorem isStrictlyModallyStable1D_saintVenant_y_viscousC
    {g h₀ ε : ℝ} (hgh : 0 ≤ g * h₀) (hε : 0 < ε) :
    IsStrictlyModallyStable1D (saintVenantMatrixB g h₀) (viscousC ε) := by
  have hCD : viscousC ε = viscousD ε 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hCD]
  intro k hk ω hω
  rw [← stabilityOp2DDir_zero_right (saintVenantMatrixA g h₀) (saintVenantMatrixB g h₀)
    (viscousC ε) (viscousD ε 0) k,
    mem_spectrum_stabilityOp2DDir_iff_det_E_eq_zero g h₀ ε 0 k ⟨by norm_num, by norm_num⟩ ω,
    det_dispersionMatrixE_eq g h₀ ε 0 k ⟨by norm_num, by norm_num⟩ ω] at hω
  have hfac :
      (ω + (ε : ℂ) * (k : ℂ) ^ 2) *
        ((ω + (ε : ℂ) * (k : ℂ) ^ 2) ^ 2 + ((g * h₀ : ℝ) : ℂ) * (k : ℂ) ^ 2) = 0 := by
    convert hω using 1; simp; ring
  exact re_lt_zero_of_cubic_axis hε hgh hk hfac

/-- Waves propagating along the $y$-axis are strictly modally stable for `(B, D)` whenever
$g > 0$, $h_0 > 0$, $\varepsilon > 0$, and $\Delta^2 < 4\varepsilon^2 g h_0$. -/
theorem isStrictlyModallyStable1D_saintVenant_y {g h₀ ε Δ : ℝ}
    (hg : 0 < g) (hh₀ : 0 < h₀) (hε : 0 < ε) (hΔ : Δ ^ 2 < 4 * ε ^ 2 * g * h₀) :
    IsStrictlyModallyStable1D (saintVenantMatrixB g h₀) (viscousD ε Δ) := by
  intro k hk ω hω
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  rw [← stabilityOp2DDir_zero_right (saintVenantMatrixA g h₀) (saintVenantMatrixB g h₀)
    (viscousC ε) (viscousD ε Δ) k,
    mem_spectrum_stabilityOp2DDir_iff_det_E_eq_zero g h₀ ε Δ k ⟨by norm_num, by norm_num⟩ ω,
    det_dispersionMatrixE_eq g h₀ ε Δ k ⟨by norm_num, by norm_num⟩ ω] at hω
  have hfac :
      (ω + (ε : ℂ) * (k : ℂ) ^ 2) *
        ((ω + (ε : ℂ) * (k : ℂ) ^ 2) ^ 2 + (g : ℂ) * (h₀ : ℂ) * (k : ℂ) ^ 2 -
          Complex.I * (Δ : ℂ) * (k : ℂ) ^ 3) = 0 := by
    convert hω using 1; simp; ring
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hω0 : ω = -((ε : ℂ) * (k : ℂ) ^ 2) := eq_neg_of_add_eq_zero_left h1
    rw [hω0]
    have hre : (-((ε : ℂ) * (k : ℂ) ^ 2)).re = -(ε * k ^ 2) := by norm_cast
    rw [hre]
    exact neg_lt_zero.mpr (mul_pos hε hk2)
  · set z : ℂ := ω + (ε : ℂ) * (k : ℂ) ^ 2
    have hzr : z.re = ω.re + ε * k ^ 2 := by simp [z, sq]
    have h3im : ((k : ℂ) ^ 3).im = 0 := by norm_cast
    have h3re : ((k : ℂ) ^ 3).re = k ^ 3 := by norm_cast
    have hre_eq : z.re ^ 2 - z.im ^ 2 = -g * h₀ * k ^ 2 := by
      have hr := congr_arg Complex.re h2
      norm_num [sq] at hr
      rw [h3im] at hr
      linarith
    have him_eq : 2 * z.re * z.im = Δ * k ^ 3 := by
      have hi := congr_arg Complex.im h2
      norm_num [sq] at hi
      rw [h3re] at hi
      linarith
    by_contra hge
    push Not at hge
    have hz_ge : ε * k ^ 2 ≤ z.re := by linarith
    have hz_pos : 0 < z.re := lt_of_lt_of_le (mul_pos hε hk2) hz_ge
    have hzr_sq : (ε * k ^ 2) ^ 2 ≤ z.re ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hε hk2), abs_of_pos hz_pos]; exact hz_ge)
    have h4zr : 4 * ε ^ 2 * k ^ 4 ≤ 4 * z.re ^ 2 := by linarith
    have hzim : ε ^ 2 * k ^ 4 + g * h₀ * k ^ 2 ≤ z.im ^ 2 := by linarith
    have hprod_ge : 4 * ε ^ 2 * k ^ 4 * (ε ^ 2 * k ^ 4 + g * h₀ * k ^ 2) ≤
        4 * z.re ^ 2 * z.im ^ 2 :=
      mul_le_mul h4zr hzim (by positivity) (by positivity)
    have hΔk : 4 * z.re ^ 2 * z.im ^ 2 = Δ ^ 2 * k ^ 6 := by
      calc 4 * z.re ^ 2 * z.im ^ 2 = (2 * z.re * z.im) ^ 2 := by ring
        _ = (Δ * k ^ 3) ^ 2 := by rw [him_eq]
        _ = Δ ^ 2 * k ^ 6 := by ring
    have hk6 : 0 < k ^ 6 := by positivity
    have hk8 : 0 < k ^ 8 := by positivity
    have hε4 : 0 < 4 * ε ^ 4 * k ^ 8 := by positivity
    nlinarith

end AxisStability

/-! ### 4. Oblique Instability for $\varepsilon = 1$ and Global Stability for $\varepsilon = 5$ -/

section ObliqueInstabilityAndStability

/-- Directional advective matrix $A_{\mathrm{dir}}(\gamma) = \gamma A + \sqrt{1 - \gamma^2}\,B$
for the linearized 2-D Saint-Venant system. -/
noncomputable def saintVenantDirA (g h₀ γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  γ • saintVenantMatrixA g h₀ + Real.sqrt (1 - γ ^ 2) • saintVenantMatrixB g h₀

/-- Directional viscosity matrix $C_{\mathrm{dir}}(\gamma) = \gamma^2 C + (1 - \gamma^2) D$
for the viscous 2-D Saint-Venant system. -/
def saintVenantDirC (ε Δ γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (γ ^ 2) • viscousC ε + (1 - γ ^ 2) • viscousD ε Δ

/-- The directional 2-D stability operator equals the 1-D stability operator for
`(saintVenantDirA g h₀ γ, saintVenantDirC ε Δ γ)` whenever $\gamma \in [-1, 1]$. -/
theorem stabilityOp2DDir_saintVenant_eq_stabilityOp1D (g h₀ ε Δ k : ℝ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) :
    stabilityOp2DDir (saintVenantMatrixA g h₀) (saintVenantMatrixB g h₀)
      (viscousC ε) (viscousD ε Δ) k γ =
      stabilityOp1D (saintVenantDirA g h₀ γ) (saintVenantDirC ε Δ γ) k := by
  have h1g : 0 ≤ 1 - γ ^ 2 := by rcases hγ with ⟨hlo, hhi⟩; nlinarith
  have hβ_sq : (Real.sqrt (1 - γ ^ 2) : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt h1g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stabilityOp2DDir_def, stabilityOp2D_apply, stabilityOp1D_apply,
      saintVenantDirA, saintVenantDirC, saintVenantMatrixA_apply, saintVenantMatrixB_apply,
      viscousC_apply, viscousD_apply, mul_pow, hβ_sq]
  all_goals ring

/-- Exact first-order eigenvalue shift $\lambda_{0,1} = \varepsilon - \Delta \gamma
(1 - \gamma^2)^{3/2}$ of the zero mode $\mu = 0$ of `saintVenantDirA g h₀ γ` under perturbation
`saintVenantDirC ε Δ γ` for $g > 0, h_0 > 0, \gamma \in [-1, 1]$. -/
theorem firstOrderEigenvalueShift_saintVenantDir_zero {g h₀ : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀)
    (ε Δ : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) :
    firstOrderEigenvalueShift (saintVenantDirA g h₀ γ) (saintVenantDirC ε Δ γ) 0 =
      ε - Δ * γ * Real.sqrt (1 - γ ^ 2) ^ 3 := by
  have h1g : 0 ≤ 1 - γ ^ 2 := by rcases hγ with ⟨hlo, hhi⟩; nlinarith
  have hβ_sq : Real.sqrt (1 - γ ^ 2) ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt h1g
  have hgh_ne : g * h₀ ≠ 0 := (mul_pos hg hh₀).ne'
  rw [firstOrderEigenvalueShift_fin_three]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add]
  have hM : ∑ i : Fin 3, minorEntry (saintVenantDirA g h₀ γ) i i = -(g * h₀) := by
    rw [sum_minorEntry_diag_fin_three]
    simp only [saintVenantDirA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      saintVenantMatrixA_apply, saintVenantMatrixB_apply]
    norm_num [Fin.ext_iff]
    calc -(γ * (γ * (g * h₀))) + -(Real.sqrt (1 - γ ^ 2) * (Real.sqrt (1 - γ ^ 2) * (g * h₀)))
        = -(γ ^ 2 + Real.sqrt (1 - γ ^ 2) ^ 2) * (g * h₀) := by ring
      _ = -(g * h₀) := by rw [hβ_sq]; ring
  have hcof :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * saintVenantDirC ε Δ γ i j *
          minorEntry (saintVenantDirA g h₀ γ) i j) =
        -(g * h₀ * (ε - Δ * γ * Real.sqrt (1 - γ ^ 2) ^ 3)) := by
    have hβ_mul : Real.sqrt (1 - γ ^ 2) * Real.sqrt (1 - γ ^ 2) = 1 - γ ^ 2 :=
      Real.mul_self_sqrt h1g
    have hβ_cube : Real.sqrt (1 - γ ^ 2) ^ 3 = Real.sqrt (1 - γ ^ 2) * (1 - γ ^ 2) := by
      calc Real.sqrt (1 - γ ^ 2) ^ 3 = Real.sqrt (1 - γ ^ 2) * Real.sqrt (1 - γ ^ 2) ^ 2 := by ring
        _ = Real.sqrt (1 - γ ^ 2) * (1 - γ ^ 2) := by rw [hβ_sq]
    simp only [Fin.sum_univ_three, minorEntry_def, Matrix.det_fin_two, Matrix.submatrix_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
      saintVenantDirA, saintVenantDirC, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      saintVenantMatrixA_apply, saintVenantMatrixB_apply, viscousC_apply, viscousD_apply]
    norm_num [Fin.ext_iff]
    simp only [← mul_assoc, hβ_mul]
    linear_combination -γ * g * h₀ * Δ * hβ_cube
  rw [hM, hcof]
  field_simp [hgh_ne]

/-- At the benchmark parameters ($g = 10, h_0 = 1, \Delta = 5, \gamma = 1/2, \varepsilon = 1$),
the first-order shift of the zero mode is $\lambda_{0,1} = 1 - \frac{15\sqrt{3}}{16} < 0$. -/
theorem firstOrderEigenvalueShift_saintVenant_eps_one_neg :
    firstOrderEigenvalueShift (saintVenantDirA 10 1 (1 / 2))
      (saintVenantDirC 1 5 (1 / 2)) 0 < 0 := by
  rw [firstOrderEigenvalueShift_saintVenantDir_zero (by norm_num) (by norm_num) 1 5
    ⟨by norm_num, by norm_num⟩]
  have h3_gt : (16 : ℝ) / 15 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16 / 15)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_eq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    have h34 : (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
    rw [h34, Real.sqrt_div (by norm_num), h4]
  rw [hsqrt_eq]
  have hcube : (Real.sqrt 3 / 2) ^ 3 = 3 * Real.sqrt 3 / 8 := by
    calc (Real.sqrt 3 / 2) ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 / 8 := by ring
      _ = 3 * Real.sqrt 3 / 8 := by rw [Real.sq_sqrt (by norm_num)]
  rw [hcube]
  linarith

/-- For $g = 10, h_0 = 1, \Delta = 5, \varepsilon = 1$, the 2-D viscous linearized Saint-Venant
system is **not** modally stable (oblique waves at $\gamma = 1/2$ are unstable for small $k \ne 0$).
-/
theorem not_isModallyStable2D_saintVenant_eps_one :
    ¬ IsModallyStable2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
      (viscousC 1) (viscousD 1 5) := by
  have hroot : (saintVenantDirA 10 1 (1 / 2)).charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, charpoly_fin_three_eq]
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add]
    rw [Matrix.det_fin_three]
    simp [saintVenantDirA, saintVenantMatrixA_apply, saintVenantMatrixB_apply]
  have hsep : (Polynomial.derivative (saintVenantDirA 10 1 (1 / 2)).charpoly).eval 0 ≠ 0 := by
    rw [eval_derivative_charpoly_fin_three, sum_minorEntry_diag_fin_three]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add, saintVenantDirA,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, saintVenantMatrixA_apply,
      saintVenantMatrixB_apply]
    norm_num [Fin.ext_iff]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : Real.sqrt 4 ^ 2 = 4 := Real.sq_sqrt (by norm_num)
    intro hzero
    have hmul : (-(5 / 2 : ℝ) + -(Real.sqrt 3 / Real.sqrt 4 * (Real.sqrt 3 / Real.sqrt 4 * 10))) *
        Real.sqrt 4 ^ 2 = 0 := by rw [hzero, zero_mul]
    have h4_ne : Real.sqrt 4 ≠ 0 := by positivity
    have hcalc : (-(5 / 2 : ℝ) + -(Real.sqrt 3 / Real.sqrt 4 * (Real.sqrt 3 / Real.sqrt 4 * 10))) *
        Real.sqrt 4 ^ 2 = -(5 / 2 : ℝ) * Real.sqrt 4 ^ 2 - 10 * Real.sqrt 3 ^ 2 := by
      field_simp [h4_ne]; ring
    linarith
  obtain ⟨ω_branch, k₀, hk₀, _, hspec, _, htend⟩ :=
    exists_long_wavelength_dispersion_branch (saintVenantDirA 10 1 (1 / 2))
      (saintVenantDirC 1 5 (1 / 2)) hroot hsep
  have hshift_pos : 0 < -firstOrderEigenvalueShift (saintVenantDirA 10 1 (1 / 2))
      (saintVenantDirC 1 5 (1 / 2)) 0 :=
    neg_pos.mpr firstOrderEigenvalueShift_saintVenant_eps_one_neg
  have hev := (tendsto_order.mp htend).1 0 hshift_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let k : ℝ := min (k₀ / 2) (δ / 2)
  have hk_pos : 0 < k := lt_min (half_pos hk₀) (half_pos hδ_pos)
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hk_lt_k0 : |k| < k₀ := by
    rw [abs_of_pos hk_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hk₀)
  have hk_lt_δ : dist k 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hk_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hre_div_pos : 0 < (ω_branch k).re / k ^ 2 := hδ hk_lt_δ hk_ne
  have hre_pos : 0 < (ω_branch k).re :=
    (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hk_ne)).mp hre_div_pos
  have hmem : ω_branch k ∈ spectrum ℂ
      (stabilityOp2DDir (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
        (viscousC 1) (viscousD 1 5) k (1 / 2)) := by
    rw [stabilityOp2DDir_saintVenant_eq_stabilityOp1D _ _ _ _ _ ⟨by norm_num, by norm_num⟩,
      stabilityOp1D_def]
    exact hspec k hk_lt_k0
  intro hstab
  exact not_le.mpr hre_pos
    (hstab (k * (1 / 2)) (k * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) (ω_branch k) hmem)

/-- In the unstable regime ($g = 10, h_0 = 1, \Delta = 5, \varepsilon = 1$), there exists a
$C^\infty$-smooth real-valued solution to the 2-D viscous linearized Saint-Venant system whose
amplitude grows exponentially in time without bound. -/
theorem exists_exp_growth_saintVenant_eps_one :
    ∃ (u : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (i : Fin 3) (c : ℝ),
      0 < c ∧
      IsSolutionConvectionDiffusion2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
        (viscousC 1) (viscousD 1 5) u ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) ∧
      (∀ T : ℝ, ∃ t ≥ T, Real.exp (c * t) ≤ |u 0 0 t i|) ∧
      (∀ M T : ℝ, ∃ t ≥ T, M ≤ |u 0 0 t i|) := by
  have hunstab := not_isModallyStable2D_saintVenant_eps_one
  rw [isModallyStable2D_iff] at hunstab
  push Not at hunstab
  obtain ⟨kx, ky, ω, hω, hpos⟩ := hunstab
  obtain ⟨u, i, hsol, hcont, hreach, hgrow⟩ :=
    exists_realSolution_exp_growth_of_mem_spectrum hω hpos
  exact ⟨u, i, ω.re, hpos, hsol, hcont, hreach, hgrow⟩

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm]
  exact Complex.mul_conj z

/-- In the stable regime ($g = 10, h_0 = 1, \Delta = 5, \varepsilon = 5$), the 2-D viscous
linearized Saint-Venant system is strictly modally stable across **all** nonzero wavevectors
$(k_x, k_y) \ne (0, 0)$ (and in particular along $\gamma = 1/2$ for all $k \ne 0$). -/
theorem isStrictlyModallyStable2D_saintVenant_eps_five :
    IsStrictlyModallyStable2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
      (viscousC 5) (viscousD 5 5) := by
  intro kx ky hne ω hω
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hω
  obtain ⟨u, hu⟩ := hω.exists_hasEigenvector
  have heig : stabilityOp2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
      (viscousC 5) (viscousD 5 5) kx ky *ᵥ u = ω • u := hu.apply_eq_smul
  let E : ℝ := 10 * Complex.normSq (u 0) + Complex.normSq (u 1) + Complex.normSq (u 2)
  have hE_pos : 0 < E := by
    have h012 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra h0; push Not at h0; apply hu.2; ext i; fin_cases i <;> simp [h0]
    rcases h012 with h0 | h1 | h2
    · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (u 1), Complex.normSq_nonneg (u 2)]
    · linarith [Complex.normSq_nonneg (u 0), Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (u 2)]
    · linarith [Complex.normSq_nonneg (u 0), Complex.normSq_nonneg (u 1), Complex.normSq_pos.mpr h2]
  let Q : ℂ :=
    10 * star (u 0) * ((stabilityOp2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
      (viscousC 5) (viscousD 5 5) kx ky *ᵥ u) 0) +
    star (u 1) * ((stabilityOp2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
      (viscousC 5) (viscousD 5 5) kx ky *ᵥ u) 1) +
    star (u 2) * ((stabilityOp2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
      (viscousC 5) (viscousD 5 5) kx ky *ᵥ u) 2)
  have hQ_eig : Q.re = ω.re * E := by
    have hQ_eq : Q = ω * (E : ℂ) := by
      dsimp only [Q, E]
      rw [heig]
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      have h0 : star (u 0) * (ω * u 0) = ω * (Complex.normSq (u 0) : ℂ) := by
        rw [← mul_assoc, mul_comm (star (u 0)) ω, mul_assoc, star_mul_self_eq_normSq]
      have h1 : star (u 1) * (ω * u 1) = ω * (Complex.normSq (u 1) : ℂ) := by
        rw [← mul_assoc, mul_comm (star (u 1)) ω, mul_assoc, star_mul_self_eq_normSq]
      have h2 : star (u 2) * (ω * u 2) = ω * (Complex.normSq (u 2) : ℂ) := by
        rw [← mul_assoc, mul_comm (star (u 2)) ω, mul_assoc, star_mul_self_eq_normSq]
      calc 10 * star (u 0) * (ω * u 0) + star (u 1) * (ω * u 1) + star (u 2) * (ω * u 2)
          = 10 * (star (u 0) * (ω * u 0)) + star (u 1) * (ω * u 1) +
              star (u 2) * (ω * u 2) := by ring
        _ = 10 * (ω * (Complex.normSq (u 0) : ℂ)) + ω * (Complex.normSq (u 1) : ℂ) +
              ω * (Complex.normSq (u 2) : ℂ) := by rw [h0, h1, h2]
        _ = ω * (10 * (Complex.normSq (u 0) : ℂ) + (Complex.normSq (u 1) : ℂ) +
              (Complex.normSq (u 2) : ℂ)) := by ring
    rw [hQ_eq]; simp
  have hQ_expand :
      Q.re = -5 * (kx ^ 2 + ky ^ 2) * E -
        5 * ky ^ 2 * (star (u 2) * u 0 + star (u 2) * u 1).re := by
    have h0 : (stabilityOp2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
        (viscousC 5) (viscousD 5 5) kx ky *ᵥ u) 0 =
        -(Complex.I * kx * u 1) - Complex.I * ky * u 2 -
          5 * ((kx : ℂ) ^ 2 + (ky : ℂ) ^ 2) * u 0 := by
      simp [mulVec, dotProduct, Fin.sum_univ_three, stabilityOp2D_apply,
        saintVenantMatrixA_apply, saintVenantMatrixB_apply, viscousC_apply, viscousD_apply]; ring
    have h1 : (stabilityOp2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
        (viscousC 5) (viscousD 5 5) kx ky *ᵥ u) 1 =
        -(10 * Complex.I * kx * u 0) - 5 * ((kx : ℂ) ^ 2 + (ky : ℂ) ^ 2) * u 1 := by
      simp [mulVec, dotProduct, Fin.sum_univ_three, stabilityOp2D_apply,
        saintVenantMatrixA_apply, saintVenantMatrixB_apply, viscousC_apply, viscousD_apply]; ring
    have h2 : (stabilityOp2D (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1)
        (viscousC 5) (viscousD 5 5) kx ky *ᵥ u) 2 =
        -(10 * Complex.I * ky * u 0) - 5 * (ky : ℂ) ^ 2 * u 0 - 5 * (ky : ℂ) ^ 2 * u 1 -
          5 * ((kx : ℂ) ^ 2 + (ky : ℂ) ^ 2) * u 2 := by
      simp [mulVec, dotProduct, Fin.sum_univ_three, stabilityOp2D_apply,
        saintVenantMatrixA_apply, saintVenantMatrixB_apply, viscousC_apply, viscousD_apply]; ring
    have hcx : (10 * star (u 0) * (-(Complex.I * (kx : ℂ) * u 1)) +
        star (u 1) * (-(10 * Complex.I * (kx : ℂ) * u 0))).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    have hcy : (10 * star (u 0) * (-(Complex.I * (ky : ℂ) * u 2)) +
        star (u 2) * (-(10 * Complex.I * (ky : ℂ) * u 0))).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    have hsplit :
        Q = (10 * star (u 0) * (-(Complex.I * (kx : ℂ) * u 1)) +
              star (u 1) * (-(10 * Complex.I * (kx : ℂ) * u 0))) +
            (10 * star (u 0) * (-(Complex.I * (ky : ℂ) * u 2)) +
              star (u 2) * (-(10 * Complex.I * (ky : ℂ) * u 0))) -
            5 * ((kx : ℂ) ^ 2 + (ky : ℂ) ^ 2) *
              (10 * (star (u 0) * u 0) + star (u 1) * u 1 + star (u 2) * u 2) -
            5 * (ky : ℂ) ^ 2 * (star (u 2) * u 0 + star (u 2) * u 1) := by
      dsimp only [Q]; rw [h0, h1, h2]; ring
    rw [hsplit, Complex.sub_re, Complex.sub_re, Complex.add_re, hcx, hcy,
      star_mul_self_eq_normSq, star_mul_self_eq_normSq, star_mul_self_eq_normSq]
    dsimp only [E]
    simp [sq]
  have hk2_pos : 0 < kx ^ 2 + ky ^ 2 := by
    rcases hne with hkx | hky
    · linarith [sq_pos_of_ne_zero hkx, sq_nonneg ky]
    · linarith [sq_nonneg kx, sq_pos_of_ne_zero hky]
  have hcross_bound :
      |(star (u 2) * u 0 + star (u 2) * u 1).re| ≤
        (5 / 2 : ℝ) * Complex.normSq (u 0) + (1 / 2 : ℝ) * Complex.normSq (u 1) +
          (3 / 5 : ℝ) * Complex.normSq (u 2) := by
    have h1 : |(star (u 2) * u 0 + star (u 2) * u 1).re| ≤
        ‖u 2‖ * ‖u 0‖ + ‖u 2‖ * ‖u 1‖ := by
      calc |(star (u 2) * u 0 + star (u 2) * u 1).re|
          ≤ ‖star (u 2) * u 0 + star (u 2) * u 1‖ := Complex.abs_re_le_norm _
        _ ≤ ‖star (u 2) * u 0‖ + ‖star (u 2) * u 1‖ := norm_add_le _ _
        _ = ‖u 2‖ * ‖u 0‖ + ‖u 2‖ * ‖u 1‖ := by simp
    have h2 : ‖u 2‖ * ‖u 0‖ ≤ (5 / 2 : ℝ) * ‖u 0‖ ^ 2 + (1 / 10 : ℝ) * ‖u 2‖ ^ 2 := by
      nlinarith [sq_nonneg (5 * ‖u 0‖ - ‖u 2‖)]
    have h3 : ‖u 2‖ * ‖u 1‖ ≤ (1 / 2 : ℝ) * ‖u 1‖ ^ 2 + (1 / 2 : ℝ) * ‖u 2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u 1‖ - ‖u 2‖)]
    simp only [Complex.normSq_eq_norm_sq]
    linarith
  have hcross_lt :
      5 * ky ^ 2 * |(star (u 2) * u 0 + star (u 2) * u 1).re| < 5 * (kx ^ 2 + ky ^ 2) * E := by
    have hsub_lt : (5 / 2 : ℝ) * Complex.normSq (u 0) + (1 / 2 : ℝ) * Complex.normSq (u 1) +
        (3 / 5 : ℝ) * Complex.normSq (u 2) < E := by
      dsimp only [E]
      linarith [Complex.normSq_nonneg (u 0), Complex.normSq_nonneg (u 1),
        Complex.normSq_nonneg (u 2)]
    have hky_le : ky ^ 2 ≤ kx ^ 2 + ky ^ 2 := le_add_of_nonneg_left (sq_nonneg kx)
    have h5ky_nn : 0 ≤ 5 * ky ^ 2 := by positivity
    calc 5 * ky ^ 2 * |(star (u 2) * u 0 + star (u 2) * u 1).re|
        ≤ 5 * ky ^ 2 * ((5 / 2 : ℝ) * Complex.normSq (u 0) + (1 / 2 : ℝ) * Complex.normSq (u 1) +
            (3 / 5 : ℝ) * Complex.normSq (u 2)) :=
          mul_le_mul_of_nonneg_left hcross_bound h5ky_nn
      _ ≤ 5 * (kx ^ 2 + ky ^ 2) * ((5 / 2 : ℝ) * Complex.normSq (u 0) +
            (1 / 2 : ℝ) * Complex.normSq (u 1) + (3 / 5 : ℝ) * Complex.normSq (u 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by
            linarith [Complex.normSq_nonneg (u 0), Complex.normSq_nonneg (u 1),
              Complex.normSq_nonneg (u 2)])
      _ < 5 * (kx ^ 2 + ky ^ 2) * E :=
          mul_lt_mul_of_pos_left hsub_lt (by positivity)
  have hQ_neg : Q.re < 0 := by
    have habs : (star (u 2) * u 0 + star (u 2) * u 1).re ≥
        -|(star (u 2) * u 0 + star (u 2) * u 1).re| := neg_abs_le _
    have h5ky_nn : 0 ≤ 5 * ky ^ 2 := by positivity
    nlinarith
  rw [hQ_eig] at hQ_neg
  exact (mul_neg_iff.mp hQ_neg).resolve_left (fun h ↦ not_lt.mpr hE_pos.le h.2) |>.1

end ObliqueInstabilityAndStability

end Papers.arxiv_2405_04214
