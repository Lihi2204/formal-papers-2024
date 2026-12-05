module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Syed A. Shah, Anatoly
   Zlotnik, Andrei Piryatinski, "Robust Quantum Gate Preparation in Open Environments",
   arXiv:2410.01161v2, https://arxiv.org/abs/2410.01161v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Legendre Polynomial Expansion and Galerkin Bilinear State-Space System

Formalizes the uncertainty parameterization and orthogonal polynomial Galerkin projection of
Baker, Shah, Zlotnik, and Piryatinski:
1. Affine parameter mappings $\alpha(a) = \underline{\alpha}a + \overline{\alpha}$ and
   $\beta(b) = \underline{\beta}b + \overline{\beta}$ from $[-1, 1]$ onto compact uncertainty
   intervals $[\alpha_{\min}, \alpha_{\max}]$ and $[\beta_{\min}, \beta_{\max}]$.
2. Normalized Legendre basis polynomials $L_p(s) = \sqrt{\frac{2p+1}{2}} P_p(s)$ on $[-1, 1]$,
   their $L^2([-1, 1])$ orthonormality $\int_{-1}^1 L_p(s) L_q(s)\,ds = \delta_{p,q}$, and their
   symmetric three-term Bonnet recurrence $s L_p(s) = c_{p-1} L_{p-1}(s) + c_p L_{p+1}(s)$ with
   $c_p = (p+1)/\sqrt{(2p+3)(2p+1)}$.
3. Symmetric tridiagonal Jacobi–Legendre matrices $C_\alpha, C_\beta$, Kronecker-product
   system matrices $A = C_\alpha \otimes I_{N_\beta+1} \otimes \mathcal{A}$ and
   $B_n^m = I_{N_\alpha+1} \otimes C_\beta \otimes \mathcal{B}_n^m$, the bivariate $L^2([-1,1]^2)$
   Galerkin projection theorem, and the deterministic reduction at $N_\alpha = N_\beta = 0$.

## Main declarations

- `Papers.«arxiv-2410.01161».paramMid`, `paramHalfWidth`, `affineParamMap`,
  `affineParamMap_neg_one`, `affineParamMap_one`, `affineParamMap_mem_Icc`: affine parameter
  interval maps.
- `Papers.«arxiv-2410.01161».stdLegendreBasis`, `legendreRecCoeff`, `legendreRecCoeff_eq`,
  `mul_stdLegendreBasis`, `affineParamMap_mul_stdLegendreBasis`, `integral_stdLegendreBasis_mul`:
  $L^2([-1, 1])$-orthonormal Legendre basis and three-term recurrence.
- `Papers.«arxiv-2410.01161».legendreTridiagMat`, `legendreTridiagMat_isSymm`,
  `legendreTridiagMat_diag`, `legendreTridiagMat_succ_right`, `legendreTridiagMat_succ_left`,
  `legendreTridiagMat_eq_zero_of_one_lt_abs_sub`, `legendreTridiagMat_zero`: symmetric tridiagonal
  Legendre multiplication matrices $C_\xi$.
- `Papers.«arxiv-2410.01161».GalerkinIdx`, `galerkinDriftMat`, `galerkinCtrlMat`,
  `galerkinDriftMat_eq_rightAssoc`, `galerkinCtrlMat_eq_rightAssoc`,
  `galerkin_projection_bilinear_rhs`, `singletonGalerkinEquiv`,
  `galerkinDriftMat_zero_zero`, `galerkinCtrlMat_zero_zero`: tensor-product Galerkin bilinear
  system and nominal singleton reduction.

## Source correspondence

- `ACC2024.tex`, Section `\label{sec:motion_eqs}`, Subsection
  "Integrating the Robust Parameters" (`\label{eq:domain_transformations}`,
  `\label{eq:Leg_expansion}`, `\label{eq:expansion_coefficients}`,
  `\label{eq:truncated_series}`, `\label{eq:bilinear_ODE}`).

-/

@[expose] public section

open Matrix Polynomial MeasureTheory TauCeti.Probability
open scoped Kronecker Interval

namespace Papers.arxiv_2410_01161

/-! ### 1. Affine Parameter Domain Transformations -/

/-- Midpoint $\overline{\xi} = (\xi_{\max} + \xi_{\min}) / 2$ of an uncertainty interval
$[\xi_{\min}, \xi_{\max}]$. -/
noncomputable def paramMid (ξMin ξMax : ℝ) : ℝ :=
  (ξMax + ξMin) / 2

/-- Half-width $\underline{\xi} = (\xi_{\max} - \xi_{\min}) / 2$ of an uncertainty interval
$[\xi_{\min}, \xi_{\max}]$. -/
noncomputable def paramHalfWidth (ξMin ξMax : ℝ) : ℝ :=
  (ξMax - ξMin) / 2

/-- Unfolding lemma for `paramMid`. -/
theorem paramMid_def (ξMin ξMax : ℝ) : paramMid ξMin ξMax = (ξMax + ξMin) / 2 := rfl

/-- Unfolding lemma for `paramHalfWidth`. -/
theorem paramHalfWidth_def (ξMin ξMax : ℝ) :
    paramHalfWidth ξMin ξMax = (ξMax - ξMin) / 2 := rfl

/-- Affine transformation $\xi(s) = \underline{\xi} s + \overline{\xi}$ mapping $[-1, 1]$ onto
$[\xi_{\min}, \xi_{\max}]$. -/
noncomputable def affineParamMap (ξMin ξMax s : ℝ) : ℝ :=
  paramHalfWidth ξMin ξMax * s + paramMid ξMin ξMax

@[simp]
theorem affineParamMap_neg_one (ξMin ξMax : ℝ) :
    affineParamMap ξMin ξMax (-1) = ξMin := by
  simp only [affineParamMap, paramHalfWidth, paramMid]; ring

@[simp]
theorem affineParamMap_one (ξMin ξMax : ℝ) :
    affineParamMap ξMin ξMax 1 = ξMax := by
  simp only [affineParamMap, paramHalfWidth, paramMid]; ring

@[simp]
theorem affineParamMap_zero (ξMin ξMax : ℝ) :
    affineParamMap ξMin ξMax 0 = paramMid ξMin ξMax := by
  simp [affineParamMap]

/-- For $\xi_{\min} \le \xi_{\max}$ and $s \in [-1, 1]$, $\xi(s)$ lies in
$[\xi_{\min}, \xi_{\max}]$. -/
theorem affineParamMap_mem_Icc {ξMin ξMax s : ℝ} (hξ : ξMin ≤ ξMax) (hs : s ∈ Set.Icc (-1) 1) :
    affineParamMap ξMin ξMax s ∈ Set.Icc ξMin ξMax := by
  have hw : 0 ≤ paramHalfWidth ξMin ξMax := by simp only [paramHalfWidth]; linarith
  have h1 : ξMin ≤ affineParamMap ξMin ξMax s := by
    calc ξMin = affineParamMap ξMin ξMax (-1) := (affineParamMap_neg_one ξMin ξMax).symm
      _ ≤ affineParamMap ξMin ξMax s := by
        { simp only [affineParamMap]; nlinarith [hs.1] }
  have h2 : affineParamMap ξMin ξMax s ≤ ξMax := by
    calc affineParamMap ξMin ξMax s ≤ affineParamMap ξMin ξMax 1 := by
        { simp only [affineParamMap]; nlinarith [hs.2] }
      _ = ξMax := affineParamMap_one ξMin ξMax
  exact ⟨h1, h2⟩

/-! ### 2. Normalized Legendre Basis Polynomials on `[-1, 1]` -/

/-- Normalized Legendre polynomial $L_p(s) = \sqrt{\frac{2p+1}{2}} P_p(s)$ satisfying
$\int_{-1}^1 L_p(s) L_q(s)\,ds = \delta_{p,q}$. -/
noncomputable def stdLegendreBasis (p : ℕ) (s : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * probLegendreFun (-1) 1 p s

/-- Three-term Legendre recurrence coefficient
$c_p = \frac{p + 1}{\sqrt{(2p + 3)(2p + 1)}}$. -/
noncomputable def legendreRecCoeff (p : ℕ) : ℝ :=
  probLegendreRecCoeff (-1) 1 p

/-- Explicit radical formula $c_p = \frac{p + 1}{\sqrt{(2p + 1)(2p + 3)}}$. -/
theorem legendreRecCoeff_eq (p : ℕ) :
    legendreRecCoeff p = (p + 1 : ℝ) / Real.sqrt ((2 * p + 1 : ℝ) * (2 * p + 3 : ℝ)) := by
  simp [legendreRecCoeff, probLegendreRecCoeff_def]

/-- Strict positivity of the Legendre recurrence coefficient $c_p > 0$. -/
theorem legendreRecCoeff_pos (p : ℕ) : 0 < legendreRecCoeff p :=
  probLegendreRecCoeff_pos (by norm_num : (-1 : ℝ) < 1) p

/-- Degree-0 normalized Legendre polynomial $L_0(s) = 1 / \sqrt{2}$. -/
@[simp]
theorem stdLegendreBasis_zero (s : ℝ) : stdLegendreBasis 0 s = 1 / Real.sqrt 2 := by
  simp [stdLegendreBasis, probLegendreFun_zero]

/-- Degree-1 normalized Legendre polynomial $L_1(s) = \sqrt{3 / 2} \, s$. -/
theorem stdLegendreBasis_one (s : ℝ) : stdLegendreBasis 1 s = Real.sqrt (3 / 2) * s := by
  rw [stdLegendreBasis, probLegendreFun_one]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  rw [Real.sqrt_div h3]
  field_simp
  ring

/-- Three-term Bonnet multiplication recurrence on $[-1, 1]$:
$$s L_p(s) = c_{p-1} L_{p-1}(s) + c_p L_{p+1}(s)$$
(with the $p = 0$ lower term omitted). -/
theorem mul_stdLegendreBasis (p : ℕ) (s : ℝ) :
    s * stdLegendreBasis p s =
      (if p = 0 then 0 else legendreRecCoeff (p - 1) * stdLegendreBasis (p - 1) s) +
        legendreRecCoeff p * stdLegendreBasis (p + 1) s := by
  have h := mul_probLegendreFun (by norm_num : (-1 : ℝ) ≠ 1) p s
  simp only [stdLegendreBasis, legendreRecCoeff, neg_add_cancel, zero_div, zero_mul, add_zero]
    at h ⊢
  calc s * ((1 / Real.sqrt 2) * probLegendreFun (-1) 1 p s)
      = (1 / Real.sqrt 2) * (s * probLegendreFun (-1) 1 p s) := by ring
    _ = (1 / Real.sqrt 2) * ((if p = 0 then 0 else probLegendreRecCoeff (-1) 1 (p - 1) *
          probLegendreFun (-1) 1 (p - 1) s) +
        probLegendreRecCoeff (-1) 1 p * probLegendreFun (-1) 1 (p + 1) s) := by rw [h]
    _ = (if p = 0 then 0 else probLegendreRecCoeff (-1) 1 (p - 1) *
          ((1 / Real.sqrt 2) * probLegendreFun (-1) 1 (p - 1) s)) +
        probLegendreRecCoeff (-1) 1 p *
          ((1 / Real.sqrt 2) * probLegendreFun (-1) 1 (p + 1) s) := by
      split_ifs <;> ring

/-- Multiplication of $L_p(s)$ by the affine parameter $\xi(s) = \underline{\xi}s + \overline{\xi}$:
$$\xi(s) L_p(s) = \underline{\xi} c_{p-1} L_{p-1}(s) + \overline{\xi} L_p(s) +
\underline{\xi} c_p L_{p+1}(s).$$ -/
theorem affineParamMap_mul_stdLegendreBasis (ξMin ξMax : ℝ) (p : ℕ) (s : ℝ) :
    affineParamMap ξMin ξMax s * stdLegendreBasis p s =
      (if p = 0 then 0 else paramHalfWidth ξMin ξMax * legendreRecCoeff (p - 1) *
        stdLegendreBasis (p - 1) s) +
      paramMid ξMin ξMax * stdLegendreBasis p s +
      paramHalfWidth ξMin ξMax * legendreRecCoeff p * stdLegendreBasis (p + 1) s := by
  have hmul := mul_stdLegendreBasis p s
  calc affineParamMap ξMin ξMax s * stdLegendreBasis p s
      = paramHalfWidth ξMin ξMax * (s * stdLegendreBasis p s) +
          paramMid ξMin ξMax * stdLegendreBasis p s := by
        simp only [affineParamMap]; ring
    _ = _ := by rw [hmul]; split_ifs <;> ring

/-- Continuity of `stdLegendreBasis p` on `ℝ`. -/
theorem continuous_stdLegendreBasis (p : ℕ) : Continuous (stdLegendreBasis p) :=
  continuous_const.mul (continuous_probLegendreFun (-1) 1 p)

/-- **$L^2([-1, 1])$ Orthonormality** of `stdLegendreBasis`:
$$\int_{-1}^1 L_p(s) L_q(s) \, ds = \delta_{p,q}.$$ -/
theorem integral_stdLegendreBasis_mul (p q : ℕ) :
    ∫ s in (-1 : ℝ)..1, stdLegendreBasis p s * stdLegendreBasis q s =
      if p = q then 1 else 0 := by
  have horth := integral_probLegendreFun_mul_uniformMeasure (by norm_num : (-1 : ℝ) < 1) p q
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul] at horth
  have h2 : (1 : ℝ) - (-1) = 2 := by norm_num
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (2 : ℝ)⁻¹ := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hfun : (fun s : ℝ ↦ stdLegendreBasis p s * stdLegendreBasis q s) =
      fun s : ℝ ↦ ((1 : ℝ) - (-1))⁻¹ *
        (probLegendreFun (-1) 1 p s * probLegendreFun (-1) 1 q s) := by
    ext s
    simp only [stdLegendreBasis, h2]
    calc (1 / Real.sqrt 2) * probLegendreFun (-1) 1 p s *
          ((1 / Real.sqrt 2) * probLegendreFun (-1) 1 q s)
        = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) *
            (probLegendreFun (-1) 1 p s * probLegendreFun (-1) 1 q s) := by ring
      _ = (2 : ℝ)⁻¹ * (probLegendreFun (-1) 1 p s * probLegendreFun (-1) 1 q s) := by rw [hsq]
  rw [hfun, intervalIntegral.integral_const_mul, horth]

/-! ### 3. Symmetric Tridiagonal Jacobi–Legendre Matrices and Kronecker System -/

/-- Symmetric tridiagonal matrix $C_\xi \in M_{N+1}(\mathbb{R})$ with diagonal $\overline{\xi}$
and sub/super-diagonal $\underline{\xi} c_p$:
$$C_\xi = \overline{\xi} I_{N+1} + \underline{\xi} J_{N+1}.$$ -/
noncomputable def legendreTridiagMat (N : ℕ) (ξMin ξMax : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  paramMid ξMin ξMax • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
    paramHalfWidth ξMin ξMax •
      Matrix.of fun p q : Fin (N + 1) ↦ probLegendreCoordMatrix (-1) 1 p.1 q.1

/-- Symmetry $C_\xi^\top = C_\xi$ of the tridiagonal Legendre matrix. -/
theorem legendreTridiagMat_isSymm (N : ℕ) (ξMin ξMax : ℝ) :
    (legendreTridiagMat N ξMin ξMax).IsSymm := by
  ext p q
  simp [legendreTridiagMat, Matrix.one_apply, eq_comm, probLegendreCoordMatrix_comm (-1) 1 q.1 p.1]

/-- Diagonal entry $(C_\xi)_{p,p} = \overline{\xi}$. -/
theorem legendreTridiagMat_diag (N : ℕ) (ξMin ξMax : ℝ) (p : Fin (N + 1)) :
    legendreTridiagMat N ξMin ξMax p p = paramMid ξMin ξMax := by
  simp [legendreTridiagMat, probLegendreCoordMatrix_diag (by norm_num : (-1 : ℝ) < 1) p.1]

/-- Superdiagonal entry $(C_\xi)_{p, p+1} = \underline{\xi} c_p$. -/
theorem legendreTridiagMat_succ_right (N : ℕ) (ξMin ξMax : ℝ) (p : ℕ) (hp : p + 1 < N + 1) :
    legendreTridiagMat N ξMin ξMax ⟨p, by omega⟩ ⟨p + 1, hp⟩ =
      paramHalfWidth ξMin ξMax * legendreRecCoeff p := by
  have hne : (⟨p, by omega⟩ : Fin (N + 1)) ≠ ⟨p + 1, hp⟩ := by simp
  simp [legendreTridiagMat, hne,
    probLegendreCoordMatrix_succ_right (by norm_num : (-1 : ℝ) < 1) p, legendreRecCoeff]

/-- Subdiagonal entry $(C_\xi)_{p+1, p} = \underline{\xi} c_p$. -/
theorem legendreTridiagMat_succ_left (N : ℕ) (ξMin ξMax : ℝ) (p : ℕ) (hp : p + 1 < N + 1) :
    legendreTridiagMat N ξMin ξMax ⟨p + 1, hp⟩ ⟨p, by omega⟩ =
      paramHalfWidth ξMin ξMax * legendreRecCoeff p := by
  have hsym := congrFun (congrFun (legendreTridiagMat_isSymm N ξMin ξMax) ⟨p, by omega⟩) ⟨p + 1, hp⟩
  simpa using hsym.trans (legendreTridiagMat_succ_right N ξMin ξMax p hp)

/-- Tridiagonal sparsity: $(C_\xi)_{p,q} = 0$ whenever $|p - q| > 1$. -/
theorem legendreTridiagMat_eq_zero_of_one_lt_abs_sub (N : ℕ) (ξMin ξMax : ℝ)
    {p q : Fin (N + 1)} (h : 1 < |(p.1 : ℤ) - q.1|) :
    legendreTridiagMat N ξMin ξMax p q = 0 := by
  have hne : p ≠ q := fun hpq ↦ by subst hpq; simp at h
  simp [legendreTridiagMat, hne,
    probLegendreCoordMatrix_eq_zero_of_one_lt_abs_sub (by norm_num : (-1 : ℝ) < 1) h]

/-- At truncation order $N = 0$, $C_\xi$ reduces to the $1 \times 1$ scalar matrix
$\overline{\xi} I_1$. -/
theorem legendreTridiagMat_zero (ξMin ξMax : ℝ) :
    legendreTridiagMat 0 ξMin ξMax =
      paramMid ξMin ξMax • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext p q
  fin_cases p; fin_cases q
  simp [legendreTridiagMat, probLegendreCoordMatrix_diag (by norm_num : (-1 : ℝ) < 1) 0]

/-- Tensor-product Galerkin index type `(Fin (Nα + 1) × Fin (Nβ + 1)) × ι` stacking mode
vectors $\vec{x}_{p,q} \in \mathbb{R}^\iota$. -/
abbrev GalerkinIdx (Nα Nβ : ℕ) (ι : Type*) :=
  (Fin (Nα + 1) × Fin (Nβ + 1)) × ι

/-- Expanded drift matrix $A = (C_\alpha \otimes I_{N_\beta + 1}) \otimes \mathcal{A}$ in
`ACC2024.tex` (`\label{eq:bilinear_ODE}`). -/
noncomputable def galerkinDriftMat (Nα Nβ : ℕ) (αMin αMax : ℝ) {ι : Type*} (𝒜 : Matrix ι ι ℝ) :
    Matrix (GalerkinIdx Nα Nβ ι) (GalerkinIdx Nα Nβ ι) ℝ :=
  ((legendreTridiagMat Nα αMin αMax) ⊗ₖ
    (1 : Matrix (Fin (Nβ + 1)) (Fin (Nβ + 1)) ℝ)) ⊗ₖ 𝒜

/-- Expanded control matrix $B_n^m = (I_{N_\alpha + 1} \otimes C_\beta) \otimes \mathcal{B}_n^m$
in `ACC2024.tex` (`\label{eq:bilinear_ODE}`). -/
noncomputable def galerkinCtrlMat (Nα Nβ : ℕ) (βMin βMax : ℝ) {ι : Type*} (ℬ : Matrix ι ι ℝ) :
    Matrix (GalerkinIdx Nα Nβ ι) (GalerkinIdx Nα Nβ ι) ℝ :=
  ((1 : Matrix (Fin (Nα + 1)) (Fin (Nα + 1)) ℝ) ⊗ₖ
    (legendreTridiagMat Nβ βMin βMax)) ⊗ₖ ℬ

/-- Right-associated Kronecker form $C_\alpha \otimes (I_{N_\beta + 1} \otimes \mathcal{A})$
matching the source notation. -/
theorem galerkinDriftMat_eq_rightAssoc (Nα Nβ : ℕ) (αMin αMax : ℝ) {ι : Type*}
    (𝒜 : Matrix ι ι ℝ) :
    Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
        (galerkinDriftMat Nα Nβ αMin αMax 𝒜) =
      (legendreTridiagMat Nα αMin αMax) ⊗ₖ
        ((1 : Matrix (Fin (Nβ + 1)) (Fin (Nβ + 1)) ℝ) ⊗ₖ 𝒜) :=
  kroneckerMap_assoc₁ _ _ _ _ _ _ _ mul_assoc

/-- Right-associated Kronecker form $I_{N_\alpha + 1} \otimes (C_\beta \otimes \mathcal{B})$
matching the source notation. -/
theorem galerkinCtrlMat_eq_rightAssoc (Nα Nβ : ℕ) (βMin βMax : ℝ) {ι : Type*}
    (ℬ : Matrix ι ι ℝ) :
    Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
        (galerkinCtrlMat Nα Nβ βMin βMax ℬ) =
      (1 : Matrix (Fin (Nα + 1)) (Fin (Nα + 1)) ℝ) ⊗ₖ
        ((legendreTridiagMat Nβ βMin βMax) ⊗ₖ ℬ) :=
  kroneckerMap_assoc₁ _ _ _ _ _ _ _ mul_assoc

/-! ### 4. Bivariate Legendre-Galerkin Projection and Deterministic Reduction -/

/-- Truncated bivariate Legendre polynomial expansion
$$\vec{X}_{N_\alpha, N_\beta}(a, b) = \sum_{p=0}^{N_\alpha} \sum_{q=0}^{N_\beta}
\vec{x}_{p,q} L_p(a) L_q(b).$$ -/
noncomputable def truncatedLegendreState {Nα Nβ : ℕ} {ι : Type*}
    (x : GalerkinIdx Nα Nβ ι → ℝ) (a b : ℝ) (r : ι) : ℝ :=
  ∑ p : Fin (Nα + 1), ∑ q : Fin (Nβ + 1),
    x ((p, q), r) * stdLegendreBasis p.1 a * stdLegendreBasis q.1 b

/-- Unfolding lemma for `truncatedLegendreState`. -/
theorem truncatedLegendreState_def {Nα Nβ : ℕ} {ι : Type*}
    (x : GalerkinIdx Nα Nβ ι → ℝ) (a b : ℝ) (r : ι) :
    truncatedLegendreState x a b r =
      ∑ p : Fin (Nα + 1), ∑ q : Fin (Nβ + 1),
        x ((p, q), r) * stdLegendreBasis p.1 a * stdLegendreBasis q.1 b := rfl

private lemma integral_affineParamMap_stdLegendreBasis_mul (ξMin ξMax : ℝ)
    {N : ℕ} (p p' : Fin (N + 1)) :
    ∫ s in (-1 : ℝ)..1,
      affineParamMap ξMin ξMax s * stdLegendreBasis p.1 s * stdLegendreBasis p'.1 s =
    legendreTridiagMat N ξMin ξMax p p' := by
  have hrec := fun s ↦ affineParamMap_mul_stdLegendreBasis ξMin ξMax p.1 s
  have hint0 : IntervalIntegrable
      (fun s ↦ (if p.1 = 0 then 0 else paramHalfWidth ξMin ξMax * legendreRecCoeff (p.1 - 1) *
        stdLegendreBasis (p.1 - 1) s) * stdLegendreBasis p'.1 s) volume (-1) 1 := by
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · simp only [hp0, ↓reduceIte, zero_mul]
      exact intervalIntegrable_const
    · simp only [hp0, ↓reduceIte]
      exact ((continuous_const.mul (continuous_stdLegendreBasis _)).mul
        (continuous_stdLegendreBasis _)).intervalIntegrable _ _
  have hint1 : IntervalIntegrable
      (fun s ↦ (paramMid ξMin ξMax * stdLegendreBasis p.1 s) * stdLegendreBasis p'.1 s)
      volume (-1) 1 :=
    ((continuous_const.mul (continuous_stdLegendreBasis _)).mul
      (continuous_stdLegendreBasis _)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun s ↦ (paramHalfWidth ξMin ξMax * legendreRecCoeff p.1 * stdLegendreBasis (p.1 + 1) s) *
        stdLegendreBasis p'.1 s) volume (-1) 1 :=
    ((continuous_const.mul (continuous_stdLegendreBasis _)).mul
      (continuous_stdLegendreBasis _)).intervalIntegrable _ _
  have hrew : (fun s ↦ affineParamMap ξMin ξMax s * stdLegendreBasis p.1 s *
      stdLegendreBasis p'.1 s) =
      fun s ↦ ((if p.1 = 0 then 0 else paramHalfWidth ξMin ξMax * legendreRecCoeff (p.1 - 1) *
        stdLegendreBasis (p.1 - 1) s) * stdLegendreBasis p'.1 s +
        (paramMid ξMin ξMax * stdLegendreBasis p.1 s) * stdLegendreBasis p'.1 s) +
        (paramHalfWidth ξMin ξMax * legendreRecCoeff p.1 * stdLegendreBasis (p.1 + 1) s) *
          stdLegendreBasis p'.1 s := by
    ext s; rw [hrec s]; ring
  rw [hrew, intervalIntegral.integral_add (hint0.add hint1) hint2,
    intervalIntegral.integral_add hint0 hint1]
  have hI0 : ∫ s in (-1 : ℝ)..1,
      (if p.1 = 0 then 0 else paramHalfWidth ξMin ξMax * legendreRecCoeff (p.1 - 1) *
        stdLegendreBasis (p.1 - 1) s) * stdLegendreBasis p'.1 s =
      if p'.1 + 1 = p.1 then paramHalfWidth ξMin ξMax * legendreRecCoeff p'.1 else 0 := by
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · simp [hp0]
    · simp only [hp0, ↓reduceIte, mul_assoc, intervalIntegral.integral_const_mul,
        integral_stdLegendreBasis_mul]
      by_cases hpp' : p'.1 + 1 = p.1
      · have hsub : p.1 - 1 = p'.1 := by omega
        simp [hpp', hsub]
      · have hne : p.1 - 1 ≠ p'.1 := by omega
        simp [hpp', hne]
  have hI1 : ∫ s in (-1 : ℝ)..1,
      (paramMid ξMin ξMax * stdLegendreBasis p.1 s) * stdLegendreBasis p'.1 s =
      if p = p' then paramMid ξMin ξMax else 0 := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul, integral_stdLegendreBasis_mul,
      Fin.ext_iff]
    split_ifs <;> ring
  have hI2 : ∫ s in (-1 : ℝ)..1,
      (paramHalfWidth ξMin ξMax * legendreRecCoeff p.1 * stdLegendreBasis (p.1 + 1) s) *
        stdLegendreBasis p'.1 s =
      if p.1 + 1 = p'.1 then paramHalfWidth ξMin ξMax * legendreRecCoeff p.1 else 0 := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul, integral_stdLegendreBasis_mul]
    split_ifs <;> ring
  rw [hI0, hI1, hI2, legendreTridiagMat, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.of_apply, probLegendreCoordMatrix_eq (by norm_num : (-1 : ℝ) < 1)]
  simp only [legendreRecCoeff]
  by_cases h1 : p = p'
  · subst h1; simp
  · have h1' : p.1 ≠ p'.1 := Fin.val_ne_of_ne h1
    by_cases h2 : p.1 + 1 = p'.1
    · simp [h1, h1', h2, show ¬(p'.1 + 1 = p.1) by omega]
    · by_cases h3 : p'.1 + 1 = p.1 <;> simp [h1, h1', h2, h3]

private lemma continuous_affineParamMap (ξMin ξMax : ℝ) : Continuous (affineParamMap ξMin ξMax) :=
  (continuous_const.mul continuous_id).add continuous_const

private lemma integral_galerkin_inner_mode {Nβ : ℕ} (βMin βMax : ℝ)
    (q q' : Fin (Nβ + 1)) (c1 c2 cX : ℝ) :
    (∫ b in (-1 : ℝ)..1,
      (c1 * (stdLegendreBasis q'.1 b * stdLegendreBasis q.1 b) +
        c2 * (affineParamMap βMin βMax b * stdLegendreBasis q'.1 b *
          stdLegendreBasis q.1 b)) * cX) =
    (c1 * (if q' = q then (1 : ℝ) else 0) +
      c2 * legendreTridiagMat Nβ βMin βMax q' q) * cX := by
  have hcont := continuous_stdLegendreBasis
  have haff := continuous_affineParamMap βMin βMax
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_stdLegendreBasis_mul q'.1 q.1,
      integral_affineParamMap_stdLegendreBasis_mul βMin βMax q' q]
    simp only [Fin.ext_iff]
  · exact (continuous_const.mul ((hcont _).mul (hcont _))).intervalIntegrable _ _
  · exact (continuous_const.mul ((haff.mul (hcont _)).mul (hcont _))).intervalIntegrable _ _

private lemma integral_galerkin_outer_mode {Nα : ℕ} (αMin αMax : ℝ)
    (p p' : Fin (Nα + 1)) (cA cB cX : ℝ) :
    (∫ a in (-1 : ℝ)..1,
      ((affineParamMap αMin αMax a * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) * cA +
        (stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) * cB) * cX) =
    (legendreTridiagMat Nα αMin αMax p' p * cA +
      (if p' = p then (1 : ℝ) else 0) * cB) * cX := by
  have hcont := continuous_stdLegendreBasis
  have haff := continuous_affineParamMap αMin αMax
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_affineParamMap_stdLegendreBasis_mul αMin αMax p' p,
      integral_stdLegendreBasis_mul p'.1 p.1]
    simp only [Fin.ext_iff]
  · exact (((haff.mul (hcont _)).mul (hcont _)).mul continuous_const).intervalIntegrable _ _
  · exact (((hcont _).mul (hcont _)).mul continuous_const).intervalIntegrable _ _

/-- **Legendre-Galerkin Bilinear ODE Projection Theorem**:
For any truncated Legendre expansion $\vec{X}(a, b) = \sum_{p=0}^{N_\alpha} \sum_{q=0}^{N_\beta}
\vec{x}_{p,q} L_p(a) L_q(b)$, projecting the parameterized bilinear right-hand side
$(\alpha(a) \mathcal{A} + \beta(b) \mathcal{B}) \vec{X}(a, b)$ onto the orthonormal basis
product $L_p(a) L_q(b)$ over $[-1, 1]^2$ yields the exact Kronecker-product matrix-vector product
$$\left(\left((C_\alpha \otimes I_{N_\beta + 1}) \otimes \mathcal{A} +
(I_{N_\alpha + 1} \otimes C_\beta) \otimes \mathcal{B}\right) \vec{x}\right)_{(p, q), r}.$$ -/
theorem galerkin_projection_bilinear_rhs {Nα Nβ : ℕ} (αMin αMax βMin βMax : ℝ)
    {ι : Type*} [Fintype ι] (𝒜 ℬ : Matrix ι ι ℝ)
    (x : GalerkinIdx Nα Nβ ι → ℝ) (p : Fin (Nα + 1)) (q : Fin (Nβ + 1)) (r : ι) :
    (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
      (((affineParamMap αMin αMax a • 𝒜 + affineParamMap βMin βMax b • ℬ) *ᵥ
        truncatedLegendreState x a b) r) * stdLegendreBasis p.1 a * stdLegendreBasis q.1 b) =
    ((galerkinDriftMat Nα Nβ αMin αMax 𝒜 +
      galerkinCtrlMat Nα Nβ βMin βMax ℬ) *ᵥ x) ((p, q), r) := by
  have hcont := continuous_stdLegendreBasis
  have haffα := continuous_affineParamMap αMin αMax
  have haffβ := continuous_affineParamMap βMin βMax
  have hinner : ∀ a : ℝ,
      (∫ b in (-1 : ℝ)..1,
        (((affineParamMap αMin αMax a • 𝒜 + affineParamMap βMin βMax b • ℬ) *ᵥ
          truncatedLegendreState x a b) r) * stdLegendreBasis p.1 a * stdLegendreBasis q.1 b) =
      ∑ idx : GalerkinIdx Nα Nβ ι,
        ((affineParamMap αMin αMax a * stdLegendreBasis idx.1.1.1 a * stdLegendreBasis p.1 a) *
          (𝒜 r idx.2 * (if idx.1.2 = q then 1 else 0)) +
        (stdLegendreBasis idx.1.1.1 a * stdLegendreBasis p.1 a) *
          (ℬ r idx.2 * legendreTridiagMat Nβ βMin βMax idx.1.2 q)) * x idx := by
    intro a
    let F : GalerkinIdx Nα Nβ ι → ℝ → ℝ :=
      fun idx b ↦
        ((affineParamMap αMin αMax a * stdLegendreBasis idx.1.1.1 a * stdLegendreBasis p.1 a) *
          𝒜 r idx.2 * (stdLegendreBasis idx.1.2.1 b * stdLegendreBasis q.1 b) +
        (stdLegendreBasis idx.1.1.1 a * stdLegendreBasis p.1 a) *
          ℬ r idx.2 * (affineParamMap βMin βMax b * stdLegendreBasis idx.1.2.1 b *
            stdLegendreBasis q.1 b)) * x idx
    have hexp : (fun b : ℝ ↦
        (((affineParamMap αMin αMax a • 𝒜 + affineParamMap βMin βMax b • ℬ) *ᵥ
          truncatedLegendreState x a b) r) * stdLegendreBasis p.1 a * stdLegendreBasis q.1 b) =
        fun b : ℝ ↦ ∑ idx : GalerkinIdx Nα Nβ ι, F idx b := by
      ext b
      have hmat : ∀ r' : ι,
          (affineParamMap αMin αMax a • 𝒜 + affineParamMap βMin βMax b • ℬ) r r' =
            affineParamMap αMin αMax a * 𝒜 r r' + affineParamMap βMin βMax b * ℬ r r' :=
        fun _ ↦ rfl
      simp only [F, mulVec, dotProduct, hmat, truncatedLegendreState,
        Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      ring
    have hint_f : ∀ idx : GalerkinIdx Nα Nβ ι, IntervalIntegrable (F idx) volume (-1) 1 := by
      intro idx
      exact (((continuous_const.mul ((hcont _).mul (hcont _))).add
        (continuous_const.mul ((haffβ.mul (hcont _)).mul (hcont _)))).mul
        continuous_const).intervalIntegrable _ _
    rw [hexp, intervalIntegral.integral_finsetSum fun idx _ ↦ hint_f idx]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [F]
    rw [integral_galerkin_inner_mode βMin βMax q idx.1.2
      ((affineParamMap αMin αMax a * stdLegendreBasis idx.1.1.1 a * stdLegendreBasis p.1 a) *
        𝒜 r idx.2)
      ((stdLegendreBasis idx.1.1.1 a * stdLegendreBasis p.1 a) * ℬ r idx.2)
      (x idx)]
    ring
  simp_rw [hinner]
  let G : GalerkinIdx Nα Nβ ι → ℝ → ℝ :=
    fun idx a ↦
      ((affineParamMap αMin αMax a * stdLegendreBasis idx.1.1.1 a * stdLegendreBasis p.1 a) *
        (𝒜 r idx.2 * (if idx.1.2 = q then 1 else 0)) +
      (stdLegendreBasis idx.1.1.1 a * stdLegendreBasis p.1 a) *
        (ℬ r idx.2 * legendreTridiagMat Nβ βMin βMax idx.1.2 q)) * x idx
  have hint_a : ∀ idx : GalerkinIdx Nα Nβ ι, IntervalIntegrable (G idx) volume (-1) 1 := by
    intro idx
    exact (((((haffα.mul (hcont _)).mul (hcont _)).mul continuous_const).add
      (((hcont _).mul (hcont _)).mul continuous_const)).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun idx _ ↦ hint_a idx]
  simp only [mulVec, dotProduct, galerkinDriftMat, galerkinCtrlMat,
    Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  dsimp only [G]
  have hsymα : legendreTridiagMat Nα αMin αMax idx.1.1 p =
      legendreTridiagMat Nα αMin αMax p idx.1.1 :=
    congrFun (congrFun (legendreTridiagMat_isSymm Nα αMin αMax).eq p) idx.1.1
  have hsymβ : legendreTridiagMat Nβ βMin βMax idx.1.2 q =
      legendreTridiagMat Nβ βMin βMax q idx.1.2 :=
    congrFun (congrFun (legendreTridiagMat_isSymm Nβ βMin βMax).eq q) idx.1.2
  rw [integral_galerkin_outer_mode αMin αMax p idx.1.1
    (𝒜 r idx.2 * (if idx.1.2 = q then 1 else 0))
    (ℬ r idx.2 * legendreTridiagMat Nβ βMin βMax idx.1.2 q)
    (x idx), hsymα, hsymβ]
  simp only [Fin.ext_iff]
  by_cases hp : idx.1.1 = p <;> by_cases hq : idx.1.2 = q <;>
    simp [hp, hq, eq_comm, mul_comm]

/-- Canonical singleton equivalence `GalerkinIdx 0 0 ι ≃ ι` when $N_\alpha = N_\beta = 0$. -/
def singletonGalerkinEquiv (ι : Type*) : GalerkinIdx 0 0 ι ≃ ι where
  toFun idx := idx.2
  invFun r := ((0, 0), r)
  left_inv idx := by
    rcases idx with ⟨⟨p, q⟩, r⟩
    fin_cases p; fin_cases q; rfl
  right_inv _ := rfl

/-- When $N_\alpha = N_\beta = 0$, the expanded drift matrix $A$ reduces under
`singletonGalerkinEquiv` to the nominal matrix $\overline{\alpha}\mathcal{A}$. -/
theorem galerkinDriftMat_zero_zero (αMin αMax : ℝ) {ι : Type*} (𝒜 : Matrix ι ι ℝ) :
    Matrix.reindex (singletonGalerkinEquiv ι) (singletonGalerkinEquiv ι)
        (galerkinDriftMat 0 0 αMin αMax 𝒜) =
      paramMid αMin αMax • 𝒜 := by
  ext r s
  simp [galerkinDriftMat, legendreTridiagMat_zero, singletonGalerkinEquiv]

/-- When $N_\alpha = N_\beta = 0$, the expanded control matrix $B_n^m$ reduces under
`singletonGalerkinEquiv` to the nominal matrix $\overline{\beta}\mathcal{B}_n^m$. -/
theorem galerkinCtrlMat_zero_zero (βMin βMax : ℝ) {ι : Type*} (ℬ : Matrix ι ι ℝ) :
    Matrix.reindex (singletonGalerkinEquiv ι) (singletonGalerkinEquiv ι)
        (galerkinCtrlMat 0 0 βMin βMax ℬ) =
      paramMid βMin βMax • ℬ := by
  ext r s
  simp [galerkinCtrlMat, legendreTridiagMat_zero, singletonGalerkinEquiv]

/-- Cardinality of the tensor-product Galerkin index type `GalerkinIdx Nα Nβ ι`:
$(N_\alpha + 1)(N_\beta + 1)|\iota|$. -/
theorem card_galerkinIdx (Nα Nβ : ℕ) (ι : Type*) [Fintype ι] :
    Fintype.card (GalerkinIdx Nα Nβ ι) = (Nα + 1) * (Nβ + 1) * Fintype.card ι := by
  simp [GalerkinIdx, Fintype.card_prod, mul_assoc]

end Papers.arxiv_2410_01161
