module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Behnam Hashemi, "The
   Laurent-Horner method for validated evaluation of Chebyshev expansions", arXiv:2409.14952,
   https://arxiv.org/abs/2409.14952, DOI: https://doi.org/10.1016/j.aml.2019.106113. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2409_14952.Clenshaw

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Spectral Transformation, Spectral Radii, and Condition Number of Clenshaw Companion Matrices

Formalization of the spectral decomposition of the Clenshaw companion matrix, the transformed
diagonal dynamical system, the entrywise-absolute spectral radii, and the Euclidean `ℓ₂`
condition number of the eigenvector matrix from Section 1 of Jared L. Aurentz and Behnam Hashemi,
*The Laurent-Horner method for validated evaluation of Chebyshev expansions*
(`AML_AML-D-19-01680.tex`, `arXiv:2409.14952`):

1. **Joukowski unit-circle roots**: `joukowskiUpperRoot x` and `joukowskiLowerRoot x` given by
   $x \pm i \sqrt{1 - x^2}$, satisfying conjugate symmetry, Vieta identities
   $z_+ + z_- = 2 x$ and $z_+ z_- = 1$, unit modulus on $[-1, 1]$, and the quadratic characteristic
   equation $z^2 - 2 x z + 1 = 0$ on $[-1, 1]$.
2. **Spectral decomposition of the companion matrix**: the eigenvector matrix
   `clenshawEigVec x` ($V$), diagonal eigenvalue matrix `clenshawEigDiag x` ($D$), and explicit
   inverse formula `clenshawEigVecInv x` ($V^{-1}$), establishing $\det V = 2 i \sqrt{1 - x^2}$,
   the invertibility characterization `IsUnit (clenshawEigVec x) ↔ x ∈ Set.Ioo (-1 : ℝ) 1`,
   non-invertibility at $x = \pm 1$, the intertwining relation $M V = V D$ on $[-1, 1]$, and the
   similarity factorization $M = V D V^{-1}$ on $(-1, 1)$.
3. **Transformed Clenshaw iteration**: `transformedState` ($\check{b}_k = V^{-1} \hat{b}_k$) and
   `transformedForcing` ($\check{c}_k = V^{-1} \hat{c}_k$), proving the terminal boundary condition
   $\check{b}_{n+1} = 0$, the step equation $\check{b}_k = D \check{b}_{k+1} + \check{c}_k$ for
   $k \le n$, and equivalence with the original dynamical system on $(-1, 1)$.
4. **Entrywise-absolute spectral radii**: `complexEntryAbs` for complex matrices, showing
   $|D| = I$ and $\rho(|D|) = 1$ for $x \in [-1, 1]$, computing $\mathrm{spec}(|M|) =
   \{|x| \pm \sqrt{x^2 + 1}\}$ and $\rho(|M|) = |x| + \sqrt{x^2 + 1}$, and proving
   $1 \le \rho(|M|) \le 1 + \sqrt{2}$ for every $x \in [-1, 1]$.
5. **Euclidean condition number and boundary blowup**: exact formulas
   $\|V\|_2 = \sqrt{2(1 + |x|)}$ on $[-1, 1]$ and $\|V^{-1}\|_2 = 1 / \sqrt{2(1 - |x|)}$ on
   $(-1, 1)$, yielding $\kappa_2(V) = \sqrt{(1 + |x|) / (1 - |x|)}$ (hence
   $\sqrt{(1 - x) / (1 + x)}$ on $(-1, 0]$ and $\sqrt{(1 + x) / (1 - x)}$ on $[0, 1)$),
   divergence to $+\infty$ as $x \to 1^-$ and $x \to (-1)^+$, and concrete witnesses at $x = 0$
   and $x = 1 / 2$.

## Main declarations

* Joukowski roots: `Polynomial.Chebyshev.joukowskiUpperRoot`,
  `Polynomial.Chebyshev.joukowskiLowerRoot`, `Polynomial.Chebyshev.joukowskiUpperRoot_def`,
  `Polynomial.Chebyshev.joukowskiLowerRoot_def`, `Polynomial.Chebyshev.joukowskiUpperRoot_re`,
  `Polynomial.Chebyshev.joukowskiUpperRoot_im`, `Polynomial.Chebyshev.joukowskiLowerRoot_re`,
  `Polynomial.Chebyshev.joukowskiLowerRoot_im`, `Polynomial.Chebyshev.star_joukowskiUpperRoot`,
  `Polynomial.Chebyshev.star_joukowskiLowerRoot`,
  `Polynomial.Chebyshev.joukowskiUpperRoot_add_lowerRoot`,
  `Polynomial.Chebyshev.joukowskiUpperRoot_mul_lowerRoot`,
  `Polynomial.Chebyshev.norm_joukowskiUpperRoot`,
  `Polynomial.Chebyshev.norm_joukowskiLowerRoot`,
  `Polynomial.Chebyshev.joukowskiUpperRoot_sq_sub`,
  `Polynomial.Chebyshev.joukowskiLowerRoot_sq_sub`.
* Spectral decomposition: `Polynomial.Chebyshev.clenshawEigVec`,
  `Polynomial.Chebyshev.clenshawEigVec_def`, `Polynomial.Chebyshev.clenshawEigVec_00`,
  `Polynomial.Chebyshev.clenshawEigVec_01`, `Polynomial.Chebyshev.clenshawEigVec_10`,
  `Polynomial.Chebyshev.clenshawEigVec_11`, `Polynomial.Chebyshev.clenshawEigDiag`,
  `Polynomial.Chebyshev.clenshawEigDiag_def`, `Polynomial.Chebyshev.clenshawEigDiag_00`,
  `Polynomial.Chebyshev.clenshawEigDiag_01`, `Polynomial.Chebyshev.clenshawEigDiag_10`,
  `Polynomial.Chebyshev.clenshawEigDiag_11`, `Polynomial.Chebyshev.clenshawEigVecInv`,
  `Polynomial.Chebyshev.clenshawEigVecInv_def`, `Polynomial.Chebyshev.clenshawEigVecInv_00`,
  `Polynomial.Chebyshev.clenshawEigVecInv_01`, `Polynomial.Chebyshev.clenshawEigVecInv_10`,
  `Polynomial.Chebyshev.clenshawEigVecInv_11`, `Polynomial.Chebyshev.det_clenshawEigVec`,
  `Polynomial.Chebyshev.isUnit_clenshawEigVec_iff`,
  `Polynomial.Chebyshev.not_isUnit_clenshawEigVec_one`,
  `Polynomial.Chebyshev.not_isUnit_clenshawEigVec_neg_one`,
  `Polynomial.Chebyshev.clenshawEigVec_mul_inv`, `Polynomial.Chebyshev.inv_clenshawEigVec_eq`,
  `Polynomial.Chebyshev.clenshawCompanion_mul_eigVec`,
  `Polynomial.Chebyshev.clenshawCompanion_eq_eigVec_mul_diag_mul_inv`.
* Transformed iteration: `Polynomial.Chebyshev.transformedState`,
  `Polynomial.Chebyshev.transformedState_def`, `Polynomial.Chebyshev.transformedForcing`,
  `Polynomial.Chebyshev.transformedForcing_def`,
  `Polynomial.Chebyshev.transformedState_add_one_eq_zero`,
  `Polynomial.Chebyshev.transformedState_eq_diag_mulVec_add`,
  `Polynomial.Chebyshev.transformedState_iff_clenshawState`.
* Spectral radii: `Polynomial.Chebyshev.complexEntryAbs`,
  `Polynomial.Chebyshev.complexEntryAbs_def`, `Polynomial.Chebyshev.complexEntryAbs_apply`,
  `Polynomial.Chebyshev.complexEntryAbs_clenshawEigDiag`,
  `Polynomial.Chebyshev.spectralRadius_entryAbs_clenshawEigDiag`,
  `Polynomial.Chebyshev.spectrum_entryAbs_clenshawCompanion`,
  `Polynomial.Chebyshev.spectralRadius_entryAbs_clenshawCompanion`,
  `Polynomial.Chebyshev.spectralRadius_entryAbs_clenshawCompanion_mem_Icc`.
* Condition number and blowup: `Polynomial.Chebyshev.l2_opNorm_clenshawEigVec`,
  `Polynomial.Chebyshev.l2_opNorm_clenshawEigVec_inv`,
  `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec`,
  `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec_of_nonpos`,
  `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec_of_nonneg`,
  `Polynomial.Chebyshev.tendsto_l2CondNumber_clenshawEigVec_one`,
  `Polynomial.Chebyshev.tendsto_l2CondNumber_clenshawEigVec_neg_one`,
  `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec_zero_eq_one`,
  `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec_half`.

## Source correspondence

* `AML_AML-D-19-01680.tex` (`arXiv:2409.14952`), Section 1
  (`lines 110–149`):
  - Equation (4) (`\label{eigs:eq}`, `lines 110–130`):
    `Polynomial.Chebyshev.joukowskiUpperRoot`, `Polynomial.Chebyshev.joukowskiLowerRoot`,
    `Polynomial.Chebyshev.clenshawEigVec`, `Polynomial.Chebyshev.clenshawEigDiag`,
    `Polynomial.Chebyshev.clenshawEigVecInv`, `Polynomial.Chebyshev.det_clenshawEigVec`,
    `Polynomial.Chebyshev.isUnit_clenshawEigVec_iff`,
    `Polynomial.Chebyshev.clenshawEigVec_mul_inv`,
    `Polynomial.Chebyshev.inv_clenshawEigVec_eq`,
    `Polynomial.Chebyshev.clenshawCompanion_mul_eigVec`,
    `Polynomial.Chebyshev.clenshawCompanion_eq_eigVec_mul_diag_mul_inv`.
  - Equation (5) (`\label{transformedIter:eq}`, `lines 131–136`):
    `Polynomial.Chebyshev.transformedState`, `Polynomial.Chebyshev.transformedForcing`,
    `Polynomial.Chebyshev.transformedState_add_one_eq_zero`,
    `Polynomial.Chebyshev.transformedState_eq_diag_mulVec_add`,
    `Polynomial.Chebyshev.transformedState_iff_clenshawState`.
  - Spectral radii comparison (`line 136`):
    `Polynomial.Chebyshev.complexEntryAbs`,
    `Polynomial.Chebyshev.complexEntryAbs_clenshawEigDiag`,
    `Polynomial.Chebyshev.spectralRadius_entryAbs_clenshawEigDiag`,
    `Polynomial.Chebyshev.spectrum_entryAbs_clenshawCompanion`,
    `Polynomial.Chebyshev.spectralRadius_entryAbs_clenshawCompanion`,
    `Polynomial.Chebyshev.spectralRadius_entryAbs_clenshawCompanion_mem_Icc`.
  - Euclidean condition number and ill-conditioning near `±1` (`lines 138–149`):
    `Polynomial.Chebyshev.l2_opNorm_clenshawEigVec`,
    `Polynomial.Chebyshev.l2_opNorm_clenshawEigVec_inv`,
    `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec`,
    `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec_of_nonpos`,
    `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec_of_nonneg`,
    `Polynomial.Chebyshev.tendsto_l2CondNumber_clenshawEigVec_one`,
    `Polynomial.Chebyshev.tendsto_l2CondNumber_clenshawEigVec_neg_one`,
    `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec_zero_eq_one`,
    `Polynomial.Chebyshev.l2CondNumber_clenshawEigVec_half`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14952

noncomputable section

open Polynomial.Chebyshev
open scoped Matrix

private lemma one_sub_sq_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

private lemma one_sub_sq_pos {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

private lemma spectrum_real_eq_pair_of_charpoly {G : Matrix (Fin 2) (Fin 2) ℂ}
    {a b : ℝ} (hchar : G.charpoly = (Polynomial.X - Polynomial.C (a : ℂ)) *
      (Polynomial.X - Polynomial.C (b : ℂ))) :
    spectrum ℝ G = {a, b} := by
  ext r
  rw [← spectrum.algebraMap_mem_iff ℂ, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot, hchar]
  simp only [Complex.coe_algebraMap, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact or_congr Complex.ofReal_inj Complex.ofReal_inj

private lemma charpoly_fin_two_eq_mul_of_trace_det {G : Matrix (Fin 2) (Fin 2) ℂ}
    {r₁ r₂ : ℂ} (htr : G.trace = r₁ + r₂) (hdet : G.det = r₁ * r₂) :
    G.charpoly = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
  rw [Matrix.charpoly_fin_two, htr, hdet]
  simp only [map_add, map_mul]
  ring

/-! ### Section 1: Joukowski Unit-Circle Roots -/

section JoukowskiRoots

/-- Upper-half-plane inverse Joukowski branch `x + i * √(1 - x ^ 2)` associated with `x : ℝ`. -/
def joukowskiUpperRoot (x : ℝ) : ℂ :=
  ⟨x, Real.sqrt (1 - x ^ 2)⟩

/-- Lower-half-plane inverse Joukowski branch `x - i * √(1 - x ^ 2)` associated with `x : ℝ`. -/
def joukowskiLowerRoot (x : ℝ) : ℂ :=
  ⟨x, -Real.sqrt (1 - x ^ 2)⟩

/-- Definitional expansion of `joukowskiUpperRoot`. -/
theorem joukowskiUpperRoot_def (x : ℝ) :
    joukowskiUpperRoot x = ⟨x, Real.sqrt (1 - x ^ 2)⟩ :=
  rfl

/-- Definitional expansion of `joukowskiLowerRoot`. -/
theorem joukowskiLowerRoot_def (x : ℝ) :
    joukowskiLowerRoot x = ⟨x, -Real.sqrt (1 - x ^ 2)⟩ :=
  rfl

/-- Real part of `joukowskiUpperRoot x`. -/
@[simp]
theorem joukowskiUpperRoot_re (x : ℝ) : (joukowskiUpperRoot x).re = x :=
  rfl

/-- Imaginary part of `joukowskiUpperRoot x`. -/
@[simp]
theorem joukowskiUpperRoot_im (x : ℝ) : (joukowskiUpperRoot x).im = Real.sqrt (1 - x ^ 2) :=
  rfl

/-- Real part of `joukowskiLowerRoot x`. -/
@[simp]
theorem joukowskiLowerRoot_re (x : ℝ) : (joukowskiLowerRoot x).re = x :=
  rfl

/-- Imaginary part of `joukowskiLowerRoot x`. -/
@[simp]
theorem joukowskiLowerRoot_im (x : ℝ) : (joukowskiLowerRoot x).im = -Real.sqrt (1 - x ^ 2) :=
  rfl

/-- Complex conjugation maps `joukowskiUpperRoot x` to `joukowskiLowerRoot x`. -/
theorem star_joukowskiUpperRoot (x : ℝ) :
    star (joukowskiUpperRoot x) = joukowskiLowerRoot x := by
  apply Complex.ext <;> simp

/-- Complex conjugation maps `joukowskiLowerRoot x` to `joukowskiUpperRoot x`. -/
theorem star_joukowskiLowerRoot (x : ℝ) :
    star (joukowskiLowerRoot x) = joukowskiUpperRoot x := by
  apply Complex.ext <;> simp

/-- Vieta sum of the two inverse Joukowski branches: `z_+ + z_- = 2 * x`. -/
theorem joukowskiUpperRoot_add_lowerRoot (x : ℝ) :
    joukowskiUpperRoot x + joukowskiLowerRoot x = 2 * (x : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

/-- Vieta product of the two inverse Joukowski branches on `[-1, 1]`: `z_+ * z_- = 1`. -/
theorem joukowskiUpperRoot_mul_lowerRoot {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    joukowskiUpperRoot x * joukowskiLowerRoot x = 1 := by
  have hsq : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 :=
    Real.mul_self_sqrt (one_sub_sq_nonneg hx)
  apply Complex.ext
  · simp only [Complex.mul_re, joukowskiUpperRoot_re, joukowskiUpperRoot_im,
      joukowskiLowerRoot_re, joukowskiLowerRoot_im, Complex.one_re]
    linarith [hsq, show x * x = x ^ 2 by ring]
  · simp only [Complex.mul_im, joukowskiUpperRoot_re, joukowskiUpperRoot_im,
      joukowskiLowerRoot_re, joukowskiLowerRoot_im, Complex.one_im]
    ring

/-- On `[-1, 1]`, `joukowskiUpperRoot x` lies on the complex unit circle. -/
theorem norm_joukowskiUpperRoot {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖joukowskiUpperRoot x‖ = 1 := by
  have hsq : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 :=
    Real.mul_self_sqrt (one_sub_sq_nonneg hx)
  have hnsq : ‖joukowskiUpperRoot x‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [joukowskiUpperRoot_re, joukowskiUpperRoot_im]
    linarith [hsq, show x * x = x ^ 2 by ring]
  nlinarith [norm_nonneg (joukowskiUpperRoot x)]

/-- On `[-1, 1]`, `joukowskiLowerRoot x` lies on the complex unit circle. -/
theorem norm_joukowskiLowerRoot {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖joukowskiLowerRoot x‖ = 1 := by
  rw [← star_joukowskiUpperRoot, norm_star, norm_joukowskiUpperRoot hx]

/-- On `[-1, 1]`, `joukowskiUpperRoot x` solves `z ^ 2 - 2 x z + 1 = 0`. -/
theorem joukowskiUpperRoot_sq_sub {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    joukowskiUpperRoot x ^ 2 - 2 * (x : ℂ) * joukowskiUpperRoot x + 1 = 0 := by
  have hsum := joukowskiUpperRoot_add_lowerRoot x
  have hmul := joukowskiUpperRoot_mul_lowerRoot hx
  linear_combination joukowskiUpperRoot x * hsum - hmul

/-- On `[-1, 1]`, `joukowskiLowerRoot x` solves `z ^ 2 - 2 x z + 1 = 0`. -/
theorem joukowskiLowerRoot_sq_sub {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    joukowskiLowerRoot x ^ 2 - 2 * (x : ℂ) * joukowskiLowerRoot x + 1 = 0 := by
  have hsum := joukowskiUpperRoot_add_lowerRoot x
  have hmul := joukowskiUpperRoot_mul_lowerRoot hx
  linear_combination joukowskiLowerRoot x * hsum - hmul

private lemma joukowskiUpperRoot_eq (x : ℝ) :
    joukowskiUpperRoot x = (x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by
  apply Complex.ext <;> simp

private lemma joukowskiLowerRoot_eq (x : ℝ) :
    joukowskiLowerRoot x = (x : ℂ) - Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by
  apply Complex.ext <;> simp

end JoukowskiRoots

/-! ### Section 2: Eigenvector Matrix, Diagonal Form, and Explicit Inverse (Eq. 4) -/

section SpectralDecomposition

/-- The `2 × 2` complex eigenvector matrix `V` of the Clenshaw companion matrix at `x`. -/
def clenshawEigVec (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![joukowskiUpperRoot x, joukowskiLowerRoot x], ![1, 1]]

/-- Definitional expansion of `clenshawEigVec`. -/
theorem clenshawEigVec_def (x : ℝ) :
    clenshawEigVec x = Matrix.of ![![joukowskiUpperRoot x, joukowskiLowerRoot x], ![1, 1]] :=
  rfl

/-- Top-left entry `(0, 0)` of `clenshawEigVec x`. -/
@[simp]
theorem clenshawEigVec_00 (x : ℝ) : clenshawEigVec x 0 0 = joukowskiUpperRoot x :=
  rfl

/-- Top-right entry `(0, 1)` of `clenshawEigVec x`. -/
@[simp]
theorem clenshawEigVec_01 (x : ℝ) : clenshawEigVec x 0 1 = joukowskiLowerRoot x :=
  rfl

/-- Bottom-left entry `(1, 0)` of `clenshawEigVec x`. -/
@[simp]
theorem clenshawEigVec_10 (x : ℝ) : clenshawEigVec x 1 0 = 1 :=
  rfl

/-- Bottom-right entry `(1, 1)` of `clenshawEigVec x`. -/
@[simp]
theorem clenshawEigVec_11 (x : ℝ) : clenshawEigVec x 1 1 = 1 :=
  rfl

/-- The `2 × 2` complex diagonal eigenvalue matrix `D` of the Clenshaw companion matrix at `x`. -/
def clenshawEigDiag (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![joukowskiUpperRoot x, joukowskiLowerRoot x]

/-- Definitional expansion of `clenshawEigDiag`. -/
theorem clenshawEigDiag_def (x : ℝ) :
    clenshawEigDiag x = Matrix.diagonal ![joukowskiUpperRoot x, joukowskiLowerRoot x] :=
  rfl

/-- Top-left entry `(0, 0)` of `clenshawEigDiag x`. -/
@[simp]
theorem clenshawEigDiag_00 (x : ℝ) : clenshawEigDiag x 0 0 = joukowskiUpperRoot x :=
  rfl

/-- Top-right entry `(0, 1)` of `clenshawEigDiag x`. -/
@[simp]
theorem clenshawEigDiag_01 (x : ℝ) : clenshawEigDiag x 0 1 = 0 :=
  rfl

/-- Bottom-left entry `(1, 0)` of `clenshawEigDiag x`. -/
@[simp]
theorem clenshawEigDiag_10 (x : ℝ) : clenshawEigDiag x 1 0 = 0 :=
  rfl

/-- Bottom-right entry `(1, 1)` of `clenshawEigDiag x`. -/
@[simp]
theorem clenshawEigDiag_11 (x : ℝ) : clenshawEigDiag x 1 1 = joukowskiLowerRoot x :=
  rfl

/-- Explicit inverse formula
`(-i / (2 √(1 - x ^ 2))) • [[1, i √(1 - x ^ 2) - x], [-1, i √(1 - x ^ 2) + x]]`
for `clenshawEigVec x` on `(-1, 1)`. -/
def clenshawEigVecInv (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ))) •
    Matrix.of
      ![![1, Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) - (x : ℂ)],
        ![-1, Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) + (x : ℂ)]]

/-- Definitional expansion of `clenshawEigVecInv`. -/
theorem clenshawEigVecInv_def (x : ℝ) :
    clenshawEigVecInv x =
      (-Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ))) •
        Matrix.of
          ![![1, Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) - (x : ℂ)],
            ![-1, Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) + (x : ℂ)]] :=
  rfl

/-- Top-left entry `(0, 0)` of `clenshawEigVecInv x`. -/
@[simp]
theorem clenshawEigVecInv_00 (x : ℝ) :
    clenshawEigVecInv x 0 0 = -(Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ))) := by
  simp [clenshawEigVecInv_def, neg_div]

/-- Top-right entry `(0, 1)` of `clenshawEigVecInv x`. -/
@[simp]
theorem clenshawEigVecInv_01 (x : ℝ) :
    clenshawEigVecInv x 0 1 =
      -(Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ)) *
        (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) - (x : ℂ))) := by
  simp [clenshawEigVecInv_def, neg_div]

/-- Bottom-left entry `(1, 0)` of `clenshawEigVecInv x`. -/
@[simp]
theorem clenshawEigVecInv_10 (x : ℝ) :
    clenshawEigVecInv x 1 0 = Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ)) := by
  simp [clenshawEigVecInv_def, neg_div]

/-- Bottom-right entry `(1, 1)` of `clenshawEigVecInv x`. -/
@[simp]
theorem clenshawEigVecInv_11 (x : ℝ) :
    clenshawEigVecInv x 1 1 =
      -(Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ)) *
        (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) + (x : ℂ))) := by
  simp [clenshawEigVecInv_def, neg_div]

/-- Determinant of the eigenvector matrix: `det (clenshawEigVec x) = 2 * i * √(1 - x ^ 2)`. -/
theorem det_clenshawEigVec (x : ℝ) :
    (clenshawEigVec x).det = 2 * Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [clenshawEigVec_00, clenshawEigVec_01, clenshawEigVec_10, clenshawEigVec_11,
    joukowskiUpperRoot_eq, joukowskiLowerRoot_eq]
  ring

/-- On `[-1, 1]`, the eigenvector matrix `clenshawEigVec x` is invertible if and only if
`x ∈ (-1, 1)`. -/
theorem isUnit_clenshawEigVec_iff {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    IsUnit (clenshawEigVec x) ↔ x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_clenshawEigVec]
  have hsqrt_ne :
      (2 * Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) ≠ 0) ↔ Real.sqrt (1 - x ^ 2) ≠ 0 := by
    simp [Complex.I_ne_zero, Complex.ofReal_eq_zero]
  rw [hsqrt_ne, ne_eq, Real.sqrt_eq_zero (one_sub_sq_nonneg hx)]
  constructor
  · intro hne
    have hpos : 0 < 1 - x ^ 2 := lt_of_le_of_ne (one_sub_sq_nonneg hx) (Ne.symm hne)
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hoo
    exact ne_of_gt (one_sub_sq_pos hoo)

/-- At the right endpoint `x = 1`, `clenshawEigVec 1` is singular. -/
theorem not_isUnit_clenshawEigVec_one : ¬ IsUnit (clenshawEigVec 1) := by
  rw [isUnit_clenshawEigVec_iff (by constructor <;> norm_num)]
  simp

/-- At the left endpoint `x = -1`, `clenshawEigVec (-1)` is singular. -/
theorem not_isUnit_clenshawEigVec_neg_one : ¬ IsUnit (clenshawEigVec (-1)) := by
  rw [isUnit_clenshawEigVec_iff (by constructor <;> norm_num)]
  simp

/-- On `(-1, 1)`, `clenshawEigVecInv x` is the two-sided inverse of `clenshawEigVec x`. -/
theorem clenshawEigVec_mul_inv {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    clenshawEigVec x * clenshawEigVecInv x = 1 ∧
      clenshawEigVecInv x * clenshawEigVec x = 1 := by
  have hs_ne : (Real.sqrt (1 - x ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (one_sub_sq_pos hx)))
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  constructor
  · refine Matrix.ext (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq 0, clenshawEigVec_00,
        clenshawEigVec_01, clenshawEigVecInv_00, clenshawEigVecInv_10, joukowskiUpperRoot_eq,
        joukowskiLowerRoot_eq]
      field_simp [hs_ne]; linear_combination -2 * (Real.sqrt (1 - x ^ 2) : ℂ) * hI2
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide), clenshawEigVec_00,
        clenshawEigVec_01, clenshawEigVecInv_01, clenshawEigVecInv_11, joukowskiUpperRoot_eq,
        joukowskiLowerRoot_eq]
      field_simp [hs_ne]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide), clenshawEigVec_10,
        clenshawEigVec_11, clenshawEigVecInv_00, clenshawEigVecInv_10]
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq 1, clenshawEigVec_10,
        clenshawEigVec_11, clenshawEigVecInv_01, clenshawEigVecInv_11]
      field_simp [hs_ne]; linear_combination -2 * (Real.sqrt (1 - x ^ 2) : ℂ) * hI2
  · refine Matrix.ext (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq 0, clenshawEigVecInv_00,
        clenshawEigVecInv_01, clenshawEigVec_00, clenshawEigVec_10, joukowskiUpperRoot_eq]
      field_simp [hs_ne]; linear_combination -2 * (Real.sqrt (1 - x ^ 2) : ℂ) * hI2
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide), clenshawEigVecInv_00,
        clenshawEigVecInv_01, clenshawEigVec_01, clenshawEigVec_11, joukowskiLowerRoot_eq]
      field_simp [hs_ne]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide), clenshawEigVecInv_10,
        clenshawEigVecInv_11, clenshawEigVec_00, clenshawEigVec_10, joukowskiUpperRoot_eq]
      field_simp [hs_ne]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq 1, clenshawEigVecInv_10,
        clenshawEigVecInv_11, clenshawEigVec_01, clenshawEigVec_11, joukowskiLowerRoot_eq]
      field_simp [hs_ne]; linear_combination -2 * (Real.sqrt (1 - x ^ 2) : ℂ) * hI2

/-- On `(-1, 1)`, the matrix inverse `(clenshawEigVec x)⁻¹` equals `clenshawEigVecInv x`. -/
theorem inv_clenshawEigVec_eq {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (clenshawEigVec x)⁻¹ = clenshawEigVecInv x :=
  Matrix.inv_eq_right_inv (clenshawEigVec_mul_inv hx).1

/-- On `[-1, 1]`, the companion matrix `clenshawCompanion x` satisfies the intertwining relation
`M V = V D`. -/
theorem clenshawCompanion_mul_eigVec {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (clenshawCompanion x).map Complex.ofRealHom * clenshawEigVec x =
      clenshawEigVec x * clenshawEigDiag x := by
  refine Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe, clenshawCompanion_00,
      clenshawCompanion_01, clenshawEigVec_00, clenshawEigVec_01, clenshawEigVec_10,
      clenshawEigDiag_00, clenshawEigDiag_10]
    push_cast
    linear_combination -joukowskiUpperRoot_sq_sub hx
  · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe, clenshawCompanion_00,
      clenshawCompanion_01, clenshawEigVec_00, clenshawEigVec_01, clenshawEigVec_11,
      clenshawEigDiag_01, clenshawEigDiag_11]
    push_cast
    linear_combination -joukowskiLowerRoot_sq_sub hx
  · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe, clenshawCompanion_10,
      clenshawCompanion_11, clenshawEigVec_00, clenshawEigVec_10, clenshawEigVec_11,
      clenshawEigDiag_00, clenshawEigDiag_10]
    push_cast
    ring
  · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe, clenshawCompanion_10,
      clenshawCompanion_11, clenshawEigVec_01, clenshawEigVec_10, clenshawEigVec_11,
      clenshawEigDiag_01, clenshawEigDiag_11]
    push_cast
    ring

/-- On `(-1, 1)`, the companion matrix admits the spectral factorization `M = V D V⁻¹`. -/
theorem clenshawCompanion_eq_eigVec_mul_diag_mul_inv {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (clenshawCompanion x).map Complex.ofRealHom =
      clenshawEigVec x * clenshawEigDiag x * (clenshawEigVec x)⁻¹ := by
  have hunit : IsUnit (clenshawEigVec x) :=
    (isUnit_clenshawEigVec_iff (Set.Ioo_subset_Icc_self hx)).mpr hx
  have hdet : IsUnit (clenshawEigVec x).det :=
    (clenshawEigVec x).isUnit_iff_isUnit_det.mp hunit
  calc
    (clenshawCompanion x).map Complex.ofRealHom =
        ((clenshawCompanion x).map Complex.ofRealHom * clenshawEigVec x) *
          (clenshawEigVec x)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (clenshawEigVec x) hdet, Matrix.mul_one]
    _ = clenshawEigVec x * clenshawEigDiag x * (clenshawEigVec x)⁻¹ := by
      rw [clenshawCompanion_mul_eigVec (Set.Ioo_subset_Icc_self hx)]

end SpectralDecomposition

/-! ### Section 3: Transformed Clenshaw Dynamical System (Eq. 5) -/

section TransformedIteration

/-- Transformed state vector `V⁻¹ *ᵥ b̂_k` in the diagonalized Clenshaw dynamical system. -/
def transformedState (n : ℕ) (c : ℕ → ℝ) (x : ℝ) (k : ℕ) : Fin 2 → ℂ :=
  (clenshawEigVec x)⁻¹ *ᵥ (fun i ↦ (clenshawState (R := ℝ) n c x k i : ℂ))

/-- Definitional expansion of `transformedState`. -/
theorem transformedState_def (n : ℕ) (c : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    transformedState n c x k =
      (clenshawEigVec x)⁻¹ *ᵥ (fun i ↦ (clenshawState (R := ℝ) n c x k i : ℂ)) :=
  rfl

/-- Transformed forcing vector `V⁻¹ *ᵥ ĉ_k` in the diagonalized Clenshaw dynamical system. -/
def transformedForcing (c : ℕ → ℝ) (x : ℝ) (k : ℕ) : Fin 2 → ℂ :=
  (clenshawEigVec x)⁻¹ *ᵥ (fun i ↦ (clenshawForcing (R := ℝ) c k i : ℂ))

/-- Definitional expansion of `transformedForcing`. -/
theorem transformedForcing_def (c : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    transformedForcing c x k =
      (clenshawEigVec x)⁻¹ *ᵥ (fun i ↦ (clenshawForcing (R := ℝ) c k i : ℂ)) :=
  rfl

/-- Terminal boundary condition for the transformed Clenshaw state vector:
`transformedState n c x (n + 1) = 0`. -/
@[simp]
theorem transformedState_add_one_eq_zero (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    transformedState n c x (n + 1) = 0 := by
  rw [transformedState_def]
  have h0 : (fun i : Fin 2 ↦ (clenshawState (R := ℝ) n c x (n + 1) i : ℂ)) = 0 := by
    ext i
    simp
  rw [h0, Matrix.mulVec_zero]

/-- On `(-1, 1)`, the transformed Clenshaw step relation `V⁻¹ *ᵥ b_cur = D *ᵥ (V⁻¹ *ᵥ b_next) +
V⁻¹ *ᵥ c_vec` is equivalent to the original companion step `b_cur = M *ᵥ b_next + c_vec`. -/
theorem transformedState_iff_clenshawState {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (b_cur b_next c_vec : Fin 2 → ℂ) :
    ((clenshawEigVec x)⁻¹ *ᵥ b_cur =
        clenshawEigDiag x *ᵥ ((clenshawEigVec x)⁻¹ *ᵥ b_next) +
          (clenshawEigVec x)⁻¹ *ᵥ c_vec) ↔
      b_cur = (clenshawCompanion x).map Complex.ofRealHom *ᵥ b_next + c_vec := by
  have hunit : IsUnit (clenshawEigVec x) :=
    (isUnit_clenshawEigVec_iff (Set.Ioo_subset_Icc_self hx)).mpr hx
  have hdet : IsUnit (clenshawEigVec x).det :=
    (clenshawEigVec x).isUnit_iff_isUnit_det.mp hunit
  have hVVinv : ∀ v : Fin 2 → ℂ, clenshawEigVec x *ᵥ ((clenshawEigVec x)⁻¹ *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (clenshawEigVec x) hdet, Matrix.one_mulVec]
  have hM := clenshawCompanion_eq_eigVec_mul_diag_mul_inv hx
  constructor
  · intro h
    have hmul := congrArg (clenshawEigVec x *ᵥ ·) h
    rw [hVVinv, Matrix.mulVec_add, hVVinv, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← hM] at hmul
    exact hmul
  · intro h
    have hmul := congrArg ((clenshawEigVec x)⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_add, hM, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mul_assoc (clenshawEigVec x)⁻¹ (clenshawEigVec x),
      Matrix.nonsing_inv_mul (clenshawEigVec x) hdet, Matrix.one_mul,
      ← Matrix.mulVec_mulVec] at hmul
    exact hmul

/-- On `(-1, 1)`, for every `k ≤ n`, the transformed Clenshaw states obey the decoupled
recurrence `b̌_k = D *ᵥ b̌_{k + 1} + č_k`. -/
theorem transformedState_eq_diag_mulVec_add {n : ℕ} {c : ℕ → ℝ} {x : ℝ} {k : ℕ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hk : k ≤ n) :
    transformedState n c x k =
      clenshawEigDiag x *ᵥ transformedState n c x (k + 1) + transformedForcing c x k := by
  rw [transformedState_def, transformedState_def, transformedForcing_def,
    transformedState_iff_clenshawState hx]
  ext i
  have hstep := congrArg (fun v : Fin 2 → ℝ ↦ (v i : ℂ))
    (clenshawState_eq_companion_mulVec_add (R := ℝ) (n := n) (c := c) (x := x) hk)
  simp only [Pi.add_apply, Complex.ofReal_add] at hstep
  rw [← Complex.ofRealHom_eq_coe ((clenshawCompanion x *ᵥ clenshawState (R := ℝ) n c x (k + 1)) i),
    RingHom.map_mulVec] at hstep
  simpa only [Pi.add_apply, Function.comp_def, Complex.ofRealHom_eq_coe] using hstep

end TransformedIteration

/-! ### Section 4: Spectral Radii of `|D|` and `|M|` -/

section SpectralRadius

/-- Entrywise absolute value (modulus) `|A|` of a complex matrix `A : Matrix I J ℂ`. -/
def complexEntryAbs {I J : Type*} (A : Matrix I J ℂ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ ‖A i j‖

/-- Definitional expansion of `complexEntryAbs`. -/
theorem complexEntryAbs_def {I J : Type*} (A : Matrix I J ℂ) :
    complexEntryAbs A = Matrix.of fun i j ↦ ‖A i j‖ :=
  rfl

/-- Entrywise evaluation of `complexEntryAbs`. -/
@[simp]
theorem complexEntryAbs_apply {I J : Type*} (A : Matrix I J ℂ) (i : I) (j : J) :
    complexEntryAbs A i j = ‖A i j‖ :=
  rfl

/-- On `[-1, 1]`, the entrywise modulus of `clenshawEigDiag x` is the `2 × 2` identity matrix. -/
theorem complexEntryAbs_clenshawEigDiag {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    complexEntryAbs (clenshawEigDiag x) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [norm_joukowskiUpperRoot hx, norm_joukowskiLowerRoot hx]

/-- On `[-1, 1]`, the spectral radius of `|D|` equals `1`. -/
theorem spectralRadius_entryAbs_clenshawEigDiag {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    spectralRadius ℂ ((complexEntryAbs (clenshawEigDiag x)).map Complex.ofRealHom) = 1 := by
  rw [complexEntryAbs_clenshawEigDiag hx,
    Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _),
    spectrum.spectralRadius_one]

/-- Exact complex spectrum of `|M| = Matrix.entryAbs (clenshawCompanion x)` for every `x : ℝ`:
`{|x| + √(x ^ 2 + 1), |x| - √(x ^ 2 + 1)}`. -/
theorem spectrum_entryAbs_clenshawCompanion (x : ℝ) :
    spectrum ℂ ((Matrix.entryAbs (clenshawCompanion x)).map Complex.ofRealHom) =
      {((|x| + Real.sqrt (x ^ 2 + 1) : ℝ) : ℂ),
       ((|x| - Real.sqrt (x ^ 2 + 1) : ℝ) : ℂ)} := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.entryAbs (clenshawCompanion x)).map Complex.ofRealHom
  let r₁ : ℂ := ((|x| + Real.sqrt (x ^ 2 + 1) : ℝ) : ℂ)
  let r₂ : ℂ := ((|x| - Real.sqrt (x ^ 2 + 1) : ℝ) : ℂ)
  have htr : A.trace = r₁ + r₂ := by
    simp only [A, r₁, r₂, Matrix.trace_fin_two, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Matrix.entryAbs_apply, clenshawCompanion_00, clenshawCompanion_11,
      abs_mul, abs_two, abs_zero]
    push_cast
    ring
  have hdet : A.det = r₁ * r₂ := by
    rw [Matrix.det_fin_two]
    simp only [A, r₁, r₂, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.entryAbs_apply,
      clenshawCompanion_00, clenshawCompanion_01, clenshawCompanion_10, clenshawCompanion_11,
      abs_neg, abs_one, abs_zero]
    have hsq : Real.sqrt (x ^ 2 + 1) * Real.sqrt (x ^ 2 + 1) = x ^ 2 + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hr : (|x| + Real.sqrt (x ^ 2 + 1)) * (|x| - Real.sqrt (x ^ 2 + 1)) = -1 := by
      have habs : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
      linarith [hsq, habs]
    have hdet_real : |2 * x| * 0 - 1 * 1 =
        (|x| + Real.sqrt (x ^ 2 + 1)) * (|x| - Real.sqrt (x ^ 2 + 1)) := by
      linarith [hr]
    exact_mod_cast hdet_real
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) :=
    charpoly_fin_two_eq_mul_of_trace_det htr hdet
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rfl

/-- Exact spectral radius of `|M|` for every `x : ℝ`:
`ρ(|M|) = ENNReal.ofReal (|x| + √(x ^ 2 + 1))`. -/
theorem spectralRadius_entryAbs_clenshawCompanion (x : ℝ) :
    spectralRadius ℂ ((Matrix.entryAbs (clenshawCompanion x)).map Complex.ofRealHom) =
      ENNReal.ofReal (|x| + Real.sqrt (x ^ 2 + 1)) := by
  let r₁ : ℂ := ((|x| + Real.sqrt (x ^ 2 + 1) : ℝ) : ℂ)
  let r₂ : ℂ := ((|x| - Real.sqrt (x ^ 2 + 1) : ℝ) : ℂ)
  have hr₁_nn : 0 ≤ |x| + Real.sqrt (x ^ 2 + 1) := by positivity
  have hnorm₁ : (‖r₁‖₊ : ENNReal) = ENNReal.ofReal (|x| + Real.sqrt (x ^ 2 + 1)) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact congrArg ENNReal.ofReal (Complex.norm_of_nonneg hr₁_nn)
  have hle₂ : ‖r₂‖₊ ≤ ‖r₁‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    simp only [r₁, r₂, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₁_nn]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)])
  rw [spectralRadius_eq_of_unital, spectrum_entryAbs_clenshawCompanion x]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun k hk ↦ ?_
    rcases hk with rfl | rfl
    · exact hnorm₁.le
    · exact (ENNReal.coe_le_coe.mpr hle₂).trans hnorm₁.le
  · rw [← hnorm₁]
    exact le_iSup₂ (f := fun k (_ : k ∈ ({r₁, r₂} : Set ℂ)) ↦ (‖k‖₊ : ENNReal)) r₁ (by simp)

/-- On `[-1, 1]`, the spectral radius of `|M|` satisfies `1 ≤ ρ(|M|) ≤ 1 + √2`. -/
theorem spectralRadius_entryAbs_clenshawCompanion_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 ≤ (spectralRadius ℂ ((Matrix.entryAbs (clenshawCompanion x)).map Complex.ofRealHom)).toReal ∧
      (spectralRadius ℂ ((Matrix.entryAbs (clenshawCompanion x)).map Complex.ofRealHom)).toReal ≤
        1 + Real.sqrt 2 := by
  rw [spectralRadius_entryAbs_clenshawCompanion x, ENNReal.toReal_ofReal (by positivity)]
  have h1 : 1 ≤ Real.sqrt (x ^ 2 + 1) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x]))
  have h2 : Real.sqrt (x ^ 2 + 1) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
  have habs : |x| ≤ 1 := abs_le.mpr hx
  exact ⟨by linarith [abs_nonneg x, h1], by linarith [habs, h2]⟩

end SpectralRadius

/-! ### Section 5: Euclidean `ℓ₂` Condition Number `κ₂(V)` and Boundary Blowup -/

section L2ConditionNumber

open scoped Matrix.Norms.L2Operator

private lemma gram_clenshawEigVec_spectrum {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    spectrum ℝ ((clenshawEigVec x)ᴴ * clenshawEigVec x) =
      {2 * (1 + |x|), 2 * (1 - |x|)} := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := (clenshawEigVec x)ᴴ * clenshawEigVec x
  have hG00 : G 0 0 = 2 := by
    simp only [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      clenshawEigVec_00, clenshawEigVec_10, star_joukowskiUpperRoot, star_one, mul_one]
    rw [mul_comm, joukowskiUpperRoot_mul_lowerRoot hx]
    norm_num
  have hG11 : G 1 1 = 2 := by
    simp only [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      clenshawEigVec_01, clenshawEigVec_11, star_joukowskiLowerRoot, star_one, mul_one]
    rw [joukowskiUpperRoot_mul_lowerRoot hx]
    norm_num
  have htr : G.trace = ((2 * (1 + |x|) : ℝ) : ℂ) + ((2 * (1 - |x|) : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two, hG00, hG11]
    push_cast
    ring
  have hG01 : G 0 1 = joukowskiLowerRoot x ^ 2 + 1 := by
    simp only [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      clenshawEigVec_00, clenshawEigVec_01, clenshawEigVec_10, clenshawEigVec_11,
      star_joukowskiUpperRoot, star_one, mul_one, sq]
  have hG10 : G 1 0 = joukowskiUpperRoot x ^ 2 + 1 := by
    simp only [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      clenshawEigVec_00, clenshawEigVec_01, clenshawEigVec_10, clenshawEigVec_11,
      star_joukowskiLowerRoot, star_one, mul_one, sq]
  have hprod : (joukowskiLowerRoot x ^ 2 + 1) * (joukowskiUpperRoot x ^ 2 + 1) =
      4 * (x : ℂ) ^ 2 := by
    have hsum := joukowskiUpperRoot_add_lowerRoot x
    have hmul := joukowskiUpperRoot_mul_lowerRoot hx
    have hsq : joukowskiUpperRoot x ^ 2 + joukowskiLowerRoot x ^ 2 = 4 * (x : ℂ) ^ 2 - 2 := by
      linear_combination (joukowskiUpperRoot x + joukowskiLowerRoot x + 2 * (x : ℂ)) * hsum -
        2 * hmul
    linear_combination (joukowskiLowerRoot x * joukowskiUpperRoot x + 1) * hmul + hsq
  have hdet : G.det = ((2 * (1 + |x|) : ℝ) : ℂ) * ((2 * (1 - |x|) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two, hG00, hG11, hG01, hG10, hprod]
    have habs : ((|x| : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by exact_mod_cast sq_abs x
    push_cast
    linear_combination 4 * habs
  exact spectrum_real_eq_pair_of_charpoly (charpoly_fin_two_eq_mul_of_trace_det htr hdet)

/-- Exact Euclidean `ℓ₂` operator norm of `clenshawEigVec x` on `[-1, 1]`:
`‖clenshawEigVec x‖ = √(2 * (1 + |x|))`. -/
theorem l2_opNorm_clenshawEigVec {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖clenshawEigVec x‖ = Real.sqrt (2 * (1 + |x|)) := by
  have hspec := gram_clenshawEigVec_spectrum hx
  have hgreat : IsGreatest (spectrum ℝ ((clenshawEigVec x)ᴴ * clenshawEigVec x))
      (2 * (1 + |x|)) := by
    rw [hspec]
    refine ⟨by simp, fun y hy ↦ ?_⟩
    rcases hy with rfl | rfl
    · exact le_rfl
    · linarith [abs_nonneg x]
  have hsq : ‖clenshawEigVec x‖ ^ 2 = 2 * (1 + |x|) :=
    (Matrix.isGreatest_spectrum_conjTranspose_mul_self (clenshawEigVec x)).unique hgreat
  rw [← Real.sqrt_sq (norm_nonneg (clenshawEigVec x)), hsq]

/-- Exact Euclidean `ℓ₂` operator norm of `(clenshawEigVec x)⁻¹` on `(-1, 1)`:
`‖(clenshawEigVec x)⁻¹‖ = 1 / √(2 * (1 - |x|))`. -/
theorem l2_opNorm_clenshawEigVec_inv {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ‖(clenshawEigVec x)⁻¹‖ = 1 / Real.sqrt (2 * (1 - |x|)) := by
  let V := clenshawEigVec x
  have hV : IsUnit V := (isUnit_clenshawEigVec_iff (Set.Ioo_subset_Icc_self hx)).mpr hx
  have hVdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  have hVh : IsUnit Vᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hVdet))
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := (hV.mul hVh).unit
  have hu_val : (u : Matrix (Fin 2) (Fin 2) ℂ) = V * Vᴴ := rfl
  have hu_inv : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = (V⁻¹)ᴴ * V⁻¹ := by
    have hinv_eq : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = (V * Vᴴ)⁻¹ :=
      (Matrix.inv_eq_right_inv (hu_val ▸ u.mul_inv)).symm
    rw [hinv_eq, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
  have hspec_VVh : spectrum ℝ (V * Vᴴ) = {2 * (1 + |x|), 2 * (1 - |x|)} := by
    have hchar : (V * Vᴴ).charpoly = (Vᴴ * V).charpoly := Matrix.charpoly_mul_comm V Vᴴ
    ext r
    rw [← spectrum.algebraMap_mem_iff ℂ, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.algebraMap_mem_iff ℂ]
    exact Set.ext_iff.mp (gram_clenshawEigVec_spectrum (Set.Ioo_subset_Icc_self hx)) r
  have habs_lt : |x| < 1 := abs_lt.mpr hx
  have hpos₁ : 0 < 2 * (1 + |x|) := by linarith [abs_nonneg x]
  have hpos₂ : 0 < 2 * (1 - |x|) := by linarith
  have hle : 2 * (1 - |x|) ≤ 2 * (1 + |x|) := by linarith [abs_nonneg x]
  have hgreat : IsGreatest (spectrum ℝ ((V⁻¹)ᴴ * V⁻¹)) (1 / (2 * (1 - |x|))) := by
    refine ⟨?_, ?_⟩
    · let r₂ : ℝˣ := Units.mk0 (2 * (1 - |x|)) hpos₂.ne'
      have hr₂_mem : (r₂ : ℝ) ∈ spectrum ℝ (u : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hu_val, hspec_VVh]
        simp [r₂]
      simpa [hu_inv, r₂, one_div] using spectrum.inv_mem_iff.mp hr₂_mem
    · intro μ hμ
      rw [← hu_inv] at hμ
      have hμ_ne : μ ≠ 0 := spectrum.ne_zero_of_mem_of_unit (a := u⁻¹) hμ
      let r : ℝˣ := Units.mk0 μ hμ_ne
      have hr_mem : (r⁻¹ : ℝˣ).val ∈ spectrum ℝ (u : Matrix (Fin 2) (Fin 2) ℂ) := by
        simpa using (spectrum.inv_mem_iff (a := u⁻¹) (r := r)).mp (by simpa [r] using hμ)
      rw [hu_val, hspec_VVh] at hr_mem
      have hr_eq : μ⁻¹ = 2 * (1 + |x|) ∨ μ⁻¹ = 2 * (1 - |x|) := by simpa [r] using hr_mem
      rcases hr_eq with h1 | h2
      · rw [one_div, ← inv_inv μ, h1]
        exact inv_anti₀ hpos₂ hle
      · rw [one_div, ← inv_inv μ, h2]
  have hsq : ‖V⁻¹‖ ^ 2 = 1 / (2 * (1 - |x|)) :=
    (Matrix.isGreatest_spectrum_conjTranspose_mul_self V⁻¹).unique hgreat
  rw [← Real.sqrt_sq (norm_nonneg V⁻¹), hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Exact Euclidean `ℓ₂` condition number of `clenshawEigVec x` on `(-1, 1)`:
`κ₂(V) = √((1 + |x|) / (1 - |x|))`. -/
theorem l2CondNumber_clenshawEigVec {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (clenshawEigVec x).l2CondNumber = Real.sqrt ((1 + |x|) / (1 - |x|)) := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_clenshawEigVec (Set.Ioo_subset_Icc_self hx),
    l2_opNorm_clenshawEigVec_inv hx, mul_one_div,
    ← Real.sqrt_div (by linarith [abs_nonneg x])]
  congr 1
  field_simp

/-- On `(-1, 0]`, the Euclidean `ℓ₂` condition number of `clenshawEigVec x` equals
`√((1 - x) / (1 + x))`. -/
theorem l2CondNumber_clenshawEigVec_of_nonpos {x : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    (clenshawEigVec x).l2CondNumber = Real.sqrt ((1 - x) / (1 + x)) := by
  rw [l2CondNumber_clenshawEigVec ⟨hx1, by linarith⟩, abs_of_nonpos hx0, sub_neg_eq_add,
    ← sub_eq_add_neg]

/-- On `[0, 1)`, the Euclidean `ℓ₂` condition number of `clenshawEigVec x` equals
`√((1 + x) / (1 - x))`. -/
theorem l2CondNumber_clenshawEigVec_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (clenshawEigVec x).l2CondNumber = Real.sqrt ((1 + x) / (1 - x)) := by
  rw [l2CondNumber_clenshawEigVec ⟨by linarith, hx1⟩, abs_of_nonneg hx0]

/-- As `x → 1` from the left (`x < 1`), the Euclidean condition number `κ₂(clenshawEigVec x)`
diverges to `+∞`. -/
theorem tendsto_l2CondNumber_clenshawEigVec_one :
    Filter.Tendsto (fun x ↦ (clenshawEigVec x).l2CondNumber)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hsub : Filter.Tendsto (fun x : ℝ ↦ 1 - x)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by simp)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr hx
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 - x)⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hadd : Filter.Tendsto (fun x : ℝ ↦ 1 + x) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) :=
    ((continuous_const.add continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by norm_num)
  have hratio : Filter.Tendsto (fun x : ℝ ↦ (1 + x) / (1 - x))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
    simpa [div_eq_mul_inv] using hadd.pos_mul_atTop (by norm_num) hinv
  have hsqrt : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt ((1 + x) / (1 - x)))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hratio
  refine hsqrt.congr' ?_
  have hmem : Set.Ioi (0 : ℝ) ∈ nhds (1 : ℝ) := Ioi_mem_nhds one_pos
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx0 hx1
  exact (l2CondNumber_clenshawEigVec_of_nonneg (le_of_lt hx0) hx1).symm

/-- As `x → -1` from the right (`-1 < x`), the Euclidean condition number `κ₂(clenshawEigVec x)`
diverges to `+∞`. -/
theorem tendsto_l2CondNumber_clenshawEigVec_neg_one :
    Filter.Tendsto (fun x ↦ (clenshawEigVec x).l2CondNumber)
      (nhdsWithin (-1) (Set.Ioi (-1))) Filter.atTop := by
  have hadd : Filter.Tendsto (fun x : ℝ ↦ 1 + x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.add continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by simp)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Set.mem_Ioi]
      linarith [Set.mem_Ioi.mp hx]
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 + x)⁻¹)
      (nhdsWithin (-1) (Set.Ioi (-1))) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hadd
  have hsub : Filter.Tendsto (fun x : ℝ ↦ 1 - x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (nhds 2) :=
    ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by norm_num)
  have hratio : Filter.Tendsto (fun x : ℝ ↦ (1 - x) / (1 + x))
      (nhdsWithin (-1) (Set.Ioi (-1))) Filter.atTop := by
    simpa [div_eq_mul_inv] using hsub.pos_mul_atTop (by norm_num) hinv
  have hsqrt : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt ((1 - x) / (1 + x)))
      (nhdsWithin (-1) (Set.Ioi (-1))) Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hratio
  refine hsqrt.congr' ?_
  have hmem : Set.Iio (0 : ℝ) ∈ nhds (-1 : ℝ) := Iio_mem_nhds (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx0 hx1
  exact (l2CondNumber_clenshawEigVec_of_nonpos hx1 (le_of_lt hx0)).symm

/-- Concrete witness at `x = 0`: `clenshawEigVec 0` is perfectly conditioned (`κ₂(V) = 1`). -/
theorem l2CondNumber_clenshawEigVec_zero_eq_one :
    (clenshawEigVec 0).l2CondNumber = 1 := by
  rw [l2CondNumber_clenshawEigVec_of_nonneg le_rfl one_pos]
  norm_num

/-- Concrete witness at `x = 1 / 2`: `κ₂(clenshawEigVec (1 / 2)) = √3`. -/
theorem l2CondNumber_clenshawEigVec_half :
    (clenshawEigVec (1 / 2)).l2CondNumber = Real.sqrt 3 := by
  rw [l2CondNumber_clenshawEigVec_of_nonneg (by norm_num) (by norm_num)]
  norm_num

end L2ConditionNumber

end

end Papers.arxiv_2409_14952
