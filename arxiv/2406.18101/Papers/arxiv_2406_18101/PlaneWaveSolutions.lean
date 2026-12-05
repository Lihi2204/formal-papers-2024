module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-juan Tian, Abdselam Silem, "Cauchy
   matrix approach to novel extended semi-discrete KP-type systems", arXiv:2406.18101 (v1),
   https://arxiv.org/abs/2406.18101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_18101.CauchyKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Plane-Wave Factors, Diagonal Solutions, and Jordan Matrix Algebra (Section 3)

Explicit plane-wave factors, Case 1 diagonal Cauchy matrix solutions, and Case 2 Jordan/Toeplitz
Sylvester and spectral coprimality identities from Section 3 of `arXiv:2406.18101v1`:

1. **Plane-wave factors (`\eqref{PWF-3.1}`, `\eqref{PWF-3.2}`)**: Unextended (`pwfRho`,
   `pwfSigma`) and integral-extended (`pwfRhoExt`, `pwfSigmaExt`) plane-wave factors, their
   discrete `(n, m)` lattice shifts, and their continuous `x`-derivatives (including Lebesgue
   integrals `\int_0^x c(t)\,dt`).
2. **Case 1 (Diagonal spectra, `\eqref{M-1}`)**: `diagCauchyMatrix`, `diagSylvester_eq`,
   `diagIsCoprime_charpoly`, `diag_dispersion_ext1`, and `diag_dispersion_base`.
3. **Case 2 (Jordan block matrices and Sylvester equation, `\eqref{FGH-2}`)**: `jordanBlock`,
   `lowerToeplitz`, `skewLowerToeplitz`, `cauchyJordanRect`, `cauchyJordanMatrix`,
   `jordanSylvester_rect_eq`, `jordanSylvester_eq`, `charpoly_jordanBlock`,
   `charpoly_neg_jordanBlock`, and `jordanIsCoprime_charpoly`.

## Main declarations

* `pwfRho`, `pwfSigma`, `pwfRhoExt`, `pwfSigmaExt`: plane-wave factors and shift/derivative laws.
* `diagCauchyMatrix`, `diagSylvester_eq`, `diagIsCoprime_charpoly`, `diag_dispersion_ext1`,
  `diag_dispersion_base`: Case 1 diagonal Cauchy matrix and dispersion verification.
* `jordanBlock`, `lowerToeplitz`, `skewLowerToeplitz`, `cauchyJordanRect`, `cauchyJordanMatrix`,
  `jordanSylvester_rect_eq`, `jordanSylvester_eq`, `charpoly_jordanBlock`,
  `charpoly_neg_jordanBlock`, `jordanIsCoprime_charpoly`: Case 2 matrix and spectral foundations.

## Source correspondence

Corresponds to Section `\label{sec-3}` (`\eqref{PWF-3.1}`, `\eqref{PWF-3.2}`, Case 1 `\eqref{M-1}`,
and Case 2 matrix setup `\eqref{FGH-2}`) of `arXiv:2406.18101v1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18101

open Matrix

/-! ### 1. Plane-wave factors (`\eqref{PWF-3.1}` and `\eqref{PWF-3.2}`) -/

section PlaneWaveFactors

/-- Unextended plane-wave factor `\rho(k_0) = (p + k_0)^n (q + k_0)^m \exp(k_0 x + \eta_0)`. -/
noncomputable def pwfRho (p q k₀ eta0 : ℂ) (n m : ℤ) (x : ℝ) : ℂ :=
  (p + k₀) ^ n * (q + k₀) ^ m * Complex.exp (k₀ * (x : ℂ) + eta0)

/-- Definitional expansion of `pwfRho`. -/
theorem pwfRho_def (p q k₀ eta0 : ℂ) (n m : ℤ) (x : ℝ) :
    pwfRho p q k₀ eta0 n m x = (p + k₀) ^ n * (q + k₀) ^ m * Complex.exp (k₀ * (x : ℂ) + eta0) :=
  rfl

/-- Evaluation formula for `pwfRho`. -/
@[simp, grind =]
theorem pwfRho_apply (p q k₀ eta0 : ℂ) (n m : ℤ) (x : ℝ) :
    pwfRho p q k₀ eta0 n m x = (p + k₀) ^ n * (q + k₀) ^ m * Complex.exp (k₀ * (x : ℂ) + eta0) :=
  rfl

/-- Unextended dual plane-wave factor
`\sigma(l_0) = (p - l_0)^{-n} (q - l_0)^{-m} \exp(l_0 x + \zeta_0)`. -/
noncomputable def pwfSigma (p q l₀ zeta0 : ℂ) (n m : ℤ) (x : ℝ) : ℂ :=
  (p - l₀) ^ (-n) * (q - l₀) ^ (-m) * Complex.exp (l₀ * (x : ℂ) + zeta0)

/-- Definitional expansion of `pwfSigma`. -/
theorem pwfSigma_def (p q l₀ zeta0 : ℂ) (n m : ℤ) (x : ℝ) :
    pwfSigma p q l₀ zeta0 n m x =
      (p - l₀) ^ (-n) * (q - l₀) ^ (-m) * Complex.exp (l₀ * (x : ℂ) + zeta0) := rfl

/-- Evaluation formula for `pwfSigma`. -/
@[simp, grind =]
theorem pwfSigma_apply (p q l₀ zeta0 : ℂ) (n m : ℤ) (x : ℝ) :
    pwfSigma p q l₀ zeta0 n m x =
      (p - l₀) ^ (-n) * (q - l₀) ^ (-m) * Complex.exp (l₀ * (x : ℂ) + zeta0) := rfl

/-- Extended plane-wave factor
`\rho(k_0) = (p + k_0)^n (q + k_0)^m \exp(k_0 x + C_{\mathrm{int}}(x) + \eta_0)`. -/
noncomputable def pwfRhoExt (p q k₀ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ) : ℂ :=
  (p + k₀) ^ n * (q + k₀) ^ m * Complex.exp (k₀ * (x : ℂ) + CInt x + eta0)

/-- Definitional expansion of `pwfRhoExt`. -/
theorem pwfRhoExt_def (p q k₀ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ) :
    pwfRhoExt p q k₀ eta0 CInt n m x =
      (p + k₀) ^ n * (q + k₀) ^ m * Complex.exp (k₀ * (x : ℂ) + CInt x + eta0) := rfl

/-- Evaluation formula for `pwfRhoExt`. -/
@[simp, grind =]
theorem pwfRhoExt_apply (p q k₀ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ) :
    pwfRhoExt p q k₀ eta0 CInt n m x =
      (p + k₀) ^ n * (q + k₀) ^ m * Complex.exp (k₀ * (x : ℂ) + CInt x + eta0) := rfl

/-- Extended dual plane-wave factor
`\sigma(l_0) = (p - l_0)^{-n} (q - l_0)^{-m} \exp(l_0 x + C_{\mathrm{int}}(x) + \zeta_0)`. -/
noncomputable def pwfSigmaExt (p q l₀ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ) : ℂ :=
  (p - l₀) ^ (-n) * (q - l₀) ^ (-m) * Complex.exp (l₀ * (x : ℂ) + CInt x + zeta0)

/-- Definitional expansion of `pwfSigmaExt`. -/
theorem pwfSigmaExt_def (p q l₀ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ) :
    pwfSigmaExt p q l₀ zeta0 CInt n m x =
      (p - l₀) ^ (-n) * (q - l₀) ^ (-m) * Complex.exp (l₀ * (x : ℂ) + CInt x + zeta0) := rfl

/-- Evaluation formula for `pwfSigmaExt`. -/
@[simp, grind =]
theorem pwfSigmaExt_apply (p q l₀ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ) :
    pwfSigmaExt p q l₀ zeta0 CInt n m x =
      (p - l₀) ^ (-n) * (q - l₀) ^ (-m) * Complex.exp (l₀ * (x : ℂ) + CInt x + zeta0) := rfl

/-- With zero integral term, `pwfRhoExt` reduces to `pwfRho`. -/
theorem pwfRhoExt_zero (p q k₀ eta0 : ℂ) (n m : ℤ) (x : ℝ) :
    pwfRhoExt p q k₀ eta0 0 n m x = pwfRho p q k₀ eta0 n m x := by
  simp [pwfRhoExt_apply, pwfRho_apply]

/-- With zero integral term, `pwfSigmaExt` reduces to `pwfSigma`. -/
theorem pwfSigmaExt_zero (p q l₀ zeta0 : ℂ) (n m : ℤ) (x : ℝ) :
    pwfSigmaExt p q l₀ zeta0 0 n m x = pwfSigma p q l₀ zeta0 n m x := by
  simp [pwfSigmaExt_apply, pwfSigma_apply]

/-- Forward `n`-shift of `pwfRhoExt`: `\widetilde{\rho} = (p + k_0) \rho` when `p + k_0 ≠ 0`. -/
theorem shiftN_pwfRhoExt (p q k₀ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ) (hp : p + k₀ ≠ 0) :
    shiftN (fun n m ↦ pwfRhoExt p q k₀ eta0 CInt n m x) n m =
      (p + k₀) * pwfRhoExt p q k₀ eta0 CInt n m x := by
  rw [shiftN_apply, pwfRhoExt_apply, pwfRhoExt_apply, zpow_add_one₀ hp]; ring

/-- Forward `m`-shift of `pwfRhoExt`: `\widehat{\rho} = (q + k_0) \rho` when `q + k_0 ≠ 0`. -/
theorem shiftM_pwfRhoExt (p q k₀ eta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ) (hq : q + k₀ ≠ 0) :
    shiftM (fun n m ↦ pwfRhoExt p q k₀ eta0 CInt n m x) n m =
      (q + k₀) * pwfRhoExt p q k₀ eta0 CInt n m x := by
  rw [shiftM_apply, pwfRhoExt_apply, pwfRhoExt_apply, zpow_add_one₀ hq]; ring

/-- Continuous `x`-derivative of `pwfRhoExt`: `\rho_x = (k_0 + c(x)) \rho`. -/
theorem hasDerivAt_pwfRhoExt (p q k₀ eta0 : ℂ) {CInt : ℝ → ℂ} {c_x : ℂ} (n m : ℤ) {x : ℝ}
    (hC : HasDerivAt CInt c_x x) :
    HasDerivAt (fun t ↦ pwfRhoExt p q k₀ eta0 CInt n m t)
      ((k₀ + c_x) * pwfRhoExt p q k₀ eta0 CInt n m x) x := by
  simp_rw [pwfRhoExt_apply]
  have hlin : HasDerivAt (fun t : ℝ ↦ k₀ * (t : ℂ) + CInt t + eta0) (k₀ + c_x) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul k₀).add hC).add_const eta0
  refine (hlin.cexp.const_mul ((p + k₀) ^ n * (q + k₀) ^ m)).congr_deriv ?_; ring

/-- Concrete `x`-derivative of `pwfRhoExt` with `CInt(x) = \int_0^x c(t)\,dt` for continuous `c`. -/
theorem hasDerivAt_pwfRhoExt_integral (p q k₀ eta0 : ℂ) {c : ℝ → ℂ} (hc : Continuous c)
    (n m : ℤ) (x : ℝ) :
    HasDerivAt (fun t ↦ pwfRhoExt p q k₀ eta0 (fun τ ↦ ∫ s in (0 : ℝ)..τ, c s) n m t)
      ((k₀ + c x) * pwfRhoExt p q k₀ eta0 (fun τ ↦ ∫ s in (0 : ℝ)..τ, c s) n m x) x :=
  hasDerivAt_pwfRhoExt p q k₀ eta0 n m
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hc.continuousAt)

/-- Forward `n`-shift of `pwfSigmaExt`: `(p - l_0) \widetilde{\sigma} = \sigma` when
`p - l_0 ≠ 0`. -/
theorem shiftN_pwfSigmaExt (p q l₀ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (hp : p - l₀ ≠ 0) :
    (p - l₀) * shiftN (fun n m ↦ pwfSigmaExt p q l₀ zeta0 CInt n m x) n m =
      pwfSigmaExt p q l₀ zeta0 CInt n m x := by
  rw [shiftN_apply, pwfSigmaExt_apply, pwfSigmaExt_apply,
    show -n = -(n + 1) + 1 by ring, zpow_add_one₀ hp]; ring

/-- Forward `m`-shift of `pwfSigmaExt`: `(q - l_0) \widehat{\sigma} = \sigma` when
`q - l_0 ≠ 0`. -/
theorem shiftM_pwfSigmaExt (p q l₀ zeta0 : ℂ) (CInt : ℝ → ℂ) (n m : ℤ) (x : ℝ)
    (hq : q - l₀ ≠ 0) :
    (q - l₀) * shiftM (fun n m ↦ pwfSigmaExt p q l₀ zeta0 CInt n m x) n m =
      pwfSigmaExt p q l₀ zeta0 CInt n m x := by
  rw [shiftM_apply, pwfSigmaExt_apply, pwfSigmaExt_apply,
    show -m = -(m + 1) + 1 by ring, zpow_add_one₀ hq]; ring

/-- Continuous `x`-derivative of `pwfSigmaExt`: `\sigma_x = (l_0 + c(x)) \sigma`. -/
theorem hasDerivAt_pwfSigmaExt (p q l₀ zeta0 : ℂ) {CInt : ℝ → ℂ} {c_x : ℂ} (n m : ℤ) {x : ℝ}
    (hC : HasDerivAt CInt c_x x) :
    HasDerivAt (fun t ↦ pwfSigmaExt p q l₀ zeta0 CInt n m t)
      ((l₀ + c_x) * pwfSigmaExt p q l₀ zeta0 CInt n m x) x := by
  simp_rw [pwfSigmaExt_apply]
  have hlin : HasDerivAt (fun t : ℝ ↦ l₀ * (t : ℂ) + CInt t + zeta0) (l₀ + c_x) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul l₀).add hC).add_const zeta0
  refine (hlin.cexp.const_mul ((p - l₀) ^ (-n) * (q - l₀) ^ (-m))).congr_deriv ?_; ring

/-- Concrete `x`-derivative of `pwfSigmaExt` with `CInt(x) = \int_0^x c(t)\,dt` for continuous `c`.
-/
theorem hasDerivAt_pwfSigmaExt_integral (p q l₀ zeta0 : ℂ) {c : ℝ → ℂ} (hc : Continuous c)
    (n m : ℤ) (x : ℝ) :
    HasDerivAt (fun t ↦ pwfSigmaExt p q l₀ zeta0 (fun τ ↦ ∫ s in (0 : ℝ)..τ, c s) n m t)
      ((l₀ + c x) * pwfSigmaExt p q l₀ zeta0 (fun τ ↦ ∫ s in (0 : ℝ)..τ, c s) n m x) x :=
  hasDerivAt_pwfSigmaExt p q l₀ zeta0 n m
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hc.continuousAt)

/-- Forward `n`-shift of unextended `pwfRho`: `\widetilde{\rho} = (p + k_0)\rho`. -/
theorem shiftN_pwfRho (p q k₀ eta0 : ℂ) (n m : ℤ) (x : ℝ) (hp : p + k₀ ≠ 0) :
    shiftN (fun n m ↦ pwfRho p q k₀ eta0 n m x) n m = (p + k₀) * pwfRho p q k₀ eta0 n m x := by
  simpa [← pwfRhoExt_zero] using shiftN_pwfRhoExt p q k₀ eta0 0 n m x hp

/-- Forward `m`-shift of unextended `pwfRho`: `\widehat{\rho} = (q + k_0)\rho`. -/
theorem shiftM_pwfRho (p q k₀ eta0 : ℂ) (n m : ℤ) (x : ℝ) (hq : q + k₀ ≠ 0) :
    shiftM (fun n m ↦ pwfRho p q k₀ eta0 n m x) n m = (q + k₀) * pwfRho p q k₀ eta0 n m x := by
  simpa [← pwfRhoExt_zero] using shiftM_pwfRhoExt p q k₀ eta0 0 n m x hq

/-- Continuous `x`-derivative of unextended `pwfRho`: `\rho_x = k_0 \rho`. -/
theorem hasDerivAt_pwfRho (p q k₀ eta0 : ℂ) (n m : ℤ) (x : ℝ) :
    HasDerivAt (fun t ↦ pwfRho p q k₀ eta0 n m t) (k₀ * pwfRho p q k₀ eta0 n m x) x := by
  simpa [← pwfRhoExt_zero] using
    hasDerivAt_pwfRhoExt p q k₀ eta0 n m (hasDerivAt_const x (0 : ℂ))

/-- Forward `n`-shift of unextended `pwfSigma`: `(p - l_0)\widetilde{\sigma} = \sigma`. -/
theorem shiftN_pwfSigma (p q l₀ zeta0 : ℂ) (n m : ℤ) (x : ℝ) (hp : p - l₀ ≠ 0) :
    (p - l₀) * shiftN (fun n m ↦ pwfSigma p q l₀ zeta0 n m x) n m =
      pwfSigma p q l₀ zeta0 n m x := by
  simpa [← pwfSigmaExt_zero] using shiftN_pwfSigmaExt p q l₀ zeta0 0 n m x hp

/-- Forward `m`-shift of unextended `pwfSigma`: `(q - l_0)\widehat{\sigma} = \sigma`. -/
theorem shiftM_pwfSigma (p q l₀ zeta0 : ℂ) (n m : ℤ) (x : ℝ) (hq : q - l₀ ≠ 0) :
    (q - l₀) * shiftM (fun n m ↦ pwfSigma p q l₀ zeta0 n m x) n m =
      pwfSigma p q l₀ zeta0 n m x := by
  simpa [← pwfSigmaExt_zero] using shiftM_pwfSigmaExt p q l₀ zeta0 0 n m x hq

/-- Continuous `x`-derivative of unextended `pwfSigma`: `\sigma_x = l_0 \sigma`. -/
theorem hasDerivAt_pwfSigma (p q l₀ zeta0 : ℂ) (n m : ℤ) (x : ℝ) :
    HasDerivAt (fun t ↦ pwfSigma p q l₀ zeta0 n m t) (l₀ * pwfSigma p q l₀ zeta0 n m x) x := by
  simpa [← pwfSigmaExt_zero] using
    hasDerivAt_pwfSigmaExt p q l₀ zeta0 n m (hasDerivAt_const x (0 : ℂ))

end PlaneWaveFactors

/-! ### 2. Case 1: Diagonal Sylvester & Dispersion Solution (`\eqref{M-1}`) -/

section Case1Diagonal

/-- Diagonal Cauchy matrix `M_{i,j} = r_i s_j / (k_i + l_j)` (`\eqref{M-1}`). -/
noncomputable def diagCauchyMatrix {N : ℕ} (k l r s : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ r i * s j / (k i + l j)

/-- Definitional expansion of `diagCauchyMatrix`. -/
theorem diagCauchyMatrix_def {N : ℕ} (k l r s : Fin N → ℂ) :
    diagCauchyMatrix k l r s = Matrix.of fun i j ↦ r i * s j / (k i + l j) := rfl

/-- Entrywise evaluation of `diagCauchyMatrix`. -/
@[simp, grind =]
theorem diagCauchyMatrix_apply {N : ℕ} (k l r s : Fin N → ℂ) (i j : Fin N) :
    diagCauchyMatrix k l r s i j = r i * s j / (k i + l j) := rfl

/-- Sylvester equation `K M + M L = r s^T` for diagonal `K = diag(k)` and `L = diag(l)`. -/
theorem diagSylvester_eq {N : ℕ} (k l r s : Fin N → ℂ) (hkl : ∀ i j, k i + l j ≠ 0) :
    Matrix.diagonal k * diagCauchyMatrix k l r s +
      diagCauchyMatrix k l r s * Matrix.diagonal l = vecMulVec r s := by
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    diagCauchyMatrix_apply, vecMulVec_apply]
  have h := hkl i j
  field_simp

/-- Spectral coprimality `IsCoprime K.charpoly (-L).charpoly` for diagonal `K, L` with
`k_i + l_j ≠ 0`. -/
theorem diagIsCoprime_charpoly {N : ℕ} (k l : Fin N → ℂ) (hkl : ∀ i j, k i + l j ≠ 0) :
    IsCoprime (Matrix.diagonal k).charpoly (-Matrix.diagonal l).charpoly := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
  intro μ
  have hneg : -Matrix.diagonal l = Matrix.diagonal (fun j ↦ -l j) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hneg, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
  simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, sub_neg_eq_add]
  by_cases hk : (∏ i : Fin N, (μ - k i)) = 0
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hk
    exact Or.inr (Finset.prod_ne_zero_iff.mpr fun j _ hjl ↦
      hkl i j (by rw [← sub_eq_zero.mp hi, hjl]))
  · exact Or.inl hk

/-- Complete verification of Case 1 (diagonal `K, L, C(x)`) Sylvester, discrete `(n, m)`-shift,
continuous `x`-derivative, and commutation conditions for the first-type extended system. -/
theorem diag_dispersion_ext1 {N : ℕ} (p q : ℂ) (k l eta0 zeta0 : Fin N → ℂ)
    (CInt c : ℝ → Fin N → ℂ)
    (hC : ∀ i x, HasDerivAt (fun t ↦ CInt t i) (c x i) x)
    (hpK : ∀ i, p + k i ≠ 0) (hqK : ∀ i, q + k i ≠ 0)
    (hpL : ∀ i, p - l i ≠ 0) (hqL : ∀ i, q - l i ≠ 0)
    (hkl : ∀ i j, k i + l j ≠ 0) :
    let K := Matrix.diagonal k
    let L := Matrix.diagonal l
    let C : ℝ → Matrix (Fin N) (Fin N) ℂ := fun x ↦ Matrix.diagonal (c x)
    let r : ℤ → ℤ → ℝ → Fin N → ℂ :=
      fun n m x i ↦ pwfRhoExt p q (k i) (eta0 i) (fun t ↦ CInt t i) n m x
    let s : ℤ → ℤ → ℝ → Fin N → ℂ :=
      fun n m x j ↦ pwfSigmaExt p q (l j) (zeta0 j) (fun t ↦ CInt t j) n m x
    let M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun n m x ↦ diagCauchyMatrix k l (r n m x) (s n m x)
    IsCoprime K.charpoly (-L).charpoly ∧
    (∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x)) ∧
    (∀ n m x, shiftN (fun n m ↦ r n m x) n m = (p • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, shiftM (fun n m ↦ r n m x) n m = (q • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, (p • 1 - L) *ᵥ shiftN (fun n m ↦ s n m x) n m = s n m x) ∧
    (∀ n m x, (q • 1 - L) *ᵥ shiftM (fun n m ↦ s n m x) n m = s n m x) ∧
    (∀ n m x i, HasDerivAt (fun t ↦ r n m t i) (((K + C x) *ᵥ r n m x) i) x) ∧
    (∀ n m x j, HasDerivAt (fun t ↦ s n m t j) (((Lᵀ + (C x)ᵀ) *ᵥ s n m x) j) x) ∧
    (∀ x, Commute (C x) L ∧ Commute (C x) K) := by
  refine ⟨diagIsCoprime_charpoly k l hkl, fun n m x ↦ diagSylvester_eq k l _ _ hkl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m x; ext i
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, ← add_mul] using
      shiftN_pwfRhoExt p q (k i) (eta0 i) (fun t ↦ CInt t i) n m x (hpK i)
  · intro n m x; ext i
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, ← add_mul] using
      shiftM_pwfRhoExt p q (k i) (eta0 i) (fun t ↦ CInt t i) n m x (hqK i)
  · intro n m x; ext j
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, ← sub_mul] using
      shiftN_pwfSigmaExt p q (l j) (zeta0 j) (fun t ↦ CInt t j) n m x (hpL j)
  · intro n m x; ext j
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, ← sub_mul] using
      shiftM_pwfSigmaExt p q (l j) (zeta0 j) (fun t ↦ CInt t j) n m x (hqL j)
  · intro n m x i
    simpa [Matrix.add_mulVec, Matrix.mulVec_diagonal, add_mul] using
      hasDerivAt_pwfRhoExt p q (k i) (eta0 i) n m (hC i x)
  · intro n m x j
    simpa [Matrix.add_mulVec, Matrix.mulVec_diagonal, add_mul] using
      hasDerivAt_pwfSigmaExt p q (l j) (zeta0 j) n m (hC j x)
  · intro x
    refine ⟨?_, ?_⟩ <;>
    · rw [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; ring

/-- Unextended (`CInt = 0`) Case 1 diagonal verification for `SemiDiscreteKP` and second-type
dressed systems. -/
theorem diag_dispersion_base {N : ℕ} (p q : ℂ) (k l eta0 zeta0 : Fin N → ℂ)
    (hpK : ∀ i, p + k i ≠ 0) (hqK : ∀ i, q + k i ≠ 0)
    (hpL : ∀ i, p - l i ≠ 0) (hqL : ∀ i, q - l i ≠ 0)
    (hkl : ∀ i j, k i + l j ≠ 0) :
    let K := Matrix.diagonal k
    let L := Matrix.diagonal l
    let r : ℤ → ℤ → ℝ → Fin N → ℂ := fun n m x i ↦ pwfRho p q (k i) (eta0 i) n m x
    let s : ℤ → ℤ → ℝ → Fin N → ℂ := fun n m x j ↦ pwfSigma p q (l j) (zeta0 j) n m x
    let M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun n m x ↦ diagCauchyMatrix k l (r n m x) (s n m x)
    IsCoprime K.charpoly (-L).charpoly ∧
    (∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x)) ∧
    (∀ n m x, shiftN r n m x = (p • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, shiftM r n m x = (q • 1 + K) *ᵥ r n m x) ∧
    (∀ n m x, shiftN s n m x ᵥ* (p • 1 - L) = s n m x) ∧
    (∀ n m x, shiftM s n m x ᵥ* (q • 1 - L) = s n m x) ∧
    (∀ n m x i, HasDerivAt (fun t ↦ r n m t i) ((K *ᵥ r n m x) i) x) ∧
    (∀ n m x j, HasDerivAt (fun t ↦ s n m t j) ((s n m x ᵥ* L) j) x) := by
  refine ⟨diagIsCoprime_charpoly k l hkl, fun n m x ↦ diagSylvester_eq k l _ _ hkl,
    fun n m x ↦ funext fun i ↦ by
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, ← add_mul] using
        shiftN_pwfRho p q (k i) (eta0 i) n m x (hpK i),
    fun n m x ↦ funext fun i ↦ by
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, ← add_mul] using
        shiftM_pwfRho p q (k i) (eta0 i) n m x (hqK i),
    fun n m x ↦ funext fun j ↦ by
      simpa [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_diagonal, mul_comm,
        ← sub_mul] using shiftN_pwfSigma p q (l j) (zeta0 j) n m x (hpL j),
    fun n m x ↦ funext fun j ↦ by
      simpa [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_diagonal, mul_comm,
        ← sub_mul] using shiftM_pwfSigma p q (l j) (zeta0 j) n m x (hqL j),
    fun n m x i ↦ by
      simpa [Matrix.mulVec_diagonal, mul_comm] using hasDerivAt_pwfRho p q (k i) (eta0 i) n m x,
    fun n m x j ↦ by
      simpa [Matrix.vecMul_diagonal] using
        (hasDerivAt_pwfSigma p q (l j) (zeta0 j) n m x).congr_deriv (mul_comm _ _)⟩

end Case1Diagonal

/-! ### 3. Case 2: Jordan Block Matrix Algebra & Sylvester Identity (`\eqref{FGH-2}`) -/

section Case2JordanMatrices

/-- Lower-triangular `N × N` Jordan block `J^{[N]}(a)` with `a` on the diagonal and `1` on the
first subdiagonal. -/
def jordanBlock (N : ℕ) (a : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i j : Fin N) ↦
    if (i : ℕ) = j then a else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional expansion of `jordanBlock`. -/
theorem jordanBlock_def (N : ℕ) (a : ℂ) :
    jordanBlock N a = Matrix.of fun (i j : Fin N) ↦
      if (i : ℕ) = j then a else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `jordanBlock`. -/
@[simp, grind =]
theorem jordanBlock_apply (N : ℕ) (a : ℂ) (i j : Fin N) :
    jordanBlock N a i j =
      if (i : ℕ) = j then a else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := rfl

/-- Lower-triangular Toeplitz matrix `T^{[N]}(r)` with `T_{i,j} = r_{i-j}` for `j ≤ i` and `0`
otherwise. -/
def lowerToeplitz (N : ℕ) (r : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i j : Fin N) ↦
    if (j : ℕ) ≤ i then r ⟨(i : ℕ) - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0

/-- Definitional expansion of `lowerToeplitz`. -/
theorem lowerToeplitz_def (N : ℕ) (r : Fin N → ℂ) :
    lowerToeplitz N r = Matrix.of fun (i j : Fin N) ↦
      if (j : ℕ) ≤ i then r ⟨(i : ℕ) - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0 :=
  rfl

/-- Entrywise evaluation of `lowerToeplitz`. -/
@[simp, grind =]
theorem lowerToeplitz_apply (N : ℕ) (r : Fin N → ℂ) (i j : Fin N) :
    lowerToeplitz N r i j =
      if (j : ℕ) ≤ i then r ⟨(i : ℕ) - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0 :=
  rfl

/-- Skew lower-triangular Toeplitz matrix `H^{[N]}(s)` with `H_{i,j} = s_{i+j}` for `i + j < N` and
`0` otherwise. -/
def skewLowerToeplitz (N : ℕ) (s : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i j : Fin N) ↦ if h : (i : ℕ) + j < N then s ⟨(i : ℕ) + j, h⟩ else 0

/-- Definitional expansion of `skewLowerToeplitz`. -/
theorem skewLowerToeplitz_def (N : ℕ) (s : Fin N → ℂ) :
    skewLowerToeplitz N s =
      Matrix.of fun (i j : Fin N) ↦ if h : (i : ℕ) + j < N then s ⟨(i : ℕ) + j, h⟩ else 0 := rfl

/-- Entrywise evaluation of `skewLowerToeplitz`. -/
@[simp, grind =]
theorem skewLowerToeplitz_apply (N : ℕ) (s : Fin N → ℂ) (i j : Fin N) :
    skewLowerToeplitz N s i j = if h : (i : ℕ) + j < N then s ⟨(i : ℕ) + j, h⟩ else 0 := rfl

/-- Rectangular `N × M` Jordan Cauchy kernel
`G_{i,j} = C(i + j, i) (-1)^{i+j} / (a + b)^{i+j+1}`. -/
noncomputable def cauchyJordanRect (N M : ℕ) (a b : ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun (i : Fin N) (j : Fin M) ↦
    (Nat.choose ((i : ℕ) + j) i : ℂ) * (-1 : ℂ) ^ ((i : ℕ) + j) / (a + b) ^ ((i : ℕ) + j + 1)

/-- Definitional expansion of `cauchyJordanRect`. -/
theorem cauchyJordanRect_def (N M : ℕ) (a b : ℂ) :
    cauchyJordanRect N M a b = Matrix.of fun (i : Fin N) (j : Fin M) ↦
      (Nat.choose ((i : ℕ) + j) i : ℂ) * (-1 : ℂ) ^ ((i : ℕ) + j) /
        (a + b) ^ ((i : ℕ) + j + 1) := rfl

/-- Entrywise evaluation of `cauchyJordanRect`. -/
@[simp, grind =]
theorem cauchyJordanRect_apply (N M : ℕ) (a b : ℂ) (i : Fin N) (j : Fin M) :
    cauchyJordanRect N M a b i j =
      (Nat.choose ((i : ℕ) + j) i : ℂ) * (-1 : ℂ) ^ ((i : ℕ) + j) /
        (a + b) ^ ((i : ℕ) + j + 1) := rfl

/-- Square `N × N` Jordan Cauchy kernel `G^{[N;N]}_{JJ}(a; b)`. -/
noncomputable def cauchyJordanMatrix (N : ℕ) (a b : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i j : Fin N) ↦
    (Nat.choose ((i : ℕ) + j) i : ℂ) * (-1 : ℂ) ^ ((i : ℕ) + j) / (a + b) ^ ((i : ℕ) + j + 1)

/-- Definitional expansion of `cauchyJordanMatrix`. -/
theorem cauchyJordanMatrix_def (N : ℕ) (a b : ℂ) :
    cauchyJordanMatrix N a b = Matrix.of fun (i j : Fin N) ↦
      (Nat.choose ((i : ℕ) + j) i : ℂ) * (-1 : ℂ) ^ ((i : ℕ) + j) /
        (a + b) ^ ((i : ℕ) + j + 1) := rfl

/-- Entrywise evaluation of `cauchyJordanMatrix`. -/
@[simp, grind =]
theorem cauchyJordanMatrix_apply (N : ℕ) (a b : ℂ) (i j : Fin N) :
    cauchyJordanMatrix N a b i j =
      (Nat.choose ((i : ℕ) + j) i : ℂ) * (-1 : ℂ) ^ ((i : ℕ) + j) /
        (a + b) ^ ((i : ℕ) + j + 1) := rfl

/-- Square specialization of `cauchyJordanRect`. -/
theorem cauchyJordanRect_self (N : ℕ) (a b : ℂ) :
    cauchyJordanRect N N a b = cauchyJordanMatrix N a b := rfl

/-- Row action of `jordanBlock N a` on a vector `f`. -/
theorem sum_jordanBlock_mul {N : ℕ} (a : ℂ) (f : Fin N → ℂ) (i : Fin N) :
    ∑ k : Fin N, jordanBlock N a i k * f k =
      a * f i + if h : 0 < (i : ℕ) then f ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
  by_cases hi : 0 < (i : ℕ)
  · let i₁ : Fin N := ⟨(i : ℕ) - 1, by omega⟩
    have hne : i ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ {i, i₁}) (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h1 : (i : ℕ) ≠ k := fun h ↦ hk.1 (Fin.ext h.symm)
      have h2 : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hk.2 (Fin.ext (by dsimp [i₁]; omega))
      simp [jordanBlock_apply, h1, h2]), Finset.sum_pair hne]
    simp [jordanBlock_apply, show (i : ℕ) = (i₁ : ℕ) + 1 by dsimp [i₁]; omega]
  · rw [Finset.sum_eq_single i (fun k _ hk ↦ by
      have h1 : (i : ℕ) ≠ k := fun h ↦ hk (Fin.ext h.symm)
      have h2 : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
      simp [jordanBlock_apply, h1, h2]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [jordanBlock_apply, hi]

/-- Column action of `jordanBlock N b` on a row vector `g`. -/
theorem sum_mul_jordanBlock {N : ℕ} (b : ℂ) (g : Fin N → ℂ) (j : Fin N) :
    ∑ k : Fin N, g k * jordanBlock N b k j =
      g j * b + if h : (j : ℕ) + 1 < N then g ⟨(j : ℕ) + 1, h⟩ else 0 := by
  by_cases hj : (j : ℕ) + 1 < N
  · let j₁ : Fin N := ⟨(j : ℕ) + 1, hj⟩
    have hne : j ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ {j, j₁}) (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h1 : (k : ℕ) ≠ j := fun h ↦ hk.1 (Fin.ext h)
      have h2 : (k : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hk.2 (Fin.ext (by dsimp [j₁]; exact h))
      simp [jordanBlock_apply, h1, h2]), Finset.sum_pair hne]
    have h1 : (j₁ : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h.symm)
    have h2 : (j₁ : ℕ) = (j : ℕ) + 1 := rfl
    rw [jordanBlock_apply, ite_eq_left rfl, jordanBlock_apply, ite_eq_right h1,
      ite_eq_left h2, mul_one]
    congr 1
    simp [j₁, hj]
  · rw [Finset.sum_eq_single j (fun k _ hk ↦ by
      have h1 : (k : ℕ) ≠ j := fun h ↦ hk (Fin.ext h)
      have h2 : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [jordanBlock_apply, h1, h2]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [jordanBlock_apply, hj]

/-- Column action of `(jordanBlock M b)ᵀ` on a row vector `g`. -/
theorem sum_mul_jordanBlock_transpose {M : ℕ} (b : ℂ) (g : Fin M → ℂ) (j : Fin M) :
    ∑ k : Fin M, g k * (jordanBlock M b)ᵀ k j =
      g j * b + if h : 0 < (j : ℕ) then g ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
  simp_rw [Matrix.transpose_apply, mul_comm (g _)]; exact sum_jordanBlock_mul b g j

/-- Row action of `(jordanBlock N a)ᵀ` on a vector `f`. -/
theorem sum_jordanBlock_transpose_mul {N : ℕ} (a : ℂ) (f : Fin N → ℂ) (i : Fin N) :
    ∑ k : Fin N, (jordanBlock N a)ᵀ i k * f k =
      a * f i + if h : (i : ℕ) + 1 < N then f ⟨(i : ℕ) + 1, h⟩ else 0 := by
  simp_rw [Matrix.transpose_apply, mul_comm _ (f _)]; exact sum_mul_jordanBlock a f i

/-- Commutativity of `jordanBlock N a` and `lowerToeplitz N r`. -/
theorem jordanBlock_mul_lowerToeplitz (N : ℕ) (a : ℂ) (r : Fin N → ℂ) :
    jordanBlock N a * lowerToeplitz N r = lowerToeplitz N r * jordanBlock N a := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_jordanBlock_mul, sum_mul_jordanBlock,
    mul_comm a (lowerToeplitz N r i j)]
  congr 1; simp only [lowerToeplitz_apply]
  split_ifs with h1 h2 h3 h4 h5 <;> first | omega | rfl | (congr 1; ext; dsimp; omega)

/-- Commutativity of two Jordan blocks `jordanBlock N a` and `jordanBlock N b`. -/
theorem jordanBlock_comm_jordanBlock (N : ℕ) (a b : ℂ) :
    Commute (jordanBlock N a) (jordanBlock N b) := by
  have hj : jordanBlock N b = lowerToeplitz N
      (fun i : Fin N ↦ if (i : ℕ) = 0 then b else if (i : ℕ) = 1 then 1 else 0) := by
    ext i j
    simp only [jordanBlock_apply, lowerToeplitz_apply]
    by_cases hle : (j : ℕ) ≤ i
    · rw [ite_eq_left hle]; split_ifs <;> first | omega | rfl
    · rw [ite_eq_right hle, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [Commute, SemiconjBy, hj]
  exact jordanBlock_mul_lowerToeplitz N a _

/-- Intertwining relation
`skewLowerToeplitz N s * jordanBlock N b = (jordanBlock N b)ᵀ * skewLowerToeplitz N s`. -/
theorem skewLowerToeplitz_mul_jordanBlock (N : ℕ) (b : ℂ) (s : Fin N → ℂ) :
    skewLowerToeplitz N s * jordanBlock N b = (jordanBlock N b)ᵀ * skewLowerToeplitz N s := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul_jordanBlock, sum_jordanBlock_transpose_mul,
    mul_comm (skewLowerToeplitz N s i j) b]
  congr 1; simp only [skewLowerToeplitz_apply]
  split_ifs with h1 h2 h3 h4 h5 <;> first | omega | rfl | (congr 1; ext; dsimp; omega)

private theorem jordanBlock_mul_cauchyJordanRect_add (N M : ℕ) (a b : ℂ) (hab : a + b ≠ 0)
    (i : Fin N) (j : Fin M) :
    (jordanBlock N a * cauchyJordanRect N M a b +
      cauchyJordanRect N M a b * (jordanBlock M b)ᵀ) i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 := by
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    sum_jordanBlock_mul, sum_mul_jordanBlock_transpose]
  by_cases hi : 0 < (i : ℕ) <;> by_cases hj : 0 < (j : ℕ)
  · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (i : ℕ) ≠ 0)
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (j : ℕ) ≠ 0)
    split_ifs <;> try omega
    simp only [cauchyJordanRect_apply, hi', hj', show i' + 1 - 1 = i' by omega,
      show j' + 1 - 1 = j' by omega]
    have hch : Nat.choose (i' + 1 + (j' + 1)) (i' + 1) =
        Nat.choose (i' + (j' + 1)) i' + Nat.choose (i' + 1 + j') (i' + 1) := by
      rw [show i' + 1 + (j' + 1) = (i' + j' + 1) + 1 by ring,
        show i' + (j' + 1) = i' + j' + 1 by ring,
        show i' + 1 + j' = i' + j' + 1 by ring, Nat.choose_succ_succ', add_comm]
    rw [hch, Nat.cast_add, show i' + (j' + 1) + 1 = i' + j' + 2 by ring,
      show i' + 1 + j' + 1 = i' + j' + 2 by ring,
      show i' + 1 + (j' + 1) + 1 = i' + j' + 3 by ring,
      show (-1 : ℂ) ^ (i' + 1 + (j' + 1)) = (-1 : ℂ) ^ (i' + j') by
        rw [show i' + 1 + (j' + 1) = (i' + j') + 2 by ring, pow_add]; norm_num,
      show (-1 : ℂ) ^ (i' + (j' + 1)) = -((-1 : ℂ) ^ (i' + j')) by
        rw [show i' + (j' + 1) = (i' + j') + 1 by ring, pow_succ]; ring,
      show (-1 : ℂ) ^ (i' + 1 + j') = -((-1 : ℂ) ^ (i' + j')) by
        rw [show i' + 1 + j' = (i' + j') + 1 by ring, pow_succ]; ring]
    field_simp; ring
  · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (i : ℕ) ≠ 0)
    have hj0 : (j : ℕ) = 0 := by omega
    split_ifs <;> try omega
    simp only [cauchyJordanRect_apply, hi', hj0, show i' + 1 - 1 = i' by omega,
      show Nat.choose (i' + 1 + 0) (i' + 1) = 1 by simp,
      show Nat.choose (i' + 0) i' = 1 by simp]
    rw [show (-1 : ℂ) ^ (i' + 1 + 0) = -((-1 : ℂ) ^ (i' + 0)) by
        rw [show i' + 1 + 0 = (i' + 0) + 1 by ring, pow_succ]; ring,
      show (a + b) ^ (i' + 1 + 0 + 1) = (a + b) ^ (i' + 0 + 1) * (a + b) by
        rw [show i' + 1 + 0 + 1 = (i' + 0 + 1) + 1 by ring, pow_succ]]
    field_simp; ring
  · have hi0 : (i : ℕ) = 0 := by omega
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (j : ℕ) ≠ 0)
    split_ifs <;> try omega
    simp only [cauchyJordanRect_apply, hi0, hj', show j' + 1 - 1 = j' by omega,
      show Nat.choose (0 + (j' + 1)) 0 = 1 by simp,
      show Nat.choose (0 + j') 0 = 1 by simp]
    rw [show (-1 : ℂ) ^ (0 + (j' + 1)) = -((-1 : ℂ) ^ (0 + j')) by
        rw [show 0 + (j' + 1) = (0 + j') + 1 by ring, pow_succ]; ring,
      show (a + b) ^ (0 + (j' + 1) + 1) = (a + b) ^ (0 + j' + 1) * (a + b) by
        rw [show 0 + (j' + 1) + 1 = (0 + j' + 1) + 1 by ring, pow_succ]]
    field_simp; ring
  · have hi0 : (i : ℕ) = 0 := by omega
    have hj0 : (j : ℕ) = 0 := by omega
    split_ifs <;> try omega
    simp only [cauchyJordanRect_apply, hi0, hj0, add_zero, Nat.choose_self, Nat.cast_one,
      pow_zero, mul_one]
    field_simp; ring

private theorem lowerToeplitz_mul_e00_mul_skewLowerToeplitz {N M : ℕ}
    (r : Fin N → ℂ) (s : Fin M → ℂ) :
    lowerToeplitz N r *
      (Matrix.of fun (u : Fin N) (v : Fin M) ↦
        if (u : ℕ) = 0 ∧ (v : ℕ) = 0 then (1 : ℂ) else 0) *
      skewLowerToeplitz M s = vecMulVec r s := by
  ext i j
  rw [Matrix.mul_apply]
  have hleft : ∀ v : Fin M,
      (lowerToeplitz N r *
        (Matrix.of fun (u : Fin N) (v : Fin M) ↦
          if (u : ℕ) = 0 ∧ (v : ℕ) = 0 then (1 : ℂ) else 0)) i v =
        if (v : ℕ) = 0 then r i else 0 := fun v ↦ by
    rw [Matrix.mul_apply]
    let u0 : Fin N := ⟨0, Fin.pos i⟩
    rw [Finset.sum_eq_single u0 (fun u _ hu ↦ by
      simp [show (u : ℕ) ≠ 0 from fun h ↦ hu (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ u0) h)]
    by_cases hv : (v : ℕ) = 0
    · rw [ite_eq_left hv]; simp [u0, hv]
    · rw [ite_eq_right hv]; simp [u0, hv]
  simp_rw [hleft]
  let v0 : Fin M := ⟨0, Fin.pos j⟩
  rw [Finset.sum_eq_single v0 (fun v _ hv ↦ by
    rw [ite_eq_right (fun h ↦ hv (Fin.ext h)), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ v0) h)]
  simp only [v0, ↓reduceIte, skewLowerToeplitz_apply, vecMulVec_apply]
  split_ifs with h0j
  · congr 2; ext; simp
  · exact absurd (by omega : (0 : ℕ) + (j : ℕ) < M) h0j

/-- Rectangular Jordan Sylvester identity for `N × M` Jordan blocks. -/
theorem jordanSylvester_rect_eq (N M : ℕ) (a b : ℂ) (hab : a + b ≠ 0)
    (r : Fin N → ℂ) (s : Fin M → ℂ) :
    jordanBlock N a * (lowerToeplitz N r * cauchyJordanRect N M a b * skewLowerToeplitz M s) +
      (lowerToeplitz N r * cauchyJordanRect N M a b * skewLowerToeplitz M s) * jordanBlock M b =
      vecMulVec r s := by
  let E00 : Matrix (Fin N) (Fin M) ℂ :=
    Matrix.of fun u v ↦ if (u : ℕ) = 0 ∧ (v : ℕ) = 0 then 1 else 0
  have hmid : jordanBlock N a * cauchyJordanRect N M a b +
      cauchyJordanRect N M a b * (jordanBlock M b)ᵀ = E00 := by
    ext i j; exact jordanBlock_mul_cauchyJordanRect_add N M a b hab i j
  calc jordanBlock N a * (lowerToeplitz N r * cauchyJordanRect N M a b * skewLowerToeplitz M s) +
        (lowerToeplitz N r * cauchyJordanRect N M a b * skewLowerToeplitz M s) * jordanBlock M b
      = (jordanBlock N a * lowerToeplitz N r) * cauchyJordanRect N M a b * skewLowerToeplitz M s +
        lowerToeplitz N r * cauchyJordanRect N M a b *
          (skewLowerToeplitz M s * jordanBlock M b) := by simp only [Matrix.mul_assoc]
    _ = lowerToeplitz N r *
          (jordanBlock N a * cauchyJordanRect N M a b +
            cauchyJordanRect N M a b * (jordanBlock M b)ᵀ) *
          skewLowerToeplitz M s := by
          rw [jordanBlock_mul_lowerToeplitz, skewLowerToeplitz_mul_jordanBlock]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = lowerToeplitz N r * E00 * skewLowerToeplitz M s := by rw [hmid]
    _ = vecMulVec r s := lowerToeplitz_mul_e00_mul_skewLowerToeplitz r s

/-- Case 2 Sylvester equation (`\eqref{FGH-2}`): for all `N : ℕ`, `a b : ℂ` with `a + b ≠ 0`, and
`r s : Fin N → ℂ`, `M = T(r) G(a, b) H(s)` solves `J(a) M + M J(b) = r s^T`. -/
theorem jordanSylvester_eq (N : ℕ) (a b : ℂ) (hab : a + b ≠ 0) (r s : Fin N → ℂ) :
    jordanBlock N a * (lowerToeplitz N r * cauchyJordanMatrix N a b * skewLowerToeplitz N s) +
      (lowerToeplitz N r * cauchyJordanMatrix N a b * skewLowerToeplitz N s) * jordanBlock N b =
      vecMulVec r s :=
  jordanSylvester_rect_eq N N a b hab r s

private theorem charpoly_of_lowerTriangular {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (d : ℂ)
    (hdiag : ∀ i : Fin N, M i i = d)
    (hupper : ∀ i j : Fin N, (i : ℕ) < (j : ℕ) → M i j = 0) :
    M.charpoly = (Polynomial.X - Polynomial.C d) ^ N := by
  change (Matrix.scalar (Fin N) Polynomial.X - M.map Polynomial.C).det =
    (Polynomial.X - Polynomial.C d) ^ N
  have htri : ((Matrix.scalar (Fin N) Polynomial.X -
      M.map Polynomial.C)ᵀ).BlockTriangular id := by
    intro i j hij
    have hlt : (j : ℕ) < (i : ℕ) := hij
    have hne : j ≠ i := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
    rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      ite_eq_right hne, Matrix.map_apply, hupper j i hlt, map_zero, sub_zero]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  simp [Matrix.scalar_apply, hdiag, Finset.prod_const]

/-- Characteristic polynomial of `jordanBlock N a`: `(X - C a) ^ N`. -/
theorem charpoly_jordanBlock (N : ℕ) (a : ℂ) :
    (jordanBlock N a).charpoly = (Polynomial.X - Polynomial.C a) ^ N :=
  charpoly_of_lowerTriangular (jordanBlock N a) a
    (fun i ↦ by simp [jordanBlock_apply])
    (fun i j hij ↦ by
      rw [jordanBlock_apply, ite_eq_right (by omega), ite_eq_right (by omega)])

/-- Characteristic polynomial of `-jordanBlock N b`: `(X - C (-b)) ^ N`. -/
theorem charpoly_neg_jordanBlock (N : ℕ) (b : ℂ) :
    (-jordanBlock N b).charpoly = (Polynomial.X - Polynomial.C (-b)) ^ N :=
  charpoly_of_lowerTriangular (-jordanBlock N b) (-b)
    (fun i ↦ by simp [jordanBlock_apply])
    (fun i j hij ↦ by
      rw [Matrix.neg_apply, jordanBlock_apply, ite_eq_right (by omega),
        ite_eq_right (by omega), neg_zero])

/-- Case 2 spectral coprimality: for all `N : ℕ` and `a b : ℂ` with `a + b ≠ 0`,
`IsCoprime (jordanBlock N a).charpoly (-jordanBlock N b).charpoly`. -/
theorem jordanIsCoprime_charpoly (N : ℕ) (a b : ℂ) (hab : a + b ≠ 0) :
    IsCoprime (jordanBlock N a).charpoly (-jordanBlock N b).charpoly := by
  rw [charpoly_jordanBlock, charpoly_neg_jordanBlock,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
  intro μ
  simp only [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, sub_neg_eq_add, ne_eq, pow_eq_zero_iff']
  by_cases h1 : μ - a = 0
  · exact Or.inr fun h ↦ hab (by rw [← sub_eq_zero.mp h1, h.1])
  · exact Or.inl fun h ↦ h1 h.1

end Case2JordanMatrices

end Papers.arxiv_2406_18101
