module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byron Droguett, Claudio Bórquez, "Casimir
   effect of a rough membrane in an Aether-like Lorentz-violating scenario", arXiv:2404.13187
   (v1), https://arxiv.org/abs/2404.13187v1, DOI: https://doi.org/10.1142/S0217751X24500982.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.ZetaRegularization
public import Papers.arxiv_2404_13187.ZeroTempCasimir

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Finite-Temperature Casimir Effect via Mellin Zeta Regularization

Formalization of Section 4, Eqs. (4.1)--(4.10) and Figs. 2--3 of Droguett and Bórquez,
*"Casimir effect of a rough membrane in an Aether-like Lorentz-violating scenario"*.

## Main declarations

- `matsubaraFreq`, `matsubaraMode`, `matsubaraMode_periodic`, `hasDerivAt_matsubaraMode`,
  `neg_deriv_deriv_matsubaraMode`, `finiteTempEigen`
- `finiteTempHeatKernel`, `finiteTempHeatKernel_eq_tsum`, `summable_finiteTempEigen`,
  `finiteTempSpectralZeta_eq_mellin`, `thermalZeroModeKernel`, `thermalPosModesKernel`,
  `finiteTempHeatKernel_eq_add_poisson`
- `finiteTempZetaZeroPart`, `finiteTempZetaPosPart`, `finiteTempZeta`,
  `finiteTempZeta_eq_series`, `analyticOnNhd_finiteTempZetaPosPart`,
  `finiteTempZetaZeroPartPaper`, `finiteTempZetaZeroPart_ne_paper`,
  `hasDerivAt_finiteTempZetaZeroPartPaper_zero`, `integral_inv_mul_thermalPosModesKernel`,
  `hasDerivAt_finiteTempZeta_zero`
- `spatialSpectralZeta_neg_half_eq_coe`, `finiteTempZetaDerivZero`,
  `finiteTempZetaDerivZero_eq`, `finiteTempCasimirEnergy`, `hasDerivAt_finiteTempZetaDerivZero`,
  `finiteTempCasimirEnergy_eq_neg_half_deriv`, `zeroTempCasimirEnergy_lt_finiteTempCasimirEnergy`,
  `finiteTempCasimirEnergy_strictAnti_xi`, `finiteTempCasimirEnergy_strictMono_temp`,
  `finiteTempCasimir_fig23_witness`

## Source correspondence

- `main.tex` (Section 4, Eqs. (4.1)--(4.10), Figs. 2--3):
  - Eq. (4.3): `hasDerivAt_finiteTempZetaDerivZero`,
    `finiteTempCasimirEnergy_eq_neg_half_deriv`
  - Eqs. (4.4)--(4.6): `matsubaraFreq`, `matsubaraMode`, `matsubaraMode_periodic`,
    `neg_deriv_deriv_matsubaraMode`, `finiteTempEigen`
  - Eq. (4.7): `finiteTempHeatKernel`, `finiteTempSpectralZeta_eq_mellin`
  - Eq. (4.8): `thermalZeroModeKernel`, `thermalPosModesKernel`, `finiteTempZeta`,
    `finiteTempZeta_eq_series`
  - Eq. (4.9): `hasDerivAt_finiteTempZeta_zero`, `finiteTempZetaDerivZero_eq`
  - Eq. (4.10): `finiteTempCasimirEnergy`, `finiteTempCasimirEnergy_eq_neg_half_deriv`
  - Figs. 2--3: `zeroTempCasimirEnergy_lt_finiteTempCasimirEnergy`,
    `finiteTempCasimirEnergy_strictMono_temp`, `finiteTempCasimir_fig23_witness`

## Formalization Notes

1. **Erratum #4 (missing `(1 + σ₁)^(-s)` on the `k = 0` term of Eq. (4.8))**: The
   Poisson-resummed zero-mode contribution omits `(1 + σ₁)^(-s)`
   (`finiteTempZetaZeroPart_ne_paper`), since `spatialSpectralZeta σ₁ r₁ r₂ (s - 1/2)` carries
   `(1 + σ₁)^(s - 1/2)` while `1 / √(1 + σ₁)` carries `(1 + σ₁)^(-1/2)`. At `s = 0`,
   `(1 + σ₁)^0 = 1` and `s / Γ(s + 1) = 0`, so `ζ'_O(0)` (Eq. (4.9)) and `E_C` (Eq. (4.10))
   remain exact (`hasDerivAt_finiteTempZetaZeroPartPaper_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_13187

open Complex Filter MeasureTheory Set Topology

private def qNorm (r₁ r₂ : ℝ) (q : ℕ × ℕ) : ℝ :=
  r₁ * ((q.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2 + 1 : ℕ) : ℝ) ^ 2

private lemma qNorm_eq (r₁ r₂ : ℝ) (q : ℕ × ℕ) :
    qNorm r₁ r₂ q = r₁ * ((q.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2 + 1 : ℕ) : ℝ) ^ 2 := rfl

private lemma qNorm_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (q : ℕ × ℕ) :
    0 < qNorm r₁ r₂ q := by rw [qNorm_eq]; positivity

private lemma qNorm_ge_add {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (q : ℕ × ℕ) :
    r₁ + r₂ ≤ qNorm r₁ r₂ q := by
  have h1 : (1 : ℝ) ≤ ((q.1 + 1 : ℕ) : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos q.1)
  have h2 : (1 : ℝ) ≤ ((q.2 + 1 : ℕ) : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos q.2)
  rw [qNorm_eq]; nlinarith

private def thermalFreq (σ₁ r₁ r₂ : ℝ) (q : ℕ × ℕ) : ℝ :=
  Real.sqrt (qNorm r₁ r₂ q) / Real.sqrt (1 + σ₁)

private lemma thermalFreq_eq (σ₁ r₁ r₂ : ℝ) (q : ℕ × ℕ) :
    thermalFreq σ₁ r₁ r₂ q =
      Real.sqrt (r₁ * ((q.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2 + 1 : ℕ) : ℝ) ^ 2) /
        Real.sqrt (1 + σ₁) := rfl

private lemma thermalFreq_pos {σ₁ r₁ r₂ : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (q : ℕ × ℕ) : 0 < thermalFreq σ₁ r₁ r₂ q :=
  div_pos (Real.sqrt_pos.mpr (qNorm_pos hr₁ hr₂ q)) (Real.sqrt_pos.mpr hσ₁)

private lemma thermalFreq_mono {σ₁ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (q : ℕ × ℕ) :
    thermalFreq σ₁ r₁ r₂ (0, 0) ≤ thermalFreq σ₁ r₁ r₂ q := by
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  simpa [qNorm_eq] using qNorm_ge_add hr₁ hr₂ q

section MatsubaraModes

/-- Matsubara frequency `ω_k = 2 π k / ξ` for inverse temperature `ξ = 1 / T` (Eq. (4.5)). -/
def matsubaraFreq (ξ : ℝ) (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ) / ξ
theorem matsubaraFreq_def (ξ : ℝ) (k : ℤ) :
    matsubaraFreq ξ k = 2 * Real.pi * (k : ℝ) / ξ := by rfl
@[simp, grind =] theorem matsubaraFreq_apply (ξ : ℝ) (k : ℤ) :
    matsubaraFreq ξ k = 2 * Real.pi * (k : ℝ) / ξ := by rfl

/-- Euclidean-time Matsubara Fourier mode `φ_k(τ) = exp(i ω_k τ) / ξ` (Eq. (4.4)). -/
def matsubaraMode (ξ : ℝ) (k : ℤ) (τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((matsubaraFreq ξ k * τ : ℝ) : ℂ)) / (ξ : ℂ)
theorem matsubaraMode_def (ξ : ℝ) (k : ℤ) :
    matsubaraMode ξ k = fun τ : ℝ ↦
      Complex.exp (Complex.I * ((matsubaraFreq ξ k * τ : ℝ) : ℂ)) / (ξ : ℂ) := by rfl
@[simp, grind =] theorem matsubaraMode_apply (ξ : ℝ) (k : ℤ) (τ : ℝ) :
    matsubaraMode ξ k τ =
      Complex.exp (Complex.I * ((matsubaraFreq ξ k * τ : ℝ) : ℂ)) / (ξ : ℂ) := by rfl

/-- Periodicity `φ_k(τ + ξ) = φ_k(τ)` of Matsubara modes on `[0, ξ]` (`ξ ≠ 0`). -/
theorem matsubaraMode_periodic {ξ : ℝ} (hξ : ξ ≠ 0) (k : ℤ) (τ : ℝ) :
    matsubaraMode ξ k (τ + ξ) = matsubaraMode ξ k τ := by
  simp only [matsubaraMode_apply, matsubaraFreq_apply]
  have harg : Complex.I * ((2 * Real.pi * (k : ℝ) / ξ * (τ + ξ) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (k : ℝ) / ξ * τ : ℝ) : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hξ]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- First Euclidean-time derivative of `matsubaraMode ξ k` at `τ`. -/
theorem hasDerivAt_matsubaraMode (ξ : ℝ) (k : ℤ) (τ : ℝ) :
    HasDerivAt (matsubaraMode ξ k)
      (Complex.I * (matsubaraFreq ξ k : ℂ) * matsubaraMode ξ k τ) τ := by
  have h1 := (((hasDerivAt_id' τ).const_mul (matsubaraFreq ξ k)).ofReal_comp).const_mul Complex.I
  convert (h1.cexp).div_const (ξ : ℂ) using 1
  · ext t; simp [matsubaraMode_apply]
  · rw [matsubaraMode_apply]; simp; ring

/-- Second-derivative eigenvalue `-∂_τ^2 φ_k(τ) = ω_k^2 φ_k(τ)` of `matsubaraMode`. -/
theorem neg_deriv_deriv_matsubaraMode (ξ : ℝ) (k : ℤ) (τ : ℝ) :
    -deriv (deriv (matsubaraMode ξ k)) τ =
      ((matsubaraFreq ξ k : ℝ) : ℂ) ^ 2 * matsubaraMode ξ k τ := by
  have hd : deriv (matsubaraMode ξ k) =
      fun t : ℝ ↦ Complex.I * (matsubaraFreq ξ k : ℂ) * matsubaraMode ξ k t :=
    funext fun t ↦ (hasDerivAt_matsubaraMode ξ k t).deriv
  rw [hd, ((hasDerivAt_matsubaraMode ξ k τ).const_mul _).deriv]
  calc -(Complex.I * (matsubaraFreq ξ k : ℂ) *
          (Complex.I * (matsubaraFreq ξ k : ℂ) * matsubaraMode ξ k τ))
      = -(Complex.I ^ 2 * ((matsubaraFreq ξ k : ℝ) : ℂ) ^ 2 * matsubaraMode ξ k τ) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- Total finite-temperature eigenvalue `ω_{k,n,m}` of `O_{∥,⊥}` (Eq. (4.6)). -/
def finiteTempEigen (σ₁ r₁ r₂ ξ : ℝ) (k : ℤ) (n m : ℕ) : ℝ :=
  (1 + σ₁) * (2 * Real.pi * (k : ℝ) / ξ) ^ 2 +
    (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2)
theorem finiteTempEigen_def (σ₁ r₁ r₂ ξ : ℝ) (k : ℤ) (n m : ℕ) :
    finiteTempEigen σ₁ r₁ r₂ ξ k n m =
      (1 + σ₁) * (2 * Real.pi * (k : ℝ) / ξ) ^ 2 +
        (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) := by rfl
@[simp, grind =] theorem finiteTempEigen_apply (σ₁ r₁ r₂ ξ : ℝ) (k : ℤ) (n m : ℕ) :
    finiteTempEigen σ₁ r₁ r₂ ξ k n m =
      (1 + σ₁) * (2 * Real.pi * (k : ℝ) / ξ) ^ 2 +
        (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) := by rfl

/-- Positivity of `finiteTempEigen` for `0 < 1 + σ₁`, `0 < r₁`, `0 < r₂`. -/
theorem finiteTempEigen_pos {σ₁ r₁ r₂ : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ξ : ℝ) (k : ℤ) (n m : ℕ) : 0 < finiteTempEigen σ₁ r₁ r₂ ξ k n m := by
  rw [finiteTempEigen_apply]
  have h1 : 0 ≤ (1 + σ₁) * (2 * Real.pi * (k : ℝ) / ξ) ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
  have h2 : 0 < qNorm r₁ r₂ (n, m) := qNorm_pos hr₁ hr₂ (n, m)
  rw [qNorm_eq] at h2; linarith

/-- Factorization of `finiteTempEigen` in terms of `matsubaraFreq`. -/
theorem finiteTempEigen_eq_matsubaraFreq (σ₁ r₁ r₂ ξ : ℝ) (k : ℤ) (n m : ℕ) :
    finiteTempEigen σ₁ r₁ r₂ ξ k n m =
      (1 + σ₁) * matsubaraFreq ξ k ^ 2 +
        (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [finiteTempEigen_apply, matsubaraFreq_apply]

/-- Specialization of `finiteTempEigen` to the paper's parallel parameters. -/
theorem finiteTempEigen_parPaper {L a σ₁ σ₂ ξ : ℝ} {M : ℝ → ℝ} (hσ₁ : 1 + σ₁ ≠ 0)
    (k : ℤ) (n m : ℕ) :
    finiteTempEigen σ₁ (r1Par M a) (r2ParPaper L σ₂) ξ k n m =
      (1 + σ₁) * (matsubaraFreq ξ k ^ 2 + totalEigenParPaper L a σ₁ σ₂ M (n + 1) (m + 1)) := by
  rw [finiteTempEigen_eq_matsubaraFreq, totalEigenParPaper_eq_r1_r2]; push_cast; field_simp [hσ₁]

/-- Specialization of `finiteTempEigen` to operator-consistent parallel parameters. -/
theorem finiteTempEigen_parCorr {L a σ₁ σ₂ ξ : ℝ} {M : ℝ → ℝ} (hσ₁ : 1 + σ₁ ≠ 0)
    (k : ℤ) (n m : ℕ) :
    finiteTempEigen σ₁ (r1Par M a) (r2ParCorr L σ₂) ξ k n m =
      (1 + σ₁) * (matsubaraFreq ξ k ^ 2 + totalEigenParCorr L a σ₁ σ₂ M (n + 1) (m + 1)) := by
  rw [finiteTempEigen_eq_matsubaraFreq, totalEigenParCorr_eq_r1_r2]; push_cast; field_simp [hσ₁]

/-- Specialization of `finiteTempEigen` to the paper's perpendicular parameters. -/
theorem finiteTempEigen_perpPaper {L a σ₁ σ₂ ξ : ℝ} {M : ℝ → ℝ} (hσ₁ : 1 + σ₁ ≠ 0)
    (k : ℤ) (n m : ℕ) :
    finiteTempEigen σ₁ (r1PerpPaper σ₂ M a) (r2Perp L) ξ k n m =
      (1 + σ₁) * (matsubaraFreq ξ k ^ 2 + totalEigenPerpPaper L a σ₁ σ₂ M (n + 1) (m + 1)) := by
  rw [finiteTempEigen_eq_matsubaraFreq, totalEigenPerpPaper_eq_r1_r2]; push_cast; field_simp [hσ₁]

/-- Specialization of `finiteTempEigen` to operator-consistent perpendicular parameters. -/
theorem finiteTempEigen_perpCorr {L a σ₁ σ₂ ξ : ℝ} {M : ℝ → ℝ} (hσ₁ : 1 + σ₁ ≠ 0)
    (k : ℤ) (n m : ℕ) :
    finiteTempEigen σ₁ (r1PerpCorr σ₂ M a) (r2Perp L) ξ k n m =
      (1 + σ₁) * (matsubaraFreq ξ k ^ 2 + totalEigenPerpCorr L a σ₁ σ₂ M (n + 1) (m + 1)) := by
  rw [finiteTempEigen_eq_matsubaraFreq, totalEigenPerpCorr_eq_r1_r2]; push_cast; field_simp [hσ₁]

end MatsubaraModes

section HeatKernelAndMellin

/-- Finite-temperature heat kernel trace `K_O(t) = ϑ_rect(A, t) ψ_rect(r₁, t) ψ_rect(r₂, t)`. -/
def finiteTempHeatKernel (σ₁ r₁ r₂ ξ t : ℝ) : ℝ :=
  NumberTheory.rectThetaSeries ((1 + σ₁) * (2 * Real.pi / ξ) ^ 2) t *
    NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t
theorem finiteTempHeatKernel_def (σ₁ r₁ r₂ ξ t : ℝ) :
    finiteTempHeatKernel σ₁ r₁ r₂ ξ t =
      NumberTheory.rectThetaSeries ((1 + σ₁) * (2 * Real.pi / ξ) ^ 2) t *
        NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t := by rfl
@[simp, grind =] theorem finiteTempHeatKernel_apply (σ₁ r₁ r₂ ξ t : ℝ) :
    finiteTempHeatKernel σ₁ r₁ r₂ ξ t =
      NumberTheory.rectThetaSeries ((1 + σ₁) * (2 * Real.pi / ξ) ^ 2) t *
        NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t := by rfl

private lemma summable_and_eq_finiteTempHeatKernel {σ₁ r₁ r₂ ξ t : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) (ht : 0 < t) :
    Summable (fun p : ℤ × ℕ × ℕ ↦ Real.exp (-t * finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2)) ∧
      finiteTempHeatKernel σ₁ r₁ r₂ ξ t =
        ∑' p : ℤ × ℕ × ℕ, Real.exp (-t * finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2) := by
  have hA : 0 < (1 + σ₁) * (2 * Real.pi / ξ) ^ 2 :=
    mul_pos hσ₁ (sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hξ))
  have hs0 := NumberTheory.summable_rectThetaSeries hA ht
  have hs1 := NumberTheory.summable_rectThetaTail hr₁ ht
  have hs2 := NumberTheory.summable_rectThetaTail hr₂ ht
  have hs12 := hs1.mul_of_nonneg hs2 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hs012 := hs0.mul_of_nonneg hs12 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ by positivity)
  have heq : ∀ p : ℤ × ℕ × ℕ,
      Real.exp (-t * ((1 + σ₁) * (2 * Real.pi / ξ) ^ 2) * (p.1 : ℝ) ^ 2) *
          (Real.exp (-t * r₁ * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2) *
            Real.exp (-t * r₂ * ((p.2.2 + 1 : ℕ) : ℝ) ^ 2)) =
        Real.exp (-t * finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2) := fun p ↦ by
    rw [← Real.exp_add, ← Real.exp_add, finiteTempEigen_apply]; congr 1; ring
  refine ⟨hs012.congr heq, ?_⟩
  rw [finiteTempHeatKernel_apply, NumberTheory.rectThetaSeries_eq_tsum,
    NumberTheory.rectThetaTail_eq_tsum, NumberTheory.rectThetaTail_eq_tsum,
    mul_assoc (_ : ℝ) _ _, hs1.tsum_mul_tsum hs2 hs12, hs0.tsum_mul_tsum hs12 hs012]
  exact tsum_congr heq

/-- Series expansion `K_O(t) = ∑' p : ℤ × ℕ × ℕ, exp(-t * ω_p)` for `0 < t`. -/
theorem finiteTempHeatKernel_eq_tsum {σ₁ r₁ r₂ ξ t : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hξ : 0 < ξ) (ht : 0 < t) :
    finiteTempHeatKernel σ₁ r₁ r₂ ξ t =
      ∑' p : ℤ × ℕ × ℕ, Real.exp (-t * finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2) :=
  (summable_and_eq_finiteTempHeatKernel hσ₁ hr₁ hr₂ hξ ht).2

private lemma summable_int_sq_add_one_rpow {α : ℝ} (hα : 1 / 2 < α) :
    Summable fun k : ℤ ↦ ((k : ℝ) ^ 2 + 1) ^ (-α) := by
  have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2 + 1) ^ (-α) := by
    rw [← summable_nat_add_iff 1]
    have h2 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(2 * α)) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr
        (by linarith : (1 : ℝ) < 2 * α))).congr fun n ↦ by
          rw [← Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
    refine h2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))
      (by rw [Real.rpow_two]; linarith :
        ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 + 1) (by linarith : -α ≤ 0)
    rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * -α = -(2 * α) by ring] at hle
    simpa only [Nat.cast_add, Nat.cast_one] using hle
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hnat.congr fun n ↦ by simp⟩

private lemma rpow_sum_bound {E X Q d σ : ℝ} (hE : 0 < E) (hX : 0 < X) (hQ : 0 < Q)
    (hd : 0 < d) (hσ : 0 ≤ σ) (hdE : d * (X + Q) ≤ E) :
    E ^ (-σ) ≤ (d ^ 3) ^ (-(σ / 3)) * (X ^ (-(σ / 3)) * Q ^ (-(2 * σ / 3))) := by
  have hXQ : X * Q ^ 2 ≤ (X + Q) ^ 3 :=
    (mul_le_mul (le_add_of_nonneg_right hQ.le)
      (pow_le_pow_left₀ hQ.le (le_add_of_nonneg_left hX.le) 2)
      (sq_nonneg Q) (add_pos hX hQ).le).trans_eq (by ring)
  have hcubed : d ^ 3 * (X * Q ^ 2) ≤ E ^ ((3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast E 3]
    exact (mul_le_mul_of_nonneg_left hXQ (pow_nonneg hd.le 3)).trans
      ((pow_le_pow_left₀ (mul_nonneg hd.le (add_pos hX hQ).le) hdE 3).trans_eq' (by ring))
  have hrpow := Real.rpow_le_rpow_of_nonpos
    (mul_pos (pow_pos hd 3) (mul_pos hX (sq_pos_of_pos hQ))) hcubed
    (show (-(σ / 3) : ℝ) ≤ 0 by linarith only [hσ])
  rwa [← Real.rpow_mul hE.le, show ((3 : ℕ) : ℝ) * (-(σ / 3)) = -σ by norm_num; ring,
    Real.mul_rpow (pow_nonneg hd.le 3) (mul_nonneg hX.le (sq_nonneg Q)),
    Real.mul_rpow hX.le (sq_nonneg Q), ← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ.le,
    show ((2 : ℕ) : ℝ) * (-(σ / 3)) = -(2 * σ / 3) by norm_num; ring] at hrpow

private lemma summable_finiteTempEigen_rpow {σ₁ r₁ r₂ ξ σ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) (hσ : 3 / 2 < σ) :
    Summable fun p : ℤ × ℕ × ℕ ↦ (finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2) ^ (-σ) := by
  have hA : 0 < (1 + σ₁) * (2 * Real.pi / ξ) ^ 2 :=
    mul_pos hσ₁ (sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hξ))
  have h1 := summable_int_sq_add_one_rpow (α := σ / 3) (by linarith only [hσ])
  have h2 : Summable fun q : ℕ × ℕ ↦ (qNorm r₁ r₂ q) ^ (-(2 * σ / 3)) := by
    have hs := NumberTheory.summable_rectEpsteinQuadrantZeta hr₁ hr₂
      (s := ((2 * σ / 3 : ℝ) : ℂ)) (by simp only [Complex.ofReal_re]; linarith only [hσ])
    refine hs.norm.congr fun q ↦ ?_
    rw [qNorm_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re,
      Complex.ofReal_re]
  have hprod := h1.mul_of_nonneg h2 (fun _ ↦ Real.rpow_nonneg (by positivity) _)
    (fun _ ↦ Real.rpow_nonneg (qNorm_pos hr₁ hr₂ _).le _)
  set d := min (min ((1 + σ₁) * (2 * Real.pi / ξ) ^ 2) ((r₁ + r₂) / 2)) (1 / 2)
  have hd : 0 < d := lt_min (lt_min hA (half_pos (add_pos hr₁ hr₂))) (by norm_num)
  refine (hprod.mul_left ((d ^ 3) ^ (-(σ / 3)))).of_nonneg_of_le
    (fun p ↦ Real.rpow_nonneg (finiteTempEigen_pos hσ₁ hr₁ hr₂ ξ p.1 p.2.1 p.2.2).le _)
    fun p ↦ ?_
  have hd_le : d * (((p.1 : ℝ) ^ 2 + 1) + qNorm r₁ r₂ p.2) ≤
      finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2 := by
    have hd1 : d ≤ (1 + σ₁) * (2 * Real.pi / ξ) ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hd2 : d ≤ qNorm r₁ r₂ p.2 / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans
      (div_le_div_of_nonneg_right (qNorm_ge_add hr₁ hr₂ p.2) zero_le_two)
    rw [finiteTempEigen_apply, ← qNorm_eq,
      show (1 + σ₁) * (2 * Real.pi * (p.1 : ℝ) / ξ) ^ 2 =
        ((1 + σ₁) * (2 * Real.pi / ξ) ^ 2) * (p.1 : ℝ) ^ 2 by ring]
    nlinarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg (p.1 : ℝ)),
      mul_le_mul_of_nonneg_right (min_le_right _ _ : d ≤ 1 / 2) (qNorm_pos hr₁ hr₂ p.2).le]
  exact rpow_sum_bound (finiteTempEigen_pos hσ₁ hr₁ hr₂ ξ p.1 p.2.1 p.2.2) (by positivity)
    (qNorm_pos hr₁ hr₂ p.2) hd (by linarith only [hσ]) hd_le

/-- Absolute convergence of the finite-temperature spectral zeta series (`3 / 2 < Re(s)`). -/
theorem summable_finiteTempEigen {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hξ : 0 < ξ) {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable fun p : ℤ × ℕ × ℕ ↦ (finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2 : ℂ) ^ (-s) :=
  .of_norm ((summable_finiteTempEigen_rpow hσ₁ hr₁ hr₂ hξ hs).congr fun p ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (finiteTempEigen_pos hσ₁ hr₁ hr₂ ξ p.1 p.2.1 p.2.2),
      Complex.neg_re])

/-- Mellin integral representation of the finite-temperature spectral zeta series for
`3 / 2 < Re(s)` (Eq. (4.7)). -/
theorem finiteTempSpectralZeta_eq_mellin {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hξ : 0 < ξ) {s : ℂ} (hs : 3 / 2 < s.re) :
    (∑' p : ℤ × ℕ × ℕ, (finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2 : ℂ) ^ (-s)) =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (finiteTempHeatKernel σ₁ r₁ r₂ ξ t : ℂ) := by
  have hs0 : 0 < s.re := by linarith
  let Q : ℤ × ℕ × ℕ → ℝ := fun p ↦ finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2
  have hQ : ∀ p, 0 < Q p := fun p ↦ finiteTempEigen_pos hσ₁ hr₁ hr₂ ξ p.1 p.2.1 p.2.2
  let F : ℤ × ℕ × ℕ → ℝ → ℂ := fun p t ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-Q p * t) : ℂ)
  have hint : ∀ p, Integrable (F p) (volume.restrict (Ioi 0)) := fun p ↦ by
    have hgam : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (Real.exp (-x) : ℂ))
        (Ioi (Q p * 0)) := by
      rw [mul_zero]
      exact (Complex.GammaIntegral_convergent hs0).congr_fun
        (fun x _ ↦ by dsimp only; rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm])
        measurableSet_Ioi
    have hne : (Q p : ℂ) ^ (s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or, Complex.ofReal_eq_zero]
      exact Or.inl (hQ p).ne'
    have hcm : IntegrableOn (fun x : ℝ ↦ ((Q p : ℂ) ^ (s - 1))⁻¹ *
        ((Q p * x : ℝ) ^ (s - 1) * (Real.exp (-(Q p * x)) : ℂ))) (Ioi 0) :=
      ((integrableOn_Ioi_comp_mul_left_iff _ 0 (hQ p)).mpr hgam).const_mul _
    exact hcm.congr_fun (fun t ht ↦ by
      dsimp only [F]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hQ p).le ht.le, mul_assoc, neg_mul,
        ← mul_assoc _ ((Q p : ℂ) ^ (s - 1)), inv_mul_cancel₀ hne, one_mul]) measurableSet_Ioi
  have hsum_norm : Summable fun p ↦ ∫ t in Ioi (0 : ℝ), ‖F p t‖ := by
    refine ((summable_finiteTempEigen_rpow hσ₁ hr₁ hr₂ hξ hs).mul_left (Real.Gamma s.re)).congr
      fun p ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioi (f := fun t : ℝ ↦ ‖F p t‖)
      (g := fun t ↦ t ^ (s.re - 1) * Real.exp (-(Q p * t))) fun t ht ↦ by
        dsimp only [F]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul],
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 (hQ p), one_div, Real.inv_rpow (hQ p).le,
      ← Real.rpow_neg (hQ p).le, mul_comm]
  have hLHS : ∑' p, ∫ t in Ioi (0 : ℝ), F p t = Complex.Gamma s * ∑' p, (Q p : ℂ) ^ (-s) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [show F p = fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-((Q p : ℂ) * (t : ℂ))) from
        funext fun t ↦ by simp [F, Complex.ofReal_exp, neg_mul],
      Complex.integral_cpow_mul_exp_neg_mul_Ioi hs0 (hQ p), mul_comm, one_div,
      Complex.inv_cpow_ofReal_nonneg (hQ p).le, Complex.cpow_neg]
  have hrw : ∫ t in Ioi (0 : ℝ), ∑' p, F p t =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (finiteTempHeatKernel σ₁ r₁ r₂ ξ t : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      obtain ⟨hR, hKt⟩ := summable_and_eq_finiteTempHeatKernel hσ₁ hr₁ hr₂ hξ ht
      simp only [F, Q]
      rw [hKt, Complex.ofReal_tsum, ← (Complex.summable_ofReal.mpr hR).tsum_mul_left]
      exact tsum_congr fun p ↦ congrArg
        (fun x ↦ (t : ℂ) ^ (s - 1) * ((Real.exp x : ℝ) : ℂ)) (by ring)
  rw [integral_tsum_of_summable_integral_norm hint hsum_norm, hrw] at hLHS
  exact (eq_inv_mul_iff_mul_eq₀ (Complex.Gamma_ne_zero_of_re_pos hs0)).mpr hLHS.symm

/-- Zero-Matsubara-mode heat-kernel piece from Poisson summation (`k = 0` dual term). -/
def thermalZeroModeKernel (σ₁ r₁ r₂ ξ t : ℝ) : ℝ :=
  (ξ / Real.sqrt (4 * Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
    NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t
theorem thermalZeroModeKernel_def (σ₁ r₁ r₂ ξ t : ℝ) :
    thermalZeroModeKernel σ₁ r₁ r₂ ξ t =
      (ξ / Real.sqrt (4 * Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
        NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t := by rfl
@[simp, grind =] theorem thermalZeroModeKernel_apply (σ₁ r₁ r₂ ξ t : ℝ) :
    thermalZeroModeKernel σ₁ r₁ r₂ ξ t =
      (ξ / Real.sqrt (4 * Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
        NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t := by rfl

/-- Positive-Matsubara-mode heat-kernel piece from Poisson summation (`k ≥ 1` dual terms). -/
def thermalPosModesKernel (σ₁ r₁ r₂ ξ t : ℝ) : ℝ :=
  (ξ / Real.sqrt (Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
    NumberTheory.rectThetaTail (ξ ^ 2 / (4 * (1 + σ₁))) t⁻¹ *
    NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t
theorem thermalPosModesKernel_def (σ₁ r₁ r₂ ξ t : ℝ) :
    thermalPosModesKernel σ₁ r₁ r₂ ξ t =
      (ξ / Real.sqrt (Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
        NumberTheory.rectThetaTail (ξ ^ 2 / (4 * (1 + σ₁))) t⁻¹ *
        NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t := by rfl
@[simp, grind =] theorem thermalPosModesKernel_apply (σ₁ r₁ r₂ ξ t : ℝ) :
    thermalPosModesKernel σ₁ r₁ r₂ ξ t =
      (ξ / Real.sqrt (Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
        NumberTheory.rectThetaTail (ξ ^ 2 / (4 * (1 + σ₁))) t⁻¹ *
        NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t := by rfl

/-- Poisson-summation decomposition of `finiteTempHeatKernel` (`0 < 1 + σ₁`, `0 < ξ`, `0 < t`). -/
theorem finiteTempHeatKernel_eq_add_poisson {σ₁} (r₁ r₂ : ℝ) {ξ t : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hξ : 0 < ξ) (ht : 0 < t) :
    finiteTempHeatKernel σ₁ r₁ r₂ ξ t =
      thermalZeroModeKernel σ₁ r₁ r₂ ξ t + thermalPosModesKernel σ₁ r₁ r₂ ξ t := by
  have hA : 0 < (1 + σ₁) * (2 * Real.pi / ξ) ^ 2 :=
    mul_pos hσ₁ (sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hξ))
  have hB : 0 < ξ ^ 2 / (4 * (1 + σ₁)) := div_pos (sq_pos_of_pos hξ) (mul_pos (by norm_num) hσ₁)
  rw [finiteTempHeatKernel_apply, NumberTheory.rectThetaSeries_inv hA ht,
    show Real.pi ^ 2 / ((1 + σ₁) * (2 * Real.pi / ξ) ^ 2) = ξ ^ 2 / (4 * (1 + σ₁)) by
      field_simp; ring,
    NumberTheory.rectThetaSeries_eq_one_add_two_mul_rectThetaTail hB (inv_pos.mpr ht)]
  have hsqrt_pref : Real.sqrt (Real.pi / (t * ((1 + σ₁) * (2 * Real.pi / ξ) ^ 2))) =
      (ξ / Real.sqrt (4 * Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) := by
    rw [show Real.pi / (t * ((1 + σ₁) * (2 * Real.pi / ξ) ^ 2)) =
        (ξ ^ 2 / (4 * Real.pi * (1 + σ₁))) * t⁻¹ by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg ξ), Real.sqrt_sq hξ.le,
      Real.sqrt_inv, Real.sqrt_eq_rpow t, ← Real.rpow_neg ht.le, neg_div]
  have hsqrt4 : Real.sqrt (4 * Real.pi * (1 + σ₁)) = 2 * Real.sqrt (Real.pi * (1 + σ₁)) := by
    rw [show 4 * Real.pi * (1 + σ₁) = 2 ^ 2 * (Real.pi * (1 + σ₁)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt_pref, thermalZeroModeKernel_apply, thermalPosModesKernel_apply, hsqrt4]; ring

end HeatKernelAndMellin

section AnalyticContinuationAndDerivZero

/-- Zero-mode analytic continuation part of `ζ_O(s)` (Eq. (4.8), with corrected `(1 + σ₁)^(-s)`
factor). -/
def finiteTempZetaZeroPart (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) : ℂ :=
  ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ)) * (s * (Complex.Gamma (s + 1))⁻¹) *
    Complex.Gamma (s - 1 / 2) * ((1 + σ₁ : ℝ) : ℂ) ^ (-s) *
    spatialSpectralZeta σ₁ r₁ r₂ (s - 1 / 2)
theorem finiteTempZetaZeroPart_def (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) :
    finiteTempZetaZeroPart σ₁ r₁ r₂ ξ s =
      ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ)) * (s * (Complex.Gamma (s + 1))⁻¹) *
        Complex.Gamma (s - 1 / 2) * ((1 + σ₁ : ℝ) : ℂ) ^ (-s) *
        spatialSpectralZeta σ₁ r₁ r₂ (s - 1 / 2) := by rfl
@[simp, grind =] theorem finiteTempZetaZeroPart_apply (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) :
    finiteTempZetaZeroPart σ₁ r₁ r₂ ξ s =
      ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ)) * (s * (Complex.Gamma (s + 1))⁻¹) *
        Complex.Gamma (s - 1 / 2) * ((1 + σ₁ : ℝ) : ℂ) ^ (-s) *
        spatialSpectralZeta σ₁ r₁ r₂ (s - 1 / 2) := by rfl

/-- Paper's Eq. (4.8) zero-mode term without `(1 + σ₁)^(-s)` (Erratum #4). -/
def finiteTempZetaZeroPartPaper (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) : ℂ :=
  ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ)) * (s * (Complex.Gamma (s + 1))⁻¹) *
    Complex.Gamma (s - 1 / 2) * spatialSpectralZeta σ₁ r₁ r₂ (s - 1 / 2)
theorem finiteTempZetaZeroPartPaper_def (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) :
    finiteTempZetaZeroPartPaper σ₁ r₁ r₂ ξ s =
      ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ)) * (s * (Complex.Gamma (s + 1))⁻¹) *
        Complex.Gamma (s - 1 / 2) * spatialSpectralZeta σ₁ r₁ r₂ (s - 1 / 2) := by rfl
@[simp, grind =] theorem finiteTempZetaZeroPartPaper_apply (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) :
    finiteTempZetaZeroPartPaper σ₁ r₁ r₂ ξ s =
      ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ)) * (s * (Complex.Gamma (s + 1))⁻¹) *
        Complex.Gamma (s - 1 / 2) * spatialSpectralZeta σ₁ r₁ r₂ (s - 1 / 2) := by rfl

/-- Positive-mode analytic continuation part via `MeasureTheory.mellinGammaZeta` (Eq. (4.8)). -/
def finiteTempZetaPosPart (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) : ℂ :=
  MeasureTheory.mellinGammaZeta (fun t ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ)) 0 0 0 s
theorem finiteTempZetaPosPart_def (σ₁ r₁ r₂ ξ : ℝ) :
    finiteTempZetaPosPart σ₁ r₁ r₂ ξ = fun s ↦
      MeasureTheory.mellinGammaZeta (fun t ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ)) 0 0 0 s :=
  by rfl
@[simp, grind =] theorem finiteTempZetaPosPart_apply (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) :
    finiteTempZetaPosPart σ₁ r₁ r₂ ξ s =
      MeasureTheory.mellinGammaZeta (fun t ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ)) 0 0 0 s :=
  by rfl

/-- Total analytically continued spectral zeta function `ζ_O(s)` (Eq. (4.8)). -/
def finiteTempZeta (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) : ℂ :=
  finiteTempZetaZeroPart σ₁ r₁ r₂ ξ s + finiteTempZetaPosPart σ₁ r₁ r₂ ξ s
theorem finiteTempZeta_def (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) :
    finiteTempZeta σ₁ r₁ r₂ ξ s =
      finiteTempZetaZeroPart σ₁ r₁ r₂ ξ s + finiteTempZetaPosPart σ₁ r₁ r₂ ξ s := by rfl
@[simp, grind =] theorem finiteTempZeta_apply (σ₁ r₁ r₂ ξ : ℝ) (s : ℂ) :
    finiteTempZeta σ₁ r₁ r₂ ξ s =
      finiteTempZetaZeroPart σ₁ r₁ r₂ ξ s + finiteTempZetaPosPart σ₁ r₁ r₂ ξ s := by rfl

private lemma rectThetaTail_le_div_sqrt {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ C > 0, ∀ t ∈ Ioc 0 c, NumberTheory.rectThetaTail r t ≤ C / Real.sqrt t := by
  obtain ⟨C, hC, hb⟩ :=
    Real.exists_riemannPsi_le_mul_exp (inv_pos.mpr (div_pos (mul_pos hc hr) Real.pi_pos))
  refine ⟨(C + 1 / 2) / Real.sqrt (r / Real.pi),
    div_pos (by positivity) (Real.sqrt_pos.mpr (div_pos hr Real.pi_pos)), fun t ht ↦ ?_⟩
  set x := t * r / Real.pi
  have hx0 : 0 < x := div_pos (mul_pos ht.1 hr) Real.pi_pos
  have h1x : (c * r / Real.pi)⁻¹ ≤ 1 / x := by
    simpa only [x, one_div] using one_div_le_one_div_of_le hx0
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hr.le) Real.pi_pos.le)
  have hpsi : Real.riemannPsi (1 / x) ≤ C := (hb (1 / x) h1x).trans
    (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
      (by nlinarith [Real.pi_pos, one_div_pos.mpr hx0])))
  have hsx := Real.sqrt_pos.mpr hx0
  have hle : Real.riemannPsi x ≤ (C + 1 / 2) / Real.sqrt x := (le_div_iff₀' hsx).mpr (by
    have h0 : Real.sqrt x / 2 ≤ Real.sqrt x * Real.riemannPsi x + Real.sqrt x / 2 := by
      linarith [mul_nonneg hsx.le (Real.riemannPsi_nonneg x)]
    linarith [Real.riemannPsi_inv_eq hx0, Real.riemannPsi_nonneg (1 / x)])
  dsimp [x] at hle
  rw [show t * r / Real.pi = t * (r / Real.pi) by ring, Real.sqrt_mul ht.1.le,
    ← mul_div_assoc] at hle
  rwa [NumberTheory.rectThetaTail_apply, div_div, mul_comm (Real.sqrt (r / Real.pi))]

private lemma rectThetaTail_le_mul_exp {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ C > 0, ∀ t ≥ c, NumberTheory.rectThetaTail r t ≤ C * Real.exp (-r * t) := by
  obtain ⟨C, hC, hb⟩ := Real.exists_riemannPsi_le_mul_exp (div_pos (mul_pos hc hr) Real.pi_pos)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rw [NumberTheory.rectThetaTail_apply]
  have h := hb (t * r / Real.pi)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hr.le) Real.pi_pos.le)
  rwa [show -Real.pi * (t * r / Real.pi) = -r * t by field_simp [Real.pi_ne_zero]] at h

private lemma rectThetaTail_mul_le_inv {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ C > 0, ∀ t ∈ Ioc 0 1,
      NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t ≤ C * t⁻¹ := by
  obtain ⟨C₁, hC₁, hb₁⟩ := rectThetaTail_le_div_sqrt hr₁ one_pos
  obtain ⟨C₂, hC₂, hb₂⟩ := rectThetaTail_le_div_sqrt hr₂ one_pos
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun t ht ↦ (mul_le_mul (hb₁ t ht) (hb₂ t ht)
    (NumberTheory.rectThetaTail_nonneg _ _) (by positivity)).trans_eq ?_⟩
  rw [div_mul_div_comm, Real.mul_self_sqrt ht.1.le]; ring

private lemma rectThetaTail_mul_le_exp {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ C > 0, ∀ t ≥ 1,
      NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t ≤
        C * Real.exp (-r₁ * t) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := rectThetaTail_le_mul_exp hr₁ one_pos
  obtain ⟨C₂, hC₂, hb₂⟩ := rectThetaTail_le_mul_exp hr₂ one_pos
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun t ht ↦ ?_⟩
  have h2 : NumberTheory.rectThetaTail r₂ t ≤ C₂ := (hb₂ t ht).trans
    (mul_le_of_le_one_right hC₂.le
      (Real.exp_le_one_iff.mpr (by nlinarith [zero_lt_one.trans_le ht])))
  exact (mul_le_mul (hb₁ t ht) h2 (NumberTheory.rectThetaTail_nonneg _ _)
    (by positivity)).trans_eq (by ring)

private lemma continuousOn_rectThetaTail {r : ℝ} (hr : 0 < r) :
    ContinuousOn (NumberTheory.rectThetaTail r) (Ioi 0) :=
  (Real.contDiffOn_riemannPsi.continuousOn.comp
    ((continuousOn_id.mul continuousOn_const).div_const Real.pi)
    fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦ div_pos (mul_pos ht hr) Real.pi_pos).congr fun _ _ ↦
      NumberTheory.rectThetaTail_apply _ _

private lemma thermalPosModesKernel_nonneg {σ₁ r₁ r₂ ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    0 ≤ thermalPosModesKernel σ₁ r₁ r₂ ξ t := by
  rw [thermalPosModesKernel_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hξ.le (Real.sqrt_nonneg _))
    (Real.rpow_nonneg ht.le _)) (NumberTheory.rectThetaTail_nonneg _ _))
    (NumberTheory.rectThetaTail_nonneg _ _)) (NumberTheory.rectThetaTail_nonneg _ _)

private lemma thermalPosModesKernel_isBigO_nhdsGT_zero {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) (d : ℝ) :
    (fun t : ℝ ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ)) =O[𝓝[>] 0] (· ^ d) := by
  set A := ξ ^ 2 / (4 * (1 + σ₁))
  have hA : 0 < A := div_pos (sq_pos_of_pos hξ) (mul_pos (by norm_num) hσ₁)
  obtain ⟨C₀, _, hb₀⟩ := rectThetaTail_le_mul_exp hA one_pos
  obtain ⟨C₁₂, _, hb₁₂⟩ := rectThetaTail_mul_le_inv hr₁ hr₂
  have hlo : (fun t : ℝ ↦ Real.exp (-A / t)) =o[𝓝[>] 0] (· ^ (d + 3 / 2)) :=
    ((isLittleO_exp_neg_mul_rpow_atTop hA (-(d + 3 / 2))).comp_tendsto
      tendsto_inv_nhdsGT_zero).congr'
        (eventually_mem_nhdsWithin.mono fun t _ ↦ by simp [div_eq_mul_inv])
        (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
          rw [Function.comp_apply, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]; ring_nf)
  obtain ⟨M, hM⟩ := hlo.isBigO.bound
  set K := (ξ / Real.sqrt (Real.pi * (1 + σ₁))) * C₀ * C₁₂
  refine Asymptotics.IsBigO.of_bound (K * M) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hM] with t ht hMt
  have ht0 : 0 < t := ht.1
  have h0' := (hb₀ t⁻¹ ((one_le_inv₀ ht0).mpr ht.2)).trans_eq
    (by rw [show -A * t⁻¹ = -A / t by ring])
  rw [Complex.norm_real, Real.norm_of_nonneg (thermalPosModesKernel_nonneg hξ ht0),
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    at hMt
  have hmul := mul_le_mul h0' (hb₁₂ t ht) (mul_nonneg (NumberTheory.rectThetaTail_nonneg _ _)
    (NumberTheory.rectThetaTail_nonneg _ _)) (by positivity)
  have hker : thermalPosModesKernel σ₁ r₁ r₂ ξ t = (ξ / Real.sqrt (Real.pi * (1 + σ₁))) *
      t ^ (-1 / 2 : ℝ) * (NumberTheory.rectThetaTail A t⁻¹ *
        (NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t)) := by
    rw [thermalPosModesKernel_apply]; ring
  calc thermalPosModesKernel σ₁ r₁ r₂ ξ t
      ≤ (ξ / Real.sqrt (Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
          ((C₀ * Real.exp (-A / t)) * (C₁₂ * t⁻¹)) :=
          hker.symm ▸ mul_le_mul_of_nonneg_left hmul (by positivity)
    _ ≤ K * (t ^ (-1 / 2 : ℝ) * t⁻¹ * (M * t ^ (d + 3 / 2))) := by
          rw [show (ξ / Real.sqrt (Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
              ((C₀ * Real.exp (-A / t)) * (C₁₂ * t⁻¹)) =
              K * (t ^ (-1 / 2 : ℝ) * t⁻¹ * Real.exp (-A / t)) by dsimp [K]; ring]
          gcongr
    _ = (K * M) * t ^ d := by
          rw [show t ^ (-1 / 2 : ℝ) * t⁻¹ * (M * t ^ (d + 3 / 2)) =
              M * (t ^ (-1 / 2 : ℝ) * t⁻¹ * t ^ (d + 3 / 2)) by ring,
            ← Real.rpow_neg_one, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
          ring_nf

private lemma thermalPosModesKernel_isBigO_atTop {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) (d : ℝ) :
    (fun t : ℝ ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ)) =O[atTop] (· ^ (-d)) := by
  set A := ξ ^ 2 / (4 * (1 + σ₁))
  have hA : 0 < A := div_pos (sq_pos_of_pos hξ) (mul_pos (by norm_num) hσ₁)
  obtain ⟨C₀, _, hb₀⟩ := rectThetaTail_le_div_sqrt hA one_pos
  obtain ⟨C₁₂, _, hb₁₂⟩ := rectThetaTail_mul_le_exp hr₁ hr₂
  obtain ⟨M, hM⟩ := (isLittleO_exp_neg_mul_rpow_atTop hr₁ (-d)).isBigO.bound
  set K := (ξ / Real.sqrt (Real.pi * (1 + σ₁))) * C₀ * C₁₂
  refine Asymptotics.IsBigO.of_bound (K * M) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hM] with t ht hMt
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h0' := hb₀ t⁻¹ ⟨inv_pos.mpr ht0, inv_le_one_of_one_le₀ ht⟩
  rw [Real.sqrt_inv, div_inv_eq_mul, Real.sqrt_eq_rpow] at h0'
  rw [Complex.norm_real, Real.norm_of_nonneg (thermalPosModesKernel_nonneg hξ ht0),
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    at hMt
  have hmul := mul_le_mul h0' (hb₁₂ t ht) (mul_nonneg (NumberTheory.rectThetaTail_nonneg _ _)
    (NumberTheory.rectThetaTail_nonneg _ _)) (by positivity)
  have hker : thermalPosModesKernel σ₁ r₁ r₂ ξ t = (ξ / Real.sqrt (Real.pi * (1 + σ₁))) *
      t ^ (-1 / 2 : ℝ) * (NumberTheory.rectThetaTail A t⁻¹ *
        (NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t)) := by
    rw [thermalPosModesKernel_apply]; ring
  calc thermalPosModesKernel σ₁ r₁ r₂ ξ t
      ≤ (ξ / Real.sqrt (Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
          ((C₀ * t ^ (1 / 2 : ℝ)) * (C₁₂ * Real.exp (-r₁ * t))) :=
          hker.symm ▸ mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = K * Real.exp (-r₁ * t) := by
          rw [show (ξ / Real.sqrt (Real.pi * (1 + σ₁))) * t ^ (-1 / 2 : ℝ) *
              ((C₀ * t ^ (1 / 2 : ℝ)) * (C₁₂ * Real.exp (-r₁ * t))) =
              K * (t ^ (-1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.exp (-r₁ * t) by dsimp [K]; ring,
            ← Real.rpow_add ht0, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
            Real.rpow_zero, mul_one]
    _ ≤ (K * M) * t ^ (-d) := (mul_le_mul_of_nonneg_left hMt (by positivity)).trans_eq (by ring)

private lemma locallyIntegrableOn_thermalPosModesKernel {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    LocallyIntegrableOn (fun t : ℝ ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ)) (Ioi 0) := by
  have hA : 0 < ξ ^ 2 / (4 * (1 + σ₁)) := div_pos (sq_pos_of_pos hξ) (mul_pos (by norm_num) hσ₁)
  have htail : ContinuousOn (fun t : ℝ ↦ NumberTheory.rectThetaTail (ξ ^ 2 / (4 * (1 + σ₁))) t⁻¹)
      (Ioi 0) :=
    ((continuousOn_rectThetaTail hA).comp (continuousOn_inv₀.mono fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦
      ht.ne') fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦ inv_pos.mpr ht).congr fun _ _ ↦ rfl
  exact (Complex.continuous_ofReal.continuousOn.comp
    (((((continuousOn_const.mul (continuousOn_id.rpow_const fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦
      Or.inl ht.ne')).mul htail).mul (continuousOn_rectThetaTail hr₁)).mul
      (continuousOn_rectThetaTail hr₂)).congr fun _ _ ↦ rfl)
    (mapsTo_image _ _)).locallyIntegrableOn measurableSet_Ioi

private lemma integrableOn_cpow_mul_thermalPosModesKernel {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) (s : ℂ) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ)) (Ioi 0) := by
  simpa only [MellinConvergent, smul_eq_mul] using
    mellinConvergent_of_isBigO_rpow (locallyIntegrableOn_thermalPosModesKernel hσ₁ hr₁ hr₂ hξ)
      (thermalPosModesKernel_isBigO_atTop hσ₁ hr₁ hr₂ hξ (s.re + 1)) (by linarith)
      (thermalPosModesKernel_isBigO_nhdsGT_zero hσ₁ hr₁ hr₂ hξ (-(s.re - 1))) (by linarith)

private lemma integrableOn_cpow_mul_thermalZeroModeKernel {σ₁ r₁ r₂ ξ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {s : ℂ} (hs : 3 / 2 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (thermalZeroModeKernel σ₁ r₁ r₂ ξ t : ℂ)) (Ioi 0) := by
  set K := |ξ / Real.sqrt (4 * Real.pi * (1 + σ₁))|
  have hloc : LocallyIntegrableOn
      (fun t : ℝ ↦ (thermalZeroModeKernel σ₁ r₁ r₂ ξ t : ℂ)) (Ioi 0) :=
    (Complex.continuous_ofReal.continuousOn.comp ((((continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦ Or.inl ht.ne')).mul
      (continuousOn_rectThetaTail hr₁)).mul (continuousOn_rectThetaTail hr₂)).congr fun _ _ ↦ rfl)
      (mapsTo_image _ _)).locallyIntegrableOn measurableSet_Ioi
  obtain ⟨C₀, _, hb₀⟩ := rectThetaTail_mul_le_inv hr₁ hr₂
  obtain ⟨C₁, _, hb₁⟩ := rectThetaTail_mul_le_exp hr₁ hr₂
  have hbot : (fun t : ℝ ↦ (thermalZeroModeKernel σ₁ r₁ r₂ ξ t : ℂ)) =O[𝓝[>] 0]
      (· ^ (-(3 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (K * C₀) ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      thermalZeroModeKernel_apply, mul_assoc (_ * _), abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ht0.le _), abs_of_nonneg (mul_nonneg
        (NumberTheory.rectThetaTail_nonneg _ _) (NumberTheory.rectThetaTail_nonneg _ _))]
    exact (mul_le_mul_of_nonneg_left (hb₀ t ht) (by positivity)).trans_eq (by
      rw [show K * t ^ (-1 / 2 : ℝ) * (C₀ * t⁻¹) = K * C₀ * (t ^ (-1 / 2 : ℝ) * t⁻¹) by ring,
        ← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num)
  have htop : (fun t : ℝ ↦ (thermalZeroModeKernel σ₁ r₁ r₂ ξ t : ℂ)) =O[atTop]
      (· ^ (-(s.re + 1))) := by
    obtain ⟨M, hM⟩ := (isLittleO_exp_neg_mul_rpow_atTop hr₁ (-(s.re + 1))).isBigO.bound
    refine Asymptotics.IsBigO.of_bound (K * C₁ * M) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), hM] with t ht hMt
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      thermalZeroModeKernel_apply, mul_assoc (_ * _), abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ht0.le _), abs_of_nonneg (mul_nonneg
        (NumberTheory.rectThetaTail_nonneg _ _) (NumberTheory.rectThetaTail_nonneg _ _))]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      at hMt
    calc K * t ^ (-1 / 2 : ℝ) *
          (NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t)
        ≤ K * 1 * (C₁ * Real.exp (-r₁ * t)) := mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num))
            (by positivity)) (hb₁ t ht) (mul_nonneg (NumberTheory.rectThetaTail_nonneg _ _)
            (NumberTheory.rectThetaTail_nonneg _ _)) (by positivity)
      _ ≤ (K * C₁) * (M * t ^ (-(s.re + 1))) :=
          (mul_le_mul_of_nonneg_left hMt (by positivity)).trans_eq' (by ring)
      _ = (K * C₁ * M) * t ^ (-(s.re + 1)) := by ring
  simpa only [MellinConvergent, smul_eq_mul] using
    mellinConvergent_of_isBigO_rpow hloc htop (by linarith) hbot hs

private lemma mellinConvergent_indicator_of_integrableOn {f : ℝ → ℂ} {s : ℂ} {S : Set ℝ}
    (hS : MeasurableSet S) (hf : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * f t) (Ioi 0)) :
    MellinConvergent (S.indicator f) s := by
  simp only [MellinConvergent, smul_eq_mul]
  refine (hf.integrable.indicator hS).congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]

/-- Agreement of the analytic continuation `finiteTempZeta` with the Dirichlet series for
`3 / 2 < Re(s)` (Eq. (4.8), with corrected `(1 + σ₁)^(-s)` zero-mode factor). -/
theorem finiteTempZeta_eq_series {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hξ : 0 < ξ) {s : ℂ} (hs : 3 / 2 < s.re) :
    finiteTempZeta σ₁ r₁ r₂ ξ s =
      ∑' p : ℤ × ℕ × ℕ, (finiteTempEigen σ₁ r₁ r₂ ξ p.1 p.2.1 p.2.2 : ℂ) ^ (-s) := by
  have hs0 : 0 < s.re := by linarith
  have hzero : finiteTempZetaZeroPart σ₁ r₁ r₂ ξ s = (Complex.Gamma s)⁻¹ *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (thermalZeroModeKernel σ₁ r₁ r₂ ξ t : ℂ) := by
    have hs1 : 1 < (s - 1 / 2).re := by
      rw [Complex.sub_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num]; linarith
    have hσ_cpow : ((1 + σ₁ : ℝ) : ℂ) ^ (-s) * ((1 + σ₁ : ℝ) : ℂ) ^ (s - 1 / 2) =
        ((Real.sqrt (1 + σ₁) : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hσ₁.ne'),
        show -s + (s - 1 / 2) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hσ₁.le, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hσ₁.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
    have hcongr : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1 / 2 - 1) *
          ((NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t : ℝ) : ℂ)) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          ((NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [Complex.ofReal_cpow ht.le, show ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) by
          push_cast; norm_num, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
        congr 2; ring
    rw [finiteTempZetaZeroPart_apply, ← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s,
      spatialSpectralZeta_eq_mellin hr₁ hr₂ hs1]
    have hgam_ne := Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs1)
    rw [show ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ)) * (Complex.Gamma s)⁻¹ *
        Complex.Gamma (s - 1 / 2) * ((1 + σ₁ : ℝ) : ℂ) ^ (-s) *
        (((1 + σ₁ : ℝ) : ℂ) ^ (s - 1 / 2) / Complex.Gamma (s - 1 / 2) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1 / 2 - 1) *
            ((NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t : ℝ) : ℂ)) =
        (Complex.Gamma s)⁻¹ * (((ξ : ℂ) * ((Real.sqrt (4 * Real.pi) : ℂ)⁻¹ *
          (((1 + σ₁ : ℝ) : ℂ) ^ (-s) * ((1 + σ₁ : ℝ) : ℂ) ^ (s - 1 / 2))) *
          (Complex.Gamma (s - 1 / 2) * (Complex.Gamma (s - 1 / 2))⁻¹)) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1 / 2 - 1) *
            ((NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t : ℝ) : ℂ)) by
        simp only [div_eq_mul_inv]; ring,
      hσ_cpow, mul_inv_cancel₀ hgam_ne, mul_one, hcongr, ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [thermalZeroModeKernel_apply, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi) (1 + σ₁)]
    push_cast; ring
  have hpos : finiteTempZetaPosPart σ₁ r₁ r₂ ξ s = (Complex.Gamma s)⁻¹ *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ) := by
    have hint := integrableOn_cpow_mul_thermalPosModesKernel hσ₁ hr₁ hr₂ hξ s
    have h0 : MellinConvergent ((Ioc 0 1).indicator fun u : ℝ ↦
        (thermalPosModesKernel σ₁ r₁ r₂ ξ u : ℂ) - u⁻¹ • (0 : ℂ) - 0) s := by
      simpa only [smul_zero, sub_zero] using
        mellinConvergent_indicator_of_integrableOn (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
          hint
    have htop : MellinConvergent
        ((Ioi 1).indicator fun u : ℝ ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ u : ℂ)) s :=
      mellinConvergent_indicator_of_integrableOn (measurableSet_Ioi (a := (1 : ℝ))) hint
    simpa [finiteTempZetaPosPart_apply, mellin, smul_eq_mul] using
      MeasureTheory.mellinGammaZeta_eq_inv_Gamma_smul_mellin hs0 (Or.inl rfl) h0 htop
  rw [finiteTempZeta_apply, hzero, hpos, finiteTempSpectralZeta_eq_mellin hσ₁ hr₁ hr₂ hξ hs,
    ← mul_add, ← integral_add (integrableOn_cpow_mul_thermalZeroModeKernel hr₁ hr₂ hs)
      (integrableOn_cpow_mul_thermalPosModesKernel hσ₁ hr₁ hr₂ hξ s)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [finiteTempHeatKernel_eq_add_poisson r₁ r₂ hσ₁ hξ ht, Complex.ofReal_add, mul_add]

/-- Complex analyticity of `finiteTempZetaPosPart` on `ℂ \ {1}`. -/
theorem analyticOnNhd_finiteTempZetaPosPart {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    AnalyticOnNhd ℂ (finiteTempZetaPosPart σ₁ r₁ r₂ ξ) ({1} : Set ℂ)ᶜ := by
  intro s hs
  have h0 : (fun t : ℝ ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ) - t⁻¹ • (0 : ℂ) - 0)
      =O[𝓝[>] 0] (· ^ (|s.re| + 1)) := by
    simpa only [smul_zero, sub_zero] using
      thermalPosModesKernel_isBigO_nhdsGT_zero hσ₁ hr₁ hr₂ hξ (|s.re| + 1)
  have htop : (fun t : ℝ ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ) - (0 : ℂ))
      =O[atTop] (· ^ (-(|s.re| + 1))) := by
    simpa only [sub_zero] using thermalPosModesKernel_isBigO_atTop hσ₁ hr₁ hr₂ hξ (|s.re| + 1)
  simpa [finiteTempZetaPosPart_def] using (MeasureTheory.analyticOnNhd_mellinGammaZeta
    (locallyIntegrableOn_thermalPosModesKernel hσ₁ hr₁ hr₂ hξ) h0 htop) s
    ⟨(TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff).mpr
      ⟨by linarith [neg_le_abs s.re], by linarith [le_abs_self s.re]⟩, hs⟩

/-- Zero-mode derivative at `s = 0` for `finiteTempZetaZeroPart`:
`HasDerivAt (finiteTempZetaZeroPart σ₁ r₁ r₂ ξ) (-ξ * ζ_P(-1/2)) 0`. -/
theorem hasDerivAt_finiteTempZetaZeroPart_zero {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    HasDerivAt (finiteTempZetaZeroPart σ₁ r₁ r₂ ξ)
      (-(ξ : ℂ) * spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2)) 0 := by
  let G : ℂ → ℂ := fun s ↦ ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ)) *
    (Complex.Gamma (s + 1))⁻¹ * Complex.Gamma (s - 1 / 2) * ((1 + σ₁ : ℝ) : ℂ) ^ (-s) *
    spatialSpectralZeta σ₁ r₁ r₂ (s - 1 / 2)
  have hG_cont : ContinuousAt G 0 := by
    have h1 := (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const 1)).continuous.continuousAt (x := (0 : ℂ))
    have hm_ne : ∀ m : ℕ, (0 : ℂ) - 1 / 2 ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm; norm_num at hre
      rcases m with _ | m <;> [norm_num at hre;
        linarith [show (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) from by exact_mod_cast Nat.succ_pos m]]
    have h2 : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s - 1 / 2)) 0 :=
      ((Complex.differentiableAt_Gamma _ hm_ne).comp 0
        ((hasDerivAt_id' (0 : ℂ)).sub_const (1 / 2)).differentiableAt).continuousAt
    have h3 : ContinuousAt (fun s : ℂ ↦ ((1 + σ₁ : ℝ) : ℂ) ^ (-s)) 0 :=
      ((differentiableAt_id (x := (0 : ℂ))).neg.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hσ₁.ne'))).continuousAt
    have hc1 : ContinuousAt (fun s : ℂ ↦ ((1 + σ₁ : ℝ) : ℂ) ^ (s - 1 / 2)) 0 :=
      (((differentiableAt_id (x := (0 : ℂ))).sub_const _).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hσ₁.ne'))).continuousAt
    have hc2_pt : ContinuousAt (NumberTheory.rectEpsteinQuadrantZetaCont r₁ r₂) (0 - 1 / 2) := by
      rw [zero_sub, show -(1 / 2 : ℂ) = (-1 / 2 : ℂ) by ring]
      exact (NumberTheory.analyticAt_rectEpsteinQuadrantZetaCont_neg_half hr₁ hr₂).continuousAt
    exact ((((continuousAt_const.mul h1).mul h2).mul h3).mul ((hc1.mul (hc2_pt.comp
      (f := fun s : ℂ ↦ s - 1 / 2) (x := (0 : ℂ)) (continuousAt_id.sub continuousAt_const))).congr
      (Eventually.of_forall fun s ↦ (spatialSpectralZeta_apply σ₁ r₁ r₂ (s - 1 / 2)).symm)))
  have hG0 : G 0 = -(ξ : ℂ) * spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2) := by
    have hGam : Complex.Gamma (-(1 / 2 : ℂ)) = -2 * (Real.sqrt Real.pi : ℂ) := by
      have h1 := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
      rw [show -(1 / 2 : ℂ) + 1 = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.Gamma_ofReal,
        Real.Gamma_one_half_eq] at h1
      linear_combination (-2 : ℂ) * h1.symm
    have hsq4 : (Real.sqrt (4 * Real.pi) : ℂ) = 2 * (Real.sqrt Real.pi : ℂ) := by
      rw [show 4 * Real.pi = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]; push_cast; rfl
    simp only [G, zero_add, zero_sub, neg_zero, Complex.Gamma_one, inv_one, Complex.cpow_zero,
      mul_one, hsq4]
    rw [hGam, show (-(1 / 2) : ℂ) = (-1 / 2 : ℂ) by ring]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hslope : HasDerivAt (fun s : ℂ ↦ s * G s) (G 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (hG_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    simp [zero_add, smul_eq_mul, inv_mul_cancel_left₀ hs]
  exact (hG0 ▸ hslope).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [G]; rw [finiteTempZetaZeroPart_apply]; ring)

/-- Erratum #4 harmlessness at `s = 0`: `finiteTempZetaZeroPartPaper` has the exact same
derivative `-(ξ : ℂ) * spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2)` at `s = 0`. -/
theorem hasDerivAt_finiteTempZetaZeroPartPaper_zero {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    HasDerivAt (finiteTempZetaZeroPartPaper σ₁ r₁ r₂ ξ)
      (-(ξ : ℂ) * spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2)) 0 := by
  have h1 := (hasDerivAt_id' (0 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hσ₁.ne'))
  have hprod := h1.mul (hasDerivAt_finiteTempZetaZeroPart_zero (ξ := ξ) hσ₁ hr₁ hr₂)
  simp only [finiteTempZetaZeroPart_apply, zero_mul, mul_zero] at hprod
  convert hprod using 1
  · ext s; dsimp only [Pi.mul_apply]
    rw [finiteTempZetaZeroPartPaper_apply, finiteTempZetaZeroPart_apply]
    have hpow : ((1 + σ₁ : ℝ) : ℂ) ^ s * ((1 + σ₁ : ℝ) : ℂ) ^ (-s) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hσ₁.ne'), add_neg_cancel,
        Complex.cpow_zero]
    rw [show ((1 + σ₁ : ℝ) : ℂ) ^ s * _ = (((1 + σ₁ : ℝ) : ℂ) ^ s *
        ((1 + σ₁ : ℝ) : ℂ) ^ (-s)) * ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ) *
          (s * (Complex.Gamma (s + 1))⁻¹) * Complex.Gamma (s - 1 / 2) *
          spatialSpectralZeta σ₁ r₁ r₂ (s - 1 / 2)) by ring, hpow, one_mul]
  · simp

/-- Erratum #4 witness: for `σ₁ ≠ 0` (`0 < 1 + σ₁`, `0 < r₁, r₂, ξ`), `finiteTempZetaZeroPart`
differs from `finiteTempZetaZeroPartPaper` at `s = 2`. -/
theorem finiteTempZetaZeroPart_ne_paper {σ₁ r₁ r₂ ξ : ℝ} (hσ₁0 : σ₁ ≠ 0) (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    finiteTempZetaZeroPart σ₁ r₁ r₂ ξ 2 ≠ finiteTempZetaZeroPartPaper σ₁ r₁ r₂ ξ 2 := by
  have hs : 1 < ((2 : ℂ) - 1 / 2).re := by norm_num
  have hsp_ne : spatialSpectralZeta σ₁ r₁ r₂ ((2 : ℂ) - 1 / 2) ≠ 0 := by
    have hsum : Summable fun q : ℕ × ℕ ↦ (qNorm r₁ r₂ q) ^ (-3 / 2 : ℝ) :=
      (NumberTheory.summable_rectEpsteinQuadrantZeta hr₁ hr₂ hs).norm.congr fun q ↦ by
        rw [qNorm_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; congr 1; norm_num
    have hsp_pos : 0 < (spatialSpectralZeta σ₁ r₁ r₂ ((2 : ℂ) - 1 / 2)).re := by
      have hsum_eq : (∑' q : ℕ × ℕ, ((r₁ * ((q.1 + 1 : ℕ) : ℝ) ^ 2 +
            r₂ * ((q.2 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-((3 / 2 : ℝ) : ℂ))) =
          ((∑' q : ℕ × ℕ, (qNorm r₁ r₂ q) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]; refine tsum_congr fun q ↦ ?_
        rw [← qNorm_eq, show -((3 / 2 : ℝ) : ℂ) = ((-3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
          ← Complex.ofReal_cpow (qNorm_pos hr₁ hr₂ q).le]
      rw [spatialSpectralZeta_eq_spatialSpectralZetaSeries hr₁ hr₂ hs,
        spatialSpectralZetaSeries_apply, show (2 : ℂ) - 1 / 2 = ((3 / 2 : ℝ) : ℂ) by
          push_cast; norm_num, ← Complex.ofReal_cpow hσ₁.le,
        NumberTheory.rectEpsteinQuadrantZeta_apply, hsum_eq, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      exact mul_pos (Real.rpow_pos_of_pos hσ₁ _)
        (hsum.tsum_pos (fun q ↦ Real.rpow_nonneg (qNorm_pos hr₁ hr₂ q).le _) (0, 0)
          (Real.rpow_pos_of_pos (qNorm_pos hr₁ hr₂ (0, 0)) _))
    exact fun h ↦ by rw [h, Complex.zero_re] at hsp_pos; exact lt_irrefl _ hsp_pos
  have hpow_ne : ((1 + σ₁ : ℝ) : ℂ) ^ (-(2 : ℂ)) ≠ 1 := fun h ↦ by
    rw [show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two]
      at h
    have hre := congrArg Complex.re h; norm_cast at hre; rw [inv_eq_one] at hre
    rcases mul_eq_zero.mp (by nlinarith : (1 + σ₁ - 1) * (1 + σ₁ + 1) = 0) with h0 | h0 <;>
      [exact hσ₁0 (by linarith); linarith]
  have hfac : ((ξ : ℂ) / (Real.sqrt (4 * Real.pi) : ℂ)) * (2 * (Complex.Gamma (2 + 1))⁻¹) *
      Complex.Gamma (2 - 1 / 2) * spatialSpectralZeta σ₁ r₁ r₂ (2 - 1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hξ.ne')
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'))
      (mul_ne_zero (by norm_num) (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num))) hsp_ne
  intro heq
  rw [finiteTempZetaZeroPart_apply, finiteTempZetaZeroPartPaper_apply] at heq
  exact hpow_ne (mul_right_cancel₀ hfac (by linear_combination heq))

private lemma basset_term_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) * Real.exp (-a / t - b * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-a / t - b * t) =
        Real.sqrt (Real.pi / a) * Real.exp (-2 * Real.sqrt (a * b)) := by
  set α := Real.sqrt (a / b); have hα : 0 < α := Real.sqrt_pos.mpr (div_pos ha hb)
  set x := 2 * Real.sqrt (a * b); have hx : 0 < x := by positivity
  have hpow_eq : ∀ u > (0 : ℝ), α ^ (-3 / 2 : ℝ) * (u ^ (-1 / 2 - 1 : ℝ) *
        Real.exp (-(x / 2) * (u + u⁻¹))) =
      (α * u) ^ (-3 / 2 : ℝ) * Real.exp (-a / (α * u) - b * (α * u)) := fun u hu ↦ by
    have haα : a / α = Real.sqrt (a * b) := by
      rw [div_eq_iff hα.ne', show α = Real.sqrt a / Real.sqrt b from Real.sqrt_div ha.le b,
        Real.sqrt_mul ha.le]; field_simp [(Real.sqrt_pos.mpr hb).ne']; rw [Real.sq_sqrt ha.le]
    have hbα : b * α = Real.sqrt (a * b) := by
      rw [show α = Real.sqrt a / Real.sqrt b from Real.sqrt_div ha.le b, Real.sqrt_mul ha.le]
      field_simp [(Real.sqrt_pos.mpr hb).ne']; rw [Real.sq_sqrt hb.le]
    rw [Real.mul_rpow hα.le hu.le, show -(x / 2) * (u + u⁻¹) = -a / (α * u) - b * (α * u) by
      calc -(x / 2) * (u + u⁻¹) = -(a / α) * u⁻¹ - (b * α) * u := by
            rw [haα, hbα]; dsimp [x]; ring
        _ = _ := by field_simp [hα.ne', hu.ne'], show (-1 / 2 - 1 : ℝ) = -3 / 2 by norm_num]
    ring
  have hint_u : IntegrableOn
      (fun u : ℝ ↦ (α * u) ^ (-3 / 2 : ℝ) * Real.exp (-a / (α * u) - b * (α * u))) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((Real.integrableOn_bassetMacdonald (-1 / 2) hx).const_mul (α ^ (-3 / 2 : ℝ)))
      (fun u hu ↦ hpow_eq u hu) measurableSet_Ioi
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) * Real.exp (-a / t - b * t))
      (Ioi 0) := by
    simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) * Real.exp (-a / t - b * t)) 0 hα).mp
        (by simpa only [mul_zero] using hint_u)
  refine ⟨hint_t, ?_⟩
  have hcomp := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) * Real.exp (-a / t - b * t)) 0 hα
  rw [mul_zero, smul_eq_mul] at hcomp
  have hK : ∫ u in Ioi (0 : ℝ), u ^ (-1 / 2 - 1 : ℝ) * Real.exp (-(x / 2) * (u + u⁻¹)) =
      2 * Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x) := by
    have hbK := Real.besselK_eq_basset_integral (-1 / 2) hx
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.besselK_neg_left,
      Real.besselK_one_half hx] at hbK
    linarith
  have hpref :
      α ^ (-1 / 2 : ℝ) * (2 * Real.sqrt (Real.pi / (2 * x))) = Real.sqrt (Real.pi / a) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, show (α ^ (-1 / 2 : ℝ)) ^ 2 = α⁻¹ by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hα.le,
          show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one],
      mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show 2 * x = 4 * Real.sqrt (a * b) by dsimp [x]; ring,
      show α = Real.sqrt a / Real.sqrt b from Real.sqrt_div ha.le b, Real.sqrt_mul ha.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', Real.pi_ne_zero]
    rw [Real.sq_sqrt ha.le]; ring
  rw [← hcomp, show (∫ u in Ioi (0 : ℝ), (α * u) ^ (-3 / 2 : ℝ) *
      Real.exp (-a / (α * u) - b * (α * u))) = α ^ (-3 / 2 : ℝ) *
      ∫ u in Ioi (0 : ℝ), u ^ (-1 / 2 - 1 : ℝ) * Real.exp (-(x / 2) * (u + u⁻¹)) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (hpow_eq u hu).symm,
    ← mul_assoc, ← Real.rpow_one_add' hα.le (by norm_num),
    show (1 : ℝ) + (-3 / 2 : ℝ) = -1 / 2 by norm_num, hK, ← mul_assoc, hpref,
    show -x = -2 * Real.sqrt (a * b) by dsimp [x]; ring]

private lemma summable_exp_pos_modes {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hc : 0 < c) :
    Summable fun p : ℕ × ℕ × ℕ ↦
      Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) * Real.sqrt (qNorm r₁ r₂ p.2)) := by
  set δ := c * min (Real.sqrt r₁) (Real.sqrt r₂) / Real.sqrt 2
  have hδ : 0 < δ := div_pos (mul_pos hc (lt_min (Real.sqrt_pos.mpr hr₁) (Real.sqrt_pos.mpr hr₂)))
    (Real.sqrt_pos.mpr two_pos)
  set r := Real.exp (-δ)
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))).summable
  have hg1 : Summable fun n : ℕ ↦ r ^ (n + 1) := (summable_nat_add_iff 1).mpr hg
  refine (hg.mul_of_nonneg (hg1.mul_of_nonneg hg1 (fun _ ↦ pow_nonneg (Real.exp_pos _).le _)
    (fun _ ↦ pow_nonneg (Real.exp_pos _).le _)) (fun _ ↦ pow_nonneg (Real.exp_pos _).le _)
    (fun _ ↦ by positivity)).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun p ↦ ?_
  have hq : (Real.sqrt r₁ * ((p.2.1 + 1 : ℕ) : ℝ) + Real.sqrt r₂ * ((p.2.2 + 1 : ℕ) : ℝ)) /
      Real.sqrt 2 ≤ Real.sqrt (qNorm r₁ r₂ p.2) := Real.le_sqrt_of_sq_le (by
    rw [div_pow, Real.sq_sqrt (by norm_num), qNorm_eq]
    nlinarith [sq_nonneg (Real.sqrt r₁ * ((p.2.1 + 1 : ℕ) : ℝ) -
      Real.sqrt r₂ * ((p.2.2 + 1 : ℕ) : ℝ)), Real.sq_sqrt hr₁.le, Real.sq_sqrt hr₂.le])
  have hm1 : δ * (((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ)) ≤
      c * Real.sqrt (qNorm r₁ r₂ p.2) := by
    have hmin : min (Real.sqrt r₁) (Real.sqrt r₂) *
          (((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ)) ≤
        Real.sqrt r₁ * ((p.2.1 + 1 : ℕ) : ℝ) + Real.sqrt r₂ * ((p.2.2 + 1 : ℕ) : ℝ) := by
      have h1 := min_le_left (Real.sqrt r₁) (Real.sqrt r₂)
      have h2 := min_le_right (Real.sqrt r₁) (Real.sqrt r₂)
      nlinarith [show (0 : ℝ) ≤ ((p.2.1 + 1 : ℕ) : ℝ) by positivity,
        show (0 : ℝ) ≤ ((p.2.2 + 1 : ℕ) : ℝ) by positivity]
    calc δ * (((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ))
        = (c / Real.sqrt 2) * (min (Real.sqrt r₁) (Real.sqrt r₂) *
            (((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ))) := by dsimp [δ]; ring
      _ ≤ (c / Real.sqrt 2) * (Real.sqrt r₁ * ((p.2.1 + 1 : ℕ) : ℝ) +
            Real.sqrt r₂ * ((p.2.2 + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = c * ((Real.sqrt r₁ * ((p.2.1 + 1 : ℕ) : ℝ) +
            Real.sqrt r₂ * ((p.2.2 + 1 : ℕ) : ℝ)) / Real.sqrt 2) := by ring
      _ ≤ c * Real.sqrt (qNorm r₁ r₂ p.2) := mul_le_mul_of_nonneg_left hq hc.le
  have hk_real : ((p.1 : ℝ) + ((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ)) ≤
      ((p.1 + 1 : ℕ) : ℝ) * (((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (by nlinarith : p.1 + (p.2.1 + 1) + (p.2.2 + 1) ≤
      (p.1 + 1) * ((p.2.1 + 1) + (p.2.2 + 1)))
  have hexp_le : δ * ((p.1 : ℝ) + ((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ)) ≤
      c * ((p.1 + 1 : ℕ) : ℝ) * Real.sqrt (qNorm r₁ r₂ p.2) :=
    calc δ * ((p.1 : ℝ) + ((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ))
        ≤ δ * (((p.1 + 1 : ℕ) : ℝ) * (((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hk_real hδ.le
      _ = ((p.1 + 1 : ℕ) : ℝ) * (δ * (((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ))) := by ring
      _ ≤ ((p.1 + 1 : ℕ) : ℝ) * (c * Real.sqrt (qNorm r₁ r₂ p.2)) :=
          mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = c * ((p.1 + 1 : ℕ) : ℝ) * Real.sqrt (qNorm r₁ r₂ p.2) := by ring
  rw [show r ^ p.1 * (r ^ (p.2.1 + 1) * r ^ (p.2.2 + 1)) = Real.exp (-(δ * ((p.1 : ℝ) +
      ((p.2.1 + 1 : ℕ) : ℝ) + ((p.2.2 + 1 : ℕ) : ℝ)))) by
    simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring, Real.exp_le_exp]
  linarith

/-- Exact evaluation of the `s = 0` positive-mode Mellin integral via
`Real.besselK_eq_basset_integral` (`K_{-1/2} = K_{1/2}`). -/
theorem integral_inv_mul_thermalPosModesKernel {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    ∫ t in Ioi (0 : ℝ), t⁻¹ * thermalPosModesKernel σ₁ r₁ r₂ ξ t =
      2 * ∑' p : ℕ × ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-ξ * ((p.1 + 1 : ℕ) : ℝ) *
          Real.sqrt (r₁ * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2.2 + 1 : ℕ) : ℝ) ^ 2) /
          Real.sqrt (1 + σ₁)) := by
  set C := ξ / Real.sqrt (Real.pi * (1 + σ₁))
  have hC : 0 < C := div_pos hξ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hσ₁))
  set A := ξ ^ 2 / (4 * (1 + σ₁))
  have hA : 0 < A := div_pos (sq_pos_of_pos hξ) (mul_pos (by norm_num) hσ₁)
  let a : ℕ → ℝ := fun k ↦ A * ((k + 1 : ℕ) : ℝ) ^ 2
  let F : ℕ × ℕ × ℕ → ℝ → ℝ := fun p t ↦
    C * (t ^ (-3 / 2 : ℝ) * Real.exp (-a p.1 / t - qNorm r₁ r₂ p.2 * t))
  have hterm : ∀ p : ℕ × ℕ × ℕ, Integrable (F p) (volume.restrict (Ioi 0)) ∧
      ∫ t in Ioi (0 : ℝ), F p t = 2 * (((p.1 + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-ξ * ((p.1 + 1 : ℕ) : ℝ) * thermalFreq σ₁ r₁ r₂ p.2)) := fun p ↦ by
    obtain ⟨hint, heval⟩ := basset_term_integral (mul_pos hA (by positivity) : 0 < a p.1)
      (qNorm_pos hr₁ hr₂ p.2)
    refine ⟨hint.const_mul C, ?_⟩
    have hpref : C * Real.sqrt (Real.pi / a p.1) = 2 * ((p.1 + 1 : ℕ) : ℝ)⁻¹ := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp [C, A, a]
      rw [div_pow, Real.sq_sqrt (mul_pos Real.pi_pos hσ₁).le]
      field_simp [hξ.ne', hσ₁.ne', Real.pi_ne_zero]; ring
    have hexp : -2 * Real.sqrt (a p.1 * qNorm r₁ r₂ p.2) =
        -ξ * ((p.1 + 1 : ℕ) : ℝ) * thermalFreq σ₁ r₁ r₂ p.2 := by
      have h4 : (2 * Real.sqrt (1 + σ₁)) ^ 2 = 4 * (1 + σ₁) := by
        rw [mul_pow, Real.sq_sqrt hσ₁.le]; norm_num
      rw [show a p.1 * qNorm r₁ r₂ p.2 =
          (ξ * ((p.1 + 1 : ℕ) : ℝ) / (2 * Real.sqrt (1 + σ₁))) ^ 2 * qNorm r₁ r₂ p.2 by
        dsimp [a, A]; rw [div_pow, h4]; ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), thermalFreq]; ring
    rw [show (∫ t in Ioi (0 : ℝ), F p t) = C * ∫ t in Ioi (0 : ℝ),
        t ^ (-3 / 2 : ℝ) * Real.exp (-a p.1 / t - qNorm r₁ r₂ p.2 * t)
        from integral_const_mul C _, heval, ← mul_assoc, hpref, hexp, mul_assoc]
  have hs_rhs : Summable fun p : ℕ × ℕ × ℕ ↦ ((p.1 + 1 : ℕ) : ℝ)⁻¹ *
      Real.exp (-ξ * ((p.1 + 1 : ℕ) : ℝ) * thermalFreq σ₁ r₁ r₂ p.2) :=
    (summable_exp_pos_modes hr₁ hr₂ (div_pos hξ (Real.sqrt_pos.mpr hσ₁))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ by
        rw [thermalFreq, show -ξ * ((p.1 + 1 : ℕ) : ℝ) *
            (Real.sqrt (qNorm r₁ r₂ p.2) / Real.sqrt (1 + σ₁)) =
            -(ξ / Real.sqrt (1 + σ₁)) * ((p.1 + 1 : ℕ) : ℝ) * Real.sqrt (qNorm r₁ r₂ p.2) by ring]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos p.1))
  have hsum_norm : Summable fun p : ℕ × ℕ × ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F p t‖ :=
    (hs_rhs.mul_left 2).congr fun p ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (f := fun t : ℝ ↦ ‖F p t‖) (g := F p)
        fun t ht ↦ Real.norm_of_nonneg (mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg ht.le _)
          (Real.exp_pos _).le)), (hterm p).2]
  have hrw : ∫ t in Ioi (0 : ℝ), ∑' p : ℕ × ℕ × ℕ, F p t =
      ∫ t in Ioi (0 : ℝ), t⁻¹ * thermalPosModesKernel σ₁ r₁ r₂ ξ t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      have hk_sum := NumberTheory.summable_rectThetaTail hA (inv_pos.mpr ht)
      have hn_sum := NumberTheory.summable_rectThetaTail hr₁ ht
      have hm_sum := NumberTheory.summable_rectThetaTail hr₂ ht
      have hnm := hn_sum.mul_of_nonneg hm_sum (fun _ ↦ (Real.exp_pos _).le)
        (fun _ ↦ (Real.exp_pos _).le)
      have hknm := hk_sum.mul_of_nonneg hnm (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ by positivity)
      rw [thermalPosModesKernel_apply, NumberTheory.rectThetaTail_eq_tsum,
        NumberTheory.rectThetaTail_eq_tsum, NumberTheory.rectThetaTail_eq_tsum,
        mul_assoc (_ * _ * ∑' k, _) (∑' n, _) (∑' m, _), hn_sum.tsum_mul_tsum hm_sum hnm,
        mul_assoc (ξ / Real.sqrt (Real.pi * (1 + σ₁)) * t ^ (-1 / 2 : ℝ)),
        hk_sum.tsum_mul_tsum hnm hknm, ← mul_assoc _ (C * _), ← mul_assoc t⁻¹ C, mul_comm t⁻¹ C,
        mul_assoc C t⁻¹, show t⁻¹ * t ^ (-1 / 2 : ℝ) = t ^ (-3 / 2 : ℝ) by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num, ← tsum_mul_left]
      exact (tsum_congr fun p ↦ by
        dsimp [F, a]
        rw [qNorm_eq, mul_assoc C (t ^ (-3 / 2 : ℝ)), ← Real.exp_add, ← Real.exp_add]
        congr 3; ring).symm
  rw [← hrw, ← integral_tsum_of_summable_integral_norm (fun p ↦ (hterm p).1) hsum_norm,
    ← tsum_mul_left]
  exact tsum_congr fun p ↦ by rw [(hterm p).2, thermalFreq_eq]; ring_nf

/-- Exact derivative of `finiteTempZeta` at `s = 0` (Eq. (4.9)). -/
theorem hasDerivAt_finiteTempZeta_zero {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    HasDerivAt (finiteTempZeta σ₁ r₁ r₂ ξ)
      (-(ξ : ℂ) * spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2) +
        ((2 * ∑' p : ℕ × ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ)⁻¹ *
          Real.exp (-ξ * ((p.1 + 1 : ℕ) : ℝ) *
            Real.sqrt (r₁ * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2.2 + 1 : ℕ) : ℝ) ^ 2) /
            Real.sqrt (1 + σ₁)) : ℝ) : ℂ)) 0 := by
  have hpos := MeasureTheory.hasDerivAt_mellinGammaZeta_zero
    (c_neg1 := (0 : ℂ)) (c_0 := (0 : ℂ)) (c_top := (0 : ℂ)) zero_lt_one zero_lt_one
    (locallyIntegrableOn_thermalPosModesKernel hσ₁ hr₁ hr₂ hξ)
    (by simpa only [smul_zero, sub_zero] using
      thermalPosModesKernel_isBigO_nhdsGT_zero hσ₁ hr₁ hr₂ hξ 1)
    (by simpa only [sub_zero] using thermalPosModesKernel_isBigO_atTop hσ₁ hr₁ hr₂ hξ 1)
  have hI0 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * thermalPosModesKernel σ₁ r₁ r₂ ξ t) (Ioi 0) :=
    IntegrableOn.congr_fun
      (integrableOn_cpow_mul_thermalPosModesKernel hσ₁ hr₁ hr₂ hξ 0).norm
      (fun t ht ↦ by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.zero_re,
          Complex.one_re, zero_sub, Real.rpow_neg_one, Complex.norm_real,
          Real.norm_of_nonneg (thermalPosModesKernel_nonneg hξ ht)]) measurableSet_Ioi
  have hreg : MeasureTheory.mellinRegularizedIntegral
      (fun t ↦ (thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℂ)) 0 0 0 =
      ((∫ t in Ioi (0 : ℝ), t⁻¹ * thermalPosModesKernel σ₁ r₁ r₂ ξ t : ℝ) : ℂ) := by
    have hcongr : ∀ s : Set ℝ, (∫ u in s, u⁻¹ • (thermalPosModesKernel σ₁ r₁ r₂ ξ u : ℂ)) =
        ((∫ u in s, u⁻¹ * thermalPosModesKernel σ₁ r₁ r₂ ξ u : ℝ) : ℂ) := fun s ↦ by
      simp_rw [Complex.real_smul, ← Complex.ofReal_mul]; exact integral_ofReal (𝕜 := ℂ)
    rw [MeasureTheory.mellinRegularizedIntegral_def]
    simp only [smul_zero, sub_zero, add_zero, hcongr (Ioc 0 1), hcongr (Ioi 1)]
    rw [← Complex.ofReal_add, ← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hI0.mono_set Ioc_subset_Ioi_self)
        (hI0.mono_set (Ioi_subset_Ioi zero_le_one)), Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hreg, integral_inv_mul_thermalPosModesKernel hσ₁ hr₁ hr₂ hξ] at hpos
  exact ((hasDerivAt_finiteTempZetaZeroPart_zero hσ₁ hr₁ hr₂).add hpos).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (finiteTempZeta_apply σ₁ r₁ r₂ ξ s).symm)

end AnalyticContinuationAndDerivZero

section EffectiveActionAndCasimirEnergy

/-- Real identification `spatialSpectralZeta σ₁ r₁ r₂ (-1/2) = ↑(2 * zeroTempCasimirEnergy)`. -/
theorem spatialSpectralZeta_neg_half_eq_coe {σ₁ r₁ r₂ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2 : ℂ) =
      ((2 * zeroTempCasimirEnergy σ₁ r₁ r₂ : ℝ) : ℂ) := by
  have h3 : riemannZeta 3 = ((riemannZeta 3).re : ℂ) := Complex.ext rfl <| by
    have hC : riemannZeta 3 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num),
        Complex.ofReal_tsum]
      exact tsum_congr fun n ↦ by push_cast; rfl
    rw [Complex.ofReal_im, hC, Complex.ofReal_im]
  have h2 : riemannZeta 2 = ((riemannZeta 2).re : ℂ) :=
    Complex.ext rfl (by rw [riemannZeta_two]; norm_cast)
  have hcpow : ((1 + σ₁ : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = (((1 + σ₁) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.ofReal_cpow hσ₁.le]
  have hC : spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2 : ℂ) =
      (((1 + σ₁) ^ (-1 / 2 : ℝ) * (-1 / (4 * Real.pi ^ 2) *
        (1 / 2 * (riemannZeta 3).re * (r₁ / Real.sqrt r₂ + r₂ / Real.sqrt r₁) + r₁ * r₂ *
          (∑' q : ℕ × ℕ, (r₂ * ((q.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((q.2 + 1 : ℕ) : ℝ) ^ 2) ^
            (-3 / 2 : ℝ)) - (riemannZeta 2).re * (Real.sqrt r₁ + Real.sqrt r₂))) : ℝ) : ℂ) := by
    rw [spatialSpectralZeta_apply, hcpow,
      NumberTheory.rectEpsteinQuadrantZetaCont_neg_half hr₁ hr₂, h3, h2]
    push_cast; rfl
  exact Complex.ext (by simp only [Complex.ofReal_re, zeroTempCasimirEnergy_apply]; ring)
    (by rw [hC, Complex.ofReal_im, Complex.ofReal_im])

/-- Real derivative `(deriv (finiteTempZeta σ₁ r₁ r₂ ξ) 0).re` entering `E_C` (Eq. (4.3)). -/
def finiteTempZetaDerivZero (σ₁ r₁ r₂ ξ : ℝ) : ℝ :=
  (deriv (finiteTempZeta σ₁ r₁ r₂ ξ) 0).re
theorem finiteTempZetaDerivZero_def (σ₁ r₁ r₂ ξ : ℝ) :
    finiteTempZetaDerivZero σ₁ r₁ r₂ ξ = (deriv (finiteTempZeta σ₁ r₁ r₂ ξ) 0).re := by rfl
@[simp, grind =] theorem finiteTempZetaDerivZero_apply (σ₁ r₁ r₂ ξ : ℝ) :
    finiteTempZetaDerivZero σ₁ r₁ r₂ ξ = (deriv (finiteTempZeta σ₁ r₁ r₂ ξ) 0).re := by rfl

/-- Closed-form expression for `ζ'_O(0)` in pure real variables (Eq. (4.9)). -/
theorem finiteTempZetaDerivZero_eq {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    finiteTempZetaDerivZero σ₁ r₁ r₂ ξ = -ξ * (2 * zeroTempCasimirEnergy σ₁ r₁ r₂) +
      2 * ∑' p : ℕ × ℕ × ℕ, ((p.1 + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-ξ * ((p.1 + 1 : ℕ) : ℝ) *
          Real.sqrt (r₁ * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2.2 + 1 : ℕ) : ℝ) ^ 2) /
          Real.sqrt (1 + σ₁)) := by
  rw [finiteTempZetaDerivZero_apply, (hasDerivAt_finiteTempZeta_zero hσ₁ hr₁ hr₂ hξ).deriv,
    spatialSpectralZeta_neg_half_eq_coe hσ₁ hr₁ hr₂]
  norm_cast

/-- Finite-temperature Casimir energy `E_C = E_{C,0} + ΔE_C(ξ)` (Eq. (4.10)). -/
def finiteTempCasimirEnergy (σ₁ r₁ r₂ ξ : ℝ) : ℝ :=
  zeroTempCasimirEnergy σ₁ r₁ r₂ + (1 / Real.sqrt (1 + σ₁)) * ∑' p : ℕ × ℕ,
    Real.sqrt (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) /
      (Real.exp (ξ * Real.sqrt (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
        r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) / Real.sqrt (1 + σ₁)) - 1)
theorem finiteTempCasimirEnergy_def (σ₁ r₁ r₂ ξ : ℝ) :
    finiteTempCasimirEnergy σ₁ r₁ r₂ ξ =
      zeroTempCasimirEnergy σ₁ r₁ r₂ + (1 / Real.sqrt (1 + σ₁)) * ∑' p : ℕ × ℕ,
        Real.sqrt (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) /
          (Real.exp (ξ * Real.sqrt (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
            r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) / Real.sqrt (1 + σ₁)) - 1) := by rfl
@[simp, grind =] theorem finiteTempCasimirEnergy_apply (σ₁ r₁ r₂ ξ : ℝ) :
    finiteTempCasimirEnergy σ₁ r₁ r₂ ξ =
      zeroTempCasimirEnergy σ₁ r₁ r₂ + (1 / Real.sqrt (1 + σ₁)) * ∑' p : ℕ × ℕ,
        Real.sqrt (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) /
          (Real.exp (ξ * Real.sqrt (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
            r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) / Real.sqrt (1 + σ₁)) - 1) := by rfl

private lemma summable_thermal_weighted {σ₁ r₁ r₂ c : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hc : 0 < c) :
    Summable fun p : ℕ × ℕ × ℕ ↦ thermalFreq σ₁ r₁ r₂ p.2 *
      Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) * thermalFreq σ₁ r₁ r₂ p.2) := by
  have hs := summable_exp_pos_modes hr₁ hr₂ (div_pos (half_pos hc) (Real.sqrt_pos.mpr hσ₁))
  refine (hs.mul_left (2 / c)).of_nonneg_of_le
    (fun p ↦ mul_nonneg (thermalFreq_pos hσ₁ hr₁ hr₂ p.2).le (Real.exp_pos _).le) fun p ↦ ?_
  set ω := thermalFreq σ₁ r₁ r₂ p.2
  have hk1 : (1 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.1
  have h2 : ω ≤ (2 / c) * Real.exp ((c / 2) * (((p.1 + 1 : ℕ) : ℝ) * ω)) :=
    (le_mul_of_one_le_left (thermalFreq_pos hσ₁ hr₁ hr₂ p.2).le hk1).trans
      ((show ((p.1 + 1 : ℕ) : ℝ) * ω = (2 / c) * ((c / 2) * (((p.1 + 1 : ℕ) : ℝ) * ω)) by
        field_simp [hc.ne']).trans_le (mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp ((c / 2) * (((p.1 + 1 : ℕ) : ℝ) * ω))])
          (by positivity)))
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [ω]; rw [thermalFreq]; ring

private lemma summable_thermal_energy_terms {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    Summable fun q : ℕ × ℕ ↦
      Real.sqrt (r₁ * ((q.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2 + 1 : ℕ) : ℝ) ^ 2) /
        (Real.exp (ξ * Real.sqrt (r₁ * ((q.1 + 1 : ℕ) : ℝ) ^ 2 +
          r₂ * ((q.2 + 1 : ℕ) : ℝ) ^ 2) / Real.sqrt (1 + σ₁)) - 1) := by
  have hs0 := (summable_thermal_weighted hσ₁ hr₁ hr₂ hξ).comp_injective
    (fun (q₁ q₂ : ℕ × ℕ) h ↦ by simpa using h : Function.Injective fun q : ℕ × ℕ ↦ (0, q))
  have hω₀ := thermalFreq_pos hσ₁ hr₁ hr₂ (0, 0)
  have hden0 : 0 < 1 - Real.exp (-ξ * thermalFreq σ₁ r₁ r₂ (0, 0)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hs_tf : Summable fun q : ℕ × ℕ ↦
      Real.sqrt (qNorm r₁ r₂ q) / (Real.exp (ξ * thermalFreq σ₁ r₁ r₂ q) - 1) := by
    refine (hs0.mul_left (Real.sqrt (1 + σ₁) *
        (1 - Real.exp (-ξ * thermalFreq σ₁ r₁ r₂ (0, 0)))⁻¹)).of_nonneg_of_le
      (fun q ↦ div_nonneg (Real.sqrt_nonneg _)
        (sub_nonneg.mpr (Real.one_le_exp (mul_pos hξ (thermalFreq_pos hσ₁ hr₁ hr₂ q)).le)))
      fun q ↦ ?_
    have hden : 1 - Real.exp (-ξ * thermalFreq σ₁ r₁ r₂ (0, 0)) ≤
        1 - Real.exp (-ξ * thermalFreq σ₁ r₁ r₂ q) := by
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (thermalFreq_mono (σ₁ := σ₁) hr₁ hr₂ q) (neg_nonpos.mpr hξ.le))
      linarith
    have heq : Real.sqrt (qNorm r₁ r₂ q) / (Real.exp (ξ * thermalFreq σ₁ r₁ r₂ q) - 1) =
        Real.sqrt (1 + σ₁) * (thermalFreq σ₁ r₁ r₂ q * Real.exp (-ξ * thermalFreq σ₁ r₁ r₂ q) /
          (1 - Real.exp (-ξ * thermalFreq σ₁ r₁ r₂ q))) := by
      have hexp_ne : Real.exp (ξ * thermalFreq σ₁ r₁ r₂ q) ≠ 0 := (Real.exp_pos _).ne'
      have hs_ne : Real.sqrt (1 + σ₁) ≠ 0 := (Real.sqrt_pos.mpr hσ₁).ne'
      rw [show -ξ * thermalFreq σ₁ r₁ r₂ q = -(ξ * thermalFreq σ₁ r₁ r₂ q) by ring, Real.exp_neg,
        thermalFreq]
      field_simp [hs_ne, hexp_ne]
    rw [heq, Function.comp_apply, show (Real.sqrt (1 + σ₁) *
        (1 - Real.exp (-ξ * thermalFreq σ₁ r₁ r₂ (0, 0)))⁻¹) * (thermalFreq σ₁ r₁ r₂ q *
        Real.exp (-ξ * ((0 + 1 : ℕ) : ℝ) * thermalFreq σ₁ r₁ r₂ q)) =
        Real.sqrt (1 + σ₁) * (thermalFreq σ₁ r₁ r₂ q * Real.exp (-ξ * thermalFreq σ₁ r₁ r₂ q) /
        (1 - Real.exp (-ξ * thermalFreq σ₁ r₁ r₂ (0, 0)))) by
      simp only [Nat.zero_add, Nat.cast_one, mul_one]; ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (mul_nonneg (thermalFreq_pos hσ₁ hr₁ hr₂ q).le (Real.exp_pos _).le) hden0 hden)
      (Real.sqrt_nonneg _)
  exact hs_tf.congr fun q ↦ by rw [thermalFreq_eq, qNorm_eq, ← mul_div_assoc]

/-- Exact `ξ`-derivative of `ζ'_O(0)` yielding `E_C = (-1 / 2) ∂_ξ ζ'_O(0)`
(Eqs. (4.3), and (4.10)). -/
theorem hasDerivAt_finiteTempZetaDerivZero {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    HasDerivAt (fun ξ' ↦ finiteTempZetaDerivZero σ₁ r₁ r₂ ξ')
      (-2 * finiteTempCasimirEnergy σ₁ r₁ r₂ ξ) ξ := by
  let ω := thermalFreq σ₁ r₁ r₂
  have hω : ∀ q, 0 < ω q := thermalFreq_pos hσ₁ hr₁ hr₂
  let g : ℕ × ℕ × ℕ → ℝ → ℝ := fun p ξ' ↦
    ((p.1 + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-ξ' * ((p.1 + 1 : ℕ) : ℝ) * ω p.2)
  let g' : ℕ × ℕ × ℕ → ℝ → ℝ := fun p ξ' ↦
    -ω p.2 * Real.exp (-ξ' * ((p.1 + 1 : ℕ) : ℝ) * ω p.2)
  have hderiv_series : HasDerivAt (fun ξ' ↦ ∑' p : ℕ × ℕ × ℕ, g p ξ')
      (∑' p : ℕ × ℕ × ℕ, g' p ξ) ξ := by
    refine hasDerivAt_tsum_of_isPreconnected (F := ℝ) (g := g) (g' := g')
      (summable_thermal_weighted hσ₁ hr₁ hr₂ (half_pos hξ)) isOpen_Ioi isPreconnected_Ioi
      (fun p ξ' _ ↦ ?_) (fun p ξ' (hξ' : ξ / 2 < ξ') ↦ ?_) (half_lt_self hξ) ?_ (half_lt_self hξ)
    · have hlin : HasDerivAt (fun x : ℝ ↦ -x * ((p.1 + 1 : ℕ) : ℝ) * ω p.2)
          (-(((p.1 + 1 : ℕ) : ℝ) * ω p.2)) ξ' := by
        convert ((hasDerivAt_id' ξ').neg.mul_const ((p.1 + 1 : ℕ) : ℝ)).mul_const (ω p.2)
          using 1; ring
      convert ((hlin.exp).const_mul ((p.1 + 1 : ℕ) : ℝ)⁻¹) using 1
      dsimp [g']; field_simp [(by positivity : ((p.1 + 1 : ℕ) : ℝ) ≠ 0)]
    · have hp : 0 ≤ ((p.1 + 1 : ℕ) : ℝ) * ω p.2 := mul_nonneg (by positivity) (hω p.2).le
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hω p.2).le,
        abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hω p.2).le
    · exact (summable_exp_pos_modes hr₁ hr₂ (div_pos (half_pos hξ) (Real.sqrt_pos.mpr hσ₁))
        ).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ by
          have hp : 0 ≤ ((p.1 + 1 : ℕ) : ℝ) * ω p.2 := mul_nonneg (by positivity) (hω p.2).le
          refine (mul_le_of_le_one_left (Real.exp_pos _).le
            (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos p.1))).trans
            (Real.exp_le_exp.mpr (by
              rw [show -(ξ / 2 / Real.sqrt (1 + σ₁)) * ((p.1 + 1 : ℕ) : ℝ) *
                  Real.sqrt (qNorm r₁ r₂ p.2) = -(ξ / 2) * (((p.1 + 1 : ℕ) : ℝ) * ω p.2) by
                dsimp [ω]; rw [thermalFreq]; ring]
              nlinarith))
  have hsum_g' : ∑' p : ℕ × ℕ × ℕ, g' p ξ = -∑' q : ℕ × ℕ, ω q / (Real.exp (ξ * ω q) - 1) := by
    have hs_g' : Summable fun p : ℕ × ℕ × ℕ ↦ g' p ξ :=
      (summable_thermal_weighted hσ₁ hr₁ hr₂ hξ).neg.congr fun p ↦ by dsimp [g', ω]; ring
    have hs_comm : Summable fun qk : (ℕ × ℕ) × ℕ ↦ g' (qk.2, qk.1) ξ := hs_g'.prod_symm
    have hinner : ∀ q : ℕ × ℕ, Summable (fun k : ℕ ↦ g' (k, q) ξ) ∧
        ∑' k : ℕ, g' (k, q) ξ = -(ω q / (Real.exp (ξ * ω q) - 1)) := fun q ↦ by
      set r := Real.exp (-(ξ * ω q))
      have hg_r := hasSum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hξ (hω q))))
      have heq_k : ∀ k : ℕ, g' (k, q) ξ = -ω q * r * r ^ k := fun k ↦ by
        dsimp [g', r]; rw [← Real.exp_nat_mul, mul_assoc (-ω q), ← Real.exp_add]
        congr 2; push_cast; ring
      refine ⟨(hg_r.summable.mul_left (-ω q * r)).congr (fun k ↦ (heq_k k).symm), ?_⟩
      rw [tsum_congr heq_k, tsum_mul_left, hg_r.tsum_eq]
      have h1r : r * (1 - r)⁻¹ = 1 / (Real.exp (ξ * ω q) - 1) := by
        have hexp_ne : Real.exp (ξ * ω q) - 1 ≠ 0 :=
          sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hξ (hω q))).ne'
        rw [show r = (Real.exp (ξ * ω q))⁻¹ by dsimp [r]; exact Real.exp_neg _]
        field_simp [hexp_ne]
      calc -ω q * r * (1 - r)⁻¹ = -ω q * (r * (1 - r)⁻¹) := by ring
        _ = -(ω q / (Real.exp (ξ * ω q) - 1)) := by rw [h1r]; ring
    rw [← (Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq (fun p ↦ g' p ξ)]
    change (∑' qk : (ℕ × ℕ) × ℕ, g' (qk.2, qk.1) ξ) = _
    rw [hs_comm.tsum_prod' (fun q ↦ (hinner q).1), tsum_congr fun q ↦ (hinner q).2, tsum_neg]
  have hlin_zero : HasDerivAt (fun ξ' : ℝ ↦ -ξ' * (2 * zeroTempCasimirEnergy σ₁ r₁ r₂))
      (-(2 * zeroTempCasimirEnergy σ₁ r₁ r₂)) ξ := by
    simpa [neg_mul] using ((hasDerivAt_id' ξ).neg).mul_const (2 * zeroTempCasimirEnergy σ₁ r₁ r₂)
  have hev : (fun ξ' : ℝ ↦ -ξ' * (2 * zeroTempCasimirEnergy σ₁ r₁ r₂) +
      2 * ∑' p : ℕ × ℕ × ℕ, g p ξ') =ᶠ[𝓝 ξ] fun ξ' ↦ finiteTempZetaDerivZero σ₁ r₁ r₂ ξ' := by
    filter_upwards [Ioi_mem_nhds hξ] with ξ' hξ'
    rw [finiteTempZetaDerivZero_eq hσ₁ hr₁ hr₂ hξ']
    congr 2; exact tsum_congr fun p ↦ by dsimp [g, ω]; rw [thermalFreq_eq]; ring_nf
  refine ((hlin_zero.add (hderiv_series.const_mul 2)).congr_of_eventuallyEq
    hev.symm).congr_deriv ?_
  rw [hsum_g', finiteTempCasimirEnergy_apply,
    show ∑' q : ℕ × ℕ, ω q / (Real.exp (ξ * ω q) - 1) = (1 / Real.sqrt (1 + σ₁)) *
      ∑' q : ℕ × ℕ, Real.sqrt (r₁ * ((q.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2 + 1 : ℕ) : ℝ) ^ 2) /
        (Real.exp (ξ * Real.sqrt (r₁ * ((q.1 + 1 : ℕ) : ℝ) ^ 2 +
          r₂ * ((q.2 + 1 : ℕ) : ℝ) ^ 2) / Real.sqrt (1 + σ₁)) - 1) by
      rw [← tsum_mul_left]; exact tsum_congr fun q ↦ by
        dsimp [ω]; rw [thermalFreq_eq, mul_div_assoc ξ]; ring]
  ring

/-- Casimir energy identity `E_C = (-1 / 2) ∂_ξ ζ'_O(0)` (Eqs. (4.3) and (4.10)). -/
theorem finiteTempCasimirEnergy_eq_neg_half_deriv {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    (-1 / 2 : ℝ) * deriv (fun ξ' ↦ finiteTempZetaDerivZero σ₁ r₁ r₂ ξ') ξ =
      finiteTempCasimirEnergy σ₁ r₁ r₂ ξ := by
  rw [(hasDerivAt_finiteTempZetaDerivZero hσ₁ hr₁ hr₂ hξ).deriv]; ring

/-- Thermal corrections strictly increase the Casimir energy above zero temperature
(`E_C > E_{C,0}`). -/
theorem zeroTempCasimirEnergy_lt_finiteTempCasimirEnergy {σ₁ r₁ r₂ ξ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ : 0 < ξ) :
    zeroTempCasimirEnergy σ₁ r₁ r₂ < finiteTempCasimirEnergy σ₁ r₁ r₂ ξ := by
  rw [finiteTempCasimirEnergy_apply, lt_add_iff_pos_right]
  exact mul_pos (div_pos one_pos (Real.sqrt_pos.mpr hσ₁))
    ((summable_thermal_energy_terms hσ₁ hr₁ hr₂ hξ).tsum_pos
      (fun _ ↦ div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
      (0, 0) (div_pos (Real.sqrt_pos.mpr (by positivity))
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))))

/-- `finiteTempCasimirEnergy` is strictly decreasing in inverse temperature `ξ > 0`. -/
theorem finiteTempCasimirEnergy_strictAnti_xi {σ₁ r₁ r₂ ξ₁ ξ₂ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hξ₁ : 0 < ξ₁) (hξ : ξ₁ < ξ₂) :
    finiteTempCasimirEnergy σ₁ r₁ r₂ ξ₂ < finiteTempCasimirEnergy σ₁ r₁ r₂ ξ₁ := by
  simp only [finiteTempCasimirEnergy_apply, ← qNorm_eq]
  have hlt : ∀ q : ℕ × ℕ,
      Real.sqrt (qNorm r₁ r₂ q) /
          (Real.exp (ξ₂ * Real.sqrt (qNorm r₁ r₂ q) / Real.sqrt (1 + σ₁)) - 1) <
        Real.sqrt (qNorm r₁ r₂ q) /
          (Real.exp (ξ₁ * Real.sqrt (qNorm r₁ r₂ q) / Real.sqrt (1 + σ₁)) - 1) := fun q ↦ by
    have hq := Real.sqrt_pos.mpr (qNorm_pos hr₁ hr₂ q)
    have h1 : 0 < Real.exp (ξ₁ * Real.sqrt (qNorm r₁ r₂ q) / Real.sqrt (1 + σ₁)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hξ₁ hq) (Real.sqrt_pos.mpr hσ₁)))
    exact div_lt_div_of_pos_left hq h1 (by gcongr)
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (((summable_thermal_energy_terms hσ₁ hr₁ hr₂ (hξ₁.trans hξ)).congr fun _ ↦ by
      rw [qNorm_eq]).tsum_lt_tsum (fun q ↦ (hlt q).le) (i := (0, 0)) (hlt (0, 0))
      ((summable_thermal_energy_terms hσ₁ hr₁ hr₂ hξ₁).congr fun _ ↦ by rw [qNorm_eq]))
    (div_pos one_pos (Real.sqrt_pos.mpr hσ₁))) (zeroTempCasimirEnergy σ₁ r₁ r₂)

/-- `finiteTempCasimirEnergy` is strictly increasing in temperature `T > 0` (`ξ = 1 / T`). -/
theorem finiteTempCasimirEnergy_strictMono_temp {σ₁ r₁ r₂ T₁ T₂ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    finiteTempCasimirEnergy σ₁ r₁ r₂ T₁⁻¹ < finiteTempCasimirEnergy σ₁ r₁ r₂ T₂⁻¹ :=
  finiteTempCasimirEnergy_strictAnti_xi hσ₁ hr₁ hr₂ (inv_pos.mpr (hT₁.trans hT))
    (inv_strictAnti₀ hT₁ hT)

/-- Parallel Casimir energy specialization (`(1 - σ₂)` operator-consistent parameter). -/
theorem finiteTempCasimirEnergy_parCorr {L a σ₁ σ₂ ξ : ℝ} {M : ℝ → ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hL : L ≠ 0) (hσ₂ : σ₂ < 1) (hM : ∫ u in (0 : ℝ)..1, M u < 1 / a ^ 2) (hξ : 0 < ξ) :
    (-1 / 2 : ℝ) *
        deriv (fun ξ' ↦ finiteTempZetaDerivZero σ₁ (r1Par M a) (r2ParCorr L σ₂) ξ') ξ =
      finiteTempCasimirEnergy σ₁ (r1Par M a) (r2ParCorr L σ₂) ξ :=
  finiteTempCasimirEnergy_eq_neg_half_deriv hσ₁ (r1Par_pos hM) (r2ParCorr_pos hL hσ₂) hξ

/-- Parallel Casimir energy specialization (paper's `(1 - σ₂)^2` parameter). -/
theorem finiteTempCasimirEnergy_parPaper {L a σ₁ σ₂ ξ : ℝ} {M : ℝ → ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hL : L ≠ 0) (hσ₂ : σ₂ ≠ 1) (hM : ∫ u in (0 : ℝ)..1, M u < 1 / a ^ 2) (hξ : 0 < ξ) :
    (-1 / 2 : ℝ) *
        deriv (fun ξ' ↦ finiteTempZetaDerivZero σ₁ (r1Par M a) (r2ParPaper L σ₂) ξ') ξ =
      finiteTempCasimirEnergy σ₁ (r1Par M a) (r2ParPaper L σ₂) ξ :=
  finiteTempCasimirEnergy_eq_neg_half_deriv hσ₁ (r1Par_pos hM) (r2ParPaper_pos hL hσ₂) hξ

/-- Perpendicular Casimir energy specialization (`(1 - σ₂)` operator-consistent parameter). -/
theorem finiteTempCasimirEnergy_perpCorr {L a σ₁ σ₂ ξ : ℝ} {M : ℝ → ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hL : L ≠ 0) (hσ₂ : σ₂ < 1) (hM : ∫ u in (0 : ℝ)..1, M u < 1 / a ^ 2) (hξ : 0 < ξ) :
    (-1 / 2 : ℝ) *
        deriv (fun ξ' ↦ finiteTempZetaDerivZero σ₁ (r1PerpCorr σ₂ M a) (r2Perp L) ξ') ξ =
      finiteTempCasimirEnergy σ₁ (r1PerpCorr σ₂ M a) (r2Perp L) ξ :=
  finiteTempCasimirEnergy_eq_neg_half_deriv hσ₁ (r1PerpCorr_pos hσ₂ hM) (r2Perp_pos hL) hξ

/-- Perpendicular Casimir energy specialization (paper's `(1 - σ₂)^2` parameter). -/
theorem finiteTempCasimirEnergy_perpPaper {L a σ₁ σ₂ ξ : ℝ} {M : ℝ → ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hL : L ≠ 0) (hσ₂ : σ₂ < 1) (hM : ∫ u in (0 : ℝ)..1, M u < (1 - σ₂) / a ^ 2) (hξ : 0 < ξ) :
    (-1 / 2 : ℝ) *
        deriv (fun ξ' ↦ finiteTempZetaDerivZero σ₁ (r1PerpPaper σ₂ M a) (r2Perp L) ξ') ξ =
      finiteTempCasimirEnergy σ₁ (r1PerpPaper σ₂ M a) (r2Perp L) ξ :=
  finiteTempCasimirEnergy_eq_neg_half_deriv hσ₁ (r1PerpPaper_pos hσ₂ hM) (r2Perp_pos hL) hξ

/-- Concrete Figs. 2--3 physical witness (`σ₁ = 0.02`, `σ₂ = 0.03`, `T = 100`, `a = 1`, `L = 10`):
verifies `(-1 / 2) ∂_ξ ζ'_O(0) = E_C`, strict thermal positivity, strict temperature increase
from `T = 10` to `T = 100`, and Erratum #4's nonzero Eq. (4.8) discrepancy at `s = 2`. -/
theorem finiteTempCasimir_fig23_witness :
    let σ₁ : ℝ := 1 / 50
    let σ₂ : ℝ := 3 / 100
    let a : ℝ := 1
    let L : ℝ := 10
    let M : ℝ → ℝ := fun _ ↦ 0
    let r₁ := r1Par M a
    let r₂ := r2ParCorr L σ₂
    let ξ : ℝ := 1 / 100
    (-1 / 2 : ℝ) * deriv (fun ξ' ↦ finiteTempZetaDerivZero σ₁ r₁ r₂ ξ') ξ =
      finiteTempCasimirEnergy σ₁ r₁ r₂ ξ ∧
    zeroTempCasimirEnergy σ₁ r₁ r₂ < finiteTempCasimirEnergy σ₁ r₁ r₂ ξ ∧
    finiteTempCasimirEnergy σ₁ r₁ r₂ (10 : ℝ)⁻¹ <
      finiteTempCasimirEnergy σ₁ r₁ r₂ (100 : ℝ)⁻¹ ∧
    finiteTempZetaZeroPart σ₁ r₁ r₂ ξ 2 ≠ finiteTempZetaZeroPartPaper σ₁ r₁ r₂ ξ 2 := by
  intro σ₁ σ₂ a L M r₁ r₂ ξ
  have hσ₁ : 0 < 1 + σ₁ := by norm_num [σ₁]
  have hr₁ : 0 < r₁ := r1Par_pos (by simp [M, a])
  have hr₂ : 0 < r₂ := r2ParCorr_pos (by norm_num [L]) (by norm_num [σ₂])
  have hξ : 0 < ξ := by norm_num [ξ]
  exact ⟨finiteTempCasimirEnergy_eq_neg_half_deriv hσ₁ hr₁ hr₂ hξ,
    zeroTempCasimirEnergy_lt_finiteTempCasimirEnergy hσ₁ hr₁ hr₂ hξ,
    finiteTempCasimirEnergy_strictMono_temp hσ₁ hr₁ hr₂ (by norm_num) (by norm_num),
    finiteTempZetaZeroPart_ne_paper (by norm_num [σ₁]) hσ₁ hr₁ hr₂ hξ⟩

end EffectiveActionAndCasimirEnergy

end Papers.arxiv_2404_13187

end
