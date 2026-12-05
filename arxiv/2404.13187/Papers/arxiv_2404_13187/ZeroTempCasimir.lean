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

public import PaperLib.NumberTheory.LFunctions.RectangularEpsteinZeta
public import Papers.arxiv_2404_13187.SpectrumAndPerturbation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Zero-Temperature Casimir Energy and Infinite-Length Energy Density

Formalization of Section 3, Eqs. (3.1)--(3.9) of Droguett and Bórquez, *"Casimir effect of a
rough membrane in an Aether-like Lorentz-violating scenario"*.

We formalize:
1. Positivity and algebraic simplifications of the spectral parameters `r₁` and `r₂` reused from
   `Papers.arxiv_2404_13187.SpectrumAndPerturbation` under physical bounds (`0 < a`, `0 < L`,
   `σ₂ < 1`, `∫ M < 1 / a^2`).
2. The spatial spectral zeta function `spatialSpectralZetaSeries` (convergent region
   `1 < s.re`) and its analytic continuation `spatialSpectralZeta` via
   `NumberTheory.rectEpsteinQuadrantZeta` and `NumberTheory.rectEpsteinQuadrantZetaCont`,
   including exact equality with the Dirichlet series over `totalEigenPar*` and `totalEigenPerp*`,
   the Mellin integral representation (Eq. (3.3)), and the Poisson-summation integrand
   (Eq. (3.6)).
3. The regularized zero-temperature Casimir energy `zeroTempCasimirEnergy` at `s = -1/2` and its
   exact closed form (Eq. (3.7)) via `NumberTheory.rectEpsteinQuadrantZetaCont_neg_half_re`.
4. The infinite-length limit `tendsto_zeroTempCasimirEnergy_div_length` as `L → ∞` (using an
   AM--GM comparison against the convergent `p = 3/2` series), yielding the parallel and
   perpendicular energy densities `casimirEnergyDensityParPaper`, `casimirEnergyDensityParCorr`,
   `casimirEnergyDensityPerpPaper`, `casimirEnergyDensityPerpCorr` (Eqs. (3.8)--(3.9)) and a
   concrete physical witness.

## Main declarations

- `r1Par_pos`, `r2ParPaper_pos`, `r2ParCorr_pos`, `r1PerpPaper_pos`, `r1PerpCorr_pos`,
  `r2Perp_pos`
- `spatialSpectralZetaSeries`, `spatialSpectralZeta`, `spatialSpectralZeta_eq_series`,
  `spatialSpectralZeta_eq_mellin`, `spatialSpectralZeta_poisson_integrand`
- `zeroTempCasimirEnergy`, `zeroTempCasimirEnergy_eq`
- `tendsto_zeroTempCasimirEnergy_div_length`
- `casimirEnergyDensityParPaper`, `casimirEnergyDensityParCorr`,
  `casimirEnergyDensityPerpPaper`, `casimirEnergyDensityPerpCorr`
- `tendsto_casimirEnergyDensityParPaper`, `tendsto_casimirEnergyDensityParCorr`,
  `tendsto_casimirEnergyDensityPerpPaper`, `tendsto_casimirEnergyDensityPerpCorr`
- `casimirEnergyDensityParPaper_ne_corr`, `casimirEnergyDensityPerpPaper_ne_corr`,
  `zeroTempCasimir_nonvacuity_witness`

## Source correspondence

- `main.tex` (Section 3, Eqs. (3.1)--(3.9)):
  - Eqs. (3.1)--(3.2): `spatialSpectralZetaSeries`,
    `spatialSpectralZeta_eq_series_parPaper`, `spatialSpectralZeta_eq_series_perpPaper`
  - Eq. (3.3): `spatialSpectralZeta_eq_mellin`
  - Eqs. (3.4)--(3.5): `r1Par_pos`, `r2ParPaper_pos`,
    `r1PerpPaper_pos`, `r2Perp_pos`, `r2ParCorr_pos`, `r1PerpCorr_pos`
  - Eq. (3.6): `spatialSpectralZeta_poisson_integrand`
  - Eq. (3.7): `zeroTempCasimirEnergy`, `zeroTempCasimirEnergy_eq`
  - Eqs. (3.8)--(3.9): `tendsto_zeroTempCasimirEnergy_div_length`,
    `casimirEnergyDensityParPaper`, `casimirEnergyDensityParCorr`,
    `casimirEnergyDensityPerpPaper`, `casimirEnergyDensityPerpCorr`

## Formalization Notes

1. Propagation of Erratum #1 (`(1 - σ₂)^2` vs. `(1 - σ₂)` from Section 2 Eq. (2.13)): using
   `r2ParPaper` and `r1PerpPaper` yields `(1 - σ₂)⁻¹` in `casimirEnergyDensityParPaper` and
   `(1 - σ₂)^2 / a^2 - (1 - σ₂) M_inf` in `casimirEnergyDensityPerpPaper`, whereas the
   operator-consistent parameters `r2ParCorr` and `r1PerpCorr` yield `(1 - σ₂)^(-1/2)` in
   `casimirEnergyDensityParCorr` and `(1 - σ₂) (1/a^2 - M_inf)` in
   `casimirEnergyDensityPerpCorr` (`casimirEnergyDensityParPaper_ne_corr`,
   `casimirEnergyDensityPerpPaper_ne_corr`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_13187

open scoped Topology

section SpectralParameters

/-- Positivity of `r1Par M a` when `∫ M < 1 / a^2`. -/
theorem r1Par_pos {M : ℝ → ℝ} {a : ℝ} (hM : ∫ u in (0 : ℝ)..1, M u < 1 / a ^ 2) :
    0 < r1Par M a := by
  rw [r1Par_apply]
  refine mul_pos (pow_pos Real.pi_pos 2) ?_
  simp only [roughPerturbPar_apply]
  exact sub_pos.mpr hM

/-- Positivity of `r2ParPaper L σ₂` when `σ₂ ≠ 1` and `L ≠ 0`. -/
theorem r2ParPaper_pos {L σ₂ : ℝ} (hL : L ≠ 0) (hσ₂ : σ₂ ≠ 1) :
    0 < r2ParPaper L σ₂ := by
  rw [r2ParPaper_apply]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hσ₂.symm))
    (sq_pos_of_ne_zero (div_ne_zero Real.pi_ne_zero hL))

/-- Positivity of `r2ParCorr L σ₂` when `σ₂ < 1` and `L ≠ 0`. -/
theorem r2ParCorr_pos {L σ₂ : ℝ} (hL : L ≠ 0) (hσ₂ : σ₂ < 1) :
    0 < r2ParCorr L σ₂ := by
  rw [r2ParCorr_apply]
  exact mul_pos (sub_pos.mpr hσ₂) (sq_pos_of_ne_zero (div_ne_zero Real.pi_ne_zero hL))

/-- Factoring `(1 - σ₂)` out of the integral in `r1PerpPaper σ₂ M a`. -/
theorem r1PerpPaper_eq (σ₂ : ℝ) (M : ℝ → ℝ) (a : ℝ) :
    r1PerpPaper σ₂ M a =
      Real.pi ^ 2 * ((1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * ∫ u in (0 : ℝ)..1, M u) := by
  rw [r1PerpPaper_apply]
  have heq : (fun u ↦ roughPerturbPerp σ₂ M u) = fun u ↦ (1 - σ₂) * M u := by
    ext u; exact roughPerturbPerp_apply σ₂ M u
  rw [heq, intervalIntegral.integral_const_mul]

/-- Factoring `(1 - σ₂)` out of the integral in `r1PerpCorr σ₂ M a`. -/
theorem r1PerpCorr_eq (σ₂ : ℝ) (M : ℝ → ℝ) (a : ℝ) :
    r1PerpCorr σ₂ M a =
      Real.pi ^ 2 * ((1 - σ₂) / a ^ 2 - (1 - σ₂) * ∫ u in (0 : ℝ)..1, M u) := by
  rw [r1PerpCorr_apply]
  have heq : (fun u ↦ roughPerturbPerp σ₂ M u) = fun u ↦ (1 - σ₂) * M u := by
    ext u; exact roughPerturbPerp_apply σ₂ M u
  rw [heq, intervalIntegral.integral_const_mul]

/-- Positivity of `r1PerpPaper σ₂ M a` when `σ₂ < 1` and `∫ M < (1 - σ₂) / a^2`. -/
theorem r1PerpPaper_pos {σ₂ : ℝ} {M : ℝ → ℝ} {a : ℝ} (hσ₂ : σ₂ < 1)
    (hM : ∫ u in (0 : ℝ)..1, M u < (1 - σ₂) / a ^ 2) :
    0 < r1PerpPaper σ₂ M a := by
  rw [r1PerpPaper_eq]
  have hfac : (1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * ∫ u in (0 : ℝ)..1, M u =
      (1 - σ₂) * ((1 - σ₂) / a ^ 2 - ∫ u in (0 : ℝ)..1, M u) := by ring
  rw [hfac]
  exact mul_pos (pow_pos Real.pi_pos 2) (mul_pos (sub_pos.mpr hσ₂) (sub_pos.mpr hM))

/-- Positivity of `r1PerpCorr σ₂ M a` when `σ₂ < 1` and `∫ M < 1 / a^2`. -/
theorem r1PerpCorr_pos {σ₂ : ℝ} {M : ℝ → ℝ} {a : ℝ} (hσ₂ : σ₂ < 1)
    (hM : ∫ u in (0 : ℝ)..1, M u < 1 / a ^ 2) :
    0 < r1PerpCorr σ₂ M a := by
  rw [r1PerpCorr_eq]
  have hfac : (1 - σ₂) / a ^ 2 - (1 - σ₂) * ∫ u in (0 : ℝ)..1, M u =
      (1 - σ₂) * (1 / a ^ 2 - ∫ u in (0 : ℝ)..1, M u) := by ring
  rw [hfac]
  exact mul_pos (pow_pos Real.pi_pos 2) (mul_pos (sub_pos.mpr hσ₂) (sub_pos.mpr hM))

/-- Positivity of `r2Perp L` when `L ≠ 0`. -/
theorem r2Perp_pos {L : ℝ} (hL : L ≠ 0) : 0 < r2Perp L := by
  rw [r2Perp_apply]
  exact sq_pos_of_ne_zero (div_ne_zero Real.pi_ne_zero hL)

end SpectralParameters

section SpectralZeta

/-- Convergent spatial spectral zeta series `(1 + σ₁)^s Z^+_{r₁, r₂}(s)` (`Re(s) > 1`). -/
def spatialSpectralZetaSeries (σ₁ r₁ r₂ : ℝ) (s : ℂ) : ℂ :=
  ((1 + σ₁ : ℝ) : ℂ) ^ s * NumberTheory.rectEpsteinQuadrantZeta r₁ r₂ s
theorem spatialSpectralZetaSeries_def (σ₁ r₁ r₂ : ℝ) (s : ℂ) :
    spatialSpectralZetaSeries σ₁ r₁ r₂ s =
      ((1 + σ₁ : ℝ) : ℂ) ^ s * NumberTheory.rectEpsteinQuadrantZeta r₁ r₂ s := by rfl
@[simp, grind =] theorem spatialSpectralZetaSeries_apply (σ₁ r₁ r₂ : ℝ) (s : ℂ) :
    spatialSpectralZetaSeries σ₁ r₁ r₂ s =
      ((1 + σ₁ : ℝ) : ℂ) ^ s * NumberTheory.rectEpsteinQuadrantZeta r₁ r₂ s := by rfl

/-- Analytically continued spatial spectral zeta function `(1 + σ₁)^s Z^{+,cont}_{r₁, r₂}(s)`
(Eqs. (3.1)--(3.3)). -/
def spatialSpectralZeta (σ₁ r₁ r₂ : ℝ) (s : ℂ) : ℂ :=
  ((1 + σ₁ : ℝ) : ℂ) ^ s * NumberTheory.rectEpsteinQuadrantZetaCont r₁ r₂ s
theorem spatialSpectralZeta_def (σ₁ r₁ r₂ : ℝ) (s : ℂ) :
    spatialSpectralZeta σ₁ r₁ r₂ s =
      ((1 + σ₁ : ℝ) : ℂ) ^ s * NumberTheory.rectEpsteinQuadrantZetaCont r₁ r₂ s := by rfl
@[simp, grind =] theorem spatialSpectralZeta_apply (σ₁ r₁ r₂ : ℝ) (s : ℂ) :
    spatialSpectralZeta σ₁ r₁ r₂ s =
      ((1 + σ₁ : ℝ) : ℂ) ^ s * NumberTheory.rectEpsteinQuadrantZetaCont r₁ r₂ s := by rfl

/-- On `1 < s.re` with `0 < r₁, 0 < r₂`, `spatialSpectralZeta` coincides with
`spatialSpectralZetaSeries`. -/
theorem spatialSpectralZeta_eq_spatialSpectralZetaSeries {σ₁ r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {s : ℂ} (hs : 1 < s.re) :
    spatialSpectralZeta σ₁ r₁ r₂ s = spatialSpectralZetaSeries σ₁ r₁ r₂ s := by
  rw [spatialSpectralZeta_apply, spatialSpectralZetaSeries_apply,
    NumberTheory.rectEpsteinQuadrantZetaCont_eq_of_one_lt_re hr₁ hr₂ hs]

/-- General Dirichlet series expansion of `spatialSpectralZeta` for `0 < 1 + σ₁`, `0 < r₁`,
`0 < r₂`, and `1 < s.re`. -/
theorem spatialSpectralZeta_eq_series {σ₁ r₁ r₂ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {s : ℂ} (hs : 1 < s.re) :
    spatialSpectralZeta σ₁ r₁ r₂ s =
      ∑' p : ℕ × ℕ,
        (((r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) /
          (1 + σ₁) : ℝ) : ℂ) ^ (-s) := by
  rw [spatialSpectralZeta_eq_spatialSpectralZetaSeries hr₁ hr₂ hs,
    spatialSpectralZetaSeries_apply, NumberTheory.rectEpsteinQuadrantZeta_apply, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hσ_cpow : ((1 + σ₁ : ℝ) : ℂ) ^ s = (((1 + σ₁)⁻¹ : ℝ) : ℂ) ^ (-s) := by
    have hinv_arg : (((1 + σ₁ : ℝ) : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hσ₁.le]
      exact Real.pi_ne_zero.symm
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ hinv_arg, Complex.cpow_neg, inv_inv]
  have hq : 0 ≤ r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [hσ_cpow, ← Complex.mul_cpow_ofReal_nonneg (inv_pos.mpr hσ₁).le hq]
  congr 2
  push_cast
  ring

/-- Series match with Eq. (3.1) (`\label{ZetaP//}`, paper `(1 - σ₂)^2` version). -/
theorem spatialSpectralZeta_eq_series_parPaper {L a σ₁ σ₂ : ℝ} {M : ℝ → ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r1Par M a) (hr₂ : 0 < r2ParPaper L σ₂)
    {s : ℂ} (hs : 1 < s.re) :
    spatialSpectralZeta σ₁ (r1Par M a) (r2ParPaper L σ₂) s =
      ∑' p : ℕ × ℕ, ((totalEigenParPaper L a σ₁ σ₂ M (p.1 + 1) (p.2 + 1) : ℝ) : ℂ) ^ (-s) := by
  rw [spatialSpectralZeta_eq_series hσ₁ hr₁ hr₂ hs]
  refine tsum_congr fun p ↦ ?_
  rw [totalEigenParPaper_eq_r1_r2]

/-- Series match with operator-consistent parallel eigenvalues (`(1 - σ₂)` version). -/
theorem spatialSpectralZeta_eq_series_parCorr {L a σ₁ σ₂ : ℝ} {M : ℝ → ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r1Par M a) (hr₂ : 0 < r2ParCorr L σ₂)
    {s : ℂ} (hs : 1 < s.re) :
    spatialSpectralZeta σ₁ (r1Par M a) (r2ParCorr L σ₂) s =
      ∑' p : ℕ × ℕ, ((totalEigenParCorr L a σ₁ σ₂ M (p.1 + 1) (p.2 + 1) : ℝ) : ℂ) ^ (-s) := by
  rw [spatialSpectralZeta_eq_series hσ₁ hr₁ hr₂ hs]
  refine tsum_congr fun p ↦ ?_
  rw [totalEigenParCorr_eq_r1_r2]

/-- Series match with Eq. (3.2) (`\label{ZetaPperp}`, paper `(1 - σ₂)^2` version). -/
theorem spatialSpectralZeta_eq_series_perpPaper {L a σ₁ σ₂ : ℝ} {M : ℝ → ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r1PerpPaper σ₂ M a) (hr₂ : 0 < r2Perp L)
    {s : ℂ} (hs : 1 < s.re) :
    spatialSpectralZeta σ₁ (r1PerpPaper σ₂ M a) (r2Perp L) s =
      ∑' p : ℕ × ℕ, ((totalEigenPerpPaper L a σ₁ σ₂ M (p.1 + 1) (p.2 + 1) : ℝ) : ℂ) ^ (-s) := by
  rw [spatialSpectralZeta_eq_series hσ₁ hr₁ hr₂ hs]
  refine tsum_congr fun p ↦ ?_
  rw [totalEigenPerpPaper_eq_r1_r2]

/-- Series match with operator-consistent perpendicular eigenvalues (`(1 - σ₂)` version). -/
theorem spatialSpectralZeta_eq_series_perpCorr {L a σ₁ σ₂ : ℝ} {M : ℝ → ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hr₁ : 0 < r1PerpCorr σ₂ M a) (hr₂ : 0 < r2Perp L)
    {s : ℂ} (hs : 1 < s.re) :
    spatialSpectralZeta σ₁ (r1PerpCorr σ₂ M a) (r2Perp L) s =
      ∑' p : ℕ × ℕ, ((totalEigenPerpCorr L a σ₁ σ₂ M (p.1 + 1) (p.2 + 1) : ℝ) : ℂ) ^ (-s) := by
  rw [spatialSpectralZeta_eq_series hσ₁ hr₁ hr₂ hs]
  refine tsum_congr fun p ↦ ?_
  rw [totalEigenPerpCorr_eq_r1_r2]

/-- Mellin integral representation of `spatialSpectralZeta` (Eq. (3.3)). -/
theorem spatialSpectralZeta_eq_mellin {σ₁ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {s : ℂ} (hs : 1 < s.re) :
    spatialSpectralZeta σ₁ r₁ r₂ s =
      ((1 + σ₁ : ℝ) : ℂ) ^ s / Complex.Gamma s *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) *
            ((NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t : ℝ) : ℂ) := by
  rw [spatialSpectralZeta_apply,
    NumberTheory.rectEpsteinQuadrantZetaCont_eq_of_one_lt_re hr₁ hr₂ hs,
    NumberTheory.rectEpsteinQuadrantZeta_eq_mellin hr₁ hr₂ hs, div_eq_mul_inv]
  ring

/-- Poisson-summation integrand expansion for the Mellin representation (Eq. (3.6)). -/
theorem spatialSpectralZeta_poisson_integrand {σ₁ r₁ r₂ t : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ht : 0 < t) (s : ℂ) :
    ((1 + σ₁ : ℝ) : ℂ) ^ s / Complex.Gamma s *
        ((t : ℂ) ^ (s - 1) *
          ((NumberTheory.rectThetaTail r₁ t * NumberTheory.rectThetaTail r₂ t : ℝ) : ℂ)) =
      ((1 + σ₁ : ℝ) : ℂ) ^ s / (4 * Complex.Gamma s) *
        ((t : ℂ) ^ (s - 1) +
          (Real.pi / Real.sqrt (r₁ * r₂) : ℂ) * (t : ℂ) ^ (s - 2) *
            ((1 + 2 * NumberTheory.rectThetaTail (Real.pi ^ 2 / r₁) t⁻¹ +
              2 * NumberTheory.rectThetaTail (Real.pi ^ 2 / r₂) t⁻¹ +
              4 * NumberTheory.rectThetaTail (Real.pi ^ 2 / r₁) t⁻¹ *
                NumberTheory.rectThetaTail (Real.pi ^ 2 / r₂) t⁻¹ : ℝ) : ℂ) -
          (Real.sqrt Real.pi : ℂ) * (t : ℂ) ^ (s - 3 / 2) *
            ((1 / Real.sqrt r₁ + 1 / Real.sqrt r₂ +
              2 / Real.sqrt r₁ * NumberTheory.rectThetaTail (Real.pi ^ 2 / r₁) t⁻¹ +
              2 / Real.sqrt r₂ *
                NumberTheory.rectThetaTail (Real.pi ^ 2 / r₂) t⁻¹ : ℝ) : ℂ)) := by
  rw [NumberTheory.rectThetaTail_mul_eq_poisson hr₁ hr₂ ht]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs2 : (t : ℂ) ^ (s - 2) * (t : ℂ) = (t : ℂ) ^ (s - 1) := by
    calc (t : ℂ) ^ (s - 2) * (t : ℂ)
        = (t : ℂ) ^ (s - 2) * (t : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = (t : ℂ) ^ ((s - 2) + 1) := (Complex.cpow_add _ _ ht0).symm
      _ = (t : ℂ) ^ (s - 1) := by congr 1; ring
  have hsqrt_t : ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]; norm_num
  have hs32 : (t : ℂ) ^ (s - 3 / 2) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) ^ (s - 1) := by
    rw [hsqrt_t, ← Complex.cpow_add _ _ ht0]; congr 1; ring
  push_cast
  have hrhs_t1 : (Real.pi / (Real.sqrt (r₁ * r₂) : ℂ)) * (t : ℂ) ^ (s - 2) =
      (Real.pi / (Real.sqrt (r₁ * r₂) : ℂ)) * ((t : ℂ) ^ (s - 1) * (t : ℂ)⁻¹) := by
    rw [← hs2, mul_assoc ((t : ℂ) ^ (s - 2)), mul_inv_cancel₀ ht0, mul_one]
  have hsqrt_t_ne : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hrhs_t2 : (t : ℂ) ^ (s - 3 / 2) = (t : ℂ) ^ (s - 1) * ((Real.sqrt t : ℝ) : ℂ)⁻¹ := by
    rw [← hs32, mul_assoc, mul_inv_cancel₀ hsqrt_t_ne, mul_one]
  rw [hrhs_t1, hrhs_t2]
  ring

end SpectralZeta

section CasimirEnergy

/-- Zero-temperature Casimir energy `E_C = (1/2) Re(ζ_P(-1/2))` (Eq. (3.7)). -/
def zeroTempCasimirEnergy (σ₁ r₁ r₂ : ℝ) : ℝ :=
  (spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2 : ℂ)).re / 2
theorem zeroTempCasimirEnergy_def (σ₁ r₁ r₂ : ℝ) :
    zeroTempCasimirEnergy σ₁ r₁ r₂ =
      (spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2 : ℂ)).re / 2 := by rfl
@[simp, grind =] theorem zeroTempCasimirEnergy_apply (σ₁ r₁ r₂ : ℝ) :
    zeroTempCasimirEnergy σ₁ r₁ r₂ =
      (spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2 : ℂ)).re / 2 := by rfl

/-- Closed-form regularized zero-temperature Casimir energy (Eq. (3.7)). -/
theorem zeroTempCasimirEnergy_eq {σ₁ r₁ r₂ : ℝ} (hσ₁ : 0 < 1 + σ₁)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    zeroTempCasimirEnergy σ₁ r₁ r₂ =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / (8 * Real.pi ^ 2)) *
        ((1 / 2 : ℝ) * (riemannZeta 3).re * (r₁ / Real.sqrt r₂ + r₂ / Real.sqrt r₁) +
          r₁ * r₂ * ∑' p : ℕ × ℕ,
            (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ) -
          (riemannZeta 2).re * (Real.sqrt r₁ + Real.sqrt r₂)) := by
  have hcpow : ((1 + σ₁ : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = (((1 + σ₁) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.ofReal_cpow hσ₁.le]
  rw [zeroTempCasimirEnergy_apply, spatialSpectralZeta_apply, hcpow, Complex.re_ofReal_mul,
    NumberTheory.rectEpsteinQuadrantZetaCont_neg_half_re hr₁ hr₂]
  ring

/-- Real part `(riemannZeta 2).re = π^2 / 6`. -/
theorem riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two]
  norm_cast

end CasimirEnergy

section InfiniteLengthDensity

private lemma tendsto_rpow_neg_three_halves_atTop :
    Filter.Tendsto (fun L : ℝ ↦ L ^ (-3 / 2 : ℝ)) Filter.atTop (𝓝 0) := by
  simpa [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num] using
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)

private lemma summable_prod_neg_three_halves :
    Summable (fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * ((p.2 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) := by
  have h1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) := by
    have hp := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    rw [← summable_nat_add_iff 1] at hp
    refine hp.congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity)]
  exact h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)

private lemma quadrant_amgm_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ (-3 / 2 : ℝ) ≤ (2 * Real.sqrt a * Real.sqrt b) ^ (-3 / 2 : ℝ) := by
  have h2ab : 2 * Real.sqrt a * Real.sqrt b ≤ a + b := by
    have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h2ab (by norm_num)

private lemma lattice_sum_div_length_tendsto_zero {c₂ r₁_inf : ℝ} (hc₂ : 0 < c₂)
    (hr₁_inf : 0 < r₁_inf) {r₁ : ℝ → ℝ} (hr₁ : Filter.Tendsto r₁ Filter.atTop (𝓝 r₁_inf)) :
    Filter.Tendsto (fun L : ℝ ↦
      (r₁ L * (c₂ / L ^ 2) / L) * ∑' p : ℕ × ℕ,
        ((c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
          r₁ L * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ))
      Filter.atTop (𝓝 0) := by
  set S : ℝ := ∑' p : ℕ × ℕ,
    ((p.1 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * ((p.2 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)
  let upper : ℝ → ℝ := fun L ↦
    2 ^ (-3 / 2 : ℝ) * c₂ ^ (1 / 4 : ℝ) * (r₁ L) ^ (1 / 4 : ℝ) * L ^ (-3 / 2 : ℝ) * S
  have hupper_tendsto : Filter.Tendsto upper Filter.atTop (𝓝 0) := by
    have hr_pow : Filter.Tendsto (fun L ↦ (r₁ L) ^ (1 / 4 : ℝ)) Filter.atTop
        (𝓝 (r₁_inf ^ (1 / 4 : ℝ))) :=
      (Real.continuousAt_rpow_const r₁_inf (1 / 4 : ℝ) (Or.inl hr₁_inf.ne')).tendsto.comp hr₁
    have hlim :=
      (((tendsto_const_nhds (x := 2 ^ (-3 / 2 : ℝ) * c₂ ^ (1 / 4 : ℝ))).mul hr_pow).mul
        tendsto_rpow_neg_three_halves_atTop).mul (tendsto_const_nhds (x := S))
    simpa [upper, mul_assoc] using hlim
  have hev : ∀ᶠ L in Filter.atTop, 1 ≤ L ∧ 0 < r₁ L :=
    (Filter.eventually_ge_atTop (1 : ℝ)).and (hr₁.eventually (Ioi_mem_nhds hr₁_inf))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [hev] with L ⟨hL1, hrL⟩
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  · filter_upwards [hev] with L ⟨hL1, hrL⟩
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    let C : ℝ := (2 * Real.sqrt (c₂ / L ^ 2) * Real.sqrt (r₁ L)) ^ (-3 / 2 : ℝ)
    have hterm : ∀ p : ℕ × ℕ,
        ((c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ L * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^
            (-3 / 2 : ℝ) ≤
          C * (((p.1 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * ((p.2 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) :=
      fun p ↦ by
        have h1 : 0 < (c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have h2 : 0 < r₁ L * ((p.2 + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hle := quadrant_amgm_bound h1 h2
        have hsqrt1 : Real.sqrt ((c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ) ^ 2) =
            Real.sqrt (c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        have hsqrt2 : Real.sqrt (r₁ L * ((p.2 + 1 : ℕ) : ℝ) ^ 2) =
            Real.sqrt (r₁ L) * ((p.2 + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_mul hrL.le, Real.sqrt_sq (by positivity)]
        rw [hsqrt1, hsqrt2] at hle
        have hfac : 2 * (Real.sqrt (c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ)) *
              (Real.sqrt (r₁ L) * ((p.2 + 1 : ℕ) : ℝ)) =
            (2 * Real.sqrt (c₂ / L ^ 2) * Real.sqrt (r₁ L)) *
              (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) := by ring
        rw [hfac, Real.mul_rpow (by positivity) (by positivity)] at hle
        rw [show (((p.1 + 1 : ℕ) : ℝ) * ((p.2 + 1 : ℕ) : ℝ)) ^ (-3 / 2 : ℝ) =
          ((p.1 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * ((p.2 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) from
          Real.mul_rpow (by positivity) (by positivity)] at hle
        exact hle
    have hs_lhs : Summable (fun p : ℕ × ℕ ↦
        ((c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
          r₁ L * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm
        (summable_prod_neg_three_halves.mul_left C)
    have htsum_le : ∑' p : ℕ × ℕ,
          ((c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
            r₁ L * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ) ≤ C * S := by
      calc ∑' p : ℕ × ℕ, _ ≤ ∑' p : ℕ × ℕ,
            C * (((p.1 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) * ((p.2 + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) :=
          hs_lhs.tsum_le_tsum hterm (summable_prod_neg_three_halves.mul_left C)
        _ = C * S := tsum_mul_left
    have hC_alg : (r₁ L * (c₂ / L ^ 2) / L) * C =
        2 ^ (-3 / 2 : ℝ) * c₂ ^ (1 / 4 : ℝ) * (r₁ L) ^ (1 / 4 : ℝ) * L ^ (-3 / 2 : ℝ) := by
      have hsc : Real.sqrt (c₂ / L ^ 2) = c₂ ^ (1 / 2 : ℝ) * L ^ (-1 : ℝ) := by
        rw [Real.sqrt_div hc₂.le, Real.sqrt_sq hL.le, Real.sqrt_eq_rpow,
          Real.rpow_neg_one, div_eq_mul_inv]
      have hsr : Real.sqrt (r₁ L) = (r₁ L) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have hC_rw : C = 2 ^ (-3 / 2 : ℝ) * (c₂ ^ (1 / 2 : ℝ) * L ^ (-1 : ℝ)) ^ (-3 / 2 : ℝ) *
          ((r₁ L) ^ (1 / 2 : ℝ)) ^ (-3 / 2 : ℝ) := by
        dsimp [C]
        rw [hsc, hsr, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
      rw [hC_rw, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hc₂.le, ← Real.rpow_mul hL.le, ← Real.rpow_mul hrL.le]
      have hpre : r₁ L * (c₂ / L ^ 2) / L = r₁ L * c₂ * L ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
          show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
        field_simp [hL.ne']
      rw [hpre]
      calc (r₁ L * c₂ * L ^ (-3 : ℝ)) *
            (2 ^ (-3 / 2 : ℝ) * (c₂ ^ ((1 / 2 : ℝ) * (-3 / 2)) *
              L ^ ((-1 : ℝ) * (-3 / 2))) * (r₁ L) ^ ((1 / 2 : ℝ) * (-3 / 2))) =
          2 ^ (-3 / 2 : ℝ) * (c₂ ^ (1 : ℝ) * c₂ ^ (-3 / 4 : ℝ)) *
            ((r₁ L) ^ (1 : ℝ) * (r₁ L) ^ (-3 / 4 : ℝ)) *
            (L ^ (-3 : ℝ) * L ^ (3 / 2 : ℝ)) := by
            rw [Real.rpow_one, Real.rpow_one]; norm_num; ring
        _ = 2 ^ (-3 / 2 : ℝ) * c₂ ^ (1 / 4 : ℝ) * (r₁ L) ^ (1 / 4 : ℝ) * L ^ (-3 / 2 : ℝ) := by
            rw [← Real.rpow_add hc₂, ← Real.rpow_add hrL, ← Real.rpow_add hL]; norm_num
    calc (r₁ L * (c₂ / L ^ 2) / L) * ∑' p : ℕ × ℕ, _ ≤ (r₁ L * (c₂ / L ^ 2) / L) * (C * S) :=
          mul_le_mul_of_nonneg_left htsum_le (by positivity)
      _ = upper L := by dsimp [upper]; rw [← mul_assoc, hC_alg]

/-- General asymptotic limit `lim_{L → ∞} E_C(σ₁, r₁(L), c₂ / L^2) / L` for arbitrary
convergent transverse parameter `r₁ L → r₁_inf > 0`. -/
theorem tendsto_zeroTempCasimirEnergy_div_length {σ₁ c₂ r₁_inf : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hc₂ : 0 < c₂) (hr₁_inf : 0 < r₁_inf)
    {r₁ : ℝ → ℝ} (hr₁ : Filter.Tendsto r₁ Filter.atTop (𝓝 r₁_inf)) :
    Filter.Tendsto (fun L : ℝ ↦ zeroTempCasimirEnergy σ₁ (r₁ L) (c₂ / L ^ 2) / L)
      Filter.atTop
      (𝓝 (-((1 + σ₁) ^ (-1 / 2 : ℝ)) * (riemannZeta 3).re * r₁_inf /
        (16 * Real.pi ^ 2 * Real.sqrt c₂))) := by
  let term1 : ℝ → ℝ := fun L ↦ (1 / 2 : ℝ) * (riemannZeta 3).re * (r₁ L / Real.sqrt c₂)
  let term2 : ℝ → ℝ := fun L ↦
    (1 / 2 : ℝ) * (riemannZeta 3).re * (c₂ / (L ^ 3 * Real.sqrt (r₁ L)))
  let term3 : ℝ → ℝ := fun L ↦
    (r₁ L * (c₂ / L ^ 2) / L) * ∑' p : ℕ × ℕ,
      ((c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
        r₁ L * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ)
  let term4 : ℝ → ℝ := fun L ↦
    (riemannZeta 2).re * ((Real.sqrt (r₁ L) + Real.sqrt (c₂ / L ^ 2)) / L)
  have ht1 : Filter.Tendsto term1 Filter.atTop
      (𝓝 ((1 / 2 : ℝ) * (riemannZeta 3).re * (r₁_inf / Real.sqrt c₂))) :=
    tendsto_const_nhds.mul (hr₁.div_const _)
  have ht2 : Filter.Tendsto term2 Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun L : ℝ ↦ L ^ 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)
    have hden : Filter.Tendsto (fun L : ℝ ↦ L ^ 3 * Real.sqrt (r₁ L)) Filter.atTop Filter.atTop :=
      hpow.atTop_mul_pos (Real.sqrt_pos.mpr hr₁_inf) hr₁.sqrt
    simpa [term2] using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hden)
  have ht3 : Filter.Tendsto term3 Filter.atTop (𝓝 0) :=
    lattice_sum_div_length_tendsto_zero hc₂ hr₁_inf hr₁
  have ht4 : Filter.Tendsto term4 Filter.atTop (𝓝 0) := by
    have hc2_div : Filter.Tendsto (fun L : ℝ ↦ c₂ / L ^ 2) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hnum : Filter.Tendsto (fun L : ℝ ↦ Real.sqrt (r₁ L) + Real.sqrt (c₂ / L ^ 2))
        Filter.atTop (𝓝 (Real.sqrt r₁_inf + 0)) := by
      simpa [Real.sqrt_zero] using hr₁.sqrt.add hc2_div.sqrt
    simpa [term4] using tendsto_const_nhds.mul (hnum.div_atTop Filter.tendsto_id)
  have hcomb : Filter.Tendsto
      (fun L : ℝ ↦ -((1 + σ₁) ^ (-1 / 2 : ℝ) / (8 * Real.pi ^ 2)) *
        (term1 L + term2 L + term3 L - term4 L))
      Filter.atTop
      (𝓝 (-((1 + σ₁) ^ (-1 / 2 : ℝ) / (8 * Real.pi ^ 2)) *
        ((1 / 2 : ℝ) * (riemannZeta 3).re * (r₁_inf / Real.sqrt c₂) + 0 + 0 - 0))) :=
    tendsto_const_nhds.mul (((ht1.add ht2).add ht3).sub ht4)
  have hlim_eq : -((1 + σ₁) ^ (-1 / 2 : ℝ) / (8 * Real.pi ^ 2)) *
        ((1 / 2 : ℝ) * (riemannZeta 3).re * (r₁_inf / Real.sqrt c₂) + 0 + 0 - 0) =
      -((1 + σ₁) ^ (-1 / 2 : ℝ)) * (riemannZeta 3).re * r₁_inf /
        (16 * Real.pi ^ 2 * Real.sqrt c₂) := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [(Filter.eventually_ge_atTop (1 : ℝ)).and
    (hr₁.eventually (Ioi_mem_nhds hr₁_inf))] with L ⟨hL1, hrL⟩
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  rw [zeroTempCasimirEnergy_eq hσ₁ hrL (div_pos hc₂ (sq_pos_of_pos hL))]
  have hsqrt_c2 : L * Real.sqrt (c₂ / L ^ 2) = Real.sqrt c₂ := by
    rw [Real.sqrt_div hc₂.le, Real.sqrt_sq hL.le]
    field_simp [hL.ne']
  have h1 : (1 / 2 : ℝ) * (riemannZeta 3).re * (r₁ L / Real.sqrt (c₂ / L ^ 2)) / L = term1 L := by
    dsimp [term1]
    rw [← hsqrt_c2]
    ring
  have h2 : (1 / 2 : ℝ) * (riemannZeta 3).re *
      ((c₂ / L ^ 2) / Real.sqrt (r₁ L)) / L = term2 L := by
    dsimp [term2]
    ring
  have h4 : (riemannZeta 2).re * (Real.sqrt (r₁ L) + Real.sqrt (c₂ / L ^ 2)) / L = term4 L := by
    dsimp [term4]
    ring
  rw [show ∀ x y : ℝ, -x * y / L = -x * (y / L) by intros; ring]
  congr 1
  symm
  calc ((1 / 2 : ℝ) * (riemannZeta 3).re * (r₁ L / Real.sqrt (c₂ / L ^ 2) +
          (c₂ / L ^ 2) / Real.sqrt (r₁ L)) +
        r₁ L * (c₂ / L ^ 2) * ∑' p : ℕ × ℕ,
          ((c₂ / L ^ 2) * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
            r₁ L * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ) -
        (riemannZeta 2).re * (Real.sqrt (r₁ L) + Real.sqrt (c₂ / L ^ 2))) / L =
      ((1 / 2 : ℝ) * (riemannZeta 3).re * (r₁ L / Real.sqrt (c₂ / L ^ 2)) / L +
        (1 / 2 : ℝ) * (riemannZeta 3).re * ((c₂ / L ^ 2) / Real.sqrt (r₁ L)) / L) +
      term3 L -
      (riemannZeta 2).re * (Real.sqrt (r₁ L) + Real.sqrt (c₂ / L ^ 2)) / L := by
        dsimp [term3]; ring
    _ = term1 L + term2 L + term3 L - term4 L := by rw [h1, h2, h4]

/-- Paper's Eq. (3.8) parallel Casimir energy density (with `(1 - σ₂)` denominator). -/
def casimirEnergyDensityParPaper (σ₁ σ₂ a M_inf : ℝ) : ℝ :=
  -((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)) *
    (1 / a ^ 2 - M_inf)
theorem casimirEnergyDensityParPaper_def (σ₁ σ₂ a M_inf : ℝ) :
    casimirEnergyDensityParPaper σ₁ σ₂ a M_inf =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)) *
        (1 / a ^ 2 - M_inf) := by rfl
@[simp, grind =] theorem casimirEnergyDensityParPaper_apply (σ₁ σ₂ a M_inf : ℝ) :
    casimirEnergyDensityParPaper σ₁ σ₂ a M_inf =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)) *
        (1 / a ^ 2 - M_inf) := by rfl

/-- Operator-consistent parallel Casimir energy density (with `√(1 - σ₂)` denominator). -/
def casimirEnergyDensityParCorr (σ₁ σ₂ a M_inf : ℝ) : ℝ :=
  -((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)) *
    (1 / a ^ 2 - M_inf)
theorem casimirEnergyDensityParCorr_def (σ₁ σ₂ a M_inf : ℝ) :
    casimirEnergyDensityParCorr σ₁ σ₂ a M_inf =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)) *
        (1 / a ^ 2 - M_inf) := by rfl
@[simp, grind =] theorem casimirEnergyDensityParCorr_apply (σ₁ σ₂ a M_inf : ℝ) :
    casimirEnergyDensityParCorr σ₁ σ₂ a M_inf =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)) *
        (1 / a ^ 2 - M_inf) := by rfl

/-- Paper's Eq. (3.9) perpendicular Casimir energy density (with `(1 - σ₂)^2 / a^2`). -/
def casimirEnergyDensityPerpPaper (σ₁ σ₂ a M_inf : ℝ) : ℝ :=
  -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) *
    ((1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * M_inf)
theorem casimirEnergyDensityPerpPaper_def (σ₁ σ₂ a M_inf : ℝ) :
    casimirEnergyDensityPerpPaper σ₁ σ₂ a M_inf =
      -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) *
        ((1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * M_inf) := by rfl
@[simp, grind =] theorem casimirEnergyDensityPerpPaper_apply (σ₁ σ₂ a M_inf : ℝ) :
    casimirEnergyDensityPerpPaper σ₁ σ₂ a M_inf =
      -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) *
        ((1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * M_inf) := by rfl

/-- Operator-consistent perpendicular Casimir energy density (with `(1 - σ₂) / a^2`). -/
def casimirEnergyDensityPerpCorr (σ₁ σ₂ a M_inf : ℝ) : ℝ :=
  -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) *
    ((1 - σ₂) / a ^ 2 - (1 - σ₂) * M_inf)
theorem casimirEnergyDensityPerpCorr_def (σ₁ σ₂ a M_inf : ℝ) :
    casimirEnergyDensityPerpCorr σ₁ σ₂ a M_inf =
      -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) *
        ((1 - σ₂) / a ^ 2 - (1 - σ₂) * M_inf) := by rfl
@[simp, grind =] theorem casimirEnergyDensityPerpCorr_apply (σ₁ σ₂ a M_inf : ℝ) :
    casimirEnergyDensityPerpCorr σ₁ σ₂ a M_inf =
      -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) *
        ((1 - σ₂) / a ^ 2 - (1 - σ₂) * M_inf) := by rfl

/-- Infinite-length limit for `casimirEnergyDensityParPaper` (Eq. (3.8)). -/
theorem tendsto_casimirEnergyDensityParPaper {σ₁ σ₂ a M_inf : ℝ} {M : ℝ → ℝ → ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 1) (hMinf : M_inf < 1 / a ^ 2)
    (hM : Filter.Tendsto (fun L ↦ ∫ u in (0 : ℝ)..1, M L u) Filter.atTop (𝓝 M_inf)) :
    Filter.Tendsto
      (fun L ↦ zeroTempCasimirEnergy σ₁ (r1Par (M L) a) (r2ParPaper L σ₂) / L)
      Filter.atTop (𝓝 (casimirEnergyDensityParPaper σ₁ σ₂ a M_inf)) := by
  have hc₂ : 0 < (1 - σ₂) ^ 2 * Real.pi ^ 2 :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hσ₂)) (pow_pos Real.pi_pos 2)
  have hr₁_inf : 0 < Real.pi ^ 2 * (1 / a ^ 2 - M_inf) :=
    mul_pos (pow_pos Real.pi_pos 2) (sub_pos.mpr hMinf)
  have hr₁ : Filter.Tendsto (fun L ↦ r1Par (M L) a) Filter.atTop
      (𝓝 (Real.pi ^ 2 * (1 / a ^ 2 - M_inf))) := by
    have hsub : Filter.Tendsto (fun L ↦ 1 / a ^ 2 - ∫ u in (0 : ℝ)..1, M L u)
        Filter.atTop (𝓝 (1 / a ^ 2 - M_inf)) := tendsto_const_nhds.sub hM
    simpa [r1Par_apply, roughPerturbPar_apply] using tendsto_const_nhds.mul hsub
  have h := tendsto_zeroTempCasimirEnergy_div_length hσ₁ hc₂ hr₁_inf hr₁
  have hr2 : ∀ L : ℝ, r2ParPaper L σ₂ = ((1 - σ₂) ^ 2 * Real.pi ^ 2) / L ^ 2 := fun L ↦ by
    rw [r2ParPaper_apply]; ring
  have hsqrt : Real.sqrt ((1 - σ₂) ^ 2 * Real.pi ^ 2) = (1 - σ₂) * Real.pi := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_pos.mpr hσ₂).le,
      Real.sqrt_sq Real.pi_pos.le]
  have hlim : -((1 + σ₁) ^ (-1 / 2 : ℝ)) * (riemannZeta 3).re *
        (Real.pi ^ 2 * (1 / a ^ 2 - M_inf)) /
        (16 * Real.pi ^ 2 * Real.sqrt ((1 - σ₂) ^ 2 * Real.pi ^ 2)) =
      casimirEnergyDensityParPaper σ₁ σ₂ a M_inf := by
    rw [hsqrt, casimirEnergyDensityParPaper_apply]
    field_simp [Real.pi_ne_zero, (sub_pos.mpr hσ₂).ne']
  simpa only [hr2, hlim] using h

/-- Infinite-length limit for `casimirEnergyDensityParCorr` (operator-consistent Eq. (3.8)). -/
theorem tendsto_casimirEnergyDensityParCorr {σ₁ σ₂ a M_inf : ℝ} {M : ℝ → ℝ → ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 1) (hMinf : M_inf < 1 / a ^ 2)
    (hM : Filter.Tendsto (fun L ↦ ∫ u in (0 : ℝ)..1, M L u) Filter.atTop (𝓝 M_inf)) :
    Filter.Tendsto
      (fun L ↦ zeroTempCasimirEnergy σ₁ (r1Par (M L) a) (r2ParCorr L σ₂) / L)
      Filter.atTop (𝓝 (casimirEnergyDensityParCorr σ₁ σ₂ a M_inf)) := by
  have hc₂ : 0 < (1 - σ₂) * Real.pi ^ 2 :=
    mul_pos (sub_pos.mpr hσ₂) (pow_pos Real.pi_pos 2)
  have hr₁_inf : 0 < Real.pi ^ 2 * (1 / a ^ 2 - M_inf) :=
    mul_pos (pow_pos Real.pi_pos 2) (sub_pos.mpr hMinf)
  have hr₁ : Filter.Tendsto (fun L ↦ r1Par (M L) a) Filter.atTop
      (𝓝 (Real.pi ^ 2 * (1 / a ^ 2 - M_inf))) := by
    have hsub : Filter.Tendsto (fun L ↦ 1 / a ^ 2 - ∫ u in (0 : ℝ)..1, M L u)
        Filter.atTop (𝓝 (1 / a ^ 2 - M_inf)) := tendsto_const_nhds.sub hM
    simpa [r1Par_apply, roughPerturbPar_apply] using tendsto_const_nhds.mul hsub
  have h := tendsto_zeroTempCasimirEnergy_div_length hσ₁ hc₂ hr₁_inf hr₁
  have hr2 : ∀ L : ℝ, r2ParCorr L σ₂ = ((1 - σ₂) * Real.pi ^ 2) / L ^ 2 := fun L ↦ by
    rw [r2ParCorr_apply]; ring
  have hsqrt : Real.sqrt ((1 - σ₂) * Real.pi ^ 2) = Real.sqrt (1 - σ₂) * Real.pi := by
    rw [Real.sqrt_mul (sub_pos.mpr hσ₂).le, Real.sqrt_sq Real.pi_pos.le]
  have hlim : -((1 + σ₁) ^ (-1 / 2 : ℝ)) * (riemannZeta 3).re *
        (Real.pi ^ 2 * (1 / a ^ 2 - M_inf)) /
        (16 * Real.pi ^ 2 * Real.sqrt ((1 - σ₂) * Real.pi ^ 2)) =
      casimirEnergyDensityParCorr σ₁ σ₂ a M_inf := by
    rw [hsqrt, casimirEnergyDensityParCorr_apply]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (sub_pos.mpr hσ₂)).ne']
  simpa only [hr2, hlim] using h

/-- Infinite-length limit for `casimirEnergyDensityPerpPaper` (Eq. (3.9)). -/
theorem tendsto_casimirEnergyDensityPerpPaper {σ₁ σ₂ a M_inf : ℝ} {M : ℝ → ℝ → ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 1) (hMinf : M_inf < (1 - σ₂) / a ^ 2)
    (hM : Filter.Tendsto (fun L ↦ ∫ u in (0 : ℝ)..1, M L u) Filter.atTop (𝓝 M_inf)) :
    Filter.Tendsto
      (fun L ↦ zeroTempCasimirEnergy σ₁ (r1PerpPaper σ₂ (M L) a) (r2Perp L) / L)
      Filter.atTop (𝓝 (casimirEnergyDensityPerpPaper σ₁ σ₂ a M_inf)) := by
  have hc₂ : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have hr₁_inf : 0 < Real.pi ^ 2 * ((1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * M_inf) := by
    have hfac : (1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * M_inf =
        (1 - σ₂) * ((1 - σ₂) / a ^ 2 - M_inf) := by ring
    rw [hfac]
    exact mul_pos hc₂ (mul_pos (sub_pos.mpr hσ₂) (sub_pos.mpr hMinf))
  have hr₁ : Filter.Tendsto (fun L ↦ r1PerpPaper σ₂ (M L) a) Filter.atTop
      (𝓝 (Real.pi ^ 2 * ((1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * M_inf))) := by
    have hsub : Filter.Tendsto
        (fun L ↦ (1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * ∫ u in (0 : ℝ)..1, M L u)
        Filter.atTop (𝓝 ((1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * M_inf)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hM)
    simpa [r1PerpPaper_eq] using tendsto_const_nhds.mul hsub
  have h := tendsto_zeroTempCasimirEnergy_div_length hσ₁ hc₂ hr₁_inf hr₁
  have hr2 : ∀ L : ℝ, r2Perp L = Real.pi ^ 2 / L ^ 2 := fun L ↦ by rw [r2Perp_apply]; ring
  have hsqrt : Real.sqrt (Real.pi ^ 2) = Real.pi := Real.sqrt_sq Real.pi_pos.le
  have hlim : -((1 + σ₁) ^ (-1 / 2 : ℝ)) * (riemannZeta 3).re *
        (Real.pi ^ 2 * ((1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * M_inf)) /
        (16 * Real.pi ^ 2 * Real.sqrt (Real.pi ^ 2)) =
      casimirEnergyDensityPerpPaper σ₁ σ₂ a M_inf := by
    rw [hsqrt, casimirEnergyDensityPerpPaper_apply]
    field_simp [Real.pi_ne_zero]
  simpa only [hr2, hlim] using h

/-- Infinite-length limit for `casimirEnergyDensityPerpCorr` (operator-consistent Eq. (3.9)). -/
theorem tendsto_casimirEnergyDensityPerpCorr {σ₁ σ₂ a M_inf : ℝ} {M : ℝ → ℝ → ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 1) (hMinf : M_inf < 1 / a ^ 2)
    (hM : Filter.Tendsto (fun L ↦ ∫ u in (0 : ℝ)..1, M L u) Filter.atTop (𝓝 M_inf)) :
    Filter.Tendsto
      (fun L ↦ zeroTempCasimirEnergy σ₁ (r1PerpCorr σ₂ (M L) a) (r2Perp L) / L)
      Filter.atTop (𝓝 (casimirEnergyDensityPerpCorr σ₁ σ₂ a M_inf)) := by
  have hc₂ : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have hr₁_inf : 0 < Real.pi ^ 2 * ((1 - σ₂) / a ^ 2 - (1 - σ₂) * M_inf) := by
    have hfac : (1 - σ₂) / a ^ 2 - (1 - σ₂) * M_inf =
        (1 - σ₂) * (1 / a ^ 2 - M_inf) := by ring
    rw [hfac]
    exact mul_pos hc₂ (mul_pos (sub_pos.mpr hσ₂) (sub_pos.mpr hMinf))
  have hr₁ : Filter.Tendsto (fun L ↦ r1PerpCorr σ₂ (M L) a) Filter.atTop
      (𝓝 (Real.pi ^ 2 * ((1 - σ₂) / a ^ 2 - (1 - σ₂) * M_inf))) := by
    have hsub : Filter.Tendsto
        (fun L ↦ (1 - σ₂) / a ^ 2 - (1 - σ₂) * ∫ u in (0 : ℝ)..1, M L u)
        Filter.atTop (𝓝 ((1 - σ₂) / a ^ 2 - (1 - σ₂) * M_inf)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hM)
    simpa [r1PerpCorr_eq] using tendsto_const_nhds.mul hsub
  have h := tendsto_zeroTempCasimirEnergy_div_length hσ₁ hc₂ hr₁_inf hr₁
  have hr2 : ∀ L : ℝ, r2Perp L = Real.pi ^ 2 / L ^ 2 := fun L ↦ by rw [r2Perp_apply]; ring
  have hsqrt : Real.sqrt (Real.pi ^ 2) = Real.pi := Real.sqrt_sq Real.pi_pos.le
  have hlim : -((1 + σ₁) ^ (-1 / 2 : ℝ)) * (riemannZeta 3).re *
        (Real.pi ^ 2 * ((1 - σ₂) / a ^ 2 - (1 - σ₂) * M_inf)) /
        (16 * Real.pi ^ 2 * Real.sqrt (Real.pi ^ 2)) =
      casimirEnergyDensityPerpCorr σ₁ σ₂ a M_inf := by
    rw [hsqrt, casimirEnergyDensityPerpCorr_apply]
    field_simp [Real.pi_ne_zero]
  simpa only [hr2, hlim] using h

private lemma riemannZeta_three_re_pos : 0 < (riemannZeta 3).re := by
  have hC : riemannZeta 3 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num),
      Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hC, Complex.ofReal_re]
  have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)).congr fun n ↦ by
      rw [← Real.rpow_natCast]; norm_num
  exact hs.tsum_pos (fun _ ↦ by positivity) 1 (by positivity)

/-- Erratum #1 propagation into parallel Casimir energy density (`(1 - σ₂)⁻¹` vs.
`(1 - σ₂)^(-1/2)`). -/
theorem casimirEnergyDensityParPaper_ne_corr {σ₁ σ₂ a M_inf : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂0 : σ₂ ≠ 0) (hσ₂ : σ₂ < 1) (hMinf : M_inf < 1 / a ^ 2) :
    casimirEnergyDensityParPaper σ₁ σ₂ a M_inf ≠
      casimirEnergyDensityParCorr σ₁ σ₂ a M_inf := by
  intro heq
  rw [casimirEnergyDensityParPaper_apply, casimirEnergyDensityParCorr_apply] at heq
  have hpre : -((1 + σ₁) ^ (-1 / 2 : ℝ)) * ((riemannZeta 3).re / (16 * Real.pi)) *
      (1 / a ^ 2 - M_inf) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos hσ₁ _).ne')
      (div_ne_zero riemannZeta_three_re_pos.ne' (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
      (sub_pos.mpr hMinf).ne'
  have hdiv : (1 - σ₂)⁻¹ = (Real.sqrt (1 - σ₂))⁻¹ := by
    have h1 : (1 - σ₂)⁻¹ * (-((1 + σ₁) ^ (-1 / 2 : ℝ)) * ((riemannZeta 3).re / (16 * Real.pi)) *
        (1 / a ^ 2 - M_inf)) =
      (Real.sqrt (1 - σ₂))⁻¹ * (-((1 + σ₁) ^ (-1 / 2 : ℝ)) *
        ((riemannZeta 3).re / (16 * Real.pi)) * (1 / a ^ 2 - M_inf)) := by
      linear_combination heq
    exact mul_right_cancel₀ hpre h1
  have hsq : 1 - σ₂ = Real.sqrt (1 - σ₂) := inv_inj.mp hdiv
  have hsq2 : (1 - σ₂) ^ 2 = 1 - σ₂ := by
    conv_lhs => rw [hsq]
    exact Real.sq_sqrt (sub_pos.mpr hσ₂).le
  have h01 : 1 - σ₂ = 1 := mul_right_cancel₀ (sub_pos.mpr hσ₂).ne' (by linarith [sq (1 - σ₂)])
  exact hσ₂0 (by linarith)

/-- Erratum #1 propagation into perpendicular Casimir energy density (`(1 - σ₂)^2 / a^2` vs.
`(1 - σ₂) / a^2`). -/
theorem casimirEnergyDensityPerpPaper_ne_corr {σ₁ σ₂ a M_inf : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂0 : σ₂ ≠ 0) (hσ₂ : σ₂ < 1) (ha : a ≠ 0) :
    casimirEnergyDensityPerpPaper σ₁ σ₂ a M_inf ≠
      casimirEnergyDensityPerpCorr σ₁ σ₂ a M_inf := by
  intro heq
  rw [casimirEnergyDensityPerpPaper_apply, casimirEnergyDensityPerpCorr_apply] at heq
  have hpre : -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos hσ₁ _).ne')
      (div_ne_zero riemannZeta_three_re_pos.ne' (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hdiff : ((1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * M_inf) -
      ((1 - σ₂) / a ^ 2 - (1 - σ₂) * M_inf) = -σ₂ * (1 - σ₂) / a ^ 2 := by ring
  have hsub : -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) *
      (-σ₂ * (1 - σ₂) / a ^ 2) = 0 := by
    rw [← hdiff]; linear_combination heq
  exact mul_ne_zero hpre
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ₂0) (sub_pos.mpr hσ₂).ne') (pow_ne_zero 2 ha))
    hsub

/-- Non-vacuity witness for the flat unit-width membrane (`σ₁ = 0.02`, `σ₂ = 0.03`, `a = 1`,
`M = 0`): all spectral parameters are positive, the energy density limits hold, and the paper vs.
corrected energy densities are strictly distinct and negative. -/
theorem zeroTempCasimir_nonvacuity_witness :
    let σ₁ : ℝ := 1 / 50
    let σ₂ : ℝ := 3 / 100
    let a : ℝ := 1
    let M : ℝ → ℝ := fun _ ↦ 0
    (∀ L : ℝ, L ≠ 0 →
      0 < r1Par M a ∧ 0 < r2ParPaper L σ₂ ∧ 0 < r2ParCorr L σ₂ ∧
      0 < r1PerpPaper σ₂ M a ∧ 0 < r1PerpCorr σ₂ M a ∧ 0 < r2Perp L) ∧
    casimirEnergyDensityParPaper σ₁ σ₂ a 0 < 0 ∧
    casimirEnergyDensityParCorr σ₁ σ₂ a 0 < 0 ∧
    casimirEnergyDensityPerpPaper σ₁ σ₂ a 0 < 0 ∧
    casimirEnergyDensityPerpCorr σ₁ σ₂ a 0 < 0 ∧
    casimirEnergyDensityParPaper σ₁ σ₂ a 0 ≠ casimirEnergyDensityParCorr σ₁ σ₂ a 0 ∧
    casimirEnergyDensityPerpPaper σ₁ σ₂ a 0 ≠ casimirEnergyDensityPerpCorr σ₁ σ₂ a 0 ∧
    Filter.Tendsto
      (fun L ↦ zeroTempCasimirEnergy σ₁ (r1Par M a) (r2ParCorr L σ₂) / L)
      Filter.atTop (𝓝 (casimirEnergyDensityParCorr σ₁ σ₂ a 0)) := by
  intro σ₁ σ₂ a M
  have hσ₁ : 0 < 1 + σ₁ := by norm_num [σ₁]
  have hσ₂ : σ₂ < 1 := by norm_num [σ₂]
  have hσ₂0 : σ₂ ≠ 0 := by norm_num [σ₂]
  have ha : a ≠ 0 := by norm_num [a]
  have hM0 : ∫ u in (0 : ℝ)..1, M u = 0 := by simp [M]
  have hM1 : ∫ u in (0 : ℝ)..1, M u < 1 / a ^ 2 := by rw [hM0]; norm_num [a]
  have hM2 : ∫ u in (0 : ℝ)..1, M u < (1 - σ₂) / a ^ 2 := by rw [hM0]; norm_num [σ₂, a]
  have hz : 0 < (riemannZeta 3).re := riemannZeta_three_re_pos
  have hrp : 0 < (1 + σ₁) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hσ₁ _
  refine ⟨fun L hL ↦ ⟨r1Par_pos hM1, r2ParPaper_pos hL (by norm_num [σ₂]),
    r2ParCorr_pos hL hσ₂, r1PerpPaper_pos hσ₂ hM2, r1PerpCorr_pos hσ₂ hM1, r2Perp_pos hL⟩,
    ?_, ?_, ?_, ?_,
    casimirEnergyDensityParPaper_ne_corr hσ₁ hσ₂0 hσ₂ (by norm_num [a]),
    casimirEnergyDensityPerpPaper_ne_corr hσ₁ hσ₂0 hσ₂ ha, ?_⟩
  · rw [casimirEnergyDensityParPaper_apply]
    have h1 : 0 < (1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂) := div_pos hrp (sub_pos.mpr hσ₂)
    have h2 : 0 < (riemannZeta 3).re / (16 * Real.pi) :=
      div_pos hz (mul_pos (by norm_num) Real.pi_pos)
    have h3 : (0 : ℝ) < 1 / a ^ 2 - 0 := by norm_num [a]
    nlinarith [mul_pos h1 h2]
  · rw [casimirEnergyDensityParCorr_apply]
    have h1 : 0 < (1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂) :=
      div_pos hrp (Real.sqrt_pos.mpr (sub_pos.mpr hσ₂))
    have h2 : 0 < (riemannZeta 3).re / (16 * Real.pi) :=
      div_pos hz (mul_pos (by norm_num) Real.pi_pos)
    have h3 : (0 : ℝ) < 1 / a ^ 2 - 0 := by norm_num [a]
    nlinarith [mul_pos h1 h2]
  · rw [casimirEnergyDensityPerpPaper_apply]
    have h2 : 0 < (riemannZeta 3).re / (16 * Real.pi) :=
      div_pos hz (mul_pos (by norm_num) Real.pi_pos)
    have h3 : 0 < (1 - σ₂) ^ 2 / a ^ 2 - (1 - σ₂) * 0 := by norm_num [σ₂, a]
    nlinarith [mul_pos hrp h2]
  · rw [casimirEnergyDensityPerpCorr_apply]
    have h2 : 0 < (riemannZeta 3).re / (16 * Real.pi) :=
      div_pos hz (mul_pos (by norm_num) Real.pi_pos)
    have h3 : 0 < (1 - σ₂) / a ^ 2 - (1 - σ₂) * 0 := by norm_num [σ₂, a]
    nlinarith [mul_pos hrp h2]
  · exact tendsto_casimirEnergyDensityParCorr (σ₁ := σ₁) (σ₂ := σ₂) (a := a) (M_inf := 0)
      (M := fun _ ↦ M) hσ₁ hσ₂ (by norm_num [a]) (by simp [hM0])

end InfiniteLengthDensity

end Papers.arxiv_2404_13187
