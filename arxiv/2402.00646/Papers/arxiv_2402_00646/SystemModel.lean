module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO SWIPT with Beyond Diagonal
   Reconfigurable Intelligent Surfaces", arXiv:2402.00646 (v1),
   https://arxiv.org/abs/2402.00646, DOI: https://doi.org/10.1109/WCNC57260.2024.10571002.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# System and Channel Model for BD-RIS-Assisted Cell-Free Massive MIMO SWIPT

Formalizes the system architecture, beyond-diagonal reconfigurable intelligent surface (BD-RIS)
scattering matrix constraints, spatially correlated Rayleigh channel distributions, and aggregated
energy-user channels for `arXiv:2402.00646v1` (Section II and Section II.A).

## Main declarations

* `Papers.arxiv_2402_00646.isBdRisScatteringMatrix`: symmetric unitary constraint
  `\Theta^T = \Theta` and `\Theta^H \Theta = I_N` for a fully-connected BD-RIS.
* `Papers.arxiv_2402_00646.risElementPos`, `Papers.arxiv_2402_00646.spatialCorrelationMatrix`:
  planar RIS element coordinates and normalized sinc spatial correlation matrix.
* `Papers.arxiv_2402_00646.risCovMatrix`, `Papers.arxiv_2402_00646.effectiveCascadedCov`,
  `Papers.arxiv_2402_00646.effectiveEuGain`: RIS spatial covariance matrices, effective cascaded
  covariance `\bar{\Theta}_{mj} = \Theta^H \Omega_m \Theta \Psi_j`, and aggregated channel gain
  `\delta_{mj} = \beta_{mj}^E + \mathrm{tr}(\bar{\Theta}_{mj})`.
* `Papers.arxiv_2402_00646.euAggregatedChannel`, `Papers.arxiv_2402_00646.iuChannelLaw`,
  `Papers.arxiv_2402_00646.euDirectChannelLaw`, `Papers.arxiv_2402_00646.apRisChannelConjLaw`,
  `Papers.arxiv_2402_00646.risEuChannelLaw`, `Papers.arxiv_2402_00646.euChannelProductLaw`:
  aggregated EU channel `g_{mj}^E = h_{mj}^E + H_m^H \Theta z_j` and channel probability laws.

## Source correspondence

* `main.tex` (`arXiv:2402.00646v1`, Section II, lines 420–507):
  * Section II (`sec:Sysmodel`, line 423): `isBdRisScatteringMatrix`.
  * Section II.A, Eq. (1)–(3) (`eq:gmjeu`, `eq:correlationRelement`, `eq:vectoru`):
    `euAggregatedChannel`, `spatialCorrelationMatrix`, `risElementPos`, `risCovMatrix`,
    `effectiveCascadedCov`, `effectiveEuGain`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_00646

/-! ### BD-RIS Scattering Matrix Constraints (Section II) -/

/-- A fully-connected BD-RIS scattering matrix `Θ : Matrix (Fin N) (Fin N) ℂ` satisfies
reciprocity symmetry `Θᵀ = Θ` and losslessness unitarity `Θᴴ * Θ = 1`. -/
@[expose] def isBdRisScatteringMatrix {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Θᵀ = Θ ∧ Θᴴ * Θ = 1

@[simp]
theorem isBdRisScatteringMatrix_iff {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) :
    isBdRisScatteringMatrix Θ ↔ Θᵀ = Θ ∧ Θᴴ * Θ = 1 := Iff.rfl

/-- The identity matrix is a valid BD-RIS scattering matrix. -/
theorem isBdRisScatteringMatrix_one (N : ℕ) :
    isBdRisScatteringMatrix (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simp

/-- A BD-RIS scattering matrix satisfies `Θ * Θᴴ = 1`. -/
theorem isBdRisScatteringMatrix_mul_conjTranspose {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : isBdRisScatteringMatrix Θ) : Θ * Θᴴ = 1 :=
  mul_eq_one_comm.mp hΘ.2

/-! ### Spatial Correlation and Cascaded Channel Covariances (Section II.A) -/

/-- Three-dimensional position vector of the `n`-th RIS element in a planar `NH × NV` array with
horizontal spacing `dH` and vertical spacing `dV`. -/
@[expose] noncomputable def risElementPos (NH NV : ℕ) (dH dV : ℝ) (n : Fin (NH * NV)) :
    Fin 3 → ℝ :=
  ![0, ((n.val % NH : ℕ) : ℝ) * dH, ((n.val / NH : ℕ) : ℝ) * dV]

@[simp]
theorem risElementPos_zero (NH NV : ℕ) (dH dV : ℝ) (n : Fin (NH * NV)) :
    risElementPos NH NV dH dV n 0 = 0 := rfl

@[simp]
theorem risElementPos_one (NH NV : ℕ) (dH dV : ℝ) (n : Fin (NH * NV)) :
    risElementPos NH NV dH dV n 1 = ((n.val % NH : ℕ) : ℝ) * dH := rfl

@[simp]
theorem risElementPos_two (NH NV : ℕ) (dH dV : ℝ) (n : Fin (NH * NV)) :
    risElementPos NH NV dH dV n 2 = ((n.val / NH : ℕ) : ℝ) * dV := rfl

/-- Normalized spatial correlation matrix `R` across an `NH × NV` planar RIS array with element
spacings `dH`, `dV` and carrier wavelength `wavelength`, given by
`R n n' = sinc(2 * ‖u_n - u_{n'}‖ / wavelength)` (with normalized `sinc(x) = sin(π x) / (π x)`). -/
@[expose] noncomputable def spatialCorrelationMatrix (NH NV : ℕ) (dH dV wavelength : ℝ) :
    Matrix (Fin (NH * NV)) (Fin (NH * NV)) ℂ :=
  Matrix.of fun n n' ↦
    (Real.sinc (Real.pi * (2 * Real.sqrt (∑ i : Fin 3,
      (risElementPos NH NV dH dV n i - risElementPos NH NV dH dV n' i) ^ 2) /
      wavelength)) : ℂ)

@[simp]
theorem spatialCorrelationMatrix_apply (NH NV : ℕ) (dH dV wavelength : ℝ)
    (n n' : Fin (NH * NV)) :
    spatialCorrelationMatrix NH NV dH dV wavelength n n' =
      (Real.sinc (Real.pi * (2 * Real.sqrt (∑ i : Fin 3,
        (risElementPos NH NV dH dV n i - risElementPos NH NV dH dV n' i) ^ 2) /
        wavelength)) : ℂ) := rfl

/-- Every diagonal entry of the normalized spatial correlation matrix equals `1`. -/
theorem spatialCorrelationMatrix_diag (NH NV : ℕ) (dH dV wavelength : ℝ)
    (n : Fin (NH * NV)) :
    spatialCorrelationMatrix NH NV dH dV wavelength n n = 1 := by
  simp [sub_self]

/-- The spatial correlation matrix is Hermitian. -/
theorem isHermitian_spatialCorrelationMatrix (NH NV : ℕ) (dH dV wavelength : ℝ) :
    (spatialCorrelationMatrix NH NV dH dV wavelength).IsHermitian := by
  ext n n'
  simp only [Matrix.conjTranspose_apply, spatialCorrelationMatrix_apply, Complex.star_def,
    Complex.conj_ofReal]
  have hsum :
      (∑ i : Fin 3,
        (risElementPos NH NV dH dV n' i - risElementPos NH NV dH dV n i) ^ 2) =
      ∑ i : Fin 3,
        (risElementPos NH NV dH dV n i - risElementPos NH NV dH dV n' i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]

/-- Scaled RIS spatial correlation covariance matrix `α * dH * dV • R` (`Ω_m` or `Ψ_j`). -/
@[expose] noncomputable def risCovMatrix {N : ℕ} (α dH dV : ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((α * dH * dV : ℝ) : ℂ) • R

@[simp]
theorem risCovMatrix_apply {N : ℕ} (α dH dV : ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    risCovMatrix α dH dV R i j = ((α * dH * dV : ℝ) : ℂ) * R i j := rfl

/-- When `α, dH, dV ≥ 0` and `R.PosSemidef`, `risCovMatrix α dH dV R` is positive semidefinite. -/
theorem posSemidef_risCovMatrix {N : ℕ} {α dH dV : ℝ} (hα : 0 ≤ α) (hdH : 0 ≤ dH)
    (hdV : 0 ≤ dV) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) :
    (risCovMatrix α dH dV R).PosSemidef := by
  have hnonneg : 0 ≤ α * dH * dV := mul_nonneg (mul_nonneg hα hdH) hdV
  have heq : risCovMatrix α dH dV R = (α * dH * dV) • R := by
    ext i j; simp [Complex.real_smul]
  rw [heq]
  exact hR.smul hnonneg

/-- Effective cascaded covariance matrix `\bar{Θ}_{mj} = Θᴴ * Ω_m * Θ * Ψ_j`. -/
@[expose] noncomputable def effectiveCascadedCov {N : ℕ} (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Θᴴ * Ωm * Θ * Ψj

@[simp]
theorem effectiveCascadedCov_apply {N : ℕ} (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    effectiveCascadedCov Θ Ωm Ψj i j = (Θᴴ * Ωm * Θ * Ψj) i j := rfl

/-- Effective large-scale channel gain `\delta_{mj} = \beta_{mj}^E + \mathrm{tr}(\bar{Θ}_{mj})`
of the aggregated AP-to-EU channel. -/
@[expose] noncomputable def effectiveEuGain {N : ℕ} (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  βmjE + (effectiveCascadedCov Θ Ωm Ψj).trace.re

theorem effectiveEuGain_def {N : ℕ} (βmjE : ℝ) (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    effectiveEuGain βmjE Θ Ωm Ψj = βmjE + (effectiveCascadedCov Θ Ωm Ψj).trace.re := rfl

/-- When `Ωm` and `Ψj` are Hermitian, `tr(Θᴴ * Ωm * Θ * Ψj)` is real. -/
theorem effectiveCascadedCov_trace_im_eq_zero {N : ℕ} {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ}
    (hΩ : Ωm.IsHermitian) (hΨ : Ψj.IsHermitian) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    (effectiveCascadedCov Θ Ωm Ψj).trace.im = 0 := by
  have hconj : star (effectiveCascadedCov Θ Ωm Ψj).trace =
      (effectiveCascadedCov Θ Ωm Ψj).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [effectiveCascadedCov, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hΩ.eq, hΨ.eq]
    rw [Matrix.trace_mul_comm Ψj (Θᴴ * (Ωm * Θ))]
    simp [Matrix.mul_assoc]
  exact Complex.conj_eq_iff_im.mp hconj

/-- The complex trace of `effectiveCascadedCov Θ Ωm Ψj` equals its real part coerced to `ℂ`
whenever `Ωm` and `Ψj` are Hermitian. -/
theorem effectiveCascadedCov_trace_eq_ofReal {N : ℕ} {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ}
    (hΩ : Ωm.IsHermitian) (hΨ : Ψj.IsHermitian) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    (effectiveCascadedCov Θ Ωm Ψj).trace =
      ((effectiveCascadedCov Θ Ωm Ψj).trace.re : ℂ) :=
  Complex.ext rfl (effectiveCascadedCov_trace_im_eq_zero hΩ hΨ Θ)

/-- When `Ωm` and `Ψj` are positive semidefinite, `tr(Θᴴ * Ωm * Θ * Ψj) ≥ 0`. -/
theorem effectiveCascadedCov_trace_re_nonneg {N : ℕ} {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ}
    (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ (effectiveCascadedCov Θ Ωm Ψj).trace.re := by
  let A : Matrix (Fin N) (Fin N) ℂ := Θᴴ * Ωm * Θ
  have hA : A.PosSemidef := by
    simpa [A, Matrix.mul_assoc] using hΩ.conjTranspose_mul_mul_same Θ
  let S : Matrix (Fin N) (Fin N) ℂ := CFC.sqrt Ψj
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Ψj)).isHermitian.eq
  have hS_sq : S * S = Ψj := CFC.sqrt_mul_sqrt_self Ψj (Matrix.nonneg_iff_posSemidef.mpr hΨ)
  have hSAS : (S * A * S).PosSemidef := by
    have h1 : S * A * S = Sᴴ * A * S := by rw [hS_herm]
    rw [h1]
    exact hA.conjTranspose_mul_mul_same S
  have htr : (effectiveCascadedCov Θ Ωm Ψj).trace = (S * A * S).trace := by
    change (A * Ψj).trace = (S * A * S).trace
    rw [← hS_sq, ← Matrix.mul_assoc A S S, Matrix.trace_mul_comm (A * S) S]
    simp only [A, Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hSAS.diag_nonneg).1

/-- The effective EU channel gain `δ_{mj}` is non-negative whenever `βmjE ≥ 0` and
`Ωm, Ψj` are positive semidefinite. -/
theorem effectiveEuGain_nonneg {N : ℕ} {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ effectiveEuGain βmjE Θ Ωm Ψj :=
  add_nonneg hβ (effectiveCascadedCov_trace_re_nonneg hΩ hΨ Θ)

/-! ### Aggregated EU Channel and Probability Laws (Section II.A) -/

/-- Aggregated channel vector `g_{mj}^E = h_{mj}^E + H_mᴴ *ᵥ (Θ *ᵥ z_j)` between the `m`-th AP
and the `j`-th EU, taking `H_adj = H_mᴴ : Matrix (Fin L) (Fin N) ℂ` as input. -/
@[expose] noncomputable def euAggregatedChannel {L N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hE : Fin L → ℂ) (H_adj : Matrix (Fin L) (Fin N) ℂ) (z : Fin N → ℂ) : Fin L → ℂ :=
  hE + H_adj *ᵥ (Θ *ᵥ z)

@[simp]
theorem euAggregatedChannel_apply {L N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hE : Fin L → ℂ) (H_adj : Matrix (Fin L) (Fin N) ℂ) (z : Fin N → ℂ) (l : Fin L) :
    euAggregatedChannel Θ hE H_adj z l = hE l + (H_adj *ᵥ (Θ *ᵥ z)) l := rfl

@[fun_prop]
theorem measurable_euAggregatedChannel {L N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) :
    Measurable fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      euAggregatedChannel Θ p.1 p.2.1 p.2.2 := by
  refine Measurable.of_eval fun l ↦ ?_
  simp only [euAggregatedChannel_apply, Matrix.mulVec, dotProduct]
  refine (measurable_pi_apply l).comp measurable_fst |>.add ?_
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hH : Measurable fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      p.2.1 l i :=
    (Matrix.measurable_apply : Measurable fun M : Matrix (Fin L) (Fin N) ℂ ↦ M l i).comp
      (measurable_fst.comp measurable_snd)
  have hz : Measurable fun p : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      ∑ j : Fin N, Θ i j * p.2.2 j :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  exact hH.mul hz

/-- Direct IU channel law `CN(0, β_{mk}^I I_L)` on `Fin L → ℂ`. -/
noncomputable def iuChannelLaw (L : ℕ) (βmkI : ℝ) : Measure (Fin L → ℂ) :=
  properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmkI : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))

theorem iuChannelLaw_def (L : ℕ) (βmkI : ℝ) :
    iuChannelLaw L βmkI =
      properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((βmkI : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) := by rfl

/-- Direct EU channel law `CN(0, β_{mj}^E I_L)` on `Fin L → ℂ`. -/
noncomputable def euDirectChannelLaw (L : ℕ) (βmjE : ℝ) : Measure (Fin L → ℂ) :=
  properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))

theorem euDirectChannelLaw_def (L : ℕ) (βmjE : ℝ) :
    euDirectChannelLaw L βmjE =
      properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((βmjE : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) := by rfl

/-- Law of `H_mᴴ : Matrix (Fin L) (Fin N) ℂ` where `H_m : Matrix (Fin N) (Fin L) ℂ` has
independent columns distributed as `CN(0, Ω_m)`. -/
noncomputable def apRisChannelConjLaw (L N : ℕ) (Ωm : Matrix (Fin N) (Fin N) ℂ) :
    Measure (Matrix (Fin L) (Fin N) ℂ) :=
  complexGaussianMatrix L N 0 Ωm

theorem apRisChannelConjLaw_def (L N : ℕ) (Ωm : Matrix (Fin N) (Fin N) ℂ) :
    apRisChannelConjLaw L N Ωm = complexGaussianMatrix L N 0 Ωm := by rfl

/-- RIS-to-EU channel law `CN(0, Ψ_j)` on `Fin N → ℂ`. -/
noncomputable def risEuChannelLaw (N : ℕ) (Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Measure (Fin N → ℂ) :=
  properComplexGaussianMeasure (0 : Fin N → ℂ) Ψj

theorem risEuChannelLaw_def (N : ℕ) (Ψj : Matrix (Fin N) (Fin N) ℂ) :
    risEuChannelLaw N Ψj = properComplexGaussianMeasure (0 : Fin N → ℂ) Ψj := by rfl

/-- Joint product law of `(h_{mj}^E, H_mᴴ, z_j)` for a single `(m, j)` link. -/
noncomputable def euChannelProductLaw (L N : ℕ) (βmjE : ℝ) (Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Measure ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) :=
  (euDirectChannelLaw L βmjE).prod ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj))

theorem euChannelProductLaw_def (L N : ℕ) (βmjE : ℝ) (Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    euChannelProductLaw L N βmjE Ωm Ψj =
      (euDirectChannelLaw L βmjE).prod
        ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)) := by rfl

instance instIsProbabilityMeasureIuChannelLaw (L : ℕ) (βmkI : ℝ) :
    IsProbabilityMeasure (iuChannelLaw L βmkI) := by
  dsimp [iuChannelLaw]; infer_instance

instance instIsProbabilityMeasureEuDirectChannelLaw (L : ℕ) (βmjE : ℝ) :
    IsProbabilityMeasure (euDirectChannelLaw L βmjE) := by
  dsimp [euDirectChannelLaw]; infer_instance

instance instIsProbabilityMeasureApRisChannelConjLaw (L N : ℕ) (Ωm : Matrix (Fin N) (Fin N) ℂ) :
    IsProbabilityMeasure (apRisChannelConjLaw L N Ωm) := by
  dsimp [apRisChannelConjLaw]; infer_instance

instance instIsProbabilityMeasureRisEuChannelLaw (N : ℕ) (Ψj : Matrix (Fin N) (Fin N) ℂ) :
    IsProbabilityMeasure (risEuChannelLaw N Ψj) := by
  dsimp [risEuChannelLaw]; infer_instance

instance instIsProbabilityMeasureEuChannelProductLaw (L N : ℕ) (βmjE : ℝ)
    (Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    IsProbabilityMeasure (euChannelProductLaw L N βmjE Ωm Ψj) := by
  dsimp [euChannelProductLaw]; infer_instance

/-- Under `apRisChannelConjLaw L N Ωm` (`Ωm.PosSemidef`), each coordinate `H_adj l a` has finite
`L^p` moment for every `p ≠ ∞`. -/
theorem memLp_apRisChannelConjLaw_apply (L N : ℕ) (Ωm : Matrix (Fin N) (Fin N) ℂ)
    (l : Fin L) (a : Fin N) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ H_adj l a) p (apRisChannelConjLaw L N Ωm) :=
  memLp_apply_complexGaussianMatrix L N 0 Ωm l a p hp

/-- Under `apRisChannelConjLaw L N Ωm`, quadratic coordinate products
`H_adj l₁ a₁ * star (H_adj l₂ a₂)` are integrable. -/
theorem integrable_apRisChannelConjLaw_mul_conj (L N : ℕ) (Ωm : Matrix (Fin N) (Fin N) ℂ)
    (l₁ l₂ : Fin L) (a₁ a₂ : Fin N) :
    Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ H_adj l₁ a₁ * star (H_adj l₂ a₂))
      (apRisChannelConjLaw L N Ωm) :=
  (memLp_apply_complexGaussianMatrix L N 0 Ωm l₁ a₁ 2 (by simp)).integrable_mul
    (memLp_apply_complexGaussianMatrix L N 0 Ωm l₂ a₂ 2 (by simp)).star

/-- Under `apRisChannelConjLaw L N Ωm` (`Ωm.PosSemidef`), the cross-moment
`∫ H_adj, H_adj l₁ a₁ * star (H_adj l₂ a₂)` equals `if l₁ = l₂ then Ωm a₂ a₁ else 0`. -/
theorem integral_apRisChannelConjLaw_mul_conj (L N : ℕ) {Ωm : Matrix (Fin N) (Fin N) ℂ}
    (hΩ : Ωm.PosSemidef) (l₁ l₂ : Fin L) (a₁ a₂ : Fin N) :
    ∫ H_adj : Matrix (Fin L) (Fin N) ℂ, H_adj l₁ a₁ * star (H_adj l₂ a₂)
        ∂apRisChannelConjLaw L N Ωm =
      if l₁ = l₂ then Ωm a₂ a₁ else 0 := by
  dsimp [apRisChannelConjLaw]
  have hlaw (l : Fin L) :
      HasLaw (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ star (H_adj l))
        (properComplexGaussianMeasure (0 : Fin N → ℂ) Ωm) (complexGaussianMatrix L N 0 Ωm) := by
    have h := hasLaw_star_row_complexGaussianMatrix L N 0 Ωm l
    have h0 : (star ((0 : Matrix (Fin L) (Fin N) ℂ) l) : Fin N → ℂ) = 0 := by
      ext a; simp
    rwa [h0] at h
  by_cases hl : l₁ = l₂
  · subst hl
    simp only [↓reduceIte]
    have hcomp :
        (∫ H_adj : Matrix (Fin L) (Fin N) ℂ, H_adj l₁ a₁ * star (H_adj l₁ a₂)
          ∂complexGaussianMatrix L N 0 Ωm) =
        ∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
          (fun z : Fin N → ℂ ↦ z a₂ * star (z a₁)) (star (H_adj l₁))
          ∂complexGaussianMatrix L N 0 Ωm := by
      refine integral_congr_ae (ae_of_all _ fun H_adj ↦ ?_)
      simp [mul_comm]
    have heval :
        (∫ H_adj : Matrix (Fin L) (Fin N) ℂ,
          (fun z : Fin N → ℂ ↦ z a₂ * star (z a₁)) (star (H_adj l₁))
          ∂complexGaussianMatrix L N 0 Ωm) = Ωm a₂ a₁ := by
      rw [← integral_map (hlaw l₁).aemeasurable
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ z a₂ * star (z a₁)).aestronglyMeasurable,
        (hlaw l₁).map_eq]
      simpa using integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin N → ℂ) hΩ a₂ a₁
    exact hcomp.trans heval
  · simp only [hl, ↓reduceIte]
    have hind : IndepFun (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ star (H_adj l₁))
        (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ star (H_adj l₂))
        (complexGaussianMatrix L N 0 Ωm) :=
      (iIndepFun_star_row_complexGaussianMatrix L N 0 Ωm).indepFun hl
    have hind_coord : IndepFun (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ H_adj l₁ a₁)
        (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ star (H_adj l₂ a₂))
        (complexGaussianMatrix L N 0 Ωm) := by
      have h1 : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ H_adj l₁ a₁) =
          (fun z : Fin N → ℂ ↦ star (z a₁)) ∘ fun H_adj ↦ star (H_adj l₁) := by
        funext H_adj; simp
      have h2 : (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ star (H_adj l₂ a₂)) =
          (fun z : Fin N → ℂ ↦ z a₂) ∘ fun H_adj ↦ star (H_adj l₂) := by
        funext H_adj; simp
      rw [h1, h2]
      exact hind.comp (by fun_prop) (by fun_prop)
    have hint1 : Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ H_adj l₁ a₁)
        (complexGaussianMatrix L N 0 Ωm) :=
      integrable_apply_complexGaussianMatrix L N 0 Ωm l₁ a₁
    have hint2 : Integrable (fun H_adj : Matrix (Fin L) (Fin N) ℂ ↦ star (H_adj l₂ a₂))
        (complexGaussianMatrix L N 0 Ωm) :=
      (memLp_apply_complexGaussianMatrix L N 0 Ωm l₂ a₂ 1 (by simp)).star.integrable le_rfl
    have hmul :
        (∫ H_adj : Matrix (Fin L) (Fin N) ℂ, H_adj l₁ a₁ * star (H_adj l₂ a₂)
          ∂complexGaussianMatrix L N 0 Ωm) =
        (∫ H_adj : Matrix (Fin L) (Fin N) ℂ, H_adj l₁ a₁ ∂complexGaussianMatrix L N 0 Ωm) *
          ∫ H_adj : Matrix (Fin L) (Fin N) ℂ, star (H_adj l₂ a₂)
            ∂complexGaussianMatrix L N 0 Ωm :=
      hind_coord.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable
        hint2.aestronglyMeasurable
    refine hmul.trans ?_
    rw [integral_apply_complexGaussianMatrix]
    simp

end Papers.arxiv_2402_00646
