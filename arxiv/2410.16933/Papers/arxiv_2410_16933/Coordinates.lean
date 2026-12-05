module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Triangle
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Coordinate Transformations and Rescaling for Inertial LLG Switching

Formalization of Section 3 and Appendix A of `main.tex`
(scaling hypotheses, time rescaling, $SO(3)$ alignment around the transverse applied field,
unitary diagonalization, rotated anisotropy matrix, and pointwise/ODE equivalences of the
rescaled and rotated inertial Landau-Lifshitz-Gilbert equations).

## Main declarations

* `IsHypOneNonDegenerate`, `IsHypOne`, `IsHypTwo`, `rotSigma`, `rotOmega`, `muParam`, `omegaHat`,
  `tauOfPhysicalTime`, `physicalTimeOfTau`: Section 3 scaling hypotheses, parameters, and time maps.
* `gammaMatrix`, `lambdaMatrix`, `rotC`, `rotCSL`, `rotCUnitary`, `cross_eq_mulVec_gammaMatrix`,
  `so3_cross_equivariant`, `rotC_mem_orthogonalGroup`, `rotC_det_eq_one`,
  `rotC_mem_tauCeti_specialOrthogonalGroup`, `rotC_transpose_mul_gammaMatrix_mul_rotC`:
   $SO(3)$ alignment and triple-product cross-product equivariance.
* `appMMatrix`, `appUMatrix`, `appMMatrix_mem_unitaryGroup`, `appUMatrix_mem_unitaryGroup`,
  `appMMatrix_conjTranspose_mul_gamma_mul`, `appMMatrix_mul_appUMatrix_eq_rotC`:
  Appendix A unitary diagonalization.
* `eMatrix`, `eHatMatrix`, `lambdaHatMatrix`, `eMatrix_eq_explicit`, `xPlusCoord`, `xMinusCoord`:
  rotated anisotropy matrix, explicit entry formula, and equilibria.
* `IsPhysicalRescaledILLGPointwise`, `IsRescaledILLGPointwise`, `IsRotILLGMatrixPointwise`,
  `IsRotILLGPointwise`, `physicalRescaled_iff_rescaledILLG`, `rotC_cross_rescaled_illg_iff`,
  `ode_physical_rescaled_rotated_equiv`: pointwise and ODE rescaled/rotated iLLG equivalences.

## Source correspondence

Read against `main.tex` (Section 3, lines 348–492; Appendix A,
lines 1102–1132), all in namespace `Dynamics.InertialLLG`:
* , , –:
  `IsHypOneNonDegenerate`, `IsHypOne`, `IsHypTwo`, `tauOfPhysicalTime`, `physicalTimeOfTau`,
  `IsPhysicalRescaledILLGPointwise`, `IsRescaledILLGPointwise`.
* , , , ,
  , , : `gammaMatrix`, `rotSigma`, `rotOmega`,
  `rotC`, `lambdaMatrix`, `rotC_mem_orthogonalGroup`, `rotC_det_eq_one`,
  `rotC_mem_tauCeti_specialOrthogonalGroup`, `rotC_transpose_mul_gammaMatrix_mul_rotC`,
  `appMMatrix`, `appUMatrix`.
* , , , ,
  , , , :
  `eMatrix`, `eMatrix_eq_explicit`, `muParam`, `omegaHat`, `lambdaHatMatrix`, `eHatMatrix`,
  `IsRotILLGPointwise`, `rotC_cross_rescaled_illg_iff`, `xPlusCoord`, `xMinusCoord`.

## Formalization Notes

* Line 294: printed `+m × (h_eff - α m' - η m'')`, whereas line 313, line 377, line 386,
  line 442, line 482, and line 512 all follow `-m × (h_eff - α m' - η m'')`. We align
  downstream with –.
* Line 386: extraneous `\hat{\alpha}` in `\hat{\eta}\hat{\alpha}
  m × D m`; the true rescaled coefficient is `\hat{\eta}` (`IsRescaledILLGPointwise`, matching
   and ). Witness: `erratum_illg_three_alpha_witness`.
* Line 450: missing square on `\hat{h}_1` in the `(1,1)` numerator
  (`\hat{h}_1(D_2 \hat{h}_2^2 + D_3 \hat{h}_3^2)` instead of `\hat{h}_1^2(...)`). Witness:
  `erratum_eexplicit_entry00_witness`.
* Lines 487 and 491: third coordinate sign
  error `\omega^{-1}(\pm\sigma, 0, \mp\hat{h}_1)` instead of
  `\omega^{-1}(\pm\sigma, 0, \pm\hat{h}_1)` from row 1 of `C`. Witness:
  `erratum_ic_illg_final_sign_witness`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Dynamics.InertialLLG

/-! ### 1. Section 3 Scaling Hypotheses and Time Rescaling -/

/-- Non-degeneracy hypothesis: at least one transverse component
`hHat 1` or `hHat 2` (`\hat{h}_2` or `\hat{h}_3`) is strictly positive. -/
def IsHypOneNonDegenerate (hHat : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < hHat 1 ∨ 0 < hHat 2

/-- Definitional unfolding of `Dynamics.InertialLLG.IsHypOneNonDegenerate`. -/
theorem isHypOneNonDegenerate_def (hHat : EuclideanSpace ℝ (Fin 3)) :
    IsHypOneNonDegenerate hHat = (0 < hHat 1 ∨ 0 < hHat 2) := rfl

/-- Characterization of `Dynamics.InertialLLG.IsHypOneNonDegenerate`. -/
@[simp, grind =]
theorem isHypOneNonDegenerate_iff (hHat : EuclideanSpace ℝ (Fin 3)) :
    IsHypOneNonDegenerate hHat ↔ 0 < hHat 1 ∨ 0 < hHat 2 := Iff.rfl

/-- Strong-field scaling hypothesis: positive scale `0 < ε`,
`ha = ε⁻¹ • hHat`, and transverse non-degeneracy `IsHypOneNonDegenerate hHat`. -/
def IsHypOne (ha hHat : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : Prop :=
  0 < ε ∧ ha = ε⁻¹ • hHat ∧ IsHypOneNonDegenerate hHat

/-- Definitional unfolding of `Dynamics.InertialLLG.IsHypOne`. -/
theorem isHypOne_def (ha hHat : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    IsHypOne ha hHat ε = (0 < ε ∧ ha = ε⁻¹ • hHat ∧ IsHypOneNonDegenerate hHat) := rfl

/-- Characterization of `Dynamics.InertialLLG.IsHypOne`. -/
@[simp, grind =]
theorem isHypOne_iff (ha hHat : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    IsHypOne ha hHat ε ↔ 0 < ε ∧ ha = ε⁻¹ • hHat ∧ IsHypOneNonDegenerate hHat := Iff.rfl

/-- Damping-inertia scaling hypothesis: `α = ε² αHat` and `η = ε² ηHat`. -/
def IsHypTwo (α η αHat ηHat ε : ℝ) : Prop :=
  α = ε ^ 2 * αHat ∧ η = ε ^ 2 * ηHat

/-- Definitional unfolding of `Dynamics.InertialLLG.IsHypTwo`. -/
theorem isHypTwo_def (α η αHat ηHat ε : ℝ) :
    IsHypTwo α η αHat ηHat ε = (α = ε ^ 2 * αHat ∧ η = ε ^ 2 * ηHat) := rfl

/-- Characterization of `Dynamics.InertialLLG.IsHypTwo`. -/
@[simp, grind =]
theorem isHypTwo_iff (α η αHat ηHat ε : ℝ) :
    IsHypTwo α η αHat ηHat ε ↔ α = ε ^ 2 * αHat ∧ η = ε ^ 2 * ηHat := Iff.rfl

/-- Transverse field magnitude `σ = √(hHat 1 ^ 2 + hHat 2 ^ 2)`. -/
noncomputable def rotSigma (hHat : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (hHat 1 ^ 2 + hHat 2 ^ 2)

/-- Definitional unfolding of `Dynamics.InertialLLG.rotSigma`. -/
theorem rotSigma_def (hHat : EuclideanSpace ℝ (Fin 3)) :
    rotSigma hHat = Real.sqrt (hHat 1 ^ 2 + hHat 2 ^ 2) := rfl

/-- Nonnegativity of `rotSigma hHat`. -/
theorem rotSigma_nonneg (hHat : EuclideanSpace ℝ (Fin 3)) : 0 ≤ rotSigma hHat := Real.sqrt_nonneg _

/-- Squared transverse magnitude `rotSigma hHat ^ 2 = hHat 1 ^ 2 + hHat 2 ^ 2`. -/
@[simp, grind =]
theorem rotSigma_sq (hHat : EuclideanSpace ℝ (Fin 3)) :
    rotSigma hHat ^ 2 = hHat 1 ^ 2 + hHat 2 ^ 2 := by
  rw [rotSigma_def, Real.sq_sqrt (by positivity)]

/-- Total applied field magnitude `ω = ‖hHat‖`. -/
noncomputable def rotOmega (hHat : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖hHat‖

/-- Definitional unfolding of `Dynamics.InertialLLG.rotOmega`. -/
theorem rotOmega_def (hHat : EuclideanSpace ℝ (Fin 3)) : rotOmega hHat = ‖hHat‖ := rfl

/-- Nonnegativity of `rotOmega hHat`. -/
theorem rotOmega_nonneg (hHat : EuclideanSpace ℝ (Fin 3)) : 0 ≤ rotOmega hHat := norm_nonneg _

/-- Squared Euclidean norm `rotOmega hHat ^ 2 = hHat 0 ^ 2 + hHat 1 ^ 2 + hHat 2 ^ 2`. -/
theorem rotOmega_sq (hHat : EuclideanSpace ℝ (Fin 3)) :
    rotOmega hHat ^ 2 = hHat 0 ^ 2 + hHat 1 ^ 2 + hHat 2 ^ 2 := by
  rw [rotOmega_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Pythagorean relation `rotSigma hHat ^ 2 + hHat 0 ^ 2 = rotOmega hHat ^ 2`. -/
theorem rotSigma_sq_add_sq (hHat : EuclideanSpace ℝ (Fin 3)) :
    rotSigma hHat ^ 2 + hHat 0 ^ 2 = rotOmega hHat ^ 2 := by
  rw [rotSigma_sq, rotOmega_sq]; ring

/-- If either transverse component is nonzero, then `0 < rotSigma hHat`. -/
theorem rotSigma_pos_of_ne_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (h : hHat 1 ≠ 0 ∨ hHat 2 ≠ 0) : 0 < rotSigma hHat := by
  rw [rotSigma_def, Real.sqrt_pos]
  rcases h with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)

/-- Positivity of `rotSigma hHat` under `IsHypOneNonDegenerate`. -/
theorem rotSigma_pos {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat) :
    0 < rotSigma hHat := rotSigma_pos_of_ne_zero (hh.imp ne_of_gt ne_of_gt)

/-- Nonvanishing of `rotSigma hHat` under `IsHypOneNonDegenerate`. -/
theorem rotSigma_ne_zero {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat) :
    rotSigma hHat ≠ 0 := (rotSigma_pos hh).ne'

/-- If `rotSigma hHat ≠ 0`, then `0 < rotOmega hHat`. -/
theorem rotOmega_pos_of_rotSigma_ne_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (hσ : rotSigma hHat ≠ 0) : 0 < rotOmega hHat := by
  have hσ_pos : 0 < rotSigma hHat := lt_of_le_of_ne (rotSigma_nonneg hHat) hσ.symm
  have hsq : 0 < rotOmega hHat ^ 2 := by
    rw [← rotSigma_sq_add_sq]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ_pos) (sq_nonneg _)
  nlinarith [rotOmega_nonneg hHat]

/-- If `rotSigma hHat ≠ 0`, then `rotOmega hHat ≠ 0`. -/
theorem rotOmega_ne_zero_of_rotSigma_ne_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (hσ : rotSigma hHat ≠ 0) : rotOmega hHat ≠ 0 := (rotOmega_pos_of_rotSigma_ne_zero hσ).ne'

/-- Positivity of `rotOmega hHat` under `IsHypOneNonDegenerate`. -/
theorem rotOmega_pos {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat) :
    0 < rotOmega hHat := rotOmega_pos_of_rotSigma_ne_zero (rotSigma_ne_zero hh)

/-- Nonvanishing of `rotOmega hHat` under `IsHypOneNonDegenerate`. -/
theorem rotOmega_ne_zero {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat) :
    rotOmega hHat ≠ 0 := (rotOmega_pos hh).ne'

/-- Smallness parameter `μ = √αHat * ε`. -/
noncomputable def muParam (αHat ε : ℝ) : ℝ := Real.sqrt αHat * ε

/-- Definitional unfolding of `Dynamics.InertialLLG.muParam`. -/
theorem muParam_def (αHat ε : ℝ) : muParam αHat ε = Real.sqrt αHat * ε := rfl

/-- Squared smallness parameter `muParam αHat ε ^ 2 = αHat * ε ^ 2` for `0 ≤ αHat`. -/
theorem muParam_sq {αHat : ℝ} (hα : 0 ≤ αHat) (ε : ℝ) :
    muParam αHat ε ^ 2 = αHat * ε ^ 2 := by rw [muParam_def, mul_pow, Real.sq_sqrt hα]

/-- Positivity of `muParam αHat ε` when `0 < αHat` and `0 < ε`. -/
theorem muParam_pos {αHat ε : ℝ} (hα : 0 < αHat) (hε : 0 < ε) : 0 < muParam αHat ε :=
  mul_pos (Real.sqrt_pos.mpr hα) hε

/-- Rescaled precession frequency `ω̂ = (√αHat)⁻¹ * ηHat * ω`. -/
noncomputable def omegaHat (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Real.sqrt αHat)⁻¹ * ηHat * rotOmega hHat

/-- Definitional unfolding of `Dynamics.InertialLLG.omegaHat`. -/
theorem omegaHat_def (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) :
    omegaHat αHat ηHat hHat = (Real.sqrt αHat)⁻¹ * ηHat * rotOmega hHat := rfl

/-- Identity `muParam αHat ε * omegaHat αHat ηHat hHat = ε * ηHat * rotOmega hHat` for
`0 < αHat`. -/
theorem muParam_mul_omegaHat {αHat : ℝ} (hα : 0 < αHat) (ηHat ε : ℝ)
    (hHat : EuclideanSpace ℝ (Fin 3)) :
    muParam αHat ε * omegaHat αHat ηHat hHat = ε * ηHat * rotOmega hHat := by
  have hs : Real.sqrt αHat ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  rw [muParam_def, omegaHat_def]; field_simp [hs]

/-- Rescaled time `τ = (ηHat * ε ^ 2)⁻¹ * t`. -/
noncomputable def tauOfPhysicalTime (ηHat ε t : ℝ) : ℝ := (ηHat * ε ^ 2)⁻¹ * t

/-- Definitional unfolding of `Dynamics.InertialLLG.tauOfPhysicalTime`. -/
theorem tauOfPhysicalTime_def (ηHat ε t : ℝ) :
    tauOfPhysicalTime ηHat ε t = (ηHat * ε ^ 2)⁻¹ * t := rfl

/-- Physical time `t = ηHat * ε ^ 2 * τ`. -/
def physicalTimeOfTau (ηHat ε τ : ℝ) : ℝ := ηHat * ε ^ 2 * τ

/-- Definitional unfolding of `Dynamics.InertialLLG.physicalTimeOfTau`. -/
theorem physicalTimeOfTau_def (ηHat ε τ : ℝ) :
    physicalTimeOfTau ηHat ε τ = ηHat * ε ^ 2 * τ := rfl

/-- `physicalTimeOfTau` maps `0` to `0`. -/
@[simp, grind =]
theorem physicalTimeOfTau_zero (ηHat ε : ℝ) : physicalTimeOfTau ηHat ε 0 = 0 := by
  simp [physicalTimeOfTau_def]

/-- `tauOfPhysicalTime` maps `0` to `0`. -/
@[simp, grind =]
theorem tauOfPhysicalTime_zero (ηHat ε : ℝ) : tauOfPhysicalTime ηHat ε 0 = 0 := by
  simp [tauOfPhysicalTime_def]

/-- Left/right inverse relation `physicalTimeOfTau ηHat ε (tauOfPhysicalTime ηHat ε t) = t`. -/
theorem physicalTimeOfTau_tauOfPhysicalTime {ηHat ε : ℝ} (hη : ηHat ≠ 0) (hε : ε ≠ 0) (t : ℝ) :
    physicalTimeOfTau ηHat ε (tauOfPhysicalTime ηHat ε t) = t := by
  rw [physicalTimeOfTau_def, tauOfPhysicalTime_def]
  field_simp [hη, hε]

/-- Inverse relation `tauOfPhysicalTime ηHat ε (physicalTimeOfTau ηHat ε τ) = τ`. -/
theorem tauOfPhysicalTime_physicalTimeOfTau {ηHat ε : ℝ} (hη : ηHat ≠ 0) (hε : ε ≠ 0) (τ : ℝ) :
    tauOfPhysicalTime ηHat ε (physicalTimeOfTau ηHat ε τ) = τ := by
  rw [tauOfPhysicalTime_def, physicalTimeOfTau_def]
  field_simp [hη, hε]

/-! ### 2. Skew-Symmetric Generator, `SO(3)` Alignment, Cross Equivariance, and Appendix A -/

/-- Skew-symmetric cross-product matrix `Γ` of `hHat`. -/
def gammaMatrix (hHat : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![0, -hHat 2, hHat 1],
      ![hHat 2, 0, -hHat 0],
      ![-hHat 1, hHat 0, 0]]

/-- Definitional unfolding of `Dynamics.InertialLLG.gammaMatrix`. -/
theorem gammaMatrix_def (hHat : EuclideanSpace ℝ (Fin 3)) :
    gammaMatrix hHat =
      Matrix.of ![![0, -hHat 2, hHat 1], ![hHat 2, 0, -hHat 0], ![-hHat 1, hHat 0, 0]] := rfl

/-- `gammaMatrix hHat` is skew-symmetric. -/
theorem gammaMatrix_transpose (hHat : EuclideanSpace ℝ (Fin 3)) :
    (gammaMatrix hHat)ᵀ = -gammaMatrix hHat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gammaMatrix_def]

/-- Cross product representation `hHat.cross m = Γ *ᵥ m`. -/
theorem cross_eq_mulVec_gammaMatrix (hHat m : EuclideanSpace ℝ (Fin 3)) :
    hHat.cross m = WithLp.toLp 2 (gammaMatrix hHat *ᵥ WithLp.ofLp m) := by
  ext i
  fin_cases i <;>
    simp [EuclideanSpace.ofLp_cross, cross_apply, gammaMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- Aligned precession matrix `Λ(ω)` around the third coordinate axis. -/
def lambdaMatrix (ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -ω, 0], ![ω, 0, 0], ![0, 0, 0]]

/-- Definitional unfolding of `Dynamics.InertialLLG.lambdaMatrix`. -/
theorem lambdaMatrix_def (ω : ℝ) :
    lambdaMatrix ω = Matrix.of ![![0, -ω, 0], ![ω, 0, 0], ![0, 0, 0]] := rfl

/-- `lambdaMatrix ω` is skew-symmetric. -/
theorem lambdaMatrix_transpose (ω : ℝ) : (lambdaMatrix ω)ᵀ = -lambdaMatrix ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lambdaMatrix_def]

/-- Orthogonal alignment matrix `C` mapping `e₃` to `ω⁻¹ • hHat`. -/
noncomputable def rotC (hHat : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let σ := rotSigma hHat
  let ω := rotOmega hHat
  ω⁻¹ • Matrix.of
    ![![σ, 0, hHat 0],
      ![-(σ⁻¹ * hHat 0 * hHat 1), σ⁻¹ * ω * hHat 2, hHat 1],
      ![-(σ⁻¹ * hHat 0 * hHat 2), -(σ⁻¹ * ω * hHat 1), hHat 2]]

/-- Definitional unfolding of `Dynamics.InertialLLG.rotC`. -/
theorem rotC_def (hHat : EuclideanSpace ℝ (Fin 3)) :
    rotC hHat = (rotOmega hHat)⁻¹ • Matrix.of
      ![![rotSigma hHat, 0, hHat 0],
        ![-((rotSigma hHat)⁻¹ * hHat 0 * hHat 1),
          (rotSigma hHat)⁻¹ * rotOmega hHat * hHat 2, hHat 1],
        ![-((rotSigma hHat)⁻¹ * hHat 0 * hHat 2),
          -((rotSigma hHat)⁻¹ * rotOmega hHat * hHat 1), hHat 2]] := rfl

/-- Orthonormality of the columns of `rotC hHat`: `Cᵀ * C = 1`. -/
theorem rotC_transpose_mul_self {hHat : EuclideanSpace ℝ (Fin 3)} (hσ : rotSigma hHat ≠ 0) :
    (rotC hHat)ᵀ * rotC hHat = 1 := by
  have hω : rotOmega hHat ≠ 0 := rotOmega_ne_zero_of_rotSigma_ne_zero hσ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotC_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hσ, hω] <;>
    grind [rotSigma_sq hHat, rotOmega_sq hHat]

/-- Orthonormality of the rows of `rotC hHat`: `C * Cᵀ = 1`. -/
theorem rotC_mul_transpose_self {hHat : EuclideanSpace ℝ (Fin 3)} (hσ : rotSigma hHat ≠ 0) :
    rotC hHat * (rotC hHat)ᵀ = 1 := by
  have hω : rotOmega hHat ≠ 0 := rotOmega_ne_zero_of_rotSigma_ne_zero hσ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotC_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hσ, hω] <;>
    grind [rotSigma_sq hHat, rotOmega_sq hHat]

/-- Membership `rotC hHat ∈ Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem rotC_mem_orthogonalGroup {hHat : EuclideanSpace ℝ (Fin 3)} (hσ : rotSigma hHat ≠ 0) :
    rotC hHat ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact rotC_mul_transpose_self hσ

/-- Determinant `(rotC hHat).det = 1`. -/
theorem rotC_det_eq_one {hHat : EuclideanSpace ℝ (Fin 3)} (hσ : rotSigma hHat ≠ 0) :
    (rotC hHat).det = 1 := by
  have hω : rotOmega hHat ≠ 0 := rotOmega_ne_zero_of_rotSigma_ne_zero hσ
  rw [rotC_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_three]
  simp
  field_simp [hσ, hω]
  grind [rotSigma_sq hHat, rotOmega_sq hHat]

/-- `rotC hHat` bundled as an element of `Matrix.SpecialLinearGroup (Fin 3) ℝ`. -/
noncomputable def rotCSL (hHat : EuclideanSpace ℝ (Fin 3)) (hσ : rotSigma hHat ≠ 0) :
    Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨rotC hHat, rotC_det_eq_one hσ⟩

/-- Definitional unfolding of `Dynamics.InertialLLG.rotCSL`. -/
theorem rotCSL_def (hHat : EuclideanSpace ℝ (Fin 3)) (hσ : rotSigma hHat ≠ 0) :
    (rotCSL hHat hσ : Matrix (Fin 3) (Fin 3) ℝ) = rotC hHat := rfl

/-- Membership `rotC hHat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotC_mem_specialOrthogonalGroup {hHat : EuclideanSpace ℝ (Fin 3)}
    (hσ : rotSigma hHat ≠ 0) :
    rotC hHat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨rotC_mem_orthogonalGroup hσ, rotC_det_eq_one hσ⟩

/-- `rotC hHat` in `unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))`. -/
noncomputable def rotCUnitary (hHat : EuclideanSpace ℝ (Fin 3)) (hσ : rotSigma hHat ≠ 0) :
    unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  ⟨Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotC hHat),
    Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ))
      (rotC_mem_orthogonalGroup hσ)⟩

/-- Definitional unfolding of `Dynamics.InertialLLG.rotCUnitary`. -/
theorem rotCUnitary_def (hHat : EuclideanSpace ℝ (Fin 3)) (hσ : rotSigma hHat ≠ 0) :
    (rotCUnitary hHat hσ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotC hHat) := rfl

/-- Action of `rotCUnitary` on a vector in `EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =]
theorem rotCUnitary_apply (hHat : EuclideanSpace ℝ (Fin 3)) (hσ : rotSigma hHat ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (rotCUnitary hHat hσ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x =
      WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp x) :=
  rfl

/-- `rotCUnitary` lies in `TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3))`. -/
theorem rotC_mem_tauCeti_specialOrthogonalGroup (hHat : EuclideanSpace ℝ (Fin 3))
    (hσ : rotSigma hHat ≠ 0) :
    rotCUnitary hHat hσ ∈ TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3)) := by
  rw [TauCeti.mem_specialOrthogonalGroup_iff, rotCUnitary_def, Matrix.det_toEuclideanCLM,
    rotC_det_eq_one hσ]

/-- General `SO(3)` equivariance of the 3D Euclidean cross product, proved via the scalar
triple-product determinant (`EuclideanSpace.tripleProd_eq_det`). -/
theorem so3_cross_equivariant {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : S.det = 1)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.cross (WithLp.toLp 2 (S *ᵥ WithLp.ofLp u))
        (WithLp.toLp 2 (S *ᵥ WithLp.ofLp v)) =
      WithLp.toLp 2 (S *ᵥ WithLp.ofLp (u.cross v)) := by
  rw [Matrix.mem_orthogonalGroup_iff] at hSO
  ext i
  let ei : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hmat :
      Matrix.of ![WithLp.ofLp ei, S *ᵥ WithLp.ofLp u, S *ᵥ WithLp.ofLp v] =
        Matrix.of ![Sᵀ *ᵥ WithLp.ofLp ei, WithLp.ofLp u, WithLp.ofLp v] * Sᵀ := by
    ext r c
    have hrow :
        (Matrix.of ![Sᵀ *ᵥ WithLp.ofLp ei, WithLp.ofLp u, WithLp.ofLp v] * Sᵀ) r c =
          (S *ᵥ (Matrix.of ![Sᵀ *ᵥ WithLp.ofLp ei, WithLp.ofLp u, WithLp.ofLp v] r)) c := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hrow]
    fin_cases r
    · change WithLp.ofLp ei c = (S *ᵥ (Sᵀ *ᵥ WithLp.ofLp ei)) c
      rw [Matrix.mulVec_mulVec, hSO, Matrix.one_mulVec]
    · rfl
    · rfl
  have hinner (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, y⟫ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  calc
    WithLp.ofLp (EuclideanSpace.cross (WithLp.toLp 2 (S *ᵥ WithLp.ofLp u))
          (WithLp.toLp 2 (S *ᵥ WithLp.ofLp v))) i =
        ⟪ei, EuclideanSpace.cross (WithLp.toLp 2 (S *ᵥ WithLp.ofLp u))
          (WithLp.toLp 2 (S *ᵥ WithLp.ofLp v))⟫ :=
      (EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin 3) _ i).symm
    _ = Matrix.det (Matrix.of ![WithLp.ofLp ei, S *ᵥ WithLp.ofLp u, S *ᵥ WithLp.ofLp v]) :=
      EuclideanSpace.tripleProd_eq_det _ _ _
    _ = Matrix.det (Matrix.of ![Sᵀ *ᵥ WithLp.ofLp ei, WithLp.ofLp u, WithLp.ofLp v]) *
          (Sᵀ).det := by rw [hmat, Matrix.det_mul]
    _ = EuclideanSpace.tripleProd (WithLp.toLp 2 (Sᵀ *ᵥ WithLp.ofLp ei)) u v := by
      rw [← EuclideanSpace.tripleProd_eq_det, Matrix.det_transpose, hdet, mul_one]
    _ = (Sᵀ *ᵥ WithLp.ofLp ei) ⬝ᵥ WithLp.ofLp (u.cross v) := by
      rw [EuclideanSpace.tripleProd_def, hinner]
    _ = WithLp.ofLp ei ⬝ᵥ (S *ᵥ WithLp.ofLp (u.cross v)) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    _ = WithLp.ofLp (WithLp.toLp 2 (S *ᵥ WithLp.ofLp (u.cross v))) i := by
      rw [← hinner]
      exact EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin 3) _ i

/-- Cross-product equivariance specialized to `rotC hHat`. -/
theorem rotC_cross_equivariant {hHat : EuclideanSpace ℝ (Fin 3)} (hσ : rotSigma hHat ≠ 0)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.cross (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp u))
        (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp v)) =
      WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (u.cross v)) :=
  so3_cross_equivariant (rotC_mem_orthogonalGroup hσ) (rotC_det_eq_one hσ) u v

/-- Conjugation identity `Cᵀ * Γ * C = Λ(ω)`. -/
theorem rotC_transpose_mul_gammaMatrix_mul_rotC {hHat : EuclideanSpace ℝ (Fin 3)}
    (hσ : rotSigma hHat ≠ 0) :
    (rotC hHat)ᵀ * gammaMatrix hHat * rotC hHat = lambdaMatrix (rotOmega hHat) := by
  have hω : rotOmega hHat ≠ 0 := rotOmega_ne_zero_of_rotSigma_ne_zero hσ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotC_def, gammaMatrix_def, lambdaMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hσ, hω] <;>
    grind [rotSigma_sq hHat, rotOmega_sq hHat]

/-- Intertwining identity `Γ * C = C * Λ(ω)`. -/
theorem gammaMatrix_mul_rotC {hHat : EuclideanSpace ℝ (Fin 3)} (hσ : rotSigma hHat ≠ 0) :
    gammaMatrix hHat * rotC hHat = rotC hHat * lambdaMatrix (rotOmega hHat) := by
  calc
    gammaMatrix hHat * rotC hHat = 1 * (gammaMatrix hHat * rotC hHat) := (Matrix.one_mul _).symm
    _ = (rotC hHat * (rotC hHat)ᵀ) * (gammaMatrix hHat * rotC hHat) := by
      rw [rotC_mul_transpose_self hσ]
    _ = rotC hHat * ((rotC hHat)ᵀ * gammaMatrix hHat * rotC hHat) := by
      simp only [Matrix.mul_assoc]
    _ = rotC hHat * lambdaMatrix (rotOmega hHat) := by
      rw [rotC_transpose_mul_gammaMatrix_mul_rotC hσ]

/-- Appendix A complex diagonalizing matrix `\mathcal{M}`. -/
noncomputable def appMMatrix (hHat : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  let σ : ℂ := rotSigma hHat
  let ω : ℂ := rotOmega hHat
  let h1 : ℂ := hHat 0
  let h2 : ℂ := hHat 1
  let h3 : ℂ := hHat 2
  (Real.sqrt 2 * ω : ℂ)⁻¹ • Matrix.of
    ![![σ, σ, Real.sqrt 2 * h1],
      ![σ⁻¹ * (Complex.I * ω * h3 - h1 * h2), -(σ⁻¹ * (Complex.I * ω * h3 + h1 * h2)),
        Real.sqrt 2 * h2],
      ![-(σ⁻¹ * (Complex.I * ω * h2 + h1 * h3)), σ⁻¹ * (Complex.I * ω * h2 - h1 * h3),
        Real.sqrt 2 * h3]]

/-- Definitional unfolding of `Dynamics.InertialLLG.appMMatrix`. -/
theorem appMMatrix_def (hHat : EuclideanSpace ℝ (Fin 3)) :
    appMMatrix hHat = (Real.sqrt 2 * (rotOmega hHat : ℂ))⁻¹ • Matrix.of
      ![![(rotSigma hHat : ℂ), (rotSigma hHat : ℂ), (Real.sqrt 2 : ℂ) * hHat 0],
        ![(rotSigma hHat : ℂ)⁻¹ * (Complex.I * rotOmega hHat * hHat 2 - hHat 0 * hHat 1),
          -((rotSigma hHat : ℂ)⁻¹ * (Complex.I * rotOmega hHat * hHat 2 + hHat 0 * hHat 1)),
          (Real.sqrt 2 : ℂ) * hHat 1],
        ![-((rotSigma hHat : ℂ)⁻¹ * (Complex.I * rotOmega hHat * hHat 1 + hHat 0 * hHat 2)),
          (rotSigma hHat : ℂ)⁻¹ * (Complex.I * rotOmega hHat * hHat 1 - hHat 0 * hHat 2),
          (Real.sqrt 2 : ℂ) * hHat 2]] := rfl

/-- Appendix A complex-to-real unitary matrix `\mathcal{U}`. -/
noncomputable def appUMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.of
    ![![1, -Complex.I, 0],
      ![1, Complex.I, 0],
      ![0, 0, (Real.sqrt 2 : ℝ)]]

/-- Definitional unfolding of `Dynamics.InertialLLG.appUMatrix`. -/
theorem appUMatrix_def :
    appUMatrix = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.of
      ![![1, -Complex.I, 0], ![1, Complex.I, 0], ![0, 0, (Real.sqrt 2 : ℝ)]] := rfl

private lemma sqrt_two_complex_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma sqrt_two_complex_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

/-- Appendix A check: `\mathcal{M} ∈ U(3)`. -/
theorem appMMatrix_mem_unitaryGroup {hHat : EuclideanSpace ℝ (Fin 3)} (hσ : rotSigma hHat ≠ 0) :
    appMMatrix hHat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have hσc : (rotSigma hHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hωc : (rotOmega hHat : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rotOmega_ne_zero_of_rotSigma_ne_zero hσ)
  have hσ2 : (rotSigma hHat : ℂ) ^ 2 = (hHat 1 : ℂ) ^ 2 + (hHat 2 : ℂ) ^ 2 := by
    exact_mod_cast rotSigma_sq hHat
  have hω2 : (rotOmega hHat : ℂ) ^ 2 = (hHat 0 : ℂ) ^ 2 + (hHat 1 : ℂ) ^ 2 + (hHat 2 : ℂ) ^ 2 :=
    by exact_mod_cast rotOmega_sq hHat
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [appMMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofReal] <;>
    field_simp [hσc, hωc, sqrt_two_complex_ne_zero] <;>
    grind [sqrt_two_complex_sq, Complex.I_sq]

/-- Appendix A check: `\mathcal{U} ∈ U(3)`. -/
theorem appUMatrix_mem_unitaryGroup : appUMatrix ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [appUMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofReal] <;>
    field_simp [sqrt_two_complex_ne_zero] <;>
    grind [sqrt_two_complex_sq, Complex.I_sq]

/-- Appendix A diagonalization:
`\mathcal{M}^* \Gamma \mathcal{M} = \mathrm{diag}(-i\omega, i\omega, 0)`. -/
theorem appMMatrix_conjTranspose_mul_gamma_mul {hHat : EuclideanSpace ℝ (Fin 3)}
    (hσ : rotSigma hHat ≠ 0) :
    (appMMatrix hHat)ᴴ * (gammaMatrix hHat).map Complex.ofReal * appMMatrix hHat =
      Matrix.diagonal ![-Complex.I * rotOmega hHat, Complex.I * rotOmega hHat, 0] := by
  have hσc : (rotSigma hHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hωc : (rotOmega hHat : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rotOmega_ne_zero_of_rotSigma_ne_zero hσ)
  have hσ2 : (rotSigma hHat : ℂ) ^ 2 = (hHat 1 : ℂ) ^ 2 + (hHat 2 : ℂ) ^ 2 := by
    exact_mod_cast rotSigma_sq hHat
  have hω2 : (rotOmega hHat : ℂ) ^ 2 = (hHat 0 : ℂ) ^ 2 + (hHat 1 : ℂ) ^ 2 + (hHat 2 : ℂ) ^ 2 :=
    by exact_mod_cast rotOmega_sq hHat
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [appMMatrix_def, gammaMatrix_def, Matrix.mul_apply, Fin.sum_univ_three,
      Complex.conj_ofReal] <;>
    field_simp [hσc, hωc, sqrt_two_complex_ne_zero] <;>
    grind [sqrt_two_complex_sq, Complex.I_sq]

/-- Appendix A factorization `\mathcal{M} \mathcal{U} = C`. -/
theorem appMMatrix_mul_appUMatrix_eq_rotC (hHat : EuclideanSpace ℝ (Fin 3)) :
    appMMatrix hHat * appUMatrix = (rotC hHat).map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [appMMatrix_def, appUMatrix_def, rotC_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;>
    simp [sqrt_two_complex_sq, Complex.I_sq] <;>
    ring

/-! ### 3. Conjugated Anisotropy, Equilibria, and Rescaled/Rotated Equations -/

/-- Conjugated anisotropy matrix `E = Cᵀ * diagonal D * C`. -/
noncomputable def eMatrix (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (rotC hHat)ᵀ * Matrix.diagonal D * rotC hHat

/-- Definitional unfolding of `Dynamics.InertialLLG.eMatrix`. -/
theorem eMatrix_def (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    eMatrix hHat D = (rotC hHat)ᵀ * Matrix.diagonal D * rotC hHat := rfl

/-- Symmetry of `eMatrix hHat D`. -/
theorem eMatrix_isSymm (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    (eMatrix hHat D).IsSymm := by
  rw [Matrix.IsSymm, eMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Rescaled conjugated anisotropy matrix `Ê = (αHat⁻¹ * ηHat) • E`. -/
noncomputable def eHatMatrix (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (αHat⁻¹ * ηHat) • eMatrix hHat D

/-- Definitional unfolding of `Dynamics.InertialLLG.eHatMatrix`. -/
theorem eHatMatrix_def (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    eHatMatrix αHat ηHat hHat D = (αHat⁻¹ * ηHat) • eMatrix hHat D := rfl

/-- Symmetry of `eHatMatrix αHat ηHat hHat D`. -/
theorem eHatMatrix_isSymm (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) :
    (eHatMatrix αHat ηHat hHat D).IsSymm :=
  (eMatrix_isSymm hHat D).smul _

/-- Rescaled precession matrix `Λ̂ = lambdaMatrix (omegaHat αHat ηHat hHat)`. -/
noncomputable def lambdaHatMatrix (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  lambdaMatrix (omegaHat αHat ηHat hHat)

/-- Definitional unfolding of `Dynamics.InertialLLG.lambdaHatMatrix`. -/
theorem lambdaHatMatrix_def (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) :
    lambdaHatMatrix αHat ηHat hHat = lambdaMatrix (omegaHat αHat ηHat hHat) := rfl

/-- Repaired explicit matrix entries of `eMatrix hHat D`, fixing the
missing square on `hHat 0` in the `(0, 0)` numerator of `main.tex:450`. -/
theorem eMatrix_eq_explicit {hHat : EuclideanSpace ℝ (Fin 3)} (hσ : rotSigma hHat ≠ 0)
    (D : Fin 3 → ℝ) :
    eMatrix hHat D =
      let σ := rotSigma hHat
      let ω := rotOmega hHat
      let h1 := hHat 0
      let h2 := hHat 1
      let h3 := hHat 2
      let e00 := D 0 * σ ^ 2 / ω ^ 2 + h1 ^ 2 * (D 1 * h2 ^ 2 + D 2 * h3 ^ 2) / (σ ^ 2 * ω ^ 2)
      let e01 := h1 * h2 * h3 * (D 2 - D 1) / (σ ^ 2 * ω)
      let e02 := h1 * (D 0 * σ ^ 2 - D 1 * h2 ^ 2 - D 2 * h3 ^ 2) / (σ * ω ^ 2)
      let e11 := (D 1 * h3 ^ 2 + D 2 * h2 ^ 2) / σ ^ 2
      let e12 := -(h2 * h3 * (D 2 - D 1)) / (σ * ω)
      let e22 := (D 0 * h1 ^ 2 + D 1 * h2 ^ 2 + D 2 * h3 ^ 2) / ω ^ 2
      Matrix.of ![![e00, e01, e02], ![e01, e11, e12], ![e02, e12, e22]] := by
  have hω : rotOmega hHat ≠ 0 := rotOmega_ne_zero_of_rotSigma_ne_zero hσ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eMatrix_def, rotC_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hσ, hω] <;>
    grind [rotSigma_sq hHat, rotOmega_sq hHat]

/-- Erratum witness for `main.tex:450`: at `ĥ = (2, 1, 0)` and
`D = (0, 1, 0)`, the printed `(0, 0)` formula with un-squared `ĥ₁` yields `2/5`, whereas the
true `(eMatrix hHat D) 0 0` is `4/5`. -/
theorem erratum_eexplicit_entry00_witness :
    let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 0]
    let D : Fin 3 → ℝ := ![0, 1, 0]
    let printed00 :=
      D 0 * rotSigma hHat ^ 2 / rotOmega hHat ^ 2 +
        hHat 0 * (D 1 * hHat 1 ^ 2 + D 2 * hHat 2 ^ 2) /
          (rotSigma hHat ^ 2 * rotOmega hHat ^ 2)
    eMatrix hHat D 0 0 = 4 / 5 ∧ printed00 = 2 / 5 ∧ eMatrix hHat D 0 0 ≠ printed00 := by
  let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 0]
  let D : Fin 3 → ℝ := ![0, 1, 0]
  have hσ : rotSigma hHat = 1 := by simp [hHat, rotSigma_def]
  have hω2 : rotOmega hHat ^ 2 = 5 := by rw [rotOmega_sq]; norm_num [hHat]
  have hne : rotSigma hHat ≠ 0 := by rw [hσ]; norm_num
  have htrue : eMatrix hHat D 0 0 = 4 / 5 := by
    rw [eMatrix_eq_explicit hne]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, D, hσ]
    rw [hω2]
    norm_num [hHat]
  have hpr :
      D 0 * rotSigma hHat ^ 2 / rotOmega hHat ^ 2 +
          hHat 0 * (D 1 * hHat 1 ^ 2 + D 2 * hHat 2 ^ 2) /
            (rotSigma hHat ^ 2 * rotOmega hHat ^ 2) = 2 / 5 := by
    rw [hσ, hω2]
    norm_num [hHat, D]
  exact ⟨htrue, hpr, by rw [htrue, hpr]; norm_num⟩

/-- Initial equilibrium `x⁺ = Cᵀ e₁` in rotated coordinates. -/
noncomputable def xPlusCoord (hHat : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp (EuclideanSpace.basisFun (Fin 3) ℝ 0))

/-- Target equilibrium `x⁻ = Cᵀ (-e₁)` in rotated coordinates. -/
noncomputable def xMinusCoord (hHat : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp (-(EuclideanSpace.basisFun (Fin 3) ℝ 0)))

/-- Repaired formula `x⁺ = ω⁻¹ • ![σ, 0, +hHat 0]`. -/
theorem xPlusCoord_eq (hHat : EuclideanSpace ℝ (Fin 3)) :
    xPlusCoord hHat = (rotOmega hHat)⁻¹ • WithLp.toLp 2 ![rotSigma hHat, 0, hHat 0] := by
  ext i
  fin_cases i <;> simp [xPlusCoord, rotC_def]

/-- Repaired formula `x⁻ = ω⁻¹ • ![-σ, 0, -hHat 0]`. -/
theorem xMinusCoord_eq (hHat : EuclideanSpace ℝ (Fin 3)) :
    xMinusCoord hHat = (rotOmega hHat)⁻¹ • WithLp.toLp 2 ![-(rotSigma hHat), 0, -(hHat 0)] := by
  ext i
  fin_cases i <;> simp [xMinusCoord, rotC_def, Matrix.mulVec_neg]

/-- Erratum witness for `main.tex:487, 491`: at `ĥ = (1, 1, 0)`, the third coordinates of
`x⁺ = Cᵀ e₁` and `x⁻ = Cᵀ (-e₁)` are `+(√2)⁻¹` and `-(√2)⁻¹`, opposite to the paper's signs. -/
theorem erratum_ic_illg_final_sign_witness :
    let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    xPlusCoord hHat 2 ≠ -((rotOmega hHat)⁻¹ * hHat 0) ∧
      xMinusCoord hHat 2 ≠ (rotOmega hHat)⁻¹ * hHat 0 := by
  dsimp only
  have hωpos : 0 < rotOmega (WithLp.toLp 2 ![1, 1, 0]) := rotOmega_pos (by simp)
  rw [xPlusCoord_eq, xMinusCoord_eq]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
    PiLp.smul_apply, Matrix.cons_val, smul_eq_mul, mul_one, ne_eq, mul_neg]
  exact ⟨by linarith [inv_pos.mpr hωpos], by linarith [inv_pos.mpr hωpos]⟩

/-- Pointwise physical rescaled equation (, `main.tex:377`):
`ε v = hHat × m + ε (m × D m) + ε³ αHat (m × v) + ε³ ηHat (m × a)`. -/
def IsPhysicalRescaledILLGPointwise (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε : ℝ) (m v a : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ε • v =
    hHat.cross m +
      ε • m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) +
      (ε ^ 3 * αHat) • m.cross v +
      (ε ^ 3 * ηHat) • m.cross a

/-- Definitional unfolding of `Dynamics.InertialLLG.IsPhysicalRescaledILLGPointwise`. -/
theorem isPhysicalRescaledILLGPointwise_def (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε : ℝ) (m v a : EuclideanSpace ℝ (Fin 3)) :
    IsPhysicalRescaledILLGPointwise hHat D αHat ηHat ε m v a =
      (ε • v =
        hHat.cross m +
          ε • m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) +
          (ε ^ 3 * αHat) • m.cross v +
          (ε ^ 3 * ηHat) • m.cross a) := rfl

/-- Characterization of `Dynamics.InertialLLG.IsPhysicalRescaledILLGPointwise`. -/
@[simp, grind =]
theorem isPhysicalRescaledILLGPointwise_iff (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε : ℝ) (m v a : EuclideanSpace ℝ (Fin 3)) :
    IsPhysicalRescaledILLGPointwise hHat D αHat ηHat ε m v a ↔
      ε • v =
        hHat.cross m +
          ε • m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) +
          (ε ^ 3 * αHat) • m.cross v +
          (ε ^ 3 * ηHat) • m.cross a := Iff.rfl

/-- Repaired pointwise time-rescaled equation (, `main.tex:386` without the
spurious `α̂` in front of `m × D m`):
`m'' × m + m' = ε η̂ (hHat × m) + ε² (η̂ (m × D m) + α̂ (m × m'))`. -/
def IsRescaledILLGPointwise (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε : ℝ) (m m' m'' : EuclideanSpace ℝ (Fin 3)) : Prop :=
  m''.cross m + m' =
    (ε * ηHat) • hHat.cross m +
      ε ^ 2 •
        (ηHat • m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) +
          αHat • m.cross m')

/-- Definitional unfolding of `Dynamics.InertialLLG.IsRescaledILLGPointwise`. -/
theorem isRescaledILLGPointwise_def (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε : ℝ) (m m' m'' : EuclideanSpace ℝ (Fin 3)) :
    IsRescaledILLGPointwise hHat D αHat ηHat ε m m' m'' =
      (m''.cross m + m' =
        (ε * ηHat) • hHat.cross m +
          ε ^ 2 •
            (ηHat • m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) +
              αHat • m.cross m')) := rfl

/-- Characterization of `Dynamics.InertialLLG.IsRescaledILLGPointwise`. -/
@[simp, grind =]
theorem isRescaledILLGPointwise_iff (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε : ℝ) (m m' m'' : EuclideanSpace ℝ (Fin 3)) :
    IsRescaledILLGPointwise hHat D αHat ηHat ε m m' m'' ↔
      m''.cross m + m' =
        (ε * ηHat) • hHat.cross m +
          ε ^ 2 •
            (ηHat • m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) +
              αHat • m.cross m') := Iff.rfl

/-- General matrix form of the rotated iLLG equation:
`x'' × x + x' = μ Λ(ωHat) x + μ² (x × EHat x + x × x')`. -/
def IsRotILLGMatrixPointwise (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (x x' x'' : EuclideanSpace ℝ (Fin 3)) : Prop :=
  x''.cross x + x' =
    μ • WithLp.toLp 2 (lambdaMatrix ωHat *ᵥ WithLp.ofLp x) +
      μ ^ 2 • (x.cross (WithLp.toLp 2 (EHat *ᵥ WithLp.ofLp x)) + x.cross x')

/-- Definitional unfolding of `Dynamics.InertialLLG.IsRotILLGMatrixPointwise`. -/
theorem isRotILLGMatrixPointwise_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (x x' x'' : EuclideanSpace ℝ (Fin 3)) :
    IsRotILLGMatrixPointwise ωHat EHat μ x x' x'' =
      (x''.cross x + x' =
        μ • WithLp.toLp 2 (lambdaMatrix ωHat *ᵥ WithLp.ofLp x) +
          μ ^ 2 • (x.cross (WithLp.toLp 2 (EHat *ᵥ WithLp.ofLp x)) + x.cross x')) := rfl

/-- Characterization of `Dynamics.InertialLLG.IsRotILLGMatrixPointwise`. -/
@[simp, grind =]
theorem isRotILLGMatrixPointwise_iff (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (x x' x'' : EuclideanSpace ℝ (Fin 3)) :
    IsRotILLGMatrixPointwise ωHat EHat μ x x' x'' ↔
      x''.cross x + x' =
        μ • WithLp.toLp 2 (lambdaMatrix ωHat *ᵥ WithLp.ofLp x) +
          μ ^ 2 • (x.cross (WithLp.toLp 2 (EHat *ᵥ WithLp.ofLp x)) + x.cross x') := Iff.rfl

/-- Rotated final iLLG equation for `(αHat, ηHat, hHat, D, μ)`. -/
def IsRotILLGPointwise (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (μ : ℝ) (x x' x'' : EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsRotILLGMatrixPointwise (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) μ x x' x''

/-- Definitional unfolding of `Dynamics.InertialLLG.IsRotILLGPointwise`. -/
theorem isRotILLGPointwise_def (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (μ : ℝ) (x x' x'' : EuclideanSpace ℝ (Fin 3)) :
    IsRotILLGPointwise αHat ηHat hHat D μ x x' x'' =
      IsRotILLGMatrixPointwise (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D)
        μ x x' x'' := rfl

/-- Characterization of `Dynamics.InertialLLG.IsRotILLGPointwise`. -/
@[simp, grind =]
theorem isRotILLGPointwise_iff (αHat ηHat : ℝ) (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (μ : ℝ) (x x' x'' : EuclideanSpace ℝ (Fin 3)) :
    IsRotILLGPointwise αHat ηHat hHat D μ x x' x'' ↔
      x''.cross x + x' =
        μ • WithLp.toLp 2 (lambdaHatMatrix αHat ηHat hHat *ᵥ WithLp.ofLp x) +
          μ ^ 2 •
            (x.cross (WithLp.toLp 2 (eHatMatrix αHat ηHat hHat D *ᵥ WithLp.ofLp x)) +
              x.cross x') := Iff.rfl

/-- Pointwise equivalence between physical rescaled iLLG and repaired
time-rescaled iLLG under `v = (ηHat * ε²)⁻¹ • m'` and
`a = (ηHat * ε²)⁻¹ ^ 2 • m''`. -/
theorem physicalRescaled_iff_rescaledILLG {hHat : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {αHat ηHat ε : ℝ} (hη : ηHat ≠ 0) (hε : ε ≠ 0) (m m' m'' : EuclideanSpace ℝ (Fin 3)) :
    IsPhysicalRescaledILLGPointwise hHat D αHat ηHat ε m
        ((ηHat * ε ^ 2)⁻¹ • m') (((ηHat * ε ^ 2)⁻¹) ^ 2 • m'') ↔
      IsRescaledILLGPointwise hHat D αHat ηHat ε m m' m'' := by
  have hηε : ε * ηHat ≠ 0 := mul_ne_zero hε hη
  have h1 : ε * (ηHat * ε ^ 2)⁻¹ = (ε * ηHat)⁻¹ := by field_simp [hη, hε]
  have h2 : ε ^ 3 * αHat * (ηHat * ε ^ 2)⁻¹ = (ε * ηHat)⁻¹ * (ε ^ 2 * αHat) := by
    field_simp [hη, hε]
  have h3 : ε ^ 3 * ηHat * ((ηHat * ε ^ 2)⁻¹) ^ 2 = (ε * ηHat)⁻¹ := by field_simp [hη, hε]
  have h4 : (ε * ηHat)⁻¹ * (ε * ηHat) = 1 := inv_mul_cancel₀ hηε
  have h5 : (ε * ηHat)⁻¹ * (ε ^ 2 * ηHat) = ε := by field_simp [hη, hε]
  rw [isPhysicalRescaledILLGPointwise_iff, isRescaledILLGPointwise_iff,
    EuclideanSpace.cross_smul_right, EuclideanSpace.cross_smul_right, smul_smul, smul_smul,
    smul_smul, h1, h2, h3]
  have heq :
      (ε * ηHat)⁻¹ • m' =
          hHat.cross m + ε • m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) +
            ((ε * ηHat)⁻¹ * (ε ^ 2 * αHat)) • m.cross m' + (ε * ηHat)⁻¹ • m.cross m'' ↔
        (ε * ηHat)⁻¹ • (m''.cross m + m') =
          (ε * ηHat)⁻¹ • ((ε * ηHat) • hHat.cross m +
            ε ^ 2 • (ηHat • m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) +
              αHat • m.cross m')) := by
    simp only [EuclideanSpace.cross_anticomm m'' m, smul_add, smul_neg, smul_smul, h4, h5,
      one_smul]
    constructor <;> intro h
    · rw [h]; abel
    · calc
        (ε * ηHat)⁻¹ • m' =
            ((ε * ηHat)⁻¹ • m''.cross m + (ε * ηHat)⁻¹ • m') +
              -((ε * ηHat)⁻¹ • m''.cross m) := by abel
        _ = _ := by rw [h]; abel
  rw [heq]
  exact ⟨fun h ↦ smul_right_injective _ (inv_ne_zero hηε) h,
    fun h ↦ congrArg ((ε * ηHat)⁻¹ • ·) h⟩

/-- Pointwise equivalence between repaired time-rescaled iLLG and
rotated final iLLG under `m = rotC *ᵥ x`, `m' = rotC *ᵥ x'`,
`m'' = rotC *ᵥ x''`. -/
theorem rotC_cross_rescaled_illg_iff {hHat : EuclideanSpace ℝ (Fin 3)} (hσ : rotSigma hHat ≠ 0)
    {D : Fin 3 → ℝ} {αHat ηHat ε : ℝ} (hα : 0 < αHat)
    {m m' m'' x x' x'' : EuclideanSpace ℝ (Fin 3)}
    (hm : m = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp x))
    (hm' : m' = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp x'))
    (hm'' : m'' = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp x'')) :
    IsRescaledILLGPointwise hHat D αHat ηHat ε m m' m'' ↔
      IsRotILLGPointwise αHat ηHat hHat D (muParam αHat ε) x x' x'' := by
  have hC_mul := rotC_mul_transpose_self hσ
  have hC_tmul := rotC_transpose_mul_self hσ
  have hC_inj : Function.Injective (fun u : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp u)) := by
    intro u v huv
    have h1 := congrArg (fun w ↦ WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp w)) huv
    simpa [Matrix.mulVec_mulVec, hC_tmul] using h1
  have hL : hHat.cross m =
      WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp
        (WithLp.toLp 2 (lambdaMatrix (rotOmega hHat) *ᵥ WithLp.ofLp x))) := by
    rw [cross_eq_mulVec_gammaMatrix, hm]
    apply congrArg (WithLp.toLp 2)
    simp only [Matrix.mulVec_mulVec, gammaMatrix_mul_rotC hσ]
  have hD : WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m) =
      WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp
        (WithLp.toLp 2 (eMatrix hHat D *ᵥ WithLp.ofLp x))) := by
    rw [hm]
    apply congrArg (WithLp.toLp 2)
    simp only [eMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hC_mul, Matrix.one_mul]
  have hcross1 : m''.cross m = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x''.cross x)) := by
    rw [hm'', hm]; exact rotC_cross_equivariant hσ x'' x
  have hcross2 : m.cross m' = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x.cross x')) := by
    rw [hm, hm']; exact rotC_cross_equivariant hσ x x'
  have hcross3 : m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) =
      WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp
        (x.cross (WithLp.toLp 2 (eMatrix hHat D *ᵥ WithLp.ofLp x)))) := by
    rw [hD, hm]
    exact rotC_cross_equivariant hσ x (WithLp.toLp 2 (eMatrix hHat D *ᵥ WithLp.ofLp x))
  have hlin_add (a b : EuclideanSpace ℝ (Fin 3)) :
      WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp a) + WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp b) =
        WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (a + b)) := by ext i; simp [Matrix.mulVec_add]
  have hlin_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
      c • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp a) =
        WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (c • a)) := by ext i; simp [Matrix.mulVec_smul]
  have hμ_sq : muParam αHat ε ^ 2 = αHat * ε ^ 2 := muParam_sq hα.le ε
  have hμ_ω : muParam αHat ε • WithLp.toLp 2 (lambdaHatMatrix αHat ηHat hHat *ᵥ WithLp.ofLp x) =
      (ε * ηHat) • WithLp.toLp 2 (lambdaMatrix (rotOmega hHat) *ᵥ WithLp.ofLp x) := by
    ext i
    fin_cases i <;>
      simp [lambdaHatMatrix_def, lambdaMatrix_def, dotProduct, Fin.sum_univ_three, ← mul_assoc,
        muParam_mul_omegaHat hα]
  have hμ_E : muParam αHat ε ^ 2 •
        x.cross (WithLp.toLp 2 (eHatMatrix αHat ηHat hHat D *ᵥ WithLp.ofLp x)) =
      (ε ^ 2 * ηHat) • x.cross (WithLp.toLp 2 (eMatrix hHat D *ᵥ WithLp.ofLp x)) := by
    rw [eHatMatrix_def, Matrix.smul_mulVec]
    have hsm : WithLp.toLp 2 ((αHat⁻¹ * ηHat) • (eMatrix hHat D *ᵥ WithLp.ofLp x)) =
        (αHat⁻¹ * ηHat) • WithLp.toLp 2 (eMatrix hHat D *ᵥ WithLp.ofLp x) := rfl
    rw [hsm, EuclideanSpace.cross_smul_right, smul_smul, hμ_sq]
    congr 1
    field_simp [hα.ne']
  rw [isRescaledILLGPointwise_iff, isRotILLGPointwise_iff, hcross1, hcross3, hcross2, hL, hm',
    hlin_smul, hlin_smul, hlin_smul, hlin_add, hlin_add, hlin_smul, hlin_add]
  have hrhs :
      (ε * ηHat) • WithLp.toLp 2 (lambdaMatrix (rotOmega hHat) *ᵥ WithLp.ofLp x) +
          ε ^ 2 • (ηHat • x.cross (WithLp.toLp 2 (eMatrix hHat D *ᵥ WithLp.ofLp x)) +
            αHat • x.cross x') =
        muParam αHat ε • WithLp.toLp 2 (lambdaHatMatrix αHat ηHat hHat *ᵥ WithLp.ofLp x) +
          muParam αHat ε ^ 2 •
            (x.cross (WithLp.toLp 2 (eHatMatrix αHat ηHat hHat D *ᵥ WithLp.ofLp x)) +
              x.cross x') := by
    rw [hμ_ω]
    conv_rhs => rw [smul_add]
    rw [hμ_E, smul_add, smul_smul, smul_smul, hμ_sq]
    module
  rw [hrhs]
  exact hC_inj.eq_iff

/-- ODE chain-rule equivalence connecting a physical trajectory `mPhys` solving
`IsPhysicalRescaledILLGPointwise` to
`mτ τ = mPhys (physicalTimeOfTau ηHat ε τ)` solving `IsRescaledILLGPointwise` and `xτ τ = Cᵀ *ᵥ
mτ τ` solving `IsRotILLGPointwise`. -/
theorem ode_physical_rescaled_rotated_equiv {hHat : EuclideanSpace ℝ (Fin 3)}
    (hσ : rotSigma hHat ≠ 0) {D : Fin 3 → ℝ} {αHat ηHat ε : ℝ} (hα : 0 < αHat)
    (hη : ηHat ≠ 0) (hε : ε ≠ 0)
    {mPhys vPhys : ℝ → EuclideanSpace ℝ (Fin 3)} {a : EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hm : HasDerivAt mPhys (vPhys (physicalTimeOfTau ηHat ε τ)) (physicalTimeOfTau ηHat ε τ))
    (hv : HasDerivAt vPhys a (physicalTimeOfTau ηHat ε τ)) :
    let mτ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ mPhys (physicalTimeOfTau ηHat ε s)
    let vτ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (ηHat * ε ^ 2) • vPhys (physicalTimeOfTau ηHat ε s)
    let xτ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp (mτ s))
    let v := vPhys (physicalTimeOfTau ηHat ε τ)
    let m' := (ηHat * ε ^ 2) • v
    let m'' := (ηHat * ε ^ 2) ^ 2 • a
    let x' := WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp m')
    let x'' := WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp m'')
    HasDerivAt mτ m' τ ∧ HasDerivAt vτ m'' τ ∧ HasDerivAt xτ x' τ ∧
      (IsPhysicalRescaledILLGPointwise hHat D αHat ηHat ε (mτ τ) v a ↔
        IsRescaledILLGPointwise hHat D αHat ηHat ε (mτ τ) m' m'') ∧
      (IsRescaledILLGPointwise hHat D αHat ηHat ε (mτ τ) m' m'' ↔
        IsRotILLGPointwise αHat ηHat hHat D (muParam αHat ε) (xτ τ) x' x'') := by
  have hC_mul := rotC_mul_transpose_self hσ
  have ht : HasDerivAt (physicalTimeOfTau ηHat ε) (ηHat * ε ^ 2) τ := by
    change HasDerivAt (fun s : ℝ ↦ ηHat * ε ^ 2 * s) (ηHat * ε ^ 2) τ
    simpa using (hasDerivAt_id τ).const_mul (ηHat * ε ^ 2)
  have hmτ : HasDerivAt (fun s ↦ mPhys (physicalTimeOfTau ηHat ε s))
      ((ηHat * ε ^ 2) • vPhys (physicalTimeOfTau ηHat ε τ)) τ :=
    hm.scomp τ ht
  have hvτ : HasDerivAt (fun s ↦ (ηHat * ε ^ 2) • vPhys (physicalTimeOfTau ηHat ε s))
      ((ηHat * ε ^ 2) ^ 2 • a) τ := by
    have hcomp := (hv.scomp τ ht).const_smul (ηHat * ε ^ 2)
    rw [smul_smul, ← sq] at hcomp
    exact hcomp
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotC hHat)ᵀ
  have hxτ : HasDerivAt (fun s ↦ WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp
        (mPhys (physicalTimeOfTau ηHat ε s))))
      (WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ
        WithLp.ofLp ((ηHat * ε ^ 2) • vPhys (physicalTimeOfTau ηHat ε τ)))) τ :=
    L.hasFDerivAt.comp_hasDerivAt τ hmτ
  have heq1 : IsPhysicalRescaledILLGPointwise hHat D αHat ηHat ε
      (mPhys (physicalTimeOfTau ηHat ε τ)) (vPhys (physicalTimeOfTau ηHat ε τ)) a ↔
      IsRescaledILLGPointwise hHat D αHat ηHat ε (mPhys (physicalTimeOfTau ηHat ε τ))
        ((ηHat * ε ^ 2) • vPhys (physicalTimeOfTau ηHat ε τ)) ((ηHat * ε ^ 2) ^ 2 • a) := by
    have hne : ηHat * ε ^ 2 ≠ 0 := mul_ne_zero hη (pow_ne_zero 2 hε)
    have hv_id : (ηHat * ε ^ 2)⁻¹ • ((ηHat * ε ^ 2) • vPhys (physicalTimeOfTau ηHat ε τ)) =
        vPhys (physicalTimeOfTau ηHat ε τ) := inv_smul_smul₀ hne _
    have ha_id : ((ηHat * ε ^ 2)⁻¹) ^ 2 • ((ηHat * ε ^ 2) ^ 2 • a) = a := by
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_smul]
    have h := physicalRescaled_iff_rescaledILLG (hHat := hHat) (D := D) (αHat := αHat) hη hε
      (mPhys (physicalTimeOfTau ηHat ε τ))
      ((ηHat * ε ^ 2) • vPhys (physicalTimeOfTau ηHat ε τ)) ((ηHat * ε ^ 2) ^ 2 • a)
    rwa [hv_id, ha_id] at h
  have hback (w : EuclideanSpace ℝ (Fin 3)) :
      w = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp
        (WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp w))) := by
    simp [Matrix.mulVec_mulVec, hC_mul]
  exact ⟨hmτ, hvτ, hxτ, heq1, rotC_cross_rescaled_illg_iff hσ hα (hback _) (hback _) (hback _)⟩

/-- Erratum witness for `main.tex:386`: the extraneous factor `αHat`
in `ηHat * αHat * (m × D m)` violates equivalence with `eq:illg_two` and `eq:illg_four`. -/
theorem erratum_illg_three_alpha_witness :
    let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 5 / 3, 0]
    let D : Fin 3 → ℝ := ![0, 25 / 12, 0]
    let m : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 4 / 5, 0]
    let αHat : ℝ := 2
    let ηHat : ℝ := 1
    let ε : ℝ := 1
    let printedRHS :=
      (ε * ηHat) • hHat.cross m +
        ε ^ 2 •
          ((ηHat * αHat) • m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) +
            αHat • m.cross 0)
    IsHypOneNonDegenerate hHat ∧ ‖m‖ = 1 ∧
      IsPhysicalRescaledILLGPointwise hHat D αHat ηHat ε m 0 0 ∧
      IsRescaledILLGPointwise hHat D αHat ηHat ε m 0 0 ∧
      ((0 : EuclideanSpace ℝ (Fin 3)).cross m + 0 ≠ printedRHS) := by
  let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 5 / 3, 0]
  let D : Fin 3 → ℝ := ![0, 25 / 12, 0]
  let m : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 4 / 5, 0]
  have hnd : IsHypOneNonDegenerate hHat := Or.inl (by simp [hHat])
  have hnorm : ‖m‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg m) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    norm_num [m]
  have hcross1 : hHat.cross m = WithLp.toLp 2 ![0, 0, -1] := by
    ext i
    fin_cases i <;> simp [hHat, m, EuclideanSpace.ofLp_cross, cross_apply]
  have hcross2 : m.cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp m)) =
      WithLp.toLp 2 ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp [D, m, EuclideanSpace.ofLp_cross, cross_apply, Matrix.mulVec_diagonal]
    norm_num
  refine ⟨hnd, hnorm, ?_, ?_, ?_⟩
  · rw [isPhysicalRescaledILLGPointwise_iff, hcross1, hcross2]
    ext i; fin_cases i <;> simp
  · rw [isRescaledILLGPointwise_iff, hcross1, hcross2]
    ext i; fin_cases i <;> simp
  · intro heq
    rw [hcross1, hcross2] at heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    simp at h2
    norm_num at h2

end Dynamics.InertialLLG
