module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriramkrishnan Muralikrishnan, Robert
   Speck, "Error Analysis and Parallel Scaling Study of a Parareal Parallel-in-Time Integration
   Algorithm for Particle-in-Fourier Schemes", arXiv:2407.00485,
   https://arxiv.org/abs/2407.00485, DOI: https://doi.org/10.1137/24m1673097. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00485.ParticleOperators
public import Papers.arxiv_2407_00485.VlasovBenchmarks

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuous Vlasov–Poisson Characteristics and the Cardinal B-Spline Hierarchy

Formalization under standard Lean axioms of the continuous 3D-3V Vlasov–Poisson differential
residual and characteristic phase-space conservation law, the general order-`m` cardinal B-spline
convolution hierarchy and its exact 1D/3D analytical Fourier transforms, the Particle-in-Fourier
charge-scatter integral identity, the periodized real-space B-spline Particle-in-Cell deposition
matrix, and the fourth-order low-frequency spectral match between order-7 B-splines at spacing `h`
and cloud-in-cell (`m = 1`) B-splines at spacing `2h` from Sections 2, 3, 5.3, and 6.3.1 of
Muralikrishnan and Speck, *Error Analysis and Parallel Scaling Study of a Parareal
Parallel-in-Time Integration Algorithm for Particle-in-Fourier Schemes* (`arXiv:2407.00485`).

## Main declarations

- **Continuous Vlasov–Poisson PDE residual and characteristic conservation
  (`VlasovPoisson` namespace)**:
  `VlasovPoisson.vlasovResidual`, `VlasovPoisson.IsSelfConsistentElectrostatic`,
  `VlasovPoisson.isSelfConsistentElectrostatic_iff_mul`,
  `VlasovPoisson.isSelfConsistentElectrostatic_landauDampingInitDist_zero`,
  `VlasovPoisson.vlasovResidual_landauDampingInitDist_zero`,
  `VlasovPoisson.exists_ne_zero_isSelfConsistentElectrostatic_twoStreamInitDist`,
  `VlasovPoisson.exists_not_isSelfConsistentElectrostatic`,
  `VlasovPoisson.hasDerivAt_along_lorentzCharacteristic`, and
  `VlasovPoisson.eq_along_lorentzCharacteristic_of_vlasovResidual_eq_zero`.
- **Cardinal B-spline convolution hierarchy and exact 3D Fourier transform
  (`ParticleInFourier` namespace)**:
  `ParticleInFourier.cardinalBSpline`, `ParticleInFourier.cardinalBSpline3D`,
  `ParticleInFourier.cardinalBSpline_one_eq_cicBasis1D`,
  `ParticleInFourier.cardinalBSpline3D_one_eq_cicShape3D`,
  `ParticleInFourier.not_continuousAt_cardinalBSpline_zero`,
  `ParticleInFourier.lipschitzWith_cardinalBSpline_succ`,
  `ParticleInFourier.cardinalBSpline_nonneg`,
  `ParticleInFourier.cardinalBSpline_eq_zero_of_abs_gt`,
  `ParticleInFourier.cardinalBSpline_le_one`,
  `ParticleInFourier.integrable_cardinalBSpline`,
  `ParticleInFourier.hasDerivAt_cardinalBSpline_add_two`,
  `ParticleInFourier.lipschitzWith_deriv_cardinalBSpline_add_two`,
  `ParticleInFourier.contDiff_cardinalBSpline_add_two`,
  `ParticleInFourier.fourier_cardinalBSpline`,
  `ParticleInFourier.integral_cardinalBSpline`,
  `ParticleInFourier.integrable_cardinalBSpline3D`,
  `ParticleInFourier.fourier_cardinalBSpline3D_eq_bsplineFourierWeight`,
  `ParticleInFourier.integral_cardinalBSpline3D`, and
  `ParticleInFourier.fourier_macroParticleDensity_eq_pifScatter`.
- **Periodized B-spline PIC deposition and higher-order spectral matching
  (`ParticleInFourier` namespace)**:
  `ParticleInFourier.periodicBSpline1D`, `ParticleInFourier.periodicBSpline3D`,
  `ParticleInFourier.picBSplineGridMatrix`,
  `ParticleInFourier.picBSplineGridMatrix_one_zero_eq_picZeroGridMatrix`,
  `ParticleInFourier.not_continuous_picBSplineGridMatrix_zero`,
  `ParticleInFourier.exists_lipschitzWith_picBSplineGridMatrix_succ`,
  `ParticleInFourier.exists_lipschitzWith_picMatrix_picBSplineGridMatrix_succ`,
  `ParticleInFourier.card_mode3D_mul_eight`, and
  `ParticleInFourier.abs_bsplineFourierWeight_seven_sub_one_two_mul_le`.

## Source correspondence

- Section 2 (`parapif.tex`, lines 160--196): `\eqnlab{Vlasov}` (`vlasovResidual`,
  `hasDerivAt_along_lorentzCharacteristic`,
  `eq_along_lorentzCharacteristic_of_vlasovResidual_eq_zero`), `\eqnlab{potential}`
  (`IsSelfConsistentElectrostatic`), and `\eqnlab{velposPIF}`.
- Section 3 (`parapif.tex`, lines 202--214): `\eqnlab{scatter_pif}` (`cardinalBSpline`,
  `cardinalBSpline3D`, `fourier_cardinalBSpline`,
  `fourier_cardinalBSpline3D_eq_bsplineFourierWeight`,
  `fourier_macroParticleDensity_eq_pifScatter`).
- Section 5.3 (`parapif.tex`, lines 366--378): `\eqnlab{ppic}` (`periodicBSpline1D`,
  `periodicBSpline3D`, `picBSplineGridMatrix`,
  `picBSplineGridMatrix_one_zero_eq_picZeroGridMatrix`,
  `not_continuous_picBSplineGridMatrix_zero`, `exists_lipschitzWith_picBSplineGridMatrix_succ`).
- Section 6.3.1 (`parapif.tex`, lines 683--699): coarse grid reduction by a factor of `8`
  (`card_mode3D_mul_eight`) and fourth-order spectral match between order-7 B-splines at mesh `h`
  and linear B-splines at mesh `2h` (`abs_bsplineFourierWeight_seven_sub_one_two_mul_le`).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set WithLp
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2407_00485

/-! ### 1. Continuous Vlasov–Poisson PDE Residual and Characteristic Conservation -/

namespace VlasovPoisson

/-- Differential residual of the 3D-3V Vlasov kinetic equation
`∂_t f + v · ∇_x f + ((q_e / m_e) (E_sc + E_ext + v × B_ext)) · ∇_v f` at `(t, x, v)`. -/
noncomputable def vlasovResidual (q_e m_e : ℝ)
    (E_sc : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  deriv (fun τ ↦ f τ x v) t + fderiv ℝ (fun y ↦ f t y v) x v +
    fderiv ℝ (fun w ↦ f t x w) v (lorentzAccel q_e m_e (E_sc t x + E_ext x) B_ext v)

theorem vlasovResidual_def (q_e m_e : ℝ)
    (E_sc : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    vlasovResidual q_e m_e E_sc E_ext B_ext f t x v =
      deriv (fun τ ↦ f τ x v) t + fderiv ℝ (fun y ↦ f t y v) x v +
        fderiv ℝ (fun w ↦ f t x w) v (lorentzAccel q_e m_e (E_sc t x + E_ext x) B_ext v) := by rfl

@[simp, grind =]
theorem vlasovResidual_zero_dist (q_e m_e : ℝ)
    (E_sc : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    vlasovResidual q_e m_e E_sc E_ext B_ext 0 t x v = 0 := by simp [vlasovResidual_def]

@[simp]
theorem vlasovResidual_const (q_e m_e : ℝ)
    (E_sc : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (B_ext : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    vlasovResidual q_e m_e E_sc E_ext B_ext (fun _ _ _ ↦ c) t x v = 0 := by
  simp [vlasovResidual_def]

/-- Electrostatic Poisson coupling between a 3D-3V phase-space distribution `f`, scalar potential
`ϕ`, and self-consistent electric field `E_sc`: `E_sc = -∇ϕ` and `∇ · E_sc = ρ / ε₀` with net
space-charge density `ρ = netChargeDensity q_e L f`. -/
def IsSelfConsistentElectrostatic (ε₀ q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ x h : EuclideanSpace ℝ (Fin 3), fderiv ℝ ϕ x h = -⟪E_sc x, h⟫_ℝ) ∧
    ∀ x : EuclideanSpace ℝ (Fin 3),
      (∑ d : Fin 3, fderiv ℝ (fun y ↦ E_sc y d) x (EuclideanSpace.single d 1)) =
        netChargeDensity q_e L f x / ε₀

theorem isSelfConsistentElectrostatic_def (ε₀ q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsSelfConsistentElectrostatic ε₀ q_e L f ϕ E_sc =
      ((∀ x h : EuclideanSpace ℝ (Fin 3), fderiv ℝ ϕ x h = -⟪E_sc x, h⟫_ℝ) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          (∑ d : Fin 3, fderiv ℝ (fun y ↦ E_sc y d) x (EuclideanSpace.single d 1)) =
            netChargeDensity q_e L f x / ε₀) := by rfl

@[simp, grind =]
theorem isSelfConsistentElectrostatic_iff (ε₀ q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsSelfConsistentElectrostatic ε₀ q_e L f ϕ E_sc ↔
      (∀ x h : EuclideanSpace ℝ (Fin 3), fderiv ℝ ϕ x h = -⟪E_sc x, h⟫_ℝ) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          (∑ d : Fin 3, fderiv ℝ (fun y ↦ E_sc y d) x (EuclideanSpace.single d 1)) =
            netChargeDensity q_e L f x / ε₀ := Iff.rfl

/-- For nonzero permittivity `ε₀`, `IsSelfConsistentElectrostatic` is equivalent to the
division-free Gauss law `ε₀ * (∇ · E_sc)(x) = netChargeDensity q_e L f x` paired with
`E_sc = -∇ϕ`. -/
theorem isSelfConsistentElectrostatic_iff_mul {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) (q_e L : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsSelfConsistentElectrostatic ε₀ q_e L f ϕ E_sc ↔
      (∀ x h : EuclideanSpace ℝ (Fin 3), fderiv ℝ ϕ x h = -⟪E_sc x, h⟫_ℝ) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          ε₀ * (∑ d : Fin 3, fderiv ℝ (fun y ↦ E_sc y d) x (EuclideanSpace.single d 1)) =
            netChargeDensity q_e L f x := by
  rw [isSelfConsistentElectrostatic_iff]
  exact and_congr_right' (forall_congr' fun x ↦ by rw [eq_div_iff hε₀, mul_comm])

/-- The spatially uniform 3D-3V Maxwellian `landauDampingInitDist 0 w` on `[0, 2π / w]³` (`0 < w`)
has vanishing net space-charge density and is self-consistently coupled to `ϕ = 0`, `E_sc = 0`
for any nonzero permittivity `ε₀`. -/
theorem isSelfConsistentElectrostatic_landauDampingInitDist_zero {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0)
    (q_e : ℝ) {w : ℝ} (hw : 0 < w) :
    IsSelfConsistentElectrostatic ε₀ q_e (2 * Real.pi / w) (landauDampingInitDist 0 w) 0 0 := by
  have hL : 2 * Real.pi / w ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hw.ne'
  rw [isSelfConsistentElectrostatic_iff_mul hε₀]
  refine ⟨fun x h ↦ by simp, fun x ↦ ?_⟩
  have hion : ionBackgroundDensity q_e (2 * Real.pi / w) (landauDampingInitDist 0 w) = q_e := by
    rw [ionBackgroundDensity_def, totalElectronCharge_landauDampingInitDist q_e 0 hw,
      mul_div_cancel_right₀ _ (pow_ne_zero 3 hL)]
  have hnet : netChargeDensity q_e (2 * Real.pi / w) (landauDampingInitDist 0 w) x = 0 := by
    rw [netChargeDensity_def, electronChargeDensity_landauDampingInitDist, hion]; simp
  simp [hnet]

/-- Stationary Vlasov equilibrium of the spatially uniform 3D-3V Maxwellian
`landauDampingInitDist 0 w` under any uniform magnetic field `B_ext` at zero electric field. -/
theorem vlasovResidual_landauDampingInitDist_zero (q_e m_e w : ℝ)
    (B_ext : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    vlasovResidual q_e m_e 0 0 B_ext (fun _ ↦ landauDampingInitDist 0 w) t x v = 0 := by
  set c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hspat : ∀ y u : EuclideanSpace ℝ (Fin 3),
      landauDampingInitDist 0 w y u = c * Real.exp (-‖u‖ ^ 2 / 2) := fun y u ↦ by
    rw [landauDampingInitDist_def]; simp [c]
  have hid_v : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) v := hasFDerivAt_id v
  have hnorm : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ ‖u‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ v) v := by
    rw [show (fun u : EuclideanSpace ℝ (Fin 3) ↦ ‖u‖ ^ 2) = fun u ↦ ⟪u, u⟫_ℝ from
      funext fun u ↦ (real_inner_self_eq_norm_sq u).symm]
    exact (hid_v.inner ℝ hid_v).congr_fderiv (by ext h; simp [real_inner_comm, two_smul])
  have hvel : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ landauDampingInitDist 0 w x u)
      (-(c * Real.exp (-‖v‖ ^ 2 / 2)) • innerSL ℝ v) v := by
    simp_rw [hspat x]
    have harg : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ -‖u‖ ^ 2 / 2)
        (-(innerSL ℝ v)) v := by
      rw [show (fun u : EuclideanSpace ℝ (Fin 3) ↦ -‖u‖ ^ 2 / 2) =
        fun u ↦ (-1 / 2 : ℝ) * ‖u‖ ^ 2 from funext fun u ↦ by ring]
      exact (hnorm.const_mul (-1 / 2 : ℝ)).congr_fderiv (by
        ext h; simp only [smul_apply, neg_apply, smul_eq_mul]; ring)
    have hexp := HasDerivAt.comp_hasFDerivAt v (Real.hasDerivAt_exp (-‖v‖ ^ 2 / 2)) harg
    exact (hexp.const_mul c).congr_fderiv (by
      ext h; simp only [smul_apply, neg_apply, smul_eq_mul]; ring)
  rw [vlasovResidual_def, deriv_const,
    show (fun y ↦ landauDampingInitDist 0 w y v) =
      Function.const (EuclideanSpace ℝ (Fin 3)) (c * Real.exp (-‖v‖ ^ 2 / 2)) from
      funext fun y ↦ hspat y v,
    fderiv_const, Pi.zero_apply, zero_apply, hvel.fderiv]
  simp only [Pi.zero_apply, add_zero, smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_lorentzAccel_eq, inner_zero_right, mul_zero]

/-- Spatially non-uniform electrostatic witness: for `q_e ≠ 0`, `0 < σ`, `α ≠ 0`, `0 < w`, and
`ε₀ ≠ 0`, the modulated two-stream distribution `twoStreamInitDist σ α w v_b1 v_b2` admits an
analytic potential `ϕ` and a nonzero self-consistent field `E_sc ≠ 0` satisfying
`IsSelfConsistentElectrostatic`. -/
theorem exists_ne_zero_isSelfConsistentElectrostatic_twoStreamInitDist
    {ε₀ q_e σ α w : ℝ} (hε₀ : ε₀ ≠ 0) (hq : q_e ≠ 0) (hσ : 0 < σ) (hα : α ≠ 0) (hw : 0 < w)
    (v_b1 v_b2 : EuclideanSpace ℝ (Fin 3)) :
    ∃ (ϕ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (E_sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      E_sc ≠ 0 ∧ IsSelfConsistentElectrostatic ε₀ q_e (2 * Real.pi / w)
        (twoStreamInitDist σ α w v_b1 v_b2) ϕ E_sc := by
  let A : ℝ := q_e * α / (ε₀ * w)
  let ϕ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (A / w) * Real.cos (w * x 2)
  let E_sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ euclid3Vec 0 0 (A * Real.sin (w * x 2))
  refine ⟨ϕ, E_sc, ?_, ?_⟩
  · intro hE0
    have hval := congrArg (fun F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ↦
      F (euclid3Vec 0 0 (Real.pi / (2 * w))) 2) hE0
    simp only [E_sc, euclid3Vec_apply_two, Pi.zero_apply] at hval
    rw [show w * (Real.pi / (2 * w)) = Real.pi / 2 by field_simp [hw.ne'],
      Real.sin_pi_div_two, mul_one] at hval
    exact div_ne_zero (mul_ne_zero hq hα) (mul_ne_zero hε₀ hw.ne') hval
  · rw [isSelfConsistentElectrostatic_iff_mul hε₀]
    refine ⟨fun x h ↦ ?_, fun x ↦ ?_⟩
    · have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ w * y 2)
          (w • EuclideanSpace.proj (𝕜 := ℝ) 2) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul w
      have hϕ : HasFDerivAt ϕ (-(A * Real.sin (w * x 2)) • EuclideanSpace.proj (𝕜 := ℝ) 2) x :=
        ((HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_cos (w * x 2)) harg).const_mul
          (A / w)).congr_fderiv (by
            ext u; simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
            field_simp [hw.ne'])
      rw [hϕ.fderiv, PiLp.inner_apply, Fin.sum_univ_three]; simp [E_sc]; ring
    · have hd0 : fderiv ℝ (fun y ↦ E_sc y 0) x = 0 := by
        rw [show (fun y ↦ E_sc y 0) = Function.const _ (0 : ℝ) from
          funext fun y ↦ euclid3Vec_apply_zero 0 0 (A * Real.sin (w * y 2)),
          fderiv_const, Pi.zero_apply]
      have hd1 : fderiv ℝ (fun y ↦ E_sc y 1) x = 0 := by
        rw [show (fun y ↦ E_sc y 1) = Function.const _ (0 : ℝ) from
          funext fun y ↦ euclid3Vec_apply_one 0 0 (A * Real.sin (w * y 2)),
          fderiv_const, Pi.zero_apply]
      have hd2 : HasFDerivAt (fun y ↦ E_sc y 2)
          ((A * w * Real.cos (w * x 2)) • EuclideanSpace.proj (𝕜 := ℝ) 2) x := by
        rw [show (fun y ↦ E_sc y 2) = fun y : EuclideanSpace ℝ (Fin 3) ↦ A * Real.sin (w * y 2)
          from funext fun y ↦ euclid3Vec_apply_two 0 0 (A * Real.sin (w * y 2))]
        have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ w * y 2)
            (w • EuclideanSpace.proj (𝕜 := ℝ) 2) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul w
        have hsin :=
          (HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (w * x 2)) harg).const_mul A
        exact hsin.congr_fderiv (by
          ext u; simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring)
      have htot : totalElectronCharge q_e (2 * Real.pi / w)
          (twoStreamInitDist σ α w v_b1 v_b2) = q_e * (2 * Real.pi / w) ^ 3 := by
        have hscale : electronChargeDensity q_e (twoStreamInitDist σ α w v_b1 v_b2) =
            fun y ↦ (-q_e) * electronChargeDensity (-1) (twoStreamInitDist σ α w v_b1 v_b2) y := by
          ext y; rw [electronChargeDensity_twoStreamInitDist _ hσ,
            electronChargeDensity_twoStreamInitDist _ hσ]; ring
        rw [totalElectronCharge_def, hscale, integral_const_mul, ← totalElectronCharge_def,
          totalElectronCharge_twoStreamInitDist hσ α hw v_b1 v_b2]; ring
      have hL_ne : 2 * Real.pi / w ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hw.ne'
      have hnet : netChargeDensity q_e (2 * Real.pi / w) (twoStreamInitDist σ α w v_b1 v_b2) x =
          q_e * α * Real.cos (w * x 2) := by
        rw [netChargeDensity_def, electronChargeDensity_twoStreamInitDist _ hσ,
          ionBackgroundDensity_def, htot, mul_div_cancel_right₀ _ (pow_ne_zero 3 hL_ne)]; ring
      rw [Fin.sum_univ_three, hd0, hd1, hd2.fderiv, hnet]
      simp only [zero_apply, zero_add, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one, A]; field_simp [hε₀, hw.ne']

/-- Non-triviality witness refuting `IsSelfConsistentElectrostatic` when a spatially modulated
Landau-damping charge distribution is paired with the zero electric field. -/
theorem exists_not_isSelfConsistentElectrostatic :
    ∃ (ε₀ q_e L : ℝ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
      (ϕ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (E_sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ε₀ ≠ 0 ∧ 0 < L ∧ ¬ IsSelfConsistentElectrostatic ε₀ q_e L f ϕ E_sc := by
  refine ⟨1, -1, 2 * Real.pi, landauDampingInitDist (1 / 2) 1, 0, 0,
    one_ne_zero, Real.two_pi_pos, fun hsc ↦ ?_⟩
  have hgauss := hsc.2 0
  have htot := totalElectronCharge_landauDampingInitDist_neg_one (1 / 2) zero_lt_one
  rw [div_one] at htot
  have hnet : netChargeDensity (-1) (2 * Real.pi) (landauDampingInitDist (1 / 2) 1) 0 =
      -19 / 8 := by
    rw [netChargeDensity_def, electronChargeDensity_landauDampingInitDist,
      ionBackgroundDensity_def, htot]
    have hL3 : (2 * Real.pi) ^ 3 ≠ 0 := pow_ne_zero 3 Real.two_pi_pos.ne'
    simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; field_simp [hL3]; ring
  have hdiv0 : (∑ d : Fin 3, fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) 0
      (EuclideanSpace.single d 1)) = 0 := by simp
  change (∑ d : Fin 3, fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) 0
    (EuclideanSpace.single d 1)) =
    netChargeDensity (-1) (2 * Real.pi) (landauDampingInitDist (1 / 2) 1) 0 / 1 at hgauss
  rw [hdiv0, hnet] at hgauss; norm_num at hgauss

/-- Chain-rule derivative along Newton–Lorentz characteristics: if `f` is `C¹` on `ℝ × ℝ³ × ℝ³`
and `(x, v)` satisfies `x'(t) = v(t)` and `v'(t) = lorentzAccel q_e m_e (E_sc t (x t) + E_ext (x t))
B_ext (v t)`, then `(d/dτ) f(τ, x(τ), v(τ))` at `τ = t` equals `vlasovResidual`. -/
theorem hasDerivAt_along_lorentzCharacteristic {q_e m_e : ℝ}
    {E_sc : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {B_ext : EuclideanSpace ℝ (Fin 3)}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ f p.1 p.2.1 p.2.2))
    {x v : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (lorentzAccel q_e m_e (E_sc t (x t) + E_ext (x t)) B_ext (v t)) t) :
    HasDerivAt (fun τ ↦ f τ (x τ) (v τ))
      (vlasovResidual q_e m_e E_sc E_ext B_ext f t (x t) (v t)) t := by
  let F : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
  set p₀ : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (t, x t, v t)
  set a₀ : EuclideanSpace ℝ (Fin 3) := lorentzAccel q_e m_e (E_sc t (x t) + E_ext (x t)) B_ext (v t)
  have hF : HasFDerivAt F (fderiv ℝ F p₀) p₀ :=
    ((hf.differentiable one_ne_zero).differentiableAt).hasFDerivAt
  have hcomp : HasDerivAt (fun τ ↦ f τ (x τ) (v τ)) (fderiv ℝ F p₀ (1, v t, a₀)) t := by
    change HasDerivAt (F ∘ fun τ ↦ (τ, x τ, v τ)) _ t
    exact HasFDerivAt.comp_hasDerivAt t hF ((hasDerivAt_id t).prodMk (hx.prodMk hv))
  have ht_part : deriv (fun τ ↦ f τ (x t) (v t)) t = fderiv ℝ F p₀ (1, 0, 0) := by
    have hι₁ : HasDerivAt (fun τ ↦ (τ, x t, v t)) (1, 0, 0) t :=
      (hasDerivAt_id t).prodMk ((hasDerivAt_const t (x t)).prodMk (hasDerivAt_const t (v t)))
    exact (HasFDerivAt.comp_hasDerivAt t hF hι₁).deriv
  have hx_part : fderiv ℝ (fun y ↦ f t y (v t)) (x t) (v t) = fderiv ℝ F p₀ (0, v t, 0) := by
    have hι₂ : HasFDerivAt (fun y ↦ (t, y, v t))
        ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
            (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))) (x t) :=
      (hasFDerivAt_const t (x t)).prodMk
        ((hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const (v t) (x t)))
    exact congrFun (congrArg DFunLike.coe (hF.comp (x t) hι₂).fderiv) (v t)
  have hv_part : fderiv ℝ (fun w ↦ f t (x t) w) (v t) a₀ = fderiv ℝ F p₀ (0, 0, a₀) := by
    have hι₃ : HasFDerivAt (fun w ↦ (t, x t, w))
        ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
          ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) (v t) :=
      (hasFDerivAt_const t (v t)).prodMk
        ((hasFDerivAt_const (x t) (v t)).prodMk (hasFDerivAt_id (v t)))
    exact congrFun (congrArg DFunLike.coe (hF.comp (v t) hι₃).fderiv) a₀
  refine hcomp.congr_deriv ?_
  rw [vlasovResidual_def, ht_part, hx_part, hv_part, ← map_add, ← map_add]
  congr 1; ext <;> simp

/-- Phase-space conservation along Newton–Lorentz characteristics: if `f` is `C¹` and
`vlasovResidual` vanishes along a characteristic trajectory `(x, v)` on `[a, b]` (`a ≤ b`), then
`f b (x b) (v b) = f a (x a) (v a)`. -/
theorem eq_along_lorentzCharacteristic_of_vlasovResidual_eq_zero {q_e m_e : ℝ}
    {E_sc : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {B_ext : EuclideanSpace ℝ (Fin 3)}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ f p.1 p.2.1 p.2.2))
    {x v : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ τ ∈ Icc a b, HasDerivAt x (v τ) τ)
    (hv : ∀ τ ∈ Icc a b,
      HasDerivAt v (lorentzAccel q_e m_e (E_sc τ (x τ) + E_ext (x τ)) B_ext (v τ)) τ)
    (hres : ∀ τ ∈ Icc a b, vlasovResidual q_e m_e E_sc E_ext B_ext f τ (x τ) (v τ) = 0) :
    f b (x b) (v b) = f a (x a) (v a) := by
  have hg : ∀ τ ∈ Icc a b, HasDerivWithinAt (fun τ ↦ f τ (x τ) (v τ)) 0 (Icc a b) τ :=
    fun τ hτ ↦ by
      have hd := hasDerivAt_along_lorentzCharacteristic hf (hx τ hτ) (hv τ hτ)
      rw [hres τ hτ] at hd; exact hd.hasDerivWithinAt
  have hdist := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hg
    (C := 0) (fun _ _ ↦ by simp) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdist

end VlasovPoisson

/-! ### 2. General Order-`m` Cardinal B-Spline Hierarchy and Analytical 3D Fourier Transform -/

namespace ParticleInFourier

/-- Centered one-dimensional cardinal B-spline `B_m` of order `m`, defined recursively by unit-box
convolution on `[-1 / 2, 1 / 2]`. -/
noncomputable def cardinalBSpline : ℕ → ℝ → ℝ
  | 0, ξ => (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ 1) ξ
  | m + 1, ξ => ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), cardinalBSpline m (ξ - t)

theorem cardinalBSpline_zero (ξ : ℝ) :
    cardinalBSpline 0 ξ = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ 1) ξ := by rfl

theorem cardinalBSpline_succ (m : ℕ) (ξ : ℝ) :
    cardinalBSpline (m + 1) ξ = ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), cardinalBSpline m (ξ - t) := by
  rfl

/-- Three-dimensional tensor-product cardinal B-spline shape function of order `m` on mesh spacing
`h`: `S_{m, h}(y) = h⁻¹ ^ 3 * ∏ d, B_m(y_d / h)`. -/
noncomputable def cardinalBSpline3D (m : ℕ) (h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  h⁻¹ ^ 3 * ∏ d : Fin 3, cardinalBSpline m (y d / h)

theorem cardinalBSpline3D_def (m : ℕ) (h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    cardinalBSpline3D m h y = h⁻¹ ^ 3 * ∏ d : Fin 3, cardinalBSpline m (y d / h) := by rfl

theorem cardinalBSpline3D_zero (h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    cardinalBSpline3D 0 h y =
      h⁻¹ ^ 3 * ∏ d : Fin 3, (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ 1) (y d / h) := by rfl

theorem cardinalBSpline3D_succ (m : ℕ) (h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    cardinalBSpline3D (m + 1) h y =
      h⁻¹ ^ 3 * ∏ d : Fin 3, ∫ t in Icc (-1 / 2 : ℝ) (1 / 2),
        cardinalBSpline m (y d / h - t) := by rfl

private lemma volume_real_unitBox : volume.real (Icc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
  rw [measureReal_def, Real.volume_Icc]; norm_num

/-- At order `m = 1`, the centered cardinal B-spline coincides identically with the cloud-in-cell
tent basis `cicBasis1D ξ = max 0 (1 - |ξ|)`. -/
theorem cardinalBSpline_one_eq_cicBasis1D : cardinalBSpline 1 = cicBasis1D := by
  ext ξ
  rw [cardinalBSpline_succ, cicBasis1D_def, ← integral_indicator measurableSet_Icc]
  let S : Set ℝ := Icc (max (-1 / 2) (ξ - 1 / 2)) (min (1 / 2) (ξ + 1 / 2))
  have h_ind : (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun t ↦ cardinalBSpline 0 (ξ - t)) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    have hmem : (t ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ ξ - t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) ↔ t ∈ S := by
      simp only [mem_Icc, max_le_iff, le_min_iff, S]
      exact ⟨fun h ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        fun h ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    by_cases ht : t ∈ S
    · obtain ⟨ht1, ht2⟩ := hmem.mpr ht
      rw [indicator_of_mem ht, indicator_of_mem ht1, cardinalBSpline_zero, indicator_of_mem ht2]
    · rw [indicator_of_notMem ht]
      by_cases ht1 : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht1, cardinalBSpline_zero,
          indicator_of_notMem fun h2 ↦ ht (hmem.mp ⟨ht1, h2⟩)]
      · exact indicator_of_notMem ht1 _
  have hlen : min (1 / 2) (ξ + 1 / 2) - max (-1 / 2) (ξ - 1 / 2) = 1 - |ξ| := by
    rcases le_or_gt 0 ξ with hξ | hξ
    · rw [abs_of_nonneg hξ, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_neg hξ, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [h_ind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Icc, hlen]
  rcases le_or_gt 0 (1 - |ξ|) with hpos | hneg
  · rw [ENNReal.toReal_ofReal hpos, max_eq_right hpos]
  · rw [ENNReal.ofReal_of_nonpos hneg.le, ENNReal.toReal_zero, max_eq_left hneg.le]

/-- At order `m = 1`, the 3D cardinal B-spline shape function coincides identically with the 3D
cloud-in-cell shape function `cicShape3D h`. -/
theorem cardinalBSpline3D_one_eq_cicShape3D (h : ℝ) : cardinalBSpline3D 1 h = cicShape3D h := by
  ext y; rw [cardinalBSpline3D_def, cicShape3D_def, cardinalBSpline_one_eq_cicBasis1D]

/-- Nearest-grid-point (`m = 0`) cardinal B-spline is discontinuous at the cell boundary `1 / 2`. -/
theorem not_continuousAt_cardinalBSpline_zero : ¬ ContinuousAt (cardinalBSpline 0) (1 / 2) := by
  intro hc
  have hval : cardinalBSpline 0 (1 / 2) = 1 := by
    rw [cardinalBSpline_zero, indicator_of_mem]; constructor <;> norm_num
  let u : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / ((n : ℝ) + 1)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds (1 / 2)) := by
    have h0 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h0
  have hu_eval : ∀ n : ℕ, cardinalBSpline 0 (u n) = 0 := fun n ↦ by
    rw [cardinalBSpline_zero, indicator_of_notMem]
    simp only [mem_Icc, not_and_or, not_le, u]; refine Or.inr ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hlim1 : Filter.Tendsto (cardinalBSpline 0 ∘ u) Filter.atTop (nhds 1) :=
    hval ▸ hc.tendsto.comp hu_tendsto
  have hlim0 : Filter.Tendsto (cardinalBSpline 0 ∘ u) Filter.atTop (nhds 0) := by
    simp [Function.comp_def, hu_eval]
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- Every cardinal B-spline of order `m + 1 ≥ 1` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_cardinalBSpline_succ (m : ℕ) :
    LipschitzWith 1 (cardinalBSpline (m + 1)) := by
  induction m with
  | zero =>
    rw [cardinalBSpline_one_eq_cicBasis1D]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, cicBasis1D_def]
    have hmax : |max 0 (1 - |x|) - max 0 (1 - |y|)| ≤ |(|y| - |x|)| := by
      rcases le_total 0 (1 - |x|) with hx | hx <;> rcases le_total 0 (1 - |y|) with hy | hy
      · rw [max_eq_right hx, max_eq_right hy, show (1 - |x|) - (1 - |y|) = |y| - |x| by ring]
      · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
        exact le_trans (by linarith) (le_abs_self (|y| - |x|))
      · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
        exact le_trans (by linarith) (neg_le_abs (|y| - |x|))
      · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    exact hmax.trans (by rw [abs_sub_comm |y| |x|]; exact abs_abs_sub_abs_le_abs_sub x y)
  | succ m ih =>
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [cardinalBSpline_succ (m + 1) x, cardinalBSpline_succ (m + 1) y]
    have hcont : Continuous (cardinalBSpline (m + 1)) := ih.continuous
    have hint_x : IntegrableOn (fun t ↦ cardinalBSpline (m + 1) (x - t))
        (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      (hcont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
        isCompact_Icc
    have hint_y : IntegrableOn (fun t ↦ cardinalBSpline (m + 1) (y - t))
        (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      (hcont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
        isCompact_Icc
    have hfin : volume (Icc (-1 / 2 : ℝ) (1 / 2)) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    rw [← integral_sub hint_x hint_y]
    calc
      |∫ t in Icc (-1 / 2 : ℝ) (1 / 2),
          (cardinalBSpline (m + 1) (x - t) - cardinalBSpline (m + 1) (y - t))|
        ≤ ∫ t in Icc (-1 / 2 : ℝ) (1 / 2),
            |cardinalBSpline (m + 1) (x - t) - cardinalBSpline (m + 1) (y - t)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)))
            (fun t ↦ cardinalBSpline (m + 1) (x - t) - cardinalBSpline (m + 1) (y - t))
      _ ≤ ∫ _ in Icc (-1 / 2 : ℝ) (1 / 2), |x - y| := by
          refine setIntegral_mono_on (hint_x.sub hint_y).norm (integrableOn_const (hs := hfin))
            measurableSet_Icc fun t _ ↦ ?_
          simpa [Real.dist_eq, sub_sub_sub_cancel_right] using ih.dist_le_mul (x - t) (y - t)
      _ = |x - y| := by rw [setIntegral_const, smul_eq_mul, volume_real_unitBox, one_mul]

/-- Borel measurability of `cardinalBSpline m` for every order `m : ℕ`. -/
theorem measurable_cardinalBSpline (m : ℕ) : Measurable (cardinalBSpline m) := by
  cases m with
  | zero => exact measurable_const.indicator measurableSet_Icc
  | succ m => exact (lipschitzWith_cardinalBSpline_succ m).continuous.measurable

/-- Pointwise nonnegativity of `cardinalBSpline m`. -/
theorem cardinalBSpline_nonneg (m : ℕ) (ξ : ℝ) : 0 ≤ cardinalBSpline m ξ := by
  induction m generalizing ξ with
  | zero => exact indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
  | succ m ih => exact integral_nonneg fun t ↦ ih (ξ - t)

/-- Compact support of `cardinalBSpline m`: `B_m(ξ) = 0` whenever `|ξ| > (m + 1) / 2`. -/
theorem cardinalBSpline_eq_zero_of_abs_gt (m : ℕ) {ξ : ℝ} (hξ : ((m : ℝ) + 1) / 2 < |ξ|) :
    cardinalBSpline m ξ = 0 := by
  induction m generalizing ξ with
  | zero =>
    rw [cardinalBSpline_zero, indicator_of_notMem]; intro hmem
    have habs : |ξ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    simp only [Nat.cast_zero, zero_add] at hξ; linarith
  | succ m ih =>
    rw [cardinalBSpline_succ]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ih ?_
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have htri : |ξ| ≤ |ξ - t| + |t| := by simpa only [sub_add_cancel] using abs_add_le (ξ - t) t
    push_cast at hξ; linarith

/-- Pointwise upper bound `cardinalBSpline m ξ ≤ 1` for every order `m` and coordinate `ξ`. -/
theorem cardinalBSpline_le_one (m : ℕ) (ξ : ℝ) : cardinalBSpline m ξ ≤ 1 := by
  induction m generalizing ξ with
  | zero =>
    rw [cardinalBSpline_zero]
    by_cases h : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; exact zero_le_one
  | succ m ih =>
    rw [cardinalBSpline_succ]
    have hfin : volume (Icc (-1 / 2 : ℝ) (1 / 2)) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      integrableOn_const (hs := hfin)
    have hmeas_shift : Measurable (fun t : ℝ ↦ cardinalBSpline m (ξ - t)) :=
      (measurable_cardinalBSpline m).comp (measurable_const.sub measurable_id)
    have hint : IntegrableOn (fun t ↦ cardinalBSpline m (ξ - t))
        (Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
      refine hconst.mono' hmeas_shift.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (cardinalBSpline_nonneg m (ξ - t))]; exact ih (ξ - t)
    calc
      (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), cardinalBSpline m (ξ - t))
        ≤ ∫ _ in Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) :=
          setIntegral_mono_on hint hconst measurableSet_Icc fun t _ ↦ ih (ξ - t)
      _ = 1 := by rw [setIntegral_const, smul_eq_mul, volume_real_unitBox, mul_one]

/-- Integrability of `cardinalBSpline m` over `ℝ` for every order `m : ℕ`. -/
theorem integrable_cardinalBSpline (m : ℕ) : Integrable (cardinalBSpline m) := by
  let R : ℝ := ((m : ℝ) + 1) / 2
  have hdom : Integrable ((Icc (-R) R).indicator (fun _ : ℝ ↦ (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine hdom.mono' (measurable_cardinalBSpline m).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (cardinalBSpline_nonneg m ξ)]
  by_cases hξ : ξ ∈ Icc (-R) R
  · rw [indicator_of_mem hξ]; exact cardinalBSpline_le_one m ξ
  · have habs : R < |ξ| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hξ
      exact hξ.elim (fun hlt ↦ lt_abs.mpr (Or.inr (by linarith)))
        (fun hgt ↦ lt_abs.mpr (Or.inl hgt))
    rw [indicator_of_notMem hξ, cardinalBSpline_eq_zero_of_abs_gt m habs]

/-- Centered difference derivative formula `B_{m+2}'(ξ) = B_{m+1}(ξ + 1/2) - B_{m+1}(ξ - 1/2)`
for every cardinal B-spline of order `m + 2 ≥ 2`. -/
theorem hasDerivAt_cardinalBSpline_add_two (m : ℕ) (ξ : ℝ) :
    HasDerivAt (cardinalBSpline (m + 2))
      (cardinalBSpline (m + 1) (ξ + 1 / 2) - cardinalBSpline (m + 1) (ξ - 1 / 2)) ξ := by
  set g : ℝ → ℝ := cardinalBSpline (m + 1)
  have hg_cont : Continuous g := (lipschitzWith_cardinalBSpline_succ m).continuous
  let F : ℝ → ℝ := fun z ↦ ∫ u in (0 : ℝ)..z, g u
  have hrew : cardinalBSpline (m + 2) = fun x ↦ F (x + 1 / 2) - F (x - 1 / 2) := by
    ext x
    rw [cardinalBSpline_succ (m + 1) x, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_comp_sub_left g x, show x - (-1 / 2 : ℝ) = x + 1 / 2 by ring]
    exact (intervalIntegral.integral_interval_sub_left
      (hg_cont.intervalIntegrable 0 (x + 1 / 2)) (hg_cont.intervalIntegrable 0 (x - 1 / 2))).symm
  rw [hrew]
  have hF : ∀ y : ℝ, HasDerivAt F (g y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 y)
      (hg_cont.stronglyMeasurableAtFilter volume (nhds y)) hg_cont.continuousAt
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 ξ := hasDerivAt_id' ξ
  have hplus : HasDerivAt (fun x ↦ F (x + 1 / 2)) (g (ξ + 1 / 2)) ξ := by
    change HasDerivAt (F ∘ fun x : ℝ ↦ x + 1 / 2) (g (ξ + 1 / 2)) ξ
    exact ((hF (ξ + 1 / 2)).comp ξ (hid.add_const (1 / 2 : ℝ))).congr_deriv (mul_one _)
  have hminus : HasDerivAt (fun x ↦ F (x - 1 / 2)) (g (ξ - 1 / 2)) ξ := by
    change HasDerivAt (F ∘ fun x : ℝ ↦ x - 1 / 2) (g (ξ - 1 / 2)) ξ
    exact ((hF (ξ - 1 / 2)).comp ξ (hid.sub_const (1 / 2 : ℝ))).congr_deriv (mul_one _)
  exact hplus.sub hminus

/-- Global `2`-Lipschitz continuity of `deriv (cardinalBSpline (m + 2))` for every `m : ℕ`. -/
theorem lipschitzWith_deriv_cardinalBSpline_add_two (m : ℕ) :
    LipschitzWith 2 (deriv (cardinalBSpline (m + 2))) := by
  have hderiv : deriv (cardinalBSpline (m + 2)) =
      fun ξ ↦ cardinalBSpline (m + 1) (ξ + 1 / 2) - cardinalBSpline (m + 1) (ξ - 1 / 2) :=
    funext fun ξ ↦ (hasDerivAt_cardinalBSpline_add_two m ξ).deriv
  rw [hderiv]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hlip := lipschitzWith_cardinalBSpline_succ m
  have h1 := hlip.dist_le_mul (x + 1 / 2) (y + 1 / 2)
  have h2 := hlip.dist_le_mul (x - 1 / 2) (y - 1 / 2)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right] at h1 h2
  simp only [NNReal.coe_ofNat, Real.dist_eq]
  rw [show (cardinalBSpline (m + 1) (x + 1 / 2) - cardinalBSpline (m + 1) (x - 1 / 2)) -
      (cardinalBSpline (m + 1) (y + 1 / 2) - cardinalBSpline (m + 1) (y - 1 / 2)) =
      (cardinalBSpline (m + 1) (x + 1 / 2) - cardinalBSpline (m + 1) (y + 1 / 2)) -
      (cardinalBSpline (m + 1) (x - 1 / 2) - cardinalBSpline (m + 1) (y - 1 / 2)) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Continuous differentiability (`C¹`) of `cardinalBSpline (m + 2)` on `ℝ` for every `m : ℕ`. -/
theorem contDiff_cardinalBSpline_add_two (m : ℕ) :
    ContDiff ℝ 1 (cardinalBSpline (m + 2)) :=
  contDiff_one_iff_deriv.mpr ⟨fun ξ ↦ (hasDerivAt_cardinalBSpline_add_two m ξ).differentiableAt,
    (lipschitzWith_deriv_cardinalBSpline_add_two m).continuous⟩

private lemma setIntegral_unitBox_cexp (ω : ℝ) :
    (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) =
      (Real.sinc (ω / 2) : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  by_cases hω : ω = 0
  · subst hω; simp; norm_num
  · set c : ℂ := -Complex.I * (ω : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hω)
    have hderiv : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun s : ℝ ↦ c⁻¹ * Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa using (HasDerivAt.ofReal_comp (hasDerivAt_id t)).const_mul c
      exact ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hd).const_mul c⁻¹ |>.congr_deriv
        (by field_simp [hc_ne])
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        volume (-1 / 2) (1 / 2) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    set θ : ℝ := ω / 2
    have hθ : θ ≠ 0 := div_ne_zero hω two_ne_zero
    rw [← mul_sub, show c * ((1 / 2 : ℝ) : ℂ) = (-(θ : ℂ)) * Complex.I by
        simp only [c, θ]; push_cast; ring,
      show c * ((-1 / 2 : ℝ) : ℂ) = (θ : ℂ) * Complex.I by simp only [c, θ]; push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Real.sinc_of_ne_zero hθ, ← Complex.ofReal_sin]
    have hω_eq : (ω : ℂ) = 2 * (θ : ℂ) := by simp only [θ]; push_cast; ring
    simp only [c, hω_eq, Complex.ofReal_div]
    field_simp [Complex.I_ne_zero, show (θ : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hθ]; ring

/-- Exact 1D Fourier transform of the order-`m` cardinal B-spline:
`∫ ξ, B_m(ξ) exp(-i ω ξ) = sinc(ω / 2)^(m + 1)`. -/
theorem fourier_cardinalBSpline (m : ℕ) (ω : ℝ) :
    (∫ ξ : ℝ, (cardinalBSpline m ξ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (ξ : ℂ))) =
      (Real.sinc (ω / 2) : ℂ) ^ (m + 1) := by
  induction m with
  | zero =>
    have hind : (fun ξ : ℝ ↦ (cardinalBSpline 0 ξ : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (ξ : ℂ))) =
        (Icc (-1 / 2 : ℝ) (1 / 2)).indicator
          (fun ξ : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (ξ : ℂ))) := by
      ext ξ; rw [cardinalBSpline_zero]
      by_cases h : ξ ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem h, indicator_of_mem h, Complex.ofReal_one, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, Complex.ofReal_zero, zero_mul]
    rw [hind, integral_indicator measurableSet_Icc, pow_one, setIntegral_unitBox_cexp]
  | succ m ih =>
    let μ := volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))
    have hfin : volume (Icc (-1 / 2 : ℝ) (1 / 2)) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    let f : ℝ → ℝ → ℂ := fun ξ t ↦
      (cardinalBSpline m (ξ - t) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (ξ : ℂ))
    have hf_meas : Measurable (Function.uncurry f) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_cardinalBSpline m).comp (measurable_fst.sub measurable_snd))).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)))
    have hnorm_eq : ∀ ξ t : ℝ, ‖f ξ t‖ = cardinalBSpline m (ξ - t) := fun ξ t ↦ by
      have hexp : ‖Complex.exp (-Complex.I * (ω : ℂ) * (ξ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (ω : ℂ) * (ξ : ℂ) = ((-(ω * ξ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (cardinalBSpline_nonneg m (ξ - t))]
    have hf_int : Integrable (Function.uncurry f) (volume.prod μ) := by
      rw [integrable_prod_iff' hf_meas.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, ?_⟩
      · refine ((integrable_cardinalBSpline m).comp_sub_right t).mono'
          (hf_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ (hnorm_eq ξ t).le)
      · have hconst_int : (fun y : ℝ ↦ ∫ x : ℝ, ‖Function.uncurry f (x, y)‖) =
            fun _ ↦ ∫ ξ : ℝ, cardinalBSpline m ξ := by
          ext t; simp_rw [Function.uncurry_apply_pair, hnorm_eq]
          exact integral_sub_right_eq_self (cardinalBSpline m) t
        rw [hconst_int]; exact integrableOn_const (hs := hfin)
    have hlhs : ∀ ξ : ℝ,
        (cardinalBSpline (m + 1) ξ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (ξ : ℂ)) =
          ∫ t, f ξ t ∂μ := fun ξ ↦ by
      simp only [f, μ, cardinalBSpline_succ]; rw [integral_mul_const]; congr 1
      exact (integral_ofReal (f := fun t ↦ cardinalBSpline m (ξ - t))).symm
    simp_rw [hlhs]; rw [integral_integral_swap hf_int]
    have hinner : ∀ t : ℝ, (∫ ξ : ℝ, f ξ t) =
        ((Real.sinc (ω / 2) : ℂ) ^ (m + 1)) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
      intro t
      have hsplit : (fun ξ : ℝ ↦ f ξ t) = fun ξ ↦
          ((cardinalBSpline m (ξ - t) : ℂ) *
            Complex.exp (-Complex.I * (ω : ℂ) * ((ξ - t : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
        ext ξ; simp only [f, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hsplit, integral_mul_const,
        integral_sub_right_eq_self (fun u : ℝ ↦ (cardinalBSpline m u : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ))) t, ih]
    simp_rw [hinner]; rw [integral_const_mul, setIntegral_unitBox_cexp, ← pow_succ]

/-- Unit normalization `∫ ξ, B_m(ξ) = 1` of every 1D cardinal B-spline. -/
theorem integral_cardinalBSpline (m : ℕ) : (∫ ξ : ℝ, cardinalBSpline m ξ) = 1 := by
  have h0 := fourier_cardinalBSpline m 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_div,
    Real.sinc_zero, Complex.ofReal_one, one_pow] at h0
  exact Complex.ofReal_inj.mp ((integral_ofReal (𝕜 := ℂ) (f := cardinalBSpline m)).symm.trans h0)

/-- Pointwise nonnegativity of `cardinalBSpline3D m h` for `0 ≤ h`. -/
theorem cardinalBSpline3D_nonneg (m : ℕ) {h : ℝ} (hh : 0 ≤ h) (y : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ cardinalBSpline3D m h y := by
  rw [cardinalBSpline3D_def]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun d _ ↦ cardinalBSpline_nonneg m _)

/-- Integrability of `cardinalBSpline3D m h` on `EuclideanSpace ℝ (Fin 3)` for every `m` and
`0 < h`. -/
theorem integrable_cardinalBSpline3D (m : ℕ) {h : ℝ} (hh : 0 < h) :
    Integrable (cardinalBSpline3D m h) := by
  have hprod : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ∏ d : Fin 3, cardinalBSpline m (y d / h)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    exact Integrable.fintype_prod_dep fun _ ↦ (integrable_cardinalBSpline m).comp_div hh.ne'
  exact (hprod.const_mul (h⁻¹ ^ 3)).congr
    (Filter.Eventually.of_forall fun y ↦ (cardinalBSpline3D_def m h y).symm)

/-- Exact 3D Fourier transform of `cardinalBSpline3D m h` for `0 < h`: it equals the analytical
tensor-product sinc weight `bsplineFourierWeight m h k`. -/
theorem fourier_cardinalBSpline3D_eq_bsplineFourierWeight (m : ℕ) {h : ℝ} (hh : 0 < h)
    (k : EuclideanSpace ℝ (Fin 3)) :
    (∫ y : EuclideanSpace ℝ (Fin 3),
      (cardinalBSpline3D m h y : ℂ) * Complex.exp (-Complex.I * ((⟪k, y⟫_ℝ : ℝ) : ℂ))) =
      (bsplineFourierWeight m h k : ℂ) := by
  have hfactor : ∀ y : EuclideanSpace ℝ (Fin 3),
      (cardinalBSpline3D m h y : ℂ) * Complex.exp (-Complex.I * ((⟪k, y⟫_ℝ : ℝ) : ℂ)) =
        ∏ d : Fin 3, ((h⁻¹ : ℂ) * (cardinalBSpline m (y d / h) : ℂ) *
          Complex.exp (-Complex.I * (k d : ℂ) * (y d : ℂ))) := fun y ↦ by
    have hexp_prod : Complex.exp (-Complex.I * ((⟪k, y⟫_ℝ : ℝ) : ℂ)) =
        ∏ d : Fin 3, Complex.exp (-Complex.I * (k d : ℂ) * (y d : ℂ)) := by
      rw [← Complex.exp_sum, PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun d _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]; ring
    rw [cardinalBSpline3D_def, hexp_prod, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  simp_rw [hfactor]
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ z : Fin 3 → ℝ, ∏ d : Fin 3, ((h⁻¹ : ℂ) * (cardinalBSpline m (z d / h) : ℂ) *
    Complex.exp (-Complex.I * (k d : ℂ) * (z d : ℂ)))) = _
  rw [integral_fintype_prod_volume_eq_prod (f := fun (d : Fin 3) (u : ℝ) ↦
    (h⁻¹ : ℂ) * (cardinalBSpline m (u / h) : ℂ) *
      Complex.exp (-Complex.I * (k d : ℂ) * (u : ℂ))), bsplineFourierWeight_def,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  have hsub : (fun u : ℝ ↦ (h⁻¹ : ℂ) * (cardinalBSpline m (u / h) : ℂ) *
      Complex.exp (-Complex.I * (k d : ℂ) * (u : ℂ))) = fun u ↦
      (h⁻¹ : ℂ) * ((cardinalBSpline m (u / h) : ℂ) *
        Complex.exp (-Complex.I * ((k d * h : ℝ) : ℂ) * ((u / h : ℝ) : ℂ))) := by
    ext u; rw [mul_assoc]; congr 2; push_cast; field_simp [hh.ne']
  rw [hsub, integral_const_mul,
    Measure.integral_comp_div (fun v : ℝ ↦ (cardinalBSpline m v : ℂ) *
      Complex.exp (-Complex.I * ((k d * h : ℝ) : ℂ) * (v : ℂ))) h,
    abs_of_pos hh, Complex.real_smul, fourier_cardinalBSpline m (k d * h), ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'), one_mul, Complex.ofReal_pow]

/-- Unit normalization `∫ y, cardinalBSpline3D m h y = 1` over `ℝ³` for every `0 < h`. -/
theorem integral_cardinalBSpline3D (m : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ y : EuclideanSpace ℝ (Fin 3), cardinalBSpline3D m h y) = 1 := by
  have h0 := fourier_cardinalBSpline3D_eq_bsplineFourierWeight m hh 0
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    bsplineFourierWeight_zero, Complex.ofReal_one] at h0
  exact Complex.ofReal_inj.mp
    ((integral_ofReal (𝕜 := ℂ) (f := cardinalBSpline3D m h)).symm.trans h0)

/-- Exact Particle-in-Fourier charge-scatter integral identity: for `0 < L` and `0 < h`, the
normalized 3D continuous Fourier transform of the macro-particle charge density
`∑_j q_e S_{m, h}(y - x_j)` equals `pifScatter` with analytical Fourier weights
`bsplineFourierWeight m h`. -/
theorem fourier_macroParticleDensity_eq_pifScatter {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    {h : ℝ} (hh : 0 < h) (m : ℕ) (q_e : ℝ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) (l : Mode3D N) :
    (((L ^ 3 : ℝ) : ℂ))⁻¹ *
      (∫ y : EuclideanSpace ℝ (Fin 3),
        (VlasovPoisson.macroParticleDensity (fun _ ↦ q_e) (cardinalBSpline3D m h) x y : ℂ) *
          Complex.exp (-Complex.I * ((⟪wavevec l, y⟫_ℝ : ℝ) : ℂ))) =
      pifScatter L q_e (fun l' ↦ (bsplineFourierWeight m h (wavevec l') : ℂ)) wavevec x l := by
  have hL3_ne : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 hL.ne')
  have hint_term : ∀ j : Fin N_p, Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (q_e : ℂ) * ((cardinalBSpline3D m h (y - x j) : ℂ) *
        Complex.exp (-Complex.I * ((⟪wavevec l, y⟫_ℝ : ℝ) : ℂ)))) := fun j ↦ by
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        |q_e| * cardinalBSpline3D m h (y - x j)) :=
      ((integrable_cardinalBSpline3D m hh).comp_sub_right (x j)).const_mul |q_e|
    have hm_3d : Measurable (cardinalBSpline3D m h) := by
      rw [funext (cardinalBSpline3D_def m h)]
      exact measurable_const.mul (Finset.measurable_prod _ fun d _ ↦
        (measurable_cardinalBSpline m).comp
          (((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.measurable).div_const h))
    have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (q_e : ℂ) * ((cardinalBSpline3D m h (y - x j) : ℂ) *
          Complex.exp (-Complex.I * ((⟪wavevec l, y⟫_ℝ : ℝ) : ℂ)))) :=
      measurable_const.mul ((Complex.continuous_ofReal.measurable.comp
        (hm_3d.comp (measurable_id.sub measurable_const))).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            ((innerSL ℝ (wavevec l)).continuous.measurable)))))
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    have hexp : ‖Complex.exp (-Complex.I * ((⟪wavevec l, y⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((⟪wavevec l, y⟫_ℝ : ℝ) : ℂ) =
        ((-⟪wavevec l, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg (cardinalBSpline3D_nonneg m hh.le _)]
  have hsum : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (VlasovPoisson.macroParticleDensity (fun _ ↦ q_e) (cardinalBSpline3D m h) x y : ℂ) *
        Complex.exp (-Complex.I * ((⟪wavevec l, y⟫_ℝ : ℝ) : ℂ))) =
      fun y ↦ ∑ j : Fin N_p, (q_e : ℂ) * ((cardinalBSpline3D m h (y - x j) : ℂ) *
        Complex.exp (-Complex.I * ((⟪wavevec l, y⟫_ℝ : ℝ) : ℂ))) := by
    ext y; rw [VlasovPoisson.macroParticleDensity_def, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul, mul_assoc]
  rw [hsum, integral_finsetSum _ fun j _ ↦ hint_term j]
  have heval : ∀ j : Fin N_p,
      (∫ y : EuclideanSpace ℝ (Fin 3), (q_e : ℂ) * ((cardinalBSpline3D m h (y - x j) : ℂ) *
        Complex.exp (-Complex.I * ((⟪wavevec l, y⟫_ℝ : ℝ) : ℂ)))) =
      (q_e : ℂ) * (bsplineFourierWeight m h (wavevec l) : ℂ) *
        Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) := fun j ↦ by
    have hshift : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (q_e : ℂ) *
        ((cardinalBSpline3D m h (y - x j) : ℂ) *
          Complex.exp (-Complex.I * ((⟪wavevec l, y⟫_ℝ : ℝ) : ℂ)))) = fun y ↦
        (q_e : ℂ) * (((cardinalBSpline3D m h (y - x j) : ℂ) *
          Complex.exp (-Complex.I * ((⟪wavevec l, y - x j⟫_ℝ : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ))) := by
      ext y; rw [mul_assoc ((cardinalBSpline3D m h (y - x j) : ℂ)), ← Complex.exp_add,
        inner_sub_right]; congr 3; push_cast; ring
    rw [hshift, integral_const_mul, integral_mul_const,
      integral_sub_right_eq_self (fun z : EuclideanSpace ℝ (Fin 3) ↦
        (cardinalBSpline3D m h z : ℂ) *
          Complex.exp (-Complex.I * ((⟪wavevec l, z⟫_ℝ : ℝ) : ℂ))) (x j),
      fourier_cardinalBSpline3D_eq_bsplineFourierWeight m hh (wavevec l), mul_assoc]
  simp_rw [heval, ← Finset.mul_sum]
  rw [pifScatter_def]; field_simp [hL3_ne]

/-! ### 3. Periodized Order-`m` B-Spline PIC Grid Matrix and Section 6.3.1 Spectral Match -/

/-- Periodized 1D cardinal B-spline weight of order `m` on `[0, L]` with `N` uniform grid cells
(`h = L / N`) at grid node `k : Fin N`. -/
noncomputable def periodicBSpline1D (m : ℕ) {N : ℕ} (L : ℝ) (k : Fin N) (u : ℝ) : ℝ :=
  ∑' n : ℤ, cardinalBSpline m (u / (L / (N : ℝ)) - ((k : ℕ) : ℝ) - (n : ℝ) * (N : ℝ))

theorem periodicBSpline1D_def (m : ℕ) {N : ℕ} (L : ℝ) (k : Fin N) (u : ℝ) :
    periodicBSpline1D m L k u =
      ∑' n : ℤ, cardinalBSpline m (u / (L / (N : ℝ)) - ((k : ℕ) : ℝ) - (n : ℝ) * (N : ℝ)) := by
  rfl

/-- Periodized 3D tensor-product cardinal B-spline weight of order `m` on `[0, L]³` at grid node
`p : Mode3D N`. -/
noncomputable def periodicBSpline3D (m : ℕ) {N : ℕ} (L : ℝ) (p : Mode3D N)
    (pos : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ d : Fin 3, periodicBSpline1D m L (p d) (pos d)

theorem periodicBSpline3D_def (m : ℕ) {N : ℕ} (L : ℝ) (p : Mode3D N)
    (pos : EuclideanSpace ℝ (Fin 3)) :
    periodicBSpline3D m L p pos = ∏ d : Fin 3, periodicBSpline1D m L (p d) (pos d) := by rfl

/-- Real-space `N³ × N_p` Particle-in-Cell grid deposition matrix for the periodized order-`m`
cardinal B-spline on `[0, L]³` with `(L / N)^(3 / 2)` cell-volume normalization. -/
noncomputable def picBSplineGridMatrix (m : ℕ) {N N_p : ℕ} (L : ℝ)
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) : Matrix (Mode3D N) (Fin N_p) ℂ :=
  Matrix.of fun p j ↦
    (Real.sqrt ((L / (N : ℝ)) ^ 3) : ℂ)⁻¹ * (periodicBSpline3D m L p (x j) : ℂ)

theorem picBSplineGridMatrix_def (m : ℕ) {N N_p : ℕ} (L : ℝ)
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) :
    picBSplineGridMatrix m (N := N) L x = Matrix.of fun p j ↦
      (Real.sqrt ((L / (N : ℝ)) ^ 3) : ℂ)⁻¹ * (periodicBSpline3D m L p (x j) : ℂ) := by rfl

@[simp, grind =]
theorem picBSplineGridMatrix_apply (m : ℕ) {N N_p : ℕ} (L : ℝ)
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) (p : Mode3D N) (j : Fin N_p) :
    picBSplineGridMatrix m L x p j =
      (Real.sqrt ((L / (N : ℝ)) ^ 3) : ℂ)⁻¹ * (periodicBSpline3D m L p (x j) : ℂ) := by rfl

/-- When all particles sit at `x = 0` on `[0, L]³` (`0 < L`, `2 ≤ N`), the periodized
cloud-in-cell (`m = 1`) PIC grid deposition matrix coincides identically with
`picZeroGridMatrix L`. -/
theorem picBSplineGridMatrix_one_zero_eq_picZeroGridMatrix {N N_p : ℕ} (hN : 2 ≤ N)
    {L : ℝ} (hL : 0 < L) :
    picBSplineGridMatrix 1 (N := N) (N_p := N_p) L (fun _ ↦ 0) = picZeroGridMatrix L := by
  have hN0 : NeZero N := ⟨by omega⟩
  have hN_pos : 0 < N := by omega
  have hh_pos : 0 < L / (N : ℝ) := div_pos hL (by exact_mod_cast hN_pos)
  have h1d : ∀ k : Fin N, periodicBSpline1D 1 L k 0 = if (k : ℕ) = 0 then 1 else 0 := fun k ↦ by
    rw [periodicBSpline1D_def,
      show (0 : ℝ) / (L / (N : ℝ)) = 0 by field_simp [hh_pos.ne']; ring,
      zero_sub, cardinalBSpline_one_eq_cicBasis1D]
    split_ifs with hk0
    · rw [tsum_eq_single 0]
      · simp [hk0]
      · intro n hn
        have hz_ne : (n : ℤ) * (N : ℤ) ≠ 0 := mul_ne_zero hn (Int.natCast_ne_zero.mpr hN_pos.ne')
        have hge1 : (1 : ℝ) ≤ |(-(((k : ℕ) : ℝ)) - (n : ℝ) * (N : ℝ))| := by
          rw [show (-(((k : ℕ) : ℝ)) - (n : ℝ) * (N : ℝ)) = -(((n : ℤ) * (N : ℤ) : ℤ) : ℝ) by
            simp [hk0], abs_neg, ← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hz_ne
        rw [cicBasis1D_def, max_eq_left (by linarith)]
    · refine (tsum_congr fun n ↦ ?_).trans tsum_zero
      set z : ℤ := (k : ℤ) + n * (N : ℤ)
      have hz_ne : z ≠ 0 := by
        have hlt := k.isLt; intro hz0; dsimp only [z] at hz0
        rcases lt_trichotomy n 0 with hn | rfl | hn
        · have : n * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
          omega
        · omega
        · have : (N : ℤ) ≤ n * (N : ℤ) := by nlinarith
          omega
      have hge1 : (1 : ℝ) ≤ |(-(((k : ℕ) : ℝ)) - (n : ℝ) * (N : ℝ))| := by
        have hcast : (-(((k : ℕ) : ℝ)) - (n : ℝ) * (N : ℝ)) = -(z : ℝ) := by
          simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring
        rw [hcast, abs_neg, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz_ne
      rw [cicBasis1D_def, max_eq_left (by linarith)]
  ext p j; rw [picBSplineGridMatrix_apply, picZeroGridMatrix_apply, periodicBSpline3D_def]
  simp_rw [PiLp.zero_apply, h1d]
  by_cases hp : p = 0
  · subst hp; simp
  · have hnot : ¬ ∀ d : Fin 3, (p d : ℕ) = 0 := fun hall ↦ hp (funext fun d ↦ Fin.ext (hall d))
    push Not at hnot; obtain ⟨d₀, hd₀⟩ := hnot; simp only [hp, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀]), Complex.ofReal_zero, mul_zero]

/-- At order `m = 0` (nearest-grid-point), the periodized PIC grid deposition matrix is
discontinuous across cell boundaries whenever `2 ≤ N`, `0 < N_p`, and `0 < L`. -/
theorem not_continuous_picBSplineGridMatrix_zero {N N_p : ℕ} (hN : 2 ≤ N) (hNp : 0 < N_p)
    {L : ℝ} (hL : 0 < L) :
    ¬ Continuous (picBSplineGridMatrix 0 (N := N) (N_p := N_p) L) := by
  intro hc
  have hN0 : NeZero N := ⟨by omega⟩
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set h : ℝ := L / (N : ℝ)
  have hh_pos : 0 < h := div_pos hL hN_pos
  let j₀ : Fin N_p := ⟨0, hNp⟩
  let γ : ℝ → Fin N_p → EuclideanSpace ℝ (Fin 3) := fun t _ ↦ VlasovPoisson.euclid3Vec t 0 0
  have hγ_cont : Continuous γ := continuous_pi fun _ ↦
    VlasovPoisson.contDiff_euclid3Vec.continuous.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  let φ : ℝ → ℂ := fun t ↦ picBSplineGridMatrix 0 (N := N) L (γ t) (0 : Mode3D N) j₀
  have hφ_cont : Continuous φ :=
    (continuous_apply j₀).comp ((continuous_apply (0 : Mode3D N)).comp (hc.comp hγ_cont))
  have hprod_ge : ∀ {n : ℤ}, n ≠ 0 → (2 : ℝ) ≤ |(n : ℝ) * (N : ℝ)| := fun {n} hn ↦ by
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    rw [abs_mul, abs_of_pos hN_pos]; nlinarith
  have h1d_zero : periodicBSpline1D 0 L (0 : Fin N) 0 = 1 := by
    rw [periodicBSpline1D_def, tsum_eq_single 0]
    · simp [cardinalBSpline_zero]
    · intro n hn; apply cardinalBSpline_eq_zero_of_abs_gt 0
      simp only [zero_div, Fin.val_zero, Nat.cast_zero, sub_zero, zero_sub, abs_neg]
      linarith [hprod_ge hn]
  have hφ_half : φ (h / 2) = (Real.sqrt (h ^ 3) : ℂ)⁻¹ := by
    have h1d_half : periodicBSpline1D 0 L (0 : Fin N) (h / 2) = 1 := by
      rw [periodicBSpline1D_def, show L / (N : ℝ) = h from rfl,
        show (h / 2) / h = (1 / 2 : ℝ) by field_simp [hh_pos.ne'], tsum_eq_single 0]
      · rw [Fin.val_zero, Nat.cast_zero, sub_zero, Int.cast_zero, zero_mul, sub_zero,
          cardinalBSpline_zero, indicator_of_mem]; constructor <;> norm_num
      · intro n hn; apply cardinalBSpline_eq_zero_of_abs_gt 0
        have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * (N : ℝ)) (1 / 2)
        rw [abs_sub_comm, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri
        simp only [Fin.val_zero, Nat.cast_zero, sub_zero]; linarith [hprod_ge hn]
    change picBSplineGridMatrix 0 L (γ (h / 2)) 0 j₀ = (Real.sqrt (h ^ 3) : ℂ)⁻¹
    rw [picBSplineGridMatrix_apply, show L / (N : ℝ) = h from rfl, periodicBSpline3D_def,
      Fin.prod_univ_three]
    have hp0 : (0 : Mode3D N) 0 = 0 := rfl
    have hp1 : (0 : Mode3D N) 1 = 0 := rfl
    have hp2 : (0 : Mode3D N) 2 = 0 := rfl
    rw [hp0, hp1, hp2]
    simp only [γ, VlasovPoisson.euclid3Vec_apply_zero, VlasovPoisson.euclid3Vec_apply_one,
      VlasovPoisson.euclid3Vec_apply_two, h1d_half, h1d_zero, mul_one, Complex.ofReal_one]
  let u : ℕ → ℝ := fun k ↦ h * (1 / 2 + (1 / 2 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1)))
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds (h / 2)) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul (1 / 2 : ℝ)
      rwa [mul_zero] at h0
    have hsum := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv).const_mul h
    rwa [add_zero, show h * (1 / 2 : ℝ) = h / 2 by ring] at hsum
  have hφ_seq : ∀ k : ℕ, φ (u k) = 0 := fun k ↦ by
    have h1d_uk : periodicBSpline1D 0 L (0 : Fin N) (u k) = 0 := by
      rw [periodicBSpline1D_def]
      refine (tsum_congr fun n ↦ cardinalBSpline_eq_zero_of_abs_gt 0 ?_).trans tsum_zero
      set δ : ℝ := (1 / 2 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1))
      have hquot : u k / h = 1 / 2 + δ := by simp only [u, δ]; field_simp [hh_pos.ne']
      have hpos_δ : 0 < δ := by positivity
      have hle_δ : δ ≤ 1 / 4 := by
        dsimp only [δ]
        have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk2]
      rw [show L / (N : ℝ) = h from rfl, hquot]
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero, zero_add]
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
        exact lt_abs.mpr (Or.inl (by nlinarith))
      · simp only [Int.cast_zero, zero_mul, sub_zero]; exact lt_abs.mpr (Or.inl (by linarith))
      · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact lt_abs.mpr (Or.inr (by nlinarith))
    change picBSplineGridMatrix 0 L (γ (u k)) 0 j₀ = 0
    rw [picBSplineGridMatrix_apply, periodicBSpline3D_def, Fin.prod_univ_three]
    have hp0 : (0 : Mode3D N) 0 = 0 := rfl
    have hγ0 : γ (u k) j₀ 0 = u k := VlasovPoisson.euclid3Vec_apply_zero (u k) 0 0
    rw [hp0, hγ0, h1d_uk, zero_mul, zero_mul, Complex.ofReal_zero, mul_zero]
  have hlim1 : Filter.Tendsto (φ ∘ u) Filter.atTop (nhds ((Real.sqrt (h ^ 3) : ℂ)⁻¹)) :=
    hφ_half ▸ hφ_cont.continuousAt.tendsto.comp hu_tendsto
  have hlim0 : Filter.Tendsto (φ ∘ u) Filter.atTop (nhds 0) := by simp [Function.comp_def, hφ_seq]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos hh_pos 3)).ne')
    (tendsto_nhds_unique hlim1 hlim0)

private lemma periodicBSplineSum_eq_sum (m : ℕ) {N : ℕ} [NeZero N] (α : ℝ)
    {a b : ℤ} (ha : a ≤ ⌊α / (N : ℝ)⌋ - ((m : ℤ) + 2))
    (hb : ⌊α / (N : ℝ)⌋ + ((m : ℤ) + 2) ≤ b) :
    (∑' n : ℤ, cardinalBSpline m (α - (n : ℝ) * (N : ℝ))) =
      ∑ n ∈ Finset.Icc a b, cardinalBSpline m (α - (n : ℝ) * (N : ℝ)) := by
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  refine tsum_eq_sum fun n hn ↦ cardinalBSpline_eq_zero_of_abs_gt m ?_
  set n₀ : ℤ := ⌊α / (N : ℝ)⌋
  have hfl_le : (n₀ : ℝ) ≤ α / (N : ℝ) := Int.floor_le _
  have hfl_lt : α / (N : ℝ) < (n₀ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  have hdiff : ((m : ℝ) + 1) < |α / (N : ℝ) - (n : ℝ)| := by
    rcases hn with hlt | hgt
    · have : n ≤ n₀ - ((m : ℤ) + 2) - 1 := by omega
      have hcast : (n : ℝ) ≤ ((n₀ - ((m : ℤ) + 2) - 1 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; exact lt_abs.mpr (Or.inl (by linarith))
    · have : n₀ + ((m : ℤ) + 2) + 1 ≤ n := by omega
      have hcast : ((n₀ + ((m : ℤ) + 2) + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      push_cast at hcast; exact lt_abs.mpr (Or.inr (by linarith))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  rw [show α - (n : ℝ) * (N : ℝ) = (N : ℝ) * (α / (N : ℝ) - (n : ℝ)) by field_simp [hN_pos.ne'],
    abs_mul, abs_of_pos hN_pos]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma periodicBSpline1D_nonneg_and_le (m : ℕ) {N : ℕ} [NeZero N] (L : ℝ)
    (k : Fin N) (u : ℝ) :
    0 ≤ periodicBSpline1D m L k u ∧ periodicBSpline1D m L k u ≤ 2 * (m : ℝ) + 5 := by
  set α : ℝ := u / (L / (N : ℝ)) - ((k : ℕ) : ℝ)
  set n₀ : ℤ := ⌊α / (N : ℝ)⌋
  set M : ℤ := (m : ℤ) + 2
  rw [periodicBSpline1D_def,
    periodicBSplineSum_eq_sum m α (a := n₀ - M) (b := n₀ + M) le_rfl le_rfl]
  refine ⟨Finset.sum_nonneg fun n _ ↦ cardinalBSpline_nonneg m _, ?_⟩
  calc
    (∑ n ∈ Finset.Icc (n₀ - M) (n₀ + M), cardinalBSpline m (α - (n : ℝ) * (N : ℝ)))
      ≤ ∑ _ ∈ Finset.Icc (n₀ - M) (n₀ + M), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ cardinalBSpline_le_one m _
    _ = 2 * (m : ℝ) + 5 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
        have htoNat : (n₀ + M + 1 - (n₀ - M)).toNat = 2 * m + 5 := by dsimp only [M]; omega
        rw [htoNat]; push_cast; ring

private lemma abs_periodicBSpline1D_succ_sub_le (m : ℕ) {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L)
    (k : Fin N) (u v : ℝ) :
    |periodicBSpline1D (m + 1) L k u - periodicBSpline1D (m + 1) L k v| ≤
      ((2 * (m : ℝ) + 9) / (L / (N : ℝ))) * |u - v| := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hh_pos : 0 < L / (N : ℝ) := div_pos hL hN_pos
  set α : ℝ := u / (L / (N : ℝ)) - ((k : ℕ) : ℝ)
  set β : ℝ := v / (L / (N : ℝ)) - ((k : ℕ) : ℝ)
  have hαβ : |α - β| = |u - v| / (L / (N : ℝ)) := by
    simp only [α, β, sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hh_pos]
  suffices hmain : |periodicBSpline1D (m + 1) L k u - periodicBSpline1D (m + 1) L k v| ≤
      (2 * (m : ℝ) + 9) * |α - β| from hmain.trans_eq (by rw [hαβ]; ring)
  rcases le_or_gt 1 |α - β| with hbig | hsmall
  · obtain ⟨hu0, huM⟩ := periodicBSpline1D_nonneg_and_le (m + 1) L k u
    obtain ⟨hv0, hvM⟩ := periodicBSpline1D_nonneg_and_le (m + 1) L k v
    push_cast at huM hvM
    have hbd : |periodicBSpline1D (m + 1) L k u - periodicBSpline1D (m + 1) L k v| ≤
        2 * (m : ℝ) + 7 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · set n₀ : ℤ := ⌊α / (N : ℝ)⌋
    set M : ℤ := ((m + 1 : ℕ) : ℤ) + 2
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
    have hquot_lt : |α / (N : ℝ) - β / (N : ℝ)| < 1 := by
      rw [← sub_div, abs_div, abs_of_pos hN_pos]
      exact (div_le_self (abs_nonneg _) hN_ge).trans_lt hsmall
    have hfl_β_lo : n₀ - 1 ≤ ⌊β / (N : ℝ)⌋ := Int.le_floor.mpr (by
      push_cast; linarith [Int.floor_le (α / (N : ℝ)), (abs_lt.mp hquot_lt).2])
    have hfl_β_hi : ⌊β / (N : ℝ)⌋ ≤ n₀ + 1 := Int.floor_le_iff.mpr (by
      push_cast; linarith [Int.lt_floor_add_one (α / (N : ℝ)), (abs_lt.mp hquot_lt).1])
    rw [periodicBSpline1D_def, periodicBSpline1D_def,
      periodicBSplineSum_eq_sum (m + 1) α (a := n₀ - (M + 1)) (b := n₀ + (M + 1))
        (by omega) (by omega),
      periodicBSplineSum_eq_sum (m + 1) β (a := n₀ - (M + 1)) (b := n₀ + (M + 1))
        (by omega) (by omega), ← Finset.sum_sub_distrib]
    calc
      |∑ n ∈ Finset.Icc (n₀ - (M + 1)) (n₀ + (M + 1)),
          (cardinalBSpline (m + 1) (α - (n : ℝ) * (N : ℝ)) -
            cardinalBSpline (m + 1) (β - (n : ℝ) * (N : ℝ)))|
        ≤ ∑ n ∈ Finset.Icc (n₀ - (M + 1)) (n₀ + (M + 1)),
            |cardinalBSpline (m + 1) (α - (n : ℝ) * (N : ℝ)) -
              cardinalBSpline (m + 1) (β - (n : ℝ) * (N : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Icc (n₀ - (M + 1)) (n₀ + (M + 1)), |α - β| := Finset.sum_le_sum fun n _ ↦ by
          simpa [Real.dist_eq, sub_sub_sub_cancel_right] using
            (lipschitzWith_cardinalBSpline_succ m).dist_le_mul
              (α - (n : ℝ) * (N : ℝ)) (β - (n : ℝ) * (N : ℝ))
      _ = (2 * (m : ℝ) + 9) * |α - β| := by
          rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
          have htoNat : (n₀ + (M + 1) + 1 - (n₀ - (M + 1))).toNat = 2 * m + 9 := by
            dsimp only [M]; omega
          rw [htoNat]; push_cast; ring

section PicBSplineLipschitz

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_mode3D_le_of_entry_le {N N_p : ℕ}
    (A : Matrix (Mode3D N) (Fin N_p) ℂ) {c : ℝ} (hc : 0 ≤ c) (hA : ∀ p j, ‖A p j‖ ≤ c) :
    ‖A‖ ≤ (Fintype.card (Mode3D N) : ℝ) * (Fintype.card (Fin N_p) : ℝ) * c := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Mode3D N) (n := Fin N_p)).trans
    LinearMap.toContinuousLinearMap A
  rw [Matrix.l2_opNorm_def]
  refine T.opNorm_le_bound (by positivity) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hcoord : ∀ p : Mode3D N, ‖(T v) p‖ ≤ (Fintype.card (Fin N_p) : ℝ) * c * ‖v‖ := fun p ↦ by
    change ‖(A *ᵥ v.ofLp) p‖ ≤ _; rw [Matrix.mulVec, dotProduct]
    calc
      ‖∑ j : Fin N_p, A p j * v j‖ ≤ ∑ j : Fin N_p, ‖A p j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin N_p, c * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul (hA p j) (PiLp.norm_apply_le v j) (norm_nonneg _) hc
      _ = (Fintype.card (Fin N_p) : ℝ) * c * ‖v‖ := by simp [mul_assoc]
  rw [EuclideanSpace.norm_sq_eq]
  calc
    (∑ p : Mode3D N, ‖(T v) p‖ ^ 2)
      ≤ ∑ _ : Mode3D N, ((Fintype.card (Fin N_p) : ℝ) * c * ‖v‖) ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord p) 2
    _ = (Fintype.card (Mode3D N) : ℝ) * ((Fintype.card (Fin N_p) : ℝ) * c * ‖v‖) ^ 2 := by simp
    _ ≤ ((Fintype.card (Mode3D N) : ℝ) * (Fintype.card (Fin N_p) : ℝ) * c * ‖v‖) ^ 2 := by
        rcases Nat.eq_zero_or_pos (Fintype.card (Mode3D N)) with hm0 | hm_pos
        · simp [hm0]
        · have hm1 : (1 : ℝ) ≤ (Fintype.card (Mode3D N) : ℝ) := by exact_mod_cast hm_pos
          nlinarith [sq_nonneg ((Fintype.card (Fin N_p) : ℝ) * c * ‖v‖)]

/-- Global Lipschitz continuity in the Euclidean `ℓ² → ℓ²` operator norm of the periodized
order-`(m + 1)` B-spline PIC grid deposition matrix with respect to particle positions `x` for
every `m : ℕ`, `[NeZero N]`, and `0 < L`. -/
theorem exists_lipschitzWith_picBSplineGridMatrix_succ (m : ℕ) {N N_p : ℕ} [NeZero N]
    {L : ℝ} (hL : 0 < L) :
    ∃ K : ℝ≥0, LipschitzWith K (picBSplineGridMatrix (m + 1) (N := N) (N_p := N_p) L) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  set h : ℝ := L / (N : ℝ)
  have hh_pos : 0 < h := div_pos hL hN_pos
  set B : ℝ := 2 * ((m + 1 : ℕ) : ℝ) + 5
  have hB_pos : 0 < B := by positivity
  set C₁ : ℝ := (2 * (m : ℝ) + 9) / h
  set C₃ : ℝ := (Real.sqrt (h ^ 3))⁻¹ * (3 * B ^ 2 * C₁)
  set C_tot : ℝ := (Fintype.card (Mode3D N) : ℝ) * (Fintype.card (Fin N_p) : ℝ) * C₃
  let K : ℝ≥0 := ⟨C_tot, by positivity⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [show (K : ℝ) = C_tot from rfl, dist_eq_norm, dist_eq_norm]
  have hentry : ∀ (p : Mode3D N) (j : Fin N_p),
      ‖(picBSplineGridMatrix (m + 1) (N := N) L x -
        picBSplineGridMatrix (m + 1) (N := N) L y) p j‖ ≤ C₃ * ‖x - y‖ := fun p j ↦ by
    rw [Matrix.sub_apply, picBSplineGridMatrix_apply, picBSplineGridMatrix_apply, ← mul_sub,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, periodicBSpline3D_def,
      periodicBSpline3D_def, Fin.prod_univ_three, Fin.prod_univ_three]
    set a : Fin 3 → ℝ := fun d ↦ periodicBSpline1D (m + 1) L (p d) (x j d)
    set b : Fin 3 → ℝ := fun d ↦ periodicBSpline1D (m + 1) L (p d) (y j d)
    have ha : ∀ d, |a d| ≤ B := fun d ↦ by
      obtain ⟨h0, hM⟩ := periodicBSpline1D_nonneg_and_le (m + 1) L (p d) (x j d)
      exact abs_le.mpr ⟨by linarith, hM⟩
    have hb : ∀ d, |b d| ≤ B := fun d ↦ by
      obtain ⟨h0, hM⟩ := periodicBSpline1D_nonneg_and_le (m + 1) L (p d) (y j d)
      exact abs_le.mpr ⟨by linarith, hM⟩
    have hab : ∀ d : Fin 3, |a d - b d| ≤ C₁ * ‖x - y‖ := fun d ↦
      (abs_periodicBSpline1D_succ_sub_le m hL (p d) (x j d) (y j d)).trans
        (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (x j - y j) d).trans
          (norm_le_pi_norm (x - y) j)) (by positivity))
    have hprod : |a 0 * a 1 * a 2 - b 0 * b 1 * b 2| ≤ (3 * B ^ 2 * C₁) * ‖x - y‖ := by
      have ht0 : |(a 0 - b 0) * (a 1 * a 2)| ≤ B ^ 2 * (C₁ * ‖x - y‖) := by
        rw [abs_mul, abs_mul, sq, mul_comm (B * B)]
        exact mul_le_mul (hab 0) (mul_le_mul (ha 1) (ha 2) (abs_nonneg _) hB_pos.le)
          (by positivity) (by positivity)
      have ht1 : |b 0 * (a 1 - b 1) * a 2| ≤ B ^ 2 * (C₁ * ‖x - y‖) := by
        rw [mul_right_comm, abs_mul, abs_mul, sq]
        exact mul_le_mul (mul_le_mul (hb 0) (ha 2) (abs_nonneg _) hB_pos.le) (hab 1)
          (abs_nonneg _) (by positivity)
      have ht2 : |(b 0 * b 1) * (a 2 - b 2)| ≤ B ^ 2 * (C₁ * ‖x - y‖) := by
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul (mul_le_mul (hb 0) (hb 1) (abs_nonneg _) hB_pos.le) (hab 2)
          (abs_nonneg _) (by positivity)
      rw [show a 0 * a 1 * a 2 - b 0 * b 1 * b 2 =
        (a 0 - b 0) * (a 1 * a 2) + b 0 * (a 1 - b 1) * a 2 + (b 0 * b 1) * (a 2 - b 2) by ring]
      exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans (by linarith)
    rw [show L / (N : ℝ) = h from rfl]
    exact (mul_le_mul_of_nonneg_left hprod
      (inv_nonneg.mpr (Real.sqrt_nonneg (h ^ 3)))).trans_eq (by dsimp only [C₃]; ring)
  exact (l2_opNorm_mode3D_le_of_entry_le _ (mul_nonneg (by positivity) (norm_nonneg (x - y)))
    hentry).trans_eq (by dsimp only [C_tot]; ring)

/-- Global Lipschitz continuity in `Matrix.Norms.L2Operator` of the full FFT-PIC propagator matrix
`x ↦ picMatrix (picBSplineGridMatrix (m + 1) L x)` for every `m : ℕ`, `[NeZero N]`, and `0 < L`. -/
theorem exists_lipschitzWith_picMatrix_picBSplineGridMatrix_succ (m : ℕ) {N N_p : ℕ} [NeZero N]
    {L : ℝ} (hL : 0 < L) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun x ↦ picMatrix (picBSplineGridMatrix (m + 1) (N := N) (N_p := N_p) L x)) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_picBSplineGridMatrix_succ m (N := N) (N_p := N_p) hL
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hsub : picMatrix (picBSplineGridMatrix (m + 1) (N := N) L x) -
      picMatrix (picBSplineGridMatrix (m + 1) (N := N) L y) =
      picMatrix (picBSplineGridMatrix (m + 1) (N := N) L x -
        picBSplineGridMatrix (m + 1) (N := N) L y) := by
    rw [picMatrix_eq_unitaryDFT3D_mul, picMatrix_eq_unitaryDFT3D_mul,
      picMatrix_eq_unitaryDFT3D_mul, Matrix.mul_sub]
  rw [dist_eq_norm, hsub, l2_opNorm_picMatrix, ← dist_eq_norm]
  exact hK.dist_le_mul x y

end PicBSplineLipschitz

/-- Coarsening a uniform 3D grid from mesh spacing `h` (`2n` points per axis) to mesh spacing
`2h` (`n` points per axis) reduces the total 3D grid-point count by an exact factor of `8`. -/
theorem card_mode3D_mul_eight (n : ℕ) :
    8 * Fintype.card (Mode3D n) = Fintype.card (Mode3D (2 * n)) := by
  rw [card_mode3D, card_mode3D]; ring

private lemma sinc_two_mul (θ : ℝ) : Real.sinc (2 * θ) = Real.sinc θ * Real.cos θ := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero hθ), Real.sinc_of_ne_zero hθ,
      Real.sin_two_mul]; field_simp [hθ]

private lemma abs_pow_four (t : ℝ) : |t| ^ 4 = t ^ 4 := by
  calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
    _ = (t ^ 2) ^ 2 := by rw [sq_abs]
    _ = t ^ 4 := by ring

private lemma abs_sinc_pow_eight_sub_sinc_two_mul_sq_le (θ : ℝ) :
    |(Real.sinc θ) ^ 8 - (Real.sinc (2 * θ)) ^ 2| ≤ θ ^ 4 := by
  rcases le_or_gt |θ| 1 with hle | hgt
  · have hsinc_tay : |Real.sinc θ - (1 - θ ^ 2 / 6)| ≤ θ ^ 4 / 100 := by
      by_cases hθ : θ = 0
      · subst hθ; simp
      · have hdiv := div_le_div_of_nonneg_right (Real.sin_bound hle) (abs_nonneg θ)
        have hlhs : |Real.sinc θ - (1 - θ ^ 2 / 6)| = |Real.sin θ - (θ - θ ^ 3 / 6)| / |θ| := by
          rw [Real.sinc_of_ne_zero hθ, ← abs_div]; congr 1; field_simp [hθ]
        have hrhs : (|θ| ^ 5 / 100) / |θ| = θ ^ 4 / 100 := by
          rw [pow_succ |θ| 4, abs_pow_four]; field_simp [abs_ne_zero.mpr hθ]
        rwa [← hlhs, hrhs] at hdiv
    have hcos_tay : |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ θ ^ 4 * (5 / 96) := by
      simpa only [abs_pow_four] using Real.cos_bound hle
    have hθ2_le : θ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg θ) hle
    set s := Real.sinc θ
    set p := 1 - θ ^ 2 / 6
    have hs_abs : |s| ≤ 1 := Real.abs_sinc_le_one θ
    have hp_abs : |p| ≤ 1 := abs_le.mpr ⟨by dsimp only [p]; nlinarith [sq_nonneg θ],
      by dsimp only [p]; nlinarith [sq_nonneg θ]⟩
    have hcube_diff : |s ^ 3 - p ^ 3| ≤ 3 * (θ ^ 4 / 100) := by
      have hquad : |s ^ 2 + s * p + p ^ 2| ≤ 3 := by
        have h1 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg s) hs_abs
        have h2 : p ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg p) hp_abs
        have h3 : |s * p| ≤ 1 := by
          rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg s) hp_abs).trans hs_abs
        have htri := (abs_add_le (s ^ 2 + s * p) (p ^ 2)).trans
          (add_le_add_left (abs_add_le (s ^ 2) (s * p)) _)
        rw [abs_of_nonneg (sq_nonneg s), abs_of_nonneg (sq_nonneg p)] at htri; linarith
      rw [show s ^ 3 - p ^ 3 = (s - p) * (s ^ 2 + s * p + p ^ 2) by ring, abs_mul, mul_comm 3]
      exact mul_le_mul hsinc_tay hquad (abs_nonneg _) (by positivity)
    have hp3_diff : |p ^ 3 - (1 - θ ^ 2 / 2)| ≤ θ ^ 4 / 12 := by
      rw [show p ^ 3 - (1 - θ ^ 2 / 2) = θ ^ 4 * (1 / 12 - θ ^ 2 / 216) by dsimp only [p]; ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ ^ 4)]
      have hbr : |1 / 12 - θ ^ 2 / 216| ≤ 1 / 12 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg θ], by nlinarith [sq_nonneg θ]⟩
      nlinarith [show 0 ≤ θ ^ 4 by positivity]
    have hs3_cos : |s ^ 3 - Real.cos θ| ≤ (1 / 5) * θ ^ 4 := by
      have htri : |s ^ 3 - Real.cos θ| ≤
          |s ^ 3 - p ^ 3| + |p ^ 3 - (1 - θ ^ 2 / 2)| + |(1 - θ ^ 2 / 2) - Real.cos θ| := by
        rw [show s ^ 3 - Real.cos θ =
          (s ^ 3 - p ^ 3) + (p ^ 3 - (1 - θ ^ 2 / 2)) + ((1 - θ ^ 2 / 2) - Real.cos θ) by ring]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      rw [abs_sub_comm (1 - θ ^ 2 / 2)] at htri; nlinarith [show 0 ≤ θ ^ 4 by positivity]
    have hs2_le : |s ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs_abs
    have hsum_le : |s ^ 3 + Real.cos θ| ≤ 2 := by
      refine (abs_add_le (s ^ 3) (Real.cos θ)).trans ?_
      rw [abs_pow]; linarith [pow_le_one₀ (abs_nonneg s) hs_abs (n := 3), Real.abs_cos_le_one θ]
    rw [show s ^ 8 - (Real.sinc (2 * θ)) ^ 2 = s ^ 2 * (s ^ 3 + Real.cos θ) * (s ^ 3 - Real.cos θ)
      by rw [sinc_two_mul]; ring, abs_mul, abs_mul]
    have hprod_le := mul_le_mul (mul_le_mul hs2_le hsum_le (abs_nonneg _) zero_le_one) hs3_cos
      (abs_nonneg _) (by norm_num)
    nlinarith [show 0 ≤ θ ^ 4 by positivity]
  · have ha1 : (Real.sinc θ) ^ 8 ≤ 1 := by
      have ha0 : 0 ≤ (Real.sinc θ) ^ 8 := by positivity
      rw [← abs_of_nonneg ha0, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one θ)
    have hb1 : (Real.sinc (2 * θ)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    have hdiff_le_one : |(Real.sinc θ) ^ 8 - (Real.sinc (2 * θ)) ^ 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [show 0 ≤ (Real.sinc θ) ^ 8 by positivity],
        by linarith [sq_nonneg (Real.sinc (2 * θ))]⟩
    exact hdiff_le_one.trans (by rw [← abs_pow_four]; exact one_le_pow₀ hgt.le)

/-- Fourth-order low-frequency spectral match between the order-7 cardinal B-spline at spacing `h`
and the linear (`m = 1`) cardinal B-spline at coarse spacing `2 * h`: their 3D Fourier transforms
agree through `O((‖k‖ |h|)²)` and satisfy
`|bsplineFourierWeight 7 h k - bsplineFourierWeight 1 (2 * h) k| ≤ (‖k‖ * |h|) ^ 4` for all `h`
and `k`. -/
theorem abs_bsplineFourierWeight_seven_sub_one_two_mul_le (h : ℝ)
    (k : EuclideanSpace ℝ (Fin 3)) :
    |bsplineFourierWeight 7 h k - bsplineFourierWeight 1 (2 * h) k| ≤ (‖k‖ * |h|) ^ 4 := by
  rw [bsplineFourierWeight_def, bsplineFourierWeight_def, Fin.prod_univ_three, Fin.prod_univ_three]
  set θ : Fin 3 → ℝ := fun d ↦ k d * h / 2
  simp_rw [show ∀ d : Fin 3, k d * (2 * h) / 2 = 2 * θ d from fun d ↦ by simp only [θ]; ring]
  set A : Fin 3 → ℝ := fun d ↦ (Real.sinc (θ d)) ^ 8
  set B : Fin 3 → ℝ := fun d ↦ (Real.sinc (2 * θ d)) ^ 2
  have hA : ∀ d, |A d| ≤ 1 := fun d ↦ by
    simp only [A, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  have hB : ∀ d, |B d| ≤ 1 := fun d ↦ by
    simp only [B, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  have h1d : ∀ d, |A d - B d| ≤ (θ d) ^ 4 := fun d ↦
    abs_sinc_pow_eight_sub_sinc_two_mul_sq_le (θ d)
  have ht0 : |(A 0 - B 0) * (A 1 * A 2)| ≤ (θ 0) ^ 4 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (hA 2)).trans (hA 1))).trans (h1d 0)
  have ht1 : |B 0 * (A 1 - B 1) * A 2| ≤ (θ 1) ^ 4 := by
    rw [mul_right_comm, abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (hA 2)).trans (hB 0))).trans (h1d 1)
  have ht2 : |(B 0 * B 1) * (A 2 - B 2)| ≤ (θ 2) ^ 4 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (hB 1)).trans (hB 0))).trans (h1d 2)
  have hnorm4 : (k 0) ^ 4 + (k 1) ^ 4 + (k 2) ^ 4 ≤ ‖k‖ ^ 4 := by
    have hnsq : ‖k‖ ^ 2 = (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]
    rw [show ‖k‖ ^ 4 = (‖k‖ ^ 2) ^ 2 by ring, hnsq]
    nlinarith [sq_nonneg (k 0 * k 1), sq_nonneg (k 0 * k 2), sq_nonneg (k 1 * k 2)]
  calc
    |A 0 * A 1 * A 2 - B 0 * B 1 * B 2|
      ≤ |(A 0 - B 0) * (A 1 * A 2)| + |B 0 * (A 1 - B 1) * A 2| +
          |(B 0 * B 1) * (A 2 - B 2)| := by
        rw [show A 0 * A 1 * A 2 - B 0 * B 1 * B 2 =
          (A 0 - B 0) * (A 1 * A 2) + B 0 * (A 1 - B 1) * A 2 + (B 0 * B 1) * (A 2 - B 2) by ring]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (θ 0) ^ 4 + (θ 1) ^ 4 + (θ 2) ^ 4 := by linarith
    _ ≤ (1 / 16) * ‖k‖ ^ 4 * h ^ 4 := by
        rw [show (θ 0) ^ 4 + (θ 1) ^ 4 + (θ 2) ^ 4 =
          (1 / 16) * ((k 0) ^ 4 + (k 1) ^ 4 + (k 2) ^ 4) * h ^ 4 by simp only [θ]; ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm4 (by norm_num)) (by positivity)
    _ ≤ (‖k‖ * |h|) ^ 4 := by
        rw [mul_pow, abs_pow_four]; nlinarith [show 0 ≤ ‖k‖ ^ 4 * h ^ 4 by positivity]

end ParticleInFourier

end Papers.arxiv_2407_00485

end
