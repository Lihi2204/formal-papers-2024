module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Existence of stationary solutions for some integro-differential equations with the double
   scale anomalous diffusion", arXiv:2411.19383, https://arxiv.org/abs/2411.19383. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19383/README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.SpectralLaplacian

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Double-Scale Fractional Laplacian and Fourier Multiplier Characterization in ℝ³

This module defines the double-scale anomalous diffusion operator
`l := (-Δ)^{s₁} + (-Δ)^{s₂} : H^{2 s₂}(ℝ³) → L²(ℝ³)` (`doubleScaleLaplacianLp`) and the solution
predicate `IsLinearDoubleScaleSolution` for the linear Poisson-type problem
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` in `ℝ³`, establishing:

1. **Spectral symbol and distributional pairing** (`bochnerPlancherel_doubleScaleLaplacianLp_ae`,
   `integral_doubleScaleLaplacianLp_mul_eq`), together with triviality of the kernel
   (`doubleScaleLaplacianLp_injective`, `doubleScaleLaplacianLp_eq_zero_iff`).
2. **Unitary Bochner–Plancherel multiplier equivalence**
   (`isLinearDoubleScaleSolution_iff_bochnerPlancherel`,
   `exists_linearDoubleScaleSolution_iff_memLp_multiplier`,
   `ofMultiplierMemLp`), reducing solvability in `H^{2 s₂}(ℝ³)` and `H²(ℝ³)` (`ofMultiplierMemLpH2`)
   to `L²(ℝ³)` integrability of `p ↦ (‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂))⁻¹ • f̂(p)`.
3. **Exact radial norm-power ball integral in `ℝ³`** (`integral_norm_rpow_ball_r3`,
   `integrableOn_norm_rpow_ball_r3`, `integrableOn_norm_rpow_ball_r3_iff`).

## Main declarations

* `Papers.arxiv_2411_19383.doubleScaleSymbol`, `Papers.arxiv_2411_19383.doubleScaleMultiplier`.
* `Papers.arxiv_2411_19383.doubleScaleLaplacianLp`,
  `Papers.arxiv_2411_19383.bochnerPlancherel_doubleScaleLaplacianLp_ae`,
  `Papers.arxiv_2411_19383.integral_doubleScaleLaplacianLp_mul_eq`,
  `Papers.arxiv_2411_19383.doubleScaleLaplacianLp_injective`,
  `Papers.arxiv_2411_19383.doubleScaleLaplacianLp_eq_zero_iff`.
* `Papers.arxiv_2411_19383.IsLinearDoubleScaleSolution`,
  `Papers.arxiv_2411_19383.isLinearDoubleScaleSolution_iff`,
  `Papers.arxiv_2411_19383.IsLinearDoubleScaleSolution.unique`,
  `Papers.arxiv_2411_19383.isLinearDoubleScaleSolution_iff_bochnerPlancherel`,
  `Papers.arxiv_2411_19383.exists_linearDoubleScaleSolution_iff_memLp_multiplier`,
  `Papers.arxiv_2411_19383.ofMultiplierMemLp`,
  `Papers.arxiv_2411_19383.ofMultiplierMemLpH2`.
* `Papers.arxiv_2411_19383.integral_norm_rpow_ball_r3`,
  `Papers.arxiv_2411_19383.integrableOn_norm_rpow_ball_r3`,
  `Papers.arxiv_2411_19383.integrableOn_norm_rpow_ball_r3_iff`.

## Source correspondence

* `main.tex` (`arXiv:2411.19383v1`):
  * `\label{l}` (eq. `(1.12)`, lines `411–421`): `doubleScaleLaplacianLp`, `doubleScaleSymbol`,
    `bochnerPlancherel_doubleScaleLaplacianLp_ae`.
  * `\label{lp}` (eq. `(4.1)`, lines `1146–1149`, `1195–1241`): `IsLinearDoubleScaleSolution`,
    `doubleScaleLaplacianLp_injective`, `IsLinearDoubleScaleSolution.unique`,
    `exists_linearDoubleScaleSolution_iff_memLp_multiplier`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19383

open Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev
open PaperLib PaperLib.RealFracSobolev
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Real Topology

/-- Spectral symbol `|p|^{2 s₁} + |p|^{2 s₂}` of `(-Δ)^{s₁} + (-Δ)^{s₂}` on `ℝ³`. -/
def doubleScaleSymbol (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂)

/-- Definitional formula for `doubleScaleSymbol`. -/
theorem doubleScaleSymbol_def (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    doubleScaleSymbol s₁ s₂ p = ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) := by rfl

@[simp, grind =]
theorem doubleScaleSymbol_apply (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    doubleScaleSymbol s₁ s₂ p = ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) := by rfl

/-- Radial symmetry `doubleScaleSymbol s₁ s₂ (-p) = doubleScaleSymbol s₁ s₂ p`. -/
theorem doubleScaleSymbol_neg (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    doubleScaleSymbol s₁ s₂ (-p) = doubleScaleSymbol s₁ s₂ p := by
  simp

/-- Nonnegativity of `doubleScaleSymbol s₁ s₂ p`. -/
theorem doubleScaleSymbol_nonneg (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ doubleScaleSymbol s₁ s₂ p :=
  add_nonneg (Real.rpow_nonneg (norm_nonneg p) _) (Real.rpow_nonneg (norm_nonneg p) _)

/-- Strict positivity of `doubleScaleSymbol s₁ s₂ p` for `p ≠ 0`. -/
theorem doubleScaleSymbol_pos {s₁ s₂ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    0 < doubleScaleSymbol s₁ s₂ p := by
  have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hp
  exact add_pos (Real.rpow_pos_of_pos hp_norm _) (Real.rpow_pos_of_pos hp_norm _)

/-- Resolvent Fourier multiplier `(|p|^{2 s₁} + |p|^{2 s₂})⁻¹` on `ℝ³`. -/
def doubleScaleMultiplier (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (doubleScaleSymbol s₁ s₂ p)⁻¹

/-- Definitional formula for `doubleScaleMultiplier`. -/
theorem doubleScaleMultiplier_def (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    doubleScaleMultiplier s₁ s₂ p = (‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂))⁻¹ := by rfl

@[simp, grind =]
theorem doubleScaleMultiplier_apply (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    doubleScaleMultiplier s₁ s₂ p = (‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂))⁻¹ := by rfl

/-- Radial symmetry `doubleScaleMultiplier s₁ s₂ (-p) = doubleScaleMultiplier s₁ s₂ p`. -/
theorem doubleScaleMultiplier_neg (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    doubleScaleMultiplier s₁ s₂ (-p) = doubleScaleMultiplier s₁ s₂ p := by
  simp

/-- Nonnegativity of `doubleScaleMultiplier s₁ s₂ p`. -/
theorem doubleScaleMultiplier_nonneg (s₁ s₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ doubleScaleMultiplier s₁ s₂ p :=
  inv_nonneg.mpr (doubleScaleSymbol_nonneg s₁ s₂ p)

/-- Upper bound `‖p‖ ^ (2 * s₂) * (‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂))⁻¹ ≤ 1` for `0 < s₂`. -/
theorem rpow_two_mul_doubleScaleMultiplier_le_one {s₁ s₂ : ℝ} (hs₂ : 0 < s₂)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ (2 * s₂) * doubleScaleMultiplier s₁ s₂ p ≤ 1 := by
  by_cases hp : p = 0
  · subst hp
    have hs₂' : 2 * s₂ ≠ 0 := by linarith
    simp [Real.zero_rpow hs₂']
  · have hpos : 0 < ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) := doubleScaleSymbol_pos hp
    rw [doubleScaleMultiplier_apply, ← div_eq_mul_inv, div_le_one hpos]
    linarith [Real.rpow_nonneg (norm_nonneg p) (2 * s₁)]

/-- Double-scale fractional Laplacian `l := (-Δ)^{s₁} + (-Δ)^{s₂} : H^{2 s₂}(ℝ³) →L[ℝ] L²(ℝ³)`. -/
def doubleScaleLaplacianLp (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) :
    RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  (fracLapLp hs₁).comp
      (monoCLM (mul_nonneg zero_le_two hs₁) (mul_le_mul_of_nonneg_left hle zero_le_two)) +
    fracLapLp (hs₁.trans hle)

/-- Definitional formula for `doubleScaleLaplacianLp`. -/
theorem doubleScaleLaplacianLp_def (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) :
    doubleScaleLaplacianLp s₁ s₂ hs₁ hle =
      (fracLapLp hs₁).comp
          (monoCLM (mul_nonneg zero_le_two hs₁) (mul_le_mul_of_nonneg_left hle zero_le_two)) +
        fracLapLp (hs₁.trans hle) := by rfl

/-- Pointwise evaluation of `doubleScaleLaplacianLp` as the sum of `(-Δ)^{s₁}` and `(-Δ)^{s₂}`. -/
theorem doubleScaleLaplacianLp_apply (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    (u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)) :
    doubleScaleLaplacianLp s₁ s₂ hs₁ hle u =
      fracLapLp hs₁ (mono (mul_le_mul_of_nonneg_left hle zero_le_two) u) +
        fracLapLp (hs₁.trans hle) u := by
  rw [doubleScaleLaplacianLp_def, add_apply,
    ContinuousLinearMap.comp_apply, monoCLM_apply]

private lemma compLp_ofReal_add (g₁ g₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    Complex.ofRealCLM.compLp (g₁ + g₂) =
      Complex.ofRealCLM.compLp g₁ + Complex.ofRealCLM.compLp g₂ := by
  change Complex.ofRealCLM.compLpL 2 volume (g₁ + g₂) = _
  exact map_add (Complex.ofRealCLM.compLpL 2 volume) g₁ g₂

private lemma compLp_ofReal_injective :
    Function.Injective
      (fun g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ↦
        Complex.ofRealCLM.compLp g) := by
  intro g₁ g₂ h
  have hre := congrArg (Complex.reCLM.compLp) h
  refine Lp.ext ?_
  filter_upwards [Lp.ext_iff.mp hre,
    Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp g₁),
    Complex.ofRealCLM.coeFn_compLp g₁,
    Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp g₂),
    Complex.ofRealCLM.coeFn_compLp g₂] with x h0 h1 h2 h3 h4
  simpa [h1, h2, h3, h4] using h0

/-- Unitary Bochner–Plancherel representation of `doubleScaleLaplacianLp`: almost everywhere on
`ℝ³`, `(l u)ˆ(p) = (‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂)) • û(p)`. -/
theorem bochnerPlancherel_doubleScaleLaplacianLp_ae {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    (u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)) :
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (doubleScaleLaplacianLp s₁ s₂ hs₁ hle u)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleSymbol s₁ s₂ p : ℝ) •
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp u.toLp) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p := by
  let u₁ := mono (mul_le_mul_of_nonneg_left hle zero_le_two) u
  have hu₁ : u₁.toLp = u.toLp := mono_toLp _ u
  rw [doubleScaleLaplacianLp_apply, compLp_ofReal_add, map_add]
  have h1 := bochnerPlancherel_fracLapLp_ae hs₁ u₁
  rw [hu₁] at h1
  have h2 := bochnerPlancherel_fracLapLp_ae (hs₁.trans hle) u
  filter_upwards [Lp.coeFn_add
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (fracLapLp hs₁ u₁)))
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (fracLapLp (hs₁.trans hle) u))), h1, h2] with p hp h1p h2p
  rw [hp, Pi.add_apply, h1p, h2p, ← add_smul, doubleScaleSymbol_apply]

/-- Distributional pairing of `doubleScaleLaplacianLp` against smooth compactly supported test
functions when `0 < s₁ < s₂ < 1`. -/
theorem integral_doubleScaleLaplacianLp_mul_eq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hs₂ : s₂ < 1) (u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂))
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), doubleScaleLaplacianLp s₁ s₂ hs₁.le hs₁₂.le u x * φ x =
      fracLaplacianPairing s₁ (mono (mul_le_mul_of_nonneg_left hs₁₂.le zero_le_two) u) φ +
        fracLaplacianPairing s₂ u φ := by
  have hs₂_pos : 0 < s₂ := hs₁.trans hs₁₂
  let g₁ := fracLapLp hs₁.le (mono (mul_le_mul_of_nonneg_left hs₁₂.le zero_le_two) u)
  let g₂ := fracLapLp hs₂_pos.le u
  have hφ_lp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hint1 : Integrable (fun x ↦ g₁ x * φ x) volume := (Lp.memLp g₁).integrable_mul hφ_lp
  have hint2 : Integrable (fun x ↦ g₂ x * φ x) volume := (Lp.memLp g₂).integrable_mul hφ_lp
  have hcongr : (fun x ↦ doubleScaleLaplacianLp s₁ s₂ hs₁.le hs₁₂.le u x * φ x) =ᵐ[volume]
      fun x ↦ g₁ x * φ x + g₂ x * φ x := by
    filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
    rw [doubleScaleLaplacianLp_apply, hx, Pi.add_apply, add_mul]
  rw [integral_congr_ae hcongr, integral_add hint1 hint2,
    ← fracLaplacianPairing_eq_integral_fracLapLp hs₁ (hs₁₂.trans hs₂) _ hφ hc,
    ← fracLaplacianPairing_eq_integral_fracLapLp hs₂_pos hs₂ u hφ hc]

private lemma ae_ne_zero_r3 : ∀ᵐ p : EuclideanSpace ℝ (Fin 3) ∂volume, p ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))

/-- `doubleScaleLaplacianLp` has no nontrivial zero modes: `l u = 0 ↔ u = 0`. -/
@[simp]
theorem doubleScaleLaplacianLp_eq_zero_iff {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    (u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)) :
    doubleScaleLaplacianLp s₁ s₂ hs₁ hle u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    let U := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp u.toLp)
    have hzero : (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (doubleScaleLaplacianLp s₁ s₂ hs₁ hle u)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) = 0 := by
      rw [hu]
      change Lp.bochnerPlancherelEquiv _ ℂ (Complex.ofRealCLM.compLpL 2 volume 0) = 0
      simp
    have hU_zero : U = 0 := by
      refine Lp.ext ?_
      filter_upwards [bochnerPlancherel_doubleScaleLaplacianLp_ae hs₁ hle u,
        hzero ▸ Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
        ae_ne_zero_r3] with p h1 h2 hp
      have hsym_ne : (doubleScaleSymbol s₁ s₂ p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (doubleScaleSymbol_pos hp).ne'
      have heq : (doubleScaleSymbol s₁ s₂ p : ℂ) * U p = 0 := by
        simpa [Complex.real_smul] using h1.symm.trans h2
      simpa using (mul_eq_zero.mp heq).resolve_left hsym_ne
    have hcomp_zero : Complex.ofRealCLM.compLp u.toLp =
        Complex.ofRealCLM.compLp (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
      have h1 : Complex.ofRealCLM.compLp u.toLp = 0 :=
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).injective
          (by simpa [U] using hU_zero)
      have h2 :
          Complex.ofRealCLM.compLp (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =
            0 :=
        map_zero (Complex.ofRealCLM.compLpL 2 volume)
      exact h1.trans h2.symm
    exact toLp_injective ((compLp_ofReal_injective hcomp_zero).trans toLp_zero.symm)
  · rintro rfl
    exact map_zero _

/-- Injectivity of `doubleScaleLaplacianLp` on `H^{2 s₂}(ℝ³)`. -/
theorem doubleScaleLaplacianLp_injective {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) :
    Function.Injective (doubleScaleLaplacianLp s₁ s₂ hs₁ hle) := by
  intro u₁ u₂ h
  have hsub : doubleScaleLaplacianLp s₁ s₂ hs₁ hle (u₁ - u₂) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((doubleScaleLaplacianLp_eq_zero_iff hs₁ hle _).mp hsub)

/-- Solution predicate for the linear double-scale Poisson-type problem
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` in `ℝ³` (`u ∈ H^{2 s₂}(ℝ³)`, `f ∈ L²(ℝ³)`). -/
def IsLinearDoubleScaleSolution (s₁ s₂ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)) : Prop :=
  ∃ (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) (hf₂ : MemLp f 2 volume),
    doubleScaleLaplacianLp s₁ s₂ hs₁ hle u = hf₂.toLp f

/-- Definitional formula for `IsLinearDoubleScaleSolution`. -/
theorem isLinearDoubleScaleSolution_def (s₁ s₂ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)) :
    IsLinearDoubleScaleSolution s₁ s₂ f u =
      (∃ (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) (hf₂ : MemLp f 2 volume),
        doubleScaleLaplacianLp s₁ s₂ hs₁ hle u = hf₂.toLp f) := by rfl

/-- Characterization of `IsLinearDoubleScaleSolution` when `0 ≤ s₁ ≤ s₂` and `MemLp f 2 volume`
are given. -/
@[simp]
theorem isLinearDoubleScaleSolution_iff {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)} :
    IsLinearDoubleScaleSolution s₁ s₂ f u ↔
      doubleScaleLaplacianLp s₁ s₂ hs₁ hle u = hf₂.toLp f := by
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · intro h
    exact ⟨hs₁, hle, hf₂, h⟩

/-- Uniqueness of solutions in `H^{2 s₂}(ℝ³)` to `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f`. -/
theorem IsLinearDoubleScaleSolution.unique {s₁ s₂ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u₁ u₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (h₁ : IsLinearDoubleScaleSolution s₁ s₂ f u₁)
    (h₂ : IsLinearDoubleScaleSolution s₁ s₂ f u₂) : u₁ = u₂ := by
  rcases h₁ with ⟨hs₁, hle, hf₂, eq₁⟩
  have eq₂ := (isLinearDoubleScaleSolution_iff hs₁ hle hf₂).mp h₂
  exact doubleScaleLaplacianLp_injective hs₁ hle (eq₁.trans eq₂.symm)

/-- Almost-everywhere stability of `IsLinearDoubleScaleSolution` in the source `f`. -/
theorem IsLinearDoubleScaleSolution.congr_ae {s₁ s₂ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (h : IsLinearDoubleScaleSolution s₁ s₂ f₁ u) (hf : f₁ =ᵐ[volume] f₂) :
    IsLinearDoubleScaleSolution s₁ s₂ f₂ u := by
  rcases h with ⟨hs₁, hle, hf₁, heq⟩
  have hf₂ : MemLp f₂ 2 volume := hf₁.ae_eq hf
  refine ⟨hs₁, hle, hf₂, heq.trans ?_⟩
  exact MemLp.toLp_congr hf₁ hf₂ hf

/-- Unitary Bochner–Plancherel characterization of `IsLinearDoubleScaleSolution`: `u` solves
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` iff `û(p) = (‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂))⁻¹ • f̂(p)` a.e. -/
theorem isLinearDoubleScaleSolution_iff_bochnerPlancherel
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)} :
    IsLinearDoubleScaleSolution s₁ s₂ f u ↔
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp u.toLp) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =ᵐ[volume]
        fun p : EuclideanSpace ℝ (Fin 3) ↦
          (doubleScaleMultiplier s₁ s₂ p : ℝ) •
            (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p := by
  rw [isLinearDoubleScaleSolution_iff hs₁ hle hf₂]
  let U := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
    (Complex.ofRealCLM.compLp u.toLp)
  let F := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
    (Complex.ofRealCLM.compLp (hf₂.toLp f))
  constructor
  · intro heq
    have hLU : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (doubleScaleLaplacianLp s₁ s₂ hs₁ hle u)) = F := by
      rw [heq]
    filter_upwards [bochnerPlancherel_doubleScaleLaplacianLp_ae hs₁ hle u,
      Lp.ext_iff.mp hLU, ae_ne_zero_r3] with p hsym hF hp
    have hpos : ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) ≠ 0 := (doubleScaleSymbol_pos hp).ne'
    have h1 : (doubleScaleSymbol s₁ s₂ p : ℝ) • U p = F p := hsym.symm.trans hF
    rw [← h1, smul_smul, doubleScaleMultiplier_apply, doubleScaleSymbol_apply,
      inv_mul_cancel₀ hpos, one_smul]
  · intro hae
    have hLU : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (doubleScaleLaplacianLp s₁ s₂ hs₁ hle u)) = F := by
      refine Lp.ext ?_
      filter_upwards [bochnerPlancherel_doubleScaleLaplacianLp_ae hs₁ hle u, hae,
        ae_ne_zero_r3] with p hsym hu hp
      have hpos : ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) ≠ 0 := (doubleScaleSymbol_pos hp).ne'
      rw [hsym, hu, smul_smul, doubleScaleMultiplier_apply, doubleScaleSymbol_apply,
        mul_inv_cancel₀ hpos, one_smul]
    exact compLp_ofReal_injective
      ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ).injective hLU)

section MultiplierConstructor

private lemma abs_two_pi_rpow_three_cancel :
    |2 * Real.pi| ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) *
      |((2 * Real.pi)⁻¹ : ℝ)| ^
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) = 1 := by
  have h2pi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  rw [abs_of_pos h2pi, abs_of_pos (inv_pos.mpr h2pi),
    ← Real.mul_rpow h2pi.le (inv_nonneg.mpr h2pi.le), mul_inv_cancel₀ h2pi.ne', Real.one_rpow]

private lemma memLp_fourier_of_memLp_bochnerPlancherel
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    {m : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm_bp : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (m p : ℝ) • (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp g) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (m ((2 * Real.pi) • ξ) : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp g) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ξ) 2 volume := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have h2pi_inv : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := inv_ne_zero h2pi
  have hdil := hm_bp.unitaryDilate h2pi
  have hbp_def : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp g) =
      Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin 3)) ℂ (2 * Real.pi)⁻¹ h2pi_inv
        (𝓕 (Complex.ofRealCLM.compLp g)) := by
    rw [Lp.bochnerPlancherelEquiv_def]
    rfl
  refine hdil.ae_eq ?_
  have hcoe := (Measure.quasiMeasurePreserving_smul volume h2pi).ae_eq_comp
    (Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ h2pi_inv (𝓕 (Complex.ofRealCLM.compLp g)))
  filter_upwards [hcoe] with ξ hξ
  dsimp only [Function.comp_apply] at hξ ⊢
  rw [hbp_def, hξ, inv_smul_smul₀ h2pi ξ, smul_comm _ (m ((2 * Real.pi) • ξ)),
    smul_smul, smul_smul, mul_assoc, abs_two_pi_rpow_three_cancel, mul_one]

private lemma scaled_doubleScaleMultiplier_even (s₁ s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • (-ξ)) =
      doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ) := by
  rw [smul_neg, doubleScaleMultiplier_neg]

private lemma memLp_rpow_two_s2_scaled_multiplier {s₁ s₂ : ℝ} (hs₂_pos : 0 < s₂)
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ((2 * Real.pi * ‖ξ‖) ^ (2 * s₂) *
        doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ) : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp g) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ξ) 2 volume := by
  have hF := Lp.memLp (𝓕 (Complex.ofRealCLM.compLp g) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ((2 * Real.pi * ‖ξ‖) ^ (2 * s₂) *
        doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ) : ℝ)) volume := by
    dsimp only [doubleScaleMultiplier, doubleScaleSymbol]
    fun_prop
  refine hF.of_le_mul (c := 1) (hmeas.smul hF.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
  rw [norm_smul, one_mul]
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hnorm_smul : ‖(2 * Real.pi) • ξ‖ = 2 * Real.pi * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
  have hnn : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * s₂) *
      doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (doubleScaleMultiplier_nonneg _ _ _)
  have hle1 : (2 * Real.pi * ‖ξ‖) ^ (2 * s₂) *
      doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ) ≤ 1 := by
    simpa only [hnorm_smul] using
      rpow_two_mul_doubleScaleMultiplier_le_one hs₂_pos ((2 * Real.pi) • ξ)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_of_le_one_left (norm_nonneg _) hle1

private lemma memLp_rpow_two_scaled_multiplier {s₁ s₂ : ℝ}
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hm2 : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp g) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ((2 * Real.pi * ‖ξ‖) ^ (2 : ℝ) *
        doubleScaleMultiplier s₁ s₂ ((2 * Real.pi) • ξ) : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp g) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ξ) 2 volume := by
  have hm2_four_raw := memLp_fourier_of_memLp_bochnerPlancherel g
    (m := fun p ↦ ‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p) hm2
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  refine hm2_four_raw.ae_eq (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]

/-- Construct the unique solution `u ∈ H^{2 s₂}(ℝ³)` of `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` from `L²`
membership of the Bochner–Plancherel multiplier `doubleScaleMultiplier s₁ s₂ • f̂`. -/
def ofMultiplierMemLp {s₁ s₂ : ℝ} (hs₂_pos : 0 < s₂)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    (hm : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume) :
    RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂) :=
  ofRealRadialMultiplier (mul_nonneg zero_le_two hs₂_pos.le) (hf₂.toLp f)
    (scaled_doubleScaleMultiplier_even s₁ s₂)
    (memLp_fourier_of_memLp_bochnerPlancherel (hf₂.toLp f) hm)
    (memLp_rpow_two_s2_scaled_multiplier hs₂_pos (hf₂.toLp f))

/-- `ofMultiplierMemLp` solves `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` in `H^{2 s₂}(ℝ³)`. -/
theorem isLinearDoubleScaleSolution_ofMultiplierMemLp
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂_pos : 0 < s₂) (hle : s₁ ≤ s₂)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    (hm : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume) :
    IsLinearDoubleScaleSolution s₁ s₂ f (ofMultiplierMemLp hs₂_pos hf₂ hm) := by
  rw [isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁ hle hf₂]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hae := bochnerPlancherel_ofRealRadialMultiplier_ae
    (mul_nonneg zero_le_two hs₂_pos.le) (hf₂.toLp f)
    (scaled_doubleScaleMultiplier_even s₁ s₂)
    (memLp_fourier_of_memLp_bochnerPlancherel (hf₂.toLp f) hm)
    (memLp_rpow_two_s2_scaled_multiplier hs₂_pos (hf₂.toLp f))
  filter_upwards [hae] with p hp
  rw [ofMultiplierMemLp, hp, smul_inv_smul₀ h2pi]

/-- Squared `L²` norm of `ofMultiplierMemLp` on the Bochner–Plancherel side. -/
theorem norm_toLp_sq_ofMultiplierMemLp
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂_pos : 0 < s₂) (hle : s₁ ≤ s₂)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    (hm : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume) :
    ‖(ofMultiplierMemLp hs₂_pos hf₂ hm).toLp‖ ^ 2 =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
          ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2 := by
  let u := ofMultiplierMemLp hs₂_pos hf₂ hm
  let U := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ (Complex.ofRealCLM.compLp u.toLp)
  have hnorm_ofReal : ‖Complex.ofRealCLM.compLp u.toLp‖ = ‖u.toLp‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp] with x hx
    simp [hx]
  have hU_norm : ‖u.toLp‖ ^ 2 = ∫ p : EuclideanSpace ℝ (Fin 3), ‖U p‖ ^ 2 := by
    rw [← hnorm_ofReal, ← Lp.norm_bochnerPlancherelEquiv, norm_sq_eq_re_inner (𝕜 := ℂ),
      L2.inner_def, RCLike.re_to_complex]
    change Complex.reCLM (∫ p, ⟪U p, U p⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner U U)]
    exact integral_congr_ae (.of_forall fun p ↦ by simp [Complex.reCLM_apply, ← Complex.ofReal_pow])
  rw [hU_norm]
  have hae := (isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁ hle hf₂).mp
    (isLinearDoubleScaleSolution_ofMultiplierMemLp hs₁ hs₂_pos hle hf₂ hm)
  refine integral_congr_ae ?_
  filter_upwards [hae] with p hp
  rw [hp, norm_smul, Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p), mul_pow]

/-- Solvability of `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` in `H^{2 s₂}(ℝ³)` (`0 ≤ s₁ ≤ s₂`, `0 < s₂`,
`f ∈ L²(ℝ³)`) is equivalent to `L²` membership of `doubleScaleMultiplier s₁ s₂ • f̂`. -/
theorem exists_linearDoubleScaleSolution_iff_memLp_multiplier
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂_pos : 0 < s₂) (hle : s₁ ≤ s₂)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume) :
    (∃ u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
        IsLinearDoubleScaleSolution s₁ s₂ f u) ↔
      MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleMultiplier s₁ s₂ p : ℝ) •
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume := by
  constructor
  · rintro ⟨u, hu⟩
    have hae := (isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁ hle hf₂).mp hu
    exact (Lp.memLp _).ae_eq hae
  · intro hm
    exact ⟨ofMultiplierMemLp hs₂_pos hf₂ hm,
      isLinearDoubleScaleSolution_ofMultiplierMemLp hs₁ hs₂_pos hle hf₂ hm⟩

/-- Construct an `H²(ℝ³)` solution `u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2` when both
`doubleScaleMultiplier s₁ s₂ • f̂` and `p ↦ ‖p‖² * doubleScaleMultiplier s₁ s₂ p • f̂ p` lie in
`L²(ℝ³)`. -/
def ofMultiplierMemLpH2 {s₁ s₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    (hm : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume)
    (hm2 : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume) :
    RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2 :=
  ofRealRadialMultiplier zero_le_two (hf₂.toLp f)
    (scaled_doubleScaleMultiplier_even s₁ s₂)
    (memLp_fourier_of_memLp_bochnerPlancherel (hf₂.toLp f) hm)
    (memLp_rpow_two_scaled_multiplier (hf₂.toLp f) hm2)

/-- `mono _ (ofMultiplierMemLpH2 ...)` solves `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` in `H^{2 s₂}(ℝ³)`. -/
theorem isLinearDoubleScaleSolution_mono_ofMultiplierMemLpH2
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂_lt : s₂ < 1) (hle : s₁ ≤ s₂)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    (hm : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume)
    (hm2 : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume) :
    IsLinearDoubleScaleSolution s₁ s₂ f
      (mono (by linarith : 2 * s₂ ≤ 2) (ofMultiplierMemLpH2 hf₂ hm hm2)) := by
  rw [isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁ hle hf₂, mono_toLp]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hae := bochnerPlancherel_ofRealRadialMultiplier_ae zero_le_two (hf₂.toLp f)
    (scaled_doubleScaleMultiplier_even s₁ s₂)
    (memLp_fourier_of_memLp_bochnerPlancherel (hf₂.toLp f) hm)
    (memLp_rpow_two_scaled_multiplier (hf₂.toLp f) hm2)
  filter_upwards [hae] with p hp
  rw [ofMultiplierMemLpH2, hp, smul_inv_smul₀ h2pi]

/-- Bochner–Plancherel transform of `ofMultiplierMemLpH2`. -/
theorem bochnerPlancherel_ofMultiplierMemLpH2_ae
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂_lt : s₂ < 1) (hle : s₁ ≤ s₂)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    (hm : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume)
    (hm2 : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume) :
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (ofMultiplierMemLpH2 hf₂ hm hm2).toLp) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleMultiplier s₁ s₂ p : ℝ) •
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p := by
  simpa only [mono_toLp] using
    (isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁ hle hf₂).mp
      (isLinearDoubleScaleSolution_mono_ofMultiplierMemLpH2 hs₁ hs₂_lt hle hf₂ hm hm2)

end MultiplierConstructor

section RadialBallIntegralsR3

/-- Volume of the unit ball in `ℝ³` equals `4 * π / 3`. -/
theorem volume_real_unitBall_r3 :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Integrability of `p ↦ ‖p‖ ^ α` on `ball 0 R` in `ℝ³` when `-3 < α`. -/
theorem integrableOn_norm_rpow_ball_r3 {α : ℝ} (hα : -3 < α) (R : ℝ) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ α) (ball 0 R) volume := by
  refine integrableOn_norm_rpow_ball (mu := volume) ?_
  rw [finrank_euclideanSpace_fin]
  norm_num
  exact hα

/-- Characterization of integrability of `p ↦ ‖p‖ ^ α` on `ball 0 R` (`0 < R`) in `ℝ³`. -/
theorem integrableOn_norm_rpow_ball_r3_iff {α R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ α) (ball 0 R) volume ↔ -3 < α := by
  rw [integrableOn_norm_rpow_ball_iff (mu := volume) hR, finrank_euclideanSpace_fin]
  norm_num

/-- Exact radial integral `∫_{‖p‖ < R} ‖p‖ ^ α dp = 4 * π * R ^ (3 + α) / (3 + α)` in `ℝ³` for
`-3 < α` and `0 ≤ R`. -/
theorem integral_norm_rpow_ball_r3 {α : ℝ} (hα : -3 < α) {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖p‖ ^ α =
      4 * Real.pi * R ^ (3 + α) / (3 + α) := by
  have h := integral_norm_rpow_ball (E := EuclideanSpace ℝ (Fin 3)) (mu := volume) (s := α)
    (by rw [finrank_euclideanSpace_fin]; norm_num; exact hα) hR
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, volume_real_unitBall_r3] at h
  rw [h]
  ring

end RadialBallIntegralsR3

end Papers.arxiv_2411_19383
