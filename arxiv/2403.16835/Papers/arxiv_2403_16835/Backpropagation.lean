module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Noemi Naujoks, and Otmar
Scherzer, "Diffraction Tomography for a Generalized Incident Field", arXiv:2403.16835 (v1),
https://arxiv.org/abs/2403.16835. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_16835/README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Papers.arxiv_2403_16835.BeamConvolution
public import Papers.arxiv_2403_16835.FrequencyGeometry

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unitary Angular Fourier Transform, Backpropagation Formula, and Two-Step TSVD Convergence

Formalizes the Fourier-inversion and backpropagation reconstruction theory in Section 3.2 of
Kirisits, Naujoks, and Scherzer, *Diffraction
Tomography for a Generalized Incident Field* (`arXiv:2403.16835v1`):

* Unitary $L^2(\mathbb{R}^2)$ angular Fourier operator `angularFourier2DL2` built from the
  Bochner–Plancherel isometry `MeasureTheory.Lp.bochnerPlancherelEquiv`, together with its
  almost-everywhere agreement with `angularFourier2D` on $L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$
  (and in particular on compactly supported $L^2(\mathbb{R}^2)$ scattering potentials).
* Low-pass filtered Fourier approximations `lowPassApproxL2` and `lowPassApprox`
  (`\eqref{eq:f_bp}`), integrability of every $L^2(\mathbb{R}^2)$ frequency profile over the
  bounded coverage region $T(\mathcal{U})$, and **Theorem 3** (`\label{thm:backprop}`,
  `\eqref{eq:fbp}`): Banach-indicatrix change of variables from $T(\mathcal{U})$ to $\mathcal{U}$
  for both `angularFourier2DL2` and pointwise `angularFourier2D`, plus explicit piecewise
  $\{2, 1\}$-multiplicity formulas via Lemma 3.2 (`ae_banachIndicatrix_freqCoverageMap`).
* Two-step TSVD backpropagated reconstruction `backpropagatedSolution` (`\eqref{eq:approxfbp}`),
  $2\pi$-periodic $k$-space angular slices `kSpaceTargetSlice`, and uniform noiseless convergence
  `tendstoUniformly_backpropagatedSolution_lowPassApprox` as $N \to \infty$ when all beam Fourier
  coefficients $a_n$ are nonzero, together with concrete non-vacuity on `diskSample d`.

## Main declarations

* `Papers.arxiv_2403_16835.angularFourier2DL2`,
  `Papers.arxiv_2403_16835.coeFn_angularFourier2DL2_toLp`,
  `Papers.arxiv_2403_16835.coeFn_angularFourier2DL2_toLp_of_ae_ball`.
* `Papers.arxiv_2403_16835.lowPassApproxL2`, `Papers.arxiv_2403_16835.lowPassApprox`,
  `Papers.arxiv_2403_16835.lowPassApproxL2_toLp_eq_lowPassApprox`,
  `Papers.arxiv_2403_16835.integrableOn_freqCoverage_lp`,
  `Papers.arxiv_2403_16835.integral_freqCoverage_angularFourier2DL2`,
  `Papers.arxiv_2403_16835.integral_freqCoverage_angularFourier2D`,
  `Papers.arxiv_2403_16835.integral_freqCoverage_angularFourier2D_piecewise`.
* `Papers.arxiv_2403_16835.backpropagatedSolution`,
  `Papers.arxiv_2403_16835.backpropagatedSolution_eq_piecewise`,
  `Papers.arxiv_2403_16835.kSpaceTargetSlice`,
  `Papers.arxiv_2403_16835.memLp_kSpaceTargetSlice`,
  `Papers.arxiv_2403_16835.tendstoUniformly_backpropagatedSolution_lowPassApprox`,
  `Papers.arxiv_2403_16835.tendsto_backpropagatedSolution_lowPassApprox`,
  `Papers.arxiv_2403_16835.exists_beam_and_tendstoUniformly_diskSample`.

## Source correspondence

* `arXiv:2403.16835v1`, Section 3.2:
  * `k`-space slice $g(k, \cdot) = \mathcal{F}f(\mathbf{h}(k) - k_0 \mathbf{s}(\cdot))$
    (`inversion.tex:12`): `kSpaceTargetSlice`, `periodic_kSpaceTargetSlice`,
    `contDiff_kSpaceTargetSlice`, `memLp_kSpaceTargetSlice`.
  * `\eqref{eq:f_bp}` (`inversion.tex:140-142`): `angularFourier2DL2`, `lowPassApproxL2`,
    `lowPassApprox`, `lowPassApproxL2_toLp_eq_lowPassApprox`, `integrableOn_freqCoverage_lp`.
  * `\label{thm:backprop}`, `\eqref{eq:fbp}` (`inversion.tex:236-270`):
    `integral_freqCoverage_angularFourier2DL2`, `integral_freqCoverage_angularFourier2D`,
    `integral_freqCoverage_angularFourier2DL2_piecewise`,
    `integral_freqCoverage_angularFourier2D_piecewise`,
    `lowPassApproxL2_eq_integral_freqAngleDomain`, `lowPassApprox_eq_integral_freqAngleDomain`.
  * `\eqref{eq:approxfbp}` and two-step TSVD convergence (`inversion.tex:271-285`):
    `backpropagatedSolution`, `backpropagatedSolution_eq_piecewise`,
    `tendstoUniformly_backpropagatedSolution_lowPassApprox`,
    `tendsto_backpropagatedSolution_lowPassApprox`,
    `exists_beam_and_tendstoUniformly_diskSample`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_16835

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace

/-! ### 1. Unitary $L^2(\mathbb{R}^2)$ Angular Fourier Transform and Low-Pass Approximation -/

section UnitaryFourierAndBackpropTheorem

/-- Canonical unitary angular-frequency Fourier operator on $L^2(\mathbb{R}^2)$, defined via the
two-dimensional Bochner–Plancherel linear isometric equivalence. -/
def angularFourier2DL2 :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ 2

lemma angularFourier2DL2_def :
    angularFourier2DL2 = MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace ℂ 2 := by rfl

/-- Plancherel norm preservation `‖angularFourier2DL2 f‖ = ‖f‖` on $L^2(\mathbb{R}^2)$. -/
theorem norm_angularFourier2DL2 (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖angularFourier2DL2 f‖ = ‖f‖ :=
  angularFourier2DL2.norm_map f

/-- Parseval inner-product preservation on $L^2(\mathbb{R}^2)$ for `angularFourier2DL2`. -/
theorem inner_angularFourier2DL2 (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⟪angularFourier2DL2 f, angularFourier2DL2 g⟫_ℂ = ⟪f, g⟫_ℂ :=
  angularFourier2DL2.inner_map_map f g

private lemma bochnerFourier_eq_angularFourier2D (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.bochnerFourier f ξ = angularFourier2D f ξ := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
    simp [finrank_euclideanSpace]
  rw [MeasureTheory.bochnerFourier_def, hfin, show (-(2 : ℝ) / 2 : ℝ) = -1 by ring,
    Real.rpow_neg_one, angularFourier2D_def, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, real_inner_comm]
  congr 2
  ring

/-- On $L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$, the unitary operator `angularFourier2DL2`
agrees almost everywhere with the pointwise integral `angularFourier2D`. -/
theorem coeFn_angularFourier2DL2_toLp {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume) (hf_int : Integrable f volume) :
    (angularFourier2DL2 (hf.toLp f) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      angularFourier2D f := by
  filter_upwards [hf_int.coeFn_bochnerPlancherelEquiv_toLp hf] with ξ hξ
  rw [angularFourier2DL2_def, MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace_def]
  exact hξ.trans (bochnerFourier_eq_angularFourier2D f ξ)

/-- For any $f \in L^2(\mathbb{R}^2)$ vanishing almost everywhere outside $B_{r_s}(0)$,
`angularFourier2DL2 (hf.toLp f)` agrees almost everywhere with `angularFourier2D f`. -/
theorem coeFn_angularFourier2DL2_toLp_of_ae_ball {r_s : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0) :
    (angularFourier2DL2 (hf.toLp f) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      angularFourier2D f :=
  coeFn_angularFourier2DL2_toLp hf (integrable_of_memLp_two_of_ae_ball hf hsupp)

/-- Low-pass filtered Fourier approximation on $L^2(\mathbb{R}^2)$, defined as
$(2\pi)^{-1} \int_{T(\mathcal{U})} (\mathcal{F}_2 f)(y) e^{i \langle y, r \rangle}\,dy$. -/
def lowPassApproxL2 (k₀ : ℝ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ y in freqCoverageMap k₀ '' freqAngleDomain k₀,
      (angularFourier2DL2 f : EuclideanSpace ℝ (Fin 2) → ℂ) y *
        Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ))

lemma lowPassApproxL2_def (k₀ : ℝ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (r : EuclideanSpace ℝ (Fin 2)) :
    lowPassApproxL2 k₀ f r = (2 * Real.pi : ℂ)⁻¹ *
      ∫ y in freqCoverageMap k₀ '' freqAngleDomain k₀,
        (angularFourier2DL2 f : EuclideanSpace ℝ (Fin 2) → ℂ) y *
          Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ)) := by rfl

/-- Pointwise low-pass filtered Fourier approximation, defined as
$(2\pi)^{-1} \int_{T(\mathcal{U})} \mathcal{F}f(y) e^{i \langle y, r \rangle}\,dy$. -/
def lowPassApprox (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ y in freqCoverageMap k₀ '' freqAngleDomain k₀,
      angularFourier2D f y * Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ))

lemma lowPassApprox_def (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    lowPassApprox k₀ f r = (2 * Real.pi : ℂ)⁻¹ *
      ∫ y in freqCoverageMap k₀ '' freqAngleDomain k₀,
        angularFourier2D f y * Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ)) := by rfl

/-- Equality of `lowPassApproxL2` and `lowPassApprox` on
$L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$. -/
theorem lowPassApproxL2_toLp_eq_lowPassApprox (k₀ : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume) (hf_int : Integrable f volume) (r : EuclideanSpace ℝ (Fin 2)) :
    lowPassApproxL2 k₀ (hf.toLp f) r = lowPassApprox k₀ f r := by
  rw [lowPassApproxL2_def, lowPassApprox_def]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae
    ((coeFn_angularFourier2DL2_toLp hf hf_int).mono fun _ hy ↦ by dsimp only; rw [hy]))

/-- Equality of `lowPassApproxL2` and `lowPassApprox` when $f \in L^2(\mathbb{R}^2)$ vanishes a.e.
outside $B_{r_s}(0)$. -/
theorem lowPassApproxL2_toLp_eq_lowPassApprox_of_ae_ball (k₀ : ℝ) {r_s : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (r : EuclideanSpace ℝ (Fin 2)) :
    lowPassApproxL2 k₀ (hf.toLp f) r = lowPassApprox k₀ f r :=
  lowPassApproxL2_toLp_eq_lowPassApprox k₀ hf (integrable_of_memLp_two_of_ae_ball hf hsupp) r

/-- The frequency coverage region $T(\mathcal{U})$ is contained in the closed disk of radius
$2 |k_0|$ around the origin. -/
theorem image_freqCoverageMap_subset_closedBall (k₀ : ℝ) :
    freqCoverageMap k₀ '' freqAngleDomain k₀ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * |k₀|) := by
  rintro _ ⟨p, hp, rfl⟩
  by_cases hk₀ : 0 ≤ k₀
  · rw [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg hk₀]
    exact norm_freqCoverageMap_le hk₀ hp
  · have hp_mem := hp
    rw [freqAngleDomain_def, Set.mem_prod] at hp_mem
    linarith [hp_mem.1.1, hp_mem.1.2]

/-- The frequency coverage region $T(\mathcal{U})$ has finite two-dimensional Lebesgue measure. -/
theorem volume_image_freqCoverageMap_lt_top (k₀ : ℝ) :
    volume (freqCoverageMap k₀ '' freqAngleDomain k₀) < ⊤ :=
  (measure_mono (image_freqCoverageMap_subset_closedBall k₀)).trans_lt
    (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * |k₀|)).measure_lt_top

private lemma norm_exp_I_mul_inner (y r : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ))‖ = 1 := by
  rw [show Complex.I * (⟪y, r⟫_ℝ : ℂ) = (⟪y, r⟫_ℝ : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every $F \in L^2(\mathbb{R}^2)$ is integrable on `freqCoverageMap k₀ '' freqAngleDomain k₀`. -/
theorem integrableOn_freqCoverage_lp (k₀ : ℝ)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    IntegrableOn F (freqCoverageMap k₀ '' freqAngleDomain k₀) volume := by
  let _inst : IsFiniteMeasure
      (volume.restrict (freqCoverageMap k₀ '' freqAngleDomain k₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_image_freqCoverageMap_lt_top k₀⟩
  exact ((Lp.memLp F).restrict _).integrable one_le_two

/-- Integrability of $y \mapsto F(y) e^{i \langle y, r \rangle}$ over $T(\mathcal{U})$ for every
$F \in L^2(\mathbb{R}^2)$ and $r \in \mathbb{R}^2$. -/
theorem integrableOn_freqCoverage_lp_mul_exp (k₀ : ℝ)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (r : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun y ↦ (F : EuclideanSpace ℝ (Fin 2) → ℂ) y *
      Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ)))
      (freqCoverageMap k₀ '' freqAngleDomain k₀) volume := by
  have hexp_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (Continuous.inner continuous_id continuous_const)))
  have h := (integrableOn_freqCoverage_lp k₀ F).bdd_mul
    hexp_cont.aestronglyMeasurable (Eventually.of_forall fun y ↦ (norm_exp_I_mul_inner y r).le)
  exact h.congr (.of_forall fun y ↦ mul_comm _ _)

private lemma cpx_mul_weight_eq_real_smul (z : ℂ) (w : ℝ) : z * (w : ℂ) = w • z := by
  rw [Complex.real_smul, mul_comm]

/-- Banach-indicatrix change-of-variables formula for the low-pass Fourier integral of any
$f \in L^2(\mathbb{R}^2)$ (unitary $L^2$ form). -/
theorem integral_freqCoverage_angularFourier2DL2 (k₀ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (r : EuclideanSpace ℝ (Fin 2)) :
    (∫ y in freqCoverageMap k₀ '' freqAngleDomain k₀,
        (angularFourier2DL2 f : EuclideanSpace ℝ (Fin 2) → ℂ) y *
          Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ))) =
      ∫ p in freqAngleDomain k₀,
        (angularFourier2DL2 f : EuclideanSpace ℝ (Fin 2) → ℂ) (freqCoverageMap k₀ p) *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| /
            ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ) : ℝ) : ℂ) := by
  rw [integral_image_freqCoverageMap k₀ (fun y : EuclideanSpace ℝ (Fin 2) ↦
    (angularFourier2DL2 f : EuclideanSpace ℝ (Fin 2) → ℂ) y *
      Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ)))]
  exact setIntegral_congr_fun (measurableSet_freqAngleDomain k₀)
    fun _ _ ↦ (cpx_mul_weight_eq_real_smul _ _).symm

/-- Banach-indicatrix change-of-variables formula for the low-pass Fourier integral of pointwise
`angularFourier2D f`. -/
theorem integral_freqCoverage_angularFourier2D (k₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : EuclideanSpace ℝ (Fin 2)) :
    (∫ y in freqCoverageMap k₀ '' freqAngleDomain k₀,
        angularFourier2D f y * Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ))) =
      ∫ p in freqAngleDomain k₀,
        angularFourier2D f (freqCoverageMap k₀ p) *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| /
            ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ) : ℝ) : ℂ) := by
  rw [integral_image_freqCoverageMap k₀ (fun y : EuclideanSpace ℝ (Fin 2) ↦
    angularFourier2D f y * Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ)))]
  exact setIntegral_congr_fun (measurableSet_freqAngleDomain k₀)
    fun _ _ ↦ (cpx_mul_weight_eq_real_smul _ _).symm

private lemma ae_banachIndicatrix_toNat_cast (k₀ : ℝ) :
    ∀ᵐ p ∂volume.restrict (freqAngleDomain k₀),
      ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ) =
        if p.2 < 0 then (2 : ℝ) else 1 := by
  filter_upwards [ae_banachIndicatrix_freqCoverageMap k₀] with p hp
  rw [hp]; split_ifs <;> norm_num

/-- Explicit piecewise $\{2, 1\}$-multiplicity evaluation of the low-pass Fourier integral for
`angularFourier2DL2` using `ae_banachIndicatrix_freqCoverageMap`. -/
theorem integral_freqCoverage_angularFourier2DL2_piecewise (k₀ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (r : EuclideanSpace ℝ (Fin 2)) :
    (∫ y in freqCoverageMap k₀ '' freqAngleDomain k₀,
        (angularFourier2DL2 f : EuclideanSpace ℝ (Fin 2) → ℂ) y *
          Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ))) =
      ∫ p in freqAngleDomain k₀,
        (angularFourier2DL2 f : EuclideanSpace ℝ (Fin 2) → ℂ) (freqCoverageMap k₀ p) *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ) := by
  rw [integral_freqCoverage_angularFourier2DL2]
  exact integral_congr_ae ((ae_banachIndicatrix_toNat_cast k₀).mono
    fun _ hp ↦ by dsimp only; rw [hp])

/-- Explicit piecewise $\{2, 1\}$-multiplicity evaluation of the low-pass Fourier integral for
pointwise `angularFourier2D f` using `ae_banachIndicatrix_freqCoverageMap`. -/
theorem integral_freqCoverage_angularFourier2D_piecewise (k₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : EuclideanSpace ℝ (Fin 2)) :
    (∫ y in freqCoverageMap k₀ '' freqAngleDomain k₀,
        angularFourier2D f y * Complex.exp (Complex.I * (⟪y, r⟫_ℝ : ℂ))) =
      ∫ p in freqAngleDomain k₀,
        angularFourier2D f (freqCoverageMap k₀ p) *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ) := by
  rw [integral_freqCoverage_angularFourier2D]
  exact integral_congr_ae ((ae_banachIndicatrix_toNat_cast k₀).mono
    fun _ hp ↦ by dsimp only; rw [hp])

/-- Frequency-angle integral formula for `lowPassApproxL2 k₀ f r`. -/
theorem lowPassApproxL2_eq_integral_freqAngleDomain (k₀ : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (r : EuclideanSpace ℝ (Fin 2)) :
    lowPassApproxL2 k₀ f r = (2 * Real.pi : ℂ)⁻¹ *
      ∫ p in freqAngleDomain k₀,
        (angularFourier2DL2 f : EuclideanSpace ℝ (Fin 2) → ℂ) (freqCoverageMap k₀ p) *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| /
            ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ) : ℝ) : ℂ) := by
  rw [lowPassApproxL2_def, integral_freqCoverage_angularFourier2DL2]

/-- Frequency-angle integral formula for `lowPassApprox k₀ f r`. -/
theorem lowPassApprox_eq_integral_freqAngleDomain (k₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : EuclideanSpace ℝ (Fin 2)) :
    lowPassApprox k₀ f r = (2 * Real.pi : ℂ)⁻¹ *
      ∫ p in freqAngleDomain k₀,
        angularFourier2D f (freqCoverageMap k₀ p) *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| /
            ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ) : ℝ) : ℂ) := by
  rw [lowPassApprox_def, integral_freqCoverage_angularFourier2D]

end UnitaryFourierAndBackpropTheorem

/-! ### 2. Two-Step TSVD Backpropagated Solution and Uniform Noiseless Convergence -/

section BackpropagatedConvergence

/-- Two-step TSVD backpropagated reconstruction formula integrating
$(\mathcal{A}^\dagger_N m(k))(\varphi)$ against
$e^{i \langle T(k, \varphi), r \rangle} |\det \nabla T(k, \varphi)| /
\mathrm{Card}(T^{-1}(T(k, \varphi)))$ over $\mathcal{U}$. -/
def backpropagatedSolution (k₀ : ℝ) (a : Lp ℂ 2 normalizedAngleMeasure)
    (m : ℝ → Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ p in freqAngleDomain k₀,
      beamTsvdFun a (m p.1) N p.2 *
        Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
        ((|jacobianDetFreqCoverage k₀ p| /
          ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ) : ℝ) : ℂ)

lemma backpropagatedSolution_def (k₀ : ℝ) (a : Lp ℂ 2 normalizedAngleMeasure)
    (m : ℝ → Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) (r : EuclideanSpace ℝ (Fin 2)) :
    backpropagatedSolution k₀ a m N r = (2 * Real.pi : ℂ)⁻¹ *
      ∫ p in freqAngleDomain k₀,
        beamTsvdFun a (m p.1) N p.2 *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| /
            ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ) : ℝ) : ℂ) := by rfl

/-- Explicit piecewise $\{2, 1\}$-multiplicity formula for `backpropagatedSolution` using
`ae_banachIndicatrix_freqCoverageMap`. -/
theorem backpropagatedSolution_eq_piecewise (k₀ : ℝ) (a : Lp ℂ 2 normalizedAngleMeasure)
    (m : ℝ → Lp ℂ 2 normalizedAngleMeasure) (N : ℕ) (r : EuclideanSpace ℝ (Fin 2)) :
    backpropagatedSolution k₀ a m N r = (2 * Real.pi : ℂ)⁻¹ *
      ∫ p in freqAngleDomain k₀,
        beamTsvdFun a (m p.1) N p.2 *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ) := by
  rw [backpropagatedSolution_def]
  congr 1
  exact integral_congr_ae ((ae_banachIndicatrix_toNat_cast k₀).mono
    fun _ hp ↦ by dsimp only; rw [hp])

/-- Angular $k$-space target slice $g(k, \varphi) = \mathcal{F}f(T(k, \varphi))$. -/
def kSpaceTargetSlice (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (k φ : ℝ) : ℂ :=
  angularFourier2D f (freqCoverageMap k₀ (k, φ))

lemma kSpaceTargetSlice_def (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (k φ : ℝ) :
    kSpaceTargetSlice k₀ f k φ = angularFourier2D f (freqCoverageMap k₀ (k, φ)) := by rfl

/-- For every fixed frequency $k$, `kSpaceTargetSlice k₀ f k` is $2\pi$-periodic. -/
theorem periodic_kSpaceTargetSlice (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℝ) :
    Function.Periodic (kSpaceTargetSlice k₀ f k) (2 * Real.pi) := fun φ ↦ by
  simp only [kSpaceTargetSlice_def, freqCoverageMap_def, unitCircleParam_add_two_pi]

/-- When $f \in L^2(\mathbb{R}^2)$ vanishes a.e. outside $B_{r_s}(0)$, `kSpaceTargetSlice k₀ f k`
is smooth ($C^\infty$) in $\varphi \in \mathbb{R}$ for every fixed $k \in \mathbb{R}$. -/
theorem contDiff_kSpaceTargetSlice (k₀ : ℝ) {r_s : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0) (k : ℝ) :
    ContDiff ℝ ∞ (kSpaceTargetSlice k₀ f k) := by
  have hmap : ContDiff ℝ ∞ (fun φ : ℝ ↦ freqCoverageMap k₀ (k, φ)) := by
    have heq : (fun φ : ℝ ↦ freqCoverageMap k₀ (k, φ)) = fun φ : ℝ ↦
        planarPt (k - k₀ * Real.cos φ) (kappa k₀ k - k₀ * Real.sin φ) := by
      ext φ i; fin_cases i <;> simp
    rw [heq]
    exact contDiff_planarPt.comp
      ((contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).prodMk
        (contDiff_const.sub (contDiff_const.mul Real.contDiff_sin)))
  rw [funext (kSpaceTargetSlice_def k₀ f k)]
  exact (contDiff_angularFourier2D hf hsupp).comp hmap

/-- For any $f \in L^2(\mathbb{R}^2)$ vanishing a.e. outside $B_{r_s}(0)$ and any $k$,
`kSpaceTargetSlice k₀ f k` belongs to `Lp ℂ 2 normalizedAngleMeasure`. -/
theorem memLp_kSpaceTargetSlice (k₀ k : ℝ) {r_s : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0) :
    MemLp (kSpaceTargetSlice k₀ f k) 2 normalizedAngleMeasure := by
  obtain ⟨_, B, _, hB⟩ := exists_norm_angularFourier2D_le hf hsupp
  exact MemLp.of_bound
    (contDiff_kSpaceTargetSlice k₀ hf hsupp k).continuous.measurable.aestronglyMeasurable B
    (Eventually.of_forall fun φ ↦ by rw [kSpaceTargetSlice_def]; exact hB _)

private lemma norm_kSpaceTargetSlice_toLp_le (k₀ k : ℝ) {r_s : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0) :
    ‖(memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k)‖ ≤
      (2 * Real.pi)⁻¹ * ∫ r' : EuclideanSpace ℝ (Fin 2), ‖f r'‖ := by
  let B : ℝ := (2 * Real.pi)⁻¹ * ∫ r' : EuclideanSpace ℝ (Fin 2), ‖f r'‖
  have hB : 0 ≤ B :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [Lp.norm_toLp]
  have hle : eLpNorm (kSpaceTargetSlice k₀ f k) 2 normalizedAngleMeasure ≤ ENNReal.ofReal B := by
    have hb := eLpNorm_le_of_ae_bound (p := 2) (μ := normalizedAngleMeasure)
      (f := kSpaceTargetSlice k₀ f k) (C := B)
      (memLp_kSpaceTargetSlice k₀ k hf hsupp).aestronglyMeasurable
      (Eventually.of_forall fun φ ↦ by
        rw [kSpaceTargetSlice_def]; exact norm_angularFourier2D_le f _)
    simpa [measure_univ] using hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)

private lemma setIntegral_Ico_norm_le_two_pi_mul_lp_norm
    {h : ℝ → ℂ} (hh : MemLp h 2 normalizedAngleMeasure) :
    ∫ φ in Set.Ico (-Real.pi) Real.pi, ‖h φ‖ ≤ 2 * Real.pi * ‖hh.toLp h‖ := by
  have heq_int : ∫ φ in Set.Ico (-Real.pi) Real.pi, ‖h φ‖ =
      (2 * Real.pi) * ∫ φ, ‖h φ‖ ∂normalizedAngleMeasure := by
    rw [normalizedAngleMeasure_def, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
      mul_inv_cancel_left₀ Real.two_pi_pos.ne', Measure.restrict_congr_set Ico_ae_eq_Icc]
  rw [heq_int]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  have h1 : ∫ φ, ‖h φ‖ ∂normalizedAngleMeasure =
      (eLpNorm h 1 normalizedAngleMeasure).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
    exact integral_norm_eq_lintegral_eNorm hh.aestronglyMeasurable
  rw [h1, Lp.norm_toLp]
  exact ENNReal.toReal_mono hh.eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

private lemma abs_jacobian_div_piecewise_le {k₀ k φ : ℝ} (hk₀ : 0 < k₀)
    (hk : k ∈ Set.Ioo (-k₀) k₀) :
    |jacobianDetFreqCoverage k₀ (k, φ)| / (if φ < 0 then (2 : ℝ) else 1) ≤
      k₀ ^ 2 * (kappa k₀ k)⁻¹ + k₀ := by
  have hk_abs : |k| ≤ k₀ := (abs_lt.mpr ⟨hk.1, hk.2⟩).le
  have hkap_pos : 0 < kappa k₀ k := kappa_pos hk
  have hjac : |jacobianDetFreqCoverage k₀ (k, φ)| ≤ k₀ ^ 2 * (kappa k₀ k)⁻¹ + k₀ := by
    rw [jacobianDetFreqCoverage_def, abs_mul, abs_of_pos hk₀]
    have htrig : |(k / kappa k₀ k) * Real.sin φ - Real.cos φ| ≤ k₀ * (kappa k₀ k)⁻¹ + 1 := by
      calc |(k / kappa k₀ k) * Real.sin φ - Real.cos φ|
          ≤ |(k / kappa k₀ k) * Real.sin φ| + |Real.cos φ| := abs_sub _ _
        _ ≤ |k / kappa k₀ k| * 1 + 1 := by
            rw [abs_mul]; gcongr
            · exact Real.abs_sin_le_one φ
            · exact Real.abs_cos_le_one φ
        _ = |k| * (kappa k₀ k)⁻¹ + 1 := by
            rw [mul_one, abs_div, abs_of_pos hkap_pos, div_eq_mul_inv]
        _ ≤ k₀ * (kappa k₀ k)⁻¹ + 1 := by gcongr
    nlinarith
  have hdiv : |jacobianDetFreqCoverage k₀ (k, φ)| / (if φ < 0 then (2 : ℝ) else 1) ≤
      |jacobianDetFreqCoverage k₀ (k, φ)| := by
    split_ifs <;> linarith [abs_nonneg (jacobianDetFreqCoverage k₀ (k, φ))]
  exact hdiv.trans hjac

private lemma aestronglyMeasurable_piecewise_weight (k₀ : ℝ) :
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦
        ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))
      (volume.restrict (freqAngleDomain k₀)) := by
  have hjac_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |jacobianDetFreqCoverage k₀ p|)
      (freqAngleDomain k₀) := by
    have heq : (fun p : ℝ × ℝ ↦ |jacobianDetFreqCoverage k₀ p|) = fun p : ℝ × ℝ ↦
        |k₀ * ((p.1 / kappa k₀ p.1) * Real.sin p.2 - Real.cos p.2)| :=
      funext fun p ↦ by rw [jacobianDetFreqCoverage_def]
    rw [heq]
    intro p hp
    rw [freqAngleDomain_def, Set.mem_prod] at hp
    have hkap : ContinuousAt (fun q : ℝ × ℝ ↦ kappa k₀ q.1) p :=
      ((continuous_kappa k₀).comp continuous_fst).continuousAt
    exact (continuous_abs.continuousAt.comp <|
      (continuousAt_const (y := k₀)).mul <|
        ((continuousAt_fst.div hkap (kappa_pos hp.1).ne').mul
          (Real.continuous_sin.comp continuous_snd).continuousAt).sub
          (Real.continuous_cos.comp continuous_snd).continuousAt).continuousWithinAt
  have hden_meas : Measurable (fun p : ℝ × ℝ ↦ if p.2 < 0 then (2 : ℝ) else 1) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
      measurable_const
  exact Complex.continuous_ofReal.comp_aestronglyMeasurable
    ((hjac_cont.aestronglyMeasurable (measurableSet_freqAngleDomain k₀)).div₀
      hden_meas.aestronglyMeasurable)

private lemma integrableOn_slice_mul_piecewise {k₀ : ℝ} (hk₀ : 0 < k₀) {Ψ : ℝ × ℝ → ℂ}
    (hΨ_meas : AEStronglyMeasurable Ψ (volume.restrict (freqAngleDomain k₀)))
    {C : ℝ} (hC : 0 ≤ C) (hΨ_bdd : ∀ p ∈ freqAngleDomain k₀, ‖Ψ p‖ ≤ C)
    (r : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      Ψ p * Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
        ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))
      (freqAngleDomain k₀) volume := by
  have hexp_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)))
      (volume.restrict (freqAngleDomain k₀)) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (Continuous.inner (continuous_freqCoverageMap k₀) continuous_const)))).aestronglyMeasurable
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ C * |jacobianDetFreqCoverage k₀ p|)
      (freqAngleDomain k₀) volume :=
    (integrableOn_abs_jacobianDetFreqCoverage hk₀).const_mul C
  refine hdom.mono' ((hΨ_meas.mul hexp_meas).mul (aestronglyMeasurable_piecewise_weight k₀))
    (ae_restrict_of_forall_mem (measurableSet_freqAngleDomain k₀) fun p hp ↦ ?_)
  rw [norm_mul, norm_mul, norm_exp_I_mul_inner, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_abs]
  have hden : |if p.2 < 0 then (2 : ℝ) else 1| ≥ 1 := by split_ifs <;> norm_num
  exact mul_le_mul (hΨ_bdd p hp) (div_le_self (abs_nonneg _) hden) (by positivity) hC

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {F : ι → X → ℂ} (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma ae_restrict_Ioc_of_ae_normalizedAngleMeasure {P : ℝ → Prop}
    (h : ∀ᵐ φ ∂normalizedAngleMeasure, P φ) :
    ∀ᵐ φ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), P φ := by
  have hle : volume.restrict (Set.Ioc (-Real.pi) Real.pi) =
      ENNReal.ofReal (2 * Real.pi) • normalizedAngleMeasure := by
    rw [normalizedAngleMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  rw [hle]
  exact h.filter_mono (Measure.ae_smul_measure_le _)

private lemma continuous_noiseless_tsvd_prod (k₀ : ℝ)
    (a : Lp ℂ 2 normalizedAngleMeasure) {r_s : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0) (N : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦
      beamTsvdFun a (beamConvOp a
        ((memLp_kSpaceTargetSlice k₀ p.1 hf hsupp).toLp (kSpaceTargetSlice k₀ f p.1))) N p.2) := by
  classical
  let gLp : ℝ → Lp ℂ 2 normalizedAngleMeasure := fun k ↦
    (memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k)
  have hF_cont : Continuous (angularFourier2D f) := (contDiff_angularFourier2D hf hsupp).continuous
  have hcoeff_cont : ∀ n : ℤ,
      Continuous (fun k : ℝ ↦ angleInner (gLp k) (fourierModeBasis n)) := fun n ↦ by
    have heq : (fun k : ℝ ↦ angleInner (gLp k) (fourierModeBasis n)) = fun k : ℝ ↦
        ((2 * Real.pi : ℂ)⁻¹) * ∫ φ in (-Real.pi)..Real.pi,
          angularFourier2D f (freqCoverageMap k₀ (k, φ)) *
            starRingEnd ℂ (fourierModeFun n φ) := by
      ext k
      rw [angleInner_def, L2.inner_def, integral_normalizedAngleMeasure, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1
      have hae_g := ae_restrict_Ioc_of_ae_normalizedAngleMeasure
        (memLp_kSpaceTargetSlice k₀ k hf hsupp).coeFn_toLp
      have hae_e := ae_restrict_Ioc_of_ae_normalizedAngleMeasure (coeFn_fourierModeBasis n)
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      refine integral_congr_ae ((hae_g.and hae_e).mono fun φ ⟨hg, he⟩ ↦ ?_)
      dsimp only
      have hg' : (gLp k : ℝ → ℂ) φ = kSpaceTargetSlice k₀ f k φ := hg
      have he' : (fourierModeBasis n : ℝ → ℂ) φ = fourierModeFun n φ := he
      rw [RCLike.inner_apply, hg', he', kSpaceTargetSlice_def, mul_comm]
    rw [heq]
    have hpar_cont : Continuous (fun q : ℝ × ℝ ↦
        angularFourier2D f (freqCoverageMap k₀ q) *
          starRingEnd ℂ (fourierModeFun n q.2)) :=
      (hF_cont.comp (continuous_freqCoverageMap k₀)).mul
        (continuous_star.comp ((contDiff_fourierModeFun n).continuous.comp continuous_snd))
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun k φ ↦ angularFourier2D f (freqCoverageMap k₀ (k, φ)) *
          starRingEnd ℂ (fourierModeFun n φ)) hpar_cont (-Real.pi) Real.pi)
  have heq : (fun p : ℝ × ℝ ↦ beamTsvdFun a (beamConvOp a (gLp p.1)) N p.2) =
      fun p : ℝ × ℝ ↦
        ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n ↦ beamFourierCoeff a n ≠ 0),
          angleInner (gLp p.1) (fourierModeBasis n) * fourierModeFun n p.2 := by
    ext p; rw [beamTsvdFun_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have han : beamFourierCoeff a n ≠ 0 := (Finset.mem_filter.mp hn).2
    rw [angleInner_beamConvOp_fourierModeBasis]; congr 1
    field_simp [show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.two_pi_pos.ne', han]
  rw [heq]
  exact continuous_sum_finset _ fun n _ ↦
    ((hcoeff_cont n).comp continuous_fst).mul
      ((contDiff_fourierModeFun n).continuous.comp continuous_snd)

private lemma aestronglyMeasurable_norm_noiseless_tsvd_sub (k₀ : ℝ)
    (a : Lp ℂ 2 normalizedAngleMeasure) {r_s : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0) (N : ℕ) :
    AEStronglyMeasurable (fun k : ℝ ↦
      ‖beamTsvd a (beamConvOp a
          ((memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k))) N -
        (memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k)‖)
      (volume.restrict (Set.Ioo (-k₀) k₀)) := by
  let gLp : ℝ → Lp ℂ 2 normalizedAngleMeasure := fun k ↦
    (memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k)
  have hslice_cont : Continuous (fun p : ℝ × ℝ ↦ kSpaceTargetSlice k₀ f p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ kSpaceTargetSlice k₀ f p.1 p.2) =
        fun p : ℝ × ℝ ↦ angularFourier2D f (freqCoverageMap k₀ p) :=
      funext fun p ↦ kSpaceTargetSlice_def k₀ f p.1 p.2
    rw [heq]
    exact (contDiff_angularFourier2D hf hsupp).continuous.comp (continuous_freqCoverageMap k₀)
  have hcont_d : Continuous (fun p : ℝ × ℝ ↦
      ‖beamTsvdFun a (beamConvOp a (gLp p.1)) N p.2 - kSpaceTargetSlice k₀ f p.1 p.2‖ ^ 2) :=
    (((continuous_noiseless_tsvd_prod k₀ a hf hsupp N).sub hslice_cont).norm).pow 2
  have hnorm_eq : ∀ k : ℝ, ‖beamTsvd a (beamConvOp a (gLp k)) N - gLp k‖ =
      Real.sqrt (∫ φ, ‖beamTsvdFun a (beamConvOp a (gLp k)) N φ -
        kSpaceTargetSlice k₀ f k φ‖ ^ 2 ∂normalizedAngleMeasure) := fun k ↦ by
    let d := beamTsvd a (beamConvOp a (gLp k)) N - gLp k
    have hae : (d : ℝ → ℂ) =ᵐ[normalizedAngleMeasure]
        fun φ ↦ beamTsvdFun a (beamConvOp a (gLp k)) N φ - kSpaceTargetSlice k₀ f k φ := by
      filter_upwards [Lp.coeFn_sub (beamTsvd a (beamConvOp a (gLp k)) N) (gLp k),
        coeFn_beamTsvd a (beamConvOp a (gLp k)) N,
        (memLp_kSpaceTargetSlice k₀ k hf hsupp).coeFn_toLp] with φ hsub htsvd hg
      rw [hsub, Pi.sub_apply, htsvd, hg]
    have hsq : ‖d‖ ^ 2 = ∫ φ, ‖beamTsvdFun a (beamConvOp a (gLp k)) N φ -
        kSpaceTargetSlice k₀ f k φ‖ ^ 2 ∂normalizedAngleMeasure := by
      rw [(inner_self_eq_norm_sq (𝕜 := ℂ) d).symm, L2.inner_def,
        ← integral_re (L2.integrable_inner d d)]
      exact integral_congr_ae (hae.mono fun φ hφ ↦ by
        dsimp only; rw [inner_self_eq_norm_sq (𝕜 := ℂ) (d φ), hφ])
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [funext hnorm_eq]
  exact Real.continuous_sqrt.comp_aestronglyMeasurable
    (hcont_d.aestronglyMeasurable.integral_prod_right'
      (μ := volume.restrict (Set.Ioo (-k₀) k₀)) (ν := normalizedAngleMeasure))

private lemma norm_noiseless_tsvd_prod_le (k₀ : ℝ) (a : Lp ℂ 2 normalizedAngleMeasure) {r_s : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0) (N : ℕ) (p : ℝ × ℝ) :
    ‖beamTsvdFun a (beamConvOp a
        ((memLp_kSpaceTargetSlice k₀ p.1 hf hsupp).toLp (kSpaceTargetSlice k₀ f p.1))) N p.2‖ ≤
      (2 * N + 1 : ℝ) * ((2 * Real.pi)⁻¹ * ∫ r' : EuclideanSpace ℝ (Fin 2), ‖f r'‖) := by
  classical
  let g_k := (memLp_kSpaceTargetSlice k₀ p.1 hf hsupp).toLp (kSpaceTargetSlice k₀ f p.1)
  let B : ℝ := (2 * Real.pi)⁻¹ * ∫ r' : EuclideanSpace ℝ (Fin 2), ‖f r'‖
  have hB : 0 ≤ B :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hg_le : ‖g_k‖ ≤ B := norm_kSpaceTargetSlice_toLp_le k₀ p.1 hf hsupp
  rw [beamTsvdFun_def]
  have hsum : ‖∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n ↦ beamFourierCoeff a n ≠ 0),
      (2 * Real.pi : ℂ)⁻¹ * (angleInner (beamConvOp a g_k) (fourierModeBasis n) /
        beamFourierCoeff a n) * fourierModeFun n p.2‖ ≤
      ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n ↦ beamFourierCoeff a n ≠ 0), B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have han : beamFourierCoeff a n ≠ 0 := (Finset.mem_filter.mp hn).2
    have hsimp : (2 * Real.pi : ℂ)⁻¹ * (angleInner (beamConvOp a g_k) (fourierModeBasis n) /
        beamFourierCoeff a n) = angleInner g_k (fourierModeBasis n) := by
      rw [angleInner_beamConvOp_fourierModeBasis]
      field_simp [show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.two_pi_pos.ne', han]
    rw [hsimp, norm_mul, norm_fourierModeFun, mul_one, angleInner_def]
    exact (norm_inner_le_norm (fourierModeBasis n) g_k).trans
      (by rw [fourierModeBasis.orthonormal.1 n, one_mul]; exact hg_le)
  refine hsum.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun n ↦ beamFourierCoeff a n ≠ 0)).card : ℝ) ≤ 2 * N + 1 := by
    have hle : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun n ↦ beamFourierCoeff a n ≠ 0)).card ≤ (Finset.Icc (-(N : ℤ)) (N : ℤ)).card :=
      Finset.card_filter_le _ _
    have hIcc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
      rw [Int.card_Icc]; omega
    exact_mod_cast hle.trans_eq hIcc
  exact mul_le_mul_of_nonneg_right hcard hB

private lemma integrableOn_Ico_of_integrable_normalizedAngleMeasure {h : ℝ → ℝ}
    (hh : Integrable h normalizedAngleMeasure) :
    IntegrableOn h (Set.Ico (-Real.pi) Real.pi) volume := by
  rw [normalizedAngleMeasure_def, integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'),
    ← Measure.restrict_congr_set Ico_ae_eq_Icc] at hh
  exact hh

/-- **Two-step TSVD uniform noiseless convergence theorem**:
if $0 < k_0$, all beam Fourier coefficients $a_n$ are nonzero, $f \in L^2(\mathbb{R}^2)$ vanishes
almost everywhere outside $B_{r_s}(0)$, and the frequency-resolved measurement slices satisfy
$m(k) = \mathcal{A}(g(k, \cdot))$ for all $k \in (-k_0, k_0)$, then the backpropagated TSVD
reconstructions `backpropagatedSolution k₀ a m N` converge **uniformly** on $\mathbb{R}^2$ to
`lowPassApprox k₀ f` as $N \to \infty$. -/
theorem tendstoUniformly_backpropagatedSolution_lowPassApprox {k₀ r_s : ℝ} (hk₀ : 0 < k₀)
    {a : Lp ℂ 2 normalizedAngleMeasure} (ha : ∀ n : ℤ, beamFourierCoeff a n ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {m : ℝ → Lp ℂ 2 normalizedAngleMeasure}
    (hm : ∀ k ∈ Set.Ioo (-k₀) k₀, m k = beamConvOp a
      ((memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k))) :
    TendstoUniformly (fun N r ↦ backpropagatedSolution k₀ a m N r) (lowPassApprox k₀ f) atTop := by
  let gLp : ℝ → Lp ℂ 2 normalizedAngleMeasure := fun k ↦
    (memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k)
  let B : ℝ := (2 * Real.pi)⁻¹ * ∫ r' : EuclideanSpace ℝ (Fin 2), ‖f r'‖
  have hB : 0 ≤ B :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
  let W : ℝ → ℝ := fun k ↦ k₀ ^ 2 * (kappa k₀ k)⁻¹ + k₀
  have hW_int : IntegrableOn W (Set.Ioo (-k₀) k₀) volume :=
    ((integrableOn_inv_kappa_Ioo hk₀).const_mul (k₀ ^ 2)).add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  let E_N : ℕ → ℝ → ℝ := fun N k ↦ ‖beamTsvd a (beamConvOp a (gLp k)) N - gLp k‖ * W k
  have hEN_bdd : ∀ (N : ℕ) {k : ℝ}, k ∈ Set.Ioo (-k₀) k₀ → E_N N k ≤ (2 * B) * W k :=
    fun N {k} hk ↦ by
      have hW_pos : 0 ≤ W k := by dsimp [W]; have := (kappa_pos hk).le; positivity
      refine mul_le_mul_of_nonneg_right ?_ hW_pos
      calc ‖beamTsvd a (beamConvOp a (gLp k)) N - gLp k‖
          ≤ ‖beamTsvd a (beamConvOp a (gLp k)) N‖ + ‖gLp k‖ := norm_sub_le _ _
        _ ≤ ‖gLp k‖ + ‖gLp k‖ := add_le_add_left (norm_beamTsvd_beamConvOp_le a (gLp k) N) _
        _ ≤ B + B := add_le_add (norm_kSpaceTargetSlice_toLp_le k₀ k hf hsupp)
            (norm_kSpaceTargetSlice_toLp_le k₀ k hf hsupp)
        _ = 2 * B := by ring
  have hEN_meas : ∀ N : ℕ, AEStronglyMeasurable (E_N N) (volume.restrict (Set.Ioo (-k₀) k₀)) :=
    fun N ↦ (aestronglyMeasurable_norm_noiseless_tsvd_sub k₀ a hf hsupp N).mul hW_int.1
  have hEN_tendsto : Tendsto (fun N : ℕ ↦ ∫ k in Set.Ioo (-k₀) k₀, E_N N k) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in Set.Ioo (-k₀) k₀, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun k ↦ (2 * B) * W k) hEN_meas
      (hW_int.const_mul (2 * B)) (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioo
        fun k hk ↦ ?_) (ae_restrict_of_forall_mem measurableSet_Ioo fun k _ ↦ ?_)
    · have hW_pos : 0 ≤ W k := by dsimp [W]; have := (kappa_pos hk).le; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hW_pos)]
      exact hEN_bdd N hk
    · simpa [E_N, zero_mul] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp (beamTsvd_beamConvOp ha (gLp k))).mul_const (W k))
  have hpointwise_le : ∀ (N : ℕ) (r : EuclideanSpace ℝ (Fin 2)),
      ‖backpropagatedSolution k₀ a m N r - lowPassApprox k₀ f r‖ ≤
        ∫ k in Set.Ioo (-k₀) k₀, E_N N k := fun N r ↦ by
    rw [backpropagatedSolution_eq_piecewise, lowPassApprox_def,
      integral_freqCoverage_angularFourier2D_piecewise, ← mul_sub]
    have hm_congr : (∫ p in freqAngleDomain k₀,
          beamTsvdFun a (m p.1) N p.2 *
            Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
            ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) =
        ∫ p in freqAngleDomain k₀,
          beamTsvdFun a (beamConvOp a (gLp p.1)) N p.2 *
            Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
            ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ) :=
      setIntegral_congr_fun (measurableSet_freqAngleDomain k₀) fun p hp ↦ by
        rw [freqAngleDomain_def, Set.mem_prod] at hp
        rw [hm p.1 hp.1]
    rw [hm_congr]
    have hint1 : IntegrableOn (fun p : ℝ × ℝ ↦
        beamTsvdFun a (beamConvOp a (gLp p.1)) N p.2 *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))
        (freqAngleDomain k₀) volume :=
      integrableOn_slice_mul_piecewise hk₀
        (continuous_noiseless_tsvd_prod k₀ a hf hsupp N).aestronglyMeasurable
        (by positivity : (0 : ℝ) ≤ (2 * N + 1 : ℝ) * B)
        (fun p _ ↦ norm_noiseless_tsvd_prod_le k₀ a hf hsupp N p) r
    have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦
        angularFourier2D f (freqCoverageMap k₀ p) *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))
        (freqAngleDomain k₀) volume :=
      integrableOn_slice_mul_piecewise hk₀
        (((contDiff_angularFourier2D hf hsupp).continuous.comp
          (continuous_freqCoverageMap k₀)).aestronglyMeasurable)
        hB (fun _ _ ↦ norm_angularFourier2D_le f _) r
    rw [← integral_sub hint1 hint2, norm_mul,
      show ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by
        rw [norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
          Complex.norm_of_nonneg Real.two_pi_pos.le]]
    have hdiff_int : IntegrableOn (fun p : ℝ × ℝ ↦
        (beamTsvdFun a (beamConvOp a (gLp p.1)) N p.2 *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) -
        (angularFourier2D f (freqCoverageMap k₀ p) *
          Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
          ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)))
        (Set.Ioo (-k₀) k₀ ×ˢ Set.Ico (-Real.pi) Real.pi) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← freqAngleDomain_def]
      exact hint1.sub hint2
    have hnorm_fub := hdiff_int.norm
    calc (2 * Real.pi)⁻¹ * ‖∫ p in freqAngleDomain k₀,
          (beamTsvdFun a (beamConvOp a (gLp p.1)) N p.2 *
            Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
            ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) -
          (angularFourier2D f (freqCoverageMap k₀ p) *
            Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
            ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))‖
        ≤ (2 * Real.pi)⁻¹ * ∫ p in freqAngleDomain k₀,
            ‖(beamTsvdFun a (beamConvOp a (gLp p.1)) N p.2 *
              Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
              ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) -
            (angularFourier2D f (freqCoverageMap k₀ p) *
              Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
              ((|jacobianDetFreqCoverage k₀ p| / (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (2 * Real.pi)⁻¹ * ∫ k in Set.Ioo (-k₀) k₀, ∫ φ in Set.Ico (-Real.pi) Real.pi,
            ‖(beamTsvdFun a (beamConvOp a (gLp k)) N φ *
              Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ)) *
              ((|jacobianDetFreqCoverage k₀ (k, φ)| /
                (if φ < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) -
            (angularFourier2D f (freqCoverageMap k₀ (k, φ)) *
              Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ)) *
              ((|jacobianDetFreqCoverage k₀ (k, φ)| /
                (if φ < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))‖ := by
          rw [freqAngleDomain_def, Measure.volume_eq_prod, setIntegral_prod _ hnorm_fub]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ k in Set.Ioo (-k₀) k₀, (2 * Real.pi) * E_N N k := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
          have hEN_int : IntegrableOn (fun k : ℝ ↦ (2 * Real.pi) * E_N N k)
              (Set.Ioo (-k₀) k₀) volume := by
            refine ((hW_int.const_mul (2 * B)).const_mul (2 * Real.pi)).mono'
              ((hEN_meas N).const_mul (2 * Real.pi))
              (ae_restrict_of_forall_mem measurableSet_Ioo fun k hk ↦ ?_)
            have hW_pos : 0 ≤ W k := by dsimp [W]; have := (kappa_pos hk).le; positivity
            rw [Real.norm_of_nonneg
              (mul_nonneg Real.two_pi_pos.le (mul_nonneg (norm_nonneg _) hW_pos))]
            exact mul_le_mul_of_nonneg_left (hEN_bdd N hk) Real.two_pi_pos.le
          have hleft_int : IntegrableOn (fun k : ℝ ↦ ∫ φ in Set.Ico (-Real.pi) Real.pi,
              ‖(beamTsvdFun a (beamConvOp a (gLp k)) N φ *
                Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ)) *
                ((|jacobianDetFreqCoverage k₀ (k, φ)| /
                  (if φ < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) -
              (angularFourier2D f (freqCoverageMap k₀ (k, φ)) *
                Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ)) *
                ((|jacobianDetFreqCoverage k₀ (k, φ)| /
                  (if φ < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))‖)
              (Set.Ioo (-k₀) k₀) volume := by
            have hprod_int : Integrable (fun p : ℝ × ℝ ↦
                ‖(beamTsvdFun a (beamConvOp a (gLp p.1)) N p.2 *
                  Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
                  ((|jacobianDetFreqCoverage k₀ p| /
                    (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) -
                (angularFourier2D f (freqCoverageMap k₀ p) *
                  Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
                  ((|jacobianDetFreqCoverage k₀ p| /
                    (if p.2 < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))‖)
                ((volume.restrict (Set.Ioo (-k₀) k₀)).prod
                  (volume.restrict (Set.Ico (-Real.pi) Real.pi))) := by
              rwa [Measure.prod_restrict]
            exact hprod_int.integral_prod_left
          refine setIntegral_mono_on hleft_int hEN_int measurableSet_Ioo fun k hk ↦ ?_
          have hslice_memLp : MemLp (fun φ : ℝ ↦
              beamTsvdFun a (beamConvOp a (gLp k)) N φ - kSpaceTargetSlice k₀ f k φ)
              2 normalizedAngleMeasure :=
            ((Lp.memLp (beamTsvd a (beamConvOp a (gLp k)) N)).ae_eq
              (coeFn_beamTsvd a (beamConvOp a (gLp k)) N)).sub
              (memLp_kSpaceTargetSlice k₀ k hf hsupp)
          have htoLp_eq : hslice_memLp.toLp _ = beamTsvd a (beamConvOp a (gLp k)) N - gLp k := by
            refine Lp.ext ?_
            filter_upwards [hslice_memLp.coeFn_toLp,
              Lp.coeFn_sub (beamTsvd a (beamConvOp a (gLp k)) N) (gLp k),
              coeFn_beamTsvd a (beamConvOp a (gLp k)) N,
              (memLp_kSpaceTargetSlice k₀ k hf hsupp).coeFn_toLp] with φ h1 h2 h3 h4
            rw [h1, h2, Pi.sub_apply, h3, h4]
          have hinner_int : IntegrableOn (fun φ : ℝ ↦
              ‖beamTsvdFun a (beamConvOp a (gLp k)) N φ - kSpaceTargetSlice k₀ f k φ‖ * W k)
              (Set.Ico (-Real.pi) Real.pi) volume :=
            (integrableOn_Ico_of_integrable_normalizedAngleMeasure
              (hslice_memLp.integrable one_le_two).norm).mul_const (W k)
          have hinner_lhs_int : IntegrableOn (fun φ : ℝ ↦
              ‖(beamTsvdFun a (beamConvOp a (gLp k)) N φ *
                Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ)) *
                ((|jacobianDetFreqCoverage k₀ (k, φ)| /
                  (if φ < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) -
              (angularFourier2D f (freqCoverageMap k₀ (k, φ)) *
                Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ)) *
                ((|jacobianDetFreqCoverage k₀ (k, φ)| /
                  (if φ < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))‖)
              (Set.Ico (-Real.pi) Real.pi) volume := by
            refine hinner_int.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ico fun φ _ ↦ ?_)
            · have hF_c := (contDiff_angularFourier2D hf hsupp).continuous
              have hc_exp : Continuous (fun φ : ℝ ↦
                  Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ))) :=
                Complex.continuous_exp.comp (continuous_const.mul
                  (Complex.continuous_ofReal.comp
                    (Continuous.inner ((continuous_freqCoverageMap k₀).comp
                      (continuous_const.prodMk continuous_id)) continuous_const)))
              have hc1 : Continuous (fun φ : ℝ ↦
                  beamTsvdFun a (beamConvOp a (gLp k)) N φ *
                    Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ))) :=
                (contDiff_beamTsvdFun a (beamConvOp a (gLp k)) N).continuous.mul hc_exp
              have hc2 : Continuous (fun φ : ℝ ↦
                  angularFourier2D f (freqCoverageMap k₀ (k, φ)) *
                    Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ))) :=
                (hF_c.comp ((continuous_freqCoverageMap k₀).comp
                  (continuous_const.prodMk continuous_id))).mul hc_exp
              have hwm : Measurable (fun φ : ℝ ↦
                  ((|jacobianDetFreqCoverage k₀ (k, φ)| /
                    (if φ < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) := by
                have hjac_φ : Continuous (fun φ : ℝ ↦ |jacobianDetFreqCoverage k₀ (k, φ)|) := by
                  have heq : (fun φ : ℝ ↦ |jacobianDetFreqCoverage k₀ (k, φ)|) =
                      fun φ : ℝ ↦ |k₀ * ((k / kappa k₀ k) * Real.sin φ - Real.cos φ)| :=
                    funext fun φ ↦ by rw [jacobianDetFreqCoverage_def]
                  rw [heq]
                  exact continuous_abs.comp (continuous_const.mul
                    ((continuous_const.mul Real.continuous_sin).sub Real.continuous_cos))
                exact Complex.continuous_ofReal.measurable.comp
                  (hjac_φ.measurable.div
                    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
                      measurable_const measurable_const))
              exact (((hc1.measurable.mul hwm).sub
                (hc2.measurable.mul hwm)).norm).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (norm_nonneg _), ← sub_mul, ← sub_mul, norm_mul, norm_mul,
                norm_exp_I_mul_inner, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
                  (div_nonneg (abs_nonneg _) (by split_ifs <;> positivity)),
                ← kSpaceTargetSlice_def]
              exact mul_le_mul_of_nonneg_left (abs_jacobian_div_piecewise_le hk₀ hk)
                (norm_nonneg _)
          calc ∫ φ in Set.Ico (-Real.pi) Real.pi,
                ‖(beamTsvdFun a (beamConvOp a (gLp k)) N φ *
                  Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ)) *
                  ((|jacobianDetFreqCoverage k₀ (k, φ)| /
                    (if φ < 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) -
                (angularFourier2D f (freqCoverageMap k₀ (k, φ)) *
                  Complex.exp (Complex.I * (⟪freqCoverageMap k₀ (k, φ), r⟫_ℝ : ℂ)) *
                  ((|jacobianDetFreqCoverage k₀ (k, φ)| /
                    (if φ < 0 then (2 : ℝ) else 1) : ℝ) : ℂ))‖
              ≤ ∫ φ in Set.Ico (-Real.pi) Real.pi,
                  ‖beamTsvdFun a (beamConvOp a (gLp k)) N φ - kSpaceTargetSlice k₀ f k φ‖ *
                    W k := by
                refine setIntegral_mono_on hinner_lhs_int hinner_int measurableSet_Ico
                  fun φ _ ↦ ?_
                rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, norm_exp_I_mul_inner, mul_one,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
                    (div_nonneg (abs_nonneg _) (by split_ifs <;> positivity)),
                  ← kSpaceTargetSlice_def]
                exact mul_le_mul_of_nonneg_left (abs_jacobian_div_piecewise_le hk₀ hk)
                  (norm_nonneg _)
            _ = (∫ φ in Set.Ico (-Real.pi) Real.pi,
                  ‖beamTsvdFun a (beamConvOp a (gLp k)) N φ - kSpaceTargetSlice k₀ f k φ‖) *
                    W k := integral_mul_const _ _
            _ ≤ (2 * Real.pi * ‖hslice_memLp.toLp _‖) * W k :=
                mul_le_mul_of_nonneg_right
                  (setIntegral_Ico_norm_le_two_pi_mul_lp_norm hslice_memLp)
                  (by dsimp [W]; have := (kappa_pos hk).le; positivity)
            _ = (2 * Real.pi) * E_N N k := by rw [htoLp_eq]; dsimp [E_N]; ring
      _ = ∫ k in Set.Ioo (-k₀) k₀, E_N N k := by
          rw [integral_const_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp hEN_tendsto).2 ε hε] with N hN r
  rw [dist_comm, dist_eq_norm]
  exact (hpointwise_le N r).trans_lt hN

/-- Pointwise noiseless convergence `backpropagatedSolution k₀ a m N r → lowPassApprox k₀ f r` as
$N \to \infty$ for every spatial point $r \in \mathbb{R}^2$. -/
theorem tendsto_backpropagatedSolution_lowPassApprox {k₀ r_s : ℝ} (hk₀ : 0 < k₀)
    {a : Lp ℂ 2 normalizedAngleMeasure} (ha : ∀ n : ℤ, beamFourierCoeff a n ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {m : ℝ → Lp ℂ 2 normalizedAngleMeasure}
    (hm : ∀ k ∈ Set.Ioo (-k₀) k₀, m k = beamConvOp a
      ((memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k)))
    (r : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun N ↦ backpropagatedSolution k₀ a m N r) atTop (𝓝 (lowPassApprox k₀ f r)) :=
  (tendstoUniformly_backpropagatedSolution_lowPassApprox hk₀ ha hf hsupp hm).tendsto_at r

/-- Specialization of `tendstoUniformly_backpropagatedSolution_lowPassApprox` to the characteristic
disk phantom `diskSample d` ($0 < d \le r_s$). -/
theorem tendstoUniformly_backpropagatedSolution_diskSample {k₀ d r_s : ℝ} (hk₀ : 0 < k₀)
    (hdrs : d ≤ r_s) {a : Lp ℂ 2 normalizedAngleMeasure}
    (ha : ∀ n : ℤ, beamFourierCoeff a n ≠ 0) {m : ℝ → Lp ℂ 2 normalizedAngleMeasure}
    (hm : ∀ k ∈ Set.Ioo (-k₀) k₀, m k = beamConvOp a
      ((memLp_kSpaceTargetSlice k₀ k (memLp_two_diskSample d)
        (ae_diskSample_eq_zero_outside_ball hdrs)).toLp
        (kSpaceTargetSlice k₀ (diskSample d) k))) :
    TendstoUniformly (fun N r ↦ backpropagatedSolution k₀ a m N r)
      (lowPassApprox k₀ (diskSample d)) atTop :=
  tendstoUniformly_backpropagatedSolution_lowPassApprox hk₀ ha (memLp_two_diskSample d)
    (ae_diskSample_eq_zero_outside_ball hdrs) hm

/-- Non-vacuity witness: there exists an explicit beam profile $a \in L^2([-\pi, \pi])$ with
$a_n \ne 0$ for all $n \in \mathbb{Z}$ such that for the characteristic disk phantom
`diskSample d` ($0 < d$), `angularFourier2D (diskSample d) 0` is strictly positive and the
noiseless TSVD backpropagated reconstructions converge uniformly on $\mathbb{R}^2$ to
`lowPassApprox k₀ (diskSample d)`. -/
theorem exists_beam_and_tendstoUniformly_diskSample {k₀ d : ℝ} (hk₀ : 0 < k₀) (hd : 0 < d) :
    ∃ (a : Lp ℂ 2 normalizedAngleMeasure) (m : ℝ → Lp ℂ 2 normalizedAngleMeasure),
      (∀ n : ℤ, beamFourierCoeff a n ≠ 0) ∧
      0 < (angularFourier2D (diskSample d) 0).re ∧
      TendstoUniformly (fun N r ↦ backpropagatedSolution k₀ a m N r)
        (lowPassApprox k₀ (diskSample d)) atTop := by
  have hc_l2 : Memℓp (fun n : ℤ ↦ ((1 / 2 : ℂ) ^ n.natAbs)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hgeom : Summable (fun k : ℕ ↦ ((1 / 4 : ℝ)) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_int : Summable (fun n : ℤ ↦ ((1 / 4 : ℝ)) ^ n.natAbs) :=
      summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hgeom, by simpa using hgeom⟩
    refine hsum_int.congr fun n ↦ ?_
    rw [norm_pow, Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
    norm_num
  let a : Lp ℂ 2 normalizedAngleMeasure :=
    fourierModeBasis.repr.symm ⟨fun n : ℤ ↦ ((1 / 2 : ℂ) ^ n.natAbs), hc_l2⟩
  have ha_coeff : ∀ n : ℤ, beamFourierCoeff a n ≠ 0 := fun n ↦ by
    rw [beamFourierCoeff_eq_angleInner_neg, ← repr_fourierModeBasis_apply]
    change (((fourierModeBasis.repr a) : ℤ → ℂ) (-n)) ≠ 0
    simp only [a, LinearIsometryEquiv.apply_symm_apply]
    exact pow_ne_zero _ (by norm_num)
  let m : ℝ → Lp ℂ 2 normalizedAngleMeasure := fun k ↦
    beamConvOp a
      ((memLp_kSpaceTargetSlice k₀ k (memLp_two_diskSample d)
        (ae_diskSample_eq_zero_outside_ball (le_refl d))).toLp
        (kSpaceTargetSlice k₀ (diskSample d) k))
  refine ⟨a, m, ha_coeff, ?_,
    tendstoUniformly_backpropagatedSolution_diskSample hk₀ (le_refl d) ha_coeff (fun _ _ ↦ rfl)⟩
  rw [angularFourier2D_def]
  have hint : (∫ r : EuclideanSpace ℝ (Fin 2),
        diskSample d r * Complex.exp (-Complex.I * (⟪(0 : EuclideanSpace ℝ (Fin 2)), r⟫_ℝ : ℂ))) =
      ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) d) : ℝ) : ℂ) := by
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      diskSample_def]
    rw [integral_indicator measurableSet_ball]
    simp [Complex.real_smul]
  rw [hint, show (2 * Real.pi : ℂ)⁻¹ *
      ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) d) : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) d) : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr Real.two_pi_pos)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hd).ne' measure_ball_lt_top.ne)

end BackpropagatedConvergence

end Papers.arxiv_2403_16835
