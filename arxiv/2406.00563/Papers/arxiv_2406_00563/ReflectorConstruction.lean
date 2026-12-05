module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Johnny, Shahrokh Valaee, "Reflection
   Map Construction: Enhancing and Speeding Up Indoor Localization", arXiv:2406.00563 (v1),
   https://arxiv.org/abs/2406.00563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2406_00563.PlacementStrategy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Order.Field

/-!
# Effective Reflector Points Construction and Spatial Fourier Estimation

Formalizes Section IV (`main.tex:571-661`), Lemma 6, Appendix C
(`\label{proofunbiased}`, `main.tex:962-999`), and Appendix D (`\label{FourierRepresentation}`,
`main.tex:1000-1038`) of Johnny and Valaee (`arXiv:2406.00563v1`). Appendix B is in
`MarvastiReconstruction`.

## Main declarations
- Def. 5: `IsEpsilonCoveringSet`, `IsCoveringSheaf`, `exists_isCoveringSheaf_unitSquare`.
- Def. 6: `IsDiscreteReflectorSample`, `discreteReflectorSample_recovered_by_boundary_testPoints`.
- Fourier & indicator: `reflectorIndicator`, `reflectorFourier`.
- Uniform estimator (Lemma 6, App. C): `scaledEmpiricalFourier`, `scaledEmpiricalFourier_unbiased`,
  `integral_norm_sq_scaledEmpiricalFourier`, `scaledEmpiricalFourier_variance_integral`,
  `scaledEmpiricalFourier_variance`.
- Non-uniform estimator (App. D): `unscaledEmpiricalFourier`, `unscaledEmpiricalFourier_unbiased`,
  `integral_norm_sq_unscaledEmpiricalFourier`, `unscaledEmpiricalFourier_variance_integral`,
  `unscaledEmpiricalFourier_variance`.

## Source correspondence
- Def. 5 (`main.tex:576-585`): `IsEpsilonCoveringSet`, `IsCoveringSheaf`,
  `isEpsilonCoveringSet_mono_eps`, `coveringSheaf_volume_anti`, `isCoveringSheaf_empty_at_one`,
  `exists_isCoveringSheaf_unitSquare`.
- Def. 6 (`main.tex:588-590`): `IsDiscreteReflectorSample`,
  `discreteReflectorSample_recovered_by_boundary_testPoints`.
- `\label{Mxy}`, `\label{intf}`: `reflectorIndicator`,
  `integrable_reflectorIndicator_sq`, `integral_reflectorIndicator_sq`, `fourierPhase2D`,
  `reflectorFourier`, `reflectorFourier_eq_setIntegral`, `uniformReflectorPdf`,
  `integral_uniformReflectorPdf_fourier`, `riemannSum_rect_tendsto_setIntegral`,
  `riemannSum_rect_tendsto_reflectorFourier`.
- `\label{disf}`, `\label{varspec1}`–`\label{varspec3}`:
  `scaledEmpiricalFourier`, `scaledEmpiricalFourier_unbiased`, `norm_sq_sum_fourierPhase2D_eq`,
  `scaledEmpiricalFourier_second_moment`, `integral_norm_sq_scaledEmpiricalFourier`,
  `scaledEmpiricalFourier_variance_integral`, `scaledEmpiricalFourier_variance`,
  `printedScaledFourierVariance_counterexample`, `scaledEmpiricalFourier_variance_tendsto_zero`,
  `scaledEmpiricalFourier_L2_tendsto_zero`, `exists_iid_empiricalFourier_witness`.
- `\label{disf3}`, `\label{disf2}`: `weightedReflectorDensity`,
  `support_weightedReflectorDensity_eq`, `weightedReflectorFourier`,
  `norm_weightedReflectorFourier_le_one`, `unscaledEmpiricalFourier`,
  `unscaledEmpiricalFourier_unbiased`, `unscaledEmpiricalFourier_second_moment`,
  `integral_norm_sq_unscaledEmpiricalFourier`, `unscaledEmpiricalFourier_variance_integral`,
  `unscaledEmpiricalFourier_variance`, `printedUnscaledFourierVariance_counterexample`,
  `unscaledEmpiricalFourier_variance_tendsto_zero`, `unscaledEmpiricalFourier_L2_tendsto_zero`,
  `exists_iid_unscaledEmpiricalFourier_witness`.

## Formalization notes
- App. C, Eq. (56) (`main.tex:996-998`): omits exponent $2$ on $\mathrm{Vol}$
  (`printedScaledFourierVariance_counterexample`).
- App. D, Eq. (63) (`main.tex:1035-1037`): writes
  $\mathrm{Vol}(\mathcal{S}_\epsilon(\mathcal{M}_s))$ for $1$
  (`printedUnscaledFourierVariance_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2406_00563

/-! ### Definition 5: Covering sheaf $\mathcal{S}_\epsilon(\mathcal{M}_s)$ -/

/-- Bounded measurable set $S \subseteq \mathbb{R}^2$ capturing each deflected measurement
of $\mathbf{p} \in \mathcal{M}_s$ with probability $\ge 1 - \epsilon$ (Definition 5, Eq. (7)). -/
def IsEpsilonCoveringSet (M_s : Set Point2D) (μ : Point2D → Measure Point2D) (ε : ℝ)
    (S : Set Point2D) : Prop :=
  Bornology.IsBounded S ∧ MeasurableSet S ∧ ∀ p ∈ M_s, 1 - ε ≤ (μ p).real S

theorem isEpsilonCoveringSet_def (M_s : Set Point2D) (μ : Point2D → Measure Point2D) (ε : ℝ)
    (S : Set Point2D) : IsEpsilonCoveringSet M_s μ ε S ↔
      Bornology.IsBounded S ∧ MeasurableSet S ∧ ∀ p ∈ M_s, 1 - ε ≤ (μ p).real S := by
  unfold IsEpsilonCoveringSet; rfl

/-- Minimum-volume $\epsilon$-covering set $\mathcal{S}_\epsilon(\mathcal{M}_s)$ (Def. 5). -/
def IsCoveringSheaf (M_s : Set Point2D) (μ : Point2D → Measure Point2D) (ε : ℝ)
    (S : Set Point2D) : Prop :=
  IsEpsilonCoveringSet M_s μ ε S ∧
    ∀ S' : Set Point2D, IsEpsilonCoveringSet M_s μ ε S' → volume.real S ≤ volume.real S'

theorem isCoveringSheaf_def (M_s : Set Point2D) (μ : Point2D → Measure Point2D) (ε : ℝ)
    (S : Set Point2D) : IsCoveringSheaf M_s μ ε S ↔
      IsEpsilonCoveringSet M_s μ ε S ∧
        ∀ S' : Set Point2D, IsEpsilonCoveringSet M_s μ ε S' → volume.real S ≤ volume.real S' := by
  unfold IsCoveringSheaf; rfl

theorem isEpsilonCoveringSet_mono_eps {M_s : Set Point2D} {μ : Point2D → Measure Point2D}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {S : Set Point2D} (hS : IsEpsilonCoveringSet M_s μ ε₁ S) :
    IsEpsilonCoveringSet M_s μ ε₂ S :=
  ⟨hS.1, hS.2.1, fun p hp ↦ (by linarith : 1 - ε₂ ≤ 1 - ε₁).trans (hS.2.2 p hp)⟩

theorem coveringSheaf_volume_anti {M_s : Set Point2D} {μ : Point2D → Measure Point2D}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {S₁ S₂ : Set Point2D}
    (hS₁ : IsCoveringSheaf M_s μ ε₁ S₁) (hS₂ : IsCoveringSheaf M_s μ ε₂ S₂) :
    volume.real S₂ ≤ volume.real S₁ := hS₂.2 S₁ (isEpsilonCoveringSet_mono_eps hε hS₁.1)

theorem isCoveringSheaf_empty_at_one (M_s : Set Point2D) (μ : Point2D → Measure Point2D) :
    IsCoveringSheaf M_s μ 1 ∅ ∧ volume.real (∅ : Set Point2D) = 0 := by
  refine ⟨⟨⟨Bornology.isBounded_empty, MeasurableSet.empty, fun _ _ ↦ by simp⟩,
    fun S' _ ↦ ?_⟩, measureReal_empty⟩
  rw [measureReal_empty]; exact measureReal_nonneg

private noncomputable def point2DToProd : Point2D ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem measurePreserving_point2DToProd : MeasurePreserving point2DToProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem point2DToProd_apply (p : Point2D) : point2DToProd p = (pointX p, pointY p) := by
  rw [pointX_def, pointY_def]; rfl

private theorem point2DToProd_preimage_Icc (a b c d : ℝ) :
    {p : Point2D | pointX p ∈ Set.Icc a b ∧ pointY p ∈ Set.Icc c d} =
      point2DToProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) := by
  ext p; simp only [Set.mem_preimage, Set.mem_prod, point2DToProd_apply]; rfl

private theorem measurableSet_point2D_Icc_prod (a b c d : ℝ) :
    MeasurableSet {p : Point2D | pointX p ∈ Set.Icc a b ∧ pointY p ∈ Set.Icc c d} := by
  rw [point2DToProd_preimage_Icc]
  exact (measurableSet_Icc.prod measurableSet_Icc).preimage point2DToProd.measurable

private theorem volume_point2D_Icc_prod (a b c d : ℝ) :
    volume {p : Point2D | pointX p ∈ Set.Icc a b ∧ pointY p ∈ Set.Icc c d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [point2DToProd_preimage_Icc, measurePreserving_point2DToProd.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

/-- Non-vacuity witness for Def. 5: on $S_0 = [0, 1]^2$ with $\mu(\mathbf{p}) =
\mathrm{volume.restrict}\;S_0$, $S_\epsilon = [0, 1 - \epsilon] \times [0, 1]$ is a covering
sheaf of volume $1 - \epsilon$ for $0 < \epsilon < 1$. -/
theorem exists_isCoveringSheaf_unitSquare {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S₀ : Set Point2D := {p | pointX p ∈ Set.Icc 0 1 ∧ pointY p ∈ Set.Icc 0 1}
    let S_ε : Set Point2D := {p | pointX p ∈ Set.Icc 0 (1 - ε) ∧ pointY p ∈ Set.Icc 0 1}
    volume S₀ = 1 ∧ IsCoveringSheaf S₀ (fun _ ↦ volume.restrict S₀) ε S_ε ∧
      volume.real S_ε = 1 - ε := by
  intro S₀ S_ε
  have hS₀_vol : volume S₀ = 1 := by simpa [S₀] using volume_point2D_Icc_prod 0 1 0 1
  have hS_ε_vol : volume S_ε = ENNReal.ofReal (1 - ε) := by
    simpa [S_ε] using volume_point2D_Icc_prod 0 (1 - ε) 0 1
  have hS_ε_real : volume.real S_ε = 1 - ε := by
    rw [measureReal_def, hS_ε_vol, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le)]
  have hS₀_meas : MeasurableSet S₀ := measurableSet_point2D_Icc_prod 0 1 0 1
  have hS_ε_sub : S_ε ⊆ S₀ := fun p ⟨hx, hy⟩ ↦ ⟨⟨hx.1, hx.2.trans (by linarith)⟩, hy⟩
  have hS_ε_bdd : Bornology.IsBounded S_ε := by
    have hcb : Bornology.IsBounded (Metric.closedBall (0 : Point2D) 2) :=
      Metric.isBounded_closedBall
    refine hcb.subset fun p hp ↦ ?_
    have hp₀ := hS_ε_sub hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_sq_eq_pointX_sq_add_pointY_sq]; nlinarith [hp₀.1.1, hp₀.1.2, hp₀.2.1, hp₀.2.2]
    nlinarith [norm_nonneg p]
  have hcov : IsEpsilonCoveringSet S₀ (fun _ ↦ volume.restrict S₀) ε S_ε := by
    refine ⟨hS_ε_bdd, measurableSet_point2D_Icc_prod 0 (1 - ε) 0 1, fun _ _ ↦ ?_⟩
    rw [measureReal_def, Measure.restrict_apply' hS₀_meas, Set.inter_eq_left.mpr hS_ε_sub,
      ← measureReal_def, hS_ε_real]
  refine ⟨hS₀_vol, ⟨hcov, fun S' hS' ↦ ?_⟩, hS_ε_real⟩
  have h1 := hS'.2.2 0 (by simp [S₀])
  rw [measureReal_def, Measure.restrict_apply' hS₀_meas, ← measureReal_def] at h1
  have hmono : volume.real (S' ∩ S₀) ≤ volume.real S' :=
    measureReal_mono Set.inter_subset_left hS'.1.measure_lt_top.ne
  linarith

/-! ### Definition 6, indicator function $M(x, y)$, and 2D spatial Fourier transform -/

/-- Discrete reflector sample $\mathcal{M}_d^{(\mathcal{R})} \subseteq
\mathcal{M}_s^{(\mathcal{R})}$ (Definition 6, `main.tex:588-590`). -/
def IsDiscreteReflectorSample (M_s_R M_d_R : Set Point2D) : Prop :=
  M_d_R.Finite ∧ M_d_R ⊆ M_s_R

theorem isDiscreteReflectorSample_def (M_s_R M_d_R : Set Point2D) :
    IsDiscreteReflectorSample M_s_R M_d_R ↔ M_d_R.Finite ∧ M_d_R ⊆ M_s_R := by
  unfold IsDiscreteReflectorSample; rfl

/-- On a convex localization region $\mathcal{R}$ with $0 \in \mathrm{closure}\;\mathcal{R}$
disjoint from $\mathcal{M}_s$, every discrete sample $\mathbf{p}_s \in
\mathcal{M}_d^{(\mathcal{R})}$ is recovered from a boundary test point $\mathbf{p}_f \in \partial
\mathcal{R}$ via `reflectorMap` (Definition 6 and Lemma 2). -/
theorem discreteReflectorSample_recovered_by_boundary_testPoints
    {O M_s M_d_R : Set Point2D} {R : RegionOfLocalization}
    (hR_conv : Convex ℝ R) (h0_cl : (0 : Point2D) ∈ closure R)
    (hM_disj : Disjoint M_s (closure R)) {c0 : ℝ} (hc0 : 0 < c0)
    (h_disc : IsDiscreteReflectorSample (effectiveReflectorSet O M_s 0 R) M_d_R)
    {θ : Point2D → ℝ} (hray : ∀ p_s ∈ M_d_R, p_s ∈ aoaRayLocus 0 (θ p_s)) :
    ∀ p_s ∈ M_d_R, ∃ p_f ∈ frontier R,
      IsTestPoint R p_f ∧ IsFirstOrderReflectionLink O 0 p_f p_s ∧
        p_s = reflectorMap c0 ((‖p_s - p_f‖ + ‖p_s‖) / c0) (θ p_s) p_f := by
  intro p_s hp_s
  obtain ⟨p_f, hp_f, hlink, hmap⟩ :=
    boundary_testPoint_recovers_effectiveReflector_of_convex hR_conv h0_cl hM_disj hc0
      (h_disc.2 hp_s) (hray p_s hp_s)
  exact ⟨p_f, hp_f, isTestPoint_of_mem_frontier hp_f, hlink, hmap⟩

/-- Reflector indicator $M(x, y) = \mathbf{1}_{\mathcal{M}_s^{(\mathcal{R})}}(x, y)$
(`\label{Mxy}`, Eq. (8)). -/
noncomputable def reflectorIndicator (M_s_R : Set Point2D) (p : Point2D) : ℝ :=
  Set.indicator M_s_R (fun _ ↦ (1 : ℝ)) p

theorem reflectorIndicator_def (M_s_R : Set Point2D) (p : Point2D) :
    reflectorIndicator M_s_R p = Set.indicator M_s_R (fun _ ↦ (1 : ℝ)) p := by
  unfold reflectorIndicator; rfl

@[simp] theorem reflectorIndicator_of_mem {M_s_R : Set Point2D} {p : Point2D}
    (hp : p ∈ M_s_R) : reflectorIndicator M_s_R p = 1 := by
  rw [reflectorIndicator_def]; exact Set.indicator_of_mem hp _

@[simp] theorem reflectorIndicator_of_notMem {M_s_R : Set Point2D} {p : Point2D}
    (hp : p ∉ M_s_R) : reflectorIndicator M_s_R p = 0 := by
  rw [reflectorIndicator_def]; exact Set.indicator_of_notMem hp _

@[simp] theorem reflectorIndicator_sq (M_s_R : Set Point2D) (p : Point2D) :
    reflectorIndicator M_s_R p ^ 2 = reflectorIndicator M_s_R p := by
  by_cases hp : p ∈ M_s_R <;> simp [hp]

theorem integral_reflectorIndicator_sq {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R) :
    (∫ p : Point2D, reflectorIndicator M_s_R p ^ 2) = volume.real M_s_R := by
  simp_rw [reflectorIndicator_sq, reflectorIndicator_def]
  rw [integral_indicator hM, setIntegral_const, smul_eq_mul, mul_one]

/-- Finite $L^2$ energy of the reflector indicator on any bounded measurable set
$\mathcal{M}_s^{(\mathcal{R})}$ (`main.tex:610`, Eq. (10)). -/
theorem integrable_reflectorIndicator_sq {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (hB : Bornology.IsBounded M_s_R) :
    Integrable (fun p : Point2D ↦ ‖reflectorIndicator M_s_R p‖ ^ 2) := by
  have h_eq : (fun p : Point2D ↦ ‖reflectorIndicator M_s_R p‖ ^ 2) =
      Set.indicator M_s_R (fun _ ↦ (1 : ℝ)) := by
    ext p; by_cases hp : p ∈ M_s_R <;> simp [hp]
  rw [h_eq]
  exact (integrableOn_const hB.measure_lt_top.ne).integrable_indicator hM

/-- 2D spatial Fourier phase kernel $e^{-2\pi j (\lambda_1 x + \lambda_2 y)}$. -/
noncomputable def fourierPhase2D (lam₁ lam₂ : ℝ) (p : Point2D) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * (lam₁ * pointX p + lam₂ * pointY p)) * Complex.I)

theorem fourierPhase2D_def (lam₁ lam₂ : ℝ) (p : Point2D) : fourierPhase2D lam₁ lam₂ p =
    Complex.exp (↑(-2 * Real.pi * (lam₁ * pointX p + lam₂ * pointY p)) * Complex.I) := by
  unfold fourierPhase2D; rfl

theorem continuous_fourierPhase2D (lam₁ lam₂ : ℝ) : Continuous (fourierPhase2D lam₁ lam₂) := by
  simp_rw [funext (fourierPhase2D_def lam₁ lam₂), pointX_def, pointY_def]
  have h0 : Continuous fun p : Point2D ↦ p 0 := by fun_prop
  have h1 : Continuous fun p : Point2D ↦ p 1 := by fun_prop
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_const.mul h0).add (continuous_const.mul h1)))).mul
      continuous_const)

@[simp] theorem fourierPhase2D_zero (p : Point2D) : fourierPhase2D 0 0 p = 1 := by
  simp [fourierPhase2D_def]

@[simp] theorem norm_fourierPhase2D (lam₁ lam₂ : ℝ) (p : Point2D) :
    ‖fourierPhase2D lam₁ lam₂ p‖ = 1 := by
  rw [fourierPhase2D_def]; exact Complex.norm_exp_ofReal_mul_I _

theorem fourierPhase2D_mul_conj (lam₁ lam₂ : ℝ) (p : Point2D) :
    fourierPhase2D lam₁ lam₂ p * star (fourierPhase2D lam₁ lam₂ p) = 1 := by
  change fourierPhase2D lam₁ lam₂ p * (starRingEnd ℂ) (fourierPhase2D lam₁ lam₂ p) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_fourierPhase2D]; norm_num

/-- 2D spatial Fourier transform $M_\lambda(\lambda_1, \lambda_2)$ (`\label{2dF}`, Eq. (9)). -/
noncomputable def reflectorFourier (M_s_R : Set Point2D) (lam₁ lam₂ : ℝ) : ℂ :=
  ∫ p : Point2D, (reflectorIndicator M_s_R p : ℂ) * fourierPhase2D lam₁ lam₂ p

theorem reflectorFourier_def (M_s_R : Set Point2D) (lam₁ lam₂ : ℝ) :
    reflectorFourier M_s_R lam₁ lam₂ =
      ∫ p : Point2D, (reflectorIndicator M_s_R p : ℂ) * fourierPhase2D lam₁ lam₂ p := by
  unfold reflectorFourier; rfl

theorem reflectorFourier_eq_setIntegral {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (lam₁ lam₂ : ℝ) :
    reflectorFourier M_s_R lam₁ lam₂ = ∫ p in M_s_R, fourierPhase2D lam₁ lam₂ p := by
  rw [reflectorFourier_def, ← integral_indicator hM]
  congr 1; ext p; by_cases hp : p ∈ M_s_R <;> simp [hp]

theorem reflectorFourier_zero_zero {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R) :
    reflectorFourier M_s_R 0 0 = (volume.real M_s_R : ℂ) := by
  rw [reflectorFourier_eq_setIntegral hM]; simp

theorem norm_reflectorFourier_le_volume {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (lam₁ lam₂ : ℝ) : ‖reflectorFourier M_s_R lam₁ lam₂‖ ≤ volume.real M_s_R := by
  rw [reflectorFourier_eq_setIntegral hM]
  calc ‖∫ p in M_s_R, fourierPhase2D lam₁ lam₂ p‖ ≤
        ∫ p in M_s_R, ‖fourierPhase2D lam₁ lam₂ p‖ := norm_integral_le_integral_norm _
    _ = volume.real M_s_R := by simp

/-- Uniform density $f_R(\mathbf{p}) =
\frac{1}{\mathrm{Vol}(\mathcal{M}_s^{(\mathcal{R})})} \mathbf{1}_{\mathcal{M}_s^{(\mathcal{R})}}$
(Eq. (14)). -/
noncomputable def uniformReflectorPdf (M_s_R : Set Point2D) (p : Point2D) : ℝ :=
  Set.indicator M_s_R (fun _ ↦ 1 / volume.real M_s_R) p

theorem uniformReflectorPdf_def (M_s_R : Set Point2D) (p : Point2D) :
    uniformReflectorPdf M_s_R p = Set.indicator M_s_R (fun _ ↦ 1 / volume.real M_s_R) p := by
  unfold uniformReflectorPdf; rfl

/-- Expectation of `fourierPhase2D` under $f_R$ equals $M_\lambda / \mathrm{Vol}$
(Appendix C, Eqs. (49)–(50)). -/
theorem integral_uniformReflectorPdf_fourier (M_s_R : Set Point2D) (lam₁ lam₂ : ℝ) :
    (∫ p : Point2D, (uniformReflectorPdf M_s_R p : ℂ) * fourierPhase2D lam₁ lam₂ p) =
      reflectorFourier M_s_R lam₁ lam₂ / (volume.real M_s_R : ℂ) := by
  have h_eq : (fun p : Point2D ↦ (uniformReflectorPdf M_s_R p : ℂ) * fourierPhase2D lam₁ lam₂ p) =
      fun p : Point2D ↦ ((1 / (volume.real M_s_R : ℂ)) *
        ((reflectorIndicator M_s_R p : ℂ) * fourierPhase2D lam₁ lam₂ p)) := by
    ext p; by_cases hp : p ∈ M_s_R <;> simp [uniformReflectorPdf_def, hp, mul_comm]
  rw [h_eq, integral_const_mul, ← reflectorFourier_def, one_div_mul_eq_div]

/-! ### Probability helpers for empirical Fourier estimation -/

private theorem integrable_fourierPhase2D_comp {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (lam₁ lam₂ : ℝ) {X : Ω → Point2D}
    (hX : Measurable X) : Integrable (fun ω ↦ fourierPhase2D lam₁ lam₂ (X ω)) :=
  Integrable.of_bound
    ((continuous_fourierPhase2D lam₁ lam₂).measurable.comp hX).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by rw [norm_fourierPhase2D])

private theorem integral_fourierPhase2D_withDensity {Ω : Type*} [MeasureSpace Ω]
    {g : Point2D → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ p, 0 ≤ g p) (lam₁ lam₂ : ℝ)
    {X : Ω → Point2D}
    (h_law : HasLaw X (volume.withDensity (fun p ↦ ENNReal.ofReal (g p))) volume) :
    (∫ ω, fourierPhase2D lam₁ lam₂ (X ω)) =
      ∫ p : Point2D, (g p : ℂ) * fourierPhase2D lam₁ lam₂ p := by
  have h_comp := h_law.integral_comp (continuous_fourierPhase2D lam₁ lam₂).aestronglyMeasurable
  change (∫ ω, fourierPhase2D lam₁ lam₂ (X ω)) = _ at h_comp
  rw [h_comp, integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hg_nn _), Complex.real_smul]

private theorem integral_fourierPhase2D_uniform {Ω : Type*} [MeasureSpace Ω]
    {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R) (lam₁ lam₂ : ℝ) {X : Ω → Point2D}
    (h_law : HasLaw X
      (volume.withDensity (fun p ↦ ENNReal.ofReal (uniformReflectorPdf M_s_R p))) volume) :
    (∫ ω, fourierPhase2D lam₁ lam₂ (X ω)) =
      reflectorFourier M_s_R lam₁ lam₂ / (volume.real M_s_R : ℂ) := by
  have hmeas : Measurable (uniformReflectorPdf M_s_R) := by
    simp_rw [funext (uniformReflectorPdf_def M_s_R)]; exact measurable_const.indicator hM
  have hnn : ∀ p, 0 ≤ uniformReflectorPdf M_s_R p := fun p ↦ by
    rw [uniformReflectorPdf_def]
    exact Set.indicator_nonneg (fun _ _ ↦ div_nonneg zero_le_one measureReal_nonneg) p
  rw [integral_fourierPhase2D_withDensity hmeas hnn lam₁ lam₂ h_law,
    integral_uniformReflectorPdf_fourier]

private theorem integral_fourierPhase2D_cross_of_indep {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (lam₁ lam₂ : ℝ)
    {X Y : Ω → Point2D} (hX : Measurable X) (hY : Measurable Y) (h_ind : IndepFun X Y volume)
    {m : ℂ} (hmX : (∫ ω, fourierPhase2D lam₁ lam₂ (X ω)) = m)
    (hmY : (∫ ω, fourierPhase2D lam₁ lam₂ (Y ω)) = m) :
    (∫ ω, (fourierPhase2D lam₁ lam₂ (X ω) * star (fourierPhase2D lam₁ lam₂ (Y ω))).re) =
      ‖m‖ ^ 2 := by
  let φ := fourierPhase2D lam₁ lam₂
  have hφ_meas : Measurable φ := (continuous_fourierPhase2D lam₁ lam₂).measurable
  have hφs_meas : Measurable (fun p ↦ star (φ p)) := continuous_star.measurable.comp hφ_meas
  have h_ind' : IndepFun (fun ω ↦ φ (X ω)) (fun ω ↦ star (φ (Y ω))) volume :=
    h_ind.comp hφ_meas hφs_meas
  have hX_asm : AEStronglyMeasurable (fun ω ↦ φ (X ω)) volume :=
    (hφ_meas.comp hX).aestronglyMeasurable
  have hY_asm : AEStronglyMeasurable (fun ω ↦ star (φ (Y ω))) volume :=
    (hφs_meas.comp hY).aestronglyMeasurable
  have hprod_int : Integrable (fun ω ↦ φ (X ω) * star (φ (Y ω))) volume :=
    Integrable.of_bound (hX_asm.mul hY_asm) 1 (.of_forall fun ω ↦ by
      rw [norm_mul, norm_star, norm_fourierPhase2D, norm_fourierPhase2D, mul_one])
  change (∫ ω, RCLike.re (φ (X ω) * star (φ (Y ω)))) = _
  rw [integral_re hprod_int, h_ind'.integral_fun_mul_eq_mul_integral hX_asm hY_asm]
  have h_conj : (∫ ω, star (φ (Y ω))) = star m := by
    change (∫ ω, (starRingEnd ℂ) (φ (Y ω))) = (starRingEnd ℂ) m; rw [integral_conj, hmY]
  change ((∫ ω, φ (X ω)) * ∫ ω, star (φ (Y ω))).re = ‖m‖ ^ 2
  rw [hmX, h_conj]; change (m * (starRingEnd ℂ) m).re = ‖m‖ ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem empiricalFourier_unbiased_aux {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (c m : ℂ) (lam₁ lam₂ : ℝ) {N : ℕ}
    (X : Fin N → Ω → Point2D) (hX_meas : ∀ i : Fin N, Measurable (X i))
    (hm : ∀ i : Fin N, (∫ ω, fourierPhase2D lam₁ lam₂ (X i ω)) = m) :
    (∫ ω, c * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (X i ω)) = c * (N : ℂ) * m := by
  rw [integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ integrable_fourierPhase2D_comp lam₁ lam₂ (hX_meas i))]
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem empiricalFourier_variance_aux {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (c μ : ℂ) (lam₁ lam₂ : ℝ) {N : ℕ}
    (X : Fin N → Ω → Point2D) (hX_meas : ∀ i : Fin N, Measurable (X i))
    (h_mean : (∫ ω, c * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (X i ω)) = μ) :
    (∫ ω, ‖c * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (X i ω) - μ‖ ^ 2) =
      (∫ ω, ‖c * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (X i ω)‖ ^ 2) - ‖μ‖ ^ 2 := by
  let Z : Ω → ℂ := fun ω ↦ c * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (X i ω)
  have hZ_int : Integrable Z :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_fourierPhase2D_comp lam₁ lam₂ (hX_meas i)).const_mul c
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) := by
    refine Integrable.of_bound (hZ_int.1.norm.pow 2) ((‖c‖ * N) ^ 2) (.of_forall fun ω ↦ ?_)
    have hbd : ‖Z ω‖ ≤ ‖c‖ * (N : ℝ) := by
      rw [show Z ω = c * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (X i ω) from rfl, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
      calc ‖∑ i : Fin N, fourierPhase2D lam₁ lam₂ (X i ω)‖ ≤
            ∑ i : Fin N, ‖fourierPhase2D lam₁ lam₂ (X i ω)‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg (Z ω)]) hbd
  have h_pt : (fun ω ↦ ‖Z ω - μ‖ ^ 2) =
      fun ω ↦ ‖Z ω‖ ^ 2 - 2 * (Z ω * star μ).re + ‖μ‖ ^ 2 := by
    ext ω; change ‖Z ω - μ‖ ^ 2 = ‖Z ω‖ ^ 2 - 2 * (Z ω * (starRingEnd ℂ) μ).re + ‖μ‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h_cross : Integrable (fun ω ↦ 2 * (Z ω * star μ).re) :=
    ((hZ_int.mul_const (star μ)).re).const_mul 2
  have h_re_int : (∫ ω, (Z ω * star μ).re) = (∫ ω, Z ω * star μ).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm (hZ_int.mul_const (star μ))
  rw [h_pt]
  change (∫ ω, ((fun ω ↦ ‖Z ω‖ ^ 2) - (fun ω ↦ 2 * (Z ω * star μ).re)) ω + ‖μ‖ ^ 2) = _
  rw [integral_add (hZ_sq_int.sub h_cross) (integrable_const _)]
  dsimp only [Pi.sub_apply]
  rw [integral_sub hZ_sq_int h_cross, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, h_re_int, integral_mul_const, h_mean]
  have hμ_sq : (μ * star μ).re = ‖μ‖ ^ 2 := by
    change (μ * (starRingEnd ℂ) μ).re = ‖μ‖ ^ 2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hμ_sq]; ring

/-! ### Lemma 6 and Appendix C: Volume-scaled Fourier estimator -/

/-- Volume-scaled empirical Fourier estimator
$\tilde{M}_\lambda(\lambda_1, \lambda_2) = \frac{\mathrm{Vol}(\mathcal{M}_s^{(\mathcal{R})})}{N}
\sum_{i=1}^N e^{-2\pi j(\lambda_1 x_i + \lambda_2 y_i)}$ (`\label{disf}`, Eq. (15), Lemma 6). -/
noncomputable def scaledEmpiricalFourier (M_s_R : Set Point2D) (lam₁ lam₂ : ℝ) {N : ℕ}
    (x : Fin N → Point2D) : ℂ :=
  ((volume.real M_s_R : ℂ) / (N : ℂ)) * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (x i)

theorem scaledEmpiricalFourier_def (M_s_R : Set Point2D) (lam₁ lam₂ : ℝ) {N : ℕ}
    (x : Fin N → Point2D) : scaledEmpiricalFourier M_s_R lam₁ lam₂ x =
      ((volume.real M_s_R : ℂ) / (N : ℂ)) * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (x i) := by
  unfold scaledEmpiricalFourier; rfl

/-- Unbiasedness of `scaledEmpiricalFourier` under uniform sampling (Lemma 6, Eqs. (48)–(51)). -/
theorem scaledEmpiricalFourier_unbiased {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (hV : volume.real M_s_R ≠ 0) (lam₁ lam₂ : ℝ) {N : ℕ} (hN : N ≠ 0) (X : Fin N → Ω → Point2D)
    (hX_meas : ∀ i : Fin N, Measurable (X i)) (h_law : ∀ i : Fin N, HasLaw (X i)
      (volume.withDensity (fun p ↦ ENNReal.ofReal (uniformReflectorPdf M_s_R p))) volume) :
    (∫ ω, scaledEmpiricalFourier M_s_R lam₁ lam₂ (fun i ↦ X i ω)) =
      reflectorFourier M_s_R lam₁ lam₂ := by
  simp only [scaledEmpiricalFourier_def]
  rw [empiricalFourier_unbiased_aux _ _ lam₁ lam₂ X hX_meas
      (fun i ↦ integral_fourierPhase2D_uniform hM lam₁ lam₂ (h_law i))]
  field_simp [Nat.cast_ne_zero.mpr hN, Complex.ofReal_ne_zero.mpr hV]

/-- Decomposition of $\lvert \sum_{i=1}^N z_i \rvert^2$ for unit-modulus $z_i$. -/
theorem sum_mul_conj_eq_diag_add_offDiag {N : ℕ} (z : Fin N → ℂ) (hz : ∀ i : Fin N, ‖z i‖ = 1) :
    (∑ i : Fin N, z i) * (∑ k : Fin N, star (z k)) =
      (N : ℂ) + ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, z i * star (z k) := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have h_split : ∀ i : Fin N, (∑ k : Fin N, z i * star (z k)) =
      1 + ∑ k ∈ Finset.univ.erase i, z i * star (z k) := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1; change z i * (starRingEnd ℂ) (z i) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]; norm_num
  simp_rw [h_split]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]

/-- Pointwise decomposition of $\lVert \sum_{i=1}^N e^{-2\pi j(\lambda_1 x_i + \lambda_2 y_i)}
\rVert^2$. -/
theorem norm_sq_sum_fourierPhase2D_eq {N : ℕ} (lam₁ lam₂ : ℝ) (x : Fin N → Point2D) :
    ‖∑ i : Fin N, fourierPhase2D lam₁ lam₂ (x i)‖ ^ 2 = (N : ℝ) +
      ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        (fourierPhase2D lam₁ lam₂ (x i) * star (fourierPhase2D lam₁ lam₂ (x k))).re := by
  have h1 := congr_arg Complex.re
    (sum_mul_conj_eq_diag_add_offDiag (fun i ↦ fourierPhase2D lam₁ lam₂ (x i))
      (fun i ↦ norm_fourierPhase2D lam₁ lam₂ (x i)))
  have h_lhs : ((∑ i : Fin N, fourierPhase2D lam₁ lam₂ (x i)) *
        ∑ k : Fin N, star (fourierPhase2D lam₁ lam₂ (x k))).re =
      ‖∑ i : Fin N, fourierPhase2D lam₁ lam₂ (x i)‖ ^ 2 := by
    rw [← star_sum]
    change ((∑ i : Fin N, fourierPhase2D lam₁ lam₂ (x i)) *
        (starRingEnd ℂ) (∑ i : Fin N, fourierPhase2D lam₁ lam₂ (x i))).re = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← h_lhs, h1, Complex.add_re, Complex.natCast_re]
  congr 1; simp_rw [Complex.re_sum]

private theorem integral_norm_sq_const_mul_sum_fourierPhase2D {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (c : ℂ) {r : ℝ} (hc : ‖c‖ = r) {N : ℕ}
    (hN : N ≠ 0) (lam₁ lam₂ : ℝ) {X : Fin N → Ω → Point2D}
    (hX_meas : ∀ i : Fin N, Measurable (X i))
    (h_indep : Pairwise (fun i k ↦ IndepFun (X i) (X k) volume)) {m : ℂ}
    (hm : ∀ i : Fin N, (∫ ω, fourierPhase2D lam₁ lam₂ (X i ω)) = m) :
    (∫ ω, ‖c * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (X i ω)‖ ^ 2) =
      r ^ 2 * ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ‖m‖ ^ 2) := by
  have h_int : ∀ i k : Fin N, Integrable (fun ω ↦
      (fourierPhase2D lam₁ lam₂ (X i ω) * star (fourierPhase2D lam₁ lam₂ (X k ω))).re) := by
    intro i k; have hφ := (continuous_fourierPhase2D lam₁ lam₂).measurable
    refine Integrable.of_bound ((Complex.continuous_re.measurable.comp ((hφ.comp (hX_meas i)).mul
        (continuous_star.measurable.comp (hφ.comp (hX_meas k))))).aestronglyMeasurable)
      1 (.of_forall fun ω ↦ ?_)
    have hbd := Complex.abs_re_le_norm
      (fourierPhase2D lam₁ lam₂ (X i ω) * star (fourierPhase2D lam₁ lam₂ (X k ω)))
    rw [norm_mul, norm_star, norm_fourierPhase2D, norm_fourierPhase2D, mul_one] at hbd
    rwa [Real.norm_eq_abs]
  have h_cov : ∀ i : Fin N, ∀ k ∈ Finset.univ.erase i, (∫ ω, (fourierPhase2D lam₁ lam₂ (X i ω) *
        star (fourierPhase2D lam₁ lam₂ (X k ω))).re) = ‖m‖ ^ 2 := fun i k hk ↦
    integral_fourierPhase2D_cross_of_indep lam₁ lam₂ (hX_meas i) (hX_meas k)
      (h_indep (Finset.ne_of_mem_erase hk).symm) (hm i) (hm k)
  have h_sum_int : Integrable (fun ω ↦ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
      (fourierPhase2D lam₁ lam₂ (X i ω) * star (fourierPhase2D lam₁ lam₂ (X k ω))).re) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ h_int i k
  have h_inner : ∀ i : Fin N, (∫ ω, ∑ k ∈ Finset.univ.erase i,
      (fourierPhase2D lam₁ lam₂ (X i ω) * star (fourierPhase2D lam₁ lam₂ (X k ω))).re) =
      ((N : ℝ) - 1) * ‖m‖ ^ 2 := fun i ↦ by
    rw [integral_finsetSum _ (fun k _ ↦ h_int i k), Finset.sum_congr rfl (h_cov i),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN), Nat.cast_one]
  simp_rw [norm_mul, hc, mul_pow, norm_sq_sum_fourierPhase2D_eq]
  rw [integral_const_mul, integral_add (integrable_const (N : ℝ)) h_sum_int, integral_const,
    probReal_univ, smul_eq_mul, one_mul,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun k _ ↦ h_int i k)]
  simp_rw [h_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]

theorem scaledEmpiricalFourier_second_moment {M_s_R : Set Point2D} {N : ℕ} (hN : N ≠ 0)
    (hV : volume.real M_s_R ≠ 0) (lam₁ lam₂ : ℝ) :
    (volume.real M_s_R / (N : ℝ)) ^ 2 * ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) *
        (‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2 / volume.real M_s_R ^ 2)) =
      volume.real M_s_R ^ 2 / (N : ℝ) +
        (N : ℝ) * ((N : ℝ) - 1) * ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2 / (N : ℝ) ^ 2 := by
  field_simp [Nat.cast_ne_zero.mpr hN, hV]

/-- Exact Bochner second-moment identity for `scaledEmpiricalFourier`
(Appendix C, Eqs. (53)–(55)). -/
theorem integral_norm_sq_scaledEmpiricalFourier {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (hV : volume.real M_s_R ≠ 0) {N : ℕ} (hN : N ≠ 0) (lam₁ lam₂ : ℝ) (X : Fin N → Ω → Point2D)
    (hX_meas : ∀ i : Fin N, Measurable (X i)) (h_law : ∀ i : Fin N, HasLaw (X i)
      (volume.withDensity (fun p ↦ ENNReal.ofReal (uniformReflectorPdf M_s_R p))) volume)
    (h_indep : Pairwise (fun i k ↦ IndepFun (X i) (X k) volume)) :
    (∫ ω, ‖scaledEmpiricalFourier M_s_R lam₁ lam₂ (fun i ↦ X i ω)‖ ^ 2) =
      volume.real M_s_R ^ 2 / (N : ℝ) +
        (N : ℝ) * ((N : ℝ) - 1) * ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2 / (N : ℝ) ^ 2 := by
  have hc : ‖(volume.real M_s_R : ℂ) / (N : ℂ)‖ = volume.real M_s_R / (N : ℝ) := by
    rw [norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg measureReal_nonneg]
  simp only [scaledEmpiricalFourier_def]
  rw [integral_norm_sq_const_mul_sum_fourierPhase2D _ hc hN lam₁ lam₂ hX_meas h_indep
      (fun i ↦ integral_fourierPhase2D_uniform hM lam₁ lam₂ (h_law i)),
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  simpa [div_pow] using scaledEmpiricalFourier_second_moment hN hV lam₁ lam₂

theorem scaledEmpiricalFourier_variance (M_s_R : Set Point2D) {N : ℕ} (hN : N ≠ 0)
    (lam₁ lam₂ : ℝ) : (volume.real M_s_R ^ 2 / (N : ℝ) +
        (N : ℝ) * ((N : ℝ) - 1) * ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2 / (N : ℝ) ^ 2) -
      ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2 =
      (volume.real M_s_R ^ 2 - ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2) / (N : ℝ) := by
  field_simp [Nat.cast_ne_zero.mpr hN]; ring

/-- Exact Bochner variance integral for `scaledEmpiricalFourier` (Lemma 6 and repaired Appendix C,
Eq. (56), `main.tex:974-998`). -/
theorem scaledEmpiricalFourier_variance_integral {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (hV : volume.real M_s_R ≠ 0) {N : ℕ} (hN : N ≠ 0) (lam₁ lam₂ : ℝ) (X : Fin N → Ω → Point2D)
    (hX_meas : ∀ i : Fin N, Measurable (X i)) (h_law : ∀ i : Fin N, HasLaw (X i)
      (volume.withDensity (fun p ↦ ENNReal.ofReal (uniformReflectorPdf M_s_R p))) volume)
    (h_indep : Pairwise (fun i k ↦ IndepFun (X i) (X k) volume)) :
    (∫ ω, ‖scaledEmpiricalFourier M_s_R lam₁ lam₂ (fun i ↦ X i ω) -
        reflectorFourier M_s_R lam₁ lam₂‖ ^ 2) =
      (volume.real M_s_R ^ 2 - ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2) / (N : ℝ) := by
  have hm := scaledEmpiricalFourier_unbiased hM hV lam₁ lam₂ hN X hX_meas h_law
  simp only [scaledEmpiricalFourier_def] at hm ⊢
  rw [empiricalFourier_variance_aux _ _ lam₁ lam₂ X hX_meas hm]
  change (∫ ω, ‖scaledEmpiricalFourier M_s_R lam₁ lam₂ (fun i ↦ X i ω)‖ ^ 2) - _ = _
  rw [integral_norm_sq_scaledEmpiricalFourier hM hV hN lam₁ lam₂ X hX_meas h_law h_indep]
  exact scaledEmpiricalFourier_variance M_s_R hN lam₁ lam₂

theorem scaledEmpiricalFourier_variance_bounds {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (N : ℕ) (lam₁ lam₂ : ℝ) :
    0 ≤ (volume.real M_s_R ^ 2 - ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2) / (N : ℝ) ∧
      (volume.real M_s_R ^ 2 - ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2) / (N : ℝ) ≤
        volume.real M_s_R ^ 2 / (N : ℝ) := by
  have hle := norm_reflectorFourier_le_volume hM lam₁ lam₂
  have hsq : ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2 ≤ volume.real M_s_R ^ 2 := by
    nlinarith [norm_nonneg (reflectorFourier M_s_R lam₁ lam₂)]
  refine ⟨div_nonneg (sub_nonneg.mpr hsq) (Nat.cast_nonneg N), ?_⟩
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖reflectorFourier M_s_R lam₁ lam₂‖])
    (Nat.cast_nonneg N)

/-- Counterexample to printed Eq. (56) (`main.tex:997`): for $\mathrm{Vol} > 1$ and $N > 0$, the
literal expression without exponent $2$ is strictly negative at $(0, 0)$. -/
theorem printedScaledFourierVariance_counterexample {M_s_R : Set Point2D}
    (hM : MeasurableSet M_s_R) (hvol : 1 < volume.real M_s_R) {N : ℕ} (hN : 0 < N) :
    (volume.real M_s_R ^ 2 - ‖reflectorFourier M_s_R 0 0‖ ^ 2) / (N : ℝ) = 0 ∧
      (volume.real M_s_R - ‖reflectorFourier M_s_R 0 0‖ ^ 2) / (N : ℝ) < 0 := by
  have h0 : ‖reflectorFourier M_s_R 0 0‖ = volume.real M_s_R := by
    rw [reflectorFourier_zero_zero hM, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [h0]; exact ⟨by ring, div_neg_of_neg_of_pos (by nlinarith) (Nat.cast_pos.mpr hN)⟩

theorem scaledEmpiricalFourier_variance_tendsto_zero (M_s_R : Set Point2D) (lam₁ lam₂ : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (volume.real M_s_R ^ 2 - ‖reflectorFourier M_s_R lam₁ lam₂‖ ^ 2) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  simpa using tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)) Filter.atTop Filter.atTop)

/-! ### Non-uniform sampling and Appendix D -/

/-- Density-weighted reflector function $M(x, y) f_S(\mathbf{p})$ (Eq. (16), `main.tex:649-655`). -/
noncomputable def weightedReflectorDensity (M_s_R : Set Point2D) (f_S : Point2D → ℝ)
    (p : Point2D) : ℝ := reflectorIndicator M_s_R p * f_S p

theorem weightedReflectorDensity_def (M_s_R : Set Point2D) (f_S : Point2D → ℝ) (p : Point2D) :
    weightedReflectorDensity M_s_R f_S p = reflectorIndicator M_s_R p * f_S p := by
  unfold weightedReflectorDensity; rfl

@[simp] theorem weightedReflectorDensity_of_mem {M_s_R : Set Point2D} {f_S : Point2D → ℝ}
    {p : Point2D} (hp : p ∈ M_s_R) : weightedReflectorDensity M_s_R f_S p = f_S p := by
  rw [weightedReflectorDensity_def, reflectorIndicator_of_mem hp, one_mul]

@[simp] theorem weightedReflectorDensity_of_notMem {M_s_R : Set Point2D} {f_S : Point2D → ℝ}
    {p : Point2D} (hp : p ∉ M_s_R) : weightedReflectorDensity M_s_R f_S p = 0 := by
  rw [weightedReflectorDensity_def, reflectorIndicator_of_notMem hp, zero_mul]

/-- When $f_S > 0$ on $\mathcal{M}_s^{(\mathcal{R})}$, $\mathrm{supp}(M f_S) = \mathrm{supp}(M) =
\mathcal{M}_s^{(\mathcal{R})}$ (`main.tex:661`). -/
theorem support_weightedReflectorDensity_eq {M_s_R : Set Point2D} {f_S : Point2D → ℝ}
    (hf : ∀ p ∈ M_s_R, 0 < f_S p) :
    Function.support (weightedReflectorDensity M_s_R f_S) =
      Function.support (reflectorIndicator M_s_R) ∧
      Function.support (reflectorIndicator M_s_R) = M_s_R := by
  have h1 : Function.support (reflectorIndicator M_s_R) = M_s_R := by
    ext p; by_cases hp : p ∈ M_s_R <;> simp [Function.mem_support, hp]
  refine ⟨?_, h1⟩
  ext p; by_cases hp : p ∈ M_s_R
  · simp [Function.mem_support, hp, ne_of_gt (hf p hp)]
  · simp [Function.mem_support, hp]

/-- 2D Fourier transform $\mathcal{F}\{M(x, y) f_S(\mathbf{p})\}(\lambda_1, \lambda_2)$
(Appendix D). -/
noncomputable def weightedReflectorFourier (M_s_R : Set Point2D) (f_S : Point2D → ℝ)
    (lam₁ lam₂ : ℝ) : ℂ :=
  ∫ p : Point2D, (weightedReflectorDensity M_s_R f_S p : ℂ) * fourierPhase2D lam₁ lam₂ p

theorem weightedReflectorFourier_def (M_s_R : Set Point2D) (f_S : Point2D → ℝ) (lam₁ lam₂ : ℝ) :
    weightedReflectorFourier M_s_R f_S lam₁ lam₂ =
      ∫ p : Point2D, (weightedReflectorDensity M_s_R f_S p : ℂ) * fourierPhase2D lam₁ lam₂ p := by
  unfold weightedReflectorFourier; rfl

theorem weightedReflectorFourier_eq_setIntegral {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (f_S : Point2D → ℝ) (lam₁ lam₂ : ℝ) : weightedReflectorFourier M_s_R f_S lam₁ lam₂ =
      ∫ p in M_s_R, (f_S p : ℂ) * fourierPhase2D lam₁ lam₂ p := by
  rw [weightedReflectorFourier_def, ← integral_indicator hM]
  congr 1; ext p; by_cases hp : p ∈ M_s_R <;> simp [hp]

private theorem weightedReflectorDensity_nonneg {M_s_R : Set Point2D} {f_S : Point2D → ℝ}
    (hf_nonneg : ∀ p ∈ M_s_R, 0 ≤ f_S p) (p : Point2D) :
    0 ≤ weightedReflectorDensity M_s_R f_S p := by
  by_cases hp : p ∈ M_s_R
  · rw [weightedReflectorDensity_of_mem hp]; exact hf_nonneg p hp
  · rw [weightedReflectorDensity_of_notMem hp]

private theorem measurable_weightedReflectorDensity {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    {f_S : Point2D → ℝ} (hf_meas : Measurable f_S) :
    Measurable (weightedReflectorDensity M_s_R f_S) := by
  simp_rw [funext (weightedReflectorDensity_def M_s_R f_S), funext (reflectorIndicator_def M_s_R)]
  exact (measurable_const.indicator hM).mul hf_meas

/-- When the density-weighted measure is a probability measure, `weightedReflectorDensity` is
integrable with total integral $1$. -/
theorem integrable_weightedReflectorDensity_of_isProbabilityMeasure
    {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R) {f_S : Point2D → ℝ}
    (hf_meas : Measurable f_S) (hf_nonneg : ∀ p ∈ M_s_R, 0 ≤ f_S p)
    (h_prob : IsProbabilityMeasure
      (volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p)))) :
    Integrable (weightedReflectorDensity M_s_R f_S) ∧
      (∫ p, weightedReflectorDensity M_s_R f_S p) = 1 := by
  have h_univ : (∫⁻ p, ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p)) = 1 := by
    have h1 := h_prob.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have h_nn := weightedReflectorDensity_nonneg hf_nonneg
  have h_int : Integrable (weightedReflectorDensity M_s_R f_S) := by
    refine ⟨(measurable_weightedReflectorDensity hM hf_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h_en : (fun p ↦ ‖weightedReflectorDensity M_s_R f_S p‖ₑ) =
        fun p ↦ ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p) := by
      ext p; exact Real.eNorm_eq_ofReal (h_nn p)
    rw [h_en, h_univ]; exact ENNReal.one_lt_top
  refine ⟨h_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h_nn) h_int.aestronglyMeasurable, h_univ,
    ENNReal.toReal_one]

/-- Under a probability density $M f_S$, $\lVert \mathcal{F}(M f_S)(\lambda_1, \lambda_2) \rVert
\le 1$ (`main.tex:1035-1038`). -/
theorem norm_weightedReflectorFourier_le_one {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    {f_S : Point2D → ℝ} (hf_meas : Measurable f_S) (hf_nonneg : ∀ p ∈ M_s_R, 0 ≤ f_S p)
    (h_prob : IsProbabilityMeasure
      (volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p))))
    (lam₁ lam₂ : ℝ) : ‖weightedReflectorFourier M_s_R f_S lam₁ lam₂‖ ≤ 1 := by
  obtain ⟨_, h_one⟩ :=
    integrable_weightedReflectorDensity_of_isProbabilityMeasure hM hf_meas hf_nonneg h_prob
  rw [weightedReflectorFourier_def]
  calc ‖∫ p : Point2D, (weightedReflectorDensity M_s_R f_S p : ℂ) * fourierPhase2D lam₁ lam₂ p‖ ≤
        ∫ p : Point2D,
          ‖(weightedReflectorDensity M_s_R f_S p : ℂ) * fourierPhase2D lam₁ lam₂ p‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ p : Point2D, weightedReflectorDensity M_s_R f_S p := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
      rw [norm_mul, norm_fourierPhase2D, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (weightedReflectorDensity_nonneg hf_nonneg p)]
    _ = 1 := h_one

theorem unscaledEmpiricalFourier_variance_bounds {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    {f_S : Point2D → ℝ} (hf_meas : Measurable f_S) (hf_nonneg : ∀ p ∈ M_s_R, 0 ≤ f_S p)
    (h_prob : IsProbabilityMeasure
      (volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p))))
    (N : ℕ) (lam₁ lam₂ : ℝ) :
    0 ≤ (1 - ‖weightedReflectorFourier M_s_R f_S lam₁ lam₂‖ ^ 2) / (N : ℝ) ∧
      (1 - ‖weightedReflectorFourier M_s_R f_S lam₁ lam₂‖ ^ 2) / (N : ℝ) ≤ 1 / (N : ℝ) := by
  have hsq : ‖weightedReflectorFourier M_s_R f_S lam₁ lam₂‖ ^ 2 ≤ 1 := by
    have hle := norm_weightedReflectorFourier_le_one hM hf_meas hf_nonneg h_prob lam₁ lam₂
    nlinarith [norm_nonneg (weightedReflectorFourier M_s_R f_S lam₁ lam₂)]
  refine ⟨div_nonneg (sub_nonneg.mpr hsq) (Nat.cast_nonneg N), ?_⟩
  exact div_le_div_of_nonneg_right
    (by linarith [sq_nonneg ‖weightedReflectorFourier M_s_R f_S lam₁ lam₂‖]) (Nat.cast_nonneg N)

/-- Non-vacuity witness for Appendix D on $S_0 = [0, 1]^2$ with $f_S \equiv 1$. -/
theorem exists_isProbabilityMeasure_weightedReflectorDensity :
    let S₀ : Set Point2D := {p | pointX p ∈ Set.Icc 0 1 ∧ pointY p ∈ Set.Icc 0 1}
    MeasurableSet S₀ ∧ IsProbabilityMeasure (volume.withDensity
      (fun p ↦ ENNReal.ofReal (weightedReflectorDensity S₀ (fun _ ↦ 1) p))) := by
  intro S₀
  have hS₀_meas : MeasurableSet S₀ := measurableSet_point2D_Icc_prod 0 1 0 1
  refine ⟨hS₀_meas, ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_eq : (fun p ↦ ENNReal.ofReal (weightedReflectorDensity S₀ (fun _ ↦ 1) p)) =
      S₀.indicator (fun _ ↦ (1 : ENNReal)) := by ext p; by_cases hp : p ∈ S₀ <;> simp [hp]
  rw [h_eq, lintegral_indicator hS₀_meas, setLIntegral_const]
  simpa [S₀] using volume_point2D_Icc_prod 0 1 0 1

private theorem integral_fourierPhase2D_weighted {Ω : Type*} [MeasureSpace Ω]
    {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R) {f_S : Point2D → ℝ}
    (hf_meas : Measurable f_S) (hf_nonneg : ∀ p ∈ M_s_R, 0 ≤ f_S p)
    (lam₁ lam₂ : ℝ) {X : Ω → Point2D} (h_law : HasLaw X
      (volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p)))
      volume) :
    (∫ ω, fourierPhase2D lam₁ lam₂ (X ω)) = weightedReflectorFourier M_s_R f_S lam₁ lam₂ := by
  rw [integral_fourierPhase2D_withDensity (measurable_weightedReflectorDensity hM hf_meas)
      (weightedReflectorDensity_nonneg hf_nonneg) lam₁ lam₂ h_law, ← weightedReflectorFourier_def]

/-- Unscaled empirical Fourier estimator $\frac{1}{N} \sum_{i=1}^N e^{-2\pi j(\lambda_1 x_i +
\lambda_2 y_i)}$ (`\label{disf3}`, Eq. (17) and `\label{disf2}`, Eq. (57)). -/
noncomputable def unscaledEmpiricalFourier (lam₁ lam₂ : ℝ) {N : ℕ} (x : Fin N → Point2D) : ℂ :=
  (1 / (N : ℂ)) * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (x i)

theorem unscaledEmpiricalFourier_def (lam₁ lam₂ : ℝ) {N : ℕ} (x : Fin N → Point2D) :
    unscaledEmpiricalFourier lam₁ lam₂ x =
      (1 / (N : ℂ)) * ∑ i : Fin N, fourierPhase2D lam₁ lam₂ (x i) := by
  unfold unscaledEmpiricalFourier; rfl

/-- Unbiasedness of `unscaledEmpiricalFourier` under non-uniform density $f_S$
(Appendix D, Eqs. (58)–(60)). -/
theorem unscaledEmpiricalFourier_unbiased {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (f_S : Point2D → ℝ) (hf_meas : Measurable f_S) (hf_nonneg : ∀ p ∈ M_s_R, 0 ≤ f_S p)
    (lam₁ lam₂ : ℝ) {N : ℕ} (hN : N ≠ 0) (X : Fin N → Ω → Point2D)
    (hX_meas : ∀ i : Fin N, Measurable (X i)) (h_law : ∀ i : Fin N, HasLaw (X i)
      (volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p)))
      volume) :
    (∫ ω, unscaledEmpiricalFourier lam₁ lam₂ (fun i ↦ X i ω)) =
      weightedReflectorFourier M_s_R f_S lam₁ lam₂ := by
  simp only [unscaledEmpiricalFourier_def]
  rw [empiricalFourier_unbiased_aux _ _ lam₁ lam₂ X hX_meas
      (fun i ↦ integral_fourierPhase2D_weighted hM hf_meas hf_nonneg lam₁ lam₂ (h_law i))]
  field_simp [Nat.cast_ne_zero.mpr hN]

theorem unscaledEmpiricalFourier_second_moment {N : ℕ} (hN : N ≠ 0) (M_norm_sq : ℝ) :
    1 / (N : ℝ) ^ 2 * ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * M_norm_sq) =
      (1 + ((N : ℝ) - 1) * M_norm_sq) / (N : ℝ) := by
  field_simp [Nat.cast_ne_zero.mpr hN]

/-- Exact Bochner second-moment identity for `unscaledEmpiricalFourier`
(Appendix D, Eqs. (61)–(62)). -/
theorem integral_norm_sq_unscaledEmpiricalFourier {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (f_S : Point2D → ℝ) (hf_meas : Measurable f_S) (hf_nonneg : ∀ p ∈ M_s_R, 0 ≤ f_S p)
    {N : ℕ} (hN : N ≠ 0) (lam₁ lam₂ : ℝ) (X : Fin N → Ω → Point2D)
    (hX_meas : ∀ i : Fin N, Measurable (X i)) (h_law : ∀ i : Fin N, HasLaw (X i)
      (volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p)))
      volume)
    (h_indep : Pairwise (fun i k ↦ IndepFun (X i) (X k) volume)) :
    (∫ ω, ‖unscaledEmpiricalFourier lam₁ lam₂ (fun i ↦ X i ω)‖ ^ 2) =
      (1 + ((N : ℝ) - 1) * ‖weightedReflectorFourier M_s_R f_S lam₁ lam₂‖ ^ 2) / (N : ℝ) := by
  have hc : ‖(1 : ℂ) / (N : ℂ)‖ = 1 / (N : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  simp only [unscaledEmpiricalFourier_def]
  rw [integral_norm_sq_const_mul_sum_fourierPhase2D _ hc hN lam₁ lam₂ hX_meas h_indep
      (fun i ↦ integral_fourierPhase2D_weighted hM hf_meas hf_nonneg lam₁ lam₂ (h_law i)),
    div_pow, one_pow]
  exact unscaledEmpiricalFourier_second_moment hN _

theorem unscaledEmpiricalFourier_variance {N : ℕ} (hN : N ≠ 0) (M_norm_sq : ℝ) :
    (1 + ((N : ℝ) - 1) * M_norm_sq) / (N : ℝ) - M_norm_sq = (1 - M_norm_sq) / (N : ℝ) := by
  field_simp [Nat.cast_ne_zero.mpr hN]; ring

/-- Exact Bochner variance integral for `unscaledEmpiricalFourier`
(repaired Appendix D, Eq. (63)). -/
theorem unscaledEmpiricalFourier_variance_integral {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (f_S : Point2D → ℝ) (hf_meas : Measurable f_S) (hf_nonneg : ∀ p ∈ M_s_R, 0 ≤ f_S p)
    {N : ℕ} (hN : N ≠ 0) (lam₁ lam₂ : ℝ) (X : Fin N → Ω → Point2D)
    (hX_meas : ∀ i : Fin N, Measurable (X i)) (h_law : ∀ i : Fin N, HasLaw (X i)
      (volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p)))
      volume)
    (h_indep : Pairwise (fun i k ↦ IndepFun (X i) (X k) volume)) :
    (∫ ω, ‖unscaledEmpiricalFourier lam₁ lam₂ (fun i ↦ X i ω) -
        weightedReflectorFourier M_s_R f_S lam₁ lam₂‖ ^ 2) =
      (1 - ‖weightedReflectorFourier M_s_R f_S lam₁ lam₂‖ ^ 2) / (N : ℝ) := by
  have hm := unscaledEmpiricalFourier_unbiased hM f_S hf_meas hf_nonneg lam₁ lam₂ hN X hX_meas h_law
  simp only [unscaledEmpiricalFourier_def] at hm ⊢
  rw [empiricalFourier_variance_aux _ _ lam₁ lam₂ X hX_meas hm]
  change (∫ ω, ‖unscaledEmpiricalFourier lam₁ lam₂ (fun i ↦ X i ω)‖ ^ 2) - _ = _
  rw [integral_norm_sq_unscaledEmpiricalFourier hM f_S hf_meas hf_nonneg hN lam₁ lam₂ X hX_meas
      h_law h_indep]
  exact unscaledEmpiricalFourier_variance hN _

/-- Counterexample to printed Eq. (63) (`main.tex:1036`): when $\mathrm{Vol} < 1$ and $N > 0$,
substituting $\mathrm{Vol}(\mathcal{S}_\epsilon(\mathcal{M}_s))$ for $1$ gives a strictly negative
value at $(0, 0)$. -/
theorem printedUnscaledFourierVariance_counterexample {M_s_R : Set Point2D}
    (hvol : volume.real M_s_R < 1) {f_S : Point2D → ℝ}
    (hf : weightedReflectorFourier M_s_R f_S 0 0 = 1) {N : ℕ} (hN : 0 < N) :
    (1 - ‖weightedReflectorFourier M_s_R f_S 0 0‖ ^ 2) / (N : ℝ) = 0 ∧
      (volume.real M_s_R - ‖weightedReflectorFourier M_s_R f_S 0 0‖ ^ 2) / (N : ℝ) < 0 := by
  rw [hf, norm_one, one_pow, sub_self, zero_div]
  exact ⟨rfl, div_neg_of_neg_of_pos (by linarith) (Nat.cast_pos.mpr hN)⟩

theorem unscaledEmpiricalFourier_variance_tendsto_zero (M_norm_sq : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (1 - M_norm_sq) / (N : ℝ)) Filter.atTop (nhds 0) := by
  simpa using tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)) Filter.atTop Filter.atTop)

/-! ### Uniform-grid 2D Riemann sum convergence (Eq. (12)), sequence $L^2$ convergence, and
i.i.d. witness -/

private theorem point2D_Icc_prod_isCompact (a₁ b₁ a₂ b₂ : ℝ) :
    IsCompact {p : Point2D | pointX p ∈ Set.Icc a₁ b₁ ∧ pointY p ∈ Set.Icc a₂ b₂} := by
  rw [point2DToProd_preimage_Icc]
  have hcont : Continuous point2DToProd.symm := by
    have h0 : Continuous fun z : ℝ × ℝ ↦ point2D z.1 z.2 := by
      rw [show (fun z : ℝ × ℝ ↦ point2D z.1 z.2) =
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘ fun z : ℝ × ℝ ↦ ![z.1, z.2] from by
        ext z i; fin_cases i <;> rfl]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    simpa [show (point2DToProd.symm : ℝ × ℝ → Point2D) = fun z ↦ point2D z.1 z.2 from by
      ext z i; fin_cases i <;> rfl] using h0
  rw [show point2DToProd ⁻¹' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) =
      point2DToProd.symm '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) from by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, MeasurableEquiv.symm_apply_eq]
    exact ⟨fun hp ↦ ⟨point2DToProd p, hp, rfl⟩, fun ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ hz⟩]
  exact (isCompact_Icc.prod isCompact_Icc).image hcont

private theorem point2DToProd_preimage_Ioc (a b c d : ℝ) :
    {p : Point2D | pointX p ∈ Set.Ioc a b ∧ pointY p ∈ Set.Ioc c d} =
      point2DToProd ⁻¹' (Set.Ioc a b ×ˢ Set.Ioc c d) := by
  ext p; simp only [Set.mem_preimage, Set.mem_prod, point2DToProd_apply]; rfl

private theorem measurableSet_point2D_Ioc_prod (a b c d : ℝ) :
    MeasurableSet {p : Point2D | pointX p ∈ Set.Ioc a b ∧ pointY p ∈ Set.Ioc c d} := by
  rw [point2DToProd_preimage_Ioc]
  exact (measurableSet_Ioc.prod measurableSet_Ioc).preimage point2DToProd.measurable

private theorem volume_point2D_Ioc_prod (a b c d : ℝ) :
    volume {p : Point2D | pointX p ∈ Set.Ioc a b ∧ pointY p ∈ Set.Ioc c d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [point2DToProd_preimage_Ioc, measurePreserving_point2DToProd.measure_preimage
      (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]

private theorem setIntegral_point2D_Icc_eq_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a₁ b₁ a₂ b₂ : ℝ) (f : Point2D → E) :
    (∫ p in {p : Point2D | pointX p ∈ Set.Icc a₁ b₁ ∧ pointY p ∈ Set.Icc a₂ b₂}, f p) =
      ∫ p in {p : Point2D | pointX p ∈ Set.Ioc a₁ b₁ ∧ pointY p ∈ Set.Ioc a₂ b₂}, f p := by
  have hae : (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ : Set (ℝ × ℝ)) =ᵐ[volume]
      Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self),
        measure_empty]
    · have hsub : (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) \ (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) ⊆
          (Set.Icc a₁ b₁ \ Set.Ioc a₁ b₁) ×ˢ Set.univ ∪
            Set.univ ×ˢ (Set.Icc a₂ b₂ \ Set.Ioc a₂ b₂) := by
        rintro ⟨x, y⟩ ⟨⟨hx1, hy1⟩, hnot⟩
        by_cases hx2 : x ∈ Set.Ioc a₁ b₁
        · exact Or.inr ⟨Set.mem_univ _, hy1, fun hy2 ↦ hnot ⟨hx2, hy2⟩⟩
        · exact Or.inl ⟨⟨hx1, hx2⟩, Set.mem_univ _⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.volume_eq_prod, Measure.prod_prod, (ae_eq_set.mp Ioc_ae_eq_Icc).2, zero_mul]
      · rw [Measure.volume_eq_prod, Measure.prod_prod, (ae_eq_set.mp Ioc_ae_eq_Icc).2, mul_zero]
  have hpre : {p : Point2D | pointX p ∈ Set.Ioc a₁ b₁ ∧ pointY p ∈ Set.Ioc a₂ b₂} =ᵐ[volume]
      {p : Point2D | pointX p ∈ Set.Icc a₁ b₁ ∧ pointY p ∈ Set.Icc a₂ b₂} := by
    rw [point2DToProd_preimage_Ioc, point2DToProd_preimage_Icc]
    exact measurePreserving_point2DToProd.quasiMeasurePreserving.preimage_ae_eq hae
  rw [Measure.restrict_congr_set hpre.symm]

private theorem iUnion_grid_Ioc {a b : ℝ} {n : ℕ} (hn : 0 < n) (hab : a ≤ b) :
    (⋃ i : Fin n, Set.Ioc (a + (i : ℝ) * (b - a) / n) (a + ((i : ℝ) + 1) * (b - a) / n)) =
      Set.Ioc a b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc]
  constructor
  · rintro ⟨i, hi1, hi2⟩
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hn1 : ((i : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hstep : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
    refine ⟨?_, ?_⟩
    · have hle : a ≤ a + (i : ℝ) * (b - a) / n := by
        rw [mul_div_assoc]; linarith [mul_nonneg h0 hstep]
      exact lt_of_le_of_lt hle hi1
    · have hle : a + ((i : ℝ) + 1) * (b - a) / n ≤ b := by
        rw [mul_div_assoc]
        calc a + ((i : ℝ) + 1) * ((b - a) / n)
            ≤ a + (n : ℝ) * ((b - a) / n) := by gcongr
          _ = b := by field_simp [hn_pos.ne']; ring
      exact hi2.trans hle
  · rintro ⟨hx1, hx2⟩
    let t : ℝ := (x - a) * n / (b - a)
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · linarith
    · have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
      have ht_pos : 0 < t := div_pos (mul_pos (sub_pos.mpr hx1) hn_pos) hba_pos
      have ht_le : t ≤ n := by
        rw [div_le_iff₀ hba_pos]
        have hle : x - a ≤ b - a := by linarith
        nlinarith [hn_pos]
      rcases exists_nat_one_div_lt (by positivity : (0 : ℝ) < 1) with ⟨_, _⟩
      let k : ℕ := Nat.ceil t - 1
      have hceil_pos : 1 ≤ Nat.ceil t := Nat.ceil_pos.mpr ht_pos
      have hceil_le : Nat.ceil t ≤ n := Nat.ceil_le.mpr ht_le
      have hk_lt : k < n := by omega
      have hk_eq : (k : ℝ) + 1 = (Nat.ceil t : ℝ) := by
        dsimp [k]; exact_mod_cast Nat.sub_add_cancel hceil_pos
      have hk_lt_t : (k : ℝ) < t := by
        by_cases hk0 : k = 0
        · rw [hk0, Nat.cast_zero]; exact ht_pos
        · have hk_lt_ceil : k < Nat.ceil t := by omega
          have := Nat.lt_ceil.mp hk_lt_ceil
          exact this
      have ht_le_k1 : t ≤ (k : ℝ) + 1 := by
        rw [hk_eq]; exact Nat.le_ceil t
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · change a + (k : ℝ) * (b - a) / n < x
        dsimp [t] at hk_lt_t
        rw [lt_div_iff₀ hba_pos] at hk_lt_t
        have : (k : ℝ) * ((b - a) / n) < x - a := by
          rw [mul_div_assoc', div_lt_iff₀ hn_pos]; linarith
        linarith [show (k : ℝ) * (b - a) / n = (k : ℝ) * ((b - a) / n) from by ring]
      · change x ≤ a + ((k : ℝ) + 1) * (b - a) / n
        dsimp [t] at ht_le_k1
        rw [div_le_iff₀ hba_pos] at ht_le_k1
        have : x - a ≤ ((k : ℝ) + 1) * ((b - a) / n) := by
          rw [mul_div_assoc', le_div_iff₀ hn_pos]; linarith
        linarith [show ((k : ℝ) + 1) * (b - a) / n = ((k : ℝ) + 1) * ((b - a) / n) from by ring]

private theorem pairwise_disjoint_grid_Ioc (a b : ℝ) (n : ℕ) (hab : a ≤ b) :
    Pairwise (Function.onFun Disjoint fun i : Fin n ↦
      Set.Ioc (a + (i : ℝ) * (b - a) / n) (a + ((i : ℝ) + 1) * (b - a) / n)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [sub_self, mul_zero, zero_div, add_zero, Set.mem_Ioc] at hxi
    linarith [hxi.1, hxi.2]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)
    have hstep : 0 < (b - a) / n := div_pos (sub_pos.mpr hab_lt) hn_pos
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hi1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      have h1 : a + ((i : ℝ) + 1) * (b - a) / n ≤ a + (j : ℝ) * (b - a) / n := by
        rw [mul_div_assoc, mul_div_assoc]; linarith [mul_le_mul_of_nonneg_right hi1 hstep.le]
      linarith [hxi.2, hxj.1]
    · have hj1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
      have h1 : a + ((j : ℝ) + 1) * (b - a) / n ≤ a + (i : ℝ) * (b - a) / n := by
        rw [mul_div_assoc, mul_div_assoc]; linarith [mul_le_mul_of_nonneg_right hj1 hstep.le]
      linarith [hxj.2, hxi.1]

/-- 2D midpoint Riemann sum convergence over any bounded rectangle
$B = [a_1, b_1] \times [a_2, b_2]$ (`main.tex:620`, Eq. (12)). -/
theorem riemannSum_rect_tendsto_setIntegral {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    {g : Point2D → ℂ} (hg : Continuous g) :
    let B : Set Point2D := {p : Point2D | pointX p ∈ Set.Icc a₁ b₁ ∧ pointY p ∈ Set.Icc a₂ b₂}
    Filter.Tendsto (fun n : ℕ ↦
      (((b₁ - a₁) * (b₂ - a₂) / (n : ℂ) ^ 2) *
        ∑ i : Fin n, ∑ j : Fin n,
          g (point2D (a₁ + ((i : ℝ) + 1 / 2) * (b₁ - a₁) / n)
            (a₂ + ((j : ℝ) + 1 / 2) * (b₂ - a₂) / n))))
      Filter.atTop (nhds (∫ p in B, g p)) := by
  intro B
  rw [Metric.tendsto_atTop]
  intro ε hε
  have harea_pos : 0 < (b₁ - a₁) * (b₂ - a₂) := mul_pos (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)
  have hB_cpt : IsCompact B := point2D_Icc_prod_isCompact a₁ b₁ a₂ b₂
  have huc : UniformContinuousOn g B := hB_cpt.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (b₁ - a₁) * (b₂ - a₂))) (by positivity)
  let M : ℝ := Real.sqrt ((b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hδ_pos hM_pos)
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hM_div : M / n < δ := by
    have h1 : (1 : ℝ) / n ≤ 1 / ((N₀ : ℝ) + 1) := by
      gcongr; exact_mod_cast hn
    have h2 : 1 / (n : ℝ) < δ / M := h1.trans_lt hN₀
    rw [div_lt_iff₀ hnR_pos]
    calc M = M * 1 := (mul_one M).symm
      _ < M * (δ / M * n) := by
        have : 1 < (δ / M) * n := by
          rw [one_div] at h2
          calc 1 = (n : ℝ)⁻¹ * n := (inv_mul_cancel₀ hnR_pos.ne').symm
            _ < (δ / M) * n := mul_lt_mul_of_pos_right h2 hnR_pos
        exact mul_lt_mul_of_pos_left this hM_pos
      _ = δ * n := by field_simp [hM_pos.ne']
  let Ix : Fin n → Set ℝ := fun i ↦
    Set.Ioc (a₁ + (i : ℝ) * (b₁ - a₁) / n) (a₁ + ((i : ℝ) + 1) * (b₁ - a₁) / n)
  let Iy : Fin n → Set ℝ := fun j ↦
    Set.Ioc (a₂ + (j : ℝ) * (b₂ - a₂) / n) (a₂ + ((j : ℝ) + 1) * (b₂ - a₂) / n)
  let R : Fin n × Fin n → Set Point2D := fun ij ↦
    {p : Point2D | pointX p ∈ Ix ij.1 ∧ pointY p ∈ Iy ij.2}
  let center : Fin n × Fin n → Point2D := fun ij ↦
    point2D (a₁ + ((ij.1 : ℝ) + 1 / 2) * (b₁ - a₁) / n)
      (a₂ + ((ij.2 : ℝ) + 1 / 2) * (b₂ - a₂) / n)
  have hR_meas : ∀ ij : Fin n × Fin n, MeasurableSet (R ij) := fun ij ↦
    measurableSet_point2D_Ioc_prod _ _ _ _
  have hR_disj :
      Set.Pairwise (↑(Finset.univ : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
        (Function.onFun Disjoint R) := by
    intro ij₁ _ ij₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    by_cases h1 : ij₁.1 = ij₂.1
    · have h2 : ij₁.2 ≠ ij₂.2 := fun h ↦ hne (Prod.ext h1 h)
      exact Set.disjoint_left.mp (pairwise_disjoint_grid_Ioc a₂ b₂ n hab₂.le h2) hp₁.2 hp₂.2
    · exact Set.disjoint_left.mp (pairwise_disjoint_grid_Ioc a₁ b₁ n hab₁.le h1) hp₁.1 hp₂.1
  have hR_union : (⋃ ij ∈ (Finset.univ : Finset (Fin n × Fin n)), R ij) =
      {p : Point2D | pointX p ∈ Set.Ioc a₁ b₁ ∧ pointY p ∈ Set.Ioc a₂ b₂} := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq, R]
    constructor
    · rintro ⟨⟨i, j⟩, hpx, hpy⟩
      have hx : pointX p ∈ Set.Ioc a₁ b₁ := by
        rw [← iUnion_grid_Ioc hn_pos hab₁.le]; exact Set.mem_iUnion.mpr ⟨i, hpx⟩
      have hy : pointY p ∈ Set.Ioc a₂ b₂ := by
        rw [← iUnion_grid_Ioc hn_pos hab₂.le]; exact Set.mem_iUnion.mpr ⟨j, hpy⟩
      exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      rw [← iUnion_grid_Ioc hn_pos hab₁.le, Set.mem_iUnion] at hx
      rw [← iUnion_grid_Ioc hn_pos hab₂.le, Set.mem_iUnion] at hy
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨(i, j), hi, hj⟩
  have hR_sub_B : ∀ ij : Fin n × Fin n, R ij ⊆ B := fun ij p hp ↦ by
    have hmem : p ∈ {p : Point2D | pointX p ∈ Set.Ioc a₁ b₁ ∧ pointY p ∈ Set.Ioc a₂ b₂} := by
      rw [← hR_union]; exact Set.mem_iUnion.mpr ⟨ij, Set.mem_iUnion.mpr ⟨Finset.mem_univ ij, hp⟩⟩
    exact ⟨Set.Ioc_subset_Icc_self hmem.1, Set.Ioc_subset_Icc_self hmem.2⟩
  have hcenter_mem : ∀ ij : Fin n × Fin n, center ij ∈ B := fun ij ↦ by
    have hi0 : (0 : ℝ) ≤ (ij.1 : ℝ) + 1 / 2 := by positivity
    have hi1 : (ij.1 : ℝ) + 1 / 2 ≤ n := by
      have : ((ij.1 : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt ij.1.isLt
      linarith
    have hj0 : (0 : ℝ) ≤ (ij.2 : ℝ) + 1 / 2 := by positivity
    have hj1 : (ij.2 : ℝ) + 1 / 2 ≤ n := by
      have : ((ij.2 : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt ij.2.isLt
      linarith
    have hx1 : a₁ ≤ a₁ + ((ij.1 : ℝ) + 1 / 2) * (b₁ - a₁) / n := by
      have : 0 ≤ ((ij.1 : ℝ) + 1 / 2) * (b₁ - a₁) / n := by positivity
      linarith
    have hx2 : a₁ + ((ij.1 : ℝ) + 1 / 2) * (b₁ - a₁) / n ≤ b₁ := by
      have hsub : ((ij.1 : ℝ) + 1 / 2) * (b₁ - a₁) / n ≤ (n : ℝ) * (b₁ - a₁) / n := by
        gcongr
      have hdiv : (n : ℝ) * (b₁ - a₁) / n = b₁ - a₁ := by field_simp [hnR_pos.ne']
      linarith
    have hy1 : a₂ ≤ a₂ + ((ij.2 : ℝ) + 1 / 2) * (b₂ - a₂) / n := by
      have : 0 ≤ ((ij.2 : ℝ) + 1 / 2) * (b₂ - a₂) / n := by positivity
      linarith
    have hy2 : a₂ + ((ij.2 : ℝ) + 1 / 2) * (b₂ - a₂) / n ≤ b₂ := by
      have hsub : ((ij.2 : ℝ) + 1 / 2) * (b₂ - a₂) / n ≤ (n : ℝ) * (b₂ - a₂) / n := by
        gcongr
      have hdiv : (n : ℝ) * (b₂ - a₂) / n = b₂ - a₂ := by field_simp [hnR_pos.ne']
      linarith
    exact ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hR_int : ∀ ij : Fin n × Fin n, IntegrableOn g (R ij) := fun ij ↦
    (hg.continuousOn.integrableOn_compact hB_cpt).mono_set (hR_sub_B ij)
  have hB_int : ∫ p in B, g p = ∑ ij : Fin n × Fin n, ∫ p in R ij, g p := by
    rw [setIntegral_point2D_Icc_eq_Ioc, ← hR_union]
    exact integral_biUnion_finset Finset.univ (fun ij _ ↦ hR_meas ij) hR_disj
      (fun ij _ ↦ hR_int ij)
  have hR_vol : ∀ ij : Fin n × Fin n, volume.real (R ij) = (b₁ - a₁) * (b₂ - a₂) / (n : ℝ) ^ 2 := by
    intro ij
    rw [measureReal_def, volume_point2D_Ioc_prod]
    have hdx : a₁ + ((ij.1 : ℝ) + 1) * (b₁ - a₁) / n - (a₁ + (ij.1 : ℝ) * (b₁ - a₁) / n) =
        (b₁ - a₁) / n := by ring
    have hdy : a₂ + ((ij.2 : ℝ) + 1) * (b₂ - a₂) / n - (a₂ + (ij.2 : ℝ) * (b₂ - a₂) / n) =
        (b₂ - a₂) / n := by ring
    rw [hdx, hdy, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
    ring
  have hR_vol_lt : ∀ ij : Fin n × Fin n, volume (R ij) < ⊤ := fun ij ↦ by
    rw [volume_point2D_Ioc_prod]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hsum_eq : (((b₁ - a₁) * (b₂ - a₂) / (n : ℂ) ^ 2) *
        ∑ i : Fin n, ∑ j : Fin n,
          g (point2D (a₁ + ((i : ℝ) + 1 / 2) * (b₁ - a₁) / n)
            (a₂ + ((j : ℝ) + 1 / 2) * (b₂ - a₂) / n))) =
      ∑ ij : Fin n × Fin n, ∫ _ in R ij, g (center ij) := by
    rw [← Fintype.sum_prod_type']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [setIntegral_const, Complex.real_smul, hR_vol ij]
    push_cast; ring
  have hcell_bound : ∀ ij : Fin n × Fin n,
      ‖(∫ _ in R ij, g (center ij)) - (∫ p in R ij, g p)‖ ≤
        ((b₁ - a₁) * (b₂ - a₂) / (n : ℝ) ^ 2) * (ε / (2 * (b₁ - a₁) * (b₂ - a₂))) := by
    intro ij
    have hconst_int : IntegrableOn (fun _ ↦ g (center ij)) (R ij) :=
      integrableOn_const (hR_vol_lt ij).ne
    rw [← integral_sub hconst_int (hR_int ij)]
    have hle : ‖∫ p in R ij, (g (center ij) - g p)‖ ≤
        (ε / (2 * (b₁ - a₁) * (b₂ - a₂))) * volume.real (R ij) := by
      refine norm_setIntegral_le_of_norm_le_const (hR_vol_lt ij) fun p hp ↦ ?_
      have hdist : dist (center ij) p < δ := by
        have hx_lo : a₁ + (ij.1 : ℝ) * (b₁ - a₁) / n < pointX p := hp.1.1
        have hx_hi : pointX p ≤ a₁ + ((ij.1 : ℝ) + 1) * (b₁ - a₁) / n := hp.1.2
        have hy_lo : a₂ + (ij.2 : ℝ) * (b₂ - a₂) / n < pointY p := hp.2.1
        have hy_hi : pointY p ≤ a₂ + ((ij.2 : ℝ) + 1) * (b₂ - a₂) / n := hp.2.2
        have hdx : |pointX (center ij) - pointX p| ≤ (b₁ - a₁) / n := by
          dsimp [center]; rw [abs_le]
          have hlo : a₁ + (ij.1 : ℝ) * (b₁ - a₁) / n =
              a₁ + ((ij.1 : ℝ) + 1 / 2) * (b₁ - a₁) / n - (b₁ - a₁) / (2 * n) := by ring
          have hhi : a₁ + ((ij.1 : ℝ) + 1) * (b₁ - a₁) / n =
              a₁ + ((ij.1 : ℝ) + 1 / 2) * (b₁ - a₁) / n + (b₁ - a₁) / (2 * n) := by ring
          have hhalf : (b₁ - a₁) / (2 * n) ≤ (b₁ - a₁) / n := by
            have : 0 ≤ (b₁ - a₁) / (2 * n) := by positivity
            linarith [show (b₁ - a₁) / n = 2 * ((b₁ - a₁) / (2 * n)) by ring]
          constructor <;> linarith
        have hdy : |pointY (center ij) - pointY p| ≤ (b₂ - a₂) / n := by
          dsimp [center]; rw [abs_le]
          have hlo : a₂ + (ij.2 : ℝ) * (b₂ - a₂) / n =
              a₂ + ((ij.2 : ℝ) + 1 / 2) * (b₂ - a₂) / n - (b₂ - a₂) / (2 * n) := by ring
          have hhi : a₂ + ((ij.2 : ℝ) + 1) * (b₂ - a₂) / n =
              a₂ + ((ij.2 : ℝ) + 1 / 2) * (b₂ - a₂) / n + (b₂ - a₂) / (2 * n) := by ring
          have hhalf : (b₂ - a₂) / (2 * n) ≤ (b₂ - a₂) / n := by
            have : 0 ≤ (b₂ - a₂) / (2 * n) := by positivity
            linarith [show (b₂ - a₂) / n = 2 * ((b₂ - a₂) / (2 * n)) by ring]
          constructor <;> linarith
        rw [dist_eq_norm]
        have hsq : ‖center ij - p‖ ^ 2 ≤ (M / n) ^ 2 := by
          rw [norm_sq_eq_pointX_sq_add_pointY_sq, pointX_sub, pointY_sub]
          have h1 : (pointX (center ij) - pointX p) ^ 2 ≤ ((b₁ - a₁) / n) ^ 2 := by
            rw [← sq_abs (pointX (center ij) - pointX p)]; gcongr
          have h2 : (pointY (center ij) - pointY p) ^ 2 ≤ ((b₂ - a₂) / n) ^ 2 := by
            rw [← sq_abs (pointY (center ij) - pointY p)]; gcongr
          have hMsq : M ^ 2 = (b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2 :=
            Real.sq_sqrt (by positivity)
          calc (pointX (center ij) - pointX p) ^ 2 + (pointY (center ij) - pointY p) ^ 2
              ≤ ((b₁ - a₁) / n) ^ 2 + ((b₂ - a₂) / n) ^ 2 := add_le_add h1 h2
            _ = ((b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2) / (n : ℝ) ^ 2 := by ring
            _ = (M / n) ^ 2 := by rw [← hMsq]; ring
        have hnorm_le : ‖center ij - p‖ ≤ M / n :=
          le_of_sq_le_sq hsq (by positivity)
        exact lt_of_le_of_lt hnorm_le hM_div
      rw [← dist_eq_norm]
      exact (hδ (center ij) (hcenter_mem ij) p (hR_sub_B ij hp) hdist).le
    rwa [hR_vol ij, mul_comm] at hle
  rw [dist_eq_norm, hsum_eq, hB_int, ← Finset.sum_sub_distrib]
  calc ‖∑ ij : Fin n × Fin n, ((∫ _ in R ij, g (center ij)) - ∫ p in R ij, g p)‖
      ≤ ∑ ij : Fin n × Fin n, ‖(∫ _ in R ij, g (center ij)) - ∫ p in R ij, g p‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ij : Fin n × Fin n,
          ((b₁ - a₁) * (b₂ - a₂) / (n : ℝ) ^ 2) * (ε / (2 * (b₁ - a₁) * (b₂ - a₂))) :=
        Finset.sum_le_sum fun ij _ ↦ hcell_bound ij
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp [hnR_pos.ne', harea_pos.ne']
    _ < ε := half_lt_self hε

/-- Specialization of `riemannSum_rect_tendsto_setIntegral` to `reflectorFourier B lam₁ lam₂`
on a bounded rectangle $B = [a_1, b_1] \times [a_2, b_2]$ (`main.tex:620`, Eq. (12)). -/
theorem riemannSum_rect_tendsto_reflectorFourier {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁)
    (hab₂ : a₂ < b₂) (lam₁ lam₂ : ℝ) :
    let B : Set Point2D := {p : Point2D | pointX p ∈ Set.Icc a₁ b₁ ∧ pointY p ∈ Set.Icc a₂ b₂}
    Filter.Tendsto (fun n : ℕ ↦
      (((volume.real B : ℂ) / (n : ℂ) ^ 2) *
        ∑ i : Fin n, ∑ j : Fin n,
          fourierPhase2D lam₁ lam₂
            (point2D (a₁ + ((i : ℝ) + 1 / 2) * (b₁ - a₁) / n)
              (a₂ + ((j : ℝ) + 1 / 2) * (b₂ - a₂) / n))))
      Filter.atTop (nhds (reflectorFourier B lam₁ lam₂)) := by
  intro B
  have hB_vol : volume.real B = (b₁ - a₁) * (b₂ - a₂) := by
    rw [measureReal_def, show B = {p : Point2D | pointX p ∈ Set.Icc a₁ b₁ ∧
        pointY p ∈ Set.Icc a₂ b₂} from rfl, volume_point2D_Icc_prod,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab₁.le),
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab₁.le) (sub_nonneg.mpr hab₂.le))]
  have hB_meas : MeasurableSet B := measurableSet_point2D_Icc_prod a₁ b₁ a₂ b₂
  rw [reflectorFourier_eq_setIntegral hB_meas]
  have ht := riemannSum_rect_tendsto_setIntegral hab₁ hab₂ (continuous_fourierPhase2D lam₁ lam₂)
  refine ht.congr fun n ↦ ?_
  rw [hB_vol]
  push_cast
  rfl

/-- $L^2$ convergence of the volume-scaled empirical Fourier estimator `scaledEmpiricalFourier`
for a sequence of identically distributed pairwise independent reflector samples (Lemma 6,
Eq. (15) and Appendix C). -/
theorem scaledEmpiricalFourier_L2_tendsto_zero {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (hV : volume.real M_s_R ≠ 0) (lam₁ lam₂ : ℝ) (X : ℕ → Ω → Point2D)
    (hX_meas : ∀ i : ℕ, Measurable (X i)) (h_law : ∀ i : ℕ, HasLaw (X i)
      (volume.withDensity (fun p ↦ ENNReal.ofReal (uniformReflectorPdf M_s_R p))) volume)
    (h_indep : Pairwise (fun i k ↦ IndepFun (X i) (X k) volume)) :
    Filter.Tendsto (fun N : ℕ ↦
      ∫ ω, ‖scaledEmpiricalFourier M_s_R lam₁ lam₂ (fun i : Fin N ↦ X i ω) -
        reflectorFourier M_s_R lam₁ lam₂‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have ht := scaledEmpiricalFourier_variance_tendsto_zero M_s_R lam₁ lam₂
  refine ht.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  have hN_ne : N ≠ 0 := by omega
  have hind : Pairwise (fun i k : Fin N ↦ IndepFun (X i) (X k) volume) :=
    fun i k hik ↦ h_indep (Fin.val_ne_of_ne hik)
  exact (scaledEmpiricalFourier_variance_integral hM hV hN_ne lam₁ lam₂
    (fun i : Fin N ↦ X i) (fun i ↦ hX_meas i) (fun i ↦ h_law i) hind).symm

/-- $L^2$ convergence of the unscaled empirical Fourier estimator `unscaledEmpiricalFourier`
for a sequence of identically distributed pairwise independent reflector samples (Appendix D,
Eqs. (57)–(63)). -/
theorem unscaledEmpiricalFourier_L2_tendsto_zero {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {M_s_R : Set Point2D} (hM : MeasurableSet M_s_R)
    (f_S : Point2D → ℝ) (hf_meas : Measurable f_S) (hf_nonneg : ∀ p ∈ M_s_R, 0 ≤ f_S p)
    (lam₁ lam₂ : ℝ) (X : ℕ → Ω → Point2D) (hX_meas : ∀ i : ℕ, Measurable (X i))
    (h_law : ∀ i : ℕ, HasLaw (X i)
      (volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity M_s_R f_S p))) volume)
    (h_indep : Pairwise (fun i k ↦ IndepFun (X i) (X k) volume)) :
    Filter.Tendsto (fun N : ℕ ↦
      ∫ ω, ‖unscaledEmpiricalFourier lam₁ lam₂ (fun i : Fin N ↦ X i ω) -
        weightedReflectorFourier M_s_R f_S lam₁ lam₂‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have ht := unscaledEmpiricalFourier_variance_tendsto_zero
    (‖weightedReflectorFourier M_s_R f_S lam₁ lam₂‖ ^ 2)
  refine ht.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  have hN_ne : N ≠ 0 := by omega
  have hind : Pairwise (fun i k : Fin N ↦ IndepFun (X i) (X k) volume) :=
    fun i k hik ↦ h_indep (Fin.val_ne_of_ne hik)
  exact (unscaledEmpiricalFourier_variance_integral hM f_S hf_meas hf_nonneg hN_ne lam₁ lam₂
    (fun i : Fin N ↦ X i) (fun i ↦ hX_meas i) (fun i ↦ h_law i) hind).symm

private theorem pi_eval_iid_properties (μ : Measure Point2D) [IsProbabilityMeasure μ]
    (N : ℕ) :
    let P : Measure (Fin N → Point2D) := Measure.pi (fun _ ↦ μ)
    IsProbabilityMeasure P ∧
      (∀ i : Fin N, Measurable (fun ω : Fin N → Point2D ↦ ω i)) ∧
      (∀ i : Fin N, HasLaw (fun ω : Fin N → Point2D ↦ ω i) μ P) ∧
      Pairwise (fun i k : Fin N ↦
        IndepFun (fun ω : Fin N → Point2D ↦ ω i) (fun ω : Fin N → Point2D ↦ ω k) P) := by
  intro P
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [show P = Measure.pi (fun _ : Fin N ↦ μ) from rfl, Measure.pi_univ]
    simp [measure_univ]
  have h_eval_meas : ∀ i : Fin N, Measurable (fun ω : Fin N → Point2D ↦ ω i) :=
    fun i ↦ measurable_pi_apply i
  have h_law : ∀ i : Fin N, HasLaw (fun ω : Fin N → Point2D ↦ ω i) μ P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).hasLaw
  have h_indep : Pairwise (fun i k : Fin N ↦
      IndepFun (fun ω : Fin N → Point2D ↦ ω i) (fun ω : Fin N → Point2D ↦ ω k) P) := by
    have hi : iIndepFun (fun (i : Fin N) (ω : Fin N → Point2D) ↦ ω i) P :=
      iIndepFun_pi (X := fun (_ : Fin N) (x : Point2D) ↦ x) (fun _ ↦ aemeasurable_id)
    exact fun i k hik ↦ hi.indepFun hik
  exact ⟨hP_prob, h_eval_meas, h_law, h_indep⟩

/-- Non-vacuity witness for the uniform empirical Fourier estimator: on the product probability
space `Fin N → Point2D` with coordinate measure `volume.restrict [0, 1]^2` (`N ≥ 1`), the
coordinate projections are measurable, pairwise independent, identically distributed with
uniform density `uniformReflectorPdf [0, 1]^2`, and satisfy both unbiasedness and the exact
variance identity. -/
theorem exists_iid_empiricalFourier_witness {N : ℕ} (hN : N ≠ 0) (lam₁ lam₂ : ℝ) :
    let S₀ : Set Point2D := {p | pointX p ∈ Set.Icc 0 1 ∧ pointY p ∈ Set.Icc 0 1}
    let μ₀ : Measure Point2D := volume.restrict S₀
    ∃ (_ : IsProbabilityMeasure μ₀),
      let P : Measure (Fin N → Point2D) := Measure.pi (fun _ ↦ μ₀)
      IsProbabilityMeasure P ∧
        (∀ i : Fin N, Measurable (fun ω : Fin N → Point2D ↦ ω i)) ∧
        (∀ i : Fin N, HasLaw (fun ω : Fin N → Point2D ↦ ω i)
          (volume.withDensity (fun p ↦ ENNReal.ofReal (uniformReflectorPdf S₀ p))) P) ∧
        Pairwise (fun i k : Fin N ↦
          IndepFun (fun ω : Fin N → Point2D ↦ ω i) (fun ω : Fin N → Point2D ↦ ω k) P) ∧
        (∫ ω : Fin N → Point2D, scaledEmpiricalFourier S₀ lam₁ lam₂ ω ∂P =
          reflectorFourier S₀ lam₁ lam₂) ∧
        (∫ ω : Fin N → Point2D,
            ‖scaledEmpiricalFourier S₀ lam₁ lam₂ ω - reflectorFourier S₀ lam₁ lam₂‖ ^ 2 ∂P =
          (volume.real S₀ ^ 2 - ‖reflectorFourier S₀ lam₁ lam₂‖ ^ 2) / (N : ℝ)) := by
  intro S₀ μ₀
  have hS₀_vol : volume S₀ = 1 := by simpa [S₀] using volume_point2D_Icc_prod 0 1 0 1
  have hS₀_meas : MeasurableSet S₀ := measurableSet_point2D_Icc_prod 0 1 0 1
  have hS₀_real : volume.real S₀ = 1 := by simp [measureReal_def, hS₀_vol]
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp [μ₀, Measure.restrict_apply' hS₀_meas, hS₀_vol]
  refine ⟨hμ₀_prob, ?_⟩
  intro P
  obtain ⟨hP_prob, h_eval_meas, h_law₀, h_indep⟩ := @pi_eval_iid_properties μ₀ hμ₀_prob N
  have h_dens : (volume.withDensity (fun p ↦ ENNReal.ofReal (uniformReflectorPdf S₀ p))) = μ₀ := by
    have h_eq : (fun p ↦ ENNReal.ofReal (uniformReflectorPdf S₀ p)) =
        S₀.indicator (fun _ ↦ (1 : ENNReal)) := by
      ext p; by_cases hp : p ∈ S₀ <;> simp [uniformReflectorPdf_def, hS₀_real, hp]
    rw [h_eq, withDensity_indicator hS₀_meas, withDensity_const, one_smul]
  have h_law : ∀ i : Fin N, HasLaw (fun ω : Fin N → Point2D ↦ ω i)
      (volume.withDensity (fun p ↦ ENNReal.ofReal (uniformReflectorPdf S₀ p))) P := fun i ↦ by
    rw [h_dens]; exact h_law₀ i
  have hV : volume.real S₀ ≠ 0 := by rw [hS₀_real]; exact one_ne_zero
  refine ⟨hP_prob, h_eval_meas, h_law, h_indep, ?_, ?_⟩
  · exact @scaledEmpiricalFourier_unbiased (Fin N → Point2D) ⟨P⟩ hP_prob S₀ hS₀_meas hV
      lam₁ lam₂ N hN (fun i ω ↦ ω i) h_eval_meas h_law
  · exact @scaledEmpiricalFourier_variance_integral (Fin N → Point2D) ⟨P⟩ hP_prob S₀ hS₀_meas hV
      N hN lam₁ lam₂ (fun i ω ↦ ω i) h_eval_meas h_law h_indep

/-- Joint non-vacuity witness for Appendix D (`unscaledEmpiricalFourier_unbiased`,
`unscaledEmpiricalFourier_variance_integral`, and `printedUnscaledFourierVariance_counterexample`):
on $S_1 = [0, 1/2] \times [0, 1]$ with non-unit weight $f_S \equiv 2$, we have
$\mathrm{Vol}(S_1) = 1/2 < 1$, $\mathcal{F}(M f_S)(0, 0) = 1$, the density-weighted measure
$\mu_1 = 2 \cdot \mathrm{volume.restrict}\;S_1$ is a probability measure, and on the product
probability space `Fin N → Point2D` ($N \ge 1$) the coordinate projections are i.i.d. with law
$\mu_1$ and satisfy unbiasedness, the exact variance identity, and the counterexample to printed
Eq. (63). -/
theorem exists_iid_unscaledEmpiricalFourier_witness {N : ℕ} (hN : N ≠ 0) (lam₁ lam₂ : ℝ) :
    let S₁ : Set Point2D := {p | pointX p ∈ Set.Icc 0 (1 / 2) ∧ pointY p ∈ Set.Icc 0 1}
    let f_S : Point2D → ℝ := fun _ ↦ 2
    let μ₁ : Measure Point2D :=
      volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity S₁ f_S p))
    ∃ (_ : IsProbabilityMeasure μ₁),
      let P : Measure (Fin N → Point2D) := Measure.pi (fun _ ↦ μ₁)
      MeasurableSet S₁ ∧
        Measurable f_S ∧
        (∀ p ∈ S₁, 0 ≤ f_S p) ∧
        μ₁ = (2 : ENNReal) • volume.restrict S₁ ∧
        volume.real S₁ = 1 / 2 ∧
        volume.real S₁ < 1 ∧
        weightedReflectorFourier S₁ f_S 0 0 = 1 ∧
        IsProbabilityMeasure P ∧
        (∀ i : Fin N, Measurable (fun ω : Fin N → Point2D ↦ ω i)) ∧
        (∀ i : Fin N, HasLaw (fun ω : Fin N → Point2D ↦ ω i) μ₁ P) ∧
        Pairwise (fun i k : Fin N ↦
          IndepFun (fun ω : Fin N → Point2D ↦ ω i) (fun ω : Fin N → Point2D ↦ ω k) P) ∧
        (∫ ω : Fin N → Point2D, unscaledEmpiricalFourier lam₁ lam₂ ω ∂P =
          weightedReflectorFourier S₁ f_S lam₁ lam₂) ∧
        (∫ ω : Fin N → Point2D,
            ‖unscaledEmpiricalFourier lam₁ lam₂ ω -
              weightedReflectorFourier S₁ f_S lam₁ lam₂‖ ^ 2 ∂P =
          (1 - ‖weightedReflectorFourier S₁ f_S lam₁ lam₂‖ ^ 2) / (N : ℝ)) ∧
        ((1 - ‖weightedReflectorFourier S₁ f_S 0 0‖ ^ 2) / (N : ℝ) = 0 ∧
          (volume.real S₁ - ‖weightedReflectorFourier S₁ f_S 0 0‖ ^ 2) / (N : ℝ) < 0) := by
  intro S₁ f_S μ₁
  have hS₁_meas : MeasurableSet S₁ := measurableSet_point2D_Icc_prod 0 (1 / 2) 0 1
  have hf_meas : Measurable f_S := measurable_const
  have hf_nonneg : ∀ p ∈ S₁, 0 ≤ f_S p := fun _ _ ↦ by norm_num [f_S]
  have hS₁_vol : volume S₁ = ENNReal.ofReal (1 / 2) := by
    simpa [S₁] using volume_point2D_Icc_prod 0 (1 / 2) 0 1
  have hS₁_real : volume.real S₁ = 1 / 2 := by
    rw [measureReal_def, hS₁_vol, ENNReal.toReal_ofReal (by norm_num)]
  have hS₁_lt : volume.real S₁ < 1 := by linarith
  have hμ₁_eq : μ₁ = (2 : ENNReal) • volume.restrict S₁ := by
    have h_eq : (fun p ↦ ENNReal.ofReal (weightedReflectorDensity S₁ f_S p)) =
        S₁.indicator (fun _ ↦ (2 : ENNReal)) := by
      ext p; by_cases hp : p ∈ S₁ <;> simp [f_S, hp]
    rw [show μ₁ = volume.withDensity (fun p ↦ ENNReal.ofReal (weightedReflectorDensity S₁ f_S p))
      from rfl, h_eq, withDensity_indicator hS₁_meas, withDensity_const]
  have hμ₁_prob : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    rw [hμ₁_eq, smul_apply, smul_eq_mul, Measure.restrict_apply' hS₁_meas,
      Set.univ_inter, hS₁_vol]
    have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hf00 : weightedReflectorFourier S₁ f_S 0 0 = 1 := by
    rw [weightedReflectorFourier_eq_setIntegral hS₁_meas]
    simp only [f_S, fourierPhase2D_zero, mul_one, Complex.ofReal_ofNat, setIntegral_const,
      hS₁_real, Complex.real_smul]
    norm_num
  refine ⟨hμ₁_prob, ?_⟩
  intro P
  obtain ⟨hP_prob, h_eval_meas, h_law, h_indep⟩ := @pi_eval_iid_properties μ₁ hμ₁_prob N
  refine ⟨hS₁_meas, hf_meas, hf_nonneg, hμ₁_eq, hS₁_real, hS₁_lt, hf00,
    hP_prob, h_eval_meas, h_law, h_indep, ?_, ?_, ?_⟩
  · exact @unscaledEmpiricalFourier_unbiased (Fin N → Point2D) ⟨P⟩ hP_prob S₁ hS₁_meas f_S
      hf_meas hf_nonneg lam₁ lam₂ N hN (fun i ω ↦ ω i) h_eval_meas h_law
  · exact @unscaledEmpiricalFourier_variance_integral (Fin N → Point2D) ⟨P⟩ hP_prob S₁ hS₁_meas
      f_S hf_meas hf_nonneg N hN lam₁ lam₂ (fun i ω ↦ ω i) h_eval_meas h_law h_indep
  · exact printedUnscaledFourierVariance_counterexample hS₁_lt hf00 (Nat.pos_of_ne_zero hN)

end Papers.arxiv_2406_00563
