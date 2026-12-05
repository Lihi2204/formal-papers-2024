module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Changxiao Nigel Shen, Antoine Cerfon,
Sriramkrishnan Muralikrishnan, "A particle-in-Fourier method with semi-discrete energy
conservation for non-periodic boundary conditions", arXiv:2403.13911 (v3),
https://arxiv.org/abs/2403.13911. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2403_13911.DirichletPotential
public import Papers.arxiv_2403_13911.ShapeFunctions
public import Papers.arxiv_2403_13911.VlasovPoisson

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# FSPIF Physical-Space Convolutions, Boris Magnetized Pusher, and B-Spline Dirichlet Coupling

This module formalizes the physical-space mollified potential and electric-field convolution
identities, the upscaled spectral free-space particle-in-Fourier (FSPIF) pipeline, the 3D Boris
magnetized particle pusher, and the instantiation of the harmonic mean-value Dirichlet boundary
reduction on rescaled 2D radially symmetric B-splines from `arXiv:2403.13911v3`.

## Main declarations

* **Physical-space convolution and mollified field identities**:
  `particleChargeDensity_eq_sum_sub`, `sum_sub_eq_particleChargeDensity`,
  `convolution_particleChargeDensity_eq_sum`, `convolution_self_assoc_of_locallyIntegrable`,
  `mollified_potential_eq_sum_conv_conv`, `mollified_potential_eq_sum_conv_self`,
  `mollified_potential_eq_integral_sum_self`, `vicoGreen3D_mollified_potential_eq`,
  `fderiv_vicoGreen3D_mollified_potential_eq_on_interior`,
  `fderiv_vicoGreen3D_mollified_potential_eq_of_mem_unitBox`, `vicoGreen2D_mollified_potential_eq`,
  `fderiv_vicoGreen2D_mollified_potential_eq_on_interior`,
  `fderiv_vicoGreen2D_mollified_potential_eq_of_mem_unitBox`,
  `differentiable_convolution_of_contDiff_one_left`, `neg_fderiv_convolution_eq_integral`,
  `neg_fderiv_mollified_potential_eq_sum`.
* **FSPIF upscaled wavevectors and NUFFT spectral acceleration modes**:
  `upscaledWavevector`, `pifPotentialMode_eq_nufftType1`, `fspifAccelMode`,
  `nufftType2_fspifAccelMode_eq_pifElecAccelComplex`,
  `nufftType2_fspifAccelMode_add_lorentzCross_eq`.
* **Three-dimensional Boris magnetized particle pusher**:
  `borisMagVec`, `borisMagRotate`, `borisVelStep`, `borisAccelVelStep`,
  `borisAccelVelStep_eq_borisVelStep`, `borisMagRotate_sub_lorentzCross`,
  `borisMagRotate_sub_self_eq_midpoint`, `norm_borisMagRotate`, `borisMagRotate_add`,
  `borisMagRotate_smul`, `borisMagRotateLinearIsometry`, `borisMagRotate_neg_dt_comp`,
  `borisMagRotate_self`, `inner_borisMagRotate_field`, `borisAccelVelStep_zero_field`,
  `borisVelStep_zero_field`, `pifKineticEnergy_borisMagRotate`,
  `pifKineticEnergy_iterate_borisMagRotate`, `pifKineticEnergy_iterate_borisVelStep_zero_elec`.
* **Rescaled 2D radial B-splines and Dirichlet boundary value instantiation**:
  `rescaledRadialBSpline2D`, `rescaledRadialBSpline2D_nonneg`,
  `rescaledRadialBSpline2D_eq_of_norm_eq`, `continuous_rescaledRadialBSpline2D`,
  `support_rescaledRadialBSpline2D_subset_ball`,
  `tsupport_rescaledRadialBSpline2D_subset_closedBall`,
  `tsupport_rescaledRadialBSpline2D_subset_ball`, `integrable_rescaledRadialBSpline2D`,
  `integral_rescaledRadialBSpline2D`, `isRadialNormalizedShape_rescaledRadialBSpline2D`,
  `tsupport_secondOrderRadialBSpline2D_subset_ball`,
  `isRadialNormalizedShape_secondOrderRadialBSpline2D`,
  `mollified_dirichlet_problem_secondOrderRadialBSpline2D`,
  `harmonic_electrostatic_energy_secondOrderRadialBSpline2D`.

## Source correspondence

* `arXiv:2403.13911v3`, §3.1 (`\label{eq:density_convol}` Eq. (21), `\label{eq:potential_convol}`
  Eq. (22), Eqs. (23)–(28), Eq. (31)): physical-space charge, potential, and mollified force
  convolutions and exact 3D/2D Newtonian agreement on `unitBox d`.
* `arXiv:2403.13911v3`, §3.4 (Algorithm Steps 3–5, Eqs. (56)–(59)): upscaled
  wavevectors `upscaledWavevector`, `pifPotentialMode_eq_nufftType1`, `fspifAccelMode`, and Type-2
  NUFFT acceleration synthesis.
* `arXiv:2403.13911v3`, §3.4 (Step 6), §3.5.1, and §4.2: 3D Boris
  magnetized particle pusher, Cayley implicit-midpoint and isometric rotation identities, axial
  invariance, unmagnetized Leapfrog reduction, and multi-step `E = 0` kinetic energy conservation.
* `arXiv:2403.13911v3`, §3.3 (`\label{abc}`), §4.2, §4.4, and
  Appendix A (`\label{rssf}`, Eqs. (117)–(118)): rescaled 2D radial B-splines and instantiation of
  the unit-disk mollified Dirichlet problem and harmonic electrostatic energy at `R = 1 / Nm`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Convolution ContDiff Real RealInnerProductSpace Topology

namespace Papers.arxiv_2403_13911

/-! ### 1. Physical-Space Convolution and Mollified Field Identities -/

/-- For an even shape function `S` on `ℝ^d`, `particleChargeDensity q S X x` equals
`∑ j, q * S (x - X j)`. -/
theorem particleChargeDensity_eq_sum_sub {d Np : ℕ} (q : ℝ) {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hEven : Function.Even S) (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    particleChargeDensity q S X x = ∑ j : Fin Np, q * S (x - X j) := by
  rw [particleChargeDensity_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show X j - x = -(x - X j) by abel, hEven (x - X j)]

/-- Functional form of the even-shape charge-spreading identity: when `S` is even,
`x ↦ ∑ j, q * S (x - X j)` coincides with `particleChargeDensity q S X`. -/
theorem sum_sub_eq_particleChargeDensity {d Np : ℕ} (q : ℝ) {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hEven : Function.Even S) (X : Fin Np → EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ ∑ j : Fin Np, q * S (x - X j)) = particleChargeDensity q S X :=
  funext fun x ↦ (particleChargeDensity_eq_sum_sub q hEven X x).symm

private lemma convolution_sum_shifts_eq_sum {d Np : ℕ} (q : ℝ) {F S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : LocallyIntegrable F volume) (hS_cont : Continuous S) (hS_cs : HasCompactSupport S)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ((fun y ↦ ∑ j : Fin Np, q * F (y - X j)) ⋆ S) x = ∑ j : Fin Np, q * (F ⋆ S) (x - X j) := by
  rw [convolution_eq_swap]
  have hterm_int : ∀ j : Fin Np, Integrable (fun t ↦ q * (F (x - X j - t) * S t)) volume :=
    fun j ↦ (by simpa only [sub_sub_self, lsmul_apply, smul_eq_mul] using
      ((hS_cs.convolutionExists_right (lsmul ℝ ℝ) hF hS_cont (x - X j)).integrable.comp_sub_left
        (x - X j)) : Integrable (fun t ↦ F (x - X j - t) * S t) volume).const_mul q
  have hfun : (fun t : EuclideanSpace ℝ (Fin d) ↦
        (lsmul ℝ ℝ) (∑ j : Fin Np, q * F (x - t - X j)) (S t)) =
      fun t ↦ ∑ j : Fin Np, q * (F (x - X j - t) * S t) := by
    ext t; simp only [lsmul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show x - t - X j = x - X j - t by abel, mul_assoc]
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, convolution_eq_swap]; rfl

/-- **Potential convolution identity**: convolving a locally integrable kernel `K` on `ℝ^d`
against `particleChargeDensity q S X` for continuous, compactly supported, even `S` yields
`∑ j, q * (K ⋆ S) (x - X j)`. -/
theorem convolution_particleChargeDensity_eq_sum {d Np : ℕ} (q : ℝ)
    {K S : EuclideanSpace ℝ (Fin d) → ℝ} (hK : LocallyIntegrable K volume)
    (hS_cont : Continuous S) (hS_cs : HasCompactSupport S) (hEven : Function.Even S)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (K ⋆ particleChargeDensity q S X) x = ∑ j : Fin Np, q * (K ⋆ S) (x - X j) := by
  rw [convolution_def]
  have hterm_int : ∀ j : Fin Np, Integrable (fun y ↦ q * (K y * S (x - X j - y))) volume :=
    fun j ↦ (by simpa only [lsmul_apply, smul_eq_mul] using
      (hS_cs.convolutionExists_right (lsmul ℝ ℝ) hK hS_cont (x - X j)).integrable :
        Integrable (fun y ↦ K y * S (x - X j - y)) volume).const_mul q
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (lsmul ℝ ℝ) (K y) (particleChargeDensity q S X (x - y))) =
      fun y ↦ ∑ j : Fin Np, q * (K y * S (x - X j - y)) := by
    ext y
    rw [lsmul_apply, smul_eq_mul, particleChargeDensity_eq_sum_sub q hEven X (x - y),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show x - y - X j = x - X j - y by abel]; ring
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, convolution_def]; rfl

/-- **Non-negativity of the `vicoGreen3D` potential convolution**:
for `L = 2 > √3`, `q = 1`, a single particle at the origin, and a smooth radial bump shape
function `S` supported inside `unitBox 3`, `((vicoGreen3D 2) ⋆ particleChargeDensity 1 S X) 0` is
strictly positive and therefore unequal to `-∑ j, 1 * ((vicoGreen3D 2) ⋆ S) (0 - X j)`. -/
theorem convolution_particleChargeDensity_ne_neg_sum_vicoGreen3D :
    ∃ (S : EuclideanSpace ℝ (Fin 3) → ℝ) (X : Fin 1 → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ S ∧ HasCompactSupport S ∧ Function.Even S ∧ (∀ j, X j ∈ unitBox 3) ∧
        ((vicoGreen3D 2) ⋆ particleChargeDensity 1 S X) 0 ≠
          -∑ j : Fin 1, (1 : ℝ) * ((vicoGreen3D 2) ⋆ S) (0 - X j) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let S : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ χ x
  let X : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  have hS_even : Function.Even S := fun y ↦ χ.neg y
  have hKL : LocallyIntegrable (vicoGreen3D 2) volume :=
    (by simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp (integrable_vicoGreen3D zero_lt_two) :
        Integrable (vicoGreen3D 2) volume).locallyIntegrable
  have hconv0 :
      ((vicoGreen3D 2) ⋆ S) 0 = ∫ y : EuclideanSpace ℝ (Fin 3), vicoGreen3D 2 y * S (-y) := by
    rw [convolution_def]; simp only [lsmul_apply, smul_eq_mul, zero_sub]
  have hint_pos : 0 < ((vicoGreen3D 2) ⋆ S) 0 := by
    rw [hconv0]
    have hnn : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ≤ fun y ↦ vicoGreen3D 2 y * S (-y) :=
      fun y ↦ mul_nonneg (vicoGreen3D_nonneg 2 y) χ.nonneg
    have hint :
        Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ vicoGreen3D 2 y * S (-y)) volume := by
      simpa only [zero_sub, lsmul_apply, smul_eq_mul] using
        (χ.hasCompactSupport.convolutionExists_right (lsmul ℝ ℝ) hKL χ.continuous 0).integrable
    rw [integral_pos_iff_support_of_nonneg hnn hint]
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 16, 0, 0]
    have hc_norm : ‖c‖ = 1 / 16 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num [c]
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have hsub : Metric.ball c (1 / 32) ⊆
        Function.support (fun y : EuclideanSpace ℝ (Fin 3) ↦ vicoGreen3D 2 y * S (-y)) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy_lo : 1 / 32 ≤ ‖y‖ := by
        have htri : ‖c‖ ≤ ‖y‖ + ‖c - y‖ := by
          simpa only [add_sub_cancel] using norm_add_le y (c - y)
        rw [norm_sub_rev] at htri; linarith
      have hy_hi : ‖y‖ ≤ 3 / 32 := by
        have htri : ‖y‖ ≤ ‖y - c‖ + ‖c‖ := by
          simpa only [sub_add_cancel] using norm_add_le (y - c) c
        linarith
      have hK_pos : 0 < vicoGreen3D 2 y := by
        rw [vicoGreen3D_def, unitRect_div_two_mul_of_lt (by linarith) (by linarith)]
        have : 0 < 4 * Real.pi * ‖y‖ := by positivity
        positivity
      have hS_one : S (-y) = 1 :=
        χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by
          rw [norm_neg]; dsimp only [χ]; linarith))
      rw [Function.mem_support, hS_one, mul_one]; exact hK_pos.ne'
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume c (by norm_num)) (measure_mono hsub)
  refine ⟨S, X, χ.contDiff, χ.hasCompactSupport, hS_even, fun _ ↦ zero_mem_unitBox 3, ?_⟩
  rw [convolution_particleChargeDensity_eq_sum 1 hKL χ.continuous χ.hasCompactSupport hS_even X 0]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, sub_zero, X]
  linarith

private lemma hasCompactSupport_convolution_self {d : ℕ} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_cs : HasCompactSupport S) : HasCompactSupport (S ⋆ S) :=
  HasCompactSupport.of_support_subset_isCompact (hS_cs.isCompact.add hS_cs.isCompact)
    ((support_convolution_subset (lsmul ℝ ℝ)).trans
      (Set.add_subset_add (subset_tsupport S) (subset_tsupport S)))

/-- **Pointwise associativity of double shape-mollification**: for any locally integrable kernel
`K` on `ℝ^d` and continuous compactly supported shape function `S`, `(K ⋆ S) ⋆ S = K ⋆ (S ⋆ S)`. -/
theorem convolution_self_assoc_of_locallyIntegrable {d : ℕ} {K S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : LocallyIntegrable K volume) (hS_cont : Continuous S) (hS_cs : HasCompactSupport S) :
    (K ⋆ S) ⋆ S = K ⋆ (S ⋆ S) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖S y‖
  let G₂ : EuclideanSpace ℝ (Fin d) → ℝ := g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g
  have hG₂_cont : Continuous G₂ :=
    hS_cs.norm.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hS_cont.norm.locallyIntegrable hS_cont.norm
  have hG₂_cs : HasCompactSupport G₂ :=
    HasCompactSupport.of_support_subset_isCompact (hS_cs.norm.isCompact.add hS_cs.norm.isCompact)
      ((support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans
        (Set.add_subset_add (subset_tsupport g) (subset_tsupport g)))
  ext x₀
  exact convolution_assoc (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
    (fun a b c ↦ mul_smul a b c)
    hK.aestronglyMeasurable hS_cont.aestronglyMeasurable hS_cont.aestronglyMeasurable
    (Eventually.of_forall (hS_cs.convolutionExists_right (lsmul ℝ ℝ) hK hS_cont))
    (Eventually.of_forall (hS_cs.norm.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      hS_cont.norm.locallyIntegrable hS_cont.norm))
    (hG₂_cs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) (fun x ↦ (hK x).norm) hG₂_cont x₀)

/-- **Mollified potential particle-sum expansion (`((K ⋆ S) ⋆ S)` form)**: for locally integrable
`K` and continuous, compactly supported, even `S`, `((K ⋆ particleChargeDensity q S X) ⋆ S) x`
equals `∑ j, q * ((K ⋆ S) ⋆ S) (x - X j)`. -/
theorem mollified_potential_eq_sum_conv_conv {d Np : ℕ} (q : ℝ)
    {K S : EuclideanSpace ℝ (Fin d) → ℝ} (hK : LocallyIntegrable K volume)
    (hS_cont : Continuous S) (hS_cs : HasCompactSupport S) (hEven : Function.Even S)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ((K ⋆ particleChargeDensity q S X) ⋆ S) x = ∑ j : Fin Np, q * ((K ⋆ S) ⋆ S) (x - X j) := by
  have hKS_cont : Continuous (K ⋆ S) := hS_cs.continuous_convolution_right (lsmul ℝ ℝ) hK hS_cont
  rw [funext (convolution_particleChargeDensity_eq_sum q hK hS_cont hS_cs hEven X)]
  exact convolution_sum_shifts_eq_sum q hKS_cont.locallyIntegrable hS_cont hS_cs X x

/-- **Mollified potential particle-sum expansion (`K ⋆ (S ⋆ S)` form)**: for locally integrable `K`
and continuous, compactly supported, even `S`, `((K ⋆ particleChargeDensity q S X) ⋆ S) x` equals
`∑ j, q * (K ⋆ (S ⋆ S)) (x - X j)`. -/
theorem mollified_potential_eq_sum_conv_self {d Np : ℕ} (q : ℝ)
    {K S : EuclideanSpace ℝ (Fin d) → ℝ} (hK : LocallyIntegrable K volume)
    (hS_cont : Continuous S) (hS_cs : HasCompactSupport S) (hEven : Function.Even S)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ((K ⋆ particleChargeDensity q S X) ⋆ S) x = ∑ j : Fin Np, q * (K ⋆ (S ⋆ S)) (x - X j) := by
  rw [mollified_potential_eq_sum_conv_conv q hK hS_cont hS_cs hEven X x,
    convolution_self_assoc_of_locallyIntegrable hK hS_cont hS_cs]

/-- **Mollified potential integral bridge**: for locally integrable `K` and continuous, compactly
supported, even `S`, `((K ⋆ particleChargeDensity q S X) ⋆ S) x` equals the integral of `K (x - y)`
against `∑ j, q * (S ⋆ S) (y - X j)`. -/
theorem mollified_potential_eq_integral_sum_self {d Np : ℕ} (q : ℝ)
    {K S : EuclideanSpace ℝ (Fin d) → ℝ} (hK : LocallyIntegrable K volume)
    (hS_cont : Continuous S) (hS_cs : HasCompactSupport S) (hEven : Function.Even S)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ((K ⋆ particleChargeDensity q S X) ⋆ S) x =
      ∫ y, K (x - y) * (∑ j : Fin Np, q * (S ⋆ S) (y - X j)) := by
  rw [mollified_potential_eq_sum_conv_self q hK hS_cont hS_cs hEven X x]
  have hSS_cont : Continuous (S ⋆ S) :=
    hS_cs.continuous_convolution_right (lsmul ℝ ℝ) hS_cont.locallyIntegrable hS_cont
  have hSS_cs : HasCompactSupport (S ⋆ S) := hasCompactSupport_convolution_self hS_cs
  have hterm_int : ∀ j : Fin Np,
      Integrable (fun y ↦ q * (K (x - y) * (S ⋆ S) (y - X j))) volume := fun j ↦ by
    have hex := (hSS_cs.convolutionExists_right (lsmul ℝ ℝ) hK hSS_cont (x - X j)).integrable
    exact ((hex.comp_sub_left x).congr (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_apply, lsmul_apply, smul_eq_mul]
      rw [show x - X j - (x - y) = y - X j by abel])).const_mul q
  have hterm_eq : ∀ j : Fin Np,
      q * (K ⋆ (S ⋆ S)) (x - X j) = ∫ y, q * (K (x - y) * (S ⋆ S) (y - X j)) := fun j ↦ by
    rw [integral_const_mul, convolution_lsmul_swap]; congr 1
    rw [← integral_sub_right_eq_self (fun u ↦ K (x - X j - u) • (S ⋆ S) u) (X j)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [smul_eq_mul]; rw [show x - X j - (y - X j) = x - y by abel])
  simp_rw [hterm_eq, ← integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mollified_potential_fun_eq_of_support_ball {d Np : ℕ} {R : ℝ} (q : ℝ)
    {K S : EuclideanSpace ℝ (Fin d) → ℝ} (hK : LocallyIntegrable K volume) (hS_reg : ContDiff ℝ 1 S)
    (hEven : Function.Even S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) :
    (K ⋆ particleChargeDensity q S X) ⋆ S =
      fun z ↦ ∫ y, K (z - y) * (∑ j, q * (S ⋆ S) (y - X j)) :=
  funext (mollified_potential_eq_integral_sum_self q hK hS_reg.continuous
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (hS_supp.trans Metric.ball_subset_closedBall)) hEven X)

private lemma vicoGreen3D_mollified_pair_eq {Np : ℕ} {R L : ℝ} (q : ℝ) (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS_reg : ContDiff ℝ 1 S) (hEven : Function.Even S)
    (hS_supp : Function.support S ⊆ Metric.ball 0 R) (X : Fin Np → EuclideanSpace ℝ (Fin 3)) :
    (vicoGreen3D L ⋆ particleChargeDensity q S X) ⋆ S =
        (fun z ↦ ∫ y, vicoGreen3D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) ∧
      (TauCeti.newtonianKernel 3 ⋆ particleChargeDensity q S X) ⋆ S =
        (fun z ↦ ∫ y, TauCeti.newtonianKernel 3 (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) := by
  have hKL : LocallyIntegrable (vicoGreen3D L) volume :=
    (by simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp (integrable_vicoGreen3D hL) :
        Integrable (vicoGreen3D L) volume).locallyIntegrable
  exact ⟨mollified_potential_fun_eq_of_support_ball q hKL hS_reg hEven hS_supp X,
    mollified_potential_fun_eq_of_support_ball q (TauCeti.locallyIntegrable_newtonianKernel 3)
      hS_reg hEven hS_supp X⟩

private lemma vicoGreen2D_mollified_pair_eq {Np : ℕ} {R L : ℝ} (q : ℝ) (hL : 0 < L)
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} (hS_reg : ContDiff ℝ 1 S) (hEven : Function.Even S)
    (hS_supp : Function.support S ⊆ Metric.ball 0 R) (X : Fin Np → EuclideanSpace ℝ (Fin 2)) :
    (vicoGreen2D L ⋆ particleChargeDensity q S X) ⋆ S =
        (fun z ↦ ∫ y, vicoGreen2D L (z - y) * (∑ j, q * (S ⋆ S) (y - X j))) ∧
      ((fun r ↦ TauCeti.planarNewtonianKernel (planarIsometry r)) ⋆
          particleChargeDensity q S X) ⋆ S =
        (fun z ↦ ∫ y, TauCeti.planarNewtonianKernel (planarIsometry (z - y)) *
          (∑ j, q * (S ⋆ S) (y - X j))) := by
  have hKL : LocallyIntegrable (vicoGreen2D L) volume :=
    (by simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp (integrable_vicoGreen2D hL) :
        Integrable (vicoGreen2D L) volume).locallyIntegrable
  have hKf : LocallyIntegrable
      (fun r : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.planarNewtonianKernel (planarIsometry r))
      volume :=
    (locallyIntegrable_map_homeomorph planarIsometry.toHomeomorph).mp
      (by simpa only [LinearIsometryEquiv.coe_toHomeomorph,
        planarIsometry.measurePreserving.map_eq] using
        TauCeti.locallyIntegrable_planarNewtonianKernel)
  exact ⟨mollified_potential_fun_eq_of_support_ball q hKL hS_reg hEven hS_supp X,
    mollified_potential_fun_eq_of_support_ball q hKf hS_reg hEven hS_supp X⟩

/-- **3D FSPIF mollified potential invariance**: when `0 < R`, `√3 + 2 * R ≤ L`, `S` is `C¹`, even,
and supported in `Metric.ball 0 R`, and all particles lie in `unitBox 3`, the truncated mollified
potential `(vicoGreen3D L ⋆ particleChargeDensity q S X) ⋆ S` agrees on `unitBox 3` with the
free-space Newtonian mollified potential. -/
theorem vicoGreen3D_mollified_potential_eq {Np : ℕ} {R L : ℝ} (q : ℝ) (hR : 0 < R)
    (hL : Real.sqrt 3 + 2 * R ≤ L) {S : EuclideanSpace ℝ (Fin 3) → ℝ} (hS_reg : ContDiff ℝ 1 S)
    (hEven : Function.Even S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin 3)} (hX : ∀ j, X j ∈ unitBox 3)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ unitBox 3) :
    ((vicoGreen3D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ =
      ((TauCeti.newtonianKernel 3 ⋆ particleChargeDensity q S X) ⋆ S) x₀ := by
  obtain ⟨h1, h2⟩ := vicoGreen3D_mollified_pair_eq q (by linarith [Real.sqrt_nonneg 3])
    hS_reg hEven hS_supp X
  rw [h1, h2]
  exact (integral_vicoGreen3D_mollified_eq_newtonianKernel q hR hL hS_reg hS_supp hX hx₀).2.2

/-- **3D FSPIF mollified electric-field invariance on `interior (unitBox 3)`**: under `0 < R` and
`√3 + 2 * R ≤ L`, the truncated and free-space Newtonian mollified potentials are differentiable
with identical Fréchet derivatives at every `x₀ ∈ interior (unitBox 3)`. -/
theorem fderiv_vicoGreen3D_mollified_potential_eq_on_interior {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 3 + 2 * R ≤ L) {S : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hEven : Function.Even S)
    (hS_supp : Function.support S ⊆ Metric.ball 0 R) {X : Fin Np → EuclideanSpace ℝ (Fin 3)}
    (hX : ∀ j, X j ∈ unitBox 3) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ interior (unitBox 3)) :
    DifferentiableAt ℝ ((vicoGreen3D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ ∧
      DifferentiableAt ℝ ((TauCeti.newtonianKernel 3 ⋆ particleChargeDensity q S X) ⋆ S) x₀ ∧
      fderiv ℝ ((vicoGreen3D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ =
        fderiv ℝ ((TauCeti.newtonianKernel 3 ⋆ particleChargeDensity q S X) ⋆ S) x₀ := by
  obtain ⟨h1, h2⟩ := vicoGreen3D_mollified_pair_eq q (by linarith [Real.sqrt_nonneg 3])
    hS_reg hEven hS_supp X
  rw [h1, h2]; exact fderiv_vicoGreen3D_mollified_eq_on_interior q hR hL hS_reg hS_supp hX hx₀

/-- **3D FSPIF mollified electric-field invariance on `unitBox 3` under strict padding**: when
`0 < R` and `√3 + 2 * R < L`, the truncated and free-space Newtonian mollified potentials are
differentiable with identical Fréchet derivatives at every `x₀ ∈ unitBox 3`. -/
theorem fderiv_vicoGreen3D_mollified_potential_eq_of_mem_unitBox {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 3 + 2 * R < L) {S : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hEven : Function.Even S)
    (hS_supp : Function.support S ⊆ Metric.ball 0 R) {X : Fin Np → EuclideanSpace ℝ (Fin 3)}
    (hX : ∀ j, X j ∈ unitBox 3) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ unitBox 3) :
    DifferentiableAt ℝ ((vicoGreen3D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ ∧
      DifferentiableAt ℝ ((TauCeti.newtonianKernel 3 ⋆ particleChargeDensity q S X) ⋆ S) x₀ ∧
      fderiv ℝ ((vicoGreen3D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ =
        fderiv ℝ ((TauCeti.newtonianKernel 3 ⋆ particleChargeDensity q S X) ⋆ S) x₀ := by
  obtain ⟨h1, h2⟩ := vicoGreen3D_mollified_pair_eq q (by linarith [Real.sqrt_nonneg 3])
    hS_reg hEven hS_supp X
  rw [h1, h2]; exact fderiv_vicoGreen3D_mollified_eq_of_mem_unitBox q hR hL hS_reg hS_supp hX hx₀

/-- **2D FSPIF mollified potential invariance**: when `0 < R`, `√2 + 2 * R ≤ L`, `S` is `C¹`, even,
and supported in `Metric.ball 0 R`, and all particles lie in `unitBox 2`, the truncated mollified
potential `(vicoGreen2D L ⋆ particleChargeDensity q S X) ⋆ S` agrees on `unitBox 2` with the
planar Newtonian mollified potential. -/
theorem vicoGreen2D_mollified_potential_eq {Np : ℕ} {R L : ℝ} (q : ℝ) (hR : 0 < R)
    (hL : Real.sqrt 2 + 2 * R ≤ L) {S : EuclideanSpace ℝ (Fin 2) → ℝ} (hS_reg : ContDiff ℝ 1 S)
    (hEven : Function.Even S) (hS_supp : Function.support S ⊆ Metric.ball 0 R)
    {X : Fin Np → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ∈ unitBox 2)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ unitBox 2) :
    ((vicoGreen2D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ =
      (((fun r ↦ TauCeti.planarNewtonianKernel (planarIsometry r)) ⋆
        particleChargeDensity q S X) ⋆ S) x₀ := by
  obtain ⟨h1, h2⟩ := vicoGreen2D_mollified_pair_eq q (by linarith [Real.sqrt_nonneg 2])
    hS_reg hEven hS_supp X
  rw [h1, h2]
  exact (integral_vicoGreen2D_mollified_eq_planarNewtonianKernel q hR hL hS_reg hS_supp hX hx₀).2.2

/-- **2D FSPIF mollified electric-field invariance on `interior (unitBox 2)`**: under `0 < R` and
`√2 + 2 * R ≤ L`, the truncated and planar Newtonian mollified potentials are differentiable with
identical Fréchet derivatives at every `x₀ ∈ interior (unitBox 2)`. -/
theorem fderiv_vicoGreen2D_mollified_potential_eq_on_interior {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 2 + 2 * R ≤ L) {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hEven : Function.Even S)
    (hS_supp : Function.support S ⊆ Metric.ball 0 R) {X : Fin Np → EuclideanSpace ℝ (Fin 2)}
    (hX : ∀ j, X j ∈ unitBox 2) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ interior (unitBox 2)) :
    DifferentiableAt ℝ ((vicoGreen2D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ ∧
      DifferentiableAt ℝ (((fun r ↦ TauCeti.planarNewtonianKernel (planarIsometry r)) ⋆
        particleChargeDensity q S X) ⋆ S) x₀ ∧
      fderiv ℝ ((vicoGreen2D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ =
        fderiv ℝ (((fun r ↦ TauCeti.planarNewtonianKernel (planarIsometry r)) ⋆
          particleChargeDensity q S X) ⋆ S) x₀ := by
  obtain ⟨h1, h2⟩ := vicoGreen2D_mollified_pair_eq q (by linarith [Real.sqrt_nonneg 2])
    hS_reg hEven hS_supp X
  rw [h1, h2]; exact fderiv_vicoGreen2D_mollified_eq_on_interior q hR hL hS_reg hS_supp hX hx₀

/-- **2D FSPIF mollified electric-field invariance on `unitBox 2` under strict padding**: when
`0 < R` and `√2 + 2 * R < L`, the truncated and planar Newtonian mollified potentials are
differentiable with identical Fréchet derivatives at every `x₀ ∈ unitBox 2`. -/
theorem fderiv_vicoGreen2D_mollified_potential_eq_of_mem_unitBox {Np : ℕ} {R L : ℝ} (q : ℝ)
    (hR : 0 < R) (hL : Real.sqrt 2 + 2 * R < L) {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS_reg : ContDiff ℝ 1 S) (hEven : Function.Even S)
    (hS_supp : Function.support S ⊆ Metric.ball 0 R) {X : Fin Np → EuclideanSpace ℝ (Fin 2)}
    (hX : ∀ j, X j ∈ unitBox 2) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ unitBox 2) :
    DifferentiableAt ℝ ((vicoGreen2D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ ∧
      DifferentiableAt ℝ (((fun r ↦ TauCeti.planarNewtonianKernel (planarIsometry r)) ⋆
        particleChargeDensity q S X) ⋆ S) x₀ ∧
      fderiv ℝ ((vicoGreen2D L ⋆ particleChargeDensity q S X) ⋆ S) x₀ =
        fderiv ℝ (((fun r ↦ TauCeti.planarNewtonianKernel (planarIsometry r)) ⋆
          particleChargeDensity q S X) ⋆ S) x₀ := by
  obtain ⟨h1, h2⟩ := vicoGreen2D_mollified_pair_eq q (by linarith [Real.sqrt_nonneg 2])
    hS_reg hEven hS_supp X
  rw [h1, h2]; exact fderiv_vicoGreen2D_mollified_eq_of_mem_unitBox q hR hL hS_reg hS_supp hX hx₀

private lemma exists_bump_cutoff_convolution_eq_nhds {d : ℕ} {φ S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hS_cs : HasCompactSupport S) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ φc : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φc ∧ HasCompactSupport φc ∧
      (∀ t, S t ≠ 0 → φc =ᶠ[𝓝 (x - t)] φ) ∧ (φ ⋆ S) =ᶠ[𝓝 x] (S ⋆ φc) := by
  obtain ⟨R₀, hR₀_sub⟩ := hS_cs.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hsupp_R : ∀ t, S t ≠ 0 → ‖t‖ ≤ R := fun t ht ↦
    (mem_closedBall_zero_iff.mp (hR₀_sub (subset_tsupport S ht))).trans (le_max_left R₀ 0)
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  let rIn : ℝ := ‖x‖ + R + 1
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨rIn, rIn + 1, by dsimp only [rIn]; positivity, lt_add_one rIn⟩
  let φc : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * φ y
  have hφc_eq : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rIn, φc y = φ y :=
    fun y hy ↦ by dsimp only [φc]; rw [χ.one_of_mem_closedBall hy, one_mul]
  refine ⟨φc, χ.contDiff.mul hφ, χ.hasCompactSupport.mul_right, fun t ht ↦ ?_, ?_⟩
  · have hxt : x - t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rIn :=
      mem_ball_zero_iff.mpr ((norm_sub_le x t).trans_lt (by linarith [hsupp_R t ht]))
    filter_upwards [isOpen_ball.mem_nhds hxt] with w hw
    exact hφc_eq w (Metric.ball_subset_closedBall hw)
  · filter_upwards [ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [convolution_eq_swap, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [lsmul_apply, smul_eq_mul]
    by_cases ht : S t = 0
    · simp [ht]
    · have hzt : z - t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rIn := by
        rw [mem_closedBall_zero_iff]
        have hzx : ‖z - x‖ < 1 / 2 := mem_ball_iff_norm.mp hz
        calc ‖z - t‖ = ‖(z - x) + (x - t)‖ := by abel_nf
          _ ≤ ‖z - x‖ + (‖x‖ + ‖t‖) := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le x t)
          _ ≤ ‖x‖ + R + 1 := by linarith [hsupp_R t ht]
      rw [hφc_eq (z - t) hzt, mul_comm]

/-- **Differentiability of a mollified `C¹` potential**: for `C¹` potential `φ` on `ℝ^d` and
continuous compactly supported shape function `S`, `φ ⋆ S` is everywhere differentiable. -/
theorem differentiable_convolution_of_contDiff_one_left {d : ℕ} {φ S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hS_cont : Continuous S) (hS_cs : HasCompactSupport S) :
    Differentiable ℝ (φ ⋆ S) := fun x ↦ by
  obtain ⟨φc, hφc_reg, hφc_cs, -, hev⟩ := exists_bump_cutoff_convolution_eq_nhds hφ hS_cs x
  exact ((hφc_cs.contDiff_convolution_right (lsmul ℝ ℝ) hS_cont.locallyIntegrable
    hφc_reg).differentiable one_ne_zero x).congr_of_eventuallyEq hev

/-- **Mollified electric-field derivative-convolution commutation**: for `C¹` potential `φ` on
`ℝ^d` and continuous compactly supported `S`, `-fderiv ℝ (φ ⋆ S) x v = ∫ y, (-fderiv ℝ φ y v) *
S (x - y)`. -/
theorem neg_fderiv_convolution_eq_integral {d : ℕ} {φ S : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hS_cont : Continuous S) (hS_cs : HasCompactSupport S)
    (x v : EuclideanSpace ℝ (Fin d)) :
    -fderiv ℝ (φ ⋆ S) x v = ∫ y, (-fderiv ℝ φ y v) * S (x - y) := by
  obtain ⟨φc, hφc_reg, hφc_cs, hφc_nhds, hev⟩ := exists_bump_cutoff_convolution_eq_nhds hφ hS_cs x
  rw [hev.fderiv_eq,
    hφc_cs.fderiv_convolution_right_apply (lsmul ℝ ℝ) hS_cont.locallyIntegrable hφc_reg x v,
    convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  rw [← integral_neg, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : S (x - y) = 0
  · simp [hy]
  · have hd : fderiv ℝ φc y = fderiv ℝ φ y := by
      simpa only [sub_sub_cancel] using (hφc_nhds (x - y) hy).fderiv_eq
    rw [sub_sub_cancel, hd]; ring

/-- **Physical-space mollified particle force formula**: for locally integrable `K` and `C¹`,
compactly supported, even `S`, the mollified directional electric field at `x` equals
`-∑ j, q * fderiv ℝ (K ⋆ (S ⋆ S)) (x - X j) v`. -/
theorem neg_fderiv_mollified_potential_eq_sum {d Np : ℕ} (q : ℝ)
    {K S : EuclideanSpace ℝ (Fin d) → ℝ} (hK : LocallyIntegrable K volume)
    (hS_reg : ContDiff ℝ 1 S) (hS_cs : HasCompactSupport S) (hEven : Function.Even S)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (x v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, (-fderiv ℝ (K ⋆ particleChargeDensity q S X) y v) * S (x - y) =
      -∑ j : Fin Np, q * fderiv ℝ (K ⋆ (S ⋆ S)) (x - X j) v := by
  have hρ_reg : ContDiff ℝ 1 (particleChargeDensity q S X) := by
    rw [← sum_sub_eq_particleChargeDensity q hEven X]
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul (hS_reg.comp (contDiff_id.sub contDiff_const))
  obtain ⟨K₀, hK₀, hsuppS⟩ := exists_compact_iff_hasCompactSupport.mpr hS_cs
  have hρ_cs : HasCompactSupport (particleChargeDensity q S X) := by
    refine exists_compact_iff_hasCompactSupport.mp
      ⟨⋃ j : Fin Np, (fun y ↦ X j - y) ⁻¹' K₀,
        isCompact_iUnion fun j ↦ (Homeomorph.subLeft (X j)).isCompact_preimage.mpr hK₀,
        fun y hy ↦ ?_⟩
    rw [particleChargeDensity_def]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hsuppS (X j - y) (fun hm ↦ hy (Set.mem_iUnion.mpr ⟨j, hm⟩)), mul_zero]
  have hφ_reg : ContDiff ℝ 1 (K ⋆ particleChargeDensity q S X) :=
    hρ_cs.contDiff_convolution_right (lsmul ℝ ℝ) hK hρ_reg
  have hSS_reg : ContDiff ℝ 1 (S ⋆ S) :=
    hS_cs.contDiff_convolution_right (lsmul ℝ ℝ) hS_reg.continuous.locallyIntegrable hS_reg
  have hKSS_diff : Differentiable ℝ (K ⋆ (S ⋆ S)) :=
    ((hasCompactSupport_convolution_self hS_cs).contDiff_convolution_right (lsmul ℝ ℝ) hK
      hSS_reg).differentiable one_ne_zero
  rw [← neg_fderiv_convolution_eq_integral hφ_reg hS_reg.continuous hS_cs x v,
    funext (mollified_potential_eq_sum_conv_self q hK hS_reg.continuous hS_cs hEven X)]
  have hterm : ∀ j : Fin Np,
      HasFDerivAt (fun z ↦ q * (K ⋆ (S ⋆ S)) (z - X j))
        (q • (fderiv ℝ (K ⋆ (S ⋆ S)) (x - X j)).comp (ContinuousLinearMap.id ℝ _)) x := fun j ↦ by
    exact ((hKSS_diff (x - X j)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const (X j))).const_mul q
  rw [show (fun z ↦ ∑ j : Fin Np, q * (K ⋆ (S ⋆ S)) (z - X j)) =
      ∑ j ∈ (Finset.univ : Finset (Fin Np)), fun z ↦ q * (K ⋆ (S ⋆ S)) (z - X j) by ext z; simp,
    (HasFDerivAt.sum fun j _ ↦ hterm j).fderiv, sum_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

/-! ### 2. FSPIF Upscaled Wavevectors and NUFFT Spectral Acceleration Pipeline -/

/-- Wavevector `k / α = α⁻¹ • periodicWavevector n` on the `α`-upscaled Fourier grid. -/
def upscaledWavevector {d : ℕ} (α : ℝ) (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  α⁻¹ • periodicWavevector n

/-- Definitional unfolding of `Papers.arxiv_2403_13911.upscaledWavevector`. -/
theorem upscaledWavevector_def {d : ℕ} (α : ℝ) (n : Fin d → ℤ) :
    upscaledWavevector α n = α⁻¹ • periodicWavevector n := by rfl

@[simp, grind =] theorem upscaledWavevector_apply {d : ℕ} (α : ℝ) (n : Fin d → ℤ) (i : Fin d) :
    upscaledWavevector α n i = 2 * Real.pi * (n i : ℝ) / α := by
  rw [upscaledWavevector_def, PiLp.smul_apply, smul_eq_mul, periodicWavevector_apply,
    div_eq_inv_mul]
@[simp, grind =] theorem upscaledWavevector_one {d : ℕ} (n : Fin d → ℤ) :
    upscaledWavevector 1 n = periodicWavevector n := by
  rw [upscaledWavevector_def, inv_one, one_smul]

/-- Representation of `pifPotentialMode` via the unit-weight Type-1 NUFFT of particle positions. -/
theorem pifPotentialMode_eq_nufftType1 {d Np : ℕ} (q : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) :
    pifPotentialMode q G SHat X k =
      (q : ℂ) * (G k : ℂ) * SHat k * nufftType1 X (fun _ ↦ 1) k := by
  rw [pifPotentialMode_def, pifChargeMode_def, nufftType1_const_one]; ring

/-- Spectral electrostatic acceleration mode in the FSPIF algorithm. -/
def fspifAccelMode {d Np : ℕ} (q m : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℂ :=
  -(Complex.I * (k i : ℂ) / (m : ℂ)) * (q : ℂ) ^ 2 * (G k : ℂ) * SHat k ^ 2 *
    nufftType1 X (fun _ ↦ 1) k

/-- Definitional unfolding of `Papers.arxiv_2403_13911.fspifAccelMode`. -/
theorem fspifAccelMode_def {d Np : ℕ} (q m : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (X : Fin Np → EuclideanSpace ℝ (Fin d))
    (k : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fspifAccelMode q m G SHat X k i = -(Complex.I * (k i : ℂ) / (m : ℂ)) * (q : ℂ) ^ 2 *
      (G k : ℂ) * SHat k ^ 2 * nufftType1 X (fun _ ↦ 1) k := by rfl

@[simp, grind =] theorem fspifAccelMode_zero_charge {d Np : ℕ} (m : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (k : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fspifAccelMode 0 m G SHat X k i = 0 := by simp [fspifAccelMode_def]
@[simp, grind =] theorem fspifAccelMode_zero_wavevector {d Np : ℕ} (q m : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fspifAccelMode q m G SHat X 0 i = 0 := by simp [fspifAccelMode_def]

/-- **Type-2 NUFFT synthesis of `fspifAccelMode`**: when `m ≠ 0` and `SHat` is real-valued on `K`,
evaluating `nufftType2 K X` on `fspifAccelMode` yields `pifElecAccelComplex q m K G SHat X s i`. -/
theorem nufftType2_fspifAccelMode_eq_pifElecAccelComplex {d Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    {K : Finset (EuclideanSpace ℝ (Fin d))} (G : EuclideanSpace ℝ (Fin d) → ℝ)
    {SHat : EuclideanSpace ℝ (Fin d) → ℂ} (hSHat : ∀ k ∈ K, (SHat k).im = 0)
    (X : Fin Np → EuclideanSpace ℝ (Fin d)) (s : Fin Np) (i : Fin d) :
    nufftType2 K X (fun k ↦ fspifAccelMode q m G SHat X k i) s =
      pifElecAccelComplex q m K G SHat X s i := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [pifElecAccelComplex_eq_nufftType2, nufftType2_def, nufftType2_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hS_sq : SHat k ^ 2 = (‖SHat k‖ ^ 2 : ℂ) := by
    have hz : SHat k = ((SHat k).re : ℂ) := Complex.ext rfl (hSHat k hk)
    rw [hz, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
  rw [fspifAccelMode_def, hS_sq, Complex.ofReal_div]; field_simp [hmC]

/-- **Magnetized 3D FSPIF Type-2 NUFFT particle acceleration**: under negation-symmetric `K`, even
`G`, and real norm-even `SHat`, adding `(q / m) • EuclideanSpace.cross (V s) B₀` reproduces the
magnetized physical-space acceleration coordinatewise. -/
theorem nufftType2_fspifAccelMode_add_cross_eq {Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    {K : Finset (EuclideanSpace ℝ (Fin 3))} (G : EuclideanSpace ℝ (Fin 3) → ℝ)
    {SHat : EuclideanSpace ℝ (Fin 3) → ℂ} (X V : Fin Np → EuclideanSpace ℝ (Fin 3))
    (B₀ : EuclideanSpace ℝ (Fin 3)) (hK : ∀ k ∈ K, -k ∈ K) (hG : ∀ k ∈ K, G (-k) = G k)
    (hSHat_im : ∀ k ∈ K, (SHat k).im = 0) (hSHat_norm : ∀ k ∈ K, ‖SHat (-k)‖ = ‖SHat k‖)
    (s : Fin Np) (i : Fin 3) :
    nufftType2 K X (fun k ↦ fspifAccelMode q m G SHat X k i) s +
        (((q / m) • EuclideanSpace.cross (V s) B₀) i : ℂ) =
      ((pifElecAccel q m K G SHat X s + (q / m) • EuclideanSpace.cross (V s) B₀) i : ℂ) := by
  rw [nufftType2_fspifAccelMode_eq_pifElecAccelComplex hm G hSHat_im X s i,
    pifElecAccelComplex_eq q m K G SHat X hK hG hSHat_norm s i, PiLp.add_apply, Complex.ofReal_add]

/-! ### 3. Three-Dimensional Boris Magnetized Particle Pusher -/

/-- Scaled half-step magnetic rotation vector `t = (q * dt / (2 * m)) • B₀` of the Boris pusher. -/
def borisMagVec (q m dt : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (q * dt / (2 * m)) • B₀

/-- Definitional unfolding of `Papers.arxiv_2403_13911.borisMagVec`. -/
theorem borisMagVec_def (q m dt : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) :
    borisMagVec q m dt B₀ = (q * dt / (2 * m)) • B₀ := by rfl

@[simp, grind =] theorem borisMagVec_zero_field (q m dt : ℝ) : borisMagVec q m dt 0 = 0 := by
  rw [borisMagVec_def, smul_zero]
@[simp, grind =] theorem borisMagVec_zero_dt (q m : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) :
    borisMagVec q m 0 B₀ = 0 := by rw [borisMagVec_def, mul_zero, zero_div, zero_smul]

/-- Boris magnetic rotation `v⁻ ↦ v⁺` around `B₀` over time step `dt`. -/
def borisMagRotate (q m dt : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let t := borisMagVec q m dt B₀
  let s := (2 / (1 + ‖t‖ ^ 2)) • t
  v + (v + v.cross t).cross s

/-- Definitional unfolding of `Papers.arxiv_2403_13911.borisMagRotate`. -/
theorem borisMagRotate_def (q m dt : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m dt B₀ v =
      let t := borisMagVec q m dt B₀
      let s := (2 / (1 + ‖t‖ ^ 2)) • t
      v + (v + v.cross t).cross s := by rfl

private lemma cross_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    (0 : EuclideanSpace ℝ (Fin 3)).cross v = 0 := by
  have h : ((0 : ℝ) • v).cross v = 0 := by
    rw [EuclideanSpace.cross_smul_left, EuclideanSpace.cross_self, smul_zero]
  rwa [zero_smul] at h

private lemma cross_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    u.cross (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
  have h : u.cross ((0 : ℝ) • u) = 0 := by
    rw [EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero]
  rwa [zero_smul] at h

private lemma cross_sub_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    (u - v).cross w = u.cross w - v.cross w := by
  rw [sub_eq_add_neg, EuclideanSpace.cross_add_left, ← neg_one_smul ℝ v,
    EuclideanSpace.cross_smul_left, neg_one_smul, ← sub_eq_add_neg]

@[simp, grind =] theorem borisMagRotate_zero_field (q m dt : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m dt 0 v = v := by
  simp [borisMagRotate_def, cross_zero_right]
@[simp, grind =] theorem borisMagRotate_zero_dt (q m : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m 0 B₀ v = v := by
  simp [borisMagRotate_def, cross_zero_right]
@[simp, grind =] theorem borisMagRotate_zero_vel (q m dt : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m dt B₀ 0 = 0 := by
  simp [borisMagRotate_def, cross_zero_left]

/-- Full single-step Boris velocity update under electric field `E_s` and magnetic field `B₀`. -/
def borisVelStep (q m dt : ℝ) (B₀ E_s Vhalf : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let vMinus := Vhalf + (q * dt / (2 * m)) • E_s
  borisMagRotate q m dt B₀ vMinus + (q * dt / (2 * m)) • E_s

/-- Definitional unfolding of `Papers.arxiv_2403_13911.borisVelStep`. -/
theorem borisVelStep_def (q m dt : ℝ) (B₀ E_s Vhalf : EuclideanSpace ℝ (Fin 3)) :
    borisVelStep q m dt B₀ E_s Vhalf =
      let vMinus := Vhalf + (q * dt / (2 * m)) • E_s
      borisMagRotate q m dt B₀ vMinus + (q * dt / (2 * m)) • E_s := by rfl

@[simp, grind =] theorem borisVelStep_zero_dt (q m : ℝ) (B₀ E_s Vhalf : EuclideanSpace ℝ (Fin 3)) :
    borisVelStep q m 0 B₀ E_s Vhalf = Vhalf := by simp [borisVelStep_def]
@[simp, grind =] theorem borisVelStep_zero_elec (q m dt : ℝ) (B₀ Vhalf : EuclideanSpace ℝ (Fin 3)) :
    borisVelStep q m dt B₀ 0 Vhalf = borisMagRotate q m dt B₀ Vhalf := by simp [borisVelStep_def]

/-- Acceleration-form Boris velocity update taking electrostatic acceleration `accel` directly. -/
def borisAccelVelStep (q m dt : ℝ) (B₀ accel Vhalf : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  borisMagRotate q m dt B₀ (Vhalf + (dt / 2) • accel) + (dt / 2) • accel

/-- Definitional unfolding of `Papers.arxiv_2403_13911.borisAccelVelStep`. -/
theorem borisAccelVelStep_def (q m dt : ℝ) (B₀ accel Vhalf : EuclideanSpace ℝ (Fin 3)) :
    borisAccelVelStep q m dt B₀ accel Vhalf =
      borisMagRotate q m dt B₀ (Vhalf + (dt / 2) • accel) + (dt / 2) • accel := by rfl

@[simp, grind =] theorem borisAccelVelStep_zero_dt (q m : ℝ)
    (B₀ accel Vhalf : EuclideanSpace ℝ (Fin 3)) :
    borisAccelVelStep q m 0 B₀ accel Vhalf = Vhalf := by simp [borisAccelVelStep_def]

/-- Equivalence between `borisAccelVelStep` and `borisVelStep` when `m ≠ 0` and
`accel = (q / m) • E_s`. -/
theorem borisAccelVelStep_eq_borisVelStep {q m dt : ℝ} (hm : m ≠ 0)
    (B₀ accel E_s Vhalf : EuclideanSpace ℝ (Fin 3)) (haccel : accel = (q / m) • E_s) :
    borisAccelVelStep q m dt B₀ accel Vhalf = borisVelStep q m dt B₀ E_s Vhalf := by
  have hkick : (dt / 2) • ((q / m) • E_s) = (q * dt / (2 * m)) • E_s := by
    rw [smul_smul]; congr 1; field_simp [hm]
  rw [borisAccelVelStep_def, borisVelStep_def, haccel, hkick]

/-- **Exact Cayley implicit-midpoint identity for `borisMagRotate`**: setting
`t = borisMagVec q m dt B₀` and `v⁺ = borisMagRotate q m dt B₀ v`, `v⁺ - v⁺ × t = v + v × t`. -/
theorem borisMagRotate_sub_cross (q m dt : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m dt B₀ v -
        (borisMagRotate q m dt B₀ v).cross (borisMagVec q m dt B₀) =
      v + v.cross (borisMagVec q m dt B₀) := by
  let t := borisMagVec q m dt B₀
  let c : ℝ := 2 / (1 + ‖t‖ ^ 2)
  let w := v + v.cross t
  have hc_mul : c * (1 + ‖t‖ ^ 2) = 2 := div_mul_cancel₀ 2 (by positivity)
  have hwt : ⟪w, t⟫_ℝ = ⟪v, t⟫_ℝ := by
    dsimp only [w]
    rw [inner_add_left, real_inner_comm t (v.cross t), EuclideanSpace.inner_cross_self, add_zero]
  have hw_cross : w.cross t = v.cross t + (⟪v, t⟫_ℝ • t - (‖t‖ ^ 2) • v) := by
    dsimp only [w]
    rw [EuclideanSpace.cross_add_left, EuclideanSpace.cross_cross_left, real_inner_self_eq_norm_sq]
  have hw_cross2 : (w.cross t).cross t =
      ⟪v, t⟫_ℝ • t - (‖t‖ ^ 2) • v - (‖t‖ ^ 2) • v.cross t := by
    rw [EuclideanSpace.cross_cross_left, real_inner_self_eq_norm_sq, hwt]
    dsimp only [w]; rw [smul_add, sub_add_eq_sub_sub]
  have hdiff : w.cross t - (w.cross t).cross t =
      (1 + ‖t‖ ^ 2) • v.cross t := by rw [hw_cross2, hw_cross, add_smul, one_smul]; abel
  have hvPlus : borisMagRotate q m dt B₀ v = v + c • w.cross t := by
    rw [borisMagRotate_def]; dsimp only [t, c, w]; rw [EuclideanSpace.cross_smul_right]
  change borisMagRotate q m dt B₀ v - (borisMagRotate q m dt B₀ v).cross t = v + v.cross t
  rw [hvPlus, EuclideanSpace.cross_add_left v (c • w.cross t) t,
    EuclideanSpace.cross_smul_left c (w.cross t) t,
    show v + c • w.cross t - (v.cross t + c • (w.cross t).cross t) =
      v - v.cross t + c • (w.cross t - (w.cross t).cross t) by rw [smul_sub]; abel,
    hdiff, smul_smul, hc_mul, two_smul]
  abel

/-- **Implicit-midpoint form of `borisMagRotate`**: the velocity increment `v⁺ - v` equals the
Lorentz cross product of the midpoint velocity `(1 / 2) • (v⁺ + v)` with `2 • t`. -/
theorem borisMagRotate_sub_self_eq_midpoint (q m dt : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m dt B₀ v - v =
      ((1 / 2 : ℝ) • (borisMagRotate q m dt B₀ v + v)).cross
        ((2 : ℝ) • borisMagVec q m dt B₀) := by
  let t := borisMagVec q m dt B₀
  let vPlus := borisMagRotate q m dt B₀ v
  have hcayley : vPlus - vPlus.cross t = v + v.cross t :=
    borisMagRotate_sub_cross q m dt B₀ v
  have hsub : vPlus - v = vPlus.cross t + v.cross t := by
    calc vPlus - v = (vPlus - vPlus.cross t) + vPlus.cross t - v := by abel
      _ = (v + v.cross t) + vPlus.cross t - v := by rw [hcayley]
      _ = vPlus.cross t + v.cross t := by abel
  change vPlus - v = ((1 / 2 : ℝ) • (vPlus + v)).cross ((2 : ℝ) • t)
  rw [hsub, ← EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left,
    EuclideanSpace.cross_smul_right, smul_smul]
  norm_num

/-- **Exact Euclidean norm preservation of `borisMagRotate`**: the Boris magnetic step is an
orthogonal rotation preserving `‖v‖` for all `q, m, dt, B₀, v`. -/
@[simp, grind =] theorem norm_borisMagRotate (q m dt : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) :
    ‖borisMagRotate q m dt B₀ v‖ = ‖v‖ := by
  let vPlus := borisMagRotate q m dt B₀ v
  let t := borisMagVec q m dt B₀
  refine (sq_eq_sq₀ (norm_nonneg vPlus) (norm_nonneg v)).mp ?_
  have hmid : vPlus - v = (vPlus + v).cross t := by
    have h : vPlus - v = ((1 / 2 : ℝ) • (vPlus + v)).cross ((2 : ℝ) • t) :=
      borisMagRotate_sub_self_eq_midpoint q m dt B₀ v
    rwa [EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
  have horth : ⟪vPlus + v, vPlus - v⟫_ℝ = 0 := by
    rw [hmid, EuclideanSpace.inner_self_cross]
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v vPlus] at horth
  linarith

/-- Additivity of `borisMagRotate` in the velocity argument. -/
theorem borisMagRotate_add (q m dt : ℝ) (B₀ u v : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m dt B₀ (u + v) =
      borisMagRotate q m dt B₀ u + borisMagRotate q m dt B₀ v := by
  simp only [borisMagRotate_def, EuclideanSpace.cross_add_left]; abel

/-- Scalar homogeneity of `borisMagRotate` in the velocity argument. -/
theorem borisMagRotate_smul (q m dt c : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m dt B₀ (c • v) = c • borisMagRotate q m dt B₀ v := by
  simp only [borisMagRotate_def, EuclideanSpace.cross_smul_left, ← smul_add]

/-- `borisMagRotate q m dt B₀` packaged as a `LinearIsometry` on `EuclideanSpace ℝ (Fin 3)`. -/
def borisMagRotateLinearIsometry (q m dt : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := borisMagRotate q m dt B₀
  map_add' := borisMagRotate_add q m dt B₀
  map_smul' c v := borisMagRotate_smul q m dt c B₀ v
  norm_map' := norm_borisMagRotate q m dt B₀

/-- Definitional unfolding of `Papers.arxiv_2403_13911.borisMagRotateLinearIsometry`. -/
theorem borisMagRotateLinearIsometry_def (q m dt : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) :
    (borisMagRotateLinearIsometry q m dt B₀ :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      borisMagRotate q m dt B₀ := by rfl

@[simp, grind =] theorem borisMagRotateLinearIsometry_apply (q m dt : ℝ)
    (B₀ v : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotateLinearIsometry q m dt B₀ v = borisMagRotate q m dt B₀ v := by rfl

/-- Exact time-reversibility of the Boris magnetic rotation: applying `borisMagRotate` with `-dt`
inverts `borisMagRotate` with `dt`. -/
@[simp, grind =] theorem borisMagRotate_neg_dt_comp (q m dt : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m (-dt) B₀ (borisMagRotate q m dt B₀ v) = v := by
  let t := borisMagVec q m dt B₀
  let vPlus := borisMagRotate q m dt B₀ v
  let vBack := borisMagRotate q m (-dt) B₀ vPlus
  have ht_neg : borisMagVec q m (-dt) B₀ = -t := by
    dsimp only [t]; rw [borisMagVec_def, borisMagVec_def, mul_neg, neg_div, neg_smul]
  have h1 : vPlus - vPlus.cross t = v + v.cross t :=
    borisMagRotate_sub_cross q m dt B₀ v
  have h2 : vBack - vBack.cross (borisMagVec q m (-dt) B₀) =
      vPlus + vPlus.cross (borisMagVec q m (-dt) B₀) :=
    borisMagRotate_sub_cross q m (-dt) B₀ vPlus
  rw [ht_neg] at h2
  have hneg : ∀ u : EuclideanSpace ℝ (Fin 3), u.cross (-t) = -u.cross t := fun u ↦ by
    rw [← neg_one_smul ℝ t, EuclideanSpace.cross_smul_right, neg_one_smul]
  rw [hneg vBack, hneg vPlus, sub_neg_eq_add, ← sub_eq_add_neg] at h2
  have heq : (vBack - v) + (vBack - v).cross t = 0 := by
    rw [cross_sub_left]
    calc (vBack - v) + (vBack.cross t - v.cross t)
        = (vBack + vBack.cross t) - (v + v.cross t) := by abel
      _ = (vPlus - vPlus.cross t) - (vPlus - vPlus.cross t) := by rw [h2, ← h1]
      _ = 0 := sub_self _
  have hsq := congrArg (fun u ↦ ‖u‖ ^ 2) heq
  rw [norm_zero, zero_pow two_ne_zero, norm_add_sq_real, EuclideanSpace.inner_self_cross,
    mul_zero, add_zero] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith [norm_nonneg (vBack - v), sq_nonneg ‖(vBack - v).cross t‖]))

/-- **Axial invariance of `borisMagRotate` along `B₀`**: `B₀` is fixed by `borisMagRotate`. -/
@[simp, grind =] theorem borisMagRotate_self (q m dt : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3)) :
    borisMagRotate q m dt B₀ B₀ = B₀ := by
  simp only [borisMagRotate_def, borisMagVec_def, EuclideanSpace.cross_smul_right,
    EuclideanSpace.cross_self, smul_zero, add_zero]

/-- **Parallel-velocity conservation**: `borisMagRotate` preserves the inner product with `B₀`. -/
@[simp, grind =] theorem inner_borisMagRotate_field (q m dt : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) :
    ⟪borisMagRotate q m dt B₀ v, B₀⟫_ℝ = ⟪v, B₀⟫_ℝ := by
  rw [borisMagRotate_def, borisMagVec_def]; dsimp only
  have horth : ⟪(v + v.cross ((q * dt / (2 * m)) • B₀)).cross B₀, B₀⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact EuclideanSpace.inner_cross_self _ _
  rw [smul_smul, EuclideanSpace.cross_smul_right, inner_add_left, inner_smul_left, conj_trivial,
    horth, mul_zero, add_zero]

/-- **Exact reduction of `borisAccelVelStep` to Leapfrog when `B₀ = 0`**. -/
@[simp, grind =] theorem borisAccelVelStep_zero_field (q m dt : ℝ)
    (accel Vhalf : EuclideanSpace ℝ (Fin 3)) :
    borisAccelVelStep q m dt 0 accel Vhalf = Vhalf + dt • accel := by
  rw [borisAccelVelStep_def, borisMagRotate_zero_field, add_assoc, ← add_smul, add_halves]

/-- **Exact reduction of `borisVelStep` to Leapfrog when `B₀ = 0`**. -/
@[simp, grind =] theorem borisVelStep_zero_field (q m dt : ℝ)
    (E_s Vhalf : EuclideanSpace ℝ (Fin 3)) :
    borisVelStep q m dt 0 E_s Vhalf = Vhalf + (q * dt / m) • E_s := by
  rw [borisVelStep_def]; dsimp only
  rw [borisMagRotate_zero_field, add_assoc, ← add_smul]; congr 2
  rcases eq_or_ne m 0 with rfl | hm <;> [simp; (field_simp [hm]; ring)]

private lemma norm_iterate_borisMagRotate (q m dt : ℝ) (B₀ v : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    ‖(borisMagRotate q m dt B₀)^[n] v‖ = ‖v‖ := by
  induction n generalizing v with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply, ih, norm_borisMagRotate]

/-- **Single-step kinetic energy conservation of `borisMagRotate`**. -/
theorem pifKineticEnergy_borisMagRotate {Np : ℕ} (q m dt : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    (V : Fin Np → EuclideanSpace ℝ (Fin 3)) :
    pifKineticEnergy m (fun s ↦ borisMagRotate q m dt B₀ (V s)) = pifKineticEnergy m V := by
  simp only [pifKineticEnergy_def, norm_borisMagRotate]

/-- **Exact multi-step kinetic energy conservation of Boris when `E = 0`**: iterating
`borisMagRotate q m dt B₀` for any `n : ℕ` steps preserves `pifKineticEnergy m` identically. -/
theorem pifKineticEnergy_iterate_borisMagRotate {Np : ℕ} (q m dt : ℝ)
    (B₀ : EuclideanSpace ℝ (Fin 3)) (V₀ : Fin Np → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    pifKineticEnergy m (fun s ↦ (borisMagRotate q m dt B₀)^[n] (V₀ s)) = pifKineticEnergy m V₀ := by
  simp only [pifKineticEnergy_def, norm_iterate_borisMagRotate]

/-- **Exact multi-step kinetic energy conservation of `borisVelStep` at `E = 0`**. -/
theorem pifKineticEnergy_iterate_borisVelStep_zero_elec {Np : ℕ} (q m dt : ℝ)
    (B₀ : EuclideanSpace ℝ (Fin 3)) (V₀ : Fin Np → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    pifKineticEnergy m (fun s ↦ (borisVelStep q m dt B₀ 0)^[n] (V₀ s)) = pifKineticEnergy m V₀ := by
  rw [funext (borisVelStep_zero_elec q m dt B₀)]
  exact pifKineticEnergy_iterate_borisMagRotate q m dt B₀ V₀ n

/-! ### 4. Rescaled 2D Radial B-Splines and Dirichlet Boundary Value Instantiation -/

/-- Rescaled 2D radial B-spline `S_{l+1, c}(z) = c² S_{l+1}(c z)` on `ℂ`. -/
def rescaledRadialBSpline2D (l : ℕ) (c : ℝ) (z : ℂ) : ℝ :=
  c ^ 2 * radialBSpline2D (l + 1) (c • planarIsometry.symm z)

/-- Definitional unfolding of `Papers.arxiv_2403_13911.rescaledRadialBSpline2D`. -/
theorem rescaledRadialBSpline2D_def (l : ℕ) (c : ℝ) (z : ℂ) :
    rescaledRadialBSpline2D l c z = c ^ 2 * radialBSpline2D (l + 1) (c • planarIsometry.symm z) :=
  by rfl

@[simp, grind =] theorem rescaledRadialBSpline2D_zero_scale (l : ℕ) (z : ℂ) :
    rescaledRadialBSpline2D l 0 z = 0 := by simp [rescaledRadialBSpline2D_def]
@[simp, grind =] theorem rescaledRadialBSpline2D_neg (l : ℕ) (c : ℝ) (z : ℂ) :
    rescaledRadialBSpline2D l c (-z) = rescaledRadialBSpline2D l c z := by
  rw [rescaledRadialBSpline2D_def, rescaledRadialBSpline2D_def, map_neg, smul_neg,
    radialBSpline2D_neg]

/-- `rescaledRadialBSpline2D l c` is everywhere nonnegative on `ℂ`. -/
theorem rescaledRadialBSpline2D_nonneg (l : ℕ) (c : ℝ) (z : ℂ) :
    0 ≤ rescaledRadialBSpline2D l c z := by
  rw [rescaledRadialBSpline2D_def]
  exact mul_nonneg (sq_nonneg c) (radialBSpline2D_nonneg (l + 1) _)

/-- Radial symmetry of `rescaledRadialBSpline2D l c`: equal complex norms yield equal values. -/
theorem rescaledRadialBSpline2D_eq_of_norm_eq (l : ℕ) (c : ℝ) {z w : ℂ} (hzw : ‖z‖ = ‖w‖) :
    rescaledRadialBSpline2D l c z = rescaledRadialBSpline2D l c w := by
  rw [rescaledRadialBSpline2D_def, rescaledRadialBSpline2D_def]; congr 1
  refine radialBSpline2D_eq_of_norm_eq (l + 1) ?_
  rw [norm_smul, norm_smul, planarIsometry.symm.norm_map, planarIsometry.symm.norm_map, hzw]

/-- `rescaledRadialBSpline2D l c` is continuous on `ℂ` for every `l : ℕ` and `c : ℝ`. -/
theorem continuous_rescaledRadialBSpline2D (l : ℕ) (c : ℝ) :
    Continuous (rescaledRadialBSpline2D l c) := by
  rw [funext (rescaledRadialBSpline2D_def l c)]
  exact ((continuous_radialBSpline2D_succ l).comp
    (planarIsometry.symm.continuous.const_smul c)).const_mul (c ^ 2)

/-- For `0 < c`, `Function.support (rescaledRadialBSpline2D l c) ⊆ ball 0 ((l + 2) / (2 * c))`. -/
theorem support_rescaledRadialBSpline2D_subset_ball (l : ℕ) {c : ℝ} (hc : 0 < c) :
    Function.support (rescaledRadialBSpline2D l c) ⊆
      Metric.ball (0 : ℂ) (((l : ℝ) + 2) / (2 * c)) := by
  intro z hz; rw [Function.mem_support, rescaledRadialBSpline2D_def] at hz
  have hmem := support_radialBSpline2D_subset_ball (l + 1)
    (Function.mem_support.mpr (right_ne_zero_of_mul hz))
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le, planarIsometry.symm.norm_map] at hmem
  rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity : 0 < 2 * c)]; push_cast at hmem; linarith

/-- For `0 < c`, `tsupport (rescaledRadialBSpline2D l c) ⊆ closedBall 0 ((l + 2) / (2 * c))`. -/
theorem tsupport_rescaledRadialBSpline2D_subset_closedBall (l : ℕ) {c : ℝ} (hc : 0 < c) :
    tsupport (rescaledRadialBSpline2D l c) ⊆ Metric.closedBall (0 : ℂ) (((l : ℝ) + 2) / (2 * c)) :=
  (closure_mono (support_rescaledRadialBSpline2D_subset_ball l hc)).trans
    closure_ball_subset_closedBall

/-- Whenever `0 < c` and `(l + 2) / (2 * c) < R`, `tsupport (rescaledRadialBSpline2D l c)` lies
inside `Metric.ball (0 : ℂ) R`. -/
theorem tsupport_rescaledRadialBSpline2D_subset_ball (l : ℕ) {c R : ℝ} (hc : 0 < c)
    (hR : ((l : ℝ) + 2) / (2 * c) < R) :
    tsupport (rescaledRadialBSpline2D l c) ⊆ Metric.ball (0 : ℂ) R :=
  (tsupport_rescaledRadialBSpline2D_subset_closedBall l hc).trans (closedBall_subset_ball hR)

/-- `rescaledRadialBSpline2D l c` is Lebesgue integrable on `ℂ` for all `l : ℕ` and `c : ℝ`. -/
theorem integrable_rescaledRadialBSpline2D (l : ℕ) (c : ℝ) :
    Integrable (rescaledRadialBSpline2D l c) volume := by
  rcases eq_or_ne c 0 with rfl | hc_ne
  · rw [show rescaledRadialBSpline2D l 0 = 0 from funext (rescaledRadialBSpline2D_zero_scale l)]
    exact integrable_zero _ _ _
  · have hrad : rescaledRadialBSpline2D l c = rescaledRadialBSpline2D l |c| := by
      ext z; rw [rescaledRadialBSpline2D_def, rescaledRadialBSpline2D_def, sq_abs]; congr 1
      exact radialBSpline2D_eq_of_norm_eq (l + 1)
        (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
    rw [hrad]
    exact (continuous_rescaledRadialBSpline2D l |c|).integrable_of_hasCompactSupport
      ((isCompact_closedBall (0 : ℂ) (((l : ℝ) + 2) / (2 * |c|))).of_isClosed_subset
        (isClosed_tsupport _)
        (tsupport_rescaledRadialBSpline2D_subset_closedBall l (abs_pos.mpr hc_ne)))

/-- **Unit mass of `rescaledRadialBSpline2D l c`** for `0 < c`. -/
theorem integral_rescaledRadialBSpline2D (l : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ z : ℂ, rescaledRadialBSpline2D l c z = 1 := by
  simp_rw [rescaledRadialBSpline2D_def]
  rw [integral_const_mul, planarIsometry.symm.measurePreserving.integral_comp
      planarIsometry.symm.toHomeomorph.measurableEmbedding
      (g := fun x ↦ radialBSpline2D (l + 1) (c • x)),
    Measure.integral_comp_smul_of_nonneg volume (radialBSpline2D (l + 1)) c (hR := hc.le),
    finrank_euclideanSpace_fin, integral_radialBSpline2D (l + 1), smul_eq_mul, mul_one,
    mul_inv_cancel₀ (pow_ne_zero 2 hc.ne')]

/-- **Instantiation of `IsRadialNormalizedShape` on `rescaledRadialBSpline2D l c`** for `0 < c` and
`((l : ℝ) + 2) / (2 * c) < R`. -/
theorem isRadialNormalizedShape_rescaledRadialBSpline2D (l : ℕ) {c R : ℝ} (hc : 0 < c)
    (hR : ((l : ℝ) + 2) / (2 * c) < R) :
    IsRadialNormalizedShape R (rescaledRadialBSpline2D l c) :=
  isRadialNormalizedShape_iff.mpr
    ⟨(div_pos (by positivity) (by positivity)).trans hR, continuous_rescaledRadialBSpline2D l c,
      ⟨fun r ↦ rescaledRadialBSpline2D l c (r : ℂ), fun z ↦ rescaledRadialBSpline2D_eq_of_norm_eq
        l c (by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)])⟩,
      (subset_tsupport _).trans (tsupport_rescaledRadialBSpline2D_subset_ball l hc hR),
      integral_rescaledRadialBSpline2D l hc⟩

private lemma secondOrderRadialBSpline2D_radius_lt {Nm : ℕ} (hNm : 1 ≤ Nm) :
    (((1 : ℕ) : ℝ) + 2) / (2 * (3 * (Nm : ℝ))) < 1 / (Nm : ℝ) := by
  have hNm_pos : (0 : ℝ) < (Nm : ℝ) := Nat.cast_pos.mpr hNm
  have heq : (((1 : ℕ) : ℝ) + 2) / (2 * (3 * (Nm : ℝ))) = 1 / (2 * (Nm : ℝ)) := by
    push_cast; field_simp [hNm_pos.ne']; ring
  rw [heq]; exact div_lt_div_of_pos_left one_pos hNm_pos (by linarith)

/-- Closed-support bound for the second-order (`l = 1`, `l + 1 = 2`) rescaled radial B-spline at
scale `c = 3 * Nm` (`1 ≤ Nm`). -/
theorem tsupport_secondOrderRadialBSpline2D_subset_ball {Nm : ℕ} (hNm : 1 ≤ Nm) :
    tsupport (rescaledRadialBSpline2D 1 (3 * (Nm : ℝ))) ⊆ Metric.ball (0 : ℂ) (1 / (Nm : ℝ)) :=
  tsupport_rescaledRadialBSpline2D_subset_ball 1
    (mul_pos three_pos (Nat.cast_pos.mpr hNm)) (secondOrderRadialBSpline2D_radius_lt hNm)

/-- **Instantiation of `IsRadialNormalizedShape` on the second-order radial B-spline** for
Fourier resolution `1 ≤ Nm`. -/
theorem isRadialNormalizedShape_secondOrderRadialBSpline2D {Nm : ℕ} (hNm : 1 ≤ Nm) :
    IsRadialNormalizedShape (1 / (Nm : ℝ)) (rescaledRadialBSpline2D 1 (3 * (Nm : ℝ))) :=
  isRadialNormalizedShape_rescaledRadialBSpline2D 1
    (mul_pos three_pos (Nat.cast_pos.mpr hNm)) (secondOrderRadialBSpline2D_radius_lt hNm)

/-- **Mollified unit-disk Dirichlet problem for the second-order 2D radial B-spline**: for `1 ≤ Nm`
and `S := rescaledRadialBSpline2D 1 (3 * Nm)`, `φ ⋆ S` solves `Δ(φ ⋆ S) = -(ρ ⋆ S)` on the unit
disk with boundary data `f` on the unit circle whenever `ρ` vanishes on `1 - 1 / Nm ≤ ‖z‖`. -/
theorem mollified_dirichlet_problem_secondOrderRadialBSpline2D {Nm : ℕ} (hNm : 1 ≤ Nm)
    {φ ρ f : ℂ → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball (0 : ℂ) (1 + 1 / (Nm : ℝ))))
    (hPoisson : ∀ z ∈ ball (0 : ℂ) (1 + 1 / (Nm : ℝ)), Δ φ z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - 1 / (Nm : ℝ) ≤ ‖z‖ → ρ z = 0)
    (hBC : ∀ z ∈ sphere (0 : ℂ) 1, φ z = f z) :
    (∀ x ∈ ball (0 : ℂ) 1,
        ContDiffAt ℝ 2 (φ ⋆ rescaledRadialBSpline2D 1 (3 * (Nm : ℝ))) x ∧
          Δ (φ ⋆ rescaledRadialBSpline2D 1 (3 * (Nm : ℝ))) x =
            -(ρ ⋆ rescaledRadialBSpline2D 1 (3 * (Nm : ℝ))) x) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, (φ ⋆ rescaledRadialBSpline2D 1 (3 * (Nm : ℝ))) z = f z) :=
  mollified_dirichlet_problem (isRadialNormalizedShape_secondOrderRadialBSpline2D hNm)
    (tsupport_secondOrderRadialBSpline2D_subset_ball hNm) hφ hPoisson hρ_supp hBC

/-- **Harmonic electrostatic energy for the second-order 2D radial B-spline**: for `1 ≤ Nm` and
particles `X : Fin Np → ℂ` in `‖X j‖ ≤ 1 - 1 / Nm`, the harmonic electrostatic energy on the unit
disk reduces to `(q / 2) * ∑ j, ψH (X j)`. -/
theorem harmonic_electrostatic_energy_secondOrderRadialBSpline2D {Nm Np : ℕ} (hNm : 1 ≤ Nm)
    {X : Fin Np → ℂ} {q : ℝ} {φP ρ f φH ψH : ℂ → ℝ}
    (hX : ∀ j : Fin Np, ‖X j‖ ≤ 1 - 1 / (Nm : ℝ))
    (hφP : ContDiffOn ℝ 2 φP (ball (0 : ℂ) (1 + 1 / (Nm : ℝ))))
    (hPoissonP : ∀ z ∈ ball (0 : ℂ) (1 + 1 / (Nm : ℝ)), Δ φP z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - 1 / (Nm : ℝ) ≤ ‖z‖ → ρ z = 0)
    (hφH : HarmonicContOnCl φH (ball (0 : ℂ) 1)) (hψH : HarmonicContOnCl ψH (ball (0 : ℂ) 1))
    (hBCφ : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - φP z)
    (hBCψ : ∀ z ∈ sphere (0 : ℂ) 1,
      ψH z = f z - (φP ⋆ rescaledRadialBSpline2D 1 (3 * (Nm : ℝ))) z) :
    (1 / 2 : ℝ) * ∫ x in ball (0 : ℂ) 1,
        (∑ j : Fin Np, q * rescaledRadialBSpline2D 1 (3 * (Nm : ℝ)) (X j - x)) * φH x =
      (q / 2) * ∑ j : Fin Np, ψH (X j) :=
  harmonic_electrostatic_energy_eq_sum_mollifiedHarmonic hX
    (isRadialNormalizedShape_secondOrderRadialBSpline2D hNm)
    (tsupport_secondOrderRadialBSpline2D_subset_ball hNm) hφP hPoissonP hρ_supp hφH hψH hBCφ hBCψ

end Papers.arxiv_2403_13911

end
