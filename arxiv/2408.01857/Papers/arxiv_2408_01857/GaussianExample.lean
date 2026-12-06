module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Karris, Evangelos A. Nikitopoulos,
   Ioannis G. Kevrekidis, Seungjoon Lee, Alexander Cloninger, "Using Linearized Optimal
   Transport to Predict the Evolution of Stochastic Particle Systems", arXiv:2408.01857,
   https://arxiv.org/abs/2408.01857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01857.FiniteDifferenceEuler
public import Papers.arxiv_2408_01857.WassersteinEulerGlobal
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Diffusion Example and Joint Non-Vacuity Witness (`arXiv:2408.01857`, §3–4)

This module formalizes the isotropic Gaussian diffusion example (`eqn:gaussian-true-vf`,
Remark `L638–650`, `L777–789`, `eqn:gaussian-true-vf-2`, and `L847–851`) of Karris, Nikitopoulos,
Kevrekidis, Lee, and Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of
Stochastic Particle Systems*, `arXiv:2408.01857` (2025-11-16):

1. **Isotropic centered Gaussian curve `gaussianIsoMeasure`**:
   `gaussianIsoMeasure d t` embeds `N(0, t I_d)` into `P₂(EuclideanSpace ℝ (Fin d))`, with
   `gaussianIsoMeasure_def`, `@[simp] coe_gaussianIsoMeasure`, `gaussianIsoMeasure_zero`, and
   `gaussianIsoMeasure_ac_volume` for `t > 0`.
2. **Closed-form Brenier map and finite-difference tangent velocity (`L640–642`, `L849`)**:
   `brenierMap_gaussianIsoMeasure_ae_eq`, `gaussian_fd_vf_ae_eq_of_eq`, `gaussian_fd_vf_ae_eq`,
   `gaussian_true_vf_limit_pointwise`, `gaussian_fd_vf_eLpNorm_sub_eq`, and
   `gaussian_true_vf_limit_L2`.
3. **Full joint non-vacuity witness for `thm:w2-euler-global-error` (`L638–650`)**:
   proves `id_memWassersteinTangentSpace` and `gaussian_euler_nonvacuity_witness`, verifying every
   hypothesis and conclusion of `w2_euler_global_error_of_pos`, `w2_euler_global_error`, and
   `characteristicGlobalFlow_exists_unique` simultaneously on `μ_s = N(0, (t₀ + s) I_d)` for
   `t₀ > 0` and `F(s, ν, x) = (1 / (2 * (t₀ + s))) • x`.
4. **`t₀ = 0` Dirac obstruction (`L646–650`)**:
   `dirac_zero_continuityEquation_obstruction` and
   `not_isContinuityEquation_gaussianIsoMeasure_zero`, showing that any continuity-equation
   solution starting at `δ₀` under a local Carathéodory field stays a point mass
   `δ_{ODE.nonautFlow v 0 T 0 0 t}` and cannot acquire a Lebesgue density in dimension `d ≥ 1`.

## Main declarations

* `Papers.arxiv_2408_01857.hasFiniteMoment_multivariateGaussian`,
  `Papers.arxiv_2408_01857.gaussianIsoMeasure`,
  `Papers.arxiv_2408_01857.coe_gaussianIsoMeasure`,
  `Papers.arxiv_2408_01857.gaussianIsoMeasure_zero`,
  `Papers.arxiv_2408_01857.gaussianIsoMeasure_ac_volume`
* `Papers.arxiv_2408_01857.brenierMap_gaussianIsoMeasure_ae_eq`,
  `Papers.arxiv_2408_01857.gaussian_fd_vf_ae_eq`,
  `Papers.arxiv_2408_01857.gaussian_true_vf_limit_pointwise`,
  `Papers.arxiv_2408_01857.gaussian_fd_vf_eLpNorm_sub_eq`,
  `Papers.arxiv_2408_01857.gaussian_true_vf_limit_L2`
* `Papers.arxiv_2408_01857.id_memWassersteinTangentSpace`,
  `Papers.arxiv_2408_01857.gaussian_euler_nonvacuity_witness`
* `Papers.arxiv_2408_01857.dirac_zero_continuityEquation_obstruction`,
  `Papers.arxiv_2408_01857.not_isContinuityEquation_gaussianIsoMeasure_zero`

## Source correspondence

* `ArXivSubmission20251116.tex` (`L632–671`, `L777–789`, `L847–851`):
  `eqn:gaussian-true-vf`, `eqn:gaussian-true-vf-2`, and the isotropic Gaussian remark.

## Formalization Notes

* `L644`: reports `L₁ = 1/t` instead of the sharp spatial Lipschitz constant `1/(2t)`; both are
  verified in `gaussian_euler_nonvacuity_witness` (`README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01857

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section IsotropicGaussian

private lemma memLp_two_id_multivariateGaussian (d : ℕ) (t : ℝ) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (ProbabilityTheory.multivariateGaussian 0 (t • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
  ProbabilityTheory.IsGaussian.memLp_two_id

private lemma posDef_smul_one {d : ℕ} {t : ℝ} (ht : 0 < t) :
    (t • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  (Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul ht

/-- Every multivariate Gaussian measure has finite second moment (`P₂`). -/
theorem hasFiniteMoment_multivariateGaussian (d : ℕ) (t : ℝ) :
    TauCeti.HasFiniteMoment 2
      (ProbabilityTheory.multivariateGaussian 0 (t • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
  (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : EuclideanSpace ℝ (Fin d)))
    measurable_edist_right.aestronglyMeasurable).2 <|
    (memLp_dist_iff_memLp_edist (x := 0)).1 <| by
      simpa only [dist_zero_right, id_eq] using (memLp_two_id_multivariateGaussian d t).norm

/-- Isotropic centered Gaussian curve `t ↦ N(0, t I_d)` in the quadratic Wasserstein space
`P₂(EuclideanSpace ℝ (Fin d))`. For `t ≤ 0`, `t • 1` fails to be positive semidefinite unless
`t = 0` or `d = 0`, in which case Mathlib's `multivariateGaussian` defaults to `δ₀`. -/
@[nolint defsWithUnderscore]
def gaussianIsoMeasure (d : ℕ) (t : ℝ) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.WassersteinSpace.mk
    ⟨ProbabilityTheory.multivariateGaussian 0 (t • (1 : Matrix (Fin d) (Fin d) ℝ)),
      inferInstance⟩
    (by simpa only [ProbabilityMeasure.coe_mk] using hasFiniteMoment_multivariateGaussian d t)

/-- Definitional unfolding of `gaussianIsoMeasure`. -/
theorem gaussianIsoMeasure_def (d : ℕ) (t : ℝ) :
    gaussianIsoMeasure d t =
      TauCeti.WassersteinSpace.mk
        ⟨ProbabilityTheory.multivariateGaussian 0 (t • (1 : Matrix (Fin d) (Fin d) ℝ)),
          inferInstance⟩
        (by simpa only [ProbabilityMeasure.coe_mk] using
          hasFiniteMoment_multivariateGaussian d t) := by
  rfl

/-- Underlying Borel measure of `gaussianIsoMeasure d t` (`N(0, t I_d)`). -/
@[simp]
theorem coe_gaussianIsoMeasure (d : ℕ) (t : ℝ) :
    ((gaussianIsoMeasure d t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      ProbabilityTheory.multivariateGaussian 0 (t • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [gaussianIsoMeasure_def]
  exact (congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_mk _ _)).trans (ProbabilityMeasure.coe_mk _ _)

/-- At `t = 0`, `gaussianIsoMeasure d 0` is the Dirac mass `δ₀` (`L638`, `L646–647`). -/
theorem gaussianIsoMeasure_zero (d : ℕ) :
    ((gaussianIsoMeasure d 0 : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac 0 := by
  rw [coe_gaussianIsoMeasure, zero_smul, TauCeti.Probability.multivariateGaussian_zero_right]

/-- For `t > 0`, `gaussianIsoMeasure d t` is absolutely continuous with respect to Lebesgue
measure `volume` on `EuclideanSpace ℝ (Fin d)`. -/
theorem gaussianIsoMeasure_ac_volume (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ((gaussianIsoMeasure d t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) ≪ volume := by
  rw [coe_gaussianIsoMeasure,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one ht)]
  exact withDensity_absolutelyContinuous _ _

end IsotropicGaussian

section BrenierAndFiniteDifference

private lemma convex_epigraph_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {p : E × ℝ | (((c / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal)) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  have hnorm :
      ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
    have hdiff :
        a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 - ‖a • p.1 + b • q.1‖ ^ 2 =
          a * b * ‖p.1 - q.1‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right,
        ← one_mul (a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2), ← hab]
      ring
    have hnonneg : 0 ≤ a * b * ‖p.1 - q.1‖ ^ 2 := by positivity
    linarith
  have hmul : c / 2 * ‖a • p.1 + b • q.1‖ ^ 2 ≤
      c / 2 * (a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hnorm (by positivity)
  nlinarith

/-- **Closed-form Brenier map between centered isotropic Gaussians** (`L640–641`):
for `t > 0` and `s > 0`, `brenierMap (gaussianIsoMeasure d t) (gaussianIsoMeasure d s)` equals
`x ↦ √(s / t) • x` almost everywhere with respect to `gaussianIsoMeasure d t`. -/
theorem brenierMap_gaussianIsoMeasure_ae_eq (d : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    brenierMap (gaussianIsoMeasure d t) (gaussianIsoMeasure d s) =ᵐ[
      ((gaussianIsoMeasure d t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ Real.sqrt (s / t) • x := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : ℝ := Real.sqrt (s / t)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  let u : E → EReal := fun x ↦ (((c / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
  have hgrad_eq : (∇ fun x' : E ↦ (u x').toReal) = fun x ↦ c • x := by
    ext1 x
    have hfn : (fun x' : E ↦ (u x').toReal) = fun y ↦ c / 2 * ‖y‖ ^ 2 + 0 := by
      ext y; simp only [u, EReal.toReal_coe, add_zero]
    rw [hfn, TauCeti.gradient_mul_norm_sq_add c 0 x]
  have hlaw : HasLaw (∇ fun x' : E ↦ (u x').toReal)
      ((gaussianIsoMeasure d s : ProbabilityMeasure E) : Measure E)
      ((gaussianIsoMeasure d t : ProbabilityMeasure E) : Measure E) := by
    rw [hgrad_eq]
    refine ⟨(continuous_const_smul c).measurable.aemeasurable, ?_⟩
    rw [coe_gaussianIsoMeasure, coe_gaussianIsoMeasure]
    have hpush := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : E) (posDef_smul_one ht).posSemidef (0 : E) c
    have hcov : c ^ 2 • (t • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        s • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [smul_smul, Real.sq_sqrt (div_nonneg hs.le ht.le), div_mul_cancel₀ s ht.ne']
    simpa only [zero_add, smul_zero, hcov] using hpush
  have hdiff : ∀ᵐ x ∂((gaussianIsoMeasure d t : ProbabilityMeasure E) : Measure E),
      u x ≠ ⊤ ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x := by
    refine .of_forall fun x ↦ ⟨EReal.coe_ne_top _, ?_⟩
    have hfn : (fun x' : E ↦ (u x').toReal) = fun y ↦ c / 2 * ‖y‖ ^ 2 + 0 := by
      ext y; simp only [u, EReal.toReal_coe, add_zero]
    rw [hfn]
    exact (TauCeti.hasGradientAt_mul_norm_sq_add c 0 x).differentiableAt
  have hopt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((gaussianIsoMeasure d t : ProbabilityMeasure E) : Measure E)
      ((gaussianIsoMeasure d s : ProbabilityMeasure E) : Measure E)
      (fun x ↦ c • x) := by
    rw [← hgrad_eq]
    exact TauCeti.isKantorovichOptimalTransportMap_gradient
      (by simpa only [coe_gaussianIsoMeasure] using memLp_two_id_multivariateGaussian d t)
      (by simpa only [coe_gaussianIsoMeasure] using memLp_two_id_multivariateGaussian d s)
      (convex_epigraph_half_norm_sq hc) (fun _ ↦ EReal.coe_ne_bot _) hdiff hlaw
  exact (brenierMap_ae_eq_of_ac (gaussianIsoMeasure d t) (gaussianIsoMeasure d s)
    (gaussianIsoMeasure_ac_volume d ht) hopt).symm

/-- **Exact finite-difference Gaussian velocity field** (`eqn:gaussian-true-vf`, `L849`) for
any oracle satisfying `oracle h t (gaussianIsoMeasure d t) = gaussianIsoMeasure d (t + h)`. -/
theorem gaussian_fd_vf_ae_eq_of_eq (d : ℕ)
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    {t h : ℝ} (ht : 0 < t) (hth : 0 < t + h)
    (horacle : oracle h t (gaussianIsoMeasure d t) = gaussianIsoMeasure d (t + h)) :
    eulerApproxFDVF oracle h t (gaussianIsoMeasure d t) =ᵐ[
      ((gaussianIsoMeasure d t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ((Real.sqrt ((t + h) / t) - 1) / h) • x := by
  filter_upwards [brenierMap_gaussianIsoMeasure_ae_eq d ht hth] with x hx
  rw [eulerApproxFDVF_apply, horacle, hx]
  calc h⁻¹ • (Real.sqrt ((t + h) / t) • x - x)
      = h⁻¹ • ((Real.sqrt ((t + h) / t) - 1) • x) := by rw [sub_smul, one_smul]
    _ = (h⁻¹ * (Real.sqrt ((t + h) / t) - 1)) • x := by rw [smul_smul]
    _ = ((Real.sqrt ((t + h) / t) - 1) / h) • x := by rw [← div_eq_inv_mul]

/-- **Explicit finite-difference Gaussian tangent field** (`L849`) for the exact time-shift
oracle `(h, s, _) ↦ gaussianIsoMeasure d (s + h)`. -/
theorem gaussian_fd_vf_ae_eq (d : ℕ) {t h : ℝ} (ht : 0 < t) (_hh : h ≠ 0) (hth : 0 < t + h) :
    eulerApproxFDVF (fun h s _ ↦ gaussianIsoMeasure d (s + h)) h t (gaussianIsoMeasure d t) =ᵐ[
      ((gaussianIsoMeasure d t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ((Real.sqrt ((t + h) / t) - 1) / h) • x :=
  gaussian_fd_vf_ae_eq_of_eq d (fun h s _ ↦ gaussianIsoMeasure d (s + h)) ht hth rfl

private lemma tendsto_gaussian_fd_scalar {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h ↦ (Real.sqrt ((t + h) / t) - 1) / h) (𝓝[≠] 0) (𝓝 (1 / (2 * t))) := by
  let f : ℝ → ℝ := fun h ↦ Real.sqrt ((t + h) / t)
  have hf_inner : HasDerivAt (fun h ↦ (t + h) / t) (1 / t) 0 := by
    simpa only [zero_add] using ((hasDerivAt_id' (0 : ℝ)).const_add t).div_const t
  have hf_sqrt : HasDerivAt f ((1 / t) / (2 * Real.sqrt ((t + 0) / t))) 0 :=
    hf_inner.sqrt (by simp [ht.ne'])
  have hderiv_val : (1 / t) / (2 * Real.sqrt ((t + 0) / t)) = 1 / (2 * t) := by
    have hsq : Real.sqrt ((t + 0) / t) = 1 := by simp [div_self ht.ne']
    rw [hsq]
    ring
  rw [hderiv_val] at hf_sqrt
  have hslope := hasDerivAt_iff_tendsto_slope.1 hf_sqrt
  refine hslope.congr fun h ↦ ?_
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, f, add_zero, div_eq_inv_mul]
  rw [inv_mul_cancel₀ ht.ne', Real.sqrt_one]

/-- **Pointwise convergence of the Gaussian finite-difference velocity** (`eqn:gaussian-true-vf`,
`eqn:gaussian-true-vf-2`, L641 & L784): as `h → 0` (`h ≠ 0`),
`((√((t + h) / t) - 1) / h) • x → (1 / (2 * t)) • x`. -/
theorem gaussian_true_vf_limit_pointwise {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun h ↦ ((Real.sqrt ((t + h) / t) - 1) / h) • x)
      (𝓝[≠] 0) (𝓝 ((1 / (2 * t)) • x)) :=
  (tendsto_gaussian_fd_scalar ht).smul_const x

/-- **Closed-form `L²` approximation error** (`L851`) of the Gaussian finite-difference velocity
against `x ↦ (1 / (2 * t)) • x` with respect to any `ν ∈ P₂(E)`. -/
theorem gaussian_fd_vf_eLpNorm_sub_eq (d : ℕ) {t h : ℝ}
    (ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    eLpNorm (fun x ↦ ((Real.sqrt ((t + h) / t) - 1) / h) • x - (1 / (2 * t)) • x) 2
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) =
      ‖(Real.sqrt ((t + h) / t) - 1) / h - 1 / (2 * t)‖ₑ *
        eLpNorm (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
          ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d))) := by
  let c : ℝ := (Real.sqrt ((t + h) / t) - 1) / h - 1 / (2 * t)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((Real.sqrt ((t + h) / t) - 1) / h) • x - (1 / (2 * t)) • x) =
      c • (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    ext x
    simp [c, sub_smul]
  rw [heq, eLpNorm_const_smul]

/-- **`L²(gaussianIsoMeasure d t)` convergence of the Gaussian finite-difference velocity**
(`L641`, `L784`, `L849–851`): whenever `oracle h t (gaussianIsoMeasure d t) = gaussianIsoMeasure d
(t + h)` for `h ≠ 0` near `0`, `‖v_t^h - (1 / (2 * t)) • id‖_{L²(μ_t)} → 0` (both in `eLpNorm`
and in `ℝ`). -/
theorem gaussian_true_vf_limit_L2 (d : ℕ) {t : ℝ} (ht : 0 < t)
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (horacle : ∀ᶠ h in 𝓝[≠] 0,
      oracle h t (gaussianIsoMeasure d t) = gaussianIsoMeasure d (t + h)) :
    Tendsto (fun h ↦ eLpNorm
        (fun x ↦ eulerApproxFDVF oracle h t (gaussianIsoMeasure d t) x - (1 / (2 * t)) • x) 2
        ((gaussianIsoMeasure d t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))))
        (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun h ↦ (eLpNorm
        (fun x ↦ eulerApproxFDVF oracle h t (gaussianIsoMeasure d t) x - (1 / (2 * t)) • x) 2
        ((gaussianIsoMeasure d t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal)
        (𝓝[≠] 0) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μt : Measure E := ((gaussianIsoMeasure d t : ProbabilityMeasure E) : Measure E)
  have hid_ne : eLpNorm (id : E → E) 2 μt ≠ (∞ : ℝ≥0∞) := by
    dsimp only [μt]
    rw [coe_gaussianIsoMeasure]
    exact (memLp_two_id_multivariateGaussian d t).eLpNorm_ne_top
  have hscalar : Tendsto (fun h ↦ (Real.sqrt ((t + h) / t) - 1) / h - 1 / (2 * t))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_gaussian_fd_scalar ht).sub_const (1 / (2 * t))
  have hen : Tendsto (fun h ↦ ‖(Real.sqrt ((t + h) / t) - 1) / h - 1 / (2 * t)‖ₑ *
      eLpNorm (id : E → E) 2 μt) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ‖(0 : ℝ)‖ₑ * eLpNorm (id : E → E) 2 μt := by simp
    rw [h0]
    exact ENNReal.Tendsto.mul_const ((continuous_eNorm.tendsto 0).comp hscalar) (Or.inr hid_ne)
  have hpos_ev : ∀ᶠ h in 𝓝[≠] 0, 0 < t + h := by
    have hcont : Continuous fun h : ℝ ↦ t + h := continuous_const.add continuous_id
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually
      (Ioi_mem_nhds (by linarith))
  have hl2 : Tendsto (fun h ↦ eLpNorm
      (fun x ↦ eulerApproxFDVF oracle h t (gaussianIsoMeasure d t) x - (1 / (2 * t)) • x) 2 μt)
      (𝓝[≠] 0) (𝓝 0) := by
    refine hen.congr' ?_
    filter_upwards [horacle, hpos_ev] with h hh hth
    have hfd := gaussian_fd_vf_ae_eq_of_eq d oracle ht hth hh
    have hcongr : eLpNorm
        (fun x ↦ eulerApproxFDVF oracle h t (gaussianIsoMeasure d t) x - (1 / (2 * t)) • x) 2 μt =
        eLpNorm (fun x ↦ ((Real.sqrt ((t + h) / t) - 1) / h) • x - (1 / (2 * t)) • x) 2 μt :=
      eLpNorm_congr_ae (hfd.symm.mono fun x hx ↦ by simp only [hx])
    rw [hcongr, gaussian_fd_vf_eLpNorm_sub_eq d (gaussianIsoMeasure d t)]
  refine ⟨hl2, ?_⟩
  have htoReal : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto
  exact htoReal.comp hl2

end BrenierAndFiniteDifference

section NonVacuityWitness

private lemma eLpNorm_two_sq_eq_lintegral {E : Type*} [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → E}
    (hw : AEStronglyMeasurable w μ) :
    eLpNorm w 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num), ENNReal.rpow_one]

private lemma id_memWassersteinTangentSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : TauCeti.WassersteinSpace 2 E) :
    MeasureTheory.MemWassersteinTangentSpace
      ((ν : ProbabilityMeasure E) : Measure E) id := by
  let μ : Measure E := ((ν : ProbabilityMeasure E) : Measure E)
  have hid : MemLp (id : E → E) 2 μ := ν.hasFiniteMoment.memLp_id
  rw [MeasureTheory.memWassersteinTangentSpace_iff hid]
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hDχ : Continuous (∇ χ) := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hDχ_cs : HasCompactSupport (∇ χ) :=
    (χ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
  obtain ⟨D, hD⟩ := hDχ.bounded_above_of_compact_support hDχ_cs
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let s (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hs0 (n : ℕ) : 0 < s n := by positivity
  let φ (n : ℕ) (x : E) : ℝ := χ (s n • x) * (‖x‖ ^ 2 / 2)
  have hφ_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ n) :=
    (χ.contDiff.comp (contDiff_id.const_smul (s n))).mul ((contDiff_norm_sq ℝ).div_const 2)
  have hφ_cs (n : ℕ) : HasCompactSupport (φ n) :=
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (s n) (hs0 n).ne')).mul_right
  have hgrad (n : ℕ) (x : E) :
      ∇ (φ n) x = χ (s n • x) • x + (‖x‖ ^ 2 / 2) • (s n • ∇ χ (s n • x)) := by
    refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
    have h1 := ((χ.contDiff (n := 1)).differentiable one_ne_zero (s n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (s n))
    have h2 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 / 2) (InnerProductSpace.toDual ℝ E x) x := by
      have hq := (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x).hasFDerivAt
      simpa only [one_div, add_zero, one_smul, mul_comm (2 : ℝ)⁻¹] using
        hq.congr_of_eventuallyEq (.of_forall fun y ↦ by ring)
    refine (h1.mul h2).congr_fderiv ?_
    ext y
    simp [gradient, InnerProductSpace.toDual_apply_apply, mul_comm]
  have hmem (n : ℕ) : MemLp (∇ (φ n)) 2 μ :=
    (hφ_cs n).memLp_gradient ((hφ_cd n).of_le (by simp))
  let g (n : ℕ) : Lp E 2 μ := (hmem n).toLp (∇ (φ n))
  refine (TauCeti.isClosed_wassersteinTangentSpace μ).mem_of_tendsto (b := atTop) (f := g) ?_
    (Eventually.of_forall fun n ↦
      TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hφ_cd n) (hφ_cs n) (hmem n))
  have hbound (n : ℕ) (x : E) : ‖∇ (φ n) x - x‖ ≤ (2 + D) * ‖x‖ := by
    rw [hgrad]
    have h1 : ‖χ (s n • x) • x - x‖ ≤ 2 * ‖x‖ := calc
      ‖χ (s n • x) • x - x‖ ≤ ‖χ (s n • x) • x‖ + ‖x‖ := norm_sub_le _ _
      _ = |χ (s n • x)| * ‖x‖ + ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖x‖ + ‖x‖ := by gcongr; exact (abs_of_nonneg χ.nonneg).trans_le χ.le_one
      _ = 2 * ‖x‖ := by ring
    have h2 : ‖(‖x‖ ^ 2 / 2) • (s n • ∇ χ (s n • x))‖ ≤ D * ‖x‖ := by
      by_cases hx : s n • x ∈ Metric.closedBall (0 : E) 2
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (hs0 n).le] at hx
        calc ‖(‖x‖ ^ 2 / 2) • (s n • ∇ χ (s n • x))‖
            = (‖x‖ ^ 2 / 2) * (s n * ‖∇ χ (s n • x)‖) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
                Real.norm_of_nonneg (hs0 n).le]
          _ = ‖x‖ * ((s n * ‖x‖ / 2) * ‖∇ χ (s n • x)‖) := by ring
          _ ≤ ‖x‖ * ((2 / 2) * D) := by gcongr; exact hD _
          _ = D * ‖x‖ := by ring
      · have hnot : s n • x ∉ tsupport χ := by rwa [χ.tsupport_eq]
        simp only [TauCeti.gradient_of_notMem_tsupport hnot, smul_zero, norm_zero]
        positivity
    calc ‖χ (s n • x) • x + (‖x‖ ^ 2 / 2) • (s n • ∇ χ (s n • x)) - x‖
        = ‖(χ (s n • x) • x - x) + (‖x‖ ^ 2 / 2) • (s n • ∇ χ (s n • x))‖ := by
          congr 1; abel
      _ ≤ 2 * ‖x‖ + D * ‖x‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (2 + D) * ‖x‖ := by ring
  have hlim (x : E) : Tendsto (fun n ↦ ‖∇ (φ n) x - x‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ‖x‖)] with n hn
    have hlt : s n * ‖x‖ < 1 := by
      have h1 : ‖x‖ < (n : ℝ) + 1 := by linarith [Nat.lt_of_ceil_lt hn]
      simpa [s, inv_mul_lt_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)] using h1
    have hball : s n • x ∈ Metric.ball (0 : E) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (hs0 n).le] using hlt
    have hev : χ =ᶠ[𝓝 (s n • x)] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds hball) fun _ hy ↦
        χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    rw [hgrad, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hball)]
    simp [gradient, hev.fderiv_eq]
  have hsq_int : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hid.aestronglyMeasurable).mp hid
  have hint_tendsto : Tendsto (fun n ↦ ∫ x, ‖∇ (φ n) x - x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 + D) ^ 2 * ‖x‖ ^ 2)
      (fun n ↦ ((hmem n).aestronglyMeasurable.sub hid.aestronglyMeasurable).norm.pow 2)
      (hsq_int.const_mul _) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ hlim)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound n x) 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq (n : ℕ) :
      ‖g n - hid.toLp id‖ ^ 2 = ∫ x, ‖∇ (φ n) x - x‖ ^ 2 ∂μ := by
    have hsub : ((g n - hid.toLp id : Lp E 2 μ) : E → E) =ᵐ[μ] fun x ↦ ∇ (φ n) x - x := by
      filter_upwards [Lp.coeFn_sub (g n) (hid.toLp id), (hmem n).coeFn_toLp,
        hid.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, id_eq]
    have hsub_meas : AEStronglyMeasurable (fun x ↦ ∇ (φ n) x - x) μ :=
      (hmem n).aestronglyMeasurable.sub hid.aestronglyMeasurable
    have hlint : ∫⁻ x, ‖∇ (φ n) x - x‖ₑ ^ (2 : ℝ) ∂μ =
        ∫⁻ x, ENNReal.ofReal (‖∇ (φ n) x - x‖ ^ 2) ∂μ := lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [Lp.norm_def, eLpNorm_congr_ae hsub, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast,
      Nat.cast_ofNat, eLpNorm_two_sq_eq_lintegral hsub_meas, hlint,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hsub_meas.norm.pow 2)]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (by simpa only [hnorm_sq] using hint_tendsto :
      Tendsto (fun n ↦ ‖g n - hid.toLp id‖ ^ 2) atTop (𝓝 0))
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- **Full joint non-vacuity witness for `thm:w2-euler-global-error` (`L638–650`)**:
for any dimension `d : ℕ`, initial time `t₀ > 0`, and horizon `T > 0`, setting
`μ s := gaussianIsoMeasure d (t₀ + s)`, `F s _ x := (1 / (2 * (t₀ + s))) • x`,
`L₁ := 1 / (2 * t₀)` (the sharp Lipschitz bound, which also implies the Remark `L644` bound
`1 / t₀`), and `L₂ := 0`: all hypotheses and conclusions of `w2_euler_global_error_of_pos`,
`w2_euler_global_error`, and `characteristicGlobalFlow_exists_unique` hold jointly, and
`characteristicGlobalFlow` evaluates to `√((t₀ + s) / t₀) • x`. -/
theorem gaussian_euler_nonvacuity_witness (d : ℕ) {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : 0 < T) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : ℝ → TauCeti.WassersteinSpace 2 E := fun s ↦ gaussianIsoMeasure d (t₀ + s)
    let F : ℝ → TauCeti.WassersteinSpace 2 E → E → E := fun s _ x ↦ (1 / (2 * (t₀ + s))) • x
    let L₁ : ℝ := 1 / (2 * t₀)
    let L₂ : ℝ := 0
    ∃ (hL₁ : 0 ≤ L₁)
      (hF_lip₁ : ∀ s ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F s ν x₁ - F s ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
      (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ F s (μ s) x) (Icc 0 T ×ˢ univ)),
      0 ≤ L₂ ∧
      0 < L₁ + L₂ ∧
      (∀ s ∈ Icc 0 T, ∀ ν : TauCeti.WassersteinSpace 2 E,
        MeasureTheory.MemWassersteinTangentSpace ((ν : ProbabilityMeasure E) : Measure E)
          (F s ν)) ∧
      (∀ s ∈ Icc 0 T, ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 2 E,
        (eLpNorm (fun x ↦ F s ν₁ x - F s ν₂ x) 2
          ((ν₁ : ProbabilityMeasure E) : Measure E)).toReal ≤ L₂ * dist ν₁ ν₂) ∧
      AbsolutelyContinuousOnInterval μ 0 T ∧
      TauCeti.IsContinuityEquation (fun s ↦ ((μ s : ProbabilityMeasure E) : Measure E))
        (fun s x ↦ F s (μ s) x) 0 T ∧
      Integrable (fun x ↦ ⨆ r : Icc 0 T,
        ‖iteratedDerivWithin 2
          (fun s ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 s x)
          (Icc 0 T) r‖ ^ 2)
        ((μ 0 : ProbabilityMeasure E) : Measure E) ∧
      (∀ s ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F s ν x₁ - F s ν x₂‖ ≤ (1 / t₀) * ‖x₁ - x₂‖) ∧
      (∀ s ∈ Icc 0 T, ∀ x : E,
        characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 s x =
          Real.sqrt ((t₀ + s) / t₀) • x) ∧
      (∀ x : E, ∃ γ : ℝ → E, γ 0 = x ∧ ContDiffOn ℝ 2 γ (Icc 0 T) ∧
        (∀ s ∈ Icc 0 T, HasDerivWithinAt γ (F s (μ s) (γ s)) (Icc 0 T) s) ∧
        ∀ η : ℝ → E, η 0 = x → ContinuousOn η (Icc 0 T) →
          (∀ s ∈ Icc 0 T, HasDerivWithinAt η (F s (μ s) (η s)) (Icc 0 T) s) →
          EqOn η γ (Icc 0 T)) ∧
      (∀ {H : ℝ}, 0 < H → ∀ n : ℕ, (n : ℝ) * H ≤ T →
        let M : ℝ := Real.sqrt (∫ x, ⨆ r : Icc 0 T,
          ‖iteratedDerivWithin 2
            (fun s ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 s x)
            (Icc 0 T) r‖ ^ 2
          ∂((μ 0 : ProbabilityMeasure E) : Measure E))
        dist (wassersteinEulerSeq F H (μ 0) n) (μ ((n : ℝ) * H)) ≤
          (H * M / (2 * (L₁ + L₂))) * (Real.exp ((n : ℝ) * H * (L₁ + L₂)) - 1) ∧
        dist (wassersteinEulerSeq F H (μ 0) n) (μ ((n : ℝ) * H)) ≤
          if L₁ + L₂ = 0 then (n : ℝ) * H ^ 2 * M / 2
          else (H * M / (2 * (L₁ + L₂))) * (Real.exp ((n : ℝ) * H * (L₁ + L₂)) - 1)) := by
  intro E μ F L₁ L₂
  have hL₁ : 0 ≤ L₁ := by positivity
  have hL₂ : 0 ≤ L₂ := le_rfl
  have hL_pos : 0 < L₁ + L₂ := by positivity
  have htan : ∀ s ∈ Icc 0 T, ∀ ν : TauCeti.WassersteinSpace 2 E,
      MeasureTheory.MemWassersteinTangentSpace ((ν : ProbabilityMeasure E) : Measure E)
        (F s ν) := by
    intro s _ ν
    simpa only [F, Pi.smul_def, id_eq] using
      (id_memWassersteinTangentSpace ν).smul (1 / (2 * (t₀ + s)))
  have hF_lip₁ : ∀ s ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F s ν x₁ - F s ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖ := by
    intro s hs ν x₁ x₂
    have hs0 : 0 ≤ s := hs.1
    have hts : 0 < t₀ + s := by linarith
    have hc_le : 1 / (2 * (t₀ + s)) ≤ L₁ := by
      dsimp only [L₁]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp only [F]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
  have hF_lip_paper :
      ∀ s ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F s ν x₁ - F s ν x₂‖ ≤ (1 / t₀) * ‖x₁ - x₂‖ := by
    intro s hs ν x₁ x₂
    have h1 : L₁ ≤ 1 / t₀ := by
      dsimp only [L₁]
      exact one_div_le_one_div_of_le ht₀ (by linarith)
    exact (hF_lip₁ s hs ν x₁ x₂).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hF_lip₂ : ∀ s ∈ Icc 0 T, ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 2 E,
      (eLpNorm (fun x ↦ F s ν₁ x - F s ν₂ x) 2
        ((ν₁ : ProbabilityMeasure E) : Measure E)).toReal ≤ L₂ * dist ν₁ ν₂ := by
    intro s _ ν₁ ν₂
    simp [F, L₂]
  let P₀ : TauCeti.WassersteinSpace 2 E := gaussianIsoMeasure d 1
  have hP₀_mem : MemLp (id : E → E) 2 ((P₀ : ProbabilityMeasure E) : Measure E) :=
    P₀.hasFiniteMoment.memLp_id
  have hP₀_map (s : ℝ) (hs : 0 ≤ s) :
      ((μ s : ProbabilityMeasure E) : Measure E) =
        ((P₀ : ProbabilityMeasure E) : Measure E).map (fun x ↦ Real.sqrt (t₀ + s) • x) := by
    have hts : 0 < t₀ + s := by linarith
    dsimp only [μ, P₀]
    rw [coe_gaussianIsoMeasure, coe_gaussianIsoMeasure]
    have hpush := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : E) (posDef_smul_one zero_lt_one).posSemidef (0 : E) (Real.sqrt (t₀ + s))
    have hcov : Real.sqrt (t₀ + s) ^ 2 • ((1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (t₀ + s) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [one_smul, Real.sq_sqrt hts.le]
    simpa only [zero_add, smul_zero, hcov] using hpush.symm
  let Cnorm : ℝ := Real.sqrt (∫ x : E, ‖x‖ ^ 2 ∂((P₀ : ProbabilityMeasure E) : Measure E))
  have hCnorm0 : 0 ≤ Cnorm := Real.sqrt_nonneg _
  have hdist_le {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      dist (μ a) (μ b) ≤ (Cnorm / (2 * Real.sqrt t₀)) * dist a b := by
    have hTa : MemLp (fun x : E ↦ Real.sqrt (t₀ + a) • x) 2
        ((P₀ : ProbabilityMeasure E) : Measure E) := hP₀_mem.const_smul (Real.sqrt (t₀ + a))
    have hTb : MemLp (fun x : E ↦ Real.sqrt (t₀ + b) • x) 2
        ((P₀ : ProbabilityMeasure E) : Measure E) := hP₀_mem.const_smul (Real.sqrt (t₀ + b))
    have hd1 := dist_map_le_sqrt_integral_sub_sq hTa hTb (hP₀_map a ha.1) (hP₀_map b hb.1)
    have hint_eq :
        ∫ x : E, ‖Real.sqrt (t₀ + a) • x - Real.sqrt (t₀ + b) • x‖ ^ 2
            ∂((P₀ : ProbabilityMeasure E) : Measure E) =
          (Real.sqrt (t₀ + a) - Real.sqrt (t₀ + b)) ^ 2 *
            ∫ x : E, ‖x‖ ^ 2 ∂((P₀ : ProbabilityMeasure E) : Measure E) := by
      have hfn : (fun x : E ↦ ‖Real.sqrt (t₀ + a) • x - Real.sqrt (t₀ + b) • x‖ ^ 2) =
          fun x ↦ (Real.sqrt (t₀ + a) - Real.sqrt (t₀ + b)) ^ 2 * ‖x‖ ^ 2 := by
        ext x
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hfn, integral_const_mul]
    rw [hint_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at hd1
    have hsqrt_lip :
        |Real.sqrt (t₀ + a) - Real.sqrt (t₀ + b)| ≤ |a - b| / (2 * Real.sqrt t₀) := by
      have hsqa : Real.sqrt (t₀ + a) ^ 2 = t₀ + a := Real.sq_sqrt (by linarith [ha.1])
      have hsqb : Real.sqrt (t₀ + b) ^ 2 = t₀ + b := Real.sq_sqrt (by linarith [hb.1])
      have hsum_ge : 2 * Real.sqrt t₀ ≤ Real.sqrt (t₀ + a) + Real.sqrt (t₀ + b) :=
        by linarith [Real.sqrt_le_sqrt (show t₀ ≤ t₀ + a by linarith [ha.1]),
          Real.sqrt_le_sqrt (show t₀ ≤ t₀ + b by linarith [hb.1])]
      have hsum_pos : 0 < Real.sqrt (t₀ + a) + Real.sqrt (t₀ + b) :=
        lt_of_lt_of_le (by positivity) hsum_ge
      have hmul : (Real.sqrt (t₀ + a) - Real.sqrt (t₀ + b)) *
          (Real.sqrt (t₀ + a) + Real.sqrt (t₀ + b)) = a - b := by nlinarith
      have habs : |Real.sqrt (t₀ + a) - Real.sqrt (t₀ + b)| *
          (Real.sqrt (t₀ + a) + Real.sqrt (t₀ + b)) = |a - b| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul, hmul]
      calc |Real.sqrt (t₀ + a) - Real.sqrt (t₀ + b)|
          = |a - b| / (Real.sqrt (t₀ + a) + Real.sqrt (t₀ + b)) :=
            eq_div_of_mul_eq hsum_pos.ne' habs
        _ ≤ |a - b| / (2 * Real.sqrt t₀) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsum_ge
    calc dist (μ a) (μ b)
        ≤ |Real.sqrt (t₀ + a) - Real.sqrt (t₀ + b)| * Cnorm := hd1
      _ ≤ (|a - b| / (2 * Real.sqrt t₀)) * Cnorm :=
          mul_le_mul_of_nonneg_right hsqrt_lip hCnorm0
      _ = (Cnorm / (2 * Real.sqrt t₀)) * dist a b := by rw [Real.dist_eq]; ring
  have hμ : AbsolutelyContinuousOnInterval μ 0 T := by
    let K : ℝ≥0 := ⟨Cnorm / (2 * Real.sqrt t₀), by positivity⟩
    have hLip : LipschitzOnWith K μ (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ hdist_le ha hb
    exact hLip.absolutelyContinuousOnInterval
  have hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ F s (μ s) x) (Icc 0 T ×ˢ univ) := by
    have heq : (Function.uncurry fun s x ↦ F s (μ s) x) =
        fun p : ℝ × E ↦ (1 / (2 * (t₀ + p.1))) • p.2 := rfl
    rw [heq]
    have hs_cd : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ 1 / (2 * (t₀ + p.1))) (Icc 0 T ×ˢ univ) :=
      contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_fst))
        fun p hp ↦ by linarith [hp.1.1]
    exact hs_cd.smul (contDiff_snd.contDiffOn)
  let φ : ℝ → ℝ := fun s ↦ Real.sqrt ((t₀ + s) / t₀)
  have hφ_cd : ContDiffOn ℝ 2 φ (Icc 0 T) := by
    have hfrac : ContDiffOn ℝ 2 (fun s : ℝ ↦ (t₀ + s) / t₀) (Icc 0 T) :=
      (contDiffOn_const.add contDiffOn_id).div_const t₀
    exact hfrac.sqrt fun s hs ↦ ne_of_gt (div_pos (by linarith [hs.1]) ht₀)
  have hφ_deriv {s : ℝ} (hs : 0 ≤ s) :
      HasDerivAt φ (Real.sqrt ((t₀ + s) / t₀) / (2 * (t₀ + s))) s := by
    have h1 : HasDerivAt (fun r ↦ (t₀ + r) / t₀) (1 / t₀) s := by
      simpa only [one_div] using ((hasDerivAt_id' s).const_add t₀).div_const t₀
    have h2 := h1.sqrt (ne_of_gt (div_pos (by linarith) ht₀))
    refine h2.congr_deriv ?_
    have hsqrt_pos : 0 < Real.sqrt ((t₀ + s) / t₀) :=
      Real.sqrt_pos.2 (div_pos (by linarith) ht₀)
    have hsq : Real.sqrt ((t₀ + s) / t₀) ^ 2 = (t₀ + s) / t₀ :=
      Real.sq_sqrt (div_nonneg (by linarith) ht₀.le)
    field_simp [ht₀.ne', hsqrt_pos.ne']
    rw [hsq]
    field_simp [ht₀.ne']
  have hc : TauCeti.IsContinuityEquation (fun s ↦ ((μ s : ProbabilityMeasure E) : Measure E))
      (fun s x ↦ F s (μ s) x) 0 T := by
    let P : Measure E := ((μ 0 : ProbabilityMeasure E) : Measure E)
    let γ : E → ℝ → E := fun x s ↦ φ s • x
    have hγ_cont : Continuous (uncurry γ) :=
      (Real.continuous_sqrt.comp
        ((continuous_const.add continuous_snd).div_const t₀)).smul continuous_fst
    have hv_meas : Measurable (uncurry fun s x ↦ F s (μ s) x) := by
      dsimp only [F, uncurry]
      fun_prop
    have hac_γ : ∀ᵐ x ∂P, AbsolutelyContinuousOnInterval (γ x) 0 T := .of_forall fun x ↦ by
      have hcd : ContDiffOn ℝ 1 (γ x) (uIcc 0 T) := by
        rw [uIcc_of_le hT.le]
        exact (hφ_cd.of_le (by norm_num)).smul contDiffOn_const
      exact hcd.absolutelyContinuousOnInterval
    have hderiv_γ : ∀ᵐ x ∂P, ∀ᵐ s, s ∈ Ioo 0 T → HasDerivAt (γ x) (F s (μ s) (γ x s)) s :=
      .of_forall fun x ↦ .of_forall fun s hs ↦ by
        have hd := (hφ_deriv hs.1.le).smul_const x
        refine hd.congr_deriv ?_
        dsimp only [F, γ, φ]
        rw [smul_smul]
        congr 1
        ring
    have hint_γ : ∫⁻ x, (∫⁻ s in Ioo 0 T, ‖F s (μ s) (γ x s)‖ₑ) ∂P < (∞ : ℝ≥0∞) := by
      let Cv : ℝ := (1 / (2 * t₀)) * Real.sqrt ((t₀ + T) / t₀)
      have hCv0 : 0 ≤ Cv := by positivity
      have hpt (x : E) {s : ℝ} (hs : s ∈ Ioo 0 T) :
          ‖F s (μ s) (γ x s)‖ₑ ≤ ‖Cv‖ₑ * ‖x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : 1 / (2 * (t₀ + s)) ≤ 1 / (2 * t₀) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [hs.1])
        have h2 : φ s ≤ Real.sqrt ((t₀ + T) / t₀) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [hs.2]) ht₀.le)
        have hnorm : ‖F s (μ s) (γ x s)‖ = (1 / (2 * (t₀ + s))) * φ s * ‖x‖ := by
          dsimp only [F, γ]
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith [hs.1])),
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        rw [hnorm, Real.norm_of_nonneg hCv0]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))
          (norm_nonneg _)
      have hint_P : ∫⁻ x, ‖x‖ₑ ∂P < (∞ : ℝ≥0∞) := by
        have hid_int : Integrable (id : E → E) P := by
          dsimp only [P, μ]
          rw [coe_gaussianIsoMeasure, add_zero]
          exact ProbabilityTheory.IsGaussian.integrable_id
        exact hid_int.hasFiniteIntegral
      have hset (x : E) :
          (∫⁻ _ in Ioo 0 T, ‖Cv‖ₑ * ‖x‖ₑ) = (volume (Ioo 0 T) * ‖Cv‖ₑ) * ‖x‖ₑ := by
        rw [setLIntegral_const, mul_comm (‖Cv‖ₑ * ‖x‖ₑ), ← mul_assoc]
      calc ∫⁻ x, (∫⁻ s in Ioo 0 T, ‖F s (μ s) (γ x s)‖ₑ) ∂P
          ≤ ∫⁻ x, (∫⁻ _ in Ioo 0 T, ‖Cv‖ₑ * ‖x‖ₑ) ∂P := by
            refine lintegral_mono fun x ↦ setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
            exact hpt x hs
        _ = (volume (Ioo 0 T) * ‖Cv‖ₑ) * ∫⁻ x, ‖x‖ₑ ∂P := by
            simp_rw [hset]
            rw [lintegral_const_mul' _ _
              (ENNReal.mul_ne_top measure_Ioo_lt_top.ne eNorm_lt_top.ne)]
        _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top
            (ENNReal.mul_lt_top measure_Ioo_lt_top eNorm_lt_top) hint_P
    have hce := TauCeti.isContinuityEquation_map
      P hγ_cont.measurable hv_meas hac_γ hderiv_γ hint_γ
    have hP_map (s : ℝ) (hs : s ∈ Ioo 0 T) :
        P.map (γ · s) = ((μ s : ProbabilityMeasure E) : Measure E) := by
      dsimp only [P, μ, γ, φ]
      rw [coe_gaussianIsoMeasure, coe_gaussianIsoMeasure, add_zero]
      have hpush := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : E) (posDef_smul_one ht₀).posSemidef (0 : E) (Real.sqrt ((t₀ + s) / t₀))
      have hcov : Real.sqrt ((t₀ + s) / t₀) ^ 2 • (t₀ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
          (t₀ + s) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [smul_smul, Real.sq_sqrt (div_nonneg (by linarith [hs.1]) ht₀.le),
          div_mul_cancel₀ (t₀ + s) ht₀.ne']
      simpa only [zero_add, smul_zero, hcov] using hpush
    refine
      { measurable := by
          have heq : (fun s ↦ ((μ s : ProbabilityMeasure E) : Measure E)) =
              fun s ↦ ProbabilityTheory.multivariateGaussian 0
                ((t₀ + s) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
            ext1 s; rw [coe_gaussianIsoMeasure]
          rw [heq]
          exact ProbabilityTheory.measurable_multivariateGaussian.comp
            (measurable_const.prodMk ((measurable_const.add measurable_id).smul measurable_const))
        measurable_velocity := hce.measurable_velocity
        lintegral_measure_univ_lt_top := by
          have h1 : ∀ s, ((μ s : ProbabilityMeasure E) : Measure E) univ = 1 :=
            fun s ↦ measure_univ
          simp_rw [h1, setLIntegral_const, one_mul]
          exact measure_Ioo_lt_top
        lintegral_lintegral_enorm_lt_top := by
          have hcongr : ∫⁻ s in Ioo 0 T, ∫⁻ x, ‖F s (μ s) x‖ₑ ∂((μ s : ProbabilityMeasure E) :
                Measure E) =
              ∫⁻ s in Ioo 0 T, ∫⁻ x, ‖F s (μ s) x‖ₑ ∂P.map (γ · s) :=
            setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hP_map s hs]
          rw [hcongr]
          exact hce.lintegral_lintegral_enorm_lt_top
        integral_integral_fderiv_eq_zero := fun φ_test hφt hφtc hφts ↦ by
          have hcongr : ∫ s in Ioo 0 T, ∫ x, fderiv ℝ φ_test (s, x) (1, F s (μ s) x)
                ∂((μ s : ProbabilityMeasure E) : Measure E) =
              ∫ s in Ioo 0 T, ∫ x, fderiv ℝ φ_test (s, x) (1, F s (μ s) x)
                ∂P.map (γ · s) :=
            setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hP_map s hs]
          rw [hcongr]
          exact hce.integral_integral_fderiv_eq_zero hφt hφtc hφts }
  have hflow_eq (x : E) :
      EqOn (fun s ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 s x)
        (fun s ↦ φ s • x) (Icc 0 T) := by
    let η : ℝ → E := fun s ↦ φ s • x
    have hη_cont : ContinuousOn η (Icc 0 T) :=
      (hφ_cd.continuousOn).smul continuousOn_const
    have hη_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt η (F s (μ s) (η s)) (Icc 0 T) s := by
      intro s hs
      refine ((hφ_deriv hs.1).smul_const x).hasDerivWithinAt.congr_deriv ?_
      dsimp only [F, η, φ]
      rw [smul_smul]
      congr 1
      ring
    have hη0 : η 0 = x := by simp [η, φ, div_self ht₀.ne']
    have heq := eqOn_characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd subset_rfl
      ⟨le_rfl, hT.le⟩ hη_cont hη_deriv
    intro s hs
    simpa only [hη0] using (heq hs).symm
  have hd2_eq (x : E) {r : ℝ} (hr : r ∈ Icc 0 T) :
      iteratedDerivWithin 2
          (fun s ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 s x) (Icc 0 T) r =
        iteratedDerivWithin 2 φ (Icc 0 T) r • x := by
    rw [iteratedDerivWithin_congr (hflow_eq x) hr]
    exact iteratedDerivWithin_smul_const hr (uniqueDiffOn_Icc hT) (hφ_cd r hr) x
  let a : Icc 0 T → ℝ := fun r ↦ ‖iteratedDerivWithin 2 φ (Icc 0 T) r‖ ^ 2
  have ha_cont : Continuous a := by
    have hcd2 : ContinuousOn (iteratedDerivWithin 2 φ (Icc 0 T)) (Icc 0 T) :=
      (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 2)
        (uniqueDiffOn_Icc hT)).1 hφ_cd |>.1 2 le_rfl
    exact (hcd2.domRestrict.norm).pow 2
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
  have ha_bdd : BddAbove (range a) := (isCompact_range ha_cont).bddAbove
  have hsup_eq (x : E) :
      (⨆ r : Icc 0 T, ‖iteratedDerivWithin 2
        (fun s ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 s x)
        (Icc 0 T) r‖ ^ 2) = (⨆ r : Icc 0 T, a r) * ‖x‖ ^ 2 := by
    have hfn : (fun r : Icc 0 T ↦ ‖iteratedDerivWithin 2
        (fun s ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 s x)
        (Icc 0 T) r‖ ^ 2) = fun r ↦ a r * ‖x‖ ^ 2 := by
      ext r
      dsimp only [a]
      rw [hd2_eq x r.2, norm_smul, mul_pow]
    rw [hfn]
    rcases eq_or_lt_of_le (sq_nonneg ‖x‖) with hx0 | hx_pos
    · simp [← hx0]
    · have hbdd_x : BddAbove (range fun r : Icc 0 T ↦ a r * ‖x‖ ^ 2) :=
        ⟨(⨆ r : Icc 0 T, a r) * ‖x‖ ^ 2, by
          rintro _ ⟨r, rfl⟩
          exact mul_le_mul_of_nonneg_right (le_ciSup ha_bdd r) (sq_nonneg _)⟩
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun r ↦ mul_le_mul_of_nonneg_right (le_ciSup ha_bdd r) (sq_nonneg _)
      · rw [← le_div_iff₀ hx_pos]
        refine ciSup_le fun r ↦ (le_div_iff₀ hx_pos).2 (le_ciSup hbdd_x r)
  have hM_int : Integrable (fun x ↦ ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun s ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 s x)
        (Icc 0 T) r‖ ^ 2)
      ((μ 0 : ProbabilityMeasure E) : Measure E) := by
    simp_rw [hsup_eq]
    have hmem0 : MemLp (id : E → E) 2 ((μ 0 : ProbabilityMeasure E) : Measure E) := by
      dsimp only [μ]; rw [coe_gaussianIsoMeasure, add_zero]
      exact memLp_two_id_multivariateGaussian d t₀
    exact ((memLp_two_iff_integrable_sq_norm hmem0.aestronglyMeasurable).mp hmem0).const_mul _
  refine ⟨hL₁, hF_lip₁, hv_cd, hL₂, hL_pos, htan, hF_lip₂, hμ, hc, hM_int, hF_lip_paper,
    fun s hs x ↦ hflow_eq x hs,
    characteristicGlobalFlow_exists_unique hT F hL₁ μ hF_lip₁ hv_cd, ?_⟩
  intro H hH n hn M
  exact ⟨w2_euler_global_error_of_pos hT F hL₁ hL_pos htan hF_lip₁ hF_lip₂ hμ hc hv_cd hM_int
      hH n hn,
    w2_euler_global_error hT F hL₁ hL₂ htan hF_lip₁ hF_lip₂ hμ hc hv_cd hM_int hH n hn⟩

end NonVacuityWitness

section DiracObstruction

/-- **`t₀ = 0` Dirac obstruction (`L646–650`)**: in any dimension `d ≥ 1` (`[NeZero d]`), if an
absolutely continuous curve `μ` in `P₂(EuclideanSpace ℝ (Fin d))` starting at `μ 0 = δ₀` solves
the continuity equation on `(0, T)` with a local Carathéodory vector field `v`, then for every
`t ∈ [0, T]`, `μ t = δ_{ODE.nonautFlow v 0 T 0 0 t}`, so `μ t` cannot be absolutely continuous with
respect to Lebesgue measure `volume`. -/
theorem dirac_zero_continuityEquation_obstruction (d : ℕ) [NeZero d] {T : ℝ} (hT : 0 < T)
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hμ0 : ((μ 0 : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac 0)
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation
      (fun s ↦ ((μ s : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))) v 0 T)
    (hv : ODE.IsLocalCaratheodoryField v 0 T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ((μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac (ODE.nonautFlow v 0 T 0 0 t) ∧
    ¬ (((μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) ≪ volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hrep : ((μ t : ProbabilityMeasure E) : Measure E) =
      Measure.dirac (ODE.nonautFlow v 0 T 0 0 t) := by
    rw [eq_map_nonautFlow_of_isContinuityEquation hT ht hμ hc hv, hμ0, Measure.map_dirac]
  refine ⟨hrep, fun hac ↦ ?_⟩
  have hne : (0 : E) ≠ EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by
    intro h
    have h0 := congrArg (fun z : E ↦ z (0 : Fin d)) h
    simp [EuclideanSpace.single] at h0
  have : Nontrivial E := ⟨⟨0, EuclideanSpace.single 0 1, hne⟩⟩
  have hvol_zero : (volume : Measure E) {ODE.nonautFlow v 0 T 0 0 t} = 0 :=
    measure_singleton (ODE.nonautFlow v 0 T 0 0 t)
  have hdirac_zero := hac hvol_zero
  rw [hrep, Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_of_mem (mem_singleton _), Pi.one_apply] at hdirac_zero
  exact one_ne_zero hdirac_zero

/-- **Corollary (`L646–650`)**: for `d ≥ 1` and `T > 0`, the isotropic Gaussian curve
`s ↦ N(0, s I_d)` starting at `t₀ = 0` (`μ 0 = δ₀`) cannot simultaneously be
`AbsolutelyContinuousOnInterval` on `[0, T]` and satisfy the continuity equation on `(0, T)` with
any local Carathéodory vector field `v`. -/
theorem not_isContinuityEquation_gaussianIsoMeasure_zero (d : ℕ) [NeZero d]
    {T : ℝ} (hT : 0 < T) :
    ¬ ∃ v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      AbsolutelyContinuousOnInterval (gaussianIsoMeasure d) 0 T ∧
      TauCeti.IsContinuityEquation
        (fun s ↦ ((gaussianIsoMeasure d s : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) v 0 T ∧
      ODE.IsLocalCaratheodoryField v 0 T := by
  rintro ⟨v, hμ, hc, hv⟩
  have hobs := (dirac_zero_continuityEquation_obstruction d hT (gaussianIsoMeasure_zero d)
    hμ hc hv (right_mem_Icc.mpr hT.le)).2
  exact hobs (gaussianIsoMeasure_ac_volume d hT)

end DiracObstruction

end Papers.arxiv_2408_01857
