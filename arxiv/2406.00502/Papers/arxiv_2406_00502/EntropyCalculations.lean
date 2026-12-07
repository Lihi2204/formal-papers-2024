module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v3,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Papers.arxiv_2406_00502.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Papers.arxiv_2406_00502.LojasiewiczRates
import Papers.arxiv_2406_00502.SemiFBEuler
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Entropy Calculus, ICNN/Monge JKO Objective, Gibbs KL Free Energy, and Log-Sobolev Convergence

This module formalizes the entropy, Monge-parameterized JKO, Gibbs free-energy, log-Sobolev
inequality, and KL convergence calculations from `arXiv:2406.00502v3`:

1. **Diffeomorphic change of negative entropy and ICNN/Monge JKO objective (Section 5,
   `eq:noideaever`)**: proving `boltzmannEntropy_map_diffeo` for any $C^1$ diffeomorphism $T$ on
   $\mathbb{R}^d$, nonnegativity of $\det \nabla^2 \psi(x)$ for convex $C^2$ potentials $\psi$,
   and `jko_pushforward_boltzmann_objective_eq` rewriting the JKO objective in terms of $\nu$ and
   $-\log \det \nabla^2 \psi(x)$.
2. **Gibbs KL free energy, Log-Sobolev inequality ($\theta = 1/2$), and linear KL convergence
   (`rmk:connectionLojaLSI`, `thm:objKL`)**: relating the Boltzmann-entropy DC objective to
   $\mathrm{KL}(\mu \Vert \mu^*)$ for $\mu^* \propto e^{-(G - H)}$ with exact infimum
   $\mathcal{F}^* = -\log Z$, proving the score-ratio gradient identity and log-Sobolev relative
   Fisher information bound $\mathrm{KL}(\mu \Vert \mu^*) \le \frac{1}{2\alpha}
   \mathrm{FI}(\mu \Vert \mu^*)$, and specializing `objective_lojasiewicz_convergence` to KL
   divergence convergence.

## Main declarations

* `Papers.«arxiv-2406.00502».boltzmannEntropy_map_diffeo`,
  `Papers.«arxiv-2406.00502».det_fderiv_gradient_nonneg_of_convexOn`,
  `Papers.«arxiv-2406.00502».jko_pushforward_boltzmann_objective_eq`
* `Papers.«arxiv-2406.00502».dcObjective_boltzmannEntropy_sub_eq_klDiv`,
  `Papers.«arxiv-2406.00502».dcObjective_boltzmannEntropy_eq_klDiv_sub`,
  `Papers.«arxiv-2406.00502».neg_log_partition_le_dcObjective_boltzmannEntropy`,
  `Papers.«arxiv-2406.00502».isGLB_dcObjective_boltzmannEntropy`,
  `Papers.«arxiv-2406.00502».gradient_log_density_ratio_gibbs`,
  `Papers.«arxiv-2406.00502».klDiv_le_fisherInfo_of_logSobolev`,
  `Papers.«arxiv-2406.00502».kl_objective_lojasiewicz_convergence`

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`): `\label{rmk:connectionLojaLSI}` (lines 417–427),
  `\label{thm:objKL}` remark (lines 438–440), `\label{sect:implementation}` and
  `\label{eq:noideaever}` (lines 461–473).
-/

public section

namespace Papers.arxiv_2406_00502

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology Gradient Manifold RealInnerProductSpace

/-! ### Section 1: Diffeomorphic change of negative entropy and ICNN/Monge JKO objective -/

private lemma diffeo_det_mul_symm_eq_one {d : ℕ}
    (T : Diffeomorph 𝓘(ℝ, EucSpace d) 𝓘(ℝ, EucSpace d) (EucSpace d) (EucSpace d) 1)
    (x : EucSpace d) :
    (fderiv ℝ T.symm (T x)).det * (fderiv ℝ T x).det = 1 := by
  have hT_diff : DifferentiableAt ℝ T x := (T.contDiff.differentiable one_ne_zero) x
  have hTs_diff : DifferentiableAt ℝ T.symm (T x) :=
    (T.symm.contDiff.differentiable one_ne_zero) (T x)
  have hcomp : HasFDerivAt (fun y ↦ T.symm (T y))
      ((fderiv ℝ T.symm (T x)).comp (fderiv ℝ T x)) x :=
    hTs_diff.hasFDerivAt.comp x hT_diff.hasFDerivAt
  have hid : (fun y ↦ T.symm (T y)) = id := funext T.symm_apply_apply
  rw [hid] at hcomp
  have heq : (fderiv ℝ T.symm (T x)).comp (fderiv ℝ T x) = ContinuousLinearMap.id ℝ (EucSpace d) :=
    hcomp.unique (hasFDerivAt_id x)
  have hdet : ((fderiv ℝ T.symm (T x)).comp (fderiv ℝ T x)).det =
      (ContinuousLinearMap.id ℝ (EucSpace d)).det := congrArg ContinuousLinearMap.det heq
  simpa [ContinuousLinearMap.det, LinearMap.det_comp] using hdet

private lemma diffeo_abs_det_pos {d : ℕ}
    (T : Diffeomorph 𝓘(ℝ, EucSpace d) 𝓘(ℝ, EucSpace d) (EucSpace d) (EucSpace d) 1)
    (x : EucSpace d) :
    0 < |(fderiv ℝ T x).det| := by
  refine abs_pos.2 fun h0 ↦ ?_
  have h1 := diffeo_det_mul_symm_eq_one T x
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

private lemma diffeo_abs_det_symm {d : ℕ}
    (T : Diffeomorph 𝓘(ℝ, EucSpace d) 𝓘(ℝ, EucSpace d) (EucSpace d) (EucSpace d) 1)
    (x : EucSpace d) :
    |(fderiv ℝ T.symm (T x)).det| = |(fderiv ℝ T x).det|⁻¹ := by
  have h1 := congrArg abs (diffeo_det_mul_symm_eq_one T x)
  rw [abs_mul, abs_one] at h1
  exact eq_inv_of_mul_eq_one_left h1

private lemma map_wMeasure_diffeo_eq_withDensity {d : ℕ}
    (T : Diffeomorph 𝓘(ℝ, EucSpace d) 𝓘(ℝ, EucSpace d) (EucSpace d) (EucSpace d) 1)
    {ρ : WSpace d} (hρ : IsAbsCont ρ) :
    (wMeasure ρ).map T =
      (volume : Measure (EucSpace d)).withDensity
        (fun y ↦ ENNReal.ofReal |(fderiv ℝ T.symm y).det| *
          (wMeasure ρ).rnDeriv volume (T.symm y)) := by
  have hρ_ac : wMeasure ρ ≪ (volume : Measure (EucSpace d)) := isAbsCont_iff.1 hρ
  set p : EucSpace d → ℝ≥0∞ := (wMeasure ρ).rnDeriv volume
  set g : EucSpace d → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal |(fderiv ℝ T.symm y).det| * p (T.symm y)
  have hwρ : (volume : Measure (EucSpace d)).withDensity p = wMeasure ρ :=
    Measure.withDensity_rnDeriv_eq (wMeasure ρ) volume hρ_ac
  have hT_meas : Measurable T := T.continuous.measurable
  have hT_deriv : ∀ x ∈ Set.univ, HasFDerivWithinAt T (fderiv ℝ T x) Set.univ x := fun x _ ↦
    (T.contDiff.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  apply Measure.ext
  intro s hs
  have hs_img : T '' (T ⁻¹' s) = s := Set.image_preimage_eq s T.surjective
  calc ((wMeasure ρ).map T) s
      = (wMeasure ρ) (T ⁻¹' s) := Measure.map_apply hT_meas hs
    _ = ((volume : Measure (EucSpace d)).withDensity p) (T ⁻¹' s) := by rw [hwρ]
    _ = ∫⁻ x in T ⁻¹' s, p x ∂(volume : Measure (EucSpace d)) :=
        withDensity_apply p (hT_meas hs)
    _ = ∫⁻ x in T ⁻¹' s, ENNReal.ofReal |(fderiv ℝ T x).det| * g (T x)
          ∂(volume : Measure (EucSpace d)) := by
        refine setLIntegral_congr_fun (hT_meas hs) fun x _ ↦ ?_
        dsimp only [g]
        rw [T.symm_apply_apply x, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
          diffeo_abs_det_symm T x, mul_inv_cancel₀ (diffeo_abs_det_pos T x).ne',
          ENNReal.ofReal_one, one_mul]
    _ = ∫⁻ y in T '' (T ⁻¹' s), g y ∂(volume : Measure (EucSpace d)) :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hT_meas hs)
          (fun x _ ↦ (hT_deriv x trivial).mono (Set.subset_univ _)) T.injective.injOn g).symm
    _ = ∫⁻ y in s, g y ∂(volume : Measure (EucSpace d)) := by rw [hs_img]
    _ = ((volume : Measure (EucSpace d)).withDensity g) s := (withDensity_apply g hs).symm

/-- Diffeomorphic change of negative entropy (`plain.tex`, line 469): for any $C^1$ diffeomorphism
$T : \mathbb{R}^d \to \mathbb{R}^d$ and any $\rho \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$
with $\log |\det DT| \in L^1(\rho)$,
$\mathrm{Ent}_{\mathscr{L}^d}(T_\# \rho) = \mathrm{Ent}_{\mathscr{L}^d}(\rho) -
\int_{\mathbb{R}^d} \log |\det DT(x)|\,d\rho(x)$. -/
theorem boltzmannEntropy_map_diffeo {d : ℕ}
    (T : Diffeomorph 𝓘(ℝ, EucSpace d) 𝓘(ℝ, EucSpace d) (EucSpace d) (EucSpace d) 1)
    {ρ : WSpace d} (hρ : IsAbsCont ρ)
    (hlog : Integrable (fun x ↦ Real.log |(fderiv ℝ T x).det|) (wMeasure ρ)) :
    TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) ((wMeasure ρ).map T) =
      TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure ρ) -
        ((∫ x, Real.log |(fderiv ℝ T x).det| ∂(wMeasure ρ) : ℝ) : EReal) := by
  have hρ_ac : wMeasure ρ ≪ (volume : Measure (EucSpace d)) := isAbsCont_iff.1 hρ
  set p : EucSpace d → ℝ≥0∞ := (wMeasure ρ).rnDeriv volume
  set g : EucSpace d → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal |(fderiv ℝ T.symm y).det| * p (T.symm y)
  have hmap : (wMeasure ρ).map T = (volume : Measure (EucSpace d)).withDensity g :=
    map_wMeasure_diffeo_eq_withDensity T hρ
  have hac_map : (wMeasure ρ).map T ≪ (volume : Measure (EucSpace d)) := by
    rw [hmap]
    exact withDensity_absolutelyContinuous _ _
  have hT_meas : Measurable T := T.continuous.measurable
  have hTs_meas : Measurable T.symm := T.symm.continuous.measurable
  have hprob_map : IsProbabilityMeasure ((wMeasure ρ).map T) :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hg_aem : AEMeasurable g (volume : Measure (EucSpace d)) := by
    have hjac : AEMeasurable (fun y ↦ ENNReal.ofReal |(fderiv ℝ T.symm y).det|)
        (volume : Measure (EucSpace d)) := by
      simpa only [Measure.restrict_univ] using aemeasurable_ofReal_abs_det_fderivWithin
        (volume : Measure (EucSpace d)) MeasurableSet.univ
        (fun y _ ↦ (T.symm.contDiff.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
    have hp_aem : AEMeasurable (fun y ↦ p (T.symm y)) (volume : Measure (EucSpace d)) :=
      ((Measure.measurable_rnDeriv (wMeasure ρ) volume).comp hTs_meas).aemeasurable
    exact hjac.mul hp_aem
  have hrn_vol : ((wMeasure ρ).map T).rnDeriv (volume : Measure (EucSpace d)) =ᵐ[volume] g := by
    rw [hmap]
    exact Measure.rnDeriv_withDensity₀ volume hg_aem
  have hrn_map : ((wMeasure ρ).map T).rnDeriv (volume : Measure (EucSpace d)) =ᵐ[(wMeasure ρ).map T]
      g := hac_map.ae_le hrn_vol
  have hrn_comp : ∀ᵐ x ∂(wMeasure ρ),
      ((wMeasure ρ).map T).rnDeriv (volume : Measure (EucSpace d)) (T x) = g (T x) :=
    ae_of_ae_map hT_meas.aemeasurable hrn_map
  have hp_pos : ∀ᵐ x ∂(wMeasure ρ), p x ≠ 0 := by
    have hset : MeasurableSet {x : EucSpace d | p x = 0} :=
      (Measure.measurable_rnDeriv (wMeasure ρ) volume) (measurableSet_singleton 0)
    have hmeas0 : (wMeasure ρ) {x : EucSpace d | p x = 0} = 0 := by
      rw [← Measure.withDensity_rnDeriv_eq (wMeasure ρ) volume hρ_ac, withDensity_apply p hset]
      have h0 : ∀ x ∈ {x : EucSpace d | p x = 0}, p x = 0 := fun _ hx ↦ hx
      rw [setLIntegral_congr_fun hset h0, lintegral_zero]
    exact ae_iff.2 (by simpa [Set.compl_def] using hmeas0)
  have hp_lt_top : ∀ᵐ x ∂(wMeasure ρ), p x < ⊤ :=
    hρ_ac.ae_le (Measure.rnDeriv_lt_top (wMeasure ρ) volume)
  have hllr_ae : (fun x ↦ llr ((wMeasure ρ).map T) (volume : Measure (EucSpace d)) (T x)) =ᵐ[
      wMeasure ρ]
      fun x ↦ llr (wMeasure ρ) (volume : Measure (EucSpace d)) x +
        (-Real.log |(fderiv ℝ T x).det|) := by
    filter_upwards [hrn_comp, hp_pos, hp_lt_top] with x hx hpx0 hpx_top
    simp only [llr_def, hx]
    dsimp only [g]
    rw [T.symm_apply_apply x, diffeo_abs_det_symm T x, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.2 (abs_nonneg _))]
    have hdet_inv_pos : 0 < |(fderiv ℝ T x).det|⁻¹ := inv_pos.2 (diffeo_abs_det_pos T x)
    have hpx_real_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx0 hpx_top.ne
    rw [Real.log_mul hdet_inv_pos.ne' hpx_real_pos.ne', Real.log_inv]
    ring
  have hlog_neg : Integrable (fun x ↦ -Real.log |(fderiv ℝ T x).det|) (wMeasure ρ) := hlog.neg
  rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac_map,
    TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hρ_ac,
    TauCeti.potentialEnergy_map (measurable_llr _ _) hT_meas.aemeasurable,
    TauCeti.potentialEnergy_congr_ae hllr_ae,
    TauCeti.potentialEnergy_add_of_integrable
      (measurable_llr (wMeasure ρ) volume).aestronglyMeasurable hlog_neg,
    integral_neg, EReal.coe_neg, ← sub_eq_add_neg]

/-- Nonnegativity of the Hessian determinant $\det \nabla^2 \psi(x) \ge 0$ for every convex $C^2$
potential $\psi : \mathbb{R}^d \to \mathbb{R}$. -/
theorem det_fderiv_gradient_nonneg_of_convexOn {d : ℕ} {ψ : EucSpace d → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_c2 : ContDiff ℝ 2 ψ) (x : EucSpace d) :
    0 ≤ (fderiv ℝ (gradient ψ) x).det := by
  have hψ_diff : Differentiable ℝ ψ := hψ_c2.differentiable (by norm_num)
  have hgrad_diff : Differentiable ℝ (gradient ψ) :=
    (hψ_c2.gradient_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hpos : ((fderiv ℝ (gradient ψ) x : EucSpace d →L[ℝ] EucSpace d) :
      EucSpace d →ₗ[ℝ] EucSpace d).IsPositive :=
    hψ_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem (.of_forall hψ_diff)
      (hgrad_diff x).hasFDerivAt
  simpa [ContinuousLinearMap.det] using hpos.det_nonneg

private lemma convexOn_gradient_mem_subdifferential {d : ℕ} {ψ : EucSpace d → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_diff : Differentiable ℝ ψ) (x : EucSpace d) :
    gradient ψ x ∈ TauCeti.subdifferential (innerₗ (EucSpace d)) (fun z ↦ (ψ z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  simp only [innerₗ_apply_apply]
  let g : ℝ → ℝ := fun t ↦ ψ (x + t • (y - x))
  have hg_deriv : HasDerivAt g ⟪gradient ψ x, y - x⟫ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hgrad : HasFDerivAt ψ (InnerProductSpace.toDual ℝ (EucSpace d) (gradient ψ x))
        (x + (0 : ℝ) • (y - x)) := by
      simpa using (hψ_diff x).hasGradientAt.hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hgrad hline
    simpa only [g, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (g t - g 0) / t ≤ ψ y - ψ x := by
    intro t ht
    have hconv := hψ_conv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le
      (by ring)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    have hgt : g t - g 0 ≤ t * (ψ y - ψ x) := by
      dsimp only [g]
      simp only [zero_smul, add_zero]
      linarith
    exact (div_le_iff₀ ht.1).2 (by linarith)
  have htend : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 ⟪gradient ψ x, y - x⟫) := by
    have hslope_eq : (fun t : ℝ ↦ (g t - g 0) / t) = fun t ↦ t⁻¹ • (g (0 + t) - g 0) := by
      ext t
      simp [div_eq_inv_mul]
    rw [hslope_eq]
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht ↦
      Set.mem_compl_singleton_iff.2 (Set.mem_Ioi.1 ht).ne'
    exact (hasDerivAt_iff_tendsto_slope_zero.1 hg_deriv).mono_left (nhdsWithin_mono 0 hsub)
  have hle : ⟪gradient ψ x, y - x⟫ ≤ ψ y - ψ x := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hslope t ht
  rw [real_inner_comm]
  linarith

/-- ICNN/Monge parameterization of the Boltzmann-entropy JKO objective (`plain.tex`, Section 5,
`eq:noideaever`, lines 466–472): for $\nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$,
convex $C^2$ potential $\psi$ whose gradient $\nabla \psi$ is a $C^1$ diffeomorphism pushing $\nu$
to $\mu = (\nabla \psi)_\# \nu$, and integrable potential $G \in L^1(\mu)$ and
$\log \det \nabla^2 \psi \in L^1(\nu)$, the JKO objective equals $\mathscr{H}(\nu)$ plus
$\int (-\log \det \nabla^2 \psi(x) + G(\nabla \psi(x)) + \frac{1}{2\eta}\|x - \nabla\psi(x)\|^2)
\,d\nu(x)$. -/
theorem jko_pushforward_boltzmann_objective_eq {d : ℕ} {ν μ : WSpace d} (hν : IsAbsCont ν)
    (η : ℝ) {G ψ : EucSpace d → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_c2 : ContDiff ℝ 2 ψ)
    (T : Diffeomorph 𝓘(ℝ, EucSpace d) 𝓘(ℝ, EucSpace d) (EucSpace d) (EucSpace d) 1)
    (hT_eq : (T : EucSpace d → EucSpace d) = gradient ψ)
    (hμ : wMeasure μ = (wMeasure ν).map (gradient ψ))
    (hG : Integrable G (wMeasure μ))
    (hlog : Integrable (fun x ↦ Real.log ((fderiv ℝ (gradient ψ) x).det)) (wMeasure ν)) :
    TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure μ) +
        potentialFunctional G μ + (((1 / (2 * η)) * dist μ ν ^ 2 : ℝ) : EReal) =
      TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure ν) +
        ((∫ x, (-Real.log ((fderiv ℝ (gradient ψ) x).det) + G (gradient ψ x) +
          (1 / (2 * η)) * ‖x - gradient ψ x‖ ^ 2) ∂(wMeasure ν) : ℝ) : EReal) := by
  have hgrad_cont : Continuous (gradient ψ) := hψ_c2.continuous_gradient (by norm_num)
  have hgrad_meas : Measurable (gradient ψ) := hgrad_cont.measurable
  have hdet_abs : ∀ x, Real.log |(fderiv ℝ T x).det| =
      Real.log ((fderiv ℝ (gradient ψ) x).det) := fun x ↦ by
    rw [hT_eq, abs_of_nonneg (det_fderiv_gradient_nonneg_of_convexOn hψ_conv hψ_c2 x)]
  have hlogT : Integrable (fun x ↦ Real.log |(fderiv ℝ T x).det|) (wMeasure ν) := by
    simpa only [hdet_abs] using hlog
  have hμT : wMeasure μ = (wMeasure ν).map T := by rw [hμ, hT_eq]
  have hent : TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure μ) =
      TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure ν) +
        ((∫ x, -Real.log ((fderiv ℝ (gradient ψ) x).det) ∂(wMeasure ν) : ℝ) : EReal) := by
    rw [hμT, boltzmannEntropy_map_diffeo T hν hlogT]
    simp_rw [hdet_abs]
    rw [integral_neg, EReal.coe_neg, ← sub_eq_add_neg]
  have hG_comp_int : Integrable (fun x ↦ G (gradient ψ x)) (wMeasure ν) := by
    rw [hμ] at hG
    exact (integrable_map_measure hG.aestronglyMeasurable hgrad_meas.aemeasurable).1 hG
  have hpot : potentialFunctional G μ =
      ((∫ x, G (gradient ψ x) ∂(wMeasure ν) : ℝ) : EReal) := by
    rw [potentialFunctional_of_integrable hG, hμ,
      integral_map hgrad_meas.aemeasurable (hμ ▸ hG.aestronglyMeasurable)]
  have hopt_ae : gradient ψ =ᵐ[wMeasure ν] optimalTransportMap ν μ := by
    refine hν.optimalTransportMap_ae_eq_of_ae_mem_subdifferential
      ⟨hgrad_meas.aemeasurable, hμ.symm⟩
      ⟨fun z ↦ (ψ z : EReal), .of_forall fun x ↦
        convexOn_gradient_mem_subdifferential hψ_conv (hψ_c2.differentiable (by norm_num)) x⟩
  have hdist_sq : dist μ ν ^ 2 = ∫ x, ‖x - gradient ψ x‖ ^ 2 ∂(wMeasure ν) := by
    rw [dist_comm, hν.dist_sq_eq_integral_optimalTransportMap μ]
    refine integral_congr_ae ?_
    filter_upwards [hopt_ae] with x hx
    rw [hx]
  have hgrad_L2 : MemLp (gradient ψ) 2 (wMeasure ν) :=
    TauCeti.memLp_of_hasFiniteMoment_map hgrad_meas.aemeasurable
      (by rw [← hμ, wMeasure_def]; exact μ.hasFiniteMoment)
  have hdiff_L2 : MemLp (fun x ↦ x - gradient ψ x) 2 (wMeasure ν) :=
    (memLp_id_wMeasure ν).sub hgrad_L2
  have hnorm_sq_int : Integrable (fun x ↦ (1 / (2 * η)) * ‖x - gradient ψ x‖ ^ 2) (wMeasure ν) :=
    ((memLp_two_iff_integrable_sq_norm hdiff_L2.aestronglyMeasurable).1 hdiff_L2).const_mul _
  have hdist_term : (((1 / (2 * η)) * dist μ ν ^ 2 : ℝ) : EReal) =
      ((∫ x, (1 / (2 * η)) * ‖x - gradient ψ x‖ ^ 2 ∂(wMeasure ν) : ℝ) : EReal) := by
    rw [hdist_sq, integral_const_mul]
  have hadd_real : ∀ (a : EReal) (b c : ℝ),
      a + (b : EReal) + (c : EReal) = a + ((b + c : ℝ) : EReal) := fun a b c ↦ by
    cases a with
    | bot => simp
    | top => simp
    | coe r =>
      norm_cast
      ring
  have hlog_neg : Integrable (fun x ↦ -Real.log ((fderiv ℝ (gradient ψ) x).det)) (wMeasure ν) :=
    hlog.neg
  have hadd12 : Integrable
      (fun x ↦ -Real.log ((fderiv ℝ (gradient ψ) x).det) + G (gradient ψ x)) (wMeasure ν) :=
    hlog_neg.add hG_comp_int
  have hint_sum :
      ∫ x, (-Real.log ((fderiv ℝ (gradient ψ) x).det) + G (gradient ψ x) +
          (1 / (2 * η)) * ‖x - gradient ψ x‖ ^ 2) ∂(wMeasure ν) =
        (∫ x, -Real.log ((fderiv ℝ (gradient ψ) x).det) ∂(wMeasure ν)) +
          (∫ x, G (gradient ψ x) ∂(wMeasure ν)) +
          ∫ x, (1 / (2 * η)) * ‖x - gradient ψ x‖ ^ 2 ∂(wMeasure ν) := by
    rw [integral_add hadd12 hnorm_sq_int, integral_add hlog_neg hG_comp_int]
  rw [hent, hpot, hdist_term, hadd_real, hadd_real, hint_sum, add_assoc]

/-! ### Section 2: Gibbs KL free energy, Log-Sobolev inequality, and KL convergence -/

private lemma ereal_sub_coe_neg (a : EReal) (r : ℝ) :
    a - ((-r : ℝ) : EReal) = a + (r : EReal) := by
  cases a with
  | bot => simp
  | top => simp
  | coe x =>
    norm_cast
    ring

/-- Exact KL-divergence representation of the Boltzmann-entropy DC objective sub-optimality gap
(`rmk:connectionLojaLSI`, `plain.tex` lines 422, 439): for $\mathscr{H}(\sigma) =
\mathrm{Ent}_{\mathscr{L}^d}(\sigma)$, Gibbs target $\mu^* = \mathscr{L}^d.\mathrm{tilted}(-(G-H))$
with partition function $Z = \int e^{-(G(x) - H(x))}\,dx < \infty$, and $G - H \in L^1(\mu)$,
$\mathcal{F}(\mu) - (-\log Z) = \mathrm{KL}(\mu \Vert \mu^*)$. -/
theorem dcObjective_boltzmannEntropy_sub_eq_klDiv {d : ℕ} {G H : EucSpace d → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(G x - H x))) (volume : Measure (EucSpace d)))
    {μ : WSpace d} (hF : Integrable (fun x ↦ G x - H x) (wMeasure μ)) :
    dcObjective G H
        (fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ)) μ -
        ((-Real.log
          (∫ x, Real.exp (-(G x - H x)) ∂(volume : Measure (EucSpace d))) : ℝ) : EReal) =
      ((InformationTheory.klDiv (wMeasure μ)
        ((volume : Measure (EucSpace d)).tilted fun x ↦ -(G x - H x)) : ℝ≥0∞) : EReal) := by
  have hkl := TauCeti.klDiv_tilted_eq_boltzmannEntropy
    (m := (volume : Measure (EucSpace d))) (μ := wMeasure μ) hZ hF.neg
  have hprob : (wMeasure μ).real Set.univ = 1 := probReal_univ
  rw [hprob, one_mul, integral_neg, ereal_sub_coe_neg, ← EReal.coe_one,
    EReal.add_sub_cancel_right] at hkl
  rw [dcObjective_def, potentialFunctional_of_integrable hF, hkl, ereal_sub_coe_neg,
    add_comm ((∫ x, G x - H x ∂(wMeasure μ) : ℝ) : EReal)]

/-- Additive form of the Gibbs KL free-energy identity:
$\mathcal{F}(\mu) = \mathrm{KL}(\mu \Vert \mu^*) - \log Z$. -/
theorem dcObjective_boltzmannEntropy_eq_klDiv_sub {d : ℕ} {G H : EucSpace d → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(G x - H x))) (volume : Measure (EucSpace d)))
    {μ : WSpace d} (hF : Integrable (fun x ↦ G x - H x) (wMeasure μ)) :
    dcObjective G H
        (fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ)) μ =
      ((InformationTheory.klDiv (wMeasure μ)
        ((volume : Measure (EucSpace d)).tilted fun x ↦ -(G x - H x)) : ℝ≥0∞) : EReal) -
        ((Real.log
          (∫ x, Real.exp (-(G x - H x)) ∂(volume : Measure (EucSpace d))) : ℝ) : EReal) := by
  have hsub := dcObjective_boltzmannEntropy_sub_eq_klDiv hZ hF
  rw [ereal_sub_coe_neg] at hsub
  rw [← hsub, EReal.add_sub_cancel_right]

/-- Global lower bound $\mathcal{F}(\mu) \ge -\log Z$ for the Boltzmann-entropy DC objective
whenever $Z = \int e^{-(G(x) - H(x))}\,dx < \infty$ and $G - H \in L^1(\mu)$. -/
theorem neg_log_partition_le_dcObjective_boltzmannEntropy {d : ℕ} {G H : EucSpace d → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(G x - H x))) (volume : Measure (EucSpace d)))
    {μ : WSpace d} (hF : Integrable (fun x ↦ G x - H x) (wMeasure μ)) :
    ((-Real.log (∫ x, Real.exp (-(G x - H x)) ∂(volume : Measure (EucSpace d))) : ℝ) : EReal) ≤
      dcObjective G H
        (fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ)) μ := by
  rw [dcObjective_boltzmannEntropy_eq_klDiv_sub hZ hF]
  have h0 : (0 : EReal) ≤ ((InformationTheory.klDiv (wMeasure μ)
      ((volume : Measure (EucSpace d)).tilted fun x ↦ -(G x - H x)) : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_nonneg _
  rw [EReal.coe_neg, ← zero_sub]
  exact EReal.sub_le_sub h0 le_rfl

/-- Exact global infimum $\mathcal{F}^* = -\log Z$ of the Boltzmann-entropy DC objective when
$G - H \in L^1(\mu)$ for every $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ and the Gibbs target
$\mu^* = \mathscr{L}^d.\mathrm{tilted}(-(G - H))$ has finite second moment, attained at $\mu^*$. -/
theorem isGLB_dcObjective_boltzmannEntropy {d : ℕ} {G H : EucSpace d → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(G x - H x))) (volume : Measure (EucSpace d)))
    (hF_all : ∀ μ : WSpace d, Integrable (fun x ↦ G x - H x) (wMeasure μ))
    (hμ_star_m2 : TauCeti.HasFiniteMoment 2
      ((volume : Measure (EucSpace d)).tilted fun x ↦ -(G x - H x))) :
    IsGLB (Set.range (dcObjective G H
        (fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ))))
      ((-Real.log
        (∫ x, Real.exp (-(G x - H x)) ∂(volume : Measure (EucSpace d))) : ℝ) : EReal) := by
  have hprob : IsProbabilityMeasure
      ((volume : Measure (EucSpace d)).tilted fun x ↦ -(G x - H x)) :=
    isProbabilityMeasure_tilted hZ
  let σ_star : WSpace d := TauCeti.WassersteinSpace.mk ⟨_, hprob⟩ hμ_star_m2
  have hval : dcObjective G H
      (fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ)) σ_star =
      ((-Real.log
        (∫ x, Real.exp (-(G x - H x)) ∂(volume : Measure (EucSpace d))) : ℝ) : EReal) := by
    rw [dcObjective_boltzmannEntropy_eq_klDiv_sub hZ (hF_all σ_star)]
    have hw : wMeasure σ_star =
        (volume : Measure (EucSpace d)).tilted fun x ↦ -(G x - H x) := wMeasure_mk _ _
    rw [hw, klDiv_self, EReal.coe_ennreal_zero, zero_sub, EReal.coe_neg]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨μ, rfl⟩
    exact neg_log_partition_le_dcObjective_boltzmannEntropy hZ (hF_all μ)
  · intro b hb
    exact hval ▸ hb ⟨σ_star, rfl⟩

/-- Algebraic score-ratio gradient identity (`rmk:connectionLojaLSI`, `plain.tex` line 420):
for positive differentiable density $p$ and differentiable potential $F$ with normalizing constant
$Z > 0$, $\nabla \log \frac{p(x)}{Z^{-1} e^{-F(x)}} = \frac{\nabla p(x)}{p(x)} + \nabla F(x)$. -/
theorem gradient_log_density_ratio_gibbs {d : ℕ} {p F : EucSpace d → ℝ} {Z : ℝ}
    {x : EucSpace d} (hp_pos : 0 < p x) (hZ_pos : 0 < Z)
    (hp_diff : DifferentiableAt ℝ p x) (hF_diff : DifferentiableAt ℝ F x) :
    gradient (fun y ↦ Real.log (p y / (Z⁻¹ * Real.exp (-F y)))) x =
      (p x)⁻¹ • gradient p x + gradient F x := by
  have hev : (fun y ↦ Real.log (p y / (Z⁻¹ * Real.exp (-F y)))) =ᶠ[𝓝 x]
      fun y ↦ Real.log (p y) + F y + Real.log Z := by
    filter_upwards [hp_diff.continuousAt.eventually (Ioi_mem_nhds hp_pos)] with y hy
    have hden_pos : 0 < Z⁻¹ * Real.exp (-F y) := mul_pos (inv_pos.2 hZ_pos) (Real.exp_pos _)
    rw [Real.log_div hy.ne' hden_pos.ne', Real.log_mul (inv_pos.2 hZ_pos).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    ring
  have hlogp : HasGradientAt (fun y ↦ Real.log (p y)) ((p x)⁻¹ • gradient p x) x :=
    (Real.hasDerivAt_log hp_pos.ne').comp_hasGradientAt hp_diff.hasGradientAt
  have hsum : HasGradientAt (fun y ↦ Real.log (p y) + F y + Real.log Z)
      ((p x)⁻¹ • gradient p x + gradient F x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf1 : HasFDerivAt (fun y ↦ Real.log (p y) + F y + Real.log Z)
        ((InnerProductSpace.toDual ℝ (EucSpace d) ((p x)⁻¹ • gradient p x)) +
          (InnerProductSpace.toDual ℝ (EucSpace d) (gradient F x)) + 0) x :=
      (hlogp.hasFDerivAt.add hF_diff.hasGradientAt.hasFDerivAt).add
        (hasFDerivAt_const (Real.log Z) x)
    simpa only [add_zero, map_add] using hf1
  exact (hsum.congr_of_eventuallyEq hev).gradient

/-- Log-Sobolev relative Fisher information bound (`rmk:connectionLojaLSI`, `plain.tex` line 422):
if $\mu^*$ satisfies the logarithmic Sobolev inequality with constant $1 / \alpha$ ($\alpha > 0$)
and $\mu = h\,\mu^*$ is a probability measure with smooth strictly positive density ratio
$h \in C^\infty(\mathbb{R}^d)$, $\nabla \sqrt{h} \in L^2(\mu^*)$, and $h \log h \in L^1(\mu^*)$,
then $\mathrm{KL}(\mu \Vert \mu^*) \le \frac{1}{2\alpha} \int \|\nabla \log h(x)\|^2\,d\mu(x)$. -/
theorem klDiv_le_fisherInfo_of_logSobolev {d : ℕ} {μ μ_star : Measure (EucSpace d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_star]
    {α : ℝ} (hα : 0 < α) (hLSI : Measure.LogSobolevInequality μ_star (1 / α))
    {h : EucSpace d → ℝ} (hh_smooth : ContDiff ℝ ∞ h) (hh_pos : ∀ x, 0 < h x)
    (hμ_eq : μ = μ_star.withDensity (fun x ↦ ENNReal.ofReal (h x)))
    (hdh : MemLp (fun x ↦ ‖fderiv ℝ (fun y ↦ Real.sqrt (h y)) x‖) 2 μ_star)
    (hhlog : Integrable (fun x ↦ h x * Real.log (h x)) μ_star) :
    (InformationTheory.klDiv μ μ_star).toReal ≤
      (1 / (2 * α)) * ∫ x, ‖gradient (fun y ↦ Real.log (h y)) x‖ ^ 2 ∂μ := by
  have hh_cont : Continuous h := hh_smooth.continuous
  have hlint_one : ∫⁻ x, ENNReal.ofReal (h x) ∂μ_star = 1 := by
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hμ_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    exact h1
  have hh_int : Integrable h μ_star := by
    refine ⟨hh_cont.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ (hh_pos x).le)).2 ?_⟩
    rw [hlint_one]
    exact ENNReal.one_lt_top
  have hh_integral_one : ∫ x, h x ∂μ_star = 1 := by
    have hof : ENNReal.ofReal (∫ x, h x ∂μ_star) = ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hh_int (.of_forall fun x ↦ (hh_pos x).le),
        hlint_one, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (hh_pos x).le) zero_le_one).1 hof
  let f : EucSpace d → ℝ := fun x ↦ Real.sqrt (h x)
  have hf_smooth : ContDiff ℝ ∞ f := hh_smooth.sqrt fun x ↦ (hh_pos x).ne'
  have hf_sq : ∀ x, f x ^ 2 = h x := fun x ↦ Real.sq_sqrt (hh_pos x).le
  have hlsi_app := hLSI.apply f hf_smooth hdh (by simpa only [hf_sq] using hh_int)
    (by simpa only [hf_sq] using hhlog)
  simp_rw [hf_sq] at hlsi_app
  rw [Measure.entropy_def, hh_integral_one, Real.log_one, mul_zero, sub_zero] at hlsi_app
  have hkl_eq : (InformationTheory.klDiv μ μ_star).toReal =
      ∫ x, h x * Real.log (h x) ∂μ_star := by
    have hklE : (InformationTheory.klDiv μ μ_star : EReal) =
        TauCeti.boltzmannEntropy μ_star μ :=
      TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)
    let hnn : EucSpace d → ℝ≥0 := fun x ↦ ⟨h x, (hh_pos x).le⟩
    have hnn_eq : (fun x ↦ ENNReal.ofReal (h x)) = fun x ↦ (hnn x : ℝ≥0∞) := by
      ext x
      exact ENNReal.ofReal_eq_coe_nnreal (hh_pos x).le
    have hboltz : TauCeti.boltzmannEntropy μ_star μ =
        ((∫ x, h x * Real.log (h x) ∂μ_star : ℝ) : EReal) := by
      rw [hμ_eq, hnn_eq,
        TauCeti.boltzmannEntropy_withDensity (f := hnn)
          (hh_cont.measurable.subtype_mk.aemeasurable)]
      exact TauCeti.potentialEnergy_of_integrable hhlog
    rw [hboltz] at hklE
    have hne_top : InformationTheory.klDiv μ μ_star ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top] at hklE
      exact EReal.top_ne_coe _ hklE
    rw [← EReal.coe_ennreal_toReal hne_top, EReal.coe_eq_coe_iff] at hklE
    exact hklE
  have hgrad_pt : ∀ x, ‖fderiv ℝ f x‖ ^ 2 =
      (1 / 4 : ℝ) * (h x * ‖gradient (fun y ↦ Real.log (h y)) x‖ ^ 2) := fun x ↦ by
    have hh_diff : DifferentiableAt ℝ h x := (hh_smooth.differentiable (by simp)) x
    have hf_fderiv : fderiv ℝ f x = (1 / (2 * Real.sqrt (h x))) • fderiv ℝ h x := by
      have hd : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (h x))) (h x) := by
        simpa [one_div] using Real.hasDerivAt_sqrt (hh_pos x).ne'
      exact (hd.comp_hasFDerivAt x hh_diff.hasFDerivAt).fderiv
    have hlog_fderiv : fderiv ℝ (fun y ↦ Real.log (h y)) x = (h x)⁻¹ • fderiv ℝ h x :=
      ((Real.hasDerivAt_log (hh_pos x).ne').comp_hasFDerivAt x hh_diff.hasFDerivAt).fderiv
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hf_fderiv, hlog_fderiv, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      div_pow, one_pow, mul_pow, Real.sq_sqrt (hh_pos x).le]
    have hx_ne : h x ≠ 0 := (hh_pos x).ne'
    field_simp [hx_ne]
    ring
  have hfish : ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ_star =
      (1 / 4 : ℝ) * ∫ x, ‖gradient (fun y ↦ Real.log (h y)) x‖ ^ 2 ∂μ := by
    simp_rw [hgrad_pt]
    rw [integral_const_mul, hμ_eq,
      integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (h x))
        (ENNReal.measurable_ofReal.comp hh_cont.measurable)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hh_pos x).le, smul_eq_mul]
  rw [hkl_eq]
  calc ∫ x, h x * Real.log (h x) ∂μ_star
      ≤ 2 * (1 / α) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ_star := hlsi_app
    _ = 2 * (1 / α) * ((1 / 4 : ℝ) * ∫ x, ‖gradient (fun y ↦ Real.log (h y)) x‖ ^ 2 ∂μ) := by
        rw [hfish]
    _ = (1 / (2 * α)) * ∫ x, ‖gradient (fun y ↦ Real.log (h y)) x‖ ^ 2 ∂μ := by
        field_simp [hα.ne']
        ring

/-- Linear convergence in KL divergence for semi Forward-Backward Euler under the log-Sobolev
Łojasiewicz condition ($\theta = 1/2$, $c = \sqrt{2\alpha}$, $r_0 = +\infty$; `thm:objKL` (ii),
`plain.tex` lines 438–440): with $\mathscr{H}(\sigma) = \mathrm{Ent}_{\mathscr{L}^d}(\sigma)$
and Gibbs target $\mu^* = \mathscr{L}^d.\mathrm{tilted}(-(G - H))$,
$\mathrm{KL}(\mu_n \Vert \mu^*) = O\left(\left(\frac{M}{M + 1}\right)^n\right)$ where
$M = \frac{2(\eta^2 L_H^2 + 1)}{2\alpha \eta}$. -/
theorem kl_objective_lojasiewicz_convergence {d : ℕ} {G H : EucSpace d → ℝ}
    {η₀ L_H α : ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(G x - H x))) (volume : Measure (EucSpace d)))
    (h : MainProblemAssumptions G H
      (fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ)) η₀)
    (hH_hess : HasUniformlyBoundedHessian H L_H) (hα : 0 < α)
    (hKL : SatisfiesWassersteinLojasiewicz
      (dcObjective G H
        (fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ)))
      (-Real.log (∫ x, Real.exp (-(G x - H x)) ∂(volume : Measure (EucSpace d))))
      ⊤ (Real.sqrt (2 * α)) (1 / 2))
    {S : EucSpace d → EucSpace d} {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H
      (fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ)) S η μ ν)
    (hμ₀_dom : μ 0 ∈ effDom (dcObjective G H
      (fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ)))) :
    let M := 2 * (η ^ 2 * L_H ^ 2 + 1) / ((2 * α) * η)
    ∃ C ≥ 0, ∀ n : ℕ,
      (InformationTheory.klDiv (wMeasure (μ n))
        ((volume : Measure (EucSpace d)).tilted fun x ↦ -(G x - H x))).toReal ≤
        C * (M / (M + 1)) ^ n := by
  let ℋ : WSpace d → EReal :=
    fun σ ↦ TauCeti.boltzmannEntropy (volume : Measure (EucSpace d)) (wMeasure σ)
  let Z : ℝ := ∫ x, Real.exp (-(G x - H x)) ∂(volume : Measure (EucSpace d))
  have hμ₀ : IsAbsCont (μ 0) := h.isAbsCont_of_mem_effDom_dcObjective hμ₀_dom
  have hwarm : dcObjective G H ℋ (μ 0) - ((-Real.log Z : ℝ) : EReal) < ⊤ := by
    have hlt : dcObjective G H ℋ (μ 0) < ⊤ := mem_effDom_iff.1 hμ₀_dom
    rw [lt_top_iff_ne_top] at hlt ⊢
    rw [← EReal.coe_toReal hlt (h.dcObjective_ne_bot _), ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hrate := (objective_lojasiewicz_convergence h hH_hess hKL hη hseq hμ₀ hwarm).2.1
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2))
  dsimp only at hrate ⊢
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * α)] at hrate
  obtain ⟨C, hC_nn, hC⟩ := hrate
  refine ⟨C, hC_nn, fun n ↦ ?_⟩
  have hdom_n : μ n ∈ effDom (dcObjective G H ℋ) := by
    cases n with
    | zero => exact hμ₀_dom
    | succ k => exact (mem_effDom_iterates_succ h hη.1 hseq k).2.1
  have hne_top : dcObjective G H ℋ (μ n) ≠ ⊤ := lt_top_iff_ne_top.1 (mem_effDom_iff.1 hdom_n)
  have hne_bot : dcObjective G H ℋ (μ n) ≠ ⊥ := h.dcObjective_ne_bot (μ n)
  have hF_int : Integrable (fun x ↦ G x - H x) (wMeasure (μ n)) :=
    (h.integrable_G (μ n)).sub (h.integrable_H (μ n))
  have hklE := dcObjective_boltzmannEntropy_sub_eq_klDiv hZ hF_int
  have hkl_real : (InformationTheory.klDiv (wMeasure (μ n))
      ((volume : Measure (EucSpace d)).tilted fun x ↦ -(G x - H x))).toReal =
      (dcObjective G H ℋ (μ n)).toReal - (-Real.log Z) := by
    change dcObjective G H ℋ (μ n) - ((-Real.log Z : ℝ) : EReal) = _ at hklE
    rw [← EReal.coe_toReal hne_top hne_bot, ← EReal.coe_sub] at hklE
    have hkl_ne_top : InformationTheory.klDiv (wMeasure (μ n))
        ((volume : Measure (EucSpace d)).tilted fun x ↦ -(G x - H x)) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top] at hklE
      exact EReal.coe_ne_top _ hklE
    rw [← EReal.coe_ennreal_toReal hkl_ne_top, EReal.coe_eq_coe_iff] at hklE
    exact hklE.symm
  rw [hkl_real]
  exact hC n

end Papers.arxiv_2406_00502
