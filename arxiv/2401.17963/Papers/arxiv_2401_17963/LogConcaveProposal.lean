module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Austin Brown, "A non-asymptotic error analysis for parallel Monte Carlo estimation from many short
Markov chains", arXiv:2401.17963, https://arxiv.org/abs/2401.17963. Original paper copyright (c)
2024 Austin Brown, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2401_17963.Defs
public import PaperLib.Probability.Distributions.PolyaGamma
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Autoregressive AR(1), Log-Concave Proposal Bound, and Pólya–Gamma Gibbs Drift

Formalization of the concrete Markov-chain and importance-sampling examples in Sections 5 and 6
(and Appendix C) of Austin Brown, "A non-asymptotic error analysis for parallel Monte Carlo
estimation from many short Markov chains" (`arXiv:2401.17963`).

## Main declarations

* Section 5: `arTransitionKernel`,
  `arTransitionKernel_invariant`, `ar_proposal_weight_integral`, `ar_driftCondition`,
  `ar_driftSublevelSet_eq`, `ar_gammaR_eq`.
* Section 6, Proposition 5 (`\label{proposition:initial}`, Appendix C):
  `logConcave_quadratic_lower`, `logConcave_quadratic_upper`,
  `logConcave_normalizingConst_ge`, `logConcave_proposal_weight_bound`.
* Section 6, Bayesian logistic regression and Pólya–Gamma Gibbs sampler
  (`\label{section:pg_application}`, Appendix C): `sigmoid`, `logisticNegLogLik`,
  `logisticNegLogLik_contDiff`, `logisticNegLogLik_convexOn`, `logisticNegLogLik_hessian_bound`,
  `pgCondCov`, `pgCondMean`, `pgOmegaKernel`, `pgBetaKernel`, `pgGibbsKernel`,
  `pgCondCov_posDef`, `pgCondCov_le_prior`, `trace_pgCondCov_le`, `opNorm_pgCondCov_le`,
  `pgGibbsKernel_driftCondition`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2401_17963

/-! ### 1. Autoregressive AR(1) process (Section 5) -/
section AutoRegressive

/-- Gaussian AR(1) Markov transition kernel on $\mathbb{R}^d$ sending $x$ to
$N(\rho x, (1 - \rho^2) I_d)$. -/
def arTransitionKernel (d : ℕ) (ρ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := multivariateGaussian (ρ • x) ((1 - ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' := measurable_multivariateGaussian.comp
    ((measurable_id.const_smul ρ).prodMk measurable_const)

lemma arTransitionKernel_def (d : ℕ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    arTransitionKernel d ρ x =
      multivariateGaussian (ρ • x) ((1 - ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

@[simp, grind =] lemma arTransitionKernel_apply (d : ℕ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    arTransitionKernel d ρ x =
      multivariateGaussian (ρ • x) ((1 - ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

instance instIsMarkovKernelArTransitionKernel (d : ℕ) (ρ : ℝ) :
    IsMarkovKernel (arTransitionKernel d ρ) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure
    (multivariateGaussian (ρ • x) ((1 - ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))))⟩

/-- For $|\rho| \le 1$, the standard Gaussian $\Gamma = N(0, I_d)$ is invariant for
`arTransitionKernel d ρ`. -/
theorem arTransitionKernel_invariant (d : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    arTransitionKernel d ρ ∘ₘ stdGaussian (EuclideanSpace ℝ (Fin d)) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hnonneg : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
  have hS : ((1 - ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hnonneg
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, show (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp ((⟪t, x⟫_ℝ : ℂ) * Complex.I) from
    funext fun x ↦ by rw [real_inner_comm]]
  have hint_bound : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.exp ((⟪t, y⟫_ℝ : ℂ) * Complex.I))
      (arTransitionKernel d ρ ∘ₘ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun y ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
          continuous_const)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  rw [Measure.comp_eq_comp_const_apply] at hint_bound ⊢
  rw [Kernel.integral_comp hint_bound, Kernel.const_apply]
  have hinner (x : EuclideanSpace ℝ (Fin d)) :
      (∫ y, Complex.exp ((⟪t, y⟫_ℝ : ℂ) * Complex.I) ∂arTransitionKernel d ρ x) =
        Complex.exp (-((1 - ρ ^ 2 : ℝ) : ℂ) * ((t ⬝ᵥ t : ℝ) : ℂ) / 2) *
          Complex.exp ((⟪ρ • t, x⟫_ℝ : ℂ) * Complex.I) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.exp ((⟪t, y⟫_ℝ : ℂ) * Complex.I)) =
        fun y ↦ Complex.exp ((⟪y, t⟫_ℝ : ℂ) * Complex.I) from
      funext fun y ↦ by rw [real_inner_comm]]
    rw [← charFun_apply, arTransitionKernel_apply, charFun_multivariateGaussian hS t]
    have h1 : (⟪t, ρ • x⟫_ℝ : ℂ) = (⟪ρ • t, x⟫_ℝ : ℂ) := by
      rw [real_inner_smul_right, real_inner_smul_left]
    have h2 :
        ((t.ofLp ⬝ᵥ Matrix.mulVec ((1 - ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) t.ofLp : ℝ) : ℂ) =
        ((1 - ρ ^ 2 : ℝ) : ℂ) * ((t.ofLp ⬝ᵥ t.ofLp : ℝ) : ℂ) := by
      simp [Matrix.smul_mulVec, dotProduct_smul]
    rw [h1, h2, ← Complex.exp_add]; congr 1; ring
  simp_rw [hinner]
  rw [integral_const_mul, show (fun a : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪ρ • t, a⟫_ℝ : ℂ) * Complex.I)) =
      fun a ↦ Complex.exp ((⟪a, ρ • t⟫_ℝ : ℂ) * Complex.I) from
    funext fun a ↦ by rw [real_inner_comm],
    ← charFun_apply, ← multivariateGaussian_zero_one,
    charFun_multivariateGaussian Matrix.PosSemidef.one (ρ • t)]
  have h3 :
      (((ρ • t).ofLp ⬝ᵥ Matrix.mulVec (1 : Matrix (Fin d) (Fin d) ℝ) (ρ • t).ofLp : ℝ) : ℂ) =
      ((ρ ^ 2 : ℝ) : ℂ) * ((t.ofLp ⬝ᵥ t.ofLp : ℝ) : ℂ) := by
    have : (ρ • t).ofLp = ρ • t.ofLp := rfl
    simp only [Matrix.one_mulVec, this, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_pow]; ring
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, h3, ← Complex.exp_add]
  rw [charFun_multivariateGaussian Matrix.PosSemidef.one t]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.one_mulVec]
  congr 1; push_cast; ring

private lemma inv_smul_one {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma gaussianPDFReal_smul_one (d : ℕ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 (c • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (c ^ d) ^ (-(1 : ℝ) / 2) *
        Real.exp (-c⁻¹ * ‖x‖ ^ 2 / 2) := by
  have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [inv_smul_one hc.ne', map_smul, LinearMap.smul_apply,
    sub_zero, h1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring_nf

private lemma integral_multivariateGaussianPDFReal_eq_one {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ (Fin d)) :
    Integrable (multivariateGaussianPDFReal m S) volume ∧
      ∫ x, multivariateGaussianPDFReal m S x ∂volume = 1 := by
  have hdens := multivariateGaussian_eq_withDensity hS m
  have huniv : (volume.withDensity (multivariateGaussianPDF m S)) Set.univ = 1 := by
    rw [← hdens]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hnn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      0 ≤ multivariateGaussianPDFReal m S x :=
    Eventually.of_forall (multivariateGaussianPDFReal_nonneg m S)
  have hint : Integrable (multivariateGaussianPDFReal m S) volume := by
    refine ⟨(measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlint : (∫⁻ x, ‖multivariateGaussianPDFReal m S x‖ₑ ∂volume) = 1 := by
      simpa [Real.eNorm_eq_ofReal (multivariateGaussianPDFReal_nonneg m S _),
        multivariateGaussianPDF_def] using huniv
    rw [hlint]; exact ENNReal.one_lt_top
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnn
  simp_rw [← multivariateGaussianPDF_def] at hofReal
  rw [huniv] at hofReal
  exact ⟨hint, ENNReal.ofReal_eq_one.mp hofReal⟩

private lemma proposal_scale_factor {h : ℝ} (hh : 0 < h) (d : ℕ) :
    ((1 / 2 + h) ^ d) ^ ((1 : ℝ) / 2) * (((1 / 2 + h) / (2 * h)) ^ d) ^ ((1 : ℝ) / 2) =
      (1 / (2 * Real.sqrt (2 * h)) + Real.sqrt (h / 2)) ^ d := by
  have ha_pos : 0 < 1 / 2 + h := by linarith
  rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (d : ℝ),
    Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  congr 1
  have hsq : ((1 / 2 + h) * ((1 / 2 + h) / (2 * h))) = ((1 / 2 + h) / Real.sqrt (2 * h)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq, Real.sqrt_sq (by positivity), Real.sqrt_div hh.le 2, Real.sqrt_mul two_pos.le h]
  field_simp [(by positivity : Real.sqrt 2 ≠ 0), (Real.sqrt_pos.mpr hh).ne']
  nlinarith [Real.sq_sqrt two_pos.le, Real.sq_sqrt hh.le]

/-- For $h > 0$, the target $\Gamma = N(0, I_d)$ has Radon–Nikodym derivative
$w(x) = \gamma(x) / \gamma_h(x)$ with respect to $\Gamma_h = N(0, (1/2 + h) I_d)$, and
$\int w\,\mathrm{d}\Gamma = \bigl((2\sqrt{2h})^{-1} + \sqrt{h}/\sqrt{2}\bigr)^d$. -/
theorem ar_proposal_weight_integral (d : ℕ) {h : ℝ} (hh : 0 < h) :
    let Γ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let Γ_h := multivariateGaussian 0 ((1 / 2 + h) • (1 : Matrix (Fin d) (Fin d) ℝ))
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      multivariateGaussianPDFReal 0 1 x /
        multivariateGaussianPDFReal 0 ((1 / 2 + h) • (1 : Matrix (Fin d) (Fin d) ℝ)) x
    Γ = Γ_h.withDensity (fun x ↦ ENNReal.ofReal (w x)) ∧
      ∫ x, w x ∂Γ = (1 / (2 * Real.sqrt (2 * h)) + Real.sqrt h / Real.sqrt 2) ^ d := by
  intro Γ Γ_h w
  have ha_pos : 0 < 1 / 2 + h := by linarith
  have hS1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have hSh : ((1 / 2 + h) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := hS1.smul ha_pos
  have hΓ_dens : Γ = volume.withDensity (multivariateGaussianPDF 0 1) := by
    rw [show Γ = multivariateGaussian 0 1 from multivariateGaussian_zero_one.symm]
    exact multivariateGaussian_eq_withDensity hS1 0
  have hΓh_dens : Γ_h = volume.withDensity (multivariateGaussianPDF 0 ((1 / 2 + h) • 1)) :=
    multivariateGaussian_eq_withDensity hSh 0
  have hwith : Γ = Γ_h.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
    have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (w x)) :=
      ((measurable_multivariateGaussianPDFReal 0 1).div
        (measurable_multivariateGaussianPDFReal 0 _)).ennreal_ofReal
    rw [hΓ_dens, hΓh_dens,
      ← withDensity_mul volume (measurable_multivariateGaussianPDF 0 _) hw_meas]
    refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hden_pos : 0 < multivariateGaussianPDFReal 0
        ((1 / 2 + h) • (1 : Matrix (Fin d) (Fin d) ℝ)) x :=
      multivariateGaussianPDFReal_pos hSh.det_pos 0 x
    simp only [Pi.mul_apply, multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg 0 _ x),
      mul_div_cancel₀ _ hden_pos.ne']
  refine ⟨hwith, ?_⟩
  let c : ℝ := (1 / 2 + h) / (2 * h)
  have hc_pos : 0 < c := by positivity
  obtain ⟨_, hSc_int⟩ := integral_multivariateGaussianPDFReal_eq_one (hS1.smul hc_pos) 0
  let K : ℝ := ((1 / 2 + h) ^ d) ^ ((1 : ℝ) / 2) * (c ^ d) ^ ((1 : ℝ) / 2)
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) x * w x =
        K * multivariateGaussianPDFReal 0 (c • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
    have hpdf1 : multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) x =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
      simpa using gaussianPDFReal_smul_one d one_pos x
    have hha_inv : (((1 / 2 + h) ^ d) ^ (-(1 : ℝ) / 2))⁻¹ = ((1 / 2 + h) ^ d) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_neg (by positivity)]; ring_nf
    have hhc_inv : ((c ^ d) ^ (-(1 : ℝ) / 2))⁻¹ = (c ^ d) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_neg (by positivity)]; ring_nf
    have hexp_eq : Real.exp (-‖x‖ ^ 2 / 2) *
        (Real.exp (-‖x‖ ^ 2 / 2) / Real.exp (-(1 / 2 + h)⁻¹ * ‖x‖ ^ 2 / 2)) =
          Real.exp (-c⁻¹ * ‖x‖ ^ 2 / 2) := by
      rw [mul_div_assoc', ← Real.exp_add, ← Real.exp_sub]
      congr 1; dsimp only [c]; field_simp [ha_pos.ne', hh.ne']; ring
    have hcancel : (c ^ d) ^ ((1 : ℝ) / 2) * (c ^ d) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← hhc_inv, inv_mul_cancel₀ (by positivity)]
    dsimp only [w, K]
    rw [hpdf1, gaussianPDFReal_smul_one d ha_pos x, gaussianPDFReal_smul_one d hc_pos x]
    have h1 : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) /
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 / 2 + h) ^ d) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(1 / 2 + h)⁻¹ * ‖x‖ ^ 2 / 2))) =
        ((1 / 2 + h) ^ d) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          Real.exp (-c⁻¹ * ‖x‖ ^ 2 / 2) := by
      rw [← hha_inv, ← hexp_eq]
      field_simp [(by positivity : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≠ 0),
        (by positivity : ((1 / 2 + h) ^ d) ^ (-(1 : ℝ) / 2) ≠ 0)]
    calc
      _ = _ * 1 := by rw [h1, mul_one]
      _ = _ * ((c ^ d) ^ ((1 : ℝ) / 2) * (c ^ d) ^ (-(1 : ℝ) / 2)) := by rw [hcancel]
      _ = _ := by ring
  have hK_eq : K = (1 / (2 * Real.sqrt (2 * h)) + Real.sqrt h / Real.sqrt 2) ^ d := by
    dsimp only [K, c]; rw [proposal_scale_factor hh d, Real.sqrt_div hh.le 2]
  let f0 : EuclideanSpace ℝ (Fin d) → ℝ :=
    multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  have hcoe : (fun x ↦ ENNReal.ofReal (f0 x)) = fun x ↦ ↑(f0 x).toNNReal := rfl
  have hnn_meas : Measurable (fun x ↦ (f0 x).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (measurable_multivariateGaussianPDFReal 0 _)
  rw [hΓ_dens, multivariateGaussianPDF_def]
  change ∫ x, w x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f0 x)) = _
  rw [hcoe, integral_withDensity_eq_integral_smul hnn_meas]
  simp only [NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (multivariateGaussianPDFReal_nonneg 0 _ _), f0, hpt]
  rw [integral_const_mul, hSc_int, mul_one, hK_eq]

/-- Geometric Foster–Lyapunov drift condition for the AR(1) kernel with Lyapunov function
$V(x) = 1 + \|x\|_2^2$, contraction rate $\gamma = \rho^2$, and additive constant
$K = (1 - \rho^2)(1 + d)$. -/
theorem ar_driftCondition (d : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    DriftCondition (arTransitionKernel d ρ)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2)
      (ρ ^ 2) ((1 - ρ ^ 2) * (1 + d)) where
  measurable_V := by fun_prop
  measurable_f := by fun_prop
  one_le_V _ := by simp
  one_le_f _ := by simp
  gamma_pos := sq_pos_of_pos hρ0
  gamma_lt_one := by nlinarith
  K_pos := mul_pos (by nlinarith) (by positivity)
  integrable_V x := by
    rw [arTransitionKernel_apply]
    exact (integrable_const (1 : ℝ)).add
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id)
  drift_le x := by
    have hS : ((1 - ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by nlinarith)
    have hsq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
        (multivariateGaussian (ρ • x) ((1 - ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
    have hmom := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian (ρ • x) ((1 - ρ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      IsGaussian.memLp_two_id 0
    simp only [sub_zero, integral_id_multivariateGaussian, covMatrix_multivariateGaussian _ hS,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hmom
    rw [arTransitionKernel_apply, integral_add (integrable_const (1 : ℝ)) hsq, integral_const,
      probReal_univ, one_smul, hmom]
    linarith

/-- Identification of the sublevel return set $C_r = \{x \in \mathbb{R}^d : \|x\|_2^2 \le r d\}$
with `driftSublevelSet (fun x ↦ 1 + ‖x‖ ^ 2) (r * d + 1)`. -/
theorem ar_driftSublevelSet_eq (d : ℕ) (r : ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ^ 2 ≤ r * d} =
      driftSublevelSet (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2) (r * d + 1) := by
  ext x; simp only [Set.mem_ofPred_eq, mem_driftSublevelSet_iff]
  constructor <;> intro h <;> linarith

/-- Explicit formula $\rho_r = \rho^2 + (1 - \rho^2)(d + 1) / (r d + 1)$ for the effective
sublevel contraction rate of the AR(1) process. -/
theorem ar_gammaR_eq (d : ℕ) (ρ r : ℝ) :
    gammaR (ρ ^ 2) ((1 - ρ ^ 2) * (1 + d)) (r * d + 1) =
      ρ ^ 2 + (1 - ρ ^ 2) * (d + 1) / (r * d + 1) := by rw [gammaR_def]; ring

end AutoRegressive

/-! ### 2. Proposal importance-weight bound for log-concave targets (Proposition 5) -/
section LogConcaveProposal

private lemma quadForm_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = ⟪v, Matrix.toEuclideanLin A u⟫_ℝ := by
  have hAT : A.transpose = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, dotProduct_comm]

private lemma quadForm_add_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (x₀ u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (1 / 2) * ⟪x₀ + t • u, Matrix.toEuclideanLin A (x₀ + t • u)⟫_ℝ =
      (1 / 2) * ⟪x₀, Matrix.toEuclideanLin A x₀⟫_ℝ + t * ⟪u, Matrix.toEuclideanLin A x₀⟫_ℝ +
        (t ^ 2 / 2) * ⟪u, Matrix.toEuclideanLin A u⟫_ℝ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [quadForm_symm hA x₀ u]
  ring

private lemma hasFDerivAt_quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2) * ⟪y, Matrix.toEuclideanLin A y⟫_ℝ)
      ((1 / 2 : ℝ) •
        (fderivInnerCLM ℝ (x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x) ∘L
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
            (Matrix.toEuclideanCLM (𝕜 := ℝ) A))) x := by
  have h1 := ((hasFDerivAt_id x).inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt).const_mul
    (1 / 2 : ℝ)
  simpa [Matrix.toEuclideanCLM_apply] using h1

private lemma fderiv_quadForm_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (x u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2) * ⟪y, Matrix.toEuclideanLin A y⟫_ℝ) x u =
      ⟪u, Matrix.toEuclideanLin A x⟫_ℝ := by
  rw [(hasFDerivAt_quadForm A x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.toEuclideanCLM_apply, smul_eq_mul]
  rw [quadForm_symm hA x u]
  ring

private lemma fderiv_potential_minimizer_eq_zero {d : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ_diff : Differentiable ℝ ℓ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ x, ℓ xStar + (1 / 2) * ⟪xStar, Matrix.toEuclideanLin S⁻¹ xStar⟫_ℝ ≤
      ℓ x + (1 / 2) * ⟪x, Matrix.toEuclideanLin S⁻¹ x⟫_ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ ℓ xStar u + ⟪u, Matrix.toEuclideanLin S⁻¹ xStar⟫_ℝ = 0 := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ℓ x + (1 / 2) * ⟪x, Matrix.toEuclideanLin S⁻¹ x⟫_ℝ
  have hlocal : IsLocalMin f xStar := Filter.Eventually.of_forall hmin
  have h0 : fderiv ℝ f xStar u = 0 := by rw [hlocal.fderiv_eq_zero]; rfl
  have hsum : fderiv ℝ f xStar =
      fderiv ℝ ℓ xStar +
        fderiv ℝ (fun y ↦ (1 / 2) * ⟪y, Matrix.toEuclideanLin S⁻¹ y⟫_ℝ) xStar :=
    fderiv_add (hℓ_diff xStar) (hasFDerivAt_quadForm S⁻¹ xStar).differentiableAt
  rw [hsum, add_apply, fderiv_quadForm_apply hS.inv.isHermitian] at h0
  exact h0

private lemma hasDerivAt_line_comp {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) (x₀ u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x₀ + s • u)) (fderiv ℝ g (x₀ + t • u) u) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x₀
  simpa [Function.comp_def] using (hg (x₀ + t • u)).hasFDerivAt.comp_hasDerivAt t hline

private lemma hasDerivAt_line_fderiv {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x₀ u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ g (x₀ + s • u))
      (fderiv ℝ (fderiv ℝ g) (x₀ + t • u) u u) t := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have heq : (deriv fun s : ℝ ↦ g (x₀ + s • u)) = fun s ↦ fderiv ℝ g (x₀ + s • u) u :=
    funext fun s ↦ (hasDerivAt_line_comp hg1 x₀ u s).deriv
  rw [heq]
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x₀
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (x₀ + s • u))
      (fderiv ℝ (fderiv ℝ g) (x₀ + t • u) u) t := by
    simpa [Function.comp_def] using ((hg2 (x₀ + t • u)).hasFDerivAt.comp t hline).hasDerivAt
  simpa using hcomp.clm_apply (hasDerivAt_const t u)

private lemma continuous_potential {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : Continuous ℓ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      ℓ y + (1 / 2) * ⟪y, Matrix.toEuclideanLin S⁻¹ y⟫_ℝ) := by
  refine hℓ.add (continuous_const.mul ?_)
  simpa [Matrix.toEuclideanCLM_apply] using
    continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous

/-- Lower quadratic bound $f(x) - f(x^*) \ge \tfrac{1}{2} (x - x^*)^\top \Sigma^{-1} (x - x^*)$
for a convex differentiable log-likelihood $\ell$ and Gaussian prior covariance $\Sigma \succ 0$
(Proposition 5, lower bound). -/
theorem logConcave_quadratic_lower {d : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ_diff : ContDiff ℝ 2 ℓ)
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ x, ℓ xStar + (1 / 2) * ⟪xStar, Matrix.toEuclideanLin S⁻¹ xStar⟫_ℝ ≤
      ℓ x + (1 / 2) * ⟪x, Matrix.toEuclideanLin S⁻¹ x⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ ℓ y + (1 / 2) * ⟪y, Matrix.toEuclideanLin S⁻¹ y⟫_ℝ
    (1 / 2) * ⟪x - xStar, Matrix.toEuclideanLin S⁻¹ (x - xStar)⟫_ℝ ≤ f x - f xStar := by
  intro f
  have hℓ_d1 : Differentiable ℝ ℓ := hℓ_diff.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  let u := x - xStar
  have hx_eq : x = xStar + u := by simp [u]
  have hcrit := fderiv_potential_minimizer_eq_zero hℓ_d1 hS hmin u
  have hconv_step : ℓ xStar + fderiv ℝ ℓ xStar u ≤ ℓ x := by
    let g : ℝ → ℝ := fun t ↦ ℓ (xStar + t • u)
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
      dsimp only [g]
      have hlin : xStar + (a • s + b • t) • u = a • (xStar + s • u) + b • (xStar + t • u) := by
        calc
          _ = (a + b) • xStar + (a * s + b * t) • u := by rw [hab, one_smul]; simp
          _ = _ := by simp only [add_smul, smul_add, smul_smul]; abel
      rw [hlin]
      exact hℓ_conv.2 (mem_univ _) (mem_univ _) ha hb hab
    have hd := (hasDerivAt_line_comp hℓ_d1 xStar u 0).hasDerivWithinAt (s := Set.Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    have hsdiff : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := sdiff_eq_left.mpr (by simp)
    rw [hsdiff] at hd
    simp only [zero_smul, add_zero] at hd
    have h1 : fderiv ℝ ℓ xStar u ≤ g 1 - g 0 := by
      refine le_of_tendsto hd ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
        s (hs1 : s < 1) (hs0 : 0 < s)
      rw [slope_def_field, sub_zero]
      have h1s0 : 0 ≤ 1 - s := by linarith
      have hsec := hg_conv.2 (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ)) hs0.le h1s0 (by ring)
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hsec
      exact (div_le_iff₀ hs0).mpr (by linarith)
    simp only [g, zero_smul, add_zero, one_smul, ← hx_eq] at h1; linarith
  have hquad := quadForm_add_smul hS.inv.isHermitian xStar u 1
  simp only [one_mul, one_pow, one_smul] at hquad
  rw [← hx_eq] at hquad; dsimp only [f]; linarith

/-- Upper quadratic bound
$f(x) - f(x^*) \le \tfrac{1}{2} (x - x^*)^\top (\lambda^* I_d + \Sigma^{-1}) (x - x^*)$
for a twice continuously differentiable $\ell$ with $\|\nabla^2 \ell(x)\|_2 \le \lambda^*$
(Proposition 5, upper bound). -/
theorem logConcave_quadratic_upper {d : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ_diff : ContDiff ℝ 2 ℓ)
    {lamStar : ℝ} (hℓ_hess : ∀ x, ‖fderiv ℝ (fderiv ℝ ℓ) x‖ ≤ lamStar)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ x, ℓ xStar + (1 / 2) * ⟪xStar, Matrix.toEuclideanLin S⁻¹ xStar⟫_ℝ ≤
      ℓ x + (1 / 2) * ⟪x, Matrix.toEuclideanLin S⁻¹ x⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ ℓ y + (1 / 2) * ⟪y, Matrix.toEuclideanLin S⁻¹ y⟫_ℝ
    f x - f xStar ≤
      (1 / 2) * ⟪x - xStar, Matrix.toEuclideanLin (lamStar • 1 + S⁻¹) (x - xStar)⟫_ℝ := by
  intro f
  have hℓ_d1 : Differentiable ℝ ℓ := hℓ_diff.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  let u := x - xStar
  have hx_eq : x = xStar + u := by simp [u]
  have hcrit := fderiv_potential_minimizer_eq_zero hℓ_d1 hS hmin u
  let g : ℝ → ℝ := fun t ↦ ℓ (xStar + t • u)
  let θ : ℝ → ℝ := fun t ↦ g t - g 0 - deriv g 0 * t - (lamStar * ‖u‖ ^ 2 / 2) * t ^ 2
  have hg_d (s : ℝ) : HasDerivAt g (deriv g s) s := by
    rw [(hasDerivAt_line_comp hℓ_d1 xStar u s).deriv]; exact hasDerivAt_line_comp hℓ_d1 xStar u s
  have hθ_deriv (t : ℝ) : HasDerivAt θ (deriv g t - deriv g 0 - lamStar * ‖u‖ ^ 2 * t) t := by
    have h1 := ((hg_d t).sub_const (g 0)).sub ((hasDerivAt_id t).const_mul (deriv g 0))
    have h2 : HasDerivAt (fun s : ℝ ↦ (lamStar * ‖u‖ ^ 2 / 2) * s ^ 2)
        ((lamStar * ‖u‖ ^ 2 / 2) * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (lamStar * ‖u‖ ^ 2 / 2))
    convert h1.sub h2 using 1
    · ext s; simp [θ]
    · ring
  have hθ_deriv_eq : deriv θ = fun t ↦ deriv g t - deriv g 0 - lamStar * ‖u‖ ^ 2 * t :=
    funext fun t ↦ (hθ_deriv t).deriv
  have hθ_deriv2 (t : ℝ) :
      HasDerivAt (deriv θ) (fderiv ℝ (fderiv ℝ ℓ) (xStar + t • u) u u - lamStar * ‖u‖ ^ 2) t := by
    rw [hθ_deriv_eq]
    have h1 := ((hasDerivAt_line_fderiv hℓ_diff xStar u t).sub_const (deriv g 0)).sub
      ((hasDerivAt_id t).const_mul (lamStar * ‖u‖ ^ 2))
    convert h1 using 1
    · ext s; simp [g]
    · ring
  have hdθ_anti : AntitoneOn (deriv θ) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hθ_deriv2 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hθ_deriv2 t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hθ_deriv2 t).deriv, sub_nonpos]
    calc
      fderiv ℝ (fderiv ℝ ℓ) (xStar + t • u) u u
        ≤ ‖fderiv ℝ (fderiv ℝ ℓ) (xStar + t • u) u u‖ := Real.le_norm_self _
      _ ≤ ‖fderiv ℝ (fderiv ℝ ℓ) (xStar + t • u)‖ * ‖u‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm₂ _ u u
      _ ≤ lamStar * ‖u‖ * ‖u‖ := by gcongr; exact hℓ_hess _
      _ = lamStar * ‖u‖ ^ 2 := by ring
  have hθ_anti : AntitoneOn θ (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hθ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hθ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        have hle := hdθ_anti (left_mem_Icc.mpr zero_le_one) (interior_subset ht)
          (interior_subset ht).1
        have h0 : deriv θ 0 = 0 := by simp [hθ_deriv_eq]
        linarith
  have hθ1 : θ 1 ≤ θ 0 :=
    hθ_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hθ0 : θ 0 = 0 := by simp [θ]
  rw [hθ0] at hθ1; dsimp only [θ, g] at hθ1
  rw [(hasDerivAt_line_comp hℓ_d1 xStar u 0).deriv] at hθ1
  simp only [zero_smul, add_zero, one_smul, mul_one, one_pow, ← hx_eq] at hθ1
  have hquad := quadForm_add_smul hS.inv.isHermitian xStar u 1
  simp only [one_mul, one_pow, one_smul] at hquad
  rw [← hx_eq] at hquad
  have h1u : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) u = u := by
    ext i; simp [Matrix.toEuclideanLin]
  have hrhs : (1 / 2) * ⟪u, Matrix.toEuclideanLin (lamStar • 1 + S⁻¹) u⟫_ℝ =
      (lamStar * ‖u‖ ^ 2 / 2) + (1 / 2) * ⟪u, Matrix.toEuclideanLin S⁻¹ u⟫_ℝ := by
    simp only [map_add, map_smul, h1u, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  rw [hrhs]; dsimp only [f]; linarith

/-- Normalizing constant lower bound
$Z = \int \exp(-f(x))\,\mathrm{d}x \ge
\exp(-f(x^*))(2\pi)^{d/2}\det(\lambda^* I_d + \Sigma^{-1})^{-1/2}$
(Proposition 5, normalizing constant estimate). -/
theorem logConcave_normalizingConst_ge {d : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ_diff : ContDiff ℝ 2 ℓ)
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ)
    {lamStar : ℝ} (hlam : 0 < lamStar)
    (hℓ_hess : ∀ x, ‖fderiv ℝ (fderiv ℝ ℓ) x‖ ≤ lamStar)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ x, ℓ xStar + (1 / 2) * ⟪xStar, Matrix.toEuclideanLin S⁻¹ xStar⟫_ℝ ≤
      ℓ x + (1 / 2) * ⟪x, Matrix.toEuclideanLin S⁻¹ x⟫_ℝ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ ℓ y + (1 / 2) * ⟪y, Matrix.toEuclideanLin S⁻¹ y⟫_ℝ
    Real.exp (-f xStar) * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (lamStar • 1 + S⁻¹).det ^ (-(1 : ℝ) / 2) ≤
      ∫ x, Real.exp (-f x) ∂volume := by
  intro f
  have hf_cont : Continuous f := continuous_potential hℓ_diff.continuous S
  let P : Matrix (Fin d) (Fin d) ℝ := lamStar • 1 + S⁻¹
  have hP : P.PosDef := (Matrix.PosDef.one.smul hlam).add hS.inv
  have hPinv_inv : (P⁻¹)⁻¹ = P :=
    Matrix.nonsing_inv_nonsing_inv P (IsUnit.mk0 P.det hP.det_pos.ne')
  let C_lo := Real.exp (-f xStar) * (2 * Real.pi) ^ ((d : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)
  let C_hi := Real.exp (-f xStar) * (2 * Real.pi) ^ ((d : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)
  have hdet_Pinv : (P⁻¹).det ^ (-(1 : ℝ) / 2) = P.det ^ ((1 : ℝ) / 2) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hP.det_pos.le,
      ← Real.rpow_neg hP.det_pos.le]
    congr 1; ring
  have hcancel_pi : (2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hpt_lo (x : EuclideanSpace ℝ (Fin d)) :
      C_lo * multivariateGaussianPDFReal xStar P⁻¹ x ≤ Real.exp (-f x) := by
    have hup := logConcave_quadratic_upper hℓ_diff hℓ_hess hS hmin x
    rw [multivariateGaussianPDFReal_def]; dsimp only [C_lo]
    rw [Fintype.card_fin, hPinv_inv, hdet_Pinv]
    have hcancel2 : P.det ^ (-(1 : ℝ) / 2) * P.det ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hP.det_pos, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hpref : Real.exp (-f xStar) * (2 * Real.pi) ^ ((d : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * P.det ^ ((1 : ℝ) / 2) *
          Real.exp (-⟪x - xStar, Matrix.toEuclideanLin P (x - xStar)⟫_ℝ / 2)) =
        Real.exp (-f xStar + (-⟪x - xStar, Matrix.toEuclideanLin P (x - xStar)⟫_ℝ / 2)) := by
      rw [Real.exp_add]
      calc
        _ = Real.exp (-f xStar) * ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
              (P.det ^ (-(1 : ℝ) / 2) * P.det ^ ((1 : ℝ) / 2)) *
              Real.exp (-⟪x - xStar, Matrix.toEuclideanLin P (x - xStar)⟫_ℝ / 2) := by ring
        _ = _ := by rw [hcancel_pi, hcancel2, mul_one, mul_one]
    rw [hpref, Real.exp_le_exp]; dsimp only [f, P] at hup ⊢; linarith
  have hpt_hi (x : EuclideanSpace ℝ (Fin d)) :
      Real.exp (-f x) ≤ C_hi * multivariateGaussianPDFReal xStar S x := by
    have hlo := logConcave_quadratic_lower hℓ_diff hℓ_conv hS hmin x
    rw [multivariateGaussianPDFReal_def]; dsimp only [C_hi]; rw [Fintype.card_fin]
    have hcancel2 : S.det ^ ((1 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hS.det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hpref : Real.exp (-f xStar) * (2 * Real.pi) ^ ((d : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - xStar, Matrix.toEuclideanLin S⁻¹ (x - xStar)⟫_ℝ / 2)) =
        Real.exp (-f xStar + (-⟪x - xStar, Matrix.toEuclideanLin S⁻¹ (x - xStar)⟫_ℝ / 2)) := by
      rw [Real.exp_add]
      calc
        _ = Real.exp (-f xStar) * ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
              (S.det ^ ((1 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
              Real.exp (-⟪x - xStar, Matrix.toEuclideanLin S⁻¹ (x - xStar)⟫_ℝ / 2) := by ring
        _ = _ := by rw [hcancel_pi, hcancel2, mul_one, mul_one]
    rw [hpref, Real.exp_le_exp]; dsimp only [f] at hlo ⊢; linarith
  obtain ⟨hint_Pinv, h1_Pinv⟩ := integral_multivariateGaussianPDFReal_eq_one hP.inv xStar
  obtain ⟨hint_S, _⟩ := integral_multivariateGaussianPDFReal_eq_one hS xStar
  have hint_exp : Integrable (fun x ↦ Real.exp (-f x)) volume := by
    refine (hint_S.const_mul C_hi).mono'
      (Real.continuous_exp.comp hf_cont.neg).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt_hi x
  calc
    C_lo = ∫ x, C_lo * multivariateGaussianPDFReal xStar P⁻¹ x ∂volume := by
      rw [integral_const_mul, h1_Pinv, mul_one]
    _ ≤ ∫ x, Real.exp (-f x) ∂volume :=
      integral_mono (hint_Pinv.const_mul C_lo) hint_exp hpt_lo

private lemma inv_smul_matrix {d : ℕ} {c : ℝ} (hc : c ≠ 0) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv A hA, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

/-- Importance-sampling second-moment bound for log-concave targets (Proposition 5, generalized to
all $h > 0$): for $h > 0$ and Gaussian proposal $q = N(x^*, (1/2 + h)\Sigma)$,
$\int (\pi(x)^2 / q(x))\,\mathrm{d}x \le \det(\lambda^* \Sigma + I_d)
\bigl((2\sqrt{2h})^{-1} + \sqrt{h/2}\bigr)^d$. -/
theorem logConcave_proposal_weight_bound {d : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ_diff : ContDiff ℝ 2 ℓ)
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ)
    {lamStar : ℝ} (hlam : 0 < lamStar)
    (hℓ_hess : ∀ x, ‖fderiv ℝ (fderiv ℝ ℓ) x‖ ≤ lamStar)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ x, ℓ xStar + (1 / 2) * ⟪xStar, Matrix.toEuclideanLin S⁻¹ xStar⟫_ℝ ≤
      ℓ x + (1 / 2) * ⟪x, Matrix.toEuclideanLin S⁻¹ x⟫_ℝ)
    {h : ℝ} (hh0 : 0 < h) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ ℓ y + (1 / 2) * ⟪y, Matrix.toEuclideanLin S⁻¹ y⟫_ℝ
    let Z : ℝ := ∫ y, Real.exp (-f y) ∂volume
    let π_dens : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-f y) / Z
    let q : EuclideanSpace ℝ (Fin d) → ℝ :=
      multivariateGaussianPDFReal xStar ((1 / 2 + h) • S)
    ∫ x, π_dens x ^ 2 / q x ∂volume ≤
      (lamStar • S + 1).det * (1 / (2 * Real.sqrt (2 * h)) + Real.sqrt (h / 2)) ^ d := by
  intro f Z π_dens q
  have ha_pos : 0 < 1 / 2 + h := by linarith
  have hQ_cov : ((1 / 2 + h) • S).PosDef := hS.smul ha_pos
  have hS_unit : IsUnit S.det := IsUnit.mk0 S.det hS.det_pos.ne'
  let P : Matrix (Fin d) (Fin d) ℝ := lamStar • 1 + S⁻¹
  have hP : P.PosDef := (Matrix.PosDef.one.smul hlam).add hS.inv
  have hZ_lo : Real.exp (-f xStar) * (2 * Real.pi) ^ ((d : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) ≤ Z :=
    logConcave_normalizingConst_ge hℓ_diff hℓ_conv hlam hℓ_hess hS hmin
  have hZ_pos : 0 < Z := lt_of_lt_of_le
    (mul_pos (mul_pos (Real.exp_pos _) (by positivity)) (Real.rpow_pos_of_pos hP.det_pos _)) hZ_lo
  let c : ℝ := (1 / 2 + h) / (2 * h)
  have hc_pos : 0 < c := by positivity
  let T : Matrix (Fin d) (Fin d) ℝ := c • S
  have hT : T.PosDef := hS.smul hc_pos
  obtain ⟨hint_T, h1_T⟩ := integral_multivariateGaussianPDFReal_eq_one hT xStar
  let M : ℝ := (lamStar • S + 1).det * (1 / (2 * Real.sqrt (2 * h)) + Real.sqrt (h / 2)) ^ d
  have hdet_PS : P.det * S.det = (lamStar • S + 1).det := by
    rw [← Matrix.det_mul]; congr 1; dsimp only [P]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.nonsing_inv_mul S hS_unit]
  have hM_eq : P.det * ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) * T.det ^ ((1 : ℝ) / 2) = M := by
    rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
      Real.mul_rpow (by positivity) hS.det_pos.le,
      Real.mul_rpow (by positivity) hS.det_pos.le]
    have hS_half : S.det ^ ((1 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2) = S.det := by
      rw [← Real.rpow_add hS.det_pos]; norm_num
    calc
      _ = (P.det * (S.det ^ ((1 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2))) *
            (((1 / 2 + h) ^ d) ^ ((1 : ℝ) / 2) * (c ^ d) ^ ((1 : ℝ) / 2)) := by ring
      _ = M := by rw [hS_half, hdet_PS, proposal_scale_factor hh0 d]
  have hZ_sq : Real.exp (-2 * f xStar) / Z ^ 2 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * P.det := by
    let B := Real.exp (-f xStar) * (2 * Real.pi) ^ ((d : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)
    have hB_pos : 0 < B :=
      mul_pos (mul_pos (Real.exp_pos _) (by positivity)) (Real.rpow_pos_of_pos hP.det_pos _)
    refine (div_le_div_of_nonneg_left (Real.exp_nonneg _) (sq_pos_of_pos hB_pos)
      ((sq_le_sq₀ hB_pos.le hZ_pos.le).mpr hZ_lo)).trans_eq ?_
    dsimp only [B]
    have hexp2 : Real.exp (-2 * f xStar) = (Real.exp (-f xStar)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hpi2 : ((2 * Real.pi) ^ ((d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (d : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    have hdet2 : (P.det ^ (-(1 : ℝ) / 2)) ^ 2 = P.det⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP.det_pos.le,
        show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hexp2, mul_pow, mul_pow, hpi2, hdet2]
    have hpi_neg : ((2 * Real.pi) ^ (d : ℝ))⁻¹ = (2 * Real.pi) ^ (-(d : ℝ)) :=
      (Real.rpow_neg (by positivity) (d : ℝ)).symm
    field_simp [hP.det_pos.ne']
    rw [← hpi_neg, mul_inv_cancel₀ (by positivity)]
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      π_dens x ^ 2 / q x ≤ M * multivariateGaussianPDFReal xStar T x := by
    have hlo := logConcave_quadratic_lower hℓ_diff hℓ_conv hS hmin x
    let Q_val := ⟪x - xStar, Matrix.toEuclideanLin S⁻¹ (x - xStar)⟫_ℝ
    have hQ_inv : ⟪x - xStar, Matrix.toEuclideanLin ((1 / 2 + h) • S)⁻¹ (x - xStar)⟫_ℝ =
        (1 / 2 + h)⁻¹ * Q_val := by
      rw [inv_smul_matrix ha_pos.ne' hS_unit, map_smul, LinearMap.smul_apply, inner_smul_right]
    have hT_inv : ⟪x - xStar, Matrix.toEuclideanLin T⁻¹ (x - xStar)⟫_ℝ = c⁻¹ * Q_val := by
      dsimp only [T]
      rw [inv_smul_matrix hc_pos.ne' hS_unit, map_smul, LinearMap.smul_apply, inner_smul_right]
    have hπ_sq : π_dens x ^ 2 ≤ (Real.exp (-2 * f xStar) / Z ^ 2) * Real.exp (-Q_val) := by
      dsimp only [π_dens]; rw [div_pow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg Z)
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; dsimp only [f, Q_val] at hlo ⊢
      linarith
    have hdiv_q : π_dens x ^ 2 / q x ≤
        ((Real.exp (-2 * f xStar) / Z ^ 2) * Real.exp (-Q_val)) / q x :=
      div_le_div_of_nonneg_right hπ_sq (multivariateGaussianPDFReal_nonneg _ _ x)
    have hq_unfold : q x = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ((1 / 2 + h) • S).det ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 + h)⁻¹ * Q_val / 2) := by
      dsimp only [q]; rw [multivariateGaussianPDFReal_def]; dsimp only
      rw [Fintype.card_fin, hQ_inv]; ring_nf
    have hT_unfold : multivariateGaussianPDFReal xStar T x =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * T.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-c⁻¹ * Q_val / 2) := by
      rw [multivariateGaussianPDFReal_def]; dsimp only
      rw [Fintype.card_fin, hT_inv]; ring_nf
    have hexp_comb : Real.exp (-Q_val) / Real.exp (-(1 / 2 + h)⁻¹ * Q_val / 2) =
        Real.exp (-c⁻¹ * Q_val / 2) := by
      rw [← Real.exp_sub]; congr 1; dsimp only [c]; field_simp [ha_pos.ne', hh0.ne']; ring
    have hQdet_inv : (((1 / 2 + h) • S).det ^ (-(1 : ℝ) / 2))⁻¹ =
        ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_neg hQ_cov.det_pos.le]; ring_nf
    have hTdet_cancel : T.det ^ ((1 : ℝ) / 2) * T.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hT.det_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hpi_d : ((2 * Real.pi) ^ (-(d : ℝ) / 2))⁻¹ =
        (2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
    have hrew : ((Real.exp (-2 * f xStar) / Z ^ 2) * Real.exp (-Q_val)) / q x =
        ((Real.exp (-2 * f xStar) / Z ^ 2) * (2 * Real.pi) ^ (d : ℝ)) *
          ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) * T.det ^ ((1 : ℝ) / 2) *
          multivariateGaussianPDFReal xStar T x := by
      rw [hq_unfold, hT_unfold]
      have h1 : ((Real.exp (-2 * f xStar) / Z ^ 2) * Real.exp (-Q_val)) /
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 / 2 + h) • S).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-(1 / 2 + h)⁻¹ * Q_val / 2)) =
          (Real.exp (-2 * f xStar) / Z ^ 2) * ((2 * Real.pi) ^ (-(d : ℝ) / 2))⁻¹ *
            ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) *
            (Real.exp (-Q_val) / Real.exp (-(1 / 2 + h)⁻¹ * Q_val / 2)) := by
        rw [← hQdet_inv]
        field_simp [(by positivity : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≠ 0),
          (Real.rpow_pos_of_pos hQ_cov.det_pos _).ne']
      rw [h1, hexp_comb, hpi_d]
      calc
        _ = ((Real.exp (-2 * f xStar) / Z ^ 2) * (2 * Real.pi) ^ (d : ℝ)) *
              ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) *
              (T.det ^ ((1 : ℝ) / 2) * T.det ^ (-(1 : ℝ) / 2)) *
              ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-c⁻¹ * Q_val / 2)) := by
            rw [hTdet_cancel]; ring
        _ = _ := by ring
    have hcoeff_le : ((Real.exp (-2 * f xStar) / Z ^ 2) * (2 * Real.pi) ^ (d : ℝ)) *
        ((1 / 2 + h) • S).det ^ ((1 : ℝ) / 2) * T.det ^ ((1 : ℝ) / 2) ≤ M := by
      rw [← hM_eq]
      have hZ_mul : (Real.exp (-2 * f xStar) / Z ^ 2) * (2 * Real.pi) ^ (d : ℝ) ≤ P.det := by
        calc
          _ ≤ ((2 * Real.pi) ^ (-(d : ℝ)) * P.det) * (2 * Real.pi) ^ (d : ℝ) :=
              mul_le_mul_of_nonneg_right hZ_sq (by positivity)
          _ = ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (d : ℝ)) * P.det := by ring
          _ = P.det := by
            rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hZ_mul (Real.rpow_nonneg hQ_cov.det_pos.le _))
        (Real.rpow_nonneg hT.det_pos.le _)
    exact hdiv_q.trans (hrew.le.trans (mul_le_mul_of_nonneg_right hcoeff_le
      (multivariateGaussianPDFReal_nonneg xStar T x)))
  have hf_cont : Continuous f := continuous_potential hℓ_diff.continuous S
  have hint_lhs : Integrable (fun x ↦ π_dens x ^ 2 / q x) volume := by
    have hmeas : Measurable (fun x ↦ π_dens x ^ 2 / q x) :=
      (((Real.continuous_exp.comp hf_cont.neg).div_const Z).pow 2).measurable.div
        (measurable_multivariateGaussianPDFReal xStar _)
    refine (hint_T.const_mul M).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ π_dens x ^ 2 / q x :=
      div_nonneg (sq_nonneg _) (multivariateGaussianPDFReal_nonneg xStar _ x)
    rw [Real.norm_of_nonneg hnn]
    exact hpt x
  calc
    ∫ x, π_dens x ^ 2 / q x ∂volume
      ≤ ∫ x, M * multivariateGaussianPDFReal xStar T x ∂volume :=
        integral_mono hint_lhs (hint_T.const_mul M) hpt
    _ = M := by rw [integral_const_mul, h1_T, mul_one]

end LogConcaveProposal

/-! ### 3. Bayesian logistic regression and Pólya–Gamma Gibbs sampler (Section 6) -/
section PolyaGammaGibbs

/-- Logistic sigmoid function $\sigma(x) = (1 + e^{-x})^{-1}$. -/
def sigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹
lemma sigmoid_def : sigmoid = fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹ := rfl
@[simp, grind =] lemma sigmoid_apply (x : ℝ) : sigmoid x = (1 + Real.exp (-x))⁻¹ := rfl
lemma sigmoid_pos (x : ℝ) : 0 < sigmoid x := by rw [sigmoid_apply]; positivity
lemma sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  rw [sigmoid_apply]; exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos (-x)))
lemma one_sub_sigmoid (x : ℝ) : 1 - sigmoid x = Real.exp (-x) * (1 + Real.exp (-x))⁻¹ := by
  have hne : 1 + Real.exp (-x) ≠ 0 := by positivity
  rw [sigmoid_apply]; field_simp [hne]; ring
lemma sigmoid_mul_one_sub_le (x : ℝ) : sigmoid x * (1 - sigmoid x) ≤ 1 / 4 := by
  have h1 : 0 ≤ (sigmoid x - 1 / 2) ^ 2 := sq_nonneg _; nlinarith

private lemma contDiff_log_one_add_exp : ContDiff ℝ 2 (fun t : ℝ ↦ Real.log (1 + Real.exp t)) :=
  (contDiff_const.add Real.contDiff_exp).log fun t ↦ by positivity

private lemma hasDerivAt_log_one_add_exp (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t)) (sigmoid u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp u) u := by
    simpa using (Real.hasDerivAt_exp u).const_add 1
  convert h1.log (by positivity) using 1
  rw [sigmoid_apply, Real.exp_neg]
  field_simp [Real.exp_ne_zero u, (by positivity : 1 + Real.exp u ≠ 0)]; ring

private lemma hasDerivAt_sigmoid (u : ℝ) :
    HasDerivAt sigmoid (sigmoid u * (1 - sigmoid u)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).const_add 1
  rw [sigmoid_def]; convert h1.inv (by positivity) using 1; dsimp only
  rw [← sigmoid_apply, one_sub_sigmoid, sigmoid_apply]
  field_simp [(by positivity : 1 + Real.exp (-u) ≠ 0)]

/-- Logistic regression negative log-likelihood
$\ell_n(\beta) = \sum_{i=1}^n \bigl[\log(1 + \exp(X_i^\top \beta)) - Y_i X_i^\top \beta\bigr]$. -/
def logisticNegLogLik {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, (Real.log (1 + Real.exp (∑ j, X i j * β.ofLp j)) - Y i * ∑ j, X i j * β.ofLp j)

lemma logisticNegLogLik_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin d)) :
    logisticNegLogLik X Y β =
      ∑ i : Fin n,
        (Real.log (1 + Real.exp (∑ j, X i j * β.ofLp j)) - Y i * ∑ j, X i j * β.ofLp j) := rfl

private def rowLinearForm {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ j : Fin d, X i j • EuclideanSpace.proj j

private lemma rowLinearForm_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    (β : EuclideanSpace ℝ (Fin d)) :
    rowLinearForm X i β = ∑ j : Fin d, X i j * β.ofLp j := by simp [rowLinearForm]

private lemma sum_rowLinearForm_sq_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, (rowLinearForm X i v) ^ 2 ≤ ‖X‖ ^ 2 * ‖v‖ ^ 2 := by
  have hvec : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.mulVec X v.ofLp)‖ ^ 2 =
      ∑ i : Fin n, (rowLinearForm X i v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [rowLinearForm_apply, Matrix.mulVec, dotProduct]
  rw [← hvec, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (X.l2_opNorm_mulVec v)

/-- The logistic regression negative log-likelihood is twice continuously differentiable. -/
theorem logisticNegLogLik_contDiff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ) :
    ContDiff ℝ 2 (logisticNegLogLik X Y) := by
  have heq : logisticNegLogLik X Y = fun β ↦ ∑ i : Fin n,
      (Real.log (1 + Real.exp (rowLinearForm X i β)) - Y i * rowLinearForm X i β) := by
    ext β; simp [logisticNegLogLik_def, rowLinearForm_apply]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (contDiff_log_one_add_exp.comp (rowLinearForm X i).contDiff).sub
    (contDiff_const.mul (rowLinearForm X i).contDiff)

private lemma fderiv_logisticNegLogLik_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Fin n → ℝ) (β v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (logisticNegLogLik X Y) β v =
      ∑ i : Fin n, (sigmoid (rowLinearForm X i β) - Y i) * rowLinearForm X i v := by
  have hterm (i : Fin n) : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        Real.log (1 + Real.exp (rowLinearForm X i w)) - Y i * rowLinearForm X i w)
      ((sigmoid (rowLinearForm X i β) - Y i) • rowLinearForm X i) β := by
    have h1 := (hasDerivAt_log_one_add_exp (rowLinearForm X i β)).comp_hasFDerivAt β
      (rowLinearForm X i).hasFDerivAt
    refine (h1.sub ((rowLinearForm X i).hasFDerivAt.const_mul (Y i))).congr_fderiv ?_
    ext v; simp [sub_mul]
  have hsum : HasFDerivAt (logisticNegLogLik X Y)
      (∑ i : Fin n, (sigmoid (rowLinearForm X i β) - Y i) • rowLinearForm X i) β := by
    have heq : logisticNegLogLik X Y = fun w ↦ ∑ i : Fin n,
        (Real.log (1 + Real.exp (rowLinearForm X i w)) - Y i * rowLinearForm X i w) := by
      ext w; simp [logisticNegLogLik_def, rowLinearForm_apply]
    rw [heq]
    convert HasFDerivAt.sum fun i _ ↦ hterm i using 1
    ext w; simp
  rw [hsum.fderiv]; simp

private lemma fderiv2_logisticNegLogLik_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Fin n → ℝ) (β u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (logisticNegLogLik X Y)) β u v =
      ∑ i : Fin n,
        sigmoid (rowLinearForm X i β) * (1 - sigmoid (rowLinearForm X i β)) *
          rowLinearForm X i u * rowLinearForm X i v := by
  have hfd_eq : fderiv ℝ (logisticNegLogLik X Y) = fun w ↦
      ∑ i : Fin n, (sigmoid (rowLinearForm X i w) - Y i) • rowLinearForm X i := by
    ext w v'; simp [fderiv_logisticNegLogLik_apply]
  have hterm (i : Fin n) : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (sigmoid (rowLinearForm X i w) - Y i) • rowLinearForm X i)
      (((sigmoid (rowLinearForm X i β) * (1 - sigmoid (rowLinearForm X i β))) •
        rowLinearForm X i).smulRight (rowLinearForm X i)) β :=
    (((hasDerivAt_sigmoid (rowLinearForm X i β)).comp_hasFDerivAt β
      (rowLinearForm X i).hasFDerivAt).sub_const (Y i)).smul_const (rowLinearForm X i)
  have hsum : HasFDerivAt (fderiv ℝ (logisticNegLogLik X Y))
      (∑ i : Fin n,
        ((sigmoid (rowLinearForm X i β) * (1 - sigmoid (rowLinearForm X i β))) •
          rowLinearForm X i).smulRight (rowLinearForm X i)) β := by
    rw [hfd_eq]
    convert HasFDerivAt.sum fun i _ ↦ hterm i using 1
    ext w v'; simp
  rw [hsum.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

private lemma sigmoid_deriv_nonneg (x : ℝ) : 0 ≤ sigmoid x * (1 - sigmoid x) :=
  mul_nonneg (sigmoid_pos x).le (sub_nonneg.mpr (sigmoid_lt_one x).le)

/-- Convexity of the logistic regression negative log-likelihood on $\mathbb{R}^d$. -/
theorem logisticNegLogLik_convexOn {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (logisticNegLogLik X Y) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [show a = 1 by linarith]; simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simp
  let u := y - x
  have hxab : a • x + b • y = x + b • u := by
    calc
      _ = (1 - b) • x + b • y := by rw [show a = 1 - b by linarith]
      _ = _ := by dsimp only [u]; rw [sub_smul, one_smul, smul_sub]; abel
  rw [hxab, smul_eq_mul, smul_eq_mul,
    show a * logisticNegLogLik X Y x + b * logisticNegLogLik X Y y =
      (1 - b) * logisticNegLogLik X Y x + b * logisticNegLogLik X Y (x + u) by
    rw [show a = 1 - b by linarith]; simp [u]]
  let g : ℝ → ℝ := fun t ↦ logisticNegLogLik X Y (x + t • u)
  have hg_d1 : Differentiable ℝ (logisticNegLogLik X Y) :=
    (logisticNegLogLik_contDiff X Y).differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg_hd (t : ℝ) : HasDerivAt g (deriv g t) t := by
    rw [(hasDerivAt_line_comp hg_d1 x u t).deriv]; exact hasDerivAt_line_comp hg_d1 x u t
  have hmono : MonotoneOn (deriv g) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hasDerivAt_line_fderiv (logisticNegLogLik_contDiff X Y) x u t).continuousAt
        |>.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_line_fderiv (logisticNegLogLik_contDiff X Y) x u t).differentiableAt
        |>.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hasDerivAt_line_fderiv (logisticNegLogLik_contDiff X Y) x u t).deriv,
      fderiv2_logisticNegLogLik_apply]
    exact Finset.sum_nonneg fun i _ ↦ (mul_nonneg (sigmoid_deriv_nonneg _)
      (mul_self_nonneg (rowLinearForm X i u))).trans_eq (by ring)
  have hb1 : b < 1 := by linarith
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_hasDerivAt_eq_slope g (deriv g) hb_pos
    (fun t _ ↦ (hg_hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_hd t)
  obtain ⟨c₂, hc₂, hmv₂⟩ := exists_hasDerivAt_eq_slope g (deriv g) hb1
    (fun t _ ↦ (hg_hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_hd t)
  have hslope_le : deriv g c₁ ≤ deriv g c₂ := hmono ⟨hc₁.1.le, hc₁.2.le.trans hb1.le⟩
    ⟨hb_pos.le.trans hc₂.1.le, hc₂.2.le⟩ (hc₁.2.le.trans hc₂.1.le)
  rw [hmv₁, hmv₂, sub_zero] at hslope_le
  have hcross := (div_le_div_iff₀ hb_pos (sub_pos.mpr hb1)).mp hslope_le
  have hg0 : g 0 = logisticNegLogLik X Y x := by simp [g]
  have hg1 : g 1 = logisticNegLogLik X Y (x + u) := by simp [g]
  rw [hg0, hg1] at hcross
  change g b ≤ (1 - b) * logisticNegLogLik X Y x + b * logisticNegLogLik X Y (x + u)
  nlinarith

/-- Second-order Hessian bounds for logistic regression (Appendix C):
$0 \le v^\top \nabla^2 \ell_n(\beta) v \le (\|X\|_2^2 / 4) \|v\|_2^2$ and
$\|\nabla^2 \ell_n(\beta)\|_2 \le \|X\|_2^2 / 4$. -/
theorem logisticNegLogLik_hessian_bound {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin d)) :
    (∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (logisticNegLogLik X Y)) β v v ∧
      fderiv ℝ (fderiv ℝ (logisticNegLogLik X Y)) β v v ≤ (‖X‖ ^ 2 / 4) * ‖v‖ ^ 2) ∧
    ‖fderiv ℝ (fderiv ℝ (logisticNegLogLik X Y)) β‖ ≤ ‖X‖ ^ 2 / 4 := by
  refine ⟨fun v ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [fderiv2_logisticNegLogLik_apply]
    exact Finset.sum_nonneg fun i _ ↦ (mul_nonneg (sigmoid_deriv_nonneg _)
      (mul_self_nonneg (rowLinearForm X i v))).trans_eq (by ring)
  · rw [fderiv2_logisticNegLogLik_apply]
    calc
      _ ≤ ∑ i : Fin n, (1 / 4) * (rowLinearForm X i v) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hsig := sigmoid_mul_one_sub_le (rowLinearForm X i β)
          have hsq : 0 ≤ (rowLinearForm X i v) ^ 2 := sq_nonneg _; nlinarith
      _ = (1 / 4) * ∑ i : Fin n, (rowLinearForm X i v) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (1 / 4) * (‖X‖ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_rowLinearForm_sq_le X v) (by positivity)
      _ = (‖X‖ ^ 2 / 4) * ‖v‖ ^ 2 := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [fderiv2_logisticNegLogLik_apply, Real.norm_eq_abs]
    calc
      _ ≤ ∑ i : Fin n,
            |sigmoid (rowLinearForm X i β) * (1 - sigmoid (rowLinearForm X i β)) *
              rowLinearForm X i u * rowLinearForm X i v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (1 / 4) * (|rowLinearForm X i u| * |rowLinearForm X i v|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsig := sigmoid_mul_one_sub_le (rowLinearForm X i β)
          rw [abs_mul, abs_mul, abs_of_nonneg (sigmoid_deriv_nonneg _)]
          have hprod : 0 ≤ |rowLinearForm X i u| * |rowLinearForm X i v| := by positivity
          nlinarith
      _ = (1 / 4) * ∑ i : Fin n, |rowLinearForm X i u| * |rowLinearForm X i v| := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 4) * (Real.sqrt (∑ i : Fin n, |rowLinearForm X i u| ^ 2) *
            Real.sqrt (∑ i : Fin n, |rowLinearForm X i v| ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _) (by positivity)
      _ ≤ (1 / 4) * ((‖X‖ * ‖u‖) * (‖X‖ * ‖v‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity))
            (by positivity)
          · simp only [sq_abs]
            exact Real.sqrt_le_iff.mpr
              ⟨by positivity, (sum_rowLinearForm_sq_le X u).trans_eq (by ring)⟩
          · simp only [sq_abs]
            exact Real.sqrt_le_iff.mpr
              ⟨by positivity, (sum_rowLinearForm_sq_le X v).trans_eq (by ring)⟩
      _ = ‖X‖ ^ 2 / 4 * ‖u‖ * ‖v‖ := by ring

/-- Conditional Gaussian covariance
$\Sigma(\omega) = (X^\top \mathrm{diag}(\omega) X + \Sigma^{-1})^{-1}$ in the Pólya–Gamma
Gibbs sampler. -/
def pgCondCov {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin n → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (X.transpose * Matrix.diagonal ω * X + S⁻¹)⁻¹

lemma pgCondCov_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin n → ℝ) : pgCondCov X S ω = (X.transpose * Matrix.diagonal ω * X + S⁻¹)⁻¹ := rfl

/-- Conditional Gaussian mean $\mu(\omega) = \Sigma(\omega) X^\top (Y - \tfrac{1}{2} 1_n)$
in the Pólya–Gamma Gibbs sampler. -/
def pgCondMean {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin (pgCondCov X S ω * X.transpose)
    (WithLp.toLp 2 (fun i : Fin n ↦ Y i - 1 / 2))

lemma pgCondMean_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) : pgCondMean X Y S ω =
    Matrix.toEuclideanLin (pgCondCov X S ω * X.transpose)
      (WithLp.toLp 2 (fun i : Fin n ↦ Y i - 1 / 2)) := rfl

/-- Markov kernel $b \mapsto \mathrm{PG}(1, b)$ on $\mathbb{R}$. -/
def polyaGammaKernel : Kernel ℝ ℝ where
  toFun b := polyaGammaMeasure b
  measurable' := measurable_polyaGammaMeasure

instance instIsMarkovKernelPolyaGammaKernel : IsMarkovKernel polyaGammaKernel :=
  ⟨fun b ↦ isProbabilityMeasure_polyaGammaMeasure b⟩

/-- Finite product of a `Fin n`-indexed family of real-valued kernels. -/
def piKernelFamily {α : Type*} [MeasurableSpace α] :
    {n : ℕ} → (Fin n → Kernel α ℝ) → Kernel α (Fin n → ℝ)
  | 0, _ => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | n + 1, κ => (κ 0 ×ₖ piKernelFamily (fun i ↦ κ i.succ)).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm

instance instIsMarkovKernelPiKernelFamily {α : Type*} [MeasurableSpace α] :
    {n : ℕ} → (κ : Fin n → Kernel α ℝ) → [∀ i, IsMarkovKernel (κ i)] →
      IsMarkovKernel (piKernelFamily κ)
  | 0, _, _ => by dsimp only [piKernelFamily]; infer_instance
  | n + 1, κ, _ => by
    dsimp only [piKernelFamily]
    have : IsMarkovKernel (piKernelFamily (fun i ↦ κ i.succ)) :=
      instIsMarkovKernelPiKernelFamily (fun i ↦ κ i.succ)
    exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

lemma piKernelFamily_apply {α : Type*} [MeasurableSpace α] :
    {n : ℕ} → (κ : Fin n → Kernel α ℝ) → [∀ i, IsMarkovKernel (κ i)] → (a : α) →
      piKernelFamily κ a = Measure.pi (fun i ↦ κ i a)
  | 0, κ, _, a => by
    dsimp only [piKernelFamily]; rw [Kernel.deterministic_apply]; symm
    exact Measure.pi_of_empty (fun i : Fin 0 ↦ κ i a) Fin.elim0
  | n + 1, κ, _, a => by
    have : IsMarkovKernel (piKernelFamily (fun i ↦ κ i.succ)) :=
      instIsMarkovKernelPiKernelFamily (fun i ↦ κ i.succ)
    dsimp only [piKernelFamily]
    rw [Kernel.map_apply _ (MeasurableEquiv.measurable _), Kernel.prod_apply,
      piKernelFamily_apply (fun i ↦ κ i.succ) a]
    exact (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ κ i a) 0).symm.map_eq

/-- Conditional Markov kernel of the auxiliary Pólya–Gamma variables
$\omega_i \mid \beta \stackrel{\text{ind}}{\sim} \mathrm{PG}(1, |X_i^\top \beta|)$. -/
def pgOmegaKernel {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (Fin n → ℝ) :=
  piKernelFamily fun i : Fin n ↦
    polyaGammaKernel.comap (fun β : EuclideanSpace ℝ (Fin d) ↦ |∑ j, X i j * β.ofLp j|)
      (by fun_prop)

lemma pgOmegaKernel_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    pgOmegaKernel X = piKernelFamily fun i : Fin n ↦
      polyaGammaKernel.comap (fun β : EuclideanSpace ℝ (Fin d) ↦ |∑ j, X i j * β.ofLp j|)
        (by fun_prop) := rfl

instance instIsMarkovKernelPgOmegaKernel {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    IsMarkovKernel (pgOmegaKernel X) := by rw [pgOmegaKernel_def]; infer_instance

@[simp, grind =]
lemma pgOmegaKernel_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    pgOmegaKernel X β = Measure.pi (fun i : Fin n ↦
      polyaGammaMeasure |∑ j : Fin d, X i j * β.ofLp j|) := by
  rw [pgOmegaKernel_def, piKernelFamily_apply]; rfl

private lemma measurable_matrix_inv {m : ℕ} :
    Measurable (Inv.inv : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
  have heq : (Inv.inv : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) =
      fun A ↦ A.det⁻¹ • A.adjugate := by
    ext A i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hdet : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.det) := by fun_prop
  exact hdet.measurable.inv.smul (measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun j ↦ Continuous.measurable (by fun_prop))

lemma measurable_pgCondCov {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (pgCondCov X S) := by
  have hentry (i j : Fin d) (ω : Fin n → ℝ) :
      (X.transpose * Matrix.diagonal ω * X + S⁻¹) i j =
        (∑ k : Fin n, X k i * ω k * X k j) + S⁻¹ i j := by
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
  have hcont : Continuous (fun ω : Fin n → ℝ ↦ X.transpose * Matrix.diagonal ω * X + S⁻¹) := by
    refine continuous_pi fun i : Fin d ↦ continuous_pi fun j : Fin d ↦ ?_
    simp_rw [hentry i j]; fun_prop
  exact measurable_matrix_inv.comp hcont.measurable

private lemma pgCondMean_eq_toEuclideanCLM {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    pgCondMean X Y S ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (pgCondCov X S ω)
        (WithLp.toLp 2 (Matrix.mulVec X.transpose (fun i : Fin n ↦ Y i - 1 / 2))) := by
  rw [pgCondMean_def, Matrix.toEuclideanCLM_apply]
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

lemma measurable_pgCondMean {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (pgCondMean X Y S) := by
  let f : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) := fun A ↦
    Matrix.toEuclideanLin (A * X.transpose) (WithLp.toLp 2 (fun k : Fin n ↦ Y k - 1 / 2))
  have hcont : Continuous f := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i : Fin d ↦ ?_)
    have hcoord : (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (f A).ofLp i) =
        fun A ↦ ∑ j : Fin d, A i j * (∑ k : Fin n, X k j * (Y k - 1 / 2)) := by
      ext A
      simp only [f, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    exact hcoord ▸ (by fun_prop)
  exact hcont.measurable.comp (measurable_pgCondCov X S)

/-- Conditional Markov kernel of $\beta' \mid \omega \sim N(\mu(\omega), \Sigma(\omega))$
in the Pólya–Gamma Gibbs sampler. -/
def pgBetaKernel {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Kernel (Fin n → ℝ) (EuclideanSpace ℝ (Fin d)) where
  toFun ω := multivariateGaussian (pgCondMean X Y S ω) (pgCondCov X S ω)
  measurable' := measurable_multivariateGaussian.comp
    ((measurable_pgCondMean X Y S).prodMk (measurable_pgCondCov X S))

lemma pgBetaKernel_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    pgBetaKernel X Y S ω = multivariateGaussian (pgCondMean X Y S ω) (pgCondCov X S ω) := rfl

@[simp, grind =]
lemma pgBetaKernel_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    pgBetaKernel X Y S ω = multivariateGaussian (pgCondMean X Y S ω) (pgCondCov X S ω) := rfl

instance instIsMarkovKernelPgBetaKernel {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : IsMarkovKernel (pgBetaKernel X Y S) :=
  ⟨fun ω ↦ inferInstanceAs (IsProbabilityMeasure
    (multivariateGaussian (pgCondMean X Y S ω) (pgCondCov X S ω)))⟩

/-- Marginal transition kernel of the Pólya–Gamma data-augmentation Gibbs sampler on
$\mathbb{R}^d$, composing `pgOmegaKernel X` and `pgBetaKernel X Y S`. -/
def pgGibbsKernel {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  pgBetaKernel X Y S ∘ₖ pgOmegaKernel X

lemma pgGibbsKernel_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    pgGibbsKernel X Y S = pgBetaKernel X Y S ∘ₖ pgOmegaKernel X := rfl

lemma pgGibbsKernel_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    pgGibbsKernel X Y S β = (pgOmegaKernel X β).bind (pgBetaKernel X Y S) := by
  ext s hs
  rw [pgGibbsKernel_def, Kernel.comp_apply' _ _ _ hs, Measure.bind_apply hs (Kernel.aemeasurable _)]

instance instIsMarkovKernelPgGibbsKernel {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : IsMarkovKernel (pgGibbsKernel X Y S) := by
  rw [pgGibbsKernel_def]; infer_instance

private lemma weightedGram_posSemidef {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (X.transpose * Matrix.diagonal ω * X).PosSemidef := by
  have hdiag : (Matrix.diagonal ω).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hω
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hdiag.conjTranspose_mul_mul_same X

private lemma posSemidef_add_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx ↦ ?_⟩
  have h1 : 0 ≤ star x ⬝ᵥ Matrix.mulVec A x := hA.dotProduct_mulVec_nonneg x
  have h2 : 0 < star x ⬝ᵥ Matrix.mulVec B x := hB.dotProduct_mulVec_pos hx
  simp only [Matrix.add_mulVec, dotProduct_add]; linarith

/-- For $\Sigma \succ 0$ and $\omega \ge 0$, the conditional covariance $\Sigma(\omega)$ is
positive definite. -/
theorem pgCondCov_posDef {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (pgCondCov X S ω).PosDef :=
  (posSemidef_add_posDef (weightedGram_posSemidef X hω) hS.inv).inv

private lemma posDef_inv_le_inv {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  rw [Matrix.le_iff]
  set R := CFC.sqrt A
  have hR_symm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hR_unit : IsUnit R.det := IsUnit.mk0 R.det
    fun h0 ↦ hA.det_pos.ne' (by rw [← hRR, Matrix.det_mul, h0, mul_zero])
  have hRinv_symm : R⁻¹.IsHermitian := hR_symm.inv
  have hRinv_A : R⁻¹ * A * R⁻¹ = 1 := by
    calc
      _ = (R⁻¹ * R) * (R * R⁻¹) := by rw [← hRR]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_nonsing_inv R hR_unit, mul_one]
  set M := R⁻¹ * B * R⁻¹
  have hM_symm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hRinv_symm.eq, hB.isHermitian.eq, ← Matrix.mul_assoc]
  have hM_sub : (M - 1).PosSemidef := by
    have hsub : M - 1 = Matrix.conjTranspose R⁻¹ * (B - A) * R⁻¹ := by
      rw [hRinv_symm.eq]; dsimp only [M]; rw [Matrix.mul_sub, Matrix.sub_mul, hRinv_A]
    rw [hsub]; exact (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same R⁻¹
  let b := hM_symm.eigenvectorBasis
  let μ := hM_symm.eigenvalues
  have hev (i : Fin d) : Matrix.toEuclideanLin M (b i) = μ i • b i := by
    ext j; simpa [Matrix.toEuclideanLin] using congr_fun (hM_symm.mulVec_eigenvectorBasis i) j
  have h1bi (i : Fin d) : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) (b i) = b i := by
    ext j; simp [Matrix.toEuclideanLin]
  have hμ_ge : ∀ i, 1 ≤ μ i := by
    intro i
    have hnorm1 : ⟪b i, b i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have hinner_eq : ⟪b i, Matrix.toEuclideanLin M (b i)⟫_ℝ = μ i := by
      rw [hev i, inner_smul_right, hnorm1, mul_one]
    have hnonneg := hM_sub.dotProduct_mulVec_nonneg (b i).ofLp
    simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, star_trivial] at hnonneg
    have h1 : dotProduct (b i).ofLp (Matrix.mulVec M (b i).ofLp) =
        ⟪b i, Matrix.toEuclideanLin M (b i)⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    have h2 : dotProduct (b i).ofLp (b i).ofLp = ⟪b i, b i⟫_ℝ := rfl
    linarith
  have hM_pos : M.PosDef :=
    hM_symm.posDef_iff_eigenvalues_pos.mpr fun i ↦ lt_of_lt_of_le zero_lt_one (hμ_ge i)
  have hMinv_ev (i : Fin d) : Matrix.toEuclideanLin M⁻¹ (b i) = (μ i)⁻¹ • b i := by
    have hμ0 : μ i ≠ 0 := (lt_of_lt_of_le zero_lt_one (hμ_ge i)).ne'
    have hmul : Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M (b i)) = b i := by
      rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        Matrix.nonsing_inv_mul M (IsUnit.mk0 M.det hM_pos.det_pos.ne'), map_one]
      rfl
    rw [hev i, map_smul] at hmul
    calc
      _ = ((μ i)⁻¹ * μ i) • Matrix.toEuclideanLin M⁻¹ (b i) := by rw [inv_mul_cancel₀ hμ0, one_smul]
      _ = (μ i)⁻¹ • (μ i • Matrix.toEuclideanLin M⁻¹ (b i)) := mul_smul _ _ _
      _ = _ := by rw [hmul]
  have h_one_sub_Minv : (1 - M⁻¹).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub hM_pos.inv.isHermitian, fun x ↦ ?_⟩
    simp only [star_trivial]
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hquad : dotProduct x (Matrix.mulVec (1 - M⁻¹) x) =
        ⟪v, Matrix.toEuclideanLin (1 - M⁻¹) v⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    rw [hquad]
    have hact : Matrix.toEuclideanLin (1 - M⁻¹) v =
        ∑ i, ((b.repr v).ofLp i * (1 - (μ i)⁻¹)) • b i := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, map_sub, LinearMap.sub_apply, h1bi, hMinv_ev]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; module
    rw [hact, inner_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm, ← b.repr_apply_apply v i]
    have hsq : 0 ≤ (b.repr v).ofLp i * (b.repr v).ofLp i := mul_self_nonneg _
    have hsub : 0 ≤ 1 - (μ i)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (hμ_ge i))
    nlinarith
  have hMinv_eq : M⁻¹ = R * B⁻¹ * R := by
    dsimp only [M]; rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv R hR_unit, Matrix.mul_assoc]
  have hconj_eq : Matrix.conjTranspose R⁻¹ * (1 - M⁻¹) * R⁻¹ = A⁻¹ - B⁻¹ := by
    rw [hRinv_symm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hMinv_eq]
    have hRinv_sq : R⁻¹ * R⁻¹ = A⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
    have hcancel : R⁻¹ * (R * B⁻¹ * R) * R⁻¹ = B⁻¹ := by
      calc
        _ = ((R⁻¹ * R) * B⁻¹) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ := by
          rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_nonsing_inv R hR_unit, one_mul, mul_one]
    rw [hRinv_sq, hcancel]
  rw [← hconj_eq]; exact h_one_sub_Minv.conjTranspose_mul_mul_same R⁻¹

/-- Loewner order dominance $0 \preceq \Sigma(\omega) \preceq \Sigma$ for $\Sigma \succ 0$ and
$\omega \ge 0$. -/
theorem pgCondCov_le_prior {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    0 ≤ pgCondCov X S ω ∧ pgCondCov X S ω ≤ S := by
  refine ⟨(pgCondCov_posDef X hS hω).posSemidef.nonneg, ?_⟩
  have hle : S⁻¹ ≤ X.transpose * Matrix.diagonal ω * X + S⁻¹ := by
    rw [Matrix.le_iff]; simpa using weightedGram_posSemidef X hω
  have hinv_le := posDef_inv_le_inv hS.inv
    (posSemidef_add_posDef (weightedGram_posSemidef X hω) hS.inv) hle
  rwa [Matrix.nonsing_inv_nonsing_inv S (IsUnit.mk0 S.det hS.det_pos.ne')] at hinv_le

/-- Trace dominance $\mathrm{tr}(\Sigma(\omega)) \le \mathrm{tr}(\Sigma)$ for $\Sigma \succ 0$
and $\omega \ge 0$. -/
theorem trace_pgCondCov_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    Matrix.trace (pgCondCov X S ω) ≤ Matrix.trace S := by
  have htr := (Matrix.le_iff.mp (pgCondCov_le_prior X hS hω).2).trace_nonneg
  rw [Matrix.trace_sub] at htr; linarith

/-- Operator norm dominance $\|\Sigma(\omega)\|_2 \le \|\Sigma\|_2$ for $\Sigma \succ 0$ and
$\omega \ge 0$ (Appendix C). -/
theorem opNorm_pgCondCov_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    ‖pgCondCov X S ω‖ ≤ ‖S‖ := by
  have hA : (pgCondCov X S ω).PosSemidef := (pgCondCov_posDef X hS hω).posSemidef
  have hdiff : (S - pgCondCov X S ω).PosSemidef :=
    Matrix.le_iff.mp (pgCondCov_le_prior X hS hω).2
  set A := pgCondCov X S ω
  set R := CFC.sqrt A
  have hR_symm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hR_sq (z : EuclideanSpace ℝ (Fin d)) :
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R z, Matrix.toEuclideanCLM (𝕜 := ℝ) R z⟫_ℝ =
        ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) A z⟫_ℝ := by
    have hRT : R.transpose = R := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_symm.eq
    rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
    change dotProduct (Matrix.mulVec R z.ofLp) (Matrix.mulVec R z.ofLp) =
      dotProduct z.ofLp (Matrix.mulVec A z.ofLp)
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRT,
      Matrix.mulVec_mulVec, hRR, dotProduct_comm]
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x ↦ ?_
  set y : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanCLM (𝕜 := ℝ) R x
  have hy_sq : ‖y‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ * ‖x‖ := by
    calc
      _ = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ := hR_sq x
      _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := real_inner_le_norm _ _
      _ = _ := mul_comm _ _
  have hAx_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ ‖S‖ * ‖y‖ ^ 2 := by
    calc
      _ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R y, Matrix.toEuclideanCLM (𝕜 := ℝ) R y⟫_ℝ := by
          have hRy : Matrix.toEuclideanCLM (𝕜 := ℝ) R y = Matrix.toEuclideanCLM (𝕜 := ℝ) A x := by
            dsimp only [y]
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hRR]
          rw [hRy, real_inner_self_eq_norm_sq]
      _ = ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫_ℝ := hR_sq y
      _ ≤ ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) S y⟫_ℝ := by
          have hnonneg := hdiff.dotProduct_mulVec_nonneg y.ofLp
          rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
          simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial] at hnonneg; linarith
      _ ≤ ‖y‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S y‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖S‖ * ‖y‖) := by
          gcongr; rw [Matrix.cstar_norm_def]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) S).le_opNorm y
      _ = _ := by ring
  have hcomb : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤
      (‖S‖ * ‖x‖) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ :=
    hAx_sq.trans ((mul_le_mul_of_nonneg_left hy_sq (norm_nonneg S)).trans_eq (by ring))
  rcases eq_or_lt_of_le (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A x)) with hzero | hpos
  · rw [← hzero]; exact mul_nonneg (norm_nonneg S) (norm_nonneg x)
  · exact le_of_mul_le_mul_right (by simpa [sq] using hcomb) hpos

/-- Geometric Foster–Lyapunov drift condition for the marginal Pólya–Gamma Gibbs sampler
(Proposition 6 / Appendix C): for $\Sigma \succ 0$ and any $\gamma \in (0, 1)$,
$V(\beta) = 1 + \|\beta\|_2^2$ satisfies `DriftCondition (pgGibbsKernel X Y S) V V γ K` with
$K = 1 + \|\Sigma\|_2^2 \|X^\top (Y - \tfrac{1}{2} 1_n)\|_2^2 + \mathrm{tr}(\Sigma)$. -/
theorem pgGibbsKernel_driftCondition {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Fin n → ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let L := ‖S‖ ^ 2 *
      ‖WithLp.toLp 2 (Matrix.mulVec X.transpose (fun i : Fin n ↦ Y i - 1 / 2))‖ ^ 2
    DriftCondition (pgGibbsKernel X Y S)
      (fun β : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖β‖ ^ 2)
      (fun β : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖β‖ ^ 2)
      γ (1 + L + Matrix.trace S) := by
  intro L
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun β ↦ 1 + ‖β‖ ^ 2
  let K : ℝ := 1 + L + Matrix.trace S
  let resp : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (Matrix.mulVec X.transpose (fun i : Fin n ↦ Y i - 1 / 2))
  have hK_pos : 0 < K := by
    have hL : 0 ≤ L := by positivity
    have htr : 0 ≤ Matrix.trace S := hS.posSemidef.trace_nonneg
    dsimp only [K]; linarith
  have hcond_bound (ω : Fin n → ℝ) (hω : ∀ i, 0 < ω i) :
      Integrable V (pgBetaKernel X Y S ω) ∧ ∫ β', V β' ∂pgBetaKernel X Y S ω ≤ K := by
    have hω0 : ∀ i, 0 ≤ ω i := fun i ↦ (hω i).le
    have hsq : Integrable (fun β' : EuclideanSpace ℝ (Fin d) ↦ ‖β'‖ ^ 2)
        (multivariateGaussian (pgCondMean X Y S ω) (pgCondCov X S ω)) :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
    have hmom := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian (pgCondMean X Y S ω) (pgCondCov X S ω)) IsGaussian.memLp_two_id 0
    simp only [sub_zero, integral_id_multivariateGaussian,
      covMatrix_multivariateGaussian _ (pgCondCov_posDef X hS hω0).posSemidef] at hmom
    have hmean_norm : ‖pgCondMean X Y S ω‖ ≤ ‖S‖ * ‖resp‖ := by
      rw [pgCondMean_eq_toEuclideanCLM]
      calc
        _ ≤ ‖pgCondCov X S ω‖ * ‖resp‖ := by
          rw [Matrix.cstar_norm_def]
          exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (pgCondCov X S ω)).le_opNorm resp
        _ ≤ _ := mul_le_mul_of_nonneg_right (opNorm_pgCondCov_le X hS hω0) (norm_nonneg resp)
    have hmean_sq : ‖pgCondMean X Y S ω‖ ^ 2 ≤ L := by
      dsimp only [L]; rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hmean_norm
    have htr_le := trace_pgCondCov_le X hS hω0
    refine ⟨by rw [pgBetaKernel_apply]; exact (integrable_const (1 : ℝ)).add hsq, ?_⟩
    change ∫ β', (1 + ‖β'‖ ^ 2) ∂pgBetaKernel X Y S ω ≤ K
    rw [pgBetaKernel_apply, integral_add (integrable_const (1 : ℝ)) hsq, integral_const,
      probReal_univ, one_smul, hmom]
    dsimp only [K]; linarith
  have hae_pos (β : EuclideanSpace ℝ (Fin d)) :
      ∀ᵐ ω ∂pgOmegaKernel X β, ∀ i : Fin n, 0 < ω i := by
    rw [pgOmegaKernel_apply, eventually_all]
    exact fun i ↦ (Measure.quasiMeasurePreserving_eval
      (fun j : Fin n ↦ polyaGammaMeasure |∑ k, X j k * β.ofLp k|) i).tendsto_ae.eventually
      (polyaGammaMeasure_ae_pos _)
  have houter_int (β : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun ω : Fin n → ℝ ↦ ∫ β', V β' ∂pgBetaKernel X Y S ω) (pgOmegaKernel X β) := by
    have houter_meas : Measurable (fun ω : Fin n → ℝ ↦ ∫ β', V β' ∂pgBetaKernel X Y S ω) :=
      ((by fun_prop : Measurable V).stronglyMeasurable.integral_kernel
        (κ := pgBetaKernel X Y S)).measurable
    refine (integrable_const K).mono' houter_meas.aestronglyMeasurable ?_
    filter_upwards [hae_pos β] with ω hω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
    exact (hcond_bound ω hω).2
  have hint_V (β : EuclideanSpace ℝ (Fin d)) : Integrable V (pgGibbsKernel X Y S β) := by
    rw [pgGibbsKernel_def, integrable_comp_iff (by fun_prop : Measurable V).aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_pos β] with ω hω using (hcond_bound ω hω).1
    · have hnorm_eq : (fun ω : Fin n → ℝ ↦ ∫ β', ‖V β'‖ ∂pgBetaKernel X Y S ω) =
          fun ω ↦ ∫ β', V β' ∂pgBetaKernel X Y S ω := funext fun ω ↦
        integral_congr_ae (Eventually.of_forall fun β' ↦ Real.norm_of_nonneg (by positivity))
      rw [hnorm_eq]; exact houter_int β
  refine { measurable_V := by fun_prop, measurable_f := by fun_prop
           one_le_V := fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)
           one_le_f := fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)
           gamma_pos := hγ0, gamma_lt_one := hγ1, K_pos := hK_pos
           integrable_V := hint_V, drift_le := fun β ↦ ?_ }
  rw [pgGibbsKernel_def, Kernel.integral_comp (hint_V β)]
  have h_le_K : (∫ ω, ∫ β', V β' ∂pgBetaKernel X Y S ω ∂pgOmegaKernel X β) ≤ K := by
    refine (integral_mono_ae (houter_int β) (integrable_const K) ?_).trans_eq (by simp)
    filter_upwards [hae_pos β] with ω hω using (hcond_bound ω hω).2
  have hgamma_nonneg : 0 ≤ γ * (1 + ‖β‖ ^ 2) := mul_nonneg hγ0.le (by positivity)
  dsimp only [K, L, V] at h_le_K ⊢; linarith

end PolyaGammaGibbs

end Papers.arxiv_2401_17963
end
