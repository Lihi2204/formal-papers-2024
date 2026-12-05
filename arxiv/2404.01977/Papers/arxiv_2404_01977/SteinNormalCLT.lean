module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.SteinMethod.NormalEquation.Basic
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Probability.HasLaw

/-!
# Stein's Method Normal Approximation and Unit-Sphere Cramér–Wold Criteria

Foundational analytic and probabilistic ingredients for Stein's method normal approximation in
`OLSnetwork.tex` (`arXiv:2404.01977v1`), proved under standard Lean
axioms:

1. **Second-order integral Taylor identity (`c2_taylor_sub_identity`)**: exact integral remainder
   formula `h (a + b) - h a = b * deriv h (a + b) - b ^ 2 * ∫ u in 0..1, u * h'' (a + u * b)`
   for `h ∈ C²(ℝ)` via the fundamental theorem of calculus on `[0, 1]`.
2. **Stein's method convergence criterion (`tendstoInDistribution_gaussianReal_of_stein`)**: weak
   convergence of integrable real random variables `W n` on varying probability spaces `(Ω n, P n)`
   to `ProbabilityTheory.gaussianReal 0 1` whenever `E[W n * h (W n) - h' (W n)] → 0` for every
   `h ∈ C²(ℝ)` with `|h| ≤ 1`, `|h'| ≤ 1`, and `|h''| ≤ 2`.
3. **Unit-sphere Cramér–Wold reduction
   (`tendstoInDistribution_multivariateGaussian_of_unit_inner`)**: convergence in distribution of
   `EuclideanSpace ℝ (Fin p)`-valued random vectors `W n` to the standard multivariate Gaussian
   `ProbabilityTheory.multivariateGaussian 0 1` from univariate standard normal convergence along
   all unit directions `α` with `‖α‖ = 1`.

## Main declarations

- `Papers.arxiv_2404_01977.c2_taylor_sub_identity`
- `Papers.arxiv_2404_01977.tendstoInDistribution_gaussianReal_of_stein`
- `Papers.arxiv_2404_01977.tendstoInDistribution_multivariateGaussian_of_unit_inner`

## Source correspondence

In `OLSnetwork.tex` (`arXiv:2404.01977v1`), Appendix A.1:

- `c2_taylor_sub_identity`: step `(a)` first-order expansion with integral second-derivative
  remainder (`h (S / σ) - h ((S - S_i) / σ)` with `a = (S - S_i) / σ` and `b = S_i / σ`).
- `tendstoInDistribution_gaussianReal_of_stein`: univariate Stein characterization limit
  `E[(S / σ) h (S / σ) - h' (S / σ)] → 0` implying weak convergence to `N(0, 1)`.
- `tendstoInDistribution_multivariateGaussian_of_unit_inner`: reduction of multivariate standard
  normal convergence in `ℝ^p` to unit-norm projections `⟪W n, α⟫` (`‖α‖ = 1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01977

/-- Exact second-order integral Taylor identity for `C²` functions on `ℝ`:
`h (a + b) - h a = b * deriv h (a + b) - b ^ 2 * ∫ u in (0 : ℝ)..1, u * h'' (a + u * b)`. -/
theorem c2_taylor_sub_identity {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (a b : ℝ) :
    h (a + b) - h a =
      b * deriv h (a + b) - b ^ 2 * ∫ u in (0 : ℝ)..1, u * deriv (deriv h) (a + u * b) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hh
  have hh1 : Differentiable ℝ h := hh.1
  have hderiv_c1 : ContDiff ℝ 1 (deriv h) := hh.2.2
  have hh2 : Differentiable ℝ (deriv h) := hderiv_c1.differentiable one_ne_zero
  have hderiv2_cont : Continuous (deriv (deriv h)) := hderiv_c1.continuous_deriv le_rfl
  let F : ℝ → ℝ := fun u ↦ u * (b * deriv h (a + u * b)) - h (a + u * b)
  have hF : ∀ u : ℝ, HasDerivAt F (b ^ 2 * (u * deriv (deriv h) (a + u * b))) u := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b u := by
      simpa using ((hasDerivAt_id u).mul_const b).const_add a
    have h1 : HasDerivAt (fun t : ℝ ↦ h (a + t * b)) (deriv h (a + u * b) * b) u :=
      HasDerivAt.comp u (hh1 (a + u * b)).hasDerivAt hlin
    have h2 : HasDerivAt (fun t : ℝ ↦ deriv h (a + t * b)) (deriv (deriv h) (a + u * b) * b) u := by
      simpa [Function.comp_def] using (hh2 (a + u * b)).hasDerivAt.comp u hlin
    have h3 : HasDerivAt (fun t : ℝ ↦ t * (b * deriv h (a + t * b)))
        (1 * (b * deriv h (a + u * b)) + u * (b * (deriv (deriv h) (a + u * b) * b))) u :=
      (hasDerivAt_id u).mul (h2.const_mul b)
    exact (h3.sub h1).congr_deriv (by ring)
  have hint :
      IntervalIntegrable (fun u : ℝ ↦ b ^ 2 * (u * deriv (deriv h) (a + u * b))) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      b ^ 2 * (u * deriv (deriv h) (a + u * b))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [F] at hftc
  simp only [one_mul, zero_mul, add_zero] at hftc
  linarith

/-- **Stein's method convergence criterion for the standard normal distribution**: if `W n` are
measurable and integrable real random variables on probability spaces `(Ω n, P n)` such that
`∫ ω, (W n ω * h (W n ω) - deriv h (W n ω)) ∂(P n) → 0` for every `h ∈ C²(ℝ)` satisfying
`|h| ≤ 1`, `|h'| ≤ 1`, and `|h''| ≤ 2`, then `W n` converges in distribution to
`ProbabilityTheory.gaussianReal 0 1`. -/
theorem tendstoInDistribution_gaussianReal_of_stein
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ∀ n, Ω n → ℝ} (hW_meas : ∀ n, Measurable (W n))
    (hW_int : ∀ n, Integrable (W n) (P n))
    (hstein : ∀ h : ℝ → ℝ, ContDiff ℝ 2 h →
      (∀ x, |h x| ≤ 1) → (∀ x, |deriv h x| ≤ 1) → (∀ x, |deriv (deriv h) x| ≤ 2) →
      Filter.Tendsto (fun n ↦ ∫ ω, (W n ω * h (W n ω) - deriv h (W n ω)) ∂(P n))
        Filter.atTop (nhds 0)) :
    MeasureTheory.TendstoInDistribution W Filter.atTop (id : ℝ → ℝ) P
      (ProbabilityTheory.gaussianReal 0 1) := by
  refine ⟨fun n ↦ (hW_meas n).aemeasurable, aemeasurable_id, ?_⟩
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γPM : ProbabilityMeasure ℝ := ⟨γ, inferInstance⟩
  let μPM : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(P n).map (W n), inferInstance⟩
  have h_eq_γPM : (⟨γ.map id, inferInstance⟩ : ProbabilityMeasure ℝ) = γPM :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  change Tendsto μPM atTop (𝓝 ⟨γ.map id, inferInstance⟩)
  rw [h_eq_γPM, tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  let M : ℝ := max 1 (L : ℝ)
  have hM_ge : 1 ≤ M := le_max_left 1 _
  have hL_le_M : (L : ℝ) ≤ M := le_max_right 1 _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hM_inv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hM_inv_le : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM_ge
  let f₁ : ℝ → ℝ := fun u ↦ M⁻¹ * f u
  have hf₁_lip : LipschitzWith 1 f₁ := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [f₁, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hM_inv_pos, NNReal.coe_one,
      one_mul]
    calc M⁻¹ * |f u - f v|
        ≤ M⁻¹ * ((L : ℝ) * |u - v|) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hL.dist_le_mul u v)
            hM_inv_pos.le
      _ ≤ M⁻¹ * (M * |u - v|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_le_M (abs_nonneg _))
            hM_inv_pos.le
      _ = |u - v| := inv_mul_cancel_left₀ hM_pos.ne' _
  have hf_bound : ∀ u, |f u| ≤ C + |f 0| := fun u ↦ by
    have hu0 : |f u - f 0| ≤ C := by simpa [Real.dist_eq] using hC u 0
    linarith [abs_sub_abs_le_abs_sub (f u) (f 0)]
  have hf₁_bound : ∀ u, |f₁ u| ≤ C + |f 0| := fun u ↦ by
    dsimp only [f₁]
    rw [abs_mul, abs_of_pos hM_inv_pos]
    calc M⁻¹ * |f u| ≤ 1 * |f u| := mul_le_mul_of_nonneg_right hM_inv_le (abs_nonneg _)
      _ = |f u| := one_mul _
      _ ≤ C + |f 0| := hf_bound u
  have hf₁_tendsto :
      Tendsto (fun n ↦ ∫ ω, f₁ (W n ω) ∂(P n)) atTop (𝓝 (∫ z, f₁ z ∂γ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := ε / 4
    have hδ : 0 < δ := by positivity
    obtain ⟨g, hg_smooth, hg_lip, hg_dist⟩ :=
      hf₁_lip.exists_contDiff_lipschitzWith_dist_lt hδ
    have hg_c1 : ContDiff ℝ 1 g := hg_smooth.of_le (by simp)
    have hg_d1 : ∀ w, |deriv g w| ≤ 1 := fun w ↦ by
      simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (𝕜 := ℝ) hg_lip (x₀ := w)
    let h : ℝ → ℝ := ProbabilityTheory.normalSteinSol g
    have hh_c2 : ContDiff ℝ 2 h :=
      ProbabilityTheory.contDiff_two_normalSteinSol hg_c1 (L := 1)
        (fun w ↦ by simpa using hg_d1 w)
    have hh_b0 : ∀ x, |h x| ≤ 1 := fun x ↦
      (ProbabilityTheory.abs_normalSteinSol_le_of_lipschitzWith hg_lip x).trans_eq (by simp)
    have hh_b1 : ∀ x, |deriv h x| ≤ 1 := fun x ↦
      (ProbabilityTheory.abs_deriv_normalSteinSol_le_of_lipschitzWith hg_lip x).trans_eq (by simp)
    have hh_b2 : ∀ x, |deriv (deriv h) x| ≤ 2 := fun x ↦
      (ProbabilityTheory.abs_deriv_deriv_normalSteinSol_le hg_c1.differentiable_one (L := 1)
        (fun w ↦ by simpa using hg_d1 w) x).trans_eq (by norm_num)
    have hstein_g := hstein h hh_c2 hh_b0 hh_b1 hh_b2
    rw [Metric.tendsto_nhds] at hstein_g
    filter_upwards [hstein_g (ε / 2) (by positivity)] with n hn
    have hg_int_γ : Integrable g γ :=
      ProbabilityTheory.integrable_gaussianReal_of_lipschitzWith hg_lip 0 1
    have hg_bound_lip : ∀ y, |g y| ≤ |y| + |g 0| := fun y ↦ by
      have hy0 : |g y - g 0| ≤ |y| := by simpa [Real.dist_eq] using hg_lip.dist_le_mul y 0
      linarith [abs_sub_abs_le_abs_sub (g y) (g 0)]
    have hg_int_P : Integrable (fun ω ↦ g (W n ω)) (P n) := by
      refine ((hW_int n).norm.add (integrable_const |g 0|)).mono'
        (hg_c1.continuous.measurable.comp (hW_meas n)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      simpa [Real.norm_eq_abs] using hg_bound_lip (W n ω)
    have hstein_eq :
        (∫ ω, (W n ω * h (W n ω) - deriv h (W n ω)) ∂(P n)) =
          (∫ z, g z ∂γ) - ∫ ω, g (W n ω) ∂(P n) := by
      have hcongr :
          (fun ω ↦ W n ω * h (W n ω) - deriv h (W n ω)) =
            fun ω ↦ (∫ z, g z ∂γ) - g (W n ω) := by
        ext ω
        have hode := ProbabilityTheory.normalSteinOp_normalSteinSol
          hg_c1.continuous hg_int_γ (W n ω)
        rw [ProbabilityTheory.normalSteinOp_apply] at hode
        linarith
      rw [hcongr, integral_sub (integrable_const _) hg_int_P, integral_const, probReal_univ,
        one_smul]
    have hf₁_int_P : Integrable (fun ω ↦ f₁ (W n ω)) (P n) :=
      Integrable.of_bound (hf₁_lip.continuous.measurable.comp (hW_meas n)).aestronglyMeasurable
        (C + |f 0|) (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs] using hf₁_bound (W n ω))
    have hf₁_int_γ : Integrable f₁ γ :=
      Integrable.of_bound hf₁_lip.continuous.aestronglyMeasurable
        (C + |f 0|) (ae_of_all _ fun z ↦ by
          simpa [Real.norm_eq_abs] using hf₁_bound z)
    have herr_P : |∫ ω, f₁ (W n ω) ∂(P n) - ∫ ω, g (W n ω) ∂(P n)| ≤ δ := by
      rw [← integral_sub hf₁_int_P hg_int_P]
      calc |∫ ω, (f₁ (W n ω) - g (W n ω)) ∂(P n)|
          ≤ ∫ ω, |f₁ (W n ω) - g (W n ω)| ∂(P n) := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, δ ∂(P n) := by
            refine integral_mono (hf₁_int_P.sub hg_int_P).abs (integrable_const δ) fun ω ↦ ?_
            have hd := (hg_dist (W n ω)).le
            rwa [Real.dist_eq, abs_sub_comm] at hd
        _ = δ := by rw [integral_const, probReal_univ, one_smul]
    have herr_γ : |∫ z, g z ∂γ - ∫ z, f₁ z ∂γ| ≤ δ := by
      rw [← integral_sub hg_int_γ hf₁_int_γ]
      calc |∫ z, (g z - f₁ z) ∂γ|
          ≤ ∫ z, |g z - f₁ z| ∂γ := abs_integral_le_integral_abs
        _ ≤ ∫ _z, δ ∂γ := by
            refine integral_mono (hg_int_γ.sub hf₁_int_γ).abs (integrable_const δ) fun z ↦ ?_
            have hd := (hg_dist z).le
            rwa [Real.dist_eq] at hd
        _ = δ := by rw [integral_const, probReal_univ, one_smul]
    rw [Real.dist_eq, sub_zero, hstein_eq, abs_sub_comm] at hn
    rw [Real.dist_eq]
    calc |∫ ω, f₁ (W n ω) ∂(P n) - ∫ z, f₁ z ∂γ|
        = |(∫ ω, f₁ (W n ω) ∂(P n) - ∫ ω, g (W n ω) ∂(P n)) +
            ((∫ ω, g (W n ω) ∂(P n) - ∫ z, g z ∂γ) +
            (∫ z, g z ∂γ - ∫ z, f₁ z ∂γ))| := by ring_nf
      _ ≤ |∫ ω, f₁ (W n ω) ∂(P n) - ∫ ω, g (W n ω) ∂(P n)| +
            (|∫ ω, g (W n ω) ∂(P n) - ∫ z, g z ∂γ| +
            |∫ z, g z ∂γ - ∫ z, f₁ z ∂γ|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ < δ + (ε / 2 + δ) := add_lt_add_of_le_of_lt herr_P (add_lt_add_of_lt_of_le hn herr_γ)
      _ = ε := by dsimp only [δ]; ring
  have hf_tendsto := hf₁_tendsto.const_mul M
  refine (hf_tendsto.congr' (Eventually.of_forall fun n ↦ ?_)).trans_eq ?_
  · simp only [ProbabilityMeasure.coe_mk, μPM]
    rw [integral_map (hW_meas n).aemeasurable hL.continuous.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [f₁]
    exact mul_inv_cancel_left₀ hM_pos.ne' _
  · simp only [ProbabilityMeasure.coe_mk, γPM]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [f₁]
    exact mul_inv_cancel_left₀ hM_pos.ne' _

/-- **Unit-sphere Cramér–Wold convergence criterion for standard multivariate Gaussian laws**:
if `W n : Ω n → EuclideanSpace ℝ (Fin p)` are measurable random vectors on probability spaces
`(Ω n, P n)` such that `⟪W n ·, α⟫` converges in distribution to
`ProbabilityTheory.gaussianReal 0 1` for every unit vector `α : EuclideanSpace ℝ (Fin p)`
(`‖α‖ = 1`), then `W n` converges in distribution to
`ProbabilityTheory.multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_multivariateGaussian_of_unit_inner
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p : ℕ} {W : ∀ n, Ω n → EuclideanSpace ℝ (Fin p)}
    (hW : ∀ n, Measurable (W n))
    (h_unit : ∀ α : EuclideanSpace ℝ (Fin p), ‖α‖ = 1 →
      MeasureTheory.TendstoInDistribution (fun n ω ↦ ⟪W n ω, α⟫) Filter.atTop (id : ℝ → ℝ) P
        (ProbabilityTheory.gaussianReal 0 1)) :
    MeasureTheory.TendstoInDistribution W Filter.atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) P
      (ProbabilityTheory.multivariateGaussian 0 1) := by
  rw [ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff
    Matrix.PosSemidef.one (fun n ↦ (hW n).aemeasurable) ProbabilityTheory.HasLaw.id]
  intro u
  by_cases hu : u = 0
  · subst hu
    simp only [inner_zero_right, WithLp.ofLp_zero, Matrix.mulVec_zero,
      dotProduct_zero, NNReal.mk_zero, gaussianReal_zero_var]
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
    have hmap_n (n : ℕ) : (P n).map (fun _ : Ω n ↦ (0 : ℝ)) = Measure.dirac 0 := by
      rw [Measure.map_const, measure_univ, one_smul]
    have hmap_lim : (Measure.dirac (0 : ℝ)).map id = Measure.dirac 0 := Measure.map_id
    simp_rw [hmap_n, hmap_lim]
    exact tendsto_const_nhds
  · set c : ℝ := ‖u‖
    have hc_pos : 0 < c := norm_pos_iff.mpr hu
    let α : EuclideanSpace ℝ (Fin p) := c⁻¹ • u
    have hα_norm : ‖α‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
    have hcomp := (h_unit α hα_norm).continuous_comp
      (g := fun t : ℝ ↦ c * t) (continuous_const.mul continuous_id)
    have hseq : (fun n ↦ (fun t : ℝ ↦ c * t) ∘ fun ω ↦ ⟪W n ω, α⟫) = fun n ω ↦ ⟪W n ω, u⟫ := by
      ext n ω
      dsimp only [Function.comp_apply, α]
      rw [real_inner_smul_right, mul_inv_cancel_left₀ hc_pos.ne']
    rw [hseq] at hcomp
    refine ⟨hcomp.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hmap_lim :
        (ProbabilityTheory.gaussianReal 0 1).map (fun t : ℝ ↦ c * t) =
          ProbabilityTheory.gaussianReal ⟪(0 : EuclideanSpace ℝ (Fin p)), u⟫
            (NNReal.mk (u.ofLp ⬝ᵥ (1 : Matrix (Fin p) (Fin p) ℝ).mulVec u.ofLp)
              (Matrix.PosSemidef.one.dotProduct_mulVec_nonneg u.ofLp)) := by
      rw [gaussianReal_map_const_mul, inner_zero_left, mul_zero]
      congr 1
      apply NNReal.coe_injective
      simp only [NNReal.coe_mk, mul_one, Matrix.one_mulVec]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hpm :
        (⟨(ProbabilityTheory.gaussianReal 0 1).map ((fun t : ℝ ↦ c * t) ∘ id), inferInstance⟩ :
          ProbabilityMeasure ℝ) =
        ⟨(ProbabilityTheory.gaussianReal ⟪(0 : EuclideanSpace ℝ (Fin p)), u⟫
          (NNReal.mk (u.ofLp ⬝ᵥ (1 : Matrix (Fin p) (Fin p) ℝ).mulVec u.ofLp)
            (Matrix.PosSemidef.one.dotProduct_mulVec_nonneg u.ofLp))).map id,
          inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.coe_mk, Function.comp_id, Measure.map_id]
      exact hmap_lim
    exact hpm ▸ hcomp.tendsto

end Papers.arxiv_2404_01977
