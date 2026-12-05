module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edwin Fong, Andrew Yiu, "Asymptotics for
   parametric martingale posteriors", arXiv:2410.17692, https://arxiv.org/abs/2410.17692, DOI:
   https://doi.org/10.1093/biomet/asag007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17692.BernsteinVonMisesCLT
public import PaperLib.Probability.CentralLimitTheorem.StableSlutsky

import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Predictive CLT, Multivariate Bernstein–von Mises & Tempered Scaling
  (`Section 5.1`, `Appendix F`)

This module formalizes the multivariate extensions of the predictive central limit theorem and
Bernstein–von Mises theorem from Section 5.1 and Appendix F of Edwin Fong and Andrew Yiu,
*"Asymptotics for parametric martingale posteriors"* (`arXiv:2410.17692`), together with the
tempered step-size scaling (`Sections 4.4 & 5.3`):

* **Tempered Step-Size Scaling (`th_bvm_tempered`, Sections 4.4 & 5.3)**: scaling step sizes by
  `a > 0` (`α_{n, i} = a (n + i)⁻¹`) rescales the asymptotic Bernstein–von Mises variance by `a²`.
* **Proposition F.1 (`prop_Z4_mv`, `\ref{prop:Z4_mv}`)**: fourth-moment norm bound
  `E_θ[‖Z(θ, Y)‖^4] ≤ B + C ‖θ‖^4` implies uniform fourth-moment boundedness of `‖θ_N‖^4` and
  `‖Z_N‖^4` and uniform integrability of `(⟨t, Z_N⟩^2)_{N > n}` for all `t ∈ ℝ^p`
  (`SatisfiesUIMv`, `\ref{as:UI_mv}`).
* **Theorem 4 (`th_pred_CLT_mv`, `\ref{th:pred_CLT_mv}`)**: via the stable Cramér–Wold device
  (`ProbabilityTheory.tendstoStablyKernel_multivariateGaussian_iff`) and positive-definite matrix
  square-root whitening (`ProbabilityTheory.cfc_sqrt_multivariateGaussian_mixing_of_tendsto_ae`),
  `r_N⁻¹ (θ_∞ - θ_N) → N(0, ℐ(θ_∞)⁻¹)` `ℱ_∞`-stably and
  `\widehat{\Sigma}_N^{-1/2} (θ_∞ - θ_N) → N(0, I_p)` `ℱ_∞`-mixing, where
  `\widehat{\Sigma}_N = r_N^2 ℐ(θ_N)^{-1}`.
* **Theorem 5 (`th_bvm_mv_cw`, `\ref{app:th:bvm_as_mv_cw}`, `th_bvm_mv`, `th_bvm_as_mv`,
  `\ref{th:bvm_as_mv}`)**: for deterministic `θ_n → θ^*` and strongly consistent estimators
  `θ_hat_n → θ^*` `P^*`-almost surely, `r_n⁻¹ (θ_{n, ∞} - θ_n) → N(0, ℐ(θ^*)⁻¹)` in distribution.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17692

/-! ### 1. Tempered Step-Size Bernstein–von Mises Scaling (`Sections 4.4 & 5.3`) -/

section TemperedScaling

/-- **Tempered Step-Size Bernstein–von Mises Scaling (`Sections 4.4 & 5.3`, eq. 611)**:
scaling the learning rate by `a > 0` (`α_{n, i} = a (n + i)⁻¹`) rescales the asymptotic posterior
variance by `a²`, yielding `r_n⁻¹ (θ_{n, ∞} - θ_n) → N(0, a² ℐ(θ^*)⁻¹)` in distribution. -/
theorem th_bvm_tempered {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ_star : ℝ} (hBvM : SatisfiesBvMAssumption M θ_star)
    {a : ℝ} (ha : 0 < a)
    {Ω : ℕ → Type*} [instMeas : ∀ n, MeasurableSpace (Ω n)]
    (θ_init : ℕ → ℝ) (hconv : Tendsto θ_init atTop (𝓝 θ_star))
    (row : ∀ n, PredictiveResamplingProcess M (Ω := Ω n))
    (h_n0 : ∀ n, (row n).n = 0)
    (h_init : ∀ n, (row n).θ_init = θ_init n)
    (h_step : ∀ n i, (row n).α i = a * ((n + i : ℕ) : ℝ)⁻¹) :
    let v_star_a : ℝ≥0 := NNReal.mk (a ^ 2 * (M.fisherInfo θ_star)⁻¹)
      (mul_nonneg (sq_nonneg a) (inv_nonneg.mpr (hEx.fisherInfo_pos θ_star
        (hBvM.1.choose_spec.2.1 (Metric.mem_ball_self hBvM.1.choose_spec.1))).le))
    TendstoInDistribution
      (fun n ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ * ((row n).thetaLimit ω - θ_init n))
      atTop (id : ℝ → ℝ) (fun n ↦ (row n).P) (gaussianReal 0 v_star_a) := by
  intro v_star_a
  let M_a : UnivariateParametricModel 𝒴 :=
    { Θ := M.Θ
      μ := M.μ
      p := M.p
      s := fun θ y ↦ a⁻¹ * M.s θ y
      fisherInfo := fun θ ↦ a⁻¹ ^ 2 * M.fisherInfo θ
      measurable_p := M.measurable_p
      measurable_s_uncurry := measurable_const.mul M.measurable_s_uncurry
      measurable_fisherInfo := measurable_const.mul M.measurable_fisherInfo
      p_nonneg := M.p_nonneg
      integral_p_eq_one := M.integral_p_eq_one }
  have hnat_a (θ : ℝ) (y : 𝒴) : M_a.naturalGrad θ y = a * M.naturalGrad θ y := by
    simp only [UnivariateParametricModel.naturalGrad_apply, M_a]
    field_simp [ha.ne']
  have hEx_a : SatisfiesExistenceAssumption M_a :=
    { integrable_score := fun θ hθ ↦ by
        have h1 : (fun y ↦ M_a.s θ y * M_a.p θ y) = fun y ↦ a⁻¹ * (M.s θ y * M.p θ y) := by
          ext y; dsimp only [M_a]; ring
        rw [h1]; exact (hEx.integrable_score θ hθ).const_mul a⁻¹
      integral_score_eq_zero := fun θ hθ ↦ by
        have h1 : (fun y ↦ M_a.s θ y * M_a.p θ y) = fun y ↦ a⁻¹ * (M.s θ y * M.p θ y) := by
          ext y; dsimp only [M_a]; ring
        rw [h1, integral_const_mul, hEx.integral_score_eq_zero θ hθ, mul_zero]
      integrable_score_sq := fun θ hθ ↦ by
        have h1 : (fun y ↦ M_a.s θ y ^ 2 * M_a.p θ y) =
            fun y ↦ a⁻¹ ^ 2 * (M.s θ y ^ 2 * M.p θ y) := by ext y; dsimp only [M_a]; ring
        rw [h1]; exact (hEx.integrable_score_sq θ hθ).const_mul _
      fisherInfo_eq := fun θ hθ ↦ by
        have h1 : (fun y ↦ M_a.s θ y ^ 2 * M_a.p θ y) =
            fun y ↦ a⁻¹ ^ 2 * (M.s θ y ^ 2 * M.p θ y) := by ext y; dsimp only [M_a]; ring
        dsimp only [M_a] at h1 ⊢
        rw [h1, integral_const_mul, hEx.fisherInfo_eq θ hθ]
      continuousAt_fisherInfo := fun θ hθ ↦
        continuousAt_const.mul (hEx.continuousAt_fisherInfo θ hθ)
      fisherInfo_pos := fun θ hθ ↦
        mul_pos (sq_pos_of_pos (inv_pos.mpr ha)) (hEx.fisherInfo_pos θ hθ) }
  have hZ4_a : SatisfiesFourthMomentPolyBound M_a := by
    obtain ⟨B, C, hB, hC, hBC⟩ := hBvM.2
    refine ⟨a ^ 4 * B, a ^ 4 * C, by positivity, by positivity, fun θ hθ ↦ ?_⟩
    have h1 : (fun y ↦ M_a.naturalGrad θ y ^ 4 * M_a.p θ y) =
        fun y ↦ a ^ 4 * (M.naturalGrad θ y ^ 4 * M.p θ y) := by
      ext y; rw [hnat_a]; dsimp only [M_a]; ring
    rw [h1]
    refine ⟨(hBC θ hθ).1.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc a ^ 4 * ∫ y, M.naturalGrad θ y ^ 4 * M.p θ y ∂M.μ
        ≤ a ^ 4 * (B + C * θ ^ 4) := mul_le_mul_of_nonneg_left (hBC θ hθ).2 (by positivity)
      _ = a ^ 4 * B + a ^ 4 * C * θ ^ 4 := by ring
  have hBvM_a : SatisfiesBvMAssumption M_a θ_star := by
    obtain ⟨r, hr, hsub, hC1⟩ := hBvM.1
    refine ⟨⟨r, hr, hsub, ?_⟩, hZ4_a⟩
    have heq : (fun θ ↦ (M_a.fisherInfo θ)⁻¹) = fun θ ↦ a ^ 2 * (M.fisherInfo θ)⁻¹ := by
      ext θ; dsimp only [M_a]; field_simp [ha.ne']
    rw [heq]
    exact contDiffOn_const.mul hC1
  let arr_a : DoubleIndexedResamplingArray M_a :=
    { Ω := Ω
      instMeas := instMeas
      θ_init := θ_init
      row := fun n ↦
        { n := (row n).n
          θ_init := (row n).θ_init
          α := fun i ↦ ((n + i : ℕ) : ℝ)⁻¹
          robbinsMonro :=
            { nonneg := fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
              not_summable := fun hsum ↦ by
                have hrm := (robbinsMonroSteps_invStep n).not_summable
                apply hrm
                refine hsum.congr fun k ↦ ?_
                have hidx : n + ((row n).n + 1 + k) = n + 1 + k := by rw [h_n0 n]; omega
                simp [invStep_def, hidx]
              summable_sq := by
                refine (robbinsMonroSteps_invStep n).summable_sq.congr fun k ↦ ?_
                have hidx : n + 1 + k = n + ((row n).n + 1 + k) := by rw [h_n0 n]; omega
                simp [invStep_def, hidx] }
          ℱ := (row n).ℱ
          P := (row n).P
          isProbabilityMeasure := (row n).isProbabilityMeasure
          θ := (row n).θ
          Y := (row n).Y
          stronglyMeasurable_θ := (row n).stronglyMeasurable_θ
          stronglyMeasurable_Y := (row n).stronglyMeasurable_Y
          θ_init_mem := (row n).θ_init_mem
          θ_mem := (row n).θ_mem
          θ_eq_init := (row n).θ_eq_init
          update_eq := fun N hN ω ↦ by
            rw [(row n).update_eq N hN ω, h_step n N]
            simp only [hnat_a]
            ring
          condExp_predictive := (row n).condExp_predictive }
      row_n_eq_zero := h_n0
      row_init_eq := h_init
      row_step_eq := fun _ _ ↦ rfl }
  have h2 := (th_bvm hEx_a hBvM_a arr_a hconv).2
  have hv_eq : NNReal.mk (M_a.fisherInfo θ_star)⁻¹
      (inv_nonneg.mpr (hEx_a.fisherInfo_pos θ_star
        (hBvM_a.1.choose_spec.2.1 (Metric.mem_ball_self hBvM_a.1.choose_spec.1))).le) =
      v_star_a := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mk, v_star_a, M_a]
    field_simp [ha.ne']
  rw [hv_eq] at h2
  exact h2

end TemperedScaling

/-! ### 2. Multivariate Predictive Resampling Dynamics & Proposition F.1 (`\ref{prop:Z4_mv}`) -/

section MultivariateSetup

/-- Multivariate predictive resampling stochastic process `(θ_N, Y_N)_{N > n}` in
`EuclideanSpace ℝ (Fin p)` (`\ref{eq:sgd}`). -/
structure MultivariateResamplingProcess {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : MultivariateParametricModel p 𝒴) {Ω : Type*} [MeasurableSpace Ω] where
  /-- Predictive resampling probability measure `P`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Filtration `ℱ_N = σ(Y_{n+1}, ..., Y_N)` (`ℱ_k = ℱ_n` for `k ≤ n`). -/
  ℱ : Filtration ℕ ‹MeasurableSpace Ω›
  /-- Number of observed samples `n`. -/
  n : ℕ
  /-- Initial parameter estimate `θ_n ∈ Θ`. -/
  θ_init : EuclideanSpace ℝ (Fin p)
  /-- Membership `θ_init ∈ Θ`. -/
  θ_init_mem : θ_init ∈ M.Θ
  /-- Learning-rate sequence `α_N`. -/
  α : ℕ → ℝ
  /-- Robbins–Monro condition `\ref{eq:alpha}`. -/
  robbinsMonro : RobbinsMonroSteps α n
  /-- Imputed observation sequence `Y_N`. -/
  Y : ℕ → Ω → 𝒴
  /-- Parameter trajectory `θ_N`. -/
  θ : ℕ → Ω → EuclideanSpace ℝ (Fin p)
  /-- Adaptedness of `Y_N` to `ℱ_N`. -/
  stronglyMeasurable_Y : ∀ N, Measurable[ℱ N] (Y N)
  /-- Adaptedness of `θ_N` to `ℱ_N`. -/
  stronglyMeasurable_θ : ∀ N, StronglyMeasurable[ℱ N] (θ N)
  /-- Parameter trajectory stays in `Θ`. -/
  θ_mem : ∀ N ω, θ N ω ∈ M.Θ
  /-- Initial condition `θ_k = θ_n` for `k ≤ n`. -/
  θ_eq_init : ∀ k ≤ n, ∀ ω, θ k ω = θ_init
  /-- Recursive natural-gradient update `θ_N = θ_{N-1} + α_N Z_N` for `N > n`. -/
  update_eq : ∀ N > n, ∀ ω,
    θ N ω = θ (N - 1) ω + α N • M.naturalGrad (θ (N - 1) ω) (Y N ω)
  /-- Joint measurability of `(θ, y) ↦ s(θ, y)`. -/
  measurable_score_uncurry : Measurable (Function.uncurry M.score)
  /-- Measurability of `θ ↦ ℐ(θ)`. -/
  measurable_fisherInfo : Measurable M.fisherInfo
  /-- Predictive resampling law `Y_{N+1} | ℱ_N ~ p_{θ_N} dμ` for `N ≥ n`. -/
  condExp_predictive : ∀ N ≥ n, ∀ g : EuclideanSpace ℝ (Fin p) → 𝒴 → ℝ,
    Measurable (Function.uncurry g) →
    (∀ θ ∈ M.Θ, Integrable (fun y ↦ g θ y * M.density θ y) M.μ) →
    Integrable (fun ω ↦ g (θ N ω) (Y (N + 1) ω)) P ∧
      P[fun ω ↦ g (θ N ω) (Y (N + 1) ω) | ℱ N] =ᵐ[P]
        fun ω ↦ ∫ y, g (θ N ω) y * M.density (θ N ω) y ∂M.μ

attribute [instance] MultivariateResamplingProcess.isProbabilityMeasure

/-- Multivariate natural gradient sequence `Z_N = ℐ(θ_{N-1})⁻¹ s(θ_{N-1}, Y_N)`. -/
noncomputable def MultivariateResamplingProcess.naturalGradSeq {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  M.naturalGrad (proc.θ (N - 1) ω) (proc.Y N ω)

lemma MultivariateResamplingProcess.naturalGradSeq_def {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    proc.naturalGradSeq N ω = M.naturalGrad (proc.θ (N - 1) ω) (proc.Y N ω) := rfl

/-- Multivariate martingale difference sequence `X_N = θ_N - θ_{N-1}` for `N > n`. -/
noncomputable def MultivariateResamplingProcess.diffSeq {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  if proc.n < N then proc.θ N ω - proc.θ (N - 1) ω else 0

lemma MultivariateResamplingProcess.diffSeq_def {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    proc.diffSeq N ω = if proc.n < N then proc.θ N ω - proc.θ (N - 1) ω else 0 := rfl

/-- **Assumption F.2 (`\ref{as:UI_mv}`)**: for every `t ∈ ℝ^p`, the squared Cramér–Wold
natural-gradient sequence `(⟨t, Z_N⟩^2)_{N > n}` is uniformly integrable. -/
def SatisfiesUIMv {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) : Prop :=
  ∀ t : EuclideanSpace ℝ (Fin p),
    IsUnifIntegrable (fun k : ℕ ↦ fun ω ↦ ⟪t, proc.naturalGradSeq (proc.n + 1 + k) ω⟫ ^ 2)
      (fun _ ↦ proc.P)

/-- Asymptotic multivariate predictive covariance estimator `\widehat{\Sigma}_N = r_N^2 ℐ(θ_N)^{-1}`
(`\ref{eq:pred_as_cov}`). -/
noncomputable def approxPredCovMv {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : MultivariateParametricModel p 𝒴) (α : ℕ → ℝ) (θ_N : EuclideanSpace ℝ (Fin p)) (N : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  tailStepSqSum α N • (M.fisherInfo θ_N)⁻¹

/-- Euclidean-norm fourth-power step bound (`Appendix F`, eqs. 1502–1526): for `0 ≤ a ≤ α_sup`,
`‖x + a • z‖^4 ≤ (1 + (6 + 4 α_sup) a^2) ‖x‖^4 + 4 a ‖x‖^2 ⟪x, z⟫ +`
`(6 + 4 α_sup + α_sup^2) a^2 ‖z‖^4`. -/
lemma norm_add_smul_pow_four_le {p : ℕ} (x z : EuclideanSpace ℝ (Fin p)) {a α_sup : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ α_sup) :
    ‖x + a • z‖ ^ 4 ≤
      (1 + (6 + 4 * α_sup) * a ^ 2) * ‖x‖ ^ 4 + 4 * a * ‖x‖ ^ 2 * ⟪x, z⟫ +
        ((6 + 4 * α_sup + α_sup ^ 2) * a ^ 2) * ‖z‖ ^ 4 := by
  have hα_nn : 0 ≤ α_sup := ha0.trans ha
  have hsq : ‖x + a • z‖ ^ 2 = ‖x‖ ^ 2 + 2 * a * ⟪x, z⟫ + a ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha0]
    ring
  have hpow4 : ‖x + a • z‖ ^ 4 =
      ‖x‖ ^ 4 + 4 * a * ‖x‖ ^ 2 * ⟪x, z⟫ +
        (4 * a ^ 2 * ⟪x, z⟫ ^ 2 + 2 * a ^ 2 * ‖x‖ ^ 2 * ‖z‖ ^ 2) +
        4 * a ^ 3 * (⟪x, z⟫ * ‖z‖ ^ 2) + a ^ 4 * ‖z‖ ^ 4 := by
    calc ‖x + a • z‖ ^ 4 = (‖x + a • z‖ ^ 2) ^ 2 := by ring
      _ = (‖x‖ ^ 2 + 2 * a * ⟪x, z⟫ + a ^ 2 * ‖z‖ ^ 2) ^ 2 := by rw [hsq]
      _ = _ := by ring
  have hcs : |⟪x, z⟫| ≤ ‖x‖ * ‖z‖ := abs_real_inner_le_norm x z
  have hcs2 : ⟪x, z⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖z‖ ^ 2 := by
    calc ⟪x, z⟫ ^ 2 = |⟪x, z⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖x‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖x‖ ^ 2 * ‖z‖ ^ 2 := by ring
  have hcs3 : ⟪x, z⟫ * ‖z‖ ^ 2 ≤ ‖x‖ * ‖z‖ ^ 3 := by
    calc ⟪x, z⟫ * ‖z‖ ^ 2 ≤ |⟪x, z⟫| * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ (‖x‖ * ‖z‖) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
      _ = ‖x‖ * ‖z‖ ^ 3 := by ring
  have h22 : ‖x‖ ^ 2 * ‖z‖ ^ 2 ≤ ‖x‖ ^ 4 + ‖z‖ ^ 4 := by
    nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖z‖ ^ 2), sq_nonneg (‖x‖ * ‖z‖)]
  have h13 := mul_pow_three_le_pow_four_add ‖x‖ ‖z‖
  have ha3 : a ^ 3 ≤ a ^ 2 * α_sup := by
    calc a ^ 3 = a ^ 2 * a := by ring
      _ ≤ a ^ 2 * α_sup := mul_le_mul_of_nonneg_left ha (sq_nonneg a)
  have ha4 : a ^ 4 ≤ a ^ 2 * α_sup ^ 2 := by
    calc a ^ 4 = a ^ 2 * a ^ 2 := by ring
      _ ≤ a ^ 2 * α_sup ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha 2) (sq_nonneg a)
  have hx4z4 : 0 ≤ ‖x‖ ^ 4 + ‖z‖ ^ 4 := by positivity
  have hz4 : 0 ≤ ‖z‖ ^ 4 := by positivity
  calc ‖x + a • z‖ ^ 4
      ≤ ‖x‖ ^ 4 + 4 * a * ‖x‖ ^ 2 * ⟪x, z⟫ +
          6 * a ^ 2 * (‖x‖ ^ 4 + ‖z‖ ^ 4) +
          4 * (a ^ 2 * α_sup) * (‖x‖ ^ 4 + ‖z‖ ^ 4) +
          (a ^ 2 * α_sup ^ 2) * ‖z‖ ^ 4 := by
        rw [hpow4]
        have t1 : 4 * a ^ 2 * ⟪x, z⟫ ^ 2 + 2 * a ^ 2 * ‖x‖ ^ 2 * ‖z‖ ^ 2 ≤
            6 * a ^ 2 * (‖x‖ ^ 4 + ‖z‖ ^ 4) := by
          calc 4 * a ^ 2 * ⟪x, z⟫ ^ 2 + 2 * a ^ 2 * ‖x‖ ^ 2 * ‖z‖ ^ 2
              ≤ 4 * a ^ 2 * (‖x‖ ^ 2 * ‖z‖ ^ 2) + 2 * a ^ 2 * ‖x‖ ^ 2 * ‖z‖ ^ 2 := by gcongr
            _ = 6 * a ^ 2 * (‖x‖ ^ 2 * ‖z‖ ^ 2) := by ring
            _ ≤ 6 * a ^ 2 * (‖x‖ ^ 4 + ‖z‖ ^ 4) := by gcongr
        have t2 : 4 * a ^ 3 * (⟪x, z⟫ * ‖z‖ ^ 2) ≤
            4 * (a ^ 2 * α_sup) * (‖x‖ ^ 4 + ‖z‖ ^ 4) := by
          calc 4 * a ^ 3 * (⟪x, z⟫ * ‖z‖ ^ 2)
              ≤ 4 * a ^ 3 * (‖x‖ * ‖z‖ ^ 3) := by gcongr
            _ ≤ 4 * (a ^ 2 * α_sup) * (‖x‖ * ‖z‖ ^ 3) := by gcongr
            _ ≤ 4 * (a ^ 2 * α_sup) * (‖x‖ ^ 4 + ‖z‖ ^ 4) := by gcongr
        have t3 : a ^ 4 * ‖z‖ ^ 4 ≤ (a ^ 2 * α_sup ^ 2) * ‖z‖ ^ 4 := by gcongr
        linarith
    _ = (1 + (6 + 4 * α_sup) * a ^ 2) * ‖x‖ ^ 4 + 4 * a * ‖x‖ ^ 2 * ⟪x, z⟫ +
          ((6 + 4 * α_sup + α_sup ^ 2) * a ^ 2) * ‖z‖ ^ 4 := by ring

private lemma integrable_finset_sum_mv {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_mv {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_mv s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma inner_toEuclideanLin_eq_sum {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (t s : EuclideanSpace ℝ (Fin p)) :
    ⟪t, Matrix.toEuclideanLin A s⟫ =
      ∑ j : Fin p, ∑ k : Fin p, t.ofLp j * (A j k * s.ofLp k) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  change ∑ j : Fin p, (A.mulVec s.ofLp) j * t.ofLp j = _
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

lemma SatisfiesExistenceMv.fisherInfo_transpose {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) :
    (M.fisherInfo θ)ᵀ = M.fisherInfo θ := by
  ext j k
  simp only [Matrix.transpose_apply, hEx.fisherInfo_eq θ hθ]
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

lemma SatisfiesExistenceMv.fisherInfo_isHermitian {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) :
    (M.fisherInfo θ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hEx.fisherInfo_transpose hθ

lemma SatisfiesExistenceMv.fisherInfo_inv_transpose {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) :
    ((M.fisherInfo θ)⁻¹)ᵀ = (M.fisherInfo θ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hEx.fisherInfo_transpose hθ]

lemma SatisfiesExistenceMv.continuousAt_fisherInfo_matrix {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) :
    ContinuousAt M.fisherInfo θ :=
  continuousAt_pi.mpr fun j ↦ continuousAt_pi.mpr fun k ↦ hEx.continuousAt_fisherInfo θ hθ j k

lemma SatisfiesExistenceMv.continuousAt_inv_fisherInfo {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) :
    ContinuousAt (fun t ↦ (M.fisherInfo t)⁻¹) θ :=
  (hEx.fisherInfo_posDef θ hθ).tendsto_inv (hEx.continuousAt_fisherInfo_matrix hθ)

lemma SatisfiesExistenceMv.integral_inner_naturalGrad_eq_zero {p : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (t : EuclideanSpace ℝ (Fin p)) :
    ∫ y, ⟪t, M.naturalGrad θ y⟫ * M.density θ y ∂M.μ = 0 := by
  let A : Matrix (Fin p) (Fin p) ℝ := (M.fisherInfo θ)⁻¹
  have hexp : (fun y ↦ ⟪t, M.naturalGrad θ y⟫ * M.density θ y) =
      fun y ↦ ∑ j : Fin p, ∑ k : Fin p,
        (t.ofLp j * A j k) * (M.score θ y k * M.density θ y) := by
    ext y
    rw [MultivariateParametricModel.naturalGrad_def, inner_toEuclideanLin_eq_sum]
    simp only [A, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finset_sum_mv _ fun j _ ↦
    integrable_finset_sum_mv _ fun k _ ↦ (hEx.integrable_score θ hθ k).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finset_sum_mv _ fun k _ ↦ (hEx.integrable_score θ hθ k).const_mul _]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul, hEx.integral_score_eq_zero θ hθ k, mul_zero]

lemma SatisfiesExistenceMv.integral_inner_naturalGrad_sq_eq {p : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (t : EuclideanSpace ℝ (Fin p)) :
    ∫ y, ⟪t, M.naturalGrad θ y⟫ ^ 2 * M.density θ y ∂M.μ =
      t.ofLp ⬝ᵥ ((M.fisherInfo θ)⁻¹).mulVec t.ofLp := by
  let A : Matrix (Fin p) (Fin p) ℝ := (M.fisherInfo θ)⁻¹
  have hAt : Aᵀ = A := hEx.fisherInfo_inv_transpose hθ
  have hIA : M.fisherInfo θ * A = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hEx.fisherInfo_posDef θ hθ).det_pos.ne')
  have hexp : (fun y ↦ ⟪t, M.naturalGrad θ y⟫ ^ 2 * M.density θ y) =
      fun y ↦ ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, ∑ m : Fin p,
        (t.ofLp j * t.ofLp l * A j k * A l m) *
          (M.score θ y k * M.score θ y m * M.density θ y) := by
    ext y
    rw [sq, MultivariateParametricModel.naturalGrad_def, inner_toEuclideanLin_eq_sum]
    simp only [A, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hint_klm (j k l : Fin p) :
      Integrable (fun y ↦ ∑ m : Fin p,
        (t.ofLp j * t.ofLp l * A j k * A l m) *
          (M.score θ y k * M.score θ y m * M.density θ y)) M.μ :=
    integrable_finset_sum_mv _ fun m _ ↦ (hEx.integrable_score_outer θ hθ k m).const_mul _
  have hint_kl (j k : Fin p) :
      Integrable (fun y ↦ ∑ l : Fin p, ∑ m : Fin p,
        (t.ofLp j * t.ofLp l * A j k * A l m) *
          (M.score θ y k * M.score θ y m * M.density θ y)) M.μ :=
    integrable_finset_sum_mv _ fun l _ ↦ hint_klm j k l
  have hint_k (j : Fin p) :
      Integrable (fun y ↦ ∑ k : Fin p, ∑ l : Fin p, ∑ m : Fin p,
        (t.ofLp j * t.ofLp l * A j k * A l m) *
          (M.score θ y k * M.score θ y m * M.density θ y)) M.μ :=
    integrable_finset_sum_mv _ fun k _ ↦ hint_kl j k
  rw [hexp, integral_finset_sum_mv _ fun j _ ↦ hint_k j]
  simp_rw [integral_finset_sum_mv _ fun k _ ↦ hint_kl _ k,
    integral_finset_sum_mv _ fun l _ ↦ hint_klm _ _ l,
    integral_finset_sum_mv _ fun m _ ↦ (hEx.integrable_score_outer θ hθ _ m).const_mul _,
    integral_const_mul, ← hEx.fisherInfo_eq θ hθ]
  have hinner (j k : Fin p) :
      (∑ l : Fin p, ∑ m : Fin p,
        t.ofLp j * t.ofLp l * A j k * A l m * M.fisherInfo θ k m) =
      t.ofLp j * (A j k * t.ofLp k) := by
    have hm_eq (l : Fin p) :
        (∑ m : Fin p, t.ofLp j * t.ofLp l * A j k * A l m * M.fisherInfo θ k m) =
        (t.ofLp j * t.ofLp l * A j k) * (1 : Matrix (Fin p) (Fin p) ℝ) k l := by
      have h1 : (∑ m : Fin p, M.fisherInfo θ k m * A m l) =
          (1 : Matrix (Fin p) (Fin p) ℝ) k l := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hIA k) l
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hAlm : A l m = A m l := by simpa using congrFun (congrFun hAt m) l
      rw [hAlm]; ring
    simp_rw [hm_eq, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  simp_rw [hinner]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, A]

lemma MultivariateParametricModel.measurable_naturalGrad_uncurry {p : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] (M : MultivariateParametricModel p 𝒴)
    (h_score : Measurable (Function.uncurry M.score))
    (h_fisher : Measurable M.fisherInfo) :
    Measurable (Function.uncurry M.naturalGrad) := by
  have hinv : Measurable (fun θ ↦ (M.fisherInfo θ)⁻¹) :=
    TauCeti.measurable_matrix_inv.comp h_fisher
  refine (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  change Measurable (fun q : EuclideanSpace ℝ (Fin p) × 𝒴 ↦
    ∑ k : Fin p, (M.fisherInfo q.1)⁻¹ j k * (M.score q.1 q.2).ofLp k)
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hA : Measurable (fun q : EuclideanSpace ℝ (Fin p) × 𝒴 ↦ (M.fisherInfo q.1)⁻¹ j k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply j).comp (hinv.comp measurable_fst))
  have hs : Measurable (fun q : EuclideanSpace ℝ (Fin p) × 𝒴 ↦ (M.score q.1 q.2).ofLp k) :=
    (measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 (Fin p → ℝ)).comp h_score)
  exact hA.mul hs

lemma MultivariateResamplingProcess.integrable_and_condExp_inner_naturalGrad_eq_zero
    {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    (proc : MultivariateResamplingProcess M (Ω := Ω)) {m : ℕ} (hm : proc.n ≤ m)
    (t : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun ω ↦ ⟪t, proc.naturalGradSeq (m + 1) ω⟫) proc.P ∧
      proc.P[fun ω ↦ ⟪t, proc.naturalGradSeq (m + 1) ω⟫ | proc.ℱ m] =ᵐ[proc.P] 0 := by
  let g : EuclideanSpace ℝ (Fin p) → 𝒴 → ℝ := fun θ y ↦ ⟪t, M.naturalGrad θ y⟫
  have hg_meas : Measurable (Function.uncurry g) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      (measurable_const.prodMk
        (M.measurable_naturalGrad_uncurry proc.measurable_score_uncurry proc.measurable_fisherInfo))
  have hint_m (θ : EuclideanSpace ℝ (Fin p)) (hθ : θ ∈ M.Θ) :
      Integrable (fun y ↦ g θ y * M.density θ y) M.μ := by
    let A : Matrix (Fin p) (Fin p) ℝ := (M.fisherInfo θ)⁻¹
    have hexp : (fun y ↦ g θ y * M.density θ y) =
        fun y ↦ ∑ j : Fin p, ∑ k : Fin p,
          (t.ofLp j * A j k) * (M.score θ y k * M.density θ y) := by
      ext y
      dsimp only [g]
      rw [MultivariateParametricModel.naturalGrad_def, inner_toEuclideanLin_eq_sum]
      simp only [A, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp]
    exact integrable_finset_sum_mv _ fun j _ ↦
      integrable_finset_sum_mv _ fun k _ ↦ (hEx.integrable_score θ hθ k).const_mul _
  obtain ⟨hint, hce⟩ := proc.condExp_predictive m hm g hg_meas hint_m
  refine ⟨hint, hce.mono fun ω hω ↦ ?_⟩
  simp only [MultivariateResamplingProcess.naturalGradSeq, Nat.add_sub_cancel, g,
    Pi.zero_apply] at hω ⊢
  rw [hω, hEx.integral_inner_naturalGrad_eq_zero (proc.θ_mem m ω) t]

lemma MultivariateResamplingProcess.integrable_and_condExp_inner_naturalGrad_sq
    {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    (proc : MultivariateResamplingProcess M (Ω := Ω)) {m : ℕ} (hm : proc.n ≤ m)
    (t : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun ω ↦ ⟪t, proc.naturalGradSeq (m + 1) ω⟫ ^ 2) proc.P ∧
      proc.P[fun ω ↦ ⟪t, proc.naturalGradSeq (m + 1) ω⟫ ^ 2 | proc.ℱ m] =ᵐ[proc.P]
        fun ω ↦ t.ofLp ⬝ᵥ ((M.fisherInfo (proc.θ m ω))⁻¹).mulVec t.ofLp := by
  let g : EuclideanSpace ℝ (Fin p) → 𝒴 → ℝ := fun θ y ↦ ⟪t, M.naturalGrad θ y⟫ ^ 2
  have hg_meas : Measurable (Function.uncurry g) :=
    ((continuous_fst.inner continuous_snd).measurable.comp
      (measurable_const.prodMk
        (M.measurable_naturalGrad_uncurry proc.measurable_score_uncurry
          proc.measurable_fisherInfo))).pow_const 2
  have hint_m (θ : EuclideanSpace ℝ (Fin p)) (hθ : θ ∈ M.Θ) :
      Integrable (fun y ↦ g θ y * M.density θ y) M.μ := by
    let A : Matrix (Fin p) (Fin p) ℝ := (M.fisherInfo θ)⁻¹
    have hexp : (fun y ↦ g θ y * M.density θ y) =
        fun y ↦ ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, ∑ r : Fin p,
          (t.ofLp j * t.ofLp l * A j k * A l r) *
            (M.score θ y k * M.score θ y r * M.density θ y) := by
      ext y
      dsimp only [g]
      rw [sq, MultivariateParametricModel.naturalGrad_def, inner_toEuclideanLin_eq_sum]
      simp only [A, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hexp]
    exact integrable_finset_sum_mv _ fun j _ ↦ integrable_finset_sum_mv _ fun k _ ↦
      integrable_finset_sum_mv _ fun l _ ↦ integrable_finset_sum_mv _ fun r _ ↦
        (hEx.integrable_score_outer θ hθ k r).const_mul _
  obtain ⟨hint, hce⟩ := proc.condExp_predictive m hm g hg_meas hint_m
  refine ⟨hint, hce.mono fun ω hω ↦ ?_⟩
  simp only [MultivariateResamplingProcess.naturalGradSeq, Nat.add_sub_cancel, g] at hω ⊢
  rw [hω, hEx.integral_inner_naturalGrad_sq_eq (proc.θ_mem m ω) t]

end MultivariateSetup

end Papers.arxiv_2410_17692
