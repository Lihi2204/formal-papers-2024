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

public import Papers.arxiv_2410_17692.MultivariateZ4

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Multivariate Predictive Central Limit Theorem (`Section 5.1`, `Theorem 4`, `\ref{th:pred_CLT_mv}`)

This module formalizes Theorem 4 (`\ref{th:pred_CLT_mv}`) and its supporting Cramér–Wold tail-sum
lemmas from Section 5.1 and Appendix F.2 of Edwin Fong and Andrew Yiu, *"Asymptotics for
parametric martingale posteriors"* (`arXiv:2410.17692`):

* **Almost-sure posterior limit (`MultivariateResamplingProcess.thetaLimit`,
  `tendsto_ae_thetaLimit`)**: under Assumptions F.1 (`\ref{as:existence_mv}`) and F.2
  (`\ref{as:UI_mv}`), each Cramér–Wold projection `⟪t, θ_N⟫` is an `L²`-bounded martingale, so
  `θ_N → θ_∞` `P`-almost surely.
* **Cramér–Wold stable predictive CLT (`th_pred_CLT_mv_proj`)**: for every `t ∈ ℝ^p`,
  `r_N⁻¹ ⟪t, θ_∞ - θ_N⟫ → N(0, t^T ℐ(θ_∞)⁻¹ t)` `ℱ_∞`-stably.
* **Theorem 4 (`th_pred_CLT_mv`, `\ref{th:pred_CLT_mv}`)**: by the stable Cramér–Wold theorem
  (`ProbabilityTheory.tendstoStablyKernel_multivariateGaussian_iff`) and positive-definite
  square-root whitening (`ProbabilityTheory.cfc_sqrt_multivariateGaussian_mixing_of_tendsto_ae`),
  `r_N⁻¹ (θ_∞ - θ_N) → N(0, ℐ(θ_∞)⁻¹)` `ℱ_∞`-stably and
  `\widehat{\Sigma}_N^{-1/2} (θ_∞ - θ_N) = r_N⁻¹ ℐ(θ_N)^{1/2} (θ_∞ - θ_N) → N(0, I_p)`
  `ℱ_∞`-mixing.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17692

/-! ### 1. Cramér–Wold Tail-Sum Martingale & Almost-Sure Limit `θ_∞` -/

section MultivariateTailSum

/-- Cramér–Wold projected increment `X_j(t) = ⟪t, θ_{n+1+j} - θ_{n+j}⟫` for `t ∈ ℝ^p`. -/
noncomputable def MultivariateResamplingProcess.projDiffSeq {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (t : EuclideanSpace ℝ (Fin p))
    (j : ℕ) (ω : Ω) : ℝ :=
  ⟪t, proc.diffSeq (proc.n + 1 + j) ω⟫

lemma MultivariateResamplingProcess.projDiffSeq_def {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (t : EuclideanSpace ℝ (Fin p))
    (j : ℕ) (ω : Ω) :
    proc.projDiffSeq t j ω = ⟪t, proc.diffSeq (proc.n + 1 + j) ω⟫ := rfl

/-- Canonical `P`-almost sure limit `θ_∞ ∈ EuclideanSpace ℝ (Fin p)` of the multivariate
predictive resampling process, constructed coordinatewise via `Filtration.limitProcess`. -/
noncomputable def MultivariateResamplingProcess.thetaLimit {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  proc.θ_init + WithLp.toLp 2 (fun j : Fin p ↦
    (tailShiftFiltration proc.ℱ proc.n).limitProcess
      (fun m ω' ↦ ∑ i ∈ Finset.range m, (proc.diffSeq (proc.n + 1 + i) ω').ofLp j)
      proc.P ω)

lemma MultivariateResamplingProcess.thetaLimit_def {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (ω : Ω) :
    proc.thetaLimit ω = proc.θ_init + WithLp.toLp 2 (fun j : Fin p ↦
      (tailShiftFiltration proc.ℱ proc.n).limitProcess
        (fun m ω' ↦ ∑ i ∈ Finset.range m, (proc.diffSeq (proc.n + 1 + i) ω').ofLp j)
        proc.P ω) := rfl

lemma MultivariateResamplingProcess.theta_add_eq_init_add_sum {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (m : ℕ) (ω : Ω) :
    proc.θ_init + ∑ i ∈ Finset.range m, proc.diffSeq (proc.n + 1 + i) ω =
      proc.θ (proc.n + m) ω := by
  induction m with
  | zero => simp [proc.θ_eq_init proc.n le_rfl ω]
  | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have hidx1 : proc.n + (m + 1) = proc.n + 1 + m := by omega
      have hidx2 : proc.n + 1 + m - 1 = proc.n + m := by omega
      have hgt : proc.n < proc.n + 1 + m := by omega
      rw [hidx1]
      simp [proc.diffSeq_def, hgt, hidx2]

lemma MultivariateResamplingProcess.projDiffSeq_eq_mul {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (t : EuclideanSpace ℝ (Fin p))
    (j : ℕ) (ω : Ω) :
    proc.projDiffSeq t j ω =
      proc.α (proc.n + 1 + j) * ⟪t, proc.naturalGradSeq (proc.n + 1 + j) ω⟫ := by
  have hgt : proc.n < proc.n + 1 + j := by omega
  simp [proc.projDiffSeq_def, proc.diffSeq_def, hgt,
    proc.update_eq (proc.n + 1 + j) hgt ω, proc.naturalGradSeq_def, real_inner_smul_right]

lemma MultivariateResamplingProcess.measurable_naturalGradSeq {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (N : ℕ) :
    Measurable (proc.naturalGradSeq N) := by
  have hnat : Measurable (Function.uncurry M.naturalGrad) :=
    M.measurable_naturalGrad_uncurry proc.measurable_score_uncurry proc.measurable_fisherInfo
  have hθ : Measurable (proc.θ (N - 1)) :=
    (proc.stronglyMeasurable_θ (N - 1)).mono (proc.ℱ.le (N - 1)) |>.measurable
  have hY : Measurable (proc.Y N) :=
    (proc.stronglyMeasurable_Y N).mono (proc.ℱ.le N) le_rfl
  change Measurable (fun ω ↦ Function.uncurry M.naturalGrad (proc.θ (N - 1) ω, proc.Y N ω))
  exact hnat.comp (hθ.prodMk hY)

/-- Under Assumptions F.1 and F.2, for every `t ∈ ℝ^p`, `(⟪t, X_{n+1+j}⟫)_{j ≥ 0}` is an
`L²`-bounded tail-sum martingale difference sequence (`Appendix F.2`). -/
theorem lem_L2_mv_proj_tailSumMartingaleDiffSeq {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (hEx : SatisfiesExistenceMv M) {proc : MultivariateResamplingProcess M (Ω := Ω)}
    (hUI : SatisfiesUIMv proc) (t : EuclideanSpace ℝ (Fin p)) :
    IsTailSumMartingaleDiffSeq (proc.projDiffSeq t)
      (tailShiftFiltration proc.ℱ proc.n) proc.P := by
  let v_fn : ℕ → Ω → ℝ := fun j ω ↦
    t.ofLp ⬝ᵥ ((M.fisherInfo (proc.θ (proc.n + j) ω))⁻¹).mulVec t.ofLp
  have hv_nn (j : ℕ) (ω : Ω) : 0 ≤ v_fn j ω :=
    (hEx.fisherInfo_posDef _ (proc.θ_mem _ ω)).inv.posSemidef.dotProduct_mulVec_nonneg t.ofLp
  have hv_ui : IsUnifIntegrable v_fn (fun _ ↦ proc.P) := by
    refine ((hUI t).condExp (fun j ↦ proc.ℱ.le (proc.n + j))).congr_ae fun j ↦ ?_
    obtain ⟨_, hce⟩ := proc.integrable_and_condExp_inner_naturalGrad_sq hEx
      (Nat.le_add_right proc.n j) t
    have hidx : proc.n + j + 1 = proc.n + 1 + j := by omega
    simpa only [hidx] using hce
  obtain ⟨K, _, hK_bdd⟩ := hv_ui.sup_integral_abs_le_prob
  have hsq_int (j : ℕ) :
      ∫ ω, proc.projDiffSeq t j ω ^ 2 ∂proc.P =
        proc.α (proc.n + 1 + j) ^ 2 * ∫ ω, v_fn j ω ∂proc.P := by
    obtain ⟨_, hce⟩ := proc.integrable_and_condExp_inner_naturalGrad_sq hEx
      (Nat.le_add_right proc.n j) t
    have hidx : proc.n + j + 1 = proc.n + 1 + j := by omega
    rw [hidx] at hce
    have hZ2_eq : ∫ ω, ⟪t, proc.naturalGradSeq (proc.n + 1 + j) ω⟫ ^ 2 ∂proc.P =
        ∫ ω, v_fn j ω ∂proc.P := by
      rw [← integral_condExp (proc.ℱ.le (proc.n + j)), integral_congr_ae hce]
    have hfn : (fun ω ↦ proc.projDiffSeq t j ω ^ 2) =
        fun ω ↦ proc.α (proc.n + 1 + j) ^ 2 * ⟪t, proc.naturalGradSeq (proc.n + 1 + j) ω⟫ ^ 2 := by
      ext ω; rw [proc.projDiffSeq_eq_mul t j ω]; ring
    rw [hfn, integral_const_mul, hZ2_eq]
  rw [isTailSumMartingaleDiffSeq_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hidx : proc.n + 1 + j = (proc.n + j) + 1 := by omega
    obtain ⟨hZ2_int, _⟩ := proc.integrable_and_condExp_inner_naturalGrad_sq hEx
      (Nat.le_add_right proc.n j) t
    obtain ⟨_, hZ1_ce⟩ := proc.integrable_and_condExp_inner_naturalGrad_eq_zero hEx
      (Nat.le_add_right proc.n j) t
    rw [← hidx] at hZ2_int hZ1_ce
    have hsm : StronglyMeasurable[tailShiftFiltration proc.ℱ proc.n (j + 1)]
        (proc.projDiffSeq t j) := by
      rw [tailShiftFiltration_apply]
      have hidx2 : proc.n + (j + 1) = proc.n + 1 + j := by omega
      have hgt : proc.n < proc.n + 1 + j := by omega
      rw [hidx2]
      have hfn : proc.projDiffSeq t j =
          fun ω ↦ ⟪t, proc.θ (proc.n + 1 + j) ω - proc.θ (proc.n + 1 + j - 1) ω⟫ := by
        ext ω; simp [proc.projDiffSeq_def, proc.diffSeq_def, hgt]
      rw [hfn]
      exact (continuous_const.inner continuous_id).comp_stronglyMeasurable
        ((proc.stronglyMeasurable_θ _).sub
          ((proc.stronglyMeasurable_θ _).mono ((proc.ℱ).mono (by omega))))
    have hmem : MemLp (proc.projDiffSeq t j) 2 proc.P := by
      refine (memLp_two_iff_integrable_sq
        (hsm.mono ((tailShiftFiltration proc.ℱ proc.n).le (j + 1))).aestronglyMeasurable).mpr ?_
      have hfn : (fun ω ↦ proc.projDiffSeq t j ω ^ 2) =
          fun ω ↦ proc.α (proc.n + 1 + j) ^ 2 *
            ⟪t, proc.naturalGradSeq (proc.n + 1 + j) ω⟫ ^ 2 := by
        ext ω; rw [proc.projDiffSeq_eq_mul t j ω]; ring
      rw [hfn]; exact hZ2_int.const_mul _
    refine ⟨hsm, hmem, hmem.integrable one_le_two, ?_⟩
    rw [tailShiftFiltration_apply]
    have hfn : proc.projDiffSeq t j =
        proc.α (proc.n + 1 + j) • fun ω ↦ ⟪t, proc.naturalGradSeq (proc.n + 1 + j) ω⟫ := by
      ext ω; exact proc.projDiffSeq_eq_mul t j ω
    rw [hfn]
    filter_upwards [condExp_smul (proc.α (proc.n + 1 + j))
      (fun ω ↦ ⟪t, proc.naturalGradSeq (proc.n + 1 + j) ω⟫) (proc.ℱ (proc.n + j)),
      hZ1_ce] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  · refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      (Summable.mul_left K proc.robbinsMonro.summable_sq)
    rw [hsq_int j, mul_comm]
    have hle : ∫ ω, v_fn j ω ∂proc.P ≤ K := by
      have h1 := hK_bdd j
      have habs : (fun ω ↦ |v_fn j ω|) = v_fn j := funext fun ω ↦ abs_of_nonneg (hv_nn j ω)
      rwa [habs] at h1
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Under Assumptions F.1 and F.2, `θ_{n+k} → θ_∞` `P`-almost surely as `k → ∞`. -/
theorem MultivariateResamplingProcess.tendsto_ae_thetaLimit {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (hEx : SatisfiesExistenceMv M) {proc : MultivariateResamplingProcess M (Ω := Ω)}
    (hUI : SatisfiesUIMv proc) :
    ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦ proc.θ (proc.n + k) ω) atTop (𝓝 (proc.thetaLimit ω)) := by
  have hcoord (j : Fin p) : ∀ᵐ ω ∂proc.P,
      Tendsto (fun k : ℕ ↦ (proc.θ (proc.n + k) ω).ofLp j) atTop
        (𝓝 ((proc.thetaLimit ω).ofLp j)) := by
    let e : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single j 1)
    have hmds := lem_L2_mv_proj_tailSumMartingaleDiffSeq hEx hUI e
    have he_eq (i : ℕ) (ω : Ω) :
        proc.projDiffSeq e i ω = (proc.diffSeq (proc.n + 1 + i) ω).ofLp j := by
      simp [MultivariateResamplingProcess.projDiffSeq, e, EuclideanSpace.inner_single_left]
    have hlim := (hmds.tendsto_tail_limitProcess 0).1
    filter_upwards [hlim] with ω hω
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.zero_add] at hω
    have hfn : (fun k : ℕ ↦ (proc.θ (proc.n + k) ω).ofLp j) =
        fun k : ℕ ↦ (proc.θ_init).ofLp j +
          ∑ i ∈ Finset.range k, proc.projDiffSeq e i ω := by
      ext k
      rw [← proc.theta_add_eq_init_add_sum k ω]
      simp [he_eq]
    have hlim_eq : (proc.thetaLimit ω).ofLp j =
        (proc.θ_init).ofLp j +
          (tailShiftFiltration proc.ℱ proc.n).limitProcess
            (fun m ω' ↦ ∑ i ∈ Finset.range m, proc.projDiffSeq e i ω') proc.P ω := by
      simp only [MultivariateResamplingProcess.thetaLimit, PiLp.add_apply, he_eq]
    rw [hfn, hlim_eq]
    exact tendsto_const_nhds.add hω
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr hω)

private lemma inner_theta_sub_theta_eq_sum_sub {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (t : EuclideanSpace ℝ (Fin p))
    (k m : ℕ) (ω : Ω) :
    ⟪t, proc.θ (proc.n + (k + m)) ω - proc.θ (proc.n + k) ω⟫ =
      ∑ i ∈ Finset.range (k + m), proc.projDiffSeq t i ω -
        ∑ i ∈ Finset.range k, proc.projDiffSeq t i ω := by
  rw [← proc.theta_add_eq_init_add_sum (k + m) ω, ← proc.theta_add_eq_init_add_sum k ω,
    add_sub_add_left_eq_sub, inner_sub_right, inner_sum, inner_sum]
  rfl

/-- Almost-sure identity relating `⟪t, θ_∞ - θ_{n+k}⟫` to the tail-sum martingale limit process
of `proc.projDiffSeq t`. -/
lemma MultivariateResamplingProcess.inner_thetaLimit_sub_theta_ae_eq {p : ℕ} {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (hEx : SatisfiesExistenceMv M) {proc : MultivariateResamplingProcess M (Ω := Ω)}
    (hUI : SatisfiesUIMv proc) (t : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    (fun ω ↦ ⟪t, proc.thetaLimit ω - proc.θ (proc.n + k) ω⟫) =ᵐ[proc.P]
      fun ω ↦ (tailShiftFiltration proc.ℱ proc.n).limitProcess
        (fun m ω' ↦ ∑ i ∈ Finset.range m, proc.projDiffSeq t i ω') proc.P ω -
        ∑ i ∈ Finset.range k, proc.projDiffSeq t i ω := by
  have hmds := lem_L2_mv_proj_tailSumMartingaleDiffSeq hEx hUI t
  filter_upwards [proc.tendsto_ae_thetaLimit hEx hUI, (hmds.tendsto_tail_limitProcess 0).1] with
    ω hθ hlim
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.zero_add] at hlim
  have hshift : Tendsto (fun m : ℕ ↦ k + m) atTop atTop := by
    simpa only [Nat.add_comm k] using tendsto_add_atTop_nat k
  have h1 : Tendsto (fun m : ℕ ↦ ⟪t, proc.θ (proc.n + (k + m)) ω - proc.θ (proc.n + k) ω⟫)
      atTop (𝓝 ⟪t, proc.thetaLimit ω - proc.θ (proc.n + k) ω⟫) :=
    ((continuous_const.inner (continuous_id.sub continuous_const)).tendsto _).comp
      (hθ.comp hshift)
  have h2 : Tendsto (fun m : ℕ ↦
      ∑ i ∈ Finset.range (k + m), proc.projDiffSeq t i ω -
        ∑ i ∈ Finset.range k, proc.projDiffSeq t i ω)
      atTop (𝓝 ((tailShiftFiltration proc.ℱ proc.n).limitProcess
        (fun m ω' ↦ ∑ i ∈ Finset.range m, proc.projDiffSeq t i ω') proc.P ω -
        ∑ i ∈ Finset.range k, proc.projDiffSeq t i ω)) :=
    (hlim.comp hshift).sub tendsto_const_nhds
  simp_rw [inner_theta_sub_theta_eq_sum_sub proc t k] at h1
  exact tendsto_nhds_unique h1 h2

end MultivariateTailSum

/-! ### 2. Cramér–Wold Variance Ratio and Unconditional Lindeberg Condition -/

section MultivariateVarianceAndLindeberg

private lemma tailInvSqSum_weighted_tendsto_mv (n : ℕ) {x : ℕ → ℝ} {L : ℝ}
    (hx : Tendsto x atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ (tailInvSqSum (n + k))⁻¹ *
      ∑' j : ℕ, ((n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * x (k + j)) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hx ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hx (ε / 2) (half_pos hε))
  refine eventually_atTop.mpr ⟨M₀, fun k hk ↦ ?_⟩
  let w : ℕ → ℝ := fun j ↦ ((n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2
  have hw_nn : ∀ j : ℕ, 0 ≤ w j := fun j ↦ by dsimp only [w]; positivity
  have hw_sum : Summable w := summable_tailInvSqSum (n + k)
  have hr_pos : 0 < tailInvSqSum (n + k) := tailInvSqSum_pos _
  have hsum1 : Summable (fun j : ℕ ↦ w j * x (k + j)) := by
    refine Summable.of_norm_bounded (g := fun j ↦ w j * (|L| + ε / 2))
      (hw_sum.mul_right (|L| + ε / 2)) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn j)]
    have hdist : |x (k + j) - L| < ε / 2 := by
      simpa [Real.dist_eq] using hM₀ (k + j) (by omega)
    have hxb : |x (k + j)| ≤ |L| + ε / 2 := by
      have := abs_sub_abs_le_abs_sub (x (k + j)) L; linarith
    exact mul_le_mul_of_nonneg_left hxb (hw_nn j)
  have hsum2 : Summable (fun j : ℕ ↦ w j * L) := hw_sum.mul_right L
  have hdiff : (tailInvSqSum (n + k))⁻¹ * (∑' j : ℕ, w j * x (k + j)) - L =
      (tailInvSqSum (n + k))⁻¹ * ∑' j : ℕ, w j * (x (k + j) - L) := by
    have hL_eq : L = (tailInvSqSum (n + k))⁻¹ * ∑' j : ℕ, w j * L := by
      rw [tsum_mul_right]
      exact (inv_mul_cancel_left₀ hr_pos.ne' L).symm
    conv_lhs => rhs; rw [hL_eq]
    rw [← mul_sub, ← hsum1.tsum_sub hsum2]
    congr 1; refine tsum_congr fun j ↦ by ring
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  have htsum_bd : |∑' j : ℕ, w j * (x (k + j) - L)| ≤ tailInvSqSum (n + k) * (ε / 2) := by
    have hsub_sum : Summable (fun j : ℕ ↦ w j * (x (k + j) - L)) :=
      (hsum1.sub hsum2).congr fun j ↦ by ring
    have hsub_norm : Summable (fun j : ℕ ↦ |w j * (x (k + j) - L)|) := hsub_sum.abs
    have hterm_le : ∀ j : ℕ, |w j * (x (k + j) - L)| ≤ w j * (ε / 2) := fun j ↦ by
      rw [abs_mul, abs_of_nonneg (hw_nn j)]
      have hdist : |x (k + j) - L| < ε / 2 := by
        simpa [Real.dist_eq] using hM₀ (k + j) (by omega)
      exact mul_le_mul_of_nonneg_left hdist.le (hw_nn j)
    calc |∑' j : ℕ, w j * (x (k + j) - L)|
        ≤ ∑' j : ℕ, |w j * (x (k + j) - L)| := by
          refine abs_le.mpr ⟨?_, Summable.tsum_le_tsum (fun j ↦ le_abs_self _) hsub_sum hsub_norm⟩
          rw [← tsum_neg]
          exact Summable.tsum_le_tsum (fun j ↦ neg_le_of_abs_le le_rfl) hsub_norm.neg hsub_sum
      _ ≤ ∑' j : ℕ, w j * (ε / 2) :=
          Summable.tsum_le_tsum hterm_le hsub_norm (hw_sum.mul_right (ε / 2))
      _ = tailInvSqSum (n + k) * (ε / 2) := tsum_mul_right
  calc (tailInvSqSum (n + k))⁻¹ * |∑' j : ℕ, w j * (x (k + j) - L)|
      ≤ (tailInvSqSum (n + k))⁻¹ * (tailInvSqSum (n + k) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left htsum_bd (inv_nonneg.mpr hr_pos.le)
    _ = ε / 2 := inv_mul_cancel_left₀ hr_pos.ne' (ε / 2)
    _ < ε := half_lt_self hε

private lemma integral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_int : Integrable f P)
    (hf_pos : ∀ᵐ ω ∂P, 0 < f ω) :
    0 < ∫ ω, f ω ∂P := by
  by_contra hle
  push Not at hle
  have hf_nn : 0 ≤ᵐ[P] f := hf_pos.mono fun _ h ↦ h.le
  have hzero : ∫ ω, f ω ∂P = 0 := le_antisymm hle (integral_nonneg_of_ae hf_nn)
  have hae0 : ∀ᵐ ω ∂P, f ω = 0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hzero
  have hemp : ∀ᵐ ω ∂P, False := (hf_pos.and hae0).mono fun _ ⟨h1, h2⟩ ↦ h1.ne' h2
  exact absurd (Eventually.exists hemp) (by simp)

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; rw [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Cramér–Wold variance ratio convergence (`Appendix F.2`, eq. 1560): for `t ≠ 0`,
`r_{n+k}^{-2} V_{n+k}^2(t) → t^T ℐ(θ_∞)^{-1} t` a.s.,
`r_{n+k}^{-2} s_{n+k}^2(t) → E[t^T ℐ(θ_∞)^{-1} t] > 0`, and `V_{n+k}^2(t) / s_{n+k}^2(t)` converges
a.s. to `(t^T ℐ(θ_∞)^{-1} t) / E[t^T ℐ(θ_∞)^{-1} t]`. -/
theorem lem_var_mv_proj {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {proc : MultivariateResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIMv proc)
    (hα : proc.α = invStep) (hlim_mem : ∀ᵐ ω ∂proc.P, proc.thetaLimit ω ∈ M.Θ)
    {t : EuclideanSpace ℝ (Fin p)} (ht : t ≠ 0) :
    let vLim : Ω → ℝ := fun ω ↦ t.ofLp ⬝ᵥ ((M.fisherInfo (proc.thetaLimit ω))⁻¹).mulVec t.ofLp
    Integrable vLim proc.P ∧ 0 < ∫ ω, vLim ω ∂proc.P ∧
      (∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
        (tailInvSqSum (proc.n + k))⁻¹ *
          tailPredictableQuadVar (proc.projDiffSeq t)
            (tailShiftFiltration proc.ℱ proc.n) proc.P k ω) atTop (𝓝 (vLim ω))) ∧
      Tendsto (fun k : ℕ ↦
        (tailInvSqSum (proc.n + k))⁻¹ * tailUncondVar (proc.projDiffSeq t) proc.P k)
        atTop (𝓝 (∫ ω, vLim ω ∂proc.P)) ∧
      (∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
        tailPredictableQuadVar (proc.projDiffSeq t)
          (tailShiftFiltration proc.ℱ proc.n) proc.P k ω /
          tailUncondVar (proc.projDiffSeq t) proc.P k)
        atTop (𝓝 (vLim ω / ∫ ω', vLim ω' ∂proc.P))) := by
  intro vLim
  let v_fn : ℕ → Ω → ℝ := fun j ω ↦
    t.ofLp ⬝ᵥ ((M.fisherInfo (proc.θ (proc.n + j) ω))⁻¹).mulVec t.ofLp
  have hv_nn (j : ℕ) (ω : Ω) : 0 ≤ v_fn j ω :=
    (hEx.fisherInfo_posDef _ (proc.θ_mem _ ω)).inv.posSemidef.dotProduct_mulVec_nonneg t.ofLp
  have hv_ui : IsUnifIntegrable v_fn (fun _ ↦ proc.P) := by
    refine ((hUI t).condExp (fun j ↦ proc.ℱ.le (proc.n + j))).congr_ae fun j ↦ ?_
    obtain ⟨_, hce⟩ := proc.integrable_and_condExp_inner_naturalGrad_sq hEx
      (Nat.le_add_right proc.n j) t
    have hidx : proc.n + j + 1 = proc.n + 1 + j := by omega
    simpa only [hidx] using hce
  obtain ⟨K, _, hK_bdd⟩ := hv_ui.sup_integral_abs_le_prob
  have hv_int (j : ℕ) : Integrable (v_fn j) proc.P := (isUnifIntegrable_iff.mp hv_ui).1 j
  have hv_ae_lim : ∀ᵐ ω ∂proc.P, Tendsto (fun j : ℕ ↦ v_fn j ω) atTop (𝓝 (vLim ω)) := by
    filter_upwards [proc.tendsto_ae_thetaLimit hEx hUI, hlim_mem] with ω hθ hmem
    have hinv_cont := hEx.continuousAt_inv_fisherInfo hmem
    have hmat_cont : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ ↦ t.ofLp ⬝ᵥ A.mulVec t.ofLp) := by
      change Continuous (fun A : Matrix (Fin p) (Fin p) ℝ ↦ ∑ j : Fin p, t.ofLp j *
        ∑ k : Fin p, A j k * t.ofLp k)
      refine continuous_finset_sum' Finset.univ fun j _ ↦
        continuous_const.mul (continuous_finset_sum' Finset.univ fun k _ ↦ ?_)
      exact ((continuous_apply k).comp
        (continuous_apply (A := fun _ : Fin p ↦ Fin p → ℝ) j)).mul continuous_const
    exact (hmat_cont.continuousAt.comp hinv_cont).tendsto.comp hθ
  have hv_meas (j : ℕ) : Measurable (v_fn j) := by
    have hmat_cont : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ ↦ t.ofLp ⬝ᵥ A.mulVec t.ofLp) := by
      change Continuous (fun A : Matrix (Fin p) (Fin p) ℝ ↦ ∑ r : Fin p, t.ofLp r *
        ∑ k : Fin p, A r k * t.ofLp k)
      refine continuous_finset_sum' Finset.univ fun r _ ↦
        continuous_const.mul (continuous_finset_sum' Finset.univ fun k _ ↦ ?_)
      exact ((continuous_apply k).comp
        (continuous_apply (A := fun _ : Fin p ↦ Fin p → ℝ) r)).mul continuous_const
    have hinv_m : Measurable (fun ω ↦ (M.fisherInfo (proc.θ (proc.n + j) ω))⁻¹) :=
      TauCeti.measurable_matrix_inv.comp (proc.measurable_fisherInfo.comp
        ((proc.stronglyMeasurable_θ (proc.n + j)).mono (proc.ℱ.le _) |>.measurable))
    exact hmat_cont.measurable.comp hinv_m
  have hvLim_aem : AEMeasurable vLim proc.P :=
    aemeasurable_of_tendsto_metrizable_ae (u := (atTop : Filter ℕ))
      (fun j ↦ (hv_meas j).aemeasurable) hv_ae_lim
  have hvLim_int : Integrable vLim proc.P := by
    refine ⟨hvLim_aem.aestronglyMeasurable, ?_⟩
    have hliminf : ∫⁻ ω, ‖vLim ω‖ₑ ∂proc.P ≤ liminf (fun j ↦ ∫⁻ ω, ‖v_fn j ω‖ₑ ∂proc.P) atTop := by
      have h1 := lintegral_liminf_le (μ := proc.P) (u := (atTop : Filter ℕ))
        (fun j ↦ (hv_meas j).eNorm)
      have hae_eq : (fun ω ↦ liminf (fun j ↦ ‖v_fn j ω‖ₑ) atTop) =ᵐ[proc.P] fun ω ↦ ‖vLim ω‖ₑ := by
        filter_upwards [hv_ae_lim] with ω hω
        exact ((continuous_eNorm.tendsto _).comp hω).liminf_eq
      rwa [lintegral_congr_ae hae_eq] at h1
    refine hliminf.trans_lt
      ((liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_top (r := K)))
    obtain ⟨j, hj⟩ := hb.exists
    refine hj.trans ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hv_int j)]
    exact ENNReal.ofReal_le_ofReal (hK_bdd j)
  have hvLim_pos_ae : ∀ᵐ ω ∂proc.P, 0 < vLim ω := by
    filter_upwards [hlim_mem] with ω hmem
    have ht_ne : t.ofLp ≠ 0 := fun h0 ↦ ht (WithLp.ofLp_injective 2 h0)
    have hpd := (hEx.fisherInfo_posDef (proc.thetaLimit ω) hmem).inv.dotProduct_mulVec_pos ht_ne
    simpa only [star_trivial] using hpd
  have hD_pos : 0 < ∫ ω, vLim ω ∂proc.P := integral_pos_of_ae_pos hvLim_int hvLim_pos_ae
  have hterm_ce (k j : ℕ) :
      proc.P[fun ω' ↦ proc.projDiffSeq t (k + j) ω' ^ 2 |
        tailShiftFiltration proc.ℱ proc.n (k + j)] =ᵐ[proc.P]
        fun ω ↦ ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * v_fn (k + j) ω := by
    rw [tailShiftFiltration_apply]
    obtain ⟨_, hce⟩ := proc.integrable_and_condExp_inner_naturalGrad_sq hEx
      (Nat.le_add_right proc.n (k + j)) t
    have hidx : proc.n + (k + j) + 1 = proc.n + 1 + (k + j) := by omega
    rw [hidx] at hce
    have hfn : (fun ω' ↦ proc.projDiffSeq t (k + j) ω' ^ 2) =
        proc.α (proc.n + 1 + (k + j)) ^ 2 •
          fun ω' ↦ ⟪t, proc.naturalGradSeq (proc.n + 1 + (k + j)) ω'⟫ ^ 2 := by
      ext ω'; rw [proc.projDiffSeq_eq_mul t (k + j) ω', mul_pow]; rfl
    rw [hfn]
    filter_upwards [condExp_smul (proc.α (proc.n + 1 + (k + j)) ^ 2)
      (fun ω' ↦ ⟪t, proc.naturalGradSeq (proc.n + 1 + (k + j)) ω'⟫ ^ 2)
      (proc.ℱ (proc.n + (k + j))), hce] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2, hα, invStep_def]
    have hidx2 : proc.n + 1 + (k + j) = proc.n + k + 1 + j := by omega
    rw [hidx2]
  have hV_eq (k : ℕ) :
      tailPredictableQuadVar (proc.projDiffSeq t)
        (tailShiftFiltration proc.ℱ proc.n) proc.P k =ᵐ[proc.P]
        fun ω ↦ ∑' j : ℕ, ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * v_fn (k + j) ω := by
    filter_upwards [ae_all_iff.mpr (hterm_ce k)] with ω hω
    rw [tailPredictableQuadVar_def]
    exact tsum_congr hω
  have hs_eq (k : ℕ) :
      tailUncondVar (proc.projDiffSeq t) proc.P k =
        ∑' j : ℕ, ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * ∫ ω, v_fn (k + j) ω ∂proc.P := by
    rw [tailUncondVar_def]
    refine tsum_congr fun j ↦ ?_
    have h1 : ∫ ω, proc.projDiffSeq t (k + j) ω ^ 2 ∂proc.P =
        ∫ ω, proc.P[fun ω' ↦ proc.projDiffSeq t (k + j) ω' ^ 2 |
          tailShiftFiltration proc.ℱ proc.n (k + j)] ω ∂proc.P :=
      (integral_condExp ((tailShiftFiltration proc.ℱ proc.n).le (k + j))).symm
    rw [h1, integral_congr_ae (hterm_ce k j), integral_const_mul]
  have hVN_ae : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      (tailInvSqSum (proc.n + k))⁻¹ *
        tailPredictableQuadVar (proc.projDiffSeq t)
          (tailShiftFiltration proc.ℱ proc.n) proc.P k ω) atTop (𝓝 (vLim ω)) := by
    filter_upwards [hv_ae_lim, ae_all_iff.mpr hV_eq] with ω hω hVω
    refine (tailInvSqSum_weighted_tendsto_mv proc.n hω).congr fun k ↦ ?_
    rw [hVω k]
  have hsN_lim : Tendsto (fun k : ℕ ↦
      (tailInvSqSum (proc.n + k))⁻¹ * tailUncondVar (proc.projDiffSeq t) proc.P k)
      atTop (𝓝 (∫ ω, vLim ω ∂proc.P)) := by
    have hv_int_lim : Tendsto (fun j : ℕ ↦ ∫ ω, v_fn j ω ∂proc.P) atTop
        (𝓝 (∫ ω, vLim ω ∂proc.P)) :=
      hv_ui.tendsto_integral_of_tendsto_ae hv_ae_lim
    refine (tailInvSqSum_weighted_tendsto_mv proc.n hv_int_lim).congr fun k ↦ ?_
    rw [hs_eq k]
  have hratio_ae : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      tailPredictableQuadVar (proc.projDiffSeq t)
        (tailShiftFiltration proc.ℱ proc.n) proc.P k ω /
        tailUncondVar (proc.projDiffSeq t) proc.P k)
      atTop (𝓝 (vLim ω / ∫ ω', vLim ω' ∂proc.P)) := by
    filter_upwards [hVN_ae] with ω hω
    have hdiv := hω.div hsN_lim hD_pos.ne'
    refine hdiv.congr' (eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩)
    dsimp only [Pi.div_apply]
    have hr_pos : 0 < tailInvSqSum (proc.n + k) := tailInvSqSum_pos _
    have hs_pos : 0 < tailUncondVar (proc.projDiffSeq t) proc.P k := by
      rw [hs_eq k]
      have hterm0 : 0 < ((proc.n + k + 1 + 0 : ℕ) : ℝ)⁻¹ ^ 2 * ∫ ω, v_fn (k + 0) ω ∂proc.P := by
        refine mul_pos (by positivity) (integral_pos_of_ae_pos (hv_int _) (.of_forall fun ω ↦ ?_))
        have ht_ne : t.ofLp ≠ 0 := fun h0' ↦ ht (WithLp.ofLp_injective 2 h0')
        have hpd := (hEx.fisherInfo_posDef (proc.θ (proc.n + (k + 0)) ω)
          (proc.θ_mem (proc.n + (k + 0)) ω)).inv.dotProduct_mulVec_pos ht_ne
        simpa only [star_trivial] using hpd
      have hsum : Summable (fun j : ℕ ↦
          ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * ∫ ω, v_fn (k + j) ω ∂proc.P) := by
        refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _)
          (integral_nonneg fun ω ↦ hv_nn _ ω)) (fun j ↦ ?_)
          ((summable_tailInvSqSum (proc.n + k)).mul_right K)
        have hle : ∫ ω, v_fn (k + j) ω ∂proc.P ≤ K := by
          have h1 := hK_bdd (k + j)
          have habs : (fun ω ↦ |v_fn (k + j) ω|) = v_fn (k + j) :=
            funext fun ω ↦ abs_of_nonneg (hv_nn _ ω)
          rwa [habs] at h1
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      exact hterm0.trans_le (hsum.le_tsum 0 fun j _ ↦
        mul_nonneg (sq_nonneg _) (integral_nonneg fun ω ↦ hv_nn _ ω))
    field_simp [hr_pos.ne', hs_pos.ne']
  exact ⟨hvLim_int, hD_pos, hVN_ae, hsN_lim, hratio_ae⟩

/-- Unconditional tail Lindeberg condition for `proc.projDiffSeq t` (`t ≠ 0`, `Appendix F.2`). -/
theorem lem_lind_mv_proj {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {proc : MultivariateResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIMv proc)
    (hα : proc.α = invStep) (hlim_mem : ∀ᵐ ω ∂proc.P, proc.thetaLimit ω ∈ M.Θ)
    {t : EuclideanSpace ℝ (Fin p)} (ht : t ≠ 0) :
    IsUncondLindebergTail (proc.projDiffSeq t) proc.P := by
  obtain ⟨_, hD_pos, _, hsN_lim, _⟩ := lem_var_mv_proj hEx hUI hα hlim_mem ht
  let D : ℝ := ∫ ω, t.ofLp ⬝ᵥ ((M.fisherInfo (proc.thetaLimit ω))⁻¹).mulVec t.ofLp ∂proc.P
  have hX_meas (m : ℕ) : Measurable (proc.projDiffSeq t m) := by
    have hm0 : Measurable (fun ω ↦ proc.α (proc.n + 1 + m) *
        ⟪t, proc.naturalGradSeq (proc.n + 1 + m) ω⟫) :=
      ((continuous_const.inner continuous_id).measurable.comp
        (proc.measurable_naturalGradSeq (proc.n + 1 + m))).const_mul _
    have heq : (fun ω ↦ proc.α (proc.n + 1 + m) *
        ⟪t, proc.naturalGradSeq (proc.n + 1 + m) ω⟫) = proc.projDiffSeq t m :=
      funext fun ω ↦ (proc.projDiffSeq_eq_mul t m ω).symm
    rwa [heq] at hm0
  rw [isUncondLindebergTail_iff]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hκ_pos : 0 < D / 2 := half_pos hD_pos
  let η_tol : ℝ := (δ / 2) * (D / 2)
  have hη_pos : 0 < η_tol := by positivity
  obtain ⟨K_ui, _, hK_ui⟩ :=
    (isUnifIntegrable_iff.mp (hUI t)).2 η_tol hη_pos
  have hN1 : ∀ᶠ k in atTop,
      D / 2 ≤ (tailInvSqSum (proc.n + k))⁻¹ * tailUncondVar (proc.projDiffSeq t) proc.P k := by
    have h1 := (Metric.tendsto_nhds.mp hsN_lim (D / 2) (half_pos hD_pos))
    refine h1.mono fun k hk ↦ ?_
    rw [Real.dist_eq] at hk
    linarith [(abs_lt.mp hk).1]
  have hN2 : ∀ᶠ k in atTop, K_ui ≤ ε ^ 2 * (D / 2) * ((proc.n + k + 1 : ℕ) : ℝ) := by
    have hshift : Tendsto (fun k : ℕ ↦ proc.n + k + 1) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ ↦ k + (proc.n + 1)) atTop atTop :=
        tendsto_add_atTop_nat (proc.n + 1)
      exact h1.congr fun k ↦ by omega
    have ht_inf : Tendsto (fun k : ℕ ↦ ε ^ 2 * (D / 2) * ((proc.n + k + 1 : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hshift)
    exact tendsto_atTop.mp ht_inf K_ui
  refine (hN1.and hN2).mono fun k ⟨hk_s, hk_K⟩ ↦ ?_
  have hr_pos : 0 < tailInvSqSum (proc.n + k) := tailInvSqSum_pos (proc.n + k)
  have hs_low : tailInvSqSum (proc.n + k) * (D / 2) ≤
      tailUncondVar (proc.projDiffSeq t) proc.P k := by
    have := mul_le_mul_of_nonneg_left hk_s hr_pos.le
    rwa [mul_inv_cancel_left₀ hr_pos.ne'] at this
  have hs_pos : 0 < tailUncondVar (proc.projDiffSeq t) proc.P k :=
    lt_of_lt_of_le (mul_pos hr_pos hκ_pos) hs_low
  have hs_inv_le : (tailUncondVar (proc.projDiffSeq t) proc.P k)⁻¹ ≤
      (2 / D) * (tailInvSqSum (proc.n + k))⁻¹ := by
    have h1 := inv_anti₀ (mul_pos hr_pos hκ_pos) hs_low
    have heq : (tailInvSqSum (proc.n + k) * (D / 2))⁻¹ =
        (2 / D) * (tailInvSqSum (proc.n + k))⁻¹ := by field_simp [hr_pos.ne', hD_pos.ne']
    rwa [heq] at h1
  have hterm (j : ℕ) :
      ∫ ω in {ω' | ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k) <
          |proc.projDiffSeq t (k + j) ω'|},
        proc.projDiffSeq t (k + j) ω ^ 2 ∂proc.P ≤
      ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * η_tol := by
    let idx : ℕ := proc.n + k + 1 + j
    have hidx_eq : proc.n + 1 + (k + j) = idx := by dsimp [idx]; omega
    have hidx_pos : (0 : ℝ) < (idx : ℝ) := by dsimp [idx]; positivity
    have hX_sq : (fun ω ↦ proc.projDiffSeq t (k + j) ω ^ 2) =
        fun ω ↦ ((idx : ℝ)⁻¹ ^ 2) * ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2 := by
      ext ω; rw [proc.projDiffSeq_eq_mul t (k + j) ω, hα, invStep_def, hidx_eq]; ring
    have hset_sub : {ω' | ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k) <
        |proc.projDiffSeq t (k + j) ω'|} ⊆
        {ω' | K_ui < ‖⟪t, proc.naturalGradSeq idx ω'⟫ ^ 2‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_sq] at hω ⊢
      have h1 : (ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k)) ^ 2 <
          |proc.projDiffSeq t (k + j) ω| ^ 2 :=
        pow_lt_pow_left₀ hω (by positivity) two_ne_zero
      have h2 : |proc.projDiffSeq t (k + j) ω| ^ 2 =
          ((idx : ℝ)⁻¹ ^ 2) * ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2 := by
        rw [sq_abs]; exact congrFun hX_sq ω
      have h3 : ε ^ 2 * tailUncondVar (proc.projDiffSeq t) proc.P k <
          ((idx : ℝ)⁻¹ ^ 2) * ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2 := by
        calc ε ^ 2 * tailUncondVar (proc.projDiffSeq t) proc.P k
            = (ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hs_pos.le]
          _ < _ := h2 ▸ h1
      have h4 : ε ^ 2 * (tailInvSqSum (proc.n + k) * (D / 2)) <
          ((idx : ℝ)⁻¹ ^ 2) * ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs_low (sq_nonneg ε)) h3
      have h5 : (idx : ℝ) ^ 2 * (ε ^ 2 * (tailInvSqSum (proc.n + k) * (D / 2))) <
          ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2 := by
        have hm := mul_lt_mul_of_pos_left h4 (sq_pos_of_pos hidx_pos)
        have hcancel : (idx : ℝ) ^ 2 * (((idx : ℝ)⁻¹ ^ 2) * ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2) =
            ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2 := by field_simp [hidx_pos.ne']
        rwa [hcancel] at hm
      have h6 : ((proc.n + k + 1 : ℕ) : ℝ) ≤ (idx : ℝ) ^ 2 * tailInvSqSum (proc.n + k) := by
        have hle1 : ((proc.n + k + 1 : ℕ) : ℝ) ≤ (idx : ℝ) := by
          dsimp [idx]; exact_mod_cast (by omega : proc.n + k + 1 ≤ proc.n + k + 1 + j)
        have hle2 : ((proc.n + k + 1 : ℕ) : ℝ)⁻¹ ≤ tailInvSqSum (proc.n + k) :=
          inv_succ_le_tailInvSqSum (proc.n + k)
        calc ((proc.n + k + 1 : ℕ) : ℝ)
            = ((proc.n + k + 1 : ℕ) : ℝ) ^ 2 * ((proc.n + k + 1 : ℕ) : ℝ)⁻¹ := by
              field_simp
          _ ≤ (idx : ℝ) ^ 2 * tailInvSqSum (proc.n + k) :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hle1 2) hle2
                (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
      calc K_ui ≤ ε ^ 2 * (D / 2) * ((proc.n + k + 1 : ℕ) : ℝ) := hk_K
        _ ≤ ε ^ 2 * (D / 2) * ((idx : ℝ) ^ 2 * tailInvSqSum (proc.n + k)) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = (idx : ℝ) ^ 2 * (ε ^ 2 * (tailInvSqSum (proc.n + k) * (D / 2))) := by ring
        _ < ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2 := h5
    have hZ2_int : Integrable (fun ω ↦ ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2) proc.P := by
      have h1 := (proc.integrable_and_condExp_inner_naturalGrad_sq hEx
        (m := proc.n + (k + j)) (by omega) t).1
      have h2 : proc.n + (k + j) + 1 = idx := by dsimp [idx]; omega
      rwa [h2] at h1
    have hZ_meas : Measurable (fun ω ↦ ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2) :=
      ((continuous_const.inner continuous_id).measurable.comp
        (proc.measurable_naturalGradSeq idx)).pow_const 2
    have hset_meas : MeasurableSet
        {ω' | K_ui < ‖⟪t, proc.naturalGradSeq idx ω'⟫ ^ 2‖} :=
      measurableSet_Ioi.preimage hZ_meas.norm
    have hX2_int : Integrable (fun ω ↦ proc.projDiffSeq t (k + j) ω ^ 2) proc.P :=
      (hZ2_int.const_mul _).congr (.of_forall fun ω ↦ (congrFun hX_sq ω).symm)
    calc ∫ ω in {ω' | ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k) <
            |proc.projDiffSeq t (k + j) ω'|},
          proc.projDiffSeq t (k + j) ω ^ 2 ∂proc.P
        ≤ ∫ ω in {ω' | K_ui < ‖⟪t, proc.naturalGradSeq idx ω'⟫ ^ 2‖},
            proc.projDiffSeq t (k + j) ω ^ 2 ∂proc.P :=
          setIntegral_mono_set hX2_int.integrableOn
            (.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hset_sub)
      _ = ((idx : ℝ)⁻¹ ^ 2) *
            ∫ ω in {ω' | K_ui < ‖⟪t, proc.naturalGradSeq idx ω'⟫ ^ 2‖},
              ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2 ∂proc.P := by
          simp_rw [hX_sq]; exact integral_const_mul _ _
      _ ≤ ((idx : ℝ)⁻¹ ^ 2) * η_tol := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hnorm_eq :
              ∫ ω in {ω' | K_ui < ‖⟪t, proc.naturalGradSeq idx ω'⟫ ^ 2‖},
                ⟪t, proc.naturalGradSeq idx ω⟫ ^ 2 ∂proc.P =
              ∫ ω in {ω' | K_ui < ‖⟪t, proc.naturalGradSeq idx ω'⟫ ^ 2‖},
                ‖⟪t, proc.naturalGradSeq idx ω⟫ ^ 2‖ ∂proc.P :=
            setIntegral_congr_fun hset_meas fun _ _ ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
          rw [hnorm_eq]
          simp only [Real.norm_eq_abs]
          have hidx_k : proc.n + 1 + (k + j) = idx := by dsimp [idx]; omega
          simpa only [hidx_k] using hK_ui (k + j)
  have hsum_lhs : Summable (fun j : ℕ ↦
      ∫ ω in {ω' | ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k) <
          |proc.projDiffSeq t (k + j) ω'|},
        proc.projDiffSeq t (k + j) ω ^ 2 ∂proc.P) :=
    Summable.of_nonneg_of_le
      (fun j ↦ setIntegral_nonneg_ae
        (measurableSet_Ioi.preimage (hX_meas (k + j)).norm)
        (.of_forall fun _ _ ↦ sq_nonneg _))
      hterm ((summable_tailInvSqSum (proc.n + k)).mul_right η_tol)
  have htsum_le :
      (∑' j : ℕ,
        ∫ ω in {ω' | ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k) <
            |proc.projDiffSeq t (k + j) ω'|},
          proc.projDiffSeq t (k + j) ω ^ 2 ∂proc.P) ≤
      tailInvSqSum (proc.n + k) * η_tol := by
    calc (∑' j : ℕ,
            ∫ ω in {ω' | ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k) <
                |proc.projDiffSeq t (k + j) ω'|},
              proc.projDiffSeq t (k + j) ω ^ 2 ∂proc.P)
        ≤ ∑' j : ℕ, ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * η_tol :=
          Summable.tsum_le_tsum hterm hsum_lhs
            ((summable_tailInvSqSum (proc.n + k)).mul_right η_tol)
      _ = tailInvSqSum (proc.n + k) * η_tol := tsum_mul_right
  have hdist_nn :
      0 ≤ (tailUncondVar (proc.projDiffSeq t) proc.P k)⁻¹ *
        ∑' j : ℕ,
          ∫ ω in {ω' | ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k) <
              |proc.projDiffSeq t (k + j) ω'|},
            proc.projDiffSeq t (k + j) ω ^ 2 ∂proc.P :=
    mul_nonneg (inv_nonneg.mpr (tailUncondVar_nonneg _ _ _))
      (tsum_nonneg fun j ↦
        setIntegral_nonneg_ae
          (measurableSet_Ioi.preimage (hX_meas (k + j)).norm)
          (.of_forall fun _ _ ↦ sq_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdist_nn]
  calc (tailUncondVar (proc.projDiffSeq t) proc.P k)⁻¹ *
        ∑' j : ℕ,
          ∫ ω in {ω' | ε * Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k) <
              |proc.projDiffSeq t (k + j) ω'|},
            proc.projDiffSeq t (k + j) ω ^ 2 ∂proc.P
      ≤ ((2 / D) * (tailInvSqSum (proc.n + k))⁻¹) * (tailInvSqSum (proc.n + k) * η_tol) :=
        mul_le_mul hs_inv_le htsum_le
          (tsum_nonneg fun j ↦
            setIntegral_nonneg_ae
              (measurableSet_Ioi.preimage (hX_meas (k + j)).norm)
              (.of_forall fun _ _ ↦ sq_nonneg _))
          (by positivity)
    _ = δ / 2 := by
        dsimp only [η_tol]
        have h2D : (2 / D) ≠ 0 := by positivity
        field_simp [hr_pos.ne', h2D, hD_pos.ne']
        exact div_self hD_pos.ne'
    _ < δ := half_lt_self hδ

end MultivariateVarianceAndLindeberg

/-! ### 3. Theorem 4 (`\ref{th:pred_CLT_mv}`): Multivariate Predictive CLT -/

section MultivariatePredictiveCLT

private lemma tendstoStablyKernel_zero_gaussianReal_zero {Ω : Type*}
    {mG : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : mG ≤ m₀) :
    TendstoStablyKernel (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ)) atTop
      (fun _ : Ω ↦ gaussianReal 0 0) mG P := by
  rw [tendstoStablyKernel_iff]
  refine ⟨hm, fun _ ↦ aemeasurable_const, fun _ ↦ inferInstance,
    fun _ _ ↦ measurable_const, fun f _ h ↦ ?_⟩
  have hce : P[fun _ : Ω ↦ h 0 | mG] = fun _ ↦ h 0 := condExp_const (μ := P) hm (h 0)
  have hint_g : ∫ y, h y ∂gaussianReal 0 0 = h 0 := by
    rw [gaussianReal_zero_var 0, integral_dirac]
  have h_eq : ∫ ω, f ω * P[fun _ : Ω ↦ h 0 | mG] ω ∂P =
      ∫ ω, f ω * (∫ y, h y ∂gaussianReal 0 0) ∂P := by
    rw [hce, hint_g]
  simp_rw [h_eq]
  exact tendsto_const_nhds

private lemma measurable_pi_sub {α ι : Type*} {π : ι → Type*} {mα : MeasurableSpace α}
    [∀ i, MeasurableSpace (π i)] {f : α → ∀ i, π i}
    (hf : ∀ i, @Measurable α (π i) mα _ (fun a ↦ f a i)) :
    @Measurable α (∀ i, π i) mα _ f :=
  @measurable_pi_iff α ι π mα _ |>.mpr hf

private lemma measurable_thetaLimit_mv {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) :
    Measurable[⨆ m, tailShiftFiltration proc.ℱ proc.n m] proc.thetaLimit := by
  have hcoord : Measurable[⨆ m, tailShiftFiltration proc.ℱ proc.n m]
      (fun ω j ↦ (tailShiftFiltration proc.ℱ proc.n).limitProcess
        (fun m ω' ↦ ∑ i ∈ Finset.range m, (proc.diffSeq (proc.n + 1 + i) ω').ofLp j)
        proc.P ω) :=
    measurable_pi_sub fun _ ↦ Filtration.stronglyMeasurable_limitProcess.measurable
  exact measurable_const.add ((WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hcoord)

private lemma measurable_invFisher_quad {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {M : MultivariateParametricModel p 𝒴}
    (proc : MultivariateResamplingProcess M (Ω := Ω)) (t : EuclideanSpace ℝ (Fin p)) :
    Measurable[⨆ m, tailShiftFiltration proc.ℱ proc.n m]
      (fun ω ↦ t.ofLp ⬝ᵥ ((M.fisherInfo (proc.thetaLimit ω))⁻¹).mulVec t.ofLp) := by
  have hinv : Measurable (fun θ ↦ t.ofLp ⬝ᵥ ((M.fisherInfo θ)⁻¹).mulVec t.ofLp) := by
    have hm : Measurable (fun θ ↦ (M.fisherInfo θ)⁻¹) :=
      TauCeti.measurable_matrix_inv.comp proc.measurable_fisherInfo
    change Measurable (fun θ ↦ ∑ j : Fin p, t.ofLp j *
      ∑ k : Fin p, (M.fisherInfo θ)⁻¹ j k * t.ofLp k)
    refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.const_mul ?_ _
    refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.mul_const ?_ _
    exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp hm)
  exact hinv.comp (measurable_thetaLimit_mv proc)

private lemma measurable_gaussianReal_of_var {Ω : Type*} {mG : MeasurableSpace Ω}
    {v : Ω → ℝ} (hv : Measurable[mG] v) (hv_nn : ∀ ω, 0 ≤ v ω)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable[mG] (fun ω ↦ gaussianReal 0 (NNReal.mk (v ω) (hv_nn ω)) s) := by
  have hmap : Measurable (fun x : ℝ ↦ gaussianReal 0 x.toNNReal s) :=
    ((Measure.measurable_coe hs).comp measurable_gaussianReal).comp
      (measurable_const.prodMk measurable_real_toNNReal)
  have hcomp : Measurable[mG] (fun ω ↦ gaussianReal 0 (v ω).toNNReal s) := hmap.comp hv
  have heq : (fun ω ↦ gaussianReal 0 (v ω).toNNReal s) =
      fun ω ↦ gaussianReal 0 (NNReal.mk (v ω) (hv_nn ω)) s := by
    ext ω; congr 2; apply NNReal.coe_injective; exact Real.coe_toNNReal (v ω) (hv_nn ω)
  rwa [heq] at hcomp

private lemma measurable_quad_of_matrix {p : ℕ} {Ω : Type*} {mG : MeasurableSpace Ω}
    {S : Ω → Matrix (Fin p) (Fin p) ℝ} (hS : Measurable[mG] S)
    (u : EuclideanSpace ℝ (Fin p)) :
    Measurable[mG] (fun ω ↦ u.ofLp ⬝ᵥ (S ω).mulVec u.ofLp) := by
  have hmap : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ u.ofLp ⬝ᵥ A.mulVec u.ofLp) := by
    change Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ ∑ j : Fin p, u.ofLp j *
      ∑ k : Fin p, A j k * u.ofLp k)
    refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.const_mul ?_ _
    refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.mul_const ?_ _
    exact (measurable_pi_apply k).comp (measurable_pi_apply j)
  exact hmap.comp hS

private lemma measurable_ite_set_of_measurable {Ω α : Type*} {mG : MeasurableSpace Ω}
    [MeasurableSpace α] {s : Set Ω} (hs : MeasurableSet[mG] s)
    {f g : Ω → α} (hf : Measurable[mG] f) (hg : Measurable[mG] g) :
    ∀ [DecidablePred (· ∈ s)], Measurable[mG] (fun ω ↦ if ω ∈ s then f ω else g ω) := by
  intro _ t ht
  have hset : (fun ω ↦ if ω ∈ s then f ω else g ω) ⁻¹' t =
      (s ∩ f ⁻¹' t) ∪ (sᶜ ∩ g ⁻¹' t) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  rw [hset]
  exact (hs.inter (hf ht)).union (hs.compl.inter (hg ht))

/-- **Cramér–Wold stable convergence for `r_{n+k}^{-1} (θ_∞ - θ_{n+k})`** (`Appendix F.2`,
eq. 1576): for every `t ∈ EuclideanSpace ℝ (Fin p)`,
`r_{n+k}⁻¹ ⟪t, θ_∞ - θ_{n+k}⟫ → N(0, t^T ℐ(θ_∞)⁻¹ t)` `(⨆ m, ℱ m)`-stably. -/
theorem th_pred_CLT_mv_proj {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {proc : MultivariateResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIMv proc)
    (hα : proc.α = invStep) (hlim_mem : ∀ᵐ ω ∂proc.P, proc.thetaLimit ω ∈ M.Θ)
    (t : EuclideanSpace ℝ (Fin p)) :
    let vLim : Ω → ℝ := fun ω ↦ t.ofLp ⬝ᵥ ((M.fisherInfo (proc.thetaLimit ω))⁻¹).mulVec t.ofLp
    TendstoStablyKernel
      (fun k ω ↦ ⟪(Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ •
        (proc.thetaLimit ω - proc.θ (proc.n + k) ω), t⟫)
      atTop (fun ω ↦ gaussianReal 0 (NNReal.mk (max 0 (vLim ω)) (le_max_left _ _)))
      (⨆ m, tailShiftFiltration proc.ℱ proc.n m) (m₀ := ‹MeasurableSpace Ω›) proc.P := by
  intro vLim
  have hθlim_m := measurable_thetaLimit_mv proc
  have hvLim_m : Measurable[⨆ m, tailShiftFiltration proc.ℱ proc.n m] vLim :=
    measurable_invFisher_quad proc t
  by_cases ht : t = 0
  · subst ht
    have hfn : (fun k ω ↦ ⟪(Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ •
        (proc.thetaLimit ω - proc.θ (proc.n + k) ω), (0 : EuclideanSpace ℝ (Fin p))⟫) =
        fun _ _ ↦ (0 : ℝ) := by ext k ω; simp only [inner_zero_right]
    have hker : (fun ω ↦ gaussianReal 0 (NNReal.mk (max 0 (vLim ω)) (le_max_left _ _))) =
        fun _ ↦ gaussianReal 0 0 := by
      ext ω; congr 2; apply NNReal.coe_injective; simp [vLim]
    rw [hfn, hker]
    exact tendstoStablyKernel_zero_gaussianReal_zero
      (iSup_le (tailShiftFiltration proc.ℱ proc.n).le)
  · obtain ⟨_, hD_pos, _, hsN_lim, hratio_ae⟩ :=
      lem_var_mv_proj hEx hUI hα hlim_mem ht
    have hmds := lem_L2_mv_proj_tailSumMartingaleDiffSeq hEx hUI t
    have hlind := lem_lind_mv_proj hEx hUI hα hlim_mem ht
    let D : ℝ := ∫ ω, vLim ω ∂proc.P
    let ηSq : Ω → ℝ := fun ω ↦ max 0 (vLim ω / D)
    have hη_eq_ae : ∀ᵐ ω ∂proc.P, ηSq ω = vLim ω / D := by
      filter_upwards [hlim_mem] with ω hmem
      have hnn : 0 ≤ vLim ω / D :=
        div_nonneg ((hEx.fisherInfo_posDef _ hmem).inv.posSemidef.dotProduct_mulVec_nonneg t.ofLp)
          hD_pos.le
      exact max_eq_right hnn
    have hη_m : Measurable[⨆ m, tailShiftFiltration proc.ℱ proc.n m] ηSq :=
      measurable_const.max (hvLim_m.div_const D)
    have hs_pos : ∀ᶠ k in atTop, 0 < tailUncondVar (proc.projDiffSeq t) proc.P k := by
      have h1 := (Metric.tendsto_nhds.mp hsN_lim (D / 2) (half_pos hD_pos))
      refine h1.mono fun k hk ↦ ?_
      have hr_pos : 0 < tailInvSqSum (proc.n + k) := tailInvSqSum_pos _
      rw [Real.dist_eq] at hk
      have hlow : D / 2 ≤ (tailInvSqSum (proc.n + k))⁻¹ *
          tailUncondVar (proc.projDiffSeq t) proc.P k := by linarith [(abs_lt.mp hk).1]
      have hmul := mul_le_mul_of_nonneg_left hlow hr_pos.le
      rw [mul_inv_cancel_left₀ hr_pos.ne'] at hmul
      linarith [mul_pos hr_pos (half_pos hD_pos)]
    let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ Finset.range m, proc.projDiffSeq t i ω
    let T_tail : ℕ → Ω → ℝ := fun k ω ↦
      (tailShiftFiltration proc.ℱ proc.n).limitProcess S proc.P ω - S k ω
    have hT_meas (k : ℕ) : AEMeasurable (T_tail k) proc.P :=
      ((Filtration.stronglyMeasurable_limitProcess.mono
        (iSup_le (tailShiftFiltration proc.ℱ proc.n).le)).sub
        (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
          ((isTailSumMartingaleDiffSeq_iff.mp hmds).1 i).1.mono
            ((tailShiftFiltration proc.ℱ proc.n).le (i + 1)))).aemeasurable
    have hV_aem (k : ℕ) : AEMeasurable (fun ω ↦
        tailPredictableQuadVar (proc.projDiffSeq t)
          (tailShiftFiltration proc.ℱ proc.n) proc.P k ω /
          tailUncondVar (proc.projDiffSeq t) proc.P k) proc.P := by
      rw [tailPredictableQuadVar_eq_infiniteRowPredictableQuadVar]
      exact ((hmds.infiniteArray.summable_and_integrable_infiniteRowPredictableQuadVar
        k).2.1.aemeasurable).div_const _
    have hV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ proc.P.real {ω | ε ≤
        |tailPredictableQuadVar (proc.projDiffSeq t)
          (tailShiftFiltration proc.ℱ proc.n) proc.P k ω /
          tailUncondVar (proc.projDiffSeq t) proc.P k - ηSq ω|}) atTop (𝓝 0) := by
      intro ε hε
      have hae : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
          tailPredictableQuadVar (proc.projDiffSeq t)
            (tailShiftFiltration proc.ℱ proc.n) proc.P k ω /
            tailUncondVar (proc.projDiffSeq t) proc.P k) atTop (𝓝 (ηSq ω)) := by
        filter_upwards [hratio_ae, hη_eq_ae] with ω hω heq; rwa [heq]
      have hm := tendstoInMeasure_of_tendsto_ae (fun k ↦ (hV_aem k).aestronglyMeasurable) hae
      simpa only [Real.dist_eq] using (tendstoInMeasure_iff_measureReal_dist.mp hm) ε hε
    obtain ⟨hst_raw, _⟩ :=
      hmds.tendstoStablyKernel_and_mixing_of_uncondLindeberg (P' := gaussianReal 0 1)
        hT_meas (fun k ↦ (hmds.tendsto_tail_limitProcess k).2.1)
        hs_pos (fun _ ↦ le_max_left _ _) hη_m hV_prob hlind
    let c_scale : ℕ → ℝ := fun k ↦
      Real.sqrt ((tailInvSqSum (proc.n + k))⁻¹ * tailUncondVar (proc.projDiffSeq t) proc.P k)
    have hc_lim : Tendsto c_scale atTop (𝓝 (Real.sqrt D)) :=
      (Real.continuous_sqrt.tendsto D).comp hsN_lim
    have hc_prob : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun k ↦ proc.P.real {ω | ε ≤ |c_scale k - Real.sqrt D|}) atTop (𝓝 0) := by
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc_lim ε hε)
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun k hk ↦ ?_
      have hemp : {ω : Ω | ε ≤ |c_scale k - Real.sqrt D|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        simpa only [Real.dist_eq] using hN₀ k hk
      rw [hemp, measureReal_empty]
    have hmul := hst_raw.mul_of_tendstoInMeasure (fun _ ↦ aemeasurable_const)
      measurable_const hc_prob
    have hker_eq : ∀ᵐ ω ∂proc.P,
        (gaussianReal 0 (NNReal.mk (ηSq ω) (le_max_left _ _))).map (fun x ↦ x * Real.sqrt D) =
          gaussianReal 0 (NNReal.mk (max 0 (vLim ω)) (le_max_left _ _)) := by
      filter_upwards [hlim_mem, hη_eq_ae] with ω hmem heq
      have hmap : (gaussianReal 0 (NNReal.mk (ηSq ω) (le_max_left _ _))).map
          (fun x ↦ x * Real.sqrt D) =
          (gaussianReal 0 (NNReal.mk (ηSq ω) (le_max_left _ _))).map
            (fun x ↦ 0 + Real.sqrt D * x) := by congr 1; ext x; ring
      rw [hmap, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [zero_add, mul_zero]
      congr 1; apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, heq]
      have hv_nn : 0 ≤ vLim ω :=
        (hEx.fisherInfo_posDef _ hmem).inv.posSemidef.dotProduct_mulVec_nonneg t.ofLp
      rw [Real.sq_sqrt hD_pos.le, max_eq_right hv_nn, mul_div_cancel₀ _ hD_pos.ne']
    have hst_mapped := hmul.congr_kernel_ae
      (κ₂ := fun ω ↦ gaussianReal 0 (NNReal.mk (max 0 (vLim ω)) (le_max_left _ _)))
      (fun _ ↦ inferInstance)
      (fun _ hs ↦ measurable_gaussianReal_of_var (measurable_const.max hvLim_m)
        (fun _ ↦ le_max_left _ _) hs)
      hker_eq
    have hY_aem (k : ℕ) : AEMeasurable (fun ω ↦
        ⟪(Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ •
          (proc.thetaLimit ω - proc.θ (proc.n + k) ω), t⟫) proc.P := by
      have hsub : Measurable (fun ω ↦ proc.thetaLimit ω - proc.θ (proc.n + k) ω) :=
        (hθlim_m.mono (iSup_le (tailShiftFiltration proc.ℱ proc.n).le) le_rfl).sub
          ((proc.stronglyMeasurable_θ (proc.n + k)).mono (proc.ℱ.le _)).measurable
      have hsm : Measurable (fun ω ↦ ((Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ : ℝ) •
          (proc.thetaLimit ω - proc.θ (proc.n + k) ω)) :=
        hsub.const_smul ((Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ : ℝ)
      exact ((continuous_id.inner continuous_const).measurable.comp hsm).aemeasurable
    have hfn_ae : ∀ᶠ k in atTop,
        (fun ω ↦ (T_tail k ω / Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k)) *
          c_scale k) =ᵐ[proc.P]
        fun ω ↦ ⟪(Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ •
          (proc.thetaLimit ω - proc.θ (proc.n + k) ω), t⟫ := by
      refine hs_pos.mono fun k hk_pos ↦ ?_
      filter_upwards [proc.inner_thetaLimit_sub_theta_ae_eq hEx hUI t k] with ω hω
      dsimp only [T_tail, S, c_scale]
      rw [← hω, real_inner_smul_left, real_inner_comm]
      have hr_pos : 0 < tailInvSqSum (proc.n + k) := tailInvSqSum_pos _
      rw [Real.sqrt_mul (inv_nonneg.mpr hr_pos.le), Real.sqrt_inv]
      have hsq_pos : 0 < Real.sqrt (tailUncondVar (proc.projDiffSeq t) proc.P k) :=
        Real.sqrt_pos.mpr hk_pos
      field_simp [hsq_pos.ne']
    exact hst_mapped.congr' hY_aem hfn_ae

/-- **Theorem 4 (`\ref{th:pred_CLT_mv}`, Multivariate Predictive Central Limit Theorem)**:
under Assumptions F.1 (`\ref{as:existence_mv}`) and F.2 (`\ref{as:UI_mv}`) with step sizes
`α_N = N⁻¹`,
1. `r_N⁻¹ (θ_∞ - θ_N)` converges `(⨆ m, ℱ m)`-stably to `N(0, ℐ(θ_∞)⁻¹)`, and
2. `\widehat{\Sigma}_N^{-1/2} (θ_∞ - θ_N) = r_N⁻¹ ℐ(θ_N)^{1/2} (θ_∞ - θ_N)` converges
   `(⨆ m, ℱ m)`-mixing (and in distribution) to `N(0, I_p)`, where
   `\widehat{\Sigma}_N = r_N^2 ℐ(θ_N)^{-1}` (`\ref{eq:pred_as_cov}`). -/
theorem th_pred_CLT_mv {p : ℕ} {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {proc : MultivariateResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIMv proc)
    (hα : proc.α = invStep) (hΘ_meas : MeasurableSet M.Θ)
    (hlim_mem : ∀ᵐ ω ∂proc.P, proc.thetaLimit ω ∈ M.Θ) :
    let invFisherLim : Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun ω ↦ by
        classical
        exact if proc.thetaLimit ω ∈ M.Θ then (M.fisherInfo (proc.thetaLimit ω))⁻¹ else 1
    TendstoStablyKernel
      (fun k ω ↦ (Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ •
        (proc.thetaLimit ω - proc.θ (proc.n + k) ω))
      atTop (fun ω ↦ multivariateGaussian 0 (invFisherLim ω))
      (⨆ m, tailShiftFiltration proc.ℱ proc.n m) (m₀ := ‹MeasurableSpace Ω›) proc.P ∧
    @TendstoMixing ℕ Ω (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p)) _ _
      (fun k ω ↦ (CFC.sqrt (M.fisherInfo (proc.θ (proc.n + k) ω))).toEuclideanLin
        ((Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ •
          (proc.thetaLimit ω - proc.θ (proc.n + k) ω)))
      atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (⨆ m, tailShiftFiltration proc.ℱ proc.n m) ‹MeasurableSpace Ω› inferInstance proc.P
      (multivariateGaussian 0 1) := by
  intro invFisherLim
  classical
  have hθlim_m := measurable_thetaLimit_mv proc
  have hinv_meas : Measurable (fun θ ↦ (M.fisherInfo θ)⁻¹) :=
    TauCeti.measurable_matrix_inv.comp proc.measurable_fisherInfo
  have hS_meas : Measurable[⨆ m, tailShiftFiltration proc.ℱ proc.n m] invFisherLim :=
    measurable_ite_set_of_measurable (hθlim_m hΘ_meas) (hinv_meas.comp hθlim_m) measurable_const
  have hS_pd : ∀ ω, (invFisherLim ω).PosDef := fun ω ↦ by
    dsimp only [invFisherLim]
    split_ifs with hmem
    · exact (hEx.fisherInfo_posDef _ hmem).inv
    · exact Matrix.PosDef.one
  have hS_psd : ∀ ω, (invFisherLim ω).PosSemidef := fun ω ↦ (hS_pd ω).posSemidef
  have hW_aem (k : ℕ) : AEMeasurable (fun ω ↦
      (Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ •
        (proc.thetaLimit ω - proc.θ (proc.n + k) ω)) proc.P := by
    have hsub : Measurable (fun ω ↦ proc.thetaLimit ω - proc.θ (proc.n + k) ω) :=
      (hθlim_m.mono (iSup_le (tailShiftFiltration proc.ℱ proc.n).le) le_rfl).sub
        ((proc.stronglyMeasurable_θ (proc.n + k)).mono (proc.ℱ.le _)).measurable
    exact (hsub.const_smul ((Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ : ℝ)).aemeasurable
  have hst : TendstoStablyKernel
      (fun k ω ↦ (Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ •
        (proc.thetaLimit ω - proc.θ (proc.n + k) ω))
      atTop (fun ω ↦ multivariateGaussian 0 (invFisherLim ω))
      (⨆ m, tailShiftFiltration proc.ℱ proc.n m) (m₀ := ‹MeasurableSpace Ω›) proc.P := by
    refine (tendstoStablyKernel_multivariateGaussian_iff
      (m := fun _ ↦ (0 : EuclideanSpace ℝ (Fin p)))
      (S := invFisherLim) measurable_const hS_meas hS_psd).mpr
      ⟨iSup_le (tailShiftFiltration proc.ℱ proc.n).le, hW_aem, fun u ↦ ?_⟩
    have hproj := th_pred_CLT_mv_proj hEx hUI hα hlim_mem u
    have hquad_m := measurable_quad_of_matrix hS_meas u
    simp only [inner_zero_left]
    refine hproj.congr_kernel_ae
      (κ₂ := fun ω ↦ gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ (invFisherLim ω).mulVec u.ofLp)
        ((hS_psd ω).dotProduct_mulVec_nonneg u.ofLp)))
      (fun _ ↦ inferInstance)
      (fun _ hs ↦ measurable_gaussianReal_of_var hquad_m
        (fun ω ↦ (hS_psd ω).dotProduct_mulVec_nonneg u.ofLp) hs) ?_
    filter_upwards [hlim_mem] with ω hmem
    congr 1; apply NNReal.coe_injective
    have hv_nn : 0 ≤ u.ofLp ⬝ᵥ ((M.fisherInfo (proc.thetaLimit ω))⁻¹).mulVec u.ofLp :=
      (hEx.fisherInfo_posDef _ hmem).inv.posSemidef.dotProduct_mulVec_nonneg u.ofLp
    simp only [NNReal.coe_mk, invFisherLim, hmem, ↓reduceIte, max_eq_right hv_nn]
  let fisherLim : Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun ω ↦ if proc.thetaLimit ω ∈ M.Θ then M.fisherInfo (proc.thetaLimit ω) else 1
  have hF_meas : Measurable[⨆ m, tailShiftFiltration proc.ℱ proc.n m] fisherLim :=
    measurable_ite_set_of_measurable (hθlim_m hΘ_meas)
      (proc.measurable_fisherInfo.comp hθlim_m) measurable_const
  have hF_pd : ∀ ω, (fisherLim ω).PosDef := fun ω ↦ by
    dsimp only [fisherLim]; split_ifs with hmem
    · exact hEx.fisherInfo_posDef _ hmem
    · exact Matrix.PosDef.one
  have hst_inv : TendstoStablyKernel
      (fun k ω ↦ (Real.sqrt (tailInvSqSum (proc.n + k)))⁻¹ •
        (proc.thetaLimit ω - proc.θ (proc.n + k) ω))
      atTop (fun ω ↦ multivariateGaussian 0 (fisherLim ω)⁻¹)
      (⨆ m, tailShiftFiltration proc.ℱ proc.n m) (m₀ := ‹MeasurableSpace Ω›) proc.P := by
    have heq : (fun ω ↦ multivariateGaussian 0 (fisherLim ω)⁻¹) =
        fun ω ↦ multivariateGaussian 0 (invFisherLim ω) := by
      ext ω; dsimp only [fisherLim, invFisherLim]
      split_ifs <;> simp
    rwa [heq]
  have hM_meas (k : ℕ) : AEMeasurable (fun ω ↦ M.fisherInfo (proc.θ (proc.n + k) ω)) proc.P :=
    (proc.measurable_fisherInfo.comp
      ((proc.stronglyMeasurable_θ (proc.n + k)).mono (proc.ℱ.le _)).measurable).aemeasurable
  have hM_herm (k : ℕ) : ∀ᵐ ω ∂proc.P, (M.fisherInfo (proc.θ (proc.n + k) ω)).IsHermitian :=
    .of_forall fun ω ↦ hEx.fisherInfo_isHermitian (proc.θ_mem (proc.n + k) ω)
  have hM_ae : ∀ᵐ ω ∂proc.P,
      Tendsto (fun k : ℕ ↦ M.fisherInfo (proc.θ (proc.n + k) ω)) atTop (𝓝 (fisherLim ω)) := by
    filter_upwards [proc.tendsto_ae_thetaLimit hEx hUI, hlim_mem] with ω hθ hmem
    simp only [fisherLim, hmem, ↓reduceIte]
    exact (hEx.continuousAt_fisherInfo_matrix hmem).tendsto.comp hθ
  refine ⟨hst, cfc_sqrt_multivariateGaussian_mixing_of_tendsto_ae hF_meas (.of_forall hF_pd)
    hst_inv hM_meas hM_herm hM_ae (HasLaw.id (μ := multivariateGaussian 0 1))⟩

end MultivariatePredictiveCLT

end Papers.arxiv_2410_17692
