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

public import Papers.arxiv_2410_17692.MultivariateCLT

/-!
# Multivariate Bernstein–von Mises Moment & Cramér–Wold Preliminaries (`Appendix F.3`)

This module defines `DoubleIndexedMultivariateArray` (`Section 5.1`, eq. 574) and establishes the
uniform fourth-moment bound (`Proposition F.2`), row-0 unconditional variance convergence
(`Lemma F.3`), uniform `L²` contraction (`Lemma F.4`), and a Cramér–Wold convergence-in-distribution
lemma across varying row probability spaces for `Theorem 5` (`\ref{th:bvm_as_mv}`).
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17692

/-! ### 1. Double-Indexed Multivariate Resampling Array (`Section 5.1`, eq. 574) -/

section MultivariateBvMArray

/-- Double-indexed multivariate predictive resampling family (`Section 5.1`, eq. 574):
for each sample size `n`, a multivariate predictive resampling process `row n` starting at
`θ_{n, 0} = θ_init n` with step sizes `(n + i)⁻¹` (`i ≥ 1`). -/
structure DoubleIndexedMultivariateArray {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : MultivariateParametricModel p 𝒴) where
  /-- Row-dependent probability spaces `(Ω_n, ℱ_{n, ·}, P_n)`. -/
  Ω : ℕ → Type*
  /-- Measurable space structure on `Ω_n`. -/
  instMeas : ∀ n, MeasurableSpace (Ω n)
  /-- Initial estimator sequence `θ_n ∈ ℝ^p` at sample size `n`. -/
  θ_init : ℕ → EuclideanSpace ℝ (Fin p)
  /-- Multivariate predictive resampling process at sample size `n`. -/
  row : ∀ n, MultivariateResamplingProcess M (Ω := Ω n)
  /-- Row `n` starts at index `0`. -/
  row_n_eq_zero : ∀ n, (row n).n = 0
  /-- Row `n` starts at `θ_init n`. -/
  row_init_eq : ∀ n, (row n).θ_init = θ_init n
  /-- Row `n` uses step sizes `(n + i)⁻¹` (`i ≥ 1`). -/
  row_step_eq : ∀ n i, (row n).α i = ((n + i : ℕ) : ℝ)⁻¹

attribute [instance] DoubleIndexedMultivariateArray.instMeas

lemma DoubleIndexedMultivariateArray.row_tailStepSqSum_eq {p : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : MultivariateParametricModel p 𝒴}
    (arr : DoubleIndexedMultivariateArray M) (n : ℕ) :
    tailStepSqSum (arr.row n).α 0 = tailInvSqSum n := by
  rw [tailStepSqSum_def, tailInvSqSum_def]
  refine tsum_congr fun j ↦ ?_
  rw [arr.row_step_eq n (0 + 1 + j)]
  have hidx : n + (0 + 1 + j) = n + 1 + j := by omega
  simp [hidx]

lemma DoubleIndexedMultivariateArray.row_tailStepSqSum_le_zero {p : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : MultivariateParametricModel p 𝒴}
    (arr : DoubleIndexedMultivariateArray M) (n : ℕ) :
    tailStepSqSum (arr.row n).α (arr.row n).n ≤ tailInvSqSum 0 := by
  rw [arr.row_n_eq_zero, arr.row_tailStepSqSum_eq, tailInvSqSum_def, tailInvSqSum_def]
  refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_tailInvSqSum n) (summable_tailInvSqSum 0)
  have hge : ((0 + 1 + j : ℕ) : ℝ) ≤ ((n + 1 + j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 + 1 + j ≤ n + 1 + j)
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 2

lemma DoubleIndexedMultivariateArray.row_proj_isTailSumMartingaleDiffSeq {p : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : MultivariateParametricModel p 𝒴}
    (hEx : SatisfiesExistenceMv M) (hZ4 : SatisfiesFourthMomentPolyBoundMv M)
    (arr : DoubleIndexedMultivariateArray M) (t : EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    IsTailSumMartingaleDiffSeq ((arr.row n).projDiffSeq t)
      (tailShiftFiltration (arr.row n).ℱ (arr.row n).n) (arr.row n).P :=
  lem_L2_mv_proj_tailSumMartingaleDiffSeq hEx (prop_Z4_mv_satisfiesUI hEx hZ4 (arr.row n)) t

lemma DoubleIndexedMultivariateArray.row_proj_infiniteMartingaleDiffArray {p : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : MultivariateParametricModel p 𝒴}
    (hEx : SatisfiesExistenceMv M) (hZ4 : SatisfiesFourthMomentPolyBoundMv M)
    (arr : DoubleIndexedMultivariateArray M) (t : EuclideanSpace ℝ (Fin p)) :
    IsInfiniteMartingaleDiffArray
      (fun n j ω ↦ ⟪t, (arr.row n).diffSeq (j + 1) ω⟫)
      (fun n ↦ (arr.row n).ℱ) (fun n ↦ (arr.row n).P) := by
  refine isInfiniteMartingaleDiffArray_iff.mpr ⟨fun n j ↦ ?_, fun n ↦ ?_⟩
  · have hmds := arr.row_proj_isTailSumMartingaleDiffSeq hEx hZ4 t n
    obtain ⟨hsm, hmem, hint, hce⟩ := (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j
    rw [tailShiftFiltration_apply, arr.row_n_eq_zero, Nat.zero_add] at hsm hce
    have hidx : (arr.row n).n + 1 + j = j + 1 := by rw [arr.row_n_eq_zero]; omega
    have hproj_eq : (arr.row n).projDiffSeq t j =
        fun ω ↦ ⟪t, (arr.row n).diffSeq (j + 1) ω⟫ := by
      ext ω; rw [MultivariateResamplingProcess.projDiffSeq_def, hidx]
    rw [hproj_eq] at hsm hmem hint hce
    exact ⟨hsm, hmem, hint, hce⟩
  · have hmds := arr.row_proj_isTailSumMartingaleDiffSeq hEx hZ4 t n
    have hidx (j : ℕ) : (arr.row n).n + 1 + j = j + 1 := by rw [arr.row_n_eq_zero]; omega
    simpa only [MultivariateResamplingProcess.projDiffSeq_def, hidx] using
      (isTailSumMartingaleDiffSeq_iff.mp hmds).2

lemma DoubleIndexedMultivariateArray.row_theta_eq_init_add_sum {p : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : MultivariateParametricModel p 𝒴}
    (arr : DoubleIndexedMultivariateArray M) (n k : ℕ) (ω : arr.Ω n) :
    (arr.row n).θ k ω =
      arr.θ_init n + ∑ j ∈ Finset.range k, (arr.row n).diffSeq (j + 1) ω := by
  have h1 := (arr.row n).theta_add_eq_init_add_sum k ω
  rw [arr.row_n_eq_zero, arr.row_init_eq] at h1
  simp only [zero_add] at h1
  rw [← h1]
  refine congrArg (arr.θ_init n + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1; omega

lemma DoubleIndexedMultivariateArray.row_thetaLimit_sub_init_eq {p : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : MultivariateParametricModel p 𝒴}
    (arr : DoubleIndexedMultivariateArray M) (n : ℕ) (ω : arr.Ω n) (r : Fin p) :
    ((arr.row n).thetaLimit ω - arr.θ_init n).ofLp r =
      (tailShiftFiltration (arr.row n).ℱ (arr.row n).n).limitProcess
        (fun m ω' ↦ ∑ i ∈ Finset.range m, ((arr.row n).diffSeq (i + 1) ω').ofLp r)
        (arr.row n).P ω := by
  rw [MultivariateResamplingProcess.thetaLimit_def, arr.row_init_eq, add_sub_cancel_left]
  have hidx (i : ℕ) : (arr.row n).n + 1 + i = i + 1 := by rw [arr.row_n_eq_zero]; omega
  simp only [hidx]

lemma measurable_row_thetaLimit {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (arr : DoubleIndexedMultivariateArray M) (n : ℕ) :
    Measurable (arr.row n).thetaLimit := by
  have hcoord : Measurable (fun ω (j : Fin p) ↦
      (tailShiftFiltration (arr.row n).ℱ (arr.row n).n).limitProcess
        (fun m ω' ↦ ∑ i ∈ Finset.range m,
          ((arr.row n).diffSeq ((arr.row n).n + 1 + i) ω').ofLp j)
        (arr.row n).P ω) :=
    measurable_pi_iff.mpr fun _ ↦
      Filtration.stronglyMeasurable_limitProcess.measurable.mono
        (iSup_le fun m ↦ (tailShiftFiltration (arr.row n).ℱ (arr.row n).n).le m) le_rfl
  exact measurable_const.add ((WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hcoord)

lemma row_limitProcess_inner_ae_eq {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    (hZ4 : SatisfiesFourthMomentPolyBoundMv M) (arr : DoubleIndexedMultivariateArray M)
    (t : EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    (fun ω ↦
      (tailShiftFiltration (arr.row n).ℱ (arr.row n).n).limitProcess
        (fun m ω' ↦ ∑ j ∈ Finset.range m, (arr.row n).projDiffSeq t j ω')
        (arr.row n).P ω -
      ∑ j ∈ Finset.range 0, (arr.row n).projDiffSeq t j ω) =ᵐ[(arr.row n).P]
    fun ω ↦ ⟪t, (arr.row n).thetaLimit ω - arr.θ_init n⟫ := by
  have ht_lim := (arr.row_proj_isTailSumMartingaleDiffSeq hEx hZ4 t n).tendsto_tail_limitProcess 0
  have hcoord_lim (r : Fin p) : ∀ᵐ ω ∂(arr.row n).P, Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, ((arr.row n).diffSeq (j + 1) ω).ofLp r) atTop
      (𝓝 (((arr.row n).thetaLimit ω - arr.θ_init n).ofLp r)) := by
    let e : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single r (1 : ℝ))
    have he := ((arr.row_proj_isTailSumMartingaleDiffSeq hEx hZ4 e n).tendsto_tail_limitProcess 0).1
    filter_upwards [he] with ω hω
    have h1 : (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (arr.row n).projDiffSeq e (0 + j) ω) =
        fun k ↦ ∑ j ∈ Finset.range k, ((arr.row n).diffSeq (j + 1) ω).ofLp r := by
      ext k; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : (arr.row n).n + 1 + (0 + j) = j + 1 := by rw [arr.row_n_eq_zero]; omega
      rw [MultivariateResamplingProcess.projDiffSeq_def, hidx]
      simp [e, EuclideanSpace.inner_single_left]
    rw [h1] at hω
    have hlim_eq :
        (tailShiftFiltration (arr.row n).ℱ (arr.row n).n).limitProcess
          (fun m ω' ↦ ∑ j ∈ Finset.range m, (arr.row n).projDiffSeq e j ω') (arr.row n).P ω -
        ∑ j ∈ Finset.range 0, (arr.row n).projDiffSeq e j ω =
        ((arr.row n).thetaLimit ω - arr.θ_init n).ofLp r := by
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero,
        arr.row_thetaLimit_sub_init_eq n ω r]
      congr 1
      ext m ω'
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : (arr.row n).n + 1 + j = j + 1 := by rw [arr.row_n_eq_zero]; omega
      rw [MultivariateResamplingProcess.projDiffSeq_def, hidx]
      simp [e, EuclideanSpace.inner_single_left]
    rwa [hlim_eq] at hω
  filter_upwards [ht_lim.1, ae_all_iff.mpr hcoord_lim] with ω h1 h2
  have hsum_eq (k : ℕ) :
      ∑ j ∈ Finset.range k, (arr.row n).projDiffSeq t (0 + j) ω =
        ∑ r : Fin p, t.ofLp r *
          ∑ j ∈ Finset.range k, ((arr.row n).diffSeq (j + 1) ω).ofLp r := by
    have hterm (j : ℕ) : (arr.row n).projDiffSeq t (0 + j) ω =
        ∑ r : Fin p, t.ofLp r * ((arr.row n).diffSeq (j + 1) ω).ofLp r := by
      have hidx : (arr.row n).n + 1 + (0 + j) = j + 1 := by rw [arr.row_n_eq_zero]; omega
      simp only [MultivariateResamplingProcess.projDiffSeq_def, hidx, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    simp_rw [hterm, Finset.mul_sum]
    exact Finset.sum_comm
  have hlim_rhs : Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (arr.row n).projDiffSeq t (0 + j) ω) atTop
      (𝓝 ⟪t, (arr.row n).thetaLimit ω - arr.θ_init n⟫) := by
    simp_rw [hsum_eq]
    have hinner : ⟪t, (arr.row n).thetaLimit ω - arr.θ_init n⟫ =
        ∑ r : Fin p, t.ofLp r * ((arr.row n).thetaLimit ω - arr.θ_init n).ofLp r := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hinner]
    classical
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul (h2 a)).add ih
  exact tendsto_nhds_unique h1 hlim_rhs

end MultivariateBvMArray

/-! ### 2. Uniform Fourth-Moment & Projected UI Bounds (`Proposition F.2`, `Lemmas F.3–F.4`) -/

section MultivariateBvMUniformMoments

private lemma inner_pow_four_le {p : ℕ} (t z : EuclideanSpace ℝ (Fin p)) :
    ⟪t, z⟫ ^ 4 ≤ ‖t‖ ^ 4 * ‖z‖ ^ 4 := by
  have hcs : |⟪t, z⟫| ≤ ‖t‖ * ‖z‖ := abs_real_inner_le_norm t z
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hcs 4
  have habs4 : |⟪t, z⟫| ^ 4 = ⟪t, z⟫ ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [habs4, mul_pow] at hpow
  exact hpow

private lemma integrable_finset_sum_bvm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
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

private lemma integral_finset_sum_bvm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hint_s := integrable_finset_sum_bvm s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [heq, integral_add (hf a (Finset.mem_insert_self a s)) hint_s, Finset.sum_insert ha,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Proposition F.2 (`\ref{app:prop:Z4_mv_bvm}`)**: under Assumption F.1 and Proposition F.1,
if `θ_n → θ^*`, then `sup_{n, i} E[‖Z_{n, i+1}‖^4] < ∞` and for every `t ∈ ℝ^p`, both
`{⟪t, Z_{n, i+1}⟫^2}_{n, i}` and `{t^T ℐ(θ_{n, i})⁻¹ t}_{n, i}` are uniformly integrable. -/
theorem prop_Z4_mv_bvm {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    (hZ4 : SatisfiesFourthMomentPolyBoundMv M)
    (arr : DoubleIndexedMultivariateArray M) {θ_star : EuclideanSpace ℝ (Fin p)}
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    (∃ M₄ : ℝ, 0 ≤ M₄ ∧ ∀ n i : ℕ,
      Integrable (fun ω ↦ ‖(arr.row n).naturalGradSeq (i + 1) ω‖ ^ 4) (arr.row n).P ∧
      ∫ ω, ‖(arr.row n).naturalGradSeq (i + 1) ω‖ ^ 4 ∂(arr.row n).P ≤ M₄) ∧
    (∀ t : EuclideanSpace ℝ (Fin p),
      IsUnifIntegrable
        (fun q : ℕ × ℕ ↦ fun ω ↦ ⟪t, (arr.row q.1).naturalGradSeq (q.2 + 1) ω⟫ ^ 2)
        (fun q : ℕ × ℕ ↦ (arr.row q.1).P) ∧
      IsUnifIntegrable
        (fun q : ℕ × ℕ ↦ fun ω ↦
          t.ofLp ⬝ᵥ ((M.fisherInfo ((arr.row q.1).θ q.2 ω))⁻¹).mulVec t.ofLp)
        (fun q : ℕ × ℕ ↦ (arr.row q.1).P)) := by
  obtain ⟨B, C, hB_nn, hC_nn, hBC⟩ := hZ4
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hconv 1 zero_lt_one)
  let M_init : ℝ := max (‖θ_star‖ + 1)
    ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      fun n ↦ ‖arr.θ_init n‖)
  have hinit_bdd : ∀ n : ℕ, ‖arr.θ_init n‖ ≤ M_init := by
    intro n
    by_cases hn : n ≤ N₀
    · exact le_trans (Finset.le_sup' (fun m ↦ ‖arr.θ_init m‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
    · have h1 := hN₀ n (by omega)
      rw [dist_eq_norm] at h1
      have hnorm : ‖arr.θ_init n‖ ≤ ‖θ_star‖ + 1 := by
        have htri : ‖arr.θ_init n‖ ≤ ‖arr.θ_init n - θ_star‖ + ‖θ_star‖ := by
          simpa using norm_add_le (arr.θ_init n - θ_star) θ_star
        linarith
      exact hnorm.trans (le_max_left _ _)
  let S₀ : ℝ := tailInvSqSum 0
  let D₃ : ℝ := z4MvBoundD3 C 1 S₀
  let D₄ : ℝ := z4MvBoundD4 B C 1 S₀
  let M₄ : ℝ := B + C * (D₃ * M_init ^ 4 + D₄)
  have hrow_bdd : ∀ n i : ℕ,
      Integrable (fun ω ↦ ‖(arr.row n).naturalGradSeq (i + 1) ω‖ ^ 4) (arr.row n).P ∧
      ∫ ω, ‖(arr.row n).naturalGradSeq (i + 1) ω‖ ^ 4 ∂(arr.row n).P ≤ M₄ := by
    intro n i
    have hmain := z4_mv_fourth_moment_bdd_of_step_le hEx (arr.row n) hB_nn hC_nn zero_le_one hBC
      fun k ↦ by
        rw [arr.row_n_eq_zero, arr.row_step_eq]
        have hge : (1 : ℝ) ≤ ((n + (0 + 1 + k) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ n + (0 + 1 + k))
        exact inv_le_one_of_one_le₀ hge
    have hidx : (arr.row n).n + 1 + i = i + 1 := by rw [arr.row_n_eq_zero]; omega
    obtain ⟨hint, hle⟩ := hmain.2 i
    rw [hidx] at hint hle
    rw [arr.row_init_eq] at hle
    refine ⟨hint, hle.trans ?_⟩
    have hS_le : tailStepSqSum (arr.row n).α (arr.row n).n ≤ S₀ :=
      arr.row_tailStepSqSum_le_zero n
    have hS_nn : 0 ≤ tailStepSqSum (arr.row n).α (arr.row n).n :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    have hD₃_le := z4MvBoundD3_mono_S hC_nn zero_le_one hS_le
    have hD₄_le := z4MvBoundD4_mono_S hB_nn hC_nn zero_le_one hS_nn hS_le
    have hpow4 : ‖arr.θ_init n‖ ^ 4 ≤ M_init ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (hinit_bdd n) 4
    dsimp only [M₄, D₃, D₄]
    have hterm_le :
        z4MvBoundD3 C 1 (tailStepSqSum (arr.row n).α (arr.row n).n) * ‖arr.θ_init n‖ ^ 4 ≤
          z4MvBoundD3 C 1 S₀ * M_init ^ 4 :=
      mul_le_mul hD₃_le hpow4 (pow_nonneg (norm_nonneg _) 4) (z4MvBoundD3_nonneg _ _ _)
    nlinarith
  have hM₄_nn : 0 ≤ M₄ :=
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4).trans (hrow_bdd 0 0).2
  refine ⟨⟨M₄, hM₄_nn, hrow_bdd⟩, fun t ↦ ?_⟩
  have hui_Z2 : IsUnifIntegrable
      (fun q : ℕ × ℕ ↦ fun ω ↦ ⟪t, (arr.row q.1).naturalGradSeq (q.2 + 1) ω⟫ ^ 2)
      (fun q : ℕ × ℕ ↦ (arr.row q.1).P) := by
    refine isUnifIntegrable_sq_of_pow_four_bdd
      (Z := fun q : ℕ × ℕ ↦ fun ω ↦ ⟪t, (arr.row q.1).naturalGradSeq (q.2 + 1) ω⟫)
      (fun q ↦ ?_) (fun q ↦ ?_) (C := ‖t‖ ^ 4 * M₄) fun q ↦ ?_
    · have hmeas_z := (arr.row q.1).measurable_naturalGradSeq (q.2 + 1)
      exact ((continuous_const.inner continuous_id).measurable.comp hmeas_z).aestronglyMeasurable
    · obtain ⟨hZ4_int, _⟩ := hrow_bdd q.1 q.2
      have hmeas_z := (arr.row q.1).measurable_naturalGradSeq (q.2 + 1)
      have hm : Measurable (fun ω ↦ ⟪t, (arr.row q.1).naturalGradSeq (q.2 + 1) ω⟫ ^ 4) :=
        ((continuous_const.inner continuous_id).measurable.comp hmeas_z).pow_const 4
      refine Integrable.mono' (hZ4_int.const_mul (‖t‖ ^ 4)) hm.aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact inner_pow_four_le t _
    · obtain ⟨hZ4_int, hZ4_le⟩ := hrow_bdd q.1 q.2
      have hmeas_z := (arr.row q.1).measurable_naturalGradSeq (q.2 + 1)
      have hm : Measurable (fun ω ↦ ⟪t, (arr.row q.1).naturalGradSeq (q.2 + 1) ω⟫ ^ 4) :=
        ((continuous_const.inner continuous_id).measurable.comp hmeas_z).pow_const 4
      have hint4 : Integrable
          (fun ω ↦ ⟪t, (arr.row q.1).naturalGradSeq (q.2 + 1) ω⟫ ^ 4) (arr.row q.1).P := by
        refine Integrable.mono' (hZ4_int.const_mul (‖t‖ ^ 4)) hm.aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact inner_pow_four_le t _
      calc ∫ ω, ⟪t, (arr.row q.1).naturalGradSeq (q.2 + 1) ω⟫ ^ 4 ∂(arr.row q.1).P
          ≤ ∫ ω, ‖t‖ ^ 4 * ‖(arr.row q.1).naturalGradSeq (q.2 + 1) ω‖ ^ 4 ∂(arr.row q.1).P :=
            integral_mono hint4 (hZ4_int.const_mul _) fun ω ↦ inner_pow_four_le t _
        _ = ‖t‖ ^ 4 * ∫ ω, ‖(arr.row q.1).naturalGradSeq (q.2 + 1) ω‖ ^ 4 ∂(arr.row q.1).P :=
            integral_const_mul _ _
        _ ≤ ‖t‖ ^ 4 * M₄ := mul_le_mul_of_nonneg_left hZ4_le (by positivity)
  have hui_I : IsUnifIntegrable
      (fun q : ℕ × ℕ ↦ fun ω ↦
        t.ofLp ⬝ᵥ ((M.fisherInfo ((arr.row q.1).θ q.2 ω))⁻¹).mulVec t.ofLp)
      (fun q : ℕ × ℕ ↦ (arr.row q.1).P) := by
    have hce := hui_Z2.condExp (m := fun q : ℕ × ℕ ↦ (arr.row q.1).ℱ q.2)
      fun q ↦ (arr.row q.1).ℱ.le q.2
    refine hce.congr_ae fun q ↦ ?_
    have hle : (arr.row q.1).n ≤ q.2 := by rw [arr.row_n_eq_zero]; exact Nat.zero_le _
    exact ((arr.row q.1).integrable_and_condExp_inner_naturalGrad_sq hEx hle t).2
  exact ⟨hui_Z2, hui_I⟩

/-- **Lemma F.3 (`\ref{app:lem:sn_UI_mv}`)**: for every `t ∈ ℝ^p`, the row-0 unconditional variance
`s_{n, 0}^2(t) = ∑_{j=0}^∞ (n + 1 + j)⁻² E[t^T ℐ(θ_{n, j})⁻¹ t]` converges to `0` as `n → ∞`. -/
theorem lem_sn_zero_tendsto_mv {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    (hZ4 : SatisfiesFourthMomentPolyBoundMv M)
    (arr : DoubleIndexedMultivariateArray M) {θ_star : EuclideanSpace ℝ (Fin p)}
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) (t : EuclideanSpace ℝ (Fin p)) :
    Tendsto (fun n : ℕ ↦
      infiniteRowUncondVar (fun m j ω ↦ ⟪t, (arr.row m).diffSeq (j + 1) ω⟫)
        (fun m ↦ (arr.row m).P) n) atTop (𝓝 0) := by
  obtain ⟨_, hui_all⟩ := prop_Z4_mv_bvm hEx hZ4 arr hconv
  obtain ⟨K, _, hK_bdd⟩ := (hui_all t).1.sup_integral_abs_le_prob
  have hinv_lim : Tendsto (fun n : ℕ ↦ 2 * K * (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * K)).mul hnat
  refine squeeze_zero (fun n ↦ infiniteRowUncondVar_nonneg _ _ n) (fun n ↦ ?_) hinv_lim
  rw [infiniteRowUncondVar_def]
  have hsum_lhs := (isInfiniteMartingaleDiffArray_iff.mp
    (arr.row_proj_infiniteMartingaleDiffArray hEx hZ4 t)).2 n
  calc ∑' j : ℕ, ∫ ω, ⟪t, (arr.row n).diffSeq (j + 1) ω⟫ ^ 2 ∂(arr.row n).P
      ≤ ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * K := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_lhs
          ((summable_tailInvSqSum n).mul_right K)
        have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
        have hfn : (fun ω ↦ ⟪t, (arr.row n).diffSeq (j + 1) ω⟫ ^ 2) =
            fun ω ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
              |⟪t, (arr.row n).naturalGradSeq (j + 1) ω⟫ ^ 2| := by
          ext ω
          rw [MultivariateResamplingProcess.diffSeq_def,
            ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
            (arr.row n).update_eq (j + 1) hgt ω, add_sub_cancel_left, real_inner_smul_right,
            arr.row_step_eq n (j + 1), abs_of_nonneg (sq_nonneg _), mul_pow, Nat.add_sub_cancel]
          have hidx : n + (j + 1) = n + 1 + j := by omega
          rw [hidx]; rfl
        rw [hfn, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hK_bdd (n, j)) (by positivity)
    _ = tailInvSqSum n * K := tsum_mul_right
    _ ≤ (2 * ((n + 1 : ℕ) : ℝ)⁻¹) * K := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        cases n with
        | zero =>
            rw [tailInvSqSum_def 0]
            have hsplit := (summable_tailInvSqSum 0).sum_add_tsum_nat_add 1
            have h0_term : ∑ i ∈ Finset.range 1, ((0 + 1 + i : ℕ) : ℝ)⁻¹ ^ 2 = 1 := by simp
            have htail1 : ∑' i : ℕ, ((0 + 1 + (i + 1) : ℕ) : ℝ)⁻¹ ^ 2 = tailInvSqSum 1 := by
              refine tsum_congr fun i ↦ ?_; congr 3; omega
            rw [← hsplit, h0_term, htail1]
            have hle1 := tailInvSqSum_le_inv (by norm_num : 1 ≤ 1)
            norm_num at hle1 ⊢
            linarith
        | succ m =>
            have h1 := tailInvSqSum_le_inv (by omega : 1 ≤ m + 1)
            have hge : ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : m + 1 + 1 ≤ 2 * (m + 1))
            have hinv_le : ((2 * ((m + 1 : ℕ) : ℝ))⁻¹) ≤ ((m + 1 + 1 : ℕ) : ℝ)⁻¹ :=
              inv_anti₀ (by positivity) hge
            have h2 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 2 * ((m + 1 + 1 : ℕ) : ℝ)⁻¹ := by
              rw [mul_inv] at hinv_le
              linarith
            exact h1.trans h2
    _ = 2 * K * ((n + 1 : ℕ) : ℝ)⁻¹ := by ring

/-- **Lemma F.4 (`\ref{app:lem:L2_mv}`)**: under Assumption F.1, Proposition F.1, and `θ_n → θ^*`,
`sup_{i : ℕ} E[‖θ_{n, i} - θ^*‖^2] → 0` as `n → ∞`, so
`sup_{i : ℕ} P_n(‖θ_{n, i} - θ^*‖ ≥ ε) → 0`. -/
theorem lem_L2_mv_bvm {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    (hZ4 : SatisfiesFourthMomentPolyBoundMv M)
    (arr : DoubleIndexedMultivariateArray M) {θ_star : EuclideanSpace ℝ (Fin p)}
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : ℕ,
      ∫ ω, ‖(arr.row n).θ i ω - θ_star‖ ^ 2 ∂(arr.row n).P < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : ℕ,
      ((arr.row n).P).real {ω | ε ≤ ‖(arr.row n).θ i ω - θ_star‖} < ε) := by
  obtain ⟨B, C, hB_nn, hC_nn, hBC⟩ := hZ4
  have hθ_int2 (n i : ℕ) :
      Integrable (fun ω ↦ ‖(arr.row n).θ i ω - θ_star‖ ^ 2) (arr.row n).P := by
    have h4 := (z4_mv_fourth_moment_bdd_of_step_le hEx (arr.row n) hB_nn hC_nn zero_le_one hBC
      fun k ↦ by
        rw [arr.row_n_eq_zero, arr.row_step_eq]
        have hge : (1 : ℝ) ≤ ((n + (0 + 1 + k) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ n + (0 + 1 + k))
        exact inv_le_one_of_one_le₀ hge).1 i |>.1
    rw [arr.row_n_eq_zero, Nat.zero_add] at h4
    have hm : Measurable (fun ω ↦ ‖(arr.row n).θ i ω - θ_star‖ ^ 2) :=
      ((((arr.row n).stronglyMeasurable_θ i).mono ((arr.row n).ℱ.le i)).measurable.sub
        measurable_const).norm.pow_const 2
    refine Integrable.mono' ((h4.const_mul 2).add (integrable_const (2 + 2 * ‖θ_star‖ ^ 2)))
      hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖(arr.row n).θ i ω - θ_star‖ ≤ ‖(arr.row n).θ i ω‖ + ‖θ_star‖ :=
      norm_sub_le _ _
    have hsq0 : ‖(arr.row n).θ i ω - θ_star‖ ^ 2 ≤ (‖(arr.row n).θ i ω‖ + ‖θ_star‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq1 : ‖(arr.row n).θ i ω - θ_star‖ ^ 2 ≤
        2 * ‖(arr.row n).θ i ω‖ ^ 2 + 2 * ‖θ_star‖ ^ 2 := by
      nlinarith [sq_nonneg (‖(arr.row n).θ i ω‖ - ‖θ_star‖)]
    have hsq2 : ‖(arr.row n).θ i ω‖ ^ 2 ≤ 1 + ‖(arr.row n).θ i ω‖ ^ 4 := by
      nlinarith [sq_nonneg (‖(arr.row n).θ i ω‖ ^ 2 - 1)]
    linarith
  have hcoord_meas (n i : ℕ) (r : Fin p) :
      Measurable (fun ω ↦ ((arr.row n).θ i ω - θ_star).ofLp r) := by
    have hθ_m : Measurable ((arr.row n).θ i) :=
      (((arr.row n).stronglyMeasurable_θ i).mono ((arr.row n).ℱ.le i)).measurable
    exact (continuous_apply r).measurable.comp
      ((WithLp.measurable_ofLp 2 (Fin p → ℝ)).comp (hθ_m.sub measurable_const))
  have hcoord (r : Fin p) :
      Tendsto (fun n : ℕ ↦
        infiniteRowUncondVar
          (fun m j ω ↦ ⟪WithLp.toLp 2 (Pi.single r (1 : ℝ)), (arr.row m).diffSeq (j + 1) ω⟫)
          (fun m ↦ (arr.row m).P) n) atTop (𝓝 0) :=
    lem_sn_zero_tendsto_mv hEx ⟨B, C, hB_nn, hC_nn, hBC⟩ arr hconv _
  have hcoord_L2 (r : Fin p) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : ℕ,
        ∫ ω, ((arr.row n).θ i ω - θ_star).ofLp r ^ 2 ∂(arr.row n).P < ε := by
    intro ε hε
    let e : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single r (1 : ℝ))
    have hmds := arr.row_proj_isTailSumMartingaleDiffSeq hEx ⟨B, C, hB_nn, hC_nn, hBC⟩ e
    have hinit_r : Tendsto (fun n ↦ ((arr.row n).θ_init - θ_star).ofLp r ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (arr.θ_init n - θ_star).ofLp r) atTop (𝓝 0) := by
        have hc := ((continuous_apply r).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ))).continuousAt.tendsto.comp
          (hconv.sub (tendsto_const_nhds (x := θ_star)))
        have hc0 :
            Tendsto (((fun p ↦ p r) ∘ ofLp) ∘ fun x ↦ arr.θ_init x - θ_star) atTop (𝓝 0) := by
          simpa only [sub_self, Function.comp_apply, PiLp.zero_apply] using hc
        exact hc0.congr fun _ ↦ rfl
      simpa [arr.row_init_eq] using h1.pow 2
    have hlim_sum :
        Tendsto (fun n : ℕ ↦
          2 * infiniteRowUncondVar (fun m j ω ↦ ⟪e, (arr.row m).diffSeq (j + 1) ω⟫)
            (fun m ↦ (arr.row m).P) n +
          2 * ((arr.row n).θ_init - θ_star).ofLp r ^ 2) atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ ↦
        2 * infiniteRowUncondVar
          (fun m j ω ↦ ⟪WithLp.toLp 2 (Pi.single r (1 : ℝ)), (arr.row m).diffSeq (j + 1) ω⟫)
          (fun m ↦ (arr.row m).P) n +
        2 * ((arr.row n).θ_init - θ_star).ofLp r ^ 2) atTop (𝓝 0)
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul (hcoord r)).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hinit_r)
    filter_upwards [hlim_sum.eventually (gt_mem_nhds hε)] with n hn i
    let X : ℕ → arr.Ω n → ℝ := fun j ω ↦ ⟪e, (arr.row n).diffSeq (j + 1) ω⟫
    let S : ℕ → arr.Ω n → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, X j ω
    have hX_eq_p (j : ℕ) : X j = (arr.row n).projDiffSeq e j := by
      ext ω
      have hidx : (arr.row n).n + 1 + j = j + 1 := by rw [arr.row_n_eq_zero]; omega
      dsimp only [X]
      rw [MultivariateResamplingProcess.projDiffSeq_def, hidx]
    have hSm_mem2 (m : ℕ) : MemLp (S m) 2 (arr.row n).P := by
      induction m with
      | zero => simp [S]
      | succ m' ihm' =>
        have hst : S (m' + 1) = fun ω ↦ S m' ω + X m' ω := by
          ext ω; simp [S, Finset.sum_range_succ]
        rw [hst, hX_eq_p m']
        exact ihm'.add ((isTailSumMartingaleDiffSeq_iff.mp (hmds n)).1 m' |>.2.1)
    have hS_orth (m : ℕ) :
        ∫ ω, S m ω ^ 2 ∂(arr.row n).P = ∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂(arr.row n).P := by
      induction m with
      | zero => simp [S]
      | succ m ih =>
        have hstep : S (m + 1) = fun ω ↦ S m ω + X m ω := by
          ext ω; simp [S, Finset.sum_range_succ]
        have hXm_mem2 : MemLp (X m) 2 (arr.row n).P := by
          rw [hX_eq_p m]; exact (isTailSumMartingaleDiffSeq_iff.mp (hmds n)).1 m |>.2.1
        have hcross_int : Integrable (fun ω ↦ 2 * S m ω * X m ω) (arr.row n).P := by
          refine Integrable.mono' ((hSm_mem2 m).integrable_sq.add hXm_mem2.integrable_sq)
            (((hSm_mem2 m).aestronglyMeasurable.const_mul 2).mul hXm_mem2.aestronglyMeasurable)
            (.of_forall fun ω ↦ ?_)
          change |2 * S m ω * X m ω| ≤ S m ω ^ 2 + X m ω ^ 2
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          nlinarith [sq_nonneg (|S m ω| - |X m ω|), sq_abs (S m ω), sq_abs (X m ω)]
        have hcross_zero : ∫ ω, 2 * S m ω * X m ω ∂(arr.row n).P = 0 := by
          have hSm_sm : StronglyMeasurable[(arr.row n).ℱ m] (fun ω ↦ 2 * S m ω) := by
            have hsum_sm : StronglyMeasurable[(arr.row n).ℱ m]
                (fun ω ↦ ∑ j ∈ Finset.range m, X j ω) := by
              refine Finset.stronglyMeasurable_fun_sum (Finset.range m) fun j hj ↦ ?_
              have h1 := ((isTailSumMartingaleDiffSeq_iff.mp (hmds n)).1 j).1
              rw [tailShiftFiltration_apply, arr.row_n_eq_zero, Nat.zero_add, ← hX_eq_p j] at h1
              exact h1.mono ((arr.row n).ℱ.mono (Finset.mem_range.mp hj))
            exact stronglyMeasurable_const.mul hsum_sm
          have hpull := condExp_mul_of_stronglyMeasurable_left hSm_sm hcross_int
            (hXm_mem2.integrable one_le_two)
          have hce := ((isTailSumMartingaleDiffSeq_iff.mp (hmds n)).1 m).2.2.2
          rw [tailShiftFiltration_apply, arr.row_n_eq_zero, Nat.zero_add, ← hX_eq_p m] at hce
          rw [← integral_condExp ((arr.row n).ℱ.le m)]
          have hae0 : (arr.row n).P[fun ω ↦ 2 * S m ω * X m ω | (arr.row n).ℱ m] =ᵐ[
              (arr.row n).P] 0 := by
            filter_upwards [hpull, hce] with ω h1 h2
            change (arr.row n).P[(fun ω ↦ 2 * S m ω) * X m | (arr.row n).ℱ m] ω = 0
            simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
            rw [h1, h2, mul_zero]
          rw [integral_congr_ae hae0]; simp
        have hexp2 : (fun ω ↦ S (m + 1) ω ^ 2) =
            fun ω ↦ (S m ω ^ 2 + 2 * S m ω * X m ω) + X m ω ^ 2 := by
          ext ω; simp [hstep]; ring
        have hint12 : Integrable (fun ω ↦ S m ω ^ 2 + 2 * S m ω * X m ω) (arr.row n).P :=
          (hSm_mem2 m).integrable_sq.add hcross_int
        rw [hexp2, integral_add hint12 hXm_mem2.integrable_sq,
          integral_add (hSm_mem2 m).integrable_sq hcross_int, hcross_zero, add_zero, ih,
          Finset.sum_range_succ]
    have hS_le : ∫ ω, S i ω ^ 2 ∂(arr.row n).P ≤
        infiniteRowUncondVar (fun m j ω ↦ ⟪e, (arr.row m).diffSeq (j + 1) ω⟫)
          (fun m ↦ (arr.row m).P) n := by
      rw [hS_orth i, infiniteRowUncondVar_def]
      exact Summable.sum_le_tsum (Finset.range i) (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ((isInfiniteMartingaleDiffArray_iff.mp
          (arr.row_proj_infiniteMartingaleDiffArray hEx ⟨B, C, hB_nn, hC_nn, hBC⟩ e)).2 n)
    have hSi_int : Integrable (fun ω ↦ S i ω ^ 2) (arr.row n).P := (hSm_mem2 i).integrable_sq
    have hpt_le (ω : arr.Ω n) :
        ((arr.row n).θ i ω - θ_star).ofLp r ^ 2 ≤
          2 * S i ω ^ 2 + 2 * ((arr.row n).θ_init - θ_star).ofLp r ^ 2 := by
      have hdiff : ((arr.row n).θ i ω - θ_star).ofLp r =
          S i ω + ((arr.row n).θ_init - θ_star).ofLp r := by
        have h1 := arr.row_theta_eq_init_add_sum n i ω
        rw [h1, arr.row_init_eq]
        have hSi_eq : S i ω = ∑ j ∈ Finset.range i, ((arr.row n).diffSeq (j + 1) ω).ofLp r := by
          dsimp only [S, X]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [e, EuclideanSpace.inner_single_left]
        rw [hSi_eq]
        have hsum_ap : (∑ j ∈ Finset.range i, (arr.row n).diffSeq (j + 1) ω).ofLp r =
            ∑ j ∈ Finset.range i, ((arr.row n).diffSeq (j + 1) ω).ofLp r := by
          induction i with
          | zero => simp
          | succ m ihm => simp [Finset.sum_range_succ]
        simp only [PiLp.sub_apply, PiLp.add_apply, hsum_ap]
        ring
      rw [hdiff]
      nlinarith [sq_nonneg (S i ω - ((arr.row n).θ_init - θ_star).ofLp r)]
    have htot_int : Integrable (fun ω ↦ ((arr.row n).θ i ω - θ_star).ofLp r ^ 2)
        (arr.row n).P := by
      refine Integrable.mono'
        ((hSi_int.const_mul 2).add
          (integrable_const (2 * ((arr.row n).θ_init - θ_star).ofLp r ^ 2)))
        ((hcoord_meas n i r).pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt_le ω
    calc ∫ ω, ((arr.row n).θ i ω - θ_star).ofLp r ^ 2 ∂(arr.row n).P
        ≤ ∫ ω, (2 * S i ω ^ 2 + 2 * ((arr.row n).θ_init - θ_star).ofLp r ^ 2) ∂(arr.row n).P :=
          integral_mono htot_int ((hSi_int.const_mul 2).add (integrable_const _)) hpt_le
      _ = 2 * ∫ ω, S i ω ^ 2 ∂(arr.row n).P + 2 * ((arr.row n).θ_init - θ_star).ofLp r ^ 2 := by
          rw [integral_add (hSi_int.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ 2 * infiniteRowUncondVar (fun m j ω ↦ ⟪e, (arr.row m).diffSeq (j + 1) ω⟫)
            (fun m ↦ (arr.row m).P) n + 2 * ((arr.row n).θ_init - θ_star).ofLp r ^ 2 := by
          linarith
      _ < ε := hn
  have hL2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : ℕ,
      ∫ ω, ‖(arr.row n).θ i ω - θ_star‖ ^ 2 ∂(arr.row n).P < ε := by
    intro ε hε
    have hall : ∀ᶠ n in atTop, ∀ r : Fin p, ∀ i : ℕ,
        ∫ ω, ((arr.row n).θ i ω - θ_star).ofLp r ^ 2 ∂(arr.row n).P < ε / (p + 1 : ℝ) :=
      eventually_all.mpr fun r ↦ hcoord_L2 r (ε / (p + 1 : ℝ)) (by positivity)
    filter_upwards [hall] with n hn i
    have hnorm_eq (ω : arr.Ω n) :
        ‖(arr.row n).θ i ω - θ_star‖ ^ 2 =
          ∑ r : Fin p, ((arr.row n).θ i ω - θ_star).ofLp r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ Real.norm_eq_abs _ ▸ sq_abs _
    have hint_r (r : Fin p) :
        Integrable (fun ω ↦ ((arr.row n).θ i ω - θ_star).ofLp r ^ 2) (arr.row n).P := by
      refine Integrable.mono' (hθ_int2 n i)
        ((hcoord_meas n i r).pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hnorm_eq ω]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ r)
    simp_rw [hnorm_eq]
    rw [integral_finset_sum_bvm Finset.univ fun r _ ↦ hint_r r]
    calc ∑ r : Fin p, ∫ ω, ((arr.row n).θ i ω - θ_star).ofLp r ^ 2 ∂(arr.row n).P
        ≤ ∑ _r : Fin p, (ε / (p + 1 : ℝ)) :=
          Finset.sum_le_sum fun r _ ↦ (hn r i).le
      _ = (p : ℝ) * (ε / (p + 1 : ℝ)) := by simp
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  refine ⟨hL2, fun ε hε ↦ ?_⟩
  filter_upwards [hL2 (ε ^ 3) (by positivity)] with n hn i
  have hsub : {ω | ε ≤ ‖(arr.row n).θ i ω - θ_star‖} ⊆
      {ω | ε ^ 2 ≤ ‖(arr.row n).θ i ω - θ_star‖ ^ 2} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    exact pow_le_pow_left₀ hε.le hω 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (hθ_int2 n i)
    (ε ^ 2)
  have hmono : ((arr.row n).P {ω | ε ≤ ‖(arr.row n).θ i ω - θ_star‖}).toReal ≤
      ((arr.row n).P {ω | ε ^ 2 ≤ ‖(arr.row n).θ i ω - θ_star‖ ^ 2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  calc ((arr.row n).P).real {ω | ε ≤ ‖(arr.row n).θ i ω - θ_star‖}
      = ((arr.row n).P {ω | ε ≤ ‖(arr.row n).θ i ω - θ_star‖}).toReal := rfl
    _ ≤ ((arr.row n).P {ω | ε ^ 2 ≤ ‖(arr.row n).θ i ω - θ_star‖ ^ 2}).toReal := hmono
    _ ≤ (ε ^ 2)⁻¹ * ∫ ω, ‖(arr.row n).θ i ω - θ_star‖ ^ 2 ∂(arr.row n).P := by
        rw [inv_mul_eq_div, le_div_iff₀' hε2]; exact hmarkov
    _ < (ε ^ 2)⁻¹ * ε ^ 3 := mul_lt_mul_of_pos_left (hn i) (inv_pos.mpr hε2)
    _ = ε := by field_simp [hε.ne']

end MultivariateBvMUniformMoments

/-! ### 3. Cramér–Wold Device Across Varying Row Probability Spaces -/

section CramerWoldVarying

/-- Cramér–Wold theorem for `multivariateGaussian 0 S` across varying row probability spaces
`(Ω_n, P_n)`: if `⟪W_n, u⟫ → N(0, u^T S u)` in distribution for every `u ∈ ℝ^p`, then
`W_n → N_p(0, S)` in distribution. -/
theorem cramer_wold_multivariateGaussian_varying {p : ℕ}
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : ∀ n, Ω n → EuclideanSpace ℝ (Fin p)} (hW_meas : ∀ n, Measurable (W n))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS_psd : S.PosSemidef)
    (hcw : ∀ u : EuclideanSpace ℝ (Fin p),
      TendstoInDistribution (fun n ω ↦ ⟪W n ω, u⟫) atTop (id : ℝ → ℝ) P
        (gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp)
          (hS_psd.dotProduct_mulVec_nonneg u.ofLp)))) :
    TendstoInDistribution W atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) P
      (multivariateGaussian 0 S) := by
  let Ω_prod := ∀ n, Ω n
  let P_prod : Measure Ω_prod := Measure.infinitePi P
  let W_prod : ℕ → Ω_prod → EuclideanSpace ℝ (Fin p) := fun n ω ↦ W n (ω n)
  have hW_prod_meas (n : ℕ) : Measurable (W_prod n) :=
    (hW_meas n).comp (measurable_pi_apply n)
  have hmap_eq (n : ℕ) : P_prod.map (W_prod n) = (P n).map (W n) := by
    have heval : P_prod.map (Function.eval n) = P n := Measure.infinitePi_map_eval (μ := P) n
    rw [← heval, Measure.map_map (hW_meas n) (measurable_pi_apply n)]
    rfl
  have hst : TendstoStablyKernel W_prod atTop (fun _ ↦ multivariateGaussian 0 S) ⊥ P_prod := by
    refine (tendstoStablyKernel_multivariateGaussian_iff
      (m := fun _ ↦ (0 : EuclideanSpace ℝ (Fin p))) (S := fun _ ↦ S)
      measurable_const measurable_const (fun _ ↦ hS_psd)).mpr
      ⟨bot_le, fun n ↦ (hW_prod_meas n).aemeasurable, fun u ↦ ?_⟩
    rw [tendstoStablyKernel_iff_forall_cond]
    refine ⟨bot_le, fun n ↦
        ((continuous_id.inner continuous_const).measurable.comp (hW_prod_meas n)).aemeasurable,
      fun _ ↦ inferInstance, fun _ _ ↦ measurable_const, fun F hF hPF ↦ ?_⟩
    rcases MeasurableSpace.measurableSet_bot_iff.mp hF with rfl | rfl
    · simp at hPF
    · simp only [cond_univ]
      have hcu := hcw u
      let f : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦ ⟪x, u⟫
      have hf : Measurable f := (continuous_id.inner continuous_const).measurable
      have hmap_u (n : ℕ) : P_prod.map (f ∘ W_prod n) = (P n).map (f ∘ W n) := by
        rw [← Measure.map_map hf (hW_prod_meas n), hmap_eq n, Measure.map_map hf (hW_meas n)]
      have hfn : (fun n ↦ (P_prod.map (fun ω ↦ ⟪W_prod n ω, u⟫)).toProbabilityMeasure) =
          fun n ↦ (⟨(P n).map (fun ω_n ↦ ⟪W n ω_n, u⟫), inferInstance⟩ : ProbabilityMeasure ℝ) :=
        funext fun n ↦ ProbabilityMeasure.toMeasure_injective (by
          simp only [Measure.coe_toProbabilityMeasure]
          exact hmap_u n)
      have _ : IsProbabilityMeasure
          ((fun _ : Ω_prod ↦ gaussianReal ⟪0, u⟫
            (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp)
              (hS_psd.dotProduct_mulVec_nonneg u.ofLp))) ∘ₘ P_prod) :=
        isProbabilityMeasure_bind measurable_const.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
      have hlim :
          ((fun _ : Ω_prod ↦ gaussianReal ⟪0, u⟫
            (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp)
              (hS_psd.dotProduct_mulVec_nonneg u.ofLp))) ∘ₘ P_prod).toProbabilityMeasure =
          (⟨(gaussianReal 0 (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp)
            (hS_psd.dotProduct_mulVec_nonneg u.ofLp))).map id,
            inferInstance⟩ : ProbabilityMeasure ℝ) :=
        ProbabilityMeasure.toMeasure_injective (by simp [Measure.bind_const])
      rw [hfn, hlim]
      exact hcu.tendsto
  obtain ⟨_, ht⟩ := hst.tendsto_probabilityMeasure
  have hbind : P_prod.bind (fun _ : Ω_prod ↦ multivariateGaussian 0 S) =
      multivariateGaussian 0 S := by simp [Measure.bind_const]
  refine ⟨fun n ↦ (hW_meas n).aemeasurable, aemeasurable_id, ?_⟩
  have hfn : (fun n ↦ (⟨(P n).map (W n), inferInstance⟩ : ProbabilityMeasure _)) =
      fun n ↦ (P_prod.map (W_prod n)).toProbabilityMeasure :=
    funext fun n ↦ ProbabilityMeasure.toMeasure_injective (by simp [hmap_eq n])
  have hlim : (⟨(multivariateGaussian 0 S).map id, inferInstance⟩ : ProbabilityMeasure _) =
      (P_prod.bind (fun _ : Ω_prod ↦ multivariateGaussian 0 S)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (by simp [hbind])
  rw [hfn, hlim]
  exact ht

end CramerWoldVarying

end Papers.arxiv_2410_17692
