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

public import Papers.arxiv_2410_17692.PredictiveCLT

/-!
# Frequentist Posterior Contraction & Moment Bounds (`Section 4.2` & `Appendix C.1–C.2`)

This module formalizes the moment bounds and frequentist posterior consistency results of
Section 4.2 and Appendix C.1–C.2 of Edwin Fong and Andrew Yiu, *"Asymptotics for parametric
martingale posteriors"* (`arXiv:2410.17692`):

* **Proposition C.1 (`prop_Z4_bvm`, `\ref{app:prop:Z4_bvm}`)**: proves uniform fourth-moment
  boundedness `sup_{n, i} E[Z_{n, i}^4] < ∞` and uniform integrability of `(Z_{n, i}^2)` across
  a double-indexed predictive resampling array (`DoubleIndexedResamplingArray`) initialized at a
  convergent sequence `θ_n → θ^*`.
* **Lemma C.1 (`lem_sn_UI`, `\ref{app:lem:sn_UI}`)**: proves uniform integrability of
  `(ℐ(θ_{n, i})⁻¹)_{n, i}` and variance shrinkage `s_n^2 → 0` as `n → ∞`.
* **Lemma C.2 (`lem_L2_bvm`, `\ref{app:lem:L2}`)**: proves `L²` posterior contraction
  `E[(θ_{n, ∞} - θ^*)^2] → 0` and `sup_i E[(θ_{n, i} - θ^*)^2] → 0`.
* **Proposition 2 (`prop_posterior_consistency`, `prop_posterior_consistency_as`, Section 4.2)**:
  proves deterministic and almost-sure frequentist posterior consistency via Markov's inequality.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_17692

/-! ### 1. Row-Level Helpers for `DoubleIndexedResamplingArray` -/

section ArrayHelpers

private lemma integrable_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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

private lemma integral_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_integral_le_integral_sq' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) P)
    (hf1 : Integrable f P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  let m : ℝ := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * m * f ω + m ^ 2 := by
    ext ω; ring
  have hint1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P :=
    hf2.sub (hf1.const_mul (2 * m))
  rw [hexp, integral_add hint1 (integrable_const (m ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hnonneg
  dsimp only [m] at hnonneg
  linarith

lemma DoubleIndexedResamplingArray.row_tailStepSqSum_eq {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (arr : DoubleIndexedResamplingArray M) (n : ℕ) :
    tailStepSqSum (arr.row n).α 0 = tailInvSqSum n := by
  rw [tailStepSqSum_def, tailInvSqSum_def]
  refine tsum_congr fun j ↦ ?_
  rw [arr.row_step_eq n (0 + 1 + j)]
  have hidx : n + (0 + 1 + j) = n + 1 + j := by omega
  simp [hidx]

lemma DoubleIndexedResamplingArray.row_tailStepSqSum_le_zero {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (arr : DoubleIndexedResamplingArray M) (n : ℕ) :
    tailStepSqSum (arr.row n).α (arr.row n).n ≤ tailInvSqSum 0 := by
  rw [arr.row_n_eq_zero, arr.row_tailStepSqSum_eq, tailInvSqSum_def, tailInvSqSum_def]
  refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_tailInvSqSum n) (summable_tailInvSqSum 0)
  have hge : ((0 + 1 + j : ℕ) : ℝ) ≤ ((n + 1 + j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 + 1 + j ≤ n + 1 + j)
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 2

lemma DoubleIndexedResamplingArray.row_isTailSumMartingaleDiffSeq {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    (hZ4 : SatisfiesFourthMomentPolyBound M) (arr : DoubleIndexedResamplingArray M) (n : ℕ) :
    IsTailSumMartingaleDiffSeq (fun j ω ↦ (arr.row n).diffSeq (j + 1) ω)
      (arr.row n).ℱ (arr.row n).P := by
  have hui := prop_Z4_satisfiesUI hEx hZ4 (arr.row n)
  have hmds := lem_L2_tailSumMartingaleDiffSeq hEx hui
  rw [isTailSumMartingaleDiffSeq_iff] at hmds ⊢
  refine ⟨fun j ↦ ?_, ?_⟩
  · obtain ⟨hsm, hmem, hint, hce⟩ := hmds.1 j
    have hidx : (arr.row n).n + 1 + j = j + 1 := by rw [arr.row_n_eq_zero]; omega
    have hf1 : (tailShiftFiltration (arr.row n).ℱ (arr.row n).n) (j + 1) =
        (arr.row n).ℱ (j + 1) := by
      simp [tailShiftFiltration_apply, arr.row_n_eq_zero]
    have hf0 : (tailShiftFiltration (arr.row n).ℱ (arr.row n).n) j =
        (arr.row n).ℱ j := by
      simp [tailShiftFiltration_apply, arr.row_n_eq_zero]
    rw [hidx, hf1] at hsm
    rw [hidx] at hmem hint hce
    rw [hf0] at hce
    exact ⟨hsm, hmem, hint, hce⟩
  · convert hmds.2 using 2 with j
    have hidx : (arr.row n).n + 1 + j = j + 1 := by rw [arr.row_n_eq_zero]; omega
    simp [hidx]

lemma DoubleIndexedResamplingArray.row_infiniteMartingaleDiffArray {𝒴 : Type*}
    [MeasurableSpace 𝒴] {M : UnivariateParametricModel 𝒴}
    (hEx : SatisfiesExistenceAssumption M) (hZ4 : SatisfiesFourthMomentPolyBound M)
    (arr : DoubleIndexedResamplingArray M) :
    IsInfiniteMartingaleDiffArray (fun n j ω ↦ (arr.row n).diffSeq (j + 1) ω)
      (fun n ↦ (arr.row n).ℱ) (fun n ↦ (arr.row n).P) := by
  rw [isInfiniteMartingaleDiffArray_iff]
  refine ⟨fun n j ↦ ?_, fun n ↦ ?_⟩
  · exact (isTailSumMartingaleDiffSeq_iff.mp
      (arr.row_isTailSumMartingaleDiffSeq hEx hZ4 n)).1 j
  · exact (isTailSumMartingaleDiffSeq_iff.mp
      (arr.row_isTailSumMartingaleDiffSeq hEx hZ4 n)).2

lemma DoubleIndexedResamplingArray.row_theta_eq_init_add_sum {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (arr : DoubleIndexedResamplingArray M) (n m : ℕ)
    (ω : arr.Ω n) :
    (arr.row n).θ m ω = arr.θ_init n + ∑ j ∈ Finset.range m, (arr.row n).diffSeq (j + 1) ω := by
  have h := (arr.row n).theta_add_eq_init_add_sum m ω
  rw [arr.row_n_eq_zero, arr.row_init_eq] at h
  simpa [zero_add, add_comm] using h.symm

lemma DoubleIndexedResamplingArray.row_thetaLimit_sub_init_eq {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (arr : DoubleIndexedResamplingArray M) (n : ℕ)
    (ω : arr.Ω n) :
    (arr.row n).thetaLimit ω - arr.θ_init n =
      (arr.row n).ℱ.limitProcess
        (fun m ω' ↦ ∑ j ∈ Finset.range m, (arr.row n).diffSeq (j + 1) ω')
        (arr.row n).P ω -
        (fun m ω' ↦ ∑ j ∈ Finset.range m, (arr.row n).diffSeq (j + 1) ω') 0 ω := by
  have hn0 : (arr.row n).n = 0 := arr.row_n_eq_zero n
  have hℱ0 : tailShiftFiltration (arr.row n).ℱ (arr.row n).n = (arr.row n).ℱ := by
    ext j s
    rw [tailShiftFiltration_apply, hn0, Nat.zero_add]
  have hS0 : (fun m ω' ↦ ∑ j ∈ Finset.range m, (arr.row n).diffSeq ((arr.row n).n + 1 + j) ω') =
      fun m ω' ↦ ∑ j ∈ Finset.range m, (arr.row n).diffSeq (j + 1) ω' := by
    ext m ω'
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hn0, Nat.zero_add, Nat.add_comm]
  rw [PredictiveResamplingProcess.thetaLimit_def, arr.row_init_eq, add_sub_cancel_left, hℱ0, hS0]
  simp

private lemma row_thetaLimit_sub_init_memLp {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    (hZ4 : SatisfiesFourthMomentPolyBound M) (arr : DoubleIndexedResamplingArray M) (n : ℕ) :
    MemLp (fun ω ↦ (arr.row n).thetaLimit ω - arr.θ_init n) 2 (arr.row n).P := by
  have hmds := arr.row_isTailSumMartingaleDiffSeq hEx hZ4 n
  let X0 : ℕ → arr.Ω n → ℝ := fun j ω ↦ (arr.row n).diffSeq (j + 1) ω
  let S0 : ℕ → arr.Ω n → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, X0 j ω
  have hℱ0 : tailShiftFiltration (arr.row n).ℱ 0 = (arr.row n).ℱ := by
    ext j s; rw [tailShiftFiltration_apply, Nat.zero_add]
  have hM : Martingale S0 (arr.row n).ℱ (arr.row n).P := by
    simpa only [hℱ0, Nat.zero_add] using hmds.infiniteArray.martingale_partialSum 0
  let C : ℝ≥0 := ⟨Real.sqrt (infiniteRowUncondVar
      (fun N' j ω ↦ (arr.row n).diffSeq (N' + j + 1) ω)
      (fun _ ↦ (arr.row n).P) 0), Real.sqrt_nonneg _⟩
  have hbdd : ∀ m, eLpNorm (S0 m) 2 (arr.row n).P ≤ C := fun m ↦ by
    have h0 := hmds.infiniteArray.eLpNorm_partialSum_le 0 m
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)] at h0
    simp only [Nat.zero_add] at h0
    exact h0
  have hlim_mem : MemLp ((arr.row n).ℱ.limitProcess S0 (arr.row n).P) 2 (arr.row n).P :=
    hM.memLp_limitProcess_of_eLpNorm_bdd hbdd
  have heq : (fun ω ↦ (arr.row n).thetaLimit ω - arr.θ_init n) =
      fun ω ↦ (arr.row n).ℱ.limitProcess S0 (arr.row n).P ω - S0 0 ω := by
    ext ω; exact arr.row_thetaLimit_sub_init_eq n ω
  rw [heq]
  exact hlim_mem.sub
    (memLp_finset_sum' _ fun j _ ↦ (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.1)

lemma DoubleIndexedResamplingArray.row_thetaLimit_moments {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    (hZ4 : SatisfiesFourthMomentPolyBound M) (arr : DoubleIndexedResamplingArray M) (n : ℕ) :
    Integrable (fun ω ↦ (arr.row n).thetaLimit ω - arr.θ_init n) (arr.row n).P ∧
    (∫ ω, ((arr.row n).thetaLimit ω - arr.θ_init n) ∂(arr.row n).P = 0) ∧
    (∫ ω, ((arr.row n).thetaLimit ω - arr.θ_init n) ^ 2 ∂(arr.row n).P =
      (arr.row n).predUncondVar 0) := by
  have hmds := arr.row_isTailSumMartingaleDiffSeq hEx hZ4 n
  have ht := hmds.tendsto_tail_limitProcess 0
  let X : ℕ → arr.Ω n → ℝ := fun j ω ↦ (arr.row n).diffSeq (j + 1) ω
  let S : ℕ → arr.Ω n → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, X j ω
  let g : arr.Ω n → ℝ := fun ω ↦ (arr.row n).thetaLimit ω - arr.θ_init n
  have hg_eq : g = fun ω ↦ (arr.row n).ℱ.limitProcess S (arr.row n).P ω - S 0 ω := by
    ext ω; exact arr.row_thetaLimit_sub_init_eq n ω
  have hS_int (m : ℕ) : Integrable (S m) (arr.row n).P :=
    integrable_finset_sum' _ fun j _ ↦ (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.2.1
  have hS_mem2 (m : ℕ) : MemLp (S m) 2 (arr.row n).P :=
    memLp_finset_sum' _ fun j _ ↦ (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.1
  have hS_mean (m : ℕ) : ∫ ω, S m ω ∂(arr.row n).P = 0 := by
    dsimp only [S]
    rw [integral_finset_sum' _ fun j _ ↦ (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.2.1]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hce := (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.2.2
    rw [← integral_condExp ((arr.row n).ℱ.le j), integral_congr_ae hce]
    simp
  have hg_mem2 : MemLp g 2 (arr.row n).P := row_thetaLimit_sub_init_memLp hEx hZ4 arr n
  have hg_int : Integrable g (arr.row n).P := hg_mem2.integrable one_le_two
  have hg_mean : ∫ ω, g ω ∂(arr.row n).P = 0 := by
    have hL2 : Tendsto (fun m ↦ eLpNorm (S m - g) 2 (arr.row n).P) atTop (𝓝 0) := by
      rw [hg_eq]; simpa [S, X] using ht.2.1
    have hL2_real : Tendsto (fun m ↦ (eLpNorm (S m - g) 2 (arr.row n).P).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL2
    have hL1 : Tendsto (fun m ↦ ∫ ω, |S m ω - g ω| ∂(arr.row n).P) atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hL2_real
      have h1 : eLpNorm (S m - g) 1 (arr.row n).P ≤ eLpNorm (S m - g) 2 (arr.row n).P :=
        eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      have h1' := ENNReal.toReal_mono ((hS_mem2 m).sub hg_mem2).eLpNorm_ne_top h1
      rw [eLpNorm_one_eq_lintegral_eNorm,
        ← ofReal_integral_norm_eq_lintegral_eNorm ((hS_int m).sub hg_int),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h1'
      · exact h1'
      · exact ((hS_int m).sub hg_int).aestronglyMeasurable
    have hdiff_lim : Tendsto (fun m ↦ |∫ ω, S m ω ∂(arr.row n).P - ∫ ω, g ω ∂(arr.row n).P|)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hL1
      rw [← integral_sub (hS_int m) hg_int]
      change |∫ ω, (S m - g) ω ∂(arr.row n).P| ≤ ∫ ω, |(S m - g) ω| ∂(arr.row n).P
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (S m - g)
    simp_rw [hS_mean, zero_sub, abs_neg] at hdiff_lim
    have hconst : Tendsto (fun _ : ℕ ↦ |∫ ω, g ω ∂(arr.row n).P|) atTop
        (𝓝 |∫ ω, g ω ∂(arr.row n).P|) := tendsto_const_nhds
    exact abs_eq_zero.mp (tendsto_nhds_unique hconst hdiff_lim)
  have hg_sq : ∫ ω, g ω ^ 2 ∂(arr.row n).P = (arr.row n).predUncondVar 0 := by
    have h0 : (arr.row n).predUncondVar 0 = (arr.row n).predUncondVar ((arr.row n).n + 0) := by
      rw [arr.row_n_eq_zero, Nat.zero_add]
    rw [hg_eq, h0, ← (arr.row n).tailUncondVar_diffSeq hEx 0]
    have hidx : (arr.row n).n = 0 := arr.row_n_eq_zero n
    have hfn : (fun j ω ↦ (arr.row n).diffSeq ((arr.row n).n + 1 + j) ω) = X := by
      ext j ω; dsimp only [X]; rw [hidx, Nat.zero_add, Nat.add_comm]
    rw [hfn]
    exact ht.2.2
  exact ⟨hg_int, hg_mean, hg_sq⟩

end ArrayHelpers

/-! ### 2. Proposition C.1 (`\ref{app:prop:Z4_bvm}`), Lemma C.1 (`\ref{app:lem:sn_UI}`),
    Lemma C.2 (`\ref{app:lem:L2}`), and Proposition 2 (Posterior Consistency) -/

section BvMMomentsAndConsistency

/-- **Proposition C.1 (`\ref{app:prop:Z4_bvm}`)**: under Assumption 1 (`\ref{as:existence}`) and
the fourth-moment polynomial growth bound `E_θ[Z(θ, Y)^4] ≤ B + C θ^4`, if `θ_n → θ^*` is a
convergent deterministic initial sequence, then `sup_{n, i} E[Z_{n, i}^4] < ∞` and the
double-indexed family `(Z_{n, i}^2)_{(n, i) : ℕ × ℕ}` is uniformly integrable. -/
theorem prop_Z4_bvm {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    (hZ4 : SatisfiesFourthMomentPolyBound M) (arr : DoubleIndexedResamplingArray M)
    {θ_star : ℝ} (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    (∃ M₄ : ℝ, 0 ≤ M₄ ∧ ∀ n i : ℕ,
      Integrable (fun ω ↦ (arr.row n).naturalGradSeq (i + 1) ω ^ 4) (arr.row n).P ∧
      ∫ ω, (arr.row n).naturalGradSeq (i + 1) ω ^ 4 ∂(arr.row n).P ≤ M₄) ∧
    IsUnifIntegrable (fun p : ℕ × ℕ ↦ (arr.row p.1).naturalGradSeq (p.2 + 1) ^ 2)
      (fun p : ℕ × ℕ ↦ (arr.row p.1).P) := by
  obtain ⟨B, C, hB_nn, hC_nn, hBC⟩ := hZ4
  have hθ4_lim : Tendsto (fun n ↦ arr.θ_init n ^ 4) atTop (𝓝 (θ_star ^ 4)) :=
    hconv.pow 4
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hθ4_lim.eventually (gt_mem_nhds (lt_add_one _)))
  let B_θ : ℝ := Finset.sup' (Finset.range (N₀ + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun n ↦ arr.θ_init n ^ 4) ⊔ (θ_star ^ 4 + 1)
  have hθ_bdd : ∀ n : ℕ, arr.θ_init n ^ 4 ≤ B_θ := by
    intro n
    by_cases hn : n ≤ N₀
    · exact le_trans (Finset.le_sup' (fun m ↦ arr.θ_init m ^ 4)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_left _ _)
    · exact le_trans (hN₀ n (by omega)).le (le_max_right _ _)
  let S : ℝ := tailInvSqSum 0
  let D₃ : ℝ := z4BoundD3 B C S
  let D₄ : ℝ := z4BoundD4 B C S
  let M₄ : ℝ := D₃ * (1 + B_θ) + D₄ * S
  have hBθ_nn : 0 ≤ B_θ := le_trans (by positivity) (hθ_bdd 0)
  have hD0 := prop_Z4_fourth_moment_bdd_of_step_le hEx hB_nn hC_nn hBC (arr.row 0) S
    (arr.row_tailStepSqSum_le_zero 0)
  have hM₄_nn : 0 ≤ M₄ := by
    have hD3_nn : 0 ≤ D₃ := hD0.1
    have hD4_nn : 0 ≤ D₄ := hD0.2.1
    have htail0 := (tailInvSqSum_pos 0).le
    positivity
  have hrow_bdd : ∀ n i : ℕ,
      Integrable (fun ω ↦ (arr.row n).naturalGradSeq (i + 1) ω ^ 4) (arr.row n).P ∧
      ∫ ω, (arr.row n).naturalGradSeq (i + 1) ω ^ 4 ∂(arr.row n).P ≤ M₄ := by
    intro n i
    obtain ⟨_, _, _, hb⟩ := prop_Z4_fourth_moment_bdd_of_step_le hEx hB_nn hC_nn hBC
      (arr.row n) S (arr.row_tailStepSqSum_le_zero n)
    obtain ⟨hint, hle⟩ := hb i
    have hidx : (arr.row n).n + 1 + i = i + 1 := by rw [arr.row_n_eq_zero]; omega
    rw [hidx] at hint hle
    refine ⟨hint, hle.trans ?_⟩
    have hth_le : (arr.row n).θ_init ^ 4 ≤ B_θ := by
      rw [arr.row_init_eq]; exact hθ_bdd n
    have hD3_nn : 0 ≤ D₃ := hD0.1
    dsimp only [M₄, D₃, D₄]
    gcongr
  refine ⟨⟨M₄, hM₄_nn, hrow_bdd⟩, ?_⟩
  refine isUnifIntegrable_sq_of_pow_four_bdd (C := M₄) (fun p ↦ ?_)
    (fun p ↦ (hrow_bdd p.1 p.2).1) (fun p ↦ (hrow_bdd p.1 p.2).2)
  exact (M.measurable_naturalGrad_uncurry.comp
    ((((arr.row p.1).stronglyMeasurable_θ _).mono ((arr.row p.1).ℱ.le _)).measurable.prodMk
      (Measurable.mono ((arr.row p.1).stronglyMeasurable_Y _) ((arr.row p.1).ℱ.le _)
        le_rfl))).aestronglyMeasurable

/-- **Lemma C.1 (`\ref{app:lem:sn_UI}`)**: under Assumptions 1 and 3 (`\ref{as:bvm}`) with
`θ_n → θ^*`:
1. The double-indexed family of inverse Fisher informations `(ℐ(θ_{n, i})⁻¹)_{(n, i)}` is uniformly
   integrable.
2. The unconditional predictive variance `s_n^2 = Var(θ_{n, ∞})` converges to `0` as `n → ∞`. -/
theorem lem_sn_UI {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ_star : ℝ} (hBvM : SatisfiesBvMAssumption M θ_star)
    (arr : DoubleIndexedResamplingArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    IsUnifIntegrable (fun p : ℕ × ℕ ↦ fun ω ↦ (M.fisherInfo ((arr.row p.1).θ p.2 ω))⁻¹)
      (fun p : ℕ × ℕ ↦ (arr.row p.1).P) ∧
    Tendsto (fun n : ℕ ↦ (arr.row n).predUncondVar 0) atTop (𝓝 0) := by
  obtain ⟨⟨M₄, hM₄_nn, hrow_bdd⟩, hui_Z2⟩ := prop_Z4_bvm hEx hBvM.2 arr hconv
  have hui_I : IsUnifIntegrable
      (fun p : ℕ × ℕ ↦ fun ω ↦ (M.fisherInfo ((arr.row p.1).θ p.2 ω))⁻¹)
      (fun p : ℕ × ℕ ↦ (arr.row p.1).P) := by
    have hce := hui_Z2.condExp (m := fun p : ℕ × ℕ ↦ (arr.row p.1).ℱ p.2)
      fun p ↦ (arr.row p.1).ℱ.le p.2
    refine hce.congr_ae fun p ↦ ?_
    have hle : (arr.row p.1).n ≤ p.2 := by rw [arr.row_n_eq_zero]; exact Nat.zero_le p.2
    exact (arr.row p.1).integrable_and_condExp_naturalGrad_sq hEx hle |>.2
  -- Second moment bound `E[Z_{n, i+1}^2] ≤ √(M₄ + 1)`
  let L : ℝ := Real.sqrt (M₄ + 1)
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  have hZ2_bdd : ∀ n i : ℕ, ∫ ω, (arr.row n).naturalGradSeq (i + 1) ω ^ 2 ∂(arr.row n).P ≤ L := by
    intro n i
    obtain ⟨hZ4_int, hZ4_le⟩ := hrow_bdd n i
    have hZ2_int : Integrable (fun ω ↦ (arr.row n).naturalGradSeq (i + 1) ω ^ 2) (arr.row n).P := by
      have hle : (arr.row n).n ≤ i := by rw [arr.row_n_eq_zero]; exact Nat.zero_le i
      exact ((arr.row n).integrable_and_condExp_naturalGrad_sq hEx hle).1
    have hZ4_sq_int : Integrable (fun ω ↦ ((arr.row n).naturalGradSeq (i + 1) ω ^ 2) ^ 2)
        (arr.row n).P := by
      convert hZ4_int using 2 with ω; ring
    have hsq : (∫ ω, (arr.row n).naturalGradSeq (i + 1) ω ^ 2 ∂(arr.row n).P) ^ 2 ≤
        ∫ ω, (arr.row n).naturalGradSeq (i + 1) ω ^ 4 ∂(arr.row n).P := by
      have h1 := sq_integral_le_integral_sq' hZ4_sq_int hZ2_int
      convert h1 using 2 with ω; ring
    have h1 : (∫ ω, (arr.row n).naturalGradSeq (i + 1) ω ^ 2 ∂(arr.row n).P) ^ 2 ≤ M₄ + 1 :=
      by linarith [hsq.trans hZ4_le]
    have hnn : 0 ≤ ∫ ω, (arr.row n).naturalGradSeq (i + 1) ω ^ 2 ∂(arr.row n).P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hs_lim : Tendsto (fun n : ℕ ↦ (arr.row n).predUncondVar 0) atTop (𝓝 0) := by
    have h_inv_lim : Tendsto (fun n : ℕ ↦ 2 * L * (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * L)).mul hnat
    refine squeeze_zero (fun n ↦ tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _)
      (integral_nonneg fun ω ↦ inv_nonneg.mpr
        (hEx.fisherInfo_pos _ ((arr.row n).θ_mem _ ω)).le))
      (fun n ↦ ?_) h_inv_lim
    have h0 : (arr.row n).predUncondVar 0 = (arr.row n).predUncondVar ((arr.row n).n + 0) := by
      rw [arr.row_n_eq_zero, Nat.zero_add]
    rw [h0, ← (arr.row n).tailUncondVar_diffSeq hEx 0, tailUncondVar_def]
    have hidx : (arr.row n).n = 0 := arr.row_n_eq_zero n
    have hsum_lhs : Summable (fun j : ℕ ↦
        ∫ ω, (arr.row n).diffSeq ((arr.row n).n + 1 + (0 + j)) ω ^ 2 ∂(arr.row n).P) := by
      have hmds := (isTailSumMartingaleDiffSeq_iff.mp
        (arr.row_isTailSumMartingaleDiffSeq hEx hBvM.2 n)).2
      convert hmds using 2 with j
      rw [hidx]; ring_nf
    calc ∑' j : ℕ, ∫ ω, (arr.row n).diffSeq ((arr.row n).n + 1 + (0 + j)) ω ^ 2 ∂(arr.row n).P
        ≤ ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * L := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_lhs
            ((summable_tailInvSqSum n).mul_right L)
          have hgt : (arr.row n).n < (arr.row n).n + 1 + (0 + j) := by omega
          have hfn : (fun ω ↦ (arr.row n).diffSeq ((arr.row n).n + 1 + (0 + j)) ω ^ 2) =
              fun ω ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
                (arr.row n).naturalGradSeq (j + 1) ω ^ 2 := by
            ext ω
            rw [PredictiveResamplingProcess.diffSeq_def,
              ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
              (arr.row n).update_eq _ hgt ω, add_sub_cancel_left]
            have hidx2 : (arr.row n).n + 1 + (0 + j) = j + 1 := by rw [hidx]; omega
            have hidx3 : n + (j + 1) = n + 1 + j := by omega
            simp only [PredictiveResamplingProcess.naturalGradSeq_def, hidx2,
              arr.row_step_eq n (j + 1), hidx3, mul_pow]
          rw [hfn, integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hZ2_bdd n j) (by positivity)
      _ = tailInvSqSum n * L := tsum_mul_right
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ)⁻¹) * L := by
          refine mul_le_mul_of_nonneg_right ?_ hL_nn
          cases n with
          | zero =>
              rw [tailInvSqSum_def]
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
      _ = 2 * L * ((n + 1 : ℕ) : ℝ)⁻¹ := by ring
  exact ⟨hui_I, hs_lim⟩

/-- **Lemma C.2 (`\ref{app:lem:L2}`)**: under Assumptions 1 and 3 (`\ref{as:bvm}`) with
`θ_n → θ^*`:
1. `E[(θ_{n, ∞} - θ^*)^2] → 0` as `n → ∞`, and
2. `sup_{i : ℕ} E[(θ_{n, i} - θ^*)^2] → 0` as `n → ∞`. -/
theorem lem_L2_bvm {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ_star : ℝ} (hBvM : SatisfiesBvMAssumption M θ_star)
    (arr : DoubleIndexedResamplingArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, ((arr.row n).thetaLimit ω - θ_star) ^ 2 ∂(arr.row n).P) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : ℕ,
      ∫ ω, ((arr.row n).θ i ω - θ_star) ^ 2 ∂(arr.row n).P < ε) := by
  obtain ⟨_, hs_lim⟩ := lem_sn_UI hEx hBvM arr hconv
  have h_id (n : ℕ) :
      ∫ ω, ((arr.row n).thetaLimit ω - θ_star) ^ 2 ∂(arr.row n).P =
        (arr.row n).predUncondVar 0 + (arr.θ_init n - θ_star) ^ 2 := by
    obtain ⟨hg_int, hg_mean, hg_sq⟩ := arr.row_thetaLimit_moments hEx hBvM.2 n
    have hg_mem2 := row_thetaLimit_sub_init_memLp hEx hBvM.2 arr n
    have hg2_int : Integrable (fun ω ↦ ((arr.row n).thetaLimit ω - arr.θ_init n) ^ 2)
        (arr.row n).P := hg_mem2.integrable_sq
    have hexp : (fun ω ↦ ((arr.row n).thetaLimit ω - θ_star) ^ 2) =
        fun ω ↦ ((arr.row n).thetaLimit ω - arr.θ_init n) ^ 2 +
          2 * (arr.θ_init n - θ_star) * ((arr.row n).thetaLimit ω - arr.θ_init n) +
          (arr.θ_init n - θ_star) ^ 2 := by
      ext ω; ring
    have hint1 : Integrable (fun ω ↦ ((arr.row n).thetaLimit ω - arr.θ_init n) ^ 2 +
        2 * (arr.θ_init n - θ_star) * ((arr.row n).thetaLimit ω - arr.θ_init n))
        (arr.row n).P :=
      hg2_int.add (hg_int.const_mul (2 * (arr.θ_init n - θ_star)))
    rw [hexp, integral_add hint1 (integrable_const ((arr.θ_init n - θ_star) ^ 2)),
      integral_add hg2_int (hg_int.const_mul (2 * (arr.θ_init n - θ_star))),
      integral_const_mul, hg_mean, mul_zero, add_zero, hg_sq,
      integral_const, probReal_univ, one_smul]
  have hlim_L2 : Tendsto (fun n : ℕ ↦
      ∫ ω, ((arr.row n).thetaLimit ω - θ_star) ^ 2 ∂(arr.row n).P) atTop (𝓝 0) := by
    simp_rw [h_id]
    have hinit2 : Tendsto (fun n ↦ (arr.θ_init n - θ_star) ^ 2) atTop (𝓝 0) := by
      simpa using (hconv.sub (tendsto_const_nhds (x := θ_star))).pow 2
    simpa using hs_lim.add hinit2
  have h_le_lim (n i : ℕ) :
      ∫ ω, ((arr.row n).θ i ω - θ_star) ^ 2 ∂(arr.row n).P ≤
        ∫ ω, ((arr.row n).thetaLimit ω - θ_star) ^ 2 ∂(arr.row n).P := by
    rw [h_id n]
    have hmds := arr.row_isTailSumMartingaleDiffSeq hEx hBvM.2 n
    let X : ℕ → arr.Ω n → ℝ := fun j ω ↦ (arr.row n).diffSeq (j + 1) ω
    let S : ℕ → arr.Ω n → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, X j ω
    have hS_int (m : ℕ) : Integrable (S m) (arr.row n).P :=
      integrable_finset_sum' _ fun j _ ↦ (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.2.1
    have hS_mean (m : ℕ) : ∫ ω, S m ω ∂(arr.row n).P = 0 := by
      dsimp only [S]
      rw [integral_finset_sum' _ fun j _ ↦ (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.2.1]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hce := (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.2.2
      rw [← integral_condExp ((arr.row n).ℱ.le j), integral_congr_ae hce]; simp
    have hS_mem2 (m : ℕ) : MemLp (S m) 2 (arr.row n).P :=
      memLp_finset_sum' _ fun j _ ↦ (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.1
    have hS2_int (m : ℕ) : Integrable (fun ω ↦ S m ω ^ 2) (arr.row n).P :=
      (hS_mem2 m).integrable_sq
    have hS_orth (m : ℕ) : ∫ ω, S m ω ^ 2 ∂(arr.row n).P =
        ∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂(arr.row n).P := by
      induction m with
      | zero => simp [S]
      | succ m ih =>
        have hstep_eq : S (m + 1) = fun ω ↦ S m ω + X m ω := by
          ext ω; simp [S, Finset.sum_range_succ]
        have hXm_mem2 := (isTailSumMartingaleDiffSeq_iff.mp hmds).1 m |>.2.1
        have hXm2_int : Integrable (fun ω ↦ X m ω ^ 2) (arr.row n).P :=
          hXm_mem2.integrable_sq
        have hcross_int : Integrable (fun ω ↦ 2 * S m ω * X m ω) (arr.row n).P := by
          refine Integrable.mono' ((hS2_int m).add hXm2_int)
            ((hS_mem2 m).aestronglyMeasurable.const_mul 2 |>.mul
              hXm_mem2.aestronglyMeasurable)
            (.of_forall fun ω ↦ ?_)
          change |2 * S m ω * X m ω| ≤ S m ω ^ 2 + X m ω ^ 2
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          nlinarith [sq_nonneg (|S m ω| - |X m ω|), sq_abs (S m ω), sq_abs (X m ω)]
        have hcross_zero : ∫ ω, 2 * S m ω * X m ω ∂(arr.row n).P = 0 := by
          have hSm_sm : StronglyMeasurable[(arr.row n).ℱ m] (fun ω ↦ 2 * S m ω) := by
            have hsum_sm : StronglyMeasurable[(arr.row n).ℱ m]
                (fun ω ↦ ∑ j ∈ Finset.range m, X j ω) := by
              refine Finset.stronglyMeasurable_fun_sum (Finset.range m) fun j hj ↦ ?_
              exact ((isTailSumMartingaleDiffSeq_iff.mp hmds).1 j).1.mono
                ((arr.row n).ℱ.mono (Finset.mem_range.mp hj))
            exact stronglyMeasurable_const.mul hsum_sm
          have hpull := condExp_mul_of_stronglyMeasurable_left hSm_sm hcross_int
            ((isTailSumMartingaleDiffSeq_iff.mp hmds).1 m).2.2.1
          have hce := ((isTailSumMartingaleDiffSeq_iff.mp hmds).1 m).2.2.2
          rw [← integral_condExp ((arr.row n).ℱ.le m)]
          have hae0 : (arr.row n).P[fun ω ↦ 2 * S m ω * X m ω | (arr.row n).ℱ m] =ᵐ[
              (arr.row n).P] 0 := by
            filter_upwards [hpull, hce] with ω h1 h2
            change (arr.row n).P[(fun ω ↦ 2 * S m ω) * X m | (arr.row n).ℱ m] ω = 0
            simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
            rw [h1, h2, mul_zero]
          rw [integral_congr_ae hae0]; simp
        have hexp2 : (fun ω ↦ S (m + 1) ω ^ 2) =
            fun ω ↦ S m ω ^ 2 + 2 * S m ω * X m ω + X m ω ^ 2 := by
          ext ω; simp [hstep_eq]; ring
        have hint_lhs : Integrable (fun ω ↦ S m ω ^ 2 + 2 * S m ω * X m ω) (arr.row n).P :=
          (hS2_int m).add hcross_int
        rw [hexp2, integral_add hint_lhs hXm2_int,
          integral_add (hS2_int m) hcross_int, hcross_zero, add_zero, ih, Finset.sum_range_succ]
    have hSi_le_s0 : ∫ ω, S i ω ^ 2 ∂(arr.row n).P ≤ (arr.row n).predUncondVar 0 := by
      have h0 : (arr.row n).predUncondVar 0 = (arr.row n).predUncondVar ((arr.row n).n + 0) := by
        rw [arr.row_n_eq_zero, Nat.zero_add]
      rw [hS_orth i, h0, ← (arr.row n).tailUncondVar_diffSeq hEx 0, tailUncondVar_def]
      have hidx : (arr.row n).n = 0 := arr.row_n_eq_zero n
      have hsum_sq := (isTailSumMartingaleDiffSeq_iff.mp hmds).2
      convert Summable.sum_le_tsum (Finset.range i)
        (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_sq using 2 with j
      rw [hidx]; ring_nf
    have hθi_eq : (fun ω ↦ ((arr.row n).θ i ω - θ_star) ^ 2) =
        fun ω ↦ S i ω ^ 2 + 2 * (arr.θ_init n - θ_star) * S i ω + (arr.θ_init n - θ_star) ^ 2 := by
      ext ω
      have h1 := arr.row_theta_eq_init_add_sum n i ω
      dsimp only [S, X]
      rw [h1]; ring
    have hint_i1 : Integrable (fun ω ↦ S i ω ^ 2 + 2 * (arr.θ_init n - θ_star) * S i ω)
        (arr.row n).P :=
      (hS2_int i).add ((hS_int i).const_mul (2 * (arr.θ_init n - θ_star)))
    rw [hθi_eq, integral_add hint_i1 (integrable_const ((arr.θ_init n - θ_star) ^ 2)),
      integral_add (hS2_int i) ((hS_int i).const_mul (2 * (arr.θ_init n - θ_star))),
      integral_const_mul, hS_mean i, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul]
    linarith
  refine ⟨hlim_L2, fun ε hε ↦ ?_⟩
  filter_upwards [hlim_L2.eventually (gt_mem_nhds hε)] with n hn i
  exact (h_le_lim n i).trans_lt hn

/-- **Proposition 2 (Section 4.2, Deterministic Posterior Consistency)**: under Assumptions 1 and 3
(`\ref{as:bvm}`), if `θ_n → θ^*`, then for every `ε > 0`,
`Π(|θ_{n, ∞} - θ^*| > ε | θ_n) → 0` as `n → ∞`. -/
theorem prop_posterior_consistency {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ_star : ℝ} (hBvM : SatisfiesBvMAssumption M θ_star)
    (arr : DoubleIndexedResamplingArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ((arr.row n).P {ω | ε < |(arr.row n).thetaLimit ω - θ_star|}).toReal) atTop (𝓝 0) := by
  obtain ⟨hL2_lim, _⟩ := lem_L2_bvm hEx hBvM arr hconv
  have hscaled : Tendsto (fun n : ℕ ↦
      (ε ^ 2)⁻¹ * ∫ ω, ((arr.row n).thetaLimit ω - θ_star) ^ 2 ∂(arr.row n).P) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hL2_lim
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hscaled
  obtain ⟨hg_int, _, _⟩ := arr.row_thetaLimit_moments hEx hBvM.2 n
  have hg_mem2 := row_thetaLimit_sub_init_memLp hEx hBvM.2 arr n
  have htot_int : Integrable (fun ω ↦ ((arr.row n).thetaLimit ω - θ_star) ^ 2)
      (arr.row n).P := by
    have hg2_int : Integrable (fun ω ↦ ((arr.row n).thetaLimit ω - arr.θ_init n) ^ 2)
        (arr.row n).P := hg_mem2.integrable_sq
    have hexp : (fun ω ↦ ((arr.row n).thetaLimit ω - θ_star) ^ 2) =
        fun ω ↦ ((arr.row n).thetaLimit ω - arr.θ_init n) ^ 2 +
          2 * (arr.θ_init n - θ_star) * ((arr.row n).thetaLimit ω - arr.θ_init n) +
          (arr.θ_init n - θ_star) ^ 2 := by ext ω; ring
    rw [hexp]; exact (hg2_int.add (hg_int.const_mul _)).add (integrable_const _)
  have hsub : {ω | ε < |(arr.row n).thetaLimit ω - θ_star|} ⊆
      {ω | ε ^ 2 ≤ ((arr.row n).thetaLimit ω - θ_star) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq := pow_lt_pow_left₀ hω hε.le two_ne_zero
    rw [sq_abs] at hsq
    exact hsq.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) htot_int
    (ε ^ 2)
  have hmono : ((arr.row n).P {ω | ε < |(arr.row n).thetaLimit ω - θ_star|}).toReal ≤
      ((arr.row n).P {ω | ε ^ 2 ≤ ((arr.row n).thetaLimit ω - θ_star) ^ 2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  calc ((arr.row n).P {ω | ε < |(arr.row n).thetaLimit ω - θ_star|}).toReal
      ≤ ((arr.row n).P {ω | ε ^ 2 ≤ ((arr.row n).thetaLimit ω - θ_star) ^ 2}).toReal := hmono
    _ ≤ (ε ^ 2)⁻¹ * ∫ ω, ((arr.row n).thetaLimit ω - θ_star) ^ 2 ∂(arr.row n).P := by
        rw [inv_mul_eq_div, le_div_iff₀' hε2]
        exact hmarkov

/-- **Proposition 2 (Section 4.2, Almost-Sure Frequentist Posterior Consistency)**: if `θ_hat_n` is
strongly consistent at `θ^*` under `P^*`, then `P^*`-almost surely the martingale posterior
contracts to `θ^*`. -/
theorem prop_posterior_consistency_as {𝒴 Ω_obs : Type*} [MeasurableSpace 𝒴]
    [MeasurableSpace Ω_obs] {M : UnivariateParametricModel 𝒴}
    (hEx : SatisfiesExistenceAssumption M) {θ_star : ℝ} (hBvM : SatisfiesBvMAssumption M θ_star)
    {P_obs : Measure Ω_obs} {θ_hat : ℕ → Ω_obs → ℝ}
    (h_cons : ∀ᵐ ω_obs ∂P_obs, Tendsto (fun n ↦ θ_hat n ω_obs) atTop (𝓝 θ_star))
    (arr : Ω_obs → DoubleIndexedResamplingArray M)
    (h_init : ∀ ω_obs n, (arr ω_obs).θ_init n = θ_hat n ω_obs) :
    ∀ᵐ ω_obs ∂P_obs, ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n : ℕ ↦
        (((arr ω_obs).row n).P {ω | ε < |((arr ω_obs).row n).thetaLimit ω - θ_star|}).toReal)
        atTop (𝓝 0) := by
  filter_upwards [h_cons] with ω_obs hω ε hε
  have hconv : Tendsto (arr ω_obs).θ_init atTop (𝓝 θ_star) := by
    convert hω using 1
    ext n
    exact h_init ω_obs n
  exact prop_posterior_consistency hEx hBvM (arr ω_obs) hconv hε

end BvMMomentsAndConsistency

end Papers.arxiv_2410_17692
