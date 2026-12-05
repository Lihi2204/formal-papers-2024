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

public import Papers.arxiv_2410_17692.BernsteinVonMises

/-!
# Frequentist Bernstein–von Mises Central Limit Theorems (`Section 4` & `Appendix C.3`)

This module completes the univariate frequentist Bernstein–von Mises theory of Section 4 and
Appendix C.3 of Edwin Fong and Andrew Yiu, *"Asymptotics for parametric martingale posteriors"*
(`arXiv:2410.17692`):

* **Lemma C.3 (`lem_var_bvm`, `\ref{app:lem:var_bvm}`)**: proves `r_n^{-2} s_n^2 → ℐ(θ^*)⁻¹`,
  `r_n^{-2} V_n^2 → ℐ(θ^*)⁻¹` in probability, and `V_n^2 / s_n^2 → 1` in probability.
* **Lemma C.4 (`lem_lind_bvm`, Appendix C.3)**: proves the infinite-array unconditional Lindeberg
  condition (`\ref{app:infin_array_as4}`).
* **Theorem 2 (`th_bvm`, `\ref{th:bvm}`)**: proves `r_n⁻¹ (θ_{n, ∞} - θ_n) → N(0, ℐ(θ^*)⁻¹)` in
  distribution for any deterministic sequence `θ_n → θ^*`.
* **Theorem 3 (`th_bvm_as`, `\ref{th:bvm_as}`)**: lifts Theorem 2 to data-driven strongly
  consistent estimators `θ_n(ω) → θ^*` `P^*`-almost surely.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_17692

section BvMCLTMain

private lemma sq_integral_le_integral_sq_bvm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) P)
    (hf1 : Integrable f P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  let m : ℝ := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * m * f ω + m ^ 2 := by
    ext ω; ring
  have hint1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P := hf2.sub (hf1.const_mul (2 * m))
  have h1 : ∫ ω, (f ω ^ 2 - 2 * m * f ω + m ^ 2) ∂P =
      (∫ ω, f ω ^ 2 ∂P - 2 * m * ∫ ω, f ω ∂P) + m ^ 2 := by
    rw [integral_add hint1 (integrable_const (m ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * m)), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [hexp, h1] at hnonneg
  dsimp only [m] at hnonneg
  linarith

private lemma memLp_finset_sum_bvm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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

/-- **Lemma C.3 (`\ref{app:lem:var_bvm}`)**: under Assumptions 1 and 3 (`\ref{as:bvm}`) with
`θ_n → θ^*`:
1. `r_n^{-2} s_n^2 → ℐ(θ^*)⁻¹`,
2. `r_n^{-2} V_n^2 → ℐ(θ^*)⁻¹` in `P_n`-probability, and
3. `V_n^2 / s_n^2 → 1` in `P_n`-probability. -/
theorem lem_var_bvm {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ_star : ℝ} (hBvM : SatisfiesBvMAssumption M θ_star)
    (arr : DoubleIndexedResamplingArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    Tendsto (fun n : ℕ ↦ (tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0)
      atTop (𝓝 (M.fisherInfo θ_star)⁻¹) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      ((arr.row n).P {ω | ε ≤
        |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - (M.fisherInfo θ_star)⁻¹|}).toReal)
      atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      ((arr.row n).P {ω | ε ≤
        |(arr.row n).predCondVar 0 ω / (arr.row n).predUncondVar 0 - 1|}).toReal)
      atTop (𝓝 0)) := by
  obtain ⟨hui_I, _⟩ := lem_sn_UI hEx hBvM arr hconv
  obtain ⟨_, hL2_unif⟩ := lem_L2_bvm hEx hBvM arr hconv
  obtain ⟨⟨r, hr_pos, hball_sub, hC1⟩, hZ4⟩ := hBvM
  have hθ_star_mem : θ_star ∈ M.Θ := hball_sub (Metric.mem_ball_self hr_pos)
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hcb_sub : Metric.closedBall θ_star r' ⊆ Metric.ball θ_star r :=
    Metric.closedBall_subset_ball (half_lt_self hr_pos)
  obtain ⟨K, hLip⟩ := (hC1.mono hcb_sub).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall θ_star r') (isCompact_closedBall θ_star r')
  -- Uniform `L¹` convergence `sup_i E[|ℐ(θ_{n,i})⁻¹ - ℐ(θ^*)⁻¹|] → 0`
  have hunif_I : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ i : ℕ,
      ∫ ω, |(M.fisherInfo ((arr.row n).θ i ω))⁻¹ - (M.fisherInfo θ_star)⁻¹|
        ∂(arr.row n).P ≤ δ := by
    intro δ hδ
    let v_star : ℝ := (M.fisherInfo θ_star)⁻¹
    have hui_diff : IsUnifIntegrable
        (fun p : ℕ × ℕ ↦ fun ω ↦ |(M.fisherInfo ((arr.row p.1).θ p.2 ω))⁻¹ - v_star|)
        (fun p : ℕ × ℕ ↦ (arr.row p.1).P) :=
      (hui_I.sub (isUnifIntegrable_const v_star)).abs
    obtain ⟨η, hη_pos, hη⟩ := hui_diff.uniform_small_measure (half_pos hδ)
    let K₁ : ℝ := (K : ℝ) + 1
    have hK₁_pos : 0 < K₁ := by positivity
    let tol_L2 : ℝ := min ((δ / (2 * K₁)) ^ 2) (r' ^ 2 * η)
    have htol_pos : 0 < tol_L2 := by positivity
    filter_upwards [hL2_unif tol_L2 htol_pos] with n hn i
    have hL2_i : ∫ ω, ((arr.row n).θ i ω - θ_star) ^ 2 ∂(arr.row n).P < tol_L2 := hn i
    have hL2_le_1 : ∫ ω, ((arr.row n).θ i ω - θ_star) ^ 2 ∂(arr.row n).P ≤
        (δ / (2 * K₁)) ^ 2 := hL2_i.le.trans (min_le_left _ _)
    have hL2_le_2 : ∫ ω, ((arr.row n).θ i ω - θ_star) ^ 2 ∂(arr.row n).P ≤ r' ^ 2 * η :=
      hL2_i.le.trans (min_le_right _ _)
    let A : Set (arr.Ω n) := {ω | r' < |(arr.row n).θ i ω - θ_star|}
    have hθ_meas : Measurable ((arr.row n).θ i) :=
      (((arr.row n).stronglyMeasurable_θ i).mono ((arr.row n).ℱ.le i)).measurable
    have hA_meas : MeasurableSet A :=
      measurableSet_Ioi.preimage (hθ_meas.sub measurable_const).norm
    have hI_int : Integrable (fun ω ↦ |(M.fisherInfo ((arr.row n).θ i ω))⁻¹ - v_star|)
        (arr.row n).P := (isUnifIntegrable_iff.mp hui_diff).1 (n, i)
    have hθ_mem2 : MemLp (fun ω ↦ (arr.row n).θ i ω - θ_star) 2 (arr.row n).P := by
      have hmds := arr.row_isTailSumMartingaleDiffSeq hEx hZ4 n
      have hS_mem : MemLp (fun ω ↦ ∑ j ∈ Finset.range i, (arr.row n).diffSeq (j + 1) ω)
          2 (arr.row n).P :=
        memLp_finset_sum_bvm _ fun j _ ↦ (isTailSumMartingaleDiffSeq_iff.mp hmds).1 j |>.2.1
      have heq : (fun ω ↦ (arr.row n).θ i ω - θ_star) =
          fun ω ↦ (∑ j ∈ Finset.range i, (arr.row n).diffSeq (j + 1) ω) +
            (arr.θ_init n - θ_star) := by
        ext ω; rw [arr.row_theta_eq_init_add_sum n i ω]; ring
      rw [heq]; exact hS_mem.add (memLp_const _)
    have hθ_diff_int : Integrable (fun ω ↦ ((arr.row n).θ i ω - θ_star) ^ 2) (arr.row n).P :=
      hθ_mem2.integrable_sq
    have habs_int : Integrable (fun ω ↦ K₁ * |(arr.row n).θ i ω - θ_star|) (arr.row n).P :=
      (hθ_mem2.integrable one_le_two).abs.const_mul K₁
    have htoReal : ((arr.row n).P A).toReal ≤ η := by
      have hsubA : A ⊆ {ω | r' ^ 2 ≤ ((arr.row n).θ i ω - θ_star) ^ 2} := by
        intro ω hω
        simp only [A, Set.mem_ofPred_eq] at hω ⊢
        have hsq := pow_lt_pow_left₀ hω hr'_pos.le two_ne_zero
        rw [sq_abs] at hsq
        exact hsq.le
      have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hθ_diff_int
        (r' ^ 2)
      have hr'2 : 0 < r' ^ 2 := sq_pos_of_pos hr'_pos
      have h1 : ((arr.row n).P A).toReal ≤
          ((arr.row n).P {ω | r' ^ 2 ≤ ((arr.row n).θ i ω - θ_star) ^ 2}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubA)
      have h2 : ((arr.row n).P {ω | r' ^ 2 ≤ ((arr.row n).θ i ω - θ_star) ^ 2}).toReal ≤ η :=
        le_of_mul_le_mul_left (hmk.trans hL2_le_2) hr'2
      exact h1.trans h2
    rw [← integral_add_compl hA_meas hI_int]
    have h_on_A : ∫ ω in A, |(M.fisherInfo ((arr.row n).θ i ω))⁻¹ - v_star| ∂(arr.row n).P ≤
        δ / 2 := by
      have h1 := hη (n, i) A htoReal
      simpa only [Real.norm_eq_abs, abs_abs] using h1
    have h_on_Ac : ∫ ω in Aᶜ, |(M.fisherInfo ((arr.row n).θ i ω))⁻¹ - v_star| ∂(arr.row n).P ≤
        δ / 2 := by
      have h1 : ∫ ω in Aᶜ, |(M.fisherInfo ((arr.row n).θ i ω))⁻¹ - v_star| ∂(arr.row n).P ≤
          ∫ ω in Aᶜ, K₁ * |(arr.row n).θ i ω - θ_star| ∂(arr.row n).P := by
        refine setIntegral_mono_on hI_int.integrableOn habs_int.integrableOn hA_meas.compl
          fun ω hω ↦ ?_
        simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
        have hmem_cb : (arr.row n).θ i ω ∈ Metric.closedBall θ_star r' := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hω
        have hmem_star : θ_star ∈ Metric.closedBall θ_star r' :=
          Metric.mem_closedBall_self hr'_pos.le
        have hlip_eq := lipschitzOnWith_iff_dist_le_mul.mp hLip _ hmem_cb _ hmem_star
        simp only [Real.dist_eq, v_star] at hlip_eq ⊢
        calc |(M.fisherInfo ((arr.row n).θ i ω))⁻¹ - (M.fisherInfo θ_star)⁻¹|
            ≤ (K : ℝ) * |(arr.row n).θ i ω - θ_star| := hlip_eq
          _ ≤ K₁ * |(arr.row n).θ i ω - θ_star| :=
              mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith) (abs_nonneg _)
      have h2 : ∫ ω in Aᶜ, K₁ * |(arr.row n).θ i ω - θ_star| ∂(arr.row n).P ≤
          ∫ ω, K₁ * |(arr.row n).θ i ω - θ_star| ∂(arr.row n).P :=
        setIntegral_le_integral habs_int (.of_forall fun _ ↦ by positivity)
      have h3 : ∫ ω, |(arr.row n).θ i ω - θ_star| ∂(arr.row n).P ≤ δ / (2 * K₁) := by
        have habs2_int : Integrable (fun ω ↦ |(arr.row n).θ i ω - θ_star| ^ 2) (arr.row n).P :=
          hθ_diff_int.congr (.of_forall fun ω ↦ (sq_abs _).symm)
        have hsq := sq_integral_le_integral_sq_bvm habs2_int (hθ_mem2.integrable one_le_two).abs
        have hsq' : (∫ ω, |(arr.row n).θ i ω - θ_star| ∂(arr.row n).P) ^ 2 ≤
            (δ / (2 * K₁)) ^ 2 := by
          calc (∫ ω, |(arr.row n).θ i ω - θ_star| ∂(arr.row n).P) ^ 2
              ≤ ∫ ω, |(arr.row n).θ i ω - θ_star| ^ 2 ∂(arr.row n).P := hsq
            _ = ∫ ω, ((arr.row n).θ i ω - θ_star) ^ 2 ∂(arr.row n).P :=
                integral_congr_ae (.of_forall fun ω ↦ sq_abs _)
            _ ≤ (δ / (2 * K₁)) ^ 2 := hL2_le_1
        have hnn1 : 0 ≤ ∫ ω, |(arr.row n).θ i ω - θ_star| ∂(arr.row n).P :=
          integral_nonneg fun _ ↦ abs_nonneg _
        have hnn2 : 0 ≤ δ / (2 * K₁) := by positivity
        exact (Real.sqrt_sq hnn1).symm.trans_le
          ((Real.sqrt_le_sqrt hsq').trans (Real.sqrt_sq hnn2).le)
      calc ∫ ω in Aᶜ, |(M.fisherInfo ((arr.row n).θ i ω))⁻¹ - v_star| ∂(arr.row n).P
          ≤ ∫ ω, K₁ * |(arr.row n).θ i ω - θ_star| ∂(arr.row n).P := h1.trans h2
        _ = K₁ * ∫ ω, |(arr.row n).θ i ω - θ_star| ∂(arr.row n).P := integral_const_mul _ _
        _ ≤ K₁ * (δ / (2 * K₁)) := mul_le_mul_of_nonneg_left h3 hK₁_pos.le
        _ = δ / 2 := by field_simp [hK₁_pos.ne']
    linarith
  -- Step 1: `r_n^{-2} s_n^2 → (M.fisherInfo θ_star)⁻¹`
  have hs_lim : Tendsto (fun n : ℕ ↦ (tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0)
      atTop (𝓝 (M.fisherInfo θ_star)⁻¹) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hunif_I (ε / 2) (half_pos hε)] with n hn
    have hr_pos : 0 < tailInvSqSum n := tailInvSqSum_pos n
    have hidx : (arr.row n).n = 0 := arr.row_n_eq_zero n
    have hs_eq : (arr.row n).predUncondVar 0 =
        ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
          ∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P := by
      have h0 : (arr.row n).predUncondVar 0 = (arr.row n).predUncondVar ((arr.row n).n + 0) := by
        rw [arr.row_n_eq_zero, Nat.zero_add]
      rw [h0, ← (arr.row n).tailUncondVar_diffSeq hEx 0, tailUncondVar_def]
      refine tsum_congr fun j ↦ ?_
      have hgt : (arr.row n).n < (arr.row n).n + 1 + (0 + j) := by omega
      have hle : (arr.row n).n ≤ j := by rw [hidx]; exact Nat.zero_le j
      obtain ⟨_, hZ2_ce⟩ := (arr.row n).integrable_and_condExp_naturalGrad_sq hEx hle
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
      have hce_int : ∫ ω, (arr.row n).naturalGradSeq (j + 1) ω ^ 2 ∂(arr.row n).P =
          ∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P := by
        rw [← integral_condExp ((arr.row n).ℱ.le j)]
        exact integral_congr_ae hZ2_ce
      rw [hfn, integral_const_mul, hce_int]
    let v_star : ℝ := (M.fisherInfo θ_star)⁻¹
    let w : ℕ → ℝ := fun j ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2
    have hw_sum : Summable w := summable_tailInvSqSum n
    have hsum1 : Summable (fun j ↦ w j *
        ∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) := by
      have hmds := (isTailSumMartingaleDiffSeq_iff.mp
        (arr.row_isTailSumMartingaleDiffSeq hEx hZ4 n)).2
      convert hmds using 2 with j
      have hgt : (arr.row n).n < j + 1 := by omega
      have hle : (arr.row n).n ≤ j := by rw [hidx]; exact Nat.zero_le j
      obtain ⟨_, hZ2_ce⟩ := (arr.row n).integrable_and_condExp_naturalGrad_sq hEx hle
      have hfn : (fun ω ↦ (arr.row n).diffSeq (j + 1) ω ^ 2) =
          fun ω ↦ w j * (arr.row n).naturalGradSeq (j + 1) ω ^ 2 := by
        ext ω
        dsimp only [w]
        rw [PredictiveResamplingProcess.diffSeq_def,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
          (arr.row n).update_eq _ hgt ω, add_sub_cancel_left]
        have hidx2 : n + (j + 1) = n + 1 + j := by omega
        simp only [PredictiveResamplingProcess.naturalGradSeq_def, arr.row_step_eq n (j + 1),
          hidx2, mul_pow]
      have hce_int : ∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P =
          ∫ ω, (arr.row n).naturalGradSeq (j + 1) ω ^ 2 ∂(arr.row n).P := by
        symm
        rw [← integral_condExp ((arr.row n).ℱ.le j)]
        exact integral_congr_ae hZ2_ce
      rw [hfn, integral_const_mul, hce_int]
    have hsum2 : Summable (fun j ↦ w j * v_star) := hw_sum.mul_right v_star
    have hdiff_eq : (tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0 - v_star =
        (tailInvSqSum n)⁻¹ * ∑' j : ℕ, w j *
          ((∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star) := by
      rw [hs_eq]
      have hv_eq : v_star = (tailInvSqSum n)⁻¹ * ∑' j : ℕ, w j * v_star := by
        rw [tsum_mul_right]; exact (inv_mul_cancel_left₀ hr_pos.ne' v_star).symm
      conv_lhs => rhs; rw [hv_eq]
      rw [← mul_sub, ← hsum1.tsum_sub hsum2]
      congr 1; refine tsum_congr fun j ↦ by ring
    have hsub_sum : Summable (fun j : ℕ ↦
        w j * ((∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star)) :=
      (hsum1.sub hsum2).congr fun j ↦ by ring
    have hterm_le : ∀ j : ℕ,
        |w j * ((∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star)| ≤
          w j * (ε / 2) := by
      intro j
      rw [abs_mul, abs_of_nonneg (by dsimp [w]; positivity)]
      have hint_j : Integrable (fun ω ↦ (M.fisherInfo ((arr.row n).θ j ω))⁻¹) (arr.row n).P :=
        (isUnifIntegrable_iff.mp hui_I).1 (n, j)
      have h1 : |(∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star| ≤
          ∫ ω, |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star| ∂(arr.row n).P := by
        have hv_int : Integrable (fun _ : arr.Ω n ↦ v_star) (arr.row n).P := integrable_const _
        have hsub_eq : (∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star =
            ∫ ω, ((M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star) ∂(arr.row n).P := by
          rw [integral_sub hint_j hv_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [hsub_eq]
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ (M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star)
      exact mul_le_mul_of_nonneg_left (h1.trans (hn j)) (by dsimp [w]; positivity)
    have htsum_le : |∑' j : ℕ,
        w j * ((∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star)| ≤
        tailInvSqSum n * (ε / 2) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hneg : -(tailInvSqSum n * (ε / 2)) = ∑' j : ℕ, -(w j * (ε / 2)) := by
          dsimp only [w]
          rw [tailInvSqSum_def, tsum_neg, tsum_mul_right]
        rw [hneg]
        refine Summable.tsum_le_tsum (fun j ↦ ?_) (hw_sum.mul_right (ε / 2)).neg hsub_sum
        exact neg_le_of_abs_le (hterm_le j)
      · calc ∑' j : ℕ, w j * ((∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star)
            ≤ ∑' j : ℕ, w j * (ε / 2) :=
              Summable.tsum_le_tsum (fun j ↦ (le_abs_self _).trans (hterm_le j))
                hsub_sum (hw_sum.mul_right (ε / 2))
          _ = tailInvSqSum n * (ε / 2) := tsum_mul_right
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    calc (tailInvSqSum n)⁻¹ *
          |∑' j : ℕ, w j * ((∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star)|
        ≤ (tailInvSqSum n)⁻¹ * (tailInvSqSum n * (ε / 2)) :=
          mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr hr_pos.le)
      _ = ε / 2 := by field_simp [hr_pos.ne']
      _ < ε := half_lt_self hε
  -- Step 2: `r_n^{-2} V_n^2 → (M.fisherInfo θ_star)⁻¹` in `P_n`-probability via Tonelli + Markov
  have hV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      ((arr.row n).P {ω | ε ≤
        |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - (M.fisherInfo θ_star)⁻¹|}).toReal)
      atTop (𝓝 0) := by
    intro ε hε
    let v_star : ℝ := (M.fisherInfo θ_star)⁻¹
    have hv_nn : 0 ≤ v_star :=
      inv_nonneg.mpr (hEx.fisherInfo_pos θ_star hθ_star_mem).le
    refine tendsto_order.mpr ⟨fun a ha ↦ .of_forall fun _ ↦ ha.trans_le ENNReal.toReal_nonneg,
      fun b hb ↦ ?_⟩
    have hδ_pos : 0 < ε * b := mul_pos hε hb
    filter_upwards [hunif_I (ε * b / 2) (half_pos hδ_pos)] with n hn
    have hr_pos : 0 < tailInvSqSum n := tailInvSqSum_pos n
    let w : ℕ → ℝ := fun j ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by dsimp [w]; positivity
    have hw_sum : Summable w := summable_tailInvSqSum n
    have hθ_m (j : ℕ) : Measurable ((arr.row n).θ j) :=
      (((arr.row n).stronglyMeasurable_θ j).mono ((arr.row n).ℱ.le j)).measurable
    have hinv_nn (j : ℕ) (ω : arr.Ω n) : 0 ≤ (M.fisherInfo ((arr.row n).θ j ω))⁻¹ :=
      inv_nonneg.mpr (hEx.fisherInfo_pos _ ((arr.row n).θ_mem j ω)).le
    have hinv_meas (j : ℕ) : Measurable (fun ω : arr.Ω n ↦ (M.fisherInfo ((arr.row n).θ j ω))⁻¹) :=
      M.measurable_fisherInfo.inv.comp (hθ_m j)
    have h_ae_summ : ∀ᵐ ω ∂(arr.row n).P,
        Summable (fun j : ℕ ↦ w j * (M.fisherInfo ((arr.row n).θ j ω))⁻¹) := by
      have hlint_fin : ∫⁻ ω, ∑' j : ℕ,
          ENNReal.ofReal (w j * (M.fisherInfo ((arr.row n).θ j ω))⁻¹) ∂(arr.row n).P < ⊤ := by
        rw [lintegral_tsum (f := fun j (ω : arr.Ω n) ↦
          ENNReal.ofReal (w j * (M.fisherInfo ((arr.row n).θ j ω))⁻¹))
          (fun j ↦ (measurable_const.mul (hinv_meas j)).ennreal_ofReal.aemeasurable)]
        calc ∑' j : ℕ, ∫⁻ ω,
                ENNReal.ofReal (w j * (M.fisherInfo ((arr.row n).θ j ω))⁻¹) ∂(arr.row n).P
            ≤ ∑' j : ℕ, ENNReal.ofReal (w j * (v_star + ε * b / 2)) := by
              refine tsum_le_tsum fun j ↦ ?_
              have hint_j := (isUnifIntegrable_iff.mp hui_I).1 (n, j)
              rw [← ofReal_integral_eq_lintegral_ofReal (hint_j.const_mul (w j))
                (.of_forall fun ω ↦ mul_nonneg (hw_nn j) (hinv_nn j ω)), integral_const_mul]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hw_nn j))
              have h1 : |(∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star| ≤
                  ∫ ω, |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star| ∂(arr.row n).P := by
                have hv_int : Integrable (fun _ : arr.Ω n ↦ v_star) (arr.row n).P :=
                  integrable_const _
                have hsub_eq : (∫ ω, (M.fisherInfo ((arr.row n).θ j ω))⁻¹ ∂(arr.row n).P) - v_star =
                    ∫ ω, ((M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star) ∂(arr.row n).P := by
                  rw [integral_sub hint_j hv_int, integral_const, probReal_univ, smul_eq_mul,
                    one_mul]
                rw [hsub_eq]
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (fun ω ↦ (M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star)
              have h2 := (abs_sub_le_iff.mp (h1.trans (hn j))).1
              linarith
          _ = ENNReal.ofReal (tailInvSqSum n * (v_star + ε * b / 2)) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg
                (fun j ↦ mul_nonneg (hw_nn j) (by positivity)) (hw_sum.mul_right _),
                tsum_mul_right]
              rfl
          _ < ⊤ := ENNReal.ofReal_lt_top
      filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j ↦
        (measurable_const.mul (hinv_meas j)).ennreal_ofReal.aemeasurable) hlint_fin.ne] with ω hω
      dsimp only [Pi.mul_apply] at hω
      let f_nn : ℕ → ℝ≥0 := fun j ↦
        NNReal.mk (w j * (M.fisherInfo ((arr.row n).θ j ω))⁻¹)
          (mul_nonneg (hw_nn j) (hinv_nn j ω))
      have hne_top : ∑' j : ℕ, (f_nn j : ℝ≥0∞) ≠ ⊤ := by
        have heq : (fun j : ℕ ↦ (f_nn j : ℝ≥0∞)) =
            fun j : ℕ ↦ ENNReal.ofReal (w j * (M.fisherInfo ((arr.row n).θ j ω))⁻¹) := by
          ext j
          rw [ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (hw_nn j) (hinv_nn j ω))]
        rw [heq]
        exact hω.ne
      exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne_top
    have hV_eq : ∀ᵐ ω ∂(arr.row n).P,
        (tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star =
        (tailInvSqSum n)⁻¹ * ∑' j : ℕ, w j *
          ((M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star) := by
      filter_upwards [h_ae_summ] with ω hsumm1
      have hVc : (arr.row n).predCondVar 0 ω =
          ∑' j : ℕ, w j * (M.fisherInfo ((arr.row n).θ j ω))⁻¹ := by
        dsimp only [w]
        rw [PredictiveResamplingProcess.predCondVar_def]
        refine tsum_congr fun j ↦ ?_
        rw [arr.row_step_eq n (0 + 1 + j)]
        have hidx : n + (0 + 1 + j) = n + 1 + j := by omega
        simp [hidx]
      have hsumm2 : Summable (fun j : ℕ ↦ w j * v_star) := hw_sum.mul_right v_star
      rw [hVc]
      have hv_eq : v_star = (tailInvSqSum n)⁻¹ * ∑' j : ℕ, w j * v_star := by
        rw [tsum_mul_right]; exact (inv_mul_cancel_left₀ hr_pos.ne' v_star).symm
      conv_lhs => rhs; rw [hv_eq]
      rw [← mul_sub, ← hsumm1.tsum_sub hsumm2]
      congr 1; refine tsum_congr fun j ↦ by ring
    have hpt_bound : ∀ᵐ ω ∂(arr.row n).P,
        ENNReal.ofReal |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star| ≤
          ENNReal.ofReal (tailInvSqSum n)⁻¹ *
            ∑' j : ℕ, ENNReal.ofReal (w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|) := by
      filter_upwards [h_ae_summ, hV_eq] with ω hsumm1 hveq
      have hsumm2 : Summable (fun j : ℕ ↦ w j * v_star) := hw_sum.mul_right v_star
      have hsub_summ : Summable (fun j : ℕ ↦
          w j * ((M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star)) :=
        (hsumm1.sub hsumm2).congr fun j ↦ by ring
      have habs_summ : Summable (fun j : ℕ ↦
          w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|) := by
        refine hsub_summ.abs.congr fun j ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw_nn j)]
      rw [hveq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_pos.le),
        ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have habs_tsum :
          |∑' j : ℕ, w j * ((M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star)| ≤
            ∑' j : ℕ, w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star| := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · have hneg_summ : Summable (fun j : ℕ ↦
              -(w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|)) := habs_summ.neg
          rw [← tsum_neg]
          refine Summable.tsum_le_tsum (fun j ↦ ?_) hneg_summ hsub_summ
          have h1 : -(w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|) =
              -(|w j * ((M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star)|) := by
            rw [abs_mul, abs_of_nonneg (hw_nn j)]
          rw [h1]
          exact neg_abs_le _
        · refine Summable.tsum_le_tsum (fun j ↦ ?_) hsub_summ habs_summ
          have h1 : |w j * ((M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star)| =
              w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star| := by
            rw [abs_mul, abs_of_nonneg (hw_nn j)]
          rw [← h1]
          exact le_abs_self _
      calc ENNReal.ofReal |∑' j : ℕ, w j * ((M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star)|
          ≤ ENNReal.ofReal (∑' j : ℕ, w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|) :=
            ENNReal.ofReal_le_ofReal habs_tsum
        _ = ∑' j : ℕ, ENNReal.ofReal (w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|) :=
            ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) habs_summ
    have hV_meas : Measurable ((arr.row n).predCondVar 0) :=
      Measurable.tsum fun j ↦ measurable_const.mul (hinv_meas (0 + j))
    have hE_meas : MeasurableSet {ω | ε ≤
        |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|} :=
      measurableSet_Ici.preimage ((measurable_const.mul hV_meas).sub measurable_const).norm
    have hmarkov : ENNReal.ofReal ε *
        (arr.row n).P {ω | ε ≤ |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|} ≤
        ENNReal.ofReal (ε * b / 2) := by
      calc ENNReal.ofReal ε *
            (arr.row n).P {ω | ε ≤ |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|}
          ≤ ∫⁻ ω in {ω | ε ≤ |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|},
              ENNReal.ofReal |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|
              ∂(arr.row n).P := by
            rw [← setLIntegral_const]
            refine setLIntegral_mono' hE_meas fun ω hω ↦ ENNReal.ofReal_le_ofReal hω
        _ ≤ ∫⁻ ω, ENNReal.ofReal |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|
              ∂(arr.row n).P := setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ ω, (ENNReal.ofReal (tailInvSqSum n)⁻¹ *
              ∑' j : ℕ, ENNReal.ofReal (w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|))
              ∂(arr.row n).P := lintegral_mono_ae hpt_bound
        _ = ENNReal.ofReal (tailInvSqSum n)⁻¹ *
              ∫⁻ ω, ∑' j : ℕ, ENNReal.ofReal (w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|)
              ∂(arr.row n).P := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (tailInvSqSum n)⁻¹ *
              ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal (w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|)
              ∂(arr.row n).P := by
            rw [lintegral_tsum
              (f := fun j (ω : arr.Ω n) ↦
                ENNReal.ofReal (w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|))
              (fun j ↦ (measurable_const.mul
                ((hinv_meas j).sub_const v_star).norm).ennreal_ofReal.aemeasurable)]
        _ ≤ ENNReal.ofReal (tailInvSqSum n)⁻¹ *
              ∑' j : ℕ, ENNReal.ofReal (w j * (ε * b / 2)) := by
            gcongr with j
            obtain ⟨hint_all, _⟩ := isUnifIntegrable_iff.mp hui_I
            have hint_diff_j : Integrable
                (fun ω ↦ w j * |(M.fisherInfo ((arr.row n).θ j ω))⁻¹ - v_star|) (arr.row n).P :=
              ((hint_all (n, j)).sub (integrable_const v_star)).abs.const_mul (w j)
            rw [← ofReal_integral_eq_lintegral_ofReal hint_diff_j
              (.of_forall fun _ ↦ by positivity), integral_const_mul]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hn j) (hw_nn j))
        _ = ENNReal.ofReal (ε * b / 2) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) (hw_sum.mul_right _),
              tsum_mul_right, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le)]
            change ENNReal.ofReal ((tailInvSqSum n)⁻¹ * (tailInvSqSum n * (ε * b / 2))) = _
            congr 1
            field_simp [hr_pos.ne']
    have hreal : ε * ((arr.row n).P {ω | ε ≤
        |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|}).toReal ≤ ε * b / 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le,
        ENNReal.toReal_ofReal (by positivity)] at h1
    have hdiv : ((arr.row n).P {ω | ε ≤
        |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|}).toReal ≤ b / 2 := by
      have h1 : ε * ((arr.row n).P {ω | ε ≤
          |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|}).toReal ≤ ε * (b / 2) := by
        linarith
      exact le_of_mul_le_mul_left h1 hε
    exact hdiv.trans_lt (half_lt_self hb)
  -- Step 3: `V_n^2 / s_n^2 → 1` in `P_n`-probability from Steps 1 & 2
  refine ⟨hs_lim, hV_prob, fun ε hε ↦ ?_⟩
  have hv_pos : 0 < (M.fisherInfo θ_star)⁻¹ := inv_pos.mpr (hEx.fisherInfo_pos θ_star hθ_star_mem)
  let v_star : ℝ := (M.fisherInfo θ_star)⁻¹
  let δ : ℝ := min (v_star / 2) (ε * v_star / 4)
  have hδ_pos : 0 < δ := by positivity
  have hs_ev : ∀ᶠ n in atTop, |(tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0 - v_star| < δ :=
    Metric.tendsto_nhds.mp hs_lim δ hδ_pos
  refine tendsto_order.mpr ⟨fun a ha ↦ .of_forall fun _ ↦ ha.trans_le ENNReal.toReal_nonneg,
    fun b hb ↦ ?_⟩
  filter_upwards [hs_ev, (hV_prob δ hδ_pos).eventually (gt_mem_nhds hb)] with n hsn hVn
  have hr_pos : 0 < tailInvSqSum n := tailInvSqSum_pos n
  have hsn_dist : |(tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0 - v_star| < δ := by
    simpa [Real.dist_eq] using hsn
  have hδ_le_v : δ ≤ v_star / 2 := min_le_left _ _
  have hδ_le_e : δ ≤ ε * v_star / 4 := min_le_right _ _
  have hs_low : v_star / 2 < (tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0 := by
    have := (abs_sub_lt_iff.mp hsn_dist).2; linarith
  have hs_pos : 0 < (arr.row n).predUncondVar 0 := by
    have h1 : 0 < tailInvSqSum n * ((tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0) :=
      mul_pos hr_pos (by linarith)
    rwa [mul_inv_cancel_left₀ hr_pos.ne'] at h1
  have hsub : {ω : arr.Ω n | ε ≤ |(arr.row n).predCondVar 0 ω / (arr.row n).predUncondVar 0 - 1|} ⊆
      {ω : arr.Ω n | δ ≤ |(tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω - v_star|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    let A_n : ℝ := (tailInvSqSum n)⁻¹ * (arr.row n).predCondVar 0 ω
    let B_n : ℝ := (tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0
    have hratio : (arr.row n).predCondVar 0 ω / (arr.row n).predUncondVar 0 = A_n / B_n := by
      dsimp only [A_n, B_n]
      field_simp [hr_pos.ne', hs_pos.ne']
    have hB_pos : 0 < B_n := by dsimp [B_n]; linarith
    have hdiff : |A_n - B_n| < 2 * δ := by
      calc |A_n - B_n| = |(A_n - v_star) - (B_n - v_star)| := by ring_nf
        _ ≤ |A_n - v_star| + |B_n - v_star| := abs_sub _ _
        _ < δ + δ := add_lt_add hlt hsn_dist
        _ = 2 * δ := by ring
    have hbound : |A_n / B_n - 1| < ε := by
      rw [div_sub_one hB_pos.ne', abs_div, abs_of_pos hB_pos, div_lt_iff₀ hB_pos]
      calc |A_n - B_n| < 2 * δ := hdiff
        _ ≤ 2 * (ε * v_star / 4) := by linarith
        _ = ε * (v_star / 2) := by ring
        _ < ε * B_n := mul_lt_mul_of_pos_left hs_low hε
    rw [hratio] at hω
    linarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans_lt hVn

/-- **Lemma C.4 (Appendix C.3, eq. `\ref{app:infin_array_as4}`)**: under Assumptions 1 and 3
(`\ref{as:bvm}`) with `θ_n → θ^*`, the infinite martingale difference array
`X_{n, j} = (n + 1 + j)⁻¹ Z_{n, j + 1}` satisfies the unconditional Lindeberg condition
`s_n^{-2} ∑'_j E[X_{n, j}^2 1_{|X_{n, j}| > ε s_n}] → 0` as `n → ∞`. -/
theorem lem_lind_bvm {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ_star : ℝ} (hBvM : SatisfiesBvMAssumption M θ_star)
    (arr : DoubleIndexedResamplingArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    let X : (n : ℕ) → ℕ → arr.Ω n → ℝ := fun n j ω ↦ (arr.row n).diffSeq (j + 1) ω
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n)⁻¹ *
        ∑' j : ℕ, ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) <
          |X n j ω'|}, X n j ω ^ 2 ∂(arr.row n).P) atTop (𝓝 0) := by
  intro X ε hε
  obtain ⟨r, hr_pos, hball_sub, _⟩ := hBvM.1
  have hθ_star_mem : θ_star ∈ M.Θ := hball_sub (Metric.mem_ball_self hr_pos)
  let v_star : ℝ := (M.fisherInfo θ_star)⁻¹
  have hv_pos : 0 < v_star := inv_pos.mpr (hEx.fisherInfo_pos θ_star hθ_star_mem)
  obtain ⟨hs_lim, _, _⟩ := lem_var_bvm hEx hBvM arr hconv
  obtain ⟨_, hui_Z2⟩ := prop_Z4_bvm hEx hBvM.2 arr hconv
  have hev_s : ∀ᶠ n in atTop, v_star / 2 ≤ (tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0 :=
    (Metric.tendsto_nhds.mp hs_lim (v_star / 2) (half_pos hv_pos)).mono fun n hn ↦ by
      have := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hn)).2; linarith
  refine tendsto_order.mpr ⟨fun a ha ↦ .of_forall fun n ↦ ?_, fun δ hδ ↦ ?_⟩
  · refine ha.trans_le (mul_nonneg (inv_nonneg.mpr ?_) (tsum_nonneg fun j ↦ ?_))
    · rw [infiniteRowUncondVar_def]; exact tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    · have hX_m : Measurable (X n j) := by
        have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
        have heq : X n j = fun ω ↦ (arr.row n).θ (j + 1) ω - (arr.row n).θ j ω := by
          ext ω; dsimp only [X]; rw [PredictiveResamplingProcess.diffSeq_def]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot
        rw [heq]
        exact (((arr.row n).stronglyMeasurable_θ (j + 1)).mono ((arr.row n).ℱ.le _)).measurable.sub
          (((arr.row n).stronglyMeasurable_θ j).mono ((arr.row n).ℱ.le _)).measurable
      exact setIntegral_nonneg_ae (measurableSet_Ioi.preimage hX_m.norm)
        (.of_forall fun _ _ ↦ sq_nonneg _)
  · let η_tol : ℝ := (δ / 2) / (2 / v_star)
    have hη_pos : 0 < η_tol := by positivity
    obtain ⟨K_ui, hK_ui_nn, hK_ui⟩ := (isUnifIntegrable_iff.mp hui_Z2).2 η_tol hη_pos
    let thr : ℝ := max (Real.sqrt K_ui) 1
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (thr ^ 2 / (ε ^ 2 * (v_star / 2)))
    filter_upwards [hev_s, eventually_ge_atTop N₀] with n hsn hkN₀
    have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
    have hs_pos : 0 < (arr.row n).predUncondVar 0 := by
      have h1 : 0 < tailInvSqSum n * ((tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0) :=
        mul_pos hr_pos' (by linarith)
      rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at h1
    have hs_eq_inf : infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n =
        (arr.row n).predUncondVar 0 := by
      have h0 : (arr.row n).predUncondVar 0 = (arr.row n).predUncondVar ((arr.row n).n + 0) := by
        rw [arr.row_n_eq_zero, Nat.zero_add]
      rw [h0, ← (arr.row n).tailUncondVar_diffSeq hEx 0,
        tailUncondVar_def, infiniteRowUncondVar_def]
      refine tsum_congr fun j ↦ ?_
      have hidx : (arr.row n).n + 1 + j = j + 1 := by rw [arr.row_n_eq_zero]; omega
      simp [X, hidx]
    rw [hs_eq_inf]
    have hs_inv_le : ((arr.row n).predUncondVar 0)⁻¹ ≤ (2 / v_star) * (tailInvSqSum n)⁻¹ := by
      have h1 : tailInvSqSum n * (v_star / 2) ≤ (arr.row n).predUncondVar 0 := by
        have := mul_le_mul_of_nonneg_left hsn hr_pos'.le
        rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at this
      calc ((arr.row n).predUncondVar 0)⁻¹
          ≤ (tailInvSqSum n * (v_star / 2))⁻¹ :=
            inv_anti₀ (mul_pos hr_pos' (half_pos hv_pos)) h1
        _ = (2 / v_star) * (tailInvSqSum n)⁻¹ := by field_simp [hr_pos'.ne', hv_pos.ne']
    have hX_meas (j : ℕ) : Measurable (X n j) := by
      have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
      have heq : X n j = fun ω ↦ (arr.row n).θ (j + 1) ω - (arr.row n).θ j ω := by
        ext ω; dsimp only [X]; rw [PredictiveResamplingProcess.diffSeq_def]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot
      rw [heq]
      exact (((arr.row n).stronglyMeasurable_θ (j + 1)).mono ((arr.row n).ℱ.le _)).measurable.sub
        (((arr.row n).stronglyMeasurable_θ j).mono ((arr.row n).ℱ.le _)).measurable
    have hterm (j : ℕ) :
        ∫ ω in {ω' | ε * Real.sqrt ((arr.row n).predUncondVar 0) < |X n j ω'|},
          X n j ω ^ 2 ∂(arr.row n).P ≤
        ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * η_tol := by
      have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
      have ha_pos : 0 < ((n + 1 + j : ℕ) : ℝ)⁻¹ := by positivity
      have hX_eq (ω : arr.Ω n) : X n j ω =
          ((n + 1 + j : ℕ) : ℝ)⁻¹ * (arr.row n).naturalGradSeq (j + 1) ω := by
        dsimp only [X]
        rw [PredictiveResamplingProcess.diffSeq_def,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
          (arr.row n).update_eq (j + 1) hgt ω, add_sub_cancel_left,
          arr.row_step_eq n (j + 1)]
        have hidx : n + (j + 1) = n + 1 + j := by omega
        simp [PredictiveResamplingProcess.naturalGradSeq_def, hidx]
      have h_ir2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum n := by
        have hlow := inv_succ_le_tailInvSqSum n
        have hge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + 1 ≤ n + 1 + j)
        calc ((n + 1 : ℕ) : ℝ)
            = ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)⁻¹ := by field_simp
          _ ≤ ((n + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum n :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hge 2) hlow
                (by positivity) (by positivity)
      have hK_lt : K_ui < ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 * (arr.row n).predUncondVar 0) := by
        have h1 : thr ^ 2 < ε ^ 2 * (v_star / 2) * (n : ℝ) := by
          have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkN₀
          have hpos : 0 < ε ^ 2 * (v_star / 2) := by positivity
          have hN₀' : thr ^ 2 < ε ^ 2 * (v_star / 2) * (N₀ : ℝ) := by
            have := (div_lt_iff₀ hpos).mp hN₀
            rwa [mul_comm] at this
          nlinarith [sq_pos_of_pos hε, half_pos hv_pos]
        have hK_le_thr : K_ui ≤ thr ^ 2 := by
          calc K_ui = Real.sqrt K_ui ^ 2 := (Real.sq_sqrt hK_ui_nn).symm
            _ ≤ thr ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
        have h_n1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
        have hs_low : tailInvSqSum n * (v_star / 2) ≤ (arr.row n).predUncondVar 0 := by
          have := mul_le_mul_of_nonneg_left hsn hr_pos'.le
          rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at this
        calc K_ui ≤ thr ^ 2 := hK_le_thr
          _ < ε ^ 2 * (v_star / 2) * (n : ℝ) := h1
          _ ≤ ε ^ 2 * (v_star / 2) * ((n + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left h_n1 (by positivity)
          _ ≤ ε ^ 2 * (v_star / 2) * (((n + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum n) :=
              mul_le_mul_of_nonneg_left h_ir2 (by positivity)
          _ = ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 * (tailInvSqSum n * (v_star / 2))) := by ring
          _ ≤ ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 * (arr.row n).predUncondVar 0) := by gcongr
      have hsub : {ω | ε * Real.sqrt ((arr.row n).predUncondVar 0) < |X n j ω|} ⊆
          {ω | K_ui < |(arr.row n).naturalGradSeq (j + 1) ω ^ 2|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [hX_eq ω, abs_mul, abs_of_pos ha_pos] at hω
        have hgt' : ε * Real.sqrt ((arr.row n).predUncondVar 0) * ((n + 1 + j : ℕ) : ℝ) <
            |(arr.row n).naturalGradSeq (j + 1) ω| := by
          have h1 := mul_lt_mul_of_pos_right hω
            (by positivity : (0 : ℝ) < ((n + 1 + j : ℕ) : ℝ))
          have hne : ((n + 1 + j : ℕ) : ℝ) ≠ 0 := by positivity
          have heq : ((n + 1 + j : ℕ) : ℝ)⁻¹ * |(arr.row n).naturalGradSeq (j + 1) ω| *
              ((n + 1 + j : ℕ) : ℝ) = |(arr.row n).naturalGradSeq (j + 1) ω| := by
            rw [mul_comm (((n + 1 + j : ℕ) : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]
          linarith
        have hsq := pow_lt_pow_left₀ hgt' (by positivity) two_ne_zero
        rw [mul_pow, mul_pow, Real.sq_sqrt hs_pos.le, sq_abs] at hsq
        rw [abs_of_nonneg (sq_nonneg _)]
        linarith
      have hle0 : (arr.row n).n ≤ j := by rw [arr.row_n_eq_zero]; exact Nat.zero_le j
      obtain ⟨hZ2_int, _⟩ := (arr.row n).integrable_and_condExp_naturalGrad_sq hEx hle0
      have hrew : (fun ω ↦ X n j ω ^ 2) =
          fun ω ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * |(arr.row n).naturalGradSeq (j + 1) ω ^ 2| := by
        ext ω; rw [hX_eq ω, mul_pow, abs_of_nonneg (sq_nonneg _)]
      rw [hrew, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmono : ∫ ω in {ω' | ε * Real.sqrt ((arr.row n).predUncondVar 0) < |X n j ω'|},
            |(arr.row n).naturalGradSeq (j + 1) ω ^ 2| ∂(arr.row n).P ≤
          ∫ ω in {ω' | K_ui < |(arr.row n).naturalGradSeq (j + 1) ω' ^ 2|},
            |(arr.row n).naturalGradSeq (j + 1) ω ^ 2| ∂(arr.row n).P :=
        setIntegral_mono_set hZ2_int.abs.integrableOn (.of_forall fun _ ↦ abs_nonneg _)
          hsub.eventuallySubset
      exact hmono.trans (hK_ui (n, j))
    have htsum_le : (∑' j : ℕ,
        ∫ ω in {ω' | ε * Real.sqrt ((arr.row n).predUncondVar 0) < |X n j ω'|},
          X n j ω ^ 2 ∂(arr.row n).P) ≤ tailInvSqSum n * η_tol := by
      have hsum_lhs : Summable (fun j : ℕ ↦
          ∫ ω in {ω' | ε * Real.sqrt ((arr.row n).predUncondVar 0) < |X n j ω'|},
            X n j ω ^ 2 ∂(arr.row n).P) :=
        Summable.of_nonneg_of_le
          (fun j ↦ setIntegral_nonneg_ae (measurableSet_Ioi.preimage (hX_meas j).norm)
            (.of_forall fun _ _ ↦ sq_nonneg _))
          hterm ((summable_tailInvSqSum n).mul_right η_tol)
      calc (∑' j : ℕ,
              ∫ ω in {ω' | ε * Real.sqrt ((arr.row n).predUncondVar 0) < |X n j ω'|},
                X n j ω ^ 2 ∂(arr.row n).P)
          ≤ ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * η_tol :=
            Summable.tsum_le_tsum hterm hsum_lhs ((summable_tailInvSqSum n).mul_right η_tol)
        _ = tailInvSqSum n * η_tol := tsum_mul_right
    calc ((arr.row n).predUncondVar 0)⁻¹ *
          ∑' j : ℕ,
            ∫ ω in {ω' | ε * Real.sqrt ((arr.row n).predUncondVar 0) < |X n j ω'|},
              X n j ω ^ 2 ∂(arr.row n).P
        ≤ ((2 / v_star) * (tailInvSqSum n)⁻¹) * (tailInvSqSum n * η_tol) :=
          mul_le_mul hs_inv_le htsum_le
            (tsum_nonneg fun j ↦ setIntegral_nonneg_ae
              (measurableSet_Ioi.preimage (hX_meas j).norm) (.of_forall fun _ _ ↦ sq_nonneg _))
            (by positivity)
      _ = δ / 2 := by
          dsimp only [η_tol]
          have h2v : (2 / v_star) ≠ 0 := by positivity
          field_simp [hr_pos'.ne', h2v, hv_pos.ne']
      _ < δ := half_lt_self hδ

/-- **Theorem 2 (`\ref{th:bvm}`, Bernstein–von Mises Theorem for Deterministic `θ_n → θ^*`)**:
under Assumptions 1 and 3 (`\ref{as:bvm}`), for any deterministic sequence `θ_n → θ^*`:
1. `s_n⁻¹ (θ_{n, ∞} - θ_n) → N(0, 1)` in distribution, and
2. `r_n⁻¹ (θ_{n, ∞} - θ_n) → N(0, ℐ(θ^*)⁻¹)` in distribution, where `r_n^2 = ∑_{i=n+1}^∞ i⁻²`. -/
theorem th_bvm {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ_star : ℝ} (hBvM : SatisfiesBvMAssumption M θ_star)
    (arr : DoubleIndexedResamplingArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    let v_star : ℝ≥0 := NNReal.mk (M.fisherInfo θ_star)⁻¹
      (inv_nonneg.mpr (hEx.fisherInfo_pos θ_star
        (hBvM.1.choose_spec.2.1 (Metric.mem_ball_self hBvM.1.choose_spec.1))).le)
    TendstoInDistribution
      (fun n ω ↦ ((arr.row n).thetaLimit ω - arr.θ_init n) /
        Real.sqrt ((arr.row n).predUncondVar 0))
      atTop (id : ℝ → ℝ) (fun n ↦ (arr.row n).P) (gaussianReal 0 1) ∧
    TendstoInDistribution
      (fun n ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ * ((arr.row n).thetaLimit ω - arr.θ_init n))
      atTop (id : ℝ → ℝ) (fun n ↦ (arr.row n).P) (gaussianReal 0 v_star) := by
  intro v_star
  obtain ⟨r, hr_pos, hball_sub, _⟩ := hBvM.1
  have hθ_star_mem : θ_star ∈ M.Θ := hball_sub (Metric.mem_ball_self hr_pos)
  have hv_pos : (0 : ℝ) < (v_star : ℝ) := inv_pos.mpr (hEx.fisherInfo_pos θ_star hθ_star_mem)
  have hmda := arr.row_infiniteMartingaleDiffArray hEx hBvM.2
  obtain ⟨hs_lim, _, hratio_prob⟩ := lem_var_bvm hEx hBvM arr hconv
  let X : (n : ℕ) → ℕ → arr.Ω n → ℝ := fun n j ω ↦ (arr.row n).diffSeq (j + 1) ω
  let S_inf : (n : ℕ) → arr.Ω n → ℝ := fun n ω ↦ (arr.row n).thetaLimit ω - arr.θ_init n
  have hS_meas (n : ℕ) : AEMeasurable (S_inf n) ((arr.row n).P) := by
    have hθlim_m : Measurable (arr.row n).thetaLimit :=
      measurable_const.add
        (Filtration.stronglyMeasurable_limitProcess.mono
          (iSup_le fun t ↦ (tailShiftFiltration (arr.row n).ℱ (arr.row n).n).le t)).measurable
    exact (hθlim_m.sub measurable_const).aemeasurable
  have hS_lim (n : ℕ) : Tendsto (fun k ↦ eLpNorm
      ((fun ω ↦ ∑ j ∈ Finset.range k, X n j ω) - S_inf n) 2 (arr.row n).P) atTop (𝓝 0) := by
    have ht := (arr.row_isTailSumMartingaleDiffSeq hEx hBvM.2 n).tendsto_tail_limitProcess 0
    refine ht.2.1.congr fun k ↦ eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)
    have heq := arr.row_thetaLimit_sub_init_eq n ω
    simp only [Pi.sub_apply, X, S_inf, heq, Nat.zero_add]
  have hs_inf_eq (n : ℕ) : infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n =
      (arr.row n).predUncondVar 0 := by
    have h0 : (arr.row n).predUncondVar 0 = (arr.row n).predUncondVar ((arr.row n).n + 0) := by
      rw [arr.row_n_eq_zero, Nat.zero_add]
    rw [h0, ← (arr.row n).tailUncondVar_diffSeq hEx 0, tailUncondVar_def, infiniteRowUncondVar_def]
    refine tsum_congr fun j ↦ ?_
    have hidx : (arr.row n).n + 1 + j = j + 1 := by rw [arr.row_n_eq_zero]; omega
    simp [X, hidx]
  have hs_pos : ∀ᶠ n in atTop, 0 < infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n := by
    filter_upwards [Metric.tendsto_nhds.mp hs_lim ((v_star : ℝ) / 2) (half_pos hv_pos)] with n hn
    rw [hs_inf_eq n]
    have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
    have h1 : (v_star : ℝ) / 2 < (tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0 := by
      have hsub := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hn)).2
      simp only [v_star, NNReal.coe_mk] at hsub ⊢
      linarith
    have h2 : 0 < tailInvSqSum n * ((tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0) :=
      mul_pos hr_pos' (by linarith)
    rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at h2
  have hV_prob_inf : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      ((arr.row n).P).real {ω | ε ≤
        |infiniteRowPredictableQuadVar X (fun m ↦ (arr.row m).ℱ) (fun m ↦ (arr.row m).P) n ω /
          infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n - (1 : ℝ≥0)|}) atTop (𝓝 0) := by
    intro ε hε
    refine (hratio_prob ε hε).congr fun n ↦ ?_
    rw [hs_inf_eq n]
    have hV_ae : infiniteRowPredictableQuadVar X (fun m ↦ (arr.row m).ℱ)
        (fun m ↦ (arr.row m).P) n =ᵐ[(arr.row n).P] (arr.row n).predCondVar 0 := by
      have h_lhs : infiniteRowPredictableQuadVar X (fun m ↦ (arr.row m).ℱ)
          (fun m ↦ (arr.row m).P) n =
          tailPredictableQuadVar (fun j ω ↦ (arr.row n).diffSeq ((arr.row n).n + 1 + j) ω)
            (tailShiftFiltration (arr.row n).ℱ (arr.row n).n) (arr.row n).P 0 := by
        ext ω
        rw [infiniteRowPredictableQuadVar_def, tailPredictableQuadVar_def]
        refine tsum_congr fun j ↦ ?_
        have hidx : (arr.row n).n + 1 + j = j + 1 := by rw [arr.row_n_eq_zero]; omega
        have hf : (arr.row n).ℱ j = tailShiftFiltration (arr.row n).ℱ (arr.row n).n j := by
          rw [tailShiftFiltration_apply, arr.row_n_eq_zero, Nat.zero_add]
        simp [X, hidx, hf]
      have h_rhs : (arr.row n).predCondVar ((arr.row n).n + 0) = (arr.row n).predCondVar 0 := by
        rw [arr.row_n_eq_zero, Nat.zero_add]
      rw [h_lhs, ← h_rhs]
      exact (arr.row n).tailPredictableQuadVar_diffSeq hEx 0
    simp only [NNReal.coe_one, Measure.real]
    exact congrArg ENNReal.toReal (measure_congr (hV_ae.mono fun ω hω ↦ by simp [hω]))
  have hclt_s := hmda.tendstoInDistribution_div_sqrt_of_uncondLindeberg hS_meas hS_lim hs_pos
    hV_prob_inf (fun ε hε ↦ lem_lind_bvm hEx hBvM arr hconv ε hε)
    (HasLaw.id (μ := gaussianReal 0 1))
  have hclt_s' : TendstoInDistribution
      (fun n ω ↦ ((arr.row n).thetaLimit ω - arr.θ_init n) /
        Real.sqrt ((arr.row n).predUncondVar 0))
      atTop (id : ℝ → ℝ) (fun n ↦ (arr.row n).P) (gaussianReal 0 1) := by
    refine hclt_s.congr' (fun n ↦ ?_) (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    · have hθlim_m : Measurable (arr.row n).thetaLimit :=
        measurable_const.add
          (Filtration.stronglyMeasurable_limitProcess.mono
            (iSup_le fun t ↦ (tailShiftFiltration (arr.row n).ℱ (arr.row n).n).le t)).measurable
      exact ((hθlim_m.sub measurable_const).div_const _).aemeasurable
    · dsimp only [S_inf]; rw [hs_inf_eq n]
  let c : ℕ → ℝ := fun n ↦ Real.sqrt ((tailInvSqSum n)⁻¹ * (arr.row n).predUncondVar 0)
  let d : ℕ → ℝ := fun n ↦ (c n)⁻¹
  have hc_lim : Tendsto c atTop (𝓝 (Real.sqrt (v_star : ℝ))) :=
    (Real.continuous_sqrt.tendsto (v_star : ℝ)).comp hs_lim
  have hc_pos : 0 < Real.sqrt (v_star : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hd_lim : Tendsto d atTop (𝓝 (Real.sqrt (v_star : ℝ))⁻¹) :=
    hc_lim.inv₀ hc_pos.ne'
  have hd_pos : 0 < (Real.sqrt (v_star : ℝ))⁻¹ := inv_pos.mpr hc_pos
  have hd_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      ((arr.row n).P).real {ω | ε ≤ |d n - (Real.sqrt (v_star : ℝ))⁻¹|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr'
      (((Metric.tendsto_nhds.mp hd_lim) ε hε).mono fun n hn ↦ ?_)
    have hemp : {ω : arr.Ω n | ε ≤ |d n - (Real.sqrt (v_star : ℝ))⁻¹|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simpa [Real.dist_eq] using hn
    dsimp only; rw [hemp, measureReal_empty]
  let d_sq : ℝ≥0 := NNReal.mk (((Real.sqrt (v_star : ℝ))⁻¹) ^ 2) (sq_nonneg _)
  have hlaw_y : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ((1 : ℝ≥0) / d_sq))
      (gaussianReal 0 v_star) := by
    have hv_eq : (1 : ℝ≥0) / d_sq = v_star := by
      apply NNReal.coe_injective
      rw [NNReal.coe_div, NNReal.coe_one]
      simp only [d_sq, NNReal.coe_mk, inv_pow, Real.sq_sqrt v_star.coe_nonneg, one_div, inv_inv]
    rw [hv_eq]
    exact HasLaw.id
  have hdiv := ProbabilityTheory.TendstoInDistribution.add_div_gaussianReal_of_tendstoInMeasure
    hclt_s' (W := fun _ _ ↦ (0 : ℝ)) (D := fun n _ ↦ d n)
    (HasLaw.id (μ := gaussianReal 0 1)) hd_pos.ne'
    (fun _ ↦ aemeasurable_const)
    (fun ε hε ↦ tendsto_const_nhds.congr fun n ↦ by
      have hemp : {ω : arr.Ω n | ε ≤ |(0 : ℝ)|} = ∅ := by
        ext ω; simp [not_le_of_gt hε]
      rw [hemp, measureReal_empty])
    (fun _ ↦ aemeasurable_const) hd_prob hlaw_y
  have heq_ev : ∀ᶠ n in atTop,
      (fun ω ↦ (((arr.row n).thetaLimit ω - arr.θ_init n) /
        Real.sqrt ((arr.row n).predUncondVar 0) + 0) / d n) =
      (fun ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ * ((arr.row n).thetaLimit ω - arr.θ_init n)) := by
    filter_upwards [hs_pos] with n hsn
    rw [hs_inf_eq n] at hsn
    ext ω
    have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
    dsimp only [d, c]
    rw [add_zero, div_inv_eq_mul, Real.sqrt_mul (inv_nonneg.mpr hr_pos'.le), Real.sqrt_inv]
    have hsqrt_s : Real.sqrt ((arr.row n).predUncondVar 0) ≠ 0 := (Real.sqrt_pos.mpr hsn).ne'
    field_simp [hsqrt_s]
  refine ⟨hclt_s', hdiv.congr' (fun n ↦ ?_)
    (heq_ev.mono fun n hn ↦ Eventually.of_forall fun ω ↦ congrFun hn ω)
    (Eventually.of_forall fun _ ↦ rfl)⟩
  have hθlim_m : Measurable (arr.row n).thetaLimit :=
    measurable_const.add
      (Filtration.stronglyMeasurable_limitProcess.mono
        (iSup_le fun t ↦ (tailShiftFiltration (arr.row n).ℱ (arr.row n).n).le t)).measurable
  exact (measurable_const.mul (hθlim_m.sub measurable_const)).aemeasurable

/-- **Theorem 3 (`\ref{th:bvm_as}`, Almost-Sure Bernstein–von Mises Theorem)**: if `θ_hat_n` is a
strongly consistent estimator of `θ^*` (`θ_hat_n → θ^*` `P^*`-almost surely), then `P^*`-almost
surely the conditional martingale posterior distribution satisfies
`r_n⁻¹ (θ_{n, ∞} - θ_n) → N(0, ℐ(θ^*)⁻¹)` in distribution as `n → ∞`. -/
theorem th_bvm_as {𝒴 Ω_obs : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω_obs]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ_star : ℝ} (hBvM : SatisfiesBvMAssumption M θ_star)
    {P_obs : Measure Ω_obs} {θ_hat : ℕ → Ω_obs → ℝ}
    (h_cons : ∀ᵐ ω_obs ∂P_obs, Tendsto (fun n ↦ θ_hat n ω_obs) atTop (𝓝 θ_star))
    (arr : Ω_obs → DoubleIndexedResamplingArray M)
    (h_init : ∀ ω_obs n, (arr ω_obs).θ_init n = θ_hat n ω_obs) :
    let v_star : ℝ≥0 := NNReal.mk (M.fisherInfo θ_star)⁻¹
      (inv_nonneg.mpr (hEx.fisherInfo_pos θ_star
        (hBvM.1.choose_spec.2.1 (Metric.mem_ball_self hBvM.1.choose_spec.1))).le)
    ∀ᵐ ω_obs ∂P_obs,
      TendstoInDistribution
        (fun n ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ *
          (((arr ω_obs).row n).thetaLimit ω - θ_hat n ω_obs))
        atTop (id : ℝ → ℝ) (fun n ↦ ((arr ω_obs).row n).P) (gaussianReal 0 v_star) := by
  intro v_star
  filter_upwards [h_cons] with ω_obs hω
  have hconv : Tendsto (arr ω_obs).θ_init atTop (𝓝 θ_star) := by
    convert hω using 1; ext n; exact h_init ω_obs n
  have h2 := (th_bvm hEx hBvM (arr ω_obs) hconv).2
  convert h2 using 2 with n ω
  rw [h_init ω_obs n]

end BvMCLTMain

end Papers.arxiv_2410_17692
