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

public import Papers.arxiv_2410_17692.MultivariateBvM

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Multivariate Bernstein–von Mises Theorem (`Theorem 5`, `\ref{th:bvm_as_mv}`)

This module proves the Cramér–Wold multivariate Bernstein–von Mises corollary
(`\ref{app:th:bvm_as_mv_cw}`) and the multivariate Bernstein–von Mises theorem (`Theorem 5`,
`\ref{th:bvm_as_mv}`) from Section 5.1 and Appendix F.3 of Fong & Yiu (`arXiv:2410.17692`).
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17692

section MultivariateBvMMain

private noncomputable def bvmQuadForm {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : MultivariateParametricModel p 𝒴) (t : EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  t.ofLp ⬝ᵥ ((M.fisherInfo θ)⁻¹).mulVec t.ofLp

private lemma measurable_bvmQuadForm {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hF_meas : Measurable M.fisherInfo)
    (t : EuclideanSpace ℝ (Fin p)) :
    Measurable (bvmQuadForm M t) := by
  change Measurable (fun θ ↦ ∑ a : Fin p, t.ofLp a *
    ∑ b : Fin p, (M.fisherInfo θ)⁻¹ a b * t.ofLp b)
  refine Finset.measurable_sum _ fun a _ ↦ measurable_const.mul
    (Finset.measurable_sum _ fun b _ ↦ Measurable.mul ?_ measurable_const)
  exact ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
    (TauCeti.measurable_matrix_inv.comp hF_meas)))

private lemma tsum_weighted_abs_le {w d : ℕ → ℝ} {c : ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w) (hd_le : ∀ j, |d j| ≤ c) :
    |∑' j, w j * d j| ≤ (∑' j, w j) * c := by
  have hc_nn : 0 ≤ c := (abs_nonneg (d 0)).trans (hd_le 0)
  have hsum_abs : Summable (fun j ↦ w j * |d j|) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nn j) (abs_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_left (hd_le j) (hw_nn j)) (hw_sum.mul_right c)
  have hsum_norm : Summable (fun j ↦ |w j * d j|) :=
    hsum_abs.congr fun j ↦ by rw [abs_mul, abs_of_nonneg (hw_nn j)]
  have hsum_d : Summable (fun j ↦ w j * d j) := hsum_norm.of_abs
  have habs_le : |∑' j, w j * d j| ≤ ∑' j, |w j * d j| :=
    abs_le.mpr ⟨by
      simpa only [tsum_neg] using
        Summable.tsum_le_tsum (fun j ↦ neg_abs_le _) hsum_norm.neg hsum_d,
      Summable.tsum_le_tsum (fun j ↦ le_abs_self _) hsum_d hsum_norm⟩
  calc |∑' j, w j * d j|
      ≤ ∑' j, |w j * d j| := habs_le
    _ = ∑' j, w j * |d j| :=
        tsum_congr fun j ↦ by rw [abs_mul, abs_of_nonneg (hw_nn j)]
    _ ≤ ∑' j, w j * c :=
        hsum_abs.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hd_le j) (hw_nn j))
          (hw_sum.mul_right c)
    _ = (∑' j, w j) * c := tsum_mul_right

private lemma row_inner_diffSeq_succ_eq {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (arr : DoubleIndexedMultivariateArray M)
    (t : EuclideanSpace ℝ (Fin p)) (n j : ℕ) (ω : arr.Ω n) :
    ⟪t, (arr.row n).diffSeq (j + 1) ω⟫ =
      ((n + 1 + j : ℕ) : ℝ)⁻¹ * ⟪t, (arr.row n).naturalGradSeq (j + 1) ω⟫ := by
  have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
  rw [MultivariateResamplingProcess.diffSeq_def, MultivariateResamplingProcess.naturalGradSeq_def,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
    (arr.row n).update_eq (j + 1) hgt ω, add_sub_cancel_left, Nat.add_sub_cancel,
    real_inner_smul_right, arr.row_step_eq n (j + 1)]
  have hidx : n + (j + 1) = n + 1 + j := by omega
  rw [hidx]

private lemma mv_bvm_uncondVar_ratio_tendsto {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ_star : EuclideanSpace ℝ (Fin p)} (hBvM : SatisfiesBvMMv M θ_star)
    (arr : DoubleIndexedMultivariateArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star))
    {t : EuclideanSpace ℝ (Fin p)}
    (hv_pos : 0 < bvmQuadForm M t θ_star) :
    let X : (n : ℕ) → ℕ → arr.Ω n → ℝ := fun n j ω ↦ ⟪t, (arr.row n).diffSeq (j + 1) ω⟫
    Tendsto (fun n : ℕ ↦
      (tailInvSqSum n)⁻¹ * infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n)
      atTop (𝓝 (bvmQuadForm M t θ_star)) ∧
    (∀ᶠ n in atTop, 0 < infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : ℕ,
      ∫ ω, |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ∂(arr.row n).P < ε) := by
  intro X
  obtain ⟨r, hr_pos, hball_sub, hC1⟩ := hBvM.1
  have hg_c1 : ContDiffOn ℝ 1 (bvmQuadForm M t) (Metric.ball θ_star r) := by
    change ContDiffOn ℝ 1 (fun θ ↦ ∑ j : Fin p, t.ofLp j *
      ∑ k : Fin p, (M.fisherInfo θ)⁻¹ j k * t.ofLp k) (Metric.ball θ_star r)
    refine ContDiffOn.sum fun j _ ↦ ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun k _ ↦ ?_)
    exact (hC1 j k).mul contDiffOn_const
  have hcb_sub : Metric.closedBall θ_star (r / 2) ⊆ Metric.ball θ_star r :=
    Metric.closedBall_subset_ball (half_lt_self hr_pos)
  obtain ⟨K_lip, hK_lip⟩ :=
    (hg_c1.mono hcb_sub).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall θ_star (r / 2)) (isCompact_closedBall θ_star (r / 2))
  obtain ⟨_, hui_all⟩ := prop_Z4_mv_bvm hEx hBvM.2 arr hconv
  obtain ⟨K_ui, _, hK_ui_bdd⟩ := (hui_all t).2.sup_integral_abs_le_prob
  obtain ⟨_, hprob_small⟩ := lem_L2_mv_bvm hEx hBvM.2 arr hconv
  have hg_meas (n j : ℕ) : Measurable (fun ω ↦ bvmQuadForm M t ((arr.row n).θ j ω)) :=
    (measurable_bvmQuadForm (arr.row n).measurable_fisherInfo t).comp
      (((arr.row n).stronglyMeasurable_θ j).mono ((arr.row n).ℱ.le j)).measurable
  have hg_diff_lim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : ℕ,
      ∫ ω, |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ∂(arr.row n).P < ε := by
    intro ε hε
    let δ₁ : ℝ := min (r / 2) (ε / (3 * (↑K_lip + 1)))
    have hδ₁_pos : 0 < δ₁ := by positivity
    obtain ⟨K_trunc, _, hK_trunc⟩ :=
      (isUnifIntegrable_iff.mp (hui_all t).2).2 (ε / 3) (by positivity)
    let M_b : ℝ := K_trunc + |bvmQuadForm M t θ_star|
    have hM_b_pos : 0 < M_b := by positivity
    let δ₂ : ℝ := min δ₁ (ε / (3 * M_b))
    have hδ₂_pos : 0 < δ₂ := by positivity
    filter_upwards [hprob_small δ₂ hδ₂_pos] with n hn j
    let A : Set (arr.Ω n) := {ω | ‖(arr.row n).θ j ω - θ_star‖ < δ₂}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt
        ((((arr.row n).stronglyMeasurable_θ j).mono ((arr.row n).ℱ.le j)).measurable.sub
          measurable_const).norm measurable_const
    have hdiff_int : Integrable
        (fun ω ↦ |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star|) (arr.row n).P :=
      (((isUnifIntegrable_iff.mp (hui_all t).2).1 (n, j)).sub (integrable_const _)).norm
    rw [← integral_add_compl hA_meas hdiff_int]
    have h_on_A : ∫ ω in A,
        |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ∂(arr.row n).P ≤ ε / 3 := by
      have hpt : ∀ ω ∈ A,
          |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ≤ ↑K_lip * δ₁ := by
        intro ω hω
        have hdist : dist ((arr.row n).θ j ω) θ_star ≤ r / 2 := by
          rw [dist_eq_norm]
          exact le_trans (le_of_lt hω) (le_trans (min_le_left _ _) (min_le_left _ _))
        have hlip := hK_lip.dist_le_mul ((arr.row n).θ j ω)
          (Metric.mem_closedBall.mpr hdist) θ_star (Metric.mem_closedBall_self (by positivity))
        rw [Real.dist_eq] at hlip
        refine hlip.trans (mul_le_mul_of_nonneg_left ?_ K_lip.coe_nonneg)
        exact le_trans (le_of_lt hω) (min_le_left _ _)
      have hA_le_one : ((arr.row n).P).real A ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      calc ∫ ω in A, |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ∂(arr.row n).P
          ≤ ∫ _ in A, (↑K_lip * δ₁) ∂(arr.row n).P :=
            setIntegral_mono_on hdiff_int.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _)) hA_meas hpt
        _ = ((arr.row n).P).real A * (↑K_lip * δ₁) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ 1 * (↑K_lip * (ε / (3 * (↑K_lip + 1)))) :=
            mul_le_mul hA_le_one
              (mul_le_mul_of_nonneg_left (min_le_right _ _) K_lip.coe_nonneg)
              (by positivity) zero_le_one
        _ ≤ ε / 3 := by
            have hK1 : (↑K_lip : ℝ) ≤ ↑K_lip + 1 := by linarith
            calc 1 * (↑K_lip * (ε / (3 * (↑K_lip + 1))))
                = ↑K_lip * (ε / (3 * (↑K_lip + 1))) := one_mul _
              _ ≤ (↑K_lip + 1) * (ε / (3 * (↑K_lip + 1))) :=
                  mul_le_mul_of_nonneg_right hK1 (by positivity)
              _ = ε / 3 := by field_simp [(by positivity : (↑K_lip : ℝ) + 1 ≠ 0)]
    have h_on_Ac : ∫ ω in Aᶜ,
        |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ∂(arr.row n).P <
        2 * ε / 3 := by
      let B_set : Set (arr.Ω n) := {ω | K_trunc < |bvmQuadForm M t ((arr.row n).θ j ω)|}
      have hB_meas : MeasurableSet B_set :=
        measurableSet_lt measurable_const (hg_meas n j).norm
      have hAc_sub : Aᶜ ⊆ {ω | δ₂ ≤ ‖(arr.row n).θ j ω - θ_star‖} := by
        intro ω hω; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢; exact hω
      have hAc_meas : ((arr.row n).P).real Aᶜ < ε / (3 * M_b) :=
        lt_of_le_of_lt (measureReal_mono hAc_sub)
          (lt_of_lt_of_le (hn j) (min_le_right _ _))
      have hsplit_Ac :
          ∫ ω in Aᶜ, |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ∂(arr.row n).P ≤
            ∫ ω in Aᶜ ∩ B_set, |bvmQuadForm M t ((arr.row n).θ j ω)| ∂(arr.row n).P +
            ∫ ω in Aᶜ, M_b ∂(arr.row n).P := by
        have htri : ∀ ω ∈ Aᶜ,
            |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ≤
              (if ω ∈ B_set then |bvmQuadForm M t ((arr.row n).θ j ω)| else 0) + M_b := by
          intro ω _
          have h1 : |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ≤
              |bvmQuadForm M t ((arr.row n).θ j ω)| + |bvmQuadForm M t θ_star| :=
            abs_sub _ _
          by_cases hωB : ω ∈ B_set
          · simp only [hωB, ↓reduceIte, M_b]
            linarith [abs_nonneg (bvmQuadForm M t θ_star), (by positivity : 0 ≤ K_trunc)]
          · simp only [B_set, Set.mem_ofPred_eq, not_lt] at hωB
            simp only [B_set, Set.mem_ofPred_eq, not_lt.mpr hωB, ite_false, zero_add, M_b]
            linarith
        have hind_int : Integrable
            (fun ω ↦ if ω ∈ B_set then |bvmQuadForm M t ((arr.row n).θ j ω)| else 0)
            (arr.row n).P :=
          ((isUnifIntegrable_iff.mp (hui_all t).2).1 (n, j)).norm.indicator hB_meas
        calc ∫ ω in Aᶜ,
              |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| ∂(arr.row n).P
            ≤ ∫ ω in Aᶜ, ((if ω ∈ B_set then |bvmQuadForm M t ((arr.row n).θ j ω)| else 0) + M_b)
                ∂(arr.row n).P :=
              setIntegral_mono_on hdiff_int.integrableOn
                (hind_int.add (integrable_const _)).integrableOn hA_meas.compl htri
          _ = ∫ ω in Aᶜ, (if ω ∈ B_set then |bvmQuadForm M t ((arr.row n).θ j ω)| else 0)
                ∂(arr.row n).P +
              ∫ _ in Aᶜ, M_b ∂(arr.row n).P :=
              integral_add hind_int.integrableOn (integrable_const _).integrableOn
          _ = ∫ ω in Aᶜ ∩ B_set, |bvmQuadForm M t ((arr.row n).θ j ω)| ∂(arr.row n).P +
              ∫ _ in Aᶜ, M_b ∂(arr.row n).P := by
              rw [← setIntegral_indicator hB_meas]
              congr 1
      have hB_le : ∫ ω in Aᶜ ∩ B_set,
          |bvmQuadForm M t ((arr.row n).θ j ω)| ∂(arr.row n).P ≤ ε / 3 :=
        (setIntegral_mono_set ((isUnifIntegrable_iff.mp (hui_all t).2).1 (n, j)).norm.integrableOn
          (.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall Set.inter_subset_right)).trans
          (hK_trunc (n, j))
      have hM_le : ∫ _ in Aᶜ, M_b ∂(arr.row n).P < ε / 3 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
        calc ((arr.row n).P).real Aᶜ * M_b
            < (ε / (3 * M_b)) * M_b := mul_lt_mul_of_pos_right hAc_meas hM_b_pos
          _ = ε / 3 := by field_simp [hM_b_pos.ne']
      linarith
    linarith
  have hg_nonneg (n j : ℕ) (ω : arr.Ω n) : 0 ≤ bvmQuadForm M t ((arr.row n).θ j ω) := by
    dsimp only [bvmQuadForm]
    simpa only [star_trivial] using
      (hEx.fisherInfo_posDef _ ((arr.row n).θ_mem _ ω)).inv.posSemidef.dotProduct_mulVec_nonneg
        t.ofLp
  have hs_ratio : Tendsto (fun n : ℕ ↦
      (tailInvSqSum n)⁻¹ * infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n)
      atTop (𝓝 (bvmQuadForm M t θ_star)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hg_diff_lim (ε / 2) (half_pos hε)] with n hn
    have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
    have hs_eq : infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n =
        ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
          ∫ ω, bvmQuadForm M t ((arr.row n).θ j ω) ∂(arr.row n).P := by
      rw [infiniteRowUncondVar_def]
      refine tsum_congr fun j ↦ ?_
      have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
      have hfn : (fun ω ↦ X n j ω ^ 2) =
          fun ω ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * ⟪t, (arr.row n).naturalGradSeq (j + 1) ω⟫ ^ 2 := by
        ext ω
        dsimp only [X]
        rw [MultivariateResamplingProcess.diffSeq_def,
          MultivariateResamplingProcess.naturalGradSeq_def,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
          (arr.row n).update_eq (j + 1) hgt ω, add_sub_cancel_left, Nat.add_sub_cancel,
          real_inner_smul_right, arr.row_step_eq n (j + 1), mul_pow]
        have hidx : n + (j + 1) = n + 1 + j := by omega
        rw [hidx]
      have hle : (arr.row n).n ≤ j := by rw [arr.row_n_eq_zero]; exact Nat.zero_le _
      obtain ⟨_, hce⟩ := (arr.row n).integrable_and_condExp_inner_naturalGrad_sq hEx hle t
      rw [hfn, integral_const_mul, ← integral_condExp ((arr.row n).ℱ.le j), integral_congr_ae hce]
      rfl
    have hsum_g : Summable (fun j : ℕ ↦
        ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
          ∫ ω, bvmQuadForm M t ((arr.row n).θ j ω) ∂(arr.row n).P) :=
      Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (sq_nonneg _) (integral_nonneg (hg_nonneg n j)))
        (fun j ↦ mul_le_mul_of_nonneg_left (by
          have h1 := hK_ui_bdd (n, j)
          have habs : (fun ω ↦ |t.ofLp ⬝ᵥ
              (M.fisherInfo ((arr.row n).θ j ω))⁻¹ *ᵥ t.ofLp|) =
              fun ω ↦ t.ofLp ⬝ᵥ (M.fisherInfo ((arr.row n).θ j ω))⁻¹ *ᵥ t.ofLp :=
            funext fun ω ↦ abs_of_nonneg (hg_nonneg n j ω)
          dsimp only [bvmQuadForm]; rwa [habs] at h1) (sq_nonneg _))
        ((summable_tailInvSqSum n).mul_right K_ui)
    have hdiff_eq : (tailInvSqSum n)⁻¹ * infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n -
        bvmQuadForm M t θ_star =
        (tailInvSqSum n)⁻¹ * ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
          (∫ ω, bvmQuadForm M t ((arr.row n).θ j ω) ∂(arr.row n).P - bvmQuadForm M t θ_star) := by
      rw [hs_eq]
      have hconst : bvmQuadForm M t θ_star =
          (tailInvSqSum n)⁻¹ * ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * bvmQuadForm M t θ_star := by
        rw [tsum_mul_right]
        exact (inv_mul_cancel_left₀ hr_pos'.ne' _).symm
      conv_lhs => rw [hconst]
      rw [← mul_sub,
        ← hsum_g.tsum_sub ((summable_tailInvSqSum n).mul_right (bvmQuadForm M t θ_star))]
      congr 1; refine tsum_congr fun j ↦ by ring
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hr_pos')]
    have hint_sub (j : ℕ) :
        |∫ ω, bvmQuadForm M t ((arr.row n).θ j ω) ∂(arr.row n).P - bvmQuadForm M t θ_star| ≤
          ε / 2 := by
      have h1 : ∫ ω, bvmQuadForm M t ((arr.row n).θ j ω) ∂(arr.row n).P - bvmQuadForm M t θ_star =
          ∫ ω, (bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star) ∂(arr.row n).P := by
        dsimp only [bvmQuadForm]
        rw [integral_sub ((isUnifIntegrable_iff.mp (hui_all t).2).1 (n, j)) (integrable_const _),
          integral_const, probReal_univ, one_smul]
      rw [h1]
      exact abs_integral_le_integral_abs.trans (hn j).le
    let w_n : ℕ → ℝ := fun j ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2
    let d_j : ℕ → ℝ := fun j ↦
      ∫ ω, bvmQuadForm M t ((arr.row n).θ j ω) ∂(arr.row n).P - bvmQuadForm M t θ_star
    have hsum_abs : Summable (fun j : ℕ ↦ w_n j * |d_j j|) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun j ↦ mul_le_mul_of_nonneg_left (hint_sub j) (sq_nonneg _))
        ((summable_tailInvSqSum n).mul_right (ε / 2))
    have habs_le : |∑' j : ℕ, w_n j * d_j j| ≤ tailInvSqSum n * (ε / 2) :=
      tsum_weighted_abs_le (fun _ ↦ sq_nonneg _) (summable_tailInvSqSum n) hint_sub
    calc (tailInvSqSum n)⁻¹ * |∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
            (∫ ω, bvmQuadForm M t ((arr.row n).θ j ω) ∂(arr.row n).P - bvmQuadForm M t θ_star)|
        ≤ (tailInvSqSum n)⁻¹ * (tailInvSqSum n * (ε / 2)) :=
          mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr hr_pos'.le)
      _ = ε / 2 := inv_mul_cancel_left₀ hr_pos'.ne' (ε / 2)
      _ < ε := half_lt_self hε
  refine ⟨hs_ratio, ?_, hg_diff_lim⟩
  filter_upwards [Metric.tendsto_nhds.mp hs_ratio (bvmQuadForm M t θ_star / 2)
    (half_pos hv_pos)] with n hn
  have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
  have h1 : bvmQuadForm M t θ_star / 2 <
      (tailInvSqSum n)⁻¹ * infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n := by
    have hsub := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hn)).2
    linarith
  have h2 : 0 <
      tailInvSqSum n * ((tailInvSqSum n)⁻¹ * infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) :=
    mul_pos hr_pos' (by linarith)
  rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at h2

private lemma weighted_tsum_abs_diff_le {w a b : ℕ → ℝ} {c η_tol : ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (hsum1 : Summable fun j ↦ w j * |a j - c|)
    (ha_sum : Summable fun j ↦ w j * a j)
    (hb_sum : Summable fun j ↦ w j * b j)
    (hb_close : ∀ j, |b j - c| ≤ η_tol) :
    |(∑' j, w j * a j) - (∑' j, w j * b j)| ≤
      (∑' j, w j * |a j - c|) + (∑' j, w j) * η_tol := by
  have hsub : (∑' j, w j * a j) - (∑' j, w j * b j) = ∑' j, w j * (a j - b j) := by
    rw [← ha_sum.tsum_sub hb_sum]
    exact tsum_congr fun j ↦ by ring
  have hterm (j : ℕ) : |w j * (a j - b j)| ≤ w j * |a j - c| + w j * η_tol := by
    rw [abs_mul, abs_of_nonneg (hw_nn j)]
    have htri : |a j - b j| ≤ |a j - c| + |b j - c| := by
      have := abs_sub_le (a j) c (b j)
      rwa [abs_sub_comm c] at this
    nlinarith [hw_nn j, hb_close j]
  have habs_sum : Summable fun j ↦ |w j * (a j - b j)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm (hsum1.add (hw_sum.mul_right η_tol))
  have hdiff_sum : Summable fun j ↦ w j * (a j - b j) := habs_sum.of_abs
  have habs_le : |∑' j, w j * (a j - b j)| ≤ ∑' j, |w j * (a j - b j)| :=
    abs_le.mpr ⟨by
      simpa only [tsum_neg] using
        Summable.tsum_le_tsum (fun j ↦ neg_abs_le _) habs_sum.neg hdiff_sum,
      Summable.tsum_le_tsum (fun j ↦ le_abs_self _) hdiff_sum habs_sum⟩
  rw [hsub]
  calc |∑' j, w j * (a j - b j)|
      ≤ ∑' j, |w j * (a j - b j)| := habs_le
    _ ≤ ∑' j, (w j * |a j - c| + w j * η_tol) :=
        Summable.tsum_le_tsum hterm habs_sum (hsum1.add (hw_sum.mul_right η_tol))
    _ = (∑' j, w j * |a j - c|) + (∑' j, w j) * η_tol := by
        rw [hsum1.tsum_add (hw_sum.mul_right η_tol), tsum_mul_right]

private lemma mv_bvm_condVar_ratio_tendstoInMeasure {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ_star : EuclideanSpace ℝ (Fin p)} (hBvM : SatisfiesBvMMv M θ_star)
    (arr : DoubleIndexedMultivariateArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star))
    {t : EuclideanSpace ℝ (Fin p)}
    (hv_pos : 0 < bvmQuadForm M t θ_star) :
    let X : (n : ℕ) → ℕ → arr.Ω n → ℝ := fun n j ω ↦ ⟪t, (arr.row n).diffSeq (j + 1) ω⟫
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      ((arr.row n).P).real {ω | ε ≤
        |infiniteRowPredictableQuadVar X (fun m ↦ (arr.row m).ℱ) (fun m ↦ (arr.row m).P) n ω /
          infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n - (1 : ℝ≥0)|}) atTop (𝓝 0) := by
  intro X ε hε
  obtain ⟨_, hui_all⟩ := prop_Z4_mv_bvm hEx hBvM.2 arr hconv
  obtain ⟨K_ui, _, hK_ui_bdd⟩ := (hui_all t).2.sup_integral_abs_le_prob
  obtain ⟨hs_ratio, hs_pos, hg_diff_lim⟩ :=
    mv_bvm_uncondVar_ratio_tendsto hEx hBvM arr hconv hv_pos
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η_tol : ℝ := (δ / 4) * (ε * (bvmQuadForm M t θ_star / 2))
  have hη_pos : 0 < η_tol := by positivity
  filter_upwards [hs_pos, Metric.tendsto_nhds.mp hs_ratio (bvmQuadForm M t θ_star / 2)
    (half_pos hv_pos), hg_diff_lim η_tol hη_pos] with n hsn hs_close hg_close
  have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
  have hs_low : bvmQuadForm M t θ_star / 2 ≤
      (tailInvSqSum n)⁻¹ * infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n := by
    have hsub := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hs_close)).2
    linarith
  have hV_eq : infiniteRowPredictableQuadVar X (fun m ↦ (arr.row m).ℱ) (fun m ↦ (arr.row m).P) n =ᵐ[
      (arr.row n).P] fun ω ↦
        ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * bvmQuadForm M t ((arr.row n).θ j ω) := by
    have hterm (j : ℕ) :
        (arr.row n).P[fun ω' ↦ X n j ω' ^ 2 | (arr.row n).ℱ j] =ᵐ[(arr.row n).P]
          fun ω ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * bvmQuadForm M t ((arr.row n).θ j ω) := by
      have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
      have hfn : (fun ω' ↦ X n j ω' ^ 2) =
          ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 •
            fun ω' ↦ ⟪t, (arr.row n).naturalGradSeq (j + 1) ω'⟫ ^ 2 := by
        ext ω'; dsimp only [X]
        rw [MultivariateResamplingProcess.diffSeq_def,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
          (arr.row n).update_eq (j + 1) hgt ω', add_sub_cancel_left, real_inner_smul_right,
          arr.row_step_eq n (j + 1), mul_pow]
        have hidx : n + (j + 1) = n + 1 + j := by omega
        rw [hidx]; rfl
      have hle : (arr.row n).n ≤ j := by rw [arr.row_n_eq_zero]; exact Nat.zero_le _
      obtain ⟨_, hce⟩ := (arr.row n).integrable_and_condExp_inner_naturalGrad_sq hEx hle t
      rw [hfn]
      filter_upwards [condExp_smul (((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2)
        (fun ω' ↦ ⟪t, (arr.row n).naturalGradSeq (j + 1) ω'⟫ ^ 2) ((arr.row n).ℱ j),
        hce] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]
      rfl
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    rw [infiniteRowPredictableQuadVar_def]; exact tsum_congr hω
  let w : ℕ → ℝ := fun j ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2
  have hw_nn (j : ℕ) : 0 ≤ w j := sq_nonneg _
  have hw_sum : Summable w := summable_tailInvSqSum n
  have hV_meas_j (j : ℕ) : Measurable (fun ω ↦ bvmQuadForm M t ((arr.row n).θ j ω)) :=
    (measurable_bvmQuadForm (arr.row n).measurable_fisherInfo t).comp
      (((arr.row n).stronglyMeasurable_θ j).mono ((arr.row n).ℱ.le j)).measurable
  have hV_meas : Measurable (fun ω ↦ ∑' j : ℕ, w j * bvmQuadForm M t ((arr.row n).θ j ω)) :=
    Measurable.tsum fun j ↦ measurable_const.mul (hV_meas_j j)
  let V_det : arr.Ω n → ℝ := fun ω ↦ ∑' j : ℕ, w j * bvmQuadForm M t ((arr.row n).θ j ω)
  let s_det : ℝ := infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n
  have hprob_eq : ((arr.row n).P).real {ω | ε ≤
      |infiniteRowPredictableQuadVar X (fun m ↦ (arr.row m).ℱ) (fun m ↦ (arr.row m).P) n ω /
        s_det - (1 : ℝ≥0)|} =
      ((arr.row n).P).real {ω | ε ≤ |V_det ω / s_det - 1|} := by
    simp only [Measure.real, NNReal.coe_one]
    refine congrArg ENNReal.toReal (measure_congr (hV_eq.mono fun ω hω ↦ ?_))
    dsimp only [Set.mem_ofPred_eq, V_det, w]
    rw [hω]
  rw [hprob_eq]
  have hsub_s : {ω | ε ≤ |V_det ω / s_det - 1|} ⊆
      {ω | ε * s_det ≤ |V_det ω - s_det|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [div_sub_one hsn.ne', abs_div, abs_of_pos hsn, le_div_iff₀ hsn] at hω
    exact hω
  have hE_meas : MeasurableSet {ω | ε * s_det ≤ |V_det ω - s_det|} :=
    measurableSet_Ici.preimage (hV_meas.sub measurable_const).norm
  have hs_eq' : s_det =
      ∑' j : ℕ, w j * ∫ ω, bvmQuadForm M t ((arr.row n).θ j ω) ∂(arr.row n).P := by
    dsimp only [s_det, w]
    rw [infiniteRowUncondVar_def]
    refine tsum_congr fun j ↦ ?_
    have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
    have hfn : (fun ω ↦ X n j ω ^ 2) =
        fun ω ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * ⟪t, (arr.row n).naturalGradSeq (j + 1) ω⟫ ^ 2 := by
      ext ω
      dsimp only [X]
      rw [MultivariateResamplingProcess.diffSeq_def,
        MultivariateResamplingProcess.naturalGradSeq_def,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
        (arr.row n).update_eq (j + 1) hgt ω, add_sub_cancel_left, Nat.add_sub_cancel,
        real_inner_smul_right, arr.row_step_eq n (j + 1), mul_pow]
      have hidx : n + (j + 1) = n + 1 + j := by omega
      rw [hidx]
    have hle : (arr.row n).n ≤ j := by rw [arr.row_n_eq_zero]; exact Nat.zero_le _
    obtain ⟨_, hce⟩ := (arr.row n).integrable_and_condExp_inner_naturalGrad_sq hEx hle t
    rw [hfn, integral_const_mul, ← integral_condExp ((arr.row n).ℱ.le j), integral_congr_ae hce]
    rfl
  have hpt_bd (ω : arr.Ω n) :
      ENNReal.ofReal |V_det ω - s_det| ≤
        ∑' j : ℕ, ENNReal.ofReal (w j * |bvmQuadForm M t ((arr.row n).θ j ω) -
          bvmQuadForm M t θ_star|) +
        ENNReal.ofReal (tailInvSqSum n * η_tol) := by
    have hg_nn (j : ℕ) (ω' : arr.Ω n) : 0 ≤ bvmQuadForm M t ((arr.row n).θ j ω') := by
      dsimp only [bvmQuadForm]
      simpa only [star_trivial] using
        (hEx.fisherInfo_posDef _ ((arr.row n).θ_mem _ ω')).inv.posSemidef.dotProduct_mulVec_nonneg
          t.ofLp
    by_cases hsum_abs1 : Summable (fun j ↦ w j *
        |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star|)
    · have hV_sum : Summable (fun j ↦ w j * bvmQuadForm M t ((arr.row n).θ j ω)) := by
        refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nn j) (hg_nn j ω))
          (fun j ↦ ?_) (hsum_abs1.add (hw_sum.mul_right (bvmQuadForm M t θ_star)))
        have hle : bvmQuadForm M t ((arr.row n).θ j ω) ≤
            |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| +
              bvmQuadForm M t θ_star := by
          have := le_abs_self
            (bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star)
          linarith
        calc w j * bvmQuadForm M t ((arr.row n).θ j ω)
            ≤ w j * (|bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| +
                bvmQuadForm M t θ_star) :=
              mul_le_mul_of_nonneg_left hle (hw_nn j)
          _ = w j * |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| +
                w j * bvmQuadForm M t θ_star := by ring
      have hs_sum : Summable (fun j ↦ w j *
          ∫ ω', bvmQuadForm M t ((arr.row n).θ j ω') ∂(arr.row n).P) :=
        Summable.of_nonneg_of_le
          (fun j ↦ mul_nonneg (hw_nn j) (integral_nonneg fun ω' ↦ hg_nn j ω'))
          (fun j ↦ mul_le_mul_of_nonneg_left (by
            have h1 := hK_ui_bdd (n, j)
            have habs : (fun ω' ↦ |t.ofLp ⬝ᵥ
                (M.fisherInfo ((arr.row n).θ j ω'))⁻¹ *ᵥ t.ofLp|) =
                fun ω' ↦ t.ofLp ⬝ᵥ (M.fisherInfo ((arr.row n).θ j ω'))⁻¹ *ᵥ t.ofLp :=
              funext fun ω' ↦ abs_of_nonneg (hg_nn j ω')
            dsimp only [bvmQuadForm]; rwa [habs] at h1) (hw_nn j))
          (hw_sum.mul_right K_ui)
      have hb_close (j : ℕ) :
          |∫ ω', bvmQuadForm M t ((arr.row n).θ j ω') ∂(arr.row n).P -
            bvmQuadForm M t θ_star| ≤ η_tol := by
        have h1 : ∫ ω', bvmQuadForm M t ((arr.row n).θ j ω') ∂(arr.row n).P -
            bvmQuadForm M t θ_star =
            ∫ ω', (bvmQuadForm M t ((arr.row n).θ j ω') - bvmQuadForm M t θ_star)
              ∂(arr.row n).P := by
          dsimp only [bvmQuadForm]
          rw [integral_sub ((isUnifIntegrable_iff.mp (hui_all t).2).1 (n, j))
            (integrable_const _), integral_const, probReal_univ, one_smul]
        rw [h1]; exact abs_integral_le_integral_abs.trans (hg_close j).le
      have hreal_bd : |V_det ω - s_det| ≤
          ∑' j : ℕ, w j * |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| +
            tailInvSqSum n * η_tol := by
        dsimp only [V_det]; rw [hs_eq']
        exact weighted_tsum_abs_diff_le hw_nn hw_sum hsum_abs1 hV_sum hs_sum hb_close
      calc ENNReal.ofReal |V_det ω - s_det|
          ≤ ENNReal.ofReal (∑' j : ℕ, w j *
              |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| +
              tailInvSqSum n * η_tol) := ENNReal.ofReal_le_ofReal hreal_bd
        _ = ∑' j : ℕ, ENNReal.ofReal (w j *
              |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star|) +
              ENNReal.ofReal (tailInvSqSum n * η_tol) := by
            rw [ENNReal.ofReal_add (tsum_nonneg fun _ ↦ by positivity) (by positivity),
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_abs1]
    · have htop : (∑' j : ℕ, ENNReal.ofReal (w j *
          |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star|)) = ⊤ := by
        by_contra hne
        have hs := ENNReal.summable_toReal hne
        have hcongr : (fun j ↦ (ENNReal.ofReal (w j *
            |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star|)).toReal) =
            fun j ↦ w j * |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star| :=
          funext fun j ↦ ENNReal.toReal_ofReal (by positivity)
        rw [hcongr] at hs
        exact hsum_abs1 hs
      rw [htop, top_add]
      exact le_top
  have hmarkov : ENNReal.ofReal (ε * s_det) *
      (arr.row n).P {ω | ε * s_det ≤ |V_det ω - s_det|} ≤
      ENNReal.ofReal (2 * tailInvSqSum n * η_tol) := by
    calc ENNReal.ofReal (ε * s_det) * (arr.row n).P {ω | ε * s_det ≤ |V_det ω - s_det|}
        ≤ ∫⁻ ω in {ω | ε * s_det ≤ |V_det ω - s_det|},
            ENNReal.ofReal |V_det ω - s_det| ∂(arr.row n).P := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono' hE_meas fun ω hω ↦ ENNReal.ofReal_le_ofReal hω
      _ ≤ ∫⁻ ω, ENNReal.ofReal |V_det ω - s_det| ∂(arr.row n).P := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ ω, (∑' j : ℕ, ENNReal.ofReal (w j *
            |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star|) +
            ENNReal.ofReal (tailInvSqSum n * η_tol)) ∂(arr.row n).P := lintegral_mono hpt_bd
      _ = ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal (w j *
            |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star|) ∂(arr.row n).P +
            ENNReal.ofReal (tailInvSqSum n * η_tol) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum (f := fun j ω ↦ ENNReal.ofReal (w j *
              |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star|))
              fun j ↦ (Measurable.ennreal_ofReal (measurable_const.mul
                ((hV_meas_j j).sub_const (bvmQuadForm M t θ_star)).norm)).aemeasurable]
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (w j * η_tol) + ENNReal.ofReal (tailInvSqSum n * η_tol) := by
          gcongr with j
          have hint_j : Integrable (fun ω ↦ w j *
              |bvmQuadForm M t ((arr.row n).θ j ω) - bvmQuadForm M t θ_star|) (arr.row n).P :=
            (((isUnifIntegrable_iff.mp (hui_all t).2).1 (n, j)).sub
              (integrable_const _)).abs.const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_j (.of_forall fun _ ↦ by positivity),
            integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hg_close j).le (hw_nn j))
      _ = ENNReal.ofReal (2 * tailInvSqSum n * η_tol) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hw_sum.mul_right η_tol),
            tsum_mul_right, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [w]; rw [tailInvSqSum_def]; ring
  have hreal : (ε * s_det) * ((arr.row n).P {ω | ε * s_det ≤ |V_det ω - s_det|}).toReal ≤
      2 * tailInvSqSum n * η_tol := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h1
  have hs_ge : tailInvSqSum n * (bvmQuadForm M t θ_star / 2) ≤ s_det := by
    have h1 := mul_le_mul_of_nonneg_left hs_low hr_pos'.le
    rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at h1
  have hprob_lt : ((arr.row n).P).real {ω | ε * s_det ≤ |V_det ω - s_det|} < δ := by
    have h1 : (ε * (tailInvSqSum n * (bvmQuadForm M t θ_star / 2))) *
        ((arr.row n).P).real {ω | ε * s_det ≤ |V_det ω - s_det|} ≤
        2 * tailInvSqSum n * η_tol := by
      have hmul : ε * (tailInvSqSum n * (bvmQuadForm M t θ_star / 2)) ≤ ε * s_det :=
        mul_le_mul_of_nonneg_left hs_ge hε.le
      exact le_trans (mul_le_mul_of_nonneg_right hmul ENNReal.toReal_nonneg) hreal
    have hden_pos : 0 < ε * (tailInvSqSum n * (bvmQuadForm M t θ_star / 2)) := by positivity
    have h2 : ((arr.row n).P).real {ω | ε * s_det ≤ |V_det ω - s_det|} ≤ δ / 2 := by
      calc ((arr.row n).P).real {ω | ε * s_det ≤ |V_det ω - s_det|}
          = ((ε * (tailInvSqSum n * (bvmQuadForm M t θ_star / 2))) *
              ((arr.row n).P).real {ω | ε * s_det ≤ |V_det ω - s_det|}) /
              (ε * (tailInvSqSum n * (bvmQuadForm M t θ_star / 2))) :=
            (mul_div_cancel_left₀ _ hden_pos.ne').symm
        _ ≤ (2 * tailInvSqSum n * η_tol) /
              (ε * (tailInvSqSum n * (bvmQuadForm M t θ_star / 2))) :=
            div_le_div_of_nonneg_right h1 hden_pos.le
        _ = ((ε * (tailInvSqSum n * (bvmQuadForm M t θ_star / 2))) * (δ / 2)) /
              (ε * (tailInvSqSum n * (bvmQuadForm M t θ_star / 2))) := by
            congr 1; dsimp only [η_tol]; ring
        _ = δ / 2 := mul_div_cancel_left₀ _ hden_pos.ne'
    exact h2.trans_lt (half_lt_self hδ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub_s).trans_lt hprob_lt

/-- **Cramér–Wold Multivariate Bernstein–von Mises Corollary (`\ref{app:th:bvm_as_mv_cw}`)**:
under Assumptions F.1 and F.3 (`\ref{as:bvm_mv}`), if `θ_n → θ^*`, then for every `t ∈ ℝ^p`,
`r_n⁻¹ ⟪t, θ_{n, ∞} - θ_n⟫ → N(0, t^T ℐ(θ^*)⁻¹ t)` in distribution as `n → ∞`. -/
theorem th_bvm_mv_cw {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ_star : EuclideanSpace ℝ (Fin p)} (hBvM : SatisfiesBvMMv M θ_star)
    (arr : DoubleIndexedMultivariateArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star))
    (t : EuclideanSpace ℝ (Fin p)) :
    let v_star : ℝ≥0 := NNReal.mk
      (max 0 (t.ofLp ⬝ᵥ ((M.fisherInfo θ_star)⁻¹).mulVec t.ofLp)) (le_max_left _ _)
    TendstoInDistribution
      (fun n ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ *
        ⟪t, (arr.row n).thetaLimit ω - arr.θ_init n⟫)
      atTop (id : ℝ → ℝ) (fun n ↦ (arr.row n).P) (gaussianReal 0 v_star) := by
  intro v_star
  obtain ⟨r, hr_pos, hball_sub, _⟩ := hBvM.1
  have hθ_star_mem : θ_star ∈ M.Θ := hball_sub (Metric.mem_ball_self hr_pos)
  by_cases ht : t = 0
  · subst ht
    have hv0 : v_star = 0 := by apply NNReal.coe_injective; simp [v_star]
    have hfn : (fun n ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ *
        ⟪(0 : EuclideanSpace ℝ (Fin p)), (arr.row n).thetaLimit ω - arr.θ_init n⟫) =
        fun _ _ ↦ (0 : ℝ) := by ext n ω; simp
    rw [hfn]
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
    have hpm : (fun n ↦ (⟨((arr.row n).P).map (fun _ : arr.Ω n ↦ (0 : ℝ)),
        inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun _ ↦ ⟨(gaussianReal 0 v_star).map id, inferInstance⟩ := by
      ext1 n
      apply ProbabilityMeasure.toMeasure_injective
      dsimp only [ProbabilityMeasure.coe_mk]
      simp [Measure.map_const, hv0, gaussianReal_zero_var]
    rw [hpm]
    exact tendsto_const_nhds
  · have ht_ne : t.ofLp ≠ 0 := fun h0 ↦ ht (WithLp.ofLp_injective 2 h0)
    have hv_pos : 0 < bvmQuadForm M t θ_star := by
      have hpd := (hEx.fisherInfo_posDef θ_star hθ_star_mem).inv.dotProduct_mulVec_pos ht_ne
      simpa only [bvmQuadForm, star_trivial] using hpd
    let X : (n : ℕ) → ℕ → arr.Ω n → ℝ := fun n j ω ↦ ⟪t, (arr.row n).diffSeq (j + 1) ω⟫
    let S_inf : (n : ℕ) → arr.Ω n → ℝ :=
      fun n ω ↦ ⟪t, (arr.row n).thetaLimit ω - arr.θ_init n⟫
    have hmda := arr.row_proj_infiniteMartingaleDiffArray hEx hBvM.2 t
    have hmds := arr.row_proj_isTailSumMartingaleDiffSeq hEx hBvM.2 t
    have hS_meas (n : ℕ) : AEMeasurable (S_inf n) ((arr.row n).P) :=
      ((continuous_const.inner continuous_id).measurable.comp
        ((measurable_row_thetaLimit arr n).sub measurable_const)).aemeasurable
    have hS_lim (n : ℕ) : Tendsto (fun k ↦ eLpNorm
        ((fun ω ↦ ∑ j ∈ Finset.range k, X n j ω) - S_inf n) 2 (arr.row n).P) atTop (𝓝 0) := by
      have ht_lim := (hmds n).tendsto_tail_limitProcess 0
      have hae := row_limitProcess_inner_ae_eq hEx hBvM.2 arr t n
      refine ht_lim.2.1.congr fun k ↦ eLpNorm_congr_ae (hae.mono fun ω hω ↦ ?_)
      simp only [Pi.sub_apply, X, S_inf, MultivariateResamplingProcess.projDiffSeq_def,
        arr.row_n_eq_zero, Nat.zero_add] at hω ⊢
      rw [hω]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm 1 j]
    let g : ℝ := bvmQuadForm M t θ_star
    obtain ⟨_, hui_all⟩ := prop_Z4_mv_bvm hEx hBvM.2 arr hconv
    have hK_z2 := (isUnifIntegrable_iff.mp (hui_all t).1).2
    obtain ⟨hs_ratio, hs_pos, _⟩ :=
      mv_bvm_uncondVar_ratio_tendsto hEx hBvM arr hconv hv_pos
    have hV_prob := mv_bvm_condVar_ratio_tendstoInMeasure hEx hBvM arr hconv hv_pos
    have hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
        (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n)⁻¹ *
          ∑' j : ℕ, ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) <
            |X n j ω'|}, X n j ω ^ 2 ∂(arr.row n).P) atTop (𝓝 0) := by
      intro ε hε
      have hev_s : ∀ᶠ n in atTop, g / 2 ≤
          (tailInvSqSum n)⁻¹ * infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n :=
        (Metric.tendsto_nhds.mp hs_ratio (g / 2) (half_pos hv_pos)).mono fun n hn ↦ by
          have := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hn)).2; linarith
      refine tendsto_order.mpr ⟨fun a ha ↦ .of_forall fun n ↦ ?_, fun δ hδ ↦ ?_⟩
      · refine ha.trans_le (mul_nonneg (inv_nonneg.mpr (infiniteRowUncondVar_nonneg _ _ n))
          (tsum_nonneg fun j ↦ ?_))
        have hX_m : Measurable (X n j) := by
          have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
          have heq : X n j = fun ω ↦ ⟪t, (arr.row n).θ (j + 1) ω - (arr.row n).θ j ω⟫ := by
            ext ω; dsimp only [X]
            rw [MultivariateResamplingProcess.diffSeq_def,
              ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot, Nat.add_sub_cancel]
          rw [heq]
          exact (continuous_const.inner continuous_id).measurable.comp
            ((((arr.row n).stronglyMeasurable_θ (j + 1)).mono ((arr.row n).ℱ.le _)).measurable.sub
              (((arr.row n).stronglyMeasurable_θ j).mono ((arr.row n).ℱ.le _)).measurable)
        exact setIntegral_nonneg_ae (measurableSet_Ioi.preimage hX_m.norm)
          (.of_forall fun _ _ ↦ sq_nonneg _)
      · let η_tol : ℝ := (δ / 2) / (2 / g)
        have hη_pos : 0 < η_tol := by positivity
        obtain ⟨K_ui, hK_ui_nn, hK_ui⟩ := hK_z2 η_tol hη_pos
        let thr : ℝ := max (Real.sqrt K_ui) 1
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (thr ^ 2 / (ε ^ 2 * (g / 2)))
        filter_upwards [hev_s, hs_pos, eventually_ge_atTop N₀] with n hsn hs_p hkN₀
        have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
        have hs_inv_le : (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n)⁻¹ ≤
            (2 / g) * (tailInvSqSum n)⁻¹ := by
          have h1 : tailInvSqSum n * (g / 2) ≤
              infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n := by
            have := mul_le_mul_of_nonneg_left hsn hr_pos'.le
            rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at this
          calc (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n)⁻¹
              ≤ (tailInvSqSum n * (g / 2))⁻¹ :=
                inv_anti₀ (mul_pos hr_pos' (half_pos hv_pos)) h1
            _ = (2 / g) * (tailInvSqSum n)⁻¹ := by field_simp [hr_pos'.ne', hv_pos.ne']
        have hX_meas (j : ℕ) : Measurable (X n j) := by
          have hgt : (arr.row n).n < j + 1 := by rw [arr.row_n_eq_zero]; omega
          have heq : X n j = fun ω ↦ ⟪t, (arr.row n).θ (j + 1) ω - (arr.row n).θ j ω⟫ := by
            ext ω; dsimp only [X]
            rw [MultivariateResamplingProcess.diffSeq_def,
              ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot, Nat.add_sub_cancel]
          rw [heq]
          exact (continuous_const.inner continuous_id).measurable.comp
            ((((arr.row n).stronglyMeasurable_θ (j + 1)).mono ((arr.row n).ℱ.le _)).measurable.sub
              (((arr.row n).stronglyMeasurable_θ j).mono ((arr.row n).ℱ.le _)).measurable)
        have hterm (j : ℕ) :
            ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) <
              |X n j ω'|}, X n j ω ^ 2 ∂(arr.row n).P ≤
            ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * η_tol := by
          have ha_pos : 0 < ((n + 1 + j : ℕ) : ℝ)⁻¹ := by positivity
          have hX_eq (ω : arr.Ω n) : X n j ω =
              ((n + 1 + j : ℕ) : ℝ)⁻¹ * ⟪t, (arr.row n).naturalGradSeq (j + 1) ω⟫ :=
            row_inner_diffSeq_succ_eq arr t n j ω
          have h_ir2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum n := by
            have hlow := inv_succ_le_tailInvSqSum n
            have hge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + j : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n + 1 ≤ n + 1 + j)
            calc ((n + 1 : ℕ) : ℝ)
                = ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)⁻¹ := by field_simp
              _ ≤ ((n + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum n :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) hge 2) hlow
                    (by positivity) (by positivity)
          have hK_lt : K_ui < ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 *
              infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) := by
            have h1 : thr ^ 2 < ε ^ 2 * (g / 2) * (n : ℝ) := by
              have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkN₀
              have hpos : 0 < ε ^ 2 * (g / 2) := by positivity
              have hN₀' : thr ^ 2 < ε ^ 2 * (g / 2) * (N₀ : ℝ) := by
                have := (div_lt_iff₀ hpos).mp hN₀; rwa [mul_comm] at this
              nlinarith [sq_pos_of_pos hε, half_pos hv_pos]
            have hK_le_thr : K_ui ≤ thr ^ 2 :=
              (Real.sq_sqrt hK_ui_nn).symm.trans_le
                (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
            have hs_ge' : tailInvSqSum n * (g / 2) ≤
                infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n := by
              have := mul_le_mul_of_nonneg_left hsn hr_pos'.le
              rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at this
            have h2 : ε ^ 2 * (g / 2) * ((n + 1 : ℕ) : ℝ) ≤
                ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 *
                  infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) := by
              calc ε ^ 2 * (g / 2) * ((n + 1 : ℕ) : ℝ)
                  ≤ ε ^ 2 * (g / 2) * (((n + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum n) :=
                    mul_le_mul_of_nonneg_left h_ir2 (by positivity)
                _ = ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 * (tailInvSqSum n * (g / 2))) := by ring
                _ ≤ ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 *
                      infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_ge' (sq_nonneg _))
                      (sq_nonneg _)
            have hn_lt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
            nlinarith [sq_pos_of_pos hε, half_pos hv_pos]
          have hsub : {ω' | ε * Real.sqrt (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) <
              |X n j ω'|} ⊆
              {ω' | K_ui < |⟪t, (arr.row n).naturalGradSeq (j + 1) ω'⟫ ^ 2|} := by
            intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
            have hsq := pow_lt_pow_left₀ hω (by positivity) two_ne_zero
            rw [mul_pow, Real.sq_sqrt hs_p.le, hX_eq ω, abs_mul, abs_of_pos ha_pos, mul_pow,
              ← div_lt_iff₀' (sq_pos_of_pos ha_pos), inv_pow, div_inv_eq_mul, mul_comm,
              sq_abs] at hsq
            rw [abs_of_nonneg (sq_nonneg _)]
            exact hK_lt.trans (by linarith)
          have hle0 : (arr.row n).n ≤ j := by rw [arr.row_n_eq_zero]; exact Nat.zero_le _
          obtain ⟨hZ2_int, _⟩ := (arr.row n).integrable_and_condExp_inner_naturalGrad_sq hEx hle0 t
          have hrew : (fun ω ↦ X n j ω ^ 2) = fun ω ↦
              ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
                |⟪t, (arr.row n).naturalGradSeq (j + 1) ω⟫ ^ 2| := by
            ext ω; rw [hX_eq ω, mul_pow, abs_of_nonneg (sq_nonneg _)]
          rw [hrew, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (setIntegral_mono_set hZ2_int.abs.integrableOn (.of_forall fun _ ↦ abs_nonneg _)
            hsub.eventuallySubset).trans (hK_ui (n, j))
        have hsum_lhs : Summable (fun j : ℕ ↦
            ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) <
              |X n j ω'|}, X n j ω ^ 2 ∂(arr.row n).P) :=
          Summable.of_nonneg_of_le
            (fun j ↦ setIntegral_nonneg_ae (measurableSet_Ioi.preimage (hX_meas j).norm)
              (.of_forall fun _ _ ↦ sq_nonneg _))
            hterm ((summable_tailInvSqSum n).mul_right η_tol)
        have htsum_le : (∑' j : ℕ,
            ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) <
              |X n j ω'|}, X n j ω ^ 2 ∂(arr.row n).P) ≤ tailInvSqSum n * η_tol :=
          (Summable.tsum_le_tsum hterm hsum_lhs
            ((summable_tailInvSqSum n).mul_right η_tol)).trans_eq tsum_mul_right
        calc (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n)⁻¹ *
              ∑' j : ℕ, ∫ ω in {ω' |
                ε * Real.sqrt (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) < |X n j ω'|},
                X n j ω ^ 2 ∂(arr.row n).P
            ≤ ((2 / g) * (tailInvSqSum n)⁻¹) * (tailInvSqSum n * η_tol) :=
              mul_le_mul hs_inv_le htsum_le
                (tsum_nonneg fun j ↦ setIntegral_nonneg_ae
                  (measurableSet_Ioi.preimage (hX_meas j).norm) (.of_forall fun _ _ ↦ sq_nonneg _))
                (by positivity)
          _ = δ / 2 := by
              dsimp only [η_tol]
              have h2g : (2 / g) ≠ 0 := by positivity
              field_simp [hr_pos'.ne', h2g, hv_pos.ne']
              exact div_self hv_pos.ne'
          _ < δ := half_lt_self hδ
    have hclt_s := hmda.tendstoInDistribution_div_sqrt_of_uncondLindeberg hS_meas hS_lim hs_pos
      hV_prob hlind (HasLaw.id (μ := gaussianReal 0 1))
    let c : ℕ → ℝ := fun n ↦
      Real.sqrt ((tailInvSqSum n)⁻¹ * infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n)
    let d : ℕ → ℝ := fun n ↦ (c n)⁻¹
    have hc_lim : Tendsto c atTop (𝓝 (Real.sqrt (g))) :=
      (Real.continuous_sqrt.tendsto (g)).comp hs_ratio
    have hc_pos : 0 < Real.sqrt (g) := Real.sqrt_pos.mpr hv_pos
    have hd_lim : Tendsto d atTop (𝓝 (Real.sqrt (g))⁻¹) := hc_lim.inv₀ hc_pos.ne'
    have hd_pos : 0 < (Real.sqrt (g))⁻¹ := inv_pos.mpr hc_pos
    have hd_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
        ((arr.row n).P).real {ω | ε ≤ |d n - (Real.sqrt (g))⁻¹|}) atTop (𝓝 0) := by
      intro ε hε
      refine tendsto_const_nhds.congr' (((Metric.tendsto_nhds.mp hd_lim) ε hε).mono fun n hn ↦ ?_)
      have hemp : {ω : arr.Ω n | ε ≤ |d n - (Real.sqrt (g))⁻¹|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        simpa [Real.dist_eq] using hn
      dsimp only; rw [hemp, measureReal_empty]
    let d_sq : ℝ≥0 := NNReal.mk (((Real.sqrt (g))⁻¹) ^ 2) (sq_nonneg _)
    have hlaw_y : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ((1 : ℝ≥0) / d_sq))
        (gaussianReal 0 v_star) := by
      have hv_eq : (1 : ℝ≥0) / d_sq = v_star := by
        have hv_pos' : 0 < t.ofLp ⬝ᵥ (M.fisherInfo θ_star)⁻¹ *ᵥ t.ofLp := hv_pos
        apply NNReal.coe_injective
        rw [NNReal.coe_div, NNReal.coe_one]
        simp only [d_sq, v_star, g, bvmQuadForm, NNReal.coe_mk, inv_pow, Real.sq_sqrt hv_pos'.le,
          max_eq_right hv_pos'.le, one_div, inv_inv]
      rw [hv_eq]; exact HasLaw.id
    have hdiv := ProbabilityTheory.TendstoInDistribution.add_div_gaussianReal_of_tendstoInMeasure
      hclt_s (W := fun _ _ ↦ (0 : ℝ)) (D := fun n _ ↦ d n)
      (HasLaw.id (μ := gaussianReal 0 1)) hd_pos.ne'
      (fun _ ↦ aemeasurable_const)
      (fun ε hε ↦ tendsto_const_nhds.congr fun n ↦ by
        have hemp : {ω : arr.Ω n | ε ≤ |(0 : ℝ)|} = ∅ := by ext ω; simp [not_le_of_gt hε]
        rw [hemp, measureReal_empty])
      (fun _ ↦ aemeasurable_const) hd_prob hlaw_y
    have heq_ev : ∀ᶠ n in atTop,
        (fun ω ↦
          (S_inf n ω / Real.sqrt (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) + 0) / d n) =
        (fun ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ *
          ⟪t, (arr.row n).thetaLimit ω - arr.θ_init n⟫) := by
      filter_upwards [hs_pos] with n hsn
      ext ω
      have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
      dsimp only [d, c, S_inf]
      rw [add_zero, div_inv_eq_mul, Real.sqrt_mul (inv_nonneg.mpr hr_pos'.le), Real.sqrt_inv]
      have hsqrt_s : Real.sqrt (infiniteRowUncondVar X (fun m ↦ (arr.row m).P) n) ≠ 0 :=
        (Real.sqrt_pos.mpr hsn).ne'
      field_simp [hsqrt_s]
    exact hdiv.congr' (fun n ↦ (hS_meas n).const_mul ((Real.sqrt (tailInvSqSum n))⁻¹))
      (heq_ev.mono fun n hn ↦ Eventually.of_forall fun ω ↦ congrFun hn ω)
      (Eventually.of_forall fun _ ↦ rfl)

/-- **Multivariate Bernstein–von Mises Theorem (`\ref{th:bvm_as_mv}`, deterministic `θ_n → θ^*`)**:
under Assumptions F.1 and F.3 (`\ref{as:bvm_mv}`), if `θ_n → θ^*`, then
`r_n⁻¹ (θ_{n, ∞} - θ_n) → N_p(0, ℐ(θ^*)⁻¹)` in distribution as `n → ∞`. -/
theorem th_bvm_mv {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ_star : EuclideanSpace ℝ (Fin p)} (hBvM : SatisfiesBvMMv M θ_star)
    (arr : DoubleIndexedMultivariateArray M) (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    TendstoInDistribution
      (fun n ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ •
        ((arr.row n).thetaLimit ω - arr.θ_init n))
      atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (fun n ↦ (arr.row n).P) (multivariateGaussian 0 (M.fisherInfo θ_star)⁻¹) := by
  obtain ⟨r, hr_pos, hball_sub, _⟩ := hBvM.1
  have hθ_star_mem : θ_star ∈ M.Θ := hball_sub (Metric.mem_ball_self hr_pos)
  have hS_psd : ((M.fisherInfo θ_star)⁻¹).PosSemidef :=
    (hEx.fisherInfo_posDef θ_star hθ_star_mem).inv.posSemidef
  let Y : (n : ℕ) → arr.Ω n → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ • ((arr.row n).thetaLimit ω - arr.θ_init n)
  have hY_meas (n : ℕ) : Measurable (Y n) :=
    (measurable_const (a := (Real.sqrt (tailInvSqSum n))⁻¹)).smul
      ((measurable_row_thetaLimit arr n).sub measurable_const)
  refine cramer_wold_multivariateGaussian_varying hY_meas hS_psd fun u ↦ ?_
  have hcw := th_bvm_mv_cw hEx hBvM arr hconv u
  have hfn_eq : (fun n ω ↦ ⟪Y n ω, u⟫) =
      fun n ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ *
        ⟪u, (arr.row n).thetaLimit ω - arr.θ_init n⟫ := by
    ext n ω; dsimp only [Y]; rw [real_inner_smul_left, real_inner_comm]
  have hu_nn : 0 ≤ u.ofLp ⬝ᵥ ((M.fisherInfo θ_star)⁻¹).mulVec u.ofLp := by
    simpa only [star_trivial] using hS_psd.dotProduct_mulVec_nonneg u.ofLp
  have hvar_eq : NNReal.mk (u.ofLp ⬝ᵥ ((M.fisherInfo θ_star)⁻¹).mulVec u.ofLp) hu_nn =
      NNReal.mk (max 0 (u.ofLp ⬝ᵥ ((M.fisherInfo θ_star)⁻¹).mulVec u.ofLp)) (le_max_left _ _) := by
    apply NNReal.coe_injective; simp [max_eq_right hu_nn]
  rw [hfn_eq, hvar_eq]
  exact hcw

/-- **Theorem 5 (`\ref{th:bvm_as_mv}`, Almost-Sure Multivariate Bernstein–von Mises Theorem)**:
under Assumptions F.1 and F.3 (`\ref{as:bvm_mv}`), if `θ_hat_n` is strongly consistent for `θ^*`
under `P^*` (`θ_hat_n → θ^*` `P^*`-almost surely), then `P^*`-almost surely the conditional
martingale posterior satisfies `r_n⁻¹ (θ_{n, ∞} - θ_n) → N_p(0, ℐ(θ^*)⁻¹)` in distribution. -/
theorem th_bvm_as_mv {p : ℕ} {𝒴 Ω_obs : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω_obs]
    {M : MultivariateParametricModel p 𝒴} (hEx : SatisfiesExistenceMv M)
    {θ_star : EuclideanSpace ℝ (Fin p)} (hBvM : SatisfiesBvMMv M θ_star)
    {P_obs : Measure Ω_obs} {θ_hat : ℕ → Ω_obs → EuclideanSpace ℝ (Fin p)}
    (h_cons : ∀ᵐ ω_obs ∂P_obs, Tendsto (fun n ↦ θ_hat n ω_obs) atTop (𝓝 θ_star))
    (arr : Ω_obs → DoubleIndexedMultivariateArray M)
    (h_init : ∀ ω_obs n, (arr ω_obs).θ_init n = θ_hat n ω_obs) :
    ∀ᵐ ω_obs ∂P_obs,
      TendstoInDistribution
        (fun n ω ↦ (Real.sqrt (tailInvSqSum n))⁻¹ •
          (((arr ω_obs).row n).thetaLimit ω - θ_hat n ω_obs))
        atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (fun n ↦ ((arr ω_obs).row n).P) (multivariateGaussian 0 (M.fisherInfo θ_star)⁻¹) := by
  filter_upwards [h_cons] with ω_obs hω
  have hconv : Tendsto (arr ω_obs).θ_init atTop (𝓝 θ_star) := by
    have heq : (arr ω_obs).θ_init = fun n ↦ θ_hat n ω_obs := funext fun n ↦ h_init ω_obs n
    rwa [heq]
  have hmv := th_bvm_mv hEx hBvM (arr ω_obs) hconv
  refine hmv.congr' (fun n ↦ (((measurable_row_thetaLimit (arr ω_obs) n).sub
    measurable_const).const_smul ((Real.sqrt (tailInvSqSum n))⁻¹)).aemeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  rw [h_init ω_obs n]

end MultivariateBvMMain

end Papers.arxiv_2410_17692
