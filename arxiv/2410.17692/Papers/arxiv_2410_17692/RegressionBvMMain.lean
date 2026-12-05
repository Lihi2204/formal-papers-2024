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

public import Papers.arxiv_2410_17692.RegressionBvM

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Fixed-Design Regression Bernstein–von Mises Theorem (`Theorem 6`, `\ref{th:bvm_as_reg}`)

This module proves the fixed-design regression Bernstein–von Mises theorem (`Theorem 6`,
`\ref{th:bvm_as_reg}`) from Section 5.2 and Appendix G.3 of Edwin Fong and Andrew Yiu,
*"Asymptotics for parametric martingale posteriors"* (`arXiv:2410.17692`):
under Assumptions G.3 (`\ref{app:as:bvm_reg}`) and G.4 (`\ref{app:as:bvm_reg2}`), if `θ_hat_n → θ^*`
`P^*`-almost surely, then `P^*`-almost surely
`r_n⁻¹ (θ_{n, ∞} - θ_n) → N_p(0, ℐ(θ^*)⁻¹)` in distribution as `n → ∞`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17692

section RegressionBvMMain

private lemma reg_bvm_condExp_diffSeq_sq {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    (hEx : ∀ n ≥ m, SatisfiesExistenceReg M n)
    (arr : DoubleIndexedRegressionArray M m)
    (t : EuclideanSpace ℝ (Fin p)) (k j : ℕ) :
    let n := k + m
    let hn : m ≤ n := Nat.le_add_left m k
    (arr.row n hn).P[fun ω' ↦ ⟪t, regDiffSeq (arr.row n hn) (j + 1) ω'⟫ ^ 2 |
        (arr.row n hn).ℱ j] =ᵐ[(arr.row n hn).P]
      fun ω ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
        regQuadForm M n t ((arr.row n hn).θ j ω) := by
  intro n hn
  let proc_mv := (arr.row n hn).toMultivariateProcess
  have hn_ge : m ≤ (arr.row n hn).n := by rw [arr.row_sample_size n hn]; exact hn
  have hEx_mv := (hEx _ hn_ge).toMultivariate (arr.row n hn).hn_pos
  have hgt : (arr.row n hn).N₀ < j + 1 := by rw [arr.row_N0_eq_zero n hn]; omega
  have hle0 : proc_mv.n ≤ j := by
    simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def,
      arr.row_N0_eq_zero n hn]; exact Nat.zero_le _
  obtain ⟨_, hce⟩ := proc_mv.integrable_and_condExp_inner_naturalGrad_sq hEx_mv hle0 t
  have hfn : (fun ω' ↦ ⟪t, regDiffSeq (arr.row n hn) (j + 1) ω'⟫ ^ 2) =
      ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 •
        fun ω' ↦ ⟪t, proc_mv.naturalGradSeq (j + 1) ω'⟫ ^ 2 := by
    ext ω'
    have hmem := (arr.row n hn).X_mem_support (j + 1) hgt ω'
    rw [Pi.smul_apply, smul_eq_mul, regDiffSeq_def,
      MultivariateResamplingProcess.naturalGradSeq_def,
      (arr.row n hn).update_eq (j + 1) hgt ω', add_sub_cancel_left, real_inner_smul_right,
      arr.row_step_eq n hn (j + 1), mul_pow]
    simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def, Nat.add_sub_cancel]
    have hidx : n + (j + 1) = n + 1 + j := by omega
    rw [toMultivariateModel_naturalGrad_of_mem M (arr.row n hn).n (arr.row n hn).hn_pos
      _ _ hmem, hidx]
  have hq_eq : (fun ω ↦ t.ofLp ⬝ᵥ
      ((M.toMultivariateModel (arr.row n hn).n (arr.row n hn).hn_pos).fisherInfo
        (proc_mv.θ j ω))⁻¹.mulVec t.ofLp) =
      fun ω ↦ regQuadForm M n t ((arr.row n hn).θ j ω) := by
    ext ω
    have hn_eq : (arr.row n hn).n = n := arr.row_sample_size n hn
    rw [regQuadForm_def]
    simp only [proc_mv, (arr.row n hn).toMultivariateProcess_def, M.toMultivariateModel_def,
      hn_eq]
  rw [hq_eq] at hce
  have hce' : (arr.row n hn).P[fun ω' ↦ ⟪t, proc_mv.naturalGradSeq (j + 1) ω'⟫ ^ 2 |
      (arr.row n hn).ℱ j] =ᵐ[(arr.row n hn).P]
      fun ω ↦ regQuadForm M n t ((arr.row n hn).θ j ω) := hce
  rw [hfn]
  filter_upwards [condExp_smul (((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2)
    (fun ω' ↦ ⟪t, proc_mv.naturalGradSeq (j + 1) ω'⟫ ^ 2) ((arr.row n hn).ℱ j),
    hce'] with ω h1 h2
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rw [h1, h2]

private lemma reg_bvm_uncondVar_ratio_tendsto {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    {θ_star : EuclideanSpace ℝ (Fin p)}
    {fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ}
    (arr : DoubleIndexedRegressionArray M m)
    (hBvM1 : SatisfiesBvMReg1 M m arr.θ_init fisherInfoLim θ_star)
    (hBvM2 : SatisfiesBvMReg2 M m θ_star fisherInfoLim)
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star))
    {t : EuclideanSpace ℝ (Fin p)} (ht : t ≠ 0)
    (hv_pos : 0 < limQuadForm fisherInfoLim t θ_star) :
    let X : (k : ℕ) → ℕ → arr.Ω (k + m) → ℝ :=
      fun k j ω ↦ ⟪t, regDiffSeq (arr.row (k + m) (Nat.le_add_left m k)) (j + 1) ω⟫
    Tendsto (fun k : ℕ ↦
      (tailInvSqSum (k + m))⁻¹ *
        infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k)
      atTop (𝓝 (limQuadForm fisherInfoLim t θ_star)) ∧
    (∀ᶠ k in atTop,
      0 < infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) := by
  intro X
  have hEx := hBvM1.1
  obtain ⟨⟨K_reg, _, hK_reg_bdd⟩, hg_diff_lim⟩ :=
    reg_bvm_quadForm_L1_tendsto arr hBvM1 hBvM2 hconv ht
  let g : ℝ := limQuadForm fisherInfoLim t θ_star
  have hs_eq (k : ℕ) :
      infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k =
        ∑' j : ℕ, ((k + m + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
          ∫ ω, regQuadForm M (k + m) t
            ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω)
            ∂(arr.row (k + m) (Nat.le_add_left m k)).P := by
    rw [infiniteRowUncondVar_def]
    refine tsum_congr fun j ↦ ?_
    rw [← integral_condExp ((arr.row (k + m) (Nat.le_add_left m k)).ℱ.le j),
      integral_congr_ae (reg_bvm_condExp_diffSeq_sq hEx arr t k j), integral_const_mul]
  have hs_ratio : Tendsto (fun k : ℕ ↦
      (tailInvSqSum (k + m))⁻¹ *
        infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k)
      atTop (𝓝 g) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hg_diff_lim (ε / 2) (half_pos hε)] with k hn_diff
    let n := k + m
    let hn : m ≤ n := Nat.le_add_left m k
    have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
    have hq_nn (j : ℕ) (ω : arr.Ω n) : 0 ≤ regQuadForm M n t ((arr.row n hn).θ j ω) := by
      rw [regQuadForm_def]
      simpa only [star_trivial] using
        ((hEx n hn).estFisherInfo_posDef _
          ((arr.row n hn).θ_mem j ω)).inv.posSemidef.dotProduct_mulVec_nonneg t.ofLp
    have hsum_g : Summable (fun j : ℕ ↦
        ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
          ∫ ω, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P) :=
      Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (sq_nonneg _) (integral_nonneg (hq_nn j)))
        (fun j ↦ mul_le_mul_of_nonneg_left (hK_reg_bdd k j).2 (sq_nonneg _))
        ((summable_tailInvSqSum n).mul_right K_reg)
    have hdiff_eq : (tailInvSqSum n)⁻¹ *
        infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k - g =
        (tailInvSqSum n)⁻¹ * ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
          (∫ ω, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P - g) := by
      rw [hs_eq k]
      have hconst : g = (tailInvSqSum n)⁻¹ *
          ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * g := by
        rw [tsum_mul_right]
        exact (inv_mul_cancel_left₀ hr_pos'.ne' _).symm
      conv_lhs => rw [hconst]
      rw [← mul_sub, ← hsum_g.tsum_sub ((summable_tailInvSqSum n).mul_right g)]
      congr 1; refine tsum_congr fun j ↦ by ring
    rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hr_pos')]
    have hint_sub (j : ℕ) :
        |∫ ω, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P - g| ≤ ε / 2 := by
      have h1 : ∫ ω, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P - g =
          ∫ ω, (regQuadForm M n t ((arr.row n hn).θ j ω) - g) ∂(arr.row n hn).P := by
        rw [integral_sub (hK_reg_bdd k j).1 (integrable_const _), integral_const,
          probReal_univ, one_smul]
      rw [h1]
      exact abs_integral_le_integral_abs.trans (hn_diff j).le
    have habs_le := reg_tsum_weighted_abs_le
      (w := fun j : ℕ ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2)
      (d := fun j : ℕ ↦
        ∫ ω, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P - g)
      (fun _ ↦ sq_nonneg _) (summable_tailInvSqSum n) hint_sub
    calc (tailInvSqSum n)⁻¹ * |∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
            (∫ ω, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P - g)|
        ≤ (tailInvSqSum n)⁻¹ * (tailInvSqSum n * (ε / 2)) :=
          mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr hr_pos'.le)
      _ = ε / 2 := inv_mul_cancel_left₀ hr_pos'.ne' (ε / 2)
      _ < ε := half_lt_self hε
  refine ⟨hs_ratio, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hs_ratio (g / 2) (half_pos hv_pos)] with k hk_r
  have hr_pos' : 0 < tailInvSqSum (k + m) := tailInvSqSum_pos (k + m)
  have h1 : g / 2 < (tailInvSqSum (k + m))⁻¹ *
      infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k := by
    have hsub := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hk_r)).2
    linarith
  have h2 : 0 < tailInvSqSum (k + m) * ((tailInvSqSum (k + m))⁻¹ *
      infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) :=
    mul_pos hr_pos' (by linarith)
  rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at h2

private lemma reg_bvm_markov_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (hw_pos : 0 < ∑' j, w j)
    {f_j : ℕ → Ω → ℝ} (hf_meas : ∀ j, Measurable (f_j j))
    (hf_nn : ∀ j ω, 0 ≤ f_j j ω) (hf_int : ∀ j, Integrable (f_j j) P)
    {K_reg : ℝ} (hf_bd : ∀ j, ∫ ω, f_j j ω ∂P ≤ K_reg)
    {g η_tol ε δ s_det : ℝ} (hg_pos : 0 < g) (hε : 0 < ε) (hδ : 0 < δ) (hη_pos : 0 < η_tol)
    (hsk : 0 < s_det) (hs_eq : s_det = ∑' j, w j * ∫ ω, f_j j ω ∂P)
    (hs_ge : (∑' j, w j) * (g / 2) ≤ s_det)
    (hη_def : η_tol = (δ / 4) * (ε * (g / 2)))
    (hg_close : ∀ j, ∫ ω, |f_j j ω - g| ∂P < η_tol) :
    P.real {ω | ε ≤ |(∑' j, w j * f_j j ω) / s_det - 1|} < δ := by
  let V_det : Ω → ℝ := fun ω ↦ ∑' j, w j * f_j j ω
  have hw_tsum_nn : 0 ≤ ∑' j, w j := hw_pos.le
  have hV_meas : Measurable V_det :=
    Measurable.tsum fun j ↦ measurable_const.mul (hf_meas j)
  have hsub_s : {ω | ε ≤ |V_det ω / s_det - 1|} ⊆ {ω | ε * s_det ≤ |V_det ω - s_det|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [div_sub_one hsk.ne', abs_div, abs_of_pos hsk, le_div_iff₀ hsk] at hω
    exact hω
  have hE_meas : MeasurableSet {ω | ε * s_det ≤ |V_det ω - s_det|} :=
    measurableSet_Ici.preimage (hV_meas.sub measurable_const).norm
  have hpt_bd (ω : Ω) :
      ENNReal.ofReal |V_det ω - s_det| ≤
        ∑' j : ℕ, ENNReal.ofReal (w j * |f_j j ω - g|) +
        ENNReal.ofReal ((∑' j, w j) * η_tol) := by
    by_cases hsum_abs1 : Summable (fun j ↦ w j * |f_j j ω - g|)
    · have hV_sum : Summable (fun j ↦ w j * f_j j ω) := by
        refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nn j) (hf_nn j ω))
          (fun j ↦ ?_) (hsum_abs1.add (hw_sum.mul_right g))
        have hle : f_j j ω ≤ |f_j j ω - g| + g := by
          have := le_abs_self (f_j j ω - g); linarith
        calc w j * f_j j ω
            ≤ w j * (|f_j j ω - g| + g) := mul_le_mul_of_nonneg_left hle (hw_nn j)
          _ = w j * |f_j j ω - g| + w j * g := by ring
      have hs_sum : Summable (fun j ↦ w j * ∫ ω', f_j j ω' ∂P) :=
        Summable.of_nonneg_of_le
          (fun j ↦ mul_nonneg (hw_nn j) (integral_nonneg (hf_nn j)))
          (fun j ↦ mul_le_mul_of_nonneg_left (hf_bd j) (hw_nn j))
          (hw_sum.mul_right K_reg)
      have hb_close (j : ℕ) : |∫ ω', f_j j ω' ∂P - g| ≤ η_tol := by
        have h1 : ∫ ω', f_j j ω' ∂P - g = ∫ ω', (f_j j ω' - g) ∂P := by
          rw [integral_sub (hf_int j) (integrable_const _), integral_const,
            probReal_univ, one_smul]
        rw [h1]; exact abs_integral_le_integral_abs.trans (hg_close j).le
      have hreal_bd : |V_det ω - s_det| ≤
          ∑' j : ℕ, w j * |f_j j ω - g| + (∑' j, w j) * η_tol := by
        dsimp only [V_det]; rw [hs_eq]
        exact reg_weighted_tsum_abs_diff_le hw_nn hw_sum hsum_abs1 hV_sum hs_sum hb_close
      calc ENNReal.ofReal |V_det ω - s_det|
          ≤ ENNReal.ofReal (∑' j : ℕ, w j * |f_j j ω - g| + (∑' j, w j) * η_tol) :=
            ENNReal.ofReal_le_ofReal hreal_bd
        _ = ∑' j : ℕ, ENNReal.ofReal (w j * |f_j j ω - g|) +
              ENNReal.ofReal ((∑' j, w j) * η_tol) := by
            rw [ENNReal.ofReal_add (tsum_nonneg fun _ ↦ mul_nonneg (hw_nn _) (abs_nonneg _))
              (mul_nonneg hw_tsum_nn hη_pos.le),
              ENNReal.ofReal_tsum_of_nonneg
                (fun _ ↦ mul_nonneg (hw_nn _) (abs_nonneg _)) hsum_abs1]
    · have htop : (∑' j : ℕ, ENNReal.ofReal (w j * |f_j j ω - g|)) = ⊤ := by
        by_contra hne
        have hs := ENNReal.summable_toReal hne
        have hcongr : (fun j ↦ (ENNReal.ofReal (w j * |f_j j ω - g|)).toReal) =
            fun j ↦ w j * |f_j j ω - g| :=
          funext fun j ↦ ENNReal.toReal_ofReal (mul_nonneg (hw_nn j) (abs_nonneg _))
        rw [hcongr] at hs; exact hsum_abs1 hs
      rw [htop, top_add]; exact le_top
  have hmarkov : ENNReal.ofReal (ε * s_det) * P {ω | ε * s_det ≤ |V_det ω - s_det|} ≤
      ENNReal.ofReal (2 * (∑' j, w j) * η_tol) := by
    calc ENNReal.ofReal (ε * s_det) * P {ω | ε * s_det ≤ |V_det ω - s_det|}
        ≤ ∫⁻ ω in {ω | ε * s_det ≤ |V_det ω - s_det|},
            ENNReal.ofReal |V_det ω - s_det| ∂P := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono' hE_meas fun ω hω ↦ ENNReal.ofReal_le_ofReal hω
      _ ≤ ∫⁻ ω, ENNReal.ofReal |V_det ω - s_det| ∂P := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ ω, (∑' j : ℕ, ENNReal.ofReal (w j * |f_j j ω - g|) +
            ENNReal.ofReal ((∑' j, w j) * η_tol)) ∂P := lintegral_mono hpt_bd
      _ = ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal (w j * |f_j j ω - g|) ∂P +
            ENNReal.ofReal ((∑' j, w j) * η_tol) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum (f := fun j ω ↦ ENNReal.ofReal (w j * |f_j j ω - g|))
              fun j ↦ (Measurable.ennreal_ofReal (measurable_const.mul
                ((hf_meas j).sub_const g).norm)).aemeasurable]
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (w j * η_tol) + ENNReal.ofReal ((∑' j, w j) * η_tol) := by
          gcongr with j
          have hint_j : Integrable (fun ω ↦ w j * |f_j j ω - g|) P :=
            ((hf_int j).sub (integrable_const _)).abs.const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_j
            (.of_forall fun _ ↦ mul_nonneg (hw_nn j) (abs_nonneg _)), integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hg_close j).le (hw_nn j))
      _ = ENNReal.ofReal (2 * (∑' j, w j) * η_tol) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hw_nn j) hη_pos.le)
            (hw_sum.mul_right η_tol), tsum_mul_right,
            ← ENNReal.ofReal_add (mul_nonneg hw_tsum_nn hη_pos.le)
              (mul_nonneg hw_tsum_nn hη_pos.le)]
          congr 1; ring
  have hreal : (ε * s_det) * (P {ω | ε * s_det ≤ |V_det ω - s_det|}).toReal ≤
      2 * (∑' j, w j) * η_tol := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hε.le hsk.le),
      ENNReal.toReal_ofReal (by positivity)] at h1
  have hmul_s : ε * ((∑' j, w j) * (g / 2)) ≤ ε * s_det :=
    mul_le_mul_of_nonneg_left hs_ge hε.le
  have hden_pos : 0 < ε * ((∑' j, w j) * (g / 2)) := by positivity
  have hprob_lt : P.real {ω | ε * s_det ≤ |V_det ω - s_det|} < δ := by
    have h1 : (ε * ((∑' j, w j) * (g / 2))) *
        P.real {ω | ε * s_det ≤ |V_det ω - s_det|} ≤
        2 * (∑' j, w j) * η_tol :=
      (mul_le_mul_of_nonneg_right hmul_s ENNReal.toReal_nonneg).trans hreal
    have h2 : P.real {ω | ε * s_det ≤ |V_det ω - s_det|} ≤ δ / 2 := by
      calc P.real {ω | ε * s_det ≤ |V_det ω - s_det|}
          = ((ε * ((∑' j, w j) * (g / 2))) *
              P.real {ω | ε * s_det ≤ |V_det ω - s_det|}) /
              (ε * ((∑' j, w j) * (g / 2))) := (mul_div_cancel_left₀ _ hden_pos.ne').symm
        _ ≤ (2 * (∑' j, w j) * η_tol) / (ε * ((∑' j, w j) * (g / 2))) :=
            div_le_div_of_nonneg_right h1 hden_pos.le
        _ = ((ε * ((∑' j, w j) * (g / 2))) * (δ / 2)) /
              (ε * ((∑' j, w j) * (g / 2))) := by
            congr 1; rw [hη_def]; ring
        _ = δ / 2 := mul_div_cancel_left₀ _ hden_pos.ne'
    exact h2.trans_lt (half_lt_self hδ)
  exact (measureReal_mono hsub_s).trans_lt hprob_lt

private lemma reg_bvm_predictableQuadVar_ae_eq {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    (hEx : ∀ n ≥ m, SatisfiesExistenceReg M n)
    (arr : DoubleIndexedRegressionArray M m)
    (t : EuclideanSpace ℝ (Fin p))
    (X : (k : ℕ) → ℕ → arr.Ω (k + m) → ℝ)
    (hX : ∀ k j ω, X k j ω = ⟪t, regDiffSeq (arr.row (k + m) (Nat.le_add_left m k)) (j + 1) ω⟫)
    (k : ℕ) :
    infiniteRowPredictableQuadVar X
      (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).ℱ)
      (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k
      =ᵐ[(arr.row (k + m) (Nat.le_add_left m k)).P]
      fun ω ↦ ∑' j : ℕ, ((k + m + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
        regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) := by
  have hce (j : ℕ) :
      (arr.row (k + m) (Nat.le_add_left m k)).P[fun ω' ↦ X k j ω' ^ 2 |
        (arr.row (k + m) (Nat.le_add_left m k)).ℱ j]
      =ᵐ[(arr.row (k + m) (Nat.le_add_left m k)).P]
      fun ω ↦ ((k + m + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
        regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω) := by
    have hfn : (fun ω' ↦ X k j ω' ^ 2) =
        fun ω' ↦ ⟪t, regDiffSeq (arr.row (k + m) (Nat.le_add_left m k)) (j + 1) ω'⟫ ^ 2 := by
      ext ω'; rw [hX]
    rw [hfn]; exact reg_bvm_condExp_diffSeq_sq hEx arr t k j
  filter_upwards [ae_all_iff.mpr hce] with ω hω
  rw [infiniteRowPredictableQuadVar_def]
  exact tsum_congr hω

private lemma reg_bvm_uncondVar_eq {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    (hEx : ∀ n ≥ m, SatisfiesExistenceReg M n)
    (arr : DoubleIndexedRegressionArray M m)
    (t : EuclideanSpace ℝ (Fin p))
    (X : (k : ℕ) → ℕ → arr.Ω (k + m) → ℝ)
    (hX : ∀ k j ω, X k j ω = ⟪t, regDiffSeq (arr.row (k + m) (Nat.le_add_left m k)) (j + 1) ω⟫)
    (k : ℕ) :
    infiniteRowUncondVar X
      (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k =
      ∑' j : ℕ, ((k + m + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
        ∫ ω, regQuadForm M (k + m) t ((arr.row (k + m) (Nat.le_add_left m k)).θ j ω)
          ∂(arr.row (k + m) (Nat.le_add_left m k)).P := by
  rw [infiniteRowUncondVar_def]
  refine tsum_congr fun j ↦ ?_
  have hfn : (fun ω' ↦ X k j ω' ^ 2) =
      fun ω' ↦ ⟪t, regDiffSeq (arr.row (k + m) (Nat.le_add_left m k)) (j + 1) ω'⟫ ^ 2 := by
    ext ω'; rw [hX]
  rw [hfn, ← integral_condExp ((arr.row (k + m) (Nat.le_add_left m k)).ℱ.le j),
    integral_congr_ae (reg_bvm_condExp_diffSeq_sq hEx arr t k j), integral_const_mul]

private lemma reg_bvm_condVar_ratio_prob_lt {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    (hEx : ∀ n ≥ m, SatisfiesExistenceReg M n)
    (arr : DoubleIndexedRegressionArray M m)
    (t : EuclideanSpace ℝ (Fin p))
    {g K_reg ε δ η_tol s_k : ℝ} (hv_pos : 0 < g) (hε : 0 < ε) (hδ : 0 < δ) (hη_pos : 0 < η_tol)
    (hη_def : η_tol = (δ / 4) * (ε * (g / 2)))
    (n : ℕ) (hn : m ≤ n)
    (V_k : arr.Ω n → ℝ)
    (hV_eq : V_k =ᵐ[(arr.row n hn).P]
      fun ω ↦ ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
        regQuadForm M n t ((arr.row n hn).θ j ω))
    (hs_eq : s_k = ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
      ∫ ω, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P)
    (hK_int : ∀ j, Integrable
      (fun ω ↦ regQuadForm M n t ((arr.row n hn).θ j ω)) (arr.row n hn).P)
    (hK_bd : ∀ j, ∫ ω, regQuadForm M n t ((arr.row n hn).θ j ω) ∂(arr.row n hn).P ≤ K_reg)
    (hsk : 0 < s_k)
    (hs_close : dist ((tailInvSqSum n)⁻¹ * s_k) g < g / 2)
    (hg_close : ∀ j,
      ∫ ω, |regQuadForm M n t ((arr.row n hn).θ j ω) - g| ∂(arr.row n hn).P < η_tol) :
    ((arr.row n hn).P).real {ω | ε ≤ |V_k ω / s_k - (1 : ℝ≥0)|} < δ := by
  have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
  have hs_low : g / 2 ≤ (tailInvSqSum n)⁻¹ * s_k := by
    have hsub := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hs_close)).2
    linarith
  have hs_ge : tailInvSqSum n * (g / 2) ≤ s_k := by
    have h1 := mul_le_mul_of_nonneg_left hs_low hr_pos'.le
    rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at h1
  have hprob_eq : ((arr.row n hn).P).real {ω | ε ≤ |V_k ω / s_k - (1 : ℝ≥0)|} =
      ((arr.row n hn).P).real {ω | ε ≤
        |(∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
          regQuadForm M n t ((arr.row n hn).θ j ω)) / s_k - 1|} := by
    simp only [Measure.real]
    refine congrArg ENNReal.toReal (measure_congr (hV_eq.mono fun ω hω ↦ ?_))
    dsimp only [Set.mem_ofPred_eq]
    simp only [NNReal.coe_one]
    rw [hω]
  rw [hprob_eq]
  exact @reg_bvm_markov_tail_bound
    (arr.Ω n) (arr.instMeas n) (arr.row n hn).P (arr.row n hn).isProbabilityMeasure
    (fun j ↦ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2)
    (fun _ ↦ sq_nonneg _) (summable_tailInvSqSum n) hr_pos'
    (fun j ω ↦ regQuadForm M n t ((arr.row n hn).θ j ω))
    (fun j ↦ by
      have hm_f : Measurable (M.estFisherInfo n) := by
        rw [← arr.row_sample_size n hn]; exact (arr.row n hn).measurable_estFisherInfo
      exact (measurable_regQuadForm hm_f t).comp
        (((arr.row n hn).stronglyMeasurable_θ j).mono ((arr.row n hn).ℱ.le j)).measurable)
    (fun j ω ↦ by
      have hpd := ((hEx n hn).estFisherInfo_posDef ((arr.row n hn).θ j ω)
        ((arr.row n hn).θ_mem j ω)).inv.posSemidef.dotProduct_mulVec_nonneg t.ofLp
      rw [star_trivial] at hpd
      exact hpd)
    hK_int K_reg hK_bd
    g η_tol ε δ s_k
    hv_pos hε hδ hη_pos hsk hs_eq hs_ge hη_def hg_close

private lemma reg_bvm_condVar_ratio_tendstoInMeasure {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    {θ_star : EuclideanSpace ℝ (Fin p)}
    {fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ}
    (arr : DoubleIndexedRegressionArray M m)
    (hBvM1 : SatisfiesBvMReg1 M m arr.θ_init fisherInfoLim θ_star)
    (hBvM2 : SatisfiesBvMReg2 M m θ_star fisherInfoLim)
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star))
    {t : EuclideanSpace ℝ (Fin p)} (ht : t ≠ 0)
    (hv_pos : 0 < limQuadForm fisherInfoLim t θ_star) :
    let X : (k : ℕ) → ℕ → arr.Ω (k + m) → ℝ :=
      fun k j ω ↦ ⟪t, regDiffSeq (arr.row (k + m) (Nat.le_add_left m k)) (j + 1) ω⟫
    ∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ ↦
      ((arr.row (k + m) (Nat.le_add_left m k)).P).real {ω | ε ≤
        |infiniteRowPredictableQuadVar X
            (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).ℱ)
            (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k ω /
          infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k -
          (1 : ℝ≥0)|}) atTop (𝓝 0) := by
  intro X ε hε
  obtain ⟨⟨K_reg, _, hK_reg_bdd⟩, hg_diff_lim⟩ :=
    reg_bvm_quadForm_L1_tendsto arr hBvM1 hBvM2 hconv ht
  obtain ⟨hs_ratio, hs_pos⟩ :=
    reg_bvm_uncondVar_ratio_tendsto arr hBvM1 hBvM2 hconv ht hv_pos
  let g : ℝ := limQuadForm fisherInfoLim t θ_star
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η_tol : ℝ := (δ / 4) * (ε * (g / 2))
  have hη_pos : 0 < η_tol := by positivity
  filter_upwards [hs_pos, Metric.tendsto_nhds.mp hs_ratio (g / 2) (half_pos hv_pos),
    hg_diff_lim η_tol hη_pos] with k hsk hs_close hg_close
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact reg_bvm_condVar_ratio_prob_lt hBvM1.1 arr t hv_pos hε hδ hη_pos rfl
    (k + m) (Nat.le_add_left m k)
    (infiniteRowPredictableQuadVar X
      (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).ℱ)
      (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k)
    (reg_bvm_predictableQuadVar_ae_eq hBvM1.1 arr t X (fun _ _ _ ↦ rfl) k)
    (reg_bvm_uncondVar_eq hBvM1.1 arr t X (fun _ _ _ ↦ rfl) k)
    (fun j ↦ (hK_reg_bdd k j).1) (fun j ↦ (hK_reg_bdd k j).2) hsk hs_close hg_close

/-- **Cramér–Wold Fixed-Design Regression Bernstein–von Mises Corollary**:
under Assumptions G.3 (`\ref{app:as:bvm_reg}`) and G.4 (`\ref{app:as:bvm_reg2}`), if `θ_n → θ^*`,
then for every `t ∈ ℝ^p`, `r_n⁻¹ ⟪t, θ_{n, ∞} - θ_n⟫ → N(0, t^T ℐ(θ^*)⁻¹ t)` in distribution as
`n → ∞`. -/
theorem th_bvm_reg_cw {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    {θ_star : EuclideanSpace ℝ (Fin p)}
    {fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ}
    (arr : DoubleIndexedRegressionArray M m)
    (hBvM1 : SatisfiesBvMReg1 M m arr.θ_init fisherInfoLim θ_star)
    (hBvM2 : SatisfiesBvMReg2 M m θ_star fisherInfoLim)
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star))
    (t : EuclideanSpace ℝ (Fin p)) :
    let v_star : ℝ≥0 := NNReal.mk
      (max 0 (t.ofLp ⬝ᵥ ((fisherInfoLim θ_star)⁻¹).mulVec t.ofLp)) (le_max_left _ _)
    TendstoInDistribution
      (fun k ω ↦ (Real.sqrt (tailInvSqSum (k + m)))⁻¹ *
        ⟪t, arr.rowThetaLimit k ω - arr.θ_init (k + m)⟫)
      atTop (id : ℝ → ℝ) (fun k ↦ (arr.row (k + m) (Nat.le_add_left m k)).P)
      (gaussianReal 0 v_star) := by
  intro v_star
  have hEx := hBvM1.1
  have hF_star_pd := hBvM1.2.2
  obtain ⟨B, C, hB, hC, hBC⟩ := hBvM2.2
  by_cases ht : t = 0
  · subst ht
    have hv0 : v_star = 0 := by apply NNReal.coe_injective; simp [v_star]
    have hfn : (fun k ω ↦ (Real.sqrt (tailInvSqSum (k + m)))⁻¹ *
        ⟪(0 : EuclideanSpace ℝ (Fin p)), arr.rowThetaLimit k ω - arr.θ_init (k + m)⟫) =
        fun _ _ ↦ (0 : ℝ) := by ext k ω; simp
    rw [hfn]
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
    have hpm : (fun k ↦
        (⟨((arr.row (k + m) (Nat.le_add_left m k)).P).map
          (fun _ : arr.Ω (k + m) ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun _ ↦ ⟨(gaussianReal 0 v_star).map id, inferInstance⟩ := by
      ext1 k
      apply ProbabilityMeasure.toMeasure_injective
      dsimp only [ProbabilityMeasure.coe_mk]
      simp [Measure.map_const, hv0, gaussianReal_zero_var]
    rw [hpm]
    exact tendsto_const_nhds
  · have ht_ne : t.ofLp ≠ 0 := fun h0 ↦ ht (WithLp.ofLp_injective 2 h0)
    have hv_pos : 0 < limQuadForm fisherInfoLim t θ_star := by
      have hpd := hF_star_pd.inv.dotProduct_mulVec_pos ht_ne
      simpa only [limQuadForm_def, star_trivial] using hpd
    let g : ℝ := limQuadForm fisherInfoLim t θ_star
    obtain ⟨_, hui_all⟩ := prop_Z4_reg hEx hB hC hBC arr hconv
    have hK_z2 := (isUnifIntegrable_iff.mp (hui_all t)).2
    obtain ⟨hs_ratio, hs_pos⟩ :=
      reg_bvm_uncondVar_ratio_tendsto arr hBvM1 hBvM2 hconv ht hv_pos
    have hV_prob := reg_bvm_condVar_ratio_tendstoInMeasure arr hBvM1 hBvM2 hconv ht hv_pos
    let X : (k : ℕ) → ℕ → arr.Ω (k + m) → ℝ :=
      fun k j ω ↦ ⟪t, regDiffSeq (arr.row (k + m) (Nat.le_add_left m k)) (j + 1) ω⟫
    let S_inf : (k : ℕ) → arr.Ω (k + m) → ℝ :=
      fun k ω ↦ ⟪t, arr.rowThetaLimit k ω - arr.θ_init (k + m)⟫
    have hZ4_mv_row (k : ℕ) : SatisfiesFourthMomentPolyBoundMv
        (M.toMultivariateModel (arr.row (k + m) (Nat.le_add_left m k)).n
          (arr.row (k + m) (Nat.le_add_left m k)).hn_pos) :=
      reg_fourthMoment_toMultivariate (arr.row (k + m) (Nat.le_add_left m k)).hn_pos
        ⟨B, C, hB, hC, by rw [arr.row_sample_size]; exact hBC (k + m) (Nat.le_add_left m k)⟩
    have hEx_mv_row (k : ℕ) : SatisfiesExistenceMv
        (M.toMultivariateModel (arr.row (k + m) (Nat.le_add_left m k)).n
          (arr.row (k + m) (Nat.le_add_left m k)).hn_pos) := by
      have hn_ge : m ≤ (arr.row (k + m) (Nat.le_add_left m k)).n := by
        rw [arr.row_sample_size]; exact Nat.le_add_left m k
      exact (hEx _ hn_ge).toMultivariate (arr.row (k + m) (Nat.le_add_left m k)).hn_pos
    have hmds_row (k : ℕ) : IsTailSumMartingaleDiffSeq
        ((arr.row (k + m) (Nat.le_add_left m k)).toMultivariateProcess.projDiffSeq t)
        (tailShiftFiltration (arr.row (k + m) (Nat.le_add_left m k)).ℱ
          (arr.row (k + m) (Nat.le_add_left m k)).N₀)
        (arr.row (k + m) (Nat.le_add_left m k)).P :=
      lem_L2_mv_proj_tailSumMartingaleDiffSeq (hEx_mv_row k)
        (prop_Z4_mv_satisfiesUI (hEx_mv_row k) (hZ4_mv_row k)
          (arr.row (k + m) (Nat.le_add_left m k)).toMultivariateProcess) t
    have hproj_eq (k j : ℕ) :
        (arr.row (k + m) (Nat.le_add_left m k)).toMultivariateProcess.projDiffSeq t j =
          X k j := by
      ext ω
      have hgt : (arr.row (k + m) (Nat.le_add_left m k)).N₀ < j + 1 := by
        rw [arr.row_N0_eq_zero]; omega
      have hidx : (arr.row (k + m) (Nat.le_add_left m k)).N₀ + 1 + j = j + 1 := by
        rw [arr.row_N0_eq_zero]; omega
      rw [MultivariateResamplingProcess.projDiffSeq_def,
        MultivariateResamplingProcess.diffSeq_def]
      dsimp only [X]
      rw [regDiffSeq_def]
      simp only [(arr.row (k + m) (Nat.le_add_left m k)).toMultivariateProcess_def, hidx,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot, Nat.add_sub_cancel]
    have hmda : IsInfiniteMartingaleDiffArray X
        (fun k ↦ (arr.row (k + m) (Nat.le_add_left m k)).ℱ)
        (fun k ↦ (arr.row (k + m) (Nat.le_add_left m k)).P) := by
      refine isInfiniteMartingaleDiffArray_iff.mpr ⟨fun k j ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨hsm, hmem, hint, hce⟩ := (isTailSumMartingaleDiffSeq_iff.mp (hmds_row k)).1 j
        rw [tailShiftFiltration_apply, arr.row_N0_eq_zero, Nat.zero_add] at hsm hce
        rw [hproj_eq k j] at hsm hmem hint hce
        exact ⟨hsm, hmem, hint, hce⟩
      · simpa only [hproj_eq k] using (isTailSumMartingaleDiffSeq_iff.mp (hmds_row k)).2
    have hS_meas (k : ℕ) : AEMeasurable (S_inf k) ((arr.row (k + m) (Nat.le_add_left m k)).P) :=
      ((continuous_const.inner continuous_id).measurable.comp
        ((measurable_regRowThetaLimit arr k).sub measurable_const)).aemeasurable
    have hS_lim (k : ℕ) : Tendsto (fun j_lim ↦ eLpNorm
        ((fun ω ↦ ∑ j ∈ Finset.range j_lim, X k j ω) - S_inf k) 2
        (arr.row (k + m) (Nat.le_add_left m k)).P) atTop (𝓝 0) := by
      have ht_lim := (hmds_row k).tendsto_tail_limitProcess 0
      have hae := regRow_limitProcess_inner_ae_eq hEx hB hC hBC arr t k
      refine ht_lim.2.1.congr fun j_lim ↦ eLpNorm_congr_ae (hae.mono fun ω hω ↦ ?_)
      dsimp only [Pi.sub_apply, S_inf]
      exact congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun j _ ↦ by rw [Nat.zero_add, hproj_eq k j]) hω
    have hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ ↦
        (infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k)⁻¹ *
          ∑' j : ℕ, ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X
              (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) < |X k j ω'|},
            X k j ω ^ 2 ∂(arr.row (k + m) (Nat.le_add_left m k)).P) atTop (𝓝 0) := by
      intro ε hε
      have hev_s : ∀ᶠ k in atTop, g / 2 ≤ (tailInvSqSum (k + m))⁻¹ *
          infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k :=
        (Metric.tendsto_nhds.mp hs_ratio (g / 2) (half_pos hv_pos)).mono fun k hk_r ↦ by
          have := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hk_r)).2; linarith
      refine tendsto_order.mpr ⟨fun a ha ↦ .of_forall fun k ↦ ?_, fun δ hδ ↦ ?_⟩
      · refine ha.trans_le (mul_nonneg (inv_nonneg.mpr (infiniteRowUncondVar_nonneg _ _ k))
          (tsum_nonneg fun j ↦ ?_))
        have hX_m : Measurable (X k j) :=
          (continuous_const.inner continuous_id).measurable.comp
            ((((arr.row (k + m) _).stronglyMeasurable_θ (j + 1)).mono
              ((arr.row (k + m) _).ℱ.le _)).measurable.sub
              (((arr.row (k + m) _).stronglyMeasurable_θ j).mono
              ((arr.row (k + m) _).ℱ.le _)).measurable)
        exact setIntegral_nonneg_ae (measurableSet_Ioi.preimage hX_m.norm)
          (.of_forall fun _ _ ↦ sq_nonneg _)
      · let η_tol : ℝ := (δ / 2) / (2 / g)
        have hη_pos : 0 < η_tol := by positivity
        obtain ⟨K_ui, hK_ui_nn, hK_ui⟩ := hK_z2 η_tol hη_pos
        let thr : ℝ := max (Real.sqrt K_ui) 1
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (thr ^ 2 / (ε ^ 2 * (g / 2)))
        filter_upwards [hev_s, hs_pos, eventually_ge_atTop N₀] with k hsk hs_p hkN₀
        let n := k + m
        let hn : m ≤ n := Nat.le_add_left m k
        have hr_pos' : 0 < tailInvSqSum n := tailInvSqSum_pos n
        have hs_inv_le :
            (infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k)⁻¹ ≤
              (2 / g) * (tailInvSqSum n)⁻¹ := by
          have h1 : tailInvSqSum n * (g / 2) ≤
              infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k := by
            have := mul_le_mul_of_nonneg_left hsk hr_pos'.le
            rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at this
          calc (infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k)⁻¹
              ≤ (tailInvSqSum n * (g / 2))⁻¹ :=
                inv_anti₀ (mul_pos hr_pos' (half_pos hv_pos)) h1
            _ = (2 / g) * (tailInvSqSum n)⁻¹ := by field_simp [hr_pos'.ne', hv_pos.ne']
        have hX_meas (j : ℕ) : Measurable (X k j) :=
          (continuous_const.inner continuous_id).measurable.comp
            ((((arr.row n hn).stronglyMeasurable_θ (j + 1)).mono
              ((arr.row n hn).ℱ.le _)).measurable.sub
              (((arr.row n hn).stronglyMeasurable_θ j).mono
              ((arr.row n hn).ℱ.le _)).measurable)
        have hterm (j : ℕ) :
            ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X
                (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) < |X k j ω'|},
              X k j ω ^ 2 ∂(arr.row n hn).P ≤ ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * η_tol := by
          have hgt : (arr.row n hn).N₀ < j + 1 := by rw [arr.row_N0_eq_zero n hn]; omega
          have ha_pos : 0 < ((n + 1 + j : ℕ) : ℝ)⁻¹ := by positivity
          have hX_eq (ω : arr.Ω n) : X k j ω =
              ((n + 1 + j : ℕ) : ℝ)⁻¹ * ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ := by
            dsimp only [X]
            rw [regDiffSeq_def, RegressionResamplingProcess.naturalGradSeq_def,
              (arr.row n hn).update_eq (j + 1) hgt ω, add_sub_cancel_left, Nat.add_sub_cancel,
              real_inner_smul_right, arr.row_step_eq n hn (j + 1)]
            have hidx : n + (j + 1) = n + 1 + j := by omega
            rw [hidx]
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
              infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) := by
            have h1 : thr ^ 2 < ε ^ 2 * (g / 2) * (n : ℝ) := by
              have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n)
              have hpos : 0 < ε ^ 2 * (g / 2) := by positivity
              have hN₀' : thr ^ 2 < ε ^ 2 * (g / 2) * (N₀ : ℝ) := by
                have := (div_lt_iff₀ hpos).mp hN₀; rwa [mul_comm] at this
              nlinarith [sq_pos_of_pos hε, half_pos hv_pos]
            have hK_le_thr : K_ui ≤ thr ^ 2 :=
              (Real.sq_sqrt hK_ui_nn).symm.trans_le
                (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
            have hs_ge' : tailInvSqSum n * (g / 2) ≤
                infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k := by
              have := mul_le_mul_of_nonneg_left hsk hr_pos'.le
              rwa [mul_inv_cancel_left₀ hr_pos'.ne'] at this
            have h2 : ε ^ 2 * (g / 2) * ((n + 1 : ℕ) : ℝ) ≤
                ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 *
                  infiniteRowUncondVar X
                    (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) := by
              calc ε ^ 2 * (g / 2) * ((n + 1 : ℕ) : ℝ)
                  ≤ ε ^ 2 * (g / 2) * (((n + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum n) :=
                    mul_le_mul_of_nonneg_left h_ir2 (by positivity)
                _ = ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 * (tailInvSqSum n * (g / 2))) := by ring
                _ ≤ ε ^ 2 * (((n + 1 + j : ℕ) : ℝ) ^ 2 *
                      infiniteRowUncondVar X
                        (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_ge' (sq_nonneg _))
                      (sq_nonneg _)
            have hn_lt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
            nlinarith [sq_pos_of_pos hε, half_pos hv_pos]
          have hsub : {ω' | ε * Real.sqrt (infiniteRowUncondVar X
              (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) < |X k j ω'|} ⊆
              {ω' | K_ui < |⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω'⟫ ^ 2|} := by
            intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
            have hsq := pow_lt_pow_left₀ hω (by positivity) two_ne_zero
            rw [mul_pow, Real.sq_sqrt hs_p.le, hX_eq ω, abs_mul, abs_of_pos ha_pos, mul_pow,
              ← div_lt_iff₀' (sq_pos_of_pos ha_pos), inv_pow, div_inv_eq_mul, mul_comm,
              sq_abs] at hsq
            rw [abs_of_nonneg (sq_nonneg _)]
            exact hK_lt.trans (by linarith)
          have hn_ge : m ≤ (arr.row n hn).n := by rw [arr.row_sample_size n hn]; exact hn
          have hEx_mv := (hEx _ hn_ge).toMultivariate (arr.row n hn).hn_pos
          have hle0 : (arr.row n hn).toMultivariateProcess.n ≤ j := by
            simp only [(arr.row n hn).toMultivariateProcess_def,
              arr.row_N0_eq_zero n hn]; exact Nat.zero_le _
          obtain ⟨hZ2_int, _⟩ :=
            (arr.row n hn).toMultivariateProcess.integrable_and_condExp_inner_naturalGrad_sq
              hEx_mv hle0 t
          have heq_z : (fun ω ↦
              ⟪t, (arr.row n hn).toMultivariateProcess.naturalGradSeq (j + 1) ω⟫ ^ 2) =
              fun ω ↦ ⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2 := by
            ext ω
            have hmem := (arr.row n hn).X_mem_support (j + 1) hgt ω
            rw [MultivariateResamplingProcess.naturalGradSeq_def]
            simp only [(arr.row n hn).toMultivariateProcess_def, Nat.add_sub_cancel]
            rw [toMultivariateModel_naturalGrad_of_mem M (arr.row n hn).n (arr.row n hn).hn_pos
              _ _ hmem]
            rfl
          rw [heq_z] at hZ2_int
          have hrew : (fun ω ↦ X k j ω ^ 2) = fun ω ↦
              ((n + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
                |⟪t, (arr.row n hn).naturalGradSeq (j + 1) ω⟫ ^ 2| := by
            ext ω; rw [hX_eq ω, mul_pow, abs_of_nonneg (sq_nonneg _)]
          rw [hrew, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (setIntegral_mono_set hZ2_int.abs.integrableOn
            (.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset).trans (hK_ui (k, j))
        have hsum_lhs : Summable (fun j : ℕ ↦
            ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X
                (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) < |X k j ω'|},
              X k j ω ^ 2 ∂(arr.row n hn).P) :=
          Summable.of_nonneg_of_le
            (fun j ↦ setIntegral_nonneg_ae (measurableSet_Ioi.preimage (hX_meas j).norm)
              (.of_forall fun _ _ ↦ sq_nonneg _))
            hterm ((summable_tailInvSqSum n).mul_right η_tol)
        have htsum_le : (∑' j : ℕ,
            ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X
                (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) < |X k j ω'|},
              X k j ω ^ 2 ∂(arr.row n hn).P) ≤ tailInvSqSum n * η_tol :=
          (Summable.tsum_le_tsum hterm hsum_lhs
            ((summable_tailInvSqSum n).mul_right η_tol)).trans_eq tsum_mul_right
        calc (infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k)⁻¹ *
              ∑' j : ℕ, ∫ ω in {ω' | ε * Real.sqrt (infiniteRowUncondVar X
                  (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) < |X k j ω'|},
                X k j ω ^ 2 ∂(arr.row n hn).P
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
    let c : ℕ → ℝ := fun k ↦ Real.sqrt ((tailInvSqSum (k + m))⁻¹ *
      infiniteRowUncondVar X (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k)
    let d : ℕ → ℝ := fun k ↦ (c k)⁻¹
    have hc_lim : Tendsto c atTop (𝓝 (Real.sqrt g)) :=
      (Real.continuous_sqrt.tendsto g).comp hs_ratio
    have hc_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hv_pos
    have hd_lim : Tendsto d atTop (𝓝 (Real.sqrt g)⁻¹) := hc_lim.inv₀ hc_pos.ne'
    have hd_pos : 0 < (Real.sqrt g)⁻¹ := inv_pos.mpr hc_pos
    have hd_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ ↦
        ((arr.row (k + m) (Nat.le_add_left m k)).P).real {ω | ε ≤ |d k - (Real.sqrt g)⁻¹|})
        atTop (𝓝 0) := by
      intro ε hε
      refine tendsto_const_nhds.congr' (((Metric.tendsto_nhds.mp hd_lim) ε hε).mono fun k hk_d ↦ ?_)
      have hemp : {ω : arr.Ω (k + m) | ε ≤ |d k - (Real.sqrt g)⁻¹|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        simpa [Real.dist_eq] using hk_d
      dsimp only; rw [hemp, measureReal_empty]
    let d_sq : ℝ≥0 := NNReal.mk (((Real.sqrt g)⁻¹) ^ 2) (sq_nonneg _)
    have hlaw_y : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ((1 : ℝ≥0) / d_sq))
        (gaussianReal 0 v_star) := by
      have hv_eq : (1 : ℝ≥0) / d_sq = v_star := by
        have hv_pos' : 0 < t.ofLp ⬝ᵥ ((fisherInfoLim θ_star)⁻¹).mulVec t.ofLp := hv_pos
        apply NNReal.coe_injective
        rw [NNReal.coe_div, NNReal.coe_one]
        simp only [d_sq, v_star, g, limQuadForm_def, NNReal.coe_mk, inv_pow,
          Real.sq_sqrt hv_pos'.le, max_eq_right hv_pos'.le, one_div, inv_inv]
      rw [hv_eq]; exact HasLaw.id
    have hdiv := ProbabilityTheory.TendstoInDistribution.add_div_gaussianReal_of_tendstoInMeasure
      hclt_s (W := fun _ _ ↦ (0 : ℝ)) (D := fun k _ ↦ d k)
      (HasLaw.id (μ := gaussianReal 0 1)) hd_pos.ne'
      (fun _ ↦ aemeasurable_const)
      (fun ε hε ↦ tendsto_const_nhds.congr fun k ↦ by
        have hemp : {ω : arr.Ω (k + m) | ε ≤ |(0 : ℝ)|} = ∅ := by
          ext ω; simp [not_le_of_gt hε]
        rw [hemp, measureReal_empty])
      (fun _ ↦ aemeasurable_const) hd_prob hlaw_y
    have heq_ev : ∀ᶠ k in atTop,
        (fun ω ↦ (S_inf k ω / Real.sqrt (infiniteRowUncondVar X
          (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) + 0) / d k) =
        (fun ω ↦ (Real.sqrt (tailInvSqSum (k + m)))⁻¹ *
          ⟪t, arr.rowThetaLimit k ω - arr.θ_init (k + m)⟫) := by
      filter_upwards [hs_pos] with k hsk
      ext ω
      have hr_pos' : 0 < tailInvSqSum (k + m) := tailInvSqSum_pos (k + m)
      dsimp only [d, c, S_inf]
      rw [add_zero, div_inv_eq_mul, Real.sqrt_mul (inv_nonneg.mpr hr_pos'.le), Real.sqrt_inv]
      have hsqrt_s : Real.sqrt (infiniteRowUncondVar X
          (fun i ↦ (arr.row (i + m) (Nat.le_add_left m i)).P) k) ≠ 0 :=
        (Real.sqrt_pos.mpr hsk).ne'
      field_simp [hsqrt_s]
    exact hdiv.congr' (fun k ↦ (hS_meas k).const_mul ((Real.sqrt (tailInvSqSum (k + m)))⁻¹))
      (heq_ev.mono fun k hk_e ↦ Eventually.of_forall fun ω ↦ congrFun hk_e ω)
      (Eventually.of_forall fun _ ↦ rfl)

/-- **Fixed-Design Regression Bernstein–von Mises Theorem (deterministic `θ_n → θ^*`)**:
under Assumptions G.3 (`\ref{app:as:bvm_reg}`) and G.4 (`\ref{app:as:bvm_reg2}`), if `θ_n → θ^*`,
then `r_{k+m}⁻¹ (θ_{k+m, ∞} - θ_{k+m}) → N_p(0, ℐ(θ^*)⁻¹)` in distribution as `k → ∞`. -/
theorem th_bvm_reg {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    {θ_star : EuclideanSpace ℝ (Fin p)}
    {fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ}
    (arr : DoubleIndexedRegressionArray M m)
    (hBvM1 : SatisfiesBvMReg1 M m arr.θ_init fisherInfoLim θ_star)
    (hBvM2 : SatisfiesBvMReg2 M m θ_star fisherInfoLim)
    (hconv : Tendsto arr.θ_init atTop (𝓝 θ_star)) :
    TendstoInDistribution
      (fun k ω ↦ (Real.sqrt (tailInvSqSum (k + m)))⁻¹ •
        (arr.rowThetaLimit k ω - arr.θ_init (k + m)))
      atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (fun k ↦ (arr.row (k + m) (Nat.le_add_left m k)).P)
      (multivariateGaussian 0 (fisherInfoLim θ_star)⁻¹) := by
  have hS_psd : ((fisherInfoLim θ_star)⁻¹).PosSemidef := hBvM1.2.2.inv.posSemidef
  let Y : (k : ℕ) → arr.Ω (k + m) → EuclideanSpace ℝ (Fin p) :=
    fun k ω ↦ (Real.sqrt (tailInvSqSum (k + m)))⁻¹ • (arr.rowThetaLimit k ω - arr.θ_init (k + m))
  have hY_meas (k : ℕ) : Measurable (Y k) :=
    (measurable_const (a := (Real.sqrt (tailInvSqSum (k + m)))⁻¹)).smul
      ((measurable_regRowThetaLimit arr k).sub measurable_const)
  refine cramer_wold_multivariateGaussian_varying hY_meas hS_psd fun u ↦ ?_
  have hcw := th_bvm_reg_cw arr hBvM1 hBvM2 hconv u
  have hfn_eq : (fun k ω ↦ ⟪Y k ω, u⟫) =
      fun k ω ↦ (Real.sqrt (tailInvSqSum (k + m)))⁻¹ *
        ⟪u, arr.rowThetaLimit k ω - arr.θ_init (k + m)⟫ := by
    ext k ω; dsimp only [Y]; rw [real_inner_smul_left, real_inner_comm]
  have hu_nn : 0 ≤ u.ofLp ⬝ᵥ ((fisherInfoLim θ_star)⁻¹).mulVec u.ofLp := by
    simpa only [star_trivial] using hS_psd.dotProduct_mulVec_nonneg u.ofLp
  have hvar_eq : NNReal.mk (u.ofLp ⬝ᵥ ((fisherInfoLim θ_star)⁻¹).mulVec u.ofLp) hu_nn =
      NNReal.mk (max 0 (u.ofLp ⬝ᵥ ((fisherInfoLim θ_star)⁻¹).mulVec u.ofLp)) (le_max_left _ _) := by
    apply NNReal.coe_injective; simp [max_eq_right hu_nn]
  rw [hfn_eq, hvar_eq]
  exact hcw

/-- **Theorem 6 (`\ref{th:bvm_as_reg}`, Almost-Sure Fixed-Design Regression Bernstein–von Mises
Theorem)**: under Assumptions G.3 (`\ref{app:as:bvm_reg}`) and G.4 (`\ref{app:as:bvm_reg2}`), if
`θ_hat_n` is strongly consistent for `θ^*` under `P^*` (`θ_hat_n → θ^*` `P^*`-almost surely), then
`P^*`-almost surely the conditional martingale posterior satisfies
`r_{k+m}⁻¹ (θ_{k+m, ∞} - θ_hat_{k+m}) → N_p(0, ℐ(θ^*)⁻¹)` in distribution as `k → ∞`. -/
theorem th_bvm_as_reg {p q : ℕ} {𝒴 Ω_obs : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω_obs]
    {M : RegressionParametricModel p q 𝒴} {m : ℕ}
    {θ_star : EuclideanSpace ℝ (Fin p)}
    {fisherInfoLim : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ}
    {P_obs : Measure Ω_obs} {θ_hat : ℕ → Ω_obs → EuclideanSpace ℝ (Fin p)}
    (h_cons : ∀ᵐ ω_obs ∂P_obs, Tendsto (fun n ↦ θ_hat n ω_obs) atTop (𝓝 θ_star))
    (arr : Ω_obs → DoubleIndexedRegressionArray M m)
    (h_init : ∀ ω_obs n, (arr ω_obs).θ_init n = θ_hat n ω_obs)
    (hBvM1 : ∀ᵐ ω_obs ∂P_obs,
      SatisfiesBvMReg1 M m (arr ω_obs).θ_init fisherInfoLim θ_star)
    (hBvM2 : SatisfiesBvMReg2 M m θ_star fisherInfoLim) :
    ∀ᵐ ω_obs ∂P_obs,
      TendstoInDistribution
        (fun k ω ↦ (Real.sqrt (tailInvSqSum (k + m)))⁻¹ •
          ((arr ω_obs).rowThetaLimit k ω - θ_hat (k + m) ω_obs))
        atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (fun k ↦ ((arr ω_obs).row (k + m) (Nat.le_add_left m k)).P)
        (multivariateGaussian 0 (fisherInfoLim θ_star)⁻¹) := by
  filter_upwards [h_cons, hBvM1] with ω_obs hω h1
  have hconv : Tendsto (arr ω_obs).θ_init atTop (𝓝 θ_star) := by
    have heq : (arr ω_obs).θ_init = fun n ↦ θ_hat n ω_obs := funext fun n ↦ h_init ω_obs n
    rwa [heq]
  have hreg := th_bvm_reg (arr ω_obs) h1 hBvM2 hconv
  refine hreg.congr' (fun k ↦ (((measurable_regRowThetaLimit (arr ω_obs) k).sub
    measurable_const).const_smul ((Real.sqrt (tailInvSqSum (k + m)))⁻¹)).aemeasurable)
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  rw [h_init ω_obs (k + m)]

end RegressionBvMMain

end Papers.arxiv_2410_17692
