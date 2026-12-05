module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v1, https://arxiv.org/abs/2408.09661v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.GradientConsistencyCore

/-!
# Gradient Consistency of the Smoothing Approximation

Clarke and Bouligand gradient consistency of the smoothing solution mapping
$(y_r^\rho, s_r^\rho)$ as $(r, \rho, x) \to (0^+, \bar{\rho}, \bar{x})$ (Theorem 3.2(a)–(b)).

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.infDist_fderiv_smoothing_clarkeBoundSet_lt`,
  `BilevelProblem.infDist_fderiv_smoothing_primal_clarkeBoundSet_lt`,
  `BilevelProblem.mem_clarkeBoundSet_of_tendsto_fderiv_smoothing`,
  `BilevelProblem.exists_subseq_tendsto_mem_clarkeBoundSet`.
- `Papers.arxiv_2408_09661.BilevelProblem.infDist_fderiv_smoothing_bouligandBoundSet_lt`,
  `BilevelProblem.infDist_fderiv_smoothing_primal_bouligandBoundSet_lt`,
  `BilevelProblem.mem_bouligandBoundSet_of_tendsto_fderiv_smoothing`,
  `BilevelProblem.exists_subseq_tendsto_mem_bouligandBoundSet`.

## Source correspondence

- `arXiv:2408.09661v1`, Section 3.1 (`Theorem \ref{distance-v}`, lines 1641-1815).
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sol (l m : ℕ) := WithLp 2 (Euc l × Euc m)

private lemma lpInj {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma lpNormLe {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

namespace BilevelProblem

variable {d l m p q : ℕ}

private lemma fderiv_smoothing_core (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    {δ : ℝ} (hδ : 0 < δ)
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε') :
    ∃ δ₀ > (0 : ℝ), δ₀ ≤ δ ∧ ∃ μ > (0 : ℝ), ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      (∀ r ρ : ℝ, 0 < r → 0 < ρ →
        WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₀ →
        ∀ x ∈ Metric.ball xBar δ₀,
          ‖fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x‖ ≤ B₀) ∧
      ∀ {ε : ℝ}, 0 < ε →
        let ηw := ε / (4 * (μ * ((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * (B₀ + 1) +
          ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1)))
        ∃ δ₁ > (0 : ℝ), δ₁ ≤ δ₀ ∧
          ∀ r ρ : ℝ, 0 < r → 0 < ρ →
            WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₁ →
            ∀ x ∈ Metric.ball xBar δ₁,
              ∃ wTilde : Fin m → ℝ,
                (∀ i : Fin m, wTilde i ∈ Set.Icc (0 : ℝ) 1) ∧
                diagEuclideanCLM wTilde ∈
                  clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) ∧
                (∀ i : Fin m, i ∉ P.biactiveSet xBar yBar uBar →
                  |P.sbalWeight r ρ x (ySm r ρ x) (sSm r ρ x) i - wTilde i| ≤ ηw) ∧
                (∀ i : Fin m, i ∈ P.biactiveSet xBar yBar uBar →
                  wTilde i = P.sbalWeight r ρ x (ySm r ρ x) (sSm r ρ x) i) ∧
                ∀ W' : Euc m →L[ℝ] Euc m, ∀ w' : Fin m → ℝ,
                  W' = diagEuclideanCLM w' → (∀ i : Fin m, w' i ∈ Set.Icc (0 : ℝ) 1) →
                  W' ∈ clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) →
                  ‖P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x) - W'‖ ≤ ηw →
                  ∃ VTilde ∈ P.clarkeBoundSet xBar yBar uBar,
                    (∃ W₀, W₀ = W' ∧
                      ∃ e : Sol l m ≃L[ℝ] Sol l m,
                        e.toContinuousLinearMap = P.kktOperatorA xBar yBar uBar W₀ ∧
                        VTilde = -e.symm.toContinuousLinearMap.comp
                          (P.kktOperatorRhs xBar yBar uBar W₀)) ∧
                    ‖fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x -
                      VTilde‖ < ε := by
  obtain ⟨δA, hδA, μA, hμA, hinvA⟩ :=
    P.exists_uniform_bound_kktOperatorA_inv hsmooth hkkt hsr
  obtain ⟨δB, hδB, μB, hμB, hinvB⟩ :=
    P.exists_uniform_sbal_inverse_bound hsmooth hkkt hsr hρBar
  let μ : ℝ := max μA μB
  have hμ : 0 < μ := lt_of_lt_of_le hμA (le_max_left _ _)
  rcases P.contPartialDerivs hsmooth with ⟨hc_gy, hc_gx, hc_hyy, hc_hxy⟩
  have hg_c : Continuous (fun xy : Euc d × Euc l ↦ P.lowerIneq xy.1 xy.2) :=
    (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous
  let M_b : ℝ := ‖P.lowerLagrangianHessianXY xBar yBar uBar‖ +
    ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1
  have hM_b : 0 ≤ M_b := by positivity
  let B₀ : ℝ := μ * M_b
  have hB₀ : 0 ≤ B₀ := by positivity
  have hr_lt_of_ball : ∀ {t : ℝ} (ht : 0 < t) {r ρ : ℝ}, 0 < r →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) t → r < t := by
    intro t _ r ρ hr hrρ
    have h1 : |r - 0| ≤ ‖WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar)‖ := by
      simpa [Real.norm_eq_abs] using
        WithLp.norm_fst_le (x := WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar))
    have h2 := Metric.mem_ball.mp hrρ
    rw [dist_eq_norm] at h2
    have h3 := h1.trans_lt h2
    rwa [sub_zero, abs_of_pos hr] at h3
  have hprod_mem_ball : ∀ {t : ℝ} {x : Euc d} {y : Euc l} {s : Euc m},
      ‖x - xBar‖ < t → ‖WithLp.toLp 2 (y, s) - WithLp.toLp 2 (yBar, uBar)‖ < t →
      ((x, y), s) ∈ Metric.ball ((xBar, yBar), uBar) t := fun {t x y s} hx hys ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    exact max_lt (max_lt hx ((WithLp.norm_fst_le (x := WithLp.toLp 2 (y, s) -
      WithLp.toLp 2 (yBar, uBar))).trans_lt hys))
      ((WithLp.norm_snd_le (x := WithLp.toLp 2 (y, s) - WithLp.toLp 2 (yBar, uBar))).trans_lt hys)
  have hnear_nhd : ∀ᶠ p : (Euc d × Euc l) × Euc m in 𝓝 ((xBar, yBar), uBar),
      ‖P.lowerLagrangianHessianXY p.1.1 p.1.2 p.2 -
        P.lowerLagrangianHessianXY xBar yBar uBar‖ < 1 / 2 ∧
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' p.1.2) p.1.1 -
        fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ < 1 / 2 := by
    have h1 := (Metric.tendsto_nhds.mp (hc_hxy.tendsto ((xBar, yBar), uBar)) (1 / 2)
      (by norm_num)).mono fun _ h ↦ by rw [dist_eq_norm] at h; exact h
    have h2 := (Metric.tendsto_nhds.mp ((hc_gx.comp continuous_fst).tendsto ((xBar, yBar), uBar))
      (1 / 2) (by norm_num)).mono fun _ h ↦ by rw [dist_eq_norm] at h; exact h
    exact h1.and h2
  obtain ⟨η_b, hη_b, hη_b_ball⟩ := Metric.mem_nhds_iff.mp hnear_nhd
  obtain ⟨η_s0, hη_s0, hsm_s0⟩ := hsm_tend (min (δB / 2) η_b) (lt_min (half_pos hδB) hη_b)
  let δ₀ : ℝ := min (min δ (δB / 2)) (min η_b η_s0)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ (half_pos hδB)) (lt_min hη_b hη_s0)
  have hδ₀_δ : δ₀ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hV_bd : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₀ →
      ∀ x ∈ Metric.ball xBar δ₀,
        ‖fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x‖ ≤ B₀ := by
    intro r ρ hr hρ hrρ x hx
    have hr_lt : r < η_s0 :=
      hr_lt_of_ball hη_s0 hr (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
        hrρ)
    have hrρ_δ : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ :=
      Metric.ball_subset_ball hδ₀_δ hrρ
    have hrρ_δB : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δB :=
      Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)) hrρ
    have hrρ_s0 : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η_s0 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hrρ
    have hx_δ : x ∈ Metric.ball xBar δ := Metric.ball_subset_ball hδ₀_δ hx
    have hx_s0 : x ∈ Metric.ball xBar η_s0 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx
    have hys_b := hsm_s0 r ρ hr hr_lt hρ hrρ_s0 x hx_s0
    have hx_dist : ‖x - xBar‖ < δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hxys_δB : WithLp.toLp 2 (x, WithLp.toLp 2 (ySm r ρ x, sSm r ρ x)) ∈
        Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) δB := by
      rw [Metric.mem_ball, dist_eq_norm, show WithLp.toLp 2 (x, WithLp.toLp 2 (ySm r ρ x,
          sSm r ρ x)) - WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar)) =
        WithLp.toLp 2 (x - xBar, WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) -
          WithLp.toLp 2 (yBar, uBar)) from lpInj rfl rfl]
      have hx_hB : ‖x - xBar‖ < δB / 2 :=
        hx_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hys_hB : ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ <
          δB / 2 := hys_b.trans_le (min_le_left _ _)
      exact (lpNormLe _ _).trans_lt (by linarith)
    have hp_b := hη_b_ball (hprod_mem_ball
      (hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hys_b.trans_le (min_le_right _ _)))
    have hC0 := hsm_on r ρ hr hρ hrρ_δ x hx_δ
    have hdiff_x := hsm_diff r ρ hr hρ hrρ_δ x hx_δ
    have hroot : ∀ᶠ x' in 𝓝 x, P.sbalMapC r ρ x' (ySm r ρ x') (sSm r ρ x') = 0 :=
      (Metric.isOpen_ball.eventually_mem hx_δ).mono fun x' hx' ↦ hsm_on r ρ hr hρ hrρ_δ x' hx'
    have himpl := P.sbalOperator_comp_fderiv_add_rhs_eq_zero hsmooth hr hρ hroot hdiff_x
    obtain ⟨eB, heB, heB_norm⟩ :=
      hasBoundedInverseCLM_iff.mp (hinvB r ρ hr hρ hrρ_δB _ hxys_δB).2
    have hV_eq : fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x =
        -eB.symm.toContinuousLinearMap.comp
          (P.sbalOperatorRhs r ρ x (ySm r ρ x) (sSm r ρ x)) := by
      have hB_eq : (P.sbalOperatorB r ρ x (ySm r ρ x) (sSm r ρ x)).comp
          (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x) =
          -P.sbalOperatorRhs r ρ x (ySm r ρ x) (sSm r ρ x) := eq_neg_of_add_eq_zero_right himpl
      ext dx
      have h1 := DFunLike.congr_fun hB_eq dx
      simp only [ContinuousLinearMap.comp_apply, neg_apply] at h1 ⊢
      have heB' : (eB : Sol l m →L[ℝ] Sol l m) =
          P.sbalOperatorB r ρ x (ySm r ρ x) (sSm r ρ x) := heB
      calc (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x) dx
          = eB.symm (eB ((fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x) dx)) :=
            (eB.symm_apply_apply _).symm
        _ = eB.symm ((eB : Sol l m →L[ℝ] Sol l m)
              ((fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x) dx)) := rfl
        _ = eB.symm (-(P.sbalOperatorRhs r ρ x (ySm r ρ x) (sSm r ρ x)) dx) := by rw [heB', h1]
        _ = -eB.symm ((P.sbalOperatorRhs r ρ x (ySm r ρ x) (sSm r ρ x)) dx) := map_neg _ _
    have hW_id : ‖P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x) -
        ContinuousLinearMap.id ℝ (Euc m)‖ ≤ 1 := by
      rw [P.sbalDiagW_def, show diagEuclideanCLM (P.sbalWeight r ρ x (ySm r ρ x) (sSm r ρ x)) -
          ContinuousLinearMap.id ℝ (Euc m) =
          diagEuclideanCLM (fun i ↦ P.sbalWeight r ρ x (ySm r ρ x) (sSm r ρ x) i - 1) by
        ext v i; simp [diagEuclideanCLM_apply]; ring]
      exact norm_diagEuclideanCLM_le zero_le_one fun i ↦ abs_le.mpr
        ⟨by linarith [(P.sbalWeight_mem_Icc hr hρ x (ySm r ρ x) (sSm r ρ x) i).1],
         by linarith [(P.sbalWeight_mem_Icc hr hρ x (ySm r ρ x) (sSm r ρ x) i).2]⟩
    have hrhs_bd : ‖P.sbalOperatorRhs r ρ x (ySm r ρ x) (sSm r ρ x)‖ ≤ M_b := by
      rw [(P.sbalOps_eq_kktOps hρ hC0).2, P.kktOperatorRhs_def]
      refine (norm_colCLM_le _ _).trans ?_
      have hxy_bd : ‖P.lowerLagrangianHessianXY x (ySm r ρ x) (sSm r ρ x)‖ ≤
          ‖P.lowerLagrangianHessianXY xBar yBar uBar‖ + 1 / 2 := by
        simpa [sub_add_cancel] using (norm_sub_le (P.lowerLagrangianHessianXY x (ySm r ρ x)
          (sSm r ρ x) - P.lowerLagrangianHessianXY xBar yBar uBar)
          (-P.lowerLagrangianHessianXY xBar yBar uBar)).trans (by
          rw [norm_neg]; linarith [hp_b.1])
      have hgx_bd : ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x‖ ≤
          ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1 / 2 := by
        simpa [sub_add_cancel] using (norm_sub_le
          (fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x -
            fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar)
          (-fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar)).trans (by
          rw [norm_neg]; linarith [hp_b.2])
      have hcomp_bd : ‖(P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x) -
            ContinuousLinearMap.id ℝ (Euc m)).comp
            (fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x)‖ ≤
          ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1 / 2 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul hW_id hgx_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      dsimp only [M_b]; linarith
    rw [hV_eq, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (heB_norm.trans (le_max_right _ _)) hrhs_bd (norm_nonneg _) hμ.le)
  refine ⟨δ₀, hδ₀, hδ₀_δ, μ, hμ, B₀, hB₀, hV_bd, fun {ε} hε ↦ ?_⟩
  let ηw := ε / (4 * (μ * ((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * (B₀ + 1) +
    ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1)))
  have hηw : 0 < ηw := by positivity
  obtain ⟨δw, hδw, hweight⟩ := P.exists_sbalWeight_approx hkkt hηw
  have hε_nhd : ∀ᶠ p : (Euc d × Euc l) × Euc m in 𝓝 ((xBar, yBar), uBar),
      ‖P.lowerIneq p.1.1 p.1.2 - P.lowerIneq xBar yBar‖ < δw ∧
      ‖p.2 - uBar‖ < δw ∧
      ‖fderiv ℝ (P.lowerIneq p.1.1) p.1.2 - fderiv ℝ (P.lowerIneq xBar) yBar‖ <
        min 1 (ε / (16 * μ * (B₀ + 1))) ∧
      ‖P.lowerLagrangianHessianYY p.1.1 p.1.2 p.2 -
        P.lowerLagrangianHessianYY xBar yBar uBar‖ < ε / (8 * μ * (B₀ + 1)) ∧
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' p.1.2) p.1.1 -
        fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ < min 1 (ε / (8 * μ)) ∧
      ‖P.lowerLagrangianHessianXY p.1.1 p.1.2 p.2 -
        P.lowerLagrangianHessianXY xBar yBar uBar‖ < ε / (8 * μ) := by
    have h1 := (Metric.tendsto_nhds.mp ((hg_c.comp continuous_fst).tendsto ((xBar, yBar), uBar))
      δw hδw).mono fun _ h ↦ by rw [dist_eq_norm] at h; exact h
    have h2 := (Metric.tendsto_nhds.mp (continuous_snd.tendsto ((xBar, yBar), uBar))
      δw hδw).mono fun _ h ↦ by rw [dist_eq_norm] at h; exact h
    have h3 := (Metric.tendsto_nhds.mp ((hc_gy.comp continuous_fst).tendsto ((xBar, yBar), uBar))
      _ (lt_min zero_lt_one (by positivity : 0 < ε / (16 * μ * (B₀ + 1))))).mono fun _ h ↦ by
        rw [dist_eq_norm] at h; exact h
    have h4 := (Metric.tendsto_nhds.mp (hc_hyy.tendsto ((xBar, yBar), uBar))
      _ (by positivity : 0 < ε / (8 * μ * (B₀ + 1)))).mono fun _ h ↦ by
        rw [dist_eq_norm] at h; exact h
    have h5 := (Metric.tendsto_nhds.mp ((hc_gx.comp continuous_fst).tendsto ((xBar, yBar), uBar))
      _ (lt_min zero_lt_one (by positivity : 0 < ε / (8 * μ)))).mono fun _ h ↦ by
        rw [dist_eq_norm] at h; exact h
    have h6 := (Metric.tendsto_nhds.mp (hc_hxy.tendsto ((xBar, yBar), uBar))
      _ (by positivity : 0 < ε / (8 * μ))).mono fun _ h ↦ by
        rw [dist_eq_norm] at h; exact h
    exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  obtain ⟨η_ε, hη_ε, hη_ε_ball⟩ := Metric.mem_nhds_iff.mp hε_nhd
  obtain ⟨η_s1, hη_s1, hsm_s1⟩ := hsm_tend η_ε hη_ε
  let δ₁ : ℝ := min δ₀ (min η_ε η_s1)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (lt_min hη_ε hη_s1)
  refine ⟨δ₁, hδ₁, min_le_left _ _, fun r ρ hr hρ hrρ x hx ↦ ?_⟩
  have hrρ_δ₀ : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₀ :=
    Metric.ball_subset_ball (min_le_left _ _) hrρ
  have hx_δ₀ : x ∈ Metric.ball xBar δ₀ := Metric.ball_subset_ball (min_le_left _ _) hx
  have hr_lt : r < η_s1 :=
    hr_lt_of_ball hη_s1 hr (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
      hrρ)
  have hys_b := hsm_s1 r ρ hr hr_lt hρ
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hrρ) x
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)
  have hx_ε : ‖x - xBar‖ < η_ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      (Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hg_c, hs_c, hgy_c, hhyy_c, hgx_c, hhxy_c⟩ := hη_ε_ball (hprod_mem_ball hx_ε hys_b)
  have hC0 := hsm_on r ρ hr hρ (Metric.ball_subset_ball (hδ₀_δ.trans' (min_le_left _ _)) hrρ)
    x (Metric.ball_subset_ball (hδ₀_δ.trans' (min_le_left _ _)) hx)
  have hdiff_x := hsm_diff r ρ hr hρ (Metric.ball_subset_ball (hδ₀_δ.trans' (min_le_left _ _)) hrρ)
    x (Metric.ball_subset_ball (hδ₀_δ.trans' (min_le_left _ _)) hx)
  have hroot : ∀ᶠ x' in 𝓝 x, P.sbalMapC r ρ x' (ySm r ρ x') (sSm r ρ x') = 0 :=
    (Metric.isOpen_ball.eventually_mem
      (Metric.ball_subset_ball (hδ₀_δ.trans' (min_le_left _ _)) hx)).mono fun x' hx' ↦
        hsm_on r ρ hr hρ (Metric.ball_subset_ball (hδ₀_δ.trans' (min_le_left _ _)) hrρ) x' hx'
  have himpl := P.sbalOperator_comp_fderiv_add_rhs_eq_zero hsmooth hr hρ hroot hdiff_x
  rw [(P.sbalOps_eq_kktOps hρ hC0).1, (P.sbalOps_eq_kktOps hρ hC0).2] at himpl
  have hV_bd0 := hV_bd r ρ hr hρ hrρ_δ₀ x hx_δ₀
  obtain ⟨wTilde, hwT_icc, hwT_cj, hwT_nbi, hwT_bi⟩ := hweight hr hρ hC0 hg_c hs_c
  refine ⟨wTilde, hwT_icc, hwT_cj, hwT_nbi, hwT_bi, fun W' w' hW' hw'_icc hW'_cj hW'_diff ↦ ?_⟩
  rcases mem_clarkeJacobian_negOrthantProj_iff.mp hW'_cj with
    ⟨w₀, hW₀, hw₀_pos, hw₀_neg, _⟩
  have hw'_eq_w₀ : w' = w₀ := funext fun i ↦ by
    have h1 : diagEuclideanCLM w' (EuclideanSpace.single i (1 : ℝ)) i =
        diagEuclideanCLM w₀ (EuclideanSpace.single i (1 : ℝ)) i :=
      congr_arg (fun T : Euc m →L[ℝ] Euc m ↦ T (EuclideanSpace.single i (1 : ℝ)) i)
        (hW'.symm.trans hW₀)
    simpa [diagEuclideanCLM_apply] using h1
  rcases (P.isLowerKKT_iff_gradient).mp hkkt with ⟨hg_le, hu_nn, hcompl, _⟩
  have hw'_pos : ∀ i : Fin m, 0 < uBar i → w' i = 0 := fun i hui ↦ by
    have hgi := (mul_eq_zero.mp (hcompl i)).resolve_left hui.ne'
    simpa [hw'_eq_w₀] using hw₀_pos i (by simp [hgi, hui])
  have hw'_neg : ∀ i : Fin m, P.lowerIneq xBar yBar i < 0 → w' i = 1 := fun i hgi ↦ by
    have hui := (mul_eq_zero.mp (hcompl i)).resolve_right hgi.ne
    simpa [hw'_eq_w₀] using hw₀_neg i (by simp [hui, hgi])
  obtain ⟨e, he, he_norm⟩ := hasBoundedInverseCLM_iff.mp
    (hinvA xBar yBar uBar w' (Metric.mem_ball_self hδA) (Metric.mem_ball_self hδA)
      hw'_icc hw'_pos hw'_neg)
  rw [← hW'] at he
  let VTilde := -e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs xBar yBar uBar W')
  refine ⟨VTilde, (P.mem_clarkeBoundSet_iff).mpr ⟨W', hW'_cj, e, he, rfl⟩,
    ⟨W', rfl, e, he, rfl⟩, ?_⟩
  have hAV : P.kktOperatorRhs xBar yBar uBar W' +
      (P.kktOperatorA xBar yBar uBar W').comp VTilde = 0 := by
    have hcomp : (P.kktOperatorA xBar yBar uBar W').comp VTilde =
        -P.kktOperatorRhs xBar yBar uBar W' := by
      ext dx; dsimp only [VTilde]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg, ← he]
      exact congr_arg Neg.neg (e.apply_symm_apply _)
    rw [hcomp, add_neg_cancel]
  have hpert := norm_sub_kktSol_le hμ.le ⟨e, he, he_norm.trans (le_max_left _ _)⟩ himpl hAV
  obtain ⟨hAdiff, hRdiff⟩ := P.kktOps_sub_uniform_le
    (P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x)) hw'_icc
  rw [← hW'] at hAdiff hRdiff
  have hgy_bd : ‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x)‖ + 1 ≤
      ‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2 := by
    have h1 := norm_sub_le (fderiv ℝ (P.lowerIneq x) (ySm r ρ x) -
      fderiv ℝ (P.lowerIneq xBar) yBar) (-fderiv ℝ (P.lowerIneq xBar) yBar)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
    linarith [hgy_c.trans_le (min_le_left _ _)]
  have hgx_bd : ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x‖ ≤
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1 := by
    have h1 := norm_sub_le (fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x -
      fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar)
      (-fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
    linarith [hgx_c.trans_le (min_le_left _ _)]
  let V := fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x
  have hW_term : μ * (((‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x)‖ + 1) *
        ‖P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x) - W'‖) * ‖V‖ +
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x‖ *
        ‖P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x) - W'‖) ≤ ε / 4 := by
    have h1 : ((‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x)‖ + 1) * ‖V‖ +
          ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x‖) ≤
        ((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * (B₀ + 1) +
          ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1) := by
      have hmul : (‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x)‖ + 1) * ‖V‖ ≤
          (‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * (B₀ + 1) :=
        mul_le_mul hgy_bd (hV_bd0.trans (by linarith)) (norm_nonneg _) (by positivity)
      linarith
    have hden : 0 < μ * ((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * (B₀ + 1) +
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1) := by positivity
    calc μ * (((‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x)‖ + 1) *
          ‖P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x) - W'‖) * ‖V‖ +
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x‖ *
          ‖P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x) - W'‖)
        = (μ * ((‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x)‖ + 1) * ‖V‖ +
            ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x‖)) *
            ‖P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x) - W'‖ := by ring
      _ ≤ (μ * ((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * (B₀ + 1) +
            ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1)) * ηw :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hμ.le) hW'_diff (norm_nonneg _) (by positivity)
      _ = ε / 4 := by dsimp only [ηw]; field_simp [hden.ne']
  have hY_term : μ * ((‖P.lowerLagrangianHessianYY x (ySm r ρ x) (sSm r ρ x) -
        P.lowerLagrangianHessianYY xBar yBar uBar‖ +
      2 * ‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x) - fderiv ℝ (P.lowerIneq xBar) yBar‖) * ‖V‖) ≤
      ε / 4 := by
    have hB1 : 0 < B₀ + 1 := by positivity
    have hsum : ‖P.lowerLagrangianHessianYY x (ySm r ρ x) (sSm r ρ x) -
          P.lowerLagrangianHessianYY xBar yBar uBar‖ +
        2 * ‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x) - fderiv ℝ (P.lowerIneq xBar) yBar‖ ≤
        ε / (4 * μ * (B₀ + 1)) := by
      have hgy' := hgy_c.trans_le (min_le_right _ _)
      have hcalc : ε / (8 * μ * (B₀ + 1)) + 2 * (ε / (16 * μ * (B₀ + 1))) =
          ε / (4 * μ * (B₀ + 1)) := by field_simp [hμ.ne', hB1.ne']; ring
      linarith [hhyy_c]
    have hmul : (‖P.lowerLagrangianHessianYY x (ySm r ρ x) (sSm r ρ x) -
          P.lowerLagrangianHessianYY xBar yBar uBar‖ +
        2 * ‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x) - fderiv ℝ (P.lowerIneq xBar) yBar‖) * ‖V‖ ≤
        (ε / (4 * μ * (B₀ + 1))) * (B₀ + 1) :=
      mul_le_mul hsum (hV_bd0.trans (by linarith)) (norm_nonneg _) (by positivity)
    calc μ * ((‖P.lowerLagrangianHessianYY x (ySm r ρ x) (sSm r ρ x) -
          P.lowerLagrangianHessianYY xBar yBar uBar‖ +
        2 * ‖fderiv ℝ (P.lowerIneq x) (ySm r ρ x) - fderiv ℝ (P.lowerIneq xBar) yBar‖) * ‖V‖)
        ≤ μ * ((ε / (4 * μ * (B₀ + 1))) * (B₀ + 1)) :=
          mul_le_mul_of_nonneg_left hmul hμ.le
      _ = ε / 4 := by field_simp [hμ.ne', hB1.ne']
  have hX_term : μ * (‖P.lowerLagrangianHessianXY x (ySm r ρ x) (sSm r ρ x) -
        P.lowerLagrangianHessianXY xBar yBar uBar‖ +
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x -
        fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖) ≤ ε / 4 := by
    have hsum : ‖P.lowerLagrangianHessianXY x (ySm r ρ x) (sSm r ρ x) -
          P.lowerLagrangianHessianXY xBar yBar uBar‖ +
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (ySm r ρ x)) x -
          fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ ≤ ε / (4 * μ) := by
      have hgx' := hgx_c.trans_le (min_le_right _ _)
      have hcalc : ε / (8 * μ) + ε / (8 * μ) = ε / (4 * μ) := by field_simp [hμ.ne']; ring
      linarith [hhxy_c]
    exact (mul_le_mul_of_nonneg_left hsum hμ.le).trans_eq (by field_simp [hμ.ne'])
  have htot : μ * (‖P.kktOperatorA x (ySm r ρ x) (sSm r ρ x)
        (P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x)) - P.kktOperatorA xBar yBar uBar W'‖ * ‖V‖ +
      ‖P.kktOperatorRhs x (ySm r ρ x) (sSm r ρ x)
        (P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x)) - P.kktOperatorRhs xBar yBar uBar W'‖) ≤
      3 * ε / 4 := by
    have hcomb := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hAdiff (norm_nonneg V)) hRdiff) hμ.le
    linarith
  exact hpert.trans_lt (htot.trans_lt (by linarith))

private lemma infDist_primalProj_lt_of_infDist_lt
    {S : Set (Euc d →L[ℝ] Sol l m)} (hne : S.Nonempty) (hcomp : IsCompact S)
    {yF : Euc d → Euc l} {sF : Euc d → Euc m} {x : Euc d}
    (hdiff : DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (yF x', sF x')) x)
    {ε : ℝ}
    (hinf : Metric.infDist (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (yF x', sF x')) x) S < ε) :
    Metric.infDist (fderiv ℝ yF x)
      ((fun V ↦ (primalProjCLM (Euc l) (Euc m)).comp V) '' S) < ε := by
  have hcomp_eq : fderiv ℝ yF x = (primalProjCLM (Euc l) (Euc m)).comp
      (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (yF x', sF x')) x) := by
    have h_eq : yF =ᶠ[𝓝 x]
        (primalProjCLM (Euc l) (Euc m)) ∘ fun x' ↦ WithLp.toLp 2 (yF x', sF x') :=
      Eventually.of_forall fun x' ↦ (primalProjCLM_apply (WithLp.toLp 2 (yF x', sF x'))).symm
    exact (((primalProjCLM (Euc l) (Euc m)).hasFDerivAt.comp x
      hdiff.hasFDerivAt).congr_of_eventuallyEq h_eq).fderiv
  obtain ⟨VTilde, hVT_mem, hVT_eq⟩ := hcomp.exists_infDist_eq_dist hne
    (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (yF x', sF x')) x)
  rw [hVT_eq] at hinf
  have hproj_norm : ‖primalProjCLM (Euc l) (Euc m)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [primalProjCLM_apply, one_mul]; exact WithLp.norm_fst_le (x := v)
  have hdist_le : dist (fderiv ℝ yF x) ((primalProjCLM (Euc l) (Euc m)).comp VTilde) ≤
      dist (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (yF x', sF x')) x) VTilde := by
    rw [hcomp_eq, dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg _)).trans_eq (one_mul _))
  exact (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hVT_mem)).trans_lt
    (hdist_le.trans_lt hinf)

/-! ### Theorem 3.2(a): Clarke Gradient Consistency -/

/-- Theorem 3.2(a): full `(y, s)` gradient consistency in the Clarke upper-bound sense:
for any $\varepsilon > 0$, sufficiently close smoothing parameters $(r, \rho) \to (0^+, \bar{\rho})$
and $x \to \bar{x}$ satisfy $\mathrm{dist}(D_x (y_r^\rho, s_r^\rho)(x), M(\bar{x})) <
\varepsilon$. -/
theorem infDist_fderiv_smoothing_clarkeBoundSet_lt (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    {δ : ℝ} (hδ : 0 < δ)
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > (0 : ℝ), δ₁ ≤ δ ∧
      ∀ r ρ : ℝ, 0 < r → 0 < ρ →
        WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₁ →
        ∀ x ∈ Metric.ball xBar δ₁,
          Metric.infDist (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
            (P.clarkeBoundSet xBar yBar uBar) < ε := by
  obtain ⟨δ₀, _, hδ₀_δ, μ, _, B₀, _, _, hcore⟩ := P.fderiv_smoothing_core hsmooth hkkt hsr hρBar
    hδ hsm_on hsm_diff hsm_tend
  obtain ⟨δ₁, hδ₁, hδ₁_δ₀, hpt⟩ := hcore hε
  refine ⟨δ₁, hδ₁, hδ₁_δ₀.trans hδ₀_δ, fun r ρ hr hρ hrρ x hx ↦ ?_⟩
  obtain ⟨wTilde, hwT_icc, hwT_cj, hwT_nbi, hwT_bi, happrox⟩ := hpt r ρ hr hρ hrρ x hx
  have hW_diff : ‖P.sbalDiagW r ρ x (ySm r ρ x) (sSm r ρ x) - diagEuclideanCLM wTilde‖ ≤
      ε / (4 * (μ * ((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * (B₀ + 1) +
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1))) := by
    rw [P.sbalDiagW_def, show diagEuclideanCLM (P.sbalWeight r ρ x (ySm r ρ x) (sSm r ρ x)) -
        diagEuclideanCLM wTilde = diagEuclideanCLM (fun i ↦ P.sbalWeight r ρ x (ySm r ρ x)
          (sSm r ρ x) i - wTilde i) by ext v i; simp [diagEuclideanCLM_apply]; ring]
    refine norm_diagEuclideanCLM_le (by positivity) fun i ↦ ?_
    by_cases hbi : i ∈ P.biactiveSet xBar yBar uBar
    · rw [hwT_bi i hbi, sub_self, abs_zero]; positivity
    · exact hwT_nbi i hbi
  obtain ⟨VTilde, hVT_mem, _, hV_lt⟩ :=
    happrox (diagEuclideanCLM wTilde) wTilde rfl hwT_icc hwT_cj hW_diff
  exact (Metric.infDist_le_dist_of_mem hVT_mem).trans_lt (by simpa [dist_eq_norm] using hV_lt)

/-- Primal projection of Theorem 3.2(a): $\mathrm{dist}(D_x y_r^\rho(x), M_y(\bar{x})) <
\varepsilon$ for $(r, \rho, x)$ sufficiently close to $(0^+, \bar{\rho}, \bar{x})$. -/
theorem infDist_fderiv_smoothing_primal_clarkeBoundSet_lt (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    {δ : ℝ} (hδ : 0 < δ)
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > (0 : ℝ), δ₁ ≤ δ ∧
      ∀ r ρ : ℝ, 0 < r → 0 < ρ →
        WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₁ →
        ∀ x ∈ Metric.ball xBar δ₁,
          Metric.infDist (fderiv ℝ (ySm r ρ) x) (P.clarkePrimalBoundSet xBar yBar uBar) < ε := by
  obtain ⟨δ₁, hδ₁, hδ₁_δ, hfull⟩ :=
    P.infDist_fderiv_smoothing_clarkeBoundSet_lt hsmooth hkkt hsr hρBar hδ hsm_on hsm_diff hsm_tend
      hε
  refine ⟨δ₁, hδ₁, hδ₁_δ, fun r ρ hr hρ hrρ x hx ↦ ?_⟩
  rw [P.clarkePrimalBoundSet_def]
  exact infDist_primalProj_lt_of_infDist_lt (P.isNonempty_clarkeBoundSet hsmooth hkkt hsr)
    (P.isCompact_clarkeBoundSet hsmooth hkkt hsr)
    (hsm_diff r ρ hr hρ (Metric.ball_subset_ball hδ₁_δ hrρ) x (Metric.ball_subset_ball hδ₁_δ hx))
    (hfull r ρ hr hρ hrρ x hx)

/-- Theorem 3.2(a) limsup inclusion: every cluster point of
$D_x (y_r^\rho, s_r^\rho)(x)$ as $(r, \rho, x) \to (0^+, \bar{\rho}, \bar{x})$ belongs to
$M(\bar{x})$. -/
theorem mem_clarkeBoundSet_of_tendsto_fderiv_smoothing (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    {δ : ℝ} (hδ : 0 < δ)
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε')
    {rSeq ρSeq : ℕ → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hr_pos : ∀ k : ℕ, 0 < rSeq k) (hρ_pos : ∀ k : ℕ, 0 < ρSeq k)
    (hr_lim : Tendsto rSeq atTop (𝓝 0)) (hρ_lim : Tendsto ρSeq atTop (𝓝 ρBar))
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar))
    {V : EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))}
    (hV_lim : Tendsto (fun k : ℕ ↦ fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm (rSeq k) (ρSeq k) x',
      sSm (rSeq k) (ρSeq k) x')) (xSeq k)) atTop (𝓝 V)) :
    V ∈ P.clarkeBoundSet xBar yBar uBar := by
  have hrρ_lim : Tendsto (fun k ↦ WithLp.toLp 2 (rSeq k, ρSeq k)) atTop
      (𝓝 (WithLp.toLp 2 ((0 : ℝ), ρBar))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto _).comp
      (hr_lim.prodMk_nhds hρ_lim)
  have hinf0 : Tendsto (fun k : ℕ ↦ Metric.infDist
      (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm (rSeq k) (ρSeq k) x', sSm (rSeq k) (ρSeq k) x'))
        (xSeq k)) (P.clarkeBoundSet xBar yBar uBar)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, _, hlt⟩ :=
      P.infDist_fderiv_smoothing_clarkeBoundSet_lt hsmooth hkkt hsr hρBar hδ hsm_on hsm_diff
        hsm_tend hε
    filter_upwards [hrρ_lim.eventually (Metric.ball_mem_nhds _ hδ₁),
      hx_lim.eventually (Metric.ball_mem_nhds _ hδ₁)] with k hrρk hxk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hlt (rSeq k) (ρSeq k) (hr_pos k) (hρ_pos k) hrρk (xSeq k) hxk
  have hinf_lim : Tendsto (fun k : ℕ ↦ Metric.infDist
      (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm (rSeq k) (ρSeq k) x', sSm (rSeq k) (ρSeq k) x'))
        (xSeq k)) (P.clarkeBoundSet xBar yBar uBar)) atTop
      (𝓝 (Metric.infDist V (P.clarkeBoundSet xBar yBar uBar))) :=
    (Metric.continuous_infDist_pt (P.clarkeBoundSet xBar yBar uBar)).continuousAt.tendsto.comp
      hV_lim
  have hz : Metric.infDist V (P.clarkeBoundSet xBar yBar uBar) = 0 :=
    tendsto_nhds_unique hinf_lim hinf0
  exact ((P.isCompact_clarkeBoundSet hsmooth hkkt hsr).isClosed.mem_iff_infDist_zero
    (P.isNonempty_clarkeBoundSet hsmooth hkkt hsr)).mpr hz

/-- Theorem 3.2(a) nonemptiness of the outer limit: along any sequence $(r_k, \rho_k, x_k) \to
(0^+, \bar{\rho}, \bar{x})$, there exists a convergent subsequence of
$D_x (y_{r_k}^{\rho_k}, s_{r_k}^{\rho_k})(x_k)$ with limit in $M(\bar{x})$. -/
theorem exists_subseq_tendsto_mem_clarkeBoundSet (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    {δ : ℝ} (hδ : 0 < δ)
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε')
    {rSeq ρSeq : ℕ → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hr_pos : ∀ k : ℕ, 0 < rSeq k) (hρ_pos : ∀ k : ℕ, 0 < ρSeq k)
    (hr_lim : Tendsto rSeq atTop (𝓝 0)) (hρ_lim : Tendsto ρSeq atTop (𝓝 ρBar))
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) :
    ∃ V ∈ P.clarkeBoundSet xBar yBar uBar, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j : ℕ ↦ fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm (rSeq (φ j)) (ρSeq (φ j)) x',
        sSm (rSeq (φ j)) (ρSeq (φ j)) x')) (xSeq (φ j))) atTop (𝓝 V) := by
  obtain ⟨δ₀, hδ₀, _, _, _, B₀, hB₀, hV_bd, _⟩ := P.fderiv_smoothing_core hsmooth hkkt hsr hρBar
    hδ hsm_on hsm_diff hsm_tend
  have hrρ_lim : Tendsto (fun k ↦ WithLp.toLp 2 (rSeq k, ρSeq k)) atTop
      (𝓝 (WithLp.toLp 2 ((0 : ℝ), ρBar))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto _).comp
      (hr_lim.prodMk_nhds hρ_lim)
  let f : ℕ → (Euc d →L[ℝ] Sol l m) := fun k ↦
    fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm (rSeq k) (ρSeq k) x', sSm (rSeq k) (ρSeq k) x'))
      (xSeq k)
  obtain ⟨K₀, hK₀⟩ := ((hrρ_lim.eventually (Metric.ball_mem_nhds _ hδ₀)).and
    (hx_lim.eventually (Metric.ball_mem_nhds _ hδ₀))).exists_forall_of_atTop
  let g : ℕ → (Euc d →L[ℝ] Sol l m) := fun k ↦ f (k + K₀)
  have hg_mem : ∀ k : ℕ, g k ∈ Metric.closedBall (0 : Euc d →L[ℝ] Sol l m) B₀ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨hrρk, hxk⟩ := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    exact hV_bd _ _ (hr_pos _) (hρ_pos _) hrρk _ hxk
  obtain ⟨V, _, φ, hφ, hV_lim⟩ :=
    (isCompact_closedBall (0 : Euc d →L[ℝ] Sol l m) B₀).tendsto_subseq hg_mem
  let ψ : ℕ → ℕ := fun j ↦ φ j + K₀
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) K₀
  have hV_lim' : Tendsto (fun j ↦ f (ψ j)) atTop (𝓝 V) := hV_lim
  exact ⟨V, P.mem_clarkeBoundSet_of_tendsto_fderiv_smoothing hsmooth hkkt hsr hρBar hδ hsm_on
    hsm_diff hsm_tend (fun j ↦ hr_pos (ψ j)) (fun j ↦ hρ_pos (ψ j))
    (hr_lim.comp hψ.tendsto_atTop) (hρ_lim.comp hψ.tendsto_atTop)
    (hx_lim.comp hψ.tendsto_atTop) hV_lim', ψ, hψ, hV_lim'⟩

/-! ### Theorem 3.2(b): Bouligand Gradient Consistency -/

/-- Theorem 3.2(b): Bouligand gradient consistency under the little-$o$ separation condition
$r = o((g_i(x, y_r^\rho(x)) + \rho (s_r^\rho(x))_i)^2)$ on the biactive index set
$\bar{\mathcal{J}}$. -/
theorem infDist_fderiv_smoothing_bouligandBoundSet_lt (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    {δ : ℝ} (hδ : 0 < δ)
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε')
    (hlittleO : ∀ c > (0 : ℝ), ∃ δo > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δo →
      ∀ x ∈ Metric.ball xBar δo, ∀ i ∈ P.biactiveSet xBar yBar uBar,
        r ≤ c * (P.lowerIneq x (ySm r ρ x) i + ρ * sSm r ρ x i) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > (0 : ℝ), δ₁ ≤ δ ∧
      ∀ r ρ : ℝ, 0 < r → 0 < ρ →
        WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₁ →
        ∀ x ∈ Metric.ball xBar δ₁,
          Metric.infDist (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
            (P.bouligandBoundSet xBar yBar uBar) < ε := by
  obtain ⟨δ₀, _, hδ₀_δ, μ, _, B₀, _, _, hcore⟩ := P.fderiv_smoothing_core hsmooth hkkt hsr hρBar
    hδ hsm_on hsm_diff hsm_tend
  obtain ⟨δ₁, hδ₁, hδ₁_δ₀, hpt⟩ := hcore hε
  let ηw := ε / (4 * (μ * ((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * (B₀ + 1) +
    ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1)))
  have hηw : 0 < ηw := by positivity
  let c₀ : ℝ := ηw / (2 * max 1 ((3 / 2 * ρBar) ^ 2))
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨δo, hδo, hlittleO_bd⟩ := hlittleO c₀ hc₀
  let δ₂ : ℝ := min δ₁ (min δo (ρBar / 2))
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ (lt_min hδo (half_pos hρBar))
  refine ⟨δ₂, hδ₂, (min_le_left _ _).trans (hδ₁_δ₀.trans hδ₀_δ), fun r ρ hr hρ hrρ x hx ↦ ?_⟩
  have hrρ_δ₁ := Metric.ball_subset_ball (min_le_left _ _) hrρ
  have hx_δ₁ := Metric.ball_subset_ball (min_le_left _ _) hx
  have hrρ_δo := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hrρ
  have hx_δo := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
  have hρ_ub : ρ ≤ 3 / 2 * ρBar := by
    have h1 : |ρ - ρBar| ≤ ‖WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar)‖ := by
      simpa [Real.norm_eq_abs] using
        WithLp.norm_snd_le (x := WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar))
    have h2 := Metric.mem_ball.mp hrρ
    rw [dist_eq_norm] at h2
    have h3 : |ρ - ρBar| < ρBar / 2 :=
      h1.trans_lt (h2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(abs_lt.mp h3).2]
  obtain ⟨wTilde, hwT_icc, hwT_cj, hwT_nbi, _, happrox⟩ := hpt r ρ hr hρ hrρ_δ₁ x hx_δ₁
  obtain ⟨wB, hwB_icc, hwB_bj, hW_diff⟩ := P.exists_bouligand_wB_approx hkkt hr hρ hρ_ub hηw
    hwT_icc hwT_cj hwT_nbi (fun i hbi ↦ hlittleO_bd r ρ hr hρ hrρ_δo x hx_δo i hbi)
  obtain ⟨VTilde, _, ⟨W₀, hW₀, e, he, hVT_eq⟩, hV_lt⟩ := happrox (diagEuclideanCLM wB) wB rfl
    hwB_icc (bouligandJacobian_subset_clarkeJacobian _ _ hwB_bj) hW_diff
  have hVT_B : VTilde ∈ P.bouligandBoundSet xBar yBar uBar :=
    (P.mem_bouligandBoundSet_iff).mpr ⟨W₀, hW₀ ▸ hwB_bj, e, he, hVT_eq⟩
  exact (Metric.infDist_le_dist_of_mem hVT_B).trans_lt (by simpa [dist_eq_norm] using hV_lt)

/-- Primal projection of Theorem 3.2(b): $\mathrm{dist}(D_x y_r^\rho(x), M_y^B(\bar{x})) <
\varepsilon$ under the biactive little-$o$ separation condition. -/
theorem infDist_fderiv_smoothing_primal_bouligandBoundSet_lt (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    {δ : ℝ} (hδ : 0 < δ)
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε')
    (hlittleO : ∀ c > (0 : ℝ), ∃ δo > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δo →
      ∀ x ∈ Metric.ball xBar δo, ∀ i ∈ P.biactiveSet xBar yBar uBar,
        r ≤ c * (P.lowerIneq x (ySm r ρ x) i + ρ * sSm r ρ x i) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > (0 : ℝ), δ₁ ≤ δ ∧
      ∀ r ρ : ℝ, 0 < r → 0 < ρ →
        WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₁ →
        ∀ x ∈ Metric.ball xBar δ₁,
          Metric.infDist (fderiv ℝ (ySm r ρ) x)
            (P.bouligandPrimalBoundSet xBar yBar uBar) < ε := by
  obtain ⟨δ₁, hδ₁, hδ₁_δ, hfull⟩ :=
    P.infDist_fderiv_smoothing_bouligandBoundSet_lt hsmooth hkkt hsr hρBar hδ hsm_on hsm_diff
      hsm_tend hlittleO hε
  refine ⟨δ₁, hδ₁, hδ₁_δ, fun r ρ hr hρ hrρ x hx ↦ ?_⟩
  rw [P.bouligandPrimalBoundSet_def]
  exact infDist_primalProj_lt_of_infDist_lt (P.isNonempty_bouligandBoundSet hsmooth hkkt hsr)
    (P.isCompact_bouligandBoundSet hsmooth hkkt hsr)
    (hsm_diff r ρ hr hρ (Metric.ball_subset_ball hδ₁_δ hrρ) x (Metric.ball_subset_ball hδ₁_δ hx))
    (hfull r ρ hr hρ hrρ x hx)

/-- Theorem 3.2(b) sequential limsup inclusion: along any sequence $(r_k, \rho_k, x_k) \to
(0^+, \bar{\rho}, \bar{x})$ satisfying the sequential biactive little-$o$ condition, every
cluster point of $D_x (y_{r_k}^{\rho_k}, s_{r_k}^{\rho_k})(x_k)$ lies in $M^B(\bar{x})$. -/
theorem mem_bouligandBoundSet_of_tendsto_fderiv_smoothing (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    {δ : ℝ} (hδ : 0 < δ)
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε')
    {rSeq ρSeq : ℕ → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hr_pos : ∀ k : ℕ, 0 < rSeq k) (hρ_pos : ∀ k : ℕ, 0 < ρSeq k)
    (hr_lim : Tendsto rSeq atTop (𝓝 0)) (hρ_lim : Tendsto ρSeq atTop (𝓝 ρBar))
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar))
    (hlittleO : ∀ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ i ∈ P.biactiveSet xBar yBar uBar,
      rSeq k ≤ c * (P.lowerIneq (xSeq k) (ySm (rSeq k) (ρSeq k) (xSeq k)) i +
        ρSeq k * sSm (rSeq k) (ρSeq k) (xSeq k) i) ^ 2)
    {V : EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))}
    (hV_lim : Tendsto (fun k : ℕ ↦ fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm (rSeq k) (ρSeq k) x',
      sSm (rSeq k) (ρSeq k) x')) (xSeq k)) atTop (𝓝 V)) :
    V ∈ P.bouligandBoundSet xBar yBar uBar := by
  obtain ⟨_, _, _, μ, _, B₀, _, _, hcore⟩ := P.fderiv_smoothing_core hsmooth hkkt hsr hρBar
    hδ hsm_on hsm_diff hsm_tend
  have hrρ_lim : Tendsto (fun k ↦ WithLp.toLp 2 (rSeq k, ρSeq k)) atTop
      (𝓝 (WithLp.toLp 2 ((0 : ℝ), ρBar))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto _).comp
      (hr_lim.prodMk_nhds hρ_lim)
  have hinf0 : Tendsto (fun k : ℕ ↦ Metric.infDist
      (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm (rSeq k) (ρSeq k) x', sSm (rSeq k) (ρSeq k) x'))
        (xSeq k)) (P.bouligandBoundSet xBar yBar uBar)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, _, hpt⟩ := hcore hε
    let ηw := ε / (4 * (μ * ((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * (B₀ + 1) +
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1)))
    have hηw : 0 < ηw := by positivity
    let c₀ : ℝ := ηw / (2 * max 1 ((3 / 2 * ρBar) ^ 2))
    have hc₀ : 0 < c₀ := by positivity
    filter_upwards [hrρ_lim.eventually (Metric.ball_mem_nhds _ hδ₁),
      hx_lim.eventually (Metric.ball_mem_nhds _ hδ₁),
      hρ_lim.eventually (Icc_mem_nhds (by positivity : (0 : ℝ) < ρBar)
        (by linarith : ρBar < 3 / 2 * ρBar)),
      hlittleO c₀ hc₀] with k hrρk hxk hρ_bd hk_o
    obtain ⟨wTilde, hwT_icc, hwT_cj, hwT_nbi, _, happrox⟩ :=
      hpt (rSeq k) (ρSeq k) (hr_pos k) (hρ_pos k) hrρk (xSeq k) hxk
    obtain ⟨wB, hwB_icc, hwB_bj, hW_diff⟩ := P.exists_bouligand_wB_approx hkkt (hr_pos k)
      (hρ_pos k) hρ_bd.2 hηw hwT_icc hwT_cj hwT_nbi hk_o
    obtain ⟨VTilde, _, ⟨W₀, hW₀, e, he, hVT_eq⟩, hV_lt⟩ := happrox (diagEuclideanCLM wB) wB rfl
      hwB_icc (bouligandJacobian_subset_clarkeJacobian _ _ hwB_bj) hW_diff
    have hVT_B : VTilde ∈ P.bouligandBoundSet xBar yBar uBar :=
      (P.mem_bouligandBoundSet_iff).mpr ⟨W₀, hW₀ ▸ hwB_bj, e, he, hVT_eq⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_le_dist_of_mem hVT_B).trans_lt (by simpa [dist_eq_norm] using hV_lt)
  have hinf_lim : Tendsto (fun k : ℕ ↦ Metric.infDist
      (fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm (rSeq k) (ρSeq k) x', sSm (rSeq k) (ρSeq k) x'))
        (xSeq k)) (P.bouligandBoundSet xBar yBar uBar)) atTop
      (𝓝 (Metric.infDist V (P.bouligandBoundSet xBar yBar uBar))) :=
    (Metric.continuous_infDist_pt (P.bouligandBoundSet xBar yBar uBar)).continuousAt.tendsto.comp
      hV_lim
  have hz : Metric.infDist V (P.bouligandBoundSet xBar yBar uBar) = 0 :=
    tendsto_nhds_unique hinf_lim hinf0
  exact ((P.isCompact_bouligandBoundSet hsmooth hkkt hsr).isClosed.mem_iff_infDist_zero
    (P.isNonempty_bouligandBoundSet hsmooth hkkt hsr)).mpr hz

/-- Theorem 3.2(b) nonemptiness of the Bouligand outer limit under the sequential little-$o$
condition. -/
theorem exists_subseq_tendsto_mem_bouligandBoundSet (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar)
    {δ : ℝ} (hδ : 0 < δ)
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_diff : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ,
        DifferentiableAt ℝ (fun x' ↦ WithLp.toLp 2 (ySm r ρ x', sSm r ρ x')) x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε')
    {rSeq ρSeq : ℕ → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hr_pos : ∀ k : ℕ, 0 < rSeq k) (hρ_pos : ∀ k : ℕ, 0 < ρSeq k)
    (hr_lim : Tendsto rSeq atTop (𝓝 0)) (hρ_lim : Tendsto ρSeq atTop (𝓝 ρBar))
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar))
    (hlittleO : ∀ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ i ∈ P.biactiveSet xBar yBar uBar,
      rSeq k ≤ c * (P.lowerIneq (xSeq k) (ySm (rSeq k) (ρSeq k) (xSeq k)) i +
        ρSeq k * sSm (rSeq k) (ρSeq k) (xSeq k) i) ^ 2) :
    ∃ V ∈ P.bouligandBoundSet xBar yBar uBar, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j : ℕ ↦ fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySm (rSeq (φ j)) (ρSeq (φ j)) x',
        sSm (rSeq (φ j)) (ρSeq (φ j)) x')) (xSeq (φ j))) atTop (𝓝 V) := by
  obtain ⟨_, hmem, φ, hφ, hlim⟩ := P.exists_subseq_tendsto_mem_clarkeBoundSet hsmooth hkkt hsr
    hρBar hδ hsm_on hsm_diff hsm_tend hr_pos hρ_pos hr_lim hρ_lim hx_lim
  refine ⟨_, P.mem_bouligandBoundSet_of_tendsto_fderiv_smoothing hsmooth hkkt hsr hρBar hδ hsm_on
    hsm_diff hsm_tend (fun j ↦ hr_pos (φ j)) (fun j ↦ hρ_pos (φ j))
    (hr_lim.comp hφ.tendsto_atTop) (hρ_lim.comp hφ.tendsto_atTop) (hx_lim.comp hφ.tendsto_atTop)
    (fun c hc ↦ hφ.tendsto_atTop.eventually (hlittleO c hc)) hlim, φ, hφ, hlim⟩

end BilevelProblem

end Papers.arxiv_2408_09661
