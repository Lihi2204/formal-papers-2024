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
public import Papers.arxiv_2408_09661.IterationError

/-!
# Sensitivity Matrix Consistency Along EBSA Subsequences

Clarke and Bouligand consistency of the EBSA sensitivity operators $\tilde{V}_k$ and $V_k$ along
convergent $K_1$-subsequences at strongly regular lower-level KKT points (Remark 4.1), including
subsequential cluster inclusion in $M(\bar{x})$, $M_y(\bar{x})$, $M^B(\bar{x})$, and
$M_y^B(\bar{x})$.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.infDist_vtilde_clarkeBoundSet_tendsto_zero`,
  `BilevelProblem.exists_subseq_vtilde_mem_clarkeBoundSet`: Remark 4.1 Clarke sensitivity distance
  convergence and subsequential inclusion in $M(\bar{x})$ and $M_y(\bar{x})$.
- `Papers.arxiv_2408_09661.BilevelProblem.infDist_vtilde_bouligandBoundSet_tendsto_zero`,
  `BilevelProblem.exists_subseq_vtilde_mem_bouligandBoundSet`: Remark 4.1 Bouligand sensitivity
  distance convergence and subsequential inclusion in $M^B(\bar{x})$ and $M_y^B(\bar{x})$ under
  the biactive little-$o$ condition.

## Source correspondence

- `arXiv:2408.09661v1`, Section 4.1 (`Remark \ref{lipwv}`, lines 2345-2351).
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sol (l m : ℕ) := WithLp 2 (Euc l × Euc m)

namespace BilevelProblem

variable {d l m p q : ℕ}

/-! ### Remark 4.1: Sensitivity Matrix Consistency Along $K_1$-Subsequences -/

private lemma sbalKappa_div_and_weight_tendsto (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    (hkkt : P.IsLowerKKT xBar yBar uBar) {ρLim : ℝ} (hρLim : 0 < ρLim)
    {rSeq ρSeq : ℕ → ℝ} {xSeq : ℕ → Euc d} {ySeq : ℕ → Euc l} {sSeq : ℕ → Euc m}
    (_hr_pos : ∀ j, 0 < rSeq j) (_hρ_pos : ∀ j, 0 < ρSeq j)
    (hr_lim : Tendsto rSeq atTop (𝓝 0)) (hρ_lim : Tendsto ρSeq atTop (𝓝 ρLim))
    (hx_lim : Tendsto xSeq atTop (𝓝 xBar)) (hy_lim : Tendsto ySeq atTop (𝓝 yBar))
    (hs_lim : Tendsto sSeq atTop (𝓝 uBar)) :
    Tendsto (fun j ↦ WithLp.toLp 2 fun i : Fin m ↦
        P.sbalKappa (rSeq j) (ρSeq j) (xSeq j) (ySeq j) (sSeq j) i / ρSeq j) atTop (𝓝 uBar) ∧
      (∀ i : Fin m, 0 < uBar i → Tendsto (fun j ↦
        P.sbalWeight (rSeq j) (ρSeq j) (xSeq j) (ySeq j) (sSeq j) i) atTop (𝓝 0)) ∧
      (∀ i : Fin m, P.lowerIneq xBar yBar i < 0 → Tendsto (fun j ↦
        P.sbalWeight (rSeq j) (ρSeq j) (xSeq j) (ySeq j) (sSeq j) i) atTop (𝓝 1)) := by
  rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg_le, hu_nn, hcompl, _⟩
  have hg_cont : Continuous (fun xy : Euc d × Euc l ↦ P.lowerIneq xy.1 xy.2) :=
    (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous
  have hg_lim : ∀ i : Fin m, Tendsto (fun j ↦ P.lowerIneq (xSeq j) (ySeq j) i) atTop
      (𝓝 (P.lowerIneq xBar yBar i)) := fun i ↦
    ((EuclideanSpace.proj i : Euc m →L[ℝ] ℝ).continuous.comp hg_cont).tendsto (xBar, yBar) |>.comp
      (hx_lim.prodMk_nhds hy_lim)
  have ht_lim : ∀ i : Fin m, Tendsto (fun j ↦ ρSeq j * sSeq j i + P.lowerIneq (xSeq j) (ySeq j) i)
      atTop (𝓝 (ρLim * uBar i + P.lowerIneq xBar yBar i)) := fun i ↦
    (hρ_lim.mul (((EuclideanSpace.proj i : Euc m →L[ℝ] ℝ).continuous.tendsto uBar).comp
      hs_lim)).add (hg_lim i)
  have hrad_lim : ∀ i : Fin m, Tendsto (fun j ↦ Real.sqrt ((ρSeq j * sSeq j i +
      P.lowerIneq (xSeq j) (ySeq j) i) ^ 2 + 4 * rSeq j * ρSeq j)) atTop
      (𝓝 |ρLim * uBar i + P.lowerIneq xBar yBar i|) := fun i ↦ by
    have h0 := (((ht_lim i).pow 2).add
      (((tendsto_const_nhds (x := (4 : ℝ))).mul hr_lim).mul hρ_lim)).sqrt
    simpa [Real.sqrt_sq_eq_abs] using h0
  have hκ_coord : ∀ i : Fin m, Tendsto (fun j ↦
      P.sbalKappa (rSeq j) (ρSeq j) (xSeq j) (ySeq j) (sSeq j) i / ρSeq j) atTop (𝓝 (uBar i)) :=
    fun i ↦ by
      have h1 := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((hrad_lim i).add (ht_lim i))).div hρ_lim hρLim.ne')
      have heq_val : (1 / 2 : ℝ) * (|ρLim * uBar i + P.lowerIneq xBar yBar i| +
          (ρLim * uBar i + P.lowerIneq xBar yBar i)) / ρLim = uBar i := by
        rcases mul_eq_zero.mp (hcompl i) with hu0 | hg0
        · rw [hu0, mul_zero, zero_add, abs_of_nonpos (hg_le i)]; ring
        · rw [hg0, add_zero, abs_of_nonneg (mul_nonneg hρLim.le (hu_nn i))]
          field_simp [hρLim.ne']; ring
      rw [heq_val] at h1
      exact h1.congr fun j ↦ by
        dsimp only [Pi.div_apply]
        rw [P.sbalKappa_apply_eq_half_sqrt_add]
  have hz_lim : ∀ i : Fin m, Tendsto (fun j ↦
      P.sbalZ (rSeq j) (ρSeq j) (xSeq j) (ySeq j) (sSeq j) i) atTop
      (𝓝 ((1 / 2 : ℝ) * (|ρLim * uBar i + P.lowerIneq xBar yBar i| -
        (ρLim * uBar i + P.lowerIneq xBar yBar i)))) := fun i ↦
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((hrad_lim i).sub (ht_lim i))).congr fun j ↦ by
      rw [P.sbalZ_apply]
  refine ⟨?_, fun i hui ↦ ?_, fun i hgi ↦ ?_⟩
  · have hu : uBar = WithLp.toLp 2 (fun i : Fin m ↦ uBar i) :=
      WithLp.ofLp_injective 2 rfl
    rw [hu]
    exact ((PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.mpr hκ_coord)
  · have hgi0 := (mul_eq_zero.mp (hcompl i)).resolve_left hui.ne'
    have hzl := hz_lim i
    rw [hgi0, add_zero, abs_of_nonneg (mul_nonneg hρLim.le hui.le), sub_self, mul_zero] at hzl
    have h1 := (hzl.div (hzl.add (hκ_coord i)) (by linarith)).congr'
      (Eventually.of_forall fun j ↦ (P.sbalWeight_def _ _ _ _ _ i).symm)
    rwa [zero_div] at h1
  · have hui0 := (mul_eq_zero.mp (hcompl i)).resolve_right hgi.ne
    have hzl := hz_lim i
    rw [hui0, mul_zero, zero_add, abs_of_neg hgi] at hzl
    have hlim_val : (1 / 2 : ℝ) * (-P.lowerIneq xBar yBar i - P.lowerIneq xBar yBar i) =
        -P.lowerIneq xBar yBar i := by ring
    rw [hlim_val] at hzl
    exact ((hzl.div (hzl.add (hκ_coord i)) (by linarith)).congr'
      (Eventually.of_forall fun j ↦ (P.sbalWeight_def _ _ _ _ _ i).symm)).trans_eq
      (by rw [hui0, add_zero, div_self (by linarith)])

private lemma exists_vtilde_norm_bound (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hK1 : ∀ j, tr.inK1 P (φ j)) {xBar : Euc d} {yBar : Euc l} {uBar : Euc m} {ρLim : ℝ}
    (hρLim : 0 < ρLim) (hρ_lim : Tendsto tr.ρ atTop (𝓝 ρLim))
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hconv_s : Tendsto (fun j ↦ tr.s (φ j + 1)) atTop (𝓝 uBar))
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar)
    (hκ_lim : Tendsto (fun j ↦ WithLp.toLp 2 fun i : Fin m ↦ P.sbalKappa (tr.r (φ j))
      (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) i / tr.ρ (φ j))
      atTop (𝓝 uBar)) :
    ∃ B_v : ℝ, 0 ≤ B_v ∧ ∀ᶠ j in atTop, ‖tr.Vtilde (φ j)‖ ≤ B_v := by
  obtain ⟨δ₀, hδ₀, _, _, _, yKkt, uKkt, hkkt_bar, hLip_kkt, _⟩ :=
    P.exists_local_kkt_solution_mapping hsmooth hkkt hsr
  have hkkt_cont : ContinuousAt (fun x ↦ WithLp.toLp 2 (yKkt x, uKkt x)) xBar :=
    hLip_kkt.continuousOn.continuousAt (Metric.ball_mem_nhds xBar hδ₀)
  obtain ⟨δ, hδ, μ, hμ, hinv⟩ := P.hasUniformInverseBound_of_hasLowerStrongRegularity
    hsmooth hkkt hsr hρLim hkkt_bar hkkt_cont
  rw [P.hasUniformInverseBound_def] at hinv
  rcases hinv with ⟨_, _, _, _, hinvB⟩
  rcases P.contPartialDerivs hsmooth with ⟨_, hcgx, _, hchxy⟩
  have hr_lim := (hrun.tendsto_r_zero hcfg).comp hφ.tendsto_atTop
  have hρ_sub := hρ_lim.comp hφ.tendsto_atTop
  have hrρ_sub : Tendsto (fun j ↦ WithLp.toLp 2 (tr.r (φ j), tr.ρ (φ j))) atTop
      (𝓝 (WithLp.toLp 2 ((0 : ℝ), ρLim))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.tendsto _).comp
      (hr_lim.prodMk_nhds hρ_sub)
  have hxys_sub : Tendsto (fun j ↦ WithLp.toLp 2 (tr.x (φ j),
      WithLp.toLp 2 (tr.y (φ j + 1), tr.s (φ j + 1)))) atTop
      (𝓝 (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yKkt xBar, uKkt xBar)))) := by
    rw [hkkt_bar.1, hkkt_bar.2]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Sol l m)).symm.continuous.tendsto
      _).comp (hconv_x.prodMk_nhds
        (((WithLp.prodContinuousLinearEquiv 2 ℝ (Euc l) (Euc m)).symm.continuous.tendsto _).comp
          (hconv_y.prodMk_nhds hconv_s)))
  let M_b : ℝ := ‖P.lowerLagrangianHessianXY xBar yBar uBar‖ +
    ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 2
  have hM_b : 0 ≤ M_b := by positivity
  have hhxy_nhd : ∀ᶠ j in atTop, ‖P.lowerLagrangianHessianXY (tr.x (φ j)) (tr.y (φ j + 1))
      (WithLp.toLp 2 fun i : Fin m ↦ P.sbalKappa (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
        (tr.y (φ j + 1)) (tr.s (φ j + 1)) i / tr.ρ (φ j)) -
      P.lowerLagrangianHessianXY xBar yBar uBar‖ < 1 := by
    have ht := ((hchxy.tendsto ((xBar, yBar), uBar)).comp
      ((hconv_x.prodMk_nhds hconv_y).prodMk_nhds hκ_lim)).eventually
      (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [ht] with j hj
    simp only [dist_eq_norm] at hj; exact hj
  have hgx_nhd : ∀ᶠ j in atTop, ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1)))
      (tr.x (φ j)) - fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ < 1 := by
    have ht := ((hcgx.tendsto (xBar, yBar)).comp
      (hconv_x.prodMk_nhds hconv_y)).eventually (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [ht] with j hj
    simp only [dist_eq_norm] at hj; exact hj
  refine ⟨μ * M_b, by positivity, ?_⟩
  filter_upwards [hrρ_sub.eventually (Metric.ball_mem_nhds _ hδ),
    hxys_sub.eventually (Metric.ball_mem_nhds _ hδ), hhxy_nhd, hgx_nhd] with j hrρj hxysj hhxy hgx
  obtain ⟨eB, heB, heB_norm⟩ := hasBoundedInverseCLM_iff.mp
    (hinvB (tr.r (φ j)) (tr.ρ (φ j)) (hrun.r_pos hcfg _) (hrun.ρ_pos hcfg _) hrρj
      (WithLp.toLp 2 (tr.x (φ j), WithLp.toLp 2 (tr.y (φ j + 1), tr.s (φ j + 1)))) hxysj).2
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hB_eq := (hrunD.2.2.2.2 (φ j) (hK1 j)).2.2.2.2.1
  have hW_id : ‖P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
      (tr.s (φ j + 1)) - ContinuousLinearMap.id ℝ (Euc m)‖ ≤ 1 := by
    rw [P.sbalDiagW_def, show diagEuclideanCLM (P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j))
        (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1))) - ContinuousLinearMap.id ℝ (Euc m) =
        diagEuclideanCLM (fun i ↦ P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
          (tr.y (φ j + 1)) (tr.s (φ j + 1)) i - 1) by ext v i; simp [diagEuclideanCLM_apply]; ring]
    exact norm_diagEuclideanCLM_le zero_le_one fun i ↦ abs_le.mpr
      ⟨by linarith [(P.sbalWeight_mem_Icc (hrun.r_pos hcfg (φ j)) (hrun.ρ_pos hcfg (φ j))
          (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) i).1],
       by linarith [(P.sbalWeight_mem_Icc (hrun.r_pos hcfg (φ j)) (hrun.ρ_pos hcfg (φ j))
          (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) i).2]⟩
  have hV_eq : tr.Vtilde (φ j) = -eB.symm.toContinuousLinearMap.comp
      (P.sbalOperatorRhs (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
        (tr.s (φ j + 1))) := by
    have h1 : (P.sbalOperatorB (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
        (tr.s (φ j + 1))).comp (tr.Vtilde (φ j)) =
        -P.sbalOperatorRhs (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
          (tr.s (φ j + 1)) := eq_neg_of_add_eq_zero_right hB_eq
    ext dx
    have h2 := DFunLike.congr_fun h1 dx
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at h2 ⊢
    have heB' : (eB : Sol l m →L[ℝ] Sol l m) = P.sbalOperatorB (tr.r (φ j)) (tr.ρ (φ j))
        (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) := heB
    calc (tr.Vtilde (φ j)) dx
        = eB.symm ((eB : Sol l m →L[ℝ] Sol l m) ((tr.Vtilde (φ j)) dx)) :=
          (eB.symm_apply_apply _).symm
      _ = eB.symm (-(P.sbalOperatorRhs (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
            (tr.y (φ j + 1)) (tr.s (φ j + 1)) dx)) := by rw [heB', h2]
      _ = -eB.symm (P.sbalOperatorRhs (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
            (tr.y (φ j + 1)) (tr.s (φ j + 1)) dx) := map_neg _ _
  have hrhs_bd : ‖P.sbalOperatorRhs (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
      (tr.s (φ j + 1))‖ ≤ M_b := by
    rw [P.sbalOperatorRhs_def]
    refine (norm_colCLM_le _ _).trans ?_
    have h1 : ‖P.lowerLagrangianHessianXY (tr.x (φ j)) (tr.y (φ j + 1)) (WithLp.toLp 2 fun i ↦
        P.sbalKappa (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) i /
          tr.ρ (φ j))‖ ≤ ‖P.lowerLagrangianHessianXY xBar yBar uBar‖ + 1 := by
      rw [← sub_add_cancel (P.lowerLagrangianHessianXY (tr.x (φ j)) (tr.y (φ j + 1))
          (WithLp.toLp 2 fun i ↦ P.sbalKappa (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
            (tr.y (φ j + 1)) (tr.s (φ j + 1)) i / tr.ρ (φ j)))
        (P.lowerLagrangianHessianXY xBar yBar uBar)]
      exact (norm_add_le _ _).trans (by linarith [hhxy])
    have h2 : ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j))‖ ≤
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1 := by
      rw [← sub_add_cancel (fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j)))
        (fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar)]
      exact (norm_add_le _ _).trans (by linarith [hgx])
    have h3 : ‖(P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
          (tr.s (φ j + 1)) - ContinuousLinearMap.id ℝ (Euc m)).comp
          (fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j)))‖ ≤
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hW_id h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    dsimp only [M_b]; linarith
  rw [hV_eq, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul heB_norm hrhs_bd (norm_nonneg _) hμ.le)

private lemma infDist_primalProj_le {S : Set (Euc d →L[ℝ] Sol l m)} (hne : S.Nonempty)
    (hcomp : IsCompact S) (V : Euc d →L[ℝ] Sol l m) :
    Metric.infDist ((primalProjCLM (Euc l) (Euc m)).comp V)
        ((fun U ↦ (primalProjCLM (Euc l) (Euc m)).comp U) '' S) ≤
      Metric.infDist V S := by
  obtain ⟨U, hU_mem, hU_eq⟩ := hcomp.exists_infDist_eq_dist hne V
  rw [hU_eq]
  have hp_norm : ‖primalProjCLM (Euc l) (Euc m)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [primalProjCLM_apply, one_mul]; exact WithLp.norm_fst_le (x := v)
  refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hU_mem)).trans ?_
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)).trans_eq (one_mul _))

private lemma tendsto_finset_sum {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {l : Filter α} {f : ι → α → E} {b : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma subseq_sbal_tendsto_and_vtilde_bound (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hK1 : ∀ j, tr.inK1 P (φ j)) {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hconv_s : Tendsto (fun j ↦ tr.s (φ j + 1)) atTop (𝓝 uBar))
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    ∃ ρLim B_v : ℝ, 0 < ρLim ∧ Tendsto tr.ρ atTop (𝓝 ρLim) ∧
      Tendsto (fun j ↦ WithLp.toLp 2 fun i : Fin m ↦
          P.sbalKappa (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
            (tr.s (φ j + 1)) i / tr.ρ (φ j)) atTop (𝓝 uBar) ∧
      (∀ i : Fin m, 0 < uBar i → Tendsto (fun j ↦
        P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
          (tr.s (φ j + 1)) i) atTop (𝓝 0)) ∧
      (∀ i : Fin m, P.lowerIneq xBar yBar i < 0 → Tendsto (fun j ↦
        P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
          (tr.s (φ j + 1)) i) atTop (𝓝 1)) ∧
      0 ≤ B_v ∧ ∀ᶠ j in atTop, ‖tr.Vtilde (φ j)‖ ≤ B_v := by
  obtain ⟨ρLim, hρLim_mem, hρ_lim⟩ := hrun.exists_tendsto_ρ hcfg
  have hρLim : 0 < ρLim :=
    lt_of_lt_of_le ((EBSASettings.wellFormed_def cfg).mp hcfg).2.2.2.2.2.2.2.2.1 hρLim_mem.1
  obtain ⟨hκ_lim, hw_pos, hw_neg⟩ := P.sbalKappa_div_and_weight_tendsto hsmooth hkkt hρLim
    (fun j ↦ hrun.r_pos hcfg (φ j)) (fun j ↦ hrun.ρ_pos hcfg (φ j))
    ((hrun.tendsto_r_zero hcfg).comp hφ.tendsto_atTop) (hρ_lim.comp hφ.tendsto_atTop)
    hconv_x hconv_y hconv_s
  obtain ⟨B_v, hB_v, hV_bd⟩ := P.exists_vtilde_norm_bound hsmooth hcfg hrun hφ hK1 hρLim hρ_lim
    hconv_x hconv_y hconv_s hkkt hsr hκ_lim
  exact ⟨ρLim, B_v, hρLim, hρ_lim, hκ_lim, hw_pos, hw_neg, hB_v, hV_bd⟩

private lemma exists_subseq_vtilde_of_infDist_tendsto_zero (tr : EBSASequence d l m p q)
    {φ : ℕ → ℕ} {S : Set (Euc d →L[ℝ] Sol l m)} (hSne : S.Nonempty) (hScomp : IsCompact S)
    {B_v : ℝ} (hV_bd : ∀ᶠ j in atTop, ‖tr.Vtilde (φ j)‖ ≤ B_v)
    (hinf : Tendsto (fun j ↦ Metric.infDist (tr.Vtilde (φ j)) S) atTop (𝓝 0)) :
    ∃ VFull ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j ↦ tr.Vtilde (φ (ψ j))) atTop (𝓝 VFull) ∧
      Tendsto (fun j ↦ tr.V (φ (ψ j))) atTop
        (𝓝 ((primalProjCLM (Euc l) (Euc m)).comp VFull)) := by
  obtain ⟨K₀, hK₀⟩ := hV_bd.exists_forall_of_atTop
  obtain ⟨VFull, _, θ, hθ, hV_lim⟩ := (isCompact_closedBall (0 : Euc d →L[ℝ] Sol l m)
    B_v).tendsto_subseq fun k ↦ Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact hK₀ (k + K₀) (Nat.le_add_left K₀ k))
  let ψ : ℕ → ℕ := fun k ↦ θ k + K₀
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hθ hab) K₀
  have hV_ψ : Tendsto (fun j ↦ tr.Vtilde (φ (ψ j))) atTop (𝓝 VFull) := hV_lim
  have hinf0 := hinf.comp hψ.tendsto_atTop
  have hinf_lim : Tendsto (fun j ↦ Metric.infDist (tr.Vtilde (φ (ψ j))) S) atTop
      (𝓝 (Metric.infDist VFull S)) :=
    (Metric.continuous_infDist_pt S).continuousAt.tendsto.comp hV_ψ
  have hmem : VFull ∈ S :=
    (hScomp.isClosed.mem_iff_infDist_zero hSne).mpr (tendsto_nhds_unique hinf_lim hinf0)
  have hprimal_lim : Tendsto (fun j ↦ tr.V (φ (ψ j))) atTop
      (𝓝 ((primalProjCLM (Euc l) (Euc m)).comp VFull)) := by
    simp_rw [EBSASequence.V_def]
    exact ((ContinuousLinearMap.compL ℝ (Euc d) (Sol l m) (Euc l))
      (primalProjCLM (Euc l) (Euc m))).continuous.tendsto VFull |>.comp hV_ψ
  exact ⟨VFull, hmem, ψ, hψ, hV_ψ, hprimal_lim⟩

private lemma vtilde_infDist_tendsto_zero_core (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hK1 : ∀ j, tr.inK1 P (φ j)) {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hconv_s : Tendsto (fun j ↦ tr.s (φ j + 1)) atTop (𝓝 uBar))
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar)
    {S : Set (Euc d →L[ℝ] Sol l m)} (_hSne : S.Nonempty)
    (hw_approx : ∀ ηw > (0 : ℝ), ∀ᶠ j in atTop, ∃ w' : Fin m → ℝ,
      (∀ i : Fin m, w' i ∈ Set.Icc (0 : ℝ) 1) ∧
      diagEuclideanCLM w' ∈ clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) ∧
      ‖P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) -
        diagEuclideanCLM w'‖ ≤ ηw ∧
      ∀ e : Sol l m ≃L[ℝ] Sol l m,
        e.toContinuousLinearMap = P.kktOperatorA xBar yBar uBar (diagEuclideanCLM w') →
        -e.symm.toContinuousLinearMap.comp
          (P.kktOperatorRhs xBar yBar uBar (diagEuclideanCLM w')) ∈ S) :
    Tendsto (fun j ↦ Metric.infDist (tr.Vtilde (φ j)) S) atTop (𝓝 0) := by
  obtain ⟨ρLim, B_v, hρLim, hρ_lim, hκ_lim, _, _, hB_v, hV_bd⟩ :=
    P.subseq_sbal_tendsto_and_vtilde_bound hsmooth hcfg hrun hφ hK1 hconv_x hconv_y hconv_s hkkt hsr
  obtain ⟨δA, hδA, μA, hμA, hinvA⟩ := P.exists_uniform_bound_kktOperatorA_inv hsmooth hkkt hsr
  rcases P.contPartialDerivs hsmooth with ⟨hcgy, hcgx, hchyy, hchxy⟩
  rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg_le, hu_nn, hcompl, _⟩
  let κDiv : ℕ → Euc m := fun j ↦ WithLp.toLp 2 fun i : Fin m ↦
    P.sbalKappa (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) i /
      tr.ρ (φ j)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ηw : ℝ := ε / (2 * (μA * (((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * B_v +
    ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1) + 1)))
  have hηw : 0 < ηw := by positivity
  let ηOp : ℝ := ε / (4 * μA * (B_v + 1))
  have hηOp : 0 < ηOp := by positivity
  have hgy_nhd : ∀ᶠ j in atTop, ‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1)) -
      fderiv ℝ (P.lowerIneq xBar) yBar‖ < min 1 (ηOp / 2) := by
    have ht := ((hcgy.tendsto (xBar, yBar)).comp
      (hconv_x.prodMk_nhds hconv_y)).eventually
      (Metric.ball_mem_nhds _ (lt_min zero_lt_one (half_pos hηOp)))
    filter_upwards [ht] with j hj
    simp only [dist_eq_norm] at hj; exact hj
  have hgx_nhd : ∀ᶠ j in atTop, ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1)))
      (tr.x (φ j)) - fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ < min 1 ηOp := by
    have ht := ((hcgx.tendsto (xBar, yBar)).comp
      (hconv_x.prodMk_nhds hconv_y)).eventually
      (Metric.ball_mem_nhds _ (lt_min zero_lt_one hηOp))
    filter_upwards [ht] with j hj
    simp only [dist_eq_norm] at hj; exact hj
  have hhyy_nhd : ∀ᶠ j in atTop, ‖P.lowerLagrangianHessianYY (tr.x (φ j)) (tr.y (φ j + 1))
      (κDiv j) - P.lowerLagrangianHessianYY xBar yBar uBar‖ < ηOp := by
    have ht := ((hchyy.tendsto ((xBar, yBar), uBar)).comp
      ((hconv_x.prodMk_nhds hconv_y).prodMk_nhds hκ_lim)).eventually
      (Metric.ball_mem_nhds _ hηOp)
    filter_upwards [ht] with j hj
    simp only [dist_eq_norm] at hj; exact hj
  have hhxy_nhd : ∀ᶠ j in atTop, ‖P.lowerLagrangianHessianXY (tr.x (φ j)) (tr.y (φ j + 1))
      (κDiv j) - P.lowerLagrangianHessianXY xBar yBar uBar‖ < ηOp := by
    have ht := ((hchxy.tendsto ((xBar, yBar), uBar)).comp
      ((hconv_x.prodMk_nhds hconv_y).prodMk_nhds hκ_lim)).eventually
      (Metric.ball_mem_nhds _ hηOp)
    filter_upwards [ht] with j hj
    simp only [dist_eq_norm] at hj; exact hj
  filter_upwards [hV_bd, hgy_nhd, hgx_nhd, hhyy_nhd, hhxy_nhd, hw_approx ηw hηw] with
    j hVj hgy hgx hhyy hhxy hwj
  rcases hwj with ⟨w', hw'_icc, hw'_cj, hW_diff, hmem_S⟩
  rcases mem_clarkeJacobian_negOrthantProj_iff.mp hw'_cj with
    ⟨w₀, hW₀, hw₀_pos, hw₀_neg, _⟩
  have hw'_eq_w₀ : w' = w₀ := funext fun i ↦ by
    have h1 := congr_arg (fun T : Euc m →L[ℝ] Euc m ↦ T (EuclideanSpace.single i (1 : ℝ)) i) hW₀
    simpa [diagEuclideanCLM_apply] using h1
  have hw'_pos : ∀ i : Fin m, 0 < uBar i → w' i = 0 := fun i hui ↦ by
    have hgi := (mul_eq_zero.mp (hcompl i)).resolve_left hui.ne'
    simpa [hw'_eq_w₀] using hw₀_pos i (by simp [hgi, hui])
  have hw'_neg : ∀ i : Fin m, P.lowerIneq xBar yBar i < 0 → w' i = 1 := fun i hgi ↦ by
    have hui := (mul_eq_zero.mp (hcompl i)).resolve_right hgi.ne
    simpa [hw'_eq_w₀] using hw₀_neg i (by simp [hui, hgi])
  obtain ⟨e, he, he_norm⟩ := hasBoundedInverseCLM_iff.mp
    (hinvA xBar yBar uBar w' (Metric.mem_ball_self hδA) (Metric.mem_ball_self hδA)
      hw'_icc hw'_pos hw'_neg)
  let VTilde := -e.symm.toContinuousLinearMap.comp
    (P.kktOperatorRhs xBar yBar uBar (diagEuclideanCLM w'))
  have hVT_S : VTilde ∈ S := hmem_S e he
  have hAV : P.kktOperatorRhs xBar yBar uBar (diagEuclideanCLM w') +
      (P.kktOperatorA xBar yBar uBar (diagEuclideanCLM w')).comp VTilde = 0 := by
    have hcomp : (P.kktOperatorA xBar yBar uBar (diagEuclideanCLM w')).comp VTilde =
        -P.kktOperatorRhs xBar yBar uBar (diagEuclideanCLM w') := by
      ext dx; dsimp only [VTilde]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg, ← he]
      exact congr_arg Neg.neg (e.apply_symm_apply _)
    rw [hcomp, add_neg_cancel]
  have hBV : P.kktOperatorRhs (tr.x (φ j)) (tr.y (φ j + 1)) (κDiv j)
        (P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1))) +
      (P.kktOperatorA (tr.x (φ j)) (tr.y (φ j + 1)) (κDiv j) (P.sbalDiagW (tr.r (φ j))
        (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)))).comp
        (tr.Vtilde (φ j)) = 0 := by
    have hrunD := (isEBSARun_def P cfg tr).mp hrun
    have hEq := (hrunD.2.2.2.2 (φ j) (hK1 j)).2.2.2.2.1
    rw [P.sbalOperatorB_def, P.sbalOperatorRhs_def] at hEq
    dsimp only at hEq
    rwa [← P.kktOperatorA_def, ← P.kktOperatorRhs_def] at hEq
  have hpert := norm_sub_kktSol_le hμA.le ⟨e, he, he_norm⟩ hBV hAV
  obtain ⟨hAdiff, hRdiff⟩ := P.kktOps_sub_uniform_le
    (P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)))
    hw'_icc (x := tr.x (φ j)) (y := tr.y (φ j + 1)) (s := κDiv j) (xBar := xBar) (yBar := yBar)
    (uBar := uBar)
  have hgy_bd : ‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1))‖ + 1 ≤
      ‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2 := by
    have h1 := norm_sub_le (fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1)) -
      fderiv ℝ (P.lowerIneq xBar) yBar) (-fderiv ℝ (P.lowerIneq xBar) yBar)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
    linarith [hgy.trans_le (min_le_left _ _)]
  have hgx_bd : ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j))‖ ≤
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1 := by
    have h1 := norm_sub_le (fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j)) -
      fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar) (-fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
    linarith [hgx.trans_le (min_le_left _ _)]
  have hW_part : μA * (((‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1))‖ + 1) *
        ‖P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) -
          diagEuclideanCLM w'‖) * ‖tr.Vtilde (φ j)‖ +
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j))‖ *
        ‖P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) -
          diagEuclideanCLM w'‖) ≤ ε / 2 := by
    have h1 : (‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1))‖ + 1) *
          ‖tr.Vtilde (φ j)‖ +
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j))‖ ≤
        ((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * B_v +
          ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1) + 1 := by
      have hm := mul_le_mul hgy_bd hVj (norm_nonneg _) (by positivity)
      linarith
    have hden : 0 < μA * (((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * B_v +
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1) + 1) := by positivity
    calc μA * (((‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1))‖ + 1) *
          ‖P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) -
            diagEuclideanCLM w'‖) * ‖tr.Vtilde (φ j)‖ +
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j))‖ *
          ‖P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) -
            diagEuclideanCLM w'‖)
        = (μA * ((‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1))‖ + 1) *
            ‖tr.Vtilde (φ j)‖ +
            ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j))‖)) *
            ‖P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
              (tr.s (φ j + 1)) - diagEuclideanCLM w'‖ := by ring
      _ ≤ (μA * (((‖fderiv ℝ (P.lowerIneq xBar) yBar‖ + 2) * B_v +
            ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ + 1) + 1)) * ηw :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hμA.le) hW_diff (norm_nonneg _) (by positivity)
      _ = ε / 2 := by dsimp only [ηw]; field_simp [hden.ne']
  have hOp_part : μA * ((‖P.lowerLagrangianHessianYY (tr.x (φ j)) (tr.y (φ j + 1)) (κDiv j) -
        P.lowerLagrangianHessianYY xBar yBar uBar‖ +
      2 * ‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1)) -
        fderiv ℝ (P.lowerIneq xBar) yBar‖) * ‖tr.Vtilde (φ j)‖ +
      (‖P.lowerLagrangianHessianXY (tr.x (φ j)) (tr.y (φ j + 1)) (κDiv j) -
        P.lowerLagrangianHessianXY xBar yBar uBar‖ +
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j)) -
        fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖)) < ε / 2 := by
    have hA_op : ‖P.lowerLagrangianHessianYY (tr.x (φ j)) (tr.y (φ j + 1)) (κDiv j) -
          P.lowerLagrangianHessianYY xBar yBar uBar‖ +
        2 * ‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1)) -
          fderiv ℝ (P.lowerIneq xBar) yBar‖ < 2 * ηOp := by
      linarith [hgy.trans_le (min_le_right _ _)]
    have hR_op : ‖P.lowerLagrangianHessianXY (tr.x (φ j)) (tr.y (φ j + 1)) (κDiv j) -
          P.lowerLagrangianHessianXY xBar yBar uBar‖ +
        ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j)) -
          fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖ < 2 * ηOp := by
      linarith [hgx.trans_le (min_le_right _ _)]
    have hmul : (‖P.lowerLagrangianHessianYY (tr.x (φ j)) (tr.y (φ j + 1)) (κDiv j) -
          P.lowerLagrangianHessianYY xBar yBar uBar‖ +
        2 * ‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1)) -
          fderiv ℝ (P.lowerIneq xBar) yBar‖) * ‖tr.Vtilde (φ j)‖ ≤ 2 * ηOp * B_v :=
      mul_le_mul hA_op.le hVj (norm_nonneg _) (by positivity)
    have hB1 : 0 < B_v + 1 := by positivity
    calc μA * ((‖P.lowerLagrangianHessianYY (tr.x (φ j)) (tr.y (φ j + 1)) (κDiv j) -
            P.lowerLagrangianHessianYY xBar yBar uBar‖ +
          2 * ‖fderiv ℝ (P.lowerIneq (tr.x (φ j))) (tr.y (φ j + 1)) -
            fderiv ℝ (P.lowerIneq xBar) yBar‖) * ‖tr.Vtilde (φ j)‖ +
          (‖P.lowerLagrangianHessianXY (tr.x (φ j)) (tr.y (φ j + 1)) (κDiv j) -
            P.lowerLagrangianHessianXY xBar yBar uBar‖ +
          ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' (tr.y (φ j + 1))) (tr.x (φ j)) -
            fderiv ℝ (fun x' ↦ P.lowerIneq x' yBar) xBar‖))
        < μA * (2 * ηOp * B_v + 2 * ηOp) := mul_lt_mul_of_pos_left (by linarith) hμA
      _ = ε / 2 := by dsimp only [ηOp]; field_simp [hμA.ne', hB1.ne']; ring
  have hlt : ‖tr.Vtilde (φ j) - VTilde‖ < ε := by
    have hmul_A := mul_le_mul_of_nonneg_right hAdiff (norm_nonneg (tr.Vtilde (φ j)))
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add hmul_A hRdiff) hμA.le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem hVT_S).trans_lt (by simpa [dist_eq_norm] using hlt)

private lemma sbalWeightApprox_clarke (P : BilevelProblem d l m p q)
    {cfg : EBSASettings} {tr : EBSASequence d l m p q} (hcfg : cfg.WellFormed)
    (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    (hkkt : P.IsLowerKKT xBar yBar uBar) :
    let wTilde : ℕ → Fin m → ℝ := fun j i ↦
      if 0 < uBar i then 0
      else if P.lowerIneq xBar yBar i < 0 then 1
      else P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
        (tr.s (φ j + 1)) i
    (∀ j (i : Fin m), wTilde j i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ j, diagEuclideanCLM (wTilde j) ∈
      clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) := by
  intro wTilde
  rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg_le, hu_nn, hcompl, _⟩
  have hwT_icc : ∀ j (i : Fin m), wTilde j i ∈ Set.Icc (0 : ℝ) 1 := fun j i ↦ by
    dsimp only [wTilde]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact P.sbalWeight_mem_Icc (hrun.r_pos hcfg _) (hrun.ρ_pos hcfg _) _ _ _ i
  refine ⟨hwT_icc, fun j ↦ mem_clarkeJacobian_negOrthantProj_iff.mpr
    ⟨wTilde j, rfl, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i _ ↦ hwT_icc j i⟩⟩
  · have hui : 0 < uBar i := by
      have := hg_le i; change 0 < uBar i + P.lowerIneq xBar yBar i at hi; linarith
    simp [wTilde, hui]
  · have hgi : P.lowerIneq xBar yBar i < 0 := by
      have := hu_nn i; change uBar i + P.lowerIneq xBar yBar i < 0 at hi; linarith
    have hui0 : ¬ 0 < uBar i := by
      have := (mul_eq_zero.mp (hcompl i)).resolve_right hgi.ne; linarith
    simp [wTilde, hui0, hgi]

/-- **Remark 4.1(a)** (`\label{lipwv}` at an accumulation point): along any convergent
$K_1$-subsequence $(x_{\varphi(j)}, y_{\varphi(j)+1}, s_{\varphi(j)+1}) \to
(\bar{x}, \bar{y}, \bar{u})$ at a strongly regular lower-level KKT point, the EBSA sensitivity
matrices $\tilde{V}_{\varphi(j)}$ and $V_{\varphi(j)}$ satisfy
$\mathrm{dist}(\tilde{V}_{\varphi(j)}, M(\bar{x})) \to 0$ and
$\mathrm{dist}(V_{\varphi(j)}, M_y(\bar{x})) \to 0$. -/
theorem infDist_vtilde_clarkeBoundSet_tendsto_zero (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hK1 : ∀ j, tr.inK1 P (φ j)) {xBar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin l)} {uBar : EuclideanSpace ℝ (Fin m)}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hconv_s : Tendsto (fun j ↦ tr.s (φ j + 1)) atTop (𝓝 uBar))
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    Tendsto (fun j ↦ Metric.infDist (tr.Vtilde (φ j)) (P.clarkeBoundSet xBar yBar uBar))
        atTop (𝓝 0) ∧
      Tendsto (fun j ↦ Metric.infDist (tr.V (φ j)) (P.clarkePrimalBoundSet xBar yBar uBar))
        atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, hw_pos, hw_neg, _, _⟩ :=
    P.subseq_sbal_tendsto_and_vtilde_bound hsmooth hcfg hrun hφ hK1 hconv_x hconv_y hconv_s hkkt hsr
  let wTilde : ℕ → Fin m → ℝ := fun j i ↦
    if 0 < uBar i then 0
    else if P.lowerIneq xBar yBar i < 0 then 1
    else P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
      (tr.s (φ j + 1)) i
  obtain ⟨hwT_icc, hwT_cj⟩ := P.sbalWeightApprox_clarke (φ := φ) hcfg hrun hkkt
  have hW_diff0 : Tendsto (fun j ↦ ‖P.sbalDiagW (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
      (tr.y (φ j + 1)) (tr.s (φ j + 1)) - diagEuclideanCLM (wTilde j)‖) atTop (𝓝 0) := by
    have hcoord : ∀ i : Fin m, Tendsto (fun j ↦ |P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j))
        (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) i - wTilde j i|) atTop (𝓝 0) := fun i ↦ by
      dsimp only [wTilde]; split_ifs with h1 h2
      · simpa using ((hw_pos i h1).sub_const 0).abs
      · simpa using ((hw_neg i h2).sub_const 1).abs
      · simp only [sub_self, abs_zero]
        exact tendsto_const_nhds
    have hsum0 : Tendsto (fun j ↦ ∑ i : Fin m, |P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j))
        (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) i - wTilde j i|) atTop (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ fun i _ ↦ hcoord i
    refine squeeze_zero_norm (fun j ↦ ?_) hsum0
    rw [norm_norm, P.sbalDiagW_def, show diagEuclideanCLM (P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j))
        (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1))) - diagEuclideanCLM (wTilde j) =
        diagEuclideanCLM (fun i ↦ P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
          (tr.y (φ j + 1)) (tr.s (φ j + 1)) i - wTilde j i) by ext v i; simp; ring]
    exact norm_diagEuclideanCLM_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun i ↦
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j))
        (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j + 1)) k - wTilde j k)) (Finset.mem_univ i)
  have hfull := P.vtilde_infDist_tendsto_zero_core hsmooth hcfg hrun hφ hK1 hconv_x hconv_y hconv_s
    hkkt hsr (P.isNonempty_clarkeBoundSet hsmooth hkkt hsr) fun ηw hηw ↦ by
      filter_upwards [hW_diff0.eventually (Iic_mem_nhds hηw)] with j hj
      exact ⟨wTilde j, hwT_icc j, hwT_cj j, hj, fun e he ↦
        (P.mem_clarkeBoundSet_iff).mpr ⟨diagEuclideanCLM (wTilde j), hwT_cj j, e, he, rfl⟩⟩
  refine ⟨hfull, squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun j ↦ ?_) hfull⟩
  rw [tr.V_def, P.clarkePrimalBoundSet_def]
  exact infDist_primalProj_le (P.isNonempty_clarkeBoundSet hsmooth hkkt hsr)
    (P.isCompact_clarkeBoundSet hsmooth hkkt hsr) _

/-- Subsequential cluster inclusion for Clarke sensitivity matrices: along any convergent
$K_1$-subsequence $(x_{\varphi(j)}, y_{\varphi(j)+1}, s_{\varphi(j)+1}) \to
(\bar{x}, \bar{y}, \bar{u})$, there is a further subsequence along which
$\tilde{V}_{\varphi(\psi(k))} \to \bar{V}_{\mathrm{full}} \in M(\bar{x})$ and
$V_{\varphi(\psi(k))} \to \bar{V} \in M_y(\bar{x})$. -/
theorem exists_subseq_vtilde_mem_clarkeBoundSet (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hK1 : ∀ j, tr.inK1 P (φ j)) {xBar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin l)} {uBar : EuclideanSpace ℝ (Fin m)}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hconv_s : Tendsto (fun j ↦ tr.s (φ j + 1)) atTop (𝓝 uBar))
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    ∃ VFull ∈ P.clarkeBoundSet xBar yBar uBar, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j ↦ tr.Vtilde (φ (ψ j))) atTop (𝓝 VFull) ∧
      (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp VFull ∈
        P.clarkePrimalBoundSet xBar yBar uBar ∧
      Tendsto (fun j ↦ tr.V (φ (ψ j))) atTop
        (𝓝 ((primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp VFull)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hV_bd⟩ :=
    P.subseq_sbal_tendsto_and_vtilde_bound hsmooth hcfg hrun hφ hK1 hconv_x hconv_y hconv_s hkkt hsr
  have hinf := (P.infDist_vtilde_clarkeBoundSet_tendsto_zero hsmooth hcfg hrun hφ hK1 hconv_x
    hconv_y hconv_s hkkt hsr).1
  obtain ⟨VFull, hmem, ψ, hψ, hV_ψ, hprimal_lim⟩ :=
    exists_subseq_vtilde_of_infDist_tendsto_zero tr
      (P.isNonempty_clarkeBoundSet hsmooth hkkt hsr)
      (P.isCompact_clarkeBoundSet hsmooth hkkt hsr) hV_bd hinf
  exact ⟨VFull, hmem, ψ, hψ, hV_ψ, (P.mem_clarkePrimalBoundSet_iff).mpr ⟨VFull, hmem, rfl⟩,
    hprimal_lim⟩

/-- **Remark 4.1(b)** (`\label{lipwv}` Bouligand case at an accumulation point): when
additionally $r_{\varphi(j)} \rho_{\varphi(j)} =
o((g_i(x_{\varphi(j)}, y_{\varphi(j)+1}) + \rho_{\varphi(j)} (s_{\varphi(j)+1})_i)^2)$ on
the biactive index set $\bar{\mathcal{J}}$, we obtain
$\mathrm{dist}(\tilde{V}_{\varphi(j)}, M^B(\bar{x})) \to 0$ and
$\mathrm{dist}(V_{\varphi(j)}, M_y^B(\bar{x})) \to 0$. -/
theorem infDist_vtilde_bouligandBoundSet_tendsto_zero (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hK1 : ∀ j, tr.inK1 P (φ j)) {xBar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin l)} {uBar : EuclideanSpace ℝ (Fin m)}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hconv_s : Tendsto (fun j ↦ tr.s (φ j + 1)) atTop (𝓝 uBar))
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar)
    (hlittleO : ∀ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ i ∈ P.biactiveSet xBar yBar uBar,
      tr.r (φ j) ≤ c * (P.lowerIneq (tr.x (φ j)) (tr.y (φ j + 1)) i +
        tr.ρ (φ j) * tr.s (φ j + 1) i) ^ 2) :
    Tendsto (fun j ↦ Metric.infDist (tr.Vtilde (φ j)) (P.bouligandBoundSet xBar yBar uBar))
        atTop (𝓝 0) ∧
      Tendsto (fun j ↦ Metric.infDist (tr.V (φ j)) (P.bouligandPrimalBoundSet xBar yBar uBar))
        atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, hw_pos, hw_neg, _, _⟩ :=
    P.subseq_sbal_tendsto_and_vtilde_bound hsmooth hcfg hrun hφ hK1 hconv_x hconv_y hconv_s hkkt hsr
  rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg_le, hu_nn, _, _⟩
  let wTilde : ℕ → Fin m → ℝ := fun j i ↦
    if 0 < uBar i then 0
    else if P.lowerIneq xBar yBar i < 0 then 1
    else P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
      (tr.s (φ j + 1)) i
  obtain ⟨hwT_icc, hwT_cj⟩ := P.sbalWeightApprox_clarke (φ := φ) hcfg hrun hkkt
  have hnbi_lim : ∀ i : Fin m, i ∉ P.biactiveSet xBar yBar uBar →
      Tendsto (fun j ↦ |P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
        (tr.s (φ j + 1)) i - wTilde j i|) atTop (𝓝 0) := fun i hnbi ↦ by
    by_cases h1 : 0 < uBar i
    · simpa [wTilde, h1] using ((hw_pos i h1).sub_const 0).abs
    · have h2 : P.lowerIneq xBar yBar i < 0 := by
        by_contra hnot
        exact hnbi ((P.mem_biactiveSet_iff).mpr ⟨le_antisymm (hg_le i) (not_lt.mp hnot),
          le_antisymm (not_lt.mp h1) (hu_nn i)⟩)
      simpa [wTilde, h1, h2] using ((hw_neg i h2).sub_const 1).abs
  have hfull := P.vtilde_infDist_tendsto_zero_core hsmooth hcfg hrun hφ hK1 hconv_x hconv_y hconv_s
    hkkt hsr (P.isNonempty_bouligandBoundSet hsmooth hkkt hsr) fun ηw hηw ↦ by
      let c₀ : ℝ := ηw / (2 * max 1 ((tr.ρ 0) ^ 2))
      have hc₀ : 0 < c₀ := by positivity
      have hnbi_ev : ∀ᶠ j in atTop, ∀ i : Fin m, i ∉ P.biactiveSet xBar yBar uBar →
          |P.sbalWeight (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1))
            (tr.s (φ j + 1)) i - wTilde j i| ≤ ηw :=
        Filter.eventually_all.mpr fun i ↦ by
          by_cases hnbi : i ∉ P.biactiveSet xBar yBar uBar
          · exact ((hnbi_lim i hnbi).eventually (Iic_mem_nhds hηw)).mono fun _ hj _ ↦ hj
          · exact Eventually.of_forall fun _ h' ↦ absurd h' hnbi
      filter_upwards [hnbi_ev, hlittleO c₀ hc₀] with j hnbi_j hl_j
      obtain ⟨wB, hwB_icc, hwB_bj, hW_diff⟩ := P.exists_bouligand_wB_approx hkkt
        (hrun.r_pos hcfg _) (hrun.ρ_pos hcfg _) (hrun.ρ_mem_Icc hcfg _).2 hηw (hwT_icc j)
        (hwT_cj j) hnbi_j hl_j
      exact ⟨wB, hwB_icc, bouligandJacobian_subset_clarkeJacobian _ _ hwB_bj, hW_diff, fun e he ↦
        (P.mem_bouligandBoundSet_iff).mpr ⟨diagEuclideanCLM wB, hwB_bj, e, he, rfl⟩⟩
  refine ⟨hfull, squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun j ↦ ?_) hfull⟩
  rw [tr.V_def, P.bouligandPrimalBoundSet_def]
  exact infDist_primalProj_le (P.isNonempty_bouligandBoundSet hsmooth hkkt hsr)
    (P.isCompact_bouligandBoundSet hsmooth hkkt hsr) _

/-- Subsequential cluster inclusion for Bouligand sensitivity matrices under the biactive
little-$o$ separation condition. -/
theorem exists_subseq_vtilde_mem_bouligandBoundSet (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hK1 : ∀ j, tr.inK1 P (φ j)) {xBar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin l)} {uBar : EuclideanSpace ℝ (Fin m)}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hconv_s : Tendsto (fun j ↦ tr.s (φ j + 1)) atTop (𝓝 uBar))
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar)
    (hlittleO : ∀ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ i ∈ P.biactiveSet xBar yBar uBar,
      tr.r (φ j) ≤ c * (P.lowerIneq (tr.x (φ j)) (tr.y (φ j + 1)) i +
        tr.ρ (φ j) * tr.s (φ j + 1) i) ^ 2) :
    ∃ VFull ∈ P.bouligandBoundSet xBar yBar uBar, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j ↦ tr.Vtilde (φ (ψ j))) atTop (𝓝 VFull) ∧
      (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp VFull ∈
        P.bouligandPrimalBoundSet xBar yBar uBar ∧
      Tendsto (fun j ↦ tr.V (φ (ψ j))) atTop
        (𝓝 ((primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp VFull)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hV_bd⟩ :=
    P.subseq_sbal_tendsto_and_vtilde_bound hsmooth hcfg hrun hφ hK1 hconv_x hconv_y hconv_s hkkt hsr
  have hinf := (P.infDist_vtilde_bouligandBoundSet_tendsto_zero hsmooth hcfg hrun hφ hK1 hconv_x
    hconv_y hconv_s hkkt hsr hlittleO).1
  obtain ⟨VFull, hmem, ψ, hψ, hV_ψ, hprimal_lim⟩ :=
    exists_subseq_vtilde_of_infDist_tendsto_zero tr
      (P.isNonempty_bouligandBoundSet hsmooth hkkt hsr)
      (P.isCompact_bouligandBoundSet hsmooth hkkt hsr) hV_bd hinf
  exact ⟨VFull, hmem, ψ, hψ, hV_ψ, (P.mem_bouligandPrimalBoundSet_iff).mpr ⟨VFull, hmem, rfl⟩,
    hprimal_lim⟩

end BilevelProblem

end Papers.arxiv_2408_09661

