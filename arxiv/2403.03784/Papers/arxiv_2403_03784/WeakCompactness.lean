/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Defs
public import PaperLib.Analysis.PDE.NormalizedPLaplace.WeakJacobian
public import Papers.arxiv_2403_03784.Caccioppoli
public import Papers.arxiv_2403_03784.Defs

import PaperLib.Analysis.PDE.NormalizedPLaplace.Sigma2Continuity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2403_03784.Approximation
import Papers.arxiv_2403_03784.WeakGluing
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Section 4 (Part 1): Weak $W^{1,2}_{\mathrm{loc}}$ Limit and Quantitative $\sigma_2$ Estimate

Formalizes Theorem 4.1 of Section 4 in Wang–Zhou (`arXiv:2403.03784v1`):

* `sobolev_reg_and_sigma2_on_halfBall` (internal): passes to the weak-$L^2$ Hilbert limit from the
  regularized approximations $v_{\varepsilon_m}$ on concentric balls $B(z, R) \Subset U$, combining
  lower semicontinuity of the Frobenius norm with weak continuity of the $\sigma_2$ pairing
  (`NormalizedPLaplace.tendsto_setIntegral_sigma2Matrix_weakJacobianMatrix_mul`) and nonnegative
  test-function localization (`TauCeti.ae_nonneg_of_forall_integral_mul_nonneg`).
* `thm4_1_sobolev_reg_and_sigma2`: glues the concentric-ball regularity and $\sigma_2$ estimates
  across any subdomain $U \Subset \Omega$, proving $\|\nabla u\|^\beta \nabla u \in
  W^{1,2}_{\mathrm{loc}}(U)$, the quantitative concentric-ball $L^2$ Caccioppoli bound, and the
  pointwise $\sigma_2$ inequality almost everywhere in $U$.

## Main declarations

* `Papers.arxiv_2403_03784.thm4_1_sobolev_reg_and_sigma2`.

## Source correspondence

* Section 4, Theorem 4.1 (`\label{bound4-1}`, `\label{eq3.1b}`, `main.tex` L1543–1685) of
  `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric NormalizedPLaplace PaperLib
  PaperLib.Curvilinear PaperLib.NormalizedPLaplace Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient Matrix Matrix.Norms.Frobenius NNReal
  RealInnerProductSpace

noncomputable section

section WeakCompactness

private lemma continuous_coord {n : ℕ} (i : Fin n) :
    Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ v i := PiLp.continuous_apply 2 _ i

private lemma memLp_two_of_continuousOn_ball {n : ℕ} {γ : Type*} [NormedAddCommGroup γ]
    {z : EuclideanSpace ℝ (Fin n)} {r : ℝ} {g : EuclideanSpace ℝ (Fin n) → γ}
    (hg : ContinuousOn g (closedBall z r)) : MemLp g 2 (volume.restrict (ball z r)) := by
  have haesm : AEStronglyMeasurable g (volume.restrict (closedBall z r)) :=
    hg.aestronglyMeasurable measurableSet_closedBall
  exact ((memLp_two_iff_integrable_sq_norm haesm).mpr
    ((hg.norm.pow 2).integrableOn_compact (isCompact_closedBall z r))).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

private lemma tendstoUniformlyOn_mul_of_bdd {α : Type*} {K : Set α}
    {a_k : ℕ → α → ℝ} {a w : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : TendstoUniformlyOn a_k a atTop K) (hw : ∀ x ∈ K, |w x| ≤ C) :
    TendstoUniformlyOn (fun k x ↦ a_k k x * w x) (fun x ↦ a x * w x) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at ha ⊢; intro η hη
  filter_upwards [ha (η / (C + 1)) (div_pos hη (by linarith))] with k hk x hx
  have hdx := hk x hx; rw [Real.dist_eq] at hdx ⊢; rw [← sub_mul, abs_mul]
  rcases eq_or_lt_of_le hC with rfl | hCp
  · rw [le_antisymm (hw x hx) (abs_nonneg _), mul_zero]; exact hη
  · exact (mul_le_mul_of_nonneg_left (hw x hx) (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right hdx hCp).trans_le
        (by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith))

private lemma sobolev_reg_and_sigma2_on_halfBall {n : ℕ} (hn : 2 ≤ n)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) (hU : IsSubdomain U Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : LocallyLipschitzExponent Ω p)
    (hf : ContinuousOn f Ω) (hu : IsNormalizedPLaplaceViscositySolution Ω p f u)
    {t_minus t_plus β : ℝ} (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hpU : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hβ_star : betaStar n t_plus < β) (hβ_nn : 0 ≤ β)
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) (hBR : closedBall z R ⊆ U) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ powerGradient β 0 (∇ u x)
    let B₁₂ := ball z ((1 / 2 : ℝ) * R)
    let B₃₄ := ball z ((3 / 4 : ℝ) * R)
    MemW1pLoc volume ⟨B₁₂, isOpen_ball⟩ 2 F ∧
      (∀ c : EuclideanSpace ℝ (Fin n),
        (∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2) ^ (1 / 2 : ℝ) ≤
          2 ^ 6 * caccioppoliConst t_minus t_plus n β *
            (1 / R * (∫ x in B₃₄, ‖F x - c‖ ^ 2) ^ (1 / 2 : ℝ) +
              (∫ x in B₃₄, (‖∇ u x‖ ^ β * |f x|) ^ 2) ^ (1 / 2 : ℝ))) ∧
      ∀ᵐ x ∂volume.restrict B₁₂,
        frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2 ≤
          caccioppoliSigma2Const t_minus t_plus n β *
            sigma2Matrix (weakJacobianMatrix B₁₂ F x) +
          caccioppoliRhsConst t_minus t_plus n β * ‖∇ u x‖ ^ (2 * β) * f x ^ 2 := by
  intro F B₁₂ B₃₄
  obtain ⟨L_lip, hp_lip⟩ := (locallyLipschitzExponent_iff.mp hp).2 U hU
  obtain ⟨ε_m, p_m, f_m, u0_m, v_m, C_grad, _, hε_m, hε_lim, hv_sol, hp_m_bnd, hg_m_cont,
      hf_conv, hu0_conv, hv_conv, hu_cd, hgrad_m_bnd, hgrad_u_bnd, hgrad_conv⟩ :=
    exists_reg_approx_seq_on_closedBall hn hΩ.isOpen hU z hR hBR ht_minus ht_plus hpU hp_lip
      (hf.mono hU.subset) hu
  have hv_cd : ∀ m, ContDiffOn ℝ 2 (v_m m) (ball z R) := fun m ↦
    (isClassicalRegNormalizedPLaplaceSolution_iff.mp (hv_sol m)).1
  let K₃₄ := closedBall z ((3 / 4 : ℝ) * R)
  have hK₃₄_cpt : IsCompact K₃₄ := isCompact_closedBall _ _
  have hB₁₂_K₃₄ : B₁₂ ⊆ K₃₄ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hK₃₄_ball : K₃₄ ⊆ ball z R := closedBall_subset_ball (by linarith)
  have hf_K₃₄ : ContinuousOn f K₃₄ :=
    hf.mono ((hK₃₄_ball.trans (ball_subset_closedBall.trans hBR)).trans hU.subset)
  let F_m : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun m x ↦ powerGradient β (ε_m m) (∇ (v_m m) x)
  let G_m : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦
    (‖∇ (v_m m) x‖ ^ 2 + ε_m m) ^ β * (f_m m x + u0_m m x - v_m m x) ^ 2
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖∇ u x‖ ^ (2 * β) * f x ^ 2
  obtain ⟨hF_unif, hG_unif⟩ := uniform_powerGradient_conv_on_closedBall z hR hβ_nn hε_m hε_lim
    hf_K₃₄ hf_conv hu0_conv hv_conv hgrad_m_bnd hgrad_u_bnd hgrad_conv
  have hgrad_u_cont : ContinuousOn (∇ u) K₃₄ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).mono
      (closedBall_subset_ball (by linarith))
  have hgrad_m_cont : ∀ m, ContinuousOn (∇ (v_m m)) K₃₄ := fun m ↦
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (((hv_cd m).of_le (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).mono
      hK₃₄_ball
  have hF_cont : ContinuousOn F K₃₄ :=
    ContinuousOn.comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ powerGradient β p.1 p.2)
      (continuousOn_powerGradient hβ_nn) ((continuousOn_const (c := (0 : ℝ))).prodMk hgrad_u_cont)
      fun _ _ ↦ ⟨(le_rfl : (0 : ℝ) ≤ 0), trivial⟩
  have hFm_cont : ∀ m, ContinuousOn (F_m m) K₃₄ := fun m ↦
    (contDiffOn_powerGradient_gradient β (hε_m m).1 isOpen_ball (hv_cd m)).continuousOn.mono
      hK₃₄_ball
  have hG_eq : ∀ x, G x = (‖∇ u x‖ ^ β * |f x|) ^ 2 := fun x ↦
    (norm_rpow_mul_abs_sq (∇ u x) β (f x)).symm
  have hG_cont : ContinuousOn G K₃₄ :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * β)).comp_continuousOn
      hgrad_u_cont.norm).mul (hf_K₃₄.pow 2)
  have hGm_cont : ∀ m, ContinuousOn (G_m m) K₃₄ := fun m ↦
    ((((hgrad_m_cont m).norm.pow 2).add continuousOn_const).rpow_const fun _ _ ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (hε_m m).1).ne').mul
      ((((hg_m_cont m).mono hK₃₄_ball).sub ((hv_cd m).continuousOn.mono hK₃₄_ball)).pow 2)
  have hG_int_conv := tendsto_setIntegral_real_of_tendstoUniformlyOn ball_subset_closedBall
    measurableSet_ball hK₃₄_cpt hGm_cont hG_cont hG_unif
  have hcacc_m : ∀ (c : EuclideanSpace ℝ (Fin n)) (m : ℕ),
      ∫ x in B₁₂, frobeniusNorm (jacobianMatrix (F_m m) x) ^ 2 ≤
        2 ^ 6 * caccioppoliConst t_minus t_plus n β *
          ((1 / R ^ 2) * (∫ x in B₃₄, ‖F_m m x - c‖ ^ 2) + ∫ x in B₃₄, G_m m x) := fun c m ↦
    setIntegral_frobeniusNorm_sq_jacobianMatrix_powerGradient_halfBall_le hn z hR (hε_m m).1
      ht_minus ht_plus (fun x hx ↦ hp_m_bnd m x hx) hβ_star (hg_m_cont m) (hv_sol m) c
  have hF_c_conv : ∀ c : EuclideanSpace ℝ (Fin n),
      Tendsto (fun m ↦ ∫ x in B₃₄, ‖F_m m x - c‖ ^ 2) atTop (𝓝 (∫ x in B₃₄, ‖F x - c‖ ^ 2)) :=
    fun c ↦ (tendsto_setIntegral_of_tendstoUniformlyOn ball_subset_closedBall measurableSet_ball
      hK₃₄_cpt (fun m ↦ (hFm_cont m).sub (continuousOn_const (c := c)))
      (hF_cont.sub (continuousOn_const (c := c))) (by
        rw [Metric.tendstoUniformlyOn_iff] at hF_unif ⊢; intro η hη
        filter_upwards [hF_unif η hη] with m hm x hx
        change dist (F x - c) (F_m m x - c) < η; rw [dist_sub_right]; exact hm x hx)).1
  have hF_L2_B12 : Tendsto (fun m ↦ ∫ x in B₁₂, ‖F_m m x - F x‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_setIntegral_of_tendstoUniformlyOn hB₁₂_K₃₄ measurableSet_ball hK₃₄_cpt
      hFm_cont hF_cont hF_unif).2
  let μ₁₂ := volume.restrict B₁₂
  let H := Lp (EuclideanSpace ℝ (Fin n × Fin n)) 2 μ₁₂
  have hM_bdd_ex : ∃ M_bdd : ℝ, 0 ≤ M_bdd ∧
      ∀ m : ℕ, ∫ x in B₁₂, frobeniusNorm (jacobianMatrix (F_m m) x) ^ 2 ≤ M_bdd := by
    have hrhs_lim := tendsto_const_nhds (x := 2 ^ 6 * caccioppoliConst t_minus t_plus n β) |>.mul
      ((tendsto_const_nhds (x := 1 / R ^ 2) |>.mul (hF_c_conv 0)).add hG_int_conv)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hrhs_lim).2 _ (lt_add_one _))
    let S_fin : Finset ℝ := insert (max (2 ^ 6 * caccioppoliConst t_minus t_plus n β *
        ((1 / R ^ 2) * (∫ x in B₃₄, ‖F x - 0‖ ^ 2) + ∫ x in B₃₄, G x) + 1) 0)
        ((Finset.range N).image fun m ↦
          ∫ x in B₁₂, frobeniusNorm (jacobianMatrix (F_m m) x) ^ 2)
    refine ⟨S_fin.max' (Finset.insert_nonempty _ _),
      (le_max_right _ _).trans (Finset.le_max' S_fin _ (Finset.mem_insert_self _ _)), fun m ↦ ?_⟩
    by_cases hm : m < N
    · exact Finset.le_max' S_fin _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩))
    · exact ((hcacc_m 0 m).trans (hN m (Nat.le_of_not_lt hm)).le).trans
        ((le_max_left _ _).trans (Finset.le_max' S_fin _ (Finset.mem_insert_self _ _)))
  obtain ⟨M_bdd, hM_bdd_nn, hM_bdd⟩ := hM_bdd_ex
  let flatMat : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n × Fin n) :=
    fun M ↦ WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M p.1 p.2)
  have hMm_memLp : ∀ m, MemLp (fun x ↦ flatMat (jacobianMatrix (F_m m) x)) 2 μ₁₂ := fun m ↦ by
    have hcd := contDiffOn_powerGradient_gradient β (hε_m m).1 isOpen_ball (hv_cd m)
    have hsub : closedBall z ((1 / 2 : ℝ) * R) ⊆ ball z R := closedBall_subset_ball (by linarith)
    refine memLp_two_of_continuousOn_ball (continuousOn_iff_continuous_domRestrict.mpr ?_)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin n ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun p ↦
        ((continuousOn_jacobianMatrix_apply isOpen_ball hcd p.1 p.2).mono hsub).domRestrict)
  let ξ_m : ℕ → H := fun m ↦ (hMm_memLp m).toLp (fun x ↦ flatMat (jacobianMatrix (F_m m) x))
  have hξ_norm : ∀ m,
      ‖ξ_m m‖ ^ 2 = ∫ x in B₁₂, frobeniusNorm (jacobianMatrix (F_m m) x) ^ 2 := by
    intro m; rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hMm_memLp m).coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, frobeniusNorm_sq,
      Fintype.sum_prod_type]
    simp [flatMat, Real.norm_eq_abs, sq_abs]
  have hξ_ball : ∀ m, ξ_m m ∈ closedBall (0 : H) √M_bdd := fun m ↦ by
    rw [mem_closedBall, dist_zero_right]; exact nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
      (by rw [← sq, ← sq, hξ_norm m, Real.sq_sqrt hM_bdd_nn]; exact hM_bdd m)
  have hcomp_ball : IsCompact (closure (toWeakSpace ℝ H '' closedBall (0 : H) √M_bdd)) := by
    have hc := TauCeti.isCompact_toWeakSpace_closedBall
      (surjective_inclusionInDoubleDual_of_hilbert H) (0 : H) √M_bdd
    rwa [hc.isClosed.closure_eq]
  obtain ⟨ξ_lim, φ, hφ_mono, hξ_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp_ball hξ_ball
  let M_lim : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ ξ_lim x (i, j)
  let L_single : Fin n → ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := fun i ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))
  let D_lim : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∑ i : Fin n, (L_single i).comp (innerSL ℝ (WithLp.toLp 2 (fun j ↦ M_lim x i j)))
  have hweak_pair : ∀ G_lp : H,
      Tendsto (fun k ↦ ⟪ξ_m (φ k), G_lp⟫_ℝ) atTop (𝓝 ⟪ξ_lim, G_lp⟫_ℝ) := fun G_lp ↦ by
    have hcont : Continuous (fun w : WeakSpace ℝ H ↦ innerSL ℝ G_lp ((toWeakSpace ℝ H).symm w)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ G_lp)
    have ht := (hcont.tendsto (toWeakSpace ℝ H ξ_lim)).comp hξ_weak
    rw [LinearEquiv.symm_apply_apply, innerSL_apply_apply, real_inner_comm] at ht
    refine ht.congr fun k ↦ ?_
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply, innerSL_apply_apply]
    exact real_inner_comm (ξ_m (φ k)) G_lp
  have hweak_entry : ∀ (i j : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ), MemLp g 2 μ₁₂ →
      Tendsto (fun k ↦ ∫ x in B₁₂, jacobianMatrix (F_m (φ k)) x i j * g x) atTop
        (𝓝 (∫ x in B₁₂, M_lim x i j * g x)) := fun i j g hg ↦ by
    let L_ij : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (i, j) (1 : ℝ))
    have hG_mem : MemLp (fun x ↦ L_ij (g x)) 2 μ₁₂ := L_ij.comp_memLp' hg
    let G_lp : H := hG_mem.toLp (fun x ↦ L_ij (g x))
    have ht := hweak_pair G_lp
    have heq_lim : ⟪ξ_lim, G_lp⟫_ℝ = ∫ x in B₁₂, M_lim x i j * g x := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hG_mem.coeFn_toLp] with x hx
      rw [hx]; dsimp only [L_ij, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp [M_lim, mul_comm]
    rw [heq_lim] at ht; refine ht.congr fun k ↦ ?_
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hMm_memLp (φ k)).coeFn_toLp, hG_mem.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    dsimp only [L_ij, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp [flatMat, mul_comm]
  let V₁₂ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨B₁₂, isOpen_ball⟩
  have hB₁₂_fin : volume B₁₂ < (∞ : ℝ≥0∞) := measure_ball_lt_top
  have hB₁₂_fin_meas : IsFiniteMeasure μ₁₂ := ⟨by rw [Measure.restrict_apply_univ]; exact hB₁₂_fin⟩
  have hM_lim_mem : ∀ i j : Fin n, MemLp (fun x ↦ M_lim x i j) 2 μ₁₂ := fun i j ↦
    ((innerSL ℝ (EuclideanSpace.single (i, j) (1 : ℝ))).comp_memLp' (Lp.memLp ξ_lim)).ae_eq
      (ae_of_all _ fun x ↦ by simp [M_lim, EuclideanSpace.inner_single_left])
  have hF_mem : ∀ i : Fin n, MemLp (fun x ↦ F x i) 2 μ₁₂ := fun i ↦
    memLp_two_of_continuousOn_ball ((continuous_coord i).comp_continuousOn
      (hF_cont.mono (closedBall_subset_closedBall (by linarith))))
  have hFk_cd_R : ∀ k, ContDiffOn ℝ 1 (F_m (φ k)) (ball z R) := fun k ↦
    contDiffOn_powerGradient_gradient β (hε_m (φ k)).1 isOpen_ball (hv_cd (φ k))
  have hD_lim_coord : ∀ i : Fin n, HasWeakFDerivOn volume V₁₂ (fun x ↦ F x i)
      (fun x ↦ innerSL ℝ (WithLp.toLp 2 (fun j ↦ M_lim x i j))) := fun i ↦ by
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    have hloc_lhs : LocallyIntegrableOn (fun x ↦ F x i) V₁₂ volume :=
      IntegrableOn.locallyIntegrableOn ((hF_mem i).integrable one_le_two)
    refine b.hasWeakFDerivOn_of_forall hloc_lhs fun j ↦ ?_
    have hb_eq : b j = EuclideanSpace.single j (1 : ℝ) := by simp [b]
    have hloc_rhs : LocallyIntegrableOn
        (fun x ↦ (innerSL ℝ (WithLp.toLp 2 (fun k ↦ M_lim x i k))) (b j)) V₁₂ volume := by
      have heq : (fun x ↦ (innerSL ℝ (WithLp.toLp 2 (fun k ↦ M_lim x i k))) (b j)) =
          fun x ↦ M_lim x i j := by
        ext x; simp [hb_eq, innerSL_apply_apply, EuclideanSpace.inner_single_right]
      rw [heq]; exact IntegrableOn.locallyIntegrableOn ((hM_lim_mem i j).integrable one_le_two)
    rw [hasWeakLineDerivOn_iff hloc_lhs hloc_rhs]; intro ψ hψ hψc hψV
    rw [show (fun x ↦ ψ x • (innerSL ℝ (WithLp.toLp 2 (fun k ↦ M_lim x i k))) (b j)) =
        fun x ↦ M_lim x i j * ψ x from funext fun x ↦ by
      simp [hb_eq, innerSL_apply_apply, EuclideanSpace.inner_single_right, mul_comm]]
    let dψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ lineDeriv ℝ ψ x (b j)
    have hline_supp : HasCompactSupport dψ :=
      hψc.mono' fun x hx ↦ by_contra fun hnot ↦ hx (lineDeriv_of_notMem_tsupport hnot (b j))
    have hline_cont : Continuous dψ := by
      rw [show dψ = fun x ↦ fderiv ℝ ψ x (b j) from
        funext fun x ↦ (hψ.differentiable (by simp) x).lineDeriv_eq_fderiv]
      exact ((hψ.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hlhs_lim : Tendsto (fun k ↦ ∫ x, dψ x • F_m (φ k) x i) atTop
        (𝓝 (∫ x, dψ x • F x i)) := by
      have hset : ∀ G_fn : EuclideanSpace ℝ (Fin n) → ℝ,
          ∫ x, dψ x • G_fn x = ∫ x in B₁₂, G_fn x * dψ x := fun G_fn ↦ by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          dsimp [dψ, smul_eq_mul]
          rw [lineDeriv_of_notMem_tsupport (fun h ↦ hx (hψV h)) (b j), zero_mul]]
        exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ mul_comm _ _
      simp_rw [hset]
      obtain ⟨M_l, hM_l⟩ := hline_supp.isCompact.exists_bound_of_continuousOn
        hline_cont.continuousOn
      have hl_le : ∀ x ∈ K₃₄, |dψ x| ≤ max M_l 0 := fun x _ ↦ by
        by_cases hxt : x ∈ tsupport dψ
        · exact (Real.norm_eq_abs _ ▸ hM_l x hxt).trans (le_max_left _ _)
        · simp [image_eq_zero_of_notMem_tsupport hxt]
      have hcoord_unif :
          TendstoUniformlyOn (fun k x ↦ F_m (φ k) x i) (fun x ↦ F x i) atTop K₃₄ := by
        rw [Metric.tendstoUniformlyOn_iff] at hF_unif ⊢; intro η hη
        filter_upwards [hφ_mono.tendsto_atTop.eventually (hF_unif η hη)] with k hk x hx
        have hle : |F x i - F_m (φ k) x i| ≤ ‖F x - F_m (φ k) x‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (F x - F_m (φ k) x) i
        have hlt : ‖F x - F_m (φ k) x‖ < η := by rw [← dist_eq_norm]; exact hk x hx
        rw [Real.dist_eq]; exact hle.trans_lt hlt
      exact tendsto_setIntegral_real_of_tendstoUniformlyOn hB₁₂_K₃₄ measurableSet_ball hK₃₄_cpt
        (fun k ↦ ((continuous_coord i).comp_continuousOn (hFm_cont (φ k))).mul
          hline_cont.continuousOn)
        (((continuous_coord i).comp_continuousOn hF_cont).mul hline_cont.continuousOn)
        (tendstoUniformlyOn_mul_of_bdd (le_max_right M_l 0) hcoord_unif hl_le)
    have hrhs_lim : Tendsto (fun k ↦ -∫ x in B₁₂, jacobianMatrix (F_m (φ k)) x i j * ψ x) atTop
        (𝓝 (-∫ x, M_lim x i j * ψ x)) := by
      have ht := (hweak_entry i j ψ (memLp_two_of_continuousOn_ball hψ.continuous.continuousOn)).neg
      rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψV h), mul_zero]] at ht
    have hstep_k : ∀ k : ℕ, ∫ x, dψ x • F_m (φ k) x i =
        -∫ x in B₁₂, jacobianMatrix (F_m (φ k)) x i j * ψ x := fun k ↦ by
      have hfi : ContDiffOn ℝ 1 (fun y ↦ F_m (φ k) y i) B₁₂ :=
        (contDiffOn_coord_of_contDiffOn (hFk_cd_R k) i).mono
          (ball_subset_ball (by linarith : (1 / 2 : ℝ) * R ≤ R))
      have hf_diff : ∀ x ∈ B₁₂, DifferentiableAt ℝ (fun y ↦ F_m (φ k) y i) x := fun x hx ↦
        (hfi.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx)
      have hf_loc : LocallyIntegrableOn (fderiv ℝ (fun y ↦ F_m (φ k) y i)) V₁₂ volume :=
        (hfi.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).locallyIntegrableOn
          measurableSet_ball
      have hibp := ((hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := V₁₂) hf_loc hf_diff)
        |>.hasWeakLineDerivOn (b j)).integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨ψ, hψ, hψc, hψV⟩
      change ∫ x, lineDeriv ℝ ψ x (b j) • F_m (φ k) x i = _ at hibp; dsimp only [dψ]
      rw [hibp, neg_inj, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψV h), mul_zero]]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change ψ x * fderiv ℝ (fun y ↦ F_m (φ k) y i) x (b j) = jacobianMatrix (F_m (φ k)) x i j * ψ x
      rw [hb_eq, jacobianMatrix_apply, partialDeriv_eq_fderiv, mul_comm]
    exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k ↦ (hstep_k k).symm)
  have hF_w12 : MemW1pLoc volume ⟨B₁₂, isOpen_ball⟩ 2 F := by
    rw [memW1pLoc_iff]
    refine ⟨memLpLocOn_piLp_iff.mpr fun i ↦ memLpLocOn_of_memLp (hF_mem i),
      fun x ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M_lim x i j,
      hasWeakGradOn_iff.mpr hD_lim_coord, memLpLocOn_piLp_iff.mpr fun i ↦
        memLpLocOn_piLp_iff.mpr fun j ↦ memLpLocOn_of_memLp (hM_lim_mem i j)⟩
  have hD_lim_weak : HasWeakFDerivOn volume V₁₂ F D_lim := by
    have hsum := HasWeakFDerivOn.sum Finset.univ fun i _ ↦ (hD_lim_coord i).clm_comp (L_single i)
    have hF_eq : (fun x ↦ ∑ i : Fin n, L_single i (F x i)) = F :=
      funext fun x ↦ by ext k; simp [L_single, EuclideanSpace.single, Pi.single_apply]
    rwa [hF_eq] at hsum
  have hweak_M : weakJacobianMatrix B₁₂ F =ᵐ[μ₁₂] M_lim := by
    filter_upwards [weakJacobianMatrix_ae_eq isOpen_ball hD_lim_weak] with x hx; rw [hx]; ext i j
    simp [Matrix.of_apply, D_lim, L_single, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      EuclideanSpace.single, Pi.single_apply]
  have hnorm_lim :
      ‖ξ_lim‖ ^ 2 = ∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hweak_M] with x hx
    rw [real_inner_self_eq_norm_sq, hx, PiLp.norm_sq_eq_of_L2, frobeniusNorm_sq,
      Fintype.sum_prod_type]
    simp [M_lim, Real.norm_eq_abs, sq_abs]
  refine ⟨hF_w12, fun c ↦ ?_, ?_⟩
  · let R_k : ℕ → ℝ := fun m ↦ 2 ^ 6 * caccioppoliConst t_minus t_plus n β *
      ((1 / R ^ 2) * (∫ x in B₃₄, ‖F_m m x - c‖ ^ 2) + ∫ x in B₃₄, G_m m x)
    let R_lim : ℝ := 2 ^ 6 * caccioppoliConst t_minus t_plus n β *
      ((1 / R ^ 2) * (∫ x in B₃₄, ‖F x - c‖ ^ 2) + ∫ x in B₃₄, G x)
    have hR_tendsto : Tendsto (fun k ↦ R_k (φ k)) atTop (𝓝 R_lim) :=
      (tendsto_const_nhds.mul (((tendsto_const_nhds.mul (hF_c_conv c)).add hG_int_conv))).comp
        hφ_mono.tendsto_atTop
    have hsqrt_tendsto := ((Real.continuous_sqrt.tendsto R_lim).comp hR_tendsto).mul_const ‖ξ_lim‖
    have hinner_tendsto := hweak_pair ξ_lim; rw [real_inner_self_eq_norm_sq] at hinner_tendsto
    have hle_k : ∀ k, ⟪ξ_m (φ k), ξ_lim⟫_ℝ ≤ √(R_k (φ k)) * ‖ξ_lim‖ := fun k ↦ by
      have hRk_nn : 0 ≤ R_k (φ k) :=
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _).trans
          (hcacc_m c (φ k))
      have hξ_le : ‖ξ_m (φ k)‖ ≤ √(R_k (φ k)) :=
        nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
          (by rw [← sq, ← sq, hξ_norm (φ k), Real.sq_sqrt hRk_nn]; exact hcacc_m c (φ k))
      exact ((abs_le.mp (abs_real_inner_le_norm _ _)).2).trans
        (mul_le_mul_of_nonneg_right hξ_le (norm_nonneg _))
    have hsq_bound := le_of_tendsto_of_tendsto hinner_tendsto hsqrt_tendsto
      (Eventually.of_forall hle_k)
    have hnorm_le_sqrt : ‖ξ_lim‖ ≤ √R_lim := by
      by_cases h0 : ‖ξ_lim‖ = 0
      · rw [h0]; exact Real.sqrt_nonneg _
      · exact le_of_mul_le_mul_right (by simpa [sq] using hsq_bound)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    have hLHS_le :
        (∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2) ^ (1 / 2 : ℝ) ≤ √R_lim := by
      rw [← hnorm_lim, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]; exact hnorm_le_sqrt
    have hC_ge1 : 1 ≤ 2 ^ 6 * caccioppoliConst t_minus t_plus n β := by
      linarith [one_le_caccioppoliConst t_minus t_plus n β]
    have hsqrt_C : √(2 ^ 6 * caccioppoliConst t_minus t_plus n β) ≤
        2 ^ 6 * caccioppoliConst t_minus t_plus n β :=
      nonneg_le_nonneg_of_sq_le_sq (by linarith)
        (by rw [← sq, ← sq, Real.sq_sqrt (by linarith)]; nlinarith)
    let A := 1 / R * (∫ x in B₃₄, ‖F x - c‖ ^ 2) ^ (1 / 2 : ℝ)
    let B := (∫ x in B₃₄, (‖∇ u x‖ ^ β * |f x|) ^ 2) ^ (1 / 2 : ℝ)
    have hA_nn : 0 ≤ A := mul_nonneg (by positivity)
      (Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _) _)
    have hB_nn : 0 ≤ B :=
      Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _) _
    have hA_sq : A ^ 2 = (1 / R ^ 2) * (∫ x in B₃₄, ‖F x - c‖ ^ 2) := by
      dsimp [A]; rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, one_div_pow]
    have hB_sq : B ^ 2 = ∫ x in B₃₄, G x := by
      dsimp [B]; rw [← Real.rpow_natCast,
        ← Real.rpow_mul (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ (hG_eq x).symm
    have hsqrt_AB : √((1 / R ^ 2) * (∫ x in B₃₄, ‖F x - c‖ ^ 2) + ∫ x in B₃₄, G x) ≤ A + B := by
      rw [← hA_sq, ← hB_sq]; exact Real.sqrt_le_iff.mpr ⟨add_nonneg hA_nn hB_nn, by nlinarith⟩
    calc (∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2) ^ (1 / 2 : ℝ)
        ≤ √R_lim := hLHS_le
      _ = √(2 ^ 6 * caccioppoliConst t_minus t_plus n β) *
            √((1 / R ^ 2) * (∫ x in B₃₄, ‖F x - c‖ ^ 2) + ∫ x in B₃₄, G x) :=
          Real.sqrt_mul (by linarith) _
      _ ≤ (2 ^ 6 * caccioppoliConst t_minus t_plus n β) * (A + B) :=
          mul_le_mul hsqrt_C hsqrt_AB (Real.sqrt_nonneg _) (by linarith)
  · have hVm : MeasurableSet (V₁₂ : Set (EuclideanSpace ℝ (Fin n))) := measurableSet_ball
    have hBm : MeasurableSet B₁₂ := measurableSet_ball
    let C_star := caccioppoliSigma2Const t_minus t_plus n β
    let C_rhs := caccioppoliRhsConst t_minus t_plus n β
    let h_diff : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      C_star * sigma2Matrix (weakJacobianMatrix B₁₂ F x) + C_rhs * G x -
        frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2
    have hweak_mem : ∀ i j : Fin n, MemLp (fun x ↦ weakJacobianMatrix B₁₂ F x i j) 2 μ₁₂ :=
      fun i j ↦ (hM_lim_mem i j).ae_eq (hweak_M.symm.mono fun x hx ↦
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hx)
    have hfrob_int : IntegrableOn
        (fun x ↦ frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2) B₁₂ volume := by
      simp only [IntegrableOn, frobeniusNorm_sq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hweak_mem i j).integrable_sq
    have hσ₂_int : IntegrableOn
        (fun x ↦ sigma2Matrix (weakJacobianMatrix B₁₂ F x)) B₁₂ volume := by
      simp only [IntegrableOn, sigma2Matrix_def]
      refine Integrable.neg (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ ?_)
      split_ifs
      · exact ((hweak_mem i i).integrable_mul (hweak_mem j j)).sub
          ((hweak_mem i j).integrable_mul (hweak_mem j i))
      · exact integrable_zero _ _ _
    have hG_int : IntegrableOn G B₁₂ volume :=
      (hG_cont.integrableOn_compact hK₃₄_cpt).mono_set hB₁₂_K₃₄
    have hdiff_int : IntegrableOn h_diff B₁₂ volume :=
      ((hσ₂_int.const_mul C_star).add (hG_int.const_mul C_rhs)).sub hfrob_int
    have hpos := TauCeti.ae_nonneg_of_forall_integral_mul_nonneg (Ω := V₁₂)
      (h := fun x : V₁₂ ↦ h_diff x.1)
      ((locallyIntegrable_comap hVm).2 hdiff_int.locallyIntegrableOn) fun ψ hψ0 ↦ ?_
    · have hpos' : ∀ᵐ x ∂μ₁₂, 0 ≤ h_diff x := (ae_restrict_iff_subtype hBm).mpr hpos
      filter_upwards [hpos'] with x hx; dsimp only [h_diff, C_star, C_rhs, G] at hx; linarith
    · have hψ_cont : Continuous (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := ψ.continuous
      have hψ_supp : HasCompactSupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := ψ.hasCompactSupport
      obtain ⟨Mψ, hMψ⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
      let Cψ : ℝ := max Mψ 0
      have hψ_bnd : ∀ x, |ψ x| ≤ Cψ := fun x ↦ by
        by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
        · exact (Real.norm_eq_abs _ ▸ hMψ x hx).trans (le_max_left _ _)
        · simp [image_eq_zero_of_notMem_tsupport hx, Cψ]
      have hmul_mem : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ},
          MemLp g 2 μ₁₂ → MemLp (fun x ↦ ψ x * g x) 2 μ₁₂ := fun {g} hg ↦ by
        have haesm : AEStronglyMeasurable (fun x ↦ ψ x * g x) μ₁₂ :=
          hψ_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm haesm]
        refine Integrable.mono' (hg.integrable_sq.const_mul (Cψ ^ 2)) (haesm.norm.pow 2)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, mul_pow, sq_abs (g x)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hψ_bnd x) 2)
          (sq_nonneg _)
      have hmul_int : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ},
          IntegrableOn g B₁₂ volume → IntegrableOn (fun x ↦ g x * ψ x) B₁₂ volume :=
        fun {g} hg ↦ (hg.bdd_mul hψ_cont.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_bnd x)).congr
          (ae_of_all _ fun _ ↦ mul_comm _ _)
      let I_frob : ℕ → ℝ := fun k ↦
        ∫ x in B₁₂, frobeniusNorm (jacobianMatrix (F_m (φ k)) x) ^ 2 * ψ x
      let I_σ : ℕ → ℝ := fun k ↦ ∫ x in B₁₂, sigma2Matrix (jacobianMatrix (F_m (φ k)) x) * ψ x
      let I_rhs : ℕ → ℝ := fun k ↦ ∫ x in B₁₂, G_m (φ k) x * ψ x
      let K₁₂ := closedBall z ((1 / 2 : ℝ) * R)
      have hK₁₂_cpt : IsCompact K₁₂ := isCompact_closedBall _ _
      have hK₁₂_sub : K₁₂ ⊆ ball z R := closedBall_subset_ball (by linarith)
      have hJ_cont : ∀ k i j, ContinuousOn (fun x ↦ jacobianMatrix (F_m (φ k)) x i j) K₁₂ :=
        fun k i j ↦ (continuousOn_jacobianMatrix_apply isOpen_ball (hFk_cd_R k) i j).mono hK₁₂_sub
      have hfrob_m_cont : ∀ k,
          ContinuousOn (fun x ↦ frobeniusNorm (jacobianMatrix (F_m (φ k)) x) ^ 2) K₁₂ :=
        fun k ↦ by
        simp only [frobeniusNorm_sq]
        exact continuousOn_finsetSum Finset.univ fun i _ ↦
          continuousOn_finsetSum Finset.univ fun j _ ↦ (hJ_cont k i j).pow 2
      have hσ_m_cont : ∀ k,
          ContinuousOn (fun x ↦ sigma2Matrix (jacobianMatrix (F_m (φ k)) x)) K₁₂ := fun k ↦ by
        simp only [sigma2Matrix_def]
        refine ContinuousOn.neg (continuousOn_finsetSum Finset.univ fun i _ ↦
          continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
        split_ifs
        · exact ((hJ_cont k i i).mul (hJ_cont k j j)).sub ((hJ_cont k i j).mul (hJ_cont k j i))
        · exact continuousOn_const
      have hk_ineq : ∀ k, I_frob k ≤ C_star * I_σ k + C_rhs * I_rhs k := fun k ↦ by
        have hif := hmul_int (((hfrob_m_cont k).integrableOn_compact hK₁₂_cpt).mono_set
          ball_subset_closedBall)
        have his := hmul_int (((hσ_m_cont k).integrableOn_compact hK₁₂_cpt).mono_set
          ball_subset_closedBall)
        have hir := hmul_int (((hGm_cont (φ k)).integrableOn_compact hK₃₄_cpt).mono_set hB₁₂_K₃₄)
        have hrhs_int : IntegrableOn (fun x ↦
            C_star * (sigma2Matrix (jacobianMatrix (F_m (φ k)) x) * ψ x) +
              C_rhs * (G_m (φ k) x * ψ x)) B₁₂ volume :=
          (his.const_mul C_star).add (hir.const_mul C_rhs)
        have hmono := setIntegral_mono_on hif hrhs_int measurableSet_ball fun x hx ↦ by
          have hpt := frobeniusNorm_sq_jacobianMatrix_powerGradient_le_sigma2_add_rhs hn
            isOpen_ball (hε_m (φ k)).1 ht_minus ht_plus (fun y hy ↦ hp_m_bnd (φ k) y hy)
            hβ_star (hv_sol (φ k)) x (ball_subset_ball (by linarith) hx)
          have hm := mul_le_mul_of_nonneg_right hpt (hψ0 x)
          dsimp only [C_star, C_rhs, G_m, F_m] at hm ⊢; linarith
        rwa [integral_add (his.const_mul C_star) (hir.const_mul C_rhs), integral_const_mul,
          integral_const_mul] at hmono
      let M_lim_frob : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ frobeniusNorm (M_lim x) ^ 2
      have hM_lim_frob_int : IntegrableOn M_lim_frob B₁₂ volume :=
        hfrob_int.congr_fun_ae (hweak_M.mono fun x hx ↦ by dsimp [M_lim_frob]; rw [hx])
      have hlhs_sub : ∀ k,
          2 * (∑ i : Fin n, ∑ j : Fin n,
              ∫ x in B₁₂, jacobianMatrix (F_m (φ k)) x i j * (ψ x * M_lim x i j)) -
            ∫ x in B₁₂, M_lim_frob x * ψ x ≤ I_frob k := fun k ↦ by
        have hcross_int : ∀ i j : Fin n, IntegrableOn
            (fun x ↦ jacobianMatrix (F_m (φ k)) x i j * (ψ x * M_lim x i j)) B₁₂ volume :=
          fun i j ↦ (memLp_two_of_continuousOn_ball (hJ_cont k i j)).integrable_mul
            (hmul_mem (hM_lim_mem i j))
        have hsum_int : IntegrableOn (fun x ↦ 2 * ∑ i : Fin n, ∑ j : Fin n,
            jacobianMatrix (F_m (φ k)) x i j * (ψ x * M_lim x i j)) B₁₂ volume :=
          (integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hcross_int i j).const_mul 2
        have hif := hmul_int (((hfrob_m_cont k).integrableOn_compact hK₁₂_cpt).mono_set
          ball_subset_closedBall)
        have hm := hmul_int hM_lim_frob_int
        have hlhs_int : IntegrableOn (fun x ↦
            (2 * ∑ i : Fin n, ∑ j : Fin n,
              jacobianMatrix (F_m (φ k)) x i j * (ψ x * M_lim x i j)) -
              M_lim_frob x * ψ x) B₁₂ volume := hsum_int.sub hm
        have hmono := setIntegral_mono_on hlhs_int hif measurableSet_ball fun x _ ↦ by
          have hsq : 0 ≤ ψ x * ∑ i : Fin n, ∑ j : Fin n,
              (jacobianMatrix (F_m (φ k)) x i j - M_lim x i j) ^ 2 :=
            mul_nonneg (hψ0 x) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hexp : ψ x * ∑ i : Fin n, ∑ j : Fin n,
                (jacobianMatrix (F_m (φ k)) x i j - M_lim x i j) ^ 2 =
              frobeniusNorm (jacobianMatrix (F_m (φ k)) x) ^ 2 * ψ x -
                (2 * ∑ i : Fin n, ∑ j : Fin n,
                  jacobianMatrix (F_m (φ k)) x i j * (ψ x * M_lim x i j) -
                M_lim_frob x * ψ x) := by
            simp only [frobeniusNorm_sq, M_lim_frob, sub_sq, Finset.sum_add_distrib,
              Finset.sum_sub_distrib, Finset.mul_sum]
            ring_nf; simp only [Finset.mul_sum]; ring_nf
          linarith
        rw [integral_sub hsum_int hm, integral_const_mul,
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hcross_int i j] at hmono
        simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hcross_int _ j] at hmono; exact hmono
      have hlhs_lim : Tendsto (fun k ↦ 2 * (∑ i : Fin n, ∑ j : Fin n,
            ∫ x in B₁₂, jacobianMatrix (F_m (φ k)) x i j * (ψ x * M_lim x i j)) -
            ∫ x in B₁₂, M_lim_frob x * ψ x) atTop
          (𝓝 (∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2 * ψ x)) := by
        have hsum_lim := ((tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_finsetSum Finset.univ fun j _ ↦
            hweak_entry i j _ (hmul_mem (hM_lim_mem i j))).const_mul 2).sub
          (tendsto_const_nhds (x := ∫ x in B₁₂, M_lim_frob x * ψ x))
        have hint_entry : ∀ i j : Fin n,
            IntegrableOn (fun x ↦ M_lim x i j * (ψ x * M_lim x i j)) B₁₂ volume :=
          fun i j ↦ (hM_lim_mem i j).integrable_mul (hmul_mem (hM_lim_mem i j))
        have hsum_int : ∑ i : Fin n, ∑ j : Fin n,
              ∫ x in B₁₂, M_lim x i j * (ψ x * M_lim x i j) = ∫ x in B₁₂, M_lim_frob x * ψ x := by
          simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_entry _ j]
          rw [← integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hint_entry i j]
          refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
          simp only [M_lim_frob, frobeniusNorm_sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hlim_eq : 2 * (∑ i : Fin n, ∑ j : Fin n,
              ∫ x in B₁₂, M_lim x i j * (ψ x * M_lim x i j)) - ∫ x in B₁₂, M_lim_frob x * ψ x =
            ∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2 * ψ x := by
          rw [hsum_int, show 2 * (∫ x in B₁₂, M_lim_frob x * ψ x) -
              ∫ x in B₁₂, M_lim_frob x * ψ x = ∫ x in B₁₂, M_lim_frob x * ψ x by ring]
          refine integral_congr_ae (hweak_M.mono fun x hx ↦ ?_); dsimp only [M_lim_frob]; rw [hx]
        rwa [hlim_eq] at hsum_lim
      let K_ψ : Set (EuclideanSpace ℝ (Fin n)) := tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
      have hKψ_closed : IsClosed K_ψ := isClosed_tsupport _
      have hKψ_meas : MeasurableSet K_ψ := hKψ_closed.measurableSet
      have hKψ_sub : K_ψ ⊆ B₁₂ := ψ.tsupport_subset
      have hKψ_cl_cpt : IsCompact (closure K_ψ) := hKψ_closed.closure_eq.symm ▸ hψ_supp.isCompact
      have hKψ_cl_sub : closure K_ψ ⊆ B₁₂ := hKψ_closed.closure_eq.symm ▸ hKψ_sub
      have hσ_lim : Tendsto I_σ atTop
          (𝓝 (∫ x in B₁₂, sigma2Matrix (weakJacobianMatrix B₁₂ F x) * ψ x)) := by
        have hFk_cd : ∀ k, ContDiffOn ℝ 1 (F_m (φ k)) B₁₂ := fun k ↦
          (hFk_cd_R k).mono (ball_subset_ball (by linarith))
        have hFk_w12 : ∀ k, MemW1pLoc volume ⟨B₁₂, isOpen_ball⟩ 2 (F_m (φ k)) := fun k ↦
          (memW1pLoc_powerGradient_gradient β (hε_m (φ k)).1 isOpen_ball
            (hv_cd (φ k))).mono (ball_subset_ball (by linarith) :
              (⟨B₁₂, isOpen_ball⟩ : Opens _) ≤ ⟨ball z R, isOpen_ball⟩)
        have hF_Kψ_conv : Tendsto (fun k ↦ ∫ x in K_ψ, ‖F_m (φ k) x - F x‖ ^ 2) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (fun k ↦ setIntegral_mono_set
              (((((hFm_cont (φ k)).sub hF_cont).norm.pow 2).integrableOn_compact
                hK₃₄_cpt).mono_set hB₁₂_K₃₄)
              (Eventually.of_forall fun _ ↦ sq_nonneg _) hKψ_sub.eventuallySubset)
            (hF_L2_B12.comp hφ_mono.tendsto_atTop)
        have hDF_weak : ∀ (i j : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ),
            MemLp g 2 (volume.restrict K_ψ) →
            Tendsto (fun k ↦ ∫ x in K_ψ, weakJacobianMatrix B₁₂ (F_m (φ k)) x i j * g x) atTop
              (𝓝 (∫ x in K_ψ, weakJacobianMatrix B₁₂ F x i j * g x)) := fun i j g hg ↦ by
          have hg_ind : MemLp (K_ψ.indicator g) 2 μ₁₂ :=
            ((memLp_indicator_iff_restrict hKψ_meas.nullMeasurableSet).mpr hg).mono_measure
              Measure.restrict_le_self
          have hind_mul : ∀ (a : EuclideanSpace ℝ (Fin n) → ℝ),
              ∫ x in B₁₂, a x * K_ψ.indicator g x = ∫ x in K_ψ, a x * g x := fun a ↦ by
            have hfun : (fun x ↦ a x * K_ψ.indicator g x) = K_ψ.indicator (fun x ↦ a x * g x) := by
              ext x; by_cases hx : x ∈ K_ψ <;> simp [hx]
            rw [hfun, setIntegral_indicator hKψ_meas, inter_eq_self_of_subset_right hKψ_sub]
          have ht := hweak_entry i j (K_ψ.indicator g) hg_ind
          have heq_lim : ∫ x in B₁₂, M_lim x i j * K_ψ.indicator g x =
              ∫ x in K_ψ, weakJacobianMatrix B₁₂ F x i j * g x := by
            rw [hind_mul]; refine integral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hKψ_sub hweak_M] with x hx
            rw [hx]
          rw [heq_lim] at ht; refine ht.congr fun k ↦ ?_
          rw [hind_mul]; refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hKψ_sub
            (weakJacobianMatrix_ae_eq_jacobianMatrix isOpen_ball (hFk_cd k))] with x hx; rw [hx]
        refine (tendsto_setIntegral_sigma2Matrix_weakJacobianMatrix_mul isOpen_ball hFk_w12 hF_w12
          hKψ_cl_cpt hKψ_cl_sub (ψ.contDiff.of_le (by simp)) hψ_supp subset_rfl hF_Kψ_conv
          hDF_weak).congr fun k ↦ integral_congr_ae ?_
        filter_upwards [weakJacobianMatrix_ae_eq_jacobianMatrix isOpen_ball (hFk_cd k)] with x hx
        rw [hx]
      have hG_sub_unif : TendstoUniformlyOn (fun k ↦ G_m (φ k)) G atTop K₃₄ := by
        rw [Metric.tendstoUniformlyOn_iff] at hG_unif ⊢
        exact fun η hη ↦ hφ_mono.tendsto_atTop.eventually (hG_unif η hη)
      have hIrhs_lim : Tendsto I_rhs atTop (𝓝 (∫ x in B₁₂, G x * ψ x)) :=
        tendsto_setIntegral_real_of_tendstoUniformlyOn hB₁₂_K₃₄ measurableSet_ball hK₃₄_cpt
          (fun k ↦ (hGm_cont (φ k)).mul hψ_cont.continuousOn) (hG_cont.mul hψ_cont.continuousOn)
          (tendstoUniformlyOn_mul_of_bdd (le_max_right Mψ 0) hG_sub_unif fun x _ ↦ hψ_bnd x)
      have hlim_ineq := le_of_tendsto_of_tendsto hlhs_lim
        ((hσ_lim.const_mul C_star).add (hIrhs_lim.const_mul C_rhs))
        (Eventually.of_forall fun k ↦ (hlhs_sub k).trans (hk_ineq k))
      have hint_σ_ψ := hmul_int hσ₂_int; have hint_G_ψ := hmul_int hG_int
      have hint_f_ψ := hmul_int hfrob_int
      have hsum_σG : IntegrableOn (fun x ↦
          C_star * (sigma2Matrix (weakJacobianMatrix B₁₂ F x) * ψ x) +
            C_rhs * (G x * ψ x)) B₁₂ volume :=
        (hint_σ_ψ.const_mul C_star).add (hint_G_ψ.const_mul C_rhs)
      have hsub_nn : 0 ≤ ∫ x in B₁₂, h_diff x * ψ x := by
        have hfun : (fun x ↦ h_diff x * ψ x) = fun x ↦ (C_star *
            (sigma2Matrix (weakJacobianMatrix B₁₂ F x) * ψ x) + C_rhs * (G x * ψ x)) -
            frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2 * ψ x := by
          ext x; dsimp [h_diff]; ring
        have heq_int : ∫ x in B₁₂, h_diff x * ψ x =
            C_star * (∫ x in B₁₂, sigma2Matrix (weakJacobianMatrix B₁₂ F x) * ψ x) +
              C_rhs * (∫ x in B₁₂, G x * ψ x) -
              ∫ x in B₁₂, frobeniusNorm (weakJacobianMatrix B₁₂ F x) ^ 2 * ψ x := by
          rw [hfun, integral_sub hsum_σG hint_f_ψ,
            integral_add (hint_σ_ψ.const_mul C_star) (hint_G_ψ.const_mul C_rhs),
            integral_const_mul, integral_const_mul]
        linarith
      change 0 ≤ ∫ x : B₁₂, (fun y ↦ ψ y * h_diff y) x.1 ∂Measure.comap Subtype.val volume
      rw [integral_subtype_comap hBm (fun y ↦ ψ y * h_diff y)]
      exact hsub_nn.trans_eq (setIntegral_congr_fun hBm fun _ _ ↦ mul_comm _ _)

/-- Quantitative interior $W^{1,2}_{\mathrm{loc}}$ regularity, concentric-ball Caccioppoli
bound, and almost-everywhere $\sigma_2$ inequality for viscosity solutions $u$ to the
inhomogeneous normalized $p(\cdot)$-Laplace equation $-\Delta^N_{p(\cdot)} u = f$ across any
subdomain $U \Subset \Omega$ on which $1 < t_- \le p(x) \le t_+$ and
$\beta > \beta_\star(n, t_+)$ ($\beta \ge 0$). -/
theorem thm4_1_sobolev_reg_and_sigma2 {n : ℕ} (hn : 2 ≤ n)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) (hU : IsSubdomain U Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) (hf : ContinuousOn f Ω)
    (hu : IsNormalizedPLaplaceViscositySolution Ω p f u)
    {t_minus t_plus β : ℝ} (ht_minus : 1 < t_minus)
    (hpU : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hβ_star : betaStar n t_plus < β) (hβ_nn : 0 ≤ β) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ powerGradient β 0 (∇ u x)
    MemW1pLoc volume ⟨U, hU.isOpen⟩ 2 F ∧
      (∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ) (c : EuclideanSpace ℝ (Fin n)),
        0 < R → closedBall z R ⊆ U →
          (∫ x in ball z ((1 / 2 : ℝ) * R),
            frobeniusNorm (weakJacobianMatrix U F x) ^ 2) ^ (1 / 2 : ℝ) ≤
          2 ^ 6 * caccioppoliConst t_minus t_plus n β *
            (1 / R * (∫ x in ball z ((3 / 4 : ℝ) * R), ‖F x - c‖ ^ 2) ^ (1 / 2 : ℝ) +
              (∫ x in ball z ((3 / 4 : ℝ) * R), (‖∇ u x‖ ^ β * |f x|) ^ 2) ^ (1 / 2 : ℝ))) ∧
      ∀ᵐ x ∂volume.restrict U,
        frobeniusNorm (weakJacobianMatrix U F x) ^ 2 ≤
          caccioppoliSigma2Const t_minus t_plus n β *
            sigma2Matrix (weakJacobianMatrix U F x) +
          caccioppoliRhsConst t_minus t_plus n β * ‖∇ u x‖ ^ (2 * β) * f x ^ 2 := by
  intro F; obtain ⟨x₀, hx₀⟩ := hU.nonempty
  have ht_plus : t_minus ≤ t_plus := (hpU x₀ hx₀).1.trans (hpU x₀ hx₀).2
  have hF_loc : MemW1pLoc volume ⟨U, hU.isOpen⟩ 2 F := by
    refine memW1pLoc_of_locally (by simp) hU.isOpen fun z hz ↦ ?_
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU.isOpen z hz
    have hBR : closedBall z (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
    refine ⟨ball z ((1 / 2 : ℝ) * (r / 2)), isOpen_ball, mem_ball_self (by positivity),
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hBR,
      (sobolev_reg_and_sigma2_on_halfBall hn hΩ hU hp hf hu ht_minus ht_plus hpU
        hβ_star hβ_nn z (half_pos hr) hBR).1⟩
  refine ⟨hF_loc, fun z R c hR hBR ↦ ?_, ?_⟩
  · have hcacc := (sobolev_reg_and_sigma2_on_halfBall hn hΩ hU hp hf hu ht_minus ht_plus hpU
      hβ_star hβ_nn z hR hBR).2.1 c
    have hB_sub : ball z ((1 / 2 : ℝ) * R) ⊆ U :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hBR
    refine (le_of_eq (congrArg (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (integral_congr_ae ?_))).trans hcacc
    filter_upwards [weakJacobianMatrix_ae_eq_of_subset isOpen_ball hU.isOpen hB_sub hF_loc]
      with x hx; rw [hx]
  · refine ae_restrict_of_forall_open_ball_ae hU.isOpen fun z hz ↦ ?_
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU.isOpen z hz
    have hBR : closedBall z (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
    have hB_sub : ball z ((1 / 2 : ℝ) * (r / 2)) ⊆ U :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hBR
    have hσ₂_ball := (sobolev_reg_and_sigma2_on_halfBall hn hΩ hU hp hf hu ht_minus ht_plus hpU
      hβ_star hβ_nn z (half_pos hr) hBR).2.2
    refine ⟨r / 2, half_pos hr, hBR, ?_⟩
    filter_upwards [hσ₂_ball, weakJacobianMatrix_ae_eq_of_subset isOpen_ball hU.isOpen hB_sub
      hF_loc] with x hx hxeq; rwa [← hxeq]

end WeakCompactness

end

end Papers.arxiv_2403_03784
