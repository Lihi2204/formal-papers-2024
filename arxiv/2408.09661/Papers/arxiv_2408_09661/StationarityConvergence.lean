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

public import Papers.arxiv_2408_09661.DescentConvergence

/-!
# EBSA Outer Stationarity Convergence and Penalty Boundedness

Clarke and Bouligand stationarity along $K_2$-accumulation points (Theorem 4.5), and multiplier
boundedness and global stationarity under ENNAMCQ (Theorem 4.6, extracting the contradicting
subsequence from `inStationary` rather than possibly empty $K_2$).

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.cStationarySP_of_inK2_subseq`: Theorem 4.5(a).
- `Papers.arxiv_2408_09661.BilevelProblem.bStationarySP_of_inK2_subseq`: Theorem 4.5(b).
- `Papers.arxiv_2408_09661.BilevelProblem.isBounded_multipliers_of_ENNAMCQ`: Theorem 4.6
  multiplier boundedness along EBSA runs.
- `Papers.arxiv_2408_09661.BilevelProblem.isBounded_multipliers_and_cStationarySP_of_ENNAMCQ`:
  Theorem 4.6 combined C-stationarity conclusion.

## Source correspondence

- `arXiv:2408.09661v1`, Section 4.1 (`Theorem \ref{alsta}`, `Theorem \ref{penaty}`,
  lines 2878-2999).

## Formalization Notes

- In `arXiv:2408.09661v1`, Theorem 4.5 (`\label{alsta}`, lines 2880-2943) asserts C- and
  B-stationarity for *any* full-sequence accumulation point of $\{(x_k, y_{k+1})\}$, whereas its
  proof applies only along $K_2$-cluster points; a 4-periodic trace with infinite $K_2$ can have
  infeasible non-$K_2$ accumulation points (`exists_counterexample_thm_4_5_non_k2_accum`).
- In `arXiv:2408.09661v1`, the proof of Theorem 4.6 (`\label{penaty}`, line 2963) extracts the
  divergent subsequence $\bar{K}_0$ from $K_2$, which can be empty when $c_k \to \infty$; the
  repaired proof in `isBounded_multipliers_of_ENNAMCQ` extracts it from `inStationary`.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma lpInj2 {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

namespace BilevelProblem

variable {d l m p q : ℕ}

private lemma contSliceDerivs (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) :
    Continuous (fun xy : Euc d × Euc l ↦ ∇ (fun x' ↦ P.upperObj x' xy.2) xy.1) ∧
    Continuous (fun xy : Euc d × Euc l ↦ ∇ (P.upperObj xy.1) xy.2) ∧
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ P.upperIneq x' xy.2) xy.1) ∧
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (P.upperIneq xy.1) xy.2) ∧
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ P.upperEq x' xy.2) xy.1) ∧
    Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (P.upperEq xy.1) xy.2) := by
  rcases P.hasStandingSmoothness_def.mp hsmooth with ⟨hF1, hG1, hH1, _, _⟩
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  let inlL : Euc d →L[ℝ] WithLp 2 (Euc d × Euc l) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc d) (Euc l))
  let inrL : Euc l →L[ℝ] WithLp 2 (Euc d × Euc l) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))
  have sliceX {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
      {Φ : Euc d → Euc l → C}
      (hΦ : ContDiff ℝ 1 fun z : WithLp 2 (Euc d × Euc l) ↦ Φ z.ofLp.1 z.ofLp.2) :
      Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ Φ x' xy.2) xy.1) := by
    have heq : (fun xy : Euc d × Euc l ↦ fderiv ℝ (fun x' ↦ Φ x' xy.2) xy.1) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦ Φ z.ofLp.1 z.ofLp.2)
          (e xy)).comp inlL := by
      ext xy dx : 2
      have hline : HasFDerivAt (fun x' : Euc d ↦ (WithLp.toLp 2 (x', xy.2) :
          WithLp 2 (Euc d × Euc l))) inlL xy.1 := by
        rw [show (fun x' : Euc d ↦ (WithLp.toLp 2 (x', xy.2) : WithLp 2 (Euc d × Euc l))) =
            fun x' ↦ e (0, xy.2) + inlL x' by
          ext x' : 1; apply WithLp.ofLp_injective 2; simp [e, inlL]]
        exact inlL.hasFDerivAt.const_add _
      have hfd := ((hΦ.differentiable one_ne_zero (e xy)).hasFDerivAt.comp xy.1 hline).fderiv
      exact congrArg (fun T : Euc d →L[ℝ] C ↦ T dx) hfd
    rw [heq]
    exact (((ContinuousLinearMap.compL ℝ (Euc d) _ C).flip inlL).continuous).comp
      ((hΦ.continuous_fderiv one_ne_zero).comp e.continuous)
  have sliceY {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
      {Φ : Euc d → Euc l → C}
      (hΦ : ContDiff ℝ 1 fun z : WithLp 2 (Euc d × Euc l) ↦ Φ z.ofLp.1 z.ofLp.2) :
      Continuous (fun xy : Euc d × Euc l ↦ fderiv ℝ (Φ xy.1) xy.2) := by
    have heq : (fun xy : Euc d × Euc l ↦ fderiv ℝ (Φ xy.1) xy.2) =
        fun xy ↦ (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦ Φ z.ofLp.1 z.ofLp.2)
          (e xy)).comp inrL := by
      ext xy dy : 2
      have hline : HasFDerivAt (fun y' : Euc l ↦ (WithLp.toLp 2 (xy.1, y') :
          WithLp 2 (Euc d × Euc l))) inrL xy.2 := by
        rw [show (fun y' : Euc l ↦ (WithLp.toLp 2 (xy.1, y') : WithLp 2 (Euc d × Euc l))) =
            fun y' ↦ e (xy.1, 0) + inrL y' by
          ext y' : 1; apply WithLp.ofLp_injective 2; simp [e, inrL]]
        exact inrL.hasFDerivAt.const_add _
      have hfd := ((hΦ.differentiable one_ne_zero (e xy)).hasFDerivAt.comp xy.2 hline).fderiv
      exact congrArg (fun T : Euc l →L[ℝ] C ↦ T dy) hfd
    rw [heq]
    exact (((ContinuousLinearMap.compL ℝ (Euc l) _ C).flip inrL).continuous).comp
      ((hΦ.continuous_fderiv one_ne_zero).comp e.continuous)
  exact ⟨(InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (sliceX hF1),
    (InnerProductSpace.toDual ℝ (Euc l)).symm.continuous.comp (sliceY hF1),
    sliceX hG1, sliceY hG1, sliceX hH1, sliceY hH1⟩

private lemma stationarySP_of_inK2_subseq_core (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    (hStat : Set.Infinite {k | tr.inStationary P k})
    (hInfK2 : Set.Infinite {k | tr.inK2 P k})
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hK2 : ∀ j, tr.inK2 P (ψ j))
    {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    {lamBar : Euc p} {muBar : Euc q} {VBar : Euc d →L[ℝ] Euc l}
    (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hconv_x : Tendsto (fun j ↦ tr.x (ψ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (ψ j + 1)) atTop (𝓝 yBar))
    (hconv_lam : Tendsto (fun j ↦ tr.lam (ψ j + 1)) atTop (𝓝 lamBar))
    (hconv_mu : Tendsto (fun j ↦ tr.mu (ψ j + 1)) atTop (𝓝 muBar))
    (hconv_V : Tendsto (fun j ↦ tr.V (ψ j)) atTop (𝓝 VBar)) :
    (∀ i : Fin p, P.upperIneq xBar yBar i ≤ 0) ∧
      P.upperEq xBar yBar = 0 ∧
      P.IsLowerKKT xBar yBar uBar ∧
      (∀ i : Fin p, 0 ≤ lamBar i) ∧
      (∀ i : Fin p, lamBar i * P.upperIneq xBar yBar i = 0) ∧
      ∇ (fun x' ↦ P.upperObj x' yBar) xBar +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' yBar) xBar).adjoint lamBar +
        (fderiv ℝ (fun x' ↦ P.upperEq x' yBar) xBar).adjoint muBar +
        VBar.adjoint (∇ (P.upperObj xBar) yBar +
          (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamBar +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint muBar) = 0 := by
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hsm := P.hasStandingSmoothness_def.mp hsmooth
  have hlam_nn : ∀ j (i : Fin p), 0 ≤ tr.lam (ψ j + 1) i := fun j i ↦ by
    have hS := (EBSASequence.inK2_iff.mp (hK2 j)).1
    have hK1 := (EBSASequence.inStationary_iff.mp hS).1
    have hd := (EBSASequence.inStationary_iff.mp hS).2
    rw [((hrunD.2.2.2.2 (ψ j) hK1).2.2.2.2.2.2.2.2.2.2.2.1 hd).1 i]
    exact le_max_left _ _
  have hlamBar_nn : ∀ i : Fin p, 0 ≤ lamBar i := fun i ↦
    ge_of_tendsto (((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.tendsto lamBar).comp
      hconv_lam) (Eventually.of_forall fun j ↦ hlam_nn j i)
  have hG_cont : Continuous (fun xy : WithLp 2 (Euc d × Euc l) ↦
      P.upperIneq xy.ofLp.1 xy.ofLp.2) := hsm.2.1.continuous
  have hH_cont : Continuous (fun xy : WithLp 2 (Euc d × Euc l) ↦
      P.upperEq xy.ofLp.1 xy.ofLp.2) := hsm.2.2.1.continuous
  have hres_lim : Tendsto (fun j ↦ P.upperResidual (tr.lam (ψ j + 1)) (tr.x (ψ j))
      (tr.y (ψ j + 1))) atTop (𝓝 (P.upperResidual lamBar xBar yBar)) :=
    ((P.continuous_upperResidual hG_cont hH_cont).tendsto (lamBar, xBar, yBar)).comp
      (hconv_lam.prodMk_nhds (hconv_x.prodMk_nhds hconv_y))
  have hε0 : Tendsto (fun j ↦ tr.εSeq (ψ j)) atTop (𝓝 0) :=
    (hrun.tendsto_εSeq_zero_of_infinite_inK2 hcfg hInfK2).comp hψ.tendsto_atTop
  have hres0 : Tendsto (fun j ↦ P.upperResidual (tr.lam (ψ j + 1)) (tr.x (ψ j))
      (tr.y (ψ j + 1))) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ P.upperResidual_nonneg _ _ _)
      (fun j ↦ (EBSASequence.inK2_iff.mp (hK2 j)).2.le) hε0
  obtain ⟨hHz, hGn, hcomp⟩ := (P.upperResidual_eq_zero_iff hlamBar_nn xBar yBar).mp
    (tendsto_nhds_unique hres_lim hres0)
  rcases P.contSliceDerivs hsmooth with ⟨hc_Fx, hc_Fy, hc_Gx, hc_Gy, hc_Hx, hc_Hy⟩
  have hxy := hconv_x.prodMk_nhds hconv_y
  have htGx : Tendsto (fun j ↦ (fderiv ℝ (fun x' ↦ P.upperIneq x' (tr.y (ψ j + 1)))
      (tr.x (ψ j))).adjoint (tr.lam (ψ j + 1))) atTop
      (𝓝 ((fderiv ℝ (fun x' ↦ P.upperIneq x' yBar) xBar).adjoint lamBar)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
        ((hc_Gx.tendsto _).comp hxy)).prodMk_nhds hconv_lam)
  have htHx : Tendsto (fun j ↦ (fderiv ℝ (fun x' ↦ P.upperEq x' (tr.y (ψ j + 1)))
      (tr.x (ψ j))).adjoint (tr.mu (ψ j + 1))) atTop
      (𝓝 ((fderiv ℝ (fun x' ↦ P.upperEq x' yBar) xBar).adjoint muBar)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
        ((hc_Hx.tendsto _).comp hxy)).prodMk_nhds hconv_mu)
  have htGy : Tendsto (fun j ↦ (fderiv ℝ (P.upperIneq (tr.x (ψ j)))
      (tr.y (ψ j + 1))).adjoint (tr.lam (ψ j + 1))) atTop
      (𝓝 ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamBar)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
        ((hc_Gy.tendsto _).comp hxy)).prodMk_nhds hconv_lam)
  have htHy : Tendsto (fun j ↦ (fderiv ℝ (P.upperEq (tr.x (ψ j)))
      (tr.y (ψ j + 1))).adjoint (tr.mu (ψ j + 1))) atTop
      (𝓝 ((fderiv ℝ (P.upperEq xBar) yBar).adjoint muBar)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
        ((hc_Hy.tendsto _).comp hxy)).prodMk_nhds hconv_mu)
  have hhyper_lim : Tendsto (fun j ↦ -tr.dDir (ψ j)) atTop
      (𝓝 (∇ (fun x' ↦ P.upperObj x' yBar) xBar +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' yBar) xBar).adjoint lamBar +
        (fderiv ℝ (fun x' ↦ P.upperEq x' yBar) xBar).adjoint muBar +
        VBar.adjoint (∇ (P.upperObj xBar) yBar +
          (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamBar +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint muBar))) := by
    have hV : Tendsto (fun j ↦ (tr.V (ψ j)).adjoint (∇ (P.upperObj (tr.x (ψ j))) (tr.y (ψ j + 1)) +
        (fderiv ℝ (P.upperIneq (tr.x (ψ j))) (tr.y (ψ j + 1))).adjoint (tr.lam (ψ j + 1)) +
        (fderiv ℝ (P.upperEq (tr.x (ψ j))) (tr.y (ψ j + 1))).adjoint (tr.mu (ψ j + 1)))) atTop
        (𝓝 (VBar.adjoint (∇ (P.upperObj xBar) yBar +
          (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamBar +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint muBar))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp hconv_V).prodMk_nhds
          ((((hc_Fy.tendsto _).comp hxy).add htGy).add htHy))
    have hcomb := ((((hc_Fx.tendsto _).comp hxy).add htGx).add htHx).add hV
    exact hcomb.congr fun j ↦
      (hrun.neg_dDir_eq_of_inStationary hcfg hsmooth (EBSASequence.inK2_iff.mp (hK2 j)).1).symm
  have hd0 : Tendsto (fun j ↦ -tr.dDir (ψ j)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((hrun.tendsto_τ_zero_of_infinite_inStationary hcfg hStat).comp hψ.tendsto_atTop))
    rw [norm_neg]
    exact (EBSASequence.inStationary_iff.mp (EBSASequence.inK2_iff.mp (hK2 j)).1).2.le
  exact ⟨hGn, hHz, hkkt, hlamBar_nn, hcomp, tendsto_nhds_unique hhyper_lim hd0⟩

private lemma extract_inK2_subseq_data (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    (hBdd_mult : Bornology.IsBounded (Set.range fun k ↦ (tr.lam k, tr.mu k)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hK2 : ∀ j, tr.inK2 P (φ j))
    {xBar : Euc d} {yBar : Euc l}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hlicq : P.HasExtendedLowerLICQ xBar yBar) :
    ∃ (uBar : Euc m) (lamBar : Euc p) (muBar : Euc q) (θ : ℕ → ℕ),
      StrictMono θ ∧ P.IsLowerKKT xBar yBar uBar ∧
      Tendsto (fun j ↦ tr.s (φ (θ j) + 1)) atTop (𝓝 uBar) ∧
      Tendsto (fun j ↦ tr.lam (φ (θ j) + 1)) atTop (𝓝 lamBar) ∧
      Tendsto (fun j ↦ tr.mu (φ (θ j) + 1)) atTop (𝓝 muBar) := by
  have hK1 : ∀ j, tr.inK1 P (φ j) := fun j ↦
    (EBSASequence.inStationary_iff.mp (EBSASequence.inK2_iff.mp (hK2 j)).1).1
  have hxy_lp : Tendsto (fun j ↦ WithLp.toLp 2 (tr.x (φ j), tr.y (φ j + 1))) atTop
      (𝓝 (WithLp.toLp 2 (xBar, yBar))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous.tendsto _).comp
      (hconv_x.prodMk_nhds hconv_y)
  obtain ⟨Bs, hBs⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (P.isBounded_s_of_inK1_subseq hsmooth hcfg hrun hφ hK1 hxy_lp hlicq)
  obtain ⟨uBar, _, θ₁, hθ₁, hs_lim⟩ :=
    (isCompact_closedBall (0 : Euc m) Bs).tendsto_subseq fun j ↦ hBs ⟨j, rfl⟩
  obtain ⟨Bm, hBm⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hBdd_mult
  have hlm_lp : ∀ j, WithLp.toLp 2 (tr.lam (φ (θ₁ j) + 1), tr.mu (φ (θ₁ j) + 1)) ∈
      Metric.closedBall (0 : WithLp 2 (Euc p × Euc q)) (2 * max Bm 0) := fun j ↦ by
    have h1 := (Metric.mem_closedBall.mp (hBm ⟨φ (θ₁ j) + 1, rfl⟩)).trans (le_max_left Bm 0)
    rw [dist_zero_right] at h1
    rw [Metric.mem_closedBall, dist_zero_right]
    have hfst : ‖tr.lam (φ (θ₁ j) + 1)‖ ≤ max Bm 0 := (le_max_left _ _).trans h1
    have hsnd : ‖tr.mu (φ (θ₁ j) + 1)‖ ≤ max Bm 0 := (le_max_right _ _).trans h1
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖tr.lam (φ (θ₁ j) + 1)‖ ^ 2 + ‖tr.mu (φ (θ₁ j) + 1)‖ ^ 2 ≤ (2 * max Bm 0) ^ 2
    nlinarith [norm_nonneg (tr.lam (φ (θ₁ j) + 1)), norm_nonneg (tr.mu (φ (θ₁ j) + 1)),
      le_max_right Bm 0]
  obtain ⟨lmBar, _, θ₂, hθ₂, hlm_lim⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (Euc p × Euc q)) (2 * max Bm 0)).tendsto_subseq hlm_lp
  let θ := θ₁ ∘ θ₂
  have hkkt := P.isLowerKKT_of_inK1_subseq hsmooth hcfg hrun (hφ.comp (hθ₁.comp hθ₂))
    (fun j ↦ hK1 (θ₁ (θ₂ j))) (hconv_x.comp (hθ₁.comp hθ₂).tendsto_atTop)
    (hconv_y.comp (hθ₁.comp hθ₂).tendsto_atTop) (hs_lim.comp hθ₂.tendsto_atTop)
  exact ⟨uBar, lmBar.ofLp.1, lmBar.ofLp.2, θ, hθ₁.comp hθ₂, hkkt,
    hs_lim.comp hθ₂.tendsto_atTop,
    ((WithLp.fstL 2 ℝ (Euc p) (Euc q)).continuous.tendsto lmBar).comp hlm_lim,
    ((WithLp.sndL 2 ℝ (Euc p) (Euc q)).continuous.tendsto lmBar).comp hlm_lim⟩

/-- Repaired **Theorem 4.5(a)**: when `inStationary` holds infinitely often and
the upper-level multipliers `(tr.lam, tr.mu)` are bounded, `K_2` is infinite and every
$K_2$-accumulation point $(\bar{x}, \bar{y})$ satisfying extended lower LICQ and lower-level
strong regularity is a C-stationary point of `(SP)`. -/
theorem cStationarySP_of_inK2_subseq (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    (hStat : Set.Infinite {k | tr.inStationary P k})
    (hBdd_mult : Bornology.IsBounded (Set.range fun k ↦ (tr.lam k, tr.mu k)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hK2 : ∀ j, tr.inK2 P (φ j))
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hlicq : P.HasExtendedLowerLICQ xBar yBar)
    (hsr_all : ∀ uBar : EuclideanSpace ℝ (Fin m),
      P.IsLowerKKT xBar yBar uBar → P.HasLowerStrongRegularity xBar yBar uBar) :
    Set.Infinite {k | tr.inK2 P k} ∧
      ∃ uBar : EuclideanSpace ℝ (Fin m),
        P.IsLowerKKT xBar yBar uBar ∧ P.IsCStationarySP xBar yBar uBar := by
  have hInfK2 := hrun.infinite_inK2_of_infinite_inStationary_of_bdd_multipliers hcfg hStat hBdd_mult
  obtain ⟨uBar, lamBar, muBar, θ, hθ, hkkt, hs_lim, hlam_lim, hmu_lim⟩ :=
    P.extract_inK2_subseq_data hsmooth hcfg hrun hBdd_mult hφ hK2 hconv_x hconv_y hlicq
  let ψ := φ ∘ θ
  have hψ : StrictMono ψ := hφ.comp hθ
  have hψK1 : ∀ j, tr.inK1 P (ψ j) := fun j ↦
    (EBSASequence.inStationary_iff.mp (EBSASequence.inK2_iff.mp (hK2 (θ j))).1).1
  obtain ⟨VFull, _, θ₃, hθ₃, _, hV_mem, hV_lim⟩ := P.exists_subseq_vtilde_mem_clarkeBoundSet
    hsmooth hcfg hrun hψ hψK1 (hconv_x.comp hθ.tendsto_atTop) (hconv_y.comp hθ.tendsto_atTop)
    hs_lim hkkt (hsr_all uBar hkkt)
  let VBar := (primalProjCLM (Euc l) (Euc m)).comp VFull
  obtain ⟨hGn, hHz, hkkt', hlamBar_nn, hcomp, hstat⟩ := P.stationarySP_of_inK2_subseq_core
    hsmooth hcfg hrun hStat hInfK2 (hψ.comp hθ₃) (fun j ↦ hK2 (θ (θ₃ j))) hkkt
    ((hconv_x.comp hθ.tendsto_atTop).comp hθ₃.tendsto_atTop)
    ((hconv_y.comp hθ.tendsto_atTop).comp hθ₃.tendsto_atTop)
    (hlam_lim.comp hθ₃.tendsto_atTop) (hmu_lim.comp hθ₃.tendsto_atTop) hV_lim
  exact ⟨hInfK2, uBar, hkkt, (P.isCStationarySP_def xBar yBar uBar).mpr
    ⟨hGn, hHz, hkkt', lamBar, muBar, hlamBar_nn, hcomp, VBar, hV_mem, hstat⟩⟩

/-- Repaired **Theorem 4.5(b)**: under the additional biactive separation
condition $r_{\varphi(j)} \rho_{\varphi(j)} \le \delta_{\varphi(j)}
(g_i(x_{\varphi(j)}, y_{\varphi(j)+1}) + \rho_{\varphi(j)} (s_{\varphi(j)+1})_i)^2$ with
$\delta_{\varphi(j)} \to 0$, every $K_2$-accumulation point is a B-stationary point of `(SP)`. -/
theorem bStationarySP_of_inK2_subseq (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    (hStat : Set.Infinite {k | tr.inStationary P k})
    (hBdd_mult : Bornology.IsBounded (Set.range fun k ↦ (tr.lam k, tr.mu k)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hK2 : ∀ j, tr.inK2 P (φ j))
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hlicq : P.HasExtendedLowerLICQ xBar yBar)
    (hsr_all : ∀ uBar : EuclideanSpace ℝ (Fin m),
      P.IsLowerKKT xBar yBar uBar → P.HasLowerStrongRegularity xBar yBar uBar)
    {δ : ℕ → ℝ} (hδ_lim : Tendsto (fun j ↦ δ (φ j)) atTop (𝓝 0))
    (hsep : ∀ᶠ j : ℕ in atTop, ∀ i : Fin m,
      tr.r (φ j) * tr.ρ (φ j) ≤ δ (φ j) *
        (P.lowerIneq (tr.x (φ j)) (tr.y (φ j + 1)) i + tr.ρ (φ j) * tr.s (φ j + 1) i) ^ 2) :
    Set.Infinite {k | tr.inK2 P k} ∧
      ∃ uBar : EuclideanSpace ℝ (Fin m),
        P.IsLowerKKT xBar yBar uBar ∧ P.IsBStationarySP xBar yBar uBar := by
  have hInfK2 := hrun.infinite_inK2_of_infinite_inStationary_of_bdd_multipliers hcfg hStat hBdd_mult
  obtain ⟨uBar, lamBar, muBar, θ, hθ, hkkt, hs_lim, hlam_lim, hmu_lim⟩ :=
    P.extract_inK2_subseq_data hsmooth hcfg hrun hBdd_mult hφ hK2 hconv_x hconv_y hlicq
  let ψ := φ ∘ θ
  have hψ : StrictMono ψ := hφ.comp hθ
  have hψK1 : ∀ j, tr.inK1 P (ψ j) := fun j ↦
    (EBSASequence.inStationary_iff.mp (EBSASequence.inK2_iff.mp (hK2 (θ j))).1).1
  have hcfgD := (EBSASettings.wellFormed_def cfg).mp hcfg
  have hρBar_pos : 0 < cfg.ρBar := hcfgD.2.2.2.2.2.2.2.2.1
  have hlittleO : ∀ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ i ∈ P.biactiveSet xBar yBar uBar,
      tr.r (ψ j) ≤ c * (P.lowerIneq (tr.x (ψ j)) (tr.y (ψ j + 1)) i +
        tr.ρ (ψ j) * tr.s (ψ j + 1) i) ^ 2 := by
    intro c hc
    have hδ_div : Tendsto (fun j ↦ δ (ψ j) / cfg.ρBar) atTop (𝓝 0) := by
      dsimp only [ψ]; simpa using (hδ_lim.comp hθ.tendsto_atTop).div_const cfg.ρBar
    filter_upwards [hδ_div.eventually (Iic_mem_nhds hc), hθ.tendsto_atTop.eventually hsep]
      with j hδc hsep_j i _
    have hρj := hrun.ρ_pos hcfg (ψ j)
    have hρj_ge : cfg.ρBar ≤ tr.ρ (ψ j) := (hrun.ρ_mem_Icc hcfg (ψ j)).1
    have hmul : tr.r (ψ j) ≤ (δ (ψ j) / tr.ρ (ψ j)) * (P.lowerIneq (tr.x (ψ j))
        (tr.y (ψ j + 1)) i + tr.ρ (ψ j) * tr.s (ψ j + 1) i) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρj]; exact hsep_j i
    have hfrac : δ (ψ j) / tr.ρ (ψ j) ≤ c := by
      by_cases hδ_nn : 0 ≤ δ (ψ j)
      · exact (div_le_div_of_nonneg_left hδ_nn hρBar_pos hρj_ge).trans hδc
      · exact ((div_nonpos_of_nonpos_of_nonneg (not_le.mp hδ_nn).le hρj.le)).trans hc.le
    exact hmul.trans (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _))
  obtain ⟨VFull, _, θ₃, hθ₃, _, hV_mem, hV_lim⟩ := P.exists_subseq_vtilde_mem_bouligandBoundSet
    hsmooth hcfg hrun hψ hψK1 (hconv_x.comp hθ.tendsto_atTop) (hconv_y.comp hθ.tendsto_atTop)
    hs_lim hkkt (hsr_all uBar hkkt) hlittleO
  let VBar := (primalProjCLM (Euc l) (Euc m)).comp VFull
  obtain ⟨hGn, hHz, hkkt', hlamBar_nn, hcomp, hstat⟩ := P.stationarySP_of_inK2_subseq_core
    hsmooth hcfg hrun hStat hInfK2 (hψ.comp hθ₃) (fun j ↦ hK2 (θ (θ₃ j))) hkkt
    ((hconv_x.comp hθ.tendsto_atTop).comp hθ₃.tendsto_atTop)
    ((hconv_y.comp hθ.tendsto_atTop).comp hθ₃.tendsto_atTop)
    (hlam_lim.comp hθ₃.tendsto_atTop) (hmu_lim.comp hθ₃.tendsto_atTop) hV_lim
  exact ⟨hInfK2, uBar, hkkt, (P.isBStationarySP_def xBar yBar uBar).mpr
    ⟨hGn, hHz, hkkt', lamBar, muBar, hlamBar_nn, hcomp, VBar, hV_mem, hstat⟩⟩

private lemma lpNormLe2 {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

private lemma norm_euc_le_of_abs_le {n : ℕ} {v : Euc n} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ i : Fin n, |v i| ≤ M) : ‖v‖ ≤ Real.sqrt n * M := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (Finset.sum_le_sum fun i _ ↦ by
    simp only [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2).trans_eq
    (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

/-- Repaired **Theorem 4.6(a)**: assuming iterate boundedness and
extended lower LICQ, strong regularity, and ENNAMCQ at every `inStationary` cluster point,
the upper-level multiplier sequence `{(\lambda^k, \mu^k)}` is bounded. -/
theorem isBounded_multipliers_of_ENNAMCQ (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    {Rxy : ℝ} (hBdd : ∀ k : ℕ, ‖WithLp.toLp 2 (tr.x k, tr.y (k + 1))‖ ≤ Rxy)
    (hreg : ∀ (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)),
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, tr.inStationary P (φ j)) ∧
        Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar) ∧
        Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar)) →
      P.HasExtendedLowerLICQ xBar yBar ∧
        ∀ uBar : EuclideanSpace ℝ (Fin m), P.IsLowerKKT xBar yBar uBar →
          P.HasLowerStrongRegularity xBar yBar uBar ∧ P.HasENNAMCQ xBar yBar uBar) :
    Bornology.IsBounded (Set.range fun k ↦ (tr.lam k, tr.mu k)) := by
  classical
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hcfgD := (EBSASettings.wellFormed_def cfg).mp hcfg
  have hsm := P.hasStandingSmoothness_def.mp hsmooth
  let lmNorm (k : ℕ) : ℝ := ‖WithLp.toLp 2 (tr.lam k, tr.mu k)‖
  have hlam_mu_eq : ∀ k, ¬ tr.inStationary P k →
      tr.lam (k + 1) = tr.lam k ∧ tr.mu (k + 1) = tr.mu k := fun k hns ↦ by
    by_cases hK : tr.inK1 P k
    · have hnd : ¬ ‖tr.dDir k‖ < tr.τ k := fun hd ↦
        hns (EBSASequence.inStationary_iff.mpr ⟨hK, hd⟩)
      have ht := (hrunD.2.2.2.2 k hK).2.2.2.2.2.2.2.2.2.2.2.2 hnd
      exact ⟨ht.1, ht.2.1⟩
    · have hf := hrunD.2.2.2.1 k hK
      exact ⟨hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2⟩
  by_contra hUnbdd
  have hex : ∀ (M : ℝ) (J : ℕ), ∃ k > J, tr.inStationary P k ∧ M < lmNorm (k + 1) := fun M J ↦ by
    by_contra hnone; push Not at hnone
    let F := (Finset.range (J + 2)).fold max (0 : ℝ) lmNorm
    have hbd : ∀ k, lmNorm k ≤ max M F := fun k ↦ by
      induction k with
      | zero =>
        exact (((Finset.fold_max_le F).mp le_rfl).2 0
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
      | succ k ih =>
        by_cases hle : k + 1 ≤ J + 1
        · exact (((Finset.fold_max_le F).mp le_rfl).2 (k + 1)
            (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
        · by_cases hkS : tr.inStationary P k
          · exact (hnone k (by omega) hkS).trans (le_max_left _ _)
          · obtain ⟨hl, hm⟩ := hlam_mu_eq k hkS
            simpa only [lmNorm, hl, hm] using ih
    refine hUnbdd ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max M F, ?_⟩)
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact (max_le (WithLp.norm_fst_le _ (WithLp.toLp 2 (tr.lam k, tr.mu k)))
      (WithLp.norm_snd_le _ (WithLp.toLp 2 (tr.lam k, tr.mu k)))).trans (hbd k)
  obtain ⟨φ, hφ, hφS, hφ_gt⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n, tr.inStationary P (φ n)) ∧ (∀ n : ℕ, (n + 1 : ℝ) < lmNorm (φ n + 1)) := by
    let recSeq : ℕ → ℕ := Nat.rec (Classical.choose (hex (1 : ℝ) 0))
      fun n prev ↦ Classical.choose (hex ((n : ℝ) + 2) prev)
    refine ⟨recSeq, strictMono_nat_of_lt_succ fun n ↦
      (Classical.choose_spec (hex ((n : ℝ) + 2) (recSeq n))).1, fun n ↦ ?_, fun n ↦ ?_⟩
    · cases n with
      | zero => exact (Classical.choose_spec (hex (1 : ℝ) 0)).2.1
      | succ m => exact (Classical.choose_spec (hex ((m : ℝ) + 2) (recSeq m))).2.1
    · cases n with
      | zero => rw [Nat.cast_zero, zero_add]; exact (Classical.choose_spec (hex (1 : ℝ) 0)).2.2
      | succ m =>
        have hm := (Classical.choose_spec (hex ((m : ℝ) + 2) (recSeq m))).2.2
        push_cast; linarith
  have hStat : Set.Infinite {k | tr.inStationary P k} :=
    (Set.infinite_range_of_injective hφ.injective).mono (by rintro _ ⟨n, rfl⟩; exact hφS n)
  have hc_top : Tendsto tr.c atTop atTop := by
    by_contra hc_nt
    rw [tendsto_atTop_atTop] at hc_nt; push Not at hc_nt
    obtain ⟨b, hb⟩ := hc_nt
    have hc_le : ∀ k, tr.c k ≤ b := fun k ↦
      let ⟨a, hka, hab⟩ := hb k; (hrun.c_monotone hcfg hka).trans hab.le
    have hb_pos : 0 ≤ b := (hrun.c_pos hcfg 0).le.trans (hc_le 0)
    have hRxy : 0 ≤ Rxy := (norm_nonneg _).trans (hBdd 0)
    obtain ⟨zG, _, hzG⟩ :=
      (isCompact_closedBall (0 : WithLp 2 (Euc d × Euc l)) Rxy).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self hRxy⟩ hsm.2.1.continuous.norm.continuousOn
    obtain ⟨zH, _, hzH⟩ :=
      (isCompact_closedBall (0 : WithLp 2 (Euc d × Euc l)) Rxy).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self hRxy⟩ hsm.2.2.1.continuous.norm.continuousOn
    set M_G := ‖P.upperIneq zG.ofLp.1 zG.ofLp.2‖
    set M_H := ‖P.upperEq zH.ofLp.1 zH.ofLp.2‖
    have hmem : ∀ k, WithLp.toLp 2 (tr.x k, tr.y (k + 1)) ∈
        Metric.closedBall (0 : WithLp 2 (Euc d × Euc l)) Rxy := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hBdd k
    have hMG : ∀ k, ‖P.upperIneq (tr.x k) (tr.y (k + 1))‖ ≤ M_G := fun k ↦
      hzG (a := WithLp.toLp 2 (tr.x k, tr.y (k + 1))) (hmem k)
    have hMH : ∀ k, ‖P.upperEq (tr.x k) (tr.y (k + 1))‖ ≤ M_H := fun k ↦
      hzH (a := WithLp.toLp 2 (tr.x k, tr.y (k + 1))) (hmem k)
    have hlamM : 0 ≤ cfg.lamMax + b * M_G :=
      add_nonneg hcfgD.2.2.2.2.2.2.2.2.2.2.1.le (mul_nonneg hb_pos (norm_nonneg _))
    have hmuM : 0 ≤ max |cfg.muMin| |cfg.muMax| + b * M_H :=
      add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (mul_nonneg hb_pos (norm_nonneg _))
    let Blm := Real.sqrt p * (cfg.lamMax + b * M_G) + Real.sqrt q *
      (max |cfg.muMin| |cfg.muMax| + b * M_H)
    have hlm_bd : ∀ n, lmNorm (φ n + 1) ≤ Blm := fun n ↦ by
      have hS := EBSASequence.inStationary_iff.mp (hφS n)
      have hst := (hrunD.2.2.2.2 (φ n) hS.1).2.2.2.2.2.2.2.2.2.2.2.1 hS.2
      have hlam_n : ‖tr.lam (φ n + 1)‖ ≤ Real.sqrt p * (cfg.lamMax + b * M_G) :=
        norm_euc_le_of_abs_le hlamM fun i ↦ by
          rw [hst.1 i]
          have hbar : tr.lamBar cfg (φ n) i ≤ cfg.lamMax := by
            rw [EBSASequence.lamBar_apply]
            exact max_le (min_le_right _ _) hcfgD.2.2.2.2.2.2.2.2.2.2.1.le
          have hGi : |P.upperIneq (tr.x (φ n)) (tr.y (φ n + 1)) i| ≤ M_G := by
            rw [← Real.norm_eq_abs]
            exact (PiLp.norm_apply_le (P.upperIneq (tr.x (φ n)) (tr.y (φ n + 1))) i).trans
              (hMG (φ n))
          have hmul : tr.c (φ n) * |P.upperIneq (tr.x (φ n)) (tr.y (φ n + 1)) i| ≤ b * M_G :=
            mul_le_mul (hc_le (φ n)) hGi (abs_nonneg _) hb_pos
          rw [abs_of_nonneg (le_max_left _ _)]
          refine max_le hlamM ?_
          have hprod_le : tr.c (φ n) * P.upperIneq (tr.x (φ n)) (tr.y (φ n + 1)) i ≤ b * M_G :=
            (mul_le_mul_of_nonneg_left (le_abs_self _) (hrun.c_pos hcfg (φ n)).le).trans hmul
          linarith only [hbar, hprod_le]
      have hmu_n : ‖tr.mu (φ n + 1)‖ ≤ Real.sqrt q * (max |cfg.muMin| |cfg.muMax| + b * M_H) :=
        norm_euc_le_of_abs_le hmuM fun j ↦ by
          rw [hst.2.1 j]
          have hbar : |tr.muBar cfg (φ n) j| ≤ max |cfg.muMin| |cfg.muMax| := by
            rw [EBSASequence.muBar_apply, ← projMu_apply]
            exact abs_projMu_le (hcfgD.2.2.2.2.2.2.2.2.2.2.2.1.trans
              hcfgD.2.2.2.2.2.2.2.2.2.2.2.2).le _ j
          have hHj : |P.upperEq (tr.x (φ n)) (tr.y (φ n + 1)) j| ≤ M_H := by
            rw [← Real.norm_eq_abs]
            exact (PiLp.norm_apply_le (P.upperEq (tr.x (φ n)) (tr.y (φ n + 1))) j).trans
              (hMH (φ n))
          have hmul : tr.c (φ n) * |P.upperEq (tr.x (φ n)) (tr.y (φ n + 1)) j| ≤ b * M_H :=
            mul_le_mul (hc_le (φ n)) hHj (abs_nonneg _) hb_pos
          calc |tr.muBar cfg (φ n) j + tr.c (φ n) * P.upperEq (tr.x (φ n)) (tr.y (φ n + 1)) j|
              ≤ |tr.muBar cfg (φ n) j| + |tr.c (φ n) * P.upperEq (tr.x (φ n)) (tr.y (φ n + 1)) j| :=
                abs_add_le _ _
            _ = |tr.muBar cfg (φ n) j| +
                tr.c (φ n) * |P.upperEq (tr.x (φ n)) (tr.y (φ n + 1)) j| := by
                rw [abs_mul, abs_of_pos (hrun.c_pos hcfg (φ n))]
            _ ≤ max |cfg.muMin| |cfg.muMax| + b * M_H := add_le_add hbar hmul
      exact (lpNormLe2 _ _).trans (add_le_add hlam_n hmu_n)
    obtain ⟨n, hn⟩ := exists_nat_gt Blm
    linarith [hφ_gt n, hlm_bd n]
  obtain ⟨xyBar, _, θ₁, hθ₁, hxy_lim⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (Euc d × Euc l)) Rxy).tendsto_subseq
      fun n ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hBdd (φ n)
  let xBar := xyBar.ofLp.1; let yBar := xyBar.ofLp.2
  have hx_lim : Tendsto (fun j ↦ tr.x (φ (θ₁ j))) atTop (𝓝 xBar) :=
    ((WithLp.fstL 2 ℝ (Euc d) (Euc l)).continuous.tendsto xyBar).comp hxy_lim
  have hy_lim : Tendsto (fun j ↦ tr.y (φ (θ₁ j) + 1)) atTop (𝓝 yBar) :=
    ((WithLp.sndL 2 ℝ (Euc d) (Euc l)).continuous.tendsto xyBar).comp hxy_lim
  have hxy_lim' : Tendsto (fun j ↦ WithLp.toLp 2 (tr.x (φ (θ₁ j)), tr.y (φ (θ₁ j) + 1))) atTop
      (𝓝 (WithLp.toLp 2 (xBar, yBar))) := by
    rw [show WithLp.toLp 2 (xBar, yBar) = xyBar from WithLp.toLp_ofLp 2 xyBar]; exact hxy_lim
  have hreg_pt := hreg xBar yBar ⟨φ ∘ θ₁, hφ.comp hθ₁, fun j ↦ hφS (θ₁ j), hx_lim, hy_lim⟩
  have hθ₁K1 : ∀ j, tr.inK1 P (φ (θ₁ j)) := fun j ↦
    (EBSASequence.inStationary_iff.mp (hφS (θ₁ j))).1
  obtain ⟨Bs, hBs⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (P.isBounded_s_of_inK1_subseq hsmooth hcfg hrun (hφ.comp hθ₁) hθ₁K1 hxy_lim' hreg_pt.1)
  obtain ⟨uBar, _, θ₂, hθ₂, hs_lim⟩ :=
    (isCompact_closedBall (0 : Euc m) Bs).tendsto_subseq fun j ↦ hBs ⟨j, rfl⟩
  let ψ₀ := φ ∘ θ₁ ∘ θ₂
  have hψ₀ : StrictMono ψ₀ := hφ.comp (hθ₁.comp hθ₂)
  have hψ₀K1 : ∀ j, tr.inK1 P (ψ₀ j) := fun j ↦ hθ₁K1 (θ₂ j)
  have hkkt := P.isLowerKKT_of_inK1_subseq hsmooth hcfg hrun hψ₀ hψ₀K1
    (hx_lim.comp hθ₂.tendsto_atTop) (hy_lim.comp hθ₂.tendsto_atTop) hs_lim
  obtain ⟨hsr, henn⟩ := hreg_pt.2 uBar hkkt
  obtain ⟨VFull, _, θ₃, hθ₃, _, hV_mem, hV_lim⟩ := P.exists_subseq_vtilde_mem_clarkeBoundSet
    hsmooth hcfg hrun hψ₀ hψ₀K1 (hx_lim.comp hθ₂.tendsto_atTop) (hy_lim.comp hθ₂.tendsto_atTop)
    hs_lim hkkt hsr
  let VBar := (primalProjCLM (Euc l) (Euc m)).comp VFull
  let ψ₁ := ψ₀ ∘ θ₃
  let normVec (k : ℕ) : WithLp 2 (Euc p × Euc q) :=
    (lmNorm k)⁻¹ • WithLp.toLp 2 (tr.lam k, tr.mu k)
  have hnorm_pos₁ : ∀ j, 0 < lmNorm (ψ₁ j + 1) := fun j ↦
    lt_trans (by positivity) (hφ_gt (θ₁ (θ₂ (θ₃ j))))
  have hunit₁ : ∀ j, ‖normVec (ψ₁ j + 1)‖ = 1 := fun j ↦ by
    dsimp [normVec, lmNorm]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm_pos₁ j)),
      inv_mul_cancel₀ (hnorm_pos₁ j).ne']
  obtain ⟨lmStar, _, θ₄, hθ₄, hlm_star⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (Euc p × Euc q)) 1).tendsto_subseq
      fun j ↦ by rw [Metric.mem_closedBall, dist_zero_right, hunit₁ j]
  let ψ := ψ₁ ∘ θ₄
  have hψ : StrictMono ψ := (hψ₀.comp hθ₃).comp hθ₄
  let lamStar := lmStar.ofLp.1; let muStar := lmStar.ofLp.2
  have hnorm_star : ‖lmStar‖ = 1 := tendsto_nhds_unique (hlm_star.norm)
    (tendsto_const_nhds.congr fun j ↦ (hunit₁ (θ₄ j)).symm)
  have hlm_top : Tendsto (fun j ↦ lmNorm (ψ j + 1)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (hφ_gt (θ₁ (θ₂ (θ₃ (θ₄ j))))).le)
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (hθ₁.comp (hθ₂.comp (hθ₃.comp hθ₄))).tendsto_atTop).atTop_add tendsto_const_nhds)
  have hinv0 : Tendsto (fun j ↦ (lmNorm (ψ j + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlm_top
  have hlam_star_lim : Tendsto (fun j ↦ (lmNorm (ψ j + 1))⁻¹ • tr.lam (ψ j + 1)) atTop
      (𝓝 lamStar) :=
    ((WithLp.fstL 2 ℝ (Euc p) (Euc q)).continuous.tendsto lmStar).comp hlm_star
  have hmu_star_lim : Tendsto (fun j ↦ (lmNorm (ψ j + 1))⁻¹ • tr.mu (ψ j + 1)) atTop
      (𝓝 muStar) :=
    ((WithLp.sndL 2 ℝ (Euc p) (Euc q)).continuous.tendsto lmStar).comp hlm_star
  have hlamStar_nn : ∀ i : Fin p, 0 ≤ lamStar i := fun i ↦ by
    refine ge_of_tendsto (((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.tendsto
      lamStar).comp hlam_star_lim) (Eventually.of_forall fun j ↦ ?_)
    have hSj := EBSASequence.inStationary_iff.mp (hφS (θ₁ (θ₂ (θ₃ (θ₄ j)))))
    have hlam_j := ((hrunD.2.2.2.2 (ψ j) hSj.1).2.2.2.2.2.2.2.2.2.2.2.1 hSj.2).1 i
    change 0 ≤ ((lmNorm (ψ j + 1))⁻¹ • tr.lam (ψ j + 1)) i
    rw [PiLp.smul_apply, smul_eq_mul, hlam_j]
    exact mul_nonneg (inv_nonneg.mpr (hnorm_pos₁ (θ₄ j)).le) (le_max_left _ _)
  rcases P.contSliceDerivs hsmooth with ⟨hc_Fx, hc_Fy, hc_Gx, hc_Gy, hc_Hx, hc_Hy⟩
  have hx_ψ : Tendsto (fun j ↦ tr.x (ψ j)) atTop (𝓝 xBar) :=
    ((hx_lim.comp hθ₂.tendsto_atTop).comp hθ₃.tendsto_atTop).comp hθ₄.tendsto_atTop
  have hy_ψ : Tendsto (fun j ↦ tr.y (ψ j + 1)) atTop (𝓝 yBar) :=
    ((hy_lim.comp hθ₂.tendsto_atTop).comp hθ₃.tendsto_atTop).comp hθ₄.tendsto_atTop
  have hxy_ψ := hx_ψ.prodMk_nhds hy_ψ
  have hV_ψ : Tendsto (fun j ↦ tr.V (ψ j)) atTop (𝓝 VBar) := hV_lim.comp hθ₄.tendsto_atTop
  have htGx : Tendsto (fun j ↦ (fderiv ℝ (fun x' ↦ P.upperIneq x' (tr.y (ψ j + 1)))
      (tr.x (ψ j))).adjoint ((lmNorm (ψ j + 1))⁻¹ • tr.lam (ψ j + 1))) atTop
      (𝓝 ((fderiv ℝ (fun x' ↦ P.upperIneq x' yBar) xBar).adjoint lamStar)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
        ((hc_Gx.tendsto _).comp hxy_ψ)).prodMk_nhds hlam_star_lim)
  have htHx : Tendsto (fun j ↦ (fderiv ℝ (fun x' ↦ P.upperEq x' (tr.y (ψ j + 1)))
      (tr.x (ψ j))).adjoint ((lmNorm (ψ j + 1))⁻¹ • tr.mu (ψ j + 1))) atTop
      (𝓝 ((fderiv ℝ (fun x' ↦ P.upperEq x' yBar) xBar).adjoint muStar)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
        ((hc_Hx.tendsto _).comp hxy_ψ)).prodMk_nhds hmu_star_lim)
  have htGy : Tendsto (fun j ↦ (fderiv ℝ (P.upperIneq (tr.x (ψ j)))
      (tr.y (ψ j + 1))).adjoint ((lmNorm (ψ j + 1))⁻¹ • tr.lam (ψ j + 1))) atTop
      (𝓝 ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamStar)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
        ((hc_Gy.tendsto _).comp hxy_ψ)).prodMk_nhds hlam_star_lim)
  have htHy : Tendsto (fun j ↦ (fderiv ℝ (P.upperEq (tr.x (ψ j)))
      (tr.y (ψ j + 1))).adjoint ((lmNorm (ψ j + 1))⁻¹ • tr.mu (ψ j + 1))) atTop
      (𝓝 ((fderiv ℝ (P.upperEq xBar) yBar).adjoint muStar)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
        ((hc_Hy.tendsto _).comp hxy_ψ)).prodMk_nhds hmu_star_lim)
  have htFx0 : Tendsto (fun j ↦ (lmNorm (ψ j + 1))⁻¹ •
      ∇ (fun x' ↦ P.upperObj x' (tr.y (ψ j + 1))) (tr.x (ψ j))) atTop (𝓝 0) := by
    simpa using hinv0.smul ((hc_Fx.tendsto _).comp hxy_ψ)
  have htFy0 : Tendsto (fun j ↦ (lmNorm (ψ j + 1))⁻¹ •
      ∇ (P.upperObj (tr.x (ψ j))) (tr.y (ψ j + 1))) atTop (𝓝 0) := by
    simpa using hinv0.smul ((hc_Fy.tendsto _).comp hxy_ψ)
  have hd0 : Tendsto (fun j ↦ (lmNorm (ψ j + 1))⁻¹ • (-tr.dDir (ψ j))) atTop (𝓝 0) := by
    have hd_lim : Tendsto (fun j ↦ -tr.dDir (ψ j)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) ((hrun.tendsto_τ_zero_of_infinite_inStationary hcfg hStat).comp
          hψ.tendsto_atTop))
      rw [norm_neg]; exact (EBSASequence.inStationary_iff.mp (hφS (θ₁ (θ₂ (θ₃ (θ₄ j)))))).2.le
    simpa using hinv0.smul hd_lim
  have henn_lim : Tendsto (fun j ↦ (lmNorm (ψ j + 1))⁻¹ • (-tr.dDir (ψ j))) atTop
      (𝓝 ((fderiv ℝ (fun x' ↦ P.upperIneq x' yBar) xBar).adjoint lamStar +
        (fderiv ℝ (fun x' ↦ P.upperEq x' yBar) xBar).adjoint muStar +
        VBar.adjoint ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamStar +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint muStar))) := by
    have hV : Tendsto (fun j ↦ (tr.V (ψ j)).adjoint ((lmNorm (ψ j + 1))⁻¹ •
        ∇ (P.upperObj (tr.x (ψ j))) (tr.y (ψ j + 1)) +
        (fderiv ℝ (P.upperIneq (tr.x (ψ j))) (tr.y (ψ j + 1))).adjoint
          ((lmNorm (ψ j + 1))⁻¹ • tr.lam (ψ j + 1)) +
        (fderiv ℝ (P.upperEq (tr.x (ψ j))) (tr.y (ψ j + 1))).adjoint
          ((lmNorm (ψ j + 1))⁻¹ • tr.mu (ψ j + 1)))) atTop
        (𝓝 (VBar.adjoint ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamStar +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint muStar))) := by
      have h := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((ContinuousLinearMap.adjoint.continuous.tendsto _).comp hV_ψ).prodMk_nhds
          ((htFy0.add htGy).add htHy))
      rwa [zero_add] at h
    have hcomb : Tendsto (fun j ↦ (lmNorm (ψ j + 1))⁻¹ •
        ∇ (fun x' ↦ P.upperObj x' (tr.y (ψ j + 1))) (tr.x (ψ j)) +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' (tr.y (ψ j + 1))) (tr.x (ψ j))).adjoint
          ((lmNorm (ψ j + 1))⁻¹ • tr.lam (ψ j + 1)) +
        (fderiv ℝ (fun x' ↦ P.upperEq x' (tr.y (ψ j + 1))) (tr.x (ψ j))).adjoint
          ((lmNorm (ψ j + 1))⁻¹ • tr.mu (ψ j + 1)) +
        (tr.V (ψ j)).adjoint ((lmNorm (ψ j + 1))⁻¹ •
          ∇ (P.upperObj (tr.x (ψ j))) (tr.y (ψ j + 1)) +
          (fderiv ℝ (P.upperIneq (tr.x (ψ j))) (tr.y (ψ j + 1))).adjoint
            ((lmNorm (ψ j + 1))⁻¹ • tr.lam (ψ j + 1)) +
          (fderiv ℝ (P.upperEq (tr.x (ψ j))) (tr.y (ψ j + 1))).adjoint
            ((lmNorm (ψ j + 1))⁻¹ • tr.mu (ψ j + 1)))) atTop
        (𝓝 ((fderiv ℝ (fun x' ↦ P.upperIneq x' yBar) xBar).adjoint lamStar +
          (fderiv ℝ (fun x' ↦ P.upperEq x' yBar) xBar).adjoint muStar +
          VBar.adjoint ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamStar +
            (fderiv ℝ (P.upperEq xBar) yBar).adjoint muStar))) := by
      have h := (((htFx0.add htGx).add htHx).add hV)
      rwa [zero_add] at h
    refine hcomb.congr fun j ↦ ?_
    have hSj : tr.inStationary P (ψ j) := hφS (θ₁ (θ₂ (θ₃ (θ₄ j))))
    have heq := hrun.neg_dDir_eq_of_inStationary hcfg hsmooth hSj
    rw [heq]
    simp only [smul_add, map_add, map_smul]
  have henn_eq : (fderiv ℝ (fun x' ↦ P.upperIneq x' yBar) xBar).adjoint lamStar +
      (fderiv ℝ (fun x' ↦ P.upperEq x' yBar) xBar).adjoint muStar +
      VBar.adjoint ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lamStar +
        (fderiv ℝ (P.upperEq xBar) yBar).adjoint muStar) = 0 :=
    tendsto_nhds_unique henn_lim hd0
  have hG_cont : Continuous (fun xy : Euc d × Euc l ↦ P.upperIneq xy.1 xy.2) :=
    hsm.2.1.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous
  have hH_cont : Continuous (fun xy : Euc d × Euc l ↦ P.upperEq xy.1 xy.2) :=
    hsm.2.2.1.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous
  have hineq_nn : ∀ i : Fin p, 0 ≤ lamStar i * P.upperIneq xBar yBar i := fun i ↦ by
    by_cases hGi : P.upperIneq xBar yBar i < 0
    · have hGi_lim : Tendsto (fun j ↦ P.upperIneq (tr.x (ψ j)) (tr.y (ψ j + 1)) i) atTop
          (𝓝 (P.upperIneq xBar yBar i)) :=
        (((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.comp hG_cont).tendsto
          (xBar, yBar)).comp hxy_ψ
      have hevG : ∀ᶠ j in atTop, P.upperIneq (tr.x (ψ j)) (tr.y (ψ j + 1)) i ≤
          P.upperIneq xBar yBar i / 2 := hGi_lim.eventually (Iic_mem_nhds (by linarith))
      have hevC : ∀ᶠ j in atTop, -2 * cfg.lamMax / P.upperIneq xBar yBar i ≤ tr.c (ψ j) :=
        (hc_top.comp hψ.tendsto_atTop).eventually (Filter.Ici_mem_atTop _)
      have hev0 : ∀ᶠ j in atTop, (lmNorm (ψ j + 1))⁻¹ * tr.lam (ψ j + 1) i = 0 := by
        filter_upwards [hevG, hevC] with j hjG hjC
        have hSj := EBSASequence.inStationary_iff.mp (hφS (θ₁ (θ₂ (θ₃ (θ₄ j)))))
        have hlj := ((hrunD.2.2.2.2 (ψ j) hSj.1).2.2.2.2.2.2.2.2.2.2.2.1 hSj.2).1 i
        have hbar : tr.lamBar cfg (ψ j) i ≤ cfg.lamMax := by
          rw [EBSASequence.lamBar_apply]
          exact max_le (min_le_right _ _) hcfgD.2.2.2.2.2.2.2.2.2.2.1.le
        have hcpos := (hrun.c_pos hcfg (ψ j)).le
        have hneg : tr.lamBar cfg (ψ j) i +
            tr.c (ψ j) * P.upperIneq (tr.x (ψ j)) (tr.y (ψ j + 1)) i ≤ 0 := by
          have h1 : tr.c (ψ j) * P.upperIneq (tr.x (ψ j)) (tr.y (ψ j + 1)) i ≤
              tr.c (ψ j) * (P.upperIneq xBar yBar i / 2) := mul_le_mul_of_nonneg_left hjG hcpos
          have h2 : tr.c (ψ j) * (P.upperIneq xBar yBar i / 2) ≤ -cfg.lamMax := by
            have hd := mul_le_mul_of_nonpos_right hjC (show P.upperIneq xBar yBar i / 2 ≤ 0 by
              linarith)
            have hinv : (-2 * cfg.lamMax / P.upperIneq xBar yBar i) *
                (P.upperIneq xBar yBar i / 2) = -cfg.lamMax := by field_simp [hGi.ne]
            linarith
          linarith only [hbar, h1, h2]
        rw [hlj, max_eq_left hneg, mul_zero]
      have hlam_i0 : lamStar i = 0 := tendsto_nhds_unique
        (((EuclideanSpace.proj i : Euc p →L[ℝ] ℝ).continuous.tendsto lamStar).comp hlam_star_lim)
        (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
      simp [hlam_i0]
    · exact mul_nonneg (hlamStar_nn i) (not_lt.mp hGi)
  have heq_nn : ∀ j : Fin q, 0 ≤ muStar j * P.upperEq xBar yBar j := fun j ↦ by
    have hHj_lim : Tendsto (fun n ↦ P.upperEq (tr.x (ψ n)) (tr.y (ψ n + 1)) j) atTop
        (𝓝 (P.upperEq xBar yBar j)) :=
      (((EuclideanSpace.proj j : Euc q →L[ℝ] ℝ).continuous.comp hH_cont).tendsto
        (xBar, yBar)).comp hxy_ψ
    have hmu_j_lim : Tendsto (fun n ↦ (lmNorm (ψ n + 1))⁻¹ * tr.mu (ψ n + 1) j) atTop
        (𝓝 (muStar j)) :=
      ((EuclideanSpace.proj j : Euc q →L[ℝ] ℝ).continuous.tendsto muStar).comp hmu_star_lim
    have hbar0 : Tendsto (fun n ↦ (lmNorm (ψ n + 1))⁻¹ * tr.muBar cfg (ψ n) j *
        P.upperEq (tr.x (ψ n)) (tr.y (ψ n + 1)) j) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (lmNorm (ψ n + 1))⁻¹ * tr.muBar cfg (ψ n) j) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (by simpa using hinv0.abs.mul_const (max |cfg.muMin| |cfg.muMax|)))
        have hb : |tr.muBar cfg (ψ n) j| ≤ max |cfg.muMin| |cfg.muMax| := by
          rw [EBSASequence.muBar_apply, ← projMu_apply]
          exact abs_projMu_le (hcfgD.2.2.2.2.2.2.2.2.2.2.2.1.trans
            hcfgD.2.2.2.2.2.2.2.2.2.2.2.2).le _ j
        rw [Real.norm_eq_abs, abs_mul, abs_inv]
        exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (abs_nonneg _))
      simpa using h1.mul hHj_lim
    have hlim : Tendsto (fun n ↦ (lmNorm (ψ n + 1))⁻¹ * tr.mu (ψ n + 1) j *
        P.upperEq (tr.x (ψ n)) (tr.y (ψ n + 1)) j -
        (lmNorm (ψ n + 1))⁻¹ * tr.muBar cfg (ψ n) j *
        P.upperEq (tr.x (ψ n)) (tr.y (ψ n + 1)) j)
        atTop (𝓝 (muStar j * P.upperEq xBar yBar j)) := by
      simpa using (hmu_j_lim.mul hHj_lim).sub hbar0
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hSn := EBSASequence.inStationary_iff.mp (hφS (θ₁ (θ₂ (θ₃ (θ₄ n)))))
    have hmj := ((hrunD.2.2.2.2 (ψ n) hSn.1).2.2.2.2.2.2.2.2.2.2.2.1 hSn.2).2.1 j
    have hdiff : (lmNorm (ψ n + 1))⁻¹ * tr.mu (ψ n + 1) j *
        P.upperEq (tr.x (ψ n)) (tr.y (ψ n + 1)) j -
        (lmNorm (ψ n + 1))⁻¹ * tr.muBar cfg (ψ n) j *
        P.upperEq (tr.x (ψ n)) (tr.y (ψ n + 1)) j =
        (lmNorm (ψ n + 1))⁻¹ * tr.c (ψ n) * (P.upperEq (tr.x (ψ n)) (tr.y (ψ n + 1)) j) ^ 2 := by
      rw [hmj]; ring
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hnorm_pos₁ (θ₄ n)).le)
      (hrun.c_pos hcfg (ψ n)).le) (sq_nonneg _)
  have hsum_nn : 0 ≤ (∑ i : Fin p, lamStar i * P.upperIneq xBar yBar i) +
      (∑ j : Fin q, muStar j * P.upperEq xBar yBar j) :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hineq_nn i) (Finset.sum_nonneg fun j _ ↦ heq_nn j)
  obtain ⟨hlz, hmz⟩ := (P.hasENNAMCQ_def xBar yBar uBar).mp henn lamStar muStar hlamStar_nn
    ⟨VBar, hV_mem, henn_eq⟩ hsum_nn
  have hzero : lmStar = 0 := lpInj2 hlz hmz
  rw [hzero, norm_zero] at hnorm_star
  linarith

/-- Repaired **Theorem 4.6(b)**: combining ENNAMCQ multiplier boundedness
with Theorem 4.5(a) (`cStationarySP_of_inK2_subseq`) shows `K_2` is infinite whenever
`inStationary` holds infinitely often, and every $K_2$-accumulation point is a C-stationary
point of `(SP)`. -/
theorem isBounded_multipliers_and_cStationarySP_of_ENNAMCQ (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    (hStat : Set.Infinite {k | tr.inStationary P k})
    {Rxy : ℝ} (hBdd : ∀ k : ℕ, ‖WithLp.toLp 2 (tr.x k, tr.y (k + 1))‖ ≤ Rxy)
    (hreg : ∀ (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)),
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, tr.inStationary P (φ j)) ∧
        Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar) ∧
        Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar)) →
      P.HasExtendedLowerLICQ xBar yBar ∧
        ∀ uBar : EuclideanSpace ℝ (Fin m), P.IsLowerKKT xBar yBar uBar →
          P.HasLowerStrongRegularity xBar yBar uBar ∧ P.HasENNAMCQ xBar yBar uBar) :
    Bornology.IsBounded (Set.range fun k ↦ (tr.lam k, tr.mu k)) ∧
      Set.Infinite {k | tr.inK2 P k} ∧
      ∀ {φ : ℕ → ℕ} {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)},
        StrictMono φ → (∀ j, tr.inK2 P (φ j)) →
        Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar) →
        Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar) →
        ∃ uBar : EuclideanSpace ℝ (Fin m),
          P.IsLowerKKT xBar yBar uBar ∧ P.IsCStationarySP xBar yBar uBar := by
  have hBdd_mult := P.isBounded_multipliers_of_ENNAMCQ hsmooth hcfg hrun hBdd hreg
  have hInfK2 := hrun.infinite_inK2_of_infinite_inStationary_of_bdd_multipliers hcfg hStat hBdd_mult
  refine ⟨hBdd_mult, hInfK2, fun {φ xBar yBar} hφ hK2 hx hy ↦ ?_⟩
  have hreg_pt := hreg xBar yBar
    ⟨φ, hφ, fun j ↦ (EBSASequence.inK2_iff.mp (hK2 j)).1, hx, hy⟩
  exact (P.cStationarySP_of_inK2_subseq hsmooth hcfg hrun hStat hBdd_mult hφ hK2 hx hy hreg_pt.1
    fun uBar hkkt ↦ (hreg_pt.2 uBar hkkt).1).2

end BilevelProblem

end Papers.arxiv_2408_09661
