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
public import Papers.arxiv_2403_03784.Defs
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

import PaperLib.Analysis.PDE.NormalizedPLaplace.Sigma2IBP
import Mathlib.Analysis.InnerProductSpace.Dual
import Papers.arxiv_2403_03784.Approximation
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Sobolev Gluing, Second-Order Bridges, and Uniform Convergence Helpers

Supporting Sobolev gluing, weak-Jacobian restriction, $W^{1,2}$ integration by parts, Hilbert
reflexivity, and uniform convergence lemmas for Section 2 and Section 4 of Wang–Zhou
(`arXiv:2403.03784v1`):

* `memW1pLoc_of_locally`: local-to-global gluing of $W^{1,q}_{\mathrm{loc}}(U)$ for finite
  exponents $1 \le q < \infty$ over arbitrary open sets $U \subseteq \mathbb{R}^n$.
* `weakJacobianMatrix_ae_eq_of_subset` and `ae_restrict_of_forall_open_ball_ae`: restriction
  compatibility and Lindelöf ball-to-domain lifting.
* `memScalarW2pLoc_of_contDiffOn_and_memW1pLoc`: upgrades $u \in C^1(U)$ with
  $\nabla u \in W^{1,q}_{\mathrm{loc}}(U)$ to $u \in W^{2,q}_{\mathrm{loc}}(U)$ and
  $D^2 u \in L^q_{\mathrm{loc}}(U)$.
* `setIntegral_sigma2Matrix_powerGradient_w1p_mul_eq`: global $W^{1,2}(U)$ integration-by-parts
  identity for $\sigma_2(D[\|\nabla v\|^\beta \nabla v])$.
* `surjective_inclusionInDoubleDual_of_hilbert`, `toMatVec`, `ofMatVec`, and
  `uniform_powerGradient_conv_on_closedBall`: Hilbert reflexivity and uniform convergence of
  regularized power-weighted gradients and source terms on concentric balls.

## Main declarations

* `Papers.arxiv_2403_03784.memW1pLoc_of_locally`.
* `Papers.arxiv_2403_03784.weakJacobianMatrix_ae_eq_of_subset`.
* `Papers.arxiv_2403_03784.ae_restrict_of_forall_open_ball_ae`.
* `Papers.arxiv_2403_03784.memScalarW2pLoc_of_contDiffOn_and_memW1pLoc`.
* `Papers.arxiv_2403_03784.setIntegral_sigma2Matrix_powerGradient_w1p_mul_eq`.
* `Papers.arxiv_2403_03784.uniform_powerGradient_conv_on_closedBall`.

## Source correspondence

* Lemma 2.4 (`\label{id2.4-1}`, `main.tex` L833–916) and Section 4 (`\label{vepsupper}`,
  `\label{conf}`, `main.tex` L1626–1685) of `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric NormalizedPLaplace PaperLib
  PaperLib.Curvilinear PaperLib.NormalizedPLaplace Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace

noncomputable section

section GluingAndRestriction

private lemma setLIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) (t : ι → Set α) (g : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ S, t i, g x ∂μ ≤ ∑ i ∈ S, ∫⁻ x in t i, g x ∂μ := by
  classical
  refine Finset.induction_on S (by simp) fun a s ha ih ↦ ?_
  rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
  exact (lintegral_mono' (Measure.restrict_union_le _ _) le_rfl).trans
    (by rw [lintegral_add_measure]; gcongr)

/-- Local-to-global gluing of `MemW1pLoc volume ⟨U, hU⟩ q F` for finite exponents
$1 \le q < \infty$ across any (possibly empty or disconnected) open set
$U \subseteq \mathbb{R}^n$. -/
theorem memW1pLoc_of_locally {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hloc : ∀ x ∈ U, ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (hWo : IsOpen W),
      x ∈ W ∧ W ⊆ U ∧ MemW1pLoc volume ⟨W, hWo⟩ q F) :
    MemW1pLoc volume ⟨U, hU⟩ q F := by
  classical
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hweak_all : ∀ i : Fin n,
      ∃ D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        HasWeakFDerivOn volume ⟨U, hU⟩ (fun y ↦ F y i) D := fun i ↦ by
    refine exists_hasWeakFDerivOn_iff_locally.mpr fun x hx ↦ ?_
    obtain ⟨W, hWo, hxW, _, hFW⟩ := hloc x hx
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hWo x hxW
    let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x (r / 2), isOpen_ball⟩
    have hBc : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin n)))) :=
      (isBounded_ball : Bornology.IsBounded (ball x (r / 2))).isCompact_closure
    have hBW : closure (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ W :=
      closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hr)).trans hrW)
    obtain ⟨w_vec, hw_vec⟩ := (memW1pLoc_iff_forall_w1pVec.mp hFW) B hBc hBW
    let w : W1p volume B q := w_vec i
    have hw : W1p.value w =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))]
        fun y ↦ F y i := by
      filter_upwards [W1pVec.value_apply_ae w_vec, hw_vec] with y hy1 hy2
      exact (hy1 i).symm.trans (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hy2)
    exact ⟨B, mem_ball_self (half_pos hr), _, (W1p.hasWeakFDerivOn w).congr_ae hw⟩
  choose D_glob hD_glob using hweak_all
  rw [memW1pLoc_iff_forall_w1pVec]
  intro V hVc hVU
  have hcoord : ∀ i : Fin n, ∃ w : W1p volume V q,
      W1p.value w =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] fun y ↦ F y i := by
    intro i
    have hcover_ex : ∀ z : closure (V : Set (EuclideanSpace ℝ (Fin n))),
        ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (hWo : IsOpen W) (r : ℝ),
          W ⊆ U ∧ 0 < r ∧ closedBall z.1 r ⊆ W ∧ MemW1pLoc volume ⟨W, hWo⟩ q F := fun z ↦ by
      obtain ⟨W, hWo, hzW, hWU, hFW⟩ := hloc z.1 (hVU z.2)
      obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hWo z.1 hzW
      exact ⟨W, hWo, r / 2, hWU, half_pos hr,
        (closedBall_subset_ball (half_lt_self hr)).trans hrW, hFW⟩
    choose W_z _ r_z hWU hr_pos hr_sub hFW using hcover_ex
    let B_z : closure (V : Set (EuclideanSpace ℝ (Fin n))) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun z ↦ ball z.1 (r_z z / 2)
    have hcov : closure (V : Set _) ⊆ ⋃ z, B_z z := fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
    obtain ⟨S, hScov⟩ := hVc.elim_finite_subcover B_z (fun _ ↦ isOpen_ball) hcov
    have hV_cov : (V : Set _) ⊆ ⋃ z ∈ S, B_z z := subset_closure.trans hScov
    have hB_int : ∀ z ∈ S,
        (∫⁻ x in B_z z, ‖F x i‖ₑ ^ q.toReal ∂volume < (∞ : ℝ≥0∞)) ∧
        (∫⁻ x in B_z z, ‖D_glob i x‖ₑ ^ q.toReal ∂volume < (∞ : ℝ≥0∞)) := by
      intro z _
      let O_z : Opens (EuclideanSpace ℝ (Fin n)) := ⟨B_z z, isOpen_ball⟩
      have hOzc : IsCompact (closure (O_z : Set (EuclideanSpace ℝ (Fin n)))) :=
        (isBounded_ball : Bornology.IsBounded (B_z z)).isCompact_closure
      have hOzW : closure (O_z : Set (EuclideanSpace ℝ (Fin n))) ⊆ W_z z :=
        closure_ball_subset_closedBall.trans
          ((closedBall_subset_closedBall (half_le_self (hr_pos z).le)).trans (hr_sub z))
      have hOzU : (O_z : Set (EuclideanSpace ℝ (Fin n))) ⊆ U :=
        (subset_closure.trans hOzW).trans (hWU z)
      obtain ⟨w_vec_z, hw_vec_z⟩ := (memW1pLoc_iff_forall_w1pVec.mp (hFW z)) O_z hOzc hOzW
      let w_z : W1p volume O_z q := w_vec_z i
      have hw_z : W1p.value w_z =ᵐ[volume.restrict (B_z z)] fun y ↦ F y i := by
        filter_upwards [W1pVec.value_apply_ae w_vec_z, hw_vec_z] with y hy1 hy2
        exact (hy1 i).symm.trans (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hy2)
      have hF_meas : AEStronglyMeasurable (fun x ↦ F x i) (volume.restrict (B_z z)) :=
        (Lp.aestronglyMeasurable (W1p.value w_z)).congr hw_z
      have hF_mem : MemLp (fun x ↦ F x i) q (volume.restrict (B_z z)) :=
        (Lp.memLp (W1p.value w_z)).ae_eq hw_z
      have hF_fin : ∫⁻ x in B_z z, ‖F x i‖ₑ ^ q.toReal ∂volume < (∞ : ℝ≥0∞) := by
        have hlt := hF_mem.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hF_meas] at hlt
        have hpow := ENNReal.rpow_lt_top_of_nonneg hq_pos.le hlt.ne
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
      have hD_ae : D_glob i =ᵐ[volume.restrict (B_z z)]
          fun x ↦ innerSL ℝ (W1p.gradient w_z x) :=
        ((hD_glob i).mono hOzU).ae_eq ((W1p.hasWeakFDerivOn w_z).congr_ae hw_z)
      have hG_mem : MemLp (fun x ↦ innerSL ℝ (W1p.gradient w_z x)) q
          (volume.restrict (B_z z)) :=
        (Lp.memLp (W1p.gradient w_z)).of_le
          ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable _))
          (ae_of_all _ fun x ↦ by simp [innerSL_apply_norm])
      have hD_mem : MemLp (D_glob i) q (volume.restrict (B_z z)) := hG_mem.ae_eq hD_ae.symm
      have hD_fin : ∫⁻ x in B_z z, ‖D_glob i x‖ₑ ^ q.toReal ∂volume < (∞ : ℝ≥0∞) := by
        have hlt := hD_mem.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hD_mem.aestronglyMeasurable] at hlt
        have hpow := ENNReal.rpow_lt_top_of_nonneg hq_pos.le hlt.ne
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
      exact ⟨hF_fin, hD_fin⟩
    have hF_meas_V : AEStronglyMeasurable (fun x ↦ F x i) (volume.restrict (V : Set _)) :=
      (((hD_glob i).locallyIntegrableOn.mono_set hVU).integrableOn_isCompact
        hVc).aestronglyMeasurable.mono_measure (Measure.restrict_mono subset_closure le_rfl)
    have hD_meas_V : AEStronglyMeasurable (D_glob i) (volume.restrict (V : Set _)) :=
      (((hD_glob i).locallyIntegrableOn_deriv.mono_set hVU).integrableOn_isCompact
        hVc).aestronglyMeasurable.mono_measure (Measure.restrict_mono subset_closure le_rfl)
    have hF_mem_V : MemLp (fun x ↦ F x i) q (volume.restrict (V : Set _)) := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hF_meas_V]
      have hlt : ∫⁻ x in (V : Set _), ‖F x i‖ₑ ^ q.toReal ∂volume < (∞ : ℝ≥0∞) :=
        (lintegral_mono_set hV_cov).trans_lt ((setLIntegral_biUnion_finset_le S B_z _).trans_lt
          (ENNReal.sum_lt_top.mpr fun z hz ↦ (hB_int z hz).1))
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) hlt.ne
    have hD_mem_V : MemLp (D_glob i) q (volume.restrict (V : Set _)) := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hD_meas_V]
      have hlt : ∫⁻ x in (V : Set _), ‖D_glob i x‖ₑ ^ q.toReal ∂volume < (∞ : ℝ≥0∞) :=
        (lintegral_mono_set hV_cov).trans_lt ((setLIntegral_biUnion_finset_le S B_z _).trans_lt
          (ENNReal.sum_lt_top.mpr fun z hz ↦ (hB_int z hz).2))
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) hlt.ne
    obtain ⟨w, hw, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hF_mem_V hD_mem_V
      ((hD_glob i).mono (subset_closure.trans hVU))
    exact ⟨w, hw⟩
  choose w_vec hw_vec using hcoord
  let w_all : W1pVec volume V q n := WithLp.toLp 2 w_vec
  refine ⟨w_all, ?_⟩
  filter_upwards [W1pVec.value_apply_ae w_all, ae_all_iff.mpr hw_vec] with x hx1 hx2
  exact PiLp.ext fun i ↦ (hx1 i).trans (by simpa [w_all] using hx2 i)

/-- Restriction compatibility of `weakJacobianMatrix`: on any open subset $W \subseteq U$, the
weak Jacobian computed on $W$ agrees almost everywhere on $W$ with the weak Jacobian computed on
$U$. -/
theorem weakJacobianMatrix_ae_eq_of_subset {n : ℕ}
    {W U : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hU : IsOpen U) (hWU : W ⊆ U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F) :
    weakJacobianMatrix W F =ᵐ[volume.restrict W] weakJacobianMatrix U F := by
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_memW1pLoc hU hF
  have haeW := weakJacobianMatrix_ae_eq hW (hD.mono hWU)
  have haeU := ae_restrict_of_ae_restrict_of_subset hWU (weakJacobianMatrix_ae_eq hU hD)
  exact haeW.trans (Filter.EventuallyEq.symm haeU)

/-- Countable ball-to-domain lifting of a.e. pointwise properties on an arbitrary open set
$U \subseteq \mathbb{R}^n$. -/
lemma ae_restrict_of_forall_open_ball_ae {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hball : ∀ z ∈ U, ∃ r > 0, closedBall z r ⊆ U ∧
      ∀ᵐ x ∂volume.restrict (ball z ((1 / 2 : ℝ) * r)), P x) :
    ∀ᵐ x ∂volume.restrict U, P x := by
  choose r hr_pos _ hP using fun z : U ↦ hball z.1 z.2
  let B : U → Set (EuclideanSpace ℝ (Fin n)) := fun z ↦ ball z.1 ((1 / 2 : ℝ) * r z)
  obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable B fun _ ↦ isOpen_ball
  have hU_cov : U ⊆ ⋃ z ∈ T, B z := by
    rw [hT]
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by linarith [hr_pos ⟨x, hx⟩])⟩
  rw [ae_restrict_iff' hU.measurableSet]
  have hnull : volume {x | ¬ (x ∈ U → P x)} = 0 := by
    have hsub : {x | ¬ (x ∈ U → P x)} ⊆ ⋃ z ∈ T, {x | ¬ (x ∈ B z → P x)} := by
      intro x hx
      push Not at hx
      obtain ⟨z, hzT, hzB⟩ := mem_iUnion₂.mp (hU_cov hx.1)
      exact mem_iUnion₂.mpr ⟨z, hzT, fun himp ↦ hx.2 (himp hzB)⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff hTc).mpr fun z _ ↦ ?_)
    have hzP := hP z
    rw [ae_restrict_iff' isOpen_ball.measurableSet] at hzP
    exact ae_iff.mp hzP
  exact ae_iff.mpr hnull

/-- If $u \in C^1(U)$ on an open set $U \subseteq \mathbb{R}^n$ and
$\nabla u \in W^{1,q}_{\mathrm{loc}}(U)$ ($1 \le q \le \infty$), then
$u \in W^{2,q}_{\mathrm{loc}}(U)$ and the weak Hessian matrix $D(\nabla u)$ belongs to
$L^q_{\mathrm{loc}}(U)$. -/
theorem memScalarW2pLoc_of_contDiffOn_and_memW1pLoc {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 1 u U)
    (hgrad : MemW1pLoc volume ⟨U, hU⟩ q (∇ u)) :
    MemScalarW2pLoc q U u ∧ MemLpLocOn volume q U (weakJacobianMatrix U (∇ u)) := by
  refine ⟨?_, memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU hgrad⟩
  rw [memScalarW2pLoc_iff]
  intro V hVc hVU
  obtain ⟨u₁, hu₁_val, hu₁_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := V) (p := q) hU hu_cd hVc subset_closure hVU
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨U₂, hU₂⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u₁ b fun i j ↦ by
    obtain ⟨w_vec, hw_vec⟩ := (memW1pLoc_iff_forall_w1pVec.mp hgrad) V hVc hVU
    let w_j : W1p volume V q := w_vec j
    have hw_j : W1p.value w_j =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ ∇ u x j := by
      filter_upwards [W1pVec.value_apply_ae w_vec, hw_vec] with x hx1 hx2
      exact (hx1 j).symm.trans (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hx2)
    have hg_mem : MemLp (fun x ↦ ⟪W1p.gradient w_j x, b i⟫_ℝ) q
        (volume.restrict (V : Set _)) := by
      have hc := (innerSL ℝ (b i)).comp_memLp' (Lp.memLp (W1p.gradient w_j))
      exact hc.ae_eq (ae_of_all _ fun x ↦ real_inner_comm _ _)
    let g_ij : Lp ℝ q (volume.restrict (V : Set _)) :=
      hg_mem.toLp (fun x ↦ ⟪W1p.gradient w_j x, b i⟫_ℝ)
    refine ⟨g_ij, ?_⟩
    have hline := ((W1p.hasWeakFDerivOn w_j).hasWeakLineDerivOn (b i)).congr_ae hw_j
    have hval_ae : (fun x ↦ ∇ u x j) =ᵐ[volume.restrict (V : Set _)]
        fun x ↦ ⟪W1p.gradient u₁ x, b j⟫_ℝ := by
      filter_upwards [hu₁_grad] with x hx
      rw [hx]
      simp only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, conj_trivial,
        one_mul]
    have hdrv_ae :
        (fun x ↦ (innerSL ℝ (W1p.gradient w_j x)) (b i)) =ᵐ[volume.restrict (V : Set _)]
          g_ij := by
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      rw [hx]
      simp only [innerSL_apply_apply]
    exact (hline.congr_ae hval_ae).congr_ae_deriv hdrv_ae
  refine ⟨U₂, ?_⟩
  rw [← Wkp.value_lowerOrder_one U₂, hU₂]
  exact hu₁_val

/-- Global $W^{1,2}(U)$ integration-by-parts identity for
$\sigma_2(D[\|\nabla v\|^\beta \nabla v])$:
for any $\beta \in \mathbb{R}$, any open set $U \subseteq \mathbb{R}^n$, any $v \in W^{1,2}(U)$
whose power-weighted gradient components $x \mapsto (\|\nabla v(x)\|^\beta \nabla v(x))_i$ lie in
$W^{1,2}(U)$, any smooth compactly supported $\psi \in C^\infty_c(U)$, and any $c \in \mathbb{R}^n$,
the weak Jacobian of $\|\nabla v\|^\beta \nabla v$ satisfies the shifted $\sigma_2$ identity. -/
theorem setIntegral_sigma2Matrix_powerGradient_w1p_mul_eq {n : ℕ} (β : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (v : W1p volume ⟨U, hU⟩ 2)
    (hFv : ∀ i : Fin n, ∃ w : W1p volume ⟨U, hU⟩ 2,
      W1p.value w =ᵐ[volume.restrict U] fun x ↦ powerGradient β 0 (W1p.gradient v x) i)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (c : EuclideanSpace ℝ (Fin n)) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ powerGradient β 0 (W1p.gradient v x)
    MemW1pLoc volume ⟨U, hU⟩ 2 F ∧
      ∫ x in U, sigma2Matrix (weakJacobianMatrix U F x) * ψ x =
        (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
          if i < j then (F x i - c i) * weakJacobianMatrix U F x j j * ∇ ψ x i else 0) -
        (∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
          if i < j then (F x i - c i) * weakJacobianMatrix U F x j i * ∇ ψ x j else 0) := by
  intro F
  have hF_loc : MemW1pLoc volume ⟨U, hU⟩ 2 F := by
    choose w_coord hw_coord using hFv
    rw [memW1pLoc_iff]
    refine ⟨memLpLocOn_piLp_iff.mpr fun i ↦
      (memLpLocOn_of_memLp (Lp.memLp (W1p.value (w_coord i)))).congr_ae (hw_coord i), ?_⟩
    let Du : EuclideanSpace ℝ (Fin n) → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) :=
      fun x ↦ WithLp.toLp 2 fun i ↦ W1p.gradient (w_coord i) x
    refine ⟨Du, hasWeakGradOn_iff.mpr fun i ↦ ?_,
      memLpLocOn_piLp_iff.mpr fun i ↦
        memLpLocOn_of_memLp (Lp.memLp (W1p.gradient (w_coord i)))⟩
    exact (W1p.hasWeakFDerivOn (w_coord i)).congr_ae (hw_coord i)
  exact ⟨hF_loc,
    setIntegral_sigma2Matrix_weakJacobianMatrix_mul_eq hU hF_loc
      (hψ.of_le (by simp)) hψc hψU c⟩

end GluingAndRestriction

section HilbertAndUniformHelpers

/-- Reflexivity of every real Hilbert space `H` without separability assumptions. -/
lemma surjective_inclusionInDoubleDual_of_hilbert
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let φ : StrongDual ℝ H :=
    Φ.comp (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ H).symm φ, ?_⟩
  ext ℓ
  have hℓ : ℓ = (InnerProductSpace.toDual ℝ H) ((InnerProductSpace.toDual ℝ H).symm ℓ) :=
    ((InnerProductSpace.toDual ℝ H).apply_symm_apply ℓ).symm
  calc NormedSpace.inclusionInDoubleDual ℝ H ((InnerProductSpace.toDual ℝ H).symm φ) ℓ
      = ℓ ((InnerProductSpace.toDual ℝ H).symm φ) := rfl
    _ = ⟪(InnerProductSpace.toDual ℝ H).symm ℓ,
          (InnerProductSpace.toDual ℝ H).symm φ⟫_ℝ := by
        conv_lhs => rw [hℓ]
        rfl
    _ = ⟪(InnerProductSpace.toDual ℝ H).symm φ,
          (InnerProductSpace.toDual ℝ H).symm ℓ⟫_ℝ := real_inner_comm _ _
    _ = φ ((InnerProductSpace.toDual ℝ H).symm ℓ) := by
        change (InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm φ)) _ = _
        rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply]
    _ = Φ ℓ := by
        dsimp only [φ]
        change Φ ((InnerProductSpace.toDual ℝ H) ((InnerProductSpace.toDual ℝ H).symm ℓ)) = Φ ℓ
        rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply]

/-- Isometric flattening of an $n \times n$ real matrix into Euclidean $L^2$ space on
`Fin n × Fin n`. -/
def toMatVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M p.1 p.2)

/-- Inverse reshaping from Euclidean $L^2$ space on `Fin n × Fin n` back to an $n \times n$ real
matrix. -/
def ofMatVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (i, j)

lemma norm_sq_toMatVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖toMatVec M‖ ^ 2 = frobeniusNorm M ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, frobeniusNorm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [toMatVec, Real.norm_eq_abs, sq_abs]

lemma norm_sq_ofMatVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin n)) :
    frobeniusNorm (ofMatVec v) ^ 2 = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, frobeniusNorm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [ofMatVec, Real.norm_eq_abs, sq_abs]

lemma continuousOn_norm_sq_add_rpow {E : Type*} [NormedAddCommGroup E]
    {β : ℝ} (hβ : 0 ≤ β) :
    ContinuousOn (fun p : ℝ × E ↦ (‖p.2‖ ^ 2 + p.1) ^ β) ({ε : ℝ | 0 ≤ ε} ×ˢ Set.univ) := by
  by_cases hβ0 : β = 0
  · subst hβ0
    exact (continuousOn_const (c := (1 : ℝ))).congr fun _ _ ↦ by simp
  · have hc : Continuous fun x : ℝ ↦ (max x 0) ^ β :=
      (Real.continuous_rpow_const hβ).comp (continuous_id.max continuous_const)
    have hc2 : Continuous fun p : ℝ × E ↦ (max (‖p.2‖ ^ 2 + p.1) 0) ^ β :=
      hc.comp ((continuous_norm.comp continuous_snd).pow 2 |>.add continuous_fst)
    exact hc2.continuousOn.congr fun p hp ↦ by
      have hnn : 0 ≤ ‖p.2‖ ^ 2 + p.1 := add_nonneg (sq_nonneg _) hp.1
      simp [max_eq_left hnn]

lemma rpow_two_mul_eq_norm_sq_rpow {E : Type*} [NormedAddCommGroup E]
    {β : ℝ} (hβ : 0 ≤ β) (q : E) :
    (‖q‖ ^ 2 + (0 : ℝ)) ^ β = ‖q‖ ^ (2 * β) := by
  rw [add_zero]
  by_cases hq : q = 0
  · subst hq
    rw [norm_zero]
    by_cases hβ0 : β = 0
    · simp [hβ0]
    · have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      simp [Real.zero_rpow hβp.ne', Real.zero_rpow (by positivity : (2 : ℝ) * β ≠ 0)]
  · rw [← Real.rpow_natCast ‖q‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]

lemma norm_rpow_mul_abs_sq {E : Type*} [NormedAddCommGroup E]
    (q : E) (β a : ℝ) :
    (‖q‖ ^ β * |a|) ^ 2 = ‖q‖ ^ (2 * β) * a ^ 2 := by
  rw [mul_pow, sq_abs, ← Real.rpow_natCast (‖q‖ ^ β) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  ring

lemma tendsto_setIntegral_of_tendstoUniformlyOn {n : ℕ}
    {K B : Set (EuclideanSpace ℝ (Fin n))} (hBK : B ⊆ K)
    (hBm : MeasurableSet B) (hK_cpt : IsCompact K)
    {γ : Type*} [NormedAddCommGroup γ]
    {φ_k : ℕ → EuclideanSpace ℝ (Fin n) → γ} {φ : EuclideanSpace ℝ (Fin n) → γ}
    (hφ_k : ∀ k, ContinuousOn (φ_k k) K) (hφ : ContinuousOn φ K)
    (hconv : TendstoUniformlyOn φ_k φ atTop K) :
    Tendsto (fun k ↦ ∫ x in B, ‖φ_k k x‖ ^ 2) atTop (𝓝 (∫ x in B, ‖φ x‖ ^ 2)) ∧
      Tendsto (fun k ↦ ∫ x in B, ‖φ_k k x - φ x‖ ^ 2) atTop (𝓝 0) := by
  have hB_fin : volume B < (∞ : ℝ≥0∞) := (measure_mono hBK).trans_lt hK_cpt.measure_lt_top
  have hB_fin_meas : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB_fin⟩
  have hnorm_conv : TendstoUniformlyOn (fun k x ↦ ‖φ_k k x‖ ^ 2)
      (fun x ↦ ‖φ x‖ ^ 2) atTop B := by
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hφ
    let C₀ := max M 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro η hη
    let δ : ℝ := min 1 (η / (2 * C₀ + 2))
    have hδ : 0 < δ := lt_min one_pos (div_pos hη (by linarith))
    filter_upwards [hconv δ hδ] with k hk x hx
    have hxd := hk x (hBK hx)
    rw [dist_eq_norm] at hxd ⊢
    have hx_le : ‖φ x‖ ≤ C₀ := (hM x (hBK hx)).trans (le_max_left _ _)
    have hkx_le : ‖φ_k k x‖ ≤ C₀ + 1 := by
      have hdx' : ‖φ_k k x - φ x‖ ≤ 1 := by
        rw [norm_sub_rev]; exact hxd.le.trans (min_le_left _ _)
      linarith [norm_sub_norm_le (φ_k k x) (φ x)]
    have hdiff : |‖φ x‖ ^ 2 - ‖φ_k k x‖ ^ 2| ≤ (2 * C₀ + 1) * ‖φ x - φ_k k x‖ := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)
    calc |‖φ x‖ ^ 2 - ‖φ_k k x‖ ^ 2|
        ≤ (2 * C₀ + 1) * ‖φ x - φ_k k x‖ := hdiff
      _ < (2 * C₀ + 1) * (η / (2 * C₀ + 2)) := by
          gcongr; exact hxd.trans_le (min_le_right _ _)
      _ ≤ η := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hbdd : BddAbove ((fun x ↦ ‖φ x‖) '' K) :=
    (hK_cpt.image_of_continuousOn hφ.norm).bddAbove
  have ht1 : Tendsto (fun k ↦ ∫ x in B, ‖φ_k k x‖ ^ 2) atTop (𝓝 (∫ x in B, ‖φ x‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (max (sSup ((fun x ↦ ‖φ x‖) '' K)) 0 + 1) ^ 2) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun k ↦
        (((hφ_k k).mono hBK).norm.pow 2).aestronglyMeasurable hBm
    · rw [Metric.tendstoUniformlyOn_iff] at hconv
      filter_upwards [hconv 1 one_pos] with k hk
      refine ae_restrict_of_forall_mem hBm fun x hx ↦ ?_
      have hφx : ‖φ x‖ ≤ sSup ((fun x ↦ ‖φ x‖) '' K) := le_csSup hbdd ⟨x, hBK hx, rfl⟩
      have hdx := hk x (hBK hx)
      rw [dist_eq_norm, norm_sub_rev] at hdx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖φ_k k x‖ ≤ max (sSup ((fun x ↦ ‖φ x‖) '' K)) 0 + 1 := by
        linarith [norm_sub_norm_le (φ_k k x) (φ x), le_max_left (sSup ((fun x ↦ ‖φ x‖) '' K)) 0]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · exact ae_restrict_of_forall_mem hBm fun x hx ↦ hnorm_conv.tendsto_at hx
  have ht2 : Tendsto (fun k ↦ ∫ x in B, ‖φ_k k x - φ x‖ ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun k ↦ ∫ x in B, ‖φ_k k x - φ x‖ ^ 2) atTop
        (𝓝 (∫ _ in B, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
        (integrable_const _) ?_
      · exact Eventually.of_forall fun k ↦
          ((((hφ_k k).mono hBK).sub (hφ.mono hBK)).norm.pow 2).aestronglyMeasurable hBm
      · rw [Metric.tendstoUniformlyOn_iff] at hconv
        filter_upwards [hconv 1 one_pos] with k hk
        refine ae_restrict_of_forall_mem hBm fun x hx ↦ ?_
        have hdx := hk x (hBK hx)
        rw [dist_eq_norm, norm_sub_rev] at hdx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖φ_k k x - φ x‖ ≤ 1 := hdx.le
        nlinarith [norm_nonneg (φ_k k x - φ x)]
      · refine ae_restrict_of_forall_mem hBm fun x hx ↦ ?_
        have hlim := ((hconv.tendsto_at (hBK hx)).sub (tendsto_const_nhds (x := φ x))).norm.pow 2
        simpa using hlim
    simpa using ht
  exact ⟨ht1, ht2⟩

lemma tendsto_setIntegral_real_of_tendstoUniformlyOn {n : ℕ}
    {K B : Set (EuclideanSpace ℝ (Fin n))} (hBK : B ⊆ K) (hBm : MeasurableSet B)
    (hK_cpt : IsCompact K)
    {φ_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_k : ∀ k, ContinuousOn (φ_k k) K) (hφ : ContinuousOn φ K)
    (hconv : TendstoUniformlyOn φ_k φ atTop K) :
    Tendsto (fun k ↦ ∫ x in B, φ_k k x) atTop (𝓝 (∫ x in B, φ x)) := by
  have hB_fin : volume B < (∞ : ℝ≥0∞) := (measure_mono hBK).trans_lt hK_cpt.measure_lt_top
  have hB_fin_meas : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB_fin⟩
  have hbdd : BddAbove ((fun x ↦ |φ x|) '' K) :=
    (hK_cpt.image_of_continuousOn hφ.norm).bddAbove
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ max (sSup ((fun x ↦ |φ x|) '' K)) 0 + 1)
    (Eventually.of_forall fun k ↦ ((hφ_k k).mono hBK).aestronglyMeasurable hBm)
    ?_ (integrable_const _) ?_
  · rw [Metric.tendstoUniformlyOn_iff] at hconv
    filter_upwards [hconv 1 one_pos] with k hk
    refine ae_restrict_of_forall_mem hBm fun x hx ↦ ?_
    have hφx : |φ x| ≤ sSup ((fun x ↦ |φ x|) '' K) := le_csSup hbdd ⟨x, hBK hx, rfl⟩
    have hdx := hk x (hBK hx)
    rw [Real.dist_eq, abs_sub_comm] at hdx
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (φ_k k x) (φ x),
      le_max_left (sSup ((fun x ↦ |φ x|) '' K)) 0]
  · exact ae_restrict_of_forall_mem hBm fun x hx ↦ hconv.tendsto_at (hBK hx)

/-- Uniform convergence on `closedBall z ((3 / 4) * R)` for the power-weighted gradients
`F_m = (‖∇ v_m‖^2 + ε_m)^{β/2} ∇ v_m` and RHS weight factors
`G_m = (‖∇ v_m‖^2 + ε_m)^β * (f_m + u0_m - v_m)^2`. -/
lemma uniform_powerGradient_conv_on_closedBall {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {R β C_grad : ℝ} (hR : 0 < R) (hβ_nn : 0 ≤ β)
    {ε_m : ℕ → ℝ} (hε_m : ∀ m, 0 < ε_m m ∧ ε_m m ≤ 1) (hε_lim : Tendsto ε_m atTop (𝓝 0))
    {f_m u0_m v_m : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closedBall z ((3 / 4 : ℝ) * R)))
    (hf_conv : TendstoUniformlyOn f_m f atTop (closedBall z R))
    (hu0_conv : TendstoUniformlyOn u0_m u atTop (closedBall z R))
    (hv_conv : TendstoUniformlyOn v_m u atTop (closedBall z R))
    (hgrad_m_bnd : ∀ m, ∀ x ∈ closedBall z ((3 / 4 : ℝ) * R), ‖∇ (v_m m) x‖ ≤ C_grad)
    (hgrad_u_bnd : ∀ x ∈ closedBall z ((3 / 4 : ℝ) * R), ‖∇ u x‖ ≤ C_grad)
    (hgrad_conv : TendstoUniformlyOn (fun m ↦ ∇ (v_m m)) (∇ u) atTop
      (closedBall z ((3 / 4 : ℝ) * R))) :
    TendstoUniformlyOn (fun m x ↦ powerGradient β (ε_m m) (∇ (v_m m) x))
      (fun x ↦ powerGradient β 0 (∇ u x)) atTop (closedBall z ((3 / 4 : ℝ) * R)) ∧
    TendstoUniformlyOn (fun m x ↦ (‖∇ (v_m m) x‖ ^ 2 + ε_m m) ^ β *
        (f_m m x + u0_m m x - v_m m x) ^ 2)
      (fun x ↦ ‖∇ u x‖ ^ (2 * β) * f x ^ 2) atTop (closedBall z ((3 / 4 : ℝ) * R)) := by
  let K₃₄ := closedBall z ((3 / 4 : ℝ) * R)
  have hK₃₄_cpt : IsCompact K₃₄ := isCompact_closedBall _ _
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Icc 0 1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) C_grad
  have hS_cpt : IsCompact S := isCompact_Icc.prod (isCompact_closedBall 0 C_grad)
  have hS_sub : S ⊆ {ε : ℝ | 0 ≤ ε} ×ˢ Set.univ := fun p hp ↦ ⟨hp.1.1, trivial⟩
  have hF_unif : TendstoUniformlyOn (fun m x ↦ powerGradient β (ε_m m) (∇ (v_m m) x))
      (fun x ↦ powerGradient β 0 (∇ u x)) atTop K₃₄ := by
    have huc := hS_cpt.uniformContinuousOn_of_continuous
      ((continuousOn_powerGradient hβ_nn).mono hS_sub)
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨δ, hδ, hstep⟩ := huc η hη
    have hε_ev := hε_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hδ))
    have hgrad_ev := Metric.tendstoUniformlyOn_iff.mp hgrad_conv (δ / 2) (half_pos hδ)
    filter_upwards [hε_ev, hgrad_ev] with m hmε hmgrad x hx
    have hpt1 : (0, ∇ u x) ∈ S :=
      ⟨⟨le_rfl, zero_le_one⟩, by simpa [mem_closedBall, dist_zero_right] using hgrad_u_bnd x hx⟩
    have hpt2 : (ε_m m, ∇ (v_m m) x) ∈ S :=
      ⟨⟨(hε_m m).1.le, (hε_m m).2⟩,
        by simpa [mem_closedBall, dist_zero_right] using hgrad_m_bnd m x hx⟩
    have hdist : dist (0, ∇ u x) (ε_m m, ∇ (v_m m) x) < δ := by
      have hm1 : dist 0 (ε_m m) < δ / 2 := by simpa [Metric.mem_ball, dist_comm] using hmε
      have hm2 : dist (∇ u x) (∇ (v_m m) x) < δ / 2 := hmgrad x hx
      exact max_lt (hm1.trans (half_lt_self hδ)) (hm2.trans (half_lt_self hδ))
    exact hstep (0, ∇ u x) hpt1 (ε_m m, ∇ (v_m m) x) hpt2 hdist
  have hw_unif : TendstoUniformlyOn (fun m x ↦ (‖∇ (v_m m) x‖ ^ 2 + ε_m m) ^ β)
      (fun x ↦ ‖∇ u x‖ ^ (2 * β)) atTop K₃₄ := by
    have huc := hS_cpt.uniformContinuousOn_of_continuous
      ((continuousOn_norm_sq_add_rpow hβ_nn).mono hS_sub)
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨δ, hδ, hstep⟩ := huc η hη
    have hε_ev := hε_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hδ))
    have hgrad_ev := Metric.tendstoUniformlyOn_iff.mp hgrad_conv (δ / 2) (half_pos hδ)
    filter_upwards [hε_ev, hgrad_ev] with m hmε hmgrad x hx
    have hpt1 : (0, ∇ u x) ∈ S :=
      ⟨⟨le_rfl, zero_le_one⟩, by simpa [mem_closedBall, dist_zero_right] using hgrad_u_bnd x hx⟩
    have hpt2 : (ε_m m, ∇ (v_m m) x) ∈ S :=
      ⟨⟨(hε_m m).1.le, (hε_m m).2⟩,
        by simpa [mem_closedBall, dist_zero_right] using hgrad_m_bnd m x hx⟩
    have hdist : dist (0, ∇ u x) (ε_m m, ∇ (v_m m) x) < δ := by
      have hm1 : dist 0 (ε_m m) < δ / 2 := by simpa [Metric.mem_ball, dist_comm] using hmε
      have hm2 : dist (∇ u x) (∇ (v_m m) x) < δ / 2 := hmgrad x hx
      exact max_lt (hm1.trans (half_lt_self hδ)) (hm2.trans (half_lt_self hδ))
    rw [← rpow_two_mul_eq_norm_sq_rpow hβ_nn (∇ u x)]
    exact hstep (0, ∇ u x) hpt1 (ε_m m, ∇ (v_m m) x) hpt2 hdist
  have hf_sub : K₃₄ ⊆ closedBall z R := closedBall_subset_closedBall (by linarith)
  have hrhs_unif : TendstoUniformlyOn (fun m x ↦ f_m m x + u0_m m x - v_m m x) f atTop K₃₄ :=
    (((hf_conv.add hu0_conv).sub hv_conv).mono hf_sub).congr_right fun x _ ↦ by
      change f x + u x - u x = f x; ring
  obtain ⟨M₂, hM₂⟩ := hK₃₄_cpt.exists_bound_of_continuousOn hf_cont
  let C₁ : ℝ := (C_grad ^ 2 + 0) ^ β
  let C₂ : ℝ := max M₂ 0
  have hC₁ : 0 ≤ C₁ := Real.rpow_nonneg (by positivity) β
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hwx_bnd : ∀ x ∈ K₃₄, |‖∇ u x‖ ^ (2 * β)| ≤ C₁ := fun x hx ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← rpow_two_mul_eq_norm_sq_rpow hβ_nn]
    exact Real.rpow_le_rpow (by positivity) (by gcongr; exact hgrad_u_bnd x hx) hβ_nn
  have hsq_unif : TendstoUniformlyOn (fun m x ↦ (f_m m x + u0_m m x - v_m m x) ^ 2)
      (fun x ↦ f x ^ 2) atTop K₃₄ := by
    rw [Metric.tendstoUniformlyOn_iff] at hrhs_unif ⊢
    intro η hη
    let δ := min 1 (η / (2 * C₂ + 2))
    have hδ : 0 < δ := lt_min one_pos (div_pos hη (by linarith))
    filter_upwards [hrhs_unif δ hδ] with m hm x hx
    have hdx := hm x hx
    rw [Real.dist_eq] at hdx ⊢
    have hfx : |f x| ≤ C₂ := (Real.norm_eq_abs _ ▸ hM₂ x hx).trans (le_max_left _ _)
    have hdiff : |f x ^ 2 - (f_m m x + u0_m m x - v_m m x) ^ 2| ≤
        (2 * C₂ + 1) * |f x - (f_m m x + u0_m m x - v_m m x)| := by
      rw [sq_sub_sq, abs_mul]
      have habs : |f x + (f_m m x + u0_m m x - v_m m x)| ≤ 2 * C₂ + 1 := by
        have hdx' : |(f_m m x + u0_m m x - v_m m x) - f x| ≤ 1 := by
          rw [abs_sub_comm]; exact hdx.le.trans (min_le_left _ _)
        have hm_le : |f_m m x + u0_m m x - v_m m x| ≤ C₂ + 1 := by
          linarith [abs_sub_abs_le_abs_sub (f_m m x + u0_m m x - v_m m x) (f x)]
        exact (abs_add_le _ _).trans (by linarith)
      exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    calc |f x ^ 2 - (f_m m x + u0_m m x - v_m m x) ^ 2|
        ≤ (2 * C₂ + 1) * |f x - (f_m m x + u0_m m x - v_m m x)| := hdiff
      _ < (2 * C₂ + 1) * (η / (2 * C₂ + 2)) := by
          gcongr; exact hdx.trans_le (min_le_right _ _)
      _ ≤ η := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hG_unif : TendstoUniformlyOn (fun m x ↦ (‖∇ (v_m m) x‖ ^ 2 + ε_m m) ^ β *
        (f_m m x + u0_m m x - v_m m x) ^ 2)
      (fun x ↦ ‖∇ u x‖ ^ (2 * β) * f x ^ 2) atTop K₃₄ := by
    rw [Metric.tendstoUniformlyOn_iff] at hw_unif hsq_unif ⊢
    intro η hη
    let δ₁ := min 1 (η / (2 * (C₂ ^ 2 + 1)))
    let δ₂ := min 1 (η / (2 * (C₁ + 1)))
    have hδ₁ : 0 < δ₁ := lt_min one_pos (div_pos hη (by positivity))
    have hδ₂ : 0 < δ₂ := lt_min one_pos (div_pos hη (by positivity))
    filter_upwards [hw_unif δ₁ hδ₁, hsq_unif δ₂ hδ₂] with m hm₁ hm₂ x hx
    have hdx₁ := hm₁ x hx
    have hdx₂ := hm₂ x hx
    rw [Real.dist_eq] at hdx₁ hdx₂ ⊢
    have hfx2 : |f x ^ 2| ≤ C₂ ^ 2 := by
      have hfx : |f x| ≤ C₂ := (Real.norm_eq_abs _ ▸ hM₂ x hx).trans (le_max_left _ _)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hfx 2
    have hsq_m : |(f_m m x + u0_m m x - v_m m x) ^ 2| ≤ C₂ ^ 2 + 1 := by
      have hdx₂' : |(f_m m x + u0_m m x - v_m m x) ^ 2 - f x ^ 2| ≤ 1 := by
        rw [abs_sub_comm]; exact hdx₂.le.trans (min_le_left _ _)
      linarith [abs_sub_abs_le_abs_sub ((f_m m x + u0_m m x - v_m m x) ^ 2) (f x ^ 2)]
    have hsplit : ‖∇ u x‖ ^ (2 * β) * f x ^ 2 -
          (‖∇ (v_m m) x‖ ^ 2 + ε_m m) ^ β * (f_m m x + u0_m m x - v_m m x) ^ 2 =
        ‖∇ u x‖ ^ (2 * β) * (f x ^ 2 - (f_m m x + u0_m m x - v_m m x) ^ 2) +
          (‖∇ u x‖ ^ (2 * β) - (‖∇ (v_m m) x‖ ^ 2 + ε_m m) ^ β) *
            (f_m m x + u0_m m x - v_m m x) ^ 2 := by ring
    calc |‖∇ u x‖ ^ (2 * β) * f x ^ 2 -
            (‖∇ (v_m m) x‖ ^ 2 + ε_m m) ^ β * (f_m m x + u0_m m x - v_m m x) ^ 2|
        ≤ |‖∇ u x‖ ^ (2 * β)| * |f x ^ 2 - (f_m m x + u0_m m x - v_m m x) ^ 2| +
            |‖∇ u x‖ ^ (2 * β) - (‖∇ (v_m m) x‖ ^ 2 + ε_m m) ^ β| *
              |(f_m m x + u0_m m x - v_m m x) ^ 2| := by
          rw [hsplit]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ C₁ * |f x ^ 2 - (f_m m x + u0_m m x - v_m m x) ^ 2| +
            |‖∇ u x‖ ^ (2 * β) - (‖∇ (v_m m) x‖ ^ 2 + ε_m m) ^ β| * (C₂ ^ 2 + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (hwx_bnd x hx) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hsq_m (abs_nonneg _))
      _ < C₁ * (η / (2 * (C₁ + 1))) + (η / (2 * (C₂ ^ 2 + 1))) * (C₂ ^ 2 + 1) := by
          refine add_lt_add_of_le_of_lt ?_ ?_
          · exact mul_le_mul_of_nonneg_left (hdx₂.trans_le (min_le_right _ _)).le hC₁
          · exact mul_lt_mul_of_pos_right (hdx₁.trans_le (min_le_right _ _)) (by positivity)
      _ ≤ η / 2 + η / 2 := by
          refine add_le_add ?_ ?_
          · rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
          · field_simp; rfl
      _ = η := add_halves η
  exact ⟨hF_unif, hG_unif⟩

end HilbertAndUniformHelpers

end

end Papers.arxiv_2403_03784
