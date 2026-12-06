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

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Operator Spectral Bounds and Perturbation Calculus for Normalized $p(\cdot)$-Laplace Stability

Spectral, trace, monotonicity, and Taylor/monotonicity calculus helpers used in the Crandall–Lions
stability proof from classical regularized solutions to viscosity solutions of
$-\Delta^N_{p(\cdot)} u = g - u$:

* Negation symmetry for classical regularized solutions;
* Basis trace representation, continuity, Rayleigh quotient bounds, and Loewner antitonicity of
  `PaperLib.NormalizedPLaplace.regNormalizedPLaplaceOp`;
* Identity-shift equivariance of `symmMinEigenvalue` and `symmMaxEigenvalue`;
* Quartic/quadratic perturbation derivatives and Hessian-to-gradient monotonicity/Taylor estimates.

## Main declarations

* `Papers.arxiv_2403_03784.isClassicalRegNormalizedPLaplaceSolution_neg`.
* `Papers.arxiv_2403_03784.sub_inner_gradient_le_of_hessian_norm_le`.

## Source correspondence

* Section 4 stability step (`\label{vvv}`, `main.tex` L1604–1606) of `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric PaperLib.NormalizedPLaplace Set TauCeti
  TauCeti.PDE Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

section OperatorAndCalculus

/-- Negation symmetry for classical regularized normalized $p(\cdot)$-Laplace solutions. -/
lemma isClassicalRegNormalizedPLaplaceSolution_neg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {p g v : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hv : IsClassicalRegNormalizedPLaplaceSolution Ω p g ε v) :
    IsClassicalRegNormalizedPLaplaceSolution Ω p (-g) ε (-v) := by
  rw [isClassicalRegNormalizedPLaplaceSolution_iff] at hv ⊢
  refine ⟨hv.1.neg, fun y hy ↦ ?_⟩
  have hgrad : ∇ (-v) y = -∇ v y := by simp [gradient, fderiv_neg]
  have hhess : TauCeti.hessianOperator (-v) y = -TauCeti.hessianOperator v y := by
    have hfun : ∇ (-v) = -∇ v := funext fun t ↦ by simp [gradient, fderiv_neg]
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hfun, fderiv_neg]
  rw [hgrad, hhess, regNormalizedPLaplaceOp_neg]
  have hpde := hv.2 y hy
  change -regNormalizedPLaplaceOp (p y) ε (∇ v y) (TauCeti.hessianOperator v y) + (-v y) = -g y
  linarith

private lemma trace_eq_sum_basisFun {n : ℕ}
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap =
      ∑ i : Fin n, ⟪X (EuclideanSpace.basisFun (Fin n) ℝ i),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  simp [EuclideanSpace.inner_single_right]

lemma continuous_trace_clm (n : ℕ) :
    Continuous (fun X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap) := by
  have heq :
      (fun X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap) =
      fun X ↦ ∑ i : Fin n, ⟪X (EuclideanSpace.basisFun (Fin n) ℝ i),
        EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ :=
    funext trace_eq_sum_basisFun
  rw [heq]
  classical
  have hsum : ∀ s : Finset (Fin n), Continuous
      (fun X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ s, ⟪X (EuclideanSpace.basisFun (Fin n) ℝ i),
          EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have ha_cont : Continuous (fun X : EuclideanSpace ℝ (Fin n) →L[ℝ]
            EuclideanSpace ℝ (Fin n) ↦
            ⟪X (EuclideanSpace.basisFun (Fin n) ℝ a),
              EuclideanSpace.basisFun (Fin n) ℝ a⟫_ℝ) :=
          ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.basisFun (Fin n) ℝ a)).continuous).inner
            continuous_const
        exact ha_cont.add ih
  exact hsum Finset.univ

lemma trace_le_dim_mul_symmMaxEigenvalue {n : ℕ} (hn : 2 ≤ n)
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap ≤
      (n : ℝ) * symmMaxEigenvalue X := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  rw [trace_eq_sum_basisFun]
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    ∑ i : Fin n, ⟪X (b i), b i⟫_ℝ ≤ ∑ _i : Fin n, symmMaxEigenvalue X := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact inner_le_symmMaxEigenvalue_of_mem_sphere X
        (mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i))
    _ = (n : ℝ) * symmMaxEigenvalue X := by simp

private lemma tr_sub_inner_le {n : ℕ} (hn : 1 ≤ n)
    {X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hXY : ∀ v : EuclideanSpace ℝ (Fin n), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ)
    {η : EuclideanSpace ℝ (Fin n)} (hη : ‖η‖ = 1) :
    ⟪Y η, η⟫_ℝ - ⟪X η, η⟫_ℝ ≤
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) Y.toLinearMap -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap := by
  let i₀ : Fin n := ⟨0, hn⟩
  let s : Set (Fin n) := {i₀}
  let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ if i = i₀ then η else 0
  have hw : Orthonormal ℝ (s.domRestrict w) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi : (i : Fin n) = i₀ := Set.mem_singleton_iff.mp i.2
      simp [w, hi, hη]
    · have hi : (i : Fin n) = i₀ := Set.mem_singleton_iff.mp i.2
      have hj : (j : Fin n) = i₀ := Set.mem_singleton_iff.mp j.2
      exact absurd (Subtype.ext (hi.trans hj.symm)) hij
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  obtain ⟨b, hb0⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbi0 : b i₀ = η := by simpa [w] using hb0 i₀ (Set.mem_singleton i₀)
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]
  have hdiag_nn : ∀ i : Fin n,
      0 ≤ (LinearMap.toMatrix b.toBasis b.toBasis Y.toLinearMap i i -
        LinearMap.toMatrix b.toBasis b.toBasis X.toLinearMap i i) := fun i ↦ by
    simp only [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]
    linarith [hXY (b i), real_inner_comm (b i) (Y (b i)), real_inner_comm (b i) (X (b i))]
  have hdiag0 : ⟪Y η, η⟫_ℝ - ⟪X η, η⟫_ℝ =
      LinearMap.toMatrix b.toBasis b.toBasis Y.toLinearMap i₀ i₀ -
        LinearMap.toMatrix b.toBasis b.toBasis X.toLinearMap i₀ i₀ := by
    simp only [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe, hbi0]
    rw [real_inner_comm η (Y η), real_inner_comm η (X η)]
  rw [hdiag0]
  exact Finset.single_le_sum (fun i _ ↦ hdiag_nn i) (Finset.mem_univ i₀)

lemma regNormalizedPLaplaceOp_antitone {n : ℕ} (hn : 2 ≤ n)
    {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (q : EuclideanSpace ℝ (Fin n))
    {X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hXY : ∀ v : EuclideanSpace ℝ (Fin n), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    regNormalizedPLaplaceOp p ε q Y ≤ regNormalizedPLaplaceOp p ε q X := by
  have hn1 : 1 ≤ n := by omega
  by_cases hq : q = 0
  · subst hq
    rw [regNormalizedPLaplaceOp_zero, regNormalizedPLaplaceOp_zero]
    have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X.toLinearMap ≤
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) Y.toLinearMap := by
      let b := EuclideanSpace.basisFun (Fin n) ℝ
      rw [trace_eq_sum_basisFun, trace_eq_sum_basisFun]
      exact Finset.sum_le_sum fun i _ ↦ hXY (b i)
    linarith
  · rw [regNormalizedPLaplaceOp_def, regNormalizedPLaplaceOp_def]
    have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
    let η : EuclideanSpace ℝ (Fin n) := ‖q‖⁻¹ • q
    have hη : ‖η‖ = 1 := by
      simp [η, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
    have hq_eq : ∀ Z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        ⟪Z q, q⟫_ℝ / (‖q‖ ^ 2 + ε) = (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) * ⟪Z η, η⟫_ℝ := fun Z ↦ by
      have hq' : q = ‖q‖ • η := by simp [η, smul_smul, mul_inv_cancel₀ hqn.ne']
      have hinner : ⟪Z q, q⟫_ℝ = ‖q‖ ^ 2 * ⟪Z η, η⟫_ℝ := by
        conv_lhs => rw [hq', map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hinner]
      ring
    rw [hq_eq X, hq_eq Y]
    have hα_pos : 0 < ‖q‖ ^ 2 / (‖q‖ ^ 2 + ε) := by positivity
    have hα_lt : ‖q‖ ^ 2 / (‖q‖ ^ 2 + ε) < 1 :=
      (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hε)
    have hdiff := tr_sub_inner_le hn1 hXY hη
    have hqη := hXY η
    have hcoeff : 0 ≤ 1 + (p - 2) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) := by
      have h1 : (p - 2) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) =
          (p - 1) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) - (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) := by ring
      have h2 : 0 ≤ (p - 1) * (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) :=
        mul_nonneg (sub_nonneg.mpr hp.le) hα_pos.le
      linarith
    nlinarith

private lemma sInf_sub_const_image {S : Set ℝ} (hbdd : BddBelow S) (hne : S.Nonempty) (δ : ℝ) :
    sInf ((fun r : ℝ ↦ r - δ) '' S) = sInf S - δ := by
  have himg_ne : ((fun r : ℝ ↦ r - δ) '' S).Nonempty := hne.image _
  obtain ⟨m, hm⟩ := id hbdd
  have himg_bdd : BddBelow ((fun r : ℝ ↦ r - δ) '' S) := by
    refine ⟨m - δ, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    linarith [hm hr]
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le]
    have hle : sInf ((fun r : ℝ ↦ r - δ) '' S) ≤ sInf S - δ := by
      have h1 : ∀ r ∈ S, sInf ((fun t : ℝ ↦ t - δ) '' S) + δ ≤ r := fun r hr ↦ by
        have hmem : r - δ ∈ (fun t : ℝ ↦ t - δ) '' S := ⟨r, hr, rfl⟩
        linarith [csInf_le himg_bdd hmem]
      linarith [le_csInf hne h1]
    linarith
  · refine le_csInf himg_ne ?_
    rintro _ ⟨r, hr, rfl⟩
    linarith [csInf_le hbdd hr]

lemma symmMinEigenvalue_sub_smul_id {n : ℕ} (hn : 2 ≤ n)
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    symmMinEigenvalue (X - δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) =
      symmMinEigenvalue X - δ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  rw [symmMinEigenvalue_def, symmMinEigenvalue_def]
  have himg : (fun η : EuclideanSpace ℝ (Fin n) ↦
      ⟪(X - δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) η, η⟫_ℝ) ''
        Metric.sphere 0 1 =
      (fun r : ℝ ↦ r - δ) '' ((fun η : EuclideanSpace ℝ (Fin n) ↦ ⟪X η, η⟫_ℝ) ''
        Metric.sphere 0 1) := by
    ext t
    simp only [mem_image, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨η, hη, rfl⟩
      refine ⟨⟪X η, η⟫_ℝ, ⟨η, hη, rfl⟩, ?_⟩
      simp [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left, hη]
    · rintro ⟨r, ⟨η, hη, rfl⟩, rfl⟩
      refine ⟨η, hη, ?_⟩
      simp [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left, hη]
  rw [himg]
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hbdd : BddBelow ((fun η : EuclideanSpace ℝ (Fin n) ↦ ⟪X η, η⟫_ℝ) ''
      Metric.sphere 0 1) := by
    refine ⟨-‖X‖, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    rw [mem_sphere, dist_zero_right] at hη
    have habs : |⟪X η, η⟫_ℝ| ≤ ‖X‖ := by
      calc
        |⟪X η, η⟫_ℝ| ≤ ‖X η‖ * ‖η‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖X‖ * ‖η‖ * ‖η‖ := mul_le_mul_of_nonneg_right (X.le_opNorm η) (norm_nonneg _)
        _ = ‖X‖ := by rw [hη, mul_one, mul_one]
    exact (abs_le.mp habs).1
  exact sInf_sub_const_image hbdd (hne.image _) δ

lemma symmMaxEigenvalue_sub_smul_id {n : ℕ} (hn : 2 ≤ n)
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    symmMaxEigenvalue (X - δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) =
      symmMaxEigenvalue X - δ := by
  have h := symmMinEigenvalue_sub_smul_id hn (-X) (-δ)
  simp only [symmMinEigenvalue_neg, neg_smul, sub_neg_eq_add] at h
  have heq : -X + δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) =
      -(X - δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
    ext v; simp [sub_eq_add_neg]; module
  rw [heq, symmMinEigenvalue_neg] at h
  linarith

lemma rayleigh_quotient_bound {n : ℕ} (hn : 2 ≤ n)
    (Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    min (symmMinEigenvalue Y) 0 ≤ ⟪Y q, q⟫_ℝ / (‖q‖ ^ 2 + ε) ∧
      ⟪Y q, q⟫_ℝ / (‖q‖ ^ 2 + ε) ≤ max (symmMaxEigenvalue Y) 0 ∧
      |⟪Y q, q⟫_ℝ / (‖q‖ ^ 2 + ε)| ≤ ‖Y‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  have hden_pos : 0 < ‖q‖ ^ 2 + ε := by positivity
  have habs_le : |⟪Y q, q⟫_ℝ / (‖q‖ ^ 2 + ε)| ≤ ‖Y‖ := by
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc
      |⟪Y q, q⟫_ℝ| ≤ ‖Y q‖ * ‖q‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Y‖ * ‖q‖ * ‖q‖ := mul_le_mul_of_nonneg_right (Y.le_opNorm q) (norm_nonneg _)
      _ = ‖Y‖ * ‖q‖ ^ 2 := by ring
      _ ≤ ‖Y‖ * (‖q‖ ^ 2 + ε) := by gcongr; exact le_add_of_nonneg_right hε.le
  by_cases hq : q = 0
  · subst hq
    simp
  · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
    let η : EuclideanSpace ℝ (Fin n) := ‖q‖⁻¹ • q
    have hη : ‖η‖ = 1 := by
      simp [η, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
    have hηm : η ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      mem_sphere_zero_iff_norm.mpr hη
    have hray_min := symmMinEigenvalue_le_inner_of_mem_sphere Y hηm
    have hray_max := inner_le_symmMaxEigenvalue_of_mem_sphere Y hηm
    have hrew : ⟪Y q, q⟫_ℝ / (‖q‖ ^ 2 + ε) = (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) * ⟪Y η, η⟫_ℝ := by
      have hq' : q = ‖q‖ • η := by simp [η, smul_smul, mul_inv_cancel₀ hqn.ne']
      have hinner : ⟪Y q, q⟫_ℝ = ‖q‖ ^ 2 * ⟪Y η, η⟫_ℝ := by
        conv_lhs => rw [hq', map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hinner]
      ring
    have hα_nn : 0 ≤ ‖q‖ ^ 2 / (‖q‖ ^ 2 + ε) := by positivity
    have hα_le : ‖q‖ ^ 2 / (‖q‖ ^ 2 + ε) ≤ 1 :=
      (div_le_one hden_pos).mpr (le_add_of_nonneg_right hε.le)
    rw [hrew]
    refine ⟨?_, ?_, ?_⟩
    · calc
        min (symmMinEigenvalue Y) 0 = 1 * min (symmMinEigenvalue Y) 0 := (one_mul _).symm
        _ ≤ (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) * min (symmMinEigenvalue Y) 0 :=
            mul_le_mul_of_nonpos_right hα_le (min_le_right _ _)
        _ ≤ (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) * ⟪Y η, η⟫_ℝ :=
            mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hray_min) hα_nn
    · calc
        (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) * ⟪Y η, η⟫_ℝ
          ≤ (‖q‖ ^ 2 / (‖q‖ ^ 2 + ε)) * max (symmMaxEigenvalue Y) 0 :=
            mul_le_mul_of_nonneg_left (hray_max.trans (le_max_left _ _)) hα_nn
        _ ≤ 1 * max (symmMaxEigenvalue Y) 0 :=
            mul_le_mul_of_nonneg_right hα_le (le_max_right _ _)
        _ = max (symmMaxEigenvalue Y) 0 := one_mul _
    · rwa [← hrew]

lemma norm_sub_pow_four_props {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    let c₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y - x₀‖ ^ 4
    ContDiff ℝ ∞ c₀ ∧ ∇ c₀ x₀ = 0 ∧ TauCeti.hessianOperator c₀ x₀ = 0 := by
  intro c₀
  have hfun_sq : c₀ = fun y ↦ (‖y - x₀‖ ^ 2) ^ 2 := funext fun y ↦ by dsimp [c₀]; ring
  have hcd : ContDiff ℝ ∞ c₀ := by
    rw [hfun_sq]
    exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).pow 2)
  have hgrad_all : ∀ y, ∇ c₀ y = (4 * ‖y - x₀‖ ^ 2) • (y - x₀) := fun y ↦ by
    have hfd : HasFDerivAt c₀ (toDual ℝ _ ((4 * ‖y - x₀‖ ^ 2) • (y - x₀))) y := by
      rw [hfun_sq]
      refine ((TauCeti.hasFDerivAt_norm_sq_sub x₀ y).pow 2).congr_fderiv ?_
      ext v
      simp only [Nat.cast_ofNat, smul_apply, nsmul_eq_mul, innerSL_apply_apply,
        toDual_apply_apply, real_inner_smul_left]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hgrad0 : ∇ c₀ x₀ = 0 := by rw [hgrad_all x₀]; simp
  have hhess0 : TauCeti.hessianOperator c₀ x₀ = 0 := by
    rw [← TauCeti.fderiv_gradient,
      show ∇ c₀ = fun y ↦ (4 * ‖y - x₀‖ ^ 2) • (y - x₀) from funext hgrad_all]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 4 * ‖y - x₀‖ ^ 2)
        ((4 : ℝ) • (2 • innerSL ℝ (x₀ - x₀))) x₀ :=
      (TauCeti.hasFDerivAt_norm_sq_sub x₀ x₀).const_mul 4
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)
        (ContinuousLinearMap.id ℝ _) x₀ :=
      (hasFDerivAt_id x₀).sub_const x₀
    have hprod := (h1.smul h2).congr_fderiv
      (g' := (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) (by ext v; simp)
    exact hprod.fderiv
  exact ⟨hcd, hgrad0, hhess0⟩

lemma phi_delta_props {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (x₀ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - (δ / 2) * ‖y - x₀‖ ^ 2
    ContDiffOn ℝ 2 Φ Ω ∧
      (∀ y ∈ Ω, ∇ Φ y = ∇ φ y - δ • (y - x₀)) ∧
      (∀ y ∈ Ω, TauCeti.hessianOperator Φ y =
        TauCeti.hessianOperator φ y - δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
  intro Φ
  have hnorm_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ (δ / 2) * ‖y - x₀‖ ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hΦ_cd : ContDiffOn ℝ 2 Φ Ω := hφ.sub ((hnorm_cd.of_le (by simp)).contDiffOn)
  have hgrad_quad : ∀ y : EuclideanSpace ℝ (Fin n),
      ∇ (fun t ↦ (δ / 2) * ‖t - x₀‖ ^ 2) y = δ • (y - x₀) := fun y ↦ by
    have hfd : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin n) ↦ (δ / 2) * ‖t - x₀‖ ^ 2)
        (toDual ℝ _ (δ • (y - x₀))) y := by
      refine ((TauCeti.hasFDerivAt_norm_sq_sub x₀ y).const_mul (δ / 2)).congr_fderiv ?_
      ext v
      simp only [toDual_apply_apply, smul_apply, nsmul_eq_mul, innerSL_apply_apply,
        real_inner_smul_left]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hgrad_all : ∀ y ∈ Ω, ∇ Φ y = ∇ φ y - δ • (y - x₀) := fun y hy ↦ by
    have hd1 := (hφ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
    have hd2 := hnorm_cd.differentiable (by simp) y
    rw [show Φ = φ - fun t ↦ (δ / 2) * ‖t - x₀‖ ^ 2 from rfl,
      TauCeti.gradient_sub hd1 hd2, hgrad_quad]
  have hhess_all : ∀ y ∈ Ω, TauCeti.hessianOperator Φ y =
      TauCeti.hessianOperator φ y - δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun y hy ↦ by
      have hev : ∇ Φ =ᶠ[𝓝 y] fun t ↦ ∇ φ t - δ • (t - x₀) :=
        Filter.Eventually.mono (hΩ.mem_nhds hy) fun t ht ↦ hgrad_all t ht
      have hlin : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin n) ↦ δ • (t - x₀))
          (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
        ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀).const_smul δ
      have hφ_d : DifferentiableAt ℝ (∇ φ) y :=
        ((hφ.contDiffAt (hΩ.mem_nhds hy)).gradient_right (m := 1) le_rfl).differentiableAt
          one_ne_zero
      have hsub : HasFDerivAt (fun t ↦ ∇ φ t - δ • (t - x₀))
          (TauCeti.hessianOperator φ y - δ • ContinuousLinearMap.id ℝ _) y := by
        rw [← TauCeti.fderiv_gradient]
        exact hφ_d.hasFDerivAt.sub hlin
      rw [← TauCeti.fderiv_gradient, hev.fderiv_eq, hsub.fderiv]
  exact ⟨hΦ_cd, hgrad_all, hhess_all⟩

lemma inner_gradient_sub_ge_of_hessian_ge {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r c : ℝ}
    (hr : 0 < r) (hΦ : ContDiffOn ℝ 2 Φ (ball x₀ r))
    (hhess : ∀ y ∈ closedBall x₀ (r / 2), ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator Φ y v, v⟫_ℝ)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ closedBall x₀ (r / 2)) (hy₂ : y₂ ∈ closedBall x₀ (r / 2)) :
    c * ‖y₂ - y₁‖ ^ 2 ≤ ⟪∇ Φ y₂ - ∇ Φ y₁, y₂ - y₁⟫_ℝ := by
  let v := y₂ - y₁
  let γ : ℝ → ℝ := fun t ↦ ⟪∇ Φ (y₁ + t • v), v⟫_ℝ
  have hseg_sub : ∀ t ∈ Icc (0 : ℝ) 1, y₁ + t • v ∈ closedBall x₀ (r / 2) := fun t ht ↦
    (convex_closedBall x₀ (r / 2)).add_smul_sub_mem hy₁ hy₂ ht
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, y₁ + t • v ∈ ball x₀ r := fun t ht ↦
    closedBall_subset_ball (half_lt_self hr) (hseg_sub t ht)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt γ (⟪TauCeti.hessianOperator Φ (y₁ + t • v) v, v⟫_ℝ) t := fun t ht ↦ by
    have hy_cd : ContDiffAt ℝ 2 Φ (y₁ + t • v) :=
      hΦ.contDiffAt (isOpen_ball.mem_nhds (hseg_ball t ht))
    have hg_diff : HasFDerivAt (∇ Φ) (TauCeti.hessianOperator Φ (y₁ + t • v)) (y₁ + t • v) := by
      rw [← TauCeti.fderiv_gradient]
      exact ((hy_cd.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ y₁ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y₁
    have hcomp : HasDerivAt (fun s : ℝ ↦ ∇ Φ (y₁ + s • v))
        (TauCeti.hessianOperator Φ (y₁ + t • v) v) t := by
      change HasDerivAt ((∇ Φ) ∘ fun s ↦ y₁ + s • v) _ t
      exact hg_diff.comp_hasDerivAt t hline
    simpa [γ] using HasDerivAt.inner ℝ hcomp (hasDerivAt_const t v)
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ c * ‖v‖ ^ 2) volume 0 1 :=
    intervalIntegrable_const
  have hint_deriv : IntervalIntegrable
      (fun t ↦ ⟪TauCeti.hessianOperator Φ (y₁ + t • v) v, v⟫_ℝ) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc_line : Continuous (fun t : ℝ ↦ y₁ + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hc_hess : ContinuousOn (TauCeti.hessianOperator Φ) (ball x₀ r) := by
      rw [show TauCeti.hessianOperator Φ = fderiv ℝ (∇ Φ) from
        funext fun y ↦ (TauCeti.fderiv_gradient Φ y).symm]
      intro y hy
      exact ((hΦ.contDiffAt (isOpen_ball.mem_nhds hy)).continuousAt_fderiv_gradient
        le_rfl).continuousWithinAt
    exact ((hc_hess.comp hc_line.continuousOn fun t ht ↦ hseg_ball t (by simpa using ht)).clm_apply
      continuousOn_const).inner continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)) hint_deriv
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_const hint_deriv
    fun t ht ↦ hhess (y₁ + t • v) (hseg_sub t ht) v
  rw [intervalIntegral.integral_const, sub_zero, one_smul, hftc] at hmono
  dsimp [γ, v] at hmono
  simpa [sub_add_cancel, inner_sub_left] using hmono

lemma inner_gradient_sub_le_of_hessian_le {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r c : ℝ}
    (hr : 0 < r) (hΦ : ContDiffOn ℝ 2 Φ (ball x₀ r))
    (hhess : ∀ y ∈ closedBall x₀ (r / 2), ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪TauCeti.hessianOperator Φ y v, v⟫_ℝ ≤ c * ‖v‖ ^ 2)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ closedBall x₀ (r / 2)) (hy₂ : y₂ ∈ closedBall x₀ (r / 2)) :
    ⟪∇ Φ y₂ - ∇ Φ y₁, y₂ - y₁⟫_ℝ ≤ c * ‖y₂ - y₁‖ ^ 2 := by
  have hneg := inner_gradient_sub_ge_of_hessian_ge hr hΦ.neg (c := -c) (fun y hy v ↦ by
    have hgrad_fun : ∇ (-Φ) = -∇ Φ := funext fun t ↦ by simp [gradient, fderiv_neg]
    have hhess_eq : TauCeti.hessianOperator (fun x ↦ -Φ x) y = -TauCeti.hessianOperator Φ y := by
      change TauCeti.hessianOperator (-Φ) y = -TauCeti.hessianOperator Φ y
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_fun, fderiv_neg]
    rw [hhess_eq, neg_apply, inner_neg_left]
    linarith [hhess y hy v]) hy₁ hy₂
  have hgrad_neg : ∀ y, ∇ (fun x ↦ -Φ x) y = -∇ Φ y := fun y ↦ by
    change ∇ (-Φ) y = -∇ Φ y
    simp [gradient, fderiv_neg]
  rw [hgrad_neg, hgrad_neg] at hneg
  have hsub : -∇ Φ y₂ - -∇ Φ y₁ = -(∇ Φ y₂ - ∇ Φ y₁) := by abel
  rw [hsub, inner_neg_left] at hneg
  linarith

/-- Quadratic Taylor remainder bound from a uniform Hessian operator-norm bound on a closed ball. -/
lemma sub_inner_gradient_le_of_hessian_norm_le {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r K : ℝ}
    (hr : 0 < r) (hΦ : ContDiffOn ℝ 2 Φ (ball x₀ r))
    (hnorm : ∀ y ∈ closedBall x₀ (r / 2), ‖TauCeti.hessianOperator Φ y‖ ≤ K)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ closedBall x₀ (r / 2)) (hy₂ : y₂ ∈ closedBall x₀ (r / 2)) :
    |Φ y₂ - Φ y₁ - ⟪∇ Φ y₁, y₂ - y₁⟫_ℝ| ≤ (K / 2) * ‖y₂ - y₁‖ ^ 2 := by
  let v := y₂ - y₁
  let α : ℝ → ℝ := fun t ↦ Φ (y₁ + t • v)
  have hseg_sub : ∀ t ∈ Icc (0 : ℝ) 1, y₁ + t • v ∈ closedBall x₀ (r / 2) := fun t ht ↦
    (convex_closedBall x₀ (r / 2)).add_smul_sub_mem hy₁ hy₂ ht
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, y₁ + t • v ∈ ball x₀ r := fun t ht ↦
    closedBall_subset_ball (half_lt_self hr) (hseg_sub t ht)
  have hgrad_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖∇ Φ (y₁ + t • v) - ∇ Φ y₁‖ ≤ K * t * ‖v‖ :=
    fun t ht ↦ by
      have hmvt : ‖∇ Φ (y₁ + t • v) - ∇ Φ y₁‖ ≤ K * ‖(y₁ + t • v) - y₁‖ := by
        refine (convex_closedBall x₀ (r / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y hy ↦ ?_) hnorm hy₁ (hseg_sub t ht)
        have hy_cd := hΦ.contDiffAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball (half_lt_self hr) hy))
        rw [← TauCeti.fderiv_gradient]
        have hgd := (hy_cd.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
        exact hgd.hasFDerivAt.hasFDerivWithinAt
      have heq : ‖(y₁ + t • v) - y₁‖ = t * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      rw [heq] at hmvt
      linarith
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt α (⟪∇ Φ (y₁ + t • v), v⟫_ℝ) t := fun t ht ↦ by
    have hy_cd := hΦ.contDiffAt (isOpen_ball.mem_nhds (hseg_ball t ht))
    have hg : HasFDerivAt Φ (toDual ℝ _ (∇ Φ (y₁ + t • v))) (y₁ + t • v) := by
      rw [toDual_gradient]
      exact (hy_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ y₁ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y₁
    have hcomp : HasDerivAt (fun s : ℝ ↦ Φ (y₁ + s • v))
        (toDual ℝ _ (∇ Φ (y₁ + t • v)) v) t :=
      hg.comp_hasDerivAt t hline
    change HasDerivAt (fun t ↦ Φ (y₁ + t • v)) _ t
    simpa [toDual_apply_apply, real_inner_comm] using hcomp
  have hint : IntervalIntegrable (fun t ↦ ⟪∇ Φ (y₁ + t • v), v⟫_ℝ) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc_line : Continuous (fun t : ℝ ↦ y₁ + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hc_grad : ContinuousOn (∇ Φ) (ball x₀ r) := fun y hy ↦
      ((hΦ.contDiffAt (isOpen_ball.mem_nhds hy)).gradient_right
        (m := 1) le_rfl).continuousAt.continuousWithinAt
    exact (hc_grad.comp hc_line.continuousOn fun t ht ↦ hseg_ball t (by simpa using ht)).inner
      continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)) hint
  have hdiff_eq : Φ y₂ - Φ y₁ - ⟪∇ Φ y₁, v⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪∇ Φ (y₁ + t • v) - ∇ Φ y₁, v⟫_ℝ := by
    have hc : ∫ _t in (0 : ℝ)..1, ⟪∇ Φ y₁, v⟫_ℝ = ⟪∇ Φ y₁, v⟫_ℝ := by simp
    have halg : α 1 - α 0 = Φ y₂ - Φ y₁ := by simp [α, v]
    rw [← halg, ← hftc, ← hc, ← intervalIntegral.integral_sub hint intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_sub_left]
  rw [hdiff_eq]
  have hnorm_bound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖⟪∇ Φ (y₁ + t • v) - ∇ Φ y₁, v⟫_ℝ‖ ≤ (K * ‖v‖ ^ 2) * t := fun t ht ↦ by
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    calc
      ‖⟪∇ Φ (y₁ + t • v) - ∇ Φ y₁, v⟫_ℝ‖ = |⟪∇ Φ (y₁ + t • v) - ∇ Φ y₁, v⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖∇ Φ (y₁ + t • v) - ∇ Φ y₁‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (K * t * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hgrad_lip t ht') (norm_nonneg _)
      _ = (K * ‖v‖ ^ 2) * t := by ring
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ (K * ‖v‖ ^ 2) * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hle : ‖∫ t in (0 : ℝ)..1, ⟪∇ Φ (y₁ + t • v) - ∇ Φ y₁, v⟫_ℝ‖ ≤
      ∫ t in (0 : ℝ)..1, (K * ‖v‖ ^ 2) * t :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun t ht ↦
        hnorm_bound t (by rwa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]))
      hint_t
  have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ t)
      (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
      ((continuous_id : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)
    norm_num at hf
    exact hf
  rw [intervalIntegral.integral_const_mul, hid] at hle
  simpa [Real.norm_eq_abs] using hle.trans_eq (by ring)

end OperatorAndCalculus

end Papers.arxiv_2403_03784
