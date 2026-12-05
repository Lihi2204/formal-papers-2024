module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilara Yapışkan, Cristiana J. Silva, Delfim
   F. M. Torres, "Optimal Control of Microcephaly Under Vertical Transmission of Zika",
   arXiv:2411.05843 (v1), https://arxiv.org/abs/2411.05843, DOI:
   https://doi.org/10.3390/axioms13110772. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2411_05843.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Zika Vertical-Transmission Optimal Control Model: Positive Invariance and Well-Posedness

This module establishes positive invariance (`isStateTrajectory_mem_invariantBox`), strict
positivity preservation (`stateTrajectory_coord_pos_of_init_pos`), smooth compactly supported
bump cutoffs (`cutoffBump`, `cutoffField`, `augmentedCutoffField`) satisfying
`Dynamics.IsRegularControlField`, control lifting (`toEkelandControl`), exit-time equivalence
(`cutoffTraj_mem_invariantBox`, `augmentedCutoffTraj_fst_eq_and_snd_eq`), and global existence
and uniqueness (`exists_stateTrajectory`, `eqOn_stateTrajectory`) for the controlled
vertical-transmission Zika model (`arXiv:2411.05843v1`, Sections 2–3) under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2411_05843

/-! ### Part 1: Smoothness of Vector Fields, Positive Invariance, and Strict Positivity -/

section InvarianceHelpers

private def coordProj (i : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma ac_const {a b : ℝ} (c : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma integrableOn_mul_of_continuousOn {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T)) :
    IntegrableOn (fun t ↦ f t * g t) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.norm.const_mul (max C 0)).mono'
    ((hf.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC t ht).trans (le_max_left _ _)) (norm_nonneg _)

private lemma contDiffAt_driftField {r : ZikaRates} {x : EuclideanSpace ℝ (Fin 8)}
    (hx : totalWomen x ≠ 0) : ContDiffAt ℝ 1 (driftField r) x := by
  have heq : driftField r = (EuclideanSpace.equiv (Fin 8) ℝ).symm ∘
      fun y i ↦ driftField r y i := by ext y i; simp
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 8) ℝ).symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr ?_)
  intro i
  have hc : ∀ j : Fin 8, ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 8) ↦ y j) x :=
    fun j ↦ (coordProj j).contDiff.contDiffAt
  have hN : ContDiffAt ℝ 1 totalWomen x := by
    rw [totalWomen_def]; exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  fin_cases i
  · simp only [Fin.zero_eta, driftField_apply, uncontrolledField_apply_0]
    exact contDiffAt_const.sub (((((contDiffAt_const.mul ((hc 7).div hN hx)).add
      contDiffAt_const).add contDiffAt_const).mul (hc 0)))
  · simp only [Fin.mk_one, driftField_apply, uncontrolledField_apply_1]
    exact ((contDiffAt_const.mul ((hc 7).div hN hx)).mul (hc 0)).sub (contDiffAt_const.mul (hc 1))
  · simp only [Fin.reduceFinMk, driftField_apply, uncontrolledField_apply_2]
    exact ((contDiffAt_const.mul (hc 0)).add (contDiffAt_const.mul (hc 1))).sub
      (contDiffAt_const.mul (hc 2))
  · simp only [Fin.reduceFinMk, driftField_apply, uncontrolledField_apply_3]
    exact (contDiffAt_const.mul (hc 1)).sub (contDiffAt_const.mul (hc 3))
  · simp only [Fin.reduceFinMk, driftField_apply, uncontrolledField_apply_4]
    exact ((contDiffAt_const.mul (contDiffAt_const.sub ((hc 4).div_const r.K))).mul
      (((hc 5).add (hc 6)).add (hc 7))).sub (contDiffAt_const.mul (hc 4))
  · simp only [Fin.reduceFinMk, driftField_apply, uncontrolledField_apply_5]
    exact (contDiffAt_const.mul (hc 4)).sub
      (((contDiffAt_const.mul ((hc 1).div hN hx)).add contDiffAt_const).mul (hc 5))
  · simp only [Fin.reduceFinMk, driftField_apply, uncontrolledField_apply_6]
    exact ((contDiffAt_const.mul ((hc 1).div hN hx)).mul (hc 5)).sub (contDiffAt_const.mul (hc 6))
  · simp only [Fin.reduceFinMk, driftField_apply, uncontrolledField_apply_7]
    exact (contDiffAt_const.mul (hc 6)).sub (contDiffAt_const.mul (hc 7))

private lemma contDiffAt_controlField₁ {r : ZikaRates} {x : EuclideanSpace ℝ (Fin 8)}
    (hx : totalWomen x ≠ 0) : ContDiffAt ℝ 1 (controlField₁ r) x := by
  have heq : controlField₁ r = (EuclideanSpace.equiv (Fin 8) ℝ).symm ∘
      fun y i ↦ controlField₁ r y i := by ext y i; simp
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 8) ℝ).symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr ?_)
  intro i
  have hc : ∀ j : Fin 8, ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 8) ↦ y j) x :=
    fun j ↦ (coordProj j).contDiff.contDiffAt
  have hN : ContDiffAt ℝ 1 totalWomen x := by
    rw [totalWomen_def]; exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  fin_cases i
  · simp only [Fin.zero_eta, controlField₁_apply_0]
    exact (contDiffAt_const.mul ((hc 7).div hN hx)).mul (hc 0)
  · simp only [Fin.mk_one, controlField₁_apply_1]
    exact ((contDiffAt_const.mul ((hc 7).div hN hx)).mul (hc 0)).neg
  all_goals simp only [Fin.reduceFinMk, controlField₁_apply_2, controlField₁_apply_3,
    controlField₁_apply_4, controlField₁_apply_5, controlField₁_apply_6, controlField₁_apply_7]
  all_goals exact contDiffAt_const

private lemma contDiff_controlField₂ : ContDiff ℝ 1 controlField₂ := by
  have heq : controlField₂ = (EuclideanSpace.equiv (Fin 8) ℝ).symm ∘
      fun y i ↦ controlField₂ y i := by ext y i; simp
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 8) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  case _ | _ | _ | _ | _ =>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, controlField₂_apply_0,
      controlField₂_apply_1, controlField₂_apply_2, controlField₂_apply_3, controlField₂_apply_4]
    exact contDiff_const
  · simp only [Fin.reduceFinMk, controlField₂_apply_5]; exact (coordProj 5).contDiff.neg
  · simp only [Fin.reduceFinMk, controlField₂_apply_6]; exact (coordProj 6).contDiff.neg
  · simp only [Fin.reduceFinMk, controlField₂_apply_7]; exact (coordProj 7).contDiff.neg

private lemma integrableOn_smul_of_continuousOn_of_ae_bdd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T M : ℝ} (hM : 0 ≤ M) {a : ℝ → ℝ} {g : ℝ → E}
    (ha_m : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (ha_b : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖a t‖ ≤ M)
    (hg : ContinuousOn g (Icc 0 T)) :
    IntegrableOn (fun t ↦ a t • g t) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (integrableOn_const (C := M * max C 0) (hs := measure_Icc_lt_top.ne)).mono'
    (ha_m.smul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ha_b, ae_restrict_mem measurableSet_Icc] with t hat ht
  rw [norm_smul]
  exact mul_le_mul hat ((hC t ht).trans (le_max_left _ _)) (norm_nonneg _) hM

private lemma ae_norm_u_le_of_admissible {T uMax : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl T uMax u) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), ‖(u t).1‖ ≤ uMax) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), ‖(u t).2‖ ≤ uMax) :=
  have hbox := ((isAdmissibleControl_iff T uMax u).mp hu).2
  ⟨hbox.mono fun _ ht ↦ by
      have h := ((mem_controlBox_iff uMax _).mp ht).1
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2,
    hbox.mono fun _ ht ↦ by
      have h := ((mem_controlBox_iff uMax _).mp ht).2
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2⟩

private lemma integrableOn_u2_of_admissible {T uMax : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl T uMax u) :
    IntegrableOn (fun t ↦ (u t).2) (Icc 0 T) :=
  (integrableOn_const (C := uMax) (hs := measure_Icc_lt_top.ne)).mono'
    (continuous_snd.comp_aestronglyMeasurable ((isAdmissibleControl_iff T uMax u).mp hu).1)
    (ae_norm_u_le_of_admissible hu).2

private lemma integrableOn_one_sub_u1_mul {T uMax : ℝ} (huMax1 : uMax ≤ 1) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl T uMax u) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    IntegrableOn (fun t ↦ (1 - (u t).1) * g t) (Icc 0 T) := by
  rcases (isAdmissibleControl_iff T uMax u).mp hu with ⟨hu_m, hu_box⟩
  refine integrableOn_smul_of_continuousOn_of_ae_bdd zero_le_one
    (aestronglyMeasurable_const.sub (continuous_fst.comp_aestronglyMeasurable hu_m)) ?_ hg
  filter_upwards [hu_box] with t ht
  rw [mem_controlBox_iff] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1.2])]; linarith [ht.1.1]

private lemma integrableOn_controlledField (r : ZikaRates) {T uMax : ℝ} (huMax0 : 0 ≤ uMax)
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {u : ℝ → ℝ × ℝ}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hxN : ∀ t ∈ Icc 0 T, 0 < totalWomen (x t))
    (hu : IsAdmissibleControl T uMax u) :
    IntegrableOn (fun t ↦ controlledField r (x t) (u t)) (Icc 0 T) := by
  have hu_m := ((isAdmissibleControl_iff T uMax u).mp hu).1
  obtain ⟨hu1_b, hu2_b⟩ := ae_norm_u_le_of_admissible hu
  have hmaps : MapsTo x (Icc 0 T) {y | totalWomen y ≠ 0} := fun t ht ↦ (hxN t ht).ne'
  have h0 : ContinuousOn (fun t ↦ driftField r (x t)) (Icc 0 T) :=
    ContinuousOn.comp (fun _ hy ↦ (contDiffAt_driftField hy).continuousAt.continuousWithinAt)
      hx_cont hmaps
  have h1 : ContinuousOn (fun t ↦ controlField₁ r (x t)) (Icc 0 T) :=
    ContinuousOn.comp (fun _ hy ↦ (contDiffAt_controlField₁ hy).continuousAt.continuousWithinAt)
      hx_cont hmaps
  have h2 : ContinuousOn (fun t ↦ controlField₂ (x t)) (Icc 0 T) :=
    contDiff_controlField₂.continuous.comp_continuousOn hx_cont
  have hint : IntegrableOn (fun t ↦ driftField r (x t) + (u t).1 • controlField₁ r (x t) +
      (u t).2 • controlField₂ (x t)) (Icc 0 T) :=
    (h0.integrableOn_Icc.add (integrableOn_smul_of_continuousOn_of_ae_bdd huMax0
      (continuous_fst.comp_aestronglyMeasurable hu_m) hu1_b h1)).add
      (integrableOn_smul_of_continuousOn_of_ae_bdd huMax0
        (continuous_snd.comp_aestronglyMeasurable hu_m) hu2_b h2)
  exact hint.congr_fun (fun t _ ↦ (controlledField_eq_affine r (x t) (u t)).symm) measurableSet_Icc

private lemma ac_coord_of_ac {x : ℝ → EuclideanSpace ℝ (Fin 8)} {a b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x a b) (i : Fin 8) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b :=
  hx.comp_of_contDiffAt (φ := coordProj i) fun _ _ ↦ (coordProj i).contDiff.contDiffAt

private lemma stateTrajectory_ae_coord_hasDerivAt {r : ZikaRates} {T uMax : ℝ} (hT : 0 ≤ T)
    (huMax0 : 0 ≤ uMax) {x₀ : EuclideanSpace ℝ (Fin 8)} {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl T uMax u) {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx : IsStateTrajectory r T x₀ u x) :
    ContinuousOn x (Icc 0 T) ∧
      IntegrableOn (fun s ↦ controlledField r (x s) (u s)) (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (controlledField r (x t) (u t)) t) ∧
      ∀ j : Fin 8, ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s ↦ x s j) (controlledField r (x t) (u t) j) t := by
  rcases (isStateTrajectory_iff r T x₀ u x).mp hx with ⟨hx_ac, hx0, hxN_pos, hx_int⟩
  have hx_cont : ContinuousOn x (Icc 0 T) := by simpa only [uIcc_of_le hT] using hx_ac.continuousOn'
  have hg_int := integrableOn_controlledField r huMax0 hx_cont hxN_pos hu
  have hx_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (controlledField r (x t) (u t)) t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hg_int).mpr fun t ht ↦ by rw [hx0]; exact hx_int t ht).2
  refine ⟨hx_cont, hg_int, hx_deriv, fun j ↦ ?_⟩
  filter_upwards [hx_deriv] with t ht
  exact (coordProj j).hasFDerivAt.comp_hasDerivAt t ht

private lemma ac_ge_mul_exp_of_ae_hasDerivAt {y a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy_ac : AbsolutelyContinuousOnInterval y 0 T)
    (ha : IntegrableOn a (Icc 0 T)) (hb : IntegrableOn b (Icc 0 T))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y (-a t * y t + b t) t)
    (hb_nn : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ b t) :
    ∀ t ∈ Icc 0 T, y 0 * Real.exp (-∫ s in (0 : ℝ)..t, a s) ≤ y t := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, a s
  have hA_both : AbsolutelyContinuousOnInterval A 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt A (a t) t :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT ha).mpr
      fun t _ ↦ by simp [A]
  have hE_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (A t)) 0 T :=
    hA_both.1.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hΦ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ Real.exp (A s) * y s) (Real.exp (A t) * b t) t := by
    filter_upwards [hA_both.2, hderiv] with t htA hty
    exact (htA.exp.mul hty).congr_deriv (by ring)
  have hE_cont : ContinuousOn (fun t ↦ Real.exp (A t)) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hE_ac.continuousOn'
  have hΦ_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      (integrableOn_mul_of_continuousOn hE_cont hb)).mp ⟨hE_ac.mul hy_ac, hΦ_deriv⟩
  intro t ht
  have hEq : Real.exp (A t) * y t = y 0 + ∫ s in (0 : ℝ)..t, Real.exp (A s) * b s := by
    simpa only [Pi.mul_apply, A, intervalIntegral.integral_same, Real.exp_zero, one_mul] using
      hΦ_eq t ht
  have hInt_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (A s) * b s := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hb_nn]
      with s hs
    exact mul_nonneg (Real.exp_nonneg _) hs
  have hmul := mul_le_mul_of_nonneg_right (show y 0 ≤ Real.exp (A t) * y t by linarith)
    (Real.exp_nonneg (-A t))
  rwa [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul

private lemma totalWomen_exact_formula {r : ZikaRates} (hr : PositiveRates r)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 8)}
    {u : ℝ → ℝ × ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T) (hx0 : x 0 = x₀)
    (hx_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (controlledField r (x t) (u t)) t) :
    ∀ t ∈ Icc 0 T,
      totalWomen (x t) =
        (1 - Real.exp (-r.μh * t)) * (r.Λ / r.μh) + Real.exp (-r.μh * t) * totalWomen x₀ := by
  let N : ℝ → ℝ := fun t ↦ totalWomen (x t)
  have hN_ac : AbsolutelyContinuousOnInterval N 0 T := by
    rw [show N = fun t ↦ ((x t 0 + x t 1) + x t 2) + x t 3 by ext t; simp [N, totalWomen_apply]]
    exact (((ac_coord_of_ac hx_ac 0).add (ac_coord_of_ac hx_ac 1)).add
      (ac_coord_of_ac hx_ac 2)).add (ac_coord_of_ac hx_ac 3)
  have hN_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt N (r.Λ - r.μh * N t) t := by
    filter_upwards [hx_deriv] with t ht
    have hsum : HasDerivAt (fun s ↦ x s 0 + x s 1 + x s 2 + x s 3)
        (controlledField r (x t) (u t) 0 + controlledField r (x t) (u t) 1 +
          controlledField r (x t) (u t) 2 + controlledField r (x t) (u t) 3) t :=
      ((((coordProj 0).hasFDerivAt.comp_hasDerivAt t ht).add
        ((coordProj 1).hasFDerivAt.comp_hasDerivAt t ht)).add
        ((coordProj 2).hasFDerivAt.comp_hasDerivAt t ht)).add
        ((coordProj 3).hasFDerivAt.comp_hasDerivAt t ht)
    rw [show (fun s ↦ x s 0 + x s 1 + x s 2 + x s 3) = N by ext s; simp [N, totalWomen_apply]]
      at hsum
    exact hsum.congr_deriv (by
      simpa only [N, totalWomen_apply] using totalWomen_controlledField r (x t) (u t))
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (r.μh * t) * (N t - r.Λ / r.μh)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T :=
    (((ac_const r.μh).mul
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt).mul (hN_ac.sub (ac_const (r.Λ / r.μh)))
  have hΦ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt Φ 0 t := by
    filter_upwards [hN_deriv] with t ht
    have he : HasDerivAt (fun s ↦ Real.exp (r.μh * s)) (r.μh * Real.exp (r.μh * t)) t :=
      (((hasDerivAt_id' t).const_mul r.μh).exp).congr_deriv (by ring)
    have hμh : r.μh ≠ 0 := hr.μh_pos.ne'
    exact (he.mul (ht.sub_const (r.Λ / r.μh))).congr_deriv (by field_simp; ring)
  have hΦ_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      (integrableOn_const (C := (0 : ℝ)) (hs := measure_Icc_lt_top.ne))).mp ⟨hΦ_ac, hΦ_deriv⟩
  intro t ht
  have hconst : Real.exp (r.μh * t) * (N t - r.Λ / r.μh) = totalWomen x₀ - r.Λ / r.μh := by
    simpa only [Φ, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_zero, add_zero, N,
      hx0] using hΦ_eq t ht
  have hmul := congrArg (fun z ↦ Real.exp (-r.μh * t) * z) hconst
  have hexp : Real.exp (-r.μh * t) * Real.exp (r.μh * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [← mul_assoc, hexp, one_mul] at hmul
  change N t = _; linarith

private def sqNeg (y : ℝ) : ℝ := (min y 0) ^ 2
private lemma sqNeg_nonneg (y : ℝ) : 0 ≤ sqNeg y := sq_nonneg _
private lemma sqNeg_eq_zero_iff (y : ℝ) : sqNeg y = 0 ↔ 0 ≤ y := by simp [sqNeg]
private lemma min_mul_self_eq_sqNeg (y : ℝ) : min y 0 * y = sqNeg y := by
  simp only [sqNeg]; rcases le_total y 0 with h | h
  · rw [min_eq_left h, sq]
  · rw [min_eq_right h, zero_mul, zero_pow two_ne_zero]

private lemma hasDerivAt_sqNeg (y : ℝ) : HasDerivAt sqNeg (2 * min y 0) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine ((hasDerivAt_pow 2 y).congr_deriv
      (by rw [min_eq_left hy.le]; norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz; simp [sqNeg, min_eq_left hz.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [min_self, mul_zero, smul_eq_mul, zero_add]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) (fun t ↦ ?_)
      (by simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [show sqNeg 0 = 0 by simp [sqNeg], sub_zero, norm_mul, norm_inv, Real.norm_eq_abs,
      Real.norm_eq_abs, sqNeg, abs_pow]
    by_cases ht : t ≤ 0
    · rw [min_eq_left ht, sq, ← mul_assoc]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · rw [inv_mul_cancel₀ (abs_pos.mpr ht0).ne', one_mul]
    · push Not at ht
      rw [min_eq_right ht.le, abs_zero, zero_pow two_ne_zero, mul_zero]; exact abs_nonneg t
  · refine ((hasDerivAt_const y (0 : ℝ)).congr_deriv
      (by rw [min_eq_right hy.le, mul_zero])).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz; simp [sqNeg, min_eq_right hz.le]

private lemma contDiff_sqNeg : ContDiff ℝ 1 sqNeg := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_sqNeg y).differentiableAt, ?_⟩
  rw [show deriv sqNeg = fun y ↦ 2 * min y 0 from funext fun y ↦ (hasDerivAt_sqNeg y).deriv]
  exact continuous_const.mul (continuous_id.min continuous_const)

private lemma two_mul_min_mul_le_sqNeg {c a b : ℝ} (hc : 0 ≤ c) :
    2 * min a 0 * (c * b) ≤ c * (sqNeg a + sqNeg b) := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [sqNeg, min_eq_left, min_eq_right, ha, hb]
  · nlinarith [mul_nonneg hc (sq_nonneg (a - b))]
  · nlinarith [mul_nonneg hc hb, sq_nonneg a]
  · nlinarith [mul_nonneg hc (sq_nonneg b)]
  · nlinarith

private lemma two_mul_min_mul_self_le {d a : ℝ} : 2 * min a 0 * (d * a) ≤ 2 * |d| * sqNeg a := by
  rw [show 2 * min a 0 * (d * a) = 2 * d * sqNeg a by rw [← min_mul_self_eq_sqNeg a]; ring]
  nlinarith [le_abs_self d, sqNeg_nonneg a]

private lemma two_mul_min_mul_bilinear_le {c R a b₁ b₂ : ℝ} (hc : 0 ≤ c)
    (hb₁ : |b₁| ≤ R) (hb₂ : |b₂| ≤ R) :
    2 * min a 0 * (c * b₁ * b₂) ≤ c * R * (sqNeg a + sqNeg b₁ + sqNeg b₂) := by
  have haux : ∀ {x y : ℝ}, a ≤ 0 → x ≤ 0 → 0 ≤ y → y ≤ R →
      2 * a * (c * x * y) ≤ c * R * (a ^ 2 + x ^ 2) := fun {x y} ha hx hy hyR ↦ by
    have h2 : 0 ≤ 2 * a * x := by nlinarith
    have h3 : c * y * (2 * a * x) ≤ c * R * (2 * a * x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyR hc) h2
    have h4 : 2 * a * x ≤ a ^ 2 + x ^ 2 := by nlinarith [sq_nonneg (a - x)]
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hc (hy.trans hyR))
    linarith [show 2 * a * (c * x * y) = c * y * (2 * a * x) by ring]
  have hR : 0 ≤ R := (abs_nonneg b₁).trans hb₁
  have hrhs_nn : 0 ≤ c * R * (sqNeg a + sqNeg b₁ + sqNeg b₂) := by
    have := sqNeg_nonneg a; have := sqNeg_nonneg b₁; have := sqNeg_nonneg b₂; positivity
  rcases le_total a 0 with ha | ha
  · rw [min_eq_left ha]
    rcases le_total b₁ 0 with h1 | h1 <;> rcases le_total b₂ 0 with h2 | h2
    · have : 0 ≤ c * b₁ * b₂ := by
        rw [mul_assoc]; exact mul_nonneg hc (mul_nonneg_of_nonpos_of_nonpos h1 h2)
      nlinarith
    · have := haux ha h1 h2 ((le_abs_self b₂).trans hb₂)
      simp only [sqNeg, min_eq_left ha, min_eq_left h1, min_eq_right h2]; linarith
    · have := haux ha h2 h1 ((le_abs_self b₁).trans hb₁)
      have : 2 * a * (c * b₁ * b₂) = 2 * a * (c * b₂ * b₁) := by ring
      simp only [sqNeg, min_eq_left ha, min_eq_right h1, min_eq_left h2]; linarith
    · have : 0 ≤ c * b₁ * b₂ := mul_nonneg (mul_nonneg hc h1) h2; nlinarith
  · rw [min_eq_right ha]; linarith

private def sqNegRate (r : ZikaRates) (Nmin R : ℝ) : ℝ :=
  r.φ * r.B * r.βmh * R / Nmin + (3 * r.μb + 2 * (r.μb / r.K * (3 * R) + (r.μA + r.ηA))) +
    (r.ηA + 2 * (r.B * r.βhm * (R / Nmin) + r.μm + 1)) +
    r.B * r.βhm / Nmin * R + r.ηm + r.μb + r.ηA

private lemma sqNeg_energy_deriv_le {r : ZikaRates} (hr : PositiveRates r)
    {uMax Nmin R : ℝ} (huMax1 : uMax ≤ 1) (hNmin : 0 < Nmin) (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 8)} {u : ℝ × ℝ}
    (hu : u ∈ ControlBox uMax) (hN : Nmin ≤ totalWomen x) (hS : 0 ≤ x 0)
    (hcb : ∀ i : Fin 8, |x i| ≤ R) :
    2 * min (x 1) 0 * controlledField r x u 1 + 2 * min (x 4) 0 * controlledField r x u 4 +
    2 * min (x 5) 0 * controlledField r x u 5 + 2 * min (x 6) 0 * controlledField r x u 6 +
    2 * min (x 7) 0 * controlledField r x u 7 ≤
      sqNegRate r Nmin R *
        (sqNeg (x 1) + sqNeg (x 4) + sqNeg (x 5) + sqNeg (x 6) + sqNeg (x 7)) := by
  rw [mem_controlBox_iff] at hu
  have hNpos : 0 < totalWomen x := hNmin.trans_le hN
  have hInvN : (totalWomen x)⁻¹ ≤ Nmin⁻¹ := (inv_le_inv₀ hNpos hNmin).mpr hN
  set C₁ := r.φ * r.B * r.βmh * R / Nmin
  set C₄ := 3 * r.μb + 2 * (r.μb / r.K * (3 * R) + (r.μA + r.ηA))
  set C₅ := r.ηA + 2 * (r.B * r.βhm * (R / Nmin) + r.μm + 1)
  set C₆ := r.B * r.βhm / Nmin * R
  have ht1 : 2 * min (x 1) 0 * controlledField r x u 1 ≤ C₁ * (sqNeg (x 1) + sqNeg (x 7)) := by
    rw [controlledField_apply_1]
    set c₁ := (1 - u.1) * r.φ * r.B * r.βmh * x 0 / totalWomen x
    have h1u : 0 ≤ 1 - u.1 := by linarith [hu.1.2]
    have hp : 0 ≤ r.φ * r.B * r.βmh := by
      have := hr.φ_nonneg; have := hr.B_nonneg; have := hr.βmh_nonneg; positivity
    have hc₁_nn : 0 ≤ c₁ := div_nonneg (mul_nonneg (by nlinarith) hS) hNpos.le
    have hc₁_le : c₁ ≤ C₁ := by
      have hnum : (1 - u.1) * r.φ * r.B * r.βmh * x 0 ≤ r.φ * r.B * r.βmh * R :=
        (mul_le_mul_of_nonneg_right (by nlinarith [hu.1.1]) hS).trans
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcb 0)) hp)
      simp only [c₁, C₁, div_eq_mul_inv]
      exact mul_le_mul hnum hInvN (inv_nonneg.mpr hNpos.le) (mul_nonneg hp hR)
    rw [show 2 * min (x 1) 0 * ((1 - u.1) * r.φ * r.B * r.βmh * (x 7 / totalWomen x) * x 0 -
        (r.τ₂ + r.μh) * x 1) = 2 * min (x 1) 0 * (c₁ * x 7) - 2 * (r.τ₂ + r.μh) * sqNeg (x 1) by
      rw [← min_mul_self_eq_sqNeg (x 1)]; simp only [c₁]; ring]
    have : 0 ≤ 2 * (r.τ₂ + r.μh) * sqNeg (x 1) := by
      have := hr.τ₂_nonneg; have := hr.μh_pos; have := sqNeg_nonneg (x 1); positivity
    have := mul_le_mul_of_nonneg_right hc₁_le (add_nonneg (sqNeg_nonneg (x 1)) (sqNeg_nonneg (x 7)))
    linarith [two_mul_min_mul_le_sqNeg (a := x 1) (b := x 7) hc₁_nn]
  have ht4 : 2 * min (x 4) 0 * controlledField r x u 4 ≤
      C₄ * sqNeg (x 4) + r.μb * (sqNeg (x 5) + sqNeg (x 6) + sqNeg (x 7)) := by
    rw [controlledField_apply_4]
    set d₄ := -(r.μb / r.K) * (x 5 + x 6 + x 7) - (r.μA + r.ηA)
    rw [show 2 * min (x 4) 0 * (r.μb * (1 - x 4 / r.K) * (x 5 + x 6 + x 7) - (r.μA + r.ηA) * x 4) =
        2 * min (x 4) 0 * (r.μb * x 5) + 2 * min (x 4) 0 * (r.μb * x 6) +
        2 * min (x 4) 0 * (r.μb * x 7) + 2 * min (x 4) 0 * (d₄ * x 4) by simp only [d₄]; ring]
    have hd₄ : |d₄| ≤ r.μb / r.K * (3 * R) + (r.μA + r.ηA) := by
      have hs : |x 5 + x 6 + x 7| ≤ 3 * R := by
        linarith [abs_add_le (x 5 + x 6) (x 7), abs_add_le (x 5) (x 6), hcb 5, hcb 6, hcb 7]
      have hμK : 0 ≤ r.μb / r.K := div_nonneg hr.μb_nonneg hr.K_pos.le
      have h1 : |d₄| ≤ |r.μb / r.K * (x 5 + x 6 + x 7)| + |r.μA + r.ηA| := by
        rw [show d₄ = -(r.μb / r.K * (x 5 + x 6 + x 7) + (r.μA + r.ηA)) by simp only [d₄]; ring,
          abs_neg]; exact abs_add_le _ _
      rw [abs_mul, abs_of_nonneg hμK, abs_of_nonneg (add_nonneg hr.μA_nonneg hr.ηA_nonneg)] at h1
      nlinarith
    have : 2 * |d₄| * sqNeg (x 4) ≤ 2 * (r.μb / r.K * (3 * R) + (r.μA + r.ηA)) * sqNeg (x 4) := by
      nlinarith [sqNeg_nonneg (x 4)]
    simp only [C₄]
    linarith [two_mul_min_mul_le_sqNeg (a := x 4) (b := x 5) hr.μb_nonneg,
      two_mul_min_mul_le_sqNeg (a := x 4) (b := x 6) hr.μb_nonneg,
      two_mul_min_mul_le_sqNeg (a := x 4) (b := x 7) hr.μb_nonneg,
      two_mul_min_mul_self_le (d := d₄) (a := x 4)]
  have ht5 : 2 * min (x 5) 0 * controlledField r x u 5 ≤
      C₅ * sqNeg (x 5) + r.ηA * sqNeg (x 4) := by
    rw [controlledField_apply_5]
    set d₅ := -(r.B * r.βhm * (x 1 / totalWomen x) + r.μm + u.2)
    rw [show 2 * min (x 5) 0 * (r.ηA * x 4 - r.B * r.βhm * (x 1 / totalWomen x) * x 5 -
        r.μm * x 5 - u.2 * x 5) =
        2 * min (x 5) 0 * (r.ηA * x 4) + 2 * min (x 5) 0 * (d₅ * x 5) by simp only [d₅]; ring]
    have hd₅ : |d₅| ≤ r.B * r.βhm * (R / Nmin) + r.μm + 1 := by
      have hq : |x 1 / totalWomen x| ≤ R / Nmin := by
        rw [abs_div, abs_of_pos hNpos, div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul (hcb 1) hInvN (inv_nonneg.mpr hNpos.le) hR
      have hBβ : 0 ≤ r.B * r.βhm := mul_nonneg hr.B_nonneg hr.βhm_nonneg
      have h1 : |d₅| ≤ |r.B * r.βhm * (x 1 / totalWomen x)| + |r.μm + u.2| := by
        rw [show d₅ = -(r.B * r.βhm * (x 1 / totalWomen x) + (r.μm + u.2)) by simp only [d₅]; ring,
          abs_neg]; exact abs_add_le _ _
      rw [abs_mul, abs_of_nonneg hBβ, abs_of_nonneg (add_nonneg hr.μm_pos.le hu.2.1)] at h1
      nlinarith [hu.2.2]
    have : 2 * |d₅| * sqNeg (x 5) ≤ 2 * (r.B * r.βhm * (R / Nmin) + r.μm + 1) * sqNeg (x 5) := by
      nlinarith [sqNeg_nonneg (x 5)]
    simp only [C₅]
    linarith [two_mul_min_mul_le_sqNeg (a := x 5) (b := x 4) hr.ηA_nonneg,
      two_mul_min_mul_self_le (d := d₅) (a := x 5)]
  have ht6 : 2 * min (x 6) 0 * controlledField r x u 6 ≤
      C₆ * (sqNeg (x 6) + sqNeg (x 1) + sqNeg (x 5)) := by
    rw [controlledField_apply_6]
    set c₆ := r.B * r.βhm / totalWomen x
    have hc₆_nn : 0 ≤ c₆ := div_nonneg (mul_nonneg hr.B_nonneg hr.βhm_nonneg) hNpos.le
    have hc₆_le : c₆ * R ≤ C₆ := mul_le_mul_of_nonneg_right (by
      simp only [c₆, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInvN (mul_nonneg hr.B_nonneg hr.βhm_nonneg)) hR
    rw [show 2 * min (x 6) 0 * (r.B * r.βhm * (x 1 / totalWomen x) * x 5 -
        (r.ηm + r.μm) * x 6 - u.2 * x 6) =
        2 * min (x 6) 0 * (c₆ * x 1 * x 5) - 2 * (r.ηm + r.μm + u.2) * sqNeg (x 6) by
      rw [← min_mul_self_eq_sqNeg (x 6)]; simp only [c₆]; ring]
    have : 0 ≤ 2 * (r.ηm + r.μm + u.2) * sqNeg (x 6) := by
      have := hr.ηm_nonneg; have := hr.μm_pos; have := hu.2.1
      have := sqNeg_nonneg (x 6); positivity
    have := mul_le_mul_of_nonneg_right hc₆_le
      (add_nonneg (add_nonneg (sqNeg_nonneg (x 6)) (sqNeg_nonneg (x 1))) (sqNeg_nonneg (x 5)))
    linarith [two_mul_min_mul_bilinear_le (a := x 6) hc₆_nn (hcb 1) (hcb 5)]
  have ht7 : 2 * min (x 7) 0 * controlledField r x u 7 ≤ r.ηm * (sqNeg (x 7) + sqNeg (x 6)) := by
    rw [controlledField_apply_7, show 2 * min (x 7) 0 * (r.ηm * x 6 - r.μm * x 7 - u.2 * x 7) =
        2 * min (x 7) 0 * (r.ηm * x 6) - 2 * (r.μm + u.2) * sqNeg (x 7) by
      rw [← min_mul_self_eq_sqNeg (x 7)]; ring]
    have : 0 ≤ 2 * (r.μm + u.2) * sqNeg (x 7) := by
      have := hr.μm_pos; have := hu.2.1; have := sqNeg_nonneg (x 7); positivity
    linarith [two_mul_min_mul_le_sqNeg (a := x 7) (b := x 6) hr.ηm_nonneg]
  have := hr.φ_nonneg; have := hr.B_nonneg; have := hr.βmh_nonneg; have := hr.μb_nonneg
  have := hr.K_pos; have := hr.μA_nonneg; have := hr.ηA_nonneg; have := hr.βhm_nonneg
  have := hr.μm_pos; have := hr.ηm_nonneg
  have : 0 ≤ C₁ := (by positivity); have : 0 ≤ C₄ := (by positivity)
  have : 0 ≤ C₅ := (by positivity); have : 0 ≤ C₆ := (by positivity)
  have := sqNeg_nonneg (x 1); have := sqNeg_nonneg (x 4); have := sqNeg_nonneg (x 5)
  have := sqNeg_nonneg (x 6); have := sqNeg_nonneg (x 7)
  rw [sqNegRate]; nlinarith

private lemma coupled_five_nonneg {r : ZikaRates} (hr : PositiveRates r)
    {T uMax Nmin : ℝ} (hT : 0 ≤ T) (huMax1 : uMax ≤ 1) (hNmin : 0 < Nmin)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl T uMax u)
    {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T) (hx0 : x 0 = x₀)
    (hx_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (controlledField r (x t) (u t)) t)
    (hx_int : IntegrableOn (fun t ↦ controlledField r (x t) (u t)) (Icc 0 T))
    (hxN : ∀ t ∈ Icc 0 T, Nmin ≤ totalWomen (x t))
    (hxS : ∀ t ∈ Icc 0 T, 0 ≤ x t 0) :
    ∀ t ∈ Icc 0 T,
      0 ≤ x t 1 ∧ 0 ≤ x t 4 ∧ 0 ≤ x t 5 ∧ 0 ≤ x t 6 ∧ 0 ≤ x t 7 := by
  have hx_cont : ContinuousOn x (Icc 0 T) := by simpa only [uIcc_of_le hT] using hx_ac.continuousOn'
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set R : ℝ := max R₀ 0
  have hcb : ∀ t ∈ Icc 0 T, ∀ i : Fin 8, |x t i| ≤ R := fun t ht i ↦ by
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x t) i).trans ((hR₀ t ht).trans (le_max_left R₀ 0))
  let E : ℝ → ℝ := fun t ↦
    sqNeg (x t 1) + sqNeg (x t 4) + sqNeg (x t 5) + sqNeg (x t 6) + sqNeg (x t 7)
  have hE_ac : AbsolutelyContinuousOnInterval E 0 T :=
    have hc : ∀ i : Fin 8, AbsolutelyContinuousOnInterval (fun t ↦ sqNeg (x t i)) 0 T :=
      fun i ↦ (ac_coord_of_ac hx_ac i).comp_of_contDiffAt fun _ _ ↦ contDiff_sqNeg.contDiffAt
    ((((hc 1).add (hc 4)).add (hc 5)).add (hc 6)).add (hc 7)
  let g : ℝ → ℝ := fun t ↦
    2 * min (x t 1) 0 * controlledField r (x t) (u t) 1 +
    2 * min (x t 4) 0 * controlledField r (x t) (u t) 4 +
    2 * min (x t 5) 0 * controlledField r (x t) (u t) 5 +
    2 * min (x t 6) 0 * controlledField r (x t) (u t) 6 +
    2 * min (x t 7) 0 * controlledField r (x t) (u t) 7
  have hE_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt E (g t) t := by
    filter_upwards [hx_deriv] with t ht
    have hdi : ∀ i : Fin 8, HasDerivAt (fun s ↦ sqNeg (x s i))
        (2 * min (x t i) 0 * controlledField r (x t) (u t) i) t := fun i ↦ by
      have hcd : HasDerivAt (fun s ↦ x s i) (controlledField r (x t) (u t) i) t :=
        (coordProj i).hasFDerivAt.comp_hasDerivAt t ht
      exact (hasDerivAt_sqNeg (x t i)).comp t hcd
    exact ((((hdi 1).add (hdi 4)).add (hdi 5)).add (hdi 6)).add (hdi 7)
  have hg_int : IntegrableOn g (Icc 0 T) :=
    have hterm : ∀ i : Fin 8,
        IntegrableOn (fun t ↦ 2 * min (x t i) 0 * controlledField r (x t) (u t) i) (Icc 0 T) :=
      fun i ↦ integrableOn_mul_of_continuousOn
        (continuousOn_const.mul ((continuous_id.min continuous_const).comp_continuousOn
          ((coordProj i).continuous.comp_continuousOn hx_cont)))
        ((coordProj i).integrable_comp hx_int)
    ((((hterm 1).add (hterm 4)).add (hterm 5)).add (hterm 6)).add (hterm 7)
  set C : ℝ := sqNegRate r Nmin R
  have hC_nn : 0 ≤ C := by
    simp only [C, sqNegRate]
    have := hr.φ_nonneg; have := hr.B_nonneg; have := hr.βmh_nonneg; have := hr.μb_nonneg
    have := hr.K_pos; have := hr.μA_nonneg; have := hr.ηA_nonneg; have := hr.βhm_nonneg
    have := hr.μm_pos; have := hr.ηm_nonneg; have : 0 ≤ R := le_max_right R₀ 0; positivity
  have hg_le : ∀ᵐ t ∂volume.restrict (Icc 0 T), g t ≤ C * E t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ((isAdmissibleControl_iff T uMax u).mp hu).2] with t ht hut
    exact sqNeg_energy_deriv_le hr huMax1 hNmin (le_max_right R₀ 0) hut (hxN t ht) (hxS t ht)
      (hcb t ht)
  have hE_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT hg_int).mp
      ⟨hE_ac, hE_deriv⟩
  have hE0 : E 0 = 0 := by
    rw [mem_biologicalDomain_iff] at hx₀
    simp only [E, hx0, (sqNeg_eq_zero_iff _).mpr (hx₀.1 1), (sqNeg_eq_zero_iff _).mpr (hx₀.1 4),
      (sqNeg_eq_zero_iff _).mpr (hx₀.1 5), (sqNeg_eq_zero_iff _).mpr (hx₀.1 6),
      (sqNeg_eq_zero_iff _).mpr (hx₀.1 7)]; ring
  have hE_cont : ContinuousOn E (Icc 0 T) := by simpa only [uIcc_of_le hT] using hE_ac.continuousOn'
  have hle : ∀ t ∈ Icc 0 T, E t ≤ 0 + ∫ s in (0 : ℝ)..t, C * E s := fun t ht ↦ by
    rw [hE_eq t ht, hE0, zero_add, zero_add]
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    exact intervalIntegral.integral_mono_ae_restrict ht.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hg_int.mono_set hsub))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((continuousOn_const (c := C)).mul (hE_cont.mono hsub)).integrableOn_Icc))
      (ae_restrict_of_ae_restrict_of_subset hsub hg_le)
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := (0 : ℝ)) hE_cont
    (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hC_nn) hle
  intro t ht
  have hEt0 : E t ≤ 0 := by simpa only [zero_mul] using hgron t ht
  have := sqNeg_nonneg (x t 1); have := sqNeg_nonneg (x t 4); have := sqNeg_nonneg (x t 5)
  have := sqNeg_nonneg (x t 6); have := sqNeg_nonneg (x t 7)
  exact ⟨(sqNeg_eq_zero_iff _).mp (by linarith), (sqNeg_eq_zero_iff _).mp (by linarith),
    (sqNeg_eq_zero_iff _).mp (by linarith), (sqNeg_eq_zero_iff _).mp (by linarith),
    (sqNeg_eq_zero_iff _).mp (by linarith)⟩

end InvarianceHelpers

/-- Every Carathéodory state trajectory starting in `BiologicalDomain r` under an admissible
control with `0 ≤ uMax ≤ 1` stays in the compact box `InvariantBox r x₀` for all `t ∈ [0, T]`. -/
theorem isStateTrajectory_mem_invariantBox {r : ZikaRates} (hr : PositiveRates r)
    {T uMax : ℝ} (hT : 0 ≤ T) (huMax0 : 0 ≤ uMax) (huMax1 : uMax ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl T uMax u)
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hx : IsStateTrajectory r T x₀ u x) :
    ∀ t ∈ Icc 0 T, x t ∈ InvariantBox r x₀ := by
  rcases (isStateTrajectory_iff r T x₀ u x).mp hx with ⟨hx_ac, hx0, hxN_pos, _⟩
  obtain ⟨hx_cont, hg_int, hx_deriv, hcd⟩ := stateTrajectory_ae_coord_hasDerivAt hT huMax0 hu hx
  have hc_cont : ∀ j : Fin 8, ContinuousOn (fun t ↦ x t j) (Icc 0 T) :=
    fun j ↦ (coordProj j).continuous.comp_continuousOn hx_cont
  have hN_formula := totalWomen_exact_formula hr hT hx_ac hx0 hx_deriv
  have hN_bounds : ∀ t ∈ Icc 0 T,
      min (totalWomen x₀) (r.Λ / r.μh) ≤ totalWomen (x t) ∧
        totalWomen (x t) ≤ max (totalWomen x₀) (r.Λ / r.μh) := fun t ht ↦ by
    rw [hN_formula t ht]
    have he_pos : 0 < Real.exp (-r.μh * t) := Real.exp_pos _
    have he_le : Real.exp (-r.μh * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hr.μh_pos, ht.1])
    exact ⟨by nlinarith [min_le_left (totalWomen x₀) (r.Λ / r.μh),
        min_le_right (totalWomen x₀) (r.Λ / r.μh)],
      by nlinarith [le_max_left (totalWomen x₀) (r.Λ / r.μh),
        le_max_right (totalWomen x₀) (r.Λ / r.μh)]⟩
  have hcoord_nn : ∀ (j : Fin 8) (a b : ℝ → ℝ),
      IntegrableOn a (Icc 0 T) → IntegrableOn b (Icc 0 T) →
      (∀ t, controlledField r (x t) (u t) j = -a t * x t j + b t) →
      (∀ t ∈ Icc 0 T, 0 ≤ b t) → ∀ t ∈ Icc 0 T, 0 ≤ x t j := fun j a b ha hb hde hbn t ht ↦
    (mul_nonneg (by rw [hx0]; exact ((mem_biologicalDomain_iff r x₀).mp hx₀).1 j)
      (Real.exp_nonneg _)).trans
      (ac_ge_mul_exp_of_ae_hasDerivAt hT (ac_coord_of_ac hx_ac j) ha hb
        (by filter_upwards [hcd j] with s hs; exact hs.congr_deriv (hde s))
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hbn s hs) t ht)
  have hxS : ∀ t ∈ Icc 0 T, 0 ≤ x t 0 := hcoord_nn 0
    (fun t ↦ (1 - (u t).1) * (r.φ * r.B * r.βmh * (x t 7 / totalWomen (x t))) +
      ((1 - r.φ) * r.τ₁ + r.μh)) (fun _ ↦ r.Λ)
    ((integrableOn_one_sub_u1_mul huMax1 hu (continuousOn_const.mul ((hc_cont 7).div
      (continuous_totalWomen.comp_continuousOn hx_cont) fun t ht ↦ (hxN_pos t ht).ne'))).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne)))
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (fun t ↦ by rw [controlledField_apply_0]; ring) (fun _ _ ↦ hr.Λ_pos.le)
  have hfive := coupled_five_nonneg hr hT huMax1
    (lt_min ((mem_biologicalDomain_iff r x₀).mp hx₀).2.1 (div_pos hr.Λ_pos hr.μh_pos))
    hx₀ hu hx_ac hx0 hx_deriv hg_int (fun t ht ↦ (hN_bounds t ht).1) hxS
  have hxW : ∀ t ∈ Icc 0 T, 0 ≤ x t 2 := hcoord_nn 2 (fun _ ↦ r.μh)
    (fun t ↦ (1 - r.φ) * r.τ₁ * x t 0 + (1 - r.ψ) * r.τ₂ * x t 1)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (((continuousOn_const.mul (hc_cont 0)).add
      (continuousOn_const.mul (hc_cont 1))).integrableOn_Icc)
    (fun t ↦ by rw [controlledField_apply_2]; ring) fun t ht ↦ by
      have := sub_nonneg.mpr hr.φ_le_one; have := sub_nonneg.mpr hr.ψ_le_one
      have := hr.τ₁_nonneg; have := hr.τ₂_nonneg; have := hxS t ht; have := (hfive t ht).1
      positivity
  have hxM : ∀ t ∈ Icc 0 T, 0 ≤ x t 3 := hcoord_nn 3 (fun _ ↦ r.μh) (fun t ↦ r.ψ * r.τ₂ * x t 1)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    ((continuousOn_const.mul (hc_cont 1)).integrableOn_Icc)
    (fun t ↦ by rw [controlledField_apply_3]; ring) fun t ht ↦ by
      have := hr.ψ_nonneg; have := hr.τ₂_nonneg; have := (hfive t ht).1; positivity
  have hxA_le : ∀ t ∈ Icc 0 T, x t 4 ≤ r.K := by
    have hge := ac_ge_mul_exp_of_ae_hasDerivAt hT (y := fun t ↦ r.K - x t 4)
      (a := fun t ↦ r.μb * totalAdultMosquitoes (x t) / r.K) (b := fun t ↦ (r.μA + r.ηA) * x t 4)
      ((ac_const r.K).sub (ac_coord_of_ac hx_ac 4))
      (((continuousOn_const.mul (continuous_totalAdultMosquitoes.comp_continuousOn
        hx_cont)).div_const r.K).integrableOn_Icc)
      ((continuousOn_const.mul (hc_cont 4)).integrableOn_Icc)
      (by filter_upwards [hcd 4] with t ht
          have hK : r.K ≠ 0 := hr.K_pos.ne'
          exact ((hasDerivAt_const t r.K).sub ht).congr_deriv (by
            rw [controlledField_apply_4, totalAdultMosquitoes_apply]; field_simp; ring))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have := hr.μA_nonneg; have := hr.ηA_nonneg; have := (hfive t ht).2.1; positivity)
    have hy0 : 0 ≤ r.K - x 0 4 := by
      rw [hx0]; linarith [((mem_biologicalDomain_iff r x₀).mp hx₀).2.2]
    exact fun t ht ↦ by linarith [(mul_nonneg hy0 (Real.exp_nonneg _)).trans (hge t ht)]
  have hxNm_le : ∀ t ∈ Icc 0 T,
      totalAdultMosquitoes (x t) ≤ max (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm) := by
    rcases (isAdmissibleControl_iff T uMax u).mp hu with ⟨hu_m, hu_box⟩
    have hNm_ac : AbsolutelyContinuousOnInterval (fun t ↦ totalAdultMosquitoes (x t)) 0 T := by
      rw [show (fun t ↦ totalAdultMosquitoes (x t)) = fun t ↦ (x t 5 + x t 6) + x t 7 by
        ext t; simp [totalAdultMosquitoes_apply]]
      exact ((ac_coord_of_ac hx_ac 5).add (ac_coord_of_ac hx_ac 6)).add (ac_coord_of_ac hx_ac 7)
    have hge := ac_ge_mul_exp_of_ae_hasDerivAt hT
      (y := fun t ↦ r.ηA * r.K / r.μm - totalAdultMosquitoes (x t))
      (b := fun t ↦ r.ηA * (r.K - x t 4) + (u t).2 * totalAdultMosquitoes (x t))
      ((ac_const (r.ηA * r.K / r.μm)).sub hNm_ac)
      (integrableOn_const (C := r.μm) (hs := measure_Icc_lt_top.ne))
      (((continuousOn_const.mul (continuousOn_const.sub (hc_cont 4))).integrableOn_Icc).add
        (integrableOn_smul_of_continuousOn_of_ae_bdd huMax0
          (continuous_snd.comp_aestronglyMeasurable hu_m) (ae_norm_u_le_of_admissible hu).2
          (continuous_totalAdultMosquitoes.comp_continuousOn hx_cont)))
      (by filter_upwards [hcd 5, hcd 6, hcd 7] with t h5 h6 h7
          have hs : HasDerivAt (fun s ↦ x s 5 + x s 6 + x s 7) _ t := (h5.add h6).add h7
          rw [show (fun s ↦ x s 5 + x s 6 + x s 7) = fun s ↦ totalAdultMosquitoes (x s) by
            ext s; simp [totalAdultMosquitoes_apply]] at hs
          have hNm_d := hs.congr_deriv (by
            simpa only [totalAdultMosquitoes_apply] using
              totalAdultMosquitoes_controlledField r (x t) (u t))
          have hμm : r.μm ≠ 0 := hr.μm_pos.ne'
          exact ((hasDerivAt_const t (r.ηA * r.K / r.μm)).sub hNm_d).congr_deriv (by
            simp only [totalAdultMosquitoes_apply]; field_simp; ring))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc, hu_box] with t ht hut
          rw [mem_controlBox_iff] at hut
          have hNm_nn : 0 ≤ totalAdultMosquitoes (x t) := by
            rw [totalAdultMosquitoes_apply]
            linarith [(hfive t ht).2.2.1, (hfive t ht).2.2.2.1, (hfive t ht).2.2.2.2]
          exact add_nonneg (mul_nonneg hr.ηA_nonneg (sub_nonneg.mpr (hxA_le t ht)))
            (mul_nonneg hut.2.1 hNm_nn))
    intro t ht
    have hgt := hge t ht
    simp only [hx0, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hgt
    have he_pos : 0 < Real.exp (-(t * r.μm)) := Real.exp_pos _
    have he_le : Real.exp (-(t * r.μm)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hr.μm_pos, ht.1])
    nlinarith [le_max_left (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm),
      le_max_right (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm)]
  intro t ht
  rw [mem_invariantBox_iff]
  refine ⟨fun i ↦ ?_, (hN_bounds t ht).1, (hN_bounds t ht).2, hxA_le t ht, hxNm_le t ht⟩
  fin_cases i
  exacts [hxS t ht, (hfive t ht).1, hxW t ht, hxM t ht, (hfive t ht).2.1,
    (hfive t ht).2.2.1, (hfive t ht).2.2.2.1, (hfive t ht).2.2.2.2]

/-- Strict positivity of any coordinate at `t = 0` is preserved everywhere on `[0, T]` along any
Carathéodory state trajectory starting in `BiologicalDomain r`. -/
theorem stateTrajectory_coord_pos_of_init_pos {r : ZikaRates} (hr : PositiveRates r)
    {T uMax : ℝ} (hT : 0 ≤ T) (huMax0 : 0 ≤ uMax) (huMax1 : uMax ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl T uMax u)
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hx : IsStateTrajectory r T x₀ u x)
    {i : Fin 8} (hi : 0 < x₀ i) :
    ∀ t ∈ Icc 0 T, 0 < x t i := by
  have hbox := isStateTrajectory_mem_invariantBox hr hT huMax0 huMax1 hx₀ hu hx
  rcases (isStateTrajectory_iff r T x₀ u x).mp hx with ⟨hx_ac, hx0, hxN_pos, _⟩
  obtain ⟨hx_cont, _, _, hcd⟩ := stateTrajectory_ae_coord_hasDerivAt hT huMax0 hu hx
  have hc_cont : ∀ j : Fin 8, ContinuousOn (fun t ↦ x t j) (Icc 0 T) :=
    fun j ↦ (coordProj j).continuous.comp_continuousOn hx_cont
  have hdiv_cont : ∀ j : Fin 8, ContinuousOn (fun t ↦ x t j / totalWomen (x t)) (Icc 0 T) :=
    fun j ↦ (hc_cont j).div (continuous_totalWomen.comp_continuousOn hx_cont)
      fun t ht ↦ (hxN_pos t ht).ne'
  have hu2_int := integrableOn_u2_of_admissible hu
  have hu_box := ((isAdmissibleControl_iff T uMax u).mp hu).2
  have hint_c : ∀ c : ℝ, IntegrableOn (fun _ ↦ c) (Icc 0 T) :=
    fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h1u : ∀ {g}, ContinuousOn g (Icc 0 T) →
      IntegrableOn (fun t ↦ (1 - (u t).1) * g t) (Icc 0 T) :=
    fun hg ↦ integrableOn_one_sub_u1_mul huMax1 hu hg
  have hfin_pos : ∀ (j : Fin 8) (a b : ℝ → ℝ), 0 < x₀ j →
      IntegrableOn a (Icc 0 T) → IntegrableOn b (Icc 0 T) →
      (∀ t, controlledField r (x t) (u t) j = -a t * x t j + b t) →
      (∀ t ∈ Icc 0 T, u t ∈ ControlBox uMax → 0 ≤ b t) → ∀ t ∈ Icc 0 T, 0 < x t j :=
    fun j a b hj ha hb hde hbn t ht ↦ by
      have hge := ac_ge_mul_exp_of_ae_hasDerivAt hT (ac_coord_of_ac hx_ac j) ha hb
        (by filter_upwards [hcd j] with s hs; exact hs.congr_deriv (hde s))
        (by filter_upwards [ae_restrict_mem measurableSet_Icc, hu_box] with s hs hus
            exact hbn s hs hus) t ht
      rw [hx0] at hge
      exact lt_of_lt_of_le (mul_pos hj (Real.exp_pos _)) hge
  fin_cases i
  · exact hfin_pos 0
      (fun t ↦ (1 - (u t).1) * (r.φ * r.B * r.βmh * (x t 7 / totalWomen (x t))) +
        ((1 - r.φ) * r.τ₁ + r.μh)) (fun _ ↦ r.Λ) hi
      ((h1u (continuousOn_const.mul (hdiv_cont 7))).add (hint_c _))
      (hint_c _) (fun t ↦ by rw [controlledField_apply_0]; ring) (fun _ _ _ ↦ hr.Λ_pos.le)
  · exact hfin_pos 1 (fun _ ↦ r.τ₂ + r.μh)
      (fun t ↦ (1 - (u t).1) * (r.φ * r.B * r.βmh * (x t 7 / totalWomen (x t)) * x t 0)) hi
      (hint_c _) (h1u ((continuousOn_const.mul (hdiv_cont 7)).mul (hc_cont 0)))
      (fun t ↦ by rw [controlledField_apply_1]; ring) fun t ht hut ↦ by
        rw [mem_controlBox_iff] at hut
        have hnn := ((mem_invariantBox_iff r x₀ (x t)).mp (hbox t ht)).1
        have : 0 ≤ 1 - (u t).1 := by linarith [hut.1.2]
        have := hr.φ_nonneg; have := hr.B_nonneg; have := hr.βmh_nonneg
        have := hnn 0; have := hnn 7; have := (hxN_pos t ht).le; positivity
  · exact hfin_pos 2 (fun _ ↦ r.μh)
      (fun t ↦ (1 - r.φ) * r.τ₁ * x t 0 + (1 - r.ψ) * r.τ₂ * x t 1) hi (hint_c _)
      (((continuousOn_const.mul (hc_cont 0)).add
        (continuousOn_const.mul (hc_cont 1))).integrableOn_Icc)
      (fun t ↦ by rw [controlledField_apply_2]; ring) fun t ht _ ↦ by
        have hnn := ((mem_invariantBox_iff r x₀ (x t)).mp (hbox t ht)).1
        have := sub_nonneg.mpr hr.φ_le_one; have := sub_nonneg.mpr hr.ψ_le_one
        have := hr.τ₁_nonneg; have := hr.τ₂_nonneg; have := hnn 0; have := hnn 1; positivity
  · exact hfin_pos 3 (fun _ ↦ r.μh) (fun t ↦ r.ψ * r.τ₂ * x t 1) hi (hint_c _)
      ((continuousOn_const.mul (hc_cont 1)).integrableOn_Icc)
      (fun t ↦ by rw [controlledField_apply_3]; ring) fun t ht _ ↦ by
        have := hr.ψ_nonneg; have := hr.τ₂_nonneg
        have := ((mem_invariantBox_iff r x₀ (x t)).mp (hbox t ht)).1 1; positivity
  · exact hfin_pos 4 (fun _ ↦ r.μA + r.ηA)
      (fun t ↦ r.μb * (1 - x t 4 / r.K) * (x t 5 + x t 6 + x t 7)) hi (hint_c _)
      (((continuousOn_const.mul (continuousOn_const.sub ((hc_cont 4).div_const r.K))).mul
        (((hc_cont 5).add (hc_cont 6)).add (hc_cont 7))).integrableOn_Icc)
      (fun t ↦ by rw [controlledField_apply_4]; ring) fun t ht _ ↦ by
        have hbm := (mem_invariantBox_iff r x₀ (x t)).mp (hbox t ht)
        have := sub_nonneg.mpr ((div_le_one hr.K_pos).mpr hbm.2.2.2.1)
        have := hr.μb_nonneg; have := hbm.1 5; have := hbm.1 6; have := hbm.1 7; positivity
  · exact hfin_pos 5 (fun t ↦ r.B * r.βhm * (x t 1 / totalWomen (x t)) + r.μm + (u t).2)
      (fun t ↦ r.ηA * x t 4) hi
      (((continuousOn_const.mul (hdiv_cont 1)).add continuousOn_const).integrableOn_Icc.add hu2_int)
      ((continuousOn_const.mul (hc_cont 4)).integrableOn_Icc)
      (fun t ↦ by rw [controlledField_apply_5]; ring) fun t ht _ ↦ by
        have := hr.ηA_nonneg; have := ((mem_invariantBox_iff r x₀ (x t)).mp (hbox t ht)).1 4
        positivity
  · exact hfin_pos 6 (fun t ↦ r.ηm + r.μm + (u t).2)
      (fun t ↦ r.B * r.βhm * (x t 1 / totalWomen (x t)) * x t 5) hi ((hint_c _).add hu2_int)
      (((continuousOn_const.mul (hdiv_cont 1)).mul (hc_cont 5)).integrableOn_Icc)
      (fun t ↦ by rw [controlledField_apply_6]; ring) fun t ht _ ↦ by
        have hnn := ((mem_invariantBox_iff r x₀ (x t)).mp (hbox t ht)).1
        have := hr.B_nonneg; have := hr.βhm_nonneg; have := hnn 1; have := hnn 5
        have := (hxN_pos t ht).le; positivity
  · exact hfin_pos 7 (fun t ↦ r.μm + (u t).2) (fun t ↦ r.ηm * x t 6) hi ((hint_c _).add hu2_int)
      ((continuousOn_const.mul (hc_cont 6)).integrableOn_Icc)
      (fun t ↦ by rw [controlledField_apply_7]; ring) fun t ht _ ↦ by
        have := hr.ηm_nonneg; have := ((mem_invariantBox_iff r x₀ (x t)).mp (hbox t ht)).1 6
        positivity

/-! ### Part 2: Smooth Bump Cutoff and `Dynamics.IsRegularControlField` -/

section BumpCutoff

private def boxNMin (r : ZikaRates) (x₀ : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  min (totalWomen x₀) (r.Λ / r.μh)
private def boxNMax (r : ZikaRates) (x₀ : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  max (totalWomen x₀) (r.Λ / r.μh)
private def boxRMax (r : ZikaRates) (x₀ : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  max (max (totalWomen x₀) (r.Λ / r.μh))
    (max r.K (max (totalAdultMosquitoes x₀) (r.ηA * r.K / r.μm)))

private lemma boxNMin_pos {r : ZikaRates} (hr : PositiveRates r)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r) : 0 < boxNMin r x₀ :=
  lt_min ((mem_biologicalDomain_iff r x₀).mp hx₀).2.1 (div_pos hr.Λ_pos hr.μh_pos)

private lemma boxRMax_pos {r : ZikaRates} {x₀ : EuclideanSpace ℝ (Fin 8)}
    (hx₀ : x₀ ∈ BiologicalDomain r) : 0 < boxRMax r x₀ :=
  ((mem_biologicalDomain_iff r x₀).mp hx₀).2.1.trans_le ((le_max_left _ _).trans (le_max_left _ _))

private def womenBump (r : ZikaRates) (hr : PositiveRates r)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) :
    ContDiffBump ((boxNMin r x₀ + boxNMax r x₀) / 2) where
  rIn := (boxNMax r x₀ - boxNMin r x₀) / 2 + boxNMin r x₀ / 4
  rOut := (boxNMax r x₀ - boxNMin r x₀) / 2 + boxNMin r x₀ / 2
  rIn_pos := by linarith [boxNMin_pos hr hx₀, show boxNMin r x₀ ≤ boxNMax r x₀ from min_le_max]
  rIn_lt_rOut := by linarith [boxNMin_pos hr hx₀]

private def coordBump (r : ZikaRates) (x₀ : EuclideanSpace ℝ (Fin 8))
    (hx₀ : x₀ ∈ BiologicalDomain r) : ContDiffBump (boxRMax r x₀ / 2) where
  rIn := boxRMax r x₀ / 2 + 1
  rOut := boxRMax r x₀ / 2 + 2
  rIn_pos := by linarith [boxRMax_pos hx₀]
  rIn_lt_rOut := by linarith

/-- Smooth compactly supported product bump function equal to `1` on an open neighborhood of
`InvariantBox r x₀` and vanishing whenever `totalWomen x ≤ N_min / 2` or
`‖x‖ > √8 * (R_max + 2)`. -/
def cutoffBump (r : ZikaRates) (hr : PositiveRates r)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r)
    (x : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  womenBump r hr x₀ hx₀ (totalWomen x) * ∏ i : Fin 8, coordBump r x₀ hx₀ (x i)

/-- Smoothly cut-off controlled Zika vector field on `EuclideanSpace ℝ (Fin 8)`. -/
def cutoffField (r : ZikaRates) (hr : PositiveRates r)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) {uMax : ℝ}
    (p : EuclideanSpace ℝ (Fin 8) × (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax)) :
    EuclideanSpace ℝ (Fin 8) :=
  cutoffBump r hr x₀ hx₀ p.1 • controlledField r p.1 (p.2.1.1, p.2.2.1)

lemma cutoffField_def (r : ZikaRates) (hr : PositiveRates r)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) (uMax : ℝ) :
    cutoffField r hr x₀ hx₀ (uMax := uMax) =
      fun p ↦ cutoffBump r hr x₀ hx₀ p.1 • controlledField r p.1 (p.2.1.1, p.2.2.1) := by rfl

@[simp, grind =]
lemma cutoffField_apply (r : ZikaRates) (hr : PositiveRates r)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) {uMax : ℝ}
    (p : EuclideanSpace ℝ (Fin 8) × (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax)) :
    cutoffField r hr x₀ hx₀ p =
      cutoffBump r hr x₀ hx₀ p.1 • controlledField r p.1 (p.2.1.1, p.2.2.1) := by rfl

/-- Smoothly cut-off cost-augmented Zika vector field on `WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ)`,
converting the Lagrange objective into a Mayer terminal-cost problem for Pontryagin's Maximum
Principle. -/
def augmentedCutoffField (r : ZikaRates) (hr : PositiveRates r) (w₁ w₂ w₃ w₄ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) {uMax : ℝ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ) ×
      (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax)) :
    WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ) :=
  WithLp.toLp 2
    (cutoffBump r hr x₀ hx₀ (WithLp.ofLp p.1).1 •
        controlledField r (WithLp.ofLp p.1).1 (p.2.1.1, p.2.2.1),
      cutoffBump r hr x₀ hx₀ (WithLp.ofLp p.1).1 *
          (w₁ * (WithLp.ofLp p.1).1 1 + w₂ * totalAdultMosquitoes (WithLp.ofLp p.1).1) +
        w₃ * p.2.1.1 ^ 2 + w₄ * p.2.2.1 ^ 2)

lemma augmentedCutoffField_def (r : ZikaRates) (hr : PositiveRates r) (w₁ w₂ w₃ w₄ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) (uMax : ℝ) :
    augmentedCutoffField r hr w₁ w₂ w₃ w₄ x₀ hx₀ (uMax := uMax) =
      fun p ↦ WithLp.toLp 2
        (cutoffBump r hr x₀ hx₀ (WithLp.ofLp p.1).1 •
            controlledField r (WithLp.ofLp p.1).1 (p.2.1.1, p.2.2.1),
          cutoffBump r hr x₀ hx₀ (WithLp.ofLp p.1).1 *
              (w₁ * (WithLp.ofLp p.1).1 1 + w₂ * totalAdultMosquitoes (WithLp.ofLp p.1).1) +
            w₃ * p.2.1.1 ^ 2 + w₄ * p.2.2.1 ^ 2) := by rfl

@[simp, grind =]
lemma augmentedCutoffField_apply (r : ZikaRates) (hr : PositiveRates r) (w₁ w₂ w₃ w₄ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) {uMax : ℝ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 8) × ℝ) ×
      (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax)) :
    augmentedCutoffField r hr w₁ w₂ w₃ w₄ x₀ hx₀ p =
      WithLp.toLp 2
        (cutoffBump r hr x₀ hx₀ (WithLp.ofLp p.1).1 •
            controlledField r (WithLp.ofLp p.1).1 (p.2.1.1, p.2.2.1),
          cutoffBump r hr x₀ hx₀ (WithLp.ofLp p.1).1 *
              (w₁ * (WithLp.ofLp p.1).1 1 + w₂ * totalAdultMosquitoes (WithLp.ofLp p.1).1) +
            w₃ * p.2.1.1 ^ 2 + w₄ * p.2.2.1 ^ 2) := by rfl

/-- There exists an open neighborhood `V` of `InvariantBox r x₀` on which `cutoffBump = 1` and
`0 < totalWomen x`. -/
theorem cutoffBump_eq_one_on_open (r : ZikaRates) (hr : PositiveRates r)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) :
    ∃ V : Set (EuclideanSpace ℝ (Fin 8)),
      IsOpen V ∧ InvariantBox r x₀ ⊆ V ∧
        ∀ x ∈ V, cutoffBump r hr x₀ hx₀ x = 1 ∧ 0 < totalWomen x := by
  have hNmin : 0 < boxNMin r x₀ := boxNMin_pos hr hx₀
  let V : Set (EuclideanSpace ℝ (Fin 8)) :=
    {x | boxNMin r x₀ - boxNMin r x₀ / 4 < totalWomen x ∧
      totalWomen x < boxNMax r x₀ + boxNMin r x₀ / 4 ∧
      ∀ i : Fin 8, -1 < x i ∧ x i < boxRMax r x₀ + 1}
  refine ⟨V, ?_, ?_, ?_⟩
  · have h3 : IsOpen {x : EuclideanSpace ℝ (Fin 8) |
        ∀ i : Fin 8, -1 < x i ∧ x i < boxRMax r x₀ + 1} := by
      rw [show {x : EuclideanSpace ℝ (Fin 8) | ∀ i : Fin 8, -1 < x i ∧ x i < boxRMax r x₀ + 1} =
          ⋂ i : Fin 8, {x | -1 < coordProj i x} ∩ {x | coordProj i x < boxRMax r x₀ + 1} by
        ext x; simp [coordProj]]
      exact isOpen_iInter_of_finite fun i ↦
        (isOpen_lt continuous_const (coordProj i).continuous).inter
          (isOpen_lt (coordProj i).continuous continuous_const)
    exact (isOpen_lt continuous_const continuous_totalWomen).inter
      ((isOpen_lt continuous_totalWomen continuous_const).inter h3)
  · intro x hx
    have hmem := (mem_invariantBox_iff r x₀ x).mp hx
    refine ⟨by simp only [boxNMin] at hNmin ⊢; linarith [hmem.2.1],
      by simp only [boxNMin, boxNMax] at hNmin ⊢; linarith [hmem.2.2.1],
      fun i ↦ ⟨by linarith [hmem.1 i],
        by simp only [boxRMax]; linarith [coord_le_of_mem_invariantBox hx i]⟩⟩
  · intro x ⟨hlo, hhi, hci⟩
    refine ⟨?_, by linarith⟩
    have hwb : womenBump r hr x₀ hx₀ (totalWomen x) = 1 :=
      (womenBump r hr x₀ hx₀).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; simp only [womenBump]
        constructor <;> linarith)
    have hcb : ∀ i : Fin 8, coordBump r x₀ hx₀ (x i) = 1 := fun i ↦
      (coordBump r x₀ hx₀).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; simp only [coordBump]
        constructor <;> linarith [(hci i).1, (hci i).2])
    simp only [cutoffBump, hwb, hcb, Finset.prod_const_one, mul_one]

/-- Around every point `x ∈ InvariantBox r x₀`, `cutoffBump` is eventually equal to `1`. -/
theorem cutoffBump_eventuallyEq_one_of_mem_invariantBox {r : ZikaRates} (hr : PositiveRates r)
    {x₀ x : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    (hx : x ∈ InvariantBox r x₀) :
    cutoffBump r hr x₀ hx₀ =ᶠ[𝓝 x] fun _ ↦ 1 := by
  obtain ⟨V, hV_open, hV_sub, hV_eq⟩ := cutoffBump_eq_one_on_open r hr x₀ hx₀
  exact Filter.eventuallyEq_of_mem (hV_open.mem_nhds (hV_sub hx)) fun y hy ↦ (hV_eq y hy).1

/-- Pointwise identity `cutoffBump = 1` on `InvariantBox r x₀`. -/
theorem cutoffBump_eq_one_of_mem_invariantBox {r : ZikaRates} (hr : PositiveRates r)
    {x₀ x : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    (hx : x ∈ InvariantBox r x₀) :
    cutoffBump r hr x₀ hx₀ x = 1 :=
  (cutoffBump_eventuallyEq_one_of_mem_invariantBox hr hx₀ hx).self_of_nhds

private lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using contDiff_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x from
      funext fun x ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_cutoffBump (r : ZikaRates) (hr : PositiveRates r)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (hx₀ : x₀ ∈ BiologicalDomain r) :
    ContDiff ℝ 1 (cutoffBump r hr x₀ hx₀) := by
  have hN : ContDiff ℝ 1 totalWomen := by
    rw [totalWomen_def]
    exact (((coordProj 0).contDiff.add (coordProj 1).contDiff).add
      (coordProj 2).contDiff).add (coordProj 3).contDiff
  exact ((womenBump r hr x₀ hx₀).contDiff.comp hN).mul
    (contDiff_finset_prod (f := fun i (x : EuclideanSpace ℝ (Fin 8)) ↦ coordBump r x₀ hx₀ (x i))
      fun i _ ↦ (coordBump r x₀ hx₀).contDiff.comp (coordProj i).contDiff)

private lemma cutoffBump_eq_zero_of_totalWomen_le {r : ZikaRates} (hr : PositiveRates r)
    {x₀ x : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    (hx : totalWomen x ≤ boxNMin r x₀ / 2) :
    cutoffBump r hr x₀ hx₀ x = 0 := by
  have hwb : womenBump r hr x₀ hx₀ (totalWomen x) = 0 :=
    (womenBump r hr x₀ hx₀).zero_of_le_dist (by
      rw [Real.dist_eq, abs_sub_comm]
      have := le_abs_self ((boxNMin r x₀ + boxNMax r x₀) / 2 - totalWomen x)
      change (boxNMax r x₀ - boxNMin r x₀) / 2 + boxNMin r x₀ / 2 ≤ _; linarith)
  rw [cutoffBump, hwb, zero_mul]

private lemma cutoffBump_eq_zero_of_norm_gt {r : ZikaRates} (hr : PositiveRates r)
    {x₀ x : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    (hx : Real.sqrt 8 * (boxRMax r x₀ + 2) < ‖x‖) :
    cutoffBump r hr x₀ hx₀ x = 0 := by
  have hRpos : 0 < boxRMax r x₀ + 2 := by linarith [boxRMax_pos hx₀]
  have hex : ∃ i : Fin 8, boxRMax r x₀ + 2 < |x i| := by
    by_contra h; push Not at h
    have hsum : ∑ i : Fin 8, ‖x i‖ ^ 2 ≤ 8 * (boxRMax r x₀ + 2) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x i), h i]
        : ∑ i : Fin 8, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 8, (boxRMax r x₀ + 2) ^ 2).trans_eq (by norm_num)
    have hle : ‖x‖ ≤ Real.sqrt 8 * (boxRMax r x₀ + 2) := by
      rw [EuclideanSpace.norm_eq]
      exact (Real.sqrt_le_sqrt hsum).trans_eq
        (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hRpos.le])
    linarith
  obtain ⟨i, hi⟩ := hex
  have hcb : coordBump r x₀ hx₀ (x i) = 0 :=
    (coordBump r x₀ hx₀).zero_of_le_dist (by
      rw [Real.dist_eq]; change boxRMax r x₀ / 2 + 2 ≤ |x i - boxRMax r x₀ / 2|
      rcases le_or_gt 0 (x i) with hxi | hxi
      · rw [abs_of_nonneg hxi] at hi
        rw [abs_of_nonneg (by linarith [boxRMax_pos hx₀])]; linarith
      · rw [abs_of_neg hxi] at hi
        rw [abs_of_neg (by linarith [boxRMax_pos hx₀])]; linarith [boxRMax_pos hx₀])
  rw [cutoffBump, Finset.prod_eq_zero (Finset.mem_univ i) hcb, mul_zero]

private lemma contDiff_cutoffBump_smul {r : ZikaRates} (hr : PositiveRates r)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 8) → F}
    (hg : ∀ x, totalWomen x ≠ 0 → ContDiffAt ℝ 1 g x) :
    ContDiff ℝ 1 (fun x ↦ cutoffBump r hr x₀ hx₀ x • g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hNmin : 0 < boxNMin r x₀ := boxNMin_pos hr hx₀
  rcases lt_or_ge (boxNMin r x₀ / 3) (totalWomen x) with hgt | hle
  · exact (contDiff_cutoffBump r hr x₀ hx₀).contDiffAt.smul (hg x (by linarith))
  · have heq : (fun y ↦ cutoffBump r hr x₀ hx₀ y • g y) =ᶠ[𝓝 x] fun _ ↦ (0 : F) :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_totalWomen continuous_const).mem_nhds
        (show totalWomen x < boxNMin r x₀ / 2 by linarith)) fun y hy ↦ by
          rw [cutoffBump_eq_zero_of_totalWomen_le hr hx₀ (le_of_lt hy), zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq

private lemma exists_bounds_of_contDiff_cutoff_vanish {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {R : ℝ} {φ : EuclideanSpace ℝ (Fin 8) → F}
    (hφ : ContDiff ℝ 1 φ) (hvan : ∀ x, R < ‖x‖ → φ x = 0) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ x, ‖φ x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ φ x‖ ≤ L) := by
  have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 8)) R
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨L₀, hL₀⟩ :=
    hK.exists_bound_of_continuousOn (hφ.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max M₀ 0, max L₀ 0, le_max_right _ _, le_max_right _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : ‖x‖ ≤ R
    · exact (hM₀ x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)).trans
        (le_max_left _ _)
    · rw [hvan x (lt_of_not_ge hx), norm_zero]; exact le_max_right _ _
  · by_cases hx : ‖x‖ ≤ R
    · exact (hL₀ x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)).trans
        (le_max_left _ _)
    · have heq : φ =ᶠ[𝓝 x] fun _ ↦ (0 : F) := Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)) hvan
      rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _

private lemma exists_isRegularControlField_affine {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {uMax R Mc : ℝ}
    {f : F × (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax) → F}
    (pr : F →L[ℝ] EuclideanSpace ℝ (Fin 8))
    {g₀ g₁ g₂ : EuclideanSpace ℝ (Fin 8) → F} {cu : Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax → F}
    (hg₀ : ContDiff ℝ 1 g₀) (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂)
    (hvan₀ : ∀ x, R < ‖x‖ → g₀ x = 0) (hvan₁ : ∀ x, R < ‖x‖ → g₁ x = 0)
    (hvan₂ : ∀ x, R < ‖x‖ → g₂ x = 0)
    (hMc : 0 ≤ Mc) (hcu_cont : Continuous cu) (hcu_norm : ∀ u, ‖cu u‖ ≤ Mc)
    (hdecomp : ∀ z u, f (z, u) = g₀ (pr z) + u.1.1 • g₁ (pr z) + u.2.1 • g₂ (pr z) + cu u) :
    ∃ M L : ℝ, Dynamics.IsRegularControlField f M L := by
  obtain ⟨M₀, L₀, hM₀, hL₀, hφ₀, hd₀⟩ := exists_bounds_of_contDiff_cutoff_vanish hg₀ hvan₀
  obtain ⟨M₁, L₁, hM₁, hL₁, hφ₁, hd₁⟩ := exists_bounds_of_contDiff_cutoff_vanish hg₁ hvan₁
  obtain ⟨M₂, L₂, hM₂, hL₂, hφ₂, hd₂⟩ := exists_bounds_of_contDiff_cutoff_vanish hg₂ hvan₂
  have hfderiv : ∀ z u, fderiv ℝ (fun w ↦ f (w, u)) z =
      (fderiv ℝ g₀ (pr z)).comp pr + u.1.1 • ((fderiv ℝ g₁ (pr z)).comp pr) +
        u.2.1 • ((fderiv ℝ g₂ (pr z)).comp pr) := fun z u ↦ by
    rw [show (fun w ↦ f (w, u)) = fun w ↦ g₀ (pr w) + u.1.1 • g₁ (pr w) +
        u.2.1 • g₂ (pr w) + cu u from funext fun w ↦ hdecomp w u]
    have hd : HasFDerivAt (fun w ↦ g₀ (pr w) + u.1.1 • g₁ (pr w) + u.2.1 • g₂ (pr w) + cu u)
        ((fderiv ℝ g₀ (pr z)).comp pr + u.1.1 • ((fderiv ℝ g₁ (pr z)).comp pr) +
          u.2.1 • ((fderiv ℝ g₂ (pr z)).comp pr) + 0) z :=
      ((((hg₀.differentiable one_ne_zero (pr z)).hasFDerivAt.comp z pr.hasFDerivAt).add
        (((hg₁.differentiable one_ne_zero (pr z)).hasFDerivAt.comp z pr.hasFDerivAt).const_smul
          u.1.1)).add
        (((hg₂.differentiable one_ne_zero (pr z)).hasFDerivAt.comp z pr.hasFDerivAt).const_smul
          u.2.1)).add (hasFDerivAt_const (cu u) z)
    simpa only [add_zero] using hd.fderiv
  set U := max uMax 0; have hU_nn : 0 ≤ U := le_max_right _ _
  have hu_abs : ∀ u : Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax, |u.1.1| ≤ U ∧ |u.2.1| ≤ U := fun u ↦
    ⟨by rw [abs_of_nonneg u.1.2.1]; exact u.1.2.2.trans (le_max_left _ _),
      by rw [abs_of_nonneg u.2.2.1]; exact u.2.2.2.trans (le_max_left _ _)⟩
  set P := ‖pr‖; have hP_nn : 0 ≤ P := norm_nonneg _
  have hp1 : Continuous (fun p : F × (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax) ↦ pr p.1) :=
    pr.continuous.comp continuous_fst
  refine ⟨M₀ + U * M₁ + U * M₂ + Mc, (L₀ + U * L₁ + U * L₂) * P, ?_⟩
  rw [Dynamics.isRegularControlField_iff]
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show f = fun p ↦ g₀ (pr p.1) + p.2.1.1 • g₁ (pr p.1) + p.2.2.1 • g₂ (pr p.1) + cu p.2 from
      funext fun ⟨z, u⟩ ↦ hdecomp z u]
    exact (((hg₀.continuous.comp hp1).add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).smul
        (hg₁.continuous.comp hp1))).add
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
        (hg₂.continuous.comp hp1))).add (hcu_cont.comp continuous_snd)
  · intro u
    rw [show (fun w ↦ f (w, u)) = fun w ↦ g₀ (pr w) + u.1.1 • g₁ (pr w) +
        u.2.1 • g₂ (pr w) + cu u from funext fun w ↦ hdecomp w u]
    exact (((hg₀.comp pr.contDiff).add ((hg₁.comp pr.contDiff).const_smul u.1.1)).add
      ((hg₂.comp pr.contDiff).const_smul u.2.1)).add contDiff_const
  · rw [show (fun p : F × (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax) ↦
        fderiv ℝ (fun w ↦ f (w, p.2)) p.1) =
        fun p ↦ (fderiv ℝ g₀ (pr p.1)).comp pr + p.2.1.1 • ((fderiv ℝ g₁ (pr p.1)).comp pr) +
          p.2.2.1 • ((fderiv ℝ g₂ (pr p.1)).comp pr) from funext fun ⟨z, u⟩ ↦ hfderiv z u]
    have hcomp : Continuous (fun A : EuclideanSpace ℝ (Fin 8) →L[ℝ] F ↦ A.comp pr) :=
      ((ContinuousLinearMap.compL ℝ F (EuclideanSpace ℝ (Fin 8)) F).flip pr).continuous
    have hc : ∀ {g : EuclideanSpace ℝ (Fin 8) → F}, ContDiff ℝ 1 g →
        Continuous (fun p : F × (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax) ↦
          (fderiv ℝ g (pr p.1)).comp pr) :=
      fun hg ↦ hcomp.comp ((hg.continuous_fderiv one_ne_zero).comp hp1)
    exact ((hc hg₀).add ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).smul
      (hc hg₁))).add ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
        (hc hg₂))
  · intro z u; rw [hdecomp z u]
    have h1 := norm_add_le (g₀ (pr z) + u.1.1 • g₁ (pr z) + u.2.1 • g₂ (pr z)) (cu u)
    have h2 := norm_add_le (g₀ (pr z) + u.1.1 • g₁ (pr z)) (u.2.1 • g₂ (pr z))
    have h3 := norm_add_le (g₀ (pr z)) (u.1.1 • g₁ (pr z))
    simp only [norm_smul, Real.norm_eq_abs] at h2 h3
    have := mul_le_mul (hu_abs u).1 (hφ₁ (pr z)) (norm_nonneg _) hU_nn
    have := mul_le_mul (hu_abs u).2 (hφ₂ (pr z)) (norm_nonneg _) hU_nn
    linarith [hφ₀ (pr z), hcu_norm u]
  · intro z u; rw [hfderiv z u]
    have hc0 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g₀ (pr z)) pr).trans
      (mul_le_mul_of_nonneg_right (hd₀ _) hP_nn)
    have hc1 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g₁ (pr z)) pr).trans
      (mul_le_mul_of_nonneg_right (hd₁ _) hP_nn)
    have hc2 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g₂ (pr z)) pr).trans
      (mul_le_mul_of_nonneg_right (hd₂ _) hP_nn)
    have h1 := norm_add_le ((fderiv ℝ g₀ (pr z)).comp pr +
      u.1.1 • ((fderiv ℝ g₁ (pr z)).comp pr)) (u.2.1 • ((fderiv ℝ g₂ (pr z)).comp pr))
    have h2 := norm_add_le ((fderiv ℝ g₀ (pr z)).comp pr) (u.1.1 • ((fderiv ℝ g₁ (pr z)).comp pr))
    simp only [norm_smul, Real.norm_eq_abs] at h1 h2
    have := mul_le_mul (hu_abs u).1 hc1 (norm_nonneg _) hU_nn
    have := mul_le_mul (hu_abs u).2 hc2 (norm_nonneg _) hU_nn
    nlinarith

/-- The smoothly cut-off controlled Zika vector field `cutoffField` satisfies
`Dynamics.IsRegularControlField` for some uniform bounds `M, L ≥ 0`. -/
theorem exists_isRegularControlField_cutoffField {r : ZikaRates} (hr : PositiveRates r)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r) {uMax : ℝ} :
    ∃ M L : ℝ, Dynamics.IsRegularControlField (cutoffField r hr x₀ hx₀ (uMax := uMax)) M L := by
  have hvan : ∀ (v : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)) x,
      Real.sqrt 8 * (boxRMax r x₀ + 2) < ‖x‖ → cutoffBump r hr x₀ hx₀ x • v x = 0 :=
    fun _ x hx ↦ by rw [cutoffBump_eq_zero_of_norm_gt hr hx₀ hx, zero_smul]
  refine exists_isRegularControlField_affine (ContinuousLinearMap.id ℝ _)
    (R := Real.sqrt 8 * (boxRMax r x₀ + 2))
    (g₀ := fun x ↦ cutoffBump r hr x₀ hx₀ x • driftField r x)
    (g₁ := fun x ↦ cutoffBump r hr x₀ hx₀ x • controlField₁ r x)
    (g₂ := fun x ↦ cutoffBump r hr x₀ hx₀ x • controlField₂ x)
    (cu := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 8)))
    (contDiff_cutoffBump_smul hr hx₀ fun _ hx ↦ contDiffAt_driftField hx)
    (contDiff_cutoffBump_smul hr hx₀ fun _ hx ↦ contDiffAt_controlField₁ hx)
    (contDiff_cutoffBump_smul hr hx₀ fun _ _ ↦ contDiff_controlField₂.contDiffAt)
    (hvan _) (hvan _) (hvan _) (le_refl 0) continuous_const
    (fun _ ↦ by simp only [norm_zero, le_refl]) fun x u ↦ ?_
  rw [cutoffField_apply, controlledField_eq_affine, smul_add, smul_add,
    smul_comm (cutoffBump r hr x₀ hx₀ x) u.1.1, smul_comm (cutoffBump r hr x₀ hx₀ x) u.2.1]
  simp only [ContinuousLinearMap.id_apply, add_zero]

/-- The smoothly cut-off cost-augmented Zika vector field `augmentedCutoffField` satisfies
`Dynamics.IsRegularControlField` for some uniform bounds `M, L ≥ 0`. -/
theorem exists_isRegularControlField_augmentedCutoffField {r : ZikaRates} (hr : PositiveRates r)
    (w₁ w₂ w₃ w₄ : ℝ) {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r) {uMax : ℝ} :
    ∃ M L : ℝ, Dynamics.IsRegularControlField
      (augmentedCutoffField r hr w₁ w₂ w₃ w₄ x₀ hx₀ (uMax := uMax)) M L := by
  let E := EuclideanSpace ℝ (Fin 8); let Z := WithLp 2 (E × ℝ)
  let emb : (E × ℝ) ≃L[ℝ] Z := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
  have hh_cd : ContDiff ℝ 1 (fun x : E ↦
      cutoffBump r hr x₀ hx₀ x * (w₁ * x 1 + w₂ * totalAdultMosquitoes x)) := by
    have hNm : ContDiff ℝ 1 totalAdultMosquitoes := by
      rw [totalAdultMosquitoes_def]
      exact ((coordProj 5).contDiff.add (coordProj 6).contDiff).add (coordProj 7).contDiff
    exact (contDiff_cutoffBump r hr x₀ hx₀).mul
      ((contDiff_const.mul (coordProj 1).contDiff).add (contDiff_const.mul hNm))
  set U := max uMax 0
  refine exists_isRegularControlField_affine (WithLp.fstL 2 ℝ E ℝ)
    (R := Real.sqrt 8 * (boxRMax r x₀ + 2))
    (g₀ := fun x ↦ WithLp.toLp 2 (cutoffBump r hr x₀ hx₀ x • driftField r x,
      cutoffBump r hr x₀ hx₀ x * (w₁ * x 1 + w₂ * totalAdultMosquitoes x)))
    (g₁ := fun x ↦ WithLp.toLp 2 (cutoffBump r hr x₀ hx₀ x • controlField₁ r x, 0))
    (g₂ := fun x ↦ WithLp.toLp 2 (cutoffBump r hr x₀ hx₀ x • controlField₂ x, 0))
    (cu := fun u ↦ WithLp.toLp 2 (0, w₃ * u.1.1 ^ 2 + w₄ * u.2.1 ^ 2))
    (emb.contDiff.comp ((contDiff_cutoffBump_smul hr hx₀ fun _ hx ↦
      contDiffAt_driftField hx).prodMk hh_cd))
    (emb.contDiff.comp ((contDiff_cutoffBump_smul hr hx₀ fun _ hx ↦
      contDiffAt_controlField₁ hx).prodMk contDiff_const))
    (emb.contDiff.comp ((contDiff_cutoffBump_smul hr hx₀ fun _ _ ↦
      contDiff_controlField₂.contDiffAt).prodMk contDiff_const))
    (fun x hx ↦ by simp only [cutoffBump_eq_zero_of_norm_gt hr hx₀ hx, zero_smul, zero_mul]; rfl)
    (fun x hx ↦ by simp only [cutoffBump_eq_zero_of_norm_gt hr hx₀ hx, zero_smul]; rfl)
    (fun x hx ↦ by simp only [cutoffBump_eq_zero_of_norm_gt hr hx₀ hx, zero_smul]; rfl)
    (Mc := (|w₃| + |w₄|) * U ^ 2) (by positivity)
    (emb.continuous.comp (continuous_const.prodMk
      ((continuous_const.mul ((continuous_subtype_val.comp continuous_fst).pow 2)).add
        (continuous_const.mul ((continuous_subtype_val.comp continuous_snd).pow 2)))))
    (fun u ↦ by
      have hnorm : ‖(WithLp.toLp 2 ((0 : E), w₃ * u.1.1 ^ 2 + w₄ * u.2.1 ^ 2) : Z)‖ =
          |w₃ * u.1.1 ^ 2 + w₄ * u.2.1 ^ 2| := by
        rw [WithLp.prod_norm_eq_of_L2]
        change Real.sqrt (‖(0 : E)‖ ^ 2 + ‖w₃ * u.1.1 ^ 2 + w₄ * u.2.1 ^ 2‖ ^ 2) = _
        rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]
        exact Real.sqrt_sq_eq_abs _
      rw [hnorm]
      have h1 : |u.1.1| ≤ U := by rw [abs_of_nonneg u.1.2.1]; exact u.1.2.2.trans (le_max_left _ _)
      have h2 : |u.2.1| ≤ U := by rw [abs_of_nonneg u.2.2.1]; exact u.2.2.2.trans (le_max_left _ _)
      have hle : |w₃ * u.1.1 ^ 2 + w₄ * u.2.1 ^ 2| ≤ |w₃| * |u.1.1| ^ 2 + |w₄| * |u.2.1| ^ 2 :=
        (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_pow])
      have : |u.1.1| ^ 2 ≤ U ^ 2 := (by nlinarith [abs_nonneg u.1.1])
      have : |u.2.1| ^ 2 ≤ U ^ 2 := (by nlinarith [abs_nonneg u.2.1])
      nlinarith [abs_nonneg w₃, abs_nonneg w₄]) fun z u ↦ ?_
  rw [augmentedCutoffField_apply, controlledField_eq_affine]; apply WithLp.ofLp_injective
  let y := (WithLp.ofLp z).1; let b := cutoffBump r hr x₀ hx₀ y
  refine Prod.ext ?_ ?_
  · change b • (driftField r y + u.1.1 • controlField₁ r y + u.2.1 • controlField₂ y) =
      b • driftField r y + u.1.1 • (b • controlField₁ r y) + u.2.1 • (b • controlField₂ y) + 0
    rw [add_zero, smul_add, smul_add, smul_comm b u.1.1, smul_comm b u.2.1]
  · change b * (w₁ * y 1 + w₂ * totalAdultMosquitoes y) + w₃ * u.1.1 ^ 2 + w₄ * u.2.1 ^ 2 =
      b * (w₁ * y 1 + w₂ * totalAdultMosquitoes y) + u.1.1 * 0 + u.2.1 * 0 +
        (w₃ * u.1.1 ^ 2 + w₄ * u.2.1 ^ 2)
    ring

end BumpCutoff

/-! ### Part 3: Control Lifting, Exit-Time Equivalence, and Global Existence/Uniqueness -/

/-- Lift an admissible `[0, uMax]²`-valued control to a `Dynamics.EkelandControl` by continuous
box projection onto `Icc 0 uMax × Icc 0 uMax`. -/
def toEkelandControl {tf uMax : ℝ} (huMax : 0 ≤ uMax) (u : ℝ → ℝ × ℝ)
    (hu : IsAdmissibleControl tf uMax u) :
    Dynamics.EkelandControl 0 tf (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax) :=
  Dynamics.EkelandControl.mk
    (fun t ↦ (Set.projIcc (0 : ℝ) uMax huMax (u t).1, Set.projIcc (0 : ℝ) uMax huMax (u t).2))
    (((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd)).comp_aestronglyMeasurable
      ((isAdmissibleControl_iff tf uMax u).mp hu).1)

/-- The representative of `toEkelandControl huMax u hu` agrees with `u` a.e. on `[0, tf]`. -/
theorem toEkelandControl_rep_ae {tf uMax : ℝ} (huMax : 0 ≤ uMax) {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleControl tf uMax u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      (((toEkelandControl huMax u hu).rep t).1.1,
        ((toEkelandControl huMax u hu).rep t).2.1) = u t := by
  rcases (isAdmissibleControl_iff tf uMax u).mp hu with ⟨hu_m, hu_box⟩
  have hrep := Dynamics.EkelandControl.rep_mk_ae (a := (0 : ℝ)) (b := tf)
    (fun t ↦ (Set.projIcc (0 : ℝ) uMax huMax (u t).1, Set.projIcc (0 : ℝ) uMax huMax (u t).2))
    (((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd)).comp_aestronglyMeasurable hu_m)
  filter_upwards [hrep, hu_box] with t ht hbox
  rw [mem_controlBox_iff] at hbox
  exact Prod.ext
    (by simpa only [toEkelandControl, Set.projIcc_of_mem huMax hbox.1] using
      congrArg (fun p : Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax ↦ p.1.1) ht)
    (by simpa only [toEkelandControl, Set.projIcc_of_mem huMax hbox.2] using
      congrArg (fun p : Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax ↦ p.2.1) ht)

/-- The coerced representative of any `Dynamics.EkelandControl` in `[0, uMax]²` satisfies
`IsAdmissibleControl`. -/
theorem ekelandControl_rep_isAdmissibleControl {tf uMax : ℝ}
    (u : Dynamics.EkelandControl 0 tf (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax)) :
    IsAdmissibleControl tf uMax (fun t ↦ ((u.rep t).1.1, (u.rep t).2.1)) := by
  rw [isAdmissibleControl_iff]
  refine ⟨((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp_aestronglyMeasurable
      u.aestronglyMeasurable_rep,
    Eventually.of_forall fun t ↦ (mem_controlBox_iff uMax _).mpr ⟨(u.rep t).1.2, (u.rep t).2.2⟩⟩

/-- **Exit-time theorem**: any trajectory of the cut-off vector field `cutoffField` starting in
`BiologicalDomain r` under an Ekeland control with `0 ≤ uMax ≤ 1` stays inside `InvariantBox r x₀`
for all `t ∈ [0, tf]`. -/
theorem cutoffTraj_mem_invariantBox {r : ZikaRates} (hr : PositiveRates r)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {tf uMax M L : ℝ} (htf : 0 ≤ tf) (huMax0 : 0 ≤ uMax) (huMax1 : uMax ≤ 1)
    (hf : Dynamics.IsRegularControlField (cutoffField r hr x₀ hx₀ (uMax := uMax)) M L)
    (u : Dynamics.EkelandControl 0 tf (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax)) :
    ∀ t ∈ Icc 0 tf, Dynamics.controlTraj hf htf x₀ u t ∈ InvariantBox r x₀ := by
  let y := Dynamics.controlTraj hf htf x₀ u
  let uRaw : ℝ → ℝ × ℝ := fun t ↦ ((u.rep t).1.1, (u.rep t).2.1)
  have hu_adm : IsAdmissibleControl tf uMax uRaw := ekelandControl_rep_isAdmissibleControl u
  obtain ⟨V, hV_open, hV_sub, hV_eq⟩ := cutoffBump_eq_one_on_open r hr x₀ hx₀
  have hy_cont : ContinuousOn y (Icc 0 tf) := Dynamics.continuousOn_controlTraj hf htf x₀ u
  have hy_ac : AbsolutelyContinuousOnInterval y 0 tf :=
    Dynamics.absolutelyContinuousOnInterval_controlTraj hf htf x₀ u
  have hy0 : y 0 = x₀ := Dynamics.controlTraj_initial hf htf x₀ u
  have hy_int : ∀ t ∈ Icc 0 tf,
      y t = x₀ + ∫ s in (0 : ℝ)..t, cutoffField r hr x₀ hx₀ (y s, u.rep s) :=
    Dynamics.controlTraj_eq_add_intervalIntegral hf htf x₀ u
  let A : Set (Icc (0 : ℝ) tf) := {t | ∀ s ∈ Icc 0 (t : ℝ), y s ∈ InvariantBox r x₀}
  have h0A : (⟨0, left_mem_Icc.mpr htf⟩ : Icc (0 : ℝ) tf) ∈ A := fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1, hy0]; exact init_mem_invariantBox hx₀
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro t₀ ht₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp
      (hV_open.preimage (continuousOn_iff_continuous_domRestrict.mp hy_cont))
      t₀ (hV_sub (ht₀ t₀ (right_mem_Icc.mpr t₀.2.1)))
    refine ⟨{t : Icc (0 : ℝ) tf | (t : ℝ) < (t₀ : ℝ) + δ}, fun t₁ ht₁ ↦ ?_,
      isOpen_lt continuous_subtype_val continuous_const,
      by change (t₀ : ℝ) < (t₀ : ℝ) + δ; linarith⟩
    change (t₁ : ℝ) < (t₀ : ℝ) + δ at ht₁
    by_cases hle : (t₁ : ℝ) ≤ (t₀ : ℝ)
    · exact fun s hs ↦ ht₀ s ⟨hs.1, hs.2.trans hle⟩
    · push Not at hle
      have hV_all : ∀ s ∈ Icc 0 (t₁ : ℝ), y s ∈ V := fun s hs ↦ by
        by_cases hs0 : s ≤ (t₀ : ℝ)
        · exact hV_sub (ht₀ s ⟨hs.1, hs0⟩)
        · push Not at hs0
          exact hδ_ball (show dist (⟨s, ⟨hs.1, hs.2.trans t₁.2.2⟩⟩ : Icc (0 : ℝ) tf) t₀ < δ by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs0)]; linarith [hs.2])
      have hsub_t1 : Icc 0 (t₁ : ℝ) ⊆ Icc 0 tf := Icc_subset_Icc_right t₁.2.2
      have hu_t1 : IsAdmissibleControl (t₁ : ℝ) uMax uRaw := by
        rw [isAdmissibleControl_iff] at hu_adm ⊢
        exact ⟨hu_adm.1.mono_measure (Measure.restrict_mono hsub_t1 le_rfl),
          ae_restrict_of_ae_restrict_of_subset hsub_t1 hu_adm.2⟩
      have hy_t1 : IsStateTrajectory r (t₁ : ℝ) x₀ uRaw y := by
        rw [isStateTrajectory_iff]
        refine ⟨hy_ac.mono (by rw [uIcc_of_le t₁.2.1, uIcc_of_le htf]; exact hsub_t1), hy0,
          fun s hs ↦ (hV_eq (y s) (hV_all s hs)).2, fun t ht ↦ ?_⟩
        rw [hy_int t (hsub_t1 ht)]; congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        rw [cutoffField_apply, (hV_eq (y s) (hV_all s ⟨hs.1, hs.2.trans ht.2⟩)).1, one_smul]
      exact isStateTrajectory_mem_invariantBox hr t₁.2.1 huMax0 huMax1 hx₀ hu_t1 hy_t1
  have hA_closed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro t₀ ht₀
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall] at ht₀
    obtain ⟨s, hs, hys⟩ := ht₀
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · exact ⟨{t : Icc (0 : ℝ) tf | s < (t : ℝ)},
        fun t ht hmem ↦ hys (hmem s ⟨hs.1, le_of_lt ht⟩),
        isOpen_lt continuous_const continuous_subtype_val, hlt⟩
    · exact ⟨(fun t : Icc (0 : ℝ) tf ↦ y t) ⁻¹' (InvariantBox r x₀)ᶜ,
        fun t ht hmem ↦ ht (hmem t (right_mem_Icc.mpr t.2.1)),
        (isClosed_invariantBox r x₀).isOpen_compl.preimage
          (continuousOn_iff_continuous_domRestrict.mp hy_cont), hys⟩
  have : ConnectedSpace (Icc (0 : ℝ) tf) := Subtype.connectedSpace (isConnected_Icc htf)
  have hA_univ : A = Set.univ :=
    IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨⟨0, left_mem_Icc.mpr htf⟩, h0A⟩
  intro t ht
  exact (show (⟨t, ht⟩ : Icc (0 : ℝ) tf) ∈ A by rw [hA_univ]; trivial) t (right_mem_Icc.mpr ht.1)

/-- For the cost-augmented cut-off trajectory starting at `(x₀, 0)`, the state component stays in
`InvariantBox r x₀`, solves the exact un-cutoff Zika ODE (`IsStateTrajectory`), and the cost
component at `tf` equals `objectiveFunctional`. -/
theorem augmentedCutoffTraj_fst_eq_and_snd_eq {r : ZikaRates} (hr : PositiveRates r)
    {w₁ w₂ w₃ w₄ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {tf uMax M L : ℝ} (htf : 0 ≤ tf) (huMax0 : 0 ≤ uMax) (huMax1 : uMax ≤ 1)
    (hf_aug : Dynamics.IsRegularControlField
      (augmentedCutoffField r hr w₁ w₂ w₃ w₄ x₀ hx₀ (uMax := uMax)) M L)
    (u : Dynamics.EkelandControl 0 tf (Icc (0 : ℝ) uMax × Icc (0 : ℝ) uMax)) :
    (∀ t ∈ Icc 0 tf,
      (WithLp.ofLp (Dynamics.controlTraj hf_aug htf (WithLp.toLp 2 (x₀, (0 : ℝ))) u t)).1 ∈
        InvariantBox r x₀) ∧
    IsStateTrajectory r tf x₀ (fun t ↦ ((u.rep t).1.1, (u.rep t).2.1))
      (fun t ↦
        (WithLp.ofLp (Dynamics.controlTraj hf_aug htf (WithLp.toLp 2 (x₀, (0 : ℝ))) u t)).1) ∧
    (WithLp.ofLp (Dynamics.controlTraj hf_aug htf (WithLp.toLp 2 (x₀, (0 : ℝ))) u tf)).2 =
      objectiveFunctional w₁ w₂ w₃ w₄ tf
        (fun t ↦
          (WithLp.ofLp (Dynamics.controlTraj hf_aug htf (WithLp.toLp 2 (x₀, (0 : ℝ))) u t)).1)
        (fun t ↦ ((u.rep t).1.1, (u.rep t).2.1)) := by
  let z := Dynamics.controlTraj hf_aug htf (WithLp.toLp 2 (x₀, (0 : ℝ))) u
  let pr₁ := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 8)) ℝ
  let pr₂ := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 8)) ℝ
  let x : ℝ → EuclideanSpace ℝ (Fin 8) := fun t ↦ (WithLp.ofLp (z t)).1
  let uRaw : ℝ → ℝ × ℝ := fun t ↦ ((u.rep t).1.1, (u.rep t).2.1)
  have hz_cont := Dynamics.continuousOn_controlTraj hf_aug htf (WithLp.toLp 2 (x₀, (0 : ℝ))) u
  have hz_ac :=
    Dynamics.absolutelyContinuousOnInterval_controlTraj hf_aug htf (WithLp.toLp 2 (x₀, (0 : ℝ))) u
  have hz_int := Dynamics.controlTraj_eq_add_intervalIntegral hf_aug htf (WithLp.toLp 2 (x₀, 0)) u
  have hf_int :=
    (hf_aug.isCaratheodoryLipschitzOn_control htf u.aestronglyMeasurable_rep).integrableOn_comp
      hz_cont
  have hx_int_cut : ∀ t ∈ Icc 0 tf,
      x t = x₀ + ∫ s in (0 : ℝ)..t, cutoffField r hr x₀ hx₀ (x s, u.rep s) := fun t ht ↦ by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right ht.2))
    have hproj := congrArg pr₁ (hz_int t ht)
    rwa [map_add, ← pr₁.intervalIntegral_comp_comm hi] at hproj
  obtain ⟨M', L', hf⟩ := exists_isRegularControlField_cutoffField hr hx₀ (uMax := uMax)
  have hx_eq : EqOn x (Dynamics.controlTraj hf htf x₀ u) (Icc 0 tf) :=
    Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf htf
      (pr₁.continuous.comp_continuousOn hz_cont) hx_int_cut
  have hx_box : ∀ t ∈ Icc 0 tf, x t ∈ InvariantBox r x₀ := fun t ht ↦ by
    rw [hx_eq ht]; exact cutoffTraj_mem_invariantBox hr hx₀ htf huMax0 huMax1 hf u t ht
  refine ⟨hx_box, ?_, ?_⟩
  · change IsStateTrajectory r tf x₀ uRaw x
    have hz0 : z 0 = WithLp.toLp 2 (x₀, (0 : ℝ)) :=
      Dynamics.controlTraj_initial hf_aug htf (WithLp.toLp 2 (x₀, (0 : ℝ))) u
    rw [isStateTrajectory_iff]
    refine ⟨hz_ac.comp_of_contDiffAt (φ := pr₁) fun _ _ ↦ pr₁.contDiff.contDiffAt,
      by simp [x, hz0], fun t ht ↦ ((mem_biologicalDomain_iff r (x t)).mp
        (invariantBox_subset_biologicalDomain hr hx₀ (hx_box t ht))).2.1, fun t ht ↦ ?_⟩
    rw [hx_int_cut t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [cutoffField_apply,
      cutoffBump_eq_one_of_mem_invariantBox hr hx₀ (hx_box s ⟨hs.1, hs.2.trans ht.2⟩), one_smul]
  · change (WithLp.ofLp (z tf)).2 = objectiveFunctional w₁ w₂ w₃ w₄ tf x uRaw
    have hproj := congrArg pr₂ (hz_int tf (right_mem_Icc.mpr htf))
    rw [map_add, ← pr₂.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htf).mpr hf_int)] at hproj
    have hproj' : (WithLp.ofLp (z tf)).2 = 0 + ∫ s in (0 : ℝ)..tf,
        (cutoffBump r hr x₀ hx₀ (x s) * (w₁ * x s 1 + w₂ * totalAdultMosquitoes (x s)) +
          w₃ * (u.rep s).1.1 ^ 2 + w₄ * (u.rep s).2.1 ^ 2) := hproj
    rw [zero_add] at hproj'; rw [hproj', objectiveFunctional_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le htf] at hs
    rw [cutoffBump_eq_one_of_mem_invariantBox hr hx₀ (hx_box s hs), one_mul, runningCost_apply]

private lemma intervalIntegral_cutoffField_eq_controlledField {r : ZikaRates} (hr : PositiveRates r)
    {tf uMax : ℝ} (huMax0 : 0 ≤ uMax) {x₀ : EuclideanSpace ℝ (Fin 8)}
    (hx₀ : x₀ ∈ BiologicalDomain r) {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl tf uMax u)
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hx_box : ∀ t ∈ Icc 0 tf, x t ∈ InvariantBox r x₀)
    {t : ℝ} (ht : t ∈ Icc 0 tf) :
    (∫ s in (0 : ℝ)..t, cutoffField r hr x₀ hx₀ (x s, (toEkelandControl huMax0 u hu).rep s)) =
      ∫ s in (0 : ℝ)..t, controlledField r (x s) (u s) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc 0 t ⊆ Icc 0 tf := by
    rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (toEkelandControl_rep_ae huMax0 hu)]
    with s hs hsu
  rw [cutoffField_apply, cutoffBump_eq_one_of_mem_invariantBox hr hx₀ (hx_box s (hsub hsu)),
    one_smul, hs (hsub hsu)]

/-- **Global existence** of Carathéodory state trajectories on `[0, tf]` starting from any
`x₀ ∈ BiologicalDomain r` under any admissible control with `0 ≤ uMax ≤ 1`, remaining inside
`InvariantBox r x₀`. -/
theorem exists_stateTrajectory {r : ZikaRates} (hr : PositiveRates r)
    {tf uMax : ℝ} (htf : 0 ≤ tf) (huMax0 : 0 ≤ uMax) (huMax1 : uMax ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl tf uMax u) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
      IsStateTrajectory r tf x₀ u x ∧ ∀ t ∈ Icc 0 tf, x t ∈ InvariantBox r x₀ := by
  obtain ⟨M, L, hf⟩ := exists_isRegularControlField_cutoffField hr hx₀ (uMax := uMax)
  let uE := toEkelandControl huMax0 u hu
  let x := Dynamics.controlTraj hf htf x₀ uE
  have hx_box : ∀ t ∈ Icc 0 tf, x t ∈ InvariantBox r x₀ :=
    cutoffTraj_mem_invariantBox hr hx₀ htf huMax0 huMax1 hf uE
  refine ⟨x, (isStateTrajectory_iff r tf x₀ u x).mpr
    ⟨Dynamics.absolutelyContinuousOnInterval_controlTraj hf htf x₀ uE,
      Dynamics.controlTraj_initial hf htf x₀ uE,
      fun t ht ↦ ((mem_biologicalDomain_iff r (x t)).mp
        (invariantBox_subset_biologicalDomain hr hx₀ (hx_box t ht))).2.1,
      fun t ht ↦ by
        rw [show x t = x₀ + ∫ s in (0 : ℝ)..t, cutoffField r hr x₀ hx₀ (x s, uE.rep s) from
            Dynamics.controlTraj_eq_add_intervalIntegral hf htf x₀ uE t ht,
          intervalIntegral_cutoffField_eq_controlledField hr huMax0 hx₀ hu hx_box ht]⟩, hx_box⟩

/-- **Uniqueness** of Carathéodory state trajectories on `[0, tf]` for a fixed initial state
`x₀ ∈ BiologicalDomain r` and admissible control `u`. -/
theorem eqOn_stateTrajectory {r : ZikaRates} (hr : PositiveRates r)
    {tf uMax : ℝ} (htf : 0 ≤ tf) (huMax0 : 0 ≤ uMax) (huMax1 : uMax ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 8)} (hx₀ : x₀ ∈ BiologicalDomain r)
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleControl tf uMax u)
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx₁ : IsStateTrajectory r tf x₀ u x₁) (hx₂ : IsStateTrajectory r tf x₀ u x₂) :
    EqOn x₁ x₂ (Icc 0 tf) := by
  obtain ⟨M, L, hf⟩ := exists_isRegularControlField_cutoffField hr hx₀ (uMax := uMax)
  let uE := toEkelandControl huMax0 u hu
  have hEq_cut : ∀ {x : ℝ → EuclideanSpace ℝ (Fin 8)},
      IsStateTrajectory r tf x₀ u x → EqOn x (Dynamics.controlTraj hf htf x₀ uE) (Icc 0 tf) := by
    intro x hx
    have hx_box := isStateTrajectory_mem_invariantBox hr htf huMax0 huMax1 hx₀ hu hx
    rcases (isStateTrajectory_iff r tf x₀ u x).mp hx with ⟨hx_ac, _, _, hx_int⟩
    refine Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf htf
      (by simpa only [uIcc_of_le htf] using hx_ac.continuousOn') fun t ht ↦ by
        rw [hx_int t ht,
          ← intervalIntegral_cutoffField_eq_controlledField hr huMax0 hx₀ hu hx_box ht]
  exact (hEq_cut hx₁).trans (hEq_cut hx₂).symm

end Papers.arxiv_2411_05843

end
