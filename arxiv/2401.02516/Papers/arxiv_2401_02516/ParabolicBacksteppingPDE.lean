/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis,
   Miroslav Krstic, James B. Rawlings, "Moving-Horizon Estimators for Hyperbolic and Parabolic
   PDEs in 1-D", arXiv:2401.02516 (v1), https://arxiv.org/abs/2401.02516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import PaperLib.Analysis.PDE.DirichletHeat.SpectralH2
public import PaperLib.Analysis.PDE.DirichletHeat.StrongSolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2401_02516.Defs
public import Papers.arxiv_2401_02516.ParabolicBackstepping
public import Papers.arxiv_2401_02516.ParabolicKernel

import PaperLib.Analysis.IntegralEquation.Volterra.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Strong $H^2$ PDE Backstepping Equivalences (`arXiv:2401.02516`)

Second-derivative operator commutation formulas for `backsteppingForwardH2` and
`backsteppingInverseH2`, exact boundary-forcing source term `parabolicObsTargetForcing`, and
strong-$H^2$ PDE equivalences between the parabolic error/observer systems and the target heat
equations.

## Main declarations

* `Papers.arxiv_2401_02516.h2SecondDerivLp_backsteppingForwardH2`,
  `Papers.arxiv_2401_02516.h2SecondDerivLp_backsteppingInverseH2`,
  `Papers.arxiv_2401_02516.parabolicObsTargetForcing`,
  `Papers.arxiv_2401_02516.parabolicObsTargetForcing_def`,
  `Papers.arxiv_2401_02516.isStrongDirichletHeatSol_backsteppingForwardH2_of_error`,
  `Papers.arxiv_2401_02516.isStrongDirichletHeatSol_backsteppingInverseH2_of_error`,
  `Papers.arxiv_2401_02516.isStrongDirichletHeatSol_backsteppingForwardH2_of_obs`,
  `Papers.arxiv_2401_02516.isStrongDirichletHeatSol_backsteppingInverseH2_of_target`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v1`, Section III):
  * Error backstepping transformation (`\label{eq:parabolicError1}`--
    `\label{eq:parabolicWError3}`, L357-372), inverse transform (L400), and observer target PDE
    (`\label{eq:parabolicTarget1}`--`\label{eq:parabolicTarget3}`, L490-502).

## Formalization Notes

* Equation `\eqref{eq:parabolicTarget1}` (L492) writes $-k(1, 1) l(1, x) U(t)$ instead of
  $-l_x(1, x) U(t)$ (where the first argument of $l(x, y)$ is differentiated);
  `parabolicObsTargetForcing`, `isStrongDirichletHeatSol_backsteppingForwardH2_of_obs`, and
  `isStrongDirichletHeatSol_backsteppingInverseH2_of_target` use the exact derivative boundary
  forcing $-l_x(1, x) U(t)$ together with $l_x(1, x) = k_x(1, x) + k(1, 1) l(1, x) +
  \int_x^1 l(y, x) k_x(1, y)\,dy$.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral DirichletHeat TauCeti
open scoped ContDiff ENNReal Interval Real

/-! ### 1. Integration by Parts and Second-Derivative Backstepping Identities -/

section StrongPDEEquivalence

private lemma isFiniteMeasure_Ioo_zero_one' :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma memLp_two_Ioo_of_continuousOn'' {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
    M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hM x (Ioo_subset_Icc_self hx))

private lemma intervalIntegrable_kernel_mul_of_memLp' {m : ℝ → ℝ → ℝ}
    (hm : ContinuousOn m.uncurry (triangleIcc 0 1))
    {M : ℝ} (hM : ∀ p ∈ triangleIcc (0 : ℝ) 1, |m p.1 p.2| ≤ M)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun y ↦ m y x * u y) volume x 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo x 1)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2]
  have hm_c : ContinuousOn (fun y ↦ m y x) (Icc x 1) :=
    hm.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ mem_triangleIcc.2 ⟨hx.1, hy.1, hy.2⟩
  have hm_lp : MemLp (fun y ↦ m y x) 2 (volume.restrict (Ioo x 1)) :=
    MemLp.of_bound ((hm_c.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self) M
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          exact hM (y, x) (mem_triangleIcc.2 ⟨hx.1, hy.1.le, hy.2.le⟩))
  have hu_lp : MemLp u 2 (volume.restrict (Ioo x 1)) :=
    hu.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hx.1) le_rfl)
  exact hm_lp.integrable_mul hu_lp

private lemma backstepping_volterra_ae_congr' {m : ℝ → ℝ → ℝ} {f : L2₀} {φ : ℝ → ℝ}
    (hae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    volterraUpperIntegral m 1 (f : ℝ → ℝ) x = volterraUpperIntegral m 1 φ x := by
  have hae' : (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] φ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  rw [volterraUpperIntegral_apply, volterraUpperIntegral_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae'] with y hy hyI
  rw [uIoc_of_le hx.2.le] at hyI; rw [hy ⟨hx.1.le.trans hyI.1.le, hyI.2⟩]

private lemma exists_c1_extension_Icc {a b : ℝ} (hab : a < b) {φ φ' : ℝ → ℝ}
    (_hφ : ContinuousOn φ (Icc a b)) (hφ' : ContinuousOn φ' (Icc a b))
    (hd : ∀ y ∈ Icc a b, HasDerivWithinAt φ (φ' y) (Icc a b) y) :
    ∃ φExt : ℝ → ℝ, ContDiff ℝ 1 φExt ∧ EqOn φExt φ (Icc a b) ∧
      EqOn (deriv φExt) φ' (Icc a b) := by
  let φExt : ℝ → ℝ := fun r ↦
    if r < a then φ a + (r - a) * φ' a else if b < r then φ b + (r - b) * φ' b else φ r
  let φ'Ext : ℝ → ℝ := fun r ↦ φ' (projIcc a b hab.le r)
  have heq : EqOn φExt φ (Icc a b) := fun r hr ↦ by
    dsimp only [φExt]; rw [ite_eq_right (not_lt.2 hr.1), ite_eq_right (not_lt.2 hr.2)]
  have hc' : Continuous φ'Ext :=
    hφ'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ (projIcc a b hab.le _).2
  have hdrv : ∀ r : ℝ, HasDerivAt φExt (φ'Ext r) r := fun r ↦ by
    rcases lt_trichotomy r a with hra | hra_eq | hra
    · have hφ'r : φ'Ext r = φ' a := by
        dsimp only [φ'Ext]; rw [projIcc_of_le_left hab.le hra.le]
      rw [hφ'r]
      have hleft : HasDerivAt (fun s : ℝ ↦ φ a + (s - a) * φ' a) (φ' a) r := by
        simpa using (((hasDerivAt_id r).sub_const a).mul_const (φ' a)).const_add (φ a)
      refine hleft.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hra] with s hs
      dsimp only [φExt]; rw [ite_eq_left (show s < a from hs)]
    · rw [hra_eq]
      have hba : ¬ b < a := not_lt_of_gt hab
      have hL : HasDerivWithinAt φExt (φ' a) (Iic a) a := by
        have h0 : HasDerivWithinAt (fun s : ℝ ↦ φ a + (s - a) * φ' a) (φ' a) (Iic a) a := by
          simpa using
            ((((hasDerivAt_id a).sub_const a).mul_const (φ' a)).const_add (φ a)).hasDerivWithinAt
        refine h0.congr (fun s hs ↦ ?_) ?_
        · rcases lt_or_eq_of_le (show s ≤ a from hs) with hsa | hsa_eq
          · dsimp only [φExt]; rw [ite_eq_left hsa]
          · dsimp only [φExt]; rw [hsa_eq, ite_eq_right (lt_irrefl a), ite_eq_right hba]; ring
        · dsimp only [φExt]; rw [ite_eq_right (lt_irrefl a), ite_eq_right hba]; ring
      have hR : HasDerivWithinAt φExt (φ' a) (Ici a) a := by
        have h1 := (hd a (left_mem_Icc.2 hab.le)).congr (fun s hs ↦ heq hs)
          (heq (left_mem_Icc.2 hab.le))
        exact (hasDerivWithinAt_iff_tendsto.2 ((hasDerivWithinAt_iff_tendsto.1 h1).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGE hab))))
      have ha' : φ'Ext a = φ' a := by simp [φ'Ext]
      rw [ha']; simpa [Iic_union_Ici] using hL.union hR
    · rcases lt_trichotomy r b with hrb | hrb_eq | hrb
      · have hIoo : Ioo a b ∈ 𝓝 r := Ioo_mem_nhds hra hrb
        have h1 := ((hd r ⟨hra.le, hrb.le⟩).mono Ioo_subset_Icc_self).hasDerivAt hIoo
        rw [show φ'Ext r = φ' r from (by simp [φ'Ext, projIcc_of_mem hab.le ⟨hra.le, hrb.le⟩])]
        exact h1.congr_of_eventuallyEq
          (Eventually.mono hIoo fun s hs ↦ heq (Ioo_subset_Icc_self hs))
      · rw [hrb_eq]
        have hL : HasDerivWithinAt φExt (φ' b) (Iic b) b := by
          have h1 := (hd b (right_mem_Icc.2 hab.le)).congr (fun s hs ↦ heq hs)
            (heq (right_mem_Icc.2 hab.le))
          exact (hasDerivWithinAt_iff_tendsto.2 ((hasDerivWithinAt_iff_tendsto.1 h1).mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsLE hab))))
        have hR : HasDerivWithinAt φExt (φ' b) (Ici b) b := by
          have h0 : HasDerivWithinAt (fun s : ℝ ↦ φ b + (s - b) * φ' b) (φ' b) (Ici b) b := by
            simpa using
              ((((hasDerivAt_id b).sub_const b).mul_const (φ' b)).const_add (φ b)).hasDerivWithinAt
          refine h0.congr (fun s hs ↦ ?_) ?_
          · rcases lt_or_eq_of_le (show b ≤ s from hs) with hbs | hbs_eq
            · dsimp only [φExt]
              rw [ite_eq_right (not_lt.2 (hab.le.trans hbs.le)), ite_eq_left hbs]
            · dsimp only [φExt]
              rw [← hbs_eq, ite_eq_right (not_lt.2 hab.le), ite_eq_right (lt_irrefl b)]; ring
          · dsimp only [φExt]; rw [ite_eq_right (not_lt.2 hab.le), ite_eq_right (lt_irrefl b)]; ring
        have hb' : φ'Ext b = φ' b := by simp [φ'Ext]
        rw [hb']; simpa [Iic_union_Ici] using hL.union hR
      · have hφ'r : φ'Ext r = φ' b := by
          dsimp only [φ'Ext]; rw [projIcc_of_right_le hab.le hrb.le]
        rw [hφ'r]
        have hright : HasDerivAt (fun s : ℝ ↦ φ b + (s - b) * φ' b) (φ' b) r := by
          simpa using (((hasDerivAt_id r).sub_const b).mul_const (φ' b)).const_add (φ b)
        refine hright.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hrb] with s hs
        dsimp only [φExt]
        rw [ite_eq_right (not_lt.2 (hab.le.trans hs.le)), ite_eq_left (show b < s from hs)]
  have hcd : ContDiff ℝ 1 φExt := contDiff_one_iff_deriv.2
    ⟨fun r ↦ (hdrv r).differentiableAt,
      hc'.congr fun r ↦ ((hdrv r).deriv).symm⟩
  refine ⟨φExt, hcd, heq, fun r hr ↦ ?_⟩
  rw [(hdrv r).deriv]
  simp [φ'Ext, projIcc_of_mem hab.le hr]

private lemma integral_w1p_value_mul_deriv_Icc (g : W1p volume Ω₀ 2) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) {φ φ' : ℝ → ℝ} (hφc : ContinuousOn φ (Icc x 1))
    (hφ'c : ContinuousOn φ' (Icc x 1))
    (hd : ∀ y ∈ Icc x 1, HasDerivWithinAt φ (φ' y) (Icc x 1) y) :
    ∫ y in x..1, φ y * W1p.gradient g y =
      φ 1 * W1p.intervalRepresentativeL zero_lt_one g ⟨1, right_mem_Icc.2 zero_le_one⟩ -
        φ x * W1p.intervalRepresentativeL zero_lt_one g ⟨x, Ioo_subset_Icc_self hx⟩ -
        ∫ y in x..1, φ' y * W1p.value g y := by
  obtain ⟨φExt, hφExt_cd, heq_φ, heq_φ'⟩ := exists_c1_extension_Icc hx.2 hφc hφ'c hd
  have hsub : (⟨Ioo x 1, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω₀ := Ioo_subset_Ioo_left hx.1.le
  have hw : HasWeakLineDerivOn volume ⟨Ioo x 1, isOpen_Ioo⟩ (W1p.value g) (W1p.gradient g) 1 := by
    simpa using ((W1p.hasWeakFDerivOn g).hasWeakLineDerivOn (1 : ℝ)).mono hsub
  have hg_int : IntegrableOn (W1p.gradient g) (Ioo x 1) volume := by
    have := isFiniteMeasure_Ioo_zero_one'
    exact IntegrableOn.mono_set ((Lp.memLp (W1p.gradient g)).integrable one_le_two)
      (Ioo_subset_Ioo_left hx.1.le)
  have hrep_c : ContinuousOn
      (fun y ↦ W1p.intervalRepresentativeL zero_lt_one g (projIcc 0 1 zero_le_one y)) (Icc x 1) :=
    ((W1p.intervalRepresentativeL zero_lt_one g).continuous.comp continuous_projIcc).continuousOn
  have hae : (W1p.value g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo x 1)]
      fun y ↦ W1p.intervalRepresentativeL zero_lt_one g (projIcc 0 1 zero_le_one y) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hx.1.le) le_rfl)
      (W1p.value_ae_eq_intervalRepresentativeL zero_lt_one g)
  have hibp := hw.integral_deriv_smul_eq_sub hg_int hrep_c hae hx.2.le hφExt_cd
  simp only [smul_eq_mul, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one),
    projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)] at hibp
  have hL : ∫ t in x..1, deriv φExt t *
        W1p.intervalRepresentativeL zero_lt_one g (projIcc 0 1 zero_le_one t) =
      ∫ y in x..1, φ' y * W1p.value g y := by
    have h1 : ∫ t in x..1, deriv φExt t *
          W1p.intervalRepresentativeL zero_lt_one g (projIcc 0 1 zero_le_one t) =
        ∫ y in x..1, deriv φExt y * W1p.value g y := by
      rw [intervalIntegral.integral_of_le hx.2.le, intervalIntegral.integral_of_le hx.2.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy]
    rw [h1]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.2.le] at hy; rw [heq_φ' hy]
  have hR : ∫ y in x..1, φExt y * W1p.gradient g y = ∫ y in x..1, φ y * W1p.gradient g y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hx.2.le] at hy; rw [heq_φ hy]
  rw [hL, hR, heq_φ (left_mem_Icc.2 hx.2.le), heq_φ (right_mem_Icc.2 hx.2.le)] at hibp
  linarith

private lemma integral_kernel_mul_h2SecondDerivLp {m : ℝ → ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m.uncurry (triangleIcc 0 1)) (u : H2₀) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∫ y in x..1, m y x * (h2SecondDerivLp u : ℝ → ℝ) y =
      m 1 x * h2DerivRep u ⟨1, by norm_num⟩ -
        m x x * h2DerivRep u ⟨x, Ioo_subset_Icc_self hx⟩ -
        fderivWithin ℝ m.uncurry (triangleIcc 0 1) (1, x) (1, 0) * h2Rep u ⟨1, by norm_num⟩ +
        fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (1, 0) *
          h2Rep u ⟨x, Ioo_subset_Icc_self hx⟩ +
        ∫ y in x..1, fderivWithin ℝ
            (fun p ↦ fderivWithin ℝ m.uncurry (triangleIcc 0 1) p (1, 0))
            (triangleIcc 0 1) (y, x) (1, 0) *
          h2Rep u (projIcc 0 1 zero_le_one y) := by
  let mx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ m.uncurry (triangleIcc 0 1) p (1, 0)
  let mxx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ mx (triangleIcc 0 1) p (1, 0)
  have hm1 : ContDiffOn ℝ 1 m.uncurry (triangleIcc 0 1) := hm.of_le one_le_two
  have hmx_c1 : ContDiffOn ℝ 1 mx (triangleIcc 0 1) :=
    (hm.fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one) (by norm_num)).clm_apply
      contDiffOn_const
  have hmxx_c0 : ContinuousOn mxx (triangleIcc 0 1) :=
    (hmx_c1.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply
      continuousOn_const
  have hmap : MapsTo (fun y : ℝ ↦ (y, x)) (Icc x 1) (triangleIcc 0 1) := fun y hy ↦
    mem_triangleIcc.2 ⟨hx.1.le, hy.1, hy.2⟩
  have hm_c : ContinuousOn (fun y ↦ m y x) (Icc x 1) :=
    hm1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hmx_c : ContinuousOn (fun y ↦ mx (y, x)) (Icc x 1) :=
    hmx_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hmxx_c : ContinuousOn (fun y ↦ mxx (y, x)) (Icc x 1) :=
    hmxx_c0.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hd1 : ∀ y ∈ Icc x 1, HasDerivWithinAt (fun t ↦ m t x) (mx (y, x)) (Icc x 1) y :=
    fun y hy ↦ by
    have hfd := (hm1.differentiableOn one_ne_zero _ (hmap hy)).hasFDerivWithinAt
    exact (hfd.comp_hasDerivWithinAt y
      ((hasDerivWithinAt_id y (Icc x 1)).prodMk (hasDerivWithinAt_const y (Icc x 1) x)) hmap)
  have hd2 : ∀ y ∈ Icc x 1, HasDerivWithinAt (fun t ↦ mx (t, x)) (mxx (y, x)) (Icc x 1) y :=
    fun y hy ↦ by
    have hfd := (hmx_c1.differentiableOn one_ne_zero _ (hmap hy)).hasFDerivWithinAt
    exact (hfd.comp_hasDerivWithinAt y
      ((hasDerivWithinAt_id y (Icc x 1)).prodMk (hasDerivWithinAt_const y (Icc x 1) x)) hmap)
  have hibp1 := integral_w1p_value_mul_deriv_Icc (Wkp.derivW1pL 0 1 2 u) hx hm_c hmx_c hd1
  have hibp2 := integral_w1p_value_mul_deriv_Icc (Wkp.lowerOrder 1 u) hx hmx_c hmxx_c hd2
  have hL1 : ∫ y in x..1, m y x * W1p.gradient (Wkp.derivW1pL 0 1 2 u) y =
      ∫ y in x..1, m y x * (h2SecondDerivLp u : ℝ → ℝ) y := by
    rw [intervalIntegral.integral_of_le hx.2.le, intervalIntegral.integral_of_le hx.2.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hx.1.le) le_rfl)
      ((Wkp.gradient_derivW1pL_ae u).trans (coeFn_h2SecondDerivLp u).symm)] with y hy
    rw [hy]
  have hR1 : ∫ y in x..1, mx (y, x) * W1p.value (Wkp.derivW1pL 0 1 2 u) y =
      ∫ y in x..1, mx (y, x) * W1p.gradient (Wkp.lowerOrder 1 u) y :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [Wkp.value_derivW1pL]
  have hR2 : ∫ y in x..1, mxx (y, x) * W1p.value (Wkp.lowerOrder 1 u) y =
      ∫ y in x..1, mxx (y, x) * h2Rep u (projIcc 0 1 zero_le_one y) := by
    rw [intervalIntegral.integral_of_le hx.2.le, intervalIntegral.integral_of_le hx.2.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hx.1.le) le_rfl)
      (h2Rep_ae_eq_value u)] with y hy
    rw [Wkp.value_lowerOrder_one, ← hy]
  have hr1 : ∀ z : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one (Wkp.derivW1pL 0 1 2 u) z = h2DerivRep u z :=
    fun z ↦ by rw [h2DerivRep_apply, Wkp.derivIntervalRepresentativeL_def]
  have hr2 : ∀ z : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 u) z = h2Rep u z :=
    fun z ↦ by rw [h2Rep_apply]
  rw [hL1, hR1, hr1, hr1] at hibp1
  rw [hR2, hr2, hr2] at hibp2
  dsimp only [mx, mxx] at hibp1 hibp2 ⊢
  linarith

private lemma diag_fderiv_add_eq_neg_half_lam {m : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m.uncurry (triangleIcc 0 1)) (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    (hdiag : ∀ x ∈ Icc (0 : ℝ) 1, m x x = -(1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x, lam y)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (1, 0) +
      fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (0, 1) = -(1 / 2 : ℝ) * lam x := by
  have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hxx : (x, x) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2 ⟨hxI.1, le_rfl, hxI.2⟩
  have hfd := (hm.differentiableOn one_ne_zero _ hxx).hasFDerivWithinAt
  have hd_diag : HasDerivWithinAt (fun t ↦ m t t)
      (fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (1, 0) +
        fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (0, 1)) (Icc 0 1) x := by
    have hdiag : HasDerivWithinAt (fun t : ℝ ↦ (t, t)) (1, 1) (Icc 0 1) x :=
      (hasDerivWithinAt_id x (Icc 0 1)).prodMk (hasDerivWithinAt_id x (Icc 0 1))
    have hcomp := hfd.comp_hasDerivWithinAt (f := fun t : ℝ ↦ (t, t)) x hdiag
      fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) ↦
        show (t, t) ∈ triangleIcc 0 1 from mem_triangleIcc.2 ⟨ht.1, le_rfl, ht.2⟩
    have hlin : fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (1, 1) =
        fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (1, 0) +
          fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (0, 1) := by
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add]
    exact hlin ▸ hcomp
  let lamExt : ℝ → ℝ := fun y ↦ lam (projIcc 0 1 zero_le_one y)
  have hlamExt_c : Continuous lamExt :=
    hlam.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ (projIcc 0 1 zero_le_one _).2
  have hftc : HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * ∫ y in (0 : ℝ)..t, lamExt y)
      (-(1 / 2 : ℝ) * lam x) x := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hlamExt_c.intervalIntegrable 0 x)
      (hlamExt_c.stronglyMeasurableAtFilter volume (𝓝 x)) hlamExt_c.continuousAt
    rw [show lamExt x = lam x from (by simp [lamExt, projIcc_of_mem zero_le_one hxI])] at h1
    simpa using h1.const_mul (-(1 / 2 : ℝ))
  have h1 : HasDerivAt (fun t ↦ m t t)
      (fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (1, 0) +
        fderivWithin ℝ m.uncurry (triangleIcc 0 1) (x, x) (0, 1)) x :=
    (hd_diag.mono Ioo_subset_Icc_self).hasDerivAt (Ioo_mem_nhds hx.1 hx.2)
  have h2 : HasDerivAt (fun t ↦ m t t) (-(1 / 2 : ℝ) * lam x) x :=
    hftc.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ by
      dsimp only
      rw [hdiag t (Ioo_subset_Icc_self ht)]
      congr 1
      refine (intervalIntegral.integral_congr fun y hy ↦ ?_).symm
      rw [uIcc_of_le ht.1.le] at hy
      simp [lamExt, projIcc_of_mem zero_le_one ⟨hy.1, hy.2.trans ht.2.le⟩])
  exact h1.unique h2

/-- Second-derivative backstepping identity for `backsteppingForwardH2`: for all $u \in H^2(0, 1)$,
$((I + V_l^*) u)'' = (I + V_l^*)(u'' + \lambda u) - u'(1)\,l(1, \cdot) + u(1)\,l_X(1, \cdot)$. -/
theorem h2SecondDerivLp_backsteppingForwardH2 {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) (u : H2₀) :
    h2SecondDerivLp (backsteppingForwardH2 lam hlam u) =
      backsteppingForwardL2 lam hlam
          (h2SecondDerivLp u + lamMulLp lam hlam.continuousOn (Wkp.value 2 u)) -
        h2DerivRep u ⟨1, by norm_num⟩ • spatialSliceLp (parabolicInvKernel lam 1) +
        h2Rep u ⟨1, by norm_num⟩ • spatialSliceLp (fun x ↦
          fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, x) (1, 0)) := by
  let l := parabolicInvKernel lam
  have hl_c2 := contDiffOn_two_parabolicInvKernel hlam
  have hl_pde := parabolicInvKernel_pde hlam
  let lx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) p (1, 0)
  have hlx_1_c : ContinuousOn (fun x ↦ lx (1, x)) (Icc (0 : ℝ) 1) :=
    (((hl_c2.of_le one_le_two).continuousOn_fderivWithin
      (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hl_1_c : ContinuousOn (l 1) (Icc (0 : ℝ) 1) :=
    hl_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  let w := backsteppingForwardH2 lam hlam u
  let F : L2₀ := h2SecondDerivLp u + lamMulLp lam hlam.continuousOn (Wkp.value 2 u)
  have hF_ae : (F : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun y ↦ (h2SecondDerivLp u : ℝ → ℝ) y +
        lam y * h2Rep u (projIcc 0 1 zero_le_one y) := by
    filter_upwards [Lp.coeFn_add (h2SecondDerivLp u)
        (lamMulLp lam hlam.continuousOn (Wkp.value 2 u)),
      coeFn_lamMulLp hlam.continuousOn (Wkp.value 2 u), h2Rep_ae_eq_value u] with y hy1 hy2 hy3
    rw [hy1, Pi.add_apply, hy2, hy3]
  ext1
  filter_upwards [ae_h2SecondDerivLp_backsteppingForwardH2 hlam u,
    Lp.coeFn_add (backsteppingForwardL2 lam hlam F -
      h2DerivRep u ⟨1, by norm_num⟩ • spatialSliceLp (l 1))
      (h2Rep u ⟨1, by norm_num⟩ • spatialSliceLp (fun x ↦ lx (1, x))),
    Lp.coeFn_sub (backsteppingForwardL2 lam hlam F)
      (h2DerivRep u ⟨1, by norm_num⟩ • spatialSliceLp (l 1)),
    coeFn_backsteppingForwardL2 hlam F, hF_ae,
    Lp.coeFn_smul (h2DerivRep u ⟨1, by norm_num⟩) (spatialSliceLp (l 1)),
    coeFn_spatialSliceLp hl_1_c,
    Lp.coeFn_smul (h2Rep u ⟨1, by norm_num⟩) (spatialSliceLp (fun x ↦ lx (1, x))),
    coeFn_spatialSliceLp hlx_1_c, ae_restrict_mem measurableSet_Ioo]
    with x hw2d hR_add hR_sub hfwd hFx hsm1 hsl1 hsm2 hsl2 hxI
  have hV_congr := backstepping_volterra_ae_congr' (m := l) hF_ae hxI
  have hI_split : volterraUpperIntegral l 1
      (fun y ↦ (h2SecondDerivLp u : ℝ → ℝ) y + lam y * h2Rep u (projIcc 0 1 zero_le_one y)) x =
      (∫ y in x..1, l y x * (h2SecondDerivLp u : ℝ → ℝ) y) +
      ∫ y in x..1, (l y x * lam y) * h2Rep u (projIcc 0 1 zero_le_one y) := by
    have hi1 := intervalIntegrable_kernel_mul_of_memLp' hl_c2.continuousOn
      (fun _ hp ↦ parabolicInvKernel_abs_le hlam hp) (Lp.memLp (h2SecondDerivLp u))
      (Ioo_subset_Icc_self hxI)
    have hlamu_c : ContinuousOn (fun y ↦ lam y * h2Rep u (projIcc 0 1 zero_le_one y))
        (Icc (0 : ℝ) 1) :=
      hlam.continuousOn.mul ((h2Rep u).continuous.comp continuous_projIcc).continuousOn
    have hi2 := intervalIntegrable_kernel_mul_of_memLp' hl_c2.continuousOn
      (fun _ hp ↦ parabolicInvKernel_abs_le hlam hp) (memLp_two_Ioo_of_continuousOn'' hlamu_c)
      (Ioo_subset_Icc_self hxI)
    have hi2' : IntervalIntegrable
        (fun y ↦ (parabolicInvKernel lam y x * lam y) * h2Rep u (projIcc 0 1 zero_le_one y))
        volume x 1 := by
      simpa [mul_assoc] using hi2
    dsimp only [l]
    rw [volterraUpperIntegral_apply, ← intervalIntegral.integral_add hi1 hi2']
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hibp := integral_kernel_mul_h2SecondDerivLp hl_c2 u hxI
  have hpde_int :
      (∫ y in x..1, fderivWithin ℝ
          (fun p ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) p (1, 0))
          (triangleIcc 0 1) (y, x) (1, 0) * h2Rep u (projIcc 0 1 zero_le_one y)) +
        ∫ y in x..1, (l y x * lam y) * h2Rep u (projIcc 0 1 zero_le_one y) =
      ∫ y in x..1, fderivWithin ℝ
          (fun p ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) p (0, 1))
          (triangleIcc 0 1) (y, x) (0, 1) * h2Rep u (projIcc 0 1 zero_le_one y) := by
    let lyy : ℝ × ℝ → ℝ := fun p ↦
      fderivWithin ℝ (fun q ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) q (0, 1))
        (triangleIcc 0 1) p (0, 1)
    let lxx : ℝ × ℝ → ℝ := fun p ↦
      fderivWithin ℝ (fun q ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) q (1, 0))
        (triangleIcc 0 1) p (1, 0)
    have hl_fd : ContDiffOn ℝ 1 (fderivWithin ℝ l.uncurry (triangleIcc 0 1)) (triangleIcc 0 1) :=
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) _ _ from hl_c2).fderivWithin
        (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl
    have hlyy_c0 : ContinuousOn lyy (triangleIcc 0 1) :=
      ((hl_fd.clm_apply contDiffOn_const).continuousOn_fderivWithin
        (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const
    have hlxx_c0 : ContinuousOn lxx (triangleIcc 0 1) :=
      ((hl_fd.clm_apply contDiffOn_const).continuousOn_fderivWithin
        (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const
    have hu_c : ContinuousOn (fun y ↦ h2Rep u (projIcc 0 1 zero_le_one y)) (Icc x 1) :=
      ((h2Rep u).continuous.comp continuous_projIcc).continuousOn.mono
        (Icc_subset_Icc_left hxI.1.le)
    have hmap : MapsTo (fun y : ℝ ↦ (y, x)) (Icc x 1) (triangleIcc 0 1) := fun y hy ↦
      mem_triangleIcc.2 ⟨hxI.1.le, hy.1, hy.2⟩
    have hiA : IntervalIntegrable
        (fun y ↦ lxx (y, x) * h2Rep u (projIcc 0 1 zero_le_one y)) volume x 1 :=
      ((hlxx_c0.comp (continuous_id.prodMk continuous_const).continuousOn hmap).mul
        hu_c).intervalIntegrable_of_Icc hxI.2.le
    have hiB : IntervalIntegrable
        (fun y ↦ (l y x * lam y) * h2Rep u (projIcc 0 1 zero_le_one y)) volume x 1 :=
      (((hl_c2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap).mul
        (hlam.continuousOn.mono (Icc_subset_Icc_left hxI.1.le))).mul
        hu_c).intervalIntegrable_of_Icc hxI.2.le
    rw [← intervalIntegral.integral_add hiA hiB]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hxI.2.le] at hy
    have hp := hl_pde.1 (y, x) (hmap hy)
    dsimp only [lxx, lyy, l] at hp ⊢
    linear_combination h2Rep u (projIcc 0 1 zero_le_one y) * hp
  have hdiag := diag_fderiv_add_eq_neg_half_lam (hl_c2.of_le one_le_two) hlam.continuousOn
    hl_pde.2.2 hxI
  dsimp only [l, lx] at *
  rw [hw2d, hR_add, Pi.add_apply, hR_sub, Pi.sub_apply, hfwd, hFx,
    hsm1, Pi.smul_apply, hsl1, hsm2, Pi.smul_apply, hsl2, smul_eq_mul, smul_eq_mul,
    hV_congr, hI_split, hibp, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
  linear_combination -2 * h2Rep u ⟨x, Ioo_subset_Icc_self hxI⟩ * hdiag - hpde_int

/-- Second-derivative backstepping identity for `backsteppingInverseH2`: for all $w \in H^2(0, 1)$,
$((I - V_k^*) w)'' + \lambda (I - V_k^*) w =
(I - V_k^*)(w'') + w'(1)\,k(1, \cdot) - w(1)\,k_X(1, \cdot)$. -/
theorem h2SecondDerivLp_backsteppingInverseH2 {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) (w : H2₀) :
    h2SecondDerivLp (backsteppingInverseH2 lam hlam w) +
        lamMulLp lam hlam.continuousOn (Wkp.value 2 (backsteppingInverseH2 lam hlam w)) =
      backsteppingInverseL2 lam hlam (h2SecondDerivLp w) +
        h2DerivRep w ⟨1, by norm_num⟩ • spatialSliceLp (parabolicKernel lam 1) -
        h2Rep w ⟨1, by norm_num⟩ • spatialSliceLp (fun x ↦
          fderivWithin ℝ (parabolicKernel lam).uncurry (triangleIcc 0 1) (1, x) (1, 0)) := by
  let k := parabolicKernel lam
  have hk_spec := parabolicKernel_spec hlam
  have hk_c2 := hk_spec.c2
  let kx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) p (1, 0)
  have hkx_1_c : ContinuousOn (fun x ↦ kx (1, x)) (Icc (0 : ℝ) 1) :=
    (((hk_c2.of_le one_le_two).continuousOn_fderivWithin
      (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hk_1_c : ContinuousOn (k 1) (Icc (0 : ℝ) 1) :=
    hk_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  let u := backsteppingInverseH2 lam hlam w
  ext1
  filter_upwards [Lp.coeFn_add (h2SecondDerivLp u)
      (lamMulLp lam hlam.continuousOn (Wkp.value 2 u)),
    ae_h2SecondDerivLp_backsteppingInverseH2 hlam w,
    coeFn_lamMulLp hlam.continuousOn (Wkp.value 2 u),
    value_backsteppingInverseH2 hlam w ▸ coeFn_backsteppingInverseL2 hlam (Wkp.value 2 w),
    Lp.coeFn_sub (backsteppingInverseL2 lam hlam (h2SecondDerivLp w) +
        h2DerivRep w ⟨1, by norm_num⟩ • spatialSliceLp (k 1))
      (h2Rep w ⟨1, by norm_num⟩ • spatialSliceLp (fun x ↦ kx (1, x))),
    Lp.coeFn_add (backsteppingInverseL2 lam hlam (h2SecondDerivLp w))
      (h2DerivRep w ⟨1, by norm_num⟩ • spatialSliceLp (k 1)),
    coeFn_backsteppingInverseL2 hlam (h2SecondDerivLp w),
    Lp.coeFn_smul (h2DerivRep w ⟨1, by norm_num⟩) (spatialSliceLp (k 1)),
    coeFn_spatialSliceLp hk_1_c,
    Lp.coeFn_smul (h2Rep w ⟨1, by norm_num⟩) (spatialSliceLp (fun x ↦ kx (1, x))),
    coeFn_spatialSliceLp hkx_1_c,
    h2Rep_ae_eq_value w, ae_restrict_mem measurableSet_Ioo]
    with x hL_add hu2d hlamu huval hR_sub hR_add hinv hsm1 hsl1 hsm2 hsl2 hwrep hxI
  have hV_val := backstepping_volterra_ae_congr' (m := k) (h2Rep_ae_eq_value w).symm hxI
  have hibp := integral_kernel_mul_h2SecondDerivLp hk_c2 w hxI
  let ky : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) p (0, 1)
  let kyy : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ ky (triangleIcc 0 1) p (0, 1)
  let kxx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ kx (triangleIcc 0 1) p (1, 0)
  have hpde_int :
      (∫ y in x..1, kyy (y, x) * h2Rep w (projIcc 0 1 zero_le_one y)) +
        lam x * ∫ y in x..1, k y x * h2Rep w (projIcc 0 1 zero_le_one y) =
      ∫ y in x..1, kxx (y, x) * h2Rep w (projIcc 0 1 zero_le_one y) := by
    have hk_fd : ContDiffOn ℝ 1 (fderivWithin ℝ k.uncurry (triangleIcc 0 1)) (triangleIcc 0 1) :=
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) _ _ from hk_c2).fderivWithin
        (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl
    have hkyy_c0 : ContinuousOn kyy (triangleIcc 0 1) :=
      ((hk_fd.clm_apply contDiffOn_const).continuousOn_fderivWithin
        (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const
    have hw_c : ContinuousOn (fun y ↦ h2Rep w (projIcc 0 1 zero_le_one y)) (Icc x 1) :=
      ((h2Rep w).continuous.comp continuous_projIcc).continuousOn.mono
        (Icc_subset_Icc_left hxI.1.le)
    have hmap : MapsTo (fun y : ℝ ↦ (y, x)) (Icc x 1) (triangleIcc 0 1) := fun y hy ↦
      mem_triangleIcc.2 ⟨hxI.1.le, hy.1, hy.2⟩
    have hi1 : IntervalIntegrable
        (fun y ↦ kyy (y, x) * h2Rep w (projIcc 0 1 zero_le_one y)) volume x 1 :=
      ((hkyy_c0.comp (continuous_id.prodMk continuous_const).continuousOn hmap).mul
        hw_c).intervalIntegrable_of_Icc hxI.2.le
    have hi2 : IntervalIntegrable
        (fun y ↦ (lam x * k y x) * h2Rep w (projIcc 0 1 zero_le_one y)) volume x 1 :=
      ((continuousOn_const.mul (hk_c2.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hmap)).mul
        hw_c).intervalIntegrable_of_Icc hxI.2.le
    rw [← intervalIntegral.integral_const_mul,
      show (∫ y in x..1, lam x * (k y x * h2Rep w (projIcc 0 1 zero_le_one y))) =
        ∫ y in x..1, (lam x * k y x) * h2Rep w (projIcc 0 1 zero_le_one y) from
        intervalIntegral.integral_congr fun _ _ ↦ by ring,
      ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hxI.2.le] at hy
    have hp := hk_spec.pde (y, x) (hmap hy)
    dsimp only [kxx, kyy, kx, ky, k] at hp ⊢
    linear_combination -h2Rep w (projIcc 0 1 zero_le_one y) * hp
  have hdiag := diag_fderiv_add_eq_neg_half_lam (hk_c2.of_le one_le_two) hlam.continuousOn
    hk_spec.bc_diag hxI
  have hwrep' : (Wkp.value 2 w : ℝ → ℝ) x = h2Rep w (projIcc 0 1 zero_le_one x) := hwrep.symm
  dsimp only [u] at hL_add hu2d hlamu
  dsimp only [k, kx] at *
  rw [hL_add, Pi.add_apply, hu2d, hlamu, huval, hV_val,
    hR_sub, Pi.sub_apply, hR_add, Pi.add_apply, hinv, volterraUpperIntegral_apply,
    hsm1, Pi.smul_apply, hsl1, hsm2, Pi.smul_apply, hsl2, smul_eq_mul, smul_eq_mul,
    volterraUpperIntegral_apply, hwrep', projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
  dsimp only [k, kx, kxx, ky, kyy] at *
  linear_combination hibp + 2 * h2Rep w ⟨x, Ioo_subset_Icc_self hxI⟩ * hdiag - hpde_int

/-- Exact boundary-forcing source term for the transformed observer target system:
$F_{\mathrm{target}}(t)(x) = u_x(1, t)\,l(1, x) - U(t)\,l_X(1, x)$. -/
def parabolicObsTargetForcing (lam U : ℝ → ℝ) (u : ℝ → H2₀) (t : ℝ) : L2₀ :=
  h2DerivRep (u t) ⟨1, by norm_num⟩ • spatialSliceLp (parabolicInvKernel lam 1) -
    U t • spatialSliceLp (fun x ↦
      fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, x) (1, 0))

/-- Definitional formula for `parabolicObsTargetForcing`. -/
theorem parabolicObsTargetForcing_def (lam U : ℝ → ℝ) (u : ℝ → H2₀) (t : ℝ) :
    parabolicObsTargetForcing lam U u t =
      h2DerivRep (u t) ⟨1, by norm_num⟩ • spatialSliceLp (parabolicInvKernel lam 1) -
        U t • spatialSliceLp (fun x ↦
          fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, x) (1, 0)) := by
  rfl

private lemma hasDerivWithinAt_value_backsteppingForward {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) {t₀ t : ℝ} {u : ℝ → H2₀} {u_t : L2₀}
    (hd : HasDerivWithinAt (fun s ↦ Wkp.value 2 (u s)) u_t (Ici t₀) t) :
    HasDerivWithinAt (fun s ↦ Wkp.value 2 (backsteppingForwardH2 lam hlam (u s)))
      (backsteppingForwardL2 lam hlam u_t) (Ici t₀) t := by
  have h1 := (backsteppingForwardL2 lam hlam).hasFDerivAt.comp_hasDerivWithinAt t hd
  refine h1.congr (fun s _ ↦ by rw [Function.comp_apply, value_backsteppingForwardH2]) ?_
  rw [Function.comp_apply, value_backsteppingForwardH2]

private lemma hasDerivWithinAt_value_backsteppingInverse {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) {t₀ t : ℝ} {w : ℝ → H2₀} {w_t : L2₀}
    (hd : HasDerivWithinAt (fun s ↦ Wkp.value 2 (w s)) w_t (Ici t₀) t) :
    HasDerivWithinAt (fun s ↦ Wkp.value 2 (backsteppingInverseH2 lam hlam (w s)))
      (backsteppingInverseL2 lam hlam w_t) (Ici t₀) t := by
  have h1 := (backsteppingInverseL2 lam hlam).hasFDerivAt.comp_hasDerivWithinAt t hd
  refine h1.congr (fun s _ ↦ by rw [Function.comp_apply, value_backsteppingInverseH2]) ?_
  rw [Function.comp_apply, value_backsteppingInverseH2]

private lemma backsteppingForwardL2_parabolicObsGain {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    backsteppingForwardL2 lam hlam (spatialSliceLp (parabolicObsGain (parabolicKernel lam))) =
      spatialSliceLp (parabolicInvKernel lam 1) := by
  have hp1_c : ContinuousOn (parabolicObsGain (parabolicKernel lam)) (Icc (0 : ℝ) 1) := by
    rw [parabolicObsGain_def]
    exact (parabolicKernel_spec hlam).c2.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hl1_c : ContinuousOn (parabolicInvKernel lam 1) (Icc (0 : ℝ) 1) :=
    (contDiffOn_two_parabolicInvKernel hlam).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  ext1
  filter_upwards [coeFn_backsteppingForwardL2 hlam _, coeFn_spatialSliceLp hl1_c,
    coeFn_spatialSliceLp hp1_c, ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 hxI
  rw [h1, h2, h3, backstepping_volterra_ae_congr' (coeFn_spatialSliceLp hp1_c) hxI,
    ← parabolicInvKernel_at_one_eq hlam (Ioo_subset_Icc_self hxI)]

private lemma backsteppingInverseL2_inv_at_one {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    backsteppingInverseL2 lam hlam (spatialSliceLp (parabolicInvKernel lam 1)) =
      spatialSliceLp (parabolicObsGain (parabolicKernel lam)) := by
  rw [← backsteppingForwardL2_parabolicObsGain hlam, backsteppingInverseL2_forward]

private lemma backsteppingInverseL2_inv_fst_at_one {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    backsteppingInverseL2 lam hlam (spatialSliceLp (fun x ↦
        fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, x) (1, 0))) =
      spatialSliceLp (fun x ↦
        fderivWithin ℝ (parabolicKernel lam).uncurry (triangleIcc 0 1) (1, x) (1, 0)) +
      parabolicKernel lam 1 1 • spatialSliceLp (parabolicObsGain (parabolicKernel lam)) := by
  let k := parabolicKernel lam
  let l := parabolicInvKernel lam
  let kx1 : ℝ → ℝ := fun x ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) (1, x) (1, 0)
  let lx1 : ℝ → ℝ := fun x ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) (1, x) (1, 0)
  have hk_c2 := (parabolicKernel_spec hlam).c2
  have hl_c2 := contDiffOn_two_parabolicInvKernel hlam
  have hkx1_c : ContinuousOn kx1 (Icc (0 : ℝ) 1) :=
    (((hk_c2.of_le one_le_two).continuousOn_fderivWithin
      (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hlx1_c : ContinuousOn lx1 (Icc (0 : ℝ) 1) :=
    (((hl_c2.of_le one_le_two).continuousOn_fderivWithin
      (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hl1_c : ContinuousOn (l 1) (Icc (0 : ℝ) 1) :=
    hl_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hfwd_eq : spatialSliceLp lx1 =
      backsteppingForwardL2 lam hlam (spatialSliceLp kx1) +
        k 1 1 • spatialSliceLp (l 1) := by
    ext1
    filter_upwards [coeFn_spatialSliceLp hlx1_c,
      Lp.coeFn_add (backsteppingForwardL2 lam hlam (spatialSliceLp kx1))
        (k 1 1 • spatialSliceLp (l 1)),
      coeFn_backsteppingForwardL2 hlam (spatialSliceLp kx1), coeFn_spatialSliceLp hkx1_c,
      Lp.coeFn_smul (k 1 1) (spatialSliceLp (l 1)), coeFn_spatialSliceLp hl1_c,
      ae_restrict_mem measurableSet_Ioo]
      with x hlx hadd hfwd hkx hsm hl1 hxI
    have hx_tri : (1, x) ∈ triangleIcc (0 : ℝ) 1 := mem_triangleIcc.2 ⟨hxI.1.le, hxI.2.le, le_rfl⟩
    have hfd := fderivWithin_scalarVolterraResolvent_fst zero_lt_one (hk_c2.of_le one_le_two) hx_tri
    have hV_congr := backstepping_volterra_ae_congr' (m := l) (coeFn_spatialSliceLp hkx1_c) hxI
    rw [hlx, hadd, Pi.add_apply, hfwd, hkx, hsm, Pi.smul_apply, smul_eq_mul, hl1, hV_congr,
      volterraUpperIntegral_apply]
    have hfd' : lx1 x = kx1 x + k 1 1 * l 1 x + ∫ η in x..1, l η x * kx1 η := by
      dsimp only [lx1, l]
      rw [parabolicInvKernel_def, hfd]
      congr 1
      exact intervalIntegral.integral_congr fun η _ ↦ by
        rw [mul_comm, ← parabolicInvKernel_apply]
    linarith [hfd']
  rw [show (fun x ↦ fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, x)
      (1, 0)) = lx1 from rfl, hfwd_eq, map_add, map_smul, backsteppingInverseL2_forward,
    backsteppingInverseL2_inv_at_one]

/-- Error-system forward backstepping equivalence: if $\tilde{u}$ solves the error PDE
$\tilde{u}_t = \tilde{u}_{xx} + \lambda \tilde{u} - k(1, \cdot)\tilde{u}_x(1, t)$ with zero
Dirichlet boundaries on $[t_0, \infty)$, then $\tilde{w} = (I + V_l^*)\tilde{u}$ solves the
homogeneous Dirichlet heat equation $\tilde{w}_t = \tilde{w}_{xx}$ on $[t_0, \infty)$. -/
theorem isStrongDirichletHeatSol_backsteppingForwardH2_of_error {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) {t₀ : ℝ} {uTilde : ℝ → H2₀}
    (hu : IsStrongDirichletHeatSol lam hlam.continuousOn (fun _ ↦ 0)
      (fun t ↦ -(h2DerivRep (uTilde t) ⟨1, by norm_num⟩) •
        spatialSliceLp (parabolicObsGain (parabolicKernel lam))) t₀ uTilde) :
    IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const (fun _ ↦ 0) (fun _ ↦ 0) t₀
      (fun t ↦ backsteppingForwardH2 lam hlam (uTilde t)) := by
  refine
    { continuousOn_h2 := (backsteppingForwardH2 lam hlam).continuous.comp_continuousOn
        hu.continuousOn_h2
      bc_left := fun t ht ↦ by
        rw [h2Rep_backsteppingForwardH2_zero, hu.bc_left t ht]
      bc_right := fun t ht ↦ by
        rw [h2Rep_backsteppingForwardH2_one, hu.bc_right t ht]
      pde := fun t ht ↦ ?_ }
  have hd := hasDerivWithinAt_value_backsteppingForward hlam (hu.pde t ht)
  refine hd.congr_deriv ?_
  rw [lamMulLp_zero_eq_zero, add_zero, add_zero, map_add, map_smul,
    backsteppingForwardL2_parabolicObsGain hlam, h2SecondDerivLp_backsteppingForwardH2 hlam,
    hu.bc_right t ht, zero_smul, add_zero, neg_smul]
  abel

/-- Error-system inverse backstepping equivalence: if $\tilde{w}$ solves the homogeneous
Dirichlet heat equation $\tilde{w}_t = \tilde{w}_{xx}$ on $[t_0, \infty)$, then
$\tilde{u} = (I - V_k^*)\tilde{w}$ solves the error PDE
$\tilde{u}_t = \tilde{u}_{xx} + \lambda \tilde{u} - k(1, \cdot)\tilde{u}_x(1, t)$ with zero
Dirichlet boundaries on $[t_0, \infty)$. -/
theorem isStrongDirichletHeatSol_backsteppingInverseH2_of_error {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) {t₀ : ℝ} {wTilde : ℝ → H2₀}
    (hw : IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const (fun _ ↦ 0) (fun _ ↦ 0)
      t₀ wTilde) :
    IsStrongDirichletHeatSol lam hlam.continuousOn (fun _ ↦ 0)
      (fun t ↦ -(h2DerivRep (backsteppingInverseH2 lam hlam (wTilde t)) ⟨1, by norm_num⟩) •
        spatialSliceLp (parabolicObsGain (parabolicKernel lam))) t₀
      (fun t ↦ backsteppingInverseH2 lam hlam (wTilde t)) := by
  refine
    { continuousOn_h2 := (backsteppingInverseH2 lam hlam).continuous.comp_continuousOn
        hw.continuousOn_h2
      bc_left := fun t ht ↦ by
        rw [h2Rep_backsteppingInverseH2_zero, hw.bc_left t ht]
      bc_right := fun t ht ↦ by
        rw [h2Rep_backsteppingInverseH2_one, hw.bc_right t ht]
      pde := fun t ht ↦ ?_ }
  have hd := hasDerivWithinAt_value_backsteppingInverse hlam (hw.pde t ht)
  refine hd.congr_deriv ?_
  rw [lamMulLp_zero_eq_zero, add_zero, add_zero]
  have h1 := h2SecondDerivLp_backsteppingInverseH2 hlam (wTilde t)
  rw [hw.bc_right t ht, zero_smul, sub_zero] at h1
  have hdu1 : h2DerivRep (backsteppingInverseH2 lam hlam (wTilde t)) ⟨1, by norm_num⟩ =
      h2DerivRep (wTilde t) ⟨1, by norm_num⟩ := by
    rw [h2DerivRep_backsteppingInverseH2_one, hw.bc_right t ht, mul_zero, add_zero]
  rw [hdu1, parabolicObsGain_def, neg_smul, ← sub_eq_add_neg,
    show (fun x ↦ parabolicKernel lam 1 x) = parabolicKernel lam 1 from rfl, h1]
  abel

/-- Observer-to-target forward backstepping equivalence: if $\hat{u}$ solves the observer PDE
with boundary control $U(t)$ and injection $k(1, \cdot)[u_x(1, t) - \hat{u}_x(1, t)]$, then
$\hat{w} = (I + V_l^*)\hat{u}$ solves the forced heat equation
$\hat{w}_t = \hat{w}_{xx} + F_{\mathrm{target}}(t)$ with $\hat{w}(0, t) = 0$ and
$\hat{w}(1, t) = U(t)$. -/
theorem isStrongDirichletHeatSol_backsteppingForwardH2_of_obs {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) {U : ℝ → ℝ} {t₀ : ℝ} {u uHat : ℝ → H2₀}
    (huHat : IsStrongDirichletHeatSol lam hlam.continuousOn U
      (fun t ↦ (h2DerivRep (u t) ⟨1, by norm_num⟩ - h2DerivRep (uHat t) ⟨1, by norm_num⟩) •
        spatialSliceLp (parabolicObsGain (parabolicKernel lam))) t₀ uHat) :
    IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const U
      (parabolicObsTargetForcing lam U u) t₀
      (fun t ↦ backsteppingForwardH2 lam hlam (uHat t)) := by
  refine
    { continuousOn_h2 := (backsteppingForwardH2 lam hlam).continuous.comp_continuousOn
        huHat.continuousOn_h2
      bc_left := fun t ht ↦ by
        rw [h2Rep_backsteppingForwardH2_zero, huHat.bc_left t ht]
      bc_right := fun t ht ↦ by
        rw [h2Rep_backsteppingForwardH2_one, huHat.bc_right t ht]
      pde := fun t ht ↦ ?_ }
  have hd := hasDerivWithinAt_value_backsteppingForward hlam (huHat.pde t ht)
  refine hd.congr_deriv ?_
  rw [lamMulLp_zero_eq_zero, add_zero, map_add, map_smul,
    backsteppingForwardL2_parabolicObsGain hlam, h2SecondDerivLp_backsteppingForwardH2 hlam,
    huHat.bc_right t ht, parabolicObsTargetForcing_def, sub_smul]
  abel

/-- Target-to-observer inverse backstepping equivalence: if $\hat{w}$ solves the forced target
heat equation $\hat{w}_t = \hat{w}_{xx} + F_{\mathrm{target}}(t)$ with $\hat{w}(0, t) = 0$ and
$\hat{w}(1, t) = U(t)$, then $\hat{u} = (I - V_k^*)\hat{w}$ solves the observer PDE
$\hat{u}_t = \hat{u}_{xx} + \lambda \hat{u} + k(1, \cdot)[u_x(1, t) - \hat{u}_x(1, t)]$. -/
theorem isStrongDirichletHeatSol_backsteppingInverseH2_of_target {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) {U : ℝ → ℝ} {t₀ : ℝ} {u wHat : ℝ → H2₀}
    (hwHat : IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const U
      (parabolicObsTargetForcing lam U u) t₀ wHat) :
    IsStrongDirichletHeatSol lam hlam.continuousOn U
      (fun t ↦ (h2DerivRep (u t) ⟨1, by norm_num⟩ -
          h2DerivRep (backsteppingInverseH2 lam hlam (wHat t)) ⟨1, by norm_num⟩) •
        spatialSliceLp (parabolicObsGain (parabolicKernel lam))) t₀
      (fun t ↦ backsteppingInverseH2 lam hlam (wHat t)) := by
  refine
    { continuousOn_h2 := (backsteppingInverseH2 lam hlam).continuous.comp_continuousOn
        hwHat.continuousOn_h2
      bc_left := fun t ht ↦ by
        rw [h2Rep_backsteppingInverseH2_zero, hwHat.bc_left t ht]
      bc_right := fun t ht ↦ by
        rw [h2Rep_backsteppingInverseH2_one, hwHat.bc_right t ht]
      pde := fun t ht ↦ ?_ }
  have hd := hasDerivWithinAt_value_backsteppingInverse hlam (hwHat.pde t ht)
  refine hd.congr_deriv ?_
  rw [lamMulLp_zero_eq_zero, add_zero, parabolicObsTargetForcing_def, map_add, map_sub,
    map_smul, map_smul, backsteppingInverseL2_inv_at_one hlam,
    backsteppingInverseL2_inv_fst_at_one hlam]
  have h1 := h2SecondDerivLp_backsteppingInverseH2 hlam (wHat t)
  rw [hwHat.bc_right t ht] at h1
  have hdu1 : h2DerivRep (backsteppingInverseH2 lam hlam (wHat t)) ⟨1, by norm_num⟩ =
      h2DerivRep (wHat t) ⟨1, by norm_num⟩ + parabolicKernel lam 1 1 * U t := by
    rw [h2DerivRep_backsteppingInverseH2_one, hwHat.bc_right t ht]
  rw [hdu1, parabolicObsGain_def, smul_add, smul_smul, mul_comm (U t) (parabolicKernel lam 1 1),
    sub_smul, add_smul, h1]
  abel

end StrongPDEEquivalence

end Papers.arxiv_2401_02516

end
