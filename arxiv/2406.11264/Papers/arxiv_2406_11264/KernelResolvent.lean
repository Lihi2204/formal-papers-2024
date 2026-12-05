module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11264.KernelUniqueness

import PaperLib.Analysis.IntegralEquation.Volterra.Defs
import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Backstepping Kernel Resolvent Identities and Two-Sided Volterra Inversion

Establishes the triangular Fubini swap `integral_triangular_swap`, the resolvent integral
identities for the inverse feedback kernel `kernelL` and inverse observer kernel `kernelN`
(`kernelL_resolvent_eq`, `kernelN_resolvent_eq`), the Robin-boundary derivative formula
`partialSnd_kernelN_zero` for `n_z(x, 0)`, and the two-sided Volterra inversion theorems on
`[0, 1]` and `qtClosed T` for both `(kernelK, kernelL)` and `(kernelM, kernelN)`.

All results are proved under standard Lean axioms using kernel uniqueness from
`KernelUniqueness` and Volterra second-kind uniqueness from
`PaperLib.Analysis.IntegralEquation.Volterra.Resolvent`.

## Main declarations

* `integral_triangular_swap`: Dirichlet–Fubini swap on `{ (z, ξ) | a ≤ ξ ≤ z ≤ b }`.
* `kernelL_resolvent_eq`, `kernelN_resolvent_eq`: Volterra resolvent identities on
  `kernelTriangle`.
* `partialSnd_kernelN_zero`: boundary derivative `n_z(x, 0)` formula on `[0, 1]`.
* `volterraBwd01_volterraFwd01_eqOn`, `volterraFwd01_volterraBwd01_eqOn`,
  `volterraBwd_volterraFwd_kernelK_eqOn`, `volterraFwd_volterraBwd_kernelL_eqOn`: two-sided
  feedback Volterra inversion.
* `volterraBwd01_volterraFwd01_kernelM_eqOn`, `volterraFwd01_volterraBwd01_kernelN_eqOn`,
  `volterraBwd_volterraFwd_kernelM_eqOn`, `volterraFwd_volterraBwd_kernelN_eqOn`: two-sided
  observer Volterra inversion.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §3 Lemma
  `lem.1'` `(10)`-`(11)`, §4 Lemma `lem.2'` `(31)`-`(32)`, §5 Lemma `observer inverse transfer`
  `(36)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Triangular Fubini Swap and Smooth Kernel Convolution Calculus -/

/-- Triangular Fubini–Dirichlet swap for continuous functions on `[a, b] × [a, b]`. -/
theorem integral_triangular_swap {H : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hH : ContinuousOn H (Icc a b ×ˢ Icc a b)) :
    (∫ z in a..b, ∫ ξ in a..z, H (z, ξ)) = ∫ ξ in a..b, ∫ z in ξ..b, H (z, ξ) := by
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let F : ℝ × ℝ → ℝ := T.indicator H
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hT_meas : MeasurableSet T := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hH_int : IntegrableOn H (Ioc a b ×ˢ Ioc a b) volume :=
    (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hF_int : Integrable F (μ.prod μ) := by
    have hprod : μ.prod μ = volume.restrict (Ioc a b ×ˢ Ioc a b) := by
      dsimp [μ]
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hprod]
    exact (hH_int.indicator hT_meas).integrable
  have hswap : (∫ z, ∫ ξ, F (z, ξ) ∂μ ∂μ) = ∫ ξ, ∫ z, F (z, ξ) ∂μ ∂μ :=
    MeasureTheory.integral_integral_swap hF_int
  have hL : (∫ z in a..b, ∫ ξ in a..z, H (z, ξ)) = ∫ z, ∫ ξ, F (z, ξ) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun z hz ↦ ?_)
    rw [intervalIntegral.integral_of_le hz.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hz.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
    simp only [F, T, Set.indicator_apply, Set.mem_Ioc, Set.mem_ofPred_eq]
    by_cases hle : ξ ≤ z
    · simp [hle, hξ.1]
    · simp [hle]
  have hR : (∫ ξ in a..b, ∫ z in ξ..b, H (z, ξ)) = ∫ ξ, ∫ z, F (z, ξ) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
    rw [intervalIntegral.integral_of_le hξ.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hξ.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {z : ℝ | ¬ z ≠ ξ} = 0 by simp)] with z hzne hz
    simp only [F, T, Set.indicator_apply, Set.mem_Ioc, Set.mem_ofPred_eq]
    by_cases hlt : ξ < z
    · simp [hlt, hlt.le, hz.2]
    · have hle : ¬ ξ ≤ z := fun h ↦ hlt (lt_of_le_of_ne h hzne.symm)
      simp [hlt, hle]
  rw [hL, hR, hswap]

private theorem intervalIntegral_eq_zero_one (f : ℝ → ℝ) (v u : ℝ) :
    (∫ ξ in v..u, f ξ) = (u - v) * ∫ s in (0 : ℝ)..1, f (v + (u - v) * s) := by
  rcases eq_or_ne (u - v) 0 with huv | huv
  · have heq : u = v := sub_eq_zero.mp huv
    subst heq
    simp
  · have hmul := intervalIntegral.integral_comp_mul_left (fun t ↦ f (v + t)) huv
      (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one] at hmul
    have hadd := intervalIntegral.integral_comp_add_left f v (a := (0 : ℝ)) (b := u - v)
    rw [add_zero, add_sub_cancel] at hadd
    have hmul' := congrArg (fun x ↦ (u - v) * x) hmul
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ huv, one_mul] at hmul'
    rw [hmul', hadd]

private theorem contDiff_intervalIntegral_endpoints {F : (ℝ × ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) {α β : ℝ × ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ ξ in α p..β p, F (p, ξ)) := by
  let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    (β q.1 - α q.1) * F (q.1, α q.1 + (β q.1 - α q.1) * q.2)
  have hdiff : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ β q.1 - α q.1) :=
    (hβ.sub hα).comp contDiff_fst
  have harg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
      (q.1, α q.1 + (β q.1 - α q.1) * q.2)) :=
    contDiff_fst.prodMk ((hα.comp contDiff_fst).add (hdiff.mul contDiff_snd))
  have hH : ContDiff ℝ ∞ H := hdiff.mul (hF.comp harg)
  have heq : (fun p : ℝ × ℝ ↦ ∫ ξ in α p..β p, F (p, ξ)) =
      fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, H (p, s) := by
    ext p
    rw [intervalIntegral_eq_zero_one (fun ξ ↦ F (p, ξ)) (α p) (β p),
      ← intervalIntegral.integral_const_mul]
  rw [heq]
  exact contDiff_intervalIntegral_zero_one hH

private def convKern (A B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ ξ in p.2..p.1, A (p.1, ξ) * B (ξ, p.2)

private theorem contDiff_convKern {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (convKern A B) := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ A (q.1.1, q.2) * B (q.2, q.1.2)
  have hF : ContDiff ℝ ∞ F :=
    (hA.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).mul
      (hB.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
  exact contDiff_intervalIntegral_endpoints hF contDiff_snd contDiff_fst

private theorem partialFst_convKern {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (x z : ℝ) :
    partialFst (convKern A B) (x, z) =
      A (x, x) * B (x, z) + convKern (partialFst A) B (x, z) := by
  let G : ℝ × ℝ → ℝ := fun p ↦ ∫ ξ in z..p.2, A (p.1, ξ) * B (ξ, z)
  have hF : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ A (q.1.1, q.2) * B (q.2, z)) :=
    (hA.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).mul
      (hB.comp (contDiff_snd.prodMk contDiff_const))
  have hG : ContDiff ℝ ∞ G :=
    contDiff_intervalIntegral_endpoints hF contDiff_const contDiff_snd
  have hG_fst : partialFst G (x, x) = ∫ ξ in z..x, partialFst A (x, ξ) * B (ξ, z) := by
    let K : ℝ × ℝ → ℝ := fun q ↦ A (q.1, q.2) * B (q.2, z)
    have hK_cd : ContDiff ℝ ∞ K :=
      hA.mul (hB.comp (contDiff_snd.prodMk contDiff_const))
    have hK : ContDiffOn ℝ 1 K univ := (hK_cd.of_le (by simp)).contDiffOn
    have hres := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hK
      (x₀ := x) (a := z) (b := x) (subset_univ _)).2
    rw [partialFst_def]
    change deriv (fun y ↦ ∫ ξ in z..x, K (y, ξ)) x = _
    rw [hres.deriv]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    have hdA : HasDerivAt (fun y ↦ A (y, ξ)) (partialFst A (x, ξ)) x := by
      have hd := (hA.differentiable (by simp) (x, ξ)).hasFDerivAt
      simpa [hd.partialFst_eq] using hd.hasDerivAt_fst
    have hd_slice : HasDerivAt (fun y ↦ K (y, ξ)) (partialFst A (x, ξ) * B (ξ, z)) x :=
      hdA.mul_const (B (ξ, z))
    have hd_full : HasDerivAt (fun y ↦ K (y, ξ)) (fderiv ℝ K (x, ξ) (1, 0)) x :=
      (hK_cd.differentiable (by simp) (x, ξ)).hasFDerivAt.hasDerivAt_fst
    exact hd_full.unique hd_slice
  have hG_snd : partialSnd G (x, x) = A (x, x) * B (x, z) := by
    let g : ℝ → ℝ := fun ξ ↦ A (x, ξ) * B (ξ, z)
    have hg : Continuous g :=
      (hA.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hB.continuous.comp (continuous_id.prodMk continuous_const))
    have hftc := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable z x)
      (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
    rw [partialSnd_def]
    change deriv (fun u ↦ ∫ ξ in z..u, g ξ) x = g x
    exact hftc.deriv
  have hcurve := hasDerivAt_comp_curve isOpen_univ (hG.of_le (by simp)).contDiffOn
    (x := id) (y := id) (x' := 1) (y' := 1) (t := x) (mem_univ _)
    (hasDerivAt_id x) (hasDerivAt_id x)
  have hdiag : (fun y ↦ G (id y, id y)) = fun y ↦ convKern A B (y, z) := rfl
  rw [hdiag, one_smul, one_smul] at hcurve
  rw [partialFst_def]
  change deriv (fun y ↦ convKern A B (y, z)) x = _
  rw [hcurve.deriv]
  dsimp only [id_eq]
  rw [hG_fst, hG_snd, convKern]
  ring

private theorem partialSnd_convKern {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (x z : ℝ) :
    partialSnd (convKern A B) (x, z) =
      -(A (x, z) * B (z, z)) + convKern A (partialSnd B) (x, z) := by
  let G : ℝ × ℝ → ℝ := fun p ↦ ∫ ξ in p.1..x, A (x, ξ) * B (ξ, p.2)
  have hF : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ A (x, q.2) * B (q.2, q.1.2)) :=
    (hA.comp (contDiff_const.prodMk contDiff_snd)).mul
      (hB.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
  have hG : ContDiff ℝ ∞ G :=
    contDiff_intervalIntegral_endpoints hF contDiff_fst contDiff_const
  have hG_fst : partialFst G (z, z) = -(A (x, z) * B (z, z)) := by
    let g : ℝ → ℝ := fun ξ ↦ A (x, ξ) * B (ξ, z)
    have hg : Continuous g :=
      (hA.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hB.continuous.comp (continuous_id.prodMk continuous_const))
    have hftc := intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable z x)
      (hg.stronglyMeasurableAtFilter volume (𝓝 z)) hg.continuousAt
    rw [partialFst_def]
    change deriv (fun v ↦ ∫ ξ in v..x, g ξ) z = -g z
    exact hftc.deriv
  have hG_snd : partialSnd G (z, z) = ∫ ξ in z..x, A (x, ξ) * partialSnd B (ξ, z) := by
    let K : ℝ × ℝ → ℝ := fun q ↦ A (x, q.2) * B (q.2, q.1)
    have hK_cd : ContDiff ℝ ∞ K :=
      (hA.comp (contDiff_const.prodMk contDiff_snd)).mul
        (hB.comp (contDiff_snd.prodMk contDiff_fst))
    have hK : ContDiffOn ℝ 1 K univ := (hK_cd.of_le (by simp)).contDiffOn
    have hres := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hK
      (x₀ := z) (a := z) (b := x) (subset_univ _)).2
    rw [partialSnd_def]
    change deriv (fun w ↦ ∫ ξ in z..x, K (w, ξ)) z = _
    rw [hres.deriv]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    have hdB : HasDerivAt (fun w ↦ B (ξ, w)) (partialSnd B (ξ, z)) z := by
      have hd := (hB.differentiable (by simp) (ξ, z)).hasFDerivAt
      simpa [hd.partialSnd_eq] using hd.hasDerivAt_snd
    have hd_slice : HasDerivAt (fun w ↦ K (w, ξ)) (A (x, ξ) * partialSnd B (ξ, z)) z :=
      hdB.const_mul (A (x, ξ))
    have hd_full : HasDerivAt (fun w ↦ K (w, ξ)) (fderiv ℝ K (z, ξ) (1, 0)) z :=
      (hK_cd.differentiable (by simp) (z, ξ)).hasFDerivAt.hasDerivAt_fst
    exact hd_full.unique hd_slice
  have hcurve := hasDerivAt_comp_curve isOpen_univ (hG.of_le (by simp)).contDiffOn
    (x := id) (y := id) (x' := 1) (y' := 1) (t := z) (mem_univ _)
    (hasDerivAt_id z) (hasDerivAt_id z)
  have hdiag : (fun w ↦ G (id w, id w)) = fun w ↦ convKern A B (x, w) := rfl
  rw [hdiag, one_smul, one_smul] at hcurve
  rw [partialSnd_def]
  change deriv (fun w ↦ convKern A B (x, w)) z = _
  rw [hcurve.deriv]
  dsimp only [id_eq]
  rw [hG_fst, hG_snd, convKern]

private theorem partialFst_partialFst_convKern {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (x z : ℝ) :
    partialFst (partialFst (convKern A B)) (x, z) =
      (partialFst A (x, x) + partialSnd A (x, x)) * B (x, z) +
        A (x, x) * partialFst B (x, z) +
        partialFst A (x, x) * B (x, z) +
        convKern (partialFst (partialFst A)) B (x, z) := by
  have heq : partialFst (convKern A B) =
      fun p ↦ A (p.1, p.1) * B p + convKern (partialFst A) B p := by
    ext p
    exact partialFst_convKern hA hB p.1 p.2
  have hA1 : ContDiff ℝ ∞ (partialFst A) := contDiff_partialFst (n := ∞) hA
  have hD_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ A (p.1, p.1) * B p) :=
    (hA.comp (contDiff_fst.prodMk contDiff_fst)).mul hB
  have hC_cd : ContDiff ℝ ∞ (convKern (partialFst A) B) := contDiff_convKern hA1 hB
  have hd_D : DifferentiableAt ℝ (fun y ↦ A (y, y) * B (y, z)) x :=
    (hD_cd.differentiable (by simp) (x, z)).hasFDerivAt.hasDerivAt_fst.differentiableAt
  have hd_C : DifferentiableAt ℝ (fun y ↦ convKern (partialFst A) B (y, z)) x :=
    (hC_cd.differentiable (by simp) (x, z)).hasFDerivAt.hasDerivAt_fst.differentiableAt
  rw [heq, partialFst_add hd_D hd_C, partialFst_convKern hA1 hB x z]
  have hAdiag : HasDerivAt (fun y ↦ A (y, y)) (partialFst A (x, x) + partialSnd A (x, x)) x := by
    have hc := hasDerivAt_comp_curve isOpen_univ (hA.of_le (by simp)).contDiffOn
      (x := id) (y := id) (x' := 1) (y' := 1) (t := x) (mem_univ _)
      (hasDerivAt_id x) (hasDerivAt_id x)
    simpa using hc
  have hBx : HasDerivAt (fun y ↦ B (y, z)) (partialFst B (x, z)) x := by
    have hd := (hB.differentiable (by simp) (x, z)).hasFDerivAt
    simpa [hd.partialFst_eq] using hd.hasDerivAt_fst
  have hD_val : partialFst (fun p : ℝ × ℝ ↦ A (p.1, p.1) * B p) (x, z) =
      (partialFst A (x, x) + partialSnd A (x, x)) * B (x, z) +
        A (x, x) * partialFst B (x, z) := by
    rw [partialFst_def]
    exact (hAdiag.mul hBx).deriv
  rw [hD_val]
  ring

private theorem partialSnd_partialSnd_convKern {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (x z : ℝ) :
    partialSnd (partialSnd (convKern A B)) (x, z) =
      -(partialSnd A (x, z) * B (z, z)) -
        A (x, z) * (partialFst B (z, z) + partialSnd B (z, z)) -
        A (x, z) * partialSnd B (z, z) +
        convKern A (partialSnd (partialSnd B)) (x, z) := by
  have heq : partialSnd (convKern A B) =
      fun p ↦ -(A p * B (p.2, p.2)) + convKern A (partialSnd B) p := by
    ext p
    exact partialSnd_convKern hA hB p.1 p.2
  have hB1 : ContDiff ℝ ∞ (partialSnd B) := contDiff_partialSnd (n := ∞) hB
  have hD_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ -(A p * B (p.2, p.2))) :=
    (hA.mul (hB.comp (contDiff_snd.prodMk contDiff_snd))).neg
  have hC_cd : ContDiff ℝ ∞ (convKern A (partialSnd B)) := contDiff_convKern hA hB1
  have hd_D : DifferentiableAt ℝ (fun w ↦ -(A (x, w) * B (w, w))) z :=
    (hD_cd.differentiable (by simp) (x, z)).hasFDerivAt.hasDerivAt_snd.differentiableAt
  have hd_C : DifferentiableAt ℝ (fun w ↦ convKern A (partialSnd B) (x, w)) z :=
    (hC_cd.differentiable (by simp) (x, z)).hasFDerivAt.hasDerivAt_snd.differentiableAt
  rw [heq, partialSnd_add hd_D hd_C, partialSnd_convKern hA hB1 x z]
  have hBdiag : HasDerivAt (fun w ↦ B (w, w)) (partialFst B (z, z) + partialSnd B (z, z)) z := by
    have hc := hasDerivAt_comp_curve isOpen_univ (hB.of_le (by simp)).contDiffOn
      (x := id) (y := id) (x' := 1) (y' := 1) (t := z) (mem_univ _)
      (hasDerivAt_id z) (hasDerivAt_id z)
    simpa using hc
  have hAz : HasDerivAt (fun w ↦ A (x, w)) (partialSnd A (x, z)) z := by
    have hd := (hA.differentiable (by simp) (x, z)).hasFDerivAt
    simpa [hd.partialSnd_eq] using hd.hasDerivAt_snd
  have hD_val : partialSnd (fun p : ℝ × ℝ ↦ -(A p * B (p.2, p.2))) (x, z) =
      -(partialSnd A (x, z) * B (z, z) +
        A (x, z) * (partialFst B (z, z) + partialSnd B (z, z))) := by
    rw [partialSnd_def]
    exact (hAz.mul hBdiag).neg.deriv
  rw [hD_val]
  ring

private theorem wave_convKern {c₀ : ℝ} {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hApde : ∀ p ∈ kernelTriangle,
      partialFst (partialFst A) p - partialSnd (partialSnd A) p = -c₀ * A p)
    (hBpde : ∀ p ∈ kernelTriangle,
      partialFst (partialFst B) p - partialSnd (partialSnd B) p = c₀ * B p)
    (hAdiag : ∀ x ∈ Icc (0 : ℝ) 1, partialFst A (x, x) + partialSnd A (x, x) = -(c₀ / 2))
    (hBdiag : ∀ x ∈ Icc (0 : ℝ) 1, partialFst B (x, x) + partialSnd B (x, x) = -(c₀ / 2))
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) :
    partialFst (partialFst (convKern A B)) p - partialSnd (partialSnd (convKern A B)) p =
      -c₀ * B p - c₀ * A p := by
  rcases p with ⟨x, z⟩
  rw [mem_kernelTriangle_iff] at hp
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hp.2.1, hp.2.2⟩
  have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.1.trans hp.2.2⟩
  have hA1 : ContDiff ℝ ∞ (partialSnd A) := contDiff_partialSnd (n := ∞) hA
  have hB1 : ContDiff ℝ ∞ (partialFst B) := contDiff_partialFst (n := ∞) hB
  let Φ : ℝ → ℝ := fun ξ ↦ partialSnd A (x, ξ) * B (ξ, z) - A (x, ξ) * partialFst B (ξ, z)
  have hΦ : ∀ ξ : ℝ, HasDerivAt Φ
      (partialSnd (partialSnd A) (x, ξ) * B (ξ, z) -
        A (x, ξ) * partialFst (partialFst B) (ξ, z)) ξ := by
    intro ξ
    have d1 : HasDerivAt (fun t ↦ partialSnd A (x, t)) (partialSnd (partialSnd A) (x, ξ)) ξ := by
      have hd := (hA1.differentiable (by simp) (x, ξ)).hasFDerivAt
      simpa [hd.partialSnd_eq] using hd.hasDerivAt_snd
    have d2 : HasDerivAt (fun t ↦ B (t, z)) (partialFst B (ξ, z)) ξ := by
      have hd := (hB.differentiable (by simp) (ξ, z)).hasFDerivAt
      simpa [hd.partialFst_eq] using hd.hasDerivAt_fst
    have d3 : HasDerivAt (fun t ↦ A (x, t)) (partialSnd A (x, ξ)) ξ := by
      have hd := (hA.differentiable (by simp) (x, ξ)).hasFDerivAt
      simpa [hd.partialSnd_eq] using hd.hasDerivAt_snd
    have d4 : HasDerivAt (fun t ↦ partialFst B (t, z)) (partialFst (partialFst B) (ξ, z)) ξ := by
      have hd := (hB1.differentiable (by simp) (ξ, z)).hasFDerivAt
      simpa [hd.partialFst_eq] using hd.hasDerivAt_fst
    exact ((d1.mul d2).sub (d3.mul d4)).congr_deriv (by ring)
  have hA2 : ContDiff ℝ ∞ (partialSnd (partialSnd A)) := contDiff_partialSnd (n := ∞) hA1
  have hB2 : ContDiff ℝ ∞ (partialFst (partialFst B)) := contDiff_partialFst (n := ∞) hB1
  have hc_rhs : Continuous (fun ξ : ℝ ↦
      partialSnd (partialSnd A) (x, ξ) * B (ξ, z) -
        A (x, ξ) * partialFst (partialFst B) (ξ, z)) :=
    ((hA2.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hB.continuous.comp (continuous_id.prodMk continuous_const))).sub
      ((hA.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hB2.continuous.comp (continuous_id.prodMk continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ hΦ ξ) (hc_rhs.intervalIntegrable z x)
  have hint_eq : convKern (partialFst (partialFst A)) B (x, z) -
      convKern A (partialSnd (partialSnd B)) (x, z) =
      ∫ ξ in z..x, (partialSnd (partialSnd A) (x, ξ) * B (ξ, z) -
        A (x, ξ) * partialFst (partialFst B) (ξ, z)) := by
    have hA2f : ContDiff ℝ ∞ (partialFst (partialFst A)) :=
      contDiff_partialFst (n := ∞) (contDiff_partialFst (n := ∞) hA)
    have hB2s : ContDiff ℝ ∞ (partialSnd (partialSnd B)) :=
      contDiff_partialSnd (n := ∞) (contDiff_partialSnd (n := ∞) hB)
    have hc1 : Continuous (fun ξ : ℝ ↦ partialFst (partialFst A) (x, ξ) * B (ξ, z)) :=
      (hA2f.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hB.continuous.comp (continuous_id.prodMk continuous_const))
    have hc2 : Continuous (fun ξ : ℝ ↦ A (x, ξ) * partialSnd (partialSnd B) (ξ, z)) :=
      (hA.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hB2s.continuous.comp (continuous_id.prodMk continuous_const))
    rw [convKern, convKern, ← intervalIntegral.integral_sub (hc1.intervalIntegrable z x)
      (hc2.intervalIntegrable z x)]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le hp.2.1] at hξ
    have hxξ : (x, ξ) ∈ kernelTriangle :=
      mem_kernelTriangle_iff.2 ⟨hp.1.trans hξ.1, hξ.2, hp.2.2⟩
    have hξz : (ξ, z) ∈ kernelTriangle :=
      mem_kernelTriangle_iff.2 ⟨hp.1, hξ.1, hξ.2.trans hp.2.2⟩
    have h1 := hApde (x, ξ) hxξ
    have h2 := hBpde (ξ, z) hξz
    have h1' := congrArg (· * B (ξ, z)) h1
    have h2' := congrArg (A (x, ξ) * ·) h2
    rw [sub_mul] at h1'
    rw [mul_sub] at h2'
    linarith
  rw [partialFst_partialFst_convKern hA hB x z, partialSnd_partialSnd_convKern hA hB x z]
  have hdA := congrArg (· * B (x, z)) (hAdiag x hx1)
  have hdB := congrArg (A (x, z) * ·) (hBdiag z hz1)
  rw [add_mul] at hdA
  rw [mul_add] at hdB
  dsimp only [Φ] at hftc
  have hdiff := hint_eq.trans hftc
  linarith

/-! ### 2. Resolvent Identities for `kernelL` and `kernelN` -/

private theorem isKernelKTypeSolOn_zero (q : ℝ) : IsKernelKTypeSolOn 0 0 q 0 := by
  rw [isKernelKTypeSolOn_iff]
  refine ⟨contDiffOn_const, fun p hp ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, rfl⟩
  · have heq : (triPartialFst (0 : ℝ × ℝ → ℝ)) = 0 := by
      ext q'
      simp [triPartialFst_def]
    have heq2 : (triPartialSnd (0 : ℝ × ℝ → ℝ)) = 0 := by
      ext q'
      simp [triPartialSnd_def]
    simp [heq, heq2]
  · simp [triPartialFst_def, triPartialSnd_def]
  · simp [triPartialSnd_def]

private theorem isKernelMTypeSolOn_zero : IsKernelMTypeSolOn 0 0 0 := by
  rw [isKernelMTypeSolOn_iff]
  refine ⟨contDiffOn_const, fun p hp ↦ ?_, fun x hx ↦ ?_, fun z _ ↦ rfl⟩
  · have heq : (triPartialFst (0 : ℝ × ℝ → ℝ)) = 0 := by
      ext q'
      simp [triPartialFst_def]
    have heq2 : (triPartialSnd (0 : ℝ × ℝ → ℝ)) = 0 := by
      ext q'
      simp [triPartialSnd_def]
    simp [heq, heq2]
  · simp [triPartialFst_def, triPartialSnd_def]

private theorem partialFst_sub_contDiff {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    partialFst (fun p ↦ F p - G p) = fun p ↦ partialFst F p - partialFst G p := by
  ext p
  exact partialFst_sub
    ((hF.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst.differentiableAt)
    ((hG.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst.differentiableAt)

private theorem partialSnd_sub_contDiff {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    partialSnd (fun p ↦ F p - G p) = fun p ↦ partialSnd F p - partialSnd G p := by
  ext p
  exact partialSnd_sub
    ((hF.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd.differentiableAt)
    ((hG.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd.differentiableAt)

private theorem partialFst_add_sub_contDiff {F G H : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (p : ℝ × ℝ) :
    partialFst (fun q ↦ F q + G q - H q) p =
      partialFst F p + partialFst G p - partialFst H p := by
  have dF : DifferentiableAt ℝ (fun x ↦ F (x, p.2)) p.1 :=
    (hF.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst.differentiableAt
  have dG : DifferentiableAt ℝ (fun x ↦ G (x, p.2)) p.1 :=
    (hG.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst.differentiableAt
  have dH : DifferentiableAt ℝ (fun x ↦ H (x, p.2)) p.1 :=
    (hH.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst.differentiableAt
  rw [partialFst_sub (dF.add dG) dH, partialFst_add dF dG]

private theorem partialSnd_add_sub_contDiff {F G H : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ F q + G q - H q) p =
      partialSnd F p + partialSnd G p - partialSnd H p := by
  have dF : DifferentiableAt ℝ (fun y ↦ F (p.1, y)) p.2 :=
    (hF.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd.differentiableAt
  have dG : DifferentiableAt ℝ (fun y ↦ G (p.1, y)) p.2 :=
    (hG.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd.differentiableAt
  have dH : DifferentiableAt ℝ (fun y ↦ H (p.1, y)) p.2 :=
    (hH.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd.differentiableAt
  rw [partialSnd_sub (dF.add dG) dH, partialSnd_add dF dG]

/-- Resolvent identity for the inverse feedback kernel `kernelL` on `kernelTriangle`. -/
theorem kernelL_resolvent_eq (c₀ q : ℝ) {x z : ℝ} (hp : (x, z) ∈ kernelTriangle) :
    kernelL c₀ q (x, z) =
      kernelK c₀ q (x, z) + ∫ ξ in z..x, kernelL c₀ q (x, ξ) * kernelK c₀ q (ξ, z) := by
  let L := kernelL c₀ q
  let K := kernelK c₀ q
  let LHat : ℝ × ℝ → ℝ := fun p ↦ K p + convKern L K p
  have hL_cd : ContDiff ℝ ∞ L := contDiff_kernelL c₀ q
  have hK_cd : ContDiff ℝ ∞ K := contDiff_kernelK c₀ q
  have hC_cd : ContDiff ℝ ∞ (convKern L K) := contDiff_convKern hL_cd hK_cd
  have hLH_cd : ContDiff ℝ ∞ LHat := hK_cd.add hC_cd
  have hL_sol := (isKernelKTypeSolOn_iff.1 (kernelL_isKernelKTypeSolOn c₀ q))
  have hK_sol := (isKernelKTypeSolOn_iff.1 (kernelK_isKernelKTypeSolOn c₀ q))
  have hL_cd2 : ContDiff ℝ 2 L := hL_cd.of_le (by simp)
  have hK_cd2 : ContDiff ℝ 2 K := hK_cd.of_le (by simp)
  have hL0 : L (0, 0) = 0 := hL_sol.2.2.2.2
  have hK0 : K (0, 0) = 0 := hK_sol.2.2.2.2
  have hLpde : ∀ p ∈ kernelTriangle,
      partialFst (partialFst L) p - partialSnd (partialSnd L) p = -c₀ * L p := by
    intro p hp'
    have h := hL_sol.2.1 p hp'
    rwa [triPartialFst_triPartialFst_eq_of_contDiff hL_cd2 hp',
      triPartialSnd_triPartialSnd_eq_of_contDiff hL_cd2 hp'] at h
  have hKpde : ∀ p ∈ kernelTriangle,
      partialFst (partialFst K) p - partialSnd (partialSnd K) p = c₀ * K p := by
    intro p hp'
    have h := hK_sol.2.1 p hp'
    rwa [triPartialFst_triPartialFst_eq_of_contDiff hK_cd2 hp',
      triPartialSnd_triPartialSnd_eq_of_contDiff hK_cd2 hp'] at h
  have hLdiag : ∀ t ∈ Icc (0 : ℝ) 1, partialFst L (t, t) + partialSnd L (t, t) = -(c₀ / 2) := by
    intro t ht
    have htt : (t, t) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨ht.1, le_rfl, ht.2⟩
    have h := hL_sol.2.2.1 t ht
    rwa [triPartialFst_eq_of_contDiff hL_cd2 htt, triPartialSnd_eq_of_contDiff hL_cd2 htt] at h
  have hKdiag : ∀ t ∈ Icc (0 : ℝ) 1, partialFst K (t, t) + partialSnd K (t, t) = -(c₀ / 2) := by
    intro t ht
    have htt : (t, t) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨ht.1, le_rfl, ht.2⟩
    have h := hK_sol.2.2.1 t ht
    rwa [triPartialFst_eq_of_contDiff hK_cd2 htt, triPartialSnd_eq_of_contDiff hK_cd2 htt] at h
  have hLrob : ∀ t ∈ Icc (0 : ℝ) 1, partialSnd L (t, 0) = q * L (t, 0) := by
    intro t ht
    have ht0 : (t, 0) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨le_rfl, ht.1, ht.2⟩
    have h := hL_sol.2.2.2.1 t ht
    rwa [triPartialSnd_eq_of_contDiff hL_cd2 ht0] at h
  have hKrob : ∀ t ∈ Icc (0 : ℝ) 1, partialSnd K (t, 0) = q * K (t, 0) := by
    intro t ht
    have ht0 : (t, 0) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨le_rfl, ht.1, ht.2⟩
    have h := hK_sol.2.2.2.1 t ht
    rwa [triPartialSnd_eq_of_contDiff hK_cd2 ht0] at h
  let E : ℝ × ℝ → ℝ := fun p ↦ LHat p - L p
  have hE_cd : ContDiff ℝ ∞ E := hLH_cd.sub hL_cd
  have hE_cd2 : ContDiff ℝ 2 E := hE_cd.of_le (by simp)
  have hE_fst : partialFst E = fun p ↦
      partialFst K p + partialFst (convKern L K) p - partialFst L p := by
    rw [show E = fun p ↦ LHat p - L p from rfl, partialFst_sub_contDiff hLH_cd hL_cd]
    ext p
    have h1 := partialFst_add
      ((hK_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst.differentiableAt)
      ((hC_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst.differentiableAt)
    change partialFst LHat p - partialFst L p = _
    rw [show LHat = fun q' ↦ K q' + convKern L K q' from rfl, h1]
  have hE_snd : partialSnd E = fun p ↦
      partialSnd K p + partialSnd (convKern L K) p - partialSnd L p := by
    rw [show E = fun p ↦ LHat p - L p from rfl, partialSnd_sub_contDiff hLH_cd hL_cd]
    ext p
    have h1 := partialSnd_add
      ((hK_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd.differentiableAt)
      ((hC_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd.differentiableAt)
    change partialSnd LHat p - partialSnd L p = _
    rw [show LHat = fun q' ↦ K q' + convKern L K q' from rfl, h1]
  have hE_sol : IsKernelKTypeSolOn 0 0 q E := by
    rw [isKernelKTypeSolOn_iff]
    refine ⟨hE_cd2.contDiffOn, ?_, ?_, ?_, ?_⟩
    · intro p hp'
      rw [triPartialFst_triPartialFst_eq_of_contDiff hE_cd2 hp',
        triPartialSnd_triPartialSnd_eq_of_contDiff hE_cd2 hp', hE_fst, hE_snd]
      rw [partialFst_add_sub_contDiff (contDiff_partialFst (n := ∞) hK_cd)
        (contDiff_partialFst (n := ∞) hC_cd) (contDiff_partialFst (n := ∞) hL_cd) p,
        partialSnd_add_sub_contDiff (contDiff_partialSnd (n := ∞) hK_cd)
        (contDiff_partialSnd (n := ∞) hC_cd) (contDiff_partialSnd (n := ∞) hL_cd) p]
      have hw := wave_convKern hL_cd hK_cd hLpde hKpde hLdiag hKdiag hp'
      linarith [hKpde p hp', hLpde p hp']
    · intro t ht
      have htt : (t, t) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨ht.1, le_rfl, ht.2⟩
      rw [triPartialFst_eq_of_contDiff hE_cd2 htt, triPartialSnd_eq_of_contDiff hE_cd2 htt,
        hE_fst, hE_snd]
      have hc1 := partialFst_convKern hL_cd hK_cd t t
      have hc2 := partialSnd_convKern hL_cd hK_cd t t
      simp only [convKern, intervalIntegral.integral_same, add_zero] at hc1 hc2
      linarith [hKdiag t ht, hLdiag t ht]
    · intro t ht
      have ht0 : (t, 0) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨le_rfl, ht.1, ht.2⟩
      rw [triPartialSnd_eq_of_contDiff hE_cd2 ht0, hE_snd]
      have hc2 := partialSnd_convKern hL_cd hK_cd t 0
      rw [hK0, mul_zero, neg_zero, zero_add] at hc2
      have hint : convKern L (partialSnd K) (t, 0) = q * convKern L K (t, 0) := by
        rw [convKern, convKern, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hξ
        have hξ1 : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans ht.2⟩
        rw [hKrob ξ hξ1]
        ring
      dsimp only [E, LHat]
      rw [hc2, hint, hKrob t ht, hLrob t ht]
      ring
    · simp [E, LHat, convKern, hK0, hL0]
  have hzero := isKernelKTypeSolOn_eqOn hE_sol (isKernelKTypeSolOn_zero q) hp
  exact (sub_eq_zero.mp hzero).symm

/-- Resolvent identity for the inverse observer kernel `kernelN` on `kernelTriangle`. -/
theorem kernelN_resolvent_eq (c₀ : ℝ) {x z : ℝ} (hp : (x, z) ∈ kernelTriangle) :
    kernelN c₀ (x, z) =
      kernelM c₀ (x, z) + ∫ ξ in z..x, kernelN c₀ (x, ξ) * kernelM c₀ (ξ, z) := by
  let N := kernelN c₀
  let M := kernelM c₀
  let NHat : ℝ × ℝ → ℝ := fun p ↦ M p + convKern N M p
  have hN_cd : ContDiff ℝ ∞ N := contDiff_kernelN c₀
  have hM_cd : ContDiff ℝ ∞ M := contDiff_kernelM c₀
  have hC_cd : ContDiff ℝ ∞ (convKern N M) := contDiff_convKern hN_cd hM_cd
  have hNH_cd : ContDiff ℝ ∞ NHat := hM_cd.add hC_cd
  have hN_sol := (isKernelMTypeSolOn_iff.1 (kernelN_isKernelMTypeSolOn c₀))
  have hM_sol := (isKernelMTypeSolOn_iff.1 (kernelM_isKernelMTypeSolOn c₀))
  have hN_cd2 : ContDiff ℝ 2 N := hN_cd.of_le (by simp)
  have hM_cd2 : ContDiff ℝ 2 M := hM_cd.of_le (by simp)
  have hN_bd : ∀ t ∈ Icc (0 : ℝ) 1, N (1, t) = 0 := hN_sol.2.2.2
  have hM_bd : ∀ t ∈ Icc (0 : ℝ) 1, M (1, t) = 0 := hM_sol.2.2.2
  have hNpde : ∀ p ∈ kernelTriangle,
      partialFst (partialFst N) p - partialSnd (partialSnd N) p = -c₀ * N p := by
    intro p hp'
    have h := hN_sol.2.1 p hp'
    rwa [triPartialFst_triPartialFst_eq_of_contDiff hN_cd2 hp',
      triPartialSnd_triPartialSnd_eq_of_contDiff hN_cd2 hp'] at h
  have hMpde : ∀ p ∈ kernelTriangle,
      partialFst (partialFst M) p - partialSnd (partialSnd M) p = c₀ * M p := by
    intro p hp'
    have h := hM_sol.2.1 p hp'
    rwa [triPartialFst_triPartialFst_eq_of_contDiff hM_cd2 hp',
      triPartialSnd_triPartialSnd_eq_of_contDiff hM_cd2 hp'] at h
  have hNdiag : ∀ t ∈ Icc (0 : ℝ) 1, partialFst N (t, t) + partialSnd N (t, t) = -(c₀ / 2) := by
    intro t ht
    have htt : (t, t) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨ht.1, le_rfl, ht.2⟩
    have h := hN_sol.2.2.1 t ht
    rwa [triPartialFst_eq_of_contDiff hN_cd2 htt, triPartialSnd_eq_of_contDiff hN_cd2 htt] at h
  have hMdiag : ∀ t ∈ Icc (0 : ℝ) 1, partialFst M (t, t) + partialSnd M (t, t) = -(c₀ / 2) := by
    intro t ht
    have htt : (t, t) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨ht.1, le_rfl, ht.2⟩
    have h := hM_sol.2.2.1 t ht
    rwa [triPartialFst_eq_of_contDiff hM_cd2 htt, triPartialSnd_eq_of_contDiff hM_cd2 htt] at h
  let E : ℝ × ℝ → ℝ := fun p ↦ NHat p - N p
  have hE_cd : ContDiff ℝ ∞ E := hNH_cd.sub hN_cd
  have hE_cd2 : ContDiff ℝ 2 E := hE_cd.of_le (by simp)
  have hE_fst : partialFst E = fun p ↦
      partialFst M p + partialFst (convKern N M) p - partialFst N p := by
    rw [show E = fun p ↦ NHat p - N p from rfl, partialFst_sub_contDiff hNH_cd hN_cd]
    ext p
    have h1 := partialFst_add
      ((hM_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst.differentiableAt)
      ((hC_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_fst.differentiableAt)
    change partialFst NHat p - partialFst N p = _
    rw [show NHat = fun q' ↦ M q' + convKern N M q' from rfl, h1]
  have hE_snd : partialSnd E = fun p ↦
      partialSnd M p + partialSnd (convKern N M) p - partialSnd N p := by
    rw [show E = fun p ↦ NHat p - N p from rfl, partialSnd_sub_contDiff hNH_cd hN_cd]
    ext p
    have h1 := partialSnd_add
      ((hM_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd.differentiableAt)
      ((hC_cd.differentiable (by simp) p).hasFDerivAt.hasDerivAt_snd.differentiableAt)
    change partialSnd NHat p - partialSnd N p = _
    rw [show NHat = fun q' ↦ M q' + convKern N M q' from rfl, h1]
  have hE_sol : IsKernelMTypeSolOn 0 0 E := by
    rw [isKernelMTypeSolOn_iff]
    refine ⟨hE_cd2.contDiffOn, ?_, ?_, ?_⟩
    · intro p hp'
      rw [triPartialFst_triPartialFst_eq_of_contDiff hE_cd2 hp',
        triPartialSnd_triPartialSnd_eq_of_contDiff hE_cd2 hp', hE_fst, hE_snd]
      rw [partialFst_add_sub_contDiff (contDiff_partialFst (n := ∞) hM_cd)
        (contDiff_partialFst (n := ∞) hC_cd) (contDiff_partialFst (n := ∞) hN_cd) p,
        partialSnd_add_sub_contDiff (contDiff_partialSnd (n := ∞) hM_cd)
        (contDiff_partialSnd (n := ∞) hC_cd) (contDiff_partialSnd (n := ∞) hN_cd) p]
      have hw := wave_convKern hN_cd hM_cd hNpde hMpde hNdiag hMdiag hp'
      linarith [hMpde p hp', hNpde p hp']
    · intro t ht
      have htt : (t, t) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨ht.1, le_rfl, ht.2⟩
      rw [triPartialFst_eq_of_contDiff hE_cd2 htt, triPartialSnd_eq_of_contDiff hE_cd2 htt,
        hE_fst, hE_snd]
      have hc1 := partialFst_convKern hN_cd hM_cd t t
      have hc2 := partialSnd_convKern hN_cd hM_cd t t
      simp only [convKern, intervalIntegral.integral_same, add_zero] at hc1 hc2
      linarith [hMdiag t ht, hNdiag t ht]
    · intro t ht
      dsimp only [E, NHat, convKern]
      have hint0 : (∫ ξ in t..1, N (1, ξ) * M (ξ, t)) = 0 := by
        have hcongr : ∫ ξ in t..1, N (1, ξ) * M (ξ, t) = ∫ _ in t..1, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
          rw [Set.uIcc_of_le ht.2] at hξ
          rw [hN_bd ξ ⟨ht.1.trans hξ.1, hξ.2⟩, zero_mul]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hM_bd t ht, hN_bd t ht, hint0]
      ring
  have hzero := isKernelMTypeSolOn_eqOn hE_sol isKernelMTypeSolOn_zero hp
  exact (sub_eq_zero.mp hzero).symm

/-- Boundary derivative identity for `n_z(x, 0)` on `[0, 1]` derived from `kernelN_resolvent_eq`. -/
theorem partialSnd_kernelN_zero (c₀ : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    partialSnd (kernelN c₀) (x, 0) =
      partialSnd (kernelM c₀) (x, 0) - kernelN c₀ (x, 0) * kernelM c₀ (0, 0) +
        ∫ ξ in (0 : ℝ)..x, kernelN c₀ (x, ξ) * partialSnd (kernelM c₀) (ξ, 0) := by
  let NHat : ℝ × ℝ → ℝ := fun p ↦ kernelM c₀ p + convKern (kernelN c₀) (kernelM c₀) p
  have hN_cd : ContDiff ℝ ∞ (kernelN c₀) := contDiff_kernelN c₀
  have hM_cd : ContDiff ℝ ∞ (kernelM c₀) := contDiff_kernelM c₀
  have hC_cd : ContDiff ℝ ∞ (convKern (kernelN c₀) (kernelM c₀)) :=
    contDiff_convKern hN_cd hM_cd
  have hNH_cd : ContDiff ℝ ∞ NHat := hM_cd.add hC_cd
  have heqOn : EqOn NHat (kernelN c₀) kernelTriangle := fun p hp ↦ by
    dsimp [NHat, convKern]
    exact (kernelN_resolvent_eq c₀ hp).symm
  have hx0 : (x, (0 : ℝ)) ∈ kernelTriangle := mem_kernelTriangle_iff.2 ⟨le_rfl, hx.1, hx.2⟩
  have htri : triPartialSnd NHat (x, 0) = triPartialSnd (kernelN c₀) (x, 0) := by
    rw [triPartialSnd_def, triPartialSnd_def, fderivWithin_congr heqOn (heqOn hx0)]
  rw [triPartialSnd_eq_of_contDiff (hNH_cd.of_le (by simp)) hx0,
    triPartialSnd_eq_of_contDiff (hN_cd.of_le (by simp)) hx0] at htri
  have hadd := partialSnd_add
    ((hM_cd.differentiable (by simp) (x, 0)).hasFDerivAt.hasDerivAt_snd.differentiableAt)
    ((hC_cd.differentiable (by simp) (x, 0)).hasFDerivAt.hasDerivAt_snd.differentiableAt)
  have hNH_snd : partialSnd NHat (x, 0) =
      partialSnd (kernelM c₀) (x, 0) +
        partialSnd (convKern (kernelN c₀) (kernelM c₀)) (x, 0) := hadd
  rw [← htri, hNH_snd, partialSnd_convKern hN_cd hM_cd x 0, convKern]
  ring

/-! ### 3. Two-Sided Volterra Inversion on `[0, 1]` and `\overline{Q}_T` -/

private theorem volterraBwd01_volterraFwd01_eqOn_of_resolvent {K L : ℝ × ℝ → ℝ}
    (hK : Continuous K) (hL : Continuous L)
    (hres : ∀ {x z : ℝ}, (x, z) ∈ kernelTriangle →
      L (x, z) = K (x, z) + ∫ ξ in z..x, L (x, ξ) * K (ξ, z))
    {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 1)) :
    EqOn (volterraBwd01 L (volterraFwd01 K u₀)) u₀ (Icc 0 1) := by
  intro x hx
  have hK_op : ContinuousOn (fun p : ℝ × ℝ ↦ K p • ContinuousLinearMap.id ℝ ℝ)
      (Icc 0 1 ×ˢ Icc 0 1) :=
    (hK.continuousOn.smul continuousOn_const)
  have hV_cont : ContinuousOn (fun z ↦ ∫ ξ in (0 : ℝ)..z, K (z, ξ) * u₀ ξ) (Icc 0 1) := by
    have hvo := continuousOn_volterraOp (K := fun a b ↦ K (a, b) • ContinuousLinearMap.id ℝ ℝ)
      zero_le_one hK_op hu₀
    refine hvo.congr fun z _ ↦ ?_
    simp [volterraOp_apply]
  have hu₀_x : ContinuousOn u₀ (Icc 0 x) := hu₀.mono (Icc_subset_Icc_right hx.2)
  have hint1 : IntervalIntegrable (fun z ↦ L (x, z) * u₀ z) volume 0 x := by
    have hc : ContinuousOn (fun z ↦ L (x, z) * u₀ z) (Icc 0 x) :=
      (hL.comp (continuous_const.prodMk continuous_id)).continuousOn.mul hu₀_x
    exact hc.intervalIntegrable_of_Icc hx.1
  have hint2 : IntervalIntegrable
      (fun z ↦ L (x, z) * ∫ ξ in (0 : ℝ)..z, K (z, ξ) * u₀ ξ) volume 0 x := by
    have hc : ContinuousOn
        (fun z ↦ L (x, z) * ∫ ξ in (0 : ℝ)..z, K (z, ξ) * u₀ ξ) (Icc 0 x) :=
      (hL.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        (hV_cont.mono (Icc_subset_Icc_right hx.2))
    exact hc.intervalIntegrable_of_Icc hx.1
  have hsplit : (∫ z in (0 : ℝ)..x, L (x, z) * (u₀ z - ∫ ξ in (0 : ℝ)..z, K (z, ξ) * u₀ ξ)) =
      (∫ z in (0 : ℝ)..x, L (x, z) * u₀ z) -
        ∫ z in (0 : ℝ)..x, L (x, z) * ∫ ξ in (0 : ℝ)..z, K (z, ξ) * u₀ ξ := by
    have hrew : (fun z ↦ L (x, z) * (u₀ z - ∫ ξ in (0 : ℝ)..z, K (z, ξ) * u₀ ξ)) =
        fun z ↦ L (x, z) * u₀ z - L (x, z) * ∫ ξ in (0 : ℝ)..z, K (z, ξ) * u₀ ξ := by
      ext z; ring
    rw [hrew, intervalIntegral.integral_sub hint1 hint2]
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ L (x, p.1) * K (p.1, p.2) * u₀ p.2)
      (Icc 0 x ×ˢ Icc 0 x) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ L (x, p.1) * K (p.1, p.2)) (Icc 0 x ×ˢ Icc 0 x) :=
      ((hL.comp (continuous_const.prodMk continuous_fst)).mul
        (hK.comp (continuous_fst.prodMk continuous_snd))).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ u₀ p.2) (Icc 0 x ×ˢ Icc 0 x) :=
      hu₀.comp continuous_snd.continuousOn fun p hp ↦ ⟨hp.2.1, hp.2.2.trans hx.2⟩
    exact h1.mul h2
  have hswap := integral_triangular_swap hx.1 hH_cont
  have hdbl : (∫ z in (0 : ℝ)..x, L (x, z) * ∫ ξ in (0 : ℝ)..z, K (z, ξ) * u₀ ξ) =
      (∫ ξ in (0 : ℝ)..x, L (x, ξ) * u₀ ξ) - ∫ ξ in (0 : ℝ)..x, K (x, ξ) * u₀ ξ := by
    have h1 : (∫ z in (0 : ℝ)..x, L (x, z) * ∫ ξ in (0 : ℝ)..z, K (z, ξ) * u₀ ξ) =
        ∫ z in (0 : ℝ)..x, ∫ ξ in (0 : ℝ)..z, L (x, z) * K (z, ξ) * u₀ ξ := by
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      ring
    have h2 : (∫ ξ in (0 : ℝ)..x, ∫ z in ξ..x, L (x, z) * K (z, ξ) * u₀ ξ) =
        ∫ ξ in (0 : ℝ)..x, (L (x, ξ) * u₀ ξ - K (x, ξ) * u₀ ξ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hξ
      have hres_ξ := hres (x := x) (z := ξ) (mem_kernelTriangle_iff.2 ⟨hξ.1, hξ.2, hx.2⟩)
      rw [intervalIntegral.integral_mul_const]
      have hint_lk : ∫ z in ξ..x, L (x, z) * K (z, ξ) = L (x, ξ) - K (x, ξ) := by linarith
      rw [hint_lk]
      ring
    have hintK : IntervalIntegrable (fun ξ ↦ K (x, ξ) * u₀ ξ) volume 0 x := by
      have hc : ContinuousOn (fun ξ ↦ K (x, ξ) * u₀ ξ) (Icc 0 x) :=
        (hK.comp (continuous_const.prodMk continuous_id)).continuousOn.mul hu₀_x
      exact hc.intervalIntegrable_of_Icc hx.1
    rw [h1, hswap, h2, intervalIntegral.integral_sub hint1 hintK]
  rw [volterraBwd01_apply]
  simp only [volterraFwd01_apply]
  rw [hsplit, hdbl]
  ring

private theorem volterraBwd01_eq_sub_volterraOp (L : ℝ × ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) :
    volterraBwd01 L v x =
      v x - volterraOp (fun a b ↦ (-L (a, b)) • ContinuousLinearMap.id ℝ ℝ) 0 v x := by
  simp only [volterraBwd01_apply, volterraOp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, neg_mul, intervalIntegral.integral_neg,
    sub_neg_eq_add]

private theorem volterraFwd01_eq_sub_volterraOp (K : ℝ × ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) :
    volterraFwd01 K v x =
      v x - volterraOp (fun a b ↦ K (a, b) • ContinuousLinearMap.id ℝ ℝ) 0 v x := by
  simp [volterraFwd01_apply, volterraOp_apply]

private theorem volterraFwd01_volterraBwd01_eqOn_of_resolvent {K L : ℝ × ℝ → ℝ}
    (hK : Continuous K) (hL : Continuous L)
    (hres : ∀ {x z : ℝ}, (x, z) ∈ kernelTriangle →
      L (x, z) = K (x, z) + ∫ ξ in z..x, L (x, ξ) * K (ξ, z))
    {w₀ : ℝ → ℝ} (hw₀ : ContinuousOn w₀ (Icc 0 1)) :
    EqOn (volterraFwd01 K (volterraBwd01 L w₀)) w₀ (Icc 0 1) := by
  let V : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun a b ↦ (-L (a, b)) • ContinuousLinearMap.id ℝ ℝ
  let W : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun a b ↦ K (a, b) • ContinuousLinearMap.id ℝ ℝ
  have hV_cont : ContinuousOn V.uncurry (Icc 0 1 ×ˢ Icc 0 1) :=
    (hL.neg.continuousOn).smul continuousOn_const
  have hW_cont : ContinuousOn W.uncurry (Icc 0 1 ×ˢ Icc 0 1) :=
    hK.continuousOn.smul continuousOn_const
  let u₀ : ℝ → ℝ := volterraBwd01 L w₀
  have hu₀_eq : u₀ = fun x ↦ w₀ x - volterraOp V 0 w₀ x := by
    ext x
    exact volterraBwd01_eq_sub_volterraOp L w₀ x
  have hu₀_cont : ContinuousOn u₀ (Icc 0 1) := by
    rw [hu₀_eq]
    exact hw₀.sub (continuousOn_volterraOp zero_le_one hV_cont hw₀)
  have hw₀_sol : IsVolterraSecondKindSolutionOn V 0 1 u₀ w₀ :=
    ⟨hw₀, fun x _ ↦ (volterraBwd01_eq_sub_volterraOp L w₀ x).symm⟩
  let w₁ : ℝ → ℝ := volterraFwd01 K u₀
  have hw₁_eq : w₁ = fun x ↦ u₀ x - volterraOp W 0 u₀ x := by
    ext x
    exact volterraFwd01_eq_sub_volterraOp K u₀ x
  have hw₁_cont : ContinuousOn w₁ (Icc 0 1) := by
    rw [hw₁_eq]
    exact hu₀_cont.sub (continuousOn_volterraOp zero_le_one hW_cont hu₀_cont)
  have hw₁_sol : IsVolterraSecondKindSolutionOn V 0 1 u₀ w₁ := by
    refine ⟨hw₁_cont, fun x hx ↦ ?_⟩
    rw [← volterraBwd01_eq_sub_volterraOp L w₁ x]
    exact volterraBwd01_volterraFwd01_eqOn_of_resolvent hK hL hres hu₀_cont hx
  exact hw₁_sol.eqOn hV_cont hw₀_sol

private theorem volterraBwd_volterraFwd_eqOn_of_01 {K L : ℝ × ℝ → ℝ}
    (h01 : ∀ {u₀ : ℝ → ℝ}, ContinuousOn u₀ (Icc 0 1) →
      EqOn (volterraBwd01 L (volterraFwd01 K u₀)) u₀ (Icc 0 1))
    {T : ℝ} {u : ℝ × ℝ → ℝ} (hu : ContinuousOn u (qtClosed T)) :
    EqOn (volterraBwd L (volterraFwd K u)) u (qtClosed T) := by
  rintro ⟨x, t⟩ hp
  rw [mem_qtClosed_iff] at hp
  have hu_t : ContinuousOn (fun z ↦ u (z, t)) (Icc 0 1) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
      mem_qtClosed_iff.2 ⟨hz, hp.2⟩
  have h := h01 hu_t hp.1
  simp only [volterraBwd_apply, volterraBwd01_apply, volterraFwd_apply, volterraFwd01_apply] at h ⊢
  exact h

private theorem volterraFwd_volterraBwd_eqOn_of_01 {K L : ℝ × ℝ → ℝ}
    (h01 : ∀ {w₀ : ℝ → ℝ}, ContinuousOn w₀ (Icc 0 1) →
      EqOn (volterraFwd01 K (volterraBwd01 L w₀)) w₀ (Icc 0 1))
    {T : ℝ} {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w (qtClosed T)) :
    EqOn (volterraFwd K (volterraBwd L w)) w (qtClosed T) := by
  rintro ⟨x, t⟩ hp
  rw [mem_qtClosed_iff] at hp
  have hw_t : ContinuousOn (fun z ↦ w (z, t)) (Icc 0 1) :=
    hw.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦
      mem_qtClosed_iff.2 ⟨hz, hp.2⟩
  have h := h01 hw_t hp.1
  simp only [volterraFwd_apply, volterraFwd01_apply, volterraBwd_apply, volterraBwd01_apply] at h ⊢
  exact h

/-- Left inverse property of `volterraBwd01 (kernelL c₀ q)` for `volterraFwd01 (kernelK c₀ q)`
on `[0, 1]`. -/
theorem volterraBwd01_volterraFwd01_eqOn {c₀ q : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Icc 0 1)) :
    EqOn (volterraBwd01 (kernelL c₀ q) (volterraFwd01 (kernelK c₀ q) u₀)) u₀ (Icc 0 1) :=
  volterraBwd01_volterraFwd01_eqOn_of_resolvent (contDiff_kernelK c₀ q).continuous
    (contDiff_kernelL c₀ q).continuous (fun hp ↦ kernelL_resolvent_eq c₀ q hp) hu₀

/-- Right inverse property of `volterraBwd01 (kernelL c₀ q)` for `volterraFwd01 (kernelK c₀ q)`
on `[0, 1]`. -/
theorem volterraFwd01_volterraBwd01_eqOn {c₀ q : ℝ} {w₀ : ℝ → ℝ}
    (hw₀ : ContinuousOn w₀ (Icc 0 1)) :
    EqOn (volterraFwd01 (kernelK c₀ q) (volterraBwd01 (kernelL c₀ q) w₀)) w₀ (Icc 0 1) :=
  volterraFwd01_volterraBwd01_eqOn_of_resolvent (contDiff_kernelK c₀ q).continuous
    (contDiff_kernelL c₀ q).continuous (fun hp ↦ kernelL_resolvent_eq c₀ q hp) hw₀

/-- Left inverse property of `volterraBwd (kernelL c₀ q)` for `volterraFwd (kernelK c₀ q)` on
`qtClosed T`. -/
theorem volterraBwd_volterraFwd_kernelK_eqOn {c₀ q T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (qtClosed T)) :
    EqOn (volterraBwd (kernelL c₀ q) (volterraFwd (kernelK c₀ q) u)) u (qtClosed T) :=
  volterraBwd_volterraFwd_eqOn_of_01 (fun hu₀ ↦ volterraBwd01_volterraFwd01_eqOn hu₀) hu

/-- Right inverse property of `volterraBwd (kernelL c₀ q)` for `volterraFwd (kernelK c₀ q)` on
`qtClosed T`. -/
theorem volterraFwd_volterraBwd_kernelL_eqOn {c₀ q T : ℝ} {w : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w (qtClosed T)) :
    EqOn (volterraFwd (kernelK c₀ q) (volterraBwd (kernelL c₀ q) w)) w (qtClosed T) :=
  volterraFwd_volterraBwd_eqOn_of_01 (fun hw₀ ↦ volterraFwd01_volterraBwd01_eqOn hw₀) hw

/-- Left inverse property of `volterraBwd01 (kernelN c₀)` for `volterraFwd01 (kernelM c₀)`
on `[0, 1]`. -/
theorem volterraBwd01_volterraFwd01_kernelM_eqOn {c₀ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Icc 0 1)) :
    EqOn (volterraBwd01 (kernelN c₀) (volterraFwd01 (kernelM c₀) u₀)) u₀ (Icc 0 1) :=
  volterraBwd01_volterraFwd01_eqOn_of_resolvent (contDiff_kernelM c₀).continuous
    (contDiff_kernelN c₀).continuous (fun hp ↦ kernelN_resolvent_eq c₀ hp) hu₀

/-- Right inverse property of `volterraBwd01 (kernelN c₀)` for `volterraFwd01 (kernelM c₀)`
on `[0, 1]`. -/
theorem volterraFwd01_volterraBwd01_kernelN_eqOn {c₀ : ℝ} {w₀ : ℝ → ℝ}
    (hw₀ : ContinuousOn w₀ (Icc 0 1)) :
    EqOn (volterraFwd01 (kernelM c₀) (volterraBwd01 (kernelN c₀) w₀)) w₀ (Icc 0 1) :=
  volterraFwd01_volterraBwd01_eqOn_of_resolvent (contDiff_kernelM c₀).continuous
    (contDiff_kernelN c₀).continuous (fun hp ↦ kernelN_resolvent_eq c₀ hp) hw₀

/-- Left inverse property of `volterraBwd (kernelN c₀)` for `volterraFwd (kernelM c₀)` on
`qtClosed T`. -/
theorem volterraBwd_volterraFwd_kernelM_eqOn {c₀ T : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (qtClosed T)) :
    EqOn (volterraBwd (kernelN c₀) (volterraFwd (kernelM c₀) u)) u (qtClosed T) :=
  volterraBwd_volterraFwd_eqOn_of_01 (fun hu₀ ↦ volterraBwd01_volterraFwd01_kernelM_eqOn hu₀) hu

/-- Right inverse property of `volterraBwd (kernelN c₀)` for `volterraFwd (kernelM c₀)` on
`qtClosed T`. -/
theorem volterraFwd_volterraBwd_kernelN_eqOn {c₀ T : ℝ} {w : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w (qtClosed T)) :
    EqOn (volterraFwd (kernelM c₀) (volterraBwd (kernelN c₀) w)) w (qtClosed T) :=
  volterraFwd_volterraBwd_eqOn_of_01 (fun hw₀ ↦ volterraFwd01_volterraBwd01_kernelN_eqOn hw₀) hw

end Papers.arxiv_2406_11264
