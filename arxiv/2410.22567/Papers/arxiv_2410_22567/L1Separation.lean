module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Li, Mattia Magnabosco, Timo Schultz, "Metric conditions that guarantee existence and
uniqueness of Optimal Transport maps", arXiv:2410.22567 (2024),
https://arxiv.org/abs/2410.22567v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2410_22567.NonBranching

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Strict Separation of Existential and Universal Local-Uniform Non-Branching on `L¹([0, 1])`

This module proves that on a Polish geodesic metric space `(X, d)`, the universal-geodesic
condition `IsLocallyUniformlyNonBranching X` (equivalent to
`(geodesicPaths X).IsNonbranchingGeodesics ∧ IsLocallyUniformlyNonBranchingExists X`) is strictly
stronger than the literal existential condition `IsLocallyUniformlyNonBranchingExists X` of
Definition `def:LocalUniformNonBranch` (`main.tex:698–703`):

- `L1Unit := Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))` is a Polish geodesic space
  (`polishSpace_l1Unit`, `isGeodesicSpace_l1Unit`).
- `L1Unit` fails geometric non-branching (`not_isNonbranchingGeodesics_l1Unit`) and hence fails
  `IsLocallyUniformlyNonBranching L1Unit` (`not_isLocallyUniformlyNonBranching_l1Unit`).
- `L1Unit` nevertheless satisfies the literal existential `IsLocallyUniformlyNonBranchingExists`
  (`isLocallyUniformlyNonBranchingExists_l1Unit`).

## Main declarations

In namespace `Papers.arxiv_2410_22567`:

- `L1UnitMeasure`, `L1Unit`
- `polishSpace_l1Unit`
- `isGeodesicSpace_l1Unit`
- `not_isNonbranchingGeodesics_l1Unit`
- `not_isLocallyUniformlyNonBranching_l1Unit`
- `isLocallyUniformlyNonBranchingExists_l1Unit`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology unitInterval

namespace Papers.arxiv_2410_22567

/-- Lebesgue measure restricted to `[0, 1]`. -/
@[expose]
def L1UnitMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- The Banach space `L¹([0, 1])`. -/
abbrev L1Unit : Type := Lp ℝ 1 L1UnitMeasure

private instance : IsFiniteMeasure L1UnitMeasure :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; simp)

private instance : IsSeparable L1UnitMeasure := by
  dsimp [L1UnitMeasure]
  infer_instance

theorem polishSpace_l1Unit : PolishSpace L1Unit := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology L1Unit := MeasureTheory.Lp.SecondCountableTopology
  exact inferInstance

theorem isGeodesicSpace_l1Unit : IsGeodesicSpace L1Unit :=
  inferInstance

private def l1HalfLeft : L1Unit :=
  indicatorConstLp 1 (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) (1 / 2 : ℝ)))
    (measure_ne_top L1UnitMeasure _) (1 : ℝ)

private def l1HalfRight : L1Unit :=
  indicatorConstLp 1 (measurableSet_Ioc : MeasurableSet (Ioc (1 / 2 : ℝ) (1 : ℝ)))
    (measure_ne_top L1UnitMeasure _) (1 : ℝ)

private lemma norm_smul_l1Half_add_smul_l1Half (a b : ℝ) :
    ‖a • l1HalfLeft + b • l1HalfRight‖ = (|a| + |b|) * (1 / 2 : ℝ) := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  have h1 : (↑↑(a • l1HalfLeft) : ℝ → ℝ) =ᵐ[L1UnitMeasure]
      (Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ a) := by
    have ha := Lp.coeFn_smul a l1HalfLeft
    have hc : (↑↑l1HalfLeft : ℝ → ℝ) =ᵐ[L1UnitMeasure]
        (Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [ha, hc] with x hax hcx
    simp [Pi.smul_apply, smul_eq_mul, hax, hcx, indicator_apply]
  have h2 : (↑↑(b • l1HalfRight) : ℝ → ℝ) =ᵐ[L1UnitMeasure]
      (Ioc (1 / 2 : ℝ) (1 : ℝ)).indicator (fun _ ↦ b) := by
    have hb := Lp.coeFn_smul b l1HalfRight
    have hc : (↑↑l1HalfRight : ℝ → ℝ) =ᵐ[L1UnitMeasure]
        (Ioc (1 / 2 : ℝ) (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [hb, hc] with x hbx hcx
    simp [Pi.smul_apply, smul_eq_mul, hbx, hcx, indicator_apply]
  have hsum : (fun x ↦ ‖(↑↑(a • l1HalfLeft + b • l1HalfRight) : ℝ → ℝ) x‖) =ᵐ[L1UnitMeasure]
      (fun x ↦ (Icc (0 : ℝ) (1 / 2 : ℝ)).indicator (fun _ ↦ |a|) x +
        (Ioc (1 / 2 : ℝ) (1 : ℝ)).indicator (fun _ ↦ |b|) x) := by
    have hadd := Lp.coeFn_add (a • l1HalfLeft) (b • l1HalfRight)
    filter_upwards [hadd, h1, h2] with x hx h1x h2x
    rw [hx, Pi.add_apply, h1x, h2x, Real.norm_eq_abs]
    by_cases hx1 : x ∈ Icc (0 : ℝ) (2⁻¹ : ℝ) <;> by_cases hx2 : x ∈ Ioc (2⁻¹ : ℝ) (1 : ℝ)
    · exfalso; exact absurd hx2.1 (not_lt.mpr hx1.2)
    · simp [one_div] at h1x h2x; simp [hx1, hx2]
    · simp [one_div] at h1x h2x; simp [hx1, hx2]
    · simp [one_div] at h1x h2x; simp [hx1, hx2]
  rw [integral_congr_ae hsum, integral_add
    (integrable_indicator_iff measurableSet_Icc |>.mpr integrableOn_const)
    (integrable_indicator_iff measurableSet_Ioc |>.mpr integrableOn_const)]
  rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioc,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hm1 : L1UnitMeasure.real (Icc (0 : ℝ) (1 / 2 : ℝ)) = 1 / 2 := by
    rw [L1UnitMeasure, Measure.real, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)),
      Real.volume_Icc]
    norm_num
  have hm2 : L1UnitMeasure.real (Ioc (1 / 2 : ℝ) (1 : ℝ)) = 1 / 2 := by
    have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    rw [L1UnitMeasure, Measure.real, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hsub, Real.volume_Ioc]
    norm_num
  rw [hm1, hm2]
  ring

private def branchGeodesic (sgn : ℝ) : C(I, L1Unit) where
  toFun t := (min (2 * (t : ℝ)) 1) • l1HalfLeft +
    (sgn * max (2 * (t : ℝ) - 1) 0) • l1HalfRight
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).min continuous_const).smul continuous_const
      |>.add
        ((continuous_const.mul
          (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
            continuous_const)).smul continuous_const)

private lemma min_two_add_max_two (x : ℝ) : min (2 * x) 1 + max (2 * x - 1) 0 = 2 * x := by
  rcases le_or_gt (2 * x) 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h.le, max_eq_left (by linarith)]
    ring

private lemma branchGeodesic_mem_geodesicPaths {sgn : ℝ} (hsgn : |sgn| = 1) :
    branchGeodesic sgn ∈ geodesicPaths L1Unit := by
  rw [mem_geodesicPaths_iff]
  intro s t
  have hf : ∀ u : I, ‖branchGeodesic sgn u‖ = (u : ℝ) := by
    intro u
    rw [show branchGeodesic sgn u =
      (min (2 * (u : ℝ)) 1) • l1HalfLeft +
        (sgn * max (2 * (u : ℝ) - 1) 0) • l1HalfRight from rfl]
    rw [norm_smul_l1Half_add_smul_l1Half]
    have hmin : 0 ≤ min (2 * (u : ℝ)) 1 := le_min (by linarith [u.2.1]) zero_le_one
    have hmax : 0 ≤ max (2 * (u : ℝ) - 1) 0 := le_max_right _ _
    rw [abs_of_nonneg hmin, abs_mul, hsgn, one_mul, abs_of_nonneg hmax, min_two_add_max_two]
    ring
  have hdist01 : dist (branchGeodesic sgn 0) (branchGeodesic sgn 1) = 1 := by
    have h0 : branchGeodesic sgn 0 = 0 := by
      simp [branchGeodesic]
    rw [h0, dist_zero_left, hf 1]
    simp
  rw [hdist01, mul_one, dist_eq_norm]
  rw [show branchGeodesic sgn s - branchGeodesic sgn t =
    (min (2 * (s : ℝ)) 1 - min (2 * (t : ℝ)) 1) • l1HalfLeft +
      (sgn * (max (2 * (s : ℝ) - 1) 0 - max (2 * (t : ℝ) - 1) 0)) • l1HalfRight by
    simp only [branchGeodesic, ContinuousMap.coe_mk]
    module]
  rw [norm_smul_l1Half_add_smul_l1Half, abs_mul, hsgn, one_mul]
  have hsum : ∀ x y : ℝ, |min (2 * x) 1 - min (2 * y) 1| +
      |max (2 * x - 1) 0 - max (2 * y - 1) 0| = 2 * |x - y| := by
    intro x y
    rcases le_total x y with hxy | hyx
    · have hm₁ : min (2 * x) 1 ≤ min (2 * y) 1 := min_le_min (by linarith) le_rfl
      have hm₂ : max (2 * x - 1) 0 ≤ max (2 * y - 1) 0 := max_le_max (by linarith) le_rfl
      rw [abs_of_nonpos (sub_nonpos.mpr hm₁), abs_of_nonpos (sub_nonpos.mpr hm₂),
        abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [min_two_add_max_two x, min_two_add_max_two y]
    · have hm₁ : min (2 * y) 1 ≤ min (2 * x) 1 := min_le_min (by linarith) le_rfl
      have hm₂ : max (2 * y - 1) 0 ≤ max (2 * x - 1) 0 := max_le_max (by linarith) le_rfl
      rw [abs_of_nonneg (sub_nonneg.mpr hm₁), abs_of_nonneg (sub_nonneg.mpr hm₂),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      linarith [min_two_add_max_two x, min_two_add_max_two y]
  rw [hsum (s : ℝ) (t : ℝ)]
  ring

theorem not_isNonbranchingGeodesics_l1Unit :
    ¬ (geodesicPaths L1Unit).IsNonbranchingGeodesics := by
  intro hnb
  have h1 : branchGeodesic 1 ∈ geodesicPaths L1Unit :=
    branchGeodesic_mem_geodesicPaths (by norm_num)
  have h2 : branchGeodesic (-1) ∈ geodesicPaths L1Unit :=
    branchGeodesic_mem_geodesicPaths (by norm_num)
  let t0 : I := ⟨1 / 2, by norm_num⟩
  have heq : branchGeodesic 1 = branchGeodesic (-1) := by
    refine hnb.eq_of_eqOn_Iic h1 h2 (by norm_num : (0 : ℝ) < (t0 : ℝ)) ?_
    intro s hs
    have hs' : 2 * (s : ℝ) - 1 ≤ 0 := by linarith [show (s : ℝ) ≤ 1 / 2 from hs]
    simp [branchGeodesic, max_eq_right hs']
  have hval := congrArg (fun γ : C(I, L1Unit) ↦ γ 1) heq
  have hne : dist (branchGeodesic 1 1) (branchGeodesic (-1) 1) = 1 := by
    rw [dist_eq_norm]
    rw [show branchGeodesic 1 1 - branchGeodesic (-1) 1 =
      (0 : ℝ) • l1HalfLeft + (2 : ℝ) • l1HalfRight by
      simp [branchGeodesic]; norm_num; module]
    rw [norm_smul_l1Half_add_smul_l1Half]
    norm_num
  rw [hval, dist_self] at hne
  norm_num at hne

theorem not_isLocallyUniformlyNonBranching_l1Unit :
    ¬ IsLocallyUniformlyNonBranching L1Unit := by
  intro h
  exact not_isNonbranchingGeodesics_l1Unit
    ((isLocallyUniformlyNonBranching_iff_nonbranching_and_exists.mp h).1)

private lemma l1UnitMeasure_singleton_zero (a₀ : ℝ) : L1UnitMeasure {a₀} = 0 := by
  have hle : L1UnitMeasure {a₀} ≤ volume ({a₀} : Set ℝ) := Measure.restrict_le_self {a₀}
  rw [Real.volume_singleton] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma continuous_setIntegral_Iic {A : Set ℝ} (hA : MeasurableSet A)
    {f : ℝ → ℝ} (hf : Integrable f L1UnitMeasure) :
    Continuous (fun a : ℝ ↦ ∫ x in A ∩ Iic a, f x ∂L1UnitMeasure) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  have heq : (fun a : ℝ ↦ ∫ x in A ∩ Iic a, f x ∂L1UnitMeasure) =
      (fun a : ℝ ↦ ∫ x, (A ∩ Iic a).indicator f x ∂L1UnitMeasure) := by
    ext a
    rw [integral_indicator (hA.inter measurableSet_Iic)]
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    (Eventually.of_forall fun a ↦
      hf.aestronglyMeasurable.indicator (hA.inter measurableSet_Iic))
    (Eventually.of_forall fun a ↦ Eventually.of_forall fun x ↦
      norm_indicator_le_norm_self _ _)
    hf.norm ?_
  have hne : ∀ᵐ x ∂L1UnitMeasure, x ≠ a₀ := by
    rw [ae_iff]
    convert l1UnitMeasure_singleton_zero a₀ using 2
    ext x
    simp
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_nhds hlt] with a ha
    have h1 : x ∈ Iic a := le_of_lt ha
    have h0 : x ∈ Iic a₀ := le_of_lt hlt
    by_cases hxA : x ∈ A <;> simp [indicator_of_mem, indicator_of_notMem, hxA, h1, h0]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_nhds hgt] with a ha
    have h1 : x ∉ Iic a := not_le.mpr ha
    have h0 : x ∉ Iic a₀ := not_le.mpr hgt
    simp [indicator_of_notMem, h1, h0]

private lemma setIntegral_Iic_zero (A : Set ℝ) (f : ℝ → ℝ) :
    ∫ x in A ∩ Iic (0 : ℝ), f x ∂L1UnitMeasure = 0 := by
  refine setIntegral_measure_zero f ?_
  have hsub : A ∩ Iic (0 : ℝ) ∩ Icc (0 : ℝ) 1 ⊆ {0} := by
    intro x ⟨⟨_, hx0⟩, hx1, _⟩
    exact le_antisymm hx0 hx1
  have hle : L1UnitMeasure (A ∩ Iic (0 : ℝ)) ≤ 0 := by
    rw [L1UnitMeasure, Measure.restrict_apply']
    · exact (measure_mono hsub).trans (by rw [Real.volume_singleton])
    · exact measurableSet_Icc
  exact nonpos_iff_eq_zero.mp hle

private lemma setIntegral_Iic_one {A : Set ℝ} (hA : MeasurableSet A) (f : ℝ → ℝ) :
    ∫ x in A ∩ Iic (1 : ℝ), f x ∂L1UnitMeasure = ∫ x in A, f x ∂L1UnitMeasure := by
  rw [← integral_indicator (hA.inter measurableSet_Iic), ← integral_indicator hA]
  refine integral_congr_ae ?_
  have hle : ∀ᵐ x ∂L1UnitMeasure, x ≤ (1 : ℝ) := by
    rw [L1UnitMeasure, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx ↦ hx.2
  filter_upwards [hle] with x hx
  by_cases hxA : x ∈ A <;> simp [hxA, hx]

private def lpInd {S : Set ℝ} (hS : MeasurableSet S) (u : L1Unit) : L1Unit :=
  ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp

private lemma lpInd_coeFn {S : Set ℝ} (hS : MeasurableSet S) (u : L1Unit) :
    (↑↑(lpInd hS u) : ℝ → ℝ) =ᵐ[L1UnitMeasure] S.indicator (↑↑u) := by
  unfold lpInd
  exact MemLp.coeFn_toLp ((Lp.memLp u).indicator hS.nullMeasurableSet)

private lemma norm_lpInd {S : Set ℝ} (hS : MeasurableSet S) (u : L1Unit) :
    ‖lpInd hS u‖ = ∫ x in S, |(↑↑u : ℝ → ℝ) x| ∂L1UnitMeasure := by
  rw [MeasureTheory.L1.norm_eq_integral_norm, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [lpInd_coeFn hS u] with x hx
  rw [hx, Real.norm_eq_abs]
  by_cases hxS : x ∈ S <;> simp [hxS]

private lemma norm_lpInd_sub {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hsub : S₁ ⊆ S₂) (u : L1Unit) :
    ‖lpInd hS₂ u - lpInd hS₁ u‖ = ∫ x in S₂ \ S₁, |(↑↑u : ℝ → ℝ) x| ∂L1UnitMeasure := by
  rw [MeasureTheory.L1.norm_eq_integral_norm, ← integral_indicator (hS₂.diff hS₁)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (lpInd hS₂ u) (lpInd hS₁ u),
    lpInd_coeFn hS₂ u, lpInd_coeFn hS₁ u] with x hx hx2 hx1
  rw [hx, Pi.sub_apply, hx2, hx1, Real.norm_eq_abs]
  by_cases h2 : x ∈ S₂ <;> by_cases h1 : x ∈ S₁
  · simp [h2, h1]
  · simp [h2, h1]
  · exfalso; exact h2 (hsub h1)
  · simp [h2, h1]

private lemma lpInd_add_compl {S : Set ℝ} (hS : MeasurableSet S) (u : L1Unit) :
    lpInd hS u + lpInd hS.compl u = u := by
  rw [← sub_eq_zero, ← norm_eq_zero, MeasureTheory.L1.norm_eq_integral_norm]
  have hzero : (fun x ↦ ‖(↑↑(lpInd hS u + lpInd hS.compl u - u) : ℝ → ℝ) x‖) =ᵐ[L1UnitMeasure]
      0 := by
    filter_upwards [Lp.coeFn_sub (lpInd hS u + lpInd hS.compl u) u,
      Lp.coeFn_add (lpInd hS u) (lpInd hS.compl u),
      lpInd_coeFn hS u, lpInd_coeFn hS.compl u]
      with x hsub hadd h1 h2
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, h1, h2]
    by_cases hx : x ∈ S <;> simp [hx]
  rw [integral_congr_ae hzero]
  simp

private lemma norm_lpInd_sub_eq {S : Set ℝ} (hS : MeasurableSet S) (u' v' : L1Unit) :
    ‖lpInd hS u' - v'‖ =
      (∫ x in S, |(↑↑u' : ℝ → ℝ) x - (↑↑v' : ℝ → ℝ) x| ∂L1UnitMeasure) +
        ∫ x in Sᶜ, |(↑↑v' : ℝ → ℝ) x| ∂L1UnitMeasure := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  have hi : Integrable (fun x ↦ ‖(↑↑(lpInd hS u' - v') : ℝ → ℝ) x‖) L1UnitMeasure :=
    (L1.integrable_coeFn _).norm
  rw [← integral_add_compl hS hi]
  congr 1
  · refine setIntegral_congr_ae hS ?_
    filter_upwards [Lp.coeFn_sub (lpInd hS u') v', lpInd_coeFn hS u'] with x hx h1 hxS
    rw [hx, Pi.sub_apply, h1, indicator_of_mem hxS, Real.norm_eq_abs]
  · refine setIntegral_congr_ae hS.compl ?_
    filter_upwards [Lp.coeFn_sub (lpInd hS u') v', lpInd_coeFn hS u'] with x hx h1 hxS
    rw [hx, Pi.sub_apply, h1, indicator_of_notMem hxS, zero_sub, norm_neg, Real.norm_eq_abs]

theorem isLocallyUniformlyNonBranchingExists_l1Unit :
    IsLocallyUniformlyNonBranchingExists L1Unit := by
  intro x y z hyz hdist
  set u : L1Unit := y - x
  set v : L1Unit := z - x
  have huv_ne : u ≠ v := fun h ↦ hyz (by simpa [u, v] using h)
  set η : ℝ := ‖u - v‖
  have hη : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr huv_ne)
  set uf : ℝ → ℝ := (↑↑u : ℝ → ℝ)
  set vf : ℝ → ℝ := (↑↑v : ℝ → ℝ)
  have huf_int : Integrable uf L1UnitMeasure := L1.integrable_coeFn u
  have hvf_int : Integrable vf L1UnitMeasure := L1.integrable_coeFn v
  have huv_int : Integrable (fun s ↦ |uf s - vf s|) L1UnitMeasure := by
    have := (L1.integrable_coeFn (u - v)).norm
    refine this.congr ?_
    filter_upwards [Lp.coeFn_sub u v] with s hs
    rw [hs, Pi.sub_apply, Real.norm_eq_abs]
  set φ : ℝ → ℝ := fun s ↦ |uf s - vf s| - |vf s| + |uf s|
  have hφ_nonneg : ∀ s, 0 ≤ φ s := fun s ↦ by
    have htri : |vf s| ≤ |uf s - vf s| + |uf s| := by
      have := abs_add_le (vf s - uf s) (uf s)
      rw [sub_add_cancel, abs_sub_comm (vf s) (uf s)] at this
      exact this
    linarith [show φ s = |uf s - vf s| - |vf s| + |uf s| from rfl]
  have hφ_le : ∀ s, φ s ≤ 2 * |uf s| := fun s ↦ by
    have htri : |uf s - vf s| ≤ |uf s| + |vf s| := abs_sub _ _
    linarith [show φ s = |uf s - vf s| - |vf s| + |uf s| from rfl]
  have hφ_int : Integrable φ L1UnitMeasure :=
    (huv_int.sub hvf_int.abs).add huf_int.abs
  have hφ_integral : ∫ s, φ s ∂L1UnitMeasure = η := by
    have h1 : ∫ s, |uf s - vf s| ∂L1UnitMeasure = ‖u - v‖ := by
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u v] with s hs
      rw [hs, Pi.sub_apply, Real.norm_eq_abs]
    have h2 : ∫ s, |vf s| ∂L1UnitMeasure = ‖v‖ := by
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      simp [vf, Real.norm_eq_abs]
    have h3 : ∫ s, |uf s| ∂L1UnitMeasure = ‖u‖ := by
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      simp [uf, Real.norm_eq_abs]
    have hsum1 : ∫ s, (|uf s - vf s| - |vf s| + |uf s|) ∂L1UnitMeasure =
        ∫ s, (|uf s - vf s| - |vf s|) ∂L1UnitMeasure + ∫ s, |uf s| ∂L1UnitMeasure := by
      simpa [Pi.sub_apply] using integral_add (huv_int.sub hvf_int.abs) huf_int.abs
    have hsum2 := integral_sub huv_int hvf_int.abs
    dsimp only [φ]
    rw [hsum1, hsum2, h1, h2, h3]
    have huv_norm : ‖u‖ = ‖v‖ := by
      simpa [u, v, dist_eq_norm, norm_sub_rev] using hdist
    linarith
  set δ₀ : ℝ := η / (2 * ‖u‖ + 1)
  have hδ₀_pos : 0 < δ₀ := div_pos hη (by positivity)
  set A : Set ℝ := {s | δ₀ * |uf s| ≤ φ s ∧ 0 < |uf s|}
  have hA_meas : MeasurableSet A := by
    have hu_m : Measurable (fun s ↦ |uf s|) :=
      continuous_abs.measurable.comp (Lp.stronglyMeasurable u).measurable
    have hv_m : Measurable (fun s ↦ |vf s|) :=
      continuous_abs.measurable.comp (Lp.stronglyMeasurable v).measurable
    have huv_m : Measurable (fun s ↦ |uf s - vf s|) :=
      continuous_abs.measurable.comp ((Lp.stronglyMeasurable u).measurable.sub
        (Lp.stronglyMeasurable v).measurable)
    have hφ_m : Measurable φ := (huv_m.sub hv_m).add hu_m
    exact (measurableSet_le (measurable_const.mul hu_m) hφ_m).inter
      (measurableSet_lt measurable_const hu_m)
  have hAc_int : ∫ s in Aᶜ, φ s ∂L1UnitMeasure ≤ η / 2 := by
    have hle_ae : ∀ s ∈ Aᶜ, φ s ≤ δ₀ * |uf s| := by
      intro s hs
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_and, not_lt] at hs
      by_cases h1 : δ₀ * |uf s| ≤ φ s
      · have h0 : |uf s| = 0 := le_antisymm (hs h1) (abs_nonneg _)
        rw [h0, mul_zero]
        linarith [hφ_le s, h0]
      · exact (lt_of_not_ge h1).le
    have hmono : ∫ s in Aᶜ, φ s ∂L1UnitMeasure ≤ ∫ s in Aᶜ, δ₀ * |uf s| ∂L1UnitMeasure :=
      setIntegral_mono_on hφ_int.integrableOn (huf_int.abs.const_mul δ₀).integrableOn
        hA_meas.compl hle_ae
    have hbound : ∫ s in Aᶜ, δ₀ * |uf s| ∂L1UnitMeasure ≤ δ₀ * ‖u‖ := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hδ₀_pos.le
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      calc ∫ s in Aᶜ, |uf s| ∂L1UnitMeasure
          ≤ ∫ s, |uf s| ∂L1UnitMeasure :=
            setIntegral_le_integral huf_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
        _ = ∫ s, ‖uf s‖ ∂L1UnitMeasure := by simp [Real.norm_eq_abs]
    have hhalf : δ₀ * ‖u‖ ≤ η / 2 := by
      rw [show δ₀ = η / (2 * ‖u‖ + 1) from rfl, div_mul_eq_mul_div, div_le_div_iff₀
        (by positivity : 0 < 2 * ‖u‖ + 1) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [norm_nonneg u]
    exact hmono.trans (hbound.trans hhalf)
  have hA_int : η / 2 ≤ ∫ s in A, φ s ∂L1UnitMeasure := by
    have hadd := integral_add_compl hA_meas hφ_int
    linarith [hφ_integral, hAc_int, hadd]
  set r : ℝ := min (η / 32) (1 / 4)
  set α : ℝ := η / (8 * (‖u‖ + 1))
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hα_pos : 0 < α := div_pos hη (by positivity)
  refine ⟨r, hr_pos, α, hα_pos, ?_⟩
  intro x' hx' y' hy' z' hz'
  set u' : L1Unit := y' - x'
  set v' : L1Unit := z' - x'
  set uf' : ℝ → ℝ := (↑↑u' : ℝ → ℝ)
  set vf' : ℝ → ℝ := (↑↑v' : ℝ → ℝ)
  have huf'_int : Integrable uf' L1UnitMeasure := L1.integrable_coeFn u'
  have hvf'_int : Integrable vf' L1UnitMeasure := L1.integrable_coeFn v'
  have hu'u : ‖u' - u‖ < 2 * r := by
    have hdiff : u' - u = (y' - y) - (x' - x) := by simp only [u', u]; abel
    calc ‖u' - u‖ ≤ ‖y' - y‖ + ‖x' - x‖ := by rw [hdiff]; exact norm_sub_le _ _
      _ = dist y' y + dist x' x := by simp [dist_eq_norm]
      _ < r + r := add_lt_add (mem_ball.mp hy') (mem_ball.mp hx')
      _ = 2 * r := by ring
  have hv'v : ‖v' - v‖ < 2 * r := by
    have hdiff : v' - v = (z' - z) - (x' - x) := by simp only [v', v]; abel
    calc ‖v' - v‖ ≤ ‖z' - z‖ + ‖x' - x‖ := by rw [hdiff]; exact norm_sub_le _ _
      _ = dist z' z + dist x' x := by simp [dist_eq_norm]
      _ < r + r := add_lt_add (mem_ball.mp hz') (mem_ball.mp hx')
      _ = 2 * r := by ring
  have hu'_norm : ‖u'‖ ≤ ‖u‖ + 1 := by
    have := norm_add_le (u' - u) u
    have h1 : 2 * r ≤ 1 := by linarith [min_le_right (η / 32) (1 / 4 : ℝ)]
    linarith [show ‖u'‖ ≤ ‖u' - u‖ + ‖u‖ by simpa using this, hu'u]
  set φ' : ℝ → ℝ := fun s ↦ |uf' s - vf' s| - |vf' s| + |uf' s|
  have hφ'_nonneg : ∀ s, 0 ≤ φ' s := fun s ↦ by
    have htri : |vf' s| ≤ |uf' s - vf' s| + |uf' s| := by
      have := abs_add_le (vf' s - uf' s) (uf' s)
      rw [sub_add_cancel, abs_sub_comm (vf' s) (uf' s)] at this
      exact this
    linarith [show φ' s = |uf' s - vf' s| - |vf' s| + |uf' s| from rfl]
  have hφ'_le : ∀ s, φ' s ≤ 2 * |uf' s| := fun s ↦ by
    have htri : |uf' s - vf' s| ≤ |uf' s| + |vf' s| := abs_sub _ _
    linarith [show φ' s = |uf' s - vf' s| - |vf' s| + |uf' s| from rfl]
  have huv'_int : Integrable (fun s ↦ |uf' s - vf' s|) L1UnitMeasure := by
    have := (L1.integrable_coeFn (u' - v')).norm
    refine this.congr ?_
    filter_upwards [Lp.coeFn_sub u' v'] with s hs
    rw [hs, Pi.sub_apply, Real.norm_eq_abs]
  have hφ'_int : Integrable φ' L1UnitMeasure :=
    (huv'_int.sub hvf'_int.abs).add huf'_int.abs
  set A' : Set ℝ := {s ∈ A | α * |uf' s| ≤ φ' s ∧ 0 < |uf' s|}
  have hA'_sub : A' ⊆ A := fun _ hs ↦ hs.1
  have hA'_meas : MeasurableSet A' := by
    have hu'_m : Measurable (fun s ↦ |uf' s|) :=
      continuous_abs.measurable.comp (Lp.stronglyMeasurable u').measurable
    have hv'_m : Measurable (fun s ↦ |vf' s|) :=
      continuous_abs.measurable.comp (Lp.stronglyMeasurable v').measurable
    have huv'_m : Measurable (fun s ↦ |uf' s - vf' s|) :=
      continuous_abs.measurable.comp ((Lp.stronglyMeasurable u').measurable.sub
        (Lp.stronglyMeasurable v').measurable)
    have hφ'_m : Measurable φ' := (huv'_m.sub hv'_m).add hu'_m
    exact hA_meas.inter ((measurableSet_le (measurable_const.mul hu'_m) hφ'_m).inter
      (measurableSet_lt measurable_const hu'_m))
  have hφ_diff : ∫ s in A, φ s ∂L1UnitMeasure - ∫ s in A, φ' s ∂L1UnitMeasure ≤ 8 * r := by
    have hd_int : Integrable (fun s ↦ 2 * |uf' s - uf s| + 2 * |vf' s - vf s|) L1UnitMeasure := by
      have h1 : Integrable (fun s ↦ |uf' s - uf s|) L1UnitMeasure := by
        refine (L1.integrable_coeFn (u' - u)).norm.congr ?_
        filter_upwards [Lp.coeFn_sub u' u] with s hs
        rw [hs, Pi.sub_apply, Real.norm_eq_abs]
      have h2 : Integrable (fun s ↦ |vf' s - vf s|) L1UnitMeasure := by
        refine (L1.integrable_coeFn (v' - v)).norm.congr ?_
        filter_upwards [Lp.coeFn_sub v' v] with s hs
        rw [hs, Pi.sub_apply, Real.norm_eq_abs]
      exact (h1.const_mul 2).add (h2.const_mul 2)
    have hpt : ∀ s, φ s - φ' s ≤ 2 * |uf' s - uf s| + 2 * |vf' s - vf s| := by
      intro s
      have e1 : |uf s - vf s| - |uf' s - vf' s| ≤ |uf' s - uf s| + |vf' s - vf s| := by
        have htri : |uf s - vf s| ≤ |uf' s - vf' s| + |(uf s - vf s) - (uf' s - vf' s)| := by
          have := abs_sub (uf' s - vf' s) ((uf' s - vf' s) - (uf s - vf s))
          simpa [sub_sub_cancel, abs_sub_comm] using this
        have htri2 : |(uf s - vf s) - (uf' s - vf' s)| ≤ |uf' s - uf s| + |vf' s - vf s| := by
          rw [show (uf s - vf s) - (uf' s - vf' s) = -(uf' s - uf s) + (vf' s - vf s) by ring]
          calc |-(uf' s - uf s) + (vf' s - vf s)|
              ≤ |-(uf' s - uf s)| + |vf' s - vf s| := abs_add_le _ _
            _ = |uf' s - uf s| + |vf' s - vf s| := by rw [abs_neg]
        linarith
      have e2 : |vf' s| - |vf s| ≤ |vf' s - vf s| := by
        have := abs_sub_le (vf' s) (vf s) 0
        simpa using this
      have e3 : |uf s| - |uf' s| ≤ |uf' s - uf s| := by
        have := abs_sub_le (uf s) (uf' s) 0
        simpa [abs_sub_comm] using this
      dsimp only [φ, φ']
      linarith
    have hmono : ∫ s in A, (φ s - φ' s) ∂L1UnitMeasure ≤
        ∫ s in A, (2 * |uf' s - uf s| + 2 * |vf' s - vf s|) ∂L1UnitMeasure :=
      setIntegral_mono_on (hφ_int.sub hφ'_int).integrableOn hd_int.integrableOn hA_meas
        fun s _ ↦ hpt s
    have hle_all : ∫ s in A, (2 * |uf' s - uf s| + 2 * |vf' s - vf s|) ∂L1UnitMeasure ≤
        ∫ s, (2 * |uf' s - uf s| + 2 * |vf' s - vf s|) ∂L1UnitMeasure :=
      setIntegral_le_integral hd_int (Eventually.of_forall fun _ ↦ by positivity)
    have h_all : ∫ s, (2 * |uf' s - uf s| + 2 * |vf' s - vf s|) ∂L1UnitMeasure =
        2 * ‖u' - u‖ + 2 * ‖v' - v‖ := by
      have hi1 : Integrable (fun s ↦ |uf' s - uf s|) L1UnitMeasure := by
        refine (L1.integrable_coeFn (u' - u)).norm.congr ?_
        filter_upwards [Lp.coeFn_sub u' u] with s hs
        rw [hs, Pi.sub_apply, Real.norm_eq_abs]
      have hi2 : Integrable (fun s ↦ |vf' s - vf s|) L1UnitMeasure := by
        refine (L1.integrable_coeFn (v' - v)).norm.congr ?_
        filter_upwards [Lp.coeFn_sub v' v] with s hs
        rw [hs, Pi.sub_apply, Real.norm_eq_abs]
      rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
        integral_const_mul]
      have n1 : ∫ s, |uf' s - uf s| ∂L1UnitMeasure = ‖u' - u‖ := by
        rw [MeasureTheory.L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u' u] with s hs
        rw [hs, Pi.sub_apply, Real.norm_eq_abs]
      have n2 : ∫ s, |vf' s - vf s| ∂L1UnitMeasure = ‖v' - v‖ := by
        rw [MeasureTheory.L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub v' v] with s hs
        rw [hs, Pi.sub_apply, Real.norm_eq_abs]
      rw [n1, n2]
    rw [← integral_sub hφ_int.integrableOn hφ'_int.integrableOn]
    linarith [hmono, hle_all, h_all, hu'u, hv'v]
  have hA_diff_int : ∫ s in A \ A', φ' s ∂L1UnitMeasure ≤ η / 8 := by
    have hpt : ∀ s ∈ A \ A', φ' s ≤ α * |uf' s| := by
      intro s ⟨hsA, hns⟩
      simp only [A', mem_ofPred_eq, not_and, not_lt] at hns
      by_cases h1 : α * |uf' s| ≤ φ' s
      · have h0 : |uf' s| = 0 := le_antisymm (hns hsA h1) (abs_nonneg _)
        rw [h0, mul_zero]
        linarith [hφ'_le s, h0]
      · exact (lt_of_not_ge h1).le
    have hmono : ∫ s in A \ A', φ' s ∂L1UnitMeasure ≤
        ∫ s in A \ A', α * |uf' s| ∂L1UnitMeasure :=
      setIntegral_mono_on hφ'_int.integrableOn (huf'_int.abs.const_mul α).integrableOn
        (hA_meas.diff hA'_meas) hpt
    have hbound : ∫ s in A \ A', α * |uf' s| ∂L1UnitMeasure ≤ α * ‖u'‖ := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      calc ∫ s in A \ A', |uf' s| ∂L1UnitMeasure
          ≤ ∫ s, |uf' s| ∂L1UnitMeasure :=
            setIntegral_le_integral huf'_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
        _ = ∫ s, ‖uf' s‖ ∂L1UnitMeasure := by simp [Real.norm_eq_abs]
    have hbound2 : α * ‖u'‖ ≤ η / 8 := by
      rw [show α = η / (8 * (‖u‖ + 1)) from rfl, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity : 0 < 8 * (‖u‖ + 1)) (by norm_num : (0 : ℝ) < 8)]
      nlinarith [hu'_norm, hη]
    exact hmono.trans (hbound.trans hbound2)
  have hA'_phi_pos : η / 8 ≤ ∫ s in A', φ' s ∂L1UnitMeasure := by
    have hsplit : ∫ s in A, φ' s ∂L1UnitMeasure =
        ∫ s in A', φ' s ∂L1UnitMeasure + ∫ s in A \ A', φ' s ∂L1UnitMeasure := by
      rw [← setIntegral_union (disjoint_sdiff_self_right) (hA_meas.diff hA'_meas)
        hφ'_int.integrableOn hφ'_int.integrableOn, union_sdiff_cancel hA'_sub]
    have h8r : 8 * r ≤ η / 4 := by linarith [min_le_left (η / 32) (1 / 4 : ℝ)]
    linarith [hA_int, hφ_diff, hA_diff_int, hsplit, h8r]
  set M' : ℝ := ∫ s in A', |uf' s| ∂L1UnitMeasure
  have hM'_pos : 0 < M' := by
    have hle : ∫ s in A', φ' s ∂L1UnitMeasure ≤ 2 * M' := by
      rw [show 2 * M' = ∫ s in A', 2 * |uf' s| ∂L1UnitMeasure by rw [integral_const_mul]]
      exact setIntegral_mono_on hφ'_int.integrableOn (huf'_int.abs.const_mul 2).integrableOn
        hA'_meas fun s _ ↦ hφ'_le s
    linarith
  have hM'_le : M' ≤ ‖u'‖ := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    calc M' ≤ ∫ s, |uf' s| ∂L1UnitMeasure :=
          setIntegral_le_integral huf'_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ = ∫ s, ‖uf' s‖ ∂L1UnitMeasure := by simp [Real.norm_eq_abs]
  have hu'_pos : 0 < ‖u'‖ := lt_of_lt_of_le hM'_pos hM'_le
  set tStar : ℝ := M' / ‖u'‖
  have htStar_pos : 0 < tStar := div_pos hM'_pos hu'_pos
  have htStar_le : tStar ≤ 1 := (div_le_one hu'_pos).mpr hM'_le
  set g : ℝ → ℝ := fun a ↦ ∫ s in A' ∩ Iic a, |uf' s| ∂L1UnitMeasure
  have hg_cont : Continuous g := continuous_setIntegral_Iic hA'_meas huf'_int.abs
  have hg_mono : Monotone g := by
    intro a b hab
    exact setIntegral_mono_set huf'_int.abs.integrableOn
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ ⟨hsA', hle⟩ ↦ ⟨hsA', hle.trans hab⟩)
  have hg_0 : g 0 = 0 := setIntegral_Iic_zero A' _
  have hg_1 : g 1 = M' := setIntegral_Iic_one hA'_meas _
  set aFun : ℝ → ℝ := fun t ↦ sInf {a ∈ Icc (0 : ℝ) 1 | t * ‖u'‖ ≤ g a}
  have haFun_eq : ∀ t ∈ Icc (0 : ℝ) tStar, g (aFun t) = t * ‖u'‖ := by
    intro t ht
    set S : Set ℝ := {a ∈ Icc (0 : ℝ) 1 | t * ‖u'‖ ≤ g a}
    have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by
      rw [hg_1, show M' = tStar * ‖u'‖ by simp [tStar, hu'_pos.ne']]
      exact mul_le_mul_of_nonneg_right ht.2 hu'_pos.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
    have hge : t * ‖u'‖ ≤ g (aFun t) := (hS_closed.csInf_mem hS_ne hS_bdd).2
    have hivt : ∃ b ∈ Icc (0 : ℝ) 1, g b = t * ‖u'‖ := by
      have hmem : t * ‖u'‖ ∈ Icc (g 0) (g 1) := by
        rw [hg_0, hg_1]
        refine ⟨mul_nonneg ht.1 hu'_pos.le, ?_⟩
        rw [show M' = tStar * ‖u'‖ by simp [tStar, hu'_pos.ne']]
        exact mul_le_mul_of_nonneg_right ht.2 hu'_pos.le
      exact intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem
    rcases hivt with ⟨b, hbIcc, hgb⟩
    have hbS : b ∈ S := ⟨hbIcc, hgb.ge⟩
    have hle : g (aFun t) ≤ g b := hg_mono (csInf_le hS_bdd hbS)
    linarith
  have haFun_mono : ∀ {s t}, s ∈ Icc (0 : ℝ) tStar → t ∈ Icc (0 : ℝ) tStar →
      s ≤ t → aFun s ≤ aFun t := by
    intro s t hs ht hst
    set Ss : Set ℝ := {a ∈ Icc (0 : ℝ) 1 | s * ‖u'‖ ≤ g a}
    set St : Set ℝ := {a ∈ Icc (0 : ℝ) 1 | t * ‖u'‖ ≤ g a}
    have hSt_ne : St.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by
      rw [hg_1, show M' = tStar * ‖u'‖ by simp [tStar, hu'_pos.ne']]
      exact mul_le_mul_of_nonneg_right ht.2 hu'_pos.le⟩
    have hSs_bdd : BddBelow Ss := ⟨0, fun _ h ↦ h.1.1⟩
    refine csInf_le_csInf hSs_bdd hSt_ne ?_
    intro a ha
    exact ⟨ha.1, le_trans (mul_le_mul_of_nonneg_right hst hu'_pos.le) ha.2⟩
  set γFun : I → L1Unit := fun t ↦
    if h : (t : ℝ) ≤ tStar then
      x' + lpInd (hA'_meas.inter measurableSet_Iic : MeasurableSet (A' ∩ Iic (aFun (t : ℝ)))) u'
    else
      x' + lpInd hA'_meas u' + (((t : ℝ) - tStar) / (1 - tStar)) • lpInd hA'_meas.compl u'
  have hγ_le : ∀ {t : I}, (t : ℝ) ≤ tStar →
      γFun t =
        x' + lpInd (hA'_meas.inter measurableSet_Iic :
          MeasurableSet (A' ∩ Iic (aFun (t : ℝ)))) u' := by
    intro t ht
    dsimp only [γFun]
    split_ifs
    rfl
  have hγ_gt : ∀ {t : I}, tStar < (t : ℝ) →
      γFun t =
        x' + lpInd hA'_meas u' + (((t : ℝ) - tStar) / (1 - tStar)) • lpInd hA'_meas.compl u' := by
    intro t ht
    dsimp only [γFun]
    split_ifs with h
    · exact absurd h (not_le.mpr ht)
    · rfl
  have hdist_γFun : ∀ s t : I, dist (γFun s) (γFun t) = |(s : ℝ) - (t : ℝ)| * ‖u'‖ := by
    have hle_case : ∀ s t : I, (s : ℝ) ≤ (t : ℝ) →
        dist (γFun s) (γFun t) = ((t : ℝ) - (s : ℝ)) * ‖u'‖ := by
      intro s t hst
      have hAc_int' : ∫ x in A'ᶜ, |uf' x| ∂L1UnitMeasure = (1 - tStar) * ‖u'‖ := by
        have hsum := integral_add_compl hA'_meas huf'_int.abs
        have htot : ∫ x, |uf' x| ∂L1UnitMeasure = ‖u'‖ := by
          rw [MeasureTheory.L1.norm_eq_integral_norm]
          simp [uf', Real.norm_eq_abs]
        have hMt : M' = tStar * ‖u'‖ := by simp [tStar, hu'_pos.ne']
        linarith
      by_cases ht : (t : ℝ) ≤ tStar
      · have hs : (s : ℝ) ≤ tStar := hst.trans ht
        rw [dist_eq_norm, hγ_le hs, hγ_le ht]
        have hdiff : (x' + lpInd (hA'_meas.inter measurableSet_Iic :
              MeasurableSet (A' ∩ Iic (aFun (t : ℝ)))) u') -
            (x' + lpInd (hA'_meas.inter measurableSet_Iic :
              MeasurableSet (A' ∩ Iic (aFun (s : ℝ)))) u') =
            lpInd (hA'_meas.inter measurableSet_Iic : MeasurableSet (A' ∩ Iic (aFun (t : ℝ)))) u' -
              lpInd (hA'_meas.inter measurableSet_Iic : MeasurableSet (A' ∩ Iic (aFun (s : ℝ))))
                u' := by abel
        rw [norm_sub_rev, hdiff, norm_lpInd_sub (hA'_meas.inter measurableSet_Iic)
          (hA'_meas.inter measurableSet_Iic)
          (inter_subset_inter_right A' (Iic_subset_Iic.mpr
            (haFun_mono ⟨s.2.1, hs⟩ ⟨t.2.1, ht⟩ hst)))]
        have hset : (A' ∩ Iic (aFun (t : ℝ))) \ (A' ∩ Iic (aFun (s : ℝ))) ∪
            (A' ∩ Iic (aFun (s : ℝ))) = A' ∩ Iic (aFun (t : ℝ)) :=
          sdiff_union_of_subset (inter_subset_inter_right A'
            (Iic_subset_Iic.mpr (haFun_mono ⟨s.2.1, hs⟩ ⟨t.2.1, ht⟩ hst)))
        have hsplit : g (aFun (t : ℝ)) =
            (∫ x in (A' ∩ Iic (aFun (t : ℝ))) \ (A' ∩ Iic (aFun (s : ℝ))), |uf' x| ∂L1UnitMeasure) +
              g (aFun (s : ℝ)) := by
          rw [← setIntegral_union disjoint_sdiff_self_left
            (hA'_meas.inter measurableSet_Iic)
            huf'_int.abs.integrableOn huf'_int.abs.integrableOn, hset]
        rw [haFun_eq (t : ℝ) ⟨t.2.1, ht⟩, haFun_eq (s : ℝ) ⟨s.2.1, hs⟩] at hsplit
        linarith
      · have ht_gt : tStar < (t : ℝ) := lt_of_not_ge ht
        have htStar_lt : tStar < 1 := lt_of_lt_of_le ht_gt t.2.2
        have h1t_ne : 1 - tStar ≠ 0 := sub_ne_zero.mpr htStar_lt.ne'
        by_cases hs : (s : ℝ) ≤ tStar
        · rw [dist_eq_norm, norm_sub_rev, hγ_le hs, hγ_gt ht_gt]
          have hsub : A' ∩ Iic (aFun (s : ℝ)) ⊆ A' := inter_subset_left
          have hdiff : (x' + lpInd hA'_meas u' +
                (((t : ℝ) - tStar) / (1 - tStar)) • lpInd hA'_meas.compl u') -
              (x' + lpInd (hA'_meas.inter measurableSet_Iic :
                MeasurableSet (A' ∩ Iic (aFun (s : ℝ)))) u') =
              (lpInd hA'_meas u' -
                lpInd (hA'_meas.inter measurableSet_Iic :
                  MeasurableSet (A' ∩ Iic (aFun (s : ℝ)))) u') +
              (((t : ℝ) - tStar) / (1 - tStar)) • lpInd hA'_meas.compl u' := by abel
          rw [hdiff, MeasureTheory.L1.norm_eq_integral_norm]
          have hc : (((t : ℝ) - tStar) / (1 - tStar)) ≥ 0 :=
            div_nonneg (sub_nonneg.mpr ht_gt.le) (sub_nonneg.mpr htStar_lt.le)
          have hsum_ae : (fun x ↦ ‖(↑↑((lpInd hA'_meas u' -
                lpInd (hA'_meas.inter measurableSet_Iic :
                  MeasurableSet (A' ∩ Iic (aFun (s : ℝ)))) u') +
                (((t : ℝ) - tStar) / (1 - tStar)) • lpInd hA'_meas.compl u') : ℝ → ℝ) x‖)
              =ᵐ[L1UnitMeasure] fun x ↦
                (A' \ (A' ∩ Iic (aFun (s : ℝ)))).indicator (fun x ↦ |uf' x|) x +
                  A'ᶜ.indicator (fun x ↦ (((t : ℝ) - tStar) / (1 - tStar)) * |uf' x|) x := by
            filter_upwards [
              Lp.coeFn_add (lpInd hA'_meas u' - lpInd (hA'_meas.inter measurableSet_Iic) u')
                ((((t : ℝ) - tStar) / (1 - tStar)) • lpInd hA'_meas.compl u'),
              Lp.coeFn_sub (lpInd hA'_meas u') (lpInd (hA'_meas.inter measurableSet_Iic) u'),
              Lp.coeFn_smul (((t : ℝ) - tStar) / (1 - tStar)) (lpInd hA'_meas.compl u'),
              lpInd_coeFn hA'_meas u',
              lpInd_coeFn (hA'_meas.inter measurableSet_Iic :
                MeasurableSet (A' ∩ Iic (aFun (s : ℝ)))) u',
              lpInd_coeFn hA'_meas.compl u']
              with x ha hb hsm hA1 hAs hAc
            rw [ha, Pi.add_apply, hb, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul,
              hA1, hAs, hAc, Real.norm_eq_abs]
            dsimp only [uf']
            by_cases hxA' : x ∈ A' <;> by_cases hxI : x ∈ Iic (aFun (s : ℝ))
            · simp [hxA', hxI]
            · simp [hxA', hxI]
            · simp [hxA', hxI, abs_mul, abs_of_nonneg hc]
            · simp [hxA', hxI, abs_mul, abs_of_nonneg hc]
          rw [integral_congr_ae hsum_ae, integral_add
            ((huf'_int.abs).indicator (hA'_meas.diff (hA'_meas.inter measurableSet_Iic)))
            ((huf'_int.abs.const_mul _).indicator hA'_meas.compl),
            integral_indicator (hA'_meas.diff (hA'_meas.inter measurableSet_Iic)),
            integral_indicator hA'_meas.compl, integral_const_mul]
          have hsplit : M' =
              (∫ x in A' \ (A' ∩ Iic (aFun (s : ℝ))), |uf' x| ∂L1UnitMeasure) +
                g (aFun (s : ℝ)) := by
            rw [← setIntegral_union disjoint_sdiff_self_left (hA'_meas.inter measurableSet_Iic)
              huf'_int.abs.integrableOn huf'_int.abs.integrableOn, sdiff_union_of_subset hsub]
          rw [haFun_eq (s : ℝ) ⟨s.2.1, hs⟩] at hsplit
          have hMt : M' = tStar * ‖u'‖ := by simp [tStar, hu'_pos.ne']
          rw [hAc_int']
          have h1s : ∫ x in A' \ (A' ∩ Iic (aFun (s : ℝ))), |uf' x| ∂L1UnitMeasure =
              (tStar - (s : ℝ)) * ‖u'‖ := by linarith
          rw [h1s]
          field_simp [h1t_ne]
          ring
        · have hs_gt : tStar < (s : ℝ) := lt_of_not_ge hs
          rw [dist_eq_norm, norm_sub_rev, hγ_gt ht_gt, hγ_gt hs_gt]
          have hdiff : (x' + lpInd hA'_meas u' +
                (((t : ℝ) - tStar) / (1 - tStar)) • lpInd hA'_meas.compl u') -
              (x' + lpInd hA'_meas u' +
                (((s : ℝ) - tStar) / (1 - tStar)) • lpInd hA'_meas.compl u') =
              (((t : ℝ) - (s : ℝ)) / (1 - tStar)) • lpInd hA'_meas.compl u' := by
            rw [show ((t : ℝ) - (s : ℝ)) / (1 - tStar) =
              ((t : ℝ) - tStar) / (1 - tStar) - ((s : ℝ) - tStar) / (1 - tStar) by ring]
            module
          rw [hdiff, norm_smul, Real.norm_eq_abs, norm_lpInd, hAc_int',
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr htStar_lt.le))]
          field_simp [h1t_ne]
    intro s t
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [hle_case s t hst, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    · rw [dist_comm, hle_case t s hts, abs_of_nonneg (sub_nonneg.mpr hts)]
  let γ : C(I, L1Unit) := ⟨γFun, continuous_iff_continuousAt.mpr fun t₀ ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (‖u'‖ + 1), div_pos hε (by positivity), fun {t} ht ↦ ?_⟩
    rw [hdist_γFun]
    rw [Subtype.dist_eq, Real.dist_eq] at ht
    calc |(t : ℝ) - (t₀ : ℝ)| * ‖u'‖
        < (ε / (‖u'‖ + 1)) * (‖u'‖ + 1) := by
          gcongr
          linarith
      _ = ε := div_mul_cancel₀ ε (by positivity)⟩
  have hγ_mem : γ ∈ geodesicPaths L1Unit := by
    rw [mem_geodesicPaths_iff]
    intro s t
    have h01 : dist (γ 0) (γ 1) = ‖u'‖ := by
      change dist (γFun 0) (γFun 1) = ‖u'‖
      rw [hdist_γFun 0 1]
      norm_num
    rw [h01]
    exact hdist_γFun s t
  have hγ_0 : γ 0 = x' := by
    change γFun 0 = x'
    rw [hγ_le htStar_pos.le]
    have h0 : ‖lpInd (hA'_meas.inter measurableSet_Iic :
        MeasurableSet (A' ∩ Iic (aFun 0))) u'‖ = 0 := by
      rw [norm_lpInd]
      exact haFun_eq 0 ⟨le_rfl, htStar_pos.le⟩ |>.trans (by simp)
    rw [norm_eq_zero] at h0
    simp [h0]
  have hγ_1 : γ 1 = y' := by
    change γFun 1 = y'
    by_cases h1 : (1 : ℝ) ≤ tStar
    · rw [hγ_le h1]
      have ht1 : tStar = 1 := le_antisymm htStar_le h1
      have hM1 : M' = ‖u'‖ := by
        rw [← one_mul ‖u'‖, ← ht1]
        exact (div_mul_cancel₀ M' hu'_pos.ne').symm
      have hsub1 : A' ∩ Iic (aFun 1) ⊆ A' := inter_subset_left
      have hnorm : ‖lpInd hA'_meas u' -
          lpInd (hA'_meas.inter measurableSet_Iic : MeasurableSet (A' ∩ Iic (aFun 1))) u'‖ = 0 := by
        rw [norm_lpInd_sub (hA'_meas.inter measurableSet_Iic) hA'_meas hsub1]
        have hsplit : M' =
            (∫ x in A' \ (A' ∩ Iic (aFun 1)), |uf' x| ∂L1UnitMeasure) + g (aFun 1) := by
          rw [← setIntegral_union disjoint_sdiff_self_left (hA'_meas.inter measurableSet_Iic)
            huf'_int.abs.integrableOn huf'_int.abs.integrableOn, sdiff_union_of_subset hsub1]
        rw [haFun_eq 1 ⟨zero_le_one, h1⟩, one_mul] at hsplit
        linarith
      have heq1 : lpInd (hA'_meas.inter measurableSet_Iic :
          MeasurableSet (A' ∩ Iic (aFun 1))) u' = lpInd hA'_meas u' :=
        (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
      have hcomp0 : ‖lpInd hA'_meas.compl u'‖ = 0 := by
        rw [norm_lpInd]
        have hsum := integral_add_compl hA'_meas huf'_int.abs
        have htot : ∫ x, |uf' x| ∂L1UnitMeasure = ‖u'‖ := by
          rw [MeasureTheory.L1.norm_eq_integral_norm]
          simp [uf', Real.norm_eq_abs]
        linarith
      have heq2 : lpInd hA'_meas u' = u' := by
        have := lpInd_add_compl hA'_meas u'
        rw [norm_eq_zero.mp hcomp0, add_zero] at this
        exact this
      rw [heq1, heq2]
      simp [u']
    · rw [hγ_gt (lt_of_not_ge h1)]
      have h1t : (((1 : I) : ℝ) - tStar) / (1 - tStar) = 1 := by
        change (1 - tStar) / (1 - tStar) = 1
        exact div_self (sub_ne_zero.mpr (lt_of_not_ge h1).ne')
      rw [h1t, one_smul, add_assoc, lpInd_add_compl hA'_meas u']
      simp [u']
  refine ⟨γ, hγ_mem, hγ_0, hγ_1, ?_⟩
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hmem : Ioo (0 : ℝ) tStar ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT htStar_pos
  filter_upwards [hmem] with t ht
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans htStar_le⟩
  have hIcc : IccExtend zero_le_one γ t = γ ⟨t, htIcc⟩ := by
    simp [IccExtend, projIcc_of_mem zero_le_one htIcc]
  rw [hIcc]
  change ((-(1 - α) * dist x' y' : ℝ) : EReal) ≤
    (((dist (γFun ⟨t, htIcc⟩) z' - dist x' z') / t : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff, le_div_iff₀ ht.1]
  have hγt : γFun ⟨t, htIcc⟩ =
      x' + lpInd (hA'_meas.inter measurableSet_Iic :
        MeasurableSet (A' ∩ Iic (aFun t))) u' := hγ_le ht.2.le
  rw [hγt, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have h1 : x' + lpInd (hA'_meas.inter measurableSet_Iic :
      MeasurableSet (A' ∩ Iic (aFun t))) u' - z' =
      lpInd (hA'_meas.inter measurableSet_Iic :
        MeasurableSet (A' ∩ Iic (aFun t))) u' - v' := by simp only [v']; abel
  rw [h1, norm_lpInd_sub_eq (hA'_meas.inter measurableSet_Iic) u' v']
  have hv_split : ‖v'‖ =
      (∫ s in A' ∩ Iic (aFun t), |vf' s| ∂L1UnitMeasure) +
        ∫ s in (A' ∩ Iic (aFun t))ᶜ, |vf' s| ∂L1UnitMeasure := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    have hv_abs : (fun s ↦ ‖vf' s‖) = fun s ↦ |vf' s| := funext fun s ↦ Real.norm_eq_abs _
    rw [hv_abs]
    exact (integral_add_compl (hA'_meas.inter measurableSet_Iic) hvf'_int.abs).symm
  rw [show ‖x' - z'‖ = ‖v'‖ by rw [show x' - z' = -v' by simp only [v']; abel, norm_neg],
    hv_split]
  have hsub_int :
      ((∫ s in A' ∩ Iic (aFun t), |uf' s - vf' s| ∂L1UnitMeasure) +
          ∫ s in (A' ∩ Iic (aFun t))ᶜ, |vf' s| ∂L1UnitMeasure) -
        ((∫ s in A' ∩ Iic (aFun t), |vf' s| ∂L1UnitMeasure) +
          ∫ s in (A' ∩ Iic (aFun t))ᶜ, |vf' s| ∂L1UnitMeasure) =
      ∫ s in A' ∩ Iic (aFun t), (|uf' s - vf' s| - |vf' s|) ∂L1UnitMeasure := by
    rw [show ((∫ s in A' ∩ Iic (aFun t), |uf' s - vf' s| ∂L1UnitMeasure) +
          ∫ s in (A' ∩ Iic (aFun t))ᶜ, |vf' s| ∂L1UnitMeasure) -
        ((∫ s in A' ∩ Iic (aFun t), |vf' s| ∂L1UnitMeasure) +
          ∫ s in (A' ∩ Iic (aFun t))ᶜ, |vf' s| ∂L1UnitMeasure) =
        (∫ s in A' ∩ Iic (aFun t), |uf' s - vf' s| ∂L1UnitMeasure) -
          ∫ s in A' ∩ Iic (aFun t), |vf' s| ∂L1UnitMeasure by ring]
    rw [← integral_sub huv'_int.integrableOn hvf'_int.abs.integrableOn]
  rw [hsub_int]
  have hlow : -(1 - α) * g (aFun t) ≤
      ∫ s in A' ∩ Iic (aFun t), (|uf' s - vf' s| - |vf' s|) ∂L1UnitMeasure := by
    rw [show -(1 - α) * g (aFun t) =
      ∫ s in A' ∩ Iic (aFun t), -(1 - α) * |uf' s| ∂L1UnitMeasure by rw [integral_const_mul]]
    refine setIntegral_mono_on (huf'_int.abs.const_mul (-(1 - α))).integrableOn
      (huv'_int.sub hvf'_int.abs).integrableOn (hA'_meas.inter measurableSet_Iic) ?_
    intro s ⟨hsA', _⟩
    have hαs : α * |uf' s| ≤ φ' s := hsA'.2.1
    dsimp only [φ'] at hαs
    linarith
  rw [show ‖x' - y'‖ = ‖u'‖ by rw [show x' - y' = -u' by simp only [u']; abel, norm_neg]]
  rw [haFun_eq t ⟨ht.1.le, ht.2.le⟩] at hlow
  linarith

end Papers.arxiv_2410_22567
