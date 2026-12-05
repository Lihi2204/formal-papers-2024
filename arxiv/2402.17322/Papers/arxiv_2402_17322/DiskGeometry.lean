module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_17322.OuterFaceSubdiv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Disk Deduplication, Semicircle Decomposition, and Radial Spoke Geometry

This module provides the geometric building blocks for the linear disk union-complexity proof
(`DiskUnionComplexity.lean`), unconditionally under standard Lean axioms:

- `nonRedundantDisks`, `unionObjects_nonRedundantDisks`, `nonRedundantDisks_center_injOn`.
- `sphere_inter_sphere_ncard_le_two_general`: unequal-radius 2-circle intersection bound.
- `ClosedDisk.rightSemicircle`, `ClosedDisk.leftSemicircle`, `diskSemi`,
  `diskSemi_pairwiseInterBound`, `abs_arcIntWind_diskSemi_subarc_le_one`.
- `radial_spokes_disjoint`, `same_center_spokes_disjoint`, `vCurve`,
  `isConnected_sdiff_finset_of_isOpen`.
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.Contour

/-! ### Non-redundant disks and unequal-radius circle intersections -/

section DiskDeduplication

/-- If `d₁.toSet ⊆ d₂.toSet`, then `‖d₁.center - d₂.center‖ + d₁.radius ≤ d₂.radius`. -/
theorem ClosedDisk.dist_add_radius_le_of_subset {d₁ d₂ : ClosedDisk} (hsub : d₁.toSet ⊆ d₂.toSet) :
    ‖d₁.center - d₂.center‖ + d₁.radius ≤ d₂.radius := by
  by_cases hc : d₁.center = d₂.center
  · rw [hc, sub_self, norm_zero, zero_add]
    have hmem : d₂.center + (d₁.radius : ℂ) ∈ d₁.toSet := by
      rw [ClosedDisk.toSet_eq, Metric.mem_closedBall, Complex.dist_eq, hc]
      simp [abs_of_pos d₁.radius_pos]
    have h2 := hsub hmem
    rw [ClosedDisk.toSet_eq, Metric.mem_closedBall, Complex.dist_eq] at h2
    simpa [abs_of_pos d₁.radius_pos] using h2
  · set u : ℂ := d₁.center - d₂.center
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
    let w : ℂ := d₁.center + ((d₁.radius / ‖u‖ : ℝ) : ℂ) * u
    have hw1 : w ∈ d₁.toSet := by
      rw [ClosedDisk.toSet_eq, Metric.mem_closedBall, Complex.dist_eq]
      have hdiff : w - d₁.center = ((d₁.radius / ‖u‖ : ℝ) : ℂ) * u := by simp [w]
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg d₁.radius_pos.le
        hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
    have hw2 := hsub hw1
    rw [ClosedDisk.toSet_eq, Metric.mem_closedBall, Complex.dist_eq] at hw2
    have hdiff2 : w - d₂.center = (((1 + d₁.radius / ‖u‖ : ℝ)) : ℂ) * u := by
      simp only [w, u]; push_cast; ring
    rw [hdiff2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg zero_le_one (div_nonneg d₁.radius_pos.le hu_pos.le)),
      add_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne'] at hw2
    exact hw2

/-- Converse inclusion criterion for closed disks:
`‖d₁.center - d₂.center‖ + d₁.radius ≤ d₂.radius → d₁.toSet ⊆ d₂.toSet`. -/
theorem ClosedDisk.subset_of_dist_add_radius_le {d₁ d₂ : ClosedDisk}
    (h : ‖d₁.center - d₂.center‖ + d₁.radius ≤ d₂.radius) :
    d₁.toSet ⊆ d₂.toSet := by
  intro z hz
  rw [ClosedDisk.toSet_eq, Metric.mem_closedBall, Complex.dist_eq] at hz ⊢
  calc ‖z - d₂.center‖ = ‖(z - d₁.center) + (d₁.center - d₂.center)‖ := by ring_nf
    _ ≤ ‖z - d₁.center‖ + ‖d₁.center - d₂.center‖ := norm_add_le _ _
    _ ≤ d₁.radius + ‖d₁.center - d₂.center‖ := by linarith
    _ ≤ d₂.radius := by linarith

/-- Two closed disks with `d₁.toSet ⊆ d₂.toSet` and `d₂.radius ≤ d₁.radius` are equal. -/
theorem ClosedDisk.eq_of_subset_of_radius_ge {d₁ d₂ : ClosedDisk}
    (hsub : d₁.toSet ⊆ d₂.toSet) (hr : d₂.radius ≤ d₁.radius) : d₁ = d₂ := by
  have hle := d₁.dist_add_radius_le_of_subset hsub
  have hnorm0 : ‖d₁.center - d₂.center‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  have hc : d₁.center = d₂.center := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hreq : d₁.radius = d₂.radius := le_antisymm (by linarith) hr
  cases d₁; cases d₂; simp only at hc hreq; subst hc; subst hreq; rfl

/-- Inclusion-maximal (non-redundant) disks in a finite family `S`. -/
noncomputable def nonRedundantDisks (S : Finset ClosedDisk) : Finset ClosedDisk := by
  classical
  exact S.filter fun d ↦ ∀ d' ∈ S, d.toSet ⊆ d'.toSet → d = d'

theorem nonRedundantDisks_subset (S : Finset ClosedDisk) : nonRedundantDisks S ⊆ S := by
  classical
  exact Finset.filter_subset _ S

theorem nonRedundantDisks_irred {S : Finset ClosedDisk} {d₁ d₂ : ClosedDisk}
    (h1 : d₁ ∈ nonRedundantDisks S) (h2 : d₂ ∈ nonRedundantDisks S)
    (hsub : d₁.toSet ⊆ d₂.toSet) : d₁ = d₂ := by
  classical
  exact (Finset.mem_filter.mp h1).2 d₂ (nonRedundantDisks_subset S h2) hsub

/-- Every disk `d ∈ S` is contained in some non-redundant disk `d' ∈ nonRedundantDisks S`. -/
theorem exists_mem_nonRedundantDisks_supset {S : Finset ClosedDisk} {d : ClosedDisk} (hd : d ∈ S) :
    ∃ d' ∈ nonRedundantDisks S, d.toSet ⊆ d'.toSet := by
  classical
  let C : Finset ClosedDisk := S.filter fun x ↦ d.toSet ⊆ x.toSet
  have hC_ne : C.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd, Subset.rfl⟩⟩
  obtain ⟨d', hd'_C, hd'_max⟩ := Finset.exists_max_image C ClosedDisk.radius hC_ne
  obtain ⟨hd'_S, hd_sub⟩ := Finset.mem_filter.mp hd'_C
  refine ⟨d', Finset.mem_filter.mpr ⟨hd'_S, fun d'' hd''_S hsub'' ↦ ?_⟩, hd_sub⟩
  have hd''_C : d'' ∈ C := Finset.mem_filter.mpr ⟨hd''_S, hd_sub.trans hsub''⟩
  exact ClosedDisk.eq_of_subset_of_radius_ge hsub'' (hd'_max d'' hd''_C)

/-- Removing redundant disks preserves the union of the disk family. -/
theorem unionObjects_nonRedundantDisks (S : Finset ClosedDisk) :
    unionObjects ClosedDisk.toSet (nonRedundantDisks S) = unionObjects ClosedDisk.toSet S := by
  apply Set.Subset.antisymm (unionObjects_mono (nonRedundantDisks_subset S))
  intro z hz
  obtain ⟨d, hd, hzd⟩ := mem_unionObjects_iff.mp hz
  obtain ⟨d', hd', hsub⟩ := exists_mem_nonRedundantDisks_supset hd
  exact mem_unionObjects_iff.mpr ⟨d', hd', hsub hzd⟩

/-- Distinct non-redundant disks have distinct centers. -/
theorem nonRedundantDisks_center_injOn (S : Finset ClosedDisk) :
    Set.InjOn ClosedDisk.center (nonRedundantDisks S : Set ClosedDisk) := by
  intro d₁ h1 d₂ h2 heq
  rcases le_total d₁.radius d₂.radius with hr | hr
  · exact nonRedundantDisks_irred h1 h2
      (ClosedDisk.subset_of_dist_add_radius_le
        (by rw [heq, sub_self, norm_zero, zero_add]; exact hr))
  · exact (nonRedundantDisks_irred h2 h1
      (ClosedDisk.subset_of_dist_add_radius_le
        (by rw [heq, sub_self, norm_zero, zero_add]; exact hr))).symm

/-- Two circles with distinct centers (and arbitrary radii) intersect in at most `2` points. -/
theorem sphere_inter_sphere_ncard_le_two_general {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hcc : c₁ ≠ c₂) :
    (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂).Finite ∧
      (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂).ncard ≤ 2 := by
  set d : ℂ := c₂ - c₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hcc.symm
  have hd_nsq : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd_ne
  set α : ℝ := (r₁ ^ 2 - r₂ ^ 2 + Complex.normSq d) / (2 * Complex.normSq d)
  set m : ℂ := c₁ + (α : ℂ) * d
  set n : ℂ := Complex.I * d
  set c0 : ℝ := (r₁ ^ 2 - α ^ 2 * Complex.normSq d) / Complex.normSq d
  let S2 : Set ℂ := {m + (Real.sqrt c0 : ℂ) * n, m - (Real.sqrt c0 : ℂ) * n}
  have hsub : Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ ⊆ S2 := by
    intro z ⟨h1, h2⟩
    rw [Metric.mem_sphere, Complex.dist_eq] at h1 h2
    have hsq1 : Complex.normSq (z - c₁) = r₁ ^ 2 := by rw [← Complex.sq_norm, h1]
    have hsq2 : Complex.normSq (z - c₂) = r₂ ^ 2 := by rw [← Complex.sq_norm, h2]
    set w : ℂ := z - m
    have hzc1 : z - c₁ = w + (α : ℂ) * d := by simp only [w, m]; ring
    have hzc2 : z - c₂ = w + ((α - 1 : ℝ) : ℂ) * d := by
      simp only [w, m, d]; push_cast; ring
    have hα_mul : 2 * α * Complex.normSq d = r₁ ^ 2 - r₂ ^ 2 + Complex.normSq d := by
      dsimp only [α]; field_simp [hd_nsq.ne']
    have hre_dot : w.re * d.re + w.im * d.im = 0 := by
      rw [hzc1, Complex.normSq_apply] at hsq1
      rw [hzc2, Complex.normSq_apply] at hsq2
      have hdns : Complex.normSq d = d.re * d.re + d.im * d.im := Complex.normSq_apply d
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hsq1 hsq2
      nlinarith
    have hw_eq : w = ((w.im * d.re - w.re * d.im) / Complex.normSq d : ℝ) * n := by
      apply Complex.ext
      · simp only [n, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, zero_add, sub_zero]
        have hns : Complex.normSq d = d.re * d.re + d.im * d.im := Complex.normSq_apply d
        field_simp [hd_nsq.ne']
        linear_combination d.re * hre_dot + w.re * hns
      · simp only [n, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, zero_add]
        have hns : Complex.normSq d = d.re * d.re + d.im * d.im := Complex.normSq_apply d
        field_simp [hd_nsq.ne']
        linear_combination d.im * hre_dot + w.im * hns
    set t : ℝ := (w.im * d.re - w.re * d.im) / Complex.normSq d
    have ht_sq : t ^ 2 = c0 := by
      have hw_nsq : Complex.normSq w = t ^ 2 * Complex.normSq d := by
        rw [hw_eq, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul,
          Complex.normSq_I, one_mul, sq]
      have h1_exp : Complex.normSq (z - c₁) =
          Complex.normSq w + α ^ 2 * Complex.normSq d := by
        rw [hzc1, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        linear_combination 2 * α * hre_dot
      have htsq_mul : t ^ 2 * Complex.normSq d = r₁ ^ 2 - α ^ 2 * Complex.normSq d := by
        linarith [hsq1, h1_exp, hw_nsq]
      dsimp only [c0]
      exact (eq_div_iff hd_nsq.ne').mpr htsq_mul
    have hc0_nn : 0 ≤ c0 := ht_sq ▸ sq_nonneg t
    have ht_pm : t = Real.sqrt c0 ∨ t = -Real.sqrt c0 := by
      have hsq_eq : t ^ 2 = (Real.sqrt c0) ^ 2 := by rw [ht_sq, Real.sq_sqrt hc0_nn]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
    have hz_eq : z = m + (t : ℂ) * n := by
      have : z = m + w := by simp [w]
      rw [this, hw_eq]
    rcases ht_pm with ht | ht
    · exact Or.inl (by rw [ht] at hz_eq; exact hz_eq)
    · exact Or.inr (Set.mem_singleton_iff.mpr (by rw [ht] at hz_eq; rw [hz_eq]; push_cast; ring))
  have hS2_fin : S2.Finite := (Set.finite_singleton _).insert _
  refine ⟨hS2_fin.subset hsub, (Set.ncard_le_ncard hsub hS2_fin).trans ?_⟩
  exact (Set.ncard_insert_le _ _).trans (by simp)

end DiskDeduplication

/-! ### Semicircle decomposition of disks (`|arcIntWind| ≤ 1`, `PairwiseInterBound 2`) -/

section Semicircles

namespace ClosedDisk

/-- Right semicircle of `d`, traversing `circleMap d.center d.radius` from `-π/2` to `+π/2`
(strictly increasing imaginary part). -/
noncomputable def rightSemicircle (d : ClosedDisk) : PlanarCurve where
  gamma t := circleMap d.center d.radius (-Real.pi / 2 + Real.pi * t)
  ac := by
    have hθ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ -Real.pi / 2 + Real.pi * t) 0 1 := by
      have heq : (fun t : ℝ ↦ -Real.pi / 2 + Real.pi * t) =
          fun t ↦ -Real.pi / 2 + t • Real.pi := by ext t; simp [mul_comm]
      rw [heq]
      exact TauCeti.absolutelyContinuousOnInterval_add_smul (-Real.pi / 2) Real.pi 0 1
    have hcirc : AbsolutelyContinuousOnInterval (circleMap d.center d.radius) (-Real.pi / 2)
        (Real.pi / 2) :=
      TauCeti.absolutelyContinuousOnInterval_circleMap d.center d.radius (-Real.pi / 2)
        (Real.pi / 2)
    refine hcirc.comp_monotoneOn hθ
      (fun s _ t _ hst ↦ by nlinarith [Real.pi_pos]) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  inj := by
    intro t₁ ht₁ t₂ ht₂ h
    have him := congrArg Complex.im h
    simp only [circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
    have hsin : Real.sin (-Real.pi / 2 + Real.pi * t₁) = Real.sin (-Real.pi / 2 + Real.pi * t₂) :=
      mul_left_cancel₀ d.radius_pos.ne' (add_left_cancel him)
    have h1 : -Real.pi / 2 + Real.pi * t₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [ht₁.1, Real.pi_pos], by nlinarith [ht₁.2, Real.pi_pos]⟩
    have h2 : -Real.pi / 2 + Real.pi * t₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [ht₂.1, Real.pi_pos], by nlinarith [ht₂.2, Real.pi_pos]⟩
    have harg := Real.strictMonoOn_sin.injOn h1 h2 hsin
    nlinarith [Real.pi_pos]

/-- Left semicircle of `d`, traversing `circleMap d.center d.radius` from `+π/2` to `+3π/2`
(strictly decreasing imaginary part). -/
noncomputable def leftSemicircle (d : ClosedDisk) : PlanarCurve where
  gamma t := circleMap d.center d.radius (Real.pi / 2 + Real.pi * t)
  ac := by
    have hθ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.pi / 2 + Real.pi * t) 0 1 := by
      have heq : (fun t : ℝ ↦ Real.pi / 2 + Real.pi * t) =
          fun t ↦ Real.pi / 2 + t • Real.pi := by ext t; simp [mul_comm]
      rw [heq]
      exact TauCeti.absolutelyContinuousOnInterval_add_smul (Real.pi / 2) Real.pi 0 1
    have hcirc : AbsolutelyContinuousOnInterval (circleMap d.center d.radius) (Real.pi / 2)
        (3 * Real.pi / 2) :=
      TauCeti.absolutelyContinuousOnInterval_circleMap d.center d.radius (Real.pi / 2)
        (3 * Real.pi / 2)
    refine hcirc.comp_monotoneOn hθ
      (fun s _ t _ hst ↦ by nlinarith [Real.pi_pos]) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  inj := by
    intro t₁ ht₁ t₂ ht₂ h
    have him := congrArg Complex.im h
    simp only [circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
    have hsin : Real.sin (Real.pi / 2 + Real.pi * t₁) = Real.sin (Real.pi / 2 + Real.pi * t₂) :=
      mul_left_cancel₀ d.radius_pos.ne' (add_left_cancel him)
    rw [add_comm (Real.pi / 2), Real.sin_add_pi_div_two,
      add_comm (Real.pi / 2), Real.sin_add_pi_div_two] at hsin
    have h1 : Real.pi * t₁ ∈ Set.Icc 0 Real.pi :=
      ⟨by nlinarith [ht₁.1, Real.pi_pos], by nlinarith [ht₁.2, Real.pi_pos]⟩
    have h2 : Real.pi * t₂ ∈ Set.Icc 0 Real.pi :=
      ⟨by nlinarith [ht₂.1, Real.pi_pos], by nlinarith [ht₂.2, Real.pi_pos]⟩
    have harg := Real.strictAntiOn_cos.injOn h1 h2 hsin
    nlinarith [Real.pi_pos]

theorem rightSemicircle_im_strictMonoOn (d : ClosedDisk) :
    StrictMonoOn (fun t ↦ (d.rightSemicircle.gamma t).im) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  simp only [rightSemicircle, circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have h1 : -Real.pi / 2 + Real.pi * t₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [ht₁.1, Real.pi_pos], by nlinarith [ht₁.2, Real.pi_pos]⟩
  have h2 : -Real.pi / 2 + Real.pi * t₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [ht₂.1, Real.pi_pos], by nlinarith [ht₂.2, Real.pi_pos]⟩
  have hs := Real.strictMonoOn_sin h1 h2 (by nlinarith [Real.pi_pos])
  nlinarith [d.radius_pos]

theorem leftSemicircle_im_strictAntiOn (d : ClosedDisk) :
    StrictAntiOn (fun t ↦ (d.leftSemicircle.gamma t).im) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  simp only [leftSemicircle, circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  rw [add_comm (Real.pi / 2), Real.sin_add_pi_div_two,
    add_comm (Real.pi / 2), Real.sin_add_pi_div_two]
  have h1 : Real.pi * t₁ ∈ Set.Icc 0 Real.pi :=
    ⟨by nlinarith [ht₁.1, Real.pi_pos], by nlinarith [ht₁.2, Real.pi_pos]⟩
  have h2 : Real.pi * t₂ ∈ Set.Icc 0 Real.pi :=
    ⟨by nlinarith [ht₂.1, Real.pi_pos], by nlinarith [ht₂.2, Real.pi_pos]⟩
  have hc := Real.strictAntiOn_cos h1 h2 (by nlinarith [Real.pi_pos])
  nlinarith [d.radius_pos]

theorem rightSemicircle_subset_sphere (d : ClosedDisk) :
    d.rightSemicircle.toSet ⊆ Metric.sphere d.center d.radius := by
  rw [PlanarCurve.toSet_eq]
  rintro z ⟨t, -, rfl⟩
  rw [Metric.mem_sphere, Complex.dist_eq]
  simp only [rightSemicircle, circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg d.radius_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem leftSemicircle_subset_sphere (d : ClosedDisk) :
    d.leftSemicircle.toSet ⊆ Metric.sphere d.center d.radius := by
  rw [PlanarCurve.toSet_eq]
  rintro z ⟨t, -, rfl⟩
  rw [Metric.mem_sphere, Complex.dist_eq]
  simp only [leftSemicircle, circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg d.radius_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem rightSemicircle_union_leftSemicircle (d : ClosedDisk) :
    d.rightSemicircle.toSet ∪ d.leftSemicircle.toSet = Metric.sphere d.center d.radius := by
  apply Set.Subset.antisymm (Set.union_subset d.rightSemicircle_subset_sphere
    d.leftSemicircle_subset_sphere)
  intro z hz
  rw [Metric.mem_sphere, Complex.dist_eq] at hz
  set θ := Complex.arg (z - d.center)
  have hθ1 := Complex.neg_pi_lt_arg (z - d.center)
  have hθ2 := Complex.arg_le_pi (z - d.center)
  have hcirc : circleMap d.center d.radius θ = z := by
    simp only [circleMap, ← hz, θ, Complex.norm_mul_exp_arg_mul_I]; ring
  rw [PlanarCurve.toSet_eq, PlanarCurve.toSet_eq]
  by_cases hright : -Real.pi / 2 ≤ θ ∧ θ ≤ Real.pi / 2
  · left
    refine ⟨(θ + Real.pi / 2) / Real.pi,
      ⟨div_nonneg (by linarith) Real.pi_pos.le, (div_le_one Real.pi_pos).mpr (by linarith)⟩, ?_⟩
    simp only [rightSemicircle]
    have heq : -Real.pi / 2 + Real.pi * ((θ + Real.pi / 2) / Real.pi) = θ := by
      field_simp [Real.pi_ne_zero]; ring
    rw [heq, hcirc]
  · right
    by_cases hpos : Real.pi / 2 ≤ θ
    · refine ⟨(θ - Real.pi / 2) / Real.pi,
        ⟨div_nonneg (by linarith) Real.pi_pos.le, (div_le_one Real.pi_pos).mpr (by linarith)⟩, ?_⟩
      simp only [leftSemicircle]
      have heq : Real.pi / 2 + Real.pi * ((θ - Real.pi / 2) / Real.pi) = θ := by
        field_simp [Real.pi_ne_zero]; ring
      rw [heq, hcirc]
    · have hlt : θ < -Real.pi / 2 := by
        by_contra h; push Not at h; exact hright ⟨h, le_of_not_ge hpos⟩
      refine ⟨(θ + 3 * Real.pi / 2) / Real.pi,
        ⟨div_nonneg (by linarith) Real.pi_pos.le, (div_le_one Real.pi_pos).mpr (by linarith)⟩, ?_⟩
      simp only [leftSemicircle, circleMap]
      have heq : Real.pi / 2 + Real.pi * ((θ + 3 * Real.pi / 2) / Real.pi) = θ + 2 * Real.pi := by
        field_simp [Real.pi_ne_zero]; ring
      rw [heq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
      simpa [circleMap] using hcirc

theorem rightSemicircle_inter_leftSemicircle (d : ClosedDisk) :
    d.rightSemicircle.toSet ∩ d.leftSemicircle.toSet ⊆
      {d.rightSemicircle.gamma 0, d.rightSemicircle.gamma 1} := by
  rw [PlanarCurve.toSet_eq, PlanarCurve.toSet_eq]
  rintro z ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, h2⟩⟩
  have hre := congrArg Complex.re h2
  simp only [rightSemicircle, leftSemicircle, circleMap, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    zero_mul, sub_zero] at hre
  have hcos : Real.cos (Real.pi / 2 + Real.pi * t₂) = Real.cos (-Real.pi / 2 + Real.pi * t₁) :=
    mul_left_cancel₀ d.radius_pos.ne' (add_left_cancel hre)
  have hcos1 : Real.cos (-Real.pi / 2 + Real.pi * t₁) = Real.sin (Real.pi * t₁) := by
    rw [show -Real.pi / 2 + Real.pi * t₁ = Real.pi * t₁ - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  have hcos2 : Real.cos (Real.pi / 2 + Real.pi * t₂) = -Real.sin (Real.pi * t₂) := by
    rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
  have hsin1_nn : 0 ≤ Real.sin (Real.pi * t₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht₁.1, Real.pi_pos])
      (by nlinarith [ht₁.2, Real.pi_pos])
  have hsin2_nn : 0 ≤ Real.sin (Real.pi * t₂) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht₂.1, Real.pi_pos])
      (by nlinarith [ht₂.2, Real.pi_pos])
  have hsin1_zero : Real.sin (Real.pi * t₁) = 0 := by linarith
  by_cases h0 : t₁ = 0
  · exact Or.inl (by rw [h0])
  · by_cases h1 : t₁ = 1
    · exact Or.inr (Set.mem_singleton_iff.mpr (by rw [h1]))
    · exfalso
      have hpos : 0 < Real.sin (Real.pi * t₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [lt_of_le_of_ne ht₁.1 (Ne.symm h0), Real.pi_pos])
          (by nlinarith [lt_of_le_of_ne ht₁.2 h1, Real.pi_pos])
      linarith

theorem rightSemicircle_gamma_zero (d : ClosedDisk) :
    d.rightSemicircle.gamma 0 = d.leftSemicircle.gamma 1 := by
  simp only [rightSemicircle, leftSemicircle, circleMap, mul_zero, add_zero, mul_one]
  rw [show Real.pi / 2 + Real.pi = -(Real.pi / 2) + 2 * Real.pi by ring,
    Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one, neg_div]

theorem rightSemicircle_gamma_one (d : ClosedDisk) :
    d.rightSemicircle.gamma 1 = d.leftSemicircle.gamma 0 := by
  simp only [rightSemicircle, leftSemicircle, circleMap, mul_one, mul_zero, add_zero]
  congr 3; ring

end ClosedDisk

/-- Indexed semicircle family: `(d, true)` is `d.rightSemicircle`, `(d, false)` is
`d.leftSemicircle`. -/
noncomputable def diskSemi (p : ClosedDisk × Bool) : PlanarCurve :=
  if p.2 then p.1.rightSemicircle else p.1.leftSemicircle

theorem diskSemi_true (d : ClosedDisk) : diskSemi (d, true) = d.rightSemicircle := by
  rfl

theorem diskSemi_false (d : ClosedDisk) : diskSemi (d, false) = d.leftSemicircle := by
  rfl

theorem diskSemi_toSet_subset_sphere (p : ClosedDisk × Bool) :
    (diskSemi p).toSet ⊆ Metric.sphere p.1.center p.1.radius := by
  cases hb : p.2
  · simpa [diskSemi, hb] using p.1.leftSemicircle_subset_sphere
  · simpa [diskSemi, hb] using p.1.rightSemicircle_subset_sphere

theorem diskSemi_toSet_subset_disk (p : ClosedDisk × Bool) :
    (diskSemi p).toSet ⊆ p.1.toSet := by
  rw [ClosedDisk.toSet_eq]
  exact (diskSemi_toSet_subset_sphere p).trans Metric.sphere_subset_closedBall

/-- Semicircles of any finite disk family with distinct centers form a `2`-intersecting curve
family (`PairwiseInterBound 2`). -/
theorem diskSemi_pairwiseInterBound (S : Finset ClosedDisk)
    (hinj : Set.InjOn ClosedDisk.center (S : Set ClosedDisk)) :
    PairwiseInterBound 2 (S ×ˢ (Finset.univ : Finset Bool)) diskSemi := by
  rw [pairwiseInterBound_iff]
  intro p₁ hp₁ p₂ hp₂ hne
  have hd₁ : p₁.1 ∈ S := (Finset.mem_product.mp hp₁).1
  have hd₂ : p₂.1 ∈ S := (Finset.mem_product.mp hp₂).1
  by_cases hdeq : p₁.1 = p₂.1
  · have hbne : p₁.2 ≠ p₂.2 := fun hb ↦ hne (Prod.ext hdeq hb)
    have hsub : (diskSemi p₁).toSet ∩ (diskSemi p₂).toSet ⊆
        {p₁.1.rightSemicircle.gamma 0, p₁.1.rightSemicircle.gamma 1} := by
      cases hb1 : p₁.2 <;> cases hb2 : p₂.2
      · exact absurd (hb1.trans hb2.symm) hbne
      · rw [Set.inter_comm]; simpa [diskSemi, hb1, hb2, hdeq] using
          p₂.1.rightSemicircle_inter_leftSemicircle
      · simpa [diskSemi, hb1, hb2, hdeq] using p₂.1.rightSemicircle_inter_leftSemicircle
      · exact absurd (hb1.trans hb2.symm) hbne
    have hfin : ({p₁.1.rightSemicircle.gamma 0, p₁.1.rightSemicircle.gamma 1} : Set ℂ).Finite :=
      (Set.finite_singleton _).insert _
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans
      ((Set.ncard_insert_le _ _).trans (by simp))⟩
  · have hcne : p₁.1.center ≠ p₂.1.center := fun hc ↦ hdeq (hinj hd₁ hd₂ hc)
    obtain ⟨hfin, hcard⟩ := sphere_inter_sphere_ncard_le_two_general (r₁ := p₁.1.radius)
      (r₂ := p₂.1.radius) hcne
    have hsub : (diskSemi p₁).toSet ∩ (diskSemi p₂).toSet ⊆
        Metric.sphere p₁.1.center p₁.1.radius ∩ Metric.sphere p₂.1.center p₂.1.radius :=
      Set.inter_subset_inter (diskSemi_toSet_subset_sphere p₁) (diskSemi_toSet_subset_sphere p₂)
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

/-- Every directed `CurveSubarc` on `diskSemi` has `|arcIntWind| ≤ 1`. -/
theorem abs_arcIntWind_diskSemi_subarc_le_one (ch : CurveSubarc (ClosedDisk × Bool)) {z : ℂ}
    (hz : z ∉ (ch.toPlanarCurve diskSemi).toSet) :
    |arcIntWind (ch.toPlanarCurve diskSemi).gamma 0 1 z| ≤ 1 := by
  set c := diskSemi ch.idx
  have hz_sub : z ∉ c.gamma '' Set.Icc ch.a ch.b := by
    rw [← c.subarc_toSet ch.ha ch.hab ch.hb]
    rw [CurveSubarc.toPlanarCurve_eq] at hz
    cases hdir : ch.dir
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte, PlanarCurve.reverse_toSet] at hz
      exact hz
    · simp only [hdir, ↓reduceIte] at hz
      exact hz
  have habs_sub : |arcIntWind (c.subarc ch.ha ch.hab ch.hb).gamma 0 1 z| ≤ 1 := by
    rw [arcIntWind_subarc c ch.ha ch.hab ch.hb hz_sub]
    have hsub_icc : Set.Icc ch.a ch.b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ch.ha ch.hb
    have hsub_uicc : uIcc ch.a ch.b ⊆ uIcc (0 : ℝ) 1 := by
      rwa [Set.uIcc_of_le ch.hab.le, Set.uIcc_of_le (zero_le_one' ℝ)]
    cases hb : ch.idx.2
    · have hanti0 : StrictAntiOn (fun t ↦ (c.gamma t).im) (Set.Icc 0 1) := by
        simpa [c, diskSemi, hb] using ch.idx.1.leftSemicircle_im_strictAntiOn
      exact abs_arcIntWind_le_one_of_im_strictAntiOn ch.hab.le (c.ac.mono hsub_uicc) hz_sub
        (hanti0.mono hsub_icc)
    · have hmono0 : StrictMonoOn (fun t ↦ (c.gamma t).im) (Set.Icc 0 1) := by
        simpa [c, diskSemi, hb] using ch.idx.1.rightSemicircle_im_strictMonoOn
      exact abs_arcIntWind_le_one_of_im_strictMonoOn ch.hab.le (c.ac.mono hsub_uicc) hz_sub
        (hmono0.mono hsub_icc)
  rw [CurveSubarc.toPlanarCurve_eq]
  cases hdir : ch.dir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hz' : z ∉ (c.subarc ch.ha ch.hab ch.hb).toSet := by
      rwa [PlanarCurve.subarc_toSet]
    rw [arcIntWind_reverse _ hz', abs_neg]
    exact habs_sub
  · simpa only [↓reduceIte] using habs_sub

end Semicircles

/-! ### Disjoint radial spokes, planar graph counting, and punctured connectedness -/

section RadialSpokes

/-- Core Euclidean geometry lemma: if `a, b : ℂ` satisfy `‖a + b‖ = ‖a‖ + ‖b‖`, then
`‖b‖ • a = ‖a‖ • b`. -/
private theorem norm_smul_eq_of_norm_add_eq {a b : ℂ} (h : ‖a + b‖ = ‖a‖ + ‖b‖) :
    ‖b‖ • a = ‖a‖ • b := by
  have hsq : Complex.normSq (a + b) = (‖a‖ + ‖b‖) ^ 2 := by rw [← Complex.sq_norm, h]
  have ha : Complex.normSq a = ‖a‖ ^ 2 := (Complex.sq_norm a).symm
  have hb : Complex.normSq b = ‖b‖ ^ 2 := (Complex.sq_norm b).symm
  rw [Complex.normSq_apply] at hsq ha hb
  simp only [Complex.add_re, Complex.add_im] at hsq
  have hdot : a.re * b.re + a.im * b.im = ‖a‖ * ‖b‖ := by linarith
  have hsum_sq : (‖b‖ * a.re - ‖a‖ * b.re) ^ 2 + (‖b‖ * a.im - ‖a‖ * b.im) ^ 2 = 0 := by
    nlinarith [ha, hb, hdot]
  have hre0 : ‖b‖ * a.re - ‖a‖ * b.re = 0 := by nlinarith [sq_nonneg (‖b‖ * a.im - ‖a‖ * b.im)]
  have him0 : ‖b‖ * a.im - ‖a‖ * b.im = 0 := by nlinarith [sq_nonneg (‖b‖ * a.re - ‖a‖ * b.re)]
  apply Complex.ext <;> simp [Complex.real_smul] <;> linarith

/-- **Radial-spoke disjointness**: for two distinct non-redundant disks `d₁, d₂` and boundary
points `v ∈ sphere d₁`, `w ∈ sphere d₂` outside both open disks, the half-open radial segments
`[c₁, v)` and `[c₂, w)` are disjoint. -/
theorem radial_spokes_disjoint {d₁ d₂ : ClosedDisk}
    (hnr1 : ¬ d₁.toSet ⊆ d₂.toSet) (hnr2 : ¬ d₂.toSet ⊆ d₁.toSet)
    {v w : ℂ} (hv1 : v ∈ Metric.sphere d₁.center d₁.radius)
    (hw2 : w ∈ Metric.sphere d₂.center d₂.radius)
    (hv2 : v ∉ Metric.ball d₂.center d₂.radius)
    (hw1 : w ∉ Metric.ball d₁.center d₁.radius) :
    Disjoint (segment ℝ d₁.center v \ {v}) (segment ℝ d₂.center w \ {w}) := by
  rw [Set.disjoint_left]
  intro p ⟨hp1, hpv⟩ ⟨hp2, hpw⟩
  rw [Metric.mem_sphere, Complex.dist_eq] at hv1 hw2
  rw [Metric.mem_ball, Complex.dist_eq, not_lt] at hv2 hw1
  rw [segment_eq_image] at hp1 hp2
  obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ := hp1
  obtain ⟨u, ⟨hu0, hu1⟩, hpu⟩ := hp2
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h ↦ hpv (by rw [← hpt, h]; simp)
  have hu_lt : u < 1 := lt_of_le_of_ne hu1 fun h ↦ hpw (by rw [← hpu, h]; simp)
  have hpc1 : p - d₁.center = t • (v - d₁.center) := by
    rw [← hpt]; dsimp only; simp only [Complex.real_smul]; push_cast; ring
  have hvp : v - p = (1 - t) • (v - d₁.center) := by
    rw [← hpt]; dsimp only; simp only [Complex.real_smul]; push_cast; ring
  have hpc2 : p - d₂.center = u • (w - d₂.center) := by
    rw [← hpu]; dsimp only; simp only [Complex.real_smul]; push_cast; ring
  have hwp : w - p = (1 - u) • (w - d₂.center) := by
    rw [← hpu]; dsimp only; simp only [Complex.real_smul]; push_cast; ring
  have hn_pc1 : ‖p - d₁.center‖ = t * d₁.radius := by
    rw [hpc1, norm_smul, Real.norm_of_nonneg ht0, hv1]
  have hn_vp : ‖v - p‖ = (1 - t) * d₁.radius := by
    rw [hvp, norm_smul, Real.norm_of_nonneg (by linarith), hv1]
  have hn_pc2 : ‖p - d₂.center‖ = u * d₂.radius := by
    rw [hpc2, norm_smul, Real.norm_of_nonneg hu0, hw2]
  have hn_wp : ‖w - p‖ = (1 - u) * d₂.radius := by
    rw [hwp, norm_smul, Real.norm_of_nonneg (by linarith), hw2]
  have hnr1' : d₂.radius < ‖d₁.center - d₂.center‖ + d₁.radius :=
    lt_of_not_ge fun h ↦ hnr1 (ClosedDisk.subset_of_dist_add_radius_le h)
  have hnr2' : d₁.radius < ‖d₂.center - d₁.center‖ + d₂.radius :=
    lt_of_not_ge fun h ↦ hnr2 (ClosedDisk.subset_of_dist_add_radius_le h)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hp_eq : p = d₁.center := by rw [← hpt]; simp
    rw [hp_eq] at hn_pc2 hn_wp
    have : ‖d₁.center - d₂.center‖ + d₁.radius ≤ d₂.radius := by
      have : d₁.radius ≤ ‖w - d₁.center‖ := hw1
      nlinarith [d₂.radius_pos]
    linarith
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · have hp_eq : p = d₂.center := by rw [← hpu]; simp
    rw [hp_eq] at hn_pc1 hn_vp
    have : ‖d₂.center - d₁.center‖ + d₂.radius ≤ d₁.radius := by
      have : d₂.radius ≤ ‖v - d₂.center‖ := hv2
      nlinarith [d₁.radius_pos]
    linarith
  have htri1 : d₁.radius ≤ ‖w - p‖ + ‖p - d₁.center‖ :=
    hw1.trans (by simpa only [sub_add_sub_cancel] using norm_add_le (w - p) (p - d₁.center))
  have htri2 : d₂.radius ≤ ‖v - p‖ + ‖p - d₂.center‖ :=
    hv2.trans (by simpa only [sub_add_sub_cancel] using norm_add_le (v - p) (p - d₂.center))
  have hsum_r : (‖p - d₁.center‖ + ‖v - p‖) + (‖p - d₂.center‖ + ‖w - p‖) =
      d₁.radius + d₂.radius := by nlinarith
  have heq1 : ‖(w - p) + (p - d₁.center)‖ = ‖w - p‖ + ‖p - d₁.center‖ := by
    have hle := norm_add_le (w - p) (p - d₁.center)
    have hge : d₁.radius ≤ ‖(w - p) + (p - d₁.center)‖ := by
      simpa only [sub_add_sub_cancel] using hw1
    linarith
  have heq2 : ‖(v - p) + (p - d₂.center)‖ = ‖v - p‖ + ‖p - d₂.center‖ := by
    have hle := norm_add_le (v - p) (p - d₂.center)
    have hge : d₂.radius ≤ ‖(v - p) + (p - d₂.center)‖ := by
      simpa only [sub_add_sub_cancel] using hv2
    linarith
  have hcol1 := norm_smul_eq_of_norm_add_eq heq1
  -- `‖p - d₁.center‖ • (w - p) = ‖w - p‖ • (p - d₁.center)` implies `p - d₁.center` and
  -- `p - d₂.center` are positive scalar multiples.
  have hcol : ‖p - d₂.center‖ • (p - d₁.center) = ‖p - d₁.center‖ • (p - d₂.center) := by
    have hrel : u • (w - p) = (1 - u) • (p - d₂.center) := by
      rw [hwp, hpc2, smul_smul, smul_smul, mul_comm]
    have h1 : (1 - u) * d₂.radius * u > 0 := by
      have : 0 < 1 - u := by linarith
      have := d₂.radius_pos; positivity
    have hscaled : ((1 - u) * ‖p - d₂.center‖) • (p - d₁.center) =
        ((1 - u) * ‖p - d₁.center‖) • (p - d₂.center) := by
      calc ((1 - u) * ‖p - d₂.center‖) • (p - d₁.center)
          = u • (‖w - p‖ • (p - d₁.center)) := by
              rw [smul_smul, hn_pc2, hn_wp]; congr 1; ring
        _ = u • (‖p - d₁.center‖ • (w - p)) := by rw [hcol1]
        _ = ‖p - d₁.center‖ • (u • (w - p)) := by rw [smul_comm]
        _ = ‖p - d₁.center‖ • ((1 - u) • (p - d₂.center)) := by rw [hrel]
        _ = ((1 - u) * ‖p - d₁.center‖) • (p - d₂.center) := by rw [smul_smul, mul_comm]
    have h1mu : (1 - u : ℝ) ≠ 0 := by linarith
    exact smul_right_injective ℂ h1mu (by simpa only [mul_smul] using hscaled)
  rcases le_total ‖p - d₁.center‖ ‖p - d₂.center‖ with hle | hle
  · have h2pos : 0 < ‖p - d₂.center‖ := by rw [hn_pc2]; exact mul_pos hu_pos d₂.radius_pos
    have hdiff : d₁.center - d₂.center =
        ((‖p - d₂.center‖ - ‖p - d₁.center‖) / ‖p - d₂.center‖) • (p - d₂.center) := by
      have h1 : ‖p - d₂.center‖ • (d₁.center - d₂.center) =
          (‖p - d₂.center‖ - ‖p - d₁.center‖) • (p - d₂.center) := by
        calc ‖p - d₂.center‖ • (d₁.center - d₂.center)
            = ‖p - d₂.center‖ • (p - d₂.center) - ‖p - d₂.center‖ • (p - d₁.center) := by
                rw [← smul_sub]; congr 1; ring
          _ = ‖p - d₂.center‖ • (p - d₂.center) - ‖p - d₁.center‖ • (p - d₂.center) := by rw [hcol]
          _ = (‖p - d₂.center‖ - ‖p - d₁.center‖) • (p - d₂.center) := (sub_smul _ _ _).symm
      calc d₁.center - d₂.center
          = ‖p - d₂.center‖⁻¹ • (‖p - d₂.center‖ • (d₁.center - d₂.center)) := by
              rw [inv_smul_smul₀ h2pos.ne']
        _ = ‖p - d₂.center‖⁻¹ • ((‖p - d₂.center‖ - ‖p - d₁.center‖) • (p - d₂.center)) := by
              rw [h1]
        _ = ((‖p - d₂.center‖ - ‖p - d₁.center‖) / ‖p - d₂.center‖) • (p - d₂.center) := by
              rw [smul_smul, div_eq_inv_mul]
    have hnd : ‖d₁.center - d₂.center‖ = ‖p - d₂.center‖ - ‖p - d₁.center‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h2pos.le),
        div_mul_cancel₀ _ h2pos.ne']
    linarith
  · have h1pos : 0 < ‖p - d₁.center‖ := by rw [hn_pc1]; exact mul_pos ht_pos d₁.radius_pos
    have hdiff : d₂.center - d₁.center =
        ((‖p - d₁.center‖ - ‖p - d₂.center‖) / ‖p - d₁.center‖) • (p - d₁.center) := by
      have h1 : ‖p - d₁.center‖ • (d₂.center - d₁.center) =
          (‖p - d₁.center‖ - ‖p - d₂.center‖) • (p - d₁.center) := by
        calc ‖p - d₁.center‖ • (d₂.center - d₁.center)
            = ‖p - d₁.center‖ • (p - d₁.center) - ‖p - d₁.center‖ • (p - d₂.center) := by
                rw [← smul_sub]; congr 1; ring
          _ = ‖p - d₁.center‖ • (p - d₁.center) - ‖p - d₂.center‖ • (p - d₁.center) := by
                rw [← hcol]
          _ = (‖p - d₁.center‖ - ‖p - d₂.center‖) • (p - d₁.center) := (sub_smul _ _ _).symm
      calc d₂.center - d₁.center
          = ‖p - d₁.center‖⁻¹ • (‖p - d₁.center‖ • (d₂.center - d₁.center)) := by
              rw [inv_smul_smul₀ h1pos.ne']
        _ = ‖p - d₁.center‖⁻¹ • ((‖p - d₁.center‖ - ‖p - d₂.center‖) • (p - d₁.center)) := by
              rw [h1]
        _ = ((‖p - d₁.center‖ - ‖p - d₂.center‖) / ‖p - d₁.center‖) • (p - d₁.center) := by
              rw [smul_smul, div_eq_inv_mul]
    have hnd : ‖d₂.center - d₁.center‖ = ‖p - d₁.center‖ - ‖p - d₂.center‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h1pos.le),
        div_mul_cancel₀ _ h1pos.ne']
    linarith

/-- Two radial segments from the same center `c` to distinct points `v₁ ≠ v₂` on `sphere c r`
(`r > 0`) meet only at `c`. -/
theorem same_center_spokes_disjoint {c v₁ v₂ : ℂ} {r : ℝ} (hr : 0 < r)
    (h1 : v₁ ∈ Metric.sphere c r) (h2 : v₂ ∈ Metric.sphere c r) (hne : v₁ ≠ v₂) :
    Disjoint (segment ℝ c v₁ \ {c}) (segment ℝ c v₂ \ {c}) := by
  rw [Metric.mem_sphere, Complex.dist_eq] at h1 h2
  rw [Set.disjoint_left]
  intro p ⟨hp1, hpc⟩ ⟨hp2, _⟩
  rw [segment_eq_image] at hp1 hp2
  obtain ⟨t₁, ⟨ht₁0, _⟩, rfl⟩ := hp1
  obtain ⟨t₂, ⟨ht₂0, _⟩, hp_eq⟩ := hp2
  have hd1 : (1 - t₁) • c + t₁ • v₁ - c = t₁ • (v₁ - c) := by
    simp only [Complex.real_smul]; push_cast; ring
  have hd2 : (1 - t₂) • c + t₂ • v₂ - c = t₂ • (v₂ - c) := by
    simp only [Complex.real_smul]; push_cast; ring
  dsimp only at hp_eq
  have hveq : t₁ • (v₁ - c) = t₂ • (v₂ - c) := by rw [← hd1, ← hd2, hp_eq]
  have hnorm : t₁ * r = t₂ * r := by
    have := congrArg norm hveq
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg ht₁0, Real.norm_of_nonneg ht₂0, h1, h2] at this
  have hteq : t₁ = t₂ := mul_right_cancel₀ hr.ne' hnorm
  have ht1_pos : t₁ ≠ 0 := fun h0 ↦ hpc (by simp [h0])
  rw [← hteq] at hveq
  have hvsub : v₁ - c = v₂ - c := smul_right_injective ℂ ht1_pos hveq
  exact hne (sub_left_inj.mp hvsub)

/-- Two-segment V-curve from `c₁` to `v` to `c₂` as a `PlanarCurve`. -/
noncomputable def vCurve (c₁ v c₂ : ℂ) (h1 : c₁ ≠ v) (h2 : c₂ ≠ v)
    (hdisj : Disjoint (segment ℝ c₁ v \ {v}) (segment ℝ c₂ v \ {v})) : PlanarCurve where
  gamma t := if t ≤ 1 / 2 then AffineMap.lineMap c₁ v (2 * t)
             else AffineMap.lineMap v c₂ (2 * t - 1)
  ac := by
    have hL_ac : AbsolutelyContinuousOnInterval
        (fun t : ℝ ↦ AffineMap.lineMap c₁ v (2 * t)) 0 (1 / 2) := by
      have heq : (fun t : ℝ ↦ AffineMap.lineMap c₁ v (2 * t)) =
          fun t ↦ c₁ + t • (2 * (v - c₁)) := by
        ext t; rw [AffineMap.lineMap_apply_module]; simp only [Complex.real_smul]; push_cast; ring
      rw [heq]
      exact TauCeti.absolutelyContinuousOnInterval_add_smul c₁ (2 * (v - c₁)) 0 (1 / 2)
    have hR_ac : AbsolutelyContinuousOnInterval
        (fun t : ℝ ↦ AffineMap.lineMap v c₂ (2 * t - 1)) (1 / 2) 1 := by
      have heq : (fun t : ℝ ↦ AffineMap.lineMap v c₂ (2 * t - 1)) =
          fun t ↦ (2 * v - c₂) + t • (2 * (c₂ - v)) := by
        ext t; rw [AffineMap.lineMap_apply_module]; simp only [Complex.real_smul]; push_cast; ring
      rw [heq]
      exact TauCeti.absolutelyContinuousOnInterval_add_smul (2 * v - c₂) (2 * (c₂ - v)) (1 / 2) 1
    have hL : AbsolutelyContinuousOnInterval
        (fun t : ℝ ↦ if t ≤ 1 / 2 then AffineMap.lineMap c₁ v (2 * t)
          else AffineMap.lineMap v c₂ (2 * t - 1)) 0 (1 / 2) :=
      hL_ac.congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        rw [ite_eq_left ht.2]
    have hR : AbsolutelyContinuousOnInterval
        (fun t : ℝ ↦ if t ≤ 1 / 2 then AffineMap.lineMap c₁ v (2 * t)
          else AffineMap.lineMap v c₂ (2 * t - 1)) (1 / 2) 1 :=
      hR_ac.congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · norm_num
        · rw [ite_eq_right (not_le.mpr hlt)]
    exact hL.trans hR
  inj := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_cases h1le : t₁ ≤ 1 / 2 <;> by_cases h2le : t₂ ≤ 1 / 2
    · simp only [h1le, h2le, ↓reduceIte] at heq
      have := AffineMap.lineMap_injective ℝ h1 heq; linarith
    · simp only [h1le, h2le, ↓reduceIte] at heq
      push Not at h2le
      have hm2 : AffineMap.lineMap v c₂ (2 * t₂ - 1) ∈ segment ℝ c₂ v \ {v} := by
        refine ⟨?_, fun hv ↦ ?_⟩
        · rw [segment_symm, segment_eq_image_lineMap]
          exact ⟨2 * t₂ - 1, ⟨by linarith, by linarith [ht₂.2]⟩, rfl⟩
        · simp only [Set.mem_singleton_iff, AffineMap.lineMap_eq_left_iff] at hv
          rcases hv with h | h
          · exact h2 h.symm
          · linarith
      rcases eq_or_lt_of_le h1le with rfl | h1lt
      · exfalso
        have hv1 : AffineMap.lineMap c₁ v (2 * (1 / 2 : ℝ)) = v := by norm_num
        rw [hv1] at heq
        exact hm2.2 heq.symm
      · exfalso
        have hm1 : AffineMap.lineMap c₁ v (2 * t₁) ∈ segment ℝ c₁ v \ {v} := by
          refine ⟨?_, fun hv ↦ ?_⟩
          · rw [segment_eq_image_lineMap]
            exact ⟨2 * t₁, ⟨by linarith [ht₁.1], by linarith⟩, rfl⟩
          · simp only [Set.mem_singleton_iff, AffineMap.lineMap_eq_right_iff] at hv
            rcases hv with h | h
            · exact h1 h
            · linarith
        exact Set.disjoint_left.mp hdisj hm1 (heq ▸ hm2)
    · simp only [h1le, h2le, ↓reduceIte] at heq
      push Not at h1le
      have hm1 : AffineMap.lineMap v c₂ (2 * t₁ - 1) ∈ segment ℝ c₂ v \ {v} := by
        refine ⟨?_, fun hv ↦ ?_⟩
        · rw [segment_symm, segment_eq_image_lineMap]
          exact ⟨2 * t₁ - 1, ⟨by linarith, by linarith [ht₁.2]⟩, rfl⟩
        · simp only [Set.mem_singleton_iff, AffineMap.lineMap_eq_left_iff] at hv
          rcases hv with h | h
          · exact h2 h.symm
          · linarith
      rcases eq_or_lt_of_le h2le with rfl | h2lt
      · exfalso
        have hv1 : AffineMap.lineMap c₁ v (2 * (1 / 2 : ℝ)) = v := by norm_num
        rw [hv1] at heq
        exact hm1.2 heq
      · exfalso
        have hm2 : AffineMap.lineMap c₁ v (2 * t₂) ∈ segment ℝ c₁ v \ {v} := by
          refine ⟨?_, fun hv ↦ ?_⟩
          · rw [segment_eq_image_lineMap]
            exact ⟨2 * t₂, ⟨by linarith [ht₂.1], by linarith⟩, rfl⟩
          · simp only [Set.mem_singleton_iff, AffineMap.lineMap_eq_right_iff] at hv
            rcases hv with h | h
            · exact h1 h
            · linarith
        exact Set.disjoint_left.mp hdisj hm2 (heq.symm ▸ hm1)
    · simp only [h1le, h2le, ↓reduceIte] at heq
      have := AffineMap.lineMap_injective ℝ h2.symm heq; linarith

theorem vCurve_gamma_zero (c₁ v c₂ : ℂ) (h1 : c₁ ≠ v) (h2 : c₂ ≠ v)
    (hdisj : Disjoint (segment ℝ c₁ v \ {v}) (segment ℝ c₂ v \ {v})) :
    (vCurve c₁ v c₂ h1 h2 hdisj).gamma 0 = c₁ := by
  simp only [vCurve]; norm_num

theorem vCurve_gamma_one (c₁ v c₂ : ℂ) (h1 : c₁ ≠ v) (h2 : c₂ ≠ v)
    (hdisj : Disjoint (segment ℝ c₁ v \ {v}) (segment ℝ c₂ v \ {v})) :
    (vCurve c₁ v c₂ h1 h2 hdisj).gamma 1 = c₂ := by
  simp only [vCurve]; norm_num

theorem vCurve_toSet_subset (c₁ v c₂ : ℂ) (h1 : c₁ ≠ v) (h2 : c₂ ≠ v)
    (hdisj : Disjoint (segment ℝ c₁ v \ {v}) (segment ℝ c₂ v \ {v})) :
    (vCurve c₁ v c₂ h1 h2 hdisj).toSet ⊆ segment ℝ c₁ v ∪ segment ℝ c₂ v := by
  rw [PlanarCurve.toSet_eq]
  rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
  dsimp only [vCurve]
  split_ifs with hle
  · left; rw [segment_eq_image_lineMap]; exact ⟨2 * t, ⟨by linarith, by linarith⟩, rfl⟩
  · right; rw [segment_symm, segment_eq_image_lineMap]
    exact ⟨2 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩

theorem vCurve_openInterior_subset (c₁ v c₂ : ℂ) (h1 : c₁ ≠ v) (h2 : c₂ ≠ v)
    (hdisj : Disjoint (segment ℝ c₁ v \ {v}) (segment ℝ c₂ v \ {v})) :
    (vCurve c₁ v c₂ h1 h2 hdisj).openInterior ⊆
      (segment ℝ c₁ v \ {c₁}) ∪ (segment ℝ c₂ v \ {c₂}) := by
  intro z hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (PlanarCurve.mem_openInterior_iff _ _).mp hz
  dsimp only [vCurve]
  split_ifs with hle
  · left
    refine ⟨?_, fun hc ↦ ?_⟩
    · rw [segment_eq_image_lineMap]; exact ⟨2 * t, ⟨by linarith, by linarith⟩, rfl⟩
    · simp only [Set.mem_singleton_iff, AffineMap.lineMap_eq_left_iff] at hc
      rcases hc with h | h
      · exact h1 h
      · linarith
  · right
    refine ⟨?_, fun hc ↦ ?_⟩
    · rw [segment_symm, segment_eq_image_lineMap]
      exact ⟨2 * t - 1, ⟨by linarith, by linarith⟩, rfl⟩
    · simp only [Set.mem_singleton_iff, AffineMap.lineMap_eq_right_iff] at hc
      rcases hc with h | h
      · exact h2 h.symm
      · linarith

/-- Removing a single point from an open connected subset of `ℂ` preserves connectedness. -/
private theorem isConnected_sdiff_singleton_of_isOpen {W : Set ℂ} (hopen : IsOpen W)
    (hconn : IsConnected W) (x : ℂ) : IsConnected (W \ {x}) := by
  by_cases hx : x ∈ W
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x hx
    have hball_conn : IsConnected (Metric.ball x r \ {x}) := by
      let φ : ℝ × ℝ → ℂ := fun p ↦ x + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
      have hφ_cont : Continuous φ := by fun_prop
      have hdom : IsConnected (Set.Ioo (0 : ℝ) r ×ˢ (Set.univ : Set ℝ)) :=
        (isConnected_Ioo hr_pos).prod isConnected_univ
      have himg : φ '' (Set.Ioo (0 : ℝ) r ×ˢ (Set.univ : Set ℝ)) = Metric.ball x r \ {x} := by
        ext z
        simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true, Set.mem_sdiff,
          Metric.mem_ball, Complex.dist_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨ρ, θ⟩, ⟨hρ0, hρr⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [φ, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0, hρr]
          · intro h0
            have h1 : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 := by
              simpa [φ] using h0
            have := congrArg norm h1
            simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0] at this
            linarith
        · rintro ⟨hlt, hne⟩
          have hpos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          refine ⟨(‖z - x‖, Complex.arg (z - x)), ⟨hpos, hlt⟩, ?_⟩
          simp only [φ, Complex.norm_mul_exp_arg_mul_I]; ring
      rw [← himg]
      exact hdom.image φ hφ_cont.continuousOn
    have hball_sub : Metric.ball x r \ {x} ⊆ W \ {x} :=
      Set.sdiff_subset_sdiff_left hr_sub
    refine ⟨hball_conn.nonempty.mono hball_sub, ?_⟩
    intro U V hU hV hcov hneU hneV
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hball_cov : Metric.ball x r \ {x} ⊆ U ∪ V := hball_sub.trans hcov
    have hball_or : Metric.ball x r \ {x} ⊆ U ∨ Metric.ball x r \ {x} ⊆ V := by
      by_cases hBU : (Metric.ball x r \ {x} ∩ U).Nonempty
      · by_cases hBV : (Metric.ball x r \ {x} ∩ V).Nonempty
        · exfalso
          obtain ⟨w, hwB, hwUV⟩ := hball_conn.isPreconnected U V hU hV hball_cov hBU hBV
          have : w ∈ (W \ {x}) ∩ (U ∩ V) := ⟨hball_sub hwB, hwUV⟩
          rw [hdisj] at this; exact this
        · left; intro w hw
          rcases hball_cov hw with h | h
          · exact h
          · exact (hBV ⟨w, hw, h⟩).elim
      · right; intro w hw
        rcases hball_cov hw with h | h
        · exact (hBU ⟨w, hw, h⟩).elim
        · exact h
    have hcontrad : ∀ {A B : Set ℂ}, IsOpen A → IsOpen B →
        W \ {x} ⊆ A ∪ B → (W \ {x} ∩ A).Nonempty → (W \ {x} ∩ B).Nonempty →
        (W \ {x}) ∩ (A ∩ B) = ∅ → Metric.ball x r \ {x} ⊆ A → False := by
      intro A B hA hB hAB hneA hneB hAB0 hBA
      have hopen' : IsOpen (A ∪ Metric.ball x r) := hA.union Metric.isOpen_ball
      have hcov' : W ⊆ (A ∪ Metric.ball x r) ∪ B := by
        intro z hz
        by_cases hzx : z = x
        · exact Or.inl (Or.inr (hzx ▸ Metric.mem_ball_self hr_pos))
        · rcases hAB ⟨hz, hzx⟩ with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
      have hneA' : (W ∩ (A ∪ Metric.ball x r)).Nonempty :=
        hneA.imp fun z ⟨hzW, hzA⟩ ↦ ⟨hzW.1, Or.inl hzA⟩
      have hneB' : (W ∩ B).Nonempty := hneB.imp fun z ⟨hzW, hzB⟩ ↦ ⟨hzW.1, hzB⟩
      obtain ⟨w, hwW, hwA', hwB⟩ := hconn.isPreconnected (A ∪ Metric.ball x r) B hopen' hB hcov'
        hneA' hneB'
      by_cases hwx : w = x
      · subst hwx
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hB w hwB
        set δ : ℝ := min (r / 2) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hε_pos)
        let y : ℂ := w + (δ : ℂ)
        have hy_ne : y ≠ w := fun h ↦ by
          have : (δ : ℂ) = 0 := by linear_combination h
          exact hδ_pos.ne' (Complex.ofReal_eq_zero.mp this)
        have hy_r : y ∈ Metric.ball w r := by
          rw [Metric.mem_ball, Complex.dist_eq]
          simp only [y, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
          linarith [min_le_left (r / 2) (ε / 2)]
        have hy_ε : y ∈ Metric.ball w ε := by
          rw [Metric.mem_ball, Complex.dist_eq]
          simp only [y, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
          linarith [min_le_right (r / 2) (ε / 2)]
        have hy_mem : y ∈ (W \ {w}) ∩ (A ∩ B) :=
          ⟨⟨hr_sub hy_r, hy_ne⟩, hBA ⟨hy_r, hy_ne⟩, hε_sub hy_ε⟩
        rw [hAB0] at hy_mem; exact hy_mem
      · have hwA : w ∈ A := hwA'.elim id fun hb ↦ hBA ⟨hb, hwx⟩
        have hw_mem : w ∈ (W \ {x}) ∩ (A ∩ B) := ⟨⟨hwW, hwx⟩, hwA, hwB⟩
        rw [hAB0] at hw_mem; exact hw_mem
    rcases hball_or with h | h
    · exact hcontrad hU hV hcov hneU hneV hdisj h
    · exact hcontrad hV hU (by rwa [Set.union_comm]) hneV hneU
        (by rwa [Set.inter_comm V U]) h
  · rwa [Set.sdiff_singleton_eq_self hx]

/-- Removing any finite set of points from an open connected subset of `ℂ` preserves
connectedness. -/
theorem isConnected_sdiff_finset_of_isOpen {W : Set ℂ} (hopen : IsOpen W)
    (hconn : IsConnected W) (F : Finset ℂ) : IsConnected (W \ (F : Set ℂ)) := by
  induction F using Finset.induction_on with
  | empty => simpa using hconn
  | @insert x s _ ih =>
    have hopen_s : IsOpen (W \ (s : Set ℂ)) := hopen.sdiff s.finite_toSet.isClosed
    have heq : W \ ((insert x s : Finset ℂ) : Set ℂ) = (W \ (s : Set ℂ)) \ {x} := by
      ext z; simp [Finset.coe_insert]; tauto
    rw [heq]
    exact isConnected_sdiff_singleton_of_isOpen hopen_s ih x

end RadialSpokes

end Papers.arxiv_2402_17322
