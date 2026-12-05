/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.DiscreteErrorMeasures
public import Papers.arxiv_2401_12138.GPOpInfFramework

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 5.2.1: Semi-Discrete Parameterized Wave Equation and Cubic-Spline Initial Pulses

Formalization of Section 5.2.1 (lines 995–1294) of Yuwei Geng, Jasdeep Singh, Lili Ju,
Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order
Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`). The concrete `ZMod 4` oscillating trajectory
and error-decomposition witness lives in `Papers.«arxiv-2401.12138».WaveEquationWitness`.

## Main declarations

- **Cubic-spline initial profiles (L1056–1068, L1254–1255)**:
  `Papers.«arxiv-2401.12138».cubicSplineH`, `Papers.«arxiv-2401.12138».cubicSplineHDeriv`,
  `Papers.«arxiv-2401.12138».hasDerivAt_cubicSplineH`,
  `Papers.«arxiv-2401.12138».hasDerivWithinAt_cubicSplineH_nonneg`,
  `Papers.«arxiv-2401.12138».continuousOn_cubicSplineH_nonneg`,
  `Papers.«arxiv-2401.12138».contDiffOn_one_cubicSplineH_nonneg`,
  `Papers.«arxiv-2401.12138».waveSplineArg`, `Papers.«arxiv-2401.12138».waveSplineArg_nonneg`,
  `Papers.«arxiv-2401.12138».waveInitialU`, `Papers.«arxiv-2401.12138».waveInitialU_center`,
  `Papers.«arxiv-2401.12138».waveInitialU_nonneg`,
  `Papers.«arxiv-2401.12138».waveInitialU_le_one`,
  `Papers.«arxiv-2401.12138».waveInitialU_eq_zero_of_le`,
  `Papers.«arxiv-2401.12138».waveParamSpeed`, `Papers.«arxiv-2401.12138».waveInitialUParam`,
  `Papers.«arxiv-2401.12138».waveInitialUParam_center`,
  `Papers.«arxiv-2401.12138».waveInitialUParam_eq_zero_of_dist_ge`.
- **Semi-discrete wave Hamiltonian, gradient, and conservation (L1026–1117)**:
  `Papers.«arxiv-2401.12138».waveMat`, `Papers.«arxiv-2401.12138».waveNegA`,
  `Papers.«arxiv-2401.12138».waveNegA_eq_neg_waveMat`,
  `Papers.«arxiv-2401.12138».neg_waveNegA_eq_waveMat`,
  `Papers.«arxiv-2401.12138».waveMat_isSymm`, `Papers.«arxiv-2401.12138».waveMat_posSemidef`,
  `Papers.«arxiv-2401.12138».waveH`, `Papers.«arxiv-2401.12138».waveScaledH`,
  `Papers.«arxiv-2401.12138».waveGradH`, `Papers.«arxiv-2401.12138».waveH_eq_quadraticForm`,
  `Papers.«arxiv-2401.12138».waveGradH_eq_mulVec`, `Papers.«arxiv-2401.12138».waveH_nonneg`,
  `Papers.«arxiv-2401.12138».waveScaledH_nonneg`, `Papers.«arxiv-2401.12138».hasFDerivAt_waveH`,
  `Papers.«arxiv-2401.12138».isQLipschitz_waveGradH`, `Papers.«arxiv-2401.12138».wave_fomRhs_eq`,
  `Papers.«arxiv-2401.12138».isPortHamiltonian_wave`,
  `Papers.«arxiv-2401.12138».wave_fom_conserves_H`,
  `Papers.«arxiv-2401.12138».wave_fom_conserves_scaledH`,
  `Papers.«arxiv-2401.12138».wave_spg_conserves_H`,
  `Papers.«arxiv-2401.12138».wave_gpOpInf_conserves_H`,
  `Papers.«arxiv-2401.12138».wave_gpOpInf_error_bound`,
  `Papers.«arxiv-2401.12138».wave_gpOpInf_error_bound_rom`.

## Source correspondence

- `manuscript_R1.tex`, Section 5.2.1 (L995–1294), strictly before
  `\end{document}`:
  - L1026–1047: `waveMat`, `waveNegA`, `waveH`, `waveScaledH`, `waveGradH`, `wave_fomRhs_eq`,
    `wave_fom_conserves_H`, `wave_fom_conserves_scaledH`.
  - L1056–1068, L1254–1255: `cubicSplineH`, `waveSplineArg`, `waveInitialU`, `waveParamSpeed`,
    `waveInitialUParam`, `waveInitialUParam_eq_zero_of_dist_ge`.
  - L1098–1117: `wave_spg_conserves_H`, `wave_gpOpInf_conserves_H`, `wave_gpOpInf_error_bound`,
    `wave_gpOpInf_error_bound_rom`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### 1. Cubic B-Spline Initial Profiles -/

section WaveInitialCondition

/-- Piecewise cubic B-spline profile `h(s)`. -/
def cubicSplineH (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then 1 - (3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 3
  else if 1 < s ∧ s ≤ 2 then (1 / 4 : ℝ) * (2 - s) ^ 3
  else 0

/-- Definitional expansion of `Papers.«arxiv-2401.12138».cubicSplineH`. -/
theorem cubicSplineH_def (s : ℝ) :
    cubicSplineH s =
      if 0 ≤ s ∧ s ≤ 1 then 1 - (3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 3
      else if 1 < s ∧ s ≤ 2 then (1 / 4 : ℝ) * (2 - s) ^ 3 else 0 := by rfl

@[simp, grind =] theorem cubicSplineH_zero : cubicSplineH 0 = 1 := by
  rw [cubicSplineH_def]; norm_num

@[simp, grind =] theorem cubicSplineH_one : cubicSplineH 1 = 1 / 4 := by
  rw [cubicSplineH_def]; norm_num

@[simp, grind =] theorem cubicSplineH_two : cubicSplineH 2 = 0 := by
  rw [cubicSplineH_def]; norm_num

/-- `cubicSplineH s = 0` for `2 ≤ s`. -/
theorem cubicSplineH_of_two_le {s : ℝ} (hs : 2 ≤ s) : cubicSplineH s = 0 := by
  rw [cubicSplineH_def]; split_ifs with h1 h2
  · linarith [h1.2]
  · obtain rfl := le_antisymm h2.2 hs; norm_num
  · rfl

/-- `cubicSplineH s = 0` for `s < 0`. -/
theorem cubicSplineH_of_neg {s : ℝ} (hs : s < 0) : cubicSplineH s = 0 := by
  rw [cubicSplineH_def]; split_ifs with h1 h2
  · linarith [h1.1]
  · linarith [h2.1]
  · rfl

/-- Nonnegativity of `cubicSplineH` everywhere on `ℝ`. -/
theorem cubicSplineH_nonneg (s : ℝ) : 0 ≤ cubicSplineH s := by
  rw [cubicSplineH_def]; split_ifs with h1 h2
  · rw [show 1 - (3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 3 =
        1 / 4 + (3 / 4 : ℝ) * (1 - s) * (1 + s * (1 - s)) by ring]
    have hp1 : 0 ≤ 1 - s := sub_nonneg.mpr h1.2
    have hp2 : 0 ≤ 1 + s * (1 - s) := by nlinarith [h1.1, hp1]
    nlinarith
  · have : 0 ≤ 2 - s := sub_nonneg.mpr h2.2
    positivity
  · exact le_rfl

/-- Upper bound `cubicSplineH s ≤ 1` everywhere on `ℝ`. -/
theorem cubicSplineH_le_one (s : ℝ) : cubicSplineH s ≤ 1 := by
  rw [cubicSplineH_def]; split_ifs with h1 h2
  · rw [show 1 - (3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 3 =
        1 - (3 / 4 : ℝ) * s ^ 2 * (2 - s) by ring]
    have : 0 ≤ 2 - s := by linarith [h1.2]
    nlinarith [sq_nonneg s]
  · linarith [pow_le_one₀ (a := 2 - s) (n := 3) (by linarith [h2.2]) (by linarith [h2.1])]
  · exact zero_le_one

/-- Derivative profile `h'(s)` of `cubicSplineH` on `[0, ∞)`. -/
def cubicSplineHDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then -(3 : ℝ) * s + (9 / 4 : ℝ) * s ^ 2
  else if 1 < s ∧ s ≤ 2 then -(3 / 4 : ℝ) * (2 - s) ^ 2
  else 0

/-- Definitional expansion of `Papers.«arxiv-2401.12138».cubicSplineHDeriv`. -/
theorem cubicSplineHDeriv_def (s : ℝ) :
    cubicSplineHDeriv s =
      if 0 ≤ s ∧ s ≤ 1 then -(3 : ℝ) * s + (9 / 4 : ℝ) * s ^ 2
      else if 1 < s ∧ s ≤ 2 then -(3 / 4 : ℝ) * (2 - s) ^ 2 else 0 := by rfl

private lemma hasDerivAt_splinePoly1 (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * t ^ 2 + (3 / 4 : ℝ) * t ^ 3)
      (-(3 : ℝ) * s + (9 / 4 : ℝ) * s ^ 2) s := by
  have hd2 := (hasDerivAt_pow 2 s).const_mul (3 / 2 : ℝ)
  have hd3 := (hasDerivAt_pow 3 s).const_mul (3 / 4 : ℝ)
  convert ((hasDerivAt_const s (1 : ℝ)).sub hd2).add hd3 using 1; ring

private lemma hasDerivAt_splinePoly2 (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (2 - t) ^ 3) (-(3 / 4 : ℝ) * (2 - s) ^ 2) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1 : ℝ) s := by
    convert (hasDerivAt_id' s).const_sub (2 : ℝ) using 1
  convert ((hlin.pow 3).const_mul (1 / 4 : ℝ)) using 1; ring

private lemma cubicSplineH_eqOn_Icc_zero_one :
    Set.EqOn cubicSplineH (fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * t ^ 2 + (3 / 4 : ℝ) * t ^ 3)
      (Set.Icc 0 1) := fun _ ht ↦ by
  rw [cubicSplineH_def]; split_ifs with h1 <;> [rfl; exact absurd ht h1; exact absurd ht h1]

private lemma cubicSplineH_eqOn_Icc_one_two :
    Set.EqOn cubicSplineH (fun t : ℝ ↦ (1 / 4 : ℝ) * (2 - t) ^ 3) (Set.Icc 1 2) := fun t ht ↦ by
  rw [cubicSplineH_def]; split_ifs with h1 h2
  · obtain rfl := le_antisymm h1.2 ht.1; norm_num
  · rfl
  · rcases eq_or_lt_of_le ht.1 with rfl | h1t
    · exact absurd ⟨zero_le_one, le_rfl⟩ h1
    · exact absurd ⟨h1t, ht.2⟩ h2

private lemma cubicSplineH_eqOn_Ici_two :
    Set.EqOn cubicSplineH (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 2) := fun _ ht ↦
  cubicSplineH_of_two_le ht

/-- `cubicSplineH` is differentiable everywhere on `(0, ∞)` (including the `C^1` spline knots
`s = 1` and `s = 2`) with derivative `cubicSplineHDeriv s`. -/
theorem hasDerivAt_cubicSplineH {s : ℝ} (hs : 0 < s) :
    HasDerivAt cubicSplineH (cubicSplineHDeriv s) s := by
  by_cases h1 : s < 1
  · have hev : cubicSplineH =ᶠ[nhds s]
        (fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * t ^ 2 + (3 / 4 : ℝ) * t ^ 3) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs h1) fun _ ht ↦
        cubicSplineH_eqOn_Icc_zero_one ⟨ht.1.le, ht.2.le⟩
    rw [cubicSplineHDeriv_def]; split_ifs with hcond
    · exact (hasDerivAt_splinePoly1 s).congr_of_eventuallyEq hev
    · exact absurd ⟨hs.le, h1.le⟩ hcond
    · exact absurd ⟨hs.le, h1.le⟩ hcond
  · rcases eq_or_lt_of_le (not_lt.mp h1) with rfl | hs1
    · have hleft : HasDerivWithinAt cubicSplineH (-(3 / 4 : ℝ)) (Set.Iic 1) 1 := by
        have hmem : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iic 1) :=
          Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))) self_mem_nhdsWithin
        have hev := Filter.eventuallyEq_of_mem hmem fun _ ht ↦
          cubicSplineH_eqOn_Icc_zero_one ⟨ht.1.le, ht.2⟩
        have hd : HasDerivWithinAt (fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * t ^ 2 + (3 / 4 : ℝ) * t ^ 3)
            (-(3 / 4 : ℝ)) (Set.Iic 1) 1 := by
          convert (hasDerivAt_splinePoly1 1).hasDerivWithinAt using 1; norm_num
        exact hd.congr_of_eventuallyEq hev (by norm_num)
      have hright : HasDerivWithinAt cubicSplineH (-(3 / 4 : ℝ)) (Set.Ici 1) 1 := by
        have hmem : Set.Icc (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Set.Ici 1) :=
          Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_lt_two)))
            fun _ ht ↦ ⟨ht.1, ht.2.le⟩
        have hev := Filter.eventuallyEq_of_mem hmem cubicSplineH_eqOn_Icc_one_two
        have hd : HasDerivWithinAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (2 - t) ^ 3)
            (-(3 / 4 : ℝ)) (Set.Ici 1) 1 := by
          convert (hasDerivAt_splinePoly2 1).hasDerivWithinAt using 1; norm_num
        exact hd.congr_of_eventuallyEq hev (by norm_num)
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      rw [cubicSplineHDeriv_def]; convert hunion using 1; norm_num
    · by_cases h2 : s < 2
      · have hev : cubicSplineH =ᶠ[nhds s] (fun t : ℝ ↦ (1 / 4 : ℝ) * (2 - t) ^ 3) :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs1 h2) fun _ ht ↦
            cubicSplineH_eqOn_Icc_one_two ⟨ht.1.le, ht.2.le⟩
        rw [cubicSplineHDeriv_def]; split_ifs with h1' h2'
        · linarith [h1'.2]
        · exact (hasDerivAt_splinePoly2 s).congr_of_eventuallyEq hev
        · exact absurd ⟨hs1, h2.le⟩ h2'
      · rcases eq_or_lt_of_le (not_lt.mp h2) with rfl | hs2
        · have hleft : HasDerivWithinAt cubicSplineH (0 : ℝ) (Set.Iic 2) 2 := by
            have hmem : Set.Icc (1 : ℝ) 2 ∈ nhdsWithin (2 : ℝ) (Set.Iic 2) :=
              Filter.mem_of_superset
                (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds one_lt_two))
                  self_mem_nhdsWithin)
                fun _ ht ↦ ⟨ht.1.le, ht.2⟩
            have hev := Filter.eventuallyEq_of_mem hmem cubicSplineH_eqOn_Icc_one_two
            have hd : HasDerivWithinAt (fun t : ℝ ↦ (1 / 4 : ℝ) * (2 - t) ^ 3) (0 : ℝ)
                (Set.Iic 2) 2 := by
              convert (hasDerivAt_splinePoly2 2).hasDerivWithinAt using 1; norm_num
            exact hd.congr_of_eventuallyEq hev (by norm_num)
          have hright : HasDerivWithinAt cubicSplineH (0 : ℝ) (Set.Ici 2) 2 :=
            (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem self_mem_nhdsWithin cubicSplineH_eqOn_Ici_two)
              (by norm_num)
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
          rw [cubicSplineHDeriv_def]; simpa using hunion
        · have hev : cubicSplineH =ᶠ[nhds s] (fun _ : ℝ ↦ (0 : ℝ)) :=
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs2) fun _ ht ↦ cubicSplineH_of_two_le ht.le
          rw [cubicSplineHDeriv_def]; split_ifs with h1' h2'
          · linarith [h1'.2]
          · linarith [h2'.2]
          · exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

/-- One-sided differentiability of `cubicSplineH` on `[0, ∞)` including `s = 0`. -/
theorem hasDerivWithinAt_cubicSplineH_nonneg {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt cubicSplineH (cubicSplineHDeriv s) (Set.Ici 0) s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · have hmem : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
      Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)))
        fun _ ht ↦ ⟨ht.1, ht.2.le⟩
    have hev := Filter.eventuallyEq_of_mem hmem cubicSplineH_eqOn_Icc_zero_one
    have hd : HasDerivWithinAt (fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * t ^ 2 + (3 / 4 : ℝ) * t ^ 3)
        (cubicSplineHDeriv 0) (Set.Ici 0) 0 := by
      rw [cubicSplineHDeriv_def]; convert (hasDerivAt_splinePoly1 0).hasDerivWithinAt using 1
      norm_num
    exact hd.congr_of_eventuallyEq hev (by norm_num)
  · exact (hasDerivAt_cubicSplineH hpos).hasDerivWithinAt

/-- Continuity of `cubicSplineH` on `[0, ∞)`. -/
theorem continuousOn_cubicSplineH_nonneg : ContinuousOn cubicSplineH (Set.Ici 0) :=
  fun _ hs ↦ (hasDerivWithinAt_cubicSplineH_nonneg hs).continuousWithinAt

/-- `C^1` smoothness of `cubicSplineH` on `[0, ∞)`. -/
theorem contDiffOn_one_cubicSplineH_nonneg : ContDiffOn ℝ 1 cubicSplineH (Set.Ici 0) := by
  have hc_deriv : ContinuousOn cubicSplineHDeriv (Set.Ici 0) := by
    have hc1 : ContinuousOn cubicSplineHDeriv (Set.Icc 0 1) := by
      refine (by fun_prop : Continuous (fun s : ℝ ↦ -(3 : ℝ) * s + (9 / 4 : ℝ) * s ^ 2))
        |>.continuousOn.congr fun _ hs ↦ ?_
      rw [cubicSplineHDeriv_def]
      split_ifs with h1 <;> [rfl; exact absurd hs h1; exact absurd hs h1]
    have hc2 : ContinuousOn cubicSplineHDeriv (Set.Icc 1 2) := by
      refine (by fun_prop : Continuous (fun s : ℝ ↦ -(3 / 4 : ℝ) * (2 - s) ^ 2))
        |>.continuousOn.congr fun s hs ↦ ?_
      rw [cubicSplineHDeriv_def]; split_ifs with h1 h2
      · obtain rfl := le_antisymm h1.2 hs.1; norm_num
      · rfl
      · rcases eq_or_lt_of_le hs.1 with rfl | h1s
        · exact absurd ⟨zero_le_one, le_rfl⟩ h1
        · exact absurd ⟨h1s, hs.2⟩ h2
    have hc3 : ContinuousOn cubicSplineHDeriv (Set.Ici 2) := by
      refine (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ ?_
      rw [cubicSplineHDeriv_def]; split_ifs with h1 h2
      · linarith [h1.2, Set.mem_Ici.mp hs]
      · obtain rfl := le_antisymm h2.2 hs; norm_num
      · rfl
    have hc12 : ContinuousOn cubicSplineHDeriv (Set.Icc 0 2) := by
      rw [← Set.Icc_union_Icc_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1) one_le_two]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hU2 : Set.Icc (0 : ℝ) 2 ∪ Set.Ici 2 = Set.Ici 0 := by
      ext x; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun h ↦ h.elim And.left fun h2 ↦ by linarith,
        fun hx ↦ (le_or_gt x 2).imp (⟨hx, ·⟩) le_of_lt⟩
    rw [← hU2]
    exact hc12.union_of_isClosed hc3 isClosed_Icc isClosed_Ici
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici (0 : ℝ))).mpr ⟨?_, ?_⟩
  · exact fun s hs ↦ (hasDerivWithinAt_cubicSplineH_nonneg hs).differentiableWithinAt
  · intro s hs
    refine (hc_deriv.continuousWithinAt hs).congr (fun t ht ↦ ?_) ?_
    · exact (hasDerivWithinAt_cubicSplineH_nonneg ht).derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) t ht)
    · exact (hasDerivWithinAt_cubicSplineH_nonneg hs).derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) s hs)

/-- Normalized spline argument `s(x; μ) = μ |x - 1/2|`. -/
def waveSplineArg (x mu : ℝ) : ℝ := mu * |x - 1 / 2|

/-- Definitional expansion of `Papers.«arxiv-2401.12138».waveSplineArg`. -/
theorem waveSplineArg_def (x mu : ℝ) : waveSplineArg x mu = mu * |x - 1 / 2| := by rfl

/-- Nonnegativity of `waveSplineArg x mu` when `0 ≤ mu`. -/
theorem waveSplineArg_nonneg (x : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) : 0 ≤ waveSplineArg x mu := by
  rw [waveSplineArg_def]; exact mul_nonneg hmu (abs_nonneg _)

/-- Initial displacement `u₀(x; μ) = h(μ |x - 1/2|)` built from `cubicSplineH`. -/
def waveInitialU (x mu : ℝ) : ℝ := cubicSplineH (waveSplineArg x mu)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».waveInitialU`. -/
theorem waveInitialU_def (x mu : ℝ) : waveInitialU x mu = cubicSplineH (waveSplineArg x mu) := by
  rfl

/-- At the pulse center `x = 1/2`, `waveInitialU 2⁻¹ mu = 1`. -/
@[simp, grind =] theorem waveInitialU_center (mu : ℝ) : waveInitialU 2⁻¹ mu = 1 := by
  rw [waveInitialU_def, waveSplineArg_def, one_div, sub_self, abs_zero, mul_zero,
    cubicSplineH_zero]

/-- Nonnegativity of `waveInitialU`. -/
theorem waveInitialU_nonneg (x mu : ℝ) : 0 ≤ waveInitialU x mu := by
  rw [waveInitialU_def]; exact cubicSplineH_nonneg _

/-- Upper bound `waveInitialU x mu ≤ 1`. -/
theorem waveInitialU_le_one (x mu : ℝ) : waveInitialU x mu ≤ 1 := by
  rw [waveInitialU_def]; exact cubicSplineH_le_one _

/-- Compact support property: `waveInitialU x mu = 0` when `2 ≤ mu * |x - 1/2|`. -/
theorem waveInitialU_eq_zero_of_le {x mu : ℝ} (h : 2 ≤ mu * |x - 1 / 2|) :
    waveInitialU x mu = 0 := by
  rw [waveInitialU_def, waveSplineArg_def]; exact cubicSplineH_of_two_le h

/-- Parametric wave speed `c(μ) = 0.1 * μ`. -/
def waveParamSpeed (mu : ℝ) : ℝ := (1 / 10 : ℝ) * mu

/-- Definitional expansion of `Papers.«arxiv-2401.12138».waveParamSpeed`. -/
theorem waveParamSpeed_def (mu : ℝ) : waveParamSpeed mu = (1 / 10 : ℝ) * mu := by rfl

/-- Parametric shifted cubic-spline initial displacement
`u₀(x; μ) = (1 + μ) h((20 / μ) |x - 1/2 - μ / 10|)`. -/
def waveInitialUParam (x mu : ℝ) : ℝ :=
  (1 + mu) * cubicSplineH ((20 / mu) * |x - 1 / 2 - mu / 10|)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».waveInitialUParam`. -/
theorem waveInitialUParam_def (x mu : ℝ) :
    waveInitialUParam x mu = (1 + mu) * cubicSplineH ((20 / mu) * |x - 1 / 2 - mu / 10|) := by
  rfl

/-- At the shifted peak `x = 1/2 + μ / 10`, `waveInitialUParam` attains `1 + μ`. -/
@[simp, grind =] theorem waveInitialUParam_center (mu : ℝ) :
    waveInitialUParam (2⁻¹ + mu / 10) mu = 1 + mu := by
  rw [waveInitialUParam_def, show (2⁻¹ : ℝ) + mu / 10 - 1 / 2 - mu / 10 = 0 by norm_num,
    abs_zero, mul_zero, cubicSplineH_zero, mul_one]

/-- Compact support of the parametric shifted pulse: `waveInitialUParam x mu = 0` whenever
`0 < mu` and `mu / 10 ≤ |x - 1 / 2 - mu / 10|`. -/
theorem waveInitialUParam_eq_zero_of_dist_ge {x mu : ℝ} (hmu : 0 < mu)
    (hx : mu / 10 ≤ |x - 1 / 2 - mu / 10|) :
    waveInitialUParam x mu = 0 := by
  have hs : 2 ≤ (20 / mu) * |x - 1 / 2 - mu / 10| :=
    calc (2 : ℝ) = (20 / mu) * (mu / 10) := by field_simp [hmu.ne']; norm_num
      _ ≤ (20 / mu) * |x - 1 / 2 - mu / 10| :=
        mul_le_mul_of_nonneg_left hx (div_nonneg (by norm_num) hmu.le)
  rw [waveInitialUParam_def, cubicSplineH_of_two_le hs, mul_zero]

end WaveInitialCondition

/-! ### 2. Semi-Discrete Wave Hamiltonian, Gradient, and Conservation -/

section SemiDiscreteWave

private lemma fromBlocks_diag_mulVec {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ ℝ) (B : Matrix n₂ n₂ ℝ) (y : n₁ ⊕ n₂ → ℝ) :
    Matrix.fromBlocks A 0 0 B *ᵥ y = Sum.elim (A *ᵥ (y ∘ Sum.inl)) (B *ᵥ (y ∘ Sum.inr)) := by
  conv_lhs => rw [show y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) from by ext (i | i) <;> rfl]
  rw [fromBlocks_mulVec, zero_mulVec, add_zero, zero_mulVec, zero_add]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

private lemma dotProduct_fromBlocks_diag_mulVec {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ ℝ) (B : Matrix n₂ n₂ ℝ) (y : n₁ ⊕ n₂ → ℝ) :
    y ⬝ᵥ Matrix.fromBlocks A 0 0 B *ᵥ y =
      (y ∘ Sum.inl) ⬝ᵥ A *ᵥ (y ∘ Sum.inl) + (y ∘ Sum.inr) ⬝ᵥ B *ᵥ (y ∘ Sum.inr) := by
  rw [fromBlocks_diag_mulVec]
  conv_lhs =>
    arg 1
    rw [show y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) from by ext (i | i) <;> rfl]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Negative-stiffness matrix `-\mathbf{A} = (c^2 / \Delta x^2) L_{\mathrm{per}, n}` for the
semi-discrete wave equation. -/
def waveMat (c dx : ℝ) (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  (c ^ 2 / dx ^ 2) • Matrix.periodicLaplacian n

/-- Definitional expansion of `Papers.«arxiv-2401.12138».waveMat`. -/
theorem waveMat_def (c dx : ℝ) (n : ℕ) [NeZero n] :
    waveMat c dx n = (c ^ 2 / dx ^ 2) • Matrix.periodicLaplacian n := by
  rfl

/-- Semi-discrete second-order wave stiffness operator
`\mathbf{A} = (c^2 / \Delta x^2) \mathbf{L}_n`. -/
def waveNegA (c dx : ℝ) (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  (c ^ 2 / dx ^ 2) • periodicLaplacianNeg n

/-- Definitional expansion of `Papers.«arxiv-2401.12138».waveNegA`. -/
theorem waveNegA_def (c dx : ℝ) (n : ℕ) [NeZero n] :
    waveNegA c dx n = (c ^ 2 / dx ^ 2) • periodicLaplacianNeg n := by
  rfl

/-- Exact negation relation `waveNegA c dx n = -waveMat c dx n`. -/
theorem waveNegA_eq_neg_waveMat (c dx : ℝ) (n : ℕ) [NeZero n] :
    waveNegA c dx n = -waveMat c dx n := by
  rw [waveNegA_def, waveMat_def, periodicLaplacianNeg_def, smul_neg]

/-- Exact negation relation `-waveNegA c dx n = waveMat c dx n`. -/
theorem neg_waveNegA_eq_waveMat (c dx : ℝ) (n : ℕ) [NeZero n] :
    -waveNegA c dx n = waveMat c dx n := by
  rw [waveNegA_eq_neg_waveMat, neg_neg]

/-- `waveMat c dx n` is symmetric. -/
theorem waveMat_isSymm (c dx : ℝ) (n : ℕ) [NeZero n] : (waveMat c dx n).IsSymm := by
  rw [Matrix.IsSymm, waveMat_def, transpose_smul, (Matrix.isSymm_periodicLaplacian n).eq]

/-- `waveMat c dx n` is positive semi-definite. -/
theorem waveMat_posSemidef (c dx : ℝ) (n : ℕ) [NeZero n] : (waveMat c dx n).PosSemidef := by
  rw [waveMat_def]
  exact (Matrix.posSemidef_periodicLaplacian n).smul (div_nonneg (sq_nonneg c) (sq_nonneg dx))

/-- Discrete wave Hamiltonian
`H(u, v) = (1 / 2) * (∑ j, v_j^2 + (c^2 / dx^2) ∑ j, (u_{j+1} - u_j)^2)`. -/
def waveH (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ j : ZMod n, y (Sum.inr j) ^ 2 +
      (c ^ 2 / dx ^ 2) * ∑ j : ZMod n, (y (Sum.inl (j + 1)) - y (Sum.inl j)) ^ 2)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».waveH`. -/
theorem waveH_def (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) :
    waveH c dx n y =
      (1 / 2 : ℝ) *
        (∑ j : ZMod n, y (Sum.inr j) ^ 2 +
          (c ^ 2 / dx ^ 2) * ∑ j : ZMod n, (y (Sum.inl (j + 1)) - y (Sum.inl j)) ^ 2) := by
  rfl

/-- Mesh-scaled discrete wave Hamiltonian `\overline{H}(y) = \Delta x * H(y)`. -/
def waveScaledH (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) : ℝ :=
  dx * waveH c dx n y

/-- Definitional expansion of `Papers.«arxiv-2401.12138».waveScaledH`. -/
theorem waveScaledH_def (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) :
    waveScaledH c dx n y = dx * waveH c dx n y := by
  rfl

/-- Gradient vector field `\nabla H(u, v) = (-\mathbf{A} u, v)` of
`Papers.«arxiv-2401.12138».waveH`. -/
def waveGradH (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) :
    ZMod n ⊕ ZMod n → ℝ :=
  Sum.elim (-waveNegA c dx n *ᵥ (y ∘ Sum.inl)) (y ∘ Sum.inr)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».waveGradH`. -/
theorem waveGradH_def (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) :
    waveGradH c dx n y = Sum.elim (-waveNegA c dx n *ᵥ (y ∘ Sum.inl)) (y ∘ Sum.inr) := by
  rfl

@[simp, grind =] theorem waveGradH_apply_inl (c dx : ℝ) (n : ℕ) [NeZero n]
    (y : ZMod n ⊕ ZMod n → ℝ) (i : ZMod n) :
    waveGradH c dx n y (Sum.inl i) = (-waveNegA c dx n *ᵥ (y ∘ Sum.inl)) i := by
  rfl

@[simp, grind =] theorem waveGradH_apply_inr (c dx : ℝ) (n : ℕ) [NeZero n]
    (y : ZMod n ⊕ ZMod n → ℝ) (i : ZMod n) :
    waveGradH c dx n y (Sum.inr i) = y (Sum.inr i) := by
  rfl

/-- Quadratic-form representation of `waveH` via the symmetric block matrix
`Matrix.fromBlocks (waveMat c dx n) 0 0 1`. -/
theorem waveH_eq_quadraticForm (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) :
    waveH c dx n y =
      (1 / 2 : ℝ) *
        (y ⬝ᵥ Matrix.fromBlocks (waveMat c dx n) 0 0 (1 : Matrix (ZMod n) (ZMod n) ℝ) *ᵥ y) := by
  rw [dotProduct_fromBlocks_diag_mulVec, one_mulVec, waveMat_def, smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.dotProduct_periodicLaplacian_mulVec]
  have hv : (y ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) = ∑ j : ZMod n, y (Sum.inr j) ^ 2 := by
    simp only [dotProduct, Function.comp_apply, sq]
  rw [hv, waveH_def]
  simp only [Function.comp_apply]
  ring

/-- Matrix-vector representation `waveGradH c dx n y = fromBlocks (waveMat c dx n) 0 0 1 *ᵥ y`. -/
theorem waveGradH_eq_mulVec (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) :
    waveGradH c dx n y =
      Matrix.fromBlocks (waveMat c dx n) 0 0 (1 : Matrix (ZMod n) (ZMod n) ℝ) *ᵥ y := by
  rw [fromBlocks_diag_mulVec, one_mulVec, waveGradH_def, neg_waveNegA_eq_waveMat]

/-- Nonnegativity of `waveH`. -/
theorem waveH_nonneg (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) :
    0 ≤ waveH c dx n y := by
  rw [waveH_def]
  exact mul_nonneg (by norm_num) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (div_nonneg (sq_nonneg c) (sq_nonneg dx))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Nonnegativity of `waveScaledH` when `0 ≤ dx`. -/
theorem waveScaledH_nonneg (c : ℝ) {dx : ℝ} (hdx : 0 ≤ dx) (n : ℕ) [NeZero n]
    (y : ZMod n ⊕ ZMod n → ℝ) : 0 ≤ waveScaledH c dx n y := by
  rw [waveScaledH_def]
  exact mul_nonneg hdx (waveH_nonneg c dx n y)

/-- Exact Fréchet derivative of `waveH c dx n` at `y` is `dotProductCLM (waveGradH c dx n y)`. -/
theorem hasFDerivAt_waveH (c dx : ℝ) (n : ℕ) [NeZero n] (y : ZMod n ⊕ ZMod n → ℝ) :
    HasFDerivAt (waveH c dx n) (Dynamics.dotProductCLM (waveGradH c dx n y)) y := by
  let Q : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ :=
    Matrix.fromBlocks (waveMat c dx n) 0 0 (1 : Matrix (ZMod n) (ZMod n) ℝ)
  have hQsymm : Qᵀ = Q := by
    rw [fromBlocks_transpose, transpose_zero, transpose_one, (waveMat_isSymm c dx n).eq]
  have hfun : waveH c dx n = fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ Q *ᵥ z) :=
    funext (waveH_eq_quadraticForm c dx n)
  rw [hfun, waveGradH_eq_mulVec]
  exact Dynamics.hasFDerivAt_quadraticForm hQsymm y

/-- Global Lipschitz continuity of `waveGradH c dx n` in the Euclidean `qNorm 1`. -/
theorem isQLipschitz_waveGradH (c dx : ℝ) (n : ℕ) [NeZero n] :
    Matrix.IsQLipschitz (1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ) (waveGradH c dx n) := by
  have hfun : waveGradH c dx n =
      (Matrix.fromBlocks (waveMat c dx n) 0 0 (1 : Matrix (ZMod n) (ZMod n) ℝ)).mulVec :=
    funext (waveGradH_eq_mulVec c dx n)
  rw [hfun]
  exact Matrix.isQLipschitz_mulVec Matrix.PosDef.one _

/-- Right-hand side of the gradient-structured wave FOM: `(u, v) ↦ (v, \mathbf{A} u)`. -/
theorem wave_fomRhs_eq (c dx : ℝ) (n : ℕ) [NeZero n] (u v : ZMod n → ℝ) :
    fomRhs (canonicalSymplecticMat (ZMod n)) (waveGradH c dx n) (Sum.elim u v) =
      Sum.elim v (waveNegA c dx n *ᵥ u) := by
  rw [fomRhs_def, waveGradH_def]
  have h1 : (Sum.elim u v ∘ Sum.inl) = u := rfl
  have h2 : (Sum.elim u v ∘ Sum.inr) = v := rfl
  rw [h1, h2, canonicalSymplecticMat_mulVec, ← Matrix.neg_mulVec, neg_neg]

/-- Port-Hamiltonian structure bridge for the semi-discrete wave equation. -/
theorem isPortHamiltonian_wave (c dx : ℝ) (n : ℕ) [NeZero n] :
    Dynamics.IsPortHamiltonian (canonicalSymplecticMat (ZMod n)) 0
      (waveH c dx n) (waveGradH c dx n) :=
  isPortHamiltonian_of_skewSymm (canonicalSymplecticMat_transpose (ZMod n))
    (hasFDerivAt_waveH c dx n) (waveH_nonneg c dx n)

/-- Wave FOM energy conservation: `waveH` is constant along any wave FOM trajectory. -/
theorem wave_fom_conserves_H (c dx : ℝ) (n : ℕ) [NeZero n] {y : ℝ → ZMod n ⊕ ZMod n → ℝ}
    {t₁ t₂ : ℝ}
    (htraj : IsGradientFOMTrajectoryOn (canonicalSymplecticMat (ZMod n)) (waveGradH c dx n) y
      (Set.uIcc t₁ t₂)) :
    waveH c dx n (y t₂) = waveH c dx n (y t₁) :=
  H_eq_H_of_skewSymm (canonicalSymplecticMat_transpose (ZMod n)) (hasFDerivAt_waveH c dx n) htraj

/-- Wave FOM scaled energy conservation: `waveScaledH` is constant along any wave FOM trajectory. -/
theorem wave_fom_conserves_scaledH (c dx : ℝ) (n : ℕ) [NeZero n] {y : ℝ → ZMod n ⊕ ZMod n → ℝ}
    {t₁ t₂ : ℝ}
    (htraj : IsGradientFOMTrajectoryOn (canonicalSymplecticMat (ZMod n)) (waveGradH c dx n) y
      (Set.uIcc t₁ t₂)) :
    waveScaledH c dx n (y t₂) = waveScaledH c dx n (y t₁) := by
  rw [waveScaledH_def, waveScaledH_def, wave_fom_conserves_H c dx n htraj]

/-- Intrusive *SP-G* ROM energy conservation for the semi-discrete wave equation. -/
theorem wave_spg_conserves_H {r : Type*} [Fintype r] (c dx : ℝ) (n : ℕ) [NeZero n]
    (Phi : Matrix (ZMod n ⊕ ZMod n) r ℝ) {yr : ℝ → r → ℝ} {t₁ t₂ : ℝ}
    (htraj : IsGradientFOMTrajectoryOn
      (reducedOperator Phi (canonicalSymplecticMat (ZMod n)))
      (reducedGradH (waveGradH c dx n) Phi) yr (Set.uIcc t₁ t₂)) :
    reducedH (waveH c dx n) Phi (yr t₂) = reducedH (waveH c dx n) Phi (yr t₁) :=
  spg_H_eq_H_of_skewSymm (canonicalSymplecticMat_transpose (ZMod n)) Phi
    (hasFDerivAt_waveH c dx n) htraj

/-- Non-intrusive conservative *GP-OpInf* ROM energy conservation for the semi-discrete wave
equation whenever `Drᵀ = -Dr`. -/
theorem wave_gpOpInf_conserves_H {r : Type*} [Fintype r] (c dx : ℝ) (n : ℕ) [NeZero n]
    {Dr : Matrix r r ℝ} (hDr : Drᵀ = -Dr) (Phi : Matrix (ZMod n ⊕ ZMod n) r ℝ)
    {yr : ℝ → r → ℝ} {t₁ t₂ : ℝ}
    (htraj : IsGPOpInfTrajectoryOn Dr (waveGradH c dx n) Phi yr (Set.uIcc t₁ t₂)) :
    reducedH (waveH c dx n) Phi (yr t₂) = reducedH (waveH c dx n) Phi (yr t₁) :=
  gpOpInf_H_eq_H_of_skewSymm hDr Phi (hasFDerivAt_waveH c dx n) htraj

/-- A priori *GP-OpInf* error estimate specialized to the semi-discrete wave FOM: the full-order
approximation error is bounded by a time-dependent amplification factor times the sum of POD
projection error, time-derivative data error, and optimization error. -/
theorem wave_gpOpInf_error_bound {r : Type*} [Fintype r] [DecidableEq r] (c dx : ℝ)
    (n : ℕ) [NeZero n] {Phi : Matrix (ZMod n ⊕ ZMod n) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ) Phi)
    (Dr : Matrix r r ℝ) {y Dt_y : ℝ → ZMod n ⊕ ZMod n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (htrajY : IsGradientFOMTrajectoryOn (canonicalSymplecticMat (ZMod n)) (waveGradH c dx n) y
      (Set.Icc 0 T))
    (htrajYr : IsGradientFOMTrajectoryOn Dr (reducedGradH (waveGradH c dx n) Phi) yr
      (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T,
        Matrix.qNormSq (1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ)
          (romApproxError Phi (y t) (yr t)) ≤
      errorBoundCoeff (errorConstC1 Phi Dr (waveGradH c dx n))
          (errorConstC2 Phi Dr (waveGradH c dx n)) T *
        ((∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ)
              (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ)
              (dataErrorZeta (fomRhs (canonicalSymplecticMat (ZMod n)) (waveGradH c dx n) (y t))
                (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
            (optErrorEta Phi Dr (waveGradH c dx n) (Dt_y t) (y t))) :=
  fom_integral_qNormSq_one_romApproxError_le hPhi (isQLipschitz_waveGradH c dx n) hT
    htrajY htrajYr hy0 hDt

/-- A priori *GP-OpInf* error estimate directly for a *GP-OpInf* ROM trajectory
`IsGPOpInfTrajectoryOn Dr (waveGradH c dx n) Phi yr (Set.Icc 0 T)` of the semi-discrete wave
equation. -/
theorem wave_gpOpInf_error_bound_rom {r : Type*} [Fintype r] [DecidableEq r] (c dx : ℝ)
    (n : ℕ) [NeZero n] {Phi : Matrix (ZMod n ⊕ ZMod n) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ) Phi)
    (Dr : Matrix r r ℝ) {y Dt_y : ℝ → ZMod n ⊕ ZMod n → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (htrajY : IsGradientFOMTrajectoryOn (canonicalSymplecticMat (ZMod n)) (waveGradH c dx n) y
      (Set.Icc 0 T))
    (htrajYr : IsGPOpInfTrajectoryOn Dr (waveGradH c dx n) Phi yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T,
        Matrix.qNormSq (1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ)
          (romApproxError Phi (y t) (yr t)) ≤
      errorBoundCoeff (errorConstC1 Phi Dr (waveGradH c dx n))
          (errorConstC2 Phi Dr (waveGradH c dx n)) T *
        ((∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ)
              (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℝ)
              (dataErrorZeta (fomRhs (canonicalSymplecticMat (ZMod n)) (waveGradH c dx n) (y t))
                (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
            (optErrorEta Phi Dr (waveGradH c dx n) (Dt_y t) (y t))) :=
  gpOpInf_integral_qNormSq_one_romApproxError_le hPhi (isQLipschitz_waveGradH c dx n) hT
    htrajY htrajYr hy0 hDt

end SemiDiscreteWave

end Papers.arxiv_2401_12138
