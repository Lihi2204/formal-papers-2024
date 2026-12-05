module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A Method to Extrapolate
   the Data for the Inverse Magnetisation Problem with a Planar Sample", arXiv:2411.09331,
   https://arxiv.org/abs/2411.09331. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2411_09331.PoissonKernel

import PaperLib.Analysis.SeveralComplexVariables.HolomorphicIntegral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Real-Analyticity and Unique Continuation of the Forward Magnetic Field

This module establishes the support restriction identity `forwardB3_eq_forwardB3Univ`,
the real-analyticity `analyticOnNhd_forwardB3Univ` of `x ↦ B_3(x, h)` on `ℝ²` via holomorphic
extension to the strip `|Im z_1|, |Im z_2| < h / 2`, and unique continuation
`eqOn_univ_of_forwardB3Univ_eqOn` / `eqOn_univ_of_forwardB3_eqOn` from any nonempty open patch
`Q ⊆ ℝ²`.

## Main declarations

* `Papers.«arxiv-2411.09331».forwardB3_eq_forwardB3Univ`: equality of `forwardB3 h Q` and
  `forwardB3Univ h` when `M₁, M₂, M₃` are supported in `Q`.
* `Papers.«arxiv-2411.09331».analyticOnNhd_forwardB3Univ`: real-analyticity of
  `x ↦ forwardB3Univ h M₁ M₂ M₃ x` on `ℝ²` for `M₁, M₂, M₃ ∈ L²(ℝ²)` and `h > 0`.
* `Papers.«arxiv-2411.09331».eqOn_univ_of_forwardB3Univ_eqOn`,
  `Papers.«arxiv-2411.09331».eqOn_univ_of_forwardB3_eqOn`: unique continuation on `ℝ²` from a
  nonempty open set `Q ⊆ ℝ²`.

## Source correspondence

In `ponomarev_paper_preprint.tex` (`arXiv:2411.09331`):
* Proposition `\label{prop:ext_uniq}` (Section 2, lines 93–109, real-analyticity and unique
  continuation step).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Papers.arxiv_2411_09331

/-! ### 4. Support restriction, real-analyticity, and unique continuation -/

/-- When `M₁, M₂, M₃` are supported inside `Q`, `forwardB3 h Q` coincides with `forwardB3Univ h`. -/
theorem forwardB3_eq_forwardB3Univ {h : ℝ} {Q : Set Plane} {M₁ M₂ M₃ : Plane → ℝ}
    (h₁ : Function.support M₁ ⊆ Q) (h₂ : Function.support M₂ ⊆ Q) (h₃ : Function.support M₃ ⊆ Q)
    (x : Plane) :
    forwardB3 h Q M₁ M₂ M₃ x = forwardB3Univ h M₁ M₂ M₃ x := by
  have e₁ : ∫ t in Q, poissonKernelDx h 0 (x - t) * M₁ t =
      ∫ t, poissonKernelDx h 0 (x - t) * M₁ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      have : M₁ t = 0 := Function.notMem_support.mp fun hm ↦ ht (h₁ hm)
      simp [this]
  have e₂ : ∫ t in Q, poissonKernelDx h 1 (x - t) * M₂ t =
      ∫ t, poissonKernelDx h 1 (x - t) * M₂ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      have : M₂ t = 0 := Function.notMem_support.mp fun hm ↦ ht (h₂ hm)
      simp [this]
  have e₃ : ∫ t in Q, poissonKernelDh h (x - t) * M₃ t =
      ∫ t, poissonKernelDh h (x - t) * M₃ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      have : M₃ t = 0 := Function.notMem_support.mp fun hm ↦ ht (h₃ hm)
      simp [this]
  rw [forwardB3Univ_eq, forwardB3_def, e₁, e₂, e₃]

private def stripDomain (h : ℝ) : Set (Fin 2 → ℂ) :=
  {z | |(z 0).im| < h / 2 ∧ |(z 1).im| < h / 2}

private lemma isOpen_stripDomain (h : ℝ) : IsOpen (stripDomain h) := by
  have h0 : Continuous fun z : Fin 2 → ℂ ↦ |(z 0).im| :=
    continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 0))
  have h1 : Continuous fun z : Fin 2 → ℂ ↦ |(z 1).im| :=
    continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 1))
  exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)

private def embedPlane (x : Plane) : Fin 2 → ℂ :=
  fun i ↦ (x i : ℂ)

private def realPartPlane (z : Fin 2 → ℂ) : Plane :=
  WithLp.toLp 2 fun i ↦ (z i).re

private lemma embedPlane_mem_stripDomain {h : ℝ} (hh : 0 < h) (x : Plane) :
    embedPlane x ∈ stripDomain h := by
  simp [stripDomain, embedPlane, half_pos hh]

private def complexQuad (h : ℝ) (t : Plane) (z : Fin 2 → ℂ) : ℂ :=
  (z 0 - (t 0 : ℂ)) ^ 2 + (z 1 - (t 1 : ℂ)) ^ 2 + (h : ℂ) ^ 2

private def complexKernelDx (h : ℝ) (i : Fin 2) (t : Plane) (z : Fin 2 → ℂ) : ℂ :=
  -((3 * h : ℝ) : ℂ) * (z i - (t i : ℂ)) /
    (((2 * Real.pi : ℝ) : ℂ) * (complexQuad h t z) ^ ((5 : ℂ) / 2))

private def complexKernelDh (h : ℝ) (t : Plane) (z : Fin 2 → ℂ) : ℂ :=
  ((z 0 - (t 0 : ℂ)) ^ 2 + (z 1 - (t 1 : ℂ)) ^ 2 - ((2 * h ^ 2 : ℝ) : ℂ)) /
    (((2 * Real.pi : ℝ) : ℂ) * (complexQuad h t z) ^ ((5 : ℂ) / 2))

private lemma norm_sq_add_sq_pos {h : ℝ} (hh : 0 < h) (x : Plane) : 0 < ‖x‖ ^ 2 + h ^ 2 := by
  positivity

private lemma inner_plane_eq_sum (x v : Plane) : ⟪x, v⟫ = ∑ i : Fin 2, x i * v i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma norm_sq_plane_eq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane_eq_sum, Fin.sum_univ_two]
  ring

private lemma re_complexQuad_eq (h : ℝ) (t : Plane) (z : Fin 2 → ℂ) :
    (complexQuad h t z).re =
      ‖realPartPlane z - t‖ ^ 2 + h ^ 2 - ((z 0).im ^ 2 + (z 1).im ^ 2) := by
  have hnorm : ‖realPartPlane z - t‖ ^ 2 = ((z 0).re - t 0) ^ 2 + ((z 1).re - t 1) ^ 2 := by
    rw [norm_sq_plane_eq]
    simp [realPartPlane]
  rw [hnorm]
  simp [complexQuad, sq]
  ring

private lemma re_complexQuad_ge {h : ℝ} (hh : 0 < h) (t : Plane) {z : Fin 2 → ℂ}
    (hz : z ∈ stripDomain h) :
    (‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2 ≤ (complexQuad h t z).re := by
  have h0 : (z 0).im ^ 2 ≤ (h / 2) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos (half_pos hh)]; exact hz.1.le)
  have h1 : (z 1).im ^ 2 ≤ (h / 2) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos (half_pos hh)]; exact hz.2.le)
  rw [re_complexQuad_eq]
  nlinarith [sq_nonneg ‖realPartPlane z - t‖]

private lemma complexQuad_mem_slitPlane {h : ℝ} (hh : 0 < h) (t : Plane) {z : Fin 2 → ℂ}
    (hz : z ∈ stripDomain h) :
    complexQuad h t z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hpos : 0 < (‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2 := by positivity
  exact hpos.trans_le (re_complexQuad_ge hh t hz)

private lemma differentiableOn_complexQuad (h : ℝ) (t : Plane) :
    DifferentiableOn ℂ (complexQuad h t) (stripDomain h) := by
  unfold complexQuad
  intro z _
  fun_prop

private lemma complexKernelDenom_ne_zero {h : ℝ} (hh : 0 < h) (t : Plane)
    {z : Fin 2 → ℂ} (hz : z ∈ stripDomain h) :
    (((2 * Real.pi : ℝ) : ℂ) * (complexQuad h t z) ^ ((5 : ℂ) / 2)) ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])) ?_
  rw [Ne, Complex.cpow_eq_zero_iff]
  rintro ⟨hzero, _⟩
  have hre := re_complexQuad_ge hh t hz
  rw [hzero, Complex.zero_re] at hre
  linarith [show 0 < (‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2 by positivity]

private lemma differentiableOn_complexKernelDx {h : ℝ} (hh : 0 < h) (i : Fin 2) (t : Plane) :
    DifferentiableOn ℂ (complexKernelDx h i t) (stripDomain h) := by
  intro z hz
  have hq : DifferentiableWithinAt ℂ (complexQuad h t) (stripDomain h) z :=
    differentiableOn_complexQuad h t z hz
  have hpow : DifferentiableWithinAt ℂ
      (fun w : Fin 2 → ℂ ↦ (complexQuad h t w) ^ ((5 : ℂ) / 2)) (stripDomain h) z :=
    hq.cpow_const (complexQuad_mem_slitPlane hh t hz)
  have hnum : DifferentiableWithinAt ℂ
      (fun w : Fin 2 → ℂ ↦ -((3 * h : ℝ) : ℂ) * (w i - (t i : ℂ))) (stripDomain h) z := by
    fun_prop
  have hden : DifferentiableWithinAt ℂ
      (fun w : Fin 2 → ℂ ↦ (((2 * Real.pi : ℝ) : ℂ) * (complexQuad h t w) ^ ((5 : ℂ) / 2)))
      (stripDomain h) z :=
    hpow.const_mul _
  convert hnum.mul (hden.inv (complexKernelDenom_ne_zero hh t hz)) using 1
  ext w
  simp [complexKernelDx, div_eq_mul_inv]

private lemma differentiableOn_complexKernelDh {h : ℝ} (hh : 0 < h) (t : Plane) :
    DifferentiableOn ℂ (complexKernelDh h t) (stripDomain h) := by
  intro z hz
  have hq : DifferentiableWithinAt ℂ (complexQuad h t) (stripDomain h) z :=
    differentiableOn_complexQuad h t z hz
  have hpow : DifferentiableWithinAt ℂ
      (fun w : Fin 2 → ℂ ↦ (complexQuad h t w) ^ ((5 : ℂ) / 2)) (stripDomain h) z :=
    hq.cpow_const (complexQuad_mem_slitPlane hh t hz)
  have hnum : DifferentiableWithinAt ℂ
      (fun w : Fin 2 → ℂ ↦
        (w 0 - (t 0 : ℂ)) ^ 2 + (w 1 - (t 1 : ℂ)) ^ 2 - ((2 * h ^ 2 : ℝ) : ℂ))
      (stripDomain h) z := by
    fun_prop
  have hden : DifferentiableWithinAt ℂ
      (fun w : Fin 2 → ℂ ↦ (((2 * Real.pi : ℝ) : ℂ) * (complexQuad h t w) ^ ((5 : ℂ) / 2)))
      (stripDomain h) z :=
    hpow.const_mul _
  convert hnum.mul (hden.inv (complexKernelDenom_ne_zero hh t hz)) using 1
  ext w
  simp [complexKernelDh, div_eq_mul_inv]

private lemma norm_sub_ofReal_le {h : ℝ} (hh : 0 < h) (i : Fin 2) (t : Plane) {z : Fin 2 → ℂ}
    (hz : z ∈ stripDomain h) :
    ‖z i - (t i : ℂ)‖ ≤ 2 * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) := by
  have hre : |(z i - (t i : ℂ)).re| ≤ (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) := by
    have h1 : |(z i).re - t i| ≤ ‖realPartPlane z - t‖ := by
      have := PiLp.norm_apply_le (realPartPlane z - t) i
      simpa [realPartPlane, Real.norm_eq_abs] using this
    have h2 : ‖realPartPlane z - t‖ ≤ (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg h])
    simpa using h1.trans h2
  have him : |(z i - (t i : ℂ)).im| ≤ (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) := by
    have h1 : |(z i).im| ≤ h := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at *
      · linarith [hz.1, half_pos hh]
      · linarith [hz.2, half_pos hh]
    have h2 : h ≤ (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖realPartPlane z - t‖])
    simpa using h1.trans h2
  calc ‖z i - (t i : ℂ)‖
    _ ≤ |(z i - (t i : ℂ)).re| + |(z i - (t i : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) := by linarith

private lemma shifted_bracket_le {h : ℝ} (hh : 0 < h) (z₀ z : Fin 2 → ℂ)
    (hzball : z ∈ closedBall z₀ 1) (t : Plane) :
    ‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2 ≤
      (2 + 4 / h ^ 2) * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) := by
  have hdiff : ‖realPartPlane z₀ - realPartPlane z‖ ^ 2 ≤ 2 := by
    have hd : dist z z₀ ≤ 1 := mem_closedBall.mp hzball
    have hc (i : Fin 2) : |(z₀ i).re - (z i).re| ≤ 1 := by
      calc |(z₀ i).re - (z i).re|
        _ = |((z - z₀) i).re| := by rw [abs_sub_comm]; simp
        _ ≤ ‖(z - z₀) i‖ := Complex.abs_re_le_norm _
        _ ≤ ‖z - z₀‖ := norm_le_pi_norm (z - z₀) i
        _ ≤ 1 := by simpa [dist_eq_norm] using hd
    rw [norm_sq_plane_eq]
    have h0 : ((z₀ 0).re - (z 0).re) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hc 0)]
    have h1 : ((z₀ 1).re - (z 1).re) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hc 1)]
    simp only [PiLp.sub_apply, realPartPlane]
    linarith
  have htri : ‖realPartPlane z₀ - t‖ ^ 2 ≤
      2 * ‖realPartPlane z - t‖ ^ 2 + 2 * ‖realPartPlane z₀ - realPartPlane z‖ ^ 2 := by
    have hle : ‖realPartPlane z₀ - t‖ ≤
        ‖realPartPlane z - t‖ + ‖realPartPlane z₀ - realPartPlane z‖ := by
      rw [add_comm]
      simpa [sub_add_sub_cancel] using
        norm_add_le (realPartPlane z₀ - realPartPlane z) (realPartPlane z - t)
    have hsq_le : ‖realPartPlane z₀ - t‖ ^ 2 ≤
        (‖realPartPlane z - t‖ + ‖realPartPlane z₀ - realPartPlane z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [sq_nonneg (‖realPartPlane z - t‖ - ‖realPartPlane z₀ - realPartPlane z‖)]
  have hh2 : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
  have hmul : (2 + 4 / h ^ 2) * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) =
      2 * ‖realPartPlane z - t‖ ^ 2 + 4 + (4 / h ^ 2) * ‖realPartPlane z - t‖ ^ 2 + 2 * h ^ 2 := by
    field_simp [hh2]
    ring
  have hnn1 : 0 ≤ (4 / h ^ 2) * ‖realPartPlane z - t‖ ^ 2 := by positivity
  have hnn2 : 0 ≤ h ^ 2 := sq_nonneg h
  linarith

private lemma norm_complexKernelDx_le {h : ℝ} (hh : 0 < h) (i : Fin 2) (z₀ z : Fin 2 → ℂ)
    (hzball : z ∈ closedBall z₀ 1) (hz : z ∈ stripDomain h) (t : Plane) :
    ‖complexKernelDx h i t z‖ ≤
      ((3 * h / Real.pi) * (2 ^ ((5 : ℝ) / 2)) * (2 + 4 / h ^ 2) ^ (2 : ℝ)) *
        (‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq_norm : (‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2 ≤ ‖complexQuad h t z‖ :=
    (re_complexQuad_ge hh t hz).trans (Complex.re_le_norm _)
  have hpow_ge : ((‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2) ^ ((5 : ℝ) / 2) ≤
      ‖(complexQuad h t z) ^ ((5 : ℂ) / 2)‖ := by
    rw [show ((5 : ℂ) / 2) = (((5 : ℝ) / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (by positivity) hq_norm (by norm_num)
  have hden_ge : 2 * Real.pi * ((‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2) ^ ((5 : ℝ) / 2) ≤
      ‖((2 * Real.pi : ℝ) : ℂ) * (complexQuad h t z) ^ ((5 : ℂ) / 2)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
  have hnum_le : ‖-((3 * h : ℝ) : ℂ) * (z i - (t i : ℂ))‖ ≤
      6 * h * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 3 * h * ‖z i - (t i : ℂ)‖
      _ ≤ 3 * h * (2 * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2)) := by
          gcongr; exact norm_sub_ofReal_le hh i t hz
      _ = 6 * h * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) := by ring
  have hpos_r : 0 < ‖realPartPlane z - t‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh _
  have hpos_r0 : 0 < ‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh _
  have hcomp : (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) ≤
      (2 + 4 / h ^ 2) ^ (2 : ℝ) * (‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hpos_r.le, Real.rpow_neg hpos_r0.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hpos_r0 _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpos_r _), mul_comm]
    have hsb := shifted_bracket_le hh z₀ z hzball t
    have hpow := Real.rpow_le_rpow hpos_r0.le hsb (by norm_num : (0 : ℝ) ≤ 2)
    rwa [Real.mul_rpow (by positivity) hpos_r.le] at hpow
  rw [complexKernelDx, norm_div]
  calc ‖-((3 * h : ℝ) : ℂ) * (z i - (t i : ℂ))‖ /
        ‖((2 * Real.pi : ℝ) : ℂ) * (complexQuad h t z) ^ ((5 : ℂ) / 2)‖
    _ ≤ (6 * h * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2)) /
          (2 * Real.pi * ((‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2) ^ ((5 : ℝ) / 2)) := by
        gcongr
    _ = ((3 * h / Real.pi) * (2 ^ ((5 : ℝ) / 2))) *
          (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) := by
        rw [Real.div_rpow hpos_r.le (by norm_num),
          show (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2) =
            (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) *
              (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ (2 : ℝ) by
            rw [← Real.rpow_add hpos_r]; congr 1; norm_num,
          Real.rpow_neg hpos_r.le]
        have hhalf : (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) ≠ 0 :=
          (Real.rpow_pos_of_pos hpos_r _).ne'
        have h2ne : (2 : ℝ) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hhalf, h2ne, hpi.ne']
        norm_num
    _ ≤ ((3 * h / Real.pi) * (2 ^ ((5 : ℝ) / 2)) * (2 + 4 / h ^ 2) ^ (2 : ℝ)) *
          (‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) := by
        rw [mul_assoc ((3 * h / Real.pi) * (2 ^ ((5 : ℝ) / 2)))]
        exact mul_le_mul_of_nonneg_left hcomp
          (by positivity : 0 ≤ (3 * h / Real.pi) * 2 ^ ((5 : ℝ) / 2))

private lemma norm_complexKernelDh_le {h : ℝ} (hh : 0 < h) (z₀ z : Fin 2 → ℂ)
    (hzball : z ∈ closedBall z₀ 1) (hz : z ∈ stripDomain h) (t : Plane) :
    ‖complexKernelDh h t z‖ ≤
      ((5 / Real.pi) * (2 ^ ((5 : ℝ) / 2)) * (2 + 4 / h ^ 2) ^ ((3 : ℝ) / 2)) *
        (‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq_norm : (‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2 ≤ ‖complexQuad h t z‖ :=
    (re_complexQuad_ge hh t hz).trans (Complex.re_le_norm _)
  have hpow_ge : ((‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2) ^ ((5 : ℝ) / 2) ≤
      ‖(complexQuad h t z) ^ ((5 : ℂ) / 2)‖ := by
    rw [show ((5 : ℂ) / 2) = (((5 : ℝ) / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (by positivity) hq_norm (by norm_num)
  have hden_ge : 2 * Real.pi * ((‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2) ^ ((5 : ℝ) / 2) ≤
      ‖((2 * Real.pi : ℝ) : ℂ) * (complexQuad h t z) ^ ((5 : ℂ) / 2)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
  have hpos_r : 0 < ‖realPartPlane z - t‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh _
  have hpos_r0 : 0 < ‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh _
  have hsq_term (i : Fin 2) :
      ‖(z i - (t i : ℂ)) ^ 2‖ ≤ 4 * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) := by
    rw [norm_pow]
    calc ‖z i - (t i : ℂ)‖ ^ 2
      _ ≤ (2 * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_ofReal_le hh i t hz) 2
      _ = 4 * ((‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
      _ = 4 * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_r.le]
          norm_num
  have hnum_le : ‖(z 0 - (t 0 : ℂ)) ^ 2 + (z 1 - (t 1 : ℂ)) ^ 2 - ((2 * h ^ 2 : ℝ) : ℂ)‖ ≤
      10 * (‖realPartPlane z - t‖ ^ 2 + h ^ 2) := by
    have htri : ‖(z 0 - (t 0 : ℂ)) ^ 2 + (z 1 - (t 1 : ℂ)) ^ 2 - ((2 * h ^ 2 : ℝ) : ℂ)‖ ≤
        ‖(z 0 - (t 0 : ℂ)) ^ 2‖ + ‖(z 1 - (t 1 : ℂ)) ^ 2‖ + ‖((2 * h ^ 2 : ℝ) : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at htri
    linarith [hsq_term 0, hsq_term 1, sq_nonneg ‖realPartPlane z - t‖]
  have hcomp : (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) ≤
      (2 + 4 / h ^ 2) ^ ((3 : ℝ) / 2) *
        (‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hpos_r.le, Real.rpow_neg hpos_r0.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hpos_r0 _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpos_r _), mul_comm]
    have hsb := shifted_bracket_le hh z₀ z hzball t
    have hpow := Real.rpow_le_rpow hpos_r0.le hsb (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [Real.mul_rpow (by positivity) hpos_r.le] at hpow
  rw [complexKernelDh, norm_div]
  calc ‖(z 0 - (t 0 : ℂ)) ^ 2 + (z 1 - (t 1 : ℂ)) ^ 2 - ((2 * h ^ 2 : ℝ) : ℂ)‖ /
        ‖((2 * Real.pi : ℝ) : ℂ) * (complexQuad h t z) ^ ((5 : ℂ) / 2)‖
    _ ≤ (10 * (‖realPartPlane z - t‖ ^ 2 + h ^ 2)) /
          (2 * Real.pi * ((‖realPartPlane z - t‖ ^ 2 + h ^ 2) / 2) ^ ((5 : ℝ) / 2)) := by
        gcongr
    _ = ((5 / Real.pi) * (2 ^ ((5 : ℝ) / 2))) *
          (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [Real.div_rpow hpos_r.le (by norm_num),
          show (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2) =
            (‖realPartPlane z - t‖ ^ 2 + h ^ 2) *
              (‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2) by
            rw [← Real.rpow_one_add' hpos_r.le (by norm_num)]; congr 1; norm_num,
          neg_div, Real.rpow_neg hpos_r.le]
        have hne : ‖realPartPlane z - t‖ ^ 2 + h ^ 2 ≠ 0 := hpos_r.ne'
        have h2ne : (2 : ℝ) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hne, h2ne, hpi.ne']
        norm_num
    _ ≤ ((5 / Real.pi) * (2 ^ ((5 : ℝ) / 2)) * (2 + 4 / h ^ 2) ^ ((3 : ℝ) / 2)) *
          (‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [mul_assoc ((5 / Real.pi) * (2 ^ ((5 : ℝ) / 2)))]
        exact mul_le_mul_of_nonneg_left hcomp
          (by positivity : 0 ≤ (5 / Real.pi) * 2 ^ ((5 : ℝ) / 2))

private lemma complexKernelDx_embedPlane {h : ℝ} (hh : 0 < h) (i : Fin 2) (t x : Plane) :
    complexKernelDx h i t (embedPlane x) = (poissonKernelDx h i (x - t) : ℂ) := by
  have hpos : 0 < ‖x - t‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh _
  have hquad : complexQuad h t (embedPlane x) = ((‖x - t‖ ^ 2 + h ^ 2 : ℝ) : ℂ) := by
    rw [norm_sq_plane_eq]
    simp [complexQuad, embedPlane, sq]
  rw [complexKernelDx, hquad, show ((5 : ℂ) / 2) = (((5 : ℝ) / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow hpos.le, poissonKernelDx_def]
  simp only [embedPlane, PiLp.sub_apply]
  push_cast
  ring

private lemma complexKernelDh_embedPlane {h : ℝ} (hh : 0 < h) (t x : Plane) :
    complexKernelDh h t (embedPlane x) = (poissonKernelDh h (x - t) : ℂ) := by
  have hpos : 0 < ‖x - t‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh _
  have hquad : complexQuad h t (embedPlane x) = ((‖x - t‖ ^ 2 + h ^ 2 : ℝ) : ℂ) := by
    rw [norm_sq_plane_eq]
    simp [complexQuad, embedPlane, sq]
  have hnum : (embedPlane x 0 - (t 0 : ℂ)) ^ 2 + (embedPlane x 1 - (t 1 : ℂ)) ^ 2 -
      ((2 * h ^ 2 : ℝ) : ℂ) = ((‖x - t‖ ^ 2 - 2 * h ^ 2 : ℝ) : ℂ) := by
    rw [norm_sq_plane_eq]
    simp only [embedPlane, PiLp.sub_apply]
    push_cast
    ring
  rw [complexKernelDh, hquad, hnum, show ((5 : ℂ) / 2) = (((5 : ℝ) / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow hpos.le, poissonKernelDh_def]
  push_cast
  ring

private lemma analyticOnNhd_embedPlane :
    AnalyticOnNhd ℝ embedPlane Set.univ := by
  let L : Plane →L[ℝ] (Fin 2 → ℂ) :=
    { toFun := embedPlane
      map_add' := fun x y ↦ by ext i; simp [embedPlane]
      map_smul' := fun c x ↦ by ext i; simp [embedPlane]
      cont := by
        refine continuous_pi fun i ↦ ?_
        exact Complex.continuous_ofReal.comp
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : Plane →L[ℝ] ℝ).continuous }
  exact L.analyticOnNhd Set.univ

private lemma continuous_complexKernelDx_param {h : ℝ} (hh : 0 < h) (i : Fin 2)
    {z : Fin 2 → ℂ} (hz : z ∈ stripDomain h) :
    Continuous fun t : Plane ↦ complexKernelDx h i t z := by
  have hq_cont : Continuous fun t : Plane ↦ complexQuad h t z := by
    unfold complexQuad
    fun_prop
  have hpow_cont : Continuous fun t : Plane ↦ (complexQuad h t z) ^ ((5 : ℂ) / 2) :=
    continuousOn_univ.mp
      (hq_cont.continuousOn.cpow_const fun t _ ↦ complexQuad_mem_slitPlane hh t hz)
  unfold complexKernelDx
  exact (by fun_prop : Continuous fun t : Plane ↦ -((3 * h : ℝ) : ℂ) * (z i - (t i : ℂ))).div
    (continuous_const.mul hpow_cont) (fun t ↦ complexKernelDenom_ne_zero hh t hz)

private lemma continuous_complexKernelDh_param {h : ℝ} (hh : 0 < h)
    {z : Fin 2 → ℂ} (hz : z ∈ stripDomain h) :
    Continuous fun t : Plane ↦ complexKernelDh h t z := by
  have hq_cont : Continuous fun t : Plane ↦ complexQuad h t z := by
    unfold complexQuad
    fun_prop
  have hpow_cont : Continuous fun t : Plane ↦ (complexQuad h t z) ^ ((5 : ℂ) / 2) :=
    continuousOn_univ.mp
      (hq_cont.continuousOn.cpow_const fun t _ ↦ complexQuad_mem_slitPlane hh t hz)
  unfold complexKernelDh
  exact (by fun_prop : Continuous fun t : Plane ↦
      (z 0 - (t 0 : ℂ)) ^ 2 + (z 1 - (t 1 : ℂ)) ^ 2 - ((2 * h ^ 2 : ℝ) : ℂ)).div
    (continuous_const.mul hpow_cont) (fun t ↦ complexKernelDenom_ne_zero hh t hz)

private lemma analyticOnNhd_integral_kernelDx {h : ℝ} (hh : 0 < h) (i : Fin 2)
    {M : Plane → ℝ} (hM : MemLp M 2 volume) :
    AnalyticOnNhd ℝ (fun x : Plane ↦ ∫ t, poissonKernelDx h i (x - t) * M t) Set.univ := by
  let F : Plane → (Fin 2 → ℂ) → ℂ := fun t z ↦ complexKernelDx h i t z * (M t : ℂ)
  set C : ℝ := (3 * h / Real.pi) * (2 ^ ((5 : ℝ) / 2)) * (2 + 4 / h ^ 2) ^ (2 : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have h_holo_int : AnalyticOnNhd ℂ (fun z ↦ ∫ t, F t z) (stripDomain h) := by
    refine Complex.analyticOnNhd_integral_of_norm_le (isOpen_stripDomain h)
      (fun z hz ↦ ?_)
      (.of_forall fun t ↦ (differentiableOn_complexKernelDx hh i t).mul_const _)
      (fun z₀ _ ↦ ?_)
    · have hdom : Integrable
          (fun t : Plane ↦ C * ((‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) * ‖M t‖)) volume :=
        (integrable_bracket_inv_sq_mul hh (realPartPlane z) hM).const_mul C
      have hmeas : AEStronglyMeasurable (fun t ↦ F t z) volume :=
        (continuous_complexKernelDx_param hh i hz).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hM.aestronglyMeasurable)
      refine hdom.mono' hmeas (.of_forall fun t ↦ ?_)
      beta_reduce
      rw [norm_mul, Complex.norm_real, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (norm_complexKernelDx_le hh i z z (mem_closedBall_self zero_le_one) hz t) (norm_nonneg _)
    · refine ⟨1, zero_lt_one,
        ∫ t, C * ((‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) * ‖M t‖), fun z hz ↦ ?_⟩
      have hdom : Integrable
          (fun t : Plane ↦ C * ((‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) * ‖M t‖)) volume :=
        (integrable_bracket_inv_sq_mul hh (realPartPlane z₀) hM).const_mul C
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom (.of_forall fun t ↦ ?_)
      beta_reduce
      rw [norm_mul, Complex.norm_real, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (norm_complexKernelDx_le hh i z₀ z hz.1 hz.2 t) (norm_nonneg _)
  have h_real_int : AnalyticOnNhd ℝ (fun x : Plane ↦ ∫ t, F t (embedPlane x)) Set.univ := by
    intro x _
    have h1 : AnalyticAt ℂ (fun z ↦ ∫ t, F t z) (embedPlane x) :=
      h_holo_int (embedPlane x) (embedPlane_mem_stripDomain hh x)
    exact (h1.restrictScalars).comp (analyticOnNhd_embedPlane x (Set.mem_univ x))
  have h_eq : (fun x : Plane ↦ ∫ t, poissonKernelDx h i (x - t) * M t) =
      fun x : Plane ↦ Complex.reCLM (∫ t, F t (embedPlane x)) := by
    ext x
    have hpt : (fun t : Plane ↦ F t (embedPlane x)) =
        fun t : Plane ↦ Complex.ofRealCLM (poissonKernelDx h i (x - t) * M t) := by
      ext t
      simp only [F, complexKernelDx_embedPlane hh i t x, Complex.ofRealCLM_apply,
        Complex.ofReal_mul]
    rw [hpt,
      Complex.ofRealCLM.integral_comp_comm (integrable_poissonKernelDx_mul_of_memLp hh i hM x)]
    simp [Complex.reCLM_apply]
  rw [h_eq]
  intro x _
  exact (Complex.reCLM.analyticAt _).comp (h_real_int x (Set.mem_univ x))

private lemma analyticOnNhd_integral_kernelDh {h : ℝ} (hh : 0 < h)
    {M : Plane → ℝ} (hM : MemLp M 2 volume) :
    AnalyticOnNhd ℝ (fun x : Plane ↦ ∫ t, poissonKernelDh h (x - t) * M t) Set.univ := by
  let F : Plane → (Fin 2 → ℂ) → ℂ := fun t z ↦ complexKernelDh h t z * (M t : ℂ)
  set C : ℝ := (5 / Real.pi) * (2 ^ ((5 : ℝ) / 2)) * (2 + 4 / h ^ 2) ^ ((3 : ℝ) / 2)
  have hC_nn : 0 ≤ C := by positivity
  have h_holo_int : AnalyticOnNhd ℂ (fun z ↦ ∫ t, F t z) (stripDomain h) := by
    refine Complex.analyticOnNhd_integral_of_norm_le (isOpen_stripDomain h)
      (fun z hz ↦ ?_)
      (.of_forall fun t ↦ (differentiableOn_complexKernelDh hh t).mul_const _)
      (fun z₀ _ ↦ ?_)
    · have hdom : Integrable
          (fun t : Plane ↦ C * ((‖realPartPlane z - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) * ‖M t‖))
          volume :=
        (integrable_bracket_inv_three_halves_mul hh (realPartPlane z) hM).const_mul C
      have hmeas : AEStronglyMeasurable (fun t ↦ F t z) volume :=
        (continuous_complexKernelDh_param hh hz).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hM.aestronglyMeasurable)
      refine hdom.mono' hmeas (.of_forall fun t ↦ ?_)
      beta_reduce
      rw [norm_mul, Complex.norm_real, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (norm_complexKernelDh_le hh z z (mem_closedBall_self zero_le_one) hz t) (norm_nonneg _)
    · refine ⟨1, zero_lt_one,
        ∫ t, C * ((‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) * ‖M t‖), fun z hz ↦ ?_⟩
      have hdom : Integrable
          (fun t : Plane ↦ C * ((‖realPartPlane z₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) * ‖M t‖))
          volume :=
        (integrable_bracket_inv_three_halves_mul hh (realPartPlane z₀) hM).const_mul C
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom (.of_forall fun t ↦ ?_)
      beta_reduce
      rw [norm_mul, Complex.norm_real, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (norm_complexKernelDh_le hh z₀ z hz.1 hz.2 t) (norm_nonneg _)
  have h_real_int : AnalyticOnNhd ℝ (fun x : Plane ↦ ∫ t, F t (embedPlane x)) Set.univ := by
    intro x _
    have h1 : AnalyticAt ℂ (fun z ↦ ∫ t, F t z) (embedPlane x) :=
      h_holo_int (embedPlane x) (embedPlane_mem_stripDomain hh x)
    exact (h1.restrictScalars).comp (analyticOnNhd_embedPlane x (Set.mem_univ x))
  have h_eq : (fun x : Plane ↦ ∫ t, poissonKernelDh h (x - t) * M t) =
      fun x : Plane ↦ Complex.reCLM (∫ t, F t (embedPlane x)) := by
    ext x
    have hpt : (fun t : Plane ↦ F t (embedPlane x)) =
        fun t : Plane ↦ Complex.ofRealCLM (poissonKernelDh h (x - t) * M t) := by
      ext t
      simp only [F, complexKernelDh_embedPlane hh t x, Complex.ofRealCLM_apply,
        Complex.ofReal_mul]
    rw [hpt, Complex.ofRealCLM.integral_comp_comm (integrable_poissonKernelDh_mul_of_memLp hh hM x)]
    simp [Complex.reCLM_apply]
  rw [h_eq]
  intro x _
  exact (Complex.reCLM.analyticAt _).comp (h_real_int x (Set.mem_univ x))

/-- Real-analyticity of `x ↦ forwardB3Univ h M₁ M₂ M₃ x` on `ℝ²` for `M₁, M₂, M₃ ∈ L²(ℝ²)`. -/
theorem analyticOnNhd_forwardB3Univ {h : ℝ} (hh : 0 < h) {M₁ M₂ M₃ : Plane → ℝ}
    (hM₁ : MemLp M₁ 2 volume) (hM₂ : MemLp M₂ 2 volume) (hM₃ : MemLp M₃ 2 volume) :
    AnalyticOnNhd ℝ (forwardB3Univ h M₁ M₂ M₃) Set.univ := by
  have hfun : forwardB3Univ h M₁ M₂ M₃ =
      fun x : Plane ↦ -(1 / 2) * (∫ t, poissonKernelDx h 0 (x - t) * M₁ t) -
        (1 / 2) * (∫ t, poissonKernelDx h 1 (x - t) * M₂ t) -
        (1 / 2) * (∫ t, poissonKernelDh h (x - t) * M₃ t) := by
    ext x
    rw [forwardB3Univ_eq]
  rw [hfun]
  intro x hx
  have h1 := (analyticAt_const (v := -(1 / 2 : ℝ))).mul
    (analyticOnNhd_integral_kernelDx hh 0 hM₁ x hx)
  have h2 := (analyticAt_const (v := (1 / 2 : ℝ))).mul
    (analyticOnNhd_integral_kernelDx hh 1 hM₂ x hx)
  have h3 := (analyticAt_const (v := (1 / 2 : ℝ))).mul
    (analyticOnNhd_integral_kernelDh hh hM₃ x hx)
  exact (h1.sub h2).sub h3

/-- Unique continuation on `ℝ²` for `forwardB3Univ` agreeing on a nonempty open set `Q ⊆ ℝ²`. -/
theorem eqOn_univ_of_forwardB3Univ_eqOn {h : ℝ} (hh : 0 < h) {Q : Set Plane} (hQ : IsOpen Q)
    (hQne : Q.Nonempty) {M₁ M₂ M₃ M₁' M₂' M₃' : Plane → ℝ}
    (hM₁ : MemLp M₁ 2 volume) (hM₂ : MemLp M₂ 2 volume) (hM₃ : MemLp M₃ 2 volume)
    (hM₁' : MemLp M₁' 2 volume) (hM₂' : MemLp M₂' 2 volume) (hM₃' : MemLp M₃' 2 volume)
    (heq : Set.EqOn (forwardB3Univ h M₁ M₂ M₃) (forwardB3Univ h M₁' M₂' M₃') Q) :
    ∀ x : Plane, forwardB3Univ h M₁ M₂ M₃ x = forwardB3Univ h M₁' M₂' M₃' x := by
  obtain ⟨x₀, hx₀⟩ := hQne
  have hev : forwardB3Univ h M₁ M₂ M₃ =ᶠ[𝓝 x₀] forwardB3Univ h M₁' M₂' M₃' :=
    Filter.eventuallyEq_of_mem (hQ.mem_nhds hx₀) heq
  exact fun x ↦ (analyticOnNhd_forwardB3Univ hh hM₁ hM₂ hM₃).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_forwardB3Univ hh hM₁' hM₂' hM₃') isPreconnected_univ (Set.mem_univ x₀) hev
    (Set.mem_univ x)

/-- Unique continuation on `ℝ²` for `forwardB3 h Q` with magnetizations supported in `Q`. -/
theorem eqOn_univ_of_forwardB3_eqOn {h : ℝ} (hh : 0 < h) {Q : Set Plane} (hQ : IsOpen Q)
    (hQne : Q.Nonempty) {M₁ M₂ M₃ M₁' M₂' M₃' : Plane → ℝ}
    (hM₁ : MemLp M₁ 2 volume) (hM₂ : MemLp M₂ 2 volume) (hM₃ : MemLp M₃ 2 volume)
    (hM₁' : MemLp M₁' 2 volume) (hM₂' : MemLp M₂' 2 volume) (hM₃' : MemLp M₃' 2 volume)
    (hs₁ : Function.support M₁ ⊆ Q) (hs₂ : Function.support M₂ ⊆ Q) (hs₃ : Function.support M₃ ⊆ Q)
    (hs₁' : Function.support M₁' ⊆ Q) (hs₂' : Function.support M₂' ⊆ Q)
    (hs₃' : Function.support M₃' ⊆ Q)
    (heq : Set.EqOn (forwardB3 h Q M₁ M₂ M₃) (forwardB3 h Q M₁' M₂' M₃') Q) :
    ∀ x : Plane, forwardB3 h Q M₁ M₂ M₃ x = forwardB3 h Q M₁' M₂' M₃' x := by
  have heq' : Set.EqOn (forwardB3Univ h M₁ M₂ M₃) (forwardB3Univ h M₁' M₂' M₃') Q := by
    intro x hx
    rw [← forwardB3_eq_forwardB3Univ hs₁ hs₂ hs₃ x, ← forwardB3_eq_forwardB3Univ hs₁' hs₂' hs₃' x]
    exact heq hx
  intro x
  rw [forwardB3_eq_forwardB3Univ hs₁ hs₂ hs₃ x, forwardB3_eq_forwardB3Univ hs₁' hs₂' hs₃' x]
  exact eqOn_univ_of_forwardB3Univ_eqOn hh hQ hQne hM₁ hM₂ hM₃ hM₁' hM₂' hM₃' heq' x

end Papers.arxiv_2411_09331
