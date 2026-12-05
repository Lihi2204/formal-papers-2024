

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Haruyama, Hiroyuki Takamura, "Blow-up
   of classical solutions of quasilinear wave equations in one space dimension",
   arXiv:2404.06274v2, https://arxiv.org/abs/2404.06274v2, DOI:
   https://doi.org/10.1016/j.nonrwa.2024.104212. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.Duhamel
public import Papers.arxiv_2404_06274.WavePrelims

import PaperLib.MeasureTheory.Integral.HolderEquality
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Blow-Up of Classical Solutions to the Time-Derivative Quasilinear Wave Equation

This module formalizes Section 4 (and the corresponding time-derivative blow-up theorem) of
Yuki Haruyama and Hiroyuki Takamura, *Blow-up of classical solutions of quasilinear wave equations
in one space dimension* (`main.tex`).

Given a classical `C²` solution `v : ℝ → ℝ → ℝ` on `ℝ × [0, T)` of the time-derivative
quasilinear Cauchy problem

`v_{tt} - v_{xx} = A |v_t|^{p - 2} v_t v_{tt}` in `ℝ × (0, T)`,
`v(x, 0) = ε f(x)`, `v_t(x, 0) = ε g(x)` for `x ∈ ℝ`,

with `p > 1`, `A > 0`, and compactly supported nonnegative initial data `(f, g) ∈ C_0^2 × C_0^1`
satisfying `f ≠ 0 ∨ g ≠ 0`, we pass to the time antiderivative
`u(x, t) = ∫ s in (0 : ℝ)..t, v x s`, prove its `C²` regularity up to `t = 0`, establish its
finite-propagation support bound and inhomogeneous Duhamel representation, integrate by parts along
the diagonal `t = x + σ` and apply Hölder's inequality to obtain a superlinear Volterra power
inequality, and deduce the lifespan upper bound `T ≤ C ε^{-(p - 1)}` for `0 < ε ≤ ε₀`.

## Main declarations

- `Papers.arxiv_2404_06274.timeAntideriv`, `Papers.arxiv_2404_06274.timeAntideriv_def`,
  `Papers.arxiv_2404_06274.timeAntideriv_zero_time`,
  `Papers.arxiv_2404_06274.contDiffOn_timeAntideriv`:
  definition and `C²` regularity of the time antiderivative up to `t = 0`.
- `Papers.arxiv_2404_06274.vtW`, `Papers.arxiv_2404_06274.vtW_def`,
  `Papers.arxiv_2404_06274.IsTimeDerivWaveSolOn.eq_zero_of_abs_ge`,
  `Papers.arxiv_2404_06274.timeAntideriv_eq_zero_of_abs_ge`:
  within-domain time derivative and closed light-cone vanishing.
- `Papers.arxiv_2404_06274.timeAntideriv_initial_vel`,
  `Papers.arxiv_2404_06274.deriv_deriv_timeAntideriv_sub_eq`,
  `Papers.arxiv_2404_06274.timeAntideriv_eq_dAlembert_add_waveDuhamel`:
  inhomogeneous wave equation and Duhamel representation for `timeAntideriv`.
- `Papers.arxiv_2404_06274.mul_sub_rpow_ge_half`, `Papers.arxiv_2404_06274.section4F`,
  `Papers.arxiv_2404_06274.section4F_pos`, `Papers.arxiv_2404_06274.waveDuhamel_triangle_le`,
  `Papers.arxiv_2404_06274.waveDuhamel_lower_left_triangle_le`,
  `Papers.arxiv_2404_06274.timeAntideriv_diag_abs_rpow_le`:
  small-amplitude lower bound, triangular Duhamel monotonicity, and IBP + Hölder estimate.
- `Papers.arxiv_2404_06274.blowup_volterra_power_bound`:
  superlinear Volterra power comparison blow-up lemma.
- `Papers.arxiv_2404_06274.not_exists_timeDerivWaveSolOn_of_blowup`:
  upper bound on existence time `T` for `IsTimeDerivWaveSolOn`.

## Source correspondence

- `\label{u2}`: `timeAntideriv`, `timeAntideriv_def`, `timeAntideriv_zero_time`,
  `contDiffOn_timeAntideriv`.
- `\label{supp_u2}`: `IsTimeDerivWaveSolOn.eq_zero_of_abs_ge`,
  `timeAntideriv_eq_zero_of_abs_ge`.
- `\label{eq:u2}`: `timeAntideriv_initial_vel`, `deriv_deriv_timeAntideriv_sub_eq`.
- `\label{eq:integral_t}`: `timeAntideriv_eq_dAlembert_add_waveDuhamel`.
- `\label{smallness}`, `\label{positive3}`: `mul_sub_rpow_ge_half`.
- `\label{direction}`, `\label{ineq:U}`: `section4F`, `section4F_pos`,
  `waveDuhamel_triangle_le`, `waveDuhamel_lower_left_triangle_le`,
  `timeAntideriv_diag_abs_rpow_le`.
- `\label{comparison}`: `blowup_volterra_power_bound`.
- `\label{thm:t-derivative}`: `not_exists_timeDerivWaveSolOn_of_blowup`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_06274

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval intervalIntegral

/-! ### 1. Time Antiderivative and `C²` Regularity up to `t = 0` -/

section TimeAntideriv

/-- Time antiderivative `u(x, t) = ∫ s in (0 : ℝ)..t, v x s` of a space-time function `v`. -/
def timeAntideriv (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, v x s

/-- Definitional unfolding of `timeAntideriv`. -/
theorem timeAntideriv_def (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeAntideriv v x t = ∫ s in (0 : ℝ)..t, v x s := rfl

/-- At `t = 0`, `timeAntideriv v x 0 = 0`. -/
@[simp]
theorem timeAntideriv_zero_time (v : ℝ → ℝ → ℝ) (x : ℝ) :
    timeAntideriv v x 0 = 0 := by
  simp [timeAntideriv_def]

/-- First-order within-domain time derivative of `v` on `Set.univ ×ˢ Set.Ico 0 T`. -/
def vtW (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) (x, t) (0, 1)

/-- Definitional unfolding of `vtW`. -/
theorem vtW_def (v : ℝ → ℝ → ℝ) (T x t : ℝ) :
    vtW v T x t =
      fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) (x, t) (0, 1) := rfl

private def vxW (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) (x, t) (1, 0)

private def vxxW (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (Set.univ ×ˢ Set.Ico 0 T) (x, t) (1, 0) (1, 0)

private def vttW (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (Set.univ ×ˢ Set.Ico 0 T) (x, t) (0, 1) (0, 1)

/-- `timeAntideriv` (in time-first order `(t, x)`) is `C²` on `Set.Ico 0 T ×ˢ Set.univ` whenever
`v` is `C²` on `Set.univ ×ˢ Set.Ico 0 T`. -/
theorem contDiffOn_timeAntideriv {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T)) :
    ContDiffOn ℝ 2 (Function.uncurry (fun t x ↦ timeAntideriv v x t))
      (Set.Ico 0 T ×ˢ Set.univ) := by
  let s : Set (ℝ × ℝ) := Set.Ico 0 T ×ˢ Set.univ
  let W : Set ((ℝ × ℝ) × ℝ) := s ×ˢ Set.Icc (0 : ℝ) 1
  have hs : Convex ℝ s := (convex_Ico 0 T).prod convex_univ
  have hsu : UniqueDiffOn ℝ s := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hW : UniqueDiffOn ℝ W := hsu.prod (uniqueDiffOn_Icc zero_lt_one)
  have hcomp_cd : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2, q.2 * q.1.1)) := by fun_prop
  have hF : ContDiffOn ℝ (2 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Function.uncurry v (q.1.2, q.2 * q.1.1)) W := by
    refine hv.comp hcomp_cd.contDiffOn ?_
    rintro ⟨⟨t, x⟩, θ⟩ ⟨⟨ht, _⟩, hθ⟩
    exact ⟨mem_univ _, mul_nonneg hθ.1 ht.1, (mul_le_of_le_one_left ht.1 hθ.2).trans_lt ht.2⟩
  have hcpt : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have hμ_fin : μ Set.univ < ⊤ := by
    have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective hemb.measurableSet_image'
      volume MeasurableSet.univ, Subtype.coe_image_univ]
    exact measure_Icc_lt_top
  have hfin : IsFiniteMeasure μ := ⟨hμ_fin⟩
  have hg_int : Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) μ := integrable_const (1 : ℝ)
  have hint_cd : ContDiffOn ℝ (2 : ℕ∞)
      (fun p : ℝ × ℝ ↦ ∫ θ : Set.Icc (0 : ℝ) 1, (1 : ℝ) • v p.2 (θ.1 * p.1) ∂μ) s :=
    hs.contDiffOn_integral_smul_of_contDiffOn hg_int continuous_subtype_val hsu hW hF
      (fun _ hx θ ↦ ⟨hx, θ.2⟩)
  have hmul_cd : ContDiffOn ℝ 2
      (fun p : ℝ × ℝ ↦ p.1 * ∫ θ : Set.Icc (0 : ℝ) 1, (1 : ℝ) • v p.2 (θ.1 * p.1) ∂μ) s :=
    contDiffOn_fst.mul hint_cd
  refine hmul_cd.congr ?_
  rintro ⟨t, x⟩ ⟨_, _⟩
  simp only [Function.uncurry_apply_pair, smul_eq_mul, one_mul, timeAntideriv_def]
  rw [MeasureTheory.integral_subtype_comap measurableSet_Icc (fun θ : ℝ ↦ v x (θ * t)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [smul_eq_mul, zero_mul, one_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun r ↦ v x r) t).symm

end TimeAntideriv

/-! ### 2. Within-Domain Derivatives, Closed Cone Vanishing, and Duhamel Representation -/

section DerivativesAndDuhamel

private lemma uniqueDiffOn_univ_prod_Ico (T : ℝ) :
    UniqueDiffOn ℝ ((Set.univ : Set ℝ) ×ˢ Set.Ico 0 T) :=
  (uniqueDiffOn_univ : UniqueDiffOn ℝ (Set.univ : Set ℝ)).prod (uniqueDiffOn_Ico 0 T)

private lemma continuousOn_derivsW {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T)) :
    ContinuousOn (Function.uncurry (vxW v T)) (Set.univ ×ˢ Set.Ico 0 T) ∧
      ContinuousOn (Function.uncurry (vtW v T)) (Set.univ ×ˢ Set.Ico 0 T) ∧
      ContinuousOn (Function.uncurry (vxxW v T)) (Set.univ ×ˢ Set.Ico 0 T) ∧
      ContinuousOn (Function.uncurry (vttW v T)) (Set.univ ×ˢ Set.Ico 0 T) := by
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ico 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ_prod_Ico T
  have hD1 : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry v) S) S :=
    hv.fderivWithin hS (by norm_num)
  have hD1_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry v) S) S := hD1.continuousOn
  have hD2_cont : ContinuousOn
      (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry v) S) S) S :=
    hD1.continuousOn_fderivWithin hS le_rfl
  refine ⟨hD1_cont.clm_apply continuousOn_const, hD1_cont.clm_apply continuousOn_const, ?_, ?_⟩
  · exact (hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  · exact (hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const

private lemma hasDerivAt_space_vxW_vxxW {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ v y s) (vxW v T x s) x ∧
      HasDerivAt (fun y ↦ vxW v T y s) (vxxW v T x s) x := by
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ico 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ_prod_Ico T
  have hD1 : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry v) S) S :=
    hv.fderivWithin hS (by norm_num)
  have hV_diff : HasFDerivWithinAt (Function.uncurry v)
      (fderivWithin ℝ (Function.uncurry v) S (x, s)) S (x, s) :=
    (hv.differentiableOn (by norm_num) (x, s) ⟨mem_univ x, hs⟩).hasFDerivWithinAt
  have hD1_diff : HasFDerivWithinAt (fderivWithin ℝ (Function.uncurry v) S)
      (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry v) S) S (x, s)) S (x, s) :=
    (hD1.differentiableOn one_ne_zero (x, s) ⟨mem_univ x, hs⟩).hasFDerivWithinAt
  have hline : HasDerivAt (fun y : ℝ ↦ (y, s)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x s)
  have h1 := hV_diff.comp_hasDerivWithinAt x (hline.hasDerivWithinAt (s := Set.univ))
    (fun y _ ↦ show (y, s) ∈ S from ⟨mem_univ y, hs⟩)
  have h2 := hD1_diff.comp_hasDerivWithinAt x (hline.hasDerivWithinAt (s := Set.univ))
    (fun y _ ↦ show (y, s) ∈ S from ⟨mem_univ y, hs⟩)
  refine ⟨hasDerivWithinAt_univ.mp h1, ?_⟩
  exact ((hasDerivWithinAt_univ.mp h2).clm_apply
    (hasDerivAt_const x ((1 : ℝ), (0 : ℝ)))).congr_deriv (by simp [vxxW, S])

private lemma hasDerivWithinAt_time_vtW_vttW {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (v x) (vtW v T x t) (Set.Ico 0 T) t ∧
      HasDerivWithinAt (fun s ↦ vtW v T x s) (vttW v T x t) (Set.Ico 0 T) t := by
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ico 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ_prod_Ico T
  have hD1 : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry v) S) S :=
    hv.fderivWithin hS (by norm_num)
  have hV_diff : HasFDerivWithinAt (Function.uncurry v)
      (fderivWithin ℝ (Function.uncurry v) S (x, t)) S (x, t) :=
    (hv.differentiableOn (by norm_num) (x, t) ⟨mem_univ x, ht⟩).hasFDerivWithinAt
  have hD1_diff : HasFDerivWithinAt (fderivWithin ℝ (Function.uncurry v) S)
      (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry v) S) S (x, t)) S (x, t) :=
    (hD1.differentiableOn one_ne_zero (x, t) ⟨mem_univ x, ht⟩).hasFDerivWithinAt
  have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have h1 := hV_diff.comp_hasDerivWithinAt t hline.hasDerivWithinAt
    (fun s hs ↦ show (x, s) ∈ S from ⟨mem_univ x, hs⟩)
  have h2 := hD1_diff.comp_hasDerivWithinAt t hline.hasDerivWithinAt
    (fun s hs ↦ show (x, s) ∈ S from ⟨mem_univ x, hs⟩)
  refine ⟨h1, ?_⟩
  exact (h2.clm_apply (hasDerivAt_const t ((0 : ℝ), (1 : ℝ))).hasDerivWithinAt).congr_deriv
    (by simp [vttW, S])

private lemma vtW_zero_eq {v : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T)) (x : ℝ) :
    vtW v T x 0 = derivWithin (v x) (Set.Ici 0) 0 := by
  have hd := (hasDerivWithinAt_time_vtW_vttW hv x ⟨le_rfl, hT⟩).1
  have hmem : Set.Ico 0 T ∈ 𝓝[Set.Ici 0] (0 : ℝ) := by
    rw [← Ici_inter_Iio]
    exact inter_mem_nhdsWithin (Set.Ici 0) (isOpen_Iio.mem_nhds hT)
  exact ((hd.mono_of_mem_nhdsWithin hmem).derivWithin (uniqueDiffWithinAt_Ici 0)).symm

private lemma derivs_eq_of_mem_Ioo {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    {s : ℝ} (hs : s ∈ Set.Ioo 0 T) (x : ℝ) :
    deriv (v x) s = vtW v T x s ∧
      deriv (fun r ↦ deriv (v x) r) s = vttW v T x s ∧
      deriv (deriv (fun y ↦ v y s)) x = vxxW v T x s := by
  have hIco_nhds : Set.Ico 0 T ∈ 𝓝 s :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Set.Ioo_subset_Ico_self
  obtain ⟨hvt, hvtt⟩ := hasDerivWithinAt_time_vtW_vttW hv x (Set.Ioo_subset_Ico_self hs)
  have hvt_at : HasDerivAt (v x) (vtW v T x s) s := hvt.hasDerivAt hIco_nhds
  have hvtt_at : HasDerivAt (fun r ↦ vtW v T x r) (vttW v T x s) s := hvtt.hasDerivAt hIco_nhds
  have hev : deriv (v x) =ᶠ[𝓝 s] fun r ↦ vtW v T x r := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    have hIco_r : Set.Ico 0 T ∈ 𝓝 r :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Set.Ioo_subset_Ico_self
    exact ((hasDerivWithinAt_time_vtW_vttW hv x (Set.Ioo_subset_Ico_self hr)).1.hasDerivAt
      hIco_r).deriv
  have hderiv_x : deriv (fun y ↦ v y s) = fun y ↦ vxW v T y s :=
    funext fun y ↦ (hasDerivAt_space_vxW_vxxW hv (Set.Ioo_subset_Ico_self hs) y).1.deriv
  refine ⟨hvt_at.deriv, ?_, ?_⟩
  · rw [hev.deriv_eq, hvtt_at.deriv]
  · rw [hderiv_x]
    exact (hasDerivAt_space_vxW_vxxW hv (Set.Ioo_subset_Ico_self hs) x).2.deriv

/-- Closed light-cone vanishing for `IsTimeDerivWaveSolOn`: if `f₀, g₀` vanish for `|y| > σ`,
then `v x t = 0` whenever `t ∈ [0, T)` and `t + σ ≤ |x|`. -/
theorem IsTimeDerivWaveSolOn.eq_zero_of_abs_ge {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + σ ≤ |x|) : v x t = 0 := by
  have hx_cont : Continuous fun y ↦ v y t := by
    rw [← continuousOn_univ]
    exact hv.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y _ ↦ ⟨mem_univ y, ht⟩
  rcases le_total 0 x with hx0 | hx0
  · have hlim : Tendsto (fun z ↦ v z t) (𝓝[>] x) (𝓝 (v x t)) :=
      hx_cont.continuousAt.continuousWithinAt
    have hzero : (fun z ↦ v z t) =ᶠ[𝓝[>] x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_abs : |x| < |z| := by
        rw [abs_of_nonneg hx0, abs_of_pos (hx0.trans_lt hz)]
        exact hz
      exact hv.eq_zero_of_abs_gt hp hA hf₀ hg₀ ht (hx.trans_lt hz_abs)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)
  · have hlim : Tendsto (fun z ↦ v z t) (𝓝[<] x) (𝓝 (v x t)) :=
      hx_cont.continuousAt.continuousWithinAt
    have hzero : (fun z ↦ v z t) =ᶠ[𝓝[<] x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_lt : z < x := Set.mem_Iio.mp hz
      have hz_abs : |x| < |z| := by
        rw [abs_of_nonpos hx0, abs_of_neg (hz_lt.trans_le hx0)]
        linarith
      exact hv.eq_zero_of_abs_gt hp hA hf₀ hg₀ ht (hx.trans_lt hz_abs)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)

/-- Finite-propagation support bound for `timeAntideriv`: `timeAntideriv v x t = 0` whenever
`t ∈ [0, T)` and `t + σ ≤ |x|`. -/
theorem timeAntideriv_eq_zero_of_abs_ge {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {x t : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : t + σ ≤ |x|) : timeAntideriv v x t = 0 := by
  rw [timeAntideriv_def]
  have hzero : EqOn (v x) 0 (Set.uIcc 0 t) := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.1] at hs
    exact hv.eq_zero_of_abs_ge hp hA hf₀ hg₀ ⟨hs.1, hs.2.trans_lt ht.2⟩ (by linarith [hs.2])
  rw [intervalIntegral.integral_congr hzero]
  simp

/-- Initial time derivative of `timeAntideriv v x` at `t = 0` equals `f₀ x`. -/
theorem timeAntideriv_initial_vel {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hT : 0 < T) (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀) (x : ℝ) :
    derivWithin (timeAntideriv v x) (Set.Ici 0) 0 = f₀ x := by
  have hv_cont : ContinuousOn (v x) (Set.Ico 0 T) :=
    hv.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨mem_univ x, hs⟩
  have hIoo_mem : Set.Ioo 0 T ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Ioi_inter_Iio]
    exact inter_mem_nhdsWithin (Set.Ioi 0) (isOpen_Iio.mem_nhds hT)
  have hae : AEStronglyMeasurable (v x) (volume.restrict (Set.Ioo 0 T)) :=
    (hv_cont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  have hmeas : StronglyMeasurableAtFilter (v x) (𝓝[>] (0 : ℝ)) :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hae hIoo_mem
  have hcwa : ContinuousWithinAt (v x) (Set.Ioi 0) 0 :=
    (hv_cont 0 ⟨le_rfl, hT⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIoo_mem Set.Ioo_subset_Ico_self))
  have hd : HasDerivWithinAt (timeAntideriv v x) (v x 0) (Set.Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right (IntervalIntegrable.refl) hmeas hcwa
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici 0), hv.initial_pos x]

private lemma hasDerivAt_integral_space {G G' : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hG : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 t))
    (hG' : ContinuousOn (Function.uncurry G') (Set.univ ×ˢ Set.Icc 0 t))
    (hderiv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun z ↦ G z s) (G' y s) y) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, G y s) (∫ s in (0 : ℝ)..t, G' x s) x := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod isCompact_Icc).exists_bound_of_continuousOn
    (hG'.mono (Set.prod_mono (subset_univ _) Subset.rfl))
  have hint_G : ∀ y : ℝ, IntervalIntegrable (G y) volume 0 t := fun y ↦
    (hG.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨mem_univ y, Set.uIcc_of_le ht ▸ hs⟩)).intervalIntegrable
  have hmeas_G' : AEStronglyMeasurable (G' x) (volume.restrict (Ι 0 t)) := by
    rw [Set.uIoc_of_le ht]
    exact ((hG'.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨mem_univ x, hs⟩)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s ↦ G y s) (F' := fun y s ↦ G' y s) (a := 0) (b := t) (μ := volume)
    (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds x one_pos)
    (Eventually.of_forall fun y ↦ by
      rw [Set.uIoc_of_le ht]
      exact (hint_G y).1.aestronglyMeasurable)
    (hint_G x) hmeas_G'
    (Eventually.of_forall fun s hs y hy ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact hC (y, s) ⟨hy, Set.Ioc_subset_Icc_self hs⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s hs y _ ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact hderiv y s (Set.Ioc_subset_Icc_self hs))).2

private lemma hasDerivAt_timeAntideriv_time {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (timeAntideriv v x) (v x t) t := by
  have hv_cont : ContinuousOn (v x) (Set.Ico 0 T) :=
    hv.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨mem_univ x, hs⟩
  have hint : IntervalIntegrable (v x) volume 0 t := by
    refine (hv_cont.mono fun s hs ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le ht.1.le] at hs
    exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hae : AEStronglyMeasurable (v x) (volume.restrict (Set.Ioo 0 T)) :=
    (hv_cont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  have hmeas : StronglyMeasurableAtFilter (v x) (𝓝 t) :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hae (isOpen_Ioo.mem_nhds ht)
  have hcwa : ContinuousAt (v x) t :=
    (hv_cont t (Set.Ioo_subset_Ico_self ht)).continuousAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Ico_self)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcwa

/-- Inhomogeneous wave equation satisfied by `u(t, x) = timeAntideriv v x t` on `(0, T) × ℝ`
for `A = p`: `u_{tt} - u_{xx} = |vtW v T x t| ^ p + ε g(x) - (ε g(x)) ^ p`. -/
theorem deriv_deriv_timeAntideriv_sub_eq {p ε T : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hε : 0 ≤ ε) (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    (hv : IsTimeDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ timeAntideriv v x r) s) t -
        deriv (deriv (fun y ↦ timeAntideriv v y t)) x =
      |vtW v T x t| ^ p + ε * g x - (ε * g x) ^ p := by
  obtain ⟨hvx_cont, hvt_cont, hvxx_cont, _⟩ := continuousOn_derivsW hv.1
  have hsub_t : (Set.univ : Set ℝ) ×ˢ Set.Icc 0 t ⊆ Set.univ ×ˢ Set.Ico 0 T :=
    Set.prod_mono Subset.rfl fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hdx1 : ∀ y : ℝ, HasDerivAt (fun z ↦ timeAntideriv v z t)
      (∫ s in (0 : ℝ)..t, vxW v T y s) y := fun y ↦
    hasDerivAt_integral_space (G := v) (G' := vxW v T) ht.1.le
      (hv.1.continuousOn.mono hsub_t) (hvx_cont.mono hsub_t)
      (fun z s hs ↦ (hasDerivAt_space_vxW_vxxW hv.1 ⟨hs.1, hs.2.trans_lt ht.2⟩ z).1)
  have hdx2 : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, vxW v T y s)
      (∫ s in (0 : ℝ)..t, vxxW v T x s) x :=
    hasDerivAt_integral_space (G := vxW v T) (G' := vxxW v T) ht.1.le
      (hvx_cont.mono hsub_t) (hvxx_cont.mono hsub_t)
      (fun z s hs ↦ (hasDerivAt_space_vxW_vxxW hv.1 ⟨hs.1, hs.2.trans_lt ht.2⟩ z).2)
  have huxx : deriv (deriv (fun y ↦ timeAntideriv v y t)) x =
      ∫ s in (0 : ℝ)..t, vxxW v T x s := by
    rw [show deriv (fun y ↦ timeAntideriv v y t) = fun y ↦ ∫ s in (0 : ℝ)..t, vxW v T y s from
      funext fun y ↦ (hdx1 y).deriv, hdx2.deriv]
  have hutt : deriv (fun s ↦ deriv (fun r ↦ timeAntideriv v x r) s) t = vtW v T x t := by
    have hev : deriv (timeAntideriv v x) =ᶠ[𝓝 t] v x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hasDerivAt_timeAntideriv_time hv.1 x hs).deriv
    rw [hev.deriv_eq, (derivs_eq_of_mem_Ioo hv.1 ht x).1]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let φ : ℝ → ℝ := fun s ↦ vtW v T x s - |vtW v T x s| ^ p
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := by
    have hvt_slice : ContinuousOn (fun s ↦ vtW v T x s) (Set.Icc 0 t) :=
      hvt_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨mem_univ x, hs.1, hs.2.trans_lt ht.2⟩
    exact hvt_slice.sub ((hvt_slice.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le)
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φ (vxxW v T x s) s := by
    intro s hs
    have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hIco_nhds : Set.Ico 0 T ∈ 𝓝 s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hsT) Set.Ioo_subset_Ico_self
    have hvt_s : HasDerivAt (fun r ↦ vtW v T x r) (vttW v T x s) s :=
      (hasDerivWithinAt_time_vtW_vttW hv.1 x (Set.Ioo_subset_Ico_self hsT)).2.hasDerivAt hIco_nhds
    have hrpow_s : HasDerivAt (fun r ↦ |vtW v T x r| ^ p)
        (p * |vtW v T x s| ^ (p - 2) * vtW v T x s * vttW v T x s) s :=
      (hasDerivAt_abs_rpow hp (vtW v T x s)).comp s hvt_s
    obtain ⟨hvt_eq, hvtt_eq, hvxx_eq⟩ := derivs_eq_of_mem_Ioo hv.1 hsT x
    have hpde := hv.pde hsT x
    rw [hvt_eq, hvtt_eq, hvxx_eq] at hpde
    refine (hvt_s.sub hrpow_s).congr_deriv ?_
    linarith [hpde]
  have hvxx_int : IntervalIntegrable (fun s ↦ vxxW v T x s) volume 0 t := by
    refine (hvxx_cont.comp (continuousOn_const.prodMk continuousOn_id) ?_).intervalIntegrable_of_Icc
      ht.1.le
    intro s (hs : s ∈ Set.Icc 0 t)
    exact ⟨mem_univ x, hs.1, hs.2.trans_lt ht.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    hφ_cont hφ_deriv hvxx_int
  have hvt0 : vtW v T x 0 = ε * g x := by
    rw [vtW_zero_eq hT hv.1 x, hv.initial_vel x]
  have hφ0 : φ 0 = ε * g x - (ε * g x) ^ p := by
    dsimp [φ]
    rw [hvt0, abs_of_nonneg (mul_nonneg hε (hg_nn x))]
  rw [hutt, huxx, hftc]
  dsimp [φ] at hφ0 ⊢
  linarith [hφ0]

/-- Duhamel integral representation (`\label{eq:integral_t}`) of `timeAntideriv` on `[0, T) × ℝ`. -/
theorem timeAntideriv_eq_dAlembert_add_waveDuhamel {p ε T : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hε : 0 ≤ ε) (hg_cont : Continuous g) (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    (hv : IsTimeDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : ℝ) :
    timeAntideriv v x t =
      TauCeti.PDE.dAlembert 0 (fun y ↦ ε * f y) t x +
        TauCeti.PDE.waveDuhamel (fun s y ↦ |vtW v T y s| ^ p + ε * g y - (ε * g y) ^ p) t x := by
  let u : ℝ → ℝ → ℝ := fun s y ↦ timeAntideriv v y s
  let w : ℝ → ℝ → ℝ := fun s y ↦ |vtW v T y s| ^ p + ε * g y - (ε * g y) ^ p
  have hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ico 0 T ×ˢ Set.univ) :=
    contDiffOn_timeAntideriv hv.1
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hw : ContinuousOn (Function.uncurry w) (Set.Ico 0 T ×ˢ Set.univ) := by
    have hvt_swap : ContinuousOn (fun q : ℝ × ℝ ↦ vtW v T q.2 q.1) (Set.Ico 0 T ×ˢ Set.univ) :=
      (continuousOn_derivsW hv.1).2.1.comp continuous_swap.continuousOn
        fun q hq ↦ ⟨mem_univ q.2, hq.1⟩
    have hpow : ContinuousOn (fun q : ℝ × ℝ ↦ |vtW v T q.2 q.1| ^ p) (Set.Ico 0 T ×ˢ Set.univ) :=
      (hvt_swap.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le
    have hg_prod : ContinuousOn (fun q : ℝ × ℝ ↦ ε * g q.2) (Set.Ico 0 T ×ˢ Set.univ) :=
      (continuous_const.mul (hg_cont.comp continuous_snd)).continuousOn
    exact (hpow.add hg_prod).sub (hg_prod.rpow_const fun _ _ ↦ Or.inr hp_pos.le)
  have hwave : ∀ s ∈ Set.Ioo 0 T, ∀ y : ℝ,
      deriv (fun r ↦ deriv (fun τ ↦ u τ y) r) s = deriv (deriv (u s)) y + w s y := by
    intro s hs y
    have hsub := deriv_deriv_timeAntideriv_sub_eq hp hT hε hg_nn hv hs y
    dsimp [u, w]
    linarith [hsub]
  have hrep := TauCeti.PDE.eq_dAlembert_add_waveDuhamel_of_Ico hu hw hwave ht x
  have hu0 : u 0 = 0 := funext fun y ↦ timeAntideriv_zero_time v y
  have hu1 : (fun y ↦ derivWithin (fun s ↦ u s y) (Set.Ici 0) 0) = fun y ↦ ε * f y :=
    funext fun y ↦ timeAntideriv_initial_vel hT hv y
  rwa [hu0, hu1] at hrep

end DerivativesAndDuhamel

/-! ### 3. Small-Amplitude Lower Bound, Triangular Duhamel Monotonicity, and Hölder Estimate -/

section SmallnessAndTriangle

/-- Smallness lower bound (`\label{smallness}`, `\label{positive3}`): if `1 < p` and
`0 ≤ a ≤ (1 / 2) ^ (1 / (p - 1))`, then `(1 / 2) * a ≤ a - a ^ p`. -/
theorem mul_sub_rpow_ge_half {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a)
    (ha_le : a ≤ (1 / 2 : ℝ) ^ (1 / (p - 1))) :
    (1 / 2 : ℝ) * a ≤ a - a ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow (zero_lt_one.trans hp).ne']
    norm_num
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpow : a ^ (p - 1) ≤ 1 / 2 := by
    calc
      a ^ (p - 1) ≤ ((1 / 2 : ℝ) ^ (1 / (p - 1))) ^ (p - 1) :=
        Real.rpow_le_rpow ha ha_le hp1.le
      _ = 1 / 2 := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp1.ne', Real.rpow_one]
  conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add ha_pos, Real.rpow_one]
  nlinarith

/-- Structural Hölder constant
`section4F p σ = (((p - 1) / (2p - 1)) * (2σ)^{(2p - 1)/(p - 1)})^{p - 1}` from `\label{ineq:U}`. -/
def section4F (p σ : ℝ) : ℝ :=
  (((p - 1) / (2 * p - 1)) * (2 * σ) ^ ((2 * p - 1) / (p - 1))) ^ (p - 1)

/-- Definitional unfolding of `section4F`. -/
theorem section4F_def (p σ : ℝ) :
    section4F p σ =
      (((p - 1) / (2 * p - 1)) * (2 * σ) ^ ((2 * p - 1) / (p - 1))) ^ (p - 1) := rfl

/-- Positivity of `section4F p σ` for `1 < p` and `0 < σ`. -/
theorem section4F_pos {p σ : ℝ} (hp : 1 < p) (hσ : 0 < σ) : 0 < section4F p σ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h2p1 : 0 < 2 * p - 1 := by linarith
  rw [section4F_def]
  exact Real.rpow_pos_of_pos (mul_pos (div_pos hp1 h2p1) (Real.rpow_pos_of_pos (by linarith) _)) _

private lemma setIntegral_eq_rect_indicator {A B : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hAB : A ⊆ B) (g : ℝ × ℝ → ℝ) :
    ∫ q in A, g q = ∫ q in B, A.indicator g q := by
  rw [setIntegral_indicator hA, Set.inter_eq_self_of_subset_right hAB]

private lemma setIntegral_outerCone_eq_waveDuhamel {w : ℝ → ℝ → ℝ} {σ x : ℝ}
    (hσ : 0 < σ) (hx : σ ≤ x)
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 (x + σ) ×ˢ Set.Icc (-σ) (2 * x + σ))) :
    (1 / 2 : ℝ) * ∫ q in {q : ℝ × ℝ | q.1 ∈ Set.Icc 0 (x + σ) ∧
        q.2 ∈ Set.Icc (q.1 - σ) (2 * x + σ - q.1)}, Function.uncurry w q =
      TauCeti.PDE.waveDuhamel w (x + σ) x := by
  let R₁ : Set ℝ := Set.Icc 0 (x + σ)
  let R₂ : Set ℝ := Set.Icc (-σ) (2 * x + σ)
  let K : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ R₁ ∧ q.2 ∈ Set.Icc (q.1 - σ) (2 * x + σ - q.1)}
  have hK_meas : MeasurableSet K :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le (measurable_fst.sub_const σ) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.sub measurable_fst)))
  have hK_sub : K ⊆ R₁ ×ˢ R₂ := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨hs, by linarith [hs.1, hs.2, hy.1, hy.2], by linarith [hs.1, hs.2, hy.1, hy.2]⟩
  have hw_int : IntegrableOn (Function.uncurry w) (R₁ ×ˢ R₂) volume :=
    hw_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_ind : Integrable (K.indicator (Function.uncurry w))
      ((volume.restrict R₁).prod (volume.restrict R₂)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hw_int.indicator hK_meas
  have hlhs : ∫ q in K, Function.uncurry w q =
      ∫ s in (0 : ℝ)..(x + σ), ∫ y in (s - σ)..(2 * x + σ - s), w s y := by
    rw [setIntegral_eq_rect_indicator hK_meas hK_sub, Measure.volume_eq_prod,
      ← Measure.prod_restrict, MeasureTheory.integral_prod _ hint_ind]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ x + σ)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x + σ)] at hs
    have hind : (fun y ↦ K.indicator (Function.uncurry w) (s, y)) =
        (Set.Icc (s - σ) (2 * x + σ - s)).indicator (w s) := by
      ext y
      by_cases hy : y ∈ Set.Icc (s - σ) (2 * x + σ - s)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show (s, y) ∈ K from ⟨hs, hy⟩)]
        rfl
      · rw [Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (show (s, y) ∉ K from fun h ↦ hy h.2)]
    have hsub_y : Set.Icc (s - σ) (2 * x + σ - s) ⊆ R₂ := fun y hy ↦
      ⟨by linarith [hs.1, hy.1], by linarith [hs.1, hy.2]⟩
    rw [hind, setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub_y,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hs.2])]
  rw [hlhs, TauCeti.PDE.waveDuhamel_def, smul_eq_mul, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring_nf

private lemma setIntegral_subrect_symm {a b : ℝ} {lo hi : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {R₁ R₂ : Set ℝ} (hab : a ≤ b) (hR₂ : Set.Icc a b ⊆ R₂)
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hsub : ∀ y ∈ Set.Icc a b, lo y ≤ hi y ∧ Set.Icc (lo y) (hi y) ⊆ R₁)
    (hw_int : IntegrableOn (Function.uncurry w) (R₁ ×ˢ R₂) volume) :
    ∫ q in {q : ℝ × ℝ | q.2 ∈ Set.Icc a b ∧ q.1 ∈ Set.Icc (lo q.2) (hi q.2)},
        Function.uncurry w q =
      ∫ y in a..b, ∫ s in (lo y)..(hi y), w s y := by
  let K : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Set.Icc a b ∧ q.1 ∈ Set.Icc (lo q.2) (hi q.2)}
  have hK_meas : MeasurableSet K :=
    (measurableSet_Icc.preimage measurable_snd).inter
      ((measurableSet_le (hlo.measurable.comp measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst (hhi.measurable.comp measurable_snd)))
  have hK_sub : K ⊆ R₁ ×ˢ R₂ := fun ⟨s, y⟩ ⟨hy, hs⟩ ↦ ⟨(hsub y hy).2 hs, hR₂ hy⟩
  have hint : Integrable (K.indicator (Function.uncurry w))
      ((volume.restrict R₁).prod (volume.restrict R₂)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hw_int.indicator hK_meas
  rw [setIntegral_eq_rect_indicator hK_meas hK_sub, Measure.volume_eq_prod,
    ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint]
  have hind_y : (fun y ↦ ∫ s in R₁, K.indicator (Function.uncurry w) (s, y)) =
      (Set.Icc a b).indicator (fun y ↦ ∫ s in R₁, K.indicator (Function.uncurry w) (s, y)) := by
    ext y
    by_cases hy : y ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hzero : (fun s ↦ K.indicator (Function.uncurry w) (s, y)) = 0 := by
        ext s
        exact Set.indicator_of_notMem (show (s, y) ∉ K from fun h ↦ hy h.1) _
      simp [hzero]
  conv_lhs =>
    rw [hind_y, setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hR₂,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hab] at hy
  have hind_s : (fun s ↦ K.indicator (Function.uncurry w) (s, y)) =
      (Set.Icc (lo y) (hi y)).indicator (fun s ↦ w s y) := by
    ext s
    by_cases hs : s ∈ Set.Icc (lo y) (hi y)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, y) ∈ K from ⟨hy, hs⟩)]
      rfl
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (show (s, y) ∉ K from fun h ↦ hs h.2)]
  rw [hind_s, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right (hsub y hy).2, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hsub y hy).1]

/-- Triangle monotonicity bound (`\label{direction}`): for a nonnegative continuous source `w` and
`σ ≤ x` (`σ > 0`),
`waveDuhamel w (x + σ) x ≥ (1 / 2) * ∫ y in σ..x, ∫ s in (y - σ)..(y + σ), w s y`. -/
theorem waveDuhamel_triangle_le {w : ℝ → ℝ → ℝ} {σ x : ℝ}
    (hσ : 0 < σ) (hx : σ ≤ x)
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 (x + σ) ×ˢ Set.Icc (-σ) (2 * x + σ)))
    (hw_nn : ∀ s ∈ Set.Icc 0 (x + σ), ∀ y ∈ Set.Icc (s - σ) (2 * x + σ - s), 0 ≤ w s y) :
    (1 / 2 : ℝ) * ∫ y in σ..x, ∫ s in (y - σ)..(y + σ), w s y ≤
      TauCeti.PDE.waveDuhamel w (x + σ) x := by
  let R₁ : Set ℝ := Set.Icc 0 (x + σ)
  let R₂ : Set ℝ := Set.Icc (-σ) (2 * x + σ)
  let K_out : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ R₁ ∧ q.2 ∈ Set.Icc (q.1 - σ) (2 * x + σ - q.1)}
  let K_in : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Set.Icc σ x ∧ q.1 ∈ Set.Icc (q.2 - σ) (q.2 + σ)}
  have hK_out_meas : MeasurableSet K_out :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le (measurable_fst.sub_const σ) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.sub measurable_fst)))
  have hK_out_sub : K_out ⊆ R₁ ×ˢ R₂ := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨hs, by linarith [hs.1, hs.2, hy.1, hy.2], by linarith [hs.1, hs.2, hy.1, hy.2]⟩
  have hK_in_sub : K_in ⊆ K_out := by
    rintro ⟨s, y⟩ ⟨hy, hs⟩
    refine ⟨⟨by linarith [hy.1, hs.1], by linarith [hy.2, hs.2]⟩,
      ⟨by linarith [hs.2], by linarith [hy.2, hs.2]⟩⟩
  have hw_int : IntegrableOn (Function.uncurry w) (R₁ ×ˢ R₂) volume :=
    hw_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hinner_eq : ∫ q in K_in, Function.uncurry w q =
      ∫ y in σ..x, ∫ s in (y - σ)..(y + σ), w s y := by
    refine setIntegral_subrect_symm (R₁ := R₁) (R₂ := R₂)
      (lo := fun y ↦ y - σ) (hi := fun y ↦ y + σ) hx
      (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (continuous_id.sub continuous_const) (continuous_id.add continuous_const)
      (fun y hy ↦ ⟨by linarith, fun s hs ↦ ⟨by linarith [hy.1, hs.1], by linarith [hy.2, hs.2]⟩⟩)
      hw_int
  have hmono : ∫ q in K_in, Function.uncurry w q ≤ ∫ q in K_out, Function.uncurry w q := by
    refine setIntegral_mono_set (hw_int.mono_set hK_out_sub) ?_ (Eventually.of_forall hK_in_sub)
    rw [EventuallyLE, ae_restrict_iff' hK_out_meas]
    exact Eventually.of_forall fun ⟨s, y⟩ hq ↦ hw_nn s hq.1 y hq.2
  rw [← setIntegral_outerCone_eq_waveDuhamel hσ hx hw_cont, ← hinner_eq]
  exact mul_le_mul_of_nonneg_left hmono (by norm_num)

/-- Lower-left triangle monotonicity bound for `g ≥ 0`: for `σ ≤ x` (`σ > 0`),
`waveDuhamel (fun _ y ↦ g y) (x + σ) x ≥ (1 / 2) * ∫ y in (-σ)..σ, (y + σ) * g y`. -/
theorem waveDuhamel_lower_left_triangle_le {g : ℝ → ℝ} {σ x : ℝ}
    (hσ : 0 < σ) (hx : σ ≤ x)
    (hg_cont : ContinuousOn g (Set.Icc (-σ) (2 * x + σ)))
    (hg_nn : ∀ y ∈ Set.Icc (-σ) (2 * x + σ), 0 ≤ g y) :
    (1 / 2 : ℝ) * ∫ y in (-σ)..σ, (y + σ) * g y ≤
      TauCeti.PDE.waveDuhamel (fun _ y ↦ g y) (x + σ) x := by
  let R₁ : Set ℝ := Set.Icc 0 (x + σ)
  let R₂ : Set ℝ := Set.Icc (-σ) (2 * x + σ)
  let K_out : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ R₁ ∧ q.2 ∈ Set.Icc (q.1 - σ) (2 * x + σ - q.1)}
  let K_g : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Set.Icc (-σ) σ ∧ q.1 ∈ Set.Icc 0 (q.2 + σ)}
  have hK_out_meas : MeasurableSet K_out :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le (measurable_fst.sub_const σ) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.sub measurable_fst)))
  have hK_out_sub : K_out ⊆ R₁ ×ˢ R₂ := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨hs, by linarith [hs.1, hs.2, hy.1, hy.2], by linarith [hs.1, hs.2, hy.1, hy.2]⟩
  have hK_g_sub : K_g ⊆ K_out := by
    rintro ⟨s, y⟩ ⟨hy, hs⟩
    refine ⟨⟨hs.1, by linarith [hy.2, hs.2]⟩, ⟨by linarith [hs.2], by linarith [hy.2, hs.2]⟩⟩
  have hw_cont : ContinuousOn (Function.uncurry (fun _ y : ℝ ↦ g y)) (R₁ ×ˢ R₂) :=
    hg_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hw_int : IntegrableOn (Function.uncurry (fun _ y : ℝ ↦ g y)) (R₁ ×ˢ R₂) volume :=
    hw_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hinner_eq : ∫ q in K_g, Function.uncurry (fun _ y : ℝ ↦ g y) q =
      ∫ y in (-σ)..σ, (y + σ) * g y := by
    rw [setIntegral_subrect_symm (R₁ := R₁) (R₂ := R₂)
      (lo := fun _ ↦ (0 : ℝ)) (hi := fun y ↦ y + σ)
      (by linarith : -σ ≤ σ) (fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) continuous_const
      (continuous_id.add continuous_const)
      (fun y hy ↦ ⟨by linarith [hy.1], fun s hs ↦ ⟨hs.1, by linarith [hy.2, hs.2]⟩⟩) hw_int]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp [intervalIntegral.integral_const]
  have hmono : ∫ q in K_g, Function.uncurry (fun _ y : ℝ ↦ g y) q ≤
      ∫ q in K_out, Function.uncurry (fun _ y : ℝ ↦ g y) q := by
    refine setIntegral_mono_set (hw_int.mono_set hK_out_sub) ?_ (Eventually.of_forall hK_g_sub)
    rw [EventuallyLE, ae_restrict_iff' hK_out_meas]
    exact Eventually.of_forall fun ⟨s, y⟩ hq ↦ hg_nn y (hK_out_sub hq).2
  rw [← setIntegral_outerCone_eq_waveDuhamel hσ hx hw_cont, ← hinner_eq]
  exact mul_le_mul_of_nonneg_left hmono (by norm_num)

/-- Integration by parts and Hölder estimate (`\label{ineq:U}`) along `t = y + σ`:
for `y ≥ σ` with `y + σ < T`,
`|timeAntideriv v y (y + σ)| ^ p ≤ section4F p σ * ∫ s in (y - σ)..(y + σ), |vtW v T y s| ^ p`. -/
theorem timeAntideriv_diag_abs_rpow_le {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 < σ)
    (hv : IsTimeDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ z : ℝ, σ < |z| → f₀ z = 0) (hg₀ : ∀ z : ℝ, σ < |z| → g₀ z = 0)
    {y : ℝ} (hy_ge : σ ≤ y) (hy_lt : y + σ < T) :
    |timeAntideriv v y (y + σ)| ^ p ≤
      section4F p σ * ∫ s in (y - σ)..(y + σ), |vtW v T y s| ^ p := by
  have hy0 : 0 ≤ y - σ := sub_nonneg.mpr hy_ge
  have hy_mem : y - σ ∈ Set.Ico 0 T := ⟨hy0, by linarith⟩
  have hy_abs : (y - σ) + σ ≤ |y| := by rw [sub_add_cancel, abs_of_nonneg (hσ.le.trans hy_ge)]
  have hu_bot : timeAntideriv v y (y - σ) = 0 :=
    timeAntideriv_eq_zero_of_abs_ge hp hA hv hf₀ hg₀ hy_mem hy_abs
  have hv_bot : v y (y - σ) = 0 := hv.eq_zero_of_abs_ge hp hA hf₀ hg₀ hy_mem hy_abs
  have hv_cont : ContinuousOn (v y) (Set.Ico 0 T) :=
    hv.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨mem_univ y, hs⟩
  have hint_0_bot : IntervalIntegrable (v y) volume 0 (y - σ) := by
    refine (hv_cont.mono fun s hs ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le hy0] at hs
    exact ⟨hs.1, by linarith [hs.2]⟩
  have hint_bot_top : IntervalIntegrable (v y) volume (y - σ) (y + σ) := by
    refine (hv_cont.mono fun s hs ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : y - σ ≤ y + σ)] at hs
    exact ⟨by linarith [hs.1], hs.2.trans_lt hy_lt⟩
  have hu_eq : timeAntideriv v y (y + σ) = ∫ s in (y - σ)..(y + σ), v y s := by
    rw [timeAntideriv_def,
      ← intervalIntegral.integral_add_adjacent_intervals hint_0_bot hint_bot_top,
      ← timeAntideriv_def, hu_bot, zero_add]
  have hv_sub : ContinuousOn (v y) (Set.Icc (y - σ) (y + σ)) := by
    refine hv_cont.mono fun s hs ↦ ?_
    have h0s : 0 ≤ s := by linarith [hs.1, hy0]
    exact ⟨h0s, hs.2.trans_lt hy_lt⟩
  have hvt_cont : ContinuousOn (fun s ↦ vtW v T y s) (Set.Icc (y - σ) (y + σ)) := by
    refine ((continuousOn_derivsW hv.1).2.1.comp (continuousOn_const.prodMk continuousOn_id) ?_)
    intro s hs
    have h0s : 0 ≤ s := by linarith [hs.1, hy0]
    exact ⟨mem_univ y, h0s, hs.2.trans_lt hy_lt⟩
  let Φ : ℝ → ℝ := fun s ↦ -(y + σ - s) * v y s
  have hΦ_cont : ContinuousOn Φ (Set.Icc (y - σ) (y + σ)) :=
    (continuousOn_const.sub continuousOn_id).neg.mul hv_sub
  have hΦ_deriv : ∀ s ∈ Set.Ioo (y - σ) (y + σ),
      HasDerivAt Φ (v y s - (y + σ - s) * vtW v T y s) s := by
    intro s hs
    have hsT : s ∈ Set.Ioo 0 T := ⟨by linarith [hs.1], hs.2.trans hy_lt⟩
    have hIco_nhds : Set.Ico 0 T ∈ 𝓝 s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hsT) Set.Ioo_subset_Ico_self
    have hv_s : HasDerivAt (v y) (vtW v T y s) s :=
      (hasDerivWithinAt_time_vtW_vttW hv.1 y (Set.Ioo_subset_Ico_self hsT)).1.hasDerivAt hIco_nhds
    have hlin : HasDerivAt (fun r : ℝ ↦ -(y + σ - r)) 1 s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r - (y + σ)) 1 s := by
        simpa using (hasDerivAt_id s).sub_const (y + σ)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring)
    refine (hlin.mul hv_s).congr_deriv ?_
    ring
  have hibp_int : IntervalIntegrable (fun s ↦ v y s - (y + σ - s) * vtW v T y s) volume
      (y - σ) (y + σ) :=
    (hv_sub.sub ((continuousOn_const.sub continuousOn_id).mul hvt_cont)).intervalIntegrable_of_Icc
      (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : y - σ ≤ y + σ)
    hΦ_cont hΦ_deriv hibp_int
  have hΦ_diff : Φ (y + σ) - Φ (y - σ) = 0 := by simp [Φ, hv_bot]
  have hint_wt : IntervalIntegrable (fun s ↦ (y + σ - s) * vtW v T y s) volume (y - σ) (y + σ) :=
    ((continuousOn_const.sub continuousOn_id).mul hvt_cont).intervalIntegrable_of_Icc
      (by linarith)
  have hibp : timeAntideriv v y (y + σ) = ∫ s in (y - σ)..(y + σ), (y + σ - s) * vtW v T y s := by
    rw [hu_eq]
    have hsub := intervalIntegral.integral_sub hint_bot_top hint_wt
    linarith [hftc, hΦ_diff, hsub]
  let q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hqp : q.HolderConjugate p := hpq.symm
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hqp.pos
  have hf_meas : AEStronglyMeasurable (fun s ↦ y + σ - s)
      (volume.restrict (Set.Ioc (y - σ) (y + σ))) :=
    (continuous_const.sub continuous_id).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun s ↦ vtW v T y s)
      (volume.restrict (Set.Ioc (y - σ) (y + σ))) :=
    (hvt_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hf_int : IntervalIntegrable (fun s ↦ |y + σ - s| ^ q) volume (y - σ) (y + σ) :=
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hq_pos.le)).intervalIntegrable _ _
  have hg_int : IntervalIntegrable (fun s ↦ |vtW v T y s| ^ p) volume (y - σ) (y + σ) :=
    ((hvt_cont.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le).intervalIntegrable_of_Icc (by linarith)
  have hholder := intervalIntegral.abs_integral_mul_le_rpow_mul_rpow
    (by linarith : y - σ ≤ y + σ) hqp hf_meas hg_meas hf_int hg_int
  have hweight_eq : ∫ s in (y - σ)..(y + σ), |y + σ - s| ^ q =
      ((p - 1) / (2 * p - 1)) * (2 * σ) ^ ((2 * p - 1) / (p - 1)) := by
    have hcongr : ∫ s in (y - σ)..(y + σ), |y + σ - s| ^ q =
        ∫ s in (y - σ)..(y + σ), (y + σ - s) ^ q := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by linarith : y - σ ≤ y + σ)] at hs
      rw [abs_of_nonneg (by linarith [hs.2])]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ q) (y + σ)]
    have hbounds : (y + σ) - (y + σ) = 0 ∧ (y + σ) - (y - σ) = 2 * σ := ⟨by ring, by ring⟩
    rw [hbounds.1, hbounds.2, integral_rpow (Or.inl (by linarith : -1 < q)),
      Real.zero_rpow (by linarith : q + 1 ≠ 0), sub_zero]
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    have hsum : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    have hq_val : q = p / (p - 1) := by
      field_simp [hp_pos.ne', hq_pos.ne', hp1] at hsum ⊢
      linarith
    have hq1 : q + 1 = (2 * p - 1) / (p - 1) := by
      rw [hq_val]; field_simp; ring
    rw [hq1, div_eq_mul_inv, inv_div, mul_comm]
  rw [hibp]
  have hpow : |∫ s in (y - σ)..(y + σ), (y + σ - s) * vtW v T y s| ^ p ≤
      ((∫ s in (y - σ)..(y + σ), |y + σ - s| ^ q) ^ (1 / q) *
        (∫ s in (y - σ)..(y + σ), |vtW v T y s| ^ p) ^ (1 / p)) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hholder hp_pos.le
  have hI1_nn : 0 ≤ ∫ s in (y - σ)..(y + σ), |y + σ - s| ^ q :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  have hI2_nn : 0 ≤ ∫ s in (y - σ)..(y + σ), |vtW v T y s| ^ p :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  rw [Real.mul_rpow (Real.rpow_nonneg hI1_nn _) (Real.rpow_nonneg hI2_nn _),
    ← Real.rpow_mul hI1_nn, ← Real.rpow_mul hI2_nn, one_div_mul_cancel hp_pos.ne',
    Real.rpow_one] at hpow
  have hpq_exp : (1 / q) * p = p - 1 := by
    have hsum : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    have h1q : 1 / q = (p - 1) / p := by field_simp at hsum ⊢; linarith
    rw [h1q, div_mul_cancel₀ _ hp_pos.ne']
  rwa [hpq_exp, hweight_eq, ← section4F_def] at hpow

end SmallnessAndTriangle

/-! ### 4. Volterra Power Comparison Blow-Up Lemma -/

section VolterraComparison

/-- Superlinear Volterra power comparison (`\label{comparison}`): if `1 < p`, `0 < c`, `0 < K`,
`σ ≤ X`, and `U : ℝ → ℝ` is continuous and nonnegative on `[σ, X)` with
`c + K * ∫ y in σ..x, U y ^ p ≤ U x` for all `x ∈ [σ, X)`, then
`X ≤ σ + c ^ (-(p - 1)) / (K * (p - 1))`. -/
theorem blowup_volterra_power_bound {p c K σ X : ℝ} {U : ℝ → ℝ}
    (hp : 1 < p) (hc : 0 < c) (hK : 0 < K)
    (hU_cont : ContinuousOn U (Set.Ico σ X))
    (hU_nn : ∀ x ∈ Set.Ico σ X, 0 ≤ U x)
    (hU_vol : ∀ x ∈ Set.Ico σ X, c + K * ∫ y in σ..x, U y ^ p ≤ U x) :
    X ≤ σ + c ^ (-(p - 1)) / (K * (p - 1)) := by
  by_contra hlt
  push Not at hlt
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let x₁ : ℝ := σ + c ^ (-(p - 1)) / (K * (p - 1))
  have hx₁_gt : σ < x₁ := by
    dsimp [x₁]
    exact lt_add_of_pos_right _ (div_pos (Real.rpow_pos_of_pos hc _) (mul_pos hK hp1))
  have hsub : Set.Icc σ x₁ ⊆ Set.Ico σ X := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hlt⟩
  have hUp_cont : ContinuousOn (fun y ↦ U y ^ p) (Set.Icc σ x₁) :=
    (hU_cont.mono hsub).rpow_const fun _ _ ↦ Or.inr hp_pos.le
  have hUp_int : IntervalIntegrable (fun y ↦ U y ^ p) volume σ x₁ :=
    hUp_cont.intervalIntegrable_of_Icc hx₁_gt.le
  let Z : ℝ → ℝ := fun x ↦ c + K * ∫ y in σ..x, U y ^ p
  have hZ_cont : ContinuousOn Z (Set.Icc σ x₁) := by
    have hprim : ContinuousOn (fun x ↦ ∫ y in σ..x, U y ^ p) (Set.Icc σ x₁) := by
      simpa only [Set.uIcc_of_le hx₁_gt.le] using
        intervalIntegral.continuousOn_primitive_interval' hUp_int Set.left_mem_uIcc
    exact continuousOn_const.add (continuousOn_const.mul hprim)
  have hZ_pos : ∀ x ∈ Set.Icc σ x₁, 0 < Z x := fun x hx ↦ by
    have hint_nn : 0 ≤ ∫ y in σ..x, U y ^ p :=
      intervalIntegral.integral_nonneg hx.1
        fun y hy ↦ Real.rpow_nonneg (hU_nn y (hsub ⟨hy.1, hy.2.trans hx.2⟩)) _
    dsimp [Z]
    linarith [mul_nonneg hK.le hint_nn]
  have hZ_le_U : ∀ x ∈ Set.Icc σ x₁, Z x ≤ U x := fun x hx ↦ hU_vol x (hsub hx)
  have hZ_deriv : ∀ x ∈ Set.Ioo σ x₁, HasDerivAt Z (K * U x ^ p) x := by
    intro x hx
    have hIcc_mem : Set.Icc σ x₁ ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hsub_x : Set.uIcc σ x ⊆ Set.uIcc σ x₁ := by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le hx₁_gt.le]
      exact Set.Icc_subset_Icc_right hx.2.le
    have hprim_deriv : HasDerivAt (fun t ↦ ∫ y in σ..t, U y ^ p) (U x ^ p) x := by
      refine intervalIntegral.integral_hasDerivAt_right (hUp_int.mono_set hsub_x) ?_ ?_
      · exact (hUp_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
      · exact (hUp_cont x (Set.Ioo_subset_Icc_self hx)).continuousAt hIcc_mem
    exact (hprim_deriv.const_mul K).const_add c
  let Φ : ℝ → ℝ := fun x ↦ Z x ^ (1 - p) / (p - 1) + K * x
  have hΦ_cont : ContinuousOn Φ (Set.Icc σ x₁) :=
    ((hZ_cont.rpow_const fun x hx ↦ Or.inl (hZ_pos x hx).ne').div_const _).add
      (continuousOn_const.mul continuousOn_id)
  have hΦ_deriv : ∀ x ∈ Set.Ioo σ x₁, HasDerivAt Φ (-K * Z x ^ (-p) * U x ^ p + K) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc σ x₁ := Set.Ioo_subset_Icc_self hx
    have hZx : 0 < Z x := hZ_pos x hxIcc
    have hZr : HasDerivAt (fun t ↦ Z t ^ (1 - p))
        ((1 - p) * Z x ^ (1 - p - 1) * (K * U x ^ p)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hZx.ne')).comp x (hZ_deriv x hx)
    have hdiv : HasDerivAt (fun t ↦ Z t ^ (1 - p) / (p - 1)) (-K * Z x ^ (-p) * U x ^ p) x := by
      refine (hZr.div_const (p - 1)).congr_deriv ?_
      rw [show (1 - p - 1 : ℝ) = -p by ring]
      have hdiv_eq : (1 - p) / (p - 1) = -1 := by field_simp [hp1.ne']; ring
      calc
        (1 - p) * Z x ^ (-p) * (K * U x ^ p) / (p - 1)
            = ((1 - p) / (p - 1)) * (K * Z x ^ (-p) * U x ^ p) := by ring
        _ = -K * Z x ^ (-p) * U x ^ p := by rw [hdiv_eq]; ring
    exact (hdiv.add ((hasDerivAt_id x).const_mul K)).congr_deriv (by ring)
  have hΦ_nonpos : ∀ x ∈ Set.Ioo σ x₁, -K * Z x ^ (-p) * U x ^ p + K ≤ 0 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc σ x₁ := Set.Ioo_subset_Icc_self hx
    have hZx : 0 < Z x := hZ_pos x hxIcc
    have hpow_le : Z x ^ p ≤ U x ^ p := Real.rpow_le_rpow hZx.le (hZ_le_U x hxIcc) hp_pos.le
    have hprod_ge : 1 ≤ Z x ^ (-p) * U x ^ p := by
      calc
        (1 : ℝ) = Z x ^ (-p) * Z x ^ p := by
          rw [← Real.rpow_add hZx, neg_add_cancel, Real.rpow_zero]
        _ ≤ Z x ^ (-p) * U x ^ p :=
          mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hZx.le _)
    nlinarith
  have hanti : AntitoneOn Φ (Set.Icc σ x₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc σ x₁) hΦ_cont
      (fun x hx ↦ (hΦ_deriv x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt)
      (fun x hx ↦ hΦ_nonpos x (by simpa only [interior_Icc] using hx))
  have hle : Φ x₁ ≤ Φ σ :=
    hanti (left_mem_Icc.mpr hx₁_gt.le) (right_mem_Icc.mpr hx₁_gt.le) hx₁_gt.le
  have hZσ : Z σ = c := by simp [Z]
  have hΦx₁_gt : K * x₁ < Φ x₁ := by
    dsimp [Φ]
    have hpos : 0 < Z x₁ ^ (1 - p) / (p - 1) :=
      div_pos (Real.rpow_pos_of_pos (hZ_pos x₁ (right_mem_Icc.mpr hx₁_gt.le)) _) hp1
    linarith
  have hΦσ_eq : Φ σ = c ^ (-(p - 1)) / (p - 1) + K * σ := by
    dsimp [Φ]
    rw [hZσ, show (1 - p : ℝ) = -(p - 1) by ring]
  have hK_lt : K * x₁ < c ^ (-(p - 1)) / (p - 1) + K * σ := hΦx₁_gt.trans_le (hle.trans_eq hΦσ_eq)
  have hx₁_lt : x₁ < σ + c ^ (-(p - 1)) / (K * (p - 1)) := by
    rw [← mul_lt_mul_iff_right₀ hK]
    calc
      K * x₁ < c ^ (-(p - 1)) / (p - 1) + K * σ := hK_lt
      _ = K * (σ + c ^ (-(p - 1)) / (K * (p - 1))) := by field_simp [hK.ne', hp1.ne']; ring
  exact lt_irrefl x₁ hx₁_lt

end VolterraComparison

/-! ### 5. Main Time-Derivative Blow-Up Theorem -/

section MainTheorem

private lemma positivity_integral_f {σ : ℝ} {f : ℝ → ℝ} (hσ : 0 < σ)
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hf_ne : f ≠ 0) :
    0 < (1 / 2 : ℝ) * ∫ y in (-σ)..σ, f y := by
  have hex : ∃ y₀ : ℝ, f y₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf_ne (funext h)
  obtain ⟨y₀, hy₀⟩ := hex
  have hy₀_mem : y₀ ∈ Set.Icc (-σ) σ := by
    have hcb : y₀ ∈ Metric.closedBall (0 : ℝ) σ := hf_supp (subset_tsupport f hy₀)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hcb
    exact hcb
  exact mul_pos (by norm_num) (intervalIntegral.integral_pos (by linarith) hf_cont.continuousOn
    (fun y _ ↦ hf_nn y) ⟨y₀, hy₀_mem, (hf_nn y₀).lt_of_ne' hy₀⟩)

private lemma positivity_integral_g {σ : ℝ} {g : ℝ → ℝ} (hσ : 0 < σ)
    (hg_cont : Continuous g) (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hg_nn : ∀ y : ℝ, 0 ≤ g y) (hg_ne : g ≠ 0) :
    0 < (1 / 4 : ℝ) * ∫ y in (-σ)..σ, (y + σ) * g y := by
  have hex : ∃ y₀ : ℝ, g y₀ ≠ 0 := by
    by_contra h; push Not at h; exact hg_ne (funext h)
  obtain ⟨y₀, hy₀⟩ := hex
  have hy₀_mem : y₀ ∈ Set.Icc (-σ) σ := by
    have hcb : y₀ ∈ Metric.closedBall (0 : ℝ) σ := hg_supp (subset_tsupport g hy₀)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hcb
    exact hcb
  have hg_pos : 0 < g y₀ := (hg_nn y₀).lt_of_ne' hy₀
  have hcl : y₀ ∈ closure (Set.Ioo (-σ) σ) := by
    rw [closure_Ioo (by linarith : -σ ≠ σ)]; exact hy₀_mem
  obtain ⟨y₁, hy₁_pos, hy₁_Ioo⟩ := mem_closure_iff.mp hcl (g ⁻¹' Set.Ioi 0)
    (isOpen_Ioi.preimage hg_cont) hg_pos
  have hint_pos : 0 < ∫ y in (-σ)..σ, (y + σ) * g y :=
    intervalIntegral.integral_pos (by linarith)
      ((continuous_id.add continuous_const).mul hg_cont).continuousOn
      (fun y hy ↦ mul_nonneg (by linarith [hy.1]) (hg_nn y))
      ⟨y₁, Set.Ioo_subset_Icc_self hy₁_Ioo, mul_pos (by linarith [hy₁_Ioo.1]) hy₁_pos⟩
  exact mul_pos (by norm_num) hint_pos

private lemma timeDeriv_forcing_lower_of_p {p σ M : ℝ} (hp : 1 < p) (hσ_pos : 0 < σ)
    (hM_pos : 0 < M) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_vanish : ∀ y : ℝ, σ < |y| → f y = 0)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hg_le_M : ∀ y : ℝ, g y ≤ M)
    {ε x : ℝ} (hε_pos : 0 < ε) (hε_le_εg : ε ≤ (1 / 2 : ℝ) ^ (1 / (p - 1)) / M)
    (hx_ge : σ ≤ x) :
    (0 ≤ TauCeti.PDE.dAlembert 0 (fun y ↦ ε * f y) (x + σ) x) ∧
      (∀ y : ℝ, (1 / 2 : ℝ) * (ε * g y) ≤ ε * g y - (ε * g y) ^ p) ∧
      ((1 / 4 : ℝ) * ∫ y in (-σ)..σ, (y + σ) * g y) * ε ≤
        TauCeti.PDE.dAlembert 0 (fun y ↦ ε * f y) (x + σ) x +
          TauCeti.PDE.waveDuhamel (fun _ y ↦ ε * g y - (ε * g y) ^ p) (x + σ) x ∧
      ((1 / 2 : ℝ) * ∫ y in (-σ)..σ, f y) * ε ≤
        TauCeti.PDE.dAlembert 0 (fun y ↦ ε * f y) (x + σ) x +
          TauCeti.PDE.waveDuhamel (fun _ y ↦ ε * g y - (ε * g y) ^ p) (x + σ) x := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hsmall : ∀ y : ℝ, (1 / 2 : ℝ) * (ε * g y) ≤ ε * g y - (ε * g y) ^ p := fun y ↦ by
    refine mul_sub_rpow_ge_half hp (mul_nonneg hε_pos.le (hg_nn y)) ?_
    calc
      ε * g y ≤ ε * M := mul_le_mul_of_nonneg_left (hg_le_M y) hε_pos.le
      _ ≤ ((1 / 2 : ℝ) ^ (1 / (p - 1)) / M) * M := mul_le_mul_of_nonneg_right hε_le_εg hM_pos.le
      _ = (1 / 2 : ℝ) ^ (1 / (p - 1)) := div_mul_cancel₀ _ hM_pos.ne'
  have hd_nonneg : 0 ≤ TauCeti.PDE.dAlembert 0 (fun y ↦ ε * f y) (x + σ) x := by
    have hd_eq : TauCeti.PDE.dAlembert 0 (fun y ↦ ε * f y) (x + σ) x =
        (2 : ℝ)⁻¹ * ∫ y in (x - (x + σ))..(x + (x + σ)), ε * f y := by
      simp [TauCeti.PDE.dAlembert_def]
    rw [hd_eq]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by linarith)
      fun y _ ↦ mul_nonneg hε_pos.le (hf_nn y))
  have ht0 : 0 ≤ x + σ := by linarith
  let w₂ : ℝ → ℝ → ℝ := fun _ y ↦ ε * g y - (ε * g y) ^ p
  have hw₂_cont : ContinuousOn (Function.uncurry w₂)
      (Set.Icc 0 (x + σ) ×ˢ Set.Icc (-σ) (2 * x + σ)) := by
    have hg_prod : ContinuousOn (fun q : ℝ × ℝ ↦ ε * g q.2)
        (Set.Icc 0 (x + σ) ×ˢ Set.Icc (-σ) (2 * x + σ)) :=
      (continuous_const.mul (hg.continuous.comp continuous_snd)).continuousOn
    exact hg_prod.sub (hg_prod.rpow_const fun _ _ ↦ Or.inr hp_pos.le)
  have hw₂_nn : 0 ≤ TauCeti.PDE.waveDuhamel w₂ (x + σ) x :=
    TauCeti.PDE.waveDuhamel_nonneg ht0 fun s _ y _ ↦
      (mul_nonneg (by norm_num) (mul_nonneg hε_pos.le (hg_nn y))).trans (hsmall y)
  refine ⟨hd_nonneg, hsmall, ?_, ?_⟩
  · have hmono : TauCeti.PDE.waveDuhamel (fun _ y ↦ (1 / 2 : ℝ) * ε * g y) (x + σ) x ≤
        TauCeti.PDE.waveDuhamel w₂ (x + σ) x := by
      have hw_small_cont : ContinuousOn (Function.uncurry (fun _ y : ℝ ↦ (1 / 2 : ℝ) * ε * g y))
          (Set.Icc 0 (x + σ) ×ˢ Set.Icc (x - (x + σ)) (x + (x + σ))) :=
        (continuous_const.mul (hg.continuous.comp continuous_snd)).continuousOn
      have hw₂_box : ContinuousOn (Function.uncurry w₂)
          (Set.Icc 0 (x + σ) ×ˢ Set.Icc (x - (x + σ)) (x + (x + σ))) := by
        rw [show x - (x + σ) = -σ by ring, show x + (x + σ) = 2 * x + σ by ring]
        exact hw₂_cont
      exact TauCeti.PDE.waveDuhamel_mono ht0 hw_small_cont hw₂_box fun _ _ y _ ↦ by
        simpa [mul_assoc] using hsmall y
    have hsmul : TauCeti.PDE.waveDuhamel (fun _ y ↦ (1 / 2 : ℝ) * ε * g y) (x + σ) x =
        ((1 / 2 : ℝ) * ε) * TauCeti.PDE.waveDuhamel (fun _ y ↦ g y) (x + σ) x := by
      have hg_uIcc : ContinuousOn (Function.uncurry (fun _ y : ℝ ↦ g y))
          (Set.uIcc 0 (x + σ) ×ˢ Set.uIcc (x - (x + σ)) (x + (x + σ))) :=
        (hg.continuous.comp continuous_snd).continuousOn
      have hfn : (fun (_ y : ℝ) ↦ (1 / 2 : ℝ) * ε * g y) =
          ((1 / 2 : ℝ) * ε) • (fun (_ y : ℝ) ↦ g y) := by ext _ y; simp [mul_assoc]
      rw [hfn, TauCeti.PDE.waveDuhamel_smul ((1 / 2 : ℝ) * ε) hg_uIcc, smul_eq_mul]
    have htri_g := waveDuhamel_lower_left_triangle_le hσ_pos hx_ge
      hg.continuous.continuousOn (fun y _ ↦ hg_nn y)
    have hmul_g : ((1 / 4 : ℝ) * ∫ y in (-σ)..σ, (y + σ) * g y) * ε ≤
        ((1 / 2 : ℝ) * ε) * TauCeti.PDE.waveDuhamel (fun _ y ↦ g y) (x + σ) x := by
      calc ((1 / 4 : ℝ) * ∫ y in (-σ)..σ, (y + σ) * g y) * ε
          = ((1 / 2 : ℝ) * ε) * ((1 / 2 : ℝ) * ∫ y in (-σ)..σ, (y + σ) * g y) := by ring
        _ ≤ ((1 / 2 : ℝ) * ε) * TauCeti.PDE.waveDuhamel (fun _ y ↦ g y) (x + σ) x :=
          mul_le_mul_of_nonneg_left htri_g (by positivity)
    linarith [hd_nonneg, hmul_g, hsmul, hmono]
  · have hd_eq : TauCeti.PDE.dAlembert 0 (fun y ↦ ε * f y) (x + σ) x =
        ((1 / 2 : ℝ) * ∫ y in (-σ)..σ, f y) * ε := by
      have hd_simp : TauCeti.PDE.dAlembert 0 (fun y ↦ ε * f y) (x + σ) x =
          (2 : ℝ)⁻¹ * ∫ y in (x - (x + σ))..(x + (x + σ)), ε * f y := by
        simp [TauCeti.PDE.dAlembert_def]
      rw [hd_simp, show x - (x + σ) = -σ by ring, show x + (x + σ) = 2 * x + σ by ring,
        intervalIntegral.integral_const_mul]
      have htail : ∫ y in σ..(2 * x + σ), f y = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith [hx_ge])]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        exact hf_vanish y (by rw [abs_of_pos (hσ_pos.trans hy.1)]; exact hy.1)
      have hsplit_f : ∫ y in (-σ)..(2 * x + σ), f y = ∫ y in (-σ)..σ, f y := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf.continuous.intervalIntegrable (-σ) σ)
          (hf.continuous.intervalIntegrable σ (2 * x + σ)), htail, add_zero]
      rw [hsplit_f]; ring
    linarith [hw₂_nn, hd_eq]

private lemma timeDeriv_volterra_ineq_of_p {p σ T M ε : ℝ} (hp : 1 < p) (hσ_pos : 0 < σ)
    (hT_pos : 0 < T) (hM_pos : 0 < M) (hε_pos : 0 < ε)
    (hε_le_εg : ε ≤ (1 / 2 : ℝ) ^ (1 / (p - 1)) / M)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_vanish : ∀ y : ℝ, σ < |y| → f y = 0) (hg_vanish : ∀ y : ℝ, σ < |y| → g y = 0)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x) (hg_le_M : ∀ y : ℝ, g y ≤ M)
    {v : ℝ → ℝ → ℝ}
    (hv : IsTimeDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x)) :
    let U : ℝ → ℝ := fun x ↦ timeAntideriv v x (x + σ)
    ContinuousOn U (Set.Ico σ (T - σ)) ∧
      (∀ x ∈ Set.Ico σ (T - σ), 0 ≤ U x) ∧
      (∀ x ∈ Set.Ico σ (T - σ),
        ((1 / 4 : ℝ) * ∫ y in (-σ)..σ, (y + σ) * g y) * ε +
          (1 / (2 * section4F p σ)) * ∫ y in σ..x, U y ^ p ≤ U x ∧
        ((1 / 2 : ℝ) * ∫ y in (-σ)..σ, f y) * ε +
          (1 / (2 * section4F p σ)) * ∫ y in σ..x, U y ^ p ≤ U x) := by
  intro U
  have hf₀_vanish : ∀ y : ℝ, σ < |y| → ε * f y = 0 := fun y hy ↦ by rw [hf_vanish y hy, mul_zero]
  have hg₀_vanish : ∀ y : ℝ, σ < |y| → ε * g y = 0 := fun y hy ↦ by rw [hg_vanish y hy, mul_zero]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hF_pos : 0 < section4F p σ := section4F_pos hp hσ_pos
  have hK_pos : 0 < 1 / (2 * section4F p σ) := div_pos one_pos (mul_pos two_pos hF_pos)
  have hU_cont : ContinuousOn U (Set.Ico σ (T - σ)) := by
    refine (contDiffOn_timeAntideriv hv.1).continuousOn.comp
      (Continuous.continuousOn (by fun_prop) :
        ContinuousOn (fun x : ℝ ↦ (x + σ, x)) (Set.Ico σ (T - σ))) fun x hx ↦ ?_
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, mem_univ x⟩
  have hvt_cont : ContinuousOn (fun q : ℝ × ℝ ↦ vtW v T q.2 q.1) (Set.Ico 0 T ×ˢ Set.univ) :=
    (continuousOn_derivsW hv.1).2.1.comp continuous_swap.continuousOn
      fun q hq ↦ ⟨mem_univ q.2, hq.1⟩
  have hU_nn : ∀ x ∈ Set.Ico σ (T - σ), 0 ≤ U x := fun x hx ↦ by
    have ht : x + σ ∈ Set.Ico 0 T := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨hd_nn, hsmall, _, _⟩ := timeDeriv_forcing_lower_of_p hp hσ_pos hM_pos hf hg hf_vanish
      hf_nn hg_nn hg_le_M hε_pos hε_le_εg hx.1
    rw [show U x = timeAntideriv v x (x + σ) from rfl,
      timeAntideriv_eq_dAlembert_add_waveDuhamel hp hT_pos hε_pos.le hg.continuous hg_nn hv ht x]
    have hw_nn : 0 ≤ TauCeti.PDE.waveDuhamel
        (fun s y ↦ |vtW v T y s| ^ p + ε * g y - (ε * g y) ^ p) (x + σ) x := by
      refine TauCeti.PDE.waveDuhamel_nonneg ht.1 fun s _ y _ ↦ ?_
      have hpow_nn : 0 ≤ |vtW v T y s| ^ p := by positivity
      have hgy_nn : 0 ≤ ε * g y - (ε * g y) ^ p :=
        (mul_nonneg (by norm_num) (mul_nonneg hε_pos.le (hg_nn y))).trans (hsmall y)
      linarith
    linarith
  refine ⟨hU_cont, hU_nn, fun x hx ↦ ?_⟩
  have ht : x + σ ∈ Set.Ico 0 T := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrep := timeAntideriv_eq_dAlembert_add_waveDuhamel hp hT_pos hε_pos.le hg.continuous
    hg_nn hv ht x
  let w₁ : ℝ → ℝ → ℝ := fun s y ↦ |vtW v T y s| ^ p
  let w₂ : ℝ → ℝ → ℝ := fun _ y ↦ ε * g y - (ε * g y) ^ p
  have hw₁_cont : ContinuousOn (Function.uncurry w₁)
      (Set.Icc 0 (x + σ) ×ˢ Set.Icc (-σ) (2 * x + σ)) :=
    ((hvt_cont.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le).mono
      (Set.prod_mono (fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩) (subset_univ _))
  have hw₂_cont : ContinuousOn (Function.uncurry w₂)
      (Set.Icc 0 (x + σ) ×ˢ Set.Icc (-σ) (2 * x + σ)) := by
    have hg_prod : ContinuousOn (fun q : ℝ × ℝ ↦ ε * g q.2)
        (Set.Icc 0 (x + σ) ×ˢ Set.Icc (-σ) (2 * x + σ)) :=
      (continuous_const.mul (hg.continuous.comp continuous_snd)).continuousOn
    exact hg_prod.sub (hg_prod.rpow_const fun _ _ ↦ Or.inr hp_pos.le)
  have hbox : Set.uIcc 0 (x + σ) ×ˢ Set.uIcc (x - (x + σ)) (x + (x + σ)) =
      Set.Icc 0 (x + σ) ×ˢ Set.Icc (-σ) (2 * x + σ) := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by linarith [ht.1] : x - (x + σ) ≤ x + (x + σ)),
      show x - (x + σ) = -σ by ring, show x + (x + σ) = 2 * x + σ by ring]
  have hsplit_duh : TauCeti.PDE.waveDuhamel
        (fun s y ↦ |vtW v T y s| ^ p + ε * g y - (ε * g y) ^ p) (x + σ) x =
      TauCeti.PDE.waveDuhamel w₁ (x + σ) x + TauCeti.PDE.waveDuhamel w₂ (x + σ) x := by
    have heq_fun : (fun s y ↦ |vtW v T y s| ^ p + ε * g y - (ε * g y) ^ p) = w₁ + w₂ := by
      ext s y; simp [w₁, w₂, add_sub_assoc]
    rw [heq_fun, TauCeti.PDE.waveDuhamel_add (hbox ▸ hw₁_cont) (hbox ▸ hw₂_cont)]
  have hw₁_tri : (1 / (2 * section4F p σ)) * ∫ y in σ..x, U y ^ p ≤
      TauCeti.PDE.waveDuhamel w₁ (x + σ) x := by
    have htri := waveDuhamel_triangle_le hσ_pos hx.1 hw₁_cont
      (fun s _ y _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hU_p_int : IntervalIntegrable (fun y ↦ U y ^ p) volume σ x :=
      ((hU_cont.mono (Set.Icc_subset_Ico_right hx.2)).rpow_const
        fun _ _ ↦ Or.inr hp_pos.le).intervalIntegrable_of_Icc hx.1
    have hW_int : IntervalIntegrable (fun y ↦ ∫ s in (y - σ)..(y + σ), w₁ s y) volume σ x := by
      have hw₁_sub : ContinuousOn (Function.uncurry w₁) (Set.Icc 0 (x + σ) ×ˢ Set.Icc σ x) :=
        hw₁_cont.mono (Set.prod_mono Subset.rfl fun y hy ↦
          ⟨by linarith [hy.1, hσ_pos], by linarith [hy.2, hx.1, hσ_pos]⟩)
      exact (intervalIntegral.continuousOn_integral_of_continuousOn hw₁_sub
        (Continuous.continuousOn (by fun_prop) : ContinuousOn (fun y : ℝ ↦ y - σ) (Set.Icc σ x))
        (Continuous.continuousOn (by fun_prop) : ContinuousOn (fun y : ℝ ↦ y + σ) (Set.Icc σ x))
        (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable_of_Icc hx.1
    have hint_mono : ∫ y in σ..x, U y ^ p ≤
        section4F p σ * ∫ y in σ..x, ∫ s in (y - σ)..(y + σ), w₁ s y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx.1 hU_p_int (hW_int.const_mul _) fun y hy ↦ ?_
      have hdiag := timeAntideriv_diag_abs_rpow_le hp (zero_le_one.trans hp.le) hσ_pos hv
        hf₀_vanish hg₀_vanish hy.1 (by linarith [hy.2, hx.2])
      simpa [U, w₁, abs_of_nonneg (hU_nn y ⟨hy.1, hy.2.trans_lt hx.2⟩)] using hdiag
    have hK_mul : (1 / (2 * section4F p σ)) * ∫ y in σ..x, U y ^ p ≤
        (1 / 2 : ℝ) * ∫ y in σ..x, ∫ s in (y - σ)..(y + σ), w₁ s y := by
      calc (1 / (2 * section4F p σ)) * ∫ y in σ..x, U y ^ p
          ≤ (1 / (2 * section4F p σ)) *
              (section4F p σ * ∫ y in σ..x, ∫ s in (y - σ)..(y + σ), w₁ s y) :=
            mul_le_mul_of_nonneg_left hint_mono hK_pos.le
        _ = (1 / 2 : ℝ) * ∫ y in σ..x, ∫ s in (y - σ)..(y + σ), w₁ s y := by
            field_simp [hF_pos.ne']
    exact hK_mul.trans htri
  obtain ⟨_, _, hCg_le, hCf_le⟩ := timeDeriv_forcing_lower_of_p hp hσ_pos hM_pos hf hg hf_vanish
    hf_nn hg_nn hg_le_M hε_pos hε_le_εg hx.1
  rw [show U x = timeAntideriv v x (x + σ) from rfl, hrep, hsplit_duh]
  exact ⟨by linarith, by linarith⟩

private lemma not_exists_timeDerivWaveSolOn_of_p {p σ : ℝ} (hp : 1 < p) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
      ¬ ∃ v : ℝ → ℝ → ℝ, IsTimeDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x) := by
  classical
  have hσ_pos : 0 < σ := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hf_vanish : ∀ y : ℝ, σ < |y| → f y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy.not_ge (by
      have := hf_supp h; rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this)
  have hg_vanish : ∀ y : ℝ, σ < |y| → g y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy.not_ge (by
      have := hg_supp h; rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this)
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall (0 : ℝ) σ).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hσ_pos.le⟩ hg.continuous.continuousOn
  let M : ℝ := g x_max + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [hg_nn x_max]
  have hg_le_M : ∀ y : ℝ, g y ≤ M := fun y ↦ by
    by_cases hy : σ < |y|
    · rw [hg_vanish y hy]; exact hM_pos.le
    · have hycb : y ∈ Metric.closedBall (0 : ℝ) σ := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact not_lt.mp hy
      exact (hx_max hycb).trans (le_add_of_nonneg_right zero_le_one)
  let Ctilde : ℝ :=
    if f = 0 then (1 / 4 : ℝ) * ∫ y in (-σ)..σ, (y + σ) * g y
    else (1 / 2 : ℝ) * ∫ y in (-σ)..σ, f y
  have hCtilde_pos : 0 < Ctilde := by
    dsimp [Ctilde]
    split_ifs with hf_zero
    · exact positivity_integral_g hσ_pos hg.continuous hg_supp hg_nn
        (hpos.resolve_left (not_not.mpr hf_zero))
    · exact positivity_integral_f hσ_pos hf.continuous hf_supp hf_nn hf_zero
  let K : ℝ := 1 / (2 * section4F p σ)
  have hF_pos : 0 < section4F p σ := section4F_pos hp hσ_pos
  have hK_pos : 0 < K := div_pos one_pos (mul_pos two_pos hF_pos)
  let C₁ : ℝ := 2 * section4F p σ * Ctilde ^ (-(p - 1)) / (p - 1)
  have hC₁_pos : 0 < C₁ :=
    div_pos (mul_pos (mul_pos two_pos hF_pos) (Real.rpow_pos_of_pos hCtilde_pos _)) hp1
  let ε₁ : ℝ := (C₁ / σ) ^ (1 / (p - 1))
  let εg : ℝ := (1 / 2 : ℝ) ^ (1 / (p - 1)) / M
  let ε₀ : ℝ := min ε₁ εg
  have hε₁_pos : 0 < ε₁ := Real.rpow_pos_of_pos (div_pos hC₁_pos hσ_pos) _
  have hεg_pos : 0 < εg := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hM_pos
  refine ⟨ε₀, lt_min hε₁_pos hεg_pos, 3 * C₁, mul_pos (by norm_num) hC₁_pos, ?_⟩
  rintro ε ⟨hε_pos, hε_le⟩ T hT ⟨v, hv⟩
  have hε_le_ε₁ : ε ≤ ε₁ := hε_le.trans (min_le_left _ _)
  have hε_le_εg : ε ≤ εg := hε_le.trans (min_le_right _ _)
  have hσ_le_C₁ : σ ≤ C₁ * ε ^ (-(p - 1)) := by
    have hpow : ε ^ (p - 1) ≤ C₁ / σ := by
      calc ε ^ (p - 1) ≤ ε₁ ^ (p - 1) := Real.rpow_le_rpow hε_pos.le hε_le_ε₁ hp1.le
        _ = C₁ / σ := by
          dsimp [ε₁]
          rw [← Real.rpow_mul (div_pos hC₁_pos hσ_pos).le, one_div_mul_cancel hp1.ne',
            Real.rpow_one]
    have hmul : σ * ε ^ (p - 1) ≤ C₁ := by rwa [le_div_iff₀ hσ_pos, mul_comm] at hpow
    rwa [Real.rpow_neg hε_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε_pos _)]
  have hT_pos : 0 < T :=
    (mul_nonneg (mul_nonneg (by norm_num) hC₁_pos.le)
      (Real.rpow_nonneg hε_pos.le _)).trans_lt hT
  have h2σ_lt_T : 2 * σ < T := by
    have hpos_term : 0 < C₁ * ε ^ (-(p - 1)) :=
      mul_pos hC₁_pos (Real.rpow_pos_of_pos hε_pos _)
    linarith
  obtain ⟨hU_cont, hU_nn, hU_vol_pair⟩ := timeDeriv_volterra_ineq_of_p hp hσ_pos hT_pos hM_pos
    hε_pos hε_le_εg hf hg hf_vanish hg_vanish hf_nn hg_nn hg_le_M hv
  have hU_vol : ∀ x ∈ Set.Ico σ (T - σ),
      Ctilde * ε + K * ∫ y in σ..x, timeAntideriv v y (y + σ) ^ p ≤ timeAntideriv v x (x + σ) := by
    intro x hx
    dsimp [Ctilde, K]
    split_ifs
    · exact (hU_vol_pair x hx).1
    · exact (hU_vol_pair x hx).2
  have hbound := blowup_volterra_power_bound hp (mul_pos hCtilde_pos hε_pos) hK_pos
    hU_cont hU_nn hU_vol
  have hC₁_eq : (Ctilde * ε) ^ (-(p - 1)) / (K * (p - 1)) = C₁ * ε ^ (-(p - 1)) := by
    rw [Real.mul_rpow hCtilde_pos.le hε_pos.le]
    dsimp [C₁, K]
    field_simp [hF_pos.ne', hp1.ne']
  rw [hC₁_eq] at hbound
  have hT_le : T ≤ 2 * σ + C₁ * ε ^ (-(p - 1)) := by linarith
  have hT_le3 : T ≤ 3 * C₁ * ε ^ (-(p - 1)) := by linarith [hσ_le_C₁]
  exact not_lt_of_ge hT_le3 hT

/-- **Main blow-up theorem for the time-derivative quasilinear wave equation**
(`\label{thm:t-derivative}` on `[0, T)`): for any `p > 1`, `A > 0`, `σ ≥ 1`, and nonnegative
compactly supported `(f, g) ∈ C_0^2 × C_0^1` with `f ≠ 0 ∨ g ≠ 0`, there exist `ε₀ > 0` and
`C > 0` such that for all `0 < ε ≤ ε₀` and `T > C ε^{-(p - 1)}`, no classical solution
`IsTimeDerivWaveSolOn p A T v (ε f) (ε g)` exists. -/
theorem not_exists_timeDerivWaveSolOn_of_blowup
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
      ¬ ∃ v : ℝ → ℝ → ℝ, IsTimeDerivWaveSolOn p A T v (fun x ↦ ε * f x) (fun x ↦ ε * g x) := by
  obtain ⟨ε₀', hε₀', C', hC', hblow⟩ :=
    not_exists_timeDerivWaveSolOn_of_p hp hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  let α : ℝ := (A / p) ^ (1 / (p - 1))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hA (zero_lt_one.trans hp)) _
  refine ⟨ε₀' / α, div_pos hε₀' hα_pos, C' * α ^ (-(p - 1)),
    mul_pos hC' (Real.rpow_pos_of_pos hα_pos _), ?_⟩
  rintro ε ⟨hε_pos, hε_le⟩ T hT ⟨v, hv⟩
  have hαε_mem : α * ε ∈ Set.Ioc 0 ε₀' := by
    refine ⟨mul_pos hα_pos hε_pos, ?_⟩
    calc
      α * ε ≤ α * (ε₀' / α) := mul_le_mul_of_nonneg_left hε_le hα_pos.le
      _ = ε₀' := mul_div_cancel₀ _ hα_pos.ne'
  have hT' : C' * (α * ε) ^ (-(p - 1)) < T := by
    rwa [Real.mul_rpow hα_pos.le hε_pos.le, ← mul_assoc]
  have hv' : IsTimeDerivWaveSolOn p p T (fun x t ↦ α * v x t)
      (fun x ↦ (α * ε) * f x) (fun x ↦ (α * ε) * g x) := by
    simpa only [mul_assoc] using hv.scale_eps hp hA
  exact hblow (α * ε) hαε_mem T hT' ⟨fun x t ↦ α * v x t, hv'⟩

end MainTheorem

end Papers.arxiv_2404_06274

end
