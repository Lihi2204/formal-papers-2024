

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

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Spatial Antiderivative and Duhamel Representation for the 1D Space-Derivative Wave Equation

This module establishes the spatial-antiderivative reduction for Section 3 of Yuki Haruyama and
Hiroyuki Takamura, *Blow-up of classical solutions of quasilinear wave equations in one space
dimension* (`main.tex`, `arXiv:2404.06274`).

Given a classical `C²` solution `v : ℝ → ℝ → ℝ` on `ℝ × [0, T)` of the space-derivative
quasilinear Cauchy problem

`v_{tt} - v_{xx} = A |v_x|^{p - 2} v_x v_{xx}` in `ℝ × (0, T)`,
`v(x, 0) = ε f(x)`, `v_t(x, 0) = ε g(x)` for `x ∈ ℝ`,

with `p > 1` and compactly supported data, we establish:
1. Within-domain derivative regularity projections for `IsSpaceDerivWaveSolOn`
   (`continuous_initial_vel`, `continuousOn_deriv_space`, `continuousOn_deriv_deriv_space`,
   `hasDerivAt_deriv_space`), spatial translation invariance (`.shift`), and closed light-cone
   vanishing (`.eq_zero_of_abs_ge`).
2. The spatial antiderivative `spaceAntideriv v x t = ∫ y in Set.Iic x, v y t`, its half-line
   vanishing (`spaceAntideriv_eq_zero_of_le`), slice integrability
   (`integrableOn_spaceAntideriv_slice`), joint `C²` regularity up to `t = 0`
   (`contDiffOn_spaceAntideriv`), inhomogeneous wave equation `u_{tt} - u_{xx} = |v_x|^p`
   (`deriv_deriv_spaceAntideriv_sub_eq`), Duhamel representation
   (`spaceAntideriv_eq_dAlembert_add_waveDuhamel`), and nonnegativity (`spaceAntideriv_nonneg`).

## Main declarations

* `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn.shift`,
  `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn.eq_zero_of_abs_ge`,
  `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn.continuous_initial_pos`,
  `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn.continuous_initial_vel`,
  `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn.continuousOn_deriv_space`,
  `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn.continuousOn_deriv_deriv_space`,
  `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn.hasDerivAt_space`,
  `Papers.arxiv_2404_06274.IsSpaceDerivWaveSolOn.hasDerivAt_deriv_space`
* `Papers.arxiv_2404_06274.spaceAntideriv`, `Papers.arxiv_2404_06274.spaceAntideriv_def`,
  `Papers.arxiv_2404_06274.spaceAntideriv_eq_zero_of_le`,
  `Papers.arxiv_2404_06274.integrableOn_spaceAntideriv_slice`,
  `Papers.arxiv_2404_06274.contDiffOn_spaceAntideriv`,
  `Papers.arxiv_2404_06274.hasDerivAt_spaceAntideriv_space`,
  `Papers.arxiv_2404_06274.deriv_deriv_spaceAntideriv_sub_eq`,
  `Papers.arxiv_2404_06274.spaceAntideriv_eq_dAlembert_add_waveDuhamel`,
  `Papers.arxiv_2404_06274.spaceAntideriv_nonneg`

## Source correspondence

* `main.tex` (`arXiv:2404.06274`):
  - Spatial translation invariance (Section 3, line 383): `IsSpaceDerivWaveSolOn.shift`
  - `\label{supp_v}` (closed boundary): `IsSpaceDerivWaveSolOn.eq_zero_of_abs_ge`
  - `\label{u1}`, `\label{supp_u1}`: `spaceAntideriv`, `spaceAntideriv_eq_zero_of_le`,
    `contDiffOn_spaceAntideriv`
  - `\label{eq:integral}`, `\label{u_0L}`: `deriv_deriv_spaceAntideriv_sub_eq`,
    `spaceAntideriv_eq_dAlembert_add_waveDuhamel`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_06274

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval intervalIntegral

/-! ### 1. Within-Domain Derivatives, Spatial Shift, and Closed Light Cone -/

section WithinDerivsAndShift

private def vxW (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) (x, t) (1, 0)

private def vtW (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T) (x, t) (0, 1)

private def vxxW (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (Set.univ ×ˢ Set.Ico 0 T) (x, t) (1, 0) (1, 0)

private def vttW (v : ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  fderivWithin ℝ (fderivWithin ℝ (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    (Set.univ ×ˢ Set.Ico 0 T) (x, t) (0, 1) (0, 1)

private lemma uniqueDiffOn_univ_Ico (T : ℝ) :
    UniqueDiffOn ℝ ((Set.univ : Set ℝ) ×ˢ Set.Ico 0 T) :=
  (uniqueDiffOn_univ : UniqueDiffOn ℝ (Set.univ : Set ℝ)).prod (uniqueDiffOn_Ico 0 T)

private lemma continuousOn_derivsW {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T)) :
    ContinuousOn (Function.uncurry (vxW v T)) (Set.univ ×ˢ Set.Ico 0 T) ∧
      ContinuousOn (Function.uncurry (vtW v T)) (Set.univ ×ˢ Set.Ico 0 T) ∧
      ContinuousOn (Function.uncurry (vxxW v T)) (Set.univ ×ˢ Set.Ico 0 T) ∧
      ContinuousOn (Function.uncurry (vttW v T)) (Set.univ ×ˢ Set.Ico 0 T) := by
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ico 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ_Ico T
  have hD1 : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry v) S) S :=
    hv.fderivWithin hS (by norm_num)
  have hD1_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry v) S) S := hD1.continuousOn
  have hD2_cont : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry v) S) S) S :=
    hD1.continuousOn_fderivWithin hS le_rfl
  exact ⟨hD1_cont.clm_apply continuousOn_const, hD1_cont.clm_apply continuousOn_const,
    (hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const,
    (hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const⟩

private lemma hasDerivAt_space_vxW_vxxW {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ v y s) (vxW v T x s) x ∧
      HasDerivAt (fun y ↦ vxW v T y s) (vxxW v T x s) x := by
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ico 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ_Ico T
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
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ_Ico T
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

private lemma deriv_space_eq_vxW {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) (x : ℝ) :
    deriv (fun y ↦ v y s) x = vxW v T x s :=
  (hasDerivAt_space_vxW_vxxW hv hs x).1.deriv

private lemma deriv_deriv_space_eq_vxxW {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) (x : ℝ) :
    deriv (deriv (fun y ↦ v y s)) x = vxxW v T x s := by
  have hdx : (deriv fun y ↦ v y s) = fun y ↦ vxW v T y s :=
    funext fun y ↦ deriv_space_eq_vxW hv hs y
  rw [hdx]
  exact (hasDerivAt_space_vxW_vxxW hv hs x).2.deriv

private lemma derivs_eq_of_mem_Ioo {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (Set.univ ×ˢ Set.Ico 0 T))
    {s : ℝ} (hs : s ∈ Set.Ioo 0 T) (x : ℝ) :
    deriv (fun y ↦ v y s) x = vxW v T x s ∧
      deriv (fun r ↦ deriv (v x) r) s = vttW v T x s ∧
      deriv (deriv (fun y ↦ v y s)) x = vxxW v T x s := by
  have hIco_nhds : Set.Ico 0 T ∈ 𝓝 s :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Set.Ioo_subset_Ico_self
  obtain ⟨_, hvtt⟩ := hasDerivWithinAt_time_vtW_vttW hv x (Set.Ioo_subset_Ico_self hs)
  have hvtt_at : HasDerivAt (fun r ↦ vtW v T x r) (vttW v T x s) s := hvtt.hasDerivAt hIco_nhds
  have hev : deriv (v x) =ᶠ[𝓝 s] fun r ↦ vtW v T x r := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    have hIco_r : Set.Ico 0 T ∈ 𝓝 r :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Set.Ioo_subset_Ico_self
    exact ((hasDerivWithinAt_time_vtW_vttW hv x (Set.Ioo_subset_Ico_self hr)).1.hasDerivAt
      hIco_r).deriv
  refine ⟨deriv_space_eq_vxW hv (Set.Ioo_subset_Ico_self hs) x, ?_,
    deriv_deriv_space_eq_vxxW hv (Set.Ioo_subset_Ico_self hs) x⟩
  rw [hev.deriv_eq, hvtt_at.deriv]

/-- Continuity of the initial velocity profile `g₀` for any solution `IsSpaceDerivWaveSolOn`
when `0 < T`. -/
theorem IsSpaceDerivWaveSolOn.continuous_initial_vel {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hT : 0 < T) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) : Continuous g₀ := by
  obtain ⟨_, hvt_cont, _, _⟩ := continuousOn_derivsW hv.1
  have hvt0 : g₀ = fun y ↦ vtW v T y 0 := funext fun y ↦ by
    rw [vtW_zero_eq hT hv.1 y, hv.initial_vel y]
  rw [hvt0, ← continuousOn_univ]
  exact hvt_cont.comp (continuousOn_id.prodMk continuousOn_const)
    fun y _ ↦ ⟨mem_univ y, ⟨le_rfl, hT⟩⟩

/-- Continuity of the initial displacement profile `f₀` for any solution
`IsSpaceDerivWaveSolOn` when `0 < T`. -/
theorem IsSpaceDerivWaveSolOn.continuous_initial_pos {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hT : 0 < T) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) : Continuous f₀ := by
  have hf0 : f₀ = fun y ↦ v y 0 := funext fun y ↦ (hv.initial_pos y).symm
  rw [hf0, ← continuousOn_univ]
  exact hv.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    fun y _ ↦ ⟨mem_univ y, ⟨le_rfl, hT⟩⟩

/-- Joint continuity of the spatial derivative `(s, y) ↦ deriv (fun z ↦ v z s) y` on
`Set.Ico 0 T ×ˢ Set.univ`. -/
theorem IsSpaceDerivWaveSolOn.continuousOn_deriv_space {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) :
    ContinuousOn (Function.uncurry (fun s y ↦ deriv (fun z ↦ v z s) y))
      (Set.Ico 0 T ×ˢ Set.univ) := by
  have hvx_swap : ContinuousOn (fun q : ℝ × ℝ ↦ vxW v T q.2 q.1) (Set.Ico 0 T ×ˢ Set.univ) :=
    (continuousOn_derivsW hv.1).1.comp continuous_swap.continuousOn
      fun q hq ↦ ⟨mem_univ q.2, hq.1⟩
  refine hvx_swap.congr fun q hq ↦ ?_
  exact deriv_space_eq_vxW hv.1 hq.1 q.2

/-- Joint continuity of the second spatial derivative `(s, y) ↦ deriv (deriv (fun z ↦ v z s)) y`
on `Set.Ico 0 T ×ˢ Set.univ`. -/
theorem IsSpaceDerivWaveSolOn.continuousOn_deriv_deriv_space {p A T : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) :
    ContinuousOn (Function.uncurry (fun s y ↦ deriv (deriv (fun z ↦ v z s)) y))
      (Set.Ico 0 T ×ˢ Set.univ) := by
  have hvxx_swap : ContinuousOn (fun q : ℝ × ℝ ↦ vxxW v T q.2 q.1) (Set.Ico 0 T ×ˢ Set.univ) :=
    (continuousOn_derivsW hv.1).2.2.1.comp continuous_swap.continuousOn
      fun q hq ↦ ⟨mem_univ q.2, hq.1⟩
  refine hvxx_swap.congr fun q hq ↦ ?_
  exact deriv_deriv_space_eq_vxxW hv.1 hq.1 q.2

/-- Spatial differentiability of `y ↦ v y s` for every `s ∈ [0, T)`. -/
theorem IsSpaceDerivWaveSolOn.hasDerivAt_space {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) {s : ℝ} (hs : s ∈ Set.Ico 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ v y s) (deriv (fun z ↦ v z s) x) x := by
  have hd := (hasDerivAt_space_vxW_vxxW hv.1 hs x).1
  rwa [← deriv_space_eq_vxW hv.1 hs x] at hd

/-- Spatial differentiability of `y ↦ deriv (fun z ↦ v z s) y` for every `s ∈ [0, T)`. -/
theorem IsSpaceDerivWaveSolOn.hasDerivAt_deriv_space {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) {s : ℝ} (hs : s ∈ Set.Ico 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ v z s) y) (deriv (deriv (fun z ↦ v z s)) x) x := by
  have hd := (hasDerivAt_space_vxW_vxxW hv.1 hs x).2
  have heq : (fun y ↦ vxW v T y s) = fun y ↦ deriv (fun z ↦ v z s) y :=
    funext fun y ↦ (deriv_space_eq_vxW hv.1 hs y).symm
  rw [← deriv_deriv_space_eq_vxxW hv.1 hs x] at hd
  exact heq ▸ hd

/-- Spatial shift invariance of `IsSpaceDerivWaveSolOn`: translating `x ↦ x + a` preserves
solutions and initial data. -/
theorem IsSpaceDerivWaveSolOn.shift {p A T : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ} (a : ℝ)
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀) :
    IsSpaceDerivWaveSolOn p A T (fun x t ↦ v (x + a) t)
      (fun x ↦ f₀ (x + a)) (fun x ↦ g₀ (x + a)) := by
  refine ⟨hv.1.comp (contDiff_fst.add contDiff_const |>.prodMk contDiff_snd).contDiffOn
    fun q hq ↦ ⟨mem_univ _, hq.2⟩, fun t ht x ↦ ?_,
    fun x ↦ hv.initial_pos (x + a), fun x ↦ hv.initial_vel (x + a)⟩
  have hdx1 : deriv (fun y ↦ v (y + a) t) = fun y ↦ deriv (fun z ↦ v z t) (y + a) := by
    ext y
    exact deriv_comp_add_const (fun z ↦ v z t) a y
  rw [hdx1]
  have hdx2 : deriv (fun y ↦ deriv (fun z ↦ v z t) (y + a)) x =
      deriv (deriv (fun z ↦ v z t)) (x + a) :=
    deriv_comp_add_const (deriv (fun z ↦ v z t)) a x
  rw [hdx2]
  simpa using hv.pde ht (x + a)

/-- Closed light-cone vanishing for `IsSpaceDerivWaveSolOn`: if `f₀, g₀` vanish for `|y| > σ`,
then `v x t = 0` whenever `t ∈ [0, T)` and `t + σ ≤ |x|`. -/
theorem IsSpaceDerivWaveSolOn.eq_zero_of_abs_ge {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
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

end WithinDerivsAndShift

/-! ### 2. Spatial Antiderivative, Regularity, Wave PDE, and Duhamel Representation -/

section SpaceAntideriv

/-- Spatial antiderivative `u(x, t) = ∫ y in Set.Iic x, v y t` from `\label{u1}`. -/
def spaceAntideriv (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y in Set.Iic x, v y t

/-- Definitional unfolding of `spaceAntideriv`. -/
theorem spaceAntideriv_def (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceAntideriv v x t = ∫ y in Set.Iic x, v y t := rfl

private lemma spaceAntideriv_eq_intervalIntegral_of_vanish {v : ℝ → ℝ → ℝ} {t L x : ℝ}
    (hv_cont : Continuous fun y ↦ v y t) (hvanish : ∀ y : ℝ, y ≤ -L → v y t = 0) :
    spaceAntideriv v x t = ∫ y in (-L)..x, v y t := by
  rw [spaceAntideriv_def]
  rcases le_or_gt x (-L) with hxL | hxL
  · have hleft : ∫ y in Set.Iic x, v y t = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hvanish y (hy.trans hxL)
    have hright : ∫ y in (-L)..x, v y t = 0 := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxL]
      refine neg_eq_zero.mpr (MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_)
      exact hvanish y hy.2
    rw [hleft, hright]
  · have hunion : Set.Iic x = Set.Iic (-L) ∪ Set.Ioc (-L) x := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hy ↦ (le_or_gt y (-L)).imp_right fun hgt ↦ ⟨hgt, hy⟩,
        fun h ↦ h.elim (fun hy ↦ hy.trans hxL.le) And.right⟩
    have hdisj : Disjoint (Set.Iic (-L)) (Set.Ioc (-L) x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
    have hint1 : IntegrableOn (fun y ↦ v y t) (Set.Iic (-L)) volume :=
      (integrableOn_zero (s := Set.Iic (-L)) (μ := volume)).congr_fun
        (fun y hy ↦ (hvanish y hy).symm) measurableSet_Iic
    have hint2 : IntegrableOn (fun y ↦ v y t) (Set.Ioc (-L) x) volume :=
      (hv_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hzero1 : ∫ y in Set.Iic (-L), v y t = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hvanish y hy
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
      hzero1, zero_add, intervalIntegral.integral_of_le hxL.le]

/-- Half-line support property (`\label{supp_u1}`) for `spaceAntideriv`: when initial data are
supported in `[-σ, σ]` (`0 ≤ σ`), `spaceAntideriv v x t = 0` for `t ∈ [0, T)` and `x ≤ -t - σ`. -/
theorem spaceAntideriv_eq_zero_of_le {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {t x : ℝ} (ht : t ∈ Set.Ico 0 T) (hx : x ≤ -t - σ) :
    spaceAntideriv v x t = 0 := by
  rw [spaceAntideriv_def]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  have hy_le : y ≤ x := hy
  have hy_nonpos : y ≤ 0 := by linarith [ht.1]
  have hy_abs : t + σ ≤ |y| := by
    rw [abs_of_nonpos hy_nonpos]
    linarith
  exact hv.eq_zero_of_abs_ge hp hA hf₀ hg₀ ht hy_abs

/-- Integrability of `y ↦ v y t` on `Set.Iic x` for `t ∈ [0, T)` under finite propagation
speed. -/
theorem integrableOn_spaceAntideriv_slice {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : ℝ) :
    IntegrableOn (fun y ↦ v y t) (Set.Iic x) volume := by
  let L : ℝ := t + σ
  have hv_cont : Continuous fun y ↦ v y t := by
    rw [← continuousOn_univ]
    exact hv.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y _ ↦ ⟨mem_univ y, ht⟩
  have hvanish : ∀ y : ℝ, y ≤ -L → v y t = 0 := fun y hy ↦ by
    have hy_abs : t + σ ≤ |y| := by
      rw [abs_of_nonpos (hy.trans (by linarith [ht.1]))]
      dsimp [L] at hy
      linarith
    exact hv.eq_zero_of_abs_ge hp hA hf₀ hg₀ ht hy_abs
  rcases le_or_gt x (-L) with hxL | hxL
  · exact (integrableOn_zero (s := Set.Iic x) (μ := volume)).congr_fun
      (fun y (hy : y ≤ x) ↦ (hvanish y (hy.trans hxL)).symm) measurableSet_Iic
  · have hunion : Set.Iic x = Set.Iic (-L) ∪ Set.Ioc (-L) x := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hy ↦ (le_or_gt y (-L)).imp_right fun hgt ↦ ⟨hgt, hy⟩,
        fun h ↦ h.elim (fun hy ↦ hy.trans hxL.le) And.right⟩
    rw [hunion]
    exact ((integrableOn_zero (s := Set.Iic (-L)) (μ := volume)).congr_fun
      (fun y (hy : y ≤ -L) ↦ (hvanish y hy).symm) measurableSet_Iic).union
      ((hv_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)

/-- `spaceAntideriv` (in time-first order `(t, x)`) is `C²` on `Set.Ico 0 T ×ˢ Set.univ` whenever
`v` solves the space-derivative wave equation with compactly supported initial data. -/
theorem contDiffOn_spaceAntideriv {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0) :
    ContDiffOn ℝ 2 (Function.uncurry (fun t x ↦ spaceAntideriv v x t))
      (Set.Ico 0 T ×ˢ Set.univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  let T₀ : ℝ := (t₀ + T) / 2
  have ht₀_T₀ : t₀ < T₀ := by dsimp [T₀]; linarith [ht₀.2]
  have hT₀_T : T₀ < T := by dsimp [T₀]; linarith [ht₀.2]
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; linarith [ht₀.1, ht₀.2]
  let L : ℝ := T₀ + σ
  let s : Set (ℝ × ℝ) := Set.Ico 0 T₀ ×ˢ Set.univ
  let W : Set ((ℝ × ℝ) × ℝ) := s ×ˢ Set.Icc (0 : ℝ) 1
  have hs : Convex ℝ s := (convex_Ico 0 T₀).prod convex_univ
  have hsu : UniqueDiffOn ℝ s := (uniqueDiffOn_Ico 0 T₀).prod uniqueDiffOn_univ
  have hW : UniqueDiffOn ℝ W := hsu.prod (uniqueDiffOn_Icc zero_lt_one)
  have hcomp_cd : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ (-L + (q.1.2 + L) * q.2, q.1.1)) := by
    fun_prop
  have hF : ContDiffOn ℝ (2 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Function.uncurry v (-L + (q.1.2 + L) * q.2, q.1.1)) W := by
    refine hv.1.comp hcomp_cd.contDiffOn ?_
    rintro ⟨⟨t, x⟩, θ⟩ ⟨⟨ht, _⟩, _⟩
    exact ⟨mem_univ _, ht.1, ht.2.trans hT₀_T⟩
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
      (fun p : ℝ × ℝ ↦ ∫ θ : Set.Icc (0 : ℝ) 1, (1 : ℝ) • v (-L + (p.2 + L) * θ.1) p.1 ∂μ) s :=
    hs.contDiffOn_integral_smul_of_contDiffOn hg_int continuous_subtype_val hsu hW hF
      (fun _ hx θ ↦ ⟨hx, θ.2⟩)
  have hmul_cd : ContDiffOn ℝ 2
      (fun p : ℝ × ℝ ↦
        (p.2 + L) * ∫ θ : Set.Icc (0 : ℝ) 1, (1 : ℝ) • v (-L + (p.2 + L) * θ.1) p.1 ∂μ) s :=
    (contDiffOn_snd.add contDiffOn_const).mul hint_cd
  have hcongr_cd : ContDiffOn ℝ 2 (Function.uncurry (fun t x ↦ spaceAntideriv v x t)) s := by
    refine hmul_cd.congr ?_
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have htT : t ∈ Set.Ico 0 T := ⟨ht.1, ht.2.trans hT₀_T⟩
    have hv_slice : Continuous fun y ↦ v y t := by
      rw [← continuousOn_univ]
      exact hv.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y _ ↦ ⟨mem_univ y, htT⟩
    have hvanish : ∀ y : ℝ, y ≤ -L → v y t = 0 := fun y hy ↦ by
      have hy_abs : t + σ ≤ |y| := by
        rw [abs_of_nonpos (hy.trans (by dsimp [L]; linarith [hT₀_pos, hσ]))]
        dsimp [L] at hy
        linarith [ht.2]
      exact hv.eq_zero_of_abs_ge hp hA hf₀ hg₀ htT hy_abs
    simp only [Function.uncurry_apply_pair, smul_eq_mul, one_mul]
    rw [spaceAntideriv_eq_intervalIntegral_of_vanish hv_slice hvanish,
      MeasureTheory.integral_subtype_comap measurableSet_Icc (fun θ : ℝ ↦ v (-L + (x + L) * θ) t),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, neg_add_cancel_comm_assoc] using
      (intervalIntegral.smul_integral_comp_add_mul (f := fun r ↦ v r t) (x + L) (-L)
        (a := 0) (b := 1)).symm
  have hs_mem : s ∈ 𝓝[Set.Ico 0 T ×ˢ Set.univ] (t₀, x₀) := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio T₀ ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ,
      ⟨ht₀_T₀, mem_univ x₀⟩, ?_⟩
    rintro ⟨t, x⟩ ⟨ht1, ht2⟩
    exact ⟨⟨ht2.1.1, ht1.1⟩, mem_univ x⟩
  exact (hcongr_cd (t₀, x₀) ⟨⟨ht₀.1, ht₀_T₀⟩, mem_univ x₀⟩).mono_of_mem_nhdsWithin hs_mem

/-- Spatial derivative of `spaceAntideriv v · t` equals `v · t`. -/
theorem hasDerivAt_spaceAntideriv_space {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ spaceAntideriv v y t) (v x t) x := by
  let L : ℝ := t + σ + |x| + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith [ht.1, hσ, abs_nonneg x]
  have hv_cont : Continuous fun y ↦ v y t := by
    rw [← continuousOn_univ]
    exact hv.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y _ ↦ ⟨mem_univ y, ht⟩
  have hvanish : ∀ y : ℝ, y ≤ -L → v y t = 0 := fun y hy ↦ by
    have hy_abs : t + σ ≤ |y| := by
      rw [abs_of_nonpos (hy.trans (by linarith))]
      dsimp [L] at hy
      linarith [abs_nonneg x]
    exact hv.eq_zero_of_abs_ge hp hA hf₀ hg₀ ht hy_abs
  have hd : HasDerivAt (fun y ↦ ∫ z in (-L)..y, v z t) (v x t) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hv_cont.intervalIntegrable _ _)
      (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt).hasDerivAt
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact spaceAntideriv_eq_intervalIntegral_of_vanish hv_cont hvanish

private lemma spaceAntideriv_zero_time {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    (hT : 0 < T) (x : ℝ) :
    spaceAntideriv v x 0 = ∫ y in (-σ)..x, f₀ y := by
  have hv_cont : Continuous fun y ↦ v y 0 := by
    rw [← continuousOn_univ]
    exact hv.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y _ ↦ ⟨mem_univ y, ⟨le_rfl, hT⟩⟩
  have hvanish : ∀ y : ℝ, y ≤ -σ → v y 0 = 0 := fun y hy ↦ by
    have hy_abs : 0 + σ ≤ |y| := by
      rw [abs_of_nonpos (hy.trans (by linarith [hσ]))]
      linarith
    exact hv.eq_zero_of_abs_ge hp hA hf₀ hg₀ ⟨le_rfl, hT⟩ hy_abs
  rw [spaceAntideriv_eq_intervalIntegral_of_vanish hv_cont hvanish]
  exact intervalIntegral.integral_congr fun y _ ↦ hv.initial_pos y

private lemma spaceAntideriv_initial_vel {p A T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hT : 0 < T)
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0) (x : ℝ) :
    derivWithin (fun s ↦ spaceAntideriv v x s) (Set.Ici 0) 0 = ∫ y in (-σ)..x, g₀ y := by
  let T₀ : ℝ := T / 2
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; positivity
  have hT₀_lt : T₀ < T := by dsimp [T₀]; linarith
  let L : ℝ := max (T₀ + σ) (|x| + 1)
  have hL_ge : T₀ + σ ≤ L := le_max_left _ _
  have hLx : -L ≤ x := by linarith [neg_le_abs x, le_max_right (T₀ + σ) (|x| + 1)]
  obtain ⟨_, hvt_cont, _, _⟩ := continuousOn_derivsW hv.1
  have hv_box : ContinuousOn (Function.uncurry v) (Set.Icc (-L) x ×ˢ Set.Icc 0 T₀) :=
    hv.1.continuousOn.mono (Set.prod_mono (subset_univ _)
      fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀_lt⟩)
  have hvt_box : ContinuousOn (Function.uncurry (vtW v T)) (Set.Icc (-L) x ×ˢ Set.Icc 0 T₀) :=
    hvt_cont.mono (Set.prod_mono (subset_univ _) fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀_lt⟩)
  have hderiv : ∀ y ∈ Set.Icc (-L) x, ∀ s ∈ Set.Icc 0 T₀,
      HasDerivWithinAt (fun τ ↦ v y τ) (vtW v T y s) (Set.Icc 0 T₀) s := fun y _ s hs ↦
    (hasDerivWithinAt_time_vtW_vttW hv.1 y ⟨hs.1, hs.2.trans_lt hT₀_lt⟩).1.mono
      fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt hT₀_lt⟩
  have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
    (F := v) (Ft := vtW v T) (r := fun _ ↦ -L) (s := fun _ ↦ x) (t₀ := 0)
    hv_box hvt_box hderiv ⟨le_rfl, hT₀_pos.le⟩
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, hLx⟩)
    (Eventually.of_forall fun _ ↦ ⟨hLx, le_rfl⟩)
    (hasDerivWithinAt_const 0 (Set.Icc 0 T₀) (-L))
    (hasDerivWithinAt_const 0 (Set.Icc 0 T₀) x)
  have hev : (fun s ↦ ∫ y in (-L)..x, v y s) =ᶠ[𝓝[Set.Ici 0] 0]
      fun s ↦ spaceAntideriv v x s := by
    have hmem : Set.Ico 0 T₀ ∈ 𝓝[Set.Ici 0] (0 : ℝ) := by
      rw [← Ici_inter_Iio]
      exact inter_mem_nhdsWithin (Set.Ici 0) (isOpen_Iio.mem_nhds hT₀_pos)
    filter_upwards [hmem] with s hs
    have hsT : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans hT₀_lt⟩
    have hv_slice : Continuous fun y ↦ v y s := by
      rw [← continuousOn_univ]
      exact hv.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y _ ↦ ⟨mem_univ y, hsT⟩
    have hvanish : ∀ y : ℝ, y ≤ -L → v y s = 0 := fun y hy ↦ by
      have hy_abs : s + σ ≤ |y| := by
        rw [abs_of_nonpos (hy.trans (by linarith))]
        linarith [hy, hs.2, hL_ge]
      exact hv.eq_zero_of_abs_ge hp hA hf₀ hg₀ hsT hy_abs
    exact (spaceAntideriv_eq_intervalIntegral_of_vanish hv_slice hvanish).symm
  have hmem0 : Set.Icc 0 T₀ ∈ 𝓝[Set.Ici 0] (0 : ℝ) := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin (Set.Ici 0) (Filter.mem_of_superset (isOpen_Iio.mem_nhds hT₀_pos)
      Set.Iio_subset_Iic_self)
  have hd_space := ((hleib.mono_of_mem_nhdsWithin hmem0).congr_of_eventuallyEq hev.symm
    (hev.self_of_nhdsWithin le_rfl).symm).derivWithin (uniqueDiffWithinAt_Ici 0)
  simp only [mul_zero, sub_zero, zero_add] at hd_space
  rw [hd_space]
  have hvt0 : ∀ y : ℝ, vtW v T y 0 = g₀ y := fun y ↦ by
    rw [vtW_zero_eq hT hv.1 y, hv.initial_vel y]
  simp_rw [hvt0]
  have hg_cont : Continuous g₀ := hv.continuous_initial_vel hT
  have hg_left : ∀ y : ℝ, y < -σ → g₀ y = 0 := fun y hy ↦
    hg₀ y (by rw [abs_of_neg (hy.trans_le (by linarith))]; linarith)
  have hg_vanish : ∀ y : ℝ, y ≤ -σ → g₀ y = 0 := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hlt
    · have hlim := (hg_cont.continuousAt (x := -σ)).tendsto
      have hev_g : g₀ =ᶠ[𝓝[<] (-σ)] 0 := eventually_nhdsWithin_of_forall hg_left
      exact tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hev_g.symm)
    · exact hg_left y hlt
  rcases le_or_gt x (-σ) with hxσ | hxσ
  · have h1 : ∫ y in (-L)..x, g₀ y = 0 := by
      rw [intervalIntegral.integral_of_le hLx]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
        hg_vanish y (hy.2.trans hxσ)
    have h2 : ∫ y in (-σ)..x, g₀ y = 0 := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxσ]
      exact neg_eq_zero.mpr (MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
        hg_vanish y hy.2)
    rw [h1, h2]
  · have hσL : -L ≤ -σ := by linarith [hL_ge, hT₀_pos]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable (-L) (-σ)) (hg_cont.intervalIntegrable (-σ) x)).symm
    have htail : ∫ y in (-L)..(-σ), g₀ y = 0 := by
      rw [intervalIntegral.integral_of_le hσL]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hg_vanish y hy.2
    rw [hsplit, htail, zero_add]

/-- Inhomogeneous wave PDE satisfied by `u(t, x) = spaceAntideriv v x t` on `(0, T) × ℝ` when
`A = p`: `u_{tt} - u_{xx} = |v_x(x, t)|^p`. -/
theorem deriv_deriv_spaceAntideriv_sub_eq {p T σ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hσ : 0 ≤ σ) (hv : IsSpaceDerivWaveSolOn p p T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ spaceAntideriv v x r) s) t -
        deriv (deriv (fun y ↦ spaceAntideriv v y t)) x =
      |deriv (fun z ↦ v z t) x| ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hA_nn : 0 ≤ p := hp_pos.le
  let δ : ℝ := min t (T - t) / 2
  have hδ : 0 < δ := div_pos (lt_min ht.1 (sub_pos.mpr ht.2)) two_pos
  have h2δ_t : 2 * δ ≤ t := by dsimp [δ]; linarith [min_le_left t (T - t)]
  have h2δ_T : 2 * δ ≤ T - t := by dsimp [δ]; linarith [min_le_right t (T - t)]
  have ht₁_pos : 0 < t - δ := by linarith
  have ht₂_lt : t + δ < T := by linarith
  let L : ℝ := max (t + δ + σ + 1) (|x| + 1)
  have hL_ge : t + δ + σ + 1 ≤ L := le_max_left _ _
  have hLx : -L ≤ x := by linarith [neg_le_abs x, le_max_right (t + δ + σ + 1) (|x| + 1)]
  have hL_pos : 0 < L := by linarith [ht.1, hδ, hσ, hL_ge]
  obtain ⟨hvx_cont, hvt_cont, _, hvtt_cont⟩ := continuousOn_derivsW hv.1
  have hvt_box :
      ContinuousOn (Function.uncurry (vtW v T)) (Set.Icc (-L) x ×ˢ Set.Icc (t - δ) (t + δ)) :=
    hvt_cont.mono (Set.prod_mono (subset_univ _)
      fun s hs ↦ ⟨ht₁_pos.le.trans hs.1, hs.2.trans_lt ht₂_lt⟩)
  have hvtt_box :
      ContinuousOn (Function.uncurry (vttW v T)) (Set.Icc (-L) x ×ˢ Set.Icc (t - δ) (t + δ)) :=
    hvtt_cont.mono (Set.prod_mono (subset_univ _)
      fun s hs ↦ ⟨ht₁_pos.le.trans hs.1, hs.2.trans_lt ht₂_lt⟩)
  have hIco_mem : ∀ s ∈ Set.Icc (t - δ) (t + δ), Set.Ico 0 T ∈ 𝓝 s := fun s hs ↦
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨ht₁_pos.trans_le hs.1, hs.2.trans_lt ht₂_lt⟩)
      Set.Ioo_subset_Ico_self
  have hvt_dt : ∀ y ∈ Set.Icc (-L) x, ∀ s ∈ Set.Icc (t - δ) (t + δ),
      HasDerivAt (fun τ ↦ vtW v T y τ) (vttW v T y s) s := fun y _ s hs ↦
    (hasDerivWithinAt_time_vtW_vttW hv.1 y ⟨ht₁_pos.le.trans hs.1, hs.2.trans_lt ht₂_lt⟩).2
      |>.hasDerivAt (hIco_mem s hs)
  have hderiv1 : ∀ s ∈ Set.Ioo (t - δ) (t + δ),
      deriv (fun r ↦ spaceAntideriv v x r) s = ∫ y in (-L)..x, vtW v T y s := by
    intro s hs
    have hs1_pos : 0 < s - δ := by linarith [hs.1, h2δ_t]
    have hs2_lt : s + δ < T := by linarith [hs.2, h2δ_T]
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn hδ
      (F := v) (Ft := vtW v T) (r := fun _ ↦ -L) (s := fun _ ↦ x) (t₀ := s)
      (hv.1.continuousOn.mono (Set.prod_mono (subset_univ _) fun τ hτ ↦
        ⟨hs1_pos.le.trans hτ.1, hτ.2.trans_lt hs2_lt⟩))
      (hvt_cont.mono (Set.prod_mono (subset_univ _) fun τ hτ ↦
        ⟨hs1_pos.le.trans hτ.1, hτ.2.trans_lt hs2_lt⟩))
      (fun y _ τ hτ ↦ (hasDerivWithinAt_time_vtW_vttW hv.1 y
        ⟨hs1_pos.le.trans hτ.1, hτ.2.trans_lt hs2_lt⟩).1.hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds
          ⟨hs1_pos.trans_le hτ.1, hτ.2.trans_lt hs2_lt⟩) Set.Ioo_subset_Ico_self))
      (Eventually.of_forall fun _ ↦ ⟨le_rfl, hLx⟩)
      (Eventually.of_forall fun _ ↦ ⟨hLx, le_rfl⟩)
      (hasDerivAt_const s (-L)) (hasDerivAt_const s x)
    have hsub_s : (fun r ↦ spaceAntideriv v x r) =ᶠ[𝓝 s] fun r ↦ ∫ y in (-L)..x, v y r := by
      have hnb := Ioo_mem_nhds hs.1 hs.2
      filter_upwards [hnb] with r hr
      have hrT : r ∈ Set.Ico 0 T := ⟨ht₁_pos.le.trans hr.1.le, hr.2.le.trans_lt ht₂_lt⟩
      have hv_slice : Continuous fun y ↦ v y r := by
        rw [← continuousOn_univ]
        exact hv.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y _ ↦ ⟨mem_univ y, hrT⟩
      have hvanish : ∀ y : ℝ, y ≤ -L → v y r = 0 := fun y hy ↦ by
        have hy_abs : r + σ ≤ |y| := by
          rw [abs_of_nonpos (hy.trans (by linarith))]
          linarith [hy, hr.2, hL_ge]
        exact hv.eq_zero_of_abs_ge hp hA_nn hf₀ hg₀ hrT hy_abs
      exact spaceAntideriv_eq_intervalIntegral_of_vanish hv_slice hvanish
    simpa only [mul_zero, sub_zero, zero_add] using (hleib.congr_of_eventuallyEq hsub_s).deriv
  have hleib2 := intervalIntegral.hasDerivAt_integral_of_continuousOn hδ
    (F := vtW v T) (Ft := vttW v T) (r := fun _ ↦ -L) (s := fun _ ↦ x) (t₀ := t)
    hvt_box hvtt_box hvt_dt
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, hLx⟩)
    (Eventually.of_forall fun _ ↦ ⟨hLx, le_rfl⟩)
    (hasDerivAt_const t (-L)) (hasDerivAt_const t x)
  have hev_d1 : (fun s ↦ deriv (fun r ↦ spaceAntideriv v x r) s) =ᶠ[𝓝 t]
      fun s ↦ ∫ y in (-L)..x, vtW v T y s :=
    Filter.Eventually.mono (Ioo_mem_nhds (by linarith) (by linarith)) hderiv1
  have hutt : deriv (fun s ↦ deriv (fun r ↦ spaceAntideriv v x r) s) t =
      ∫ y in (-L)..x, vttW v T y t := by
    simpa only [mul_zero, sub_zero, zero_add] using (hleib2.congr_of_eventuallyEq hev_d1).deriv
  have huxx : deriv (deriv (fun y ↦ spaceAntideriv v y t)) x = deriv (fun z ↦ v z t) x := by
    rw [show deriv (fun y ↦ spaceAntideriv v y t) = fun y ↦ v y t from
      funext fun y ↦ (hasDerivAt_spaceAntideriv_space hp hA_nn hσ hv hf₀ hg₀
        (Set.Ioo_subset_Ico_self ht) y).deriv]
  let ψ : ℝ → ℝ := fun y ↦ vxW v T y t + |vxW v T y t| ^ p
  have hψ_cont : ContinuousOn ψ (Set.Icc (-L) x) := by
    have hvx_slice : ContinuousOn (fun y ↦ vxW v T y t) (Set.Icc (-L) x) :=
      hvx_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun y _ ↦ ⟨mem_univ y, Set.Ioo_subset_Ico_self ht⟩
    exact hvx_slice.add ((hvx_slice.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le)
  have hψ_deriv : ∀ y ∈ Set.Ioo (-L) x, HasDerivAt ψ (vttW v T y t) y := fun y _ ↦ by
    have hvx_y : HasDerivAt (fun z ↦ vxW v T z t) (vxxW v T y t) y :=
      (hasDerivAt_space_vxW_vxxW hv.1 (Set.Ioo_subset_Ico_self ht) y).2
    have hrpow_y : HasDerivAt (fun z ↦ |vxW v T z t| ^ p)
        (p * |vxW v T y t| ^ (p - 2) * vxW v T y t * vxxW v T y t) y := by
      simpa only [Function.comp_def] using (hasDerivAt_abs_rpow hp (vxW v T y t)).comp y hvx_y
    obtain ⟨hvx_eq, hvtt_eq, hvxx_eq⟩ := derivs_eq_of_mem_Ioo hv.1 ht y
    have hpde := hv.pde ht y
    rw [hvx_eq, hvtt_eq, hvxx_eq] at hpde
    refine (hvx_y.add hrpow_y).congr_deriv ?_
    linarith [hpde]
  have hvtt_int : IntervalIntegrable (fun y ↦ vttW v T y t) volume (-L) x := by
    refine (hvtt_cont.comp (continuousOn_id.prodMk continuousOn_const) ?_).intervalIntegrable_of_Icc
      hLx
    intro y _
    exact ⟨mem_univ y, Set.Ioo_subset_Ico_self ht⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hLx hψ_cont hψ_deriv hvtt_int
  have hvx_L : vxW v T (-L) t = 0 := by
    rw [← deriv_space_eq_vxW hv.1 (Set.Ioo_subset_Ico_self ht) (-L)]
    refine hv.deriv_space_eq_zero_of_abs_gt hp hA_nn hf₀ hg₀ (Set.Ioo_subset_Ico_self ht) ?_
    rw [abs_of_neg (neg_lt_zero.mpr hL_pos), neg_neg]
    linarith [hL_ge, hδ]
  have hψ_L : ψ (-L) = 0 := by
    dsimp [ψ]
    rw [hvx_L, abs_zero, Real.zero_rpow hp_pos.ne', zero_add]
  have hvx_x : vxW v T x t = deriv (fun z ↦ v z t) x :=
    (deriv_space_eq_vxW hv.1 (Set.Ioo_subset_Ico_self ht) x).symm
  rw [hutt, huxx, hftc, hψ_L, sub_zero]
  dsimp [ψ]
  rw [hvx_x]
  ring

/-- Duhamel integral representation (`\label{eq:integral}`) of `spaceAntideriv` on `[0, T) × ℝ`. -/
theorem spaceAntideriv_eq_dAlembert_add_waveDuhamel {p T σ ε : ℝ} {v : ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ} (hp : 1 < p) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hv : IsSpaceDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x))
    (hf : ∀ y : ℝ, σ < |y| → f y = 0) (hg : ∀ y : ℝ, σ < |y| → g y = 0)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : ℝ) :
    spaceAntideriv v x t =
      TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ)..y, ε * f z)
        (fun y ↦ ∫ z in (-σ)..y, ε * g z) t x +
        TauCeti.PDE.waveDuhamel (fun s y ↦ |deriv (fun z ↦ v z s) y| ^ p) t x := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hA_nn : 0 ≤ p := hp_pos.le
  have hf₀ : ∀ y : ℝ, σ < |y| → ε * f y = 0 := fun y hy ↦ by rw [hf y hy, mul_zero]
  have hg₀ : ∀ y : ℝ, σ < |y| → ε * g y = 0 := fun y hy ↦ by rw [hg y hy, mul_zero]
  let u : ℝ → ℝ → ℝ := fun s y ↦ spaceAntideriv v y s
  let w : ℝ → ℝ → ℝ := fun s y ↦ |deriv (fun z ↦ v z s) y| ^ p
  have hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ico 0 T ×ˢ Set.univ) :=
    contDiffOn_spaceAntideriv hp hA_nn hσ hv hf₀ hg₀
  have hw : ContinuousOn (Function.uncurry w) (Set.Ico 0 T ×ˢ Set.univ) :=
    (hv.continuousOn_deriv_space.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le
  have hwave : ∀ s ∈ Set.Ioo 0 T, ∀ y : ℝ,
      deriv (fun r ↦ deriv (fun τ ↦ u τ y) r) s = deriv (deriv (u s)) y + w s y := by
    intro s hs y
    have hsub := deriv_deriv_spaceAntideriv_sub_eq hp hσ hv hf₀ hg₀ hs y
    dsimp [u, w] at hsub ⊢
    linarith [hsub]
  have hrep := TauCeti.PDE.eq_dAlembert_add_waveDuhamel_of_Ico hu hw hwave ht x
  have hu0 : u 0 = fun y ↦ ∫ z in (-σ)..y, ε * f z :=
    funext fun y ↦ spaceAntideriv_zero_time hp hA_nn hσ hv hf₀ hg₀ hT y
  have hu1 : (fun y ↦ derivWithin (fun s ↦ u s y) (Set.Ici 0) 0) =
      fun y ↦ ∫ z in (-σ)..y, ε * g z :=
    funext fun y ↦ spaceAntideriv_initial_vel hp hA_nn hσ hT hv hf₀ hg₀ y
  rwa [hu0, hu1] at hrep

private lemma integral_vanish_left_nonneg {φ : ℝ → ℝ} {σ y : ℝ}
    (hσ : 0 ≤ σ) (hcont : Continuous φ) (hnn : ∀ z : ℝ, 0 ≤ φ z)
    (hvanish : ∀ z : ℝ, σ < |z| → φ z = 0) :
    0 ≤ ∫ z in (-σ)..y, φ z := by
  rcases le_or_gt y (-σ) with hy | hy
  · have hleft : ∀ z < -σ, φ z = 0 := fun z hz ↦
      hvanish z (by rw [abs_of_neg (hz.trans_le (by linarith))]; linarith)
    have hzero_at : φ (-σ) = 0 := by
      have hlim := (hcont.continuousAt (x := -σ)).tendsto
      have hev : φ =ᶠ[𝓝[<] (-σ)] 0 := eventually_nhdsWithin_of_forall hleft
      exact tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hev.symm)
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
    refine neg_nonneg.mpr (MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun z hz ↦ ?_)
    rcases eq_or_lt_of_le hz.2 with rfl | hlt
    · exact le_of_eq hzero_at
    · exact le_of_eq (hleft z hlt)
  · exact intervalIntegral.integral_nonneg hy.le fun z _ ↦ hnn z

/-- Nonnegativity of `spaceAntideriv v x t` on `ℝ × [0, T)` when `ε ≥ 0` and `f, g ≥ 0`. -/
theorem spaceAntideriv_nonneg {p T σ ε : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hσ : 0 ≤ σ) (hε : 0 ≤ ε)
    (hv : IsSpaceDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x))
    (hf : ∀ y : ℝ, σ < |y| → f y = 0) (hg : ∀ y : ℝ, σ < |y| → g y = 0)
    (hf_nn : ∀ y : ℝ, 0 ≤ f y) (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : ℝ) :
    0 ≤ spaceAntideriv v x t := by
  rw [spaceAntideriv_eq_dAlembert_add_waveDuhamel hp hT hσ hv hf hg ht x]
  have hf_cont : Continuous fun z ↦ ε * f z := hv.continuous_initial_pos hT
  have hg_cont : Continuous fun z ↦ ε * g z := hv.continuous_initial_vel hT
  have hu0_nn : ∀ y : ℝ, 0 ≤ ∫ z in (-σ)..y, ε * f z := fun y ↦
    integral_vanish_left_nonneg hσ hf_cont (fun z ↦ mul_nonneg hε (hf_nn z))
      (fun z hz ↦ by rw [hf z hz, mul_zero])
  have hut0_nn : ∀ y : ℝ, 0 ≤ ∫ z in (-σ)..y, ε * g z := fun y ↦
    integral_vanish_left_nonneg hσ hg_cont (fun z ↦ mul_nonneg hε (hg_nn z))
      (fun z hz ↦ by rw [hg z hz, mul_zero])
  have hd_nn : 0 ≤ TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ)..y, ε * f z)
      (fun y ↦ ∫ z in (-σ)..y, ε * g z) t x := by
    simp only [TauCeti.PDE.dAlembert_def, smul_eq_mul]
    refine add_nonneg (mul_nonneg (by norm_num) (add_nonneg (hu0_nn _) (hu0_nn _)))
      (mul_nonneg (by norm_num) ?_)
    exact intervalIntegral.integral_nonneg (by linarith [ht.1]) fun y _ ↦ hut0_nn y
  have hw_nn : 0 ≤ TauCeti.PDE.waveDuhamel (fun s y ↦ |deriv (fun z ↦ v z s) y| ^ p) t x :=
    TauCeti.PDE.waveDuhamel_nonneg ht.1 fun s _ y _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  exact add_nonneg hd_nn hw_nn

end SpaceAntideriv

end Papers.arxiv_2404_06274
