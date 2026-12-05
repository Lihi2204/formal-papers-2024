module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Rafael
   Vazquez, Miroslav Krstic, "Gain Scheduling with a Neural Operator for a Transport PDE with
   Nonlinear Recirculation", arXiv:2401.02511 (v1), https://arxiv.org/abs/2401.02511. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02511.ConvolutionCalculus

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence, Regularity, and Derivative Bounds for the Backstepping Kernel

This module establishes the existence, uniqueness, joint continuity, derivative Volterra
formulas, and uniform exponential bounds for `backsteppingKernel β` (`\mathcal{K}(\beta)`)
from Section 3 (`\ref{lemma_k_knu}`) of `arXiv:2401.02511v1`.

## Main declarations

- `Papers.arxiv_2401_02511.backsteppingKernel_eq`,
  `Papers.arxiv_2401_02511.backsteppingKernel_unique`,
  `Papers.arxiv_2401_02511.backsteppingKernel_continuousOn`,
  `Papers.arxiv_2401_02511.backsteppingKernel_abs_le`
- `Papers.arxiv_2401_02511.backsteppingKernel_dx_formula`,
  `Papers.arxiv_2401_02511.backsteppingKernel_dx_abs_le`,
  `Papers.arxiv_2401_02511.backsteppingKernel_dnu_formula`,
  `Papers.arxiv_2401_02511.backsteppingKernel_dnu_abs_le`,
  `Papers.arxiv_2401_02511.backsteppingKernel_dxnu_formula`,
  `Papers.arxiv_2401_02511.backsteppingKernel_dxnu_abs_le`
- `Papers.arxiv_2401_02511.backsteppingKernel_hasRectC11Regularity`,
  `Papers.arxiv_2401_02511.backsteppingKernel_dx_dnu_eq_dxnu`,
  `Papers.arxiv_2401_02511.lemma_k_knu_global`,
  `Papers.arxiv_2401_02511.lemma_k_knu_global_dxnu`

## Source correspondence

- `\label{lemma_k_knu}`: `backsteppingKernel_eq`, `backsteppingKernel_unique`,
  `backsteppingKernel_continuousOn`, `backsteppingKernel_abs_le`,
  `backsteppingKernel_dx_formula`, `backsteppingKernel_dnu_formula`,
  `backsteppingKernel_dnu_abs_le`, `backsteppingKernel_dxnu_formula`,
  `backsteppingKernel_dxnu_abs_le`, `lemma_k_knu_global`, `lemma_k_knu_global_dxnu`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_02511

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### 2. Existence, Regularity, and Bounds for the Backstepping Kernel (`lemma_k_knu`) -/

section KernelRegularity

/-- For each `ν ∈ [-Bν, Bν]`, `backsteppingKernel β · ν` solves `\eqref{eq:kernel}` on `[0, 1]`. -/
lemma backsteppingKernel_isVolterraSolution {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν)) {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν) :
    IsVolterraSecondKindSolutionOn (kernelCLM β ν) 0 1 (fun ξ ↦ -β ξ ν)
      (fun ξ ↦ backsteppingKernel β ξ ν) :=
  isVolterraSecondKindSolutionOn_volterraNeumannSolution zero_le_one
    (kernelCLM_continuousOn hβ hν) (slice_left_continuousOn hβ hν).neg

/-- `backsteppingKernel β` satisfies `\eqref{eq:kernel}` on `[0, 1] × [-Bν, Bν]`. -/
lemma backsteppingKernel_eq {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν)) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    backsteppingKernel β x ν =
      -β x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * backsteppingKernel β y ν := by
  have heq := (backsteppingKernel_isVolterraSolution hβ hν).2 x hx
  rw [volterraOp_kernelCLM_eq _ _ _ hx.1] at heq; linarith

/-- Any continuous solution on `[0, 1]` of `\eqref{eq:kernel}` at `ν ∈ [-Bν, Bν]` agrees
with `backsteppingKernel β · ν`. -/
lemma backsteppingKernel_unique {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν)) {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν)
    {k : ℝ → ℝ} (hk_cont : ContinuousOn k (Icc (0 : ℝ) 1))
    (hk_eq : ∀ x ∈ Icc (0 : ℝ) 1, k x = -β x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * k y) :
    ∀ x ∈ Icc (0 : ℝ) 1, k x = backsteppingKernel β x ν := fun x hx ↦ by
  have hk_sol : IsVolterraSecondKindSolutionOn (kernelCLM β ν) 0 1 (fun ξ ↦ -β ξ ν) k :=
    ⟨hk_cont, fun ξ hξ ↦ by rw [volterraOp_kernelCLM_eq _ _ _ hξ.1]; linarith [hk_eq ξ hξ]⟩
  exact hk_sol.eqOn (kernelCLM_continuousOn hβ hν) (backsteppingKernel_isVolterraSolution hβ hν) hx

/-- Joint continuity of `backsteppingKernel β` on `[0, 1] × [-Bν, Bν]`. -/
lemma backsteppingKernel_continuousOn {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν)) :
    ContinuousOn (Function.uncurry (backsteppingKernel β)) (domainRect Bν) :=
  continuousOn_volterraNeumannSolution_param hβ
    (hβ.neg.congr (g := Function.uncurry fun x ν ↦ -β x ν) fun _ _ ↦ rfl)

/-- Kernel bound `\eqref{eq:k_bound}`: `|k(x, ν)| ≤ Bβ * exp (Bβ * x)` on `[0, 1] × [-Bν, Bν]`. -/
lemma backsteppingKernel_abs_le {Bν Bβ : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hBβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |backsteppingKernel β x ν| ≤ Bβ * Real.exp (Bβ * x) :=
  abs_le_exp_of_volterra_eq (slice_left_continuousOn hβ hν) (slice_left_continuousOn hβ hν).neg
    (backsteppingKernel_isVolterraSolution hβ hν).1 (fun _ hξ ↦ backsteppingKernel_eq hβ hξ hν)
    (fun _ hξ ↦ hBβ _ hξ ν hν) hx (fun s hs ↦ by simpa using hBβ s ⟨hs.1, hs.2.trans hx.2⟩ ν hν)

/-- Corollary of `\eqref{eq:k_bound}` using `rectSupNorm Bν β`. -/
lemma backsteppingKernel_abs_le_rectSupNorm {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |backsteppingKernel β x ν| ≤ rectSupNorm Bν β * Real.exp (rectSupNorm Bν β * x) :=
  backsteppingKernel_abs_le hβ (fun _ hξ _ hη ↦ abs_le_rectSupNorm hβ hξ hη) hx hν

/-- Spatial derivative `HasDerivWithinAt` for `backsteppingKernel β` on `[0, 1]`. -/
lemma backsteppingKernel_hasDerivWithinAt_dx {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun ξ ↦ backsteppingKernel β ξ ν)
      (-(dx β x ν) + β 0 ν * backsteppingKernel β x ν +
        ∫ y in (0 : ℝ)..x, dx β (x - y) ν * backsteppingKernel β y ν)
      (Icc (0 : ℝ) 1) x := by
  have hd := (hderiv x hx ν hν).neg.add (hasDerivWithinAt_conv_left_Icc
    (slice_left_continuousOn hβ hν) (slice_left_continuousOn hdx hν)
    (fun ξ hξ ↦ hderiv ξ hξ ν hν) (backsteppingKernel_isVolterraSolution hβ hν).1 hx)
  rw [← add_assoc] at hd
  exact hd.congr (fun ξ hξ ↦ by dsimp; rw [backsteppingKernel_eq hβ hξ hν])
    (by dsimp; rw [backsteppingKernel_eq hβ hx hν])

/-- Explicit Volterra formula for `dx (backsteppingKernel β)` on `[0, 1] × [-Bν, Bν]`. -/
lemma backsteppingKernel_dx_formula {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    dx (backsteppingKernel β) x ν =
      -(dx β x ν) + β 0 ν * backsteppingKernel β x ν +
        ∫ y in (0 : ℝ)..x, dx β (x - y) ν * backsteppingKernel β y ν :=
  (backsteppingKernel_hasDerivWithinAt_dx hβ hdx hderiv hx hν).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Joint continuity of `dx (backsteppingKernel β)` on `[0, 1] × [-Bν, Bν]`. -/
lemma backsteppingKernel_dx_continuousOn {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x) :
    ContinuousOn (Function.uncurry (dx (backsteppingKernel β))) (domainRect Bν) := by
  have hβ0 : ContinuousOn (fun p : ℝ × ℝ ↦ β 0 p.2) (domainRect Bν) :=
    hβ.comp (continuousOn_const.prodMk continuous_snd.continuousOn)
      fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  refine ((hdx.neg.add (hβ0.mul (backsteppingKernel_continuousOn hβ))).add
    (continuousOn_conv_param_rect hdx (backsteppingKernel_continuousOn hβ))).congr ?_
  rintro ⟨x, ν⟩ ⟨hx, hν⟩; exact backsteppingKernel_dx_formula hβ hdx hderiv hx hν

/-- Pointwise bound for `dx (backsteppingKernel β)` on `[0, 1] × [-Bν, Bν]`. -/
lemma backsteppingKernel_dx_abs_le {Bν Bβ Bβx : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    (hBβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ)
    (hBβx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |dx β x ν| ≤ Bβx)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dx (backsteppingKernel β) x ν| ≤ Bβx + (Bβ + Bβx) * Bβ * Real.exp (Bβ * x) := by
  have hBβ0 : 0 ≤ Bβ := (abs_nonneg (β 0 ν)).trans (hBβ 0 ⟨le_rfl, zero_le_one⟩ ν hν)
  have hBβx0 : 0 ≤ Bβx := (abs_nonneg (dx β 0 ν)).trans (hBβx 0 ⟨le_rfl, zero_le_one⟩ ν hν)
  have hint_bd :
      |∫ y in (0 : ℝ)..x, dx β (x - y) ν * backsteppingKernel β y ν| ≤
        Bβx * (Bβ * Real.exp (Bβ * x)) := by
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (f := fun y ↦ dx β (x - y) ν * backsteppingKernel β y ν)
      (C := Bβx * (Bβ * Real.exp (Bβ * x))) fun y hy ↦ by
        have hy_icc : y ∈ Icc (0 : ℝ) x := uIcc_of_le hx.1 ▸ uIoc_subset_uIcc hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBβx _ (sub_mem_Icc hx hy_icc) ν hν)
          ((backsteppingKernel_abs_le hβ hBβ ⟨hy_icc.1, hy_icc.2.trans hx.2⟩ hν).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
              hy_icc.2 hBβ0)) hBβ0)) (abs_nonneg _) hBβx0
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hbnd
    exact hbnd.trans (mul_le_of_le_one_right (mul_nonneg hBβx0 (mul_nonneg hBβ0
      (Real.exp_pos _).le)) hx.2)
  rw [backsteppingKernel_dx_formula hβ hdx hderiv hx hν]
  have h1 : |-(dx β x ν)| ≤ Bβx := by rw [abs_neg]; exact hBβx x hx ν hν
  have h2 : |β 0 ν * backsteppingKernel β x ν| ≤ Bβ * (Bβ * Real.exp (Bβ * x)) := by
    rw [abs_mul]; exact mul_le_mul (hBβ 0 ⟨le_rfl, zero_le_one⟩ ν hν)
      (backsteppingKernel_abs_le hβ hBβ hx hν) (abs_nonneg _) hBβ0
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2))
    hint_bd)).trans_eq (by ring)

/-- `rectSupNorm` corollary of `backsteppingKernel_dx_abs_le`. -/
lemma backsteppingKernel_dx_abs_le_rectSupNorm {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dx (backsteppingKernel β) x ν| ≤
      rectSupNorm Bν (dx β) +
        (rectSupNorm Bν β + rectSupNorm Bν (dx β)) * rectSupNorm Bν β *
          Real.exp (rectSupNorm Bν β * x) :=
  backsteppingKernel_dx_abs_le hβ hdx hderiv
    (fun _ hξ _ hη ↦ abs_le_rectSupNorm hβ hξ hη)
    (fun _ hξ _ hη ↦ abs_le_rectSupNorm hdx hξ hη) hx hν

private noncomputable def kernelDnuCandidate (Bν : ℝ) (β : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  MeasureTheory.volterraNeumannSolution (kernelCLM β ν) 0
    (fun ξ ↦ -(dnu Bν β ξ ν) +
      ∫ y in (0 : ℝ)..ξ, dnu Bν β (ξ - y) ν * backsteppingKernel β y ν) x

private lemma kernelDnuCandidate_continuousOn {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν)) :
    ContinuousOn (Function.uncurry (kernelDnuCandidate Bν β)) (domainRect Bν) :=
  continuousOn_volterraNeumannSolution_param hβ
    ((hβnu.neg.add (continuousOn_conv_param_rect hβnu (backsteppingKernel_continuousOn hβ))).congr
      (g := Function.uncurry fun ξ ν ↦ -(dnu Bν β ξ ν) +
        ∫ y in (0 : ℝ)..ξ, dnu Bν β (ξ - y) ν * backsteppingKernel β y ν) fun _ _ ↦ rfl)

private lemma kernelDnuCandidate_eq {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    kernelDnuCandidate Bν β x ν =
      -(dnu Bν β x ν) +
        (∫ y in (0 : ℝ)..x, dnu Bν β (x - y) ν * backsteppingKernel β y ν) +
        ∫ y in (0 : ℝ)..x, β (x - y) ν * kernelDnuCandidate Bν β y ν := by
  have heq := (isVolterraSecondKindSolutionOn_volterraNeumannSolution zero_le_one
    (kernelCLM_continuousOn hβ hν) ((slice_left_continuousOn hβnu hν).neg.add
      (continuousOn_conv_Icc (slice_left_continuousOn hβnu hν)
        (backsteppingKernel_isVolterraSolution hβ hν).1))).2 x hx
  rw [volterraOp_kernelCLM_eq _ _ _ hx.1] at heq
  change kernelDnuCandidate Bν β x ν -
      ∫ y in (0 : ℝ)..x, β (x - y) ν * kernelDnuCandidate Bν β y ν =
    -(dnu Bν β x ν) + ∫ y in (0 : ℝ)..x, dnu Bν β (x - y) ν * backsteppingKernel β y ν at heq
  linarith

private lemma backsteppingKernel_hasDerivWithinAt_dnuCandidate {Bν : ℝ} (hBν : 0 < Bν)
    {β : ℝ → ℝ → ℝ} (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun η ↦ backsteppingKernel β x η)
      (kernelDnuCandidate Bν β x ν) (Icc (-Bν) Bν) ν := by
  let k := backsteppingKernel β; let g := kernelDnuCandidate Bν β
  have hk_cont := backsteppingKernel_continuousOn hβ
  have hg_cont := kernelDnuCandidate_continuousOn hβ hβnu
  have hcomp : IsCompact (domainRect Bν) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Bβ, hBβ⟩ := hcomp.exists_bound_of_continuousOn hβ
  obtain ⟨Mk, hMk⟩ := hcomp.exists_bound_of_continuousOn hk_cont
  obtain ⟨Mν, hMν⟩ := hcomp.exists_bound_of_continuousOn hβnu
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ domainRect Bν := by simp [domainRect_def, hBν.le]
  have hBβ0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ (0, 0) h00)
  have hMk0 : 0 ≤ Mk := (norm_nonneg _).trans (hMk (0, 0) h00)
  have hMν0 : 0 ≤ Mν := (norm_nonneg _).trans (hMν (0, 0) h00)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  let M : ℝ := (1 + Mk + Mν) * Real.exp Bβ + 1
  let ε' : ℝ := ε / M
  have hM0 : 0 < M := by positivity
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_uniform_slope_bound_rect hβnu hderiv hν hε'
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hk_cont) ε' hε'
  filter_upwards [inter_mem_nhdsWithin (Icc (-Bν) Bν)
    (Metric.ball_mem_nhds ν (lt_min hδ₁_pos hδ₂_pos))] with η ⟨hη_mem, hη_b⟩
  have hη_dist : |η - ν| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hη_b
  let sc : ℝ → ℝ := fun ξ ↦ β ξ η - β ξ ν - dnu Bν β ξ ν * (η - ν)
  have hsc : ContinuousOn sc (Icc (0 : ℝ) 1) :=
    ((slice_left_continuousOn hβ hη_mem).sub (slice_left_continuousOn hβ hν)).sub
      ((slice_left_continuousOn hβnu hν).mul continuousOn_const)
  let E : ℝ → ℝ := fun ξ ↦ -(sc ξ) + (∫ y in (0 : ℝ)..ξ, sc (ξ - y) * k y η) +
    ∫ y in (0 : ℝ)..ξ, (dnu Bν β (ξ - y) ν * (η - ν)) * (k y η - k y ν)
  let u : ℝ → ℝ := fun ξ ↦ k ξ η - k ξ ν - (η - ν) * g ξ ν
  have hE_cont : ContinuousOn E (Icc (0 : ℝ) 1) :=
    (hsc.neg.add (continuousOn_conv_Icc hsc (slice_left_continuousOn hk_cont hη_mem))).add
      (continuousOn_conv_Icc ((slice_left_continuousOn hβnu hν).mul continuousOn_const)
        ((slice_left_continuousOn hk_cont hη_mem).sub (slice_left_continuousOn hk_cont hν)))
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
    ((slice_left_continuousOn hk_cont hη_mem).sub (slice_left_continuousOn hk_cont hν)).sub
      (continuousOn_const.mul (slice_left_continuousOn hg_cont hν))
  have hsol : ∀ ξ ∈ Icc (0 : ℝ) 1, u ξ = E ξ + ∫ y in (0 : ℝ)..ξ, β (ξ - y) ν * u y := by
    intro ξ hξ
    have h1 := intervalIntegrable_conv (slice_left_continuousOn hβ hη_mem)
      (slice_left_continuousOn hk_cont hη_mem) hξ
    have h2 := intervalIntegrable_conv (slice_left_continuousOn hβ hν)
      (slice_left_continuousOn hk_cont hν) hξ
    have h3 := intervalIntegrable_conv (slice_left_continuousOn hβnu hν)
      (slice_left_continuousOn hk_cont hν) hξ
    have h4 := intervalIntegrable_conv (slice_left_continuousOn hβ hν)
      (slice_left_continuousOn hg_cont hν) hξ
    have h5 := intervalIntegrable_conv hsc (slice_left_continuousOn hk_cont hη_mem) hξ
    have h6 : IntervalIntegrable
        (fun y ↦ dnu Bν β (ξ - y) ν * (η - ν) * (k y η - k y ν)) volume 0 ξ :=
      intervalIntegrable_conv ((slice_left_continuousOn hβnu hν).mul continuousOn_const)
        ((slice_left_continuousOn hk_cont hη_mem).sub (slice_left_continuousOn hk_cont hν)) hξ
    have h7 := intervalIntegrable_conv (slice_left_continuousOn hβ hν) hu_cont hξ
    have hL : (∫ y in (0 : ℝ)..ξ, β (ξ - y) η * k y η) -
          (∫ y in (0 : ℝ)..ξ, β (ξ - y) ν * k y ν) -
          (η - ν) * (∫ y in (0 : ℝ)..ξ, dnu Bν β (ξ - y) ν * k y ν) -
          (η - ν) * (∫ y in (0 : ℝ)..ξ, β (ξ - y) ν * g y ν) =
        ∫ y in (0 : ℝ)..ξ, (β (ξ - y) η * k y η - β (ξ - y) ν * k y ν -
          (η - ν) * (dnu Bν β (ξ - y) ν * k y ν) - (η - ν) * (β (ξ - y) ν * g y ν)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub h1 h2,
        ← intervalIntegral.integral_sub (h1.sub h2) (h3.const_mul (η - ν)),
        ← intervalIntegral.integral_sub ((h1.sub h2).sub (h3.const_mul (η - ν)))
          (h4.const_mul (η - ν))]
    have hR : (∫ y in (0 : ℝ)..ξ, sc (ξ - y) * k y η) +
          (∫ y in (0 : ℝ)..ξ, (dnu Bν β (ξ - y) ν * (η - ν)) * (k y η - k y ν)) +
          ∫ y in (0 : ℝ)..ξ, β (ξ - y) ν * u y =
        ∫ y in (0 : ℝ)..ξ, (sc (ξ - y) * k y η +
          (dnu Bν β (ξ - y) ν * (η - ν)) * (k y η - k y ν) + β (ξ - y) ν * u y) := by
      rw [← intervalIntegral.integral_add h5 h6, ← intervalIntegral.integral_add (h5.add h6) h7]
    have hint_id := hL.trans ((intervalIntegral.integral_congr fun y _ ↦ by
      dsimp [sc, u]; ring).trans hR.symm)
    have hk1' := backsteppingKernel_eq hβ hξ hη_mem
    have hk2' := backsteppingKernel_eq hβ hξ hν
    have hg1' := kernelDnuCandidate_eq hβ hβnu hξ hν
    dsimp only [u, E, k, g] at *
    rw [hk1', hk2', hg1', mul_add, mul_add]; dsimp only [sc] at hint_id ⊢; linarith [hint_id]
  have hE_bd : ∀ s ∈ Icc (0 : ℝ) x, |E s| ≤ ε' * (1 + Mk + Mν) * |η - ν| := fun s hs ↦ by
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
    have hsc_bd : ∀ r ∈ Icc (0 : ℝ) 1, |sc r| ≤ ε' * |η - ν| :=
      fun r hr ↦ hδ₁ η hη_mem (hη_dist.trans_le (min_le_left _ _)) r hr
    have ht12 : |-(sc s) + ∫ y in (0 : ℝ)..s, sc (s - y) * k y η| ≤
        ε' * |η - ν| + ε' * |η - ν| * Mk :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hsc_bd s hs01)
        (abs_conv_le_one hsc_bd
          (fun y hy ↦ by simpa [Real.norm_eq_abs] using hMk (y, η) ⟨hy, hη_mem⟩) hs01))
    have ht3 : |∫ y in (0 : ℝ)..s, (dnu Bν β (s - y) ν * (η - ν)) * (k y η - k y ν)| ≤
        (Mν * |η - ν|) * ε' :=
      abs_conv_le_one (a := fun r ↦ dnu Bν β r ν * (η - ν)) (b := fun y ↦ k y η - k y ν)
        (fun r hr ↦ (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hMν (r, ν) ⟨hr, hν⟩) (abs_nonneg _)))
        (fun y hy ↦ Real.dist_eq _ _ ▸ (hδ₂ (y, η) ⟨hy, hη_mem⟩ (y, ν) ⟨hy, hν⟩
          (by simpa [Prod.dist_eq, Real.dist_eq] using
            hη_dist.trans_le (min_le_right _ _))).le) hs01
    dsimp only [E]
    exact ((abs_add_le _ _).trans (add_le_add ht12 ht3)).trans_eq (by ring)
  have hu_bd := abs_le_exp_of_volterra_eq (slice_left_continuousOn hβ hν) hE_cont hu_cont hsol
    (fun _ hξ ↦ by simpa [Real.norm_eq_abs] using hBβ (_, ν) ⟨hξ, hν⟩) hx hE_bd
  rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs]
  have h1 : ε' * (1 + Mk + Mν) * |η - ν| * Real.exp (Bβ * x) ≤
      ε' * (1 + Mk + Mν) * Real.exp Bβ * |η - ν| := by
    rw [mul_assoc _ |η - ν| (Real.exp (Bβ * x)), mul_comm |η - ν| _, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ0 hx)
      (by positivity)) (abs_nonneg _)
  have h2 : ε' * (1 + Mk + Mν) * Real.exp Bβ ≤ ε' * M := by dsimp [M]; nlinarith [hε']
  have hεM : ε' * M = ε := by dsimp [ε']; field_simp
  exact hu_bd.trans (h1.trans ((mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans_eq
    (by rw [hεM])))

/-- Parameter differentiability of `backsteppingKernel β` on `[-Bν, Bν]` (`Bν > 0`). -/
lemma backsteppingKernel_hasDerivWithinAt_dnu {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun η ↦ backsteppingKernel β x η)
      (dnu Bν (backsteppingKernel β) x ν) (Icc (-Bν) Bν) ν := by
  have hd := backsteppingKernel_hasDerivWithinAt_dnuCandidate hBν hβ hβnu hderiv hx hν
  simpa only [dnu_apply, hd.derivWithin (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν)] using hd

/-- Explicit Volterra equation satisfied by `dnu Bν (backsteppingKernel β)` (`Bν > 0`). -/
lemma backsteppingKernel_dnu_formula {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    dnu Bν (backsteppingKernel β) x ν =
      -(dnu Bν β x ν) +
        (∫ y in (0 : ℝ)..x, dnu Bν β (x - y) ν * backsteppingKernel β y ν) +
        ∫ y in (0 : ℝ)..x, β (x - y) ν * dnu Bν (backsteppingKernel β) y ν := by
  have hcongr : ∀ ξ ∈ Icc (0 : ℝ) 1,
      dnu Bν (backsteppingKernel β) ξ ν = kernelDnuCandidate Bν β ξ ν := fun ξ hξ ↦
    (backsteppingKernel_hasDerivWithinAt_dnuCandidate hBν hβ hβnu hderiv hξ hν).derivWithin
      (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν)
  rw [hcongr x hx, kernelDnuCandidate_eq hβ hβnu hx hν]; congr 1
  exact intervalIntegral.integral_congr fun y hy ↦ by
    rw [hcongr y (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx hy)]

/-- Joint continuity of `dnu Bν (backsteppingKernel β)` on `[0, 1] × [-Bν, Bν]` (`Bν > 0`). -/
lemma backsteppingKernel_dnu_continuousOn {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν) :
    ContinuousOn (Function.uncurry (dnu Bν (backsteppingKernel β))) (domainRect Bν) :=
  (kernelDnuCandidate_continuousOn hβ hβnu).congr fun p hp ↦
    (backsteppingKernel_hasDerivWithinAt_dnuCandidate hBν hβ hβnu hderiv hp.1 hp.2).derivWithin
      (uniqueDiffOn_Icc (neg_lt_self hBν) p.2 hp.2)

private lemma integral_sq_exp_sub (α y : ℝ) :
    (∫ s in (0 : ℝ)..y, α * (α * Real.exp (α * s))) = α * Real.exp (α * y) - α := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ α * Real.exp (α * s)) (f' := fun s ↦ α * (α * Real.exp (α * s)))
    (a := 0) (b := y)
    (fun s _ ↦ (((hasDerivAt_id' s).const_mul α).exp.const_mul α).congr_deriv (by ring))
    ((continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable 0 y)
  simpa [mul_zero, Real.exp_zero, mul_one] using h

/-- Derivative bound `\eqref{eq:knu_bound_1}`:
`|∂_ν k(x, ν)| ≤ αν * exp (αν * x) * (1 + αν * x)` where `αν = max Bβ Bβν`. -/
lemma backsteppingKernel_dnu_abs_le {Bν Bβ Bβν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    (hBβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ)
    (hBβν : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |dnu Bν β x ν| ≤ Bβν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dnu Bν (backsteppingKernel β) x ν| ≤
      max Bβ Bβν * Real.exp (max Bβ Bβν * x) * (1 + max Bβ Bβν * x) := by
  let α : ℝ := max Bβ Bβν
  have hα0 : 0 ≤ α := (abs_nonneg (β 0 ν)).trans
    ((hBβ 0 ⟨le_rfl, zero_le_one⟩ ν hν).trans (le_max_left _ _))
  let φ : ℝ → ℝ := fun y ↦ |dnu Bν (backsteppingKernel β) y ν|
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := continuous_abs.comp_continuousOn
    (slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv) hν)
  let M : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, φ s
  have hM_cont : ContinuousOn M (Icc (0 : ℝ) 1) :=
    (continuousOn_conv_Icc (a := fun _ ↦ (1 : ℝ)) continuousOn_const hφ_cont).congr
      fun _ _ ↦ by simp [M]
  have hφ_gronwall : ∀ y ∈ Icc (0 : ℝ) 1, φ y ≤ α * Real.exp (α * y) + α * M y := fun y hy ↦ by
    have h1 : |-(dnu Bν β y ν)| ≤ α := by
      rw [abs_neg]; exact (hBβν y hy ν hν).trans (le_max_right _ _)
    have h2 : |∫ s in (0 : ℝ)..y, dnu Bν β (y - s) ν * backsteppingKernel β s ν| ≤
        α * Real.exp (α * y) - α :=
      (abs_conv_le_integral (slice_left_continuousOn hβnu hν)
        (backsteppingKernel_isVolterraSolution hβ hν).1
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
        (fun ξ hξ ↦ (hBβν ξ hξ ν hν).trans (le_max_right _ _))
        (fun s hs ↦ (backsteppingKernel_abs_le hβ hBβ hs hν).trans
          (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (le_max_left _ _) hs.1)) (Real.exp_pos _).le hα0)) hy).trans_eq
        (integral_sq_exp_sub α y)
    have h3 : |∫ s in (0 : ℝ)..y, β (y - s) ν * dnu Bν (backsteppingKernel β) s ν| ≤ α * M y :=
      (abs_conv_le_integral (slice_left_continuousOn hβ hν)
        (slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv) hν)
        hφ_cont (fun ξ hξ ↦ (hBβ ξ hξ ν hν).trans (le_max_left _ _)) (fun _ _ ↦ le_rfl) hy).trans_eq
        (intervalIntegral.integral_const_mul α φ)
    calc φ y = |-(dnu Bν β y ν) +
          (∫ s in (0 : ℝ)..y, dnu Bν β (y - s) ν * backsteppingKernel β s ν) +
          ∫ s in (0 : ℝ)..y, β (y - s) ν * dnu Bν (backsteppingKernel β) s ν| := by
          dsimp [φ]; rw [backsteppingKernel_dnu_formula hBν hβ hβnu hderiv hy hν]
      _ ≤ (α + (α * Real.exp (α * y) - α)) + α * M y :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
      _ = α * Real.exp (α * y) + α * M y := by ring
  let ψ : ℝ → ℝ := fun y ↦ α * y - Real.exp (-α * y) * M y
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) := (continuousOn_const.mul continuousOn_id).sub
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hM_cont)
  have hψ_deriv : ∀ y ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt ψ (Real.exp (-α * y) * (α * Real.exp (α * y) + α * M y - φ y))
        (interior (Icc (0 : ℝ) 1)) y := fun y hy ↦ by
    rw [interior_Icc] at hy
    have hy01 : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    have : Fact (y ∈ Icc (0 : ℝ) 1) := ⟨hy01⟩
    have hMd : HasDerivWithinAt M (φ y) (interior (Icc (0 : ℝ) 1)) y := by
      rw [interior_Icc]
      exact (intervalIntegral.integral_hasDerivWithinAt_right
        ((hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hy01)).intervalIntegrable)
        (hφ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y)
        (hφ_cont y hy01)).mono Ioo_subset_Icc_self
    have hEd : HasDerivWithinAt (fun t ↦ Real.exp (-α * t)) (-α * Real.exp (-α * y))
        (interior (Icc (0 : ℝ) 1)) y := by
      simpa [mul_comm] using (((hasDerivAt_id' y).const_mul (-α)).exp).hasDerivWithinAt
    have h1 : HasDerivWithinAt (fun t ↦ α * t) α (interior (Icc (0 : ℝ) 1)) y := by
      simpa using ((hasDerivWithinAt_id y (interior (Icc (0 : ℝ) 1))).const_mul α)
    have hcancel : Real.exp (-α * y) * Real.exp (α * y) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hexp_id : α - (-α * Real.exp (-α * y) * M y + Real.exp (-α * y) * φ y) =
        Real.exp (-α * y) * (α * Real.exp (α * y) + α * M y - φ y) := by
      calc α - (-α * Real.exp (-α * y) * M y + Real.exp (-α * y) * φ y)
          = α * (Real.exp (-α * y) * Real.exp (α * y)) +
              Real.exp (-α * y) * (α * M y - φ y) := by rw [hcancel]; ring
        _ = Real.exp (-α * y) * (α * Real.exp (α * y) + α * M y - φ y) := by ring
    exact hexp_id ▸ h1.sub (hEd.mul hMd)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hψ_cont hψ_deriv
    fun y hy ↦ by
      rw [interior_Icc] at hy
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hφ_gronwall y (Ioo_subset_Icc_self hy)))
  have hψ0 : 0 ≤ α * x - Real.exp (-α * x) * M x := by
    simpa [ψ, M] using hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have hMx : M x ≤ α * x * Real.exp (α * x) := by
    have hcancel : Real.exp (α * x) * (Real.exp (-α * x) * M x) = M x := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    calc M x = Real.exp (α * x) * (Real.exp (-α * x) * M x) := hcancel.symm
      _ ≤ Real.exp (α * x) * (α * x) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = α * x * Real.exp (α * x) := by ring
  calc |dnu Bν (backsteppingKernel β) x ν| = φ x := rfl
    _ ≤ α * Real.exp (α * x) + α * M x := hφ_gronwall x hx
    _ ≤ α * Real.exp (α * x) + α * (α * x * Real.exp (α * x)) := by gcongr
    _ = α * Real.exp (α * x) * (1 + α * x) := by ring

/-- `rectSupNorm` corollary of `\eqref{eq:knu_bound_1}`. -/
lemma backsteppingKernel_dnu_abs_le_rectSupNorm {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dnu Bν (backsteppingKernel β) x ν| ≤
      max (rectSupNorm Bν β) (rectSupNorm Bν (dnu Bν β)) *
        Real.exp (max (rectSupNorm Bν β) (rectSupNorm Bν (dnu Bν β)) * x) *
        (1 + max (rectSupNorm Bν β) (rectSupNorm Bν (dnu Bν β)) * x) :=
  backsteppingKernel_dnu_abs_le hBν hβ hβnu hderiv
    (fun _ hξ _ hη ↦ abs_le_rectSupNorm hβ hξ hη)
    (fun _ hξ _ hη ↦ abs_le_rectSupNorm hβnu hξ hη) hx hν

/-- Mixed parameter-spatial differentiability of `dx (backsteppingKernel β)` on `[-Bν, Bν]`
(`Bν > 0`). -/
lemma backsteppingKernel_hasDerivWithinAt_dxnu {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun η ↦ dx (backsteppingKernel β) x η)
      (-(dxnu Bν β x ν) +
        (dnu Bν β 0 ν * backsteppingKernel β x ν +
          β 0 ν * dnu Bν (backsteppingKernel β) x ν) +
        ∫ y in (0 : ℝ)..x,
          (dxnu Bν β (x - y) ν * backsteppingKernel β y ν +
            dx β (x - y) ν * dnu Bν (backsteppingKernel β) y ν))
      (Icc (-Bν) Bν) ν := by
  rcases hreg with ⟨hβ, hdx, hβnu, hdxnu, hx_d, hν_d, hxν_d⟩
  let k := backsteppingKernel β
  let hk_cont := backsteppingKernel_continuousOn hβ
  let hkν_cont := backsteppingKernel_dnu_continuousOn hBν hβ hβnu hν_d
  let f : ℝ → ℝ → ℝ := fun y η ↦ dx β (x - y) η * k y η
  let fnu : ℝ → ℝ → ℝ := fun y η ↦
    dxnu Bν β (x - y) η * k y η + dx β (x - y) η * dnu Bν k y η
  have hsub_rect : MapsTo (fun p : ℝ × ℝ ↦ (x - p.1, p.2)) (Icc 0 x ×ˢ Icc (-Bν) Bν)
      (domainRect Bν) := fun p hp ↦ ⟨sub_mem_Icc hx hp.1, hp.2⟩
  have hsub_id : Icc 0 x ×ˢ Icc (-Bν) Bν ⊆ domainRect Bν :=
    Set.prod_mono (Icc_subset_Icc_right hx.2) Subset.rfl
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (x - p.1, p.2)) (Icc 0 x ×ˢ Icc (-Bν) Bν) :=
    ((continuous_sub_left x).comp continuous_fst).prodMk continuous_snd |>.continuousOn
  have hf_cont : ContinuousOn (Function.uncurry f) (Icc 0 x ×ˢ Icc (-Bν) Bν) :=
    (hdx.comp hmap hsub_rect).mul (hk_cont.mono hsub_id)
  have hfnu_cont : ContinuousOn (Function.uncurry fnu) (Icc 0 x ×ˢ Icc (-Bν) Bν) :=
    ((hdxnu.comp hmap hsub_rect).mul (hk_cont.mono hsub_id)).add
      ((hdx.comp hmap hsub_rect).mul (hkν_cont.mono hsub_id))
  have hd_int := hasDerivWithinAt_integral_right_param_Icc hx.1 hf_cont hfnu_cont
    (fun y hy η hη ↦ (hxν_d (x - y) (sub_mem_Icc hx hy) η hη).mul
      (backsteppingKernel_hasDerivWithinAt_dnu hBν hβ hβnu hν_d ⟨hy.1, hy.2.trans hx.2⟩ hη)) hν
  have hd1 := (hxν_d x hx ν hν).neg
  have hd2 := (hν_d 0 ⟨le_rfl, zero_le_one⟩ ν hν).mul
    (backsteppingKernel_hasDerivWithinAt_dnu hBν hβ hβnu hν_d hx hν)
  exact ((hd1.add hd2).add hd_int).congr
    (fun η hη ↦ by
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, f, k]
      exact backsteppingKernel_dx_formula hβ hdx hx_d hx hη)
    (by
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, f, k]
      exact backsteppingKernel_dx_formula hβ hdx hx_d hx hν)

/-- Explicit Volterra formula for `dxnu Bν (backsteppingKernel β)` on `[0, 1] × [-Bν, Bν]`
(`Bν > 0`). -/
lemma backsteppingKernel_dxnu_formula {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-Bν) Bν) :
    dxnu Bν (backsteppingKernel β) x ν =
      -(dxnu Bν β x ν) +
        (dnu Bν β 0 ν * backsteppingKernel β x ν +
          β 0 ν * dnu Bν (backsteppingKernel β) x ν) +
        ∫ y in (0 : ℝ)..x,
          (dxnu Bν β (x - y) ν * backsteppingKernel β y ν +
            dx β (x - y) ν * dnu Bν (backsteppingKernel β) y ν) :=
  (backsteppingKernel_hasDerivWithinAt_dxnu hBν hreg hx hν).derivWithin
    (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν)

/-- Joint continuity of `dxnu Bν (backsteppingKernel β)` on `[0, 1] × [-Bν, Bν]` (`Bν > 0`). -/
lemma backsteppingKernel_dxnu_continuousOn {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) :
    ContinuousOn (Function.uncurry (dxnu Bν (backsteppingKernel β))) (domainRect Bν) := by
  rcases hreg with ⟨hβ, hdx, hβnu, hdxnu, hx_d, hν_d, hxν_d⟩
  let hk := backsteppingKernel_continuousOn hβ
  let hkν := backsteppingKernel_dnu_continuousOn hBν hβ hβnu hν_d
  have hβ0 : ContinuousOn (fun p : ℝ × ℝ ↦ β 0 p.2) (domainRect Bν) :=
    hβ.comp (continuousOn_const.prodMk continuous_snd.continuousOn)
      fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  have hβν0 : ContinuousOn (fun p : ℝ × ℝ ↦ dnu Bν β 0 p.2) (domainRect Bν) :=
    hβnu.comp (continuousOn_const.prodMk continuous_snd.continuousOn)
      fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
  refine ((hdxnu.neg.add ((hβν0.mul hk).add (hβ0.mul hkν))).add
    ((continuousOn_conv_param_rect hdxnu hk).add
      (continuousOn_conv_param_rect hdx hkν))).congr ?_
  rintro ⟨x, ν⟩ ⟨hx, hν⟩
  dsimp only [Function.uncurry_apply_pair, Pi.add_apply, Pi.mul_apply, Pi.neg_apply] at hx hν ⊢
  rw [backsteppingKernel_dxnu_formula hBν ⟨hβ, hdx, hβnu, hdxnu, hx_d, hν_d, hxν_d⟩ hx hν]
  congr 1
  exact intervalIntegral.integral_add
    (intervalIntegrable_conv (slice_left_continuousOn hdxnu hν)
      (slice_left_continuousOn hk hν) hx)
    (intervalIntegrable_conv (slice_left_continuousOn hdx hν)
      (slice_left_continuousOn hkν hν) hx)

/-- Rectangular $C^{1,1}$ regularity transfers from `β` to `backsteppingKernel β` (`Bν > 0`). -/
lemma backsteppingKernel_hasRectC11Regularity {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) : HasRectC11Regularity Bν (backsteppingKernel β) :=
  ⟨backsteppingKernel_continuousOn hreg.1,
    backsteppingKernel_dx_continuousOn hreg.1 hreg.2.1 hreg.2.2.2.2.1,
    backsteppingKernel_dnu_continuousOn hBν hreg.1 hreg.2.2.1 hreg.2.2.2.2.2.1,
    backsteppingKernel_dxnu_continuousOn hBν hreg,
    fun _ hx _ hν ↦ (backsteppingKernel_dx_formula hreg.1 hreg.2.1 hreg.2.2.2.2.1 hx hν).symm ▸
      backsteppingKernel_hasDerivWithinAt_dx hreg.1 hreg.2.1 hreg.2.2.2.2.1 hx hν,
    fun _ hx _ hν ↦
      backsteppingKernel_hasDerivWithinAt_dnu hBν hreg.1 hreg.2.2.1 hreg.2.2.2.2.2.1 hx hν,
    fun _ hx _ hν ↦ (backsteppingKernel_dxnu_formula hBν hreg hx hν).symm ▸
      backsteppingKernel_hasDerivWithinAt_dxnu hBν hreg hx hν⟩

/-- Spatial differentiability of `dnu Bν (backsteppingKernel β)` with derivative `dxnu Bν k`. -/
lemma backsteppingKernel_dnu_hasDerivWithinAt_dx {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun ξ ↦ dnu Bν (backsteppingKernel β) ξ ν)
      (dxnu Bν (backsteppingKernel β) x ν) (Icc (0 : ℝ) 1) x := by
  have hk := backsteppingKernel_hasRectC11Regularity hBν hreg
  exact hasDerivWithinAt_dx_of_dnu_rect (neg_lt_self hBν) hk.1 hk.2.1 hk.2.2.2.1
    hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2 hx hν

/-- Mixed-partial Schwarz equality `dx (dnu Bν k) = dxnu Bν k` on `[0, 1] × [-Bν, Bν]`. -/
lemma backsteppingKernel_dx_dnu_eq_dxnu {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-Bν) Bν) :
    dx (dnu Bν (backsteppingKernel β)) x ν = dxnu Bν (backsteppingKernel β) x ν :=
  (backsteppingKernel_dnu_hasDerivWithinAt_dx hBν hreg hx hν).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma integral_sq_mul_exp_one_add (α y : ℝ) :
    (∫ s in (0 : ℝ)..y, α * (α * Real.exp (α * s) * (1 + α * s))) =
      α ^ 2 * y * Real.exp (α * y) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ α ^ 2 * s * Real.exp (α * s))
    (f' := fun s ↦ α * (α * Real.exp (α * s) * (1 + α * s))) (a := 0) (b := y)
    (fun s _ ↦ (((hasDerivAt_id' s).const_mul (α ^ 2)).mul
      (((hasDerivAt_id' s).const_mul α).exp)).congr_deriv (by ring))
    ((continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul
      (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable 0 y)
  simpa using h

/-- Mixed-derivative bound `\eqref{eq:k_nu_x_bound}` on `[0, 1] × [-Bν, Bν]` (`Bν > 0`). -/
lemma backsteppingKernel_dxnu_abs_le {Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν)
    {β : ℝ → ℝ → ℝ} (hbd : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dxnu Bν (backsteppingKernel β) x ν| ≤
      max (max Bβ Bβν) (max Bβx Bβxν) *
          Real.exp (max (max Bβ Bβν) (max Bβx Bβxν) * x) *
          (1 + 2 * max (max Bβ Bβν) (max Bβx Bβxν)) +
        max (max Bβ Bβν) (max Bβx Bβxν) ^ 2 * x *
          Real.exp (max (max Bβ Bβν) (max Bβx Bβxν) * x) *
          (max (max Bβ Bβν) (max Bβx Bβxν) + 1) := by
  let α : ℝ := max (max Bβ Bβν) (max Bβx Bβxν)
  rcases hbd with ⟨⟨hβ, hdx, hβnu, hdxnu, hx_d, hν_d, hxν_d⟩, hbnds⟩
  have hα0 : 0 ≤ α := (abs_nonneg (β 0 ν)).trans
    ((hbnds 0 ⟨le_rfl, zero_le_one⟩ ν hν).1.trans ((le_max_left Bβ Bβν).trans (le_max_left _ _)))
  have hb_α : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ η ∈ Icc (-Bν) Bν, |β ξ η| ≤ α := fun ξ hξ η hη ↦
    (hbnds ξ hξ η hη).1.trans ((le_max_left Bβ Bβν).trans (le_max_left _ _))
  have hbν_α : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ η ∈ Icc (-Bν) Bν, |dnu Bν β ξ η| ≤ α := fun ξ hξ η hη ↦
    (hbnds ξ hξ η hη).2.1.trans ((le_max_right Bβ Bβν).trans (le_max_left _ _))
  have hbx_α : ∀ ξ ∈ Icc (0 : ℝ) 1, |dx β ξ ν| ≤ α := fun ξ hξ ↦
    (hbnds ξ hξ ν hν).2.2.1.trans ((le_max_left Bβx Bβxν).trans (le_max_right _ _))
  have hbxν_α : ∀ ξ ∈ Icc (0 : ℝ) 1, |dxnu Bν β ξ ν| ≤ α := fun ξ hξ ↦
    (hbnds ξ hξ ν hν).2.2.2.trans ((le_max_right Bβx Bβxν).trans (le_max_right _ _))
  have hk_α : ∀ y ∈ Icc (0 : ℝ) 1, |backsteppingKernel β y ν| ≤ α * Real.exp (α * y) :=
    fun y hy ↦ backsteppingKernel_abs_le hβ hb_α hy hν
  have hkν_α : ∀ y ∈ Icc (0 : ℝ) 1,
      |dnu Bν (backsteppingKernel β) y ν| ≤ α * Real.exp (α * y) * (1 + α * y) := fun y hy ↦ by
    simpa only [max_self] using backsteppingKernel_dnu_abs_le hBν hβ hβnu hν_d hb_α hbν_α hy hν
  have h1 : |-(dxnu Bν β x ν)| ≤ α := by rw [abs_neg]; exact hbxν_α x hx
  have h2 : |dnu Bν β 0 ν * backsteppingKernel β x ν| ≤ α ^ 2 * Real.exp (α * x) := by
    rw [abs_mul]; exact (mul_le_mul (hbν_α 0 ⟨le_rfl, zero_le_one⟩ ν hν)
      (hk_α x hx) (abs_nonneg _) hα0).trans_eq (by ring)
  have h3 : |β 0 ν * dnu Bν (backsteppingKernel β) x ν| ≤
      α ^ 2 * Real.exp (α * x) * (1 + α * x) := by
    rw [abs_mul]; exact (mul_le_mul (hb_α 0 ⟨le_rfl, zero_le_one⟩ ν hν)
      (hkν_α x hx) (abs_nonneg _) hα0).trans_eq (by ring)
  have h4 : |∫ y in (0 : ℝ)..x, dxnu Bν β (x - y) ν * backsteppingKernel β y ν| ≤
      α * Real.exp (α * x) - α :=
    (abs_conv_le_integral (slice_left_continuousOn hdxnu hν)
      (backsteppingKernel_isVolterraSolution hβ hν).1
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
      hbxν_α hk_α hx).trans_eq (integral_sq_exp_sub α x)
  have h5 : |∫ y in (0 : ℝ)..x, dx β (x - y) ν * dnu Bν (backsteppingKernel β) y ν| ≤
      α ^ 2 * x * Real.exp (α * x) :=
    (abs_conv_le_integral (slice_left_continuousOn hdx hν)
      (slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ hβnu hν_d) hν)
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      hbx_α hkν_α hx).trans_eq (integral_sq_mul_exp_one_add α x)
  rw [backsteppingKernel_dxnu_formula hBν ⟨hβ, hdx, hβnu, hdxnu, hx_d, hν_d, hxν_d⟩ hx hν,
    intervalIntegral.integral_add
      (intervalIntegrable_conv (slice_left_continuousOn hdxnu hν)
        (backsteppingKernel_isVolterraSolution hβ hν).1 hx)
      (intervalIntegrable_conv (slice_left_continuousOn hdx hν)
        (slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ hβnu hν_d) hν) hx)]
  have h123 : |-(dxnu Bν β x ν) + (dnu Bν β 0 ν * backsteppingKernel β x ν +
        β 0 ν * dnu Bν (backsteppingKernel β) x ν)| ≤
      α + (α ^ 2 * Real.exp (α * x) + α ^ 2 * Real.exp (α * x) * (1 + α * x)) :=
    (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3)))
  have h45 : |(∫ y in (0 : ℝ)..x, dxnu Bν β (x - y) ν * backsteppingKernel β y ν) +
        ∫ y in (0 : ℝ)..x, dx β (x - y) ν * dnu Bν (backsteppingKernel β) y ν| ≤
      (α * Real.exp (α * x) - α) + α ^ 2 * x * Real.exp (α * x) :=
    (abs_add_le _ _).trans (add_le_add h4 h5)
  exact ((abs_add_le _ _).trans (add_le_add h123 h45)).trans_eq (by ring)

/-- `rectSupNorm` corollary of `\eqref{eq:k_nu_x_bound}`. -/
lemma backsteppingKernel_dxnu_abs_le_rectSupNorm {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-Bν) Bν) :
    |dxnu Bν (backsteppingKernel β) x ν| ≤
      max (max (rectSupNorm Bν β) (rectSupNorm Bν (dnu Bν β)))
            (max (rectSupNorm Bν (dx β)) (rectSupNorm Bν (dxnu Bν β))) *
          Real.exp (max (max (rectSupNorm Bν β) (rectSupNorm Bν (dnu Bν β)))
            (max (rectSupNorm Bν (dx β)) (rectSupNorm Bν (dxnu Bν β))) * x) *
          (1 + 2 * max (max (rectSupNorm Bν β) (rectSupNorm Bν (dnu Bν β)))
            (max (rectSupNorm Bν (dx β)) (rectSupNorm Bν (dxnu Bν β)))) +
        max (max (rectSupNorm Bν β) (rectSupNorm Bν (dnu Bν β)))
            (max (rectSupNorm Bν (dx β)) (rectSupNorm Bν (dxnu Bν β))) ^ 2 * x *
          Real.exp (max (max (rectSupNorm Bν β) (rectSupNorm Bν (dnu Bν β)))
            (max (rectSupNorm Bν (dx β)) (rectSupNorm Bν (dxnu Bν β))) * x) *
          (max (max (rectSupNorm Bν β) (rectSupNorm Bν (dnu Bν β)))
            (max (rectSupNorm Bν (dx β)) (rectSupNorm Bν (dxnu Bν β))) + 1) :=
  backsteppingKernel_dxnu_abs_le hBν ⟨hreg, fun _ hξ _ hη ↦ ⟨abs_le_rectSupNorm hreg.1 hξ hη,
    abs_le_rectSupNorm hreg.2.2.1 hξ hη, abs_le_rectSupNorm hreg.2.1 hξ hη,
    abs_le_rectSupNorm hreg.2.2.2.1 hξ hη⟩⟩ hx hν

/-- Joint continuity on `[0, 1] × ℝ` from `HasGlobalC1Regularity`. -/
lemma hasGlobalC1Regularity_continuousOn {f : ℝ → ℝ → ℝ} (hf : HasGlobalC1Regularity f) :
    ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ) := hf.continuousOn

/-- Global `dx` continuity and `HasDerivWithinAt` on `[0, 1] × ℝ` from `HasGlobalC1Regularity`. -/
lemma hasGlobalC1Regularity_dx {f : ℝ → ℝ → ℝ} (hf : HasGlobalC1Regularity f) :
    ContinuousOn (Function.uncurry (dx f)) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
        HasDerivWithinAt (fun ξ ↦ f ξ ν) (dx f x ν) (Icc (0 : ℝ) 1) x := by
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hf' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    simpa [hasGlobalC1Regularity_iff] using hf
  have hcd := (contDiffOn_succ_iff_fderivWithin hS).mp hf'
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ, HasDerivWithinAt (fun ξ ↦ f ξ ν)
      (fderivWithin ℝ (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ) (x, ν) (1, 0))
      (Icc (0 : ℝ) 1) x := fun x hx ν ↦ by
    have hF := (hcd.1 (x, ν) ⟨hx, mem_univ ν⟩).hasFDerivWithinAt
    have hg : HasDerivWithinAt (fun ξ ↦ (ξ, ν)) (1, 0) (Icc (0 : ℝ) 1) x :=
      (((hasFDerivWithinAt_id (𝕜 := ℝ) x (Icc (0 : ℝ) 1)).prodMk
        (hasFDerivWithinAt_const (𝕜 := ℝ) ν x (Icc (0 : ℝ) 1))).hasDerivWithinAt).congr_deriv
        (by ext <;> simp)
    exact hF.comp_hasDerivWithinAt x hg fun _ hξ ↦ by exact ⟨hξ, mem_univ ν⟩
  have heq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
      dx f x ν = fderivWithin ℝ (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ) (x, ν) (1, 0) :=
    fun x hx ν ↦ (hd x hx ν).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  refine ⟨((contDiffOn_zero.mp hcd.2.2).clm_apply continuousOn_const).congr
    fun p hp ↦ heq p.1 hp.1 p.2, fun x hx ν ↦ (heq x hx ν).symm ▸ hd x hx ν⟩

/-- Global `dnuReal` continuity and `HasDerivAt` on `[0, 1] × ℝ` from `HasGlobalC1Regularity`. -/
lemma hasGlobalC1Regularity_dnuReal {f : ℝ → ℝ → ℝ} (hf : HasGlobalC1Regularity f) :
    ContinuousOn (Function.uncurry (dnuReal f)) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ, HasDerivAt (fun η ↦ f x η) (dnuReal f x ν) ν := by
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hf' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    simpa [hasGlobalC1Regularity_iff] using hf
  have hcd := (contDiffOn_succ_iff_fderivWithin hS).mp hf'
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ, HasDerivAt (fun η ↦ f x η)
      (fderivWithin ℝ (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ) (x, ν) (0, 1)) ν :=
    fun x hx ν ↦ by
      have hF := (hcd.1 (x, ν) ⟨hx, mem_univ ν⟩).hasFDerivWithinAt
      have hg : HasDerivWithinAt (fun η ↦ (x, η)) (0, 1) (univ : Set ℝ) ν :=
        (((hasFDerivWithinAt_const (𝕜 := ℝ) x ν (univ : Set ℝ)).prodMk
          (hasFDerivWithinAt_id (𝕜 := ℝ) ν univ)).hasDerivWithinAt).congr_deriv
          (by ext <;> simp)
      exact hasDerivWithinAt_univ.mp
        (hF.comp_hasDerivWithinAt ν hg fun _ _ ↦ by exact ⟨hx, mem_univ _⟩)
  have heq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
      dnuReal f x ν =
        fderivWithin ℝ (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ) (x, ν) (0, 1) :=
    fun x hx ν ↦ (hd x hx ν).deriv
  refine ⟨((contDiffOn_zero.mp hcd.2.2).clm_apply continuousOn_const).congr
    fun p hp ↦ heq p.1 hp.1 p.2, fun x hx ν ↦ (heq x hx ν).symm ▸ hd x hx ν⟩

/-- Agreement between `dnu Bν f` and `dnuReal f` on `[0, 1] × [-Bν, Bν]` (`Bν > 0`). -/
lemma hasGlobalC1Regularity_dnu_eq_dnuReal {Bν : ℝ} (hBν : 0 < Bν) {f : ℝ → ℝ → ℝ}
    (hf : HasGlobalC1Regularity f) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-Bν) Bν) : dnu Bν f x ν = dnuReal f x ν :=
  ((hasGlobalC1Regularity_dnuReal hf).2 x hx ν).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν)

private lemma continuousOn_global_of_rect {g : ℝ → ℝ → ℝ}
    (hg : ∀ Bν > 0, ContinuousOn (Function.uncurry g) (domainRect Bν)) :
    ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  rintro ⟨x, ν⟩ ⟨hx, _⟩
  let Bν : ℝ := |ν| + 1
  have hBν : 0 < Bν := by positivity
  have hν_oo : ν ∈ Ioo (-Bν) Bν :=
    ⟨by linarith [abs_nonneg ν, neg_abs_le ν], by linarith [abs_nonneg ν, le_abs_self ν]⟩
  have hmem : domainRect Bν ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (x, ν) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Icc (0 : ℝ) 1 ×ˢ univ)
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, hν_oo⟩))
      fun _ hp ↦ ⟨hp.1.1, hp.2.2.1.le, hp.2.2.2.le⟩
  exact ((hg Bν hBν) (x, ν) ⟨hx, hν_oo.1.le, hν_oo.2.le⟩).mono_of_mem_nhdsWithin hmem

private lemma contDiffOn_one_of_partialDerivs {f fx fnu : ℝ → ℝ → ℝ}
    (hfx : ContinuousOn (Function.uncurry fx) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hfnu : ContinuousOn (Function.uncurry fnu) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hx_d : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
      HasDerivWithinAt (fun ξ ↦ f ξ ν) (fx x ν) (Icc (0 : ℝ) 1) x)
    (hν_d : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ, HasDerivAt (fun η ↦ f x η) (fnu x ν) ν) :
    HasGlobalC1Regularity f := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    fx p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + fnu p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_cont : ContinuousOn L S :=
    (hfx.smul continuousOn_const).add (hfnu.smul continuousOn_const)
  have hF : ∀ p₀ ∈ S, HasFDerivWithinAt (Function.uncurry f) (L p₀) S p₀ := by
    rintro ⟨x₀, ν₀⟩ ⟨hx₀, _⟩
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
    let B : ℝ := |ν₀| + 1
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_uniform_slope_bound_rect (f := fun η ξ ↦ f ξ η)
      (fnu := fun η ξ ↦ fx ξ η)
      (hfx.comp continuous_swap.continuousOn (s := Icc (-B) B ×ˢ Icc (0 : ℝ) 1)
        fun _ hp ↦ ⟨hp.2, mem_univ _⟩)
      (fun η _ ξ hξ ↦ hx_d ξ hξ η) hx₀ (by positivity : 0 < ε / 4)
    have hfx_at : ContinuousAt (fun η ↦ fx x₀ η) ν₀ :=
      ((hfx.comp (continuous_const.prodMk continuous_id).continuousOn
        (s := univ) fun _ _ ↦ ⟨hx₀, mem_univ _⟩).continuousAt Filter.univ_mem)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hfx_at (ε / 4) (by positivity)
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (hν_d x₀ hx₀ ν₀))
        (by positivity : 0 < ε / 2))
    let δ : ℝ := min (min δ₁ δ₂) (min δ₃ 1)
    have hδ : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos zero_lt_one)
    filter_upwards [inter_mem_nhdsWithin S (Metric.ball_mem_nhds (x₀, ν₀) hδ)] with ⟨x, η⟩ hmem
    have hdist : ‖(x, η) - (x₀, ν₀)‖ < δ := by simpa [dist_eq_norm] using hmem.2
    have hx_lt : |x - x₀| < δ := (le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using hdist)
    have hη_lt : |η - ν₀| < δ := (le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using hdist)
    have hη_B : η ∈ Icc (-B) B := by
      have h2 := abs_lt.mp (hη_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      exact ⟨by linarith [neg_abs_le ν₀], by linarith [le_abs_self ν₀]⟩
    have ht1 : |f x η - f x₀ η - fx x₀ η * (x - x₀)| ≤ (ε / 4) * |x - x₀| :=
      hδ₁ x hmem.1.1 (hx_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) η hη_B
    have ht2 : |(fx x₀ η - fx x₀ ν₀) * (x - x₀)| ≤ (ε / 4) * |x - x₀| := by
      have h2 : dist (fx x₀ η) (fx x₀ ν₀) < ε / 4 := hδ₂ (by
        rw [Real.dist_eq]; exact hη_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq] at h2; rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
    have ht3 : |f x₀ η - f x₀ ν₀ - fnu x₀ ν₀ * (η - ν₀)| ≤ (ε / 2) * |η - ν₀| := by
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using
        hδ₃ (by simpa [Real.dist_eq] using
          hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hsplit : f x η - f x₀ ν₀ - (fx x₀ ν₀ * (x - x₀) + fnu x₀ ν₀ * (η - ν₀)) =
        (f x η - f x₀ η - fx x₀ η * (x - x₀)) + (fx x₀ η - fx x₀ ν₀) * (x - x₀) +
          (f x₀ η - f x₀ ν₀ - fnu x₀ ν₀ * (η - ν₀)) := by ring
    have hnorm : ‖(x, η) - (x₀, ν₀)‖ = max |x - x₀| |η - ν₀| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rw [Real.norm_eq_abs]
    calc |f x η - f x₀ ν₀ - L (x₀, ν₀) ((x, η) - (x₀, ν₀))|
        = |f x η - f x₀ ν₀ - (fx x₀ ν₀ * (x - x₀) + fnu x₀ ν₀ * (η - ν₀))| := by simp [L]
      _ ≤ ((ε / 4) * |x - x₀| + (ε / 4) * |x - x₀|) + (ε / 2) * |η - ν₀| := by
          rw [hsplit]
          exact (abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
      _ ≤ (ε / 2) * ‖(x, η) - (x₀, ν₀)‖ + (ε / 2) * ‖(x, η) - (x₀, ν₀)‖ := by
          rw [hnorm]
          have hxn : |x - x₀| ≤ max |x - x₀| |η - ν₀| := le_max_left _ _
          have hηn : |η - ν₀| ≤ max |x - x₀| |η - ν₀| := le_max_right _ _
          nlinarith
      _ = ε * ‖(x, η) - (x₀, ν₀)‖ := by ring
  refine (contDiffOn_succ_iff_hasFDerivWithinAt (n := (0 : WithTop ℕ∞)) (by simp)).mpr
    fun p₀ hp₀ ↦ ⟨S, by rw [insert_eq_of_mem hp₀]; exact self_mem_nhdsWithin,
      fun h ↦ by simp at h, L, hF, contDiffOn_zero.mpr hL_cont⟩

private lemma hasGlobalC1_to_rect {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : HasGlobalC1Regularity β) :
    ContinuousOn (Function.uncurry β) (domainRect Bν) ∧
      ContinuousOn (Function.uncurry (dx β)) (domainRect Bν) ∧
      ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν) := by
  have hsub : domainRect Bν ⊆ Icc (0 : ℝ) 1 ×ˢ univ := Set.prod_mono Subset.rfl (subset_univ _)
  have hdx := hasGlobalC1Regularity_dx hβ
  have hdν := hasGlobalC1Regularity_dnuReal hβ
  exact ⟨(hasGlobalC1Regularity_continuousOn hβ).mono hsub, hdx.1.mono hsub,
    (hdν.1.mono hsub).congr fun p hp ↦ hasGlobalC1Regularity_dnu_eq_dnuReal hBν hβ hp.1 hp.2,
    fun x hx ν _ ↦ hdx.2 x hx ν,
    fun x hx ν hν ↦ (hasGlobalC1Regularity_dnu_eq_dnuReal hBν hβ hx hν).symm ▸
      (hdν.2 x hx ν).hasDerivWithinAt⟩

/-- Global $C^1([0, 1] \times \mathbb{R})$ regularity of `backsteppingKernel β` when
`HasGlobalC1Regularity β`. -/
lemma backsteppingKernel_hasGlobalC1Regularity {β : ℝ → ℝ → ℝ}
    (hβ : HasGlobalC1Regularity β) : HasGlobalC1Regularity (backsteppingKernel β) := by
  have hdν := hasGlobalC1Regularity_dnuReal hβ
  let k := backsteppingKernel β
  let g : ℝ → ℝ → ℝ := fun x ν ↦ MeasureTheory.volterraNeumannSolution (kernelCLM β ν) 0
    (fun ξ ↦ -(dnuReal β ξ ν) + ∫ y in (0 : ℝ)..ξ, dnuReal β (ξ - y) ν * k y ν) x
  have hg_eq : ∀ Bν > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, dnu Bν k x ν = g x ν := by
    intro Bν hBν x hx ν hν
    rcases hasGlobalC1_to_rect hBν hβ with ⟨hb, _, hbν, _, hnd⟩
    have hf_cont : ContinuousOn (fun ξ ↦ -(dnuReal β ξ ν) +
        ∫ y in (0 : ℝ)..ξ, dnuReal β (ξ - y) ν * k y ν) (Icc (0 : ℝ) 1) :=
      (hdν.1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hξ ↦ ⟨hξ, mem_univ ν⟩).neg.add
        (continuousOn_conv_Icc (hdν.1.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hξ ↦ ⟨hξ, mem_univ ν⟩) (backsteppingKernel_isVolterraSolution hb hν).1)
    have hsol_g := isVolterraSecondKindSolutionOn_volterraNeumannSolution zero_le_one
      (kernelCLM_continuousOn hb hν) hf_cont
    have hsol_d : IsVolterraSecondKindSolutionOn (kernelCLM β ν) 0 1
        (fun ξ ↦ -(dnuReal β ξ ν) + ∫ y in (0 : ℝ)..ξ, dnuReal β (ξ - y) ν * k y ν)
        (fun ξ ↦ dnu Bν k ξ ν) := by
      refine ⟨slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hb hbν hnd) hν,
        fun ξ hξ ↦ ?_⟩
      rw [volterraOp_kernelCLM_eq β ν _ hξ.1]
      have hfm := backsteppingKernel_dnu_formula hBν hb hbν hnd hξ hν
      have hcongr : (∫ y in (0 : ℝ)..ξ, dnu Bν β (ξ - y) ν * k y ν) =
          ∫ y in (0 : ℝ)..ξ, dnuReal β (ξ - y) ν * k y ν :=
        intervalIntegral.integral_congr fun y hy ↦ by
          have hy' : y ≤ ξ := (uIcc_of_le hξ.1 ▸ hy).2
          rw [hasGlobalC1Regularity_dnu_eq_dnuReal hBν hβ
            ⟨sub_nonneg.2 hy', by linarith [(uIcc_of_le hξ.1 ▸ hy).1, hξ.2]⟩ hν]
      have hd0 := hasGlobalC1Regularity_dnu_eq_dnuReal hBν hβ hξ hν
      linarith
    exact (hsol_d.eqOn (kernelCLM_continuousOn hb hν) hsol_g) hx
  refine contDiffOn_one_of_partialDerivs
    (continuousOn_global_of_rect fun Bν hBν ↦ by
      rcases hasGlobalC1_to_rect hBν hβ with ⟨hb, hxb, _, hxd, _⟩
      exact backsteppingKernel_dx_continuousOn hb hxb hxd)
    (continuousOn_global_of_rect fun Bν hBν ↦ by
      rcases hasGlobalC1_to_rect hBν hβ with ⟨hb, _, hbν, _, hnd⟩
      exact (backsteppingKernel_dnu_continuousOn hBν hb hbν hnd).congr
        (g := Function.uncurry g) fun p hp ↦ (hg_eq Bν hBν p.1 hp.1 p.2 hp.2).symm)
    (fun x hx ν ↦ by
      rcases hasGlobalC1_to_rect (Bν := |ν| + 1) (by positivity) hβ with ⟨hb, hxb, _, hxd, _⟩
      have hν_mem : ν ∈ Icc (-(|ν| + 1)) (|ν| + 1) :=
        ⟨by linarith [neg_abs_le ν], by linarith [le_abs_self ν]⟩
      exact (backsteppingKernel_dx_formula hb hxb hxd hx hν_mem).symm ▸
        backsteppingKernel_hasDerivWithinAt_dx (ν := ν) hb hxb hxd hx hν_mem)
    (fun x hx ν ↦ by
      let Bν : ℝ := |ν| + 1
      have hBν : 0 < Bν := by positivity
      rcases hasGlobalC1_to_rect hBν hβ with ⟨hb, _, hbν, _, hnd⟩
      have hν_oo : ν ∈ Ioo (-Bν) Bν :=
        ⟨by linarith [abs_nonneg ν, neg_abs_le ν], by linarith [abs_nonneg ν, le_abs_self ν]⟩
      have hd := backsteppingKernel_hasDerivWithinAt_dnu hBν hb hbν hnd hx ⟨hν_oo.1.le, hν_oo.2.le⟩
      rw [hg_eq Bν hBν x hx ν ⟨hν_oo.1.le, hν_oo.2.le⟩] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hν_oo.1 hν_oo.2))

/-- Global `C^1([0, 1] × ℝ)` existence, Volterra equation, and uniqueness on `[0, 1] × ℝ` from
`Lemma \ref{lemma_k_knu}`. -/
lemma lemma_k_knu_global {β : ℝ → ℝ → ℝ} (hβ : HasGlobalC1Regularity β) :
    (HasGlobalC1Regularity (backsteppingKernel β) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
        backsteppingKernel β x ν =
          -β x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * backsteppingKernel β y ν) ∧
    (∀ k : ℝ → ℝ → ℝ, HasGlobalC1Regularity k →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
        k x ν = -β x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * k y ν) →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ, k x ν = backsteppingKernel β x ν) := by
  have hβ_cont := hasGlobalC1Regularity_continuousOn hβ
  refine ⟨⟨backsteppingKernel_hasGlobalC1Regularity hβ, fun x hx ν ↦ ?_⟩,
    fun k hk hk_eq x hx ν ↦ ?_⟩
  · have hb := hβ_cont.mono (Set.prod_mono Subset.rfl (subset_univ _) :
      domainRect (|ν| + 1) ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    exact backsteppingKernel_eq hb hx ⟨by linarith [neg_abs_le ν], by linarith [le_abs_self ν]⟩
  · have hb := hβ_cont.mono (Set.prod_mono Subset.rfl (subset_univ _) :
      domainRect (|ν| + 1) ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    have hkc := (hasGlobalC1Regularity_continuousOn hk).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ, mem_univ ν⟩
    exact backsteppingKernel_unique hb ⟨by linarith [neg_abs_le ν], by linarith [le_abs_self ν]⟩
      hkc (fun ξ hξ ↦ hk_eq ξ hξ ν) x hx

/-- Global mixed-partial part of `Lemma \ref{lemma_k_knu}`: if `β ∈ C^1([0, 1] × ℝ)` and `β_{xν}`
exists and is jointly continuous on `[0, 1] × ℝ`, then `k_{xν}` exists and is jointly continuous
on `[0, 1] × ℝ`. -/
lemma lemma_k_knu_global_dxnu {β : ℝ → ℝ → ℝ} (hβ : HasGlobalC1Regularity β)
    (hd_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ, DifferentiableAt ℝ (fun η ↦ dx β x η) ν)
    (hdxnu_cont : ContinuousOn (Function.uncurry (dxnuReal β)) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
      HasDerivAt (fun η ↦ dx (backsteppingKernel β) x η)
        (dxnuReal (backsteppingKernel β) x ν) ν) ∧
    ContinuousOn (Function.uncurry (dxnuReal (backsteppingKernel β)))
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hrect_reg : ∀ Bν > 0, HasRectC11Regularity Bν β := fun Bν hBν ↦ by
    rcases hasGlobalC1_to_rect hBν hβ with ⟨hb, hxb, hbν, hxd, hnd⟩
    have hsub : domainRect Bν ⊆ Icc (0 : ℝ) 1 ×ˢ univ := Set.prod_mono Subset.rfl (subset_univ _)
    have heq_dxnu : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
        dxnu Bν β x ν = dxnuReal β x ν := fun x hx ν hν ↦
      (hd_dx x hx ν).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν)
    exact ⟨hb, hxb, hbν, (hdxnu_cont.mono hsub).congr fun p hp ↦ heq_dxnu p.1 hp.1 p.2 hp.2,
      hxd, hnd,
      fun x hx ν hν ↦ (heq_dxnu x hx ν hν).symm ▸ (hd_dx x hx ν).hasDerivAt.hasDerivWithinAt⟩
  have hd_k : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ,
      HasDerivAt (fun η ↦ dx (backsteppingKernel β) x η)
        (dxnuReal (backsteppingKernel β) x ν) ν := fun x hx ν ↦ by
    let Bν : ℝ := |ν| + 1
    have hBν : 0 < Bν := by positivity
    have hν_oo : ν ∈ Ioo (-Bν) Bν :=
      ⟨by linarith [abs_nonneg ν, neg_abs_le ν], by linarith [abs_nonneg ν, le_abs_self ν]⟩
    have hd := (backsteppingKernel_hasDerivWithinAt_dxnu hBν (hrect_reg Bν hBν) hx
      ⟨hν_oo.1.le, hν_oo.2.le⟩).hasDerivAt (Icc_mem_nhds hν_oo.1 hν_oo.2)
    simpa only [dxnuReal_apply, hd.deriv] using hd
  refine ⟨hd_k, continuousOn_global_of_rect fun Bν hBν ↦ ?_⟩
  refine (backsteppingKernel_dxnu_continuousOn hBν (hrect_reg Bν hBν)).congr ?_
  rintro ⟨x, ν⟩ ⟨hx, hν⟩
  exact ((hd_k x hx ν).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν)).symm

end KernelRegularity

end Papers.arxiv_2401_02511
