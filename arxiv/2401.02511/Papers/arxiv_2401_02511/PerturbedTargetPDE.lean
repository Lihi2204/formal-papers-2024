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

public import Papers.arxiv_2401_02511.KernelRegularity

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse Kernel Bounds and Perturbed Target PIDE

Inverse kernel Volterra bounds (`\ref{lemma:inverse_kernel_bound}`, `\eqref{eq:lhat_ppty}`,
`\eqref{eq:lhat_x_bound}`), error/nonlocal estimates `\eqref{eq:delta_x_bound}`–
`\eqref{eq:omega_x_bound}`, perturbed target PIDE `\eqref{eq:wt_def}`–`\eqref{eq:w1_def}`,
spatial-derivative PIDE `\eqref{eq:wx_xt}`, and Agmon's inequality for `arXiv:2401.02511v1`.

## Main declarations
- `Papers.arxiv_2401_02511.lemma_inverse_kernel_bound`,
  `Papers.arxiv_2401_02511.dx_inverseKernel_abs_le`,
  `Papers.arxiv_2401_02511.dx_deltaErr_abs_le`,
  `Papers.arxiv_2401_02511.dx_omegaTarget_abs_le`
- `Papers.arxiv_2401_02511.backsteppingTransform_hasDerivWithinAt_dt`,
  `Papers.arxiv_2401_02511.dx_backsteppingTransform_one`,
  `Papers.arxiv_2401_02511.dx_backsteppingTransform_hasDerivWithinAt_dt`,
  `Papers.arxiv_2401_02511.agmon_ineq_zero_of_one`

## Source correspondence
- `\label{lemma:inverse_kernel_bound}`, `\eqref{eq:lhat_ppty}`, `\eqref{eq:lhat_x_bound}`:
  `lemma_inverse_kernel_bound`, `backsteppingTransform_inverse_eq`, `dx_inverseKernel_abs_le`.
- `\eqref{eq:delta_bound}`–`\eqref{eq:omega_x_bound}`, `\eqref{eq:wt_def}`–`\eqref{eq:wx_xt}`:
  `deltaErr_abs_le`–`dx_omegaTarget_abs_le`, `backsteppingTransform_hasDerivWithinAt_dt`,
  `backsteppingTransform_one`, `dx_backsteppingTransform_one`,
  `dx_backsteppingTransform_hasDerivWithinAt_dt`.

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2401_02511

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### 1. Inverse Backstepping Kernel API and Bounds (`lemma:inverse_kernel_bound`) -/

private lemma slice_x {f : ℝ → ℝ → ℝ} {s₁ s₂ : Set ℝ} {t : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (s₁ ×ˢ s₂)) (ht : t ∈ s₂) :
    ContinuousOn (fun ξ ↦ f ξ t) s₁ :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ, ht⟩

private lemma slice_t0 {f : ℝ → ℝ → ℝ} {s₂ : Set ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ s₂)) :
    ContinuousOn (fun τ ↦ f 0 τ) s₂ :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩

private lemma slice_t0_snd {f : ℝ → ℝ → ℝ} {s₁ s₂ s₀ : Set ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ s₀)) (hsub : s₂ ⊆ s₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f 0 p.2) (s₁ ×ˢ s₂) :=
  (slice_t0 hf).comp (continuousOn_snd (s := s₁ ×ˢ s₂)) fun _ hp ↦ hsub hp.2

private lemma continuousOn_uncurry_add {s : Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) s) (hg : ContinuousOn (Function.uncurry g) s) :
    ContinuousOn (Function.uncurry fun x ν ↦ f x ν + g x ν) s := hf.add hg

private lemma conv_comm_mul (a b : ℝ → ℝ) (x : ℝ) :
    ∫ y in (0 : ℝ)..x, a (x - y) * b y = ∫ y in (0 : ℝ)..x, b (x - y) * a y :=
  (conv_comm_zero_left a b x).trans (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _)

/-- For `ν ∈ [-Bν, Bν]`, `inverseKernel kHat · ν` solves `\eqref{eq:lhat_def}` on `[0, 1]`. -/
lemma inverseKernel_isVolterraSolution {Bν : ℝ} {kHat : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν) :
    IsVolterraSecondKindSolutionOn (kernelCLM kHat ν) 0 1 (fun ξ ↦ kHat ξ ν)
      (fun ξ ↦ inverseKernel kHat ξ ν) :=
  isVolterraSecondKindSolutionOn_volterraNeumannSolution zero_le_one
    (kernelCLM_continuousOn hkHat hν) (slice_left_continuousOn hkHat hν)

/-- `inverseKernel kHat` satisfies `\eqref{eq:lhat_def}` on `[0, 1] × [-Bν, Bν]`. -/
lemma inverseKernel_eq {Bν : ℝ} {kHat : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν)) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) : inverseKernel kHat x ν =
      kHat x ν + ∫ y in (0 : ℝ)..x, kHat (x - y) ν * inverseKernel kHat y ν := by
  have heq := (inverseKernel_isVolterraSolution hkHat hν).2 x hx
  rw [volterraOp_kernelCLM_eq _ _ _ hx.1] at heq; linarith

/-- Uniqueness on `[0, 1]` of continuous solutions to `\eqref{eq:lhat_def}` at `ν ∈ [-Bν, Bν]`. -/
lemma inverseKernel_unique {Bν : ℝ} {kHat : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν)) {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν)
    {l : ℝ → ℝ} (hl_cont : ContinuousOn l (Icc (0 : ℝ) 1))
    (hl_eq : ∀ x ∈ Icc (0 : ℝ) 1, l x = kHat x ν + ∫ y in (0 : ℝ)..x, kHat (x - y) ν * l y) :
    ∀ x ∈ Icc (0 : ℝ) 1, l x = inverseKernel kHat x ν := fun x hx ↦
  IsVolterraSecondKindSolutionOn.eqOn (kernelCLM_continuousOn hkHat hν)
    ⟨hl_cont, fun ξ hξ ↦ by rw [volterraOp_kernelCLM_eq _ _ _ hξ.1]; linarith [hl_eq ξ hξ]⟩
    (inverseKernel_isVolterraSolution hkHat hν) hx

/-- Joint continuity of `inverseKernel kHat` on `[0, 1] × [-Bν, Bν]`. -/
lemma inverseKernel_continuousOn {Bν : ℝ} {kHat : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν)) :
    ContinuousOn (Function.uncurry (inverseKernel kHat)) (domainRect Bν) :=
  continuousOn_volterraNeumannSolution_param hkHat hkHat

/-- Residual Volterra identity `\eqref{eq:khat_delta}`: `kHat = -β + β * kHat + deltaErr`. -/
lemma kHat_eq_volterra_add_deltaErr {Bν : ℝ} {β kHat : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν)) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    kHat x ν = -β x ν + (∫ y in (0 : ℝ)..x, β (x - y) ν * kHat y ν) +
      deltaErr β (backsteppingKernel β) kHat x ν := by
  have hβs := slice_left_continuousOn hβ hν
  have hcongr : (∫ y in (0 : ℝ)..x, β (x - y) ν * kernelErr (backsteppingKernel β) kHat y ν) =
      (∫ y in (0 : ℝ)..x, β (x - y) ν * backsteppingKernel β y ν) -
        ∫ y in (0 : ℝ)..x, β (x - y) ν * kHat y ν :=
    (intervalIntegral.integral_congr fun _ _ ↦ by rw [kernelErr_apply]; ring).trans
      (intervalIntegral.integral_sub
        (intervalIntegrable_conv hβs (backsteppingKernel_isVolterraSolution hβ hν).1 hx)
        (intervalIntegrable_conv hβs (slice_left_continuousOn hkHat hν) hx))
  rw [deltaErr_apply, kernelErr_apply, hcongr]; linarith [backsteppingKernel_eq hβ hx hν]

/-- Volterra equation `\eqref{eq:lhat_delta}`: `lHat = (-β + δ) + δ * lHat`. -/
lemma inverseKernel_eq_volterra_delta {Bν : ℝ} {β kHat : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν)) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    inverseKernel kHat x ν = (-β x ν + deltaErr β (backsteppingKernel β) kHat x ν) +
      ∫ y in (0 : ℝ)..x, deltaErr β (backsteppingKernel β) kHat (x - y) ν *
        inverseKernel kHat y ν := by
  let k := backsteppingKernel β; let d := fun ξ ↦ deltaErr β k kHat ξ ν
  let l := fun ξ ↦ inverseKernel kHat ξ ν
  have hβs := slice_left_continuousOn hβ hν; have hkHs := slice_left_continuousOn hkHat hν
  have hls := (inverseKernel_isVolterraSolution hkHat hν).1
  have herrs := (backsteppingKernel_isVolterraSolution hβ hν).1.sub hkHs
  have hds : ContinuousOn d (Icc (0 : ℝ) 1) := herrs.neg.add (continuousOn_conv_Icc hβs herrs)
  have hsub0x : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hx.2
  have hassoc := conv_assoc_zero_left hx.1 (hβs.mono hsub0x) (hkHs.mono hsub0x) (hls.mono hsub0x)
  have iβl := intervalIntegrable_conv hβs hls hx
  have hconv_kHl : (∫ y in (0 : ℝ)..x, kHat (x - y) ν * l y) =
      (∫ y in (0 : ℝ)..x, d (x - y) * l y) - (∫ y in (0 : ℝ)..x, β (x - y) ν * l y) +
        ∫ y in (0 : ℝ)..x, (∫ r in (0 : ℝ)..(x - y), β (x - y - r) ν * kHat r ν) * l y := by
    have i1 := intervalIntegrable_conv hds hls hx
    rw [← intervalIntegral.integral_sub i1 iβl, ← intervalIntegral.integral_add (i1.sub iβl)
      (intervalIntegrable_conv (continuousOn_conv_Icc hβs hkHs) hls hx)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hkH := kHat_eq_volterra_add_deltaErr hβ hkHat (sub_mem_Icc hx (uIcc_of_le hx.1 ▸ hy)) hν
    dsimp only [d, k, l, Pi.sub_apply, Pi.add_apply] at hkH ⊢; rw [hkH]; ring
  have hcancel : (∫ y in (0 : ℝ)..x, β (x - y) ν * kHat y ν) -
        (∫ y in (0 : ℝ)..x, β (x - y) ν * l y) +
        ∫ y in (0 : ℝ)..x, β (x - y) ν * ∫ s in (0 : ℝ)..y, kHat (y - s) ν * l s = 0 := by
    have i1 := intervalIntegrable_conv hβs hkHs hx
    rw [← intervalIntegral.integral_sub i1 iβl, ← intervalIntegral.integral_add (i1.sub iβl)
      (intervalIntegrable_conv hβs (continuousOn_conv_Icc hkHs hls) hx)]
    refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans intervalIntegral.integral_zero
    rw [inverseKernel_eq hkHat (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx hy) hν]; ring
  dsimp only [d, l, k] at hconv_kHl hassoc hcancel ⊢
  linarith [inverseKernel_eq hkHat hx hν, kHat_eq_volterra_add_deltaErr hβ hkHat hx hν,
    hconv_kHl, hassoc, hcancel]

/-- Uniform bound `\eqref{eq:delta_bound}`: `|deltaErr β k kHat x ν| ≤ ε * (1 + Bβ)`. -/
lemma deltaErr_abs_le {Bβ ε : ℝ} {β k kHat : ℝ → ℝ → ℝ} {ν : ℝ}
    (hβ : ∀ ξ ∈ Icc (0 : ℝ) 1, |β ξ ν| ≤ Bβ)
    (herr : ∀ ξ ∈ Icc (0 : ℝ) 1, |kernelErr k kHat ξ ν| ≤ ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |deltaErr β k kHat x ν| ≤ ε * (1 + Bβ) := by
  rw [deltaErr_apply]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le (herr x hx))
    (abs_conv_le_one hβ herr hx))).trans_eq (by ring)

/-- Inverse kernel bound `\eqref{eq:lhat_bound}` on `[0, 1] × [-Bν, Bν]`. -/
lemma inverseKernel_abs_le {Bν Bβ ε : ℝ} {β kHat : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hBβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ)
    (herr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |kernelErr (backsteppingKernel β) kHat x ν| ≤ ε)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |inverseKernel kHat x ν| ≤ (Bβ + (1 + Bβ) * ε) * Real.exp ((1 + Bβ) * ε * x) := by
  let d := fun ξ ↦ deltaErr β (backsteppingKernel β) kHat ξ ν
  have hβs := slice_left_continuousOn hβ hν
  have herrs :=
    (backsteppingKernel_isVolterraSolution hβ hν).1.sub (slice_left_continuousOn hkHat hν)
  have hds : ContinuousOn d (Icc (0 : ℝ) 1) := herrs.neg.add (continuousOn_conv_Icc hβs herrs)
  have hd_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |d ξ| ≤ (1 + Bβ) * ε := fun ξ hξ ↦
    (deltaErr_abs_le (fun r hr ↦ hBβ r hr ν hν) (fun r hr ↦ herr r hr ν hν) hξ).trans_eq (by ring)
  refine abs_le_exp_of_volterra_eq hds (hβs.neg.add hds)
    (inverseKernel_isVolterraSolution hkHat hν).1
    (fun ξ hξ ↦ inverseKernel_eq_volterra_delta hβ hkHat hξ hν) hd_bd hx fun s hs ↦
    (abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le
      (hBβ s ⟨hs.1, hs.2.trans hx.2⟩ ν hν)) (hd_bd s ⟨hs.1, hs.2.trans hx.2⟩))

/-- Inverse transform `\eqref{eq:lhat_ppty}`: `u(x, t) = w(x, t) + ∫_0^x l̂ * w`. -/
lemma backsteppingTransform_inverse_eq {Bν : ℝ} {kHat u w : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hw : w = backsteppingTransform kHat u) {t : ℝ}
    (hu : ContinuousOn (fun y ↦ u y t) (Icc (0 : ℝ) 1)) (hu0 : u 0 t ∈ Icc (-Bν) Bν)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    u x t = w x t + ∫ y in (0 : ℝ)..x, inverseKernel kHat (x - y) (w 0 t) * w y t := by
  subst hw
  rw [show backsteppingTransform kHat u 0 t = u 0 t by simp [backsteppingTransform_apply]]
  let ν := u 0 t; let kH := fun ξ ↦ kHat ξ ν
  let lH := fun ξ ↦ inverseKernel kHat ξ ν; let ut := fun ξ ↦ u ξ t
  have hkHs := slice_left_continuousOn hkHat hu0
  have hlHs := (inverseKernel_isVolterraSolution hkHat hu0).1
  have hsub0x : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hx.2
  have hassoc := conv_assoc_zero_left hx.1 (hlHs.mono hsub0x) (hkHs.mono hsub0x) (hu.mono hsub0x)
  have hcomm_sub : (∫ s in (0 : ℝ)..x, (∫ r in (0 : ℝ)..(x - s), lH (x - s - r) * kH r) * ut s) =
      (∫ s in (0 : ℝ)..x, lH (x - s) * ut s) - ∫ s in (0 : ℝ)..x, kH (x - s) * ut s := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_conv hlHs hu hx)
      (intervalIntegrable_conv hkHs hu hx)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hl_eq := inverseKernel_eq hkHat (sub_mem_Icc hx (uIcc_of_le hx.1 ▸ hs)) hu0
    rw [conv_comm_mul lH kH (x - s), show ∫ r in (0 : ℝ)..(x - s), kH (x - s - r) * lH r =
      lH (x - s) - kH (x - s) by dsimp only [lH, kH, ν] at hl_eq ⊢; linarith]; ring
  have hsplit1 : (∫ y in (0 : ℝ)..x, lH (x - y) * (ut y - ∫ s in (0 : ℝ)..y, kH (y - s) * ut s)) =
      (∫ y in (0 : ℝ)..x, lH (x - y) * ut y) -
        ∫ y in (0 : ℝ)..x, lH (x - y) * ∫ s in (0 : ℝ)..y, kH (y - s) * ut s :=
    (intervalIntegral.integral_congr fun _ _ ↦ by ring).trans (intervalIntegral.integral_sub
      (intervalIntegrable_conv hlHs hu hx)
      (intervalIntegrable_conv hlHs (continuousOn_conv_Icc hkHs hu) hx))
  dsimp only [backsteppingTransform_apply, kH, lH, ut, ν] at hsplit1 hcomm_sub hassoc ⊢
  linarith [hsplit1, hcomm_sub, hassoc]

/-- Lemma `\ref{lemma:inverse_kernel_bound}`: inverse kernel bound and `\eqref{eq:lhat_ppty}`. -/
lemma lemma_inverse_kernel_bound {Bν Bβ ε : ℝ} {β kHat : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hBβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ)
    (herr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |kernelErr (backsteppingKernel β) kHat x ν| ≤ ε) : (∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |inverseKernel kHat x ν| ≤ (Bβ + (1 + Bβ) * ε) * Real.exp ((1 + Bβ) * ε * x)) ∧
    (∀ u w : ℝ → ℝ → ℝ, w = backsteppingTransform kHat u → ∀ t : ℝ,
      ContinuousOn (fun y ↦ u y t) (Icc (0 : ℝ) 1) → u 0 t ∈ Icc (-Bν) Bν → ∀ x ∈ Icc (0 : ℝ) 1,
        u x t = w x t + ∫ y in (0 : ℝ)..x, inverseKernel kHat (x - y) (w 0 t) * w y t) :=
  ⟨fun _ hx _ hν ↦ inverseKernel_abs_le hβ hkHat hBβ herr hx hν,
   fun _ _ hw _ hu hu0 _ hx ↦ backsteppingTransform_inverse_eq hkHat hw hu hu0 hx⟩

/-- Spatial derivative `HasDerivWithinAt` for `inverseKernel kHat` on `[0, 1]`. -/
lemma inverseKernel_hasDerivWithinAt_dx {Bν : ℝ} {kHat : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx kHat)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun ξ ↦ inverseKernel kHat ξ ν)
      (dx kHat x ν + kHat 0 ν * inverseKernel kHat x ν +
        ∫ y in (0 : ℝ)..x, dx kHat (x - y) ν * inverseKernel kHat y ν) (Icc (0 : ℝ) 1) x := by
  have hd := (hderiv x hx ν hν).add (hasDerivWithinAt_conv_left_Icc
    (slice_left_continuousOn hkHat hν) (slice_left_continuousOn hdx hν)
    (fun ξ hξ ↦ hderiv ξ hξ ν hν) (inverseKernel_isVolterraSolution hkHat hν).1 hx)
  rw [← add_assoc] at hd; exact hd.congr (fun ξ hξ ↦ by dsimp; rw [inverseKernel_eq hkHat hξ hν])
    (by dsimp; rw [inverseKernel_eq hkHat hx hν])

/-- Explicit Volterra formula for `dx (inverseKernel kHat)` on `[0, 1] × [-Bν, Bν]`. -/
lemma dx_inverseKernel_formula {Bν : ℝ} {kHat : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx kHat)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    dx (inverseKernel kHat) x ν = dx kHat x ν + kHat 0 ν * inverseKernel kHat x ν +
      ∫ y in (0 : ℝ)..x, dx kHat (x - y) ν * inverseKernel kHat y ν :=
  (inverseKernel_hasDerivWithinAt_dx hkHat hdx hderiv hx hν).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Joint continuity of `dx (inverseKernel kHat)` on `[0, 1] × [-Bν, Bν]`. -/
lemma dx_inverseKernel_continuousOn {Bν : ℝ} {kHat : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx kHat)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x) :
    ContinuousOn (Function.uncurry (dx (inverseKernel kHat))) (domainRect Bν) :=
  ((hdx.add ((slice_t0_snd (s₁ := Icc (0 : ℝ) 1) hkHat Subset.rfl).mul
      (inverseKernel_continuousOn hkHat))).add
    (continuousOn_conv_param_rect hdx (inverseKernel_continuousOn hkHat))).congr
    fun _ hp ↦ dx_inverseKernel_formula hkHat hdx hderiv hp.1 hp.2

/-- Uniform bound `\eqref{eq:lhat_x_bound}` on `|dx (inverseKernel kHat) x ν|`. -/
lemma dx_inverseKernel_abs_le {Bν kBar kBarX lBar : ℝ} {kHat : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx kHat)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x)
    (hkBar : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |kHat x ν| ≤ kBar)
    (hkBarX : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |dx kHat x ν| ≤ kBarX)
    (hlBar : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |inverseKernel kHat x ν| ≤ lBar)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dx (inverseKernel kHat) x ν| ≤ kBarX + kBar * lBar + kBarX * lBar := by
  rw [dx_inverseKernel_formula hkHat hdx hderiv hx hν]
  have hk0 := hkBar 0 ⟨le_rfl, zero_le_one⟩ ν hν
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (hkBarX x hx ν hν) ((abs_mul _ _).trans_le (mul_le_mul hk0 (hlBar x hx ν hν)
      (abs_nonneg _) ((abs_nonneg _).trans hk0)))))
    (abs_conv_le_one (fun ξ hξ ↦ hkBarX ξ hξ ν hν) (fun ξ hξ ↦ hlBar ξ hξ ν hν) hx))

/-! ### 2. Error and Nonlocal Bounds (`\eqref{eq:delta_x_bound}`–`\eqref{eq:omega_x_bound}`) -/

private lemma continuousOn_conv_param_time {Bν t₁ t₂ : ℝ} {a b : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (domainRect Bν))
    (hb : ContinuousOn (Function.uncurry b) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hv_cont : ContinuousOn v (Icc t₁ t₂)) (hv_mem : ∀ τ ∈ Icc t₁ t₂, v τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.1, a (p.1 - y) (v p.2) * b y p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
  rcases lt_or_ge t₂ t₁ with ht | ht
  · rw [Icc_eq_empty_of_lt ht, prod_empty]; exact continuousOn_empty _
  · let px := Set.projIcc (0 : ℝ) 1 zero_le_one; let pt := Set.projIcc t₁ t₂ ht
    let G : (ℝ × ℝ) → ℝ → ℝ := fun p y ↦
      a (max 0 ((px p.1 : ℝ) - (px y : ℝ))) (v (pt p.2)) * b (px y) (pt p.2)
    have hpx : Continuous fun r : ℝ ↦ (px r : ℝ) := continuous_subtype_val.comp continuous_projIcc
    have hpt : Continuous fun r : ℝ ↦ (pt r : ℝ) := continuous_subtype_val.comp continuous_projIcc
    have hG : Continuous (Function.uncurry G) :=
      (ha.comp_continuous ((continuous_const.max ((hpx.comp (continuous_fst.comp
          continuous_fst)).sub (hpx.comp continuous_snd))).prodMk
          (hv_cont.comp_continuous (hpt.comp (continuous_snd.comp continuous_fst))
            fun q ↦ (pt q.1.2).2))
        fun q ↦ ⟨max_zero_sub_mem_Icc (px q.1.1).2 (px q.2).2, hv_mem _ (pt q.1.2).2⟩).mul
        (hb.comp_continuous ((hpx.comp continuous_snd).prodMk
          (hpt.comp (continuous_snd.comp continuous_fst))) fun q ↦ ⟨(px q.2).2, (pt q.1.2).2⟩)
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hG continuous_fst).continuousOn.congr fun p hp ↦
        intervalIntegral.integral_congr fun y hy ↦ ?_
    simp [G, px, pt, Set.projIcc_of_mem zero_le_one hp.1,
      Set.projIcc_of_mem zero_le_one (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hp.1 hy),
      Set.projIcc_of_mem ht hp.2, max_eq_right (sub_nonneg.2 (uIcc_of_le hp.1.1 ▸ hy).2)]

/-- Spatial derivative of `kernelErr k kHat` equals `dx k - dx kHat`. -/
lemma dx_kernelErr_eq {k kHat : ℝ → ℝ → ℝ} {x ν : ℝ}
    (hk : DifferentiableWithinAt ℝ (fun ξ ↦ k ξ ν) (Icc (0 : ℝ) 1) x)
    (hkHat : DifferentiableWithinAt ℝ (fun ξ ↦ kHat ξ ν) (Icc (0 : ℝ) 1) x) :
    dx (kernelErr k kHat) x ν = dx k x ν - dx kHat x ν := dx_sub hk hkHat

/-- Parameter derivative of `kernelErr k kHat` equals `dnu Bν k - dnu Bν kHat`. -/
lemma dnu_kernelErr_eq {Bν : ℝ} {k kHat : ℝ → ℝ → ℝ} {x ν : ℝ}
    (hk : DifferentiableWithinAt ℝ (fun η ↦ k x η) (Icc (-Bν) Bν) ν)
    (hkHat : DifferentiableWithinAt ℝ (fun η ↦ kHat x η) (Icc (-Bν) Bν) ν) :
    dnu Bν (kernelErr k kHat) x ν = dnu Bν k x ν - dnu Bν kHat x ν := dnu_sub hk hkHat

/-- Mixed derivative of `kernelErr k kHat` equals `dxnu Bν k - dxnu Bν kHat`. -/
lemma dxnu_kernelErr_eq {Bν : ℝ} {k kHat : ℝ → ℝ → ℝ} {x ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν)
    (hk_x : ∀ η ∈ Icc (-Bν) Bν, DifferentiableWithinAt ℝ (fun ξ ↦ k ξ η) (Icc (0 : ℝ) 1) x)
    (hkHat_x : ∀ η ∈ Icc (-Bν) Bν, DifferentiableWithinAt ℝ (fun ξ ↦ kHat ξ η) (Icc (0 : ℝ) 1) x)
    (hk_xν : DifferentiableWithinAt ℝ (fun η ↦ dx k x η) (Icc (-Bν) Bν) ν)
    (hkHat_xν : DifferentiableWithinAt ℝ (fun η ↦ dx kHat x η) (Icc (-Bν) Bν) ν) :
    dxnu Bν (kernelErr k kHat) x ν = dxnu Bν k x ν - dxnu Bν kHat x ν :=
  dxnu_sub hν hk_x hkHat_x hk_xν hkHat_xν

/-- Rectangular $C^{1,1}$ regularity transfers to `kernelErr k kHat`. -/
lemma kernelErr_hasRectC11Regularity {Bν : ℝ} {k kHat : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat) :
    HasRectC11Regularity Bν (kernelErr k kHat) := by
  rcases hk with ⟨hk0, hkx, hkν, hkxν, hk_dx, hk_dν, hk_dxν⟩
  rcases hkHat with ⟨hh0, hhx, hhν, hhxν, hh_dx, hh_dν, hh_dxν⟩
  have hdx x hx ν hν := dx_kernelErr_eq (hk_dx x hx ν hν).differentiableWithinAt
    (hh_dx x hx ν hν).differentiableWithinAt
  have hdν x hx ν hν := dnu_kernelErr_eq (hk_dν x hx ν hν).differentiableWithinAt
    (hh_dν x hx ν hν).differentiableWithinAt
  have hdxν x hx ν hν := dxnu_kernelErr_eq hν
    (fun η hη ↦ (hk_dx x hx η hη).differentiableWithinAt)
    (fun η hη ↦ (hh_dx x hx η hη).differentiableWithinAt)
    (hk_dxν x hx ν hν).differentiableWithinAt (hh_dxν x hx ν hν).differentiableWithinAt
  exact ⟨hk0.sub hh0, (hkx.sub hhx).congr fun _ hp ↦ hdx _ hp.1 _ hp.2,
    (hkν.sub hhν).congr fun _ hp ↦ hdν _ hp.1 _ hp.2,
    (hkxν.sub hhxν).congr fun _ hp ↦ hdxν _ hp.1 _ hp.2,
    fun x hx ν hν ↦ (hdx x hx ν hν).symm ▸ (hk_dx x hx ν hν).sub (hh_dx x hx ν hν),
    fun x hx ν hν ↦ (hdν x hx ν hν).symm ▸ (hk_dν x hx ν hν).sub (hh_dν x hx ν hν),
    fun x hx ν hν ↦ (hdxν x hx ν hν).symm ▸ ((hk_dxν x hx ν hν).sub (hh_dxν x hx ν hν)).congr
      (fun η hη ↦ hdx x hx η hη) (hdx x hx ν hν)⟩

/-- Schwarz spatial differentiation of `dnu Bν f` under `HasRectC11Regularity Bν f`. -/
lemma dx_dnu_hasDerivWithinAt_of_hasRectC11Regularity {Bν : ℝ} (hBν : 0 < Bν) {f : ℝ → ℝ → ℝ}
    (hf : HasRectC11Regularity Bν f) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun ξ ↦ dnu Bν f ξ ν) (dxnu Bν f x ν) (Icc (0 : ℝ) 1) x :=
  hasDerivWithinAt_dx_of_dnu_rect (neg_lt_self hBν) hf.1 hf.2.1 hf.2.2.2.1
    hf.2.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.2.2 hx hν

/-- Mixed-partial Schwarz equality `dx (dnu Bν f) = dxnu Bν f` on `[0, 1] × [-Bν, Bν]`. -/
lemma dx_dnu_eq_dxnu_of_hasRectC11Regularity {Bν : ℝ} (hBν : 0 < Bν) {f : ℝ → ℝ → ℝ}
    (hf : HasRectC11Regularity Bν f) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    dx (dnu Bν f) x ν = dxnu Bν f x ν :=
  (dx_dnu_hasDerivWithinAt_of_hasRectC11Regularity hBν hf hx hν).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Spatial derivative `HasDerivWithinAt` for `deltaErr β k kHat` on `[0, 1]`. -/
lemma deltaErr_hasDerivWithinAt_dx {Bν : ℝ} {β k kHat : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hβ_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    (hk : ContinuousOn (Function.uncurry k) (domainRect Bν))
    (hk_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ k ξ ν) (dx k x ν) (Icc (0 : ℝ) 1) x)
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun ξ ↦ deltaErr β k kHat ξ ν)
      (-(dx (kernelErr k kHat) x ν) + β 0 ν * kernelErr k kHat x ν +
        ∫ y in (0 : ℝ)..x, dx β (x - y) ν * kernelErr k kHat y ν) (Icc (0 : ℝ) 1) x := by
  have herr_dx := (dx_kernelErr_eq (hk_dx x hx ν hν).differentiableWithinAt
    (hkHat_dx x hx ν hν).differentiableWithinAt).symm ▸ (hk_dx x hx ν hν).sub (hkHat_dx x hx ν hν)
  have hd := herr_dx.neg.add (hasDerivWithinAt_conv_left_Icc (slice_left_continuousOn hβ hν)
    (slice_left_continuousOn hβx hν) (fun ξ hξ ↦ hβ_dx ξ hξ ν hν)
    ((slice_left_continuousOn hk hν).sub (slice_left_continuousOn hkHat hν)) hx)
  rw [← add_assoc] at hd; exact hd.congr (fun _ _ ↦ rfl) rfl

/-- Explicit Volterra formula for `dx (deltaErr β k kHat)` on `[0, 1] × [-Bν, Bν]`. -/
lemma dx_deltaErr_formula {Bν : ℝ} {β k kHat : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hβ_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    (hk : ContinuousOn (Function.uncurry k) (domainRect Bν))
    (hk_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ k ξ ν) (dx k x ν) (Icc (0 : ℝ) 1) x)
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    dx (deltaErr β k kHat) x ν = -(dx (kernelErr k kHat) x ν) + β 0 ν * kernelErr k kHat x ν +
      ∫ y in (0 : ℝ)..x, dx β (x - y) ν * kernelErr k kHat y ν :=
  (deltaErr_hasDerivWithinAt_dx hβ hβx hβ_dx hk hk_dx hkHat hkHat_dx hx hν).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Joint continuity of `dx (deltaErr β k kHat)` on `[0, 1] × [-Bν, Bν]`. -/
lemma dx_deltaErr_continuousOn {Bν : ℝ} {β k kHat : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hβ_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    (hk : ContinuousOn (Function.uncurry k) (domainRect Bν))
    (hkx : ContinuousOn (Function.uncurry (dx k)) (domainRect Bν))
    (hk_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ k ξ ν) (dx k x ν) (Icc (0 : ℝ) 1) x)
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHatx : ContinuousOn (Function.uncurry (dx kHat)) (domainRect Bν))
    (hkHat_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x) :
    ContinuousOn (Function.uncurry (dx (deltaErr β k kHat))) (domainRect Bν) := by
  have herr := continuousOn_uncurry_sub hk hkHat
  refine ((((hkx.sub hkHatx).congr fun _ hp ↦ dx_kernelErr_eq
    (hk_dx _ hp.1 _ hp.2).differentiableWithinAt
    (hkHat_dx _ hp.1 _ hp.2).differentiableWithinAt).neg.add
    ((slice_t0_snd (s₁ := Icc (0 : ℝ) 1) hβ Subset.rfl).mul herr)).add
    (continuousOn_conv_param_rect hβx herr)).congr
    fun _ hp ↦ dx_deltaErr_formula hβ hβx hβ_dx hk hk_dx hkHat hkHat_dx hp.1 hp.2

/-- Uniform bound `\eqref{eq:delta_x_bound}` on `|dx (deltaErr β k kHat) x ν|`. -/
lemma dx_deltaErr_abs_le {Bν Bβ Bβx ε : ℝ} {β k kHat : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hβ_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    (hk : ContinuousOn (Function.uncurry k) (domainRect Bν))
    (hk_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ k ξ ν) (dx k x ν) (Icc (0 : ℝ) 1) x)
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x)
    (hBβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ)
    (hBβx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |dx β x ν| ≤ Bβx)
    (herr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |kernelErr k kHat x ν| ≤ ε)
    (herrX : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |dx (kernelErr k kHat) x ν| ≤ ε)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    |dx (deltaErr β k kHat) x ν| ≤ ε * (1 + Bβ + Bβx) := by
  rw [dx_deltaErr_formula hβ hβx hβ_dx hk hk_dx hkHat hkHat_dx hx hν]
  have hβ0 := hBβ 0 ⟨le_rfl, zero_le_one⟩ ν hν
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_neg _).trans_le (herrX x hx ν hν)) ((abs_mul _ _).trans_le (mul_le_mul hβ0
      (herr x hx ν hν) (abs_nonneg _) ((abs_nonneg _).trans hβ0)))))
    (abs_conv_le_one (fun ξ hξ ↦ hBβx ξ hξ ν hν) (fun ξ hξ ↦ herr ξ hξ ν hν) hx))).trans_eq
    (by ring)

/-- Bound `\eqref{eq:delta2_lyap}`: `|delta2Err Bν k kHat x ν| ≤ ε`. -/
lemma delta2Err_abs_le {Bν ε : ℝ} {k kHat : ℝ → ℝ → ℝ} {x ν : ℝ}
    (herr_nu : |dnu Bν (kernelErr k kHat) x ν| ≤ ε) :
    |delta2Err Bν k kHat x ν| ≤ ε := by rw [delta2Err_apply, abs_neg]; exact herr_nu

/-- Spatial derivative `HasDerivWithinAt` for `delta2Err Bν k kHat` via Schwarz symmetry. -/
lemma delta2Err_hasDerivWithinAt_dx {Bν : ℝ} (hBν : 0 < Bν) {k kHat : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun ξ ↦ delta2Err Bν k kHat ξ ν)
      (-(dxnu Bν (kernelErr k kHat) x ν)) (Icc (0 : ℝ) 1) x :=
  (dx_dnu_hasDerivWithinAt_of_hasRectC11Regularity hBν
    (kernelErr_hasRectC11Regularity hk hkHat) hx hν).neg

/-- Explicit formula for `dx (delta2Err Bν k kHat)` (`\eqref{eq:delta2_x_lyap}`). -/
lemma dx_delta2Err_formula {Bν : ℝ} (hBν : 0 < Bν) {k kHat : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    dx (delta2Err Bν k kHat) x ν = -(dxnu Bν (kernelErr k kHat) x ν) :=
  (delta2Err_hasDerivWithinAt_dx hBν hk hkHat hx hν).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Joint continuity of `dx (delta2Err Bν k kHat)` on `[0, 1] × [-Bν, Bν]`. -/
lemma dx_delta2Err_continuousOn {Bν : ℝ} (hBν : 0 < Bν) {k kHat : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat) :
    ContinuousOn (Function.uncurry (dx (delta2Err Bν k kHat))) (domainRect Bν) :=
  (kernelErr_hasRectC11Regularity hk hkHat).2.2.2.1.neg.congr fun _ hp ↦
    dx_delta2Err_formula hBν hk hkHat hp.1 hp.2

/-- Bound `\eqref{eq:delta2_x_lyap}`: `|dx (delta2Err Bν k kHat) x ν| ≤ ε`. -/
lemma dx_delta2Err_abs_le {Bν ε : ℝ} (hBν : 0 < Bν) {k kHat : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν)
    (herr_xnu : |dxnu Bν (kernelErr k kHat) x ν| ≤ ε) :
    |dx (delta2Err Bν k kHat) x ν| ≤ ε := by
  rw [dx_delta2Err_formula hBν hk hkHat hx hν, abs_neg]; exact herr_xnu

private lemma delta2Err_continuousOn {Bν : ℝ} {k kHat : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat) :
    ContinuousOn (Function.uncurry (delta2Err Bν k kHat)) (domainRect Bν) :=
  (kernelErr_hasRectC11Regularity hk hkHat).2.2.1.neg.congr fun _ _ ↦ rfl

/-- Spatial continuity of `omegaTarget Bν k kHat lHat w · t` on `[0, 1]`. -/
lemma omegaTarget_continuousOn_x {Bν : ℝ} {k kHat lHat w : ℝ → ℝ → ℝ} {t : ℝ}
    (hk_nu : ContinuousOn (fun ξ ↦ dnu Bν k ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hd2 : ContinuousOn (fun ξ ↦ delta2Err Bν k kHat ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hlHat : ContinuousOn (fun ξ ↦ lHat ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hw : ContinuousOn (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ omegaTarget Bν k kHat lHat w x t) (Icc (0 : ℝ) 1) :=
  (continuousOn_conv_Icc (hk_nu.add hd2) (hw.add (continuousOn_conv_Icc hlHat hw))).congr
    fun _ _ ↦ rfl

/-- Joint continuity of `omegaTarget Bν k kHat lHat w` on `[0, 1] × [t₁, t₂]`. -/
lemma omegaTarget_continuousOn_box {Bν t₁ t₂ : ℝ} {k kHat lHat w : ℝ → ℝ → ℝ}
    (hk_nu : ContinuousOn (Function.uncurry (dnu Bν k)) (domainRect Bν))
    (hd2 : ContinuousOn (Function.uncurry (delta2Err Bν k kHat)) (domainRect Bν))
    (hlHat : ContinuousOn (Function.uncurry lHat) (domainRect Bν))
    (hw : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hw0 : ∀ τ ∈ Icc t₁ t₂, w 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry (omegaTarget Bν k kHat lHat w))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
  have hw0_cont := slice_t0 hw
  have hg : ContinuousOn
      (Function.uncurry fun y τ ↦ w y τ + ∫ s in (0 : ℝ)..y, lHat (y - s) (w 0 τ) * w s τ)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    hw.add (continuousOn_conv_param_time hlHat hw hw0_cont hw0)
  exact (continuousOn_conv_param_time (continuousOn_uncurry_add hk_nu hd2) hg hw0_cont hw0).congr
    fun _ _ ↦ rfl

private lemma integral_abs_le_one {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∫ y in (0 : ℝ)..x, |g y| ≤ ∫ y in (0 : ℝ)..1, |g y| := by
  have hga : ContinuousOn (fun y ↦ |g y|) (Icc (0 : ℝ) 1) := continuous_abs.comp_continuousOn hg
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((hga.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable (μ := volume))
    ((hga.mono (uIcc_subset_Icc hx ⟨zero_le_one, le_rfl⟩)).intervalIntegrable (μ := volume))
  linarith [intervalIntegral.integral_nonneg (μ := volume) (f := fun y ↦ |g y|) hx.2
    fun _ _ ↦ abs_nonneg _]

private lemma conv_lHat_abs_le {l w : ℝ → ℝ} {lBar y : ℝ} (hl : ContinuousOn l (Icc (0 : ℝ) 1))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hl_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |l ξ| ≤ lBar)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    |w y + ∫ s in (0 : ℝ)..y, l (y - s) * w s| ≤ |w y| + lBar * ∫ s in (0 : ℝ)..1, |w s| := by
  have h1 := abs_conv_le_integral hl hw (continuous_abs.comp_continuousOn hw) hl_bd
    (fun _ _ ↦ le_rfl) hy
  rw [intervalIntegral.integral_const_mul (μ := volume)] at h1
  exact (abs_add_le _ _).trans (add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left
    (integral_abs_le_one hw hy) ((abs_nonneg _).trans (hl_bd 0 ⟨le_rfl, zero_le_one⟩)))))

private lemma abs_conv_conv_lHat_le {f l w : ℝ → ℝ} {C lBar x : ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hl : ContinuousOn l (Icc (0 : ℝ) 1))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hf_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |f ξ| ≤ C)
    (hl_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |l ξ| ≤ lBar) (hx : x ∈ Icc (0 : ℝ) 1) :
    |∫ y in (0 : ℝ)..x, f (x - y) * (w y + ∫ s in (0 : ℝ)..y, l (y - s) * w s)| ≤
      C * (lBar + 1) * ∫ y in (0 : ℝ)..1, |w y| := by
  let W := ∫ s in (0 : ℝ)..1, |w s|
  have hW0 : 0 ≤ W := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hl0 : 0 ≤ lBar := (abs_nonneg _).trans (hl_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hwa : ContinuousOn (fun y ↦ |w y|) (Icc (0 : ℝ) 1) := continuous_abs.comp_continuousOn hw
  have hm := abs_conv_le_integral hf (hw.add (continuousOn_conv_Icc hl hw))
    (hwa.add continuousOn_const) hf_bd (fun y hy ↦ conv_lHat_abs_le hl hw hl_bd hy) hx
  rw [intervalIntegral.integral_const_mul (μ := volume)] at hm
  have h1 : (∫ y in (0 : ℝ)..x, |w y| + lBar * W) ≤ (lBar + 1) * W := by
    rw [intervalIntegral.integral_add ((hwa.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩
        hx)).intervalIntegrable (μ := volume)) (intervalIntegrable_const (c := lBar * W)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    nlinarith [integral_abs_le_one hw hx, mul_nonneg hl0 hW0, hx.2]
  exact hm.trans ((mul_le_mul_of_nonneg_left h1 ((abs_nonneg _).trans
    (hf_bd 0 ⟨le_rfl, zero_le_one⟩))).trans_eq (by ring))

/-- Nonlocal bound `\eqref{eq:omega_bound}` on `|omegaTarget Bν k kHat lHat w x t|`. -/
lemma omegaTarget_abs_le {Bν kBarNu ε lBar : ℝ} {k kHat lHat w : ℝ → ℝ → ℝ} {t : ℝ}
    (hk_nu : ContinuousOn (fun ξ ↦ dnu Bν k ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hd2 : ContinuousOn (fun ξ ↦ delta2Err Bν k kHat ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hlHat : ContinuousOn (fun ξ ↦ lHat ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hw : ContinuousOn (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1))
    (hk_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |dnu Bν k ξ (w 0 t)| ≤ kBarNu)
    (hd2_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |delta2Err Bν k kHat ξ (w 0 t)| ≤ ε)
    (hlHat_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |lHat ξ (w 0 t)| ≤ lBar) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |omegaTarget Bν k kHat lHat w x t| ≤ (kBarNu + ε) * (lBar + 1) * ∫ y in (0 : ℝ)..1, |w y t| :=
  abs_conv_conv_lHat_le (hk_nu.add hd2) hlHat hw
    (fun ξ hξ ↦ (abs_add_le _ _).trans (add_le_add (hk_bd ξ hξ) (hd2_bd ξ hξ))) hlHat_bd hx

/-- Spatial derivative `HasDerivWithinAt` for `omegaTarget Bν k kHat lHat w` on `[0, 1]`. -/
lemma omegaTarget_hasDerivWithinAt_dx {Bν : ℝ} (hBν : 0 < Bν) {k kHat lHat w : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat) {t : ℝ}
    (hw0 : w 0 t ∈ Icc (-Bν) Bν) (hlHat : ContinuousOn (fun ξ ↦ lHat ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hw : ContinuousOn (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun ξ ↦ omegaTarget Bν k kHat lHat w ξ t)
      ((dnu Bν k 0 (w 0 t) + delta2Err Bν k kHat 0 (w 0 t)) *
        (w x t + ∫ s in (0 : ℝ)..x, lHat (x - s) (w 0 t) * w s t) + ∫ y in (0 : ℝ)..x,
          (dxnu Bν k (x - y) (w 0 t) + dx (delta2Err Bν k kHat) (x - y) (w 0 t)) *
            (w y t + ∫ s in (0 : ℝ)..y, lHat (y - s) (w 0 t) * w s t)) (Icc (0 : ℝ) 1) x :=
  hasDerivWithinAt_conv_left_Icc
    (slice_left_continuousOn (continuousOn_uncurry_add hk.2.2.1 (delta2Err_continuousOn hk hkHat))
      hw0)
    (slice_left_continuousOn (continuousOn_uncurry_add hk.2.2.2.1
      (dx_delta2Err_continuousOn hBν hk hkHat)) hw0)
    (fun _ hξ ↦ (dx_dnu_hasDerivWithinAt_of_hasRectC11Regularity hBν hk hξ hw0).add
      ((dx_delta2Err_formula hBν hk hkHat hξ hw0).symm ▸
        delta2Err_hasDerivWithinAt_dx hBν hk hkHat hξ hw0))
    (hw.add (continuousOn_conv_Icc hlHat hw)) hx

/-- Explicit derivative formula `\eqref{eq:omega_x_def}` for `dx (omegaTarget ...)`. -/
lemma dx_omegaTarget_formula {Bν : ℝ} (hBν : 0 < Bν) {k kHat lHat w : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat) {t : ℝ}
    (hw0 : w 0 t ∈ Icc (-Bν) Bν) (hlHat : ContinuousOn (fun ξ ↦ lHat ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hw : ContinuousOn (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dx (omegaTarget Bν k kHat lHat w) x t = (dnu Bν k 0 (w 0 t) + delta2Err Bν k kHat 0 (w 0 t)) *
        (w x t + ∫ s in (0 : ℝ)..x, lHat (x - s) (w 0 t) * w s t) + ∫ y in (0 : ℝ)..x,
          (dxnu Bν k (x - y) (w 0 t) + dx (delta2Err Bν k kHat) (x - y) (w 0 t)) *
            (w y t + ∫ s in (0 : ℝ)..y, lHat (y - s) (w 0 t) * w s t) :=
  (omegaTarget_hasDerivWithinAt_dx hBν hk hkHat hw0 hlHat hw hx).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Joint continuity of `dx (omegaTarget Bν k kHat lHat w)` on `[0, 1] × [t₁, t₂]`. -/
lemma dx_omegaTarget_continuousOn_box {Bν t₁ t₂ : ℝ} (hBν : 0 < Bν) {k kHat lHat w : ℝ → ℝ → ℝ}
    (hk : HasRectC11Regularity Bν k) (hkHat : HasRectC11Regularity Bν kHat)
    (hlHat : ContinuousOn (Function.uncurry lHat) (domainRect Bν))
    (hw : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hw0 : ∀ τ ∈ Icc t₁ t₂, w 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry (dx (omegaTarget Bν k kHat lHat w)))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
  have hw0_c := slice_t0 hw
  have hg_c : ContinuousOn
      (Function.uncurry fun y τ ↦ w y τ + ∫ s in (0 : ℝ)..y, lHat (y - s) (w 0 τ) * w s τ)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := hw.add (continuousOn_conv_param_time hlHat hw hw0_c hw0)
  refine ((((hk.2.2.1.add (delta2Err_continuousOn hk hkHat)).comp
      (continuousOn_const.prodMk (slice_t0_snd (s₁ := Icc (0 : ℝ) 1) hw Subset.rfl))
      fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hw0 _ hp.2⟩).mul hg_c).add
    (continuousOn_conv_param_time (continuousOn_uncurry_add hk.2.2.2.1
      (dx_delta2Err_continuousOn hBν hk hkHat)) hg_c hw0_c hw0)).congr fun _ hp ↦
    dx_omegaTarget_formula hBν hk hkHat (hw0 _ hp.2)
      (slice_left_continuousOn hlHat (hw0 _ hp.2)) (slice_x hw hp.2) hp.1

/-- Nonlocal derivative bound `\eqref{eq:omega_x_bound}` on `|dx (omegaTarget ...) x t|`. -/
lemma dx_omegaTarget_abs_le {Bν kBarNu kBarXNu ε lBar : ℝ} (hBν : 0 < Bν)
    {k kHat lHat w : ℝ → ℝ → ℝ} (hk : HasRectC11Regularity Bν k)
    (hkHat : HasRectC11Regularity Bν kHat) {t : ℝ} (hw0 : w 0 t ∈ Icc (-Bν) Bν)
    (hlHat : ContinuousOn (fun ξ ↦ lHat ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hw : ContinuousOn (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1))
    (hk_nu_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |dnu Bν k ξ (w 0 t)| ≤ kBarNu)
    (hk_xnu_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |dxnu Bν k ξ (w 0 t)| ≤ kBarXNu)
    (hd2_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |delta2Err Bν k kHat ξ (w 0 t)| ≤ ε)
    (hd2x_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |dx (delta2Err Bν k kHat) ξ (w 0 t)| ≤ ε)
    (hlHat_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |lHat ξ (w 0 t)| ≤ lBar) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |dx (omegaTarget Bν k kHat lHat w) x t| ≤
      (lBar * (kBarNu + ε) + (1 + lBar) * (kBarXNu + ε)) * (∫ y in (0 : ℝ)..1, |w y t|) +
        (kBarNu + ε) * |w x t| := by
  have h0 := (abs_add_le _ _).trans
    (add_le_add (hk_nu_bd 0 ⟨le_rfl, zero_le_one⟩) (hd2_bd 0 ⟨le_rfl, zero_le_one⟩))
  have ht1 := (abs_mul _ _).trans_le (mul_le_mul h0 (conv_lHat_abs_le hlHat hw hlHat_bd hx)
    (abs_nonneg _) ((abs_nonneg _).trans h0))
  have ht2 := abs_conv_conv_lHat_le ((slice_left_continuousOn hk.2.2.2.1 hw0).add
      (slice_left_continuousOn (dx_delta2Err_continuousOn hBν hk hkHat) hw0)) hlHat hw
    (fun ξ hξ ↦ (abs_add_le _ _).trans (add_le_add (hk_xnu_bd ξ hξ) (hd2x_bd ξ hξ))) hlHat_bd hx
  rw [dx_omegaTarget_formula hBν hk hkHat hw0 hlHat hw hx]
  exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

/-! ### 3. Closed-Loop Plant Calculus, Perturbed Target PIDE, and Agmon's Inequality -/

private lemma hasDerivWithinAt_dx_Icc {f : ℝ → ℝ → ℝ} {v ξ τ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1)
    (hd : HasDerivWithinAt (fun r ↦ f r τ) v (Icc (0 : ℝ) 1) ξ) :
    HasDerivWithinAt (fun r ↦ f r τ) (dx f ξ τ) (Icc (0 : ℝ) 1) ξ :=
  hd.congr_deriv (hd.derivWithin (uniqueDiffOn_Icc zero_lt_one ξ hξ)).symm

private lemma partials_Icc_Ici {n : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    (ContDiffOn ℝ (n : WithTop ℕ∞) (Function.uncurry (dx f)) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun ξ ↦ f ξ t) (dx f x t) (Icc (0 : ℝ) 1) x) ∧
    (ContDiffOn ℝ (n : WithTop ℕ∞)
        (Function.uncurry fun x t ↦ derivWithin (fun τ ↦ f x τ) (Ici (0 : ℝ)) t)
        (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ f x τ) (derivWithin (fun τ ↦ f x τ) (Ici (0 : ℝ)) t)
          (Ici (0 : ℝ)) t) := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Ici 0)
  have hcd := (contDiffOn_succ_iff_fderivWithin hS).mp
    (by simpa [Nat.cast_add] using hf : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) _ S)
  have hdx x (hx : x ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt
      (fun ξ ↦ f ξ t) (fderivWithin ℝ (Function.uncurry f) S (x, t) (1, 0))
      (Icc (0 : ℝ) 1) x := by
    have hc := HasFDerivWithinAt.comp x (hcd.1 (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
      ((hasFDerivWithinAt_id (𝕜 := ℝ) x _).prodMk (hasFDerivWithinAt_const (𝕜 := ℝ) t x _))
      fun ξ hξ ↦ show (ξ, t) ∈ S from ⟨hξ, ht⟩
    exact hc.hasDerivWithinAt.congr_deriv (by simp)
  have hdt x (hx : x ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt
      (fun τ ↦ f x τ) (fderivWithin ℝ (Function.uncurry f) S (x, t) (0, 1)) (Ici (0 : ℝ)) t := by
    have hc := HasFDerivWithinAt.comp t (hcd.1 (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
      ((hasFDerivWithinAt_const (𝕜 := ℝ) x t _).prodMk (hasFDerivWithinAt_id (𝕜 := ℝ) t _))
      fun τ hτ ↦ show (x, τ) ∈ S from ⟨hx, hτ⟩
    exact hc.hasDerivWithinAt.congr_deriv (by simp)
  have ex x hx t ht : dx f x t = fderivWithin ℝ (Function.uncurry f) S (x, t) (1, 0) :=
    (hdx x hx t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have et x hx t ht := (hdt x hx t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  exact ⟨⟨(hcd.2.2.clm_apply contDiffOn_const).congr fun p hp ↦ ex p.1 hp.1 p.2 hp.2,
      fun x hx t ht ↦ (hdx x hx t ht).congr_deriv (ex x hx t ht).symm⟩,
    ⟨(hcd.2.2.clm_apply contDiffOn_const).congr fun p hp ↦ et p.1 hp.1 p.2 hp.2,
      fun x hx t ht ↦ (hdt x hx t ht).congr_deriv (et x hx t ht).symm⟩⟩

/-- Joint continuity of `u` on `[0, 1] × [0, ∞)` from `IsClosedLoopPlantSolution`. -/
lemma isClosedLoopPlantSolution_continuousOn {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) : ContinuousOn (Function.uncurry u)
    (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := hsol.1.continuousOn

/-- `C^1` regularity of `dx u` on `[0, 1] × [0, ∞)` from `IsClosedLoopPlantSolution`. -/
lemma isClosedLoopPlantSolution_dx_contDiffOn {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) : ContDiffOn ℝ 1 (Function.uncurry (dx u))
    (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := (partials_Icc_Ici (n := 1) hsol.1).1.1

/-- Joint continuity of `dx u` on `[0, 1] × [0, ∞)` from `IsClosedLoopPlantSolution`. -/
lemma isClosedLoopPlantSolution_dx_continuousOn {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) : ContinuousOn (Function.uncurry (dx u))
    (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := (isClosedLoopPlantSolution_dx_contDiffOn hsol).continuousOn

/-- Spatial `HasDerivWithinAt` for `u` on `[0, 1]` from `IsClosedLoopPlantSolution`. -/
lemma isClosedLoopPlantSolution_hasDerivWithinAt_dx {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun ξ ↦ u ξ t) (dx u x t) (Icc (0 : ℝ) 1) x :=
  (partials_Icc_Ici (n := 1) hsol.1).1.2 x hx t ht

/-- Joint continuity of `∂_t u` on `[0, 1] × [0, ∞)` from `IsClosedLoopPlantSolution`. -/
lemma isClosedLoopPlantSolution_dt_continuousOn {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) :
    ContinuousOn (Function.uncurry fun x t ↦ derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := (partials_Icc_Ici (n := 1) hsol.1).2.1.continuousOn

/-- Temporal `HasDerivWithinAt` for `u` on `[0, ∞)` from `IsClosedLoopPlantSolution`. -/
lemma isClosedLoopPlantSolution_hasDerivWithinAt_dt {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun τ ↦ u x τ)
    (derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t) (Ici (0 : ℝ)) t :=
  (partials_Icc_Ici (n := 1) hsol.1).2.2 x hx t ht

/-- Joint continuity of `dx (dx u)` on `[0, 1] × [0, ∞)`. -/
lemma isClosedLoopPlantSolution_dxx_continuousOn {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) :
    ContinuousOn (Function.uncurry (dx (dx u))) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
  (partials_Icc_Ici (n := 0) (isClosedLoopPlantSolution_dx_contDiffOn hsol)).1.1.continuousOn

/-- Spatial `HasDerivWithinAt` for `dx u` on `[0, 1]`. -/
lemma isClosedLoopPlantSolution_dx_hasDerivWithinAt_dx {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun ξ ↦ dx u ξ t) (dx (dx u) x t) (Icc (0 : ℝ) 1) x :=
  (partials_Icc_Ici (n := 0) (isClosedLoopPlantSolution_dx_contDiffOn hsol)).1.2 x hx t ht

/-- Joint continuity of `∂_t (dx u)` on `[0, 1] × [0, ∞)`. -/
lemma isClosedLoopPlantSolution_dt_dx_continuousOn {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) :
    ContinuousOn (Function.uncurry fun x t ↦ derivWithin (fun τ ↦ dx u x τ) (Ici (0 : ℝ)) t)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
  (partials_Icc_Ici (n := 0) (isClosedLoopPlantSolution_dx_contDiffOn hsol)).2.1.continuousOn

/-- Temporal `HasDerivWithinAt` for `dx u` on `[0, ∞)`. -/
lemma isClosedLoopPlantSolution_dx_hasDerivWithinAt_dt {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun τ ↦ dx u x τ)
    (derivWithin (fun τ ↦ dx u x τ) (Ici (0 : ℝ)) t) (Ici (0 : ℝ)) t :=
  (partials_Icc_Ici (n := 0) (isClosedLoopPlantSolution_dx_contDiffOn hsol)).2.2 x hx t ht

/-- Mixed-partial symmetry `dx (∂_t u) = ∂_t (dx u)` on `[0, 1] × [0, ∞)`. -/
lemma isClosedLoopPlantSolution_dt_dx_eq_dx_dt {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) : dx (fun ξ τ ↦ derivWithin (fun r ↦ u ξ r) (Ici (0 : ℝ)) τ) x t =
      derivWithin (fun τ ↦ dx u x τ) (Ici (0 : ℝ)) t := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t + 1) ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
    Set.prod_mono Subset.rfl fun _ hτ ↦ hτ.1
  exact (hasDerivWithinAt_dx_of_dnu_rect (lt_add_of_le_of_pos ht zero_lt_one)
    ((isClosedLoopPlantSolution_continuousOn hsol).mono hsub)
    ((isClosedLoopPlantSolution_dx_continuousOn hsol).mono hsub)
    ((isClosedLoopPlantSolution_dt_dx_continuousOn hsol).mono hsub)
    (fun _ hξ _ hτ ↦ isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hξ hτ.1)
    (fun _ hξ _ hτ ↦ (isClosedLoopPlantSolution_hasDerivWithinAt_dt hsol hξ hτ.1).mono
      fun _ hr ↦ hr.1)
    (fun _ hξ _ hτ ↦ (isClosedLoopPlantSolution_dx_hasDerivWithinAt_dt hsol hξ hτ.1).mono
      fun _ hr ↦ hr.1) hx ⟨ht, by linarith⟩).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Boundary trace identity `backsteppingTransform kHat u 0 t = u 0 t`. -/
lemma backsteppingTransform_zero (kHat u : ℝ → ℝ → ℝ) (t : ℝ) :
    backsteppingTransform kHat u 0 t = u 0 t := by simp [backsteppingTransform_apply]

/-- Target inlet boundary condition `\eqref{eq:w1_def}`: `w(1, t) = 0`. -/
lemma backsteppingTransform_one {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    backsteppingTransform kHat u 1 t = 0 := by
  rw [backsteppingTransform_apply, hsol.2.2 t ht, feedbackControl_apply, sub_self]

/-- Joint continuity of `backsteppingTransform kHat u` on `[0, 1] × [t₁, t₂]`. -/
lemma backsteppingTransform_continuousOn_box {Bν t₁ t₂ : ℝ} {kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) : ContinuousOn
      (Function.uncurry (backsteppingTransform kHat u)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
  hu.sub (continuousOn_conv_param_time hkHat hu (slice_t0 hu) hu0)

/-- Spatial differentiability of `backsteppingTransform kHat u` via `conv_comm_zero_left`. -/
lemma backsteppingTransform_hasDerivWithinAt_dx {Bν : ℝ} {kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν)) {t : ℝ}
    (hu : ContinuousOn (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1))
    (hux : ContinuousOn (fun ξ ↦ dx u ξ t) (Icc (0 : ℝ) 1))
    (hu_dx : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ u r t) (dx u ξ t) (Icc (0 : ℝ) 1) ξ)
    (hu0 : u 0 t ∈ Icc (-Bν) Bν) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun ξ ↦ backsteppingTransform kHat u ξ t)
      (dx u x t - kHat x (u 0 t) * u 0 t - ∫ y in (0 : ℝ)..x, kHat (x - y) (u 0 t) * dx u y t)
      (Icc (0 : ℝ) 1) x := by
  have hd_conv :=
    hasDerivWithinAt_conv_left_Icc hu hux hu_dx (slice_left_continuousOn hkHat hu0) hx
  have hfn ξ (_ : ξ ∈ Icc (0 : ℝ) 1) := conv_comm_mul (fun r ↦ u r t) (fun r ↦ kHat r (u 0 t)) ξ
  have hval : u 0 t * kHat x (u 0 t) + ∫ z in (0 : ℝ)..x, dx u (x - z) t * kHat z (u 0 t) =
      kHat x (u 0 t) * u 0 t + ∫ y in (0 : ℝ)..x, kHat (x - y) (u 0 t) * dx u y t := by
    rw [conv_comm_mul (fun r ↦ dx u r t) (fun r ↦ kHat r (u 0 t)) x, mul_comm (u 0 t)]
  exact ((hu_dx x hx).sub ((hval ▸ hd_conv).congr
    (fun ξ hξ ↦ (hfn ξ hξ).symm) (hfn x hx).symm)).congr_deriv (by ring)

/-- Integration-by-parts formula for `dx (backsteppingTransform kHat u)`. -/
lemma dx_backsteppingTransform_ibp {Bν : ℝ} {kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν)) {t : ℝ}
    (hu : ContinuousOn (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1))
    (hux : ContinuousOn (fun ξ ↦ dx u ξ t) (Icc (0 : ℝ) 1))
    (hu_dx : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ u r t) (dx u ξ t) (Icc (0 : ℝ) 1) ξ)
    (hu0 : u 0 t ∈ Icc (-Bν) Bν) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dx (backsteppingTransform kHat u) x t =
      dx u x t - kHat x (u 0 t) * u 0 t - ∫ y in (0 : ℝ)..x, kHat (x - y) (u 0 t) * dx u y t :=
  (backsteppingTransform_hasDerivWithinAt_dx hkHat hu hux hu_dx hu0 hx).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Boundary trace derivative `dx (backsteppingTransform kHat u) 0 t`. -/
lemma dx_backsteppingTransform_zero {Bν : ℝ} {kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν)) {t : ℝ}
    (hu : ContinuousOn (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1))
    (hux : ContinuousOn (fun ξ ↦ dx u ξ t) (Icc (0 : ℝ) 1))
    (hu_dx : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ u r t) (dx u ξ t) (Icc (0 : ℝ) 1) ξ)
    (hu0 : u 0 t ∈ Icc (-Bν) Bν) :
    dx (backsteppingTransform kHat u) 0 t = dx u 0 t - kHat 0 (u 0 t) * u 0 t := by
  rw [dx_backsteppingTransform_ibp hkHat hu hux hu_dx hu0 ⟨le_rfl, zero_le_one⟩]; simp

/-- Joint continuity of `dx (backsteppingTransform kHat u)` on `[0, 1] × [t₁, t₂]`. -/
lemma dx_backsteppingTransform_continuousOn_box {Bν t₁ t₂ : ℝ} {kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hux : ContinuousOn (Function.uncurry (dx u)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun r ↦ u r τ) (dx u x τ) (Icc (0 : ℝ) 1) x)
    (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry (dx (backsteppingTransform kHat u)))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
  have hu0_s := slice_t0_snd (s₁ := Icc (0 : ℝ) 1) hu Subset.rfl
  have hk_c := hkHat.comp (continuousOn_fst.prodMk hu0_s) fun _ hp ↦ ⟨hp.1, hu0 _ hp.2⟩
  refine ((hux.sub (hk_c.mul hu0_s)).sub (continuousOn_conv_param_time hkHat hux
    (slice_t0 hu) hu0)).congr fun _ hp ↦ dx_backsteppingTransform_ibp hkHat (slice_x hu hp.2)
      (slice_x hux hp.2) (fun ξ hξ ↦ hu_dx ξ hξ _ hp.2) (hu0 _ hp.2) hp.1

/-- Second spatial derivative `HasDerivWithinAt` of `dx (backsteppingTransform kHat u)`. -/
lemma dx_backsteppingTransform_hasDerivWithinAt_dx {Bν : ℝ} {kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHatx : ContinuousOn (Function.uncurry (dx kHat)) (domainRect Bν))
    (hkHat_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x)
    {t : ℝ} (hu : ContinuousOn (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1))
    (hux : ContinuousOn (fun ξ ↦ dx u ξ t) (Icc (0 : ℝ) 1))
    (hu_dx : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ u r t) (dx u ξ t) (Icc (0 : ℝ) 1) ξ)
    (hux_dx : ∀ ξ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ dx u r t) (dx (dx u) ξ t) (Icc (0 : ℝ) 1) ξ)
    (hu0 : u 0 t ∈ Icc (-Bν) Bν) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun ξ ↦ dx (backsteppingTransform kHat u) ξ t)
      (dx (dx u) x t - dx kHat x (u 0 t) * u 0 t -
        (kHat 0 (u 0 t) * dx u x t + ∫ y in (0 : ℝ)..x, dx kHat (x - y) (u 0 t) * dx u y t))
      (Icc (0 : ℝ) 1) x :=
  (((hux_dx x hx).sub ((hkHat_dx x hx (u 0 t) hu0).mul_const (u 0 t))).sub
    (hasDerivWithinAt_conv_left_Icc (slice_left_continuousOn hkHat hu0)
      (slice_left_continuousOn hkHatx hu0) (fun ξ hξ ↦ hkHat_dx ξ hξ (u 0 t) hu0) hux hx)).congr
    (fun _ hξ ↦ dx_backsteppingTransform_ibp hkHat hu hux hu_dx hu0 hξ)
    (dx_backsteppingTransform_ibp hkHat hu hux hu_dx hu0 hx)

/-- Explicit formula for `dx (dx (backsteppingTransform kHat u))`. -/
lemma dx_dx_backsteppingTransform_formula {Bν : ℝ} {kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHatx : ContinuousOn (Function.uncurry (dx kHat)) (domainRect Bν))
    (hkHat_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x)
    {t : ℝ} (hu : ContinuousOn (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1))
    (hux : ContinuousOn (fun ξ ↦ dx u ξ t) (Icc (0 : ℝ) 1))
    (hu_dx : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ u r t) (dx u ξ t) (Icc (0 : ℝ) 1) ξ)
    (hux_dx : ∀ ξ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ dx u r t) (dx (dx u) ξ t)
      (Icc (0 : ℝ) 1) ξ) (hu0 : u 0 t ∈ Icc (-Bν) Bν) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dx (dx (backsteppingTransform kHat u)) x t = dx (dx u) x t - dx kHat x (u 0 t) * u 0 t -
        (kHat 0 (u 0 t) * dx u x t + ∫ y in (0 : ℝ)..x, dx kHat (x - y) (u 0 t) * dx u y t) :=
  (dx_backsteppingTransform_hasDerivWithinAt_dx hkHat hkHatx hkHat_dx hu hux hu_dx hux_dx
    hu0 hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Joint continuity of `dx (dx (backsteppingTransform kHat u))` on `[0, 1] × [t₁, t₂]`. -/
lemma backsteppingTransform_dxx_continuousOn {Bν t₁ t₂ : ℝ} {kHat u : ℝ → ℝ → ℝ}
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHatx : ContinuousOn (Function.uncurry (dx kHat)) (domainRect Bν))
    (hkHat_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ kHat ξ ν) (dx kHat x ν) (Icc (0 : ℝ) 1) x)
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hux : ContinuousOn (Function.uncurry (dx u)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (huxx : ContinuousOn (Function.uncurry (dx (dx u))) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hu_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun r ↦ u r τ) (dx u x τ) (Icc (0 : ℝ) 1) x)
    (hux_dx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun r ↦ dx u r τ) (dx (dx u) x τ) (Icc (0 : ℝ) 1) x)
    (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry (dx (dx (backsteppingTransform kHat u))))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
  have hu0_s := slice_t0_snd (s₁ := Icc (0 : ℝ) 1) hu Subset.rfl
  have hkx := hkHatx.comp (continuousOn_fst.prodMk hu0_s) fun _ hp ↦ ⟨hp.1, hu0 _ hp.2⟩
  have hk0 := hkHat.comp (continuousOn_const.prodMk hu0_s)
    fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hu0 _ hp.2⟩
  refine ((huxx.sub (hkx.mul hu0_s)).sub ((hk0.mul hux).add
    (continuousOn_conv_param_time hkHatx hux (slice_t0 hu) hu0))).congr fun _ hp ↦
    dx_dx_backsteppingTransform_formula hkHat hkHatx hkHat_dx (slice_x hu hp.2) (slice_x hux hp.2)
      (fun ξ hξ ↦ hu_dx ξ hξ _ hp.2) (fun ξ hξ ↦ hux_dx ξ hξ _ hp.2) (hu0 _ hp.2) hp.1

private lemma exists_time_box_mem_nhdsWithin {Bν : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    ∃ t₁ t₂ : ℝ, t ∈ Icc t₁ t₂ ∧ Icc t₁ t₂ ⊆ Ici (0 : ℝ) ∧ Icc t₁ t₂ ∈ 𝓝[Ici (0 : ℝ)] t ∧
      (0 < t → t ∈ Ioo t₁ t₂) ∧ ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Ioo (-Bν) Bν := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (((slice_t0 hu_cont) t ht) (isOpen_Ioo.mem_nhds hu0))
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · refine ⟨0, δ / 2, ⟨le_rfl, by linarith⟩, fun _ hτ ↦ hτ.1, Icc_mem_nhdsGE (by linarith),
      fun h ↦ absurd h (lt_irrefl 0), fun τ hτ ↦ hδ ⟨?_, hτ.1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; linarith [hτ.2]
  · let η := min (t / 2) (δ / 2); have hη : 0 < η := lt_min (half_pos ht_pos) (half_pos hδ_pos)
    have hsub : Icc (t - η) (t + η) ⊆ Ici (0 : ℝ) := fun _ hτ ↦
      (sub_nonneg.mpr ((min_le_left _ _).trans (half_le_self ht_pos.le))).trans hτ.1
    refine ⟨t - η, t + η, ⟨by linarith, by linarith⟩, hsub,
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)),
      fun _ ↦ ⟨by linarith, by linarith⟩, fun τ hτ ↦ hδ ⟨Metric.mem_ball.mpr ?_, hsub hτ⟩⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right (t / 2) (δ / 2), hτ.1, hτ.2]

/-- Perturbed target PIDE `\eqref{eq:wt_def}` for `w = backsteppingTransform kHat u`. -/
lemma backsteppingTransform_hasDerivWithinAt_dt {Bν : ℝ} (hBν : 0 < Bν) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : HasRectC11Regularity Bν β) (hkHat : HasRectC11Regularity Bν kHat)
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    let k := backsteppingKernel β; let lHat := inverseKernel kHat
    let w := backsteppingTransform kHat u
    HasDerivWithinAt (fun τ ↦ w x τ) (dx w x t - dx w 0 t * omegaTarget Bν k kHat lHat w x t +
      (deltaErr β k kHat x (w 0 t) + kernelErr k kHat 0 (w 0 t) *
        omegaTarget Bν k kHat lHat w x t) * w 0 t) (Ici (0 : ℝ)) t := by
  intro k lHat w; obtain ⟨t₁, t₂, ht_mem, hsub, hnhds, _, hu0_box⟩ :=
    exists_time_box_mem_nhdsWithin (isClosedLoopPlantSolution_continuousOn hsol) ht hu0
  have hu0_icc (τ) (hτ : τ ∈ Icc t₁ t₂) := Ioo_subset_Icc_self (hu0_box τ hτ)
  let dt_u : ℝ → ℝ → ℝ := fun ξ τ ↦ derivWithin (fun r ↦ u ξ r) (Ici (0 : ℝ)) τ
  let fτ : ℝ → ℝ → ℝ := fun y τ ↦
    dnu Bν kHat (x - y) (u 0 τ) * dt_u 0 τ * u y τ + kHat (x - y) (u 0 τ) * dt_u y τ
  let S := Icc (0 : ℝ) x ×ˢ Icc t₁ t₂
  have hS : S ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) := Set.prod_mono (Icc_subset_Icc_right hx.2) hsub
  have hu_S := (isClosedLoopPlantSolution_continuousOn hsol).mono hS
  have hdt_S := (isClosedLoopPlantSolution_dt_continuousOn hsol).mono hS
  have hmap_k : ContinuousOn (fun p : ℝ × ℝ ↦ (x - p.1, u 0 p.2)) S :=
    ((continuous_sub_left x).comp continuous_fst).continuousOn.prodMk
      (slice_t0_snd (isClosedLoopPlantSolution_continuousOn hsol) hsub)
  have hmap_bd : MapsTo (fun p : ℝ × ℝ ↦ (x - p.1, u 0 p.2)) S (domainRect Bν) :=
    fun _ hp ↦ ⟨sub_mem_Icc hx hp.1, hu0_icc _ hp.2⟩
  have hdt_sub {ξ} (hξ : ξ ∈ Icc (0 : ℝ) 1) {τ} (hτ : τ ∈ Icc t₁ t₂) :=
    (isClosedLoopPlantSolution_hasDerivWithinAt_dt hsol hξ (hsub hτ)).mono hsub
  have hd_w := (isClosedLoopPlantSolution_hasDerivWithinAt_dt hsol hx ht).sub
    ((hasDerivWithinAt_integral_right_param_Icc (f := fun y τ ↦ kHat (x - y) (u 0 τ) * u y τ)
      (fnu := fτ) hx.1 ((hkHat.1.comp hmap_k hmap_bd).mul hu_S)
      ((((hkHat.2.2.1.comp hmap_k hmap_bd).mul
        (slice_t0_snd (isClosedLoopPlantSolution_dt_continuousOn hsol) hsub)).mul hu_S).add
        ((hkHat.1.comp hmap_k hmap_bd).mul hdt_S))
      (fun y hy τ hτ ↦ ((hkHat.2.2.2.2.2.1 (x - y) (sub_mem_Icc hx hy) (u 0 τ)
        (hu0_icc τ hτ)).comp τ (hdt_sub ⟨le_rfl, zero_le_one⟩ hτ)
        fun _ hr ↦ hu0_icc _ hr).mul (hdt_sub (Icc_subset_Icc_right hx.2 hy) hτ))
      ht_mem).mono_of_mem_nhdsWithin hnhds)
  let ν := u 0 t; have hν_icc : ν ∈ Icc (-Bν) Bν := Ioo_subset_Icc_self hu0
  have hw0 : w 0 t = ν := backsteppingTransform_zero kHat u t
  have hu_t := slice_x (isClosedLoopPlantSolution_continuousOn hsol) ht
  have hux_t := slice_x (isClosedLoopPlantSolution_dx_continuousOn hsol) ht
  have hk_reg := backsteppingKernel_hasRectC11Regularity hBν hβ
  have hsplit_int : (∫ y in (0 : ℝ)..x, fτ y t) =
      dt_u 0 t * (∫ y in (0 : ℝ)..x, dnu Bν kHat (x - y) ν * u y t) +
        ((∫ y in (0 : ℝ)..x, kHat (x - y) ν * dx u y t) +
          ν * ∫ y in (0 : ℝ)..x, β (x - y) ν * kHat y ν) := by
    have i1 := (intervalIntegrable_conv (slice_left_continuousOn hkHat.2.2.1 hν_icc)
      hu_t hx).const_mul (dt_u 0 t)
    have i2 := intervalIntegrable_conv (slice_left_continuousOn hkHat.1 hν_icc) hux_t hx
    have i3 := (intervalIntegrable_conv (slice_left_continuousOn hkHat.1 hν_icc)
      (slice_left_continuousOn hβ.1 hν_icc) hx).const_mul ν
    rw [intervalIntegral.integral_congr (fun y hy ↦ show fτ y t =
        dt_u 0 t * (dnu Bν kHat (x - y) ν * u y t) +
          (kHat (x - y) ν * dx u y t + ν * (kHat (x - y) ν * β y ν)) by
          dsimp only [fτ, dt_u, ν]
          rw [hsol.2.1 y (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx hy) t ht]; ring),
      intervalIntegral.integral_add i1 (i2.add i3), intervalIntegral.integral_add i2 i3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      conv_comm_mul (fun r ↦ kHat r ν) (fun r ↦ β r ν) x]
  have hu_dx_t (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) :=
    isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hξ ht
  have hwx_eq := dx_backsteppingTransform_ibp hkHat.1 hu_t hux_t hu_dx_t hν_icc hx
  have hdt0_eq : dt_u 0 t = dx w 0 t - kernelErr k kHat 0 ν * ν := by
    have hk0 : k 0 ν = -β 0 ν := by
      simpa [k] using backsteppingKernel_eq hβ.1 ⟨le_rfl, zero_le_one⟩ hν_icc
    dsimp only [dt_u, w]; rw [hsol.2.1 0 ⟨le_rfl, zero_le_one⟩ t ht, kernelErr_apply, hk0]
    linarith [dx_backsteppingTransform_zero hkHat.1 hu_t hux_t hu_dx_t hν_icc]
  have hOmega_eq : (∫ y in (0 : ℝ)..x, dnu Bν kHat (x - y) ν * u y t) =
      omegaTarget Bν k kHat lHat w x t :=
    (intervalIntegral.integral_congr fun y hy ↦ by
      have hxy := sub_mem_Icc hx (uIcc_of_le hx.1 ▸ hy)
      have hd2 := dnu_kernelErr_eq (hk_reg.2.2.2.2.2.1 _ hxy _ hν_icc).differentiableWithinAt
        (hkHat.2.2.2.2.2.1 _ hxy _ hν_icc).differentiableWithinAt
      rw [← backsteppingTransform_inverse_eq hkHat.1 rfl hu_t hν_icc
          (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx hy),
        show dnu Bν kHat (x - y) ν =
            dnu Bν k (x - y) (w 0 t) + delta2Err Bν k kHat (x - y) (w 0 t)
          by rw [hw0, delta2Err_apply, hd2]; ring]).trans (omegaTarget_apply _ _ _ _ _ _ _).symm
  dsimp only [dt_u, w, k, lHat, ν] at hsplit_int hwx_eq hdt0_eq hOmega_eq hd_w
  refine hd_w.congr_deriv ?_
  rw [hsplit_int, hOmega_eq, hdt0_eq, hsol.2.1 x hx t ht, hw0]; dsimp only [w, k, lHat, ν]
  linarith [hwx_eq, show kHat x (u 0 t) * u 0 t = (-β x (u 0 t) +
    ∫ y in (0 : ℝ)..x, β (x - y) (u 0 t) * kHat y (u 0 t)) * u 0 t +
    deltaErr β (backsteppingKernel β) kHat x (u 0 t) * u 0 t by
    rw [← add_mul, ← kHat_eq_volterra_add_deltaErr hβ.1 hkHat.1 hx hν_icc]]

/-- Boundary derivative identity `\eqref{eq:wx_1}` obtained from `w_t(1, t) = 0`. -/
lemma dx_backsteppingTransform_one {Bν : ℝ} (hBν : 0 < Bν) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : HasRectC11Regularity Bν β) (hkHat : HasRectC11Regularity Bν kHat)
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hu0 : u 0 t ∈ Ioo (-Bν) Bν) : let k := backsteppingKernel β; let lHat := inverseKernel kHat
    let w := backsteppingTransform kHat u
    dx w 1 t = omegaTarget Bν k kHat lHat w 1 t * dx w 0 t - w 0 t *
      (deltaErr β k kHat 1 (w 0 t) +
        kernelErr k kHat 0 (w 0 t) * omegaTarget Bν k kHat lHat w 1 t) := by
  intro k lHat w; have hd_w :=
    backsteppingTransform_hasDerivWithinAt_dt hBν hβ hkHat hsol ⟨zero_le_one, le_rfl⟩ ht hu0
  have hd_zero : HasDerivWithinAt (fun τ ↦ w 1 τ) 0 (Ici (0 : ℝ)) t :=
    (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)).congr
      (fun _ hτ ↦ backsteppingTransform_one hsol hτ) (backsteppingTransform_one hsol ht)
  linarith [(uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici (0 : ℝ)) hd_w hd_zero]

/-- Time differentiability `\eqref{eq:wx_xt}` of `dx (backsteppingTransform kHat u)`. -/
lemma dx_backsteppingTransform_hasDerivWithinAt_dt {Bν : ℝ} (hBν : 0 < Bν)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : HasRectC11Regularity Bν β) (hkHat : HasRectC11Regularity Bν kHat)
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
    (hu0 : u 0 t ∈ Ioo (-Bν) Bν) : let k := backsteppingKernel β; let lHat := inverseKernel kHat
    let w := backsteppingTransform kHat u
    HasDerivWithinAt (fun τ ↦ dx w x τ) (dx (dx w) x t -
      dx w 0 t * dx (omegaTarget Bν k kHat lHat w) x t + (dx (deltaErr β k kHat) x (w 0 t) +
        kernelErr k kHat 0 (w 0 t) * dx (omegaTarget Bν k kHat lHat w) x t) * w 0 t)
      (Ici (0 : ℝ)) t := by
  intro k lHat w; obtain ⟨t₁, t₂, _, hsub, _, ht_oo, hu0_oo⟩ :=
    exists_time_box_mem_nhdsWithin (isClosedLoopPlantSolution_continuousOn hsol) ht.le hu0
  have ht_mem := ht_oo ht
  have hu0_icc (τ) (hτ : τ ∈ Icc t₁ t₂) := Ioo_subset_Icc_self (hu0_oo τ hτ)
  have hw0_icc : ∀ τ ∈ Icc t₁ t₂, w 0 τ ∈ Icc (-Bν) Bν :=
    fun τ hτ ↦ by simpa [w, backsteppingTransform_zero] using hu0_icc τ hτ
  have hSx : Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂ ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
    Set.prod_mono Subset.rfl hsub
  have hu_box := (isClosedLoopPlantSolution_continuousOn hsol).mono hSx
  have hux_box := (isClosedLoopPlantSolution_dx_continuousOn hsol).mono hSx
  have huxx_box := (isClosedLoopPlantSolution_dxx_continuousOn hsol).mono hSx
  let hx_u := fun {τ : ℝ} (hτ : τ ∈ Icc t₁ t₂) r (hr : r ∈ Icc (0 : ℝ) 1) ↦
    isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hr (hsub hτ)
  let hxx_u := fun {τ : ℝ} (hτ : τ ∈ Icc t₁ t₂) r (hr : r ∈ Icc (0 : ℝ) 1) ↦
    isClosedLoopPlantSolution_dx_hasDerivWithinAt_dx hsol hr (hsub hτ)
  have hw_box := backsteppingTransform_continuousOn_box hkHat.1 hu_box hu0_icc
  have hwx_box := dx_backsteppingTransform_continuousOn_box hkHat.1 hu_box hux_box
    (fun ξ hξ _ hτ ↦ hx_u hτ ξ hξ) hu0_icc
  have hwxx_box := backsteppingTransform_dxx_continuousOn hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1
    hu_box hux_box huxx_box (fun ξ hξ _ hτ ↦ hx_u hτ ξ hξ) (fun ξ hξ _ hτ ↦ hxx_u hτ ξ hξ) hu0_icc
  have hk_reg := backsteppingKernel_hasRectC11Regularity hBν hβ
  have hlHat_cont := inverseKernel_continuousOn hkHat.1
  have hdx_delta_cont := dx_deltaErr_continuousOn hβ.1 hβ.2.1 hβ.2.2.2.2.1 hk_reg.1 hk_reg.2.1
    hk_reg.2.2.2.2.1 hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1
  let om := omegaTarget Bν k kHat lHat w
  let wt : ℝ → ℝ → ℝ := fun τ ξ ↦ dx w ξ τ - dx w 0 τ * om ξ τ +
    (deltaErr β k kHat ξ (w 0 τ) + kernelErr k kHat 0 (w 0 τ) * om ξ τ) * w 0 τ
  let wxt : ℝ → ℝ → ℝ := fun τ ξ ↦ dx (dx w) ξ τ - dx w 0 τ * dx om ξ τ +
    (dx (deltaErr β k kHat) ξ (w 0 τ) + kernelErr k kHat 0 (w 0 τ) * dx om ξ τ) * w 0 τ
  let T := Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1
  have hswap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.1)) T := continuous_swap.continuousOn
  have hmap_sw : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) T (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hw0_t : ContinuousOn (fun p : ℝ × ℝ ↦ w 0 p.1) T := hw_box.comp
    (continuousOn_const.prodMk continuousOn_fst) fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.1⟩
  have hwx0_t : ContinuousOn (fun p : ℝ × ℝ ↦ dx w 0 p.1) T := hwx_box.comp
    (continuousOn_const.prodMk continuousOn_fst) fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hp.1⟩
  have herr0_sw := (hk_reg.1.sub hkHat.1).comp (continuousOn_const.prodMk hw0_t)
    fun _ hp ↦ ⟨⟨le_rfl, zero_le_one⟩, hw0_icc _ hp.1⟩
  have hOm_sw := (omegaTarget_continuousOn_box hk_reg.2.2.1 (delta2Err_continuousOn hk_reg hkHat)
    hlHat_cont hw_box hw0_icc).comp hswap hmap_sw
  have hOmx_sw := (dx_omegaTarget_continuousOn_box hBν hk_reg hkHat hlHat_cont hw_box
    hw0_icc).comp hswap hmap_sw
  have hfx_cont : ContinuousOn (Function.uncurry wt) T :=
    (((hwx_box.comp hswap hmap_sw).sub (hwx0_t.mul hOm_sw)).add
      (((((hk_reg.1.sub hkHat.1).neg.add (continuousOn_conv_param_rect hβ.1
        (continuousOn_uncurry_sub hk_reg.1 hkHat.1))).comp (continuousOn_snd.prodMk hw0_t)
        fun _ hp ↦ ⟨hp.2, hw0_icc _ hp.1⟩).add (herr0_sw.mul hOm_sw)).mul hw0_t)).congr
      fun _ _ ↦ rfl
  have hfxnu_cont : ContinuousOn (Function.uncurry wxt) T :=
    (((hwxx_box.comp hswap hmap_sw).sub (hwx0_t.mul hOmx_sw)).add
      (((hdx_delta_cont.comp (continuousOn_snd.prodMk hw0_t)
        fun _ hp ↦ ⟨hp.2, hw0_icc _ hp.1⟩).add (herr0_sw.mul hOmx_sw)).mul hw0_t)).congr
      fun _ _ ↦ rfl
  have h_tau (τ) (hτ : τ ∈ Icc t₁ t₂) (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) :=
    (backsteppingTransform_hasDerivWithinAt_dt hBν hβ hkHat hsol hξ (hsub hτ)
      (hu0_oo τ hτ)).mono hsub
  have h_xi (τ) (hτ : τ ∈ Icc t₁ t₂) (ξ) (hξ : ξ ∈ Icc (0 : ℝ) 1) :=
    hasDerivWithinAt_dx_Icc hξ (backsteppingTransform_hasDerivWithinAt_dx hkHat.1
      (slice_x hu_box hτ) (slice_x hux_box hτ) (hx_u hτ) (hu0_icc τ hτ) hξ)
  have h_xinu : ∀ τ ∈ Icc t₁ t₂, ∀ ξ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ wt τ r) (wxt τ ξ) (Icc (0 : ℝ) 1) ξ := fun τ hτ ξ hξ ↦ by
    let hut := slice_x hu_box hτ; let huxt := slice_x hux_box hτ
    let hw_τ := slice_x hw_box hτ; let hl_τ := slice_left_continuousOn hlHat_cont (hw0_icc τ hτ)
    have hOm_d := hasDerivWithinAt_dx_Icc hξ
      (omegaTarget_hasDerivWithinAt_dx hBν hk_reg hkHat (hw0_icc τ hτ) hl_τ hw_τ hξ)
    exact ((hasDerivWithinAt_dx_Icc hξ (dx_backsteppingTransform_hasDerivWithinAt_dx hkHat.1
      hkHat.2.1 hkHat.2.2.2.2.1 hut huxt (hx_u hτ) (hxx_u hτ) (hu0_icc τ hτ) hξ)).sub
      (hOm_d.const_mul (dx w 0 τ))).add
      (((hasDerivWithinAt_dx_Icc hξ (deltaErr_hasDerivWithinAt_dx hβ.1 hβ.2.1 hβ.2.2.2.2.1
        hk_reg.1 hk_reg.2.2.2.2.1 hkHat.1 hkHat.2.2.2.2.1 hξ (hw0_icc τ hτ))).add
        (hOm_d.const_mul (kernelErr k kHat 0 (w 0 τ)))).mul_const (w 0 τ))
  exact ((hasDerivWithinAt_dx_of_dnu_rect (f := fun τ ξ ↦ backsteppingTransform kHat u ξ τ)
    zero_lt_one (hw_box.comp hswap hmap_sw) hfx_cont hfxnu_cont h_tau h_xi h_xinu
    (Ioo_subset_Icc_self ht_mem) hx).hasDerivAt (Icc_mem_nhds ht_mem.1 ht_mem.2)).hasDerivWithinAt

/-- Agmon's inequality on `[0, 1]` for functions vanishing at `x = 1`. -/
lemma agmon_ineq_zero_of_one {g gx : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hgx : ContinuousOn gx (Icc (0 : ℝ) 1)) (hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g (gx x) (Icc (0 : ℝ) 1) x) (hg1 : g 1 = 0) :
    g 0 ^ 2 ≤ 2 * l2Norm g * l2Norm gx ∧ g 0 ^ 2 ≤ l2Sq g + l2Sq gx := by
  have h01 : uIcc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := (uIcc_of_le zero_le_one).subset
  have hint_prod : IntervalIntegrable (fun x ↦ 2 * g x * gx x) volume 0 1 :=
    ((((continuousOn_const (c := (2 : ℝ))).mul hg).mul hgx).mono h01).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun x ↦ g x * g x) (hg.mul hg) (fun x hx ↦
      let hd := (hderiv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      (hd.mul hd).congr_deriv (by ring)) hint_prod
  simp only [← sq, hg1, zero_pow two_ne_zero, zero_sub] at hftc
  have hcongr : (∫ x in (0 : ℝ)..1, ‖2 * g x * gx x‖) = 2 * ∫ x in (0 : ℝ)..1, |g x| * |gx x| :=
    (intervalIntegral.integral_congr fun _ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]).trans
      (intervalIntegral.integral_const_mul _ _)
  have hnorm := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
    (f := fun x ↦ 2 * g x * gx x)).trans_eq hcongr
  rw [hftc, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)] at hnorm
  let I : ℝ := ∫ x in (0 : ℝ)..1, |g x| * |gx x|
  have h_abs : IntervalIntegrable (fun x ↦ |g x| * |gx x|) volume 0 1 :=
    ((hg.abs.mul hgx.abs).mono h01).intervalIntegrable
  have h_g2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume 0 1 :=
    ((hg.pow 2).mono h01).intervalIntegrable
  have h_gx2 : IntervalIntegrable (fun x ↦ gx x ^ 2) volume 0 1 :=
    ((hgx.pow 2).mono h01).intervalIntegrable
  have hyoung : ∀ c : ℝ, 2 * c * I ≤ l2Sq g + c ^ 2 * l2Sq gx := fun c ↦ by
    have hint := intervalIntegral.integral_mono_on zero_le_one (h_abs.const_mul (2 * c))
      (h_g2.add (h_gx2.const_mul (c ^ 2))) fun x _ ↦ by
        nlinarith [sq_nonneg (|g x| - c * |gx x|), sq_abs (g x), sq_abs (gx x)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h_g2
      (h_gx2.const_mul (c ^ 2)), intervalIntegral.integral_const_mul] at hint
    simpa [I, l2Sq_apply, mul_assoc] using hint
  have hcs : I ≤ l2Norm g * l2Norm gx := by
    rw [l2Norm_apply, l2Norm_apply]
    rcases eq_or_lt_of_le (l2Sq_nonneg gx) with hgx_z | hgx_pos
    · rw [← hgx_z, Real.sqrt_zero, mul_zero]; by_contra! hI_pos
      have h2 := hyoung ((l2Sq g + 1) / (2 * I))
      rw [← hgx_z, mul_zero, add_zero] at h2; field_simp at h2; linarith
    · have h2 := hyoung (I / l2Sq gx); rw [← Real.sqrt_mul (l2Sq_nonneg g)]
      field_simp at h2; exact Real.le_sqrt_of_sq_le (by linarith)
  exact ⟨hnorm.trans (by linarith), by have h1 := hyoung 1; norm_num at h1; linarith⟩

end Papers.arxiv_2401_02511
