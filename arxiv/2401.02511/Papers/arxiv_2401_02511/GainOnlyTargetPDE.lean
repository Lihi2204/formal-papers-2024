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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gain-Only Target PIDE and Exact Inverse Backstepping Kernel Bounds

Formalizes the exact-kernel inverse backstepping bounds (`lemma_l_bound`, `dx l`), exact-kernel
nonlocal coefficient `\Omega` and boundary perturbation `\Gamma, \Gamma_t` bounds, and the
gain-only perturbed-boundary target PIDE (`\eqref{eq:wt_pbc_def}`, `\eqref{eq:w_perturbed_bc}`,
`\eqref{eq:wx_pbc}`, `\eqref{eq:wx1_pbc}`) from Section 8 (`\ref{sec:gain-only}`) of
`arXiv:2401.02511v1`.

## Main declarations

- `exactInverseKernel_eq`, `exactInverseKernel_transform_inv`,
  `exactInverseKernel_dnu_formula`, `lemma_l_bound`, `exactInverseKernel_dx_abs_le`
- `omegaTarget_exact_abs_le`, `dx_omegaTarget_exact_abs_le`, `gammaBoundary_abs_le`
- `backsteppingTransform_exact_one`, `backsteppingTransform_exact_hasDerivWithinAt_dt`,
  `gammaDot`, `gammaBoundary_hasDerivWithinAt_dt`, `gammaBoundary_dt_abs_le`,
  `dx_backsteppingTransform_exact_one`, `dx_backsteppingTransform_exact_hasDerivWithinAt_dt`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_02511

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### 1. Exact Inverse Backstepping Kernel, Regularity, and `lemma_l_bound` -/

section ExactInverseKernel
private lemma one_sub_mem_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 1 - y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 hy.2, by linarith [hy.1]⟩
private lemma icc_sub_ici {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) : Icc t₁ t₂ ⊆ Ici (0 : ℝ) :=
  fun _ h ↦ ht₁.trans h.1
private lemma box_subset_ici {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) :
    Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂ ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
  Set.prod_mono Subset.rfl (icc_sub_ici ht₁)
private lemma continuousOn_snd_box {t₁ t₂ : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₁ t₂)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
  hg.comp continuousOn_snd fun _ hp ↦ hp.2
private lemma continuousOn_swap_box {t₁ t₂ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂)) :
    ContinuousOn (Function.uncurry fun τ ξ ↦ g (ξ, τ)) (Icc t₁ t₂ ×ˢ Icc (0 : ℝ) 1) :=
  hg.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
private lemma conv_swap_mul (a b : ℝ → ℝ) (x : ℝ) :
    ∫ y in (0 : ℝ)..x, a (x - y) * b y = ∫ z in (0 : ℝ)..x, b (x - z) * a z :=
  (conv_comm_zero_left a b x).trans (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _)
private lemma backsteppingKernel_dx_hd {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    {ξ ν : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun r ↦ backsteppingKernel β r ν) (dx (backsteppingKernel β) ξ ν)
      (Icc (0 : ℝ) 1) ξ := (backsteppingKernel_dx_formula hβ hdx hderiv hξ hν).symm ▸
    backsteppingKernel_hasDerivWithinAt_dx hβ hdx hderiv hξ hν
private lemma continuousOn_conv_box {t₁ t₂ Bν : ℝ} (ht₁₂ : t₁ ≤ t₂) {νfn : ℝ → ℝ}
    (hν_m : ∀ τ ∈ Icc t₁ t₂, νfn τ ∈ Icc (-Bν) Bν) (hν_c : ContinuousOn νfn (Icc t₁ t₂))
    {a b : ℝ → ℝ → ℝ} (ha : ContinuousOn (Function.uncurry a) (domainRect Bν))
    (hb : ContinuousOn (Function.uncurry b) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.1, a (p.1 - y) (νfn p.2) * b y p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
  let px := Set.projIcc (0 : ℝ) 1 zero_le_one; let pt := Set.projIcc t₁ t₂ ht₁₂
  let hpx : Continuous fun r : ℝ ↦ (px r : ℝ) := continuous_subtype_val.comp continuous_projIcc
  let hpt : Continuous fun r : ℝ ↦ (pt r : ℝ) := continuous_subtype_val.comp continuous_projIcc
  let G (p : ℝ × ℝ) (y : ℝ) :=
    a (max 0 ((px p.1 : ℝ) - (px y : ℝ))) (νfn (pt p.2)) * b (px y) (pt p.2)
  have hG : Continuous (Function.uncurry G) := (ha.comp_continuous ((continuous_const.max
    ((hpx.comp (continuous_fst.comp continuous_fst)).sub (hpx.comp continuous_snd))).prodMk
    ((hν_c.comp_continuous hpt fun r ↦ (pt r).2).comp (continuous_snd.comp continuous_fst)))
    fun q ↦ ⟨max_zero_sub_mem_Icc (px q.1.1).2 (px q.2).2, hν_m _ (pt q.1.2).2⟩).mul
    (hb.comp_continuous ((hpx.comp continuous_snd).prodMk (hpt.comp (continuous_snd.comp
      continuous_fst))) fun q ↦ ⟨(px q.2).2, (pt q.1.2).2⟩)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG
    continuous_fst).continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
  dsimp only [G, px, pt]; rw [Set.projIcc_of_mem zero_le_one hp.1, Set.projIcc_of_mem ht₁₂ hp.2,
    Set.projIcc_of_mem zero_le_one (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hp.1 hy),
    max_eq_right (sub_nonneg.2 (uIcc_of_le hp.1.1 ▸ hy).2)]
private lemma continuousOn_slice_box {t₁ t₂ : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    {t : ℝ} (ht : t ∈ Icc t₁ t₂) : ContinuousOn (fun ξ ↦ g ξ t) (Icc (0 : ℝ) 1) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ, ht⟩
private lemma continuousOn_slice_ici {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : ContinuousOn (fun ξ ↦ f ξ t) (Icc (0 : ℝ) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ, ht⟩
private lemma continuousOn_rect_box {t₁ t₂ Bν : ℝ} {a : ℝ → ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    {νfn : ℝ → ℝ} (ha : ContinuousOn (Function.uncurry a) (domainRect Bν))
    (hg_c : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hg_m : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂, g p ∈ Icc (0 : ℝ) 1)
    (hν_c : ContinuousOn νfn (Icc t₁ t₂)) (hν_m : ∀ τ ∈ Icc t₁ t₂, νfn τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ a (g p) (νfn p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
  ha.comp (hg_c.prodMk (continuousOn_snd_box hν_c)) fun p hp ↦ ⟨hg_m p hp, hν_m p.2 hp.2⟩
private lemma exists_Icc_mem_nhdsWithin_Ici {Bν : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_c : ContinuousOn u₀ (Ici (0 : ℝ))) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hu₀_m : u₀ t ∈ Ioo (-Bν) Bν) :
    ∃ t₁ t₂, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t ∈ Icc t₁ t₂ ∧ Icc t₁ t₂ ∈ 𝓝[Ici (0 : ℝ)] t ∧
      ∀ τ ∈ Icc t₁ t₂, u₀ τ ∈ Ioo (-Bν) Bν := by
  rcases mem_nhdsWithin_iff.mp ((hu₀_c t ht).preimage_mem_nhdsWithin
    (isOpen_Ioo.mem_nhds hu₀_m)) with ⟨δ, hδ, hb⟩
  refine ⟨max 0 (t - δ / 2), t + δ / 2, le_max_left _ _, max_lt (by linarith [mem_Ici.1 ht])
    (by linarith), ⟨max_le ht (by linarith), by linarith⟩, mem_of_superset (inter_mem_nhdsWithin
    (Ici 0) (ball_mem_nhds t (half_pos hδ))) fun τ ⟨h0, h⟩ ↦ ?_, fun τ hτ ↦ hb ⟨mem_ball.2 <|
    Real.dist_eq _ _ ▸ abs_lt.2 ⟨by linarith [(le_max_right 0 _).trans hτ.1],
    by linarith [hτ.2]⟩, (le_max_left 0 _).trans hτ.1⟩⟩
  rw [mem_ball, Real.dist_eq, abs_lt] at h; exact ⟨max_le h0 (by linarith), by linarith⟩
private lemma intervalIntegrable_Icc_mul {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) : IntervalIntegrable (fun y ↦ a y * b y) volume 0 1 :=
  ((ha.mul hb).mono (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).subset).intervalIntegrable
private lemma abs_conv_le_add_const {a g k : ℝ → ℝ} {A C x : ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hk : ContinuousOn k (Icc (0 : ℝ) 1)) (ha_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |a ξ| ≤ A)
    (hg_bd : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ |k y| + C) (hC : 0 ≤ C) (hx : x ∈ Icc (0 : ℝ) 1) :
    |∫ y in (0 : ℝ)..x, a (x - y) * g y| ≤ A * ((∫ y in (0 : ℝ)..1, |k y|) + C) := by
  have hk1 :=
    (hk.abs.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable (μ := volume)
  have hmono : ∫ y in (0 : ℝ)..x, |k y| ≤ ∫ y in (0 : ℝ)..1, |k y| := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hk1 (hk.abs.mono
      (uIcc_subset_Icc hx ⟨zero_le_one, le_rfl⟩)).intervalIntegrable,
      intervalIntegral.integral_nonneg (μ := volume) hx.2 fun y _ ↦ abs_nonneg (k y)]
  have hint := abs_conv_le_integral ha hg (hk.abs.add continuousOn_const) ha_bd hg_bd hx
  dsimp only [Pi.add_apply] at hint; rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hk1 intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero] at hint
  exact hint.trans (mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_left hC hx.2])
    ((abs_nonneg _).trans (ha_bd 0 ⟨le_rfl, zero_le_one⟩)))
private lemma abs_add_conv_le {b w : ℝ → ℝ} {B y : ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hb_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |b ξ| ≤ B)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    |w y + ∫ s in (0 : ℝ)..y, b (y - s) * w s| ≤ |w y| + B * ∫ s in (0 : ℝ)..1, |w s| :=
  (abs_add_le _ _).trans (add_le_add le_rfl ((abs_conv_le_add_const hb hw hw hb_bd
    (fun _ _ ↦ (add_zero _).symm.le) le_rfl hy).trans_eq (by rw [add_zero])))
private lemma abs_conv_add_conv_le {a b w : ℝ → ℝ} {A B x : ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (ha_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |a ξ| ≤ A)
    (hb_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |b ξ| ≤ B) (hx : x ∈ Icc (0 : ℝ) 1) :
    |∫ y in (0 : ℝ)..x, a (x - y) * (w y + ∫ s in (0 : ℝ)..y, b (y - s) * w s)| ≤
      A * (1 + B) * ∫ y in (0 : ℝ)..1, |w y| :=
  (abs_conv_le_add_const ha (hw.add (continuousOn_conv_Icc hb hw)) hw ha_bd
    (fun _ hy ↦ abs_add_conv_le hb hw hb_bd hy) (mul_nonneg ((abs_nonneg (b 0)).trans
      (hb_bd 0 ⟨le_rfl, zero_le_one⟩)) (intervalIntegral.integral_nonneg zero_le_one
        fun _ _ ↦ abs_nonneg _)) hx).trans_eq (by ring)
private lemma hasDerivWithinAt_conv_param_t {t₁ t₂ Bν a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {A Aν : ℝ → ℝ → ℝ} (hA : ContinuousOn (Function.uncurry A) (domainRect Bν))
    (hAν : ContinuousOn (Function.uncurry Aν) (domainRect Bν))
    (hAd : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ η ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun r ↦ A ξ r) (Aν ξ η) (Icc (-Bν) Bν) η)
    {ν ν' : ℝ → ℝ} (hν_m : ∀ τ ∈ Icc t₁ t₂, ν τ ∈ Icc (-Bν) Bν)
    (hν'_c : ContinuousOn ν' (Icc t₁ t₂))
    (hν_d : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt ν (ν' τ) (Icc t₁ t₂) τ)
    {B Bt : ℝ → ℝ → ℝ} (hB_c : ContinuousOn (Function.uncurry B) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hBt_c : ContinuousOn (Function.uncurry Bt) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂))
    (hB_d : ∀ y ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun r ↦ B y r) (Bt y τ) (Icc t₁ t₂) τ) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    HasDerivWithinAt (fun τ ↦ ∫ y in (0 : ℝ)..a, A (a - y) (ν τ) * B y τ)
      (ν' t * (∫ y in (0 : ℝ)..a, Aν (a - y) (ν t) * B y t) +
        ∫ y in (0 : ℝ)..a, A (a - y) (ν t) * Bt y t) (Icc t₁ t₂) t := by
  let S := Icc (0 : ℝ) a ×ˢ Icc t₁ t₂
  have hsub : S ⊆ Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂ := prod_mono (Icc_subset_Icc_right ha.2) Subset.rfl
  have hmc : ContinuousOn (fun p : ℝ × ℝ ↦ (a - p.1, ν p.2)) S := (continuousOn_const.sub
    continuousOn_fst).prodMk (ContinuousOn.comp (fun τ hτ ↦ (hν_d τ hτ).continuousWithinAt)
    continuousOn_snd fun _ hp ↦ hp.2)
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (a - p.1, ν p.2)) S (domainRect Bν) :=
    fun p hp ↦ ⟨sub_mem_Icc ha hp.1, hν_m p.2 hp.2⟩
  have hAc := hA.comp hmc hmap; have hB1 := hB_c.mono hsub
  refine (hasDerivWithinAt_integral_right_param_Icc ha.1 (f := fun y τ ↦ A (a - y) (ν τ) * B y τ)
    (fnu := fun y τ ↦ Aν (a - y) (ν τ) * ν' τ * B y τ + A (a - y) (ν τ) * Bt y τ) (hAc.mul hB1)
    ((((hAν.comp hmc hmap).mul (hν'_c.comp continuousOn_snd fun _ hp ↦ hp.2)).mul hB1).add
      (hAc.mul (hBt_c.mono hsub))) (fun y hy τ hτ ↦ ((hAd (a - y) (sub_mem_Icc ha hy) (ν τ)
      (hν_m τ hτ)).comp τ (hν_d τ hτ) hν_m).mul (hB_d y ⟨hy.1, hy.2.trans ha.2⟩ τ hτ))
    ht).congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((intervalIntegrable_conv (slice_left_continuousOn hAν (hν_m t ht)) (continuousOn_slice_box
      hB_c ht) ha).const_mul (ν' t)) (intervalIntegrable_conv (slice_left_continuousOn hA
      (hν_m t ht)) (continuousOn_slice_box hBt_c ht) ha)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- `inverseKernel (backsteppingKernel β) · ν` solves the inverse Volterra equation. -/
lemma exactInverseKernel_isVolterraSolution {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν)) {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν) :
    IsVolterraSecondKindSolutionOn (kernelCLM (backsteppingKernel β) ν) 0 1
      (fun ξ ↦ backsteppingKernel β ξ ν) (fun ξ ↦ inverseKernel (backsteppingKernel β) ξ ν) :=
  isVolterraSecondKindSolutionOn_volterraNeumannSolution zero_le_one
    (kernelCLM_continuousOn (backsteppingKernel_continuousOn hβ) hν)
    (slice_left_continuousOn (backsteppingKernel_continuousOn hβ) hν)

/-- Exact inverse backstepping kernel Volterra equation on `[0, 1] × [-Bν, Bν]`. -/
lemma exactInverseKernel_eq {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν)) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    inverseKernel (backsteppingKernel β) x ν = backsteppingKernel β x ν + ∫ y in (0 : ℝ)..x,
      backsteppingKernel β (x - y) ν * inverseKernel (backsteppingKernel β) y ν := by
  have heq := (exactInverseKernel_isVolterraSolution hβ hν).2 x hx
  rw [volterraOp_kernelCLM_eq _ _ _ hx.1] at heq; linarith

/-- Joint continuity of `inverseKernel (backsteppingKernel β)` on `[0, 1] × [-Bν, Bν]`. -/
lemma exactInverseKernel_continuousOn {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν)) :
    ContinuousOn (Function.uncurry (inverseKernel (backsteppingKernel β))) (domainRect Bν) :=
  continuousOn_volterraNeumannSolution_param (backsteppingKernel_continuousOn hβ)
    (backsteppingKernel_continuousOn hβ)

/-- Inversion identity for the exact backstepping transform `w = backsteppingTransform k u`. -/
lemma exactInverseKernel_transform_inv {Bν : ℝ} {β u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν)) {t : ℝ}
    (hu : ContinuousOn (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1)) (hu0 : u 0 t ∈ Icc (-Bν) Bν)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    u x t = backsteppingTransform (backsteppingKernel β) u x t + ∫ y in (0 : ℝ)..x,
      inverseKernel (backsteppingKernel β) (x - y)
          (backsteppingTransform (backsteppingKernel β) u 0 t) *
        backsteppingTransform (backsteppingKernel β) u y t := by
  let k := backsteppingKernel β; let l := inverseKernel k; let ν := u 0 t
  have hk_s := slice_left_continuousOn (backsteppingKernel_continuousOn hβ) hu0
  have hl_s := (exactInverseKernel_isVolterraSolution hβ hu0).1
  have hsub_i : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have h1 := intervalIntegrable_conv hl_s hu hx
  have h3 : IntervalIntegrable (fun s ↦ (∫ r in (0 : ℝ)..(x - s), l (x - s - r) ν * k r ν) *
      u s t) volume 0 x := ((((continuousOn_conv_Icc hl_s hk_s).comp (continuous_sub_left
    x).continuousOn fun _ hs ↦ sub_mem_Icc hx hs).mul (hu.mono hsub_i)).mono
    (uIcc_of_le hx.1 ▸ Subset.rfl)).intervalIntegrable
  have hsub : (∫ y in (0 : ℝ)..x, l (x - y) ν * backsteppingTransform k u y t) =
      (∫ y in (0 : ℝ)..x, l (x - y) ν * u y t) -
        ∫ y in (0 : ℝ)..x, l (x - y) ν * ∫ s in (0 : ℝ)..y, k (y - s) ν * u s t := by
    rw [← intervalIntegral.integral_sub h1 (intervalIntegrable_conv hl_s
      (continuousOn_conv_Icc hk_s hu) hx)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [backsteppingTransform_apply]; ring
  have heq : (∫ s in (0 : ℝ)..x, l (x - s) ν * u s t - (∫ r in (0 : ℝ)..(x - s),
      l (x - s - r) ν * k r ν) * u s t) = ∫ s in (0 : ℝ)..x, k (x - s) ν * u s t :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hc := conv_swap_mul (l · ν) (k · ν) (x - s)
      have hl_eq := exactInverseKernel_eq hβ (sub_mem_Icc hx (uIcc_of_le hx.1 ▸ hs)) hu0
      rw [← sub_mul, show l (x - s) ν - ∫ r in (0 : ℝ)..(x - s), l (x - s - r) ν * k r ν =
        k (x - s) ν from by dsimp [l, k] at hl_eq hc ⊢; linarith]
  rw [backsteppingTransform_apply, show backsteppingTransform k u 0 t = ν by simp [ν,
    backsteppingTransform_apply], hsub, conv_assoc_zero_left hx.1 (hl_s.mono hsub_i)
    (hk_s.mono hsub_i) (hu.mono hsub_i), ← intervalIntegral.integral_sub h1 h3, heq]; ring
private noncomputable def exactInvDnuCandidate (Bν : ℝ) (β : ℝ → ℝ → ℝ) (x ν : ℝ) : ℝ :=
  MeasureTheory.volterraNeumannSolution (kernelCLM (backsteppingKernel β) ν) 0
    (fun ξ ↦ dnu Bν (backsteppingKernel β) ξ ν + ∫ y in (0 : ℝ)..ξ,
      dnu Bν (backsteppingKernel β) (ξ - y) ν * inverseKernel (backsteppingKernel β) y ν) x
private lemma exactInvDnuCandidate_continuousOn {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν) :
    ContinuousOn (Function.uncurry (exactInvDnuCandidate Bν β)) (domainRect Bν) :=
  let hkν := backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv
  continuousOn_volterraNeumannSolution_param (backsteppingKernel_continuousOn hβ)
    (f := fun ξ ν ↦ dnu Bν (backsteppingKernel β) ξ ν + ∫ y in (0 : ℝ)..ξ,
      dnu Bν (backsteppingKernel β) (ξ - y) ν * inverseKernel (backsteppingKernel β) y ν)
    (hkν.add (continuousOn_conv_param_rect hkν (exactInverseKernel_continuousOn hβ)))
private lemma exactInvDnuCandidate_eq {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    exactInvDnuCandidate Bν β x ν = dnu Bν (backsteppingKernel β) x ν +
      (∫ y in (0 : ℝ)..x, dnu Bν (backsteppingKernel β) (x - y) ν *
        inverseKernel (backsteppingKernel β) y ν) +
      ∫ y in (0 : ℝ)..x, backsteppingKernel β (x - y) ν * exactInvDnuCandidate Bν β y ν := by
  have hkν := slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv) hν
  have heq := (isVolterraSecondKindSolutionOn_volterraNeumannSolution zero_le_one
    (kernelCLM_continuousOn (backsteppingKernel_continuousOn hβ) hν)
    (hkν.add (continuousOn_conv_Icc hkν (exactInverseKernel_isVolterraSolution hβ hν).1))).2 x hx
  rw [volterraOp_kernelCLM_eq _ _ _ hx.1] at heq; dsimp only [Pi.add_apply] at heq
  change exactInvDnuCandidate Bν β x ν - ∫ y in (0 : ℝ)..x,
    backsteppingKernel β (x - y) ν * exactInvDnuCandidate Bν β y ν = _ at heq; linarith
private lemma exactInverseKernel_hasDerivWithinAt_dnuCandidate {Bν : ℝ} (hBν : 0 < Bν)
    {β : ℝ → ℝ → ℝ} (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun η ↦ inverseKernel (backsteppingKernel β) x η)
      (exactInvDnuCandidate Bν β x ν) (Icc (-Bν) Bν) ν := by
  let k := backsteppingKernel β; let l := inverseKernel k; let kν := dnu Bν k
  let g := exactInvDnuCandidate Bν β
  have hk_c := backsteppingKernel_continuousOn hβ; have hl_c := exactInverseKernel_continuousOn hβ
  have hkν_c := backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv
  have hcomp : IsCompact (domainRect Bν) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Bk, hBk⟩ := hcomp.exists_bound_of_continuousOn hk_c
  obtain ⟨Ml, hMl⟩ := hcomp.exists_bound_of_continuousOn hl_c
  obtain ⟨Mkν, hMkν⟩ := hcomp.exists_bound_of_continuousOn hkν_c
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ domainRect Bν := by simp [domainRect_def, hBν.le]
  have hBk0 := (norm_nonneg _).trans (hBk _ h00); have hMl0 := (norm_nonneg _).trans (hMl _ h00)
  have hMkν0 := (norm_nonneg _).trans (hMkν _ h00)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  let M : ℝ := (1 + Ml + Mkν) * Real.exp Bk + 1; have hM_pos : 0 < M := by positivity
  let ε' : ℝ := ε / M; have hε' : 0 < ε' := div_pos hε hM_pos
  obtain ⟨δ₁, hδ₁_p, hδ₁⟩ := exists_uniform_slope_bound_rect hkν_c
    (fun ξ hξ η hη ↦ backsteppingKernel_hasDerivWithinAt_dnu hBν hβ hβnu hderiv hξ hη) hν hε'
  obtain ⟨δ₂, hδ₂_p, hδ₂⟩ := uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hl_c) ε' hε'
  filter_upwards [inter_mem_nhdsWithin (Icc (-Bν) Bν) (ball_mem_nhds ν (lt_min hδ₁_p hδ₂_p))]
  with η ⟨hη_m, hη_b⟩
  have hη_d : |η - ν| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hη_b
  have hη1 := hη_d.trans_le (min_le_left _ _); have hη2 := hη_d.trans_le (min_le_right _ _)
  have hkη := slice_left_continuousOn hk_c hη_m; have hkνs := slice_left_continuousOn hk_c hν
  have hlη := slice_left_continuousOn hl_c hη_m; have hlνs := slice_left_continuousOn hl_c hν
  have hkνν := slice_left_continuousOn hkν_c hν
  have hgν := slice_left_continuousOn (exactInvDnuCandidate_continuousOn hBν hβ hβnu hderiv) hν
  let sc ξ := k ξ η - k ξ ν - kν ξ ν * (η - ν); let u ξ := l ξ η - l ξ ν - (η - ν) * g ξ ν
  let E ξ := sc ξ + (∫ y in (0 : ℝ)..ξ, sc (ξ - y) * l y η) +
    ∫ y in (0 : ℝ)..ξ, (kν (ξ - y) ν * (η - ν)) * (l y η - l y ν)
  have hsc : ContinuousOn sc (Icc (0 : ℝ) 1) := (hkη.sub hkνs).sub (hkνν.mul continuousOn_const)
  have hu_c : ContinuousOn u (Icc (0 : ℝ) 1) := (hlη.sub hlνs).sub (continuousOn_const.mul hgν)
  have hsol : ∀ ξ ∈ Icc (0 : ℝ) 1, u ξ = E ξ + ∫ y in (0 : ℝ)..ξ, k (ξ - y) ν * u y := by
    intro ξ hξ; let ic {a b} ha hb := intervalIntegrable_conv (a := a) (b := b) ha hb hξ
    have h1 := ic hkη hlη; have h2 := ic hkνs hlνs; have h3 := (ic hkνν hlνs).const_mul (η - ν)
    have h5 := ic hsc hlη; have h6 := ic (hkνν.mul_const (η - ν))
      ((hlη.sub hlνs).congr (g := fun r ↦ l r η - l r ν) fun _ _ ↦ rfl)
    have hsum := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := ξ) fun y _ ↦
      show k (ξ - y) η * l y η - k (ξ - y) ν * l y ν - (η - ν) * (kν (ξ - y) ν * l y ν) -
        (η - ν) * (k (ξ - y) ν * g y ν) = sc (ξ - y) * l y η +
        (kν (ξ - y) ν * (η - ν)) * (l y η - l y ν) + k (ξ - y) ν * u y by dsimp [sc, u]; ring
    rw [intervalIntegral.integral_sub ((h1.sub h2).sub h3) ((ic hkνs hgν).const_mul (η - ν)),
      intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (h5.add h6) (ic hkνs hu_c),
      intervalIntegral.integral_add h5 h6] at hsum
    dsimp only [u, E, k, l, kν, g] at *; rw [exactInverseKernel_eq hβ hξ hη_m,
      exactInverseKernel_eq hβ hξ hν, exactInvDnuCandidate_eq hBν hβ hβnu hderiv hξ hν,
      mul_add, mul_add]; dsimp only [sc] at hsum ⊢; linarith [hsum]
  have hu_bd := abs_le_exp_of_volterra_eq hkνs (((hsc.add (continuousOn_conv_Icc hsc hlη)).add
    (continuousOn_conv_Icc (hkνν.mul continuousOn_const) (hlη.sub hlνs))).congr (g := E)
    fun _ _ ↦ rfl) hu_c hsol (fun _ hξ ↦ Real.norm_eq_abs _ ▸ hBk (_, ν) ⟨hξ, hν⟩)
    hx (C := ε' * (1 + Ml + Mkν) * |η - ν|) fun s hs ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩; let hsc_bd := hδ₁ η hη_m hη1
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hsc_bd s
        hs01) (abs_conv_le_one hsc_bd (fun y hy ↦ Real.norm_eq_abs _ ▸ hMl (y, η) ⟨hy, hη_m⟩)
        hs01))) (abs_conv_le_one (a := fun r ↦ kν r ν * (η - ν)) (b := fun y ↦ l y η - l y ν)
        (fun r hr ↦ (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸
          hMkν (r, ν) ⟨hr, hν⟩) (abs_nonneg _))) (fun y hy ↦ Real.dist_eq _ _ ▸ (hδ₂ (y, η)
          ⟨hy, hη_m⟩ (y, ν) ⟨hy, hν⟩ (by simpa [Prod.dist_eq, Real.dist_eq] using hη2)).le)
        hs01))).trans_eq (by ring)
  rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs]
  have hM : ε' * ((1 + Ml + Mkν) * Real.exp Bk) ≤ ε := (mul_le_mul_of_nonneg_left
    (show _ ≤ M by dsimp [M]; linarith) hε'.le).trans_eq (div_mul_cancel₀ _ hM_pos.ne')
  exact (hu_bd.trans ((mul_le_mul_of_nonneg_left (exp_mul_le_exp hBk0 hx)
    (by positivity)).trans_eq (by ring))).trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _))

/-- Parameter differentiability of `inverseKernel (backsteppingKernel β)` on `[-Bν, Bν]`. -/
lemma exactInverseKernel_hasDerivWithinAt_dnu {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun η ↦ inverseKernel (backsteppingKernel β) x η)
      (dnu Bν (inverseKernel (backsteppingKernel β)) x ν) (Icc (-Bν) Bν) ν := by
  have hd := exactInverseKernel_hasDerivWithinAt_dnuCandidate hBν hβ hβnu hderiv hx hν
  simpa only [dnu_apply, hd.derivWithin (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν)] using hd

/-- Parameter derivative Volterra formula for `dnu Bν l` on `[0, 1] × [-Bν, Bν]`. -/
lemma exactInverseKernel_dnu_formula {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    dnu Bν (inverseKernel (backsteppingKernel β)) x ν = dnu Bν (backsteppingKernel β) x ν +
      ∫ y in (0 : ℝ)..x, (dnu Bν (backsteppingKernel β) (x - y) ν *
        inverseKernel (backsteppingKernel β) y ν + backsteppingKernel β (x - y) ν *
        dnu Bν (inverseKernel (backsteppingKernel β)) y ν) := by
  have hc := fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) ↦ ((dnu_apply Bν (inverseKernel _) ξ ν).trans
    ((exactInverseKernel_hasDerivWithinAt_dnuCandidate hBν hβ hβnu hderiv hξ hν).derivWithin
      (uniqueDiffOn_Icc (neg_lt_self hBν) ν hν))).symm
  have hkν := slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv) hν
  rw [intervalIntegral.integral_add (intervalIntegrable_conv hkν
      (exactInverseKernel_isVolterraSolution hβ hν).1 hx) (intervalIntegrable_conv
      (slice_left_continuousOn (backsteppingKernel_continuousOn hβ) hν) ((slice_left_continuousOn
        (exactInvDnuCandidate_continuousOn hBν hβ hβnu hderiv) hν).congr
          (fun _ hξ ↦ (hc _ hξ).symm)) hx),
    ← add_assoc, ← hc x hx, exactInvDnuCandidate_eq hBν hβ hβnu hderiv hx hν]
  congr 1; exact integral_congr fun _ hy ↦
    congrArg _ (hc _ (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx hy))

/-- Joint continuity of `dnu Bν l` on `[0, 1] × [-Bν, Bν]`. -/
lemma exactInverseKernel_dnu_continuousOn {Bν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν) :
    ContinuousOn (Function.uncurry (dnu Bν (inverseKernel (backsteppingKernel β))))
      (domainRect Bν) :=
  (exactInvDnuCandidate_continuousOn hBν hβ hβnu hderiv).congr fun p hp ↦
    (exactInverseKernel_hasDerivWithinAt_dnuCandidate hBν hβ hβnu hderiv hp.1 hp.2).derivWithin
      (uniqueDiffOn_Icc (neg_lt_self hBν) p.2 hp.2)

/-- General upper bounds for `l` and `dnu Bν l` given any bound on `|dnu Bν k|`. -/
lemma lemma_l_bound_of_bounds {Bν Bβ kBarν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    (hBβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |β x ν| ≤ Bβ)
    (hkBarν : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |dnu Bν (backsteppingKernel β) x ν| ≤ kBarν)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    let kBar : ℝ := Bβ * Real.exp Bβ; let lBar : ℝ := kBar * Real.exp kBar
    let lBarν : ℝ := kBarν * (1 + lBar) * Real.exp kBar
    |inverseKernel (backsteppingKernel β) x ν| ≤ lBar ∧
      |dnu Bν (inverseKernel (backsteppingKernel β)) x ν| ≤ lBarν := by
  let k := backsteppingKernel β; let l := inverseKernel k
  let kBar : ℝ := Bβ * Real.exp Bβ; let lBar : ℝ := kBar * Real.exp kBar
  have hBβ0 : 0 ≤ Bβ := (abs_nonneg (β 0 ν)).trans (hBβ 0 ⟨le_rfl, zero_le_one⟩ ν hν)
  have hkBar0 : 0 ≤ kBar := mul_nonneg hBβ0 (Real.exp_pos _).le
  have hkBarν0 : 0 ≤ kBarν := (abs_nonneg _).trans (hkBarν 0 ⟨le_rfl, zero_le_one⟩ ν hν)
  have hk_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |k ξ ν| ≤ kBar := fun _ hξ ↦ (backsteppingKernel_abs_le
    hβ hBβ hξ hν).trans (mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ0 hξ) hBβ0)
  have hk_s := slice_left_continuousOn (backsteppingKernel_continuousOn hβ) hν
  have hl_s := (exactInverseKernel_isVolterraSolution hβ hν).1
  have hl_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |l ξ ν| ≤ lBar := fun _ hξ ↦ (abs_le_exp_of_volterra_eq hk_s
    hk_s hl_s (fun _ hr ↦ exactInverseKernel_eq hβ hr hν) hk_bd hξ fun s hs ↦ hk_bd s
    ⟨hs.1, hs.2.trans hξ.2⟩).trans (mul_le_mul_of_nonneg_left (exp_mul_le_exp hkBar0 hξ) hkBar0)
  have hkν := slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv) hν
  have hlν := slice_left_continuousOn (exactInverseKernel_dnu_continuousOn hBν hβ hβnu hderiv) hν
  refine ⟨hl_bd x hx, (abs_le_exp_of_volterra_eq hk_s ((hkν.add (continuousOn_conv_Icc hkν
    hl_s)).congr fun _ _ ↦ rfl) hlν (fun ξ hξ ↦ by dsimp only [Pi.add_apply]; rw
      [exactInverseKernel_dnu_formula hBν hβ hβnu hderiv hξ hν, intervalIntegral.integral_add
        (intervalIntegrable_conv hkν hl_s hξ) (intervalIntegrable_conv hk_s hlν hξ),
      ← add_assoc]) hk_bd hx fun s hs ↦ (abs_add_le _ _).trans ((add_le_add (hkBarν s ⟨hs.1,
    hs.2.trans hx.2⟩ ν hν) (abs_conv_le_one (fun r hr ↦ hkBarν r hr ν hν) hl_bd
      ⟨hs.1, hs.2.trans hx.2⟩)).trans_eq (by ring))).trans (mul_le_mul_of_nonneg_left
    (exp_mul_le_exp hkBar0 hx) (mul_nonneg hkBarν0 (by positivity)))⟩

/-- Uniform upper bounds on `l(x, ν)` and `∂_ν l(x, ν)` over `[0, 1] × [-Bν, Bν]`. -/
lemma lemma_l_bound {Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν) {β : ℝ → ℝ → ℝ}
    (hbd : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β) {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-Bν) Bν) :
    let kBar : ℝ := Bβ * Real.exp Bβ; let lBar : ℝ := kBar * Real.exp kBar
    let α : ℝ := max (max Bβ Bβν) (max Bβx Bβxν); let kBarν : ℝ := α * Real.exp α * (1 + α)
    let lBarν : ℝ := kBarν * (1 + lBar) * Real.exp kBar
    |inverseKernel (backsteppingKernel β) x ν| ≤ lBar ∧
      |dnu Bν (inverseKernel (backsteppingKernel β)) x ν| ≤ lBarν := by
  have ⟨⟨hβ, _, hβnu, _, _, hderiv_ν, _⟩, hbnds⟩ := hbd
  have hBβ := fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) η (hη : η ∈ Icc (-Bν) Bν) ↦ (hbnds ξ hξ η hη).1
  have hαν0 : 0 ≤ max Bβ Bβν :=
    (abs_nonneg (β 0 ν)).trans ((hBβ 0 ⟨le_rfl, zero_le_one⟩ ν hν).trans (le_max_left _ _))
  have hle1 : max Bβ Bβν ≤ max (max Bβ Bβν) (max Bβx Bβxν) := le_max_left _ _
  refine lemma_l_bound_of_bounds hBν hβ hβnu hderiv_ν hBβ (fun ξ hξ η hη ↦
    (backsteppingKernel_dnu_abs_le hBν hβ hβnu hderiv_ν hBβ (fun r hr s hs ↦
      (hbnds r hr s hs).2.1) hξ hη).trans (mul_le_mul (mul_le_mul hle1 (Real.exp_le_exp.2
        ((mul_le_of_le_one_right hαν0 hξ.2).trans hle1)) (Real.exp_pos _).le (hαν0.trans hle1))
      (add_le_add le_rfl ((mul_le_of_le_one_right hαν0 hξ.2).trans hle1))
      (by linarith [mul_nonneg hαν0 hξ.1])
      (mul_nonneg (hαν0.trans hle1) (Real.exp_pos _).le))) hx hν

/-- Spatial differentiability of `inverseKernel (backsteppingKernel β)` on `[0, 1]`. -/
lemma exactInverseKernel_hasDerivWithinAt_dx {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun ξ ↦ inverseKernel (backsteppingKernel β) ξ ν)
      (dx (backsteppingKernel β) x ν +
        backsteppingKernel β 0 ν * inverseKernel (backsteppingKernel β) x ν +
        ∫ y in (0 : ℝ)..x,
          dx (backsteppingKernel β) (x - y) ν * inverseKernel (backsteppingKernel β) y ν)
      (Icc (0 : ℝ) 1) x := by
  have hkd := fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) ↦ backsteppingKernel_dx_hd hβ hdx hderiv hξ hν
  have hd := (hkd x hx).add (hasDerivWithinAt_conv_left_Icc (slice_left_continuousOn
      (backsteppingKernel_continuousOn hβ) hν) (slice_left_continuousOn
      (backsteppingKernel_dx_continuousOn hβ hdx hderiv) hν) hkd
    (exactInverseKernel_isVolterraSolution hβ hν).1 hx)
  rw [← add_assoc] at hd; exact hd.congr (fun ξ hξ ↦ exactInverseKernel_eq hβ hξ hν)
    (exactInverseKernel_eq hβ hx hν)

/-- Spatial derivative Volterra formula for `dx l` on `[0, 1] × [-Bν, Bν]`. -/
lemma exactInverseKernel_dx_formula {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    dx (inverseKernel (backsteppingKernel β)) x ν = dx (backsteppingKernel β) x ν +
      backsteppingKernel β 0 ν * inverseKernel (backsteppingKernel β) x ν + ∫ y in (0 : ℝ)..x,
        dx (backsteppingKernel β) (x - y) ν * inverseKernel (backsteppingKernel β) y ν :=
  (exactInverseKernel_hasDerivWithinAt_dx hβ hdx hderiv hx hν).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Joint continuity of `dx (inverseKernel (backsteppingKernel β))` on `[0, 1] × [-Bν, Bν]`. -/
lemma exactInverseKernel_dx_continuousOn {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x) :
    ContinuousOn (Function.uncurry (dx (inverseKernel (backsteppingKernel β))))
      (domainRect Bν) :=
  (((backsteppingKernel_dx_continuousOn hβ hdx hderiv).add (((backsteppingKernel_continuousOn
    hβ).comp (continuousOn_const.prodMk continuousOn_snd) fun _ (hp : _ ∈ domainRect Bν) ↦
      ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩).mul (exactInverseKernel_continuousOn hβ))).add
    (continuousOn_conv_param_rect (backsteppingKernel_dx_continuousOn hβ hdx hderiv)
      (exactInverseKernel_continuousOn hβ))).congr
    fun _ hp ↦ exactInverseKernel_dx_formula hβ hdx hderiv hp.1 hp.2

/-- General spatial derivative bound for `dx l` on `[0, 1] × [-Bν, Bν]`. -/
lemma exactInverseKernel_dx_abs_le {Bν kBar kBarX lBar : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν)
    (hk_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |backsteppingKernel β ξ ν| ≤ kBar)
    (hkx_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |dx (backsteppingKernel β) ξ ν| ≤ kBarX)
    (hl_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |inverseKernel (backsteppingKernel β) ξ ν| ≤ lBar) :
    |dx (inverseKernel (backsteppingKernel β)) x ν| ≤ kBarX + kBar * lBar + kBarX * lBar := by
  rw [exactInverseKernel_dx_formula hβ hdx hderiv hx hν]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hkx_bd x hx)
    ((abs_mul _ _).trans_le (mul_le_mul (hk_bd 0 ⟨le_rfl, zero_le_one⟩) (hl_bd x hx)
      (abs_nonneg _) ((abs_nonneg _).trans (hk_bd 0 ⟨le_rfl, zero_le_one⟩))))))
    (abs_conv_le_one hkx_bd hl_bd hx))

/-- Spatial derivative bound for `dx l` from `HasRectC11Bounds`. -/
lemma exactInverseKernel_dx_abs_le_bounds {Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν)
    {β : ℝ → ℝ → ℝ} (hbd : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β) {x ν : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-Bν) Bν) :
    let kBar : ℝ := Bβ * Real.exp Bβ; let kBarX : ℝ := Bβx * (1 + kBar) + Bβ * kBar
    let lBar : ℝ := kBar * Real.exp kBar
    |dx (inverseKernel (backsteppingKernel β)) x ν| ≤ kBarX + kBar * lBar + kBarX * lBar := by
  dsimp only; have ⟨⟨hβ, hdx, _, _, hderiv_x, _, _⟩, hbnds⟩ := hbd
  have hBβ := fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) η (hη : η ∈ Icc (-Bν) Bν) ↦ (hbnds ξ hξ η hη).1
  have hBβ0 : 0 ≤ Bβ := (abs_nonneg _).trans (hBβ 0 ⟨le_rfl, zero_le_one⟩ ν hν)
  have hBβx0 : 0 ≤ Bβx := (abs_nonneg _).trans (hbnds 0 ⟨le_rfl, zero_le_one⟩ ν hν).2.2.1
  refine exactInverseKernel_dx_abs_le hβ hdx hderiv_x hx hν (fun _ hξ ↦
    (backsteppingKernel_abs_le hβ hBβ hξ hν).trans (mul_le_mul_of_nonneg_left
      (exp_mul_le_exp hBβ0 hξ) hBβ0)) (fun _ hξ ↦ ((backsteppingKernel_dx_abs_le hβ hdx
    hderiv_x hBβ (fun r hr s hs ↦ (hbnds r hr s hs).2.2.1) hξ hν).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ0 hξ) (mul_nonneg (add_nonneg hBβ0 hBβx0)
        hBβ0)))).trans_eq (by ring)) (fun _ hξ ↦ (lemma_l_bound hBν hbd hξ hν).1)
end ExactInverseKernel

/-! ### 2. Exact-Kernel Nonlocal Term `Ω` and Boundary Perturbation `Γ` -/

section ExactOmegaAndGamma
/-- Exact-kernel simplification of `omegaTarget` when `kHat = k`. -/
lemma omegaTarget_exact_eq (Bν : ℝ) (k l w : ℝ → ℝ → ℝ) (x t : ℝ) :
    omegaTarget Bν k k l w x t = ∫ y in (0 : ℝ)..x,
      dnu Bν k (x - y) (w 0 t) * (w y t + ∫ s in (0 : ℝ)..y, l (y - s) (w 0 t) * w s t) := by
  rw [omegaTarget_apply]; exact integral_congr fun _ _ ↦ by
    simp [delta2Err_apply, kernelErr_def, dnu_apply]

/-- At `x = 0`, `omegaTarget Bν k k l w 0 t = 0`. -/
lemma omegaTarget_exact_zero (Bν : ℝ) (k l w : ℝ → ℝ → ℝ) (t : ℝ) :
    omegaTarget Bν k k l w 0 t = 0 := by rw [omegaTarget_exact_eq, intervalIntegral.integral_same]

/-- Uniform bound for the exact-kernel nonlocal term `Ω`. -/
lemma omegaTarget_exact_abs_le {Bν kBarν lBar : ℝ} {β w : ℝ → ℝ → ℝ}
    (hBν : 0 < Bν) (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hw0 : w 0 t ∈ Icc (-Bν) Bν)
    (hw : ContinuousOn (fun y ↦ w y t) (Icc (0 : ℝ) 1))
    (hkν_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |dnu Bν (backsteppingKernel β) ξ (w 0 t)| ≤ kBarν)
    (hl_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |inverseKernel (backsteppingKernel β) ξ (w 0 t)| ≤ lBar) :
    |omegaTarget Bν (backsteppingKernel β) (backsteppingKernel β)
        (inverseKernel (backsteppingKernel β)) w x t| ≤
      kBarν * (1 + lBar) * ∫ y in (0 : ℝ)..1, |w y t| :=
  (omegaTarget_exact_eq Bν _ _ w x t).symm ▸ abs_conv_add_conv_le
    (slice_left_continuousOn (backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv) hw0)
    (slice_left_continuousOn (exactInverseKernel_continuousOn hβ) hw0) hw hkν_bd hl_bd hx

/-- Spatial differentiability of `omegaTarget Bν k k l w` on `[0, 1]`. -/
lemma omegaTarget_exact_hasDerivWithinAt_dx {Bν : ℝ} (hBν : 0 < Bν) {β w : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hw0 : w 0 t ∈ Icc (-Bν) Bν) (hw : ContinuousOn (fun y ↦ w y t) (Icc (0 : ℝ) 1)) :
    HasDerivWithinAt (fun ξ ↦ omegaTarget Bν (backsteppingKernel β) (backsteppingKernel β)
        (inverseKernel (backsteppingKernel β)) w ξ t)
      (dnu Bν (backsteppingKernel β) 0 (w 0 t) * (w x t + ∫ s in (0 : ℝ)..x,
          inverseKernel (backsteppingKernel β) (x - s) (w 0 t) * w s t) + ∫ y in (0 : ℝ)..x,
        dxnu Bν (backsteppingKernel β) (x - y) (w 0 t) * (w y t + ∫ s in (0 : ℝ)..y,
          inverseKernel (backsteppingKernel β) (y - s) (w 0 t) * w s t)) (Icc (0 : ℝ) 1) x :=
  (hasDerivWithinAt_conv_left_Icc (slice_left_continuousOn (backsteppingKernel_dnu_continuousOn
      hBν hreg.1 hreg.2.2.1 hreg.2.2.2.2.2.1) hw0) (slice_left_continuousOn
      (backsteppingKernel_dxnu_continuousOn hBν hreg) hw0) (fun _ hξ ↦
      backsteppingKernel_dnu_hasDerivWithinAt_dx hBν hreg hξ hw0) (hw.add (continuousOn_conv_Icc
      (slice_left_continuousOn (exactInverseKernel_continuousOn hreg.1) hw0) hw)) hx).congr
    (fun ξ _ ↦ omegaTarget_exact_eq Bν _ _ w ξ t) (omegaTarget_exact_eq Bν _ _ w x t)

/-- Explicit formula for `dx (omegaTarget Bν k k l w)` on `[0, 1]`. -/
lemma dx_omegaTarget_exact_formula {Bν : ℝ} (hBν : 0 < Bν) {β w : ℝ → ℝ → ℝ}
    (hreg : HasRectC11Regularity Bν β) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hw0 : w 0 t ∈ Icc (-Bν) Bν) (hw : ContinuousOn (fun y ↦ w y t) (Icc (0 : ℝ) 1)) :
    dx (omegaTarget Bν (backsteppingKernel β) (backsteppingKernel β)
        (inverseKernel (backsteppingKernel β)) w) x t =
      dnu Bν (backsteppingKernel β) 0 (w 0 t) * (w x t + ∫ s in (0 : ℝ)..x,
          inverseKernel (backsteppingKernel β) (x - s) (w 0 t) * w s t) + ∫ y in (0 : ℝ)..x,
        dxnu Bν (backsteppingKernel β) (x - y) (w 0 t) * (w y t + ∫ s in (0 : ℝ)..y,
          inverseKernel (backsteppingKernel β) (y - s) (w 0 t) * w s t) :=
  (omegaTarget_exact_hasDerivWithinAt_dx hBν hreg hx hw0 hw).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Spatial derivative bound for `dx Ω`. -/
lemma dx_omegaTarget_exact_abs_le {Bν kBarν kBarxν lBar : ℝ} {β w : ℝ → ℝ → ℝ}
    (hBν : 0 < Bν) (hreg : HasRectC11Regularity Bν β) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hw0 : w 0 t ∈ Icc (-Bν) Bν) (hw : ContinuousOn (fun y ↦ w y t) (Icc (0 : ℝ) 1))
    (hkν_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |dnu Bν (backsteppingKernel β) ξ (w 0 t)| ≤ kBarν)
    (hkxν_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |dxnu Bν (backsteppingKernel β) ξ (w 0 t)| ≤ kBarxν)
    (hl_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |inverseKernel (backsteppingKernel β) ξ (w 0 t)| ≤ lBar) :
    |dx (omegaTarget Bν (backsteppingKernel β) (backsteppingKernel β)
        (inverseKernel (backsteppingKernel β)) w) x t| ≤
      (kBarν * lBar + kBarxν * (1 + lBar)) * (∫ y in (0 : ℝ)..1, |w y t|) + kBarν * |w x t| := by
  have hl_s := slice_left_continuousOn (exactInverseKernel_continuousOn hreg.1) hw0
  rw [dx_omegaTarget_exact_formula hBν hreg hx hw0 hw]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul
    (hkν_bd 0 ⟨le_rfl, zero_le_one⟩) (abs_add_conv_le hl_s hw hl_bd hx) (abs_nonneg _)
    ((abs_nonneg _).trans (hkν_bd 0 ⟨le_rfl, zero_le_one⟩)))) (abs_conv_add_conv_le
    (slice_left_continuousOn (backsteppingKernel_dxnu_continuousOn hBν hreg) hw0) hl_s hw
    hkxν_bd hl_bd hx))).trans_eq (by ring)

/-- Boundary perturbation bound for `Γ(t)`. -/
lemma gammaBoundary_abs_le {ε lBar : ℝ} {k kHat l w : ℝ → ℝ → ℝ} {t : ℝ}
    (hk_err : ContinuousOn (fun ξ ↦ kernelErr k kHat ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hl : ContinuousOn (fun ξ ↦ l ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hw : ContinuousOn (fun y ↦ w y t) (Icc (0 : ℝ) 1))
    (hε : ∀ ξ ∈ Icc (0 : ℝ) 1, |kernelErr k kHat ξ (w 0 t)| ≤ ε)
    (hl_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |l ξ (w 0 t)| ≤ lBar) :
    |gammaBoundary k kHat l w t| ≤ ε * (1 + lBar) * ∫ y in (0 : ℝ)..1, |w y t| := by
  rw [gammaBoundary_apply, abs_neg]
  exact abs_conv_add_conv_le hk_err hl hw hε hl_bd ⟨zero_le_one, le_rfl⟩
end ExactOmegaAndGamma

/-! ### 3. Gain-Only Target PIDE, Boundary `Γ_t`, and Spatial Derivative PIDE -/

section GainOnlyTargetPIDE
private noncomputable def plantDt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t
private lemma plant_partials {n : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry f)
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    (ContDiffOn ℝ (n : WithTop ℕ∞) (Function.uncurry (dx f)) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun ξ ↦ f ξ t) (dx f x t) (Icc (0 : ℝ) 1) x) ∧
    (ContinuousOn (Function.uncurry (plantDt f)) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ f x τ) (plantDt f x t) (Ici (0 : ℝ)) t) := by
  let S := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)
  have hcd := (contDiffOn_succ_iff_fderivWithin
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Ici 0))).mp hf
  have hdx x (hx : x ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Ici (0 : ℝ)) := (hcd.1 (x, t)
    ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq x ((hasDerivWithinAt_id x
      _).prodMk (hasDerivWithinAt_const _ _ _)) (fun _ h ↦ ⟨h, ht⟩) rfl
  have hdt x (hx : x ∈ Icc (0 : ℝ) 1) t (ht : t ∈ Ici (0 : ℝ)) := (hcd.1 (x, t)
    ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq t ((hasDerivWithinAt_const
      _ _ _).prodMk (hasDerivWithinAt_id t _)) (fun _ h ↦ ⟨hx, h⟩) rfl
  have ex x hx t ht : dx f x t = fderivWithin ℝ (Function.uncurry f) S (x, t) (1, 0) :=
    (hdx x hx t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have et x hx t ht : plantDt f x t = fderivWithin ℝ (Function.uncurry f) S (x, t) (0, 1) :=
    (hdt x hx t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  exact ⟨⟨(hcd.2.2.clm_apply contDiffOn_const).congr fun p hp ↦ ex p.1 hp.1 p.2 hp.2,
      fun x hx t ht ↦ (ex x hx t ht).symm ▸ hdx x hx t ht⟩,
    ⟨(hcd.2.2.continuousOn.clm_apply continuousOn_const).congr fun p hp ↦ et p.1 hp.1 p.2 hp.2,
      fun x hx t ht ↦ (et x hx t ht).symm ▸ hdt x hx t ht⟩⟩
private lemma plant_u_slice_t {β kHat u : ℝ → ℝ → ℝ} (hsol : IsClosedLoopPlantSolution β kHat u)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : ContinuousOn (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) :=
  continuousOn_slice_ici hsol.1.continuousOn ht
private lemma plant_u0_continuousOn {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) : ContinuousOn (fun τ ↦ u 0 τ) (Ici (0 : ℝ)) :=
  hsol.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩

/-- Boundary identity at `x = 0`: `w 0 t = u 0 t`. -/
lemma backsteppingTransform_exact_zero (k u : ℝ → ℝ → ℝ) (t : ℝ) :
    backsteppingTransform k u 0 t = u 0 t := by simp [backsteppingTransform_apply]

/-- Perturbed target boundary condition `w 1 t = Γ(t)` for the exact backstepping transform. -/
lemma backsteppingTransform_exact_one {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hu0 : u 0 t ∈ Icc (-Bν) Bν) :
    backsteppingTransform (backsteppingKernel β) u 1 t =
      gammaBoundary (backsteppingKernel β) kHat (inverseKernel (backsteppingKernel β))
        (backsteppingTransform (backsteppingKernel β) u) t := by
  have hu := plant_u_slice_t hsol ht
  rw [backsteppingTransform_apply, hsol.2.2 t ht, feedbackControl_apply, gammaBoundary_apply,
    ← intervalIntegral.integral_sub (intervalIntegrable_conv (slice_left_continuousOn hkHat hu0)
      hu ⟨zero_le_one, le_rfl⟩) (intervalIntegrable_conv (slice_left_continuousOn
        (backsteppingKernel_continuousOn hβ) hu0) hu ⟨zero_le_one, le_rfl⟩),
    ← intervalIntegral.integral_neg]
  refine integral_congr fun y hy ↦ ?_
  have hinv := exactInverseKernel_transform_inv hβ hu hu0
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy)
  rw [backsteppingTransform_exact_zero] at hinv ⊢; rw [← hinv, kernelErr_apply]; ring

/-- Joint continuity of `w = backsteppingTransform (backsteppingKernel β) u` on box. -/
lemma backsteppingTransform_exact_continuousOn_box {t₁ t₂ Bν : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₁ : 0 ≤ t₁)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u)
    (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry (backsteppingTransform (backsteppingKernel β) u))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
  let hu_box := hsol.1.continuousOn.mono (box_subset_ici ht₁ (t₂ := t₂))
  (hu_box.sub (continuousOn_conv_box ht₁₂ hu0 ((plant_u0_continuousOn hsol).mono (icc_sub_ici ht₁
    (t₂ := t₂))) (backsteppingKernel_continuousOn hβ) hu_box)).congr fun _ _ ↦ rfl
private lemma plant_w0_c {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) {β kHat u : ℝ → ℝ → ℝ}
    (hsol : IsClosedLoopPlantSolution β kHat u) :
    ContinuousOn (fun τ ↦ backsteppingTransform (backsteppingKernel β) u 0 τ) (Icc t₁ t₂) :=
  ((plant_u0_continuousOn hsol).mono (icc_sub_ici ht₁)).congr
    fun τ _ ↦ backsteppingTransform_exact_zero _ u τ

/-- Spatial differentiability of `w` via integration by parts. -/
lemma backsteppingTransform_exact_hasDerivWithinAt_dx {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) (hu0 : u 0 t ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun ξ ↦ backsteppingTransform (backsteppingKernel β) u ξ t)
      (dx u x t - backsteppingKernel β x (u 0 t) * u 0 t -
        ∫ y in (0 : ℝ)..x, backsteppingKernel β (x - y) (u 0 t) * dx u y t)
      (Icc (0 : ℝ) 1) x := by
  have hdx := (plant_partials (n := 1) hsol.1).1
  have hconv_d := hasDerivWithinAt_conv_left_Icc (plant_u_slice_t hsol ht)
    (continuousOn_slice_ici hdx.1.continuousOn ht) (fun ξ hξ ↦ hdx.2 ξ hξ t ht)
    (slice_left_continuousOn (backsteppingKernel_continuousOn hβ) hu0) hx
  rw [mul_comm (u 0 t), conv_swap_mul (fun r ↦ dx u r t)] at hconv_d
  have hd := (hdx.2 x hx t ht).sub (hconv_d.congr (fun ξ _ ↦ (conv_swap_mul (fun r ↦ u r t)
    (fun r ↦ backsteppingKernel β r (u 0 t)) ξ).symm) (conv_swap_mul _ _ x).symm)
  rw [sub_add_eq_sub_sub] at hd; exact hd.congr (fun _ _ ↦ rfl) rfl

/-- Integration-by-parts formula for `dx w`. -/
lemma backsteppingTransform_exact_dx_ibp {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) (hu0 : u 0 t ∈ Icc (-Bν) Bν) :
    dx (backsteppingTransform (backsteppingKernel β) u) x t =
      dx u x t - backsteppingKernel β x (u 0 t) * u 0 t -
        ∫ y in (0 : ℝ)..x, backsteppingKernel β (x - y) (u 0 t) * dx u y t :=
  (backsteppingTransform_exact_hasDerivWithinAt_dx hβ hsol hx ht hu0).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Boundary identity at `x = 0`: `dx w 0 t = derivWithin (u 0 ·) (Ici 0) t`. -/
lemma backsteppingTransform_exact_dx_zero {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hu0 : u 0 t ∈ Icc (-Bν) Bν) :
    dx (backsteppingTransform (backsteppingKernel β) u) 0 t =
      dx u 0 t - backsteppingKernel β 0 (u 0 t) * u 0 t ∧
    dx (backsteppingTransform (backsteppingKernel β) u) 0 t =
      derivWithin (fun τ ↦ u 0 τ) (Ici (0 : ℝ)) t := by
  have h1 := backsteppingTransform_exact_dx_ibp hβ hsol ⟨le_rfl, zero_le_one⟩ ht hu0
  have hk0 := backsteppingKernel_eq hβ ⟨le_rfl, zero_le_one⟩ hu0
  simp only [intervalIntegral.integral_same, sub_zero, add_zero] at h1 hk0
  exact ⟨h1, by rw [h1, hk0, hsol.2.1 0 ⟨le_rfl, zero_le_one⟩ t ht]; ring⟩

/-- Direct differentiation formula for `dx w` differentiating the kernel `k`. -/
lemma backsteppingTransform_exact_dx_diff_k {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) (hu0 : u 0 t ∈ Icc (-Bν) Bν) :
    dx (backsteppingTransform (backsteppingKernel β) u) x t =
      dx u x t - backsteppingKernel β 0 (u 0 t) * u x t -
        ∫ y in (0 : ℝ)..x, dx (backsteppingKernel β) (x - y) (u 0 t) * u y t := by
  have hd := ((plant_partials (n := 1) hsol.1).1.2 x hx t ht).sub (hasDerivWithinAt_conv_left_Icc
    (slice_left_continuousOn (backsteppingKernel_continuousOn hβ) hu0) (slice_left_continuousOn
      (backsteppingKernel_dx_continuousOn hβ hdx hderiv) hu0) (fun _ hξ ↦ backsteppingKernel_dx_hd
      hβ hdx hderiv hξ hu0) (plant_u_slice_t hsol ht) hx)
  rw [sub_add_eq_sub_sub] at hd; exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Joint continuity of `dx (backsteppingTransform (backsteppingKernel β) u)` on a box. -/
lemma backsteppingTransform_exact_dx_continuousOn_box {t₁ t₂ Bν : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (ht₁ : 0 ≤ t₁) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry (dx (backsteppingTransform (backsteppingKernel β) u)))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
  let hdx_box := (plant_partials (n := 1) hsol.1).1.1.continuousOn.mono
    (box_subset_ici ht₁ (t₂ := t₂))
  let hu0_c := (plant_u0_continuousOn hsol).mono (icc_sub_ici ht₁ (t₂ := t₂))
  ((hdx_box.sub ((continuousOn_rect_box (backsteppingKernel_continuousOn hβ) continuousOn_fst
    (fun _ hp ↦ hp.1) hu0_c hu0).mul (continuousOn_snd_box hu0_c))).sub
    (continuousOn_conv_box ht₁₂ hu0 hu0_c (backsteppingKernel_continuousOn hβ) hdx_box)).congr
    fun p hp ↦ backsteppingTransform_exact_dx_ibp hβ hsol hp.1 (ht₁.trans hp.2.1) (hu0 p.2 hp.2)

/-- Second spatial differentiability of `w = backsteppingTransform (backsteppingKernel β) u`. -/
lemma backsteppingTransform_exact_hasDerivWithinAt_dxx {Bν : ℝ} {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) (hu0 : u 0 t ∈ Icc (-Bν) Bν) :
    HasDerivWithinAt (fun ξ ↦ dx (backsteppingTransform (backsteppingKernel β) u) ξ t)
      (dx (dx u) x t - dx (backsteppingKernel β) x (u 0 t) * u 0 t -
        (backsteppingKernel β 0 (u 0 t) * dx u x t +
          ∫ y in (0 : ℝ)..x, dx (backsteppingKernel β) (x - y) (u 0 t) * dx u y t))
      (Icc (0 : ℝ) 1) x := by
  have hdx_u := (plant_partials (n := 1) hsol.1).1
  have hkd := fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) ↦ backsteppingKernel_dx_hd hβ hdx hderiv hξ hu0
  exact ((((plant_partials (n := 0) hdx_u.1).1.2 x hx t ht).sub ((hkd x hx).mul_const _)).sub
    (hasDerivWithinAt_conv_left_Icc (slice_left_continuousOn (backsteppingKernel_continuousOn hβ)
      hu0) (slice_left_continuousOn (backsteppingKernel_dx_continuousOn hβ hdx hderiv) hu0) hkd
      (continuousOn_slice_ici hdx_u.1.continuousOn ht) hx)).congr
    (fun _ hξ ↦ backsteppingTransform_exact_dx_ibp hβ hsol hξ ht hu0)
    (backsteppingTransform_exact_dx_ibp hβ hsol hx ht hu0)

/-- Joint continuity of `dx (dx w)` on `[0, 1] × [t₁, t₂]`. -/
lemma backsteppingTransform_exact_dxx_continuousOn_box {t₁ t₂ Bν : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (ht₁ : 0 ≤ t₁) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hdx : ContinuousOn (Function.uncurry (dx β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun ξ ↦ β ξ ν) (dx β x ν) (Icc (0 : ℝ) 1) x)
    (hsol : IsClosedLoopPlantSolution β kHat u) (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry (dx (dx (backsteppingTransform (backsteppingKernel β) u))))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
  have hdx_u := (plant_partials (n := 1) hsol.1).1
  have hdx_box := hdx_u.1.continuousOn.mono (box_subset_ici ht₁ (t₂ := t₂))
  have hu0_c := (plant_u0_continuousOn hsol).mono (icc_sub_ici ht₁ (t₂ := t₂))
  have hkx_c := backsteppingKernel_dx_continuousOn hβ hdx hderiv
  refine ((((plant_partials (n := 0) hdx_u.1).1.1.continuousOn.mono (box_subset_ici ht₁)).sub
    ((continuousOn_rect_box hkx_c continuousOn_fst (fun _ hp ↦ hp.1) hu0_c hu0).mul
      (continuousOn_snd_box hu0_c))).sub (((continuousOn_rect_box
    (backsteppingKernel_continuousOn hβ) continuousOn_const (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    hu0_c hu0).mul hdx_box).add (continuousOn_conv_box ht₁₂ hu0 hu0_c hkx_c hdx_box))).congr
    fun ⟨x, τ⟩ ⟨hx, hτ⟩ ↦ (backsteppingTransform_exact_hasDerivWithinAt_dxx hβ hdx hderiv hsol hx
      (ht₁.trans hτ.1) (hu0 τ hτ)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
private lemma exactInv_lift_continuousOn_box {t₁ t₂ Bν : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₁ : 0 ≤ t₁)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hsol : IsClosedLoopPlantSolution β kHat u) (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry fun y τ ↦ backsteppingTransform (backsteppingKernel β) u y τ +
      ∫ s in (0 : ℝ)..y, inverseKernel (backsteppingKernel β) (y - s)
        (backsteppingTransform (backsteppingKernel β) u 0 τ) *
        backsteppingTransform (backsteppingKernel β) u s τ) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
  let hw_box := backsteppingTransform_exact_continuousOn_box ht₁₂ ht₁ hβ hsol hu0
  (hw_box.add (continuousOn_conv_box ht₁₂ (fun τ hτ ↦ (backsteppingTransform_exact_zero _ u
    τ).symm ▸ hu0 τ hτ) (plant_w0_c ht₁ hsol) (exactInverseKernel_continuousOn hβ) hw_box)).congr
    fun _ _ ↦ rfl

/-- Joint continuity of `omegaTarget Bν k k l w` on `[0, 1] × [t₁, t₂]`. -/
lemma omegaTarget_exact_continuousOn_box {t₁ t₂ Bν : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₁ : 0 ≤ t₁)
    {β kHat u : ℝ → ℝ → ℝ} (hBν : 0 < Bν)
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    (hsol : IsClosedLoopPlantSolution β kHat u) (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry (omegaTarget Bν (backsteppingKernel β) (backsteppingKernel β)
        (inverseKernel (backsteppingKernel β)) (backsteppingTransform (backsteppingKernel β) u)))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
  (continuousOn_conv_box ht₁₂ (fun τ hτ ↦ (backsteppingTransform_exact_zero _ u τ).symm ▸
    hu0 τ hτ) (plant_w0_c ht₁ hsol) (backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv)
    (exactInv_lift_continuousOn_box ht₁₂ ht₁ hβ hsol hu0)).congr
    fun ⟨x, τ⟩ _ ↦ omegaTarget_exact_eq Bν _ _ _ x τ

/-- Joint continuity of `dx (omegaTarget Bν k k l w)` on `[0, 1] × [t₁, t₂]`. -/
lemma dx_omegaTarget_exact_continuousOn_box {t₁ t₂ Bν : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₁ : 0 ≤ t₁)
    {β kHat u : ℝ → ℝ → ℝ} (hBν : 0 < Bν) (hreg : HasRectC11Regularity Bν β)
    (hsol : IsClosedLoopPlantSolution β kHat u) (hu0 : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) :
    ContinuousOn (Function.uncurry (dx (omegaTarget Bν (backsteppingKernel β)
        (backsteppingKernel β) (inverseKernel (backsteppingKernel β))
        (backsteppingTransform (backsteppingKernel β) u)))) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
  let hw_box := backsteppingTransform_exact_continuousOn_box ht₁₂ ht₁ hreg.1 hsol hu0
  let hw0_m τ (hτ : τ ∈ Icc t₁ t₂) := (backsteppingTransform_exact_zero _ u τ).symm ▸ hu0 τ hτ
  let hF_box := exactInv_lift_continuousOn_box ht₁₂ ht₁ hreg.1 hsol hu0
  let hkν0 := continuousOn_rect_box (backsteppingKernel_dnu_continuousOn hBν hreg.1 hreg.2.2.1
    hreg.2.2.2.2.2.1) continuousOn_const (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    (plant_w0_c ht₁ hsol) hw0_m
  ((hkν0.mul hF_box).add (continuousOn_conv_box ht₁₂ hw0_m (plant_w0_c ht₁ hsol)
    (backsteppingKernel_dxnu_continuousOn hBν hreg) hF_box)).congr fun ⟨_, τ⟩ ⟨hx, hτ⟩ ↦
    dx_omegaTarget_exact_formula hBν hreg hx (hw0_m τ hτ) (continuousOn_slice_box hw_box hτ)

/-- Gain-only target PIDE `w_t(x, t) = w_x(x, t) - w_x(0, t) * Ω(x, t)`. -/
lemma backsteppingTransform_exact_hasDerivWithinAt_dt {Bν : ℝ} (hBν : 0 < Bν)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    HasDerivWithinAt (fun τ ↦ backsteppingTransform (backsteppingKernel β) u x τ)
      (dx (backsteppingTransform (backsteppingKernel β) u) x t -
        dx (backsteppingTransform (backsteppingKernel β) u) 0 t *
          omegaTarget Bν (backsteppingKernel β) (backsteppingKernel β)
            (inverseKernel (backsteppingKernel β))
            (backsteppingTransform (backsteppingKernel β) u) x t) (Ici (0 : ℝ)) t := by
  let k := backsteppingKernel β; let l := inverseKernel k; let w := backsteppingTransform k u
  obtain ⟨t₁, t₂, ht₁, _, ht_m, hnhds, hu0_box⟩ :=
    exists_Icc_mem_nhdsWithin_Ici (plant_u0_continuousOn hsol) ht hu0
  have hdt := (plant_partials (n := 1) hsol.1).2; have hk_c := backsteppingKernel_continuousOn hβ
  have hd_w := (((hdt.2 x hx t ht).mono (icc_sub_ici ht₁ (t₂ := t₂))).sub
    (hasDerivWithinAt_conv_param_t hx hk_c (backsteppingKernel_dnu_continuousOn hBν hβ hβnu
      hderiv) (fun ξ hξ η hη ↦ backsteppingKernel_hasDerivWithinAt_dnu hBν hβ hβnu hderiv hξ hη)
      (fun τ hτ ↦ Ioo_subset_Icc_self (hu0_box τ hτ)) (hdt.1.comp (continuous_const.prodMk
        continuous_id).continuousOn fun _ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, ht₁.trans hτ.1⟩)
      (fun τ hτ ↦ (hdt.2 0 ⟨le_rfl, zero_le_one⟩ τ (ht₁.trans hτ.1)).mono (icc_sub_ici ht₁))
      (hsol.1.continuousOn.mono (box_subset_ici ht₁)) (hdt.1.mono (box_subset_ici ht₁))
      (fun y hy τ hτ ↦ (hdt.2 y hy τ (ht₁.trans hτ.1)).mono (icc_sub_ici ht₁))
      ht_m)).mono_of_mem_nhdsWithin hnhds
  have hu0_m := Ioo_subset_Icc_self hu0; have hk_s := slice_left_continuousOn hk_c hu0_m
  have ht1 : plantDt u 0 t * (∫ y in (0 : ℝ)..x, dnu Bν k (x - y) (u 0 t) * u y t) =
      dx w 0 t * omegaTarget Bν k k l w x t := by
    dsimp only [plantDt]; rw [← (backsteppingTransform_exact_dx_zero hβ hsol ht hu0_m).2,
      omegaTarget_exact_eq]
    exact congrArg (dx w 0 t * ·) (integral_congr fun y hy ↦ by
      have hinv := exactInverseKernel_transform_inv hβ (plant_u_slice_t hsol ht) hu0_m
        (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx hy)
      dsimp [w, l, k] at hinv ⊢; rw [backsteppingTransform_exact_zero] at hinv ⊢; rw [← hinv])
  have hsplit : (∫ y in (0 : ℝ)..x, k (x - y) (u 0 t) * plantDt u y t) =
      (∫ y in (0 : ℝ)..x, k (x - y) (u 0 t) * dx u y t) +
        u 0 t * (k x (u 0 t) + β x (u 0 t)) := by
    have h1 : (∫ y in (0 : ℝ)..x, k (x - y) (u 0 t) * (β y (u 0 t) * u 0 t)) = _ :=
      (integral_congr fun _ _ ↦ (mul_assoc _ _ _).symm.trans (mul_comm _ _)).trans
        ((intervalIntegral.integral_const_mul _ _).trans
          (congrArg (u 0 t * ·) (conv_swap_mul (β · (u 0 t)) (k · (u 0 t)) x).symm))
    dsimp only [plantDt]; rw [integral_congr fun y hy ↦ by rw [hsol.2.1 y
        (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx hy) t ht, mul_add],
      intervalIntegral.integral_add (intervalIntegrable_conv hk_s (continuousOn_slice_ici
        (plant_partials (n := 1) hsol.1).1.1.continuousOn ht) hx) (intervalIntegrable_conv hk_s
        ((slice_left_continuousOn hβ hu0_m).mul_const (u 0 t)) hx), h1]
    dsimp only [k]; linear_combination -(u 0 t) * backsteppingKernel_eq hβ hx hu0_m
  refine (hd_w.congr_deriv ?_).congr (fun _ _ ↦ rfl) rfl
  have hwx := backsteppingTransform_exact_dx_ibp hβ hsol hx ht hu0_m
  dsimp [plantDt, w, k] at ht1 hsplit hwx ⊢; rw [ht1, hsplit, hsol.2.1 x hx t ht, hwx]; ring

/-- Time derivative of `w 0 t`: `w_t(0, t) = w_x(0, t)`. -/
lemma backsteppingTransform_exact_zero_hasDerivWithinAt_dt {Bν : ℝ} (hBν : 0 < Bν)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    HasDerivWithinAt (fun τ ↦ backsteppingTransform (backsteppingKernel β) u 0 τ)
      (dx (backsteppingTransform (backsteppingKernel β) u) 0 t) (Ici (0 : ℝ)) t := by
  simpa [omegaTarget_exact_zero] using backsteppingTransform_exact_hasDerivWithinAt_dt
    hBν hβ hβnu hderiv hsol ⟨le_rfl, zero_le_one⟩ ht hu0

/-- Explicit expression for the boundary time derivative `Γ_t(t)`. -/
noncomputable def gammaDot (Bν : ℝ) (k kHat l w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -(dx w 0 t * (∫ y in (0 : ℝ)..1, dnu Bν (kernelErr k kHat) (1 - y) (w 0 t) * (w y t +
        ∫ s in (0 : ℝ)..y, l (y - s) (w 0 t) * w s t)) + (∫ y in (0 : ℝ)..1,
      kernelErr k kHat (1 - y) (w 0 t) * (dx w y t - dx w 0 t * omegaTarget Bν k k l w y t +
        dx w 0 t * ∫ s in (0 : ℝ)..y, dnu Bν l (y - s) (w 0 t) * w s t)) + ∫ y in (0 : ℝ)..1,
      kernelErr k kHat (1 - y) (w 0 t) * ∫ s in (0 : ℝ)..y, l (y - s) (w 0 t) *
        (dx w s t - dx w 0 t * omegaTarget Bν k k l w s t))

/-- Pointwise evaluation formula for `gammaDot`. -/
lemma gammaDot_apply (Bν : ℝ) (k kHat l w : ℝ → ℝ → ℝ) (t : ℝ) :
    gammaDot Bν k kHat l w t =
      -(dx w 0 t * (∫ y in (0 : ℝ)..1, dnu Bν (kernelErr k kHat) (1 - y) (w 0 t) * (w y t +
            ∫ s in (0 : ℝ)..y, l (y - s) (w 0 t) * w s t)) + (∫ y in (0 : ℝ)..1,
          kernelErr k kHat (1 - y) (w 0 t) * (dx w y t - dx w 0 t * omegaTarget Bν k k l w y t +
            dx w 0 t * ∫ s in (0 : ℝ)..y, dnu Bν l (y - s) (w 0 t) * w s t)) +
        ∫ y in (0 : ℝ)..1, kernelErr k kHat (1 - y) (w 0 t) * ∫ s in (0 : ℝ)..y,
          l (y - s) (w 0 t) * (dx w s t - dx w 0 t * omegaTarget Bν k k l w s t)) :=
  gammaDot.eq_1 Bν k kHat l w t

/-- Functional equality for `gammaDot`. -/
lemma gammaDot_def (Bν : ℝ) (k kHat l w : ℝ → ℝ → ℝ) :
    gammaDot Bν k kHat l w = fun t ↦
      -(dx w 0 t * (∫ y in (0 : ℝ)..1, dnu Bν (kernelErr k kHat) (1 - y) (w 0 t) * (w y t +
            ∫ s in (0 : ℝ)..y, l (y - s) (w 0 t) * w s t)) + (∫ y in (0 : ℝ)..1,
          kernelErr k kHat (1 - y) (w 0 t) * (dx w y t - dx w 0 t * omegaTarget Bν k k l w y t +
            dx w 0 t * ∫ s in (0 : ℝ)..y, dnu Bν l (y - s) (w 0 t) * w s t)) +
        ∫ y in (0 : ℝ)..1, kernelErr k kHat (1 - y) (w 0 t) * ∫ s in (0 : ℝ)..y,
          l (y - s) (w 0 t) * (dx w s t - dx w 0 t * omegaTarget Bν k k l w s t)) :=
  funext (gammaDot_apply Bν k kHat l w)
private lemma exact_box_wt_setup {t₁ t₂ Bν : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₁ : 0 ≤ t₁)
    {β kHat u : ℝ → ℝ → ℝ} (hBν : 0 < Bν)
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    (hsol : IsClosedLoopPlantSolution β kHat u)
    (hu0_box : ∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Ioo (-Bν) Bν) :
    let k := backsteppingKernel β; let l := inverseKernel k; let w := backsteppingTransform k u
    let wt : ℝ → ℝ → ℝ := fun y τ ↦ dx w y τ - dx w 0 τ * omegaTarget Bν k k l w y τ
    (∀ τ ∈ Icc t₁ t₂, u 0 τ ∈ Icc (-Bν) Bν) ∧ (∀ τ ∈ Icc t₁ t₂, w 0 τ ∈ Icc (-Bν) Bν) ∧
    ContinuousOn (fun τ ↦ w 0 τ) (Icc t₁ t₂) ∧
    ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) ∧
    ContinuousOn (Function.uncurry (dx w)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) ∧
    ContinuousOn (Function.uncurry (omegaTarget Bν k k l w)) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) ∧
    ContinuousOn (fun τ ↦ dx w 0 τ) (Icc t₁ t₂) ∧
    ContinuousOn (Function.uncurry wt) (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun z ↦ w r z) (wt r q) (Icc t₁ t₂) q) := by
  have hu0_icc := fun τ (hτ : τ ∈ Icc t₁ t₂) ↦ Ioo_subset_Icc_self (hu0_box τ hτ)
  have hdxw := backsteppingTransform_exact_dx_continuousOn_box ht₁₂ ht₁ hβ hsol hu0_icc
  have hΩ := omegaTarget_exact_continuousOn_box ht₁₂ ht₁ hBν hβ hβnu hderiv hsol hu0_icc
  have hdx0 := hdxw.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hτ ↦ ⟨⟨le_rfl, zero_le_one⟩, hτ⟩
  exact ⟨hu0_icc, fun _ hτ ↦ (backsteppingTransform_exact_zero _ u _).symm ▸ hu0_icc _ hτ,
    plant_w0_c ht₁ hsol, backsteppingTransform_exact_continuousOn_box ht₁₂ ht₁ hβ hsol hu0_icc,
    hdxw, hΩ, hdx0, hdxw.sub ((continuousOn_snd_box hdx0).mul hΩ), fun r hr q hq ↦
    (backsteppingTransform_exact_hasDerivWithinAt_dt hBν hβ hβnu hderiv hsol hr
      (ht₁.trans hq.1) (hu0_box q hq)).mono (icc_sub_ici ht₁)⟩

/-- Time differentiability of the boundary perturbation `Γ(t)` along `Ici 0`. -/
lemma gammaBoundary_hasDerivWithinAt_dt {Bν : ℝ} (hBν : 0 < Bν) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_nu : ContinuousOn (Function.uncurry (dnu Bν kHat)) (domainRect Bν))
    (hkHat_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ kHat x η) (dnu Bν kHat x ν) (Icc (-Bν) Bν) ν)
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    HasDerivWithinAt (fun τ ↦ gammaBoundary (backsteppingKernel β) kHat
        (inverseKernel (backsteppingKernel β)) (backsteppingTransform (backsteppingKernel β) u) τ)
      (gammaDot Bν (backsteppingKernel β) kHat (inverseKernel (backsteppingKernel β))
        (backsteppingTransform (backsteppingKernel β) u) t) (Ici (0 : ℝ)) t := by
  let k := backsteppingKernel β; let l := inverseKernel k; let w := backsteppingTransform k u
  obtain ⟨t₁, t₂, ht₁, ht₁₂, ht_m, hnhds, hu0_box⟩ :=
    exists_Icc_mem_nhdsWithin_Ici (plant_u0_continuousOn hsol) ht hu0
  rcases exact_box_wt_setup ht₁₂.le ht₁ hBν hβ hβnu hderiv hsol hu0_box with
    ⟨hu0_icc, hw0_icc, hw0_c, hw_box, _, _, hdxw0_c, hwt_box, hwt_d⟩
  have hl_c := exactInverseKernel_continuousOn hβ
  have hlν_c := exactInverseKernel_dnu_continuousOn hBν hβ hβnu hderiv
  have hkerr_c : ContinuousOn (Function.uncurry (kernelErr k kHat)) (domainRect Bν) :=
    ((backsteppingKernel_continuousOn hβ).sub hkHat).congr fun _ _ ↦ rfl
  have hdnu_err_eq := fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) η (hη : η ∈ Icc (-Bν) Bν) ↦ dnu_sub
    (backsteppingKernel_hasDerivWithinAt_dnu hBν hβ hβnu hderiv hξ hη).differentiableWithinAt
    (hkHat_deriv ξ hξ η hη).differentiableWithinAt
  let wt : ℝ → ℝ → ℝ := fun y τ ↦ dx w y τ - dx w 0 τ * omegaTarget Bν k k l w y τ
  have hw0_d τ (hτ : τ ∈ Icc t₁ t₂) := (backsteppingTransform_exact_zero_hasDerivWithinAt_dt hBν
    hβ hβnu hderiv hsol (ht₁.trans hτ.1) (hu0_box τ hτ)).mono (icc_sub_ici ht₁ (t₂ := t₂))
  let Ft : ℝ → ℝ → ℝ := fun y τ ↦ wt y τ + (dx w 0 τ * (∫ s in (0 : ℝ)..y,
    dnu Bν l (y - s) (w 0 τ) * w s τ) + ∫ s in (0 : ℝ)..y, l (y - s) (w 0 τ) * wt s τ)
  have hd := hasDerivWithinAt_conv_param_t ⟨zero_le_one, le_rfl⟩ hkerr_c
    (((backsteppingKernel_dnu_continuousOn hBν hβ hβnu hderiv).sub hkHat_nu).congr
      (g := Function.uncurry (dnu Bν (kernelErr k kHat))) fun _ p ↦ hdnu_err_eq _ p.1 _ p.2)
    (fun ξ hξ η hη ↦ hdnu_err_eq ξ hξ η hη ▸ (backsteppingKernel_hasDerivWithinAt_dnu hBν hβ hβnu
      hderiv hξ hη).sub (hkHat_deriv ξ hξ η hη)) hw0_icc hdxw0_c hw0_d
    (exactInv_lift_continuousOn_box ht₁₂.le ht₁ hβ hsol hu0_icc) ((hwt_box.add
      (((continuousOn_snd_box hdxw0_c).mul (continuousOn_conv_box ht₁₂.le hw0_icc hw0_c hlν_c
        hw_box)).add (continuousOn_conv_box ht₁₂.le hw0_icc hw0_c hl_c hwt_box))).congr
      (g := Function.uncurry Ft) fun _ _ ↦ rfl) (fun y hy τ hτ ↦ (hwt_d y hy τ hτ).add
      (hasDerivWithinAt_conv_param_t hy hl_c hlν_c (fun _ hξ _ hη ↦
        exactInverseKernel_hasDerivWithinAt_dnu hBν hβ hβnu hderiv hξ hη) hw0_icc hdxw0_c hw0_d
        hw_box hwt_box hwt_d hτ)) ht_m
  refine ((hd.neg.mono_of_mem_nhdsWithin hnhds).congr_deriv ?_).congr
    (fun τ _ ↦ (gammaBoundary_apply k kHat l w τ).symm) (gammaBoundary_apply k kHat l w t).symm
  have ht_w0 := hw0_icc t ht_m; have hwt_sl := continuousOn_slice_box hwt_box ht_m
  have hker_sl := (slice_left_continuousOn hkerr_c ht_w0).comp (continuous_sub_left 1
    ).continuousOn fun _ hy ↦ one_sub_mem_Icc hy
  have hFt1 : ContinuousOn (fun y ↦ wt y t + dx w 0 t * ∫ s in (0 : ℝ)..y,
      dnu Bν l (y - s) (w 0 t) * w s t) (Icc (0 : ℝ) 1) := hwt_sl.add (continuousOn_const.mul
    (continuousOn_conv_Icc (slice_left_continuousOn hlν_c ht_w0)
      (continuousOn_slice_box hw_box ht_m)))
  rw [gammaDot_apply, add_assoc]; congr 2
  exact (integral_congr fun _ _ ↦ by dsimp only [Ft, wt, Function.comp_apply]; ring).trans
    (intervalIntegral.integral_add (intervalIntegrable_Icc_mul hker_sl hFt1)
      (intervalIntegrable_Icc_mul hker_sl (continuousOn_conv_Icc (slice_left_continuousOn hl_c
        ht_w0) hwt_sl)))
private lemma abs_integral_Icc_mul_le {f g k : ℝ → ℝ} {ε C : ℝ} (hε : 0 ≤ ε)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hk : ContinuousOn k (Icc (0 : ℝ) 1)) (hf_bd : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ ε)
    (hg_bd : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ k y + C) :
    |∫ y in (0 : ℝ)..1, f y * g y| ≤ ε * ((∫ y in (0 : ℝ)..1, k y) + C) := by
  have hki :=
    (hk.mono (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).subset).intervalIntegrable (μ := volume)
  refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_Icc_mul hf hg).norm
      ((hki.add intervalIntegrable_const).const_mul ε) fun y hy ↦ (Real.norm_eq_abs _).symm ▸
      (abs_mul (f y) (g y)).symm ▸ mul_le_mul (hf_bd y hy) (hg_bd y hy) (abs_nonneg _)
        hε).trans_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hki
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]

/-- Boundary derivative bound for `Γ_t(t)`. -/
lemma gammaBoundary_dt_abs_le {Bν ε lBar lBarν ΩBar : ℝ} {k kHat l w : ℝ → ℝ → ℝ} {t : ℝ}
    (hk_err : ContinuousOn (fun ξ ↦ kernelErr k kHat ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hk_err_nu : ContinuousOn (fun ξ ↦ dnu Bν (kernelErr k kHat) ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hl : ContinuousOn (fun ξ ↦ l ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hl_nu : ContinuousOn (fun ξ ↦ dnu Bν l ξ (w 0 t)) (Icc (0 : ℝ) 1))
    (hw : ContinuousOn (fun y ↦ w y t) (Icc (0 : ℝ) 1))
    (hwx : ContinuousOn (fun y ↦ dx w y t) (Icc (0 : ℝ) 1))
    (hΩ : ContinuousOn (fun y ↦ omegaTarget Bν k k l w y t) (Icc (0 : ℝ) 1))
    (hε : ∀ ξ ∈ Icc (0 : ℝ) 1, |kernelErr k kHat ξ (w 0 t)| ≤ ε)
    (hε_nu : ∀ ξ ∈ Icc (0 : ℝ) 1, |dnu Bν (kernelErr k kHat) ξ (w 0 t)| ≤ ε)
    (hl_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |l ξ (w 0 t)| ≤ lBar)
    (hl_nu_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |dnu Bν l ξ (w 0 t)| ≤ lBarν)
    (hΩ_bd : ∀ y ∈ Icc (0 : ℝ) 1,
      |omegaTarget Bν k k l w y t| ≤ ΩBar * ∫ s in (0 : ℝ)..1, |w s t|) :
    |gammaDot Bν k kHat l w t| ≤
      ε * (1 + lBar + lBarν + ΩBar * (1 + lBar)) * |dx w 0 t| * (∫ y in (0 : ℝ)..1, |w y t|) +
        ε * (1 + lBar) * ∫ y in (0 : ℝ)..1, |dx w y t| := by
  let W₁ : ℝ := ∫ y in (0 : ℝ)..1, |w y t|; let Wx₁ : ℝ := ∫ y in (0 : ℝ)..1, |dx w y t|
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 ⟨le_rfl, zero_le_one⟩)
  have ht1 := (abs_mul (dx w 0 t) _).trans_le (mul_le_mul_of_nonneg_left
    (abs_conv_add_conv_le hk_err_nu hl hw hε_nu hl_bd ⟨zero_le_one, le_rfl⟩) (abs_nonneg _))
  have hker_sl := hk_err.comp (continuous_sub_left 1).continuousOn fun _ hy ↦ one_sub_mem_Icc hy
  let wt : ℝ → ℝ := fun y ↦ dx w y t - dx w 0 t * omegaTarget Bν k k l w y t
  have hwt_c : ContinuousOn wt (Icc (0 : ℝ) 1) := hwx.sub (continuousOn_const.mul hΩ)
  have hwt_bd : ∀ y ∈ Icc (0 : ℝ) 1, |wt y| ≤ |dx w y t| + |dx w 0 t| * (ΩBar * W₁) := fun y hy ↦
    (abs_sub _ _).trans (add_le_add le_rfl ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hΩ_bd y hy) (abs_nonneg _))))
  have ht2 := abs_integral_Icc_mul_le hε0 hker_sl (hwt_c.add (continuousOn_const.mul
    (continuousOn_conv_Icc hl_nu hw))) hwx.abs (fun y hy ↦ hε (1 - y) (one_sub_mem_Icc hy))
    (C := |dx w 0 t| * (ΩBar * W₁ + lBarν * W₁)) fun y hy ↦ (abs_add_le _ _).trans
    ((add_le_add (hwt_bd y hy) ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      ((abs_conv_le_add_const hl_nu hw hw hl_nu_bd (fun _ _ ↦ (add_zero _).symm.le) le_rfl
        hy).trans_eq (by rw [add_zero])) (abs_nonneg _)))).trans_eq (by ring))
  have ht3 := (abs_integral_Icc_mul_le hε0 hker_sl (continuousOn_conv_Icc hl hwt_c)
    continuousOn_const (fun y hy ↦ hε (1 - y) (one_sub_mem_Icc hy)) (k := fun _ ↦ (0 : ℝ))
    (C := lBar * (Wx₁ + |dx w 0 t| * (ΩBar * W₁))) fun y hy ↦ (abs_conv_le_add_const hl hwt_c
      hwx hl_bd hwt_bd (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans
        (hΩ_bd 0 ⟨le_rfl, zero_le_one⟩))) hy).trans_eq (zero_add _).symm).trans_eq
    (by rw [intervalIntegral.integral_zero, zero_add])
  rw [gammaDot_apply, abs_neg]; exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ht1 ht2)) ht3)).trans_eq (by dsimp only [W₁, Wx₁]; ring)

/-- Boundary derivative identity `w_x(1, t) = Γ_t(t) + w_x(0, t) * Ω(1, t)`. -/
lemma dx_backsteppingTransform_exact_one {Bν : ℝ} (hBν : 0 < Bν) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hβnu : ContinuousOn (Function.uncurry (dnu Bν β)) (domainRect Bν))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ β x η) (dnu Bν β x ν) (Icc (-Bν) Bν) ν)
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_nu : ContinuousOn (Function.uncurry (dnu Bν kHat)) (domainRect Bν))
    (hkHat_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ kHat x η) (dnu Bν kHat x ν) (Icc (-Bν) Bν) ν)
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    dx (backsteppingTransform (backsteppingKernel β) u) 1 t =
      gammaDot Bν (backsteppingKernel β) kHat (inverseKernel (backsteppingKernel β))
          (backsteppingTransform (backsteppingKernel β) u) t +
        dx (backsteppingTransform (backsteppingKernel β) u) 0 t * omegaTarget Bν
          (backsteppingKernel β) (backsteppingKernel β) (inverseKernel (backsteppingKernel β))
          (backsteppingTransform (backsteppingKernel β) u) 1 t := by
  obtain ⟨t₁, _, ht₁, _, _, hnhds, hu0_box⟩ :=
    exists_Icc_mem_nhdsWithin_Ici (plant_u0_continuousOn hsol) ht hu0
  linarith [(uniqueDiffOn_Ici 0 t ht).eq_deriv (Ici (0 : ℝ))
    (backsteppingTransform_exact_hasDerivWithinAt_dt hBν hβ hβnu hderiv hsol
      ⟨zero_le_one, le_rfl⟩ ht hu0)
    ((gammaBoundary_hasDerivWithinAt_dt hBν hβ hβnu hderiv hkHat hkHat_nu hkHat_deriv hsol ht
      hu0).congr_of_eventuallyEq (mem_of_superset hnhds fun τ hτ ↦ backsteppingTransform_exact_one
        hβ hkHat hsol (ht₁.trans hτ.1) (Ioo_subset_Icc_self (hu0_box τ hτ)))
      (backsteppingTransform_exact_one hβ hkHat hsol ht (Ioo_subset_Icc_self hu0)))]

/-- Spatial-derivative PIDE `w_{xt}(x, t) = w_{xx}(x, t) - w_x(0, t) * Ω_x(x, t)`. -/
lemma dx_backsteppingTransform_exact_hasDerivWithinAt_dt {Bν : ℝ} (hBν : 0 < Bν)
    {β kHat u : ℝ → ℝ → ℝ} (hreg : HasRectC11Regularity Bν β)
    (hsol : IsClosedLoopPlantSolution β kHat u) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ici (0 : ℝ)) (hu0 : u 0 t ∈ Ioo (-Bν) Bν) :
    HasDerivWithinAt (fun τ ↦ dx (backsteppingTransform (backsteppingKernel β) u) x τ)
      (dx (dx (backsteppingTransform (backsteppingKernel β) u)) x t -
        dx (backsteppingTransform (backsteppingKernel β) u) 0 t *
          dx (omegaTarget Bν (backsteppingKernel β) (backsteppingKernel β)
            (inverseKernel (backsteppingKernel β))
            (backsteppingTransform (backsteppingKernel β) u)) x t) (Ici (0 : ℝ)) t := by
  let k := backsteppingKernel β; let l := inverseKernel k; let w := backsteppingTransform k u
  obtain ⟨t₁, t₂, ht₁, ht₁₂, ht_m, hnhds, hu0_box⟩ :=
    exists_Icc_mem_nhdsWithin_Ici (plant_u0_continuousOn hsol) ht hu0
  rcases exact_box_wt_setup ht₁₂.le ht₁ hBν hreg.1 hreg.2.2.1 hreg.2.2.2.2.2.1 hsol hu0_box with
    ⟨hu0_icc, hw0_icc, _, hw_box, hdxw_box, hΩ_box, hdxw0_c, _, h_tau⟩
  refine (hasDerivWithinAt_dx_of_dnu_rect zero_lt_one (continuousOn_swap_box hw_box)
    (continuousOn_swap_box (hdxw_box.sub ((continuousOn_snd_box hdxw0_c).mul hΩ_box)))
    (continuousOn_swap_box ((backsteppingTransform_exact_dxx_continuousOn_box ht₁₂.le ht₁
      hreg.1 hreg.2.1 hreg.2.2.2.2.1 hsol hu0_icc).sub ((continuousOn_snd_box hdxw0_c).mul
      (dx_omegaTarget_exact_continuousOn_box ht₁₂.le ht₁ hBν hreg hsol hu0_icc))))
    (fun τ hτ ξ hξ ↦ h_tau ξ hξ τ hτ) (fun τ hτ ξ hξ ↦ ((backsteppingTransform_exact_dx_ibp
      hreg.1 hsol hξ (ht₁.trans hτ.1) (hu0_icc τ hτ)).symm.trans (dx_apply _ ξ τ)) ▸
      backsteppingTransform_exact_hasDerivWithinAt_dx hreg.1 hsol hξ (ht₁.trans hτ.1)
        (hu0_icc τ hτ))
    (fun τ hτ ξ hξ ↦ by
      have hd1 := backsteppingTransform_exact_hasDerivWithinAt_dxx hreg.1 hreg.2.1
        hreg.2.2.2.2.1 hsol hξ (ht₁.trans hτ.1) (hu0_icc τ hτ)
      have hd2 := omegaTarget_exact_hasDerivWithinAt_dx hBν hreg hξ (hw0_icc τ hτ)
        (continuousOn_slice_box hw_box hτ)
      have hU := uniqueDiffOn_Icc zero_lt_one ξ hξ
      exact ((hd1.derivWithin hU).symm ▸ hd1).sub
        (((hd2.derivWithin hU).symm ▸ hd2).const_mul (dx w 0 τ))) ht_m hx).mono_of_mem_nhdsWithin
    hnhds
end GainOnlyTargetPIDE

end Papers.arxiv_2401_02511
