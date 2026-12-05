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

public import Papers.arxiv_2401_02511.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parametric Volterra Convolution Calculus and Rectangular Mixed-Partial Symmetry

This module provides the foundational rectangular calculus, parametric Volterra continuity,
convolution associativity/commutativity, Leibniz differentiation, and Schwarz mixed-partial
symmetry lemmas used throughout the formalization of `arXiv:2401.02511v1`:

1. **Rectangular domain and bound helpers**: `sub_mem_Icc`, `slice_left_continuousOn`,
   `continuousOn_uncurry_sub`, `exp_mul_le_exp`, `abs_mul_sub_mul_le`.
2. **Parametric Volterra continuity and Grönwall estimates**: `kernelCLM_continuousOn`,
   `continuousOn_conv_param_rect`, `continuousOn_volterraNeumannSolution_param`,
   `abs_le_exp_of_volterra_eq`, `abs_sub_le_exp_of_volterra_eq`.
3. **Convolution algebra and rectangular differentiation**: `conv_comm_zero_left`,
   `conv_assoc_zero_left`, `hasDerivWithinAt_conv_left_Icc`,
   `hasDerivWithinAt_integral_right_param_Icc`, `hasDerivWithinAt_dx_of_dnu_rect`,
   and subtraction APIs for `dx`, `dnu`, `dxnu`, `gainHNorm`.

## Main declarations

- `Papers.arxiv_2401_02511.kernelCLM_continuousOn`,
  `Papers.arxiv_2401_02511.continuousOn_conv_param_rect`,
  `Papers.arxiv_2401_02511.continuousOn_volterraNeumannSolution_param`
- `Papers.arxiv_2401_02511.conv_comm_zero_left`,
  `Papers.arxiv_2401_02511.conv_assoc_zero_left`
- `Papers.arxiv_2401_02511.hasDerivWithinAt_conv_left_Icc`,
  `Papers.arxiv_2401_02511.hasDerivWithinAt_integral_right_param_Icc`,
  `Papers.arxiv_2401_02511.hasDerivWithinAt_dx_of_dnu_rect`
- `Papers.arxiv_2401_02511.gainHNorm_sub_eq`

## Source correspondence

- Supports `\label{lemma_k_knu}`, and the target-system
  differentiation and Volterra inversion proofs of `arXiv:2401.02511v1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_02511

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### 1. Convolution Calculus, Rectangular Derivatives, and Mixed-Partial Symmetry -/

section ConvolutionAndRectCalculus

private lemma domainRect_eq_empty_of_neg {Bν : ℝ} (hBν : Bν < 0) : domainRect Bν = ∅ := by
  ext p; simp only [mem_domainRect_iff, mem_empty_iff_false, iff_false]
  intro hp; linarith [hp.2.1, hp.2.2]

lemma max_zero_sub_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : max 0 (a - b) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [ha.2, hb.1])⟩

lemma sub_mem_Icc {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) x) :
    x - y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 hy.2, by linarith [hy.1, hx.2]⟩

lemma slice_left_continuousOn {Bν : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (domainRect Bν)) {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν) :
    ContinuousOn (fun ξ ↦ f ξ ν) (Icc (0 : ℝ) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ, hν⟩

lemma continuousOn_uncurry_sub {s : Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) s)
    (hg : ContinuousOn (Function.uncurry g) s) :
    ContinuousOn (Function.uncurry fun x ν ↦ f x ν - g x ν) s := hf.sub hg

lemma exp_mul_le_exp {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.exp (a * x) ≤ Real.exp a :=
  Real.exp_le_exp.2 (mul_le_of_le_one_right ha hx.2)

lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ A₁ Ad B₂ Bd : ℝ}
    (ha₁ : |a₁| ≤ A₁) (had : |a₁ - a₂| ≤ Ad) (hb₂ : |b₂| ≤ B₂) (hbd : |b₁ - b₂| ≤ Bd)
    (hA₁ : 0 ≤ A₁) (hAd : 0 ≤ Ad) :
    |a₁ * b₁ - a₂ * b₂| ≤ A₁ * Bd + Ad * B₂ := by
  have hid : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_mul ha₁ hbd (abs_nonneg _) hA₁)
    (by rw [abs_mul]; exact mul_le_mul had hb₂ (abs_nonneg _) hAd))

/-- Continuity of the Volterra operator kernel `kernelCLM β ν` on `[0, 1] × [0, 1]` when `β` is
jointly continuous on `[0, 1] × [-Bν, Bν]` and `ν ∈ [-Bν, Bν]`. -/
lemma kernelCLM_continuousOn {Bν : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν)) {ν : ℝ} (hν : ν ∈ Icc (-Bν) Bν) :
    ContinuousOn (kernelCLM β ν).uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hscalar : ContinuousOn (fun p : ℝ × ℝ ↦ β (max 0 (p.1 - p.2)) ν)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hβ.comp ((continuous_const.max (continuous_fst.sub continuous_snd)).prodMk
      continuous_const).continuousOn fun _ hp ↦ ⟨max_zero_sub_mem_Icc hp.1 hp.2, hν⟩
  exact hscalar.smul continuousOn_const

/-- Joint continuity on `[0, 1] × [-Bν, Bν]` of the parametric convolution
`∫ y in 0..x, a (x - y) ν * b y ν`. -/
lemma continuousOn_conv_param_rect {Bν : ℝ} {a b : ℝ → ℝ → ℝ}
    (ha : ContinuousOn (Function.uncurry a) (domainRect Bν))
    (hb : ContinuousOn (Function.uncurry b) (domainRect Bν)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.1, a (p.1 - y) p.2 * b y p.2)
      (domainRect Bν) := by
  rcases lt_or_ge Bν 0 with hBν | hBν
  · rw [domainRect_eq_empty_of_neg hBν]; exact continuousOn_empty _
  · let px := Set.projIcc (0 : ℝ) 1 zero_le_one
    let pν := Set.projIcc (-Bν) Bν (neg_le_self hBν)
    let G : (ℝ × ℝ) → ℝ → ℝ := fun p y ↦
      a (max 0 ((px p.1 : ℝ) - (px y : ℝ))) (pν p.2) * b (px y) (pν p.2)
    have hpx : Continuous (fun r : ℝ ↦ (px r : ℝ)) :=
      continuous_subtype_val.comp continuous_projIcc
    have hpν : Continuous (fun r : ℝ ↦ (pν r : ℝ)) :=
      continuous_subtype_val.comp continuous_projIcc
    have hG : Continuous (Function.uncurry G) :=
      (ha.comp_continuous ((continuous_const.max ((hpx.comp (continuous_fst.comp
        continuous_fst)).sub (hpx.comp continuous_snd))).prodMk
        (hpν.comp (continuous_snd.comp continuous_fst)))
        fun q ↦ ⟨max_zero_sub_mem_Icc (px q.1.1).2 (px q.2).2, (pν q.1.2).2⟩).mul
        (hb.comp_continuous ((hpx.comp continuous_snd).prodMk
          (hpν.comp (continuous_snd.comp continuous_fst)))
          fun q ↦ ⟨(px q.2).2, (pν q.1.2).2⟩)
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hG continuous_fst).continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy01 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hp.1 hy
    have hyx : y ≤ p.1 := (uIcc_of_le hp.1.1 ▸ hy).2
    simp [G, px, pν, Set.projIcc_of_mem zero_le_one hp.1,
      Set.projIcc_of_mem zero_le_one hy01, Set.projIcc_of_mem (neg_le_self hBν) hp.2,
      max_eq_right (sub_nonneg.2 hyx)]

/-- Commutativity of zero-anchored convolution:
`∫ y in 0..x, a (x - y) * b y = ∫ z in 0..x, a z * b (x - z)`. -/
lemma conv_comm_zero_left (a b : ℝ → ℝ) (x : ℝ) :
    ∫ y in (0 : ℝ)..x, a (x - y) * b y = ∫ z in (0 : ℝ)..x, a z * b (x - z) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := x)
    (fun z ↦ a z * b (x - z)) x
  simpa only [sub_self, sub_zero, sub_sub_cancel] using h

private lemma intervalIntegral_triangular_swap_Icc {s t : ℝ} (hst : s ≤ t) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (Icc s t ×ˢ Icc s t)) :
    ∫ τ in s..t, ∫ σ in τ..t, g σ τ = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
  classical
  let H : ℝ → ℝ → ℝ := fun τ σ ↦ if τ ≤ σ then g σ τ else 0
  have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ g p.2 p.1) (uIoc s t ×ˢ uIoc s t) volume :=
    ((hg.comp continuous_swap.continuousOn (s := Icc s t ×ˢ Icc s t)
      fun _ hp ↦ ⟨hp.2, hp.1⟩).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (uIoc_of_le hst ▸ Ioc_subset_Icc_self)
        (uIoc_of_le hst ▸ Ioc_subset_Icc_self))
  have hH_meas : AEStronglyMeasurable (Function.uncurry H)
      (volume.restrict (uIoc s t ×ˢ uIoc s t)) := by
    have h_eq : Function.uncurry H =
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p ↦ g p.2 p.1) := by
      ext ⟨τ, σ⟩; simp [H, Set.indicator_apply]
    exact h_eq ▸ hint_on.aestronglyMeasurable.indicator
      (isClosed_le continuous_fst continuous_snd).measurableSet
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hH_int : IntegrableOn (Function.uncurry H) (uIoc s t ×ˢ uIoc s t) volume := by
    have hfin : volume (uIoc s t ×ˢ uIoc s t) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas
      (ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
        fun ⟨τ, σ⟩ hmem ↦ ?_)
    rw [uIoc_of_le hst] at hmem; dsimp [H, Function.uncurry]; split_ifs
    · exact (hB (σ, τ) ⟨Ioc_subset_Icc_self hmem.2, Ioc_subset_Icc_self hmem.1⟩).trans
        (le_max_left _ _)
    · simp
  have hL : (∫ τ in s..t, ∫ σ in s..t, H τ σ) = ∫ τ in s..t, ∫ σ in τ..t, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
    rw [uIoc_of_le hst] at hτ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hτ.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hτ.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {σ : ℝ | ¬ σ ≠ τ} = 0 by simp)] with σ hσne hσ
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ σ
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hσne), hσ.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  have hR : (∫ σ in s..t, ∫ τ in s..t, H τ σ) = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun σ hσ ↦ ?_)
    rw [uIoc_of_le hst] at hσ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hσ.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hσ.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ σ <;> simp [hle, hτ.1]
  rw [← hL, ← hR, intervalIntegral_intervalIntegral_swap (F := H) hH_int]

/-- Associativity of zero-anchored convolution on `[0, x]` (`0 ≤ x`) for continuous factors. -/
lemma conv_assoc_zero_left {a b c : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (ha : ContinuousOn a (Icc 0 x)) (hb : ContinuousOn b (Icc 0 x))
    (hc : ContinuousOn c (Icc 0 x)) :
    ∫ y in (0 : ℝ)..x, a (x - y) * ∫ s in (0 : ℝ)..y, b (y - s) * c s =
      ∫ s in (0 : ℝ)..x, (∫ r in (0 : ℝ)..(x - s), a (x - s - r) * b r) * c s := by
  let g : ℝ → ℝ → ℝ := fun y s ↦ a (x - y) * (b (max 0 (y - s)) * c s)
  have h1 : Continuous (fun p : ℝ × ℝ ↦ x - p.1) := continuous_const.sub continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)) :=
    continuous_const.max (continuous_fst.sub continuous_snd)
  have hg1 : ContinuousOn (fun p : ℝ × ℝ ↦ a (x - p.1)) (Icc 0 x ×ˢ Icc 0 x) :=
    ha.comp h1.continuousOn fun p hp ↦ ⟨sub_nonneg.2 hp.1.2, by linarith [hp.1.1]⟩
  have hg2 : ContinuousOn (fun p : ℝ × ℝ ↦ b (max 0 (p.1 - p.2))) (Icc 0 x ×ˢ Icc 0 x) :=
    hb.comp h2.continuousOn fun p hp ↦ ⟨le_max_left _ _, max_le hx (by linarith [hp.1.2, hp.2.1])⟩
  have hg3 : ContinuousOn (fun p : ℝ × ℝ ↦ c p.2) (Icc 0 x ×ˢ Icc 0 x) :=
    hc.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hg_cont : ContinuousOn (Function.uncurry g) (Icc 0 x ×ˢ Icc 0 x) :=
    hg1.mul (hg2.mul hg3)
  have hL : (∫ y in (0 : ℝ)..x, a (x - y) * ∫ s in (0 : ℝ)..y, b (y - s) * c s) =
      ∫ y in (0 : ℝ)..x, ∫ s in (0 : ℝ)..y, g y s :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hx] at hy; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hy.1] at hs; simp [g, max_eq_right (sub_nonneg.2 hs.2)]
  have hR : (∫ s in (0 : ℝ)..x, ∫ y in s..x, g y s) =
      ∫ s in (0 : ℝ)..x, (∫ r in (0 : ℝ)..(x - s), a (x - s - r) * b r) * c s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx] at hs
    have hinner : (∫ y in s..x, g y s) = (∫ y in s..x, a (x - y) * b (y - s)) * c s := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hs.2] at hy; simp only [g, max_eq_right (sub_nonneg.2 hy.1)]; ring
    rw [hinner]; congr 1
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun r ↦ a (x - s - r) * b r) s (a := s) (b := x)
    have hcongr : (∫ y in s..x, a (x - y) * b (y - s)) =
        ∫ y in s..x, a (x - s - (y - s)) * b (y - s) :=
      intervalIntegral.integral_congr fun y _ ↦ by ring_nf
    rw [hcongr, hsub, sub_self]
  rw [hL, ← intervalIntegral_triangular_swap_Icc hx g hg_cont, hR]

lemma continuousOn_conv_Icc {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t ↦ ∫ y in (0 : ℝ)..t, a (t - y) * b y) (Icc (0 : ℝ) 1) := by
  let px := Set.projIcc (0 : ℝ) 1 zero_le_one
  let Gc : ℝ → ℝ → ℝ := fun t y ↦ a (max 0 ((px t : ℝ) - (px y : ℝ))) * b (px y)
  have hpx : Continuous (fun r : ℝ ↦ (px r : ℝ)) := continuous_subtype_val.comp continuous_projIcc
  have hGc : Continuous (Function.uncurry Gc) :=
    (ha.comp_continuous
      (continuous_const.max ((hpx.comp continuous_fst).sub (hpx.comp continuous_snd)))
      fun q ↦ max_zero_sub_mem_Icc (px q.1).2 (px q.2).2).mul
      (hb.comp_continuous (hpx.comp continuous_snd) fun q ↦ (px q.2).2)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := (0 : ℝ)) hGc continuous_id).continuousOn.congr fun t ht ↦
      intervalIntegral.integral_congr fun y hy ↦ ?_
  have hy01 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht hy
  have hyt : y ≤ t := (uIcc_of_le ht.1 ▸ hy).2
  simp [Gc, px, Set.projIcc_of_mem zero_le_one ht, Set.projIcc_of_mem zero_le_one hy01,
    max_eq_right (sub_nonneg.2 hyt)]

/-- Leibniz rule on `[0, 1]` for zero-anchored convolution `ξ ↦ ∫ y in 0..ξ, f (ξ - y) * g y`. -/
lemma hasDerivWithinAt_conv_left_Icc {f fx g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hfx : ContinuousOn fx (Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (fx x) (Icc (0 : ℝ) 1) x)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun ξ ↦ ∫ y in (0 : ℝ)..ξ, f (ξ - y) * g y)
      (f 0 * g x + ∫ y in (0 : ℝ)..x, fx (x - y) * g y) (Icc (0 : ℝ) 1) x := by
  let H : ℝ → ℝ := fun t ↦ f 0 * g t + ∫ y in (0 : ℝ)..t, fx (t - y) * g y
  have heq : ∀ ξ ∈ Icc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..ξ, f (ξ - y) * g y) = ∫ t in (0 : ℝ)..ξ, H t := by
    intro ξ hξ
    have hftc : ∀ y ∈ Icc (0 : ℝ) ξ,
        f (ξ - y) * g y = f 0 * g y + ∫ t in y..ξ, fx (t - y) * g y := fun y hy ↦ by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2
        (hf.comp (continuous_sub_right y).continuousOn fun _ ht ↦
          ⟨sub_nonneg.2 ht.1, by linarith [ht.2, hξ.2, hy.1]⟩)
        (fun t ht ↦ by
          have ht01 : t - y ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 ht.1, by linarith [ht.2, hξ.2, hy.1]⟩
          simpa [Function.comp_def] using ((hderiv (t - y) (Ioo_subset_Icc_self
            ht01)).hasDerivAt (Icc_mem_nhds ht01.1 ht01.2)).comp t ((hasDerivAt_id' t).sub_const y))
        ((hfx.comp (continuous_sub_right y).continuousOn fun _ ht ↦ by
          rw [uIcc_of_le hy.2] at ht
          exact ⟨sub_nonneg.2 ht.1, by linarith [ht.2, hξ.2, hy.1]⟩).intervalIntegrable)
      dsimp only [Function.comp_def] at hsub; rw [sub_self] at hsub
      calc f (ξ - y) * g y = (f 0 + ∫ t in y..ξ, fx (t - y)) * g y := by rw [hsub]; ring
        _ = f 0 * g y + ∫ t in y..ξ, fx (t - y) * g y := by
            rw [add_mul, intervalIntegral.integral_mul_const]
    let gs : ℝ → ℝ → ℝ := fun t y ↦ fx (max 0 (t - y)) * g y
    have hmax : Continuous (fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)) :=
      continuous_const.max (continuous_fst.sub continuous_snd)
    have hgs : ContinuousOn (Function.uncurry gs) (Icc 0 ξ ×ˢ Icc 0 ξ) :=
      (hfx.comp hmax.continuousOn fun p hp ↦
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [hp.1.2, hp.2.1, hξ.2])⟩).mul
        (hg.comp continuous_snd.continuousOn fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans hξ.2⟩)
    have hsub_icc := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hξ
    have hint_fg : IntervalIntegrable (fun y ↦ f (ξ - y) * g y) volume 0 ξ :=
      ((hf.comp (continuous_sub_left ξ).continuousOn fun _ hy ↦ by
        rw [uIcc_of_le hξ.1] at hy; exact sub_mem_Icc hξ hy).mul
        (hg.mono hsub_icc)).intervalIntegrable
    have hint1 : IntervalIntegrable (fun y ↦ f 0 * g y) volume 0 ξ :=
      ((continuousOn_const.mul hg).mono hsub_icc).intervalIntegrable
    have hint2 : IntervalIntegrable (fun y ↦ ∫ t in y..ξ, fx (t - y) * g y) volume 0 ξ :=
      IntervalIntegrable.congr_ae (hint_fg.sub hint1)
        (ae_restrict_of_forall_mem measurableSet_uIoc fun y hy ↦ by
          linarith [hftc y (uIcc_of_le hξ.1 ▸ uIoc_subset_uIcc hy)])
    have hsplit : (∫ y in (0 : ℝ)..ξ, f (ξ - y) * g y) =
        (∫ y in (0 : ℝ)..ξ, f 0 * g y) + ∫ y in (0 : ℝ)..ξ, ∫ t in y..ξ, fx (t - y) * g y := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      exact intervalIntegral.integral_congr fun y hy ↦ hftc y (uIcc_of_le hξ.1 ▸ hy)
    have hswap1 : (∫ y in (0 : ℝ)..ξ, ∫ t in y..ξ, fx (t - y) * g y) =
        ∫ y in (0 : ℝ)..ξ, ∫ t in y..ξ, gs t y :=
      intervalIntegral.integral_congr fun y hy ↦ intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hξ.1] at hy; rw [uIcc_of_le hy.2] at ht
        simp [gs, max_eq_right (sub_nonneg.2 ht.1)]
    have hswap2 : (∫ t in (0 : ℝ)..ξ, ∫ y in (0 : ℝ)..t, gs t y) =
        ∫ t in (0 : ℝ)..ξ, ∫ y in (0 : ℝ)..t, fx (t - y) * g y :=
      intervalIntegral.integral_congr fun t ht ↦ intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hξ.1] at ht; rw [uIcc_of_le ht.1] at hy
        simp [gs, max_eq_right (sub_nonneg.2 hy.2)]
    rw [hsplit, hswap1, intervalIntegral_triangular_swap_Icc hξ.1 gs hgs, hswap2,
      ← intervalIntegral.integral_add hint1
        (((continuousOn_conv_Icc hfx hg).mono hsub_icc).intervalIntegrable)]
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hg).add (continuousOn_conv_Icc hfx hg)
  have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right
    ((hH_cont.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable)
    (hH_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    (hH_cont x hx)).congr heq (heq x hx)

lemma exists_uniform_slope_bound_rect {a b c d : ℝ} {f fnu : ℝ → ℝ → ℝ}
    (hfnu : ContinuousOn (Function.uncurry fnu) (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ ξ ∈ Icc a b, ∀ η ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ f ξ r) (fnu ξ η) (Icc c d) η)
    {ν : ℝ} (hν : ν ∈ Icc c d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ η ∈ Icc c d, |η - ν| < δ → ∀ ξ ∈ Icc a b,
      |f ξ η - f ξ ν - fnu ξ ν * (η - ν)| ≤ ε * |η - ν| := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hfnu) ε hε
  refine ⟨δ, hδ_pos, fun η hη hη_dist ξ hξ ↦ ?_⟩
  have hsub := uIcc_subset_Icc hν hη
  have hmvt := (convex_uIcc ν η).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ f ξ r - fnu ξ ν * r)
    (fun r hr ↦ ((hderiv ξ hξ r (hsub hr)).mono hsub).sub
      (by simpa using (hasDerivWithinAt_id r (uIcc ν η)).const_mul (fnu ξ ν)))
    (fun r hr ↦ by
      have hr_u : |r - ν| ≤ |η - ν| := by
        rcases le_total ν η with hle | hle
        · rw [uIcc_of_le hle] at hr
          rw [abs_of_nonneg (sub_nonneg.2 hr.1), abs_of_nonneg (sub_nonneg.2 hle)]
          exact sub_le_sub_right hr.2 ν
        · rw [uIcc_of_ge hle] at hr
          rw [abs_of_nonpos (sub_nonpos.2 hr.2), abs_of_nonpos (sub_nonpos.2 hle)]
          linarith [hr.1]
      exact (hδ (ξ, r) ⟨hξ, hsub hr⟩ (ξ, ν) ⟨hξ, hν⟩ (by
        simpa [Prod.dist_eq, Real.dist_eq] using max_lt hδ_pos (hr_u.trans_lt hη_dist))).le)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show f ξ η - fnu ξ ν * η - (f ξ ν - fnu ξ ν * ν) =
      f ξ η - f ξ ν - fnu ξ ν * (η - ν) by ring] at hmvt
  exact hmvt

/-- Parametric interval-integral differentiation along `Icc c d` when `f` and `fnu` are jointly
continuous on `Icc a b ×ˢ Icc c d` (`a ≤ b`). -/
lemma hasDerivWithinAt_integral_right_param_Icc {a b c d : ℝ} (hab : a ≤ b)
    {f fnu : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (hfnu : ContinuousOn (Function.uncurry fnu) (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ ξ ∈ Icc a b, ∀ η ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ f ξ r) (fnu ξ η) (Icc c d) η)
    {ν : ℝ} (hν : ν ∈ Icc c d) :
    HasDerivWithinAt (fun η ↦ ∫ ξ in a..b, f ξ η) (∫ ξ in a..b, fnu ξ ν) (Icc c d) ν := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  have hba : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_uniform_slope_bound_rect hfnu hderiv hν (div_pos hε hba)
  filter_upwards [inter_mem_nhdsWithin (Icc c d) (Metric.ball_mem_nhds ν hδ_pos)] with η hη
  have hf_int : ∀ r ∈ Icc c d, IntervalIntegrable (fun ξ ↦ f ξ r) volume a b := fun r hr ↦
    ((hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ, hr⟩).mono
      (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have hfnu_int : IntervalIntegrable (fun ξ ↦ fnu ξ ν) volume a b :=
    ((hfnu.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ, hν⟩).mono
      (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have hsub_eq : (∫ ξ in a..b, f ξ η) - (∫ ξ in a..b, f ξ ν) -
      (η - ν) • (∫ ξ in a..b, fnu ξ ν) =
      ∫ ξ in a..b, (f ξ η - f ξ ν - fnu ξ ν * (η - ν)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hf_int η hη.1) (hf_int ν hν),
      ← intervalIntegral.integral_sub ((hf_int η hη.1).sub (hf_int ν hν))
        (hfnu_int.const_mul (η - ν))]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦
    (Real.norm_eq_abs _).symm ▸ hδ η hη.1 (by simpa [Real.dist_eq] using hη.2) ξ
      (uIcc_of_le hab ▸ uIoc_subset_uIcc hξ)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at hbound
  have hle : (ε / (b - a + 1)) * (b - a) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hba]; nlinarith
  rw [hsub_eq, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |∫ ξ in a..b, (f ξ η - f ξ ν - fnu ξ ν * (η - ν))|
      ≤ (ε / (b - a + 1)) * |η - ν| * (b - a) := hbound
    _ = ((ε / (b - a + 1)) * (b - a)) * |η - ν| := by ring
    _ ≤ ε * |η - ν| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Rectangular Schwarz mixed-partial symmetry: under joint continuity of `f`, `fx`, `fxnu`
on `Icc a b ×ˢ Icc c d` (`c < d`), `∂_x (∂_ν f) = ∂_ν (∂_x f)` on `Icc a b ×ˢ Icc c d`. -/
lemma hasDerivWithinAt_dx_of_dnu_rect {a b c d : ℝ} (hcd : c < d)
    {f fx fnu fxnu : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (hfx : ContinuousOn (Function.uncurry fx) (Icc a b ×ˢ Icc c d))
    (hfxnu : ContinuousOn (Function.uncurry fxnu) (Icc a b ×ˢ Icc c d))
    (hx : ∀ ξ ∈ Icc a b, ∀ η ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ f r η) (fx ξ η) (Icc a b) ξ)
    (hν : ∀ ξ ∈ Icc a b, ∀ η ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ f ξ r) (fnu ξ η) (Icc c d) η)
    (hxν : ∀ ξ ∈ Icc a b, ∀ η ∈ Icc c d,
      HasDerivWithinAt (fun r ↦ fx ξ r) (fxnu ξ η) (Icc c d) η)
    {x ν : ℝ} (hx_mem : x ∈ Icc a b) (hν_mem : ν ∈ Icc c d) :
    HasDerivWithinAt (fun ξ ↦ fnu ξ ν) (fxnu x ν) (Icc a b) x := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hx_mem.1.trans hx_mem.2⟩
  have heq : ∀ ξ ∈ Icc a b, fnu ξ ν = fnu a ν + ∫ r in a..ξ, fxnu r ν := fun ξ hξ ↦ by
    have hftc : ∀ η ∈ Icc c d, f ξ η - f a η = ∫ r in a..ξ, fx r η := fun η hη ↦ by
      have hsub : Icc a ξ ⊆ Icc a b := Icc_subset_Icc_right hξ.2
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.1
        ((hf.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hr ↦ ⟨hr, hη⟩).mono hsub)
        (fun r hr ↦ (hx r (hsub (Ioo_subset_Icc_self hr)) η hη).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le hξ.2)))
        (((hfx.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hr ↦ ⟨hr, hη⟩).mono (uIcc_of_le hξ.1 ▸ hsub)).intervalIntegrable)).symm
    have hsub_prod : Icc a ξ ×ˢ Icc c d ⊆ Icc a b ×ˢ Icc c d :=
      Set.prod_mono (Icc_subset_Icc_right hξ.2) Subset.rfl
    have hd_rhs := (hasDerivWithinAt_integral_right_param_Icc hξ.1 (hfx.mono hsub_prod)
      (hfxnu.mono hsub_prod) (fun r hr η hη ↦ hxν r (Icc_subset_Icc_right hξ.2 hr) η hη)
      hν_mem).congr (fun η hη ↦ hftc η hη) (hftc ν hν_mem)
    linarith [((uniqueDiffOn_Icc hcd) ν hν_mem).eq_deriv (Icc c d)
      ((hν ξ hξ ν hν_mem).sub (hν a ha_mem ν hν_mem)) hd_rhs]
  have hfxnu_slice : ContinuousOn (fun r ↦ fxnu r ν) (Icc a b) :=
    hfxnu.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hr ↦ ⟨hr, hν_mem⟩
  have : Fact (x ∈ Icc a b) := ⟨hx_mem⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right
    ((hfxnu_slice.mono (uIcc_subset_Icc ha_mem hx_mem)).intervalIntegrable)
    (hfxnu_slice.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    (hfxnu_slice x hx_mem)).const_add (fnu a ν)).congr heq (heq x hx_mem)

/-- Subtraction compatibility for `dx` on `[0, 1]`. -/
lemma dx_sub {f₁ f₂ : ℝ → ℝ → ℝ} {x ν : ℝ}
    (h₁ : DifferentiableWithinAt ℝ (fun r ↦ f₁ r ν) (Icc (0 : ℝ) 1) x)
    (h₂ : DifferentiableWithinAt ℝ (fun r ↦ f₂ r ν) (Icc (0 : ℝ) 1) x) :
    dx (fun ξ η ↦ f₁ ξ η - f₂ ξ η) x ν = dx f₁ x ν - dx f₂ x ν :=
  derivWithin_sub h₁ h₂

/-- Subtraction compatibility for `dnu Bν` on `[-Bν, Bν]`. -/
lemma dnu_sub {Bν : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ} {x ν : ℝ}
    (h₁ : DifferentiableWithinAt ℝ (fun r ↦ f₁ x r) (Icc (-Bν) Bν) ν)
    (h₂ : DifferentiableWithinAt ℝ (fun r ↦ f₂ x r) (Icc (-Bν) Bν) ν) :
    dnu Bν (fun ξ η ↦ f₁ ξ η - f₂ ξ η) x ν = dnu Bν f₁ x ν - dnu Bν f₂ x ν :=
  derivWithin_sub h₁ h₂

/-- Subtraction compatibility for `dxnu Bν` on `[0, 1] × [-Bν, Bν]`. -/
lemma dxnu_sub {Bν : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ} {x ν : ℝ}
    (hν : ν ∈ Icc (-Bν) Bν)
    (hx₁ : ∀ η ∈ Icc (-Bν) Bν, DifferentiableWithinAt ℝ (fun r ↦ f₁ r η) (Icc (0 : ℝ) 1) x)
    (hx₂ : ∀ η ∈ Icc (-Bν) Bν, DifferentiableWithinAt ℝ (fun r ↦ f₂ r η) (Icc (0 : ℝ) 1) x)
    (hxν₁ : DifferentiableWithinAt ℝ (fun η ↦ dx f₁ x η) (Icc (-Bν) Bν) ν)
    (hxν₂ : DifferentiableWithinAt ℝ (fun η ↦ dx f₂ x η) (Icc (-Bν) Bν) ν) :
    dxnu Bν (fun ξ η ↦ f₁ ξ η - f₂ ξ η) x ν = dxnu Bν f₁ x ν - dxnu Bν f₂ x ν := by
  simp only [dxnu_apply]
  have hcongr : EqOn (fun η ↦ dx (fun ξ η' ↦ f₁ ξ η' - f₂ ξ η') x η)
      (fun η ↦ dx f₁ x η - dx f₂ x η) (Icc (-Bν) Bν) :=
    fun η hη ↦ dx_sub (hx₁ η hη) (hx₂ η hη)
  rw [derivWithin_congr hcongr (hcongr hν)]
  exact derivWithin_sub hxν₁ hxν₂

private lemma rectSupNorm_congr {Bν : ℝ} {f g : ℝ → ℝ → ℝ}
    (hfg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, f x ν = g x ν) :
    rectSupNorm Bν f = rectSupNorm Bν g := by
  simp only [rectSupNorm_def]; congr 1; ext y
  constructor <;> rintro ⟨⟨x, ν⟩, ⟨hx, hν⟩, rfl⟩ <;>
    exact ⟨(x, ν), ⟨hx, hν⟩, by simp [hfg x hx ν hν]⟩

/-- Rewrites `rectSupNorm Bν (dx (β₁ - β₂))` in terms of `dx β₁ - dx β₂`. -/
lemma rectSupNorm_dx_sub_eq {Bν : ℝ} {β₁ β₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      DifferentiableWithinAt ℝ (fun r ↦ β₁ r ν) (Icc (0 : ℝ) 1) x)
    (h₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      DifferentiableWithinAt ℝ (fun r ↦ β₂ r ν) (Icc (0 : ℝ) 1) x) :
    rectSupNorm Bν (dx (fun ξ η ↦ β₁ ξ η - β₂ ξ η)) =
      rectSupNorm Bν (fun ξ η ↦ dx β₁ ξ η - dx β₂ ξ η) :=
  rectSupNorm_congr fun x hx ν hν ↦ dx_sub (h₁ x hx ν hν) (h₂ x hx ν hν)

/-- Rewrites `rectSupNorm Bν (dnu Bν (β₁ - β₂))` in terms of `dnu Bν β₁ - dnu Bν β₂`. -/
lemma rectSupNorm_dnu_sub_eq {Bν : ℝ} {β₁ β₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      DifferentiableWithinAt ℝ (fun r ↦ β₁ x r) (Icc (-Bν) Bν) ν)
    (h₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      DifferentiableWithinAt ℝ (fun r ↦ β₂ x r) (Icc (-Bν) Bν) ν) :
    rectSupNorm Bν (dnu Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η)) =
      rectSupNorm Bν (fun ξ η ↦ dnu Bν β₁ ξ η - dnu Bν β₂ ξ η) :=
  rectSupNorm_congr fun x hx ν hν ↦ dnu_sub (h₁ x hx ν hν) (h₂ x hx ν hν)

/-- Rewrites `rectSupNorm Bν (dxnu Bν (β₁ - β₂))` in terms of `dxnu Bν β₁ - dxnu Bν β₂`. -/
lemma rectSupNorm_dxnu_sub_eq {Bν : ℝ} {β₁ β₂ : ℝ → ℝ → ℝ}
    (hx₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      DifferentiableWithinAt ℝ (fun r ↦ β₁ r ν) (Icc (0 : ℝ) 1) x)
    (hx₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      DifferentiableWithinAt ℝ (fun r ↦ β₂ r ν) (Icc (0 : ℝ) 1) x)
    (hxν₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      DifferentiableWithinAt ℝ (fun η ↦ dx β₁ x η) (Icc (-Bν) Bν) ν)
    (hxν₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      DifferentiableWithinAt ℝ (fun η ↦ dx β₂ x η) (Icc (-Bν) Bν) ν) :
    rectSupNorm Bν (dxnu Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η)) =
      rectSupNorm Bν (fun ξ η ↦ dxnu Bν β₁ ξ η - dxnu Bν β₂ ξ η) :=
  rectSupNorm_congr fun x hx ν hν ↦ dxnu_sub hν (fun η hη ↦ hx₁ x hx η hη)
    (fun η hη ↦ hx₂ x hx η hη) (hxν₁ x hx ν hν) (hxν₂ x hx ν hν)

/-- Rewrites `gainHNorm Bν (β₁ - β₂)` into the sum of componentwise `rectSupNorm` differences
when `β₁, β₂` have rectangular $C^{1,1}$ regularity. -/
lemma gainHNorm_sub_eq {Bν : ℝ} {β₁ β₂ : ℝ → ℝ → ℝ}
    (h₁ : HasRectC11Regularity Bν β₁) (h₂ : HasRectC11Regularity Bν β₂) :
    gainHNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η) =
      rectSupNorm Bν (fun ξ η ↦ β₁ ξ η - β₂ ξ η) +
      rectSupNorm Bν (fun ξ η ↦ dnu Bν β₁ ξ η - dnu Bν β₂ ξ η) +
      rectSupNorm Bν (fun ξ η ↦ dx β₁ ξ η - dx β₂ ξ η) +
      rectSupNorm Bν (fun ξ η ↦ dxnu Bν β₁ ξ η - dxnu Bν β₂ ξ η) := by
  rw [gainHNorm_def,
    rectSupNorm_dnu_sub_eq
      (fun x hx ν hν ↦ (h₁.2.2.2.2.2.1 x hx ν hν).differentiableWithinAt)
      (fun x hx ν hν ↦ (h₂.2.2.2.2.2.1 x hx ν hν).differentiableWithinAt),
    rectSupNorm_dx_sub_eq
      (fun x hx ν hν ↦ (h₁.2.2.2.2.1 x hx ν hν).differentiableWithinAt)
      (fun x hx ν hν ↦ (h₂.2.2.2.2.1 x hx ν hν).differentiableWithinAt),
    rectSupNorm_dxnu_sub_eq
      (fun x hx ν hν ↦ (h₁.2.2.2.2.1 x hx ν hν).differentiableWithinAt)
      (fun x hx ν hν ↦ (h₂.2.2.2.2.1 x hx ν hν).differentiableWithinAt)
      (fun x hx ν hν ↦ (h₁.2.2.2.2.2.2 x hx ν hν).differentiableWithinAt)
      (fun x hx ν hν ↦ (h₂.2.2.2.2.2.2 x hx ν hν).differentiableWithinAt)]

lemma intervalIntegrable_conv {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hx : x ∈ Icc (0 : ℝ) 1) : IntervalIntegrable (fun y ↦ a (x - y) * b y) volume 0 x :=
  ((ha.comp (continuous_sub_left x).continuousOn fun _ hy ↦
    sub_mem_Icc hx (uIcc_of_le hx.1 ▸ hy)).mul
    (hb.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx))).intervalIntegrable

lemma abs_conv_le_integral {a b B : ℝ → ℝ} {x A : ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hB : ContinuousOn B (Icc (0 : ℝ) 1)) (ha_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |a ξ| ≤ A)
    (hb_bd : ∀ y ∈ Icc (0 : ℝ) 1, |b y| ≤ B y) (hx : x ∈ Icc (0 : ℝ) 1) :
    |∫ y in (0 : ℝ)..x, a (x - y) * b y| ≤ ∫ y in (0 : ℝ)..x, A * B y := by
  have hA : 0 ≤ A := (abs_nonneg (a 0)).trans (ha_bd 0 ⟨le_rfl, zero_le_one⟩)
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
  refine intervalIntegral.integral_mono_on hx.1 (intervalIntegrable_conv ha hb hx).norm
    (((continuousOn_const.mul hB).mono
      (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable) fun y hy ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (ha_bd _ (sub_mem_Icc hx hy)) (hb_bd y ⟨hy.1, hy.2.trans hx.2⟩)
    (abs_nonneg _) hA

lemma abs_conv_le_one {a b : ℝ → ℝ} {x A B : ℝ}
    (ha_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |a ξ| ≤ A) (hb_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |b ξ| ≤ B)
    (hx : x ∈ Icc (0 : ℝ) 1) : |∫ y in (0 : ℝ)..x, a (x - y) * b y| ≤ A * B := by
  have hA : 0 ≤ A := (abs_nonneg (a 0)).trans (ha_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hB : 0 ≤ B := (abs_nonneg (b 0)).trans (hb_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
    (f := fun y ↦ a (x - y) * b y) (C := A * B) fun y hy ↦ by
      have hy_icc : y ∈ Icc (0 : ℝ) x := uIcc_of_le hx.1 ▸ uIoc_subset_uIcc hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ha_bd _ (sub_mem_Icc hx hy_icc))
        (hb_bd y ⟨hy_icc.1, hy_icc.2.trans hx.2⟩) (abs_nonneg _) hA
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hbnd
  exact hbnd.trans (mul_le_of_le_one_right (mul_nonneg hA hB) hx.2)

lemma abs_conv_sub_conv_le {a₁ a₂ b₁ b₂ : ℝ → ℝ} {x A₁ Ad B₂ Bd : ℝ}
    (ha₁ : ContinuousOn a₁ (Icc (0 : ℝ) 1)) (ha₂ : ContinuousOn a₂ (Icc (0 : ℝ) 1))
    (hb₁ : ContinuousOn b₁ (Icc (0 : ℝ) 1)) (hb₂ : ContinuousOn b₂ (Icc (0 : ℝ) 1))
    (ha₁_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |a₁ ξ| ≤ A₁)
    (had_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |a₁ ξ - a₂ ξ| ≤ Ad)
    (hb₂_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |b₂ ξ| ≤ B₂)
    (hbd_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |b₁ ξ - b₂ ξ| ≤ Bd) (hx : x ∈ Icc (0 : ℝ) 1) :
    |(∫ y in (0 : ℝ)..x, a₁ (x - y) * b₁ y) - (∫ y in (0 : ℝ)..x, a₂ (x - y) * b₂ y)| ≤
      A₁ * Bd + Ad * B₂ := by
  have hadd := intervalIntegral.integral_add (intervalIntegrable_conv ha₁ (hb₁.sub hb₂) hx)
    (intervalIntegrable_conv (ha₁.sub ha₂) hb₂ hx)
  dsimp only [Pi.sub_apply] at hadd
  have hsub : (∫ y in (0 : ℝ)..x, a₁ (x - y) * b₁ y) - (∫ y in (0 : ℝ)..x, a₂ (x - y) * b₂ y) =
      (∫ y in (0 : ℝ)..x, a₁ (x - y) * (b₁ y - b₂ y)) +
      ∫ y in (0 : ℝ)..x, (a₁ (x - y) - a₂ (x - y)) * b₂ y := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_conv ha₁ hb₁ hx)
      (intervalIntegrable_conv ha₂ hb₂ hx), ← hadd]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hsub]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_conv_le_one ha₁_bd hbd_bd hx) (abs_conv_le_one had_bd hb₂_bd hx))

lemma volterraOp_kernelCLM_eq (β : ℝ → ℝ → ℝ) (ν : ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    volterraOp (kernelCLM β ν) 0 u x = ∫ y in (0 : ℝ)..x, β (x - y) ν * u y := by
  rw [volterraOp_apply]
  exact intervalIntegral.integral_congr fun y hy ↦ by
    rw [uIcc_of_le hx] at hy; simp [kernelCLM_apply, max_eq_right (sub_nonneg.2 hy.2)]

lemma abs_le_exp_of_volterra_eq {a f u : ℝ → ℝ} {M C t : ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hu : ContinuousOn u (Icc (0 : ℝ) 1))
    (hsol : ∀ x ∈ Icc (0 : ℝ) 1, u x = f x + ∫ y in (0 : ℝ)..x, a (x - y) * u y)
    (ha_bd : ∀ x ∈ Icc (0 : ℝ) 1, |a x| ≤ M)
    (ht : t ∈ Icc (0 : ℝ) 1) (hf_bd : ∀ s ∈ Icc (0 : ℝ) t, |f s| ≤ C) :
    |u t| ≤ C * Real.exp (M * t) := by
  let β : ℝ → ℝ → ℝ := fun ξ _ ↦ a ξ
  have hK := kernelCLM_continuousOn (Bν := (0 : ℝ)) (β := β) (ν := (0 : ℝ))
    (ha.comp continuous_fst.continuousOn fun _ (hp : _ ∈ domainRect 0) ↦ hp.1) (by simp)
  have hKM : ∀ t' ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖kernelCLM β 0 t' s'‖ ≤ M :=
    fun t' ht' s' hs' ↦ by rw [kernelCLM_norm]; exact ha_bd _ (max_zero_sub_mem_Icc ht' hs')
  have hV : IsVolterraSecondKindSolutionOn (kernelCLM β 0) 0 1 f u :=
    ⟨hu, fun x hx ↦ by rw [volterraOp_kernelCLM_eq β 0 u hx.1]; linarith [hsol x hx]⟩
  simpa [Real.norm_eq_abs, sub_zero] using hV.norm_le_exp hK hKM hf ht
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hf_bd s hs)

lemma abs_sub_le_exp_of_volterra_eq {a₁ a₂ f₁ f₂ u₁ u₂ : ℝ → ℝ} {M C t : ℝ}
    (ha₁ : ContinuousOn a₁ (Icc (0 : ℝ) 1)) (ha₂ : ContinuousOn a₂ (Icc (0 : ℝ) 1))
    (hf₁ : ContinuousOn f₁ (Icc (0 : ℝ) 1)) (hf₂ : ContinuousOn f₂ (Icc (0 : ℝ) 1))
    (hu₁ : ContinuousOn u₁ (Icc (0 : ℝ) 1)) (hu₂ : ContinuousOn u₂ (Icc (0 : ℝ) 1))
    (hsol₁ : ∀ x ∈ Icc (0 : ℝ) 1, u₁ x = f₁ x + ∫ y in (0 : ℝ)..x, a₁ (x - y) * u₁ y)
    (hsol₂ : ∀ x ∈ Icc (0 : ℝ) 1, u₂ x = f₂ x + ∫ y in (0 : ℝ)..x, a₂ (x - y) * u₂ y)
    (ha₁_bd : ∀ x ∈ Icc (0 : ℝ) 1, |a₁ x| ≤ M) (ht : t ∈ Icc (0 : ℝ) 1)
    (hE_bd : ∀ s ∈ Icc (0 : ℝ) t,
      |(f₁ s - f₂ s) + ∫ y in (0 : ℝ)..s, (a₁ (s - y) - a₂ (s - y)) * u₂ y| ≤ C) :
    |u₁ t - u₂ t| ≤ C * Real.exp (M * t) := by
  refine abs_le_exp_of_volterra_eq ha₁ ((hf₁.sub hf₂).add (continuousOn_conv_Icc (ha₁.sub ha₂)
    hu₂)) (hu₁.sub hu₂) (fun x hx ↦ ?_) ha₁_bd ht hE_bd
  have hsub1 : (∫ y in (0 : ℝ)..x, (a₁ (x - y) - a₂ (x - y)) * u₂ y) =
      (∫ y in (0 : ℝ)..x, a₁ (x - y) * u₂ y) - ∫ y in (0 : ℝ)..x, a₂ (x - y) * u₂ y := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_conv ha₁ hu₂ hx)
      (intervalIntegrable_conv ha₂ hu₂ hx)]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hsub2 : (∫ y in (0 : ℝ)..x, a₁ (x - y) * (u₁ y - u₂ y)) =
      (∫ y in (0 : ℝ)..x, a₁ (x - y) * u₁ y) - ∫ y in (0 : ℝ)..x, a₁ (x - y) * u₂ y := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_conv ha₁ hu₁ hx)
      (intervalIntegrable_conv ha₁ hu₂ hx)]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  dsimp only [Pi.add_apply, Pi.sub_apply]; rw [hsub1, hsub2]; linarith [hsol₁ x hx, hsol₂ x hx]

/-- Joint continuity on `[0, 1] × [-Bν, Bν]` of the parametric Volterra Neumann solution
`volterraNeumannSolution (kernelCLM β ν) 0 (fun ξ ↦ f ξ ν) x`. -/
lemma continuousOn_volterraNeumannSolution_param {Bν : ℝ} {β f : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) (domainRect Bν))
    (hf : ContinuousOn (Function.uncurry f) (domainRect Bν)) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        MeasureTheory.volterraNeumannSolution (kernelCLM β p.2) 0 (fun ξ ↦ f ξ p.2) p.1)
      (domainRect Bν) := by
  let u : ℝ → ℝ → ℝ := fun x ν ↦
    MeasureTheory.volterraNeumannSolution (kernelCLM β ν) 0 (fun ξ ↦ f ξ ν) x
  rcases lt_or_ge Bν 0 with hBν | hBν
  · rw [domainRect_eq_empty_of_neg hBν]; exact continuousOn_empty _
  · have hcomp : IsCompact (domainRect Bν) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Bβ, hBβ⟩ := hcomp.exists_bound_of_continuousOn hβ
    obtain ⟨Cf, hCf⟩ := hcomp.exists_bound_of_continuousOn hf
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ domainRect Bν := by simp [domainRect_def, hBν]
    have hBβ0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ (0, 0) h00)
    have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf (0, 0) h00)
    have hsol : ∀ ν ∈ Icc (-Bν) Bν,
        IsVolterraSecondKindSolutionOn (kernelCLM β ν) 0 1 (fun ξ ↦ f ξ ν) (fun ξ ↦ u ξ ν) :=
      fun ν hν ↦ isVolterraSecondKindSolutionOn_volterraNeumannSolution zero_le_one
        (kernelCLM_continuousOn hβ hν) (slice_left_continuousOn hf hν)
    have hsol_eq : ∀ ν ∈ Icc (-Bν) Bν, ∀ x ∈ Icc (0 : ℝ) 1,
        u x ν = f x ν + ∫ y in (0 : ℝ)..x, β (x - y) ν * u y ν := fun ν hν x hx ↦ by
      have heq := (hsol ν hν).2 x hx
      rw [volterraOp_kernelCLM_eq β ν (fun r ↦ u r ν) hx.1] at heq; linarith
    have hu_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν, |u x ν| ≤ Cf * Real.exp Bβ :=
      fun x hx ν hν ↦ (abs_le_exp_of_volterra_eq (slice_left_continuousOn hβ hν)
        (slice_left_continuousOn hf hν) (hsol ν hν).1 (hsol_eq ν hν)
        (fun _ hξ ↦ hBβ (_, ν) ⟨hξ, hν⟩) hx
        (fun s hs ↦ hCf (s, ν) ⟨⟨hs.1, hs.2.trans hx.2⟩, hν⟩)).trans
        (mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ0 hx) hCf0)
    rintro ⟨x₀, ν₀⟩ ⟨hx₀, hν₀⟩; rw [Metric.continuousWithinAt_iff]; intro ε hε
    let M : ℝ := (1 + Cf * Real.exp Bβ) * Real.exp Bβ + 1
    let η : ℝ := ε / (2 * M)
    have hM0 : 0 < M := by positivity
    have hη0 : 0 < η := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous hβ) η hη0
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous hf) η hη0
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousWithinAt_iff.mp
      ((hsol ν₀ hν₀).1 x₀ hx₀) (ε / 2) (half_pos hε)
    refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos, ?_⟩
    rintro ⟨x, ν⟩ ⟨hx, hν⟩ hdist
    have hν_dist : dist ν₀ ν < min δ₁ δ₂ := by
      rw [Prod.dist_eq, dist_comm x x₀, dist_comm ν ν₀] at hdist
      exact (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hx₃ : dist x x₀ < δ₃ := by
      rw [Prod.dist_eq] at hdist
      exact (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have hE_bd : ∀ s ∈ Icc (0 : ℝ) x,
        |(f s ν₀ - f s ν) + ∫ y in (0 : ℝ)..s, (β (s - y) ν₀ - β (s - y) ν) * u y ν| ≤
          η * (1 + Cf * Real.exp Bβ) := fun s hs ↦ by
      have h1 : |f s ν₀ - f s ν| ≤ η := Real.dist_eq _ _ ▸
        (hδ₂ (s, ν₀) ⟨⟨hs.1, hs.2.trans hx.2⟩, hν₀⟩ (s, ν) ⟨⟨hs.1, hs.2.trans hx.2⟩, hν⟩
          (by simpa [Prod.dist_eq] using hν_dist.trans_le (min_le_right _ _))).le
      have h2 := abs_conv_le_one (fun ξ hξ ↦ Real.dist_eq _ _ ▸
          (hδ₁ (ξ, ν₀) ⟨hξ, hν₀⟩ (ξ, ν) ⟨hξ, hν⟩
            (by simpa [Prod.dist_eq] using hν_dist.trans_le (min_le_left _ _))).le)
        (fun _ hξ ↦ hu_bd _ hξ ν hν) ⟨hs.1, hs.2.trans hx.2⟩
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hdiff_bd := abs_sub_le_exp_of_volterra_eq (slice_left_continuousOn hβ hν₀)
      (slice_left_continuousOn hβ hν) (slice_left_continuousOn hf hν₀)
      (slice_left_continuousOn hf hν) (hsol ν₀ hν₀).1 (hsol ν hν).1 (hsol_eq ν₀ hν₀)
      (hsol_eq ν hν) (fun _ hξ ↦ hBβ (_, ν₀) ⟨hξ, hν₀⟩) hx hE_bd
    have hdiff_lt : |u x ν - u x ν₀| < ε / 2 := by
      rw [abs_sub_comm] at hdiff_bd
      have h1 : η * (1 + Cf * Real.exp Bβ) * Real.exp (Bβ * x) ≤
          η * (1 + Cf * Real.exp Bβ) * Real.exp Bβ :=
        mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ0 hx) (mul_nonneg hη0.le (by positivity))
      have h2 : η * (1 + Cf * Real.exp Bβ) * Real.exp Bβ < η * M := by dsimp [M]; nlinarith [hη0]
      have h3 : η * M = ε / 2 := by dsimp [η]; field_simp
      linarith
    have hx_dist : |u x ν₀ - u x₀ ν₀| < ε / 2 := by simpa [Real.dist_eq] using hδ₃ hx hx₃
    change dist (u x ν) (u x₀ ν₀) < ε; rw [Real.dist_eq]
    calc |u x ν - u x₀ ν₀| = |(u x ν - u x ν₀) + (u x ν₀ - u x₀ ν₀)| := by ring_nf
      _ ≤ |u x ν - u x ν₀| + |u x ν₀ - u x₀ ν₀| := abs_add_le _ _
      _ < ε := by linarith

end ConvolutionAndRectCalculus

end Papers.arxiv_2401_02511
