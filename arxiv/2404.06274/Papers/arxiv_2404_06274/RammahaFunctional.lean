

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

public import Papers.arxiv_2404_06274.SpaceAntideriv

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rammaha Weighted Functional and Fubini Cone Estimate for 1D Wave Equations

This module develops Rammaha's weighted integral functional `rammahaFunctional`, its first two
derivatives on `[0, T)`, its inhomogeneous Duhamel decomposition (`\label{H''}`), and the
Fubini cone-switching lower bound (`\label{H''bound}`) from Section 3 of Yuki Haruyama and
Hiroyuki Takamura, *Blow-up of classical solutions of quasilinear wave equations in one space
dimension* (`main.tex`, `arXiv:2404.06274`).

## Main declarations

* `Papers.arxiv_2404_06274.rammahaFunctional`, `Papers.arxiv_2404_06274.rammahaFunctional_def`,
  `Papers.arxiv_2404_06274.rammahaFunctional_zero_time`,
  `Papers.arxiv_2404_06274.rammahaFunctionalDeriv`,
  `Papers.arxiv_2404_06274.rammahaFunctionalDeriv_def`,
  `Papers.arxiv_2404_06274.rammahaFunctionalDeriv_zero_time`,
  `Papers.arxiv_2404_06274.rammahaFunctionalDeriv2`,
  `Papers.arxiv_2404_06274.rammahaFunctionalDeriv2_def`,
  `Papers.arxiv_2404_06274.rammahaDuhamelTerm`, `Papers.arxiv_2404_06274.rammahaDuhamelTerm_def`,
  `Papers.arxiv_2404_06274.rammahaDuhamelTerm_eq_waveDuhamel`
* `Papers.arxiv_2404_06274.rammahaFunctional_calculus`,
  `Papers.arxiv_2404_06274.rammahaFunctional_nonneg`,
  `Papers.arxiv_2404_06274.rammahaFunctionalDeriv2_nonneg`
* `Papers.arxiv_2404_06274.continuous_intervalIntegral_shift`,
  `Papers.arxiv_2404_06274.continuous_dAlembert_antideriv`,
  `Papers.arxiv_2404_06274.rammahaFunctionalDeriv2_eq_dAlembert_add_rammahaDuhamel`,
  `Papers.arxiv_2404_06274.rammahaDuhamelTerm_lower_bound`,
  `Papers.arxiv_2404_06274.rammahaFunctionalDeriv2_lower_bound`

## Source correspondence

* `main.tex` (`arXiv:2404.06274`):
  - `\label{H}`, `\label{H''}`, `\label{F}`: `rammahaFunctional`, `rammahaFunctionalDeriv`,
    `rammahaFunctionalDeriv2`, `rammahaDuhamelTerm`,
    `rammahaFunctionalDeriv2_eq_dAlembert_add_rammahaDuhamel`
  - `\label{sigma_1}`, `\label{H''bound}`: `rammahaDuhamelTerm_lower_bound`,
    `rammahaFunctionalDeriv2_lower_bound`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_06274

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval intervalIntegral

/-! ### 1. Rammaha Weighted Functional, Derivatives, and Nonnegativity -/

section RammahaFunctional

/-- Rammaha's weighted integral functional `H(t)` (`\label{H}`). -/
def rammahaFunctional (v : ℝ → ℝ → ℝ) (σ σ₀ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (t - s) * ∫ x in (-s - σ)..(-s - σ₀), spaceAntideriv v x s

/-- Definitional unfolding of `rammahaFunctional`. -/
theorem rammahaFunctional_def (v : ℝ → ℝ → ℝ) (σ σ₀ t : ℝ) :
    rammahaFunctional v σ σ₀ t =
      ∫ s in (0 : ℝ)..t, (t - s) * ∫ x in (-s - σ)..(-s - σ₀), spaceAntideriv v x s := rfl

/-- At `t = 0`, `rammahaFunctional v σ σ₀ 0 = 0`. -/
@[simp]
theorem rammahaFunctional_zero_time (v : ℝ → ℝ → ℝ) (σ σ₀ : ℝ) :
    rammahaFunctional v σ σ₀ 0 = 0 := by
  simp [rammahaFunctional_def]

/-- First derivative `H'(t)` of `rammahaFunctional`. -/
def rammahaFunctionalDeriv (v : ℝ → ℝ → ℝ) (σ σ₀ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ x in (-s - σ)..(-s - σ₀), spaceAntideriv v x s

/-- Definitional unfolding of `rammahaFunctionalDeriv`. -/
theorem rammahaFunctionalDeriv_def (v : ℝ → ℝ → ℝ) (σ σ₀ t : ℝ) :
    rammahaFunctionalDeriv v σ σ₀ t =
      ∫ s in (0 : ℝ)..t, ∫ x in (-s - σ)..(-s - σ₀), spaceAntideriv v x s := rfl

/-- At `t = 0`, `rammahaFunctionalDeriv v σ σ₀ 0 = 0`. -/
@[simp]
theorem rammahaFunctionalDeriv_zero_time (v : ℝ → ℝ → ℝ) (σ σ₀ : ℝ) :
    rammahaFunctionalDeriv v σ σ₀ 0 = 0 := by
  simp [rammahaFunctionalDeriv_def]

/-- Second derivative `H''(t)` (`\label{H''}`) of `rammahaFunctional`. -/
def rammahaFunctionalDeriv2 (v : ℝ → ℝ → ℝ) (σ σ₀ t : ℝ) : ℝ :=
  ∫ x in (-t - σ)..(-t - σ₀), spaceAntideriv v x t

/-- Definitional unfolding of `rammahaFunctionalDeriv2`. -/
theorem rammahaFunctionalDeriv2_def (v : ℝ → ℝ → ℝ) (σ σ₀ t : ℝ) :
    rammahaFunctionalDeriv2 v σ σ₀ t =
      ∫ x in (-t - σ)..(-t - σ₀), spaceAntideriv v x t := rfl

/-- Integrated Duhamel forcing term `F(t)` (`\label{F}`). -/
def rammahaDuhamelTerm (w : ℝ → ℝ → ℝ) (σ σ₀ t : ℝ) : ℝ :=
  ∫ x in (-t - σ)..(-t - σ₀), ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), w s y

/-- Definitional unfolding of `rammahaDuhamelTerm`. -/
theorem rammahaDuhamelTerm_def (w : ℝ → ℝ → ℝ) (σ σ₀ t : ℝ) :
    rammahaDuhamelTerm w σ σ₀ t =
      ∫ x in (-t - σ)..(-t - σ₀),
        ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), w s y := rfl

/-- `rammahaDuhamelTerm` equals twice the spatial integral of `TauCeti.PDE.waveDuhamel`. -/
theorem rammahaDuhamelTerm_eq_waveDuhamel (w : ℝ → ℝ → ℝ) (σ σ₀ t : ℝ) :
    rammahaDuhamelTerm w σ σ₀ t =
      2 * ∫ x in (-t - σ)..(-t - σ₀), TauCeti.PDE.waveDuhamel w t x := by
  rw [rammahaDuhamelTerm_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [TauCeti.PDE.waveDuhamel_def, smul_eq_mul]
  ring

private lemma continuousOn_rammahaFunctionalDeriv2 {p A T σ σ₀ : ℝ} {v : ℝ → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hσ₀σ : σ₀ ≤ σ)
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0) :
    ContinuousOn (rammahaFunctionalDeriv2 v σ σ₀) (Set.Ico 0 T) := by
  have hu_cd := contDiffOn_spaceAntideriv hp hA hσ hv hf₀ hg₀
  intro t₀ ht₀
  let b : ℝ := (t₀ + T) / 2
  have ht₀_b : t₀ < b := by dsimp [b]; linarith [ht₀.2]
  have hb_T : b < T := by dsimp [b]; linarith [ht₀.2]
  have hb_nn : 0 ≤ b := ht₀.1.trans ht₀_b.le
  have hF : ContinuousOn (Function.uncurry (fun x s ↦ spaceAntideriv v x s))
      (Set.Icc (-b - σ) (-σ₀) ×ˢ Set.Icc 0 b) :=
    hu_cd.continuousOn.comp continuous_swap.continuousOn fun q hq ↦
      ⟨⟨hq.2.1, hq.2.2.trans_lt hb_T⟩, mem_univ q.1⟩
  have hr : ContinuousOn (fun s : ℝ ↦ -s - σ) (Set.Icc 0 b) :=
    continuousOn_id.neg.sub continuousOn_const
  have hs : ContinuousOn (fun s : ℝ ↦ -s - σ₀) (Set.Icc 0 b) :=
    continuousOn_id.neg.sub continuousOn_const
  have hr_mem : MapsTo (fun s : ℝ ↦ -s - σ) (Set.Icc 0 b) (Set.Icc (-b - σ) (-σ₀)) :=
    fun s hs_mem ↦ ⟨by linarith [hs_mem.2], by linarith [hs_mem.1, hσ₀σ]⟩
  have hs_mem : MapsTo (fun s : ℝ ↦ -s - σ₀) (Set.Icc 0 b) (Set.Icc (-b - σ) (-σ₀)) :=
    fun s hs_mem ↦ ⟨by linarith [hs_mem.2, hσ₀σ], by linarith [hs_mem.1]⟩
  have hcont_Icc : ContinuousOn (rammahaFunctionalDeriv2 v σ σ₀) (Set.Icc 0 b) :=
    (intervalIntegral.continuousOn_integral_of_continuousOn hF hr hs hr_mem hs_mem).congr
      fun t _ ↦ by rw [rammahaFunctionalDeriv2_def]
  have hmem : Set.Icc 0 b ∈ 𝓝[Set.Ico 0 T] t₀ := mem_nhdsWithin.mpr
    ⟨Set.Iio b, isOpen_Iio, ht₀_b, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1.le⟩⟩
  exact (hcont_Icc t₀ ⟨ht₀.1, ht₀_b.le⟩).mono_of_mem_nhdsWithin hmem

/-- Continuity and relative differentiability on `[0, T)` of `rammahaFunctional` and its first
two time derivatives. -/
theorem rammahaFunctional_calculus {p A T σ σ₀ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hσ₀σ : σ₀ ≤ σ)
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0) :
    ContinuousOn (rammahaFunctional v σ σ₀) (Set.Ico 0 T) ∧
      ContinuousOn (rammahaFunctionalDeriv v σ σ₀) (Set.Ico 0 T) ∧
      ContinuousOn (rammahaFunctionalDeriv2 v σ σ₀) (Set.Ico 0 T) ∧
      (∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt (rammahaFunctional v σ σ₀)
          (rammahaFunctionalDeriv v σ σ₀ t) (Set.Ico 0 T) t) ∧
      (∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt (rammahaFunctionalDeriv v σ σ₀)
          (rammahaFunctionalDeriv2 v σ σ₀ t) (Set.Ico 0 T) t) := by
  have hK_cont := continuousOn_rammahaFunctionalDeriv2 hp hA hσ hσ₀σ hv hf₀ hg₀
  let K : ℝ → ℝ := rammahaFunctionalDeriv2 v σ σ₀
  have hderiv1 : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (rammahaFunctional v σ σ₀)
        (rammahaFunctionalDeriv v σ σ₀ t) (Set.Ico 0 T) t := by
    intro t ht
    let b : ℝ := (t + T) / 2
    have htb : t < b := by dsimp [b]; linarith [ht.2]
    have hbT : b < T := by dsimp [b]; linarith [ht.2]
    have hb_nn : 0 ≤ b := ht.1.trans htb.le
    have hK_sub : ContinuousOn K (Set.Icc 0 b) :=
      hK_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hbT⟩
    have hF : ContinuousOn (Function.uncurry (fun s τ ↦ (τ - s) * K s))
        (Set.Icc 0 b ×ˢ Set.Icc 0 b) :=
      (continuousOn_snd.sub continuousOn_fst).mul (hK_sub.comp continuousOn_fst fun _ h ↦ h.1)
    have hFt : ContinuousOn (Function.uncurry (fun s _ : ℝ ↦ K s))
        (Set.Icc 0 b ×ˢ Set.Icc 0 b) :=
      hK_sub.comp continuousOn_fst fun _ h ↦ h.1
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      (F := fun s τ ↦ (τ - s) * K s) (Ft := fun s _ ↦ K s) (s := fun τ ↦ τ)
      hF hFt (fun s _ τ _ ↦ by
        simpa using (((hasDerivWithinAt_id τ (Set.Icc 0 b)).sub_const s).mul_const (K s)))
      ⟨le_rfl, hb_nn⟩ ⟨ht.1, htb.le⟩
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hτ) (hasDerivWithinAt_id t (Set.Icc 0 b))
    have hval : (t - t) * K t * 1 + ∫ s in (0 : ℝ)..t, K s = rammahaFunctionalDeriv v σ σ₀ t := by
      simp [rammahaFunctionalDeriv_def, K, rammahaFunctionalDeriv2_def]
    have hmem : Set.Icc 0 b ∈ 𝓝[Set.Ico 0 T] t := mem_nhdsWithin.mpr
      ⟨Set.Iio b, isOpen_Iio, htb, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1.le⟩⟩
    exact ((hleib.congr_deriv hval).congr (fun τ _ ↦ by
      simp [rammahaFunctional_def, K, rammahaFunctionalDeriv2_def])
      (by simp [rammahaFunctional_def, K, rammahaFunctionalDeriv2_def])).mono_of_mem_nhdsWithin
      hmem
  have hderiv2 : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (rammahaFunctionalDeriv v σ σ₀)
        (rammahaFunctionalDeriv2 v σ σ₀ t) (Set.Ico 0 T) t := by
    intro t ht
    let b : ℝ := (t + T) / 2
    have htb : t < b := by dsimp [b]; linarith [ht.2]
    have hbT : b < T := by dsimp [b]; linarith [ht.2]
    have hb_nn : 0 ≤ b := ht.1.trans htb.le
    have hK_sub : ContinuousOn K (Set.Icc 0 b) :=
      hK_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hbT⟩
    have hF : ContinuousOn (Function.uncurry (fun s _ : ℝ ↦ K s))
        (Set.Icc 0 b ×ˢ Set.Icc 0 b) :=
      hK_sub.comp continuousOn_fst fun _ h ↦ h.1
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      (F := fun s _ ↦ K s) (Ft := fun _ _ ↦ (0 : ℝ)) (s := fun τ ↦ τ)
      hF continuousOn_const (fun _ _ τ _ ↦ hasDerivWithinAt_const τ (Set.Icc 0 b) _)
      ⟨le_rfl, hb_nn⟩ ⟨ht.1, htb.le⟩
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hτ) (hasDerivWithinAt_id t (Set.Icc 0 b))
    have hval : K t * 1 + ∫ _ in (0 : ℝ)..t, (0 : ℝ) = K t := by simp
    have hmem : Set.Icc 0 b ∈ 𝓝[Set.Ico 0 T] t := mem_nhdsWithin.mpr
      ⟨Set.Iio b, isOpen_Iio, htb, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1.le⟩⟩
    exact ((hleib.congr_deriv hval).congr (fun τ _ ↦ by
      simp [rammahaFunctionalDeriv_def, K, rammahaFunctionalDeriv2_def])
      (by simp [rammahaFunctionalDeriv_def, K, rammahaFunctionalDeriv2_def])).mono_of_mem_nhdsWithin
      hmem
  exact ⟨fun t ht ↦ (hderiv1 t ht).continuousWithinAt,
    fun t ht ↦ (hderiv2 t ht).continuousWithinAt, hK_cont, hderiv1, hderiv2⟩

/-- Nonnegativity of `rammahaFunctionalDeriv2 v σ σ₀ t` on `[0, T)`. -/
theorem rammahaFunctionalDeriv2_nonneg {p T σ σ₀ ε : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hσ : 0 ≤ σ) (hσ₀σ : σ₀ ≤ σ) (hε : 0 ≤ ε)
    (hv : IsSpaceDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x))
    (hf : ∀ y : ℝ, σ < |y| → f y = 0) (hg : ∀ y : ℝ, σ < |y| → g y = 0)
    (hf_nn : ∀ y : ℝ, 0 ≤ f y) (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    0 ≤ rammahaFunctionalDeriv2 v σ σ₀ t := by
  rw [rammahaFunctionalDeriv2_def]
  exact intervalIntegral.integral_nonneg (by linarith [hσ₀σ]) fun x _ ↦
    spaceAntideriv_nonneg hp hT hσ hε hv hf hg hf_nn hg_nn ht x

/-- Nonnegativity of `rammahaFunctional v σ σ₀ t` on `[0, T)`. -/
theorem rammahaFunctional_nonneg {p T σ σ₀ ε : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hσ : 0 ≤ σ) (hσ₀σ : σ₀ ≤ σ) (hε : 0 ≤ ε)
    (hv : IsSpaceDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x))
    (hf : ∀ y : ℝ, σ < |y| → f y = 0) (hg : ∀ y : ℝ, σ < |y| → g y = 0)
    (hf_nn : ∀ y : ℝ, 0 ≤ f y) (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    0 ≤ rammahaFunctional v σ σ₀ t := by
  rw [rammahaFunctional_def]
  refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ mul_nonneg (by linarith [hs.2]) ?_
  simpa only [rammahaFunctionalDeriv2_def] using
    rammahaFunctionalDeriv2_nonneg hp hT hσ hσ₀σ hε hv hf hg hf_nn hg_nn
      ⟨hs.1, hs.2.trans_lt ht.2⟩

end RammahaFunctional

/-! ### 2. Duhamel Decomposition of `H''` and Fubini Estimate on `F` -/

section DuhamelAndFubini

private lemma continuousOn_param_integral {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b) {G : X → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (K ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ θ in a..b, G x θ) K := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same]; exact continuousOn_const
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hunif := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hG)
  obtain ⟨δ, hδ, hG_unif⟩ := hunif (ε / (2 * (b - a))) (div_pos hε (mul_pos two_pos hba))
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  have hint_x : IntervalIntegrable (G x) volume a b :=
    (hG.comp (continuousOn_const.prodMk continuousOn_id)
      fun θ hθ ↦ ⟨hx, Set.uIcc_of_le hlt.le ▸ hθ⟩).intervalIntegrable
  have hint_x₀ : IntervalIntegrable (G x₀) volume a b :=
    (hG.comp (continuousOn_const.prodMk continuousOn_id)
      fun θ hθ ↦ ⟨hx₀, Set.uIcc_of_le hlt.le ▸ hθ⟩).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_x hint_x₀]
  have hbound : ∀ θ ∈ Ι a b, ‖G x θ - G x₀ θ‖ ≤ ε / (2 * (b - a)) := fun θ hθ ↦ by
    have hθ_Icc : θ ∈ Set.Icc a b := Set.uIcc_of_le hlt.le ▸ Set.uIoc_subset_uIcc hθ
    have hdp : dist (x, θ) (x₀, θ) < δ := by
      simpa [Prod.dist_eq, dist_self] using hdist
    have hle : dist (Function.uncurry G (x, θ)) (Function.uncurry G (x₀, θ)) ≤
        ε / (2 * (b - a)) :=
      (hG_unif (x, θ) ⟨hx, hθ_Icc⟩ (x₀, θ) ⟨hx₀, hθ_Icc⟩ hdp).le
    simpa only [Function.uncurry_apply_pair, Real.dist_eq, ← Real.norm_eq_abs] using hle
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hnorm
  have hhalf : (ε / (2 * (b - a))) * |b - a| = ε / 2 := by
    rw [abs_of_pos hba]; field_simp [hba.ne']
  linarith

private lemma continuousOn_cone_inner {w : ℝ → ℝ → ℝ} {t σ σ₀ : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Set.Icc 0 t ×ˢ Set.Icc (-2 * t - σ) (-σ₀))) :
    ContinuousOn (Function.uncurry (fun x s ↦ ∫ y in (x - t + s)..(x + t - s), w s y))
      (Set.Icc (-t - σ) (-t - σ₀) ×ˢ Set.Icc 0 t) := by
  let K : Set (ℝ × ℝ) := Set.Icc (-t - σ) (-t - σ₀) ×ˢ Set.Icc 0 t
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let G : (ℝ × ℝ) → ℝ → ℝ := fun q θ ↦ w q.2 ((q.1 - t + q.2) + (2 * (t - q.2)) * θ)
  have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      (p.1.2, (p.1.1 - t + p.1.2) + (2 * (t - p.1.2)) * p.2)) :=
    continuous_fst.snd.prodMk
      (((continuous_fst.fst.sub continuous_const).add continuous_fst.snd).add
        ((continuous_const.mul (continuous_const.sub continuous_fst.snd)).mul continuous_snd))
  have hG : ContinuousOn (Function.uncurry G) (K ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hw.comp hmap.continuousOn ?_
    rintro ⟨⟨x, s⟩, θ⟩ ⟨⟨⟨hx1, hx2⟩, ⟨hs1, hs2⟩⟩, ⟨hθ1, hθ2⟩⟩
    have hts : 0 ≤ 2 * (t - s) := by linarith
    refine ⟨⟨hs1, hs2⟩, ⟨?_, ?_⟩⟩
    · have : 0 ≤ 2 * (t - s) * θ := mul_nonneg hts hθ1
      linarith
    · have : 2 * (t - s) * θ ≤ 2 * (t - s) * 1 := mul_le_mul_of_nonneg_left hθ2 hts
      linarith
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ (2 * (t - q.2)) * ∫ θ in (0 : ℝ)..1, G q θ) K :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)).mul
      (continuousOn_param_integral hK zero_le_one hG)
  refine hcont.congr ?_
  rintro ⟨x, s⟩ ⟨_, _⟩
  simp only [Function.uncurry_apply_pair]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul (f := w s)
    (2 * (t - s)) (x - t + s) (a := 0) (b := 1)
  rw [smul_eq_mul, mul_zero, add_zero, mul_one,
    show x - t + s + 2 * (t - s) = x + t - s by ring] at hcomp
  exact hcomp.symm

/-- Continuity of `x ↦ ∫ y in (x - t)..(x + t), φ y` for any continuous `φ : ℝ → ℝ`. -/
theorem continuous_intervalIntegral_shift (t : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun x ↦ ∫ y in (x - t)..(x + t), φ y := by
  have hprim : Continuous fun b ↦ ∫ y in (0 : ℝ)..b, φ y :=
    intervalIntegral.continuous_primitive (fun a b ↦ hφ.intervalIntegrable a b) 0
  have hsub : (fun x ↦ ∫ y in (x - t)..(x + t), φ y) =
      fun x ↦ (∫ y in (0 : ℝ)..(x + t), φ y) - ∫ y in (0 : ℝ)..(x - t), φ y := by
    ext x
    rw [intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable 0 (x + t))
      (hφ.intervalIntegrable 0 (x - t))]
  rw [hsub]
  exact (hprim.comp (continuous_id.add continuous_const)).sub
    (hprim.comp (continuous_id.sub continuous_const))

/-- Continuity of `x ↦ dAlembert (∫_{-σ}^· ε f) (∫_{-σ}^· ε g) t x` for continuous `f, g`. -/
theorem continuous_dAlembert_antideriv {ε σ t : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ TauCeti.PDE.dAlembert
      (fun y ↦ ∫ z in (-σ)..y, ε * f z) (fun y ↦ ∫ z in (-σ)..y, ε * g z) t x := by
  have hu0 : Continuous fun y ↦ ∫ z in (-σ)..y, ε * f z :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_const.mul hf).intervalIntegrable a b) (-σ)
  have hu1 : Continuous fun y ↦ ∫ z in (-σ)..y, ε * g z :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_const.mul hg).intervalIntegrable a b) (-σ)
  have hint := continuous_intervalIntegral_shift t hu1
  simp only [TauCeti.PDE.dAlembert_def, smul_eq_mul]
  exact (continuous_const.mul ((hu0.comp (continuous_id.add continuous_const)).add
    (hu0.comp (continuous_id.sub continuous_const)))).add (continuous_const.mul hint)

/-- Duhamel decomposition of `rammahaFunctionalDeriv2` (`\label{H''}`). -/
theorem rammahaFunctionalDeriv2_eq_dAlembert_add_rammahaDuhamel
    {p T σ σ₀ ε : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hσ : 0 ≤ σ) (hσ₀σ : σ₀ ≤ σ)
    (hv : IsSpaceDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x))
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : ∀ y : ℝ, σ < |y| → f y = 0) (hg : ∀ y : ℝ, σ < |y| → g y = 0)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    rammahaFunctionalDeriv2 v σ σ₀ t =
      (∫ x in (-t - σ)..(-t - σ₀),
        TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ)..y, ε * f z)
          (fun y ↦ ∫ z in (-σ)..y, ε * g z) t x) +
        (1 / 2 : ℝ) *
          rammahaDuhamelTerm (fun s y ↦ |deriv (fun z ↦ v z s) y| ^ p) σ σ₀ t := by
  let w : ℝ → ℝ → ℝ := fun s y ↦ |deriv (fun z ↦ v z s) y| ^ p
  have hcongr : rammahaFunctionalDeriv2 v σ σ₀ t =
      ∫ x in (-t - σ)..(-t - σ₀),
        (TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ)..y, ε * f z)
          (fun y ↦ ∫ z in (-σ)..y, ε * g z) t x + TauCeti.PDE.waveDuhamel w t x) := by
    rw [rammahaFunctionalDeriv2_def]
    exact intervalIntegral.integral_congr fun x _ ↦
      spaceAntideriv_eq_dAlembert_add_waveDuhamel hp hT hσ hv hf hg ht x
  have hd_int : IntervalIntegrable (fun x ↦
      TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ)..y, ε * f z)
        (fun y ↦ ∫ z in (-σ)..y, ε * g z) t x) volume (-t - σ) (-t - σ₀) :=
    (continuous_dAlembert_antideriv hf_cont hg_cont).intervalIntegrable _ _
  have hw_cont : ContinuousOn (Function.uncurry w)
      (Set.Icc 0 t ×ˢ Set.Icc (-2 * t - σ) (-σ₀)) := by
    have hp_pos : 0 < p := zero_lt_one.trans hp
    exact ((hv.continuousOn_deriv_space.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le).mono
      fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans_lt ht.2⟩, mem_univ _⟩
  have hinner_cont := continuousOn_cone_inner hw_cont
  have houter_cont : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..t,
      ∫ y in (x - t + s)..(x + t - s), w s y) (Set.Icc (-t - σ) (-t - σ₀)) :=
    continuousOn_param_integral isCompact_Icc ht.1 hinner_cont
  have hduh_cont : ContinuousOn (fun x ↦ TauCeti.PDE.waveDuhamel w t x)
      (Set.Icc (-t - σ) (-t - σ₀)) := by
    have hmul : ContinuousOn (fun x ↦ (2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..t,
        ∫ y in (x - t + s)..(x + t - s), w s y) (Set.Icc (-t - σ) (-t - σ₀)) :=
      continuousOn_const.mul houter_cont
    refine hmul.congr fun x _ ↦ ?_
    rw [TauCeti.PDE.waveDuhamel_def, smul_eq_mul]
  have hw_int : IntervalIntegrable (fun x ↦ TauCeti.PDE.waveDuhamel w t x)
      volume (-t - σ) (-t - σ₀) :=
    hduh_cont.intervalIntegrable_of_Icc (by linarith [hσ₀σ])
  rw [hcongr, intervalIntegral.integral_add hd_int hw_int, rammahaDuhamelTerm_eq_waveDuhamel]
  ring

private lemma setIntegral_eq_rect_indicator {A B : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hAB : A ⊆ B) (g : ℝ × ℝ → ℝ) :
    ∫ q in A, g q = ∫ q in B, A.indicator g q := by
  rw [setIntegral_indicator hA, Set.inter_eq_self_of_subset_right hAB]

private lemma setIntegral_subrect_symm_x {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ → ℝ}
    {R₁ R₂ : Set ℝ} (hab : a ≤ b) (hR₂ : Set.Icc a b ⊆ R₂)
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hsub : ∀ y ∈ Set.Icc a b, lo y ≤ hi y ∧ Set.Icc (lo y) (hi y) ⊆ R₁)
    (hg_int : IntegrableOn (fun q : ℝ × ℝ ↦ g q.2) (R₁ ×ˢ R₂) volume) :
    ∫ q in {q : ℝ × ℝ | q.2 ∈ Set.Icc a b ∧ q.1 ∈ Set.Icc (lo q.2) (hi q.2)}, g q.2 =
      ∫ y in a..b, (hi y - lo y) * g y := by
  let K : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Set.Icc a b ∧ q.1 ∈ Set.Icc (lo q.2) (hi q.2)}
  have hK_meas : MeasurableSet K :=
    (measurableSet_Icc.preimage measurable_snd).inter
      ((measurableSet_le (hlo.measurable.comp measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst (hhi.measurable.comp measurable_snd)))
  have hK_sub : K ⊆ R₁ ×ˢ R₂ := fun ⟨x, y⟩ ⟨hy, hx⟩ ↦ ⟨(hsub y hy).2 hx, hR₂ hy⟩
  have hint : Integrable (K.indicator (fun q : ℝ × ℝ ↦ g q.2))
      ((volume.restrict R₁).prod (volume.restrict R₂)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hg_int.indicator hK_meas
  rw [setIntegral_eq_rect_indicator hK_meas hK_sub, Measure.volume_eq_prod,
    ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint]
  have hind_y : (fun y ↦ ∫ x in R₁, K.indicator (fun q : ℝ × ℝ ↦ g q.2) (x, y)) =
      (Set.Icc a b).indicator (fun y ↦ ∫ x in R₁, K.indicator (fun q : ℝ × ℝ ↦ g q.2) (x, y)) := by
    ext y
    by_cases hy : y ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hzero : (fun x ↦ K.indicator (fun q : ℝ × ℝ ↦ g q.2) (x, y)) = 0 := by
        ext x; exact Set.indicator_of_notMem (show (x, y) ∉ K from fun h ↦ hy h.1) _
      simp [hzero]
  conv_lhs =>
    rw [hind_y, setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hR₂,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hab] at hy
  have hind_x : (fun x ↦ K.indicator (fun q : ℝ × ℝ ↦ g q.2) (x, y)) =
      (Set.Icc (lo y) (hi y)).indicator (fun _ ↦ g y) := by
    ext x
    by_cases hx : x ∈ Set.Icc (lo y) (hi y)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (x, y) ∈ K from ⟨hy, hx⟩)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show (x, y) ∉ K from fun h ↦ hx h.2)]
  rw [hind_x, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right (hsub y hy).2, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hsub y hy).1, intervalIntegral.integral_const, smul_eq_mul]

private lemma inner_duhamel_cone_ge_late {g : ℝ → ℝ} {t s σ σ₀ : ℝ}
    (hσ₀σ : σ₀ < σ) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht_ge : (σ - σ₀) / 2 ≤ t) (hs_gt : t - (σ - σ₀) / 2 < s)
    (hg_cont : ContinuousOn g (Set.Icc (-2 * t + s - σ) (-s - σ₀)))
    (hg_nn : ∀ y ∈ Set.Icc (-2 * t + s - σ) (-s - σ₀), 0 ≤ g y)
    (hg_int : IntegrableOn (fun q : ℝ × ℝ ↦ g q.2)
      (Set.Icc (-t - σ) (-t - σ₀) ×ˢ Set.Icc (-2 * t + s - σ) (-s - σ₀)) volume) :
    ((t - s) / t) * ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * g y ≤
      ∫ q in {q : ℝ × ℝ | q.1 ∈ Set.Icc (-t - σ) (-t - σ₀) ∧
        q.2 ∈ Set.Icc (q.1 - t + s) (q.1 + t - s)}, g q.2 := by
  let R₁ : Set ℝ := Set.Icc (-t - σ) (-t - σ₀)
  let R₂ : Set ℝ := Set.Icc (-2 * t + s - σ) (-s - σ₀)
  let K_out : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ R₁ ∧ q.2 ∈ Set.Icc (q.1 - t + s) (q.1 + t - s)}
  have hK_out_meas : MeasurableSet K_out :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le ((measurable_fst.sub_const t).add_const s) measurable_snd).inter
        (measurableSet_le measurable_snd ((measurable_fst.add_const t).sub_const s)))
  have hK_out_sub : K_out ⊆ R₁ ×ˢ R₂ := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩; exact ⟨⟨hx1, hx2⟩, ⟨by linarith, by linarith⟩⟩
  have hR₂_sub : Set.Icc (-s - σ) (-s - σ₀) ⊆ R₂ := fun y hy ↦ ⟨by linarith [hy.1, hst], hy.2⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (sub_pos.mpr hσ₀σ) two_pos) ht_ge
  have hm_ge : -s - σ ≤ -2 * t + s - σ₀ := by linarith
  have hm_le : -2 * t + s - σ₀ ≤ -s - σ₀ := by linarith
  let K₂ : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.2 ∈ Set.Icc (-s - σ) (-2 * t + s - σ₀) ∧
      q.1 ∈ Set.Icc (q.2 - t + s) (q.2 + t - s)}
  let K₃ : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.2 ∈ Set.Icc (-2 * t + s - σ₀) (-s - σ₀) ∧
      q.1 ∈ Set.Icc (q.2 - t + s) (-t - σ₀)}
  have hK₃_meas : MeasurableSet K₃ :=
    (measurableSet_Icc.preimage measurable_snd).inter
      ((measurableSet_le ((measurable_snd.sub_const t).add_const s) measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  have hK₂_sub : K₂ ⊆ K_out := by
    rintro ⟨x, y⟩ ⟨⟨hy1, hy2⟩, ⟨hx1, hx2⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hK₃_sub : K₃ ⊆ K_out := by
    rintro ⟨x, y⟩ ⟨⟨hy1, hy2⟩, ⟨hx1, hx2⟩⟩; refine ⟨⟨by linarith, hx2⟩, ⟨by linarith, by linarith⟩⟩
  have hK₂_eq : ∫ q in K₂, g q.2 =
      ∫ y in (-s - σ)..(-2 * t + s - σ₀), (2 * (t - s)) * g y := by
    have heq := setIntegral_subrect_symm_x (R₁ := R₁) (R₂ := R₂) (g := g)
      (lo := fun y ↦ y - t + s) (hi := fun y ↦ y + t - s) hm_ge
      (fun y hy ↦ hR₂_sub ⟨hy.1, hy.2.trans hm_le⟩)
      ((continuous_id.sub continuous_const).add continuous_const)
      ((continuous_id.add continuous_const).sub continuous_const)
      (fun y hy ↦ ⟨by linarith, fun x hx ↦ ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩⟩)
      hg_int
    exact heq.trans (intervalIntegral.integral_congr fun y _ ↦ by ring)
  have hK₃_eq : ∫ q in K₃, g q.2 =
      ∫ y in (-2 * t + s - σ₀)..(-s - σ₀), (-s - σ₀ - y) * g y := by
    have heq := setIntegral_subrect_symm_x (R₁ := R₁) (R₂ := R₂) (g := g)
      (lo := fun y ↦ y - t + s) (hi := fun _ ↦ -t - σ₀) hm_le
      (fun y hy ↦ hR₂_sub ⟨hm_ge.trans hy.1, hy.2⟩)
      ((continuous_id.sub continuous_const).add continuous_const) continuous_const
      (fun y hy ↦ ⟨by linarith [hy.2],
        fun x hx ↦ ⟨by linarith [hy.1, hx.1], hx.2⟩⟩) hg_int
    exact heq.trans (intervalIntegral.integral_congr fun y _ ↦ by ring)
  have hunion_le : (∫ q in K₂, g q.2) + (∫ q in K₃, g q.2) ≤ ∫ q in K_out, g q.2 := by
    have hdisj : AEDisjoint volume K₂ K₃ := by
      rw [AEDisjoint]
      have hsub : K₂ ∩ K₃ ⊆ {q : ℝ × ℝ | q.2 = -2 * t + s - σ₀} := fun q hq ↦
        le_antisymm hq.1.1.2 hq.2.1.1
      have hnull : volume {q : ℝ × ℝ | q.2 = -2 * t + s - σ₀} = 0 := by
        have hpre : {q : ℝ × ℝ | q.2 = -2 * t + s - σ₀} = Set.univ ×ˢ {-2 * t + s - σ₀} := by
          ext q; simp
        rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
      exact measure_mono_null hsub hnull
    have hunion_eq := setIntegral_union₀ hdisj hK₃_meas.nullMeasurableSet
      (hg_int.mono_set (hK₂_sub.trans hK_out_sub)) (hg_int.mono_set (hK₃_sub.trans hK_out_sub))
    have hmono : ∫ q in K₂ ∪ K₃, g q.2 ≤ ∫ q in K_out, g q.2 := by
      refine setIntegral_mono_set (hg_int.mono_set hK_out_sub) ?_
        (Eventually.of_forall (Set.union_subset hK₂_sub hK₃_sub))
      rw [EventuallyLE, ae_restrict_iff' hK_out_meas]
      exact Eventually.of_forall fun ⟨x, y⟩ hq ↦ hg_nn y (hK_out_sub hq).2
    linarith
  have hK₂_ge : ((t - s) / t) * ∫ y in (-s - σ)..(-2 * t + s - σ₀), (-s - σ₀ - y) * g y ≤
      ∫ q in K₂, g q.2 := by
    have hg_sub : ContinuousOn g (Set.Icc (-s - σ) (-2 * t + s - σ₀)) :=
      hg_cont.mono (fun y hy ↦ hR₂_sub ⟨hy.1, hy.2.trans hm_le⟩)
    have hint_l : IntervalIntegrable
        (fun y ↦ ((t - s) / t) * ((-s - σ₀ - y) * g y)) volume (-s - σ) (-2 * t + s - σ₀) :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul
        hg_sub)).intervalIntegrable_of_Icc hm_ge
    have hint_r : IntervalIntegrable
        (fun y ↦ (2 * (t - s)) * g y) volume (-s - σ) (-2 * t + s - σ₀) :=
      (continuousOn_const.mul hg_sub).intervalIntegrable_of_Icc hm_ge
    rw [hK₂_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hm_ge hint_l hint_r fun y hy ↦ ?_
    have hy_bd : -s - σ₀ - y ≤ 2 * t := by linarith [hy.1, ht_ge]
    have hcoeff : ((t - s) / t) * (-s - σ₀ - y) ≤ 2 * (t - s) := by
      calc ((t - s) / t) * (-s - σ₀ - y)
          ≤ ((t - s) / t) * (2 * t) :=
            mul_le_mul_of_nonneg_left hy_bd (div_nonneg (by linarith) ht_pos.le)
        _ = 2 * (t - s) := by field_simp [ht_pos.ne']
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff (hg_nn y (hR₂_sub ⟨hy.1, hy.2.trans hm_le⟩))
  have hK₃_ge : ((t - s) / t) * ∫ y in (-2 * t + s - σ₀)..(-s - σ₀), (-s - σ₀ - y) * g y ≤
      ∫ q in K₃, g q.2 := by
    rw [hK₃_eq]
    have hfrac_le : (t - s) / t ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
    have hint_nn : 0 ≤ ∫ y in (-2 * t + s - σ₀)..(-s - σ₀), (-s - σ₀ - y) * g y :=
      intervalIntegral.integral_nonneg hm_le fun y hy ↦
        mul_nonneg (by linarith [hy.2]) (hg_nn y (hR₂_sub ⟨hm_ge.trans hy.1, hy.2⟩))
    exact mul_le_of_le_one_left hint_nn hfrac_le
  have hsplit : ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * g y =
      (∫ y in (-s - σ)..(-2 * t + s - σ₀), (-s - σ₀ - y) * g y) +
        ∫ y in (-2 * t + s - σ₀)..(-s - σ₀), (-s - σ₀ - y) * g y := by
    have hint_all : ContinuousOn (fun y ↦ (-s - σ₀ - y) * g y) (Set.Icc (-s - σ) (-s - σ₀)) :=
      (continuousOn_const.sub continuousOn_id).mul (hg_cont.mono hR₂_sub)
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hint_all.mono (Set.Icc_subset_Icc_right hm_le)).intervalIntegrable_of_Icc hm_ge)
      ((hint_all.mono (Set.Icc_subset_Icc_left hm_ge)).intervalIntegrable_of_Icc hm_le)).symm
  calc ((t - s) / t) * ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * g y
      = ((t - s) / t) * (∫ y in (-s - σ)..(-2 * t + s - σ₀), (-s - σ₀ - y) * g y) +
          ((t - s) / t) * (∫ y in (-2 * t + s - σ₀)..(-s - σ₀), (-s - σ₀ - y) * g y) := by
        rw [hsplit, mul_add]
    _ ≤ (∫ q in K₂, g q.2) + (∫ q in K₃, g q.2) := add_le_add hK₂_ge hK₃_ge
    _ ≤ ∫ q in K_out, g q.2 := hunion_le

private lemma inner_duhamel_cone_ge {g : ℝ → ℝ} {t s σ σ₀ : ℝ}
    (hσ₀σ : σ₀ < σ) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht_ge : (σ - σ₀) / 2 ≤ t)
    (hg_cont : ContinuousOn g (Set.Icc (-2 * t + s - σ) (-s - σ₀)))
    (hg_nn : ∀ y ∈ Set.Icc (-2 * t + s - σ) (-s - σ₀), 0 ≤ g y) :
    ((t - s) / t) * ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * g y ≤
      ∫ x in (-t - σ)..(-t - σ₀), ∫ y in (x - t + s)..(x + t - s), g y := by
  let σ₁ : ℝ := (σ - σ₀) / 2
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (sub_pos.mpr hσ₀σ) two_pos) ht_ge
  let R₁ : Set ℝ := Set.Icc (-t - σ) (-t - σ₀)
  let R₂ : Set ℝ := Set.Icc (-2 * t + s - σ) (-s - σ₀)
  let K_out : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ R₁ ∧ q.2 ∈ Set.Icc (q.1 - t + s) (q.1 + t - s)}
  have hK_out_meas : MeasurableSet K_out :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le ((measurable_fst.sub_const t).add_const s) measurable_snd).inter
        (measurableSet_le measurable_snd ((measurable_fst.add_const t).sub_const s)))
  have hK_out_sub : K_out ⊆ R₁ ×ˢ R₂ := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨⟨hx1, hx2⟩, ⟨by linarith, by linarith⟩⟩
  have hg_int : IntegrableOn (fun q : ℝ × ℝ ↦ g q.2) (R₁ ×ˢ R₂) volume :=
    (hg_cont.comp continuousOn_snd
      (fun (q : ℝ × ℝ) (hq : q ∈ R₁ ×ˢ R₂) ↦ hq.2)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hK_out_eq : ∫ q in K_out, g q.2 =
      ∫ x in (-t - σ)..(-t - σ₀), ∫ y in (x - t + s)..(x + t - s), g y := by
    have hint_ind : Integrable (K_out.indicator (fun q : ℝ × ℝ ↦ g q.2))
        ((volume.restrict R₁).prod (volume.restrict R₂)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hg_int.indicator hK_out_meas
    rw [setIntegral_eq_rect_indicator hK_out_meas hK_out_sub, Measure.volume_eq_prod,
      ← Measure.prod_restrict, MeasureTheory.integral_prod _ hint_ind,
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -t - σ ≤ -t - σ₀)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -t - σ ≤ -t - σ₀)] at hx
    have hind : (fun y ↦ K_out.indicator (fun q : ℝ × ℝ ↦ g q.2) (x, y)) =
        (Set.Icc (x - t + s) (x + t - s)).indicator g := by
      ext y
      by_cases hy : y ∈ Set.Icc (x - t + s) (x + t - s)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show (x, y) ∈ K_out from ⟨hx, hy⟩)]
      · rw [Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (show (x, y) ∉ K_out from fun h ↦ hy h.2)]
    have hsub_y : Set.Icc (x - t + s) (x + t - s) ⊆ R₂ := fun y hy ↦
      ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    rw [hind, setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub_y,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hst])]
  have hR₂_sub : Set.Icc (-s - σ) (-s - σ₀) ⊆ R₂ := fun y hy ↦ ⟨by linarith [hy.1, hst], hy.2⟩
  rw [← hK_out_eq]
  rcases le_or_gt s (t - σ₁) with hs_le | hs_gt
  · let K₁ : Set (ℝ × ℝ) :=
      {q : ℝ × ℝ | q.2 ∈ Set.Icc (-s - σ) (-s - σ₀) ∧ q.1 ∈ Set.Icc (q.2 - t + s) (-t - σ₀)}
    have hK₁_sub : K₁ ⊆ K_out := by
      rintro ⟨x, y⟩ ⟨⟨hy1, hy2⟩, ⟨hx1, hx2⟩⟩
      dsimp [σ₁] at hs_le
      refine ⟨⟨by linarith, hx2⟩, ⟨by linarith, by linarith⟩⟩
    have hK₁_eq : ∫ q in K₁, g q.2 =
        ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * g y := by
      have heq := setIntegral_subrect_symm_x (R₁ := R₁) (R₂ := R₂) (g := g)
        (lo := fun y ↦ y - t + s) (hi := fun _ ↦ -t - σ₀) (by linarith : -s - σ ≤ -s - σ₀)
        hR₂_sub ((continuous_id.sub continuous_const).add continuous_const) continuous_const
        (fun y hy ↦ ⟨by linarith [hy.2], fun x hx ↦ ⟨by linarith [hy.1, hx.1], hx.2⟩⟩) hg_int
      exact heq.trans (intervalIntegral.integral_congr fun y _ ↦ by ring)
    have hmono : ∫ q in K₁, g q.2 ≤ ∫ q in K_out, g q.2 := by
      refine setIntegral_mono_set (hg_int.mono_set hK_out_sub) ?_ (Eventually.of_forall hK₁_sub)
      rw [EventuallyLE, ae_restrict_iff' hK_out_meas]
      exact Eventually.of_forall fun ⟨x, y⟩ hq ↦ hg_nn y (hK_out_sub hq).2
    have hscale : ((t - s) / t) * ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * g y ≤
        ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * g y := by
      have hfrac_le : (t - s) / t ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
      have hint_nn : 0 ≤ ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * g y :=
        intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
          mul_nonneg (by linarith [hy.2]) (hg_nn y (hR₂_sub hy))
      exact mul_le_of_le_one_left hint_nn hfrac_le
    linarith [hscale, hK₁_eq, hmono]
  · exact inner_duhamel_cone_ge_late hσ₀σ hs0 hst ht_ge hs_gt hg_cont hg_nn hg_int

/-- Fubini lower bound for `rammahaDuhamelTerm` when `t ≥ σ₁ := (σ - σ₀) / 2`. -/
theorem rammahaDuhamelTerm_lower_bound {w : ℝ → ℝ → ℝ} {t σ σ₀ : ℝ}
    (hσ₀σ : σ₀ < σ) (ht_ge : (σ - σ₀) / 2 ≤ t)
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 t ×ˢ Set.Icc (-2 * t - σ) (-σ₀)))
    (hw_nn : ∀ s ∈ Set.Icc 0 t, ∀ y ∈ Set.Icc (-2 * t + s - σ) (-s - σ₀), 0 ≤ w s y) :
    (1 / t) * ∫ s in (0 : ℝ)..t, (t - s) *
        ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * w s y ≤
      rammahaDuhamelTerm w σ σ₀ t := by
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (sub_pos.mpr hσ₀σ) two_pos) ht_ge
  have hinner_cont := continuousOn_cone_inner hw_cont
  have hswap : rammahaDuhamelTerm w σ σ₀ t =
      ∫ s in (0 : ℝ)..t, ∫ x in (-t - σ)..(-t - σ₀), ∫ y in (x - t + s)..(x + t - s), w s y := by
    rw [rammahaDuhamelTerm_def]
    refine intervalIntegral_intervalIntegral_swap ?_
    rw [Set.uIoc_of_le (by linarith : -t - σ ≤ -t - σ₀), Set.uIoc_of_le ht_pos.le]
    exact (hinner_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hrhs_cont : ContinuousOn (fun s ↦ ∫ x in (-t - σ)..(-t - σ₀),
      ∫ y in (x - t + s)..(x + t - s), w s y) (Set.Icc 0 t) := by
    have hsw : ContinuousOn (Function.uncurry (fun s x ↦
        ∫ y in (x - t + s)..(x + t - s), w s y)) (Set.Icc 0 t ×ˢ Set.Icc (-t - σ) (-t - σ₀)) :=
      hinner_cont.comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩
    exact continuousOn_param_integral isCompact_Icc (by linarith : -t - σ ≤ -t - σ₀) hsw
  have hlhs_cont : ContinuousOn (fun s ↦ ((t - s) / t) *
      ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * w s y) (Set.Icc 0 t) := by
    have hF : ContinuousOn (Function.uncurry (fun y s ↦ (-s - σ₀ - y) * w s y))
        (Set.Icc (-t - σ) (-σ₀) ×ˢ Set.Icc 0 t) := by
      have hw_sw : ContinuousOn (fun q : ℝ × ℝ ↦ w q.2 q.1)
          (Set.Icc (-t - σ) (-σ₀) ×ˢ Set.Icc 0 t) :=
        hw_cont.comp continuous_swap.continuousOn
          fun q (hq : q ∈ Set.Icc (-t - σ) (-σ₀) ×ˢ Set.Icc 0 t) ↦
            ⟨hq.2, ⟨by dsimp; linarith [hq.1.1, ht_pos], by dsimp; linarith [hq.1.2]⟩⟩
      exact ((continuousOn_snd.neg.sub continuousOn_const).sub continuousOn_fst).mul hw_sw
    have hint_s : ContinuousOn (fun s ↦ ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * w s y)
        (Set.Icc 0 t) :=
      intervalIntegral.continuousOn_integral_of_continuousOn hF
        (continuousOn_id.neg.sub continuousOn_const) (continuousOn_id.neg.sub continuousOn_const)
        (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1, hσ₀σ]⟩)
        (fun s hs ↦ ⟨by linarith [hs.2, hσ₀σ], by linarith [hs.1]⟩)
    exact ((continuousOn_const.sub continuousOn_id).div_const t).mul hint_s
  have hmono : ∫ s in (0 : ℝ)..t, ((t - s) / t) *
      ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * w s y ≤
      ∫ s in (0 : ℝ)..t, ∫ x in (-t - σ)..(-t - σ₀),
        ∫ y in (x - t + s)..(x + t - s), w s y := by
    refine intervalIntegral.integral_mono_on ht_pos.le
      (hlhs_cont.intervalIntegrable_of_Icc ht_pos.le)
      (hrhs_cont.intervalIntegrable_of_Icc ht_pos.le) fun s hs ↦ ?_
    refine inner_duhamel_cone_ge hσ₀σ hs.1 hs.2 ht_ge (hw_cont.comp
      (continuousOn_const.prodMk continuousOn_id)
      fun y (hy : y ∈ Set.Icc (-2 * t + s - σ) (-s - σ₀)) ↦
        ⟨hs, ⟨by dsimp; linarith [hs.1, hy.1], by dsimp; linarith [hs.1, hy.2]⟩⟩) (hw_nn s hs)
  have hpull : (1 / t) * ∫ s in (0 : ℝ)..t, (t - s) *
      ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * w s y =
      ∫ s in (0 : ℝ)..t, ((t - s) / t) *
        ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * w s y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  linarith [hswap, hmono, hpull]

/-- Lower bound `\label{H''bound}` on `rammahaFunctionalDeriv2` for `t ∈ [σ₁, T)`. -/
theorem rammahaFunctionalDeriv2_lower_bound
    {p T σ σ₀ ε : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hσ : 0 ≤ σ) (hσ₀σ : σ₀ < σ) (hε : 0 ≤ ε)
    (hv : IsSpaceDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x))
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : ∀ y : ℝ, σ < |y| → f y = 0) (hg : ∀ y : ℝ, σ < |y| → g y = 0)
    (hf_nn : ∀ y : ℝ, 0 ≤ f y) (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    {t : ℝ} (ht_ge : (σ - σ₀) / 2 ≤ t) (ht_T : t < T) :
    (1 / (2 * t)) * ∫ s in (0 : ℝ)..t, (t - s) *
        ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * |deriv (fun z ↦ v z s) y| ^ p ≤
      rammahaFunctionalDeriv2 v σ σ₀ t := by
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (sub_pos.mpr hσ₀σ) two_pos) ht_ge
  have ht : t ∈ Set.Ico 0 T := ⟨ht_pos.le, ht_T⟩
  have hdec := rammahaFunctionalDeriv2_eq_dAlembert_add_rammahaDuhamel hp hT hσ hσ₀σ.le hv
    hf_cont hg_cont hf hg ht
  have hf₀_cont : Continuous fun z ↦ ε * f z := continuous_const.mul hf_cont
  have hg₀_cont : Continuous fun z ↦ ε * g z := continuous_const.mul hg_cont
  have hu0_nn : ∀ y : ℝ, 0 ≤ ∫ z in (-σ)..y, ε * f z := fun y ↦ by
    rcases le_or_gt y (-σ) with hy | hy
    · have hleft : ∀ z < -σ, ε * f z = 0 := fun z hz ↦ by
        rw [hf z (by rw [abs_of_neg (hz.trans_le (by linarith))]; linarith), mul_zero]
      have hzero : ε * f (-σ) = 0 := by
        have hev : (fun z ↦ ε * f z) =ᶠ[𝓝[<] (-σ)] 0 := eventually_nhdsWithin_of_forall hleft
        exact tendsto_nhds_unique ((hf₀_cont.continuousAt (x := -σ)).tendsto.mono_left
          nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hev.symm)
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
      refine neg_nonneg.mpr (MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun z hz ↦ ?_)
      rcases eq_or_lt_of_le hz.2 with rfl | hlt
      · exact le_of_eq hzero
      · exact le_of_eq (hleft z hlt)
    · exact intervalIntegral.integral_nonneg hy.le fun z _ ↦ mul_nonneg hε (hf_nn z)
  have hu1_nn : ∀ y : ℝ, 0 ≤ ∫ z in (-σ)..y, ε * g z := fun y ↦ by
    rcases le_or_gt y (-σ) with hy | hy
    · have hleft : ∀ z < -σ, ε * g z = 0 := fun z hz ↦ by
        rw [hg z (by rw [abs_of_neg (hz.trans_le (by linarith))]; linarith), mul_zero]
      have hzero : ε * g (-σ) = 0 := by
        have hev : (fun z ↦ ε * g z) =ᶠ[𝓝[<] (-σ)] 0 := eventually_nhdsWithin_of_forall hleft
        exact tendsto_nhds_unique ((hg₀_cont.continuousAt (x := -σ)).tendsto.mono_left
          nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hev.symm)
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
      refine neg_nonneg.mpr (MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun z hz ↦ ?_)
      rcases eq_or_lt_of_le hz.2 with rfl | hlt
      · exact le_of_eq hzero
      · exact le_of_eq (hleft z hlt)
    · exact intervalIntegral.integral_nonneg hy.le fun z _ ↦ mul_nonneg hε (hg_nn z)
  have hd_nn : 0 ≤ ∫ x in (-t - σ)..(-t - σ₀),
      TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ)..y, ε * f z)
        (fun y ↦ ∫ z in (-σ)..y, ε * g z) t x := by
    refine intervalIntegral.integral_nonneg (by linarith [hσ₀σ]) fun x _ ↦ ?_
    simp only [TauCeti.PDE.dAlembert_def, smul_eq_mul]
    refine add_nonneg (mul_nonneg (by norm_num) (add_nonneg (hu0_nn _) (hu0_nn _)))
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by linarith [ht_pos])
        fun y _ ↦ hu1_nn y))
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hw_cont : ContinuousOn (Function.uncurry (fun s y ↦ |deriv (fun z ↦ v z s) y| ^ p))
      (Set.Icc 0 t ×ˢ Set.Icc (-2 * t - σ) (-σ₀)) :=
    ((hv.continuousOn_deriv_space.abs).rpow_const fun _ _ ↦ Or.inr hp_pos.le).mono
      fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans_lt ht_T⟩, mem_univ _⟩
  have hF := rammahaDuhamelTerm_lower_bound hσ₀σ ht_ge hw_cont
    fun _ _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hmul := mul_le_mul_of_nonneg_left hF (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs_eq : (1 / 2 : ℝ) * ((1 / t) * ∫ s in (0 : ℝ)..t, (t - s) *
      ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * |deriv (fun z ↦ v z s) y| ^ p) =
      (1 / (2 * t)) * ∫ s in (0 : ℝ)..t, (t - s) *
        ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * |deriv (fun z ↦ v z s) y| ^ p := by
    ring
  linarith [hdec, hd_nn, hmul, hlhs_eq]

end DuhamelAndFubini

end Papers.arxiv_2404_06274
