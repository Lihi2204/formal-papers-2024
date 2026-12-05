module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10218.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2407_10218.CenterManifold
import Papers.arxiv_2407_10218.PreliminaryProperties
import Papers.arxiv_2407_10218.SemiWavefrontExistence

/-!
# Uniqueness of Semi-Wavefronts and Global Wavefronts up to Shift

Formalizes under standard Lean axioms the desingularized time-reparametrization diffeomorphism `Φ`
(`eq-manifold`), Proposition `prop-uniq` (uniqueness up to shift on `(-∞, 0]`), Theorem 1 (`th-1`,
existence and uniqueness up to shift of a semi-wavefront on `(-∞, 0]` for every wave speed `c > 0`),
and global wavefront uniqueness up to shift.

## Main declarations

* `Papers.«arxiv-2407.10218».semiWavefront_Iio_unique_up_to_shift`: uniqueness up to shift for
  negative-half-line semi-wavefronts on `Iio a₁` and `Iio a₂` with positive bacteria profile.
* `Papers.«arxiv-2407.10218».semiWavefront_Iic_unique_up_to_shift`: Proposition `prop-uniq`,
  uniqueness up to shift on `(-∞, 0]`.
* `Papers.«arxiv-2407.10218».semiWavefront_Iic_unique_of_eq_zero`: uniqueness without shift when
  two semi-wavefronts on `(-∞, 0]` share the same nutrient value `η₁(0) = η₂(0)`.
* `Papers.«arxiv-2407.10218».theorem1_semiWavefront`: Theorem 1 (`th-1`), existence and uniqueness
  up to shift of a semi-wavefront on `(-∞, 0]` for every `D > 0` and `c > 0`, with `η' > 0` and
  `β' < 0`.
* `Papers.«arxiv-2407.10218».wavefront_unique_up_to_shift`: uniqueness up to shift for global
  wavefronts `IsWavefront D c η β`.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 1 &
  Section 3.2): `eq-manifold`, `equilibrium`, `prop-uniq`, and `th-1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section DesingBridge

/-- Private bundle of interior ODE, first-integral, sign, and left-limit properties on `Iio a`
shared by `Iio a` semi-wavefronts, `Iic 0` semi-wavefronts, and global wavefronts below `τ`. -/
private structure DesingCore (D c a : ℝ) (η β : ℝ → ℝ) : Prop where
  hη_C2 : ContDiffOn ℝ 2 η (Iio a)
  hη_ode : ∀ ξ < a, deriv (deriv η) ξ + c * deriv η ξ = η ξ * β ξ
  hβ_diff : ∀ ξ < a, DifferentiableAt ℝ β ξ
  hfi : ∀ ξ < a, D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0
  hpos : ∀ ξ < a, 0 < η ξ ∧ 0 < deriv η ξ ∧ 0 < β ξ ∧ β ξ < 1 ∧ deriv β ξ < 0
  hlim_η : Tendsto η atBot (𝓝 0)
  hlim_η' : Tendsto (deriv η) atBot (𝓝 0)
  hlim_β : Tendsto β atBot (𝓝 1)

private lemma DesingCore.continuousOn_beta {D c a : ℝ} {η β : ℝ → ℝ}
    (h : DesingCore D c a η β) : ContinuousOn β (Iio a) :=
  fun ξ hξ ↦ (h.hβ_diff ξ hξ).continuousAt.continuousWithinAt

private lemma DesingCore.strictMonoOn_eta {D c a : ℝ} {η β : ℝ → ℝ}
    (h : DesingCore D c a η β) : StrictMonoOn η (Iio a) :=
  strictMonoOn_of_deriv_pos (convex_Iio a) h.hη_C2.continuousOn
    (by rw [interior_Iio]; exact fun ξ hξ ↦ (h.hpos ξ hξ).2.1)

private lemma DesingCore.strictAntiOn_beta {D c a : ℝ} {η β : ℝ → ℝ}
    (h : DesingCore D c a η β) : StrictAntiOn β (Iio a) :=
  strictAntiOn_of_deriv_neg (convex_Iio a) h.continuousOn_beta
    (by rw [interior_Iio]; exact fun ξ hξ ↦ (h.hpos ξ hξ).2.2.2.2)

/-- Construction of the desingularizing diffeomorphism `Φ` and its inverse `Ψ` on `(-∞, 0)`
mapping `(η, η', β)` to a solution `(p, q, r)` of `IsDesingSol D c u₀` (`eq-manifold`). -/
private lemma desingCore_exists_desingSol {D c a : ℝ} (hD : 0 < D) (hc : 0 < c) {η β : ℝ → ℝ}
    (h : DesingCore D c a η β) :
    ∃ ξ₀ < a, ∃ u₀ < (0 : ℝ), ∃ Ψ p q r : ℝ → ℝ,
      IsDesingSol D c u₀ p q r ∧
      (∀ u < 0, Ψ u < ξ₀) ∧
      StrictMonoOn Ψ (Iio 0) ∧
      Tendsto Ψ atBot atBot ∧
      (∀ u < 0, HasDerivAt Ψ (D * η (Ψ u) * β (Ψ u)) u) ∧
      (∀ ξ < ξ₀, ∃ u < 0, Ψ u = ξ) ∧
      (∀ u ≤ u₀,
        p u = -deriv η (Ψ u) / c - η (Ψ u) ∧
        q u = η (Ψ u) ∧
        r u = β (Ψ u) + η (Ψ u) + deriv η (Ψ u) / c - 1) := by
  -- Choose `ξ₀ < a` so that `η ξ₀ < 1`.
  have hlt1 : ∀ᶠ ξ in atBot, η ξ < 1 := h.hlim_η (Iio_mem_nhds one_pos)
  obtain ⟨ξ₀, hξ₀_lt1, hξ₀_lt_a⟩ := (hlt1.and (Iio_mem_atBot a)).exists
  have hξ₀_a : ξ₀ < a := hξ₀_lt_a
  set ξ₁ : ℝ := ξ₀ - 1
  have hξ₁_lt : ξ₁ < ξ₀ := by linarith
  -- Define `Φ(ξ) = ∫ s in ξ₀..ξ, 1 / (D * η s * β s)`.
  let φ : ℝ → ℝ := fun s ↦ 1 / (D * η s * β s)
  have hφ_cont : ContinuousOn φ (Iio a) :=
    continuousOn_const.div ((h.hη_C2.continuousOn.const_mul D).mul h.continuousOn_beta)
      fun s hs ↦ (mul_pos (mul_pos hD (h.hpos s hs).1) (h.hpos s hs).2.2.1).ne'
  let Φ : ℝ → ℝ := fun ξ ↦ ∫ s in ξ₀..ξ, φ s
  have hΦ_deriv : ∀ ξ < a, HasDerivAt Φ (φ ξ) ξ := fun ξ hξ ↦ by
    have hI : IntervalIntegrable φ volume ξ₀ ξ := by
      refine (hφ_cont.mono ?_).intervalIntegrable
      intro s hs
      rw [uIcc] at hs
      exact lt_of_le_of_lt hs.2 (max_lt hξ₀_a hξ)
    have hsm : StronglyMeasurableAtFilter φ (𝓝 ξ) volume := by
      have h1 := hφ_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Iio ξ
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds hξ)] at h1
    exact intervalIntegral.integral_hasDerivAt_right hI hsm
      (hφ_cont.continuousAt (isOpen_Iio.mem_nhds hξ))
  have hΦ_cont : ContinuousOn Φ (Iio a) :=
    fun ξ hξ ↦ (hΦ_deriv ξ hξ).continuousAt.continuousWithinAt
  have hΦ_mono : StrictMonoOn Φ (Iio a) :=
    strictMonoOn_of_deriv_pos (convex_Iio a) hΦ_cont (by
      rw [interior_Iio]; intro ξ hξ
      rw [(hΦ_deriv ξ hξ).deriv]
      exact div_pos one_pos (mul_pos (mul_pos hD (h.hpos ξ hξ).1) (h.hpos ξ hξ).2.2.1))
  have hΦ_zero : Φ ξ₀ = 0 := intervalIntegral.integral_same
  have hΦ_bot : Tendsto Φ atBot atBot := by
    have hη₀_pos : 0 < η ξ₀ := (h.hpos ξ₀ hξ₀_a).1
    have hK_pos : 0 < 1 / (D * η ξ₀) := div_pos one_pos (mul_pos hD hη₀_pos)
    have hlin : Tendsto (fun ξ ↦ (ξ - ξ₀) / (D * η ξ₀)) atBot atBot := by
      have h1 : Tendsto (fun ξ ↦ ξ - ξ₀) atBot atBot :=
        tendsto_atBot_add_const_right atBot (-ξ₀) tendsto_id
      have h2 := Tendsto.const_mul_atBot hK_pos h1
      exact h2.congr fun ξ ↦ by ring
    refine tendsto_atBot_mono' atBot ?_ hlin
    filter_upwards [Iic_mem_atBot ξ₀] with ξ hξ
    have hI_φ : IntervalIntegrable φ volume ξ ξ₀ :=
      (hφ_cont.mono fun s hs ↦ by
        rw [uIcc_of_le hξ] at hs; exact lt_of_le_of_lt hs.2 hξ₀_a).intervalIntegrable
    have hge : ∫ s in ξ..ξ₀, (1 / (D * η ξ₀)) ≤ ∫ s in ξ..ξ₀, φ s := by
      refine intervalIntegral.integral_mono_on hξ intervalIntegrable_const hI_φ fun s hs ↦ ?_
      have hs_a : s < a := lt_of_le_of_lt hs.2 hξ₀_a
      have hηs : η s ≤ η ξ₀ := h.strictMonoOn_eta.monotoneOn hs_a hξ₀_a hs.2
      have hβs : β s < 1 := (h.hpos s hs_a).2.2.2.1
      have hden_le : D * η s * β s ≤ D * η ξ₀ := by
        calc D * η s * β s ≤ D * η s * 1 :=
              mul_le_mul_of_nonneg_left hβs.le (mul_pos hD (h.hpos s hs_a).1).le
          _ = D * η s := mul_one _
          _ ≤ D * η ξ₀ := mul_le_mul_of_nonneg_left hηs hD.le
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos (mul_pos hD (h.hpos s hs_a).1)
        (h.hpos s hs_a).2.2.1) hden_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    dsimp [Φ]; rw [intervalIntegral.integral_symm]
    linarith [show (ξ₀ - ξ) * (1 / (D * η ξ₀)) = -((ξ - ξ₀) / (D * η ξ₀)) by ring]
  -- Construct the inverse `Ψ : ℝ → ℝ` on `Iio 0`.
  have hsurj : ∀ u < (0 : ℝ), ∃ ξ < ξ₀, Φ ξ = u := fun u hu ↦ by
    have hΦ_ev : ∀ᶠ ξ in atBot, Φ ξ < u := hΦ_bot (Iio_mem_atBot u)
    obtain ⟨M, hM_lt, hM_ξ₀⟩ := (hΦ_ev.and (Iio_mem_atBot ξ₀)).exists
    have hu_mem : u ∈ Icc (Φ M) (Φ ξ₀) := ⟨le_of_lt hM_lt, hΦ_zero.symm ▸ hu.le⟩
    obtain ⟨ξ, hξ_Icc, hξ_eq⟩ := intermediate_value_Icc (le_of_lt hM_ξ₀)
      (hΦ_cont.mono fun s hs ↦ lt_of_le_of_lt hs.2 hξ₀_a) hu_mem
    have hξ_lt : ξ < ξ₀ := lt_of_le_of_ne hξ_Icc.2 fun hEq ↦ by
      rw [hEq, hΦ_zero] at hξ_eq; linarith
    exact ⟨ξ, hξ_lt, hξ_eq⟩
  classical
  let Ψ : ℝ → ℝ := fun u ↦ if hu : u < 0 then (hsurj u hu).choose else ξ₀
  have hΨ_spec : ∀ u < (0 : ℝ), Ψ u < ξ₀ ∧ Φ (Ψ u) = u := fun u hu ↦ by
    simp only [Ψ, hu, ↓reduceDIte]; exact (hsurj u hu).choose_spec
  have hΨ_Φ : ∀ ξ < ξ₀, Ψ (Φ ξ) = ξ := fun ξ hξ ↦ by
    have hΦ_neg : Φ ξ < 0 := hΦ_zero ▸ hΦ_mono (hξ.trans hξ₀_a) hξ₀_a hξ
    have hsp := hΨ_spec (Φ ξ) hΦ_neg
    exact hΦ_mono.injOn (hsp.1.trans hξ₀_a) (hξ.trans hξ₀_a) hsp.2
  have hΨ_mono : StrictMonoOn Ψ (Iio 0) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    have h1 := hΨ_spec u₁ hu₁
    have h2 := hΨ_spec u₂ hu₂
    by_contra hge
    have hle : Ψ u₂ ≤ Ψ u₁ := not_lt.mp hge
    have hΦ_le := hΦ_mono.monotoneOn (h2.1.trans hξ₀_a) (h1.1.trans hξ₀_a) hle
    rw [h1.2, h2.2] at hΦ_le
    linarith
  have hΨ_cont : ContinuousOn Ψ (Iio 0) := by
    intro u hu
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hsp := hΨ_spec u hu
    set ξL : ℝ := Ψ u - ε / 2
    set ξR : ℝ := min (Ψ u + ε / 2) ((Ψ u + ξ₀) / 2)
    have hξL_lt : ξL < Ψ u := by dsimp [ξL]; linarith
    have hξR_gt : Ψ u < ξR := lt_min (by linarith) (by linarith [hsp.1])
    have hξR_lt : ξR < ξ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith [hsp.1])
    have hΦL_lt : Φ ξL < u := hsp.2 ▸ hΦ_mono (hξL_lt.trans (hsp.1.trans hξ₀_a))
      (hsp.1.trans hξ₀_a) hξL_lt
    have hΦR_gt : u < Φ ξR := hsp.2 ▸ hΦ_mono (hsp.1.trans hξ₀_a) (hξR_lt.trans hξ₀_a) hξR_gt
    set δ : ℝ := min (u - Φ ξL) (Φ ξR - u)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hΦL_lt) (sub_pos.mpr hΦR_gt)
    refine ⟨δ, hδ_pos, fun v hv hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hvL : Φ ξL < v := by linarith [(abs_lt.mp hdist).1, min_le_left (u - Φ ξL) (Φ ξR - u)]
    have hvR : v < Φ ξR := by linarith [(abs_lt.mp hdist).2, min_le_right (u - Φ ξL) (Φ ξR - u)]
    have hΦL_neg : Φ ξL < 0 := hΦL_lt.trans hu
    have hΦR_neg : Φ ξR < 0 := hΦ_zero ▸ hΦ_mono (hξR_lt.trans hξ₀_a) hξ₀_a hξR_lt
    have hgt : ξL < Ψ v := by rw [← hΨ_Φ ξL (hξL_lt.trans hsp.1)]; exact hΨ_mono hΦL_neg hv hvL
    have hlt : Ψ v < ξR := by rw [← hΨ_Φ ξR hξR_lt]; exact hΨ_mono hv hΦR_neg hvR
    have hξR_le : ξR ≤ Ψ u + ε / 2 := min_le_left _ _
    dsimp [ξL] at hgt
    rw [abs_lt]; constructor <;> linarith
  have hΨ_bot : Tendsto Ψ atBot atBot := by
    rw [tendsto_atBot_atBot]
    intro b
    set M : ℝ := min b (ξ₀ - 1)
    have hM_lt : M < ξ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hΦM_neg : Φ M < 0 := hΦ_zero ▸ hΦ_mono (hM_lt.trans hξ₀_a) hξ₀_a hM_lt
    refine ⟨Φ M, fun u hu ↦ ?_⟩
    have hu_neg : u < 0 := lt_of_le_of_lt hu hΦM_neg
    have hle : Ψ u ≤ M := by
      rw [← hΨ_Φ M hM_lt]
      exact hΨ_mono.monotoneOn hu_neg hΦM_neg hu
    exact hle.trans (min_le_left _ _)
  have hΨ_deriv : ∀ u < (0 : ℝ), HasDerivAt Ψ (D * η (Ψ u) * β (Ψ u)) u := fun u hu ↦ by
    have hsp := hΨ_spec u hu
    have hψ_a : Ψ u < a := hsp.1.trans hξ₀_a
    have hφ_ne : φ (Ψ u) ≠ 0 :=
      (div_pos one_pos (mul_pos (mul_pos hD (h.hpos _ hψ_a).1) (h.hpos _ hψ_a).2.2.1)).ne'
    have hinv := HasDerivAt.of_local_left_inverse
      (hΨ_cont.continuousAt (isOpen_Iio.mem_nhds hu))
      (hΦ_deriv (Ψ u) hψ_a) hφ_ne
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hu) fun v hv ↦ (hΨ_spec v hv).2)
    refine hinv.congr_deriv ?_
    dsimp [φ]; rw [one_div, inv_inv]
  -- Define `(p, q, r)` and verify `IsDesingSol D c u₀ p q r`.
  set u₀ : ℝ := Φ ξ₁
  have hu₀_neg : u₀ < 0 := hΦ_zero ▸ hΦ_mono (hξ₁_lt.trans hξ₀_a) hξ₀_a hξ₁_lt
  let p : ℝ → ℝ := fun u ↦ -deriv η (Ψ u) / c - η (Ψ u)
  let q : ℝ → ℝ := fun u ↦ η (Ψ u)
  let r : ℝ → ℝ := fun u ↦ β (Ψ u) + η (Ψ u) + deriv η (Ψ u) / c - 1
  have hη'_C1 : ContDiffOn ℝ 1 (deriv η) (Iio a) :=
    (h.hη_C2.deriv_of_isOpen isOpen_Iio (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hdes : IsDesingSol D c u₀ p q r := by
    rw [isDesingSol_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have hu_neg : u < 0 := lt_of_le_of_lt hu hu₀_neg
      have hψ_a : Ψ u < a := (hΨ_spec u hu_neg).1.trans hξ₀_a
      have hdη : HasDerivAt η (deriv η (Ψ u)) (Ψ u) :=
        ((h.hη_C2.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Iio.mem_nhds hψ_a)).hasDerivAt
      have hdη' : HasDerivAt (deriv η) (deriv (deriv η) (Ψ u)) (Ψ u) :=
        ((hη'_C1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Iio.mem_nhds hψ_a)).hasDerivAt
      have h1 := ((hdη'.comp u (hΨ_deriv u hu_neg)).neg.div_const c).sub
        (hdη.comp u (hΨ_deriv u hu_neg))
      refine h1.congr_deriv ?_
      have hode := h.hη_ode (Ψ u) hψ_a
      have hc0 : c ≠ 0 := hc.ne'
      dsimp [p, q, r]
      have hpr : -deriv η (Ψ u) / c - η (Ψ u) + (β (Ψ u) + η (Ψ u) + deriv η (Ψ u) / c - 1) + 1 =
          β (Ψ u) := by ring
      rw [hpr]
      have hd2 : deriv (deriv η) (Ψ u) = η (Ψ u) * β (Ψ u) - c * deriv η (Ψ u) := by linarith
      rw [hd2]; field_simp; ring
    · intro u hu
      have hu_neg : u < 0 := lt_of_le_of_lt hu hu₀_neg
      have hψ_a : Ψ u < a := (hΨ_spec u hu_neg).1.trans hξ₀_a
      have hdη : HasDerivAt η (deriv η (Ψ u)) (Ψ u) :=
        ((h.hη_C2.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Iio.mem_nhds hψ_a)).hasDerivAt
      refine (hdη.comp u (hΨ_deriv u hu_neg)).congr_deriv ?_
      have hc0 : c ≠ 0 := hc.ne'
      dsimp [p, q, r]
      field_simp; ring
    · intro u hu
      have hu_neg : u < 0 := lt_of_le_of_lt hu hu₀_neg
      have hψ_a : Ψ u < a := (hΨ_spec u hu_neg).1.trans hξ₀_a
      have hdη : HasDerivAt η (deriv η (Ψ u)) (Ψ u) :=
        ((h.hη_C2.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Iio.mem_nhds hψ_a)).hasDerivAt
      have hdη' : HasDerivAt (deriv η) (deriv (deriv η) (Ψ u)) (Ψ u) :=
        ((hη'_C1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Iio.mem_nhds hψ_a)).hasDerivAt
      have hdβ : HasDerivAt β (deriv β (Ψ u)) (Ψ u) := (h.hβ_diff (Ψ u) hψ_a).hasDerivAt
      have h1 := (((hdβ.comp u (hΨ_deriv u hu_neg)).add (hdη.comp u (hΨ_deriv u hu_neg))).add
        ((hdη'.comp u (hΨ_deriv u hu_neg)).div_const c)).sub_const 1
      refine h1.congr_deriv ?_
      have hode := h.hη_ode (Ψ u) hψ_a
      have hfi := h.hfi (Ψ u) hψ_a
      have hc0 : c ≠ 0 := hc.ne'
      dsimp [p, q, r]
      have hpr : -deriv η (Ψ u) / c - η (Ψ u) + (β (Ψ u) + η (Ψ u) + deriv η (Ψ u) / c - 1) + 1 =
          β (Ψ u) := by ring
      rw [hpr]
      have hd2 : deriv (deriv η) (Ψ u) = η (Ψ u) * β (Ψ u) - c * deriv η (Ψ u) := by linarith
      have hdb : deriv β (Ψ u) * (D * η (Ψ u) * β (Ψ u)) =
          -(c * (β (Ψ u) - 1) + deriv η (Ψ u) + c * η (Ψ u)) := by linarith
      rw [hd2]
      calc deriv β (Ψ u) * (D * η (Ψ u) * β (Ψ u)) + deriv η (Ψ u) * (D * η (Ψ u) * β (Ψ u)) +
            (η (Ψ u) * β (Ψ u) - c * deriv η (Ψ u)) * (D * η (Ψ u) * β (Ψ u)) / c
          = -(c * (β (Ψ u) - 1) + deriv η (Ψ u) + c * η (Ψ u)) +
            deriv η (Ψ u) * (D * η (Ψ u) * β (Ψ u)) +
            (η (Ψ u) * β (Ψ u) - c * deriv η (Ψ u)) * (D * η (Ψ u) * β (Ψ u)) / c := by rw [hdb]
        _ = -c * (β (Ψ u) + η (Ψ u) + deriv η (Ψ u) / c - 1) +
            D / c * η (Ψ u) ^ 2 * β (Ψ u) ^ 2 := by field_simp; ring
    · have h1 := (h.hlim_η'.comp hΨ_bot).neg.div_const c |>.sub (h.hlim_η.comp hΨ_bot)
      simpa [p] using h1
    · exact h.hlim_η.comp hΨ_bot
    · have h1 := (((h.hlim_β.comp hΨ_bot).add (h.hlim_η.comp hΨ_bot)).add
        ((h.hlim_η'.comp hΨ_bot).div_const c)).sub_const 1
      simpa [r] using h1
    · intro u hu
      have hu_neg : u < 0 := lt_of_le_of_lt hu hu₀_neg
      have hψ_lt : Ψ u < ξ₀ := (hΨ_spec u hu_neg).1
      have hψ_a : Ψ u < a := hψ_lt.trans hξ₀_a
      have hpos := h.hpos (Ψ u) hψ_a
      have hq_lt1 : η (Ψ u) < 1 := (h.strictMonoOn_eta hψ_a hξ₀_a hψ_lt).trans hξ₀_lt1
      dsimp [p, q, r]
      refine ⟨?_, hpos.1, hq_lt1, ?_, ?_⟩
      · have hdiv : 0 < deriv η (Ψ u) / c := div_pos hpos.2.1 hc
        rw [neg_div]; linarith
      · have hdiv : 0 < deriv η (Ψ u) / c := div_pos hpos.2.1 hc
        rw [neg_div]; linarith
      · rw [neg_div]; linarith [hpos.2.2.1]
  refine ⟨ξ₀, hξ₀_a, u₀, hu₀_neg, Ψ, p, q, r, hdes, fun u hu ↦ (hΨ_spec u hu).1, hΨ_mono,
    hΨ_bot, hΨ_deriv, fun ξ hξ ↦ ⟨Φ ξ, hΦ_zero ▸ hΦ_mono (hξ.trans hξ₀_a) hξ₀_a hξ, hΨ_Φ ξ hξ⟩,
    fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- Forward uniqueness on `[ξ₁, b]` for two `DesingCore` solutions that agree (along with `η'`) at
the left endpoint `ξ₁`. -/
private lemma desingCore_eqOn_right {D c a₁ a₂ ξ₁ b h : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η₁ β₁ η₂ β₂ : ℝ → ℝ}
    (h₁ : DesingCore D c a₁ η₁ β₁) (h₂ : DesingCore D c a₂ η₂ β₂)
    (hξ₁_b : ξ₁ ≤ b) (hb₁ : b < a₁) (hb₂ : b + h < a₂)
    (hη_eq : η₁ ξ₁ = η₂ (ξ₁ + h)) (hη'_eq : deriv η₁ ξ₁ = deriv η₂ (ξ₁ + h))
    (hβ_eq : β₁ ξ₁ = β₂ (ξ₁ + h)) :
    ∀ ξ ∈ Icc ξ₁ b, η₁ ξ = η₂ (ξ + h) ∧ β₁ ξ = β₂ (ξ + h) := by
  let y₁ : ℝ → ℝ × ℝ × ℝ := fun ξ ↦ (η₁ ξ, deriv η₁ ξ, β₁ ξ)
  let y₂ : ℝ → ℝ × ℝ × ℝ := fun ξ ↦ (η₂ (ξ + h), deriv η₂ (ξ + h), β₂ (ξ + h))
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z ↦
    (z.2.1, z.1 * z.2.2 - c * z.2.1, (c * (1 - z.2.2) - z.2.1 - c * z.1) / (D * z.1 * z.2.2))
  have hη₁'_C1 : ContDiffOn ℝ 1 (deriv η₁) (Iio a₁) :=
    h₁.hη_C2.deriv_of_isOpen isOpen_Iio (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hη₂'_C1 : ContDiffOn ℝ 1 (deriv η₂) (Iio a₂) :=
    h₂.hη_C2.deriv_of_isOpen isOpen_Iio (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hsub₁ : Icc ξ₁ b ⊆ Iio a₁ := fun _ hs ↦ lt_of_le_of_lt hs.2 hb₁
  have hy₁_cont : ContinuousOn y₁ (Icc ξ₁ b) :=
    (h₁.hη_C2.continuousOn.mono hsub₁).prodMk
      ((hη₁'_C1.continuousOn.mono hsub₁).prodMk (h₁.continuousOn_beta.mono hsub₁))
  have hy₂_cont : ContinuousOn y₂ (Icc ξ₁ b) := by
    have hshift : MapsTo (fun ξ ↦ ξ + h) (Icc ξ₁ b) (Iio a₂) := fun s hs ↦ by
      change s + h < a₂; linarith [hs.2, hb₂]
    have hc_sh : ContinuousOn (fun ξ ↦ ξ + h) (Icc ξ₁ b) :=
      (continuous_id.add continuous_const).continuousOn
    exact (h₂.hη_C2.continuousOn.comp hc_sh hshift).prodMk
      ((hη₂'_C1.continuousOn.comp hc_sh hshift).prodMk
        (h₂.continuousOn_beta.comp hc_sh hshift))
  -- Compact box bounds on `[ξ₁, b]`.
  set u_min : ℝ := min (η₁ ξ₁) (η₂ (ξ₁ + h))
  have hu_min_pos : 0 < u_min :=
    lt_min (h₁.hpos ξ₁ (lt_of_le_of_lt hξ₁_b hb₁)).1 (h₂.hpos (ξ₁ + h) (by linarith)).1
  set w_min : ℝ := min (β₁ b) (β₂ (b + h))
  have hw_min_pos : 0 < w_min := lt_min (h₁.hpos b hb₁).2.2.1 (h₂.hpos (b + h) hb₂).2.2.1
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image (hy₁_cont.norm)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image (hy₂_cont.norm)
  set M : ℝ := max (max M₁ M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let box : Set (ℝ × ℝ × ℝ) :=
    {z | u_min ≤ z.1 ∧ |z.1| ≤ M ∧ |z.2.1| ≤ M ∧ w_min ≤ z.2.2 ∧ |z.2.2| ≤ M}
  have hy₁_mem : ∀ ξ ∈ Icc ξ₁ b, y₁ ξ ∈ box := fun ξ hξ ↦ by
    have hξ_a : ξ < a₁ := lt_of_le_of_lt hξ.2 hb₁
    have hnorm : ‖y₁ ξ‖ ≤ M :=
      (hM₁ ⟨ξ, hξ, rfl⟩).trans ((le_max_left M₁ M₂).trans (le_max_left _ _))
    have h1 : |η₁ ξ| ≤ M := by
      have := (le_max_left ‖η₁ ξ‖ ‖(deriv η₁ ξ, β₁ ξ)‖).trans hnorm
      rwa [Real.norm_eq_abs] at this
    have h2 : |deriv η₁ ξ| ≤ M := by
      have := (le_max_left ‖deriv η₁ ξ‖ ‖β₁ ξ‖).trans
        ((le_max_right ‖η₁ ξ‖ ‖(deriv η₁ ξ, β₁ ξ)‖).trans hnorm)
      rwa [Real.norm_eq_abs] at this
    have h3 : |β₁ ξ| ≤ M := by
      have := (le_max_right ‖deriv η₁ ξ‖ ‖β₁ ξ‖).trans
        ((le_max_right ‖η₁ ξ‖ ‖(deriv η₁ ξ, β₁ ξ)‖).trans hnorm)
      rwa [Real.norm_eq_abs] at this
    exact ⟨(min_le_left _ _).trans (h₁.strictMonoOn_eta.monotoneOn (lt_of_le_of_lt hξ₁_b hb₁) hξ_a
        hξ.1), h1, h2,
      (min_le_left _ _).trans (h₁.strictAntiOn_beta.antitoneOn hξ_a hb₁ hξ.2), h3⟩
  have hy₂_mem : ∀ ξ ∈ Icc ξ₁ b, y₂ ξ ∈ box := fun ξ hξ ↦ by
    have hξ_a : ξ + h < a₂ := by linarith [hξ.2, hb₂]
    have hξ₁_a : ξ₁ + h < a₂ := by linarith [hξ₁_b, hb₂]
    have hnorm : ‖y₂ ξ‖ ≤ M :=
      (hM₂ ⟨ξ, hξ, rfl⟩).trans ((le_max_right M₁ M₂).trans (le_max_left _ _))
    have h1 : |η₂ (ξ + h)| ≤ M := by
      have := (le_max_left ‖η₂ (ξ + h)‖ ‖(deriv η₂ (ξ + h), β₂ (ξ + h))‖).trans hnorm
      rwa [Real.norm_eq_abs] at this
    have h2 : |deriv η₂ (ξ + h)| ≤ M := by
      have := (le_max_left ‖deriv η₂ (ξ + h)‖ ‖β₂ (ξ + h)‖).trans
        ((le_max_right ‖η₂ (ξ + h)‖ ‖(deriv η₂ (ξ + h), β₂ (ξ + h))‖).trans hnorm)
      rwa [Real.norm_eq_abs] at this
    have h3 : |β₂ (ξ + h)| ≤ M := by
      have := (le_max_right ‖deriv η₂ (ξ + h)‖ ‖β₂ (ξ + h)‖).trans
        ((le_max_right ‖η₂ (ξ + h)‖ ‖(deriv η₂ (ξ + h), β₂ (ξ + h))‖).trans hnorm)
      rwa [Real.norm_eq_abs] at this
    exact ⟨(min_le_right _ _).trans (h₂.strictMonoOn_eta.monotoneOn hξ₁_a hξ_a
        (by linarith [hξ.1])), h1, h2,
      (min_le_right _ _).trans (h₂.strictAntiOn_beta.antitoneOn hξ_a hb₂ (by linarith [hξ.2])), h3⟩
  -- Lipschitz bound for `F` on `box`.
  set A_num : ℝ := c * (1 + M) + M + c * M
  set L_val : ℝ :=
    max (max 1 (2 * M + c))
      ((2 * c + 1) / (D * u_min * w_min) + (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2)
  have hL_nn : 0 ≤ L_val := le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_left _ _))
  have hF_lip : LipschitzOnWith ⟨L_val, hL_nn⟩ F box := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have du : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      rw [← Real.norm_eq_abs]; exact le_max_left ‖z₁.1 - z₂.1‖ _
    have dv : |z₁.2.1 - z₂.2.1| ≤ ‖z₁ - z₂‖ := by
      rw [← Real.norm_eq_abs]
      exact (le_max_left ‖z₁.2.1 - z₂.2.1‖ _).trans (le_max_right ‖z₁.1 - z₂.1‖ _)
    have dw : |z₁.2.2 - z₂.2.2| ≤ ‖z₁ - z₂‖ := by
      rw [← Real.norm_eq_abs]
      exact (le_max_right ‖z₁.2.1 - z₂.2.1‖ _).trans (le_max_right ‖z₁.1 - z₂.1‖ _)
    have hc1 : ‖(F z₁ - F z₂).1‖ ≤ L_val * ‖z₁ - z₂‖ := by
      rw [Real.norm_eq_abs]
      have h1L : (1 : ℝ) ≤ L_val := le_trans (le_max_left _ _) (le_max_left _ _)
      calc |z₁.2.1 - z₂.2.1| ≤ 1 * ‖z₁ - z₂‖ := by simpa using dv
        _ ≤ L_val * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right h1L (norm_nonneg _)
    have hc2 : ‖(F z₁ - F z₂).2.1‖ ≤ L_val * ‖z₁ - z₂‖ := by
      rw [Real.norm_eq_abs]
      have hEq : (z₁.1 * z₁.2.2 - c * z₁.2.1) - (z₂.1 * z₂.2.2 - c * z₂.2.1) =
          (z₁.1 - z₂.1) * z₁.2.2 + z₂.1 * (z₁.2.2 - z₂.2.2) - c * (z₁.2.1 - z₂.2.1) := by ring
      change |(z₁.1 * z₁.2.2 - c * z₁.2.1) - (z₂.1 * z₂.2.2 - c * z₂.2.1)| ≤ L_val * ‖z₁ - z₂‖
      rw [hEq]
      have htri : |(z₁.1 - z₂.1) * z₁.2.2 + z₂.1 * (z₁.2.2 - z₂.2.2) - c * (z₁.2.1 - z₂.2.1)| ≤
          |z₁.1 - z₂.1| * |z₁.2.2| + |z₂.1| * |z₁.2.2 - z₂.2.2| + c * |z₁.2.1 - z₂.2.1| := by
        have h1 := abs_sub ((z₁.1 - z₂.1) * z₁.2.2 + z₂.1 * (z₁.2.2 - z₂.2.2))
          (c * (z₁.2.1 - z₂.2.1))
        have h2 := abs_add_le ((z₁.1 - z₂.1) * z₁.2.2) (z₂.1 * (z₁.2.2 - z₂.2.2))
        rw [abs_mul, abs_of_pos hc] at h1
        rw [abs_mul, abs_mul] at h2
        linarith
      have h2L : 2 * M + c ≤ L_val := le_trans (le_max_right _ _) (le_max_left _ _)
      have hbd2 : |z₁.1 - z₂.1| * |z₁.2.2| + |z₂.1| * |z₁.2.2 - z₂.2.2| + c * |z₁.2.1 - z₂.2.1| ≤
          ‖z₁ - z₂‖ * M + M * ‖z₁ - z₂‖ + c * ‖z₁ - z₂‖ := by
        gcongr
        · exact hz₁.2.2.2.2
        · exact hz₂.2.1
      calc |(z₁.1 - z₂.1) * z₁.2.2 + z₂.1 * (z₁.2.2 - z₂.2.2) - c * (z₁.2.1 - z₂.2.1)|
          ≤ ‖z₁ - z₂‖ * M + M * ‖z₁ - z₂‖ + c * ‖z₁ - z₂‖ := htri.trans hbd2
        _ = (2 * M + c) * ‖z₁ - z₂‖ := by ring
        _ ≤ L_val * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right h2L (norm_nonneg _)
    have hc3 : ‖(F z₁ - F z₂).2.2‖ ≤ L_val * ‖z₁ - z₂‖ := by
      rw [Real.norm_eq_abs]
      set N₁ := c * (1 - z₁.2.2) - z₁.2.1 - c * z₁.1
      set N₂ := c * (1 - z₂.2.2) - z₂.2.1 - c * z₂.1
      set Q₁ := D * z₁.1 * z₁.2.2
      set Q₂ := D * z₂.1 * z₂.2.2
      have hQ₁_ge : D * u_min * w_min ≤ Q₁ := by
        have h1 : D * u_min ≤ D * z₁.1 := mul_le_mul_of_nonneg_left hz₁.1 hD.le
        exact mul_le_mul h1 hz₁.2.2.2.1 hw_min_pos.le (mul_pos hD (hu_min_pos.trans_le hz₁.1)).le
      have hQ₂_ge : D * u_min * w_min ≤ Q₂ := by
        have h1 : D * u_min ≤ D * z₂.1 := mul_le_mul_of_nonneg_left hz₂.1 hD.le
        exact mul_le_mul h1 hz₂.2.2.2.1 hw_min_pos.le (mul_pos hD (hu_min_pos.trans_le hz₂.1)).le
      have hQ_pos : 0 < D * u_min * w_min := mul_pos (mul_pos hD hu_min_pos) hw_min_pos
      have hQ₁_pos : 0 < Q₁ := hQ_pos.trans_le hQ₁_ge
      have hQ₂_pos : 0 < Q₂ := hQ_pos.trans_le hQ₂_ge
      have hdiv_eq : N₁ / Q₁ - N₂ / Q₂ = (N₁ - N₂) / Q₁ + N₂ * (Q₂ - Q₁) / (Q₁ * Q₂) := by
        field_simp [hQ₁_pos.ne', hQ₂_pos.ne']; ring
      have hNdiff : |N₁ - N₂| ≤ (2 * c + 1) * ‖z₁ - z₂‖ := by
        have hEq : N₁ - N₂ = -c * (z₁.2.2 - z₂.2.2) - (z₁.2.1 - z₂.2.1) - c * (z₁.1 - z₂.1) := by
          dsimp [N₁, N₂]; ring
        rw [hEq]
        have h1 := abs_sub (-c * (z₁.2.2 - z₂.2.2) - (z₁.2.1 - z₂.2.1)) (c * (z₁.1 - z₂.1))
        have h2 := abs_sub (-c * (z₁.2.2 - z₂.2.2)) (z₁.2.1 - z₂.2.1)
        rw [abs_mul, abs_neg, abs_of_pos hc] at h2
        rw [abs_mul, abs_of_pos hc] at h1
        have h3 : c * |z₁.2.2 - z₂.2.2| + |z₁.2.1 - z₂.2.1| + c * |z₁.1 - z₂.1| ≤
            c * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ + c * ‖z₁ - z₂‖ := by gcongr
        linarith
      have hN₂_bd : |N₂| ≤ A_num := by
        dsimp [N₂, A_num]
        have h1 := abs_sub (c * (1 - z₂.2.2) - z₂.2.1) (c * z₂.1)
        have h2 := abs_sub (c * (1 - z₂.2.2)) z₂.2.1
        rw [abs_mul, abs_of_pos hc] at h1 h2
        have h3 : |1 - z₂.2.2| ≤ 1 + |z₂.2.2| := by simpa using abs_sub (1 : ℝ) z₂.2.2
        have h4 : c * (1 + |z₂.2.2|) + |z₂.2.1| + c * |z₂.1| ≤ c * (1 + M) + M + c * M := by
          gcongr
          · exact hz₂.2.2.2.2
          · exact hz₂.2.2.1
          · exact hz₂.2.1
        nlinarith [hc]
      have hQdiff : |Q₂ - Q₁| ≤ (2 * D * M) * ‖z₁ - z₂‖ := by
        have hEq : Q₂ - Q₁ = D * (z₂.1 - z₁.1) * z₂.2.2 + D * z₁.1 * (z₂.2.2 - z₁.2.2) := by
          dsimp [Q₁, Q₂]; ring
        rw [hEq]
        calc |D * (z₂.1 - z₁.1) * z₂.2.2 + D * z₁.1 * (z₂.2.2 - z₁.2.2)|
            ≤ |D * (z₂.1 - z₁.1) * z₂.2.2| + |D * z₁.1 * (z₂.2.2 - z₁.2.2)| := abs_add_le _ _
          _ = D * |z₁.1 - z₂.1| * |z₂.2.2| + D * |z₁.1| * |z₁.2.2 - z₂.2.2| := by
              rw [abs_mul, abs_mul, abs_of_pos hD, abs_sub_comm z₂.1,
                abs_mul, abs_mul, abs_of_pos hD, abs_sub_comm z₂.2.2]
          _ ≤ D * ‖z₁ - z₂‖ * M + D * M * ‖z₁ - z₂‖ := by
              gcongr
              · exact hz₂.2.2.2.2
              · exact hz₁.2.1
          _ = (2 * D * M) * ‖z₁ - z₂‖ := by ring
      have h3L :
          (2 * c + 1) / (D * u_min * w_min) + (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2 ≤
            L_val := le_max_right _ _
      change |N₁ / Q₁ - N₂ / Q₂| ≤ L_val * ‖z₁ - z₂‖
      rw [hdiv_eq]
      have ht1 : |(N₁ - N₂) / Q₁| ≤ (2 * c + 1) / (D * u_min * w_min) * ‖z₁ - z₂‖ := by
        rw [abs_div, abs_of_pos hQ₁_pos]
        calc |N₁ - N₂| / Q₁ ≤ ((2 * c + 1) * ‖z₁ - z₂‖) / (D * u_min * w_min) :=
              div_le_div₀ (by positivity) hNdiff hQ_pos hQ₁_ge
          _ = (2 * c + 1) / (D * u_min * w_min) * ‖z₁ - z₂‖ := by ring
      have ht2 : |N₂ * (Q₂ - Q₁) / (Q₁ * Q₂)| ≤
          (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2 * ‖z₁ - z₂‖ := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hQ₁_pos hQ₂_pos)]
        have hnum : |N₂| * |Q₂ - Q₁| ≤ A_num * (2 * D * M) * ‖z₁ - z₂‖ := by
          calc |N₂| * |Q₂ - Q₁| ≤ A_num * ((2 * D * M) * ‖z₁ - z₂‖) :=
                mul_le_mul hN₂_bd hQdiff (abs_nonneg _) (by positivity)
            _ = A_num * (2 * D * M) * ‖z₁ - z₂‖ := by ring
        have hden : (D * u_min * w_min) ^ 2 ≤ Q₁ * Q₂ := by
          rw [sq]; exact mul_le_mul hQ₁_ge hQ₂_ge hQ_pos.le hQ₁_pos.le
        calc |N₂| * |Q₂ - Q₁| / (Q₁ * Q₂)
            ≤ (A_num * (2 * D * M) * ‖z₁ - z₂‖) / (D * u_min * w_min) ^ 2 :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hQ_pos) hden
          _ = (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2 * ‖z₁ - z₂‖ := by ring
      calc |(N₁ - N₂) / Q₁ + N₂ * (Q₂ - Q₁) / (Q₁ * Q₂)|
          ≤ |(N₁ - N₂) / Q₁| + |N₂ * (Q₂ - Q₁) / (Q₁ * Q₂)| := abs_add_le _ _
        _ ≤ ((2 * c + 1) / (D * u_min * w_min) +
              (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2) * ‖z₁ - z₂‖ := by linarith
        _ ≤ L_val * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right h3L (norm_nonneg _)
    exact max_le hc1 (max_le hc2 hc3)
  have hy₁_deriv : ∀ ξ ∈ Ico ξ₁ b, HasDerivWithinAt y₁ (F (y₁ ξ)) (Ici ξ) ξ := fun ξ hξ ↦ by
    have hξ_a : ξ < a₁ := hξ.2.trans hb₁
    have hdη : HasDerivAt η₁ (deriv η₁ ξ) ξ :=
      ((h₁.hη_C2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Iio.mem_nhds hξ_a)).hasDerivAt
    have hdη' : HasDerivAt (deriv η₁) (η₁ ξ * β₁ ξ - c * deriv η₁ ξ) ξ :=
      (((hη₁'_C1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Iio.mem_nhds hξ_a)).hasDerivAt).congr_deriv (by linarith [h₁.hη_ode ξ hξ_a])
    have hdβ : HasDerivAt β₁
        ((c * (1 - β₁ ξ) - deriv η₁ ξ - c * η₁ ξ) / (D * η₁ ξ * β₁ ξ)) ξ := by
      refine (h₁.hβ_diff ξ hξ_a).hasDerivAt.congr_deriv ?_
      have hden : D * η₁ ξ * β₁ ξ ≠ 0 :=
        (mul_pos (mul_pos hD (h₁.hpos ξ hξ_a).1) (h₁.hpos ξ hξ_a).2.2.1).ne'
      rw [eq_div_iff hden]; linarith [h₁.hfi ξ hξ_a]
    exact (HasDerivAt.prodMk hdη (HasDerivAt.prodMk hdη' hdβ)).hasDerivWithinAt
  have hy₂_deriv : ∀ ξ ∈ Ico ξ₁ b, HasDerivWithinAt y₂ (F (y₂ ξ)) (Ici ξ) ξ := fun ξ hξ ↦ by
    have hξ_a : ξ + h < a₂ := by linarith [hξ.2, hb₂]
    have hsh : HasDerivAt (fun s ↦ s + h) 1 ξ := (hasDerivAt_id ξ).add_const h
    have hdη : HasDerivAt (fun s ↦ η₂ (s + h)) (deriv η₂ (ξ + h)) ξ := by
      simpa [Function.comp_def] using
        (((h₂.hη_C2.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Iio.mem_nhds hξ_a)).hasDerivAt).comp ξ hsh
    have hdη' : HasDerivAt (fun s ↦ deriv η₂ (s + h))
        (η₂ (ξ + h) * β₂ (ξ + h) - c * deriv η₂ (ξ + h)) ξ := by
      have h0 := (((hη₂'_C1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Iio.mem_nhds hξ_a)).hasDerivAt).comp ξ hsh
      refine h0.congr_deriv ?_
      have := h₂.hη_ode (ξ + h) hξ_a; linarith
    have hdβ : HasDerivAt (fun s ↦ β₂ (s + h))
        ((c * (1 - β₂ (ξ + h)) - deriv η₂ (ξ + h) - c * η₂ (ξ + h)) /
          (D * η₂ (ξ + h) * β₂ (ξ + h))) ξ := by
      have h0 := (h₂.hβ_diff (ξ + h) hξ_a).hasDerivAt.comp ξ hsh
      refine h0.congr_deriv ?_
      have hden : D * η₂ (ξ + h) * β₂ (ξ + h) ≠ 0 :=
        (mul_pos (mul_pos hD (h₂.hpos (ξ + h) hξ_a).1) (h₂.hpos (ξ + h) hξ_a).2.2.1).ne'
      rw [mul_one, eq_div_iff hden]; linarith [h₂.hfi (ξ + h) hξ_a]
    exact (HasDerivAt.prodMk hdη (HasDerivAt.prodMk hdη' hdβ)).hasDerivWithinAt
  have hinit : y₁ ξ₁ = y₂ ξ₁ := by
    dsimp [y₁, y₂]; exact Prod.ext hη_eq (Prod.ext hη'_eq hβ_eq)
  have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ F z) (s := fun _ ↦ box)
    (fun _ _ ↦ hF_lip) hy₁_cont hy₁_deriv (fun ξ hξ ↦ hy₁_mem ξ ⟨hξ.1, hξ.2.le⟩)
    hy₂_cont hy₂_deriv (fun ξ hξ ↦ hy₂_mem ξ ⟨hξ.1, hξ.2.le⟩) hinit
  intro ξ hξ
  have heq := huniq hξ
  exact ⟨congrArg Prod.fst heq, congrArg (fun z ↦ z.2.2) heq⟩

/-- Master uniqueness-up-to-shift theorem for any two `DesingCore` solutions on `Iio a₁` and
`Iio a₂`. -/
private lemma desingCore_unique_up_to_shift {D c a₁ a₂ : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η₁ β₁ η₂ β₂ : ℝ → ℝ}
    (h₁ : DesingCore D c a₁ η₁ β₁) (h₂ : DesingCore D c a₂ η₂ β₂) :
    ∃ h : ℝ, ∀ ξ : ℝ, ξ < a₁ → ξ + h < a₂ → η₁ ξ = η₂ (ξ + h) ∧ β₁ ξ = β₂ (ξ + h) := by
  obtain ⟨ξ₀₁, hξ₀₁_a, u₀₁, hu₀₁_neg, Ψ₁, p₁, q₁, r₁, hdes₁, hΨ₁_lt, _, _, hΨ₁_d, hΨ₁_surj,
    hpqr₁⟩ := desingCore_exists_desingSol hD hc h₁
  obtain ⟨ξ₀₂, hξ₀₂_a, u₀₂, hu₀₂_neg, Ψ₂, p₂, q₂, r₂, hdes₂, hΨ₂_lt, _, _, hΨ₂_d, _,
    hpqr₂⟩ := desingCore_exists_desingSol hD hc h₂
  set u₀ : ℝ := min u₀₁ u₀₂
  have hdes₁_u := isDesingSol_iff.mp hdes₁
  have hdes₂_u := isDesingSol_iff.mp hdes₂
  have hdes₁' : IsDesingSol D c u₀ p₁ q₁ r₁ := isDesingSol_iff.mpr
    ⟨fun u hu ↦ hdes₁_u.1 u (hu.trans (min_le_left _ _)),
     fun u hu ↦ hdes₁_u.2.1 u (hu.trans (min_le_left _ _)),
     fun u hu ↦ hdes₁_u.2.2.1 u (hu.trans (min_le_left _ _)),
     hdes₁_u.2.2.2.1, hdes₁_u.2.2.2.2.1, hdes₁_u.2.2.2.2.2.1,
     fun u hu ↦ hdes₁_u.2.2.2.2.2.2 u (hu.trans (min_le_left _ _))⟩
  have hdes₂' : IsDesingSol D c u₀ p₂ q₂ r₂ := isDesingSol_iff.mpr
    ⟨fun u hu ↦ hdes₂_u.1 u (hu.trans (min_le_right _ _)),
     fun u hu ↦ hdes₂_u.2.1 u (hu.trans (min_le_right _ _)),
     fun u hu ↦ hdes₂_u.2.2.1 u (hu.trans (min_le_right _ _)),
     hdes₂_u.2.2.2.1, hdes₂_u.2.2.2.2.1, hdes₂_u.2.2.2.2.2.1,
     fun u hu ↦ hdes₂_u.2.2.2.2.2.2 u (hu.trans (min_le_right _ _))⟩
  obtain ⟨b₁, hb₁_u₀, b₂, hb₂_u₀, hmatch⟩ := isDesingSol_unique_up_to_shift hD hc hdes₁' hdes₂'
  set ξ₁_star : ℝ := Ψ₁ b₁
  set ξ₂_star : ℝ := Ψ₂ b₂
  set h : ℝ := ξ₂_star - ξ₁_star
  -- Prove `Ψ₂ (b₂ + Δ) = Ψ₁ (b₁ + Δ) + h` for all `Δ ≤ 0`.
  have hΨ_shift : ∀ Δ ≤ (0 : ℝ), Ψ₂ (b₂ + Δ) = Ψ₁ (b₁ + Δ) + h := by
    let g : ℝ → ℝ := fun Δ ↦ Ψ₂ (b₂ + Δ) - Ψ₁ (b₁ + Δ)
    have hg_deriv : ∀ Δ ≤ (0 : ℝ), HasDerivAt g 0 Δ := fun Δ hΔ ↦ by
      have hb₁Δ_u₀₁ : b₁ + Δ ≤ u₀₁ := by linarith [min_le_left u₀₁ u₀₂]
      have hb₂Δ_u₀₂ : b₂ + Δ ≤ u₀₂ := by linarith [min_le_right u₀₁ u₀₂]
      have hd1 := (hΨ₁_d (b₁ + Δ) (lt_of_le_of_lt hb₁Δ_u₀₁ hu₀₁_neg)).comp Δ
        ((hasDerivAt_id Δ).const_add b₁)
      have hd2 := (hΨ₂_d (b₂ + Δ) (lt_of_le_of_lt hb₂Δ_u₀₂ hu₀₂_neg)).comp Δ
        ((hasDerivAt_id Δ).const_add b₂)
      refine (hd2.sub hd1).congr_deriv ?_
      have hm := hmatch Δ hΔ
      have hp1 := hpqr₁ (b₁ + Δ) hb₁Δ_u₀₁
      have hp2 := hpqr₂ (b₂ + Δ) hb₂Δ_u₀₂
      have hη_eq : η₁ (Ψ₁ (b₁ + Δ)) = η₂ (Ψ₂ (b₂ + Δ)) := by linarith [hp1.2.1, hp2.2.1, hm.2.1]
      have hβ_eq : β₁ (Ψ₁ (b₁ + Δ)) = β₂ (Ψ₂ (b₂ + Δ)) := by
        have h1 : β₁ (Ψ₁ (b₁ + Δ)) = p₁ (b₁ + Δ) + r₁ (b₁ + Δ) + 1 := by
          rw [hp1.1, hp1.2.2, neg_div]; ring
        have h2 : β₂ (Ψ₂ (b₂ + Δ)) = p₂ (b₂ + Δ) + r₂ (b₂ + Δ) + 1 := by
          rw [hp2.1, hp2.2.2, neg_div]; ring
        linarith [hm.1, hm.2.2]
      rw [mul_one, mul_one, hη_eq, hβ_eq, sub_self]
    intro Δ hΔ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hg_deriv s (by rw [Set.uIcc_of_le hΔ] at hs; exact hs.2))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    dsimp [g] at hftc
    rw [add_zero, add_zero] at hftc
    linarith
  have hb₁_neg : b₁ < 0 := lt_of_le_of_lt (hb₁_u₀.trans (min_le_left _ _)) hu₀₁_neg
  have hb₂_neg : b₂ < 0 := lt_of_le_of_lt (hb₂_u₀.trans (min_le_right _ _)) hu₀₂_neg
  have hξ₁_lt_a₁ : ξ₁_star < a₁ := (hΨ₁_lt b₁ hb₁_neg).trans hξ₀₁_a
  have hξ₂_lt_a₂ : ξ₂_star < a₂ := (hΨ₂_lt b₂ hb₂_neg).trans hξ₀₂_a
  have hleft : ∀ ξ ≤ ξ₁_star, η₁ ξ = η₂ (ξ + h) ∧ deriv η₁ ξ = deriv η₂ (ξ + h) ∧
      β₁ ξ = β₂ (ξ + h) := fun ξ hξ ↦ by
    have hξ_lt : ξ < ξ₀₁ := lt_of_le_of_lt hξ (hΨ₁_lt b₁ hb₁_neg)
    obtain ⟨u, hu_neg, hu_eq⟩ := hΨ₁_surj ξ hξ_lt
    have hu_le : u ≤ b₁ := by
      by_contra hgt
      have hlt : b₁ < u := not_le.mp hgt
      have hΨ₁_mono : StrictMonoOn Ψ₁ (Iio 0) :=
        strictMonoOn_of_deriv_pos (convex_Iio 0)
          (fun v hv ↦ (hΨ₁_d v hv).continuousAt.continuousWithinAt)
          (by rw [interior_Iio]; intro v hv
              rw [(hΨ₁_d v hv).deriv]
              exact mul_pos (mul_pos hD (h₁.hpos _ ((hΨ₁_lt v hv).trans hξ₀₁_a)).1)
                (h₁.hpos _ ((hΨ₁_lt v hv).trans hξ₀₁_a)).2.2.1)
      have := hΨ₁_mono hb₁_neg hu_neg hlt
      linarith
    set Δ : ℝ := u - b₁
    have hΔ : Δ ≤ 0 := sub_nonpos.mpr hu_le
    have hb₁Δ : b₁ + Δ = u := by dsimp [Δ]; ring
    have hΨ₂_eq : Ψ₂ (b₂ + Δ) = ξ + h := by
      have := hΨ_shift Δ hΔ; rw [hb₁Δ, hu_eq] at this; exact this
    have hm := hmatch Δ hΔ
    rw [hb₁Δ] at hm
    have hp1 := hpqr₁ (b₁ + Δ) (by linarith [min_le_left u₀₁ u₀₂])
    have hp2 := hpqr₂ (b₂ + Δ) (by linarith [min_le_right u₀₁ u₀₂])
    rw [hb₁Δ, hu_eq] at hp1
    rw [hΨ₂_eq] at hp2
    have hη_eq : η₁ ξ = η₂ (ξ + h) := by linarith [hp1.2.1, hp2.2.1, hm.2.1]
    have hη'_eq : deriv η₁ ξ = deriv η₂ (ξ + h) := by
      have hdiv : deriv η₁ ξ / c = deriv η₂ (ξ + h) / c := by
        have hp1' := hp1.1; have hp2' := hp2.1; rw [neg_div] at hp1' hp2'
        linarith [hm.1, hη_eq]
      exact (div_left_inj₀ hc.ne').mp hdiv
    have hβ_eq : β₁ ξ = β₂ (ξ + h) := by
      have h1 : β₁ ξ = p₁ u + r₁ u + 1 := by
        rw [hp1.1, hp1.2.2, neg_div]; ring
      have h2 : β₂ (ξ + h) = p₂ (b₂ + Δ) + r₂ (b₂ + Δ) + 1 := by
        rw [hp2.1, hp2.2.2, neg_div]; ring
      linarith [hm.1, hm.2.2]
    exact ⟨hη_eq, hη'_eq, hβ_eq⟩
  refine ⟨h, fun ξ hξ₁ hξ₂ ↦ ?_⟩
  rcases le_or_gt ξ ξ₁_star with hle | hgt
  · exact ⟨(hleft ξ hle).1, (hleft ξ hle).2.2⟩
  · have h0 := hleft ξ₁_star le_rfl
    exact desingCore_eqOn_right hD hc h₁ h₂ hgt.le hξ₁ hξ₂ h0.1 h0.2.1 h0.2.2 ξ ⟨hgt.le, le_rfl⟩

end DesingBridge

section UniquenessTheorems

private lemma desingCore_of_semiWavefront_Iio {D c a : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c (Iio a) η β) (hβ_pos : ∀ ξ < a, 0 < β ξ) :
    DesingCore D c a η β := by
  obtain ⟨_, _, _, _, hode, _, hlbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  obtain ⟨hη_C2, hode_eq⟩ := isNutrientODE_iff.mp hode
  have hprops := semiWavefront_Iio_props hD hc hsw hβ_pos
  have hfi := semiWavefront_first_integral_Iio hD hc hsw hβ_pos
  refine ⟨hη_C2, fun ξ hξ ↦ ?_, fun ξ hξ ↦ (hprops.2.2 ξ hξ).2.2.2.2.1, hfi,
    fun ξ hξ ↦ ⟨(hprops.2.2 ξ hξ).1, (hprops.2.2 ξ hξ).2.1, (hprops.2.2 ξ hξ).2.2.1,
      (hprops.2.2 ξ hξ).2.2.2.1, (hprops.2.2 ξ hξ).2.2.2.2.2⟩,
    (hasLeftBC_iff.mp hlbc).1, hprops.1, (hasLeftBC_iff.mp hlbc).2⟩
  have heq : derivWithin η (Iio a) =ᶠ[𝓝 ξ] deriv η := by
    filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs
    exact derivWithin_of_isOpen isOpen_Iio hs
  have h0 := hode_eq ξ hξ
  rw [derivWithin_of_isOpen isOpen_Iio hξ, derivWithin_of_isOpen isOpen_Iio hξ,
    heq.deriv_eq] at h0
  linarith [h0]

private lemma desingCore_of_semiWavefront_Iic {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hsw : IsSemiWavefrontNeg D c (Iic 0) η β) (hβ0 : 0 < β 0) :
    DesingCore D c 0 η β := by
  obtain ⟨_, _, _, hβ_anti, hode, _, hlbc⟩ := isSemiWavefrontNeg_iff.mp hsw
  obtain ⟨hη_C2, hode_eq⟩ := isNutrientODE_iff.mp hode
  have hβ_pos : ∀ ξ ≤ 0, 0 < β ξ := fun ξ hξ ↦ lt_of_lt_of_le hβ0 (hβ_anti hξ le_rfl hξ)
  have hprops := semiWavefront_Iic_props hD hc hsw hβ_pos
  have hfi := semiWavefront_first_integral_Iic hD hc hsw hβ_pos
  refine ⟨hη_C2.mono Iio_subset_Iic_self, fun ξ hξ ↦ ?_,
    fun ξ hξ ↦ (hprops.2.2.1 ξ hξ).2.2.2.2.1, hfi.1,
    fun ξ hξ ↦ ⟨(hprops.2.2.1 ξ hξ).1, (hprops.2.2.1 ξ hξ).2.1, (hprops.2.2.1 ξ hξ).2.2.1,
      (hprops.2.2.1 ξ hξ).2.2.2.1, (hprops.2.2.1 ξ hξ).2.2.2.2.2⟩,
    (hasLeftBC_iff.mp hlbc).1, hprops.1, (hasLeftBC_iff.mp hlbc).2⟩
  have hnhds : Iic (0 : ℝ) ∈ 𝓝 ξ :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds hξ) Iio_subset_Iic_self
  have heq : derivWithin η (Iic 0) =ᶠ[𝓝 ξ] deriv η := by
    filter_upwards [isOpen_Iio.mem_nhds hξ] with s hs
    exact derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Iio.mem_nhds hs)
      Iio_subset_Iic_self)
  have h0 := hode_eq ξ hξ.le
  rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, heq.deriv_eq] at h0
  linarith [h0]

/-- Uniqueness up to shift for negative-half-line semi-wavefronts on `Iio a₁` and `Iio a₂`
with positive bacteria profiles. -/
theorem semiWavefront_Iio_unique_up_to_shift {D c a₁ a₂ : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η₁ β₁ η₂ β₂ : ℝ → ℝ}
    (hsw₁ : IsSemiWavefrontNeg D c (Iio a₁) η₁ β₁) (hβ₁ : ∀ ξ < a₁, 0 < β₁ ξ)
    (hsw₂ : IsSemiWavefrontNeg D c (Iio a₂) η₂ β₂) (hβ₂ : ∀ ξ < a₂, 0 < β₂ ξ) :
    ∃ h : ℝ, ∀ ξ : ℝ, ξ < a₁ → ξ + h < a₂ → η₁ ξ = η₂ (ξ + h) ∧ β₁ ξ = β₂ (ξ + h) :=
  desingCore_unique_up_to_shift hD hc
    (desingCore_of_semiWavefront_Iio hD hc hsw₁ hβ₁)
    (desingCore_of_semiWavefront_Iio hD hc hsw₂ hβ₂)

/-- Proposition `prop-uniq`: for every `c > 0`, any two semi-wavefronts on `(-∞, 0]` (with
`β₁(0) > 0`, `β₂(0) > 0`) coincide up to a horizontal shift on their common domain
`(-∞, min 0 (-h)]`. -/
theorem semiWavefront_Iic_unique_up_to_shift {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η₁ β₁ η₂ β₂ : ℝ → ℝ}
    (hsw₁ : IsSemiWavefrontNeg D c (Iic 0) η₁ β₁) (hβ₁ : 0 < β₁ 0)
    (hsw₂ : IsSemiWavefrontNeg D c (Iic 0) η₂ β₂) (hβ₂ : 0 < β₂ 0) :
    ∃ h : ℝ, ∀ ξ ≤ min 0 (-h), η₁ ξ = η₂ (ξ + h) ∧ β₁ ξ = β₂ (ξ + h) := by
  obtain ⟨h, hopen⟩ := desingCore_unique_up_to_shift hD hc
    (desingCore_of_semiWavefront_Iic hD hc hsw₁ hβ₁)
    (desingCore_of_semiWavefront_Iic hD hc hsw₂ hβ₂)
  refine ⟨h, fun ξ hξ ↦ ?_⟩
  rcases eq_or_lt_of_le hξ with rfl | hlt
  · set m : ℝ := min 0 (-h)
    have hm_le0 : m ≤ 0 := min_le_left 0 (-h)
    have hm_h : m + h ≤ 0 := by linarith [min_le_right (0 : ℝ) (-h)]
    have hη₁_c : ContinuousWithinAt η₁ (Iio m) m :=
      ((isNutrientODE_iff.mp (isSemiWavefrontNeg_iff.mp hsw₁).2.2.2.2.1).1.continuousOn m
        hm_le0).mono fun _ hx ↦ le_trans (le_of_lt hx) hm_le0
    have hη₂_c : ContinuousWithinAt (fun s ↦ η₂ (s + h)) (Iio m) m := by
      have hc_on : ContinuousOn (fun s ↦ η₂ (s + h)) (Iic m) :=
        (isNutrientODE_iff.mp (isSemiWavefrontNeg_iff.mp hsw₂).2.2.2.2.1).1.continuousOn.comp
          (continuous_id.add continuous_const).continuousOn
          (fun s hs ↦ show s + h ≤ 0 by linarith [mem_Iic.mp hs])
      exact (hc_on m le_rfl).mono Iio_subset_Iic_self
    have hβ₁_c : ContinuousWithinAt β₁ (Iio m) m :=
      ((isBacteriaWeak_iff.mp (isSemiWavefrontNeg_iff.mp hsw₁).2.2.2.2.2.1).1 m
        hm_le0).mono fun _ hx ↦ le_trans (le_of_lt hx) hm_le0
    have hβ₂_c : ContinuousWithinAt (fun s ↦ β₂ (s + h)) (Iio m) m := by
      have hc_on : ContinuousOn (fun s ↦ β₂ (s + h)) (Iic m) :=
        (isBacteriaWeak_iff.mp (isSemiWavefrontNeg_iff.mp hsw₂).2.2.2.2.2.1).1.comp
          (continuous_id.add continuous_const).continuousOn
          (fun s hs ↦ show s + h ≤ 0 by linarith [mem_Iic.mp hs])
      exact (hc_on m le_rfl).mono Iio_subset_Iic_self
    have hη_eq : η₁ m = η₂ (m + h) := tendsto_nhds_unique hη₁_c (hη₂_c.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hopen s (lt_of_lt_of_le hs hm_le0) (by linarith [hs.out])).1.symm))
    have hβ_eq : β₁ m = β₂ (m + h) := tendsto_nhds_unique hβ₁_c (hβ₂_c.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hopen s (lt_of_lt_of_le hs hm_le0) (by linarith [hs.out])).2.symm))
    exact ⟨hη_eq, hβ_eq⟩
  · exact hopen ξ (lt_of_lt_of_le hlt (min_le_left _ _))
      (by linarith [lt_of_lt_of_le hlt (min_le_right _ _)])

/-- Corollary of `prop-uniq`: two semi-wavefronts on `(-∞, 0]` with the same boundary value
`η₁(0) = η₂(0)` coincide identically on `(-∞, 0]`. -/
theorem semiWavefront_Iic_unique_of_eq_zero {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η₁ β₁ η₂ β₂ : ℝ → ℝ}
    (hsw₁ : IsSemiWavefrontNeg D c (Iic 0) η₁ β₁) (hβ₁ : 0 < β₁ 0)
    (hsw₂ : IsSemiWavefrontNeg D c (Iic 0) η₂ β₂) (hβ₂ : 0 < β₂ 0)
    (hη0 : η₁ 0 = η₂ 0) :
    ∀ ξ ≤ 0, η₁ ξ = η₂ ξ ∧ β₁ ξ = β₂ ξ := by
  obtain ⟨h, hshift⟩ := semiWavefront_Iic_unique_up_to_shift hD hc hsw₁ hβ₁ hsw₂ hβ₂
  have hη₁_mono : StrictMonoOn η₁ (Iic 0) := by
    have hcore := desingCore_of_semiWavefront_Iic hD hc hsw₁ hβ₁
    exact strictMonoOn_of_deriv_pos (convex_Iic 0)
      (isNutrientODE_iff.mp (isSemiWavefrontNeg_iff.mp hsw₁).2.2.2.2.1).1.continuousOn
      (by rw [interior_Iic]; exact fun ξ hξ ↦ (hcore.hpos ξ hξ).2.1)
  have hη₂_mono : StrictMonoOn η₂ (Iic 0) := by
    have hcore := desingCore_of_semiWavefront_Iic hD hc hsw₂ hβ₂
    exact strictMonoOn_of_deriv_pos (convex_Iic 0)
      (isNutrientODE_iff.mp (isSemiWavefrontNeg_iff.mp hsw₂).2.2.2.2.1).1.continuousOn
      (by rw [interior_Iic]; exact fun ξ hξ ↦ (hcore.hpos ξ hξ).2.1)
  have hh0 : h = 0 := by
    rcases lt_trichotomy h 0 with hneg | rfl | hpos
    · have h0 := (hshift 0 (le_min le_rfl (by linarith))).1
      rw [zero_add] at h0
      have hlt : η₂ h < η₂ 0 := hη₂_mono hneg.le le_rfl hneg
      linarith
    · rfl
    · have h0 := (hshift (-h) (le_min (by linarith) le_rfl)).1
      rw [neg_add_cancel] at h0
      have hlt : η₁ (-h) < η₁ 0 := hη₁_mono (by linarith : -h ≤ 0) le_rfl (by linarith)
      linarith
  subst hh0
  intro ξ hξ
  simpa using hshift ξ (le_min hξ (by linarith))

/-- Theorem 1 (`th-1`): for every `D > 0` and every wave speed `c > 0`, system `(1.1)` admits a
semi-wavefront `(η, β)` on `(-∞, 0]` with `β(0) > 0`, `η' > 0`, and `β' < 0` on `(-∞, 0]`,
and any two such semi-wavefronts coincide up to a horizontal shift. -/
theorem theorem1_semiWavefront {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    (∃ η β : ℝ → ℝ,
      IsSemiWavefrontNeg D c (Iic 0) η β ∧
      0 < β 0 ∧
      (∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ) ∧
      (∀ ξ ≤ 0, derivWithin β (Iic 0) ξ < 0)) ∧
    (∀ η₁ β₁ η₂ β₂ : ℝ → ℝ,
      IsSemiWavefrontNeg D c (Iic 0) η₁ β₁ → 0 < β₁ 0 →
      IsSemiWavefrontNeg D c (Iic 0) η₂ β₂ → 0 < β₂ 0 →
      ∃ h : ℝ, ∀ ξ ≤ min 0 (-h), η₁ ξ = η₂ (ξ + h) ∧ β₁ ξ = β₂ (ξ + h)) :=
  ⟨exists_semiWavefront_Iic hD hc,
   fun _ _ _ _ hsw₁ hβ₁ hsw₂ hβ₂ ↦ semiWavefront_Iic_unique_up_to_shift hD hc hsw₁ hβ₁ hsw₂ hβ₂⟩

/-- Helper: if `η` solves `η'' + c η' = 0` on `[t, ∞)` with `η` `C²` on `ℝ`, then `η` is uniquely
determined on `[t, ∞)` by `η(t)` and `η'(t)`. -/
private lemma nutrient_eq_on_Ici_of_zero_beta {c t : ℝ} {η₁ η₂ : ℝ → ℝ}
    (hη₁_C2 : ContDiff ℝ 2 η₁) (hη₂_C2 : ContDiff ℝ 2 η₂)
    (hode₁ : ∀ ξ ≥ t, deriv (deriv η₁) ξ + c * deriv η₁ ξ = 0)
    (hode₂ : ∀ ξ ≥ t, deriv (deriv η₂) ξ + c * deriv η₂ ξ = 0)
    (hval : η₁ t = η₂ t) (hder : deriv η₁ t = deriv η₂ t) :
    ∀ ξ ≥ t, η₁ ξ = η₂ ξ := by
  let g : ℝ → ℝ := fun ξ ↦ deriv η₁ ξ - deriv η₂ ξ
  let H : ℝ → ℝ := fun ξ ↦ Real.exp (c * ξ) * g ξ
  have hη₁'_C1 : ContDiff ℝ 1 (deriv η₁) := ContDiff.deriv' hη₁_C2
  have hη₂'_C1 : ContDiff ℝ 1 (deriv η₂) := ContDiff.deriv' hη₂_C2
  have hH_d : ∀ ξ ≥ t, HasDerivAt H 0 ξ := fun ξ hξ ↦ by
    have he := ((hasDerivAt_id ξ).const_mul c).exp
    have hg := (hη₁'_C1.differentiable one_ne_zero ξ).hasDerivAt.sub
      (hη₂'_C1.differentiable one_ne_zero ξ).hasDerivAt
    refine (he.mul hg).congr_deriv ?_
    have h1 := hode₁ ξ hξ; have h2 := hode₂ ξ hξ
    dsimp [g]
    calc Real.exp (c * ξ) * (c * 1) * (deriv η₁ ξ - deriv η₂ ξ) +
          Real.exp (c * ξ) * (deriv (deriv η₁) ξ - deriv (deriv η₂) ξ)
        = Real.exp (c * ξ) * ((deriv (deriv η₁) ξ + c * deriv η₁ ξ) -
            (deriv (deriv η₂) ξ + c * deriv η₂ ξ)) := by ring
      _ = 0 := by rw [h1, h2, sub_self, mul_zero]
  have hg0 : ∀ ξ ≥ t, deriv η₁ ξ = deriv η₂ ξ := fun ξ hξ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hH_d s (by rw [Set.uIcc_of_le hξ] at hs; exact hs.1))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    have hHt : H t = 0 := by dsimp [H, g]; rw [hder, sub_self, mul_zero]
    have hHξ : H ξ = 0 := by linarith
    have hg_eq : g ξ = 0 := (mul_eq_zero.mp hHξ).resolve_left (Real.exp_pos _).ne'
    exact sub_eq_zero.mp hg_eq
  intro ξ hξ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ by
      have hs' : t ≤ s := by rw [Set.uIcc_of_le hξ] at hs; exact hs.1
      have hd := (hη₁_C2.differentiable (by norm_num) s).hasDerivAt.sub
        (hη₂_C2.differentiable (by norm_num) s).hasDerivAt
      rwa [hg0 s hs', sub_self] at hd)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Pi.sub_apply] at hftc
  linarith

/-- Uniqueness up to horizontal shift for global wavefronts of `(1.1)` at any speed `c` (and
`D > 0`). -/
theorem wavefront_unique_up_to_shift {D c : ℝ} (hD : 0 < D) {η₁ β₁ η₂ β₂ : ℝ → ℝ}
    (hw₁ : IsWavefront D c η₁ β₁) (hw₂ : IsWavefront D c η₂ β₂) :
    ∃ h : ℝ, ∀ ξ : ℝ, η₁ ξ = η₂ (ξ + h) ∧ β₁ ξ = β₂ (ξ + h) := by
  have hc : 0 < c := wavefront_speed_pos hw₁
  -- Shift each wavefront so that `β(0) > 0` to apply `lemma1_wavefront`.
  have hshift_pos : ∀ {η β : ℝ → ℝ}, IsWavefront D c η β → ∃ s : ℝ, 0 < β s := fun {η β} hw ↦ by
    have hbot := (hasLeftBC_iff.mp (isWavefront_iff.mp hw).2.2.2.2.2.2.1).2
    have hev : ∀ᶠ s in atBot, (1 / 2 : ℝ) < β s := hbot (Ioi_mem_nhds (by norm_num))
    obtain ⟨s, hs⟩ := hev.exists
    exact ⟨s, lt_trans (by norm_num) hs⟩
  obtain ⟨s₁, hs₁⟩ := hshift_pos hw₁
  obtain ⟨s₂, hs₂⟩ := hshift_pos hw₂
  let η₁' : ℝ → ℝ := fun ξ ↦ η₁ (ξ + s₁)
  let β₁' : ℝ → ℝ := fun ξ ↦ β₁ (ξ + s₁)
  let η₂' : ℝ → ℝ := fun ξ ↦ η₂ (ξ + s₂)
  let β₂' : ℝ → ℝ := fun ξ ↦ β₂ (ξ + s₂)
  have hw₁' : IsWavefront D c η₁' β₁' := hw₁.shift s₁
  have hw₂' : IsWavefront D c η₂' β₂' := hw₂.shift s₂
  have hβ₁'0 : 0 < β₁' 0 := by simpa [β₁'] using hs₁
  have hβ₂'0 : 0 < β₂' 0 := by simpa [β₂'] using hs₂
  have hL1 := lemma1_wavefront hD hw₁' hβ₁'0
  have hL2 := lemma1_wavefront hD hw₂' hβ₂'0
  -- Extract `DesingCore` on `Iio a` for any `a` with `Iio a ⊆ ltThresholdSet (waveThreshold β)`.
  have mkCore : ∀ {η β : ℝ → ℝ}, IsWavefront D c η β → 0 < β 0 →
      ∀ a : ℝ, (∀ ξ < a, ξ ∈ ltThresholdSet (waveThreshold β)) → DesingCore D c a η β :=
    fun {η β} hw hβ0 a ha ↦ by
      have hL := lemma1_wavefront hD hw hβ0
      have hfi := wavefront_first_integral hD hw hβ0
      obtain ⟨_, _, _, _, hode, _, hlbc, _⟩ := isWavefront_iff.mp hw
      obtain ⟨hC2, hode_eq⟩ := isNutrientODE_iff.mp hode
      have hβ_C2 := wavefront_contDiffOn_two hD hw hβ0
      refine ⟨hC2.mono (subset_univ _), fun ξ _ ↦ ?_,
        fun ξ hξ ↦ (hβ_C2.differentiableOn (by norm_num)).differentiableAt
          ((isOpen_ltThresholdSet _).mem_nhds (ha ξ hξ)),
        fun ξ hξ ↦ hfi ξ (ha ξ hξ),
        fun ξ hξ ↦ ⟨(hL.2.2.2.2.1 ξ).2.2.1, (hL.2.2.2.2.1 ξ).1,
          (hL.2.2.2.2.2 ξ (ha ξ hξ)).2.2.1, (hL.2.2.2.2.2 ξ (ha ξ hξ)).2.2.2,
          (hL.2.2.2.2.2 ξ (ha ξ hξ)).2.1⟩,
        (hasLeftBC_iff.mp hlbc).1, hL.2.1.1, (hasLeftBC_iff.mp hlbc).2⟩
      have h0 := hode_eq ξ (mem_univ ξ)
      simp only [derivWithin_univ] at h0
      linarith [h0]
  have hcore₁0 := mkCore hw₁' hβ₁'0 0 fun ξ hξ ↦
    Iic_zero_subset_ltThresholdSet hL1.1 (mem_Iic.mpr hξ.le)
  have hcore₂0 := mkCore hw₂' hβ₂'0 0 fun ξ hξ ↦
    Iic_zero_subset_ltThresholdSet hL2.1 (mem_Iic.mpr hξ.le)
  obtain ⟨h', hEq0⟩ := desingCore_unique_up_to_shift hD hc hcore₁0 hcore₂0
  -- Pick `ξ_star < min 0 (-h')` where `η₁'`, `deriv η₁'`, `β₁'` agree with `η₂'(· + h')`.
  set ξ_star : ℝ := min 0 (-h') - 1
  have hξ_s1 : ξ_star < 0 := by dsimp [ξ_star]; linarith [min_le_left (0 : ℝ) (-h')]
  have hξ_s2 : ξ_star + h' < 0 := by dsimp [ξ_star]; linarith [min_le_right (0 : ℝ) (-h')]
  have hEq_ev : η₁' =ᶠ[𝓝 ξ_star] fun ξ ↦ η₂' (ξ + h') := by
    filter_upwards [isOpen_Iio.mem_nhds (show ξ_star < min 0 (-h') by dsimp [ξ_star]; linarith)]
      with ξ hξ
    exact (hEq0 ξ (lt_of_lt_of_le hξ (min_le_left _ _))
      (by linarith [lt_of_lt_of_le hξ (min_le_right _ _)])).1
  have hstar_η : η₁' ξ_star = η₂' (ξ_star + h') := (hEq0 ξ_star hξ_s1 hξ_s2).1
  have hstar_η' : deriv η₁' ξ_star = deriv η₂' (ξ_star + h') := by
    have hd := hEq_ev.deriv_eq
    have hcomp : deriv (fun ξ ↦ η₂' (ξ + h')) ξ_star = deriv η₂' (ξ_star + h') := by
      have hC2 := contDiffOn_univ.mp (isNutrientODE_iff.mp (isWavefront_iff.mp hw₂').2.2.2.2.1).1
      simpa [Function.comp_def] using
        ((hC2.differentiable (by norm_num) (ξ_star + h')).hasDerivAt.comp ξ_star
          ((hasDerivAt_id ξ_star).add_const h')).deriv
    rw [hd, hcomp]
  have hstar_β : β₁' ξ_star = β₂' (ξ_star + h') := (hEq0 ξ_star hξ_s1 hξ_s2).2
  -- Show agreement on the common positivity region.
  have hagree_pos : ∀ ξ : ℝ, ξ ∈ ltThresholdSet (waveThreshold β₁') →
      ξ + h' ∈ ltThresholdSet (waveThreshold β₂') →
      η₁' ξ = η₂' (ξ + h') ∧ β₁' ξ = β₂' (ξ + h') := fun ξ hξ₁ hξ₂ ↦ by
    rcases le_or_gt ξ ξ_star with hle | hgt
    · exact hEq0 ξ (lt_of_le_of_lt hle hξ_s1) (by linarith)
    · have hlt_open : ∀ {τ : ℝ≥0∞} {x : ℝ}, x ∈ ltThresholdSet τ →
          ∃ a > x, ∀ s < a, s ∈ ltThresholdSet τ := fun {τ x} hx ↦ by
        rcases eq_or_ne τ ⊤ with rfl | hfin
        · exact ⟨x + 1, by linarith, fun _ _ ↦ by simp⟩
        · lift τ to ℝ≥0 using hfin with t
          rw [ltThresholdSet_coe] at hx ⊢
          exact ⟨(x + t) / 2, by linarith [hx.out],
            fun s hs ↦ show s < (t : ℝ) by linarith [hx.out]⟩
      obtain ⟨a₁, ha₁_gt, ha₁_sub⟩ := hlt_open hξ₁
      obtain ⟨a₂, ha₂_gt, ha₂_sub⟩ := hlt_open hξ₂
      have hc1 := mkCore hw₁' hβ₁'0 a₁ ha₁_sub
      have hc2 := mkCore hw₂' hβ₂'0 a₂ ha₂_sub
      exact desingCore_eqOn_right hD hc hc1 hc2 hgt.le ha₁_gt ha₂_gt hstar_η hstar_η' hstar_β
        ξ ⟨hgt.le, le_rfl⟩
  -- Deduce that `β = 0` outside `ltThresholdSet (waveThreshold β)`.
  have hβ₁'_cont : Continuous β₁' :=
    continuousOn_univ.mp (isBacteriaWeak_iff.mp (isWavefront_iff.mp hw₁').2.2.2.2.2.1).1
  have hβ₂'_cont : Continuous β₂' :=
    continuousOn_univ.mp (isBacteriaWeak_iff.mp (isWavefront_iff.mp hw₂').2.2.2.2.2.1).1
  have hβ_zero_of_ge : ∀ {η β : ℝ → ℝ}, IsWavefront D c η β →
      ∀ ξ : ℝ, ξ ∉ ltThresholdSet (waveThreshold β) → β ξ = 0 := fun {η β} hw ξ hnot ↦ by
    have hanti := (isWavefront_iff.mp hw).2.2.2.1
    have hrbc := (hasRightBC_iff.mp (isWavefront_iff.mp hw).2.2.2.2.2.2.2).2
    have hnn : 0 ≤ β ξ := le_of_tendsto hrbc (eventually_atTop.mpr ⟨ξ, fun y hy ↦ hanti hy⟩)
    refine le_antisymm ?_ hnn
    by_contra hgt
    have hpos : 0 < β ξ := not_le.mp hgt
    rcases eq_or_ne (waveThreshold β) ⊤ with htop | hfin
    · exact hnot (by simp [htop])
    · lift waveThreshold β to ℝ≥0 using hfin with t ht_eq
      rw [ltThresholdSet_coe, mem_Iio, not_lt] at hnot
      have hβ_cont : Continuous β :=
        continuousOn_univ.mp (isBacteriaWeak_iff.mp (isWavefront_iff.mp hw).2.2.2.2.2.1).1
      obtain ⟨δ, hδ, hpos_nhds⟩ := Metric.continuousAt_iff.mp hβ_cont.continuousAt (β ξ / 2)
        (half_pos hpos)
      set ξ' : ℝ := ξ + δ / 2
      have hξ'_pos : 0 < β ξ' := by
        have hd : dist ξ' ξ < δ := by
          rw [Real.dist_eq, show ξ' - ξ = δ / 2 by dsimp [ξ']; ring, abs_of_pos (half_pos hδ)]
          linarith
        have := hpos_nhds hd
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).1]
      have hξ'_gt0 : 0 < ξ' := by
        have h0t : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
        dsimp [ξ']; linarith
      have hle_sup := toNNReal_le_waveThreshold hξ'_gt0 hξ'_pos
      rw [← ht_eq] at hle_sup
      have hle_t : (Real.toNNReal ξ' : ℝ) ≤ (t : ℝ) := ENNReal.coe_le_coe.mp hle_sup
      rw [Real.coe_toNNReal ξ' hξ'_gt0.le] at hle_t
      dsimp [ξ'] at hle_t; linarith
  have hagree_all : ∀ ξ : ℝ, η₁' ξ = η₂' (ξ + h') ∧ β₁' ξ = β₂' (ξ + h') := by
    rcases eq_or_ne (waveThreshold β₁') ⊤ with ht1 | hfin1
    · rcases eq_or_ne (waveThreshold β₂') ⊤ with ht2 | hfin2
      · exact fun ξ ↦ hagree_pos ξ (by simp [ht1]) (by simp [ht2])
      · exfalso
        obtain ⟨t₂, ht2_eq⟩ : ∃ t₂ : ℝ≥0, waveThreshold β₂' = t₂ :=
          ⟨(waveThreshold β₂').toNNReal, (ENNReal.coe_toNNReal hfin2).symm⟩
        set x : ℝ := (t₂ : ℝ) - h'
        have hx_β2 : β₂' (x + h') = 0 := by
          rw [show x + h' = (t₂ : ℝ) by dsimp [x]; ring]
          exact hβ_zero_of_ge hw₂' t₂ (by rw [ht2_eq, ltThresholdSet_coe]; simp)
        have hx_β1 : 0 < β₁' x := (hL1.2.2.2.2.2 x (by simp [ht1])).2.2.1
        have hlim1 : Tendsto β₁' (𝓝[<] x) (𝓝 (β₁' x)) :=
          hβ₁'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun s ↦ β₂' (s + h')) (𝓝[<] x) (𝓝 (β₂' (x + h'))) :=
          (hβ₂'_cont.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        have hEq_left : Tendsto (fun s ↦ β₂' (s + h')) (𝓝[<] x) (𝓝 (β₁' x)) :=
          hlim1.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact (hagree_pos s (by simp [ht1])
              (by rw [ht2_eq, ltThresholdSet_coe, mem_Iio]; dsimp [x] at hs; linarith [hs.out])).2)
        linarith [tendsto_nhds_unique hlim2 hEq_left]
    · obtain ⟨t₁, ht1_eq⟩ : ∃ t₁ : ℝ≥0, waveThreshold β₁' = t₁ :=
        ⟨(waveThreshold β₁').toNNReal, (ENNReal.coe_toNNReal hfin1).symm⟩
      rcases eq_or_ne (waveThreshold β₂') ⊤ with ht2 | hfin2
      · exfalso
        have hx_β1 : β₁' (t₁ : ℝ) = 0 :=
          hβ_zero_of_ge hw₁' t₁ (by rw [ht1_eq, ltThresholdSet_coe]; simp)
        have hx_β2 : 0 < β₂' ((t₁ : ℝ) + h') :=
          (hL2.2.2.2.2.2 ((t₁ : ℝ) + h') (by simp [ht2])).2.2.1
        have hlim1 : Tendsto β₁' (𝓝[<] (t₁ : ℝ)) (𝓝 (β₁' t₁)) :=
          hβ₁'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun s ↦ β₂' (s + h')) (𝓝[<] (t₁ : ℝ)) (𝓝 (β₂' ((t₁ : ℝ) + h'))) :=
          (hβ₂'_cont.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        have hEq_left : Tendsto (fun s ↦ β₂' (s + h')) (𝓝[<] (t₁ : ℝ)) (𝓝 (β₁' t₁)) :=
          hlim1.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact (hagree_pos s (by rw [ht1_eq, ltThresholdSet_coe, mem_Iio]; exact hs.out)
              (by simp [ht2])).2)
        linarith [tendsto_nhds_unique hlim2 hEq_left]
      · obtain ⟨t₂, ht2_eq⟩ : ∃ t₂ : ℝ≥0, waveThreshold β₂' = t₂ :=
          ⟨(waveThreshold β₂').toNNReal, (ENNReal.coe_toNNReal hfin2).symm⟩
        have ht_eq : (t₁ : ℝ) + h' = (t₂ : ℝ) := by
          rcases lt_trichotomy ((t₁ : ℝ) + h') (t₂ : ℝ) with hlt | heq | hgt
          · exfalso
            have hx_β1 : β₁' (t₁ : ℝ) = 0 :=
              hβ_zero_of_ge hw₁' t₁ (by rw [ht1_eq, ltThresholdSet_coe]; simp)
            have hx_β2 : 0 < β₂' ((t₁ : ℝ) + h') :=
              (hL2.2.2.2.2.2 ((t₁ : ℝ) + h')
                (by rw [ht2_eq, ltThresholdSet_coe, mem_Iio]; exact hlt)).2.2.1
            have hlim1 : Tendsto β₁' (𝓝[<] (t₁ : ℝ)) (𝓝 (β₁' t₁)) :=
              hβ₁'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hlim2 : Tendsto (fun s ↦ β₂' (s + h')) (𝓝[<] (t₁ : ℝ))
                (𝓝 (β₂' ((t₁ : ℝ) + h'))) :=
              (hβ₂'_cont.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            have hEq_left : Tendsto (fun s ↦ β₂' (s + h')) (𝓝[<] (t₁ : ℝ)) (𝓝 (β₁' t₁)) :=
              hlim1.congr' (by
                filter_upwards [self_mem_nhdsWithin] with s hs
                exact (hagree_pos s (by rw [ht1_eq, ltThresholdSet_coe, mem_Iio]; exact hs.out)
                  (by rw [ht2_eq, ltThresholdSet_coe, mem_Iio]; linarith [hs.out])).2)
            linarith [tendsto_nhds_unique hlim2 hEq_left]
          · exact heq
          · exfalso
            set x : ℝ := (t₂ : ℝ) - h'
            have hx_lt : x < (t₁ : ℝ) := by dsimp [x]; linarith
            have hx_β2 : β₂' (x + h') = 0 := by
              rw [show x + h' = (t₂ : ℝ) by dsimp [x]; ring]
              exact hβ_zero_of_ge hw₂' t₂ (by rw [ht2_eq, ltThresholdSet_coe]; simp)
            have hx_β1 : 0 < β₁' x :=
              (hL1.2.2.2.2.2 x (by rw [ht1_eq, ltThresholdSet_coe, mem_Iio]; exact hx_lt)).2.2.1
            have hlim1 : Tendsto β₁' (𝓝[<] x) (𝓝 (β₁' x)) :=
              hβ₁'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hlim2 : Tendsto (fun s ↦ β₂' (s + h')) (𝓝[<] x) (𝓝 (β₂' (x + h'))) :=
              (hβ₂'_cont.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            have hEq_left : Tendsto (fun s ↦ β₂' (s + h')) (𝓝[<] x) (𝓝 (β₁' x)) :=
              hlim1.congr' (by
                filter_upwards [self_mem_nhdsWithin] with s hs
                exact (hagree_pos s
                  (by rw [ht1_eq, ltThresholdSet_coe, mem_Iio]; linarith [hs.out])
                  (by rw [ht2_eq, ltThresholdSet_coe, mem_Iio]
                      dsimp [x] at hs; linarith [hs.out])).2)
            linarith [tendsto_nhds_unique hlim2 hEq_left]
        have hC2_1 : ContDiff ℝ 2 η₁' :=
          contDiffOn_univ.mp (isNutrientODE_iff.mp (isWavefront_iff.mp hw₁').2.2.2.2.1).1
        have hC2_2 : ContDiff ℝ 2 (fun ξ ↦ η₂' (ξ + h')) :=
          (contDiffOn_univ.mp (isNutrientODE_iff.mp (isWavefront_iff.mp hw₂').2.2.2.2.1).1).comp
            (contDiff_id.add contDiff_const)
        have hη_left : ∀ s < (t₁ : ℝ), η₁' s = η₂' (s + h') := fun s hs ↦
          (hagree_pos s (by rw [ht1_eq, ltThresholdSet_coe, mem_Iio]; exact hs)
            (by rw [ht2_eq, ltThresholdSet_coe, mem_Iio]; linarith)).1
        have hη_t1 : η₁' t₁ = η₂' ((t₁ : ℝ) + h') := by
          have hl1 : Tendsto η₁' (𝓝[<] (t₁ : ℝ)) (𝓝 (η₁' t₁)) :=
            hC2_1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hl2 : Tendsto (fun ξ ↦ η₂' (ξ + h')) (𝓝[<] (t₁ : ℝ)) (𝓝 (η₂' ((t₁ : ℝ) + h'))) :=
            hC2_2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact tendsto_nhds_unique hl1 (hl2.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs; exact (hη_left s hs.out).symm))
        have hη'_t1 : deriv η₁' t₁ = deriv (fun ξ ↦ η₂' (ξ + h')) t₁ := by
          have hC1_1 : ContDiff ℝ 1 (deriv η₁') := ContDiff.deriv' hC2_1
          have hC1_2 : ContDiff ℝ 1 (deriv (fun ξ ↦ η₂' (ξ + h'))) := ContDiff.deriv' hC2_2
          have hl1 : Tendsto (deriv η₁') (𝓝[<] (t₁ : ℝ)) (𝓝 (deriv η₁' t₁)) :=
            hC1_1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hl2 : Tendsto (deriv (fun ξ ↦ η₂' (ξ + h'))) (𝓝[<] (t₁ : ℝ))
              (𝓝 (deriv (fun ξ ↦ η₂' (ξ + h')) t₁)) :=
            hC1_2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          refine tendsto_nhds_unique hl1 (hl2.congr' ?_)
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hev : (fun x ↦ η₂' (x + h')) =ᶠ[𝓝 s] η₁' := by
            filter_upwards [isOpen_Iio.mem_nhds hs.out] with x hx; exact (hη_left x hx).symm
          exact hev.deriv_eq
        have hode_1 : ∀ ξ ≥ (t₁ : ℝ), deriv (deriv η₁') ξ + c * deriv η₁' ξ = 0 := fun ξ hξ ↦ by
          have h0 := (isNutrientODE_iff.mp (isWavefront_iff.mp hw₁').2.2.2.2.1).2 ξ (mem_univ ξ)
          simp only [derivWithin_univ] at h0
          rw [hβ_zero_of_ge hw₁' ξ (by rw [ht1_eq, ltThresholdSet_coe, mem_Iio]; linarith),
            mul_zero] at h0
          linarith [h0]
        have hode_2 : ∀ ξ ≥ (t₁ : ℝ),
            deriv (deriv (fun x ↦ η₂' (x + h'))) ξ + c * deriv (fun x ↦ η₂' (x + h')) ξ = 0 := by
          intro ξ hξ
          have hsh2 := (isNutrientODE_iff.mp (isWavefront_iff.mp (hw₂'.shift h')).2.2.2.2.1).2 ξ
            (mem_univ ξ)
          simp only [derivWithin_univ] at hsh2
          rw [hβ_zero_of_ge hw₂' (ξ + h')
            (by rw [ht2_eq, ltThresholdSet_coe, mem_Iio]; linarith), mul_zero] at hsh2
          linarith [hsh2]
        have hη_right := nutrient_eq_on_Ici_of_zero_beta hC2_1 hC2_2 hode_1 hode_2 hη_t1 hη'_t1
        intro ξ
        rcases lt_or_ge ξ (t₁ : ℝ) with hlt | hge
        · exact hagree_pos ξ (by rw [ht1_eq, ltThresholdSet_coe, mem_Iio]; exact hlt)
            (by rw [ht2_eq, ltThresholdSet_coe, mem_Iio]; linarith)
        · exact ⟨hη_right ξ hge, by
            rw [hβ_zero_of_ge hw₁' ξ (by rw [ht1_eq, ltThresholdSet_coe, mem_Iio]; linarith),
                hβ_zero_of_ge hw₂' (ξ + h')
                  (by rw [ht2_eq, ltThresholdSet_coe, mem_Iio]; linarith)]⟩
  refine ⟨h' + s₂ - s₁, fun ξ ↦ ?_⟩
  have := hagree_all (ξ - s₁)
  dsimp [η₁', β₁', η₂', β₂'] at this
  have h1 : ξ - s₁ + s₁ = ξ := by ring
  have h2 : ξ - s₁ + h' + s₂ = ξ + (h' + s₂ - s₁) := by ring
  rwa [h1, h2] at this

end UniquenessTheorems

end Papers.arxiv_2407_10218
