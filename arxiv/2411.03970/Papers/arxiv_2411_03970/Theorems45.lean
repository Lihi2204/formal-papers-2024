module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Alberto Reyes Peña, Olimpio Hiroshi
   Miyagaki, Rodrigo da Silva Rodrigues, "Nonexistence results for a degenerate Goursat type
   Problem", arXiv:2411.03970 (v1), https://arxiv.org/abs/2411.03970. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03970.HardyBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.JordanCurve.Interval

/-!
# Supercritical Nonexistence Theorems 4, B, and 5 (`arXiv:2411.03970v1`)

Formalizes the power nonlinearity `u |u|^{α - 1}` and its `C¹` primitive `|u|^{α + 1} / (α + 1)`,
the vanishing lemma from `∫_Ω |u|^{α + 1} ≤ 0`, and the supercritical nonexistence results on
`Ω₁` (`theorem4`, `theoremB`) and `Ω₂` (`theorem5`) from `arXiv:2411.03970v1` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2411_03970.theorem4`: Theorem 4 (`\label{T4}`, `L837–847`), nonexistence on `Ω₁`.
* `Papers.arxiv_2411_03970.theoremB`: Introduction nonexistence theorem (`L230–239`) with
  `4 ∣ m₂` and `u = 0` on `σ₁ ∪ AC`.
* `Papers.arxiv_2411_03970.theorem5`: Theorem 5 (`\label{T5}`, `L1015–1025`),
  nonexistence on `Ω₂`.

## Source correspondence

* Introduction (`L230–239`) and Section 4 (`\label{Sec4}`, `L837–1051`): Theorems B, 4, and 5.

## Formalization notes

* Theorems 4 and 5 (`L840–846`, `L1018–1024`) omit the positivity hypothesis `0 < α` implicit in
  the `C¹` primitive `|u|^{α+1}/(α+1)` when `m₁ * m₂` makes `criticalPower m₁ m₂ ≤ 0`; `theorem4`,
  `theoremB`, and `theorem5` include `0 < α` explicitly.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03970

open Complex Filter MeasureTheory Metric MixedTypePDE Set TauCeti TauCeti.Contour TauCeti.Green
open scoped Topology

/-! ### 1. Power Nonlinearity `u |u|^{α - 1}` and Vanishing Lemma -/

section PowerNonlinearity

/-- Supercritical power nonlinearity `r ↦ r |r|^{α - 1}`. -/
def powNonlin (α r : ℝ) : ℝ := r * |r| ^ (α - 1)

/-- `C¹` primitive `r ↦ |r|^{α + 1} / (α + 1)` of `powNonlin α`. -/
def powPrim (α r : ℝ) : ℝ := |r| ^ (α + 1) / (α + 1)

/-- Evaluation formula for `powNonlin`. -/
theorem powNonlin_apply (α r : ℝ) : powNonlin α r = r * |r| ^ (α - 1) := by
  unfold powNonlin; rfl

/-- Evaluation formula for `powPrim`. -/
theorem powPrim_apply (α r : ℝ) : powPrim α r = |r| ^ (α + 1) / (α + 1) := by
  unfold powPrim; rfl

/-- Vanishing of `powPrim α 0` for `0 < α`. -/
theorem powPrim_zero {α : ℝ} (hα : 0 < α) : powPrim α 0 = 0 := by
  rw [powPrim_apply, abs_zero, Real.zero_rpow (by linarith), zero_div]

/-- Identity `r * powNonlin α r = |r| ^ (α + 1)` for `0 < α`. -/
theorem mul_powNonlin {α : ℝ} (hα : 0 < α) (r : ℝ) :
    r * powNonlin α r = |r| ^ (α + 1) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [powNonlin_apply, zero_mul, abs_zero, Real.zero_rpow (by linarith)]
  · have ha : 0 < |r| := abs_pos.mpr hr
    calc r * (r * |r| ^ (α - 1)) = r ^ 2 * |r| ^ (α - 1) := by ring
      _ = |r| ^ (2 : ℝ) * |r| ^ (α - 1) := by
        rw [← sq_abs, ← Real.rpow_natCast |r| 2]; norm_num
      _ = |r| ^ (2 + (α - 1)) := (Real.rpow_add ha _ _).symm
      _ = |r| ^ (α + 1) := by ring_nf

/-- Derivative of `powPrim α` equals `powNonlin α` everywhere on `ℝ` for `0 < α`. -/
theorem hasDerivAt_powPrim {α : ℝ} (hα : 0 < α) (r : ℝ) :
    HasDerivAt (powPrim α) (powNonlin α r) r := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hev : powPrim α =ᶠ[𝓝 r] fun s : ℝ ↦ (-s) ^ (α + 1) / (α + 1) := by
      filter_upwards [isOpen_Iio.mem_nhds hr_neg] with s hs
      rw [powPrim_apply, abs_of_neg hs]
    have hpos : 0 < -r := neg_pos.mpr hr_neg
    have hder : HasDerivAt (fun s : ℝ ↦ (-s) ^ (α + 1) / (α + 1))
        (-((α + 1) * (-r) ^ α) / (α + 1)) r := by
      have hd := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hpos.ne')).comp r
        (hasDerivAt_id r).neg
      refine (hd.div_const (α + 1)).congr_deriv ?_
      simp only [add_sub_cancel_right]; ring
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    have halg : -((α + 1) * (-r) ^ α) / (α + 1) = -((-r) ^ α) := by
      field_simp [(by linarith : α + 1 ≠ 0)]
    rw [halg, powNonlin_apply, abs_of_neg hr_neg]
    calc -((-r) ^ α) = -((-r) ^ (1 + (α - 1))) := by ring_nf
      _ = -((-r) ^ (1 : ℝ) * (-r) ^ (α - 1)) := by rw [Real.rpow_add hpos]
      _ = r * (-r) ^ (α - 1) := by rw [Real.rpow_one]; ring
  · rw [powNonlin_apply, zero_mul, hasDerivAt_iff_tendsto_slope, slope_fun_def]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have heq : (fun s : ℝ ↦ ‖(s - 0)⁻¹ • (powPrim α s - powPrim α 0)‖) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun s : ℝ ↦ |s| ^ α / (α + 1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have ha : 0 < |s| := abs_pos.mpr hs
      rw [powPrim_zero hα, sub_zero, sub_zero, smul_eq_mul, powPrim_apply, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_div, abs_of_nonneg (Real.rpow_nonneg ha.le _),
        abs_of_pos (by linarith : 0 < α + 1),
        show α + 1 = 1 + α by ring, Real.rpow_add ha 1 α, Real.rpow_one, mul_div_assoc',
        inv_mul_cancel_left₀ ha.ne']
    have ht0 : Tendsto (fun s : ℝ ↦ |s| ^ α / (α + 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ |s| ^ α / (α + 1)) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).div_const _
      have h0 : |((0 : ℝ))| ^ α / (α + 1) = 0 := by
        rw [abs_zero, Real.zero_rpow hα.ne', zero_div]
      simpa only [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact ht0.congr' heq.symm
  · have hev : powPrim α =ᶠ[𝓝 r] fun s : ℝ ↦ s ^ (α + 1) / (α + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with s hs
      rw [powPrim_apply, abs_of_pos hs]
    have hder : HasDerivAt (fun s : ℝ ↦ s ^ (α + 1) / (α + 1))
        (((α + 1) * r ^ α) / (α + 1)) r := by
      have hd := Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne') (p := α + 1)
      simpa only [add_sub_cancel_right] using hd.div_const (α + 1)
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    have halg : ((α + 1) * r ^ α) / (α + 1) = r ^ α := by
      field_simp [(by linarith : α + 1 ≠ 0)]
    rw [halg, powNonlin_apply, abs_of_pos hr_pos]
    calc r ^ α = r ^ (1 + (α - 1)) := by ring_nf
      _ = r ^ (1 : ℝ) * r ^ (α - 1) := Real.rpow_add hr_pos 1 (α - 1)
      _ = r * r ^ (α - 1) := by rw [Real.rpow_one]

private lemma continuous_powNonlin {α : ℝ} (hα : 0 < α) : Continuous (powNonlin α) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · have h0 : powNonlin α 0 = 0 := by rw [powNonlin_apply, zero_mul]
    rw [ContinuousAt, h0]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have heq : (fun s : ℝ ↦ ‖powNonlin α s‖) = fun s : ℝ ↦ |s| ^ α := by
      ext s
      rcases eq_or_ne s 0 with rfl | hs
      · rw [powNonlin_apply, zero_mul, norm_zero, abs_zero, Real.zero_rpow hα.ne']
      · have ha : 0 < |s| := abs_pos.mpr hs
        rw [powNonlin_apply, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg ha.le _),
          show |s| * |s| ^ (α - 1) = |s| ^ (1 : ℝ) * |s| ^ (α - 1) by rw [Real.rpow_one],
          ← Real.rpow_add ha]
        ring_nf
    rw [heq]
    have hc : Continuous (fun s : ℝ ↦ |s| ^ α) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hα.le
    have h0' : |(0 : ℝ)| ^ α = 0 := by rw [abs_zero, Real.zero_rpow hα.ne']
    have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto
    rwa [h0'] at ht
  · exact (continuousAt_id.mul
      (continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hr))))

/-- Global `C¹` regularity of `powPrim α` for `0 < α`. -/
theorem contDiff_powPrim {α : ℝ} (hα : 0 < α) : ContDiff ℝ 1 (powPrim α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_powPrim hα r).differentiableAt, ?_⟩
  rw [show deriv (powPrim α) = powNonlin α from funext fun r ↦ (hasDerivAt_powPrim hα r).deriv]
  exact continuous_powNonlin hα

private lemma pohozaev_coeff_neg {m₁ m₂ : ℕ} {α : ℝ} (hm : 0 < m₁ + m₂)
    (hα_pos : 0 < α) (hα : criticalPower m₁ m₂ < α) :
    ((m₁ : ℝ) + m₂ + 4) / (α + 1) - ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 < 0 := by
  rw [criticalPower_eq hm] at hα
  have hm_pos : (0 : ℝ) < (m₁ : ℝ) + m₂ + m₁ * m₂ := by
    have h1 : (1 : ℝ) ≤ (m₁ : ℝ) + m₂ := by exact_mod_cast hm
    have h2 : (0 : ℝ) ≤ (m₁ : ℝ) * m₂ := by positivity
    linarith
  have hnum : ((m₁ : ℝ) + m₂ - m₁ * m₂ + 8) < α * ((m₁ : ℝ) + m₂ + m₁ * m₂) :=
    (div_lt_iff₀ hm_pos).mp hα
  have hden : 0 < 2 * (α + 1) := by positivity
  have hid : ((m₁ : ℝ) + m₂ + 4) / (α + 1) - ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 =
      (((m₁ : ℝ) + m₂ - m₁ * m₂ + 8) - α * ((m₁ : ℝ) + m₂ + m₁ * m₂)) / (2 * (α + 1)) := by
    field_simp [(by linarith : α + 1 ≠ 0)]
    ring
  rw [hid]
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- Openness of the interior `filledHull C \ C` of a continuous curve image. -/
theorem isOpen_filledHull_sdiff_image {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) :
    IsOpen (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
  (isCompact_uIcc.image_of_continuousOn hγ).isClosed.isOpen_filledHull_sdiff

/-- Pointwise vanishing on an open set from `∫_Ω |u|^{α + 1} ≤ 0`. -/
theorem eq_zero_of_integral_abs_rpow_le_zero {Ω : Set ℂ} {u : ℂ → ℝ} {α : ℝ}
    (hΩ : IsOpen Ω) (hu_cont : ContinuousOn u Ω)
    (hint : IntegrableOn (fun z ↦ |u z| ^ (α + 1)) Ω)
    (hle : ∫ z in Ω, |u z| ^ (α + 1) ≤ 0) :
    ∀ z ∈ Ω, u z = 0 := by
  have hnn : 0 ≤ᵐ[volume.restrict Ω] fun z ↦ |u z| ^ (α + 1) :=
    Eventually.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hge : 0 ≤ ∫ z in Ω, |u z| ^ (α + 1) :=
    setIntegral_nonneg hΩ.measurableSet fun z _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have heq0 : ∫ z in Ω, |u z| ^ (α + 1) = 0 := le_antisymm hle hge
  have hae : (fun z ↦ |u z| ^ (α + 1)) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq0
  intro z hz
  by_contra hne
  let V : Set ℂ := {w ∈ Ω | u w ≠ 0}
  have hV_open : IsOpen V := hu_cont.isOpen_inter_preimage hΩ isOpen_ne
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨z, hz, hne⟩
  have hV_sub : V ⊆ {w | |u w| ^ (α + 1) ≠ 0} := fun w hw ↦
    (Real.rpow_pos_of_pos (abs_pos.mpr hw.2) (α + 1)).ne'
  have hzero_set : (volume.restrict Ω) {w | |u w| ^ (α + 1) ≠ 0} = 0 := by
    rw [EventuallyEq, ae_iff] at hae
    simpa only [Pi.zero_apply] using hae
  have hzero_V : (volume.restrict Ω) V = 0 := measure_mono_null hV_sub hzero_set
  rw [Measure.restrict_apply hV_open.measurableSet,
    show V ∩ Ω = V from inter_eq_left.mpr fun _ hw ↦ hw.1] at hzero_V
  exact hV_pos.ne' hzero_V

end PowerNonlinearity

/-! ### 2. Theorems 4, B, and 5 (`Ω₁` and `Ω₂`) -/

section Theorems4B5

/-- **Theorem 4 (`\label{T4}`, `L837–847`)**: if `Ω₁` is `D`-star-shaped with `Odd m₁`,
`Even m₂`, `x₀ < 0`, `0 < α`, `criticalPower m₁ m₂ < α`, and `u ∈ C²(U)` satisfies
`gellerstedtOp m₁ m₂ u = u |u|^{α - 1}` in `Ω₁` and `u = 0` on `σ₁ ∪ AC`, then `u = 0` on `Ω₁`. -/
theorem theorem4 {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0)
    (hm₁ : Odd m₁) (hm₂ : Even m₂) (hstar : IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) D.domain)
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U) (hregion : closure D.domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) {α : ℝ} (hα_pos : 0 < α) (hα : criticalPower m₁ m₂ < α)
    (hpde : ∀ z ∈ D.domain, gellerstedtOp m₁ m₂ u z = u z * |u z| ^ (α - 1))
    (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u (D.boundaryLoop t) = 0)
    (hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u (D.boundaryLoop t) = 0) :
    ∀ z ∈ D.domain, u z = 0 := by
  obtain ⟨hF_int, huf_int, _, _, hPI⟩ := theorem1 D hx₀ hm₁ hm₂ hU hregion hu
    (contDiff_powPrim hα_pos) (fun r ↦ (hasDerivAt_powPrim hα_pos r).deriv)
    (powPrim_zero hα_pos) hpde hu_sigma hu_AC
  have hs1 := domain1_sigma1_pohozaev_nonneg D hx₀ hm₂ hstar hU hregion hu hu_sigma
  have hBC := domain1_BC_pohozaev_nonneg D hx₀ hm₁ hm₂ hU hregion hu (contDiff_powPrim hα_pos) hu_AC
  have hrhs : 0 ≤ ((m₁ : ℝ) + m₂ + 4) * (∫ z in D.domain, powPrim α (u z)) -
      ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in D.domain, u z * powNonlin α (u z) := by
    rw [hPI]; linarith
  have h_eq1 : (∫ z in D.domain, powPrim α (u z)) =
      (∫ z in D.domain, |u z| ^ (α + 1)) / (α + 1) := by
    simp_rw [powPrim_apply]; exact integral_div (α + 1) _
  have h_eq2 : (fun z ↦ u z * powNonlin α (u z)) = fun z ↦ |u z| ^ (α + 1) :=
    funext fun z ↦ mul_powNonlin hα_pos (u z)
  rw [h_eq1, h_eq2] at hrhs
  have hm_pos : 0 < m₁ + m₂ := by have := hm₁.pos; omega
  have hcoeff := pohozaev_coeff_neg hm_pos hα_pos hα
  have hmul : (((m₁ : ℝ) + m₂ + 4) / (α + 1) - ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2) *
      ∫ z in D.domain, |u z| ^ (α + 1) ≥ 0 := by
    have hlin : ((m₁ : ℝ) + m₂ + 4) * ((∫ z in D.domain, |u z| ^ (α + 1)) / (α + 1)) -
        ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in D.domain, |u z| ^ (α + 1) =
        (((m₁ : ℝ) + m₂ + 4) / (α + 1) - ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2) *
          ∫ z in D.domain, |u z| ^ (α + 1) := by ring
    linarith [hrhs, hlin]
  have hint : IntegrableOn (fun z ↦ |u z| ^ (α + 1)) D.domain := by
    rwa [← h_eq2]
  have hΩ : IsOpen D.domain := by
    rw [D.domain_def]
    exact isOpen_filledHull_sdiff_image
      (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ D.boundaryLoop_isPiecewiseC1On.continuousOn)
  have hle : ∫ z in D.domain, |u z| ^ (α + 1) ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have hneg : (((m₁ : ℝ) + m₂ + 4) / (α + 1) - ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2) *
        ∫ z in D.domain, |u z| ^ (α + 1) < 0 := mul_neg_of_neg_of_pos hcoeff hlt
    linarith
  exact eq_zero_of_integral_abs_rpow_le_zero hΩ
    (hu.continuousOn.mono ((subset_closure).trans hregion)) hint hle

/-- **Introduction Theorem (`L230–239`)**: nonexistence on `Ω₁` for `Odd m₁`, `4 ∣ m₂`
(`m₂ / 2` even), `x₀ < 0`, `0 < α`, `criticalPower m₁ m₂ < α`, and `u = 0` on `σ₁ ∪ AC`. -/
theorem theoremB {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0)
    (hm₁ : Odd m₁) (hm₂ : 4 ∣ m₂) (hstar : IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) D.domain)
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U) (hregion : closure D.domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) {α : ℝ} (hα_pos : 0 < α) (hα : criticalPower m₁ m₂ < α)
    (hpde : ∀ z ∈ D.domain, gellerstedtOp m₁ m₂ u z = u z * |u z| ^ (α - 1))
    (hu_bdry : ∀ z ∈ D.upperArc '' Icc 0 1 ∪ arcAC1 m₁ m₂ x₀, u z = 0) :
    ∀ z ∈ D.domain, u z = 0 := by
  have hm₂_even : Even m₂ := even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 4) hm₂)
  have hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u (D.boundaryLoop t) = 0 := fun t ht ↦ by
    simp only [D.boundaryLoop_def, ht.2, ↓reduceIte]
    exact hu_bdry _ (Or.inl ⟨t, ht, rfl⟩)
  have hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u (D.boundaryLoop t) = 0 := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht1
    · simp only [D.boundaryLoop_def, le_rfl, ↓reduceIte]
      exact hu_bdry _ (Or.inl ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩)
    · simp only [D.boundaryLoop_def, ht1.not_ge, ht.2, ↓reduceIte]
      exact hu_bdry _ (Or.inr (paramAC1_mem_arcAC1 hm₂ hx₀ (by linarith) (by linarith [ht.2])))
  exact theorem4 D hx₀ hm₁ hm₂_even hstar hU hregion hu hα_pos hα hpde hu_sigma hu_AC

/-- **Theorem 5 (`\label{T5}`, `L1015–1025`)**: if `Ω₂` is `D`-star-shaped with `Odd m₁`,
`Even m₂`, `0 < x₀`, `0 < α`, `criticalPower m₁ m₂ < α`, and `u ∈ C²(U)` satisfies
`gellerstedtOp m₁ m₂ u = u |u|^{α - 1}` in `Ω₂` and `u = 0` on `σ₂ ∪ AC'`, then `u = 0` on `Ω₂`. -/
theorem theorem5 {m₁ m₂ : ℕ} {x₀ : ℝ} (D : TricomiDomain2 m₁ m₂ x₀) (hx₀ : 0 < x₀)
    (hm₁ : Odd m₁) (hm₂ : Even m₂) (hstar : IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) D.domain)
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U) (hregion : closure D.domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) {α : ℝ} (hα_pos : 0 < α) (hα : criticalPower m₁ m₂ < α)
    (hpde : ∀ z ∈ D.domain, gellerstedtOp m₁ m₂ u z = u z * |u z| ^ (α - 1))
    (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u (D.boundaryLoop t) = 0)
    (hu_AC : ∀ t ∈ Icc (2 : ℝ) 3, u (D.boundaryLoop t) = 0) :
    ∀ z ∈ D.domain, u z = 0 := by
  obtain ⟨hF_int, huf_int, _, _, hPI⟩ := theorem2 D hx₀ hm₁ hU hregion hu
    (contDiff_powPrim hα_pos) (fun r ↦ (hasDerivAt_powPrim hα_pos r).deriv)
    (powPrim_zero hα_pos) hpde hu_sigma hu_AC
  have hs2 := domain2_sigma2_pohozaev_nonneg D hx₀ hm₂ hstar hU hregion hu hu_sigma
  have hBC := domain2_BC_pohozaev_nonneg D hx₀ hm₁ hU hregion hu (contDiff_powPrim hα_pos) hu_AC
  have hrhs : 0 ≤ ((m₁ : ℝ) + m₂ + 4) * (∫ z in D.domain, powPrim α (u z)) -
      ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in D.domain, u z * powNonlin α (u z) := by
    rw [hPI]; linarith
  have h_eq1 : (∫ z in D.domain, powPrim α (u z)) =
      (∫ z in D.domain, |u z| ^ (α + 1)) / (α + 1) := by
    simp_rw [powPrim_apply]; exact integral_div (α + 1) _
  have h_eq2 : (fun z ↦ u z * powNonlin α (u z)) = fun z ↦ |u z| ^ (α + 1) :=
    funext fun z ↦ mul_powNonlin hα_pos (u z)
  rw [h_eq1, h_eq2] at hrhs
  have hm_pos : 0 < m₁ + m₂ := by have := hm₁.pos; omega
  have hcoeff := pohozaev_coeff_neg hm_pos hα_pos hα
  have hmul : (((m₁ : ℝ) + m₂ + 4) / (α + 1) - ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2) *
      ∫ z in D.domain, |u z| ^ (α + 1) ≥ 0 := by
    have hlin : ((m₁ : ℝ) + m₂ + 4) * ((∫ z in D.domain, |u z| ^ (α + 1)) / (α + 1)) -
        ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in D.domain, |u z| ^ (α + 1) =
        (((m₁ : ℝ) + m₂ + 4) / (α + 1) - ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2) *
          ∫ z in D.domain, |u z| ^ (α + 1) := by ring
    linarith [hrhs, hlin]
  have hint : IntegrableOn (fun z ↦ |u z| ^ (α + 1)) D.domain := by
    rwa [← h_eq2]
  have hΩ : IsOpen D.domain := by
    rw [D.domain_def]
    exact isOpen_filledHull_sdiff_image
      (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ D.boundaryLoop_isPiecewiseC1On.continuousOn)
  have hle : ∫ z in D.domain, |u z| ^ (α + 1) ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have hneg : (((m₁ : ℝ) + m₂ + 4) / (α + 1) - ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2) *
        ∫ z in D.domain, |u z| ^ (α + 1) < 0 := mul_neg_of_neg_of_pos hcoeff hlt
    linarith
  exact eq_zero_of_integral_abs_rpow_le_zero hΩ
    (hu.continuousOn.mono ((subset_closure).trans hregion)) hint hle

end Theorems4B5

end Papers.arxiv_2411_03970
