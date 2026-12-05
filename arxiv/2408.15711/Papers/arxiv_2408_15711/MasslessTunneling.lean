module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sauvik Sen, "Quantum tunneling driven by
   quintessence and the role of GUP", arXiv:2408.15711 (v1), https://arxiv.org/abs/2408.15711,
   DOI: https://doi.org/10.1007/s10714-025-03440-y. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15711.Defs
public import PaperLib.Analysis.Contour.SimplePoleArc

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Massless Particle Quantum Tunneling in Quintessence and GUP Spacetimes

Formalization of the massless WKB quantum tunneling contour integrals, imaginary actions, and
tunneling probabilities for:
1. Kiselev Schwarzschild black holes with quintessence equation of state `w = -1 / 3`.
2. Generalized Uncertainty Principle (GUP) deformed Schwarzschild black holes.
3. Kiselev Schwarzschild black holes with `w = -2 / 3`, including the exact simple-pole
   residues and contour-integral limits on both the outer (`+`) and inner (`-`) horizon branches,
   the small-`α` Schwarzschild limit on the physical `-` branch, and standard-Lean-axiom
   refutations of the claimed `w = -2 / 3` action, probability, and mass-independence statements.

All declarations live strictly inside `namespace Papers.arxiv_2408_15711` and are verified
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_15711

open Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Common Helper Lemmas -/

private lemma eventually_ne_nhdsNE {z₀ a : ℂ} (ha : z₀ ≠ a) :
    ∀ᶠ z in 𝓝[≠] z₀, z ≠ a :=
  nhdsWithin_le_nhds (isOpen_ne.mem_nhds ha)

private lemma eventually_ne_pair_nhdsNE {z₀ a b : ℂ} (ha : z₀ ≠ a) (hb : z₀ ≠ b) :
    ∀ᶠ z in 𝓝[≠] z₀, z ≠ a ∧ z ≠ b :=
  (eventually_ne_nhdsNE ha).and (eventually_ne_nhdsNE hb)

/-! ### Massless Tunneling with Quintessence `w = -1 / 3` -/

section OneThird

/-- Factored form of the complexified Kiselev `w = -1 / 3` blackening function around its
post-emission horizon `r_out`. -/
theorem kiselevFOneThirdC_eq_mul_sub_div {M Ω' α : ℝ} {z : ℂ} (hα : α ≠ 1) (hz : z ≠ 0) :
    kiselevFOneThirdC (M - Ω') α z =
      ((1 - α : ℝ) : ℂ) * (z - (horizonOutOneThird M Ω' α : ℂ)) / z := by
  have h1α : 1 - (α : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hα.symm
  rw [kiselevFOneThirdC_def, horizonOutOneThird_def, horizonInOneThird_def]
  push_cast
  field_simp [hz, h1α]
  ring

private lemma inv_kiselevFOneThirdC_eventuallyEq {M Ω' α : ℝ} (hα : α ≠ 1) (hM : M ≠ Ω') :
    (fun z ↦ (kiselevFOneThirdC (M - Ω') α z)⁻¹) =ᶠ[𝓝[≠] (horizonOutOneThird M Ω' α : ℂ)]
      fun z ↦ (z / ((1 - α : ℝ) : ℂ)) * (z - (horizonOutOneThird M Ω' α : ℂ))⁻¹ := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hr₀ : horizonOutOneThird M Ω' α ≠ 0 := by
    rw [horizonOutOneThird_def, horizonInOneThird_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hM)) h1α
  have hz₀ : (horizonOutOneThird M Ω' α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  filter_upwards [eventually_ne_nhdsNE hz₀, self_mem_nhdsWithin] with z hz hne
  have hsub : z - (horizonOutOneThird M Ω' α : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α
  rw [kiselevFOneThirdC_eq_mul_sub_div hα hz]
  field_simp [hz, h1αC, hsub]

private lemma tendsto_sub_mul_inv_kiselevFOneThirdC {M Ω' α : ℝ} (hα : α ≠ 1) (hM : M ≠ Ω') :
    Tendsto
      (fun z ↦ (z - (horizonOutOneThird M Ω' α : ℂ)) * (kiselevFOneThirdC (M - Ω') α z)⁻¹)
      (𝓝[≠] (horizonOutOneThird M Ω' α : ℂ))
      (𝓝 ((2 * (M - Ω') / (1 - α) ^ 2 : ℝ) : ℂ)) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have heq :
      (fun z ↦ (z - (horizonOutOneThird M Ω' α : ℂ)) * (kiselevFOneThirdC (M - Ω') α z)⁻¹)
        =ᶠ[𝓝[≠] (horizonOutOneThird M Ω' α : ℂ)] fun z ↦ z / ((1 - α : ℝ) : ℂ) := by
    filter_upwards [inv_kiselevFOneThirdC_eventuallyEq hα hM, self_mem_nhdsWithin] with z hz hne
    have hsub : z - (horizonOutOneThird M Ω' α : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    rw [hz]
    field_simp [hsub]
  have hlim :
      Tendsto (fun z : ℂ ↦ z / ((1 - α : ℝ) : ℂ))
        (𝓝[≠] (horizonOutOneThird M Ω' α : ℂ))
        (𝓝 ((horizonOutOneThird M Ω' α : ℂ) / ((1 - α : ℝ) : ℂ))) :=
    (continuousAt_id.div continuousAt_const (Complex.ofReal_ne_zero.mpr h1α)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hval :
      (horizonOutOneThird M Ω' α : ℂ) / ((1 - α : ℝ) : ℂ) =
        ((2 * (M - Ω') / (1 - α) ^ 2 : ℝ) : ℂ) := by
    have h1αC : 1 - (α : ℂ) ≠ 0 := by exact_mod_cast h1α
    rw [horizonOutOneThird_def, horizonInOneThird_def]
    push_cast
    field_simp [h1αC]
  rw [hval] at hlim
  exact hlim.congr' heq.symm

/-- The reciprocal blackening function `(kiselevFOneThirdC (M - Ω') α)⁻¹` is meromorphic at
`horizonOutOneThird M Ω' α` when `α ≠ 1` and `M ≠ Ω'`. -/
theorem meromorphicAt_inv_kiselevFOneThirdC {M Ω' α : ℝ} (hα : α ≠ 1) (hM : M ≠ Ω') :
    MeromorphicAt (fun z ↦ (kiselevFOneThirdC (M - Ω') α z)⁻¹)
      (horizonOutOneThird M Ω' α : ℂ) := by
  have han : AnalyticAt ℂ (fun z : ℂ ↦ z / ((1 - α : ℝ) : ℂ))
      (horizonOutOneThird M Ω' α : ℂ) := by
    fun_prop
  exact (han.meromorphicAt.mul
    (TauCeti.Contour.meromorphicAt_sub_inv (horizonOutOneThird M Ω' α : ℂ))).congr
    (inv_kiselevFOneThirdC_eventuallyEq hα hM).symm

/-- At `horizonOutOneThird M Ω' α`, `(kiselevFOneThirdC (M - Ω') α)⁻¹` has at worst a simple
pole (`-1 ≤ meromorphicOrderAt`). -/
theorem neg_one_le_meromorphicOrderAt_inv_kiselevFOneThirdC {M Ω' α : ℝ}
    (hα : α ≠ 1) (hM : M ≠ Ω') :
    ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ (kiselevFOneThirdC (M - Ω') α z)⁻¹)
        (horizonOutOneThird M Ω' α : ℂ) :=
  TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
    (tendsto_sub_mul_inv_kiselevFOneThirdC hα hM)

/-- Residue of `(kiselevFOneThirdC (M - Ω') α)⁻¹` at the post-emission `w = -1 / 3` horizon. -/
theorem residue_inv_kiselevFOneThirdC {M Ω' α : ℝ} (hα : α ≠ 1) (hM : M ≠ Ω') :
    TauCeti.Contour.residue (fun z ↦ (kiselevFOneThirdC (M - Ω') α z)⁻¹)
        (horizonOutOneThird M Ω' α : ℂ) =
      ((2 * (M - Ω') / (1 - α) ^ 2 : ℝ) : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_inv_kiselevFOneThirdC hα hM)
    (tendsto_sub_mul_inv_kiselevFOneThirdC hα hM)

/-- Shrinking quarter-circle contour limit for the `w = -1 / 3` massless radial integral. -/
theorem tendsto_masslessOneThird_contour {M Ω' α : ℝ}
    (hα : α < 1) (hΩ' : 0 < Ω') (hM : Ω' < M) :
    Tendsto
      (fun ε ↦ 2 * ((∫ t in (horizonInOneThird M α)..(horizonOutOneThird M Ω' α + ε),
        (kiselevFOneThirdC (M - Ω') α (t : ℂ))⁻¹) +
        Complex.arcIntegral (fun z ↦ (kiselevFOneThirdC (M - Ω') α z)⁻¹)
          (horizonOutOneThird M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * (M - Ω') / (1 - α) ^ 2)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hMΩ : M ≠ Ω' := hM.ne'
  have hαne : α ≠ 1 := hα.ne
  have hx : horizonOutOneThird M Ω' α < horizonInOneThird M α := by
    rw [horizonOutOneThird_def, horizonInOneThird_def, horizonInOneThird_def]
    exact div_lt_div_of_pos_right (by linarith) h1α
  have hrout_pos : 0 < horizonOutOneThird M Ω' α := by
    rw [horizonOutOneThird_def, horizonInOneThird_def]
    exact div_pos (by linarith) h1α
  have hreal :
      ∀ t ∈ Set.Ioc (horizonOutOneThird M Ω' α) (horizonInOneThird M α),
        ContinuousAt (fun s : ℝ ↦ (kiselevFOneThirdC (M - Ω') α (s : ℂ))⁻¹) t ∧
          ((kiselevFOneThirdC (M - Ω') α (t : ℂ))⁻¹).im = 0 := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hrout_pos ht.1
    have ht_ne0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hsub_ne : (t : ℂ) - (horizonOutOneThird M Ω' α : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne ht.1.ne')
    have hf_ne : kiselevFOneThirdC (M - Ω') α (t : ℂ) ≠ 0 := by
      rw [kiselevFOneThirdC_eq_mul_sub_div hαne ht_ne0]
      exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h1α.ne') hsub_ne) ht_ne0
    have hcont : ContinuousAt (fun s : ℝ ↦ (kiselevFOneThirdC (M - Ω') α (s : ℂ))⁻¹) t := by
      have hden : ContinuousAt (fun s : ℝ ↦ kiselevFOneThirdC (M - Ω') α (s : ℂ)) t := by
        simp_rw [kiselevFOneThirdC_def]
        exact (continuousAt_const.sub
          (continuousAt_const.div Complex.continuous_ofReal.continuousAt ht_ne0)).sub
          continuousAt_const
      exact hden.inv₀ hf_ne
    have him : ((kiselevFOneThirdC (M - Ω') α (t : ℂ))⁻¹).im = 0 := by
      have hcoe : (kiselevFOneThirdC (M - Ω') α (t : ℂ))⁻¹ =
          (((kiselevFOneThird (M - Ω') α t)⁻¹ : ℝ) : ℂ) := by
        rw [kiselevFOneThirdC_def, kiselevFOneThird_def]
        push_cast
        rfl
      rw [hcoe, Complex.ofReal_im]
    exact ⟨hcont, him⟩
  have hbase := Complex.tendsto_im_realSegment_add_quarterCircle_residue hx
    (meromorphicAt_inv_kiselevFOneThirdC hαne hMΩ)
    (neg_one_le_meromorphicOrderAt_inv_kiselevFOneThirdC hαne hMΩ) hreal
  rw [residue_inv_kiselevFOneThirdC hαne hMΩ, Complex.ofReal_re] at hbase
  have hscaled := hbase.const_mul 2
  have hlim : 2 * (Real.pi / 2 * (2 * (M - Ω') / (1 - α) ^ 2)) =
      2 * Real.pi * (M - Ω') / (1 - α) ^ 2 := by ring
  rwa [hlim] at hscaled

/-- Case-1 sign discrepancy between `eq. (\ref{Omega})` and `Appendix-A`: retaining the leading
minus sign from `eq. (\ref{Omega})` with the `r_in → r_out` integration order and counterclockwise
quarter-circle `γ₁` reverses the sign of the positive `w = -1 / 3` action obtained in
`Appendix-A`. -/
theorem masslessOneThird_omegaSign_discrepancy {M Ω' α : ℝ}
    (hα : α < 1) (hΩ' : 0 < Ω') (hM : Ω' < M) :
    Tendsto
      (fun ε ↦ -2 * ((∫ t in (horizonInOneThird M α)..(horizonOutOneThird M Ω' α + ε),
        (kiselevFOneThirdC (M - Ω') α (t : ℂ))⁻¹) +
        Complex.arcIntegral (fun z ↦ (kiselevFOneThirdC (M - Ω') α z)⁻¹)
          (horizonOutOneThird M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(2 * Real.pi * (M - Ω') / (1 - α) ^ 2))) ∧
      -(2 * Real.pi * (M - Ω') / (1 - α) ^ 2) < 0 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hMΩ : 0 < M - Ω' := sub_pos.mpr hM
  have hpos : 0 < 2 * Real.pi * (M - Ω') / (1 - α) ^ 2 :=
    div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hMΩ) (sq_pos_of_pos h1α)
  have hneg := (tendsto_masslessOneThird_contour hα hΩ' hM).neg
  refine ⟨?_, neg_lt_zero.mpr hpos⟩
  simpa [neg_mul] using hneg

/-- Integrating the `w = -1 / 3` contour residue over `Ω' ∈ [0, Ω]` yields
`imZetaMasslessOneThird`. -/
theorem imZetaMasslessOneThird_eq_integral (M Ω α : ℝ) :
    (∫ Ω' in (0 : ℝ)..Ω, 2 * Real.pi * (M - Ω') / (1 - α) ^ 2) =
      imZetaMasslessOneThird M Ω α := by
  let G : ℝ → ℝ := fun Ω' ↦ 2 * Real.pi / (1 - α) ^ 2 * (M * Ω' - Ω' ^ 2 / 2)
  have hderiv :
      ∀ Ω' ∈ Set.uIcc (0 : ℝ) Ω,
        HasDerivAt G (2 * Real.pi * (M - Ω') / (1 - α) ^ 2) Ω' := by
    intro Ω' _
    have hpoly : HasDerivAt (fun x : ℝ ↦ M * x - x ^ 2 / 2) (M - Ω') Ω' := by
      have h1 : HasDerivAt (fun x : ℝ ↦ M * x) M Ω' := by
        simpa using (hasDerivAt_id Ω').const_mul M
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) Ω' Ω' := by
        simpa using ((hasDerivAt_pow 2 Ω').div_const 2)
      exact h1.sub h2
    have hG := hpoly.const_mul (2 * Real.pi / (1 - α) ^ 2)
    convert hG using 1
    ring
  have hint :
      IntervalIntegrable (fun Ω' ↦ 2 * Real.pi * (M - Ω') / (1 - α) ^ 2) volume 0 Ω := by
    have hcont : Continuous fun Ω' : ℝ ↦ 2 * Real.pi * (M - Ω') / (1 - α) ^ 2 := by fun_prop
    exact hcont.intervalIntegrable 0 Ω
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, imZetaMasslessOneThird_def]
  simp only [G]
  ring

/-- Closed-form WKB tunneling probability for a massless particle in `w = -1 / 3` quintessence. -/
theorem tunnelingProb_masslessOneThird_eq (M Ω α : ℝ) :
    tunnelingProb (imZetaMasslessOneThird M Ω α) =
      Real.exp (-4 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2)) := by
  rw [tunnelingProb_def, imZetaMasslessOneThird_def]
  congr 1
  ring

/-- Suppressing quintessence (`α = 0`) recovers the Schwarzschild massless imaginary action. -/
theorem imZetaMasslessOneThird_zero_alpha (M Ω : ℝ) :
    imZetaMasslessOneThird M Ω 0 = 2 * Real.pi * (M * Ω - Ω ^ 2 / 2) := by
  rw [imZetaMasslessOneThird_def]
  ring

/-- Suppressing quintessence (`α = 0`) recovers the Schwarzschild massless tunneling probability. -/
theorem tunnelingProb_masslessOneThird_zero_alpha (M Ω : ℝ) :
    tunnelingProb (imZetaMasslessOneThird M Ω 0) =
      Real.exp (-4 * Real.pi * (M * Ω - Ω ^ 2 / 2)) := by
  rw [tunnelingProb_def, imZetaMasslessOneThird_zero_alpha]
  ring

/-- Sub-unit tunneling probability (`Γ < 1`) for `w = -1 / 3` quintessence with `α < 1` and
`0 < Ω ≤ M`. -/
theorem tunnelingProb_masslessOneThird_lt_one {M Ω α : ℝ}
    (hα : α < 1) (hΩ : 0 < Ω) (hΩM : Ω ≤ M) :
    tunnelingProb (imZetaMasslessOneThird M Ω α) < 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hquad : 0 < M * Ω - Ω ^ 2 / 2 := by
    have heq : M * Ω - Ω ^ 2 / 2 = Ω * (M - Ω / 2) := by ring
    rw [heq]
    exact mul_pos hΩ (by linarith)
  have him : 0 < imZetaMasslessOneThird M Ω α := by
    rw [imZetaMasslessOneThird_def]
    exact mul_pos (div_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos h1α)) hquad
  rw [tunnelingProb_def, Real.exp_lt_one_iff]
  linarith

/-- Strict exponential decay of the `w = -1 / 3` massless tunneling probability on `Ω ∈ [0, M]`
when `α < 1`. -/
theorem tunnelingProb_masslessOneThird_strictAntiOn {M α : ℝ} (hα : α < 1) :
    StrictAntiOn (fun Ω ↦ tunnelingProb (imZetaMasslessOneThird M Ω α)) (Set.Icc 0 M) := by
  intro Ω₁ hΩ₁ Ω₂ hΩ₂ hlt
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hcoeff : 0 < 2 * Real.pi / (1 - α) ^ 2 :=
    div_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos h1α)
  have hquad : M * Ω₁ - Ω₁ ^ 2 / 2 < M * Ω₂ - Ω₂ ^ 2 / 2 := by
    have hdiff : (M * Ω₂ - Ω₂ ^ 2 / 2) - (M * Ω₁ - Ω₁ ^ 2 / 2) =
        (Ω₂ - Ω₁) * (M - (Ω₁ + Ω₂) / 2) := by ring
    have hpos : 0 < (Ω₂ - Ω₁) * (M - (Ω₁ + Ω₂) / 2) :=
      mul_pos (sub_pos.mpr hlt) (by linarith [hΩ₁.2, hΩ₂.2])
    linarith
  have him : imZetaMasslessOneThird M Ω₁ α < imZetaMasslessOneThird M Ω₂ α := by
    rw [imZetaMasslessOneThird_def, imZetaMasslessOneThird_def]
    exact mul_lt_mul_of_pos_left hquad hcoeff
  dsimp only
  rw [tunnelingProb_def, tunnelingProb_def, Real.exp_lt_exp]
  linarith

end OneThird

/-! ### Massless Tunneling in the GUP-Deformed Schwarzschild Spacetime -/

section GUP

/-- Positivity of the GUP-deformed mass `ℳ(m_bh, β) = m_bh (1 - 2 β / m_bh + 4 β / m_bh ^ 2)`
for `0 < m_bh` and `0 ≤ β < 4`. -/
theorem gupDeformedMass_pos {m_bh β : ℝ} (hm : 0 < m_bh) (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    0 < gupDeformedMass m_bh β := by
  have hsq : 0 < (m_bh - β) ^ 2 + β * (4 - β) := by
    rcases eq_or_lt_of_le hβ0 with rfl | hβpos
    · simpa using sq_pos_of_pos hm
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hβpos (sub_pos.mpr hβ4))
  have heq : gupDeformedMass m_bh β = ((m_bh - β) ^ 2 + β * (4 - β)) / m_bh := by
    rw [gupDeformedMass_def]
    field_simp [hm.ne']
    ring
  rw [heq]
  exact div_pos hsq hm

/-- Factored form of the complexified GUP-deformed blackening function around its post-emission
horizon `r_out^(g)`. -/
theorem gupFC_eq_sub_div {M Ω' β : ℝ} {z : ℂ} (hz : z ≠ 0) :
    gupFC (M - Ω') β z = (z - (horizonOutGUP M Ω' β : ℂ)) / z := by
  rw [gupFC_def, horizonOutGUP_def, horizonInGUP_def]
  push_cast
  field_simp [hz]

private lemma inv_gupFC_eventuallyEq {M Ω' β : ℝ} (hℳ : gupDeformedMass (M - Ω') β ≠ 0) :
    (fun z ↦ (gupFC (M - Ω') β z)⁻¹) =ᶠ[𝓝[≠] (horizonOutGUP M Ω' β : ℂ)]
      fun z ↦ z * (z - (horizonOutGUP M Ω' β : ℂ))⁻¹ := by
  have hr₀ : horizonOutGUP M Ω' β ≠ 0 := by
    rw [horizonOutGUP_def, horizonInGUP_def]
    exact mul_ne_zero two_ne_zero hℳ
  have hz₀ : (horizonOutGUP M Ω' β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  filter_upwards [eventually_ne_nhdsNE hz₀, self_mem_nhdsWithin] with z hz hne
  have hsub : z - (horizonOutGUP M Ω' β : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  rw [gupFC_eq_sub_div hz]
  field_simp [hz, hsub]

private lemma tendsto_sub_mul_inv_gupFC {M Ω' β : ℝ} (hℳ : gupDeformedMass (M - Ω') β ≠ 0) :
    Tendsto (fun z ↦ (z - (horizonOutGUP M Ω' β : ℂ)) * (gupFC (M - Ω') β z)⁻¹)
      (𝓝[≠] (horizonOutGUP M Ω' β : ℂ)) (𝓝 (horizonOutGUP M Ω' β : ℂ)) := by
  have heq :
      (fun z ↦ (z - (horizonOutGUP M Ω' β : ℂ)) * (gupFC (M - Ω') β z)⁻¹)
        =ᶠ[𝓝[≠] (horizonOutGUP M Ω' β : ℂ)] fun z ↦ z := by
    filter_upwards [inv_gupFC_eventuallyEq hℳ, self_mem_nhdsWithin] with z hz hne
    have hsub : z - (horizonOutGUP M Ω' β : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    rw [hz]
    field_simp [hsub]
  exact (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- The reciprocal GUP blackening function `(gupFC (M - Ω') β)⁻¹` is meromorphic at
`horizonOutGUP M Ω' β` when `gupDeformedMass (M - Ω') β ≠ 0`. -/
theorem meromorphicAt_inv_gupFC {M Ω' β : ℝ} (hℳ : gupDeformedMass (M - Ω') β ≠ 0) :
    MeromorphicAt (fun z ↦ (gupFC (M - Ω') β z)⁻¹) (horizonOutGUP M Ω' β : ℂ) :=
  (analyticAt_id.meromorphicAt.mul
    (TauCeti.Contour.meromorphicAt_sub_inv (horizonOutGUP M Ω' β : ℂ))).congr
    (inv_gupFC_eventuallyEq hℳ).symm

/-- At `horizonOutGUP M Ω' β`, `(gupFC (M - Ω') β)⁻¹` has at worst a simple pole
(`-1 ≤ meromorphicOrderAt`). -/
theorem neg_one_le_meromorphicOrderAt_inv_gupFC {M Ω' β : ℝ}
    (hℳ : gupDeformedMass (M - Ω') β ≠ 0) :
    ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ (gupFC (M - Ω') β z)⁻¹) (horizonOutGUP M Ω' β : ℂ) :=
  TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul (tendsto_sub_mul_inv_gupFC hℳ)

/-- Residue of `(gupFC (M - Ω') β)⁻¹` at the post-emission GUP horizon. -/
theorem residue_inv_gupFC {M Ω' β : ℝ} (hℳ : gupDeformedMass (M - Ω') β ≠ 0) :
    TauCeti.Contour.residue (fun z ↦ (gupFC (M - Ω') β z)⁻¹) (horizonOutGUP M Ω' β : ℂ) =
      (horizonOutGUP M Ω' β : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_inv_gupFC hℳ) (tendsto_sub_mul_inv_gupFC hℳ)

/-- Shrinking quarter-circle contour limit for the GUP massless radial integral. -/
theorem tendsto_masslessGUP_contour {M Ω' β : ℝ} (hΩ' : 0 < Ω') (hM : Ω' < M)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hord : 4 * β < M * (M - Ω')) :
    Tendsto
      (fun ε ↦ 2 * ((∫ t in (horizonInGUP M β)..(horizonOutGUP M Ω' β + ε),
        (gupFC (M - Ω') β (t : ℂ))⁻¹) +
        Complex.arcIntegral (fun z ↦ (gupFC (M - Ω') β z)⁻¹)
          (horizonOutGUP M Ω' β : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * horizonOutGUP M Ω' β)) := by
  have hM0 : 0 < M := lt_trans hΩ' hM
  have hMΩ0 : 0 < M - Ω' := sub_pos.mpr hM
  have hℳ_pos : 0 < gupDeformedMass (M - Ω') β := gupDeformedMass_pos hMΩ0 hβ0 hβ4
  have hℳ : gupDeformedMass (M - Ω') β ≠ 0 := hℳ_pos.ne'
  have hx : horizonOutGUP M Ω' β < horizonInGUP M β := by
    rw [horizonOutGUP_def, horizonInGUP_def, horizonInGUP_def, gupDeformedMass_def,
      gupDeformedMass_def]
    have hdiff :
        2 * (M * (1 - 2 * β / M + 4 * β / M ^ 2)) -
            2 * ((M - Ω') * (1 - 2 * β / (M - Ω') + 4 * β / (M - Ω') ^ 2)) =
          2 * Ω' * (M * (M - Ω') - 4 * β) / (M * (M - Ω')) := by
      field_simp [hM0.ne', hMΩ0.ne']
      ring
    have hpos : 0 < 2 * Ω' * (M * (M - Ω') - 4 * β) / (M * (M - Ω')) :=
      div_pos (mul_pos (mul_pos two_pos hΩ') (sub_pos.mpr hord)) (mul_pos hM0 hMΩ0)
    linarith
  have hrout_pos : 0 < horizonOutGUP M Ω' β := by
    rw [horizonOutGUP_def, horizonInGUP_def]
    exact mul_pos two_pos hℳ_pos
  have hreal :
      ∀ t ∈ Set.Ioc (horizonOutGUP M Ω' β) (horizonInGUP M β),
        ContinuousAt (fun s : ℝ ↦ (gupFC (M - Ω') β (s : ℂ))⁻¹) t ∧
          ((gupFC (M - Ω') β (t : ℂ))⁻¹).im = 0 := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hrout_pos ht.1
    have ht_ne0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hsub_ne : (t : ℂ) - (horizonOutGUP M Ω' β : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne ht.1.ne')
    have hf_ne : gupFC (M - Ω') β (t : ℂ) ≠ 0 := by
      rw [gupFC_eq_sub_div ht_ne0]
      exact div_ne_zero hsub_ne ht_ne0
    have hcont : ContinuousAt (fun s : ℝ ↦ (gupFC (M - Ω') β (s : ℂ))⁻¹) t := by
      have hden : ContinuousAt (fun s : ℝ ↦ gupFC (M - Ω') β (s : ℂ)) t := by
        simp_rw [gupFC_def]
        exact continuousAt_const.sub
          (continuousAt_const.div Complex.continuous_ofReal.continuousAt ht_ne0)
      exact hden.inv₀ hf_ne
    have him : ((gupFC (M - Ω') β (t : ℂ))⁻¹).im = 0 := by
      have hcoe : (gupFC (M - Ω') β (t : ℂ))⁻¹ =
          (((gupF (M - Ω') β t)⁻¹ : ℝ) : ℂ) := by
        rw [gupFC_def, gupF_def]
        push_cast
        rfl
      rw [hcoe, Complex.ofReal_im]
    exact ⟨hcont, him⟩
  have hbase := Complex.tendsto_im_realSegment_add_quarterCircle_residue hx
    (meromorphicAt_inv_gupFC hℳ) (neg_one_le_meromorphicOrderAt_inv_gupFC hℳ) hreal
  rw [residue_inv_gupFC hℳ, Complex.ofReal_re] at hbase
  have hscaled := hbase.const_mul 2
  have hlim : 2 * (Real.pi / 2 * horizonOutGUP M Ω' β) = Real.pi * horizonOutGUP M Ω' β := by
    ring
  rwa [hlim] at hscaled

/-- Integrating `Real.pi * horizonOutGUP M Ω' β` over `Ω' ∈ [0, Ω]` yields `imZetaMasslessGUP`. -/
theorem imZetaMasslessGUP_eq_integral {M Ω β : ℝ} (hΩ0 : 0 ≤ Ω) (hΩM : Ω < M) :
    (∫ Ω' in (0 : ℝ)..Ω, Real.pi * horizonOutGUP M Ω' β) = imZetaMasslessGUP M Ω β := by
  have hM0 : 0 < M := lt_of_le_of_lt hΩ0 hΩM
  have hMΩ0 : 0 < M - Ω := sub_pos.mpr hΩM
  let G : ℝ → ℝ := fun Ω' ↦ Real.pi * ((2 * M - 4 * β) * Ω' - Ω' ^ 2 - 8 * β * Real.log (M - Ω'))
  have hderiv :
      ∀ Ω' ∈ Set.uIcc (0 : ℝ) Ω, HasDerivAt G (Real.pi * horizonOutGUP M Ω' β) Ω' := by
    intro Ω' hΩ'
    rw [Set.uIcc_of_le hΩ0] at hΩ'
    have hsub_pos : 0 < M - Ω' := by linarith [hΩ'.2, hΩM]
    have hsub_ne : M - Ω' ≠ 0 := hsub_pos.ne'
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (M - x)) (-(M - Ω')⁻¹) Ω' := by
      have hlin : HasDerivAt (fun x : ℝ ↦ M - x) (-1) Ω' :=
        (hasDerivAt_id Ω').const_sub M
      simpa [div_eq_mul_inv] using hlin.log hsub_ne
    have hpoly : HasDerivAt (fun x : ℝ ↦ (2 * M - 4 * β) * x - x ^ 2)
        ((2 * M - 4 * β) - 2 * Ω') Ω' := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (2 * M - 4 * β) * x) (2 * M - 4 * β) Ω' := by
        simpa using (hasDerivAt_id Ω').const_mul (2 * M - 4 * β)
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * Ω') Ω' := by
        simpa using hasDerivAt_pow 2 Ω'
      exact h1.sub h2
    have hG := (hpoly.sub (hlog.const_mul (8 * β))).const_mul Real.pi
    convert hG using 1
    rw [horizonOutGUP_def, horizonInGUP_def, gupDeformedMass_def]
    field_simp [hsub_ne]
    ring
  have hint : IntervalIntegrable (fun Ω' ↦ Real.pi * horizonOutGUP M Ω' β) volume 0 Ω := by
    have hcont : ContinuousOn (fun Ω' : ℝ ↦ Real.pi * horizonOutGUP M Ω' β) (Set.uIcc 0 Ω) := by
      rw [Set.uIcc_of_le hΩ0]
      intro Ω' hΩ'
      have hsub_ne : M - Ω' ≠ 0 := by linarith [hΩ'.2, hΩM]
      have heq :
          (fun x : ℝ ↦ Real.pi * horizonOutGUP M x β) =
            fun x : ℝ ↦ Real.pi * (2 * ((M - x) *
              (1 - 2 * β / (M - x) + 4 * β / (M - x) ^ 2))) := by
        ext x
        rw [horizonOutGUP_def, horizonInGUP_def, gupDeformedMass_def]
      rw [heq]
      refine ContinuousWithinAt.mul continuousWithinAt_const ?_
      refine ContinuousWithinAt.mul continuousWithinAt_const ?_
      refine ContinuousWithinAt.mul (continuous_const.sub continuous_id).continuousWithinAt ?_
      refine ContinuousWithinAt.add (ContinuousWithinAt.sub continuousWithinAt_const ?_) ?_
      · exact ContinuousWithinAt.div continuousWithinAt_const
          (continuous_const.sub continuous_id).continuousWithinAt hsub_ne
      · exact ContinuousWithinAt.div continuousWithinAt_const
          ((continuous_const.sub continuous_id).pow 2).continuousWithinAt (pow_ne_zero 2 hsub_ne)
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, imZetaMasslessGUP_def]
  have hlog : Real.log (M - Ω) - Real.log M = Real.log (|Ω - M| / M) := by
    rw [abs_of_neg (sub_neg.mpr hΩM), neg_sub, Real.log_div hMΩ0.ne' hM0.ne']
  have hdiff : G Ω - G 0 =
      Real.pi * ((2 * M - 4 * β) * Ω - Ω ^ 2 - 8 * β * (Real.log (M - Ω) - Real.log M)) := by
    simp only [G]
    ring
  rw [hdiff, hlog]

/-- Scale-factor representation of the massless GUP tunneling probability. -/
theorem tunnelingProb_masslessGUP_eq_scaleFactor {M Ω β : ℝ} (hΩ0 : 0 ≤ Ω) (hΩM : Ω < M) :
    tunnelingProb (imZetaMasslessGUP M Ω β) =
      gupScaleFactor M Ω β * Real.exp (-4 * Real.pi * ((M - 2 * β) * Ω - Ω ^ 2 / 2)) := by
  have hM0 : 0 < M := lt_of_le_of_lt hΩ0 hΩM
  have hpos : 0 < |Ω - M| / M := div_pos (abs_pos.mpr (sub_ne_zero.mpr hΩM.ne)) hM0
  rw [tunnelingProb_def, imZetaMasslessGUP_def, gupScaleFactor_def, Real.rpow_def_of_pos hpos,
    ← Real.exp_add]
  congr 1
  ring

/-- Suppressing the GUP parameter (`β = 0`) recovers the Schwarzschild massless action. -/
theorem imZetaMasslessGUP_zero_beta (M Ω : ℝ) :
    imZetaMasslessGUP M Ω 0 = 2 * Real.pi * (M * Ω - Ω ^ 2 / 2) := by
  rw [imZetaMasslessGUP_def]
  ring

/-- Suppressing the GUP parameter (`β = 0`) recovers the Schwarzschild tunneling probability. -/
theorem tunnelingProb_masslessGUP_zero_beta (M Ω : ℝ) :
    tunnelingProb (imZetaMasslessGUP M Ω 0) =
      Real.exp (-4 * Real.pi * (M * Ω - Ω ^ 2 / 2)) := by
  rw [tunnelingProb_def, imZetaMasslessGUP_zero_beta]
  ring

/-- In the large-mass limit `M → ∞`, the GUP scale factor `(|Ω - M| / M) ^ (16 π β)` tends
to `1`. -/
theorem tendsto_gupScaleFactor_atTop (Ω β : ℝ) :
    Tendsto (fun M ↦ gupScaleFactor M Ω β) atTop (𝓝 1) := by
  have hbase : Tendsto (fun M : ℝ ↦ 1 - Ω / M) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := Ω)).div_atTop (tendsto_id : Tendsto id atTop atTop))
  have heq : (fun M ↦ |Ω - M| / M) =ᶠ[atTop] fun M ↦ 1 - Ω / M := by
    filter_upwards [eventually_gt_atTop (max Ω 0)] with M hM
    have hM0 : 0 < M := lt_of_le_of_lt (le_max_right _ _) hM
    have hMΩ : Ω < M := lt_of_le_of_lt (le_max_left _ _) hM
    rw [abs_of_neg (sub_neg.mpr hMΩ), neg_sub, sub_div, div_self hM0.ne']
  have hratio : Tendsto (fun M ↦ |Ω - M| / M) atTop (𝓝 1) := hbase.congr' heq.symm
  have hrpow :
      Tendsto (fun x : ℝ ↦ x ^ (16 * Real.pi * β)) (𝓝 1) (𝓝 ((1 : ℝ) ^ (16 * Real.pi * β))) :=
    (Real.continuousAt_rpow_const 1 (16 * Real.pi * β) (Or.inl one_ne_zero)).tendsto
  simpa [Function.comp_def, gupScaleFactor_def, Real.one_rpow] using hrpow.comp hratio

end GUP

/-! ### Massless Tunneling with Quintessence `w = -2 / 3` and Case-2 Refutations -/

section TwoThirds

/-- Factored form of the complexified Kiselev `w = -2 / 3` blackening function in terms of its
outer (`+`) and inner (`-`) horizon roots. -/
theorem kiselevFTwoThirdsC_eq_neg_mul_sub_div {M Ω' α : ℝ} {z : ℂ}
    (hα : α ≠ 0) (hz : z ≠ 0) (hdisc : 0 ≤ 1 - 8 * α * (M - Ω')) :
    kiselevFTwoThirdsC (M - Ω') α z =
      -((α : ℂ) * (z - (horizonOutTwoThirdsPlus M Ω' α : ℂ)) *
        (z - (horizonOutTwoThirdsMinus M Ω' α : ℂ))) / z := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hsqR : Real.sqrt (1 - 8 * α * (M - Ω')) ^ 2 = 1 - 8 * α * (M - Ω') := Real.sq_sqrt hdisc
  have hsqC : ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ) ^ 2 =
      1 - 8 * (α : ℂ) * ((M : ℂ) - (Ω' : ℂ)) := by
    have h := congr_arg (fun x : ℝ ↦ (x : ℂ)) hsqR
    push_cast at h
    exact h
  rw [kiselevFTwoThirdsC_def, horizonOutTwoThirdsPlus_def, horizonOutTwoThirdsMinus_def,
    horizonInTwoThirdsPlus_def, horizonInTwoThirdsMinus_def]
  push_cast
  field_simp [hz, hαC]
  linear_combination -hsqC

private lemma horizonOutTwoThirdsPlus_ne_minus {M Ω' α : ℝ}
    (hα : 0 < α) (hdisc : 8 * α * (M - Ω') < 1) :
    horizonOutTwoThirdsPlus M Ω' α ≠ horizonOutTwoThirdsMinus M Ω' α := by
  have hs_pos : 0 < Real.sqrt (1 - 8 * α * (M - Ω')) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  rw [horizonOutTwoThirdsPlus_def, horizonOutTwoThirdsMinus_def,
    horizonInTwoThirdsPlus_def, horizonInTwoThirdsMinus_def]
  exact (div_lt_div_of_pos_right (by linarith) (by positivity)).ne'

private lemma inv_kiselevFTwoThirdsC_plus_eventuallyEq {M Ω' α : ℝ}
    (hα : 0 < α) (hdisc : 8 * α * (M - Ω') < 1) :
    (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
      =ᶠ[𝓝[≠] (horizonOutTwoThirdsPlus M Ω' α : ℂ)]
      fun z ↦ (-z / ((α : ℂ) * (z - (horizonOutTwoThirdsMinus M Ω' α : ℂ)))) *
        (z - (horizonOutTwoThirdsPlus M Ω' α : ℂ))⁻¹ := by
  have hdisc_pos : 0 < 1 - 8 * α * (M - Ω') := sub_pos.mpr hdisc
  have hs_pos : 0 < Real.sqrt (1 - 8 * α * (M - Ω')) := Real.sqrt_pos.mpr hdisc_pos
  have hrp_pos : 0 < horizonOutTwoThirdsPlus M Ω' α := by
    rw [horizonOutTwoThirdsPlus_def, horizonInTwoThirdsPlus_def]
    positivity
  have hdiff_ne := horizonOutTwoThirdsPlus_ne_minus hα hdisc
  have hz0 : (horizonOutTwoThirdsPlus M Ω' α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrp_pos.ne'
  have hz1 : (horizonOutTwoThirdsPlus M Ω' α : ℂ) ≠ (horizonOutTwoThirdsMinus M Ω' α : ℂ) :=
    Complex.ofReal_injective.ne hdiff_ne
  filter_upwards [eventually_ne_pair_nhdsNE hz0 hz1, self_mem_nhdsWithin] with z hpair hne
  have hz_ne0 : z ≠ 0 := hpair.1
  have hz_nem : z - (horizonOutTwoThirdsMinus M Ω' α : ℂ) ≠ 0 := sub_ne_zero.mpr hpair.2
  have hz_nep : z - (horizonOutTwoThirdsPlus M Ω' α : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [kiselevFTwoThirdsC_eq_neg_mul_sub_div hα.ne' hz_ne0 hdisc_pos.le]
  field_simp [hz_ne0, hαC, hz_nem, hz_nep]

private lemma tendsto_sub_mul_inv_kiselevFTwoThirdsC_plus {M Ω' α : ℝ}
    (hα : 0 < α) (hdisc : 8 * α * (M - Ω') < 1) :
    Tendsto
      (fun z ↦ (z - (horizonOutTwoThirdsPlus M Ω' α : ℂ)) *
        (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
      (𝓝[≠] (horizonOutTwoThirdsPlus M Ω' α : ℂ))
      (𝓝 (-((1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ)) := by
  have hs_pos : 0 < Real.sqrt (1 - 8 * α * (M - Ω')) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hdiff_ne := horizonOutTwoThirdsPlus_ne_minus hα hdisc
  have hden_ne : (α : ℂ) * ((horizonOutTwoThirdsPlus M Ω' α : ℂ) -
      (horizonOutTwoThirdsMinus M Ω' α : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne')
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hdiff_ne))
  have heq :
      (fun z ↦ (z - (horizonOutTwoThirdsPlus M Ω' α : ℂ)) *
        (kiselevFTwoThirdsC (M - Ω') α z)⁻¹) =ᶠ[𝓝[≠] (horizonOutTwoThirdsPlus M Ω' α : ℂ)]
        fun z ↦ -z / ((α : ℂ) * (z - (horizonOutTwoThirdsMinus M Ω' α : ℂ))) := by
    filter_upwards [inv_kiselevFTwoThirdsC_plus_eventuallyEq hα hdisc,
      self_mem_nhdsWithin] with z hz hne
    have hsub : z - (horizonOutTwoThirdsPlus M Ω' α : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    rw [hz]
    field_simp [hsub]
  have hcont : ContinuousAt
      (fun z : ℂ ↦ -z / ((α : ℂ) * (z - (horizonOutTwoThirdsMinus M Ω' α : ℂ))))
      (horizonOutTwoThirdsPlus M Ω' α : ℂ) :=
    continuousAt_id.neg.div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
      hden_ne
  have hlim :
      Tendsto (fun z : ℂ ↦ -z / ((α : ℂ) * (z - (horizonOutTwoThirdsMinus M Ω' α : ℂ))))
        (𝓝[≠] (horizonOutTwoThirdsPlus M Ω' α : ℂ))
        (𝓝 (-(horizonOutTwoThirdsPlus M Ω' α : ℂ) /
          ((α : ℂ) * ((horizonOutTwoThirdsPlus M Ω' α : ℂ) -
            (horizonOutTwoThirdsMinus M Ω' α : ℂ))))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hval :
      -(horizonOutTwoThirdsPlus M Ω' α : ℂ) /
          ((α : ℂ) * ((horizonOutTwoThirdsPlus M Ω' α : ℂ) -
            (horizonOutTwoThirdsMinus M Ω' α : ℂ))) =
        (-((1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ) := by
    rw [horizonOutTwoThirdsPlus_def, horizonOutTwoThirdsMinus_def,
      horizonInTwoThirdsPlus_def, horizonInTwoThirdsMinus_def]
    push_cast
    have hsC : ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    field_simp [hsC, hαC]
    ring
  rw [hval] at hlim
  exact hlim.congr' heq.symm

/-- The reciprocal `w = -2 / 3` blackening function is meromorphic at the outer (`+`) horizon. -/
theorem meromorphicAt_inv_kiselevFTwoThirdsC_plus {M Ω' α : ℝ}
    (hα : 0 < α) (hdisc : 8 * α * (M - Ω') < 1) :
    MeromorphicAt (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
      (horizonOutTwoThirdsPlus M Ω' α : ℂ) := by
  have hdiff_ne := horizonOutTwoThirdsPlus_ne_minus hα hdisc
  have hden_ne : (α : ℂ) * ((horizonOutTwoThirdsPlus M Ω' α : ℂ) -
      (horizonOutTwoThirdsMinus M Ω' α : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne')
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hdiff_ne))
  have han : AnalyticAt ℂ
      (fun z : ℂ ↦ -z / ((α : ℂ) * (z - (horizonOutTwoThirdsMinus M Ω' α : ℂ))))
      (horizonOutTwoThirdsPlus M Ω' α : ℂ) :=
    analyticAt_id.neg.div (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)) hden_ne
  exact (han.meromorphicAt.mul
    (TauCeti.Contour.meromorphicAt_sub_inv (horizonOutTwoThirdsPlus M Ω' α : ℂ))).congr
    (inv_kiselevFTwoThirdsC_plus_eventuallyEq hα hdisc).symm

/-- At the outer (`+`) `w = -2 / 3` horizon, `(kiselevFTwoThirdsC (M - Ω') α)⁻¹` has at worst a
simple pole. -/
theorem neg_one_le_meromorphicOrderAt_inv_kiselevFTwoThirdsC_plus {M Ω' α : ℝ}
    (hα : 0 < α) (hdisc : 8 * α * (M - Ω') < 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
        (horizonOutTwoThirdsPlus M Ω' α : ℂ) :=
  TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
    (tendsto_sub_mul_inv_kiselevFTwoThirdsC_plus hα hdisc)

/-- Exact simple-pole residue of `(kiselevFTwoThirdsC (M - Ω') α)⁻¹` at the outer (`+`)
horizon. -/
theorem residue_inv_kiselevFTwoThirdsC_plus {M Ω' α : ℝ}
    (hα : 0 < α) (hdisc : 8 * α * (M - Ω') < 1) :
    TauCeti.Contour.residue (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
        (horizonOutTwoThirdsPlus M Ω' α : ℂ) =
      (-((1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_inv_kiselevFTwoThirdsC_plus hα hdisc)
    (tendsto_sub_mul_inv_kiselevFTwoThirdsC_plus hα hdisc)

private lemma inv_kiselevFTwoThirdsC_minus_eventuallyEq {M Ω' α : ℝ}
    (hα : 0 < α) (hMΩ : 0 < M - Ω') (hdisc : 8 * α * (M - Ω') < 1) :
    (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
      =ᶠ[𝓝[≠] (horizonOutTwoThirdsMinus M Ω' α : ℂ)]
      fun z ↦ (-z / ((α : ℂ) * (z - (horizonOutTwoThirdsPlus M Ω' α : ℂ)))) *
        (z - (horizonOutTwoThirdsMinus M Ω' α : ℂ))⁻¹ := by
  have hdisc_pos : 0 < 1 - 8 * α * (M - Ω') := sub_pos.mpr hdisc
  have hs_lt_one : Real.sqrt (1 - 8 * α * (M - Ω')) < 1 := by
    have hlt : 1 - 8 * α * (M - Ω') < 1 ^ 2 := by
      have : 0 < 8 * α * (M - Ω') := by positivity
      linarith
    exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hlt)
  have hrm_pos : 0 < horizonOutTwoThirdsMinus M Ω' α := by
    rw [horizonOutTwoThirdsMinus_def, horizonInTwoThirdsMinus_def]
    exact div_pos (sub_pos.mpr hs_lt_one) (by positivity)
  have hdiff_ne : horizonOutTwoThirdsMinus M Ω' α ≠ horizonOutTwoThirdsPlus M Ω' α :=
    (horizonOutTwoThirdsPlus_ne_minus hα hdisc).symm
  have hz0 : (horizonOutTwoThirdsMinus M Ω' α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrm_pos.ne'
  have hz1 : (horizonOutTwoThirdsMinus M Ω' α : ℂ) ≠ (horizonOutTwoThirdsPlus M Ω' α : ℂ) :=
    Complex.ofReal_injective.ne hdiff_ne
  filter_upwards [eventually_ne_pair_nhdsNE hz0 hz1, self_mem_nhdsWithin] with z hpair hne
  have hz_ne0 : z ≠ 0 := hpair.1
  have hz_nep : z - (horizonOutTwoThirdsPlus M Ω' α : ℂ) ≠ 0 := sub_ne_zero.mpr hpair.2
  have hz_nem : z - (horizonOutTwoThirdsMinus M Ω' α : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [kiselevFTwoThirdsC_eq_neg_mul_sub_div hα.ne' hz_ne0 hdisc_pos.le]
  field_simp [hz_ne0, hαC, hz_nep, hz_nem]

private lemma tendsto_sub_mul_inv_kiselevFTwoThirdsC_minus {M Ω' α : ℝ}
    (hα : 0 < α) (hMΩ : 0 < M - Ω') (hdisc : 8 * α * (M - Ω') < 1) :
    Tendsto
      (fun z ↦ (z - (horizonOutTwoThirdsMinus M Ω' α : ℂ)) *
        (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
      (𝓝[≠] (horizonOutTwoThirdsMinus M Ω' α : ℂ))
      (𝓝 (((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ)) := by
  have hs_pos : 0 < Real.sqrt (1 - 8 * α * (M - Ω')) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hdiff_ne : horizonOutTwoThirdsMinus M Ω' α ≠ horizonOutTwoThirdsPlus M Ω' α :=
    (horizonOutTwoThirdsPlus_ne_minus hα hdisc).symm
  have hden_ne : (α : ℂ) * ((horizonOutTwoThirdsMinus M Ω' α : ℂ) -
      (horizonOutTwoThirdsPlus M Ω' α : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne')
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hdiff_ne))
  have heq :
      (fun z ↦ (z - (horizonOutTwoThirdsMinus M Ω' α : ℂ)) *
        (kiselevFTwoThirdsC (M - Ω') α z)⁻¹) =ᶠ[𝓝[≠] (horizonOutTwoThirdsMinus M Ω' α : ℂ)]
        fun z ↦ -z / ((α : ℂ) * (z - (horizonOutTwoThirdsPlus M Ω' α : ℂ))) := by
    filter_upwards [inv_kiselevFTwoThirdsC_minus_eventuallyEq hα hMΩ hdisc,
      self_mem_nhdsWithin] with z hz hne
    have hsub : z - (horizonOutTwoThirdsMinus M Ω' α : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    rw [hz]
    field_simp [hsub]
  have hcont : ContinuousAt
      (fun z : ℂ ↦ -z / ((α : ℂ) * (z - (horizonOutTwoThirdsPlus M Ω' α : ℂ))))
      (horizonOutTwoThirdsMinus M Ω' α : ℂ) :=
    continuousAt_id.neg.div (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
      hden_ne
  have hlim :
      Tendsto (fun z : ℂ ↦ -z / ((α : ℂ) * (z - (horizonOutTwoThirdsPlus M Ω' α : ℂ))))
        (𝓝[≠] (horizonOutTwoThirdsMinus M Ω' α : ℂ))
        (𝓝 (-(horizonOutTwoThirdsMinus M Ω' α : ℂ) /
          ((α : ℂ) * ((horizonOutTwoThirdsMinus M Ω' α : ℂ) -
            (horizonOutTwoThirdsPlus M Ω' α : ℂ))))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hval :
      -(horizonOutTwoThirdsMinus M Ω' α : ℂ) /
          ((α : ℂ) * ((horizonOutTwoThirdsMinus M Ω' α : ℂ) -
            (horizonOutTwoThirdsPlus M Ω' α : ℂ))) =
        (((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ) := by
    set s : ℝ := Real.sqrt (1 - 8 * α * (M - Ω'))
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    rw [horizonOutTwoThirdsMinus_def, horizonOutTwoThirdsPlus_def,
      horizonInTwoThirdsMinus_def, horizonInTwoThirdsPlus_def]
    change -(((1 - s) / (2 * α) : ℝ) : ℂ) /
        ((α : ℂ) * (((1 - s) / (2 * α) : ℝ) - ((1 + s) / (2 * α) : ℝ))) =
      (-1 + 1 / (s : ℂ)) / (2 * (α : ℂ))
    push_cast
    field_simp [hsC, hαC]
    rw [show 1 - (s : ℂ) - (1 + (s : ℂ)) = -2 * (s : ℂ) by ring]
    field_simp [hsC]
    ring
  rw [hval] at hlim
  exact hlim.congr' heq.symm

/-- The reciprocal `w = -2 / 3` blackening function is meromorphic at the inner (`-`) horizon. -/
theorem meromorphicAt_inv_kiselevFTwoThirdsC_minus {M Ω' α : ℝ}
    (hα : 0 < α) (hMΩ : 0 < M - Ω') (hdisc : 8 * α * (M - Ω') < 1) :
    MeromorphicAt (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
      (horizonOutTwoThirdsMinus M Ω' α : ℂ) := by
  have hdiff_ne : horizonOutTwoThirdsMinus M Ω' α ≠ horizonOutTwoThirdsPlus M Ω' α :=
    (horizonOutTwoThirdsPlus_ne_minus hα hdisc).symm
  have hden_ne : (α : ℂ) * ((horizonOutTwoThirdsMinus M Ω' α : ℂ) -
      (horizonOutTwoThirdsPlus M Ω' α : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne')
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hdiff_ne))
  have han : AnalyticAt ℂ
      (fun z : ℂ ↦ -z / ((α : ℂ) * (z - (horizonOutTwoThirdsPlus M Ω' α : ℂ))))
      (horizonOutTwoThirdsMinus M Ω' α : ℂ) :=
    analyticAt_id.neg.div (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)) hden_ne
  exact (han.meromorphicAt.mul
    (TauCeti.Contour.meromorphicAt_sub_inv (horizonOutTwoThirdsMinus M Ω' α : ℂ))).congr
    (inv_kiselevFTwoThirdsC_minus_eventuallyEq hα hMΩ hdisc).symm

/-- At the inner (`-`) `w = -2 / 3` horizon, `(kiselevFTwoThirdsC (M - Ω') α)⁻¹` has at worst a
simple pole. -/
theorem neg_one_le_meromorphicOrderAt_inv_kiselevFTwoThirdsC_minus {M Ω' α : ℝ}
    (hα : 0 < α) (hMΩ : 0 < M - Ω') (hdisc : 8 * α * (M - Ω') < 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
        (horizonOutTwoThirdsMinus M Ω' α : ℂ) :=
  TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
    (tendsto_sub_mul_inv_kiselevFTwoThirdsC_minus hα hMΩ hdisc)

/-- Exact simple-pole residue of `(kiselevFTwoThirdsC (M - Ω') α)⁻¹` at the inner (`-`)
horizon. -/
theorem residue_inv_kiselevFTwoThirdsC_minus {M Ω' α : ℝ}
    (hα : 0 < α) (hMΩ : 0 < M - Ω') (hdisc : 8 * α * (M - Ω') < 1) :
    TauCeti.Contour.residue (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
        (horizonOutTwoThirdsMinus M Ω' α : ℂ) =
      (((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_inv_kiselevFTwoThirdsC_minus hα hMΩ hdisc)
    (tendsto_sub_mul_inv_kiselevFTwoThirdsC_minus hα hMΩ hdisc)

/-- Quarter-circle simple-pole limit at the outer (`+`) horizon for `w = -2 / 3`. -/
theorem tendsto_masslessTwoThirds_quarterCircle_plus {M Ω' α : ℝ}
    (hα : 0 < α) (hdisc : 8 * α * (M - Ω') < 1) :
    Tendsto
      (fun ε ↦ 2 * (Complex.arcIntegral (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
        (horizonOutTwoThirdsPlus M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(Real.pi / (2 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))) := by
  have hqc := Complex.tendsto_quarterCircle_residue
    (meromorphicAt_inv_kiselevFTwoThirdsC_plus hα hdisc)
    (neg_one_le_meromorphicOrderAt_inv_kiselevFTwoThirdsC_plus hα hdisc)
  rw [residue_inv_kiselevFTwoThirdsC_plus hα hdisc] at hqc
  have him := Complex.continuous_im.continuousAt.tendsto.comp hqc
  have hscaled := him.const_mul 2
  have hval :
      2 * (((Real.pi / 2 : ℂ) * Complex.I) *
          (-((1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ)).im =
        -(Real.pi / (2 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) := by
    let x : ℝ := -((1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α))
    have hx : (-((1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ) = (x : ℂ) := by
      dsimp [x]; push_cast; rfl
    have hpi : (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hprod : (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (x : ℂ) =
        (((Real.pi / 2 * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hx, hpi, hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    dsimp [x]
    ring
  rwa [hval] at hscaled

/-- Shrinking real-segment plus quarter-circle contour limit at the inner (`-`) event horizon
for `w = -2 / 3`. -/
theorem tendsto_masslessTwoThirds_contour_minus {M Ω' α : ℝ}
    (hα : 0 < α) (hΩ' : 0 < Ω') (hM : Ω' < M) (hdisc : 8 * α * M ≤ 1) :
    Tendsto
      (fun ε ↦ 2 * ((∫ t in (horizonInTwoThirdsMinus M α)..(horizonOutTwoThirdsMinus M Ω' α + ε),
        (kiselevFTwoThirdsC (M - Ω') α (t : ℂ))⁻¹) +
        Complex.arcIntegral (fun z ↦ (kiselevFTwoThirdsC (M - Ω') α z)⁻¹)
          (horizonOutTwoThirdsMinus M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi / (2 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))) := by
  have hMΩ : 0 < M - Ω' := sub_pos.mpr hM
  have hdiscMΩ : 8 * α * (M - Ω') < 1 := by nlinarith
  have hdiscM : 0 ≤ 1 - 8 * α * M := sub_nonneg.mpr hdisc
  have hdiscMΩ_pos : 0 < 1 - 8 * α * (M - Ω') := sub_pos.mpr hdiscMΩ
  have hsqrt_lt : Real.sqrt (1 - 8 * α * M) < Real.sqrt (1 - 8 * α * (M - Ω')) :=
    Real.sqrt_lt_sqrt hdiscM (by nlinarith)
  have hx : horizonOutTwoThirdsMinus M Ω' α < horizonInTwoThirdsMinus M α := by
    rw [horizonOutTwoThirdsMinus_def, horizonInTwoThirdsMinus_def, horizonInTwoThirdsMinus_def]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hrin_lt_plus : horizonInTwoThirdsMinus M α < horizonOutTwoThirdsPlus M Ω' α := by
    rw [horizonInTwoThirdsMinus_def, horizonOutTwoThirdsPlus_def, horizonInTwoThirdsPlus_def]
    have hnn : 0 ≤ Real.sqrt (1 - 8 * α * M) := Real.sqrt_nonneg _
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hs_lt_one : Real.sqrt (1 - 8 * α * (M - Ω')) < 1 := by
    have hlt : 1 - 8 * α * (M - Ω') < 1 ^ 2 := by
      have : 0 < 8 * α * (M - Ω') := by positivity
      linarith
    exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hlt)
  have hrm_pos : 0 < horizonOutTwoThirdsMinus M Ω' α := by
    rw [horizonOutTwoThirdsMinus_def, horizonInTwoThirdsMinus_def]
    exact div_pos (sub_pos.mpr hs_lt_one) (by positivity)
  have hreal :
      ∀ t ∈ Set.Ioc (horizonOutTwoThirdsMinus M Ω' α) (horizonInTwoThirdsMinus M α),
        ContinuousAt (fun s : ℝ ↦ (kiselevFTwoThirdsC (M - Ω') α (s : ℂ))⁻¹) t ∧
          ((kiselevFTwoThirdsC (M - Ω') α (t : ℂ))⁻¹).im = 0 := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hrm_pos ht.1
    have ht_ne0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hsub_m : (t : ℂ) - (horizonOutTwoThirdsMinus M Ω' α : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne ht.1.ne')
    have ht_lt_p : t < horizonOutTwoThirdsPlus M Ω' α := lt_of_le_of_lt ht.2 hrin_lt_plus
    have hsub_p : (t : ℂ) - (horizonOutTwoThirdsPlus M Ω' α : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne ht_lt_p.ne)
    have hf_ne : kiselevFTwoThirdsC (M - Ω') α (t : ℂ) ≠ 0 := by
      rw [kiselevFTwoThirdsC_eq_neg_mul_sub_div hα.ne' ht_ne0 hdiscMΩ_pos.le]
      exact div_ne_zero
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') hsub_p)
          hsub_m)) ht_ne0
    have hcont : ContinuousAt (fun s : ℝ ↦ (kiselevFTwoThirdsC (M - Ω') α (s : ℂ))⁻¹) t := by
      have hden : ContinuousAt (fun s : ℝ ↦ kiselevFTwoThirdsC (M - Ω') α (s : ℂ)) t := by
        simp_rw [kiselevFTwoThirdsC_def]
        exact (continuousAt_const.sub
          (continuousAt_const.div Complex.continuous_ofReal.continuousAt ht_ne0)).sub
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
      exact hden.inv₀ hf_ne
    have him : ((kiselevFTwoThirdsC (M - Ω') α (t : ℂ))⁻¹).im = 0 := by
      have hcoe : (kiselevFTwoThirdsC (M - Ω') α (t : ℂ))⁻¹ =
          (((kiselevFTwoThirds (M - Ω') α t)⁻¹ : ℝ) : ℂ) := by
        rw [kiselevFTwoThirdsC_def, kiselevFTwoThirds_def]
        push_cast
        rfl
      rw [hcoe, Complex.ofReal_im]
    exact ⟨hcont, him⟩
  have hbase := Complex.tendsto_im_realSegment_add_quarterCircle_residue hx
    (meromorphicAt_inv_kiselevFTwoThirdsC_minus hα hMΩ hdiscMΩ)
    (neg_one_le_meromorphicOrderAt_inv_kiselevFTwoThirdsC_minus hα hMΩ hdiscMΩ) hreal
  rw [residue_inv_kiselevFTwoThirdsC_minus hα hMΩ hdiscMΩ] at hbase
  have hre :
      ((((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ)).re =
        (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α) := by
    have hcast :
        (((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℂ) =
          ((((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [hre] at hbase
  have hscaled := hbase.const_mul 2
  have hlim :
      2 * (Real.pi / 2 * ((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α))) =
        (Real.pi / (2 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) := by
    ring
  rwa [hlim] at hscaled

private lemma hasDerivAt_inv_sqrt_twoThirds {M α Ω' : ℝ}
    (hα : 0 < α) (hpos : 0 < 1 - 8 * α * (M - Ω')) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - 8 * α * (M - x)) / (4 * α))
      (1 / Real.sqrt (1 - 8 * α * (M - Ω'))) Ω' := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 8 * α * (M - x)) (8 * α) Ω' :=
    ((((hasDerivAt_id Ω').const_sub M).const_mul (8 * α)).const_sub 1).congr_deriv (by ring)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp Ω' hlin
  have hs : Real.sqrt (1 - 8 * α * (M - Ω')) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine (hsqrt.div_const (4 * α)).congr_deriv ?_
  field_simp [hs, hα.ne']
  ring

private lemma continuousOn_inv_sqrt_twoThirds {M Ω α : ℝ}
    (hΩ0 : 0 ≤ Ω) (hα : 0 < α) (hdisc : 8 * α * M < 1) :
    ContinuousOn (fun Ω' : ℝ ↦ 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) (Set.uIcc 0 Ω) := by
  rw [Set.uIcc_of_le hΩ0]
  intro Ω' hΩ'
  have hpos : 0 < 1 - 8 * α * (M - Ω') := by nlinarith [hΩ'.1]
  have hs : Real.sqrt (1 - 8 * α * (M - Ω')) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hcont : ContinuousAt (fun x : ℝ ↦ 1 - 8 * α * (M - x)) Ω' := by fun_prop
  exact continuousWithinAt_const.div (hcont.sqrt.continuousWithinAt) hs

/-- Integrating the exact outer (`+`) branch quarter-circle limit over `Ω' ∈ [0, Ω]` gives
`imZetaMasslessTwoThirdsTruePlus`. -/
theorem imZetaMasslessTwoThirdsTruePlus_eq_integral {M Ω α : ℝ}
    (hΩ0 : 0 ≤ Ω) (_hΩM : Ω ≤ M) (hα : 0 < α) (hdisc : 8 * α * M < 1) :
    (∫ Ω' in (0 : ℝ)..Ω,
        -(Real.pi / (2 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')))) =
      imZetaMasslessTwoThirdsTruePlus M Ω α := by
  let G : ℝ → ℝ :=
    fun Ω' ↦ -(Real.pi / (2 * α)) * (Ω' + Real.sqrt (1 - 8 * α * (M - Ω')) / (4 * α))
  have hderiv :
      ∀ Ω' ∈ Set.uIcc (0 : ℝ) Ω,
        HasDerivAt G (-(Real.pi / (2 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')))) Ω' := by
    intro Ω' hΩ'
    rw [Set.uIcc_of_le hΩ0] at hΩ'
    have hpos : 0 < 1 - 8 * α * (M - Ω') := by nlinarith [hΩ'.1]
    exact ((hasDerivAt_id Ω').add (hasDerivAt_inv_sqrt_twoThirds hα hpos)).const_mul
      (-(Real.pi / (2 * α)))
  have hint :
      IntervalIntegrable
        (fun Ω' ↦ -(Real.pi / (2 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))
        volume 0 Ω :=
    (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_inv_sqrt_twoThirds hΩ0 hα hdisc))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    imZetaMasslessTwoThirdsTruePlus_def]
  simp only [G, sub_zero]
  ring

/-- Integrating the exact inner (`-`) branch contour limit over `Ω' ∈ [0, Ω]` gives
`imZetaMasslessTwoThirdsTrueMinus`. -/
theorem imZetaMasslessTwoThirdsTrueMinus_eq_integral {M Ω α : ℝ}
    (hΩ0 : 0 ≤ Ω) (_hΩM : Ω ≤ M) (hα : 0 < α) (hdisc : 8 * α * M < 1) :
    (∫ Ω' in (0 : ℝ)..Ω,
        (Real.pi / (2 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')))) =
      imZetaMasslessTwoThirdsTrueMinus M Ω α := by
  let G : ℝ → ℝ :=
    fun Ω' ↦ (Real.pi / (2 * α)) * (-Ω' + Real.sqrt (1 - 8 * α * (M - Ω')) / (4 * α))
  have hderiv :
      ∀ Ω' ∈ Set.uIcc (0 : ℝ) Ω,
        HasDerivAt G ((Real.pi / (2 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')))) Ω' := by
    intro Ω' hΩ'
    rw [Set.uIcc_of_le hΩ0] at hΩ'
    have hpos : 0 < 1 - 8 * α * (M - Ω') := by nlinarith [hΩ'.1]
    exact (((hasDerivAt_id Ω').neg).add (hasDerivAt_inv_sqrt_twoThirds hα hpos)).const_mul
      (Real.pi / (2 * α))
  have hint :
      IntervalIntegrable
        (fun Ω' ↦ (Real.pi / (2 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))
        volume 0 Ω :=
    (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_inv_sqrt_twoThirds hΩ0 hα hdisc))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    imZetaMasslessTwoThirdsTrueMinus_def]
  simp only [G, sub_zero]
  ring

/-- Sign separation refuting the `w = -2 / 3` claimed action against the true `+`-branch contour
action: `imZetaMasslessTwoThirdsTruePlus < 0 < imZetaMasslessTwoThirdsClaimed`. -/
theorem masslessTwoThirds_truePlus_lt_zero_and_claimed_pos {M Ω α : ℝ}
    (hα : 0 < α) (hΩ : 0 < Ω) (_hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    imZetaMasslessTwoThirdsTruePlus M Ω α < 0 ∧ 0 < imZetaMasslessTwoThirdsClaimed M Ω α := by
  have hdiscM : 0 ≤ 1 - 8 * α * M := sub_nonneg.mpr hdisc
  have hsqrt : Real.sqrt (1 - 8 * α * M) < Real.sqrt (1 - 8 * α * (M - Ω)) :=
    Real.sqrt_lt_sqrt hdiscM (by nlinarith)
  have hsum_pos :
      0 < Ω + (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * M)) / (4 * α) :=
    add_pos hΩ (div_pos (sub_pos.mpr hsqrt) (by positivity))
  constructor
  · rw [imZetaMasslessTwoThirdsTruePlus_def]
    exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (div_pos Real.pi_pos (by positivity))) hsum_pos
  · rw [imZetaMasslessTwoThirdsClaimed_def]
    exact mul_pos (div_pos Real.pi_pos two_pos) hsum_pos

/-- Case-2 refutation: the claimed `w = -2 / 3` massless action differs from the true
outer-branch (`+`) contour action across the entire physical parameter domain. -/
theorem masslessTwoThirds_claimed_ne_truePlus {M Ω α : ℝ}
    (hα : 0 < α) (hΩ : 0 < Ω) (hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    imZetaMasslessTwoThirdsClaimed M Ω α ≠ imZetaMasslessTwoThirdsTruePlus M Ω α := by
  have h := masslessTwoThirds_truePlus_lt_zero_and_claimed_pos hα hΩ hΩM hdisc
  exact (lt_trans h.1 h.2).ne'

/-- Case-2 refutation: the claimed `w = -2 / 3` massless tunneling probability differs from the
true outer-branch (`+`) tunneling probability across the entire physical domain. -/
theorem masslessTwoThirds_claimed_prob_ne_truePlus {M Ω α : ℝ}
    (hα : 0 < α) (hΩ : 0 < Ω) (hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    tunnelingProb (imZetaMasslessTwoThirdsClaimed M Ω α) ≠
      tunnelingProb (imZetaMasslessTwoThirdsTruePlus M Ω α) := by
  rw [tunnelingProb_def, tunnelingProb_def]
  intro heq
  have hinj := Real.exp_injective heq
  exact masslessTwoThirds_claimed_ne_truePlus hα hΩ hΩM hdisc (by linarith)

/-- Small-`α` limit of the true inner-branch (`-`) `w = -2 / 3` action: it converges to the
mass-dependent Schwarzschild action `2 π (M Ω - Ω ^ 2 / 2)`. -/
theorem masslessTwoThirds_smallAlpha_limit_trueMinus {M Ω : ℝ} (hΩ : 0 < Ω) (hΩM : Ω < M) :
    Tendsto (fun α ↦ imZetaMasslessTwoThirdsTrueMinus M Ω α) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * Real.pi * (M * Ω - Ω ^ 2 / 2))) := by
  have hM : 0 < M := lt_trans hΩ hΩM
  let s1 : ℝ → ℝ := fun α ↦ Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ → ℝ := fun α ↦ Real.sqrt (1 - 8 * α * M)
  let g : ℝ → ℝ := fun α ↦
    (4 * Real.pi * Ω / (s1 α + s2 α)) * ((M - Ω) / (1 + s1 α) + M / (1 + s2 α))
  have heq : (fun α ↦ imZetaMasslessTwoThirdsTrueMinus M Ω α) =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (by positivity : 0 < 8 * M))] with α hα
    have hα0 : 0 < α := hα.1
    have hdiscM : 8 * α * M < 1 := by
      have hmul : α * (8 * M) < 1 := (lt_div_iff₀ (by positivity : 0 < 8 * M)).mp hα.2
      linarith
    have hdiscMΩ : 8 * α * (M - Ω) < 1 := by nlinarith
    have hs1_pos : 0 < s1 α := Real.sqrt_pos.mpr (sub_pos.mpr hdiscMΩ)
    have hs2_pos : 0 < s2 α := Real.sqrt_pos.mpr (sub_pos.mpr hdiscM)
    have hsq1 : s1 α ^ 2 = 1 - 8 * α * (M - Ω) := Real.sq_sqrt (sub_pos.mpr hdiscMΩ).le
    have hsq2 : s2 α ^ 2 = 1 - 8 * α * M := Real.sq_sqrt (sub_pos.mpr hdiscM).le
    have hs12 : s1 α + s2 α ≠ 0 := (add_pos hs1_pos hs2_pos).ne'
    have h1s1 : 1 + s1 α ≠ 0 := by linarith
    have h1s2 : 1 + s2 α ≠ 0 := by linarith
    have hq : (s1 α - s2 α) / (4 * α) = 2 * Ω / (s1 α + s2 α) := by
      field_simp [hα0.ne', hs12]
      linear_combination hsq1 - hsq2
    have h1m1 : 1 - s1 α = 8 * α * (M - Ω) / (1 + s1 α) := by
      field_simp [h1s1]
      linear_combination -hsq1
    have h1m2 : 1 - s2 α = 8 * α * M / (1 + s2 α) := by
      field_simp [h1s2]
      linear_combination -hsq2
    rw [imZetaMasslessTwoThirdsTrueMinus_def]
    calc
      (Real.pi / (2 * α)) * (-Ω + (s1 α - s2 α) / (4 * α))
          = (Real.pi / (2 * α)) * (-Ω + 2 * Ω / (s1 α + s2 α)) := by rw [hq]
      _ = (Real.pi / (2 * α)) * (Ω * ((1 - s1 α) + (1 - s2 α)) / (s1 α + s2 α)) := by
          congr 1
          field_simp [hs12]
          ring
      _ = (Real.pi / (2 * α)) *
            (Ω * (8 * α * (M - Ω) / (1 + s1 α) + 8 * α * M / (1 + s2 α)) / (s1 α + s2 α)) := by
          rw [h1m1, h1m2]
      _ = g α := by
          dsimp only [g]
          field_simp [hα0.ne', hs12, h1s1, h1s2]
          ring
  have hs1_lim : Tendsto s1 (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt s1 0 := by
      have : ContinuousAt (fun α : ℝ ↦ 1 - 8 * α * (M - Ω)) 0 := by fun_prop
      exact this.sqrt
    simpa [s1] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hs2_lim : Tendsto s2 (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt s2 0 := by
      have : ContinuousAt (fun α : ℝ ↦ 1 - 8 * α * M) 0 := by fun_prop
      exact this.sqrt
    simpa [s2] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hg_lim : Tendsto g (𝓝[>] (0 : ℝ))
      (𝓝 ((4 * Real.pi * Ω / (1 + 1)) * ((M - Ω) / (1 + 1) + M / (1 + 1)))) :=
    (tendsto_const_nhds.div (hs1_lim.add hs2_lim) (by norm_num)).mul
      ((tendsto_const_nhds.div (tendsto_const_nhds.add hs1_lim) (by norm_num)).add
        (tendsto_const_nhds.div (tendsto_const_nhds.add hs2_lim) (by norm_num)))
  have hval :
      (4 * Real.pi * Ω / (1 + 1)) * ((M - Ω) / (1 + 1) + M / (1 + 1)) =
        2 * Real.pi * (M * Ω - Ω ^ 2 / 2) := by ring
  rw [hval] at hg_lim
  exact hg_lim.congr' heq.symm

/-- Small-`α` limit of the true inner-branch (`-`) `w = -2 / 3` tunneling probability: it
converges to the mass-dependent Schwarzschild tunneling probability
`exp (-4 π (M Ω - Ω ^ 2 / 2))`. -/
theorem masslessTwoThirds_smallAlpha_limit_trueMinus_prob {M Ω : ℝ} (hΩ : 0 < Ω) (hΩM : Ω < M) :
    Tendsto (fun α ↦ tunnelingProb (imZetaMasslessTwoThirdsTrueMinus M Ω α)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-4 * Real.pi * (M * Ω - Ω ^ 2 / 2)))) := by
  have hexp :
      Tendsto (fun α ↦ Real.exp (-2 * imZetaMasslessTwoThirdsTrueMinus M Ω α)) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (-2 * (2 * Real.pi * (M * Ω - Ω ^ 2 / 2))))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      (masslessTwoThirds_smallAlpha_limit_trueMinus hΩ hΩM)
  have hval : -2 * (2 * Real.pi * (M * Ω - Ω ^ 2 / 2)) = -4 * Real.pi * (M * Ω - Ω ^ 2 / 2) := by
    ring
  simpa [tunnelingProb_def, hval] using hexp

/-- Small-`α` limit of the claimed `w = -2 / 3` action from the source manuscript: it converges
to `π Ω` (yielding the claimed mass-independent `exp (-2 π Ω)`). -/
theorem masslessTwoThirds_smallAlpha_limit_claimed {M Ω : ℝ} (hΩ : 0 < Ω) (hΩM : Ω < M) :
    Tendsto (fun α ↦ imZetaMasslessTwoThirdsClaimed M Ω α) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi * Ω)) := by
  have hM : 0 < M := lt_trans hΩ hΩM
  let s1 : ℝ → ℝ := fun α ↦ Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ → ℝ := fun α ↦ Real.sqrt (1 - 8 * α * M)
  let g : ℝ → ℝ := fun α ↦ (Real.pi / 2) * (Ω + 2 * Ω / (s1 α + s2 α))
  have heq : (fun α ↦ imZetaMasslessTwoThirdsClaimed M Ω α) =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (by positivity : 0 < 8 * M))] with α hα
    have hα0 : 0 < α := hα.1
    have hdiscM : 8 * α * M < 1 := by
      have hmul : α * (8 * M) < 1 := (lt_div_iff₀ (by positivity : 0 < 8 * M)).mp hα.2
      linarith
    have hdiscMΩ : 8 * α * (M - Ω) < 1 := by nlinarith
    have hs1_pos : 0 < s1 α := Real.sqrt_pos.mpr (sub_pos.mpr hdiscMΩ)
    have hs2_pos : 0 < s2 α := Real.sqrt_pos.mpr (sub_pos.mpr hdiscM)
    have hsq1 : s1 α ^ 2 = 1 - 8 * α * (M - Ω) := Real.sq_sqrt (sub_pos.mpr hdiscMΩ).le
    have hsq2 : s2 α ^ 2 = 1 - 8 * α * M := Real.sq_sqrt (sub_pos.mpr hdiscM).le
    have hs12 : s1 α + s2 α ≠ 0 := (add_pos hs1_pos hs2_pos).ne'
    have hq : (s1 α - s2 α) / (4 * α) = 2 * Ω / (s1 α + s2 α) := by
      field_simp [hα0.ne', hs12]
      linear_combination hsq1 - hsq2
    rw [imZetaMasslessTwoThirdsClaimed_def]
    calc
      (Real.pi / 2) * (Ω + (s1 α - s2 α) / (4 * α))
          = (Real.pi / 2) * (Ω + 2 * Ω / (s1 α + s2 α)) := by rw [hq]
      _ = g α := rfl
  have hs1_lim : Tendsto s1 (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt s1 0 := by
      have : ContinuousAt (fun α : ℝ ↦ 1 - 8 * α * (M - Ω)) 0 := by fun_prop
      exact this.sqrt
    simpa [s1] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hs2_lim : Tendsto s2 (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt s2 0 := by
      have : ContinuousAt (fun α : ℝ ↦ 1 - 8 * α * M) 0 := by fun_prop
      exact this.sqrt
    simpa [s2] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi / 2) * (Ω + 2 * Ω / (1 + 1)))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.add (tendsto_const_nhds.div (hs1_lim.add hs2_lim) (by norm_num)))
  have hval : (Real.pi / 2) * (Ω + 2 * Ω / (1 + 1)) = Real.pi * Ω := by ring
  rw [hval] at hg_lim
  exact hg_lim.congr' heq.symm

/-- Small-`α` limit of the claimed `w = -2 / 3` tunneling probability: `exp (-2 π Ω)`. -/
theorem masslessTwoThirds_smallAlpha_limit_claimed_prob {M Ω : ℝ} (hΩ : 0 < Ω) (hΩM : Ω < M) :
    Tendsto (fun α ↦ tunnelingProb (imZetaMasslessTwoThirdsClaimed M Ω α)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-2 * Real.pi * Ω))) := by
  have hexp :
      Tendsto (fun α ↦ Real.exp (-2 * imZetaMasslessTwoThirdsClaimed M Ω α)) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (-2 * (Real.pi * Ω)))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      (masslessTwoThirds_smallAlpha_limit_claimed hΩ hΩM)
  have hval : -2 * (Real.pi * Ω) = -2 * Real.pi * Ω := by ring
  simpa [tunnelingProb_def, hval] using hexp

/-- For any `(M, Ω)` with `0 < Ω < M` and `2 (M - Ω / 2) ≠ 1`, the claimed `w = -2 / 3` action
differs from the true inner-branch (`-`) action for all sufficiently small `α > 0`. -/
theorem masslessTwoThirds_claimed_ne_trueMinus_eventually {M Ω : ℝ}
    (hΩ : 0 < Ω) (hΩM : Ω < M) (hne : 2 * (M - Ω / 2) ≠ 1) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      imZetaMasslessTwoThirdsClaimed M Ω α ≠ imZetaMasslessTwoThirdsTrueMinus M Ω α := by
  have hlim_ne : Real.pi * Ω - 2 * Real.pi * (M * Ω - Ω ^ 2 / 2) ≠ 0 := by
    intro heq
    have hdiff : Real.pi * Ω * (1 - 2 * (M - Ω / 2)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hpiΩ | hfac
    · exact (mul_pos Real.pi_pos hΩ).ne' hpiΩ
    · exact hne (by linarith)
  have hsub :
      Tendsto
        (fun α ↦ imZetaMasslessTwoThirdsClaimed M Ω α - imZetaMasslessTwoThirdsTrueMinus M Ω α)
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * Ω - 2 * Real.pi * (M * Ω - Ω ^ 2 / 2))) :=
    (masslessTwoThirds_smallAlpha_limit_claimed hΩ hΩM).sub
      (masslessTwoThirds_smallAlpha_limit_trueMinus hΩ hΩM)
  exact (hsub.eventually_ne hlim_ne).mono fun α h ↦ sub_ne_zero.mp h

/-- Explicit numerical counterexample showing `imZetaMasslessTwoThirdsClaimed ≠
imZetaMasslessTwoThirdsTrueMinus` at `(M, Ω, α) = (1 / 2, 1 / 10, 1 / 10)`. -/
theorem masslessTwoThirds_claimed_ne_trueMinus_witness :
    imZetaMasslessTwoThirdsClaimed (1 / 2) (1 / 10) (1 / 10) ≠
      imZetaMasslessTwoThirdsTrueMinus (1 / 2) (1 / 10) (1 / 10) := by
  let s1 : ℝ := Real.sqrt (1 - 8 * (1 / 10) * (1 / 2 - 1 / 10))
  let s2 : ℝ := Real.sqrt (1 - 8 * (1 / 10) * (1 / 2))
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs1_lt : s1 < 33 / 40 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs2_lt : s2 < 39 / 50 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq1 : s1 ^ 2 = 17 / 25 := by
    dsimp [s1]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq2 : s2 ^ 2 = 3 / 5 := by
    dsimp [s2]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum_lt : s1 + s2 < 18 / 11 := by linarith
  have hsum_pos : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
  have hq_gt : 11 / 9 * (1 / 10 : ℝ) < (s1 - s2) / (4 * (1 / 10)) := by
    have hprod : (s1 - s2) * (s1 + s2) = 2 / 25 := by linear_combination hsq1 - hsq2
    have heq : (s1 - s2) / (4 * (1 / 10)) = 2 * (1 / 10 : ℝ) / (s1 + s2) := by
      field_simp [hsum_pos.ne']
      linarith [hprod]
    have hinv : (11 / 18 : ℝ) < (s1 + s2)⁻¹ :=
      (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 11 / 18) hsum_pos).mpr (by norm_num at *; linarith)
    calc
      11 / 9 * (1 / 10 : ℝ) = (2 * (1 / 10 : ℝ)) * (11 / 18) := by norm_num
      _ < (2 * (1 / 10 : ℝ)) * (s1 + s2)⁻¹ := by gcongr
      _ = (s1 - s2) / (4 * (1 / 10)) := by rw [heq]; ring
  have hlt :
      imZetaMasslessTwoThirdsClaimed (1 / 2) (1 / 10) (1 / 10) <
        imZetaMasslessTwoThirdsTrueMinus (1 / 2) (1 / 10) (1 / 10) := by
    rw [imZetaMasslessTwoThirdsClaimed_def, imZetaMasslessTwoThirdsTrueMinus_def]
    change (Real.pi / 2) * (1 / 10 + (s1 - s2) / (4 * (1 / 10))) <
      (Real.pi / (2 * (1 / 10))) * (-(1 / 10) + (s1 - s2) / (4 * (1 / 10)))
    have hdiff :
        (Real.pi / (2 * (1 / 10))) * (-(1 / 10) + (s1 - s2) / (4 * (1 / 10))) -
            (Real.pi / 2) * (1 / 10 + (s1 - s2) / (4 * (1 / 10))) =
          (9 * Real.pi / 2) * ((s1 - s2) / (4 * (1 / 10)) - 11 / 9 * (1 / 10)) := by
      ring
    have hpos : 0 < (9 * Real.pi / 2) * ((s1 - s2) / (4 * (1 / 10)) - 11 / 9 * (1 / 10)) :=
      mul_pos (by positivity) (sub_pos.mpr hq_gt)
    linarith
  exact hlt.ne

/-- Explicit numerical counterexample showing `tunnelingProb` of the claimed `w = -2 / 3` action
differs from that of the true inner-branch (`-`) action. -/
theorem masslessTwoThirds_claimed_prob_ne_trueMinus_witness :
    tunnelingProb (imZetaMasslessTwoThirdsClaimed (1 / 2) (1 / 10) (1 / 10)) ≠
      tunnelingProb (imZetaMasslessTwoThirdsTrueMinus (1 / 2) (1 / 10) (1 / 10)) := by
  rw [tunnelingProb_def, tunnelingProb_def]
  intro heq
  exact masslessTwoThirds_claimed_ne_trueMinus_witness (by linarith [Real.exp_injective heq])

/-- Non-vacuity witness showing the physical standing domain for `w = -2 / 3` massless tunneling
is nonempty and simultaneously witnesses all Case-2 refutations at `(1 / 2, 1 / 10, 1 / 10)`. -/
theorem masslessTwoThirds_standing_nonvacuous :
    ∃ M Ω α : ℝ,
      0 < α ∧ 0 < Ω ∧ Ω < M ∧ 8 * α * M < 1 ∧
        imZetaMasslessTwoThirdsClaimed M Ω α ≠ imZetaMasslessTwoThirdsTruePlus M Ω α ∧
        imZetaMasslessTwoThirdsClaimed M Ω α ≠ imZetaMasslessTwoThirdsTrueMinus M Ω α := by
  refine ⟨1 / 2, 1 / 10, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    masslessTwoThirds_claimed_ne_trueMinus_witness⟩
  exact masslessTwoThirds_claimed_ne_truePlus (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end TwoThirds

end Papers.arxiv_2408_15711

end
