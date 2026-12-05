module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leia Barrowes, Fred C. Adams, Anthony M.
   Bloch, John T. Giblin,, Scott Watson, "Generalized Models for Inflationary Preheating:
   Oscillations and Symmetries", arXiv:2401.13083 (v1), https://arxiv.org/abs/2401.13083, DOI:
   https://doi.org/10.1103/PhysRevD.110.123511. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_13083.InflatonOscillator

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mixed-Potential Virial Cosmology, Continuity Scaling, and Growth-to-Expansion Ratios

Formalizes Section 5 (equations 691–752) and Appendix B (equations 975–979) of
Barrowes–Adams–Bloch–Giblin–Watson (`arXiv:2401.13083v1`):
1. Dynamical virial theorem and averaged equation-of-state parameter `<w>` for the mixed
   massive-quartic potential `m² φ² / 2 + λ φ⁴ / 4`.
2. Cycle-averaged quadratic and quartic moments of `quarticTrialProfile ε`, including the
   footnote 4 ratio bounds `0.73 < f₄(ε) / f₂(ε) ≤ 0.75` for `0 ≤ ε ≤ 19 / 100`.
3. Averaged Friedmann-continuity ODE, its exact implicit solution `y √(1 + u₀ y) = √(1 + u₀) a⁻³`,
   unique positive branch, monotonicity and quartic/quadratic scaling bounds, and the
   non-monotonic turnaround of the Hill forcing parameter `q(amp)` in the `(A, q)` plane.
4. Quartic frequency-to-Hubble scaling and physical vs. dimensionless growth-rate scaling `γ / H`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13083

open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

/-! ### 1. Dynamical Virial Theorem and Equation of State -/

/-- Mixed massive-quartic inflaton potential `V(x) = m² x² / 2 + λ x⁴ / 4`. -/
def mixedPotential (m lam x : ℝ) : ℝ := m ^ 2 * x ^ 2 / 2 + lam * x ^ 4 / 4

/-- Definitional equality for `mixedPotential`. -/
theorem mixedPotential_def (m lam x : ℝ) :
    mixedPotential m lam x = m ^ 2 * x ^ 2 / 2 + lam * x ^ 4 / 4 := (rfl)

/-- Evaluation lemma for `mixedPotential`. -/
@[simp]
theorem mixedPotential_apply (m lam x : ℝ) :
    mixedPotential m lam x = m ^ 2 * x ^ 2 / 2 + lam * x ^ 4 / 4 := (rfl)

/-- Cycle-averaged equation-of-state parameter `<w>` for the mixed massive-quartic potential. -/
def mixedOscillatorW (m lam avgPhi2 avgPhi4 : ℝ) : ℝ :=
  lam * avgPhi4 / (4 * m ^ 2 * avgPhi2 + 3 * lam * avgPhi4)

/-- Definitional equality for `mixedOscillatorW`. -/
theorem mixedOscillatorW_def (m lam avgPhi2 avgPhi4 : ℝ) :
    mixedOscillatorW m lam avgPhi2 avgPhi4 =
      lam * avgPhi4 / (4 * m ^ 2 * avgPhi2 + 3 * lam * avgPhi4) := (rfl)

/-- Evaluation lemma for `mixedOscillatorW`. -/
@[simp]
theorem mixedOscillatorW_apply (m lam avgPhi2 avgPhi4 : ℝ) :
    mixedOscillatorW m lam avgPhi2 avgPhi4 =
      lam * avgPhi4 / (4 * m ^ 2 * avgPhi2 + 3 * lam * avgPhi4) := (rfl)

/-- Dynamical virial identity over one oscillation period `T`:
`∫₀ᵀ (φ')² = ∫₀ᵀ (m² φ² + λ φ⁴)` for any periodic solution of `φ'' + m² φ + λ φ³ = 0`. -/
theorem mixedPotential_virial_integral {m lam T : ℝ} {φ φ' : ℝ → ℝ}
    (hderiv1 : ∀ t, HasDerivAt φ (φ' t) t)
    (hderiv2 : ∀ t, HasDerivAt φ' (-(m ^ 2 * φ t + lam * φ t ^ 3)) t)
    (hcont' : Continuous φ')
    (hper : Function.Periodic φ T)
    (hper' : Function.Periodic φ' T) :
    ∫ t in (0 : ℝ)..T, φ' t ^ 2 = ∫ t in (0 : ℝ)..T, (m ^ 2 * φ t ^ 2 + lam * φ t ^ 4) := by
  have hcont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv1 t).continuousAt
  have hcont2 : Continuous (fun t ↦ -(m ^ 2 * φ t + lam * φ t ^ 3)) := by fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ hderiv1 t) (fun t _ ↦ hderiv2 t)
    (hcont'.intervalIntegrable 0 T) (hcont2.intervalIntegrable 0 T)
  have hbdy : φ T * φ' T - φ 0 * φ' 0 = 0 := by
    have hT0 := hper 0; have h'T0 := hper' 0
    rw [zero_add] at hT0 h'T0
    rw [hT0, h'T0, sub_self]
  have hsq : (∫ t in (0 : ℝ)..T, φ' t ^ 2) = ∫ t in (0 : ℝ)..T, φ' t * φ' t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
  have hrhs : (∫ t in (0 : ℝ)..T, φ t * -(m ^ 2 * φ t + lam * φ t ^ 3)) =
      -(∫ t in (0 : ℝ)..T, (m ^ 2 * φ t ^ 2 + lam * φ t ^ 4)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
  rw [hsq]
  linarith [hibp, hbdy, hrhs]

/-- Cycle-averaged pressure-to-energy ratio equals `mixedOscillatorW`. -/
theorem mixedOscillatorW_eq_pressure_div_energy {m lam T : ℝ} {φ φ' : ℝ → ℝ}
    (hT : 0 < T)
    (hderiv1 : ∀ t, HasDerivAt φ (φ' t) t)
    (hderiv2 : ∀ t, HasDerivAt φ' (-(m ^ 2 * φ t + lam * φ t ^ 3)) t)
    (hcont' : Continuous φ')
    (hper : Function.Periodic φ T)
    (hper' : Function.Periodic φ' T) :
    (∫ t in (0 : ℝ)..T, (φ' t ^ 2 / 2 - mixedPotential m lam (φ t))) /
        (∫ t in (0 : ℝ)..T, (φ' t ^ 2 / 2 + mixedPotential m lam (φ t))) =
      mixedOscillatorW m lam (T⁻¹ * ∫ t in (0 : ℝ)..T, φ t ^ 2)
        (T⁻¹ * ∫ t in (0 : ℝ)..T, φ t ^ 4) := by
  have hcont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv1 t).continuousAt
  have hvir := mixedPotential_virial_integral hderiv1 hderiv2 hcont' hper hper'
  have hi_k : IntervalIntegrable (fun t ↦ φ' t ^ 2 / 2) volume 0 T :=
    ((hcont'.pow 2).div_const 2).intervalIntegrable 0 T
  have hi_v : IntervalIntegrable (fun t ↦ mixedPotential m lam (φ t)) volume 0 T := by
    simp_rw [mixedPotential_apply]
    exact (((hcont.pow 2).const_mul (m ^ 2)).div_const 2 |>.add
      (((hcont.pow 4).const_mul lam).div_const 4)).intervalIntegrable 0 T
  have hi_2 : IntervalIntegrable (fun t ↦ φ t ^ 2) volume 0 T :=
    (hcont.pow 2).intervalIntegrable 0 T
  have hi_4 : IntervalIntegrable (fun t ↦ φ t ^ 4) volume 0 T :=
    (hcont.pow 4).intervalIntegrable 0 T
  set A2 := ∫ t in (0 : ℝ)..T, φ t ^ 2
  set A4 := ∫ t in (0 : ℝ)..T, φ t ^ 4
  have hK : (∫ t in (0 : ℝ)..T, φ' t ^ 2 / 2) = (m ^ 2 * A2 + lam * A4) / 2 := by
    rw [intervalIntegral.integral_div, hvir,
      intervalIntegral.integral_add (hi_2.const_mul (m ^ 2)) (hi_4.const_mul lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hV : (∫ t in (0 : ℝ)..T, mixedPotential m lam (φ t)) =
      m ^ 2 * A2 / 2 + lam * A4 / 4 := by
    simp_rw [mixedPotential_apply]
    rw [intervalIntegral.integral_add ((hi_2.const_mul (m ^ 2)).div_const 2)
        ((hi_4.const_mul lam).div_const 4),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub hi_k hi_v, intervalIntegral.integral_add hi_k hi_v,
    hK, hV, mixedOscillatorW_apply]
  have hnum_eq : (m ^ 2 * A2 + lam * A4) / 2 - (m ^ 2 * A2 / 2 + lam * A4 / 4) =
      lam * A4 / 4 := by ring
  have hden_eq : (m ^ 2 * A2 + lam * A4) / 2 + (m ^ 2 * A2 / 2 + lam * A4 / 4) =
      (4 * m ^ 2 * A2 + 3 * lam * A4) / 4 := by ring
  rw [hnum_eq, hden_eq]
  have hTne : T ≠ 0 := hT.ne'
  rw [show lam * (T⁻¹ * A4) = T⁻¹ * (lam * A4) by ring,
    show 4 * m ^ 2 * (T⁻¹ * A2) + 3 * lam * (T⁻¹ * A4) =
      T⁻¹ * (4 * m ^ 2 * A2 + 3 * lam * A4) by ring]
  by_cases hzero : 4 * m ^ 2 * A2 + 3 * lam * A4 = 0
  · simp [hzero]
  · field_simp [hTne, hzero]

/-- Physical bounds `0 ≤ <w> ≤ 1 / 3` for non-negative `λ, ⟨φ²⟩, ⟨φ⁴⟩`. -/
theorem mixedOscillatorW_bounds {m lam A2 A4 : ℝ}
    (hlam : 0 ≤ lam) (hA2 : 0 ≤ A2) (hA4 : 0 ≤ A4) :
    0 ≤ mixedOscillatorW m lam A2 A4 ∧ mixedOscillatorW m lam A2 A4 ≤ 1 / 3 := by
  rw [mixedOscillatorW_apply]
  have hnum : 0 ≤ lam * A4 := mul_nonneg hlam hA4
  have hden : 0 ≤ 4 * m ^ 2 * A2 + 3 * lam * A4 := by positivity
  refine ⟨div_nonneg hnum hden, ?_⟩
  rcases eq_or_lt_of_le hden with hden0 | hden_pos
  · rw [← hden0, div_zero]; norm_num
  · rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [sq_nonneg m, mul_nonneg (sq_nonneg m) hA2]

/-- Pure quartic equation of state: `<w> = 1 / 3` when `m = 0`, `0 < lam`, `0 < A4`. -/
theorem mixedOscillatorW_pure_quartic {lam A2 A4 : ℝ} (hlam : 0 < lam) (hA4 : 0 < A4) :
    mixedOscillatorW 0 lam A2 A4 = 1 / 3 := by
  rw [mixedOscillatorW_apply]
  have hne : lam * A4 ≠ 0 := (mul_pos hlam hA4).ne'
  field_simp [hne]
  ring

/-- Pure massive (quadratic) equation of state: `<w> = 0` when `lam = 0`. -/
theorem mixedOscillatorW_pure_massive (m A2 A4 : ℝ) :
    mixedOscillatorW m 0 A2 A4 = 0 := by
  simp [mixedOscillatorW_apply]

/-! ### 2. Cycle-Averaged Moments of the Trial Profile -/

/-- Cycle-averaged quadratic coefficient `f₂(ε) = (ε² - 4ε + 8) / 16` from eq. (712). -/
def trialAvgCoeff2 (ε : ℝ) : ℝ := (ε ^ 2 - 4 * ε + 8) / 16

/-- Definitional equality for `trialAvgCoeff2`. -/
theorem trialAvgCoeff2_def (ε : ℝ) :
    trialAvgCoeff2 ε = (ε ^ 2 - 4 * ε + 8) / 16 := (rfl)

/-- Evaluation lemma for `trialAvgCoeff2`. -/
@[simp]
theorem trialAvgCoeff2_apply (ε : ℝ) :
    trialAvgCoeff2 ε = (ε ^ 2 - 4 * ε + 8) / 16 := (rfl)

/-- Cycle-averaged quartic coefficient `f₄(ε)` from eq. (717). -/
def trialAvgCoeff4 (ε : ℝ) : ℝ :=
  (7 / 16 * ε ^ 4 - 3 * ε ^ 3 + 9 * ε ^ 2 - 16 * ε + 24) / 64

/-- Definitional equality for `trialAvgCoeff4`. -/
theorem trialAvgCoeff4_def (ε : ℝ) :
    trialAvgCoeff4 ε =
      (7 / 16 * ε ^ 4 - 3 * ε ^ 3 + 9 * ε ^ 2 - 16 * ε + 24) / 64 := (rfl)

/-- Evaluation lemma for `trialAvgCoeff4`. -/
@[simp]
theorem trialAvgCoeff4_apply (ε : ℝ) :
    trialAvgCoeff4 ε =
      (7 / 16 * ε ^ 4 - 3 * ε ^ 3 + 9 * ε ^ 2 - 16 * ε + 24) / 64 := (rfl)

private lemma integral_cos_pow_even_evals :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4) = 3 * Real.pi / 4 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 6) = 5 * Real.pi / 8 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 8) = 35 * Real.pi / 64 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 10) = 63 * Real.pi / 128 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 12) = 231 * Real.pi / 512 := by
  let I (n : ℕ) := ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ n
  have step (n : ℕ) (v : ℝ) (hv : I n = v) : I (n + 2) = ((n : ℝ) + 1) / (n + 2) * v := by
    dsimp [I] at *; rw [integral_cos_pow, hv]; simp
  have h0 : I 0 = 2 * Real.pi := by simp [I]
  have h2 : I 2 = Real.pi := (step 0 _ h0).trans (by push_cast; ring)
  have h4 : I 4 = 3 * Real.pi / 4 := (step 2 _ h2).trans (by push_cast; ring)
  have h6 : I 6 = 5 * Real.pi / 8 := (step 4 _ h4).trans (by push_cast; ring)
  have h8 : I 8 = 35 * Real.pi / 64 := (step 6 _ h6).trans (by push_cast; ring)
  have h10 : I 10 = 63 * Real.pi / 128 := (step 8 _ h8).trans (by push_cast; ring)
  have h12 : I 12 = 231 * Real.pi / 512 := (step 10 _ h10).trans (by push_cast; ring)
  exact ⟨h2, h4, h6, h8, h10, h12⟩

/-- Cycle average `⟨φ²⟩ = f₂(ε) Φ²` for `φ(θ) = Φ · quarticTrialProfile ε θ` (eq. 712). -/
theorem trialAvgSq_eq (ε amp : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (amp * quarticTrialProfile ε θ) ^ 2 =
      trialAvgCoeff2 ε * amp ^ 2 := by
  let c2 := amp ^ 2 * (1 - ε) ^ 2
  let c4 := amp ^ 2 * (2 * ε * (1 - ε))
  let c6 := amp ^ 2 * ε ^ 2
  have hint : ∀ θ : ℝ,
      (amp * quarticTrialProfile ε θ) ^ 2 =
        c2 * Real.cos θ ^ 2 + c4 * Real.cos θ ^ 4 + c6 * Real.cos θ ^ 6 := fun θ ↦ by
    rw [quarticTrialProfile_apply,
      show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 from eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)]
    dsimp [c2, c4, c6]; ring
  simp_rw [hint]
  repeat rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]
  obtain ⟨h2, h4, h6, -, -, -⟩ := integral_cos_pow_even_evals
  rw [h2, h4, h6, trialAvgCoeff2_apply]
  dsimp [c2, c4, c6]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Cycle average `⟨φ⁴⟩ = f₄(ε) Φ⁴` for `φ(θ) = Φ · quarticTrialProfile ε θ` (eq. 717). -/
theorem trialAvgFourth_eq (ε amp : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (amp * quarticTrialProfile ε θ) ^ 4 =
      trialAvgCoeff4 ε * amp ^ 4 := by
  let c4 := amp ^ 4 * (1 - ε) ^ 4
  let c6 := amp ^ 4 * (4 * ε * (1 - ε) ^ 3)
  let c8 := amp ^ 4 * (6 * ε ^ 2 * (1 - ε) ^ 2)
  let c10 := amp ^ 4 * (4 * ε ^ 3 * (1 - ε))
  let c12 := amp ^ 4 * ε ^ 4
  have hint : ∀ θ : ℝ,
      (amp * quarticTrialProfile ε θ) ^ 4 =
        c4 * Real.cos θ ^ 4 + c6 * Real.cos θ ^ 6 + c8 * Real.cos θ ^ 8 +
          c10 * Real.cos θ ^ 10 + c12 * Real.cos θ ^ 12 := fun θ ↦ by
    rw [quarticTrialProfile_apply,
      show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 from eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)]
    dsimp [c4, c6, c8, c10, c12]; ring
  simp_rw [hint]
  repeat rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]
  obtain ⟨-, h4, h6, h8, h10, h12⟩ := integral_cos_pow_even_evals
  rw [h4, h6, h8, h10, h12, trialAvgCoeff4_apply]
  dsimp [c4, c6, c8, c10, c12]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Footnote 4 ratio enclosure: for `0 ≤ ε ≤ 19 / 100` (spanning quadratic `ε = 0`, leading
quartic `ε = 1 / 9`, and optimal quartic `ε_* ≈ 0.1704`), `0 < f₂(ε)`, `0 < f₄(ε)`, and
`0.73 < f₄(ε) / f₂(ε) ≤ 0.75`. -/
theorem trialAvgCoeff_ratio_bounds {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (19 / 100)) :
    0 < trialAvgCoeff2 ε ∧ 0 < trialAvgCoeff4 ε ∧
      73 / 100 < trialAvgCoeff4 ε / trialAvgCoeff2 ε ∧
        trialAvgCoeff4 ε / trialAvgCoeff2 ε ≤ 3 / 4 := by
  have h0 : 0 ≤ ε := hε.1
  have h1 : ε ≤ 19 / 100 := hε.2
  have hf2 : 0 < trialAvgCoeff2 ε := by
    rw [trialAvgCoeff2_apply]; nlinarith
  have hf4 : 0 < trialAvgCoeff4 ε := by
    rw [trialAvgCoeff4_apply]
    have hε2 : ε ^ 2 ≤ (19 / 100) ^ 2 := by nlinarith
    have hε3 : 0 ≤ ε ^ 3 := by positivity
    have hε4 : 0 ≤ ε ^ 4 := by positivity
    nlinarith
  have hlo : 73 / 100 < trialAvgCoeff4 ε / trialAvgCoeff2 ε := by
    rw [lt_div_iff₀ hf2, trialAvgCoeff2_apply, trialAvgCoeff4_apply]
    set d : ℝ := 19 / 100 - ε
    have hd : 0 ≤ d := sub_nonneg.mpr h1
    have hpoly : (7 / 16 * ε ^ 4 - 3 * ε ^ 3 + 9 * ε ^ 2 - 16 * ε + 24) / 64 -
        73 / 100 * ((ε ^ 2 - 4 * ε + 8) / 16) =
        (175 * ε ^ 4 + 1200 * ε ^ 2 * d + 2204 * d ^ 2 +
          22262 / 25 * d + 18111 / 2500) / 25600 := by
      dsimp [d]; ring
    have hpos : 0 < (175 * ε ^ 4 + 1200 * ε ^ 2 * d + 2204 * d ^ 2 +
        22262 / 25 * d + 18111 / 2500) / 25600 := by positivity
    linarith
  have hhi : trialAvgCoeff4 ε / trialAvgCoeff2 ε ≤ 3 / 4 := by
    rw [div_le_iff₀ hf2, trialAvgCoeff2_apply, trialAvgCoeff4_apply]
    have hpoly : 3 / 4 * ((ε ^ 2 - 4 * ε + 8) / 16) -
        (7 / 16 * ε ^ 4 - 3 * ε ^ 3 + 9 * ε ^ 2 - 16 * ε + 24) / 64 =
        ε * (4 * (4 - 3 * ε) ^ 2 + ε ^ 2 * (12 - 7 * ε)) / 1024 := by ring
    have h12 : 0 ≤ 12 - 7 * ε := by linarith
    have hnonneg : 0 ≤ ε * (4 * (4 - 3 * ε) ^ 2 + ε ^ 2 * (12 - 7 * ε)) / 1024 := by
      positivity
    linarith
  exact ⟨hf2, hf4, hlo, hhi⟩

/-- Evaluation of the footnote 4 moment-ratio bounds at the action-minimizing parameter
`quarticOptimalEps`. -/
theorem trialAvgCoeff_ratio_bounds_quarticOptimalEps :
    0 < trialAvgCoeff2 quarticOptimalEps ∧ 0 < trialAvgCoeff4 quarticOptimalEps ∧
      73 / 100 < trialAvgCoeff4 quarticOptimalEps / trialAvgCoeff2 quarticOptimalEps ∧
        trialAvgCoeff4 quarticOptimalEps / trialAvgCoeff2 quarticOptimalEps ≤ 3 / 4 :=
  trialAvgCoeff_ratio_bounds ⟨quarticOptimalEps_mem.1, by linarith [quarticOptimalEps_bounds.2]⟩

/-! ### 3. Averaged Continuity Scaling Law and Trajectory Turnaround -/

/-- Cycle-averaged inflaton energy density `ρ = m² f₂ Φ² + (3 / 4) λ f₄ Φ⁴`. -/
def averagedEnergyDensity (m lam f2 f4 ampSq : ℝ) : ℝ :=
  m ^ 2 * f2 * ampSq + 3 / 4 * lam * f4 * ampSq ^ 2

/-- Definitional equality for `averagedEnergyDensity`. -/
theorem averagedEnergyDensity_def (m lam f2 f4 ampSq : ℝ) :
    averagedEnergyDensity m lam f2 f4 ampSq =
      m ^ 2 * f2 * ampSq + 3 / 4 * lam * f4 * ampSq ^ 2 := (rfl)

/-- Evaluation lemma for `averagedEnergyDensity`. -/
@[simp]
theorem averagedEnergyDensity_apply (m lam f2 f4 ampSq : ℝ) :
    averagedEnergyDensity m lam f2 f4 ampSq =
      m ^ 2 * f2 * ampSq + 3 / 4 * lam * f4 * ampSq ^ 2 := (rfl)

/-- Cycle-averaged inflaton pressure `p = (1 / 4) λ f₄ Φ⁴`. -/
def averagedPressure (lam f4 ampSq : ℝ) : ℝ := lam * f4 * ampSq ^ 2 / 4

/-- Definitional equality for `averagedPressure`. -/
theorem averagedPressure_def (lam f4 ampSq : ℝ) :
    averagedPressure lam f4 ampSq = lam * f4 * ampSq ^ 2 / 4 := (rfl)

/-- Evaluation lemma for `averagedPressure`. -/
@[simp]
theorem averagedPressure_apply (lam f4 ampSq : ℝ) :
    averagedPressure lam f4 ampSq = lam * f4 * ampSq ^ 2 / 4 := (rfl)

/-- Exact implicit solution of the averaged continuity equation `a ρ' + 3(ρ + p) = 0`:
for `y(a) = (Φ(a) / Φ₀)²` with `y(1) = 1` and `u₀ = λ Φ₀² f₄ / (m² f₂)`,
`y(a) √(1 + u₀ y(a)) = √(1 + u₀) a⁻³` for all `a ≥ 1`. -/
theorem continuity_ode_exact_implicit {m lam f2 f4 amp0 : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hf2 : 0 < f2) (hf4 : 0 < f4) (hamp0 : 0 < amp0)
    {y y' : ℝ → ℝ} (hy1 : y 1 = 1)
    (hy_pos : ∀ a ∈ Set.Ici (1 : ℝ), 0 < y a)
    (hy_deriv : ∀ a ∈ Set.Ici (1 : ℝ), HasDerivAt y (y' a) a)
    (hode : ∀ a ∈ Set.Ici (1 : ℝ),
      a * (m ^ 2 * f2 * amp0 ^ 2 * y' a + 3 / 2 * lam * f4 * amp0 ^ 4 * y a * y' a) =
        -3 * (averagedEnergyDensity m lam f2 f4 (amp0 ^ 2 * y a) +
          averagedPressure lam f4 (amp0 ^ 2 * y a)))
    {a : ℝ} (ha : 1 ≤ a) :
    let u0 := lam * amp0 ^ 2 * f4 / (m ^ 2 * f2)
    y a * √(1 + u0 * y a) = √(1 + u0) * a ^ (-3 : ℝ) := by
  intro u0
  have hu0_pos : 0 < u0 := by positivity
  let G : ℝ → ℝ := fun s ↦ y s * √(1 + u0 * y s) * s ^ 3
  have hG_deriv : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt G 0 s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hy_s := hy_pos s hs
    have hrad_pos : 0 < 1 + u0 * y s := by positivity
    have hsqrt : HasDerivAt (fun t ↦ √(1 + u0 * y t))
        (u0 * y' s / (2 * √(1 + u0 * y s))) s := by
      have hlin := ((hy_deriv s hs).const_mul u0).const_add 1
      exact (hlin.sqrt hrad_pos.ne').congr_deriv (by ring)
    have hprod := (hy_deriv s hs).mul hsqrt
    have hpow := (hasDerivAt_id s).pow 3
    have hG := hprod.mul hpow
    refine hG.congr_deriv ?_
    have hode_s := hode s hs
    simp only [averagedEnergyDensity_apply, averagedPressure_apply] at hode_s
    have hmf : m ^ 2 * f2 ≠ 0 := (mul_pos (pow_pos hm 2) hf2).ne'
    have hamp2 : amp0 ^ 2 ≠ 0 := (pow_pos hamp0 2).ne'
    have hu0_mul : u0 * (m ^ 2 * f2) = lam * amp0 ^ 2 * f4 := by
      dsimp [u0]; exact div_mul_cancel₀ _ hmf
    have hode_u0 : s * y' s * (1 + 3 / 2 * u0 * y s) =
        -3 * y s * (1 + u0 * y s) := by
      have hcalc : m ^ 2 * f2 * amp0 ^ 2 * (s * y' s * (1 + 3 / 2 * u0 * y s)) =
          m ^ 2 * f2 * amp0 ^ 2 * (-3 * y s * (1 + u0 * y s)) := by
        calc
          m ^ 2 * f2 * amp0 ^ 2 * (s * y' s * (1 + 3 / 2 * u0 * y s))
            = s * (m ^ 2 * f2 * amp0 ^ 2 * y' s +
                3 / 2 * (u0 * (m ^ 2 * f2)) * amp0 ^ 2 * y s * y' s) := by ring
          _ = s * (m ^ 2 * f2 * amp0 ^ 2 * y' s +
                3 / 2 * lam * f4 * amp0 ^ 4 * y s * y' s) := by rw [hu0_mul]; ring
          _ = -3 * (m ^ 2 * f2 * (amp0 ^ 2 * y s) +
                3 / 4 * lam * f4 * (amp0 ^ 2 * y s) ^ 2 +
                lam * f4 * (amp0 ^ 2 * y s) ^ 2 / 4) := hode_s
          _ = m ^ 2 * f2 * amp0 ^ 2 * (-3 * y s * (1 + u0 * y s)) := by
              rw [show m ^ 2 * f2 * amp0 ^ 2 * (-3 * y s * (1 + u0 * y s)) =
                  -3 * y s * (m ^ 2 * f2 * amp0 ^ 2 +
                    (u0 * (m ^ 2 * f2)) * amp0 ^ 2 * y s) by ring, hu0_mul]; ring
      exact mul_left_cancel₀ (mul_ne_zero hmf hamp2) hcalc
    have hsq : √(1 + u0 * y s) ^ 2 = 1 + u0 * y s := Real.sq_sqrt hrad_pos.le
    have hrt_ne : √(1 + u0 * y s) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    simp only [Nat.add_one_sub_one, mul_one]
    field_simp [hrt_ne]
    linear_combination (2 * s ^ 2 * y' s * s) * hsq + (6 * s ^ 2 * y s) * hsq +
      (2 * s ^ 2) * hode_u0
  have hG_cont : ContinuousOn G (Set.Ici 1) := fun s hs ↦
    (hG_deriv s hs).continuousAt.continuousWithinAt
  have hG_const : G a = G 1 := by
    rcases eq_or_lt_of_le ha with rfl | h1a
    · rfl
    · have hcont_Icc : ContinuousOn G (Set.Icc 1 a) :=
        hG_cont.mono Set.Icc_subset_Ici_self
      have hderiv_Ioo : ∀ s ∈ Set.Ioo 1 a, HasDerivAt G 0 s := fun s hs ↦
        hG_deriv s hs.1.le
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope G (fun _ ↦ 0) h1a hcont_Icc hderiv_Ioo
      have hdiv0 : (G a - G 1) / (a - 1) = 0 := hslope.symm
      rw [div_eq_zero_iff] at hdiv0
      rcases hdiv0 with hsub | hden
      · exact sub_eq_zero.mp hsub
      · exfalso; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have ha3 : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha_pos.le,
      Real.rpow_natCast]
  dsimp [G] at hG_const
  rw [hy1, mul_one, one_pow, mul_one, one_mul] at hG_const
  rw [ha3, ← hG_const]
  field_simp [(pow_pos ha_pos 3).ne']

private noncomputable def continuityScaleF (u0 y : ℝ) : ℝ := y * √(1 + u0 * y)

private lemma continuityScaleF_hasDerivAt {u0 y : ℝ} (hu0 : 0 ≤ u0) (hy : 0 ≤ y) :
    HasDerivAt (continuityScaleF u0) (√(1 + u0 * y) + u0 * y / (2 * √(1 + u0 * y))) y := by
  have hrad : 0 < 1 + u0 * y := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
  have h2 : HasDerivAt (fun t ↦ √(1 + u0 * t)) (u0 / (2 * √(1 + u0 * y))) y := by
    have hlin := ((hasDerivAt_id y).const_mul u0).const_add 1
    exact (hlin.sqrt hrad.ne').congr_deriv (by simp)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma continuityScaleF_strictMonoOn {u0 : ℝ} (hu0 : 0 ≤ u0) :
    StrictMonoOn (continuityScaleF u0) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun y hy ↦ (continuityScaleF_hasDerivAt hu0 hy).continuousAt.continuousWithinAt)
    fun y hy ↦ ?_
  rw [interior_Ici] at hy
  have hy_pos : 0 < y := hy
  rw [(continuityScaleF_hasDerivAt hu0 hy_pos.le).deriv]
  have hrad : 0 < 1 + u0 * y := by positivity
  positivity

/-- Unique positive branch `y(a)` of the implicit continuity scaling equation
`y √(1 + u₀ y) = √(1 + u₀) a⁻³`, together with strict anti-monotonicity, quadratic-regime
`a⁻³` decay bound (`amp ≲ a^(-3/2)`), and quartic-regime `a⁻²` bounds (`amp ~ a^(-1)`). -/
theorem existsUnique_continuityScaling {u0 : ℝ} (hu0 : 0 < u0) :
    (∀ a : ℝ, 1 ≤ a →
      ∃! y : ℝ, 0 < y ∧ y * √(1 + u0 * y) = √(1 + u0) * a ^ (-3 : ℝ)) ∧
    (∀ y : ℝ → ℝ,
      (∀ a : ℝ, 1 ≤ a → 0 < y a ∧ y a * √(1 + u0 * y a) = √(1 + u0) * a ^ (-3 : ℝ)) →
      StrictAntiOn y (Set.Ici 1) ∧
      (∀ a : ℝ, 1 ≤ a → y a ≤ √(1 + u0) * a ^ (-3 : ℝ)) ∧
      (∀ a : ℝ, 1 ≤ a → y a ^ 3 ≤ ((1 + u0) / u0) * a ^ (-6 : ℝ)) ∧
      (∀ a : ℝ, 1 ≤ a → 1 ≤ u0 * y a →
        ((1 + u0) / (2 * u0)) * a ^ (-6 : ℝ) ≤ y a ^ 3)) := by
  have hF_mono := continuityScaleF_strictMonoOn hu0.le
  have hF_cont : ContinuousOn (continuityScaleF u0) (Set.Ici 0) :=
    fun y hy ↦ (continuityScaleF_hasDerivAt hu0.le hy).continuousAt.continuousWithinAt
  have hF_top : Tendsto (continuityScaleF u0) atTop atTop := by
    have hge : ∀ y ∈ Set.Ici (0 : ℝ), y ≤ continuityScaleF u0 y := fun y hy ↦ by
      have hy0 : 0 ≤ y := hy
      have h1 : √1 ≤ √(1 + u0 * y) := Real.sqrt_le_sqrt (by nlinarith)
      rw [Real.sqrt_one] at h1
      dsimp [continuityScaleF]
      nlinarith
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono hge) tendsto_id
  have hex : ∀ a : ℝ, 1 ≤ a →
      ∃! y : ℝ, 0 < y ∧ y * √(1 + u0 * y) = √(1 + u0) * a ^ (-3 : ℝ) := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hrhs_pos : 0 < √(1 + u0) * a ^ (-3 : ℝ) := by positivity
    have hmem : √(1 + u0) * a ^ (-3 : ℝ) ∈ Set.Ici (continuityScaleF u0 0) := by
      simp only [continuityScaleF, zero_mul, Set.mem_Ici]
      exact hrhs_pos.le
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Ici hF_cont hF_top hmem
    have hy_pos : 0 < y := by
      rcases eq_or_lt_of_le hy_mem with rfl | hlt
      · exfalso
        simp only [continuityScaleF, zero_mul] at hy_eq
        linarith
      · exact hlt
    refine ⟨y, ⟨hy_pos, hy_eq⟩, fun z ⟨hz_pos, hz_eq⟩ ↦ ?_⟩
    exact hF_mono.injOn hz_pos.le hy_mem (hz_eq.trans hy_eq.symm)
  refine ⟨hex, fun y hy ↦ ?_⟩
  have hanti : StrictAntiOn y (Set.Ici 1) := by
    intro a ha b hb hab
    have hya := hy a ha
    have hyb := hy b hb
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
    have hrhs_lt : √(1 + u0) * b ^ (-3 : ℝ) < √(1 + u0) * a ^ (-3 : ℝ) := by
      refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr (by positivity))
      rw [Real.rpow_neg hb_pos.le, Real.rpow_neg ha_pos.le]
      rw [inv_lt_inv₀ (Real.rpow_pos_of_pos hb_pos 3) (Real.rpow_pos_of_pos ha_pos 3)]
      exact Real.rpow_lt_rpow ha_pos.le hab (by norm_num)
    have hF_lt : continuityScaleF u0 (y b) < continuityScaleF u0 (y a) := by
      dsimp [continuityScaleF]; rw [hya.2, hyb.2]; exact hrhs_lt
    exact (hF_mono.lt_iff_lt hyb.1.le hya.1.le).mp hF_lt
  have hsq_id : ∀ a : ℝ, 1 ≤ a → y a ^ 2 * (1 + u0 * y a) = (1 + u0) * a ^ (-6 : ℝ) := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hya := hy a ha
    have hya_pos := hya.1
    have hsq := congr_arg (· ^ 2) hya.2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + u0 * y a),
      mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + u0)] at hsq
    have hrpow : (a ^ (-3 : ℝ)) ^ 2 = a ^ (-6 : ℝ) := by
      rw [← Real.rpow_natCast (a ^ (-3 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]
      norm_num
    rw [hrpow] at hsq
    exact hsq
  refine ⟨hanti, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha hdom ↦ ?_⟩
  · have hya := hy a ha
    have hya_pos := hya.1
    have hsqrt_ge : √1 ≤ √(1 + u0 * y a) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_one] at hsqrt_ge
    nlinarith [hya.2]
  · have hya_pos := (hy a ha).1
    have hsq := hsq_id a ha
    have hcub : u0 * y a ^ 3 ≤ (1 + u0) * a ^ (-6 : ℝ) := by
      nlinarith [sq_nonneg (y a)]
    rw [div_mul_eq_mul_div, le_div_iff₀' hu0]
    exact hcub
  · have hya_pos := (hy a ha).1
    have hsq := hsq_id a ha
    have hcub : (1 + u0) * a ^ (-6 : ℝ) ≤ 2 * u0 * y a ^ 3 := by
      nlinarith [sq_nonneg (y a)]
    rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity : 0 < 2 * u0)]
    exact hcub

/-- Hill forcing parameter `q = 4 σ Φ / ω²` with mixed Padé frequency (eq. 691). -/
def mixedHillQ (m lam sigma amp : ℝ) : ℝ :=
  4 * sigma * amp * (m ^ 2 + 9 / 8 * lam * amp ^ 2) ^ 2 / (m ^ 2 + lam * amp ^ 2) ^ 3

/-- Definitional equality for `mixedHillQ`. -/
theorem mixedHillQ_def (m lam sigma amp : ℝ) :
    mixedHillQ m lam sigma amp =
      4 * sigma * amp * (m ^ 2 + 9 / 8 * lam * amp ^ 2) ^ 2 /
        (m ^ 2 + lam * amp ^ 2) ^ 3 := (rfl)

/-- Evaluation lemma for `mixedHillQ`. -/
@[simp]
theorem mixedHillQ_apply (m lam sigma amp : ℝ) :
    mixedHillQ m lam sigma amp =
      4 * sigma * amp * (m ^ 2 + 9 / 8 * lam * amp ^ 2) ^ 2 /
        (m ^ 2 + lam * amp ^ 2) ^ 3 := (rfl)

/-- Hill natural-frequency parameter `A = 4(k²/a² + m_χ²)/ω²` with mixed Padé frequency
(eq. 696). -/
def mixedHillA (m lam k mChi a amp : ℝ) : ℝ :=
  4 * (k ^ 2 / a ^ 2 + mChi ^ 2) * (m ^ 2 + 9 / 8 * lam * amp ^ 2) ^ 2 /
    (m ^ 2 + lam * amp ^ 2) ^ 3

/-- Definitional equality for `mixedHillA`. -/
theorem mixedHillA_def (m lam k mChi a amp : ℝ) :
    mixedHillA m lam k mChi a amp =
      4 * (k ^ 2 / a ^ 2 + mChi ^ 2) * (m ^ 2 + 9 / 8 * lam * amp ^ 2) ^ 2 /
        (m ^ 2 + lam * amp ^ 2) ^ 3 := (rfl)

/-- Evaluation lemma for `mixedHillA`. -/
@[simp]
theorem mixedHillA_apply (m lam k mChi a amp : ℝ) :
    mixedHillA m lam k mChi a amp =
      4 * (k ^ 2 / a ^ 2 + mChi ^ 2) * (m ^ 2 + 9 / 8 * lam * amp ^ 2) ^ 2 /
        (m ^ 2 + lam * amp ^ 2) ^ 3 := (rfl)

/-- Relation `mixedHillQ = 4 σ amp / mixedLeadingOrderFreq²` (eq. 691). -/
theorem mixedHillQ_eq_div_mixedLeadingOrderFreq_sq {m lam sigma amp : ℝ}
    (hpos : 0 < m ^ 2 + lam * amp ^ 2) :
    mixedHillQ m lam sigma amp =
      4 * sigma * amp / mixedLeadingOrderFreq m lam amp ^ 2 := by
  rw [mixedHillQ_apply, mixedLeadingOrderFreq_def, div_pow, div_div_eq_mul_div]
  have hcube : ((m ^ 2 + lam * amp ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = (m ^ 2 + lam * amp ^ 2) ^ 3 := by
    rw [← Real.rpow_natCast ((m ^ 2 + lam * amp ^ 2) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul hpos.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [hcube]

/-- Relation `mixedHillA = 4 (k² / a² + m_χ²) / mixedLeadingOrderFreq²` (eq. 696). -/
theorem mixedHillA_eq_div_mixedLeadingOrderFreq_sq {m lam k mChi a amp : ℝ}
    (hpos : 0 < m ^ 2 + lam * amp ^ 2) :
    mixedHillA m lam k mChi a amp =
      4 * (k ^ 2 / a ^ 2 + mChi ^ 2) / mixedLeadingOrderFreq m lam amp ^ 2 := by
  rw [mixedHillA_apply, mixedLeadingOrderFreq_def, div_pow, div_div_eq_mul_div]
  have hcube : ((m ^ 2 + lam * amp ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = (m ^ 2 + lam * amp ^ 2) ^ 3 := by
    rw [← Real.rpow_natCast ((m ^ 2 + lam * amp ^ 2) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul hpos.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [hcube]

/-- Pure quartic specialization `mixedHillQ 0 lam sigma amp = 4 σ (9 / 8)² / (λ amp)`. -/
theorem mixedHillQ_pure_quartic {lam sigma amp : ℝ} (hlam : 0 < lam) (hamp : 0 < amp) :
    mixedHillQ 0 lam sigma amp = 4 * sigma * (9 / 8) ^ 2 / (lam * amp) := by
  rw [mixedHillQ_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  field_simp [hlam.ne', hamp.ne']

/-- Late-time asymptotic limits of `(A, q)` as `y(a) → 0` (`amp(a) = amp₀ √(y(a))`):
`q(a) → 0` and `A(a) → 4 m_χ² / m²` (line 752). -/
theorem mixedHillQ_tendsto_zero {m lam sigma k mChi amp0 : ℝ} (hm : m ≠ 0)
    {y : ℝ → ℝ} (hy0 : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun a ↦ mixedHillQ m lam sigma (amp0 * √(y a))) atTop (𝓝 0) ∧
    Tendsto (fun a ↦ mixedHillA m lam k mChi a (amp0 * √(y a))) atTop
      (𝓝 (4 * mChi ^ 2 / m ^ 2)) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hm6 : (m ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hm2
  have hsqrt : Tendsto (fun a ↦ √(y a)) atTop (𝓝 0) := by
    have hcomp : Tendsto ((fun x : ℝ ↦ √x) ∘ y) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hy0
    simpa [Function.comp_def, Real.sqrt_zero] using hcomp
  have hamp : Tendsto (fun a ↦ amp0 * √(y a)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hsqrt
  have hamp2 : Tendsto (fun a ↦ (amp0 * √(y a)) ^ 2) atTop (𝓝 0) := by
    simpa using hamp.pow 2
  have hpoly_num : Tendsto (fun a ↦ (m ^ 2 + 9 / 8 * lam * (amp0 * √(y a)) ^ 2) ^ 2) atTop
      (𝓝 ((m ^ 2) ^ 2)) := by
    have h0 : (m ^ 2 + 9 / 8 * lam * (0 : ℝ)) ^ 2 = (m ^ 2) ^ 2 := by ring
    rw [← h0]
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hamp2)).pow 2
  have hden : Tendsto (fun a ↦ (m ^ 2 + lam * (amp0 * √(y a)) ^ 2) ^ 3) atTop
      (𝓝 ((m ^ 2) ^ 3)) := by
    have h0 : (m ^ 2 + lam * (0 : ℝ)) ^ 3 = (m ^ 2) ^ 3 := by ring
    rw [← h0]
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hamp2)).pow 3
  refine ⟨?_, ?_⟩
  · simp_rw [mixedHillQ_apply]
    have hnum_q : Tendsto (fun a ↦ 4 * sigma * (amp0 * √(y a)) *
        (m ^ 2 + 9 / 8 * lam * (amp0 * √(y a)) ^ 2) ^ 2) atTop (𝓝 0) := by
      have h0 : 4 * sigma * (0 : ℝ) * (m ^ 2) ^ 2 = 0 := by ring
      rw [← h0]
      exact (tendsto_const_nhds.mul hamp).mul hpoly_num
    have hdiv := hnum_q.div hden hm6
    rw [zero_div] at hdiv
    exact hdiv
  · simp_rw [mixedHillA_apply]
    have ha2 : Tendsto (fun a : ℝ ↦ k ^ 2 / a ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hnum_a : Tendsto (fun a ↦ 4 * (k ^ 2 / a ^ 2 + mChi ^ 2) *
        (m ^ 2 + 9 / 8 * lam * (amp0 * √(y a)) ^ 2) ^ 2) atTop
        (𝓝 (4 * mChi ^ 2 * (m ^ 2) ^ 2)) := by
      have h0 : 4 * ((0 : ℝ) + mChi ^ 2) * (m ^ 2) ^ 2 = 4 * mChi ^ 2 * (m ^ 2) ^ 2 := by ring
      rw [← h0]
      exact (tendsto_const_nhds.mul (ha2.add tendsto_const_nhds)).mul hpoly_num
    have hlim : 4 * mChi ^ 2 * (m ^ 2) ^ 2 / (m ^ 2) ^ 3 = 4 * mChi ^ 2 / m ^ 2 := by
      field_simp [hm2]
    rw [← hlim]
    exact hnum_a.div hden hm6

private lemma hasDerivAt_mixedHillQ (m lam sigma amp : ℝ) (hden : m ^ 2 + lam * amp ^ 2 ≠ 0) :
    HasDerivAt (mixedHillQ m lam sigma)
      (4 * sigma * (m ^ 2 + 9 / 8 * lam * amp ^ 2) *
        (m ^ 4 + 5 / 8 * m ^ 2 * (lam * amp ^ 2) - 9 / 8 * (lam * amp ^ 2) ^ 2) /
        (m ^ 2 + lam * amp ^ 2) ^ 4) amp := by
  have hid := hasDerivAt_id amp
  have hamp2 := hid.pow 2
  have hu := (hamp2.const_mul lam)
  have h98 := ((hu.const_mul (9 / 8)).const_add (m ^ 2)).pow 2
  have hnum := (hid.const_mul (4 * sigma)).mul h98
  have hden_d := (hu.const_add (m ^ 2)).pow 3
  have hquot := hnum.div hden_d (pow_ne_zero 3 hden)
  have hfun : mixedHillQ m lam sigma =
      ((fun y ↦ 4 * sigma * id y) * (fun x ↦ m ^ 2 + 9 / 8 * (lam * (id ^ 2) x)) ^ 2 /
        (fun x ↦ m ^ 2 + lam * (id ^ 2) x) ^ 3) := by
    ext x
    simp only [mixedHillQ_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    ring
  rw [hfun]
  refine hquot.congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  simp only [Nat.add_one_sub_one, mul_one]
  have hpow6 : ((m ^ 2 + lam * amp ^ 2) ^ 3) ^ 2 =
      (m ^ 2 + lam * amp ^ 2) ^ 2 * (m ^ 2 + lam * amp ^ 2) ^ 4 := by ring
  rw [hpow6]
  field_simp [hden]
  ring

/-- Trajectory turnaround in the `(A, q)` plane (Sec. 5, lines 752 & 835): for `amp > √(2 m² / λ)`,
`mixedHillQ m lam sigma` is strictly antitone in `amp` (so `q` grows as `amp` redshifts). -/
theorem mixedHillQ_strictAnti_large_amp {m lam sigma : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hsigma : 0 < sigma) :
    StrictAntiOn (mixedHillQ m lam sigma) (Set.Ioi √(2 * m ^ 2 / lam)) := by
  have hcont : ContinuousOn (mixedHillQ m lam sigma) (Set.Ioi √(2 * m ^ 2 / lam)) := by
    intro amp hamp
    have hamp_pos : 0 < amp := lt_of_le_of_lt (Real.sqrt_nonneg _) hamp
    have hden : m ^ 2 + lam * amp ^ 2 ≠ 0 := by positivity
    exact (hasDerivAt_mixedHillQ m lam sigma amp hden).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) hcont fun amp hamp ↦ ?_
  rw [interior_Ioi] at hamp
  have hamp_pos : 0 < amp := lt_of_le_of_lt (Real.sqrt_nonneg _) hamp
  have hden_pos : 0 < m ^ 2 + lam * amp ^ 2 := by positivity
  rw [(hasDerivAt_mixedHillQ m lam sigma amp hden_pos.ne').deriv]
  set u : ℝ := lam * amp ^ 2
  have hu_gt : 2 * m ^ 2 < u := by
    have hsq : √(2 * m ^ 2 / lam) ^ 2 < amp ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hamp_pos]; exact hamp)
    rw [Real.sq_sqrt (by positivity)] at hsq
    rw [div_lt_iff₀ hlam] at hsq
    dsimp [u]; linarith
  have hquad_neg : m ^ 4 + 5 / 8 * m ^ 2 * u - 9 / 8 * u ^ 2 < 0 := by
    have hfac : m ^ 4 + 5 / 8 * m ^ 2 * u - 9 / 8 * u ^ 2 =
        -((u - 2 * m ^ 2) * (9 / 8 * u + 13 / 8 * m ^ 2) + 9 / 4 * m ^ 4) := by ring
    rw [hfac]
    have h1 : 0 < u - 2 * m ^ 2 := sub_pos.mpr hu_gt
    have h2 : 0 < 9 / 8 * u + 13 / 8 * m ^ 2 := by positivity
    have h3 : 0 < 9 / 4 * m ^ 4 := by positivity
    linarith [mul_pos h1 h2]
  have hfac1 : 0 < 4 * sigma * (m ^ 2 + 9 / 8 * u) := by positivity
  have hnum_neg : 4 * sigma * (m ^ 2 + 9 / 8 * u) *
      (m ^ 4 + 5 / 8 * m ^ 2 * u - 9 / 8 * u ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hfac1 hquad_neg
  dsimp [u] at hnum_neg ⊢
  rw [← mul_assoc] at hnum_neg
  exact div_neg_of_neg_of_pos hnum_neg (pow_pos hden_pos 4)

/-- Small-amplitude quadratic branch (`0 ≤ amp < √(m² / λ)`): `mixedHillQ m lam sigma` is
strictly monotone in `amp` (so `q` decreases as `amp` redshifts at late times). -/
theorem mixedHillQ_strictMono_small_amp {m lam sigma : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hsigma : 0 < sigma) :
    StrictMonoOn (mixedHillQ m lam sigma) (Set.Ico 0 √(m ^ 2 / lam)) := by
  have hcont : ContinuousOn (mixedHillQ m lam sigma) (Set.Ico 0 √(m ^ 2 / lam)) := by
    intro amp _
    have hden : m ^ 2 + lam * amp ^ 2 ≠ 0 := by positivity
    exact (hasDerivAt_mixedHillQ m lam sigma amp hden).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 _) hcont fun amp hamp ↦ ?_
  rw [interior_Ico] at hamp
  have hamp_pos : 0 < amp := hamp.1
  have hden_pos : 0 < m ^ 2 + lam * amp ^ 2 := by positivity
  rw [(hasDerivAt_mixedHillQ m lam sigma amp hden_pos.ne').deriv]
  set u : ℝ := lam * amp ^ 2
  have hu_lt : u < m ^ 2 := by
    have hsq : amp ^ 2 < √(m ^ 2 / lam) ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_pos hamp_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hamp.2)
    rw [Real.sq_sqrt (by positivity)] at hsq
    rw [lt_div_iff₀ hlam] at hsq
    dsimp [u]; linarith
  have hquad_pos : 0 < m ^ 4 + 5 / 8 * m ^ 2 * u - 9 / 8 * u ^ 2 := by
    have hfac : m ^ 4 + 5 / 8 * m ^ 2 * u - 9 / 8 * u ^ 2 =
        (m ^ 2 - u) * (m ^ 2 + 9 / 8 * u) + 1 / 2 * m ^ 2 * u := by ring
    rw [hfac]
    have h1 : 0 < m ^ 2 - u := sub_pos.mpr hu_lt
    have h2 : 0 < m ^ 2 + 9 / 8 * u := by positivity
    have h3 : 0 ≤ 1 / 2 * m ^ 2 * u := by positivity
    linarith [mul_pos h1 h2]
  have hfac1 : 0 < 4 * sigma * (m ^ 2 + 9 / 8 * u) := by positivity
  have hnum_pos : 0 < 4 * sigma * (m ^ 2 + 9 / 8 * u) *
      (m ^ 4 + 5 / 8 * m ^ 2 * u - 9 / 8 * u ^ 2) :=
    mul_pos hfac1 hquad_pos
  dsimp [u] at hnum_pos ⊢
  rw [← mul_assoc] at hnum_pos
  exact div_pos hnum_pos (pow_pos hden_pos 4)

/-! ### 4. Growth-to-Expansion Ratio Scaling (Appendix B) -/

/-- Hubble expansion parameter `H = √(8 π λ / 3) Φ² / M_pl` during quartic reheating (eq. 399). -/
def quarticHubble (lam amp mpl : ℝ) : ℝ := √(8 * Real.pi * lam / 3) * amp ^ 2 / mpl

/-- Definitional equality for `quarticHubble`. -/
theorem quarticHubble_def (lam amp mpl : ℝ) :
    quarticHubble lam amp mpl = √(8 * Real.pi * lam / 3) * amp ^ 2 / mpl := (rfl)

/-- Evaluation lemma for `quarticHubble`. -/
@[simp]
theorem quarticHubble_apply (lam amp mpl : ℝ) :
    quarticHubble lam amp mpl = √(8 * Real.pi * lam / 3) * amp ^ 2 / mpl := (rfl)

/-- Frequency-to-Hubble ratio `ω / H = (ω̃ √3 / √(8 π)) (M_pl / Φ)` (eqs. 399–412). -/
theorem quarticFreqDivHubble_eq {ωtilde lam amp mpl : ℝ}
    (hlam : 0 < lam) (hamp : 0 < amp) (hmpl : 0 < mpl) :
    (ωtilde * √lam * amp) / quarticHubble lam amp mpl =
      ωtilde * √3 / √(8 * Real.pi) * (mpl / amp) := by
  rw [quarticHubble_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_split : √(8 * Real.pi * lam / 3) = √(8 * Real.pi) * √lam / √3 := by
    rw [show 8 * Real.pi * lam / 3 = (8 * Real.pi * lam) / 3 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  rw [hsqrt_split]
  have h1 : √(8 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have h3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h1, h2, h3, hamp.ne', hmpl.ne']

/-- Physical and dimensionless growth-rate-to-Hubble scaling laws during radiation-like
quartic expansion (`amp = amp₀ / a`, `q = 4 a σ amp₀ / ω₀²`):
- physical rate `γ_phys / H = (ω₀ / a) (c √q) / H ∝ a^(3/2)`
- dimensionless Hill rate `γ_Hill / H = (c √q) / H ∝ a^(5/2)` (Appendix B, line 979). -/
theorem quarticPhysicalGrowthDivHubble {lam amp0 mpl sigma ω0 c a : ℝ}
    (hlam : 0 < lam) (hamp0 : 0 < amp0) (hmpl : 0 < mpl)
    (hsigma : 0 < sigma) (hω0 : 0 < ω0) (ha : 0 < a) :
    let amp := amp0 / a
    let q := 4 * a * sigma * amp0 / ω0 ^ 2
    ((ω0 / a * (c * √q)) / quarticHubble lam amp mpl =
        (c * ω0 * √(4 * sigma * amp0 / ω0 ^ 2) / quarticHubble lam amp0 mpl) *
          a ^ (3 / 2 : ℝ)) ∧
    ((c * √q) / quarticHubble lam amp mpl =
        (c * √(4 * sigma * amp0 / ω0 ^ 2) / quarticHubble lam amp0 mpl) *
          a ^ (5 / 2 : ℝ)) := by
  intro amp q
  have hH0 : quarticHubble lam amp0 mpl ≠ 0 := by
    rw [quarticHubble_apply]
    have hpi := Real.pi_pos
    positivity
  have hH : quarticHubble lam amp mpl = quarticHubble lam amp0 mpl / a ^ 2 := by
    dsimp [amp]
    rw [quarticHubble_apply, quarticHubble_apply, div_pow]
    field_simp [hmpl.ne', ha.ne']
  have hq : √q = √a * √(4 * sigma * amp0 / ω0 ^ 2) := by
    dsimp [q]
    rw [show 4 * a * sigma * amp0 / ω0 ^ 2 = a * (4 * sigma * amp0 / ω0 ^ 2) by ring,
      Real.sqrt_mul ha.le]
  have ha32 : a * √a = a ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have ha52 : a ^ 2 * √a = a ^ (5 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add ha,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_⟩
  · rw [hH, hq, ← ha32]
    field_simp [ha.ne', hH0]
  · rw [hH, hq, ← ha52]
    field_simp [ha.ne', hH0]

end Papers.arxiv_2401_13083

end
