module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.RenewalQuantiles
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.Asymptotics.Karamata
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Pittenger's Inequality, Truncated Moments, and Harmonic Weak Law

Establishes Pittenger's inverse second-moment bound, exact truncated first and second moments at
`α = 1`, and the weak law of large numbers at `α = 1` (`\label{harmonic}`) from Section 2 and the
Appendix of Ould-Haye and Philippe (`arXiv:2409.09498`).

## Main declarations

- `Papers.«arxiv-2409.09498».pittenger_inv_sq_le`,
  `HasHeavyTail.integral_mul_indicator_le`, `HasHeavyTail.integral_sq_indicator_le`.
- `Papers.«arxiv-2409.09498».tendstoInMeasure_renewalWalk_div_alpha_one`.
- `Papers.«arxiv-2409.09498».HasHeavyTail.tendsto_nat_div_renewalQuantile_zero`,
  `HasHeavyTail.eventually_lintegral_div_renewalQuantile_indicator_le`,
  `HasHeavyTail.eventually_lintegral_rv_div_renewalQuantile_indicator_le`.

## Source correspondence

In `subsampling.tex`:
- `\label{harmonic}`: `tendstoInMeasure_renewalWalk_div_alpha_one`.
- `\label{fclt}` (Karamata truncated-moment and quantile-growth lemmas for `0 < α < 1`):
  `HasHeavyTail.tendsto_nat_div_renewalQuantile_zero`,
  `HasHeavyTail.eventually_lintegral_div_renewalQuantile_indicator_le`,
  `HasHeavyTail.eventually_lintegral_rv_div_renewalQuantile_indicator_le`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09498

/-! ### 3. Pittenger's Inverse Second-Moment Bound and Truncated Moments -/

private lemma inv_sq_le_pittenger_quadratic {s x₀ y : ℝ} (hs : 0 ≤ s) (hx₀ : 0 < x₀)
    (hy : 0 < y) :
    (s + y) ^ (-2 : ℝ) ≤
      (x₀ + y) ^ (-2 : ℝ) - 2 * (x₀ + y) ^ (-3 : ℝ) * (s - x₀) +
        ((x₀ + 3 * y) / (y ^ 2 * (x₀ + y) ^ 3)) * (s - x₀) ^ 2 := by
  let u : ℝ := s + y; let u₀ : ℝ := x₀ + y
  have hu : y ≤ u := by dsimp only [u]; linarith
  have hu_pos : 0 < u := hy.trans_le hu
  have hu₀_pos : 0 < u₀ := hy.trans (by dsimp only [u₀]; linarith)
  have hpow : ∀ z : ℝ, 0 < z → z ^ (-2 : ℝ) = (z ^ 2)⁻¹ ∧ z ^ (-3 : ℝ) = (z ^ 3)⁻¹ :=
    fun z hz ↦ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz.le, Real.rpow_natCast,
        show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz.le, Real.rpow_natCast]
      exact ⟨rfl, rfl⟩
  rw [(hpow u hu_pos).1, (hpow u₀ hu₀_pos).1, (hpow u₀ hu₀_pos).2,
    show s - x₀ = u - u₀ by dsimp only [u, u₀]; ring,
    show x₀ + 3 * y = u₀ + 2 * y by dsimp only [u₀]; ring]
  have hident : u ^ 2 * ((u₀ ^ 2)⁻¹ - 2 * (u₀ ^ 3)⁻¹ * (u - u₀) +
      ((u₀ + 2 * y) / (y ^ 2 * u₀ ^ 3)) * (u - u₀) ^ 2) - 1 =
      (u - y) * (u - u₀) ^ 2 * ((u₀ + 2 * y) * u + y * u₀) / (y ^ 2 * u₀ ^ 3) := by
    field_simp [hy.ne', hu₀_pos.ne']; ring
  have hnn : 0 ≤ (u - y) * (u - u₀) ^ 2 * ((u₀ + 2 * y) * u + y * u₀) / (y ^ 2 * u₀ ^ 3) := by
    have : 0 ≤ u - y := sub_nonneg.mpr hu; positivity
  rw [← hident, sub_nonneg] at hnn; rw [inv_eq_one_div]
  exact (div_le_iff₀' (sq_pos_of_pos hu_pos)).mpr hnn

private lemma pittenger_algebra {μ σ2 y : ℝ} (hμ : 0 < μ) (hσ : 0 ≤ σ2) (hy : 0 < y) :
    let x₀ : ℝ := (σ2 + μ ^ 2) / μ
    let A : ℝ := (x₀ + 3 * y) / (y ^ 2 * (x₀ + y) ^ 3)
    (x₀ + y) ^ (-2 : ℝ) - 2 * (x₀ + y) ^ (-3 : ℝ) * (μ - x₀) + A * (σ2 + (μ - x₀) ^ 2) =
      (σ2 / (σ2 + μ ^ 2)) * y ^ (-2 : ℝ) + (μ ^ 2 / (σ2 + μ ^ 2)) * (x₀ + y) ^ (-2 : ℝ) := by
  intro x₀ A
  have hx₀ : 0 < x₀ := div_pos (by positivity) hμ
  have hu₀ : 0 < x₀ + y := add_pos hx₀ hy
  have hσ2 : σ2 = μ * x₀ - μ ^ 2 := by
    have hmul : x₀ * μ = σ2 + μ ^ 2 := div_mul_cancel₀ _ hμ.ne'
    linarith
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu₀.le, Real.rpow_natCast,
    Real.rpow_neg hy.le, Real.rpow_natCast,
    show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu₀.le, Real.rpow_natCast]
  change ((x₀ + y) ^ 2)⁻¹ - 2 * ((x₀ + y) ^ 3)⁻¹ * (μ - x₀) +
      ((x₀ + 3 * y) / (y ^ 2 * (x₀ + y) ^ 3)) * (σ2 + (μ - x₀) ^ 2) =
    (σ2 / (σ2 + μ ^ 2)) * (y ^ 2)⁻¹ + (μ ^ 2 / (σ2 + μ ^ 2)) * ((x₀ + y) ^ 2)⁻¹
  rw [hσ2]
  have hsm : μ * x₀ - μ ^ 2 + μ ^ 2 ≠ 0 := by
    have : μ * x₀ - μ ^ 2 + μ ^ 2 = μ * x₀ := by ring
    rw [this]; exact (mul_pos hμ hx₀).ne'
  field_simp [hμ.ne', hy.ne', hu₀.ne', hsm, hx₀.ne']; ring

/-- **Pittenger's inverse second-moment inequality:** for any `L²` a.e.-nonnegative random
variable `S` with positive expectation `𝔼[S] > 0` and any `y > 0`,
`𝔼[(S + y)^{-2}] ≤ (Var[S] / (Var[S] + 𝔼[S]^2)) * y^{-2} + 𝔼[S]^{-2}`. -/
theorem pittenger_inv_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : MemLp S 2 P) (hS_nn : 0 ≤ᵐ[P] S)
    (hμ : 0 < ∫ ω, S ω ∂P) {y : ℝ} (hy : 0 < y) :
    ∫ ω, (S ω + y) ^ (-2 : ℝ) ∂P ≤
      (ProbabilityTheory.variance S P /
          (ProbabilityTheory.variance S P + (∫ ω, S ω ∂P) ^ 2)) * y ^ (-2 : ℝ) +
        (∫ ω, S ω ∂P) ^ (-2 : ℝ) := by
  let μ : ℝ := ∫ ω, S ω ∂P; let σ2 : ℝ := ProbabilityTheory.variance S P
  have hσ_nn : 0 ≤ σ2 := ProbabilityTheory.variance_nonneg S P
  let x₀ : ℝ := (σ2 + μ ^ 2) / μ
  have hx₀_pos : 0 < x₀ := div_pos (by positivity) hμ
  let A : ℝ := (x₀ + 3 * y) / (y ^ 2 * (x₀ + y) ^ 3)
  let Q : Ω → ℝ := fun ω ↦ (x₀ + y) ^ (-2 : ℝ) - 2 * (x₀ + y) ^ (-3 : ℝ) * (S ω - x₀) +
    A * (S ω - x₀) ^ 2
  have hS1 : Integrable S P := hS.integrable one_le_two
  have hS2 : Integrable (fun ω ↦ (S ω - x₀) ^ 2) P := (hS.sub (memLp_const x₀)).integrable_sq
  have hQ_int : Integrable Q P :=
    ((integrable_const _).sub ((hS1.sub (integrable_const x₀)).const_mul _)).add (hS2.const_mul A)
  have hLHS_int : Integrable (fun ω ↦ (S ω + y) ^ (-2 : ℝ)) P :=
    (integrable_const (y ^ (-2 : ℝ))).mono'
      (((hS.aemeasurable.add_const y).pow_const (-2 : ℝ)).aestronglyMeasurable)
      (hS_nn.mono fun ω (hω : 0 ≤ S ω) ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact Real.rpow_le_rpow_of_nonpos hy (by linarith) (by norm_num))
  have hint_le := integral_mono_ae hLHS_int hQ_int (hS_nn.mono fun ω (hω : 0 ≤ S ω) ↦
    inv_sq_le_pittenger_quadratic hω hx₀_pos hy)
  have hvar : ∫ ω, (S ω - x₀) ^ 2 ∂P = σ2 + (μ - x₀) ^ 2 := by
    let f₁ : Ω → ℝ := fun ω ↦ (S ω - μ) ^ 2
    let f₂ : Ω → ℝ := fun ω ↦ 2 * (μ - x₀) * (S ω - μ)
    have hsm : Integrable f₁ P := (hS.sub (memLp_const μ)).integrable_sq
    have hlin : Integrable f₂ P := (hS1.sub (integrable_const μ)).const_mul (2 * (μ - x₀))
    have h1 : (fun ω ↦ (S ω - x₀) ^ 2) = fun ω ↦ (f₁ + f₂) ω + (μ - x₀) ^ 2 := by
      ext ω; dsimp only [f₁, f₂, Pi.add_apply]; ring
    rw [h1, integral_add (hsm.add hlin) (integrable_const _)]
    have h12 : ∫ a, (f₁ + f₂) a ∂P = ∫ a, f₁ a ∂P + ∫ a, f₂ a ∂P := integral_add hsm hlin
    rw [h12]
    have hf₁ : ∫ ω, f₁ ω ∂P = σ2 := (ProbabilityTheory.variance_eq_integral hS.aemeasurable).symm
    have hf₂ : ∫ ω, f₂ ω ∂P = 0 := by
      dsimp only [f₂]
      rw [integral_const_mul, integral_sub hS1 (integrable_const μ), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      change 2 * (μ - x₀) * (μ - μ) = 0; ring
    rw [hf₁, hf₂, integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero]
  have hQ_eval : ∫ ω, Q ω ∂P =
      ((x₀ + y) ^ (-2 : ℝ) - 2 * (x₀ + y) ^ (-3 : ℝ) * (μ - x₀)) + A * (σ2 + (μ - x₀) ^ 2) := by
    let g₁ : Ω → ℝ := fun ω ↦ (x₀ + y) ^ (-2 : ℝ)
    let g₂ : Ω → ℝ := fun ω ↦ 2 * (x₀ + y) ^ (-3 : ℝ) * (S ω - x₀)
    have hg₂ : Integrable g₂ P := (hS1.sub (integrable_const x₀)).const_mul _
    have hlin : Integrable (fun ω ↦ g₁ ω - g₂ ω) P := (integrable_const _).sub hg₂
    change ∫ ω, (g₁ ω - g₂ ω) + A * (S ω - x₀) ^ 2 ∂P = _
    rw [integral_add hlin (hS2.const_mul A), integral_sub (integrable_const _) hg₂,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hg₂_eq : ∫ ω, g₂ ω ∂P = 2 * (x₀ + y) ^ (-3 : ℝ) * (μ - x₀) := by
      dsimp only [g₂]
      rw [integral_const_mul, integral_sub hS1 (integrable_const x₀), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [hg₂_eq, integral_const_mul, hvar]
  have hQ_simp := pittenger_algebra hμ hσ_nn hy
  have htail_le : (μ ^ 2 / (σ2 + μ ^ 2)) * (x₀ + y) ^ (-2 : ℝ) ≤ μ ^ (-2 : ℝ) := by
    have hμ_le : μ ≤ x₀ + y := by
      dsimp only [x₀]
      have h1 : μ = (0 + μ ^ 2) / μ := by rw [zero_add, sq, mul_div_cancel_right₀ _ hμ.ne']
      nlinarith [div_le_div_of_nonneg_right (by linarith : 0 + μ ^ 2 ≤ σ2 + μ ^ 2) hμ.le]
    have hpow_le := Real.rpow_le_rpow_of_nonpos hμ hμ_le (by norm_num : (-2 : ℝ) ≤ 0)
    have hfrac : μ ^ 2 / (σ2 + μ ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans
      (mul_le_of_le_one_left (Real.rpow_nonneg hμ.le _) hfrac)
  change ∫ ω, (S ω + y) ^ (-2 : ℝ) ∂P ≤ (σ2 / (σ2 + μ ^ 2)) * y ^ (-2 : ℝ) + μ ^ (-2 : ℝ)
  exact hint_le.trans (by linarith [hQ_eval, hQ_simp, htail_le])

/-- Exact truncated first moment formula at `α = 1` (`1 ≤ b`). -/
theorem HasHeavyTail.integral_mul_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ₀ : Ω → ℝ} {ℓ : ℝ → ℝ} (hΔ : Measurable Δ₀)
    (hht : HasHeavyTail (P.map Δ₀) 1 ℓ) {b : ℝ} (hb : 1 ≤ b) :
    ∫ ω, (if Δ₀ ω ≤ b then Δ₀ ω else 0) ∂P =
      (∫ x in (0 : ℝ)..1, P.real {ω | x < Δ₀ ω}) + logSlowVar ℓ b -
        b * P.real {ω | b < Δ₀ ω} := by
  let X : Ω → ℝ := fun ω ↦ if Δ₀ ω ≤ b then Δ₀ ω else 0
  have hnn : 0 ≤ᵐ[P] Δ₀ := by
    have := hht.measure_Iic_zero
    rw [Measure.map_apply hΔ measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  have hX_nn : 0 ≤ᵐ[P] X := hnn.mono fun ω (hω : 0 ≤ Δ₀ ω) ↦ by
    change (0 : ℝ) ≤ if Δ₀ ω ≤ b then Δ₀ ω else 0; split_ifs <;> linarith
  have hX_bdd : X ≤ᵐ[P] fun _ ↦ b := Eventually.of_forall fun ω ↦ by
    dsimp only [X]; split_ifs with h
    · exact h
    · exact zero_le_one.trans hb
  have hX_int : Integrable X P := (integrable_const b).mono'
    (Measurable.ite (hΔ measurableSet_Iic) hΔ measurable_const).aestronglyMeasurable
    (hX_nn.mp (hX_bdd.mono fun _ (h1 : X _ ≤ b) (h0 : 0 ≤ X _) ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1))
  rw [hX_int.integral_eq_integral_Ioc_meas_le hX_nn hX_bdd]
  have hset : ∀ x ∈ Set.Ioc (0 : ℝ) b,
      P.real {ω | x ≤ X ω} = P.real {ω | x ≤ Δ₀ ω} - P.real {ω | b < Δ₀ ω} := fun x hx ↦ by
    have hdiff : {ω | x ≤ X ω} = {ω | x ≤ Δ₀ ω} \ {ω | b < Δ₀ ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, X]; split_ifs with hωb
      · exact ⟨fun h ↦ ⟨h, not_lt.mpr hωb⟩, fun h ↦ h.1⟩
      · exact ⟨fun h ↦ absurd (hx.1.trans_le h) (lt_irrefl _), fun h ↦ absurd (not_lt.mp h.2) hωb⟩
    have hs₂ : MeasurableSet {ω | b < Δ₀ ω} := measurableSet_lt measurable_const hΔ
    rw [hdiff, measureReal_sdiff
      (show {ω | b < Δ₀ ω} ⊆ {ω | x ≤ Δ₀ ω} from fun _ (hω : b < Δ₀ _) ↦ hx.2.trans hω.le)
      hs₂ (measure_ne_top P _)]
  rw [setIntegral_congr_fun measurableSet_Ioc hset]
  have hanti : Antitone (fun x : ℝ ↦ P.real {ω | x ≤ Δ₀ ω}) := fun _ _ hxy ↦
    measureReal_mono fun _ hω ↦ hxy.trans hω
  have hint_le : IntegrableOn (fun x : ℝ ↦ P.real {ω | x ≤ Δ₀ ω}) (Set.Ioc 0 b) volume :=
    (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
      hanti.measurable.aestronglyMeasurable (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_sub hint_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (zero_le_one.trans hb), sub_zero,
    ← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hb,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_le.mono_set (Set.Ioc_subset_Ioc_right hb))
      (hint_le.mono_set (Set.Ioc_subset_Ioc_left zero_le_one))]
  have h1b : ∫ x in Set.Ioc (1 : ℝ) b, P.real {ω | x ≤ Δ₀ ω} = logSlowVar ℓ b := by
    rw [← intervalIntegral.integral_of_le hb, logSlowVar_def]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le hb] at hx
    have hpre : (Δ₀ ⁻¹' Set.Ici x) = {ω | x ≤ Δ₀ ω} := rfl
    rw [← hpre, ← map_measureReal_apply hΔ measurableSet_Ici, hht.measureReal_Ici hx.1.le,
      Real.rpow_neg_one, mul_comm, div_eq_mul_inv]
  have h01 : ∫ x in Set.Ioc (0 : ℝ) 1, P.real {ω | x ≤ Δ₀ ω} =
      ∫ x in (0 : ℝ)..1, P.real {ω | x < Δ₀ ω} := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae
      ((MeasureTheory.meas_le_ae_eq_meas_lt P (volume.restrict (Set.Ioc 0 1)) Δ₀).mono
        fun _ hx ↦ congrArg ENNReal.toReal hx)
  rw [h1b, h01]

/-- Truncated second-moment upper bound at `α = 1` (`1 ≤ b`). -/
theorem HasHeavyTail.integral_sq_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ₀ : Ω → ℝ} {ℓ : ℝ → ℝ} (hΔ : Measurable Δ₀)
    (hht : HasHeavyTail (P.map Δ₀) 1 ℓ) {b : ℝ} (hb : 1 ≤ b) :
    ∫ ω, (if Δ₀ ω ≤ b then Δ₀ ω else 0) ^ 2 ∂P ≤ 1 + 2 * ∫ x in (1 : ℝ)..b, ℓ x := by
  let X : Ω → ℝ := fun ω ↦ if Δ₀ ω ≤ b then Δ₀ ω else 0
  have hnn : 0 ≤ᵐ[P] Δ₀ := by
    have := hht.measure_Iic_zero
    rw [Measure.map_apply hΔ measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  have hX_nn : 0 ≤ᵐ[P] X := hnn.mono fun ω (hω : 0 ≤ Δ₀ ω) ↦ by
    change (0 : ℝ) ≤ if Δ₀ ω ≤ b then Δ₀ ω else 0; split_ifs <;> linarith
  have hX_bdd : X ≤ᵐ[P] fun _ ↦ b := Eventually.of_forall fun ω ↦ by
    dsimp only [X]; split_ifs with h
    · exact h
    · exact zero_le_one.trans hb
  have hX_meas : Measurable X := Measurable.ite (hΔ measurableSet_Iic) hΔ measurable_const
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) P := (integrable_const (b ^ 2)).mono'
    (hX_meas.pow_const 2).aestronglyMeasurable
    (hX_nn.mp (hX_bdd.mono fun _ (h1 : X _ ≤ b) (h0 : 0 ≤ X _) ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq' (by linarith) h1))
  have hlayer :=
    lintegral_rpow_eq_lintegral_meas_le_mul P hX_nn hX_meas.aemeasurable (p := 2) zero_lt_two
  have hlhs : ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) = ∫⁻ ω, ENNReal.ofReal (X ω ^ (2 : ℝ)) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hX2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    simp_rw [Real.rpow_two]
  have hle_b : ∫⁻ t in Set.Ioi (0 : ℝ), P {a | t ≤ X a} * ENNReal.ofReal (t ^ (2 - 1 : ℝ)) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) b, P {a | t ≤ Δ₀ a} * ENNReal.ofReal t := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun t ↦ ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with h1 h2 h2
    · have hsub : {a | t ≤ X a} ⊆ {a | t ≤ Δ₀ a} := fun ω hω ↦ by
        change t ≤ X ω at hω; dsimp only [X] at hω; split_ifs at hω
        · exact hω
        · exact absurd (h1.trans_le hω) (lt_irrefl _)
      rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (measure_mono hsub) (by positivity)
    · have hnull : P {a | t ≤ X a} = 0 := (measure_eq_zero_iff_ae_notMem).mpr
        (hX_bdd.mono fun ω hω ↦ not_le.mpr (hω.trans_lt (by
          by_contra hle; push Not at hle; exact h2 ⟨h1, hle⟩)))
      simp [hnull]
    · exact bot_le
    · exact le_rfl
  have hanti : Antitone (fun t : ℝ ↦ P.real {a | t ≤ Δ₀ a}) := fun _ _ hxy ↦
    measureReal_mono fun _ hω ↦ hxy.trans hω
  have hint_t : IntegrableOn (fun t : ℝ ↦ P.real {a | t ≤ Δ₀ a} * t) (Set.Ioc 0 b) volume :=
    (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono'
      (hanti.measurable.mul measurable_id).aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg ht.1.le)]
        simpa [Real.norm_of_nonneg ht.1.le] using mul_le_of_le_one_left ht.1.le measureReal_le_one)
  have hrhs_real : ∫⁻ t in Set.Ioc (0 : ℝ) b, P {a | t ≤ Δ₀ a} * ENNReal.ofReal t =
      ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) b, P.real {a | t ≤ Δ₀ a} * t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_t (ae_restrict_mem measurableSet_Ioc |>.mono
      fun t ht ↦ mul_nonneg measureReal_nonneg ht.1.le)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
    (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg measureReal_nonneg ht.1.le))).mp (by
    rw [hlhs, hlayer, ENNReal.ofReal_mul zero_le_two, ← hrhs_real]
    exact mul_le_mul_of_nonneg_left hle_b (by positivity))
  rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hb,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_t.mono_set (Set.Ioc_subset_Ioc_right hb))
      (hint_t.mono_set (Set.Ioc_subset_Ioc_left zero_le_one))] at hreal_le
  have h01 : ∫ t in Set.Ioc (0 : ℝ) 1, P.real {a | t ≤ Δ₀ a} * t ≤ 1 / 2 := by
    have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℝ) = 1 / 2 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
    rw [← h1]
    exact setIntegral_mono_on (hint_t.mono_set (Set.Ioc_subset_Ioc_right hb))
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
      fun t ht ↦ mul_le_of_le_one_left ht.1.le measureReal_le_one
  have h1b : ∫ t in Set.Ioc (1 : ℝ) b, P.real {a | t ≤ Δ₀ a} * t = ∫ x in (1 : ℝ)..b, ℓ x := by
    rw [← intervalIntegral.integral_of_le hb]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hb] at ht
    have hpre : (Δ₀ ⁻¹' Set.Ici t) = {a | t ≤ Δ₀ a} := rfl
    rw [← hpre, ← map_measureReal_apply hΔ measurableSet_Ici, hht.measureReal_Ici ht.1,
      Real.rpow_neg_one]
    field_simp [(zero_lt_one.trans_le ht.1).ne']
  change ∫ ω, X ω ^ 2 ∂P ≤ 1 + 2 * ∫ x in (1 : ℝ)..b, ℓ x
  linarith [h01, h1b]


/-! ### 4. Harmonic Weak Law at `α = 1` (`\label{harmonic}`) -/

section HarmonicWeakLaw

/-- Weak law of large numbers at `α = 1`: when `𝔼[Δ₁] = ∞`,
`(T_n / b_n) * (ℓ(b_n) / ℓ*(b_n)) →^P 1`. -/
theorem tendstoInMeasure_renewalWalk_div_alpha_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ 1 ℓ) (hnot : ¬ Integrable id μ) :
    TendstoInMeasure P
      (fun n ω ↦ (renewalWalk Δ n ω / renewalQuantile μ n) *
        (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)))
      atTop (fun _ ↦ (1 : ℝ)) := by
  have := hindep.isProbabilityMeasure
  have := hht.isProbabilityMeasure
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  obtain ⟨n₀, hn₀2, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  obtain ⟨C_int, hC_int, T₁, hT₁, h_int_le⟩ := hht.exists_integral_tailFactor_le
  have hb_top := hht.tendsto_renewalQuantile_atTop
  have hls_top : Tendsto (fun x : ℝ ↦ logSlowVar ℓ x) atTop atTop :=
    hht.tendsto_logSlowVar_atTop_of_not_integrable hnot
  have hls_b_top : Tendsto (fun n : ℕ ↦ logSlowVar ℓ (renewalQuantile μ n)) atTop atTop :=
    hls_top.comp hb_top
  have hrat_zero :
      Tendsto (fun n : ℕ ↦ ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))
        atTop (𝓝 0) := hht.tendsto_div_logSlowVar_zero.comp hb_top
  have hq_lim := hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile
  have hc_ratio : Tendsto (fun n : ℕ ↦
      logSlowVar ℓ (renewalQuantile μ n *
        (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n))) /
        logSlowVar ℓ (renewalQuantile μ n)) atTop (𝓝 1) :=
    hht.tendsto_logSlowVar_mul_div_self.comp hb_top
  let c (n : ℕ) : ℝ :=
    renewalQuantile μ n * (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n))
  have hc_ge_b : ∀ᶠ n : ℕ in atTop, renewalQuantile μ n ≤ c n ∧ T₁ ≤ c n := by
    have h1 := hrat_zero.eventually (gt_mem_nhds zero_lt_one)
    have h2 := hb_top.eventually (eventually_ge_atTop T₁)
    filter_upwards [eventually_ge_atTop n₀, h1, h2] with n hn hlt hbT
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    have hge1 : 1 ≤ logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n) :=
      (one_le_div hℓ_pos).mpr ((div_lt_one hls_pos).mp hlt).le
    have hbc : renewalQuantile μ n ≤ c n :=
      le_mul_of_one_le_right (zero_lt_one.trans hbn1).le hge1
    exact ⟨hbc, hbT.trans hbc⟩
  have h_ell_c_div : Tendsto (fun n : ℕ ↦
      ℓ (c n) / logSlowVar ℓ (renewalQuantile μ n)) atTop (𝓝 0) := by
    have hL := hht.isSlowlyVarying_tailFactor; have hmeas := measurable_tailFactor μ 1
    obtain ⟨T₀, _, hpos_L, hpot_L⟩ :=
      hL.exists_potter_bound hmeas (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    have hsqrt : Tendsto (fun n : ℕ ↦
        2 * Real.sqrt (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)))
        atTop (𝓝 0) := by
      simpa [mul_zero, Real.sqrt_zero] using tendsto_const_nhds.mul hrat_zero.sqrt
    refine squeeze_zero_norm' ?_ hsqrt
    filter_upwards [eventually_ge_atTop n₀, hc_ge_b,
      hb_top.eventually (eventually_ge_atTop T₀)] with n hn ⟨hbc, _⟩ hbnT₀
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    have hc1 : 1 ≤ c n := hbn1.le.trans hbc
    have hpot := hpot_L (renewalQuantile μ n) hbnT₀ (c n) (hbnT₀.trans hbc)
    have hge1 : 1 ≤ c n / renewalQuantile μ n := (one_le_div (zero_lt_one.trans hbn1)).mpr hbc
    have hmax_eq : max ((c n / renewalQuantile μ n) ^ (1 / 2 : ℝ))
        ((c n / renewalQuantile μ n) ^ (-(1 / 2 : ℝ))) =
        (c n / renewalQuantile μ n) ^ (1 / 2 : ℝ) :=
      max_eq_left (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num))
    rw [hmax_eq] at hpot
    rw [← hht.eq_tailFactor_of_one_le hc1, ← hht.eq_tailFactor_of_one_le hbn1.le] at hpot
    have hratio : c n / renewalQuantile μ n =
        logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n) := by
      dsimp only [c]; rw [mul_div_cancel_left₀ _ (zero_lt_one.trans hbn1).ne']
    rw [hratio, ← Real.sqrt_eq_rpow] at hpot
    have hℓc_pos : 0 < ℓ (c n) := hht.slowlyVarying_pos hc1
    have hpot' := (div_le_iff₀ hℓ_pos).mp hpot
    rw [Real.norm_eq_abs, abs_of_nonneg (div_pos hℓc_pos hls_pos).le, div_le_iff₀ hls_pos]
    have hsq1 := Real.mul_self_sqrt hℓ_pos.le; have hsq2 := Real.mul_self_sqrt hls_pos.le
    calc ℓ (c n) ≤ 2 * Real.sqrt (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n)) *
          ℓ (renewalQuantile μ n) := hpot'
      _ = 2 * Real.sqrt (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) *
            logSlowVar ℓ (renewalQuantile μ n) := by
          rw [Real.sqrt_div hls_pos.le, Real.sqrt_div hℓ_pos.le]
          field_simp [Real.sqrt_pos.mpr hℓ_pos |>.ne', Real.sqrt_pos.mpr hls_pos |>.ne']
          nlinarith [hsq1, hsq2]
  have h_n_tail : Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real (Set.Ioi (c n))) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦
        ((n : ℝ) * renewalQuantile μ n ^ (-1 : ℝ) * ℓ (renewalQuantile μ n)) *
          (ℓ (c n) / logSlowVar ℓ (renewalQuantile μ n))) atTop (𝓝 0) := by
      simpa [mul_zero] using hq_lim.mul h_ell_c_div
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop n₀, hc_ge_b] with n hn ⟨hbc, _⟩
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    have hc1 : 1 ≤ c n := hbn1.le.trans hbc
    have hmeas_le : μ.real (Set.Ioi (c n)) ≤ (c n) ^ (-1 : ℝ) * ℓ (c n) :=
      (measureReal_mono Set.Ioi_subset_Ici_self).trans_eq (hht.measureReal_Ici hc1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)]
    calc (n : ℝ) * μ.real (Set.Ioi (c n))
        ≤ (n : ℝ) * ((c n) ^ (-1 : ℝ) * ℓ (c n)) :=
          mul_le_mul_of_nonneg_left hmeas_le (Nat.cast_nonneg n)
      _ = ((n : ℝ) * renewalQuantile μ n ^ (-1 : ℝ) * ℓ (renewalQuantile μ n)) *
            (ℓ (c n) / logSlowVar ℓ (renewalQuantile μ n)) := by
          dsimp only [c]; rw [Real.rpow_neg_one, Real.rpow_neg_one]
          field_simp [(zero_lt_one.trans hbn1).ne', hℓ_pos.ne', hls_pos.ne']
  let Xtrunc (n j : ℕ) (ω : Ω) : ℝ := if Δ j ω ≤ c n then Δ j ω else 0
  let Strunc (n : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, Xtrunc n j ω
  have hX_meas (n j : ℕ) : Measurable (Xtrunc n j) :=
    Measurable.ite ((hΔ_meas j) measurableSet_Iic) (hΔ_meas j) measurable_const
  have hX_nn (n j : ℕ) : 0 ≤ᵐ[P] Xtrunc n j := by
    have hΔ_nn : 0 ≤ᵐ[P] Δ j := by
      have := (hlaw j).map_eq ▸ hht.measure_Iic_zero
      rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at this
      exact this.mono fun _ hω ↦ (not_le.mp hω).le
    exact hΔ_nn.mono fun ω (hω : 0 ≤ Δ j ω) ↦ by
      change (0 : ℝ) ≤ if Δ j ω ≤ c n then Δ j ω else 0; split_ifs <;> linarith
  have hX_memLp (n : ℕ) (hn : n₀ ≤ n) (hbc : renewalQuantile μ n ≤ c n) (j : ℕ) :
      MemLp (Xtrunc n j) 2 P := by
    have hc1 : 1 ≤ c n := (hn₀ n hn).1.le.trans hbc
    refine MemLp.of_bound (hX_meas n j).aestronglyMeasurable (c n)
      ((hX_nn n j).mono fun ω h0 ↦ ?_)
    rw [Real.norm_of_nonneg h0]; dsimp only [Xtrunc]; split_ifs with hle
    · exact hle
    · exact zero_le_one.trans hc1
  have h_mean_lim : Tendsto (fun n : ℕ ↦ (∫ ω, Strunc n ω ∂P) / c n) atTop (𝓝 1) := by
    have h_head_zero : Tendsto (fun n : ℕ ↦
        (∫ x in (0 : ℝ)..1, μ.real {y | x < y}) / logSlowVar ℓ (renewalQuantile μ n))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hls_b_top
    have h_tail_zero : Tendsto (fun n : ℕ ↦
        c n * μ.real (Set.Ioi (c n)) / logSlowVar ℓ (renewalQuantile μ n)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ℓ (c n) / logSlowVar ℓ (renewalQuantile μ n)) atTop (𝓝 0) :=
        h_ell_c_div
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop n₀, hc_ge_b] with n hn ⟨hbc, _⟩
      obtain ⟨hbn1, _, hls_pos⟩ := hn₀ n hn
      have hc1 : 1 ≤ c n := hbn1.le.trans hbc
      have hc_pos : 0 < c n := zero_lt_one.trans_le hc1
      have hle : c n * μ.real (Set.Ioi (c n)) ≤ ℓ (c n) := by
        have h1 := (measureReal_mono Set.Ioi_subset_Ici_self).trans_eq (hht.measureReal_Ici hc1)
        rw [Real.rpow_neg_one] at h1
        calc c n * μ.real (Set.Ioi (c n)) ≤ c n * ((c n)⁻¹ * ℓ (c n)) :=
              mul_le_mul_of_nonneg_left h1 hc_pos.le
          _ = ℓ (c n) := by field_simp [hc_pos.ne']
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hc_pos.le measureReal_nonneg)
        hls_pos.le)]
      exact div_le_div_of_nonneg_right hle hls_pos.le
    have h_bracket : Tendsto (fun n : ℕ ↦
        (∫ x in (0 : ℝ)..1, μ.real {y | x < y}) / logSlowVar ℓ (renewalQuantile μ n) +
          logSlowVar ℓ (c n) / logSlowVar ℓ (renewalQuantile μ n) -
          c n * μ.real (Set.Ioi (c n)) / logSlowVar ℓ (renewalQuantile μ n)) atTop (𝓝 1) := by
      simpa using (h_head_zero.add hc_ratio).sub h_tail_zero
    have hprod := hq_lim.mul h_bracket
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop n₀, hc_ge_b] with n hn ⟨hbc, _⟩
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    have hc1 : 1 ≤ c n := hbn1.le.trans hbc
    have hsum_int : ∫ ω, Strunc n ω ∂P = ∑ j ∈ Finset.range n, ∫ ω, Xtrunc n j ω ∂P :=
      integral_finsetSum _ fun j _ ↦ (hX_memLp n hn hbc j).integrable one_le_two
    have h_single (j : ℕ) : ∫ ω, Xtrunc n j ω ∂P =
        (∫ x in (0 : ℝ)..1, μ.real {y | x < y}) + logSlowVar ℓ (c n) -
          c n * μ.real (Set.Ioi (c n)) := by
      have hht_j : HasHeavyTail (P.map (Δ j)) 1 ℓ := (hlaw j).map_eq.symm ▸ hht
      rw [hht_j.integral_mul_indicator_le (hΔ_meas j) hc1]
      have hset_eq (x : ℝ) : P.real {ω | x < Δ j ω} = μ.real {y | x < y} := by
        have hpre : {ω | x < Δ j ω} = Δ j ⁻¹' Set.Ioi x := rfl
        rw [hpre, ← map_measureReal_apply (hΔ_meas j) measurableSet_Ioi, (hlaw j).map_eq]; rfl
      simp_rw [hset_eq]; rfl
    rw [hsum_int]; simp_rw [h_single, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [c]; rw [Real.rpow_neg_one]
    field_simp [(zero_lt_one.trans hbn1).ne', hℓ_pos.ne', hls_pos.ne']
  have h_var_zero : Tendsto (fun n : ℕ ↦
      variance (fun ω ↦ Strunc n ω / c n) P) atTop (𝓝 0) := by
    have h_n_div_c : Tendsto (fun n : ℕ ↦ (n : ℝ) / (c n) ^ 2) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ ↦
          ((n : ℝ) * renewalQuantile μ n ^ (-1 : ℝ) * ℓ (renewalQuantile μ n)) *
            ((logSlowVar ℓ (renewalQuantile μ n))⁻¹ *
              (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) *
                (renewalQuantile μ n)⁻¹)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n : ℕ ↦ (logSlowVar ℓ (renewalQuantile μ n))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hls_b_top
        have h3 : Tendsto (fun n : ℕ ↦ (renewalQuantile μ n)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hb_top
        simpa [mul_zero] using hq_lim.mul ((h2.mul hrat_zero).mul h3)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop n₀, hc_ge_b] with n hn ⟨hbc, _⟩
      obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) (sq_nonneg _)),
        Real.rpow_neg_one]
      dsimp only [c]
      rw [mul_pow, div_pow, div_eq_mul_inv (n : ℝ)]
      have h1 : (n : ℝ) * ((renewalQuantile μ n) ^ 2 *
            (logSlowVar ℓ (renewalQuantile μ n) ^ 2 / ℓ (renewalQuantile μ n) ^ 2))⁻¹ =
          ((n : ℝ) * (renewalQuantile μ n)⁻¹ * ℓ (renewalQuantile μ n)) *
            ((logSlowVar ℓ (renewalQuantile μ n))⁻¹ *
              (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) *
                (renewalQuantile μ n)⁻¹) := by
        field_simp [(zero_lt_one.trans hbn1).ne', hℓ_pos.ne', hls_pos.ne']
      rw [h1]
    have h_tail_c : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (ℓ (c n) / c n)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ ↦
          ((n : ℝ) * renewalQuantile μ n ^ (-1 : ℝ) * ℓ (renewalQuantile μ n)) *
            (ℓ (c n) / logSlowVar ℓ (renewalQuantile μ n))) atTop (𝓝 0) := by
        simpa [mul_zero] using hq_lim.mul h_ell_c_div
      refine hdom.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
      dsimp only [c]; rw [Real.rpow_neg_one]
      field_simp [(zero_lt_one.trans hbn1).ne', hℓ_pos.ne', hls_pos.ne']
    have h_dom : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / (c n) ^ 2) + 2 * C_int * ((n : ℝ) * (ℓ (c n) / c n))) atTop (𝓝 0) := by
      simpa [add_zero, mul_zero] using h_n_div_c.add (tendsto_const_nhds.mul h_tail_c)
    refine squeeze_zero_norm' ?_ h_dom
    filter_upwards [eventually_ge_atTop n₀, hc_ge_b] with n hn ⟨hbc, hcT₁⟩
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    have hc1 : 1 ≤ c n := hbn1.le.trans hbc
    have hX_indep : iIndepFun (Xtrunc n) P :=
      hindep.comp (fun _ x ↦ if x ≤ c n then x else 0)
        (fun _ ↦ Measurable.ite measurableSet_Iic measurable_id measurable_const)
    have h_var_sum : variance (Strunc n) P = ∑ j ∈ Finset.range n, variance (Xtrunc n j) P := by
      simpa only [Strunc, Finset.sum_fn] using
        IndepFun.variance_sum (fun j _ ↦ hX_memLp n hn hbc j)
          (fun _ _ _ _ hij ↦ hX_indep.indepFun hij)
    have h_var_div : variance (fun ω ↦ Strunc n ω / c n) P = variance (Strunc n) P / (c n) ^ 2 := by
      have : (fun ω ↦ Strunc n ω / c n) = fun ω ↦ (c n)⁻¹ * Strunc n ω := by
        ext ω; rw [div_eq_mul_inv, mul_comm]
      rw [this, variance_const_mul, inv_pow, div_eq_mul_inv, mul_comm]
    rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _), h_var_div, h_var_sum]
    have h_each (j : ℕ) : variance (Xtrunc n j) P ≤ 1 + 2 * C_int * (c n * ℓ (c n)) := by
      have h1 : variance (Xtrunc n j) P ≤ ∫ ω, Xtrunc n j ω ^ 2 ∂P := by
        rw [variance_eq_sub (hX_memLp n hn hbc j)]
        change ∫ ω, Xtrunc n j ω ^ 2 ∂P - (∫ ω, Xtrunc n j ω ∂P) ^ 2 ≤ _
        linarith [sq_nonneg (∫ ω, Xtrunc n j ω ∂P)]
      have hht_j : HasHeavyTail (P.map (Δ j)) 1 ℓ := (hlaw j).map_eq.symm ▸ hht
      have h2 := hht_j.integral_sq_indicator_le (hΔ_meas j) hc1
      have h3 := h_int_le (c n) hcT₁
      linarith
    have hsum_le : ∑ j ∈ Finset.range n, variance (Xtrunc n j) P ≤
        (n : ℝ) * (1 + 2 * C_int * (c n * ℓ (c n))) := by
      calc ∑ j ∈ Finset.range n, variance (Xtrunc n j) P
          ≤ ∑ _j ∈ Finset.range n, (1 + 2 * C_int * (c n * ℓ (c n))) :=
            Finset.sum_le_sum fun j _ ↦ h_each j
        _ = (n : ℝ) * (1 + 2 * C_int * (c n * ℓ (c n))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsq_pos : 0 < (c n) ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hc1)
    calc (∑ j ∈ Finset.range n, variance (Xtrunc n j) P) / (c n) ^ 2
        ≤ (n : ℝ) * (1 + 2 * C_int * (c n * ℓ (c n))) / (c n) ^ 2 :=
          div_le_div_of_nonneg_right hsum_le hsq_pos.le
      _ = (n : ℝ) / (c n) ^ 2 + 2 * C_int * ((n : ℝ) * (ℓ (c n) / c n)) := by
          field_simp [(zero_lt_one.trans_le hc1).ne']
  have h_Strunc_prob : Tendsto (fun n : ℕ ↦
      P.real {ω | ε / 2 ≤ |Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n|}) atTop (𝓝 0) := by
    have hdom := h_var_zero.div_const ((ε / 2) ^ 2)
    rw [zero_div] at hdom
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop n₀, hc_ge_b] with n hn ⟨hbc, _⟩
    have hS_memLp : MemLp (fun ω ↦ Strunc n ω / c n) 2 P := by
      have hsum : MemLp (fun ω ↦ Strunc n ω) 2 P :=
        memLp_finsetSum (Finset.range n) fun j _ ↦ hX_memLp n hn hbc j
      simpa only [div_eq_mul_inv, mul_comm _ (c n)⁻¹] using hsum.const_mul (c n)⁻¹
    have hmean_eq : ∫ ω', Strunc n ω' / c n ∂P = (∫ ω', Strunc n ω' ∂P) / c n :=
      integral_div (c n) _
    have hcheb := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ sq_nonneg (Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n))
      ((hS_memLp.sub (memLp_const _)).integrable_sq) ((ε / 2) ^ 2)
    have hsub : {ω | ε / 2 ≤ |Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n|} ⊆
        {ω | (ε / 2) ^ 2 ≤ (Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n) ^ 2} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, ← sq_abs (Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n)]
      exact pow_le_pow_left₀ (half_pos hε).le hω 2
    have hvar_eq : variance (fun ω ↦ Strunc n ω / c n) P =
        ∫ ω, (Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n) ^ 2 ∂P := by
      rw [variance_eq_integral hS_memLp.aemeasurable, hmean_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      le_div_iff₀ (sq_pos_of_pos (half_pos hε)), mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans
      (hcheb.trans_eq hvar_eq.symm)
  have h_sum_zero : Tendsto (fun n : ℕ ↦
      P.real {ω | ∃ j ∈ Finset.range n, c n < Δ j ω} +
        P.real {ω | ε / 2 ≤ |Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n|}) atTop (𝓝 0) := by
    have h_union_le : ∀ n : ℕ, P.real {ω | ∃ j ∈ Finset.range n, c n < Δ j ω} ≤
        (n : ℝ) * μ.real (Set.Ioi (c n)) := fun n ↦ by
      have h_eq : {ω | ∃ j ∈ Finset.range n, c n < Δ j ω} =
          ⋃ j ∈ Finset.range n, {ω | c n < Δ j ω} := by ext; simp
      rw [h_eq]
      calc P.real (⋃ j ∈ Finset.range n, {ω | c n < Δ j ω})
          ≤ ∑ j ∈ Finset.range n, P.real {ω | c n < Δ j ω} := measureReal_biUnion_finset_le _ _
        _ = ∑ _j ∈ Finset.range n, μ.real (Set.Ioi (c n)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hpre : {ω | c n < Δ j ω} = Δ j ⁻¹' Set.Ioi (c n) := rfl
            rw [hpre, ← map_measureReal_apply (hΔ_meas j) measurableSet_Ioi, (hlaw j).map_eq]
        _ = (n : ℝ) * μ.real (Set.Ioi (c n)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h_bd : Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real (Set.Ioi (c n)) +
        P.real {ω | ε / 2 ≤ |Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n|}) atTop (𝓝 0) := by
      simpa using h_n_tail.add h_Strunc_prob
    exact squeeze_zero (fun _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg)
      (fun n ↦ add_le_add (h_union_le n) le_rfl) h_bd
  refine squeeze_zero_norm' ?_ h_sum_zero
  filter_upwards [eventually_ge_atTop n₀, hc_ge_b,
    h_mean_lim.eventually (Metric.ball_mem_nhds 1 (half_pos hε))] with n hn ⟨hbc, _⟩ hmean
  change dist ((∫ ω, Strunc n ω ∂P) / c n) 1 < ε / 2 at hmean
  rw [Real.dist_eq, abs_lt] at hmean
  obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | ε ≤ ‖(renewalWalk Δ n ω / renewalQuantile μ n) *
        (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) - 1‖} ⊆
      {ω | ∃ j ∈ Finset.range n, c n < Δ j ω} ∪
        {ω | ε / 2 ≤ |Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n|} := by
    intro ω hω
    by_cases hbig : ∃ j ∈ Finset.range n, c n < Δ j ω
    · exact Or.inl hbig
    · right; push Not at hbig
      have h_eq_walk : Strunc n ω / c n = (renewalWalk Δ n ω / renewalQuantile μ n) *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) := by
        have hsum : Strunc n ω = renewalWalk Δ n ω := by
          rw [renewalWalk_def]; exact Finset.sum_congr rfl fun j hj ↦ by
            dsimp only [Xtrunc]; rw [ite_eq_left (hbig j hj)]
        rw [hsum]; dsimp only [c]
        field_simp [(zero_lt_one.trans hbn1).ne', hℓ_pos.ne', hls_pos.ne']
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs, ← h_eq_walk] at hω
      change ε / 2 ≤ |Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n|
      have htri : |Strunc n ω / c n - 1| ≤
          |Strunc n ω / c n - (∫ ω', Strunc n ω' ∂P) / c n| +
            |(∫ ω', Strunc n ω' ∂P) / c n - 1| :=
        abs_sub_le (Strunc n ω / c n) ((∫ ω', Strunc n ω' ∂P) / c n) 1
      have hmean_abs : |(∫ ω', Strunc n ω' ∂P) / c n - 1| < ε / 2 := abs_lt.mpr hmean
      linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end HarmonicWeakLaw

/-! ### 5. Quantile Growth and Truncated First Moments for `0 < α < 1` -/

section SubGaussianTruncatedMoments

/-- Growth bound `n / b_n → 0` for `0 < α < 1`. -/
theorem HasHeavyTail.tendsto_nat_div_renewalQuantile_zero
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / renewalQuantile μ n) atTop (𝓝 0) := by
  have := hht.isProbabilityMeasure
  have hL := hht.isSlowlyVarying_tailFactor
  have hmeas := measurable_tailFactor μ α
  have htop : Tendsto (fun n : ℕ ↦
      renewalQuantile μ n ^ (1 - α) * tailFactor μ α (renewalQuantile μ n)) atTop atTop :=
    (hL.tendsto_rpow_mul_atTop hmeas (sub_pos.mpr hα1)).comp hht.tendsto_renewalQuantile_atTop
  have hdiv : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * renewalQuantile μ n ^ (-α) * ℓ (renewalQuantile μ n)) /
        (renewalQuantile μ n ^ (1 - α) * tailFactor μ α (renewalQuantile μ n))) atTop (𝓝 0) :=
    hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile.div_atTop htop
  obtain ⟨n₀, _, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  refine hdiv.congr' ((eventually_ge_atTop n₀).mono fun n hn ↦ ?_)
  obtain ⟨h1b, hℓ_pos, _⟩ := hn₀ n hn
  have hb_pos : 0 < renewalQuantile μ n := zero_lt_one.trans h1b
  rw [← hht.eq_tailFactor_of_one_le h1b.le]
  dsimp only
  rw [mul_div_mul_right _ _ hℓ_pos.ne', mul_div_assoc,
    ← Real.rpow_sub hb_pos, show -α - (1 - α) = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]

private lemma setLIntegral_Ioc_ofReal_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} :
    ∫⁻ x in Set.Ioc (0 : ℝ) u, ENNReal.ofReal x ∂μ ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) u, μ (Set.Ioi t) ∂volume := by
  have hrepr : ∀ x ∈ Set.Ioc (0 : ℝ) u,
      ENNReal.ofReal x =
        ∫⁻ t in Set.Ioc (0 : ℝ) u, {s : ℝ | s < x}.indicator 1 t ∂volume := by
    intro x hx
    have hinter : Set.Ioc (0 : ℝ) u ∩ Set.Iio x = Set.Ioo (0 : ℝ) x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨⟨ht0, _⟩, htx⟩ ↦ ⟨ht0, htx⟩, fun ⟨ht0, htx⟩ ↦ ⟨⟨ht0, htx.le.trans hx.2⟩, htx⟩⟩
    change ENNReal.ofReal x = ∫⁻ t in Set.Ioc (0 : ℝ) u, (Set.Iio x).indicator 1 t ∂volume
    rw [lintegral_indicator_one measurableSet_Iio,
      Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm, hinter, Real.volume_Ioo, sub_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioc hrepr]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun (x t : ℝ) ↦ {s : ℝ | s < x}.indicator (1 : ℝ → ℝ≥0∞) t)
      ((μ.restrict (Set.Ioc (0 : ℝ) u)).prod (volume.restrict (Set.Ioc (0 : ℝ) u))) := by
    have heq :
        (Function.uncurry fun (x t : ℝ) ↦ {s : ℝ | s < x}.indicator (1 : ℝ → ℝ≥0∞) t) =
          {p : ℝ × ℝ | p.2 < p.1}.indicator 1 := by
      ext ⟨x, t⟩; simp [Function.uncurry, Set.indicator_apply]
    rw [heq]
    exact (measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst)).aemeasurable
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_prod]
  refine setLIntegral_mono_ae (Antitone.measurable fun _ _ hxy ↦
    measure_mono (Set.Ioi_subset_Ioi hxy)).aemeasurable (Eventually.of_forall fun t ↦ ?_)
  have hswap : (fun x : ℝ ↦ {s : ℝ | s < x}.indicator (1 : ℝ → ℝ≥0∞) t) =
      (Set.Ioi t).indicator 1 := by
    ext x; simp [Set.indicator_apply]
  rw [hswap, lintegral_indicator_one measurableSet_Ioi]
  exact fun _ ↦ Measure.restrict_apply_le _ _

private lemma setLIntegral_Ioi_le_of_hasHeavyTail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail μ α ℓ) {T T₁ u : ℝ} (hT : 0 < T)
    (h1T₁ : 1 ≤ T₁) (hTT₁ : T ≤ T₁) (hT₁u : T₁ ≤ u)
    (hloc : LocallyIntegrableOn (fun t ↦ t ^ (-α) * tailFactor μ α t) (Set.Ici T) volume) :
    ∫⁻ t in Set.Ioc (0 : ℝ) u, μ (Set.Ioi t) ∂volume ≤
      ENNReal.ofReal (T₁ + ∫ t in T..u, t ^ (-α) * tailFactor μ α t) := by
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le h1T₁
  rw [← Set.Ioc_union_Ioc_eq_Ioc hT₁_pos.le hT₁u,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
  have hhead : ∫⁻ t in Set.Ioc (0 : ℝ) T₁, μ (Set.Ioi t) ∂volume ≤ ENNReal.ofReal T₁ := by
    calc ∫⁻ t in Set.Ioc (0 : ℝ) T₁, μ (Set.Ioi t) ∂volume
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) T₁, (1 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
      _ = ENNReal.ofReal T₁ := by simp [Real.volume_Ioc]
  let f : ℝ → ℝ := fun t ↦ t ^ (-α) * tailFactor μ α t
  have hf_nn_T : ∀ t ∈ Set.Icc T u, 0 ≤ f t := fun t ht ↦ by
    dsimp only [f]
    by_cases h1 : 1 ≤ t
    · rw [← hht.eq_tailFactor_of_one_le h1]
      exact mul_nonneg (Real.rpow_nonneg (hT.trans_le ht.1).le _) (hht.slowlyVarying_pos h1).le
    · have htf1 : tailFactor μ α t = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h h1
      rw [htf1]
      exact mul_nonneg (Real.rpow_nonneg (hT.trans_le ht.1).le _) zero_le_one
  have hint_T₁u : IntegrableOn f (Set.Ioc T₁ u) volume :=
    ((hloc.mono_set (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr hTT₁))).integrableOn_isCompact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have htail : ∫⁻ t in Set.Ioc T₁ u, μ (Set.Ioi t) ∂volume ≤
    ENNReal.ofReal (∫ t in T₁..u, f t) := by
    rw [intervalIntegral.integral_of_le hT₁u,
      ofReal_integral_eq_lintegral_ofReal hint_T₁u ((ae_restrict_mem measurableSet_Ioc).mono
        fun t ht ↦ hf_nn_T t ⟨hTT₁.trans ht.1.le, ht.2⟩)]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    have ht1 : 1 ≤ t := h1T₁.trans ht.1.le
    calc μ (Set.Ioi t) ≤ μ (Set.Ici t) := measure_mono Set.Ioi_subset_Ici_self
      _ = ENNReal.ofReal (μ.real (Set.Ici t)) := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ = ENNReal.ofReal (f t) := by
          dsimp only [f]
          rw [hht.measureReal_Ici ht1, hht.eq_tailFactor_of_one_le ht1]
  have hint_eq : ∫ t in T..u, f t = (∫ t in T..T₁, f t) + ∫ t in T₁..u, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hTT₁).mpr
        ((hloc.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT₁u).mpr
        ((hloc.mono_set (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr hTT₁))).integrableOn_isCompact isCompact_Icc))).symm
  have h_nonneg_TT₁ : 0 ≤ ∫ t in T..T₁, f t :=
    intervalIntegral.integral_nonneg hTT₁ fun t ht ↦ hf_nn_T t ⟨ht.1, ht.2.trans hT₁u⟩
  have h_nonneg_T₁u : 0 ≤ ∫ t in T₁..u, f t :=
    intervalIntegral.integral_nonneg hT₁u fun t ht ↦ hf_nn_T t ⟨hTT₁.trans ht.1, ht.2⟩
  calc (∫⁻ t in Set.Ioc (0 : ℝ) T₁, μ (Set.Ioi t) ∂volume) +
        ∫⁻ t in Set.Ioc T₁ u, μ (Set.Ioi t) ∂volume
      ≤ ENNReal.ofReal T₁ + ENNReal.ofReal (∫ t in T₁..u, f t) := add_le_add hhead htail
    _ = ENNReal.ofReal (T₁ + ∫ t in T₁..u, f t) :=
        (ENNReal.ofReal_add hT₁_pos.le h_nonneg_T₁u).symm
    _ ≤ ENNReal.ofReal (T₁ + ∫ t in T..u, f t) :=
        ENNReal.ofReal_le_ofReal (by linarith)

/-- Truncated first-moment tail bound for `0 < α < 1`: eventually
`𝔼[(X / b_n) 1_{X / b_n ≤ a}] ≤ (2 / (1 - α)) a^{1 - α} / n`. -/
theorem HasHeavyTail.eventually_lintegral_div_renewalQuantile_indicator_le
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      (∫⁻ x : ℝ, ENNReal.ofReal
        (if x / renewalQuantile μ n ≤ a then max (x / renewalQuantile μ n) 0 else 0) ∂μ) ≤
        ENNReal.ofReal ((2 / (1 - α)) * a ^ (1 - α) / (n : ℝ)) := by
  have := hht.isProbabilityMeasure
  have hL := hht.isSlowlyVarying_tailFactor
  have hmeas := measurable_tailFactor μ α
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨T, hT_pos, hloc, heqv⟩ :=
    hL.exists_isEquivalent_integral_rpow_mul hmeas (by linarith : -1 < -α)
  let T₁ : ℝ := max 1 T
  have h1T₁ : 1 ≤ T₁ := le_max_left 1 T
  have hTT₁ : T ≤ T₁ := le_max_right 1 T
  let f : ℝ → ℝ := fun t ↦ t ^ (-α) * tailFactor μ α t
  have hb_top := hht.tendsto_renewalQuantile_atTop
  have hab_top : Tendsto (fun n : ℕ ↦ a * renewalQuantile μ n) atTop atTop :=
    hb_top.const_mul_atTop ha
  have hterm1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / renewalQuantile μ n) * T₁) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hht.tendsto_nat_div_renewalQuantile_zero hα1).mul_const T₁
  have hterm2 : Tendsto (fun n : ℕ ↦
      ((n : ℝ) / renewalQuantile μ n) * ∫ t in T..(a * renewalQuantile μ n), f t)
      atTop (𝓝 (a ^ (1 - α) / (1 - α))) := by
    have hA : Tendsto (fun n : ℕ ↦
        (∫ t in T..(a * renewalQuantile μ n), f t) /
          ((a * renewalQuantile μ n) ^ (-α + 1) * tailFactor μ α (a * renewalQuantile μ n) /
            (-α + 1))) atTop (𝓝 1) :=
      (isEquivalent_iff_tendsto_one
        ((eventually_gt_atTop (0 : ℝ)).and hL.eventually_pos |>.mono fun x ⟨hx, hLx⟩ ↦
          div_ne_zero (mul_pos (Real.rpow_pos_of_pos hx _) hLx).ne' (by linarith))).mp
        heqv |>.comp hab_top
    have hB : Tendsto (fun n : ℕ ↦
        tailFactor μ α (a * renewalQuantile μ n) / tailFactor μ α (renewalQuantile μ n))
        atTop (𝓝 1) :=
      (hL.tendsto_div ha).comp hb_top
    have hC : Tendsto (fun n : ℕ ↦
        (a ^ (1 - α) / (1 - α)) *
          ((n : ℝ) * renewalQuantile μ n ^ (-α) * ℓ (renewalQuantile μ n)))
        atTop (𝓝 (a ^ (1 - α) / (1 - α))) := by
      simpa only [mul_one] using
        tendsto_const_nhds.mul hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile
    have hprod := (hA.mul hB).mul hC
    rw [one_mul, one_mul] at hprod
    obtain ⟨n₀, _, hn₀⟩ := hht.exists_one_lt_renewalQuantile
    refine hprod.congr' ((eventually_ge_atTop n₀).and
      (hab_top.eventually hL.eventually_pos) |>.mono fun n ⟨hn, hLab⟩ ↦ ?_)
    obtain ⟨h1b, hℓb, _⟩ := hn₀ n hn
    have hb_pos : 0 < renewalQuantile μ n := zero_lt_one.trans h1b
    dsimp only [Function.comp_apply]
    rw [show (-α + 1 : ℝ) = 1 - α by ring, Real.mul_rpow ha.le hb_pos.le,
      hht.eq_tailFactor_of_one_le h1b.le]
    have ha_pow : a ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hb_pow : renewalQuantile μ n ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
    have htfb : tailFactor μ α (renewalQuantile μ n) ≠ 0 :=
      (hht.eq_tailFactor_of_one_le h1b.le) ▸ hℓb.ne'
    have hb_pow_div : renewalQuantile μ n ^ (-α) / renewalQuantile μ n ^ (1 - α) =
        (renewalQuantile μ n)⁻¹ := by
      rw [← Real.rpow_sub hb_pos, show -α - (1 - α) = -1 by ring, Real.rpow_neg_one]
    calc ((∫ t in T..(a * renewalQuantile μ n), f t) /
            (a ^ (1 - α) * renewalQuantile μ n ^ (1 - α) *
              tailFactor μ α (a * renewalQuantile μ n) / (1 - α)) *
          (tailFactor μ α (a * renewalQuantile μ n) / tailFactor μ α (renewalQuantile μ n))) *
          ((a ^ (1 - α) / (1 - α)) *
            ((n : ℝ) * renewalQuantile μ n ^ (-α) * tailFactor μ α (renewalQuantile μ n)))
        = ((∫ t in T..(a * renewalQuantile μ n), f t) * (n : ℝ)) *
            (renewalQuantile μ n ^ (-α) / renewalQuantile μ n ^ (1 - α)) := by
          field_simp [ha_pow, hb_pow, hLab.ne', htfb, h1mα.ne',
            (Real.rpow_pos_of_pos hb_pos (-α)).ne']
      _ = ((n : ℝ) / renewalQuantile μ n) * ∫ t in T..(a * renewalQuantile μ n), f t := by
          rw [hb_pow_div, div_eq_mul_inv]; ring
  have hsum : Tendsto (fun n : ℕ ↦
      ((n : ℝ) / renewalQuantile μ n) * (T₁ + ∫ t in T..(a * renewalQuantile μ n), f t))
      atTop (𝓝 (a ^ (1 - α) / (1 - α))) := by
    simpa only [mul_add, zero_add] using hterm1.add hterm2
  have hlt_lim : a ^ (1 - α) / (1 - α) < (2 / (1 - α)) * a ^ (1 - α) := by
    have hpos : 0 < a ^ (1 - α) / (1 - α) := div_pos (Real.rpow_pos_of_pos ha _) h1mα
    nlinarith [show (2 / (1 - α)) * a ^ (1 - α) = 2 * (a ^ (1 - α) / (1 - α)) by ring]
  obtain ⟨n₀, hn₀2, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  filter_upwards [eventually_ge_atTop n₀, hab_top.eventually (eventually_ge_atTop T₁),
    hsum.eventually (gt_mem_nhds hlt_lim)] with n hn hT₁u hbd
  have h1b := (hn₀ n hn).1
  have hb_pos : 0 < renewalQuantile μ n := zero_lt_one.trans h1b
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_two (hn₀2.trans hn)
  have hpt : ∀ x : ℝ,
      ENNReal.ofReal
        (if x / renewalQuantile μ n ≤ a then max (x / renewalQuantile μ n) 0 else 0) ≤
        Set.indicator (Set.Ioc (0 : ℝ) (a * renewalQuantile μ n))
          (fun y ↦ ENNReal.ofReal (y / renewalQuantile μ n)) x := fun x ↦ by
    rw [Set.indicator_apply]
    split_ifs with hle hmem hmem
    · rw [max_eq_left (div_nonneg hmem.1.le hb_pos.le)]
    · rcases le_or_gt x 0 with hx0 | hx0
      · have hdiv0 : x / renewalQuantile μ n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 hb_pos.le
        simp [max_eq_right hdiv0]
      · exact absurd ⟨hx0, (div_le_iff₀ hb_pos).mp hle⟩ hmem
    · simp
    · simp
  have hreal_bd : (renewalQuantile μ n)⁻¹ * (T₁ + ∫ t in T..(a * renewalQuantile μ n), f t) ≤
      (2 / (1 - α)) * a ^ (1 - α) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hrew : (renewalQuantile μ n)⁻¹ * (T₁ + ∫ t in T..(a * renewalQuantile μ n), f t) *
        (n : ℝ) =
        ((n : ℝ) / renewalQuantile μ n) * (T₁ + ∫ t in T..(a * renewalQuantile μ n), f t) := by
      rw [div_eq_mul_inv]; ring
    linarith [hrew, hbd]
  calc (∫⁻ x : ℝ, ENNReal.ofReal
          (if x / renewalQuantile μ n ≤ a then max (x / renewalQuantile μ n) 0 else 0) ∂μ)
      ≤ ∫⁻ x : ℝ, Set.indicator (Set.Ioc (0 : ℝ) (a * renewalQuantile μ n))
          (fun y ↦ ENNReal.ofReal (y / renewalQuantile μ n)) x ∂μ := lintegral_mono hpt
    _ = ∫⁻ x in Set.Ioc (0 : ℝ) (a * renewalQuantile μ n),
          ENNReal.ofReal (x / renewalQuantile μ n) ∂μ := lintegral_indicator measurableSet_Ioc _
    _ = ∫⁻ x in Set.Ioc (0 : ℝ) (a * renewalQuantile μ n),
          ENNReal.ofReal (renewalQuantile μ n)⁻¹ * ENNReal.ofReal x ∂μ :=
        setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
          rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (inv_nonneg.mpr hb_pos.le)]
    _ = ENNReal.ofReal (renewalQuantile μ n)⁻¹ *
          ∫⁻ x in Set.Ioc (0 : ℝ) (a * renewalQuantile μ n), ENNReal.ofReal x ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (renewalQuantile μ n)⁻¹ *
          ∫⁻ t in Set.Ioc (0 : ℝ) (a * renewalQuantile μ n), μ (Set.Ioi t) ∂volume :=
        mul_le_mul_of_nonneg_left setLIntegral_Ioc_ofReal_le zero_le
    _ ≤ ENNReal.ofReal (renewalQuantile μ n)⁻¹ *
          ENNReal.ofReal (T₁ + ∫ t in T..(a * renewalQuantile μ n), f t) :=
        mul_le_mul_of_nonneg_left
          (setLIntegral_Ioi_le_of_hasHeavyTail hht hT_pos h1T₁ hTT₁ hT₁u hloc) zero_le
    _ = ENNReal.ofReal
          ((renewalQuantile μ n)⁻¹ * (T₁ + ∫ t in T..(a * renewalQuantile μ n), f t)) :=
        (ENNReal.ofReal_mul (inv_nonneg.mpr hb_pos.le)).symm
    _ ≤ ENNReal.ofReal ((2 / (1 - α)) * a ^ (1 - α) / (n : ℝ)) :=
        ENNReal.ofReal_le_ofReal hreal_bd

/-- Random-variable version of `eventually_lintegral_div_renewalQuantile_indicator_le`. -/
theorem HasHeavyTail.eventually_lintegral_rv_div_renewalQuantile_indicator_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ}
    (hX : HasLaw X μ P) {α : ℝ} {ℓ : ℝ → ℝ}
    (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      (∫⁻ ω : Ω, ENNReal.ofReal
        (if X ω / renewalQuantile μ n ≤ a then max (X ω / renewalQuantile μ n) 0 else 0) ∂P) ≤
        ENNReal.ofReal ((2 / (1 - α)) * a ^ (1 - α) / (n : ℝ)) := by
  refine (hht.eventually_lintegral_div_renewalQuantile_indicator_le hα1 ha).mono fun n hn ↦ ?_
  have hmeas_g : Measurable (fun x : ℝ ↦ ENNReal.ofReal
      (if x / renewalQuantile μ n ≤ a then max (x / renewalQuantile μ n) 0 else 0)) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite ((measurable_id.div_const _) measurableSet_Iic)
        ((measurable_id.div_const _).max measurable_const) measurable_const)
  have hmap := lintegral_map' hmeas_g.aemeasurable hX.aemeasurable
  rw [hX.map_eq] at hmap
  exact hmap.symm.trans_le hn

end SubGaussianTruncatedMoments

end Papers.arxiv_2409_09498

end
