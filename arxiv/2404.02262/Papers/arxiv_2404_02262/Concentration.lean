module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation

/-!
# Concentration, Ball-Volume, and Besicovitch Differentiation (`arXiv:2404.02262v1`)

This module develops the multiplicative Chernoff deviation bounds, unit-tilt MGF upper-tail
inequality, Euclidean closed-ball volume scaling, Besicovitch Radon-measure differentiation, and
admissible radius schedules used in Sections 2 and 3 of Ghurumuruhan Ganesan, *Classification and
Regression Error Bounds for Inhomogenous Data With Applications to Wireless Networks*
(`arXiv:2404.02262v1`).

## Main declarations

- `measureReal_abs_sum_sub_ge_le_two_mul_exp_of_iIndepFun`,
  `integral_exp_sum_le_exp_mul_of_iIndepFun`,
  `measureReal_sum_ge_two_mul_le_exp_neg_of_iIndepFun`: two-sided `[0, 1]` multiplicative Chernoff
  inequality and unit-tilt exponential moment upper-tail bound.
- `unitBallVolume`, `unitBallVolume_pos`, `volume_real_closedBall`: Euclidean unit-ball volume
  and closed-ball Lebesgue scaling.
- `ae_besicovitch_closedBall_differentiation`: almost-everywhere ball positivity, Besicovitch
  average differentiation, Radon–Nikodym ratio convergence, and polynomial ball-mass lower bounds
  on `EuclideanSpace ℝ (Fin d)`.
- `IsAdmissibleRadiusSeq`, `IsAdmissibleRadiusSeq.eventually_exp_neg_mul_le_inv_sq`,
  `IsAdmissibleRadiusSeq.summable_exp_neg_mul`, `canonicalRadiusSeq`,
  `isAdmissibleRadiusSeq_canonicalRadiusSeq`: shrinking super-logarithmic radius schedules and
  Borel–Cantelli exponential summability.

## Source correspondence

- `main.tex` (`arXiv:2404.02262v1`):
  - Section 2, `π_d` closed-ball volume scaling: `unitBallVolume`, `volume_real_closedBall`.
  - Section 3, Eq. (3.9): `IsAdmissibleRadiusSeq`,
    `IsAdmissibleRadiusSeq.eventually_exp_neg_mul_le_inv_sq`,
    `IsAdmissibleRadiusSeq.summable_exp_neg_mul`, `canonicalRadiusSeq`,
    `isAdmissibleRadiusSeq_canonicalRadiusSeq`.
  - Section 3, Eq. (3.11) and unit-tilt Chernoff bound:
    `measureReal_abs_sum_sub_ge_le_two_mul_exp_of_iIndepFun`,
    `integral_exp_sum_le_exp_mul_of_iIndepFun`,
    `measureReal_sum_ge_two_mul_le_exp_neg_of_iIndepFun`.
  - Section 3, Eq. (3.13): `ae_besicovitch_closedBall_differentiation`.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Two-sided `[0, 1]` multiplicative Chernoff bound and unit-tilt MGF bound -/

section MultiplicativeChernoff

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : ι → Ω → ℝ}

/-- **Two-sided `[0, 1]` multiplicative Chernoff deviation bound**: for mutually independent
random variables `(Z i)` on `(Ω, P)` with `Z i ω ∈ [0, 1]` a.e. for all `i ∈ s` and every `γ
∈ [0, 1]`, letting `θ = ∑ i ∈ s, ∫ ω, Z i ω ∂P`, `P.real {ω | γ * θ ≤ |∑ i ∈ s, Z i ω - θ|}
≤ 2 * exp (-(γ ^ 2 / 4) * θ)`. -/
theorem measureReal_abs_sum_sub_ge_le_two_mul_exp_of_iIndepFun (h_indep : iIndepFun Z P)
    {s : Finset ι} {γ : ℝ} (hZ : ∀ i ∈ s, AEMeasurable (Z i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | γ * (∑ i ∈ s, ∫ ω, Z i ω ∂P) ≤
        |(∑ i ∈ s, Z i ω) - (∑ i ∈ s, ∫ ω, Z i ω ∂P)|} ≤
      2 * Real.exp (-(γ ^ 2 / 4) * (∑ i ∈ s, ∫ ω, Z i ω ∂P)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set θ : ℝ := ∑ i ∈ s, ∫ ω, Z i ω ∂P
  have hθ : 0 ≤ θ :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hsub : {ω | γ * θ ≤ |(∑ i ∈ s, Z i ω) - θ|} ⊆
      {ω | (1 + γ) * θ ≤ ∑ i ∈ s, Z i ω} ∪ {ω | ∑ i ∈ s, Z i ω ≤ (1 - γ) * θ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · left; linarith
    · right; linarith
  have hup : P.real {ω | (1 + γ) * θ ≤ ∑ i ∈ s, Z i ω} ≤ Real.exp (-(γ ^ 2 / 4) * θ) := by
    refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hZ h01 hγ.1 hγ.2).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hpow : 0 ≤ γ ^ 2 := sq_nonneg γ
    nlinarith
  have hlow : P.real {ω | ∑ i ∈ s, Z i ω ≤ (1 - γ) * θ} ≤ Real.exp (-(γ ^ 2 / 4) * θ) := by
    refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp hZ h01 hγ.1).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hpow : 0 ≤ γ ^ 2 := sq_nonneg γ
    nlinarith
  calc
    P.real {ω | γ * θ ≤ |(∑ i ∈ s, Z i ω) - θ|}
      ≤ P.real ({ω | (1 + γ) * θ ≤ ∑ i ∈ s, Z i ω} ∪ {ω | ∑ i ∈ s, Z i ω ≤ (1 - γ) * θ}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (1 + γ) * θ ≤ ∑ i ∈ s, Z i ω} +
          P.real {ω | ∑ i ∈ s, Z i ω ≤ (1 - γ) * θ} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(γ ^ 2 / 4) * θ) + Real.exp (-(γ ^ 2 / 4) * θ) := add_le_add hup hlow
    _ = 2 * Real.exp (-(γ ^ 2 / 4) * θ) := (two_mul _).symm

/-- **Unit-tilt exponential moment bound for independent `[0, 1]` sums**: if `(Z i)` is mutually
independent on `(Ω, P)` with `Z i ω ∈ [0, 1]` a.e. for all `i ∈ s`, then
`∫ ω, exp (∑ i ∈ s, Z i ω) ∂P ≤ exp ((exp 1 - 1) * ∑ i ∈ s, ∫ ω, Z i ω ∂P)`. -/
theorem integral_exp_sum_le_exp_mul_of_iIndepFun (h_indep : iIndepFun Z P) {s : Finset ι}
    (hZ : ∀ i ∈ s, AEMeasurable (Z i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, Real.exp (∑ i ∈ s, Z i ω) ∂P) ≤
      Real.exp ((Real.exp 1 - 1) * (∑ i ∈ s, ∫ ω, Z i ω ∂P)) := by
  have hmgf := h_indep.mgf_sum_le_exp_mul_exp_sub_one hZ h01 1
  simpa [mgf, one_mul, mul_comm] using hmgf

/-- **Unit-tilt Chernoff upper-tail bound**: if `(Z i)` is mutually independent on `(Ω, P)` with
`Z i ω ∈ [0, 1]` a.e. for all `i ∈ s`, and `(exp 1 - 1) * (∑ i ∈ s, ∫ ω, Z i ω ∂P) ≤ τ`, then
`P.real {ω | 2 * τ ≤ ∑ i ∈ s, Z i ω} ≤ exp (-τ)`. -/
theorem measureReal_sum_ge_two_mul_le_exp_neg_of_iIndepFun (h_indep : iIndepFun Z P)
    {s : Finset ι} {τ : ℝ} (hZ : ∀ i ∈ s, AEMeasurable (Z i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hτ : (Real.exp 1 - 1) * (∑ i ∈ s, ∫ ω, Z i ω ∂P) ≤ τ) :
    P.real {ω | 2 * τ ≤ ∑ i ∈ s, Z i ω} ≤ Real.exp (-τ) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  calc
    P.real {ω | 2 * τ ≤ ∑ i ∈ s, Z i ω}
      ≤ Real.exp (-(1 : ℝ) * (2 * τ)) * mgf (fun ω ↦ ∑ i ∈ s, Z i ω) P 1 :=
        measure_ge_le_exp_mul_mgf (2 * τ) zero_le_one
          (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hZ h01 1)
    _ ≤ Real.exp (-(1 : ℝ) * (2 * τ)) *
          Real.exp ((∑ i ∈ s, ∫ ω, Z i ω ∂P) * (Real.exp 1 - 1)) := by
        gcongr; exact h_indep.mgf_sum_le_exp_mul_exp_sub_one hZ h01 1
    _ = Real.exp (-2 * τ + (Real.exp 1 - 1) * (∑ i ∈ s, ∫ ω, Z i ω ∂P)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-τ) := Real.exp_le_exp.mpr (by linarith)

end MultiplicativeChernoff

/-! ### 2. Euclidean ball volume, Besicovitch differentiation, and admissible radius schedules -/

section EuclideanDifferentiationAndRadii

/-- The Lebesgue volume of the closed unit ball in `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1)

/-- Definitional expansion of `unitBallVolume`. -/
theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d =
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1) := by
  rfl

/-- Pointwise evaluation of `unitBallVolume d`. -/
@[simp, grind =]
theorem unitBallVolume_apply (d : ℕ) :
    unitBallVolume d =
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1) := by
  rfl

/-- The Euclidean unit-ball volume `unitBallVolume d` is strictly positive in every dimension
`d : ℕ`. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_def, measureReal_def]
  exact ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    measure_closedBall_lt_top.ne

/-- In `EuclideanSpace ℝ (Fin d)`, the real Lebesgue volume of any closed ball of radius `r ≥ 0`
equals `unitBallVolume d * r ^ d`. -/
theorem volume_real_closedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall x r) =
      unitBallVolume d * r ^ d := by
  rw [Measure.addHaar_real_closedBall' volume x hr, finrank_euclideanSpace_fin,
    unitBallVolume_def, mul_comm]

/-- **Besicovitch differentiation and polynomial ball-mass estimates for Radon probability
measures on `ℝ^d`**: for any probability measure `μ` on `EuclideanSpace ℝ (Fin d)` and any
`μ`-integrable function `h : EuclideanSpace ℝ (Fin d) → ℝ`, for `μ`-almost every `x`: 1.
every closed ball `Metric.closedBall x r` of radius `r > 0` has strictly positive
`μ`-measure; 2. the ball averages `(μ.real (Metric.closedBall x r))⁻¹ * ∫ y in
Metric.closedBall x r, h y ∂μ` converge to `h x` as `r → 0⁺`; 3. the rescaled volume ratios
`r ^ d / μ.real (Metric.closedBall x r)` converge to a finite limit `L` as `r → 0⁺`; 4.
there exist `c > 0` and `r₀ > 0` such that `c * r ^ d ≤ μ.real (Metric.closedBall x r)` for
all `r ∈ (0, r₀)`. -/
theorem ae_besicovitch_closedBall_differentiation {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Integrable h μ) :
    ∀ᵐ x ∂μ,
      (∀ r > 0, 0 < μ.real (Metric.closedBall x r)) ∧
      Tendsto (fun r : ℝ ↦
        (μ.real (Metric.closedBall x r))⁻¹ * ∫ y in Metric.closedBall x r, h y ∂μ)
        (𝓝[>] 0) (𝓝 (h x)) ∧
      (∃ L : ℝ, Tendsto (fun r : ℝ ↦ r ^ d / μ.real (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 L)) ∧
      (∃ c > 0, ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        c * r ^ d ≤ μ.real (Metric.closedBall x r)) := by
  let v := Besicovitch.vitaliFamily μ
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := MeasureTheory.volume
  have hae_pos : ∀ᵐ x ∂μ, ∀ᶠ a in v.filterAt x, 0 < μ a := v.ae_eventually_measure_pos
  have hae_avg : ∀ᵐ x ∂μ, Tendsto (fun a ↦ ⨍ y in a, h y ∂μ) (v.filterAt x) (𝓝 (h x)) :=
    v.ae_tendsto_average hh.locallyIntegrable
  have hae_rn : ∀ᵐ x ∂μ,
      Tendsto (fun r : ℝ ↦ ν (Metric.closedBall x r) / μ (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 (ν.rnDeriv μ x)) :=
    Besicovitch.ae_tendsto_rnDeriv ν μ
  have hae_fin : ∀ᵐ x ∂μ, ν.rnDeriv μ x < ⊤ := Measure.rnDeriv_lt_top ν μ
  filter_upwards [hae_pos, hae_avg, hae_rn, hae_fin] with x hpos havg hrn hfin
  have hpos_all : ∀ r > 0, 0 < μ.real (Metric.closedBall x r) := by
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < μ (Metric.closedBall x r) :=
      hpos.filter_mono (Besicovitch.tendsto_filterAt μ x)
    obtain ⟨δ, hδ, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    intro r hr
    let r' : ℝ := min r (δ / 2)
    have hr'_mem : r' ∈ Set.Ioo 0 δ :=
      ⟨lt_min hr (half_pos hδ), lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)⟩
    have hμ_pos : 0 < μ (Metric.closedBall x r) :=
      lt_of_lt_of_le (hδ_sub hr'_mem)
        (measure_mono (closedBall_subset_closedBall (min_le_left _ _)))
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)
  have havg_ball :
      Tendsto (fun r : ℝ ↦
        (μ.real (Metric.closedBall x r))⁻¹ * ∫ y in Metric.closedBall x r, h y ∂μ)
        (𝓝[>] 0) (𝓝 (h x)) := by
    have hcomp := havg.comp (Besicovitch.tendsto_filterAt μ x)
    refine hcomp.congr fun r ↦ ?_
    simp [Function.comp_apply, setAverage_eq, smul_eq_mul]
  let L : ℝ := (unitBallVolume d)⁻¹ * (ν.rnDeriv μ x).toReal
  have hratio_lim :
      Tendsto (fun r : ℝ ↦ r ^ d / μ.real (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 L) := by
    have htoReal :
        Tendsto (fun r : ℝ ↦ (ν (Metric.closedBall x r) / μ (Metric.closedBall x r)).toReal)
          (𝓝[>] 0) (𝓝 (ν.rnDeriv μ x).toReal) :=
      (ENNReal.tendsto_toReal hfin.ne).comp hrn
    have hmul := htoReal.const_mul (unitBallVolume d)⁻¹
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [ENNReal.toReal_div, ← measureReal_def]
    rw [volume_real_closedBall x hr.le]
    have hπ : unitBallVolume d ≠ 0 := (unitBallVolume_pos d).ne'
    field_simp [hπ]
  have hlower :
      ∃ c > 0, ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, c * r ^ d ≤ μ.real (Metric.closedBall x r) := by
    have hL_nn : 0 ≤ L :=
      mul_nonneg (inv_nonneg.mpr (unitBallVolume_pos d).le) ENNReal.toReal_nonneg
    have hL1_pos : 0 < L + 1 := by linarith
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ d / μ.real (Metric.closedBall x r) < L + 1 :=
      (tendsto_order.mp hratio_lim).2 (L + 1) (by linarith)
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    refine ⟨(L + 1)⁻¹, inv_pos.mpr hL1_pos, r₀, hr₀, fun r hr ↦ ?_⟩
    have hμr_pos : 0 < μ.real (Metric.closedBall x r) := hpos_all r hr.1
    have hlt : r ^ d < (L + 1) * μ.real (Metric.closedBall x r) := by
      have h1 := (div_lt_iff₀ hμr_pos).mp (hr₀_sub hr)
      linarith
    rw [inv_mul_le_iff₀ hL1_pos]
    exact hlt.le
  exact ⟨hpos_all, havg_ball, ⟨L, hratio_lim⟩, hlower⟩

/-- **Admissible radius schedule**: a radius sequence `r : ℕ → ℝ` is admissible in dimension `d`
if `r n > 0` for all `n`, `r n → 0`, and `(n : ℝ) * (r n) ^ d / log n → ∞` as `n → ∞`. -/
@[nolint defsWithUnderscore]
def IsAdmissibleRadiusSeq (d : ℕ) (r : ℕ → ℝ) : Prop :=
  (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log (n : ℝ)) atTop atTop

/-- Definitional expansion of `IsAdmissibleRadiusSeq`. -/
theorem isAdmissibleRadiusSeq_def (d : ℕ) (r : ℕ → ℝ) :
    IsAdmissibleRadiusSeq d r =
      ((∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log (n : ℝ)) atTop atTop) := by
  rfl

/-- Logical equivalence unfolding `IsAdmissibleRadiusSeq`. -/
theorem isAdmissibleRadiusSeq_iff {d : ℕ} {r : ℕ → ℝ} :
    IsAdmissibleRadiusSeq d r ↔
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log (n : ℝ)) atTop atTop :=
  Iff.rfl

/-- Pointwise positivity of an admissible radius sequence. -/
theorem IsAdmissibleRadiusSeq.pos {d : ℕ} {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) (n : ℕ) :
    0 < r n := hr.1 n

/-- Vanishing-radius projection `r n → 0` for an admissible radius sequence. -/
theorem IsAdmissibleRadiusSeq.tendsto_zero {d : ℕ} {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    Tendsto r atTop (𝓝 0) := hr.2.1

/-- Super-logarithmic divergence `(n : ℝ) * (r n) ^ d / log n → ∞` for an admissible radius
sequence. -/
theorem IsAdmissibleRadiusSeq.tendsto_mul_pow_div_log_atTop {d : ℕ} {r : ℕ → ℝ}
    (hr : IsAdmissibleRadiusSeq d r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log (n : ℝ)) atTop atTop := hr.2.2

/-- For any admissible radius sequence `r` in dimension `d` and any constant `c > 0`, eventually
`exp (-c * n * (r n) ^ d) ≤ 1 / (n : ℝ) ^ 2`. -/
theorem IsAdmissibleRadiusSeq.eventually_exp_neg_mul_le_inv_sq {d : ℕ} {r : ℕ → ℝ}
    (hr : IsAdmissibleRadiusSeq d r) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-c * (n : ℝ) * (r n) ^ d) ≤ 1 / (n : ℝ) ^ 2 := by
  filter_upwards [hr.tendsto_mul_pow_div_log_atTop.eventually_ge_atTop (2 / c),
    eventually_ge_atTop 2] with n hratio hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hmul1 : 2 / c * Real.log (n : ℝ) ≤ (n : ℝ) * (r n) ^ d := (le_div_iff₀ hlog_pos).mp hratio
  have hmul2 : 2 * Real.log (n : ℝ) ≤ c * (n : ℝ) * (r n) ^ d := by
    have hstep := mul_le_mul_of_nonneg_left hmul1 hc.le
    have hcancel : c * (2 / c * Real.log (n : ℝ)) = 2 * Real.log (n : ℝ) := by field_simp [hc.ne']
    linarith
  have hlog_sq : Real.log ((n : ℝ) ^ 2) = 2 * Real.log (n : ℝ) := by simp [Real.log_pow]
  calc
    Real.exp (-c * (n : ℝ) * (r n) ^ d)
      ≤ Real.exp (-Real.log ((n : ℝ) ^ 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / (n : ℝ) ^ 2 := by rw [Real.exp_neg, Real.exp_log (sq_pos_of_pos hn_pos), one_div]

/-- **Borel–Cantelli exponential summability for admissible radius schedules**: if
`IsAdmissibleRadiusSeq d r` holds, then `n ↦ exp (-c * n * (r n) ^ d)` is summable for every
`c > 0`. -/
theorem IsAdmissibleRadiusSeq.summable_exp_neg_mul {d : ℕ} {r : ℕ → ℝ}
    (hr : IsAdmissibleRadiusSeq d r) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) * (r n) ^ d)) := by
  refine Summable.of_norm_bounded_eventually_nat (Real.summable_one_div_nat_pow.mpr one_lt_two) ?_
  filter_upwards [hr.eventually_exp_neg_mul_le_inv_sq hc] with n hn
  rwa [Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Canonical witness radius schedule `r n = (n + 2) ^ (-1 / (2 * d))`. -/
@[nolint defsWithUnderscore]
noncomputable def canonicalRadiusSeq (d : ℕ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 2) ^ (-(1 : ℝ) / (2 * (d : ℝ)))

/-- Function-level definitional expansion of `canonicalRadiusSeq`. -/
theorem canonicalRadiusSeq_def (d : ℕ) :
    canonicalRadiusSeq d = fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-(1 : ℝ) / (2 * (d : ℝ))) := by rfl

/-- Pointwise evaluation of `canonicalRadiusSeq d n`. -/
@[simp, grind =]
theorem canonicalRadiusSeq_apply (d : ℕ) (n : ℕ) :
    canonicalRadiusSeq d n = ((n : ℝ) + 2) ^ (-(1 : ℝ) / (2 * (d : ℝ))) := by rfl

/-- For every dimension `d > 0`, `canonicalRadiusSeq d` satisfies `IsAdmissibleRadiusSeq d`. -/
theorem isAdmissibleRadiusSeq_canonicalRadiusSeq {d : ℕ} (hd : 0 < d) :
    IsAdmissibleRadiusSeq d (canonicalRadiusSeq d) := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hbase_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨fun n ↦ ?_, ?_, ?_⟩
  · rw [canonicalRadiusSeq_apply]
    exact Real.rpow_pos_of_pos (by positivity) _
  · have hexp_neg : -(1 : ℝ) / (2 * (d : ℝ)) < 0 :=
      div_neg_of_neg_of_pos neg_one_lt_zero (by positivity)
    exact (tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp hbase_tendsto |>.congr fun n ↦ by
      simp [canonicalRadiusSeq_apply, neg_div]
  · have hu_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (1 / 4 : ℝ) / 8) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hbase_tendsto).atTop_div_const
        (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hu_tendsto
    filter_upwards [eventually_ge_atTop 2] with n hn2
    let u : ℝ := ((n : ℝ) + 2) ^ (1 / 4 : ℝ)
    have hnp2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hnp2 _
    have hu4 : u ^ 4 = (n : ℝ) + 2 := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnp2.le]
      norm_num
    have hpow_d : (canonicalRadiusSeq d n) ^ d = (u ^ 2)⁻¹ := by
      rw [canonicalRadiusSeq_apply, ← Real.rpow_natCast, ← Real.rpow_mul hnp2.le]
      have hexp : -(1 : ℝ) / (2 * (d : ℝ)) * (d : ℝ) = -(1 / 2 : ℝ) := by
        field_simp [hd_real.ne']
      rw [hexp, Real.rpow_neg hnp2.le]
      congr 1
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnp2.le]
      norm_num
    have hn_ge : u ^ 4 / 2 ≤ (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
    have hlog_le : Real.log (n : ℝ) ≤ 4 * u := by
      have h1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log ((n : ℝ) + 2) = 4 * Real.log u := by
        rw [← hu4, Real.log_pow]
        ring
      have h3 : Real.log u ≤ u :=
        (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
      linarith
    rw [hpow_d]
    calc
      u / 8 = (u ^ 4 / 2) * (u ^ 2)⁻¹ / (4 * u) := by
        field_simp [hu_pos.ne']
        ring
      _ ≤ (n : ℝ) * (u ^ 2)⁻¹ / Real.log (n : ℝ) := by
        refine div_le_div₀ (by positivity) ?_ hlog_pos hlog_le
        exact mul_le_mul_of_nonneg_right hn_ge (by positivity)

end EuclideanDifferentiationAndRadii

end Papers.arxiv_2404_02262
