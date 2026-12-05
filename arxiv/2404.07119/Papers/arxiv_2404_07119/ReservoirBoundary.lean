module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Margarita Kostré,
   "Open reaction-diffusion systems: bridging probabilistic theory and simulations across
   scales", arXiv:2404.07119 (v1), https://arxiv.org/abs/2404.07119, DOI:
   https://doi.org/10.1088/1751-8121/adc520. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Reservoir Boundary-Layer Rates, Tent Dirac Deltas, and 1D Steady-State Limit

Formalizes Section 3 (`sec:openbnd`) of del Razo and Kostré (`arXiv:2404.07119v1`):
1. Discrete reservoir boundary-layer out/in rates (`eq:lout_discrete`, `eq:lin_discrete`,
   `eq:generalRates`) and their integrals over `(R - Δx, R)`.
2. Piecewise-linear tent Dirac delta `δ_ε` and derivative `δ'_ε` (`eq:discretedeltas`), unit
   mass, integration by parts, weak convergence to `δ_0` and `δ_0'`, and agreement with
   `discreteOutRate` / `discreteInRate` on `(0, R) \ {R - Δx}` (`eq:lout_cont`, `eq:lin_cont`).
3. Closed-form steady-state 1D boundary-layer profile solving `c'' = 0` on `(0, R - ε)` and
   `D c'' = (D / ε^2) (c - c_R)` on `(R - ε, R)` with `c(0) = c_0`, `C¹` junction matching at
   `R - ε`, reflective boundary `c'(R) = 0`, and uniform `ε → 0⁺` convergence on `[0, R]` to
   `c_0 + ((c_R - c_0) / R) x`, in particular `c(R) → c_R`.

## Main declarations

- `discreteOutRate`, `discreteInRate`, `generalOutRate`, `generalInRate`
- `tentDelta`, `tentDeltaDeriv`, `integral_tentDelta_eq_one`, `tendsto_integral_tentDelta_mul`,
  `integral_tentDeltaDeriv_mul_eq`, `tendsto_integral_tentDeltaDeriv_mul`,
  `tentDeltaDeriv_eq_discreteOutRate_on_Ioo`, `tentDeltaDeriv_eq_discreteInRate_on_Ioo`
- `boundarySlope1D`, `boundaryLayerProfile1D`, `boundaryLayerDeriv1D`,
  `boundaryLayerProfile1D_hasDerivAt_junction`, `boundaryLayerProfile1D_deriv_R_eq_zero`,
  `boundaryLayerProfile1D_ode_interior`, `boundaryLayerProfile1D_ode_layer`,
  `boundaryLayerProfile1D_steady_ode`, `tendsto_boundaryLayerProfile1D_at_R`,
  `tendsto_boundaryLayerProfile1D`, `tendstoUniformlyOn_boundaryLayerProfile1D`

## Source correspondence

- `CDME_opensystems.tex`, Section 3 (`sec:openbnd`), Equations `eq:lout_discrete`, `eq:lout_cont`,
  `eq:discretedeltas`, `eq:lin_discrete`, `eq:lin_cont`, `eq:generalRates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07119

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Discrete Reservoir Boundary-Layer Rates -/

/-- Discrete particle exit rate from `[R - Δx, R]` to the reservoir (`eq:lout_discrete`). -/
noncomputable def discreteOutRate (D Δx R x : ℝ) : ℝ :=
  if R - Δx ≤ x ∧ x ≤ R then D / Δx ^ 2 else 0

theorem discreteOutRate_def (D Δx R : ℝ) :
    discreteOutRate D Δx R = fun x ↦ if R - Δx ≤ x ∧ x ≤ R then D / Δx ^ 2 else 0 := by
  unfold discreteOutRate; rfl

@[simp]
theorem discreteOutRate_apply (D Δx R x : ℝ) :
    discreteOutRate D Δx R x = if R - Δx ≤ x ∧ x ≤ R then D / Δx ^ 2 else 0 := by
  unfold discreteOutRate; rfl

/-- Equivalence between `discreteOutRate` and the indicator of `Set.Icc (R - Δx) R`. -/
theorem discreteOutRate_eq_indicator (D Δx R x : ℝ) :
    discreteOutRate D Δx R x = (Icc (R - Δx) R).indicator (fun _ ↦ D / Δx ^ 2) x := by
  simp only [discreteOutRate_apply, indicator, mem_Icc]

/-- Nonnegativity of `discreteOutRate` for `0 ≤ D`. -/
theorem discreteOutRate_nonneg {D Δx R x : ℝ} (hD : 0 ≤ D) :
    0 ≤ discreteOutRate D Δx R x := by rw [discreteOutRate_apply]; split_ifs <;> positivity

/-- Discrete particle entry rate from a reservoir of concentration `cR` (`eq:lin_discrete`). -/
noncomputable def discreteInRate (cR D Δx R x : ℝ) : ℝ :=
  cR * discreteOutRate D Δx R x

theorem discreteInRate_def (cR D Δx R : ℝ) :
    discreteInRate cR D Δx R = fun x ↦ cR * discreteOutRate D Δx R x := by
  unfold discreteInRate; rfl

@[simp]
theorem discreteInRate_apply (cR D Δx R x : ℝ) :
    discreteInRate cR D Δx R x = cR * discreteOutRate D Δx R x := by
  unfold discreteInRate; rfl

/-- Nonnegativity of `discreteInRate` for `0 ≤ cR` and `0 ≤ D`. -/
theorem discreteInRate_nonneg {cR D Δx R x : ℝ} (hcR : 0 ≤ cR) (hD : 0 ≤ D) :
    0 ≤ discreteInRate cR D Δx R x := mul_nonneg hcR (discreteOutRate_nonneg hD)

/-- Volume-normalized sum over `nR = Δx * cR` mirrored reservoir particles (`eq:lin_discrete`). -/
theorem discreteInRate_eq_mirrored_sum {cR D Δx R x : ℝ} {nR : ℕ}
    (hΔx : Δx ≠ 0) (hnR : (nR : ℝ) = Δx * cR) :
    (1 / Δx) * ∑ _ : Fin nR, discreteOutRate D Δx R x = discreteInRate cR D Δx R x := by
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hnR, discreteInRate_apply]
  field_simp [hΔx]

/-- General jump-rate outgoing boundary coupling on `Ω` (`eq:generalRates`). -/
noncomputable def generalOutRate (γOut : ℝ) (Ω : Set ℝ) (x : ℝ) : ℝ :=
  Ω.indicator (fun _ ↦ γOut) x

theorem generalOutRate_def (γOut : ℝ) (Ω : Set ℝ) :
    generalOutRate γOut Ω = Ω.indicator (fun _ ↦ γOut) := by unfold generalOutRate; rfl

@[simp]
theorem generalOutRate_apply (γOut : ℝ) (Ω : Set ℝ) (x : ℝ) :
    generalOutRate γOut Ω x = Ω.indicator (fun _ ↦ γOut) x := by unfold generalOutRate; rfl

/-- Nonnegativity of `generalOutRate` for `0 ≤ γOut`. -/
theorem generalOutRate_nonneg {γOut : ℝ} {Ω : Set ℝ} {x : ℝ} (hγ : 0 ≤ γOut) :
    0 ≤ generalOutRate γOut Ω x := by
  rw [generalOutRate_apply]; exact indicator_nonneg (fun _ _ ↦ hγ) x

/-- `discreteOutRate` matches `generalOutRate` with `γOut = D / Δx^2` and `Ω = [R - Δx, R]`. -/
theorem discreteOutRate_eq_generalOutRate (D Δx R x : ℝ) :
    discreteOutRate D Δx R x = generalOutRate (D / Δx ^ 2) (Icc (R - Δx) R) x := by
  rw [discreteOutRate_eq_indicator, generalOutRate_apply]

/-- General jump-rate incoming boundary coupling on `Ω` (`eq:generalRates`). -/
noncomputable def generalInRate (γIn cR : ℝ) (Ω : Set ℝ) (x : ℝ) : ℝ :=
  Ω.indicator (fun _ ↦ γIn * cR) x

theorem generalInRate_def (γIn cR : ℝ) (Ω : Set ℝ) :
    generalInRate γIn cR Ω = Ω.indicator (fun _ ↦ γIn * cR) := by unfold generalInRate; rfl

@[simp]
theorem generalInRate_apply (γIn cR : ℝ) (Ω : Set ℝ) (x : ℝ) :
    generalInRate γIn cR Ω x = Ω.indicator (fun _ ↦ γIn * cR) x := by unfold generalInRate; rfl

/-- Nonnegativity of `generalInRate` for `0 ≤ γIn` and `0 ≤ cR`. -/
theorem generalInRate_nonneg {γIn cR : ℝ} {Ω : Set ℝ} {x : ℝ} (hγ : 0 ≤ γIn) (hcR : 0 ≤ cR) :
    0 ≤ generalInRate γIn cR Ω x := by
  rw [generalInRate_apply]; exact indicator_nonneg (fun _ _ ↦ mul_nonneg hγ hcR) x

/-- `discreteInRate` matches `generalInRate` with `γIn = D / Δx^2` and `Ω = [R - Δx, R]`. -/
theorem discreteInRate_eq_generalInRate (cR D Δx R x : ℝ) :
    discreteInRate cR D Δx R x = generalInRate (D / Δx ^ 2) cR (Icc (R - Δx) R) x := by
  rw [discreteInRate_apply, discreteOutRate_eq_indicator, generalInRate_apply]
  by_cases hx : x ∈ Icc (R - Δx) R <;> simp [hx, mul_comm]

/-- Interval integral of `discreteOutRate` over `(R - Δx)..R` equals `D / Δx`. -/
theorem intervalIntegral_discreteOutRate {D Δx R : ℝ} (hΔx : 0 < Δx) :
    ∫ x in (R - Δx)..R, discreteOutRate D Δx R x = D / Δx := by
  have hcongr : EqOn (discreteOutRate D Δx R) (fun _ ↦ D / Δx ^ 2) (uIcc (R - Δx) R) := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [discreteOutRate_apply, ite_eq_left (mem_Icc.mp hx)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hΔx.ne']; ring

/-- Global integral of `discreteOutRate` over `ℝ` equals `D / Δx`. -/
theorem integral_discreteOutRate {D Δx R : ℝ} (hΔx : 0 < Δx) :
    ∫ x : ℝ, discreteOutRate D Δx R x = D / Δx := by
  have hsupp : ∀ x, x ∉ Icc (R - Δx) R → discreteOutRate D Δx R x = 0 := fun x hx ↦ by
    rw [discreteOutRate_apply, ite_eq_right]; simpa [mem_Icc] using hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  exact intervalIntegral_discreteOutRate hΔx

/-- Interval integral of `discreteInRate` over `(R - Δx)..R` equals `cR * D / Δx`. -/
theorem intervalIntegral_discreteInRate {cR D Δx R : ℝ} (hΔx : 0 < Δx) :
    ∫ x in (R - Δx)..R, discreteInRate cR D Δx R x = cR * D / Δx := by
  simp only [discreteInRate_def]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_discreteOutRate hΔx]; ring

/-- Global integral of `discreteInRate` over `ℝ` equals `cR * D / Δx`. -/
theorem integral_discreteInRate {cR D Δx R : ℝ} (hΔx : 0 < Δx) :
    ∫ x : ℝ, discreteInRate cR D Δx R x = cR * D / Δx := by
  simp only [discreteInRate_def]
  rw [integral_const_mul, integral_discreteOutRate hΔx]; ring

/-! ### 2. Piecewise-Linear Tent Dirac Delta and Derivative -/

/-- Piecewise-linear tent Dirac delta approximation `δ_ε` (`eq:discretedeltas`). -/
noncomputable def tentDelta (ε x : ℝ) : ℝ :=
  if |x| < ε then (ε - |x|) / ε ^ 2 else 0

theorem tentDelta_def (ε : ℝ) :
    tentDelta ε = fun x ↦ if |x| < ε then (ε - |x|) / ε ^ 2 else 0 := by unfold tentDelta; rfl

@[simp]
theorem tentDelta_apply (ε x : ℝ) :
    tentDelta ε x = if |x| < ε then (ε - |x|) / ε ^ 2 else 0 := by unfold tentDelta; rfl

/-- Algebraic positive-part representation of `tentDelta`. -/
theorem tentDelta_eq_max_div (ε x : ℝ) :
    tentDelta ε x = max 0 (ε - |x|) / ε ^ 2 := by
  rw [tentDelta_apply]; split_ifs with h
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)), zero_div]

/-- Continuity of `tentDelta ε` on `ℝ`. -/
theorem continuous_tentDelta (ε : ℝ) : Continuous (tentDelta ε) := by
  rw [show tentDelta ε = fun x ↦ max 0 (ε - |x|) / ε ^ 2 from funext (tentDelta_eq_max_div ε)]
  fun_prop

/-- Nonnegativity of `tentDelta`. -/
theorem tentDelta_nonneg (ε x : ℝ) : 0 ≤ tentDelta ε x := by
  rw [tentDelta_eq_max_div]; positivity

/-- Vanishing of `tentDelta` outside `(-ε, ε)`. -/
theorem tentDelta_eq_zero_of_abs_ge {ε x : ℝ} (hx : ε ≤ |x|) :
    tentDelta ε x = 0 := by rw [tentDelta_apply, ite_eq_right (not_lt.mpr hx)]

private theorem tentDelta_neg (ε x : ℝ) : tentDelta ε (-x) = tentDelta ε x := by
  simp only [tentDelta_apply, abs_neg]

private theorem tentDelta_eqOn_left {ε : ℝ} (hε : 0 ≤ ε) :
    EqOn (tentDelta ε) (fun x ↦ (ε + x) / ε ^ 2) (Icc (-ε) 0) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with h_eq | hlt
  · rw [← h_eq, tentDelta_eq_zero_of_abs_ge (by rw [abs_neg, abs_of_nonneg hε])]
    dsimp only; rw [add_neg_cancel, zero_div]
  · have habs : |x| < ε := by rw [abs_of_nonpos hx.2]; linarith
    rw [tentDelta_apply, ite_eq_left habs, abs_of_nonpos hx.2, sub_neg_eq_add]

private theorem tentDelta_eqOn_right {ε : ℝ} (hε : 0 ≤ ε) :
    EqOn (tentDelta ε) (fun x ↦ (ε - x) / ε ^ 2) (Icc 0 ε) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.2 with h_eq | hlt
  · rw [h_eq, tentDelta_eq_zero_of_abs_ge (by rw [abs_of_nonneg hε])]
    dsimp only; rw [sub_self, zero_div]
  · have habs : |x| < ε := by rw [abs_of_nonneg hx.1]; exact hlt
    rw [tentDelta_apply, ite_eq_left habs, abs_of_nonneg hx.1]

private theorem tentDelta_support_subset {ε : ℝ} :
    Function.support (tentDelta ε) ⊆ Ioc (-ε) ε := fun x hx ↦ by
  rw [Function.mem_support, tentDelta_apply] at hx
  by_contra hnot
  exact hx (ite_eq_right fun hlt ↦ hnot ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩)

private theorem integrable_tentDelta_mul {ε : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-ε) ε)) : Integrable (fun x ↦ tentDelta ε x * g x) := by
  have hOn := ((continuous_tentDelta ε).continuousOn.mul hg).integrableOn_Icc (μ := volume)
  refine hOn.integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_
  have habs : ε ≤ |x| := not_lt.mp fun hlt ↦ hx ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
  exact mul_eq_zero_of_left (tentDelta_eq_zero_of_abs_ge habs) _

/-- Piecewise-constant derivative `δ'_ε` of the tent Dirac delta (`eq:discretedeltas`). -/
noncomputable def tentDeltaDeriv (ε x : ℝ) : ℝ :=
  if |x| < ε then -(Real.sign x) / ε ^ 2 else 0

theorem tentDeltaDeriv_def (ε : ℝ) :
    tentDeltaDeriv ε = fun x ↦ if |x| < ε then -(Real.sign x) / ε ^ 2 else 0 := by
  unfold tentDeltaDeriv; rfl

@[simp]
theorem tentDeltaDeriv_apply (ε x : ℝ) :
    tentDeltaDeriv ε x = if |x| < ε then -(Real.sign x) / ε ^ 2 else 0 := by
  unfold tentDeltaDeriv; rfl

/-- Vanishing of `tentDeltaDeriv` outside `(-ε, ε)`. -/
theorem tentDeltaDeriv_eq_zero_of_abs_ge {ε x : ℝ} (hx : ε ≤ |x|) :
    tentDeltaDeriv ε x = 0 := by rw [tentDeltaDeriv_apply, ite_eq_right (not_lt.mpr hx)]

/-- Value of `tentDeltaDeriv ε` on `(-ε, 0)`. -/
theorem tentDeltaDeriv_eq_pos_of_mem_Ioo {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (-ε) 0) :
    tentDeltaDeriv ε x = 1 / ε ^ 2 := by
  rw [tentDeltaDeriv_apply, ite_eq_left (abs_lt.mpr ⟨hx.1, hx.2.trans hε⟩),
    Real.sign_of_neg hx.2, neg_neg]

/-- Value of `tentDeltaDeriv ε` on `(0, ε)`. -/
theorem tentDeltaDeriv_eq_neg_of_mem_Ioo {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo 0 ε) :
    tentDeltaDeriv ε x = -(1 / ε ^ 2) := by
  rw [tentDeltaDeriv_apply, ite_eq_left (abs_lt.mpr ⟨(neg_lt_zero.mpr hε).trans hx.1, hx.2⟩),
    Real.sign_of_pos hx.1, neg_div]

private theorem tentDeltaDeriv_support_subset {ε : ℝ} :
    Function.support (tentDeltaDeriv ε) ⊆ Ioc (-ε) ε := fun x hx ↦ by
  rw [Function.mem_support, tentDeltaDeriv_apply] at hx
  by_contra hnot
  exact hx (ite_eq_right fun hlt ↦ hnot ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩)

/-- Unit mass of the tent Dirac delta `tentDelta ε` for `0 < ε`. -/
theorem integral_tentDelta_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, tentDelta ε x = 1 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset tentDelta_support_subset,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_tentDelta ε).continuousOn.intervalIntegrable (a := -ε) (b := 0))
      (continuous_tentDelta ε).continuousOn.intervalIntegrable]
  have hR : ∫ x in (0 : ℝ)..ε, tentDelta ε x = 1 / 2 := by
    have hcongr : EqOn (tentDelta ε) (fun x ↦ (ε - x) / ε ^ 2) (uIcc 0 ε) := fun x hx ↦ by
      rw [uIcc_of_le hε.le] at hx; exact tentDelta_eqOn_right hε.le hx
    rw [intervalIntegral.integral_congr hcongr]
    have hG : ∀ x ∈ uIcc (0 : ℝ) ε, HasDerivAt (fun t ↦ -((ε - t) ^ 2 / (2 * ε ^ 2)))
        ((ε - x) / ε ^ 2) x := fun x _ ↦ by
      have hd1 : HasDerivAt (fun t ↦ ε - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub ε
      refine ((hd1.pow 2).div_const (2 * ε ^ 2)).neg.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hε.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (by fun_prop : ContinuousOn _ _).intervalIntegrable]
    simp only [sub_self, sub_zero]; norm_num; field_simp [hε.ne']
  have hL : ∫ x in (-ε)..0, tentDelta ε x = 1 / 2 := by
    have hc := intervalIntegral.integral_comp_neg (tentDelta ε) (a := -ε) (b := 0)
    simp only [neg_zero, neg_neg, tentDelta_neg] at hc; rw [hc, hR]
  rw [hL, hR]; norm_num

/-- Weak convergence of `tentDelta ε` against test functions continuous on `[-δ, δ]`. -/
theorem tendsto_integral_tentDelta_mul_of_continuousOn {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ : ContinuousOn φ (Icc (-δ) δ)) :
    Tendsto (fun ε ↦ ∫ x : ℝ, tentDelta ε x * φ x) (𝓝[>] 0) (𝓝 (φ 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hφ.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ))
      (η / 2) (half_pos hη)
  refine ⟨min δ δ₁, lt_min hδ hδ₁_pos, fun ε hε_pos hdist ↦ ?_⟩
  have hε_lt : ε < min δ δ₁ := by simpa [Real.dist_eq, sub_zero, abs_of_pos hε_pos] using hdist
  have hsub_ε : Icc (-ε) ε ⊆ Icc (-δ) δ :=
    Icc_subset_Icc (neg_le_neg (hε_lt.trans_le (min_le_left _ _)).le)
      (hε_lt.trans_le (min_le_left _ _)).le
  have hint_prod := integrable_tentDelta_mul (hφ.mono hsub_ε)
  have hint_const := integrable_tentDelta_mul (ε := ε) (g := fun _ ↦ φ 0) continuousOn_const
  have h_one : φ 0 = ∫ x : ℝ, tentDelta ε x * φ 0 := by
    rw [integral_mul_const, integral_tentDelta_eq_one hε_pos, one_mul]
  have h_sub : (∫ x : ℝ, tentDelta ε x * φ x) - φ 0 =
      ∫ x : ℝ, tentDelta ε x * (φ x - φ 0) := by
    conv_lhs => rhs; rw [h_one]
    rw [← integral_sub hint_prod hint_const]; congr 1; ext x; ring
  have hle : (fun x ↦ |tentDelta ε x * (φ x - φ 0)|) ≤ fun x ↦ tentDelta ε x * (η / 2) := by
    intro x; dsimp only; rw [abs_mul, abs_of_nonneg (tentDelta_nonneg ε x)]
    by_cases hx : |x| < ε
    · refine mul_le_mul_of_nonneg_left (le_of_lt ?_) (tentDelta_nonneg ε x)
      simpa [Real.dist_eq] using hδ₁ (by
        simpa [Real.dist_eq, sub_zero] using hx.trans (hε_lt.trans_le (min_le_right _ _)))
    · rw [tentDelta_eq_zero_of_abs_ge (not_lt.mp hx), zero_mul, zero_mul]
  have hint_abs : Integrable (fun x ↦ |tentDelta ε x * (φ x - φ 0)|) :=
    (integrable_tentDelta_mul ((hφ.mono hsub_ε).sub continuousOn_const)).abs
  have h_bound : ∫ x : ℝ, |tentDelta ε x * (φ x - φ 0)| ≤ η / 2 :=
    (integral_mono hint_abs (integrable_tentDelta_mul continuousOn_const) hle).trans_eq
      (by rw [integral_mul_const, integral_tentDelta_eq_one hε_pos, one_mul])
  rw [Real.dist_eq, h_sub]
  exact (abs_integral_le_integral_abs.trans h_bound).trans_lt (half_lt_self hη)

/-- Weak convergence of `tentDelta ε` against any globally continuous test function `φ`. -/
theorem tendsto_integral_tentDelta_mul {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun ε ↦ ∫ x : ℝ, tentDelta ε x * φ x) (𝓝[>] 0) (𝓝 (φ 0)) :=
  tendsto_integral_tentDelta_mul_of_continuousOn one_pos hφ.continuousOn

/-- Exact integration by parts for `tentDeltaDeriv ε` against a test function `φ` continuous on
`[-ε, ε]` and differentiable on `(-ε, ε)` with interval-integrable derivative `φ'`. -/
theorem integral_tentDeltaDeriv_mul_eq {φ φ' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ_cont : ContinuousOn φ (Icc (-ε) ε))
    (hφ_deriv : ∀ x ∈ Ioo (-ε) ε, HasDerivAt φ (φ' x) x)
    (hφ'_int : IntervalIntegrable φ' volume (-ε) ε) :
    ∫ x : ℝ, tentDeltaDeriv ε x * φ x = - ∫ x : ℝ, tentDelta ε x * φ' x := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (fun _ hx ↦
      tentDeltaDeriv_support_subset (left_ne_zero_of_mul hx)),
    ← intervalIntegral.integral_eq_integral_of_support_subset (fun _ hx ↦
      tentDelta_support_subset (left_ne_zero_of_mul hx))]
  have hsubL : uIcc (-ε) 0 ⊆ uIcc (-ε) ε := uIcc_subset_uIcc (by simp [hε.le]) (by simp [hε.le])
  have hsubR : uIcc 0 ε ⊆ uIcc (-ε) ε := uIcc_subset_uIcc (by simp [hε.le]) (by simp [hε.le])
  have h_tent_int := hφ'_int.continuousOn_mul (continuous_tentDelta ε).continuousOn
  have h_dL_ae : ∀ᵐ x ∂volume, x ∈ Ι (-ε) 0 → tentDeltaDeriv ε x * φ x = (1 / ε ^ 2) * φ x := by
    filter_upwards [volume.ae_ne 0] with x hx0 hx
    rw [uIoc_of_le (by linarith)] at hx
    rw [tentDeltaDeriv_eq_pos_of_mem_Ioo hε ⟨hx.1, lt_of_le_of_ne hx.2 hx0⟩]
  have h_dR_ae :
      ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) ε → tentDeltaDeriv ε x * φ x = -(1 / ε ^ 2) * φ x := by
    filter_upwards [volume.ae_ne ε] with x hxε hx
    rw [uIoc_of_le hε.le] at hx
    rw [tentDeltaDeriv_eq_neg_of_mem_Ioo hε ⟨hx.1, lt_of_le_of_ne hx.2 hxε⟩]
  have h_deriv_L : IntervalIntegrable (fun x ↦ tentDeltaDeriv ε x * φ x) volume (-ε) 0 :=
    (((hφ_cont.mono (Icc_subset_Icc le_rfl hε.le)).intervalIntegrable_of_Icc
      (by linarith)).const_mul (1 / ε ^ 2)).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr h_dL_ae).mono fun _ h ↦ h.symm)
  have h_deriv_R : IntervalIntegrable (fun x ↦ tentDeltaDeriv ε x * φ x) volume 0 ε :=
    (((hφ_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
      hε.le).const_mul (-(1 / ε ^ 2))).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr h_dR_ae).mono fun _ h ↦ h.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals h_deriv_L h_deriv_R,
    ← intervalIntegral.integral_add_adjacent_intervals (h_tent_int.mono_set hsubL)
      (h_tent_int.mono_set hsubR)]
  let uL : ℝ → ℝ := fun x ↦ (ε + x) / ε ^ 2
  let uR : ℝ → ℝ := fun x ↦ (ε - x) / ε ^ 2
  have hibp_L := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := uL) (u' := fun _ ↦ 1 / ε ^ 2) (v := φ) (v' := φ')
    (by fun_prop : ContinuousOn uL (uIcc (-ε) 0))
    (by simpa [uIcc_of_le (by linarith : -ε ≤ 0)] using
      hφ_cont.mono (Icc_subset_Icc le_rfl hε.le))
    (fun x _ ↦ by simpa [uL] using ((hasDerivAt_id x).const_add ε).div_const (ε ^ 2))
    (fun x hx ↦ by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx
      exact hφ_deriv x ⟨hx.1, hx.2.trans hε⟩)
    (by fun_prop : ContinuousOn _ _).intervalIntegrable (hφ'_int.mono_set hsubL)
  have hibp_R := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := uR) (u' := fun _ ↦ -(1 / ε ^ 2)) (v := φ) (v' := φ')
    (by fun_prop : ContinuousOn uR (uIcc 0 ε))
    (by simpa [uIcc_of_le hε.le] using
      hφ_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
    (fun x _ ↦ by simpa [uR, neg_div] using ((hasDerivAt_id x).const_sub ε).div_const (ε ^ 2))
    (fun x hx ↦ by
      rw [min_eq_left hε.le, max_eq_right hε.le] at hx
      exact hφ_deriv x ⟨(neg_lt_zero.mpr hε).trans hx.1, hx.2⟩)
    (by fun_prop : ContinuousOn _ _).intervalIntegrable (hφ'_int.mono_set hsubR)
  have h_L_lhs : ∫ x in (-ε)..0, tentDelta ε x * φ' x = ∫ x in (-ε)..0, uL x * φ' x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le (by linarith)] at hx; rw [tentDelta_eqOn_left hε.le hx]
  have h_R_lhs : ∫ x in (0 : ℝ)..ε, tentDelta ε x * φ' x = ∫ x in (0 : ℝ)..ε, uR x * φ' x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hε.le] at hx; rw [tentDelta_eqOn_right hε.le hx]
  rw [h_L_lhs, h_R_lhs, intervalIntegral.integral_congr_ae h_dL_ae,
    intervalIntegral.integral_congr_ae h_dR_ae]
  have hbdry : (uL 0 * φ 0 - uL (-ε) * φ (-ε)) + (uR ε * φ ε - uR 0 * φ 0) = 0 := by
    simp [uL, uR, pow_two]
  linarith [hibp_L, hibp_R, hbdry]

/-- Weak convergence of `tentDeltaDeriv ε` to `-δ_0'` for locally `C¹` test functions. -/
theorem tendsto_integral_tentDeltaDeriv_mul_of_continuousOn {φ φ' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_cont : ContinuousOn φ (Icc (-δ) δ))
    (hφ_deriv : ∀ x ∈ Ioo (-δ) δ, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc (-δ) δ)) :
    Tendsto (fun ε ↦ ∫ x : ℝ, tentDeltaDeriv ε x * φ x) (𝓝[>] 0) (𝓝 (-(φ' 0))) := by
  refine (tendsto_integral_tentDelta_mul_of_continuousOn hδ hφ'_cont).neg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hsub : Icc (-ε) ε ⊆ Icc (-δ) δ := Icc_subset_Icc (neg_le_neg hε.2.le) hε.2.le
  have hsub_oo : Ioo (-ε) ε ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hε.2.le) hε.2.le
  exact (integral_tentDeltaDeriv_mul_eq hε.1 (hφ_cont.mono hsub)
    (fun x hx ↦ hφ_deriv x (hsub_oo hx))
    ((hφ'_cont.mono hsub).intervalIntegrable_of_Icc (by linarith [hε.1]))).symm

/-- Weak convergence of `tentDeltaDeriv ε` to `-δ_0'` for globally differentiable test functions
with continuous derivative `φ'`. -/
theorem tendsto_integral_tentDeltaDeriv_mul {φ φ' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : Continuous φ') :
    Tendsto (fun ε ↦ ∫ x : ℝ, tentDeltaDeriv ε x * φ x) (𝓝[>] 0) (𝓝 (-(φ' 0))) :=
  tendsto_integral_tentDeltaDeriv_mul_of_continuousOn one_pos
    (fun x _ ↦ (hφ x).continuousAt.continuousWithinAt) (fun x _ ↦ hφ x) hφ'.continuousOn

/-- Weak convergence of `tentDeltaDeriv ε` to `-δ_0'` for `C¹` test functions. -/
theorem tendsto_integral_tentDeltaDeriv_mul_of_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Tendsto (fun ε ↦ ∫ x : ℝ, tentDeltaDeriv ε x * φ x) (𝓝[>] 0) (𝓝 (-(deriv φ 0))) :=
  tendsto_integral_tentDeltaDeriv_mul
    (fun x ↦ (hφ.differentiable one_ne_zero x).hasDerivAt) (hφ.continuous_deriv le_rfl)

/-- On `(0, R) \ {R - Δx}`, `D * δ'_Δx(x - R)` equals `discreteOutRate D Δx R x`
(`eq:lout_cont`, `eq:lout_discrete`). -/
theorem tentDeltaDeriv_eq_discreteOutRate_on_Ioo {D Δx R x : ℝ}
    (hx : x ∈ Ioo 0 R) (hx_ne : x ≠ R - Δx) :
    D * tentDeltaDeriv Δx (x - R) = discreteOutRate D Δx R x := by
  have hxR : x - R < 0 := sub_neg.mpr hx.2
  rw [tentDeltaDeriv_apply, discreteOutRate_apply]
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · have habs : Δx ≤ |x - R| := by rw [abs_of_neg hxR]; linarith
    rw [ite_eq_right (not_lt.mpr habs), mul_zero, ite_eq_right (fun h ↦ by linarith [h.1])]
  · have habs : |x - R| < Δx := by rw [abs_of_neg hxR]; linarith
    rw [ite_eq_left habs, Real.sign_of_neg hxR, ite_eq_left ⟨hgt.le, hx.2.le⟩]; ring

/-- Inside the boundary layer `(R - Δx, R)`, `D * δ'_Δx(x - R) = D / Δx^2`. -/
theorem tentDeltaDeriv_eq_div_on_Ioo {D Δx R x : ℝ} (hx : x ∈ Ioo (R - Δx) R) :
    D * tentDeltaDeriv Δx (x - R) = D / Δx ^ 2 := by
  have hxR : x - R < 0 := sub_neg.mpr hx.2
  rw [tentDeltaDeriv_apply, ite_eq_left (by rw [abs_of_neg hxR]; linarith [hx.1]),
    Real.sign_of_neg hxR]; ring

/-- Outside the boundary layer on `(0, R - Δx)`, `D * δ'_Δx(x - R) = 0`. -/
theorem tentDeltaDeriv_eq_zero_on_Ioo {D Δx R x : ℝ} (hΔx : 0 < Δx) (hx : x ∈ Ioo 0 (R - Δx)) :
    D * tentDeltaDeriv Δx (x - R) = 0 := by
  have hxR : x - R < 0 := sub_neg.mpr (by linarith [hx.2, hΔx])
  rw [tentDeltaDeriv_apply, ite_eq_right (not_lt.mpr (by rw [abs_of_neg hxR]; linarith [hx.2])),
    mul_zero]

/-- On `(0, R) \ {R - Δx}`, `cR * D * δ'_Δx(x - R)` equals `discreteInRate cR D Δx R x`
(`eq:lin_cont`, `eq:lin_discrete`). -/
theorem tentDeltaDeriv_eq_discreteInRate_on_Ioo {cR D Δx R x : ℝ}
    (hx : x ∈ Ioo 0 R) (hx_ne : x ≠ R - Δx) :
    cR * D * tentDeltaDeriv Δx (x - R) = discreteInRate cR D Δx R x := by
  rw [mul_assoc, tentDeltaDeriv_eq_discreteOutRate_on_Ioo hx hx_ne, discreteInRate_apply]

/-! ### 3. 1D Boundary-Layer Steady-State Convergence Theorem -/

/-- Slope of the interior linear piece of the 1D steady-state boundary-layer profile. -/
noncomputable def boundarySlope1D (c0 cR R ε : ℝ) : ℝ :=
  (cR - c0) / ((R - ε) + ε * Real.cosh 1 / Real.sinh 1)

theorem boundarySlope1D_def (c0 cR R ε : ℝ) :
    boundarySlope1D c0 cR R ε = (cR - c0) / ((R - ε) + ε * Real.cosh 1 / Real.sinh 1) := by
  unfold boundarySlope1D; rfl

/-- Exact closed-form steady-state 1D concentration profile solving `c'' = 0` on `(0, R - ε)`
and `D c'' = (D / ε^2) (c - cR)` on `(R - ε, R)` with `c(0) = c0`, `C¹` junction matching at
`x = R - ε`, and Neumann reflective boundary condition `c'(R) = 0`. -/
noncomputable def boundaryLayerProfile1D (c0 cR R ε x : ℝ) : ℝ :=
  if x ≤ R - ε then c0 + boundarySlope1D c0 cR R ε * x
  else cR - boundarySlope1D c0 cR R ε * ε * Real.cosh ((R - x) / ε) / Real.sinh 1

theorem boundaryLayerProfile1D_def (c0 cR R ε : ℝ) :
    boundaryLayerProfile1D c0 cR R ε = fun x ↦
      if x ≤ R - ε then c0 + boundarySlope1D c0 cR R ε * x
      else cR - boundarySlope1D c0 cR R ε * ε * Real.cosh ((R - x) / ε) / Real.sinh 1 := by
  unfold boundaryLayerProfile1D; rfl

@[simp]
theorem boundaryLayerProfile1D_apply (c0 cR R ε x : ℝ) :
    boundaryLayerProfile1D c0 cR R ε x =
      if x ≤ R - ε then c0 + boundarySlope1D c0 cR R ε * x
      else cR - boundarySlope1D c0 cR R ε * ε * Real.cosh ((R - x) / ε) / Real.sinh 1 := by
  unfold boundaryLayerProfile1D; rfl

/-- First derivative of `boundaryLayerProfile1D` everywhere on `ℝ`. -/
noncomputable def boundaryLayerDeriv1D (c0 cR R ε x : ℝ) : ℝ :=
  if x ≤ R - ε then boundarySlope1D c0 cR R ε
  else boundarySlope1D c0 cR R ε * Real.sinh ((R - x) / ε) / Real.sinh 1

theorem boundaryLayerDeriv1D_def (c0 cR R ε : ℝ) :
    boundaryLayerDeriv1D c0 cR R ε = fun x ↦
      if x ≤ R - ε then boundarySlope1D c0 cR R ε
      else boundarySlope1D c0 cR R ε * Real.sinh ((R - x) / ε) / Real.sinh 1 := by
  unfold boundaryLayerDeriv1D; rfl

@[simp]
theorem boundaryLayerDeriv1D_apply (c0 cR R ε x : ℝ) :
    boundaryLayerDeriv1D c0 cR R ε x =
      if x ≤ R - ε then boundarySlope1D c0 cR R ε
      else boundarySlope1D c0 cR R ε * Real.sinh ((R - x) / ε) / Real.sinh 1 := by
  unfold boundaryLayerDeriv1D; rfl

private theorem sinh_one_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos

private theorem denom_pos {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    0 < (R - ε) + ε * Real.cosh 1 / Real.sinh 1 :=
  add_pos (sub_pos.mpr hεR) (div_pos (mul_pos hε (Real.cosh_pos 1)) sinh_one_pos)

/-- Left Dirichlet boundary value `c(0) = c0` when `ε ≤ R`. -/
theorem boundaryLayerProfile1D_zero {c0 cR R ε : ℝ} (hεR : ε ≤ R) :
    boundaryLayerProfile1D c0 cR R ε 0 = c0 := by
  rw [boundaryLayerProfile1D_apply, ite_eq_left (sub_nonneg.mpr hεR), mul_zero, add_zero]

/-- Continuous value matching of the two pieces at the boundary-layer junction `x = R - ε`. -/
theorem boundaryLayerProfile1D_junction {c0 cR R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    c0 + boundarySlope1D c0 cR R ε * (R - ε) =
      cR - boundarySlope1D c0 cR R ε * ε * Real.cosh ((R - (R - ε)) / ε) / Real.sinh 1 := by
  have harg : (R - (R - ε)) / ε = 1 := by rw [sub_sub_cancel, div_self hε.ne']
  rw [harg, boundarySlope1D_def]
  field_simp [(denom_pos hε hεR).ne', sinh_one_pos.ne']
  ring

private theorem boundaryLayerProfile1D_eq_right {c0 cR R ε x : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (hx : R - ε ≤ x) :
    boundaryLayerProfile1D c0 cR R ε x =
      cR - boundarySlope1D c0 cR R ε * ε * Real.cosh ((R - x) / ε) / Real.sinh 1 := by
  rcases eq_or_lt_of_le hx with h_eq | hlt
  · rw [← h_eq, boundaryLayerProfile1D_apply, ite_eq_left le_rfl]
    exact boundaryLayerProfile1D_junction hε hεR
  · rw [boundaryLayerProfile1D_apply, ite_eq_right (not_le.mpr hlt)]

private theorem boundaryLayerProfile1D_right_hasDerivAt {c0 cR R ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt
      (fun t ↦ cR - boundarySlope1D c0 cR R ε * ε * Real.cosh ((R - t) / ε) / Real.sinh 1)
      (boundarySlope1D c0 cR R ε * Real.sinh ((R - x) / ε) / Real.sinh 1) x := by
  have hd_arg : HasDerivAt (fun t ↦ (R - t) / ε) (-1 / ε) x := by
    simpa [neg_div] using ((hasDerivAt_id x).const_sub R).div_const ε
  have hd_cosh := (Real.hasDerivAt_cosh _).comp x hd_arg
  refine (((hd_cosh.const_mul (boundarySlope1D c0 cR R ε * ε)).div_const
    (Real.sinh 1)).const_sub cR).congr_deriv ?_
  field_simp [hε.ne', sinh_one_pos.ne']

/-- Global differentiability of `boundaryLayerProfile1D` with derivative `boundaryLayerDeriv1D`. -/
theorem boundaryLayerProfile1D_hasDerivAt {c0 cR R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (x : ℝ) :
    HasDerivAt (boundaryLayerProfile1D c0 cR R ε) (boundaryLayerDeriv1D c0 cR R ε x) x := by
  have hdL : ∀ t, HasDerivAt (fun z ↦ c0 + boundarySlope1D c0 cR R ε * z)
      (boundarySlope1D c0 cR R ε) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul (boundarySlope1D c0 cR R ε)).const_add c0
  rcases lt_trichotomy x (R - ε) with hlt | rfl | hgt
  · rw [boundaryLayerDeriv1D_apply, ite_eq_left hlt.le]
    refine (hdL x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with z hz
    rw [boundaryLayerProfile1D_apply, ite_eq_left hz.le]
  · have hL : HasDerivWithinAt (boundaryLayerProfile1D c0 cR R ε)
        (boundarySlope1D c0 cR R ε) (Iic (R - ε)) (R - ε) :=
      (hdL (R - ε)).hasDerivWithinAt.congr
        (fun z hz ↦ by rw [boundaryLayerProfile1D_apply, ite_eq_left (mem_Iic.mp hz)])
        (by rw [boundaryLayerProfile1D_apply, ite_eq_left le_rfl])
    have hR : HasDerivWithinAt (boundaryLayerProfile1D c0 cR R ε)
        (boundarySlope1D c0 cR R ε) (Ici (R - ε)) (R - ε) := by
      have hdR := boundaryLayerProfile1D_right_hasDerivAt (c0 := c0) (cR := cR) (R := R) hε (R - ε)
      have heq_s : boundarySlope1D c0 cR R ε * Real.sinh ((R - (R - ε)) / ε) / Real.sinh 1 =
          boundarySlope1D c0 cR R ε := by
        rw [sub_sub_cancel, div_self hε.ne', mul_div_cancel_right₀ _ sinh_one_pos.ne']
      rw [heq_s] at hdR
      exact hdR.hasDerivWithinAt.congr (fun z hz ↦ boundaryLayerProfile1D_eq_right hε hεR hz)
        (boundaryLayerProfile1D_eq_right hε hεR le_rfl)
    rw [boundaryLayerDeriv1D_apply, ite_eq_left le_rfl]
    exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [boundaryLayerDeriv1D_apply, ite_eq_right (not_le.mpr hgt)]
    refine (boundaryLayerProfile1D_right_hasDerivAt hε x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with z hz
    exact boundaryLayerProfile1D_eq_right hε hεR hz.le

/-- Global continuity of `boundaryLayerProfile1D` on `ℝ`. -/
theorem boundaryLayerProfile1D_continuous {c0 cR R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    Continuous (boundaryLayerProfile1D c0 cR R ε) :=
  continuous_iff_continuousAt.mpr fun x ↦ (boundaryLayerProfile1D_hasDerivAt hε hεR x).continuousAt

/-- Continuity of `boundaryLayerProfile1D` on `[0, R]`. -/
theorem boundaryLayerProfile1D_continuousOn {c0 cR R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ContinuousOn (boundaryLayerProfile1D c0 cR R ε) (Icc 0 R) :=
  (boundaryLayerProfile1D_continuous hε hεR).continuousOn

/-- Derivative on the interior region `x < R - ε`. -/
theorem boundaryLayerProfile1D_hasDerivAt_left {c0 cR R ε x : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (hx : x < R - ε) :
    HasDerivAt (boundaryLayerProfile1D c0 cR R ε) (boundarySlope1D c0 cR R ε) x := by
  simpa [boundaryLayerDeriv1D_apply, hx.le] using boundaryLayerProfile1D_hasDerivAt hε hεR x

/-- Derivative on the boundary-layer region `R - ε < x`. -/
theorem boundaryLayerProfile1D_hasDerivAt_right {c0 cR R ε x : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (hx : R - ε < x) :
    HasDerivAt (boundaryLayerProfile1D c0 cR R ε)
      (boundarySlope1D c0 cR R ε * Real.sinh ((R - x) / ε) / Real.sinh 1) x := by
  simpa [boundaryLayerDeriv1D_apply, not_le.mpr hx] using
    boundaryLayerProfile1D_hasDerivAt hε hεR x

/-- `C¹` derivative matching at the boundary-layer junction `x = R - ε`. -/
theorem boundaryLayerProfile1D_hasDerivAt_junction {c0 cR R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) :
    HasDerivAt (boundaryLayerProfile1D c0 cR R ε) (boundarySlope1D c0 cR R ε) (R - ε) := by
  simpa [boundaryLayerDeriv1D_apply] using boundaryLayerProfile1D_hasDerivAt hε hεR (R - ε)

/-- Reflective Neumann boundary condition `c'(R) = 0` at `x = R`. -/
theorem boundaryLayerProfile1D_deriv_R_eq_zero {c0 cR R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    deriv (boundaryLayerProfile1D c0 cR R ε) R = 0 := by
  simpa [sub_self, zero_div, Real.sinh_zero] using
    (boundaryLayerProfile1D_hasDerivAt_right (c0 := c0) (cR := cR) hε hεR
      (by linarith : R - ε < R)).deriv

/-- Interior steady diffusion equation `c''(x) = 0` on `x < R - ε`. -/
theorem boundaryLayerProfile1D_ode_interior {c0 cR R ε x : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (hx : x < R - ε) :
    HasDerivAt (deriv (boundaryLayerProfile1D c0 cR R ε)) 0 x := by
  refine (hasDerivAt_const x (boundarySlope1D c0 cR R ε)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with z hz
  exact (boundaryLayerProfile1D_hasDerivAt_left hε hεR hz).deriv

/-- Boundary-layer steady ODE `c''(x) = (c(x) - cR) / ε^2` on `R - ε < x`. -/
theorem boundaryLayerProfile1D_ode_layer {c0 cR R ε x : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (hx : R - ε < x) :
    HasDerivAt (deriv (boundaryLayerProfile1D c0 cR R ε))
      ((boundaryLayerProfile1D c0 cR R ε x - cR) / ε ^ 2) x := by
  have hev : deriv (boundaryLayerProfile1D c0 cR R ε) =ᶠ[𝓝 x]
      fun t ↦ boundarySlope1D c0 cR R ε * Real.sinh ((R - t) / ε) / Real.sinh 1 := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (boundaryLayerProfile1D_hasDerivAt_right hε hεR hz).deriv
  have hd_arg : HasDerivAt (fun t ↦ (R - t) / ε) (-1 / ε) x := by
    simpa [neg_div] using ((hasDerivAt_id x).const_sub R).div_const ε
  have hd_full :=
    (((Real.hasDerivAt_sinh _).comp x hd_arg).const_mul (boundarySlope1D c0 cR R ε)).div_const
      (Real.sinh 1)
  refine (hd_full.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [boundaryLayerProfile1D_apply, ite_eq_right (not_le.mpr hx)]
  field_simp [hε.ne', sinh_one_pos.ne']; ring

/-- Unified steady-state reaction-diffusion ODE `D c'' = discreteOutRate * c - discreteInRate`
on `(0, R) \ {R - ε}`. -/
theorem boundaryLayerProfile1D_steady_ode {D c0 cR R ε x : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (hx : x ∈ Ioo 0 R) (hx_ne : x ≠ R - ε) :
    D * deriv (deriv (boundaryLayerProfile1D c0 cR R ε)) x =
      discreteOutRate D ε R x * boundaryLayerProfile1D c0 cR R ε x -
        discreteInRate cR D ε R x := by
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · have h0 := (boundaryLayerProfile1D_ode_interior (c0 := c0) (cR := cR) hε hεR hlt).deriv
    rw [h0, mul_zero, discreteInRate_apply, discreteOutRate_apply,
      ite_eq_right (fun h ↦ by linarith [h.1])]; ring
  · have hl := (boundaryLayerProfile1D_ode_layer (c0 := c0) (cR := cR) hε hεR hgt).deriv
    rw [hl, discreteInRate_apply, discreteOutRate_apply, ite_eq_left ⟨hgt.le, hx.2.le⟩]; ring

private theorem tendsto_id_nhdsGT_zero : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- Convergence of the interior slope `boundarySlope1D` to `(cR - c0) / R` as `ε → 0⁺`. -/
theorem tendsto_boundarySlope1D {c0 cR R : ℝ} (hR : 0 < R) :
    Tendsto (boundarySlope1D c0 cR R) (𝓝[>] 0) (𝓝 ((cR - c0) / R)) := by
  have hid := tendsto_id_nhdsGT_zero
  have hden : Tendsto (fun ε : ℝ ↦ (R - ε) + ε * Real.cosh 1 / Real.sinh 1) (𝓝[>] 0) (𝓝 R) := by
    simpa [mul_div_assoc] using (tendsto_const_nhds.sub hid).add
      (hid.mul_const (Real.cosh 1 / Real.sinh 1))
  exact tendsto_const_nhds.div hden hR.ne'

/-- Convergence of `c_ε(R)` to `cR` as `ε → 0⁺`. -/
theorem tendsto_boundaryLayerProfile1D_at_R {c0 cR R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε ↦ boundaryLayerProfile1D c0 cR R ε R) (𝓝[>] 0) (𝓝 cR) := by
  have h_zero : Tendsto
      (fun ε ↦ boundarySlope1D c0 cR R ε * ε * Real.cosh 0 / Real.sinh 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_boundarySlope1D (c0 := c0) (cR := cR) hR).mul
      tendsto_id_nhdsGT_zero).mul_const (Real.cosh 0)).div_const (Real.sinh 1)
  refine (by simpa using tendsto_const_nhds.sub h_zero :
      Tendsto (fun ε ↦ cR - boundarySlope1D c0 cR R ε * ε * Real.cosh 0 / Real.sinh 1)
        (𝓝[>] 0) (𝓝 cR)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  rw [boundaryLayerProfile1D_apply, ite_eq_right (by linarith [hε.1]), sub_self, zero_div]

/-- Pointwise convergence of `boundaryLayerProfile1D` on `[0, R]` to `c0 + ((cR - c0) / R) * x`
as `ε → 0⁺`. -/
theorem tendsto_boundaryLayerProfile1D {c0 cR R x : ℝ} (hR : 0 < R) (hx : x ∈ Icc 0 R) :
    Tendsto (fun ε ↦ boundaryLayerProfile1D c0 cR R ε x) (𝓝[>] 0)
      (𝓝 (c0 + (cR - c0) / R * x)) := by
  rcases eq_or_lt_of_le hx.2 with hx_eq | hxR
  · rw [hx_eq, show c0 + (cR - c0) / R * R = cR by field_simp [hR.ne']; ring]
    exact tendsto_boundaryLayerProfile1D_at_R hR
  · refine (tendsto_const_nhds.add ((tendsto_boundarySlope1D hR).mul_const x)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxR)] with ε hε
    rw [boundaryLayerProfile1D_apply, ite_eq_left (by linarith [hε.2])]

/-- Uniform convergence of `boundaryLayerProfile1D` on `[0, R]` to `c0 + ((cR - c0) / R) * x`
as `ε → 0⁺`. -/
theorem tendstoUniformlyOn_boundaryLayerProfile1D {c0 cR R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (fun ε x ↦ boundaryLayerProfile1D c0 cR R ε x)
      (fun x ↦ c0 + (cR - c0) / R * x) (𝓝[>] 0) (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  let cLim : ℝ → ℝ := fun x ↦ c0 + (cR - c0) / R * x
  let err : ℝ → ℝ := fun ε ↦
    |boundarySlope1D c0 cR R ε| * ε * (Real.cosh 1 / Real.sinh 1) +
      |boundarySlope1D c0 cR R ε - (cR - c0) / R| * R + |(cR - c0) / R| * ε
  have herr_lim : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have hs := tendsto_boundarySlope1D (c0 := c0) (cR := cR) hR
    simpa [err] using (((hs.abs.mul tendsto_id_nhdsGT_zero).mul_const
      (Real.cosh 1 / Real.sinh 1)).add ((hs.sub_const ((cR - c0) / R)).abs.mul_const R)).add
      (tendsto_id_nhdsGT_zero.const_mul |(cR - c0) / R|)
  filter_upwards [Ioo_mem_nhdsGT hR, herr_lim.eventually (gt_mem_nhds hη)] with ε hε herr x hx
  rw [Real.dist_eq, abs_sub_comm]
  rcases hε with ⟨hε_pos, hεR⟩
  dsimp only [err] at herr
  have h_diff_left : ∀ y ∈ Icc 0 (R - ε),
      |boundaryLayerProfile1D c0 cR R ε y - cLim y| ≤
        |boundarySlope1D c0 cR R ε - (cR - c0) / R| * R := fun y hy ↦ by
    rw [boundaryLayerProfile1D_apply, ite_eq_left hy.2,
      show (c0 + boundarySlope1D c0 cR R ε * y) - cLim y =
        (boundarySlope1D c0 cR R ε - (cR - c0) / R) * y by simp [cLim]; ring,
      abs_mul, abs_of_nonneg hy.1]
    exact mul_le_mul_of_nonneg_left (hy.2.trans (by linarith)) (abs_nonneg _)
  rcases le_or_gt x (R - ε) with hxL | hxR
  · exact (h_diff_left x ⟨hx.1, hxL⟩).trans_lt (by
      linarith [mul_nonneg (mul_nonneg (abs_nonneg (boundarySlope1D c0 cR R ε)) hε_pos.le)
        (div_nonneg (Real.cosh_pos 1).le sinh_one_pos.le),
        mul_nonneg (abs_nonneg ((cR - c0) / R)) hε_pos.le, herr])
  · have h_step1 : |boundaryLayerProfile1D c0 cR R ε x -
        boundaryLayerProfile1D c0 cR R ε (R - ε)| ≤
        |boundarySlope1D c0 cR R ε| * ε * (Real.cosh 1 / Real.sinh 1) := by
      rw [boundaryLayerProfile1D_eq_right hε_pos hεR hxR.le,
        boundaryLayerProfile1D_eq_right hε_pos hεR le_rfl,
        show (cR - boundarySlope1D c0 cR R ε * ε * Real.cosh ((R - x) / ε) / Real.sinh 1) -
          (cR - boundarySlope1D c0 cR R ε * ε * Real.cosh ((R - (R - ε)) / ε) / Real.sinh 1) =
          boundarySlope1D c0 cR R ε * ε *
            ((Real.cosh 1 - Real.cosh ((R - x) / ε)) / Real.sinh 1) by
          rw [sub_sub_cancel, div_self hε_pos.ne']; ring,
        abs_mul, abs_mul, abs_of_nonneg hε_pos.le]
      have hcosh_le : Real.cosh ((R - x) / ε) ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hε_pos.le), abs_one]
        exact (div_le_one hε_pos).mpr (by linarith))
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hcosh_le) sinh_one_pos.le)]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ (Real.cosh_pos _).le) sinh_one_pos.le)
        (mul_nonneg (abs_nonneg _) hε_pos.le)
    have h_step2 := h_diff_left (R - ε) ⟨sub_nonneg.mpr hεR.le, le_rfl⟩
    have h_step3 : |cLim (R - ε) - cLim x| ≤ |(cR - c0) / R| * ε := by
      rw [show cLim (R - ε) - cLim x = ((cR - c0) / R) * ((R - ε) - x) by simp [cLim]; ring,
        abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hx.2], by linarith [hxR, hε_pos]⟩) (abs_nonneg _)
    linarith [h_step1, h_step2, h_step3,
      abs_sub_le (boundaryLayerProfile1D c0 cR R ε x)
        (boundaryLayerProfile1D c0 cR R ε (R - ε)) (cLim x),
      abs_sub_le (boundaryLayerProfile1D c0 cR R ε (R - ε)) (cLim (R - ε)) (cLim x)]

end Papers.arxiv_2404_07119
