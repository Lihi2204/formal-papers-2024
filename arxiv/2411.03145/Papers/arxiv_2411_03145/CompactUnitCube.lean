module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2411_03145.Defs
public import PaperLib.MeasureTheory.Measure.BernsteinMoment
public import PaperLib.MeasureTheory.Measure.SignedHausdorff
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Signed Hausdorff Moment Representations and Bounded CDF Densities on $[0, 1]$ and $[0, 1]^n$

This module formalizes Section 3 (`\label{sec:full01}`, lines 468–606) of Philipp J. di Dio,
*"Absolutely Continuous Representing Measures of Moment Sequences with an Emphasis on the
Regularity of the Densities"* (`arXiv:2411.03145v1`), proved under standard Lean axioms.
Corollary 3.5 on `[0, 1]^n` is split into `Papers.arxiv_2411_03145.CompactUnitCubeMultiv`.

## Main declarations

* `Papers.arxiv_2411_03145.signedHausdorff_unitInterval_iff`,
  `Papers.arxiv_2411_03145.signedHausdorff_unitCube_iff`,
  `Papers.arxiv_2411_03145.ae_eq_of_forall_integral_monomial_mul_eq`,
  `Papers.arxiv_2411_03145.ae_nonneg_of_mvRieszFunctional_bernstein_nonneg`,
  `Papers.arxiv_2411_03145.ae_nonneg_of_hausdorffPolyFunctional_bernstein_nonneg`.
* `Papers.arxiv_2411_03145.HasUnitIntervalDistDeriv`,
  `Papers.arxiv_2411_03145.IsPiecewiseContinuousUnitInterval`,
  `Papers.arxiv_2411_03145.unitIntervalCDF`,
  `Papers.arxiv_2411_03145.absCont_piecewiseContinuous_counterexample`,
  `Papers.arxiv_2411_03145.absCont_unitInterval_iff`,
  `Papers.arxiv_2411_03145.absCont_unitInterval_nonneg`.
* `Papers.arxiv_2411_03145.counter1Density`,
  `Papers.arxiv_2411_03145.counter1_integrableOn_and_not_deriv_integrableOn`,
  `Papers.arxiv_2411_03145.counter2Density`,
  `Papers.arxiv_2411_03145.counter2_compiled_deriv_typo_counterexample`,
  `Papers.arxiv_2411_03145.counter2_continuousOn_and_not_deriv_integrableOn`.

## Source correspondence

* Theorem 3.1 (`\label{thm:signedHaus}`, lines 494–523): `signedHausdorff_unitInterval_iff`,
  `signedHausdorff_radonSignedMeasure_unitInterval_iff`, `signedHausdorff_unitCube_iff`,
  `signedHausdorff_radonSignedMeasure_unitCube_iff`.
* Theorem 3.2 (`\label{thm:AbsCont}`, lines 536–579): `HasUnitIntervalDistDeriv`,
  `absCont_piecewiseContinuous_counterexample`, `absCont_unitInterval_iff`,
  `absCont_unitInterval_nonneg`.
* Examples 3.3–3.4 (`\label{exm:counter1}`, lines 585–600):
  `counter1_integrableOn_and_not_deriv_integrableOn`,
  `counter2_compiled_deriv_typo_counterexample`,
  `counter2_continuousOn_and_not_deriv_integrableOn`.

## Formalization notes

* **Theorem 3.2 (`\label{thm:AbsCont}`, lines 541–575, `arXiv:2411.03145v1`)**: Condition (i)
  requires piecewise continuity of `f : [0, 1] → ℝ`, claiming on line 574 that `μ((-\infty, x])`
  is piecewise continuous for every `C([0, 1], ℝ)`-regular signed measure `μ`. Taking
  `μ = ∑_{m ≥ 0} 2^{-(m + 1)} (δ_{q_m} - δ_1)` over an enumeration `(q_m)` of `ℚ ∩ (0, 1)` gives
  a sequence satisfying (ii) with no `L¹` representative continuous outside a finite set
  (`absCont_piecewiseContinuous_counterexample`); bounded `volume`-a.e. continuity gives the sharp
  equivalence `absCont_unitInterval_iff`.
* **Example 3.4 (`\label{exm:counter2}`, line 598, `arXiv:2411.03145v1`)**: The compiled formula
  `f'(x) = sin(x^{-2}) - 2 x^{-2} sin(x^{-2})` on `(0, 1)` has `sin` in place of `cos`, witnessed
  at `x = 1 / √π` in `counter2_compiled_deriv_typo_counterexample`.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped NNReal ContDiff Polynomial

/-! ### 1. Signed Hausdorff Moment Equivalences and `L¹` Density Uniqueness on `[0, 1]^n` -/

section SignedHausdorff

/-- Univariate Signed Hausdorff moment theorem on `unitInterval` in two-regular-measure form. -/
theorem signedHausdorff_unitInterval_iff (s : ℕ → ℝ) :
    (∃ μ₁ μ₂ : Measure unitInterval,
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        ∀ i : ℕ, s i = (∫ x : unitInterval, (x : ℝ) ^ i ∂μ₁) -
          ∫ x : unitInterval, (x : ℝ) ^ i ∂μ₂) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum s d < C) :=
  signed_hausdorff_unitInterval s

/-- Univariate Signed Hausdorff moment theorem on `unitInterval` in `RadonSignedMeasure` form. -/
theorem signedHausdorff_radonSignedMeasure_unitInterval_iff (s : ℕ → ℝ) :
    (∃! μ : RadonSignedMeasure unitInterval, ∀ i : ℕ,
      s i = ∫ᵛ x : unitInterval, (x : ℝ) ^ i
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum s d < C) :=
  signed_hausdorff_radonSignedMeasure_unitInterval s

/-- Univariate Signed Hausdorff moment theorem on `Set.Icc (0 : ℝ) 1`. -/
theorem signedHausdorff_Icc_iff (s : ℕ → ℝ) :
    (∃ μ₁ μ₂ : Measure ℝ,
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ i : ℕ, s i = (∫ x in Set.Icc (0 : ℝ) 1, x ^ i ∂μ₁) -
          ∫ x in Set.Icc (0 : ℝ) 1, x ^ i ∂μ₂) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum s d < C) :=
  signed_hausdorff_Icc s

/-- Multivariate Signed Hausdorff moment theorem on `Fin n → unitInterval` in two-measure form. -/
theorem signedHausdorff_unitCube_iff {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    (∃ μ₁ μ₂ : Measure (Fin n → unitInterval),
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        ∀ α : Fin n → ℕ, s α =
          (∫ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ₁) -
            ∫ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ₂) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d < C) :=
  signed_hausdorff_mv_cube s

/-- Multivariate Signed Hausdorff moment theorem on `Fin n → unitInterval` in `RadonSignedMeasure`
form. -/
theorem signedHausdorff_radonSignedMeasure_unitCube_iff {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    (∃! μ : RadonSignedMeasure (Fin n → unitInterval), ∀ α : Fin n → ℕ,
      s α = ∫ᵛ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d < C) :=
  signed_hausdorff_mv_radonSignedMeasure s

/-- Multivariate Signed Hausdorff moment theorem on `Set.Icc (0 : Fin n → ℝ) 1`. -/
theorem signedHausdorff_mv_Icc_iff {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    (∃ μ₁ μ₂ : Measure (Fin n → ℝ),
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        μ₁ (Set.Icc (0 : Fin n → ℝ) 1)ᶜ = 0 ∧ μ₂ (Set.Icc (0 : Fin n → ℝ) 1)ᶜ = 0 ∧
        ∀ α : Fin n → ℕ, s α =
          (∫ x in Set.Icc (0 : Fin n → ℝ) 1, (∏ j : Fin n, x j ^ α j) ∂μ₁) -
            ∫ x in Set.Icc (0 : Fin n → ℝ) 1, (∏ j : Fin n, x j ^ α j) ∂μ₂) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d < C) :=
  signed_hausdorff_mv_Icc s

private lemma continuous_cubeMonomial' {n : ℕ} (α : Fin n → ℕ) :
    Continuous (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ α j) := by
  let p : MvPolynomial (Fin n) ℝ := ∏ j : Fin n, MvPolynomial.X j ^ α j
  have hfn : (⇑(mvPolyToCubeCont p)) = fun x : Fin n → unitInterval ↦ ∏ j, (x j : ℝ) ^ α j := by
    funext x; simp [p, mvPolyToCubeCont_apply]
  exact hfn ▸ (mvPolyToCubeCont p).continuous

private lemma exists_bound_bernsteinL1Sum_of_radon {s : ℕ → ℝ}
    {μ : RadonSignedMeasure unitInterval}
    (hμ : ∀ i : ℕ, s i = ∫ᵛ x : unitInterval, (x : ℝ) ^ i
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum s d < C :=
  (signed_hausdorff_radonSignedMeasure_unitInterval s).mp
    ⟨μ, hμ, fun τ hτ ↦ eq_of_forall_integral_pow_radonSignedMeasure_unitInterval fun i ↦ by
      rw [← hτ i, ← hμ i]⟩

private lemma exists_bound_mvBernsteinL1Sum_of_radon {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {μ : RadonSignedMeasure (Fin n → unitInterval)}
    (hμ : ∀ α : Fin n → ℕ, s α = ∫ᵛ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j)
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d < C := by
  have hint (τ : SignedMeasure (Fin n → unitInterval)) (α : Fin n → ℕ) :
      τ.Integrable (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ α j) :=
    (continuous_cubeMonomial' α).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (signed_hausdorff_mv_radonSignedMeasure s).mp
    ⟨μ, hμ, fun τ hτ ↦ eq_of_forall_integral_monomial_radonSignedMeasure fun α ↦ by
      rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
            τ.toSignedMeasure (hint _ α),
        ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
            μ.toSignedMeasure (hint _ α), ← hτ α, ← hμ α]⟩

/-- Two `L¹(volume)` densities on `Fin n → unitInterval` with identical mixed power moments are
`volume`-almost everywhere equal. -/
theorem ae_eq_of_forall_integral_monomial_mul_eq {n : ℕ}
    {f₁ f₂ : (Fin n → unitInterval) → ℝ} (hf₁ : Integrable f₁ volume)
    (hf₂ : Integrable f₂ volume)
    (hmom : ∀ α : Fin n → ℕ,
      (∫ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j) * f₁ x) =
        ∫ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j) * f₂ x) :
    f₁ =ᵐ[volume] f₂ := by
  let ν₁ : RadonSignedMeasure (Fin n → unitInterval) :=
    RadonSignedMeasure.ofSignedMeasure (measureIota volume f₁)
  let ν₂ : RadonSignedMeasure (Fin n → unitInterval) :=
    RadonSignedMeasure.ofSignedMeasure (measureIota volume f₂)
  have hint (τ : SignedMeasure (Fin n → unitInterval)) (α : Fin n → ℕ) :
      τ.Integrable (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ α j) :=
    (continuous_cubeMonomial' α).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hν : ν₁ = ν₂ := eq_of_forall_integral_monomial_radonSignedMeasure fun α ↦ by
    rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
          ν₁.toSignedMeasure (hint _ α),
      ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
          ν₂.toSignedMeasure (hint _ α)]
    simp only [ν₁, ν₂, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, measureIota_def]
    rw [VectorMeasure.integral_mul_withDensityᵥ hf₁, VectorMeasure.integral_mul_withDensityᵥ hf₂,
      hmom α]
  have hsm : measureIota volume f₁ = measureIota volume f₂ :=
    congrArg RadonSignedMeasure.toSignedMeasure hν
  exact (SignedMeasure.measurePiFn_measureIota_ae_eq hf₁).symm.trans
    (hsm ▸ SignedMeasure.measurePiFn_measureIota_ae_eq hf₂)

/-- Two `L¹(volume)` densities on `unitInterval` with identical power moments are `volume`-almost
everywhere equal. -/
theorem ae_eq_of_forall_integral_pow_mul_eq {f₁ f₂ : unitInterval → ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (hmom : ∀ i : ℕ,
      (∫ x : unitInterval, (x : ℝ) ^ i * f₁ x) = ∫ x : unitInterval, (x : ℝ) ^ i * f₂ x) :
    f₁ =ᵐ[volume] f₂ := by
  let ν₁ : RadonSignedMeasure unitInterval :=
    RadonSignedMeasure.ofSignedMeasure (measureIota volume f₁)
  let ν₂ : RadonSignedMeasure unitInterval :=
    RadonSignedMeasure.ofSignedMeasure (measureIota volume f₂)
  have hν : ν₁ = ν₂ := eq_of_forall_integral_pow_radonSignedMeasure_unitInterval fun i ↦ by
    simp only [ν₁, ν₂, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, measureIota_def]
    rw [VectorMeasure.integral_mul_withDensityᵥ hf₁, VectorMeasure.integral_mul_withDensityᵥ hf₂,
      hmom i]
  have hsm : measureIota volume f₁ = measureIota volume f₂ :=
    congrArg RadonSignedMeasure.toSignedMeasure hν
  exact (SignedMeasure.measurePiFn_measureIota_ae_eq hf₁).symm.trans
    (hsm ▸ SignedMeasure.measurePiFn_measureIota_ae_eq hf₂)

/-- Bernstein nonnegativity of `mvRieszFunctional s` forces any `L¹(volume)` density `f`
representing `s` on `Fin n → unitInterval` to satisfy `0 ≤ f` `volume`-almost everywhere. -/
theorem ae_nonneg_of_mvRieszFunctional_bernstein_nonneg {n : ℕ}
    {s : (Fin n → ℕ) → ℝ} {f : (Fin n → unitInterval) → ℝ} (hf : Integrable f volume)
    (hs : ∀ α : Fin n → ℕ,
      s α = ∫ x : Fin n → unitInterval, (∏ j : Fin n, (x j : ℝ) ^ α j) * f x)
    (hpos : ∀ k l : Fin n → ℕ, 0 ≤ mvRieszFunctional s
      (∏ j : Fin n, MvPolynomial.X j ^ k j * (1 - MvPolynomial.X j) ^ l j)) :
    ∀ᵐ x : Fin n → unitInterval ∂volume, 0 ≤ f x := by
  let ν := RadonSignedMeasure.ofSignedMeasure (measureIota volume f)
  have hν_mom (α : Fin n → ℕ) : s α = ∫ᵛ x : Fin n → unitInterval,
      (∏ j : Fin n, (x j : ℝ) ^ α j) ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] := by
    simp only [ν, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, measureIota_def]
    rw [VectorMeasure.integral_mul_withDensityᵥ hf, hs α]
  have hν_nn := radonSignedMeasure_nonneg_of_mvRieszFunctional_bernstein_nonneg hν_mom hpos
  refine ae_nonneg_of_forall_setIntegral_nonneg hf fun A hA _ ↦ ?_
  have hA_nn := RadonSignedMeasure.nonneg_iff.mp hν_nn A hA
  rwa [RadonSignedMeasure.ofSignedMeasure_apply, measureIota_apply hf hA] at hA_nn

/-- Bernstein nonnegativity of `TauCeti.hausdorffPolyFunctional s` forces any `L¹(volume)` density
`f` representing `s` on `unitInterval` to satisfy `0 ≤ f` `volume`-almost everywhere. -/
theorem ae_nonneg_of_hausdorffPolyFunctional_bernstein_nonneg
    {s : ℕ → ℝ} {f : unitInterval → ℝ} (hf : Integrable f volume)
    (hs : ∀ i : ℕ, s i = ∫ x : unitInterval, (x : ℝ) ^ i * f x)
    (hpos : ∀ k l : ℕ,
      0 ≤ TauCeti.hausdorffPolyFunctional s (Polynomial.X ^ k * (1 - Polynomial.X) ^ l)) :
    ∀ᵐ x : unitInterval ∂volume, 0 ≤ f x := by
  let ν := RadonSignedMeasure.ofSignedMeasure (measureIota volume f)
  have hν_mom (i : ℕ) : s i = ∫ᵛ x : unitInterval, (x : ℝ) ^ i
      ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] := by
    simp only [ν, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, measureIota_def]
    rw [VectorMeasure.integral_mul_withDensityᵥ hf, hs i]
  have hν_nn := radonSignedMeasure_nonneg_of_hausdorffPolyFunctional_bernstein_nonneg hν_mom hpos
  refine ae_nonneg_of_forall_setIntegral_nonneg hf fun A hA _ ↦ ?_
  have hA_nn := RadonSignedMeasure.nonneg_iff.mp hν_nn A hA
  rwa [RadonSignedMeasure.ofSignedMeasure_apply, measureIota_apply hf hA] at hA_nn

private lemma apply_Iic_eq_posPart_sub_negPart {K : Type*} [TopologicalSpace K] [PartialOrder K]
    [ClosedIicTopology K] [MeasurableSpace K] [BorelSpace K] (μ : RadonSignedMeasure K) (x : K) :
    μ (Set.Iic x) = μ.toSignedMeasure.toJordanDecomposition.posPart.real (Set.Iic x) -
      μ.toSignedMeasure.toJordanDecomposition.negPart.real (Set.Iic x) := by
  rw [← RadonSignedMeasure.coe_toSignedMeasure]
  exact μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic

private lemma integral_one_radonSignedMeasure {K : Type*} [MeasurableSpace K]
    (μ : RadonSignedMeasure K) :
    ∫ᵛ _ : K, (1 : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] = μ Set.univ := by
  rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
    (integrable_const 1), integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real
      MeasurableSet.univ, RadonSignedMeasure.coe_toSignedMeasure]

private lemma measureReal_Iic_eq_integral {K : Type*} [TopologicalSpace K] [PartialOrder K]
    [ClosedIicTopology K] [MeasurableSpace K] [BorelSpace K] (ρ : Measure K)
    (x : K) : ρ.real (Set.Iic x) = ∫ y : K, (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) y ∂ρ := by
  rw [integral_indicator measurableSet_Iic, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_one]

private lemma stronglyMeasurable_measureReal_Iic {K : Type*} [TopologicalSpace K]
    [SecondCountableTopology K] [PartialOrder K] [ClosedIicTopology K] [MeasurableSpace K]
    [BorelSpace K] (ρ : Measure K) [IsFiniteMeasure ρ]
    (hclosed : IsClosed {p : K × K | p.2 ≤ p.1}) :
    StronglyMeasurable (fun x : K ↦ ρ.real (Set.Iic x)) := by
  let g : K → K → ℝ := fun x y ↦ {p : K × K | p.2 ≤ p.1}.indicator (fun _ ↦ (1 : ℝ)) (x, y)
  have hg : StronglyMeasurable (Function.uncurry g) :=
    (measurable_const.indicator hclosed.measurableSet).stronglyMeasurable
  have heq : (fun x : K ↦ ρ.real (Set.Iic x)) = fun x : K ↦ ∫ y : K, g x y ∂ρ := by
    ext x; rw [measureReal_Iic_eq_integral]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp [g]; by_cases h : y ≤ x <;> simp [h])
  rw [heq]; exact hg.integral_prod_right

private lemma continuousAt_cdf_of_null {K : Type*} [MetricSpace K] [PartialOrder K]
    [ClosedIicTopology K] [MeasurableSpace K] [BorelSpace K] (μ : RadonSignedMeasure K) {x : K}
    {H : Set K} (hH : μ.toSignedMeasure.totalVariation H = 0)
    (hmem : ∀ z ∉ H, z ≤ x → ∀ᶠ w in 𝓝 x, z ≤ w)
    (hnot : ∀ z ∉ H, ¬ z ≤ x → ∀ᶠ w in 𝓝 x, ¬ z ≤ w) :
    ContinuousAt (fun y : K ↦ μ (Set.Iic y)) x := by
  have hpart (ρ : Measure K) [IsFiniteMeasure ρ] (hρ : ρ H = 0) :
      ContinuousAt (fun y : K ↦ ρ.real (Set.Iic y)) x := by
    simp_rw [ContinuousAt, measureReal_Iic_eq_integral]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (.of_forall fun _ ↦ (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
      (.of_forall fun y ↦ .of_forall fun z ↦ by by_cases hz : z ∈ Set.Iic y <;> simp [hz])
      (integrable_const 1) ?_
    filter_upwards [compl_mem_ae_iff.mpr hρ] with z hz
    by_cases hzx : z ≤ x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem z hz hzx] with w hw
      rw [Set.indicator_of_mem hzx, Set.indicator_of_mem hw]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnot z hz hzx] with w hw
      rw [Set.indicator_of_notMem hzx, Set.indicator_of_notMem hw]
  have hp0 : μ.toSignedMeasure.toJordanDecomposition.posPart H = 0 :=
    nonpos_iff_eq_zero.mp ((le_add_right le_rfl : _ ≤ _).trans_eq hH)
  have hn0 : μ.toSignedMeasure.toJordanDecomposition.negPart H = 0 :=
    nonpos_iff_eq_zero.mp ((le_add_left le_rfl : _ ≤ _).trans_eq hH)
  rw [funext (apply_Iic_eq_posPart_sub_negPart μ)]
  exact (hpart _ hp0).sub (hpart _ hn0)

private lemma integral_cdf_mul_of_setIntegral_Ici {K : Type*} [MetricSpace K] [CompactSpace K]
    [PartialOrder K] [ClosedIicTopology K] [ClosedIciTopology K] [MeasureSpace K] [BorelSpace K]
    [IsFiniteMeasure (volume : Measure K)] (hcl : IsClosed {p : K × K | p.2 ≤ p.1})
    (μ : RadonSignedMeasure K) {Dφ Rφ : K → ℝ} (hDφ : Continuous Dφ) (hRφ : Continuous Rφ)
    (hIci : ∀ y : K, (∫ x in Set.Ici y, Dφ x ∂(volume : Measure K)) = Rφ y) :
    (∫ x : K, μ (Set.Iic x) * Dφ x ∂(volume : Measure K)) =
      ∫ᵛ y : K, Rφ y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  classical
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hDφ.continuousOn
  by_cases hne : Nonempty K
  · obtain ⟨x₀⟩ := hne
    have hM0 : 0 ≤ M := (norm_nonneg (Dφ x₀)).trans (hM x₀ (Set.mem_univ x₀))
    have hRφ_int (ρ : Measure K) [IsFiniteMeasure ρ] : Integrable Rφ ρ :=
      hRφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpart (ρ : Measure K) [IsFiniteMeasure ρ] :
        (∫ x : K, ρ.real (Set.Iic x) * Dφ x ∂(volume : Measure K)) = ∫ y : K, Rφ y ∂ρ := by
      let G : K × K → ℝ := {p : K × K | p.2 ≤ p.1}.indicator (fun p ↦ Dφ p.1)
      have hG_meas : Measurable G :=
        (hDφ.measurable.comp measurable_fst).indicator hcl.measurableSet
      have hG_int : Integrable G ((volume : Measure K).prod ρ) :=
        Integrable.of_bound hG_meas.aestronglyMeasurable M (.of_forall fun p ↦
          (norm_indicator_le_norm_self _ p).trans (hM p.1 (Set.mem_univ _)))
      have hlhs : (∫ x : K, ρ.real (Set.Iic x) * Dφ x ∂(volume : Measure K)) =
          ∫ x : K, ∫ y : K, G (x, y) ∂ρ ∂(volume : Measure K) :=
        integral_congr_ae (.of_forall fun x ↦ by
          change ρ.real (Set.Iic x) * Dφ x = ∫ y : K, G (x, y) ∂ρ
          rw [measureReal_Iic_eq_integral, ← integral_mul_const]
          exact integral_congr_ae (.of_forall fun y ↦ by
            dsimp [G]; by_cases h : y ≤ x <;> simp [h]))
      rw [hlhs, ← integral_prod G hG_int, integral_prod_symm G hG_int]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      change (∫ x : K, G (x, y) ∂(volume : Measure K)) = Rφ y
      have hind : (fun x : K ↦ G (x, y)) = (Set.Ici y).indicator Dφ := by
        ext x; dsimp [G]; by_cases hyx : y ≤ x <;> simp [hyx]
      rw [hind, integral_indicator measurableSet_Ici, hIci y]
    have hfn (x : K) : μ (Set.Iic x) * Dφ x =
        μ.toSignedMeasure.toJordanDecomposition.posPart.real (Set.Iic x) * Dφ x -
          μ.toSignedMeasure.toJordanDecomposition.negPart.real (Set.Iic x) * Dφ x := by
      rw [← sub_mul, apply_Iic_eq_posPart_sub_negPart]
    have hint_part (ρ : Measure K) [IsFiniteMeasure ρ] :
        Integrable (fun x : K ↦ ρ.real (Set.Iic x) * Dφ x) (volume : Measure K) :=
      Integrable.of_bound
        ((stronglyMeasurable_measureReal_Iic ρ hcl).measurable.mul
          hDφ.measurable).aestronglyMeasurable
        (ρ.real Set.univ * M) (.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs (ρ.real _), abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul (measureReal_mono (Set.subset_univ _)) (hM x (Set.mem_univ _))
            (norm_nonneg _) measureReal_nonneg)
    simp_rw [hfn]
    rw [integral_sub (hint_part _) (hint_part _), hpart _, hpart _,
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
        (hRφ_int _)]
  · have : IsEmpty K := not_nonempty_iff.mp hne
    rw [MeasureTheory.integral_of_isEmpty, MeasureTheory.VectorMeasure.integral_of_isEmpty]

end SignedHausdorff

/-! ### 2. Distributional Derivatives, CDFs, Counterexample, and Repaired Theorem 3.2 -/

section UnivariateAbsCont

/-- Zero-extended distributional first derivative of `f : unitInterval → ℝ` as a signed Radon
measure `μ : RadonSignedMeasure unitInterval`. -/
def HasUnitIntervalDistDeriv (f : unitInterval → ℝ)
    (μ : RadonSignedMeasure unitInterval) : Prop :=
  Integrable f volume ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
    -(∫ x : unitInterval, f x * deriv φ (x : ℝ)) =
      ∫ᵛ x : unitInterval, φ (x : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]

/-- Definitional unfolding of `Papers.arxiv_2411_03145.HasUnitIntervalDistDeriv`. -/
theorem hasUnitIntervalDistDeriv_def (f : unitInterval → ℝ)
    (μ : RadonSignedMeasure unitInterval) :
    HasUnitIntervalDistDeriv f μ = (Integrable f volume ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      -(∫ x : unitInterval, f x * deriv φ (x : ℝ)) =
        ∫ᵛ x : unitInterval, φ (x : ℝ)
          ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) := by rfl

@[simp, grind =]
theorem hasUnitIntervalDistDeriv_iff {f : unitInterval → ℝ}
    {μ : RadonSignedMeasure unitInterval} :
    HasUnitIntervalDistDeriv f μ ↔ Integrable f volume ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      -(∫ x : unitInterval, f x * deriv φ (x : ℝ)) =
        ∫ᵛ x : unitInterval, φ (x : ℝ)
          ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by rfl

/-- `f : unitInterval → ℝ` is *piecewise continuous* if it is continuous outside a finite set. -/
def IsPiecewiseContinuousUnitInterval (f : unitInterval → ℝ) : Prop :=
  ∃ S : Finset unitInterval, ∀ x : unitInterval, x ∉ S → ContinuousAt f x

/-- Definitional unfolding of `Papers.arxiv_2411_03145.IsPiecewiseContinuousUnitInterval`. -/
theorem isPiecewiseContinuousUnitInterval_def (f : unitInterval → ℝ) :
    IsPiecewiseContinuousUnitInterval f =
      ∃ S : Finset unitInterval, ∀ x : unitInterval, x ∉ S → ContinuousAt f x := by rfl

@[simp, grind =]
theorem isPiecewiseContinuousUnitInterval_iff {f : unitInterval → ℝ} :
    IsPiecewiseContinuousUnitInterval f ↔
      ∃ S : Finset unitInterval, ∀ x : unitInterval, x ∉ S → ContinuousAt f x := by rfl

/-- Every step indicator `Set.indicator (Set.Iic a) 1` on `unitInterval` is piecewise continuous. -/
theorem isPiecewiseContinuousUnitInterval_indicator_Iic (a : unitInterval) :
    IsPiecewiseContinuousUnitInterval (Set.indicator (Set.Iic a) 1) := by
  refine ⟨{a}, fun x hx ↦ ?_⟩
  rcases (Finset.notMem_singleton.mp hx).lt_or_gt with hlt | hgt
  · have hev : Set.indicator (Set.Iic a) (1 : unitInterval → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy using Set.indicator_of_mem hy.le 1
    exact continuousAt_const.congr hev.symm
  · have hev : Set.indicator (Set.Iic a) (1 : unitInterval → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
        using Set.indicator_of_notMem (not_le_of_gt hy) 1
    exact continuousAt_const.congr hev.symm

/-- Cumulative distribution function `F_μ(x) := μ([0, x])` on `unitInterval`. -/
def unitIntervalCDF (μ : RadonSignedMeasure unitInterval) (x : unitInterval) : ℝ :=
  μ (Set.Iic x)

/-- Definitional unfolding of `Papers.arxiv_2411_03145.unitIntervalCDF`. -/
theorem unitIntervalCDF_def (μ : RadonSignedMeasure unitInterval) :
    unitIntervalCDF μ = fun x : unitInterval ↦ μ (Set.Iic x) := by rfl

@[simp, grind =]
theorem unitIntervalCDF_apply (μ : RadonSignedMeasure unitInterval) (x : unitInterval) :
    unitIntervalCDF μ x = μ (Set.Iic x) := by rfl

/-- Uniform bound `|unitIntervalCDF μ x| ≤ ‖μ‖` on `unitInterval`. -/
theorem abs_unitIntervalCDF_le_norm (μ : RadonSignedMeasure unitInterval) (x : unitInterval) :
    |unitIntervalCDF μ x| ≤ ‖μ‖ :=
  μ.abs_apply_le_norm (Set.Iic x)

/-- `unitIntervalCDF μ` is Borel measurable on `unitInterval`. -/
theorem measurable_unitIntervalCDF (μ : RadonSignedMeasure unitInterval) :
    Measurable (unitIntervalCDF μ) := by
  have hcl : IsClosed {p : unitInterval × unitInterval | p.2 ≤ p.1} :=
    isClosed_le continuous_snd continuous_fst
  rw [unitIntervalCDF_def, funext (apply_Iic_eq_posPart_sub_negPart μ)]
  exact ((stronglyMeasurable_measureReal_Iic _ hcl).sub
    (stronglyMeasurable_measureReal_Iic _ hcl)).measurable

/-- `unitIntervalCDF μ` is Bochner integrable with respect to `volume` on `unitInterval`. -/
theorem integrable_unitIntervalCDF (μ : RadonSignedMeasure unitInterval) :
    Integrable (unitIntervalCDF μ) volume :=
  Integrable.of_bound (measurable_unitIntervalCDF μ).aestronglyMeasurable ‖μ‖
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_unitIntervalCDF_le_norm μ x)

/-- Continuity of `unitIntervalCDF μ` `volume`-almost everywhere on `unitInterval`. -/
theorem ae_continuousAt_unitIntervalCDF (μ : RadonSignedMeasure unitInterval) :
    ∀ᵐ x : unitInterval ∂volume, ContinuousAt (unitIntervalCDF μ) x := by
  let tv : Measure unitInterval := μ.toSignedMeasure.totalVariation
  filter_upwards [compl_mem_ae_iff.mpr (tv.countable_positiveSingletons.measure_zero volume)]
    with x hx
  rw [unitIntervalCDF_def]
  refine continuousAt_cdf_of_null μ
    (not_not.mp ((Measure.mem_positiveSingletons_iff tv x).not.mp hx))
    (fun z hz hzx ↦ ?_) (fun z _ hzx ↦ ?_)
  · filter_upwards [isOpen_Ioi.mem_nhds (lt_of_le_of_ne hzx (Set.mem_compl_singleton_iff.mp hz))]
      with w hw using hw.le
  · filter_upwards [isOpen_Iio.mem_nhds (lt_of_not_ge hzx)] with w hw using not_le_of_gt hw

private lemma tendsto_unitIntervalCDF_of_ge_tendsto (μ : RadonSignedMeasure unitInterval)
    {x : unitInterval} {y : ℕ → unitInterval} (hy_ge : ∀ m : ℕ, x ≤ y m)
    (hy_tend : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun m : ℕ ↦ unitIntervalCDF μ (y m)) atTop (𝓝 (unitIntervalCDF μ x)) := by
  have hrc (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
      Tendsto (fun m : ℕ ↦ ρ.real (Set.Iic (y m))) atTop (𝓝 (ρ.real (Set.Iic x))) := by
    simp_rw [measureReal_Iic_eq_integral]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun _ ↦ (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
      (integrable_const 1)
      (fun m ↦ .of_forall fun z ↦ by by_cases hz : z ∈ Set.Iic (y m) <;> simp [hz])
      (.of_forall fun z ↦ ?_)
    by_cases hzx : z ≤ x
    · exact tendsto_const_nhds.congr fun m ↦ by
        rw [Set.indicator_of_mem hzx, Set.indicator_of_mem (hzx.trans (hy_ge m))]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy_tend.eventually (isOpen_Iio.mem_nhds (lt_of_not_ge hzx))] with m hm
      rw [Set.indicator_of_notMem hzx, Set.indicator_of_notMem (not_le_of_gt hm)]
  simp_rw [unitIntervalCDF_apply, apply_Iic_eq_posPart_sub_negPart]
  exact (hrc _).sub (hrc _)

private lemma exists_mem_Ioo_of_ae {a b : unitInterval} (hab : a < b) {P : unitInterval → Prop}
    (hP : ∀ᵐ z : unitInterval ∂volume, P z) : ∃ z ∈ Set.Ioo a b, P z := by
  have hpos : 0 < volume (Set.Ioo a b) := by
    rw [unitInterval.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab))
  by_contra! hall
  have hsub : Set.Ioo a b ⊆ {z : unitInterval | P z}ᶜ := fun z hz hPz ↦ hall z hz hPz
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hP))

private lemma exists_seq_right_of_ae (x : unitInterval) (hx_lt : (x : ℝ) < 1)
    {P : unitInterval → Prop} (hP : ∀ᵐ z : unitInterval ∂volume, P z) :
    ∃ y : ℕ → unitInterval, (∀ m, x ≤ y m) ∧ Tendsto y atTop (𝓝 x) ∧ ∀ m, P (y m) := by
  have hex (m : ℕ) : ∃ ym : unitInterval, x ≤ ym ∧ (ym : ℝ) < (x : ℝ) + 1 / ((m : ℝ) + 1) ∧
      P ym := by
    let b : unitInterval := ⟨min 1 ((x : ℝ) + 1 / ((m : ℝ) + 1)),
      le_min zero_le_one (add_nonneg x.2.1 (by positivity)), min_le_left _ _⟩
    obtain ⟨ym, hym_ioo, hym_P⟩ := exists_mem_Ioo_of_ae
      (Subtype.coe_lt_coe.mp (lt_min hx_lt (lt_add_of_pos_right _ (by positivity))) : x < b) hP
    exact ⟨ym, hym_ioo.1.le, (Subtype.coe_lt_coe.mpr hym_ioo.2).trans_le (min_le_right _ _),
      hym_P⟩
  choose y hy_ge hy_lt hy_P using hex
  have hupper : Tendsto (fun m : ℕ ↦ (x : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (x : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨y, hy_ge, tendsto_subtype_rng.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper (fun m ↦ hy_ge m) (fun m ↦ (hy_lt m).le)), hy_P⟩

private lemma setIntegral_Ici_deriv_unitInterval {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (y : unitInterval) :
    (∫ x in Set.Ici y, deriv φ (x : ℝ) ∂(volume : Measure unitInterval)) = φ 1 - φ (y : ℝ) := by
  have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Icc (y : ℝ) 1 = Set.Ici y := by
    rw [← Set.image_subtype_val_Icc_Ici y, Set.preimage_image_eq _ Subtype.val_injective]
  calc (∫ x in Set.Ici y, deriv φ (x : ℝ) ∂(volume : Measure unitInterval))
      = ∫ x in (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Icc (y : ℝ) 1,
          deriv φ (x : ℝ) ∂(volume : Measure unitInterval) := by rw [hpre]
    _ = ∫ t in Set.Icc (y : ℝ) 1, deriv φ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
          rw [← unitInterval.measurePreserving_coe.setIntegral_preimage_emb
            unitInterval.measurableEmbedding_coe (fun t ↦ deriv φ t) (Set.Icc (y : ℝ) 1)]
    _ = ∫ t in (y : ℝ)..1, deriv φ t := by
          rw [Measure.restrict_restrict measurableSet_Icc,
            Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc y.2.1 le_rfl),
            intervalIntegral.integral_of_le y.2.2, MeasureTheory.integral_Icc_eq_integral_Ioc]
    _ = φ 1 - φ (y : ℝ) := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hφ.differentiable (by simp) t).hasDerivAt)
          ((hφ.continuous_deriv (by simp)).intervalIntegrable (y : ℝ) 1)

/-- Fubini integration-by-parts formula for `unitIntervalCDF μ` against any `φ ∈ C^∞(ℝ)`. -/
theorem integral_unitIntervalCDF_mul_deriv (μ : RadonSignedMeasure unitInterval)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x : unitInterval, unitIntervalCDF μ x * deriv φ (x : ℝ)) =
      φ 1 * μ Set.univ - ∫ᵛ y : unitInterval, φ (y : ℝ)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  have hcl : IsClosed {p : unitInterval × unitInterval | p.2 ≤ p.1} :=
    isClosed_le continuous_snd continuous_fst
  have hφ_int (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
      Integrable (fun y : unitInterval ↦ φ (y : ℝ)) ρ :=
    (hφ.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub_int (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
      Integrable (fun y : unitInterval ↦ φ 1 - φ (y : ℝ)) ρ :=
    (integrable_const (φ 1)).sub (hφ_int ρ)
  have h1 := integral_cdf_mul_of_setIntegral_Ici hcl μ
    (Dφ := fun x : unitInterval ↦ deriv φ (x : ℝ))
    (Rφ := fun y : unitInterval ↦ φ 1 - φ (y : ℝ))
    ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val)
    (continuous_const.sub (hφ.continuous.comp continuous_subtype_val))
    (setIntegral_Ici_deriv_unitInterval hφ)
  change (∫ x : unitInterval, μ (Set.Iic x) * deriv φ (x : ℝ)) = _
  rw [h1, VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
      (hsub_int _), integral_sub (integrable_const (φ 1)) (hφ_int _),
    integral_sub (integrable_const (φ 1)) (hφ_int _), integral_const, integral_const,
    smul_eq_mul, smul_eq_mul,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
      (hφ_int _), ← RadonSignedMeasure.coe_toSignedMeasure,
    μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  ring

/-- When `μ Set.univ = 0`, `unitIntervalCDF μ` has zero-extended distributional derivative `μ`. -/
theorem hasUnitIntervalDistDeriv_unitIntervalCDF {μ : RadonSignedMeasure unitInterval}
    (hμ0 : μ Set.univ = 0) : HasUnitIntervalDistDeriv (unitIntervalCDF μ) μ :=
  ⟨integrable_unitIntervalCDF μ, fun φ hφ ↦ by
    rw [integral_unitIntervalCDF_mul_deriv μ hφ, hμ0, mul_zero, zero_sub, neg_neg]⟩

/-- When `μ` represents `momentDeriv 1 s` on `unitInterval`, `unitIntervalCDF μ` has zero-extended
distributional derivative `μ` and power moments equal to `s`. -/
theorem unitIntervalCDF_distDeriv_and_moments {s : ℕ → ℝ}
    {μ : RadonSignedMeasure unitInterval}
    (hμ : ∀ k : ℕ, momentDeriv 1 s k = ∫ᵛ y : unitInterval, (y : ℝ) ^ k
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) :
    HasUnitIntervalDistDeriv (unitIntervalCDF μ) μ ∧
      ∀ i : ℕ, s i = ∫ x : unitInterval, (x : ℝ) ^ i * unitIntervalCDF μ x := by
  have hμ0 : μ Set.univ = 0 := by
    have h0 := hμ 0; rw [momentDeriv_one_zero] at h0; simp only [pow_zero] at h0
    rwa [integral_one_radonSignedMeasure, eq_comm] at h0
  have hdd := hasUnitIntervalDistDeriv_unitIntervalCDF hμ0
  refine ⟨hdd, fun i ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ t ^ (i + 1) / (i + 1 : ℝ)
  have hφ_deriv (t : ℝ) : deriv φ t = t ^ i := by
    rw [((hasDerivAt_pow (i + 1) t).div_const (i + 1 : ℝ)).deriv, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]
  have htest := hdd.2 φ ((contDiff_id.pow (i + 1)).div_const (i + 1 : ℝ))
  simp_rw [hφ_deriv] at htest
  have hpow_int (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
      Integrable (fun x : unitInterval ↦ (x : ℝ) ^ (i + 1)) ρ :=
    (continuous_subtype_val.pow (i + 1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrhs : ∫ᵛ x : unitInterval, φ (x : ℝ)
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] = -s i := by
    rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
      ((hpow_int _).div_const _), integral_div, integral_div, ← sub_div,
      ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
        μ.toSignedMeasure (hpow_int _), ← hμ (i + 1), momentDeriv_one_succ,
      neg_div, mul_div_cancel_left₀ _ (by positivity)]
  rw [hrhs, neg_inj] at htest
  simpa [mul_comm] using htest.symm

/-- Conversely, if `HasUnitIntervalDistDeriv f μ` holds and `f` has power moments `s`, then `μ`
represents `momentDeriv 1 s`. -/
theorem represents_momentDeriv_one_of_hasUnitIntervalDistDeriv {s : ℕ → ℝ}
    {f : unitInterval → ℝ} {μ : RadonSignedMeasure unitInterval}
    (hdd : HasUnitIntervalDistDeriv f μ)
    (hs : ∀ i : ℕ, s i = ∫ x : unitInterval, (x : ℝ) ^ i * f x) (k : ℕ) :
    momentDeriv 1 s k = ∫ᵛ x : unitInterval, (x : ℝ) ^ k
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  rcases k with _ | i
  · rw [momentDeriv_one_zero]; simpa using hdd.2 (fun _ ↦ 1) contDiff_const
  · rw [momentDeriv_one_succ, hs i]
    have htest := hdd.2 (fun t : ℝ ↦ t ^ (i + 1)) (contDiff_id.pow (i + 1))
    have hd (t : ℝ) : deriv (fun u : ℝ ↦ u ^ (i + 1)) t = (i + 1 : ℝ) * t ^ i := by
      rw [(hasDerivAt_pow (i + 1) t).deriv]; simp [Nat.cast_add, Nat.cast_one]
    simp_rw [hd] at htest; rw [← htest]
    have hfn : (fun x : unitInterval ↦ f x * ((i + 1 : ℝ) * (x : ℝ) ^ i)) =
        fun x : unitInterval ↦ (i + 1 : ℝ) * ((x : ℝ) ^ i * f x) := by ext; ring
    rw [hfn, integral_const_mul]

/-- **Sharp Repaired Theorem 3.2**: `s : ℕ → ℝ` is the moment sequence of
a bounded, `volume`-a.e. continuous `f : unitInterval → ℝ` with `HasUnitIntervalDistDeriv f μ` iff
both `bernsteinL1Sum s d` and `bernsteinL1Sum (momentDeriv 1 s) d` are uniformly bounded in `d`. -/
theorem absCont_unitInterval_iff (s : ℕ → ℝ) :
    (∃ f : unitInterval → ℝ,
      AEStronglyMeasurable f volume ∧
        BddAbove (Set.range fun x : unitInterval ↦ |f x|) ∧
        (∀ᵐ x : unitInterval ∂volume, ContinuousAt f x) ∧
        (∃ μ : RadonSignedMeasure unitInterval, HasUnitIntervalDistDeriv f μ) ∧
        ∀ i : ℕ, s i = ∫ x : unitInterval, (x : ℝ) ^ i * f x) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
        bernsteinL1Sum s d < C ∧ bernsteinL1Sum (momentDeriv 1 s) d < C) := by
  constructor
  · rintro ⟨f, _, _, _, ⟨μ, hdd⟩, hs⟩
    let ν := RadonSignedMeasure.ofSignedMeasure (measureIota volume f)
    obtain ⟨C₁, hC₁, hB₁⟩ := exists_bound_bernsteinL1Sum_of_radon (s := s) (μ := ν) fun i ↦ by
      simp only [ν, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, measureIota_def]
      rw [VectorMeasure.integral_mul_withDensityᵥ hdd.1, hs i]
    obtain ⟨C₂, _, hB₂⟩ := exists_bound_bernsteinL1Sum_of_radon
      (represents_momentDeriv_one_of_hasUnitIntervalDistDeriv hdd hs)
    exact ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun d ↦
      ⟨(hB₁ d).trans_le (le_max_left _ _), (hB₂ d).trans_le (le_max_right _ _)⟩⟩
  · rintro ⟨C, hC, hB⟩
    obtain ⟨μ, hμ, -⟩ := (signed_hausdorff_radonSignedMeasure_unitInterval (momentDeriv 1 s)).mpr
      ⟨C, hC, fun d ↦ (hB d).2⟩
    obtain ⟨hdd, hs⟩ := unitIntervalCDF_distDeriv_and_moments hμ
    exact ⟨unitIntervalCDF μ, (measurable_unitIntervalCDF μ).aestronglyMeasurable,
      ⟨‖μ‖, by rintro _ ⟨x, rfl⟩; exact abs_unitIntervalCDF_le_norm μ x⟩,
      ae_continuousAt_unitIntervalCDF μ, ⟨μ, hdd⟩, hs⟩

/-- Nonnegativity addendum to Theorem 3.2: Bernstein nonnegativity of `s` implies `0 ≤ f`
`volume`-almost everywhere and `0 ≤ unitIntervalCDF μ` everywhere on `unitInterval`. -/
theorem absCont_unitInterval_nonneg {s : ℕ → ℝ} {f : unitInterval → ℝ}
    {μ : RadonSignedMeasure unitInterval} (hf : Integrable f volume)
    (hs : ∀ i : ℕ, s i = ∫ x : unitInterval, (x : ℝ) ^ i * f x)
    (hμ : ∀ k : ℕ, momentDeriv 1 s k = ∫ᵛ y : unitInterval, (y : ℝ) ^ k
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure])
    (hpos : ∀ k l : ℕ,
      0 ≤ TauCeti.hausdorffPolyFunctional s (Polynomial.X ^ k * (1 - Polynomial.X) ^ l)) :
    (∀ᵐ x : unitInterval ∂volume, 0 ≤ f x) ∧ ∀ x : unitInterval, 0 ≤ unitIntervalCDF μ x := by
  have hae_f := ae_nonneg_of_hausdorffPolyFunctional_bernstein_nonneg hf hs hpos
  obtain ⟨hdd_F, hs_F⟩ := unitIntervalCDF_distDeriv_and_moments hμ
  have hae_F := ae_nonneg_of_hausdorffPolyFunctional_bernstein_nonneg hdd_F.1 hs_F hpos
  refine ⟨hae_f, fun x ↦ ?_⟩
  by_cases hx1 : x = 1
  · subst hx1
    have hIic1 : Set.Iic (1 : unitInterval) = Set.univ :=
      Set.eq_univ_of_forall fun y : unitInterval ↦ y.2.2
    rw [unitIntervalCDF_apply, hIic1]
    have h0 := hμ 0; rw [momentDeriv_one_zero] at h0; simp only [pow_zero] at h0
    rw [integral_one_radonSignedMeasure] at h0; exact h0.symm.ge
  · have hx_lt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 (Subtype.coe_ne_coe.mpr hx1)
    obtain ⟨y, hy_ge, hy_tend, hy_nn⟩ := exists_seq_right_of_ae x hx_lt hae_F
    exact ge_of_tendsto (tendsto_unitIntervalCDF_of_ge_tendsto μ hy_ge hy_tend) (.of_forall hy_nn)

private def evalSetCLM (A : Set unitInterval) : RadonSignedMeasure unitInterval →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ν ↦ ν A, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun ν ↦ by rw [Real.norm_eq_abs, one_mul]; exact ν.abs_apply_le_norm A)

/-- **Counterexample for Theorem 3.2**: a signed Radon measure
supported on `ℚ ∩ (0, 1)` together with `{1}` yields a moment sequence `s` satisfying both
Bernstein bounds of Theorem 3.2 (ii) that admits NO piecewise continuous representing density on
`unitInterval`. -/
theorem absCont_piecewiseContinuous_counterexample :
    ∃ s : ℕ → ℝ,
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
        bernsteinL1Sum s d < C ∧ bernsteinL1Sum (momentDeriv 1 s) d < C) ∧
      ¬ ∃ f : unitInterval → ℝ,
        IsPiecewiseContinuousUnitInterval f ∧ Integrable f volume ∧
          ∀ i : ℕ, s i = ∫ x : unitInterval, (x : ℝ) ^ i * f x := by
  let RatIoo := {r : ℚ // 0 < r ∧ r < 1}
  have : Nonempty RatIoo := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨enumRat, henum_surj⟩ := exists_surjective_nat RatIoo
  let q : ℕ → unitInterval := fun m ↦
    ⟨((enumRat m : ℚ) : ℝ), le_of_lt (by exact_mod_cast (enumRat m).2.1),
      le_of_lt (by exact_mod_cast (enumRat m).2.2)⟩
  let u : ℕ → RadonSignedMeasure unitInterval := fun m ↦
    ((1 / 2 : ℝ) ^ (m + 1)) • (RadonSignedMeasure.dirac (q m) - RadonSignedMeasure.dirac 1)
  have hu_sum : Summable u := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
    calc ‖u m‖ ≤ (1 / 2 : ℝ) ^ (m + 1) * (‖RadonSignedMeasure.dirac (q m)‖ +
            ‖RadonSignedMeasure.dirac (1 : unitInterval)‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = (1 / 2 : ℝ) ^ m := by
          rw [RadonSignedMeasure.norm_dirac, RadonSignedMeasure.norm_dirac, pow_succ]; ring)
    summable_geometric_two).of_norm
  let μ : RadonSignedMeasure unitInterval := ∑' m : ℕ, u m
  have hμ_apply (A : Set unitInterval) : μ A = ∑' m : ℕ, u m A := (evalSetCLM A).map_tsum hu_sum
  have hμ_univ : μ Set.univ = 0 := by
    rw [hμ_apply]; simp [u, RadonSignedMeasure.dirac_apply _ MeasurableSet.univ]
  let F : unitInterval → ℝ := unitIntervalCDF μ
  let s : ℕ → ℝ := fun i ↦ ∫ x : unitInterval, (x : ℝ) ^ i * F x
  refine ⟨s, (absCont_unitInterval_iff s).mp
    ⟨F, (measurable_unitIntervalCDF μ).aestronglyMeasurable,
      ⟨‖μ‖, by rintro _ ⟨x, rfl⟩; exact abs_unitIntervalCDF_le_norm μ x⟩,
      ae_continuousAt_unitIntervalCDF μ, ⟨μ, hasUnitIntervalDistDeriv_unitIntervalCDF hμ_univ⟩,
      fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨f, ⟨S, hS_cont⟩, hf_int, hmom⟩
  have hae : f =ᵐ[volume] F :=
    ae_eq_of_forall_integral_pow_mul_eq hf_int (integrable_unitIntervalCDF μ)
      fun i ↦ (hmom i).symm
  let pt : ℕ → RatIoo := fun k ↦ ⟨1 / ((k : ℚ) + 2), by positivity,
    (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℚ) k])⟩
  let emb : ℕ ↪ unitInterval :=
    ⟨fun k ↦ ⟨((pt k : ℚ) : ℝ), le_of_lt (by exact_mod_cast (pt k).2.1),
      le_of_lt (by exact_mod_cast (pt k).2.2)⟩, fun k₁ k₂ heq ↦ by
      have h1 : (((k₁ : ℝ) + 2))⁻¹ = (((k₂ : ℝ) + 2))⁻¹ := by
        simpa [pt, one_div] using congrArg Subtype.val heq
      exact_mod_cast add_right_cancel (inv_inj.mp h1)⟩
  have hemb (k : ℕ) : (emb k : ℝ) = ((pt k : ℚ) : ℝ) := rfl
  have hcard : S.card < ((Finset.range (S.card + 1)).map emb).card := by simp
  obtain ⟨y₀, hy₀_map, hy₀_notS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k₀, _, rfl⟩ := Finset.mem_map.mp hy₀_map
  obtain ⟨m₀, hm₀⟩ := henum_surj (pt k₀)
  have hqm₀ : q m₀ = emb k₀ := Subtype.ext (by simp [q, hm₀, hemb])
  have hq_notS : q m₀ ∉ S := hqm₀ ▸ hy₀_notS
  have hq_pos : 0 < (q m₀ : ℝ) := by rw [hqm₀, hemb]; exact_mod_cast (pt k₀).2.1
  have hq_lt1 : (q m₀ : ℝ) < 1 := by rw [hqm₀, hemb]; exact_mod_cast (pt k₀).2.2
  have hF_lt1 (x : unitInterval) (hx1 : (x : ℝ) < 1) :
      F x = ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * (Set.Iic x).indicator 1 (q m) := by
    rw [show F x = μ (Set.Iic x) from rfl, hμ_apply]
    refine tsum_congr fun m ↦ ?_
    have h1_not : (1 : unitInterval) ∉ Set.Iic x := fun h1x ↦ hx1.not_ge h1x
    simp [u, RadonSignedMeasure.dirac_apply _ measurableSet_Iic, Set.indicator_of_notMem h1_not]
  have hw_sum (x : unitInterval) :
      Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) * (Set.Iic x).indicator 1 (q m)) :=
    Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (by positivity) (by by_cases h : q m ≤ x <;> simp [h]))
      (fun m ↦ by
        have hi : (Set.Iic x).indicator (1 : unitInterval → ℝ) (q m) ≤ 1 := by
          by_cases h : q m ≤ x <;> simp [h]
        exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by rw [pow_succ, mul_one]))
      (summable_geometric_two.mul_right (1 / 2))
  let jump : ℝ := (1 / 2 : ℝ) ^ (m₀ + 1)
  have hjump_pos : 0 < jump := by positivity
  have hF_left (x : unitInterval) (hxq : x < q m₀) : F x ≤ F (q m₀) - jump := by
    have hx_lt1 : (x : ℝ) < 1 := (Subtype.coe_lt_coe.mpr hxq).trans hq_lt1
    have hdiff : F (q m₀) - F x = ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) *
        ((Set.Iic (q m₀)).indicator 1 (q m) - (Set.Iic x).indicator 1 (q m)) := by
      rw [hF_lt1 (q m₀) hq_lt1, hF_lt1 x hx_lt1, ← (hw_sum (q m₀)).tsum_sub (hw_sum x)]
      exact tsum_congr fun m ↦ (mul_sub _ _ _).symm
    have hsum_d : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) *
        ((Set.Iic (q m₀)).indicator 1 (q m) - (Set.Iic x).indicator 1 (q m))) := by
      simpa only [mul_sub] using (hw_sum (q m₀)).sub (hw_sum x)
    have hge := hsum_d.le_tsum m₀ fun m _ ↦ mul_nonneg (by positivity) (sub_nonneg.mpr
      (Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hxq.le)
        (fun _ ↦ zero_le_one) (q m)))
    have hm₀_t : (1 / 2 : ℝ) ^ (m₀ + 1) *
        ((Set.Iic (q m₀)).indicator 1 (q m₀) - (Set.Iic x).indicator 1 (q m₀)) = jump := by
      rw [Set.indicator_of_mem le_rfl, Set.indicator_of_notMem (not_le_of_gt hxq)]; simp [jump]
    linarith
  have hF_right (y : unitInterval) (hqy : q m₀ ≤ y) (hy1 : (y : ℝ) < 1) : F (q m₀) ≤ F y := by
    rw [hF_lt1 (q m₀) hq_lt1, hF_lt1 y hy1]
    exact (hw_sum (q m₀)).tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left
      (Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hqy)
        (fun _ ↦ zero_le_one) (q m)) (by positivity)) (hw_sum y)
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousAt_iff.mp (hS_cont (q m₀) hq_notS) (jump / 3) (by positivity)
  let u_lo : unitInterval := ⟨max 0 ((q m₀ : ℝ) - η / 2), le_max_left _ _,
    max_le zero_le_one (by linarith)⟩
  let u_hi : unitInterval := ⟨min ((q m₀ : ℝ) + η / 2) (((q m₀ : ℝ) + 1) / 2),
    le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
  obtain ⟨z₁, hz₁_ioo, hz₁_eq⟩ := exists_mem_Ioo_of_ae
    (Subtype.coe_lt_coe.mp (max_lt hq_pos (by linarith)) : u_lo < q m₀) hae
  obtain ⟨z₂, hz₂_ioo, hz₂_eq⟩ := exists_mem_Ioo_of_ae
    (Subtype.coe_lt_coe.mp (lt_min (by linarith) (by linarith)) : q m₀ < u_hi) hae
  have hd₁ : dist z₁ (q m₀) < η := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hz₁_ioo.2))]
    have : (u_lo : ℝ) < (z₁ : ℝ) := hz₁_ioo.1
    linarith [le_max_right (0 : ℝ) ((q m₀ : ℝ) - η / 2)]
  have hd₂ : dist z₂ (q m₀) < η := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hz₂_ioo.1))]
    have : (z₂ : ℝ) < (u_hi : ℝ) := hz₂_ioo.2
    linarith [min_le_left ((q m₀ : ℝ) + η / 2) (((q m₀ : ℝ) + 1) / 2)]
  have hf₁ := hη hd₁; rw [Real.dist_eq, hz₁_eq] at hf₁
  have hf₂ := hη hd₂; rw [Real.dist_eq, hz₂_eq] at hf₂
  have hz₂_lt1 : (z₂ : ℝ) < 1 :=
    (Subtype.coe_lt_coe.mpr hz₂_ioo.2).trans_le ((min_le_right _ _).trans (by linarith))
  linarith [hF_left z₁ hz₁_ioo.2, hF_right z₂ hz₂_ioo.1.le hz₂_lt1,
    (abs_lt.mp hf₁).1, (abs_lt.mp hf₂).2]

end UnivariateAbsCont

/-! ### 3. Boundary-Singularity and Oscillatory Non-Examples -/

section Counterexamples

/-- Density `f(x) = x^{-1/4}` on `(0, 1]` and `0` elsewhere. -/
def counter1Density (x : ℝ) : ℝ :=
  if x ∈ Set.Ioc (0 : ℝ) 1 then x ^ (-(1 / 4 : ℝ)) else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.counter1Density`. -/
theorem counter1Density_def :
    counter1Density = fun x : ℝ ↦ if x ∈ Set.Ioc (0 : ℝ) 1 then x ^ (-(1 / 4 : ℝ)) else 0 := by rfl

@[simp, grind =]
theorem counter1Density_apply (x : ℝ) :
    counter1Density x = if x ∈ Set.Ioc (0 : ℝ) 1 then x ^ (-(1 / 4 : ℝ)) else 0 := by rfl

/-- Power moment sequence of `counter1Density` on `[0, 1]`. -/
def counter1Moments (i : ℕ) : ℝ :=
  ∫ x : unitInterval, (x : ℝ) ^ i * counter1Density (x : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2411_03145.counter1Moments`. -/
theorem counter1Moments_def :
    counter1Moments = fun i : ℕ ↦ ∫ x : unitInterval, (x : ℝ) ^ i * counter1Density (x : ℝ) := by
  rfl

@[simp, grind =]
theorem counter1Moments_apply (i : ℕ) :
    counter1Moments i = ∫ x : unitInterval, (x : ℝ) ^ i * counter1Density (x : ℝ) := by rfl

/-- **Example 3.3**: `counter1Density` is integrable on `[0, 1]`, has
classical derivative `-(1 / 4) x^{-5/4}` on `(0, 1)`, its derivative is not integrable on `(0, 1)`,
and `momentDeriv 1 counter1Moments` has unbounded Bernstein $L^1$ sums. -/
theorem counter1_integrableOn_and_not_deriv_integrableOn :
    IntegrableOn counter1Density (Set.Icc 0 1) volume ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt counter1Density (-(1 / 4 : ℝ) * x ^ (-(5 / 4 : ℝ))) x) ∧
      ¬ IntegrableOn (fun x : ℝ ↦ -(1 / 4 : ℝ) * x ^ (-(5 / 4 : ℝ))) (Set.Ioo 0 1) volume ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
        bernsteinL1Sum (momentDeriv 1 counter1Moments) d < C) := by
  have hint_icc : IntegrableOn counter1Density (Set.Icc 0 1) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)).congr_fun
      (fun x hx ↦ (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hx.1, hx.2.le⟩)).symm)
      measurableSet_Ioo
  have hderiv (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt counter1Density (-(1 / 4 : ℝ) * x ^ (-(5 / 4 : ℝ))) x := by
    have hev : counter1Density =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        using ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨ht.1, ht.2.le⟩)
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 4 : ℝ)) (Or.inl hx.1.ne')
    rw [show (-(1 / 4 : ℝ)) - 1 = -(5 / 4 : ℝ) by norm_num] at hd
    exact hd.congr_of_eventuallyEq hev
  have hnot_int :
      ¬ IntegrableOn (fun x : ℝ ↦ -(1 / 4 : ℝ) * x ^ (-(5 / 4 : ℝ))) (Set.Ioo 0 1) volume := by
    intro hint
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(5 / 4 : ℝ))) (Set.Ioo 0 1) volume := by
      simpa [IntegrableOn, ← mul_assoc] using hint.const_mul (-4 : ℝ)
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow]
  have hnot_bern :
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum (momentDeriv 1 counter1Moments) d < C) := by
    rintro ⟨C, hC, hB⟩
    obtain ⟨μ, hμ, -⟩ := (signed_hausdorff_radonSignedMeasure_unitInterval
      (momentDeriv 1 counter1Moments)).mpr ⟨C, hC, hB⟩
    obtain ⟨hdd_F, hs_F⟩ := unitIntervalCDF_distDeriv_and_moments hμ
    have hint_unit : Integrable (fun x : unitInterval ↦ counter1Density (x : ℝ)) volume :=
      (unitInterval.measurePreserving_coe.integrable_comp_emb
        unitInterval.measurableEmbedding_coe).mpr hint_icc
    have hae : (fun x : unitInterval ↦ counter1Density (x : ℝ)) =ᵐ[volume] unitIntervalCDF μ :=
      ae_eq_of_forall_integral_pow_mul_eq hint_unit hdd_F.1
        fun i ↦ (counter1Moments_apply i).symm.trans (hs_F i)
    let M : ℝ := max ‖μ‖ 1 + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (1 / 2) (M ^ (-4 : ℝ))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hM_pos _)
    let b : unitInterval := ⟨δ, hδ_pos.le, ((min_le_left _ _).trans_lt (by norm_num)).le⟩
    obtain ⟨x, hx_ioo, hx_eq⟩ := exists_mem_Ioo_of_ae
      (Subtype.coe_lt_coe.mp hδ_pos : (0 : unitInterval) < b) hae
    dsimp only at hx_eq
    have hx0 : 0 < (x : ℝ) := hx_ioo.1
    have hx_le_M4 : (x : ℝ) ≤ M ^ (-4 : ℝ) :=
      (Subtype.coe_lt_coe.mpr hx_ioo.2).le.trans (min_le_right _ _)
    have hge_M : M ≤ (x : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hx0 hx_le_M4 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      rwa [← Real.rpow_mul hM_pos.le, show (-4 : ℝ) * -(1 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h1
    have hval : counter1Density (x : ℝ) = (x : ℝ) ^ (-(1 / 4 : ℝ)) :=
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hx0, x.2.2⟩)
    have hle_c : counter1Density (x : ℝ) ≤ ‖μ‖ := by
      rw [hx_eq]; exact (le_abs_self _).trans (abs_unitIntervalCDF_le_norm μ x)
    linarith [le_max_left ‖μ‖ 1]
  exact ⟨hint_icc, hderiv, hnot_int, hnot_bern⟩

/-- Oscillatory continuous density `f(x) = x sin(x^{-2})` (`0` at `0`). -/
def counter2Density (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.sin (x ^ (-2 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2411_03145.counter2Density`. -/
theorem counter2Density_def :
    counter2Density = fun x : ℝ ↦ if x = 0 then 0 else x * Real.sin (x ^ (-2 : ℝ)) := by rfl

@[simp, grind =]
theorem counter2Density_apply (x : ℝ) :
    counter2Density x = if x = 0 then 0 else x * Real.sin (x ^ (-2 : ℝ)) := by rfl

/-- Power moment sequence of `counter2Density` on `[0, 1]`. -/
def counter2Moments (i : ℕ) : ℝ :=
  ∫ x : unitInterval, (x : ℝ) ^ i * counter2Density (x : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2411_03145.counter2Moments`. -/
theorem counter2Moments_def :
    counter2Moments = fun i : ℕ ↦ ∫ x : unitInterval, (x : ℝ) ^ i * counter2Density (x : ℝ) := by
  rfl

@[simp, grind =]
theorem counter2Moments_apply (i : ℕ) :
    counter2Moments i = ∫ x : unitInterval, (x : ℝ) ^ i * counter2Density (x : ℝ) := by rfl

private lemma hasDerivAt_counter2Density {x : ℝ} (hx : 0 < x) :
    HasDerivAt counter2Density
      (Real.sin (x ^ (-2 : ℝ)) - 2 * x ^ (-2 : ℝ) * Real.cos (x ^ (-2 : ℝ))) x := by
  have hev : counter2Density =ᶠ[𝓝 x] fun t : ℝ ↦ t * Real.sin (t ^ (-2 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      using ite_eq_right_iff.mpr fun h0 ↦ False.elim (ht.ne' h0)
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-2 : ℝ)) ((-2 : ℝ) * x ^ (-3 : ℝ)) x := by
    simpa [show (-2 : ℝ) - 1 = -3 by norm_num] using
      Real.hasDerivAt_rpow_const (x := x) (p := -2) (Or.inl hx.ne')
  have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.sin (t ^ (-2 : ℝ)))
      (1 * Real.sin (x ^ (-2 : ℝ)) +
        x * (Real.cos (x ^ (-2 : ℝ)) * ((-2 : ℝ) * x ^ (-3 : ℝ)))) x :=
    (hasDerivAt_id x).mul ((Real.hasDerivAt_sin _).comp x hrpow)
  have hmul_x : x * x ^ (-3 : ℝ) = x ^ (-2 : ℝ) := by
    calc x * x ^ (-3 : ℝ) = x ^ (1 : ℝ) * x ^ (-3 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + (-3 : ℝ)) := (Real.rpow_add hx 1 (-3)).symm
      _ = x ^ (-2 : ℝ) := by norm_num
  have hval : 1 * Real.sin (x ^ (-2 : ℝ)) +
      x * (Real.cos (x ^ (-2 : ℝ)) * ((-2 : ℝ) * x ^ (-3 : ℝ))) =
      Real.sin (x ^ (-2 : ℝ)) - 2 * x ^ (-2 : ℝ) * Real.cos (x ^ (-2 : ℝ)) := by
    linear_combination -2 * Real.cos (x ^ (-2 : ℝ)) * hmul_x
  rw [hval] at hmul; exact hmul.congr_of_eventuallyEq hev

/-- **Counterexample Witness for Example 3.4 (`\label{exm:counter2}`, line 598)**: at
`x = 1 / √π ∈ (0, 1)`, `deriv counter2Density x = 2 π ≠ 0`, whereas the compiled formula
`sin(x^{-2}) - 2 x^{-2} sin(x^{-2})` evaluates to `0`. -/
theorem counter2_compiled_deriv_typo_counterexample :
    let x : ℝ := 1 / Real.sqrt Real.pi
    x ∈ Set.Ioo (0 : ℝ) 1 ∧
      deriv counter2Density x = 2 * Real.pi ∧
      deriv counter2Density x ≠
        Real.sin (x ^ (-2 : ℝ)) - 2 * x ^ (-2 : ℝ) * Real.sin (x ^ (-2 : ℝ)) := by
  intro x
  have hpi_gt1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hpi_pos : 0 < Real.pi := by linarith
  have hsqrt_gt1 : 1 < Real.sqrt Real.pi := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hx_pos : 0 < x := div_pos zero_lt_one (zero_lt_one.trans hsqrt_gt1)
  have hx_lt1 : x < 1 := (div_lt_one (zero_lt_one.trans hsqrt_gt1)).mpr hsqrt_gt1
  have hxm2 : x ^ (-2 : ℝ) = Real.pi := by
    dsimp [x]
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hpi_pos.le, ← Real.rpow_mul hpi_pos.le]
    norm_num
  have hd := (hasDerivAt_counter2Density hx_pos).deriv
  rw [hxm2, Real.sin_pi, Real.cos_pi] at hd
  have hd_eq : deriv counter2Density x = 2 * Real.pi := by linarith
  refine ⟨⟨hx_pos, hx_lt1⟩, hd_eq, ?_⟩
  rw [hd_eq, hxm2, Real.sin_pi]; linarith

private lemma exists_disjoint_oscillation_counter2Density (M : ℝ) :
    ∃ (N : ℕ) (a b : Fin N → ℝ),
      (∀ k : Fin N, 0 < a k ∧ a k < b k ∧ b k < 1) ∧
        Pairwise (fun k l : Fin N ↦ Disjoint (Set.Icc (a k) (b k)) (Set.Icc (a l) (b l))) ∧
        M < ∑ k : Fin N, |counter2Density (b k) - counter2Density (a k)| := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop) (4 * max M 0 + 1))
  let a : Fin N → ℝ := fun k ↦ 1 / Real.sqrt ((2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi)
  let b : Fin N → ℝ := fun k ↦ 1 / Real.sqrt ((2 * ((k : ℝ) + 1)) * Real.pi)
  have hpi_gt3 := Real.pi_gt_three
  have hpi_lt4 := Real.pi_lt_four
  have hab_in (k : Fin N) : 0 < a k ∧ a k < b k ∧ b k < 1 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hs1 : 1 < Real.sqrt ((2 * ((k : ℝ) + 1)) * Real.pi) := by
      rw [Real.lt_sqrt zero_le_one, one_pow]; nlinarith
    have hs2 : Real.sqrt ((2 * ((k : ℝ) + 1)) * Real.pi) <
        Real.sqrt ((2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi) :=
      Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    exact ⟨div_pos zero_lt_one (by linarith), one_div_lt_one_div_of_lt (by linarith) hs2,
      (div_lt_one (by linarith)).mpr hs1⟩
  have hdisj : Pairwise (fun k l : Fin N ↦
      Disjoint (Set.Icc (a k) (b k)) (Set.Icc (a l) (b l))) := by
    intro k l hkl
    wlog hlt : k < l generalizing k l
    · exact (this hkl.symm (lt_of_le_of_ne (not_lt.mp hlt) hkl.symm)).symm
    have hkl_r : ((k : ℝ) + 1) ≤ (l : ℝ) := by exact_mod_cast (hlt : (k : ℕ) + 1 ≤ l)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hbl : b l < a k := one_div_lt_one_div_of_lt
      (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith))
    exact Set.disjoint_iff.mpr fun x ⟨hxk, hxl⟩ ↦ by linarith [hxk.1, hxl.2]
  have hosc (k : Fin N) :
      1 / (4 * ((k : ℝ) + 1)) ≤ |counter2Density (b k) - counter2Density (a k)| := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hinv_sq {u : ℝ} (hu : 0 < u) : (1 / Real.sqrt u) ^ (-2 : ℝ) = u := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hu.le, ← Real.rpow_mul hu.le]; norm_num
    have hbk_ne0 : b k ≠ 0 := ((hab_in k).1.trans (hab_in k).2.1).ne'
    have hbk_val : counter2Density (b k) = 0 := by
      rw [counter2Density_apply, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hbk_ne0 h0),
        hinv_sq (by nlinarith), show (2 * ((k : ℝ) + 1)) * Real.pi =
          0 + (((k : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero, mul_zero]
    have hak_val : counter2Density (a k) = a k := by
      rw [counter2Density_apply, ite_eq_right_iff.mpr fun h0 ↦ False.elim ((hab_in k).1.ne' h0),
        hinv_sq (by nlinarith), show (2 * ((k : ℝ) + 1) + 1 / 2) * Real.pi =
          Real.pi / 2 + (((k : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
    rw [hbk_val, hak_val, zero_sub, abs_neg, abs_of_pos (hab_in k).1]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by nlinarith))
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  refine ⟨N, a, b, hab_in, hdisj, ?_⟩
  have hsum_ge : (1 / 4 : ℝ) * (∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))) ≤
      ∑ k : Fin N, |counter2Density (b k) - counter2Density (a k)| := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ 1 / ((i : ℝ) + 1)), Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ (show (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1)) =
      1 / (4 * ((k : ℝ) + 1)) by field_simp) ▸ hosc k
  linarith [hN N le_rfl, le_max_left M 0]

private lemma sum_measureReal_le_univ {α ι : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsFiniteMeasure ρ] (s : Finset ι) {A : ι → Set α} (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hdisj : (s : Set ι).PairwiseDisjoint A) :
    (∑ i ∈ s, ρ.real (A i)) ≤ ρ.real Set.univ := by
  classical
  suffices h : (∑ i ∈ s, ρ.real (A i)) = ρ.real (⋃ i ∈ s, A i) by
    rw [h]; exact measureReal_mono (Set.subset_univ _)
  induction s using Finset.induction with
  | empty => simp
  | insert j J hj ih =>
    have hJ_meas : ∀ i ∈ J, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hdisj_j : Disjoint (A j) (⋃ i ∈ J, A i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_insert_self j J) (Finset.mem_insert_of_mem hi) (fun hij ↦ hj (hij ▸ hi))
    rw [Finset.sum_insert hj, ih hJ_meas (hdisj.subset (Finset.subset_insert j J)),
      Finset.set_biUnion_insert, MeasureTheory.measureReal_union hdisj_j
        (J.finite_toSet.measurableSet_biUnion hJ_meas) (measure_ne_top ρ _) (measure_ne_top ρ _)]

/-- **Example 3.4**: `counter2Density` is continuous (hence integrable) on
`[0, 1]`, has classical derivative `sin(x^{-2}) - 2 x^{-2} cos(x^{-2})` on `(0, 1)`, its derivative
is not integrable on `(0, 1)`, and `momentDeriv 1 counter2Moments` has unbounded Bernstein $L^1$
sums. -/
theorem counter2_continuousOn_and_not_deriv_integrableOn :
    ContinuousOn counter2Density (Set.Icc 0 1) ∧
      IntegrableOn counter2Density (Set.Icc 0 1) volume ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt counter2Density
        (Real.sin (x ^ (-2 : ℝ)) - 2 * x ^ (-2 : ℝ) * Real.cos (x ^ (-2 : ℝ))) x) ∧
      ¬ IntegrableOn (deriv counter2Density) (Set.Ioo 0 1) volume ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
        bernsteinL1Sum (momentDeriv 1 counter2Moments) d < C) := by
  have hcont : Continuous counter2Density := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx0 : x = 0
    · subst hx0; rw [ContinuousAt, counter2Density_apply]; simp only [ite_true]
      refine squeeze_zero_norm (fun t ↦ ?_) (by simpa using continuous_abs.tendsto (0 : ℝ))
      by_cases ht : t = 0
      · simp [ht]
      · rw [counter2Density_apply, ite_eq_right_iff.mpr fun h0 ↦ False.elim (ht h0),
          Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)
    · have hev : counter2Density =ᶠ[𝓝 x] fun t : ℝ ↦ t * Real.sin (t ^ (-2 : ℝ)) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with t ht
          using ite_eq_right_iff.mpr fun h0 ↦ False.elim (ht h0)
      exact (continuousAt_id.mul (Real.continuous_sin.continuousAt.comp
        (Real.continuousAt_rpow_const x (-2) (Or.inl hx0)))).congr hev.symm
  have hnot_int : ¬ IntegrableOn (deriv counter2Density) (Set.Ioo 0 1) volume := by
    intro hint
    have hnorm_int : IntegrableOn (fun t : ℝ ↦ ‖deriv counter2Density t‖) (Set.Ioo 0 1) volume :=
      hint.norm
    let M : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, ‖deriv counter2Density t‖
    obtain ⟨N, a, b, hab, hdisj, hosc⟩ := exists_disjoint_oscillation_counter2Density M
    have hstep (k : Fin N) :
        |counter2Density (b k) - counter2Density (a k)| ≤
          ∫ t in Set.Ioo (a k) (b k), ‖deriv counter2Density t‖ := by
      have hint_ab : IntervalIntegrable (deriv counter2Density) volume (a k) (b k) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab k).2.1.le).mpr
          (hint.mono_set (Set.Ioo_subset_Ioo (hab k).1.le (hab k).2.2.le))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab k).2.1.le
        hcont.continuousOn (fun t ht ↦ (hasDerivAt_counter2Density
          ((hab k).1.trans ht.1)).deriv ▸ hasDerivAt_counter2Density ((hab k).1.trans ht.1))
        hint_ab
      rw [← hftc, intervalIntegral.integral_of_le (hab k).2.1.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    have hsum_le : (∑ k : Fin N, |counter2Density (b k) - counter2Density (a k)|) ≤ M := by
      calc ∑ k : Fin N, |counter2Density (b k) - counter2Density (a k)|
          ≤ ∑ k : Fin N, ∫ t in Set.Ioo (a k) (b k), ‖deriv counter2Density t‖ :=
            Finset.sum_le_sum fun k _ ↦ hstep k
        _ = ∫ t in ⋃ k : Fin N, Set.Ioo (a k) (b k), ‖deriv counter2Density t‖ := by
            simpa using (integral_biUnion_finset (Finset.univ : Finset (Fin N))
              (fun _ _ ↦ measurableSet_Ioo)
              (fun _ _ _ _ hkl ↦ (hdisj hkl).mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
              fun k _ ↦ hnorm_int.mono_set
                (Set.Ioo_subset_Ioo (hab k).1.le (hab k).2.2.le)).symm
        _ ≤ M := setIntegral_mono_set hnorm_int (.of_forall fun _ ↦ norm_nonneg _)
            (.of_forall fun t ht ↦ by
              obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht
              exact ⟨(hab k).1.trans hk.1, hk.2.trans (hab k).2.2⟩)
    linarith
  have hnot_bern :
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum (momentDeriv 1 counter2Moments) d < C) := by
    rintro ⟨C, hC, hB⟩
    obtain ⟨μ, hμ, -⟩ := (signed_hausdorff_radonSignedMeasure_unitInterval
      (momentDeriv 1 counter2Moments)).mpr ⟨C, hC, hB⟩
    obtain ⟨hdd_F, hs_F⟩ := unitIntervalCDF_distDeriv_and_moments hμ
    have hint_unit : Integrable (fun x : unitInterval ↦ counter2Density (x : ℝ)) volume :=
      (hcont.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hae : (fun x : unitInterval ↦ counter2Density (x : ℝ)) =ᵐ[volume] unitIntervalCDF μ :=
      ae_eq_of_forall_integral_pow_mul_eq hint_unit hdd_F.1
        fun i ↦ (counter2Moments_apply i).symm.trans (hs_F i)
    have heq_pt (x : unitInterval) (hx_lt : (x : ℝ) < 1) :
        counter2Density (x : ℝ) = unitIntervalCDF μ x := by
      obtain ⟨y, hy_ge, hy_tend, hy_eq⟩ := exists_seq_right_of_ae x hx_lt hae
      exact tendsto_nhds_unique
        ((hcont.comp continuous_subtype_val).continuousAt.tendsto.comp hy_tend)
        ((tendsto_unitIntervalCDF_of_ge_tendsto μ hy_ge hy_tend).congr fun m ↦ (hy_eq m).symm)
    obtain ⟨N, a, b, hab, hdisj, hosc⟩ := exists_disjoint_oscillation_counter2Density ‖μ‖
    let au : Fin N → unitInterval := fun k ↦
      ⟨a k, (hab k).1.le, ((hab k).2.1.trans (hab k).2.2).le⟩
    let bu : Fin N → unitInterval := fun k ↦
      ⟨b k, ((hab k).1.trans (hab k).2.1).le, (hab k).2.2.le⟩
    let tv : Measure unitInterval := μ.toSignedMeasure.totalVariation
    have hdiff_le (k : Fin N) :
        |counter2Density (b k) - counter2Density (a k)| ≤ tv.real (Set.Ioc (au k) (bu k)) := by
      rw [heq_pt (bu k) (hab k).2.2, heq_pt (au k) ((hab k).2.1.trans (hab k).2.2),
        unitIntervalCDF_apply, unitIntervalCDF_apply]
      have haubu : au k ≤ bu k := Subtype.coe_le_coe.mp (hab k).2.1.le
      have hunion : Set.Iic (bu k) = Set.Iic (au k) ∪ Set.Ioc (au k) (bu k) :=
        (Set.Iic_union_Ioc_eq_Iic haubu).symm
      have hd_io : Disjoint (Set.Iic (au k)) (Set.Ioc (au k) (bu k)) :=
        Set.disjoint_iff.mpr fun z ⟨hz1, hz2⟩ ↦ hz2.1.not_ge hz1
      have hsub_μ : μ (Set.Iic (bu k)) - μ (Set.Iic (au k)) = μ (Set.Ioc (au k) (bu k)) := by
        change μ.toSignedMeasure (Set.Iic (bu k)) - μ.toSignedMeasure (Set.Iic (au k)) =
          μ.toSignedMeasure (Set.Ioc (au k) (bu k))
        conv_lhs => rw [hunion, VectorMeasure.of_union hd_io measurableSet_Iic measurableSet_Ioc]
        ring
      rw [hsub_μ, ← RadonSignedMeasure.coe_toSignedMeasure, ← Real.norm_eq_abs]
      exact μ.toSignedMeasure.norm_le_totalVariation (Set.Ioc (au k) (bu k))
    have hdisj_ioc : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
        (fun k ↦ Set.Ioc (au k) (bu k)) := fun k _ l _ hkl ↦
      Set.disjoint_iff.mpr fun z ⟨hzk, hzl⟩ ↦
        Set.disjoint_iff.mp (hdisj hkl) ⟨⟨hzk.1.le, hzk.2⟩, ⟨hzl.1.le, hzl.2⟩⟩
    have hsum_le : (∑ k : Fin N, |counter2Density (b k) - counter2Density (a k)|) ≤ ‖μ‖ :=
      (Finset.sum_le_sum fun k _ ↦ hdiff_le k).trans
        (sum_measureReal_le_univ tv Finset.univ (fun _ _ ↦ measurableSet_Ioc) hdisj_ioc)
    linarith
  exact ⟨hcont.continuousOn, hcont.continuousOn.integrableOn_Icc,
    fun x hx ↦ hasDerivAt_counter2Density hx.1, hnot_int, hnot_bern⟩

end Counterexamples

end Papers.arxiv_2411_03145
