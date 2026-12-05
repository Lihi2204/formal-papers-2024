module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v8),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import Papers.arxiv_2408_00422.ProductYoungMeasures
public import Papers.arxiv_2408_00422.ValadierBinary

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Limit (4): Graphon Ginzburg–Landau to Graphon Total Variation as `ε → 0⁺`

This module formalizes Section 6.3 of Zhang–Scott–Du–Porter
(*Ginzburg--Landau Functionals in the Large-Graph Limit*, `arXiv:2408.00422v8`), establishing the
singular perturbation `Γ`-limit `GL^W_ε ⟶_Γ TV^W` as `ε → 0⁺` with respect to narrow convergence of
Young measures.

## Main declarations

- **Binary indicators and unconstrained double-well `Γ`-convergence**:
  `Papers.arxiv_2408_00422.indicatorBinaryEreal`,
  `Papers.arxiv_2408_00422.indicatorBinaryBoundedEreal`,
  `Papers.arxiv_2408_00422.doubleWellPaperEreal`,
  `Papers.arxiv_2408_00422.doubleWellPaperEreal_eq_indicatorBinary`,
  `Papers.arxiv_2408_00422.doubleWellENN`,
  `Papers.arxiv_2408_00422.doubleWellEreal`,
  `Papers.arxiv_2408_00422.doubleWellBoundedEreal`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_doubleWellEreal`,
  `Papers.arxiv_2408_00422.tendstoGamma_doubleWellEreal`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_doubleWellBoundedEreal`,
  `Papers.arxiv_2408_00422.tendstoGamma_doubleWellBoundedEreal`.
- **Bounded Young measure setting (`BoundedYoungMeasure ℝ unitMeasure R`)**:
  `Papers.arxiv_2408_00422.continuous_graphonFunctional_boundedYoungMeasure`,
  `Papers.arxiv_2408_00422.continuous_graphonDirichlet_boundedYoungMeasure`,
  `Papers.arxiv_2408_00422.graphonGLBoundedEreal`,
  `Papers.arxiv_2408_00422.graphonTVBoundedEreal`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_graphonGL_bounded`,
  `Papers.arxiv_2408_00422.tendstoGamma_graphonGL_bounded`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_graphonGL_bounded_symmKernel`.
- **Full `YoungMeasureSpace ℝ unitMeasure` setting (`0 ≤ W` measurable)**:
  `Papers.arxiv_2408_00422.graphonDirichletENN`,
  `Papers.arxiv_2408_00422.graphonGLEreal_YM`,
  `Papers.arxiv_2408_00422.graphonTVEreal_YM`,
  `Papers.arxiv_2408_00422.lowerSemicontinuous_graphonDirichletENN`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_graphonGL_YM`,
  `Papers.arxiv_2408_00422.tendstoGamma_graphonGL_YM`,
  `Papers.arxiv_2408_00422.tendstoGammaFilter_graphonGL_YM_graphon`,
  `Papers.arxiv_2408_00422.graphonTVEreal_YM_const_one_step_two`.

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v8`), Section 6.3:
- `\label{lemma: double-well gamma convergence}`:
  `doubleWellPaperEreal`, `doubleWellPaperEreal_eq_indicatorBinary`, `doubleWellEreal`,
  `doubleWellBoundedEreal`, `tendstoGammaFilter_doubleWellEreal`,
  `tendstoGamma_doubleWellEreal`, `tendstoGammaFilter_doubleWellBoundedEreal`,
  `tendstoGamma_doubleWellBoundedEreal`.
- `\label{thm: graphon gl convergence ep limit}`:
  `continuous_graphonDirichlet_boundedYoungMeasure`, `tendstoGammaFilter_graphonGL_bounded`,
  `tendstoGamma_graphonGL_bounded`, `lowerSemicontinuous_graphonDirichletENN`,
  `tendstoGammaFilter_graphonGL_YM`, `tendstoGamma_graphonGL_YM`.

## Formalization Notes

- In `\label{thm: graphon gl convergence ep limit}` (line 1018), the text writes `\ep \ra \infty` as
  a typographical error for `\ep \ra 0`.
- In `\label{graphon double well}`, `E_\ep` restricts the finite domain to binary Young measures
  `\mathcal{Y}([0, 1], \{-1, 1\})`, where `\Phi(\pm 1) = 0`, collapsing `E_\ep` identically to
  `E_0` (`doubleWellPaperEreal_eq_indicatorBinary`). Lemma `\label{lemma: double-well gamma
  convergence}` also assumes `\Phi` is bounded (whereas `\Phi(s) = (s^2 - 1)^2` is unbounded) and
  applies Fatou's lemma pointwise in `x` without bounding away from `0` uniformly; we formalize the
  unconstrained `lintegral` penalty `doubleWellEreal` (requiring only continuity, `\Phi ≥ 0`, and
  `\Phi(t) = 0 ↔ t = ±1`) and prove `Γ`-convergence cleanly via cutoff test functions.
- In the proof of `\label{thm: graphon gl convergence ep limit}`, `D^W` (`graphonDirichlet W`) is
  not continuous in the narrow topology on all of `YoungMeasureSpace ℝ unitMeasure` because
  `(\lambda, \mu) ↦ (\lambda - \mu)^2` is unbounded. We prove narrow continuity of
  `graphonDirichlet W` on `BoundedYoungMeasure ℝ unitMeasure R` for all `W ∈ L¹(unitProdMeasure)`,
  and lower semicontinuity of the extended `ENNReal` Dirichlet functional `graphonDirichletENN` on
  all of `YoungMeasureSpace ℝ unitMeasure` for nonnegative measurable `W`, yielding full
  `Γ`-convergence in both settings.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2408_00422

namespace TauCeti
export PaperLib.Analysis.CalculusOfVariations (TendstoGammaFilter)
end TauCeti

/-! ### 1. Binary Indicators and Unconstrained Double-Well `Γ`-Convergence -/

section DoubleWellGamma

/-- Extended-real indicator functional on `YoungMeasureSpace ℝ unitMeasure`, equal to `0` on binary
Young measures (`IsBinaryYoungMeasure ν.toFun`) and `⊤` otherwise. -/
noncomputable def indicatorBinaryEreal (ν : YoungMeasureSpace ℝ unitMeasure) : EReal := by
  classical
  exact if IsBinaryYoungMeasure ν.toFun then 0 else ⊤

/-- Definitional characterization of `indicatorBinaryEreal`. -/
theorem indicatorBinaryEreal_def (ν : YoungMeasureSpace ℝ unitMeasure) :
    indicatorBinaryEreal ν =
      @ite EReal (IsBinaryYoungMeasure ν.toFun) (Classical.propDecidable _) 0 ⊤ := rfl

/-- Evaluation of `indicatorBinaryEreal` on a binary Young measure yields `0`. -/
theorem indicatorBinaryEreal_of_isBinary {ν : YoungMeasureSpace ℝ unitMeasure}
    (hν : IsBinaryYoungMeasure ν.toFun) : indicatorBinaryEreal ν = 0 := by
  unfold indicatorBinaryEreal; split_ifs; rfl

/-- Evaluation of `indicatorBinaryEreal` on a non-binary Young measure yields `⊤`. -/
theorem indicatorBinaryEreal_of_not_isBinary {ν : YoungMeasureSpace ℝ unitMeasure}
    (hν : ¬ IsBinaryYoungMeasure ν.toFun) : indicatorBinaryEreal ν = ⊤ := by
  unfold indicatorBinaryEreal; split_ifs; rfl

/-- Extended-real indicator functional on `BoundedYoungMeasure ℝ unitMeasure R`, equal to `0` on
binary Young measures and `⊤` otherwise. -/
noncomputable def indicatorBinaryBoundedEreal (R : ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) : EReal := by
  classical
  exact if IsBinaryYoungMeasure ν.toFun then 0 else ⊤

/-- Evaluation of `indicatorBinaryBoundedEreal` on a binary bounded Young measure yields `0`. -/
theorem indicatorBinaryBoundedEreal_of_isBinary {R : ℝ}
    {ν : BoundedYoungMeasure ℝ unitMeasure R} (hν : IsBinaryYoungMeasure ν.toFun) :
    indicatorBinaryBoundedEreal R ν = 0 := by
  unfold indicatorBinaryBoundedEreal; split_ifs; rfl

/-- Evaluation of `indicatorBinaryBoundedEreal` on a non-binary bounded Young measure yields `⊤`. -/
theorem indicatorBinaryBoundedEreal_of_not_isBinary {R : ℝ}
    {ν : BoundedYoungMeasure ℝ unitMeasure R} (hν : ¬ IsBinaryYoungMeasure ν.toFun) :
    indicatorBinaryBoundedEreal R ν = ⊤ := by
  unfold indicatorBinaryBoundedEreal; split_ifs; rfl

/-- Relating `indicatorBinaryBoundedEreal` to `indicatorBinaryEreal` via the canonical embedding. -/
theorem indicatorBinaryBoundedEreal_eq (R : ℝ) (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    indicatorBinaryBoundedEreal R ν = indicatorBinaryEreal ν.toYoungMeasureSpace := by
  have hfun : ν.toYoungMeasureSpace.toFun = ν.toFun := rfl
  by_cases hbin : IsBinaryYoungMeasure ν.toFun
  · rw [indicatorBinaryBoundedEreal_of_isBinary hbin,
      indicatorBinaryEreal_of_isBinary (hfun ▸ hbin)]
  · rw [indicatorBinaryBoundedEreal_of_not_isBinary hbin,
      indicatorBinaryEreal_of_not_isBinary (hfun ▸ hbin)]

/-- Verbatim paper definition `\label{graphon double well}` of `E_ε(ν)`, restricting the finite
integral `(1 / ε) ∫_0^1 ∫_ℝ Φ(λ) dν_x(λ) dx` to binary Young measures. -/
noncomputable def doubleWellPaperEreal (Φ : ℝ → ℝ) (ε : ℝ)
    (ν : YoungMeasureSpace ℝ unitMeasure) : EReal := by
  classical
  exact if IsBinaryYoungMeasure ν.toFun then
    (((1 / ε) * graphonDoubleWell Φ ν.toFun : ℝ) : EReal)
  else ⊤

/-- Evaluation of `doubleWellPaperEreal` on a binary Young measure. -/
theorem doubleWellPaperEreal_of_isBinary (Φ : ℝ → ℝ) (ε : ℝ)
    {ν : YoungMeasureSpace ℝ unitMeasure} (hν : IsBinaryYoungMeasure ν.toFun) :
    doubleWellPaperEreal Φ ε ν = (((1 / ε) * graphonDoubleWell Φ ν.toFun : ℝ) : EReal) := by
  unfold doubleWellPaperEreal; split_ifs; rfl

/-- Evaluation of `doubleWellPaperEreal` on a non-binary Young measure yields `⊤`. -/
theorem doubleWellPaperEreal_of_not_isBinary (Φ : ℝ → ℝ) (ε : ℝ)
    {ν : YoungMeasureSpace ℝ unitMeasure} (hν : ¬ IsBinaryYoungMeasure ν.toFun) :
    doubleWellPaperEreal Φ ε ν = ⊤ := by
  unfold doubleWellPaperEreal; split_ifs; rfl

private lemma graphonDoubleWell_eq_zero_of_isBinary {Φ : ℝ → ℝ} (hΦ1 : Φ 1 = 0)
    (hΦm1 : Φ (-1) = 0) {ν : ℝ → Measure ℝ} (hbin : IsBinaryYoungMeasure ν) :
    graphonDoubleWell Φ ν = 0 := by
  rw [graphonDoubleWell_def]
  have hae : (fun x ↦ youngPairing (ν x) Φ) =ᵐ[unitMeasure] 0 := by
    filter_upwards [hbin.2] with x hx
    have hsupp : ∀ᵐ t ∂(ν x), t = 1 ∨ t = -1 := by
      rw [ae_iff]; convert hx using 2; ext t; simp [or_comm]
    have hzero : Φ =ᵐ[ν x] 0 := hsupp.mono fun t ht ↦ by rcases ht with rfl | rfl <;> assumption
    rw [youngPairing_apply, integral_congr_ae hzero]; simp
  rw [integral_congr_ae hae]; simp

/-- Source erratum witness for `\label{graphon double well}`: whenever `Φ 1 = 0` and `Φ (-1) = 0`,
restricting `(1 / ε) ∫ Φ dν` to `IsBinaryYoungMeasure` collapses `E_ε` identically to `E_0`
(`indicatorBinaryEreal`) for every `ε : ℝ`. -/
theorem doubleWellPaperEreal_eq_indicatorBinary {Φ : ℝ → ℝ} (hΦ1 : Φ 1 = 0) (hΦm1 : Φ (-1) = 0)
    (ε : ℝ) (ν : YoungMeasureSpace ℝ unitMeasure) :
    doubleWellPaperEreal Φ ε ν = indicatorBinaryEreal ν := by
  by_cases hbin : IsBinaryYoungMeasure ν.toFun
  · rw [doubleWellPaperEreal_of_isBinary Φ ε hbin, indicatorBinaryEreal_of_isBinary hbin,
      graphonDoubleWell_eq_zero_of_isBinary hΦ1 hΦm1 hbin, mul_zero, EReal.coe_zero]
  · rw [doubleWellPaperEreal_of_not_isBinary Φ ε hbin, indicatorBinaryEreal_of_not_isBinary hbin]

/-- Specialization of `doubleWellPaperEreal_eq_indicatorBinary` to `Φ = doubleWell`. -/
theorem doubleWellPaperEreal_doubleWell_eq_indicatorBinary (ε : ℝ)
    (ν : YoungMeasureSpace ℝ unitMeasure) :
    doubleWellPaperEreal doubleWell ε ν = indicatorBinaryEreal ν :=
  doubleWellPaperEreal_eq_indicatorBinary doubleWell_one doubleWell_neg_one ε ν

/-- Unconstrained extended-nonnegative double-well energy
`(1 / ε) ∫_0^1 ∫_ℝ Φ(t) dν_x(t) dx` in `ℝ≥0∞`. -/
noncomputable def doubleWellENN (Φ : ℝ → ℝ) (ε : ℝ) (ν : ℝ → Measure ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 / ε)) * ∫⁻ x, ∫⁻ t, ENNReal.ofReal (Φ t) ∂(ν x) ∂unitMeasure

/-- Definitional formula for `doubleWellENN`. -/
theorem doubleWellENN_def (Φ : ℝ → ℝ) (ε : ℝ) (ν : ℝ → Measure ℝ) :
    doubleWellENN Φ ε ν =
      (ENNReal.ofReal (1 / ε)) * ∫⁻ x, ∫⁻ t, ENNReal.ofReal (Φ t) ∂(ν x) ∂unitMeasure := rfl

/-- Unconstrained extended-real double-well penalty functional `E_ε` on
`YoungMeasureSpace ℝ unitMeasure`. -/
noncomputable def doubleWellEreal (Φ : ℝ → ℝ) (ε : ℝ)
    (ν : YoungMeasureSpace ℝ unitMeasure) : EReal :=
  (doubleWellENN Φ ε ν.toFun : EReal)

/-- Definitional formula for `doubleWellEreal`. -/
theorem doubleWellEreal_def (Φ : ℝ → ℝ) (ε : ℝ) (ν : YoungMeasureSpace ℝ unitMeasure) :
    doubleWellEreal Φ ε ν = (doubleWellENN Φ ε ν.toFun : EReal) := rfl

/-- `doubleWellEreal` is everywhere nonnegative. -/
theorem doubleWellEreal_nonneg (Φ : ℝ → ℝ) (ε : ℝ) (ν : YoungMeasureSpace ℝ unitMeasure) :
    (0 : EReal) ≤ doubleWellEreal Φ ε ν :=
  EReal.coe_ennreal_nonneg _

/-- If `Φ 1 = 0` and `Φ (-1) = 0`, then `doubleWellEreal Φ ε ν = 0` on every binary
Young measure. -/
theorem doubleWellEreal_eq_zero_of_isBinary {Φ : ℝ → ℝ} (hΦ1 : Φ 1 = 0) (hΦm1 : Φ (-1) = 0)
    (ε : ℝ) {ν : YoungMeasureSpace ℝ unitMeasure} (hbin : IsBinaryYoungMeasure ν.toFun) :
    doubleWellEreal Φ ε ν = 0 := by
  rw [doubleWellEreal_def, doubleWellENN_def]
  have hae : (fun x ↦ ∫⁻ t, ENNReal.ofReal (Φ t) ∂(ν.toFun x)) =ᵐ[unitMeasure] 0 := by
    filter_upwards [hbin.2] with x hx
    have hsupp : ∀ᵐ t ∂(ν.toFun x), t = 1 ∨ t = -1 := by
      rw [ae_iff]; convert hx using 2; ext t; simp [or_comm]
    have hzero : (fun t ↦ ENNReal.ofReal (Φ t)) =ᵐ[ν.toFun x] 0 := hsupp.mono fun t ht ↦ by
      rcases ht with rfl | rfl <;> simp [hΦ1, hΦm1]
    rw [lintegral_congr_ae hzero]; simp
  rw [lintegral_congr_ae hae]
  simp only [Pi.zero_apply, lintegral_zero, mul_zero, EReal.coe_ennreal_zero]

/-- Double-well penalty functional `(1 / ε) ∫_0^1 ⟨ν_x, Φ⟩ dx` on
`BoundedYoungMeasure ℝ unitMeasure R`. -/
noncomputable def doubleWellBoundedEreal {R : ℝ} (Φ : ℝ → ℝ) (ε : ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) : EReal :=
  (((1 / ε) * graphonDoubleWell Φ ν.toFun : ℝ) : EReal)

/-- Definitional formula for `doubleWellBoundedEreal`. -/
theorem doubleWellBoundedEreal_def {R : ℝ} (Φ : ℝ → ℝ) (ε : ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    doubleWellBoundedEreal Φ ε ν = (((1 / ε) * graphonDoubleWell Φ ν.toFun : ℝ) : EReal) := rfl

/-- If `Φ 1 = 0` and `Φ (-1) = 0`, then `doubleWellBoundedEreal Φ ε ν = 0` on every binary bounded
Young measure. -/
theorem doubleWellBoundedEreal_eq_zero_of_isBinary {Φ : ℝ → ℝ} (hΦ1 : Φ 1 = 0)
    (hΦm1 : Φ (-1) = 0) (ε : ℝ) {R : ℝ} {ν : BoundedYoungMeasure ℝ unitMeasure R}
    (hbin : IsBinaryYoungMeasure ν.toFun) : doubleWellBoundedEreal Φ ε ν = 0 := by
  rw [doubleWellBoundedEreal_def, graphonDoubleWell_eq_zero_of_isBinary hΦ1 hΦm1 hbin, mul_zero,
    EReal.coe_zero]

/-- For continuous `Φ ≥ 0` and `0 < ε`, the `lintegral` penalty `doubleWellEreal` agrees with
`doubleWellBoundedEreal` on every `BoundedYoungMeasure ℝ unitMeasure R`. -/
theorem doubleWellEreal_bounded_eq {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ t, 0 ≤ Φ t) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    doubleWellEreal Φ ε ν.toYoungMeasureSpace = doubleWellBoundedEreal Φ ε ν := by
  change (doubleWellENN Φ ε ν.toFun : EReal) = doubleWellBoundedEreal Φ ε ν
  rw [doubleWellENN_def, doubleWellBoundedEreal_def]
  have hae_lin : (fun x ↦ ∫⁻ t, ENNReal.ofReal (Φ t) ∂(ν.toFun x)) =ᵐ[unitMeasure]
      fun x ↦ ENNReal.ofReal (youngPairing (ν.toFun x) Φ) :=
    (ν.isBounded.ae_integrable_of_continuous hΦ_cont).mono fun x hx ↦ by
      dsimp only; rw [youngPairing_apply, ofReal_integral_eq_lintegral_ofReal hx (.of_forall hΦ_nn)]
  have hint_outer : Integrable (fun x ↦ youngPairing (ν.toFun x) Φ) unitMeasure :=
    (ν.isBounded.ae_memLp_top_youngPairing hΦ_cont).2.1.integrable le_top
  have hnn_outer : ∀ x, 0 ≤ youngPairing (ν.toFun x) Φ := fun x ↦ by
    rw [youngPairing_apply]; exact integral_nonneg hΦ_nn
  have hdw_nn : 0 ≤ graphonDoubleWell Φ ν.toFun := by
    rw [graphonDoubleWell_def]; exact integral_nonneg hnn_outer
  rw [lintegral_congr_ae hae_lin,
    ← ofReal_integral_eq_lintegral_ofReal hint_outer (.of_forall hnn_outer),
    ← graphonDoubleWell_def, ← ENNReal.ofReal_mul (one_div_nonneg.2 hε.le),
    EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (one_div_nonneg.2 hε.le) hdw_nn)]

private lemma binaryTestBCF_mul_plateauBCF_le {Φ : ℝ → ℝ} (hΦ_nn : ∀ t, 0 ≤ Φ t)
    (K : ℕ) {δ m : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hm0 : 0 < m)
    (hm_min : ∀ t ∈ Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) ∩
      {t : ℝ | δ ≤ |t - 1| ∧ δ ≤ |t + 1|}, m ≤ Φ t) (t : ℝ) :
    binaryTestBCF t * plateauBCF (K : ℝ) t ≤ 3 * δ + Φ t / m := by
  by_cases hK : (K : ℝ) + 1 ≤ |t|
  · rw [plateauBCF_eq_zero_of_abs_ge hK, mul_zero]
    exact add_nonneg (by positivity) (div_nonneg (hΦ_nn t) hm0.le)
  · push Not at hK
    have ht_Icc : t ∈ Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) := abs_le.1 hK.le
    by_cases hS : t ∈ Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) ∩
        {t : ℝ | δ ≤ |t - 1| ∧ δ ≤ |t + 1|}
    · have hm_le : 1 ≤ Φ t / m := (one_le_div hm0).2 (hm_min t hS)
      have hmul : binaryTestBCF t * plateauBCF (K : ℝ) t ≤ 1 :=
        (mul_le_mul ((binaryTestBCF_apply t).symm ▸ min_le_left _ _) (plateauBCF_le_one _ _)
          (plateauBCF_nonneg _ _) zero_le_one).trans_eq (mul_one 1)
      linarith
    · have hnear : |t - 1| < δ ∨ |t + 1| < δ := by
        by_contra hnot; push Not at hnot; exact hS ⟨ht_Icc, hnot⟩
      have hbin_le : binaryTestBCF t ≤ 3 * δ := by
        have hsq : |t ^ 2 - 1| ≤ 3 * δ := by
          have hfac : |t ^ 2 - 1| = |t - 1| * |t + 1| := by rw [← abs_mul]; congr 1; ring
          rw [hfac]
          rcases hnear with h1 | h2
          · have hplus : |t + 1| ≤ 3 :=
              (congrArg abs (by ring : t + 1 = (t - 1) + 2) ▸ abs_add_le (t - 1) 2).trans
                (by norm_num; linarith)
            exact (mul_le_mul h1.le hplus (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ 3)
          · have hminus : |t - 1| ≤ 3 :=
              (congrArg abs (by ring : t - 1 = (t + 1) + (-2)) ▸ abs_add_le (t + 1) (-2)).trans
                (by norm_num; linarith)
            exact (mul_le_mul hminus h2.le (abs_nonneg _) (by positivity)).trans_eq (by ring)
        rw [binaryTestBCF_apply]; exact (min_le_right _ _).trans hsq
      have hmul := mul_le_of_le_one_right (binaryTestBCF_nonneg t) (plateauBCF_le_one (K : ℝ) t)
      linarith [div_nonneg (hΦ_nn t) hm0.le]

private lemma integrable_youngPairing_mul_one {η : YoungMeasureSpace ℝ unitMeasure}
    (φ : ℝ →ᵇ ℝ) : Integrable (fun x ↦ youngPairing (η.toFun x) φ * 1) unitMeasure :=
  Integrable.of_bound
    ((η.isYoung.stronglyMeasurable_youngPairing φ.continuous.stronglyMeasurable).mul
      stronglyMeasurable_const).aestronglyMeasurable ‖φ‖ (.of_forall fun x ↦ by
      have := η.isYoung.isProbabilityMeasure x
      rw [mul_one, Real.norm_eq_abs]
      exact abs_youngPairing_boundedContinuousFunction_le (η.toFun x) φ)

private lemma eventually_lintegral_doubleWell_pos_of_not_isBinary {ι : Type*} {l : Filter ι}
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ Φ t)
    (hΦ_zero : ∀ t, Φ t = 0 ↔ t = 1 ∨ t = -1)
    {ν : YoungMeasureSpace ℝ unitMeasure} (hν : ¬ IsBinaryYoungMeasure ν.toFun)
    {u : ι → YoungMeasureSpace ℝ unitMeasure} (hu : Tendsto u l (𝓝 ν)) :
    ∃ (m c₀ : ℝ), 0 < m ∧ 0 < c₀ ∧ ∀ᶠ i in l, ENNReal.ofReal (m * c₀ / 4) ≤
        ∫⁻ x, ∫⁻ t, ENNReal.ofReal (Φ t) ∂((u i).toFun x) ∂unitMeasure := by
  let c₀ : ℝ := ∫ x, youngPairing (ν.toFun x) binaryTestBCF * 1 ∂unitMeasure
  have hc₀_nn : 0 ≤ c₀ := integral_nonneg fun x ↦ mul_nonneg (by
    rw [youngPairing_apply]; exact integral_nonneg binaryTestBCF_nonneg) zero_le_one
  have hc₀_pos : 0 < c₀ := lt_of_le_of_ne hc₀_nn fun h0 ↦
    hν ((isBinaryYoungMeasure_iff_integral_eq_zero ν.isYoung).2 h0.symm)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1
    (tendsto_integral_one_sub_plateauBCF (μ := unitMeasure) ν.isYoung) (c₀ / 4) (by positivity)
  have hK_lt : ∫ x, (1 - youngPairing (ν.toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure < c₀ / 4 := by
    have hK' := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦
      zero_le_one_sub_youngPairing_plateauBCF ν.isYoung (K : ℝ) x)] at hK'
  let fK : ℝ →ᵇ ℝ := binaryTestBCF * plateauBCF (K : ℝ)
  have hfK_nn : ∀ t, 0 ≤ fK t := fun t ↦ mul_nonneg (binaryTestBCF_nonneg t) (plateauBCF_nonneg _ _)
  have htail_int : Integrable (fun x ↦ 1 - youngPairing (ν.toFun x) (plateauBCF (K : ℝ)))
      unitMeasure :=
    Integrable.of_bound
      (aestronglyMeasurable_const.sub (ν.isYoung.stronglyMeasurable_youngPairing
        (plateauBCF (K : ℝ)).continuous.stronglyMeasurable).aestronglyMeasurable) 2
      (.of_forall fun x ↦ by
        have := ν.isYoung.isProbabilityMeasure x
        have hle : |youngPairing (ν.toFun x) (plateauBCF (K : ℝ))| ≤ 1 :=
          (abs_youngPairing_boundedContinuousFunction_le (ν.toFun x) _).trans
            ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (plateauBCF_nonneg _ _)]
              exact plateauBCF_le_one _ _)
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [abs_le.mp hle])
  have hdiff_le : c₀ - ∫ x, youngPairing (ν.toFun x) fK * 1 ∂unitMeasure ≤
      ∫ x, (1 - youngPairing (ν.toFun x) (plateauBCF (K : ℝ))) ∂unitMeasure := by
    rw [show c₀ = ∫ x, youngPairing (ν.toFun x) binaryTestBCF * 1 ∂unitMeasure from rfl,
      ← integral_sub (integrable_youngPairing_mul_one binaryTestBCF)
        (integrable_youngPairing_mul_one fK)]
    refine integral_mono ((integrable_youngPairing_mul_one binaryTestBCF).sub
      (integrable_youngPairing_mul_one fK)) htail_int fun x ↦ ?_
    have := ν.isYoung.isProbabilityMeasure x
    simp only [mul_one]
    rw [youngPairing_apply, youngPairing_apply,
      ← integral_sub (binaryTestBCF.integrable _) (fK.integrable _)]
    refine (integral_mono ((binaryTestBCF.integrable _).sub (fK.integrable _))
      ((integrable_const 1).sub ((plateauBCF (K : ℝ)).integrable _)) fun t ↦ ?_).trans_eq ?_
    · have h0 : 0 ≤ 1 - plateauBCF (K : ℝ) t := sub_nonneg.2 (plateauBCF_le_one _ _)
      have h1 : binaryTestBCF t ≤ 1 := (binaryTestBCF_apply t).symm ▸ min_le_left _ _
      change binaryTestBCF t - binaryTestBCF t * plateauBCF (K : ℝ) t ≤ 1 - plateauBCF (K : ℝ) t
      nlinarith
    · dsimp only [Pi.sub_apply]
      rw [integral_sub (integrable_const 1) ((plateauBCF (K : ℝ)).integrable _), integral_const,
        smul_eq_mul, probReal_univ, one_mul, youngPairing_apply]
  have hν_gt : c₀ / 2 < ∫ x, youngPairing (ν.toFun x) fK * 1 ∂unitMeasure := by linarith
  let pTest : (ℝ →ᵇ ℝ) × {g : ℝ → ℝ // Integrable g unitMeasure} :=
    (fK, ⟨fun _ ↦ 1, integrable_const 1⟩)
  have hcont_pair : Continuous (fun η : YoungMeasureSpace ℝ unitMeasure ↦
      youngMeasurePairingMap unitMeasure η pTest) :=
    (continuous_apply pTest).comp (continuous_induced_dom (f := youngMeasurePairingMap unitMeasure))
  have hev_gt : ∀ᶠ i in l, c₀ / 2 < ∫ x, youngPairing ((u i).toFun x) fK * 1 ∂unitMeasure :=
    ((hcont_pair.tendsto ν).comp hu).eventually (lt_mem_nhds hν_gt)
  let δ : ℝ := min (1 / 4 : ℝ) (c₀ / 16)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδc : δ ≤ c₀ / 16 := min_le_right _ _
  let S : Set ℝ := Set.Icc (-((K : ℝ) + 1)) ((K : ℝ) + 1) ∩
    {t : ℝ | δ ≤ |t - 1| ∧ δ ≤ |t + 1|}
  have hS_compact : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).abs).inter
      (isClosed_le continuous_const (continuous_id.add continuous_const).abs))
  have hS_ne : S.Nonempty := ⟨0, ⟨by linarith, by linarith⟩, by norm_num; linarith⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS_compact.exists_isMinOn hS_ne hΦ_cont.continuousOn
  let m : ℝ := Φ t₀
  have hm0 : 0 < m := lt_of_le_of_ne (hΦ_nn t₀) fun h0 ↦ by
    rcases (hΦ_zero t₀).1 h0.symm with h1 | hm1
    · have ht1 := ht₀_mem.2.1; rw [h1, sub_self, abs_zero] at ht1; linarith
    · have htm1 := ht₀_mem.2.2; rw [hm1, neg_add_cancel, abs_zero] at htm1; linarith
  refine ⟨m, c₀, hm0, hc₀_pos, hev_gt.mono fun i hi ↦ ?_⟩
  have hfK_bound : ∀ t : ℝ, ENNReal.ofReal (fK t) ≤
      ENNReal.ofReal (3 * δ) + ENNReal.ofReal (1 / m) * ENNReal.ofReal (Φ t) := fun t ↦ by
    have h1 := binaryTestBCF_mul_plateauBCF_le hΦ_nn K hδ_pos.le hδ1 hm0 (fun s hs ↦ ht₀_min hs) t
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (div_nonneg (hΦ_nn t) hm0.le), div_eq_mul_inv,
      mul_comm (Φ t) m⁻¹, ← one_div]
    congr 1; exact ENNReal.ofReal_mul (by positivity)
  have hmeasΦ : Measurable (fun t ↦ ENNReal.ofReal (Φ t)) :=
    ENNReal.measurable_ofReal.comp hΦ_cont.measurable
  have hinner : ∀ x : ℝ, ENNReal.ofReal (youngPairing ((u i).toFun x) fK) ≤
      ENNReal.ofReal (3 * δ) +
        ENNReal.ofReal (1 / m) * ∫⁻ t, ENNReal.ofReal (Φ t) ∂((u i).toFun x) := fun x ↦ by
    have := (u i).isYoung.isProbabilityMeasure x
    rw [youngPairing_apply, ofReal_integral_eq_lintegral_ofReal (fK.integrable _)
      (.of_forall hfK_nn)]
    refine (lintegral_mono hfK_bound).trans_eq ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hmeasΦ]
  have houter_meas : Measurable (fun x ↦ ∫⁻ t, ENNReal.ofReal (Φ t) ∂((u i).toFun x)) := by
    simpa only [IsYoungMeasure.toKernel_apply] using
      hmeasΦ.lintegral_kernel (κ := (u i).isYoung.toKernel)
  have houter_le : ENNReal.ofReal (c₀ / 2) ≤ ENNReal.ofReal (3 * δ) +
      ENNReal.ofReal (1 / m) * ∫⁻ x, ∫⁻ t, ENNReal.ofReal (Φ t) ∂((u i).toFun x)
        ∂unitMeasure := by
    refine (ENNReal.ofReal_le_ofReal hi.le).trans ?_
    have hnn_y : ∀ x, 0 ≤ youngPairing ((u i).toFun x) fK * 1 := fun x ↦ by
      rw [mul_one, youngPairing_apply]; exact integral_nonneg hfK_nn
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_youngPairing_mul_one fK)
      (.of_forall hnn_y)]
    simp_rw [mul_one]
    refine (lintegral_mono hinner).trans_eq ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ houter_meas]
  have hc₀_split : ENNReal.ofReal (3 * δ) + ENNReal.ofReal (c₀ / 4) ≤ ENNReal.ofReal (c₀ / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcancel := ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top (hc₀_split.trans houter_le)
  have hmul := mul_le_mul_right hcancel (ENNReal.ofReal m)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hm0.le, ← ENNReal.ofReal_mul hm0.le, mul_div_assoc',
    mul_one_div_cancel hm0.ne', ENNReal.ofReal_one, one_mul] at hmul

private lemma tendsto_doubleWellEreal_top_of_not_isBinary {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ} (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_lim : Tendsto ε l (𝓝 0))
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ Φ t)
    (hΦ_zero : ∀ t, Φ t = 0 ↔ t = 1 ∨ t = -1)
    {ν : YoungMeasureSpace ℝ unitMeasure} (hν : ¬ IsBinaryYoungMeasure ν.toFun)
    {u : ι → YoungMeasureSpace ℝ unitMeasure} (hu : Tendsto u l (𝓝 ν)) :
    Tendsto (fun i ↦ doubleWellEreal Φ (ε i) (u i)) l (𝓝 ⊤) := by
  obtain ⟨m, c₀, hm0, _, hev⟩ :=
    eventually_lintegral_doubleWell_pos_of_not_isBinary hΦ_cont hΦ_nn hΦ_zero hν hu
  have hinv := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hε_lim, hε_pos⟩)
  have hscaled : Tendsto (fun i ↦ (1 / ε i) * (m * c₀ / 4)) l atTop := by
    simpa only [one_div, Function.comp_apply] using
      hinv.atTop_mul_const (by positivity : 0 < m * c₀ / 4)
  have hereal : Tendsto (fun i ↦ (ENNReal.ofReal ((1 / ε i) * (m * c₀ / 4)) : EReal)) l (𝓝 ⊤) :=
    EReal.tendsto_coe_ennreal.2 (ENNReal.tendsto_ofReal_nhds_top.2 hscaled)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hereal tendsto_const_nhds ?_
    (.of_forall fun _ ↦ le_top)
  filter_upwards [hε_pos, hev] with i hεi hi
  rw [doubleWellEreal_def, doubleWellENN_def]
  refine EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_
  rw [ENNReal.ofReal_mul (one_div_nonneg.2 hεi.le)]; exact mul_le_mul_right hi _

private lemma tendstoGammaFilter_doubleWellEreal_general {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ} (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_lim : Tendsto ε l (𝓝 0))
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ Φ t)
    (hΦ_zero : ∀ t, Φ t = 0 ↔ t = 1 ∨ t = -1) :
    TauCeti.TendstoGammaFilter l (fun i ↦ doubleWellEreal Φ (ε i)) indicatorBinaryEreal := by
  have hΦ1 : Φ 1 = 0 := (hΦ_zero 1).2 (Or.inl rfl)
  have hΦm1 : Φ (-1) = 0 := (hΦ_zero (-1)).2 (Or.inr rfl)
  refine ⟨fun ν u hu ↦ ?_, fun ν ↦ ?_⟩
  · by_cases hbin : IsBinaryYoungMeasure ν.toFun
    · rw [indicatorBinaryEreal_of_isBinary hbin]
      exact le_liminf_of_le (by isBoundedDefault) (.of_forall fun i ↦ doubleWellEreal_nonneg _ _ _)
    · rw [indicatorBinaryEreal_of_not_isBinary hbin]
      rcases l.eq_or_neBot with rfl | hne
      · simp
      · rw [(tendsto_doubleWellEreal_top_of_not_isBinary hε_pos hε_lim hΦ_cont hΦ_nn
          hΦ_zero hbin hu).liminf_eq]
  · refine ⟨fun _ ↦ ν, tendsto_const_nhds, ?_⟩
    by_cases hbin : IsBinaryYoungMeasure ν.toFun
    · have hzero : ∀ i, doubleWellEreal Φ (ε i) ν = 0 := fun i ↦
        doubleWellEreal_eq_zero_of_isBinary hΦ1 hΦm1 (ε i) hbin
      simp only [hzero, indicatorBinaryEreal_of_isBinary hbin]
      exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun _ ↦ le_rfl)
    · rw [indicatorBinaryEreal_of_not_isBinary hbin]; exact le_top

/-- **Lemma:** along `𝓝[>] (0 : ℝ)`, the
unconstrained double-well penalty `doubleWellEreal Φ` `Γ`-converges on
`YoungMeasureSpace ℝ unitMeasure` to `indicatorBinaryEreal` for any continuous `Φ ≥ 0` vanishing
precisely on `{-1, 1}` (without requiring `Φ` to be bounded). -/
theorem tendstoGammaFilter_doubleWellEreal {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ t, 0 ≤ Φ t) (hΦ_zero : ∀ t, Φ t = 0 ↔ t = 1 ∨ t = -1) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (doubleWellEreal Φ) indicatorBinaryEreal :=
  tendstoGammaFilter_doubleWellEreal_general self_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds) hΦ_cont hΦ_nn hΦ_zero

/-- Specialization of `tendstoGammaFilter_doubleWellEreal` to the quartic double-well potential
`doubleWell`. -/
theorem tendstoGammaFilter_doubleWellEreal_doubleWell :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (doubleWellEreal doubleWell)
      indicatorBinaryEreal :=
  tendstoGammaFilter_doubleWellEreal continuous_doubleWell doubleWell_nonneg
    (fun _ ↦ doubleWell_eq_zero_iff)

/-- Sequential `Γ`-convergence of `doubleWellEreal Φ (ε k)` to `indicatorBinaryEreal` on
`YoungMeasureSpace ℝ unitMeasure` for any positive sequence `ε k → 0`. -/
theorem tendstoGamma_doubleWellEreal {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ t, 0 ≤ Φ t) (hΦ_zero : ∀ t, Φ t = 0 ↔ t = 1 ∨ t = -1)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k ↦ doubleWellEreal Φ (ε k)) indicatorBinaryEreal :=
  (tendstoGammaFilter_doubleWellEreal_general (.of_forall hε_pos) hε_lim hΦ_cont hΦ_nn
    hΦ_zero).tendstoGamma

private lemma tendstoGammaFilter_doubleWellBoundedEreal_general {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ} (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_lim : Tendsto ε l (𝓝 0)) (R : ℝ)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ Φ t)
    (hΦ_zero : ∀ t, Φ t = 0 ↔ t = 1 ∨ t = -1) :
    TauCeti.TendstoGammaFilter l (fun i ↦ doubleWellBoundedEreal (R := R) Φ (ε i))
      (indicatorBinaryBoundedEreal R) := by
  have hΦ1 : Φ 1 = 0 := (hΦ_zero 1).2 (Or.inl rfl)
  have hΦm1 : Φ (-1) = 0 := (hΦ_zero (-1)).2 (Or.inr rfl)
  have h_ym := tendstoGammaFilter_doubleWellEreal_general hε_pos hε_lim hΦ_cont hΦ_nn hΦ_zero
  refine ⟨fun ν u hu ↦ ?_, fun ν ↦ ?_⟩
  · have hu_ym : Tendsto (fun i ↦ (u i).toYoungMeasureSpace) l (𝓝 ν.toYoungMeasureSpace) :=
      (BoundedYoungMeasure.continuous_toYoungMeasureSpace.tendsto ν).comp hu
    have hinf := h_ym.hasGammaLiminf.le_liminf hu_ym
    have hev : (fun i ↦ doubleWellEreal Φ (ε i) (u i).toYoungMeasureSpace) =ᶠ[l]
        fun i ↦ doubleWellBoundedEreal Φ (ε i) (u i) :=
      hε_pos.mono fun i hi ↦ doubleWellEreal_bounded_eq hΦ_cont hΦ_nn hi (u i)
    rw [indicatorBinaryBoundedEreal_eq]
    exact hinf.trans_eq (liminf_congr hev)
  · refine ⟨fun _ ↦ ν, tendsto_const_nhds, ?_⟩
    by_cases hbin : IsBinaryYoungMeasure ν.toFun
    · have hzero : ∀ i, doubleWellBoundedEreal Φ (ε i) ν = 0 := fun i ↦
        doubleWellBoundedEreal_eq_zero_of_isBinary hΦ1 hΦm1 (ε i) hbin
      simp only [hzero, indicatorBinaryBoundedEreal_of_isBinary hbin]
      exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun _ ↦ le_rfl)
    · rw [indicatorBinaryBoundedEreal_of_not_isBinary hbin]; exact le_top

/-- Double-well `Γ`-convergence along `𝓝[>] (0 : ℝ)` on `BoundedYoungMeasure ℝ unitMeasure R` for
any continuous `Φ ≥ 0` vanishing precisely on `{-1, 1}`. -/
theorem tendstoGammaFilter_doubleWellBoundedEreal (R : ℝ) {Φ : ℝ → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ Φ t)
    (hΦ_zero : ∀ t, Φ t = 0 ↔ t = 1 ∨ t = -1) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (doubleWellBoundedEreal (R := R) Φ)
      (indicatorBinaryBoundedEreal R) :=
  tendstoGammaFilter_doubleWellBoundedEreal_general self_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds) R hΦ_cont hΦ_nn hΦ_zero

/-- Specialization of `tendstoGammaFilter_doubleWellBoundedEreal` to `doubleWell`. -/
theorem tendstoGammaFilter_doubleWellBoundedEreal_doubleWell (R : ℝ) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (doubleWellBoundedEreal (R := R) doubleWell)
      (indicatorBinaryBoundedEreal R) :=
  tendstoGammaFilter_doubleWellBoundedEreal R continuous_doubleWell doubleWell_nonneg
    (fun _ ↦ doubleWell_eq_zero_iff)

/-- Sequential double-well `Γ`-convergence on `BoundedYoungMeasure ℝ unitMeasure R` for any
positive sequence `ε k → 0`. -/
theorem tendstoGamma_doubleWellBoundedEreal (R : ℝ) {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ t, 0 ≤ Φ t) (hΦ_zero : ∀ t, Φ t = 0 ↔ t = 1 ∨ t = -1)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k ↦ doubleWellBoundedEreal (R := R) Φ (ε k))
      (indicatorBinaryBoundedEreal R) :=
  (tendstoGammaFilter_doubleWellBoundedEreal_general (.of_forall hε_pos) hε_lim R hΦ_cont hΦ_nn
    hΦ_zero).tendstoGamma

end DoubleWellGamma

/-! ### 2. Limit (4) on `BoundedYoungMeasure` (`W ∈ L¹(unitProdMeasure)`) -/

section Limit4Bounded

private def rectSpan {α : Type*} [MeasurableSpace α] : Set (α × α → ℝ) :=
  {g | ∃ (k : ℕ) (c : Fin k → ℝ) (A B : Fin k → Set α),
    (∀ i, MeasurableSet (A i)) ∧ (∀ i, MeasurableSet (B i)) ∧
      g = fun p ↦ ∑ i : Fin k,
        c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 * (B i).indicator (fun _ ↦ (1 : ℝ)) p.2}

private lemma rectSpan_add {α : Type*} [MeasurableSpace α] {g₁ g₂ : α × α → ℝ}
    (hg₁ : g₁ ∈ rectSpan) (hg₂ : g₂ ∈ rectSpan) : (g₁ + g₂) ∈ rectSpan := by
  rcases hg₁ with ⟨k₁, c₁, A₁, B₁, hA₁, hB₁, rfl⟩
  rcases hg₂ with ⟨k₂, c₂, A₂, B₂, hA₂, hB₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append c₁ c₂, Fin.append A₁ A₂, Fin.append B₁ B₂,
    fun i ↦ Fin.addCases (motive := fun x ↦ MeasurableSet (Fin.append A₁ A₂ x))
      (fun j ↦ by simpa using hA₁ j) (fun j ↦ by simpa using hA₂ j) i,
    fun i ↦ Fin.addCases (motive := fun x ↦ MeasurableSet (Fin.append B₁ B₂ x))
      (fun j ↦ by simpa using hB₁ j) (fun j ↦ by simpa using hB₂ j) i,
    funext fun p ↦ by simp only [Pi.add_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]⟩

private lemma rectSpan_smul {α : Type*} [MeasurableSpace α] (a : ℝ) {g : α × α → ℝ}
    (hg : g ∈ rectSpan) : (fun p ↦ a * g p) ∈ rectSpan := by
  rcases hg with ⟨k, c, A, B, hA, hB, rfl⟩
  exact ⟨k, fun i ↦ a * c i, A, B, hA, hB,
    funext fun p ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring⟩

private lemma rectSpan_sub {α : Type*} [MeasurableSpace α] {g₁ g₂ : α × α → ℝ}
    (hg₁ : g₁ ∈ rectSpan) (hg₂ : g₂ ∈ rectSpan) : (g₁ - g₂) ∈ rectSpan := by
  have heq : g₁ - g₂ = g₁ + fun p ↦ (-1 : ℝ) * g₂ p := by ext p; simp [sub_eq_add_neg]
  rw [heq]; exact rectSpan_add hg₁ (rectSpan_smul (-1) hg₂)

private lemma rectSpan_mul {α : Type*} [MeasurableSpace α] {g₁ g₂ : α × α → ℝ}
    (hg₁ : g₁ ∈ rectSpan) (hg₂ : g₂ ∈ rectSpan) : (g₁ * g₂) ∈ rectSpan := by
  rcases hg₁ with ⟨k₁, c₁, A₁, B₁, hA₁, hB₁, rfl⟩
  rcases hg₂ with ⟨k₂, c₂, A₂, B₂, hA₂, hB₂, rfl⟩
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  refine ⟨k₁ * k₂, fun r ↦ c₁ (e.symm r).1 * c₂ (e.symm r).2,
    fun r ↦ A₁ (e.symm r).1 ∩ A₂ (e.symm r).2, fun r ↦ B₁ (e.symm r).1 ∩ B₂ (e.symm r).2,
    fun r ↦ (hA₁ _).inter (hA₂ _), fun r ↦ (hB₁ _).inter (hB₂ _), ?_⟩
  ext p; rw [Pi.mul_apply, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h11 : p.1 ∈ A₁ (e.symm r).1 <;> by_cases h12 : p.1 ∈ A₂ (e.symm r).2 <;>
    by_cases h21 : p.2 ∈ B₁ (e.symm r).1 <;> by_cases h22 : p.2 ∈ B₂ (e.symm r).2 <;>
    simp [h11, h12, h21, h22]

private lemma rectSpan_indicator_generateSetAlgebra {α : Type*} [MeasurableSpace α]
    {t : Set (α × α)}
    (ht : t ∈ generateSetAlgebra
      (Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {s : Set α | MeasurableSet s})) :
    t.indicator (fun _ ↦ (1 : ℝ)) ∈ rectSpan := by
  induction ht using generateSetAlgebra_induction with
  | base u hu =>
    rcases hu with ⟨A, hA, B, hB, rfl⟩
    exact ⟨1, fun _ ↦ 1, fun _ ↦ A, fun _ ↦ B, fun _ ↦ hA, fun _ ↦ hB, funext fun p ↦ by
      by_cases hp1 : p.1 ∈ A <;> by_cases hp2 : p.2 ∈ B <;> simp [hp1, hp2, Set.mem_prod]⟩
  | empty =>
    rw [Set.indicator_empty]
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by ext; simp⟩
  | compl u _ ih =>
    have h1 : (fun _ : α × α ↦ (1 : ℝ)) ∈ rectSpan :=
      ⟨1, fun _ ↦ 1, fun _ ↦ Set.univ, fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ,
        fun _ ↦ MeasurableSet.univ, by ext; simp⟩
    have heq : uᶜ.indicator (fun _ ↦ (1 : ℝ)) =
        (fun _ ↦ (1 : ℝ)) - u.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; by_cases hp : p ∈ u <;> simp [hp]
    rw [heq]; exact rectSpan_sub h1 ih
  | union u v _ _ ihu ihv =>
    have heq : (u ∪ v).indicator (fun _ ↦ (1 : ℝ)) =
        u.indicator (fun _ ↦ (1 : ℝ)) + v.indicator (fun _ ↦ (1 : ℝ)) -
          u.indicator (fun _ ↦ (1 : ℝ)) * v.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; by_cases hpu : p ∈ u <;> by_cases hpv : p ∈ v <;> simp [hpu, hpv]
    rw [heq]; exact rectSpan_sub (rectSpan_add ihu ihv) (rectSpan_mul ihu ihv)

private lemma integrable_of_mem_rectSpan {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g : α × α → ℝ} (hg : g ∈ rectSpan) : Integrable g (μ.prod μ) := by
  rcases hg with ⟨k, c, A, B, hA, hB, rfl⟩
  refine integrable_finsetSum Finset.univ fun i _ ↦ Integrable.of_bound
    ((measurable_const.mul ((measurable_one.indicator (hA i)).comp measurable_fst)).mul
      ((measurable_one.indicator (hB i)).comp measurable_snd)).aestronglyMeasurable |c i|
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have ha : |(A i).indicator (fun _ ↦ (1 : ℝ)) p.1| ≤ 1 := by
    by_cases hx : p.1 ∈ A i <;> simp [hx]
  have hb : |(B i).indicator (fun _ ↦ (1 : ℝ)) p.2| ≤ 1 := by
    by_cases hy : p.2 ∈ B i <;> simp [hy]
  simpa only [mul_one] using mul_le_mul
    (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb (abs_nonneg _) (by positivity)

private lemma exists_rectSpan_L1_near {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {W : α × α → ℝ} (hW : Integrable W (μ.prod μ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g ∈ rectSpan, ∫ p, |W p - g p| ∂(μ.prod μ) < δ := by
  let P : (α × α → ℝ) → Prop := fun w ↦
    ∀ δ : ℝ, 0 < δ → ∃ g ∈ rectSpan, ∫ p, |w p - g p| ∂(μ.prod μ) < δ
  have hdense : (μ.prod μ).MeasureDense (generateSetAlgebra
      (Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {s : Set α | MeasurableSet s})) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ.prod μ)
      isSetAlgebra_generateSetAlgebra
      (by rw [generateFrom_generateSetAlgebra_eq, generateFrom_prod])
  have h_ind : ∀ (c : ℝ) ⦃s : Set (α × α)⦄, MeasurableSet s → (μ.prod μ) s < ∞ →
      P (s.indicator fun _ ↦ c) := by
    intro c s hs hμs d hd
    let η : ℝ := d / (2 * (|c| + 1))
    have hη : 0 < η := by positivity
    obtain ⟨t, ht_mem, _, hst⟩ := hdense.fin_meas_approx hs hμs.ne η hη
    have hg_mem : (t.indicator fun _ ↦ c) ∈ rectSpan := by
      have heq : (t.indicator fun _ ↦ c) = fun p ↦ c * t.indicator (fun _ ↦ (1 : ℝ)) p := by
        ext p; by_cases hp : p ∈ t <;> simp [hp]
      rw [heq]; exact rectSpan_smul c (rectSpan_indicator_generateSetAlgebra ht_mem)
    refine ⟨t.indicator fun _ ↦ c, hg_mem, ?_⟩
    have heq : (fun p ↦ |(s.indicator fun _ ↦ c) p - (t.indicator fun _ ↦ c) p|) =
        (symmDiff s t).indicator (fun _ ↦ |c|) := by
      ext p; by_cases hps : p ∈ s <;> by_cases hpt : p ∈ t <;> simp [hps, hpt, Set.mem_symmDiff]
    rw [heq, integral_indicator (hs.symmDiff (hdense.measurable t ht_mem)), setIntegral_const,
      smul_eq_mul, mul_comm, measureReal_def]
    have hmeas : ((μ.prod μ) (symmDiff s t)).toReal ≤ η :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hst.le).trans_eq (ENNReal.toReal_ofReal hη.le)
    calc |c| * ((μ.prod μ) (symmDiff s t)).toReal ≤ |c| * η :=
          mul_le_mul_of_nonneg_left hmeas (abs_nonneg _)
      _ < d := by
          simp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg c]
  have h_add : ∀ ⦃f g : α × α → ℝ⦄, Disjoint (Function.support f) (Function.support g) →
      Integrable f (μ.prod μ) → Integrable g (μ.prod μ) → P f → P g → P (f + g) := by
    intro f g _ hf hg hPf hPg d hd
    obtain ⟨g₁, hg₁_mem, hg₁⟩ := hPf (d / 2) (by positivity)
    obtain ⟨g₂, hg₂_mem, hg₂⟩ := hPg (d / 2) (by positivity)
    refine ⟨g₁ + g₂, rectSpan_add hg₁_mem hg₂_mem, ?_⟩
    have h1 := (hf.sub (integrable_of_mem_rectSpan μ hg₁_mem)).abs
    have h2 := (hg.sub (integrable_of_mem_rectSpan μ hg₂_mem)).abs
    dsimp only [Pi.sub_apply] at h1 h2
    have hmono : ∫ p, |(f + g) p - (g₁ + g₂) p| ∂(μ.prod μ) ≤
        (∫ p, |f p - g₁ p| ∂(μ.prod μ)) + ∫ p, |g p - g₂ p| ∂(μ.prod μ) := by
      rw [← integral_add h1 h2]
      refine integral_mono ((hf.add hg).sub ((integrable_of_mem_rectSpan μ hg₁_mem).add
        (integrable_of_mem_rectSpan μ hg₂_mem))).abs (h1.add h2) fun p ↦ ?_
      rw [Pi.add_apply, Pi.add_apply,
        show f p + g p - (g₁ p + g₂ p) = (f p - g₁ p) + (g p - g₂ p) by ring]
      exact abs_add_le _ _
    linarith
  have h_closed : IsClosed {w : (α × α) →₁[μ.prod μ] ℝ | P w} := by
    rw [← isSeqClosed_iff_isClosed]
    intro fseq w hfseq hlim d hd
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1
      (tendsto_iff_norm_sub_tendsto_zero.mp hlim) (d / 2) (by positivity)
    have hK_dist : ∫ p, |(w : α × α → ℝ) p - (fseq K : α × α → ℝ) p| ∂(μ.prod μ) < d / 2 := by
      have h1 : ∫ p, |(w : α × α → ℝ) p - (fseq K : α × α → ℝ) p| ∂(μ.prod μ) =
          ∫ p, ‖((fseq K - w : (α × α) →₁[μ.prod μ] ℝ) : α × α → ℝ) p‖ ∂(μ.prod μ) :=
        integral_congr_ae ((Lp.coeFn_sub (fseq K) w).mono fun p hp ↦ by
          dsimp only; rw [abs_sub_comm, ← Pi.sub_apply, ← hp, Real.norm_eq_abs])
      rw [h1, ← L1.norm_eq_integral_norm]
      have hK' := hK K le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hK'
    obtain ⟨g, hg_mem, hg⟩ := hfseq K (d / 2) (by positivity)
    refine ⟨g, hg_mem, ?_⟩
    have h1 := ((L1.integrable_coeFn w).sub (L1.integrable_coeFn (fseq K))).abs
    have h2 := ((L1.integrable_coeFn (fseq K)).sub (integrable_of_mem_rectSpan μ hg_mem)).abs
    dsimp only [Pi.sub_apply] at h1 h2
    have hmono : ∫ p, |(w : α × α → ℝ) p - g p| ∂(μ.prod μ) ≤
        (∫ p, |(w : α × α → ℝ) p - (fseq K : α × α → ℝ) p| ∂(μ.prod μ)) +
          ∫ p, |(fseq K : α × α → ℝ) p - g p| ∂(μ.prod μ) := by
      rw [← integral_add h1 h2]
      exact integral_mono ((L1.integrable_coeFn w).sub
        (integrable_of_mem_rectSpan μ hg_mem)).abs (h1.add h2) fun p ↦ abs_sub_le _ _ _
    linarith
  have h_ae : ∀ ⦃f g : α × α → ℝ⦄, f =ᵐ[μ.prod μ] g → Integrable f (μ.prod μ) → P f → P g := by
    intro f g hfg _ hPf d hd; obtain ⟨h, hh_mem, hh⟩ := hPf d hd
    exact ⟨h, hh_mem, (integral_congr_ae (hfg.mono fun p hp ↦ by rw [hp])).trans_lt hh⟩
  exact Integrable.induction P h_ind h_add h_closed h_ae hW δ hδ

private noncomputable def tensorBCF {m : ℕ} (a b : Fin m → ℝ →ᵇ ℝ) : ℝ × ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q ↦ ∑ j : Fin m, a j q.1 * b j q.2)
    (continuous_finsetSum Finset.univ fun j _ ↦
      ((a j).continuous.comp continuous_fst).mul ((b j).continuous.comp continuous_snd))
    (∑ j : Fin m, ‖a j‖ * ‖b j‖) fun q ↦ by
      rw [Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((a j).norm_coe_le_norm q.1) ((b j).norm_coe_le_norm q.2)
          (abs_nonneg _) (norm_nonneg _))

private lemma tensorBCF_apply {m : ℕ} (a b : Fin m → ℝ →ᵇ ℝ) (q : ℝ × ℝ) :
    tensorBCF a b q = ∑ j : Fin m, a j q.1 * b j q.2 := rfl

private lemma integrable_W_mul_integral_BCF {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure)
    {ν : ℝ → Measure ℝ} (hν : IsYoungMeasure ν) (f : ℝ × ℝ →ᵇ ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ W p.1 p.2 * ∫ q, f q ∂((ν p.1).prod (ν p.2)))
      unitProdMeasure := by
  have hprod := IsYoungMeasure.prod hν hν
  refine (integrable_mul_of_ae_abs_le (M := ‖f‖)
    ((hprod.stronglyMeasurable_youngPairing f.continuous.stronglyMeasurable).aestronglyMeasurable)
    (.of_forall fun p ↦ ?_) hW).congr (.of_forall fun p ↦ mul_comm _ _)
  have := hprod.isProbabilityMeasure p
  simpa only [youngPairing_apply] using
    abs_youngPairing_boundedContinuousFunction_le (prodYoungMeasure ν ν p) f

private lemma continuous_of_uniform_approx {X : Type*} [TopologicalSpace X] {F : X → ℝ}
    (happrox : ∀ ε > 0, ∃ Φ : X → ℝ, Continuous Φ ∧ ∀ x, |F x - Φ x| < ε) :
    Continuous F := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨Φ, hΦ, hbd⟩ := happrox (ε / 3) (by positivity)
  refine ((Metric.tendsto_nhds.1 (hΦ.tendsto x₀)) (ε / 3) (by positivity)).mono fun x hx ↦ ?_
  have h0 := hbd x₀; have h1 := hbd x
  rw [Real.dist_eq] at hx ⊢; rw [abs_sub_comm] at h0
  linarith [abs_sub_le (F x) (Φ x) (Φ x₀), abs_sub_le (F x) (Φ x₀) (F x₀)]

private lemma integral_rectSum_tensorBCF_eq {k m : ℕ} (c : Fin k → ℝ) (A B : Fin k → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i)) (a b : Fin m → ℝ →ᵇ ℝ)
    (ν : YoungMeasureSpace ℝ unitMeasure) :
    ∫ p, (∑ i : Fin k, c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) *
        (∫ q, tensorBCF a b q ∂((ν.toFun p.1).prod (ν.toFun p.2))) ∂unitProdMeasure =
      ∑ i : Fin k, ∑ j : Fin m, c i *
        youngMeasurePairingMap unitMeasure ν (a j, ⟨(A i).indicator (fun _ ↦ 1),
          (integrable_indicator_iff (hA i)).2 (integrableOn_const (hs := measure_ne_top _ _))⟩) *
        youngMeasurePairingMap unitMeasure ν (b j, ⟨(B i).indicator (fun _ ↦ 1),
          (integrable_indicator_iff (hB i)).2 (integrableOn_const (hs := measure_ne_top _ _))⟩)
      := by
  have hinner : ∀ p : ℝ × ℝ,
      ∫ q, tensorBCF a b q ∂((ν.toFun p.1).prod (ν.toFun p.2)) =
        ∑ j : Fin m, youngPairing (ν.toFun p.1) (a j) * youngPairing (ν.toFun p.2) (b j) :=
    fun p ↦ by
      have := ν.isYoung.isProbabilityMeasure p.1; have := ν.isYoung.isProbabilityMeasure p.2
      have hj : ∀ j : Fin m, Integrable (fun q : ℝ × ℝ ↦ a j q.1 * b j q.2)
          ((ν.toFun p.1).prod (ν.toFun p.2)) := fun j ↦
        Integrable.of_bound (((a j).continuous.comp continuous_fst).mul
          ((b j).continuous.comp continuous_snd)).aestronglyMeasurable (‖a j‖ * ‖b j‖)
          (.of_forall fun q ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((a j).norm_coe_le_norm q.1) ((b j).norm_coe_le_norm q.2)
              (abs_nonneg _) (norm_nonneg _))
      simp_rw [tensorBCF_apply]; rw [integral_finsetSum _ fun j _ ↦ hj j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [youngPairing_apply, youngPairing_apply, integral_prod_mul]
  have hint_ind : ∀ (φ : ℝ →ᵇ ℝ) {S : Set ℝ}, MeasurableSet S →
      Integrable (fun x ↦ youngPairing (ν.toFun x) φ * S.indicator (fun _ ↦ (1 : ℝ)) x)
        unitMeasure := fun φ S hS ↦ by
    refine Integrable.of_bound
      ((ν.isYoung.stronglyMeasurable_youngPairing φ.continuous.stronglyMeasurable
        |>.aestronglyMeasurable).mul (measurable_one.indicator hS).aestronglyMeasurable)
      ‖φ‖ (.of_forall fun x ↦ ?_)
    have := ν.isYoung.isProbabilityMeasure x
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |S.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by by_cases hx : x ∈ S <;> simp [hx]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans
      (abs_youngPairing_boundedContinuousFunction_le _ _)
  have hint_prod : ∀ (i : Fin k) (j : Fin m),
      Integrable (fun p : ℝ × ℝ ↦
        (c i * (youngPairing (ν.toFun p.1) (a j) * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1)) *
          (youngPairing (ν.toFun p.2) (b j) * (B i).indicator (fun _ ↦ (1 : ℝ)) p.2))
        unitProdMeasure := fun i j ↦
    Integrable.op_fst_snd continuous_mul
      ⟨1, fun x y ↦ by rw [one_mul]; exact norm_mul_le x y⟩
      ((hint_ind (a j) (hA i)).const_mul (c i)) (hint_ind (b j) (hB i))
  have heq : (fun p : ℝ × ℝ ↦
        (∑ i : Fin k, c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) *
          (∫ q, tensorBCF a b q ∂((ν.toFun p.1).prod (ν.toFun p.2)))) =
      fun p ↦ ∑ i : Fin k, ∑ j : Fin m,
        (c i * (youngPairing (ν.toFun p.1) (a j) * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1)) *
          (youngPairing (ν.toFun p.2) (b j) * (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) := by
    ext p; rw [hinner p, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_prod i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unitProdMeasure_def, integral_prod_mul (fun x ↦ c i * (youngPairing (ν.toFun x) (a j) *
      (A i).indicator (fun _ ↦ (1 : ℝ)) x))
    (fun y ↦ youngPairing (ν.toFun y) (b j) * (B i).indicator (fun _ ↦ (1 : ℝ)) y),
    integral_const_mul]
  rfl

private lemma continuous_youngMeasurePairingMap_apply
    (p : (ℝ →ᵇ ℝ) × {g : ℝ → ℝ // Integrable g unitMeasure}) :
    Continuous (fun ν : YoungMeasureSpace ℝ unitMeasure ↦
      youngMeasurePairingMap unitMeasure ν p) :=
  (continuous_apply p).comp (continuous_induced_dom (f := youngMeasurePairingMap unitMeasure))

private lemma continuous_graphonFunctional_tensorBCF_YM {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {m : ℕ} (a b : Fin m → ℝ →ᵇ ℝ) :
    Continuous (fun ν : YoungMeasureSpace ℝ unitMeasure ↦
      graphonFunctional W (tensorBCF a b) ν.toFun) := by
  let PBCF : ℝ × ℝ →ᵇ ℝ := tensorBCF a b
  refine continuous_of_uniform_approx fun η hη ↦ ?_
  let δ : ℝ := η / (‖PBCF‖ + 1)
  obtain ⟨w₀, hw₀_mem, hw₀⟩ :=
    exists_rectSpan_L1_near (μ := unitMeasure) hW (δ := δ) (by positivity)
  rcases hw₀_mem with ⟨k, c, A, B, hA, hB, rfl⟩
  let Φ : YoungMeasureSpace ℝ unitMeasure → ℝ := fun ν ↦
    ∑ i : Fin k, ∑ j : Fin m, c i *
      youngMeasurePairingMap unitMeasure ν
        (a j, ⟨(A i).indicator (fun _ ↦ 1),
          (integrable_indicator_iff (hA i)).2 (integrableOn_const (hs := measure_ne_top _ _))⟩) *
      youngMeasurePairingMap unitMeasure ν
        (b j, ⟨(B i).indicator (fun _ ↦ 1),
          (integrable_indicator_iff (hB i)).2 (integrableOn_const (hs := measure_ne_top _ _))⟩)
  refine ⟨Φ, continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_const.mul (continuous_youngMeasurePairingMap_apply _)).mul
      (continuous_youngMeasurePairingMap_apply _), fun ν ↦ ?_⟩
  dsimp only [PBCF, Φ]
  rw [graphonFunctional_def, ← integral_rectSum_tensorBCF_eq c A B hA hB a b ν]
  have hprod := IsYoungMeasure.prod ν.isYoung ν.isYoung
  have hsm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2))) unitProdMeasure := by
    simpa only [youngPairing_apply, prodYoungMeasure_apply] using
      (hprod.stronglyMeasurable_youngPairing
        PBCF.continuous.stronglyMeasurable).aestronglyMeasurable
  have hbd : ∀ᵐ p ∂unitProdMeasure,
      |∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2))| ≤ ‖PBCF‖ := .of_forall fun p ↦ by
    have : IsProbabilityMeasure ((ν.toFun p.1).prod (ν.toFun p.2)) := by
      rw [← prodYoungMeasure_apply]; exact hprod.isProbabilityMeasure p
    simpa only [youngPairing_apply] using
      abs_youngPairing_boundedContinuousFunction_le ((ν.toFun p.1).prod (ν.toFun p.2)) PBCF
  have hW₀_int : Integrable (fun p : ℝ × ℝ ↦ ∑ i : Fin k,
      c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) unitProdMeasure := by
    rw [unitProdMeasure_def]
    exact integrable_of_mem_rectSpan unitMeasure ⟨k, c, A, B, hA, hB, rfl⟩
  have h_est := integral_abs_mul_sub_mul_le hsm hbd hW hW₀_int
  have h_swap1 : (fun p : ℝ × ℝ ↦
      (∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2))) * Function.uncurry W p) =
      fun p ↦ W p.1 p.2 * ∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2)) :=
    funext fun _ ↦ mul_comm _ _
  have h_swap2 : (fun p : ℝ × ℝ ↦
      (∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2))) * ∑ i : Fin k,
        c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) =
      fun p ↦ (∑ i : Fin k, c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) *
        ∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2)) :=
    funext fun _ ↦ mul_comm _ _
  rw [h_swap1, h_swap2] at h_est
  calc |∫ p, W p.1 p.2 * (∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2))) ∂unitProdMeasure -
        ∫ p, (∑ i : Fin k, c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          (B i).indicator (fun _ ↦ (1 : ℝ)) p.2) *
          (∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2))) ∂unitProdMeasure|
      ≤ ‖PBCF‖ * ∫ p, |Function.uncurry W p - ∑ i : Fin k,
          c i * (A i).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (B i).indicator (fun _ ↦ (1 : ℝ)) p.2| ∂unitProdMeasure := h_est
    _ ≤ ‖PBCF‖ * δ := mul_le_mul_of_nonneg_left hw₀.le (norm_nonneg _)
    _ < η := by
        simp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg PBCF]

private noncomputable def clampProdToBCF {R : ℝ} (hR : 0 ≤ R) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) : ℝ × ℝ →ᵇ ℝ :=
  let hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |f p|) '' (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) :=
    ((isCompact_Icc.prod isCompact_Icc).image hf.abs).bddAbove
  let M : ℝ := sSup ((fun p : ℝ × ℝ ↦ |f p|) '' (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q ↦ f (clampVal R q.1, clampVal R q.2))
    (hf.comp ((continuous_clampVal R).comp continuous_fst |>.prodMk
      ((continuous_clampVal R).comp continuous_snd)))
    M fun q ↦ by
      simpa only [Real.norm_eq_abs] using le_csSup hbdd
        ⟨(clampVal R q.1, clampVal R q.2),
          ⟨clampVal_mem_Icc hR q.1, clampVal_mem_Icc hR q.2⟩, rfl⟩

private lemma clampProdToBCF_apply {R : ℝ} (hR : 0 ≤ R) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (q : ℝ × ℝ) : clampProdToBCF hR hf q = f (clampVal R q.1, clampVal R q.2) := rfl

private lemma graphonFunctional_eq_clampProdToBCF (W : ℝ → ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    graphonFunctional W f ν.toFun = graphonFunctional W (clampProdToBCF hR hf) ν.toFun := by
  rw [graphonFunctional_def, graphonFunctional_def]
  refine integral_congr_ae ((ae_prod_mem_Icc_of_isBoundedYoungMeasure
    ν.isBounded ν.isBounded).mono fun p hp ↦ ?_)
  dsimp only; congr 1
  refine integral_congr_ae (hp.mono fun q hq ↦ ?_)
  rw [clampProdToBCF_apply, clampVal_eq_self hq.1, clampVal_eq_self hq.2]

/-- Continuity of `ν ↦ graphonFunctional W f ν.toFun` on `BoundedYoungMeasure ℝ unitMeasure R`
in the narrow topology, for every `W ∈ L¹(unitProdMeasure)` and continuous `f : ℝ × ℝ → ℝ`. -/
theorem continuous_graphonFunctional_boundedYoungMeasure {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (R : ℝ) :
    Continuous (fun ν : BoundedYoungMeasure ℝ unitMeasure R ↦
      graphonFunctional W f ν.toFun) := by
  by_cases hR : 0 ≤ R
  · refine continuous_of_uniform_approx fun η hη ↦ ?_
    let fR : ℝ × ℝ →ᵇ ℝ := clampProdToBCF hR hf
    let Wnorm : ℝ := ∫ p, |Function.uncurry W p| ∂unitProdMeasure
    have hWnorm : 0 ≤ Wnorm := integral_nonneg fun _ ↦ abs_nonneg _
    let δ : ℝ := η / (Wnorm + 1)
    obtain ⟨m, a, b, happrox⟩ := exists_tensorBCF_near_clamped hR fR (δ := δ) (by positivity)
    let PBCF : ℝ × ℝ →ᵇ ℝ := tensorBCF a b
    refine ⟨fun ν ↦ graphonFunctional W PBCF ν.toFun,
      (continuous_graphonFunctional_tensorBCF_YM hW a b).comp
        BoundedYoungMeasure.continuous_toYoungMeasureSpace, fun ν ↦ ?_⟩
    dsimp only
    rw [graphonFunctional_eq_clampProdToBCF W hR hf ν, graphonFunctional_def, graphonFunctional_def]
    have hprod := IsYoungMeasure.prod ν.isBounded.isYoungMeasure ν.isBounded.isYoungMeasure
    have hi_fR := integrable_W_mul_integral_BCF hW ν.isBounded.isYoungMeasure fR
    have hi_P := integrable_W_mul_integral_BCF hW ν.isBounded.isYoungMeasure PBCF
    rw [← integral_sub hi_fR hi_P]
    refine abs_integral_le_integral_abs.trans_lt ?_
    have hmono : ∫ p, |W p.1 p.2 * (∫ q, fR q ∂((ν.toFun p.1).prod (ν.toFun p.2))) -
          W p.1 p.2 * (∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2)))| ∂unitProdMeasure ≤
        ∫ p, δ * |Function.uncurry W p| ∂unitProdMeasure := by
      refine integral_mono_ae (hi_fR.sub hi_P).abs (hW.abs.const_mul δ) ?_
      filter_upwards [ae_prod_mem_Icc_of_isBoundedYoungMeasure
        ν.isBounded ν.isBounded] with p hp
      rw [prodYoungMeasure_apply] at hp
      have : IsProbabilityMeasure ((ν.toFun p.1).prod (ν.toFun p.2)) := by
        rw [← prodYoungMeasure_apply]; exact hprod.isProbabilityMeasure p
      rw [← mul_sub, abs_mul, Function.uncurry_apply_pair, mul_comm δ]
      have hdiff_q : |∫ q, fR q ∂((ν.toFun p.1).prod (ν.toFun p.2)) -
          ∫ q, PBCF q ∂((ν.toFun p.1).prod (ν.toFun p.2))| ≤ δ := by
        rw [← integral_sub (fR.integrable _) (PBCF.integrable _)]
        refine abs_integral_le_integral_abs.trans ((integral_mono_ae
          ((fR.integrable _).sub (PBCF.integrable _)).abs (integrable_const _)
          (hp.mono fun q hq ↦ by
            dsimp only [Pi.sub_apply]; rw [abs_sub_comm]
            exact (happrox q.1 q.2 hq.1 hq.2).le)).trans_eq (by simp))
      exact mul_le_mul_of_nonneg_left hdiff_q (abs_nonneg _)
    rw [integral_const_mul] at hmono
    refine hmono.trans_lt ?_
    simp only [δ]; rw [mul_comm, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  · rw [continuous_iff_continuousAt]; intro ν; exact absurd ν.isBounded.nonneg hR

/-- Topological continuity of `graphonDirichlet W` on `BoundedYoungMeasure ℝ unitMeasure R`
with respect to the narrow topology, for every `W ∈ L¹(unitProdMeasure)`. -/
theorem continuous_graphonDirichlet_boundedYoungMeasure {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) (R : ℝ) :
    Continuous (fun ν : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonDirichlet W ν.toFun) := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) := by fun_prop
  simpa only [graphonDirichlet_def] using
    continuous_graphonFunctional_boundedYoungMeasure hW hcont R

/-- Extended-real graphon Ginzburg–Landau functional `GL^W_ε` on
`BoundedYoungMeasure ℝ unitMeasure R`. -/
noncomputable def graphonGLBoundedEreal {R : ℝ} (W : ℝ → ℝ → ℝ) (ε : ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) : EReal :=
  (graphonGL W ε ν.toFun : EReal)

/-- Definitional formula for `graphonGLBoundedEreal`. -/
theorem graphonGLBoundedEreal_def {R : ℝ} (W : ℝ → ℝ → ℝ) (ε : ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    graphonGLBoundedEreal W ε ν = (graphonGL W ε ν.toFun : EReal) := rfl

/-- Decomposition of `graphonGLBoundedEreal` as double-well penalty plus Dirichlet energy. -/
theorem graphonGLBoundedEreal_eq_add {R : ℝ} (W : ℝ → ℝ → ℝ) (ε : ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    graphonGLBoundedEreal W ε ν =
      doubleWellBoundedEreal doubleWell ε ν + (graphonDirichlet W ν.toFun : EReal) := by
  rw [graphonGLBoundedEreal_def, graphonGL_def, add_comm, EReal.coe_add,
    doubleWellBoundedEreal_def]

/-- Extended-real graphon total variation functional `TV^W` on
`BoundedYoungMeasure ℝ unitMeasure R`. -/
noncomputable def graphonTVBoundedEreal {R : ℝ} (W : ℝ → ℝ → ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) : EReal :=
  graphonTV W ν.toFun

/-- Definitional formula for `graphonTVBoundedEreal`. -/
theorem graphonTVBoundedEreal_def {R : ℝ} (W : ℝ → ℝ → ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    graphonTVBoundedEreal W ν = graphonTV W ν.toFun := rfl

/-- Decomposition of `graphonTVBoundedEreal` as `indicatorBinaryBoundedEreal` plus
`graphonDirichlet`. -/
theorem graphonTVBoundedEreal_eq_indicator_add_dirichlet {R : ℝ} (W : ℝ → ℝ → ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    graphonTVBoundedEreal W ν =
      indicatorBinaryBoundedEreal R ν + (graphonDirichlet W ν.toFun : EReal) := by
  by_cases hbin : IsBinaryYoungMeasure ν.toFun
  · rw [graphonTVBoundedEreal_def, graphonDirichlet_eq_graphonTV_of_isBinary W hbin,
      indicatorBinaryBoundedEreal_of_isBinary hbin, zero_add]
  · rw [graphonTVBoundedEreal_def, graphonTV_of_not_isBinary hbin,
      indicatorBinaryBoundedEreal_of_not_isBinary hbin, EReal.top_add_coe]

/-- **Theorem (`\label{thm: graphon gl convergence ep limit}`, bounded Young measures):** for any
`W ∈ L¹(unitProdMeasure)` (in particular any `W ∈ L^∞`), `GL^W_ε` `Γ`-converges to `TV^W` on
`BoundedYoungMeasure ℝ unitMeasure R` along `𝓝[>] (0 : ℝ)`. -/
theorem tendstoGammaFilter_graphonGL_bounded {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) (R : ℝ) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (graphonGLBoundedEreal (R := R) W)
      (graphonTVBoundedEreal (R := R) W) := by
  convert (tendstoGammaFilter_doubleWellBoundedEreal_doubleWell R).add_continuous
    (continuous_graphonDirichlet_boundedYoungMeasure hW R) using 1
  · ext ε ν; exact graphonGLBoundedEreal_eq_add W ε ν
  · ext ν; exact graphonTVBoundedEreal_eq_indicator_add_dirichlet W ν

/-- Sequential version of `tendstoGammaFilter_graphonGL_bounded` for any positive sequence
`ε k → 0`. -/
theorem tendstoGamma_graphonGL_bounded {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) (R : ℝ)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k ↦ graphonGLBoundedEreal (R := R) W (ε k))
      (graphonTVBoundedEreal (R := R) W) := by
  convert (tendstoGamma_doubleWellBoundedEreal R continuous_doubleWell doubleWell_nonneg
    (fun _ ↦ doubleWell_eq_zero_iff) hε_pos hε_lim).add_continuous
    (continuous_graphonDirichlet_boundedYoungMeasure hW R) using 1
  · ext k ν; exact graphonGLBoundedEreal_eq_add W (ε k) ν
  · ext ν; exact graphonTVBoundedEreal_eq_indicator_add_dirichlet W ν

/-- Specialization of `tendstoGammaFilter_graphonGL_bounded` to any canonical
`TauCeti.DenseGraphLimits.SymmKernel ℝ unitMeasure`. -/
theorem tendstoGammaFilter_graphonGL_bounded_symmKernel
    (W : TauCeti.DenseGraphLimits.SymmKernel ℝ unitMeasure) (R : ℝ) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (graphonGLBoundedEreal (R := R) W)
      (graphonTVBoundedEreal (R := R) W) := by
  obtain ⟨C, hC⟩ := W.bdd'
  exact tendstoGammaFilter_graphonGL_bounded
    (Integrable.of_bound W.meas'.aestronglyMeasurable C (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, Function.uncurry_apply_pair]; exact hC p.1 p.2)) R

end Limit4Bounded

/-! ### 3. Limit (4) on Full `YoungMeasureSpace` (`0 ≤ W` Measurable) -/

section Limit4YoungMeasureSpace

/-- Extended-nonnegative graphon Dirichlet energy in `ℝ≥0∞`, valid for all Young measures without
support-boundedness assumptions. -/
noncomputable def graphonDirichletENN (W : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (W p.1 p.2) *
    ∫⁻ q, ENNReal.ofReal ((q.1 - q.2) ^ 2) ∂((ν p.1).prod (ν p.2)) ∂unitProdMeasure

/-- Definitional formula for `graphonDirichletENN`. -/
theorem graphonDirichletENN_def (W : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) :
    graphonDirichletENN W ν =
      ∫⁻ p, ENNReal.ofReal (W p.1 p.2) *
        ∫⁻ q, ENNReal.ofReal ((q.1 - q.2) ^ 2) ∂((ν p.1).prod (ν p.2)) ∂unitProdMeasure := rfl

/-- Extended-real graphon Ginzburg–Landau functional on all of `YoungMeasureSpace ℝ unitMeasure`. -/
noncomputable def graphonGLEreal_YM (W : ℝ → ℝ → ℝ) (ε : ℝ)
    (ν : YoungMeasureSpace ℝ unitMeasure) : EReal :=
  (graphonDirichletENN W ν.toFun : EReal) + doubleWellEreal doubleWell ε ν

/-- Definitional formula for `graphonGLEreal_YM`. -/
theorem graphonGLEreal_YM_def (W : ℝ → ℝ → ℝ) (ε : ℝ)
    (ν : YoungMeasureSpace ℝ unitMeasure) :
    graphonGLEreal_YM W ε ν =
      (graphonDirichletENN W ν.toFun : EReal) + doubleWellEreal doubleWell ε ν := rfl

/-- Extended-real graphon total variation functional on all of `YoungMeasureSpace ℝ unitMeasure`. -/
noncomputable def graphonTVEreal_YM (W : ℝ → ℝ → ℝ)
    (ν : YoungMeasureSpace ℝ unitMeasure) : EReal :=
  (graphonDirichletENN W ν.toFun : EReal) + indicatorBinaryEreal ν

/-- Definitional formula for `graphonTVEreal_YM`. -/
theorem graphonTVEreal_YM_def (W : ℝ → ℝ → ℝ) (ν : YoungMeasureSpace ℝ unitMeasure) :
    graphonTVEreal_YM W ν =
      (graphonDirichletENN W ν.toFun : EReal) + indicatorBinaryEreal ν := rfl

/-- For nonnegative `W ∈ L¹(unitProdMeasure)`, `graphonDirichletENN` agrees with
`ENNReal.ofReal (graphonDirichlet W ν.toFun)` on every `BoundedYoungMeasure ℝ unitMeasure R`. -/
theorem graphonDirichletENN_eq_ofReal_graphonDirichlet_bounded {W : ℝ → ℝ → ℝ}
    (hW_nn : ∀ x y, 0 ≤ W x y) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {R : ℝ} (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    graphonDirichletENN W ν.toFun = ENNReal.ofReal (graphonDirichlet W ν.toFun) := by
  have hae := ae_prod_mem_Icc_of_isBoundedYoungMeasure ν.isBounded ν.isBounded
  let fR : ℝ × ℝ →ᵇ ℝ :=
    clampProdToBCF ν.isBounded.nonneg (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2)
  have hprod := IsYoungMeasure.prod ν.isBounded.isYoungMeasure ν.isBounded.isYoungMeasure
  have hcongr_sq : ∀ p, p ∈ {p : ℝ × ℝ | ∀ᵐ q ∂((ν.toFun p.1).prod (ν.toFun p.2)),
      q.1 ∈ Set.Icc (-R) R ∧ q.2 ∈ Set.Icc (-R) R} →
      (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) =ᵐ[(ν.toFun p.1).prod (ν.toFun p.2)] fR :=
    fun p hp ↦ hp.mono fun q hq ↦ by
      rw [clampProdToBCF_apply, clampVal_eq_self hq.1, clampVal_eq_self hq.2]
  have hinner_eq : ∀ᵐ p ∂unitProdMeasure,
      ∫⁻ q, ENNReal.ofReal ((q.1 - q.2) ^ 2) ∂((ν.toFun p.1).prod (ν.toFun p.2)) =
        ENNReal.ofReal (∫ q, (q.1 - q.2) ^ 2 ∂((ν.toFun p.1).prod (ν.toFun p.2))) := by
    filter_upwards [hae] with p hp
    have : IsProbabilityMeasure ((ν.toFun p.1).prod (ν.toFun p.2)) := by
      rw [← prodYoungMeasure_apply]; exact hprod.isProbabilityMeasure p
    exact (ofReal_integral_eq_lintegral_ofReal
      ((fR.integrable _).congr (hcongr_sq p hp).symm) (.of_forall fun _ ↦ sq_nonneg _)).symm
  have houter_int : Integrable
      (fun p : ℝ × ℝ ↦ W p.1 p.2 * ∫ q, (q.1 - q.2) ^ 2 ∂((ν.toFun p.1).prod (ν.toFun p.2)))
      unitProdMeasure :=
    (integrable_W_mul_integral_BCF hW_int ν.isBounded.isYoungMeasure fR).congr
      (hae.mono fun p hp ↦ by dsimp only; rw [integral_congr_ae (hcongr_sq p hp)])
  have houter_nn : ∀ p : ℝ × ℝ,
      0 ≤ W p.1 p.2 * ∫ q, (q.1 - q.2) ^ 2 ∂((ν.toFun p.1).prod (ν.toFun p.2)) := fun p ↦
    mul_nonneg (hW_nn p.1 p.2) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_prod : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (W p.1 p.2) *
        ∫⁻ q, ENNReal.ofReal ((q.1 - q.2) ^ 2) ∂((ν.toFun p.1).prod (ν.toFun p.2)))
      =ᵐ[unitProdMeasure] fun p ↦ ENNReal.ofReal
        (W p.1 p.2 * ∫ q, (q.1 - q.2) ^ 2 ∂((ν.toFun p.1).prod (ν.toFun p.2))) :=
    hinner_eq.mono fun p hp ↦ by dsimp only; rw [hp, ENNReal.ofReal_mul (hW_nn p.1 p.2)]
  rw [graphonDirichletENN_def, lintegral_congr_ae hae_prod,
    ← ofReal_integral_eq_lintegral_ofReal houter_int (.of_forall houter_nn),
    ← graphonFunctional_def, ← graphonDirichlet_def]

/-- Coercion of `graphonDirichletENN` to `EReal` equals `(graphonDirichlet W ν.toFun : EReal)`
on bounded Young measures for nonnegative `W ∈ L¹(unitProdMeasure)`. -/
theorem coe_graphonDirichletENN_bounded {W : ℝ → ℝ → ℝ} (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) {R : ℝ}
    (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    (graphonDirichletENN W ν.toFun : EReal) = (graphonDirichlet W ν.toFun : EReal) := by
  have hD_nn : 0 ≤ graphonDirichlet W ν.toFun := by
    rw [graphonDirichlet_def, graphonFunctional_def]
    exact integral_nonneg fun p ↦ mul_nonneg (hW_nn p.1 p.2) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [graphonDirichletENN_eq_ofReal_graphonDirichlet_bounded hW_nn hW_int ν,
    EReal.coe_ennreal_ofReal, max_eq_left hD_nn]

/-- Agreement between `graphonGLEreal_YM` and `graphonGLBoundedEreal` for `0 < ε` and nonnegative
`W ∈ L¹(unitProdMeasure)`. -/
theorem graphonGLEreal_YM_eq_bounded {W : ℝ → ℝ → ℝ} (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    graphonGLEreal_YM W ε ν.toYoungMeasureSpace = graphonGLBoundedEreal W ε ν := by
  change (graphonDirichletENN W ν.toFun : EReal) +
      doubleWellEreal doubleWell ε ν.toYoungMeasureSpace =
    graphonGLBoundedEreal W ε ν
  rw [coe_graphonDirichletENN_bounded hW_nn hW_int ν,
    doubleWellEreal_bounded_eq continuous_doubleWell doubleWell_nonneg hε ν,
    add_comm, graphonGLBoundedEreal_eq_add]

/-- Agreement between `graphonTVEreal_YM` and `graphonTV` on all of
`YoungMeasureSpace ℝ unitMeasure` for nonnegative `W ∈ L¹(unitProdMeasure)`. -/
theorem graphonTVEreal_YM_eq_graphonTV {W : ℝ → ℝ → ℝ} (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (ν : YoungMeasureSpace ℝ unitMeasure) :
    graphonTVEreal_YM W ν = graphonTV W ν.toFun := by
  by_cases hbin : IsBinaryYoungMeasure ν.toFun
  · let νb : BoundedYoungMeasure ℝ unitMeasure 1 := ⟨ν.toFun, hbin.isBoundedYoungMeasure⟩
    have h1 := coe_graphonDirichletENN_bounded hW_nn hW_int νb
    rw [graphonTVEreal_YM_def, indicatorBinaryEreal_of_isBinary hbin, add_zero, h1,
      graphonDirichlet_eq_graphonTV_of_isBinary W hbin]
  · rw [graphonTVEreal_YM_def, indicatorBinaryEreal_of_not_isBinary hbin,
      EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _), graphonTV_of_not_isBinary hbin]

private lemma clampVal_comp_of_le {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂) (t : ℝ) :
    clampVal K₁ (clampVal K₂ t) = clampVal K₁ t := by
  rcases lt_or_ge t (-K₁) with hlt | hge
  · have hc2 : clampVal K₂ t ≤ -K₁ := by
      rw [clampVal_def]; exact max_le (by linarith) ((min_le_right _ _).trans hlt.le)
    rw [clampVal_def, min_eq_right (hc2.trans (by linarith)), max_eq_left hc2,
      clampVal_def, min_eq_right (hlt.le.trans (by linarith)), max_eq_left hlt.le]
  · rcases le_or_gt t K₁ with hle | hgt
    · rw [clampVal_eq_self ⟨by linarith, hle.trans hK⟩, clampVal_eq_self ⟨hge, hle⟩]
    · have hc2 : K₁ ≤ clampVal K₂ t := by
        rw [clampVal_def]; exact le_max_of_le_right (le_min hK hgt.le)
      rw [clampVal_def, min_eq_left hc2, max_eq_right (by linarith),
        clampVal_def, min_eq_left hgt.le, max_eq_right (by linarith)]

private lemma abs_clampVal_sub_le {M : ℝ} (hM : 0 ≤ M) (a b : ℝ) :
    |clampVal M a - clampVal M b| ≤ |a - b| := by
  simpa [clampVal_def, truncation_def] using
    abs_truncation_sub_le hM (fun t : ℝ ↦ if t = 0 then a else b) 0 1

private lemma sq_sub_clampVal_mono {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂) (q : ℝ × ℝ) :
    (clampVal K₁ q.1 - clampVal K₁ q.2) ^ 2 ≤ (clampVal K₂ q.1 - clampVal K₂ q.2) ^ 2 := by
  rw [← sq_abs (clampVal K₁ q.1 - clampVal K₁ q.2), ← sq_abs (clampVal K₂ q.1 - clampVal K₂ q.2)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [← clampVal_comp_of_le hK₁ hK q.1, ← clampVal_comp_of_le hK₁ hK q.2]
  exact abs_clampVal_sub_le hK₁ _ _

private lemma integrable_min_nat_kernel {W : ℝ → ℝ → ℝ}
    (hW_meas : Measurable (Function.uncurry W)) (hW_nn : ∀ x y, 0 ≤ W x y) (K : ℕ) :
    Integrable (Function.uncurry fun x y ↦ min (K : ℝ) (W x y)) unitProdMeasure := by
  refine Integrable.of_bound
    ((measurable_const.min hW_meas).aestronglyMeasurable) (K : ℝ) (.of_forall fun p ↦ ?_)
  have hnn : 0 ≤ min (K : ℝ) (W p.1 p.2) := le_min (Nat.cast_nonneg K) (hW_nn p.1 p.2)
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_of_nonneg hnn]
  exact min_le_left _ _

private noncomputable def clampedSqDiffBCF (K : ℕ) : ℝ × ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q : ℝ × ℝ ↦ (clampVal (K : ℝ) q.1 - clampVal (K : ℝ) q.2) ^ 2)
    ((((continuous_clampVal (K : ℝ)).comp continuous_fst).sub
      ((continuous_clampVal (K : ℝ)).comp continuous_snd)).pow 2)
    ((2 * (K : ℝ)) ^ 2) fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        ← sq_abs (clampVal (K : ℝ) q.1 - clampVal (K : ℝ) q.2)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      linarith [abs_sub (clampVal (K : ℝ) q.1) (clampVal (K : ℝ) q.2),
        abs_clampVal_le (Nat.cast_nonneg K) q.1, abs_clampVal_le (Nat.cast_nonneg K) q.2]

private lemma clampedSqDiffBCF_apply (K : ℕ) (q : ℝ × ℝ) :
    clampedSqDiffBCF K q = (clampVal (K : ℝ) q.1 - clampVal (K : ℝ) q.2) ^ 2 := rfl

private lemma continuous_truncGraphonDirichlet {W : ℝ → ℝ → ℝ}
    (hW_meas : Measurable (Function.uncurry W)) (hW_nn : ∀ x y, 0 ≤ W x y) (K : ℕ) :
    Continuous (fun ν : YoungMeasureSpace ℝ unitMeasure ↦
      graphonFunctional (fun x y ↦ min (K : ℝ) (W x y)) (clampedSqDiffBCF K) ν.toFun) := by
  let c₁ : ℝ →ᵇ ℝ := clampToBCF (Nat.cast_nonneg K) continuous_id
  let c₂ : ℝ →ᵇ ℝ := c₁ * c₁
  let oneBCF : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ 1
  let a : Fin 3 → ℝ →ᵇ ℝ := ![c₂, (-2 : ℝ) • c₁, oneBCF]
  let b : Fin 3 → ℝ →ᵇ ℝ := ![oneBCF, c₁, c₂]
  have hf_eq : (⇑(clampedSqDiffBCF K) : ℝ × ℝ → ℝ) = tensorBCF a b := funext fun q ↦ by
    simp only [clampedSqDiffBCF_apply, tensorBCF_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, a, b, c₂, c₁, oneBCF, FunLike.coe_mul, Pi.mul_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, clampToBCF_apply, id_eq,
      BoundedContinuousFunction.const_apply]
    ring
  rw [hf_eq]
  exact continuous_graphonFunctional_tensorBCF_YM (integrable_min_nat_kernel hW_meas hW_nn K) a b

private lemma coe_ennreal_iSup (x : ℕ → ℝ≥0∞) :
    ((⨆ K : ℕ, x K : ℝ≥0∞) : EReal) = ⨆ K : ℕ, (x K : EReal) := by
  refine le_antisymm ?_ (iSup_le fun K ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iSup x K))
  set b : EReal := ⨆ K : ℕ, (x K : EReal)
  have hb_nn : 0 ≤ b := (EReal.coe_ennreal_nonneg (x 0)).trans (le_iSup (fun K ↦ (x K : EReal)) 0)
  rw [← EReal.coe_toENNReal hb_nn]
  refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (iSup_le fun K ↦ ?_)
  simpa only [EReal.toENNReal_coe] using
    EReal.toENNReal_le_toENNReal (le_iSup (fun n ↦ (x n : EReal)) K)

private lemma graphonDirichletENN_eq_iSup {W : ℝ → ℝ → ℝ}
    (hW_meas : Measurable (Function.uncurry W)) (hW_nn : ∀ x y, 0 ≤ W x y)
    (ν : YoungMeasureSpace ℝ unitMeasure) :
    (graphonDirichletENN W ν.toFun : EReal) =
      ⨆ K : ℕ, ((graphonFunctional (fun x y ↦ min (K : ℝ) (W x y))
        (clampedSqDiffBCF K) ν.toFun : ℝ) : EReal) := by
  let WK : ℕ → ℝ → ℝ → ℝ := fun K x y ↦ min (K : ℝ) (W x y)
  have hWK_nn : ∀ K x y, 0 ≤ WK K x y := fun K x y ↦ le_min (Nat.cast_nonneg K) (hW_nn x y)
  have hfK_nn : ∀ K q, 0 ≤ clampedSqDiffBCF K q := fun _ _ ↦ sq_nonneg _
  have hfK_mono : ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ → ∀ q, clampedSqDiffBCF K₁ q ≤ clampedSqDiffBCF K₂ q :=
    fun hK q ↦ sq_sub_clampVal_mono (Nat.cast_nonneg _) (by exact_mod_cast hK) q
  have hWK_mono : ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ → ∀ x y, WK K₁ x y ≤ WK K₂ x y := fun hK x y ↦
    min_le_min (by exact_mod_cast hK) le_rfl
  have hg_eq : ∀ q : ℝ × ℝ,
      ENNReal.ofReal ((q.1 - q.2) ^ 2) = ⨆ K : ℕ, ENNReal.ofReal (clampedSqDiffBCF K q) :=
    fun q ↦ le_antisymm (by
      obtain ⟨N, hN⟩ := exists_nat_ge (max |q.1| |q.2|)
      have hfeq : clampedSqDiffBCF N q = (q.1 - q.2) ^ 2 := by
        rw [clampedSqDiffBCF_apply, clampVal_eq_self (abs_le.1 ((le_max_left _ _).trans hN)),
          clampVal_eq_self (abs_le.1 ((le_max_right _ _).trans hN))]
      exact hfeq ▸ le_iSup (fun K ↦ ENNReal.ofReal (clampedSqDiffBCF K q)) N)
      (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal <| by
        rw [clampedSqDiffBCF_apply, ← sq_abs (clampVal (K : ℝ) q.1 - clampVal (K : ℝ) q.2),
          ← sq_abs (q.1 - q.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampVal_sub_le (Nat.cast_nonneg K) q.1 q.2) 2)
  let h_term : ℕ → ℝ × ℝ → ℝ≥0∞ := fun K p ↦ ENNReal.ofReal (WK K p.1 p.2) *
    ∫⁻ q, ENNReal.ofReal (clampedSqDiffBCF K q) ∂((ν.toFun p.1).prod (ν.toFun p.2))
  have hh_meas : ∀ K, Measurable (h_term K) := fun K ↦ by
    have hm := (ENNReal.measurable_ofReal.comp
      (clampedSqDiffBCF K).continuous.measurable).lintegral_kernel
      (κ := (IsYoungMeasure.prod ν.isYoung ν.isYoung).toKernel)
    refine (ENNReal.measurable_ofReal.comp (measurable_const.min hW_meas)).mul ?_
    simpa only [IsYoungMeasure.toKernel_apply, prodYoungMeasure_apply,
      Function.comp_apply] using hm
  have hh_mono : Monotone h_term := fun K₁ K₂ hK p ↦
    mul_le_mul' (ENNReal.ofReal_le_ofReal (hWK_mono hK p.1 p.2))
      (lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (hfK_mono hK q))
  have hh_sup : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (W p.1 p.2) * ∫⁻ q, ENNReal.ofReal ((q.1 - q.2) ^ 2)
          ∂((ν.toFun p.1).prod (ν.toFun p.2)) =
        ⨆ K : ℕ, h_term K p := fun p ↦ by
    have hinner_sup : ∫⁻ q, ENNReal.ofReal ((q.1 - q.2) ^ 2) ∂((ν.toFun p.1).prod (ν.toFun p.2)) =
        ⨆ K : ℕ, ∫⁻ q, ENNReal.ofReal (clampedSqDiffBCF K q)
          ∂((ν.toFun p.1).prod (ν.toFun p.2)) := by
      simp_rw [hg_eq]
      exact lintegral_iSup
        (fun K ↦ ENNReal.measurable_ofReal.comp (clampedSqDiffBCF K).continuous.measurable)
        (fun _ _ hK q ↦ ENNReal.ofReal_le_ofReal (hfK_mono hK q))
    rw [hinner_sup, ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun K ↦ ?_) (iSup_le fun K ↦ le_iSup_of_le K
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) le_rfl))
    obtain ⟨N, hN⟩ := exists_nat_ge (W p.1 p.2)
    let M := max K N
    have hWM : WK M p.1 p.2 = W p.1 p.2 :=
      min_eq_right (hN.trans (by exact_mod_cast le_max_right K N))
    have hfKM : ∫⁻ q, ENNReal.ofReal (clampedSqDiffBCF K q)
          ∂((ν.toFun p.1).prod (ν.toFun p.2)) ≤
        ∫⁻ q, ENNReal.ofReal (clampedSqDiffBCF M q)
          ∂((ν.toFun p.1).prod (ν.toFun p.2)) :=
      lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (hfK_mono (le_max_left K N) q)
    refine le_trans ?_ (le_iSup (fun n ↦ h_term n p) M)
    dsimp only [h_term]; rw [hWM]; gcongr
  have h_enn : graphonDirichletENN W ν.toFun = ⨆ K : ℕ, ∫⁻ p, h_term K p ∂unitProdMeasure := by
    rw [graphonDirichletENN_def]; simp_rw [hh_sup]; exact lintegral_iSup hh_meas hh_mono
  have h_term_eq : ∀ K : ℕ, ∫⁻ p, h_term K p ∂unitProdMeasure =
      ENNReal.ofReal (graphonFunctional (WK K) (clampedSqDiffBCF K) ν.toFun) := fun K ↦ by
    have hprod := IsYoungMeasure.prod ν.isYoung ν.isYoung
    have hinner_eq : ∀ p : ℝ × ℝ,
        ∫⁻ q, ENNReal.ofReal (clampedSqDiffBCF K q) ∂((ν.toFun p.1).prod (ν.toFun p.2)) =
          ENNReal.ofReal (∫ q, clampedSqDiffBCF K q ∂((ν.toFun p.1).prod (ν.toFun p.2))) :=
      fun p ↦ by
        have : IsProbabilityMeasure ((ν.toFun p.1).prod (ν.toFun p.2)) := by
          rw [← prodYoungMeasure_apply]; exact hprod.isProbabilityMeasure p
        exact (ofReal_integral_eq_lintegral_ofReal ((clampedSqDiffBCF K).integrable _)
          (.of_forall (hfK_nn K))).symm
    have houter_int := integrable_W_mul_integral_BCF
      (integrable_min_nat_kernel hW_meas hW_nn K) ν.isYoung (clampedSqDiffBCF K)
    have houter_nn : ∀ p : ℝ × ℝ,
        0 ≤ WK K p.1 p.2 * ∫ q, clampedSqDiffBCF K q ∂((ν.toFun p.1).prod (ν.toFun p.2)) :=
      fun p ↦ mul_nonneg (hWK_nn K p.1 p.2) (integral_nonneg (hfK_nn K))
    have h_eq : (fun p : ℝ × ℝ ↦ h_term K p) = fun p ↦ ENNReal.ofReal (WK K p.1 p.2 *
        ∫ q, clampedSqDiffBCF K q ∂((ν.toFun p.1).prod (ν.toFun p.2))) := funext fun p ↦ by
      dsimp only [h_term]; rw [hinner_eq p, ENNReal.ofReal_mul (hWK_nn K p.1 p.2)]
    rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal houter_int (.of_forall houter_nn)]
    exact congrArg ENNReal.ofReal (graphonFunctional_def (WK K) (clampedSqDiffBCF K) ν.toFun).symm
  rw [h_enn, coe_ennreal_iSup]
  refine iSup_congr fun K ↦ ?_
  have hD_nn : 0 ≤ graphonFunctional (WK K) (clampedSqDiffBCF K) ν.toFun := by
    rw [graphonFunctional_def]
    exact integral_nonneg fun p ↦ mul_nonneg (hWK_nn K p.1 p.2) (integral_nonneg (hfK_nn K))
  rw [h_term_eq K, EReal.coe_ennreal_ofReal, max_eq_left hD_nn]

/-- Lower semicontinuity of `ν ↦ (graphonDirichletENN W ν.toFun : EReal)` on all of
`YoungMeasureSpace ℝ unitMeasure` in the narrow topology, for any nonnegative jointly measurable
kernel `W`. -/
theorem lowerSemicontinuous_graphonDirichletENN {W : ℝ → ℝ → ℝ}
    (hW_meas : Measurable (Function.uncurry W)) (hW_nn : ∀ x y, 0 ≤ W x y) :
    LowerSemicontinuous (fun ν : YoungMeasureSpace ℝ unitMeasure ↦
      (graphonDirichletENN W ν.toFun : EReal)) := by
  have heq : (fun ν : YoungMeasureSpace ℝ unitMeasure ↦ (graphonDirichletENN W ν.toFun : EReal)) =
      fun ν ↦ ⨆ K : ℕ, ((graphonFunctional (fun x y ↦ min (K : ℝ) (W x y))
        (clampedSqDiffBCF K) ν.toFun : ℝ) : EReal) :=
    funext fun ν ↦ graphonDirichletENN_eq_iSup hW_meas hW_nn ν
  rw [heq]
  exact lowerSemicontinuous_iSup fun K ↦
    (continuous_coe_real_ereal.comp
      (continuous_truncGraphonDirichlet hW_meas hW_nn K)).lowerSemicontinuous

private lemma tendstoGammaFilter_graphonGL_YM_general {ι : Type*} {l : Filter ι}
    {ε : ι → ℝ} (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_lim : Tendsto ε l (𝓝 0))
    {W : ℝ → ℝ → ℝ} (hW_meas : Measurable (Function.uncurry W)) (hW_nn : ∀ x y, 0 ≤ W x y) :
    TauCeti.TendstoGammaFilter l (fun i ↦ graphonGLEreal_YM W (ε i)) (graphonTVEreal_YM W) := by
  have h_dw := tendstoGammaFilter_doubleWellEreal_general hε_pos hε_lim continuous_doubleWell
    doubleWell_nonneg (fun _ ↦ doubleWell_eq_zero_iff)
  have h_dir := PaperLib.Analysis.CalculusOfVariations.LowerSemicontinuous.tendstoGammaFilter_const
    (l := l) (lowerSemicontinuous_graphonDirichletENN hW_meas hW_nn)
  refine ⟨fun ν u hu ↦ ?_, fun ν ↦ ⟨fun _ ↦ ν, tendsto_const_nhds, ?_⟩⟩
  · calc graphonTVEreal_YM W ν
        = (graphonDirichletENN W ν.toFun : EReal) + indicatorBinaryEreal ν := rfl
      _ ≤ liminf (fun i ↦ (graphonDirichletENN W (u i).toFun : EReal)) l +
            liminf (fun i ↦ doubleWellEreal doubleWell (ε i) (u i)) l :=
          add_le_add (h_dir.hasGammaLiminf.le_liminf hu) (h_dw.hasGammaLiminf.le_liminf hu)
      _ ≤ liminf (fun i ↦ graphonGLEreal_YM W (ε i) (u i)) l := EReal.le_liminf_add
  · by_cases hbin : IsBinaryYoungMeasure ν.toFun
    · have heq : ∀ i, graphonGLEreal_YM W (ε i) ν = graphonTVEreal_YM W ν := fun i ↦ by
        rw [graphonGLEreal_YM_def, graphonTVEreal_YM_def,
          doubleWellEreal_eq_zero_of_isBinary doubleWell_one doubleWell_neg_one (ε i) hbin,
          indicatorBinaryEreal_of_isBinary hbin]
      simp_rw [heq]; exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun _ ↦ le_rfl)
    · rw [graphonTVEreal_YM_def, indicatorBinaryEreal_of_not_isBinary hbin,
        EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      exact le_top

/-- **Theorem (`\label{thm: graphon gl convergence ep limit}`, full `YoungMeasureSpace`):** for
any nonnegative jointly measurable kernel `W : ℝ → ℝ → ℝ`, `graphonGLEreal_YM W` `Γ`-converges to
`graphonTVEreal_YM W` along `𝓝[>] (0 : ℝ)` on all of `YoungMeasureSpace ℝ unitMeasure`. When
`W ∈ L¹(unitProdMeasure)`, `graphonTVEreal_YM W ν = graphonTV W ν.toFun` everywhere and
`graphonGLEreal_YM W` agrees with `graphonGLBoundedEreal W` on bounded Young measures. -/
theorem tendstoGammaFilter_graphonGL_YM {W : ℝ → ℝ → ℝ}
    (hW_meas : Measurable (Function.uncurry W)) (hW_nn : ∀ x y, 0 ≤ W x y) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (graphonGLEreal_YM W) (graphonTVEreal_YM W) :=
  tendstoGammaFilter_graphonGL_YM_general self_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds) hW_meas hW_nn

/-- Sequential version of `tendstoGammaFilter_graphonGL_YM` for any positive sequence
`ε k → 0`. -/
theorem tendstoGamma_graphonGL_YM {W : ℝ → ℝ → ℝ}
    (hW_meas : Measurable (Function.uncurry W)) (hW_nn : ∀ x y, 0 ≤ W x y)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k ↦ graphonGLEreal_YM W (ε k)) (graphonTVEreal_YM W) :=
  (tendstoGammaFilter_graphonGL_YM_general (.of_forall hε_pos) hε_lim hW_meas hW_nn).tendstoGamma

/-- Specialization of `tendstoGammaFilter_graphonGL_YM` to any canonical
`TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure`. -/
theorem tendstoGammaFilter_graphonGL_YM_graphon
    (W : TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure) :
    TauCeti.TendstoGammaFilter (𝓝[>] (0 : ℝ)) (graphonGLEreal_YM W) (graphonTVEreal_YM W) :=
  tendstoGammaFilter_graphonGL_YM W.meas' fun x y ↦ (W.mem01' x y).1

/-- Non-triviality check on `W ≡ 1`: on the alternating binary step function `![1, -1]`,
`graphonTVEreal_YM` equals `2`, strictly between `0` and `⊤`. -/
theorem graphonTVEreal_YM_const_one_step_two :
    let u : ℝ → ℝ := stepGraphFunction 2 ![1, -1]
    let ν : YoungMeasureSpace ℝ unitMeasure :=
      ⟨fun x ↦ Measure.dirac (u x),
        isYoungMeasure_dirac (measurable_stepGraphFunction 2 ![1, -1])⟩
    graphonTVEreal_YM (fun _ _ ↦ 1) ν = (2 : EReal) := by
  intro u ν
  have hbin : IsBinaryYoungMeasure ν.toFun :=
    isBinaryYoungMeasure_dirac_stepGraphFunction (by norm_num) fun i ↦ by fin_cases i <;> simp
  rw [graphonTVEreal_YM_eq_graphonTV (fun _ _ ↦ zero_le_one) (integrable_const 1) ν,
    graphonDirichlet_eq_graphonTV_of_isBinary _ hbin]
  change (graphonDirichlet (fun _ _ ↦ 1) (fun x ↦ Measure.dirac (u x)) : EReal) = (2 : EReal)
  rw [graphonDirichlet_dirac]
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂unitProdMeasure, p ∈ unitOpenInterval ×ˢ unitOpenInterval := by
    rw [unitProdMeasure_def]
    exact (Measure.quasiMeasurePreserving_fst.ae ae_mem_unitOpenInterval).and
      (Measure.quasiMeasurePreserving_snd.ae ae_mem_unitOpenInterval)
  have hcongr : (fun p : ℝ × ℝ ↦ (1 : ℝ) * (u p.1 - u p.2) ^ 2) =ᵐ[unitProdMeasure]
      fun p ↦ stepGraphonFn 2 (fun _ _ ↦ 1) p.1 p.2 * (u p.1 - u p.2) ^ 2 := by
    filter_upwards [hae_prod] with p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1
      (iUnion_stepInterval_eq_unitOpenInterval (by norm_num : 0 < 2) ▸ hp.1)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1
      (iUnion_stepInterval_eq_unitOpenInterval (by norm_num : 0 < 2) ▸ hp.2)
    rw [stepGraphonFn_apply_of_mem (fun _ _ ↦ 1) hi hj]
  rw [integral_congr_ae hcongr,
    integral_stepGraphonFn_mul_comp (by norm_num : 0 < 2) (fun _ _ ↦ 1) ![1, -1]
      (fun q ↦ (q.1 - q.2) ^ 2)]
  norm_num [Fin.sum_univ_two]; rfl

end Limit4YoungMeasureSpace

end Papers.arxiv_2408_00422
