module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flora C. Shi, Stephen Bates, Martin J.
   Wainwright, "Sharp Results for Hypothesis Testing with Risk-Sensitive Agents",
   arXiv:2412.16452 (v1), https://arxiv.org/abs/2412.16452. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2412_16452.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import PaperLib.Probability.Coupling.MonotoneCoupling
import PaperLib.Probability.Coupling.StochasticOrder

/-!
# Stochastic Dominance and Composite Testing Quantities

This module develops the composite hypothesis-testing quantities and expectation identities
underlying Section 3.2 and Appendix A of Shi,
Bates, and Wainwright (`arXiv:2412.16452v1`):

1. First-order stochastic-dominance expectation monotonicity (`integral_mono_of_tail_le`) on half-
   lines `[c, ∞)` via `PaperLib.Probability.Coupling.StochasticOrder` and
   `PaperLib.Probability.Coupling.MonotoneCoupling`.
2. Composite approval probabilities (`compositeApprovalProb`), pointwise and composite utility
   differences (`pointwiseUtilityGain`, `compositeUtilityGain`, `compositeApprovalUtilityGain`),
   the zero within-regime covariance condition (`HasUncorrelatedRegimeGain`), denial utility loss
   (`denyUtilityLoss`), and the sharp known-`β` upper-bound formula (`knownBetaBound`).
3. The linear participation decomposition (`expectedOptInUtility_mixturePrior`, Equations `(34a)`,
   `(35)`, `(36a)`, `(36b)`), positive approval probability from opt-in, and the Bayes' rule
   curve `fdrCurve` (`EqnFDRPhi` `(38a)` and `EqnMonotonePhi` `(38b)`).

## Main declarations

* `Papers.arxiv_2412_16452.integral_mono_of_tail_le`: expectation monotonicity under upper-tail
  stochastic dominance.
* `Papers.arxiv_2412_16452.compositeApprovalProb`, `pointwiseUtilityGain`,
  `compositeUtilityGain`, `compositeApprovalUtilityGain`, `HasUncorrelatedRegimeGain`,
  `denyUtilityLoss`, `knownBetaBound`: composite statistical and utility quantities.
* `Papers.arxiv_2412_16452.expectedOptInUtility_mixturePrior`,
  `expectedOptInUtility_mixturePrior_of_uncorrelated`: linear decomposition of expected opt-in
  utility in `q₀`.
* `Papers.arxiv_2412_16452.compProd_jointApprovalSet_ne_zero_of_optsIn`: opt-in with positive
  denial loss implies positive joint approval probability.
* `Papers.arxiv_2412_16452.fdrCurve`, `bayesFDR_mixturePrior_eq_fdrCurve`,
  `monotoneOn_fdrCurve`: Bayes FDR as an increasing rational function `φ(q₀)` of the prior null.

## Source correspondence

* `main.tex:838-891` (`\label{EqnDefnCompositePower}`, utility differences):
  `compositeApprovalProb`, `pointwiseUtilityGain`, `compositeUtilityGain`, `denyUtilityLoss`,
  `knownBetaBound`.
* `main.tex:1906-2022`:
  `expectedOptInUtility_mixturePrior`, `expectedOptInUtility_mixturePrior_of_uncorrelated`,
  `IsStochasticallyMonotoneReward.compositeUtilityGain_le`.
* `main.tex:2121-2193`:
  `fdrCurve`, `bayesFDR_mixturePrior_eq_fdrCurve`, `hasDerivAt_fdrCurve`, `monotoneOn_fdrCurve`.

## Formalization Notes

`compositeApprovalUtilityGain` and `HasUncorrelatedRegimeGain` make explicit the within-regime
factorization step at `main.tex:1970-1980`; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2412_16452

universe u v

/-! ### First-order stochastic dominance expectation monotonicity -/

/-- First-order stochastic dominance expectation inequality on `[c, ∞)`: if `R` takes values in
`[c, ∞)` almost surely under both `μ₀` and `μ₁`, `μ₀(R ≥ r) ≤ μ₁(R ≥ r)` for all `r`, and `g` is
non-decreasing on `[c, ∞)`, then `∫ g(R) dμ₀ ≤ ∫ g(R) dμ₁`. -/
theorem integral_mono_of_tail_le {Ω : Type v} [MeasurableSpace Ω] {μ₀ μ₁ : Measure Ω}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {R : Ω → ℝ} (hR : Measurable R)
    {c : ℝ} (hc₀ : ∀ᵐ ω ∂μ₀, c ≤ R ω) (hc₁ : ∀ᵐ ω ∂μ₁, c ≤ R ω)
    (htail : ∀ r : ℝ, μ₀ {ω | r ≤ R ω} ≤ μ₁ {ω | r ≤ R ω})
    {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Ici c))
    (hint₀ : Integrable (fun ω ↦ g (R ω)) μ₀) (hint₁ : Integrable (fun ω ↦ g (R ω)) μ₁) :
    (∫ ω, g (R ω) ∂μ₀) ≤ ∫ ω, g (R ω) ∂μ₁ := by
  let ν₀ := μ₀.map R
  let ν₁ := μ₁.map R
  have : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have hdom : IsStochasticallyDominated ν₀ ν₁ := by
    rw [isStochasticallyDominated_iff_Ici_le]
    intro r
    simpa [ν₀, ν₁, Measure.map_apply hR measurableSet_Ici, preimage] using htail r
  let g_ext : ℝ → ℝ := fun r ↦ if r < c then g c else g r
  have hg_ext_mono : Monotone g_ext := by
    intro a b hab
    dsimp [g_ext]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact hg_mono (le_rfl : c ∈ Ici c) (not_lt.mp hb) (not_lt.mp hb)
    · linarith
    · exact hg_mono (not_lt.mp ha) (not_lt.mp hb) hab
  have hae₀ : (fun ω ↦ g (R ω)) =ᵐ[μ₀] fun ω ↦ g_ext (R ω) := by
    filter_upwards [hc₀] with ω hω
    simp [g_ext, not_lt.mpr hω]
  have hae₁ : (fun ω ↦ g (R ω)) =ᵐ[μ₁] fun ω ↦ g_ext (R ω) := by
    filter_upwards [hc₁] with ω hω
    simp [g_ext, not_lt.mpr hω]
  have hint_ν₀ : Integrable g_ext ν₀ :=
    (integrable_map_measure hg_ext_mono.measurable.aestronglyMeasurable hR.aemeasurable).mpr
      (hint₀.congr hae₀)
  have hint_ν₁ : Integrable g_ext ν₁ :=
    (integrable_map_measure hg_ext_mono.measurable.aestronglyMeasurable hR.aemeasurable).mpr
      (hint₁.congr hae₁)
  calc
    (∫ ω, g (R ω) ∂μ₀) = ∫ ω, g_ext (R ω) ∂μ₀ := integral_congr_ae hae₀
    _ = ∫ x, g_ext x ∂ν₀ :=
      (integral_map hR.aemeasurable hg_ext_mono.measurable.aestronglyMeasurable).symm
    _ ≤ ∫ y, g_ext y ∂ν₁ :=
      hdom.integral_le_of_monotone hg_ext_mono hg_ext_mono.measurable hint_ν₀ hint_ν₁
    _ = ∫ ω, g_ext (R ω) ∂μ₁ :=
      integral_map hR.aemeasurable hg_ext_mono.measurable.aestronglyMeasurable
    _ = ∫ ω, g (R ω) ∂μ₁ := integral_congr_ae hae₁.symm

/-! ### Composite approval probabilities, utility gains, and known-`β` bound -/

/-- Average approval probability `β̄_j(τ) = ∫ θ, P_θ(X ≤ τ) dQ_j` under conditional prior
`Q_j`. -/
def compositeApprovalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q_j : Measure Θ) (X : Ω → ℝ) (τ : ℝ) : ℝ :=
  ∫ θ, approvalProb P X θ τ ∂Q_j

theorem compositeApprovalProb_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q_j : Measure Θ) (X : Ω → ℝ) (τ : ℝ) :
    compositeApprovalProb P Q_j X τ = ∫ θ, approvalProb P X θ τ ∂Q_j := by rfl

@[simp]
theorem compositeApprovalProb_dirac {Θ : Type u} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    {Ω : Type v} [MeasurableSpace Ω] (P : Kernel Θ Ω) (X : Ω → ℝ) (θ : Θ) (τ : ℝ) :
    compositeApprovalProb P (Measure.dirac θ) X τ = approvalProb P X θ τ := by
  simp [compositeApprovalProb]

theorem compositeApprovalProb_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q_j : Measure Θ) (X : Ω → ℝ) (τ : ℝ) :
    0 ≤ compositeApprovalProb P Q_j X τ := by
  rw [compositeApprovalProb_def]
  exact integral_nonneg fun θ ↦ approvalProb_nonneg P X θ τ

theorem compositeApprovalProb_le_one {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] (Q_j : Measure Θ)
    [IsProbabilityMeasure Q_j] {X : Ω → ℝ} (hX : Measurable X) (τ : ℝ) :
    compositeApprovalProb P Q_j X τ ≤ 1 := by
  rw [compositeApprovalProb_def]
  calc
    (∫ θ, approvalProb P X θ τ ∂Q_j) ≤ ∫ _, (1 : ℝ) ∂Q_j :=
      integral_mono (integrable_approvalProb P Q_j hX τ) (integrable_const 1)
        fun θ ↦ approvalProb_le_one P X θ τ
    _ = 1 := by simp [probReal_univ]

/-- Joint approval probability under `Q_j ⊗ₘ P` equals `compositeApprovalProb P Q_j X τ`. -/
theorem compProd_real_jointApprovalSet {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] (Q_j : Measure Θ)
    [IsFiniteMeasure Q_j] {X : Ω → ℝ} (hX : Measurable X) (τ : ℝ) :
    (Q_j ⊗ₘ P).real (jointApprovalSet Θ X τ) = compositeApprovalProb P Q_j X τ := by
  have hm : MeasurableSet (approvalSet X τ) := measurableSet_approvalSet hX τ
  rw [Measure.real, jointApprovalSet_def, Measure.compProd_apply_prod MeasurableSet.univ hm,
    Measure.restrict_univ, compositeApprovalProb_def]
  have hlt : ∀ᵐ θ ∂Q_j, P θ (approvalSet X τ) < ⊤ :=
    Filter.Eventually.of_forall fun θ ↦ measure_lt_top (P θ) _
  rw [← integral_toReal (Kernel.measurable_coe P hm).aemeasurable hlt]
  congr 1 with θ
  rw [approvalProb_def, Measure.real]

/-- Under super-uniformity on `Θ₀`, any probability measure `Q₀` supported on `Θ₀` satisfies
`β̄₀(τ) ≤ τ` for all `τ ∈ [0, 1]`. -/
theorem IsSuperUniformNull.compositeApprovalProb_le {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {X : Ω → ℝ} (hSU : IsSuperUniformNull H P X) (hX : Measurable X) (Q₀ : Measure Θ)
    [IsProbabilityMeasure Q₀] (hQ₀ : Q₀ H.nullSet = 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    compositeApprovalProb P Q₀ X τ ≤ τ := by
  have hae : ∀ᵐ θ ∂Q₀, θ ∈ H.nullSet := by
    rw [ae_iff]
    change Q₀ H.nullSetᶜ = 0
    exact (prob_compl_eq_zero_iff H.measurableSet_nullSet).mpr hQ₀
  rw [compositeApprovalProb_def]
  calc
    (∫ θ, approvalProb P X θ τ ∂Q₀) ≤ ∫ _, τ ∂Q₀ := by
      refine integral_mono_ae (integrable_approvalProb P Q₀ hX τ) (integrable_const τ) ?_
      filter_upwards [hae] with θ hθ
      exact isSuperUniformNull_iff.mp hSU θ hθ τ hτ
    _ = τ := by simp [probReal_univ]

/-- Pointwise utility difference `Δ_θ = E_{P_θ}[U(W₀ + R - C)] - U(W₀ - C)` between approval and
denial at parameter `θ`. -/
def pointwiseUtilityGain {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (R : Ω → ℝ) (θ : Θ) : ℝ :=
  (∫ ω, U (W₀ + R ω - C) ∂(P θ)) - U (W₀ - C)

theorem pointwiseUtilityGain_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (R : Ω → ℝ) (θ : Θ) :
    pointwiseUtilityGain P U W₀ C R θ =
      (∫ ω, U (W₀ + R ω - C) ∂(P θ)) - U (W₀ - C) := by rfl

/-- When rewards are non-negative a.s. and `U` is non-decreasing on `[W₀ - C, ∞)`, `Δ_θ ≥ 0`. -/
theorem pointwiseUtilityGain_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] {U : ℝ → ℝ} {W₀ C : ℝ}
    (hU : MonotoneOn U (Ici (W₀ - C))) {R : Ω → ℝ} (θ : Θ) (hR_nn : ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ)) :
    0 ≤ pointwiseUtilityGain P U W₀ C R θ := by
  rw [pointwiseUtilityGain_def, sub_nonneg]
  calc
    U (W₀ - C) = ∫ _, U (W₀ - C) ∂(P θ) := by simp [probReal_univ]
    _ ≤ ∫ ω, U (W₀ + R ω - C) ∂(P θ) := by
      refine integral_mono_ae (integrable_const (U (W₀ - C))) hint ?_
      filter_upwards [hR_nn] with ω hω
      exact hU (le_rfl : W₀ - C ∈ Ici (W₀ - C)) (by simp; linarith) (by linarith)

/-- Composite utility difference `Δ_j = ∫ θ, Δ_θ dQ_j` over a conditional prior `Q_j`. -/
def compositeUtilityGain {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q_j : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ) (R : Ω → ℝ) : ℝ :=
  ∫ θ, pointwiseUtilityGain P U W₀ C R θ ∂Q_j

theorem compositeUtilityGain_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q_j : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ)
    (R : Ω → ℝ) :
    compositeUtilityGain P Q_j U W₀ C R =
      ∫ θ, pointwiseUtilityGain P U W₀ C R θ ∂Q_j := by rfl

@[simp]
theorem compositeUtilityGain_dirac {Θ : Type u} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    {Ω : Type v} [MeasurableSpace Ω] (P : Kernel Θ Ω) (U : ℝ → ℝ) (W₀ C : ℝ) (R : Ω → ℝ)
    (θ : Θ) :
    compositeUtilityGain P (Measure.dirac θ) U W₀ C R =
      pointwiseUtilityGain P U W₀ C R θ := by
  simp [compositeUtilityGain]

/-- Equivalence between `compositeUtilityGain` and the joint conditional expectation
`E_{Q_j ⊗ₘ P}[U(W₀ + R - C)] - U(W₀ - C)`. -/
theorem compositeUtilityGain_eq_compProd {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] (Q_j : Measure Θ)
    [IsProbabilityMeasure Q_j] (U : ℝ → ℝ) (W₀ C : ℝ) (R : Ω → ℝ)
    (hint : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q_j ⊗ₘ P)) :
    compositeUtilityGain P Q_j U W₀ C R =
      (∫ z, U (W₀ + R z.2 - C) ∂(Q_j ⊗ₘ P)) - U (W₀ - C) := by
  rw [compositeUtilityGain_def, Measure.integral_compProd hint]
  have hint_norm : Integrable (fun θ ↦ ∫ ω, ‖U (W₀ + R ω - C)‖ ∂(P θ)) Q_j :=
    (Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint |>.2
  have haesm_θ : AEStronglyMeasurable (fun θ ↦ ∫ ω, U (W₀ + R ω - C) ∂(P θ)) Q_j := by
    simpa [Measure.compProd] using hint.aestronglyMeasurable.integral_kernel_compProd
  have hint_θ : Integrable (fun θ ↦ ∫ ω, U (W₀ + R ω - C) ∂(P θ)) Q_j :=
    hint_norm.mono' haesm_θ
      (Filter.Eventually.of_forall fun θ ↦ norm_integral_le_integral_norm _)
  simp_rw [pointwiseUtilityGain_def]
  rw [integral_sub hint_θ (integrable_const (U (W₀ - C))), integral_const, probReal_univ, one_smul]

/-- Composite expected approval-weighted utility gain `γ̄_j(τ) = ∫ θ, β_θ(τ) · Δ_θ dQ_j`. -/
def compositeApprovalUtilityGain {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q_j : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ)
    (X R : Ω → ℝ) (τ : ℝ) : ℝ :=
  ∫ θ, approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ ∂Q_j

theorem compositeApprovalUtilityGain_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q_j : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ)
    (X R : Ω → ℝ) (τ : ℝ) :
    compositeApprovalUtilityGain P Q_j U W₀ C X R τ =
      ∫ θ, approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ ∂Q_j := by rfl

@[simp]
theorem compositeApprovalUtilityGain_dirac {Θ : Type u} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {Ω : Type v} [MeasurableSpace Ω] (P : Kernel Θ Ω) (U : ℝ → ℝ)
    (W₀ C : ℝ) (X R : Ω → ℝ) (θ : Θ) (τ : ℝ) :
    compositeApprovalUtilityGain P (Measure.dirac θ) U W₀ C X R τ =
      approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ := by
  simp [compositeApprovalUtilityGain]

/-- Zero within-regime covariance condition `∫ θ, β_θ(τ) Δ_θ dQ_j = β̄_j(τ) Δ_j` under which the
conditional expectation over `θ ∈ Θ_j` factors as `β̄_j(τ) Δ_j + U(W₀ - C)`. -/
def HasUncorrelatedRegimeGain {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q_j : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (τ : ℝ) : Prop :=
  compositeApprovalUtilityGain P Q_j U W₀ C X R τ =
    compositeApprovalProb P Q_j X τ * compositeUtilityGain P Q_j U W₀ C R

@[simp]
theorem hasUncorrelatedRegimeGain_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {P : Kernel Θ Ω} {Q_j : Measure Θ} {U : ℝ → ℝ} {W₀ C : ℝ}
    {X R : Ω → ℝ} {τ : ℝ} :
    HasUncorrelatedRegimeGain P Q_j U W₀ C X R τ ↔
      compositeApprovalUtilityGain P Q_j U W₀ C X R τ =
        compositeApprovalProb P Q_j X τ * compositeUtilityGain P Q_j U W₀ C R := by rfl

/-- Any Dirac conditional prior satisfies `HasUncorrelatedRegimeGain` automatically. -/
theorem hasUncorrelatedRegimeGain_dirac {Θ : Type u} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {Ω : Type v} [MeasurableSpace Ω] (P : Kernel Θ Ω) (U : ℝ → ℝ)
    (W₀ C : ℝ) (X R : Ω → ℝ) (θ : Θ) (τ : ℝ) :
    HasUncorrelatedRegimeGain P (Measure.dirac θ) U W₀ C X R τ := by
  simp [HasUncorrelatedRegimeGain]

/-- If `pointwiseUtilityGain` equals a constant `Δ` almost everywhere under a probability measure
`Q_j`, then `HasUncorrelatedRegimeGain` holds and `compositeUtilityGain` equals `Δ`. -/
theorem hasUncorrelatedRegimeGain_of_ae_const_gain {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q_j : Measure Θ) [IsProbabilityMeasure Q_j]
    (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (τ : ℝ) {Δ : ℝ}
    (hconst : ∀ᵐ θ ∂Q_j, pointwiseUtilityGain P U W₀ C R θ = Δ) :
    HasUncorrelatedRegimeGain P Q_j U W₀ C X R τ ∧
      compositeUtilityGain P Q_j U W₀ C R = Δ := by
  have hgain : compositeUtilityGain P Q_j U W₀ C R = Δ := by
    rw [compositeUtilityGain_def, integral_congr_ae hconst, integral_const, probReal_univ,
      one_smul]
  refine ⟨?_, hgain⟩
  rw [hasUncorrelatedRegimeGain_iff, hgain, compositeApprovalUtilityGain_def,
    compositeApprovalProb_def]
  have hae : (fun θ ↦ approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ) =ᵐ[Q_j]
      fun θ ↦ approvalProb P X θ τ * Δ := by
    filter_upwards [hconst] with θ hθ
    rw [hθ]
  rw [integral_congr_ae hae, integral_mul_const]

/-- Utility loss `Δ^deny = U(W₀) - U(W₀ - C)` incurred by an opt-in agent when denied. -/
def denyUtilityLoss (U : ℝ → ℝ) (W₀ C : ℝ) : ℝ :=
  U W₀ - U (W₀ - C)

theorem denyUtilityLoss_def (U : ℝ → ℝ) (W₀ C : ℝ) :
    denyUtilityLoss U W₀ C = U W₀ - U (W₀ - C) := by rfl

theorem denyUtilityLoss_nonneg {U : ℝ → ℝ} {W₀ C : ℝ} (hC : 0 ≤ C)
    (hU : MonotoneOn U (Ici (W₀ - C))) :
    0 ≤ denyUtilityLoss U W₀ C := by
  rw [denyUtilityLoss_def, sub_nonneg]
  exact hU (le_rfl : W₀ - C ∈ Ici (W₀ - C)) (by simp [hC]) (by linarith)

/-- Sharp known-`β` Bayes FDR upper-bound function
`β₀ · (β₁ Δ₁ - Δ^deny) / ((β₁ - β₀) Δ^deny + β₀ β₁ (Δ₁ - Δ₀))`. -/
def knownBetaBound (β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ) : ℝ :=
  β₀ * ((β₁ * Δ₁ - Δdeny) / ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)))

theorem knownBetaBound_def (β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ) :
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny =
      β₀ * ((β₁ * Δ₁ - Δdeny) / ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀))) := by rfl

/-- Pointwise stochastic monotonicity implies `Δ_{θ₀} ≤ Δ_{θ₁}` for all `θ₀ ∈ Θ₀` and
`θ₁ ∈ Θ₁`. -/
theorem IsStochasticallyMonotoneReward.pointwiseUtilityGain_le {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω}
    [IsMarkovKernel P] {R : Ω → ℝ} (hStoch : IsStochasticallyMonotoneReward H P R)
    (hR : Measurable R) {U : ℝ → ℝ} {W₀ C : ℝ} (hU_mono : MonotoneOn U (Ici (W₀ - C)))
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    {θ₀ θ₁ : Θ} (hθ₀ : θ₀ ∈ H.nullSet) (hθ₁ : θ₁ ∈ H.altSet) :
    pointwiseUtilityGain P U W₀ C R θ₀ ≤ pointwiseUtilityGain P U W₀ C R θ₁ := by
  rw [pointwiseUtilityGain_def, pointwiseUtilityGain_def]
  refine sub_le_sub_right ?_ _
  have hg_mono : MonotoneOn (fun r : ℝ ↦ U (W₀ + r - C)) (Ici 0) := by
    intro r₁ hr₁ r₂ hr₂ hr
    exact hU_mono (by simp only [mem_Ici] at hr₁ ⊢; linarith)
      (by simp only [mem_Ici] at hr₂ ⊢; linarith) (by linarith)
  exact integral_mono_of_tail_le hR (hR_nn θ₀) (hR_nn θ₁)
    (isStochasticallyMonotoneReward_iff.mp hStoch θ₀ hθ₀ θ₁ hθ₁) hg_mono (hint θ₀) (hint θ₁)

/-- Stochastic monotonicity implies `Δ₀ ≤ Δ₁` for any probability measures `Q₀` supported on `Θ₀`
and `Q₁` supported on `Θ₁`. -/
theorem IsStochasticallyMonotoneReward.compositeUtilityGain_le {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω}
    [IsMarkovKernel P] {R : Ω → ℝ} (hStoch : IsStochasticallyMonotoneReward H P R)
    (hR : Measurable R) {U : ℝ → ℝ} {W₀ C : ℝ} (hU_mono : MonotoneOn U (Ici (W₀ - C)))
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    (hint_Q₀ : Integrable (fun θ ↦ pointwiseUtilityGain P U W₀ C R θ) Q₀)
    (hint_Q₁ : Integrable (fun θ ↦ pointwiseUtilityGain P U W₀ C R θ) Q₁) :
    compositeUtilityGain P Q₀ U W₀ C R ≤ compositeUtilityGain P Q₁ U W₀ C R := by
  have hae₀ : ∀ᵐ θ₀ ∂Q₀, θ₀ ∈ H.nullSet := by
    rw [ae_iff]
    change Q₀ H.nullSetᶜ = 0
    exact (prob_compl_eq_zero_iff H.measurableSet_nullSet).mpr hQ₀
  have hae₁ : ∀ᵐ θ₁ ∂Q₁, θ₁ ∈ H.altSet := by
    rw [ae_iff]
    change Q₁ H.altSetᶜ = 0
    exact (prob_compl_eq_zero_iff H.measurableSet_altSet).mpr hQ₁
  have hle_Q₁ : ∀ θ₀ ∈ H.nullSet,
      pointwiseUtilityGain P U W₀ C R θ₀ ≤ compositeUtilityGain P Q₁ U W₀ C R := by
    intro θ₀ hθ₀
    rw [compositeUtilityGain_def]
    calc
      pointwiseUtilityGain P U W₀ C R θ₀ = ∫ _, pointwiseUtilityGain P U W₀ C R θ₀ ∂Q₁ := by
        simp [probReal_univ]
      _ ≤ ∫ θ', pointwiseUtilityGain P U W₀ C R θ' ∂Q₁ := by
        refine integral_mono_ae (integrable_const _) hint_Q₁ ?_
        filter_upwards [hae₁] with θ' hθ'
        exact hStoch.pointwiseUtilityGain_le hR hU_mono hR_nn hint hθ₀ hθ'
  rw [compositeUtilityGain_def]
  calc
    (∫ θ₀, pointwiseUtilityGain P U W₀ C R θ₀ ∂Q₀) ≤
        ∫ _, compositeUtilityGain P Q₁ U W₀ C R ∂Q₀ := by
      refine integral_mono_ae hint_Q₀ (integrable_const _) ?_
      filter_upwards [hae₀] with θ₀ hθ₀
      exact hle_Q₁ θ₀ hθ₀
    _ = compositeUtilityGain P Q₁ U W₀ C R := by simp [probReal_univ]

/-! ### Conditional-independence linear expectation identity and Bayes' rule curve -/

/-- Monotone extension of `U` below `W₀ - C` by the constant `U(W₀ - C)`. -/
private def monotoneFloorExt (U : ℝ → ℝ) (c : ℝ) (w : ℝ) : ℝ :=
  if w < c then U c else U w

private theorem monotone_monotoneFloorExt {U : ℝ → ℝ} {c : ℝ} (hU : MonotoneOn U (Ici c)) :
    Monotone (monotoneFloorExt U c) := by
  intro a b hab
  dsimp [monotoneFloorExt]
  split_ifs with ha hb hb
  · exact le_rfl
  · exact hU (le_rfl : c ∈ Ici c) (not_lt.mp hb) (not_lt.mp hb)
  · linarith
  · exact hU (not_lt.mp ha) (not_lt.mp hb) hab

/-- Pointwise expectation of `U(postTrialWealth)` under `P θ` given `X ⟂ R | θ`:
`E_{P_θ}[U(W₀ + R I(X ≤ τ) - C)] = U(W₀ - C) + β_θ(τ) · Δ_θ`, together with integrability of
`U(postTrialWealth)` under `P θ`. -/
theorem integral_util_postTrialWealth {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {P : Kernel Θ Ω} [IsMarkovKernel P] {X R : Ω → ℝ}
    (hX : Measurable X) (hR : Measurable R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C))) (τ : ℝ) (θ : Θ)
    (hR_nn : ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ)) :
    Integrable (fun ω ↦ U (postTrialWealth W₀ C X R τ ω)) (P θ) ∧
      (∫ ω, U (postTrialWealth W₀ C X R τ ω) ∂(P θ)) =
        U (W₀ - C) + approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ := by
  let Uext := monotoneFloorExt U (W₀ - C)
  have hUext_meas : Measurable Uext := (monotone_monotoneFloorExt hU).measurable
  let Z : Ω → ℝ := (approvalSet X τ).indicator 1
  let G : Ω → ℝ := fun ω ↦ Uext (W₀ + R ω - C) - U (W₀ - C)
  have hZ_meas : Measurable Z := measurable_one.indicator (measurableSet_approvalSet hX τ)
  have hG_meas : Measurable G :=
    (hUext_meas.comp ((measurable_const.add hR).sub measurable_const)).sub measurable_const
  have hG_ae : G =ᵐ[P θ] fun ω ↦ U (W₀ + R ω - C) - U (W₀ - C) := by
    filter_upwards [hR_nn] with ω hω
    have hge : ¬ (W₀ + R ω - C < W₀ - C) := by linarith
    dsimp [G, Uext, monotoneFloorExt]
    rw [ite_eq_right hge]
  have hG_int : Integrable G (P θ) :=
    (hint.sub (integrable_const (U (W₀ - C)))).congr hG_ae.symm
  have hZ_int : Integrable Z (P θ) := by
    refine (integrable_const (1 : ℝ)).mono' hZ_meas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      by_cases h : ω ∈ approvalSet X τ <;> simp [Z, h]
  have hind_ZG : IndepFun Z G (P θ) := by
    have hG_comp : G = (fun r ↦ Uext (W₀ + r - C) - U (W₀ - C)) ∘ R := rfl
    rw [hG_comp]
    exact (hIndep.indepFun_approvalIndicator τ θ).comp measurable_id
      ((hUext_meas.comp ((measurable_const.add measurable_id).sub measurable_const)).sub
        measurable_const)
  have hZG_int : Integrable (fun ω ↦ Z ω * G ω) (P θ) :=
    hind_ZG.integrable_mul hZ_int hG_int
  have hpost_ae : (fun ω ↦ U (postTrialWealth W₀ C X R τ ω)) =ᵐ[P θ]
      fun ω ↦ U (W₀ - C) + Z ω * G ω := by
    filter_upwards [hR_nn] with ω hω
    rw [util_postTrialWealth_eq U W₀ C X R τ ω]
    have hge : ¬ (W₀ + R ω - C < W₀ - C) := by linarith
    dsimp [Z, G, Uext, monotoneFloorExt]
    rw [ite_eq_right hge]
  have hpost_int : Integrable (fun ω ↦ U (postTrialWealth W₀ C X R τ ω)) (P θ) :=
    ((integrable_const (U (W₀ - C))).add hZG_int).congr hpost_ae.symm
  refine ⟨hpost_int, ?_⟩
  rw [integral_congr_ae hpost_ae, integral_add (integrable_const (U (W₀ - C))) hZG_int,
    integral_const, probReal_univ, one_smul,
    hind_ZG.integral_fun_mul_eq_mul_integral hZ_meas.aestronglyMeasurable
      hG_meas.aestronglyMeasurable]
  have hZ_eq : (∫ ω, Z ω ∂(P θ)) = approvalProb P X θ τ := by
    simp only [Z]
    rw [integral_indicator_one (measurableSet_approvalSet hX τ), approvalProb_def]
  have hG_eq : (∫ ω, G ω ∂(P θ)) = pointwiseUtilityGain P U W₀ C R θ := by
    rw [integral_congr_ae hG_ae, integral_sub hint (integrable_const (U (W₀ - C))),
      integral_const, probReal_univ, one_smul, pointwiseUtilityGain_def]
  rw [hZ_eq, hG_eq]

/-- Given measurable `X` and `R`, conditional independence `HasCondIndepEvidenceReward P X R`,
`MonotoneOn U (Ici (W₀ - C))`, `0 ≤ R` a.e. under each `P θ`, and `Q_j ⊗ₘ P`-integrability of
`U (W₀ + R - C)`, proves integrability of post-trial utility and pointwise gains together with
`expectedOptInUtility P Q_j U W₀ C X R τ = U (W₀ - C) + compositeApprovalUtilityGain ...`. -/
theorem expectedOptInUtility_cond {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {P : Kernel Θ Ω} [IsMarkovKernel P] (Q_j : Measure Θ)
    [IsProbabilityMeasure Q_j] {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hIndep : HasCondIndepEvidenceReward P X R) {U : ℝ → ℝ} {W₀ C : ℝ}
    (hU : MonotoneOn U (Ici (W₀ - C))) (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q_j ⊗ₘ P)) :
    Integrable (fun z : Θ × Ω ↦ U (postTrialWealth W₀ C X R τ z.2)) (Q_j ⊗ₘ P) ∧
      Integrable (fun θ ↦ pointwiseUtilityGain P U W₀ C R θ) Q_j ∧
      Integrable (fun θ ↦ approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ) Q_j ∧
      expectedOptInUtility P Q_j U W₀ C X R τ =
        U (W₀ - C) + compositeApprovalUtilityGain P Q_j U W₀ C X R τ := by
  let Uext := monotoneFloorExt U (W₀ - C)
  have hUext_meas : Measurable Uext := (monotone_monotoneFloorExt hU).measurable
  have hpost_meas : Measurable (fun z : Θ × Ω ↦ Uext (postTrialWealth W₀ C X R τ z.2)) := by
    have hptw : Measurable (fun z : Θ × Ω ↦ postTrialWealth W₀ C X R τ z.2) := by
      simp_rw [postTrialWealth_def]
      have hind_m : Measurable (fun z : Θ × Ω ↦ (approvalSet X τ).indicator (1 : Ω → ℝ) z.2) :=
        (measurable_one.indicator (measurableSet_approvalSet hX τ)).comp measurable_snd
      exact Measurable.sub
        (measurable_const.add ((hR.comp measurable_snd).mul hind_m)) measurable_const
    exact hUext_meas.comp hptw
  have hR_nn_prod : ∀ᵐ z ∂(Q_j ⊗ₘ P), 0 ≤ R z.2 := by
    have hm : MeasurableSet {z : Θ × Ω | 0 ≤ R z.2} :=
      measurableSet_le measurable_const (hR.comp measurable_snd)
    exact Measure.ae_compProd_of_ae_ae hm (Filter.Eventually.of_forall hR_nn)
  have hpost_ae_ext : (fun z : Θ × Ω ↦ U (postTrialWealth W₀ C X R τ z.2)) =ᵐ[Q_j ⊗ₘ P]
      fun z ↦ Uext (postTrialWealth W₀ C X R τ z.2) := by
    filter_upwards [hR_nn_prod] with z hz
    by_cases hx : X z.2 ≤ τ
    · rw [postTrialWealth_of_le W₀ C X R hx]
      have hge : ¬ (W₀ + R z.2 - C < W₀ - C) := by linarith
      dsimp [Uext, monotoneFloorExt]
      rw [ite_eq_right hge]
    · rw [postTrialWealth_of_gt W₀ C X R (not_le.mp hx)]
      dsimp [Uext, monotoneFloorExt]
      rw [ite_eq_right (not_lt.mpr le_rfl)]
  have hpost_aesm : AEStronglyMeasurable
      (fun z : Θ × Ω ↦ U (postTrialWealth W₀ C X R τ z.2)) (Q_j ⊗ₘ P) :=
    hpost_meas.aestronglyMeasurable.congr hpost_ae_ext.symm
  have hdom : Integrable (fun z : Θ × Ω ↦ |U (W₀ - C)| + |U (W₀ + R z.2 - C)|) (Q_j ⊗ₘ P) :=
    (integrable_const |U (W₀ - C)|).add hint.norm
  have hpost_int : Integrable (fun z : Θ × Ω ↦ U (postTrialWealth W₀ C X R τ z.2)) (Q_j ⊗ₘ P) := by
    refine hdom.mono' hpost_aesm (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hx : X z.2 ≤ τ
    · rw [postTrialWealth_of_le W₀ C X R hx, Real.norm_eq_abs]
      linarith [abs_nonneg (U (W₀ - C))]
    · rw [postTrialWealth_of_gt W₀ C X R (not_le.mp hx), Real.norm_eq_abs]
      linarith [abs_nonneg (U (W₀ + R z.2 - C))]
  obtain ⟨hint_ae_θ, hint_norm_θ⟩ :=
    (Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint
  have hint_gain : Integrable (fun θ ↦ pointwiseUtilityGain P U W₀ C R θ) Q_j := by
    have haesm_θ : AEStronglyMeasurable (fun θ ↦ ∫ ω, U (W₀ + R ω - C) ∂(P θ)) Q_j := by
      simpa [Measure.compProd] using hint.aestronglyMeasurable.integral_kernel_compProd
    have hint_θ : Integrable (fun θ ↦ ∫ ω, U (W₀ + R ω - C) ∂(P θ)) Q_j :=
      hint_norm_θ.mono' haesm_θ
        (Filter.Eventually.of_forall fun θ ↦ norm_integral_le_integral_norm _)
    exact hint_θ.sub (integrable_const (U (W₀ - C)))
  have hint_prod_gain :
      Integrable (fun θ ↦ approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ) Q_j := by
    refine hint_gain.norm.mono'
      ((measurable_approvalProb P hX τ).aestronglyMeasurable.mul hint_gain.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun θ ↦ by
      rw [norm_mul, Real.norm_of_nonneg (approvalProb_nonneg P X θ τ)]
      exact mul_le_of_le_one_left (norm_nonneg _) (approvalProb_le_one P X θ τ)
  refine ⟨hpost_int, hint_gain, hint_prod_gain, ?_⟩
  rw [expectedOptInUtility_def, Measure.integral_compProd hpost_int]
  have hae_slice : (fun θ ↦ ∫ ω, U (postTrialWealth W₀ C X R τ ω) ∂(P θ)) =ᵐ[Q_j]
      fun θ ↦ U (W₀ - C) + approvalProb P X θ τ * pointwiseUtilityGain P U W₀ C R θ := by
    filter_upwards [hint_ae_θ] with θ hθ_int
    exact (integral_util_postTrialWealth hX hR hIndep hU τ θ (hR_nn θ) hθ_int).2
  rw [integral_congr_ae hae_slice, integral_add (integrable_const (U (W₀ - C))) hint_prod_gain,
    integral_const, probReal_univ, one_smul, compositeApprovalUtilityGain_def]

/-- Linear function `ℓ(q₀) = q₀ (γ₀ - γ₁) + (u_lose + γ₁)` representing expected opt-in utility as a
function of the prior null probability `q₀`. -/
def optInLinearFun (uLose γ₀ γ₁ q₀ : ℝ) : ℝ :=
  q₀ * (γ₀ - γ₁) + (uLose + γ₁)

theorem optInLinearFun_def (uLose γ₀ γ₁ q₀ : ℝ) :
    optInLinearFun uLose γ₀ γ₁ q₀ = q₀ * (γ₀ - γ₁) + (uLose + γ₁) := by rfl

@[simp]
theorem optInLinearFun_zero (uLose γ₀ γ₁ : ℝ) :
    optInLinearFun uLose γ₀ γ₁ 0 = uLose + γ₁ := by
  simp [optInLinearFun]

@[simp]
theorem optInLinearFun_one (uLose γ₀ γ₁ : ℝ) :
    optInLinearFun uLose γ₀ γ₁ 1 = uLose + γ₀ := by
  simp [optInLinearFun]
  ring

/-- Linear decomposition of expected opt-in utility under a mixture prior
`mixturePrior q₀ Q₀ Q₁` for `q₀ ∈ [0, 1]`, measurable `X` and `R`, conditional independence
`HasCondIndepEvidenceReward P X R`, `MonotoneOn U (Ici (W₀ - C))`, `0 ≤ R` a.e., and
integrability under `Q₀ ⊗ₘ P` and `Q₁ ⊗ₘ P`: equals `optInLinearFun (U (W₀ - C)) γ₀ γ₁ q₀`
where `γ_j = compositeApprovalUtilityGain P Q_j U W₀ C X R τ`. -/
theorem expectedOptInUtility_mixturePrior {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {P : Kernel Θ Ω} [IsMarkovKernel P] {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1)
    (Q₀ Q₁ : Measure Θ) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hIndep : HasCondIndepEvidenceReward P X R) {U : ℝ → ℝ} {W₀ C : ℝ}
    (hU : MonotoneOn U (Ici (W₀ - C))) (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P)) :
    expectedOptInUtility P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ =
      optInLinearFun (U (W₀ - C))
        (compositeApprovalUtilityGain P Q₀ U W₀ C X R τ)
        (compositeApprovalUtilityGain P Q₁ U W₀ C X R τ) q₀ := by
  obtain ⟨hpost₀, _, _, heq₀⟩ := expectedOptInUtility_cond Q₀ hX hR hIndep hU τ hR_nn hint₀
  obtain ⟨hpost₁, _, _, heq₁⟩ := expectedOptInUtility_cond Q₁ hX hR hIndep hU τ hR_nn hint₁
  rw [expectedOptInUtility_def, compProd_mixturePrior,
    integral_add_measure (hpost₀.smul_measure ENNReal.ofReal_ne_top)
      (hpost₁.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hq₀.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hq₀.2),
    smul_eq_mul, smul_eq_mul, ← expectedOptInUtility_def, ← expectedOptInUtility_def,
    heq₀, heq₁, optInLinearFun_def]
  ring

/-- Given `q₀ ∈ [0, 1]`, probability measures `Q₀` and `Q₁`, measurable `X` and `R`,
`HasCondIndepEvidenceReward P X R`, `MonotoneOn U (Ici (W₀ - C))`, `0 ≤ R` a.e. under each `P θ`,
`Q_j ⊗ₘ P`-integrability of `U (W₀ + R - C)`, and `HasUncorrelatedRegimeGain` on both `Q₀` and
`Q₁`, `expectedOptInUtility` equals
`optInLinearFun (U (W₀ - C)) (β̄₀(τ) * Δ₀) (β̄₁(τ) * Δ₁) q₀`. -/
theorem expectedOptInUtility_mixturePrior_of_uncorrelated {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {P : Kernel Θ Ω} [IsMarkovKernel P] {q₀ : ℝ}
    (hq₀ : q₀ ∈ Icc 0 1) (Q₀ Q₁ : Measure Θ) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hIndep : HasCondIndepEvidenceReward P X R) {U : ℝ → ℝ} {W₀ C : ℝ}
    (hU : MonotoneOn U (Ici (W₀ - C))) (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    (hcov₀ : HasUncorrelatedRegimeGain P Q₀ U W₀ C X R τ)
    (hcov₁ : HasUncorrelatedRegimeGain P Q₁ U W₀ C X R τ) :
    expectedOptInUtility P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ =
      optInLinearFun (U (W₀ - C))
        (compositeApprovalProb P Q₀ X τ * compositeUtilityGain P Q₀ U W₀ C R)
        (compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R) q₀ := by
  rw [expectedOptInUtility_mixturePrior hq₀ Q₀ Q₁ hX hR hIndep hU τ hR_nn hint₀ hint₁,
    hasUncorrelatedRegimeGain_iff.mp hcov₀, hasUncorrelatedRegimeGain_iff.mp hcov₁]

/-- Rational Bayes FDR function `q₀ ↦ q₀ * β₀ / (q₀ * (β₀ - β₁) + β₁)`. -/
def fdrCurve (β₀ β₁ q₀ : ℝ) : ℝ :=
  q₀ * β₀ / (q₀ * (β₀ - β₁) + β₁)

theorem fdrCurve_def (β₀ β₁ q₀ : ℝ) :
    fdrCurve β₀ β₁ q₀ = q₀ * β₀ / (q₀ * (β₀ - β₁) + β₁) := by rfl

theorem fdrCurve_eq_convex_denom (β₀ β₁ q₀ : ℝ) :
    fdrCurve β₀ β₁ q₀ = q₀ * β₀ / (q₀ * β₀ + (1 - q₀) * β₁) := by
  rw [fdrCurve_def]
  congr 1
  ring

@[simp]
theorem fdrCurve_zero_right (β₀ β₁ : ℝ) : fdrCurve β₀ β₁ 0 = 0 := by
  simp [fdrCurve]

@[simp]
theorem fdrCurve_zero_left (β₁ q₀ : ℝ) : fdrCurve 0 β₁ q₀ = 0 := by
  simp [fdrCurve]

/-- Positive denominator `q₀ (β₀ - β₁) + β₁ > 0` for `q₀ ∈ [0, 1]` whenever `0 ≤ β₀`, `0 < β₁`,
and `q₀ < 1 ∨ 0 < β₀`. -/
theorem fdrCurve_denom_pos {β₀ β₁ q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 < β₁)
    (hpos : q₀ < 1 ∨ 0 < β₀) :
    0 < q₀ * (β₀ - β₁) + β₁ := by
  have heq : q₀ * (β₀ - β₁) + β₁ = q₀ * β₀ + (1 - q₀) * β₁ := by ring
  rw [heq]
  rcases hpos with hlt1 | hβ₀_pos
  · have h1 : 0 < (1 - q₀) * β₁ := mul_pos (sub_pos.mpr hlt1) hβ₁
    have h2 : 0 ≤ q₀ * β₀ := mul_nonneg hq₀.1 hβ₀
    linarith
  · rcases eq_or_lt_of_le hq₀.1 with rfl | hq_pos
    · simp [hβ₁]
    · have h1 : 0 < q₀ * β₀ := mul_pos hq_pos hβ₀_pos
      have h2 : 0 ≤ (1 - q₀) * β₁ := mul_nonneg (sub_nonneg.mpr hq₀.2) (le_of_lt hβ₁)
      linarith

/-- Under a mixture prior `mixturePrior q₀ Q₀ Q₁` with `q₀ ∈ [0, 1]`, `Q₀(Θ₀) = 1`, `Q₁(Θ₁) = 1`,
and measurable `X`, `bayesFDR` equals `fdrCurve (compositeApprovalProb P Q₀ X τ)
(compositeApprovalProb P Q₁ X τ) q₀`. -/
theorem bayesFDR_mixturePrior_eq_fdrCurve {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) [IsMarkovKernel P]
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (Q₀ Q₁ : Measure Θ) [IsProbabilityMeasure Q₀]
    [IsProbabilityMeasure Q₁] (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    {X : Ω → ℝ} (hX : Measurable X) (τ : ℝ) :
    bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X τ =
      fdrCurve (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ) q₀ := by
  have : IsProbabilityMeasure (mixturePrior q₀ Q₀ Q₁) :=
    isProbabilityMeasure_mixturePrior hq₀ Q₀ Q₁
  rw [bayesFDR_eq_div H P (mixturePrior q₀ Q₀ Q₁) hX τ, fdrCurve_eq_convex_denom]
  have hmA : MeasurableSet (approvalSet X τ) := measurableSet_approvalSet hX τ
  have hQ₀_compl : Q₀ H.nullSetᶜ = 0 := (prob_compl_eq_zero_iff H.measurableSet_nullSet).mpr hQ₀
  have hQ₁_null : Q₁ H.nullSet = 0 := by
    rw [H.nullSet_eq_compl]
    exact (prob_compl_eq_zero_iff H.measurableSet_altSet).mpr hQ₁
  have hQ₀_null_prod : (Q₀ ⊗ₘ P).real (H.nullSet ×ˢ approvalSet X τ) =
      compositeApprovalProb P Q₀ X τ := by
    have h1 : (Q₀ ⊗ₘ P) (H.nullSetᶜ ×ˢ approvalSet X τ) = 0 := by
      rw [Measure.compProd_apply_prod H.measurableSet_nullSet.compl hmA]
      exact setLIntegral_measure_zero _ _ hQ₀_compl
    have hunion : jointApprovalSet Θ X τ =
        (H.nullSet ×ˢ approvalSet X τ) ∪ (H.nullSetᶜ ×ˢ approvalSet X τ) := by
      rw [jointApprovalSet_def]
      ext z; simp; tauto
    have hdisj : Disjoint (H.nullSet ×ˢ approvalSet X τ) (H.nullSetᶜ ×ˢ approvalSet X τ) :=
      Disjoint.set_prod_left disjoint_compl_right _ _
    have heq_m :
        (Q₀ ⊗ₘ P) (jointApprovalSet Θ X τ) = (Q₀ ⊗ₘ P) (H.nullSet ×ˢ approvalSet X τ) := by
      rw [hunion, measure_union hdisj (H.measurableSet_nullSet.compl.prod hmA), h1, add_zero]
    rw [← compProd_real_jointApprovalSet P Q₀ hX τ, Measure.real, Measure.real, heq_m]
  have hQ₁_null_prod : (Q₁ ⊗ₘ P).real (H.nullSet ×ˢ approvalSet X τ) = 0 := by
    rw [Measure.real, Measure.compProd_apply_prod H.measurableSet_nullSet hmA,
      setLIntegral_measure_zero _ _ hQ₁_null, ENNReal.toReal_zero]
  have hnum : (mixturePrior q₀ Q₀ Q₁ ⊗ₘ P).real (H.nullSet ×ˢ approvalSet X τ) =
      q₀ * compositeApprovalProb P Q₀ X τ := by
    rw [Measure.real, compProd_mixturePrior, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    have hf₀ : ENNReal.ofReal q₀ * (Q₀ ⊗ₘ P) (H.nullSet ×ˢ approvalSet X τ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hf₁ : ENNReal.ofReal (1 - q₀) * (Q₁ ⊗ₘ P) (H.nullSet ×ˢ approvalSet X τ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [ENNReal.toReal_add hf₀ hf₁, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq₀.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hq₀.2),
      ← Measure.real, ← Measure.real, hQ₀_null_prod, hQ₁_null_prod, mul_zero, add_zero]
  have hden : (mixturePrior q₀ Q₀ Q₁ ⊗ₘ P).real (jointApprovalSet Θ X τ) =
      q₀ * compositeApprovalProb P Q₀ X τ + (1 - q₀) * compositeApprovalProb P Q₁ X τ := by
    rw [Measure.real, compProd_mixturePrior, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    have hf₀ : ENNReal.ofReal q₀ * (Q₀ ⊗ₘ P) (jointApprovalSet Θ X τ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hf₁ : ENNReal.ofReal (1 - q₀) * (Q₁ ⊗ₘ P) (jointApprovalSet Θ X τ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [ENNReal.toReal_add hf₀ hf₁, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq₀.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hq₀.2),
      ← Measure.real, ← Measure.real,
      compProd_real_jointApprovalSet P Q₀ hX τ, compProd_real_jointApprovalSet P Q₁ hX τ]
  rw [hnum, hden]

/-- Derivative of `q₀ ↦ fdrCurve β₀ β₁ q₀` whenever `q₀ * (β₀ - β₁) + β₁ ≠ 0`, equal to
`β₀ * β₁ / (q₀ * (β₀ - β₁) + β₁) ^ 2`. -/
theorem hasDerivAt_fdrCurve {β₀ β₁ q₀ : ℝ} (hden : q₀ * (β₀ - β₁) + β₁ ≠ 0) :
    HasDerivAt (fdrCurve β₀ β₁) (β₀ * β₁ / (q₀ * (β₀ - β₁) + β₁) ^ 2) q₀ := by
  have hnum : HasDerivAt (fun q : ℝ ↦ q * β₀) β₀ q₀ := by
    simpa using (hasDerivAt_id q₀).mul_const β₀
  have hden_d : HasDerivAt (fun q : ℝ ↦ q * (β₀ - β₁) + β₁) (β₀ - β₁) q₀ := by
    simpa using ((hasDerivAt_id q₀).mul_const (β₀ - β₁)).add_const β₁
  have hquot := hnum.div hden_d hden
  refine hquot.congr_deriv ?_
  congr 1
  ring

/-- For `0 ≤ β₀`, `0 ≤ β₁`, `q₁ ≤ q₂`, and strictly positive denominators `0 < q_i (β₀ - β₁) + β₁`,
`fdrCurve β₀ β₁ q₁ ≤ fdrCurve β₀ β₁ q₂`. -/
theorem fdrCurve_mono {β₀ β₁ q₁ q₂ : ℝ} (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hden₁ : 0 < q₁ * (β₀ - β₁) + β₁) (hden₂ : 0 < q₂ * (β₀ - β₁) + β₁) (hq : q₁ ≤ q₂) :
    fdrCurve β₀ β₁ q₁ ≤ fdrCurve β₀ β₁ q₂ := by
  rw [fdrCurve_def, fdrCurve_def, div_le_div_iff₀ hden₁ hden₂]
  have hdiff : q₂ * β₀ * (q₁ * (β₀ - β₁) + β₁) - q₁ * β₀ * (q₂ * (β₀ - β₁) + β₁) =
      (q₂ - q₁) * (β₀ * β₁) := by ring
  have hnn : 0 ≤ (q₂ - q₁) * (β₀ * β₁) :=
    mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg hβ₀ hβ₁)
  linarith

theorem monotoneOn_fdrCurve {β₀ β₁ : ℝ} (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 < β₁) :
    MonotoneOn (fdrCurve β₀ β₁) (Icc 0 1) := by
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ₀_pos
  · intro q₁ _ q₂ _ _
    simp
  · intro q₁ hq₁ q₂ hq₂ hq
    exact fdrCurve_mono hβ₀ (le_of_lt hβ₁)
      (fdrCurve_denom_pos hq₁ hβ₀ hβ₁ (Or.inr hβ₀_pos))
      (fdrCurve_denom_pos hq₂ hβ₀ hβ₁ (Or.inr hβ₀_pos)) hq

/-- Any agent who opts in with strictly positive denial loss `U(W₀) - U(W₀ - C) > 0` induces
strictly positive joint approval probability `(Q ⊗ₘ P)(X ≤ τ) ≠ 0`. -/
theorem compProd_jointApprovalSet_ne_zero_of_optsIn {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] (Q : Measure Θ)
    [IsProbabilityMeasure Q] {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ} {τ : ℝ}
    (hΔdeny : 0 < denyUtilityLoss U W₀ C) (hopt : OptsIn P Q U W₀ C X R τ) :
    (Q ⊗ₘ P) (jointApprovalSet Θ X τ) ≠ 0 := by
  intro hzero
  have hae : ∀ᵐ z ∂(Q ⊗ₘ P), z ∉ jointApprovalSet Θ X τ := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hzero
  have hae_util : (fun z : Θ × Ω ↦ U (postTrialWealth W₀ C X R τ z.2)) =ᵐ[Q ⊗ₘ P]
      fun _ ↦ U (W₀ - C) := by
    filter_upwards [hae] with z hz
    have hgt : τ < X z.2 := not_le.mp (by simpa [mem_jointApprovalSet_iff] using hz)
    rw [postTrialWealth_of_gt W₀ C X R hgt]
  have hexp : expectedOptInUtility P Q U W₀ C X R τ = U (W₀ - C) := by
    rw [expectedOptInUtility_def, integral_congr_ae hae_util, integral_const, probReal_univ,
      one_smul]
  have hle : U W₀ ≤ U (W₀ - C) := hexp ▸ optsIn_iff.mp hopt
  rw [denyUtilityLoss_def] at hΔdeny
  linarith

end Papers.arxiv_2412_16452
