module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Przybyłowicz, Michał Sobieraj, "On
   the randomized Euler scheme for SDEs with integral-form drift", arXiv:2405.20481,
   https://arxiv.org/abs/2405.20481. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Definitions, Coefficient Classes, and Basic Properties for `arXiv:2405.20481`

Core definitions, coefficient classes, basic estimates (Fact 1), asymptotic complexity notation, and
enlarged filtration independence properties for the randomized Euler scheme for SDEs with
integral-form drift, following Przybyłowicz and Sobieraj (arXiv:2405.20481). All results in this
module are proved under standard Lean axioms.

## Main declarations

- `LpNorm` and its basic properties (`LpNorm_def`, `LpNorm_nonneg`, `LpNorm_rpow_eq`,
  `LpNorm_eq_eLpNorm_toReal`, `LpNorm_add_le`, `LpNorm_sub_le_add`, `LpNorm_const`, `LpNorm_smul`,
  `LpNorm_congr_ae`, `LpNorm_le_of_ae_le`, `LpNorm_comp_eq_map`).
- Integral-form drift `driftOf` (`driftOf_def`, `driftOf_apply`, `driftOf_eq_integral_comp`) and
  coefficient classes `InClassA`, `InClassA1`, `InClassA2`, `InLip`, `InLipBounded`, `InClassF`,
  `InClassFBounded`, `InClassF0`, `InClassF01`, `InClassF02`.
- Basic estimates (Fact 1): `fact_basic_properties_i`, `fact_basic_properties_i_comp`,
  `fact_basic_properties_ii`, `fact_basic_properties_iii`, `fact_basic_properties_iv`, together
  with `InClassA.memLp_eval`, `InClassA.integrable_eval`, `continuous_driftOf`, and
  `measurable_driftOf`.
- Two-parameter asymptotic notation (`IsBigO2`, `IsBigOmega2`, `IsTheta2`) and informational costs
  (`standardEulerCost`, `randomizedEulerCost`, `standardEulerCost_isTheta`,
  `randomizedEulerCost_isTheta`).
- Randomization setup (`randomizationSigma`, `RandomizationSetup`, `enlargedFiltration`) and
  enlarged filtration / batch independence (`indep_sup_right_of_indep_of_indep_sup`,
  `RandomizationSetup.isFilteredIndepPreBrownian_enlarged`, `RandomizationSetup.indep_batch_past`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2405_20481

/-! ### 1. Real-Valued `L^p` Norm -/

section LpNormAPI

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The real-valued `L^p(Ω)` norm `(∫ ω, ‖Y ω‖ ^ p ∂P) ^ (1 / p)` for a random vector or random
matrix `Y`. -/
def LpNorm (P : Measure Ω) (p : ℝ) (Y : Ω → E) : ℝ :=
  (∫ ω, ‖Y ω‖ ^ p ∂P) ^ (1 / p)

/-- Definitional unfolding of `LpNorm`. -/
theorem LpNorm_def (P : Measure Ω) (p : ℝ) (Y : Ω → E) :
    LpNorm P p Y = (∫ ω, ‖Y ω‖ ^ p ∂P) ^ (1 / p) := by
  unfold LpNorm
  rfl

/-- `LpNorm` is always nonnegative. -/
theorem LpNorm_nonneg (P : Measure Ω) (p : ℝ) (Y : Ω → E) :
    0 ≤ LpNorm P p Y :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Raising `LpNorm P p Y` to the `p`-th power recovers the `p`-th moment for `0 < p`. -/
theorem LpNorm_rpow_eq {P : Measure Ω} {p : ℝ} {Y : Ω → E} (hp : 0 < p) :
    (LpNorm P p Y) ^ p = ∫ ω, ‖Y ω‖ ^ p ∂P := by
  rw [LpNorm_def, one_div]
  exact Real.rpow_inv_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hp.ne'

/-- For `0 < p` and `Y ∈ L^p(P)`, `LpNorm P p Y` equals
`(eLpNorm Y (ENNReal.ofReal p) P).toReal`. -/
theorem LpNorm_eq_eLpNorm_toReal {P : Measure Ω} {p : ℝ} {Y : Ω → E}
    (hp : 0 < p) (hY : MemLp Y (ENNReal.ofReal p) P) :
    LpNorm P p Y = (eLpNorm Y (ENNReal.ofReal p) P).toReal := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop hY.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow, LpNorm_def]
  congr 1
  have hint : Integrable (fun ω ↦ ‖Y ω‖ ^ p) P := by
    simpa [ENNReal.toReal_ofReal hp.le] using hY.integrable_norm_rpow hp0 hpTop
  have hlint : ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, ‖Y ω‖ ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hlint, ENNReal.toReal_ofReal
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

/-- Minkowski inequality for `LpNorm` when `1 ≤ p`. -/
theorem LpNorm_add_le {P : Measure Ω} {p : ℝ} {X Y : Ω → E}
    (hp : 1 ≤ p) (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P) :
    LpNorm P p (fun ω ↦ X ω + Y ω) ≤ LpNorm P p X + LpNorm P p Y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hXY : MemLp (fun ω ↦ X ω + Y ω) (ENNReal.ofReal p) P := hX.add hY
  rw [LpNorm_eq_eLpNorm_toReal hp0 hXY, LpNorm_eq_eLpNorm_toReal hp0 hX,
    LpNorm_eq_eLpNorm_toReal hp0 hY, ← ENNReal.toReal_add hX.eLpNorm_ne_top hY.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX.eLpNorm_ne_top, hY.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp1)

/-- Triangle inequality for differences in `LpNorm` when `1 ≤ p`. -/
theorem LpNorm_sub_le_add {P : Measure Ω} {p : ℝ} {X Y Z : Ω → E} (hp : 1 ≤ p)
    (hXY : MemLp (fun ω ↦ X ω - Y ω) (ENNReal.ofReal p) P)
    (hYZ : MemLp (fun ω ↦ Y ω - Z ω) (ENNReal.ofReal p) P) :
    LpNorm P p (fun ω ↦ X ω - Z ω) ≤
      LpNorm P p (fun ω ↦ X ω - Y ω) + LpNorm P p (fun ω ↦ Y ω - Z ω) := by
  have hEq : (fun ω ↦ X ω - Z ω) = (fun ω ↦ (X ω - Y ω) + (Y ω - Z ω)) := by
    funext ω; abel
  rw [hEq]
  exact LpNorm_add_le hp hXY hYZ

/-- `LpNorm` of a constant function on a probability space equals its norm. -/
theorem LpNorm_const {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp : 0 < p) (c : E) :
    LpNorm P p (fun _ ↦ c) = ‖c‖ := by
  rw [LpNorm_def, integral_const, probReal_univ, one_smul, one_div]
  exact Real.rpow_rpow_inv (norm_nonneg c) hp.ne'

/-- Scalar homogeneity of `LpNorm` for `0 < p`. -/
theorem LpNorm_smul [NormedSpace ℝ E] {P : Measure Ω} {p : ℝ} (hp : 0 < p) (c : ℝ) (Y : Ω → E) :
    LpNorm P p (fun ω ↦ c • Y ω) = |c| * LpNorm P p Y := by
  rw [LpNorm_def, LpNorm_def]
  have h1 : (∫ ω, ‖c • Y ω‖ ^ p ∂P) = |c| ^ p * ∫ ω, ‖Y ω‖ ^ p ∂P := by
    rw [← integral_const_mul]
    congr 1 with ω
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  rw [h1, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), one_div,
    Real.rpow_rpow_inv (abs_nonneg c) hp.ne']

/-- `LpNorm` respects almost-everywhere equality. -/
theorem LpNorm_congr_ae {P : Measure Ω} {p : ℝ} {X Y : Ω → E} (h : X =ᵐ[P] Y) :
    LpNorm P p X = LpNorm P p Y := by
  rw [LpNorm_def, LpNorm_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

/-- Monotonicity of `LpNorm` from a pointwise almost-everywhere norm inequality. -/
theorem LpNorm_le_of_ae_le {P : Measure Ω} {p : ℝ} {X : Ω → E} {Y : Ω → F}
    (hp : 0 < p) (h : ∀ᵐ ω ∂P, ‖X ω‖ ≤ ‖Y ω‖)
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ p) P) (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ p) P) :
    LpNorm P p X ≤ LpNorm P p Y := by
  rw [LpNorm_def, LpNorm_def]
  refine Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
  refine integral_mono_ae hX hY ?_
  filter_upwards [h] with ω hω
  exact Real.rpow_le_rpow (norm_nonneg _) hω hp.le

/-- Change of variables for `LpNorm` along a measurable map pushing `P` forward to `μ`. -/
theorem LpNorm_comp_eq_map {τ : Type*} [MeasurableSpace τ] {P : Measure Ω} {μ : Measure τ}
    {p : ℝ} {ξ : Ω → τ} {Y : τ → E}
    (hξ : Measurable ξ) (hmap : P.map ξ = μ) (hY : StronglyMeasurable Y) :
    LpNorm P p (fun ω ↦ Y (ξ ω)) = LpNorm μ p Y := by
  rw [LpNorm_def, LpNorm_def, ← hmap]
  congr 1
  have hmeas : StronglyMeasurable (fun t ↦ ‖Y t‖ ^ p) :=
    (hY.norm.measurable.pow_const p).stronglyMeasurable
  exact (integral_map hξ.aemeasurable hmeas.aestronglyMeasurable).symm

/-- On a probability space, the norm of the expectation is bounded by `LpNorm` for `1 ≤ p`. -/
theorem norm_integral_le_LpNorm [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    {Y : Ω → E} (hp : 1 ≤ p) (hY : MemLp Y (ENNReal.ofReal p) P) :
    ‖∫ ω, Y ω ∂P‖ ≤ LpNorm P p Y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hY1 : MemLp Y 1 P := hY.mono_exponent hp1
  have h1 : ‖∫ ω, Y ω ∂P‖ ≤ (eLpNorm Y 1 P).toReal := by
    calc
      ‖∫ ω, Y ω ∂P‖ ≤ ∫ ω, ‖Y ω‖ ∂P := norm_integral_le_integral_norm Y
      _ = LpNorm P 1 Y := by simp [LpNorm_def]
      _ = (eLpNorm Y 1 P).toReal := by
        simpa [ENNReal.ofReal_one] using LpNorm_eq_eLpNorm_toReal zero_lt_one (by simpa using hY1)
  have h2 : (eLpNorm Y 1 P).toReal ≤ (eLpNorm Y (ENNReal.ofReal p) P).toReal :=
    ENNReal.toReal_mono hY.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp1)
  rw [LpNorm_eq_eLpNorm_toReal hp0 hY]
  exact h1.trans h2

end LpNormAPI

/-! ### 2. Integral-Form Drift and Coefficient Classes -/

section CoefficientClasses

open scoped Matrix.Norms.Frobenius

/-- The integral-form drift `a(x) = ∫ t, H t x ∂μ`. -/
def driftOf {τ : Type*} [MeasurableSpace τ] {d : ℕ} (μ : Measure τ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ t, H t x ∂μ

/-- Definitional unfolding of `driftOf` as a function. -/
theorem driftOf_def {τ : Type*} [MeasurableSpace τ] {d : ℕ} (μ : Measure τ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    driftOf μ H = fun x ↦ ∫ t, H t x ∂μ := by
  unfold driftOf
  rfl

/-- Evaluation formula for `driftOf`. -/
@[simp]
theorem driftOf_apply {τ : Type*} [MeasurableSpace τ] {d : ℕ} (μ : Measure τ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    driftOf μ H x = ∫ t, H t x ∂μ := by
  unfold driftOf
  rfl

/-- When `ξ` has law `μ` under `P`, `driftOf μ H x = ∫ ω, H (ξ ω) x ∂P`. -/
theorem driftOf_eq_integral_comp {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ] {d : ℕ}
    {P : Measure Ω} {μ : Measure τ} {ξ : Ω → τ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hξ : Measurable ξ) (hmap : P.map ξ = μ) (hH : StronglyMeasurable (fun t ↦ H t x)) :
    driftOf μ H x = ∫ ω, H (ξ ω) x ∂P := by
  rw [driftOf_apply, ← hmap]
  exact integral_map hξ.aemeasurable hH.aestronglyMeasurable

/-- Admissible drift kernel class `A(L, K, p)`: jointly measurable, `p`-th moment at the origin
integrable and bounded by `K`, and `μ`-a.e. Lipschitz with constant `L t`. -/
structure InClassA {τ : Type*} [MeasurableSpace τ] {d : ℕ} (μ : Measure τ)
    (L : τ → ℝ) (K p : ℝ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Joint measurability of `H`. -/
  measurable : Measurable (Function.uncurry H)
  /-- Integrability of `t ↦ ‖H t 0‖ ^ p` under `μ` (guarding Bochner integral totalization). -/
  origin_integrable : Integrable (fun t ↦ ‖H t 0‖ ^ p) μ
  /-- `p`-th moment bound at the origin: `∫ t, ‖H t 0‖ ^ p ∂μ ≤ K`. -/
  origin_moment_le : ∫ t, ‖H t 0‖ ^ p ∂μ ≤ K
  /-- Almost-everywhere spatial Lipschitz continuity with Lipschitz factor `L t`. -/
  ae_lipschitz : ∀ᵐ t ∂μ, ∀ x y : EuclideanSpace ℝ (Fin d),
    ‖H t x - H t y‖ ≤ L t * ‖x - y‖

/-- Subclass `A₁(L, K, p)` of kernels depending only on the parameter `t`. -/
def InClassA1 {τ : Type*} [MeasurableSpace τ] {d : ℕ} (μ : Measure τ)
    (L : τ → ℝ) (K p : ℝ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  InClassA μ L K p H ∧ ∀ᵐ t ∂μ, ∀ x, H t x = H t 0

/-- Unfolding equivalence for `InClassA1`. -/
@[simp]
theorem inClassA1_iff {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    InClassA1 μ L K p H ↔ InClassA μ L K p H ∧ ∀ᵐ t ∂μ, ∀ x, H t x = H t 0 := Iff.rfl

/-- Subclass `A₂(L, K, p)` of kernels independent of the parameter `t` (`μ`-a.e. equal to a
spatial function `g`). -/
def InClassA2 {τ : Type*} [MeasurableSpace τ] {d : ℕ} (μ : Measure τ)
    (L : τ → ℝ) (K p : ℝ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  InClassA μ L K p H ∧
    ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∀ᵐ t ∂μ, ∀ x, H t x = g x

/-- Unfolding equivalence for `InClassA2`. -/
@[simp]
theorem inClassA2_iff {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    InClassA2 μ L K p H ↔
      InClassA μ L K p H ∧
        ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          ∀ᵐ t ∂μ, ∀ x, H t x = g x := Iff.rfl

/-- On a probability space, a kernel in `A₂(L, K, p)` agrees `μ`-a.e. with its integral drift
`driftOf μ H`. -/
theorem InClassA2.ae_eq_driftOf {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    [IsProbabilityMeasure μ] {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA2 : InClassA2 μ L K p H) :
    ∀ᵐ t ∂μ, ∀ x, H t x = driftOf μ H x := by
  rcases hA2.2 with ⟨g, hg⟩
  have hdrift : ∀ x, driftOf μ H x = g x := fun x ↦ by
    rw [driftOf_apply]
    have hcongr : (fun t ↦ H t x) =ᵐ[μ] (fun _ ↦ g x) := by
      filter_upwards [hg] with t ht using ht x
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  filter_upwards [hg] with t ht x
  rw [ht x, hdrift x]

/-- Global Lipschitz diffusion class `Lip(K)` with respect to the Frobenius matrix norm. -/
def InLip {d m : ℕ} (K : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ∀ x y, ‖b x - b y‖ ≤ K * ‖x - y‖

/-- Unfolding equivalence for `InLip`. -/
@[simp]
theorem inLip_iff {d m : ℕ} {K : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ} :
    InLip K b ↔ ∀ x y, ‖b x - b y‖ ≤ K * ‖x - y‖ := Iff.rfl

/-- Origin-bounded Lipschitz diffusion class: `InLip K b` together with `‖b 0‖ ≤ K`. -/
def InLipBounded {d m : ℕ} (K : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  InLip K b ∧ ‖b 0‖ ≤ K

/-- Unfolding equivalence for `InLipBounded`. -/
@[simp]
theorem inLipBounded_iff {d m : ℕ} {K : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ} :
    InLipBounded K b ↔ InLip K b ∧ ‖b 0‖ ≤ K := Iff.rfl

/-- General coefficient class `F(L, K, p) = A(L, K, p) × Lip(K)`. -/
def InClassF {τ : Type*} [MeasurableSpace τ] {d m : ℕ} (μ : Measure τ)
    (L : τ → ℝ) (K p : ℝ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  InClassA μ L K p H ∧ InLip K b

/-- Unfolding equivalence for `InClassF`. -/
@[simp]
theorem inClassF_iff {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ} :
    InClassF μ L K p H b ↔ InClassA μ L K p H ∧ InLip K b := Iff.rfl

/-- Repaired coefficient class `A(L, K, p) × InLipBounded(K)` with origin-bounded diffusion. -/
def InClassFBounded {τ : Type*} [MeasurableSpace τ] {d m : ℕ} (μ : Measure τ)
    (L : τ → ℝ) (K p : ℝ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  InClassA μ L K p H ∧ InLipBounded K b

/-- Unfolding equivalence for `InClassFBounded`. -/
@[simp]
theorem inClassFBounded_iff {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ} :
    InClassFBounded μ L K p H b ↔ InClassA μ L K p H ∧ InLipBounded K b := Iff.rfl

/-- Zero-diffusion coefficient class `F₀(L, K, p) = A(L, K, p) × {0}`. -/
def InClassF0 {τ : Type*} [MeasurableSpace τ] {d m : ℕ} (μ : Measure τ)
    (L : τ → ℝ) (K p : ℝ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  InClassA μ L K p H ∧ b = 0

/-- Unfolding equivalence for `InClassF0`. -/
@[simp]
theorem inClassF0_iff {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ} :
    InClassF0 μ L K p H b ↔ InClassA μ L K p H ∧ b = 0 := Iff.rfl

/-- Zero-diffusion, time-only kernel class `F₀¹(L, K, p) = A₁(L, K, p) × {0}`. -/
def InClassF01 {τ : Type*} [MeasurableSpace τ] {d m : ℕ} (μ : Measure τ)
    (L : τ → ℝ) (K p : ℝ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  InClassA1 μ L K p H ∧ b = 0

/-- Unfolding equivalence for `InClassF01`. -/
@[simp]
theorem inClassF01_iff {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ} :
    InClassF01 μ L K p H b ↔ InClassA1 μ L K p H ∧ b = 0 := Iff.rfl

/-- Zero-diffusion, space-only kernel class `F₀²(L, K, p) = A₂(L, K, p) × {0}`. -/
def InClassF02 {τ : Type*} [MeasurableSpace τ] {d m : ℕ} (μ : Measure τ)
    (L : τ → ℝ) (K p : ℝ)
    (H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  InClassA2 μ L K p H ∧ b = 0

/-- Unfolding equivalence for `InClassF02`. -/
@[simp]
theorem inClassF02_iff {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ} :
    InClassF02 μ L K p H b ↔ InClassA2 μ L K p H ∧ b = 0 := Iff.rfl

/-- `InClassFBounded` implies `InClassF`. -/
theorem InClassFBounded.toInClassF {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (h : InClassFBounded μ L K p H b) : InClassF μ L K p H b :=
  ⟨h.1, h.2.1⟩

/-- The zero diffusion belongs to `InLipBounded K` whenever `0 ≤ K`. -/
theorem inLipBounded_zero {d m : ℕ} {K : ℝ} (hK : 0 ≤ K) :
    InLipBounded K (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) := by
  refine ⟨fun x y ↦ ?_, ?_⟩
  · simp [mul_nonneg hK (norm_nonneg _)]
  · simpa using hK

/-- For `0 ≤ K`, `InClassF0` implies `InClassFBounded`. -/
theorem InClassF0_imp_InClassFBounded {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hK : 0 ≤ K) (h : InClassF0 μ L K p H b) : InClassFBounded μ L K p H b :=
  ⟨h.1, h.2 ▸ inLipBounded_zero hK⟩

/-- For `0 ≤ K`, `InClassF0` implies `InClassF`. -/
theorem InClassF0_imp_InClassF {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hK : 0 ≤ K) (h : InClassF0 μ L K p H b) : InClassF μ L K p H b :=
  (InClassF0_imp_InClassFBounded hK h).toInClassF

/-- `InClassF01` implies `InClassF0`. -/
theorem InClassF01_imp_InClassF0 {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (h : InClassF01 μ L K p H b) : InClassF0 μ L K p H b :=
  ⟨h.1.1, h.2⟩

/-- `InClassF02` implies `InClassF0`. -/
theorem InClassF02_imp_InClassF0 {τ : Type*} [MeasurableSpace τ] {d m : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (h : InClassF02 μ L K p H b) : InClassF0 μ L K p H b :=
  ⟨h.1.1, h.2⟩

end CoefficientClasses

/-! ### 3. Fact 1: Basic Moment, Lipschitz, and Linear-Growth Properties -/

section FactBasicProperties

open scoped Matrix.Norms.Frobenius

/-- Measurability of the section `t ↦ H t x` for `H ∈ A(L, K, p)`. -/
theorem InClassA.measurable_eval {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hH : InClassA μ L K p H) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun t ↦ H t x) :=
  hH.measurable.comp (measurable_id.prodMk measurable_const)

/-- For `0 < p` and `H ∈ A(L, K, p)` with `L ∈ L^p(μ)`, the section `t ↦ H t x` lies in
`L^p(μ)` for every `x`. -/
theorem InClassA.memLp_eval {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 0 < p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun t ↦ H t x) (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have h0 : MemLp (fun t ↦ H t 0) (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff (hH.measurable_eval 0).aestronglyMeasurable hp0 hpTop,
      ENNReal.toReal_ofReal hp.le]
    exact hH.origin_integrable
  have hdom : MemLp (fun t ↦ ‖H t 0‖ + ‖x‖ * |L t|) (ENNReal.ofReal p) μ :=
    h0.norm.add (hL.norm.const_mul ‖x‖)
  refine hdom.mono' (hH.measurable_eval x).aestronglyMeasurable ?_
  filter_upwards [hH.ae_lipschitz] with t ht
  calc
    ‖H t x‖ = ‖(H t x - H t 0) + H t 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖H t x - H t 0‖ + ‖H t 0‖ := norm_add_le _ _
    _ ≤ L t * ‖x - 0‖ + ‖H t 0‖ := by gcongr; exact ht x 0
    _ = ‖H t 0‖ + ‖x‖ * L t := by rw [sub_zero]; ring
    _ ≤ ‖H t 0‖ + ‖x‖ * |L t| := by gcongr; exact le_abs_self (L t)

/-- On a finite measure space with `1 ≤ p`, `t ↦ H t x` is Bochner integrable. -/
theorem InClassA.integrable_eval {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    [IsFiniteMeasure μ] {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun t ↦ H t x) μ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  exact (hH.memLp_eval hp0 hL x).integrable hp1

/-- Linear growth of `H(·, x)` in `L^p(μ)` (part (i) of the basic properties). -/
theorem fact_basic_properties_i {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    LpNorm μ p (fun t ↦ H t x) ≤
      max (LpNorm μ p (fun t ↦ H t 0)) (LpNorm μ p L) * (1 + ‖x‖) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have h0 : MemLp (fun t ↦ H t 0) (ENNReal.ofReal p) μ := hH.memLp_eval hp0 hL 0
  have hx : MemLp (fun t ↦ H t x) (ENNReal.ofReal p) μ := hH.memLp_eval hp0 hL x
  have hLx : MemLp (fun t ↦ ‖x‖ • |L t|) (ENNReal.ofReal p) μ :=
    hL.norm.const_smul ‖x‖
  have hsum : MemLp (fun t ↦ ‖H t 0‖ + ‖x‖ • |L t|) (ENNReal.ofReal p) μ :=
    h0.norm.add hLx
  have hle : LpNorm μ p (fun t ↦ H t x) ≤ LpNorm μ p (fun t ↦ ‖H t 0‖ + ‖x‖ • |L t|) := by
    refine LpNorm_le_of_ae_le hp0 ?_
      (by simpa [ENNReal.toReal_ofReal hp0.le] using hx.integrable_norm_rpow hpne0 hpTop)
      (by simpa [ENNReal.toReal_ofReal hp0.le] using hsum.integrable_norm_rpow hpne0 hpTop)
    filter_upwards [hH.ae_lipschitz] with t ht
    have hnonneg : 0 ≤ ‖H t 0‖ + ‖x‖ • |L t| := by
      positivity
    rw [Real.norm_of_nonneg hnonneg, smul_eq_mul]
    calc
      ‖H t x‖ = ‖(H t x - H t 0) + H t 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖H t x - H t 0‖ + ‖H t 0‖ := norm_add_le _ _
      _ ≤ L t * ‖x - 0‖ + ‖H t 0‖ := by gcongr; exact ht x 0
      _ = ‖H t 0‖ + ‖x‖ * L t := by rw [sub_zero]; ring
      _ ≤ ‖H t 0‖ + ‖x‖ * |L t| := by gcongr; exact le_abs_self (L t)
  have htri := LpNorm_add_le hp h0.norm hLx
  have hnorm0 : LpNorm μ p (fun t ↦ ‖H t 0‖) = LpNorm μ p (fun t ↦ H t 0) := by
    simp [LpNorm_def]
  have hnormL : LpNorm μ p (fun t ↦ ‖x‖ • |L t|) = ‖x‖ * LpNorm μ p L := by
    rw [LpNorm_smul hp0, abs_of_nonneg (norm_nonneg x)]
    simp [LpNorm_def]
  set M := max (LpNorm μ p (fun t ↦ H t 0)) (LpNorm μ p L)
  calc
    LpNorm μ p (fun t ↦ H t x)
      ≤ LpNorm μ p (fun t ↦ ‖H t 0‖) + LpNorm μ p (fun t ↦ ‖x‖ • |L t|) := hle.trans htri
    _ = LpNorm μ p (fun t ↦ H t 0) + ‖x‖ * LpNorm μ p L := by rw [hnorm0, hnormL]
    _ ≤ M + ‖x‖ * M := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = M * (1 + ‖x‖) := by ring

/-- Random-variable formulation of part (i) when `ξ` has law `μ` under `P`. -/
theorem fact_basic_properties_i_comp {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ]
    {d : ℕ} {P : Measure Ω} {μ : Measure τ} {ξ : Ω → τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hξ : Measurable ξ) (hmap : P.map ξ = μ) (x : EuclideanSpace ℝ (Fin d)) :
    LpNorm P p (fun ω ↦ H (ξ ω) x) ≤
      max (LpNorm P p (fun ω ↦ H (ξ ω) 0)) (LpNorm μ p L) * (1 + ‖x‖) := by
  rw [LpNorm_comp_eq_map hξ hmap (hH.measurable_eval x).stronglyMeasurable,
    LpNorm_comp_eq_map hξ hmap (hH.measurable_eval 0).stronglyMeasurable]
  exact fact_basic_properties_i hp hH hL x

/-- Global Lipschitz bound for `driftOf μ H` with constant `∫ t, L t ∂μ` (part (ii)). -/
theorem fact_basic_properties_ii {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    [IsFiniteMeasure μ] {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖driftOf μ H x - driftOf μ H y‖ ≤ (∫ t, L t ∂μ) * ‖x - y‖ := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hx : Integrable (fun t ↦ H t x) μ := hH.integrable_eval hp hL x
  have hy : Integrable (fun t ↦ H t y) μ := hH.integrable_eval hp hL y
  have hLint : Integrable L μ := hL.integrable hp1
  rw [driftOf_apply, driftOf_apply, ← integral_sub hx hy, ← integral_mul_const]
  calc
    ‖∫ t, (H t x - H t y) ∂μ‖ ≤ ∫ t, ‖H t x - H t y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, L t * ‖x - y‖ ∂μ := by
      refine integral_mono_ae (hx.sub hy).norm (hLint.mul_const _) ?_
      filter_upwards [hH.ae_lipschitz] with t ht
      exact ht x y

/-- Linear growth of `driftOf μ H` on a probability space (part (iii)). -/
theorem fact_basic_properties_iii {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    [IsProbabilityMeasure μ] {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖driftOf μ H x‖ ≤ max (LpNorm μ p (fun t ↦ H t 0)) (LpNorm μ p L) * (1 + ‖x‖) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  calc
    ‖driftOf μ H x‖ = ‖∫ t, H t x ∂μ‖ := by rw [driftOf_apply]
    _ ≤ LpNorm μ p (fun t ↦ H t x) := norm_integral_le_LpNorm hp (hH.memLp_eval hp0 hL x)
    _ ≤ max (LpNorm μ p (fun t ↦ H t 0)) (LpNorm μ p L) * (1 + ‖x‖) :=
      fact_basic_properties_i hp hH hL x

/-- Linear growth of a globally Lipschitz diffusion coefficient `b ∈ Lip(K)` (part (iv)). -/
theorem fact_basic_properties_iv {d m : ℕ} {K : ℝ}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    (hb : InLip K b) (x : EuclideanSpace ℝ (Fin d)) :
    ‖b x‖ ≤ max ‖b 0‖ K * (1 + ‖x‖) := by
  set M := max ‖b 0‖ K
  calc
    ‖b x‖ = ‖(b x - b 0) + b 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖b x - b 0‖ + ‖b 0‖ := norm_add_le _ _
    _ ≤ K * ‖x - 0‖ + ‖b 0‖ := by gcongr; exact hb x 0
    _ = ‖b 0‖ + K * ‖x‖ := by rw [sub_zero]; ring
    _ ≤ M + M * ‖x‖ := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = M * (1 + ‖x‖) := by ring

/-- Continuity of `driftOf μ H` (in fact global Lipschitz continuity). -/
theorem continuous_driftOf {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    [IsFiniteMeasure μ] {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ) :
    Continuous (driftOf μ H) := by
  have hlip : LipschitzWith (Real.toNNReal (∫ t, L t ∂μ)) (driftOf μ H) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖driftOf μ H x - driftOf μ H y‖ ≤ (∫ t, L t ∂μ) * ‖x - y‖ :=
        fact_basic_properties_ii hp hH hL x y
      _ ≤ (Real.toNNReal (∫ t, L t ∂μ) : ℝ) * ‖x - y‖ := by
        gcongr
        exact Real.le_coe_toNNReal _
  exact hlip.continuous

/-- Borel measurability of `driftOf μ H`. -/
theorem measurable_driftOf {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    [IsFiniteMeasure μ] {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ) :
    Measurable (driftOf μ H) :=
  (continuous_driftOf hp hH hL).measurable

end FactBasicProperties

/-! ### 4. Asymptotic Notation and Informational Cost -/

section AsymptoticsAndCost

/-- Two-parameter big-O relation `f(n, M) = O(g(n, M))` for `n, M ≥ 1`. -/
def IsBigO2 (f g : ℕ → ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ n₀ M₀ : ℕ, 1 ≤ n₀ ∧ 1 ≤ M₀ ∧ ∀ n M, n₀ ≤ n → M₀ ≤ M → f n M ≤ C * g n M

/-- Unfolding equivalence for `IsBigO2`. -/
theorem isBigO2_iff {f g : ℕ → ℕ → ℝ} :
    IsBigO2 f g ↔
      ∃ C > 0, ∃ n₀ M₀ : ℕ, 1 ≤ n₀ ∧ 1 ≤ M₀ ∧ ∀ n M, n₀ ≤ n → M₀ ≤ M → f n M ≤ C * g n M :=
  Iff.rfl

/-- Two-parameter big-Omega relation `f(n, M) = Ω(g(n, M))`. -/
def IsBigOmega2 (f g : ℕ → ℕ → ℝ) : Prop :=
  IsBigO2 g f

/-- Unfolding equivalence for `IsBigOmega2`. -/
@[simp]
theorem isBigOmega2_iff {f g : ℕ → ℕ → ℝ} :
    IsBigOmega2 f g ↔ IsBigO2 g f := Iff.rfl

/-- Two-parameter big-Theta relation `f(n, M) = Θ(g(n, M))`. -/
def IsTheta2 (f g : ℕ → ℕ → ℝ) : Prop :=
  IsBigO2 f g ∧ IsBigOmega2 f g

/-- Unfolding equivalence for `IsTheta2`. -/
@[simp]
theorem isTheta2_iff {f g : ℕ → ℕ → ℝ} :
    IsTheta2 f g ↔ IsBigO2 f g ∧ IsBigOmega2 f g := Iff.rfl

/-- Informational cost `3n` of the standard Euler–Maruyama algorithm (evaluating `a`, `b`, `W` at
`n` grid points). -/
def standardEulerCost (n : ℕ) : ℝ :=
  3 * (n : ℝ)

/-- Definitional unfolding of `standardEulerCost`. -/
theorem standardEulerCost_def : standardEulerCost = fun n : ℕ ↦ 3 * (n : ℝ) := by
  unfold standardEulerCost
  rfl

/-- Evaluation formula for `standardEulerCost`. -/
@[simp]
theorem standardEulerCost_apply (n : ℕ) : standardEulerCost n = 3 * (n : ℝ) := by
  unfold standardEulerCost
  rfl

/-- Informational cost `2n + nM` of the randomized Euler algorithm (evaluating `W` and `b` at `n`
points and `H` at `nM` points). -/
def randomizedEulerCost (n M : ℕ) : ℝ :=
  2 * (n : ℝ) + (n : ℝ) * (M : ℝ)

/-- Definitional unfolding of `randomizedEulerCost`. -/
theorem randomizedEulerCost_def :
    randomizedEulerCost = fun n M : ℕ ↦ 2 * (n : ℝ) + (n : ℝ) * (M : ℝ) := by
  unfold randomizedEulerCost
  rfl

/-- Evaluation formula for `randomizedEulerCost`. -/
@[simp]
theorem randomizedEulerCost_apply (n M : ℕ) :
    randomizedEulerCost n M = 2 * (n : ℝ) + (n : ℝ) * (M : ℝ) := by
  unfold randomizedEulerCost
  rfl

/-- The informational cost of the randomized Euler algorithm satisfies `2n + nM = Θ(nM)`. -/
theorem randomizedEulerCost_isTheta :
    IsTheta2 randomizedEulerCost (fun n M ↦ (n : ℝ) * (M : ℝ)) := by
  refine ⟨⟨3, by norm_num, 1, 1, le_rfl, le_rfl, fun n M _ hM ↦ ?_⟩,
    ⟨1, by norm_num, 1, 1, le_rfl, le_rfl, fun n M _ _ ↦ ?_⟩⟩
  · have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hn' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [randomizedEulerCost_apply]
    nlinarith
  · have hn' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [randomizedEulerCost_apply]
    linarith

/-- The informational cost of the standard Euler–Maruyama algorithm satisfies `3n = Θ(n)`. -/
theorem standardEulerCost_isTheta :
    IsTheta2 (fun n _ ↦ standardEulerCost n) (fun n _ ↦ (n : ℝ)) := by
  refine ⟨⟨3, by norm_num, 1, 1, le_rfl, le_rfl, fun n _ _ _ ↦ ?_⟩,
    ⟨1, by norm_num, 1, 1, le_rfl, le_rfl, fun n _ _ _ ↦ ?_⟩⟩
  · simp [standardEulerCost_apply]
  · dsimp only
    have hn' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [standardEulerCost_apply]
    linarith

end AsymptoticsAndCost

/-! ### 5. Randomization Setup and Enlarged Filtration -/

section RandomizationAndEnlargedFiltration

/-- The `σ`-algebra generated by the entire two-dimensional i.i.d. array `(ξArr k j)_{k, j}`. -/
@[instance_reducible]
def randomizationSigma {Ω τ : Type*} [MeasurableSpace τ]
    (ξArr : ℕ → ℕ → Ω → τ) : MeasurableSpace Ω :=
  ⨆ p : ℕ × ℕ, MeasurableSpace.comap (ξArr p.1 p.2) inferInstance

/-- Definitional unfolding of `randomizationSigma`. -/
theorem randomizationSigma_def {Ω τ : Type*} [MeasurableSpace τ]
    (ξArr : ℕ → ℕ → Ω → τ) :
    randomizationSigma ξArr = ⨆ p : ℕ × ℕ, MeasurableSpace.comap (ξArr p.1 p.2) inferInstance := by
  unfold randomizationSigma
  rfl

/-- Randomization setup for the randomized Euler scheme: an i.i.d. `μ`-distributed array
`(ξArr k j)` independent of the entire driving filtration `⨆ t, ℱ t`. -/
structure RandomizationSetup {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (μ : Measure τ)
    (ξArr : ℕ → ℕ → Ω → τ) : Prop where
  /-- Each random sample `ξArr k j` is measurable. -/
  measurable : ∀ k j, Measurable (ξArr k j)
  /-- Each random sample `ξArr k j` has distribution `μ`. -/
  map_eq : ∀ k j, P.map (ξArr k j) = μ
  /-- The full array `(ξArr k j)_{k, j}` is mutually independent. -/
  iIndepFun : iIndepFun (fun p : ℕ × ℕ ↦ ξArr p.1 p.2) P
  /-- The randomization `σ`-algebra is independent of `⨆ t, ℱ t`. -/
  indep_filtration :
    Indep (⨆ p : ℕ × ℕ, MeasurableSpace.comap (ξArr p.1 p.2) inferInstance) (⨆ t : ℝ≥0, ℱ t) P

/-- The randomization `σ`-algebra is bounded by the ambient `σ`-algebra `mΩ`. -/
theorem randomizationSigma_le {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {ξArr : ℕ → ℕ → Ω → τ} (hξ : ∀ k j, Measurable (ξArr k j)) :
    randomizationSigma ξArr ≤ mΩ :=
  iSup_le fun p ↦ (hξ p.1 p.2).comap_le

/-- The enlarged filtration `ℱ_t ⊔ σ(ξArr)` obtained by adjoining the randomization array to `ℱ`. -/
def enlargedFiltration {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    (ℱ : Filtration ℝ≥0 mΩ) (ξArr : ℕ → ℕ → Ω → τ)
    (hξ : ∀ k j, Measurable (ξArr k j)) : Filtration ℝ≥0 mΩ where
  seq t := ℱ t ⊔ randomizationSigma ξArr
  mono' _ _ hst := sup_le_sup_right (ℱ.mono hst) _
  le' t := sup_le (ℱ.le t) (randomizationSigma_le hξ)

/-- Evaluation formula for `enlargedFiltration`. -/
@[simp]
theorem enlargedFiltration_apply {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    (ℱ : Filtration ℝ≥0 mΩ) (ξArr : ℕ → ℕ → Ω → τ)
    (hξ : ∀ k j, Measurable (ξArr k j)) (t : ℝ≥0) :
    (enlargedFiltration ℱ ξArr hξ) t = ℱ t ⊔ randomizationSigma ξArr := by
  unfold enlargedFiltration
  rfl

/-- If `m₁` is independent of `m₂` and `m₃` is independent of `m₁ ⊔ m₂`, then `m₁` is independent
of `m₂ ⊔ m₃`. -/
theorem indep_sup_right_of_indep_of_indep_sup {Ω : Type*}
    {m₁ m₂ m₃ mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h₁₂ : Indep m₁ m₂ P) (h₃ : Indep m₃ (m₁ ⊔ m₂) P) :
    Indep m₁ (m₂ ⊔ m₃) P := by
  let p₁ : Set (Set Ω) := {s | MeasurableSet[m₁] s}
  let p₂ : Set (Set Ω) := {s | ∃ t₂ t₃, MeasurableSet[m₂] t₂ ∧ MeasurableSet[m₃] t₃ ∧ s = t₂ ∩ t₃}
  have hp₁ : IsPiSystem p₁ := fun _ hs _ ht _ ↦ hs.inter ht
  have hp₂ : IsPiSystem p₂ := by
    rintro _ ⟨a₂, a₃, ha₂, ha₃, rfl⟩ _ ⟨b₂, b₃, hb₂, hb₃, rfl⟩ _
    exact ⟨a₂ ∩ b₂, a₃ ∩ b₃, ha₂.inter hb₂, ha₃.inter hb₃,
      by ext ω; simp [and_left_comm, and_assoc]⟩
  have hgen₁ : m₁ = MeasurableSpace.generateFrom p₁ :=
    (@MeasurableSpace.generateFrom_measurableSet Ω m₁).symm
  have hgen₂ : m₂ ⊔ m₃ = MeasurableSpace.generateFrom p₂ := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro s hs
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨s, Set.univ, hs, MeasurableSet.univ, (Set.inter_univ s).symm⟩
    · intro s hs
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, s, MeasurableSet.univ, hs, (Set.univ_inter s).symm⟩
    · rintro _ ⟨t₂, t₃, ht₂, ht₃, rfl⟩
      exact (le_sup_left (a := m₂) (b := m₃) _ ht₂).inter (le_sup_right (a := m₂) (b := m₃) _ ht₃)
  have hsets : IndepSets p₁ p₂ P := by
    rw [IndepSets_iff]
    rintro s₁ _ hs₁ ⟨t₂, t₃, ht₂, ht₃, rfl⟩
    have h₁₂' : P (s₁ ∩ t₂) = P s₁ * P t₂ := (Indep_iff m₁ m₂ P).mp h₁₂ s₁ t₂ hs₁ ht₂
    have h12_meas : MeasurableSet[m₁ ⊔ m₂] (s₁ ∩ t₂) :=
      (le_sup_left (a := m₁) (b := m₂) _ hs₁).inter (le_sup_right (a := m₁) (b := m₂) _ ht₂)
    have h2_meas : MeasurableSet[m₁ ⊔ m₂] t₂ := le_sup_right (a := m₁) (b := m₂) _ ht₂
    have h₃s := (Indep_iff (m₁ ⊔ m₂) m₃ P).mp h₃.symm
    have h3_12 : P ((s₁ ∩ t₂) ∩ t₃) = P (s₁ ∩ t₂) * P t₃ := h₃s (s₁ ∩ t₂) t₃ h12_meas ht₃
    have h3_2 : P (t₂ ∩ t₃) = P t₂ * P t₃ := h₃s t₂ t₃ h2_meas ht₃
    calc
      P (s₁ ∩ (t₂ ∩ t₃)) = P ((s₁ ∩ t₂) ∩ t₃) := by rw [Set.inter_assoc]
      _ = P (s₁ ∩ t₂) * P t₃ := h3_12
      _ = (P s₁ * P t₂) * P t₃ := by rw [h₁₂']
      _ = P s₁ * (P t₂ * P t₃) := mul_assoc _ _ _
      _ = P s₁ * P (t₂ ∩ t₃) := by rw [h3_2]
  exact hsets.indep hm₁ (sup_le hm₂ hm₃) hp₁ hp₂ hgen₁ hgen₂

/-- Enlarging a filtration by an independent randomization array preserves
`IsFilteredIndepPreBrownian`. -/
theorem RandomizationSetup.isFilteredIndepPreBrownian_enlarged
    {ι Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ : Measure τ}
    {ξArr : ℕ → ℕ → Ω → τ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hSetup : RandomizationSetup ℱ P μ ξArr) :
    IsFilteredIndepPreBrownian (enlargedFiltration ℱ ξArr hSetup.measurable) W P := by
  have := hW.isProbabilityMeasure
  rw [isFilteredIndepPreBrownian_iff] at hW ⊢
  simp only [enlargedFiltration_apply]
  refine ⟨hW.1, hW.2.1, fun i t ↦ (hW.2.2.1 i t).mono le_sup_left le_rfl, fun s t hst ↦ ?_⟩
  refine ⟨(hW.2.2.2 hst).1, ?_⟩
  have hm₁_le_Ft :
      MeasurableSpace.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance ≤ ℱ t := by
    have hmeas : Measurable[ℱ t] (fun ω i ↦ W i t ω - W i s ω) :=
      (@measurable_pi_iff Ω ι (fun _ ↦ ℝ) (ℱ t) _ _).mpr fun i ↦
        (hW.2.2.1 i t).sub ((hW.2.2.1 i s).mono (ℱ.mono hst) le_rfl)
    exact @Measurable.comap_le Ω (ι → ℝ) (ℱ t) _ _ hmeas
  have hm₁₂_le :
      MeasurableSpace.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance ⊔ ℱ s ≤
        ⨆ u : ℝ≥0, ℱ u :=
    sup_le (hm₁_le_Ft.trans (le_iSup ℱ t)) (le_iSup ℱ s)
  have h₃ :
      Indep (randomizationSigma ξArr)
        (MeasurableSpace.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance ⊔ ℱ s) P := by
    have hind : Indep (randomizationSigma ξArr) (⨆ u : ℝ≥0, ℱ u) P := by
      rw [randomizationSigma_def]
      exact hSetup.indep_filtration
    exact indep_of_indep_of_le_right hind hm₁₂_le
  exact indep_sup_right_of_indep_of_indep_sup
    (hm₁_le_Ft.trans (ℱ.le t)) (ℱ.le s) (randomizationSigma_le hSetup.measurable)
    (hW.2.2.2 hst).2 h₃

/-- For each step `k`, the `k`-th batch of randomization variables `(ξArr k j)_j` is independent of
the driving filtration together with all earlier batches `(ξArr r j)_{r < k, j}`. -/
theorem RandomizationSetup.indep_batch_past
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure τ} {ξArr : ℕ → ℕ → Ω → τ}
    (hSetup : RandomizationSetup ℱ P μ ξArr) (k : ℕ) :
    Indep (⨆ j : ℕ, MeasurableSpace.comap (ξArr k j) inferInstance)
      ((⨆ t : ℝ≥0, ℱ t) ⊔
        (⨆ (r : ℕ) (_ : r < k) (j : ℕ), MeasurableSpace.comap (ξArr r j) inferInstance)) P := by
  let m : ℕ × ℕ → MeasurableSpace Ω := fun p ↦ MeasurableSpace.comap (ξArr p.1 p.2) inferInstance
  let S : Set (ℕ × ℕ) := {p | p.1 = k}
  let T : Set (ℕ × ℕ) := {p | p.1 < k}
  have hm_le : ∀ p : ℕ × ℕ, m p ≤ mΩ := fun p ↦ (hSetup.measurable p.1 p.2).comap_le
  have hm₁ : (⨆ j : ℕ, m (k, j)) ≤ mΩ := iSup_le fun j ↦ hm_le (k, j)
  have hm₂ : (⨆ (r : ℕ) (_ : r < k) (j : ℕ), m (r, j)) ≤ mΩ :=
    iSup_le fun r ↦ iSup_le fun _ ↦ iSup_le fun j ↦ hm_le (r, j)
  have hm₃ : (⨆ t : ℝ≥0, ℱ t) ≤ mΩ := iSup_le ℱ.le
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact (ne_of_lt hp2) hp1
  have hind_m : iIndep m P := hSetup.iIndepFun
  have hind_ST : Indep (⨆ p ∈ S, m p) (⨆ p ∈ T, m p) P :=
    indep_iSup_of_disjoint hm_le hind_m hdisj
  have hm₁_le_S : (⨆ j : ℕ, m (k, j)) ≤ ⨆ p ∈ S, m p :=
    iSup_le fun j ↦ le_iSup₂_of_le (k, j) (show (k, j) ∈ S from rfl) le_rfl
  have hm₂_le_T : (⨆ (r : ℕ) (_ : r < k) (j : ℕ), m (r, j)) ≤ ⨆ p ∈ T, m p :=
    iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun j ↦
      le_iSup₂_of_le (r, j) (show (r, j) ∈ T from hr) le_rfl
  have h₁₂ : Indep (⨆ j : ℕ, m (k, j)) (⨆ (r : ℕ) (_ : r < k) (j : ℕ), m (r, j)) P :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hind_ST hm₁_le_S) hm₂_le_T
  have hm₁₂_le : (⨆ j : ℕ, m (k, j)) ⊔ (⨆ (r : ℕ) (_ : r < k) (j : ℕ), m (r, j)) ≤ ⨆ p, m p :=
    sup_le (iSup_le fun j ↦ le_iSup m (k, j))
      (iSup_le fun r ↦ iSup_le fun _ ↦ iSup_le fun j ↦ le_iSup m (r, j))
  have h₃ :
      Indep (⨆ t : ℝ≥0, ℱ t)
        ((⨆ j : ℕ, m (k, j)) ⊔ (⨆ (r : ℕ) (_ : r < k) (j : ℕ), m (r, j))) P :=
    indep_of_indep_of_le_right hSetup.indep_filtration.symm hm₁₂_le
  have hres := indep_sup_right_of_indep_of_indep_sup hm₁ hm₂ hm₃ h₁₂ h₃
  rw [sup_comm] at hres
  exact hres

end RandomizationAndEnlargedFiltration

end Papers.arxiv_2405_20481

end
