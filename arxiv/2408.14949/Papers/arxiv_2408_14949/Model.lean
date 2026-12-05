module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Statistical Model, Minimax Learning Efficiency, and Positive-Risk Bounds

Formalizes the statistical experiment, bounded positive Lebesgue densities, i.i.d. product
measures, squared Hellinger loss, minimax risk, learning efficiency, and Le Cam positive-risk
bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_14949.intervalLebesgue`, `Papers.arxiv_2408_14949.BoundedDensity`,
  `Papers.arxiv_2408_14949.BoundedDensity.uniformZeroOne`,
  `Papers.arxiv_2408_14949.BoundedDensity.linearZeroOne`: reference measure, `[M⁻¹, M]`-bounded
  densities, and concrete witnesses on `[0, 1]`.
* `Papers.arxiv_2408_14949.BoundedDensity.toMeasure`,
  `Papers.arxiv_2408_14949.BoundedDensity.prodDensity`,
  `Papers.arxiv_2408_14949.BoundedDensity.iidMeasure`,
  `Papers.arxiv_2408_14949.BoundedDensity.iidMeasure_eq_withDensity`: induced probability
  measures and $t$-fold i.i.d. product measures.
* `Papers.arxiv_2408_14949.hellingerSqDensity`, `Papers.arxiv_2408_14949.hellingerDistDensity`,
  `Papers.arxiv_2408_14949.hellingerSq_toMeasure_eq`, `Papers.arxiv_2408_14949.l2DistDensity`:
  squared Hellinger loss, Hellinger pseudometric, $L^2$ distance, and metric/measurable instances.
* `Papers.arxiv_2408_14949.expectedHellingerRisk`, `Papers.arxiv_2408_14949.minimaxRiskSet`,
  `Papers.arxiv_2408_14949.minimaxRiskParam`, `Papers.arxiv_2408_14949.HasLearningEfficiency`,
  `Papers.arxiv_2408_14949.tendsto_zero_of_hasLearningEfficiency`,
  `Papers.arxiv_2408_14949.minimaxRiskSet_pos_of_two_distinct`: minimax risk, learning
  efficiency, and Le Cam positive-risk lower bound.

## Source correspondence

From Martin W. Cripps, *"The Asymptotic Cost of Complexity"*, `arXiv:2408.14949v1`:

* Section 3 (`\label{mn}`, lines 254–297): `intervalLebesgue`, `BoundedDensity`, `toMeasure`,
  `iidMeasure`, `hellingerSqDensity`, `hellingerDistDensity`, `hellingerSq_toMeasure_eq`.
* Equation `\eqref{mm}` (lines 303–307) & Definition 1 (lines 311–316): `expectedHellingerRisk`,
  `minimaxRiskSet`, `minimaxRiskParam`, `HasLearningEfficiency`,
  `hasLearningEfficiency_iff_isBoundedUnder`, `hasLearningEfficiency_iff_eventually_le`,
  `tendsto_zero_of_hasLearningEfficiency`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2408_14949

/-! ### Reference measure and bounded positive densities -/

section ReferenceMeasure

/-- The Lebesgue reference measure restricted to a compact interval `[a, b]`. -/
@[expose]
noncomputable def intervalLebesgue (a b : ℝ) : Measure (Set.Icc a b) :=
  Measure.comap Subtype.val volume

/-- Definitional unfolding of `intervalLebesgue`. -/
theorem intervalLebesgue_def (a b : ℝ) :
    intervalLebesgue a b = Measure.comap Subtype.val volume := rfl

/-- Total mass of `intervalLebesgue a b` on `Set.univ`. -/
theorem intervalLebesgue_univ (a b : ℝ) :
    intervalLebesgue a b Set.univ = ENNReal.ofReal (b - a) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc a b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [intervalLebesgue_def, hemb.comap_apply, image_univ, Subtype.range_coe, Real.volume_Icc]

/-- `intervalLebesgue a b` is a finite measure on `Set.Icc a b`. -/
instance isFiniteMeasure_intervalLebesgue (a b : ℝ) : IsFiniteMeasure (intervalLebesgue a b) :=
  ⟨by rw [intervalLebesgue_univ]; exact ENNReal.ofReal_lt_top⟩

/-- `intervalLebesgue 0 1` is a probability measure on `[0, 1]`. -/
instance isProbabilityMeasure_intervalLebesgue_zero_one :
    IsProbabilityMeasure (intervalLebesgue 0 1) :=
  ⟨by rw [intervalLebesgue_univ]; norm_num⟩

/-- Real total mass of `intervalLebesgue a b` on `[a, b]` when `a ≤ b`. -/
theorem intervalLebesgue_real_univ_of_le {a b : ℝ} (hab : a ≤ b) :
    (intervalLebesgue a b).real Set.univ = b - a := by
  rw [measureReal_def, intervalLebesgue_univ, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

end ReferenceMeasure

section BoundedDensityDef

/-- A measurable Lebesgue density on `[a, b]` taking values in the compact strictly positive
interval `[M⁻¹, M]` and integrating to `1` against `intervalLebesgue a b`. -/
@[ext]
structure BoundedDensity (a b M : ℝ) where
  /-- The underlying real-valued density function on `[a, b]`. -/
  toFun : Set.Icc a b → ℝ
  /-- Borel measurability of the density function. -/
  measurable_toFun : Measurable toFun
  /-- Uniform positive lower bound `M⁻¹ ≤ toFun x`. -/
  lower_bound : ∀ x : Set.Icc a b, M⁻¹ ≤ toFun x
  /-- Uniform upper bound `toFun x ≤ M`. -/
  upper_bound : ∀ x : Set.Icc a b, toFun x ≤ M
  /-- Normalization condition that the density integrates to `1` on `[a, b]`. -/
  integral_eq_one : ∫ x : Set.Icc a b, toFun x ∂(intervalLebesgue a b) = 1

instance {a b M : ℝ} : DFunLike (BoundedDensity a b M) (Set.Icc a b) (fun _ ↦ ℝ) where
  coe := BoundedDensity.toFun
  coe_injective p q h := by cases p; cases q; congr

/-- Coercion of a `BoundedDensity` constructor reduces to its underlying function. -/
@[simp]
theorem BoundedDensity.coe_mk {a b M : ℝ} (f : Set.Icc a b → ℝ)
    (hm : Measurable f) (hlo : ∀ x, M⁻¹ ≤ f x) (hhi : ∀ x, f x ≤ M)
    (hint : ∫ x, f x ∂(intervalLebesgue a b) = 1) (x : Set.Icc a b) :
    (⟨f, hm, hlo, hhi, hint⟩ : BoundedDensity a b M) x = f x := rfl

/-- Definitional equality between `BoundedDensity.toFun` and function coercion. -/
@[simp]
theorem BoundedDensity.toFun_eq_coe {a b M : ℝ} (p : BoundedDensity a b M) : p.toFun = p := rfl

/-- Lower bound `M⁻¹ ≤ p x` for coerced `BoundedDensity`. -/
theorem BoundedDensity.lower_bound_coe {a b M : ℝ} (p : BoundedDensity a b M)
    (x : Set.Icc a b) : M⁻¹ ≤ p x := p.lower_bound x

/-- Upper bound `p x ≤ M` for coerced `BoundedDensity`. -/
theorem BoundedDensity.upper_bound_coe {a b M : ℝ} (p : BoundedDensity a b M)
    (x : Set.Icc a b) : p x ≤ M := p.upper_bound x

/-- Unit integral of coerced `BoundedDensity`. -/
theorem BoundedDensity.integral_eq_one_coe {a b M : ℝ} (p : BoundedDensity a b M) :
    ∫ x : Set.Icc a b, p x ∂(intervalLebesgue a b) = 1 := p.integral_eq_one

/-- Integrability of any `BoundedDensity` with respect to `intervalLebesgue a b`. -/
theorem BoundedDensity.integrable {a b M : ℝ} (p : BoundedDensity a b M) :
    Integrable p (intervalLebesgue a b) := by
  refine (integrable_const (|M⁻¹| + |M|)).mono' p.measurable_toFun.aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_eq_abs, abs_le]
  have hlo : M⁻¹ ≤ p x := p.lower_bound_coe x; have hhi : p x ≤ M := p.upper_bound_coe x
  constructor <;> linarith [neg_abs_le (M⁻¹), le_abs_self M, abs_nonneg (M⁻¹), abs_nonneg M]

/-- Integrability of the square root of any `BoundedDensity` with respect to
`intervalLebesgue a b`. -/
theorem BoundedDensity.integrable_sqrt {a b M : ℝ} (p : BoundedDensity a b M) :
    Integrable (fun x ↦ Real.sqrt (p x)) (intervalLebesgue a b) := by
  refine (integrable_const (Real.sqrt (max M 0))).mono'
    p.measurable_toFun.sqrt.aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((p.upper_bound_coe x).trans (le_max_left M 0))

/-- If `a < b` and `BoundedDensity a b M` is inhabited, then `0 < M`. -/
theorem BoundedDensity.pos_M {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M) : 0 < M := by
  have hint_le : ∫ x, p x ∂(intervalLebesgue a b) ≤ ∫ _, M ∂(intervalLebesgue a b) :=
    integral_mono p.integrable (integrable_const M) p.upper_bound_coe
  rw [p.integral_eq_one_coe, integral_const, smul_eq_mul,
    intervalLebesgue_real_univ_of_le hab.le] at hint_le
  nlinarith [sub_pos.mpr hab]

/-- Any inhabited `BoundedDensity a b M` with `a < b` satisfies `1 ≤ M`. -/
theorem BoundedDensity.one_le_M {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M) :
    1 ≤ M := by
  have hM : 0 < M := p.pos_M hab
  have hsq : 1 ≤ M ^ 2 := by
    calc (1 : ℝ) = M * M⁻¹ := (mul_inv_cancel₀ hM.ne').symm
      _ ≤ M * M := mul_le_mul_of_nonneg_left
          ((p.lower_bound_coe ⟨a, left_mem_Icc.mpr hab.le⟩).trans
            (p.upper_bound_coe ⟨a, left_mem_Icc.mpr hab.le⟩)) hM.le
      _ = M ^ 2 := (sq M).symm
  nlinarith

/-- On `[0, 1]`, any inhabited `BoundedDensity 0 1 M` satisfies `1 ≤ M`. -/
theorem BoundedDensity.one_le_M_zero_one {M : ℝ} (p : BoundedDensity 0 1 M) : 1 ≤ M :=
  p.one_le_M zero_lt_one

/-- Every `BoundedDensity` on `[a, b]` with `a < b` is strictly positive everywhere. -/
theorem BoundedDensity.pos {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M)
    (x : Set.Icc a b) : 0 < p x :=
  lt_of_lt_of_le (inv_pos.mpr (p.pos_M hab)) (p.lower_bound_coe x)

/-- Every `BoundedDensity` on `[a, b]` with `a < b` is nonnegative everywhere. -/
theorem BoundedDensity.nonneg {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M)
    (x : Set.Icc a b) : 0 ≤ p x := (p.pos hab x).le

/-- The uniform density `p(x) = 1` on `[0, 1]` as a `BoundedDensity 0 1 M` for any `1 ≤ M`. -/
@[expose] noncomputable def BoundedDensity.uniformZeroOne {M : ℝ} (hM : 1 ≤ M) :
    BoundedDensity 0 1 M where
  toFun := fun _ ↦ 1; measurable_toFun := measurable_const
  lower_bound := fun _ ↦ inv_le_one_of_one_le₀ hM; upper_bound := fun _ ↦ hM
  integral_eq_one := by simp

/-- Evaluation of `BoundedDensity.uniformZeroOne`. -/
@[simp]
theorem BoundedDensity.uniformZeroOne_apply {M : ℝ} (hM : 1 ≤ M) (x : Set.Icc (0 : ℝ) 1) :
    BoundedDensity.uniformZeroOne hM x = 1 := rfl

/-- The linear density `p(x) = 1/2 + x` on `[0, 1]` as a `BoundedDensity 0 1 M` for any `2 ≤ M`. -/
@[expose] noncomputable def BoundedDensity.linearZeroOne {M : ℝ} (hM : 2 ≤ M) :
    BoundedDensity 0 1 M where
  toFun := fun x ↦ 1 / 2 + (x : ℝ); measurable_toFun := measurable_const.add measurable_subtype_coe
  lower_bound := fun x ↦ by linarith [inv_anti₀ (by norm_num) hM, x.2.1]
  upper_bound := fun x ↦ by linarith [x.2.2]
  integral_eq_one := by
    rw [intervalLebesgue_def, integral_subtype_comap measurableSet_Icc (fun x : ℝ ↦ 1 / 2 + x),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 / 2 : ℝ)) (g := fun x : ℝ ↦ x)
        (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num

/-- Evaluation of `BoundedDensity.linearZeroOne`. -/
@[simp]
theorem BoundedDensity.linearZeroOne_apply {M : ℝ} (hM : 2 ≤ M) (x : Set.Icc (0 : ℝ) 1) :
    BoundedDensity.linearZeroOne hM x = 1 / 2 + (x : ℝ) := rfl

end BoundedDensityDef

/-! ### Induced probability measures and i.i.d. product measures -/

section ProductMeasures

/-- The probability measure on `[a, b]` induced by a `BoundedDensity` relative to
`intervalLebesgue a b`. -/
@[expose]
noncomputable def BoundedDensity.toMeasure {a b M : ℝ} (p : BoundedDensity a b M) :
    Measure (Set.Icc a b) :=
  (intervalLebesgue a b).withDensity (fun x ↦ ENNReal.ofReal (p x))

/-- Definitional unfolding of `BoundedDensity.toMeasure`. -/
theorem BoundedDensity.toMeasure_def {a b M : ℝ} (p : BoundedDensity a b M) :
    p.toMeasure = (intervalLebesgue a b).withDensity (fun x ↦ ENNReal.ofReal (p x)) := rfl

/-- `p.toMeasure` is always a finite measure. -/
instance isFiniteMeasure_toMeasure {a b M : ℝ} (p : BoundedDensity a b M) :
    IsFiniteMeasure p.toMeasure := by
  refine ⟨?_⟩; rw [BoundedDensity.toMeasure_def, withDensity_apply _ MeasurableSet.univ]
  calc ∫⁻ x in Set.univ, ENNReal.ofReal (p x) ∂(intervalLebesgue a b)
      ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal (max M 0) ∂(intervalLebesgue a b) :=
        setLIntegral_mono' MeasurableSet.univ fun x _ ↦
          ENNReal.ofReal_le_ofReal ((p.upper_bound_coe x).trans (le_max_left M 0))
    _ = ENNReal.ofReal (max M 0) * intervalLebesgue a b Set.univ := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- For `a < b`, `p.toMeasure` is a probability measure on `[a, b]`. -/
theorem isProbabilityMeasure_toMeasure {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M) :
    IsProbabilityMeasure p.toMeasure :=
  ⟨by rw [BoundedDensity.toMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal p.integrable (ae_of_all _ (p.nonneg hab)),
        p.integral_eq_one_coe, ENNReal.ofReal_one]⟩

instance instIsProbabilityMeasureToMeasure {a b M : ℝ} [Fact (a < b)]
    (p : BoundedDensity a b M) : IsProbabilityMeasure p.toMeasure :=
  isProbabilityMeasure_toMeasure Fact.out p

/-- The $t$-fold product density `xs ↦ ∏ k : Fin t, p (xs k)` on `[a, b]^t`. -/
@[expose]
noncomputable def BoundedDensity.prodDensity {a b M : ℝ} (p : BoundedDensity a b M) (t : ℕ)
    (xs : Fin t → Set.Icc a b) : ℝ :=
  ∏ k : Fin t, p (xs k)

/-- Definitional unfolding of `BoundedDensity.prodDensity`. -/
theorem BoundedDensity.prodDensity_def {a b M : ℝ} (p : BoundedDensity a b M) (t : ℕ)
    (xs : Fin t → Set.Icc a b) : p.prodDensity t xs = ∏ k : Fin t, p (xs k) := rfl

/-- The $t$-fold i.i.d. product probability measure on `Fin t → Set.Icc a b` induced by `p`. -/
@[expose]
noncomputable def BoundedDensity.iidMeasure {a b M : ℝ} (p : BoundedDensity a b M) (t : ℕ) :
    Measure (Fin t → Set.Icc a b) :=
  Measure.pi (fun _ : Fin t ↦ p.toMeasure)

/-- Definitional unfolding of `BoundedDensity.iidMeasure`. -/
theorem BoundedDensity.iidMeasure_def {a b M : ℝ} (p : BoundedDensity a b M) (t : ℕ) :
    p.iidMeasure t = Measure.pi (fun _ : Fin t ↦ p.toMeasure) := rfl

/-- For `a < b`, `p.iidMeasure t` is a probability measure on `Fin t → Set.Icc a b`. -/
theorem isProbabilityMeasure_iidMeasure {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M)
    (t : ℕ) : IsProbabilityMeasure (p.iidMeasure t) := by
  have : Fact (a < b) := ⟨hab⟩; rw [BoundedDensity.iidMeasure_def]; infer_instance

instance instIsProbabilityMeasureIidMeasure {a b M : ℝ} [Fact (a < b)]
    (p : BoundedDensity a b M) (t : ℕ) : IsProbabilityMeasure (p.iidMeasure t) :=
  isProbabilityMeasure_iidMeasure Fact.out p t

/-- Product of `withDensity` measures equals `withDensity` of the product density. -/
theorem pi_withDensity_eq_withDensity_prod {a b : ℝ} (h : Set.Icc a b → ℝ)
    (hpos : ∀ x, 0 ≤ h x) (hint : Integrable h (intervalLebesgue a b)) (t : ℕ) :
    Measure.pi (fun _ : Fin t ↦
        (intervalLebesgue a b).withDensity (fun x ↦ ENNReal.ofReal (h x))) =
      (Measure.pi (fun _ : Fin t ↦ intervalLebesgue a b)).withDensity
        (fun xs ↦ ENNReal.ofReal (∏ k : Fin t, h (xs k))) := by
  let ν₀ := intervalLebesgue a b
  have hμ₀_fin : IsFiniteMeasure (ν₀.withDensity (fun x ↦ ENNReal.ofReal (h x))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos)]
        exact ENNReal.ofReal_lt_top⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g : Fin t → Set.Icc a b → ℝ := fun k x ↦ (s k).indicator h x
  have hg_pos : ∀ k x, 0 ≤ g k x := fun k x ↦ indicator_nonneg (fun y _ ↦ hpos y) x
  have hg_int : ∀ k, Integrable (g k) ν₀ := fun k ↦ hint.indicator (hs k)
  have hprod_eq : (fun xs : Fin t → Set.Icc a b ↦
      (Set.univ.pi s).indicator (fun ys ↦ ENNReal.ofReal (∏ k : Fin t, h (ys k))) xs) =
      fun xs ↦ ENNReal.ofReal (∏ k : Fin t, g k (xs k)) := by
    ext xs; by_cases hxs : xs ∈ Set.univ.pi s
    · rw [indicator_of_mem hxs]; congr 1
      exact Finset.prod_congr rfl fun k _ ↦ by dsimp [g]; rw [indicator_of_mem (hxs k trivial)]
    · rw [indicator_of_notMem hxs]
      simp only [Set.mem_pi, mem_univ, forall_true_left, not_forall] at hxs
      obtain ⟨k₀, hk₀⟩ := hxs
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (indicator_of_notMem hk₀ h),
        ENNReal.ofReal_zero]
  rw [hprod_eq, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hg_int)
      (ae_of_all _ fun xs ↦ Finset.prod_nonneg fun k _ ↦ hg_pos k (xs k)),
    integral_fintype_prod_eq_prod g,
    ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ integral_nonneg (hg_pos k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hg_int k) (ae_of_all _ (hg_pos k)),
    withDensity_apply _ (hs k), ← lintegral_indicator (hs k)]
  exact lintegral_congr fun x ↦ by dsimp [g]; by_cases hx : x ∈ s k <;> simp [hx]

/-- The i.i.d. product measure `p.iidMeasure t` has density `p.prodDensity t` with respect to
the `t`-fold product of `intervalLebesgue a b`. -/
theorem BoundedDensity.iidMeasure_eq_withDensity {a b M : ℝ} (hab : a < b)
    (p : BoundedDensity a b M) (t : ℕ) :
    p.iidMeasure t =
      (Measure.pi (fun _ : Fin t ↦ intervalLebesgue a b)).withDensity
        (fun xs ↦ ENNReal.ofReal (p.prodDensity t xs)) :=
  pi_withDensity_eq_withDensity_prod p (p.nonneg hab) p.integrable t

end ProductMeasures

/-! ### Hellinger distance, squared Hellinger loss, and metric/measurable instances -/

section HellingerAndL2

/-- Squared Hellinger distance `h²(p, q) = ∫ (√p - √q)² dν` between two bounded densities. -/
@[expose]
noncomputable def hellingerSqDensity {a b M : ℝ} (p q : BoundedDensity a b M) : ℝ :=
  ∫ x : Set.Icc a b, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂(intervalLebesgue a b)

/-- Definitional unfolding of `hellingerSqDensity`. -/
theorem hellingerSqDensity_def {a b M : ℝ} (p q : BoundedDensity a b M) :
    hellingerSqDensity p q =
      ∫ x : Set.Icc a b, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂(intervalLebesgue a b) := rfl

/-- Hellinger distance `h(p, q) = √(h²(p, q))` between two bounded densities. -/
@[expose]
noncomputable def hellingerDistDensity {a b M : ℝ} (p q : BoundedDensity a b M) : ℝ :=
  Real.sqrt (hellingerSqDensity p q)

/-- Definitional unfolding of `hellingerDistDensity`. -/
theorem hellingerDistDensity_def {a b M : ℝ} (p q : BoundedDensity a b M) :
    hellingerDistDensity p q = Real.sqrt (hellingerSqDensity p q) := rfl

/-- Integrability of `√(p(x) q(x))` against `intervalLebesgue a b`. -/
theorem integrable_sqrt_mul_density {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    Integrable (fun x : Set.Icc a b ↦ Real.sqrt (p x * q x)) (intervalLebesgue a b) := by
  refine (integrable_const (max M 0)).mono'
    (p.measurable_toFun.mul q.measurable_toFun).sqrt.aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (p x * q x) ≤ Real.sqrt (max M 0 * max M 0) :=
        Real.sqrt_le_sqrt (mul_le_mul ((p.upper_bound_coe x).trans (le_max_left M 0))
          ((q.upper_bound_coe x).trans (le_max_left M 0)) (q.nonneg hab x) (le_max_right M 0))
    _ = max M 0 := Real.sqrt_mul_self (le_max_right M 0)

private lemma integrable_sq_sqrt_sub_density {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    Integrable (fun x : Set.Icc a b ↦ (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2)
      (intervalLebesgue a b) := by
  have heq : (fun x : Set.Icc a b ↦ (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) =
      fun x ↦ p x + q x - 2 * Real.sqrt (p x * q x) := by
    ext x; rw [sub_sq, Real.sq_sqrt (p.nonneg hab x), Real.sq_sqrt (q.nonneg hab x),
      Real.sqrt_mul (p.nonneg hab x)]; ring
  rw [heq]
  exact (p.integrable.add q.integrable).sub ((integrable_sqrt_mul_density hab p q).const_mul 2)

/-- Agreement between the measure-theoretic `InformationTheory.hellingerSq` of induced probability
measures and `hellingerSqDensity`. -/
theorem hellingerSq_toMeasure_eq {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M) :
    InformationTheory.hellingerSq p.toMeasure q.toMeasure = hellingerSqDensity p q := by
  let ν₀ := intervalLebesgue a b
  have hp_ac : p.toMeasure ≪ ν₀ := withDensity_absolutelyContinuous _ _
  have hq_ac : q.toMeasure ≪ ν₀ := withDensity_absolutelyContinuous _ _
  rw [InformationTheory.hellingerSq_eq_integral_of_ac hp_ac hq_ac, hellingerSqDensity_def]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ ν₀ p.measurable_toFun.ennreal_ofReal.aemeasurable,
    Measure.rnDeriv_withDensity₀ ν₀ q.measurable_toFun.ennreal_ofReal.aemeasurable] with x hpx hqx
  dsimp only [BoundedDensity.toMeasure]
  change (Real.sqrt ((ν₀.withDensity fun y ↦ ENNReal.ofReal (p.toFun y)).rnDeriv ν₀ x).toReal -
      Real.sqrt ((ν₀.withDensity fun y ↦ ENNReal.ofReal (q.toFun y)).rnDeriv ν₀ x).toReal) ^ 2 =
    (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2
  rw [hpx, hqx, BoundedDensity.toFun_eq_coe, BoundedDensity.toFun_eq_coe,
    ENNReal.toReal_ofReal (p.nonneg hab x), ENNReal.toReal_ofReal (q.nonneg hab x)]

/-- `hellingerSqDensity` is always nonnegative. -/
theorem hellingerSqDensity_nonneg {a b M : ℝ} (p q : BoundedDensity a b M) :
    0 ≤ hellingerSqDensity p q := integral_nonneg fun _ ↦ sq_nonneg _

/-- `hellingerSqDensity` from any density to itself is zero. -/
@[simp, grind =]
theorem hellingerSqDensity_self {a b M : ℝ} (p : BoundedDensity a b M) :
    hellingerSqDensity p p = 0 := by simp [hellingerSqDensity_def]

/-- Symmetry of `hellingerSqDensity`. -/
theorem hellingerSqDensity_comm {a b M : ℝ} (p q : BoundedDensity a b M) :
    hellingerSqDensity p q = hellingerSqDensity q p := by
  simp only [hellingerSqDensity_def]; congr 1 with x; ring

/-- Affinity identity `h²(p, q) = 2 - 2 ∫ √(p q) dν`. -/
theorem hellingerSqDensity_eq_two_sub {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M) :
    hellingerSqDensity p q =
      2 - 2 * ∫ x : Set.Icc a b, Real.sqrt (p x * q x) ∂(intervalLebesgue a b) := by
  have heq : (fun x : Set.Icc a b ↦ (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) =
      fun x ↦ p x + q x - 2 * Real.sqrt (p x * q x) := by
    ext x; rw [sub_sq, Real.sq_sqrt (p.nonneg hab x), Real.sq_sqrt (q.nonneg hab x),
      Real.sqrt_mul (p.nonneg hab x)]; ring
  rw [hellingerSqDensity_def, heq,
    integral_sub (f := fun x ↦ p x + q x) (g := fun x ↦ 2 * Real.sqrt (p x * q x))
      (p.integrable.add q.integrable) ((integrable_sqrt_mul_density hab p q).const_mul 2),
    integral_add (f := fun x ↦ p x) (g := fun x ↦ q x) p.integrable q.integrable,
    integral_const_mul, p.integral_eq_one_coe, q.integral_eq_one_coe]
  ring

/-- `hellingerSqDensity` between bounded densities on `[a, b]` (`a < b`) is at most `2`. -/
theorem hellingerSqDensity_le_two {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M) :
    hellingerSqDensity p q ≤ 2 := by
  rw [hellingerSqDensity_eq_two_sub hab p q]
  linarith [integral_nonneg (μ := intervalLebesgue a b) (f := fun x ↦ Real.sqrt (p x * q x))
    fun _ ↦ Real.sqrt_nonneg _]

/-- `hellingerSqDensity p q = 0` if and only if `p = q` almost everywhere with respect to
`intervalLebesgue a b`. -/
theorem hellingerSqDensity_eq_zero_iff_ae {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    hellingerSqDensity p q = 0 ↔ p =ᵐ[intervalLebesgue a b] q := by
  rw [hellingerSqDensity_def,
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_sq_sqrt_sub_density hab p q)]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero]
  exact Real.sqrt_inj (p.nonneg hab x) (q.nonneg hab x)

/-- Distinct continuous bounded densities on `[a, b]` (`a < b`) have strictly positive
`hellingerSqDensity`. -/
theorem hellingerSqDensity_pos_of_ne_of_continuous {a b M : ℝ} (hab : a < b)
    {p q : BoundedDensity a b M} (hp : Continuous p) (hq : Continuous q) (hne : p ≠ q) :
    0 < hellingerSqDensity p q := by
  refine lt_of_le_of_ne (hellingerSqDensity_nonneg p q) fun hzero ↦ ?_
  have hae : p =ᵐ[intervalLebesgue a b] q :=
    (hellingerSqDensity_eq_zero_iff_ae hab p q).mp hzero.symm
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Set.Icc a b, p x₀ ≠ q x₀ := by
    by_contra hall; push Not at hall; exact hne (DFunLike.ext p q hall)
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (isOpen_ne_fun hp hq)
  have hx₀V : (x₀ : ℝ) ∈ V := by have : x₀ ∈ Subtype.val ⁻¹' V := hV_eq.symm ▸ hx₀; exact this
  have hIoo_ne : (V ∩ Set.Ioo a b).Nonempty :=
    mem_closure_iff.mp (by rw [closure_Ioo hab.ne]; exact x₀.2) V hV_open hx₀V
  have hsub : V ∩ Set.Ioo a b ⊆ Subtype.val '' {x : Set.Icc a b | p x ≠ q x} := fun y hy ↦
    ⟨⟨y, Ioo_subset_Icc_self hy.2⟩, by
      change ⟨y, Ioo_subset_Icc_self hy.2⟩ ∈ {x : Set.Icc a b | p x ≠ q x}
      rw [← hV_eq]; exact hy.1, rfl⟩
  have hmeas_pos : 0 < intervalLebesgue a b {x : Set.Icc a b | p x ≠ q x} := by
    rw [intervalLebesgue_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    exact ((hV_open.inter isOpen_Ioo).measure_pos volume hIoo_ne).trans_le (measure_mono hsub)
  exact hmeas_pos.ne' (ae_iff.mp hae)

/-- `hellingerDistDensity` is always nonnegative. -/
theorem hellingerDistDensity_nonneg {a b M : ℝ} (p q : BoundedDensity a b M) :
    0 ≤ hellingerDistDensity p q := Real.sqrt_nonneg _

/-- `hellingerDistDensity` from any density to itself is zero. -/
@[simp, grind =]
theorem hellingerDistDensity_self {a b M : ℝ} (p : BoundedDensity a b M) :
    hellingerDistDensity p p = 0 := by simp [hellingerDistDensity_def]

/-- Symmetry of `hellingerDistDensity`. -/
theorem hellingerDistDensity_comm {a b M : ℝ} (p q : BoundedDensity a b M) :
    hellingerDistDensity p q = hellingerDistDensity q p := by
  simp [hellingerDistDensity_def, hellingerSqDensity_comm]

/-- Square of `hellingerDistDensity` equals `hellingerSqDensity`. -/
theorem hellingerDistDensity_sq {a b M : ℝ} (p q : BoundedDensity a b M) :
    hellingerDistDensity p q ^ 2 = hellingerSqDensity p q :=
  Real.sq_sqrt (hellingerSqDensity_nonneg p q)

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ; set B := ∫ x, g x ^ 2 ∂μ; set C := ∫ x, f x * g x ∂μ
  rcases (integral_nonneg fun _ ↦ sq_nonneg (g _)).eq_or_lt with hB_eq | hB_pos
  · have hg_ae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg2).mp
      hB_eq.symm
    have hC0 : C = 0 := by
      dsimp [C]; rw [integral_congr_ae (hg_ae.mono fun x hx ↦ show f x * g x = 0 by
        rw [sq_eq_zero_iff.mp hx, mul_zero])]; simp
    dsimp [B]; rw [hC0, ← hB_eq]; simp
  · have hquad_nonneg : 0 ≤ B ^ 2 * A - 2 * B * C * C + C ^ 2 * B := by
      have hquad_eq : (fun x ↦ (B * f x - C * g x) ^ 2) =
          fun x ↦ B ^ 2 * f x ^ 2 - 2 * B * C * (f x * g x) + C ^ 2 * g x ^ 2 := by ext x; ring
      calc 0 ≤ ∫ x, (B * f x - C * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        _ = B ^ 2 * A - 2 * B * C * C + C ^ 2 * B := by
          rw [hquad_eq, integral_add (f := fun x ↦ B ^ 2 * f x ^ 2 - 2 * B * C * (f x * g x))
              (g := fun x ↦ C ^ 2 * g x ^ 2) ((hf2.const_mul _).sub (hfg.const_mul _))
              (hg2.const_mul _),
            integral_sub (f := fun x ↦ B ^ 2 * f x ^ 2) (g := fun x ↦ 2 * B * C * (f x * g x))
              (hf2.const_mul _) (hfg.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
    linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ B * (A * B - C ^ 2)) hB_pos]

private lemma sqrt_integral_sq_sub_triangle {a b B : ℝ} (hB : 0 ≤ B)
    (u v w : Set.Icc a b → ℝ) (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (hu_bd : ∀ x, |u x| ≤ B) (hv_bd : ∀ x, |v x| ≤ B) (hw_bd : ∀ x, |w x| ≤ B) :
    Real.sqrt (∫ x, (u x - w x) ^ 2 ∂(intervalLebesgue a b)) ≤
      Real.sqrt (∫ x, (u x - v x) ^ 2 ∂(intervalLebesgue a b)) +
        Real.sqrt (∫ x, (v x - w x) ^ 2 ∂(intervalLebesgue a b)) := by
  let ν₀ := intervalLebesgue a b
  let f : Set.Icc a b → ℝ := fun x ↦ u x - v x; let g : Set.Icc a b → ℝ := fun x ↦ v x - w x
  have hsub_bd : ∀ (f₁ f₂ : Set.Icc a b → ℝ), (∀ x, |f₁ x| ≤ B) → (∀ x, |f₂ x| ≤ B) →
      ∀ x, |f₁ x - f₂ x| ≤ 2 * B := fun f₁ f₂ h₁ h₂ x ↦ by
    linarith [abs_sub (f₁ x) (f₂ x), h₁ x, h₂ x]
  have hf2 : Integrable (fun x ↦ f x ^ 2) ν₀ := (integrable_const ((2 * B) ^ 2)).mono'
    ((hu.sub hv).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsub_bd u v hu_bd hv_bd x) 2)
  have hg2 : Integrable (fun x ↦ g x ^ 2) ν₀ := (integrable_const ((2 * B) ^ 2)).mono'
    ((hv.sub hw).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsub_bd v w hv_bd hw_bd x) 2)
  have hfg : Integrable (fun x ↦ f x * g x) ν₀ := (integrable_const ((2 * B) * (2 * B))).mono'
    ((hu.sub hv).mul (hv.sub hw)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hsub_bd u v hu_bd hv_bd x) (hsub_bd v w hv_bd hw_bd x)
        (abs_nonneg _) (by positivity))
  set Sf := Real.sqrt (∫ x, f x ^ 2 ∂ν₀); set Sg := Real.sqrt (∫ x, g x ^ 2 ∂ν₀)
  have hSf : ∫ x, f x ^ 2 ∂ν₀ = Sf ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hSg : ∫ x, g x ^ 2 ∂ν₀ = Sg ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hcs_sqrt : ∫ x, f x * g x ∂ν₀ ≤ Sf * Sg := by
    calc ∫ x, f x * g x ∂ν₀ ≤ Real.sqrt ((∫ x, f x * g x ∂ν₀) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt ((∫ x, f x ^ 2 ∂ν₀) * (∫ x, g x ^ 2 ∂ν₀)) :=
          Real.sqrt_le_sqrt (sq_integral_mul_le ν₀ hf2 hg2 hfg)
      _ = Sf * Sg := Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [(by ext x; dsimp [f, g]; ring : (fun x : Set.Icc a b ↦ (u x - w x) ^ 2) =
    fun x ↦ f x ^ 2 + 2 * (f x * g x) + g x ^ 2)]
  change ∫ x, (f x ^ 2 + 2 * (f x * g x) + g x ^ 2) ∂ν₀ ≤ (Sf + Sg) ^ 2
  rw [integral_add (f := fun x ↦ f x ^ 2 + 2 * (f x * g x)) (g := fun x ↦ g x ^ 2)
      (hf2.add (hfg.const_mul 2)) hg2,
    integral_add (f := fun x ↦ f x ^ 2) (g := fun x ↦ 2 * (f x * g x)) hf2 (hfg.const_mul 2),
    integral_const_mul, hSf, hSg]; nlinarith

/-- Triangle inequality for `hellingerDistDensity`. -/
theorem hellingerDistDensity_triangle {a b M : ℝ} (p q r : BoundedDensity a b M) :
    hellingerDistDensity p r ≤ hellingerDistDensity p q + hellingerDistDensity q r := by
  have hbd : ∀ (d : BoundedDensity a b M) (x : Set.Icc a b),
      |Real.sqrt (d x)| ≤ Real.sqrt (max M 0) := fun d x ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((d.upper_bound_coe x).trans (le_max_left M 0))
  exact sqrt_integral_sq_sub_triangle (Real.sqrt_nonneg _) _ _ _
    p.measurable_toFun.sqrt q.measurable_toFun.sqrt r.measurable_toFun.sqrt (hbd p) (hbd q) (hbd r)

noncomputable instance {a b M : ℝ} : PseudoMetricSpace (BoundedDensity a b M) where
  dist := hellingerDistDensity; dist_self := hellingerDistDensity_self
  dist_comm := hellingerDistDensity_comm; dist_triangle := hellingerDistDensity_triangle

noncomputable instance {a b M : ℝ} : MeasurableSpace (BoundedDensity a b M) :=
  borel (BoundedDensity a b M)

instance {a b M : ℝ} : BorelSpace (BoundedDensity a b M) := ⟨rfl⟩

/-- $L^2(\nu)$ distance `‖p - q‖₂ = (∫ (p - q)² dν)^{1/2}` between two bounded densities. -/
@[expose]
noncomputable def l2DistDensity {a b M : ℝ} (p q : BoundedDensity a b M) : ℝ :=
  Real.sqrt (∫ x : Set.Icc a b, (p x - q x) ^ 2 ∂(intervalLebesgue a b))

/-- Definitional unfolding of `l2DistDensity`. -/
theorem l2DistDensity_def {a b M : ℝ} (p q : BoundedDensity a b M) :
    l2DistDensity p q =
      Real.sqrt (∫ x : Set.Icc a b, (p x - q x) ^ 2 ∂(intervalLebesgue a b)) := rfl

/-- `l2DistDensity` is always nonnegative. -/
theorem l2DistDensity_nonneg {a b M : ℝ} (p q : BoundedDensity a b M) :
    0 ≤ l2DistDensity p q := Real.sqrt_nonneg _

/-- `l2DistDensity` from any density to itself is zero. -/
@[simp, grind =]
theorem l2DistDensity_self {a b M : ℝ} (p : BoundedDensity a b M) :
    l2DistDensity p p = 0 := by simp [l2DistDensity_def]

/-- Symmetry of `l2DistDensity`. -/
theorem l2DistDensity_comm {a b M : ℝ} (p q : BoundedDensity a b M) :
    l2DistDensity p q = l2DistDensity q p := by
  simp only [l2DistDensity_def]; congr 2 with x; ring

/-- Triangle inequality for `l2DistDensity`. -/
theorem l2DistDensity_triangle {a b M : ℝ} (p q r : BoundedDensity a b M) :
    l2DistDensity p r ≤ l2DistDensity p q + l2DistDensity q r := by
  have hbd : ∀ (d : BoundedDensity a b M) (x : Set.Icc a b), |d x| ≤ |M⁻¹| + |M| := fun d x ↦ by
    rw [abs_le]
    have hlo : M⁻¹ ≤ d x := d.lower_bound_coe x
    have hhi : d x ≤ M := d.upper_bound_coe x
    constructor <;> linarith [neg_abs_le (M⁻¹), le_abs_self M, abs_nonneg (M⁻¹), abs_nonneg M]
  exact sqrt_integral_sq_sub_triangle (add_nonneg (abs_nonneg _) (abs_nonneg _))
    p q r p.measurable_toFun q.measurable_toFun r.measurable_toFun (hbd p) (hbd q) (hbd r)

/-- The concrete witness `BoundedDensity.linearZeroOne` is distinct from
`BoundedDensity.uniformZeroOne` and has strictly positive `hellingerSqDensity`. -/
theorem BoundedDensity.linearZeroOne_ne_and_hellingerSq_pos {M : ℝ} (hM : 2 ≤ M) :
    BoundedDensity.linearZeroOne hM ≠ BoundedDensity.uniformZeroOne (by linarith) ∧
      0 < hellingerSqDensity (BoundedDensity.uniformZeroOne (by linarith))
        (BoundedDensity.linearZeroOne hM) := by
  have hne : BoundedDensity.linearZeroOne hM ≠ BoundedDensity.uniformZeroOne (by linarith) := by
    intro heq; have h0 := DFunLike.congr_fun heq ⟨0, left_mem_Icc.mpr zero_le_one⟩
    simp [BoundedDensity.linearZeroOne, BoundedDensity.uniformZeroOne] at h0
  exact ⟨hne, hellingerSqDensity_pos_of_ne_of_continuous zero_lt_one
    continuous_const (continuous_const.add continuous_subtype_val) hne.symm⟩

end HellingerAndL2

/-! ### Minimax risk, learning efficiency, and finite-state Chernoff rates -/

section MinimaxRiskAndEfficiency

private lemma sInf_eq_zero_of_forall_eq_zero {S : Set ℝ} (h0 : ∀ r ∈ S, r = 0) : sInf S = 0 := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact le_antisymm (csInf_le ⟨0, fun r hr ↦ (h0 r hr).ge⟩ (h0 x hx ▸ hx))
      (Real.sInf_nonneg fun r hr ↦ (h0 r hr).ge)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Markov inequality for real-valued nonnegative integrable functions. -/
theorem probReal_mul_le_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Integrable g μ) (hg_nn : ∀ x, 0 ≤ g x)
    {S : Set α} (hS : MeasurableSet S) {c : ℝ} (hSc : ∀ x ∈ S, c ≤ g x) :
    c * μ.real S ≤ ∫ x, g x ∂μ := by
  have hind : ∀ x, S.indicator (fun _ ↦ c) x ≤ g x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hSc x hx
    · rw [indicator_of_notMem hx]; exact hg_nn x
  calc c * μ.real S = ∫ x, S.indicator (fun _ ↦ c) x ∂μ := by
        rw [integral_indicator hS, integral_const, smul_eq_mul, mul_comm,
          measureReal_def, measureReal_def, Measure.restrict_apply_univ]
    _ ≤ ∫ x, g x ∂μ := integral_mono ((integrable_const c).indicator hS) hg hind

/-- Expected squared Hellinger risk `E_p[h²(p, est(X^t))]` of an estimator `est` under `t`
i.i.d. observations drawn from `p`. -/
@[expose]
noncomputable def expectedHellingerRisk {a b M : ℝ} (p : BoundedDensity a b M) (t : ℕ)
    (est : (Fin t → Set.Icc a b) → BoundedDensity a b M) : ℝ :=
  ∫ xs : Fin t → Set.Icc a b, hellingerSqDensity p (est xs) ∂(p.iidMeasure t)

/-- Definitional unfolding of `expectedHellingerRisk`. -/
theorem expectedHellingerRisk_def {a b M : ℝ} (p : BoundedDensity a b M) (t : ℕ)
    (est : (Fin t → Set.Icc a b) → BoundedDensity a b M) :
    expectedHellingerRisk p t est =
      ∫ xs : Fin t → Set.Icc a b, hellingerSqDensity p (est xs) ∂(p.iidMeasure t) := rfl

/-- `expectedHellingerRisk` is always nonnegative. -/
theorem expectedHellingerRisk_nonneg {a b M : ℝ} (p : BoundedDensity a b M) (t : ℕ)
    (est : (Fin t → Set.Icc a b) → BoundedDensity a b M) :
    0 ≤ expectedHellingerRisk p t est :=
  integral_nonneg fun xs ↦ hellingerSqDensity_nonneg p (est xs)

/-- For `a < b`, `expectedHellingerRisk` is at most `2`. -/
theorem expectedHellingerRisk_le_two {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M) (t : ℕ)
    (est : (Fin t → Set.Icc a b) → BoundedDensity a b M) :
    expectedHellingerRisk p t est ≤ 2 := by
  have : Fact (a < b) := ⟨hab⟩; rw [expectedHellingerRisk_def]
  refine (Real.le_norm_self _).trans ?_
  calc ‖∫ xs : Fin t → Set.Icc a b, hellingerSqDensity p (est xs) ∂(p.iidMeasure t)‖
      ≤ 2 * (p.iidMeasure t).real Set.univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun xs ↦ by
          rw [Real.norm_of_nonneg (hellingerSqDensity_nonneg p (est xs))]
          exact hellingerSqDensity_le_two hab p (est xs))
    _ = 2 := by rw [probReal_univ, mul_one]

/-- Integrability of composed squared Hellinger loss against any finite measure. -/
theorem integrable_hellingerSq_comp {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M)
    {t : ℕ} (μ : Measure (Fin t → Set.Icc a b)) [IsFiniteMeasure μ]
    {est : (Fin t → Set.Icc a b) → BoundedDensity a b M} (hest : Measurable est) :
    Integrable (fun xs ↦ hellingerSqDensity p (est xs)) μ := by
  refine (integrable_const (2 : ℝ)).mono' ?_ ?_
  · have hsq_meas : Measurable (fun r : BoundedDensity a b M ↦ hellingerSqDensity p r) := by
      have heq : (fun r : BoundedDensity a b M ↦ hellingerSqDensity p r) =
          fun r ↦ dist r p ^ 2 := by
        ext r; rw [hellingerSqDensity_comm p r]; exact (hellingerDistDensity_sq r p).symm
      rw [heq]; exact ((continuous_id.dist continuous_const).measurable).pow_const 2
    exact (hsq_meas.comp hest).aestronglyMeasurable
  · filter_upwards with xs; rw [Real.norm_of_nonneg (hellingerSqDensity_nonneg p (est xs))]
    exact hellingerSqDensity_le_two hab p (est xs)

/-- Nonparametric minimax squared Hellinger risk over a subset `P` of bounded densities. -/
@[expose]
noncomputable def minimaxRiskSet {a b M : ℝ} (P : Set (BoundedDensity a b M)) (t : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ est : (Fin t → Set.Icc a b) → BoundedDensity a b M,
    Measurable est ∧ (∀ xs, est xs ∈ P) ∧
      r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)}

/-- Definitional unfolding of `minimaxRiskSet`. -/
theorem minimaxRiskSet_def {a b M : ℝ} (P : Set (BoundedDensity a b M)) (t : ℕ) :
    minimaxRiskSet P t =
      sInf {r : ℝ | ∃ est : (Fin t → Set.Icc a b) → BoundedDensity a b M,
        Measurable est ∧ (∀ xs, est xs ∈ P) ∧
          r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)} := rfl

/-- Parametric minimax squared Hellinger risk for a family `p : Θ → BoundedDensity a b M`. -/
@[expose]
noncomputable def minimaxRiskParam {a b M : ℝ} {Θ : Type*} [MeasurableSpace Θ]
    (p : Θ → BoundedDensity a b M) (t : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ θhat : (Fin t → Set.Icc a b) → Θ,
    Measurable θhat ∧
      r = sSup (Set.range fun θ ↦ expectedHellingerRisk (p θ) t (fun xs ↦ p (θhat xs)))}

/-- Definitional unfolding of `minimaxRiskParam`. -/
theorem minimaxRiskParam_def {a b M : ℝ} {Θ : Type*} [MeasurableSpace Θ]
    (p : Θ → BoundedDensity a b M) (t : ℕ) :
    minimaxRiskParam p t =
      sInf {r : ℝ | ∃ θhat : (Fin t → Set.Icc a b) → Θ,
        Measurable θhat ∧
          r = sSup (Set.range fun θ ↦
            expectedHellingerRisk (p θ) t (fun xs ↦ p (θhat xs)))} := rfl

/-- `minimaxRiskSet` is always nonnegative. -/
theorem minimaxRiskSet_nonneg {a b M : ℝ} (P : Set (BoundedDensity a b M)) (t : ℕ) :
    0 ≤ minimaxRiskSet P t := by
  rw [minimaxRiskSet_def]; refine Real.sInf_nonneg fun r hr ↦ ?_
  obtain ⟨est, _, _, rfl⟩ := hr; refine Real.sSup_nonneg fun y hy ↦ ?_
  obtain ⟨q, _, rfl⟩ := hy; exact expectedHellingerRisk_nonneg q t est

/-- `minimaxRiskParam` is always nonnegative. -/
theorem minimaxRiskParam_nonneg {a b M : ℝ} {Θ : Type*} [MeasurableSpace Θ]
    (p : Θ → BoundedDensity a b M) (t : ℕ) :
    0 ≤ minimaxRiskParam p t := by
  rw [minimaxRiskParam_def]; refine Real.sInf_nonneg fun r hr ↦ ?_
  obtain ⟨θhat, _, rfl⟩ := hr; refine Real.sSup_nonneg fun y hy ↦ ?_
  obtain ⟨θ, rfl⟩ := hy; exact expectedHellingerRisk_nonneg (p θ) t (fun xs ↦ p (θhat xs))

/-- For any measurable parameterization `p : Θ → BoundedDensity a b M`, the nonparametric minimax
risk over `Set.range p` is bounded above by the parametric minimax risk `minimaxRiskParam p t`. -/
theorem minimaxRiskSet_range_le_minimaxRiskParam {a b M : ℝ} {Θ : Type*} [MeasurableSpace Θ]
    {p : Θ → BoundedDensity a b M} (hp : Measurable p) (t : ℕ) :
    minimaxRiskSet (Set.range p) t ≤ minimaxRiskParam p t := by
  by_cases hΘ : Nonempty Θ
  · obtain ⟨θ₀⟩ := hΘ; rw [minimaxRiskSet_def, minimaxRiskParam_def]
    refine csInf_le_csInf ⟨0, fun r hr ↦ ?_⟩
      ⟨_, fun _ ↦ θ₀, measurable_const, rfl⟩ fun r ⟨θhat, hθhat, hr⟩ ↦ ?_
    · obtain ⟨est, _, _, rfl⟩ := hr; refine Real.sSup_nonneg fun y hy ↦ ?_
      obtain ⟨q, _, rfl⟩ := hy; exact expectedHellingerRisk_nonneg q t est
    · refine ⟨fun xs ↦ p (θhat xs), hp.comp hθhat, fun xs ↦ ⟨θhat xs, rfl⟩, hr.trans ?_⟩
      congr 1; ext y; simp only [mem_image, mem_range, exists_exists_eq_and]
  · have hemp : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have h1 : sInf {r : ℝ | ∃ est : (Fin t → Set.Icc a b) → BoundedDensity a b M,
        Measurable est ∧ (∀ xs, est xs ∈ (∅ : Set (BoundedDensity a b M))) ∧
          r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' ∅)} = 0 :=
      sInf_eq_zero_of_forall_eq_zero fun r ⟨_, _, _, hr⟩ ↦ hr ▸ by simp
    have h2 : sInf {r : ℝ | ∃ θhat : (Fin t → Set.Icc a b) → Θ,
        Measurable θhat ∧
          r = sSup (Set.range fun θ ↦ expectedHellingerRisk (p θ) t (fun xs ↦ p (θhat xs)))} = 0 :=
      sInf_eq_zero_of_forall_eq_zero fun r ⟨_, _, hr⟩ ↦ hr ▸ by simp [Set.range_eq_empty]
    rw [Set.range_eq_empty p, minimaxRiskSet_def, minimaxRiskParam_def, h1, h2]

/-- The parametric minimax risk on the subtype `P` coincides with `minimaxRiskSet P t`. -/
theorem minimaxRiskParam_subtype_eq_minimaxRiskSet {a b M : ℝ}
    (P : Set (BoundedDensity a b M)) (t : ℕ) :
    minimaxRiskParam (Subtype.val : P → BoundedDensity a b M) t = minimaxRiskSet P t := by
  refine le_antisymm ?_ ?_
  · by_cases hP : P.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hP; rw [minimaxRiskParam_def, minimaxRiskSet_def]
      refine csInf_le_csInf ⟨0, fun r hr ↦ ?_⟩
        ⟨_, fun _ ↦ p₀, measurable_const, fun _ ↦ hp₀, rfl⟩ fun r ⟨est, hest, hmem, hr⟩ ↦ ?_
      · obtain ⟨θhat, _, rfl⟩ := hr; refine Real.sSup_nonneg fun y hy ↦ ?_
        obtain ⟨θ, rfl⟩ := hy; exact expectedHellingerRisk_nonneg θ.1 t _
      · refine ⟨fun xs ↦ ⟨est xs, hmem xs⟩, hest.subtype_mk, hr.trans ?_⟩
        congr 1; ext y; simp only [mem_range, Subtype.exists, exists_prop, mem_image]
    · have hemp : IsEmpty P := Subtype.isEmpty_of_false fun x hx ↦ hP ⟨x, hx⟩
      have hP0 : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hP
      have h1 : sInf {r : ℝ | ∃ θhat : (Fin t → Set.Icc a b) →
            (∅ : Set (BoundedDensity a b M)),
          Measurable θhat ∧
            r = sSup (Set.range fun θ : (∅ : Set (BoundedDensity a b M)) ↦
              expectedHellingerRisk θ.1 t (fun xs ↦ (θhat xs).1))} = 0 :=
        sInf_eq_zero_of_forall_eq_zero fun r ⟨_, _, hr⟩ ↦ hr ▸ by simp [Set.range_eq_empty]
      have h2 : sInf {r : ℝ | ∃ est : (Fin t → Set.Icc a b) → BoundedDensity a b M,
          Measurable est ∧ (∀ xs, est xs ∈ (∅ : Set (BoundedDensity a b M))) ∧
            r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' ∅)} = 0 :=
        sInf_eq_zero_of_forall_eq_zero fun r ⟨_, _, _, hr⟩ ↦ hr ▸ by simp
      subst hP0; rw [minimaxRiskParam_def, minimaxRiskSet_def, h1, h2]
  · have hrange : Set.range (Subtype.val : P → BoundedDensity a b M) = P := Subtype.range_val
    simpa only [hrange] using minimaxRiskSet_range_le_minimaxRiskParam
      (measurable_subtype_coe : Measurable (Subtype.val : P → BoundedDensity a b M)) t

/-- A statistical model with minimax risk sequence `C : ℕ → ℝ` has learning efficiency
`r : ℕ → ℝ` if `r` is eventually strictly positive, `r t → 0` as `t → ∞`, and
`limsup_{t → ∞} (C t / r t) < ∞` (Definition 1). -/
@[expose]
def HasLearningEfficiency (C r : ℕ → ℝ) : Prop :=
  Filter.Tendsto r Filter.atTop (nhds 0) ∧
    (∀ᶠ t in Filter.atTop, 0 < r t) ∧
    Filter.limsup (fun t ↦ ENNReal.ofReal (C t / r t)) Filter.atTop < ⊤

/-- Definitional unfolding of `HasLearningEfficiency`. -/
theorem hasLearningEfficiency_def (C r : ℕ → ℝ) :
    HasLearningEfficiency C r =
      (Filter.Tendsto r Filter.atTop (nhds 0) ∧
        (∀ᶠ t in Filter.atTop, 0 < r t) ∧
        Filter.limsup (fun t ↦ ENNReal.ofReal (C t / r t)) Filter.atTop < ⊤) := rfl

private lemma limsup_ofReal_lt_top_iff (f : ℕ → ℝ) :
    Filter.limsup (fun t ↦ ENNReal.ofReal (f t)) Filter.atTop < ⊤ ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in Filter.atTop, f t ≤ M := by
  constructor
  · intro hlt
    have hev := eventually_lt_of_limsup_lt (ENNReal.lt_add_right hlt.ne one_ne_zero)
    set M := (Filter.limsup (fun t ↦ ENNReal.ofReal (f t)) Filter.atTop + 1).toReal
    have hM_ne_top : Filter.limsup (fun t ↦ ENNReal.ofReal (f t)) Filter.atTop + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hlt.ne, ENNReal.one_ne_top⟩
    refine ⟨M, ENNReal.toReal_nonneg, hev.mono fun t ht ↦ ?_⟩
    have hle : ENNReal.ofReal (f t) ≤ ENNReal.ofReal M := by
      rw [ENNReal.ofReal_toReal hM_ne_top]; exact ht.le
    by_cases hft : 0 ≤ f t
    · exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    · linarith [ENNReal.toReal_nonneg
        (a := Filter.limsup (fun t ↦ ENNReal.ofReal (f t)) Filter.atTop + 1)]
  · rintro ⟨M, _, hM⟩
    have hle : Filter.limsup (fun t ↦ ENNReal.ofReal (f t)) Filter.atTop ≤ ENNReal.ofReal M := by
      rw [Filter.limsup_le_iff]
      exact fun c hc ↦ hM.mono fun t ht ↦ (ENNReal.ofReal_le_ofReal ht).trans_lt hc
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Characterization of `HasLearningEfficiency` in terms of `Filter.IsBoundedUnder`. -/
theorem hasLearningEfficiency_iff_isBoundedUnder (C r : ℕ → ℝ) :
    HasLearningEfficiency C r ↔
      Filter.Tendsto r Filter.atTop (nhds 0) ∧
        (∀ᶠ t in Filter.atTop, 0 < r t) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ C t / r t) := by
  rw [hasLearningEfficiency_def, limsup_ofReal_lt_top_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  exact ⟨max b 0, le_max_right b 0, hb.mono fun t ht ↦ ht.trans (le_max_left b 0)⟩

/-- Characterization of `HasLearningEfficiency` in terms of an eventual nonnegative upper bound
on `C t / r t`. -/
theorem hasLearningEfficiency_iff_eventually_le (C r : ℕ → ℝ) :
    HasLearningEfficiency C r ↔
      Filter.Tendsto r Filter.atTop (nhds 0) ∧
        (∀ᶠ t in Filter.atTop, 0 < r t) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in Filter.atTop, C t / r t ≤ M := by
  rw [hasLearningEfficiency_def, limsup_ofReal_lt_top_iff]

/-- Any eventually nonnegative risk sequence `C` with learning efficiency `r` converges to `0`
as `t → ∞`. -/
theorem tendsto_zero_of_hasLearningEfficiency {C r : ℕ → ℝ}
    (hC : ∀ᶠ t in Filter.atTop, 0 ≤ C t) (heff : HasLearningEfficiency C r) :
    Filter.Tendsto C Filter.atTop (nhds 0) := by
  obtain ⟨hr_tend, hr_pos, M, _, hle⟩ := (hasLearningEfficiency_iff_eventually_le C r).mp heff
  have hupper : ∀ᶠ t in Filter.atTop, C t ≤ M * r t :=
    (hr_pos.and hle).mono fun t ⟨hrt, ht⟩ ↦ (div_le_iff₀ hrt).mp ht
  have hlim : Filter.Tendsto (fun t ↦ M * r t) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hr_tend.const_mul M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hC hupper

/-- Finiteness of Kullback–Leibler divergence between bounded positive densities. -/
theorem klDiv_toMeasure_ne_top {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    InformationTheory.klDiv q.toMeasure p.toMeasure ≠ ∞ := by
  let ν₀ := intervalLebesgue a b; have hM : 0 < M := p.pos_M hab
  have hp_ac_ν : p.toMeasure ≪ ν₀ := withDensity_absolutelyContinuous _ _
  have hle : q.toMeasure ≤ ENNReal.ofReal (M ^ 2) • p.toMeasure := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, BoundedDensity.toMeasure_def, BoundedDensity.toMeasure_def,
      withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul (ENNReal.ofReal (M ^ 2)) (f := fun x ↦ ENNReal.ofReal (p x))
        p.measurable_toFun.ennreal_ofReal]
    refine setLIntegral_mono' hs fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg M)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : M⁻¹ ≤ p x := p.lower_bound_coe x
    have h3 : M = M ^ 2 * M⁻¹ := by field_simp [hM.ne']
    linarith [q.upper_bound_coe x, mul_le_mul_of_nonneg_left h2 (sq_nonneg M)]
  have hac : q.toMeasure ≪ p.toMeasure := Measure.AbsolutelyContinuous.mk fun s hs hp0 ↦
    nonpos_iff_eq_zero.mp ((Measure.le_iff.mp hle s hs).trans_eq (by simp [hp0]))
  have hrn_right := Measure.rnDeriv_withDensity_right q.toMeasure ν₀
    p.measurable_toFun.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (p.pos hab x)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn_left := Measure.rnDeriv_withDensity₀ ν₀ q.measurable_toFun.ennreal_ofReal.aemeasurable
  have hrn_ae : q.toMeasure.rnDeriv p.toMeasure =ᵐ[p.toMeasure]
      fun x ↦ ENNReal.ofReal (q x / p x) := by
    refine hp_ac_ν.ae_le ?_
    filter_upwards [hrn_right, hrn_left] with x hx1 hx2
    change q.toMeasure.rnDeriv (ν₀.withDensity fun y ↦ ENNReal.ofReal (p.toFun y)) x = _
    rw [hx1]
    change (ENNReal.ofReal (p.toFun x))⁻¹ *
      ((ν₀.withDensity fun y ↦ ENNReal.ofReal (q.toFun y)).rnDeriv ν₀ x) = _
    rw [hx2]; simp only [BoundedDensity.toFun_eq_coe]
    rw [← ENNReal.ofReal_inv_of_pos (p.pos hab x),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (p.nonneg hab x)), div_eq_inv_mul]
  have : Fact (a < b) := ⟨hab⟩
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (M ^ 2 + 1) ^ 2)) ?_
  calc
    ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (q.toMeasure.rnDeriv p.toMeasure x).toReal)
        ∂p.toMeasure
      ≤ ∫⁻ _, ENNReal.ofReal ((M ^ 2 + 1) ^ 2) ∂p.toMeasure := by
        refine lintegral_mono_ae (hrn_ae.mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
        rw [hx, ENNReal.toReal_ofReal (div_nonneg (q.nonneg hab x) (p.nonneg hab x))]
        set u := q x / p x
        have hu_nn : 0 ≤ u := div_nonneg (q.nonneg hab x) (p.nonneg hab x)
        have hu_le : u ≤ M ^ 2 := by
          calc q x / p x ≤ M / M⁻¹ :=
                div_le_div₀ hM.le (q.upper_bound_coe x) (inv_pos.mpr hM) (p.lower_bound_coe x)
            _ = M ^ 2 := by field_simp [hM.ne']
        have hkl_le : InformationTheory.klFun u ≤ (u - 1) ^ 2 := by
          rw [InformationTheory.klFun_apply]
          rcases hu_nn.eq_or_lt with hu0 | hu_pos
          · rw [← hu0]; norm_num
          · nlinarith [Real.log_le_sub_one_of_pos hu_pos]
        nlinarith
    _ = ENNReal.ofReal ((M ^ 2 + 1) ^ 2) := by simp

/-- Markov inequality bounding the tail probability `P[h(est(X^t), p) ≥ s]` by
`expectedHellingerRisk p t est / s^2`. -/
theorem markov_hellingerSq_event {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M)
    (t : ℕ) (est : (Fin t → Set.Icc a b) → BoundedDensity a b M) (hest : Measurable est)
    {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 * (p.iidMeasure t).real {xs | s ≤ dist (est xs) p} ≤
      expectedHellingerRisk p t est := by
  have : Fact (a < b) := ⟨hab⟩
  have hE : MeasurableSet {xs : Fin t → Set.Icc a b | s ≤ dist (est xs) p} :=
    measurableSet_le measurable_const ((continuous_id.dist continuous_const).measurable.comp hest)
  refine probReal_mul_le_integral (p.iidMeasure t)
    (integrable_hellingerSq_comp hab p (p.iidMeasure t) hest)
    (fun xs ↦ hellingerSqDensity_nonneg p (est xs)) hE fun xs hxs ↦ ?_
  rw [hellingerSqDensity_comm p (est xs), ← hellingerDistDensity_sq (est xs) p]
  exact pow_le_pow_left₀ hs hxs 2

private lemma leCam_two_point_expectedHellingerRisk_lower_bound {a b M : ℝ} (hab : a < b)
    (p₁ p₂ : BoundedDensity a b M) (t : ℕ)
    (est : (Fin t → Set.Icc a b) → BoundedDensity a b M) (hest : Measurable est) :
    (hellingerSqDensity p₁ p₂ / 4) *
        ((1 / 4 : ℝ) *
          Real.exp (-(t : ℝ) * (InformationTheory.klDiv p₂.toMeasure p₁.toMeasure).toReal)) ≤
      max (expectedHellingerRisk p₁ t est) (expectedHellingerRisk p₂ t est) := by
  have : Fact (a < b) := ⟨hab⟩
  let s : ℝ := dist p₁ p₂ / 2
  have hs : 0 ≤ s := div_nonneg dist_nonneg (by norm_num)
  have hsep : 2 * s ≤ dist p₁ p₂ := by dsimp [s]; linarith
  have hmeas : MeasurableSet {xs : Fin t → Set.Icc a b | s ≤ dist (est xs) p₁} :=
    measurableSet_le measurable_const ((continuous_id.dist continuous_const).measurable.comp hest)
  have hfin : InformationTheory.klDiv (p₂.iidMeasure t) (p₁.iidMeasure t) ≠ ∞ := by
    rw [BoundedDensity.iidMeasure_def, BoundedDensity.iidMeasure_def]
    exact InformationTheory.klDiv_pi_const_ne_top (klDiv_toMeasure_ne_top hab p₁ p₂)
  have hbh := ProbabilityTheory.two_hypotheses_bretagnolleHuber_lower_bound
    (p₁.iidMeasure t) (p₂.iidMeasure t) hsep hfin est hmeas
  rw [BoundedDensity.iidMeasure_def, BoundedDensity.iidMeasure_def,
    InformationTheory.toReal_klDiv_pi_fin_const p₂.toMeasure p₁.toMeasure t] at hbh
  have hs_sq : s ^ 2 = hellingerSqDensity p₁ p₂ / 4 := by
    dsimp [s]; change (hellingerDistDensity p₁ p₂ / 2) ^ 2 = hellingerSqDensity p₁ p₂ / 4
    rw [div_pow, hellingerDistDensity_sq]; norm_num
  have hmax : s ^ 2 * max ((p₁.iidMeasure t).real {xs | s ≤ dist (est xs) p₁})
      ((p₂.iidMeasure t).real {xs | s ≤ dist (est xs) p₂}) ≤
      max (expectedHellingerRisk p₁ t est) (expectedHellingerRisk p₂ t est) := by
    rcases le_total ((p₁.iidMeasure t).real {xs | s ≤ dist (est xs) p₁})
      ((p₂.iidMeasure t).real {xs | s ≤ dist (est xs) p₂}) with h12 | h21
    · rw [max_eq_right h12]
      exact (markov_hellingerSq_event hab p₂ t est hest hs).trans (le_max_right _ _)
    · rw [max_eq_left h21]
      exact (markov_hellingerSq_event hab p₁ t est hest hs).trans (le_max_left _ _)
  calc
    (hellingerSqDensity p₁ p₂ / 4) *
        ((1 / 4 : ℝ) *
          Real.exp (-(t : ℝ) * (InformationTheory.klDiv p₂.toMeasure p₁.toMeasure).toReal))
      = s ^ 2 * ((1 / 4 : ℝ) *
          Real.exp (-((t : ℝ) * (InformationTheory.klDiv p₂.toMeasure p₁.toMeasure).toReal))) := by
        rw [hs_sq, neg_mul]
    _ ≤ s ^ 2 * max ((p₁.iidMeasure t).real {xs | s ≤ dist (est xs) p₁})
          ((p₂.iidMeasure t).real {xs | s ≤ dist (est xs) p₂}) :=
        mul_le_mul_of_nonneg_left hbh (sq_nonneg s)
    _ ≤ max (expectedHellingerRisk p₁ t est) (expectedHellingerRisk p₂ t est) := hmax

/-- Le Cam positive-risk lower bound for `minimaxRiskSet`: whenever `P` contains two densities
with strictly positive squared Hellinger distance, `0 < minimaxRiskSet P t` for all `t`. -/
theorem minimaxRiskSet_pos_of_two_distinct {a b M : ℝ} (hab : a < b)
    {P : Set (BoundedDensity a b M)} {p₁ p₂ : BoundedDensity a b M}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hsep : 0 < hellingerSqDensity p₁ p₂) (t : ℕ) :
    0 < minimaxRiskSet P t := by
  let c₀ : ℝ := (hellingerSqDensity p₁ p₂ / 4) *
    ((1 / 4 : ℝ) *
      Real.exp (-(t : ℝ) * (InformationTheory.klDiv p₂.toMeasure p₁.toMeasure).toReal))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine hc₀_pos.trans_le ?_
  rw [minimaxRiskSet_def]
  refine le_csInf ⟨_, fun _ ↦ p₁, measurable_const, fun _ ↦ hp₁, rfl⟩ fun r hr ↦ ?_
  obtain ⟨est, hest, _, rfl⟩ := hr
  have hbdd : BddAbove ((fun q ↦ expectedHellingerRisk q t est) '' P) :=
    ⟨2, by rintro _ ⟨q, _, rfl⟩; exact expectedHellingerRisk_le_two hab q t est⟩
  exact (leCam_two_point_expectedHellingerRisk_lower_bound hab p₁ p₂ t est hest).trans
    (max_le (le_csSup hbdd ⟨p₁, hp₁, rfl⟩) (le_csSup hbdd ⟨p₂, hp₂, rfl⟩))

/-- Le Cam positive-risk lower bound for `minimaxRiskParam`: whenever a measurable family
`p : Θ → BoundedDensity a b M` contains two densities with strictly positive squared Hellinger
distance, `0 < minimaxRiskParam p t` for all `t`. -/
theorem minimaxRiskParam_pos_of_two_distinct {a b M : ℝ} {Θ : Type*} [MeasurableSpace Θ]
    {p : Θ → BoundedDensity a b M} (hp : Measurable p) (hab : a < b)
    {θ₁ θ₂ : Θ} (hsep : 0 < hellingerSqDensity (p θ₁) (p θ₂)) (t : ℕ) :
    0 < minimaxRiskParam p t :=
  (minimaxRiskSet_pos_of_two_distinct hab (P := Set.range p) (p₁ := p θ₁) (p₂ := p θ₂)
    ⟨θ₁, rfl⟩ ⟨θ₂, rfl⟩ hsep t).trans_le (minimaxRiskSet_range_le_minimaxRiskParam hp t)


end MinimaxRiskAndEfficiency

end Papers.arxiv_2408_14949
