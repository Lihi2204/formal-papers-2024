module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Measure-Level Consistency, Elicitability, and Identifiability

Local self-contained formalization of measure-level scoring consistency, elicitability,
identifiability, Osband's non-elicitability of variance, and Fissler–Ziegel joint elicitability
of `(mean, variance)` on second-moment probability measures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09943.Statistics

section Definitions

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Measure-level consistency of a scoring function `s : β × α → ℝ` for `T` on `ℱ`. -/
def IsMeasureConsistent (ℱ : Set (Measure α)) (T : Measure α → Set β) (s : β × α → ℝ) : Prop :=
  Measurable s ∧
    ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
      ∀ t ∈ T P, ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P

@[simp]
theorem isMeasureConsistent_iff {ℱ : Set (Measure α)} {T : Measure α → Set β} {s : β × α → ℝ} :
    IsMeasureConsistent ℱ T s ↔
      Measurable s ∧
        ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
          ∀ t ∈ T P, ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P :=
  Iff.rfl

/-- Measure-level strict consistency of a scoring function `s : β × α → ℝ` for `T` on `ℱ`. -/
def IsMeasureStrictlyConsistent (ℱ : Set (Measure α)) (T : Measure α → Set β)
    (s : β × α → ℝ) : Prop :=
  Measurable s ∧
    ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
      ∀ t ∈ T P, ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P ∧
        (∫ y, s (x, y) ∂P = ∫ y, s (t, y) ∂P → x ∈ T P)

@[simp]
theorem isMeasureStrictlyConsistent_iff {ℱ : Set (Measure α)} {T : Measure α → Set β}
    {s : β × α → ℝ} :
    IsMeasureStrictlyConsistent ℱ T s ↔
      Measurable s ∧
        ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ s (x, y)) P ∧
          ∀ t ∈ T P, ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P ∧
            (∫ y, s (x, y) ∂P = ∫ y, s (t, y) ∂P → x ∈ T P) :=
  Iff.rfl

theorem IsMeasureStrictlyConsistent.measurable {ℱ : Set (Measure α)} {T : Measure α → Set β}
    {s : β × α → ℝ} (hs : IsMeasureStrictlyConsistent ℱ T s) : Measurable s :=
  hs.1

theorem IsMeasureStrictlyConsistent.integrable {ℱ : Set (Measure α)} {T : Measure α → Set β}
    {s : β × α → ℝ} (hs : IsMeasureStrictlyConsistent ℱ T s) {P : Measure α} (hP : P ∈ ℱ)
    (x : β) : Integrable (fun y ↦ s (x, y)) P :=
  (hs.2 P hP x).1

theorem IsMeasureStrictlyConsistent.expectedScore_le {ℱ : Set (Measure α)} {T : Measure α → Set β}
    {s : β × α → ℝ} (hs : IsMeasureStrictlyConsistent ℱ T s) {P : Measure α} (hP : P ∈ ℱ)
    {t : β} (ht : t ∈ T P) (x : β) : ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P :=
  ((hs.2 P hP x).2 t ht).1

theorem IsMeasureStrictlyConsistent.expectedScore_lt {ℱ : Set (Measure α)} {T : Measure α → Set β}
    {s : β × α → ℝ} (hs : IsMeasureStrictlyConsistent ℱ T s) {P : Measure α} (hP : P ∈ ℱ)
    {t x : β} (ht : t ∈ T P) (hx : x ∉ T P) : ∫ y, s (t, y) ∂P < ∫ y, s (x, y) ∂P :=
  lt_of_le_of_ne ((hs.2 P hP x).2 t ht).1 fun heq ↦ hx (((hs.2 P hP x).2 t ht).2 heq.symm)

theorem IsMeasureStrictlyConsistent.isMeasureConsistent {ℱ : Set (Measure α)}
    {T : Measure α → Set β} {s : β × α → ℝ} (hs : IsMeasureStrictlyConsistent ℱ T s) :
    IsMeasureConsistent ℱ T s :=
  ⟨hs.1, fun P hP x ↦ ⟨(hs.2 P hP x).1, fun t ht ↦ ((hs.2 P hP x).2 t ht).1⟩⟩

theorem IsMeasureStrictlyConsistent.mono {ℱ ℱ' : Set (Measure α)} {T : Measure α → Set β}
    {s : β × α → ℝ} (hs : IsMeasureStrictlyConsistent ℱ T s) (hsub : ℱ' ⊆ ℱ) :
    IsMeasureStrictlyConsistent ℱ' T s :=
  ⟨hs.1, fun P hP ↦ hs.2 P (hsub hP)⟩

theorem IsMeasureStrictlyConsistent.levelSet_convex_subset {ℱ : Set (Measure α)}
    {T : Measure α → Set β} {s : β × α → ℝ} (hs : IsMeasureStrictlyConsistent ℱ T s)
    {P₁ P₂ : Measure α} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hP₁ : P₁ ∈ ℱ) (hP₂ : P₂ ∈ ℱ)
    (hmix : ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂ ∈ ℱ)
    (hne : (T (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂)).Nonempty)
    {x : β} (hx : x ∈ T P₁ ∩ T P₂) :
    x ∈ T (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) := by
  let P := ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂
  obtain ⟨t, ht⟩ := hne
  have h1 : ∫ y, s (x, y) ∂P₁ ≤ ∫ y, s (t, y) ∂P₁ := hs.expectedScore_le hP₁ hx.1 t
  have h2 : ∫ y, s (x, y) ∂P₂ ≤ ∫ y, s (t, y) ∂P₂ := hs.expectedScore_le hP₂ hx.2 t
  have hmix_eq : ∀ z : β, ∫ y, s (z, y) ∂P =
      c * ∫ y, s (z, y) ∂P₁ + (1 - c) * ∫ y, s (z, y) ∂P₂ := fun z ↦ by
    rw [integral_add_measure ((hs.integrable hP₁ z).smul_measure ENNReal.ofReal_ne_top)
        ((hs.integrable hP₂ z).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal (sub_nonneg.mpr hc1)]
  have hle : ∫ y, s (x, y) ∂P ≤ ∫ y, s (t, y) ∂P := by
    rw [hmix_eq x, hmix_eq t]
    nlinarith
  have hge : ∫ y, s (t, y) ∂P ≤ ∫ y, s (x, y) ∂P := hs.expectedScore_le hmix ht x
  exact ((hs.2 P hmix x).2 t ht).2 (le_antisymm hle hge)

/-- Measure-level elicitability: existence of a strictly consistent scoring function. -/
def IsMeasureElicitable (ℱ : Set (Measure α)) (T : Measure α → Set β) : Prop :=
  ∃ s : β × α → ℝ, IsMeasureStrictlyConsistent ℱ T s

@[simp]
theorem isMeasureElicitable_iff {ℱ : Set (Measure α)} {T : Measure α → Set β} :
    IsMeasureElicitable ℱ T ↔ ∃ s : β × α → ℝ, IsMeasureStrictlyConsistent ℱ T s :=
  Iff.rfl

/-- Measure-level strict identifiability by an identification function `v : β × α → ℝ`. -/
def IsMeasureStrictlyIdentifiable (ℱ : Set (Measure α)) (T : Measure α → Set β)
    (v : β × α → ℝ) : Prop :=
  Measurable v ∧
    ∀ P ∈ ℱ, ∀ x : β, Integrable (fun y ↦ v (x, y)) P ∧
      ((∫ y, v (x, y) ∂P = 0) ↔ x ∈ T P)

theorem IsMeasureStrictlyIdentifiable.integrable {ℱ : Set (Measure α)} {T : Measure α → Set β}
    {v : β × α → ℝ} (hv : IsMeasureStrictlyIdentifiable ℱ T v) {P : Measure α} (hP : P ∈ ℱ)
    (x : β) : Integrable (fun y ↦ v (x, y)) P :=
  (hv.2 P hP x).1

theorem IsMeasureStrictlyIdentifiable.levelSet_convex_subset {ℱ : Set (Measure α)}
    {T : Measure α → Set β} {v : β × α → ℝ} (hv : IsMeasureStrictlyIdentifiable ℱ T v)
    {P₁ P₂ : Measure α} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hP₁ : P₁ ∈ ℱ) (hP₂ : P₂ ∈ ℱ)
    (hmix : ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂ ∈ ℱ)
    {x : β} (hx : x ∈ T P₁ ∩ T P₂) :
    x ∈ T (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) := by
  have h1 : ∫ y, v (x, y) ∂P₁ = 0 := (hv.2 P₁ hP₁ x).2.mpr hx.1
  have h2 : ∫ y, v (x, y) ∂P₂ = 0 := (hv.2 P₂ hP₂ x).2.mpr hx.2
  refine (hv.2 _ hmix x).2.mp ?_
  rw [integral_add_measure ((hv.integrable hP₁ x).smul_measure ENNReal.ofReal_ne_top)
      ((hv.integrable hP₂ x).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal (sub_nonneg.mpr hc1), h1, h2]
  ring

/-- Measure-level identifiability: existence of a strictly identifying function. -/
def IsMeasureIdentifiable (ℱ : Set (Measure α)) (T : Measure α → Set β) : Prop :=
  ∃ v : β × α → ℝ, IsMeasureStrictlyIdentifiable ℱ T v

@[simp]
theorem isMeasureIdentifiable_iff {ℱ : Set (Measure α)} {T : Measure α → Set β} :
    IsMeasureIdentifiable ℱ T ↔ ∃ v : β × α → ℝ, IsMeasureStrictlyIdentifiable ℱ T v :=
  Iff.rfl

end Definitions

section MeanVariance

/-- Mean target set `{x | x = ∫ y, y ∂P}`. -/
def meanMeasureSet (P : Measure ℝ) : Set ℝ :=
  {x | x = ∫ y, y ∂P}

@[simp]
theorem mem_meanMeasureSet_iff {P : Measure ℝ} {x : ℝ} :
    x ∈ meanMeasureSet P ↔ x = ∫ y, y ∂P :=
  Iff.rfl

/-- Variance target set `{v | v = ∫ y, (y - ∫ u, u ∂P) ^ 2 ∂P}`. -/
def varianceMeasureSet (P : Measure ℝ) : Set ℝ :=
  {v | v = ∫ y, (y - ∫ u, u ∂P) ^ 2 ∂P}

@[simp]
theorem mem_varianceMeasureSet_iff {P : Measure ℝ} {v : ℝ} :
    v ∈ varianceMeasureSet P ↔ v = ∫ y, (y - ∫ u, u ∂P) ^ 2 ∂P :=
  Iff.rfl

/-- Joint `(mean, variance)` target set. -/
def meanVarianceMeasureSet (P : Measure ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 = ∫ y, y ∂P ∧ p.2 = ∫ y, (y - ∫ u, u ∂P) ^ 2 ∂P}

@[simp]
theorem mem_meanVarianceMeasureSet_iff {P : Measure ℝ} {p : ℝ × ℝ} :
    p ∈ meanVarianceMeasureSet P ↔
      p.1 = ∫ y, y ∂P ∧ p.2 = ∫ y, (y - ∫ u, u ∂P) ^ 2 ∂P :=
  Iff.rfl

private lemma integrable_id_of_sq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) P) : Integrable (fun y : ℝ ↦ y) P := by
  have hdom : Integrable (fun y : ℝ ↦ y ^ 2 + 1) P := hsq.add (integrable_const 1)
  refine hdom.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs y, sq_nonneg (|y| - 1)]

private lemma integrable_sub_sq_of_sq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) P) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (x - y) ^ 2) P := by
  have h1 := integrable_id_of_sq hsq
  have heq : (fun y : ℝ ↦ (x - y) ^ 2) = fun y ↦ x ^ 2 + (-(2 * x) * y + y ^ 2) := by
    ext y; ring
  rw [heq]
  exact (integrable_const _).add ((h1.const_mul _).add hsq)

private lemma integral_sub_sq_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) P) (x : ℝ) :
    ∫ y, (x - y) ^ 2 ∂P = x ^ 2 - 2 * x * (∫ y, y ∂P) + ∫ y, y ^ 2 ∂P := by
  have h1 := integrable_id_of_sq hsq
  have hlin : Integrable (fun y : ℝ ↦ x ^ 2 - 2 * x * y) P :=
    (integrable_const _).sub (h1.const_mul _)
  have heq : (fun y : ℝ ↦ (x - y) ^ 2) = fun y ↦ (x ^ 2 - 2 * x * y) + y ^ 2 := by
    ext y; ring
  rw [heq, integral_add hlin hsq,
    integral_sub (integrable_const _) (h1.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul]

/-- Squared error is strictly consistent for `meanMeasureSet` on second-moment probability
measures. -/
theorem squaredLoss_isMeasureStrictlyConsistent_mean :
    IsMeasureStrictlyConsistent
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y ^ 2) P}
      meanMeasureSet (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) := by
  refine ⟨(measurable_fst.sub measurable_snd).pow_const 2, fun P ⟨hprob, hsq⟩ x ↦
    ⟨integrable_sub_sq_of_sq hsq x, fun t ht ↦ ?_⟩⟩
  rw [mem_meanMeasureSet_iff] at ht
  rw [integral_sub_sq_eq hsq t, integral_sub_sq_eq hsq x, ht]
  have hdiff :
      (x ^ 2 - 2 * x * ∫ y, y ∂P + ∫ y, y ^ 2 ∂P) -
        ((∫ y, y ∂P) ^ 2 - 2 * (∫ y, y ∂P) * ∫ y, y ∂P + ∫ y, y ^ 2 ∂P) =
        (x - ∫ y, y ∂P) ^ 2 := by ring
  refine ⟨by nlinarith [sq_nonneg (x - ∫ y, y ∂P)], fun heq ↦ ?_⟩
  rw [mem_meanMeasureSet_iff]
  have hsq0 : (x - ∫ y, y ∂P) ^ 2 = 0 := by linarith
  linarith [sq_eq_zero_iff.mp hsq0]

/-- Osband's theorem: `varianceMeasureSet` is not measure-elicitable on any family containing
`N(0, 1)`, `N(2, 1)`, and their equal mixture. -/
theorem not_isMeasureElicitable_variance {ℱ : Set (Measure ℝ)}
    (h0 : gaussianReal 0 1 ∈ ℱ)
    (h2 : gaussianReal 2 1 ∈ ℱ)
    (hmix : ENNReal.ofReal (1 / 2 : ℝ) • gaussianReal 0 1 +
      ENNReal.ofReal (1 - 1 / 2 : ℝ) • gaussianReal 2 1 ∈ ℱ) :
    ¬ IsMeasureElicitable ℱ varianceMeasureSet := by
  rintro ⟨s, hs⟩
  let P₀ : Measure ℝ := gaussianReal 0 1
  let P₂ : Measure ℝ := gaussianReal 2 1
  let M : Measure ℝ := ENNReal.ofReal (1 / 2 : ℝ) • P₀ + ENNReal.ofReal (1 - 1 / 2 : ℝ) • P₂
  have hm0 : ∫ y, y ∂P₀ = 0 := integral_id_gaussianReal
  have hm2 : ∫ y, y ∂P₂ = 2 := integral_id_gaussianReal
  have hsq0 : ∫ y, y ^ 2 ∂P₀ = 1 := by
    have h := TauCeti.Probability.integral_sq_gaussianReal (m := (0 : ℝ)) (v := (1 : ℝ≥0))
    simpa [P₀] using h
  have hsq2 : ∫ y, y ^ 2 ∂P₂ = 5 := by
    have h := TauCeti.Probability.integral_sq_gaussianReal (m := (2 : ℝ)) (v := (1 : ℝ≥0))
    norm_num at h; simpa [P₂] using h
  have hint0_sq : Integrable (fun y : ℝ ↦ y ^ 2) P₀ := by
    simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2).integrable_sq
  have hint2_sq : Integrable (fun y : ℝ ↦ y ^ 2) P₂ := by
    simpa using (memLp_id_gaussianReal (μ := (2 : ℝ)) (v := (1 : ℝ≥0)) 2).integrable_sq
  have hint0_id : Integrable (fun y : ℝ ↦ y) P₀ := integrable_id_of_sq hint0_sq
  have hint2_id : Integrable (fun y : ℝ ↦ y) P₂ := integrable_id_of_sq hint2_sq
  have hv0 : (1 : ℝ) ∈ varianceMeasureSet P₀ := by
    rw [mem_varianceMeasureSet_iff, hm0]
    simpa using hsq0.symm
  have hv2 : (1 : ℝ) ∈ varianceMeasureSet P₂ := by
    rw [mem_varianceMeasureSet_iff, hm2]
    have heq : (fun y : ℝ ↦ (y - 2) ^ 2) = fun y ↦ (2 - y) ^ 2 := by ext y; ring
    rw [heq, integral_sub_sq_eq hint2_sq 2, hm2, hsq2]; norm_num
  have hM_prob : IsProbabilityMeasure M := by
    refine ⟨?_⟩
    simp only [M, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hM_sq : Integrable (fun y : ℝ ↦ y ^ 2) M :=
    (hint0_sq.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hint2_sq.smul_measure ENNReal.ofReal_ne_top)
  have hM_mean : ∫ y, y ∂M = 1 := by
    rw [integral_add_measure (hint0_id.smul_measure ENNReal.ofReal_ne_top)
        (hint2_id.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), hm0, hm2]
    norm_num
  have hM_sec : ∫ y, y ^ 2 ∂M = 3 := by
    rw [integral_add_measure (hint0_sq.smul_measure ENNReal.ofReal_ne_top)
        (hint2_sq.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), hsq0, hsq2]
    norm_num
  have hM_var : ∫ y, (y - ∫ u, u ∂M) ^ 2 ∂M = 2 := by
    have heq : (fun y : ℝ ↦ (y - 1) ^ 2) = fun y ↦ (1 - y) ^ 2 := by ext y; ring
    rw [hM_mean, heq, integral_sub_sq_eq hM_sq 1, hM_mean, hM_sec]; norm_num
  have h1_mem : (1 : ℝ) ∈ varianceMeasureSet M :=
    hs.levelSet_convex_subset (by norm_num) (by norm_num) h0 h2 hmix ⟨_, rfl⟩ ⟨hv0, hv2⟩
  rw [mem_varianceMeasureSet_iff, hM_var] at h1_mem
  norm_num at h1_mem

/-- Fissler–Ziegel strictly consistent scoring function for `(mean, variance)` on second-moment
probability measures, using `g(z) = √(1 + z^2)` for the second-moment component. -/
noncomputable def fisslerZiegelMeanVarScore (p : (ℝ × ℝ) × ℝ) : ℝ :=
  (p.1.1 - p.2) ^ 2 - (1 + (p.1.2 + p.1.1 ^ 2) * p.2 ^ 2) / Real.sqrt (1 + (p.1.2 + p.1.1 ^ 2) ^ 2)

/-- Fissler–Ziegel joint strict consistency for `meanVarianceMeasureSet` on second-moment
probability measures. -/
theorem isMeasureStrictlyConsistent_meanVariance :
    IsMeasureStrictlyConsistent
      {P : Measure ℝ | IsProbabilityMeasure P ∧ Integrable (fun y ↦ y ^ 2) P}
      meanVarianceMeasureSet fisslerZiegelMeanVarScore := by
  have hmeas : Measurable fisslerZiegelMeanVarScore := by
    unfold fisslerZiegelMeanVarScore
    have hm1 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 := measurable_fst.comp measurable_fst
    have hm2 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 := measurable_snd.comp measurable_fst
    have hy : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.2 := measurable_snd
    have hs : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 + p.1.1 ^ 2 := hm2.add (hm1.pow_const 2)
    exact ((hm1.sub hy).pow_const 2).sub
      ((measurable_const.add (hs.mul (hy.pow_const 2))).div
        ((measurable_const.add (hs.pow_const 2)).sqrt))
  refine ⟨hmeas, fun P ⟨hprob, hsq⟩ x ↦ ?_⟩
  have hlin_int : ∀ z : ℝ × ℝ, Integrable (fun y : ℝ ↦ fisslerZiegelMeanVarScore (z, y)) P := by
    intro z
    let s := z.2 + z.1 ^ 2
    let d := Real.sqrt (1 + s ^ 2)
    have heq : (fun y : ℝ ↦ fisslerZiegelMeanVarScore (z, y)) =
        fun y ↦ (z.1 - y) ^ 2 - (1 / d + (s / d) * y ^ 2) := by
      ext y; simp only [fisslerZiegelMeanVarScore, s, d]; ring
    rw [heq]
    exact (integrable_sub_sq_of_sq hsq z.1).sub ((integrable_const _).add (hsq.const_mul _))
  refine ⟨hlin_int x, fun t ht ↦ ?_⟩
  rw [mem_meanVarianceMeasureSet_iff] at ht
  let μ := ∫ y, y ∂P
  let M₂ := ∫ y, y ^ 2 ∂P
  have hvar_eq : ∫ y, (y - μ) ^ 2 ∂P = M₂ - μ ^ 2 := by
    have heq : (fun y : ℝ ↦ (y - μ) ^ 2) = fun y ↦ (μ - y) ^ 2 := by ext y; ring
    rw [heq, integral_sub_sq_eq hsq μ]; ring
  have hscore_eq : ∀ z : ℝ × ℝ, ∫ y, fisslerZiegelMeanVarScore (z, y) ∂P =
      (z.1 - μ) ^ 2 + (M₂ - μ ^ 2) -
        (1 + (z.2 + z.1 ^ 2) * M₂) / Real.sqrt (1 + (z.2 + z.1 ^ 2) ^ 2) := by
    intro z
    let s := z.2 + z.1 ^ 2
    let d := Real.sqrt (1 + s ^ 2)
    have h2int : Integrable (fun y : ℝ ↦ 1 / d + s / d * y ^ 2) P :=
      (integrable_const _).add (hsq.const_mul _)
    have heq : (fun y : ℝ ↦ fisslerZiegelMeanVarScore (z, y)) =
        fun y ↦ (z.1 - y) ^ 2 - (1 / d + s / d * y ^ 2) := by
      ext y; simp only [fisslerZiegelMeanVarScore, s, d]; ring
    rw [heq, integral_sub (integrable_sub_sq_of_sq hsq z.1) h2int,
      integral_add (integrable_const _) (hsq.const_mul _),
      integral_sub_sq_eq hsq z.1, integral_const, probReal_univ, one_smul, integral_const_mul]
    simp only [μ, M₂]; ring
  have ht1 : t.1 = μ := ht.1
  have ht2 : t.2 + t.1 ^ 2 = M₂ := by rw [ht.1, ht.2, hvar_eq]; ring
  have hscore_t : ∫ y, fisslerZiegelMeanVarScore (t, y) ∂P =
      (M₂ - μ ^ 2) - Real.sqrt (1 + M₂ ^ 2) := by
    rw [hscore_eq t, ht2, ht1]
    have hpos : 0 < Real.sqrt (1 + M₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq_r : Real.sqrt (1 + M₂ ^ 2) * Real.sqrt (1 + M₂ ^ 2) = 1 + M₂ ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    field_simp [hpos.ne']
    nlinarith [hsq_r]
  let sx := x.2 + x.1 ^ 2
  have hdx_pos : 0 < Real.sqrt (1 + sx ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdm_pos : 0 < Real.sqrt (1 + M₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hprod_sq : (Real.sqrt (1 + M₂ ^ 2) * Real.sqrt (1 + sx ^ 2)) ^ 2 =
      (1 + M₂ ^ 2) * (1 + sx ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hcs_sq : (1 + sx * M₂) ^ 2 ≤ (Real.sqrt (1 + M₂ ^ 2) * Real.sqrt (1 + sx ^ 2)) ^ 2 := by
    rw [hprod_sq]; nlinarith [sq_nonneg (M₂ - sx)]
  have hcs : 1 + sx * M₂ ≤ Real.sqrt (1 + M₂ ^ 2) * Real.sqrt (1 + sx ^ 2) := by
    nlinarith [mul_pos hdm_pos hdx_pos]
  have hfrac : (1 + sx * M₂) / Real.sqrt (1 + sx ^ 2) ≤ Real.sqrt (1 + M₂ ^ 2) :=
    (div_le_iff₀ hdx_pos).mpr hcs
  rw [hscore_t, hscore_eq x]
  refine ⟨by nlinarith [sq_nonneg (x.1 - μ), hfrac], fun heq ↦ ?_⟩
  have hxm_sq : (x.1 - μ) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - μ), hfrac]
  have hx1 : x.1 = μ := by linarith [sq_eq_zero_iff.mp hxm_sq]
  have hfrac_eq : (1 + sx * M₂) / Real.sqrt (1 + sx ^ 2) = Real.sqrt (1 + M₂ ^ 2) := by
    linarith [hxm_sq]
  have hcs_eq : 1 + sx * M₂ = Real.sqrt (1 + M₂ ^ 2) * Real.sqrt (1 + sx ^ 2) :=
    (div_eq_iff hdx_pos.ne').mp hfrac_eq
  have hdiff_sq : (M₂ - sx) ^ 2 = 0 := by
    have h1 : (1 + sx * M₂) ^ 2 = (1 + M₂ ^ 2) * (1 + sx ^ 2) := by
      rw [hcs_eq, hprod_sq]
    nlinarith
  have hsx_eq : sx = M₂ := by linarith [sq_eq_zero_iff.mp hdiff_sq]
  rw [mem_meanVarianceMeasureSet_iff, hvar_eq]
  refine ⟨hx1, ?_⟩
  have : x.2 + x.1 ^ 2 = M₂ := hsx_eq
  rw [hx1] at this
  linarith

end MeanVariance

section CauchyNonIntegrability

/-- A nondegenerate Cauchy law has no finite second moment around any center `c : ℝ`. -/
theorem not_integrable_sq_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (c : ℝ) :
    ¬ Integrable (fun y : ℝ ↦ (y - c) ^ 2) (cauchyMeasure x₀ γ) := by
  intro hsq
  have hid : Integrable id (cauchyMeasure x₀ γ) := by
    refine ((integrable_const (|c| + 1)).add hsq).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [id_eq, Pi.add_apply]
    have h1 : |y - c| ≤ 1 + (y - c) ^ 2 := by
      rcases le_total 0 (y - c) with h | h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg ((y - c) - 1)]
      · rw [abs_of_nonpos h]; nlinarith [sq_nonneg ((y - c) + 1)]
    have h2 : |y| ≤ |y - c| + |c| := by
      simpa [sub_add_cancel] using abs_add_le (y - c) c
    linarith
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure x₀ hγ hid

/-- A positive-weight convex mixture with a nondegenerate Cauchy law has no finite first moment. -/
theorem not_integrable_id_convexMix_cauchyMeasure (F : Measure ℝ) {t : ℝ} (ht : 0 < t)
    (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ Integrable id (ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • cauchyMeasure x₀ γ) := by
  intro hint
  have hsmul : Integrable id (ENNReal.ofReal t • cauchyMeasure x₀ γ) := hint.right_of_add_measure
  have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hid : Integrable id (cauchyMeasure x₀ γ) :=
    (integrable_smul_measure ht0 ENNReal.ofReal_ne_top).mp hsmul
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure x₀ hγ hid

/-- A positive-weight convex mixture with a nondegenerate Cauchy law has no finite second moment
around any center `c : ℝ`. -/
theorem not_integrable_sq_sub_convexMix_cauchyMeasure (F : Measure ℝ) {t : ℝ} (ht : 0 < t)
    (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (c : ℝ) :
    ¬ Integrable (fun y : ℝ ↦ (y - c) ^ 2)
      (ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • cauchyMeasure x₀ γ) := by
  intro hint
  have hsmul : Integrable (fun y : ℝ ↦ (y - c) ^ 2) (ENNReal.ofReal t • cauchyMeasure x₀ γ) :=
    hint.right_of_add_measure
  have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hsq : Integrable (fun y : ℝ ↦ (y - c) ^ 2) (cauchyMeasure x₀ γ) :=
    (integrable_smul_measure ht0 ENNReal.ofReal_ne_top).mp hsmul
  exact not_integrable_sq_cauchyMeasure x₀ hγ c hsq

end CauchyNonIntegrability

end Papers.arxiv_2405_09943.Statistics
