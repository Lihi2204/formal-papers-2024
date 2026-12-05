module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita A. Nemkov, Evgeniy O. Kiktenko,
   Aleksey K. Fedorov, "Barren plateaus are swamped with traps", arXiv:2405.05332,
   https://arxiv.org/abs/2405.05332, DOI: https://doi.org/10.1103/PhysRevA.111.012441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trigonometric polynomials and averaging over Clifford points

This module formalizes the uniform angle measure, the discrete Clifford grid, coordinatewise
trigonometric polynomials of degree at most 1 and 2, and **Lemma 1** of
`arXiv:2405.05332` ("Barren plateaus are swamped with traps" by Nikita A. Nemkov,
Evgeniy O. Kiktenko, and Aleksey K. Fedorov):

- **Measures and Clifford grid**: `uniformAngleMeasure`, `uniformAnglePiMeasure`,
  `cliffordAngle`, `cliffordPoint`, `cliffordAngleMeasure`, `cliffordPiMeasure`, and
  `cliffordProb` (Section 2.1–2.2, Eq. (2) `\label{var loss}`).
- **Coordinatewise trigonometric polynomials**: `IsTrigPolyDegOne`, `IsTrigPolyDegTwo`
  (Appendix A.1, Eq. (14)), equivalence with quadratic `cos`/`sin` polynomials
  (`isTrigPolyDegTwo1D_iff_quad`), and 5-point Lagrange interpolation yielding automatic
  smoothness (`ContDiff ℝ ⊤`), continuity, global boundedness, `Integrable`, and `MemLp · 2`.
- **Lemma 1 (`lemma_avg_clifford`)**: exact equality between uniform
  integration over `[0, 2π]^ι` and uniform averaging over the `4^|ι|` Clifford points
  `{0, π/2, π, 3π/2}^ι`, proved via `CslibFrontier`'s hybrid product-measure replacement
  (`MeasureTheory.abs_integral_pi_sub_le_sum`).
- **Variance and concentration**: `variance_eq_clifford_avg` (Eq. (5) `\label{var as sum}`),
  `chebyshev_uniformAnglePiMeasure` (Eq. (3) `\label{concentration}`), and
  `markov_sq_uniformAnglePiMeasure`.
-/

public section

namespace Papers.arxiv_2405_05332

open MeasureTheory ProbabilityTheory Finset
open scoped Real ENNReal

/-! ### Uniform angle measure and Clifford grid -/

/-- The four Clifford angles `0, π/2, π, 3π/2` indexed by `Fin 4`. -/
noncomputable def cliffordAngle (k : Fin 4) : ℝ :=
  (k : ℝ) * (Real.pi / 2)

/-- Evaluation of `cliffordAngle` at `0`. -/
@[simp] theorem cliffordAngle_zero : cliffordAngle 0 = 0 := by
  simp [cliffordAngle]

/-- Evaluation of `cliffordAngle` at `1`. -/
@[simp] theorem cliffordAngle_one : cliffordAngle 1 = Real.pi / 2 := by
  simp [cliffordAngle]

/-- Evaluation of `cliffordAngle` at `2`. -/
@[simp] theorem cliffordAngle_two : cliffordAngle 2 = Real.pi := by
  simp only [cliffordAngle, Fin.val_two, Nat.cast_ofNat]
  ring

/-- Evaluation of `cliffordAngle` at `3`. -/
@[simp] theorem cliffordAngle_three : cliffordAngle 3 = 3 * Real.pi / 2 := by
  simp only [cliffordAngle]
  norm_num
  ring

/-- The Clifford point in `ι → ℝ` corresponding to a grid index `c : ι → Fin 4`. -/
noncomputable def cliffordPoint {ι : Type*} (c : ι → Fin 4) : ι → ℝ :=
  fun i ↦ cliffordAngle (c i)

/-- Coordinate evaluation of `cliffordPoint`. -/
@[simp] theorem cliffordPoint_apply {ι : Type*} (c : ι → Fin 4) (i : ι) :
    cliffordPoint c i = cliffordAngle (c i) := by
  rfl

/-- Updating a coordinate of `cliffordPoint`. -/
theorem cliffordPoint_update {ι : Type*} [DecidableEq ι] (c : ι → Fin 4) (i : ι) (k : Fin 4) :
    cliffordPoint (Function.update c i k) =
      Function.update (cliffordPoint c) i (cliffordAngle k) := by
  ext j
  by_cases h : j = i
  · subst h; simp [cliffordPoint]
  · simp [cliffordPoint, h]

/-- `cliffordAngle (k + 1)` equals `cliffordAngle k + π / 2` modulo `2 * π`. -/
theorem cliffordAngle_add_one (k : Fin 4) :
    ∃ z : ℤ, cliffordAngle (k + 1) = cliffordAngle k + Real.pi / 2 + z * (2 * Real.pi) := by
  fin_cases k
  · exact ⟨0, by simp [cliffordAngle]⟩
  · exact ⟨0, by simp [cliffordAngle]; ring⟩
  · exact ⟨0, by simp [cliffordAngle]; ring⟩
  · refine ⟨-1, ?_⟩
    change cliffordAngle 0 = cliffordAngle 3 + Real.pi / 2 + (-1 : ℤ) * (2 * Real.pi)
    rw [cliffordAngle_zero, cliffordAngle_three]
    push_cast
    ring

/-- `cliffordAngle (k - 1)` equals `cliffordAngle k - π / 2` modulo `2 * π`. -/
theorem cliffordAngle_sub_one (k : Fin 4) :
    ∃ z : ℤ, cliffordAngle (k - 1) = cliffordAngle k - Real.pi / 2 + z * (2 * Real.pi) := by
  fin_cases k
  · refine ⟨1, ?_⟩
    change cliffordAngle 3 = cliffordAngle 0 - Real.pi / 2 + (1 : ℤ) * (2 * Real.pi)
    rw [cliffordAngle_zero, cliffordAngle_three]
    push_cast
    ring
  · exact ⟨0, by
      change cliffordAngle 0 = cliffordAngle 1 - Real.pi / 2 + (0 : ℤ) * (2 * Real.pi)
      rw [cliffordAngle_zero, cliffordAngle_one]
      push_cast; ring⟩
  · exact ⟨0, by
      change cliffordAngle 1 = cliffordAngle 2 - Real.pi / 2 + (0 : ℤ) * (2 * Real.pi)
      rw [cliffordAngle_one, cliffordAngle_two]
      push_cast; ring⟩
  · exact ⟨0, by
      change cliffordAngle 2 = cliffordAngle 3 - Real.pi / 2 + (0 : ℤ) * (2 * Real.pi)
      rw [cliffordAngle_two, cliffordAngle_three]
      push_cast; ring⟩

/-- The uniform probability measure on `(0, 2π]` used in VQA expectations. -/
noncomputable def uniformAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

instance instIsProbabilityMeasureUniformAngleMeasure :
    IsProbabilityMeasure uniformAngleMeasure := by
  constructor
  rw [uniformAngleMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

/-- Product uniform probability measure on `(0, 2π]^ι`. -/
noncomputable def uniformAnglePiMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ uniformAngleMeasure)

instance instIsProbabilityMeasureUniformAnglePiMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (uniformAnglePiMeasure ι) := by
  unfold uniformAnglePiMeasure
  infer_instance

/-- The discrete uniform probability measure on the four Clifford angles `{0, π/2, π, 3π/2}`. -/
noncomputable def cliffordAngleMeasure : Measure ℝ :=
  (4 : ℝ≥0∞)⁻¹ • ∑ k : Fin 4, Measure.dirac (cliffordAngle k)

private theorem sum_dirac_apply {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (g : α → β) (A : Set β) (hA : MeasurableSet A) :
    (∑ a ∈ s, Measure.dirac (g a)) A = ∑ a ∈ s, A.indicator (1 : β → ℝ≥0∞) (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, Finset.sum_insert ha,
      Measure.dirac_apply' _ hA, ih]

private theorem integrable_sum_dirac {α β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (s : Finset α) (g : α → β) (f : β → ℝ) :
    Integrable f (∑ a ∈ s, Measure.dirac (g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (integrable_dirac (by simp)).add_measure ih

private theorem integral_sum_dirac {α β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (s : Finset α) (g : α → β) (f : β → ℝ) :
    ∫ x, f x ∂(∑ a ∈ s, Measure.dirac (g a)) = ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac (by simp))
      (integrable_sum_dirac s g f), integral_dirac, ih, Finset.sum_insert ha]

instance instIsProbabilityMeasureCliffordAngleMeasure :
    IsProbabilityMeasure cliffordAngleMeasure := by
  constructor
  change (4 : ℝ≥0∞)⁻¹ * (∑ k : Fin 4, Measure.dirac (cliffordAngle k)) Set.univ = 1
  rw [sum_dirac_apply _ _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Product uniform probability measure on the Clifford grid `{0, π/2, π, 3π/2}^ι`. -/
noncomputable def cliffordPiMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ cliffordAngleMeasure)

instance instIsProbabilityMeasureCliffordPiMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (cliffordPiMeasure ι) := by
  unfold cliffordPiMeasure
  infer_instance

/-- Integration against `uniformAngleMeasure` equals `(2π)⁻¹` times the interval integral on
`[0, 2π]`. -/
theorem integral_uniformAngleMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂uniformAngleMeasure = (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  rw [uniformAngleMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity)]

/-- Integration against `cliffordAngleMeasure` averages over `0, π/2, π, 3π/2`. -/
theorem integral_cliffordAngleMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂cliffordAngleMeasure = (4 : ℝ)⁻¹ * ∑ k : Fin 4, f (cliffordAngle k) := by
  rw [cliffordAngleMeasure, integral_smul_measure, integral_sum_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

/-- The product Clifford measure equals the uniform discrete average of Dirac masses over
`c : ι → Fin 4`. -/
theorem cliffordPiMeasure_eq_sum_dirac (ι : Type*) [Fintype ι] [DecidableEq ι] :
    cliffordPiMeasure ι =
      (4 ^ Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ c : ι → Fin 4, Measure.dirac (cliffordPoint c) := by
  let ν : Measure (ι → ℝ) :=
    (4 ^ Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ c : ι → Fin 4, Measure.dirac (cliffordPoint c)
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    change (4 ^ Fintype.card ι : ℝ≥0∞)⁻¹ *
      (∑ c : ι → Fin 4, Measure.dirac (cliffordPoint c)) Set.univ = 1
    rw [sum_dirac_apply _ _ _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
  change Measure.pi (fun _ : ι ↦ cliffordAngleMeasure) = ν
  refine Measure.pi_eq (μ := fun _ : ι ↦ cliffordAngleMeasure) fun s hs ↦ ?_
  have hmeas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  change (4 ^ Fintype.card ι : ℝ≥0∞)⁻¹ *
      (∑ c : ι → Fin 4, Measure.dirac (cliffordPoint c)) (Set.univ.pi s) =
    ∏ i : ι, cliffordAngleMeasure (s i)
  rw [sum_dirac_apply _ _ _ hmeas]
  have hprod :
      (∏ i : ι, cliffordAngleMeasure (s i)) =
        (4 ^ Fintype.card ι : ℝ≥0∞)⁻¹ *
          ∏ i : ι, ∑ k : Fin 4, (s i).indicator (1 : ℝ → ℝ≥0∞) (cliffordAngle k) := by
    have h1 : ∀ i : ι, cliffordAngleMeasure (s i) =
        (4 : ℝ≥0∞)⁻¹ * ∑ k : Fin 4, (s i).indicator (1 : ℝ → ℝ≥0∞) (cliffordAngle k) := fun i ↦ by
      change (4 : ℝ≥0∞)⁻¹ * (∑ k : Fin 4, Measure.dirac (cliffordAngle k)) (s i) = _
      rw [sum_dirac_apply _ _ _ (hs i)]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]
  rw [hprod]
  congr 1
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : cliffordPoint c ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hc, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← cliffordPoint_apply, Set.indicator_of_mem (hc i (Set.mem_univ i)), Pi.one_apply]
  · rw [Set.indicator_of_notMem hc]
    simp only [Set.mem_univ_pi, not_forall] at hc
    rcases hc with ⟨i, hi⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [← cliffordPoint_apply]
    exact Set.indicator_of_notMem hi _

/-- Integration against `cliffordPiMeasure ι` equals the uniform average over `ι → Fin 4`. -/
theorem integral_cliffordPiMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ℝ) :
    ∫ φ, F φ ∂cliffordPiMeasure ι =
      (4 ^ Fintype.card ι : ℝ)⁻¹ * ∑ c : ι → Fin 4, F (cliffordPoint c) := by
  rw [cliffordPiMeasure_eq_sum_dirac, integral_smul_measure, integral_sum_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul]

/-- The uniform probability of an event `P` over the discrete Clifford grid `ι → Fin 4`. -/
noncomputable def cliffordProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Fin 4) → Prop) : ℝ :=
  ((@Finset.filter _ P (Classical.decPred P) Finset.univ).card : ℝ) / (4 ^ Fintype.card ι : ℝ)

/-- Expressing `cliffordProb` with any `DecidablePred` instance. -/
theorem cliffordProb_eq_card_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Fin 4) → Prop) [DecidablePred P] :
    cliffordProb P = ((Finset.univ.filter P).card : ℝ) / (4 ^ Fintype.card ι : ℝ) := by
  unfold cliffordProb
  congr 3
  exact @Finset.filter_congr_decidable _ Finset.univ P _ _

/-- `cliffordProb` is always nonnegative. -/
theorem cliffordProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Fin 4) → Prop) : 0 ≤ cliffordProb P := by
  classical
  rw [cliffordProb_eq_card_div]
  positivity

/-- `cliffordProb` is at most `1`. -/
theorem cliffordProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Fin 4) → Prop) : cliffordProb P ≤ 1 := by
  classical
  rw [cliffordProb_eq_card_div]
  have hcard : ((Finset.univ.filter P).card : ℝ) ≤ (4 ^ Fintype.card ι : ℝ) := by
    have h1 : (Finset.univ.filter P).card ≤ Fintype.card (ι → Fin 4) :=
      Finset.card_le_univ _
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  exact (div_le_one (by positivity)).mpr hcard

/-- Complement identity for `cliffordProb`. -/
theorem cliffordProb_not {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Fin 4) → Prop) : cliffordProb (fun c ↦ ¬ P c) = 1 - cliffordProb P := by
  classical
  rw [cliffordProb_eq_card_div, cliffordProb_eq_card_div]
  have hsum :
      (Finset.univ.filter P).card + (Finset.univ.filter (fun c ↦ ¬ P c)).card =
        4 ^ Fintype.card ι := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ι → Fin 4))) P
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h
    exact h
  have hcast :
      ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter (fun c ↦ ¬ P c)).card : ℝ) =
        (4 ^ Fintype.card ι : ℝ) := by
    exact_mod_cast hsum
  have hpos : (4 ^ Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp [hpos]
  linarith

/-- Monotonicity of `cliffordProb`. -/
theorem cliffordProb_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : (ι → Fin 4) → Prop} (h : ∀ c, P c → Q c) : cliffordProb P ≤ cliffordProb Q := by
  classical
  rw [cliffordProb_eq_card_div, cliffordProb_eq_card_div]
  gcongr
  exact h _

/-- Finite union bound for `cliffordProb`. -/
theorem cliffordProb_exists_le_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    (P : α → (ι → Fin 4) → Prop) :
    cliffordProb (fun c ↦ ∃ a ∈ s, P a c) ≤ ∑ a ∈ s, cliffordProb (P a) := by
  classical
  simp_rw [cliffordProb_eq_card_div]
  rw [← Finset.sum_div]
  gcongr
  have hsub :
      Finset.univ.filter (fun c : ι → Fin 4 ↦ ∃ a ∈ s, P a c) ⊆
        s.biUnion (fun a ↦ Finset.univ.filter (P a)) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨a, ha, hP⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, by simp [hP]⟩
  have hnat : (Finset.univ.filter (fun c : ι → Fin 4 ↦ ∃ a ∈ s, P a c)).card ≤
      ∑ a ∈ s, (Finset.univ.filter (P a)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hnat

/-- Binary union bound for `cliffordProb`. -/
theorem cliffordProb_or_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : (ι → Fin 4) → Prop) :
    cliffordProb (fun c ↦ P c ∨ Q c) ≤ cliffordProb P + cliffordProb Q := by
  classical
  rw [cliffordProb_eq_card_div, cliffordProb_eq_card_div, cliffordProb_eq_card_div, ← add_div]
  gcongr
  have hsub :
      Finset.univ.filter (fun c : ι → Fin 4 ↦ P c ∨ Q c) ⊆
        Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc ⊢
    exact hc
  have hnat : (Finset.univ.filter (fun c : ι → Fin 4 ↦ P c ∨ Q c)).card ≤
      (Finset.univ.filter P).card + (Finset.univ.filter Q).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hnat

/-- Reindexing `cliffordProb` along a bijection on `ι → Fin 4`. -/
theorem cliffordProb_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : (ι → Fin 4) ≃ (ι → Fin 4)) (P : (ι → Fin 4) → Prop) :
    cliffordProb (fun c ↦ P (e c)) = cliffordProb P := by
  classical
  rw [cliffordProb_eq_card_div, cliffordProb_eq_card_div]
  congr 1
  exact_mod_cast Finset.card_bij (fun c _ ↦ e c)
    (fun c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun d hd ↦ by
      refine ⟨e.symm d, ?_, e.apply_symm_apply d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hd ⊢
      exact hd)

/-- Expressing `cliffordProb` as the normalized sum of `0`/`1` indicators. -/
theorem cliffordProb_eq_sum_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → Fin 4) → Prop) [DecidablePred P] :
    cliffordProb P = (4 ^ Fintype.card ι : ℝ)⁻¹ * ∑ c : ι → Fin 4, if P c then (1 : ℝ) else 0 := by
  rw [cliffordProb_eq_card_div, div_eq_inv_mul]
  congr 1
  simp only [Finset.sum_boole]

/-! ### Trigonometric polynomials of degree at most 1 and 2 -/

/-- A single-variable real function is a trigonometric polynomial of degree at most 1 if it has
the form `a + b cos x + c sin x` (Appendix A.2). -/
def IsTrigPolyDegOne1D (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ x : ℝ, f x = a + b * Real.cos x + c * Real.sin x

/-- A single-variable real function is a trigonometric polynomial of degree at most 2 if it has
the form `a + b cos x + c sin x + d cos(2x) + e sin(2x)` (Appendix A.1, Eq. (14)). -/
def IsTrigPolyDegTwo1D (f : ℝ → ℝ) : Prop :=
  ∃ a b c d e : ℝ, ∀ x : ℝ,
    f x = a + b * Real.cos x + c * Real.sin x + d * Real.cos (2 * x) + e * Real.sin (2 * x)

/-- A multivariable function `F : (ι → ℝ) → ℝ` is a coordinatewise trigonometric polynomial of
degree at most 1 if fixing all coordinates except `k` yields a degree-`≤ 1` 1D trigonometric
polynomial. -/
def IsTrigPolyDegOne {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ (φ : ι → ℝ) (k : ι), IsTrigPolyDegOne1D (fun t ↦ F (Function.update φ k t))

/-- A multivariable function `F : (ι → ℝ) → ℝ` is a coordinatewise trigonometric polynomial of
degree at most 2 (Appendix A.1). -/
def IsTrigPolyDegTwo {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ (φ : ι → ℝ) (k : ι), IsTrigPolyDegTwo1D (fun t ↦ F (Function.update φ k t))

/-- Characterization of 1D degree-1 trigonometric polynomials. -/
theorem isTrigPolyDegOne1D_iff (f : ℝ → ℝ) :
    IsTrigPolyDegOne1D f ↔ ∃ a b c : ℝ, ∀ x : ℝ, f x = a + b * Real.cos x + c * Real.sin x :=
  Iff.rfl

/-- Characterization of 1D degree-2 trigonometric polynomials. -/
theorem isTrigPolyDegTwo1D_iff (f : ℝ → ℝ) :
    IsTrigPolyDegTwo1D f ↔
      ∃ a b c d e : ℝ, ∀ x : ℝ,
        f x = a + b * Real.cos x + c * Real.sin x + d * Real.cos (2 * x) + e * Real.sin (2 * x) :=
  Iff.rfl

/-- Coordinatewise slice of a degree-1 trigonometric polynomial is 1D degree-1. -/
theorem IsTrigPolyDegOne.slice {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegOne F) (φ : ι → ℝ) (k : ι) :
    IsTrigPolyDegOne1D (fun t ↦ F (Function.update φ k t)) :=
  hF φ k

/-- Coordinatewise slice of a degree-2 trigonometric polynomial is 1D degree-2. -/
theorem IsTrigPolyDegTwo.slice {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegTwo F) (φ : ι → ℝ) (k : ι) :
    IsTrigPolyDegTwo1D (fun t ↦ F (Function.update φ k t)) :=
  hF φ k

/-- Constructing `IsTrigPolyDegOne` from its coordinatewise 1D slices. -/
theorem isTrigPolyDegOne_of_slice {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (h : ∀ (φ : ι → ℝ) (k : ι), IsTrigPolyDegOne1D (fun t ↦ F (Function.update φ k t))) :
    IsTrigPolyDegOne F :=
  h

/-- Constructing `IsTrigPolyDegTwo` from its coordinatewise 1D slices. -/
theorem isTrigPolyDegTwo_of_slice {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (h : ∀ (φ : ι → ℝ) (k : ι), IsTrigPolyDegTwo1D (fun t ↦ F (Function.update φ k t))) :
    IsTrigPolyDegTwo F :=
  h

/-- Every 1D degree-1 trigonometric polynomial has degree at most 2. -/
theorem IsTrigPolyDegOne1D.toDegTwo {f : ℝ → ℝ} (hf : IsTrigPolyDegOne1D f) :
    IsTrigPolyDegTwo1D f := by
  rcases hf with ⟨a, b, c, h⟩
  exact ⟨a, b, c, 0, 0, fun x ↦ by rw [h x]; ring⟩

/-- Every coordinatewise degree-1 trigonometric polynomial has degree at most 2. -/
theorem IsTrigPolyDegOne.toDegTwo {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegOne F) : IsTrigPolyDegTwo F :=
  fun φ k ↦ (hF φ k).toDegTwo

/-- Equivalence of degree-2 trigonometric polynomials with quadratic polynomials in `cos` and `sin`
(Appendix A.1, line 361). -/
theorem isTrigPolyDegTwo1D_iff_quad (f : ℝ → ℝ) :
    IsTrigPolyDegTwo1D f ↔
      ∃ a' b' c' d' e' f' : ℝ, ∀ x : ℝ,
        f x = a' + b' * Real.cos x + c' * Real.sin x + d' * Real.cos x ^ 2 +
          e' * Real.sin x ^ 2 + f' * (Real.cos x * Real.sin x) := by
  constructor
  · rintro ⟨a, b, c, d, e, h⟩
    refine ⟨a - d, b, c, 2 * d, 0, 2 * e, fun x ↦ ?_⟩
    rw [h x, Real.cos_two_mul, Real.sin_two_mul]
    ring
  · rintro ⟨a', b', c', d', e', f', h⟩
    refine ⟨a' + (d' + e') / 2, b', c', (d' - e') / 2, f' / 2, fun x ↦ ?_⟩
    rw [h x, Real.cos_two_mul, Real.sin_two_mul]
    have hcs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    rw [hcs]
    ring

/-- Constants are degree-1 trigonometric polynomials. -/
theorem isTrigPolyDegOne1D_const (c : ℝ) : IsTrigPolyDegOne1D (fun _ ↦ c) :=
  ⟨c, 0, 0, fun _ ↦ by ring⟩

/-- Degree-1 trigonometric polynomials are closed under addition. -/
theorem IsTrigPolyDegOne1D.add {f g : ℝ → ℝ} (hf : IsTrigPolyDegOne1D f)
    (hg : IsTrigPolyDegOne1D g) : IsTrigPolyDegOne1D (fun x ↦ f x + g x) := by
  rcases hf with ⟨a₁, b₁, c₁, h₁⟩
  rcases hg with ⟨a₂, b₂, c₂, h₂⟩
  exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, fun x ↦ by dsimp only; rw [h₁ x, h₂ x]; ring⟩

/-- Degree-1 trigonometric polynomials are closed under subtraction. -/
theorem IsTrigPolyDegOne1D.sub {f g : ℝ → ℝ} (hf : IsTrigPolyDegOne1D f)
    (hg : IsTrigPolyDegOne1D g) : IsTrigPolyDegOne1D (fun x ↦ f x - g x) := by
  rcases hf with ⟨a₁, b₁, c₁, h₁⟩
  rcases hg with ⟨a₂, b₂, c₂, h₂⟩
  exact ⟨a₁ - a₂, b₁ - b₂, c₁ - c₂, fun x ↦ by dsimp only; rw [h₁ x, h₂ x]; ring⟩

/-- Degree-1 trigonometric polynomials are closed under scalar multiplication. -/
theorem IsTrigPolyDegOne1D.const_mul {f : ℝ → ℝ} (r : ℝ) (hf : IsTrigPolyDegOne1D f) :
    IsTrigPolyDegOne1D (fun x ↦ r * f x) := by
  rcases hf with ⟨a, b, c, h⟩
  exact ⟨r * a, r * b, r * c, fun x ↦ by dsimp only; rw [h x]; ring⟩

/-- The product of two 1D degree-1 trigonometric polynomials has degree at most 2. -/
theorem IsTrigPolyDegOne1D.mul {f g : ℝ → ℝ} (hf : IsTrigPolyDegOne1D f)
    (hg : IsTrigPolyDegOne1D g) : IsTrigPolyDegTwo1D (fun x ↦ f x * g x) := by
  rcases hf with ⟨a₁, b₁, c₁, h₁⟩
  rcases hg with ⟨a₂, b₂, c₂, h₂⟩
  rw [isTrigPolyDegTwo1D_iff_quad]
  exact ⟨a₁ * a₂, a₁ * b₂ + b₁ * a₂, a₁ * c₂ + c₁ * a₂, b₁ * b₂, c₁ * c₂,
    b₁ * c₂ + c₁ * b₂, fun x ↦ by rw [h₁ x, h₂ x]; ring⟩

/-- Degree-1 trigonometric polynomials are closed under translation. -/
theorem IsTrigPolyDegOne1D.shift {f : ℝ → ℝ} (hf : IsTrigPolyDegOne1D f) (δ : ℝ) :
    IsTrigPolyDegOne1D (fun x ↦ f (x + δ)) := by
  rcases hf with ⟨a, b, c, h⟩
  refine ⟨a, b * Real.cos δ + c * Real.sin δ, c * Real.cos δ - b * Real.sin δ, fun x ↦ ?_⟩
  dsimp only
  rw [h (x + δ), Real.cos_add, Real.sin_add]
  ring

/-- Every 1D degree-2 trigonometric polynomial is `2π`-periodic. -/
theorem IsTrigPolyDegTwo1D.periodic {f : ℝ → ℝ} (hf : IsTrigPolyDegTwo1D f) (x : ℝ) :
    f (x + 2 * Real.pi) = f x := by
  rcases hf with ⟨a, b, c, d, e, h⟩
  rw [h (x + 2 * Real.pi), h x, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h2 : 2 * (x + 2 * Real.pi) = 2 * x + 2 * Real.pi + 2 * Real.pi := by ring
  rw [h2, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- Every 1D degree-2 trigonometric polynomial is invariant under integer multiples of `2π`. -/
theorem IsTrigPolyDegTwo1D.add_int_mul_two_pi {f : ℝ → ℝ} (hf : IsTrigPolyDegTwo1D f)
    (x : ℝ) (z : ℤ) : f (x + z * (2 * Real.pi)) = f x := by
  have hp : Function.Periodic f (2 * Real.pi) := fun y ↦ hf.periodic y
  simpa [mul_comm] using hp.int_mul z x

/-- Multivariable closure: constant functions have degree at most 1. -/
theorem isTrigPolyDegOne_const {ι : Type*} [DecidableEq ι] (c : ℝ) :
    IsTrigPolyDegOne (fun _ : ι → ℝ ↦ c) :=
  fun _ _ ↦ isTrigPolyDegOne1D_const c

/-- Multivariable closure: sum of degree-1 trigonometric polynomials. -/
theorem IsTrigPolyDegOne.add {ι : Type*} [DecidableEq ι] {F G : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegOne F) (hG : IsTrigPolyDegOne G) :
    IsTrigPolyDegOne (fun φ ↦ F φ + G φ) :=
  fun φ k ↦ (hF φ k).add (hG φ k)

/-- Multivariable closure: difference of degree-1 trigonometric polynomials. -/
theorem IsTrigPolyDegOne.sub {ι : Type*} [DecidableEq ι] {F G : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegOne F) (hG : IsTrigPolyDegOne G) :
    IsTrigPolyDegOne (fun φ ↦ F φ - G φ) :=
  fun φ k ↦ (hF φ k).sub (hG φ k)

/-- Multivariable closure: scalar multiple of a degree-1 trigonometric polynomial. -/
theorem IsTrigPolyDegOne.const_mul {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ} (r : ℝ)
    (hF : IsTrigPolyDegOne F) : IsTrigPolyDegOne (fun φ ↦ r * F φ) :=
  fun φ k ↦ (hF φ k).const_mul r

/-- Multivariable closure: finite sum of degree-1 trigonometric polynomials. -/
theorem isTrigPolyDegOne_sum {ι α : Type*} [DecidableEq ι] (s : Finset α)
    (F : α → (ι → ℝ) → ℝ) (hF : ∀ a ∈ s, IsTrigPolyDegOne (F a)) :
    IsTrigPolyDegOne (fun φ ↦ ∑ a ∈ s, F a φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTrigPolyDegOne_const 0
  | insert a s ha ih =>
    have h1 : IsTrigPolyDegOne (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : IsTrigPolyDegOne (fun φ ↦ ∑ b ∈ s, F b φ) :=
      ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Multivariable closure: product of two degree-1 trigonometric polynomials has degree at most
2. -/
theorem IsTrigPolyDegOne.mul {ι : Type*} [DecidableEq ι] {F G : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegOne F) (hG : IsTrigPolyDegOne G) :
    IsTrigPolyDegTwo (fun φ ↦ F φ * G φ) :=
  fun φ k ↦ (hF φ k).mul (hG φ k)

/-- Multivariable closure: square of a degree-1 trigonometric polynomial has degree at most 2. -/
theorem IsTrigPolyDegOne.sq {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegOne F) : IsTrigPolyDegTwo (fun φ ↦ F φ ^ 2) := by
  have heq : (fun φ ↦ F φ ^ 2) = fun φ ↦ F φ * F φ := funext fun φ ↦ _root_.sq (F φ)
  rw [heq]
  exact hF.mul hF

/-- Multivariable closure: translation of a degree-1 trigonometric polynomial. -/
theorem IsTrigPolyDegOne.shift {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegOne F) (v : ι → ℝ) : IsTrigPolyDegOne (fun φ ↦ F (φ + v)) := by
  intro φ k
  have heq : (fun t ↦ F (Function.update φ k t + v)) =
      fun t ↦ F (Function.update (φ + v) k (t + v k)) := by
    ext t
    congr 1
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [heq]
  exact (hF (φ + v) k).shift (v k)

/-- Multivariable degree-2 closure under addition. -/
theorem IsTrigPolyDegTwo.add {ι : Type*} [DecidableEq ι] {F G : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegTwo F) (hG : IsTrigPolyDegTwo G) :
    IsTrigPolyDegTwo (fun φ ↦ F φ + G φ) := by
  intro φ k
  rcases hF φ k with ⟨a₁, b₁, c₁, d₁, e₁, h₁⟩
  rcases hG φ k with ⟨a₂, b₂, c₂, d₂, e₂, h₂⟩
  refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, e₁ + e₂, fun x ↦ ?_⟩
  have hx1 := h₁ x
  have hx2 := h₂ x
  dsimp only at hx1 hx2 ⊢
  rw [hx1, hx2]
  ring

/-- Multivariable degree-2 closure under scalar multiplication. -/
theorem IsTrigPolyDegTwo.const_mul {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ} (r : ℝ)
    (hF : IsTrigPolyDegTwo F) : IsTrigPolyDegTwo (fun φ ↦ r * F φ) := by
  intro φ k
  rcases hF φ k with ⟨a, b, c, d, e, h⟩
  refine ⟨r * a, r * b, r * c, r * d, r * e, fun x ↦ ?_⟩
  have hx := h x
  dsimp only at hx ⊢
  rw [hx]
  ring

/-- Multivariable degree-2 closure under translation. -/
theorem IsTrigPolyDegTwo.shift {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : IsTrigPolyDegTwo F) (v : ι → ℝ) : IsTrigPolyDegTwo (fun φ ↦ F (φ + v)) := by
  intro φ k
  have heq : (fun t ↦ F (Function.update φ k t + v)) =
      fun t ↦ F (Function.update (φ + v) k (t + v k)) := by
    ext t
    congr 1
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [heq]
  rcases hF (φ + v) k with ⟨a, b, c, d, e, h⟩
  refine ⟨a, b * Real.cos (v k) + c * Real.sin (v k), c * Real.cos (v k) - b * Real.sin (v k),
    d * Real.cos (2 * v k) + e * Real.sin (2 * v k),
    e * Real.cos (2 * v k) - d * Real.sin (2 * v k), fun x ↦ ?_⟩
  have hx := h (x + v k)
  dsimp only at hx ⊢
  rw [hx, Real.cos_add, Real.sin_add]
  have h2 : 2 * (x + v k) = 2 * x + 2 * v k := by ring
  rw [h2, Real.cos_add, Real.sin_add]
  ring

/-! ### 5-point Lagrange trigonometric interpolation and automatic smoothness -/

private noncomputable def trigNode : Fin 5 → ℝ
  | 0 => 0
  | 1 => Real.pi / 2
  | 2 => Real.pi
  | 3 => 3 * Real.pi / 2
  | 4 => Real.pi / 4

private noncomputable def trigBasis : Fin 5 → ℝ → ℝ
  | 0 => fun x ↦
      1 / 4 + 1 / 2 * Real.cos x + 1 / 4 * Real.cos (2 * x) -
        (1 / 4 + Real.sqrt 2 / 4) * Real.sin (2 * x)
  | 1 => fun x ↦
      1 / 4 + 1 / 2 * Real.sin x - 1 / 4 * Real.cos (2 * x) -
        (1 / 4 + Real.sqrt 2 / 4) * Real.sin (2 * x)
  | 2 => fun x ↦
      1 / 4 - 1 / 2 * Real.cos x + 1 / 4 * Real.cos (2 * x) -
        (1 / 4 - Real.sqrt 2 / 4) * Real.sin (2 * x)
  | 3 => fun x ↦
      1 / 4 - 1 / 2 * Real.sin x - 1 / 4 * Real.cos (2 * x) -
        (1 / 4 - Real.sqrt 2 / 4) * Real.sin (2 * x)
  | 4 => fun x ↦ Real.sin (2 * x)

private theorem contDiff_trigBasis (j : Fin 5) : ContDiff ℝ (⊤ : ℕ∞) (trigBasis j) := by
  have hcos : ContDiff ℝ (⊤ : ℕ∞) Real.cos := Real.contDiff_cos
  have hsin : ContDiff ℝ (⊤ : ℕ∞) Real.sin := Real.contDiff_sin
  have hcos2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.cos (2 * x)) :=
    hcos.comp (contDiff_const.mul contDiff_id)
  have hsin2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.sin (2 * x)) :=
    hsin.comp (contDiff_const.mul contDiff_id)
  fin_cases j <;> simp only [trigBasis]
  · exact (((contDiff_const.add (contDiff_const.mul hcos)).add
      (contDiff_const.mul hcos2)).sub (contDiff_const.mul hsin2))
  · exact (((contDiff_const.add (contDiff_const.mul hsin)).sub
      (contDiff_const.mul hcos2)).sub (contDiff_const.mul hsin2))
  · exact (((contDiff_const.sub (contDiff_const.mul hcos)).add
      (contDiff_const.mul hcos2)).sub (contDiff_const.mul hsin2))
  · exact (((contDiff_const.sub (contDiff_const.mul hsin)).sub
      (contDiff_const.mul hcos2)).sub (contDiff_const.mul hsin2))
  · exact hsin2

private theorem abs_trigBasis_le (j : Fin 5) (x : ℝ) : |trigBasis j x| ≤ 3 := by
  have h1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have h2 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have h3 : |Real.cos (2 * x)| ≤ 1 := Real.abs_cos_le_one (2 * x)
  have h4 : |Real.sin (2 * x)| ≤ 1 := Real.abs_sin_le_one (2 * x)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ≤ 2 := by
    have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4s : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have h4' := abs_le.mp h4
  fin_cases j <;> simp only [trigBasis] <;> rw [abs_le] <;> constructor <;> nlinarith

private theorem trigPolyDegTwo1D_lagrange {f : ℝ → ℝ} (hf : IsTrigPolyDegTwo1D f) (x : ℝ) :
    f x = ∑ j : Fin 5, f (trigNode j) * trigBasis j x := by
  rcases hf with ⟨a, b, c, d, e, h⟩
  rw [Fin.sum_univ_five]
  have h0 : f (trigNode 0) = a + b + d := by
    simp only [trigNode, h, Real.cos_zero, Real.sin_zero, mul_zero]; ring
  have h1 : f (trigNode 1) = a + c - d := by
    simp only [trigNode, h, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]; ring
  have h2 : f (trigNode 2) = a - b + d := by
    simp only [trigNode, h, Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.sin_two_pi]; ring
  have h3 : f (trigNode 3) = a - c - d := by
    simp only [trigNode, h]
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hcos6 : Real.cos (2 * (3 * Real.pi / 2)) = -1 := by
      rw [show 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi]
    have hsin6 : Real.sin (2 * (3 * Real.pi / 2)) = 0 := by
      rw [show 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_pi]
    rw [hcos3, hsin3, hcos6, hsin6]; ring
  have h4 : f (trigNode 4) = a + Real.sqrt 2 / 2 * b + Real.sqrt 2 / 2 * c + e := by
    simp only [trigNode, h, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    ring
  rw [h x, h0, h1, h2, h3, h4]
  simp only [trigBasis]
  ring

private theorem trigPolyDegTwo_lagrange_finset {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) (s : Finset ι) (φ : ι → ℝ) :
    F φ =
      ∑ α : s → Fin 5,
        F (fun i ↦ if hi : i ∈ s then trigNode (α ⟨i, hi⟩) else φ i) *
          ∏ i : s, trigBasis (α i) (φ i.1) := by
  induction s using Finset.induction_on generalizing φ with
  | empty =>
    rw [Fintype.sum_unique]
    simp [Finset.univ_eq_empty]
  | insert a s ha ih =>
    have h1 := trigPolyDegTwo1D_lagrange (hF φ a) (φ a)
    have h2 : F φ = ∑ j : Fin 5, F (Function.update φ a (trigNode j)) * trigBasis j (φ a) := by
      simpa only [Function.update_eq_self] using h1
    rw [h2]
    have h3 :
        ∑ j : Fin 5, F (Function.update φ a (trigNode j)) * trigBasis j (φ a) =
          ∑ j : Fin 5,
            (∑ β : s → Fin 5,
              F (fun i ↦ if hi : i ∈ s then trigNode (β ⟨i, hi⟩)
                else Function.update φ a (trigNode j) i) *
                ∏ i : s, trigBasis (β i) (Function.update φ a (trigNode j) i.1)) *
            trigBasis j (φ a) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih (Function.update φ a (trigNode j))]
    rw [h3]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [← Fintype.sum_prod_type']
    let e : (Fin 5 × (s → Fin 5)) ≃ (↑(insert a s) → Fin 5) :=
      { toFun := fun p i ↦ if hia : i.1 = a then p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩
        invFun := fun α ↦ (α ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ α ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := by
          rintro ⟨j, β⟩
          ext
          · simp
          · rename_i i
            have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
            simp [hne]
        right_inv := by
          intro α
          ext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia] }
    refine Fintype.sum_equiv e _ _ fun ⟨j, β⟩ ↦ ?_
    have harg :
        (fun i ↦ if hi : i ∈ s then trigNode (β ⟨i, hi⟩)
          else Function.update φ a (trigNode j) i) =
        (fun i ↦ if hi : i ∈ insert a s then trigNode (e (j, β) ⟨i, hi⟩) else φ i) := by
      ext i
      by_cases hia : i = a
      · subst hia
        simp [ha, e]
      · by_cases his : i ∈ s
        · simp [hia, his, e]
        · simp [hia, his]
    rw [harg]
    congr 1
    let a₀ : ↑(insert a s) := ⟨a, Finset.mem_insert_self a s⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀), mul_comm]
    have ha₀ : trigBasis (e (j, β) a₀) (φ a₀.1) = trigBasis j (φ a) := by simp [e, a₀]
    rw [ha₀]
    congr 1
    refine Finset.prod_bij (fun (i : s) _ ↦ (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : ↑(insert a s)))
      (fun i _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ ha (by
        have hval : i.1 = a := congrArg Subtype.val h
        exact hval ▸ i.2), Finset.mem_univ _⟩)
      (fun i₁ _ i₂ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := (· ∈ insert a s))) h))
      (fun i hi ↦ ?_)
      (fun i _ ↦ ?_)
    · have hne : i.1 ≠ a := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)
      exact ⟨⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hne⟩, Finset.mem_univ _,
        Subtype.ext rfl⟩
    · have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
      simp [e, hne]

private theorem trigPolyDegTwo_lagrange_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) (φ : ι → ℝ) :
    F φ = ∑ α : ι → Fin 5, F (fun i ↦ trigNode (α i)) * ∏ i : ι, trigBasis (α i) (φ i) := by
  have h := trigPolyDegTwo_lagrange_finset hF Finset.univ φ
  let e : (↥(Finset.univ : Finset ι) → Fin 5) ≃ (ι → Fin 5) :=
    { toFun := fun α i ↦ α ⟨i, Finset.mem_univ i⟩
      invFun := fun β i ↦ β i.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [h]
  refine Fintype.sum_equiv e _ _ fun α ↦ ?_
  congr 1
  · congr 1
    ext i
    simp [e]
  · refine Finset.prod_bij (fun i _ ↦ i.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i _ ↦ ⟨⟨i, Finset.mem_univ i⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

private theorem contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.prod_insert ha] using h1.mul h2

/-- Every coordinatewise degree-2 trigonometric polynomial is infinitely differentiable
(`ContDiff ℝ ⊤`). -/
theorem IsTrigPolyDegTwo.contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) : ContDiff ℝ (⊤ : ℕ∞) F := by
  have heq : F = fun φ ↦
      ∑ α : ι → Fin 5, F (fun i ↦ trigNode (α i)) * ∏ i : ι, trigBasis (α i) (φ i) :=
    funext (trigPolyDegTwo_lagrange_expansion hF)
  rw [heq]
  refine ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_finset_prod Finset.univ
    (fun i (φ : ι → ℝ) ↦ trigBasis (α i) (φ i)) fun i _ ↦ ?_)
  exact (contDiff_trigBasis (α i)).comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)

/-- Every coordinatewise degree-2 trigonometric polynomial is continuous. -/
theorem IsTrigPolyDegTwo.continuous {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) : Continuous F := by
  let _ := Fintype.ofFinite ι
  exact hF.contDiff.continuous

/-- Every coordinatewise degree-2 trigonometric polynomial is globally bounded. -/
theorem IsTrigPolyDegTwo.bounded {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) : ∃ B : ℝ, ∀ φ : ι → ℝ, |F φ| ≤ B := by
  let _ := Fintype.ofFinite ι
  refine ⟨∑ α : ι → Fin 5, |F (fun i ↦ trigNode (α i))| * 3 ^ Fintype.card ι, fun φ ↦ ?_⟩
  rw [trigPolyDegTwo_lagrange_expansion hF φ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [abs_mul, Finset.abs_prod]
  have hprod : ∏ i : ι, |trigBasis (α i) (φ i)| ≤ (3 : ℝ) ^ Fintype.card ι := by
    calc
      ∏ i : ι, |trigBasis (α i) (φ i)| ≤ ∏ _i : ι, (3 : ℝ) := by
        gcongr with i _
        exact abs_trigBasis_le (α i) (φ i)
      _ = (3 : ℝ) ^ Fintype.card ι := by simp
  exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

/-- Every coordinatewise degree-2 trigonometric polynomial is integrable under any finite
measure. -/
theorem IsTrigPolyDegTwo.integrable {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] :
    Integrable F μ := by
  rcases hF.bounded with ⟨B, hB⟩
  exact Integrable.of_bound hF.continuous.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun φ ↦ by simpa [Real.norm_eq_abs] using hB φ)

/-- Every coordinatewise degree-2 trigonometric polynomial belongs to `L²` under any finite
measure. -/
theorem IsTrigPolyDegTwo.memLp_two {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] :
    MemLp F 2 μ := by
  rcases hF.bounded with ⟨B, hB⟩
  exact MemLp.of_bound hF.continuous.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun φ ↦ by simpa [Real.norm_eq_abs] using hB φ)

/-! ### Lemma 1: Averaging over Clifford points -/

private theorem integral_cos_two_mul_zero_two_pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * x) = 0 := by
  have h := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ))
    (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num)
  rw [h, integral_cos, mul_zero, Real.sin_zero,
    show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_two_pi, sub_self, smul_zero]

private theorem integral_sin_two_mul_zero_two_pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * x) = 0 := by
  have h := intervalIntegral.integral_comp_mul_left (f := Real.sin) (a := (0 : ℝ))
    (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num)
  rw [h, integral_sin, mul_zero, Real.cos_zero,
    show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_two_pi, sub_self, smul_zero]

/-- Single-variable uniform average of a degree-2 trigonometric polynomial equals its constant term
`a` (Appendix A.1, line 363). -/
theorem integral_uniformAngleMeasure_trigPolyDegTwo1D {a b c d e : ℝ} :
    ∫ x, (a + b * Real.cos x + c * Real.sin x + d * Real.cos (2 * x) + e * Real.sin (2 * x))
      ∂uniformAngleMeasure = a := by
  rw [integral_uniformAngleMeasure]
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ a) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hc2 : IntervalIntegrable (fun x : ℝ ↦ b * Real.cos x) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.const_mul b).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun x : ℝ ↦ c * Real.sin x) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.const_mul c).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun x : ℝ ↦ d * Real.cos (2 * x)) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul d).intervalIntegrable
      _ _
  have hc5 : IntervalIntegrable (fun x : ℝ ↦ e * Real.sin (2 * x)) volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul e).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_add (((hc1.add hc2).add hc3).add hc4) hc5,
    intervalIntegral.integral_add ((hc1.add hc2).add hc3) hc4,
    intervalIntegral.integral_add (hc1.add hc2) hc3,
    intervalIntegral.integral_add hc1 hc2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos, integral_sin, integral_cos_two_mul_zero_two_pi,
    integral_sin_two_mul_zero_two_pi]
  simp only [sub_zero, smul_eq_mul, Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi,
    Real.cos_zero, sub_self, mul_zero, add_zero]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- Single-variable Clifford average of a degree-2 trigonometric polynomial equals its constant
term `a`. -/
theorem integral_cliffordAngleMeasure_trigPolyDegTwo1D {a b c d e : ℝ} :
    ∫ x, (a + b * Real.cos x + c * Real.sin x + d * Real.cos (2 * x) + e * Real.sin (2 * x))
      ∂cliffordAngleMeasure = a := by
  rw [integral_cliffordAngleMeasure, Fin.sum_univ_four]
  simp only [cliffordAngle_zero, cliffordAngle_one, cliffordAngle_two, cliffordAngle_three,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi, Real.sin_pi, mul_zero, Real.cos_two_pi, Real.sin_two_pi]
  have h21 : 2 * (Real.pi / 2) = Real.pi := by ring
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hcos6 : Real.cos (2 * (3 * Real.pi / 2)) = -1 := by
    rw [show 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi]
  have hsin6 : Real.sin (2 * (3 * Real.pi / 2)) = 0 := by
    rw [show 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi]
  rw [h21, Real.cos_pi, Real.sin_pi, hcos3, hsin3, hcos6, hsin6]
  ring

/-- Single-variable Lemma 1: for any 1D degree-2 trigonometric polynomial, uniform averaging over
`[0, 2π]` agrees with Clifford averaging over `{0, π/2, π, 3π/2}`. -/
theorem lemma_avg_clifford_1D {f : ℝ → ℝ} (hf : IsTrigPolyDegTwo1D f) :
    ∫ x, f x ∂uniformAngleMeasure = ∫ x, f x ∂cliffordAngleMeasure := by
  rcases hf with ⟨a, b, c, d, e, h⟩
  have heq : f = fun x ↦
      a + b * Real.cos x + c * Real.sin x + d * Real.cos (2 * x) + e * Real.sin (2 * x) :=
    funext h
  rw [heq, integral_uniformAngleMeasure_trigPolyDegTwo1D,
    integral_cliffordAngleMeasure_trigPolyDegTwo1D]

/-- **Lemma 1 (Averaging over Clifford points):**
For any coordinatewise degree-$\le 2$ trigonometric polynomial `F : (ι → ℝ) → ℝ`, its uniform
expectation over `[0, 2π]^ι` equals its uniform average over the `4^|ι|` Clifford points. -/
theorem lemma_avg_clifford {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) :
    ∫ φ, F φ ∂uniformAnglePiMeasure ι =
      (4 ^ Fintype.card ι : ℝ)⁻¹ * ∑ c : ι → Fin 4, F (cliffordPoint c) := by
  rw [← integral_cliffordPiMeasure]
  let μ : ι → Measure ℝ := fun _ ↦ uniformAngleMeasure
  let ν : ι → Measure ℝ := fun _ ↦ cliffordAngleMeasure
  have hdiff : |∫ φ, F φ ∂Measure.pi μ - ∫ φ, F φ ∂Measure.pi ν| ≤ ∑ _t : ι, (0 : ℝ) := by
    refine MeasureTheory.abs_integral_pi_sub_le_sum μ ν (fun _ ↦ 0) fun s t ht ↦ ?_
    have hint : ∀ u : Finset ι, Integrable F (Measure.pi (u.piecewise ν μ)) := fun u ↦ by
      have : ∀ i, IsProbabilityMeasure (u.piecewise ν μ i) :=
        MeasureTheory.isProbabilityMeasure_piecewise μ ν u
      exact hF.integrable _
    rw [MeasureTheory.integral_pi_piecewise_insert_sub μ ν ht hint]
    have hzero :
        ∀ v : ι → ℝ,
          ∫ z, F (Function.update v t z) ∂ν t - ∫ z, F (Function.update v t z) ∂μ t = 0 :=
      fun v ↦ sub_eq_zero.mpr (lemma_avg_clifford_1D (hF v t)).symm
    simp only [hzero, integral_zero, abs_zero, le_refl]
  simp only [Finset.sum_const_zero] at hdiff
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff)

/-- Translation invariance of the uniform expectation for coordinatewise degree-2 trigonometric
polynomials. -/
theorem integral_uniformAnglePiMeasure_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) (v : ι → ℝ) :
    ∫ φ, F (φ + v) ∂uniformAnglePiMeasure ι = ∫ φ, F φ ∂uniformAnglePiMeasure ι := by
  have h1D : ∀ (f : ℝ → ℝ) (δ : ℝ), IsTrigPolyDegTwo1D f →
      ∫ x, f (x + δ) ∂uniformAngleMeasure = ∫ x, f x ∂uniformAngleMeasure := by
    intro f δ ⟨a, b, c, d, e, hf⟩
    have hf1 : (fun x ↦ f (x + δ)) = fun x ↦
        a + (b * Real.cos δ + c * Real.sin δ) * Real.cos x +
          (c * Real.cos δ - b * Real.sin δ) * Real.sin x +
          (d * Real.cos (2 * δ) + e * Real.sin (2 * δ)) * Real.cos (2 * x) +
          (e * Real.cos (2 * δ) - d * Real.sin (2 * δ)) * Real.sin (2 * x) := by
      ext x
      rw [hf (x + δ), Real.cos_add, Real.sin_add, show 2 * (x + δ) = 2 * x + 2 * δ by ring,
        Real.cos_add, Real.sin_add]
      ring
    have hf0 : f = fun x ↦
        a + b * Real.cos x + c * Real.sin x + d * Real.cos (2 * x) + e * Real.sin (2 * x) :=
      funext hf
    rw [hf1, hf0, integral_uniformAngleMeasure_trigPolyDegTwo1D,
      integral_uniformAngleMeasure_trigPolyDegTwo1D]
  have hstep : ∀ (s : Finset ι),
      ∫ φ, F (φ + fun i ↦ if i ∈ s then v i else 0) ∂uniformAnglePiMeasure ι =
        ∫ φ, F φ ∂uniformAnglePiMeasure ι := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hz : (fun _ : ι ↦ (0 : ℝ)) = 0 := rfl
      simp only [Finset.notMem_empty, ↓reduceIte, hz, add_zero]
    | insert t s ht ih =>
      let G : (ι → ℝ) → ℝ := fun φ ↦ F (φ + fun i ↦ if i ∈ insert t s then v i else 0)
      let H : (ι → ℝ) → ℝ := fun φ ↦ F (φ + fun i ↦ if i ∈ s then v i else 0)
      have hG_deg : IsTrigPolyDegTwo G := hF.shift _
      have hH_deg : IsTrigPolyDegTwo H := hF.shift _
      change ∫ φ, G φ ∂uniformAnglePiMeasure ι = ∫ φ, F φ ∂uniformAnglePiMeasure ι
      rw [← ih]
      change ∫ φ, G φ ∂Measure.pi (fun _ : ι ↦ uniformAngleMeasure) =
        ∫ φ, H φ ∂Measure.pi (fun _ : ι ↦ uniformAngleMeasure)
      rw [← MeasureTheory.integral_integral_update (fun _ : ι ↦ uniformAngleMeasure)
            (hG_deg.integrable _) t,
          ← MeasureTheory.integral_integral_update (fun _ : ι ↦ uniformAngleMeasure)
            (hH_deg.integrable _) t]
      refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
      dsimp only
      have harg : (fun z ↦ G (Function.update φ t z)) =
          fun z ↦ H (Function.update φ t (z + v t)) := by
        ext z
        simp only [G, H]
        congr 1
        ext i
        by_cases hit : i = t
        · subst hit; simp [ht]
        · simp [hit]
      rw [harg]
      exact h1D (fun z ↦ H (Function.update φ t z)) (v t) (hH_deg φ t)
  have huniv : (fun i : ι ↦ if i ∈ (Finset.univ : Finset ι) then v i else 0) = v := by
    ext i; simp
  simpa only [huniv] using hstep Finset.univ

/-- Iterated integration (Fubini) along a single coordinate `r` under `uniformAnglePiMeasure`. -/
theorem integral_uniformAnglePiMeasure_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegTwo F) (r : ι) :
    ∫ φ, F φ ∂uniformAnglePiMeasure ι =
      ∫ φ, (∫ t, F (Function.update φ r t) ∂uniformAngleMeasure) ∂uniformAnglePiMeasure ι := by
  change ∫ φ, F φ ∂Measure.pi (fun _ : ι ↦ uniformAngleMeasure) =
    ∫ φ, (∫ t, F (Function.update φ r t) ∂uniformAngleMeasure)
      ∂Measure.pi (fun _ : ι ↦ uniformAngleMeasure)
  exact (MeasureTheory.integral_integral_update (fun _ : ι ↦ uniformAngleMeasure)
    (hF.integrable _) r).symm

/-- Variance of a coordinatewise degree-1 trigonometric polynomial equals the Clifford average of
`(F - E[F])^2` (Eq. (5)). -/
theorem variance_eq_clifford_avg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) :
    variance F (uniformAnglePiMeasure ι) =
      (4 ^ Fintype.card ι : ℝ)⁻¹ *
        ∑ c : ι → Fin 4, (F (cliffordPoint c) - ∫ φ, F φ ∂uniformAnglePiMeasure ι) ^ 2 := by
  have hF2 : IsTrigPolyDegTwo F := hF.toDegTwo
  rw [variance_eq_integral hF2.continuous.measurable.aemeasurable]
  have hsub : IsTrigPolyDegOne (fun φ ↦ F φ - ∫ ψ, F ψ ∂uniformAnglePiMeasure ι) :=
    hF.sub (isTrigPolyDegOne_const _)
  exact lemma_avg_clifford hsub.sq

/-- Chebyshev concentration inequality for a coordinatewise degree-1 trigonometric polynomial
(Eq. (3)). -/
theorem chebyshev_uniformAnglePiMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) {ε : ℝ} (hε : 0 < ε) :
    uniformAnglePiMeasure ι {φ | ε ≤ |F φ - ∫ ψ, F ψ ∂uniformAnglePiMeasure ι|} ≤
      ENNReal.ofReal (variance F (uniformAnglePiMeasure ι) / ε ^ 2) :=
  meas_ge_le_variance_div_sq (hF.toDegTwo.memLp_two _) hε

/-- Markov second-moment tail bound for any coordinatewise degree-1 trigonometric polynomial. -/
theorem markov_sq_uniformAnglePiMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) {ε : ℝ} (hε : 0 < ε) :
    uniformAnglePiMeasure ι {φ | ε < |F φ|} ≤
      ENNReal.ofReal ((∫ φ, F φ ^ 2 ∂uniformAnglePiMeasure ι) / ε ^ 2) := by
  have hsq : IsTrigPolyDegTwo (fun φ ↦ F φ ^ 2) := hF.sq
  have hle : {φ : ι → ℝ | ε < |F φ|} ⊆ {φ : ι → ℝ | ε ^ 2 ≤ F φ ^ 2} := by
    intro φ hφ
    simp only [Set.mem_ofPred_eq] at hφ ⊢
    nlinarith [abs_nonneg (F φ), sq_abs (F φ)]
  refine (measure_mono hle).trans ?_
  have hnn : ∀ φ, 0 ≤ F φ ^ 2 := fun φ ↦ sq_nonneg _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn)
    (hsq.integrable (uniformAnglePiMeasure ι)) (ε ^ 2)
  have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
  have hreal : (uniformAnglePiMeasure ι).real {φ | ε ^ 2 ≤ F φ ^ 2} ≤
      (∫ φ, F φ ^ 2 ∂uniformAnglePiMeasure ι) / ε ^ 2 := by
    rw [le_div_iff₀' hε2]
    exact hmarkov
  have hfin : uniformAnglePiMeasure ι {φ | ε ^ 2 ≤ F φ ^ 2} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal

end Papers.arxiv_2405_05332
