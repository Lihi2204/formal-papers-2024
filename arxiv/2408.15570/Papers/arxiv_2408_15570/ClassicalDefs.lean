module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Classical Oracle Framework, Technical Facts, and Algorithm Minimax Theorem

This module formalizes the classical distributional (`D`) and classical randomized (`R`) oracle
complexity framework of Daiki Suruga, *Direct sum theorems beyond query complexity*
(`arXiv:2408.15570v1`), covering Section 2.1 (`Preliminaries.tex`), Section 3 (`Technical.tex`,
Facts 1–3), and Appendix B (`Appendix.tex`, `Prop_minimax`, `Lem_finite_minimax`,
`Lem_inf_minimax`).

## Main definitions

* `Papers.arxiv_2408_15570.ClassicalOracle`: continuous family `N_Θ = {p_θ(y | x)}` of finite
  row-stochastic transition matrices indexed by a parameter space `Θ`.
* `Papers.arxiv_2408_15570.OracleTree`: finite-depth deterministic adaptive oracle decision tree.
* `Papers.arxiv_2408_15570.ClassicalAlg`: randomized classical adaptive oracle algorithm with
  finite worst-case query bound `|π|` and arbitrary Borel probability space of private randomness
  (supporting both discrete and continuous random variables as well as private input sampling).
* `Papers.arxiv_2408_15570.DistProblem`, `Papers.arxiv_2408_15570.RandProblem`: classical
  distributional (`P_D = (F_Θ, N_Θ, μ)`) and randomized (`P_R = (F_Θ, N_Θ)`) oracle problems with
  target subsets `F_θ ⊆ ℝ^d` (`EuclideanSpace ℝ (Fin d)`).
* `Papers.arxiv_2408_15570.DistProblem.worst`, `Papers.arxiv_2408_15570.DistProblem.exp`,
  `Papers.arxiv_2408_15570.RandProblem.worst`, `Papers.arxiv_2408_15570.RandProblem.exp`,
  `Papers.arxiv_2408_15570.RandProblem.expDual`: complexities `D`, `D̄`, `R`, `R̄`, `R̄_D` on
  `[P_C, ε]`, `[P_C, ε]^n`, and `[P_C^n, ε]`.

## Main results

* `Papers.arxiv_2408_15570.fact_compactSpace_probabilityMeasure`: Fact 1 (`Technical.tex:11`).
* `Papers.arxiv_2408_15570.fact_dirac_mem_probabilityMeasures`: Fact 2 (`Technical.tex:15`),
  together with finite-space integration `Papers.arxiv_2408_15570.integral_fintype_prob`.
* `Papers.arxiv_2408_15570.fact_continuous_expectedCost`,
  `Papers.arxiv_2408_15570.fact_continuous_stdDev`: Fact 3 (`Technical.tex:19`,
  `Fact_conti_expe`).
* `Papers.arxiv_2408_15570.lem_finite_minimax`, `Papers.arxiv_2408_15570.lem_inf_minimax`,
  `Papers.arxiv_2408_15570.prop_minimax`: Appendix B minimax theorem (`Appendix.tex:36–88`),
  yielding `Papers.arxiv_2408_15570.randExp_eq_randExpDual` (`R̄([P_R, ε]) = R̄_D([P_R, ε])`).
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Section 3: Probability measures on compact metric spaces (Facts 1 & 2) -/

/-- **Fact 1** (`Technical.tex:11–13`): For any compact metric space `Θ`, the space `P(Θ)` of Borel
probability measures on `Θ` is compact with respect to the weak-`*` topology. -/
theorem fact_compactSpace_probabilityMeasure (Θ : Type*) [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] :
    CompactSpace (ProbabilityMeasure Θ) := by
  rw [← isCompact_univ_iff]
  have hcomp :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (E := Θ)
      (u := fun _ : ℕ ↦ (0 : ℝ≥0)) (K := fun _ : ℕ ↦ (univ : Set Θ))
      tendsto_const_nhds (fun _ ↦ isCompact_univ) (Or.inr fun _ _ _ ↦ Subset.rfl)
  convert hcomp using 1
  ext μ
  simp

/-- The Dirac Borel probability measure `δ_{θ₀} ∈ P(Θ)` concentrated at `θ₀ ∈ Θ`. -/
@[expose] noncomputable def diracProb {Θ : Type*} [MeasurableSpace Θ] (θ₀ : Θ) :
    ProbabilityMeasure Θ :=
  ⟨Measure.dirac θ₀, Measure.dirac.isProbabilityMeasure⟩

/-- Underlying measure of `diracProb θ₀` is `Measure.dirac θ₀`. -/
@[simp]
theorem coe_diracProb {Θ : Type*} [MeasurableSpace Θ] (θ₀ : Θ) :
    (diracProb θ₀ : Measure Θ) = Measure.dirac θ₀ := by
  rfl

/-- **Fact 2** (`Technical.tex:15–17`): For any `θ₀ ∈ Θ`, the Dirac measure `δ_{θ₀}` belongs to
`P(Θ)` and integrates every function by evaluation at `θ₀`. -/
theorem fact_dirac_mem_probabilityMeasures {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (θ₀ : Θ) :
    diracProb θ₀ ∈ (univ : Set (ProbabilityMeasure Θ)) ∧
      (diracProb θ₀ : Measure Θ) = Measure.dirac θ₀ ∧
      ∀ f : Θ → ℝ, ∫ θ, f θ ∂(diracProb θ₀ : Measure Θ) = f θ₀ :=
  ⟨mem_univ _, rfl, fun f ↦ integral_dirac f θ₀⟩

private theorem measure_sum_apply {Θ ι : Type*} [MeasurableSpace Θ]
    (s : Finset ι) (m : ι → Measure Θ) (A : Set Θ) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [sum_insert ha, ih]

/-- Finite convex mixture (barycenter) `∑_{μ ∈ G} v(μ) μ ∈ P(Θ)` of probability measures. -/
noncomputable def mixProb {Θ : Type*} [MeasurableSpace Θ]
    (G : Finset (ProbabilityMeasure Θ)) (v : ProbabilityMeasure Θ → ℝ)
    (hv0 : ∀ μ ∈ G, 0 ≤ v μ) (hv1 : ∑ μ ∈ G, v μ = 1) :
    ProbabilityMeasure Θ :=
  ⟨∑ μ ∈ G, ENNReal.ofReal (v μ) • (μ : Measure Θ), by
    refine ⟨?_⟩
    rw [measure_sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hv0, hv1, ENNReal.ofReal_one]⟩

private theorem integral_finset_sum_measure_aux {Θ : Type*} [MeasurableSpace Θ] {ι : Type*}
    (s : Finset ι) (m : ι → Measure Θ) {f : Θ → ℝ} (hf : ∀ i ∈ s, Integrable f (m i)) :
    ∫ θ, f θ ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ θ, f θ ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum_int : Integrable f (∑ i ∈ s, m i) := by
      have : ∀ t : Finset ι, (∀ i ∈ t, Integrable f (m i)) → Integrable f (∑ i ∈ t, m i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp [integrable_zero_measure]
        | @insert b t hb iht =>
          intro ht
          rw [sum_insert hb]
          exact (ht b (mem_insert_self b t)).add_measure
            (iht fun i hi ↦ ht i (mem_insert_of_mem hi))
      exact this s fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, integral_add_measure (hf a (mem_insert_self a s)) hsum_int,
      ih fun i hi ↦ hf i (mem_insert_of_mem hi), sum_insert ha]

/-- Integral of a continuous function on compact `Θ` against a finite mixture `mixProb G v`. -/
theorem integral_mixProb {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (G : Finset (ProbabilityMeasure Θ)) (v : ProbabilityMeasure Θ → ℝ)
    (hv0 : ∀ μ ∈ G, 0 ≤ v μ) (hv1 : ∑ μ ∈ G, v μ = 1)
    {f : Θ → ℝ} (hf : Continuous f) :
    ∫ θ, f θ ∂(mixProb G v hv0 hv1 : Measure Θ) =
      ∑ μ ∈ G, v μ * ∫ θ, f θ ∂(μ : Measure Θ) := by
  have hint : ∀ m : Measure Θ, IsFiniteMeasure m → Integrable f m :=
    fun _ _ ↦ hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  change ∫ θ, f θ ∂(∑ μ ∈ G, ENNReal.ofReal (v μ) • (μ : Measure Θ)) = _
  rw [integral_finset_sum_measure_aux G _ fun μ _ ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal (v μ) • (μ : Measure Θ)) := ⟨by simp⟩
    exact hint _ this]
  refine sum_congr rfl fun μ hμ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hv0 μ hμ), smul_eq_mul]

/-- A subset `U ⊆ P(Θ)` is convex if it is closed under finite probability mixtures. -/
@[expose] def IsProbConvex {Θ : Type*} [MeasurableSpace Θ] (U : Set (ProbabilityMeasure Θ)) :
    Prop :=
  ∀ (G : Finset (ProbabilityMeasure Θ)), G.Nonempty → (G : Set (ProbabilityMeasure Θ)) ⊆ U →
    ∀ (v : ProbabilityMeasure Θ → ℝ) (hv0 : ∀ μ ∈ G, 0 ≤ v μ) (hv1 : ∑ μ ∈ G, v μ = 1),
      mixProb G v hv0 hv1 ∈ U

/-- The full space `P(Θ)` of Borel probability measures is convex. -/
theorem isProbConvex_univ {Θ : Type*} [MeasurableSpace Θ] :
    IsProbConvex (Set.univ : Set (ProbabilityMeasure Θ)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Two-point convex combination `(1 - t) μ + t ν` in `P(Θ)` for `t ∈ [0, 1]`. -/
noncomputable def mixProbTwo {Θ : Type*} [MeasurableSpace Θ]
    (μ ν : ProbabilityMeasure Θ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ProbabilityMeasure Θ :=
  ⟨ENNReal.ofReal (1 - t) • (μ : Measure Θ) + ENNReal.ofReal t • (ν : Measure Θ), by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- Real measure of any set under `mixProbTwo μ ν`. -/
theorem mixProbTwo_real_apply {Θ : Type*} [MeasurableSpace Θ]
    (μ ν : ProbabilityMeasure Θ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : Set Θ) :
    (mixProbTwo μ ν ht0 ht1 : Measure Θ).real s =
      (1 - t) * (μ : Measure Θ).real s + t * (ν : Measure Θ).real s := by
  have h1 : ENNReal.ofReal (1 - t) * (μ : Measure Θ) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h2 : ENNReal.ofReal t * (ν : Measure Θ) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simp [mixProbTwo, Measure.real, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0]

/-- Integral of any function on a finite space (or continuous function on compact `Θ`) against
`mixProbTwo μ ν`. -/
theorem integral_mixProbTwo {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (μ ν : ProbabilityMeasure Θ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {f : Θ → ℝ} (hf : Continuous f) :
    ∫ θ, f θ ∂(mixProbTwo μ ν ht0 ht1 : Measure Θ) =
      (1 - t) * (∫ θ, f θ ∂(μ : Measure Θ)) + t * (∫ θ, f θ ∂(ν : Measure Θ)) := by
  have hint : ∀ m : Measure Θ, IsFiniteMeasure m → Integrable f m :=
    fun _ _ ↦ hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 : IsFiniteMeasure (ENNReal.ofReal (1 - t) • (μ : Measure Θ)) := ⟨by simp⟩
  have h2 : IsFiniteMeasure (ENNReal.ofReal t • (ν : Measure Θ)) := ⟨by simp⟩
  change ∫ θ, f θ ∂(ENNReal.ofReal (1 - t) • (μ : Measure Θ) +
    ENNReal.ofReal t • (ν : Measure Θ)) = _
  rw [integral_add_measure (hint _ h1) (hint _ h2),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0]
  simp [smul_eq_mul]

/-- The uniform probability measure `U_Θ ∈ P(Θ)` on a finite nonempty measurable space. -/
@[expose] noncomputable def uniformProb (Θ : Type*) [Fintype Θ] [Nonempty Θ]
    [MeasurableSpace Θ] : ProbabilityMeasure Θ :=
  ⟨∑ θ : Θ, ((Fintype.card Θ : ℝ≥0∞)⁻¹) • Measure.dirac θ, by
    refine ⟨?_⟩
    rw [measure_sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, sum_const, card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩

/-- Every singleton has mass `1 / |Θ|` under `uniformProb Θ`. -/
theorem uniformProb_real_singleton {Θ : Type*} [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (θ₀ : Θ) :
    (uniformProb Θ : Measure Θ).real {θ₀} = 1 / (Fintype.card Θ : ℝ) := by
  classical
  have hval : (uniformProb Θ : Measure Θ) {θ₀} = (Fintype.card Θ : ℝ≥0∞)⁻¹ := by
    change (∑ θ : Θ, ((Fintype.card Θ : ℝ≥0∞)⁻¹) • Measure.dirac θ) {θ₀} = _
    rw [measure_sum_apply]
    simp [Measure.dirac_apply' _ (measurableSet_singleton θ₀), Set.indicator_singleton,
      Pi.single_apply]
  rw [Measure.real, hval, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Product probability measure `μ₁ × ⋯ × μ_n ∈ P(Θ^n)`. -/
@[expose] noncomputable def piProb {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (μ : Fin n → ProbabilityMeasure Θ) : ProbabilityMeasure (Fin n → Θ) :=
  ⟨Measure.pi fun i ↦ (μ i : Measure Θ), inferInstance⟩

/-- Underlying measure of `piProb μ` is `Measure.pi`. -/
@[simp]
theorem coe_piProb {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (μ : Fin n → ProbabilityMeasure Θ) :
    (piProb μ : Measure (Fin n → Θ)) = Measure.pi fun i ↦ (μ i : Measure Θ) := by
  rfl

/-- The `n`-fold i.i.d. product probability measure `μ^n ∈ P(Θ^n)`. -/
@[expose] noncomputable def iidProb {Θ : Type*} [MeasurableSpace Θ] (n : ℕ)
    (μ : ProbabilityMeasure Θ) : ProbabilityMeasure (Fin n → Θ) :=
  piProb fun _ : Fin n ↦ μ

/-- Underlying measure of `iidProb n μ` is the i.i.d. product measure. -/
@[simp]
theorem coe_iidProb {Θ : Type*} [MeasurableSpace Θ] (n : ℕ) (μ : ProbabilityMeasure Θ) :
    (iidProb n μ : Measure (Fin n → Θ)) = Measure.pi fun _ : Fin n ↦ (μ : Measure Θ) := by
  rfl

/-- Sum of singleton masses equals `1` for any probability measure on a finite space. -/
theorem sum_measureReal_singleton {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : ProbabilityMeasure Θ) :
    ∑ θ : Θ, (μ : Measure Θ).real {θ} = 1 := by
  have huniv : (univ : Set Θ) = ⋃ θ ∈ (univ : Finset Θ), ({θ} : Set Θ) := by ext; simp
  rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a), ← huniv]
  simp [Measure.real]

/-- Integral of any function on a finite space against `μ ∈ P(Θ)` is a finite weighted sum. -/
theorem integral_fintype_prob {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : ProbabilityMeasure Θ) (f : Θ → ℝ) :
    ∫ θ, f θ ∂(μ : Measure Θ) = ∑ θ : Θ, (μ : Measure Θ).real {θ} * f θ := by
  simp [integral_fintype]

/-- Finite support `{θ ∈ Θ | μ({θ}) > 0}` of a probability measure on a finite space `Θ`. -/
@[expose] noncomputable def probSupport {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    (μ : ProbabilityMeasure Θ) : Finset Θ :=
  Finset.univ.filter fun θ ↦ 0 < (μ : Measure Θ).real {θ}

/-- The support of a probability measure on a finite space is nonempty. -/
theorem probSupport_nonempty {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : ProbabilityMeasure Θ) :
    (probSupport μ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ θ : Θ, (μ : Measure Θ).real {θ} = 0 := fun θ ↦ by
    have hnot : θ ∉ probSupport μ := by simp [hemp]
    simp only [probSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm hnot measureReal_nonneg
  have hsum := sum_measureReal_singleton μ
  simp [hzero] at hsum

/-- Minimum positive atom probability `μ_min := min_{θ ∈ supp μ} μ(θ)` on a finite space `Θ`. -/
@[expose] noncomputable def minSupportProb {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : ProbabilityMeasure Θ) : ℝ :=
  (probSupport μ).inf' (probSupport_nonempty μ) fun θ ↦ (μ : Measure Θ).real {θ}

/-- `μ_min` is strictly positive. -/
theorem minSupportProb_pos {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : ProbabilityMeasure Θ) :
    0 < minSupportProb μ := by
  rw [minSupportProb, Finset.lt_inf'_iff]
  intro θ hθ
  exact (mem_filter.mp hθ).2

/-- Every atom in `supp μ` has mass at least `μ_min`. -/
theorem minSupportProb_le {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : ProbabilityMeasure Θ) {θ : Θ}
    (hθ : 0 < (μ : Measure Θ).real {θ}) :
    minSupportProb μ ≤ (μ : Measure Θ).real {θ} :=
  Finset.inf'_le _ (mem_filter.mpr ⟨mem_univ θ, hθ⟩)

/-- If every atom in `supp μ` has mass `≥ c`, then `c ≤ minSupportProb μ`. -/
theorem le_minSupportProb {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : ProbabilityMeasure Θ) {c : ℝ}
    (hc : ∀ θ : Θ, 0 < (μ : Measure Θ).real {θ} → c ≤ (μ : Measure Θ).real {θ}) :
    c ≤ minSupportProb μ := by
  rw [minSupportProb, Finset.le_inf'_iff]
  exact fun θ hθ ↦ hc θ (mem_filter.mp hθ).2

/-- `μ_min ≤ 1` for every probability measure `μ`. -/
theorem minSupportProb_le_one {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : ProbabilityMeasure Θ) :
    minSupportProb μ ≤ 1 := by
  obtain ⟨θ, hθ⟩ := probSupport_nonempty μ
  refine (Finset.inf'_le _ hθ).trans ?_
  rw [← sum_measureReal_singleton μ]
  exact single_le_sum (fun a _ ↦ measureReal_nonneg) (mem_univ θ)

/-- Membership in the finite support `probSupport μ`. -/
theorem mem_probSupport_iff {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    (μ : ProbabilityMeasure Θ) (θ : Θ) :
    θ ∈ probSupport μ ↔ 0 < (μ : Measure Θ).real {θ} := by
  simp [probSupport]

/-- A distribution `μ` on a finite space `Θ` is *non-trivial* (`Results.tex:54`, footnote 6) iff
`max_{θ ∈ Θ} μ(θ) < 1`. -/
@[expose] def IsNontrivialDist {Θ : Type*} [MeasurableSpace Θ]
    (μ : ProbabilityMeasure Θ) : Prop :=
  ∀ θ : Θ, (μ : Measure Θ).real {θ} < 1

/-- Any non-trivial distribution on a finite space has at least two atoms in its support and
therefore satisfies `μ_min ≤ 1 / 2`. -/
theorem minSupportProb_le_half_of_isNontrivial {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {μ : ProbabilityMeasure Θ} (hμ : IsNontrivialDist μ) :
    minSupportProb μ ≤ 1 / 2 := by
  have hcard : 2 ≤ (probSupport μ).card := by
    by_contra hlt
    have hle1 : (probSupport μ).card ≤ 1 := by omega
    obtain ⟨θ₀, hθ₀⟩ := probSupport_nonempty μ
    have heq : probSupport μ = {θ₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hθ₀, fun θ hθ ↦ Finset.card_le_one_iff.mp hle1 hθ hθ₀⟩
    have hsum : ∑ θ ∈ probSupport μ, (μ : Measure Θ).real {θ} = 1 := by
      rw [← sum_measureReal_singleton μ]
      refine Finset.sum_subset (Finset.subset_univ _) fun θ _ hnot ↦ ?_
      simp only [probSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot measureReal_nonneg
    rw [heq, sum_singleton] at hsum
    exact (hμ θ₀).ne hsum
  have hsum_supp : ∑ θ ∈ probSupport μ, (μ : Measure Θ).real {θ} = 1 := by
    rw [← sum_measureReal_singleton μ]
    refine Finset.sum_subset (Finset.subset_univ _) fun θ _ hnot ↦ ?_
    simp only [probSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm hnot measureReal_nonneg
  have hle : ((probSupport μ).card : ℝ) * minSupportProb μ ≤ 1 := by
    rw [← hsum_supp, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun θ hθ ↦ minSupportProb_le μ (mem_filter.mp hθ).2
  have hc2 : (2 : ℝ) ≤ (probSupport μ).card := by exact_mod_cast hcard
  have hpos := minSupportProb_pos μ
  nlinarith

/-! ### Section 2.1: Classical stochastic oracles and adaptive oracle trees -/

/-- A classical stochastic oracle `N_Θ = {p_θ(y | x) | θ ∈ Θ}` (`Introduction.tex:125`,
`Preliminaries.tex:3`): a family of row-stochastic transition matrices from query alphabet `X` to
finite answer alphabet `Y`, depending continuously on `θ ∈ Θ`. -/
@[ext]
structure ClassicalOracle (Θ X Y : Type*) [TopologicalSpace Θ] [Fintype Y] where
  /-- Transition probability `p_θ(y | x)` of output `y ∈ Y` on input `x ∈ X` for parameter `θ`. -/
  prob : Θ → X → Y → ℝ
  /-- Transition probabilities are nonnegative. -/
  prob_nonneg : ∀ θ x y, 0 ≤ prob θ x y
  /-- Output probabilities sum to `1` for every `(θ, x)`. -/
  sum_prob : ∀ θ x, ∑ y, prob θ x y = 1
  /-- Each matrix entry `θ ↦ p_θ(y | x)` is continuous on `Θ`. -/
  continuous_prob : ∀ x y, Continuous fun θ ↦ prob θ x y

namespace ClassicalOracle

section Basic

variable {Θ X Y : Type*} [TopologicalSpace Θ] [Fintype Y]

/-- Every transition probability of a classical oracle is at most `1`. -/
theorem prob_le_one (N : ClassicalOracle Θ X Y) (θ : Θ) (x : X) (y : Y) :
    N.prob θ x y ≤ 1 := by
  rw [← N.sum_prob θ x]
  exact single_le_sum (fun y' _ ↦ N.prob_nonneg θ x y') (mem_univ y)

/-- When `X = Y` is finite, each `N_θ` belongs to Mathlib's `Matrix.rowStochastic ℝ X`. -/
theorem mem_rowStochastic {α : Type*} [Fintype α] [DecidableEq α]
    (N : ClassicalOracle Θ α α) (θ : Θ) :
    N.prob θ ∈ Matrix.rowStochastic ℝ α :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨N.prob_nonneg θ, N.sum_prob θ⟩

/-- A classical oracle is *deterministic* (as in classical query complexity, `Preliminaries.tex:4`)
if every transition probability lies in `{0, 1}`. -/
@[expose] def IsDeterministic (N : ClassicalOracle Θ X Y) : Prop :=
  ∀ θ x y, N.prob θ x y = 0 ∨ N.prob θ x y = 1

/-- Construct a deterministic classical oracle from a continuous response function `g : Θ → X → Y`
(with `Y` carrying the discrete topology). -/
@[expose] def ofFun [DecidableEq Y] (g : Θ → X → Y)
    (hcont : ∀ x y, Continuous fun θ ↦ (if g θ x = y then (1 : ℝ) else 0)) :
    ClassicalOracle Θ X Y where
  prob θ x y := if g θ x = y then 1 else 0
  prob_nonneg _ _ _ := by split_ifs <;> norm_num
  sum_prob θ x := by simp
  continuous_prob := hcont

/-- Every functional oracle `ofFun g` is deterministic. -/
theorem isDeterministic_ofFun [DecidableEq Y] (g : Θ → X → Y)
    (hcont : ∀ x y, Continuous fun θ ↦ (if g θ x = y then (1 : ℝ) else 0)) :
    (ofFun g hcont).IsDeterministic := by
  intro θ x y
  simp only [ofFun]
  split_ifs <;> simp

/-- For a deterministic oracle, each `(θ, x)` admits a unique output `y` with `p_θ(y | x) = 1`. -/
theorem IsDeterministic.exists_prob_eq_one {N : ClassicalOracle Θ X Y} (hN : N.IsDeterministic)
    (θ : Θ) (x : X) : ∃ y : Y, N.prob θ x y = 1 := by
  by_contra! hne
  have h0 : ∀ y : Y, N.prob θ x y = 0 := fun y ↦
    (hN θ x y).resolve_right (hne y)
  have hsum := N.sum_prob θ x
  simp [h0] at hsum

/-- The `n`-oracle classical family `{N_{θ₁}, …, N_{θ_n}}` on `Θ^n` queried via `(i, x)`. -/
@[expose] def prod (N : ClassicalOracle Θ X Y) (n : ℕ) :
    ClassicalOracle (Fin n → Θ) (Fin n × X) Y where
  prob θ q y := N.prob (θ q.1) q.2 y
  prob_nonneg θ q y := N.prob_nonneg (θ q.1) q.2 y
  sum_prob θ q := N.sum_prob (θ q.1) q.2
  continuous_prob q y := (N.continuous_prob q.2 y).comp (continuous_apply q.1)

@[simp] theorem prob_prod (N : ClassicalOracle Θ X Y) (n : ℕ)
    (θ : Fin n → Θ) (q : Fin n × X) (y : Y) :
    (N.prod n).prob θ q y = N.prob (θ q.1) q.2 y := rfl

/-- The `n`-fold product of a deterministic oracle is deterministic. -/
theorem IsDeterministic.prod {N : ClassicalOracle Θ X Y} (hN : N.IsDeterministic) (n : ℕ) :
    (N.prod n).IsDeterministic :=
  fun θ q y ↦ hN (θ q.1) q.2 y

end Basic

end ClassicalOracle

/-- Coordinate-`i` target family on `Θ^n`: output tuple `o` succeeds iff `o i ∈ F (θ i)`. -/
@[expose] def coordTarget {Θ Out : Type*} (F : Θ → Set Out) {n : ℕ} (i : Fin n) :
    (Fin n → Θ) → Set (Fin n → Out) :=
  fun θ ↦ {o | o i ∈ F (θ i)}

/-- Joint `n`-fold target family `F_Θ^n` on `Θ^n`: succeeds iff `∀ i, o i ∈ F (θ i)`. -/
@[expose] def jointTarget {Θ Out : Type*} (F : Θ → Set Out) (n : ℕ) :
    (Fin n → Θ) → Set (Fin n → Out) :=
  fun θ ↦ {o | ∀ i, o i ∈ F (θ i)}

theorem mem_coordTarget_iff {Θ Out : Type*} (F : Θ → Set Out) {n : ℕ} (i : Fin n)
    (θ : Fin n → Θ) (o : Fin n → Out) :
    o ∈ coordTarget F i θ ↔ o i ∈ F (θ i) := Iff.rfl

theorem mem_jointTarget_iff {Θ Out : Type*} (F : Θ → Set Out) (n : ℕ)
    (θ : Fin n → Θ) (o : Fin n → Out) :
    o ∈ jointTarget F n θ ↔ ∀ i, o i ∈ F (θ i) := Iff.rfl

theorem jointTarget_eq_iInter {Θ Out : Type*} (F : Θ → Set Out) (n : ℕ) (θ : Fin n → Θ) :
    jointTarget F n θ = ⋂ i : Fin n, coordTarget F i θ := by
  ext; simp [jointTarget, coordTarget]

@[simp] theorem jointTarget_zero {Θ Out : Type*} (F : Θ → Set Out) (θ : Fin 0 → Θ) :
    jointTarget F 0 θ = Set.univ := by
  ext; simp [jointTarget]

/-- A deterministic finite-depth adaptive oracle decision tree making queries in `X`, branching on
answers in `Y`, and terminating with an output in `Out`. -/
inductive OracleTree (X Y Out : Type*) : Type _
  /-- Halt immediately and return `out`. -/
  | leaf (out : Out) : OracleTree X Y Out
  /-- Send query `x : X` to the oracle and continue with `next y` upon receiving `y : Y`. -/
  | query (x : X) (next : Y → OracleTree X Y Out) : OracleTree X Y Out

namespace OracleTree

section Basic

variable {Θ X Y Out Out' Out'' : Type*}

/-- Map a post-processing function over the leaves of an `OracleTree`. -/
@[expose] def map (g : Out → Out') : OracleTree X Y Out → OracleTree X Y Out'
  | leaf o => leaf (g o)
  | query x next => query x fun y ↦ (next y).map g

@[simp] theorem map_leaf (g : Out → Out') (o : Out) :
    (leaf o : OracleTree X Y Out).map g = leaf (g o) := rfl

@[simp] theorem map_query (g : Out → Out') (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).map g = query x fun y ↦ (next y).map g := rfl

/-- Composition law for `OracleTree.map`. -/
theorem map_map (f : Out → Out') (g : Out' → Out'') (t : OracleTree X Y Out) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | leaf _ => rfl
  | query _ _ ih => simp [map, ih]

/-- The query-branching skeleton of an `OracleTree`, forgetting leaf output values. -/
@[expose] def skeleton (t : OracleTree X Y Out) : OracleTree X Y Unit :=
  t.map fun _ ↦ ()

@[simp] theorem skeleton_leaf (o : Out) :
    (leaf o : OracleTree X Y Out).skeleton = leaf () := rfl

@[simp] theorem skeleton_query (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).skeleton = query x fun y ↦ (next y).skeleton := rfl

/-- Mapping leaf values preserves the query skeleton. -/
@[simp]
theorem skeleton_map (f : Out → Out') (t : OracleTree X Y Out) :
    (t.map f).skeleton = t.skeleton := by
  simp only [skeleton, map_map]

/-- Worst-case query depth of a deterministic oracle tree (with finite answer alphabet `Y`). -/
@[expose] def depth [Fintype Y] : OracleTree X Y Out → ℕ
  | leaf _ => 0
  | query _ next => (Finset.univ.sup fun y ↦ (next y).depth) + 1

@[simp]
theorem depth_leaf [Fintype Y] (o : Out) : (leaf o : OracleTree X Y Out).depth = 0 :=
  rfl

@[simp]
theorem depth_query [Fintype Y] (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).depth = (univ.sup fun y ↦ (next y).depth) + 1 :=
  rfl

@[simp]
theorem depth_map [Fintype Y] (g : Out → Out') (t : OracleTree X Y Out) :
    (t.map g).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | query _ _ ih => simp [map, ih]

@[simp]
theorem depth_skeleton [Fintype Y] (t : OracleTree X Y Out) :
    t.skeleton.depth = t.depth :=
  depth_map _ t

/-- Leaf output reached along an answer sequence `ys : List Y`, defaulting to `o₀` off leaves. -/
@[expose] def outputOr (o₀ : Out) : OracleTree X Y Out → List Y → Out
  | leaf o, [] => o
  | leaf _, _ :: _ => o₀
  | query _ _, [] => o₀
  | query _ next, y :: ys => (next y).outputOr o₀ ys

@[simp] theorem outputOr_leaf_nil (o₀ o : Out) :
    (leaf o : OracleTree X Y Out).outputOr o₀ [] = o := rfl

@[simp] theorem outputOr_leaf_cons (o₀ o : Out) (y : Y) (ys : List Y) :
    (leaf o : OracleTree X Y Out).outputOr o₀ (y :: ys) = o₀ := rfl

@[simp] theorem outputOr_query_nil (o₀ : Out) (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).outputOr o₀ [] = o₀ := rfl

@[simp] theorem outputOr_query_cons (o₀ : Out) (x : X) (next : Y → OracleTree X Y Out)
    (y : Y) (ys : List Y) :
    (query x next).outputOr o₀ (y :: ys) = (next y).outputOr o₀ ys := rfl

/-- List of all exact root-to-leaf answer traces of a finite-branching tree. -/
@[expose] noncomputable def leafPaths [Fintype Y] : OracleTree X Y Out → List (List Y)
  | leaf _ => [[]]
  | query _ next => (Finset.univ.toList).flatMap fun y ↦ ((next y).leafPaths).map (y :: ·)

@[simp] theorem leafPaths_leaf [Fintype Y] (o : Out) :
    (leaf o : OracleTree X Y Out).leafPaths = [[]] := rfl

@[simp] theorem leafPaths_query [Fintype Y] (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).leafPaths =
      (Finset.univ.toList).flatMap fun y ↦ ((next y).leafPaths).map (y :: ·) := rfl

/-- Probability of following a root-to-leaf answer trace `ys` under oracle `N` at parameter `θ`. -/
@[expose] def pathProb [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ) :
    OracleTree X Y Out → List Y → ℝ
  | leaf _, [] => 1
  | leaf _, _ :: _ => 0
  | query _ _, [] => 0
  | query x next, y :: ys => N.prob θ x y * (next y).pathProb N θ ys

theorem pathProb_skeleton [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ)
    (t : OracleTree X Y Out) (ys : List Y) :
    t.skeleton.pathProb N θ ys = t.pathProb N θ ys := by
  induction t generalizing ys with
  | leaf o => cases ys <;> rfl
  | query x next ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [skeleton, map, pathProb]
      exact congrArg (N.prob θ x y * ·) (ih y ys)

/-- Forgetting leaf values preserves `leafPaths`. -/
theorem leafPaths_skeleton [Fintype Y] (t : OracleTree X Y Out) :
    t.skeleton.leafPaths = t.leafPaths := by
  induction t with
  | leaf _ => rfl
  | query x next ih =>
    simp only [skeleton, map, leafPaths]
    congr 1
    funext y
    exact congrArg (List.map (y :: ·)) (ih y)

theorem continuous_pathProb [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (t : OracleTree X Y Out) (ys : List Y) :
    Continuous fun θ ↦ t.pathProb N θ ys := by
  induction t generalizing ys with
  | leaf _ => cases ys <;> exact continuous_const
  | query x next ih =>
    cases ys with
    | nil => exact continuous_const
    | cons y ys => exact (N.continuous_prob x y).mul (ih y ys)

/-- Probability `Pr_θ(π finishes at the k-th step)` (`Technical.tex:24–27`). -/
@[expose] def stepProb [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ) :
    OracleTree X Y Out → ℕ → ℝ
  | leaf _, 0 => 1
  | leaf _, _ + 1 => 0
  | query _ _, 0 => 0
  | query x next, k + 1 => ∑ y, N.prob θ x y * (next y).stepProb N θ k

theorem stepProb_map [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ)
    (g : Out → Out') (t : OracleTree X Y Out) (k : ℕ) :
    (t.map g).stepProb N θ k = t.stepProb N θ k := by
  induction t generalizing k with
  | leaf _ => cases k <;> rfl
  | query x next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [map, stepProb]
      exact sum_congr rfl fun y _ ↦ congrArg (N.prob θ x y * ·) (ih y k)

theorem stepProb_skeleton [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ)
    (t : OracleTree X Y Out) (k : ℕ) :
    t.skeleton.stepProb N θ k = t.stepProb N θ k :=
  stepProb_map N θ _ t k

theorem stepProb_nonneg [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ)
    (t : OracleTree X Y Out) (k : ℕ) :
    0 ≤ t.stepProb N θ k := by
  induction t generalizing k with
  | leaf _ => cases k <;> norm_num [stepProb]
  | query x next ih =>
    cases k with
    | zero => norm_num [stepProb]
    | succ k => exact sum_nonneg fun y _ ↦ mul_nonneg (N.prob_nonneg θ x y) (ih y k)

theorem stepProb_eq_zero_of_gt [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) {k : ℕ} (hk : t.depth < k) :
    t.stepProb N θ k = 0 := by
  induction t generalizing k with
  | leaf _ =>
    cases k with
    | zero => simp at hk
    | succ k => rfl
  | query x next ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [depth_query, Nat.add_lt_add_iff_right] at hk
      simp only [stepProb]
      refine sum_eq_zero fun y _ ↦ mul_eq_zero_of_right (N.prob θ x y) ?_
      exact ih y ((Finset.le_sup (f := fun y ↦ (next y).depth) (mem_univ y)).trans_lt hk)

theorem sum_stepProb [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ)
    (t : OracleTree X Y Out) {B : ℕ} (hB : t.depth ≤ B) :
    ∑ k ∈ range (B + 1), t.stepProb N θ k = 1 := by
  induction t generalizing B with
  | leaf _ =>
    rw [Finset.sum_eq_single 0]
    · rfl
    · intro k _ hk; cases k with | zero => contradiction | succ k => rfl
    · simp
  | query x next ih =>
    cases B with
    | zero => simp at hB
    | succ B =>
      simp only [depth_query, Nat.add_le_add_iff_right, Finset.sup_le_iff] at hB
      rw [sum_range_succ']
      simp only [stepProb, add_zero]
      rw [sum_comm]
      calc ∑ y, ∑ k ∈ range (B + 1), N.prob θ x y * (next y).stepProb N θ k
          = ∑ y, N.prob θ x y * ∑ k ∈ range (B + 1), (next y).stepProb N θ k :=
            sum_congr rfl fun y _ ↦ (mul_sum _ _ _).symm
        _ = ∑ y, N.prob θ x y :=
            sum_congr rfl fun y _ ↦ by rw [ih y (hB y (Finset.mem_univ y)), mul_one]
        _ = 1 := N.sum_prob θ x

/-- Step probabilities are at most `1`. -/
theorem stepProb_le_one [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ)
    (t : OracleTree X Y Out) (k : ℕ) :
    t.stepProb N θ k ≤ 1 := by
  by_cases hk : k ≤ t.depth
  · rw [← t.sum_stepProb N θ le_rfl]
    exact single_le_sum (fun j _ ↦ t.stepProb_nonneg N θ j) (mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [t.stepProb_eq_zero_of_gt N θ (not_le.mp hk)]
    exact zero_le_one

/-- Each step probability `θ ↦ stepProb N θ t k` is continuous on `Θ`. -/
theorem continuous_stepProb [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (t : OracleTree X Y Out) (k : ℕ) :
    Continuous fun θ ↦ t.stepProb N θ k := by
  induction t generalizing k with
  | leaf _ => cases k <;> exact continuous_const
  | query x next ih =>
    cases k with
    | zero => exact continuous_const
    | succ k =>
      have hsum : ∀ s : Finset Y,
          Continuous fun θ ↦ ∑ y ∈ s, N.prob θ x y * (next y).stepProb N θ k := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous fun _ : Θ ↦ (0 : ℝ))
        | @insert y s hy ihs =>
          have hstep : Continuous fun θ ↦
              N.prob θ x y * (next y).stepProb N θ k +
                ∑ z ∈ s, N.prob θ x z * (next z).stepProb N θ k :=
            Continuous.add (Continuous.mul (N.continuous_prob x y) (ih y k)) ihs
          simpa only [sum_insert hy] using hstep
      exact hsum Finset.univ

/-- Expected number of oracle queries `E_θ[t]` under parameter `θ`. -/
@[expose] def expectedCost [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ) :
    OracleTree X Y Out → ℝ
  | leaf _ => 0
  | query x next => 1 + ∑ y, N.prob θ x y * (next y).expectedCost N θ

@[simp] theorem expectedCost_leaf [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (o : Out) : (leaf o : OracleTree X Y Out).expectedCost N θ = 0 := rfl

@[simp] theorem expectedCost_query [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).expectedCost N θ = 1 + ∑ y, N.prob θ x y * (next y).expectedCost N θ := rfl

/-- Expected squared number of oracle queries `E_θ[t^2]` under parameter `θ`. -/
@[expose] def expectedSqCost [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ)
    (t : OracleTree X Y Out) : ℝ :=
  ∑ k ∈ range (t.depth + 1), (k : ℝ) ^ 2 * t.stepProb N θ k

/-- Representation `E_θ[t] = ∑_{k ≤ B} k · Pr_θ(t finishes at step k)` (`Technical.tex:27`). -/
theorem expectedCost_eq_sum_stepProb [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) {B : ℕ} (hB : t.depth ≤ B) :
    t.expectedCost N θ = ∑ k ∈ range (B + 1), (k : ℝ) * t.stepProb N θ k := by
  induction t generalizing B with
  | leaf _ =>
    simp only [expectedCost]
    symm
    refine sum_eq_zero fun k _ ↦ ?_
    cases k <;> simp [stepProb]
  | query x next ih =>
    cases B with
    | zero => simp at hB
    | succ B =>
      simp only [depth_query, Nat.add_le_add_iff_right, Finset.sup_le_iff] at hB
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, stepProb, mul_sum]
      rw [sum_comm]
      calc 1 + ∑ y, N.prob θ x y * (next y).expectedCost N θ
          = ∑ y, N.prob θ x y * (1 + (next y).expectedCost N θ) := by
            simp only [mul_add, mul_one, sum_add_distrib, N.sum_prob θ x]
        _ = ∑ y, ∑ k ∈ range (B + 1), ((k + 1 : ℕ) : ℝ) *
              (N.prob θ x y * (next y).stepProb N θ k) := by
            refine sum_congr rfl fun y _ ↦ ?_
            have hyB : (next y).depth ≤ B := hB y (Finset.mem_univ y)
            rw [ih y hyB, ← (next y).sum_stepProb N θ hyB, ← sum_add_distrib, mul_sum]
            refine sum_congr rfl fun k _ ↦ ?_
            push_cast
            ring

/-- Extending the summation horizon preserves `expectedSqCost`. -/
theorem expectedSqCost_eq_sum_stepProb [TopologicalSpace Θ] [Fintype Y]
    (N : ClassicalOracle Θ X Y) (θ : Θ) (t : OracleTree X Y Out) {B : ℕ} (hB : t.depth ≤ B) :
    t.expectedSqCost N θ = ∑ k ∈ range (B + 1), (k : ℝ) ^ 2 * t.stepProb N θ k := by
  unfold expectedSqCost
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hB)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
  rw [t.stepProb_eq_zero_of_gt N θ hk, mul_zero]

theorem expectedCost_skeleton [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) :
    t.skeleton.expectedCost N θ = t.expectedCost N θ := by
  rw [t.skeleton.expectedCost_eq_sum_stepProb N θ le_rfl,
    t.expectedCost_eq_sum_stepProb N θ le_rfl, depth_skeleton]
  exact sum_congr rfl fun k _ ↦ by rw [stepProb_skeleton]

theorem expectedSqCost_skeleton [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) :
    t.skeleton.expectedSqCost N θ = t.expectedSqCost N θ := by
  simp only [expectedSqCost, depth_skeleton, stepProb_skeleton N θ t]

theorem expectedCost_nonneg [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) :
    0 ≤ t.expectedCost N θ := by
  rw [t.expectedCost_eq_sum_stepProb N θ le_rfl]
  exact sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (t.stepProb_nonneg N θ k)

theorem expectedCost_le_depth [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) :
    t.expectedCost N θ ≤ t.depth := by
  rw [t.expectedCost_eq_sum_stepProb N θ le_rfl]
  calc ∑ k ∈ range (t.depth + 1), (k : ℝ) * t.stepProb N θ k
      ≤ ∑ k ∈ range (t.depth + 1), (t.depth : ℝ) * t.stepProb N θ k :=
        sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)) (t.stepProb_nonneg N θ k)
    _ = t.depth := by rw [← mul_sum, t.sum_stepProb N θ le_rfl, mul_one]

theorem expectedSqCost_nonneg [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) :
    0 ≤ t.expectedSqCost N θ :=
  sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (t.stepProb_nonneg N θ k)

theorem expectedSqCost_le_depth_sq [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) :
    t.expectedSqCost N θ ≤ (t.depth : ℝ) ^ 2 := by
  unfold expectedSqCost
  calc ∑ k ∈ range (t.depth + 1), (k : ℝ) ^ 2 * t.stepProb N θ k
      ≤ ∑ k ∈ range (t.depth + 1), (t.depth : ℝ) ^ 2 * t.stepProb N θ k :=
        sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg k)
            (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)) 2)
          (t.stepProb_nonneg N θ k)
    _ = (t.depth : ℝ) ^ 2 := by rw [← mul_sum, t.sum_stepProb N θ le_rfl, mul_one]

theorem sq_expectedCost_le_expectedSqCost [TopologicalSpace Θ] [Fintype Y]
    (N : ClassicalOracle Θ X Y) (θ : Θ) (t : OracleTree X Y Out) :
    t.expectedCost N θ ^ 2 ≤ t.expectedSqCost N θ := by
  let μ_val := t.expectedCost N θ
  have hnonneg : 0 ≤ ∑ k ∈ range (t.depth + 1), ((k : ℝ) - μ_val) ^ 2 * t.stepProb N θ k :=
    sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (t.stepProb_nonneg N θ k)
  have hexp : ∑ k ∈ range (t.depth + 1), ((k : ℝ) - μ_val) ^ 2 * t.stepProb N θ k =
      t.expectedSqCost N θ - μ_val ^ 2 := by
    have h1 := t.sum_stepProb N θ le_rfl
    have h2 : ∑ k ∈ range (t.depth + 1), (k : ℝ) * t.stepProb N θ k = μ_val :=
      (t.expectedCost_eq_sum_stepProb N θ le_rfl).symm
    have hlin : ∀ k : ℕ, ((k : ℝ) - μ_val) ^ 2 * t.stepProb N θ k =
        (k : ℝ) ^ 2 * t.stepProb N θ k - 2 * μ_val * ((k : ℝ) * t.stepProb N θ k) +
          μ_val ^ 2 * t.stepProb N θ k := fun k ↦ by ring
    simp_rw [hlin, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2]
    unfold expectedSqCost
    ring
  linarith

/-- Probability of failing to output an element of `F θ` under parameter `θ`. -/
@[expose] noncomputable def errorProb [TopologicalSpace Θ] [Fintype Y]
    (N : ClassicalOracle Θ X Y) (F : Θ → Set Out) (θ : Θ) : OracleTree X Y Out → ℝ
  | leaf o => by classical exact if o ∈ F θ then 0 else 1
  | query x next => ∑ y, N.prob θ x y * (next y).errorProb N F θ

theorem errorProb_leaf [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) (o : Out) [Decidable (o ∈ F θ)] :
    (leaf o : OracleTree X Y Out).errorProb N F θ = if o ∈ F θ then 0 else 1 := by
  classical
  simp only [errorProb.eq_1 N]
  split_ifs <;> rfl

@[simp]
theorem errorProb_query [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).errorProb N F θ = ∑ y, N.prob θ x y * (next y).errorProb N F θ :=
  rfl

theorem errorProb_nonneg [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) (t : OracleTree X Y Out) :
    0 ≤ t.errorProb N F θ := by
  classical
  induction t with
  | leaf o => rw [errorProb_leaf]; split_ifs <;> norm_num
  | query x next ih => exact sum_nonneg fun y _ ↦ mul_nonneg (N.prob_nonneg θ x y) (ih y)

theorem errorProb_le_one [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) (t : OracleTree X Y Out) :
    t.errorProb N F θ ≤ 1 := by
  classical
  induction t with
  | leaf o => rw [errorProb_leaf]; split_ifs <;> norm_num
  | query x next ih =>
    calc ∑ y, N.prob θ x y * (next y).errorProb N F θ
        ≤ ∑ y, N.prob θ x y * 1 :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (ih y) (N.prob_nonneg θ x y)
      _ = 1 := by simp [N.sum_prob θ x]

theorem errorProb_coord_le_joint [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) {n : ℕ} (i : Fin n) (θ : Fin n → Θ)
    (t : OracleTree (Fin n × X) Y (Fin n → Out)) :
    t.errorProb (N.prod n) (coordTarget F i) θ ≤
      t.errorProb (N.prod n) (jointTarget F n) θ := by
  classical
  induction t with
  | leaf o =>
    rw [errorProb_leaf, errorProb_leaf]
    by_cases h2 : o ∈ jointTarget F n θ
    · have h1 : o ∈ coordTarget F i θ := h2 i
      simp [h1, h2]
    · simp only [h2, ↓reduceIte]
      split_ifs <;> norm_num
  | query q next ih =>
    exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (ih y) (N.prob_nonneg _ _ _)

/-- Joint error probability on `n` instances is bounded by the sum of marginal errors. -/
theorem errorProb_joint_le_sum_coord [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) {n : ℕ} (θ : Fin n → Θ)
    (t : OracleTree (Fin n × X) Y (Fin n → Out)) :
    t.errorProb (N.prod n) (jointTarget F n) θ ≤
      ∑ i : Fin n, t.errorProb (N.prod n) (coordTarget F i) θ := by
  classical
  induction t with
  | leaf o =>
    simp_rw [errorProb_leaf]
    by_cases hall : o ∈ jointTarget F n θ
    · simp only [hall, ↓reduceIte]
      exact sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
    · simp only [hall, ↓reduceIte]
      have hex : ∃ i₀ : Fin n, o ∉ coordTarget F i₀ θ := by
        simp only [jointTarget, coordTarget, Set.mem_ofPred_eq] at hall ⊢
        push Not at hall
        exact hall
      obtain ⟨i₀, hi₀⟩ := hex
      refine le_trans ?_
        (single_le_sum (f := fun i ↦ if o ∈ coordTarget F i θ then (0 : ℝ) else 1)
          (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀))
      simp [hi₀]
  | query q next ih =>
    calc ∑ y, (N.prod n).prob θ q y * (next y).errorProb (N.prod n) (jointTarget F n) θ
        ≤ ∑ y, (N.prod n).prob θ q y *
            ∑ i : Fin n, (next y).errorProb (N.prod n) (coordTarget F i) θ :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (ih y) (N.prob_nonneg _ _ _)
      _ = ∑ i : Fin n, ∑ y, (N.prod n).prob θ q y *
            (next y).errorProb (N.prod n) (coordTarget F i) θ := by
          simp_rw [mul_sum]
          exact sum_comm

private theorem list_sum_flatMap {α : Type*} (l : List α) (g : α → List ℝ) :
    (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Decomposition of `errorProb` as a finite sum over `leafPaths` of `t.skeleton`. -/
theorem errorProb_eq_leafPaths_sum [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) (o₀ : Out) (t : OracleTree X Y Out) :
    t.errorProb N F θ =
      (t.skeleton.leafPaths.map fun ys ↦
        by classical exact
          t.skeleton.pathProb N θ ys * (if t.outputOr o₀ ys ∈ F θ then 0 else 1)).sum := by
  classical
  rw [leafPaths_skeleton]
  induction t with
  | leaf o =>
    simp only [leafPaths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      skeleton, map, pathProb, one_mul, outputOr, errorProb_leaf]
    split_ifs with h <;> simp [h]
  | query x next ih =>
    simp only [errorProb_query, leafPaths]
    rw [List.map_flatMap, list_sum_flatMap]
    have hlist : ∀ y : Y,
        ((List.map (y :: ·) (next y).leafPaths).map fun ys ↦
          (query x next).skeleton.pathProb N θ ys *
            (if (query x next).outputOr o₀ ys ∈ F θ then (0 : ℝ) else 1)).sum =
        N.prob θ x y * (next y).errorProb N F θ := fun y ↦ by
      rw [ih y, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun ys _ ↦ ?_
      simp only [Function.comp_apply, pathProb_skeleton, pathProb, outputOr, mul_assoc]
      split_ifs with h <;> simp [h]
    have hcongr : (Finset.univ.toList.map fun y ↦
        ((List.map (y :: ·) (next y).leafPaths).map fun ys ↦
          (query x next).skeleton.pathProb N θ ys *
            (if (query x next).outputOr o₀ ys ∈ F θ then (0 : ℝ) else 1)).sum) =
        Finset.univ.toList.map (fun y ↦ N.prob θ x y * (next y).errorProb N F θ) :=
      List.map_congr_left fun y _ ↦ by simpa [List.map_map] using hlist y
    rw [hcongr, ← Finset.sum_map_toList]

/-- Finite enumeration of all query-branching skeletons of depth at most `B`. -/
noncomputable def skeletonsLe [Fintype X] [Fintype Y] : ℕ → Finset (OracleTree X Y Unit)
  | 0 => {leaf ()}
  | B + 1 => by
      classical
      exact insert (leaf ())
        (((Finset.univ : Finset X) ×ˢ Fintype.piFinset (fun _ : Y ↦ skeletonsLe B)).image
          fun p ↦ query p.1 p.2)

/-- Membership in `skeletonsLe B` characterizes query skeletons of depth at most `B`. -/
theorem mem_skeletonsLe_iff [Fintype X] [Fintype Y] (B : ℕ) (s : OracleTree X Y Unit) :
    s ∈ skeletonsLe B ↔ s.depth ≤ B := by
  classical
  induction B generalizing s with
  | zero =>
    cases s with
    | leaf u => cases u; simp [skeletonsLe]
    | query x next => simp [skeletonsLe]
  | succ B ih =>
    cases s with
    | leaf u => cases u; simp [skeletonsLe]
    | query x next =>
      simp only [skeletonsLe, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset, true_and, Prod.exists,
        query.injEq, depth_query, Nat.add_le_add_iff_right, Finset.sup_le_iff, ih]
      exact ⟨fun ⟨_, f, hf, _, hfn⟩ y _ ↦ hfn ▸ hf y,
        fun h ↦ ⟨x, next, fun y ↦ h y trivial, rfl, rfl⟩⟩

/-- Sequential composition of oracle trees (monadic bind). -/
@[expose] def bind (t : OracleTree X Y Out) (k : Out → OracleTree X Y Out') :
    OracleTree X Y Out' :=
  match t with
  | leaf o => k o
  | query x next => query x fun y ↦ (next y).bind k

@[simp] theorem bind_leaf (o : Out) (k : Out → OracleTree X Y Out') :
    (leaf o).bind k = k o := rfl

@[simp] theorem bind_query (x : X) (next : Y → OracleTree X Y Out)
    (k : Out → OracleTree X Y Out') :
    (query x next).bind k = query x fun y ↦ (next y).bind k := rfl

theorem depth_bind_le [Fintype Y] (t : OracleTree X Y Out) (k : Out → OracleTree X Y Out')
    {d : ℕ} (hk : ∀ o, (k o).depth ≤ d) :
    (t.bind k).depth ≤ t.depth + d := by
  induction t with
  | leaf o => simpa [bind] using hk o
  | query x next ih =>
    simp only [bind, depth_query]
    have hsup : (univ.sup fun y ↦ ((next y).bind k).depth) ≤
        (univ.sup fun y ↦ (next y).depth) + d := by
      refine Finset.sup_le fun y _ ↦ (ih y).trans ?_
      exact Nat.add_le_add_right (Finset.le_sup (f := fun y ↦ (next y).depth) (mem_univ y)) d
    omega

/-- Embed a single-instance tree into an `n`-oracle tree querying exclusively oracle `i`. -/
@[expose] def onCoord {n : ℕ} (i : Fin n) : OracleTree X Y Out → OracleTree (Fin n × X) Y Out
  | leaf o => leaf o
  | query x next => query (i, x) fun y ↦ (next y).onCoord i

@[simp] theorem onCoord_leaf {n : ℕ} (i : Fin n) (o : Out) :
    (leaf o : OracleTree X Y Out).onCoord i = leaf o := rfl

@[simp] theorem onCoord_query {n : ℕ} (i : Fin n) (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).onCoord i = query (i, x) fun y ↦ (next y).onCoord i := rfl

/-- Embedding onto coordinate `i` preserves depth. -/
@[simp]
theorem depth_onCoord [Fintype Y] {n : ℕ} (i : Fin n) (t : OracleTree X Y Out) :
    (t.onCoord i).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | query x next ih => simp [onCoord, ih]

/-- Embedding onto coordinate `i` preserves `stepProb` at `θ i`. -/
theorem stepProb_onCoord [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    {n : ℕ} (i : Fin n) (t : OracleTree X Y Out) (θ : Fin n → Θ) (k : ℕ) :
    (t.onCoord i).stepProb (N.prod n) θ k = t.stepProb N (θ i) k := by
  induction t generalizing k with
  | leaf _ => cases k <;> rfl
  | query x next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [onCoord, stepProb]
      exact sum_congr rfl fun y _ ↦ congrArg (N.prob (θ i) x y * ·) (ih y k)

/-- Query-count distribution of a constant-continuation sequential composition (convolution). -/
theorem stepProb_bind_const [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t₁ : OracleTree X Y Out) (t₂ : OracleTree X Y Out') (k : ℕ) :
    (t₁.bind fun _ ↦ t₂).stepProb N θ k =
      ∑ p ∈ Finset.antidiagonal k, t₁.stepProb N θ p.1 * t₂.stepProb N θ p.2 := by
  induction t₁ generalizing k with
  | leaf o =>
    simp only [bind]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (leaf o : OracleTree X Y Out).stepProb N θ a * t₂.stepProb N θ b)]
    rw [Finset.sum_eq_single 0]
    · simp [stepProb]
    · intro a _ ha; cases a with | zero => contradiction | succ a => simp [stepProb]
    · simp
  | query x next ih =>
    cases k with
    | zero => simp [bind, stepProb]
    | succ k =>
      simp only [bind, stepProb, ih]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (query x next).stepProb N θ a * t₂.stepProb N θ b),
        sum_range_succ']
      simp only [stepProb, zero_mul, add_zero, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (next y).stepProb N θ a * t₂.stepProb N θ b), mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      have hsub : k + 1 - (a + 1) = k - a := Nat.succ_sub_succ k a
      simp only [hsub, mul_assoc]

/-- Expected query count is additive under constant-continuation sequential composition. -/
theorem expectedCost_bind_const [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t₁ : OracleTree X Y Out) (t₂ : OracleTree X Y Out') :
    (t₁.bind fun _ ↦ t₂).expectedCost N θ = t₁.expectedCost N θ + t₂.expectedCost N θ := by
  induction t₁ with
  | leaf o => simp [bind, expectedCost]
  | query x next ih =>
    simp only [bind, expectedCost, ih, mul_add, sum_add_distrib, ← sum_mul, N.sum_prob θ x,
      one_mul]
    ring

/-- Lift an `n`-oracle tree onto oracles `1, …, n` of an `(n + 1)`-oracle system. -/
@[expose] def shiftCoords {n : ℕ} :
    OracleTree (Fin n × X) Y Out → OracleTree (Fin (n + 1) × X) Y Out
  | leaf o => leaf o
  | query q next => query (q.1.succ, q.2) fun y ↦ (next y).shiftCoords

@[simp] theorem shiftCoords_leaf {n : ℕ} (o : Out) :
    (leaf o : OracleTree (Fin n × X) Y Out).shiftCoords = leaf o := rfl

@[simp] theorem shiftCoords_query {n : ℕ} (q : Fin n × X)
    (next : Y → OracleTree (Fin n × X) Y Out) :
    (query q next).shiftCoords = query (q.1.succ, q.2) fun y ↦ (next y).shiftCoords := rfl

/-- Shifting coordinates preserves depth. -/
@[simp]
theorem depth_shiftCoords [Fintype Y] {n : ℕ} (t : OracleTree (Fin n × X) Y Out) :
    t.shiftCoords.depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | query q next ih => simp [shiftCoords, ih]

/-- Run `n` single-instance trees `ts 0, …, ts (n - 1)` sequentially on oracles `0, …, n - 1`
and collect their tuple of outputs `Fin n → Out`. -/
@[expose] def prodSeq : {n : ℕ} → (Fin n → OracleTree X Y Out) →
    OracleTree (Fin n × X) Y (Fin n → Out)
  | 0, _ => leaf Fin.elim0
  | _ + 1, ts =>
      ((ts 0).onCoord 0).bind fun o₀ ↦
        ((prodSeq fun i ↦ ts i.succ).shiftCoords).map fun os ↦ Fin.cons o₀ os

/-- Depth of `prodSeq ts` is at most the sum of depths of the constituent trees. -/
theorem depth_prodSeq_le [Fintype Y] :
    ∀ {n : ℕ} (ts : Fin n → OracleTree X Y Out),
      (prodSeq ts).depth ≤ ∑ i : Fin n, (ts i).depth
  | 0, _ => by simp [prodSeq]
  | n + 1, ts => by
    rw [Fin.sum_univ_succ]
    refine (depth_bind_le _ _ (d := ∑ i : Fin n, (ts i.succ).depth) fun o₀ ↦ ?_).trans ?_
    · simp only [depth_map, depth_shiftCoords]
      exact depth_prodSeq_le fun i ↦ ts i.succ
    · simp

/-- Skeleton of `bind` when all continuations share the same skeleton `s₂`. -/
theorem skeleton_bind_eq (t : OracleTree X Y Out) (k : Out → OracleTree X Y Out')
    (s₂ : OracleTree X Y Unit) (hk : ∀ o, (k o).skeleton = s₂) :
    (t.bind k).skeleton = t.skeleton.bind fun _ ↦ s₂ := by
  induction t with
  | leaf o => simpa [bind, skeleton, map] using hk o
  | query x next ih =>
    simp only [bind, skeleton, map]
    congr 1
    funext y
    exact ih y

theorem expectedCost_shiftCoords [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    {n : ℕ} (t : OracleTree (Fin n × X) Y Out) (θ : Fin (n + 1) → Θ) :
    t.shiftCoords.expectedCost (N.prod (n + 1)) θ =
      t.expectedCost (N.prod n) (fun i ↦ θ i.succ) := by
  induction t with
  | leaf _ => rfl
  | query q next ih =>
    simp only [shiftCoords, expectedCost]
    congr 1
    exact sum_congr rfl fun y _ ↦ congrArg (N.prob (θ q.1.succ) q.2 y * ·) (ih y)

/-- Shifting coordinates preserves `stepProb` on the tail parameters. -/
theorem stepProb_shiftCoords [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    {n : ℕ} (t : OracleTree (Fin n × X) Y Out) (θ : Fin (n + 1) → Θ) (k : ℕ) :
    t.shiftCoords.stepProb (N.prod (n + 1)) θ k =
      t.stepProb (N.prod n) (fun i ↦ θ i.succ) k := by
  induction t generalizing k with
  | leaf _ => cases k <;> rfl
  | query q next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [shiftCoords, stepProb]
      exact sum_congr rfl fun y _ ↦ congrArg (N.prob (θ q.1.succ) q.2 y * ·) (ih y k)

theorem expectedCost_prodSeq [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) :
    ∀ {n : ℕ} (ts : Fin n → OracleTree X Y Out) (θ : Fin n → Θ),
      (prodSeq ts).expectedCost (N.prod n) θ = ∑ i : Fin n, (ts i).expectedCost N (θ i)
  | 0, _, _ => by simp [prodSeq]
  | n + 1, ts, θ => by
    rw [Fin.sum_univ_succ]
    have hskel : (prodSeq ts).skeleton =
        (((ts 0).onCoord 0).skeleton.bind fun _ ↦
          ((prodSeq fun i ↦ ts i.succ).shiftCoords).skeleton) :=
      skeleton_bind_eq _ _ _ fun _ ↦ skeleton_map _ _
    rw [← expectedCost_skeleton, hskel, expectedCost_bind_const, expectedCost_skeleton,
      expectedCost_skeleton, expectedCost_shiftCoords, expectedCost_prodSeq]
    congr 1
    have hon : ((ts 0).onCoord 0).expectedCost (N.prod (n + 1)) θ =
        (ts 0).expectedCost N (θ 0) := by
      rw [((ts 0).onCoord 0).expectedCost_eq_sum_stepProb _ _ le_rfl,
        (ts 0).expectedCost_eq_sum_stepProb _ _ le_rfl, depth_onCoord]
      exact sum_congr rfl fun k _ ↦ by rw [stepProb_onCoord]
    exact hon

theorem errorProb_bind_const_map [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (t₁ : OracleTree X Y Out) (t₂ : OracleTree X Y Out') (g : Out → Out' → Out'')
    (F : Θ → Set Out'') (θ : Θ) {S : Set Out} (hS : ∀ o₁ o₂, g o₁ o₂ ∈ F θ ↔ o₁ ∈ S) :
    (t₁.bind fun o₁ ↦ t₂.map fun o₂ ↦ g o₁ o₂).errorProb N F θ =
      t₁.errorProb N (fun _ ↦ S) θ := by
  classical
  have hmap : ∀ o₁ : Out,
      (t₂.map fun o₂ ↦ g o₁ o₂).errorProb N F θ = if o₁ ∈ S then 0 else 1 := fun o₁ ↦ by
    induction t₂ with
    | leaf o₂ => simp [map, errorProb_leaf, hS o₁ o₂]
    | query x next ih =>
      simp only [map, errorProb_query, ih, ← sum_mul, N.sum_prob θ x, one_mul]
  induction t₁ with
  | leaf o₁ => simp [bind, hmap o₁, errorProb_leaf]
  | query x next ih => simp [bind, ih]

/-- Error probability of a sequential composition depending only on the second output. -/
theorem errorProb_bind_snd_map [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (t₁ : OracleTree X Y Out) (t₂ : OracleTree X Y Out') (g : Out → Out' → Out'')
    (F : Θ → Set Out'') (θ : Θ) {S : Set Out'} (hS : ∀ o₁ o₂, g o₁ o₂ ∈ F θ ↔ o₂ ∈ S) :
    (t₁.bind fun o₁ ↦ t₂.map fun o₂ ↦ g o₁ o₂).errorProb N F θ =
      t₂.errorProb N (fun _ ↦ S) θ := by
  classical
  have hmap : ∀ o₁ : Out,
      (t₂.map fun o₂ ↦ g o₁ o₂).errorProb N F θ = t₂.errorProb N (fun _ ↦ S) θ := fun o₁ ↦ by
    induction t₂ with
    | leaf o₂ => simp [map, errorProb_leaf, hS o₁ o₂]
    | query x next ih => simp [map, ih]
  induction t₁ with
  | leaf o₁ => exact hmap o₁
  | query x next ih =>
    simp only [bind, errorProb_query, ih, ← sum_mul, N.sum_prob θ x, one_mul]

theorem errorProb_prodSeq_coord [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) :
    ∀ {n : ℕ} (ts : Fin n → OracleTree X Y Out) (i : Fin n) (θ : Fin n → Θ),
      (prodSeq ts).errorProb (N.prod n) (coordTarget F i) θ =
        (ts i).errorProb N F (θ i)
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, ts, i, θ => by
    refine Fin.cases ?_ ?_ i
    · simp only [prodSeq]
      rw [errorProb_bind_const_map (S := F (θ 0)) _ _ _ _ _ _
        (fun o₁ o₂ ↦ by simp [coordTarget])]
      induction ts 0 with
      | leaf o => classical simp [onCoord, errorProb_leaf]
      | query x next ih =>
        simp only [onCoord, errorProb_query]
        exact sum_congr rfl fun y _ ↦ congrArg (N.prob (θ 0) x y * ·) (ih y)
    · intro j
      simp only [prodSeq]
      rw [errorProb_bind_snd_map (S := coordTarget F j fun k ↦ θ k.succ) _ _ _ _ _ _
        (fun o₁ o₂ ↦ by simp [coordTarget])]
      rw [← errorProb_prodSeq_coord N F (fun k ↦ ts k.succ) j (fun k ↦ θ k.succ)]
      generalize prodSeq (fun k : Fin n ↦ ts k.succ) = u
      induction u with
      | leaf o => classical simp [shiftCoords, errorProb_leaf]
      | query q next ih =>
        simp only [shiftCoords, errorProb_query]
        exact sum_congr rfl fun y _ ↦ congrArg (N.prob (θ q.1.succ) q.2 y * ·) (ih y)

/-- Variance of query count is additive over `prodSeq`. -/
theorem expectedSqCost_prodSeq [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) :
    ∀ {n : ℕ} (ts : Fin n → OracleTree X Y Out) (θ : Fin n → Θ),
      (prodSeq ts).expectedSqCost (N.prod n) θ -
          (prodSeq ts).expectedCost (N.prod n) θ ^ 2 =
        ∑ i : Fin n, ((ts i).expectedSqCost N (θ i) - (ts i).expectedCost N (θ i) ^ 2)
  | 0, _, _ => by simp [prodSeq, expectedSqCost, stepProb]
  | n + 1, ts, θ => by
    rw [Fin.sum_univ_succ, ← expectedSqCost_prodSeq N (fun i ↦ ts i.succ) (fun i ↦ θ i.succ)]
    let u₁ := ((ts (0 : Fin (n + 1))).onCoord (0 : Fin (n + 1))).skeleton
    let u₂ := ((prodSeq fun i ↦ ts i.succ).shiftCoords).skeleton
    have hskel : (prodSeq ts).skeleton = u₁.bind fun _ ↦ u₂ :=
      skeleton_bind_eq _ _ _ fun _ ↦ skeleton_map _ _
    have hB : (u₁.bind fun _ ↦ u₂).depth ≤ u₁.depth + u₂.depth :=
      depth_bind_le u₁ _ fun _ ↦ le_rfl
    have hsq : (u₁.bind fun _ ↦ u₂).expectedSqCost (N.prod (n + 1)) θ =
        u₁.expectedSqCost (N.prod (n + 1)) θ +
          2 * u₁.expectedCost (N.prod (n + 1)) θ * u₂.expectedCost (N.prod (n + 1)) θ +
          u₂.expectedSqCost (N.prod (n + 1)) θ := by
      rw [expectedSqCost_eq_sum_stepProb _ _ _ hB]
      simp_rw [stepProb_bind_const, mul_sum]
      rw [Finset.sum_sigma']
      have hsub : (range (u₁.depth + 1) ×ˢ range (u₂.depth + 1)).image
          (fun p : ℕ × ℕ ↦ (⟨p.1 + p.2, p⟩ : Σ k, ℕ × ℕ)) ⊆
          (range (u₁.depth + u₂.depth + 1)).sigma Finset.antidiagonal := by
        intro s hs
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
        simp only [Finset.mem_product, Finset.mem_range] at hab
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, and_true]
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image fun _ _ _ _ h ↦ congrArg Sigma.snd h, Finset.sum_product]
        have hexp : ∀ a b : ℕ, ((a + b : ℕ) : ℝ) ^ 2 *
            (u₁.stepProb (N.prod (n + 1)) θ a * u₂.stepProb (N.prod (n + 1)) θ b) =
            ((a : ℝ) ^ 2 * u₁.stepProb (N.prod (n + 1)) θ a) *
              u₂.stepProb (N.prod (n + 1)) θ b +
            (2 * ((a : ℝ) * u₁.stepProb (N.prod (n + 1)) θ a)) *
              ((b : ℝ) * u₂.stepProb (N.prod (n + 1)) θ b) +
            u₁.stepProb (N.prod (n + 1)) θ a *
              ((b : ℝ) ^ 2 * u₂.stepProb (N.prod (n + 1)) θ b) := fun a b ↦ by
          push_cast; ring
        simp only [hexp, sum_add_distrib, ← mul_sum, ← sum_mul,
          u₁.sum_stepProb _ _ le_rfl, u₂.sum_stepProb _ _ le_rfl, mul_one, one_mul,
          ← u₁.expectedCost_eq_sum_stepProb _ _ le_rfl,
          ← u₂.expectedCost_eq_sum_stepProb _ _ le_rfl]
        unfold expectedSqCost
        ring
      · rintro ⟨k, a, b⟩ hs hnot
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
        have hnotin : (a, b) ∉ range (u₁.depth + 1) ×ˢ range (u₂.depth + 1) := by
          intro hmem
          apply hnot
          refine Finset.mem_image.mpr ⟨(a, b), hmem, ?_⟩
          exact Sigma.ext hs.2 HEq.rfl
        simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt,
          Nat.succ_le_iff] at hnotin
        rcases hnotin with ha | hb
        · simp [u₁.stepProb_eq_zero_of_gt _ _ ha]
        · simp [u₂.stepProb_eq_zero_of_gt _ _ hb]
    have hcost : (u₁.bind fun _ ↦ u₂).expectedCost (N.prod (n + 1)) θ =
        u₁.expectedCost (N.prod (n + 1)) θ + u₂.expectedCost (N.prod (n + 1)) θ :=
      expectedCost_bind_const _ _ u₁ u₂
    have hu₁_c : u₁.expectedCost (N.prod (n + 1)) θ = (ts 0).expectedCost N (θ 0) := by
      simp only [u₁, expectedCost_skeleton]
      rw [((ts 0).onCoord 0).expectedCost_eq_sum_stepProb _ _ le_rfl,
        (ts 0).expectedCost_eq_sum_stepProb _ _ le_rfl, depth_onCoord]
      exact sum_congr rfl fun k _ ↦ by rw [stepProb_onCoord]
    have hu₁_s : u₁.expectedSqCost (N.prod (n + 1)) θ = (ts 0).expectedSqCost N (θ 0) := by
      dsimp only [u₁]
      rw [expectedSqCost_skeleton, expectedSqCost, expectedSqCost, depth_onCoord]
      simp_rw [stepProb_onCoord]
    have hu₂_c : u₂.expectedCost (N.prod (n + 1)) θ =
        (prodSeq fun i ↦ ts i.succ).expectedCost (N.prod n) (fun i ↦ θ i.succ) := by
      simp only [u₂, expectedCost_skeleton, expectedCost_shiftCoords]
    have hu₂_s : u₂.expectedSqCost (N.prod (n + 1)) θ =
        (prodSeq fun i ↦ ts i.succ).expectedSqCost (N.prod n) (fun i ↦ θ i.succ) := by
      dsimp only [u₂]
      rw [expectedSqCost_skeleton, expectedSqCost, expectedSqCost, depth_shiftCoords]
      simp_rw [stepProb_shiftCoords]
    rw [← expectedSqCost_skeleton (t := prodSeq ts), ← expectedCost_skeleton (t := prodSeq ts),
      hskel, hsq, hcost, hu₁_c, hu₁_s, hu₂_c, hu₂_s]
    ring

/-- Truncate a tree after at most `B` oracle queries, returning `o₀` if not yet halted. -/
@[expose] def truncate (o₀ : Out) : ℕ → OracleTree X Y Out → OracleTree X Y Out
  | 0, leaf o => leaf o
  | 0, query _ _ => leaf o₀
  | _ + 1, leaf o => leaf o
  | B + 1, query x next => query x fun y ↦ (next y).truncate o₀ B

@[simp] theorem truncate_zero_leaf (o₀ o : Out) :
    (leaf o : OracleTree X Y Out).truncate o₀ 0 = leaf o := rfl

@[simp] theorem truncate_zero_query (o₀ : Out) (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).truncate o₀ 0 = leaf o₀ := rfl

@[simp] theorem truncate_succ_leaf (o₀ o : Out) (B : ℕ) :
    (leaf o : OracleTree X Y Out).truncate o₀ (B + 1) = leaf o := rfl

@[simp] theorem truncate_succ_query (o₀ : Out) (B : ℕ) (x : X) (next : Y → OracleTree X Y Out) :
    (query x next).truncate o₀ (B + 1) = query x fun y ↦ (next y).truncate o₀ B := rfl

/-- Truncating at `B` caps worst-case depth at `B`. -/
theorem depth_truncate_le [Fintype Y] (o₀ : Out) (B : ℕ) (t : OracleTree X Y Out) :
    (t.truncate o₀ B).depth ≤ B := by
  induction B generalizing t with
  | zero => cases t <;> simp [truncate]
  | succ B ih =>
    cases t with
    | leaf _ => simp [truncate]
    | query x next =>
      simp only [truncate, depth_query, Nat.add_le_add_iff_right, Finset.sup_le_iff]
      exact fun y _ ↦ ih (next y)

/-- Tail probability `Pr_θ(cost(t) > B) = ∑_{B < k ≤ depth(t)} stepProb t k`. -/
@[expose] def tailProb [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ)
    (t : OracleTree X Y Out) (B : ℕ) : ℝ :=
  ∑ k ∈ (range (t.depth + 1)).filter (B < ·), t.stepProb N θ k

theorem tailProb_eq_sum [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (θ : Θ)
    (t : OracleTree X Y Out) (B : ℕ) :
    t.tailProb N θ B = ∑ k ∈ (range (t.depth + 1)).filter (B < ·), t.stepProb N θ k := rfl

@[simp] theorem tailProb_skeleton [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) (B : ℕ) :
    t.skeleton.tailProb N θ B = t.tailProb N θ B := by
  simp [tailProb, depth_skeleton, stepProb_skeleton N θ t]

@[simp] theorem tailProb_leaf [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (o : Out) (B : ℕ) :
    (leaf o : OracleTree X Y Out).tailProb N θ B = 0 := by
  rw [tailProb_eq_sum N θ (leaf o) B]
  simp [sum_filter]

/-- Extending the summation horizon preserves `tailProb`. -/
theorem tailProb_eq_sum_range [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (θ : Θ) (t : OracleTree X Y Out) (B : ℕ) {M : ℕ} (hM : t.depth ≤ M) :
    t.tailProb N θ B = ∑ k ∈ (range (M + 1)).filter (B < ·), t.stepProb N θ k := by
  unfold tailProb
  refine Finset.sum_subset (filter_subset_filter _ (range_mono (Nat.succ_le_succ hM)))
    fun k hk hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk hnot
  have hgt : t.depth < k := by omega
  exact t.stepProb_eq_zero_of_gt N θ hgt

/-- Truncating after `B` steps increases error probability by at most `tailProb N θ t B`. -/
theorem errorProb_truncate_le [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) (o₀ : Out) (B : ℕ) (t : OracleTree X Y Out) :
    (t.truncate o₀ B).errorProb N F θ ≤ t.errorProb N F θ + t.tailProb N θ B := by
  classical
  induction B generalizing t with
  | zero =>
    cases t with
    | leaf o =>
      simp only [truncate, tailProb, depth_leaf]
      linarith [sum_nonneg fun k (_ : k ∈ (range 1).filter (0 < ·)) ↦
        (leaf o : OracleTree X Y Out).stepProb_nonneg N θ k]
    | query x next =>
      have htail : (query x next).tailProb N θ 0 = 1 := by
        have hsum := (query x next).sum_stepProb N θ le_rfl
        rw [sum_range_succ'] at hsum
        simp only [stepProb, add_zero] at hsum
        unfold tailProb
        have hfilt : (range ((query x next).depth + 1)).filter (0 < ·) =
            (range (query x next).depth).image Nat.succ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          exact ⟨fun ⟨_, _⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨m, _, h⟩ ↦ by omega⟩
        rw [hfilt, sum_image fun _ _ _ _ h ↦ Nat.succ.inj h]
        exact hsum
      rw [htail]
      simp only [truncate, errorProb_leaf]
      have hnn := (query x next).errorProb_nonneg N F θ
      split_ifs <;> linarith
  | succ B ih =>
    cases t with
    | leaf o =>
      simp only [truncate, tailProb, depth_leaf]
      linarith [sum_nonneg fun k (_ : k ∈ (range 1).filter (B + 1 < ·)) ↦
        (leaf o : OracleTree X Y Out).stepProb_nonneg N θ k]
    | query x next =>
      have htail : (query x next).tailProb N θ (B + 1) =
          ∑ y, N.prob θ x y * (next y).tailProb N θ B := by
        let D := Finset.univ.sup fun y ↦ (next y).depth
        have hsub : ∀ y : Y, (next y).depth ≤ D :=
          fun y ↦ Finset.le_sup (f := fun y ↦ (next y).depth) (Finset.mem_univ y)
        simp_rw [fun y ↦ (next y).tailProb_eq_sum_range N θ B (hsub y), mul_sum]
        rw [sum_comm]
        unfold tailProb
        have hfilt : (range (D + 1 + 1)).filter (B + 1 < ·) =
            ((range (D + 1)).filter (B < ·)).image Nat.succ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          exact ⟨fun ⟨_, _⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
            fun ⟨m, ⟨_, _⟩, h⟩ ↦ by omega⟩
        change ∑ k ∈ (range (D + 1 + 1)).filter (B + 1 < ·), _ = _
        rw [hfilt, sum_image fun _ _ _ _ h ↦ Nat.succ.inj h]
        rfl
      rw [htail]
      simp only [truncate, errorProb_query, ← sum_add_distrib, ← mul_add]
      exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (ih (next y)) (N.prob_nonneg θ x y)


end Basic

end OracleTree

end Papers.arxiv_2408_15570
