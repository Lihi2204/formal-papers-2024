module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.CompositeProximal
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2407_18182.StateAdjoint

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Nominal, Reference SAA, Birge Performance Metrics, and Box-Uniform Parameter Spaces

Formalizes Section 8.0 of Melnikov and Milz (`arXiv:2407.18182v2`): finite-dimensional
hyperrectangle parameter spaces with
independent uniformly distributed coordinates, nominal and reference Sample Average Approximation
(SAA) optimal control formulations ($N_{\text{ref}} = 4096$), reference proximal criticality
residuals, and Birge's expected policy performance (`EPP`), reference performance (`RP`), and
value of the stochastic solution (`VSS`, `VSS / EPP`) together with nonnegativity and boundedness
guarantees, under standard Lean axioms.

## Main declarations

- Hyperrectangle box distributions: `hyperrectSupport`, `uniformIntervalMeasure`,
  `hyperrectMeasure`, `isProbabilityMeasure_hyperrectMeasure`, `iIndepFun_hyperrectMeasure`,
  `map_coord_hyperrectMeasure`, `integral_coord_hyperrectMeasure`, `integral_val_hyperrectMeasure`,
  `integral_val_mem_hyperrectSupport`, `isCompact_hyperrectSupport`, `isClosed_hyperrectSupport`,
  `convex_hyperrectSupport`.
- Nominal and reference SAA formulations: `defaultRefSampleCount`, `nominalReducedCost`,
  `bochnerNominalReducedCost`, `nominalCompositeObj`, `refReducedCost`, `refCompositeObj`,
  `refCriticality`, `refCriticality_nonneg`, `hasRelGateauxGradAt_refReducedCost`,
  `relGateauxGrad_refReducedCost_eq`, `refCriticality_eq_compositeCriticality_relGateauxGrad`.
- Birge performance metrics: `expectedPolicyPerf`, `refPerf`, `valueStochasticSol`,
  `relValueStochasticSol`, `refPerf_eq_toReal_of_isMinOn`,
  `refPerf_le_expectedPolicyPerf_of_isMinOn`, `valueStochasticSol_nonneg_of_isMinOn`,
  `valueStochasticSol_refPerf_nonneg`, `relValueStochasticSol_nonneg_of_isMinOn`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`),
Section 8 introductory paragraphs (lines 1222–1296).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. Hyperrectangle Parameter Spaces and Uniform Product Probability Measures -/

section HyperrectangleMeasures

/-- Closed hyperrectangle $\prod_{i=0}^{d-1} [\mathrm{lo}_i, \mathrm{hi}_i] \subset \mathbb{R}^d$.
-/
def hyperrectSupport {d : ℕ} (lo hi : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i)

theorem hyperrectSupport_def {d : ℕ} (lo hi : Fin d → ℝ) :
    hyperrectSupport lo hi = Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i) := by rfl

@[simp, grind =]
theorem mem_hyperrectSupport_iff {d : ℕ} {lo hi x : Fin d → ℝ} :
    x ∈ hyperrectSupport lo hi ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
  simp only [hyperrectSupport_def, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]

/-- Compactness of `hyperrectSupport lo hi` in `Fin d → ℝ`. -/
theorem isCompact_hyperrectSupport {d : ℕ} (lo hi : Fin d → ℝ) :
    IsCompact (hyperrectSupport lo hi) := by
  rw [hyperrectSupport_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Closedness of `hyperrectSupport lo hi` in `Fin d → ℝ`. -/
theorem isClosed_hyperrectSupport {d : ℕ} (lo hi : Fin d → ℝ) :
    IsClosed (hyperrectSupport lo hi) :=
  (isCompact_hyperrectSupport lo hi).isClosed

/-- Convexity of `hyperrectSupport lo hi` in `Fin d → ℝ`. -/
theorem convex_hyperrectSupport {d : ℕ} (lo hi : Fin d → ℝ) :
    Convex ℝ (hyperrectSupport lo hi) := by
  rw [hyperrectSupport_def]
  exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- Polish space structure on the closed subtype `↥(hyperrectSupport lo hi)`. -/
theorem polishSpace_hyperrectSupport {d : ℕ} (lo hi : Fin d → ℝ) :
    PolishSpace ↥(hyperrectSupport lo hi) :=
  (isClosed_hyperrectSupport lo hi).polishSpace

/-- Compact space structure on `↥(hyperrectSupport lo hi)`. -/
theorem compactSpace_hyperrectSupport {d : ℕ} (lo hi : Fin d → ℝ) :
    CompactSpace ↥(hyperrectSupport lo hi) :=
  isCompact_iff_compactSpace.mp (isCompact_hyperrectSupport lo hi)

/-- Uniform probability measure on the compact interval `[a, b]` (`a < b`). -/
noncomputable def uniformIntervalMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)

theorem uniformIntervalMeasure_def (a b : ℝ) :
    uniformIntervalMeasure a b = (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b) := by
  rfl

/-- `uniformIntervalMeasure a b` is a probability measure whenever `a < b`. -/
theorem isProbabilityMeasure_uniformIntervalMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIntervalMeasure a b) := by
  refine ⟨?_⟩
  rw [uniformIntervalMeasure_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    ENNReal.ofReal_ne_top

private lemma uniformIntervalMeasure_Icc {a b : ℝ} (hab : a < b) :
    uniformIntervalMeasure a b (Icc a b) = 1 := by
  rw [uniformIntervalMeasure_def, smul_apply, Measure.restrict_apply measurableSet_Icc,
    inter_self, Real.volume_Icc, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    ENNReal.ofReal_ne_top

/-- Product uniform probability measure restricted to the subtype `↥(hyperrectSupport lo hi)`. -/
noncomputable def hyperrectMeasure {d : ℕ} (lo hi : Fin d → ℝ) :
    Measure ↥(hyperrectSupport lo hi) :=
  Measure.comap Subtype.val (Measure.pi fun i ↦ uniformIntervalMeasure (lo i) (hi i))

theorem hyperrectMeasure_def {d : ℕ} (lo hi : Fin d → ℝ) :
    hyperrectMeasure lo hi =
      Measure.comap Subtype.val (Measure.pi fun i ↦ uniformIntervalMeasure (lo i) (hi i)) := by
  rfl

/-- `hyperrectMeasure lo hi` is a probability measure whenever `∀ i, lo i < hi i`. -/
theorem isProbabilityMeasure_hyperrectMeasure {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ i, lo i < hi i) : IsProbabilityMeasure (hyperrectMeasure lo hi) := by
  have : ∀ i, IsProbabilityMeasure (uniformIntervalMeasure (lo i) (hi i)) :=
    fun i ↦ isProbabilityMeasure_uniformIntervalMeasure (h i)
  have hmeas : MeasurableSet (hyperrectSupport lo hi) := by
    rw [hyperrectSupport_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  refine ⟨?_⟩
  rw [hyperrectMeasure_def,
    Measure.comap_apply _ Subtype.coe_injective (fun _ ↦ hmeas.subtype_image) _ MeasurableSet.univ,
    Subtype.coe_image_univ, hyperrectSupport_def, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ ↦ uniformIntervalMeasure_Icc (h i)

/-- Pushing `hyperrectMeasure lo hi` forward along `Subtype.val` recovers the product of coordinate
uniform measures on `Fin d → ℝ`. -/
theorem map_subtype_hyperrectMeasure {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i) :
    Measure.map Subtype.val (hyperrectMeasure lo hi) =
      Measure.pi fun i ↦ uniformIntervalMeasure (lo i) (hi i) := by
  have : ∀ i, IsProbabilityMeasure (uniformIntervalMeasure (lo i) (hi i)) :=
    fun i ↦ isProbabilityMeasure_uniformIntervalMeasure (h i)
  have hS : MeasurableSet (hyperrectSupport lo hi) := by
    rw [hyperrectSupport_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hyperrectMeasure_def, map_comap_subtype_coe hS]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff, show {a | a ∉ hyperrectSupport lo hi} = (hyperrectSupport lo hi)ᶜ from rfl,
    prob_compl_eq_zero_iff hS, hyperrectSupport_def, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ ↦ uniformIntervalMeasure_Icc (h i)

/-- Measure-preserving property of `Subtype.val` from `hyperrectMeasure lo hi` to the product
uniform measure. -/
theorem measurePreserving_subtype_hyperrectMeasure {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ i, lo i < hi i) :
    MeasurePreserving Subtype.val (hyperrectMeasure lo hi)
      (Measure.pi fun i ↦ uniformIntervalMeasure (lo i) (hi i)) :=
  ⟨measurable_subtype_coe, map_subtype_hyperrectMeasure h⟩

/-- Marginal law of coordinate `i` under `hyperrectMeasure lo hi` is `uniformIntervalMeasure`. -/
theorem map_coord_hyperrectMeasure {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i)
    (i : Fin d) :
    Measure.map (fun ξ : ↥(hyperrectSupport lo hi) ↦ (ξ : Fin d → ℝ) i) (hyperrectMeasure lo hi) =
      uniformIntervalMeasure (lo i) (hi i) := by
  have : ∀ j, IsProbabilityMeasure (uniformIntervalMeasure (lo j) (hi j)) :=
    fun j ↦ isProbabilityMeasure_uniformIntervalMeasure (h j)
  have hcomp : (fun ξ : ↥(hyperrectSupport lo hi) ↦ (ξ : Fin d → ℝ) i) =
      (fun x : Fin d → ℝ ↦ x i) ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_subtype_coe,
    map_subtype_hyperrectMeasure h, (measurePreserving_eval _ i).map_eq]

/-- Independence of the coordinate projections `ξ ↦ (ξ : Fin d → ℝ) i` under
`hyperrectMeasure lo hi`. -/
theorem iIndepFun_hyperrectMeasure {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i) :
    ProbabilityTheory.iIndepFun
      (fun i (ξ : ↥(hyperrectSupport lo hi)) ↦ (ξ : Fin d → ℝ) i)
      (hyperrectMeasure lo hi) := by
  have : IsProbabilityMeasure (hyperrectMeasure lo hi) := isProbabilityMeasure_hyperrectMeasure h
  have hmeas : ∀ i, Measurable (fun ξ : ↥(hyperrectSupport lo hi) ↦ ξ.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_subtype_coe
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (f := fun i (ξ : ↥(hyperrectSupport lo hi)) ↦ ξ.1 i)
    (fun i ↦ (hmeas i).aemeasurable)]
  simp_rw [map_coord_hyperrectMeasure h]
  exact map_subtype_hyperrectMeasure h

/-- Expectation of the identity function under `uniformIntervalMeasure a b` equals `(a + b) / 2`. -/
theorem integral_uniformIntervalMeasure {a b : ℝ} (hab : a < b) :
    ∫ x : ℝ, x ∂(uniformIntervalMeasure a b) = (a + b) / 2 := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x _ ↦
    (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2).congr_deriv
      (by dsimp only [id]; ring)
  have hid : (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id : Continuous fun x : ℝ ↦ x).intervalIntegrable a b)]
    ring
  rw [uniformIntervalMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le, hid, smul_eq_mul]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [hba]; ring

/-- Expectation of the `i`-th coordinate under `hyperrectMeasure lo hi` equals `(lo i + hi i) / 2`.
-/
theorem integral_coord_hyperrectMeasure {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i)
    (i : Fin d) :
    ∫ ξ : ↥(hyperrectSupport lo hi), (ξ : Fin d → ℝ) i ∂(hyperrectMeasure lo hi) =
      (lo i + hi i) / 2 := by
  have hmeas : Measurable (fun ξ : ↥(hyperrectSupport lo hi) ↦ (ξ : Fin d → ℝ) i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have heq : ∫ ξ : ↥(hyperrectSupport lo hi), (ξ : Fin d → ℝ) i ∂(hyperrectMeasure lo hi) =
      ∫ x : ℝ, x ∂(Measure.map (fun ξ : ↥(hyperrectSupport lo hi) ↦ (ξ : Fin d → ℝ) i)
        (hyperrectMeasure lo hi)) :=
    (integral_map hmeas.aemeasurable aestronglyMeasurable_id).symm
  rw [heq, map_coord_hyperrectMeasure h i]
  exact integral_uniformIntervalMeasure (h i)

/-- Expectation of the parameter vector `ξ ↦ (ξ : Fin d → ℝ)` under `hyperrectMeasure lo hi`
equals the midpoint vector `fun i ↦ (lo i + hi i) / 2`. -/
theorem integral_val_hyperrectMeasure {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i) :
    ∫ ξ : ↥(hyperrectSupport lo hi), (ξ : Fin d → ℝ) ∂(hyperrectMeasure lo hi) =
      fun i ↦ (lo i + hi i) / 2 := by
  have : IsProbabilityMeasure (hyperrectMeasure lo hi) := isProbabilityMeasure_hyperrectMeasure h
  have hint : Integrable (fun ξ : ↥(hyperrectSupport lo hi) ↦ (ξ : Fin d → ℝ))
      (hyperrectMeasure lo hi) := by
    obtain ⟨C, hC⟩ := (isCompact_hyperrectSupport lo hi).isBounded.exists_norm_le
    refine Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable C ?_
    exact Eventually.of_forall fun ξ ↦ hC (ξ : Fin d → ℝ) ξ.2
  ext i
  change ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
      (∫ ξ : ↥(hyperrectSupport lo hi), (ξ : Fin d → ℝ) ∂(hyperrectMeasure lo hi)) = _
  rw [← (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).integral_comp_comm hint]
  exact integral_coord_hyperrectMeasure h i

/-- For any probability measure on `↥(hyperrectSupport lo hi)`, the Bochner expectation of the
ambient parameter vector remains inside `hyperrectSupport lo hi`. -/
theorem integral_val_mem_hyperrectSupport {d : ℕ} {lo hi : Fin d → ℝ}
    {μ : Measure ↥(hyperrectSupport lo hi)} [IsProbabilityMeasure μ] :
    (∫ ξ : ↥(hyperrectSupport lo hi), (ξ : Fin d → ℝ) ∂μ) ∈ hyperrectSupport lo hi := by
  have hint : Integrable (fun ξ : ↥(hyperrectSupport lo hi) ↦ (ξ : Fin d → ℝ)) μ := by
    obtain ⟨C, hC⟩ := (isCompact_hyperrectSupport lo hi).isBounded.exists_norm_le
    refine Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable C ?_
    exact Eventually.of_forall fun ξ ↦ hC (ξ : Fin d → ℝ) ξ.2
  rw [mem_hyperrectSupport_iff]; intro i
  let pᵢ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hint_i : Integrable (fun ξ : ↥(hyperrectSupport lo hi) ↦ pᵢ (ξ : Fin d → ℝ)) μ :=
    pᵢ.integrable_comp hint
  change lo i ≤ pᵢ (∫ ξ : ↥(hyperrectSupport lo hi), (ξ : Fin d → ℝ) ∂μ) ∧
    pᵢ (∫ ξ : ↥(hyperrectSupport lo hi), (ξ : Fin d → ℝ) ∂μ) ≤ hi i
  rw [← pᵢ.integral_comp_comm hint]
  refine ⟨?_, ?_⟩
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const (lo i)) hint_i fun ξ ↦
        (mem_hyperrectSupport_iff.mp ξ.2 i).1
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hint_i (integrable_const (hi i)) fun ξ ↦
        (mem_hyperrectSupport_iff.mp ξ.2 i).2

end HyperrectangleMeasures

/-! ### 2. Nominal Problem, Reference SAA Problem, and Birge Performance Metrics -/

section NominalReferenceAndBirge

/-- Reference sample count $N_{\text{ref}} := 4096$ used in Section 8. -/
def defaultRefSampleCount : ℕ := 4096

theorem defaultRefSampleCount_def : defaultRefSampleCount = 4096 := by rfl

/-- Reduced cost of the nominal optimal control problem evaluated at deterministic mean parameter
$\bar\xi = \mathbb{E}[\xi] \in \Xi$. -/
noncomputable def nominalReducedCost {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ξMean : Ξ) (u : ControlSpace m) : ℝ :=
  reducedCost f₀ f₁ F x₀ u ξMean

theorem nominalReducedCost_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ξMean : Ξ) :
    nominalReducedCost f₀ f₁ F x₀ ξMean = fun u ↦ reducedCost f₀ f₁ F x₀ u ξMean := by rfl

@[simp, grind =]
theorem nominalReducedCost_apply {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ξMean : Ξ) (u : ControlSpace m) :
    nominalReducedCost f₀ f₁ F x₀ ξMean u = reducedCost f₀ f₁ F x₀ u ξMean := by rfl

/-- Bochner-expectation form of the nominal reduced cost $T(u, \mathbb{E}[\xi])$ when the
parameter space is a real normed space `E`. -/
noncomputable def bochnerNominalReducedCost {n m : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ : StateSpace n → E → StateSpace n) (f₁ : StateSpace n → E → ControlMatrix n m)
    (F : StateSpace n → E → ℝ) (x₀ : E → StateSpace n) (P : Measure Ω) (ξ : Ω → E)
    (u : ControlSpace m) : ℝ :=
  reducedCost f₀ f₁ F x₀ u (∫ ω, ξ ω ∂P)

theorem bochnerNominalReducedCost_def {n m : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ : StateSpace n → E → StateSpace n) (f₁ : StateSpace n → E → ControlMatrix n m)
    (F : StateSpace n → E → ℝ) (x₀ : E → StateSpace n) (P : Measure Ω) (ξ : Ω → E) :
    bochnerNominalReducedCost f₀ f₁ F x₀ P ξ =
      fun u ↦ reducedCost f₀ f₁ F x₀ u (∫ ω, ξ ω ∂P) := by rfl

@[simp, grind =]
theorem bochnerNominalReducedCost_apply {n m : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ : StateSpace n → E → StateSpace n) (f₁ : StateSpace n → E → ControlMatrix n m)
    (F : StateSpace n → E → ℝ) (x₀ : E → StateSpace n) (P : Measure Ω) (ξ : Ω → E)
    (u : ControlSpace m) :
    bochnerNominalReducedCost f₀ f₁ F x₀ P ξ u = reducedCost f₀ f₁ F x₀ u (∫ ω, ξ ω ∂P) := by
  rfl

/-- Composite objective $T(u, \bar\xi) + \psi(u)$ of the nominal optimal control problem. -/
noncomputable def nominalCompositeObj {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ξMean : Ξ) : ControlSpace m → EReal :=
  VariationalAnalysis.compositeObj (nominalReducedCost f₀ f₁ F x₀ ξMean) ψ

theorem nominalCompositeObj_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ξMean : Ξ) :
    nominalCompositeObj f₀ f₁ F x₀ ψ ξMean =
      VariationalAnalysis.compositeObj (nominalReducedCost f₀ f₁ F x₀ ξMean) ψ := by rfl

@[simp, grind =]
theorem nominalCompositeObj_apply {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ξMean : Ξ) (u : ControlSpace m) :
    nominalCompositeObj f₀ f₁ F x₀ ψ ξMean u =
      (nominalReducedCost f₀ f₁ F x₀ ξMean u : EReal) + ψ u := by rfl

/-- Reference SAA reduced cost $\frac{1}{N_{\text{ref}}} \sum_{i=1}^{N_{\text{ref}}}
T(u, \zeta^i)$ for a deterministic sample vector `ζ : Fin Nref → Ξ`. -/
noncomputable def refReducedCost {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ζ : Fin Nref → Ξ)
    (u : ControlSpace m) : ℝ :=
  (Nref : ℝ)⁻¹ • ∑ i : Fin Nref, reducedCost f₀ f₁ F x₀ u (ζ i)

theorem refReducedCost_def {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ζ : Fin Nref → Ξ) :
    refReducedCost f₀ f₁ F x₀ ζ =
      fun u ↦ (Nref : ℝ)⁻¹ • ∑ i : Fin Nref, reducedCost f₀ f₁ F x₀ u (ζ i) := by rfl

@[simp, grind =]
theorem refReducedCost_apply {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ζ : Fin Nref → Ξ)
    (u : ControlSpace m) :
    refReducedCost f₀ f₁ F x₀ ζ u =
      (Nref : ℝ)⁻¹ • ∑ i : Fin Nref, reducedCost f₀ f₁ F x₀ u (ζ i) := by rfl

/-- Composite objective $\frac{1}{N_{\text{ref}}} \sum_{i=1}^{N_{\text{ref}}} T(u, \zeta^i) +
\psi(u)$ of the reference SAA problem. -/
noncomputable def refCompositeObj {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) : ControlSpace m → EReal :=
  VariationalAnalysis.compositeObj (refReducedCost f₀ f₁ F x₀ ζ) ψ

theorem refCompositeObj_def {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) :
    refCompositeObj f₀ f₁ F x₀ ψ ζ =
      VariationalAnalysis.compositeObj (refReducedCost f₀ f₁ F x₀ ζ) ψ := by rfl

@[simp, grind =]
theorem refCompositeObj_apply {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (u : ControlSpace m) :
    refCompositeObj f₀ f₁ F x₀ ψ ζ u =
      (refReducedCost f₀ f₁ F x₀ ζ u : EReal) + ψ u := by rfl

/-- Reference proximal criticality residual
$\chi_{\text{ref}}(u) := \|u - \mathrm{prox}_{\psi_\alpha}(u - N_{\text{ref}}^{-1}
\sum_{i=1}^{N_{\text{ref}}} \nabla_u T(u, \zeta^i) - \alpha u)\|_{L^2}$. -/
noncomputable def refCriticality {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (α rψ : ℝ) (ζ : Fin Nref → Ξ) (u : ControlSpace m) : ℝ :=
  VariationalAnalysis.compositeCriticality ψ α
    ((Nref : ℝ)⁻¹ • ∑ i : Fin Nref,
      VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v (ζ i))
        (lInftyOpenBall m (2 * rψ)) u)
    u

theorem refCriticality_def {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (α rψ : ℝ) (ζ : Fin Nref → Ξ) :
    refCriticality f₀ f₁ F x₀ ψ α rψ ζ = fun u ↦
      VariationalAnalysis.compositeCriticality ψ α
        ((Nref : ℝ)⁻¹ • ∑ i : Fin Nref,
          VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v (ζ i))
            (lInftyOpenBall m (2 * rψ)) u)
        u := by rfl

@[simp, grind =]
theorem refCriticality_apply {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (α rψ : ℝ) (ζ : Fin Nref → Ξ) (u : ControlSpace m) :
    refCriticality f₀ f₁ F x₀ ψ α rψ ζ u =
      VariationalAnalysis.compositeCriticality ψ α
        ((Nref : ℝ)⁻¹ • ∑ i : Fin Nref,
          VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v (ζ i))
            (lInftyOpenBall m (2 * rψ)) u)
        u := by rfl

/-- Nonnegativity of `refCriticality`. -/
theorem refCriticality_nonneg {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (α rψ : ℝ) (ζ : Fin Nref → Ξ) (u : ControlSpace m) :
    0 ≤ refCriticality f₀ f₁ F x₀ ψ α rψ ζ u :=
  VariationalAnalysis.compositeCriticality_nonneg _ _ _ _

section RefCriticalityCalculus

variable {n m Nref : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' α rψ : ℝ}

/-- Relative Gâteaux gradient of `refReducedCost` on `effectiveDomain ψ`. -/
theorem hasRelGateauxGradAt_refReducedCost (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ζ : Fin Nref → Ξ)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    VariationalAnalysis.HasRelGateauxGradAt (refReducedCost f₀ f₁ F x₀ ζ)
      (lInftyOpenBall m (2 * rψ))
      ((Nref : ℝ)⁻¹ • ∑ i : Fin Nref, reducedGradL2 f₀ f₁ F x₀ u (ζ i)) u := by
  have hu_cl := hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)
  exact VariationalAnalysis.hasRelGateauxGradAt_fin_avg fun i ↦
    VariationalAnalysis.hasRelGateauxGradAt_iff.mpr fun _ hh ↦
      tendsto_slope_reducedCost hX hR hψ.rψ_pos hu_cl hh (ζ i)

/-- Identification of `relGateauxGrad (refReducedCost ... ζ) (lInftyOpenBall m (2 * rψ)) u` with
the empirical average of `reducedGradL2` on `effectiveDomain ψ`. -/
theorem relGateauxGrad_refReducedCost_eq (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ζ : Fin Nref → Ξ)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    VariationalAnalysis.relGateauxGrad (refReducedCost f₀ f₁ F x₀ ζ)
      (lInftyOpenBall m (2 * rψ)) u =
        (Nref : ℝ)⁻¹ • ∑ i : Fin Nref, reducedGradL2 f₀ f₁ F x₀ u (ζ i) :=
  VariationalAnalysis.relGateauxGrad_eq_of_dense
    (dense_span_radial_lInftyOpenBall hψ.rψ_pos
      (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)))
    (hasRelGateauxGradAt_refReducedCost hψ hX hR ζ hu)

/-- Equivalence between `refCriticality` and `compositeCriticality` evaluated at the relative
Gâteaux gradient of `refReducedCost` on `effectiveDomain ψ`. -/
theorem refCriticality_eq_compositeCriticality_relGateauxGrad
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (α : ℝ) (ζ : Fin Nref → Ξ)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ) :
    refCriticality f₀ f₁ F x₀ ψ α rψ ζ u =
      VariationalAnalysis.compositeCriticality ψ α
        (VariationalAnalysis.relGateauxGrad (refReducedCost f₀ f₁ F x₀ ζ)
          (lInftyOpenBall m (2 * rψ)) u)
        u := by
  have hu_cl := hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu)
  have hdense := dense_span_radial_lInftyOpenBall hψ.rψ_pos hu_cl
  have hgrad_i : ∀ i : Fin Nref,
      VariationalAnalysis.relGateauxGrad (fun v ↦ reducedCost f₀ f₁ F x₀ v (ζ i))
        (lInftyOpenBall m (2 * rψ)) u = reducedGradL2 f₀ f₁ F x₀ u (ζ i) := fun i ↦
    VariationalAnalysis.relGateauxGrad_eq_of_dense hdense
      (VariationalAnalysis.hasRelGateauxGradAt_iff.mpr fun _ hh ↦
        tendsto_slope_reducedCost hX hR hψ.rψ_pos hu_cl hh (ζ i))
  rw [refCriticality_apply, relGateauxGrad_refReducedCost_eq hψ hX hR ζ hu]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ hgrad_i i

end RefCriticalityCalculus

/-- Birge's expected policy performance (`EPP`): the reference SAA objective evaluated at a nominal
policy `uNom`. -/
noncomputable def expectedPolicyPerf {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (uNom : ControlSpace m) : ℝ :=
  (refCompositeObj f₀ f₁ F x₀ ψ ζ uNom).toReal

theorem expectedPolicyPerf_def {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (uNom : ControlSpace m) :
    expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom = (refCompositeObj f₀ f₁ F x₀ ψ ζ uNom).toReal := by
  rfl

@[simp, grind =]
theorem expectedPolicyPerf_apply {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (uNom : ControlSpace m) :
    expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom = (refCompositeObj f₀ f₁ F x₀ ψ ζ uNom).toReal := by
  rfl

/-- Birge's reference performance (`RP`): optimal value of the reference SAA problem. -/
noncomputable def refPerf {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) : ℝ :=
  (⨅ u : ControlSpace m, refCompositeObj f₀ f₁ F x₀ ψ ζ u).toReal

theorem refPerf_def {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) :
    refPerf f₀ f₁ F x₀ ψ ζ = (⨅ u : ControlSpace m, refCompositeObj f₀ f₁ F x₀ ψ ζ u).toReal := by
  rfl

@[simp, grind =]
theorem refPerf_apply {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) :
    refPerf f₀ f₁ F x₀ ψ ζ = (⨅ u : ControlSpace m, refCompositeObj f₀ f₁ F x₀ ψ ζ u).toReal := by
  rfl

/-- Birge's value of the stochastic solution (`VSS := EPP - RP`). -/
noncomputable def valueStochasticSol {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (uNom : ControlSpace m) : ℝ :=
  expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom - refPerf f₀ f₁ F x₀ ψ ζ

theorem valueStochasticSol_def {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (uNom : ControlSpace m) :
    valueStochasticSol f₀ f₁ F x₀ ψ ζ uNom =
      expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom - refPerf f₀ f₁ F x₀ ψ ζ := by rfl

@[simp, grind =]
theorem valueStochasticSol_apply {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (uNom : ControlSpace m) :
    valueStochasticSol f₀ f₁ F x₀ ψ ζ uNom =
      expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom - refPerf f₀ f₁ F x₀ ψ ζ := by rfl

/-- Birge's relative value of the stochastic solution (`VSS / EPP`). -/
noncomputable def relValueStochasticSol {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (uNom : ControlSpace m) : ℝ :=
  valueStochasticSol f₀ f₁ F x₀ ψ ζ uNom / expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom

theorem relValueStochasticSol_def {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (uNom : ControlSpace m) :
    relValueStochasticSol f₀ f₁ F x₀ ψ ζ uNom =
      valueStochasticSol f₀ f₁ F x₀ ψ ζ uNom / expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom := by rfl

@[simp, grind =]
theorem relValueStochasticSol_apply {n m Nref : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (ψ : ControlSpace m → EReal)
    (ζ : Fin Nref → Ξ) (uNom : ControlSpace m) :
    relValueStochasticSol f₀ f₁ F x₀ ψ ζ uNom =
      valueStochasticSol f₀ f₁ F x₀ ψ ζ uNom / expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom := by rfl

section BirgeTheorems

variable {n m Nref : ℕ} {Ξ : Type*}
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {ζ : Fin Nref → Ξ}

/-- Finite real formula for `expectedPolicyPerf` on `effectiveDomain ψ` when `ψ uNom ≠ ⊥`. -/
theorem expectedPolicyPerf_eq_add_toReal {uNom : ControlSpace m}
    (hbot : ψ uNom ≠ ⊥) (htop : uNom ∈ VariationalAnalysis.effectiveDomain ψ) :
    expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom = refReducedCost f₀ f₁ F x₀ ζ uNom + (ψ uNom).toReal :=
  VariationalAnalysis.toReal_compositeObj hbot
    (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp htop)

/-- When `uRef` minimizes `refCompositeObj` on `effectiveDomain ψ`, `refPerf` equals
`(refCompositeObj ... uRef).toReal`. -/
theorem refPerf_eq_toReal_of_isMinOn {uRef : ControlSpace m}
    (hmin : IsMinOn (refCompositeObj f₀ f₁ F x₀ ψ ζ) (VariationalAnalysis.effectiveDomain ψ) uRef) :
    refPerf f₀ f₁ F x₀ ψ ζ = (refCompositeObj f₀ f₁ F x₀ ψ ζ uRef).toReal := by
  have huniv : IsMinOn (refCompositeObj f₀ f₁ F x₀ ψ ζ) Set.univ uRef :=
    VariationalAnalysis.isMinOn_compositeObj_effectiveDomain_iff_univ.mp hmin
  have hiInf : (⨅ u : ControlSpace m, refCompositeObj f₀ f₁ F x₀ ψ ζ u) =
      refCompositeObj f₀ f₁ F x₀ ψ ζ uRef :=
    le_antisymm (iInf_le _ uRef) (le_iInf fun u ↦ huniv (mem_univ u))
  rw [refPerf_apply, hiInf]

/-- Ordering `RP ≤ EPP` whenever `refCompositeObj` admits a minimizer `uRef` on
`effectiveDomain ψ` (with `ψ uRef ≠ ⊥`) and `uNom ∈ effectiveDomain ψ`. -/
theorem refPerf_le_expectedPolicyPerf_of_isMinOn {uRef uNom : ControlSpace m}
    (hRef_bot : ψ uRef ≠ ⊥)
    (hmin : IsMinOn (refCompositeObj f₀ f₁ F x₀ ψ ζ) (VariationalAnalysis.effectiveDomain ψ) uRef)
    (hNom_dom : uNom ∈ VariationalAnalysis.effectiveDomain ψ) :
    refPerf f₀ f₁ F x₀ ψ ζ ≤ expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom := by
  rw [refPerf_eq_toReal_of_isMinOn hmin, expectedPolicyPerf_apply]
  have hne_bot : refCompositeObj f₀ f₁ F x₀ ψ ζ uRef ≠ ⊥ :=
    VariationalAnalysis.compositeObj_ne_bot_iff.mpr hRef_bot
  have hne_top : refCompositeObj f₀ f₁ F x₀ ψ ζ uNom ≠ ⊤ :=
    VariationalAnalysis.compositeObj_ne_top_iff.mpr
      (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hNom_dom)
  exact EReal.toReal_le_toReal (hmin hNom_dom) hne_bot hne_top

/-- **Nonnegativity of Birge's Value of the Stochastic Solution (`0 ≤ VSS`)** when the reference
problem admits a minimizer `uRef` on `effectiveDomain ψ` (`ψ uRef ≠ ⊥`) and
`uNom ∈ effectiveDomain ψ`. -/
theorem valueStochasticSol_nonneg_of_isMinOn {uRef uNom : ControlSpace m}
    (hRef_bot : ψ uRef ≠ ⊥)
    (hmin : IsMinOn (refCompositeObj f₀ f₁ F x₀ ψ ζ) (VariationalAnalysis.effectiveDomain ψ) uRef)
    (hNom_dom : uNom ∈ VariationalAnalysis.effectiveDomain ψ) :
    0 ≤ valueStochasticSol f₀ f₁ F x₀ ψ ζ uNom := by
  rw [valueStochasticSol_apply, sub_nonneg]
  exact refPerf_le_expectedPolicyPerf_of_isMinOn hRef_bot hmin hNom_dom

/-- **Nonnegativity of Birge's `VSS`** from any finite lower bound on `refCompositeObj` (guarding
against `⊥` in the infimum `RP`) whenever `uNom ∈ effectiveDomain ψ`. -/
theorem valueStochasticSol_refPerf_nonneg {c : ℝ}
    (hbdd : ∀ u : ControlSpace m, (c : EReal) ≤ refCompositeObj f₀ f₁ F x₀ ψ ζ u)
    {uNom : ControlSpace m} (hNom_dom : uNom ∈ VariationalAnalysis.effectiveDomain ψ) :
    0 ≤ valueStochasticSol f₀ f₁ F x₀ ψ ζ uNom := by
  rw [valueStochasticSol_apply, sub_nonneg, refPerf_apply, expectedPolicyPerf_apply]
  have hle_iInf : (c : EReal) ≤ ⨅ u : ControlSpace m, refCompositeObj f₀ f₁ F x₀ ψ ζ u :=
    le_iInf hbdd
  have hiInf_ne_bot : (⨅ u : ControlSpace m, refCompositeObj f₀ f₁ F x₀ ψ ζ u) ≠ ⊥ :=
    fun heq ↦ by rw [heq] at hle_iInf; exact not_le_of_gt (EReal.bot_lt_coe c) hle_iInf
  have hNom_ne_top : refCompositeObj f₀ f₁ F x₀ ψ ζ uNom ≠ ⊤ :=
    VariationalAnalysis.compositeObj_ne_top_iff.mpr
      (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hNom_dom)
  exact EReal.toReal_le_toReal (iInf_le _ uNom) hiInf_ne_bot hNom_ne_top

/-- Nonnegativity of Birge's relative `VSS` (`0 ≤ VSS / EPP`) when `0 < EPP`. -/
theorem relValueStochasticSol_nonneg_of_isMinOn {uRef uNom : ControlSpace m}
    (hRef_bot : ψ uRef ≠ ⊥)
    (hmin : IsMinOn (refCompositeObj f₀ f₁ F x₀ ψ ζ) (VariationalAnalysis.effectiveDomain ψ) uRef)
    (hNom_dom : uNom ∈ VariationalAnalysis.effectiveDomain ψ)
    (hepp : 0 < expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom) :
    0 ≤ relValueStochasticSol f₀ f₁ F x₀ ψ ζ uNom :=
  div_nonneg (valueStochasticSol_nonneg_of_isMinOn hRef_bot hmin hNom_dom) hepp.le

/-- Upper bound `VSS / EPP ≤ 1` when `0 ≤ RP` and `0 < EPP`. -/
theorem relValueStochasticSol_le_one_of_nonneg {uNom : ControlSpace m}
    (hrp : 0 ≤ refPerf f₀ f₁ F x₀ ψ ζ)
    (hepp : 0 < expectedPolicyPerf f₀ f₁ F x₀ ψ ζ uNom) :
    relValueStochasticSol f₀ f₁ F x₀ ψ ζ uNom ≤ 1 := by
  rw [relValueStochasticSol_apply, valueStochasticSol_apply, div_le_one hepp]
  linarith

end BirgeTheorems
end NominalReferenceAndBirge

end Papers.arxiv_2407_18182
