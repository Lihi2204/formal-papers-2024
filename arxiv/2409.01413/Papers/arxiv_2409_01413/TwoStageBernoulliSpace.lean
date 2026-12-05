module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.LyapunovDrift
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Canonical Two-Stage Bernoulli Probability Space on `ℕ → Bool`

This module constructs a canonical infinite-product Bernoulli probability space on `ℕ → Bool`
equipped with a two-stage filtration (`TwoStageFiltration`) in Lean with standard axioms.
Even coordinates `2 * k` represent stage-1 (gradient estimate) Bernoulli trials with parameter
`pA : unitInterval`, and odd coordinates `2 * k + 1` represent stage-2 (function value estimate)
Bernoulli trials with parameter `pB : unitInterval`.

## Main declarations

- **Product Bernoulli measure**: `twoStageCoinMeasures`, `twoStageCoinMeasure`,
  `measure_coin_true_eq`, `measureReal_coin_true_eq`.
- **Prefix $\sigma$-algebras and two-stage filtration**: `prefixSigma`, `prefixSigma_eq_iSup`,
  `twoStageFiltration`.
- **Coordinate-restriction measurability**: `measurable_of_dependsOnFinset`,
  `measurable_of_dependsOnLt`, `stronglyMeasurable_of_dependsOnFinset`,
  `stronglyMeasurable_of_dependsOnLt`, `measurableSet_of_dependsOnFinset`,
  `measurableSet_of_dependsOnLt`.
- **Independence and conditional expectations**: `iIndepFun_eval_twoStageCoinMeasure`,
  `indep_prefixSigma_of_disjoint`, `indep_prefixSigma_singleton`, `condExp_coin_eq`,
  `condExp_coin_even_eq`, `condExp_coin_odd_eq`, `condExp_indicator_ge_of_coin_even_subset`,
  `condExp_indicator_ge_of_coin_odd_subset`, `measureReal_inter_eq_mul_of_disjoint`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2409_01413

/-! ### 1. Product Bernoulli measure on `ℕ → Bool` -/

section TwoStageCoinMeasure

/-- Coordinate-wise Bernoulli measures on `Bool`: even indices `2 * k` have success probability
`pA` and odd indices `2 * k + 1` have success probability `pB`. -/
noncomputable def twoStageCoinMeasures (pA pB : unitInterval) : ℕ → Measure Bool :=
  fun k ↦ if k % 2 = 0 then bernoulliMeasure true false pA else bernoulliMeasure true false pB

/-- Definitional unfolding of `twoStageCoinMeasures`. -/
theorem twoStageCoinMeasures_def (pA pB : unitInterval) :
    twoStageCoinMeasures pA pB =
      fun k ↦ if k % 2 = 0 then bernoulliMeasure true false pA
        else bernoulliMeasure true false pB := by rfl

/-- Evaluation of `twoStageCoinMeasures` at coordinate `k`. -/
theorem twoStageCoinMeasures_apply (pA pB : unitInterval) (k : ℕ) :
    twoStageCoinMeasures pA pB k =
      if k % 2 = 0 then bernoulliMeasure true false pA
      else bernoulliMeasure true false pB := by rfl

/-- At even coordinate `2 * k`, `twoStageCoinMeasures` is Bernoulli with parameter `pA`. -/
theorem twoStageCoinMeasures_two_mul (pA pB : unitInterval) (k : ℕ) :
    twoStageCoinMeasures pA pB (2 * k) = bernoulliMeasure true false pA := by
  simp [twoStageCoinMeasures_apply]

/-- At odd coordinate `2 * k + 1`, `twoStageCoinMeasures` is Bernoulli with parameter `pB`. -/
theorem twoStageCoinMeasures_two_mul_add_one (pA pB : unitInterval) (k : ℕ) :
    twoStageCoinMeasures pA pB (2 * k + 1) = bernoulliMeasure true false pB := by
  simp [twoStageCoinMeasures_apply]

scoped instance instIsProbabilityMeasureTwoStageCoinMeasures (pA pB : unitInterval) (k : ℕ) :
    IsProbabilityMeasure (twoStageCoinMeasures pA pB k) := by
  rw [twoStageCoinMeasures_apply]
  split_ifs <;> infer_instance

/-- Canonical infinite-product probability measure on `ℕ → Bool` with alternating Bernoulli
parameters `pA` (even coordinates) and `pB` (odd coordinates). -/
noncomputable def twoStageCoinMeasure (pA pB : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi (twoStageCoinMeasures pA pB)

/-- Definitional unfolding of `twoStageCoinMeasure`. -/
theorem twoStageCoinMeasure_def (pA pB : unitInterval) :
    twoStageCoinMeasure pA pB = Measure.infinitePi (twoStageCoinMeasures pA pB) := by rfl

scoped instance instIsProbabilityMeasureTwoStageCoinMeasure (pA pB : unitInterval) :
    IsProbabilityMeasure (twoStageCoinMeasure pA pB) := by
  rw [twoStageCoinMeasure_def]
  infer_instance

/-- Probability of `{ω | ω j = true}` under `twoStageCoinMeasure pA pB`. -/
theorem measure_coin_true_eq (pA pB : unitInterval) (j : ℕ) :
    twoStageCoinMeasure pA pB {ω : ℕ → Bool | ω j = true} =
      if j % 2 = 0 then (unitInterval.toNNReal pA : ℝ≥0∞)
      else (unitInterval.toNNReal pB : ℝ≥0∞) := by
  have hpre : {ω : ℕ → Bool | ω j = true} = (fun ω : ℕ → Bool ↦ ω j) ⁻¹' ({true} : Set Bool) :=
    rfl
  rw [hpre, twoStageCoinMeasure_def, ← Measure.map_apply (measurable_pi_apply j)
    (measurableSet_singleton true), Measure.infinitePi_map_eval]
  rw [twoStageCoinMeasures_apply]
  split_ifs
  · exact bernoulliMeasure_apply_of_mem_of_notMem pA (measurableSet_singleton true)
      (Set.mem_singleton true) (by decide)
  · exact bernoulliMeasure_apply_of_mem_of_notMem pB (measurableSet_singleton true)
      (Set.mem_singleton true) (by decide)

/-- Probability of `{ω | ω (2 * k) = true}` under `twoStageCoinMeasure pA pB`. -/
theorem measure_coin_true_two_mul (pA pB : unitInterval) (k : ℕ) :
    twoStageCoinMeasure pA pB {ω : ℕ → Bool | ω (2 * k) = true} =
      (unitInterval.toNNReal pA : ℝ≥0∞) := by
  simp [measure_coin_true_eq]

/-- Probability of `{ω | ω (2 * k + 1) = true}` under `twoStageCoinMeasure pA pB`. -/
theorem measure_coin_true_two_mul_add_one (pA pB : unitInterval) (k : ℕ) :
    twoStageCoinMeasure pA pB {ω : ℕ → Bool | ω (2 * k + 1) = true} =
      (unitInterval.toNNReal pB : ℝ≥0∞) := by
  simp [measure_coin_true_eq]

/-- Real-valued probability of `{ω | ω j = true}` under `twoStageCoinMeasure pA pB`. -/
theorem measureReal_coin_true_eq (pA pB : unitInterval) (j : ℕ) :
    (twoStageCoinMeasure pA pB).real {ω : ℕ → Bool | ω j = true} =
      if j % 2 = 0 then (pA : ℝ) else (pB : ℝ) := by
  have hpre : {ω : ℕ → Bool | ω j = true} = (fun ω : ℕ → Bool ↦ ω j) ⁻¹' ({true} : Set Bool) :=
    rfl
  rw [hpre, twoStageCoinMeasure_def, measureReal_def, ← Measure.map_apply (measurable_pi_apply j)
    (measurableSet_singleton true), Measure.infinitePi_map_eval, ← measureReal_def]
  rw [twoStageCoinMeasures_apply]
  split_ifs
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem pA (measurableSet_singleton true)
      (Set.mem_singleton true) (by decide)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem pB (measurableSet_singleton true)
      (Set.mem_singleton true) (by decide)

/-- Real-valued probability of `{ω | ω (2 * k) = true}` under `twoStageCoinMeasure pA pB`. -/
theorem measureReal_coin_true_two_mul (pA pB : unitInterval) (k : ℕ) :
    (twoStageCoinMeasure pA pB).real {ω : ℕ → Bool | ω (2 * k) = true} = (pA : ℝ) := by
  simp [measureReal_coin_true_eq]

/-- Real-valued probability of `{ω | ω (2 * k + 1) = true}` under `twoStageCoinMeasure pA pB`. -/
theorem measureReal_coin_true_two_mul_add_one (pA pB : unitInterval) (k : ℕ) :
    (twoStageCoinMeasure pA pB).real {ω : ℕ → Bool | ω (2 * k + 1) = true} = (pB : ℝ) := by
  simp [measureReal_coin_true_eq]

end TwoStageCoinMeasure

/-! ### 2. Prefix $\sigma$-algebras and `twoStageFiltration` -/

section PrefixFiltration

/-- The sub-$\sigma$-algebra on `ℕ → Bool` generated by coordinates in `s : Finset ℕ`. -/
@[instance_reducible]
def prefixSigma (s : Finset ℕ) : MeasurableSpace (ℕ → Bool) :=
  Filtration.piFinset (X := fun _ : ℕ ↦ Bool) s

/-- Definitional unfolding of `prefixSigma`. -/
theorem prefixSigma_def (s : Finset ℕ) :
    prefixSigma s = Filtration.piFinset (X := fun _ : ℕ ↦ Bool) s := by rfl

/-- Monotonicity of `prefixSigma` with respect to finset inclusion. -/
theorem prefixSigma_mono {s t : Finset ℕ} (hst : s ⊆ t) : prefixSigma s ≤ prefixSigma t :=
  (Filtration.piFinset (X := fun _ : ℕ ↦ Bool)).mono hst

/-- Every `prefixSigma s` is a sub-$\sigma$-algebra of the product $\sigma$-algebra on
`ℕ → Bool`. -/
theorem prefixSigma_le (s : Finset ℕ) :
    prefixSigma s ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  (Filtration.piFinset (X := fun _ : ℕ ↦ Bool)).le s

/-- Characterization of `prefixSigma s` as the supremum of coordinate comap $\sigma$-algebras
over `i ∈ s`. -/
theorem prefixSigma_eq_iSup (s : Finset ℕ) :
    prefixSigma s =
      ⨆ i ∈ (s : Set ℕ),
        (inferInstance : MeasurableSpace Bool).comap (fun ω : ℕ → Bool ↦ ω i) := by
  let m : MeasurableSpace (ℕ → Bool) :=
    ⨆ i ∈ (s : Set ℕ), (inferInstance : MeasurableSpace Bool).comap (fun ω : ℕ → Bool ↦ ω i)
  refine le_antisymm ?_ ?_
  · change MeasurableSpace.comap s.restrict MeasurableSpace.pi ≤ m
    refine Measurable.comap_le ?_
    rw [@measurable_pi_iff _ _ _ m]
    intro i
    refine (comap_measurable (fun ω : ℕ → Bool ↦ ω i.1)).mono ?_ le_rfl
    exact le_iSup_of_le i.1 (le_iSup_of_le i.2 le_rfl)
  · refine iSup₂_le fun i hi ↦ ?_
    change (inferInstance : MeasurableSpace Bool).comap (fun ω : ℕ → Bool ↦ ω i) ≤
      MeasurableSpace.comap s.restrict MeasurableSpace.pi
    refine Measurable.comap_le ?_
    have hcomp : (fun ω : ℕ → Bool ↦ ω i) =
        (fun g : ↥s → Bool ↦ g ⟨i, hi⟩) ∘ s.restrict := rfl
    rw [hcomp]
    have hpi : Measurable (fun g : ↥s → Bool ↦ g ⟨i, hi⟩) := measurable_pi_apply (⟨i, hi⟩ : s)
    exact hpi.comp (comap_measurable (s.restrict : (ℕ → Bool) → (↥s → Bool)))

/-- The canonical two-stage filtration on `ℕ → Bool`: `start k` observes coordinates `< 2 * k`,
and `mid k` observes coordinates `< 2 * k + 1`. -/
def twoStageFiltration : TwoStageFiltration (inferInstance : MeasurableSpace (ℕ → Bool)) where
  start :=
    { seq := fun k ↦ prefixSigma (Finset.range (2 * k))
      mono' := fun _ _ hkl ↦ prefixSigma_mono (Finset.range_mono (by omega))
      le' := fun k ↦ prefixSigma_le (Finset.range (2 * k)) }
  mid := fun k ↦ prefixSigma (Finset.range (2 * k + 1))
  start_le_mid := fun k ↦ prefixSigma_mono (Finset.range_mono (by omega))
  mid_le_succ := fun k ↦ prefixSigma_mono (Finset.range_mono (by omega))

/-- Evaluation of `twoStageFiltration.start` at step `k`. -/
theorem twoStageFiltration_start_apply (k : ℕ) :
    twoStageFiltration.start k = prefixSigma (Finset.range (2 * k)) := by rfl

/-- Evaluation of `twoStageFiltration.mid` at step `k`. -/
theorem twoStageFiltration_mid_apply (k : ℕ) :
    twoStageFiltration.mid k = prefixSigma (Finset.range (2 * k + 1)) := by rfl

end PrefixFiltration

/-! ### 3. Coordinate-restriction measurability -/

section CoordinateMeasurability

/-- Any map `h : (ℕ → Bool) → β` depending only on coordinates in `s : Finset ℕ` is
`prefixSigma s`-measurable. -/
theorem measurable_of_dependsOnFinset {s : Finset ℕ} {β : Type*} [MeasurableSpace β]
    {h : (ℕ → Bool) → β} (hh : ∀ ω₁ ω₂, (∀ j ∈ s, ω₁ j = ω₂ j) → h ω₁ = h ω₂) :
    Measurable[prefixSigma s] h := by
  classical
  let g : (↥s → Bool) → β := fun f ↦ h (fun j ↦ if hj : j ∈ s then f ⟨j, hj⟩ else false)
  have hcomp : h = g ∘ s.restrict := by
    ext ω
    refine hh ω (fun j ↦ if hj : j ∈ s then s.restrict ω ⟨j, hj⟩ else false) fun j hj ↦ ?_
    simp [hj]
  have hg : Measurable g := fun U _ ↦ (Set.toFinite (g ⁻¹' U)).measurableSet
  rw [hcomp]
  change Measurable[MeasurableSpace.comap (s.restrict : (ℕ → Bool) → (↥s → Bool))
    MeasurableSpace.pi] (g ∘ s.restrict)
  exact hg.comp (comap_measurable (s.restrict : (ℕ → Bool) → (↥s → Bool)))

/-- Any map `h : (ℕ → Bool) → β` depending only on coordinates `< m` is
`prefixSigma (Finset.range m)`-measurable. -/
theorem measurable_of_dependsOnLt {m : ℕ} {β : Type*} [MeasurableSpace β]
    {h : (ℕ → Bool) → β} (hh : ∀ ω₁ ω₂, (∀ j < m, ω₁ j = ω₂ j) → h ω₁ = h ω₂) :
    Measurable[prefixSigma (Finset.range m)] h :=
  measurable_of_dependsOnFinset fun ω₁ ω₂ h12 ↦ hh ω₁ ω₂ fun j hj ↦ h12 j (Finset.mem_range.mpr hj)

/-- Any map `h : (ℕ → Bool) → β` depending only on coordinates in `s : Finset ℕ` is
`prefixSigma s`-strongly measurable when `β` is second-countable, pseudometrizable, and
has `OpensMeasurableSpace`. -/
theorem stronglyMeasurable_of_dependsOnFinset {s : Finset ℕ} {β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {h : (ℕ → Bool) → β}
    (hh : ∀ ω₁ ω₂, (∀ j ∈ s, ω₁ j = ω₂ j) → h ω₁ = h ω₂) :
    StronglyMeasurable[prefixSigma s] h :=
  (measurable_of_dependsOnFinset hh).stronglyMeasurable

/-- Any map `h : (ℕ → Bool) → β` depending only on coordinates `< m` is
`prefixSigma (Finset.range m)`-strongly measurable when `β` is second-countable,
pseudometrizable, and has `OpensMeasurableSpace`. -/
theorem stronglyMeasurable_of_dependsOnLt {m : ℕ} {β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {h : (ℕ → Bool) → β}
    (hh : ∀ ω₁ ω₂, (∀ j < m, ω₁ j = ω₂ j) → h ω₁ = h ω₂) :
    StronglyMeasurable[prefixSigma (Finset.range m)] h :=
  (measurable_of_dependsOnLt hh).stronglyMeasurable

/-- Any event `S : Set (ℕ → Bool)` whose membership depends only on coordinates in `s : Finset ℕ`
is `prefixSigma s`-measurable. -/
theorem measurableSet_of_dependsOnFinset {s : Finset ℕ} {S : Set (ℕ → Bool)}
    (hS : ∀ ω₁ ω₂, (∀ j ∈ s, ω₁ j = ω₂ j) → (ω₁ ∈ S ↔ ω₂ ∈ S)) :
    MeasurableSet[prefixSigma s] S := by
  classical
  let h : (ℕ → Bool) → Bool := fun ω ↦ if ω ∈ S then true else false
  have hh : Measurable[prefixSigma s] h := measurable_of_dependsOnFinset fun ω₁ ω₂ h12 ↦ by
    simp only [h]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hS ω₁ ω₂ h12).mp h1) h2
    · exact absurd ((hS ω₁ ω₂ h12).mpr h2) h1
    · rfl
  have hpre : S = h ⁻¹' ({true} : Set Bool) := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [h, hω]
  rw [hpre]
  exact hh (measurableSet_singleton true)

/-- Any event `S : Set (ℕ → Bool)` whose membership depends only on coordinates `< m` is
`prefixSigma (Finset.range m)`-measurable. -/
theorem measurableSet_of_dependsOnLt {m : ℕ} {S : Set (ℕ → Bool)}
    (hS : ∀ ω₁ ω₂, (∀ j < m, ω₁ j = ω₂ j) → (ω₁ ∈ S ↔ ω₂ ∈ S)) :
    MeasurableSet[prefixSigma (Finset.range m)] S :=
  measurableSet_of_dependsOnFinset fun ω₁ ω₂ h12 ↦
    hS ω₁ ω₂ fun j hj ↦ h12 j (Finset.mem_range.mpr hj)

end CoordinateMeasurability

/-! ### 4. Independence and conditional expectation lemmas -/

section IndependenceAndCondExp

/-- The coordinate evaluations `fun i ω ↦ ω i` are mutually independent under
`twoStageCoinMeasure pA pB`. -/
theorem iIndepFun_eval_twoStageCoinMeasure (pA pB : unitInterval) :
    iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) (twoStageCoinMeasure pA pB) := by
  rw [twoStageCoinMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)

/-- Prefix $\sigma$-algebras on disjoint finsets are independent under `twoStageCoinMeasure`. -/
theorem indep_prefixSigma_of_disjoint (pA pB : unitInterval) {s t : Finset ℕ}
    (hst : Disjoint s t) :
    Indep (prefixSigma s) (prefixSigma t) (twoStageCoinMeasure pA pB) := by
  rw [prefixSigma_eq_iSup, prefixSigma_eq_iSup]
  exact ProbabilityTheory.indep_iSup_of_disjoint
    (fun i ↦ (measurable_pi_apply i).comap_le)
    (iIndepFun_eval_twoStageCoinMeasure pA pB).iIndep
    (Finset.disjoint_coe.mpr hst)

/-- For `j ∉ s`, `prefixSigma s` is independent of the coordinate $\sigma$-algebra at `j`. -/
theorem indep_prefixSigma_singleton (pA pB : unitInterval) {s : Finset ℕ} {j : ℕ} (hj : j ∉ s) :
    Indep (prefixSigma s) ((inferInstance : MeasurableSpace Bool).comap (fun ω : ℕ → Bool ↦ ω j))
      (twoStageCoinMeasure pA pB) := by
  have hind := indep_prefixSigma_of_disjoint pA pB (Finset.disjoint_singleton_right.mpr hj)
  refine indep_of_indep_of_le_right hind ?_
  rw [prefixSigma_eq_iSup]
  exact le_iSup_of_le j (le_iSup_of_le (Finset.mem_singleton_self j) le_rfl)

/-- Conditional expectation of the coin-`j` indicator given `prefixSigma s` for `j ∉ s`. -/
theorem condExp_coin_eq (pA pB : unitInterval) {s : Finset ℕ} {j : ℕ} (hj : j ∉ s) :
    (twoStageCoinMeasure pA pB)[{ω : ℕ → Bool | ω j = true}.indicator (fun _ ↦ (1 : ℝ)) |
        prefixSigma s] =ᵐ[twoStageCoinMeasure pA pB]
      fun _ ↦ (twoStageCoinMeasure pA pB).real {ω : ℕ → Bool | ω j = true} := by
  set μ := twoStageCoinMeasure pA pB
  set E : Set (ℕ → Bool) := {ω : ℕ → Bool | ω j = true}
  have hm : prefixSigma s ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := prefixSigma_le s
  have hEm : MeasurableSet E := (measurableSet_singleton true).preimage (measurable_pi_apply j)
  have hf_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hEm
  let φ : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  have hInd_eq : E.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ φ (ω j) := by
    ext ω
    by_cases hω : ω j = true <;> simp [E, φ, hω]
  have hφ_meas : AEStronglyMeasurable φ (μ.map (fun ω : ℕ → Bool ↦ ω j)) :=
    (Measurable.of_discrete (f := φ)).stronglyMeasurable.aestronglyMeasurable
  have hint_E : ∫ ω, φ (ω j) ∂μ = μ.real E := by
    rw [← hInd_eq]
    exact integral_indicator_one hEm
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun A _ _ ↦ (integrable_const (μ.real E)).integrableOn)
    (fun A hA _ ↦ ?_) aestronglyMeasurable_const).symm
  rw [setIntegral_const, smul_eq_mul, hInd_eq]
  rw [ProbabilityTheory.Indep.setIntegral_eq_mul hm (indep_prefixSigma_singleton pA pB hj)
    (measurable_pi_apply j).aemeasurable hA hφ_meas, hint_E]

/-- Conditional expectation of the stage-1 coin indicator at `2 * k` given
`twoStageFiltration.start k`. -/
theorem condExp_coin_even_eq (pA pB : unitInterval) (k : ℕ) :
    (twoStageCoinMeasure pA pB)[{ω : ℕ → Bool | ω (2 * k) = true}.indicator (fun _ ↦ (1 : ℝ)) |
        twoStageFiltration.start k] =ᵐ[twoStageCoinMeasure pA pB]
      fun _ ↦ (pA : ℝ) := by
  have hj : 2 * k ∉ Finset.range (2 * k) := by simp
  rw [twoStageFiltration_start_apply]
  filter_upwards [condExp_coin_eq pA pB hj] with ω hω
  rw [hω, measureReal_coin_true_two_mul]

/-- Conditional expectation of the stage-2 coin indicator at `2 * k + 1` given
`twoStageFiltration.mid k`. -/
theorem condExp_coin_odd_eq (pA pB : unitInterval) (k : ℕ) :
    (twoStageCoinMeasure pA pB)[{ω : ℕ → Bool | ω (2 * k + 1) = true}.indicator (fun _ ↦ (1 : ℝ)) |
        twoStageFiltration.mid k] =ᵐ[twoStageCoinMeasure pA pB]
      fun _ ↦ (pB : ℝ) := by
  have hj : 2 * k + 1 ∉ Finset.range (2 * k + 1) := by simp
  rw [twoStageFiltration_mid_apply]
  filter_upwards [condExp_coin_eq pA pB hj] with ω hω
  rw [hω, measureReal_coin_true_two_mul_add_one]

/-- Conditional probability lower bound `pA` for any `twoStageFiltration.mid k`-measurable event `A`
containing `{ω | ω (2 * k) = true}`. -/
theorem condExp_indicator_ge_of_coin_even_subset (pA pB : unitInterval) (k : ℕ)
    {A : Set (ℕ → Bool)} (hAm : MeasurableSet[twoStageFiltration.mid k] A)
    (hsub : {ω : ℕ → Bool | ω (2 * k) = true} ⊆ A) :
    (fun _ ↦ (pA : ℝ)) ≤ᵐ[twoStageCoinMeasure pA pB]
      (twoStageCoinMeasure pA pB)[A.indicator (fun _ ↦ (1 : ℝ)) |
        twoStageFiltration.start k] := by
  set μ := twoStageCoinMeasure pA pB
  have hAm' : MeasurableSet A := twoStageFiltration.mid_le k _ hAm
  have hEm : MeasurableSet {ω : ℕ → Bool | ω (2 * k) = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (2 * k))
  have hle : {ω : ℕ → Bool | ω (2 * k) = true}.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ]
      A.indicator (fun _ ↦ (1 : ℝ)) :=
    Eventually.of_forall fun ω ↦ Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) ω
  have hmono := condExp_mono (m := twoStageFiltration.start k)
    ((integrable_const (1 : ℝ)).indicator hEm) ((integrable_const (1 : ℝ)).indicator hAm') hle
  filter_upwards [condExp_coin_even_eq pA pB k, hmono] with ω h1 h2
  exact h1.symm.le.trans h2

/-- Conditional probability lower bound `pB` for any `twoStageFiltration.start (k + 1)`-measurable
event `B` containing `{ω | ω (2 * k + 1) = true}`. -/
theorem condExp_indicator_ge_of_coin_odd_subset (pA pB : unitInterval) (k : ℕ)
    {B : Set (ℕ → Bool)} (hBm : MeasurableSet[twoStageFiltration.start (k + 1)] B)
    (hsub : {ω : ℕ → Bool | ω (2 * k + 1) = true} ⊆ B) :
    (fun _ ↦ (pB : ℝ)) ≤ᵐ[twoStageCoinMeasure pA pB]
      (twoStageCoinMeasure pA pB)[B.indicator (fun _ ↦ (1 : ℝ)) |
        twoStageFiltration.mid k] := by
  set μ := twoStageCoinMeasure pA pB
  have hBm' : MeasurableSet B := twoStageFiltration.start.le (k + 1) _ hBm
  have hEm : MeasurableSet {ω : ℕ → Bool | ω (2 * k + 1) = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (2 * k + 1))
  have hle : {ω : ℕ → Bool | ω (2 * k + 1) = true}.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ]
      B.indicator (fun _ ↦ (1 : ℝ)) :=
    Eventually.of_forall fun ω ↦ Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) ω
  have hmono := condExp_mono (m := twoStageFiltration.mid k)
    ((integrable_const (1 : ℝ)).indicator hEm) ((integrable_const (1 : ℝ)).indicator hBm') hle
  filter_upwards [condExp_coin_odd_eq pA pB k, hmono] with ω h1 h2
  exact h1.symm.le.trans h2

/-- Real-valued probability of an intersection of two events measurable on disjoint coordinate
finsets factors as the product of their probabilities. -/
theorem measureReal_inter_eq_mul_of_disjoint (pA pB : unitInterval) {s t : Finset ℕ}
    (hst : Disjoint s t) {A B : Set (ℕ → Bool)} (hA : MeasurableSet[prefixSigma s] A)
    (hB : MeasurableSet[prefixSigma t] B) :
    (twoStageCoinMeasure pA pB).real (A ∩ B) =
      (twoStageCoinMeasure pA pB).real A * (twoStageCoinMeasure pA pB).real B := by
  have hind := indep_prefixSigma_of_disjoint pA pB hst
  have hmeas : twoStageCoinMeasure pA pB (A ∩ B) =
      twoStageCoinMeasure pA pB A * twoStageCoinMeasure pA pB B :=
    (Indep_iff _ _ _).1 hind _ _ hA hB
  simp only [measureReal_def, hmeas, ENNReal.toReal_mul]

end IndependenceAndCondExp

end Papers.arxiv_2409_01413
