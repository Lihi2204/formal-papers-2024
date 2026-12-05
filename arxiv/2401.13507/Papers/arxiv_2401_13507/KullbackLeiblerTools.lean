module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sebastiani, Marius Alexander
   Schmidt, "On the GREM approximation of TAP free energies", arXiv:2401.13507 (v1),
   https://arxiv.org/abs/2401.13507v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2401_13507.Defs

import PaperLib.InformationTheory.KullbackLeibler.FreeEnergyVariational
import PaperLib.Probability.LargeDeviations.SanovPolish
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Kullback–Leibler Infrastructure for GREM and Parisi Principles

Topological, variational, disintegration, and chain-rule tools for Sections 3 and 4 of
Sebastiani and Schmidt, *On the GREM approximation of TAP free energies* (`arXiv:2401.13507v1`).

## Main declarations

* `isClosed_klDiv_le_right`, `isCompact_klDiv_le`, `isCompact_entropicSet`,
  `entropicSet_nonempty`: closedness and compactness of `entropicSet γ Θ μ` (`K`).
* `mixProbMeasure`, `prefixMarginal_mixProbMeasure`, `klDiv_mixProbMeasure_le`,
  `mixProbMeasure_mem_entropicSet`, `klDiv_prefixMarginal_mixProbMeasure_lt`,
  `tendsto_mixProbMeasure_right`, `tendsto_klDiv_mixProbMeasure`: convex interpolation toward
  `prodMeasure μ` preserving `K` and giving strict interior entropic bounds.
* `prefixSplitEquiv`, `klDiv_prefixMarginal_succ_eq_add_lintegral`,
  `fiberwise_donsker_varadhan`: prefix chain rule for `klDiv` and fiberwise Donsker–Varadhan
  inequality used in the `D_k ≥ D_{k-1}` induction.

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Section 3 (`main.tex:410,427-430`): `isCompact_entropicSet`, `mixProbMeasure`,
    `klDiv_prefixMarginal_mixProbMeasure_lt`, `tendsto_klDiv_mixProbMeasure`.
  - Section 4 (`main.tex:637-658`): `prefixSplitEquiv`,
    `klDiv_prefixMarginal_succ_eq_add_lintegral`, `fiberwise_donsker_varadhan`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

/-! ### 1. Closedness, Compactness, and Convexity of `entropicSet` -/

section EntropicSetTopology

/-- Lower-level sets `{ν | klDiv ν μ₀ ≤ c}` in `ProbabilityMeasure X` are closed. -/
theorem isClosed_klDiv_le_right {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ₀ : ProbabilityMeasure X) (c : ℝ≥0∞) :
    IsClosed {ν : ProbabilityMeasure X | klDiv (ν : Measure X) (μ₀ : Measure X) ≤ c} := by
  have hlsc : LowerSemicontinuous
      (fun ν : ProbabilityMeasure X ↦ klDiv (ν : Measure X) (μ₀ : Measure X)) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_id.prodMk continuous_const)
  exact hlsc.isClosed_preimage c

/-- Sublevel sets `{ν | klDiv ν μ₀ ≤ c}` in `ProbabilityMeasure (Fin n → ℝ)` are compact for
`c ≠ ⊤`. -/
theorem isCompact_klDiv_le {n : ℕ} (μ₀ : ProbabilityMeasure (Fin n → ℝ))
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsCompact {ν : ProbabilityMeasure (Fin n → ℝ) |
      klDiv (ν : Measure (Fin n → ℝ)) (μ₀ : Measure (Fin n → ℝ)) ≤ c} := by
  simpa only [TauCeti.Probability.sanovRate_def] using
    (TauCeti.Probability.isGoodRateFunction_sanovRate_polish μ₀).isCompact_sublevel c hc

/-- `entropicSet γ Θ μ` (`K`) is nonempty (contains `prodMeasure μ`). -/
theorem entropicSet_nonempty {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) : (entropicSet γ Θ μ).Nonempty :=
  ⟨prodMeasure μ, prodMeasure_mem_entropicSet γ Θ μ⟩

/-- `entropicSet γ Θ μ` (`K`) is closed in `ProbabilityMeasure (Fin n → ℝ)`. -/
theorem isClosed_entropicSet {n : ℕ} (γ : Fin n → ℝ) (Θ : ℝ)
    (μ : Fin n → ProbabilityMeasure ℝ) : IsClosed (entropicSet γ Θ μ) := by
  have heq : entropicSet γ Θ μ = ⋂ k : {k : ℕ // k ≤ n},
      {ν : ProbabilityMeasure (Fin n → ℝ) |
        klDiv (prefixMarginal k.1 k.2 ν : Measure (Fin k.1 → ℝ))
          (prefixMarginal k.1 k.2 (prodMeasure μ) : Measure (Fin k.1 → ℝ)) ≤
          ENNReal.ofReal (entropicBound γ Θ k.1 k.2)} := by
    ext ν
    simp [mem_entropicSet_iff]
  rw [heq]
  refine isClosed_iInter fun k ↦ ?_
  have hcl := isClosed_klDiv_le_right (prefixMarginal k.1 k.2 (prodMeasure μ))
    (ENNReal.ofReal (entropicBound γ Θ k.1 k.2))
  exact hcl.preimage (continuous_prefixMarginal k.1 k.2)

/-- `entropicSet γ Θ μ` (`K`) is compact when `∑ j, γ j = 1` (`main.tex:410,427`). -/
theorem isCompact_entropicSet {n : ℕ} {γ : Fin n → ℝ} (hγ_sum : ∑ j : Fin n, γ j = 1)
    (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) : IsCompact (entropicSet γ Θ μ) := by
  have hsub : entropicSet γ Θ μ ⊆ {ν : ProbabilityMeasure (Fin n → ℝ) |
      klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ)) ≤
        ENNReal.ofReal (Θ * Real.log 2)} :=
    fun _ hν ↦ klDiv_le_of_mem_entropicSet hγ_sum hν
  exact (isCompact_klDiv_le (prodMeasure μ) ENNReal.ofReal_ne_top).of_isClosed_subset
    (isClosed_entropicSet γ Θ μ) hsub

/-- Convex mixture `a • ν₁ + (1 - a) • ν₂` in `ProbabilityMeasure X` for `0 ≤ a ≤ 1`. -/
def mixProbMeasure {X : Type*} [MeasurableSpace X] (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (ν₁ ν₂ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨a.toNNReal • (ν₁ : Measure X) + (1 - a).toNNReal • (ν₂ : Measure X), by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    have h1 : a.toNNReal + (1 - a).toNNReal = 1 := by
      ext
      simp [ha₀, sub_nonneg.mpr ha₁]
    rw [← ENNReal.coe_add, h1, ENNReal.coe_one]⟩

/-- Underlying measure of `mixProbMeasure`. -/
@[simp]
theorem mixProbMeasure_toMeasure {X : Type*} [MeasurableSpace X] (a : ℝ) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) (ν₁ ν₂ : ProbabilityMeasure X) :
    (mixProbMeasure a ha₀ ha₁ ν₁ ν₂ : Measure X) =
      a.toNNReal • (ν₁ : Measure X) + (1 - a).toNNReal • (ν₂ : Measure X) := by rfl

/-- Pushforward commutes with `mixProbMeasure`. -/
theorem mixProbMeasure_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (ν₁ ν₂ : ProbabilityMeasure X)
    {f : X → Y} (hf : Measurable f) :
    (mixProbMeasure a ha₀ ha₁ ν₁ ν₂).map f =
      mixProbMeasure a ha₀ ha₁ (ν₁.map f) (ν₂.map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  simp only [ProbabilityMeasure.toMeasure_map, mixProbMeasure_toMeasure, add_apply, smul_apply,
    Measure.map_apply hf hs]

/-- Prefix marginals commute with `mixProbMeasure`. -/
theorem prefixMarginal_mixProbMeasure {n : ℕ} (k : ℕ) (hk : k ≤ n) (a : ℝ) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) (ν₁ ν₂ : ProbabilityMeasure (Fin n → ℝ)) :
    prefixMarginal k hk (mixProbMeasure a ha₀ ha₁ ν₁ ν₂) =
      mixProbMeasure a ha₀ ha₁ (prefixMarginal k hk ν₁) (prefixMarginal k hk ν₂) := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  simp only [prefixMarginal_toMeasure, mixProbMeasure_toMeasure, add_apply, smul_apply,
    Measure.map_apply (measurable_prefixProj k hk) hs]

/-- Joint convexity inequality for `klDiv` along `mixProbMeasure`. -/
theorem klDiv_mixProbMeasure_le {X : Type*} [MeasurableSpace X] (a : ℝ) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) (ν₁ ν₂ μ₀ : ProbabilityMeasure X) :
    klDiv (mixProbMeasure a ha₀ ha₁ ν₁ ν₂ : Measure X) (μ₀ : Measure X) ≤
      a.toNNReal * klDiv (ν₁ : Measure X) (μ₀ : Measure X) +
        (1 - a).toNNReal * klDiv (ν₂ : Measure X) (μ₀ : Measure X) := by
  rw [mixProbMeasure_toMeasure]
  have hab : a.toNNReal + (1 - a).toNNReal = 1 := by
    ext
    simp [ha₀, sub_nonneg.mpr ha₁]
  exact TauCeti.klDiv_smul_add_smul_le hab

/-- `entropicSet γ Θ μ` is convex under `mixProbMeasure`. -/
theorem mixProbMeasure_mem_entropicSet {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ}
    {μ : Fin n → ProbabilityMeasure ℝ} (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    {ν₁ ν₂ : ProbabilityMeasure (Fin n → ℝ)}
    (h₁ : ν₁ ∈ entropicSet γ Θ μ) (h₂ : ν₂ ∈ entropicSet γ Θ μ) :
    mixProbMeasure a ha₀ ha₁ ν₁ ν₂ ∈ entropicSet γ Θ μ := by
  rw [mem_entropicSet_iff]
  intro k hk
  rw [prefixMarginal_mixProbMeasure]
  have hle := klDiv_mixProbMeasure_le a ha₀ ha₁ (prefixMarginal k hk ν₁)
    (prefixMarginal k hk ν₂) (prefixMarginal k hk (prodMeasure μ))
  have h1k := mem_entropicSet_iff.mp h₁ k hk
  have h2k := mem_entropicSet_iff.mp h₂ k hk
  calc
    klDiv _ _ ≤ (a.toNNReal : ℝ≥0∞) * klDiv _ _ + ((1 - a).toNNReal : ℝ≥0∞) * klDiv _ _ := hle
    _ ≤ (a.toNNReal : ℝ≥0∞) * ENNReal.ofReal (entropicBound γ Θ k hk) +
          ((1 - a).toNNReal : ℝ≥0∞) * ENNReal.ofReal (entropicBound γ Θ k hk) :=
        add_le_add (mul_le_mul_of_nonneg_left h1k bot_le) (mul_le_mul_of_nonneg_left h2k bot_le)
    _ = ((a.toNNReal + (1 - a).toNNReal : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal (entropicBound γ Θ k hk) := by push_cast; ring
    _ = ENNReal.ofReal (entropicBound γ Θ k hk) := by
        have hab : a.toNNReal + (1 - a).toNNReal = 1 := by
          ext; simp [ha₀, sub_nonneg.mpr ha₁]
        rw [hab, ENNReal.coe_one, one_mul]

/-- Mixing `ν ∈ entropicSet` with a positive weight `a ∈ (0, 1)` on `prodMeasure μ` makes every
non-trivial (`k ≥ 1`) marginal entropy strictly below the threshold (`main.tex:428`). -/
theorem klDiv_prefixMarginal_mixProbMeasure_lt {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ}
    (hΘ : 0 < Θ) (hγ_pos : ∀ k : Fin n, 0 < γ k) (μ : Fin n → ProbabilityMeasure ℝ)
    {ν : ProbabilityMeasure (Fin n → ℝ)} (hν : ν ∈ entropicSet γ Θ μ)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ n) :
    klDiv (prefixMarginal k hk (mixProbMeasure a ha₀.le ha₁.le (prodMeasure μ) ν) :
        Measure (Fin k → ℝ))
      (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)) <
      ENNReal.ofReal (entropicBound γ Θ k hk) := by
  rw [prefixMarginal_mixProbMeasure]
  have hle := klDiv_mixProbMeasure_le a ha₀.le ha₁.le
    (prefixMarginal k hk (prodMeasure μ)) (prefixMarginal k hk ν)
    (prefixMarginal k hk (prodMeasure μ))
  rw [klDiv_self, mul_zero, zero_add] at hle
  have hbd : 0 < entropicBound γ Θ k hk := by
    rw [entropicBound_def]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum : 0 < ∑ j : Fin k, γ (Fin.castLE hk j) :=
      Finset.sum_pos (fun j _ ↦ hγ_pos _) ⟨⟨0, hk₀⟩, Finset.mem_univ _⟩
    positivity
  have h1a_coe : ((1 - a).toNNReal : ℝ≥0∞) = ENNReal.ofReal (1 - a) := by
    rw [Real.toNNReal_of_nonneg (sub_nonneg.mpr ha₁.le),
      ← ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr ha₁.le)]
  have hlt : ((1 - a).toNNReal : ℝ≥0∞) * ENNReal.ofReal (entropicBound γ Θ k hk) <
      ENNReal.ofReal (entropicBound γ Θ k hk) := by
    rw [h1a_coe, ← ENNReal.ofReal_mul (sub_nonneg.mpr ha₁.le), ENNReal.ofReal_lt_ofReal_iff hbd]
    nlinarith
  exact lt_of_le_of_lt
    (le_trans hle (mul_le_mul_of_nonneg_left (mem_entropicSet_iff.mp hν k hk) bot_le)) hlt

/-- Weak convergence `mixProbMeasure a ... ν₁ ν₂ → ν₂` as `a → 0⁺`. -/
theorem tendsto_mixProbMeasure_right {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν₁ ν₂ : ProbabilityMeasure X) :
    Tendsto (fun p : Set.Icc (0 : ℝ) 1 ↦ mixProbMeasure p.1 p.2.1 p.2.2 ν₁ ν₂)
      (𝓝 ⟨0, le_rfl, zero_le_one⟩) (𝓝 ν₂) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint : ∀ p : Set.Icc (0 : ℝ) 1,
      ∫ x : X, f x ∂(mixProbMeasure p.1 p.2.1 p.2.2 ν₁ ν₂ : Measure X) =
        p.1 * (∫ x : X, f x ∂(ν₁ : Measure X)) +
          (1 - p.1) * (∫ x : X, f x ∂(ν₂ : Measure X)) := by
    intro p
    rw [mixProbMeasure_toMeasure]
    have h1 := f.integrable (ν₁ : Measure X)
    have h2 := f.integrable (ν₂ : Measure X)
    have hμ1 : p.1.toNNReal • (ν₁ : Measure X) =
        (p.1.toNNReal : ℝ≥0∞) • (ν₁ : Measure X) :=
      Measure.ext fun _ _ ↦ by rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    have hμ2 : (1 - p.1).toNNReal • (ν₂ : Measure X) =
        ((1 - p.1).toNNReal : ℝ≥0∞) • (ν₂ : Measure X) :=
      Measure.ext fun _ _ ↦ by rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    have hs1 : Integrable f (p.1.toNNReal • (ν₁ : Measure X)) := by
      rw [hμ1]; exact h1.smul_measure ENNReal.coe_ne_top
    have hs2 : Integrable f ((1 - p.1).toNNReal • (ν₂ : Measure X)) := by
      rw [hμ2]; exact h2.smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure hs1 hs2,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, Real.coe_toNNReal _ p.2.1,
      Real.coe_toNNReal _ (sub_nonneg.mpr p.2.2)]
  simp_rw [hint]
  have hcont : Continuous fun t : ℝ ↦
      t * (∫ x : X, f x ∂(ν₁ : Measure X)) +
        (1 - t) * (∫ x : X, f x ∂(ν₂ : Measure X)) := by fun_prop
  have hval : (0 : ℝ) * (∫ x : X, f x ∂(ν₁ : Measure X)) +
      (1 - (0 : ℝ)) * (∫ x : X, f x ∂(ν₂ : Measure X)) =
      ∫ x : X, f x ∂(ν₂ : Measure X) := by ring
  have ht0 : Tendsto (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)
      (𝓝 ⟨0, le_rfl, zero_le_one⟩) (𝓝 (0 : ℝ)) := by
    simpa using continuous_subtype_val.tendsto (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)
  have hcomp := (hcont.tendsto 0).comp ht0
  rwa [hval] at hcomp

/-- Convergence of relative entropy `(klDiv (mixProbMeasure a μ ν) μ).toReal → (klDiv ν μ).toReal`
as `a → 0⁺` when `klDiv ν μ ≠ ⊤` (`main.tex:429`). -/
theorem tendsto_klDiv_mixProbMeasure {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ₀ ν : ProbabilityMeasure X)
    (hfin : klDiv (ν : Measure X) (μ₀ : Measure X) ≠ ⊤) :
    Tendsto (fun p : Set.Icc (0 : ℝ) 1 ↦
        (klDiv (mixProbMeasure p.1 p.2.1 p.2.2 μ₀ ν : Measure X) (μ₀ : Measure X)).toReal)
      (𝓝 ⟨0, le_rfl, zero_le_one⟩)
      (𝓝 (klDiv (ν : Measure X) (μ₀ : Measure X)).toReal) := by
  have hlsc : LowerSemicontinuous
      (fun τ : ProbabilityMeasure X ↦ klDiv (τ : Measure X) (μ₀ : Measure X)) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_id.prodMk continuous_const)
  have hmix : Tendsto (fun p : Set.Icc (0 : ℝ) 1 ↦ mixProbMeasure p.1 p.2.1 p.2.2 μ₀ ν)
      (𝓝 ⟨0, le_rfl, zero_le_one⟩) (𝓝 ν) := tendsto_mixProbMeasure_right μ₀ ν
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  have hle_nu : ∀ k : ℕ,
      klDiv (mixProbMeasure (u k).1 (u k).2.1 (u k).2.2 μ₀ ν : Measure X) (μ₀ : Measure X) ≤
        klDiv (ν : Measure X) (μ₀ : Measure X) := fun k ↦ by
    refine (klDiv_mixProbMeasure_le (u k).1 (u k).2.1 (u k).2.2 μ₀ ν μ₀).trans ?_
    rw [klDiv_self, mul_zero, zero_add]
    have h1u : (1 - (u k).1).toNNReal ≤ 1 :=
      Real.toNNReal_le_iff_le_coe.mpr (by simp [(u k).2.1])
    exact mul_le_of_le_one_left' (by exact_mod_cast h1u)
  let seq : ℕ → ℝ := fun k ↦
    (klDiv (mixProbMeasure (u k).1 (u k).2.1 (u k).2.2 μ₀ ν : Measure X) (μ₀ : Measure X)).toReal
  have hbound : ∀ k : ℕ, seq k ≤ (klDiv (ν : Measure X) (μ₀ : Measure X)).toReal :=
    fun k ↦ ENNReal.toReal_mono hfin (hle_nu k)
  have hnonneg : ∀ k : ℕ, 0 ≤ seq k := fun _ ↦ ENNReal.toReal_nonneg
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop seq :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall hnonneg)⟩
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) atTop seq :=
    ⟨(klDiv (ν : Measure X) (μ₀ : Measure X)).toReal,
      Filter.eventually_map.mpr (Eventually.of_forall hbound)⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ hbdd_above hbdd_below
  · by_contra! hcon
    obtain ⟨b, hb_gt, hlt⟩ : ∃ b : ℝ, liminf seq atTop < b ∧
        b < (klDiv (ν : Measure X) (μ₀ : Measure X)).toReal := exists_between hcon
    have h0_le_liminf : 0 ≤ liminf seq atTop :=
      le_liminf_of_le hbdd_above.isCoboundedUnder_ge (Eventually.of_forall hnonneg)
    have hb0 : 0 ≤ b := h0_le_liminf.trans hb_gt.le
    have hlsc_ev : ∀ᶠ τ : ProbabilityMeasure X in 𝓝 ν,
        ENNReal.ofReal b < klDiv (τ : Measure X) (μ₀ : Measure X) :=
      hlsc ν (ENNReal.ofReal b) ((ENNReal.ofReal_lt_iff_lt_toReal hb0 hfin).mpr hlt)
    have hev_gt : ∀ᶠ k in atTop, b < seq k := by
      filter_upwards [(hmix.comp hu).eventually hlsc_ev] with k hk
      have hk_ne : klDiv (mixProbMeasure (u k).1 (u k).2.1 (u k).2.2 μ₀ ν : Measure X)
          (μ₀ : Measure X) ≠ ⊤ := ne_top_of_le_ne_top hfin (hle_nu k)
      exact (ENNReal.ofReal_lt_iff_lt_toReal hb0 hk_ne).mp hk
    have hle_lim : b ≤ liminf seq atTop :=
      le_liminf_of_le hbdd_above.isCoboundedUnder_ge (hev_gt.mono fun _ h ↦ h.le)
    linarith
  · exact limsup_le_of_le hbdd_below.isCoboundedUnder_le (Eventually.of_forall hbound)

end EntropicSetTopology

/-! ### 2. Prefix Chain Rule and Fiberwise Donsker–Varadhan -/

section PrefixChainRule

/-- Measurable equivalence splitting `Fin (k + 1) → ℝ` into prefix `Fin k → ℝ` and last entry
`ℝ`. -/
def prefixSplitEquiv (k : ℕ) : (Fin (k + 1) → ℝ) ≃ᵐ (Fin k → ℝ) × ℝ where
  toFun x := (Fin.init x, x (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by
    ext j
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  measurable_toFun := by
    refine Continuous.measurable ?_
    refine Continuous.prodMk ?_ (continuous_apply (Fin.last k))
    exact continuous_pi fun j ↦ continuous_apply (Fin.castSucc j)
  measurable_invFun := by
    refine Continuous.measurable ?_
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j = Fin.last k
    · subst hj
      simpa using continuous_snd
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simpa [Fin.snoc_castSucc, Function.comp_def] using
        (continuous_apply i).comp continuous_fst

/-- Evaluation of `prefixSplitEquiv`. -/
@[simp]
theorem prefixSplitEquiv_apply (k : ℕ) (x : Fin (k + 1) → ℝ) :
    prefixSplitEquiv k x = (Fin.init x, x (Fin.last k)) := by rfl

/-- Evaluation of `(prefixSplitEquiv k).symm`. -/
@[simp]
theorem prefixSplitEquiv_symm_apply (k : ℕ) (p : (Fin k → ℝ) × ℝ) :
    (prefixSplitEquiv k).symm p = Fin.snoc p.1 p.2 := by rfl

/-- First coordinate of `prefixSplitEquiv` applied to `prefixProj (k + 1)` equals
`prefixProj k`. -/
theorem fst_prefixSplitEquiv_prefixProj {n : ℕ} {k : ℕ} (hk : k + 1 ≤ n) (x : Fin n → ℝ) :
    (prefixSplitEquiv k (prefixProj (k + 1) hk x)).1 = prefixProj k (Nat.le_of_lt hk) x := by
  ext j
  simp [prefixSplitEquiv_apply, Fin.init_def]

/-- First marginal of the split `(k + 1)`-th prefix marginal equals the `k`-th prefix marginal. -/
theorem fst_map_prefixSplitEquiv {n : ℕ} {k : ℕ} (hk : k + 1 ≤ n)
    (ν : ProbabilityMeasure (Fin n → ℝ)) :
    ((prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ)).map
        (prefixSplitEquiv k)).fst =
      (prefixMarginal k (Nat.le_of_lt hk) ν : Measure (Fin k → ℝ)) := by
  rw [Measure.fst, Measure.map_map measurable_fst (prefixSplitEquiv k).measurable,
    prefixMarginal_toMeasure, Measure.map_map
      (measurable_fst.comp (prefixSplitEquiv k).measurable) (measurable_prefixProj (k + 1) hk),
    prefixMarginal_toMeasure]
  congr 1
  ext x j
  exact congrFun (fst_prefixSplitEquiv_prefixProj hk x) j

/-- Splitting the `(k + 1)`-th marginal of `prodMeasure μ` yields the product
`μ^(k) × μ_k`. -/
theorem map_prefixSplitEquiv_prefixMarginal_prodMeasure {n : ℕ}
    (μ : Fin n → ProbabilityMeasure ℝ) {k : ℕ} (hk : k < n) :
    ((prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ)).map
        (prefixSplitEquiv k)) =
      (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ)).prod
        (μ ⟨k, hk⟩ : Measure ℝ) := by
  rw [prefixMarginal_prodMeasure, prefixMarginal_prodMeasure, prodMeasure_toMeasure,
    prodMeasure_toMeasure]
  let μ' : Fin (k + 1) → Measure ℝ := fun j ↦ (μ (Fin.castLE hk j) : Measure ℝ)
  have hpi := (measurePreserving_piFinSuccAbove μ' (Fin.last k)).map_eq
  have hswap := Measure.prod_swap (μ := (μ' (Fin.last k)))
    (ν := Measure.pi fun j : Fin k ↦ μ' ((Fin.last k).succAbove j))
  have hcomp : ((prefixSplitEquiv k : (Fin (k + 1) → ℝ) → (Fin k → ℝ) × ℝ)) =
      Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k) := by
    ext x j
    · simp [prefixSplitEquiv_apply, Fin.init_def]
    · rfl
  rw [hcomp, ← Measure.map_map measurable_swap
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).measurable,
    hpi, hswap]
  congr 1
  congr 1
  ext j s
  simp [μ', Fin.succAbove_last]

/-- Chain rule for prefix relative entropy w.r.t. `prodMeasure μ` (`main.tex:640-642`). -/
theorem klDiv_prefixMarginal_succ_eq_add_lintegral {n : ℕ}
    (μ : Fin n → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure (Fin n → ℝ))
    {k : ℕ} (hk : k < n) :
    klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
        (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ)) =
      klDiv (prefixMarginal k hk.le ν : Measure (Fin k → ℝ))
        (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ)) +
        ∫⁻ x : Fin k → ℝ,
          klDiv (((prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ)).map
              (prefixSplitEquiv k)).condKernel x) (μ ⟨k, hk⟩ : Measure ℝ)
            ∂(prefixMarginal k hk.le ν : Measure (Fin k → ℝ)) := by
  let ρ : Measure ((Fin k → ℝ) × ℝ) :=
    (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ)).map (prefixSplitEquiv k)
  let σ : Measure ((Fin k → ℝ) × ℝ) :=
    (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ)).map
      (prefixSplitEquiv k)
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (prefixSplitEquiv k).measurable.aemeasurable).mpr
      inferInstance
  have hkl_map :
      klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
          (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ)) =
        klDiv ρ σ :=
    (InformationTheory.klDiv_map_of_leftInverse _ _ (prefixSplitEquiv k).measurable
      (prefixSplitEquiv k).symm.measurable (prefixSplitEquiv k).left_inv).symm
  rw [hkl_map]
  dsimp only [σ]
  rw [map_prefixSplitEquiv_prefixMarginal_prodMeasure μ hk, ← Measure.compProd_const]
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
  have hfst : ρ.fst = (prefixMarginal k hk.le ν : Measure (Fin k → ℝ)) :=
    fst_map_prefixSplitEquiv hk ν
  have hchain := TauCeti.klDiv_compProd_eq_add_lintegral (μ := ρ.fst)
    (ν := (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ)))
    (κ := ρ.condKernel) (η := Kernel.const (Fin k → ℝ) (μ ⟨k, hk⟩ : Measure ℝ))
  simpa only [Kernel.const_apply, hfst] using hchain

/-- Fiberwise Donsker–Varadhan inequality for a bounded measurable function `h` depending only on
the first `k + 1` coordinates (`main.tex:651-658`). -/
theorem fiberwise_donsker_varadhan {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure (Fin n → ℝ)) {k : ℕ} (hk : k < n)
    (hkl : klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
      (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ)) ≠ ⊤)
    {h : (Fin n → ℝ) → ℝ} (h_meas : Measurable h) {C : ℝ} (h_bdd : ∀ x, |h x| ≤ C)
    (h_dep : ∀ x x' : Fin n → ℝ, (∀ j : Fin n, j.1 < k + 1 → x j = x' j) → h x = h x') :
    ∫ x : Fin n → ℝ, h x ∂(ν : Measure (Fin n → ℝ)) -
        ∫ x : Fin n → ℝ, Real.log (∫ y : ℝ, Real.exp (h (Function.update x ⟨k, hk⟩ y))
          ∂(μ ⟨k, hk⟩ : Measure ℝ)) ∂(ν : Measure (Fin n → ℝ)) ≤
      (klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
        (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ))).toReal -
        (klDiv (prefixMarginal k hk.le ν : Measure (Fin k → ℝ))
          (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ))).toReal := by
  have hC0 : 0 ≤ C := (abs_nonneg (h 0)).trans (h_bdd 0)
  let extK1 : (Fin (k + 1) → ℝ) → Fin n → ℝ :=
    fun z j ↦ if hj : j.1 < k + 1 then z ⟨j.1, hj⟩ else 0
  have hext_meas : Measurable extK1 := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    dsimp only [extK1]
    split_ifs with hj
    · exact measurable_pi_apply (⟨j.1, hj⟩ : Fin (k + 1))
    · exact measurable_const
  let h_emb : (Fin (k + 1) → ℝ) → ℝ := fun z ↦ h (extK1 z)
  have hh_emb : ∀ x, h x = h_emb (prefixProj (k + 1) hk x) := fun x ↦
    h_dep x (extK1 (prefixProj (k + 1) hk x)) fun j hj ↦ by
      dsimp only [extK1]
      split_ifs
      rw [prefixProj_apply]
      exact congrArg x (Fin.ext rfl)
  let h_split : (Fin k → ℝ) × ℝ → ℝ := fun p ↦ h_emb ((prefixSplitEquiv k).symm p)
  have hh_split_meas : Measurable h_split :=
    h_meas.comp (hext_meas.comp (prefixSplitEquiv k).symm.measurable)
  have hh_split_bdd : ∀ p, |h_split p| ≤ C := fun p ↦ h_bdd _
  let h_prev_k : (Fin k → ℝ) → ℝ := fun x₀ ↦
    Real.log (∫ y : ℝ, Real.exp (h_split (x₀, y)) ∂(μ ⟨k, hk⟩ : Measure ℝ))
  have hh_prev_meas : Measurable h_prev_k := by
    have hst : StronglyMeasurable fun p : (Fin k → ℝ) × ℝ ↦ Real.exp (h_split p) :=
      (Real.continuous_exp.measurable.comp hh_split_meas).stronglyMeasurable
    exact Real.measurable_log.comp hst.integral_prod_right'.measurable
  have hh_prev_eq : ∀ x : Fin n → ℝ,
      Real.log (∫ y : ℝ, Real.exp (h (Function.update x ⟨k, hk⟩ y))
        ∂(μ ⟨k, hk⟩ : Measure ℝ)) =
        h_prev_k (prefixProj k hk.le x) := fun x ↦ by
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    congr 1
    rw [hh_emb]
    congr 1
    apply (prefixSplitEquiv k).injective
    ext j
    · simp only [prefixSplitEquiv_apply, Fin.init_def, prefixProj_apply,
        prefixSplitEquiv_symm_apply, Fin.snoc_castSucc]
      have hjne : (Fin.castLE hk j.castSucc : Fin n) ≠ ⟨k, hk⟩ := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_castLE, Fin.val_castSucc] at this
        omega
      rw [Function.update_of_ne hjne]
      rfl
    · simp only [prefixSplitEquiv_apply, prefixProj_apply, prefixSplitEquiv_symm_apply,
        Fin.snoc_last]
      rw [show Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ from Fin.ext rfl, Function.update_self]
  have hh_prev_bdd : ∀ x₀ : Fin k → ℝ, |h_prev_k x₀| ≤ C := fun x₀ ↦ by
    have hint : Integrable (fun y ↦ Real.exp (h_split (x₀, y))) (μ ⟨k, hk⟩ : Measure ℝ) := by
      refine Integrable.of_bound
        ((Real.continuous_exp.measurable.comp
          (hh_split_meas.comp measurable_prodMk_left)).aestronglyMeasurable)
        (Real.exp C) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hh_split_bdd (x₀, y)))
    have hlow : Real.exp (-C) ≤ ∫ y : ℝ, Real.exp (h_split (x₀, y))
        ∂(μ ⟨k, hk⟩ : Measure ℝ) := by
      have h1 : Real.exp (-C) = ∫ _ : ℝ, Real.exp (-C) ∂(μ ⟨k, hk⟩ : Measure ℝ) := by simp
      rw [h1]
      refine integral_mono (integrable_const _) hint fun y ↦ Real.exp_le_exp.mpr ?_
      linarith [(abs_le.mp (hh_split_bdd (x₀, y))).1]
    have hupp : ∫ y : ℝ, Real.exp (h_split (x₀, y)) ∂(μ ⟨k, hk⟩ : Measure ℝ) ≤
        Real.exp C := by
      have h1 : Real.exp C = ∫ _ : ℝ, Real.exp C ∂(μ ⟨k, hk⟩ : Measure ℝ) := by simp
      rw [h1]
      refine integral_mono hint (integrable_const _) fun y ↦ Real.exp_le_exp.mpr ?_
      exact (abs_le.mp (hh_split_bdd (x₀, y))).2
    have hpos : 0 < ∫ y : ℝ, Real.exp (h_split (x₀, y)) ∂(μ ⟨k, hk⟩ : Measure ℝ) :=
      lt_of_lt_of_le (Real.exp_pos (-C)) hlow
    have hl1 : -C ≤ Real.log (∫ y : ℝ, Real.exp (h_split (x₀, y))
        ∂(μ ⟨k, hk⟩ : Measure ℝ)) := by
      rw [← Real.log_exp (-C)]
      exact Real.log_le_log (Real.exp_pos (-C)) hlow
    have hl2 : Real.log (∫ y : ℝ, Real.exp (h_split (x₀, y))
        ∂(μ ⟨k, hk⟩ : Measure ℝ)) ≤ C := by
      rw [← Real.log_exp C]
      exact Real.log_le_log hpos hupp
    exact abs_le.mpr ⟨hl1, hl2⟩
  let ρ : Measure ((Fin k → ℝ) × ℝ) :=
    (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ)).map (prefixSplitEquiv k)
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (prefixSplitEquiv k).measurable.aemeasurable).mpr
      inferInstance
  have hfst : ρ.fst = (prefixMarginal k hk.le ν : Measure (Fin k → ℝ)) :=
    fst_map_prefixSplitEquiv hk ν
  have hint_ρ : Integrable h_split ρ :=
    Integrable.of_bound hh_split_meas.aestronglyMeasurable C (ae_of_all _ hh_split_bdd)
  have hint1 : ∫ x : Fin n → ℝ, h x ∂(ν : Measure (Fin n → ℝ)) =
      ∫ x₀ : Fin k → ℝ, ∫ y : ℝ, h_split (x₀, y) ∂(ρ.condKernel x₀) ∂ρ.fst := by
    have hmap1 : ∫ x : Fin n → ℝ, h x ∂(ν : Measure (Fin n → ℝ)) =
        ∫ z : Fin (k + 1) → ℝ, h_emb z
          ∂(prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ)) := by
      rw [prefixMarginal_toMeasure, integral_map (f := h_emb)
        (measurable_prefixProj (k + 1) hk).aemeasurable
        ((h_meas.comp hext_meas).aestronglyMeasurable)]
      exact integral_congr_ae (ae_of_all _ hh_emb)
    have hmap2 : ∫ z : Fin (k + 1) → ℝ, h_emb z
          ∂(prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ)) =
        ∫ p : (Fin k → ℝ) × ℝ, h_split p ∂ρ := by
      rw [integral_map (prefixSplitEquiv k).measurable.aemeasurable
        hh_split_meas.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [h_split]
    rw [hmap1, hmap2]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    exact Measure.integral_compProd (by rwa [ρ.disintegrate ρ.condKernel])
  have hint2 : ∫ x : Fin n → ℝ, Real.log (∫ y : ℝ, Real.exp (h (Function.update x ⟨k, hk⟩ y))
        ∂(μ ⟨k, hk⟩ : Measure ℝ)) ∂(ν : Measure (Fin n → ℝ)) =
      ∫ x₀ : Fin k → ℝ, h_prev_k x₀ ∂ρ.fst := by
    simp_rw [hh_prev_eq]
    rw [hfst, prefixMarginal_toMeasure,
      integral_map (measurable_prefixProj k hk.le).aemeasurable hh_prev_meas.aestronglyMeasurable]
  have hint_inner_int : Integrable (fun x₀ ↦ ∫ y : ℝ, h_split (x₀, y) ∂(ρ.condKernel x₀))
      ρ.fst := by
    have hint_cp : Integrable h_split (ρ.fst ⊗ₘ ρ.condKernel) := by
      rwa [ρ.disintegrate ρ.condKernel]
    exact hint_cp.integral_compProd
  have hint_prev_int : Integrable h_prev_k ρ.fst :=
    Integrable.of_bound hh_prev_meas.aestronglyMeasurable C (ae_of_all _ hh_prev_bdd)
  have hdiff_eq :
      ∫ x : Fin n → ℝ, h x ∂(ν : Measure (Fin n → ℝ)) -
          ∫ x : Fin n → ℝ, Real.log (∫ y : ℝ, Real.exp (h (Function.update x ⟨k, hk⟩ y))
            ∂(μ ⟨k, hk⟩ : Measure ℝ)) ∂(ν : Measure (Fin n → ℝ)) =
        ∫ x₀ : Fin k → ℝ,
          (∫ y : ℝ, h_split (x₀, y) ∂(ρ.condKernel x₀) - h_prev_k x₀) ∂ρ.fst := by
    rw [hint1, hint2, ← integral_sub hint_inner_int hint_prev_int]
  have hchain := klDiv_prefixMarginal_succ_eq_add_lintegral μ ν hk
  have hle_chain : klDiv (prefixMarginal k hk.le ν : Measure (Fin k → ℝ))
      (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ)) ≤
      klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
        (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ)) := by
    rw [hchain]
    exact le_self_add
  have hlin_eq : ∫⁻ x₀ : Fin k → ℝ, klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ) ∂ρ.fst =
      klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
          (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ)) -
        klDiv (prefixMarginal k hk.le ν : Measure (Fin k → ℝ))
          (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ)) := by
    have hfk : klDiv ρ.fst
        (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ)) ≠ ⊤ := by
      rw [hfst]
      exact ne_top_of_le_ne_top hkl hle_chain
    have hchain' := hchain
    rw [← hfst] at hchain'
    change klDiv _ _ = klDiv _ _ +
      ∫⁻ x₀ : Fin k → ℝ, klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ) ∂ρ.fst at hchain'
    rw [← hfst]
    rw [hchain', ENNReal.add_sub_cancel_left hfk]
  have hlin_ne_top :
      ∫⁻ x₀ : Fin k → ℝ, klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ) ∂ρ.fst ≠ ⊤ := by
    rw [hlin_eq]
    exact ENNReal.sub_ne_top hkl
  have hkl_meas : Measurable (fun x₀ : Fin k → ℝ ↦
      klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ)) := by
    simpa only [Kernel.const_apply] using
      ProbabilityTheory.Kernel.measurable_klDiv (κ := ρ.condKernel)
        (η := Kernel.const (Fin k → ℝ) (μ ⟨k, hk⟩ : Measure ℝ))
  have hkl_toReal_int :
      Integrable (fun x₀ ↦ (klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ)).toReal) ρ.fst :=
    integrable_toReal_of_lintegral_ne_top hkl_meas.aemeasurable hlin_ne_top
  have hae_fin : ∀ᵐ x₀ ∂ρ.fst, klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ) ≠ ⊤ := by
    filter_upwards [ae_lt_top hkl_meas hlin_ne_top] with x₀ hx₀
    exact hx₀.ne
  have hpt : ∀ x₀ : Fin k → ℝ,
      ENNReal.ofReal (∫ y : ℝ, h_split (x₀, y) ∂(ρ.condKernel x₀) - h_prev_k x₀) ≤
        klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ) := fun x₀ ↦ by
    have hf1 : Integrable (fun y ↦ h_split (x₀, y)) (ρ.condKernel x₀) :=
      Integrable.of_bound (hh_split_meas.comp measurable_prodMk_left).aestronglyMeasurable
        C (ae_of_all _ fun y ↦ hh_split_bdd (x₀, y))
    have hf2 : Integrable (fun y ↦ Real.exp (h_split (x₀, y))) (μ ⟨k, hk⟩ : Measure ℝ) :=
      Integrable.of_bound
        ((Real.continuous_exp.measurable.comp
          (hh_split_meas.comp measurable_prodMk_left)).aestronglyMeasurable)
        (Real.exp C) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hh_split_bdd (x₀, y))))
    exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf1 hf2
  have hpt_real : ∀ᵐ x₀ ∂ρ.fst,
      ∫ y : ℝ, h_split (x₀, y) ∂(ρ.condKernel x₀) - h_prev_k x₀ ≤
        (klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ)).toReal := by
    filter_upwards [hae_fin] with x₀ hx₀
    exact ENNReal.ofReal_le_iff_le_toReal hx₀ |>.mp (hpt x₀)
  have hint_le :
      ∫ x₀ : Fin k → ℝ, (∫ y : ℝ, h_split (x₀, y) ∂(ρ.condKernel x₀) - h_prev_k x₀) ∂ρ.fst ≤
        ∫ x₀ : Fin k → ℝ, (klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ)).toReal ∂ρ.fst :=
    integral_mono_ae (hint_inner_int.sub hint_prev_int) hkl_toReal_int hpt_real
  have hkl_int_eq :
      ∫ x₀ : Fin k → ℝ, (klDiv (ρ.condKernel x₀) (μ ⟨k, hk⟩ : Measure ℝ)).toReal ∂ρ.fst =
        (klDiv (prefixMarginal (k + 1) hk ν : Measure (Fin (k + 1) → ℝ))
          (prefixMarginal (k + 1) hk (prodMeasure μ) : Measure (Fin (k + 1) → ℝ))).toReal -
          (klDiv (prefixMarginal k hk.le ν : Measure (Fin k → ℝ))
            (prefixMarginal k hk.le (prodMeasure μ) : Measure (Fin k → ℝ))).toReal := by
    rw [integral_toReal hkl_meas.aemeasurable (hae_fin.mono fun _ h ↦ h.lt_top),
      hlin_eq, ENNReal.toReal_sub_of_le hle_chain hkl]
  rw [hdiff_eq, ← hkl_int_eq]
  exact hint_le

end PrefixChainRule

end Papers.arxiv_2401_13507
