module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galit Ashkenazi-Golan, János Flesch, Arkadi
   Predtetchinski, Eilon Solan, "Approximations of expectations under infinite product
   measures", arXiv:2404.07028, https://arxiv.org/abs/2404.07028. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.UniversallyMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Infinite-Product Approximation Sets and Borel / Analytic Regularity

This module formalizes the foundational definitions and measurability/analyticity infrastructure
from Section 2 (`\label{section:definitions}`) of Galit Ashkenazi-Golan, János Flesch, Arkadi
Predtetchinski, and Eilon Solan, *Approximations of expectations under infinite product measures*
(`arXiv:2404.07028`, `main.tex`):

- **Integrability guard for bounded observables**:
  `ProbabilityTheory.integrable_of_measurable_of_isBounded_range` establishes integrability of
  bounded measurable real observables against any finite measure.
- **Product probability measures and spliced prefix/single-coordinate measures**:
  `ProbabilityTheory.productProbMeasures` ($\Sigma$), `ProbabilityTheory.prefixDiracMeasure`
  ($\tau_0 \otimes \cdots \otimes \tau_{n-1} \otimes \delta_{x_n} \otimes \cdots$),
  `ProbabilityTheory.strongPrefixMeasure`
  ($\sigma_0 \otimes \cdots \otimes \sigma_{n-1} \otimes \delta_{x_n} \otimes \cdots$), and
  `ProbabilityTheory.singleCoordMeasure` (changing a single coordinate $k$ from $\delta_{x_k}$ to
  $\mu_k$), together with pushforward and expectation identities.
- **Weak and strong $\varepsilon$-approximation sets**:
  `ProbabilityTheory.IsWeakEpsApprox`, `ProbabilityTheory.weakApproxSet`
  ($W_\varepsilon(\sigma, f)$), `ProbabilityTheory.IsStrongEpsApprox`,
  `ProbabilityTheory.strongApproxSet` ($S_\varepsilon(\sigma, f)$), finite-coordinate perturbation
  invariance of $W_\varepsilon(\sigma, f)$, and the inclusion
  $S_\varepsilon(\sigma, f) \subseteq W_\varepsilon(\sigma, f)$.
- **Measurability and analyticity (Lemma 3)**:
  `ProbabilityTheory.measurable_integral_prefixDiracMeasure`,
  `ProbabilityTheory.measurable_integral_strongPrefixMeasure`,
  `ProbabilityTheory.analyticSet_weakApproxSet` ($W_\varepsilon(\sigma, f)$ is analytic on Polish
  Borel spaces), `ProbabilityTheory.measurableSet_strongApproxSet` ($S_\varepsilon(\sigma, f)$ is
  measurable), and the universal and $\sigma$-null measurability corollaries.
- **Non-vacuity and strict separation witnesses**:
  concrete fair-coin witness on $\mathbb{N} \to \mathrm{Bool}$ showing
  $\emptyset \subsetneq S_\varepsilon(\sigma, f) \subsetneq W_\varepsilon(\sigma, f)
  \subsetneq \Omega$.

## Indexing convention

The source paper indexes coordinates by $\mathbb{N} = \{1, 2, \ldots\}$ so that $\{i : i < n\}$
comprises the first $n - 1$ coordinates ($n = 1$ giving the pure Dirac measure $\delta_x$). In Lean
we index coordinates by `ℕ = {0, 1, 2, ...}` so `{i : ℕ | i < n}` (`Fin n`) comprises the first
$n$ coordinates ($n = 0$ giving `Measure.dirac x`), matching the canonical order isomorphism
`(· + 1) : ℕ ≃o ℕ+`.

## Main declarations

- `ProbabilityTheory.integrable_of_measurable_of_isBounded_range`: bounded measurable observables
  are integrable with respect to every finite measure.
- `ProbabilityTheory.productProbMeasures`, `ProbabilityTheory.productProbMeasures_def`,
  `ProbabilityTheory.mem_productProbMeasures_iff`,
  `ProbabilityTheory.productProbMeasures_eq_range_infinitePi`,
  `ProbabilityTheory.infinitePi_mem_productProbMeasures`,
  `ProbabilityTheory.isProbabilityMeasure_of_mem_productProbMeasures`: product probability measures.
- `ProbabilityTheory.prefixDiracMeasure`, `ProbabilityTheory.prefixDiracMeasure_def`,
  `ProbabilityTheory.prefixDiracMeasure_zero`, `ProbabilityTheory.strongPrefixMeasure`,
  `ProbabilityTheory.strongPrefixMeasure_def`,
  `ProbabilityTheory.strongPrefixMeasure_eq_prefixDiracMeasure`,
  `ProbabilityTheory.strongPrefixMeasure_zero`, `ProbabilityTheory.singleCoordMeasure`,
  `ProbabilityTheory.singleCoordMeasure_def`,
  `ProbabilityTheory.singleCoordMeasure_eq_prefixDiracMeasure`,
  `ProbabilityTheory.singleCoordMeasure_dirac`,
  `ProbabilityTheory.map_update_eq_singleCoordMeasure`,
  `ProbabilityTheory.integral_singleCoordMeasure_of_aestronglyMeasurable`,
  `ProbabilityTheory.integral_singleCoordMeasure`: finite-prefix and single-coordinate spliced
  product measures.
- `ProbabilityTheory.IsWeakEpsApprox`, `ProbabilityTheory.isWeakEpsApprox_def`,
  `ProbabilityTheory.weakApproxSet`, `ProbabilityTheory.weakApproxSet_def`,
  `ProbabilityTheory.mem_weakApproxSet_iff`, `ProbabilityTheory.isWeakEpsApprox_zero_iff`,
  `ProbabilityTheory.isWeakEpsApprox_iff_probabilityMeasure`,
  `ProbabilityTheory.isWeakEpsApprox_iff_cofinite_dirac`,
  `ProbabilityTheory.isWeakEpsApprox_of_singleCoordMeasure`,
  `ProbabilityTheory.IsWeakEpsApprox.of_eq_from`,
  `ProbabilityTheory.isWeakEpsApprox_iff_of_eq_from`,
  `ProbabilityTheory.IsWeakEpsApprox.of_update`,
  `ProbabilityTheory.isWeakEpsApprox_update_iff`,
  `ProbabilityTheory.IsWeakEpsApprox.mono`, `ProbabilityTheory.weakApproxSet_mono`:
  weak $\varepsilon$-approximation predicate and set.
- `ProbabilityTheory.IsStrongEpsApprox`, `ProbabilityTheory.isStrongEpsApprox_def`,
  `ProbabilityTheory.strongApproxSet`, `ProbabilityTheory.strongApproxSet_def`,
  `ProbabilityTheory.mem_strongApproxSet_iff`, `ProbabilityTheory.isStrongEpsApprox_zero_iff`,
  `ProbabilityTheory.IsStrongEpsApprox.mono`, `ProbabilityTheory.strongApproxSet_mono`,
  `ProbabilityTheory.IsStrongEpsApprox.isWeakEpsApprox`,
  `ProbabilityTheory.strongApproxSet_subset_weakApproxSet`:
  strong $\varepsilon$-approximation predicate, set, and inclusion into `weakApproxSet`.
- `ProbabilityTheory.measurable_prefixDiracMeasure`,
  `ProbabilityTheory.measurable_integral_prefixDiracMeasure`,
  `ProbabilityTheory.measurable_strongPrefixMeasure`,
  `ProbabilityTheory.measurable_integral_strongPrefixMeasure`,
  `ProbabilityTheory.analyticSet_weakApproxSet`,
  `ProbabilityTheory.measurableSet_strongApproxSet`,
  `ProbabilityTheory.universallyMeasurableSet_weakApproxSet`,
  `ProbabilityTheory.universallyMeasurableSet_strongApproxSet`,
  `ProbabilityTheory.nullMeasurableSet_weakApproxSet`,
  `ProbabilityTheory.nullMeasurableSet_strongApproxSet`: Lemma 3 and universal/null measurability.
- `ProbabilityTheory.boolFairCoins`, `ProbabilityTheory.boolApproxTestFn`,
  `ProbabilityTheory.exists_polish_strict_strongApproxSet_ssubset_weakApproxSet`:
  nontrivial separation witnesses on $\mathbb{N} \to \mathrm{Bool}$.

## Source correspondence

Source file: `main.tex`

- Section 2 (`\label{section:definitions}`, lines 119–159):
  - Product probability measures $\Sigma$ (line 124): `ProbabilityTheory.productProbMeasures`.
  - Definition 1 (`\label{eqn.1player}`, lines 127–135): `ProbabilityTheory.prefixDiracMeasure`,
    `ProbabilityTheory.IsWeakEpsApprox`, `ProbabilityTheory.weakApproxSet`.
  - Definition 2 (`\label{eqn.apprx}`, lines 136–144): `ProbabilityTheory.strongPrefixMeasure`,
    `ProbabilityTheory.IsStrongEpsApprox`, `ProbabilityTheory.strongApproxSet`.
  - Inclusion $S_\varepsilon(\sigma, f) \subseteq W_\varepsilon(\sigma, f)$ (line 143):
    `ProbabilityTheory.IsStrongEpsApprox.isWeakEpsApprox`,
    `ProbabilityTheory.strongApproxSet_subset_weakApproxSet`.
  - Universal and $\sigma$-null measurability (lines 146–147):
    `ProbabilityTheory.universallyMeasurableSet_weakApproxSet`,
    `ProbabilityTheory.universallyMeasurableSet_strongApproxSet`,
    `ProbabilityTheory.nullMeasurableSet_weakApproxSet`,
    `ProbabilityTheory.nullMeasurableSet_strongApproxSet`.
  - Lemma 3 (`\label{lemAn}`, lines 148–158):
    `ProbabilityTheory.measurable_integral_prefixDiracMeasure`,
    `ProbabilityTheory.measurable_integral_strongPrefixMeasure`,
    `ProbabilityTheory.analyticSet_weakApproxSet`,
    `ProbabilityTheory.measurableSet_strongApproxSet`.
- Section 3 single-coordinate specialization (lines 206, 218):
  `ProbabilityTheory.singleCoordMeasure`, `ProbabilityTheory.map_update_eq_singleCoordMeasure`,
  `ProbabilityTheory.integral_singleCoordMeasure`.

-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.«arxiv_2404_07028»

/-! ### Integrability guard for bounded measurable observables -/

section BoundedIntegrable

/-- Every bounded measurable real function on a finite measure space is integrable. -/
theorem integrable_of_measurable_of_isBounded_range {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf_bdd
  exact Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all μ fun x ↦ hC (f x) ⟨x, rfl⟩)

end BoundedIntegrable

/-! ### Product probability measures and spliced measures -/

section ProductAndSplicedMeasures

/-- The set $\Sigma$ of infinite product probability measures on $\prod_{i \in \mathbb{N}} X_i$. -/
def productProbMeasures (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] :
    Set (Measure (∀ i, X i)) :=
  {μ | ∃ σ : ∀ i, Measure (X i), (∀ i, IsProbabilityMeasure (σ i)) ∧ μ = Measure.infinitePi σ}

/-- Definitional unfolding of `ProbabilityTheory.productProbMeasures`. -/
theorem productProbMeasures_def (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] :
    productProbMeasures X =
      {μ | ∃ σ : ∀ i, Measure (X i), (∀ i, IsProbabilityMeasure (σ i)) ∧
        μ = Measure.infinitePi σ} :=
  rfl

/-- Membership characterization of `ProbabilityTheory.productProbMeasures`. -/
@[simp, grind =]
theorem mem_productProbMeasures_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : Measure (∀ i, X i)} :
    μ ∈ productProbMeasures X ↔
      ∃ σ : ∀ i, Measure (X i), (∀ i, IsProbabilityMeasure (σ i)) ∧
        μ = Measure.infinitePi σ :=
  Iff.rfl

/-- `ProbabilityTheory.productProbMeasures X` coincides with the range of `Measure.infinitePi` on
families of `ProbabilityMeasure (X i)`. -/
theorem productProbMeasures_eq_range_infinitePi (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] :
    productProbMeasures X =
      Set.range (fun p : ∀ i, ProbabilityMeasure (X i) ↦
        Measure.infinitePi fun i ↦ (p i : Measure (X i))) := by
  ext μ
  simp only [mem_productProbMeasures_iff, Set.mem_range]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨fun i ↦ ⟨σ i, hσ i⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨fun i ↦ (p i : Measure (X i)), fun i ↦ (p i).prop, rfl⟩

/-- The infinite product of any family of probability measures belongs to
`ProbabilityTheory.productProbMeasures`. -/
theorem infinitePi_mem_productProbMeasures {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)] :
    Measure.infinitePi σ ∈ productProbMeasures X :=
  ⟨σ, inferInstance, rfl⟩

/-- Every measure in `ProbabilityTheory.productProbMeasures X` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_productProbMeasures {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : Measure (∀ i, X i)}
    (hμ : μ ∈ productProbMeasures X) :
    IsProbabilityMeasure μ := by
  obtain ⟨σ, hσ, rfl⟩ := hμ
  infer_instance

/-- The spliced product measure
$\tau_0 \otimes \cdots \otimes \tau_{n-1} \otimes \delta_{x_n} \otimes \cdots$
using the finite prefix family `τ` on coordinates `i < n` and point masses at `x i` on `i ≥ n`. -/
noncomputable def prefixDiracMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (n : ℕ) (τ : ∀ i : Fin n, Measure (X i)) (x : ∀ i, X i) : Measure (∀ i, X i) :=
  Measure.infinitePi fun i ↦ if h : i < n then τ ⟨i, h⟩ else Measure.dirac (x i)

/-- Definitional unfolding of `ProbabilityTheory.prefixDiracMeasure`. -/
theorem prefixDiracMeasure_def {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (n : ℕ) (τ : ∀ i : Fin n, Measure (X i)) (x : ∀ i, X i) :
    prefixDiracMeasure n τ x =
      Measure.infinitePi fun i ↦ if h : i < n then τ ⟨i, h⟩ else Measure.dirac (x i) :=
  rfl

/-- Splicing prefix probability measures with tail Dirac masses yields a probability measure. -/
instance instIsProbabilityMeasurePrefixDiracMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (n : ℕ) (τ : ∀ i : Fin n, Measure (X i)) [∀ i, IsProbabilityMeasure (τ i)] (x : ∀ i, X i) :
    IsProbabilityMeasure (prefixDiracMeasure n τ x) := by
  have hprob : ∀ i, IsProbabilityMeasure (if h : i < n then τ ⟨i, h⟩ else Measure.dirac (x i)) :=
    fun i ↦ by split_ifs <;> infer_instance
  rw [prefixDiracMeasure_def]
  infer_instance

/-- At prefix length `0`, `ProbabilityTheory.prefixDiracMeasure` reduces to `Measure.dirac x`. -/
@[simp]
theorem prefixDiracMeasure_zero {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (τ : ∀ i : Fin 0, Measure (X i)) (x : ∀ i, X i) :
    prefixDiracMeasure 0 τ x = Measure.dirac x := by
  rw [prefixDiracMeasure_def]
  have hfun : (fun i ↦ if h : i < 0 then τ ⟨i, h⟩ else Measure.dirac (x i)) =
      fun i ↦ Measure.dirac (x i) := by
    funext i
    split_ifs with h
    · exact absurd h (Nat.not_lt_zero i)
    · rfl
  rw [hfun, Measure.infinitePi_dirac]

/-- Every `prefixDiracMeasure` built from prefix probability measures lies in `productProbMeasures`.
-/
theorem prefixDiracMeasure_mem_productProbMeasures {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (n : ℕ) (τ : ∀ i : Fin n, Measure (X i)) [∀ i, IsProbabilityMeasure (τ i)] (x : ∀ i, X i) :
    prefixDiracMeasure n τ x ∈ productProbMeasures X := by
  refine ⟨fun i ↦ if h : i < n then τ ⟨i, h⟩ else Measure.dirac (x i), fun i ↦ ?_, rfl⟩
  dsimp only
  split_ifs <;> infer_instance

/-- The spliced product measure
$\sigma_0 \otimes \cdots \otimes \sigma_{n-1} \otimes \delta_{x_n} \otimes \cdots$
using the ambient family `σ` on coordinates `i < n` and point masses at `x i` on `i ≥ n`. -/
noncomputable def strongPrefixMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (n : ℕ) (σ : ∀ i, Measure (X i)) (x : ∀ i, X i) : Measure (∀ i, X i) :=
  Measure.infinitePi fun i ↦ if i < n then σ i else Measure.dirac (x i)

/-- Definitional unfolding of `ProbabilityTheory.strongPrefixMeasure`. -/
theorem strongPrefixMeasure_def {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (n : ℕ) (σ : ∀ i, Measure (X i)) (x : ∀ i, X i) :
    strongPrefixMeasure n σ x =
      Measure.infinitePi fun i ↦ if i < n then σ i else Measure.dirac (x i) :=
  rfl

/-- `ProbabilityTheory.strongPrefixMeasure` is `ProbabilityTheory.prefixDiracMeasure` applied to
the length-`n` prefix of `σ`. -/
theorem strongPrefixMeasure_eq_prefixDiracMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (n : ℕ) (σ : ∀ i, Measure (X i)) (x : ∀ i, X i) :
    strongPrefixMeasure n σ x = prefixDiracMeasure n (fun i : Fin n ↦ σ i) x := by
  rw [strongPrefixMeasure_def, prefixDiracMeasure_def]
  exact congrArg Measure.infinitePi (funext fun i ↦ by by_cases hi : i < n <;> simp [hi])

/-- Splicing a prefix of a product probability family with tail Dirac masses yields a probability
measure. -/
instance instIsProbabilityMeasureStrongPrefixMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (n : ℕ) (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)] (x : ∀ i, X i) :
    IsProbabilityMeasure (strongPrefixMeasure n σ x) := by
  rw [strongPrefixMeasure_eq_prefixDiracMeasure]
  infer_instance

/-- At prefix length `0`, `ProbabilityTheory.strongPrefixMeasure` reduces to `Measure.dirac x`. -/
@[simp]
theorem strongPrefixMeasure_zero {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (σ : ∀ i, Measure (X i)) (x : ∀ i, X i) :
    strongPrefixMeasure 0 σ x = Measure.dirac x := by
  rw [strongPrefixMeasure_eq_prefixDiracMeasure, prefixDiracMeasure_zero]

/-- Every `strongPrefixMeasure` built from a probability family lies in `productProbMeasures`. -/
theorem strongPrefixMeasure_mem_productProbMeasures {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (n : ℕ) (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)] (x : ∀ i, X i) :
    strongPrefixMeasure n σ x ∈ productProbMeasures X := by
  rw [strongPrefixMeasure_eq_prefixDiracMeasure]
  exact prefixDiracMeasure_mem_productProbMeasures n (fun i : Fin n ↦ σ i) x

/-- The single-coordinate spliced measure replacing coordinate `k` of `Measure.dirac x` by `μk`
and keeping point masses `Measure.dirac (x i)` on all coordinates `i ≠ k`. -/
noncomputable def singleCoordMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (k : ℕ) (μk : Measure (X k)) (x : ∀ i, X i) : Measure (∀ i, X i) :=
  Measure.infinitePi (Function.update (fun i ↦ Measure.dirac (x i)) k μk)

/-- Definitional unfolding of `ProbabilityTheory.singleCoordMeasure`. -/
theorem singleCoordMeasure_def {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (k : ℕ) (μk : Measure (X k)) (x : ∀ i, X i) :
    singleCoordMeasure k μk x =
      Measure.infinitePi (Function.update (fun i ↦ Measure.dirac (x i)) k μk) :=
  rfl

/-- Replacing one coordinate of a point mass by a probability measure yields a probability measure.
-/
instance instIsProbabilityMeasureSingleCoordMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (k : ℕ) (μk : Measure (X k)) [IsProbabilityMeasure μk] (x : ∀ i, X i) :
    IsProbabilityMeasure (singleCoordMeasure k μk x) := by
  have hprob : ∀ i, IsProbabilityMeasure
      (Function.update (fun i ↦ Measure.dirac (x i)) k μk i) := by
    intro i
    by_cases hik : i = k
    · subst hik; simpa using ‹IsProbabilityMeasure μk›
    · rw [Function.update_of_ne hik]; infer_instance
  rw [singleCoordMeasure_def]
  infer_instance

/-- Realizing `ProbabilityTheory.singleCoordMeasure` as a `prefixDiracMeasure` of length `k + 1`.
-/
theorem singleCoordMeasure_eq_prefixDiracMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (k : ℕ) (μk : Measure (X k)) (x : ∀ i, X i) :
    singleCoordMeasure k μk x =
      prefixDiracMeasure (k + 1)
        (fun j : Fin (k + 1) ↦ if h : j.1 = k then h.symm ▸ μk else Measure.dirac (x j.1)) x := by
  rw [singleCoordMeasure_def, prefixDiracMeasure_def]
  congr 1
  funext i
  by_cases hik : i = k
  · subst hik
    simp [Function.update_self]
  · rw [Function.update_of_ne hik]
    by_cases hlt : i < k + 1 <;> simp [hlt, hik]

/-- Evaluating `ProbabilityTheory.singleCoordMeasure` on a Dirac measure `Measure.dirac u` gives
`Measure.dirac (Function.update x k u)`. -/
@[simp]
theorem singleCoordMeasure_dirac {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (k : ℕ) (u : X k) (x : ∀ i, X i) :
    singleCoordMeasure k (Measure.dirac u) x = Measure.dirac (Function.update x k u) := by
  rw [singleCoordMeasure_def, ← Measure.infinitePi_dirac (Function.update x k u)]
  congr 1
  funext i
  by_cases hik : i = k
  · subst hik; simp
  · rw [Function.update_of_ne hik, Function.update_of_ne hik]

/-- Pushing forward a probability measure `μk` along the single-coordinate update map
`u ↦ Function.update x k u` produces `ProbabilityTheory.singleCoordMeasure k μk x`. -/
theorem map_update_eq_singleCoordMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (k : ℕ) (μk : Measure (X k)) [IsProbabilityMeasure μk] (x : ∀ i, X i) :
    μk.map (fun u ↦ Function.update x k u) = singleCoordMeasure k μk x := by
  have hprob : ∀ i, IsProbabilityMeasure
      (Function.update (fun i ↦ Measure.dirac (x i)) k μk i) := by
    intro i
    by_cases hik : i = k
    · subst hik; simpa using ‹IsProbabilityMeasure μk›
    · rw [Function.update_of_ne hik]; infer_instance
  rw [singleCoordMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_update x) (.pi s.countable_toSet fun _ _ ↦ ht _)]
  classical
  by_cases hother : ∀ i ∈ s, i ≠ k → x i ∈ t i
  · by_cases hks : k ∈ s
    · have hpre : (fun u ↦ Function.update x k u) ⁻¹' (Set.pi s t) = t k := by
        ext u
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
        refine ⟨fun h ↦ ?_, fun hu i hi ↦ ?_⟩
        · simpa using h k hks
        · by_cases hik : i = k
          · subst hik; simpa using hu
          · rw [Function.update_of_ne hik]; exact hother i hi hik
      rw [hpre, ← Finset.mul_prod_erase s _ hks, Function.update_self]
      have hprod : ∏ i ∈ s.erase k,
          Function.update (fun j ↦ Measure.dirac (x j)) k μk i (t i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
        rw [Function.update_of_ne hne, Measure.dirac_apply' _ (ht i),
          Set.indicator_of_mem (hother i his hne), Pi.one_apply]
      rw [hprod, mul_one]
    · have hpre : (fun u ↦ Function.update x k u) ⁻¹' (Set.pi s t) = Set.univ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, iff_true]
        intro i hi
        have hik : i ≠ k := fun h ↦ hks (h ▸ hi)
        rw [Function.update_of_ne hik]
        exact hother i hi hik
      rw [hpre, measure_univ]
      refine (Finset.prod_eq_one fun i hi ↦ ?_).symm
      have hik : i ≠ k := fun h ↦ hks (h ▸ hi)
      rw [Function.update_of_ne hik, Measure.dirac_apply' _ (ht i),
        Set.indicator_of_mem (hother i hi hik), Pi.one_apply]
  · push Not at hother
    obtain ⟨i₀, hi₀s, hi₀ne, hi₀_not⟩ := hother
    have hpre : (fun u ↦ Function.update x k u) ⁻¹' (Set.pi s t) = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
      intro h
      have hmem := h i₀ hi₀s
      rw [Function.update_of_ne hi₀ne] at hmem
      exact hi₀_not hmem
    rw [hpre, measure_empty]
    refine (Finset.prod_eq_zero hi₀s ?_).symm
    rw [Function.update_of_ne hi₀ne, Measure.dirac_apply' _ (ht i₀),
      Set.indicator_of_notMem hi₀_not]

/-- Expectation against `ProbabilityTheory.singleCoordMeasure` expressed as a single-coordinate
integral over `μk` for any strongly a.e.-measurable vector-valued integrand. -/
theorem integral_singleCoordMeasure_of_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (k : ℕ)
    (μk : Measure (X k)) [IsProbabilityMeasure μk] (x : ∀ i, X i) {f : (∀ i, X i) → E}
    (hf : AEStronglyMeasurable f (singleCoordMeasure k μk x)) :
    ∫ y, f y ∂(singleCoordMeasure k μk x) = ∫ u, f (Function.update x k u) ∂μk := by
  rw [← map_update_eq_singleCoordMeasure k μk x] at hf ⊢
  exact MeasureTheory.integral_map (measurable_update x).aemeasurable hf

/-- Expectation against `ProbabilityTheory.singleCoordMeasure` expressed as a single-coordinate
integral over `μk` for any measurable real observable. -/
theorem integral_singleCoordMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (k : ℕ) (μk : Measure (X k)) [IsProbabilityMeasure μk] (x : ∀ i, X i)
    {f : (∀ i, X i) → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(singleCoordMeasure k μk x) = ∫ u, f (Function.update x k u) ∂μk :=
  integral_singleCoordMeasure_of_aestronglyMeasurable k μk x hf.aestronglyMeasurable

end ProductAndSplicedMeasures

/-! ### Weak and strong $\varepsilon$-approximation predicates and sets -/

section ApproximationDefs

/-- A point `x : ∀ i, X i` admits a weak $\varepsilon$-approximation of `σ` for `f` if there exist
`n : ℕ` and prefix probability measures `τ : ∀ i : Fin n, Measure (X i)` such that
`|(∫ y, f y ∂prefixDiracMeasure n τ x) - (∫ y, f y ∂Measure.infinitePi σ)| ≤ ε`. -/
def IsWeakEpsApprox {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ε : ℝ) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : Prop :=
  ∃ (n : ℕ) (τ : ∀ i : Fin n, Measure (X i)),
    (∀ i, IsProbabilityMeasure (τ i)) ∧
      |∫ y, f y ∂(prefixDiracMeasure n τ x) - ∫ y, f y ∂(Measure.infinitePi σ)| ≤ ε

/-- Definitional unfolding of `ProbabilityTheory.IsWeakEpsApprox`. -/
theorem isWeakEpsApprox_def {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ε : ℝ) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    IsWeakEpsApprox ε σ f x ↔
      ∃ (n : ℕ) (τ : ∀ i : Fin n, Measure (X i)),
        (∀ i, IsProbabilityMeasure (τ i)) ∧
          |∫ y, f y ∂(prefixDiracMeasure n τ x) - ∫ y, f y ∂(Measure.infinitePi σ)| ≤ ε :=
  Iff.rfl

/-- The weak $\varepsilon$-approximation set $W_\varepsilon(\sigma, f)$ of all points `x` satisfying
`ProbabilityTheory.IsWeakEpsApprox ε σ f x`. -/
def weakApproxSet {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ε : ℝ) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) : Set (∀ i, X i) :=
  {x | IsWeakEpsApprox ε σ f x}

/-- Definitional unfolding of `ProbabilityTheory.weakApproxSet`. -/
theorem weakApproxSet_def {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ε : ℝ) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) :
    weakApproxSet ε σ f = {x | IsWeakEpsApprox ε σ f x} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.weakApproxSet`. -/
@[simp, grind =]
theorem mem_weakApproxSet_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x : ∀ i, X i} :
    x ∈ weakApproxSet ε σ f ↔ IsWeakEpsApprox ε σ f x :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsWeakEpsApprox` at tolerance `ε = 0`. -/
theorem isWeakEpsApprox_zero_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x : ∀ i, X i} :
    IsWeakEpsApprox 0 σ f x ↔
      ∃ (n : ℕ) (τ : ∀ i : Fin n, Measure (X i)),
        (∀ i, IsProbabilityMeasure (τ i)) ∧
          ∫ y, f y ∂(prefixDiracMeasure n τ x) = ∫ y, f y ∂(Measure.infinitePi σ) := by
  simp only [isWeakEpsApprox_def, abs_nonpos_iff, sub_eq_zero]

/-- Characterization of `ProbabilityTheory.IsWeakEpsApprox` quantifying over `ProbabilityMeasure`
tuples. -/
theorem isWeakEpsApprox_iff_probabilityMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x : ∀ i, X i} :
    IsWeakEpsApprox ε σ f x ↔
      ∃ (n : ℕ) (τ : ∀ i : Fin n, ProbabilityMeasure (X i)),
        |∫ y, f y ∂(prefixDiracMeasure n (fun i ↦ (τ i : Measure (X i))) x) -
          ∫ y, f y ∂(Measure.infinitePi σ)| ≤ ε := by
  constructor
  · rintro ⟨n, τ, hτ, hle⟩
    exact ⟨n, fun i ↦ ⟨τ i, hτ i⟩, hle⟩
  · rintro ⟨n, τ, hle⟩
    exact ⟨n, fun i ↦ (τ i : Measure (X i)), fun i ↦ (τ i).prop, hle⟩

/-- Characterization of `ProbabilityTheory.IsWeakEpsApprox` in terms of product probability
measures that agree with `Measure.dirac (x i)` on all but finitely many coordinates `i`. -/
theorem isWeakEpsApprox_iff_cofinite_dirac {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x : ∀ i, X i} :
    IsWeakEpsApprox ε σ f x ↔
      ∃ τ : ∀ i : ℕ, Measure (X i),
        (∀ i, IsProbabilityMeasure (τ i)) ∧
          {i : ℕ | τ i ≠ Measure.dirac (x i)}.Finite ∧
          |∫ y, f y ∂(Measure.infinitePi τ) - ∫ y, f y ∂(Measure.infinitePi σ)| ≤ ε := by
  classical
  constructor
  · rintro ⟨n, τ, hτ, hle⟩
    refine ⟨fun i ↦ if h : i < n then τ ⟨i, h⟩ else Measure.dirac (x i), fun i ↦ ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact hτ ⟨i, h⟩
      · infer_instance
    · refine (Set.finite_lt_nat n).subset fun i hi ↦ ?_
      by_contra hnot
      have hlt : ¬ i < n := hnot
      have heq : (if h : i < n then τ ⟨i, h⟩ else Measure.dirac (x i)) = Measure.dirac (x i) := by
        simp [hlt]
      exact hi heq
    · simpa only [prefixDiracMeasure_def] using hle
  · rintro ⟨τ, hτ, hfin, hle⟩
    let F : Finset ℕ := hfin.toFinset
    let n : ℕ := F.sup id + 1
    refine ⟨n, fun j ↦ τ j, fun j ↦ hτ j, ?_⟩
    have heq : prefixDiracMeasure n (fun j : Fin n ↦ τ j) x = Measure.infinitePi τ := by
      rw [prefixDiracMeasure_def]
      congr 1
      funext i
      by_cases hi : i < n
      · split_ifs
        rfl
      · have hnot : ¬ i ∈ {j : ℕ | τ j ≠ Measure.dirac (x j)} := fun hmem ↦ by
          have hiF : i ∈ F := hfin.mem_toFinset.mpr hmem
          exact hi (Nat.lt_succ_of_le (Finset.le_sup (f := id) hiF))
        have heq_i : τ i = Measure.dirac (x i) := not_not.mp hnot
        split_ifs
        exact heq_i.symm
    rwa [heq]

/-- A single-coordinate $\varepsilon$-approximation via `ProbabilityTheory.singleCoordMeasure`
yields `ProbabilityTheory.IsWeakEpsApprox`. -/
theorem isWeakEpsApprox_of_singleCoordMeasure {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x : ∀ i, X i}
    {k : ℕ} {μk : Measure (X k)} [IsProbabilityMeasure μk]
    (hle : |∫ y, f y ∂(singleCoordMeasure k μk x) - ∫ y, f y ∂(Measure.infinitePi σ)| ≤ ε) :
    IsWeakEpsApprox ε σ f x := by
  refine ⟨k + 1, fun j : Fin (k + 1) ↦ if h : j.1 = k then h.symm ▸ μk else Measure.dirac (x j.1),
    fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · have hinst : ∀ (m : ℕ) (hm : k = m), IsProbabilityMeasure (hm ▸ μk) := by
        rintro m rfl; infer_instance
      exact hinst j.1 h.symm
    · infer_instance
  · rwa [← singleCoordMeasure_eq_prefixDiracMeasure]

/-- Weak $\varepsilon$-approximation is invariant under changing finitely many coordinates
of `x`. -/
theorem IsWeakEpsApprox.of_eq_from {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x y : ∀ i, X i}
    (hx : IsWeakEpsApprox ε σ f x) {N : ℕ} (hxy : ∀ i, N ≤ i → x i = y i) :
    IsWeakEpsApprox ε σ f y := by
  rw [isWeakEpsApprox_iff_cofinite_dirac] at hx ⊢
  obtain ⟨τ, hτ, hfin, hle⟩ := hx
  refine ⟨τ, hτ, ?_, hle⟩
  refine (hfin.union (Set.finite_lt_nat N)).subset fun i hi ↦ ?_
  by_cases hiN : i < N
  · exact Or.inr hiN
  · refine Or.inl ?_
    simpa only [Set.mem_ofPred_eq, hxy i (not_lt.mp hiN)] using hi

/-- Equivalence form of finite-prefix coordinate invariance for `IsWeakEpsApprox`. -/
theorem isWeakEpsApprox_iff_of_eq_from {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x y : ∀ i, X i}
    {N : ℕ} (hxy : ∀ i, N ≤ i → x i = y i) :
    IsWeakEpsApprox ε σ f x ↔ IsWeakEpsApprox ε σ f y :=
  ⟨fun hx ↦ hx.of_eq_from hxy, fun hy ↦ hy.of_eq_from fun i hi ↦ (hxy i hi).symm⟩

/-- Changing a single coordinate `k` of `x` preserves `ProbabilityTheory.IsWeakEpsApprox`. -/
theorem IsWeakEpsApprox.of_update {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x : ∀ i, X i}
    (hx : IsWeakEpsApprox ε σ f x) (k : ℕ) (u : X k) :
    IsWeakEpsApprox ε σ f (Function.update x k u) :=
  hx.of_eq_from (N := k + 1) fun i hi ↦ by
    rw [Function.update_of_ne (Nat.ne_of_gt hi)]

/-- Changing a single coordinate `k` of `x` preserves `ProbabilityTheory.IsWeakEpsApprox` as an
equivalence. -/
theorem isWeakEpsApprox_update_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x : ∀ i, X i}
    (k : ℕ) (u : X k) :
    IsWeakEpsApprox ε σ f (Function.update x k u) ↔ IsWeakEpsApprox ε σ f x :=
  isWeakEpsApprox_iff_of_eq_from (N := k + 1) fun _ hi ↦
    Function.update_of_ne (Nat.ne_of_gt hi) u x

/-- Monotonicity of `ProbabilityTheory.IsWeakEpsApprox` in the tolerance `ε`. -/
theorem IsWeakEpsApprox.mono {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ}
    {x : ∀ i, X i} (hx : IsWeakEpsApprox ε₁ σ f x) :
    IsWeakEpsApprox ε₂ σ f x := by
  obtain ⟨n, τ, hτ, hle⟩ := hx
  exact ⟨n, τ, hτ, hle.trans hε⟩

/-- Monotonicity of `ProbabilityTheory.weakApproxSet` in the tolerance `ε`. -/
theorem weakApproxSet_mono {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) :
    weakApproxSet ε₁ σ f ⊆ weakApproxSet ε₂ σ f :=
  fun _ hx ↦ hx.mono hε

/-- A point `x : ∀ i, X i` admits a strong $\varepsilon$-approximation of `σ` for `f` if there
exists `n : ℕ` such that
`|(∫ y, f y ∂strongPrefixMeasure n σ x) - (∫ y, f y ∂Measure.infinitePi σ)| ≤ ε`. -/
def IsStrongEpsApprox {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ε : ℝ) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : Prop :=
  ∃ n : ℕ, |∫ y, f y ∂(strongPrefixMeasure n σ x) - ∫ y, f y ∂(Measure.infinitePi σ)| ≤ ε

/-- Definitional unfolding of `ProbabilityTheory.IsStrongEpsApprox`. -/
theorem isStrongEpsApprox_def {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ε : ℝ) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    IsStrongEpsApprox ε σ f x ↔
      ∃ n : ℕ, |∫ y, f y ∂(strongPrefixMeasure n σ x) - ∫ y, f y ∂(Measure.infinitePi σ)| ≤ ε :=
  Iff.rfl

/-- The strong $\varepsilon$-approximation set $S_\varepsilon(\sigma, f)$ of all points `x`
satisfying `ProbabilityTheory.IsStrongEpsApprox ε σ f x`. -/
def strongApproxSet {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ε : ℝ) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) : Set (∀ i, X i) :=
  {x | IsStrongEpsApprox ε σ f x}

/-- Definitional unfolding of `ProbabilityTheory.strongApproxSet`. -/
theorem strongApproxSet_def {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ε : ℝ) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) :
    strongApproxSet ε σ f = {x | IsStrongEpsApprox ε σ f x} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.strongApproxSet`. -/
@[simp, grind =]
theorem mem_strongApproxSet_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x : ∀ i, X i} :
    x ∈ strongApproxSet ε σ f ↔ IsStrongEpsApprox ε σ f x :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsStrongEpsApprox` at tolerance `ε = 0`. -/
theorem isStrongEpsApprox_zero_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ} {x : ∀ i, X i} :
    IsStrongEpsApprox 0 σ f x ↔
      ∃ n : ℕ, ∫ y, f y ∂(strongPrefixMeasure n σ x) = ∫ y, f y ∂(Measure.infinitePi σ) := by
  simp only [isStrongEpsApprox_def, abs_nonpos_iff, sub_eq_zero]

/-- Monotonicity of `ProbabilityTheory.IsStrongEpsApprox` in the tolerance `ε`. -/
theorem IsStrongEpsApprox.mono {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {σ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ}
    {x : ∀ i, X i} (hx : IsStrongEpsApprox ε₁ σ f x) :
    IsStrongEpsApprox ε₂ σ f x := by
  obtain ⟨n, hle⟩ := hx
  exact ⟨n, hle.trans hε⟩

/-- Monotonicity of `ProbabilityTheory.strongApproxSet` in the tolerance `ε`. -/
theorem strongApproxSet_mono {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (σ : ∀ i, Measure (X i)) (f : (∀ i, X i) → ℝ) :
    strongApproxSet ε₁ σ f ⊆ strongApproxSet ε₂ σ f :=
  fun _ hx ↦ hx.mono hε

/-- Every strong $\varepsilon$-approximation point for a product probability family `σ` is also a
weak $\varepsilon$-approximation point. -/
theorem IsStrongEpsApprox.isWeakEpsApprox {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {ε : ℝ} {σ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (σ i)]
    {f : (∀ i, X i) → ℝ} {x : ∀ i, X i} (hx : IsStrongEpsApprox ε σ f x) :
    IsWeakEpsApprox ε σ f x := by
  obtain ⟨n, hle⟩ := hx
  refine ⟨n, fun i : Fin n ↦ σ i, fun i ↦ inferInstance, ?_⟩
  rwa [← strongPrefixMeasure_eq_prefixDiracMeasure]

/-- For every product probability family `σ`, the strong $\varepsilon$-approximation set is
contained in the weak $\varepsilon$-approximation set:
$S_\varepsilon(\sigma, f) \subseteq W_\varepsilon(\sigma, f)$. -/
theorem strongApproxSet_subset_weakApproxSet {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (ε : ℝ) (σ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (σ i)]
    (f : (∀ i, X i) → ℝ) :
    strongApproxSet ε σ f ⊆ weakApproxSet ε σ f :=
  fun _ hx ↦ hx.isWeakEpsApprox

end ApproximationDefs

/-! ### Measurability, analyticity, and universal measurability (Lemma 3) -/

section MeasurabilityAndAnalyticity

section MeasurableSpaces

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]

/-- As a function of `(x, τ)`, `ProbabilityTheory.prefixDiracMeasure n τ x` is measurable for the
product Giry $\sigma$-algebra. -/
@[fun_prop]
theorem measurable_prefixDiracMeasure (n : ℕ) :
    Measurable (fun p : (∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j)) ↦
      prefixDiracMeasure n (fun j ↦ (p.2 j : Measure (X j))) p.1) := by
  let g : ((∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j))) →
      ∀ i, ProbabilityMeasure (X i) :=
    fun p i ↦ if h : i < n then p.2 ⟨i, h⟩ else MeasureTheory.diracProba (p.1 i)
  have hg : Measurable g := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i < n
    · have hsub : (fun p : (∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j)) ↦ g p i) =
          fun p ↦ p.2 ⟨i, hi⟩ := funext fun p ↦ by
        dsimp only [g]
        split_ifs
        rfl
      rw [hsub]
      exact (measurable_pi_apply (⟨i, hi⟩ : Fin n)).comp measurable_snd
    · have hsub : (fun p : (∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j)) ↦ g p i) =
          fun p ↦ MeasureTheory.diracProba (p.1 i) := funext fun p ↦ by
        dsimp only [g]
        split_ifs
        rfl
      rw [hsub]
      exact MeasureTheory.measurable_diracProba.comp ((measurable_pi_apply i).comp measurable_fst)
  have hpi : Measurable (fun p : (∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j)) ↦
      Measure.infinitePi fun i ↦ (g p i : Measure (X i))) :=
    TauCeti.MeasureTheory.measurable_infinitePi.comp hg
  have heq : (fun p : (∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j)) ↦
      Measure.infinitePi fun i ↦ (g p i : Measure (X i))) =
      fun p ↦ prefixDiracMeasure n (fun j ↦ (p.2 j : Measure (X j))) p.1 := by
    funext p
    rw [prefixDiracMeasure_def]
    congr 1
    funext i
    dsimp only [g]
    split_ifs <;> rfl
  rwa [← heq]

/-- For every measurable observable `f : (∀ i, X i) → ℝ` and prefix length `n`, the spliced
expectation `(x, τ) ↦ ∫ y, f y ∂prefixDiracMeasure n τ x` is jointly measurable. -/
@[fun_prop]
theorem measurable_integral_prefixDiracMeasure (n : ℕ) {f : (∀ i, X i) → ℝ}
    (hf : Measurable f) :
    Measurable (fun p : (∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j)) ↦
      ∫ y, f y ∂(prefixDiracMeasure n (fun j ↦ (p.2 j : Measure (X j))) p.1)) := by
  let κ : ProbabilityTheory.Kernel
      ((∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j))) (∀ i, X i) :=
    { toFun := fun p ↦ prefixDiracMeasure n (fun j ↦ (p.2 j : Measure (X j))) p.1
      measurable' := measurable_prefixDiracMeasure n }
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- As a function of `x`, `ProbabilityTheory.strongPrefixMeasure n σ x` is measurable for the Giry
$\sigma$-algebra. -/
@[fun_prop]
theorem measurable_strongPrefixMeasure (n : ℕ) (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] :
    Measurable (fun x : ∀ i, X i ↦ strongPrefixMeasure n σ x) := by
  let g : (∀ i, X i) → ∀ i, ProbabilityMeasure (X i) :=
    fun x i ↦ if i < n then ⟨σ i, inferInstance⟩ else MeasureTheory.diracProba (x i)
  have hg : Measurable g := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i < n
    · have hsub : (fun x : ∀ i, X i ↦ g x i) = fun _ ↦ ⟨σ i, inferInstance⟩ :=
        funext fun _ ↦ Subtype.ext (by simp only [g, hi, ↓reduceIte])
      rw [hsub]
      exact measurable_const
    · have hsub : (fun x : ∀ i, X i ↦ g x i) = fun x ↦ MeasureTheory.diracProba (x i) :=
        funext fun x ↦ by simp [g, hi]
      rw [hsub]
      exact MeasureTheory.measurable_diracProba.comp (measurable_pi_apply i)
  have hpi : Measurable (fun x : ∀ i, X i ↦
      Measure.infinitePi fun i ↦ (g x i : Measure (X i))) :=
    TauCeti.MeasureTheory.measurable_infinitePi.comp hg
  have heq : (fun x : ∀ i, X i ↦ Measure.infinitePi fun i ↦ (g x i : Measure (X i))) =
      fun x ↦ strongPrefixMeasure n σ x := by
    funext x
    rw [strongPrefixMeasure_def]
    congr 1
    funext i
    by_cases hi : i < n <;> simp [g, hi, MeasureTheory.diracProba]
  rwa [← heq]

/-- For every product probability family `σ` and measurable observable `f : (∀ i, X i) → ℝ`, the
strong-prefix expectation `x ↦ ∫ y, f y ∂strongPrefixMeasure n σ x` is measurable. -/
@[fun_prop]
theorem measurable_integral_strongPrefixMeasure (n : ℕ) (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf : Measurable f) :
    Measurable (fun x : ∀ i, X i ↦ ∫ y, f y ∂(strongPrefixMeasure n σ x)) := by
  let κ : ProbabilityTheory.Kernel (∀ i, X i) (∀ i, X i) :=
    { toFun := fun x ↦ strongPrefixMeasure n σ x
      measurable' := measurable_strongPrefixMeasure n σ }
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- For any `ε : ℝ`, product probability family `σ`, and measurable real observable `f`, the strong
$\varepsilon$-approximation set `strongApproxSet ε σ f` is measurable. -/
theorem measurableSet_strongApproxSet (ε : ℝ) (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf : Measurable f) :
    MeasurableSet (strongApproxSet ε σ f) := by
  have heq : strongApproxSet ε σ f = ⋃ n : ℕ,
      {x | |∫ y, f y ∂(strongPrefixMeasure n σ x) - ∫ y, f y ∂(Measure.infinitePi σ)| ≤ ε} := by
    ext x
    simp [mem_strongApproxSet_iff, isStrongEpsApprox_def]
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hm : Measurable (fun x : ∀ i, X i ↦
      |∫ y, f y ∂(strongPrefixMeasure n σ x) - ∫ y, f y ∂(Measure.infinitePi σ)|) :=
    continuous_abs.measurable.comp ((measurable_integral_strongPrefixMeasure n σ hf).sub_const _)
  exact measurableSet_Iic.preimage hm

/-- Every strong $\varepsilon$-approximation set `strongApproxSet ε σ f` of a measurable observable
is universally measurable. -/
theorem universallyMeasurableSet_strongApproxSet (ε : ℝ) (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf : Measurable f) :
    UniversallyMeasurableSet (strongApproxSet ε σ f) :=
  (measurableSet_strongApproxSet ε σ hf).universallyMeasurableSet

/-- Every strong $\varepsilon$-approximation set `strongApproxSet ε σ f` of a measurable observable
is `Measure.infinitePi σ`-null measurable. -/
theorem nullMeasurableSet_strongApproxSet (ε : ℝ) (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf : Measurable f) :
    NullMeasurableSet (strongApproxSet ε σ f) (Measure.infinitePi σ) :=
  (measurableSet_strongApproxSet ε σ hf).nullMeasurableSet

end MeasurableSpaces

section PolishSpaces

variable {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- On a countable product of Polish Borel spaces, for any `ε : ℝ`, coordinate measure family `σ`,
and Borel measurable real observable `f`, the weak $\varepsilon$-approximation set
`weakApproxSet ε σ f` is analytic. -/
theorem analyticSet_weakApproxSet (ε : ℝ) (σ : ∀ i, Measure (X i))
    {f : (∀ i, X i) → ℝ} (hf : Measurable f) :
    AnalyticSet (weakApproxSet ε σ f) := by
  let B : ∀ n : ℕ, Set ((∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j))) :=
    fun n ↦ {p | |∫ y, f y ∂(prefixDiracMeasure n (fun j ↦ (p.2 j : Measure (X j))) p.1) -
      ∫ y, f y ∂(Measure.infinitePi σ)| ≤ ε}
  have heq : weakApproxSet ε σ f = ⋃ n : ℕ, Prod.fst '' B n := by
    ext x
    simp only [mem_weakApproxSet_iff, isWeakEpsApprox_iff_probabilityMeasure, Set.mem_iUnion,
      Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, B, Set.mem_ofPred_eq]
  rw [heq]
  refine AnalyticSet.iUnion fun n ↦ ?_
  have hB_meas : MeasurableSet (B n) := by
    have hm : Measurable (fun p : (∀ i, X i) × (∀ j : Fin n, ProbabilityMeasure (X j)) ↦
        |∫ y, f y ∂(prefixDiracMeasure n (fun j ↦ (p.2 j : Measure (X j))) p.1) -
          ∫ y, f y ∂(Measure.infinitePi σ)|) :=
      continuous_abs.measurable.comp ((measurable_integral_prefixDiracMeasure n hf).sub_const _)
    exact measurableSet_Iic.preimage hm
  have hprob_polish : ∀ j : Fin n, PolishSpace (ProbabilityMeasure (X j)) := fun j ↦ inferInstance
  have hprob_borel : ∀ j : Fin n, BorelSpace (ProbabilityMeasure (X j)) := fun j ↦ inferInstance
  have hpi_polish : PolishSpace (∀ j : Fin n, ProbabilityMeasure (X j)) := inferInstance
  have hpi_borel : BorelSpace (∀ j : Fin n, ProbabilityMeasure (X j)) := inferInstance
  have hdom_polish : PolishSpace (∀ i, X i) := inferInstance
  have hdom_borel : BorelSpace (∀ i, X i) := inferInstance
  exact hB_meas.analyticSet.image_of_continuous continuous_fst

/-- By Lusin's universal measurability theorem, on a countable product of Polish Borel spaces the
weak $\varepsilon$-approximation set `weakApproxSet ε σ f` of any Borel measurable observable is
universally measurable. -/
theorem universallyMeasurableSet_weakApproxSet (ε : ℝ) (σ : ∀ i, Measure (X i))
    {f : (∀ i, X i) → ℝ} (hf : Measurable f) :
    UniversallyMeasurableSet (weakApproxSet ε σ f) :=
  (analyticSet_weakApproxSet ε σ hf).universallyMeasurableSet

/-- On a countable product of Polish Borel spaces, for any product probability family `σ` and Borel
measurable observable `f`, `weakApproxSet ε σ f` is `Measure.infinitePi σ`-null measurable. -/
theorem nullMeasurableSet_weakApproxSet (ε : ℝ) (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] {f : (∀ i, X i) → ℝ} (hf : Measurable f) :
    NullMeasurableSet (weakApproxSet ε σ f) (Measure.infinitePi σ) :=
  (universallyMeasurableSet_weakApproxSet ε σ hf).nullMeasurableSet (Measure.infinitePi σ)

end PolishSpaces

end MeasurabilityAndAnalyticity

/-! ### Non-vacuity and strict separation witnesses -/

section SeparationWitnesses

/-- Fair Bernoulli coin measure $\frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ on every coordinate of `ℕ → Bool`. -/
noncomputable def boolFairCoins : ℕ → Measure Bool :=
  fun _ ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Each coordinate of `ProbabilityTheory.boolFairCoins` is a probability measure. -/
instance instIsProbabilityMeasureBoolFairCoins (i : ℕ) :
    IsProbabilityMeasure (boolFairCoins i) := by
  refine ⟨?_⟩
  simp only [boolFairCoins, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma boolFairCoins_apply_singleton (i : ℕ) (b : Bool) :
    boolFairCoins i {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [boolFairCoins]

/-- The tail event of sequences in `ℕ → Bool` that are eventually constantly `b`. -/
def evConstBoolSet (b : Bool) : Set (ℕ → Bool) :=
  {y | ∀ᶠ i in atTop, y i = b}

private lemma evConstBoolSet_eq (b : Bool) :
    evConstBoolSet b = ⋃ N : ℕ, ⋂ i ≥ N, {y : ℕ → Bool | y i = b} := by
  ext y
  simp [evConstBoolSet, Filter.eventually_atTop]

private lemma measurableSet_evConstBoolSet (b : Bool) : MeasurableSet (evConstBoolSet b) := by
  rw [evConstBoolSet_eq]
  refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (measurableSet_singleton b).preimage (measurable_pi_apply i)

private lemma infinitePi_boolFairCoins_evConstBoolSet (b : Bool) :
    Measure.infinitePi boolFairCoins (evConstBoolSet b) = 0 := by
  rw [evConstBoolSet_eq, measure_iUnion_null_iff]
  intro N
  have hle : Measure.infinitePi boolFairCoins (⋂ i ≥ N, {y : ℕ → Bool | y i = b}) ≤ 0 := by
    have htend : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    refine ge_of_tendsto htend ?_
    refine Filter.Eventually.of_forall fun m ↦ ?_
    have hsub : (⋂ i ≥ N, {y : ℕ → Bool | y i = b}) ⊆
        (Finset.Ico N (N + m) : Set ℕ).pi (fun _ ↦ {b}) := by
      intro y hy i hi
      simp only [Finset.mem_coe, Finset.mem_Ico] at hi
      exact (Set.mem_iInter.mp hy i) |> fun h ↦ Set.mem_iInter.mp h hi.1
    calc
      Measure.infinitePi boolFairCoins (⋂ i ≥ N, {y : ℕ → Bool | y i = b})
          ≤ Measure.infinitePi boolFairCoins ((Finset.Ico N (N + m) : Set ℕ).pi fun _ ↦ {b}) :=
            measure_mono hsub
      _ = ∏ i ∈ Finset.Ico N (N + m), boolFairCoins i {b} :=
            Measure.infinitePi_pi boolFairCoins fun _ _ ↦ measurableSet_singleton b
      _ = (1 / 2 : ℝ≥0∞) ^ m := by
            simp [boolFairCoins_apply_singleton, Nat.card_Ico]
  exact nonpos_iff_eq_zero.mp hle

/-- Bounded Borel measurable test observable on `ℕ → Bool` separating the zero-measure tail
events `{∀ᶠ i, y i = false}` and `{∀ᶠ i, y i = true}` while depending nontrivially on `y 0`. -/
noncomputable def boolApproxTestFn : (ℕ → Bool) → ℝ :=
  ({y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ))) -
    (evConstBoolSet false).indicator (fun _ ↦ (1 / 2 : ℝ)) +
    (evConstBoolSet true).indicator (fun _ ↦ (2 : ℝ))

/-- `ProbabilityTheory.boolApproxTestFn` is Borel measurable. -/
theorem measurable_boolApproxTestFn : Measurable boolApproxTestFn := by
  have h0 : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  exact ((measurable_const.indicator h0).sub
    (measurable_const.indicator (measurableSet_evConstBoolSet false))).add
    (measurable_const.indicator (measurableSet_evConstBoolSet true))

/-- `ProbabilityTheory.boolApproxTestFn` has bounded range. -/
theorem isBounded_range_boolApproxTestFn :
    Bornology.IsBounded (Set.range boolApproxTestFn) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨4, ?_⟩
  rintro _ ⟨y, rfl⟩
  dsimp only [boolApproxTestFn, Pi.add_apply, Pi.sub_apply]
  have h1 : ‖({y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ)) y)‖ ≤ 1 := by
    by_cases hy : y 0 = true <;> simp [hy]
  have h2 : ‖((evConstBoolSet false).indicator (fun _ ↦ (1 / 2 : ℝ)) y)‖ ≤ 1 := by
    by_cases hy : y ∈ evConstBoolSet false <;> norm_num [hy]
  have h3 : ‖((evConstBoolSet true).indicator (fun _ ↦ (2 : ℝ)) y)‖ ≤ 2 := by
    by_cases hy : y ∈ evConstBoolSet true <;> norm_num [hy]
  calc
    ‖({y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ)) y) -
        (evConstBoolSet false).indicator (fun _ ↦ (1 / 2 : ℝ)) y +
        (evConstBoolSet true).indicator (fun _ ↦ (2 : ℝ)) y‖
      ≤ ‖({y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ)) y) -
          (evConstBoolSet false).indicator (fun _ ↦ (1 / 2 : ℝ)) y‖ +
          ‖(evConstBoolSet true).indicator (fun _ ↦ (2 : ℝ)) y‖ := norm_add_le _ _
    _ ≤ (‖({y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ)) y)‖ +
          ‖(evConstBoolSet false).indicator (fun _ ↦ (1 / 2 : ℝ)) y‖) +
          ‖(evConstBoolSet true).indicator (fun _ ↦ (2 : ℝ)) y‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (1 + 1) + 2 := by gcongr
    _ = 4 := by norm_num

private lemma boolApproxTestFn_ae_infinitePi :
    boolApproxTestFn =ᵐ[Measure.infinitePi boolFairCoins]
      ({y : ℕ → Bool | y 0 = true}.indicator fun _ ↦ (1 : ℝ)) := by
  have hnullF : ∀ᵐ y ∂(Measure.infinitePi boolFairCoins), y ∉ evConstBoolSet false :=
    ae_iff.mpr (by simpa using infinitePi_boolFairCoins_evConstBoolSet false)
  have hnullT : ∀ᵐ y ∂(Measure.infinitePi boolFairCoins), y ∉ evConstBoolSet true :=
    ae_iff.mpr (by simpa using infinitePi_boolFairCoins_evConstBoolSet true)
  filter_upwards [hnullF, hnullT] with y hyF hyT
  simp only [boolApproxTestFn, Pi.add_apply, Pi.sub_apply, Set.indicator_of_notMem hyF,
    Set.indicator_of_notMem hyT, sub_zero, add_zero]

private lemma integral_coordZero_true_infinitePi (μ : ℕ → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∫ y, ({y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ)) y) ∂(Measure.infinitePi μ) =
      (μ 0).real {true} := by
  have h0 : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  rw [integral_indicator h0, setIntegral_const, smul_eq_mul, mul_one]
  have hpre : {y : ℕ → Bool | y 0 = true} =
      Function.eval (β := fun _ : ℕ ↦ Bool) 0 ⁻¹' {true} := rfl
  rw [hpre, Measure.real_def,
    ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) 0)
      (measurableSet_singleton true),
    Measure.infinitePi_map_eval]
  rfl

/-- Under `Measure.infinitePi boolFairCoins`, `boolApproxTestFn` has expectation `1 / 2`. -/
theorem integral_boolApproxTestFn_infinitePi :
    ∫ y, boolApproxTestFn y ∂(Measure.infinitePi boolFairCoins) = 1 / 2 := by
  rw [integral_congr_ae boolApproxTestFn_ae_infinitePi, integral_coordZero_true_infinitePi]
  simp [Measure.real, boolFairCoins_apply_singleton]

/-- The alternating Boolean sequence `true, false, true, false, ...`. -/
def boolAltSeq : ℕ → Bool := fun i ↦ decide (Even i)

private lemma boolAltSeq_not_mem_evConst_after_prefix (n : ℕ) (b : Bool) (y : ℕ → Bool)
    (hy : ∀ i, n ≤ i → y i = boolAltSeq i) :
    y ∉ evConstBoolSet b := by
  intro hmem
  rw [evConstBoolSet, Set.mem_ofPred_eq, Filter.eventually_atTop] at hmem
  obtain ⟨N, hN⟩ := hmem
  let k : ℕ := max n N
  have hk_even : y (2 * k) = true := by
    rw [hy (2 * k) (le_trans (le_max_left n N) (by omega))]
    simp [boolAltSeq]
  have hk_odd : y (2 * k + 1) = false := by
    rw [hy (2 * k + 1) (le_trans (le_max_left n N) (by omega))]
    simp [boolAltSeq, Nat.not_even_bit1]
  have h1 : y (2 * k) = b := hN (2 * k) (le_trans (le_max_right n N) (by omega))
  have h2 : y (2 * k + 1) = b := hN (2 * k + 1) (le_trans (le_max_right n N) (by omega))
  rw [hk_even] at h1
  rw [hk_odd] at h2
  exact absurd (h1.trans h2.symm) (by decide)

private lemma ae_tail_eq_infinitePi_prefixDiracMeasure {n : ℕ}
    (τ : Fin n → Measure Bool) [∀ j, IsProbabilityMeasure (τ j)] (x : ℕ → Bool) :
    ∀ᵐ y ∂(prefixDiracMeasure n τ x), ∀ i, n ≤ i → y i = x i := by
  have hprob : ∀ i, IsProbabilityMeasure (if h : i < n then τ ⟨i, h⟩ else Measure.dirac (x i)) :=
    fun i ↦ by split_ifs <;> infer_instance
  rw [ae_iff]
  have hcomp : {y : ℕ → Bool | ¬ ∀ i, n ≤ i → y i = x i} =
      ⋃ i : ℕ, ⋃ (_ : n ≤ i), {y : ℕ → Bool | y i ≠ x i} := by
    ext y; simp
  rw [hcomp, measure_iUnion_null_iff]
  intro i
  rw [measure_iUnion_null_iff]
  intro hi
  have hpre : {y : ℕ → Bool | y i ≠ x i} =
      Function.eval (β := fun _ : ℕ ↦ Bool) i ⁻¹' {x i}ᶜ := rfl
  rw [hpre, prefixDiracMeasure_def,
    ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) i)
      (measurableSet_singleton (x i)).compl,
    Measure.infinitePi_map_eval]
  simp [not_lt.mpr hi]

/-- The alternating sequence belongs to `strongApproxSet ε boolFairCoins boolApproxTestFn` for all
`ε ≥ 0`. -/
theorem mem_strongApproxSet_boolApproxTestFn_alt {ε : ℝ} (hε : 0 ≤ ε) :
    boolAltSeq ∈ strongApproxSet ε boolFairCoins boolApproxTestFn := by
  refine ⟨1, ?_⟩
  have hae : boolApproxTestFn =ᵐ[strongPrefixMeasure 1 boolFairCoins boolAltSeq]
      ({y : ℕ → Bool | y 0 = true}.indicator fun _ ↦ (1 : ℝ)) := by
    rw [strongPrefixMeasure_eq_prefixDiracMeasure]
    filter_upwards [ae_tail_eq_infinitePi_prefixDiracMeasure (fun j : Fin 1 ↦ boolFairCoins j)
      boolAltSeq] with y hy
    have hF := boolAltSeq_not_mem_evConst_after_prefix 1 false y hy
    have hT := boolAltSeq_not_mem_evConst_after_prefix 1 true y hy
    simp only [boolApproxTestFn, Pi.add_apply, Pi.sub_apply, Set.indicator_of_notMem hF,
      Set.indicator_of_notMem hT, sub_zero, add_zero]
  rw [integral_boolApproxTestFn_infinitePi]
  rw [integral_congr_ae hae, strongPrefixMeasure_def, integral_coordZero_true_infinitePi]
  simpa [Measure.real, boolFairCoins_apply_singleton] using hε

/-- The constant-`false` sequence belongs to `weakApproxSet ε boolFairCoins boolApproxTestFn` for
all `ε ≥ 0`. -/
theorem mem_weakApproxSet_boolApproxTestFn_false {ε : ℝ} (hε : 0 ≤ ε) :
    (fun _ : ℕ ↦ false) ∈ weakApproxSet ε boolFairCoins boolApproxTestFn := by
  refine ⟨1, fun _ ↦ Measure.dirac true, fun _ ↦ inferInstance, ?_⟩
  have hdirac : prefixDiracMeasure 1 (fun _ : Fin 1 ↦ Measure.dirac (true : Bool))
      (fun _ : ℕ ↦ false) = Measure.dirac (Function.update (fun _ : ℕ ↦ false) 0 true) := by
    rw [prefixDiracMeasure_def, ← Measure.infinitePi_dirac (Function.update (fun _ ↦ false) 0 true)]
    congr 1
    funext i
    rcases i with _ | i <;> simp
  have hint_dirac : ∫ y, boolApproxTestFn y
      ∂(Measure.dirac (Function.update (fun _ : ℕ ↦ false) 0 true)) =
      boolApproxTestFn (Function.update (fun _ : ℕ ↦ false) 0 true) :=
    integral_dirac' boolApproxTestFn (Function.update (fun _ : ℕ ↦ false) 0 true)
      measurable_boolApproxTestFn.stronglyMeasurable
  rw [hdirac, hint_dirac, integral_boolApproxTestFn_infinitePi]
  have hF : Function.update (fun _ : ℕ ↦ false) 0 true ∈ evConstBoolSet false := by
    rw [evConstBoolSet, Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact ⟨1, fun i hi ↦ Function.update_of_ne (Nat.ne_of_gt hi) _ _⟩
  have hT : Function.update (fun _ : ℕ ↦ false) 0 true ∉ evConstBoolSet true := by
    intro hmem
    rw [evConstBoolSet, Set.mem_ofPred_eq, Filter.eventually_atTop] at hmem
    obtain ⟨N, hN⟩ := hmem
    have h := hN (max N 1) (le_max_left N 1)
    rw [Function.update_of_ne (Nat.ne_of_gt (le_max_right N 1))] at h
    exact absurd h (by decide)
  simp only [boolApproxTestFn, Pi.add_apply, Pi.sub_apply, Set.indicator_of_mem hF,
    Set.indicator_of_notMem hT, Set.mem_ofPred_eq, Function.update_self, Set.indicator_of_mem,
    add_zero]
  norm_num
  exact hε

/-- The constant-`false` sequence does not belong to
`strongApproxSet ε boolFairCoins boolApproxTestFn` whenever `ε < 1 / 2`. -/
theorem not_mem_strongApproxSet_boolApproxTestFn_false {ε : ℝ} (hε : ε < 1 / 2) :
    (fun _ : ℕ ↦ false) ∉ strongApproxSet ε boolFairCoins boolApproxTestFn := by
  rintro ⟨n, hn⟩
  rw [integral_boolApproxTestFn_infinitePi] at hn
  have hae : boolApproxTestFn =ᵐ[strongPrefixMeasure n boolFairCoins (fun _ ↦ false)]
      fun y ↦ ({y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ)) y) - (1 / 2 : ℝ) := by
    rw [strongPrefixMeasure_eq_prefixDiracMeasure]
    filter_upwards [ae_tail_eq_infinitePi_prefixDiracMeasure (fun j : Fin n ↦ boolFairCoins j)
      (fun _ ↦ false)] with y hy
    have hF : y ∈ evConstBoolSet false := by
      rw [evConstBoolSet, Set.mem_ofPred_eq, Filter.eventually_atTop]
      exact ⟨n, hy⟩
    have hT : y ∉ evConstBoolSet true := by
      intro hmem
      rw [evConstBoolSet, Set.mem_ofPred_eq, Filter.eventually_atTop] at hmem
      obtain ⟨N, hN⟩ := hmem
      exact absurd ((hy (max n N) (le_max_left n N)).symm.trans (hN (max n N) (le_max_right n N)))
        (by decide)
    simp only [boolApproxTestFn, Pi.add_apply, Pi.sub_apply, Set.indicator_of_mem hF,
      Set.indicator_of_notMem hT, add_zero]
  have h0 : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hint_const : Integrable (fun _ : ℕ → Bool ↦ (1 / 2 : ℝ))
      (strongPrefixMeasure n boolFairCoins (fun _ ↦ false)) := integrable_const _
  have hbnd : Bornology.IsBounded
      (Set.range fun y : ℕ → Bool ↦ {y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ)) y) :=
    isBounded_iff_forall_norm_le.mpr
      ⟨1, by rintro _ ⟨y, rfl⟩; by_cases hy : y 0 = true <;> simp [hy]⟩
  have hint_ind : Integrable (fun y : ℕ → Bool ↦
      {y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ)) y)
      (strongPrefixMeasure n boolFairCoins (fun _ ↦ false)) :=
    integrable_of_measurable_of_isBounded_range (measurable_const.indicator h0) hbnd
  rw [integral_congr_ae hae, integral_sub hint_ind hint_const, integral_const, smul_eq_mul,
    probReal_univ, one_mul, strongPrefixMeasure_def, integral_coordZero_true_infinitePi] at hn
  rcases n with _ | n
  · simp [Measure.real] at hn
    linarith
  · simp [Measure.real, boolFairCoins_apply_singleton] at hn
    linarith

/-- The constant-`true` sequence does not belong to
`weakApproxSet ε boolFairCoins boolApproxTestFn` whenever `ε < 3 / 2`. -/
theorem not_mem_weakApproxSet_boolApproxTestFn_true {ε : ℝ} (hε : ε < 3 / 2) :
    (fun _ : ℕ ↦ true) ∉ weakApproxSet ε boolFairCoins boolApproxTestFn := by
  rintro ⟨n, τ, hτ, hn⟩
  have hprob : ∀ i, IsProbabilityMeasure (τ i) := hτ
  rw [integral_boolApproxTestFn_infinitePi] at hn
  have hae : ∀ᵐ y ∂(prefixDiracMeasure n τ (fun _ ↦ true)), (2 : ℝ) ≤ boolApproxTestFn y := by
    filter_upwards [ae_tail_eq_infinitePi_prefixDiracMeasure τ (fun _ ↦ true)] with y hy
    have hT : y ∈ evConstBoolSet true := by
      rw [evConstBoolSet, Set.mem_ofPred_eq, Filter.eventually_atTop]
      exact ⟨n, hy⟩
    have hF : y ∉ evConstBoolSet false := by
      intro hmem
      rw [evConstBoolSet, Set.mem_ofPred_eq, Filter.eventually_atTop] at hmem
      obtain ⟨N, hN⟩ := hmem
      exact absurd ((hy (max n N) (le_max_left n N)).symm.trans (hN (max n N) (le_max_right n N)))
        (by decide)
    have hnonneg : (0 : ℝ) ≤ {y : ℕ → Bool | y 0 = true}.indicator (fun _ ↦ (1 : ℝ)) y := by
      by_cases hy0 : y 0 = true <;> simp [hy0]
    simp only [boolApproxTestFn, Pi.add_apply, Pi.sub_apply, Set.indicator_of_notMem hF, sub_zero,
      Set.indicator_of_mem hT]
    linarith
  have hint_f : Integrable boolApproxTestFn (prefixDiracMeasure n τ (fun _ ↦ true)) :=
    integrable_of_measurable_of_isBounded_range measurable_boolApproxTestFn
      isBounded_range_boolApproxTestFn
  have hge : (2 : ℝ) ≤ ∫ y, boolApproxTestFn y ∂(prefixDiracMeasure n τ (fun _ ↦ true)) := by
    have h := integral_mono_ae (integrable_const (2 : ℝ)) hint_f hae
    simpa [probReal_univ] using h
  have habs : (3 / 2 : ℝ) ≤
      |∫ y, boolApproxTestFn y ∂(prefixDiracMeasure n τ (fun _ ↦ true)) - 1 / 2| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  linarith

/-- Concrete Polish Borel witness exhibiting the strict hierarchy
$\emptyset \subsetneq S_\varepsilon(\sigma, f) \subsetneq W_\varepsilon(\sigma, f)
\subsetneq \Omega$
with a bounded Borel measurable observable `f`. -/
theorem exists_polish_strict_strongApproxSet_ssubset_weakApproxSet :
    ∃ (X : ℕ → Type) (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ i, PolishSpace (X i))
      (_ : ∀ i, MeasurableSpace (X i)) (_ : ∀ i, BorelSpace (X i))
      (ε : ℝ) (σ : ∀ i, Measure (X i)) (_ : ∀ i, IsProbabilityMeasure (σ i))
      (f : (∀ i, X i) → ℝ),
      0 < ε ∧ Measurable f ∧ Bornology.IsBounded (Set.range f) ∧
      (strongApproxSet ε σ f).Nonempty ∧
      strongApproxSet ε σ f ⊂ weakApproxSet ε σ f ∧
      weakApproxSet ε σ f ⊂ Set.univ := by
  refine ⟨fun _ ↦ Bool, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, (1 / 4 : ℝ), boolFairCoins, inferInstance, boolApproxTestFn,
    by norm_num, measurable_boolApproxTestFn, isBounded_range_boolApproxTestFn, ?_, ?_, ?_⟩
  · exact ⟨boolAltSeq, mem_strongApproxSet_boolApproxTestFn_alt (by norm_num)⟩
  · refine ⟨strongApproxSet_subset_weakApproxSet _ _ _, fun hsub ↦ ?_⟩
    exact not_mem_strongApproxSet_boolApproxTestFn_false (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (hsub (mem_weakApproxSet_boolApproxTestFn_false (by norm_num)))
  · refine ⟨Set.subset_univ _, fun hsub ↦ ?_⟩
    exact not_mem_weakApproxSet_boolApproxTestFn_true (by norm_num : (1 / 4 : ℝ) < 3 / 2)
      (hsub (Set.mem_univ _))

end SeparationWitnesses

end Papers.«arxiv_2404_07028»
