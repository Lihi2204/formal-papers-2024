module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "From
   Classical to Quantum: Polymorphisms in Non-Commutative Probability", arXiv:2407.11846 (v1),
   https://arxiv.org/abs/2407.11846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Commutative Polymorphisms and Rokhlin Disintegration (`arXiv:2407.11846v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section 2 of Palle E. T. Jorgensen and James Tian, *"From Classical to Quantum: Polymorphisms in
Non-Commutative Probability"* (`arXiv:2407.11846v1`, `qpoly.tex`).

## Mathematical Overview

A **classical polymorphism** between two measurable spaces `(X₁, ℬ₁)` and `(X₂, ℬ₂)` with
reference measures `μ₁` and `μ₂` is a joint positive measure `ν` on `X₁ × X₂` whose coordinate
projections recover `μ₁` and `μ₂`:
`ν.fst = μ₁` and `ν.snd = μ₂`.

When `(X₁, ℬ₁)` and `(X₂, ℬ₂)` are standard Borel spaces and `μ₁, μ₂` are `σ`-finite, Rokhlin
disintegration yields Markov transition kernels `forwardCondKernel ν : Kernel X₁ X₂` and
`backwardCondKernel ν : Kernel X₂ X₁` such that:
1. `μ₁ ⊗ₘ forwardCondKernel ν = ν` and `(μ₂ ⊗ₘ backwardCondKernel ν).map Prod.swap = ν`, and
2. for all measurable `A : Set X₁` and `B : Set X₂`,
   `ν (A ×ˢ B) = ∫⁻ x₁ in A, forwardCondKernel ν x₁ B ∂μ₁` and
   `ν (A ×ˢ B) = ∫⁻ x₂ in B, backwardCondKernel ν x₂ A ∂μ₂`
   (with the corresponding Bochner integral identity for finite measures).

## Main declarations

- `Papers.arxiv_2407_11846.IsClassicalPolymorphism`,
  `Papers.arxiv_2407_11846.isClassicalPolymorphism_iff`,
  `Papers.arxiv_2407_11846.isClassicalPolymorphism_iff_map`,
  `Papers.arxiv_2407_11846.isClassicalPolymorphism_self`,
  `Papers.arxiv_2407_11846.IsClassicalPolymorphism.symm`,
  `Papers.arxiv_2407_11846.IsClassicalPolymorphism.fst_eq`,
  `Papers.arxiv_2407_11846.IsClassicalPolymorphism.snd_eq`,
  `Papers.arxiv_2407_11846.IsClassicalPolymorphism.isProbabilityMeasure`,
  `Papers.arxiv_2407_11846.IsClassicalPolymorphism.isFiniteMeasure`,
  `Papers.arxiv_2407_11846.IsClassicalPolymorphism.sigmaFinite`:
  definition and marginal/symmetry/finiteness API for classical polymorphisms.
- `Papers.arxiv_2407_11846.forwardCondKernel`,
  `Papers.arxiv_2407_11846.backwardCondKernel`,
  `Papers.arxiv_2407_11846.forwardCondKernel_ae_eq_condKernel`:
  forward and backward Markov conditional kernels on standard Borel spaces with `σ`-finite
  marginals and finite-measure agreement with `Measure.condKernel`.
- `Papers.arxiv_2407_11846.rokhlin_disintegration_fwd`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_bwd`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_compProd`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_prod_set`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_real_prod_set`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_unique`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_unique_pair`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_unique_of_prod_set`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_compProd_iff_prod_set`:
  Rokhlin disintegration identities, Bochner integral specialization, almost-everywhere uniqueness,
  and equivalence between measure-level and rectangle-level disintegration.
- `Papers.arxiv_2407_11846.rokhlin_disintegration_compProd_self`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_prod_set_self`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_real_prod_set_self`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_unique_self`,
  `Papers.arxiv_2407_11846.rokhlin_disintegration_unique_of_prod_set_self`:
  single-space specialization on `(X, ℬ)` with `ν : Measure (X × X)`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:2}`, lines 193–249) of
`qpoly.tex` (`arXiv:2407.11846v1`):
- Lines 208–213: `IsClassicalPolymorphism` and single-space specialization.
- Lines 215–222: `forwardCondKernel`, `backwardCondKernel`, and
  `rokhlin_disintegration_compProd`.
- Lines 223–228: `rokhlin_disintegration_prod_set`,
  `rokhlin_disintegration_real_prod_set`, `rokhlin_disintegration_unique`,
  `rokhlin_disintegration_unique_of_prod_set`, and `rokhlin_disintegration_compProd_iff_prod_set`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2407_11846

/-! ### Classical polymorphisms -/

section Polymorphism

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- A joint positive measure `ν` on `X₁ × X₂` is a **classical polymorphism** for `μ₁` and `μ₂`
when `μ₁` and `μ₂` are its first and second marginal measures. -/
def IsClassicalPolymorphism (ν : Measure (X₁ × X₂)) (μ₁ : Measure X₁) (μ₂ : Measure X₂) :
    Prop :=
  ν.fst = μ₁ ∧ ν.snd = μ₂

/-- Characterization of `IsClassicalPolymorphism` in terms of `Measure.fst` and `Measure.snd`. -/
@[simp]
theorem isClassicalPolymorphism_iff (ν : Measure (X₁ × X₂)) (μ₁ : Measure X₁) (μ₂ : Measure X₂) :
    IsClassicalPolymorphism ν μ₁ μ₂ ↔ ν.fst = μ₁ ∧ ν.snd = μ₂ :=
  Iff.rfl

/-- Characterization of `IsClassicalPolymorphism` in terms of coordinate pushforwards
`ν.map Prod.fst` and `ν.map Prod.snd`. -/
theorem isClassicalPolymorphism_iff_map (ν : Measure (X₁ × X₂)) (μ₁ : Measure X₁)
    (μ₂ : Measure X₂) :
    IsClassicalPolymorphism ν μ₁ μ₂ ↔ ν.map Prod.fst = μ₁ ∧ ν.map Prod.snd = μ₂ :=
  Iff.rfl

/-- Every joint measure is a classical polymorphism for its own marginals. -/
theorem isClassicalPolymorphism_self (ν : Measure (X₁ × X₂)) :
    IsClassicalPolymorphism ν ν.fst ν.snd :=
  ⟨rfl, rfl⟩

/-- First marginal of a classical polymorphism. -/
theorem IsClassicalPolymorphism.fst_eq {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁}
    {μ₂ : Measure X₂} (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    ν.fst = μ₁ :=
  h.1

/-- Second marginal of a classical polymorphism. -/
theorem IsClassicalPolymorphism.snd_eq {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁}
    {μ₂ : Measure X₂} (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    ν.snd = μ₂ :=
  h.2

/-- Swapping coordinates reverses a classical polymorphism between `μ₁` and `μ₂`. -/
theorem IsClassicalPolymorphism.symm {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁}
    {μ₂ : Measure X₂} (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    IsClassicalPolymorphism (ν.map Prod.swap) μ₂ μ₁ :=
  ⟨by rw [Measure.fst_map_swap, h.2], by rw [Measure.snd_map_swap, h.1]⟩

/-- Symmetry equivalence for classical polymorphisms under coordinate swap. -/
theorem isClassicalPolymorphism_swap_iff (ν : Measure (X₁ × X₂)) (μ₁ : Measure X₁)
    (μ₂ : Measure X₂) :
    IsClassicalPolymorphism (ν.map Prod.swap) μ₂ μ₁ ↔ IsClassicalPolymorphism ν μ₁ μ₂ := by
  refine ⟨fun h ↦ ?_, IsClassicalPolymorphism.symm⟩
  have hsym := h.symm
  rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at hsym

/-- A classical polymorphism with a probability first marginal is a probability measure. -/
theorem IsClassicalPolymorphism.isProbabilityMeasure {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁}
    {μ₂ : Measure X₂} [IsProbabilityMeasure μ₁] (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    IsProbabilityMeasure ν := by
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ]
  change ν.fst Set.univ = 1
  rw [h.1, measure_univ]

/-- A classical polymorphism with a probability second marginal is a probability measure. -/
theorem IsClassicalPolymorphism.isProbabilityMeasure_of_snd {ν : Measure (X₁ × X₂)}
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} [IsProbabilityMeasure μ₂]
    (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    IsProbabilityMeasure ν := by
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := Prod.snd), ← Measure.map_apply measurable_snd MeasurableSet.univ]
  change ν.snd Set.univ = 1
  rw [h.2, measure_univ]

/-- A classical polymorphism with a finite first marginal is a finite measure. -/
theorem IsClassicalPolymorphism.isFiniteMeasure {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁}
    {μ₂ : Measure X₂} [IsFiniteMeasure μ₁] (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    IsFiniteMeasure ν := by
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ]
  change ν.fst Set.univ < ⊤
  rw [h.1]
  exact measure_lt_top μ₁ Set.univ

/-- A classical polymorphism with a finite second marginal is a finite measure. -/
theorem IsClassicalPolymorphism.isFiniteMeasure_of_snd {ν : Measure (X₁ × X₂)}
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} [IsFiniteMeasure μ₂]
    (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    IsFiniteMeasure ν := by
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := Prod.snd), ← Measure.map_apply measurable_snd MeasurableSet.univ]
  change ν.snd Set.univ < ⊤
  rw [h.2]
  exact measure_lt_top μ₂ Set.univ

/-- A classical polymorphism with a `σ`-finite first marginal has a `σ`-finite first marginal
instance on `ν.fst`. -/
theorem IsClassicalPolymorphism.sigmaFinite_fst {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁}
    {μ₂ : Measure X₂} [SigmaFinite μ₁] (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    SigmaFinite ν.fst := by
  rw [h.1]
  infer_instance

/-- A classical polymorphism with a `σ`-finite second marginal has a `σ`-finite second marginal
instance on `ν.snd`. -/
theorem IsClassicalPolymorphism.sigmaFinite_snd {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁}
    {μ₂ : Measure X₂} [SigmaFinite μ₂] (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    SigmaFinite ν.snd := by
  rw [h.2]
  infer_instance

/-- A classical polymorphism with a `σ`-finite first marginal is a `σ`-finite joint measure. -/
theorem IsClassicalPolymorphism.sigmaFinite {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁}
    {μ₂ : Measure X₂} [SigmaFinite μ₁] (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    SigmaFinite ν := by
  refine ({
    set := fun n ↦ spanningSets μ₁ n ×ˢ Set.univ
    set_mem := fun n ↦ (measurableSet_spanningSets μ₁ n).prod MeasurableSet.univ
    finite := fun n ↦ by
      rw [Set.prod_univ, ← Measure.fst_apply (measurableSet_spanningSets μ₁ n), h.1]
      exact measure_spanningSets_lt_top μ₁ n
    spanning := by
      rw [← Set.iUnion_prod_const, iUnion_spanningSets μ₁, Set.univ_prod_univ]
  } : ν.FiniteSpanningSetsIn {s | MeasurableSet s}).sigmaFinite

/-- A classical polymorphism with a `σ`-finite second marginal is a `σ`-finite joint measure. -/
theorem IsClassicalPolymorphism.sigmaFinite_of_snd {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁}
    {μ₂ : Measure X₂} [SigmaFinite μ₂] (h : IsClassicalPolymorphism ν μ₁ μ₂) :
    SigmaFinite ν := by
  refine ({
    set := fun n ↦ Set.univ ×ˢ spanningSets μ₂ n
    set_mem := fun n ↦ MeasurableSet.univ.prod (measurableSet_spanningSets μ₂ n)
    finite := fun n ↦ by
      rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_spanningSets μ₂ n), h.2]
      exact measure_spanningSets_lt_top μ₂ n
    spanning := by
      rw [← Set.prod_iUnion, iUnion_spanningSets μ₂, Set.univ_prod_univ]
  } : ν.FiniteSpanningSetsIn {s | MeasurableSet s}).sigmaFinite

/-- The graph pushforward of a measure along a measurable map is a classical polymorphism between
the base measure and its pushforward. -/
theorem isClassicalPolymorphism_map_graph (μ : Measure X₁) {f : X₁ → X₂} (hf : Measurable f) :
    IsClassicalPolymorphism (μ.map fun x ↦ (x, f x)) μ (μ.map f) := by
  have hmeas : Measurable (fun x ↦ (x, f x)) := measurable_id.prodMk hf
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hmeas]
    exact Measure.map_id
  · rw [Measure.snd, Measure.map_map measurable_snd hmeas]
    rfl

/-- The diagonal pushforward of a measure `μ` on `X` is a classical self-polymorphism for `μ` and
`μ`. -/
theorem isClassicalPolymorphism_diag {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsClassicalPolymorphism (μ.map fun x ↦ (x, x)) μ μ := by
  simpa using isClassicalPolymorphism_map_graph μ measurable_id

end Polymorphism

/-! ### Rokhlin disintegration of classical polymorphisms -/

section Disintegration

private theorem sigmaFinite_fst_map_swap {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] (ν : Measure (X₁ × X₂)) [h : SigmaFinite ν.snd] :
    SigmaFinite (ν.map Prod.swap).fst := by
  rw [Measure.fst_map_swap]
  exact h

/-- Forward Markov conditional kernel `ν(dx₂ ∣ x₁)` of a joint measure `ν : Measure (X₁ × X₂)`
when `X₂` is nonempty standard Borel. Coincides with `ν.sigmaFiniteCondKernel` whenever `ν.fst` is
`σ`-finite. -/
noncomputable def forwardCondKernel {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [StandardBorelSpace X₂] [Nonempty X₂] (ν : Measure (X₁ × X₂)) : Kernel X₁ X₂ := by
  classical
  exact if h : SigmaFinite ν.fst then ν.sigmaFiniteCondKernel
    else Kernel.deterministic (fun _ ↦ Classical.arbitrary X₂) measurable_const

/-- Backward Markov conditional kernel `ν(dx₁ ∣ x₂)` of a joint measure `ν : Measure (X₁ × X₂)`
when `X₁` is nonempty standard Borel. Coincides with `(ν.map Prod.swap).sigmaFiniteCondKernel`
whenever `ν.snd` is `σ`-finite. -/
noncomputable def backwardCondKernel {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [StandardBorelSpace X₁] [Nonempty X₁] (ν : Measure (X₁ × X₂)) : Kernel X₂ X₁ := by
  classical
  exact if h : SigmaFinite ν.snd then
    have : SigmaFinite (ν.map Prod.swap).fst := sigmaFinite_fst_map_swap ν
    (ν.map Prod.swap).sigmaFiniteCondKernel
  else Kernel.deterministic (fun _ ↦ Classical.arbitrary X₁) measurable_const

/-- `forwardCondKernel ν` is always a Markov kernel. -/
instance instIsMarkovKernelForwardCondKernel {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂] [Nonempty X₂] (ν : Measure (X₁ × X₂)) :
    IsMarkovKernel (forwardCondKernel ν) := by
  classical
  rw [forwardCondKernel]
  split_ifs
  · infer_instance
  · infer_instance

/-- `backwardCondKernel ν` is always a Markov kernel. -/
instance instIsMarkovKernelBackwardCondKernel {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₁] [Nonempty X₁] (ν : Measure (X₁ × X₂)) :
    IsMarkovKernel (backwardCondKernel ν) := by
  classical
  rw [backwardCondKernel]
  split_ifs
  · infer_instance
  · infer_instance

/-- When `ν.fst` is `σ`-finite, `forwardCondKernel ν` equals `ν.sigmaFiniteCondKernel`. -/
@[simp]
theorem forwardCondKernel_eq_sigmaFiniteCondKernel {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂] [Nonempty X₂]
    (ν : Measure (X₁ × X₂)) [SigmaFinite ν.fst] :
    forwardCondKernel ν = ν.sigmaFiniteCondKernel := by
  classical
  rw [forwardCondKernel]
  split_ifs
  rfl

/-- When `ν.snd` is `σ`-finite, `backwardCondKernel ν` equals
`(ν.map Prod.swap).sigmaFiniteCondKernel`. -/
@[simp]
theorem backwardCondKernel_eq_sigmaFiniteCondKernel {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₁] [Nonempty X₁]
    (ν : Measure (X₁ × X₂)) [SigmaFinite ν.snd] [SigmaFinite (ν.map Prod.swap).fst] :
    backwardCondKernel ν = (ν.map Prod.swap).sigmaFiniteCondKernel := by
  classical
  rw [backwardCondKernel]
  split_ifs
  rfl

/-- When `ν.fst` is `σ`-finite, `forwardCondKernel ν` is a `Measure.IsCondKernel` for `ν`. -/
instance instIsCondKernelForwardCondKernel {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂] [Nonempty X₂]
    (ν : Measure (X₁ × X₂)) [SigmaFinite ν.fst] :
    ν.IsCondKernel (forwardCondKernel ν) where
  disintegrate := by
    rw [forwardCondKernel_eq_sigmaFiniteCondKernel ν,
      Measure.compProd_fst_sigmaFiniteCondKernel ν]

/-- When `ν.snd` is `σ`-finite, `backwardCondKernel ν` is a `Measure.IsCondKernel` for
`ν.map Prod.swap`. -/
instance instIsCondKernelBackwardCondKernel {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₁] [Nonempty X₁]
    (ν : Measure (X₁ × X₂)) [SigmaFinite ν.snd] :
    (ν.map Prod.swap).IsCondKernel (backwardCondKernel ν) where
  disintegrate := by
    have hswap : SigmaFinite (ν.map Prod.swap).fst := sigmaFinite_fst_map_swap ν
    rw [backwardCondKernel_eq_sigmaFiniteCondKernel ν,
      Measure.compProd_fst_sigmaFiniteCondKernel (ν.map Prod.swap)]

/-- **Forward Rokhlin disintegration of a classical polymorphism**:
assuming only `[StandardBorelSpace X₂] [Nonempty X₂]` and `[SigmaFinite μ₁]`, `ν` disintegrates
forward as `μ₁ ⊗ₘ forwardCondKernel ν = ν` and satisfies the forward rectangle formula. -/
theorem rokhlin_disintegration_fwd {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [StandardBorelSpace X₂] [Nonempty X₂]
    {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₁] (hν : IsClassicalPolymorphism ν μ₁ μ₂) :
    μ₁ ⊗ₘ forwardCondKernel ν = ν ∧
      ∀ {A : Set X₁} {B : Set X₂}, MeasurableSet A → MeasurableSet B →
        ν (A ×ˢ B) = ∫⁻ x₁ in A, forwardCondKernel ν x₁ B ∂μ₁ := by
  have hfst : SigmaFinite ν.fst := hν.sigmaFinite_fst
  have hcp : μ₁ ⊗ₘ forwardCondKernel ν = ν := by
    rw [forwardCondKernel_eq_sigmaFiniteCondKernel ν, ← hν.fst_eq,
      Measure.compProd_fst_sigmaFiniteCondKernel ν]
  refine ⟨hcp, fun {A B} hA hB ↦ ?_⟩
  conv_lhs => rw [← hcp]
  exact Measure.compProd_apply_prod hA hB

/-- **Backward Rokhlin disintegration of a classical polymorphism**:
assuming only `[StandardBorelSpace X₁] [Nonempty X₁]` and `[SigmaFinite μ₂]`, `ν` disintegrates
backward as `(μ₂ ⊗ₘ backwardCondKernel ν).map Prod.swap = ν` and satisfies the backward rectangle
formula. -/
theorem rokhlin_disintegration_bwd {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [StandardBorelSpace X₁] [Nonempty X₁]
    {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂) :
    (μ₂ ⊗ₘ backwardCondKernel ν).map Prod.swap = ν ∧
      ∀ {A : Set X₁} {B : Set X₂}, MeasurableSet A → MeasurableSet B →
        ν (A ×ˢ B) = ∫⁻ x₂ in B, backwardCondKernel ν x₂ A ∂μ₂ := by
  have hsnd : SigmaFinite ν.snd := hν.sigmaFinite_snd
  have hswap : SigmaFinite (ν.map Prod.swap).fst := sigmaFinite_fst_map_swap ν
  have hcp : (μ₂ ⊗ₘ backwardCondKernel ν).map Prod.swap = ν := by
    rw [backwardCondKernel_eq_sigmaFiniteCondKernel ν, ← hν.snd_eq, ← Measure.fst_map_swap,
      Measure.compProd_fst_sigmaFiniteCondKernel (ν.map Prod.swap),
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  refine ⟨hcp, fun {A B} hA hB ↦ ?_⟩
  conv_lhs => rw [← hcp]
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod]
  exact Measure.compProd_apply_prod hB hA

/-- **Rokhlin disintegration of a classical polymorphism (measure-product form)**:
for any classical polymorphism `IsClassicalPolymorphism ν μ₁ μ₂` on nonempty standard Borel spaces
with `σ`-finite marginals `μ₁` and `μ₂`, `ν` disintegrates forward as `μ₁ ⊗ₘ forwardCondKernel ν`
and backward as `(μ₂ ⊗ₘ backwardCondKernel ν).map Prod.swap`. -/
theorem rokhlin_disintegration_compProd {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [StandardBorelSpace X₁] [StandardBorelSpace X₂] [Nonempty X₁] [Nonempty X₂]
    {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂) :
    μ₁ ⊗ₘ forwardCondKernel ν = ν ∧
      (μ₂ ⊗ₘ backwardCondKernel ν).map Prod.swap = ν :=
  ⟨(rokhlin_disintegration_fwd hν).1, (rokhlin_disintegration_bwd hν).1⟩

/-- Measure-product Rokhlin disintegration assuming `SigmaFinite` directly on `ν.fst` and
`ν.snd`. -/
theorem rokhlin_disintegration_compProd_of_sigmaFinite {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    [Nonempty X₁] [Nonempty X₂] {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite ν.fst] [SigmaFinite ν.snd] (hν : IsClassicalPolymorphism ν μ₁ μ₂) :
    μ₁ ⊗ₘ forwardCondKernel ν = ν ∧
      (μ₂ ⊗ₘ backwardCondKernel ν).map Prod.swap = ν := by
  have hμ₁ : SigmaFinite μ₁ := by rw [← hν.fst_eq]; infer_instance
  have hμ₂ : SigmaFinite μ₂ := by rw [← hν.snd_eq]; infer_instance
  exact rokhlin_disintegration_compProd hν

/-- **Rokhlin disintegration of a classical polymorphism (product-set form)**:
for any classical polymorphism `IsClassicalPolymorphism ν μ₁ μ₂` on nonempty standard Borel spaces
with `σ`-finite marginals `μ₁` and `μ₂`, and all measurable sets `A : Set X₁` and `B : Set X₂`,
`ν (A ×ˢ B)` equals both `∫⁻ x₁ in A, forwardCondKernel ν x₁ B ∂μ₁` and
`∫⁻ x₂ in B, backwardCondKernel ν x₂ A ∂μ₂`. -/
theorem rokhlin_disintegration_prod_set {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [StandardBorelSpace X₁] [StandardBorelSpace X₂] [Nonempty X₁] [Nonempty X₂]
    {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    {A : Set X₁} (hA : MeasurableSet A) {B : Set X₂} (hB : MeasurableSet B) :
    ν (A ×ˢ B) = ∫⁻ x₁ in A, forwardCondKernel ν x₁ B ∂μ₁ ∧
      ν (A ×ˢ B) = ∫⁻ x₂ in B, backwardCondKernel ν x₂ A ∂μ₂ := by
  obtain ⟨hfwd, hbwd⟩ := rokhlin_disintegration_compProd hν
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hfwd]
    exact Measure.compProd_apply_prod hA hB
  · conv_lhs => rw [← hbwd]
    rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod]
    exact Measure.compProd_apply_prod hB hA

/-- **Rokhlin disintegration of a finite classical polymorphism (`ℝ`-valued Bochner form)**:
when `ν` is a finite measure, `ν.real (A ×ˢ B)` equals the Bochner integrals of
`(forwardCondKernel ν x₁).real B` over `A` with respect to `μ₁` and
`(backwardCondKernel ν x₂).real A` over `B` with respect to `μ₂`. -/
theorem rokhlin_disintegration_real_prod_set {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    [Nonempty X₁] [Nonempty X₂] {ν : Measure (X₁ × X₂)} [IsFiniteMeasure ν]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    {A : Set X₁} (hA : MeasurableSet A) {B : Set X₂} (hB : MeasurableSet B) :
    ν.real (A ×ˢ B) = ∫ x₁ in A, (forwardCondKernel ν x₁).real B ∂μ₁ ∧
      ν.real (A ×ˢ B) = ∫ x₂ in B, (backwardCondKernel ν x₂).real A ∂μ₂ := by
  have hμ₁ : IsFiniteMeasure μ₁ := by rw [← hν.fst_eq]; infer_instance
  have hμ₂ : IsFiniteMeasure μ₂ := by rw [← hν.snd_eq]; infer_instance
  obtain ⟨hfwd, hbwd⟩ := rokhlin_disintegration_prod_set hν hA hB
  refine ⟨?_, ?_⟩
  · rw [Measure.real_def, hfwd, ← integral_toReal
      (Kernel.measurable_coe (forwardCondKernel ν) hB).aemeasurable
      (Eventually.of_forall fun x₁ ↦ measure_lt_top (forwardCondKernel ν x₁) B)]
    rfl
  · rw [Measure.real_def, hbwd, ← integral_toReal
      (Kernel.measurable_coe (backwardCondKernel ν) hA).aemeasurable
      (Eventually.of_forall fun x₂ ↦ measure_lt_top (backwardCondKernel ν x₂) A)]
    rfl

/-- **Almost-everywhere uniqueness of Rokhlin disintegration kernels (measure-product form)**:
any finite kernels `κ₁ : Kernel X₁ X₂` and `κ₂ : Kernel X₂ X₁` reconstructing `ν` from `μ₁` and
`μ₂` agree `μ₁`-almost everywhere with `forwardCondKernel ν` and `μ₂`-almost everywhere with
`backwardCondKernel ν`. -/
theorem rokhlin_disintegration_unique {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [StandardBorelSpace X₁] [StandardBorelSpace X₂] [Nonempty X₁] [Nonempty X₂]
    {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    (κ₁ : Kernel X₁ X₂) [IsFiniteKernel κ₁] (hκ₁ : μ₁ ⊗ₘ κ₁ = ν)
    (κ₂ : Kernel X₂ X₁) [IsFiniteKernel κ₂] (hκ₂ : (μ₂ ⊗ₘ κ₂).map Prod.swap = ν) :
    κ₁ =ᵐ[μ₁] forwardCondKernel ν ∧ κ₂ =ᵐ[μ₂] backwardCondKernel ν := by
  have hfst : SigmaFinite ν.fst := hν.sigmaFinite_fst
  have hsnd : SigmaFinite ν.snd := hν.sigmaFinite_snd
  have hswap : SigmaFinite (ν.map Prod.swap).fst := sigmaFinite_fst_map_swap ν
  refine ⟨?_, ?_⟩
  · rw [forwardCondKernel_eq_sigmaFiniteCondKernel ν, ← hν.fst_eq]
    exact Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd ν κ₁
      (by rwa [hν.fst_eq])
  · rw [backwardCondKernel_eq_sigmaFiniteCondKernel ν, ← hν.snd_eq, ← Measure.fst_map_swap]
    refine Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd (ν.map Prod.swap) κ₂ ?_
    rw [Measure.fst_map_swap, hν.snd_eq, ← hκ₂,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- Pairwise almost-everywhere uniqueness for any two pairs of finite disintegration kernels. -/
theorem rokhlin_disintegration_unique_pair {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    [Nonempty X₁] [Nonempty X₂] {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    (κ₁ κ₁' : Kernel X₁ X₂) [IsFiniteKernel κ₁] [IsFiniteKernel κ₁']
    (hκ₁ : μ₁ ⊗ₘ κ₁ = ν) (hκ₁' : μ₁ ⊗ₘ κ₁' = ν)
    (κ₂ κ₂' : Kernel X₂ X₁) [IsFiniteKernel κ₂] [IsFiniteKernel κ₂']
    (hκ₂ : (μ₂ ⊗ₘ κ₂).map Prod.swap = ν) (hκ₂' : (μ₂ ⊗ₘ κ₂').map Prod.swap = ν) :
    κ₁ =ᵐ[μ₁] κ₁' ∧ κ₂ =ᵐ[μ₂] κ₂' := by
  obtain ⟨h1, h2⟩ := rokhlin_disintegration_unique hν κ₁ hκ₁ κ₂ hκ₂
  obtain ⟨h1', h2'⟩ := rokhlin_disintegration_unique hν κ₁' hκ₁' κ₂' hκ₂'
  exact ⟨h1.trans h1'.symm, h2.trans h2'.symm⟩

/-- For a finite classical polymorphism, `forwardCondKernel ν` and `backwardCondKernel ν` agree
almost everywhere with Mathlib's `Measure.condKernel`. -/
theorem forwardCondKernel_ae_eq_condKernel {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    [Nonempty X₁] [Nonempty X₂] {ν : Measure (X₁ × X₂)} [IsFiniteMeasure ν]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} (hν : IsClassicalPolymorphism ν μ₁ μ₂) :
    forwardCondKernel ν =ᵐ[μ₁] ν.condKernel ∧
      backwardCondKernel ν =ᵐ[μ₂] (ν.map Prod.swap).condKernel := by
  have hμ₁ : IsFiniteMeasure μ₁ := by rw [← hν.fst_eq]; infer_instance
  have hμ₂ : IsFiniteMeasure μ₂ := by rw [← hν.snd_eq]; infer_instance
  have h1 : μ₁ ⊗ₘ ν.condKernel = ν := by
    rw [← hν.fst_eq]
    exact Measure.IsCondKernel.disintegrate (ρ := ν) (ρCond := ν.condKernel)
  have h2 : (μ₂ ⊗ₘ (ν.map Prod.swap).condKernel).map Prod.swap = ν := by
    rw [← hν.snd_eq, ← Measure.fst_map_swap,
      Measure.IsCondKernel.disintegrate (ρ := ν.map Prod.swap)
        (ρCond := (ν.map Prod.swap).condKernel),
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  obtain ⟨hfwd, hbwd⟩ := rokhlin_disintegration_unique hν
    ν.condKernel h1 (ν.map Prod.swap).condKernel h2
  exact ⟨hfwd.symm, hbwd.symm⟩

private theorem compProd_eq_of_prod_set {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} [SigmaFinite μ₁] (hμ₁ : ν.fst = μ₁)
    (κ₁ : Kernel X₁ X₂) [IsFiniteKernel κ₁]
    (hκ₁ : ∀ {A : Set X₁} {B : Set X₂}, MeasurableSet A → MeasurableSet B →
      ν (A ×ˢ B) = ∫⁻ x₁ in A, κ₁ x₁ B ∂μ₁) :
    μ₁ ⊗ₘ κ₁ = ν := by
  let R : ℕ → Set (X₁ × X₂) := fun n ↦ spanningSets μ₁ n ×ˢ Set.univ
  have hR_univ : ⋃ n, R n = Set.univ := by
    rw [← Set.iUnion_prod_const, iUnion_spanningSets μ₁, Set.univ_prod_univ]
  refine Measure.ext_of_iUnion_eq_univ hR_univ fun n ↦ ?_
  have hfin : IsFiniteMeasure ((μ₁ ⊗ₘ κ₁).restrict (R n)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,
      Measure.compProd_apply_prod (measurableSet_spanningSets μ₁ n) MeasurableSet.univ,
      ← hκ₁ (measurableSet_spanningSets μ₁ n) MeasurableSet.univ, Set.prod_univ,
      ← Measure.fst_apply (measurableSet_spanningSets μ₁ n), hμ₁]
    exact measure_spanningSets_lt_top μ₁ n
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.restrict_apply (hA.prod hB), Measure.restrict_apply (hA.prod hB),
    Set.prod_inter_prod, Set.inter_univ,
    Measure.compProd_apply_prod (hA.inter (measurableSet_spanningSets μ₁ n)) hB,
    ← hκ₁ (hA.inter (measurableSet_spanningSets μ₁ n)) hB]

/-- **Equivalence of measure-product and rectangle-product Rokhlin disintegration**:
for finite kernels `κ₁` and `κ₂`, reconstructing `ν` as `μ₁ ⊗ₘ κ₁` and `(μ₂ ⊗ₘ κ₂).map Prod.swap`
is equivalent to satisfying the rectangle integral formulas on all measurable sets `A ×ˢ B`. -/
theorem rokhlin_disintegration_compProd_iff_prod_set {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    (κ₁ : Kernel X₁ X₂) [IsFiniteKernel κ₁] (κ₂ : Kernel X₂ X₁) [IsFiniteKernel κ₂] :
    (μ₁ ⊗ₘ κ₁ = ν ∧ (μ₂ ⊗ₘ κ₂).map Prod.swap = ν) ↔
      (∀ {A : Set X₁} {B : Set X₂}, MeasurableSet A → MeasurableSet B →
        ν (A ×ˢ B) = ∫⁻ x₁ in A, κ₁ x₁ B ∂μ₁ ∧
          ν (A ×ˢ B) = ∫⁻ x₂ in B, κ₂ x₂ A ∂μ₂) := by
  constructor
  · rintro ⟨h1, h2⟩ A B hA hB
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← h1]
      exact Measure.compProd_apply_prod hA hB
    · conv_lhs => rw [← h2]
      rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod]
      exact Measure.compProd_apply_prod hB hA
  · intro h
    refine ⟨compProd_eq_of_prod_set hν.fst_eq κ₁ fun hA hB ↦ (h hA hB).1, ?_⟩
    have hswap : μ₂ ⊗ₘ κ₂ = ν.map Prod.swap := by
      refine compProd_eq_of_prod_set ?_ κ₂ fun {B A} hB hA ↦ ?_
      · rw [Measure.fst_map_swap, hν.snd_eq]
      · rw [Measure.map_apply measurable_swap (hB.prod hA), Set.preimage_swap_prod]
        exact (h hA hB).2
    rw [hswap, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- **Almost-everywhere uniqueness of Rokhlin disintegration kernels (product-set form)**:
any finite kernels `κ₁` and `κ₂` satisfying the rectangle integral formulas on all measurable
product sets `A ×ˢ B` agree `μ₁`-almost everywhere with `forwardCondKernel ν` and `μ₂`-almost
everywhere with `backwardCondKernel ν`. -/
theorem rokhlin_disintegration_unique_of_prod_set {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    [Nonempty X₁] [Nonempty X₂] {ν : Measure (X₁ × X₂)} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    (κ₁ : Kernel X₁ X₂) [IsFiniteKernel κ₁]
    (hκ₁ : ∀ {A : Set X₁} {B : Set X₂}, MeasurableSet A → MeasurableSet B →
      ν (A ×ˢ B) = ∫⁻ x₁ in A, κ₁ x₁ B ∂μ₁)
    (κ₂ : Kernel X₂ X₁) [IsFiniteKernel κ₂]
    (hκ₂ : ∀ {A : Set X₁} {B : Set X₂}, MeasurableSet A → MeasurableSet B →
      ν (A ×ˢ B) = ∫⁻ x₂ in B, κ₂ x₂ A ∂μ₂) :
    κ₁ =ᵐ[μ₁] forwardCondKernel ν ∧ κ₂ =ᵐ[μ₂] backwardCondKernel ν := by
  have hcp := (rokhlin_disintegration_compProd_iff_prod_set hν κ₁ κ₂).2
    (fun hA hB ↦ ⟨hκ₁ hA hB, hκ₂ hA hB⟩)
  exact rokhlin_disintegration_unique hν κ₁ hcp.1 κ₂ hcp.2

end Disintegration

/-! ### Single-space specialization (`X₁ = X₂ = X`) -/

section SingleSpace

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

/-- Single-space Rokhlin disintegration (measure-product form) for a classical polymorphism
`IsClassicalPolymorphism ν μ₁ μ₂` with `ν : Measure (X × X)`. -/
theorem rokhlin_disintegration_compProd_self {ν : Measure (X × X)} {μ₁ μ₂ : Measure X}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂) :
    μ₁ ⊗ₘ forwardCondKernel ν = ν ∧
      (μ₂ ⊗ₘ backwardCondKernel ν).map Prod.swap = ν :=
  rokhlin_disintegration_compProd hν

/-- Single-space Rokhlin disintegration (product-set form) for a classical polymorphism
`IsClassicalPolymorphism ν μ₁ μ₂` with `ν : Measure (X × X)`. -/
theorem rokhlin_disintegration_prod_set_self {ν : Measure (X × X)} {μ₁ μ₂ : Measure X}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ν (A ×ˢ B) = ∫⁻ x₁ in A, forwardCondKernel ν x₁ B ∂μ₁ ∧
      ν (A ×ˢ B) = ∫⁻ x₂ in B, backwardCondKernel ν x₂ A ∂μ₂ :=
  rokhlin_disintegration_prod_set hν hA hB

/-- Single-space Rokhlin disintegration (`ℝ`-valued Bochner form) for a finite classical
polymorphism `IsClassicalPolymorphism ν μ₁ μ₂` with `ν : Measure (X × X)`. -/
theorem rokhlin_disintegration_real_prod_set_self {ν : Measure (X × X)} [IsFiniteMeasure ν]
    {μ₁ μ₂ : Measure X} (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ν.real (A ×ˢ B) = ∫ x₁ in A, (forwardCondKernel ν x₁).real B ∂μ₁ ∧
      ν.real (A ×ˢ B) = ∫ x₂ in B, (backwardCondKernel ν x₂).real A ∂μ₂ :=
  rokhlin_disintegration_real_prod_set hν hA hB

/-- Single-space almost-everywhere uniqueness of Rokhlin disintegration kernels for
`ν : Measure (X × X)`. -/
theorem rokhlin_disintegration_unique_self {ν : Measure (X × X)} {μ₁ μ₂ : Measure X}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    (κ₁ : Kernel X X) [IsFiniteKernel κ₁] (hκ₁ : μ₁ ⊗ₘ κ₁ = ν)
    (κ₂ : Kernel X X) [IsFiniteKernel κ₂] (hκ₂ : (μ₂ ⊗ₘ κ₂).map Prod.swap = ν) :
    κ₁ =ᵐ[μ₁] forwardCondKernel ν ∧ κ₂ =ᵐ[μ₂] backwardCondKernel ν :=
  rokhlin_disintegration_unique hν κ₁ hκ₁ κ₂ hκ₂

/-- Single-space almost-everywhere uniqueness of Rokhlin disintegration kernels from product-set
identities for `ν : Measure (X × X)`. -/
theorem rokhlin_disintegration_unique_of_prod_set_self {ν : Measure (X × X)} {μ₁ μ₂ : Measure X}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hν : IsClassicalPolymorphism ν μ₁ μ₂)
    (κ₁ : Kernel X X) [IsFiniteKernel κ₁]
    (hκ₁ : ∀ {A B : Set X}, MeasurableSet A → MeasurableSet B →
      ν (A ×ˢ B) = ∫⁻ x₁ in A, κ₁ x₁ B ∂μ₁)
    (κ₂ : Kernel X X) [IsFiniteKernel κ₂]
    (hκ₂ : ∀ {A B : Set X}, MeasurableSet A → MeasurableSet B →
      ν (A ×ˢ B) = ∫⁻ x₂ in B, κ₂ x₂ A ∂μ₂) :
    κ₁ =ᵐ[μ₁] forwardCondKernel ν ∧ κ₂ =ᵐ[μ₂] backwardCondKernel ν :=
  rokhlin_disintegration_unique_of_prod_set hν κ₁ hκ₁ κ₂ hκ₂

end SingleSpace

end Papers.arxiv_2407_11846
