module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "Characterization of
   probability distributions on some locally compact Abelian groups containing an element of
   order 2", arXiv:2405.20087, https://arxiv.org/abs/2405.20087, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128579. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20087/README.md.
-/

public import PaperLib.Analysis.Bochner.PontryaginSeparation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Characteristic Functions, Annihilators, and Conditional Symmetry on LCA Groups

This module establishes the foundational harmonic-analytic tools on locally compact Abelian (LCA)
groups used throughout Gennadiy Feldman, *Characterization of probability distributions on some
locally compact Abelian groups containing an element of order 2* (`arXiv:2405.20087`,
`main.tex`):

1. **Adjoint topological automorphisms and annihilators** (`negAut`, `adjointAut`, `annihilator`).
2. **Conditional symmetry and the Heyde functional equation** (`IsCondSymm`, `heydeEq`,
   `isCondSymm_iff_map_prod_neg`, `isCondSymm_iff_charFun_eq`, `heydeEq_iff_isCondSymm`).
3. **Support containment in annihilators** (`support_subset_annihilator_of_charFun_eq_one`,
   `ae_mem_annihilator_of_charFun_eq_one`).
4. **Conditional symmetry for `ξ₁ - ξ₂` given `ξ₁ + ξ₂` on second-countable LCA groups with a
   unique element of order `2`** (`heydeEq_negAut_iff_exists_orderTwo_factor`,
   `isCondSymm_sub_add_iff_exists_orderTwo_factor`).

All results are proved under standard Lean axioms using Gelfand–Raikov character separation,
Fourier–Stieltjes uniqueness, and Lusin–Souslin Borel measurability on Polish spaces.

## Main declarations

* `Papers.«arxiv-2405.20087».negAut`, `Papers.«arxiv-2405.20087».adjointAut`,
  `Papers.«arxiv-2405.20087».annihilator`, `Papers.«arxiv-2405.20087».isClosed_annihilator`.
* `Papers.«arxiv-2405.20087».IsCondSymm`, `Papers.«arxiv-2405.20087».isCondSymm_iff_map_prod_neg`,
  `Papers.«arxiv-2405.20087».heydeEq`, `Papers.«arxiv-2405.20087».heydeEq_iff_map_prod_neg`,
  `Papers.«arxiv-2405.20087».isCondSymm_iff_charFun_eq`,
  `Papers.«arxiv-2405.20087».isCondSymm_iff_heydeEq`,
  `Papers.«arxiv-2405.20087».isCondSymm_iff_charFun_eq_of_law`,
  `Papers.«arxiv-2405.20087».heydeEq_iff_isCondSymm`.
* `Papers.«arxiv-2405.20087».support_subset_annihilator_of_charFun_eq_one`,
  `Papers.«arxiv-2405.20087».ae_mem_annihilator_of_charFun_eq_one`.
* `Papers.«arxiv-2405.20087».heydeEq_negAut_iff_exists_orderTwo_factor`,
  `Papers.«arxiv-2405.20087».isCondSymm_sub_add_iff_exists_orderTwo_factor`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.20087`):
* Section 1 preliminaries (`main.tex:128-181`): `negAut`, `adjointAut`, `annihilator`,
  `isClosed_annihilator`.
* Lemma 2.1 (`\label{le1}`, `main.tex:188-212`): `IsCondSymm`, `heydeEq`,
  `isCondSymm_iff_charFun_eq`, `isCondSymm_iff_heydeEq`, `isCondSymm_iff_charFun_eq_of_law`,
  `heydeEq_iff_isCondSymm`.
* Lemma 2.3 (`\label{le6}`, `main.tex:230-233`): `support_subset_annihilator_of_charFun_eq_one`,
  `ae_mem_annihilator_of_charFun_eq_one`.
* Lemma 2.9 (`\label{le5}`, `main.tex:440-465`): `heydeEq_negAut_iff_exists_orderTwo_factor`,
  `isCondSymm_sub_add_iff_exists_orderTwo_factor`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_20087

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

/-! ### Part 1: Adjoint Topological Automorphisms and Annihilators -/

section AdjointAndAnnihilator

/-- Negation as a topological automorphism of an additive commutative group with continuous
negation. -/
def negAut (X : Type*) [AddCommGroup X] [TopologicalSpace X] [ContinuousNeg X] : X ≃ₜ+ X where
  toEquiv := Equiv.neg X
  map_add' := neg_add
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

/-- Definitional expansion of `negAut`. -/
theorem negAut_def (X : Type*) [AddCommGroup X] [TopologicalSpace X] [ContinuousNeg X] :
    negAut X = ⟨⟨Equiv.neg X, neg_add⟩, continuous_neg, continuous_neg⟩ := by rfl

/-- Evaluation of `negAut`. -/
@[simp]
theorem negAut_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X] [ContinuousNeg X] (x : X) :
    negAut X x = -x := by rfl

/-- `negAut` is its own inverse. -/
@[simp]
theorem negAut_symm (X : Type*) [AddCommGroup X] [TopologicalSpace X] [ContinuousNeg X] :
    (negAut X).symm = negAut X := by rfl

/-- The adjoint topological automorphism on `PontryaginDual (Multiplicative X)` induced by a
topological automorphism `α : X ≃ₜ+ X`, satisfying
`(adjointAut α χ) (Multiplicative.ofAdd x) = χ (Multiplicative.ofAdd (α x))`. -/
def adjointAut {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α : X ≃ₜ+ X) :
    PontryaginDual (Multiplicative X) ≃ₜ* PontryaginDual (Multiplicative X) where
  toFun := PontryaginDual.map (α : X →ₜ+ X).toMultiplicative
  invFun := PontryaginDual.map (α.symm : X →ₜ+ X).toMultiplicative
  left_inv χ := PontryaginDual.ext fun x ↦ by
    simp [PontryaginDual.map_apply]
  right_inv χ := PontryaginDual.ext fun x ↦ by
    simp [PontryaginDual.map_apply]
  map_mul' χ ψ := map_mul (PontryaginDual.map (α : X →ₜ+ X).toMultiplicative) χ ψ
  continuous_toFun := map_continuous (PontryaginDual.map (α : X →ₜ+ X).toMultiplicative)
  continuous_invFun := map_continuous (PontryaginDual.map (α.symm : X →ₜ+ X).toMultiplicative)

/-- Definitional expansion of `adjointAut` on characters. -/
theorem adjointAut_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α : X ≃ₜ+ X)
    (χ : PontryaginDual (Multiplicative X)) :
    adjointAut α χ = PontryaginDual.map (α : X →ₜ+ X).toMultiplicative χ := by rfl

/-- Evaluation of `adjointAut α χ` at `Multiplicative.ofAdd x`. -/
@[simp]
theorem adjointAut_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α : X ≃ₜ+ X)
    (χ : PontryaginDual (Multiplicative X)) (x : X) :
    (adjointAut α χ) (Multiplicative.ofAdd x) = χ (Multiplicative.ofAdd (α x)) := by
  simp [adjointAut, PontryaginDual.map_apply]

/-- Evaluation of `(adjointAut α).symm χ` at `Multiplicative.ofAdd x`. -/
@[simp]
theorem adjointAut_symm_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α : X ≃ₜ+ X)
    (χ : PontryaginDual (Multiplicative X)) (x : X) :
    ((adjointAut α).symm χ) (Multiplicative.ofAdd x) = χ (Multiplicative.ofAdd (α.symm x)) := by
  change (PontryaginDual.map (α.symm : X →ₜ+ X).toMultiplicative χ) (Multiplicative.ofAdd x) = _
  simp [PontryaginDual.map_apply]

/-- The inverse of `adjointAut α` is `adjointAut α.symm`. -/
theorem adjointAut_symm {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α : X ≃ₜ+ X) :
    (adjointAut α).symm = adjointAut α.symm :=
  ContinuousMulEquiv.ext fun _ ↦ PontryaginDual.ext fun _ ↦ rfl

/-- The adjoint of the identity topological automorphism is the identity. -/
@[simp]
theorem adjointAut_refl (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    adjointAut (ContinuousAddEquiv.refl X) =
      ContinuousMulEquiv.refl (PontryaginDual (Multiplicative X)) :=
  ContinuousMulEquiv.ext fun χ ↦ PontryaginDual.ext fun x ↦ by
    simp [adjointAut, PontryaginDual.map_apply]

/-- `adjointAut` is contravariant with respect to composition. -/
theorem adjointAut_trans {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α β : X ≃ₜ+ X) :
    adjointAut (α.trans β) = (adjointAut β).trans (adjointAut α) :=
  ContinuousMulEquiv.ext fun χ ↦ PontryaginDual.ext fun x ↦ by
    simp [adjointAut, PontryaginDual.map_apply]

/-- The adjoint of negation `negAut X` is character inversion `χ ↦ χ⁻¹`. -/
@[simp]
theorem adjointAut_neg {X : Type*} [AddCommGroup X] [TopologicalSpace X] [ContinuousNeg X]
    (χ : PontryaginDual (Multiplicative X)) :
    adjointAut (negAut X) χ = χ⁻¹ :=
  PontryaginDual.ext fun x ↦ by
    simp [adjointAut, PontryaginDual.map_apply, ofAdd_neg]

/-- The annihilator in `X` of a subset `H` of the Pontryagin dual
`PontryaginDual (Multiplicative X)`, consisting of all `x : X` paired trivially with every
character in `H`. -/
def annihilator (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    (H : Set (PontryaginDual (Multiplicative X))) : AddSubgroup X where
  carrier := {x : X | ∀ y ∈ H, y (Multiplicative.ofAdd x) = 1}
  zero_mem' y _ := by simp
  add_mem' {a b} ha hb y hy := by
    rw [ofAdd_add, map_mul, ha y hy, hb y hy, mul_one]
  neg_mem' {a} ha y hy := by
    rw [ofAdd_neg, map_inv, ha y hy, inv_one]

/-- Membership criterion for `annihilator`. -/
@[simp]
theorem mem_annihilator_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {H : Set (PontryaginDual (Multiplicative X))} {x : X} :
    x ∈ annihilator X H ↔ ∀ y ∈ H, y (Multiplicative.ofAdd x) = 1 := Iff.rfl

/-- The annihilator of any set of continuous characters is a closed subset of `X`. -/
theorem isClosed_annihilator (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    (H : Set (PontryaginDual (Multiplicative X))) :
    IsClosed (annihilator X H : Set X) := by
  have hEq : (annihilator X H : Set X) =
      ⋂ y ∈ H, (fun x : X ↦ y (Multiplicative.ofAdd x)) ⁻¹' ({1} : Set Circle) := by
    ext x
    simp [annihilator]
  rw [hEq]
  exact isClosed_biInter fun y _ ↦
    isClosed_singleton.preimage ((map_continuous y).comp continuous_ofAdd)

end AdjointAndAnnihilator

/-! ### Part 2: Conditional Symmetry and the Heyde Functional Equation -/

section CondSymmetry

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Symmetry of the conditional distribution of `L₂` given `L₁`: for `(P.map L₁)`-almost every
`x : X`, the regular conditional distribution `condDistrib L₂ L₁ P x` is invariant under
negation `x ↦ -x`. -/
def IsCondSymm {Ω : Type*} [MeasurableSpace Ω] (L₂ L₁ : Ω → X) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  have : StandardBorelSpace X := TopologicalSpace.standardBorelSpace_of_locallyCompactAddGroup
  ∀ᵐ x ∂(P.map L₁),
    (ProbabilityTheory.condDistrib L₂ L₁ P x).map Neg.neg =
      ProbabilityTheory.condDistrib L₂ L₁ P x

/-- Definitional expansion of `IsCondSymm`. -/
theorem isCondSymm_def {Ω : Type*} [MeasurableSpace Ω] (L₂ L₁ : Ω → X) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsCondSymm L₂ L₁ P ↔
      have : StandardBorelSpace X := TopologicalSpace.standardBorelSpace_of_locallyCompactAddGroup
      ∀ᵐ x ∂(P.map L₁),
        (ProbabilityTheory.condDistrib L₂ L₁ P x).map Neg.neg =
          ProbabilityTheory.condDistrib L₂ L₁ P x := Iff.rfl

/-- For measurable `L₁, L₂` under a finite measure `P`, conditional symmetry of `L₂` given `L₁` is
equivalent to equality of the joint laws of `(L₁, -L₂)` and `(L₁, L₂)`. -/
theorem isCondSymm_iff_map_prod_neg {Ω : Type*} [MeasurableSpace Ω] {L₂ L₁ : Ω → X}
    {P : Measure Ω} [IsFiniteMeasure P] (hL₁ : Measurable L₁) (hL₂ : Measurable L₂) :
    IsCondSymm L₂ L₁ P ↔
      P.map (fun ω ↦ (L₁ ω, -L₂ ω)) = P.map (fun ω ↦ (L₁ ω, L₂ ω)) := by
  have : StandardBorelSpace X := TopologicalSpace.standardBorelSpace_of_locallyCompactAddGroup
  have hcomp :
      ProbabilityTheory.condDistrib (fun ω ↦ -L₂ ω) L₁ P =ᵐ[P.map L₁]
        (ProbabilityTheory.condDistrib L₂ L₁ P).map Neg.neg :=
    ProbabilityTheory.condDistrib_comp hL₁.aemeasurable hL₂.aemeasurable measurable_neg
  have hiff₁ : IsCondSymm L₂ L₁ P ↔
      ProbabilityTheory.condDistrib (fun ω ↦ -L₂ ω) L₁ P =ᵐ[P.map L₁]
        ProbabilityTheory.condDistrib L₂ L₁ P := by
    constructor
    · intro h
      filter_upwards [hcomp, h] with x hx₁ hx₂
      rw [hx₁, Kernel.map_apply _ measurable_neg, hx₂]
    · intro h
      filter_upwards [hcomp, h] with x hx₁ hx₂
      rw [← Kernel.map_apply _ measurable_neg, ← hx₁, hx₂]
  have hneg : AEMeasurable (fun ω ↦ -L₂ ω) P := (measurable_neg.comp hL₂).aemeasurable
  rw [hiff₁, ProbabilityTheory.condDistrib_ae_eq_iff_measure_eq_compProd hL₁.aemeasurable hneg,
    ProbabilityTheory.compProd_map_condDistrib hL₁.aemeasurable hL₂.aemeasurable]

/-- The Heyde functional equation for a pair of measures `μ₁, μ₂` on `X` with respect to a
topological automorphism `α : X ≃ₜ+ X`:
`μ₁.pontryaginCharFun (u * v) * μ₂.pontryaginCharFun (u * adjointAut α v) =`
`μ₁.pontryaginCharFun (u * v⁻¹) * μ₂.pontryaginCharFun (u * (adjointAut α v)⁻¹)`. -/
def heydeEq {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [MeasurableSpace Y]
    (α : Y ≃ₜ+ Y) (μ₁ μ₂ : Measure Y) : Prop :=
  ∀ u v : PontryaginDual (Multiplicative Y),
    μ₁.pontryaginCharFun (u * v) * μ₂.pontryaginCharFun (u * adjointAut α v) =
      μ₁.pontryaginCharFun (u * v⁻¹) * μ₂.pontryaginCharFun (u * (adjointAut α v)⁻¹)

/-- Definitional expansion of `heydeEq`. -/
theorem heydeEq_def {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [MeasurableSpace Y]
    (α : Y ≃ₜ+ Y) (μ₁ μ₂ : Measure Y) :
    heydeEq α μ₁ μ₂ ↔
      ∀ u v : PontryaginDual (Multiplicative Y),
        μ₁.pontryaginCharFun (u * v) * μ₂.pontryaginCharFun (u * adjointAut α v) =
          μ₁.pontryaginCharFun (u * v⁻¹) * μ₂.pontryaginCharFun (u * (adjointAut α v)⁻¹) :=
  Iff.rfl

private def linearFormsPos (α : X ≃ₜ+ X) : (X × X) →ₜ+ (X × X) where
  toFun p := (p.1 + p.2, p.1 + α p.2)
  map_zero' := by simp
  map_add' p q := by ext <;> simp [map_add] <;> abel
  continuous_toFun :=
    (continuous_fst.add continuous_snd).prodMk
      (continuous_fst.add ((map_continuous α).comp continuous_snd))

private def linearFormsNeg (α : X ≃ₜ+ X) : (X × X) →ₜ+ (X × X) where
  toFun p := (p.1 + p.2, -(p.1 + α p.2))
  map_zero' := by simp
  map_add' p q := by ext <;> simp [map_add] <;> abel
  continuous_toFun :=
    (continuous_fst.add continuous_snd).prodMk
      ((continuous_fst.add ((map_continuous α).comp continuous_snd)).neg)

omit [LocallyCompactSpace X] [T2Space X] in
private lemma pontryaginCharFun_map_linearFormsPos (α : X ≃ₜ+ X) (μ₁ μ₂ : Measure X)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (χ : PontryaginDual (Multiplicative (X × X))) :
    ((μ₁.prod μ₂).map (linearFormsPos α)).pontryaginCharFun χ =
      μ₁.pontryaginCharFun
          (PontryaginDual.map (ContinuousAddMonoidHom.inl X X).toMultiplicative χ *
            PontryaginDual.map (ContinuousAddMonoidHom.inr X X).toMultiplicative χ) *
        μ₂.pontryaginCharFun
          (PontryaginDual.map (ContinuousAddMonoidHom.inl X X).toMultiplicative χ *
            adjointAut α
              (PontryaginDual.map (ContinuousAddMonoidHom.inr X X).toMultiplicative χ)) := by
  rw [Measure.pontryaginCharFun_map, Measure.pontryaginCharFun_prod]
  congr 2
  · refine PontryaginDual.ext fun x ↦ ?_
    simp only [PontryaginDual.map_apply, ContinuousAddMonoidHom.toMultiplicative_apply_apply,
      toAdd_ofAdd, PontryaginDual.mul_apply]
    change χ (Multiplicative.ofAdd (x.toAdd + 0, x.toAdd + α 0)) =
      χ (Multiplicative.ofAdd (x.toAdd, (0 : X))) * χ (Multiplicative.ofAdd ((0 : X), x.toAdd))
    rw [← map_mul, ← ofAdd_add]
    exact congrArg (fun p : X × X ↦ χ (Multiplicative.ofAdd p)) (by ext <;> simp)
  · refine PontryaginDual.ext fun x ↦ ?_
    simp only [PontryaginDual.map_apply, ContinuousAddMonoidHom.toMultiplicative_apply_apply,
      toAdd_ofAdd, PontryaginDual.mul_apply, adjointAut_def, ContinuousAddMonoidHom.coe_coe]
    change χ (Multiplicative.ofAdd (0 + x.toAdd, 0 + α x.toAdd)) =
      χ (Multiplicative.ofAdd (x.toAdd, (0 : X))) *
        χ (Multiplicative.ofAdd ((0 : X), α x.toAdd))
    rw [← map_mul, ← ofAdd_add]
    exact congrArg (fun p : X × X ↦ χ (Multiplicative.ofAdd p)) (by ext <;> simp)

omit [LocallyCompactSpace X] [T2Space X] in
private lemma pontryaginCharFun_map_linearFormsNeg (α : X ≃ₜ+ X) (μ₁ μ₂ : Measure X)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (χ : PontryaginDual (Multiplicative (X × X))) :
    ((μ₁.prod μ₂).map (linearFormsNeg α)).pontryaginCharFun χ =
      μ₁.pontryaginCharFun
          (PontryaginDual.map (ContinuousAddMonoidHom.inl X X).toMultiplicative χ *
            (PontryaginDual.map (ContinuousAddMonoidHom.inr X X).toMultiplicative χ)⁻¹) *
        μ₂.pontryaginCharFun
          (PontryaginDual.map (ContinuousAddMonoidHom.inl X X).toMultiplicative χ *
            (adjointAut α
              (PontryaginDual.map (ContinuousAddMonoidHom.inr X X).toMultiplicative χ))⁻¹) := by
  rw [Measure.pontryaginCharFun_map, Measure.pontryaginCharFun_prod]
  congr 2
  · refine PontryaginDual.ext fun x ↦ ?_
    simp only [PontryaginDual.map_apply, ContinuousAddMonoidHom.toMultiplicative_apply_apply,
      toAdd_ofAdd, PontryaginDual.mul_apply, PontryaginDual.inv_apply]
    change χ (Multiplicative.ofAdd (x.toAdd + 0, -(x.toAdd + α 0))) =
      χ (Multiplicative.ofAdd (x.toAdd, (0 : X))) *
        (χ (Multiplicative.ofAdd ((0 : X), x.toAdd)))⁻¹
    rw [← map_inv, ← ofAdd_neg, ← map_mul, ← ofAdd_add]
    exact congrArg (fun p : X × X ↦ χ (Multiplicative.ofAdd p)) (by ext <;> simp)
  · refine PontryaginDual.ext fun x ↦ ?_
    simp only [PontryaginDual.map_apply, ContinuousAddMonoidHom.toMultiplicative_apply_apply,
      toAdd_ofAdd, PontryaginDual.mul_apply, PontryaginDual.inv_apply, adjointAut_def,
      ContinuousAddMonoidHom.coe_coe]
    change χ (Multiplicative.ofAdd (0 + x.toAdd, -(0 + α x.toAdd))) =
      χ (Multiplicative.ofAdd (x.toAdd, (0 : X))) *
        (χ (Multiplicative.ofAdd ((0 : X), α x.toAdd)))⁻¹
    rw [← map_inv, ← ofAdd_neg, ← map_mul, ← ofAdd_add]
    exact congrArg (fun p : X × X ↦ χ (Multiplicative.ofAdd p)) (by ext <;> simp)

private def prodChar (u v : PontryaginDual (Multiplicative X)) :
    PontryaginDual (Multiplicative (X × X)) :=
  PontryaginDual.map (ContinuousAddMonoidHom.fst X X).toMultiplicative u *
    PontryaginDual.map (ContinuousAddMonoidHom.snd X X).toMultiplicative v

omit [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
private lemma map_inl_prodChar (u v : PontryaginDual (Multiplicative X)) :
    PontryaginDual.map (ContinuousAddMonoidHom.inl X X).toMultiplicative (prodChar u v) = u :=
  PontryaginDual.ext fun x ↦ by
    simp [prodChar, PontryaginDual.map_apply]

omit [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
private lemma map_inr_prodChar (u v : PontryaginDual (Multiplicative X)) :
    PontryaginDual.map (ContinuousAddMonoidHom.inr X X).toMultiplicative (prodChar u v) = v :=
  PontryaginDual.ext fun x ↦ by
    simp [prodChar, PontryaginDual.map_apply]

/-- For finite measures `μ₁, μ₂` on a second-countable LCA group `X`, the Heyde functional
equation `heydeEq α μ₁ μ₂` holds if and only if the pushforwards of `μ₁.prod μ₂` under
`(x, y) ↦ (x + y, -(x + α y))` and `(x, y) ↦ (x + y, x + α y)` coincide. -/
theorem heydeEq_iff_map_prod_neg (α : X ≃ₜ+ X) (μ₁ μ₂ : Measure X)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    heydeEq α μ₁ μ₂ ↔
      (μ₁.prod μ₂).map (fun p : X × X ↦ (p.1 + p.2, -(p.1 + α p.2))) =
        (μ₁.prod μ₂).map (fun p : X × X ↦ (p.1 + p.2, p.1 + α p.2)) := by
  change heydeEq α μ₁ μ₂ ↔
    (μ₁.prod μ₂).map (linearFormsNeg α) = (μ₁.prod μ₂).map (linearFormsPos α)
  constructor
  · intro h
    refine Measure.ext_of_forall_pontryaginCharFun_eq fun χ ↦ ?_
    rw [pontryaginCharFun_map_linearFormsNeg, pontryaginCharFun_map_linearFormsPos]
    exact (h _ _).symm
  · intro h u v
    have hχ := congrArg (fun ν : Measure (X × X) ↦ ν.pontryaginCharFun (prodChar u v)) h
    rw [pontryaginCharFun_map_linearFormsNeg, pontryaginCharFun_map_linearFormsPos,
      map_inl_prodChar, map_inr_prodChar] at hχ
    exact hχ.symm

/-- For measurable independent random variables `ξ₁, ξ₂` on a probability space `(Ω, P)` taking
values in a second-countable LCA group `X`, and a topological automorphism `α : X ≃ₜ+ X`, the
conditional distribution of `ξ₁ + α ∘ ξ₂` given `ξ₁ + ξ₂` is symmetric if and only if the
characteristic functions of `P.map ξ₁` and `P.map ξ₂` satisfy the Heyde functional equation. -/
theorem isCondSymm_iff_charFun_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (α : X ≃ₜ+ X) {ξ₁ ξ₂ : Ω → X}
    (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P) :
    IsCondSymm (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      ∀ u v : PontryaginDual (Multiplicative X),
        (P.map ξ₁).pontryaginCharFun (u * v) *
            (P.map ξ₂).pontryaginCharFun (u * adjointAut α v) =
          (P.map ξ₁).pontryaginCharFun (u * v⁻¹) *
            (P.map ξ₂).pontryaginCharFun (u * (adjointAut α v)⁻¹) := by
  have hL₁ : Measurable (fun ω ↦ ξ₁ ω + ξ₂ ω) := hξ₁.add hξ₂
  have hL₂ : Measurable (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) :=
    hξ₁.add ((map_continuous α).measurable.comp hξ₂)
  have hprod : P.map (fun ω ↦ (ξ₁ ω, ξ₂ ω)) = (P.map ξ₁).prod (P.map ξ₂) :=
    hindep.map_prod_eq_prod_map_map hξ₁.aemeasurable hξ₂.aemeasurable
  have hmapPos :
      P.map (fun ω ↦ (ξ₁ ω + ξ₂ ω, ξ₁ ω + α (ξ₂ ω))) =
        ((P.map ξ₁).prod (P.map ξ₂)).map (linearFormsPos α) := by
    rw [← hprod, Measure.map_map (map_continuous (linearFormsPos α)).measurable (hξ₁.prodMk hξ₂)]
    rfl
  have hmapNeg :
      P.map (fun ω ↦ (ξ₁ ω + ξ₂ ω, -(ξ₁ ω + α (ξ₂ ω)))) =
        ((P.map ξ₁).prod (P.map ξ₂)).map (linearFormsNeg α) := by
    rw [← hprod, Measure.map_map (map_continuous (linearFormsNeg α)).measurable (hξ₁.prodMk hξ₂)]
    rfl
  have : IsFiniteMeasure (P.map ξ₁) := Measure.isFiniteMeasure_map P ξ₁
  have : IsFiniteMeasure (P.map ξ₂) := Measure.isFiniteMeasure_map P ξ₂
  rw [isCondSymm_iff_map_prod_neg hL₁ hL₂, hmapNeg, hmapPos]
  exact (heydeEq_iff_map_prod_neg α (P.map ξ₁) (P.map ξ₂)).symm

/-- Equivalent phrasing of `isCondSymm_iff_charFun_eq` in terms of `heydeEq`. -/
theorem isCondSymm_iff_heydeEq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (α : X ≃ₜ+ X) {ξ₁ ξ₂ : Ω → X}
    (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P) :
    IsCondSymm (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      heydeEq α (P.map ξ₁) (P.map ξ₂) :=
  isCondSymm_iff_charFun_eq α hξ₁ hξ₂ hindep

/-- Conditional symmetry on the canonical product probability space `(X × X, μ₁.prod μ₂)` is
equivalent to the Heyde functional equation for `μ₁` and `μ₂`. -/
theorem isCondSymm_iff_charFun_eq_of_law (α : X ≃ₜ+ X) (μ₁ μ₂ : Measure X)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsCondSymm (fun p : X × X ↦ p.1 + α p.2) (fun p : X × X ↦ p.1 + p.2) (μ₁.prod μ₂) ↔
      ∀ u v : PontryaginDual (Multiplicative X),
        μ₁.pontryaginCharFun (u * v) * μ₂.pontryaginCharFun (u * adjointAut α v) =
          μ₁.pontryaginCharFun (u * v⁻¹) * μ₂.pontryaginCharFun (u * (adjointAut α v)⁻¹) := by
  have hindep : IndepFun (Prod.fst : X × X → X) Prod.snd (μ₁.prod μ₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp)
  simpa using isCondSymm_iff_charFun_eq α measurable_fst measurable_snd hindep

/-- The Heyde functional equation `heydeEq α μ₁ μ₂` holds for probability measures `μ₁, μ₂` if and
only if `p ↦ p.1 + α p.2` is conditionally symmetric given `p ↦ p.1 + p.2` under `μ₁.prod μ₂`. -/
theorem heydeEq_iff_isCondSymm (α : X ≃ₜ+ X) (μ₁ μ₂ : Measure X)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    heydeEq α μ₁ μ₂ ↔
      IsCondSymm (fun p : X × X ↦ p.1 + α p.2) (fun p : X × X ↦ p.1 + p.2) (μ₁.prod μ₂) :=
  (isCondSymm_iff_charFun_eq_of_law α μ₁ μ₂).symm

end CondSymmetry

/-! ### Part 3: Support Containment in Annihilators -/

section SupportAnnihilator

/-- If a probability measure `μ` on an additive topological group `X` has characteristic function
equal to `1` on a subset `H` of the Pontryagin dual, then the topological support of `μ` is
contained in the annihilator `annihilator X H`. -/
theorem support_subset_annihilator_of_charFun_eq_one {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {H : Set (PontryaginDual (Multiplicative X))} {μ : Measure X} [IsProbabilityMeasure μ]
    (h : ∀ y ∈ H, μ.pontryaginCharFun y = 1) :
    μ.support ⊆ (annihilator X H : Set X) :=
  fun _ hx y hy ↦ Measure.support_subset_of_pontryaginCharFun_eq_one μ hx y (h y hy)

/-- On a second-countable additive topological group `X`, if a probability measure `μ` has
characteristic function equal to `1` on a subset `H` of the Pontryagin dual, then `μ` is
concentrated on `annihilator X H`. -/
theorem ae_mem_annihilator_of_charFun_eq_one {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {H : Set (PontryaginDual (Multiplicative X))} {μ : Measure X} [IsProbabilityMeasure μ]
    (h : ∀ y ∈ H, μ.pontryaginCharFun y = 1) :
    μ ((annihilator X H : Set X)ᶜ) = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr (support_subset_annihilator_of_charFun_eq_one h))
    Measure.measure_compl_support

end SupportAnnihilator

/-! ### Part 4: Conditional Symmetry for `ξ₁ - ξ₂` Given `ξ₁ + ξ₂` with Unique Order-2 Element -/

section OrderTwoHelpers

private lemma zmultiples_coe_eq_pair {G : Type*} [AddCommGroup G] {p : G} (hp_two : p + p = 0) :
    (AddSubgroup.zmultiples p : Set G) = {0, p} := by
  ext x
  simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left
      rw [add_zsmul, ← zsmul_add, hp_two, smul_zero]
    · right
      rw [add_zsmul, two_mul, add_zsmul, ← zsmul_add, hp_two, smul_zero, zero_add, one_zsmul]
  · rintro (h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩

private lemma add_p_involutive {G : Type*} [AddCommGroup G] {p : G} (hp_two : p + p = 0) (x : G) :
    x + p + p = x := by
  rw [add_assoc, hp_two, add_zero]

private lemma image_add_p_eq_preimage {G : Type*} [AddCommGroup G] {p : G} (hp_two : p + p = 0)
    (E : Set G) : (· + p) '' E = (· + p) ⁻¹' E := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y + p + p ∈ E
    rwa [add_p_involutive hp_two]
  · intro hx
    exact ⟨x + p, hx, add_p_involutive hp_two x⟩

private lemma charFun_mul_eq_mul_inv_of_supported_orderTwo {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [MeasurableSpace X] {p : X} (hp_two : p + p = 0)
    {δ : Measure X} (hδ : δ (AddSubgroup.zmultiples p : Set X)ᶜ = 0)
    (u v : PontryaginDual (Multiplicative X)) :
    δ.pontryaginCharFun (u * v) = δ.pontryaginCharFun (u * v⁻¹) := by
  rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂δ, x ∈ ({0, p} : Set X) := by
    rw [← zmultiples_coe_eq_pair hp_two]
    exact mem_ae_iff.mpr hδ
  filter_upwards [hae] with x hx
  have hneg : -x = x := by
    rcases hx with rfl | rfl
    · simp
    · exact neg_eq_of_add_eq_zero_left hp_two
  have hv : v⁻¹ (Multiplicative.ofAdd x) = v (Multiplicative.ofAdd x) := by
    rw [PontryaginDual.inv_apply, ← map_inv, ← ofAdd_neg, hneg]
  change ((u * v) (Multiplicative.ofAdd x) : ℂ) = ((u * v⁻¹) (Multiplicative.ofAdd x) : ℂ)
  rw [PontryaginDual.mul_apply, PontryaginDual.mul_apply, hv]

private def doubleHom (X : Type*) [AddCommGroup X] [TopologicalSpace X] [ContinuousAdd X] :
    X →ₜ+ X where
  toFun x := x + x
  map_zero' := add_zero 0
  map_add' x y := by abel
  continuous_toFun := continuous_id.add continuous_id

private lemma doubleHom_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X] [ContinuousAdd X]
    (x : X) : doubleHom X x = x + x := rfl

private lemma doubleHom_add_p {X : Type*} [AddCommGroup X] [TopologicalSpace X] [ContinuousAdd X]
    {p : X} (hp_two : p + p = 0) (x : X) : doubleHom X (x + p) = doubleHom X x := by
  change (x + p) + (x + p) = x + x
  calc (x + p) + (x + p) = (x + x) + (p + p) := by abel
    _ = x + x := by rw [hp_two, add_zero]

private lemma doubleHom_injOn_selector {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [ContinuousAdd X] {p : X} (hp_uniq : ∀ x : X, x ≠ 0 → x + x = 0 → x = p)
    {A : Set X} (hA_flip : ∀ x : X, x + p ∈ A ↔ x ∉ A) :
    InjOn (doubleHom X) A := by
  intro x hx y hy hxy
  have hdiff : (x - y) + (x - y) = 0 := by
    have : x + x = y + y := hxy
    calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
      _ = 0 := sub_eq_zero.mpr this
  by_cases h0 : x - y = 0
  · exact sub_eq_zero.mp h0
  · exfalso
    have hxp : x = y + p := by
      rw [← hp_uniq (x - y) h0 hdiff]
      abel
    exact (hA_flip y).mp (hxp ▸ hx) hy

private lemma preimage_image_doubleHom_inter {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [ContinuousAdd X] {p : X} (hp_two : p + p = 0)
    (hp_uniq : ∀ x : X, x ≠ 0 → x + x = 0 → x = p)
    {A : Set X} (hA_flip : ∀ x : X, x + p ∈ A ↔ x ∉ A) {E : Set X} (hEA : E ⊆ A) :
    (doubleHom X ⁻¹' (doubleHom X '' E)) ∩ A = E ∧
      (doubleHom X ⁻¹' (doubleHom X '' E)) ∩ Aᶜ = (· + p) '' E := by
  have hinj := doubleHom_injOn_selector hp_uniq hA_flip
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨y, hyE, hyx⟩, hxA⟩
      rwa [← hinj (hEA hyE) hxA hyx]
    · intro hxE
      exact ⟨⟨x, hxE, rfl⟩, hEA hxE⟩
  · ext x
    constructor
    · rintro ⟨⟨y, hyE, hyx⟩, hxA⟩
      have hdiff : (x - y) + (x - y) = 0 := by
        have : y + y = x + x := hyx
        calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
          _ = 0 := sub_eq_zero.mpr this.symm
      by_cases h0 : x - y = 0
      · exact absurd (sub_eq_zero.mp h0 ▸ hEA hyE) hxA
      · refine ⟨y, hyE, ?_⟩
        dsimp only
        rw [← hp_uniq (x - y) h0 hdiff, add_sub_cancel]
    · rintro ⟨y, hyE, rfl⟩
      exact ⟨⟨y, hyE, (doubleHom_add_p hp_two y).symm⟩,
        fun hmem ↦ (hA_flip y).mp hmem (hEA hyE)⟩

private lemma shift_preimage_doubleHom_inter {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [ContinuousAdd X] {p : X} (hp_two : p + p = 0)
    {A : Set X} (hA_flip : ∀ x : X, x + p ∈ A ↔ x ∉ A) (B : Set X) :
    (· + p) '' (doubleHom X ⁻¹' B ∩ A) = doubleHom X ⁻¹' B ∩ Aᶜ := by
  ext x
  rw [image_add_p_eq_preimage hp_two]
  simp only [mem_preimage, mem_inter_iff, mem_compl_iff, doubleHom_add_p hp_two, hA_flip]

private lemma psi_fiber {G : Type*} [AddCommGroup G] {p : G} (hp_two : p + p = 0)
    (hp_uniq : ∀ x : G, x ≠ 0 → x + x = 0 → x = p) (q q' : G × G) :
    (q.1 + q.2, q.1 - q.2) = (q'.1 + q'.2, q'.1 - q'.2) ↔
      q' = q ∨ q' = (q.1 + p, q.2 + p) := by
  constructor
  · intro hq
    have h1 : q.1 + q.2 = q'.1 + q'.2 := congrArg Prod.fst hq
    have h2 : q.1 - q.2 = q'.1 - q'.2 := congrArg Prod.snd hq
    have h2x : (q'.1 - q.1) + (q'.1 - q.1) = 0 := by
      calc (q'.1 - q.1) + (q'.1 - q.1)
          = ((q'.1 + q'.2) - (q.1 + q.2)) + ((q'.1 - q'.2) - (q.1 - q.2)) := by abel
        _ = 0 + 0 := by rw [h1, h2, sub_self, sub_self]
        _ = 0 := add_zero 0
    by_cases hx : q'.1 - q.1 = 0
    · left
      have hx1 : q'.1 = q.1 := sub_eq_zero.mp hx
      rw [hx1] at h1
      exact Prod.ext hx1 (add_left_cancel h1).symm
    · right
      have hx1 : q'.1 = q.1 + p := by
        rw [← hp_uniq (q'.1 - q.1) hx h2x]
        abel
      have hx2 : q'.2 = q.2 + p := by
        rw [hx1] at h1
        calc q'.2 = (q.1 + p + q'.2) - q.1 + p := by
              rw [show (q.1 + p + q'.2) - q.1 + p = q'.2 + (p + p) by abel, hp_two, add_zero]
          _ = (q.1 + q.2) - q.1 + p := by rw [← h1]
          _ = q.2 + p := by abel
      exact Prod.ext hx1 hx2
  · rintro (rfl | rfl)
    · rfl
    · ext
      · calc q.1 + q.2 = (q.1 + q.2) + 0 := (add_zero _).symm
          _ = (q.1 + q.2) + (p + p) := by rw [hp_two]
          _ = (q.1 + p) + (q.2 + p) := by abel
      · exact (add_sub_add_right_eq_sub q.1 q.2 p).symm

private lemma split_selector_parts {G : Type*} [AddCommGroup G] {p : G} (hp_two : p + p = 0)
    {A : Set G} (hA_flip : ∀ x : G, x + p ∈ A ↔ x ∉ A) (S : Set G) :
    (· + p) '' (((· + p) ⁻¹' S) ∩ A) = S ∩ Aᶜ ∧
      S = (S ∩ A) ∪ ((· + p) '' (((· + p) ⁻¹' S) ∩ A)) ∧
      (· + p) ⁻¹' S = ((· + p) '' (S ∩ A)) ∪ (((· + p) ⁻¹' S) ∩ A) := by
  have h2 : (· + p) '' (((· + p) ⁻¹' S) ∩ A) = S ∩ Aᶜ := by
    ext x
    rw [image_add_p_eq_preimage hp_two]
    simp [add_p_involutive hp_two, hA_flip x]
  have h1 : (· + p) '' (S ∩ A) = ((· + p) ⁻¹' S) ∩ Aᶜ := by
    ext x
    rw [image_add_p_eq_preimage hp_two]
    simp [hA_flip x]
  refine ⟨h2, ?_, ?_⟩
  · rw [h2]; exact (inter_union_compl S A).symm
  · rw [h1, union_comm]; exact (inter_union_compl ((· + p) ⁻¹' S) A).symm

end OrderTwoHelpers

section OrderTwoFactor

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] in
private lemma restrict_doubleHom_real_add_compl {A : Set X} (hA_meas : MeasurableSet A)
    (ρ : Measure X) [IsFiniteMeasure ρ] {B : Set X} (hB : MeasurableSet B) :
    ((ρ.restrict A).map (doubleHom X)).real B + ((ρ.restrict Aᶜ).map (doubleHom X)).real B =
      (ρ.map (doubleHom X)).real B := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.map_apply (map_continuous (doubleHom X)).measurable hB,
    Measure.map_apply (map_continuous (doubleHom X)).measurable hB,
    Measure.map_apply (map_continuous (doubleHom X)).measurable hB,
    ← add_apply, Measure.restrict_add_restrict_compl hA_meas]

private lemma map_doubleHom_eq_of_heydeEq_negAut {τ₁ τ₂ : Measure X}
    [IsProbabilityMeasure τ₁] [IsProbabilityMeasure τ₂]
    (h : heydeEq (negAut X) τ₁ τ₂) :
    τ₁.map (doubleHom X) = τ₂.map (doubleHom X) := by
  refine Measure.ext_of_forall_pontryaginCharFun_eq fun u ↦ ?_
  have hu : PontryaginDual.map (doubleHom X).toMultiplicative u = u * u :=
    PontryaginDual.ext fun x ↦ by
      simp [PontryaginDual.map_apply, doubleHom_apply, ofAdd_add]
  rw [Measure.pontryaginCharFun_map, Measure.pontryaginCharFun_map, hu]
  have hspec := h u u
  rw [adjointAut_neg, mul_inv_cancel, inv_inv, Measure.pontryaginCharFun_one,
    Measure.pontryaginCharFun_one, probReal_univ, probReal_univ, Complex.ofReal_one,
    mul_one, one_mul] at hspec
  exact hspec

omit [SecondCountableTopology X] in
private lemma exists_orderTwo_selector {p : X} (hp_ne : p ≠ 0) (hp_two : p + p = 0) :
    ∃ (χ₀ : PontryaginDual (Multiplicative X)) (A : Set X),
      (χ₀ (Multiplicative.ofAdd p) : ℂ) = -1 ∧
      MeasurableSet A ∧
      ∀ x : X, x + p ∈ A ↔ x ∉ A := by
  obtain ⟨χ₀, hχ₀_ne⟩ := PontryaginDual.exists_ne_one_of_ne_zero hp_ne
  have hχ₀_sq : (χ₀ (Multiplicative.ofAdd p) : ℂ) ^ 2 = 1 := by
    rw [sq, ← Circle.coe_mul, ← map_mul, ← ofAdd_add, hp_two, ofAdd_zero, map_one, Circle.coe_one]
  have hχ₀_neg : (χ₀ (Multiplicative.ofAdd p) : ℂ) = -1 := by
    rcases sq_eq_one_iff.mp hχ₀_sq with h1 | hm1
    · exact absurd (Subtype.ext h1) hχ₀_ne
    · exact hm1
  have hshift : ∀ x : X,
      (χ₀ (Multiplicative.ofAdd (x + p)) : ℂ) = -(χ₀ (Multiplicative.ofAdd x) : ℂ) := fun x ↦ by
    rw [ofAdd_add, map_mul, Circle.coe_mul, hχ₀_neg, mul_neg_one]
  let A : Set X :=
    {x : X | 0 < (χ₀ (Multiplicative.ofAdd x) : ℂ).im ∨ (χ₀ (Multiplicative.ofAdd x) : ℂ) = 1}
  have hcont : Continuous (fun x : X ↦ (χ₀ (Multiplicative.ofAdd x) : ℂ)) :=
    continuous_subtype_val.comp ((map_continuous χ₀).comp continuous_ofAdd)
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp hcont)).measurableSet.union
      (isClosed_singleton.preimage hcont).measurableSet
  refine ⟨χ₀, A, hχ₀_neg, hA_meas, fun x ↦ ?_⟩
  set z : Circle := χ₀ (Multiplicative.ofAdd x) with hz_def
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply, ← sq, ← sq] at hns
    exact hns
  change (0 < (χ₀ (Multiplicative.ofAdd (x + p)) : ℂ).im ∨
      (χ₀ (Multiplicative.ofAdd (x + p)) : ℂ) = 1) ↔
    ¬ (0 < (z : ℂ).im ∨ (z : ℂ) = 1)
  rw [hshift x, ← hz_def, Complex.neg_im]
  constructor
  · rintro (hpos | heq) (hpos' | heq')
    · linarith
    · rw [heq', Complex.one_im] at hpos; linarith
    · have : (-(z : ℂ)).im = (1 : ℂ).im := congrArg Complex.im heq
      rw [Complex.neg_im, Complex.one_im] at this
      linarith
    · rw [heq'] at heq; norm_num at heq
  · intro hnot
    push Not at hnot
    rcases lt_or_eq_of_le hnot.1 with hlt | him
    · exact Or.inl (by linarith)
    · right
      rw [him, zero_pow two_ne_zero, add_zero] at hnorm
      rcases sq_eq_one_iff.mp hnorm with hre | hre
      · exact absurd (Complex.ext hre him) hnot.2
      · rw [neg_eq_iff_eq_neg]
        exact Complex.ext (by simpa using hre) (by simpa using him)

private lemma exists_set_diff_ne_zero_of_charFun_ne_zero {p : X} (hp_two : p + p = 0)
    (hp_uniq : ∀ x : X, x ≠ 0 → x + x = 0 → x = p)
    {χ₀ : PontryaginDual (Multiplicative X)} (hχ₀_neg : (χ₀ (Multiplicative.ofAdd p) : ℂ) = -1)
    {A : Set X} (hA_meas : MeasurableSet A) (hA_flip : ∀ x : X, x + p ∈ A ↔ x ∉ A)
    {τ : Measure X} [IsFiniteMeasure τ] (hτ_ne : τ.pontryaginCharFun χ₀ ≠ 0) :
    ∃ B : Set X, MeasurableSet B ∧
      ((τ.restrict A).map (doubleHom X)).real B -
        ((τ.restrict Aᶜ).map (doubleHom X)).real B ≠ 0 := by
  by_contra! hzero
  have hinj := doubleHom_injOn_selector hp_uniq hA_flip
  have : PolishSpace X := TopologicalSpace.polishSpace_of_locallyCompactAddGroup
  have hE_eq : ∀ E : Set X, MeasurableSet E → E ⊆ A → τ E = τ ((· + p) '' E) := by
    intro E hE hEA
    have hB_meas : MeasurableSet (doubleHom X '' E) :=
      hE.image_of_continuousOn_injOn (map_continuous (doubleHom X)).continuousOn (hinj.mono hEA)
    have hpre := preimage_image_doubleHom_inter hp_two hp_uniq hA_flip hEA
    have hmeas_eq : ((τ.restrict A).map (doubleHom X)) (doubleHom X '' E) =
        ((τ.restrict Aᶜ).map (doubleHom X)) (doubleHom X '' E) :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (sub_eq_zero.mp (hzero (doubleHom X '' E) hB_meas))
    rw [Measure.map_apply (map_continuous (doubleHom X)).measurable hB_meas,
      Measure.map_apply (map_continuous (doubleHom X)).measurable hB_meas,
      Measure.restrict_apply ((map_continuous (doubleHom X)).measurable hB_meas),
      Measure.restrict_apply ((map_continuous (doubleHom X)).measurable hB_meas),
      hpre.1, hpre.2] at hmeas_eq
    exact hmeas_eq
  have hshift_eq : τ.map (· + p) = τ := by
    ext S hS
    rw [Measure.map_apply (continuous_add_const p).measurable hS]
    let E₁ : Set X := S ∩ A
    let E₂ : Set X := ((· + p) ⁻¹' S) ∩ A
    have hE₁_meas : MeasurableSet E₁ := hS.inter hA_meas
    have hE₂_meas : MeasurableSet E₂ := ((continuous_add_const p).measurable hS).inter hA_meas
    obtain ⟨hE₂_img, hS_split, hpre_split⟩ := split_selector_parts hp_two hA_flip S
    have hdisj₁ : Disjoint ((· + p) '' E₁) E₂ := by
      rw [Set.disjoint_left]
      rintro x ⟨y, hy, rfl⟩ hx₂
      exact (hA_flip y).mp hx₂.2 hy.2
    have hdisj₂ : Disjoint E₁ ((· + p) '' E₂) := by
      rw [hE₂_img]; exact disjoint_compl_right.mono inter_subset_right inter_subset_right
    have hE₂'_meas : MeasurableSet ((· + p) '' E₂) := by
      rw [hE₂_img]; exact hS.inter hA_meas.compl
    rw [hpre_split, measure_union hdisj₁ hE₂_meas,
      ← hE_eq E₁ hE₁_meas inter_subset_right, hE_eq E₂ hE₂_meas inter_subset_right,
      ← measure_union hdisj₂ hE₂'_meas, ← hS_split]
  have hcont_χ₀ : Continuous (fun x : X ↦ (χ₀ (Multiplicative.ofAdd x) : ℂ)) :=
    continuous_subtype_val.comp ((map_continuous χ₀).comp continuous_ofAdd)
  have hchar : τ.pontryaginCharFun χ₀ = -τ.pontryaginCharFun χ₀ := by
    have hmap := congrArg (fun ν : Measure X ↦ ν.pontryaginCharFun χ₀) hshift_eq.symm
    rw [Measure.pontryaginCharFun_apply, Measure.pontryaginCharFun_apply,
      integral_map (continuous_add_const p).measurable.aemeasurable
        hcont_χ₀.aestronglyMeasurable] at hmap
    rw [Measure.pontryaginCharFun_apply, ← integral_neg, hmap]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ofAdd_add, map_mul, Circle.coe_mul, hχ₀_neg, mul_neg_one]
  have hzero_val : τ.pontryaginCharFun χ₀ = 0 := by
    have h2 : (2 : ℂ) * τ.pontryaginCharFun χ₀ = 0 := by
      calc (2 : ℂ) * τ.pontryaginCharFun χ₀
          = τ.pontryaginCharFun χ₀ + τ.pontryaginCharFun χ₀ := two_mul _
        _ = τ.pontryaginCharFun χ₀ + -τ.pontryaginCharFun χ₀ := by nth_rw 2 [hchar]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact hτ_ne hzero_val

private lemma bilinear_diff_eq_of_heydeEq_negAut {p : X} (hp_two : p + p = 0)
    (hp_uniq : ∀ x : X, x ≠ 0 → x + x = 0 → x = p)
    {A : Set X} (hA_meas : MeasurableSet A) (hA_flip : ∀ x : X, x + p ∈ A ↔ x ∉ A)
    {τ₁ τ₂ : Measure X} [IsProbabilityMeasure τ₁] [IsProbabilityMeasure τ₂]
    (h : heydeEq (negAut X) τ₁ τ₂) {B₁ B₂ : Set X} (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) :
    (((τ₁.restrict A).map (doubleHom X)).real B₁ -
        ((τ₁.restrict Aᶜ).map (doubleHom X)).real B₁) *
      (((τ₂.restrict A).map (doubleHom X)).real B₂ -
        ((τ₂.restrict Aᶜ).map (doubleHom X)).real B₂) =
    (((τ₂.restrict A).map (doubleHom X)).real B₁ -
        ((τ₂.restrict Aᶜ).map (doubleHom X)).real B₁) *
      (((τ₁.restrict A).map (doubleHom X)).real B₂ -
        ((τ₁.restrict Aᶜ).map (doubleHom X)).real B₂) := by
  let Ψ : X × X → X × X := fun q ↦ (q.1 + q.2, q.1 - q.2)
  have hΨ_cont : Continuous Ψ :=
    (continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)
  have hΨ_swap : (τ₂.prod τ₁).map Ψ = (τ₁.prod τ₂).map Ψ := by
    have hmap := (heydeEq_iff_map_prod_neg (negAut X) τ₁ τ₂).mp h
    have hpos : (fun q : X × X ↦ (q.1 + q.2, q.1 + negAut X q.2)) = Ψ := by
      funext q; simp [Ψ, sub_eq_add_neg]
    have hneg : (fun q : X × X ↦ (q.1 + q.2, -(q.1 + negAut X q.2))) = Ψ ∘ Prod.swap := by
      funext q; simp [Ψ, add_comm, sub_eq_add_neg]
    rw [hpos, hneg, ← Measure.map_map hΨ_cont.measurable measurable_swap, Measure.prod_swap] at hmap
    exact hmap
  have hΨ_inj : InjOn Ψ (A ×ˢ A) := by
    intro q hq q' hq' hqq'
    rcases (psi_fiber hp_two hp_uniq q q').mp hqq' with rfl | hshift
    · rfl
    · exfalso
      rw [hshift] at hq'
      exact (hA_flip q.1).mp hq'.1 hq.1
  let E₁ : Set X := doubleHom X ⁻¹' B₁ ∩ A
  let E₂ : Set X := doubleHom X ⁻¹' B₂ ∩ A
  have hE₁_meas : MeasurableSet E₁ := ((map_continuous (doubleHom X)).measurable hB₁).inter hA_meas
  have hE₂_meas : MeasurableSet E₂ := ((map_continuous (doubleHom X)).measurable hB₂).inter hA_meas
  have hE₁_shift : (· + p) '' E₁ = doubleHom X ⁻¹' B₁ ∩ Aᶜ :=
    shift_preimage_doubleHom_inter hp_two hA_flip B₁
  have hE₂_shift : (· + p) '' E₂ = doubleHom X ⁻¹' B₂ ∩ Aᶜ :=
    shift_preimage_doubleHom_inter hp_two hA_flip B₂
  have : PolishSpace X := TopologicalSpace.polishSpace_of_locallyCompactAddGroup
  have hS_meas : MeasurableSet (Ψ '' (E₁ ×ˢ E₂)) :=
    (hE₁_meas.prod hE₂_meas).image_of_continuousOn_injOn hΨ_cont.continuousOn
      (hΨ_inj.mono (prod_mono inter_subset_right inter_subset_right))
  have hpre : Ψ ⁻¹' (Ψ '' (E₁ ×ˢ E₂)) =
      (E₁ ×ˢ E₂) ∪ (((· + p) '' E₁) ×ˢ ((· + p) '' E₂)) := by
    ext q'
    simp only [mem_preimage, mem_image, mem_union, mem_prod]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, hqq'⟩
      rcases (psi_fiber hp_two hp_uniq q q').mp hqq' with rfl | hshift
      · exact Or.inl ⟨hq1, hq2⟩
      · right; rw [hshift]; exact ⟨⟨q.1, hq1, rfl⟩, ⟨q.2, hq2, rfl⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩)
      · exact ⟨q', ⟨h1, h2⟩, rfl⟩
      · have hq' : q' = (x + p, y + p) := Prod.ext hx'.symm hy'.symm
        rw [hq']
        exact ⟨(x, y), ⟨hx, hy⟩, (psi_fiber hp_two hp_uniq (x, y) (x + p, y + p)).mpr (Or.inr rfl)⟩
  have hdisj : Disjoint (E₁ ×ˢ E₂) (((· + p) '' E₁) ×ˢ ((· + p) '' E₂)) := by
    rw [Set.disjoint_left]
    rintro q ⟨hq1, _⟩ ⟨hq1', _⟩
    rw [hE₁_shift] at hq1'
    exact hq1'.2 hq1.2
  have hE₁'_meas : MeasurableSet ((· + p) '' E₁) := by
    rw [hE₁_shift]; exact ((map_continuous (doubleHom X)).measurable hB₁).inter hA_meas.compl
  have hE₂'_meas : MeasurableSet ((· + p) '' E₂) := by
    rw [hE₂_shift]; exact ((map_continuous (doubleHom X)).measurable hB₂).inter hA_meas.compl
  have heval : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ((μ.prod ν).map Ψ).real (Ψ '' (E₁ ×ˢ E₂)) =
        ((μ.restrict A).map (doubleHom X)).real B₁ * ((ν.restrict A).map (doubleHom X)).real B₂ +
        ((μ.restrict Aᶜ).map (doubleHom X)).real B₁ *
          ((ν.restrict Aᶜ).map (doubleHom X)).real B₂ := by
    intro μ ν _ _
    rw [measureReal_def, Measure.map_apply hΨ_cont.measurable hS_meas, hpre,
      measure_union hdisj (hE₁'_meas.prod hE₂'_meas), Measure.prod_prod, Measure.prod_prod,
      ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hm : ∀ (ρ : Measure X) (B : Set X) (hB : MeasurableSet B),
        ((ρ.restrict A).map (doubleHom X)).real B = (ρ (doubleHom X ⁻¹' B ∩ A)).toReal ∧
        ((ρ.restrict Aᶜ).map (doubleHom X)).real B = (ρ (doubleHom X ⁻¹' B ∩ Aᶜ)).toReal :=
      fun ρ B hB ↦ ⟨by
        rw [measureReal_def, Measure.map_apply (map_continuous (doubleHom X)).measurable hB,
          Measure.restrict_apply ((map_continuous (doubleHom X)).measurable hB)],
        by
        rw [measureReal_def, Measure.map_apply (map_continuous (doubleHom X)).measurable hB,
          Measure.restrict_apply ((map_continuous (doubleHom X)).measurable hB)]⟩
    rw [(hm μ B₁ hB₁).1, (hm μ B₁ hB₁).2, (hm ν B₂ hB₂).1, (hm ν B₂ hB₂).2, hE₁_shift, hE₂_shift]
  have hprod_eq := congrArg (fun ρ : Measure (X × X) ↦ ρ.real (Ψ '' (E₁ ×ˢ E₂))) hΨ_swap
  rw [heval τ₂ τ₁, heval τ₁ τ₂] at hprod_eq
  have hη : τ₁.map (doubleHom X) = τ₂.map (doubleHom X) := map_doubleHom_eq_of_heydeEq_negAut h
  have hsum₁ := restrict_doubleHom_real_add_compl hA_meas τ₁ hB₁
  have hsum₁' := restrict_doubleHom_real_add_compl hA_meas τ₂ hB₁
  have hsum₂ := restrict_doubleHom_real_add_compl hA_meas τ₂ hB₂
  have hsum₂' := restrict_doubleHom_real_add_compl hA_meas τ₁ hB₂
  rw [hη] at hsum₁ hsum₂'
  set a₁ := ((τ₁.restrict A).map (doubleHom X)).real B₁
  set b₁ := ((τ₁.restrict Aᶜ).map (doubleHom X)).real B₁
  set a₂ := ((τ₂.restrict A).map (doubleHom X)).real B₂
  set b₂ := ((τ₂.restrict Aᶜ).map (doubleHom X)).real B₂
  set a₁' := ((τ₂.restrict A).map (doubleHom X)).real B₁
  set b₁' := ((τ₂.restrict Aᶜ).map (doubleHom X)).real B₁
  set a₂' := ((τ₁.restrict A).map (doubleHom X)).real B₂
  set b₂' := ((τ₁.restrict Aᶜ).map (doubleHom X)).real B₂
  have hsum_mul : (a₁ + b₁) * (a₂ + b₂) = (a₁' + b₁') * (a₂' + b₂') := by
    rw [hsum₁, hsum₁', hsum₂, hsum₂']
  calc (a₁ - b₁) * (a₂ - b₂)
      = 2 * (a₁ * a₂ + b₁ * b₂) - (a₁ + b₁) * (a₂ + b₂) := by ring
    _ = 2 * (a₁' * a₂' + b₁' * b₂') - (a₁' + b₁') * (a₂' + b₂') := by rw [← hprod_eq, hsum_mul]
    _ = (a₁' - b₁') * (a₂' - b₂') := by ring

private lemma exists_orderTwo_factor_of_scaled_diff {p : X} (hp_two : p + p = 0)
    (hp_uniq : ∀ x : X, x ≠ 0 → x + x = 0 → x = p)
    {A : Set X} (hA_meas : MeasurableSet A) (hA_flip : ∀ x : X, x + p ∈ A ↔ x ∉ A)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hη : μ.map (doubleHom X) = ν.map (doubleHom X))
    {c : ℝ} (hc_abs : |c| ≤ 1)
    (hscale : ∀ B : Set X, MeasurableSet B →
      ((μ.restrict A).map (doubleHom X)).real B - ((μ.restrict Aᶜ).map (doubleHom X)).real B =
        c * (((ν.restrict A).map (doubleHom X)).real B -
          ((ν.restrict Aᶜ).map (doubleHom X)).real B)) :
    ∃ δ : Measure X, IsProbabilityMeasure δ ∧
      δ (AddSubgroup.zmultiples p : Set X)ᶜ = 0 ∧ μ = ν ∗ δ := by
  let a : ℝ := (1 + c) / 2
  let b : ℝ := (1 - c) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp hc_abs).1]
  have hb : 0 ≤ b := by dsimp [b]; linarith [(abs_le.mp hc_abs).2]
  have hab : a + b = 1 := by dsimp [a, b]; ring
  let δ : Measure X := ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac p
  have hδ_prob : IsProbabilityMeasure δ := ⟨by
    simp only [δ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _),
      mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  have hδ_supp : δ (AddSubgroup.zmultiples p : Set X)ᶜ = 0 := by
    have h0 : (0 : X) ∉ (AddSubgroup.zmultiples p : Set X)ᶜ := by simp
    have hp : p ∉ (AddSubgroup.zmultiples p : Set X)ᶜ := by simp [AddSubgroup.mem_zmultiples]
    simp [δ, Measure.dirac_apply, h0, hp]
  have hconv_eq : ν ∗ δ =
      ENNReal.ofReal a • ν + ENNReal.ofReal b • (ν.map (· + p)) := by
    have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (0 : X)) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    have : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac p) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    dsimp only [δ]
    rw [Measure.conv_add, Measure.conv_comm ν (ENNReal.ofReal a • Measure.dirac 0),
      Measure.conv_smul_left, Measure.dirac_zero_conv,
      Measure.conv_comm ν (ENNReal.ofReal b • Measure.dirac p),
      Measure.conv_smul_left, Measure.dirac_conv]
    congr 2; ext x; simp [add_comm]
  have hinj := doubleHom_injOn_selector hp_uniq hA_flip
  have : PolishSpace X := TopologicalSpace.polishSpace_of_locallyCompactAddGroup
  have hE_real : ∀ E : Set X, MeasurableSet E → E ⊆ A →
      μ.real E = (ν ∗ δ).real E ∧ μ.real ((· + p) '' E) = (ν ∗ δ).real ((· + p) '' E) := by
    intro E hE hEA
    have hB_meas : MeasurableSet (doubleHom X '' E) :=
      hE.image_of_continuousOn_injOn (map_continuous (doubleHom X)).continuousOn (hinj.mono hEA)
    have hpre := preimage_image_doubleHom_inter hp_two hp_uniq hA_flip hEA
    have hm : ∀ (ρ : Measure X),
        ((ρ.restrict A).map (doubleHom X)).real (doubleHom X '' E) = ρ.real E ∧
        ((ρ.restrict Aᶜ).map (doubleHom X)).real (doubleHom X '' E) =
          ρ.real ((· + p) '' E) := fun ρ ↦ ⟨by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply (map_continuous (doubleHom X)).measurable hB_meas,
          Measure.restrict_apply ((map_continuous (doubleHom X)).measurable hB_meas), hpre.1],
      by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply (map_continuous (doubleHom X)).measurable hB_meas,
          Measure.restrict_apply ((map_continuous (doubleHom X)).measurable hB_meas), hpre.2]⟩
    have hsc := hscale (doubleHom X '' E) hB_meas
    have hsum_μ := restrict_doubleHom_real_add_compl hA_meas μ hB_meas
    have hsum_ν := restrict_doubleHom_real_add_compl hA_meas ν hB_meas
    rw [hη] at hsum_μ
    rw [(hm μ).1, (hm μ).2] at hsc hsum_μ
    rw [(hm ν).1, (hm ν).2] at hsc hsum_ν
    have heval_conv : ∀ T : Set X, MeasurableSet T →
        (ν ∗ δ).real T = a * ν.real T + b * ν.real ((· + p) ⁻¹' T) := fun T hT ↦ by
      rw [hconv_eq, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
        Measure.map_apply (continuous_add_const p).measurable hT, measureReal_def, measureReal_def]
    have hE'_meas : MeasurableSet ((· + p) '' E) := by
      rw [image_add_p_eq_preimage hp_two]
      exact (continuous_add_const p).measurable hE
    have hpre_E : (· + p) ⁻¹' E = (· + p) '' E := (image_add_p_eq_preimage hp_two E).symm
    have hpre_E' : (· + p) ⁻¹' ((· + p) '' E) = E := by
      ext x; rw [image_add_p_eq_preimage hp_two]; simp [add_p_involutive hp_two]
    rw [heval_conv E hE, heval_conv ((· + p) '' E) hE'_meas, hpre_E, hpre_E']
    constructor <;> (dsimp [a, b]; nlinarith)
  refine ⟨δ, hδ_prob, hδ_supp, ?_⟩
  ext S hS
  let E₁ : Set X := S ∩ A
  let E₂ : Set X := ((· + p) ⁻¹' S) ∩ A
  have hE₁_meas : MeasurableSet E₁ := hS.inter hA_meas
  have hE₂_meas : MeasurableSet E₂ := ((continuous_add_const p).measurable hS).inter hA_meas
  obtain ⟨hE₂_img, hS_split, -⟩ := split_selector_parts hp_two hA_flip S
  have hdisj : Disjoint E₁ ((· + p) '' E₂) := by
    rw [hE₂_img]; exact disjoint_compl_right.mono inter_subset_right inter_subset_right
  have hE₂'_meas : MeasurableSet ((· + p) '' E₂) := by
    rw [hE₂_img]; exact hS.inter hA_meas.compl
  have h1 : μ E₁ = (ν ∗ δ) E₁ :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (hE_real E₁ hE₁_meas inter_subset_right).1
  have h2 : μ ((· + p) '' E₂) = (ν ∗ δ) ((· + p) '' E₂) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (hE_real E₂ hE₂_meas inter_subset_right).2
  rw [hS_split, measure_union hdisj hE₂'_meas, measure_union hdisj hE₂'_meas, h1, h2]

/-- On a second-countable LCA group `X` containing a unique element `p` of order `2`, two
probability measures `τ₁, τ₂` with nonvanishing characteristic functions satisfy the Heyde
functional equation for `negAut X` if and only if one is the convolution of the other with a
probability measure supported on `AddSubgroup.zmultiples p`. -/
theorem heydeEq_negAut_iff_exists_orderTwo_factor {p : X} (hp_ne : p ≠ 0) (hp_two : p + p = 0)
    (hp_uniq : ∀ x : X, x ≠ 0 → x + x = 0 → x = p)
    {τ₁ τ₂ : Measure X} [IsProbabilityMeasure τ₁] [IsProbabilityMeasure τ₂]
    (hτ₁_ne : ∀ y, τ₁.pontryaginCharFun y ≠ 0)
    (hτ₂_ne : ∀ y, τ₂.pontryaginCharFun y ≠ 0) :
    heydeEq (negAut X) τ₁ τ₂ ↔
      (∃ δ₂ : Measure X, IsProbabilityMeasure δ₂ ∧
          δ₂ (AddSubgroup.zmultiples p : Set X)ᶜ = 0 ∧ τ₁ = τ₂ ∗ δ₂) ∨
      (∃ δ₁ : Measure X, IsProbabilityMeasure δ₁ ∧
          δ₁ (AddSubgroup.zmultiples p : Set X)ᶜ = 0 ∧ τ₂ = τ₁ ∗ δ₁) := by
  constructor
  · intro h
    obtain ⟨χ₀, A, hχ₀_neg, hA_meas, hA_flip⟩ := exists_orderTwo_selector hp_ne hp_two
    have hη : τ₁.map (doubleHom X) = τ₂.map (doubleHom X) := map_doubleHom_eq_of_heydeEq_negAut h
    let d₁ : Set X → ℝ := fun B ↦
      ((τ₁.restrict A).map (doubleHom X)).real B - ((τ₁.restrict Aᶜ).map (doubleHom X)).real B
    let d₂ : Set X → ℝ := fun B ↦
      ((τ₂.restrict A).map (doubleHom X)).real B - ((τ₂.restrict Aᶜ).map (doubleHom X)).real B
    have hbilin : ∀ B₁ B₂ : Set X, MeasurableSet B₁ → MeasurableSet B₂ →
        d₁ B₁ * d₂ B₂ = d₂ B₁ * d₁ B₂ := fun B₁ B₂ hB₁ hB₂ ↦
      bilinear_diff_eq_of_heydeEq_negAut hp_two hp_uniq hA_meas hA_flip h hB₁ hB₂
    obtain ⟨B₁, hB₁_meas, hB₁_ne⟩ :=
      exists_set_diff_ne_zero_of_charFun_ne_zero hp_two hp_uniq hχ₀_neg hA_meas hA_flip (hτ₁_ne χ₀)
    obtain ⟨B₂, hB₂_meas, hB₂_ne⟩ :=
      exists_set_diff_ne_zero_of_charFun_ne_zero hp_two hp_uniq hχ₀_neg hA_meas hA_flip (hτ₂_ne χ₀)
    have hd₁B₂_ne : d₁ B₂ ≠ 0 := by
      intro hd0
      have h0 : d₁ B₁ * d₂ B₂ = 0 := by
        rw [hbilin B₁ B₂ hB₁_meas hB₂_meas, hd0, mul_zero]
      exact hB₁_ne ((mul_eq_zero.mp h0).resolve_right hB₂_ne)
    let c : ℝ := d₁ B₂ / d₂ B₂
    have hscale₁ : ∀ B : Set X, MeasurableSet B → d₁ B = c * d₂ B := fun B hB ↦ by
      have hmul := hbilin B B₂ hB hB₂_meas
      dsimp only [c]
      rw [div_mul_eq_mul_div, eq_div_iff hB₂_ne, hmul, mul_comm]
    rcases le_or_gt |c| 1 with hcle | hcgt
    · exact Or.inl (exists_orderTwo_factor_of_scaled_diff hp_two hp_uniq hA_meas hA_flip hη
        hcle hscale₁)
    · right
      have hc_ne : c ≠ 0 := div_ne_zero hd₁B₂_ne hB₂_ne
      have hinv_le : |c⁻¹| ≤ 1 := by
        rw [abs_inv]
        exact (inv_le_one₀ (by positivity)).mpr hcgt.le
      have hscale₂ : ∀ B : Set X, MeasurableSet B → d₂ B = c⁻¹ * d₁ B := fun B hB ↦ by
        rw [hscale₁ B hB, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      exact exists_orderTwo_factor_of_scaled_diff hp_two hp_uniq hA_meas hA_flip hη.symm
        hinv_le hscale₂
  · rintro (⟨δ₂, hδ₂_prob, hδ₂_supp, rfl⟩ | ⟨δ₁, hδ₁_prob, hδ₁_supp, rfl⟩) u v
    · have hδ := charFun_mul_eq_mul_inv_of_supported_orderTwo hp_two hδ₂_supp u v
      rw [adjointAut_neg, inv_inv, Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
        hδ]
      ring
    · have hδ := charFun_mul_eq_mul_inv_of_supported_orderTwo hp_two hδ₁_supp u v
      rw [adjointAut_neg, inv_inv, Measure.pontryaginCharFun_conv, Measure.pontryaginCharFun_conv,
        hδ]
      ring

/-- For measurable independent random variables `ξ₁, ξ₂` taking values in a second-countable LCA
group `X` with a unique element `p` of order `2` whose laws have nonvanishing characteristic
functions, the conditional distribution of `ξ₁ - ξ₂` given `ξ₁ + ξ₂` is symmetric if and only if
either `P.map ξ₁ = P.map ξ₂ ∗ δ₂` or `P.map ξ₂ = P.map ξ₁ ∗ δ₁` for a probability measure
supported on `AddSubgroup.zmultiples p`. -/
theorem isCondSymm_sub_add_iff_exists_orderTwo_factor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : X} (hp_ne : p ≠ 0) (hp_two : p + p = 0)
    (hp_uniq : ∀ x : X, x ≠ 0 → x + x = 0 → x = p)
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hindep : IndepFun ξ₁ ξ₂ P)
    (hτ₁_ne : ∀ y, (P.map ξ₁).pontryaginCharFun y ≠ 0)
    (hτ₂_ne : ∀ y, (P.map ξ₂).pontryaginCharFun y ≠ 0) :
    IsCondSymm (fun ω ↦ ξ₁ ω - ξ₂ ω) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      (∃ δ₂ : Measure X, IsProbabilityMeasure δ₂ ∧
          δ₂ (AddSubgroup.zmultiples p : Set X)ᶜ = 0 ∧ P.map ξ₁ = P.map ξ₂ ∗ δ₂) ∨
      (∃ δ₁ : Measure X, IsProbabilityMeasure δ₁ ∧
          δ₁ (AddSubgroup.zmultiples p : Set X)ᶜ = 0 ∧ P.map ξ₂ = P.map ξ₁ ∗ δ₁) := by
  have hsub : (fun ω ↦ ξ₁ ω - ξ₂ ω) = fun ω ↦ ξ₁ ω + negAut X (ξ₂ ω) := by
    funext ω; simp [sub_eq_add_neg]
  rw [hsub, isCondSymm_iff_heydeEq (negAut X) hξ₁ hξ₂ hindep]
  exact heydeEq_negAut_iff_exists_orderTwo_factor hp_ne hp_two hp_uniq hτ₁_ne hτ₂_ne

end OrderTwoFactor

end Papers.arxiv_2405_20087
