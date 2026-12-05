module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On the Li--Zheng
   theorem", arXiv:2404.10916, https://arxiv.org/abs/2404.10916v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_10916/README.md.
-/

public import PaperLib.Topology.Algebra.Group.CompactElement
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Ring.Basic

import PaperLib.Algebra.Group.ForwardDifference
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# LCA Harmonic Analysis and Functional Equations for Two Linear Forms

This module provides the locally compact abelian (LCA) harmonic-analysis and functional-equation
machinery used in the $p$-adic, finite-field, and discrete-rational sections of Gennadiy
Feldman's paper *"On the Li--Zheng theorem"* (`arXiv:2404.10916`), formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2404_10916.dualMul`, `Papers.arxiv_2404_10916.dualMul_def`,
  `Papers.arxiv_2404_10916.continuous_dualMul`, `Papers.arxiv_2404_10916.dualMul_apply`,
  `Papers.arxiv_2404_10916.dualMul_one`, `Papers.arxiv_2404_10916.dualMul_zero`,
  `Papers.arxiv_2404_10916.dualMul_add`, `Papers.arxiv_2404_10916.dualMul_neg`,
  `Papers.arxiv_2404_10916.dualMul_mul`, `Papers.arxiv_2404_10916.dualMul_inv_cancel`,
  `Papers.arxiv_2404_10916.dualMul_cancel_inv`: continuous endomorphisms on the Pontryagin dual
  induced by field multiplication.
* `Papers.arxiv_2404_10916.linearForm₁`, `Papers.arxiv_2404_10916.linearForm₁_def`,
  `Papers.arxiv_2404_10916.linearForm₂`, `Papers.arxiv_2404_10916.linearForm₂_def`,
  `Papers.arxiv_2404_10916.pairChar`, `Papers.arxiv_2404_10916.pairChar_def`: the two linear
  forms `L₁ = ξ₀ + a₂ ξ₁ + a₃ ξ₂` and `L₂ = b₂ ξ₁ + b₃ ξ₂ + ξ₃` and product characters on `K × K`.
* `Papers.arxiv_2404_10916.lemma_3_1`: constancy of continuous group polynomials on locally
  compact abelian groups consisting of compact elements.
* `Papers.arxiv_2404_10916.lcaCharFun_linearForms_eq`,
  `Papers.arxiv_2404_10916.identDistrib_linearForms_iff`: factorization of the joint
  characteristic function of `(L₁, L₂)` and characterization of identical joint distributions.
* `Papers.arxiv_2404_10916.exists_map_add_eq_of_isUnitaryMul`,
  `Papers.arxiv_2404_10916.lca_linearForms_of_det_ne`,
  `Papers.arxiv_2404_10916.lca_linearForms_of_det_eq`: solutions of the four-term LCA
  functional equation in the non-degenerate (`a₂ b₃ ≠ a₃ b₂`) and degenerate (`a₂ b₃ = a₃ b₂`)
  regimes on fields whose dual consists of compact elements.
* `Papers.arxiv_2404_10916.exists_compactSubgroup_signFlip_counterexample`:
  non-translation-equivalent probability measures with nonvanishing characteristic functions and
  sign-flipped ratios supported on an embedded compact metrizable subgroup.

## Source correspondence

* `main.tex` (`arXiv:2404.10916v1`):
  - Section 3, `\label{le2}` (Lemma 3.1): `lemma_3_1`.
  - Section 3 (`\label{th2}` proof, item 1 and item 2a; `\label{pr1}` proof):
    `lcaCharFun_linearForms_eq`, `identDistrib_linearForms_iff`,
    `lca_linearForms_of_det_ne`, `lca_linearForms_of_det_eq`,
    `exists_compactSubgroup_signFlip_counterexample`.
  - Section 4 (`\label{th4}` and `\label{th5}` proofs): shared LCA functional-equation solver
    for compact-element dual groups.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal fwdDiff Topology Uniformity

namespace Papers.arxiv_2404_10916

/-! ### Section 1: Dual Multiplication Endomorphisms and Linear Forms -/

section DualMul

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]

/-- Continuous character endomorphism `χ ↦ (x ↦ χ(c * x))` on `PontryaginDual (Multiplicative K)`
induced by multiplication by `c : K`. -/
def dualMul (c : K) :
    PontryaginDual (Multiplicative K) →* PontryaginDual (Multiplicative K) where
  toFun χ :=
    { toFun := fun x ↦ χ (Multiplicative.ofAdd (c * Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_add, ofAdd_add]
      continuous_toFun :=
        χ.continuous.comp (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)) }
  map_one' := PontryaginDual.ext fun x ↦ PontryaginDual.one_apply _
  map_mul' χ ψ := PontryaginDual.ext fun x ↦ PontryaginDual.mul_apply χ ψ _

/-- Definitional characterization of `dualMul`. -/
theorem dualMul_def (c : K) (χ : PontryaginDual (Multiplicative K)) :
    dualMul c χ =
      { toFun := fun x ↦ χ (Multiplicative.ofAdd (c * Multiplicative.toAdd x))
        map_one' := by simp
        map_mul' := fun x y ↦ by simp [mul_add, ofAdd_add]
        continuous_toFun :=
          χ.continuous.comp (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)) } :=
  rfl

/-- Evaluation of `dualMul c χ` at `x : Multiplicative K`. -/
@[simp, grind =]
theorem dualMul_apply (c : K) (χ : PontryaginDual (Multiplicative K)) (x : Multiplicative K) :
    dualMul c χ x = χ (Multiplicative.ofAdd (c * Multiplicative.toAdd x)) := rfl

/-- Continuity of `dualMul c` in the compact-open topology on `PontryaginDual (Multiplicative K)`.
-/
theorem continuous_dualMul (c : K) : Continuous (dualMul c) := by
  let φ : Multiplicative K →ₜ* Multiplicative K :=
    { toFun := fun x ↦ Multiplicative.ofAdd (c * Multiplicative.toAdd x)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_add, ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
  exact φ.continuous_comp_left

/-- Multiplication by `1` acts as the identity on `PontryaginDual (Multiplicative K)`. -/
theorem dualMul_one (χ : PontryaginDual (Multiplicative K)) : dualMul (1 : K) χ = χ := by
  ext x
  simp

/-- Multiplication by `0` sends every character to the trivial character `1`. -/
theorem dualMul_zero (χ : PontryaginDual (Multiplicative K)) : dualMul (0 : K) χ = 1 := by
  ext x
  simp

/-- Additivity of `dualMul` in the scalar parameter. -/
theorem dualMul_add (a b : K) (χ : PontryaginDual (Multiplicative K)) :
    dualMul (a + b) χ = dualMul a χ * dualMul b χ := by
  ext x
  simp [add_mul, ofAdd_add]

/-- Negation of the scalar parameter inverts the dual character. -/
theorem dualMul_neg (a : K) (χ : PontryaginDual (Multiplicative K)) :
    dualMul (-a) χ = (dualMul a χ)⁻¹ := by
  ext x
  simp [neg_mul, ofAdd_neg]

/-- Multiplicativity of `dualMul` reverses composition order:
`dualMul (a * b) χ = dualMul b (dualMul a χ)`. -/
theorem dualMul_mul (a b : K) (χ : PontryaginDual (Multiplicative K)) :
    dualMul (a * b) χ = dualMul b (dualMul a χ) := by
  ext x
  simp [mul_assoc]

/-- Left-inverse cancellation for `dualMul` by a nonzero scalar. -/
theorem dualMul_inv_cancel {c : K} (hc : c ≠ 0) (χ : PontryaginDual (Multiplicative K)) :
    dualMul c (dualMul c⁻¹ χ) = χ := by
  rw [← dualMul_mul, inv_mul_cancel₀ hc, dualMul_one]

/-- Right-inverse cancellation for `dualMul` by a nonzero scalar. -/
theorem dualMul_cancel_inv {c : K} (hc : c ≠ 0) (χ : PontryaginDual (Multiplicative K)) :
    dualMul c⁻¹ (dualMul c χ) = χ := by
  rw [← dualMul_mul, mul_inv_cancel₀ hc, dualMul_one]

end DualMul

section LinearForms

/-- First linear form `L₁(ω) = ξ₀(ω) + a₂ ξ₁(ω) + a₃ ξ₂(ω)`. -/
def linearForm₁ {K Ω : Type*} [Field K] (a₂ a₃ : K) (ξ : Fin 4 → Ω → K) (ω : Ω) : K :=
  ξ 0 ω + a₂ * ξ 1 ω + a₃ * ξ 2 ω

/-- Definitional characterization of `linearForm₁`. -/
theorem linearForm₁_def {K Ω : Type*} [Field K] (a₂ a₃ : K) (ξ : Fin 4 → Ω → K) :
    linearForm₁ a₂ a₃ ξ = fun ω ↦ ξ 0 ω + a₂ * ξ 1 ω + a₃ * ξ 2 ω := rfl

/-- Evaluation of `linearForm₁` at a sample point `ω`. -/
@[simp, grind =]
theorem linearForm₁_apply {K Ω : Type*} [Field K] (a₂ a₃ : K) (ξ : Fin 4 → Ω → K) (ω : Ω) :
    linearForm₁ a₂ a₃ ξ ω = ξ 0 ω + a₂ * ξ 1 ω + a₃ * ξ 2 ω := rfl

/-- Second linear form `L₂(ω) = b₂ ξ₁(ω) + b₃ ξ₂(ω) + ξ₃(ω)`. -/
def linearForm₂ {K Ω : Type*} [Field K] (b₂ b₃ : K) (ξ : Fin 4 → Ω → K) (ω : Ω) : K :=
  b₂ * ξ 1 ω + b₃ * ξ 2 ω + ξ 3 ω

/-- Definitional characterization of `linearForm₂`. -/
theorem linearForm₂_def {K Ω : Type*} [Field K] (b₂ b₃ : K) (ξ : Fin 4 → Ω → K) :
    linearForm₂ b₂ b₃ ξ = fun ω ↦ b₂ * ξ 1 ω + b₃ * ξ 2 ω + ξ 3 ω := rfl

/-- Evaluation of `linearForm₂` at a sample point `ω`. -/
@[simp, grind =]
theorem linearForm₂_apply {K Ω : Type*} [Field K] (b₂ b₃ : K) (ξ : Fin 4 → Ω → K) (ω : Ω) :
    linearForm₂ b₂ b₃ ξ ω = b₂ * ξ 1 ω + b₃ * ξ 2 ω + ξ 3 ω := rfl

/-- Product character on `Multiplicative (K × K)` induced by two characters `χ₁` and `χ₂`. -/
def pairChar {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    (χ₁ χ₂ : PontryaginDual (Multiplicative K)) :
    PontryaginDual (Multiplicative (K × K)) where
  toFun x := χ₁ (Multiplicative.ofAdd x.toAdd.1) * χ₂ (Multiplicative.ofAdd x.toAdd.2)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun :=
    (χ₁.continuous.comp (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd))).mul
      (χ₂.continuous.comp (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd)))

/-- Definitional characterization of `pairChar`. -/
theorem pairChar_def {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    (χ₁ χ₂ : PontryaginDual (Multiplicative K)) :
    pairChar χ₁ χ₂ =
      { toFun := fun x ↦ χ₁ (Multiplicative.ofAdd x.toAdd.1) * χ₂ (Multiplicative.ofAdd x.toAdd.2)
        map_one' := by simp
        map_mul' := fun x y ↦ by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul]
          exact mul_mul_mul_comm _ _ _ _
        continuous_toFun :=
          (χ₁.continuous.comp (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd))).mul
            (χ₂.continuous.comp
              (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd))) } :=
  rfl

/-- Evaluation of `pairChar χ₁ χ₂` at `x : Multiplicative (K × K)`. -/
@[simp, grind =]
theorem pairChar_apply {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    (χ₁ χ₂ : PontryaginDual (Multiplicative K)) (x : Multiplicative (K × K)) :
    pairChar χ₁ χ₂ x =
      χ₁ (Multiplicative.ofAdd x.toAdd.1) * χ₂ (Multiplicative.ofAdd x.toAdd.2) :=
  rfl

end LinearForms

section CompactElementLemma

/-- Every continuous group polynomial on a topological abelian group whose elements are all compact
is constant. -/
theorem lemma_3_1 {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (hcomp : ∀ h : Y, TopologicalAddGroup.IsCompactElement h) {f : Y → ℂ} (hf : Continuous f)
    (hpoly : ∃ n : ℕ, ∀ y h : Y, Δ_[h]^[n + 1] f y = 0) :
    ∀ y : Y, f y = f 0 :=
  TopologicalAddGroup.eq_const_of_continuous_fwdDiff_iter_eq_zero hcomp hf hpoly

end CompactElementLemma

/-! ### Section 2: Joint Characteristic Functions and Identical Distributions -/

section JointCharFun

private lemma aemeasurable_linearForms {K Ω : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace Ω] {P : Measure Ω} (a₂ a₃ b₂ b₃ : K) {ξ : Fin 4 → Ω → K}
    (hξ_meas : ∀ j : Fin 4, AEMeasurable (ξ j) P) :
    AEMeasurable (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω)) P := by
  have h1 : AEMeasurable (linearForm₁ a₂ a₃ ξ) P :=
    ((hξ_meas 0).add (aemeasurable_const.mul (hξ_meas 1))).add
      (aemeasurable_const.mul (hξ_meas 2))
  have h2 : AEMeasurable (linearForm₂ b₂ b₃ ξ) P :=
    ((aemeasurable_const.mul (hξ_meas 1)).add
      (aemeasurable_const.mul (hξ_meas 2))).add (hξ_meas 3)
  exact h1.prodMk h2

private lemma exists_pairChar_eq {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    (χ : PontryaginDual (Multiplicative (K × K))) :
    ∃ χ₁ χ₂ : PontryaginDual (Multiplicative K), χ = pairChar χ₁ χ₂ := by
  let χ₁ : PontryaginDual (Multiplicative K) :=
    { toFun := fun x ↦ χ (Multiplicative.ofAdd (Multiplicative.toAdd x, 0))
      map_one' := by simp only [toAdd_one, Prod.mk_zero_zero, ofAdd_zero, map_one]
      map_mul' := fun x y ↦ by
        have hadd : (Multiplicative.toAdd x + Multiplicative.toAdd y, (0 : K)) =
            (Multiplicative.toAdd x, 0) + (Multiplicative.toAdd y, 0) := by ext <;> simp
        rw [toAdd_mul, hadd, ofAdd_add, map_mul]
      continuous_toFun :=
        χ.continuous.comp
          (continuous_ofAdd.comp (continuous_toAdd.prodMk continuous_const)) }
  let χ₂ : PontryaginDual (Multiplicative K) :=
    { toFun := fun x ↦ χ (Multiplicative.ofAdd (0, Multiplicative.toAdd x))
      map_one' := by simp only [toAdd_one, Prod.mk_zero_zero, ofAdd_zero, map_one]
      map_mul' := fun x y ↦ by
        have hadd : ((0 : K), Multiplicative.toAdd x + Multiplicative.toAdd y) =
            (0, Multiplicative.toAdd x) + (0, Multiplicative.toAdd y) := by ext <;> simp
        rw [toAdd_mul, hadd, ofAdd_add, map_mul]
      continuous_toFun :=
        χ.continuous.comp
          (continuous_ofAdd.comp (continuous_const.prodMk continuous_toAdd)) }
  refine ⟨χ₁, χ₂, PontryaginDual.ext fun z ↦ ?_⟩
  rcases z with ⟨x₁, x₂⟩
  have hsplit : ((x₁, x₂) : K × K) = (x₁, 0) + (0, x₂) := by ext <;> simp
  change χ (Multiplicative.ofAdd (x₁, x₂)) =
    χ (Multiplicative.ofAdd (x₁, 0)) * χ (Multiplicative.ofAdd (0, x₂))
  rw [← map_mul, ← ofAdd_add, ← hsplit]

/-- Factorization of the joint characteristic function of
`(linearForm₁ a₂ a₃ ξ, linearForm₂ b₂ b₃ ξ)` for four independent random variables
`ξ : Fin 4 → Ω → K`. -/
theorem lcaCharFun_linearForms_eq {K Ω : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [PolishSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Ω] {P : Measure Ω}
    (a₂ a₃ b₂ b₃ : K) {ξ : Fin 4 → Ω → K}
    (hξ_indep : iIndepFun ξ P) (hξ_meas : ∀ j : Fin 4, AEMeasurable (ξ j) P)
    (χ₁ χ₂ : PontryaginDual (Multiplicative K)) :
    lcaCharFun (P.map (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω)))
        (pairChar χ₁ χ₂) =
      lcaCharFun (P.map (ξ 0)) χ₁ *
      lcaCharFun (P.map (ξ 1)) (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
      lcaCharFun (P.map (ξ 2)) (dualMul a₃ χ₁ * dualMul b₃ χ₂) *
      lcaCharFun (P.map (ξ 3)) χ₂ := by
  rw [lcaCharFun_def]
  have hL_meas := aemeasurable_linearForms a₂ a₃ b₂ b₃ hξ_meas
  have hae_pair : AEStronglyMeasurable
      (fun p : K × K ↦ ((pairChar χ₁ χ₂) (Multiplicative.ofAdd p) : ℂ))
      (P.map (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))) :=
    (continuous_subtype_val.comp
      ((pairChar χ₁ χ₂).continuous.comp continuous_ofAdd)).aestronglyMeasurable
  rw [integral_map hL_meas hae_pair]
  let ψ : Fin 4 → PontryaginDual (Multiplicative K) :=
    ![χ₁, dualMul a₂ χ₁ * dualMul b₂ χ₂, dualMul a₃ χ₁ * dualMul b₃ χ₂, χ₂]
  have hpoint : ∀ ω : Ω,
      ((pairChar χ₁ χ₂) (Multiplicative.ofAdd
        (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω)) : ℂ) =
        ∏ j : Fin 4, ((ψ j) (Multiplicative.ofAdd (ξ j ω)) : ℂ) := by
    intro ω
    rw [Fin.prod_univ_four]
    simp only [pairChar_apply, toAdd_ofAdd, linearForm₁_apply, linearForm₂_apply, ψ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [ofAdd_add]
    simp only [map_mul, PontryaginDual.mul_apply, dualMul_apply, toAdd_ofAdd, Circle.coe_mul]
    ring
  simp_rw [hpoint]
  have hf_meas : ∀ j : Fin 4,
      AEStronglyMeasurable (fun x : K ↦ ((ψ j) (Multiplicative.ofAdd x) : ℂ)) (P.map (ξ j)) :=
    fun j ↦ (continuous_subtype_val.comp
      ((ψ j).continuous.comp continuous_ofAdd)).aestronglyMeasurable
  rw [hξ_indep.integral_fun_prod_comp hξ_meas hf_meas, Fin.prod_univ_four]
  have hterm : ∀ j : Fin 4,
      (∫ ω : Ω, ((ψ j) (Multiplicative.ofAdd (ξ j ω)) : ℂ) ∂P) =
        lcaCharFun (P.map (ξ j)) (ψ j) := fun j ↦ by
    rw [lcaCharFun_def, integral_map (hξ_meas j) (hf_meas j)]
  simp_rw [hterm]
  simp [ψ, mul_assoc]

/-- Two pairs of linear forms `(L₁, L₂)` and `(M₁, M₂)` of independent 4-tuples `ξ` and `η` have
identical distributions if and only if their four-factor characteristic-function products agree for
all pairs of characters `(χ₁, χ₂)`. -/
theorem identDistrib_linearForms_iff {K Ω Ω' : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K] [PolishSpace K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {a₂ a₃ b₂ b₃ : K}
    {ξ : Fin 4 → Ω → K} (hξ_indep : iIndepFun ξ P) (hξ_meas : ∀ j : Fin 4, AEMeasurable (ξ j) P)
    {η : Fin 4 → Ω' → K} (hη_indep : iIndepFun η P')
    (hη_meas : ∀ j : Fin 4, AEMeasurable (η j) P') :
    IdentDistrib
        (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
        (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P' ↔
      ∀ χ₁ χ₂ : PontryaginDual (Multiplicative K),
        lcaCharFun (P.map (ξ 0)) χ₁ *
        lcaCharFun (P.map (ξ 1)) (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
        lcaCharFun (P.map (ξ 2)) (dualMul a₃ χ₁ * dualMul b₃ χ₂) *
        lcaCharFun (P.map (ξ 3)) χ₂ =
        lcaCharFun (P'.map (η 0)) χ₁ *
        lcaCharFun (P'.map (η 1)) (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
        lcaCharFun (P'.map (η 2)) (dualMul a₃ χ₁ * dualMul b₃ χ₂) *
        lcaCharFun (P'.map (η 3)) χ₂ := by
  have hL_meas := aemeasurable_linearForms a₂ a₃ b₂ b₃ hξ_meas
  have hM_meas := aemeasurable_linearForms a₂ a₃ b₂ b₃ hη_meas
  refine ⟨fun hident χ₁ χ₂ ↦ ?_, fun hchar ↦ ⟨hL_meas, hM_meas, ?_⟩⟩
  · rw [← lcaCharFun_linearForms_eq a₂ a₃ b₂ b₃ hξ_indep hξ_meas χ₁ χ₂,
      ← lcaCharFun_linearForms_eq a₂ a₃ b₂ b₃ hη_indep hη_meas χ₁ χ₂, hident.map_eq]
  · refine ext_of_forall_lcaCharFun_eq fun χ ↦ ?_
    obtain ⟨χ₁, χ₂, rfl⟩ := exists_pairChar_eq χ
    rw [lcaCharFun_linearForms_eq a₂ a₃ b₂ b₃ hξ_indep hξ_meas χ₁ χ₂,
      lcaCharFun_linearForms_eq a₂ a₃ b₂ b₃ hη_indep hη_meas χ₁ χ₂, hchar χ₁ χ₂]

end JointCharFun

/-! ### Section 3: Solving the Four-Term LCA Functional Equation -/

section FunctionalEquation

private lemma continuous_lcaCharFun {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [T2Space K] [PolishSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] :
    Continuous (lcaCharFun μ) := by
  rw [continuous_iff_continuousAt]
  intro χ₀
  dsimp only [ContinuousAt]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htight : IsTightMeasureSet {μ} := isTightMeasureSet_singleton
  obtain ⟨C, hC_comp, hC_meas⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal (ε / 5)) (ENNReal.ofReal_pos.mpr (by positivity))
  have hC_compl_real : μ.real Cᶜ ≤ ε / 5 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hC_meas μ (mem_singleton μ))
  let C' : Set (Multiplicative K) := Multiplicative.ofAdd '' C
  have hC'_comp : IsCompact C' := hC_comp.image continuous_ofAdd
  let V : Set (Circle × Circle) := {p : Circle × Circle | dist p.1 p.2 < ε / 5}
  have hV_unif : V ∈ 𝓤 Circle := Metric.dist_mem_uniformity (by positivity)
  let W : Set (C(Multiplicative K, Circle) × C(Multiplicative K, Circle)) :=
    {fg | ∀ y ∈ C', (fg.1 y, fg.2 y) ∈ V}
  have hW_unif : W ∈ 𝓤 C(Multiplicative K, Circle) :=
    ContinuousMap.hasBasis_compactConvergenceUniformity.mem_iff.mpr
      ⟨⟨C', V⟩, ⟨hC'_comp, hV_unif⟩, Subset.rfl⟩
  have hW_nhd : {f : C(Multiplicative K, Circle) |
      (ContinuousMonoidHom.toContinuousMap χ₀, f) ∈ W} ∈
      𝓝 (ContinuousMonoidHom.toContinuousMap χ₀) := by
    rw [nhds_eq_comap_uniformity]
    exact Filter.preimage_mem_comap hW_unif
  have hU_nhd : {χ : PontryaginDual (Multiplicative K) |
      ∀ y ∈ C', dist (χ₀ y) (χ y) < ε / 5} ∈ 𝓝 χ₀ := by
    have heq : 𝓝 χ₀ = comap ContinuousMonoidHom.toContinuousMap
        (𝓝 (ContinuousMonoidHom.toContinuousMap χ₀)) :=
      (ContinuousMonoidHom.isInducing_toContinuousMap (Multiplicative K) Circle).nhds_eq_comap χ₀
    rw [heq]
    exact Filter.preimage_mem_comap hW_nhd
  refine Filter.eventually_of_mem hU_nhd fun χ hχ ↦ ?_
  have hclose : ∀ x ∈ C, ‖(χ (Multiplicative.ofAdd x) : ℂ) -
      (χ₀ (Multiplicative.ofAdd x) : ℂ)‖ < ε / 5 := fun x hx ↦ by
    have hdist : dist (χ₀ (Multiplicative.ofAdd x)) (χ (Multiplicative.ofAdd x)) < ε / 5 :=
      hχ (Multiplicative.ofAdd x) ⟨x, hx, rfl⟩
    rw [dist_comm] at hdist
    have hdist' : dist (χ (Multiplicative.ofAdd x) : ℂ) (χ₀ (Multiplicative.ofAdd x) : ℂ) < ε / 5 :=
      hdist
    rwa [Complex.dist_eq] at hdist'
  let g : K → ℂ := fun x ↦ (χ (Multiplicative.ofAdd x) : ℂ)
  let g₀ : K → ℂ := fun x ↦ (χ₀ (Multiplicative.ofAdd x) : ℂ)
  have hg_int : Integrable g μ :=
    Integrable.of_bound
      (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ by simp [g])
  have hg₀_int : Integrable g₀ μ :=
    Integrable.of_bound
      (continuous_subtype_val.comp (χ₀.continuous.comp continuous_ofAdd)).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ by simp [g₀])
  have hC_mset : MeasurableSet C := hC_comp.isClosed.measurableSet
  have hbound : ∀ x : K, ‖g x - g₀ x‖ ≤
      C.indicator (fun _ ↦ ε / 5) x + Cᶜ.indicator (fun _ ↦ 2) x := by
    intro x
    by_cases hx : x ∈ C
    · have hxc : x ∉ Cᶜ := fun h ↦ h hx
      rw [indicator_of_mem hx, indicator_of_notMem hxc, add_zero]
      exact (hclose x hx).le
    · have hxc : x ∈ Cᶜ := hx
      rw [indicator_of_notMem hx, indicator_of_mem hxc, zero_add]
      calc ‖g x - g₀ x‖ ≤ ‖g x‖ + ‖g₀ x‖ := norm_sub_le _ _
        _ = 1 + 1 := by simp [g, g₀]
        _ = 2 := by norm_num
  have hint_diff : ‖lcaCharFun μ χ - lcaCharFun μ χ₀‖ ≤
      ∫ x : K, (C.indicator (fun _ ↦ ε / 5) x + Cᶜ.indicator (fun _ ↦ 2) x) ∂μ := by
    rw [lcaCharFun_def, lcaCharFun_def, ← integral_sub hg_int hg₀_int]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hg_int.sub hg₀_int).norm ?_ hbound)
    exact ((integrable_const (ε / 5)).indicator hC_mset).add
      ((integrable_const 2).indicator hC_mset.compl)
  have hint_rhs : (∫ x : K, (C.indicator (fun _ ↦ ε / 5) x + Cᶜ.indicator (fun _ ↦ 2) x) ∂μ) =
      μ.real C * (ε / 5) + μ.real Cᶜ * 2 := by
    rw [integral_add ((integrable_const (ε / 5)).indicator hC_mset)
        ((integrable_const 2).indicator hC_mset.compl),
      integral_indicator hC_mset, integral_indicator hC_mset.compl,
      integral_const, integral_const, smul_eq_mul, smul_eq_mul]
    simp [Measure.real]
  have hμC_le : μ.real C ≤ 1 := by
    refine (measureReal_mono (subset_univ C)).trans_eq ?_
    simp [Measure.real]
  rw [Complex.dist_eq]
  calc ‖lcaCharFun μ χ - lcaCharFun μ χ₀‖
      ≤ μ.real C * (ε / 5) + μ.real Cᶜ * 2 := hint_diff.trans hint_rhs.le
    _ ≤ 1 * (ε / 5) + (ε / 5) * 2 := by gcongr
    _ < ε := by linarith

/-- If a continuous map `f : PontryaginDual (Multiplicative K) → ℂ` satisfies `f 1 = 1`,
`f (χ * ψ) = f χ * f ψ`, `‖f χ‖ = 1`, and `lcaCharFun ν χ = f χ * lcaCharFun μ χ` for all `χ`,
then `ν` is a translate of `μ`. -/
theorem exists_map_add_eq_of_isUnitaryMul {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K] [PolishSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : PontryaginDual (Multiplicative K) → ℂ)
    (hf_cont : Continuous f) (hf_one : f 1 = 1)
    (hf_mul : ∀ χ ψ, f (χ * ψ) = f χ * f ψ)
    (hf_norm : ∀ χ, ‖f χ‖ = 1)
    (hchar : ∀ χ, lcaCharFun ν χ = f χ * lcaCharFun μ χ) :
    ∃ α : K, ν = μ.map (· + α) := by
  let u : PontryaginDual (PontryaginDual (Multiplicative K)) :=
    { toFun := fun χ ↦ ⟨f χ, mem_sphere_zero_iff_norm.mpr (hf_norm χ)⟩
      map_one' := Subtype.ext hf_one
      map_mul' := fun χ ψ ↦ Subtype.ext (hf_mul χ ψ)
      continuous_toFun := hf_cont.subtype_mk _ }
  exact exists_map_add_eq_of_forall_lcaCharFun_eq_mul u hchar

private def dualMulAdd {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] (c : K) :
    Additive (PontryaginDual (Multiplicative K)) →+
      Additive (PontryaginDual (Multiplicative K)) where
  toFun χ := Additive.ofMul (dualMul c χ.toMul)
  map_zero' := by simp
  map_add' χ₁ χ₂ := by simp [toMul_add, map_mul, ofMul_mul]

private lemma dualMulAdd_apply {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (c : K) (χ : Additive (PontryaginDual (Multiplicative K))) :
    dualMulAdd c χ = Additive.ofMul (dualMul c χ.toMul) := rfl

private lemma dualMulAdd_mul {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (a b : K) (χ : Additive (PontryaginDual (Multiplicative K))) :
    dualMulAdd (a * b) χ = dualMulAdd b (dualMulAdd a χ) := by
  simp [dualMulAdd_apply, dualMul_mul]

private lemma dualMulAdd_sub {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (a b : K) (χ : Additive (PontryaginDual (Multiplicative K))) :
    dualMulAdd (a - b) χ = dualMulAdd a χ - dualMulAdd b χ := by
  rw [sub_eq_add_neg]
  simp [dualMulAdd_apply, dualMul_add, dualMul_neg, ofMul_mul, ofMul_inv, sub_eq_add_neg]

private lemma dualMulAdd_one {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (χ : Additive (PontryaginDual (Multiplicative K))) :
    dualMulAdd (1 : K) χ = χ := by
  simp [dualMulAdd_apply, dualMul_one]

private lemma dualMulAdd_inv_cancel {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {c : K} (hc : c ≠ 0) (χ : Additive (PontryaginDual (Multiplicative K))) :
    dualMulAdd c (dualMulAdd c⁻¹ χ) = χ := by
  simp [dualMulAdd_apply, dualMul_inv_cancel hc]

private lemma dualMulAdd_det_comb {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {c₂ c₃ d₂ d₃ : K} (hdet : c₂ * d₃ ≠ c₃ * d₂)
    (y : Additive (PontryaginDual (Multiplicative K))) :
    let g := dualMulAdd (c₂ * d₃ - c₃ * d₂)⁻¹ y
    dualMulAdd c₂ (dualMulAdd d₃ g) + dualMulAdd d₂ (-dualMulAdd c₃ g) = y ∧
      dualMulAdd c₃ (dualMulAdd d₃ g) + dualMulAdd d₃ (-dualMulAdd c₃ g) = 0 := by
  intro g
  have hd : c₂ * d₃ - c₃ * d₂ ≠ 0 := sub_ne_zero.mpr hdet
  have h1 : (c₂ * d₃ - c₃ * d₂)⁻¹ * d₃ * c₂ - (c₂ * d₃ - c₃ * d₂)⁻¹ * c₃ * d₂ = 1 := by
    field_simp
  have h2 : (c₂ * d₃ - c₃ * d₂)⁻¹ * d₃ * c₃ = (c₂ * d₃ - c₃ * d₂)⁻¹ * c₃ * d₃ := by ring
  refine ⟨?_, ?_⟩
  · simp only [g, map_neg, ← dualMulAdd_mul, ← sub_eq_add_neg, ← dualMulAdd_sub, h1, dualMulAdd_one]
  · simp only [g, map_neg, ← dualMulAdd_mul, h2, add_neg_cancel]

private lemma fwdDiff_iter_three_eq_zero_of_addEq {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K]
    (Φ₁ Φ₂ Φ₃ Φ₄ : Additive (PontryaginDual (Multiplicative K)) → ℂ)
    {c₂ c₃ d₂ d₃ : K} (hc₂ : c₂ ≠ 0) (hd₂ : d₂ ≠ 0) (hdet : c₂ * d₃ ≠ c₃ * d₂)
    (heq : ∀ u v, Φ₁ u + Φ₂ (dualMulAdd c₂ u + dualMulAdd d₂ v) +
      Φ₃ (dualMulAdd c₃ u + dualMulAdd d₃ v) + Φ₄ v = 0)
    (y h : Additive (PontryaginDual (Multiplicative K))) :
    Δ_[h]^[3] Φ₂ y = 0 := by
  let g := dualMulAdd (c₂ * d₃ - c₃ * d₂)⁻¹ h
  let δu₁ := dualMulAdd d₃ g
  let δv₁ := -dualMulAdd c₃ g
  obtain ⟨hcomb₁, hcomb₂⟩ := dualMulAdd_det_comb hdet h
  have harg₂ : ∀ u v, dualMulAdd c₂ (u + δu₁) + dualMulAdd d₂ (v + δv₁) =
      (dualMulAdd c₂ u + dualMulAdd d₂ v) + h := fun u v ↦ by
    rw [map_add, map_add, add_add_add_comm, hcomb₁]
  have harg₃ : ∀ u v, dualMulAdd c₃ (u + δu₁) + dualMulAdd d₃ (v + δv₁) =
      dualMulAdd c₃ u + dualMulAdd d₃ v := fun u v ↦ by
    rw [map_add, map_add, add_add_add_comm, hcomb₂, add_zero]
  have hstep1 : ∀ u v, Δ_[δu₁] Φ₁ u + Δ_[h] Φ₂ (dualMulAdd c₂ u + dualMulAdd d₂ v) +
      Δ_[δv₁] Φ₄ v = 0 := by
    intro u v
    have h1 := heq (u + δu₁) (v + δv₁)
    have h0 := heq u v
    rw [harg₂, harg₃] at h1
    dsimp only [fwdDiff]
    linear_combination h1 - h0
  let δu₂ := dualMulAdd c₂⁻¹ h
  have hstep2 : ∀ u v, Δ_[δu₂] (Δ_[δu₁] Φ₁) u +
      Δ_[h]^[2] Φ₂ (dualMulAdd c₂ u + dualMulAdd d₂ v) = 0 := by
    intro u v
    have h1 := hstep1 (u + δu₂) v
    have h0 := hstep1 u v
    have hu2 : dualMulAdd c₂ (u + δu₂) + dualMulAdd d₂ v =
        (dualMulAdd c₂ u + dualMulAdd d₂ v) + h := by
      rw [map_add, dualMulAdd_inv_cancel hc₂, add_right_comm]
    rw [hu2] at h1
    rw [Function.iterate_succ_apply' (f := Δ_[h]) 1 Φ₂, Function.iterate_one]
    dsimp only [fwdDiff] at h1 h0 ⊢
    linear_combination h1 - h0
  let δv₃ := dualMulAdd d₂⁻¹ h
  have hstep3 : ∀ u v, Δ_[h]^[3] Φ₂ (dualMulAdd c₂ u + dualMulAdd d₂ v) = 0 := by
    intro u v
    have h1 := hstep2 u (v + δv₃)
    have h0 := hstep2 u v
    have hv3 : dualMulAdd c₂ u + dualMulAdd d₂ (v + δv₃) =
        (dualMulAdd c₂ u + dualMulAdd d₂ v) + h := by
      rw [map_add, dualMulAdd_inv_cancel hd₂, add_assoc]
    rw [hv3] at h1
    rw [Function.iterate_succ_apply' (f := Δ_[h]) 2 Φ₂]
    dsimp only [fwdDiff]
    linear_combination h1 - h0
  have hres := hstep3 (dualMulAdd c₂⁻¹ y) 0
  rwa [dualMulAdd_inv_cancel hc₂, map_zero, add_zero] at hres

private lemma mul_eq_of_four_term_eq {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] (htwo : (2 : K) ≠ 0)
    (G₁ G₂ G₃ G₄ : Additive (PontryaginDual (Multiplicative K)) → ℂ)
    {c₂ c₃ d₂ d₃ : K} (hc₂ : c₂ ≠ 0) (hd₂ : d₂ ≠ 0) (hdet : c₂ * d₃ ≠ c₃ * d₂)
    (hG_ne : ∀ u, G₁ u ≠ 0 ∧ G₂ u ≠ 0 ∧ G₃ u ≠ 0 ∧ G₄ u ≠ 0)
    (hG₂_zero : G₂ 0 = 1)
    (hG₂_neg : ∀ u, G₂ (-u) = star (G₂ u))
    (hG₂_norm : ∀ u, ‖G₂ u‖ = 1)
    (heq : ∀ u v, G₁ u * G₂ (dualMulAdd c₂ u + dualMulAdd d₂ v) *
      G₃ (dualMulAdd c₃ u + dualMulAdd d₃ v) * G₄ v = 1) :
    ∀ x y, G₂ (x + y) = G₂ x * G₂ y := by
  have hG₂_inv : ∀ u, G₂ u * G₂ (-u) = 1 := fun u ↦ by
    rw [hG₂_neg u, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hG₂_norm u]
    norm_num
  have hsq_diff : ∀ x y, G₂ (x + y) * G₂ (x - y) = G₂ x ^ 2 := by
    intro x y
    let g := dualMulAdd (c₂ * d₃ - c₃ * d₂)⁻¹ y
    let s₁ := dualMulAdd d₃ g
    let t₁ := -dualMulAdd c₃ g
    let s₂ := dualMulAdd c₂⁻¹ x
    let t₂ := -dualMulAdd d₂⁻¹ y
    obtain ⟨hA1, hB1⟩ := dualMulAdd_det_comb hdet y
    have hA2 : dualMulAdd c₂ s₂ = x := dualMulAdd_inv_cancel hc₂ x
    have hA3 : dualMulAdd d₂ t₂ = -y := by
      rw [map_neg, dualMulAdd_inv_cancel hd₂ y]
    let w₂ := dualMulAdd c₃ s₂
    let w₃ := dualMulAdd d₃ t₂
    have e000 := heq 0 0
    have e110 := heq (s₁ + s₂) t₁
    have e101 := heq s₁ (t₁ + t₂)
    have e011 := heq s₂ t₂
    have o100 := heq s₁ t₁
    have o010 := heq s₂ 0
    have o001 := heq 0 t₂
    have o111 := heq (s₁ + s₂) (t₁ + t₂)
    simp only [map_zero, add_zero, hG₂_zero] at e000 o010
    have hA_110 : dualMulAdd c₂ (s₁ + s₂) + dualMulAdd d₂ t₁ = x + y := by
      rw [map_add, add_right_comm, hA1, hA2, add_comm]
    have hB_110 : dualMulAdd c₃ (s₁ + s₂) + dualMulAdd d₃ t₁ = w₂ := by
      rw [map_add, add_right_comm, hB1, zero_add]
    have hA_101 : dualMulAdd c₂ s₁ + dualMulAdd d₂ (t₁ + t₂) = 0 := by
      rw [map_add, ← add_assoc, hA1, hA3, add_neg_cancel]
    have hB_101 : dualMulAdd c₃ s₁ + dualMulAdd d₃ (t₁ + t₂) = w₃ := by
      rw [map_add, ← add_assoc, hB1, zero_add]
    have hA_011 : dualMulAdd c₂ s₂ + dualMulAdd d₂ t₂ = x - y := by
      rw [hA2, hA3, sub_eq_add_neg]
    have hB_011 : dualMulAdd c₃ s₂ + dualMulAdd d₃ t₂ = w₂ + w₃ := rfl
    have hA_111 : dualMulAdd c₂ (s₁ + s₂) + dualMulAdd d₂ (t₁ + t₂) = x := by
      rw [map_add, map_add, add_add_add_comm, hA1, hA2, hA3, add_left_comm, add_neg_cancel,
        add_zero]
    have hB_111 : dualMulAdd c₃ (s₁ + s₂) + dualMulAdd d₃ (t₁ + t₂) = w₂ + w₃ := by
      rw [map_add, map_add, add_add_add_comm, hB1, zero_add]
    rw [hA_110, hB_110] at e110
    rw [hA_101, hB_101, hG₂_zero] at e101
    rw [hA_011, hB_011] at e011
    rw [hA1, hB1] at o100
    rw [hA2] at o010
    change G₁ s₂ * G₂ x * G₃ w₂ * G₄ 0 = 1 at o010
    rw [map_zero, zero_add, hA3, map_zero, zero_add] at o001
    change G₁ 0 * G₂ (-y) * G₃ w₃ * G₄ t₂ = 1 at o001
    rw [hA_111, hB_111] at o111
    let C : ℂ :=
      (G₁ 0 * G₁ s₁ * G₁ s₂ * G₁ (s₁ + s₂)) *
      (G₃ 0 * G₃ w₂ * G₃ w₃ * G₃ (w₂ + w₃)) *
      (G₄ 0 * G₄ t₁ * G₄ t₂ * G₄ (t₁ + t₂))
    have hC_ne : C ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hG_ne 0).1 (hG_ne s₁).1) (hG_ne s₂).1)
          (hG_ne (s₁ + s₂)).1
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hG_ne 0).2.2.1 (hG_ne w₂).2.2.1)
          (hG_ne w₃).2.2.1) (hG_ne (w₂ + w₃)).2.2.1
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hG_ne 0).2.2.2 (hG_ne t₁).2.2.2)
          (hG_ne t₂).2.2.2) (hG_ne (t₁ + t₂)).2.2.2
    have heven : C * (G₂ (x + y) * G₂ (x - y)) = 1 := by
      calc C * (G₂ (x + y) * G₂ (x - y))
          = (G₁ 0 * 1 * G₃ 0 * G₄ 0) *
            (G₁ (s₁ + s₂) * G₂ (x + y) * G₃ w₂ * G₄ t₁) *
            (G₁ s₁ * 1 * G₃ w₃ * G₄ (t₁ + t₂)) *
            (G₁ s₂ * G₂ (x - y) * G₃ (w₂ + w₃) * G₄ t₂) := by ring
        _ = 1 * 1 * 1 * 1 := by rw [e000, e110, e101, e011]
        _ = 1 := by norm_num
    have hodd : C * G₂ x ^ 2 = 1 := by
      calc C * G₂ x ^ 2
          = C * G₂ x ^ 2 * (G₂ y * G₂ (-y)) := by rw [hG₂_inv y, mul_one]
        _ = (G₁ s₁ * G₂ y * G₃ 0 * G₄ t₁) *
            (G₁ s₂ * G₂ x * G₃ w₂ * G₄ 0) *
            (G₁ 0 * G₂ (-y) * G₃ w₃ * G₄ t₂) *
            (G₁ (s₁ + s₂) * G₂ x * G₃ (w₂ + w₃) * G₄ (t₁ + t₂)) := by ring
        _ = 1 * 1 * 1 * 1 := by rw [o100, o010, o001, o111]
        _ = 1 := by norm_num
    exact mul_left_cancel₀ hC_ne (heven.trans hodd.symm)
  have hsq_add : ∀ x y, G₂ (x + y) ^ 2 = G₂ x ^ 2 * G₂ y ^ 2 := fun x y ↦ by
    have h1 := hsq_diff x y
    have h2 := hsq_diff y x
    have hcomm : y + x = x + y := add_comm y x
    have hneg : y - x = -(x - y) := (neg_sub x y).symm
    rw [hcomm, hneg] at h2
    calc G₂ (x + y) ^ 2
        = G₂ (x + y) ^ 2 * (G₂ (x - y) * G₂ (-(x - y))) := by rw [hG₂_inv (x - y), mul_one]
      _ = (G₂ (x + y) * G₂ (x - y)) * (G₂ (x + y) * G₂ (-(x - y))) := by ring
      _ = G₂ x ^ 2 * G₂ y ^ 2 := by rw [h1, h2]
  have htwo_eq : ∀ x, dualMulAdd (2 : K) x = x + x := fun x ↦ by
    have h2 : (2 : K) = 1 + 1 := one_add_one_eq_two.symm
    rw [h2]
    simp [dualMulAdd_apply, dualMul_add, dualMul_one, ofMul_mul]
  have hsq_two : ∀ x, G₂ (dualMulAdd (2 : K) x) = G₂ x ^ 2 := fun x ↦ by
    have hxx := hsq_diff x x
    rw [sub_self, hG₂_zero, mul_one, ← htwo_eq x] at hxx
    exact hxx
  intro x y
  let x' := dualMulAdd (2 : K)⁻¹ x
  let y' := dualMulAdd (2 : K)⁻¹ y
  have hx' : dualMulAdd (2 : K) x' = x := dualMulAdd_inv_cancel htwo x
  have hy' : dualMulAdd (2 : K) y' = y := dualMulAdd_inv_cancel htwo y
  calc G₂ (x + y)
      = G₂ (dualMulAdd (2 : K) x' + dualMulAdd (2 : K) y') := by rw [hx', hy']
    _ = G₂ (dualMulAdd (2 : K) (x' + y')) := by rw [← map_add]
    _ = G₂ (x' + y') ^ 2 := hsq_two (x' + y')
    _ = G₂ x' ^ 2 * G₂ y' ^ 2 := hsq_add x' y'
    _ = G₂ (dualMulAdd (2 : K) x') * G₂ (dualMulAdd (2 : K) y') := by rw [hsq_two x', hsq_two y']
    _ = G₂ x * G₂ y := by rw [hx', hy']

private lemma isUnitaryMul_inv_of_isUnitaryMul {K : Type*} [Field K] [TopologicalSpace K]
    (f : PontryaginDual (Multiplicative K) → ℂ)
    (hf_cont : Continuous f) (hf_one : f 1 = 1)
    (hf_mul : ∀ χ ψ, f (χ * ψ) = f χ * f ψ) (hf_norm : ∀ χ, ‖f χ‖ = 1) :
    Continuous (fun χ ↦ (f χ)⁻¹) ∧ (f 1)⁻¹ = 1 ∧
      (∀ χ ψ, (f (χ * ψ))⁻¹ = (f χ)⁻¹ * (f ψ)⁻¹) ∧ (∀ χ, ‖(f χ)⁻¹‖ = 1) := by
  refine ⟨hf_cont.inv₀ fun χ h0 ↦ ?_, by simp [hf_one], fun χ ψ ↦ ?_, fun χ ↦ ?_⟩
  · have h1 := hf_norm χ
    rw [h0, norm_zero] at h1
    norm_num at h1
  · rw [hf_mul χ ψ, mul_inv]
  · rw [norm_inv, hf_norm χ, inv_one]

/-- **Non-degenerate case of the four-term LCA functional equation**: if `K` is a Polish LCA
topological field whose dual consists of compact elements and `(2 : K) ≠ 0`, and four independent
`K`-valued random variables `ξ₀, ξ₁, ξ₂, ξ₃` with nowhere-vanishing characteristic functions satisfy
`(ξ₀ + a₂ ξ₁ + a₃ ξ₂, b₂ ξ₁ + b₃ ξ₂ + ξ₃) =ᵈ (η₀ + a₂ η₁ + a₃ η₂, b₂ η₁ + b₃ η₂ + η₃)`
with `a₂, a₃, b₂, b₃ ≠ 0` and `a₂ b₃ ≠ a₃ b₂`, then each `ηⱼ` has the same distribution as a
translate of `ξⱼ`. -/
theorem lca_linearForms_of_det_ne {K Ω Ω' : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K] [PolishSpace K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hcomp : ∀ χ : Additive (PontryaginDual (Multiplicative K)),
      TopologicalAddGroup.IsCompactElement χ)
    (htwo : (2 : K) ≠ 0)
    {a₂ a₃ b₂ b₃ : K} (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdet : a₂ * b₃ ≠ a₃ * b₂)
    {ξ : Fin 4 → Ω → K} (hξ_indep : iIndepFun ξ P)
    (hξ_meas : ∀ j : Fin 4, AEMeasurable (ξ j) P)
    (hξ_ne : ∀ (j : Fin 4) (χ : PontryaginDual (Multiplicative K)),
      lcaCharFun (P.map (ξ j)) χ ≠ 0)
    {η : Fin 4 → Ω' → K} (hη_indep : iIndepFun η P')
    (hη_meas : ∀ j : Fin 4, AEMeasurable (η j) P')
    (hη_ne : ∀ (j : Fin 4) (χ : PontryaginDual (Multiplicative K)),
      lcaCharFun (P'.map (η j)) χ ≠ 0)
    (hident : IdentDistrib
      (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P') :
    ∀ j : Fin 4, ∃ α : K, P'.map (η j) = (P.map (ξ j)).map (· + α) := by
  let f : Fin 4 → PontryaginDual (Multiplicative K) → ℂ := fun j χ ↦
    lcaCharFun (P'.map (η j)) χ / lcaCharFun (P.map (ξ j)) χ
  have hf_ne : ∀ j χ, f j χ ≠ 0 := fun j χ ↦ div_ne_zero (hη_ne j χ) (hξ_ne j χ)
  have hf_one : ∀ j, f j 1 = 1 := fun j ↦ by simp [f]
  have hf_cont : ∀ j, Continuous (f j) := fun j ↦
    (continuous_lcaCharFun (P'.map (η j))).div
      (continuous_lcaCharFun (P.map (ξ j))) (hξ_ne j)
  have hf_inv : ∀ j χ, f j χ⁻¹ = star (f j χ) := fun j χ ↦ by
    simp only [f, lcaCharFun_neg_eq_conj, star_div₀]
  have hchar_eq := (identDistrib_linearForms_iff hξ_indep hξ_meas hη_indep hη_meas).mp hident
  have hfunc : ∀ χ₁ χ₂ : PontryaginDual (Multiplicative K),
      f 0 χ₁ * f 1 (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
      f 2 (dualMul a₃ χ₁ * dualMul b₃ χ₂) * f 3 χ₂ = 1 := by
    intro χ₁ χ₂
    have h := hchar_eq χ₁ χ₂
    have hden : lcaCharFun (P.map (ξ 0)) χ₁ *
        lcaCharFun (P.map (ξ 1)) (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
        lcaCharFun (P.map (ξ 2)) (dualMul a₃ χ₁ * dualMul b₃ χ₂) *
        lcaCharFun (P.map (ξ 3)) χ₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hξ_ne 0 _) (hξ_ne 1 _)) (hξ_ne 2 _)) (hξ_ne 3 _)
    simp only [f]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_eq_iff hden, one_mul]
    exact h.symm
  let F : Fin 4 → Additive (PontryaginDual (Multiplicative K)) → ℂ := fun j y ↦ f j y.toMul
  have hF_ne : ∀ y, F 0 y ≠ 0 ∧ F 1 y ≠ 0 ∧ F 2 y ≠ 0 ∧ F 3 y ≠ 0 :=
    fun y ↦ ⟨hf_ne 0 y.toMul, hf_ne 1 y.toMul, hf_ne 2 y.toMul, hf_ne 3 y.toMul⟩
  have hF_func : ∀ u v, F 0 u * F 1 (dualMulAdd a₂ u + dualMulAdd b₂ v) *
      F 2 (dualMulAdd a₃ u + dualMulAdd b₃ v) * F 3 v = 1 := by
    intro u v
    simpa [F, dualMulAdd_apply, toMul_add, map_mul] using hfunc u.toMul v.toMul
  let θ : Fin 4 → Additive (PontryaginDual (Multiplicative K)) → ℂ := fun j y ↦
    ((Real.log ‖F j y‖ : ℝ) : ℂ)
  have hθ_cont : ∀ j, Continuous (θ j) := fun j ↦
    Complex.continuous_ofReal.comp
      (((hf_cont j).comp continuous_toMul).norm.log
        (fun y ↦ norm_ne_zero_iff.mpr (hf_ne j y.toMul)))
  have hθ_zero : ∀ j, θ j 0 = 0 := fun j ↦ by
    simp [θ, F, hf_one j]
  have hθ_func : ∀ u v, θ 0 u + θ 1 (dualMulAdd a₂ u + dualMulAdd b₂ v) +
      θ 2 (dualMulAdd a₃ u + dualMulAdd b₃ v) + θ 3 v = 0 := by
    intro u v
    have hprod := congrArg (fun z : ℂ ↦ ((Real.log ‖z‖ : ℝ) : ℂ)) (hF_func u v)
    simp only [norm_one, Real.log_one, Complex.ofReal_zero] at hprod
    have hn0 : ‖F 0 u‖ ≠ 0 := norm_ne_zero_iff.mpr (hf_ne 0 _)
    have hn1 : ‖F 1 (dualMulAdd a₂ u + dualMulAdd b₂ v)‖ ≠ 0 := norm_ne_zero_iff.mpr (hf_ne 1 _)
    have hn2 : ‖F 2 (dualMulAdd a₃ u + dualMulAdd b₃ v)‖ ≠ 0 := norm_ne_zero_iff.mpr (hf_ne 2 _)
    have hn3 : ‖F 3 v‖ ≠ 0 := norm_ne_zero_iff.mpr (hf_ne 3 _)
    simp only [θ]
    rw [norm_mul, norm_mul, norm_mul,
      Real.log_mul (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3,
      Real.log_mul (mul_ne_zero hn0 hn1) hn2,
      Real.log_mul hn0 hn1] at hprod
    push_cast at hprod
    exact hprod
  have hθ₁_norm : ∀ χ, ‖f 1 χ‖ = 1 := by
    intro χ
    have hpoly : ∀ y h, Δ_[h]^[3] (θ 1) y = 0 :=
      fwdDiff_iter_three_eq_zero_of_addEq (θ 0) (θ 1) (θ 2) (θ 3) ha₂ hb₂ hdet hθ_func
    have hconst := lemma_3_1 hcomp (hθ_cont 1) ⟨2, hpoly⟩ (Additive.ofMul χ)
    rw [hθ_zero 1] at hconst
    have hlog0 : Real.log ‖f 1 χ‖ = 0 := by
      simpa [θ, F] using Complex.ofReal_injective hconst
    have hpos : 0 < ‖f 1 χ‖ := norm_pos_iff.mpr (hf_ne 1 χ)
    rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hm1
    · exact absurd h0 hpos.ne'
    · exact h1
    · linarith
  have hθ₂_norm : ∀ χ, ‖f 2 χ‖ = 1 := by
    intro χ
    have hθ_func' : ∀ u v, θ 0 u + θ 2 (dualMulAdd a₃ u + dualMulAdd b₃ v) +
        θ 1 (dualMulAdd a₂ u + dualMulAdd b₂ v) + θ 3 v = 0 := fun u v ↦ by
      linear_combination hθ_func u v
    have hpoly : ∀ y h, Δ_[h]^[3] (θ 2) y = 0 :=
      fwdDiff_iter_three_eq_zero_of_addEq (θ 0) (θ 2) (θ 1) (θ 3) ha₃ hb₃ hdet.symm hθ_func'
    have hconst := lemma_3_1 hcomp (hθ_cont 2) ⟨2, hpoly⟩ (Additive.ofMul χ)
    rw [hθ_zero 2] at hconst
    have hlog0 : Real.log ‖f 2 χ‖ = 0 := by
      simpa [θ, F] using Complex.ofReal_injective hconst
    have hpos : 0 < ‖f 2 χ‖ := norm_pos_iff.mpr (hf_ne 2 χ)
    rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hm1
    · exact absurd h0 hpos.ne'
    · exact h1
    · linarith
  have hF₁_mul : ∀ χ ψ, f 1 (χ * ψ) = f 1 χ * f 1 ψ := by
    have hmul := mul_eq_of_four_term_eq htwo (F 0) (F 1) (F 2) (F 3) ha₂ hb₂ hdet hF_ne
      (hf_one 1) (fun u ↦ hf_inv 1 u.toMul) (fun u ↦ hθ₁_norm u.toMul) hF_func
    intro χ ψ
    simpa [F] using hmul (Additive.ofMul χ) (Additive.ofMul ψ)
  have hF₂_mul : ∀ χ ψ, f 2 (χ * ψ) = f 2 χ * f 2 ψ := by
    have hF_func' : ∀ u v, F 0 u * F 2 (dualMulAdd a₃ u + dualMulAdd b₃ v) *
        F 1 (dualMulAdd a₂ u + dualMulAdd b₂ v) * F 3 v = 1 := fun u v ↦ by
      calc F 0 u * F 2 (dualMulAdd a₃ u + dualMulAdd b₃ v) *
          F 1 (dualMulAdd a₂ u + dualMulAdd b₂ v) * F 3 v
          = F 0 u * F 1 (dualMulAdd a₂ u + dualMulAdd b₂ v) *
            F 2 (dualMulAdd a₃ u + dualMulAdd b₃ v) * F 3 v := by ring
        _ = 1 := hF_func u v
    have hF_ne' : ∀ y, F 0 y ≠ 0 ∧ F 2 y ≠ 0 ∧ F 1 y ≠ 0 ∧ F 3 y ≠ 0 :=
      fun y ↦ ⟨(hF_ne y).1, (hF_ne y).2.2.1, (hF_ne y).2.1, (hF_ne y).2.2.2⟩
    have hmul := mul_eq_of_four_term_eq htwo (F 0) (F 2) (F 1) (F 3) ha₃ hb₃ hdet.symm hF_ne'
      (hf_one 2) (fun u ↦ hf_inv 2 u.toMul) (fun u ↦ hθ₂_norm u.toMul) hF_func'
    intro χ ψ
    simpa [F] using hmul (Additive.ofMul χ) (Additive.ofMul ψ)
  have hf₀_eq : ∀ χ, f 0 χ = (f 1 (dualMul a₂ χ) * f 2 (dualMul a₃ χ))⁻¹ := fun χ ↦ by
    have h := hfunc χ 1
    simp only [map_one, mul_one, hf_one 3] at h
    rw [mul_assoc] at h
    exact eq_inv_of_mul_eq_one_left h
  have hf₃_eq : ∀ χ, f 3 χ = (f 1 (dualMul b₂ χ) * f 2 (dualMul b₃ χ))⁻¹ := fun χ ↦ by
    have h := hfunc 1 χ
    simp only [map_one, one_mul, hf_one 0] at h
    exact eq_inv_of_mul_eq_one_right h
  have hF₀_prop : Continuous (f 0) ∧ f 0 1 = 1 ∧ (∀ χ ψ, f 0 (χ * ψ) = f 0 χ * f 0 ψ) ∧
      ∀ χ, ‖f 0 χ‖ = 1 := by
    let p : PontryaginDual (Multiplicative K) → ℂ := fun χ ↦
      f 1 (dualMul a₂ χ) * f 2 (dualMul a₃ χ)
    have hp_cont : Continuous p :=
      ((hf_cont 1).comp (continuous_dualMul a₂)).mul ((hf_cont 2).comp (continuous_dualMul a₃))
    have hp_one : p 1 = 1 := by simp [p, hf_one 1, hf_one 2]
    have hp_mul : ∀ χ ψ, p (χ * ψ) = p χ * p ψ := fun χ ψ ↦ by
      simp only [p, map_mul, hF₁_mul, hF₂_mul]
      ring
    have hp_norm : ∀ χ, ‖p χ‖ = 1 := fun χ ↦ by
      simp only [p, norm_mul, hθ₁_norm, hθ₂_norm, mul_one]
    have hinv := isUnitaryMul_inv_of_isUnitaryMul p hp_cont hp_one hp_mul hp_norm
    have hfun0 : f 0 = fun χ ↦ (p χ)⁻¹ := funext hf₀_eq
    simpa [hfun0] using hinv
  have hF₃_prop : Continuous (f 3) ∧ f 3 1 = 1 ∧ (∀ χ ψ, f 3 (χ * ψ) = f 3 χ * f 3 ψ) ∧
      ∀ χ, ‖f 3 χ‖ = 1 := by
    let q : PontryaginDual (Multiplicative K) → ℂ := fun χ ↦
      f 1 (dualMul b₂ χ) * f 2 (dualMul b₃ χ)
    have hq_cont : Continuous q :=
      ((hf_cont 1).comp (continuous_dualMul b₂)).mul ((hf_cont 2).comp (continuous_dualMul b₃))
    have hq_one : q 1 = 1 := by simp [q, hf_one 1, hf_one 2]
    have hq_mul : ∀ χ ψ, q (χ * ψ) = q χ * q ψ := fun χ ψ ↦ by
      simp only [q, map_mul, hF₁_mul, hF₂_mul]
      ring
    have hq_norm : ∀ χ, ‖q χ‖ = 1 := fun χ ↦ by
      simp only [q, norm_mul, hθ₁_norm, hθ₂_norm, mul_one]
    have hinv := isUnitaryMul_inv_of_isUnitaryMul q hq_cont hq_one hq_mul hq_norm
    have hfun3 : f 3 = fun χ ↦ (q χ)⁻¹ := funext hf₃_eq
    simpa [hfun3] using hinv
  intro j
  have hratio : ∀ χ, lcaCharFun (P'.map (η j)) χ = f j χ * lcaCharFun (P.map (ξ j)) χ :=
    fun χ ↦ (div_mul_cancel₀ _ (hξ_ne j χ)).symm
  fin_cases j
  · exact exists_map_add_eq_of_isUnitaryMul (f 0) hF₀_prop.1 hF₀_prop.2.1 hF₀_prop.2.2.1
      hF₀_prop.2.2.2 hratio
  · exact exists_map_add_eq_of_isUnitaryMul (f 1) (hf_cont 1) (hf_one 1) hF₁_mul hθ₁_norm hratio
  · exact exists_map_add_eq_of_isUnitaryMul (f 2) (hf_cont 2) (hf_one 2) hF₂_mul hθ₂_norm hratio
  · exact exists_map_add_eq_of_isUnitaryMul (f 3) hF₃_prop.1 hF₃_prop.2.1 hF₃_prop.2.2.1
      hF₃_prop.2.2.2 hratio

/-- **Degenerate case of the four-term LCA functional equation**: when `a₂ b₃ = a₃ b₂` (without
requiring `(2 : K) ≠ 0` or `ξ₁ =ᵈ ξ₂`), the outer distributions `η₀` and `η₃` are translates of
`ξ₀` and `ξ₃`, and the product `(f₁ ∘ dualMul a₂) * (f₂ ∘ dualMul a₃)` of the middle characteristic
ratios is a continuous character evaluated at some `a : K`. -/
theorem lca_linearForms_of_det_eq {K Ω Ω' : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K] [PolishSpace K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hcomp : ∀ χ : Additive (PontryaginDual (Multiplicative K)),
      TopologicalAddGroup.IsCompactElement χ)
    {a₂ a₃ b₂ b₃ : K} (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdet : a₂ * b₃ = a₃ * b₂)
    {ξ : Fin 4 → Ω → K} (hξ_indep : iIndepFun ξ P)
    (hξ_meas : ∀ j : Fin 4, AEMeasurable (ξ j) P)
    (hξ_ne : ∀ (j : Fin 4) (χ : PontryaginDual (Multiplicative K)),
      lcaCharFun (P.map (ξ j)) χ ≠ 0)
    {η : Fin 4 → Ω' → K} (hη_indep : iIndepFun η P')
    (hη_meas : ∀ j : Fin 4, AEMeasurable (η j) P')
    (hη_ne : ∀ (j : Fin 4) (χ : PontryaginDual (Multiplicative K)),
      lcaCharFun (P'.map (η j)) χ ≠ 0)
    (hident : IdentDistrib
      (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P') :
    (∃ α₁ : K, P'.map (η 0) = (P.map (ξ 0)).map (· + α₁)) ∧
    (∃ α₄ : K, P'.map (η 3) = (P.map (ξ 3)).map (· + α₄)) ∧
    (∃ a : K, ∀ χ : PontryaginDual (Multiplicative K),
      (lcaCharFun (P'.map (η 1)) (dualMul a₂ χ) / lcaCharFun (P.map (ξ 1)) (dualMul a₂ χ)) *
      (lcaCharFun (P'.map (η 2)) (dualMul a₃ χ) / lcaCharFun (P.map (ξ 2)) (dualMul a₃ χ)) =
      (χ (Multiplicative.ofAdd a) : ℂ)) := by
  let f : Fin 4 → PontryaginDual (Multiplicative K) → ℂ := fun j χ ↦
    lcaCharFun (P'.map (η j)) χ / lcaCharFun (P.map (ξ j)) χ
  have hf_ne : ∀ j χ, f j χ ≠ 0 := fun j χ ↦ div_ne_zero (hη_ne j χ) (hξ_ne j χ)
  have hf_one : ∀ j, f j 1 = 1 := fun j ↦ by simp [f]
  have hf_cont : ∀ j, Continuous (f j) := fun j ↦
    (continuous_lcaCharFun (P'.map (η j))).div
      (continuous_lcaCharFun (P.map (ξ j))) (hξ_ne j)
  have hchar_eq := (identDistrib_linearForms_iff hξ_indep hξ_meas hη_indep hη_meas).mp hident
  have hfunc : ∀ χ₁ χ₂ : PontryaginDual (Multiplicative K),
      f 0 χ₁ * f 1 (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
      f 2 (dualMul a₃ χ₁ * dualMul b₃ χ₂) * f 3 χ₂ = 1 := by
    intro χ₁ χ₂
    have h := hchar_eq χ₁ χ₂
    have hden : lcaCharFun (P.map (ξ 0)) χ₁ *
        lcaCharFun (P.map (ξ 1)) (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
        lcaCharFun (P.map (ξ 2)) (dualMul a₃ χ₁ * dualMul b₃ χ₂) *
        lcaCharFun (P.map (ξ 3)) χ₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hξ_ne 0 _) (hξ_ne 1 _)) (hξ_ne 2 _)) (hξ_ne 3 _)
    simp only [f]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_eq_iff hden, one_mul]
    exact h.symm
  let c : K := b₂ / a₂
  have hc : c ≠ 0 := div_ne_zero hb₂ ha₂
  have hb₂_eq : b₂ = c * a₂ := (div_mul_cancel₀ b₂ ha₂).symm
  have hratio_coeff : a₂ / b₂ = a₃ / b₃ := (div_eq_div_iff hb₂ hb₃).mpr hdet
  have hb₃_eq : b₃ = c * a₃ := by
    calc b₃ = (b₃ / a₃) * a₃ := (div_mul_cancel₀ b₃ ha₃).symm
      _ = (a₃ / b₃)⁻¹ * a₃ := by rw [inv_div]
      _ = (a₂ / b₂)⁻¹ * a₃ := by rw [hratio_coeff]
      _ = c * a₃ := by rw [inv_div]
  let g : PontryaginDual (Multiplicative K) → ℂ := fun χ ↦
    f 1 (dualMul a₂ χ) * f 2 (dualMul a₃ χ)
  have hg_cont : Continuous g :=
    ((hf_cont 1).comp (continuous_dualMul a₂)).mul ((hf_cont 2).comp (continuous_dualMul a₃))
  have hg_one : g 1 = 1 := by simp [g, hf_one 1, hf_one 2]
  have hg_ne : ∀ χ, g χ ≠ 0 := fun χ ↦ mul_ne_zero (hf_ne 1 _) (hf_ne 2 _)
  have hfg : ∀ χ₁ χ₂ : PontryaginDual (Multiplicative K),
      f 0 χ₁ * g (χ₁ * dualMul c χ₂) * f 3 χ₂ = 1 := fun χ₁ χ₂ ↦ by
    have h2 : dualMul a₂ χ₁ * dualMul b₂ χ₂ = dualMul a₂ (χ₁ * dualMul c χ₂) := by
      rw [hb₂_eq, dualMul_mul, map_mul]
    have h3 : dualMul a₃ χ₁ * dualMul b₃ χ₂ = dualMul a₃ (χ₁ * dualMul c χ₂) := by
      rw [hb₃_eq, dualMul_mul, map_mul]
    have h := hfunc χ₁ χ₂
    rw [h2, h3] at h
    simpa [g, mul_assoc] using h
  have hf₀_eq : ∀ χ, f 0 χ = (g χ)⁻¹ := fun χ ↦ by
    have h := hfg χ 1
    simp only [map_one, mul_one, hf_one 3] at h
    exact eq_inv_of_mul_eq_one_left h
  have hf₃_eq : ∀ χ, f 3 χ = (g (dualMul c χ))⁻¹ := fun χ ↦ by
    have h := hfg 1 χ
    simp only [hf_one 0, one_mul] at h
    exact eq_inv_of_mul_eq_one_right h
  have hg_mul : ∀ χ ψ : PontryaginDual (Multiplicative K), g (χ * ψ) = g χ * g ψ := by
    intro χ ψ
    let χ₂ := dualMul c⁻¹ ψ
    have hχ₂ : dualMul c χ₂ = ψ := dualMul_inv_cancel hc ψ
    have h := hfg χ χ₂
    rw [hχ₂, hf₀_eq χ, hf₃_eq χ₂, hχ₂] at h
    have h1 : (g χ)⁻¹ * g (χ * ψ) * (g ψ)⁻¹ * (g χ * g ψ) = 1 * (g χ * g ψ) :=
      congrArg (· * (g χ * g ψ)) h
    have hgx : g χ ≠ 0 := hg_ne χ
    have hgψ : g ψ ≠ 0 := hg_ne ψ
    field_simp at h1
    exact h1
  let τ : Additive (PontryaginDual (Multiplicative K)) → ℂ := fun y ↦
    ((Real.log ‖g y.toMul‖ : ℝ) : ℂ)
  have hτ_cont : Continuous τ :=
    Complex.continuous_ofReal.comp
      ((hg_cont.comp continuous_toMul).norm.log fun y ↦ norm_ne_zero_iff.mpr (hg_ne y.toMul))
  have hτ_add : ∀ y h : Additive (PontryaginDual (Multiplicative K)), τ (y + h) = τ y + τ h := by
    intro y h
    simp only [τ, toMul_add, hg_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (hg_ne y.toMul))
        (norm_ne_zero_iff.mpr (hg_ne h.toMul))]
    push_cast
    rfl
  have hτ_poly : ∀ y h : Additive (PontryaginDual (Multiplicative K)), Δ_[h]^[2] τ y = 0 := by
    intro y h
    rw [Function.iterate_succ_apply', Function.iterate_one]
    simp only [fwdDiff, hτ_add]
    ring
  have hg_norm : ∀ χ, ‖g χ‖ = 1 := fun χ ↦ by
    have hconst := lemma_3_1 hcomp hτ_cont ⟨1, hτ_poly⟩ (Additive.ofMul χ)
    have hτ0 : τ 0 = 0 := by simp [τ, hg_one]
    rw [hτ0] at hconst
    have hlog0 : Real.log ‖g χ‖ = 0 := by
      simpa [τ] using Complex.ofReal_injective hconst
    have hpos : 0 < ‖g χ‖ := norm_pos_iff.mpr (hg_ne χ)
    rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hm1
    · exact absurd h0 hpos.ne'
    · exact h1
    · linarith
  have hF₀_prop := isUnitaryMul_inv_of_isUnitaryMul g hg_cont hg_one hg_mul hg_norm
  have hgc_cont : Continuous (fun χ ↦ g (dualMul c χ)) := hg_cont.comp (continuous_dualMul c)
  have hgc_one : g (dualMul c 1) = 1 := by simp [hg_one]
  have hgc_mul : ∀ χ ψ, g (dualMul c (χ * ψ)) = g (dualMul c χ) * g (dualMul c ψ) :=
    fun χ ψ ↦ by rw [map_mul, hg_mul]
  have hgc_norm : ∀ χ, ‖g (dualMul c χ)‖ = 1 := fun χ ↦ hg_norm (dualMul c χ)
  have hF₃_prop := isUnitaryMul_inv_of_isUnitaryMul (fun χ ↦ g (dualMul c χ))
    hgc_cont hgc_one hgc_mul hgc_norm
  have hfun0 : f 0 = fun χ ↦ (g χ)⁻¹ := funext hf₀_eq
  have hfun3 : f 3 = fun χ ↦ (g (dualMul c χ))⁻¹ := funext hf₃_eq
  refine ⟨?_, ?_, ?_⟩
  · refine exists_map_add_eq_of_isUnitaryMul (f 0) ?_ ?_ ?_ ?_
      fun χ ↦ (div_mul_cancel₀ _ (hξ_ne 0 χ)).symm
    · simpa [hfun0] using hF₀_prop.1
    · simpa [hfun0] using hF₀_prop.2.1
    · simpa [hfun0] using hF₀_prop.2.2.1
    · simpa [hfun0] using hF₀_prop.2.2.2
  · refine exists_map_add_eq_of_isUnitaryMul (f 3) ?_ ?_ ?_ ?_
      fun χ ↦ (div_mul_cancel₀ _ (hξ_ne 3 χ)).symm
    · simpa [hfun3] using hF₃_prop.1
    · simpa [hfun3] using hF₃_prop.2.1
    · simpa [hfun3] using hF₃_prop.2.2.1
    · simpa [hfun3] using hF₃_prop.2.2.2
  · let : T2Space (Multiplicative K) := ‹T2Space K›
    let u : PontryaginDual (PontryaginDual (Multiplicative K)) :=
      { toFun := fun χ ↦ ⟨g χ, mem_sphere_zero_iff_norm.mpr (hg_norm χ)⟩
        map_one' := Subtype.ext hg_one
        map_mul' := fun χ ψ ↦ Subtype.ext (hg_mul χ ψ)
        continuous_toFun := hg_cont.subtype_mk _ }
    let a : K := Multiplicative.toAdd ((PontryaginDual.evalEquiv (Multiplicative K)).symm u)
    refine ⟨a, fun χ ↦ ?_⟩
    have hu : χ (Multiplicative.ofAdd a) = u χ := PontryaginDual.apply_evalEquiv_symm u χ
    change g χ = (χ (Multiplicative.ofAdd a) : ℂ)
    rw [hu]
    rfl

end FunctionalEquation

/-! ### Section 4: Compact-Subgroup Sign-Flip Counterexamples -/

section Counterexample

private lemma lcaCharFun_map_emb {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    (ι : G →+ K) (hι_cont : Continuous ι)
    (γ : PontryaginDual (Multiplicative G) → ℝ) (h1 : γ 1 = 1)
    (hneg : ∀ h, γ h⁻¹ = γ h) (hsum : Summable (fun h ↦ |γ h|) ∧ (∑' h, |γ h|) < 2)
    (χ : PontryaginDual (Multiplicative K)) :
    let ιMul : Multiplicative G →ₜ* Multiplicative K :=
      ⟨ι.toMultiplicative, continuous_ofAdd.comp (hι_cont.comp continuous_toAdd)⟩
    lcaCharFun ((compactFourierProbMeasure γ).map ι) χ =
      (γ (PontryaginDual.map ιMul χ) : ℂ) := by
  intro ιMul
  have hae : AEStronglyMeasurable (fun x : K ↦ (χ (Multiplicative.ofAdd x) : ℂ))
      ((compactFourierProbMeasure γ).map ι) :=
    (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)).aestronglyMeasurable
  rw [lcaCharFun_def, integral_map hι_cont.measurable.aemeasurable hae]
  exact lcaCharFun_compactFourierProbMeasure γ h1 hneg hsum (PontryaginDual.map ιMul χ)

/-- Given a compact additive abelian group `G` continuously and injectively embedded via
`ι : G →+ K` into a Hausdorff topological abelian group `K`, such that `widehat{G}` is countable
and contains an element of order greater than `2`, there exist probability measures `μ` and `ν` on
`K` with nowhere-vanishing characteristic functions that are not translates of each other, yet
whose characteristic-function ratio `lcaCharFun ν χ / lcaCharFun μ χ` equals `1` when
`χ ∘ ι = 1` and `-1` otherwise. -/
theorem exists_compactSubgroup_signFlip_counterexample
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (ι : G →+ K) (hι_cont : Continuous ι) (hι_inj : Function.Injective ι)
    (hcount : Countable (PontryaginDual (Multiplicative G)))
    (hord : ∃ h₀ : PontryaginDual (Multiplicative G), h₀ ≠ 1 ∧ h₀ ^ 2 ≠ 1) :
    ∃ μ ν : Measure K, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ χ : PontryaginDual (Multiplicative K), lcaCharFun μ χ ≠ 0) ∧
      (∀ χ : PontryaginDual (Multiplicative K), lcaCharFun ν χ ≠ 0) ∧
      (¬ ∃ x₀ : K, ν = μ.map (· + x₀)) ∧
      ∀ χ : PontryaginDual (Multiplicative K),
        lcaCharFun ν χ / lcaCharFun μ χ =
          @ite ℂ (χ.toMonoidHom.comp ι.toMultiplicative = 1)
            (Classical.propDecidable _) 1 (-1) := by
  classical
  let _enc : Encodable (PontryaginDual (Multiplicative G)) := Encodable.ofCountable _
  let e₀ : PontryaginDual (Multiplicative G) ↪ ℕ := Encodable.encode' _
  let e : PontryaginDual (Multiplicative G) ↪ ℕ :=
    e₀.trans (Equiv.swap 0 (e₀ 1)).toEmbedding
  have he1 : e 1 = 0 := Equiv.swap_apply_right 0 (e₀ 1)
  let α : PontryaginDual (Multiplicative G) → ℝ := fun h ↦
    ((1 / 4 : ℝ) ^ (e h) + (1 / 4 : ℝ) ^ (e h⁻¹)) / 2
  let β : PontryaginDual (Multiplicative G) → ℝ := fun h ↦
    if h = 1 then 1 else -α h
  have hα_pos : ∀ h, 0 < α h := fun h ↦ by positivity
  have hα_ne : ∀ h, α h ≠ 0 := fun h ↦ (hα_pos h).ne'
  have hα1 : α 1 = 1 := by
    dsimp only [α]
    rw [inv_one, he1]
    norm_num
  have hαneg : ∀ h, α h⁻¹ = α h := fun h ↦ by
    dsimp only [α]
    rw [inv_inv, add_comm]
  have hsum_nat : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have htsum_nat : (∑' n : ℕ, (1 / 4 : ℝ) ^ n) = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  let f₁ : PontryaginDual (Multiplicative G) → ℝ := fun h ↦ (1 / 4 : ℝ) ^ (e h)
  let f₂ : PontryaginDual (Multiplicative G) → ℝ := fun h ↦ (1 / 4 : ℝ) ^ (e h⁻¹)
  have hf₁_sum : Summable f₁ := hsum_nat.comp_injective e.injective
  have hf₂_sum : Summable f₂ :=
    hsum_nat.comp_injective (e.injective.comp inv_injective)
  have hf₁_le : (∑' h, f₁ h) ≤ 4 / 3 := by
    rw [← htsum_nat]
    exact hf₁_sum.tsum_le_tsum_of_inj e e.injective
      (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum_nat
  have hf₂_le : (∑' h, f₂ h) ≤ 4 / 3 := by
    rw [← htsum_nat]
    exact hf₂_sum.tsum_le_tsum_of_inj (fun h ↦ e h⁻¹) (e.injective.comp inv_injective)
      (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum_nat
  have hα_eq : α = fun h ↦ (1 / 2 : ℝ) * f₁ h + (1 / 2 : ℝ) * f₂ h := by
    ext h
    dsimp only [α, f₁, f₂]
    ring
  have hα_abs : (fun h ↦ |α h|) = α := funext fun h ↦ abs_of_pos (hα_pos h)
  have hα_summable : Summable α := by
    rw [hα_eq]
    exact (hf₁_sum.mul_left _).add (hf₂_sum.mul_left _)
  have hαsum : Summable (fun h ↦ |α h|) ∧ (∑' h, |α h|) < 2 := by
    rw [hα_abs]
    refine ⟨hα_summable, ?_⟩
    have htsum_eq : (∑' h, α h) = (1 / 2 : ℝ) * (∑' h, f₁ h) + (1 / 2 : ℝ) * (∑' h, f₂ h) := by
      conv_lhs => rw [hα_eq]
      rw [(hf₁_sum.mul_left _).tsum_add (hf₂_sum.mul_left _), tsum_mul_left, tsum_mul_left]
    linarith
  have hβ1 : β 1 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hβflip : ∀ h, h ≠ 1 → β h = -α h := fun h hh ↦ ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hh
  have hβneg : ∀ h, β h⁻¹ = β h := fun h ↦ by
    by_cases hh : h = 1
    · subst hh
      rw [inv_one]
    · have hinv : h⁻¹ ≠ 1 := fun h1 ↦ hh (inv_eq_one.mp h1)
      rw [hβflip h⁻¹ hinv, hβflip h hh, hαneg h]
  have hβ_abs : (fun h ↦ |β h|) = fun h ↦ |α h| := by
    ext h
    by_cases hh : h = 1
    · subst hh
      rw [hβ1, hα1]
    · rw [hβflip h hh, abs_neg]
  have hβsum : Summable (fun h ↦ |β h|) ∧ (∑' h, |β h|) < 2 := by
    rw [hβ_abs]
    exact hαsum
  let μ_G := compactFourierProbMeasure α
  let ν_G := compactFourierProbMeasure β
  have : IsProbabilityMeasure μ_G :=
    isProbabilityMeasure_compactFourierProbMeasure α hα1 hαneg hαsum
  have : IsProbabilityMeasure ν_G :=
    isProbabilityMeasure_compactFourierProbMeasure β hβ1 hβneg hβsum
  let ιMul : Multiplicative G →ₜ* Multiplicative K :=
    ⟨ι.toMultiplicative, continuous_ofAdd.comp (hι_cont.comp continuous_toAdd)⟩
  refine ⟨μ_G.map ι, ν_G.map ι, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro χ
    rw [lcaCharFun_map_emb ι hι_cont α hα1 hαneg hαsum χ]
    exact Complex.ofReal_ne_zero.mpr (hα_ne (PontryaginDual.map ιMul χ))
  · intro χ
    rw [lcaCharFun_map_emb ι hι_cont β hβ1 hβneg hβsum χ]
    by_cases h1 : PontryaginDual.map ιMul χ = 1
    · rw [h1, hβ1, Complex.ofReal_one]
      exact one_ne_zero
    · rw [hβflip _ h1, Complex.ofReal_neg, neg_ne_zero]
      exact Complex.ofReal_ne_zero.mpr (hα_ne (PontryaginDual.map ιMul χ))
  · rintro ⟨x₀, hx₀⟩
    have hx₀_mem : x₀ ∈ Set.range ι := by
      by_contra hx₀_not
      let S : Set K := Set.range ι
      have hS_comp : IsCompact S := isCompact_range hι_cont
      have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
      have hμS : (μ_G.map ι) S = 1 := by
        rw [Measure.map_apply hι_cont.measurable hS_meas, Set.preimage_range, measure_univ]
      have hνS : (ν_G.map ι) S = 1 := by
        rw [Measure.map_apply hι_cont.measurable hS_meas, Set.preimage_range, measure_univ]
      have hadd_meas : Measurable (fun y : K ↦ y + x₀) :=
        (continuous_id.add continuous_const).measurable
      have hμ_shift : (μ_G.map ι) ((· + x₀) ⁻¹' S) = 1 := by
        rw [← Measure.map_apply hadd_meas hS_meas, ← hx₀]
        exact hνS
      have hdisj : Disjoint S ((· + x₀) ⁻¹' S) := by
        rw [Set.disjoint_left]
        rintro y ⟨g₁, rfl⟩ ⟨g₂, hg₂⟩
        apply hx₀_not
        refine ⟨g₂ - g₁, ?_⟩
        dsimp only at hg₂
        rw [map_sub, hg₂, add_sub_cancel_left]
      have hunion : (μ_G.map ι) (S ∪ (· + x₀) ⁻¹' S) = 2 := by
        rw [measure_union hdisj (hadd_meas hS_meas), hμS, hμ_shift]
        norm_num
      have hle : (μ_G.map ι) (S ∪ (· + x₀) ⁻¹' S) ≤ 1 :=
        (measure_mono (subset_univ _)).trans_eq measure_univ
      rw [hunion] at hle
      norm_num at hle
    obtain ⟨g₀, rfl⟩ := hx₀_mem
    have hadd_meas : Measurable (fun y : K ↦ y + ι g₀) :=
      (continuous_id.add continuous_const).measurable
    have hcomp_fun : (fun y : K ↦ y + ι g₀) ∘ ι = ι ∘ (fun g : G ↦ g + g₀) := by
      ext g
      simp [map_add]
    have hmap_eq : ν_G.map ι = (μ_G.map (· + g₀)).map ι := by
      rw [hx₀, Measure.map_map hadd_meas hι_cont.measurable, hcomp_fun]
      exact (Measure.map_map hι_cont.measurable
        (continuous_id.add continuous_const).measurable).symm
    have hemb : MeasurableEmbedding ι := (hι_cont.isClosedEmbedding hι_inj).measurableEmbedding
    exact not_exists_map_add_eq_of_sign_flip α β hα_ne hα1 hαneg hαsum hβ1 hβflip
      hord ⟨g₀, hemb.map_injective hmap_eq⟩
  · intro χ
    rw [lcaCharFun_map_emb ι hι_cont α hα1 hαneg hαsum χ,
      lcaCharFun_map_emb ι hι_cont β hβ1 hβneg hβsum χ]
    set χ_G := PontryaginDual.map ιMul χ
    have hiff : χ.toMonoidHom.comp ι.toMultiplicative = 1 ↔ χ_G = 1 := by
      simp only [DFunLike.ext_iff, MonoidHom.comp_apply, MonoidHom.one_apply,
        PontryaginDual.one_apply]
      rfl
    by_cases h1 : χ_G = 1
    · have h1' : χ.toMonoidHom.comp ι.toMultiplicative = 1 := hiff.mpr h1
      rw [ite_eq_left h1', h1, hβ1, hα1, Complex.ofReal_one, div_one]
    · have h1' : χ.toMonoidHom.comp ι.toMultiplicative ≠ 1 := fun h ↦ h1 (hiff.mp h)
      have hαc : (α χ_G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα_ne χ_G)
      rw [ite_eq_right h1', hβflip χ_G h1, Complex.ofReal_neg, neg_div, div_self hαc]

end Counterexample

end Papers.arxiv_2404_10916

end
