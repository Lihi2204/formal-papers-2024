module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14090.CompactPerturbation
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.Normed.BanachLattice.Duality
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import TauCeti.Analysis.Semigroups.Defs
public import TauCeti.Analysis.Semigroups.Identity

import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Contraction
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Positive, Dispersive, and Stochastic Compact Perturbations

This module develops the ordered-Banach-space half of the relatively compact perturbation theory
for one-parameter semigroups under standard Lean axioms:

1. **Positive and stochastic operators and semigroups**: `IsPositiveOperator`,
   `IsPositiveSemigroup`, `IsStochasticOperator`, `IsStochasticSemigroup`, and the `AL`-space
   characterization via `NormedSpace.alNormFunctional`.
2. **Positive duality set, dispersivity, Phillips' theorem, and compact dispersive perturbations**:
   `posDualitySet`, `posDualitySet_nonempty`, `IsDispersive`, Phillips' generation theorem
   (`exists_positive_contractionSemigroup_generator_eq_iff`), and
   `exists_positive_contractionSemigroup_perturbByGraphCLM`.
3. **Stochastic compact perturbation corollaries and counterexample**: both sharp valid versions
   (`exists_stochastic_contractionSemigroup_perturbByGraphCLM_of_positive` and
   `exists_stochastic_semigroup_perturbByGraphCLM_of_dispersive`) together with the
   two-dimensional `ℓ¹` counterexample
   (`counterexample_compact_perturbation_stochastic_without_positivity`) showing that without
   positivity or dispersivity the conclusion fails.
4. **Resolvent-positive operators on `C(K, ℝ)`**: `IsResolventPositive`, Nagel's generation
   theorem (`exists_positive_semigroup_continuousMap_generator_eq_iff`), and the compact positive
   perturbation theorem (`exists_positive_semigroup_perturbByGraphCLM_continuousMap`).

## Main declarations

* `Papers.«arxiv-2404.14090».IsPositiveOperator`, `Papers.«arxiv-2404.14090».IsPositiveSemigroup`,
  `Papers.«arxiv-2404.14090».IsStochasticOperator`,
  `Papers.«arxiv-2404.14090».IsStochasticSemigroup`
* `Papers.«arxiv-2404.14090».posDualitySet`, `Papers.«arxiv-2404.14090».posDualitySet_nonempty`,
  `Papers.«arxiv-2404.14090».alNormFunctional_mem_posDualitySet_iff`,
  `Papers.«arxiv-2404.14090».IsDispersive`,
  `Papers.«arxiv-2404.14090».exists_positive_contractionSemigroup_generator_eq_iff`,
  `Papers.«arxiv-2404.14090».exists_positive_contractionSemigroup_perturbByGraphCLM`
* `Papers.«arxiv-2404.14090».exists_stochastic_contractionSemigroup_perturbByGraphCLM_of_positive`,
  `Papers.«arxiv-2404.14090».exists_stochastic_semigroup_perturbByGraphCLM_of_dispersive`,
  `Papers.«arxiv-2404.14090».erratumBoundedOpFinTwo`,
  `Papers.«arxiv-2404.14090».erratumPerturbationFinTwo`,
  `Papers.«arxiv-2404.14090».counterexample_compact_perturbation_stochastic_without_positivity`
* `Papers.«arxiv-2404.14090».IsResolventPositive`,
  `Papers.«arxiv-2404.14090».exists_positive_semigroup_continuousMap_generator_eq_iff`,
  `Papers.«arxiv-2404.14090».exists_positive_semigroup_perturbByGraphCLM_continuousMap`

## Source correspondence

* Section 3 (`\label{section:relatively-compact-perturbations-of-semigroup-generators}`):
  - Phillips' theorem and Theorem 3.4 (`\label{theorem:compact-perturbation-dispersive}`):
    `posDualitySet_nonempty`, `exists_positive_contractionSemigroup_generator_eq_iff`,
    `exists_positive_contractionSemigroup_perturbByGraphCLM`.
  - Corollary 3.5 (`\label{corollary:compact-perturbation-stochastic}`):
    `isStochasticOperator_iff_alNormFunctional`,
    `exists_stochastic_contractionSemigroup_perturbByGraphCLM_of_positive`,
    `exists_stochastic_semigroup_perturbByGraphCLM_of_dispersive`,
    `counterexample_compact_perturbation_stochastic_without_positivity`.
  - Nagel's theorem B-II-1.8 and Theorem 3.6 (`\label{theorem:generator-theorem-ck}`):
    `exists_positive_semigroup_continuousMap_generator_eq_iff`,
    `exists_positive_semigroup_perturbByGraphCLM_continuousMap`.

## Formalization notes

* In the proof of Corollary 3.5 (`arXiv:2404.14090`, Section 3, line 440), the argument asserts
  that for an arbitrary `f ∈ D(A)` on an `AL`-space `X`, the order unit `𝟏 ∈ X'`
  (`alNormFunctional`) lies in `J^+(f)`. Because `⟨f, 𝟏⟩ = ‖f^+‖ - ‖f^-‖`, equality
  `⟨f, 𝟏⟩ = ‖f^+‖` holds iff `f ≥ 0` (`alNormFunctional_mem_posDualitySet_iff`). Without an
  additional positivity or dispersivity hypothesis, `A + B` need not generate a positive or
  stochastic semigroup even when `S` is stochastic, `B` is compact, and `𝟏 ∈ ker(A + B)'`, as
  witnessed on `ℓ¹({0, 1})` by `counterexample_compact_perturbation_stochastic_without_positivity`
  (`A = 0`, `B(x₀, x₁) = (x₀, -x₀)`). Both sharp valid versions are proved in
  `exists_stochastic_contractionSemigroup_perturbByGraphCLM_of_positive` and
  `exists_stochastic_semigroup_perturbByGraphCLM_of_dispersive`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2404_14090

open TauCeti.Semigroups

/-! ### Section 1: Positive and stochastic operators and semigroups -/

section PositiveAndStochastic

/-- A continuous linear operator `T : X →L[ℝ] Y` between preordered normed spaces is *positive* if
it preserves the nonnegative cone (`0 ≤ x → 0 ≤ T x`). -/
def IsPositiveOperator {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Preorder Y] (T : X →L[ℝ] Y) : Prop :=
  ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x

theorem isPositiveOperator_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Preorder Y] (T : X →L[ℝ] Y) :
    IsPositiveOperator T = (∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x) := rfl

@[simp, grind =]
theorem isPositiveOperator_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Preorder Y] {T : X →L[ℝ] Y} :
    IsPositiveOperator T ↔ ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x := Iff.rfl

theorem IsPositiveOperator.monotone {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Preorder X] [IsOrderedAddMonoid X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Preorder Y]
    [IsOrderedAddMonoid Y] {T : X →L[ℝ] Y} (hT : IsPositiveOperator T) : Monotone T :=
  fun _ _ hab ↦ by rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hT hab

theorem IsPositiveOperator.comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Preorder X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Preorder Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Preorder Z]
    {S : Y →L[ℝ] Z} {T : X →L[ℝ] Y} (hS : IsPositiveOperator S) (hT : IsPositiveOperator T) :
    IsPositiveOperator (S ∘L T) := fun _ hx ↦ hS (hT hx)

theorem IsPositiveOperator.pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    {T : X →L[ℝ] X} (hT : IsPositiveOperator T) : ∀ n : ℕ, IsPositiveOperator (T ^ n)
  | 0 => fun _ hx ↦ hx
  | n + 1 => fun _ hx ↦ by rw [pow_succ', mul_apply_eq_comp]; exact hT (hT.pow n hx)

/-- A strongly continuous semigroup `S` is *positive* if `S t` is positive for every `t ≥ 0`. -/
def IsPositiveSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (S : StronglyContinuousSemigroup X) : Prop :=
  ∀ t : ℝ≥0, IsPositiveOperator (S t)

theorem isPositiveSemigroup_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (S : StronglyContinuousSemigroup X) :
    IsPositiveSemigroup S = (∀ t : ℝ≥0, IsPositiveOperator (S t)) := rfl

@[simp, grind =]
theorem isPositiveSemigroup_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    {S : StronglyContinuousSemigroup X} :
    IsPositiveSemigroup S ↔ ∀ t : ℝ≥0, IsPositiveOperator (S t) := Iff.rfl

theorem IsPositiveSemigroup.realOperator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Preorder X] {S : StronglyContinuousSemigroup X} (hS : IsPositiveSemigroup S) (t : ℝ) :
    IsPositiveOperator (S.realOperator t) := by rw [S.realOperator_def]; exact hS t.toNNReal

/-- A continuous linear operator `T` on an ordered normed space is *stochastic* if it is positive
and preserves the norm of every nonnegative vector. -/
def IsStochasticOperator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (T : X →L[ℝ] X) : Prop :=
  IsPositiveOperator T ∧ ∀ ⦃x : X⦄, 0 ≤ x → ‖T x‖ = ‖x‖

theorem isStochasticOperator_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (T : X →L[ℝ] X) :
    IsStochasticOperator T = (IsPositiveOperator T ∧ ∀ ⦃x : X⦄, 0 ≤ x → ‖T x‖ = ‖x‖) := rfl

@[simp, grind =]
theorem isStochasticOperator_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    {T : X →L[ℝ] X} :
    IsStochasticOperator T ↔ IsPositiveOperator T ∧ ∀ ⦃x : X⦄, 0 ≤ x → ‖T x‖ = ‖x‖ := Iff.rfl

/-- On an `AL`-space, `T` is stochastic iff `T` is positive and fixes `alNormFunctional`. -/
theorem isStochasticOperator_iff_alNormFunctional {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasALNorm X] [NormedSpace ℝ X] [PosSMulMono ℝ X] (T : X →L[ℝ] X) :
    IsStochasticOperator T ↔
      IsPositiveOperator T ∧
        NormedSpace.alNormFunctional.comp T = NormedSpace.alNormFunctional := by
  refine ⟨fun ⟨hpos, hnorm⟩ ↦ ⟨hpos, ?_⟩, fun ⟨hpos, hcomp⟩ ↦ ⟨hpos, fun x hx ↦ ?_⟩⟩
  · ext x
    have hcone : ∀ u : X, 0 ≤ u →
        NormedSpace.alNormFunctional (T u) = NormedSpace.alNormFunctional u := fun u hu ↦ by
      rw [NormedSpace.alNormFunctional_apply_of_nonneg (hpos hu),
        NormedSpace.alNormFunctional_apply_of_nonneg hu, hnorm hu]
    calc (NormedSpace.alNormFunctional.comp T) x
        = NormedSpace.alNormFunctional (T (x⁺ - x⁻)) := by
          rw [ContinuousLinearMap.comp_apply, posPart_sub_negPart]
      _ = NormedSpace.alNormFunctional (T x⁺) - NormedSpace.alNormFunctional (T x⁻) := by
          rw [map_sub, map_sub]
      _ = NormedSpace.alNormFunctional x := by
          rw [hcone x⁺ (posPart_nonneg x), hcone x⁻ (negPart_nonneg x), ← map_sub,
            posPart_sub_negPart]
  · rw [← NormedSpace.alNormFunctional_apply_of_nonneg (hpos hx),
      ← NormedSpace.alNormFunctional_apply_of_nonneg hx]
    exact DFunLike.congr_fun hcomp x

/-- Every stochastic operator on a normed Riesz space is a contraction (`‖T‖ ≤ 1`). -/
theorem IsStochasticOperator.norm_le_one {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] [NormedSpace ℝ X] {T : X →L[ℝ] X}
    (hT : IsStochasticOperator T) : ‖T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have habs : |T x| ≤ T |x| :=
    sup_le (hT.1.monotone (le_abs_self x)) (map_neg T x ▸ hT.1.monotone (neg_le_abs x))
  exact (HasSolidNorm.solid (habs.trans_eq (abs_of_nonneg (hT.1 (abs_nonneg x))).symm)).trans_eq
    ((hT.2 (abs_nonneg x)).trans (norm_abs_eq_norm x))

/-- A strongly continuous semigroup `S` is *stochastic* if `S t` is stochastic for every `t ≥ 0`. -/
def IsStochasticSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (S : StronglyContinuousSemigroup X) : Prop :=
  ∀ t : ℝ≥0, IsStochasticOperator (S t)

theorem isStochasticSemigroup_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (S : StronglyContinuousSemigroup X) :
    IsStochasticSemigroup S = (∀ t : ℝ≥0, IsPositiveOperator (S t) ∧
      ∀ ⦃x : X⦄, 0 ≤ x → ‖S t x‖ = ‖x‖) := rfl

@[simp, grind =]
theorem isStochasticSemigroup_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    {S : StronglyContinuousSemigroup X} :
    IsStochasticSemigroup S ↔ ∀ t : ℝ≥0, IsStochasticOperator (S t) := Iff.rfl

theorem IsStochasticSemigroup.isPositiveSemigroup {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Preorder X] {S : StronglyContinuousSemigroup X}
    (hS : IsStochasticSemigroup S) : IsPositiveSemigroup S := fun t ↦ (hS t).1

/-- Every stochastic semigroup on a normed Riesz space bundles into a `ContractionSemigroup`. -/
def IsStochasticSemigroup.toContractionSemigroup {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] [NormedSpace ℝ X]
    {S : StronglyContinuousSemigroup X} (hS : IsStochasticSemigroup S) :
    ContractionSemigroup X where
  toStronglyContinuousSemigroup := S
  contracting t := (hS t).norm_le_one

@[simp]
theorem IsStochasticSemigroup.toContractionSemigroup_toStronglyContinuousSemigroup {X : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [NormedSpace ℝ X]
    {S : StronglyContinuousSemigroup X} (hS : IsStochasticSemigroup S) :
    hS.toContractionSemigroup.toStronglyContinuousSemigroup = S := rfl

end PositiveAndStochastic

/-! ### Section 2: Positive duality set, dispersivity, and Phillips' theorem -/

section Dispersive

/-- The *positive duality set* `J^+(f) = {ψ ∈ X'_+ : ‖ψ‖ ≤ 1, ψ f = ‖f⁺‖}` of `f : X`. -/
def posDualitySet {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X] (f : X) :
    Set (StrongDual ℝ X) :=
  {ψ | (∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ ψ x) ∧ ‖ψ‖ ≤ 1 ∧ ψ f = ‖f⁺‖}

theorem posDualitySet_def {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    (f : X) :
    posDualitySet f = {ψ | (∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ ψ x) ∧ ‖ψ‖ ≤ 1 ∧ ψ f = ‖f⁺‖} := rfl

@[simp, grind =]
theorem mem_posDualitySet_iff {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    {f : X} {ψ : StrongDual ℝ X} :
    ψ ∈ posDualitySet f ↔ (∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ ψ x) ∧ ‖ψ‖ ≤ 1 ∧ ψ f = ‖f⁺‖ := Iff.rfl

private lemma posPart_smul_of_nonneg {X : Type*} [AddCommGroup X] [Lattice X]
    [Module ℝ X] [PosSMulMono ℝ X] {c : ℝ} (hc : 0 ≤ c) (x : X) :
    (c • x)⁺ = c • x⁺ := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
      ((OrderIso.smulRight (β := X) hcpos).map_sup x 0).symm

/-- On any normed Riesz space, `posDualitySet f` is nonempty for every `f : X`. -/
theorem posDualitySet_nonempty {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedSpace ℝ X] [PosSMulMono ℝ X] [HasSolidNorm X] (f : X) :
    (posDualitySet f).Nonempty := by
  by_cases hf : f = 0
  · subst hf; exact ⟨0, fun _ _ ↦ le_rfl, by simp, by simp⟩
  · obtain ⟨g, _, hgf⟩ := exists_dual_vector ℝ f (norm_ne_zero_iff.mpr hf)
    let Y : Submodule ℝ X := ℝ ∙ f
    let φ : Y →ₗ[ℝ] ℝ := ((‖f‖⁻¹ * ‖f⁺‖) • g.toLinearMap).domRestrict Y
    have hφf : φ ⟨f, Submodule.mem_span_singleton_self f⟩ = ‖f⁺‖ := by
      change (‖f‖⁻¹ * ‖f⁺‖) * g f = ‖f⁺‖
      rw [RCLike.ofReal_real_eq_id, id_eq] at hgf
      rw [hgf]; have hfnz : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf; field_simp
    let p : X → ℝ := fun x ↦ ‖x⁺‖
    have hp_hom : ∀ c : ℝ, 0 < c → ∀ x : X, p (c • x) = c * p x := fun c hc x ↦ by
      dsimp [p]; rw [posPart_smul_of_nonneg hc.le, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hp_add : ∀ x y : X, p (x + y) ≤ p x + p y := fun x y ↦
      (norm_le_norm_of_nonneg_of_le (posPart_nonneg _)
        (sup_le (add_le_add (le_posPart x) (le_posPart y))
          (add_nonneg (posPart_nonneg x) (posPart_nonneg y)))).trans (norm_add_le x⁺ y⁺)
    have hp_bdd : ∀ x : X, p x ≤ 1 * ‖x‖ := fun x ↦ by
      rw [one_mul]
      exact (norm_le_norm_of_nonneg_of_le (posPart_nonneg x)
        (sup_le (le_abs_self x) (abs_nonneg x))).trans_eq (norm_abs_eq_norm x)
    have hp_neg : ∀ x : X, 0 ≤ x → p (-x) ≤ 0 := fun x hx ↦ by
      have hneg : (-x)⁺ = 0 := posPart_eq_zero.mpr (neg_nonpos.mpr hx)
      change ‖(-x)⁺‖ ≤ 0; rw [hneg, norm_zero]
    have hφ_le : ∀ y : Y, φ y ≤ p y := fun y ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.2
      rw [show y = c • ⟨f, Submodule.mem_span_singleton_self f⟩ from Subtype.ext hc.symm,
        map_smul, smul_eq_mul, hφf]
      change c * ‖f⁺‖ ≤ ‖((c • ⟨f, Submodule.mem_span_singleton_self f⟩ : Y) : X)⁺‖
      have hyc : ((c • ⟨f, Submodule.mem_span_singleton_self f⟩ : Y) : X) = c • f := rfl
      rw [hyc]
      rcases le_or_gt 0 c with hc0 | hc0
      · rw [posPart_smul_of_nonneg hc0, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      · exact (mul_nonpos_of_nonpos_of_nonneg hc0.le (norm_nonneg f⁺)).trans (norm_nonneg _)
    obtain ⟨Φ, hΦ_ext, hΦ_pos, _, hΦ_norm⟩ :=
      exists_positive_dual_extension_of_le_sublinear Y φ p zero_le_one hp_hom hp_add hp_bdd
        hp_neg hφ_le
    exact ⟨OrderedDual.ofOrderedDual Φ, fun x hx ↦ OrderedDual.nonneg_iff.mp hΦ_pos x hx,
      (OrderedDual.ofOrderedDual.norm_map Φ).trans_le hΦ_norm,
      (hΦ_ext ⟨f, Submodule.mem_span_singleton_self f⟩).trans hφf⟩

/-- On an `AL`-space, `alNormFunctional ∈ posDualitySet f` if and only if `0 ≤ f`. -/
theorem alNormFunctional_mem_posDualitySet_iff {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasALNorm X] [NormedSpace ℝ X] [PosSMulMono ℝ X] {f : X} :
    NormedSpace.alNormFunctional ∈ posDualitySet f ↔ 0 ≤ f := by
  rw [mem_posDualitySet_iff]
  refine ⟨fun ⟨_, _, heq⟩ ↦ ?_, fun hf ↦
    ⟨fun _ hx ↦ NormedSpace.alNormFunctional_nonneg_of_nonneg hx,
      NormedSpace.norm_alNormFunctional_le_one, ?_⟩⟩
  · rw [NormedSpace.alNormFunctional_apply] at heq
    exact negPart_eq_zero.mp (norm_eq_zero.mp (by linarith : ‖f⁻‖ = 0))
  · rw [NormedSpace.alNormFunctional_apply_of_nonneg hf, posPart_eq_self.mpr hf]

/-- A partial linear operator `A` on a normed lattice `X` is *dispersive* if every `f ∈ A.domain`
admits `ψ ∈ posDualitySet (f : X)` with `ψ (A f) ≤ 0`. -/
def IsDispersive {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    (A : X →ₗ.[ℝ] X) : Prop :=
  ∀ f : A.domain, ∃ ψ ∈ posDualitySet (f : X), ψ (A f) ≤ 0

theorem isDispersive_def {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    (A : X →ₗ.[ℝ] X) :
    IsDispersive A = (∀ f : A.domain, ∃ ψ ∈ posDualitySet (f : X), ψ (A f) ≤ 0) := rfl

@[simp, grind =]
theorem isDispersive_iff {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    {A : X →ₗ.[ℝ] X} :
    IsDispersive A ↔ ∀ f : A.domain, ∃ ψ ∈ posDualitySet (f : X), ψ (A f) ≤ 0 := Iff.rfl

private lemma IsDispersive.mul_norm_posPart_le {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedSpace ℝ X] {A : X →ₗ.[ℝ] X} (hA : IsDispersive A)
    {μ : ℝ} (_hμ : 0 < μ) (f : A.domain) :
    μ * ‖(f : X)⁺‖ ≤ ‖(μ • (f : X) - A f)⁺‖ := by
  obtain ⟨ψ, ⟨hψ_pos, hψ_norm, hψ_f⟩, hψ_Af⟩ := hA f
  let g : X := μ • (f : X) - A f
  have hmono : Monotone ψ := fun _ _ hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hψ_pos hab
  have h2 : ψ g⁺ ≤ ‖g⁺‖ := (Real.le_norm_self (ψ g⁺)).trans
    ((ψ.le_opNorm g⁺).trans (mul_le_of_le_one_left (norm_nonneg g⁺) hψ_norm))
  have h3 : μ * ‖(f : X)⁺‖ ≤ ψ g := by
    dsimp [g]; rw [map_sub, map_smul, smul_eq_mul, hψ_f]; linarith
  exact h3.trans ((hmono (le_posPart g)).trans h2)

private lemma IsDispersive.mul_norm_negPart_le {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedSpace ℝ X] {A : X →ₗ.[ℝ] X} (hA : IsDispersive A)
    {μ : ℝ} (hμ : 0 < μ) (f : A.domain) :
    μ * ‖(f : X)⁻‖ ≤ ‖(μ • (f : X) - A f)⁻‖ := by
  have h := hA.mul_norm_posPart_le hμ (-f)
  have heq : μ • ((-f : A.domain) : X) - A (-f) = -(μ • (f : X) - A f) := by
    rw [Submodule.coe_neg, A.map_neg]; module
  rwa [show ((-f : A.domain) : X)⁺ = (f : X)⁻ from posPart_neg (f : X), heq, posPart_neg] at h

private lemma IsDispersive.exists_isResolventAt_pos_and_norm_le {X : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [NormedSpace ℝ X] [HasSolidNorm X]
    {A : X →ₗ.[ℝ] X} (hA : IsDispersive A) {μ : ℝ} (hμ : 0 < μ)
    (hsurj : Function.Surjective (fun x : A.domain ↦ μ • (x : X) - A x)) :
    ∃ R : X →L[ℝ] X, LinearPMap.IsResolventAt A μ R ∧ IsPositiveOperator R ∧ ‖R‖ ≤ μ⁻¹ := by
  let L : A.domain →ₗ[ℝ] X :=
    { toFun := fun x ↦ μ • (x : X) - A x
      map_add' := fun x y ↦ by rw [Submodule.coe_add, A.map_add]; module
      map_smul' := fun c x ↦ by
        rw [Submodule.coe_smul, LinearPMap.map_smul, RingHom.id_apply]; module }
  have hinj : Function.Injective L := fun x y hxy ↦ by
    have hd : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hp := hA.mul_norm_posPart_le hμ (x - y)
    have hn := hA.mul_norm_negPart_le hμ (x - y)
    change μ * ‖((x - y : A.domain) : X)⁺‖ ≤ ‖(L (x - y))⁺‖ at hp
    change μ * ‖((x - y : A.domain) : X)⁻‖ ≤ ‖(L (x - y))⁻‖ at hn
    rw [hd, posPart_zero, norm_zero] at hp
    rw [hd, negPart_zero, norm_zero] at hn
    have hp0 := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hp hμ) (norm_nonneg _))
    have hn0 := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hn hμ) (norm_nonneg _))
    have hdiff : ((x - y : A.domain) : X) = 0 := by
      rw [← posPart_sub_negPart ((x - y : A.domain) : X), hp0, hn0, sub_zero]
    exact sub_eq_zero.mp (Subtype.ext hdiff)
  let e : A.domain ≃ₗ[ℝ] X := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  let J : X →ₗ[ℝ] X := A.domain.subtype.comp e.symm.toLinearMap
  have hJ_pos : ∀ y : X, 0 ≤ y → 0 ≤ J y := fun y hy ↦ by
    have hn := hA.mul_norm_negPart_le hμ (e.symm y)
    rw [show μ • ((e.symm y : A.domain) : X) - A (e.symm y) = y from e.apply_symm_apply y,
      negPart_eq_zero.mpr hy, norm_zero] at hn
    exact negPart_eq_zero.mp <| norm_eq_zero.mp <|
      le_antisymm (nonpos_of_mul_nonpos_right hn hμ) (norm_nonneg _)
  have hJ_mono : Monotone J := fun _ _ hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hJ_pos _ hab
  have hJ_nonneg_norm : ∀ z : X, 0 ≤ z → ‖J z‖ ≤ μ⁻¹ * ‖z‖ := fun z hz ↦ by
    have hp := hA.mul_norm_posPart_le hμ (e.symm z)
    have hJz_nn : 0 ≤ ((e.symm z : A.domain) : X) := hJ_pos z hz
    rw [show μ • ((e.symm z : A.domain) : X) - A (e.symm z) = z from e.apply_symm_apply z,
      posPart_eq_self.mpr hJz_nn, posPart_eq_self.mpr hz] at hp
    calc ‖J z‖ = μ⁻¹ * (μ * ‖((e.symm z : A.domain) : X)‖) := by
          change ‖((e.symm z : A.domain) : X)‖ = _; rw [inv_mul_cancel_left₀ hμ.ne']
      _ ≤ μ⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hμ.le)
  have hJ_bound : ∀ y : X, ‖J y‖ ≤ μ⁻¹ * ‖y‖ := fun y ↦ by
    have habs : |J y| ≤ J |y| :=
      sup_le (hJ_mono (le_abs_self y)) (map_neg J y ▸ hJ_mono (neg_le_abs y))
    have hsol := HasSolidNorm.solid (habs.trans_eq (abs_of_nonneg (hJ_pos |y| (abs_nonneg y))).symm)
    exact hsol.trans ((hJ_nonneg_norm |y| (abs_nonneg y)).trans_eq (by rw [norm_abs_eq_norm]))
  let R : X →L[ℝ] X := J.mkContinuous μ⁻¹ hJ_bound
  refine ⟨R, ⟨fun y ↦ (e.symm y).2, fun y ↦ e.apply_symm_apply y, fun x ↦ ?_⟩,
    fun y hy ↦ hJ_pos y hy, LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hμ.le) hJ_bound⟩
  exact congrArg Subtype.val (e.symm_apply_apply x)

private lemma isPositiveOperator_exp_of_isPositiveOperator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) {B : X →L[ℝ] X} (hB : IsPositiveOperator B) :
    IsPositiveOperator (NormedSpace.exp B) := fun x hx ↦ by
  have hhas : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (B ^ n)) x) (NormedSpace.exp B x) := by
    simpa only [ContinuousLinearMap.apply_apply] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL (ContinuousLinearMap.apply ℝ X x)
  exact hclosed.mem_of_tendsto hhas.tendsto_sum_nat <|
    Filter.Eventually.of_forall fun s ↦ Finset.sum_nonneg fun n _ ↦ by
      rw [smul_apply]
      exact smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hB.pow n hx)

private lemma isPositiveOperator_exp_yosidaApproximation {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) {A : X →ₗ.[ℝ] X} {μ t : ℝ} (ht : 0 ≤ t)
    (hR : IsPositiveOperator (A.resolvent μ)) :
    IsPositiveOperator (NormedSpace.exp (t • LinearPMap.yosidaApproximation A μ)) := fun x hx ↦ by
  have hexp_scalar : NormedSpace.exp ((-(t * μ)) • (1 : X →L[ℝ] X)) =
      Real.exp (-(t * μ)) • (1 : X →L[ℝ] X) := by
    ext z
    have h1 := ContinuousLinearMap.exp_apply_of_apply_eq_smul ((-(t * μ)) • (1 : X →L[ℝ] X))
      (x := z) (μ := -(t * μ)) (by rw [smul_apply, one_apply_eq_self])
    rw [h1, Real.exp_eq_exp_ℝ]; rfl
  rw [TauCeti.Semigroups.exp_yosidaApproximation, mul_apply_eq_comp, hexp_scalar, smul_apply,
    one_apply_eq_self]
  refine smul_nonneg (Real.exp_pos _).le <|
    isPositiveOperator_exp_of_isPositiveOperator hclosed (fun z hz ↦ ?_) hx
  rw [smul_apply]; exact smul_nonneg (by positivity) (hR hz)

private lemma smul_sub_surjective_of_lt_two_mul_of_isResolventAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {A : X →ₗ.[ℝ] X} {μ ν : ℝ} (hμ : 0 < μ)
    {R : X →L[ℝ] X} (hR : LinearPMap.IsResolventAt A μ R) (hRnorm : ‖R‖ ≤ μ⁻¹)
    (_hν : 0 < ν) (hν2 : ν < 2 * μ) :
    Function.Surjective (fun x : A.domain ↦ ν • (x : X) - A x) := by
  let T : X →L[ℝ] X := (μ - ν) • R
  have hlt_abs : |μ - ν| < μ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hTnorm : ‖T‖ < 1 := by
    calc ‖T‖ ≤ |μ - ν| * μ⁻¹ := by
          rw [show ‖T‖ = |μ - ν| * ‖R‖ by simp [T, norm_smul, Real.norm_eq_abs]]
          exact mul_le_mul_of_nonneg_left hRnorm (abs_nonneg _)
      _ < μ * μ⁻¹ := mul_lt_mul_of_pos_right hlt_abs (inv_pos.mpr hμ)
      _ = 1 := mul_inv_cancel₀ hμ.ne'
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hTnorm
  intro z
  let y : X := (↑u⁻¹ : X →L[ℝ] X) z
  have hyz : y - T y = z := by
    have h1 : ((u : X →L[ℝ] X) * (↑u⁻¹ : X →L[ℝ] X)) z = z := by rw [u.mul_inv]; rfl
    rw [hu] at h1; simpa using h1
  refine ⟨⟨R y, hR.mem_domain y⟩, ?_⟩
  change ν • R y - A ⟨R y, hR.mem_domain y⟩ = z
  rw [show ν • R y - A ⟨R y, hR.mem_domain y⟩ =
      (μ • R y - A ⟨R y, hR.mem_domain y⟩) - (μ - ν) • R y by module, hR.smul_sub_apply y]
  exact hyz

/-- **Phillips' generation theorem**: an unbounded operator `A` on a real Banach lattice `X`
generates a positive contraction semigroup if and only if `A` has dense domain, `A` is dispersive,
and `μ • I - A` is surjective for some `μ > 0`. -/
theorem exists_positive_contractionSemigroup_generator_eq_iff {X : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [NormedSpace ℝ X]
    [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X] (A : X →ₗ.[ℝ] X) :
    (∃ S : ContractionSemigroup X,
      IsPositiveSemigroup S.toStronglyContinuousSemigroup ∧
        S.toStronglyContinuousSemigroup.generator = A) ↔
      Dense (A.domain : Set X) ∧ IsDispersive A ∧
        ∃ μ : ℝ, 0 < μ ∧ Function.Surjective (fun x : A.domain ↦ μ • (x : X) - A x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hpos, rfl⟩
    refine ⟨S.toStronglyContinuousSemigroup.generator_domain ▸
        S.toStronglyContinuousSemigroup.dense_domain,
      fun f ↦ ?_, S.isMDissipative_generator.exists_smul_sub_surjective⟩
    obtain ⟨ψ, hψ⟩ := posDualitySet_nonempty (f : X)
    refine ⟨ψ, hψ, ?_⟩
    obtain ⟨hψ_pos, hψ_norm, hψ_f⟩ := hψ
    have hψ_mono : Monotone ψ := fun _ _ hab ↦ by
      rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hψ_pos hab
    have hf_dom : (f : X) ∈ S.toStronglyContinuousSemigroup.domain :=
      S.toStronglyContinuousSemigroup.generator_domain ▸ f.2
    refine le_of_tendsto ((ψ.continuous.tendsto _).comp
      (S.toStronglyContinuousSemigroup.generator_tendsto ⟨(f : X), hf_dom⟩)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hψ_St : ψ (S.realOperator t (f : X)) ≤ ‖(f : X)⁺‖ := by
      calc ψ (S.realOperator t (f : X))
          ≤ ψ (S.realOperator t (f : X)⁺) :=
            hψ_mono ((hpos.realOperator t).monotone (le_posPart (f : X)))
        _ ≤ ‖S.realOperator t (f : X)⁺‖ := (Real.le_norm_self _).trans
            ((ψ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hψ_norm))
        _ ≤ ‖(f : X)⁺‖ := ((S.realOperator t).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real t))
    simp only [Function.comp_apply, map_smul, map_sub, smul_eq_mul, hψ_f]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  · rintro ⟨hdense, hdisp, μ₀, hμ₀, hsurj₀⟩
    have hgeom_surj : ∀ n : ℕ,
        Function.Surjective (fun x : A.domain ↦ ((3 / 2 : ℝ) ^ n * μ₀) • (x : X) - A x) := by
      intro n; induction n with
      | zero => simpa using hsurj₀
      | succ n ih =>
          have hpos_n : 0 < (3 / 2 : ℝ) ^ n * μ₀ := by positivity
          obtain ⟨R, hR, -, hRnorm⟩ := hdisp.exists_isResolventAt_pos_and_norm_le hpos_n ih
          refine smul_sub_surjective_of_lt_two_mul_of_isResolventAt hpos_n hR hRnorm
            (by positivity) (by rw [pow_succ]; nlinarith)
    have hall : ∀ μ : ℝ, 0 < μ →
        μ ∈ A.resolventSet ∧ IsPositiveOperator (A.resolvent μ) ∧ ‖A.resolvent μ‖ ≤ μ⁻¹ := by
      intro μ hμ
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (μ / (2 * μ₀)) (by norm_num : (1 : ℝ) < 3 / 2)
      rw [div_lt_iff₀ (by positivity)] at hn
      have hpos_n : 0 < (3 / 2 : ℝ) ^ n * μ₀ := by positivity
      obtain ⟨R_n, hR_n, -, hRnorm_n⟩ :=
        hdisp.exists_isResolventAt_pos_and_norm_le hpos_n (hgeom_surj n)
      obtain ⟨R, hR, hRpos, hRnorm⟩ := hdisp.exists_isResolventAt_pos_and_norm_le hμ
        (smul_sub_surjective_of_lt_two_mul_of_isResolventAt hpos_n hR_n hRnorm_n hμ (by linarith))
      rw [← LinearPMap.resolvent_eq_of_isResolventAt hR] at hRpos hRnorm
      exact ⟨hR.mem_resolventSet, hRpos, hRnorm⟩
    have hMD : IsMDissipative A := isMDissipative_of_forall_norm_resolvent_le
      (fun μ hμ ↦ (hall μ hμ).1) (fun μ hμ ↦ (hall μ hμ).2.2)
    refine ⟨hMD.yosidaLimitSemigroup hdense, fun t x hx ↦ ?_,
      hMD.yosidaLimitSemigroup_generator hdense⟩
    refine isClosed_Ici.mem_of_tendsto (hMD.tendsto_yosidaLimitSemigroup hdense t x) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
    exact isPositiveOperator_exp_yosidaApproximation isClosed_Ici t.coe_nonneg (hall μ hμ).2.1 hx

/-- **Relatively compact dispersive perturbation theorem**: if `S` has generator `A` on a real
Banach lattice `X`, `B : GraphDomain A →L[ℝ] X` is compact, and `perturbByGraphCLM A B` is
dispersive, then `perturbByGraphCLM A B` generates a positive contraction semigroup on `X`. -/
theorem exists_positive_contractionSemigroup_perturbByGraphCLM {X : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [NormedSpace ℝ X]
    [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {A : X →ₗ.[ℝ] X} (hA : S.generator = A)
    {B : GraphDomain A →L[ℝ] X} (hB : IsCompactOperator B)
    (hdisp : IsDispersive (perturbByGraphCLM A B)) :
    ∃ T : ContractionSemigroup X,
      IsPositiveSemigroup T.toStronglyContinuousSemigroup ∧
        T.toStronglyContinuousSemigroup.generator = perturbByGraphCLM A B := by
  subst hA
  obtain ⟨μ₀, hμ₀, hρ, hbdd⟩ := exists_resolvent_ray_bddAbove S
  have hdense : Dense (S.generator.domain : Set X) := S.generator_domain ▸ S.dense_domain
  obtain ⟨Λ, hΛ₀, hpert⟩ := exists_resolventSet_perturbByGraphCLM hdense hB hμ₀ hρ hbdd
  have hμAB : Λ + 1 ∈ (perturbByGraphCLM S.generator B).resolventSet :=
    (hpert (Λ + 1) (lt_add_one Λ) (hρ (hΛ₀.trans (lt_add_one Λ).le))).1
  exact (exists_positive_contractionSemigroup_generator_eq_iff
    (perturbByGraphCLM S.generator B)).mpr ⟨by rw [perturbByGraphCLM_domain]; exact hdense, hdisp,
      Λ + 1, by linarith, (LinearPMap.smul_sub_bijective hμAB).surjective⟩

end Dispersive

/-! ### Section 3: Stochastic compact perturbations on AL-spaces and Erratum 1 counterexample -/

section StochasticPerturbation

/-- On any Banach lattice, the Laplace-transform resolvent of a positive strongly continuous
semigroup is a positive operator above its growth exponent. -/
theorem IsPositiveSemigroup.isPositiveOperator_generator_resolvent {X : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [NormedSpace ℝ X]
    [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (hS : IsPositiveSemigroup S)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {μ : ℝ} (hμ : ω < μ) :
    IsPositiveOperator (S.generator.resolvent μ) := fun x hx ↦ by
  rw [S.generator_resolvent_eq hb hμ, S.resolvent_apply hb μ hμ x]
  set w : X := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(μ * t)) • S.realOperator t x
  obtain ⟨ψ, hψ_pos, _, hψ_negw⟩ := posDualitySet_nonempty (-w)
  have hψw : 0 ≤ ψ w := by
    rw [(ψ.integral_comp_comm (S.integrableOn_resolvent_integrand hb μ hμ x).integrable).symm]
    exact MeasureTheory.integral_nonneg fun t ↦
      hψ_pos (smul_nonneg (Real.exp_pos _).le (hS.realOperator t hx))
  have hnw0 : ‖w⁻‖ = 0 := le_antisymm
    (by rw [← posPart_neg, ← hψ_negw, map_neg]; linarith) (norm_nonneg _)
  exact negPart_eq_zero.mp (norm_eq_zero.mp hnw0)

private lemma isPositiveOperator_neumann_resolvent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X]
    (hclosed_cone : IsClosed {x : X | 0 ≤ x}) {A : X →ₗ.[ℝ] X} {B : GraphDomain A →L[ℝ] X}
    (hBpos : ∀ x : GraphDomain A, 0 ≤ (x : X) → 0 ≤ B x)
    {μ : ℝ} (hμ : μ ∈ A.resolventSet) (hRpos : IsPositiveOperator (A.resolvent μ))
    (hsum : Summable (fun k : ℕ ↦ (resolventToGraph A μ hμ ∘L B) ^ k))
    (hformula : (perturbByGraphCLM A B).resolvent μ =
      graphInclusion A ∘L (∑' k : ℕ, (resolventToGraph A μ hμ ∘L B) ^ k) ∘L
        resolventToGraph A μ hμ) :
    IsPositiveOperator ((perturbByGraphCLM A B).resolvent μ) := fun x hx ↦ by
  let T : GraphDomain A →L[ℝ] GraphDomain A := resolventToGraph A μ hμ ∘L B
  have hpow : ∀ k : ℕ, ∀ u : GraphDomain A, 0 ≤ (u : X) → 0 ≤ ((T ^ k) u : X) := by
    intro k; induction k with
    | zero => intro u hu; exact hu
    | succ k ih =>
        intro u hu
        rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          coe_resolventToGraph_apply]
        exact hRpos (hBpos ((T ^ k) u) (ih u hu))
  have : CompleteSpace (GraphDomain A) :=
    GraphDomain.completeSpace (isClosed_of_resolventSet_nonempty ⟨μ, hμ⟩)
  let u₀ : GraphDomain A := resolventToGraph A μ hμ x
  have hu₀ : 0 ≤ (u₀ : X) := by rw [coe_resolventToGraph_apply]; exact hRpos hx
  have hhas : HasSum (fun k : ℕ ↦ graphInclusion A ((T ^ k) u₀))
      (graphInclusion A ((∑' k : ℕ, T ^ k) u₀)) :=
    (hsum.hasSum.mapL (ContinuousLinearMap.apply ℝ (GraphDomain A) u₀)).mapL (graphInclusion A)
  rw [hformula, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact hclosed_cone.mem_of_tendsto hhas.tendsto_sum_nat <|
    Filter.Eventually.of_forall fun s ↦ Finset.sum_nonneg fun k _ ↦ by
      rw [graphInclusion_apply]; exact hpow k u₀ hu₀

private lemma isStochasticSemigroup_of_isPositive_of_alNormFunctional_generator_eq_zero {X : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [HasALNorm X]
    [NormedSpace ℝ X] [PosSMulMono ℝ X] [CompleteSpace X]
    {T : StronglyContinuousSemigroup X} (hpos : IsPositiveSemigroup T)
    (hker : ∀ x : T.generator.domain, NormedSpace.alNormFunctional (T.generator x) = 0) :
    IsStochasticSemigroup T := fun t ↦ by
  refine ⟨hpos t, fun f hf ↦ ?_⟩
  rw [← NormedSpace.alNormFunctional_apply_of_nonneg (hpos t hf),
    ← NormedSpace.alNormFunctional_apply_of_nonneg hf]
  have h0 : NormedSpace.alNormFunctional (T t f - f) = 0 := by
    rw [← T.realOperator_coe, ← T.generator_integral_orbit f (t : ℝ)]
    exact hker _
  rw [map_sub] at h0; exact sub_eq_zero.mp h0

/-- **Stochastic compact perturbation corollary (dispersive form)**: on an `AL`-space `X`, if `S`
has generator `A`, `B : GraphDomain A →L[ℝ] X` is compact, `perturbByGraphCLM A B` is dispersive,
and `NormedSpace.alNormFunctional` vanishes on the range of `perturbByGraphCLM A B`, then
`perturbByGraphCLM A B` generates a stochastic contraction semigroup on `X`. -/
theorem exists_stochastic_semigroup_perturbByGraphCLM_of_dispersive {X : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [HasALNorm X]
    [NormedSpace ℝ X] [PosSMulMono ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {A : X →ₗ.[ℝ] X} (hA : S.generator = A)
    {B : GraphDomain A →L[ℝ] X} (hB : IsCompactOperator B)
    (hdisp : IsDispersive (perturbByGraphCLM A B))
    (hker : ∀ x : (perturbByGraphCLM A B).domain,
      NormedSpace.alNormFunctional ((perturbByGraphCLM A B) x) = 0) :
    ∃ T : ContractionSemigroup X,
      IsStochasticSemigroup T.toStronglyContinuousSemigroup ∧
        T.toStronglyContinuousSemigroup.generator = perturbByGraphCLM A B := by
  obtain ⟨T, hTpos, hTgen⟩ := exists_positive_contractionSemigroup_perturbByGraphCLM S hA hB hdisp
  refine ⟨T, isStochasticSemigroup_of_isPositive_of_alNormFunctional_generator_eq_zero hTpos ?_,
    hTgen⟩
  intro x
  have hxP : (x : X) ∈ (perturbByGraphCLM A B).domain := hTgen ▸ x.2
  rw [LinearPMap.congr_fun hTgen x.2 hxP]
  exact hker ⟨(x : X), hxP⟩

/-- **Stochastic compact perturbation corollary (positive perturbation form)**: on an `AL`-space
`X`, if `S` is a positive strongly continuous semigroup with generator `A`,
`B : GraphDomain A →L[ℝ] X` is compact and positive (`0 ≤ (x : X) → 0 ≤ B x`), and
`NormedSpace.alNormFunctional` vanishes on the range of `perturbByGraphCLM A B`, then
`perturbByGraphCLM A B` generates a stochastic contraction semigroup on `X`. -/
theorem exists_stochastic_contractionSemigroup_perturbByGraphCLM_of_positive {X : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [HasALNorm X]
    [NormedSpace ℝ X] [PosSMulMono ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : IsPositiveSemigroup S)
    {A : X →ₗ.[ℝ] X} (hA : S.generator = A)
    {B : GraphDomain A →L[ℝ] X} (hB : IsCompactOperator B)
    (hBpos : ∀ x : GraphDomain A, 0 ≤ (x : X) → 0 ≤ B x)
    (hker : ∀ x : (perturbByGraphCLM A B).domain,
      NormedSpace.alNormFunctional ((perturbByGraphCLM A B) x) = 0) :
    ∃ T : ContractionSemigroup X,
      IsStochasticSemigroup T.toStronglyContinuousSemigroup ∧
        T.toStronglyContinuousSemigroup.generator = perturbByGraphCLM A B := by
  subst hA
  let P : X →ₗ.[ℝ] X := perturbByGraphCLM S.generator B
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨μ₀, hμ₀, hρ, hbdd⟩ := exists_resolvent_ray_bddAbove S
  have hdense : Dense (S.generator.domain : Set X) := S.generator_domain ▸ S.dense_domain
  obtain ⟨Λ₀, hΛ₀_ge, hpert⟩ := exists_resolventSet_perturbByGraphCLM hdense hB hμ₀ hρ hbdd
  let Λ : ℝ := max Λ₀ (max ω 0) + 1
  have hΛ_pos : 0 < Λ := by positivity [le_max_right ω 0, le_max_right Λ₀ (max ω 0)]
  have hres_pos_stoch : ∀ μ > Λ, μ ∈ P.resolventSet ∧ IsPositiveOperator (P.resolvent μ) ∧
      ‖P.resolvent μ‖ ≤ μ⁻¹ := by
    intro μ hμΛ
    have hμ_gt_Λ₀ : Λ₀ < μ := (le_max_left Λ₀ (max ω 0)).trans_lt ((lt_add_one _).trans hμΛ)
    have hμ_gt_ω : ω < μ :=
      ((le_max_left ω 0).trans (le_max_right Λ₀ (max ω 0))).trans_lt ((lt_add_one _).trans hμΛ)
    have hμpos : 0 < μ := hΛ_pos.trans hμΛ
    have hμA : μ ∈ S.generator.resolventSet := hρ (hΛ₀_ge.trans hμ_gt_Λ₀.le)
    obtain ⟨hμP, hsum, hform⟩ := hpert μ hμ_gt_Λ₀ hμA
    have hR_P_pos : IsPositiveOperator (P.resolvent μ) :=
      isPositiveOperator_neumann_resolvent isClosed_Ici hBpos hμA
        (hS.isPositiveOperator_generator_resolvent hb hμ_gt_ω) hsum hform
    have hR_P_stoch : ∀ z : X, 0 ≤ z → ‖P.resolvent μ z‖ = μ⁻¹ * ‖z‖ := fun z hz ↦ by
      let f : P.domain := ⟨P.resolvent μ z, P.resolvent_mem_domain hμP z⟩
      have hal := congrArg NormedSpace.alNormFunctional (P.smul_sub_apply_resolvent hμP z)
      rw [map_sub, map_smul, smul_eq_mul, hker f, sub_zero,
        NormedSpace.alNormFunctional_apply_of_nonneg (hR_P_pos hz),
        NormedSpace.alNormFunctional_apply_of_nonneg hz] at hal
      exact (eq_inv_mul_iff_mul_eq₀ hμpos.ne').mpr hal
    refine ⟨hμP, hR_P_pos,
      ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hμpos.le) fun z ↦ ?_⟩
    have habs : |P.resolvent μ z| ≤ P.resolvent μ |z| :=
      sup_le (hR_P_pos.monotone (le_abs_self z))
        (map_neg (P.resolvent μ) z ▸ hR_P_pos.monotone (neg_le_abs z))
    have hsol := HasSolidNorm.solid
      (habs.trans_eq (abs_of_nonneg (hR_P_pos (abs_nonneg z))).symm)
    exact hsol.trans_eq ((hR_P_stoch |z| (abs_nonneg z)).trans (by rw [norm_abs_eq_norm]))
  have hdiss : IsDissipative P := fun ν hν f ↦ by
    let μ : ℝ := max ν Λ + 1
    have hμΛ : Λ < μ := (le_max_right ν Λ).trans_lt (lt_add_one _)
    have hν_le_μ : ν ≤ μ := (le_max_left ν Λ).trans (lt_add_one _).le
    have hμpos : 0 < μ := hν.trans_le hν_le_μ
    obtain ⟨hμP, -, hRnorm⟩ := hres_pos_stoch μ hμΛ
    have hlarge : μ * ‖(f : X)‖ ≤ ‖μ • (f : X) - P f‖ := by
      have h1 : ‖(f : X)‖ ≤ μ⁻¹ * ‖μ • (f : X) - P f‖ :=
        (congrArg norm (P.resolvent_smul_sub_apply hμP f).symm).le.trans
          (((P.resolvent μ).le_opNorm _).trans (mul_le_mul_of_nonneg_right hRnorm (norm_nonneg _)))
      calc μ * ‖(f : X)‖ ≤ μ * (μ⁻¹ * ‖μ • (f : X) - P f‖) :=
            mul_le_mul_of_nonneg_left h1 hμpos.le
        _ = ‖μ • (f : X) - P f‖ := mul_inv_cancel_left₀ hμpos.ne' _
    have hsplit : μ • (f : X) - P f = (ν • (f : X) - P f) + (μ - ν) • (f : X) := by
      rw [sub_smul]; abel
    have htri : ‖μ • (f : X) - P f‖ ≤ ‖ν • (f : X) - P f‖ + (μ - ν) * ‖(f : X)‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans_eq
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hν_le_μ)])
    linarith
  have hMD : IsMDissipative P :=
    hdiss.isMDissipative (lt_trans hΛ_pos (lt_add_one Λ))
      (LinearPMap.smul_sub_bijective (hres_pos_stoch (Λ + 1) (lt_add_one Λ)).1).surjective
  have hdenseP : Dense (P.domain : Set X) := by
    change Dense ((perturbByGraphCLM S.generator B).domain : Set X)
    rw [perturbByGraphCLM_domain]; exact hdense
  let T : ContractionSemigroup X := hMD.yosidaLimitSemigroup hdenseP
  have hTgen : T.toStronglyContinuousSemigroup.generator = P :=
    hMD.yosidaLimitSemigroup_generator hdenseP
  have hTpos : IsPositiveSemigroup T.toStronglyContinuousSemigroup := fun t x hx ↦ by
    refine isClosed_Ici.mem_of_tendsto (hMD.tendsto_yosidaLimitSemigroup hdenseP t x) ?_
    filter_upwards [Filter.eventually_gt_atTop Λ] with μ hμΛ
    exact isPositiveOperator_exp_yosidaApproximation isClosed_Ici t.coe_nonneg
      (hres_pos_stoch μ hμΛ).2.1 hx
  refine ⟨T, isStochasticSemigroup_of_isPositive_of_alNormFunctional_generator_eq_zero hTpos ?_,
    hTgen⟩
  intro x
  have hxP : (x : X) ∈ P.domain := hTgen ▸ x.2
  rw [LinearPMap.congr_fun hTgen x.2 hxP]
  exact hker ⟨(x : X), hxP⟩

/-- Underlying bounded operator `(x₀, x₁) ↦ (x₀, -x₀)` on `ℓ¹({0, 1})`. -/
def erratumBoundedOpFinTwo :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 1 ![v.ofLp 0, -(v.ofLp 0)]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · rfl
        · change -(u.ofLp 0 + v.ofLp 0) = -(u.ofLp 0) + -(v.ofLp 0); ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i
        · rfl
        · change -(c * v.ofLp 0) = c * -(v.ofLp 0); ring }
    2 fun v ↦ by
      have hv0 : |v.ofLp 0| ≤ ‖v‖ := by
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
        linarith [abs_nonneg (v.ofLp 1)]
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      change ‖v.ofLp 0‖ + ‖-(v.ofLp 0)‖ ≤ 2 * ‖v‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]; linarith

@[simp, grind =]
theorem erratumBoundedOpFinTwo_apply (v : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    erratumBoundedOpFinTwo v = WithLp.toLp 1 ![v.ofLp 0, -(v.ofLp 0)] := rfl

/-- Concrete compact perturbation `B(x₀, x₁) = (x₀, -x₀)` on the graph domain of `0` on
`ℓ¹({0, 1}) = PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
def erratumPerturbationFinTwo :
    GraphDomain (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →ₗ.[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ)) →L[ℝ]
      PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  erratumBoundedOpFinTwo ∘L
    graphInclusion (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →ₗ.[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ))

@[simp, grind =]
theorem erratumPerturbationFinTwo_apply
    (x : GraphDomain (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →ₗ.[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :
    erratumPerturbationFinTwo x = WithLp.toLp 1 ![(x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)).ofLp 0,
      -((x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)).ofLp 0)] := by
  change erratumBoundedOpFinTwo (graphInclusion _ x) = _
  rw [graphInclusion_apply, erratumBoundedOpFinTwo_apply]

/-- **Counterexample to the unguarded stochastic compact perturbation statement**: on
`PiLp 1 (fun _ : Fin 2 ↦ ℝ)` with `S = id` (`generator = 0`) and `B = erratumPerturbationFinTwo`,
`S` is stochastic, `B` is compact, and `alNormFunctional` vanishes on the range of `0 + B`, yet
`0 + B` generates a strongly continuous semigroup that is neither positive nor stochastic. -/
theorem counterexample_compact_perturbation_stochastic_without_positivity :
    let E₂ := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
    let S : StronglyContinuousSemigroup E₂ := StronglyContinuousSemigroup.id E₂
    let A : E₂ →ₗ.[ℝ] E₂ := 0
    let B : GraphDomain A →L[ℝ] E₂ := erratumPerturbationFinTwo
    IsStochasticSemigroup S ∧ S.generator = A ∧ IsCompactOperator B ∧
      (∀ x : (perturbByGraphCLM A B).domain,
        NormedSpace.alNormFunctional ((perturbByGraphCLM A B) x) = 0) ∧
      (∃ T : StronglyContinuousSemigroup E₂, T.generator = perturbByGraphCLM A B) ∧
      ∀ T : StronglyContinuousSemigroup E₂, T.generator = perturbByGraphCLM A B →
        ¬ IsPositiveSemigroup T ∧ ¬ IsStochasticSemigroup T := by
  intro E₂ S A B
  have hS_stoch : IsStochasticSemigroup S := fun _ ↦
    ⟨fun _ hx ↦ by simpa [S] using hx, fun _ _ ↦ by simp [S]⟩
  have hB_comp : IsCompactOperator B := by
    have hid : IsCompactOperator (ContinuousLinearMap.id ℝ E₂) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
    change IsCompactOperator (ContinuousLinearMap.id ℝ E₂ ∘L B)
    exact hid.comp_clm B
  have hker : ∀ x : (perturbByGraphCLM A B).domain,
      NormedSpace.alNormFunctional ((perturbByGraphCLM A B) x) = 0 := by
    intro x
    let xA : A.domain := ⟨(x : E₂), Submodule.mem_top⟩
    have hx_eq : (perturbByGraphCLM A B) x = B ⟨xA⟩ := by
      have hx_sub : x = ⟨(x : E₂), Submodule.mem_top⟩ := rfl
      rw [hx_sub]
      change (perturbByGraphCLM A B) xA = B ⟨xA⟩
      rw [perturbByGraphCLM_apply, LinearPMap.zero_apply, zero_add]
    rw [hx_eq, erratumPerturbationFinTwo_apply]
    let a : ℝ := (x : E₂).ofLp 0
    let w : E₂ := WithLp.toLp 1 ![a, -a]
    change NormedSpace.alNormFunctional w = 0
    rw [NormedSpace.alNormFunctional_apply]
    have hw_abs : ∀ u : ℝ, |max u 0| + |max (-u) 0| = |u| := fun u ↦ by
      rcases le_total 0 u with hu | hu
      · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), abs_of_nonneg hu, abs_zero, add_zero]
      · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu), abs_zero, zero_add,
          abs_of_nonneg (neg_nonneg.mpr hu), abs_of_nonpos hu]
    have hw_pos : ‖w⁺‖ = |a| := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hw_abs a
    have hw_neg : ‖w⁻‖ = |a| := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      change |max (-a) 0| + |max (-(-a)) 0| = |a|
      simpa only [abs_neg] using hw_abs (-a)
    rw [hw_pos, hw_neg, sub_self]
  have hgen_L : (StronglyContinuousSemigroup.ofBounded erratumBoundedOpFinTwo).generator =
      perturbByGraphCLM A B := by
    rw [StronglyContinuousSemigroup.ofBounded_generator]
    refine LinearPMap.ext (by simp [A]) fun x _ _ ↦ ?_
    let xA : A.domain := ⟨x, Submodule.mem_top⟩
    change erratumBoundedOpFinTwo x = (perturbByGraphCLM A B) xA
    rw [perturbByGraphCLM_apply, LinearPMap.zero_apply, zero_add, erratumPerturbationFinTwo_apply]
    rfl
  refine ⟨hS_stoch, StronglyContinuousSemigroup.id_generator_eq_zero, hB_comp, hker,
    ⟨StronglyContinuousSemigroup.ofBounded erratumBoundedOpFinTwo, hgen_L⟩, fun T hTgen ↦ ?_⟩
  have hnot_pos : ¬ IsPositiveSemigroup T := fun hTpos ↦ by
    let e₀ : E₂ := WithLp.toLp 1 ![1, 0]
    have he₀_nn : 0 ≤ e₀ := fun i ↦ by fin_cases i <;> simp [e₀]
    have he₀_dom : e₀ ∈ T.domain := by
      rw [← T.generator_domain, hTgen, perturbByGraphCLM_domain]; exact Submodule.mem_top
    let π₁ : StrongDual ℝ E₂ := LinearMap.mkContinuous
      { toFun := fun v ↦ v.ofLp 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun v ↦ by
        rw [one_mul, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
        change ‖v.ofLp 1‖ ≤ ‖v.ofLp 0‖ + ‖v.ofLp 1‖; linarith [norm_nonneg (v.ofLp 0)]
    have hπ₁_Be₀ : π₁ (T.generator ⟨e₀, by rw [T.generator_domain]; exact he₀_dom⟩) = -1 := by
      have hdomP : e₀ ∈ (perturbByGraphCLM A B).domain := Submodule.mem_top
      rw [LinearPMap.congr_fun hTgen (by rw [T.generator_domain]; exact he₀_dom) hdomP]
      change π₁ ((perturbByGraphCLM A B) (⟨e₀, Submodule.mem_top⟩ : A.domain)) = -1
      rw [perturbByGraphCLM_apply, LinearPMap.zero_apply, zero_add, erratumPerturbationFinTwo_apply]
      rfl
    have hlim : Filter.Tendsto (fun t : ℝ ↦ π₁ ((1 / t) • (T.realOperator t e₀ - e₀)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1)) := by
      rw [← hπ₁_Be₀]; exact (π₁.continuous.tendsto _).comp (T.generator_tendsto ⟨e₀, he₀_dom⟩)
    have hge0 : (0 : ℝ) ≤ -1 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [map_smul, map_sub, show π₁ e₀ = 0 from rfl, sub_zero, smul_eq_mul]
      exact mul_nonneg (by positivity) ((hTpos.realOperator t he₀_nn) 1)
    linarith
  exact ⟨hnot_pos, fun hstoch ↦ hnot_pos hstoch.isPositiveSemigroup⟩

end StochasticPerturbation

/-! ### Section 4: Resolvent-positive operators and compact perturbations on `C(K, ℝ)` -/

section ContinuousMapPerturbation

private lemma isClosed_nonneg_continuousMap (K : Type*) [TopologicalSpace K] :
    IsClosed {g : C(K, ℝ) | 0 ≤ g} := by
  rw [show {g : C(K, ℝ) | 0 ≤ g} = ⋂ k : K, {g : C(K, ℝ) | 0 ≤ g k} by
    ext g; simp [ContinuousMap.le_def]]
  exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_eval_const k)

/-- A partial linear operator `A` on a preordered normed space `X` is *resolvent positive* if
`(ω, ∞) ⊆ A.resolventSet` and `A.resolvent μ` is positive for all `μ > ω`, for some `ω : ℝ`. -/
def IsResolventPositive {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (A : X →ₗ.[ℝ] X) : Prop :=
  ∃ ω : ℝ, Set.Ioi ω ⊆ A.resolventSet ∧ ∀ μ > ω, IsPositiveOperator (A.resolvent μ)

theorem isResolventPositive_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (A : X →ₗ.[ℝ] X) :
    IsResolventPositive A =
      (∃ ω : ℝ, Set.Ioi ω ⊆ A.resolventSet ∧ ∀ μ > ω, IsPositiveOperator (A.resolvent μ)) := rfl

@[simp, grind =]
theorem isResolventPositive_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    {A : X →ₗ.[ℝ] X} :
    IsResolventPositive A ↔
      ∃ ω : ℝ, Set.Ioi ω ⊆ A.resolventSet ∧ ∀ μ > ω, IsPositiveOperator (A.resolvent μ) :=
  Iff.rfl

/-- **Nagel's resolvent-positivity generation theorem on `C(K, ℝ)`**: on `C(K, ℝ)` over a compact
space `K`, an unbounded operator `A` generates a positive strongly continuous semigroup if and only
if `A` is densely defined and resolvent positive. -/
theorem exists_positive_semigroup_continuousMap_generator_eq_iff {K : Type*}
    [TopologicalSpace K] [CompactSpace K] (A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)) :
    (∃ S : StronglyContinuousSemigroup C(K, ℝ), IsPositiveSemigroup S ∧ S.generator = A) ↔
      Dense (A.domain : Set C(K, ℝ)) ∧ IsResolventPositive A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hpos, rfl⟩
    obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    refine ⟨S.generator_domain ▸ S.dense_domain, ω, S.Ioi_subset_resolventSet_generator hb,
      fun μ hμ f hf k ↦ ?_⟩
    rw [S.generator_resolvent_eq hb hμ, S.resolvent_apply hb μ hμ f]
    let evk : C(K, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun g ↦ g k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun g ↦ by rw [one_mul]; exact g.norm_coe_le_norm k
    change 0 ≤ evk (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(μ * t)) • S.realOperator t f)
    have hcomm : evk (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(μ * t)) • S.realOperator t f) =
        ∫ t in Set.Ioi (0 : ℝ), evk (Real.exp (-(μ * t)) • S.realOperator t f) :=
      (evk.integral_comp_comm (S.integrableOn_resolvent_integrand hb μ hμ f)).symm
    rw [hcomm]
    exact MeasureTheory.integral_nonneg fun t ↦
      mul_nonneg (Real.exp_pos _).le ((hpos.realOperator t hf) k)
  · rintro ⟨hdense, ω, hρ, hRpos⟩
    obtain ⟨u₀, hu₀_mem, hu₀_dist⟩ := Metric.mem_closure_iff.mp (hdense 1) (1 / 2) (by norm_num)
    let u : A.domain := ⟨u₀, hu₀_mem⟩
    have hu_bounds : ∀ k : K, 1 / 2 ≤ (u : C(K, ℝ)) k ∧ (u : C(K, ℝ)) k ≤ 3 / 2 := fun k ↦ by
      have hk : |(1 : ℝ) - u₀ k| < 1 / 2 := by
        have h1 : ‖(1 - u₀) k‖ < 1 / 2 := (ContinuousMap.norm_coe_le_norm (1 - u₀) k).trans_lt
          (by rwa [dist_eq_norm] at hu₀_dist)
        rwa [ContinuousMap.sub_apply, ContinuousMap.one_apply, Real.norm_eq_abs] at h1
      change 1 / 2 ≤ u₀ k ∧ u₀ k ≤ 3 / 2
      rw [abs_lt] at hk; exact ⟨by linarith, by linarith⟩
    let c : ℝ := max ω (2 * ‖A u‖)
    have hc_ge_ω : ω ≤ c := le_max_left _ _
    have hAu_le : A u ≤ c • (u : C(K, ℝ)) := fun k ↦ by
      calc (A u) k ≤ ‖A u‖ * (2 * (u : C(K, ℝ)) k) :=
            ((A u).apply_le_norm k).trans
              (le_mul_of_one_le_right (norm_nonneg _) (by linarith [(hu_bounds k).1]))
        _ = (2 * ‖A u‖) * (u : C(K, ℝ)) k := by ring
        _ ≤ c * (u : C(K, ℝ)) k :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [(hu_bounds k).1])
    have hres_c : ∀ μ : ℝ, c < μ → μ ∈ A.resolventSet := fun μ hμ ↦ hρ (hc_ge_ω.trans_lt hμ)
    have hRu_le : ∀ μ : ℝ, c < μ →
        A.resolvent μ (u : C(K, ℝ)) ≤ (μ - c)⁻¹ • (u : C(K, ℝ)) := fun μ hμ ↦ by
      have hμω : ω < μ := hc_ge_ω.trans_lt hμ
      have hineq : (μ - c) • (u : C(K, ℝ)) ≤ μ • (u : C(K, ℝ)) - A u := fun k ↦ by
        have hk : (A u) k ≤ c * (u : C(K, ℝ)) k := hAu_le k
        change (μ - c) * (u : C(K, ℝ)) k ≤ μ * (u : C(K, ℝ)) k - (A u) k; linarith
      have hmono := (hRpos μ hμω).monotone hineq
      rw [map_smul, A.resolvent_smul_sub_apply (hρ hμω) u] at hmono
      intro k
      have hk : (μ - c) * (A.resolvent μ (u : C(K, ℝ)) k) ≤ (u : C(K, ℝ)) k := hmono k
      change A.resolvent μ (u : C(K, ℝ)) k ≤ (μ - c)⁻¹ * (u : C(K, ℝ)) k
      calc A.resolvent μ (u : C(K, ℝ)) k
          = (μ - c)⁻¹ * ((μ - c) * (A.resolvent μ (u : C(K, ℝ)) k)) :=
            (inv_mul_cancel_left₀ (sub_pos.mpr hμ).ne' _).symm
        _ ≤ (μ - c)⁻¹ * (u : C(K, ℝ)) k :=
          mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (sub_pos.mpr hμ).le)
    have hRpow_u : ∀ (n : ℕ) (μ : ℝ), c < μ →
        ((A.resolvent μ ^ n) (u : C(K, ℝ))) ≤ ((μ - c) ^ n)⁻¹ • (u : C(K, ℝ)) := by
      intro n; induction n with
      | zero => intro _ _; simp
      | succ n ih =>
          intro μ hμ
          rw [pow_succ', mul_apply_eq_comp]
          calc A.resolvent μ ((A.resolvent μ ^ n) (u : C(K, ℝ)))
              ≤ ((μ - c) ^ n)⁻¹ • A.resolvent μ (u : C(K, ℝ)) := by
                simpa only [map_smul] using (hRpos μ (hc_ge_ω.trans_lt hμ)).monotone (ih μ hμ)
            _ ≤ ((μ - c) ^ (n + 1))⁻¹ • (u : C(K, ℝ)) := fun k ↦ by
                have hk : A.resolvent μ (u : C(K, ℝ)) k ≤ (μ - c)⁻¹ * (u : C(K, ℝ)) k :=
                  hRu_le μ hμ k
                have hnn : 0 ≤ ((μ - c) ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg (sub_pos.mpr hμ).le n)
                change ((μ - c) ^ n)⁻¹ * (A.resolvent μ (u : C(K, ℝ)) k) ≤
                  ((μ - c) ^ (n + 1))⁻¹ * (u : C(K, ℝ)) k
                rw [pow_succ, mul_inv, mul_assoc]
                exact mul_le_mul_of_nonneg_left hk hnn
    have hpow_norm : ∀ n : ℕ, 1 ≤ n → ∀ μ : ℝ, c < μ →
        ‖A.resolvent μ ^ n‖ ≤ 3 / (μ - c) ^ n := fun n _ μ hμ ↦ by
      have hpos_pow : 0 < (μ - c) ^ n := pow_pos (sub_pos.mpr hμ) n
      have hRn_pos : IsPositiveOperator (A.resolvent μ ^ n) :=
        (hRpos μ (hc_ge_ω.trans_lt hμ)).pow n
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro k
      have hbound_u : (2 * ‖f‖) * (((A.resolvent μ ^ n) (u : C(K, ℝ))) k) ≤
          3 / (μ - c) ^ n * ‖f‖ := by
        calc (2 * ‖f‖) * (((A.resolvent μ ^ n) (u : C(K, ℝ))) k)
            ≤ (2 * ‖f‖) * (((μ - c) ^ n)⁻¹ * (u : C(K, ℝ)) k) :=
              mul_le_mul_of_nonneg_left (hRpow_u n μ hμ k) (by positivity)
          _ ≤ (2 * ‖f‖) * (((μ - c) ^ n)⁻¹ * (3 / 2)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hu_bounds k).2 (inv_nonneg.mpr hpos_pow.le))
              (by positivity)
          _ = 3 / (μ - c) ^ n * ‖f‖ := by ring
      have hf_up : f ≤ (2 * ‖f‖) • (u : C(K, ℝ)) := fun x ↦ by
        change f x ≤ (2 * ‖f‖) * (u : C(K, ℝ)) x
        nlinarith [f.apply_le_norm x, (hu_bounds x).1, norm_nonneg f]
      have hf_low : -((2 * ‖f‖) • (u : C(K, ℝ))) ≤ f := fun x ↦ by
        change -((2 * ‖f‖) * (u : C(K, ℝ)) x) ≤ f x
        nlinarith [f.neg_norm_le_apply x, (hu_bounds x).1, norm_nonneg f]
      have h1 := (hRn_pos.monotone hf_up) k
      have h2 := (hRn_pos.monotone hf_low) k
      rw [map_smul] at h1; rw [map_neg, map_smul] at h2
      change ((A.resolvent μ ^ n) f) k ≤ _ at h1
      change -((2 * ‖f‖) * _) ≤ ((A.resolvent μ ^ n) f) k at h2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, h1.trans hbound_u⟩
    have hM3 : (1 : ℝ) ≤ 3 := by norm_num
    let S : StronglyContinuousSemigroup C(K, ℝ) :=
      hilleYosidaSemigroup hM3 hres_c hpow_norm hdense
    have hS_pos : IsPositiveSemigroup S := fun t f hf ↦ by
      have hclosed_cone := isClosed_nonneg_continuousMap K
      refine hclosed_cone.mem_of_tendsto
        (tendsto_hilleYosidaSemigroup hM3 hres_c hpow_norm hdense t f) ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ν hν
      have hνc : c < ν + c := by linarith
      have hR_shift_pos : IsPositiveOperator ((LinearPMap.subScalar A c).resolvent ν) := by
        rw [TauCeti.LinearPMap.resolvent_subScalar (hres_c (ν + c) hνc)]
        exact hRpos (ν + c) (hc_ge_ω.trans_lt hνc)
      let _ : PosSMulMono ℝ C(K, ℝ) :=
        ⟨fun r hr g₁ g₂ hg x ↦ mul_le_mul_of_nonneg_left (hg x) hr⟩
      exact fun k ↦ mul_nonneg (Real.exp_pos _).le
        ((isPositiveOperator_exp_yosidaApproximation hclosed_cone t.coe_nonneg hR_shift_pos hf) k)
    exact ⟨S, hS_pos, hilleYosidaSemigroup_generator hM3 hres_c hpow_norm hdense⟩

/-- **Compact positive perturbation theorem on `C(K, ℝ)`**: if `S` is a positive strongly continuous
semigroup on `C(K, ℝ)` with generator `A`, and `B : GraphDomain A →L[ℝ] C(K, ℝ)` is compact and
positive (`0 ≤ (x : C(K, ℝ)) → 0 ≤ B x`), then `perturbByGraphCLM A B` generates a positive strongly
continuous semigroup on `C(K, ℝ)`. -/
theorem exists_positive_semigroup_perturbByGraphCLM_continuousMap {K : Type*}
    [TopologicalSpace K] [CompactSpace K]
    (S : StronglyContinuousSemigroup C(K, ℝ)) (hS : IsPositiveSemigroup S)
    {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)} (hA : S.generator = A)
    {B : GraphDomain A →L[ℝ] C(K, ℝ)} (hB : IsCompactOperator B)
    (hBpos : ∀ x : GraphDomain A, 0 ≤ (x : C(K, ℝ)) → 0 ≤ B x) :
    ∃ T : StronglyContinuousSemigroup C(K, ℝ),
      IsPositiveSemigroup T ∧ T.generator = perturbByGraphCLM A B := by
  subst hA
  obtain ⟨hdense, ω, _, hRpos⟩ :=
    (exists_positive_semigroup_continuousMap_generator_eq_iff S.generator).mp ⟨S, hS, rfl⟩
  obtain ⟨μ₀, hμ₀, hρ_μ₀, hbdd⟩ := exists_resolvent_ray_bddAbove S
  obtain ⟨Λ, hΛ₀, hpert⟩ := exists_resolventSet_perturbByGraphCLM hdense hB hμ₀ hρ_μ₀ hbdd
  refine (exists_positive_semigroup_continuousMap_generator_eq_iff
    (perturbByGraphCLM S.generator B)).mpr
      ⟨by rw [perturbByGraphCLM_domain]; exact hdense, max Λ ω, ?_, ?_⟩
  · intro μ hμ
    have hμΛ : Λ < μ := (le_max_left Λ ω).trans_lt hμ
    exact (hpert μ hμΛ (hρ_μ₀ (hΛ₀.trans hμΛ.le))).1
  · intro μ hμ
    have hμΛ : Λ < μ := (le_max_left Λ ω).trans_lt hμ
    have hμA : μ ∈ S.generator.resolventSet := hρ_μ₀ (hΛ₀.trans hμΛ.le)
    obtain ⟨_, hsum, hform⟩ := hpert μ hμΛ hμA
    exact isPositiveOperator_neumann_resolvent (isClosed_nonneg_continuousMap K) hBpos hμA
      (hRpos μ ((le_max_right Λ ω).trans_lt hμ)) hsum hform

end ContinuousMapPerturbation

end Papers.arxiv_2404_14090

end
