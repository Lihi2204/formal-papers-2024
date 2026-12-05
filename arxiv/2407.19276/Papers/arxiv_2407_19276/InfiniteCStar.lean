module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SequenceSpace.NormParallelPreserver
public import PaperLib.Topology.ContinuousMap.NormParallelPreserver
public import Papers.arxiv_2407_19276.InfiniteChar

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Infinite-Dimensional C*-Algebraic Preservers, `ℓ_∞(Λ)`, and One-Sided Open Problems

Formalizes the remainder of Section 3 of `arXiv:2407.19276v1` over `𝕜`
(`ℝ` or `ℂ`, `[RCLike 𝕜]`): Theorem 3.5, its Case-1 erratum counterexamples,
Corollary 3.6, and the bridge equivalences for Problem 3.7 on both `c₀(Λ)` and bijective `ℓ_∞(Λ)`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Theorem 3.5
(`ContinuousMap.exists_pos_homeomorph_unimodular_of_preservesNormParallelBothWays`) and
Corollary 3.6 (`lp.preservesTEAPairsBothWays_top_tfae`) take the unformalized cited
Banach–Stone-type representation `ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis`
explicitly as a hypothesis.

## Main declarations

- `ContinuousMap.exists_pos_homeomorph_unimodular_of_preservesNormParallelBothWays`,
  `ContinuousMap.preservesTEAPairsBothWays_of_pos_weightedComp`,
  `ContinuousMap.preservesNormParallelBothWays_of_pos_weightedComp`.
- `ContinuousMap.exists_counterexample_thm_C_X_unscaled`,
  `ContinuousMap.exists_counterexample_thm_C_X_constant_unimodular`.
- `lp.preservesTEAPairsBothWays_top_tfae`.
- `ZeroAtInftyContinuousMap.oneSidedTEAPreserverIsometryConjecture_iff_preservesTEAPairs`,
  `ZeroAtInftyContinuousMap.oneSidedNormParallelIsometryConjecture_iff_preservesNormParallel`,
  `lp.oneSidedBijectiveTEAPreserverIsometryConjecture_iff_preservesTEAPairs`,
  `lp.oneSidedBijectiveNormParallelIsometryConjecture_iff_preservesNormParallel`,
  `lp.exists_genPerm_of_oneSidedBijectiveNormParallelIsometryConjecture`.

## Source correspondence

- `\label{thm:C(X)}` (`main.tex`, lines 1253–1261):
  `ContinuousMap.exists_pos_homeomorph_unimodular_of_preservesNormParallelBothWays`,
  `ContinuousMap.preservesTEAPairsBothWays_of_pos_weightedComp`,
  `ContinuousMap.preservesNormParallelBothWays_of_pos_weightedComp`.
- `\label{cor:inf-linfty}` (`main.tex`, lines 1265–1289): `lp.preservesTEAPairsBothWays_top_tfae`.
- `\label{problems}` (`main.tex`, lines 1291–1295):
  `ZeroAtInftyContinuousMap.oneSidedTEAPreserverIsometryConjecture_iff_preservesTEAPairs`,
  `ZeroAtInftyContinuousMap.oneSidedNormParallelIsometryConjecture_iff_preservesNormParallel`,
  `lp.oneSidedBijectiveTEAPreserverIsometryConjecture_iff_preservesTEAPairs`,
  `lp.oneSidedBijectiveNormParallelIsometryConjecture_iff_preservesNormParallel`,
  `lp.exists_genPerm_of_oneSidedBijectiveNormParallelIsometryConjecture`.

## Formalization Notes

- **Theorem 3.5 (`\label{thm:C(X)}`, `main.tex:1257`)**: the source text states
  `Tf(y) = h(y) f(\sigma(y))` for a `"constant unimodulus function h ∈ C(Y)"`, omitting the
  positive scaling factor `γ > 0` and falsely asserting that `h` is constant. Both claims are
  refuted on `C(Fin 3, 𝕜)` by `ContinuousMap.exists_counterexample_thm_C_X_unscaled` and
  `ContinuousMap.exists_counterexample_thm_C_X_constant_unimodular`. The repaired statement places
  `((γ : ℝ) : 𝕜) * u y * f (σ y)` with `0 < γ` and continuous unimodular `u : C(Y, 𝕜)` in
  `ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis` and
  `ContinuousMap.exists_pos_homeomorph_unimodular_of_preservesNormParallelBothWays`.
-/

public section

open Filter Topology
open scoped Cardinal ENNReal ZeroAtInfty

namespace ContinuousMap

section RemovedPaperLibDefs

universe u v

/-- Cited two-sided Banach–Stone-type representation hypothesis on `C(X, 𝕜)` for compact Hausdorff
spaces with at least three points. -/
@[expose]
def TwoSidedNormParallelWeightedCompHypothesis (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ (X : Type u) (Y : Type v)
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y],
    (3 : Cardinal.{u}) ≤ Cardinal.mk X →
    (3 : Cardinal.{v}) ≤ Cardinal.mk Y →
    ∀ (T : C(X, 𝕜) ≃ₗ[𝕜] C(Y, 𝕜)),
      (∀ f g : C(X, 𝕜),
        (∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖T f + μ • T g‖ = ‖T f‖ + ‖T g‖) ↔
          ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖f + μ • g‖ = ‖f‖ + ‖g‖) →
      ∃ (γ : ℝ) (σ : Y ≃ₜ X) (u : C(Y, 𝕜)),
        0 < γ ∧ (∀ y : Y, ‖u y‖ = 1) ∧
          ∀ (f : C(X, 𝕜)) (y : Y), T f y = ((γ : ℝ) : 𝕜) * u y * f (σ y)

end RemovedPaperLibDefs

end ContinuousMap

namespace ZeroAtInftyContinuousMap

section RemovedPaperLibConjectures

universe u

/-- Open problem asking whether every nonzero `𝕜`-linear endomorphism of `C₀(Λ, 𝕜)` (`Λ` infinite
discrete) preserving TEA pairs in the forward direction is a positive scalar multiple of a linear
isometry. -/
@[expose]
def OneSidedTEAPreserverIsometryConjecture (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ (Λ : Type u) [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
    (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)),
    T ≠ 0 →
    (∀ f g : C₀(Λ, 𝕜), ‖f + g‖ = ‖f‖ + ‖g‖ → ‖T f + T g‖ = ‖T f‖ + ‖T g‖) →
    ∃ (γ : ℝ) (S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)),
      0 < γ ∧ T = ((γ : ℝ) : 𝕜) • S.toLinearMap

/-- Characterization of `ZeroAtInftyContinuousMap.OneSidedTEAPreserverIsometryConjecture`. -/
theorem oneSidedTEAPreserverIsometryConjecture_iff {𝕜 : Type*} [RCLike 𝕜] :
    OneSidedTEAPreserverIsometryConjecture.{u} 𝕜 ↔
      ∀ (Λ : Type u) [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
        (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)),
        T ≠ 0 →
        (∀ f g : C₀(Λ, 𝕜), ‖f + g‖ = ‖f‖ + ‖g‖ → ‖T f + T g‖ = ‖T f‖ + ‖T g‖) →
        ∃ (γ : ℝ) (S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)),
          0 < γ ∧ T = ((γ : ℝ) : 𝕜) • S.toLinearMap := Iff.rfl

/-- Open problem asking whether every `𝕜`-linear endomorphism of `C₀(Λ, 𝕜)` (`Λ` infinite discrete)
of rank at least 2 preserving norm-parallel pairs in the forward direction is a positive scalar
multiple of a linear isometry. -/
@[expose]
def OneSidedNormParallelIsometryConjecture (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ (Λ : Type u) [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
    (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)),
    (∃ f g : C₀(Λ, 𝕜), ∀ a b : 𝕜, a • T f + b • T g = 0 → a = 0 ∧ b = 0) →
    (∀ f g : C₀(Λ, 𝕜),
      (∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖f + μ • g‖ = ‖f‖ + ‖g‖) →
      ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖T f + μ • T g‖ = ‖T f‖ + ‖T g‖) →
    ∃ (γ : ℝ) (S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)),
      0 < γ ∧ T = ((γ : ℝ) : 𝕜) • S.toLinearMap

/-- Characterization of `ZeroAtInftyContinuousMap.OneSidedNormParallelIsometryConjecture`. -/
theorem oneSidedNormParallelIsometryConjecture_iff {𝕜 : Type*} [RCLike 𝕜] :
    OneSidedNormParallelIsometryConjecture.{u} 𝕜 ↔
      ∀ (Λ : Type u) [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
        (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)),
        (∃ f g : C₀(Λ, 𝕜), ∀ a b : 𝕜, a • T f + b • T g = 0 → a = 0 ∧ b = 0) →
        (∀ f g : C₀(Λ, 𝕜),
          (∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖f + μ • g‖ = ‖f‖ + ‖g‖) →
          ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖T f + μ • T g‖ = ‖T f‖ + ‖T g‖) →
        ∃ (γ : ℝ) (S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)),
          0 < γ ∧ T = ((γ : ℝ) : 𝕜) • S.toLinearMap := Iff.rfl

end RemovedPaperLibConjectures

end ZeroAtInftyContinuousMap

namespace Papers.arxiv_2407_19276

/-! ### Theorem 3.5 and Case-1 Erratum Counterexamples -/

namespace ContinuousMap

section Theorem35

universe u v

/-- **Theorem 3.5 (`\label{thm:C(X)}`, repaired)**: assuming
`ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis`, every bijective `𝕜`-linear map
`T : C(X, 𝕜) ≃ₗ[𝕜] C(Y, 𝕜)` between compact Hausdorff spaces with at least three points that
preserves norm-parallel pairs in both directions has the form
`T f y = ((γ : ℝ) : 𝕜) * u y * f (σ y)` for some `γ > 0`, homeomorphism `σ : Y ≃ₜ X`, and
continuous unimodular function `u : C(Y, 𝕜)`. -/
theorem exists_pos_homeomorph_unimodular_of_preservesNormParallelBothWays
    {𝕜 : Type*} [RCLike 𝕜] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (hHyp : _root_.ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis.{u, v} 𝕜)
    (hX3 : (3 : Cardinal.{u}) ≤ Cardinal.mk X)
    (hY3 : (3 : Cardinal.{v}) ≤ Cardinal.mk Y)
    (T : C(X, 𝕜) ≃ₗ[𝕜] C(Y, 𝕜))
    (hT : NormedSpace.PreservesNormParallelBothWays T.toLinearMap) :
    ∃ (γ : ℝ) (σ : Y ≃ₜ X) (u : C(Y, 𝕜)),
      0 < γ ∧ (∀ y : Y, ‖u y‖ = 1) ∧
        ∀ (f : C(X, 𝕜)) (y : Y), T f y = ((γ : ℝ) : 𝕜) * u y * f (σ y) :=
  hHyp X Y hX3 hY3 T hT

/-- Converse of Theorem 3.5 for TEA pairs: any positive scalar multiple of a weighted composition
operator along a homeomorphism `σ : Y ≃ₜ X` and continuous unimodular weight `u : C(Y, 𝕜)`
preserves TEA pairs in both directions. -/
theorem preservesTEAPairsBothWays_of_pos_weightedComp
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    {γ : ℝ} (hγ : 0 < γ) {σ : Y ≃ₜ X} {u : C(Y, 𝕜)} (hu : ∀ y : Y, ‖u y‖ = 1)
    {T : C(X, 𝕜) →ₗ[𝕜] C(Y, 𝕜)}
    (hT : ∀ (f : C(X, 𝕜)) (y : Y), T f y = ((γ : ℝ) : 𝕜) * u y * f (σ y)) :
    NormedSpace.PreservesTEAPairsBothWays T := by
  let W := _root_.ContinuousMap.weightedCompLinearIsometryEquiv σ u hu
  have hTeq : T = ((γ : ℝ) : 𝕜) • W.toLinearMap := by
    ext f y
    change T f y = ((γ : ℝ) : 𝕜) * W f y
    rw [_root_.ContinuousMap.weightedCompLinearIsometryEquiv_apply, hT f y, mul_assoc]
  have hW :=
    PaperLib.ContinuousMap.weightedCompLinearIsometryEquiv_preservesTEAPairsBothWays σ u hu
  intro f g
  have hnorm (h : C(X, 𝕜)) : ‖T h‖ = γ * ‖W.toLinearMap h‖ := by
    rw [hTeq, LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hγ]
  rw [NormedSpace.isTEAPair_iff, NormedSpace.isTEAPair_iff, ← map_add, hnorm, hnorm, hnorm,
    ← mul_add, mul_left_cancel_iff_of_pos hγ]
  have hW_eq := hW f g
  rw [_root_.NormedSpace.isTEAPair_def, _root_.NormedSpace.isTEAPair_def,
    ← map_add] at hW_eq
  exact hW_eq

/-- Converse of Theorem 3.5 for norm-parallel pairs: any positive scalar multiple of a weighted
composition operator along a homeomorphism `σ : Y ≃ₜ X` and continuous unimodular weight
`u : C(Y, 𝕜)` preserves norm-parallel pairs in both directions. -/
theorem preservesNormParallelBothWays_of_pos_weightedComp
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    {γ : ℝ} (hγ : 0 < γ) {σ : Y ≃ₜ X} {u : C(Y, 𝕜)} (hu : ∀ y : Y, ‖u y‖ = 1)
    {T : C(X, 𝕜) →ₗ[𝕜] C(Y, 𝕜)}
    (hT : ∀ (f : C(X, 𝕜)) (y : Y), T f y = ((γ : ℝ) : 𝕜) * u y * f (σ y)) :
    NormedSpace.PreservesNormParallelBothWays T :=
  (preservesTEAPairsBothWays_of_pos_weightedComp hγ hu hT).preservesNormParallelBothWays

/-- **Case-1 erratum witness (`main.tex:1257`, missing scalar `γ > 0`)**: `T = 2 • id` on
`C(Fin 3, 𝕜)` preserves both TEA pairs and norm-parallel pairs in both directions, yet admits no
unscaled weighted composition representation `u y * f (σ y)` with `‖u y‖ = 1`. -/
theorem exists_counterexample_thm_C_X_unscaled {𝕜 : Type*} [RCLike 𝕜] :
    ∃ T : C(Fin 3, 𝕜) ≃ₗ[𝕜] C(Fin 3, 𝕜),
      (3 : Cardinal) ≤ Cardinal.mk (Fin 3) ∧
      NormedSpace.PreservesTEAPairsBothWays T.toLinearMap ∧
      NormedSpace.PreservesNormParallelBothWays T.toLinearMap ∧
      ¬ ∃ (σ : Fin 3 ≃ₜ Fin 3) (u : C(Fin 3, 𝕜)),
        (∀ y : Fin 3, ‖u y‖ = 1) ∧
          ∀ (f : C(Fin 3, 𝕜)) (y : Fin 3), T f y = u y * f (σ y) := by
  let T : C(Fin 3, 𝕜) ≃ₗ[𝕜] C(Fin 3, 𝕜) :=
    LinearEquiv.smulOfNeZero 𝕜 C(Fin 3, 𝕜) (2 : 𝕜) two_ne_zero
  have hT_repr : ∀ (f : C(Fin 3, 𝕜)) (y : Fin 3),
      T f y = ((2 : ℝ) : 𝕜) * (1 : C(Fin 3, 𝕜)) y * f (Homeomorph.refl (Fin 3) y) := by
    intro f y
    change ((2 : 𝕜) • f) y = _
    simp [RCLike.ofReal_ofNat]
  refine ⟨T, by simp,
    preservesTEAPairsBothWays_of_pos_weightedComp two_pos (fun _ ↦ norm_one) hT_repr,
    preservesNormParallelBothWays_of_pos_weightedComp two_pos (fun _ ↦ norm_one) hT_repr, ?_⟩
  rintro ⟨σ, u, hu, hT⟩
  have h0 := hT 1 0
  have hlhs : T 1 0 = (2 : 𝕜) := by
    change ((2 : 𝕜) • (1 : C(Fin 3, 𝕜))) 0 = (2 : 𝕜)
    simp
  have hrhs : u 0 * (1 : C(Fin 3, 𝕜)) (σ 0) = u 0 := by simp
  rw [hlhs, hrhs] at h0
  have hnorm := congrArg norm h0
  rw [hu 0, ← RCLike.ofReal_ofNat, RCLike.norm_ofReal] at hnorm
  norm_num at hnorm

/-- **Case-1 erratum witness (`main.tex:1257`, non-constant unimodular weight)**: multiplication
by `i ↦ if i = 0 then 1 else -1` on `C(Fin 3, 𝕜)` preserves both TEA pairs and norm-parallel
pairs in both directions, yet admits no representation `((γ : ℝ) : 𝕜) * c * f (σ y)` with
constant `c : 𝕜`. -/
theorem exists_counterexample_thm_C_X_constant_unimodular {𝕜 : Type*} [RCLike 𝕜] :
    ∃ T : C(Fin 3, 𝕜) ≃ₗ[𝕜] C(Fin 3, 𝕜),
      (3 : Cardinal) ≤ Cardinal.mk (Fin 3) ∧
      NormedSpace.PreservesTEAPairsBothWays T.toLinearMap ∧
      NormedSpace.PreservesNormParallelBothWays T.toLinearMap ∧
      ¬ ∃ (γ : ℝ) (σ : Fin 3 ≃ₜ Fin 3) (c : 𝕜),
        ∀ (f : C(Fin 3, 𝕜)) (y : Fin 3), T f y = ((γ : ℝ) : 𝕜) * c * f (σ y) := by
  let u₀ : C(Fin 3, 𝕜) :=
    ⟨fun i : Fin 3 ↦ if i = 0 then (1 : 𝕜) else -1, continuous_of_discreteTopology⟩
  have hu₀ : ∀ y : Fin 3, ‖u₀ y‖ = 1 := fun y ↦ by
    change ‖if y = 0 then (1 : 𝕜) else -1‖ = 1
    split_ifs <;> simp
  let W := _root_.ContinuousMap.weightedCompLinearIsometryEquiv (Homeomorph.refl (Fin 3)) u₀ hu₀
  let T : C(Fin 3, 𝕜) ≃ₗ[𝕜] C(Fin 3, 𝕜) := W.toLinearEquiv
  have hT_repr : ∀ (f : C(Fin 3, 𝕜)) (y : Fin 3),
      T f y = ((1 : ℝ) : 𝕜) * u₀ y * f (Homeomorph.refl (Fin 3) y) := by
    intro f y
    change W f y = _
    rw [_root_.ContinuousMap.weightedCompLinearIsometryEquiv_apply, RCLike.ofReal_one, one_mul]
  refine ⟨T, by simp,
    preservesTEAPairsBothWays_of_pos_weightedComp one_pos hu₀ hT_repr,
    preservesNormParallelBothWays_of_pos_weightedComp one_pos hu₀ hT_repr, ?_⟩
  rintro ⟨γ, σ, c, hT⟩
  have h0 := hT 1 0
  have h1 := hT 1 1
  have hT0 : T 1 0 = (1 : 𝕜) := by simp [T, W, u₀]
  have hT1 : T 1 1 = (-1 : 𝕜) := by simp [T, W, u₀]
  rw [hT0] at h0
  rw [hT1] at h1
  simp only [_root_.ContinuousMap.one_apply, mul_one] at h0 h1
  have heq : (1 : 𝕜) = -1 := h0.trans h1.symm
  have htwo : (2 : 𝕜) = 0 := by linear_combination heq
  exact two_ne_zero htwo

end Theorem35

end ContinuousMap

/-! ### Corollary 3.6: Two-Sided Preservers on `ℓ_∞(Λ)` -/

namespace lp

section Corollary36

universe u

private lemma stoneCechUnit_injective_of_discrete {Λ : Type u} [TopologicalSpace Λ]
    [DiscreteTopology Λ] : Function.Injective (stoneCechUnit : Λ → StoneCech Λ) := by
  classical
  intro l₁ l₂ h
  let φ : Λ → Bool := fun j ↦ decide (j = l₁)
  let F : StoneCech Λ → Bool := stoneCechExtend (continuous_of_discreteTopology (f := φ))
  have hF : F (stoneCechUnit l₁) = F (stoneCechUnit l₂) := congrArg F h
  dsimp only [F] at hF
  rw [stoneCechExtend_stoneCechUnit, stoneCechExtend_stoneCechUnit] at hF
  have hl : l₂ = l₁ := by simpa [φ] using hF
  exact hl.symm

private lemma isOpen_singleton_stoneCechUnit {Λ : Type u} [TopologicalSpace Λ]
    [DiscreteTopology Λ] (l : Λ) :
    IsOpen ({stoneCechUnit l} : Set (StoneCech Λ)) := by
  classical
  let φ : Λ → Bool := fun j ↦ decide (j = l)
  let F : StoneCech Λ → Bool := stoneCechExtend (continuous_of_discreteTopology (f := φ))
  have hpre : F ⁻¹' {true} = {stoneCechUnit l} := by
    ext w
    constructor
    · intro hw
      by_contra hne
      let U : Set (StoneCech Λ) := (F ⁻¹' {true}) ∩ ({stoneCechUnit l}ᶜ)
      have hU_open : IsOpen U :=
        ((isOpen_discrete _).preimage (continuous_stoneCechExtend _)).inter
          isOpen_compl_singleton
      have hU_ne : U.Nonempty := ⟨w, hw, hne⟩
      obtain ⟨j, hj⟩ := denseRange_stoneCechUnit.exists_mem_open hU_open hU_ne
      have hjt : F (stoneCechUnit j) = true := hj.1
      dsimp only [F] at hjt
      rw [stoneCechExtend_stoneCechUnit] at hjt
      have hjl : j = l := by simpa [φ] using hjt
      exact hj.2 (by simp [hjl])
    · rintro rfl
      change stoneCechExtend (continuous_of_discreteTopology (f := φ)) (stoneCechUnit l) = true
      rw [stoneCechExtend_stoneCechUnit]
      simp [φ]
  rw [← hpre]
  exact (isOpen_discrete _).preimage (continuous_stoneCechExtend _)

private lemma exists_perm_and_weighted_of_preservesNormParallelBothWays {𝕜 : Type*} {Λ : Type u}
    [RCLike 𝕜] [Infinite Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
    (hHyp : _root_.ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis.{u, u} 𝕜)
    (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞)
    (hT : NormedSpace.PreservesNormParallelBothWays T.toLinearMap) :
    ∃ (γ : ℝ) (μ : Λ → 𝕜) (τ : Equiv.Perm Λ),
      0 < γ ∧ (∀ l : Λ, ‖μ l‖ = 1) ∧
        ∀ (x : lp (fun _ : Λ ↦ 𝕜) ∞) (l : Λ),
          T x l = ((γ : ℝ) : 𝕜) * μ l * x (τ l) := by
  let Φ := topLinearIsometryEquivContinuousMapStoneCech 𝕜 Λ
  let T_C : C(StoneCech Λ, 𝕜) ≃ₗ[𝕜] C(StoneCech Λ, 𝕜) :=
    Φ.toLinearEquiv.symm.trans (T.trans Φ.toLinearEquiv)
  have hT_C : NormedSpace.PreservesNormParallelBothWays T_C.toLinearMap := by
    intro F G
    have hL : NormedSpace.IsNormParallel 𝕜 (T_C.toLinearMap F) (T_C.toLinearMap G) ↔
        NormedSpace.IsNormParallel 𝕜 (T (Φ.symm F)) (T (Φ.symm G)) :=
      NormedSpace.isNormParallel_iff_of_linearIsometry Φ.toLinearIsometry _ _
    have hR : NormedSpace.IsNormParallel 𝕜 (Φ.symm F) (Φ.symm G) ↔
        NormedSpace.IsNormParallel 𝕜 F G :=
      NormedSpace.isNormParallel_iff_of_linearIsometry Φ.symm.toLinearIsometry F G
    exact hL.trans ((hT (Φ.symm F) (Φ.symm G)).trans hR)
  have hinj : Function.Injective (stoneCechUnit : Λ → StoneCech Λ) :=
    stoneCechUnit_injective_of_discrete
  have hcard : (3 : Cardinal.{u}) ≤ Cardinal.mk (StoneCech Λ) :=
    (Cardinal.natCast_lt_aleph0 (n := 3)).le.trans
      ((Cardinal.aleph0_le_mk Λ).trans (Cardinal.mk_le_of_injective hinj))
  obtain ⟨γ, σ, u, hγ, hu, hrepr⟩ :=
    ContinuousMap.exists_pos_homeomorph_unimodular_of_preservesNormParallelBothWays
      hHyp hcard hcard T_C hT_C
  have hfwd (l : Λ) : ∃ j : Λ, σ (stoneCechUnit l) = stoneCechUnit j := by
    have hopen : IsOpen (σ.symm ⁻¹' {stoneCechUnit l}) :=
      (isOpen_singleton_stoneCechUnit l).preimage σ.symm.continuous
    have hne : (σ.symm ⁻¹' {stoneCechUnit l}).Nonempty :=
      ⟨σ (stoneCechUnit l), by simp⟩
    obtain ⟨j, hj⟩ := denseRange_stoneCechUnit.exists_mem_open hopen hne
    refine ⟨j, ?_⟩
    have hj' : σ.symm (stoneCechUnit j) = stoneCechUnit l := hj
    calc
      σ (stoneCechUnit l) = σ (σ.symm (stoneCechUnit j)) := by rw [hj']
      _ = stoneCechUnit j := σ.apply_symm_apply _
  have hbwd (j : Λ) : ∃ l : Λ, σ.symm (stoneCechUnit j) = stoneCechUnit l := by
    have hopen : IsOpen (σ ⁻¹' {stoneCechUnit j}) :=
      (isOpen_singleton_stoneCechUnit j).preimage σ.continuous
    have hne : (σ ⁻¹' {stoneCechUnit j}).Nonempty :=
      ⟨σ.symm (stoneCechUnit j), by simp⟩
    obtain ⟨l, hl⟩ := denseRange_stoneCechUnit.exists_mem_open hopen hne
    refine ⟨l, ?_⟩
    have hl' : σ (stoneCechUnit l) = stoneCechUnit j := hl
    calc
      σ.symm (stoneCechUnit j) = σ.symm (σ (stoneCechUnit l)) := by rw [hl']
      _ = stoneCechUnit l := σ.symm_apply_apply _
  let τ : Equiv.Perm Λ :=
    { toFun := fun l ↦ (hfwd l).choose
      invFun := fun j ↦ (hbwd j).choose
      left_inv := fun l ↦ hinj <| by
        rw [← (hbwd (hfwd l).choose).choose_spec, ← (hfwd l).choose_spec, σ.symm_apply_apply]
      right_inv := fun j ↦ hinj <| by
        rw [← (hfwd (hbwd j).choose).choose_spec, ← (hbwd j).choose_spec, σ.apply_symm_apply] }
  have hτ (l : Λ) : σ (stoneCechUnit l) = stoneCechUnit (τ l) := (hfwd l).choose_spec
  refine ⟨γ, fun l ↦ u (stoneCechUnit l), τ, hγ, fun l ↦ hu (stoneCechUnit l), fun x l ↦ ?_⟩
  have hx : T x = Φ.symm (T_C (Φ x)) := by
    change T x = Φ.symm (Φ (T (Φ.symm (Φ x))))
    simp
  rw [hx, topLinearIsometryEquivContinuousMapStoneCech_symm_apply, hrepr (Φ x) (stoneCechUnit l),
    hτ l, topLinearIsometryEquivContinuousMapStoneCech_apply_unit]

/-- **Corollary 3.6**: for an infinite index set `Λ` and a bijective
`𝕜`-linear map `T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞`, assuming
`ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis`, the following are equivalent:
(a) `T` preserves TEA pairs in both directions;
(b) `T` preserves norm-parallel pairs in both directions;
(c) `T` is a positive scalar multiple of a surjective linear isometry;
(d) `T` is a positive scalar multiple of a generalized permutation operator. -/
theorem preservesTEAPairsBothWays_top_tfae {𝕜 : Type*} {Λ : Type u} [RCLike 𝕜] [Infinite Λ]
    (hHyp : _root_.ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis.{u, u} 𝕜)
    (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞) :
    List.TFAE [
      NormedSpace.PreservesTEAPairsBothWays T.toLinearMap,
      NormedSpace.PreservesNormParallelBothWays T.toLinearMap,
      ∃ (γ : ℝ) (S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
        0 < γ ∧ T.toLinearMap = ((γ : ℝ) : 𝕜) • S.toLinearMap,
      ∃ (γ : ℝ) (μ : Λ → 𝕜) (τ : Equiv.Perm Λ),
        0 < γ ∧ (∀ l : Λ, ‖μ l‖ = 1) ∧
          ∀ (x : lp (fun _ : Λ ↦ 𝕜) ∞) (l : Λ),
            T x l = ((γ : ℝ) : 𝕜) * μ l * x (τ l)
    ] := by
  tfae_have 1 → 2 := fun h ↦ h.preservesNormParallelBothWays
  tfae_have 2 → 4 := fun h ↦
    let _ : TopologicalSpace Λ := ⊥
    let _ : DiscreteTopology Λ := ⟨rfl⟩
    exists_perm_and_weighted_of_preservesNormParallelBothWays hHyp T h
  tfae_have 4 → 3 := by
    rintro ⟨γ, μ, τ, hγ, hμ, hT⟩
    let S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞ :=
      genPermLinearIsometryEquiv ∞ (fun j ↦ μ (τ.symm j)) (fun j ↦ hμ (τ.symm j)) τ.symm
    refine ⟨γ, S, hγ, ?_⟩
    ext x l
    change T x l = ((γ : ℝ) : 𝕜) * S x l
    rw [genPermLinearIsometryEquiv_apply, Equiv.symm_symm, Equiv.symm_apply_apply, hT x l,
      mul_assoc]
  tfae_have 3 → 1 := by
    rintro ⟨γ, S, hγ, hTeq⟩
    refine NormedSpace.preservesTEAPairsBothWays_of_smul_isometry hγ fun x ↦ ?_
    rw [hTeq, LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hγ]
    exact congrArg (γ * ·) (S.norm_map x)
  tfae_finish

end Corollary36

end lp

/-! ### Problem 3.7: One-Sided Preserver Conjecture Bridges -/

namespace ZeroAtInftyContinuousMap

section Problem37

universe u

private lemma one_lt_rank_range_iff_exists_linearIndependent_two
    {𝕜 : Type*} {Λ : Type u} [RCLike 𝕜] [TopologicalSpace Λ]
    (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) :
    (1 : Cardinal) < Module.rank 𝕜 (LinearMap.range T) ↔
      ∃ f g : C₀(Λ, 𝕜), ∀ a b : 𝕜, a • T f + b • T g = 0 → a = 0 ∧ b = 0 := by
  constructor
  · intro hrank
    have hnot : ¬ Module.rank 𝕜 (LinearMap.range T) ≤ 1 := not_le.mpr hrank
    rw [rank_le_one_iff] at hnot
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot (0 : LinearMap.range T)
    obtain ⟨f, hf⟩ := w.2
    have hTf : T f ≠ 0 := fun h0 ↦ hw 0 (Subtype.ext (by simp [← hf, h0]))
    obtain ⟨v, hv⟩ := hnot ⟨T f, LinearMap.mem_range_self T f⟩
    obtain ⟨g, hg⟩ := v.2
    refine ⟨f, g, fun a b hab ↦ ?_⟩
    have hb : b = 0 := by
      by_contra hb0
      apply hv (-b⁻¹ * a)
      ext x
      have hab' := congrArg (fun z : C₀(Λ, 𝕜) ↦ b⁻¹ • z) hab
      rw [smul_zero, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul] at hab'
      have hTg : T g = (-b⁻¹ * a) • T f := by
        rw [neg_mul, neg_smul, eq_neg_iff_add_eq_zero, add_comm]
        exact hab'
      have := congrArg (fun z : C₀(Λ, 𝕜) ↦ z x) (hTg.symm.trans hg)
      simpa using this
    subst hb
    rw [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hTf, rfl⟩
  · rintro ⟨f, g, hfg⟩
    refine lt_of_not_ge fun hle ↦ ?_
    obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hle
    obtain ⟨r₁, hr₁⟩ := hv₀ ⟨T f, LinearMap.mem_range_self T f⟩
    obtain ⟨r₂, hr₂⟩ := hv₀ ⟨T g, LinearMap.mem_range_self T g⟩
    have hf : r₁ • (v₀ : C₀(Λ, 𝕜)) = T f := congrArg Subtype.val hr₁
    have hg : r₂ • (v₀ : C₀(Λ, 𝕜)) = T g := congrArg Subtype.val hr₂
    have hcomb : r₂ • T f + (-r₁) • T g = 0 := by
      rw [← hf, ← hg, smul_smul, smul_smul, ← add_smul]
      simp [mul_comm]
    obtain ⟨hr₂0, hnr₁0⟩ := hfg r₂ (-r₁) hcomb
    have hr₁0 : r₁ = 0 := neg_eq_zero.mp hnr₁0
    have hTf0 : T f = 0 := by rw [← hf, hr₁0, zero_smul]
    have h10 := (hfg 1 0 (by simp [hTf0])).1
    exact one_ne_zero h10

/-- **Problem 3.7 (`\label{problems}`, TEA bridge)**:
`ZeroAtInftyContinuousMap.OneSidedTEAPreserverIsometryConjecture` is equivalent to the assertion
that every nonzero `𝕜`-linear endomorphism of `C₀(Λ, 𝕜)` (`Λ` infinite discrete) satisfying
`NormedSpace.PreservesTEAPairs T` is a positive scalar multiple of a linear isometry. -/
theorem oneSidedTEAPreserverIsometryConjecture_iff_preservesTEAPairs
    {𝕜 : Type*} [RCLike 𝕜] :
    _root_.ZeroAtInftyContinuousMap.OneSidedTEAPreserverIsometryConjecture.{u} 𝕜 ↔
      ∀ (Λ : Type u) [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
        (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)),
        T ≠ 0 →
        NormedSpace.PreservesTEAPairs T →
        ∃ (γ : ℝ) (S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)),
          0 < γ ∧ T = ((γ : ℝ) : 𝕜) • S.toLinearMap := by
  rw [_root_.ZeroAtInftyContinuousMap.oneSidedTEAPreserverIsometryConjecture_iff]
  rfl

/-- **Problem 3.7 (`\label{problems}`, norm-parallel bridge)**:
`ZeroAtInftyContinuousMap.OneSidedNormParallelIsometryConjecture` is equivalent to the assertion
that every `𝕜`-linear endomorphism of `C₀(Λ, 𝕜)` (`Λ` infinite discrete) with
`1 < Module.rank 𝕜 (LinearMap.range T)` satisfying `NormedSpace.PreservesNormParallel T` is a
positive scalar multiple of a linear isometry. -/
theorem oneSidedNormParallelIsometryConjecture_iff_preservesNormParallel
    {𝕜 : Type*} [RCLike 𝕜] :
    _root_.ZeroAtInftyContinuousMap.OneSidedNormParallelIsometryConjecture.{u} 𝕜 ↔
      ∀ (Λ : Type u) [TopologicalSpace Λ] [DiscreteTopology Λ] [Infinite Λ]
        (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)),
        (1 : Cardinal) < Module.rank 𝕜 (LinearMap.range T) →
        NormedSpace.PreservesNormParallel T →
        ∃ (γ : ℝ) (S : C₀(Λ, 𝕜) →ₗᵢ[𝕜] C₀(Λ, 𝕜)),
          0 < γ ∧ T = ((γ : ℝ) : 𝕜) • S.toLinearMap := by
  rw [_root_.ZeroAtInftyContinuousMap.oneSidedNormParallelIsometryConjecture_iff]
  refine forall₅_congr fun Λ _ _ _ T ↦ ?_
  exact imp_congr_left (one_lt_rank_range_iff_exists_linearIndependent_two T).symm

end Problem37

end ZeroAtInftyContinuousMap

namespace lp

section Problem37Top

universe u

/-- **Problem 3.7 (`\label{problems}`, `ℓ_∞` TEA bridge)**:
`lp.OneSidedBijectiveTEAPreserverIsometryConjecture` is equivalent to the assertion that every
bijective `𝕜`-linear endomorphism of `lp (fun _ : Λ ↦ 𝕜) ∞` (`Λ` infinite) satisfying
`NormedSpace.PreservesTEAPairs` is a positive scalar multiple of a surjective linear isometry. -/
theorem oneSidedBijectiveTEAPreserverIsometryConjecture_iff_preservesTEAPairs
    {𝕜 : Type*} [RCLike 𝕜] :
    _root_.lp.OneSidedBijectiveTEAPreserverIsometryConjecture.{u} 𝕜 ↔
      ∀ (Λ : Type u) [Infinite Λ]
        (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
        NormedSpace.PreservesTEAPairs T.toLinearMap →
        ∃ (γ : ℝ) (S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
          0 < γ ∧ T.toLinearMap = ((γ : ℝ) : 𝕜) • S.toLinearMap := by
  rw [_root_.lp.oneSidedBijectiveTEAPreserverIsometryConjecture_iff]
  rfl

/-- **Problem 3.7 (`\label{problems}`, `ℓ_∞` norm-parallel bridge)**:
`lp.OneSidedBijectiveNormParallelIsometryConjecture` is equivalent to the assertion that every
bijective `𝕜`-linear endomorphism of `lp (fun _ : Λ ↦ 𝕜) ∞` (`Λ` infinite) satisfying
`NormedSpace.PreservesNormParallel` is a positive scalar multiple of a surjective linear
isometry. -/
theorem oneSidedBijectiveNormParallelIsometryConjecture_iff_preservesNormParallel
    {𝕜 : Type*} [RCLike 𝕜] :
    _root_.lp.OneSidedBijectiveNormParallelIsometryConjecture.{u} 𝕜 ↔
      ∀ (Λ : Type u) [Infinite Λ]
        (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
        NormedSpace.PreservesNormParallel T.toLinearMap →
        ∃ (γ : ℝ) (S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
          0 < γ ∧ T.toLinearMap = ((γ : ℝ) : 𝕜) • S.toLinearMap := by
  rw [_root_.lp.oneSidedBijectiveNormParallelIsometryConjecture_iff]
  rfl

/-- Combining **Problem 3.7** with **Corollary 3.6**: under
`lp.OneSidedBijectiveNormParallelIsometryConjecture` and
`ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis`, any bijective one-sided norm-parallel
preserver on `lp (fun _ : Λ ↦ 𝕜) ∞` (`Λ` infinite) is a positive scalar multiple of a generalized
permutation operator. -/
theorem exists_genPerm_of_oneSidedBijectiveNormParallelIsometryConjecture
    {𝕜 : Type*} {Λ : Type u} [RCLike 𝕜] [Infinite Λ]
    (hConj : _root_.lp.OneSidedBijectiveNormParallelIsometryConjecture.{u} 𝕜)
    (hHyp : _root_.ContinuousMap.TwoSidedNormParallelWeightedCompHypothesis.{u, u} 𝕜)
    (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞)
    (hT : NormedSpace.PreservesNormParallel T.toLinearMap) :
    ∃ (γ : ℝ) (μ : Λ → 𝕜) (τ : Equiv.Perm Λ),
      0 < γ ∧ (∀ l : Λ, ‖μ l‖ = 1) ∧
        ∀ (x : lp (fun _ : Λ ↦ 𝕜) ∞) (l : Λ),
          T x l = ((γ : ℝ) : 𝕜) * μ l * x (τ l) := by
  have hIso :=
    (oneSidedBijectiveNormParallelIsometryConjecture_iff_preservesNormParallel.mp hConj) Λ T hT
  have htfae := preservesTEAPairsBothWays_top_tfae hHyp T
  exact (htfae.out 3 4).mp hIso

end Problem37Top

end lp

end Papers.arxiv_2407_19276
