/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhou, Kangkang Deng, Hongxia Wang,
   Zheng Peng, "Inexact Riemannian Gradient Descent Method for Nonconvex Optimization",
   arXiv:2409.11181, https://arxiv.org/abs/2409.11181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_11181/README.md.
-/

public import Papers.arxiv_2409_11181.Prelims

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Assumptions, Algorithms, and Helper API for Inexact Riemannian Gradient Descent

This module defines the standing assumptions, algorithmic iteration predicates, and analytical
helpers used throughout the convergence analysis of Inexact Riemannian Gradient Descent (`IRGD`
and `IRGDr`) and its applications (`RSAM` and `REG`):

1. **Smoothness and Lipschitz gradient assumptions**:
   `HasRetractionDescent` ($L$-retraction smoothness) and `HasRetractionLipschitzGrad`
   (individual retraction Lipschitz continuity of the Riemannian gradient, together with its
   isometric equivalence between forward and inverse/adjoint-inverse vector transports).
2. **Algorithmic sequence predicates**:
   `IsIRGDSeq` (unnormalized error `‖g_k - grad f(x_k)‖ ≤ ε_k` with `ε_k > 0, t_k > 0`) and
   `IsIRGDrSeq` (normalized relative error `‖g_k - grad f(x_k)‖ ≤ ν ‖grad f(x_k)‖` with `ν ≥ 0`).
3. **Desingularizing function quasi-additivity and power profiles**:
   `HasQuasiAdditiveDesingularizer` (`C / φ'(x + y) ≤ 1 / φ'(x) + 1 / φ'(y)`), bridged to
   `VariationalAnalysis.IsQuasiAdditiveDesingularizingOn` and verified for both
   `TauCeti.lojasiewiczProfile` and the power family `t ↦ (C / θ) * t ^ θ` (`θ ∈ (0, 1]`).
4. **Tail sums and analytic guards**:
   `tailSum` (`∑' i, u (k + i)`) with monotonicity, positivity, telescoping, and `→ 0` API;
   `eventually_le_of_limsup_lt` (guarded by `IsBoundedUnder (· ≤ ·)`) and
   `tendsto_nhds_of_cauchySeq_of_mapClusterPt`.

## Main declarations

* `Papers.arxiv_2409_11181.HasRetractionDescent`,
  `Papers.arxiv_2409_11181.HasRetractionLipschitzGrad`,
  `Papers.arxiv_2409_11181.HasRetractionLipschitzGrad.norm_symm_sub_le`,
  `Papers.arxiv_2409_11181.hasRetractionLipschitzGrad_iff_symm`.
* `Papers.arxiv_2409_11181.IsIRGDSeq`, `Papers.arxiv_2409_11181.IsIRGDrSeq`.
* `Papers.arxiv_2409_11181.HasQuasiAdditiveDesingularizer`,
  `Papers.arxiv_2409_11181.isQuasiAdditiveDesingularizingOn_iff_hasQuasiAdditiveDesingularizer`,
  `Papers.arxiv_2409_11181.isDesingularizingOn_power`,
  `Papers.arxiv_2409_11181.hasQuasiAdditiveDesingularizer_power`.
* `Papers.arxiv_2409_11181.tailSum`, `Papers.arxiv_2409_11181.eventually_le_of_limsup_lt`,
  `Papers.arxiv_2409_11181.tendsto_nhds_of_cauchySeq_of_mapClusterPt`.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2409.11181`):
* Section 3.1: Algorithm `\ref{Alg-RGD}` (`IsIRGDSeq`), Assumption
  `\ref{descent condition}` (`HasRetractionDescent`), Assumption `\ref{Lips def}`
  (`HasRetractionLipschitzGrad`), and Assumption `\ref{assu desi}`
  (`HasQuasiAdditiveDesingularizer`).
* Section 3.2: Algorithm `\ref{Alg-RGDr}` (`IsIRGDrSeq`).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold VariationalAnalysis
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2409_11181

/-! ### 1. Retraction smoothness and individual Lipschitz gradient -/

section SmoothnessAssumptions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **`L`-Retraction smoothness**: `0 < L` and for every `x : M` and `η : T_x M`,
`f (R x η) ≤ f x + ⟪grad f x, η⟫ + (L / 2) * ‖η‖ ^ 2`. -/
def HasRetractionDescent (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M) (L : ℝ) : Prop :=
  0 < L ∧ ∀ (x : M) (η : TangentSpace I x),
    f (R x η) ≤ f x + inner ℝ (mgradient I f x) η + (L / 2) * ‖η‖ ^ 2

/-- Definitional unfolding of `HasRetractionDescent`. -/
theorem hasRetractionDescent_def (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M) (L : ℝ) :
    HasRetractionDescent I f R L =
      (0 < L ∧ ∀ (x : M) (η : TangentSpace I x),
        f (R x η) ≤ f x + inner ℝ (mgradient I f x) η + (L / 2) * ‖η‖ ^ 2) := rfl

/-- Characterization of `HasRetractionDescent`. -/
@[simp, grind =]
theorem hasRetractionDescent_iff {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ} :
    HasRetractionDescent I f R L ↔
      0 < L ∧ ∀ (x : M) (η : TangentSpace I x),
        f (R x η) ≤ f x + inner ℝ (mgradient I f x) η + (L / 2) * ‖η‖ ^ 2 := Iff.rfl

/-- **Individual retraction Lipschitzness** of `grad f` with constant `L > 0` along `(R, T)`:
`‖grad f (R x η) - T x η (grad f x)‖ ≤ L * ‖η‖` for every `x : M` and `η : T_x M`. For an
isometric vector transport `T`, `T = T^{-\sharp}` and this is equivalent to the inverse-transport
form `‖(T x η)⁻¹ (grad f (R x η)) - grad f x‖ ≤ L * ‖η‖`. -/
def HasRetractionLipschitzGrad (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    (T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η))
    (L : ℝ) : Prop :=
  0 < L ∧ ∀ (x : M) (η : TangentSpace I x),
    ‖mgradient I f (R x η) - T x η (mgradient I f x)‖ ≤ L * ‖η‖

/-- Definitional unfolding of `HasRetractionLipschitzGrad`. -/
theorem hasRetractionLipschitzGrad_def (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    (T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η))
    (L : ℝ) :
    HasRetractionLipschitzGrad I f R T L =
      (0 < L ∧ ∀ (x : M) (η : TangentSpace I x),
        ‖mgradient I f (R x η) - T x η (mgradient I f x)‖ ≤ L * ‖η‖) := rfl

/-- Characterization of `HasRetractionLipschitzGrad`. -/
@[simp, grind =]
theorem hasRetractionLipschitzGrad_iff {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    {L : ℝ} :
    HasRetractionLipschitzGrad I f R T L ↔
      0 < L ∧ ∀ (x : M) (η : TangentSpace I x),
        ‖mgradient I f (R x η) - T x η (mgradient I f x)‖ ≤ L * ‖η‖ := Iff.rfl

variable {I}

/-- Positivity of the smoothness constant `L` in `HasRetractionDescent`. -/
theorem HasRetractionDescent.L_pos {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ}
    (h : HasRetractionDescent I f R L) : 0 < L := h.1

/-- Pointwise quadratic descent upper bound from `HasRetractionDescent`. -/
theorem HasRetractionDescent.descent_le {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {L : ℝ} (h : HasRetractionDescent I f R L) (x : M) (η : TangentSpace I x) :
    f (R x η) ≤ f x + inner ℝ (mgradient I f x) η + (L / 2) * ‖η‖ ^ 2 := h.2 x η

/-- Monotonicity of `HasRetractionDescent` in `L`. -/
theorem HasRetractionDescent.mono {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L L' : ℝ}
    (h : HasRetractionDescent I f R L) (hLL' : L ≤ L') :
    HasRetractionDescent I f R L' :=
  ⟨h.1.trans_le hLL', fun x η ↦
    (h.2 x η).trans (by
      gcongr)⟩

/-- Positivity of the Lipschitz constant `L` in `HasRetractionLipschitzGrad`. -/
theorem HasRetractionLipschitzGrad.L_pos {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    {L : ℝ} (h : HasRetractionLipschitzGrad I f R T L) : 0 < L := h.1

/-- Pointwise gradient Lipschitz estimate from `HasRetractionLipschitzGrad`. -/
theorem HasRetractionLipschitzGrad.norm_sub_le {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    {L : ℝ} (h : HasRetractionLipschitzGrad I f R T L) (x : M) (η : TangentSpace I x) :
    ‖mgradient I f (R x η) - T x η (mgradient I f x)‖ ≤ L * ‖η‖ := h.2 x η

/-- Monotonicity of `HasRetractionLipschitzGrad` in `L`. -/
theorem HasRetractionLipschitzGrad.mono {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    {L L' : ℝ} (h : HasRetractionLipschitzGrad I f R T L) (hLL' : L ≤ L') :
    HasRetractionLipschitzGrad I f R T L' :=
  ⟨h.1.trans_le hLL', fun x η ↦ (h.2 x η).trans (by gcongr)⟩

end SmoothnessAssumptions

section IsometricLipschitzEquiv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Inverse-transport Lipschitz bound `‖(T x η)⁻¹ (grad f (R x η)) - grad f x‖ ≤ L * ‖η‖` for an
isometric vector transport `T`. -/
theorem HasRetractionLipschitzGrad.norm_symm_sub_le
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    {L : ℝ} (hL : HasRetractionLipschitzGrad I f R T L)
    (hT : IsIsometricVectorTransport I M R T) (x : M) (η : TangentSpace I x) :
    ‖(hT.linearIsometryEquiv x η).symm (mgradient I f (R x η)) - mgradient I f x‖ ≤ L * ‖η‖ := by
  let P := hT.linearIsometryEquiv x η
  have hnorm : ‖P.symm (mgradient I f (R x η)) - mgradient I f x‖ =
      ‖mgradient I f (R x η) - T x η (mgradient I f x)‖ := by
    calc ‖P.symm (mgradient I f (R x η)) - mgradient I f x‖
        = ‖P (P.symm (mgradient I f (R x η)) - mgradient I f x)‖ := (P.norm_map _).symm
      _ = ‖mgradient I f (R x η) - T x η (mgradient I f x)‖ := by
          rw [map_sub, P.apply_symm_apply, hT.linearIsometryEquiv_apply]
  rw [hnorm]
  exact hL.norm_sub_le x η

/-- Equivalence between forward (`T^{-\sharp} = T`) and inverse (`T_y^x = T⁻¹`) forms of
`HasRetractionLipschitzGrad` for any isometric vector transport `T`. -/
theorem hasRetractionLipschitzGrad_iff_symm
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    {L : ℝ} (hT : IsIsometricVectorTransport I M R T) :
    HasRetractionLipschitzGrad I f R T L ↔
      0 < L ∧ ∀ (x : M) (η : TangentSpace I x),
        ‖(hT.linearIsometryEquiv x η).symm (mgradient I f (R x η)) - mgradient I f x‖ ≤
          L * ‖η‖ := by
  refine ⟨fun h ↦ ⟨h.1, fun x η ↦ h.norm_symm_sub_le hT x η⟩, fun h ↦ ⟨h.1, fun x η ↦ ?_⟩⟩
  let P := hT.linearIsometryEquiv x η
  have hnorm : ‖mgradient I f (R x η) - T x η (mgradient I f x)‖ =
      ‖P.symm (mgradient I f (R x η)) - mgradient I f x‖ := by
    calc ‖mgradient I f (R x η) - T x η (mgradient I f x)‖
        = ‖P (P.symm (mgradient I f (R x η)) - mgradient I f x)‖ := by
          rw [map_sub, P.apply_symm_apply, hT.linearIsometryEquiv_apply]
      _ = ‖P.symm (mgradient I f (R x η)) - mgradient I f x‖ := P.norm_map _
  rw [hnorm]
  exact h.2 x η

end IsometricLipschitzEquiv

/-! ### 2. Algorithmic iteration predicates (`IRGD` and `IRGDr`) -/

section Algorithms

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **IRGD iteration sequence** (unnormalized error): positive tolerances `ε_k > 0`, positive
stepsizes `t_k > 0`, retraction update `x_{k+1} = R_{x_k}(-t_k g_k)`, and absolute gradient
approximation bound `‖g_k - grad f(x_k)‖ ≤ ε_k`. -/
def IsIRGDSeq (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    (x : ℕ → M) (g : ∀ k, TangentSpace I (x k)) (t ε : ℕ → ℝ) : Prop :=
  (∀ k, 0 < ε k) ∧ (∀ k, 0 < t k) ∧
  (∀ k, x (k + 1) = R (x k) (-t k • g k)) ∧
  ∀ k, ‖g k - mgradient I f (x k)‖ ≤ ε k

/-- Definitional unfolding of `IsIRGDSeq`. -/
theorem isIRGDSeq_def (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    (x : ℕ → M) (g : ∀ k, TangentSpace I (x k)) (t ε : ℕ → ℝ) :
    IsIRGDSeq I f R x g t ε =
      ((∀ k, 0 < ε k) ∧ (∀ k, 0 < t k) ∧
      (∀ k, x (k + 1) = R (x k) (-t k • g k)) ∧
      ∀ k, ‖g k - mgradient I f (x k)‖ ≤ ε k) := rfl

/-- Characterization of `IsIRGDSeq`. -/
@[simp, grind =]
theorem isIRGDSeq_iff {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ} :
    IsIRGDSeq I f R x g t ε ↔
      (∀ k, 0 < ε k) ∧ (∀ k, 0 < t k) ∧
      (∀ k, x (k + 1) = R (x k) (-t k • g k)) ∧
      ∀ k, ‖g k - mgradient I f (x k)‖ ≤ ε k := Iff.rfl

/-- **IRGDr iteration sequence** (normalized relative error): `0 ≤ ν`, `0 ≤ t_k`, retraction
update `x_{k+1} = R_{x_k}(-t_k g_k)`, and relative gradient error bound
`‖g_k - grad f(x_k)‖ ≤ ν * ‖grad f(x_k)‖`. -/
def IsIRGDrSeq (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    (x : ℕ → M) (g : ∀ k, TangentSpace I (x k)) (t : ℕ → ℝ) (ν : ℝ) : Prop :=
  0 ≤ ν ∧ (∀ k, 0 ≤ t k) ∧
  (∀ k, x (k + 1) = R (x k) (-t k • g k)) ∧
  ∀ k, ‖g k - mgradient I f (x k)‖ ≤ ν * ‖mgradient I f (x k)‖

/-- Definitional unfolding of `IsIRGDrSeq`. -/
theorem isIRGDrSeq_def (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    (x : ℕ → M) (g : ∀ k, TangentSpace I (x k)) (t : ℕ → ℝ) (ν : ℝ) :
    IsIRGDrSeq I f R x g t ν =
      (0 ≤ ν ∧ (∀ k, 0 ≤ t k) ∧
      (∀ k, x (k + 1) = R (x k) (-t k • g k)) ∧
      ∀ k, ‖g k - mgradient I f (x k)‖ ≤ ν * ‖mgradient I f (x k)‖) := rfl

/-- Characterization of `IsIRGDrSeq`. -/
@[simp, grind =]
theorem isIRGDrSeq_iff {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {ν : ℝ} :
    IsIRGDrSeq I f R x g t ν ↔
      0 ≤ ν ∧ (∀ k, 0 ≤ t k) ∧
      (∀ k, x (k + 1) = R (x k) (-t k • g k)) ∧
      ∀ k, ‖g k - mgradient I f (x k)‖ ≤ ν * ‖mgradient I f (x k)‖ := Iff.rfl

variable {I}

/-- Positivity of error tolerances in `IsIRGDSeq`. -/
theorem IsIRGDSeq.ε_pos {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ}
    (h : IsIRGDSeq I f R x g t ε) (k : ℕ) : 0 < ε k := h.1 k

/-- Positivity of stepsizes in `IsIRGDSeq`. -/
theorem IsIRGDSeq.t_pos {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ}
    (h : IsIRGDSeq I f R x g t ε) (k : ℕ) : 0 < t k := h.2.1 k

/-- Retraction update equation in `IsIRGDSeq`. -/
theorem IsIRGDSeq.step_eq {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ}
    (h : IsIRGDSeq I f R x g t ε) (k : ℕ) : x (k + 1) = R (x k) (-t k • g k) := h.2.2.1 k

/-- Absolute gradient error bound in `IsIRGDSeq`. -/
theorem IsIRGDSeq.error_le {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ}
    (h : IsIRGDSeq I f R x g t ε) (k : ℕ) : ‖g k - mgradient I f (x k)‖ ≤ ε k := h.2.2.2 k

/-- Nonnegativity of `ν` in `IsIRGDrSeq`. -/
theorem IsIRGDrSeq.ν_nonneg {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {ν : ℝ}
    (h : IsIRGDrSeq I f R x g t ν) : 0 ≤ ν := h.1

/-- Nonnegativity of stepsizes in `IsIRGDrSeq`. -/
theorem IsIRGDrSeq.t_nonneg {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {ν : ℝ}
    (h : IsIRGDrSeq I f R x g t ν) (k : ℕ) : 0 ≤ t k := h.2.1 k

/-- Retraction update equation in `IsIRGDrSeq`. -/
theorem IsIRGDrSeq.step_eq {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {ν : ℝ}
    (h : IsIRGDrSeq I f R x g t ν) (k : ℕ) : x (k + 1) = R (x k) (-t k • g k) := h.2.2.1 k

/-- Relative gradient error bound in `IsIRGDrSeq`. -/
theorem IsIRGDrSeq.error_le {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t : ℕ → ℝ} {ν : ℝ}
    (h : IsIRGDrSeq I f R x g t ν) (k : ℕ) :
    ‖g k - mgradient I f (x k)‖ ≤ ν * ‖mgradient I f (x k)‖ := h.2.2.2 k

end Algorithms

/-! ### 3. Quasi-additive desingularizers and power KL profiles -/

section QuasiAdditiveDesingularizers

/-- Reciprocal-derivative quasi-additivity assumption for a desingularizing function `φ` on
`(0, δ)`: there exists `C > 0` such that `C * (φ' (x + y))⁻¹ ≤ (φ' x)⁻¹ + (φ' y)⁻¹` whenever
`x, y ∈ (0, δ)` and `x + y < δ`. -/
def HasQuasiAdditiveDesingularizer (δ C : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < C ∧ ∀ x ∈ Ioo (0 : ℝ) δ, ∀ y ∈ Ioo (0 : ℝ) δ, x + y < δ →
    C * (deriv φ (x + y))⁻¹ ≤ (deriv φ x)⁻¹ + (deriv φ y)⁻¹

/-- Definitional unfolding of `HasQuasiAdditiveDesingularizer`. -/
theorem hasQuasiAdditiveDesingularizer_def (δ C : ℝ) (φ : ℝ → ℝ) :
    HasQuasiAdditiveDesingularizer δ C φ =
      (0 < C ∧ ∀ x ∈ Ioo (0 : ℝ) δ, ∀ y ∈ Ioo (0 : ℝ) δ, x + y < δ →
        C * (deriv φ (x + y))⁻¹ ≤ (deriv φ x)⁻¹ + (deriv φ y)⁻¹) := rfl

/-- Characterization of `HasQuasiAdditiveDesingularizer`. -/
@[simp, grind =]
theorem hasQuasiAdditiveDesingularizer_iff {δ C : ℝ} {φ : ℝ → ℝ} :
    HasQuasiAdditiveDesingularizer δ C φ ↔
      0 < C ∧ ∀ x ∈ Ioo (0 : ℝ) δ, ∀ y ∈ Ioo (0 : ℝ) δ, x + y < δ →
        C * (deriv φ (x + y))⁻¹ ≤ (deriv φ x)⁻¹ + (deriv φ y)⁻¹ := Iff.rfl

/-- Equivalence between `TauCeti.IsDesingularizingOn δ φ ∧ HasQuasiAdditiveDesingularizer δ C φ`
and `VariationalAnalysis.IsQuasiAdditiveDesingularizingOn δ C⁻¹ φ`. -/
theorem isQuasiAdditiveDesingularizingOn_iff_hasQuasiAdditiveDesingularizer
    {δ C : ℝ} {φ : ℝ → ℝ} :
    IsQuasiAdditiveDesingularizingOn δ C⁻¹ φ ↔
      TauCeti.IsDesingularizingOn δ φ ∧ HasQuasiAdditiveDesingularizer δ C φ := by
  rw [isQuasiAdditiveDesingularizingOn_iff, hasQuasiAdditiveDesingularizer_iff]
  constructor
  · rintro ⟨hdes, hc_pos, hadd⟩
    have hC : 0 < C := inv_pos.1 hc_pos
    refine ⟨hdes, hC, fun x hx y hy hxy ↦ ?_⟩
    have hle := hadd x hx y hy hxy
    have hmul := mul_le_mul_of_nonneg_left hle hC.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hmul
  · rintro ⟨hdes, hC, hadd⟩
    refine ⟨hdes, inv_pos.2 hC, fun x hx y hy hxy ↦ ?_⟩
    have hle := hadd x hx y hy hxy
    have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.2 hC).le
    rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hmul

/-- Every power profile `t ↦ (C / θ) * t ^ θ` with `C > 0` and `θ ∈ (0, 1]` is a concave
desingularizing function on `[0, δ)` for every `δ > 0`. -/
theorem isDesingularizingOn_power {δ C θ : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    TauCeti.IsDesingularizingOn δ (fun t ↦ (C / θ) * t ^ θ) := by
  have hθ_pos : 0 < θ := hθ.1
  have hθ_le : θ ≤ 1 := hθ.2
  have hscale_nn : 0 ≤ C / θ := div_nonneg hC.le hθ_pos.le
  refine (TauCeti.isDesingularizingOn_iff).2
    ⟨hδ, by rw [Real.zero_rpow hθ_pos.ne', mul_zero], ?_, ?_, ?_⟩
  · exact (continuousOn_const.mul (Real.continuous_rpow_const hθ_pos.le).continuousOn)
  · exact (Real.concaveOn_rpow hθ_pos.le hθ_le).smul hscale_nn |>.subset
      Ico_subset_Ici_self (convex_Ico 0 δ)
  · intro r hr
    have hdr : HasDerivAt (fun t : ℝ ↦ (C / θ) * t ^ θ)
        ((C / θ) * (θ * r ^ (θ - 1))) r :=
      (Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).const_mul (C / θ)
    have hderiv_eq : (C / θ) * (θ * r ^ (θ - 1)) = C * r ^ (θ - 1) := by
      field_simp [hθ_pos.ne']
    rw [hderiv_eq] at hdr
    exact ⟨hdr.differentiableAt, hdr.deriv.symm ▸ mul_pos hC (Real.rpow_pos_of_pos hr.1 _)⟩

/-- Derivative formula for the power desingularizing profile `t ↦ (C / θ) * t ^ θ` at `0 < r`. -/
theorem deriv_power {C θ r : ℝ} (hθ : θ ≠ 0) (hr : 0 < r) :
    deriv (fun t : ℝ ↦ (C / θ) * t ^ θ) r = C * r ^ (θ - 1) := by
  have hdr : HasDerivAt (fun t : ℝ ↦ (C / θ) * t ^ θ) ((C / θ) * (θ * r ^ (θ - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul (C / θ)
  have hderiv_eq : (C / θ) * (θ * r ^ (θ - 1)) = C * r ^ (θ - 1) := by field_simp [hθ]
  exact hdr.deriv.trans hderiv_eq

/-- Every power profile `t ↦ (C / θ) * t ^ θ` with `C > 0` and `θ ∈ (0, 1]` satisfies
`HasQuasiAdditiveDesingularizer δ 1` for every `δ > 0`. -/
theorem hasQuasiAdditiveDesingularizer_power {δ C θ : ℝ} (hC : 0 < C)
    (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    HasQuasiAdditiveDesingularizer δ 1 (fun t ↦ (C / θ) * t ^ θ) := by
  refine ⟨one_pos, fun x hx y hy _ ↦ ?_⟩
  have hx_pos : 0 < x := hx.1
  have hy_pos : 0 < y := hy.1
  have hxy_pos : 0 < x + y := add_pos hx_pos hy_pos
  have hθ_ne : θ ≠ 0 := hθ.1.ne'
  rw [one_mul, deriv_power hθ_ne hxy_pos, deriv_power hθ_ne hx_pos, deriv_power hθ_ne hy_pos]
  have hrpow_inv : ∀ {t : ℝ}, 0 < t → (C * t ^ (θ - 1))⁻¹ = C⁻¹ * t ^ (1 - θ) := fun ht ↦ by
    rw [mul_inv, ← Real.rpow_neg ht.le, neg_sub]
  rw [hrpow_inv hxy_pos, hrpow_inv hx_pos, hrpow_inv hy_pos, ← mul_add]
  have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  have h1θ_le : 1 - θ ≤ 1 := by linarith [hθ.1]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_add_le_add_rpow hx_pos.le hy_pos.le h1θ_nn h1θ_le) (inv_pos.2 hC).le

end QuasiAdditiveDesingularizers

/-! ### 4. Tail sums, guarded `limsup`, and Cauchy-cluster helpers -/

section TailAndFilterHelpers

/-- Tail sum `∑' i, u (k + i)` of a sequence `u : ℕ → ℝ` starting at index `k`. -/
def tailSum (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' i : ℕ, u (k + i)

/-- Definitional unfolding of `tailSum`. -/
theorem tailSum_def (u : ℕ → ℝ) (k : ℕ) :
    tailSum u k = ∑' i : ℕ, u (k + i) := rfl

/-- Telescoping identity `tailSum u k - tailSum u (k + 1) = u k` for summable sequences. -/
theorem tailSum_sub_succ {u : ℕ → ℝ} (hu : Summable u) (k : ℕ) :
    tailSum u k - tailSum u (k + 1) = u k := by
  have hk : Summable (fun i : ℕ ↦ u (k + i)) := by
    simpa only [add_comm k] using (summable_nat_add_iff k).2 hu
  have hsplit := hk.tsum_eq_zero_add
  simp only [add_zero] at hsplit
  have hshift : (∑' i : ℕ, u (k + (i + 1))) = tailSum u (k + 1) := by
    simp only [tailSum_def]
    congr 1
    funext i
    rw [add_assoc, add_comm 1 i]
  rw [tailSum_def, hsplit, hshift]
  ring

/-- `tailSum` equals total sum minus prefix sum for summable sequences. -/
theorem tailSum_eq_tsum_sub {u : ℕ → ℝ} (hu : Summable u) (k : ℕ) :
    tailSum u k = ∑' i, u i - ∑ i ∈ Finset.range k, u i := by
  have h := hu.sum_add_tsum_nat_add k
  simp only [tailSum_def]
  have heq : (∑' i, u (i + k)) = ∑' i, u (k + i) := by
    congr 1; funext i; rw [add_comm]
  linarith

/-- Nonnegativity of `tailSum` for nonnegative sequences. -/
theorem tailSum_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (k : ℕ) :
    0 ≤ tailSum u k :=
  tsum_nonneg fun i ↦ hu (k + i)

/-- Strict positivity of `tailSum` for strictly positive summable sequences. -/
theorem tailSum_pos {u : ℕ → ℝ} (hu : Summable u) (hpos : ∀ i, 0 < u i) (k : ℕ) :
    0 < tailSum u k := by
  have hk : Summable (fun i : ℕ ↦ u (k + i)) := by
    simpa only [add_comm k] using (summable_nat_add_iff k).2 hu
  exact hk.tsum_pos (fun i ↦ (hpos (k + i)).le) 0 (by simpa using hpos k)

/-- `tailSum` converges to `0` as `k → ∞` for summable sequences. -/
theorem tendsto_tailSum_zero {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (tailSum u) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k ↦ ∑ i ∈ Finset.range k, u i) atTop (𝓝 (∑' i, u i)) :=
    hu.hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun k ↦ ∑' i, u i - ∑ i ∈ Finset.range k, u i) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i, u i)).sub hsum
  refine hsub.congr fun k ↦ (tailSum_eq_tsum_sub hu k).symm

/-- Each summable nonnegative term is bounded by its `tailSum`. -/
theorem le_tailSum {u : ℕ → ℝ} (hu : Summable u) (hnn : ∀ i, 0 ≤ u i) (k : ℕ) :
    u k ≤ tailSum u k := by
  rw [← tailSum_sub_succ hu k]
  linarith [tailSum_nonneg hnn (k + 1)]

/-- Monotonicity of `tailSum` in `k` for nonnegative summable sequences. -/
theorem antitone_tailSum {u : ℕ → ℝ} (hu : Summable u) (hnn : ∀ i, 0 ≤ u i) :
    Antitone (tailSum u) :=
  antitone_nat_of_succ_le fun k ↦ by
    have h := tailSum_sub_succ hu k
    linarith [hnn k]

/-- Guarded `limsup` upper bound: if `u` is bounded above eventually and
`Filter.limsup u atTop < b`, then there exists `c < b` such that `u k ≤ c` eventually. -/
theorem eventually_le_of_limsup_lt {u : ℕ → ℝ} {b : ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) (hlim : Filter.limsup u atTop < b) :
    ∃ c < b, ∀ᶠ k in atTop, u k ≤ c := by
  let c : ℝ := (Filter.limsup u atTop + b) / 2
  refine ⟨c, by dsimp only [c]; linarith, ?_⟩
  have hlt : Filter.limsup u atTop < c := by dsimp only [c]; linarith
  exact (eventually_lt_of_limsup_lt hlt hbdd).mono fun k hk ↦ hk.le

/-- Any Cauchy sequence in a metric space with a cluster point `xbar` converges to `xbar`
(without requiring `CompleteSpace M`). -/
theorem tendsto_nhds_of_cauchySeq_of_mapClusterPt {M : Type*} [MetricSpace M]
    {x : ℕ → M} {xbar : M} (hcauchy : CauchySeq x) (hcl : MapClusterPt xbar atTop x) :
    Tendsto x atTop (𝓝 xbar) := by
  rw [Metric.cauchySeq_iff] at hcauchy
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
  rw [mapClusterPt_iff_frequently] at hcl
  have hfreq := hcl (Metric.ball xbar (ε / 2)) (Metric.ball_mem_nhds xbar (half_pos hε))
  obtain ⟨m, hm_ball, hmN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  have htri : dist (x n) xbar ≤ dist (x n) (x m) + dist (x m) xbar := dist_triangle _ _ _
  have hnm : dist (x n) (x m) < ε / 2 := hN n hn m hmN
  rw [Metric.mem_ball] at hm_ball
  linarith

end TailAndFilterHelpers

end Papers.arxiv_2409_11181
end
