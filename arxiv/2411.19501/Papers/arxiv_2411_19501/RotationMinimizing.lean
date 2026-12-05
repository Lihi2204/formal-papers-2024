module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A Characterization of Curves
   that Lie on a Totally Umbilical Surface of a Space Form", arXiv:2411.19501,
   https://arxiv.org/abs/2411.19501. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19501.Model
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Rotation Minimizing Frames and Totally Umbilical Hypersurfaces in Space Forms

This module formalizes rotation minimizing (RM) moving frames along $C^2$ unit-speed curves in the
non-Euclidean space forms $\mathbb{H}^{n+1}$ ($c = -1$) and $\mathbb{S}^{n+1}$ ($c = 1$) in the
hyperquadric model (`spaceFormQuadric (n + 1) c`), and proves the characterization of curves lying
on totally umbilical hypersurfaces under standard Lean axioms:

1. Standing $C^2$ unit-speed curves `IsC2UnitSpeedCurveOn` and RM frames `IsRMFrameOn`, ambient
   differentiation `hasDerivAt_rmNormal`, and pseudo-orthonormal basis expansion
   `eq_sum_rmFrame_smul` / `spaceFormInner_self_eq_rmFrame_sum_sq`.
2. Global existence of RM frames `exists_isRMFrameOn` on every open connected interval $I \subseteq
   \mathbb{R}$ via smooth reparametrization onto $\mathbb{R}$ and parallel transport along the
   curve using `TauCeti.dysonSeriesLeft`.
3. Necessity (`thm_1_5_necessity`), unit-normal renormalization (`thm_1_5_necessity_renormalized`),
   repaired sufficiency (`thm_1_5_converse`), and frame-free equivalence (`thm_1_5_umbilical_iff`).
4. A positive non-geodesic witness in $\mathbb{S}^3$ (`sphericalCircleCurve`) and the explicit
   Clifford helix counterexample (`cliffordHelix_not_umbilical_counterexample`).

## Main declarations

- `Papers.arxiv_2411_19501.IsC2UnitSpeedCurveOn`,
  `Papers.arxiv_2411_19501.IsRMFrameOn`, `Papers.arxiv_2411_19501.hasDerivAt_rmNormal`
- `Papers.arxiv_2411_19501.eq_sum_rmFrame_smul`,
  `Papers.arxiv_2411_19501.spaceFormInner_self_eq_rmFrame_sum_sq`
- `Papers.arxiv_2411_19501.exists_isRMFrameOn`
- `Papers.arxiv_2411_19501.thm_1_5_necessity`,
  `Papers.arxiv_2411_19501.thm_1_5_necessity_renormalized`,
  `Papers.arxiv_2411_19501.thm_1_5_converse`,
  `Papers.arxiv_2411_19501.thm_1_5_umbilical_iff`
- `Papers.arxiv_2411_19501.sphericalCircleCurve`,
  `Papers.arxiv_2411_19501.cliffordHelix`,
  `Papers.arxiv_2411_19501.cliffordHelix_not_umbilical_counterexample`

## Source correspondence

- `characterization-curve-v3.tex`:
  - Section 1, Theorem `\label{t5}`, equation `\eqref{eq-rm}` (lines 197–209):
    `IsC2UnitSpeedCurveOn`, `IsRMFrameOn`, `thm_1_5_necessity`, `thm_1_5_converse`,
    `thm_1_5_umbilical_iff`.
  - Section 2.4 (`\eqref{eqrm}`, `\eqref{eq9}`, lines 319–349): `exists_isRMFrameOn`,
    `hasDerivAt_rmNormal`, `thm_1_5_necessity`, `thm_1_5_converse`.
  - Section 2.4, Remark 2 (line 353): `thm_1_5_necessity_renormalized`.

## Formalization Notes

- In `arXiv:2411.19501`, the converse of `\label{t5}` requires non-triviality `a ≠ 0` of the
  linear relation `\eqref{eq-rm}` because `a = 0, σ = 0` holds identically for every curve and
  produces `β = 0` in the proof; this necessity is illustrated by
  `cliffordHelix_not_umbilical_counterexample`.
-/

public section

namespace Papers.arxiv_2411_19501

open scoped BigOperators ContDiff RealInnerProductSpace
open Set

/-! ### 1. C² Unit-Speed Curves, RM Frames, and Basis Expansions -/

section RMFrames

private lemma spaceFormInner_sum_left {m : ℕ} {ι : Type*} (c : ℝ) (s : Finset ι)
    (f : ι → Fin (m + 1) → ℝ) (v : Fin (m + 1) → ℝ) :
    spaceFormInner c (∑ a ∈ s, f a) v = ∑ a ∈ s, spaceFormInner c (f a) v :=
  PseudoEuclidean.signedInner_sum_left (spaceFormSign m c) s f v

private lemma spaceFormInner_sum_right {m : ℕ} {ι : Type*} (c : ℝ) (u : Fin (m + 1) → ℝ)
    (s : Finset ι) (f : ι → Fin (m + 1) → ℝ) :
    spaceFormInner c u (∑ a ∈ s, f a) = ∑ a ∈ s, spaceFormInner c u (f a) :=
  PseudoEuclidean.signedInner_sum_right (spaceFormSign m c) u s f

/-- A curve `α : ℝ → Fin (n + 2) → ℝ` is a `C^2` unit-speed curve in `spaceFormQuadric (n + 1) c`
on `I ⊆ ℝ` if `I` is open and connected, `α` is `C^2` on `I`, `α s ∈ spaceFormQuadric (n + 1) c`,
and `⟨α'(s), α'(s)⟩_c = 1` for all `s ∈ I`. -/
@[expose] def IsC2UnitSpeedCurveOn {n : ℕ} (c : ℝ) (α : ℝ → Fin (n + 2) → ℝ) (I : Set ℝ) :
    Prop :=
  IsOpen I ∧ IsConnected I ∧ ContDiffOn ℝ 2 α I ∧
    (∀ s ∈ I, α s ∈ spaceFormQuadric (n + 1) c) ∧
    ∀ s ∈ I, spaceFormInner c (deriv α s) (deriv α s) = 1

/-- Definitional unfolding of `IsC2UnitSpeedCurveOn`. -/
theorem isC2UnitSpeedCurveOn_def {n : ℕ} (c : ℝ) (α : ℝ → Fin (n + 2) → ℝ) (I : Set ℝ) :
    IsC2UnitSpeedCurveOn c α I =
      (IsOpen I ∧ IsConnected I ∧ ContDiffOn ℝ 2 α I ∧
        (∀ s ∈ I, α s ∈ spaceFormQuadric (n + 1) c) ∧
        ∀ s ∈ I, spaceFormInner c (deriv α s) (deriv α s) = 1) :=
  rfl

/-- Logical equivalence unfolding `IsC2UnitSpeedCurveOn`. -/
@[simp, grind =]
theorem isC2UnitSpeedCurveOn_iff {n : ℕ} {c : ℝ} {α : ℝ → Fin (n + 2) → ℝ} {I : Set ℝ} :
    IsC2UnitSpeedCurveOn c α I ↔
      IsOpen I ∧ IsConnected I ∧ ContDiffOn ℝ 2 α I ∧
        (∀ s ∈ I, α s ∈ spaceFormQuadric (n + 1) c) ∧
        ∀ s ∈ I, spaceFormInner c (deriv α s) (deriv α s) = 1 :=
  Iff.rfl

namespace IsC2UnitSpeedCurveOn

variable {n : ℕ} {c : ℝ} {α : ℝ → Fin (n + 2) → ℝ} {I : Set ℝ}

/-- The parameter domain `I` of a `C^2` unit-speed curve is open. -/
theorem isOpen (hα : IsC2UnitSpeedCurveOn c α I) : IsOpen I := hα.1

/-- The parameter domain `I` of a `C^2` unit-speed curve is connected. -/
theorem isConnected (hα : IsC2UnitSpeedCurveOn c α I) : IsConnected I := hα.2.1

/-- The parameter domain `I` of a `C^2` unit-speed curve is preconnected. -/
theorem isPreconnected (hα : IsC2UnitSpeedCurveOn c α I) : IsPreconnected I :=
  hα.isConnected.isPreconnected

/-- The parameter domain `I` of a `C^2` unit-speed curve is nonempty. -/
theorem nonempty (hα : IsC2UnitSpeedCurveOn c α I) : I.Nonempty := hα.isConnected.nonempty

/-- A `C^2` unit-speed curve is `C^2` on `I`. -/
theorem contDiffOn (hα : IsC2UnitSpeedCurveOn c α I) : ContDiffOn ℝ 2 α I := hα.2.2.1

/-- Every point `α s` for `s ∈ I` lies on `spaceFormQuadric (n + 1) c`. -/
theorem mem_quadric (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    α s ∈ spaceFormQuadric (n + 1) c := hα.2.2.2.1 s hs

/-- The velocity `α'(s)` has unit `c`-norm for all `s ∈ I`. -/
theorem unit_speed (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (deriv α s) (deriv α s) = 1 := hα.2.2.2.2 s hs

/-- At every `s ∈ I`, `α` is `C^2` in a neighborhood of `s`. -/
theorem contDiffAt (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) : ContDiffAt ℝ 2 α s :=
  hα.contDiffOn.contDiffAt (hα.isOpen.mem_nhds hs)

/-- At every `s ∈ I`, `α` is differentiable at `s`. -/
theorem differentiableAt (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ α s := (hα.contDiffAt hs).differentiableAt (by norm_num)

/-- At every `s ∈ I`, `HasDerivAt α (deriv α s) s` holds. -/
theorem hasDerivAt (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt α (deriv α s) s := (hα.differentiableAt hs).hasDerivAt

/-- The velocity `deriv α` is `C^1` on `I`. -/
theorem contDiffOn_deriv (hα : IsC2UnitSpeedCurveOn c α I) : ContDiffOn ℝ 1 (deriv α) I :=
  hα.contDiffOn.deriv_of_isOpen hα.isOpen (by norm_num)

/-- The velocity `deriv α` is continuous on `I`. -/
theorem continuousOn_deriv (hα : IsC2UnitSpeedCurveOn c α I) : ContinuousOn (deriv α) I :=
  hα.contDiffOn_deriv.continuousOn

/-- The velocity `deriv α` is differentiable on `I`. -/
theorem differentiableOn_deriv (hα : IsC2UnitSpeedCurveOn c α I) :
    DifferentiableOn ℝ (deriv α) I := hα.contDiffOn_deriv.differentiableOn one_ne_zero

/-- At every `s ∈ I`, `deriv α` is differentiable at `s`. -/
theorem differentiableAt_deriv (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (deriv α) s :=
  (hα.differentiableOn_deriv s hs).differentiableAt (hα.isOpen.mem_nhds hs)

/-- At every `s ∈ I`, `HasDerivAt (deriv α) (deriv (deriv α) s) s` holds. -/
theorem hasDerivAt_deriv (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (deriv α) (deriv (deriv α) s) s := (hα.differentiableAt_deriv hs).hasDerivAt

/-- The second derivative `deriv (deriv α)` is continuous on `I`. -/
theorem continuousOn_deriv_deriv (hα : IsC2UnitSpeedCurveOn c α I) :
    ContinuousOn (deriv (deriv α)) I :=
  (hα.contDiffOn_deriv.deriv_of_isOpen hα.isOpen (m := 0) (by norm_num)).continuousOn

/-- For every `s ∈ I`, `deriv α s` is tangent to `spaceFormQuadric (n + 1) c` at `α s`. -/
theorem isTangentAt_deriv (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    IsTangentAt c (α s) (deriv α s) :=
  isTangentAt_deriv_of_mem_spaceFormQuadric
    (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ hu ↦ hα.mem_quadric hu)
    (hα.hasDerivAt hs)

/-- Along a `C^2` unit-speed curve, `∇_{α'} α' = α'' + c α` on `I`. -/
theorem spaceFormCovDeriv_deriv_eq (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormCovDeriv c α (deriv α) s = deriv (deriv α) s + c • α s :=
  spaceFormCovDeriv_deriv_of_unitSpeed (hα.hasDerivAt hs) (hα.hasDerivAt_deriv hs)
    (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ hu ↦ hα.isTangentAt_deriv hu)
    (hα.unit_speed hs)

/-- Along a `C^2` unit-speed curve, `∇_{α'} α'` is orthogonal to `α'` on `I`. -/
theorem spaceFormInner_deriv_spaceFormCovDeriv (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ}
    (hs : s ∈ I) :
    spaceFormInner c (deriv α s) (spaceFormCovDeriv c α (deriv α) s) = 0 := by
  have h1 := hasDerivAt_spaceFormInner c (hα.hasDerivAt_deriv hs) (hα.hasDerivAt_deriv hs)
  have hev : (fun u ↦ spaceFormInner c (deriv α u) (deriv α u)) =ᶠ[nhds s] (fun _ ↦ (1 : ℝ)) :=
    Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ hu ↦ hα.unit_speed hu
  have h0 := (h1.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (1 : ℝ))
  have h2 : spaceFormInner c (deriv α s) (deriv (deriv α) s) = 0 := by
    rw [spaceFormInner_comm c (deriv (deriv α) s) (deriv α s)] at h0; linarith
  rw [hα.spaceFormCovDeriv_deriv_eq hs, spaceFormInner_add_right, spaceFormInner_smul_right,
    h2, spaceFormInner_comm c (deriv α s) (α s), hα.isTangentAt_deriv hs]
  ring

/-- For `c ∈ {-1, 1}`, `∇_{α'} α'` is tangent to `spaceFormQuadric (n + 1) c` at `α s`. -/
theorem isTangentAt_spaceFormCovDeriv_deriv (hc : c = -1 ∨ c = 1)
    (hα : IsC2UnitSpeedCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    IsTangentAt c (α s) (spaceFormCovDeriv c α (deriv α) s) :=
  isTangentAt_spaceFormCovDeriv hc (hα.mem_quadric hs)

end IsC2UnitSpeedCurveOn

/-- A tuple of differentiable normal vector fields `N : Fin n → ℝ → Fin (n + 2) → ℝ` together with
RM curvatures `κ : Fin n → ℝ → ℝ` forms a rotation minimizing (RM) frame along `α` on `I` when the
normal fields are tangent to `spaceFormQuadric (n + 1) c`, orthogonal to `α'`, orthonormal to one
another, and satisfy `∇_{α'} α' = ∑ i, κ i • N i` and `∇_{α'} N i = -(κ i) • α'`. -/
@[expose] def IsRMFrameOn {n : ℕ} (c : ℝ) (α : ℝ → Fin (n + 2) → ℝ)
    (N : Fin n → ℝ → Fin (n + 2) → ℝ) (κ : Fin n → ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ i, DifferentiableOn ℝ (N i) I) ∧
  (∀ s ∈ I, ∀ i, IsTangentAt c (α s) (N i s)) ∧
  (∀ s ∈ I, ∀ i, spaceFormInner c (deriv α s) (N i s) = 0) ∧
  (∀ s ∈ I, ∀ i j, spaceFormInner c (N i s) (N j s) = if i = j then 1 else 0) ∧
  (∀ s ∈ I, spaceFormCovDeriv c α (deriv α) s = ∑ i : Fin n, κ i s • N i s) ∧
  ∀ s ∈ I, ∀ i, spaceFormCovDeriv c α (N i) s = -(κ i s) • deriv α s

/-- Definitional unfolding of `IsRMFrameOn`. -/
theorem isRMFrameOn_def {n : ℕ} (c : ℝ) (α : ℝ → Fin (n + 2) → ℝ)
    (N : Fin n → ℝ → Fin (n + 2) → ℝ) (κ : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsRMFrameOn c α N κ I =
      ((∀ i, DifferentiableOn ℝ (N i) I) ∧
      (∀ s ∈ I, ∀ i, IsTangentAt c (α s) (N i s)) ∧
      (∀ s ∈ I, ∀ i, spaceFormInner c (deriv α s) (N i s) = 0) ∧
      (∀ s ∈ I, ∀ i j, spaceFormInner c (N i s) (N j s) = if i = j then 1 else 0) ∧
      (∀ s ∈ I, spaceFormCovDeriv c α (deriv α) s = ∑ i : Fin n, κ i s • N i s) ∧
      ∀ s ∈ I, ∀ i, spaceFormCovDeriv c α (N i) s = -(κ i s) • deriv α s) :=
  rfl

/-- Logical equivalence unfolding `IsRMFrameOn`. -/
@[simp, grind =]
theorem isRMFrameOn_iff {n : ℕ} {c : ℝ} {α : ℝ → Fin (n + 2) → ℝ}
    {N : Fin n → ℝ → Fin (n + 2) → ℝ} {κ : Fin n → ℝ → ℝ} {I : Set ℝ} :
    IsRMFrameOn c α N κ I ↔
      (∀ i, DifferentiableOn ℝ (N i) I) ∧
      (∀ s ∈ I, ∀ i, IsTangentAt c (α s) (N i s)) ∧
      (∀ s ∈ I, ∀ i, spaceFormInner c (deriv α s) (N i s) = 0) ∧
      (∀ s ∈ I, ∀ i j, spaceFormInner c (N i s) (N j s) = if i = j then 1 else 0) ∧
      (∀ s ∈ I, spaceFormCovDeriv c α (deriv α) s = ∑ i : Fin n, κ i s • N i s) ∧
      ∀ s ∈ I, ∀ i, spaceFormCovDeriv c α (N i) s = -(κ i s) • deriv α s :=
  Iff.rfl

namespace IsRMFrameOn

variable {n : ℕ} {c : ℝ} {α : ℝ → Fin (n + 2) → ℝ} {N : Fin n → ℝ → Fin (n + 2) → ℝ}
  {κ : Fin n → ℝ → ℝ} {I : Set ℝ}

/-- Each normal vector field `N i` is differentiable on `I`. -/
theorem differentiableOn (hRM : IsRMFrameOn c α N κ I) (i : Fin n) :
    DifferentiableOn ℝ (N i) I := hRM.1 i

/-- Each `N i s` is tangent to `spaceFormQuadric (n + 1) c` at `α s` for `s ∈ I`. -/
theorem isTangentAt (hRM : IsRMFrameOn c α N κ I) {s : ℝ} (hs : s ∈ I) (i : Fin n) :
    IsTangentAt c (α s) (N i s) := hRM.2.1 s hs i

/-- Each `N i s` is orthogonal to `deriv α s` for `s ∈ I`. -/
theorem orth_deriv (hRM : IsRMFrameOn c α N κ I) {s : ℝ} (hs : s ∈ I) (i : Fin n) :
    spaceFormInner c (deriv α s) (N i s) = 0 := hRM.2.2.1 s hs i

/-- The normal fields `{N i s}` are orthonormal with respect to `spaceFormInner c` for `s ∈ I`. -/
theorem orthonormal (hRM : IsRMFrameOn c α N κ I) {s : ℝ} (hs : s ∈ I) (i j : Fin n) :
    spaceFormInner c (N i s) (N j s) = if i = j then 1 else 0 := hRM.2.2.2.1 s hs i j

/-- Each `N i s` has unit `c`-norm for `s ∈ I`. -/
theorem orthonormal_self (hRM : IsRMFrameOn c α N κ I) {s : ℝ} (hs : s ∈ I) (i : Fin n) :
    spaceFormInner c (N i s) (N i s) = 1 := by simpa using hRM.orthonormal hs i i

/-- Distinct normal fields `N i s` and `N j s` are `c`-orthogonal for `s ∈ I`. -/
theorem orthonormal_ne (hRM : IsRMFrameOn c α N κ I) {s : ℝ} (hs : s ∈ I) {i j : Fin n}
    (hij : i ≠ j) : spaceFormInner c (N i s) (N j s) = 0 := by
  simpa [hij] using hRM.orthonormal hs i j

/-- The covariant acceleration satisfies `∇_{α'} α' = ∑ i, κ i s • N i s` for `s ∈ I`. -/
theorem covDeriv_deriv (hRM : IsRMFrameOn c α N κ I) {s : ℝ} (hs : s ∈ I) :
    spaceFormCovDeriv c α (deriv α) s = ∑ i : Fin n, κ i s • N i s := hRM.2.2.2.2.1 s hs

/-- Each RM normal field satisfies `∇_{α'} (N i) s = -(κ i s) • deriv α s` for `s ∈ I`. -/
theorem covDeriv_normal (hRM : IsRMFrameOn c α N κ I) {s : ℝ} (hs : s ∈ I) (i : Fin n) :
    spaceFormCovDeriv c α (N i) s = -(κ i s) • deriv α s := hRM.2.2.2.2.2 s hs i

/-- On an open domain `I`, each `N i` is differentiable at every `s ∈ I`. -/
theorem differentiableAt (hα : IsC2UnitSpeedCurveOn c α I) (hRM : IsRMFrameOn c α N κ I)
    {s : ℝ} (hs : s ∈ I) (i : Fin n) : DifferentiableAt ℝ (N i) s :=
  (hRM.differentiableOn i s hs).differentiableAt (hα.isOpen.mem_nhds hs)

end IsRMFrameOn

/-- Ambient derivative of an RM normal field: because `N i` is tangent to the hyperquadric and
orthogonal to `α'`, its ambient derivative equals `-(κ i s) • α'(s)`. -/
theorem hasDerivAt_rmNormal {n : ℕ} {c : ℝ} {α : ℝ → Fin (n + 2) → ℝ}
    {N : Fin n → ℝ → Fin (n + 2) → ℝ} {κ : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hα : IsC2UnitSpeedCurveOn c α I) (hRM : IsRMFrameOn c α N κ I) {s : ℝ} (hs : s ∈ I)
    (i : Fin n) :
    HasDerivAt (N i) (-(κ i s) • deriv α s) s := by
  have hNi := hRM.differentiableAt hα hs i
  have hcov : spaceFormCovDeriv c α (N i) s = deriv (N i) s :=
    spaceFormCovDeriv_eq_deriv_of_orth (hα.hasDerivAt hs) hNi.hasDerivAt
      (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ hu ↦ hRM.isTangentAt hu i)
      (hRM.orth_deriv hs i)
  have hderiv : deriv (N i) s = -(κ i s) • deriv α s := by
    rw [← hcov, hRM.covDeriv_normal hs i]
  simpa [hderiv] using hNi.hasDerivAt

private lemma eq_sum_orthFrame_smul {n : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {p t : Fin (n + 2) → ℝ} {e : Fin n → Fin (n + 2) → ℝ}
    (hp : spaceFormInner c p p = c) (ht : spaceFormInner c t t = 1)
    (hpt : spaceFormInner c p t = 0) (hpe : ∀ i, spaceFormInner c p (e i) = 0)
    (hte : ∀ i, spaceFormInner c t (e i) = 0)
    (hee : ∀ i j, spaceFormInner c (e i) (e j) = if i = j then 1 else 0)
    (v : Fin (n + 2) → ℝ) :
    v = (c * spaceFormInner c v p) • p + spaceFormInner c v t • t +
      ∑ i : Fin n, spaceFormInner c v (e i) • e i := by
  let frame : Fin (n + 2) → Fin (n + 2) → ℝ := Fin.cons p (Fin.cons t e)
  let η : Fin (n + 2) → ℝ := Fin.cons c (Fin.cons 1 (fun _ : Fin n ↦ 1))
  have hη : PseudoEuclidean.IsCausalSignVec η := by
    intro a
    refine Fin.cases ?_ (fun a1 ↦ Fin.cases ?_ (fun _ ↦ ?_) a1) a
    · simp only [η, Fin.cons_zero]
      exact sq_eq_one_of_eq_neg_one_or_one hc
    · simp [η]
    · simp [η]
  have hframe :
      PseudoEuclidean.IsPseudoOrthonormalFrame (spaceFormSign (n + 1) c) η frame := by
    refine ⟨hη, fun a b ↦ ?_⟩
    change spaceFormInner c (frame a) (frame b) = if a = b then η a else 0
    refine Fin.cases ?_ (fun a1 ↦ Fin.cases ?_ (fun i ↦ ?_) a1) a <;>
      refine Fin.cases ?_ (fun b1 ↦ Fin.cases ?_ (fun j ↦ ?_) b1) b <;>
      simp only [frame, η, Fin.cons_zero, Fin.cons_succ]
    · simp only [↓reduceIte]; exact hp
    · split_ifs with h
      · exact absurd h (Fin.succ_ne_zero _).symm
      · exact hpt
    · split_ifs with h
      · exact absurd h (Fin.succ_ne_zero _).symm
      · exact hpe j
    · split_ifs with h
      · exact absurd h (Fin.succ_ne_zero _)
      · rw [spaceFormInner_comm, hpt]
    · simp only [↓reduceIte]; exact ht
    · split_ifs with h
      · exact absurd (Fin.succ_inj.mp h).symm (Fin.succ_ne_zero _)
      · exact hte j
    · split_ifs with h
      · exact absurd h (Fin.succ_ne_zero _)
      · rw [spaceFormInner_comm, hpe i]
    · split_ifs with h
      · exact absurd (Fin.succ_inj.mp h) (Fin.succ_ne_zero _)
      · rw [spaceFormInner_comm, hte i]
    · simp only [Fin.succ_inj]; exact hee i j
  have hexp := PseudoEuclidean.eq_sum_dualOneForm_smul (isCausalSignVec_spaceFormSign hc) hframe v
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hexp
  simp only [frame, η, PseudoEuclidean.dualOneForm_apply, Fin.cons_zero, Fin.cons_succ,
    one_mul] at hexp
  simpa only [← spaceFormInner_def, ← add_assoc] using hexp

/-- Every vector `v : Fin (n + 2) → ℝ` expands uniquely in the adapted pseudo-orthonormal frame
`(α s, α'(s), N₀ s, ..., N_{n-1} s)` along an RM frame at `s ∈ I`. -/
theorem eq_sum_rmFrame_smul {n : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin (n + 2) → ℝ} {N : Fin n → ℝ → Fin (n + 2) → ℝ} {κ : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hα : IsC2UnitSpeedCurveOn c α I) (hRM : IsRMFrameOn c α N κ I)
    {s : ℝ} (hs : s ∈ I) (v : Fin (n + 2) → ℝ) :
    v = (c * spaceFormInner c v (α s)) • α s + spaceFormInner c v (deriv α s) • deriv α s +
      ∑ i : Fin n, spaceFormInner c v (N i s) • N i s :=
  eq_sum_orthFrame_smul hc (hα.mem_quadric hs).1 (hα.unit_speed hs)
    (hα.isTangentAt_deriv hs) (hRM.isTangentAt hs) (hRM.orth_deriv hs) (hRM.orthonormal hs) v

/-- Parseval identity for `spaceFormInner c v v` in the adapted RM frame at `s ∈ I`. -/
theorem spaceFormInner_self_eq_rmFrame_sum_sq {n : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin (n + 2) → ℝ} {N : Fin n → ℝ → Fin (n + 2) → ℝ} {κ : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hα : IsC2UnitSpeedCurveOn c α I) (hRM : IsRMFrameOn c α N κ I)
    {s : ℝ} (hs : s ∈ I) (v : Fin (n + 2) → ℝ) :
    spaceFormInner c v v =
      c * spaceFormInner c v (α s) ^ 2 + spaceFormInner c v (deriv α s) ^ 2 +
        ∑ i : Fin n, spaceFormInner c v (N i s) ^ 2 := by
  nth_rw 1 [eq_sum_rmFrame_smul hc hα hRM hs v]
  rw [spaceFormInner_add_left, spaceFormInner_add_left, spaceFormInner_smul_left,
    spaceFormInner_smul_left, spaceFormInner_sum_left]
  have hα_c : spaceFormInner c (α s) v = spaceFormInner c v (α s) := spaceFormInner_comm c _ _
  have hd_c : spaceFormInner c (deriv α s) v = spaceFormInner c v (deriv α s) :=
    spaceFormInner_comm c _ _
  have hsum : (∑ i : Fin n, spaceFormInner c (spaceFormInner c v (N i s) • N i s) v) =
      ∑ i : Fin n, spaceFormInner c v (N i s) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spaceFormInner_smul_left, spaceFormInner_comm c (N i s) v, sq]
  rw [hα_c, hd_c, hsum]
  ring

end RMFrames

/-! ### 2. Global Existence of Rotation Minimizing Frames -/

section RMExistence

private lemma open_connected_interval_cases {I : Set ℝ} (hopen : IsOpen I)
    (hconn : IsConnected I) :
    I = univ ∨
    (∃ a : ℝ, I = Ioi a) ∨
    (∃ b : ℝ, I = Iio b) ∨
    (∃ a b : ℝ, a < b ∧ I = Ioo a b) := by
  by_cases hb : BddBelow I <;> by_cases ha : BddAbove I
  · right; right; right
    have hsub : Ioo (sInf I) (sSup I) ⊆ I := hconn.Ioo_csInf_csSup_subset hb ha
    have hmem : ∀ s ∈ I, sInf I < s ∧ s < sSup I := fun s hs ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen s hs
      have hleft : s - r / 2 ∈ I := hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have hright : s + r / 2 ∈ I := hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hb hleft) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup ha hright)⟩
    obtain ⟨s₀, hs₀⟩ := hconn.nonempty
    exact ⟨sInf I, sSup I, (hmem s₀ hs₀).1.trans (hmem s₀ hs₀).2, Subset.antisymm hmem hsub⟩
  · right; left
    have hsub : Ioi (sInf I) ⊆ I := hconn.isPreconnected.Ioi_csInf_subset hb ha
    have hmem : ∀ s ∈ I, sInf I < s := fun s hs ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen s hs
      have hleft : s - r / 2 ∈ I := hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact lt_of_le_of_lt (csInf_le hb hleft) (by linarith)
    exact ⟨sInf I, Subset.antisymm hmem hsub⟩
  · right; right; left
    have hsub : Iio (sSup I) ⊆ I := hconn.isPreconnected.Iio_csSup_subset hb ha
    have hmem : ∀ s ∈ I, s < sSup I := fun s hs ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen s hs
      have hright : s + r / 2 ∈ I := hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact lt_of_lt_of_le (by linarith) (le_csSup ha hright)
    exact ⟨sSup I, Subset.antisymm hmem hsub⟩
  · exact Or.inl (hconn.isPreconnected.eq_univ_of_unbounded hb ha)

private lemma exists_smooth_reparam_of_isOpen_isConnected {I : Set ℝ}
    (hopen : IsOpen I) (hconn : IsConnected I) :
    ∃ ψ ψInv : ℝ → ℝ, (∀ t, ψ t ∈ I) ∧ (∀ s ∈ I, ψ (ψInv s) = s) ∧
      (∀ t, ψInv (ψ t) = t) ∧ ContDiff ℝ 2 ψ ∧ ContDiffOn ℝ 2 ψInv I := by
  rcases open_connected_interval_cases hopen hconn with
    rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, hab, rfl⟩
  · refine ⟨id, id, fun _ ↦ trivial, fun _ _ ↦ rfl, fun _ ↦ rfl, contDiff_id,
      contDiff_id.contDiffOn⟩
  · let ψ : ℝ → ℝ := fun t ↦ a + Real.exp t
    let ψInv : ℝ → ℝ := fun s ↦ Real.log (s - a)
    refine ⟨ψ, ψInv, fun t ↦ ?_, fun s hs ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
    · change a < a + Real.exp t; linarith [Real.exp_pos t]
    · change a + Real.exp (Real.log (s - a)) = s; rw [Real.exp_log (sub_pos.mpr hs)]; ring
    · change Real.log (a + Real.exp t - a) = t; rw [add_sub_cancel_left, Real.log_exp]
    · exact contDiff_const.add Real.contDiff_exp
    · exact (contDiff_id.sub contDiff_const).contDiffOn.log fun s hs ↦ (sub_pos.mpr hs).ne'
  · let ψ : ℝ → ℝ := fun t ↦ b - Real.exp (-t)
    let ψInv : ℝ → ℝ := fun s ↦ -Real.log (b - s)
    refine ⟨ψ, ψInv, fun t ↦ ?_, fun s hs ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
    · change b - Real.exp (-t) < b; linarith [Real.exp_pos (-t)]
    · change b - Real.exp (-(-Real.log (b - s))) = s
      rw [neg_neg, Real.exp_log (sub_pos.mpr hs)]; ring
    · change -Real.log (b - (b - Real.exp (-t))) = t; rw [sub_sub_cancel, Real.log_exp, neg_neg]
    · exact contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
    · exact ((contDiff_const.sub contDiff_id).contDiffOn.log fun s hs ↦
        (sub_pos.mpr hs).ne').neg
  · let ψ : ℝ → ℝ := fun t ↦ (a + b * Real.exp t) / (1 + Real.exp t)
    let ψInv : ℝ → ℝ := fun s ↦ Real.log ((s - a) / (b - s))
    have hab_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hden_pos : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t ↦ by positivity
    refine ⟨ψ, ψInv, fun t ↦ ?_, fun s hs ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
    · constructor
      · dsimp only [ψ]; rw [lt_div_iff₀ (hden_pos t)]; nlinarith [Real.exp_pos t, hab]
      · dsimp only [ψ]; rw [div_lt_iff₀ (hden_pos t)]; nlinarith [Real.exp_pos t, hab]
    · dsimp only [ψ, ψInv]
      have hsa : 0 < s - a := sub_pos.mpr hs.1
      have hbs : 0 < b - s := sub_pos.mpr hs.2
      rw [Real.exp_log (div_pos hsa hbs)]; field_simp [hbs.ne', hab_ne]; ring
    · dsimp only [ψ, ψInv]
      have hratio : ((a + b * Real.exp t) / (1 + Real.exp t) - a) /
          (b - (a + b * Real.exp t) / (1 + Real.exp t)) = Real.exp t := by
        have hpos := hden_pos t
        have h1 : (a + b * Real.exp t) / (1 + Real.exp t) - a =
            (b - a) * Real.exp t / (1 + Real.exp t) := by field_simp [hpos.ne']; ring
        have h2 : b - (a + b * Real.exp t) / (1 + Real.exp t) =
            (b - a) / (1 + Real.exp t) := by field_simp [hpos.ne']; ring
        rw [h1, h2]
        field_simp [hab_ne, hpos.ne']
      rw [hratio, Real.log_exp]
    · exact (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).div
        (contDiff_const.add Real.contDiff_exp) fun t ↦ (hden_pos t).ne'
    · have hnum : ContDiffOn ℝ 2 (fun s : ℝ ↦ s - a) (Ioo a b) :=
        (contDiff_id.sub contDiff_const).contDiffOn
      have hden : ContDiffOn ℝ 2 (fun s : ℝ ↦ b - s) (Ioo a b) :=
        (contDiff_const.sub contDiff_id).contDiffOn
      exact (hnum.div hden fun s hs ↦ (sub_pos.mpr hs.2).ne').log
        fun s hs ↦ (div_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)).ne'

private structure OrthElem (V : Type*) where
  toSub : V

private lemma orthElem_inj {V : Type*} : Function.Injective (OrthElem.toSub (V := V)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ by cases h; rfl

private lemma exists_orthonormalBasis_of_core {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (core : InnerProductSpace.Core ℝ E) {n : ℕ}
    (hn : Module.finrank ℝ E = n) :
    ∃ b : Fin n → E,
      (∀ i, core.inner (b i) (b i) = 1) ∧
      (∀ i j, i ≠ j → core.inner (b i) (b j) = 0) := by
  let : InnerProductSpace.Core ℝ E := core
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore core.toCore
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  refine ⟨b, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
    have hsq : inner ℝ (b i) (b i) = ‖b i‖ ^ 2 := real_inner_self_eq_norm_sq (b i)
    rw [h1, one_pow] at hsq
    exact hsq
  · exact b.orthonormal.2 hij

private lemma exists_orth_basis_normal_subspace {n : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {p t : Fin (n + 2) → ℝ} (hp : p ∈ spaceFormQuadric (n + 1) c) (ht : IsTangentAt c p t)
    (ht1 : spaceFormInner c t t = 1) :
    ∃ v : Fin n → Fin (n + 2) → ℝ,
      (∀ i, spaceFormInner c p (v i) = 0) ∧
      (∀ i, spaceFormInner c t (v i) = 0) ∧
      (∀ i j, spaceFormInner c (v i) (v j) = if i = j then 1 else 0) := by
  have hc2 : c * c = 1 := by simpa [sq] using sq_eq_one_of_eq_neg_one_or_one hc
  let L : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun u ↦ (spaceFormInner c p u, spaceFormInner c t u)
      map_add' := fun u₁ u₂ ↦ by ext <;> exact spaceFormInner_add_right c _ u₁ u₂
      map_smul' := fun r u ↦ by ext <;> exact spaceFormInner_smul_right c r _ u }
  let V : Submodule ℝ (Fin (n + 2) → ℝ) := LinearMap.ker L
  have hL_range : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨(c * a) • p + b • t, ?_⟩
    ext
    · change spaceFormInner c p ((c * a) • p + b • t) = a
      rw [spaceFormInner_add_right, spaceFormInner_smul_right, spaceFormInner_smul_right,
        hp.1, ht]
      calc
        c * a * c + b * 0 = (c * c) * a := by ring
        _ = a := by rw [hc2, one_mul]
    · change spaceFormInner c t ((c * a) • p + b • t) = b
      rw [spaceFormInner_add_right, spaceFormInner_smul_right, spaceFormInner_smul_right,
        spaceFormInner_comm c t p, ht, ht1]
      ring
  have hfin_V : Module.finrank ℝ V = n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hL_range, finrank_top, Module.finrank_fin_fun, Module.finrank_prod] at hrk
    change Module.finrank ℝ ℝ + Module.finrank ℝ ℝ + Module.finrank ℝ V = n + 2 at hrk
    rw [Module.finrank_self] at hrk
    omega
  let : Zero (OrthElem V) := ⟨⟨0⟩⟩
  let : Add (OrthElem V) := ⟨fun x y ↦ ⟨x.toSub + y.toSub⟩⟩
  let : Neg (OrthElem V) := ⟨fun x ↦ ⟨-x.toSub⟩⟩
  let : Sub (OrthElem V) := ⟨fun x y ↦ ⟨x.toSub - y.toSub⟩⟩
  let : SMul ℕ (OrthElem V) := ⟨fun k x ↦ ⟨k • x.toSub⟩⟩
  let : SMul ℤ (OrthElem V) := ⟨fun k x ↦ ⟨k • x.toSub⟩⟩
  let : SMul ℝ (OrthElem V) := ⟨fun r x ↦ ⟨r • x.toSub⟩⟩
  let : AddCommGroup (OrthElem V) :=
    orthElem_inj.addCommGroup OrthElem.toSub rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let : Module ℝ (OrthElem V) :=
    orthElem_inj.module ℝ ⟨⟨OrthElem.toSub, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
  let eqV : OrthElem V ≃ₗ[ℝ] V :=
    { toFun := OrthElem.toSub
      invFun := OrthElem.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin_C : Module.finrank ℝ (OrthElem V) = n := by
    rw [eqV.finrank_eq, hfin_V]
  have hfin_inst : FiniteDimensional ℝ (OrthElem V) := eqV.symm.finiteDimensional
  have hV_tan : ∀ u : OrthElem V, IsTangentAt c p u.toSub.1 := fun u ↦
    congrArg Prod.fst (LinearMap.mem_ker.mp u.toSub.2)
  let core : InnerProductSpace.Core ℝ (OrthElem V) :=
    { inner := fun u v ↦ spaceFormInner c u.toSub.1 v.toSub.1
      conj_inner_symm := fun u v ↦ by
        simp only [starRingEnd_apply, star_trivial]
        exact spaceFormInner_comm c v.toSub.1 u.toSub.1
      re_inner_nonneg := fun u ↦ by
        simpa only [RCLike.re_to_real] using
          spaceFormInner_self_nonneg_of_isTangentAt hc hp (hV_tan u)
      add_left := fun u₁ u₂ v ↦ spaceFormInner_add_left c _ _ _
      smul_left := fun u v r ↦ spaceFormInner_smul_left c r _ _
      definite := fun u hu ↦ by
        have h0 := (spaceFormInner_self_eq_zero_iff_of_isTangentAt hc hp (hV_tan u)).mp hu
        exact orthElem_inj (Subtype.ext h0) }
  obtain ⟨b, hb_norm, hb_orth⟩ := exists_orthonormalBasis_of_core core hfin_C
  refine ⟨fun i ↦ (b i).toSub.1, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · exact congrArg Prod.fst (LinearMap.mem_ker.mp (b i).toSub.2)
  · exact congrArg Prod.snd (LinearMap.mem_ker.mp (b i).toSub.2)
  · split_ifs with hij
    · subst hij; exact hb_norm i
    · exact hb_orth i j hij

private noncomputable def spaceFormBilinCLM (n : ℕ) (c : ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        (PseudoEuclidean.signedBilinForm (spaceFormSign (n + 1) c) u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by ext w; exact spaceFormInner_add_left c u₁ u₂ w
      map_smul' := fun r u ↦ by ext w; exact spaceFormInner_smul_left c r u w }

private lemma spaceFormBilinCLM_apply (n : ℕ) (c : ℝ) (u w : Fin (n + 2) → ℝ) :
    spaceFormBilinCLM n c u w = spaceFormInner c u w := rfl

private noncomputable def spaceFormRankOne (n : ℕ) (c : ℝ) (u w : Fin (n + 2) → ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  ContinuousLinearMap.smulRightL ℝ (Fin (n + 2) → ℝ) (Fin (n + 2) → ℝ)
    ((spaceFormBilinCLM n c).flip u) w

private lemma spaceFormRankOne_apply (n : ℕ) (c : ℝ) (u w z : Fin (n + 2) → ℝ) :
    spaceFormRankOne n c u w z = spaceFormInner c z u • w := rfl

private lemma continuous_spaceFormRankOne {n : ℕ} (c : ℝ) {f g : ℝ → Fin (n + 2) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ spaceFormRankOne n c (f t) (g t)) :=
  ((ContinuousLinearMap.smulRightL ℝ (Fin (n + 2) → ℝ) (Fin (n + 2) → ℝ)).continuous.comp
    (((spaceFormBilinCLM n c).flip).continuous.comp hf)).clm_apply hg

private noncomputable def rmTransportOp (n : ℕ) (c : ℝ) (p t w : Fin (n + 2) → ℝ) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  c • spaceFormRankOne n c p t - c • spaceFormRankOne n c t p +
    spaceFormRankOne n c t w - spaceFormRankOne n c w t

private lemma rmTransportOp_apply (n : ℕ) (c : ℝ) (p t w z : Fin (n + 2) → ℝ) :
    rmTransportOp n c p t w z =
      (c * spaceFormInner c z p) • t - (c * spaceFormInner c z t) • p +
        spaceFormInner c z t • w - spaceFormInner c z w • t := by
  simp only [rmTransportOp, sub_apply, add_apply, smul_apply, spaceFormRankOne_apply, smul_smul]

private lemma rmTransportOp_skew (n : ℕ) (c : ℝ) (p t w u v : Fin (n + 2) → ℝ) :
    spaceFormBilinCLM n c (rmTransportOp n c p t w u) v +
      spaceFormBilinCLM n c u (rmTransportOp n c p t w v) = 0 := by
  simp only [spaceFormBilinCLM_apply, rmTransportOp_apply, spaceFormInner_sub_left,
    spaceFormInner_add_left, spaceFormInner_smul_left, spaceFormInner_sub_right,
    spaceFormInner_add_right, spaceFormInner_smul_right]
  rw [spaceFormInner_comm c p v, spaceFormInner_comm c t v, spaceFormInner_comm c w v,
    spaceFormInner_comm c u t, spaceFormInner_comm c u p, spaceFormInner_comm c u w]
  ring

private lemma continuous_rmTransportOp {n : ℕ} (c : ℝ) {fp ft fw : ℝ → Fin (n + 2) → ℝ}
    (hfp : Continuous fp) (hft : Continuous ft) (hfw : Continuous fw) :
    Continuous (fun r ↦ rmTransportOp n c (fp r) (ft r) (fw r)) := by
  have h1 : Continuous (fun r ↦ c • spaceFormRankOne n c (fp r) (ft r)) :=
    (continuous_spaceFormRankOne c hfp hft).const_smul c
  have h2 : Continuous (fun r ↦ c • spaceFormRankOne n c (ft r) (fp r)) :=
    (continuous_spaceFormRankOne c hft hfp).const_smul c
  have h3 : Continuous (fun r ↦ spaceFormRankOne n c (ft r) (fw r)) :=
    continuous_spaceFormRankOne c hft hfw
  have h4 : Continuous (fun r ↦ spaceFormRankOne n c (fw r) (ft r)) :=
    continuous_spaceFormRankOne c hfw hft
  exact ((h1.sub h2).add h3).sub h4

/-- Global existence of a rotation minimizing frame `(N, κ)` along any `C^2` unit-speed curve `α`
in `spaceFormQuadric (n + 1) c` on an open connected domain `I ⊆ ℝ`. -/
theorem exists_isRMFrameOn {n : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin (n + 2) → ℝ} {I : Set ℝ} (hα : IsC2UnitSpeedCurveOn c α I) :
    ∃ (N : Fin n → ℝ → Fin (n + 2) → ℝ) (κ : Fin n → ℝ → ℝ), IsRMFrameOn c α N κ I := by
  obtain ⟨ψ, ψInv, hψ_mem, hψ_right, _, hψ_cd, hψInv_cd⟩ :=
    exists_smooth_reparam_of_isOpen_isConnected hα.isOpen hα.isConnected
  let s₀ : ℝ := ψ 0
  have hs₀ : s₀ ∈ I := hψ_mem 0
  obtain ⟨v, hv_p, hv_t, hv_orth⟩ := exists_orth_basis_normal_subspace hc
    (hα.mem_quadric hs₀) (hα.isTangentAt_deriv hs₀) (hα.unit_speed hs₀)
  let W : ℝ → Fin (n + 2) → ℝ := fun s ↦ spaceFormCovDeriv c α (deriv α) s
  let M : ℝ → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
    fun s ↦ rmTransportOp n c (α s) (deriv α s) (W s)
  let P : ℝ → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) := fun t ↦ deriv ψ t • M (ψ t)
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by norm_num)
  have hψ_cont : Continuous ψ := hψ_diff.continuous
  have hψ'_cont : Continuous (deriv ψ) := hψ_cd.continuous_deriv (by norm_num)
  have hα_comp_cont : Continuous (fun t ↦ α (ψ t)) :=
    (hα.contDiffOn.continuousOn).comp_continuous hψ_cont hψ_mem
  have hα'_comp_cont : Continuous (fun t ↦ deriv α (ψ t)) :=
    hα.continuousOn_deriv.comp_continuous hψ_cont hψ_mem
  have hW_contOn : ContinuousOn W I :=
    (hα.continuousOn_deriv_deriv.add
      ((continuousOn_const (c := c)).smul hα.contDiffOn.continuousOn)).congr
      fun s hs ↦ hα.spaceFormCovDeriv_deriv_eq hs
  have hW_comp_cont : Continuous (fun t ↦ W (ψ t)) := hW_contOn.comp_continuous hψ_cont hψ_mem
  have hP_cont : Continuous P :=
    hψ'_cont.smul (continuous_rmTransportOp c hα_comp_cont hα'_comp_cont hW_comp_cont)
  have hP_skew : ∀ t (u w : Fin (n + 2) → ℝ),
      spaceFormBilinCLM n c (P t u) w + spaceFormBilinCLM n c u (P t w) = 0 := fun t u w ↦ by
    simp only [P, smul_apply, spaceFormBilinCLM_apply, spaceFormInner_smul_left,
      spaceFormInner_smul_right]
    have hs := rmTransportOp_skew n c (α (ψ t)) (deriv α (ψ t)) (W (ψ t)) u w
    rw [spaceFormBilinCLM_apply, spaceFormBilinCLM_apply] at hs
    calc
      deriv ψ t * spaceFormInner c (M (ψ t) u) w + deriv ψ t * spaceFormInner c u (M (ψ t) w)
          = deriv ψ t * (spaceFormInner c (M (ψ t) u) w + spaceFormInner c u (M (ψ t) w)) := by
        ring
      _ = 0 := by rw [hs, mul_zero]
  have hc2 : c * c = 1 := by simpa [sq] using sq_eq_one_of_eq_neg_one_or_one hc
  have hM_alpha : ∀ s ∈ I, M s (α s) = deriv α s := fun s hs ↦ by
    rw [rmTransportOp_apply, (hα.mem_quadric hs).1, hα.isTangentAt_deriv hs,
      hα.isTangentAt_spaceFormCovDeriv_deriv hc hs]
    rw [mul_zero, zero_smul, sub_zero, zero_smul, add_zero, zero_smul, sub_zero, hc2, one_smul]
  have hM_deriv : ∀ s ∈ I, M s (deriv α s) = deriv (deriv α) s := fun s hs ↦ by
    rw [rmTransportOp_apply, spaceFormInner_comm c (deriv α s) (α s), hα.isTangentAt_deriv hs,
      hα.unit_speed hs, hα.spaceFormInner_deriv_spaceFormCovDeriv hs]
    dsimp only [W]
    rw [hα.spaceFormCovDeriv_deriv_eq hs]
    simp only [mul_zero, zero_smul, mul_one, one_smul, zero_sub, sub_zero]
    module
  let Γ := TauCeti.dysonSeriesLeft P
  have hΓ_alpha : ∀ t : ℝ, α (ψ t) = Γ t (α s₀) := fun t ↦ by
    have hsol : ∀ r : ℝ, HasDerivAt (fun q ↦ α (ψ q)) (P r (α (ψ r))) r := fun r ↦ by
      have hd := (hα.hasDerivAt (hψ_mem r)).scomp r (hψ_diff r).hasDerivAt
      refine hd.congr_deriv ?_
      simp only [P, smul_apply, hM_alpha (ψ r) (hψ_mem r)]
    simpa [Γ, s₀] using TauCeti.eq_dysonSeriesLeft_apply hP_cont hsol t
  have hΓ_deriv : ∀ t : ℝ, deriv α (ψ t) = Γ t (deriv α s₀) := fun t ↦ by
    have hsol : ∀ r : ℝ, HasDerivAt (fun q ↦ deriv α (ψ q)) (P r (deriv α (ψ r))) r := fun r ↦ by
      have hd := (hα.hasDerivAt_deriv (hψ_mem r)).scomp r (hψ_diff r).hasDerivAt
      refine hd.congr_deriv ?_
      simp only [P, smul_apply, hM_deriv (ψ r) (hψ_mem r)]
    simpa [Γ, s₀] using TauCeti.eq_dysonSeriesLeft_apply hP_cont hsol t
  have hΓ_iso : ∀ t (u w : Fin (n + 2) → ℝ),
      spaceFormInner c (Γ t u) (Γ t w) = spaceFormInner c u w := fun t u w ↦
    TauCeti.apply_dysonSeriesLeft_apply_dysonSeriesLeft hP_cont (spaceFormBilinCLM n c) hP_skew
      t u w
  let N : Fin n → ℝ → Fin (n + 2) → ℝ := fun i s ↦ Γ (ψInv s) (v i)
  let κ : Fin n → ℝ → ℝ := fun i s ↦ spaceFormInner c (W s) (N i s)
  have hα_eq : ∀ s ∈ I, α s = Γ (ψInv s) (α s₀) := fun s hs ↦ by
    rw [← hΓ_alpha (ψInv s), hψ_right s hs]
  have hα'_eq : ∀ s ∈ I, deriv α s = Γ (ψInv s) (deriv α s₀) := fun s hs ↦ by
    rw [← hΓ_deriv (ψInv s), hψ_right s hs]
  have hN_tan : ∀ s ∈ I, ∀ i, IsTangentAt c (α s) (N i s) := fun s hs i ↦ by
    rw [isTangentAt_iff, hα_eq s hs]
    exact (hΓ_iso (ψInv s) (α s₀) (v i)).trans (hv_p i)
  have hN_orth : ∀ s ∈ I, ∀ i, spaceFormInner c (deriv α s) (N i s) = 0 := fun s hs i ↦ by
    rw [hα'_eq s hs]
    exact (hΓ_iso (ψInv s) (deriv α s₀) (v i)).trans (hv_t i)
  have hN_on : ∀ s ∈ I, ∀ i j, spaceFormInner c (N i s) (N j s) = if i = j then 1 else 0 :=
    fun s _ i j ↦ (hΓ_iso (ψInv s) (v i) (v j)).trans (hv_orth i j)
  have hN_hasDeriv : ∀ s ∈ I, ∀ i, HasDerivAt (N i) (M s (N i s)) s := fun s hs i ↦ by
    have hψInv_diffAt : DifferentiableAt ℝ ψInv s :=
      (hψInv_cd.differentiableOn (by norm_num) s hs).differentiableAt (hα.isOpen.mem_nhds hs)
    have hchain : deriv ψ (ψInv s) * deriv ψInv s = 1 := by
      have hcomp := ((hψ_diff (ψInv s)).hasDerivAt).comp s hψInv_diffAt.hasDerivAt
      have hev : (ψ ∘ ψInv) =ᶠ[nhds s] id :=
        Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun u hu ↦ hψ_right u hu
      exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id s)
    have hΓ_hd := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hP_cont (v i) (ψInv s)).scomp s
      hψInv_diffAt.hasDerivAt
    refine hΓ_hd.congr_deriv ?_
    dsimp only [N, P]
    rw [smul_apply, hψ_right s hs, smul_smul, mul_comm (deriv ψInv s), hchain, one_smul]
  refine ⟨N, κ, fun i s hs ↦ (hN_hasDeriv s hs i).differentiableAt.differentiableWithinAt,
    hN_tan, hN_orth, hN_on, ?_, ?_⟩
  · intro s hs
    have hexp := eq_sum_orthFrame_smul hc (hα.mem_quadric hs).1 (hα.unit_speed hs)
      (hα.isTangentAt_deriv hs) (hN_tan s hs) (hN_orth s hs) (hN_on s hs) (W s)
    have hWα : spaceFormInner c (W s) (α s) = 0 := by
      rw [spaceFormInner_comm]; exact hα.isTangentAt_spaceFormCovDeriv_deriv hc hs
    have hWα' : spaceFormInner c (W s) (deriv α s) = 0 := by
      rw [spaceFormInner_comm]; exact hα.spaceFormInner_deriv_spaceFormCovDeriv hs
    rw [hWα, hWα', mul_zero, zero_smul, zero_smul, add_zero, zero_add] at hexp
    exact hexp
  · intro s hs i
    have hNi_hd := hN_hasDeriv s hs i
    have hcov : spaceFormCovDeriv c α (N i) s = deriv (N i) s :=
      spaceFormCovDeriv_eq_deriv_of_orth (hα.hasDerivAt hs) hNi_hd.differentiableAt.hasDerivAt
        (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun u hu ↦ hN_tan u hu i)
        (hN_orth s hs i)
    rw [hcov, hNi_hd.deriv, rmTransportOp_apply]
    have h1 : spaceFormInner c (N i s) (α s) = 0 := by
      rw [spaceFormInner_comm]; exact hN_tan s hs i
    have h2 : spaceFormInner c (N i s) (deriv α s) = 0 := by
      rw [spaceFormInner_comm]; exact hN_orth s hs i
    have h3 : spaceFormInner c (N i s) (W s) = κ i s := spaceFormInner_comm c _ _
    simp only [h1, h2, h3, mul_zero, zero_smul, sub_zero, add_zero, zero_sub, neg_smul]

end RMExistence

/-! ### 3. Curves on Totally Umbilical Hypersurfaces (Theorem 1.5 & Remark 2) -/

section UmbilicalCharacterization

private lemma umbilicalSlice_rmNormal_inner_const {n : ℕ} {c : ℝ} {aVec : Fin (n + 2) → ℝ}
    {σ : ℝ} {α : ℝ → Fin (n + 2) → ℝ} {N : Fin n → ℝ → Fin (n + 2) → ℝ} {κ : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hα : IsC2UnitSpeedCurveOn c α I) (hRM : IsRMFrameOn c α N κ I)
    (hmem : ∀ s ∈ I, α s ∈ umbilicalSlice (n + 1) c aVec σ) :
    (∀ s ∈ I, spaceFormInner c (deriv α s) aVec = 0) ∧
    ∃ b : Fin n → ℝ, (∀ i, ∀ s ∈ I, spaceFormInner c (N i s) aVec = b i) ∧
      ∀ s ∈ I, ∑ i : Fin n, κ i s * b i = c * σ := by
  have hd_orth : ∀ s ∈ I, spaceFormInner c (deriv α s) aVec = 0 := fun s hs ↦ by
    have hd := hasDerivAt_spaceFormInner c (hα.hasDerivAt hs) (hasDerivAt_const s aVec)
    have hev : (fun u ↦ spaceFormInner c (α u) aVec) =ᶠ[nhds s] (fun _ ↦ σ) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun u hu ↦ (hmem u hu).2
    have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s σ)
    simpa [spaceFormInner_zero_right] using h0
  have hd2_orth : ∀ s ∈ I, spaceFormInner c (deriv (deriv α) s) aVec = 0 := fun s hs ↦ by
    have hd := hasDerivAt_spaceFormInner c (hα.hasDerivAt_deriv hs) (hasDerivAt_const s aVec)
    have hev : (fun u ↦ spaceFormInner c (deriv α u) aVec) =ᶠ[nhds s] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun u hu ↦ hd_orth u hu
    have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℝ))
    simpa [spaceFormInner_zero_right] using h0
  have hb_const : ∀ i : Fin n, ∃ b : ℝ, ∀ s ∈ I, spaceFormInner c (N i s) aVec = b := fun i ↦ by
    refine hα.isOpen.exists_is_const_of_deriv_eq_zero hα.isPreconnected ?_ ?_
    · intro s hs
      have hNi := hasDerivAt_rmNormal hα hRM hs i
      exact (hasDerivAt_spaceFormInner c hNi
        (hasDerivAt_const s aVec)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hNi := hasDerivAt_rmNormal hα hRM hs i
      have hd := hasDerivAt_spaceFormInner c hNi (hasDerivAt_const s aVec)
      rw [Pi.zero_apply, hd.deriv, spaceFormInner_zero_right, add_zero, spaceFormInner_smul_left,
        hd_orth s hs, mul_zero]
  choose b hb using hb_const
  refine ⟨hd_orth, b, hb, fun s hs ↦ ?_⟩
  have hsum : (∑ i : Fin n, κ i s • N i s) = deriv (deriv α) s + c • α s := by
    rw [← hRM.covDeriv_deriv hs, hα.spaceFormCovDeriv_deriv_eq hs]
  have hpair : spaceFormInner c (∑ i : Fin n, κ i s • N i s) aVec = c * σ := by
    rw [hsum, spaceFormInner_add_left, hd2_orth s hs, zero_add, spaceFormInner_smul_left,
      (hmem s hs).2]
  have hlhs : spaceFormInner c (∑ i : Fin n, κ i s • N i s) aVec = ∑ i : Fin n, κ i s * b i := by
    rw [spaceFormInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spaceFormInner_smul_left, hb i s hs]
  exact hlhs.symm.trans hpair

/-- Necessity: if a `C^2` unit-speed curve `α` lies on a totally umbilical hypersurface
`umbilicalSlice (n + 1) c aVec σ` (with `IsSpaceFormUmbilical (n + 1) c aVec σ`) and admits an
RM frame `(N, κ)` on `I`, then there exists a nonzero constant vector `a : Fin n → ℝ` satisfying
`∑ i, a i * κ i s + σ = 0` for all `s ∈ I`. -/
theorem thm_1_5_necessity {n : ℕ} {c : ℝ} {aVec : Fin (n + 2) → ℝ} {σ : ℝ}
    {α : ℝ → Fin (n + 2) → ℝ} {N : Fin n → ℝ → Fin (n + 2) → ℝ} {κ : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hU : IsSpaceFormUmbilical (n + 1) c aVec σ) (hα : IsC2UnitSpeedCurveOn c α I)
    (hRM : IsRMFrameOn c α N κ I) (hmem : ∀ s ∈ I, α s ∈ umbilicalSlice (n + 1) c aVec σ) :
    ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∀ s ∈ I, ∑ i : Fin n, a i * κ i s + σ = 0 := by
  have hc : c = -1 ∨ c = 1 := hU.isCausal
  have hc2 : c * c = 1 := by simpa [sq] using sq_eq_one_of_eq_neg_one_or_one hc
  obtain ⟨hd_orth, b, hb, hκb⟩ := umbilicalSlice_rmNormal_inner_const hα hRM hmem
  let a : Fin n → ℝ := fun i ↦ -c * b i
  have hrel : ∀ s ∈ I, ∑ i : Fin n, a i * κ i s + σ = 0 := fun s hs ↦ by
    calc
      ∑ i : Fin n, a i * κ i s + σ
          = -c * (∑ i : Fin n, κ i s * b i) + σ := by
        rw [Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a]; ring
      _ = -c * (c * σ) + σ := by rw [hκb s hs]
      _ = (-(c * c) + 1) * σ := by ring
      _ = 0 := by rw [hc2]; ring
  have ha_ne : a ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := hα.nonempty
    have hnorm := spaceFormInner_self_eq_rmFrame_sum_sq hc hα hRM hs₀ aVec
    have h1 : spaceFormInner c aVec (α s₀) = σ := by
      rw [spaceFormInner_comm]; exact (hmem s₀ hs₀).2
    have h2 : spaceFormInner c aVec (deriv α s₀) = 0 := by
      rw [spaceFormInner_comm]; exact hd_orth s₀ hs₀
    have h3 : ∀ i, spaceFormInner c aVec (N i s₀) = b i := fun i ↦ by
      rw [spaceFormInner_comm]; exact hb i s₀ hs₀
    rw [h1, h2, zero_pow two_ne_zero, add_zero] at hnorm
    simp_rw [h3] at hnorm
    have hsum_sq : ∑ i : Fin n, a i ^ 2 = spaceFormInner c aVec aVec - c * σ ^ 2 := by
      have hsq : ∑ i : Fin n, a i ^ 2 = ∑ i : Fin n, b i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a]
        calc
          (-c * b i) ^ 2 = (c * c) * b i ^ 2 := by ring
          _ = b i ^ 2 := by rw [hc2, one_mul]
      linarith
    have hpos := hU.inner_sub_mul_sq_pos
    intro hzero
    rw [hzero] at hsum_sq
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hsum_sq
    linarith
  exact ⟨a, ha_ne, hrel⟩

/-- Renormalized necessity: under the same hypotheses, dividing by `√(⟨aVec, aVec⟩_c - c σ^2)`
yields unit-norm coefficients `∑ i, a i ^ 2 = 1` such that `∑ i, a i * κ i s - H = 0`, where
`H = umbilicalMeanCurvature c aVec σ` is the constant mean curvature of the hypersurface. -/
theorem thm_1_5_necessity_renormalized {n : ℕ} {c : ℝ} {aVec : Fin (n + 2) → ℝ} {σ : ℝ}
    {α : ℝ → Fin (n + 2) → ℝ} {N : Fin n → ℝ → Fin (n + 2) → ℝ} {κ : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hU : IsSpaceFormUmbilical (n + 1) c aVec σ) (hα : IsC2UnitSpeedCurveOn c α I)
    (hRM : IsRMFrameOn c α N κ I) (hmem : ∀ s ∈ I, α s ∈ umbilicalSlice (n + 1) c aVec σ) :
    ∃ a : Fin n → ℝ, ∑ i : Fin n, a i ^ 2 = 1 ∧
      ∀ s ∈ I, ∑ i : Fin n, a i * κ i s - umbilicalMeanCurvature c aVec σ = 0 := by
  have hc : c = -1 ∨ c = 1 := hU.isCausal
  have hc2 : c * c = 1 := by simpa [sq] using sq_eq_one_of_eq_neg_one_or_one hc
  have hpos : 0 < spaceFormInner c aVec aVec - c * σ ^ 2 := hU.inner_sub_mul_sq_pos
  let D : ℝ := Real.sqrt (spaceFormInner c aVec aVec - c * σ ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hpos
  have hD_sq : D ^ 2 = spaceFormInner c aVec aVec - c * σ ^ 2 := Real.sq_sqrt hpos.le
  obtain ⟨s₀, hs₀⟩ := hα.nonempty
  obtain ⟨hd_orth, b, hb, hκb⟩ := umbilicalSlice_rmNormal_inner_const hα hRM hmem
  let a : Fin n → ℝ := fun i ↦ (c / D) * b i
  have hb_sq : ∑ i : Fin n, b i ^ 2 = D ^ 2 := by
    have hnorm := spaceFormInner_self_eq_rmFrame_sum_sq hc hα hRM hs₀ aVec
    have h1 : spaceFormInner c aVec (α s₀) = σ := by
      rw [spaceFormInner_comm]; exact (hmem s₀ hs₀).2
    have h2 : spaceFormInner c aVec (deriv α s₀) = 0 := by
      rw [spaceFormInner_comm]; exact hd_orth s₀ hs₀
    have h3 : ∀ i, spaceFormInner c aVec (N i s₀) = b i := fun i ↦ by
      rw [spaceFormInner_comm]; exact hb i s₀ hs₀
    rw [h1, h2, zero_pow two_ne_zero, add_zero] at hnorm
    simp_rw [h3] at hnorm
    linarith [hD_sq]
  refine ⟨a, ?_, fun s hs ↦ ?_⟩
  · calc
      ∑ i : Fin n, a i ^ 2
          = (c / D) ^ 2 * ∑ i : Fin n, b i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a]; ring
      _ = (c * c) / D ^ 2 * D ^ 2 := by rw [div_pow, sq c, hb_sq]
      _ = 1 := by rw [hc2]; field_simp [hD_pos.ne']
  · have hlhs : ∑ i : Fin n, a i * κ i s = (c / D) * (c * σ) := by
      calc
        ∑ i : Fin n, a i * κ i s = (c / D) * ∑ i : Fin n, κ i s * b i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [a]; ring
        _ = (c / D) * (c * σ) := by rw [hκb s hs]
    rw [hlhs, umbilicalMeanCurvature_def]
    change (c / D) * (c * σ) - σ / D = 0
    calc
      (c / D) * (c * σ) - σ / D = ((c * c) * σ - σ) / D := by ring
      _ = 0 := by rw [hc2, one_mul, sub_self, zero_div]

/-- Repaired sufficiency: if `(N, κ)` is an RM frame along a `C^2` unit-speed curve `α` on `I`
and there exist constants `a : Fin n → ℝ` with `a ≠ 0` and `σ : ℝ` satisfying
`∑ i, a i * κ i s + σ = 0` for all `s ∈ I`, then `α(I)` lies in a totally umbilical hypersurface
`umbilicalSlice (n + 1) c aVec σ'` with `IsSpaceFormUmbilical (n + 1) c aVec σ'`. -/
theorem thm_1_5_converse {n : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin (n + 2) → ℝ} {N : Fin n → ℝ → Fin (n + 2) → ℝ} {κ : Fin n → ℝ → ℝ}
    {I : Set ℝ} {a : Fin n → ℝ} {σ : ℝ} (hα : IsC2UnitSpeedCurveOn c α I)
    (hRM : IsRMFrameOn c α N κ I) (ha : a ≠ 0)
    (hrel : ∀ s ∈ I, ∑ i : Fin n, a i * κ i s + σ = 0) :
    ∃ (aVec : Fin (n + 2) → ℝ) (σ' : ℝ),
      IsSpaceFormUmbilical (n + 1) c aVec σ' ∧
      ∀ s ∈ I, α s ∈ umbilicalSlice (n + 1) c aVec σ' := by
  let β : ℝ → Fin (n + 2) → ℝ := fun s ↦ ∑ i : Fin n, a i • N i s - σ • α s
  have hβ_deriv : ∀ s ∈ I, HasDerivAt β 0 s := fun s hs ↦ by
    have hsum : HasDerivAt (fun u ↦ ∑ i : Fin n, a i • N i u)
        (∑ i : Fin n, a i • (-(κ i s) • deriv α s)) s :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_rmNormal hα hRM hs i).const_smul (a i)
    have hα_smul : HasDerivAt (fun u ↦ σ • α u) (σ • deriv α s) s :=
      (hα.hasDerivAt hs).const_smul σ
    refine (hsum.sub hα_smul).congr_deriv ?_
    have hcoeff : ∑ i : Fin n, a i • (-(κ i s) • deriv α s) =
        (-(∑ i : Fin n, a i * κ i s)) • deriv α s := by
      calc
        ∑ i : Fin n, a i • (-(κ i s) • deriv α s)
            = ∑ i : Fin n, (-(a i * κ i s)) • deriv α s := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_neg, neg_smul]
        _ = (∑ i : Fin n, -(a i * κ i s)) • deriv α s := Finset.sum_smul.symm
        _ = (-(∑ i : Fin n, a i * κ i s)) • deriv α s := by rw [Finset.sum_neg_distrib]
    rw [hcoeff, show -(∑ i : Fin n, a i * κ i s) = σ by linarith [hrel s hs], sub_self]
  obtain ⟨bVec, hbVec⟩ := hα.isOpen.exists_is_const_of_deriv_eq_zero hα.isPreconnected
    (fun s hs ↦ (hβ_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [Pi.zero_apply, (hβ_deriv s hs).deriv])
  obtain ⟨s₀, hs₀⟩ := hα.nonempty
  have hS_pos : 0 < ∑ i : Fin n, a i ^ 2 := by
    have hex : ∃ i₀ : Fin n, a i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) (Finset.single_le_sum
      (f := fun i : Fin n ↦ a i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hα_bVec : ∀ s ∈ I, spaceFormInner c (α s) bVec = -c * σ := fun s hs ↦ by
    rw [← hbVec s hs]
    dsimp only [β]
    rw [spaceFormInner_sub_right, spaceFormInner_sum_right]
    have hsum0 : (∑ i : Fin n, spaceFormInner c (α s) (a i • N i s)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [spaceFormInner_smul_right, hRM.isTangentAt hs i, mul_zero]
    rw [hsum0, zero_sub, spaceFormInner_smul_right, (hα.mem_quadric hs).1]
    ring
  have hbVec_N : ∀ i : Fin n, spaceFormInner c bVec (N i s₀) = a i := fun i ↦ by
    rw [← hbVec s₀ hs₀]
    dsimp only [β]
    rw [spaceFormInner_sub_left, spaceFormInner_sum_left, spaceFormInner_smul_left,
      hRM.isTangentAt hs₀ i, mul_zero, sub_zero, Finset.sum_eq_single i]
    · rw [spaceFormInner_smul_left, hRM.orthonormal_self hs₀ i, mul_one]
    · intro j _ hji; rw [spaceFormInner_smul_left, hRM.orthonormal_ne hs₀ hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hbVec_ne : bVec ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by
    have h := hbVec_N i; rw [h0, spaceFormInner_zero_left] at h; exact h.symm)
  have hbVec_sq : spaceFormInner c bVec bVec = ∑ i : Fin n, a i ^ 2 + c * σ ^ 2 := by
    conv_lhs => rw [← hbVec s₀ hs₀]
    dsimp only [β]
    rw [spaceFormInner_sub_right, spaceFormInner_sub_left, spaceFormInner_sub_left,
      spaceFormInner_sum_left]
    have h1 : (∑ i : Fin n, spaceFormInner c (a i • N i s₀) (∑ j : Fin n, a j • N j s₀)) =
        ∑ i : Fin n, a i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [spaceFormInner_sum_right, Finset.sum_eq_single i]
      · rw [spaceFormInner_smul_left, spaceFormInner_smul_right, hRM.orthonormal_self hs₀ i]; ring
      · intro j _ hji
        rw [spaceFormInner_smul_left, spaceFormInner_smul_right, hRM.orthonormal_ne hs₀ hji.symm]
        ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : spaceFormInner c (σ • α s₀) (∑ i : Fin n, a i • N i s₀) = 0 := by
      rw [spaceFormInner_smul_left, spaceFormInner_sum_right]
      have hs0 : (∑ i : Fin n, spaceFormInner c (α s₀) (a i • N i s₀)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [spaceFormInner_smul_right, hRM.isTangentAt hs₀ i, mul_zero]
      rw [hs0, mul_zero]
    have h3 : spaceFormInner c (∑ i : Fin n, a i • N i s₀) (σ • α s₀) = 0 := by
      rw [spaceFormInner_sum_left]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [spaceFormInner_smul_left, spaceFormInner_smul_right,
          spaceFormInner_comm c (N i s₀) (α s₀), hRM.isTangentAt hs₀ i, mul_zero, mul_zero]
    have h4 : spaceFormInner c (σ • α s₀) (σ • α s₀) = c * σ ^ 2 := by
      rw [spaceFormInner_smul_left, spaceFormInner_smul_right, (hα.mem_quadric hs₀).1]; ring
    rw [h1, h2, h3, h4]
    ring
  rcases hc with rfl | rfl
  · let q : ℝ := spaceFormInner (-1) bVec bVec
    have hq_eq : q = ∑ i : Fin n, a i ^ 2 - σ ^ 2 := by dsimp only [q]; rw [hbVec_sq]; ring
    have hq_pos_sum : 0 < q + σ ^ 2 := by linarith [hq_eq, hS_pos]
    have hα_bVec' : ∀ s ∈ I, spaceFormInner (-1) (α s) bVec = σ := fun s hs ↦ by
      simpa using hα_bVec s hs
    rcases lt_trichotomy q 0 with hq_neg | hq_zero | hq_pos
    · let r : ℝ := Real.sqrt (-q)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hq_neg)
      have hr_sq : r ^ 2 = -q := Real.sq_sqrt (neg_nonneg.mpr hq_neg.le)
      let aVec : Fin (n + 2) → ℝ := (1 / r) • bVec
      let σ' : ℝ := σ / r
      have haVec_sq : spaceFormInner (-1) aVec aVec = -1 := by
        dsimp only [aVec]
        rw [spaceFormInner_smul_left, spaceFormInner_smul_right]
        change (1 / r) * ((1 / r) * q) = -1
        field_simp [hr_pos.ne']; linarith [hr_sq]
      have haVec_pos : 0 < spaceFormInner (-1) aVec aVec + σ' ^ 2 := by
        rw [haVec_sq]
        have heq : -1 + σ' ^ 2 = (q + σ ^ 2) / r ^ 2 := by
          dsimp only [σ']; field_simp [hr_pos.ne']; linarith [hr_sq]
        rw [heq]; exact div_pos hq_pos_sum (sq_pos_of_pos hr_pos)
      have hmem' : ∀ s ∈ I, α s ∈ umbilicalSlice (n + 1) (-1) aVec σ' := fun s hs ↦
        ⟨hα.mem_quadric hs, by
          dsimp only [aVec, σ']; rw [spaceFormInner_smul_right, hα_bVec' s hs]; ring⟩
      exact ⟨aVec, σ', Or.inl ⟨rfl, isHypUmbilical_iff_causal.mpr
        ⟨smul_ne_zero (one_div_ne_zero hr_pos.ne') hbVec_ne, Or.inl haVec_sq,
          haVec_pos, ⟨α s₀, hmem' s₀ hs₀⟩⟩⟩, hmem'⟩
    · exact ⟨bVec, σ, Or.inl ⟨rfl, isHypUmbilical_iff_causal.mpr
        ⟨hbVec_ne, Or.inr (Or.inl hq_zero), hq_pos_sum,
          ⟨α s₀, hα.mem_quadric hs₀, hα_bVec' s₀ hs₀⟩⟩⟩,
        fun s hs ↦ ⟨hα.mem_quadric hs, hα_bVec' s hs⟩⟩
    · let r : ℝ := Real.sqrt q
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
      have hr_sq : r ^ 2 = q := Real.sq_sqrt hq_pos.le
      let aVec : Fin (n + 2) → ℝ := (1 / r) • bVec
      let σ' : ℝ := σ / r
      have haVec_sq : spaceFormInner (-1) aVec aVec = 1 := by
        dsimp only [aVec]
        rw [spaceFormInner_smul_left, spaceFormInner_smul_right]
        change (1 / r) * ((1 / r) * q) = 1
        field_simp [hr_pos.ne']; linarith [hr_sq]
      have haVec_pos : 0 < spaceFormInner (-1) aVec aVec + σ' ^ 2 := by
        rw [haVec_sq]; positivity
      have hmem' : ∀ s ∈ I, α s ∈ umbilicalSlice (n + 1) (-1) aVec σ' := fun s hs ↦
        ⟨hα.mem_quadric hs, by
          dsimp only [aVec, σ']; rw [spaceFormInner_smul_right, hα_bVec' s hs]; ring⟩
      exact ⟨aVec, σ', Or.inl ⟨rfl, isHypUmbilical_iff_causal.mpr
        ⟨smul_ne_zero (one_div_ne_zero hr_pos.ne') hbVec_ne, Or.inr (Or.inr haVec_sq),
          haVec_pos, ⟨α s₀, hmem' s₀ hs₀⟩⟩⟩, hmem'⟩
  · have hq_pos : 0 < ∑ i : Fin n, a i ^ 2 + σ ^ 2 := by linarith [sq_nonneg σ, hS_pos]
    let r : ℝ := Real.sqrt (∑ i : Fin n, a i ^ 2 + σ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
    have hr_sq : r ^ 2 = ∑ i : Fin n, a i ^ 2 + σ ^ 2 := Real.sq_sqrt hq_pos.le
    let aVec : Fin (n + 2) → ℝ := (1 / r) • bVec
    let σ' : ℝ := -σ / r
    have haVec_sq : spaceFormInner 1 aVec aVec = 1 := by
      dsimp only [aVec]
      rw [spaceFormInner_smul_left, spaceFormInner_smul_right, hbVec_sq, one_mul]
      field_simp [hr_pos.ne']; linarith [hr_sq]
    have hσ'_lt : |σ'| < 1 := by
      have hsq_lt : σ' ^ 2 < 1 := by
        dsimp only [σ']
        rw [div_pow, neg_sq, div_lt_one (sq_pos_of_pos hr_pos), hr_sq]
        linarith [hS_pos]
      have hsq_abs : |σ'| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hsq_lt
      exact (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp hsq_abs
    have hmem' : ∀ s ∈ I, α s ∈ umbilicalSlice (n + 1) 1 aVec σ' := fun s hs ↦
      ⟨hα.mem_quadric hs, by
        dsimp only [aVec, σ']; rw [spaceFormInner_smul_right, hα_bVec s hs]; ring⟩
    exact ⟨aVec, σ', Or.inr ⟨rfl, haVec_sq, hσ'_lt⟩, hmem'⟩

/-- Frame-free characterization of curves on totally umbilical hypersurfaces: a `C^2` unit-speed
curve `α` in `spaceFormQuadric (n + 1) c` (`c ∈ {-1, 1}`) lies in some totally umbilical
hypersurface `umbilicalSlice (n + 1) c aVec σ` if and only if there exists an RM frame `(N, κ)`
along `α` on `I` satisfying a nontrivial linear relation `∑ i, a i * κ i s + σ = 0` (`a ≠ 0`). -/
theorem thm_1_5_umbilical_iff {n : ℕ} {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin (n + 2) → ℝ} {I : Set ℝ} (hα : IsC2UnitSpeedCurveOn c α I) :
    (∃ aVec σ, IsSpaceFormUmbilical (n + 1) c aVec σ ∧
        ∀ s ∈ I, α s ∈ umbilicalSlice (n + 1) c aVec σ) ↔
      ∃ N κ, IsRMFrameOn c α N κ I ∧
        ∃ (a : Fin n → ℝ) (σ : ℝ), a ≠ 0 ∧ ∀ s ∈ I, ∑ i : Fin n, a i * κ i s + σ = 0 := by
  constructor
  · rintro ⟨aVec, σ, hU, hmem⟩
    obtain ⟨N, κ, hRM⟩ := exists_isRMFrameOn hc hα
    obtain ⟨a, ha, hrel⟩ := thm_1_5_necessity hU hα hRM hmem
    exact ⟨N, κ, hRM, a, σ, ha, hrel⟩
  · rintro ⟨N, κ, hRM, a, σ, ha, hrel⟩
    exact thm_1_5_converse hc hα hRM ha hrel

end UmbilicalCharacterization

/-! ### 4. Intended-Domain Witness and Clifford Helix Counterexample -/

section WitnessesAndCounterexamples

private lemma inv_sqrt_two_mul_self : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt zero_le_two]

/-- Unit-speed circle in the geodesic sphere `U^s_{(0,0,1,0), 1/√2} ⊂ 𝕊³`:
`α(s) = (cos(√2 s)/√2, sin(√2 s)/√2, 1/√2, 0)`. -/
@[expose] noncomputable def sphericalCircleCurve (s : ℝ) : Fin 4 → ℝ :=
  ![(1 / Real.sqrt 2) * Real.cos (Real.sqrt 2 * s),
    (1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * s),
    1 / Real.sqrt 2,
    0]

/-- Definitional unfolding of `sphericalCircleCurve`. -/
theorem sphericalCircleCurve_def (s : ℝ) :
    sphericalCircleCurve s =
      ![(1 / Real.sqrt 2) * Real.cos (Real.sqrt 2 * s),
        (1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * s),
        1 / Real.sqrt 2,
        0] :=
  rfl

private lemma hasDerivAt_sphericalCircleCurve (s : ℝ) :
    HasDerivAt sphericalCircleCurve
      ![-Real.sin (Real.sqrt 2 * s), Real.cos (Real.sqrt 2 * s), 0, 0] s := by
  have hθ : HasDerivAt (fun u ↦ Real.sqrt 2 * u) (Real.sqrt 2) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.sqrt 2)
  have h0 : HasDerivAt (fun u ↦ (1 / Real.sqrt 2) * Real.cos (Real.sqrt 2 * u))
      (-Real.sin (Real.sqrt 2 * s)) s := by
    refine ((Real.hasDerivAt_cos (Real.sqrt 2 * s)).comp s hθ |>.const_mul
      (1 / Real.sqrt 2)).congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have h1 : HasDerivAt (fun u ↦ (1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * u))
      (Real.cos (Real.sqrt 2 * s)) s := by
    refine ((Real.hasDerivAt_sin (Real.sqrt 2 * s)).comp s hθ |>.const_mul
      (1 / Real.sqrt 2)).congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · exact h0
  · exact h1
  · exact hasDerivAt_const s (1 / Real.sqrt 2)
  · exact hasDerivAt_const s (0 : ℝ)

/-- Positive non-vacuity witness: `sphericalCircleCurve` is a `C^2` unit-speed curve in `𝕊³`
lying on a genuine non-totally-geodesic spherical umbilical sphere (`n = 2`, `c = 1`), and hence
satisfies the nontrivial RM curvature relation of `thm_1_5_umbilical_iff`. -/
theorem sphericalCircleCurve_witness :
    IsC2UnitSpeedCurveOn 1 sphericalCircleCurve univ ∧
      IsSpaceFormUmbilical 3 1 ![0, 0, 1, 0] (1 / Real.sqrt 2) ∧
      (∀ s ∈ univ, sphericalCircleCurve s ∈ umbilicalSlice 3 1 ![0, 0, 1, 0] (1 / Real.sqrt 2)) ∧
      ∃ (N : Fin 2 → ℝ → Fin 4 → ℝ) (κ : Fin 2 → ℝ → ℝ),
        IsRMFrameOn 1 sphericalCircleCurve N κ univ ∧
        ∃ (a : Fin 2 → ℝ) (σ : ℝ), a ≠ 0 ∧ ∀ s ∈ univ, ∑ i : Fin 2, a i * κ i s + σ = 0 := by
  have hcd : ContDiff ℝ 2 sphericalCircleCurve := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const
    · exact contDiff_const
  have hmemQ : ∀ s ∈ univ, sphericalCircleCurve s ∈ spaceFormQuadric 3 1 := fun s _ ↦ by
    refine ⟨?_, fun h ↦ by norm_num at h⟩
    rw [spaceFormInner_three_apply]
    dsimp only [sphericalCircleCurve]
    simp only [Matrix.cons_val]
    have hsq (x y : ℝ) : (x * y) * (x * y) = (x * x) * y ^ 2 := by ring
    rw [hsq, hsq, inv_sqrt_two_mul_self, mul_zero, add_zero]
    linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq (Real.sqrt 2 * s)
  have hunit : ∀ s ∈ univ,
      spaceFormInner 1 (deriv sphericalCircleCurve s) (deriv sphericalCircleCurve s) = 1 := by
    intro s _
    rw [(hasDerivAt_sphericalCircleCurve s).deriv, spaceFormInner_three_apply]
    simp only [Matrix.cons_val]
    linear_combination Real.sin_sq_add_cos_sq (Real.sqrt 2 * s)
  have hα : IsC2UnitSpeedCurveOn 1 sphericalCircleCurve univ :=
    ⟨isOpen_univ, isConnected_univ, hcd.contDiffOn, hmemQ, hunit⟩
  have hU : IsSpaceFormUmbilical 3 1 ![0, 0, 1, 0] (1 / Real.sqrt 2) := by
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · rw [spaceFormInner_three_apply]; norm_num
    · rw [abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))]
      have hgt : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      exact div_lt_one (Real.sqrt_pos.mpr zero_lt_two) |>.mpr hgt
  have hmem : ∀ s ∈ univ,
      sphericalCircleCurve s ∈ umbilicalSlice 3 1 ![0, 0, 1, 0] (1 / Real.sqrt 2) :=
    fun s hs ↦ ⟨hmemQ s hs, by
      rw [spaceFormInner_three_apply]; dsimp only [sphericalCircleCurve]
      simp only [Matrix.cons_val]; ring⟩
  exact ⟨hα, hU, hmem,
    (thm_1_5_umbilical_iff (Or.inr rfl) hα).mp ⟨![0, 0, 1, 0], 1 / Real.sqrt 2, hU, hmem⟩⟩

/-- The unit-speed Clifford helix in `𝕊³`:
`α(s) = (cos(√(2/5) s)/√2, sin(√(2/5) s)/√2, cos(2√(2/5) s)/√2, sin(2√(2/5) s)/√2)`. -/
@[expose] noncomputable def cliffordHelix (s : ℝ) : Fin 4 → ℝ :=
  ![(1 / Real.sqrt 2) * Real.cos (Real.sqrt (2 / 5) * s),
    (1 / Real.sqrt 2) * Real.sin (Real.sqrt (2 / 5) * s),
    (1 / Real.sqrt 2) * Real.cos (2 * Real.sqrt (2 / 5) * s),
    (1 / Real.sqrt 2) * Real.sin (2 * Real.sqrt (2 / 5) * s)]

/-- Definitional unfolding of `cliffordHelix`. -/
theorem cliffordHelix_def (s : ℝ) :
    cliffordHelix s =
      ![(1 / Real.sqrt 2) * Real.cos (Real.sqrt (2 / 5) * s),
        (1 / Real.sqrt 2) * Real.sin (Real.sqrt (2 / 5) * s),
        (1 / Real.sqrt 2) * Real.cos (2 * Real.sqrt (2 / 5) * s),
        (1 / Real.sqrt 2) * Real.sin (2 * Real.sqrt (2 / 5) * s)] :=
  rfl

/-- Coordinate `0` of `cliffordHelix s`. -/
@[simp, grind =]
theorem cliffordHelix_zero (s : ℝ) :
    cliffordHelix s 0 = (1 / Real.sqrt 2) * Real.cos (Real.sqrt (2 / 5) * s) :=
  rfl

/-- Coordinate `1` of `cliffordHelix s`. -/
@[simp, grind =]
theorem cliffordHelix_one (s : ℝ) :
    cliffordHelix s 1 = (1 / Real.sqrt 2) * Real.sin (Real.sqrt (2 / 5) * s) :=
  rfl

/-- Coordinate `2` of `cliffordHelix s`. -/
@[simp, grind =]
theorem cliffordHelix_two (s : ℝ) :
    cliffordHelix s 2 = (1 / Real.sqrt 2) * Real.cos (2 * Real.sqrt (2 / 5) * s) :=
  rfl

/-- Coordinate `3` of `cliffordHelix s`. -/
@[simp, grind =]
theorem cliffordHelix_three (s : ℝ) :
    cliffordHelix s 3 = (1 / Real.sqrt 2) * Real.sin (2 * Real.sqrt (2 / 5) * s) :=
  rfl

/-- `cliffordHelix` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_cliffordHelix : ContDiff ℝ ⊤ cliffordHelix := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Every point `cliffordHelix s` lies on the unit `3`-sphere `spaceFormQuadric 3 1`. -/
theorem cliffordHelix_mem_quadric (s : ℝ) : cliffordHelix s ∈ spaceFormQuadric 3 1 := by
  refine ⟨?_, fun h ↦ by norm_num at h⟩
  rw [spaceFormInner_three_apply]
  have hsq (x y : ℝ) : (x * y) * (x * y) = (x * x) * y ^ 2 := by ring
  simp only [cliffordHelix_zero, cliffordHelix_one, cliffordHelix_two, cliffordHelix_three]
  rw [one_mul, hsq, hsq, hsq, hsq, inv_sqrt_two_mul_self]
  linear_combination (1 / 2 : ℝ) *
    (Real.cos_sq_add_sin_sq (Real.sqrt (2 / 5) * s) +
      Real.cos_sq_add_sin_sq (2 * Real.sqrt (2 / 5) * s))

/-- First derivative formula for `cliffordHelix`. -/
theorem hasDerivAt_cliffordHelix (s : ℝ) :
    HasDerivAt cliffordHelix
      ![-(1 / Real.sqrt 2) * Real.sqrt (2 / 5) * Real.sin (Real.sqrt (2 / 5) * s),
        (1 / Real.sqrt 2) * Real.sqrt (2 / 5) * Real.cos (Real.sqrt (2 / 5) * s),
        -(2 / Real.sqrt 2) * Real.sqrt (2 / 5) * Real.sin (2 * Real.sqrt (2 / 5) * s),
        (2 / Real.sqrt 2) * Real.sqrt (2 / 5) * Real.cos (2 * Real.sqrt (2 / 5) * s)] s := by
  have h1 : HasDerivAt (fun u ↦ Real.sqrt (2 / 5) * u) (Real.sqrt (2 / 5)) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.sqrt (2 / 5))
  have h2 : HasDerivAt (fun u ↦ 2 * Real.sqrt (2 / 5) * u) (2 * Real.sqrt (2 / 5)) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.sqrt (2 / 5))
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · exact (((Real.hasDerivAt_cos (Real.sqrt (2 / 5) * s)).comp s h1).const_mul
      (1 / Real.sqrt 2)).congr_deriv (by ring)
  · exact (((Real.hasDerivAt_sin (Real.sqrt (2 / 5) * s)).comp s h1).const_mul
      (1 / Real.sqrt 2)).congr_deriv (by ring)
  · exact (((Real.hasDerivAt_cos (2 * Real.sqrt (2 / 5) * s)).comp s h2).const_mul
      (1 / Real.sqrt 2)).congr_deriv (by ring)
  · exact (((Real.hasDerivAt_sin (2 * Real.sqrt (2 / 5) * s)).comp s h2).const_mul
      (1 / Real.sqrt 2)).congr_deriv (by ring)

/-- Second derivative formula for `cliffordHelix`. -/
theorem hasDerivAt_deriv_cliffordHelix (s : ℝ) :
    HasDerivAt (deriv cliffordHelix)
      ![-(1 / Real.sqrt 2) * (2 / 5) * Real.cos (Real.sqrt (2 / 5) * s),
        -(1 / Real.sqrt 2) * (2 / 5) * Real.sin (Real.sqrt (2 / 5) * s),
        -(4 / Real.sqrt 2) * (2 / 5) * Real.cos (2 * Real.sqrt (2 / 5) * s),
        -(4 / Real.sqrt 2) * (2 / 5) * Real.sin (2 * Real.sqrt (2 / 5) * s)] s := by
  have hsqf : Real.sqrt (2 / 5) * Real.sqrt (2 / 5) = 2 / 5 := by
    rw [← sq, Real.sq_sqrt (by norm_num)]
  have h1 : HasDerivAt (fun u ↦ Real.sqrt (2 / 5) * u) (Real.sqrt (2 / 5)) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.sqrt (2 / 5))
  have h2 : HasDerivAt (fun u ↦ 2 * Real.sqrt (2 / 5) * u) (2 * Real.sqrt (2 / 5)) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.sqrt (2 / 5))
  have hev : deriv cliffordHelix = fun u ↦
      ![-(1 / Real.sqrt 2) * Real.sqrt (2 / 5) * Real.sin (Real.sqrt (2 / 5) * u),
        (1 / Real.sqrt 2) * Real.sqrt (2 / 5) * Real.cos (Real.sqrt (2 / 5) * u),
        -(2 / Real.sqrt 2) * Real.sqrt (2 / 5) * Real.sin (2 * Real.sqrt (2 / 5) * u),
        (2 / Real.sqrt 2) * Real.sqrt (2 / 5) * Real.cos (2 * Real.sqrt (2 / 5) * u)] :=
    funext fun u ↦ (hasDerivAt_cliffordHelix u).deriv
  rw [hev, hasDerivAt_pi]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · refine (((Real.hasDerivAt_sin (Real.sqrt (2 / 5) * s)).comp s h1).const_mul
      (-(1 / Real.sqrt 2) * Real.sqrt (2 / 5))).congr_deriv ?_
    linear_combination -(1 / Real.sqrt 2) * Real.cos (Real.sqrt (2 / 5) * s) * hsqf
  · refine (((Real.hasDerivAt_cos (Real.sqrt (2 / 5) * s)).comp s h1).const_mul
      ((1 / Real.sqrt 2) * Real.sqrt (2 / 5))).congr_deriv ?_
    linear_combination -(1 / Real.sqrt 2) * Real.sin (Real.sqrt (2 / 5) * s) * hsqf
  · refine (((Real.hasDerivAt_sin (2 * Real.sqrt (2 / 5) * s)).comp s h2).const_mul
      (-(2 / Real.sqrt 2) * Real.sqrt (2 / 5))).congr_deriv ?_
    linear_combination -(4 / Real.sqrt 2) * Real.cos (2 * Real.sqrt (2 / 5) * s) * hsqf
  · refine (((Real.hasDerivAt_cos (2 * Real.sqrt (2 / 5) * s)).comp s h2).const_mul
      ((2 / Real.sqrt 2) * Real.sqrt (2 / 5))).congr_deriv ?_
    linear_combination -(4 / Real.sqrt 2) * Real.sin (2 * Real.sqrt (2 / 5) * s) * hsqf

/-- `cliffordHelix` is a `C^2` unit-speed curve in `𝕊³` on all of `ℝ`. -/
theorem isC2UnitSpeedCurveOn_cliffordHelix : IsC2UnitSpeedCurveOn 1 cliffordHelix univ := by
  refine ⟨isOpen_univ, isConnected_univ, (contDiff_cliffordHelix.of_le (by simp)).contDiffOn,
    fun s _ ↦ cliffordHelix_mem_quadric s, fun s _ ↦ ?_⟩
  rw [(hasDerivAt_cliffordHelix s).deriv, spaceFormInner_three_apply]
  have hsqf : Real.sqrt (2 / 5) * Real.sqrt (2 / 5) = 2 / 5 := Real.mul_self_sqrt (by norm_num)
  have hdiv : (2 / Real.sqrt 2) * (2 / Real.sqrt 2) = 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two]; norm_num
  have hsq (a u : ℝ) : (a * u) * (a * u) = (a * a) * u ^ 2 := by ring
  have hc1 (a : ℝ) (ha : a * a = 1 / 2) :
      (a * Real.sqrt (2 / 5)) * (a * Real.sqrt (2 / 5)) = 1 / 5 := by
    calc (a * Real.sqrt (2 / 5)) * (a * Real.sqrt (2 / 5))
        = (a * a) * (Real.sqrt (2 / 5) * Real.sqrt (2 / 5)) := by ring
      _ = 1 / 5 := by rw [ha, hsqf]; norm_num
  have hc2 (a : ℝ) (ha : a * a = 2) :
      (a * Real.sqrt (2 / 5)) * (a * Real.sqrt (2 / 5)) = 4 / 5 := by
    calc (a * Real.sqrt (2 / 5)) * (a * Real.sqrt (2 / 5))
        = (a * a) * (Real.sqrt (2 / 5) * Real.sqrt (2 / 5)) := by ring
      _ = 4 / 5 := by rw [ha, hsqf]; norm_num
  have hn1 : (-(1 / Real.sqrt 2)) * (-(1 / Real.sqrt 2)) = 1 / 2 := by
    rw [neg_mul_neg, inv_sqrt_two_mul_self]
  have hn2 : (-(2 / Real.sqrt 2)) * (-(2 / Real.sqrt 2)) = 2 := by rw [neg_mul_neg, hdiv]
  simp only [Matrix.cons_val]
  rw [hsq (-(1 / Real.sqrt 2) * Real.sqrt (2 / 5)),
    hsq (1 / Real.sqrt 2 * Real.sqrt (2 / 5)),
    hsq (-(2 / Real.sqrt 2) * Real.sqrt (2 / 5)),
    mul_assoc 1, hsq (2 / Real.sqrt 2 * Real.sqrt (2 / 5)),
    hc1 _ hn1, hc1 _ inv_sqrt_two_mul_self, hc2 _ hn2, hc2 _ hdiv]
  linear_combination (1 / 5 : ℝ) * Real.sin_sq_add_cos_sq (Real.sqrt (2 / 5) * s) +
    (4 / 5 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.sqrt (2 / 5) * s)

/-- `cliffordHelix` is everywhere non-geodesic in `𝕊³`, with squared geodesic curvature `9 / 25`
(norm `3 / 5`). -/
theorem spaceFormCovDeriv_cliffordHelix_norm_sq (s : ℝ) :
    spaceFormInner 1 (spaceFormCovDeriv 1 cliffordHelix (deriv cliffordHelix) s)
      (spaceFormCovDeriv 1 cliffordHelix (deriv cliffordHelix) s) = 9 / 25 := by
  have hcov := isC2UnitSpeedCurveOn_cliffordHelix.spaceFormCovDeriv_deriv_eq (mem_univ s)
  rw [hcov, (hasDerivAt_deriv_cliffordHelix s).deriv, spaceFormInner_three_apply]
  simp only [Pi.add_apply, one_smul, cliffordHelix_zero, cliffordHelix_one,
    cliffordHelix_two, cliffordHelix_three, Matrix.cons_val]
  have h1 (u : ℝ) : (-(1 / Real.sqrt 2) * (2 / 5) * u + 1 / Real.sqrt 2 * u) *
      (-(1 / Real.sqrt 2) * (2 / 5) * u + 1 / Real.sqrt 2 * u) =
      (9 / 25 : ℝ) * (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * u ^ 2 := by ring
  have h2 (u : ℝ) : (-(4 / Real.sqrt 2) * (2 / 5) * u + 1 / Real.sqrt 2 * u) *
      (-(4 / Real.sqrt 2) * (2 / 5) * u + 1 / Real.sqrt 2 * u) =
      (9 / 25 : ℝ) * (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * u ^ 2 := by ring
  rw [h1, h1, h2, mul_assoc 1, h2, inv_sqrt_two_mul_self]
  linear_combination (9 / 50 : ℝ) *
    (Real.cos_sq_add_sin_sq (Real.sqrt (2 / 5) * s) +
      Real.cos_sq_add_sin_sq (2 * Real.sqrt (2 / 5) * s))

/-- `cliffordHelix` is non-geodesic at every point. -/
theorem spaceFormCovDeriv_cliffordHelix_ne_zero (s : ℝ) :
    spaceFormCovDeriv 1 cliffordHelix (deriv cliffordHelix) s ≠ 0 := by
  intro h0
  have h9 := spaceFormCovDeriv_cliffordHelix_norm_sq s
  rw [h0, spaceFormInner_zero_left] at h9
  norm_num at h9

/-- Any hyperplane `⟨·, aVec⟩₁ = σ'` containing `cliffordHelix` must have `aVec = 0` and
`σ' = 0`. -/
theorem cliffordHelix_mem_umbilicalSlice_eq_zero {aVec : Fin 4 → ℝ} {σ' : ℝ}
    (hmem : ∀ s : ℝ, cliffordHelix s ∈ umbilicalSlice 3 1 aVec σ') :
    aVec = 0 ∧ σ' = 0 := by
  let freq : ℝ := Real.sqrt (2 / 5)
  have hfreq : freq ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let r : ℝ := 1 / Real.sqrt 2
  have hr : r ≠ 0 := (one_div_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)).ne'
  have heq : ∀ s : ℝ, spaceFormInner 1 (cliffordHelix s) aVec = σ' := fun s ↦ (hmem s).2
  have h0 := heq 0
  have h1 := heq (Real.pi / freq)
  have h2 := heq ((Real.pi / 2) / freq)
  have h3 := heq (-(Real.pi / 2) / freq)
  have h4 := heq ((Real.pi / 4) / freq)
  rw [spaceFormInner_three_apply] at h0 h1 h2 h3 h4
  simp only [cliffordHelix_zero, cliffordHelix_one, cliffordHelix_two, cliffordHelix_three,
    one_mul] at h0 h1 h2 h3 h4
  have hw (k : ℝ) : Real.sqrt (2 / 5) * (k / freq) = k := by
    dsimp only [freq]; field_simp [hfreq]
  have h2w (k : ℝ) : 2 * Real.sqrt (2 / 5) * (k / freq) = 2 * k := by
    rw [mul_assoc, hw k]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, zero_mul, add_zero] at h0
  simp only [hw, h2w, Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.sin_two_pi, mul_neg_one,
    mul_zero, zero_mul, add_zero, mul_one] at h1
  simp only [hw, h2w, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, mul_zero, zero_mul, zero_add, mul_one,
    mul_neg_one, add_zero] at h2
  simp only [hw, h2w, show 2 * (-(Real.pi / 2)) = -Real.pi by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, neg_zero, mul_zero,
    zero_mul, zero_add, mul_neg_one, add_zero] at h3
  change r * aVec 0 + r * aVec 2 = σ' at h0
  change (-r) * aVec 0 + r * aVec 2 = σ' at h1
  change r * aVec 1 + (-r) * aVec 2 = σ' at h2
  change (-r) * aVec 1 + (-r) * aVec 2 = σ' at h3
  have ha0 : aVec 0 = 0 := mul_left_cancel₀ hr (by linarith)
  have ha1 : aVec 1 = 0 := mul_left_cancel₀ hr (by linarith)
  have ha2 : aVec 2 = 0 := mul_left_cancel₀ hr (by linarith)
  have hσ : σ' = 0 := by linarith
  simp only [ha0, ha1, ha2, hσ, h2w, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one] at h4
  have ha3 : aVec 3 = 0 := mul_left_cancel₀ hr (by linarith)
  refine ⟨?_, hσ⟩
  ext i; fin_cases i <;> assumption

/-- Erratum counterexample: the unit-speed Clifford helix in `𝕊³` admits an RM frame `(N, κ)`
satisfying `∑ i, a i * κ i s + σ = 0` with `a = 0, σ = 0`, yet `cliffordHelix` does not lie in
any hyperplane slice `umbilicalSlice 3 1 aVec σ'` with `aVec ≠ 0` (and in particular does not lie
in any totally umbilical hypersurface). -/
theorem cliffordHelix_not_umbilical_counterexample :
    ∃ (N : Fin 2 → ℝ → Fin 4 → ℝ) (κ : Fin 2 → ℝ → ℝ),
      IsRMFrameOn 1 cliffordHelix N κ univ ∧
      (∀ s ∈ univ, ∑ i : Fin 2, (0 : Fin 2 → ℝ) i * κ i s + 0 = 0) ∧
      (¬ ∃ (aVec : Fin 4 → ℝ) (σ' : ℝ),
        aVec ≠ 0 ∧ ∀ s ∈ univ, cliffordHelix s ∈ umbilicalSlice 3 1 aVec σ') ∧
      (¬ ∃ (aVec : Fin 4 → ℝ) (σ' : ℝ),
        IsSpaceFormUmbilical 3 1 aVec σ' ∧
        ∀ s ∈ univ, cliffordHelix s ∈ umbilicalSlice 3 1 aVec σ') := by
  obtain ⟨N, κ, hRM⟩ := exists_isRMFrameOn (Or.inr rfl) isC2UnitSpeedCurveOn_cliffordHelix
  refine ⟨N, κ, hRM, fun s _ ↦ by simp, ?_, ?_⟩
  · rintro ⟨aVec, σ', hne, hmem⟩
    exact hne (cliffordHelix_mem_umbilicalSlice_eq_zero (fun s ↦ hmem s (mem_univ s))).1
  · rintro ⟨aVec, σ', hU, hmem⟩
    exact hU.ne_zero (cliffordHelix_mem_umbilicalSlice_eq_zero (fun s ↦ hmem s (mem_univ s))).1

end WitnessesAndCounterexamples

end Papers.arxiv_2411_19501
