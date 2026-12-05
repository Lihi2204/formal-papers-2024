module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Core Definitions and Sobolev Carriers for One-Dimensional Coefficient Inverse Problems

Defines the classical space-time regularity class `C^{1,2}([0, T] × [0, ℓ]; E)`, the linear
evolution operators `L_P`, iterated time derivatives, entrywise matrix regularity predicates,
and the `H³(0, ℓ)` admissible initial-data sets `AdmissibleSetReal` (`(1.1)`) and
`AdmissibleSetComplex` backed by `TauCeti.Wkp` and `TauCeti.W1p.intervalRepresentativeL`.

## Main declarations

* `Papers.«arxiv-2407.12205».dt`, `dx`, `dxx`: first-order time, first-order space, and
  second-order space derivatives within closed intervals `[0, T]` and `[0, ℓ]`.
* `Papers.«arxiv-2407.12205».IsC12On`: classical `C^{1,2}([0, T] × [0, ℓ]; E)` regularity.
* `Papers.«arxiv-2407.12205».evolutionOp`, `scalarEvolutionOp`: linear evolution operators
  `σ ∂_t u - ∂_x^2 u + P(x) u`.
* `Papers.«arxiv-2407.12205».iteratedTimeDeriv`: higher-order time derivatives `∂_t^j u`.
* `Papers.«arxiv-2407.12205».IsC1MatrixOn`, `IsC0MatrixOn`: entrywise `C¹([0, ℓ])` and
  `C⁰([0, ℓ])` matrix potential regularity.
* `Papers.«arxiv-2407.12205».Wkp3Real`, `Wkp3Complex`, `AdmissibleSetReal`,
  `AdmissibleSetComplex`: Sobolev `H³(0, ℓ)` admissible sets `(1.1)`.

## Source correspondence

* `main.tex` (Section 1, lines 170–285, 356–359, 474–509):
  - `L_P(x, D) u`: `evolutionOp`, `scalarEvolutionOp`.
  - `C^{1,2}([0, T] × [0, ℓ])`: `IsC12On`.
  - `(1.1)` admissible set `𝒜`: `AdmissibleSetReal`, `AdmissibleSetComplex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Classical Space-Time Derivatives and `C^{1,2}` Regularity -/

section SpaceTimeDerivs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First time derivative `∂_t u(t, x)` taken within the closed interval `[0, T]`. -/
def dt (T : ℝ) (u : ℝ → ℝ → E) (t x : ℝ) : E :=
  derivWithin (fun τ ↦ u τ x) (Icc 0 T) t

/-- First spatial derivative `∂_x u(t, x)` taken within the closed interval `[0, ℓ]`. -/
def dx (ℓ : ℝ) (u : ℝ → ℝ → E) (t x : ℝ) : E :=
  derivWithin (fun y ↦ u t y) (Icc 0 ℓ) x

/-- Second spatial derivative `∂_x^2 u(t, x)` taken within the closed interval `[0, ℓ]`. -/
def dxx (ℓ : ℝ) (u : ℝ → ℝ → E) (t x : ℝ) : E :=
  derivWithin (fun y ↦ dx ℓ u t y) (Icc 0 ℓ) x

theorem dt_def (T : ℝ) (u : ℝ → ℝ → E) (t x : ℝ) :
    dt T u t x = derivWithin (fun τ ↦ u τ x) (Icc 0 T) t := by rfl

theorem dx_def (ℓ : ℝ) (u : ℝ → ℝ → E) (t x : ℝ) :
    dx ℓ u t x = derivWithin (fun y ↦ u t y) (Icc 0 ℓ) x := by rfl

theorem dxx_def (ℓ : ℝ) (u : ℝ → ℝ → E) (t x : ℝ) :
    dxx ℓ u t x = derivWithin (fun y ↦ dx ℓ u t y) (Icc 0 ℓ) x := by rfl

@[simp]
theorem dt_zero (T t x : ℝ) : dt T (0 : ℝ → ℝ → E) t x = 0 := by
  simp [dt_def]

@[simp]
theorem dx_zero (ℓ t x : ℝ) : dx ℓ (0 : ℝ → ℝ → E) t x = 0 := by
  simp [dx_def]

@[simp]
theorem dxx_zero (ℓ t x : ℝ) : dxx ℓ (0 : ℝ → ℝ → E) t x = 0 := by
  simp [dxx_def]

@[simp]
theorem dt_const (T : ℝ) (c : E) (t x : ℝ) :
    dt T (fun _ _ ↦ c) t x = 0 := by
  simp [dt_def]

@[simp]
theorem dx_const (ℓ : ℝ) (c : E) (t x : ℝ) :
    dx ℓ (fun _ _ ↦ c) t x = 0 := by
  simp [dx_def]

@[simp]
theorem dxx_const (ℓ : ℝ) (c : E) (t x : ℝ) :
    dxx ℓ (fun _ _ ↦ c) t x = 0 := by
  simp [dxx_def]

/-- Equality of two functions on `[0, T] × [0, ℓ]` implies equality of `dt`. -/
theorem dt_congr_Icc {T ℓ : ℝ} {u v : ℝ → ℝ → E}
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, u t x = v t x)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dt T u t x = dt T v t x := by
  simp only [dt_def]
  exact derivWithin_congr (fun τ hτ ↦ h τ hτ x hx) (h t ht x hx)

/-- Equality of two functions on `[0, T] × [0, ℓ]` implies equality of `dx`. -/
theorem dx_congr_Icc {T ℓ : ℝ} {u v : ℝ → ℝ → E}
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, u t x = v t x)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dx ℓ u t x = dx ℓ v t x := by
  simp only [dx_def]
  exact derivWithin_congr (fun y hy ↦ h t ht y hy) (h t ht x hx)

/-- Equality of two functions on `[0, T] × [0, ℓ]` implies equality of `dxx`. -/
theorem dxx_congr_Icc {T ℓ : ℝ} {u v : ℝ → ℝ → E}
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, u t x = v t x)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dxx ℓ u t x = dxx ℓ v t x := by
  simp only [dxx_def]
  exact derivWithin_congr (fun y hy ↦ dx_congr_Icc h ht hy) (dx_congr_Icc h ht hx)

/-- `IsC12On T ℓ u` expresses classical regularity `u ∈ C^{1,2}([0, T] × [0, ℓ]; E)`: `u`,
`∂_t u`, `∂_x u`, and `∂_x^2 u` exist on `[0, T] × [0, ℓ]` and are jointly continuous. -/
def IsC12On (T ℓ : ℝ) (u : ℝ → ℝ → E) : Prop :=
  ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 ℓ) ∧
  (∀ x ∈ Icc 0 ℓ, DifferentiableOn ℝ (fun t ↦ u t x) (Icc 0 T)) ∧
  (∀ t ∈ Icc 0 T, DifferentiableOn ℝ (fun x ↦ u t x) (Icc 0 ℓ)) ∧
  (∀ t ∈ Icc 0 T, DifferentiableOn ℝ (fun x ↦ dx ℓ u t x) (Icc 0 ℓ)) ∧
  ContinuousOn (Function.uncurry (dt T u)) (Icc 0 T ×ˢ Icc 0 ℓ) ∧
  ContinuousOn (Function.uncurry (dx ℓ u)) (Icc 0 T ×ˢ Icc 0 ℓ) ∧
  ContinuousOn (Function.uncurry (dxx ℓ u)) (Icc 0 T ×ˢ Icc 0 ℓ)

theorem isC12On_def (T ℓ : ℝ) (u : ℝ → ℝ → E) :
    IsC12On T ℓ u = (ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 ℓ) ∧
      (∀ x ∈ Icc 0 ℓ, DifferentiableOn ℝ (fun t ↦ u t x) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, DifferentiableOn ℝ (fun x ↦ u t x) (Icc 0 ℓ)) ∧
      (∀ t ∈ Icc 0 T, DifferentiableOn ℝ (fun x ↦ dx ℓ u t x) (Icc 0 ℓ)) ∧
      ContinuousOn (Function.uncurry (dt T u)) (Icc 0 T ×ˢ Icc 0 ℓ) ∧
      ContinuousOn (Function.uncurry (dx ℓ u)) (Icc 0 T ×ˢ Icc 0 ℓ) ∧
      ContinuousOn (Function.uncurry (dxx ℓ u)) (Icc 0 T ×ˢ Icc 0 ℓ)) := by rfl

theorem isC12On_iff {T ℓ : ℝ} {u : ℝ → ℝ → E} :
    IsC12On T ℓ u ↔
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 ℓ) ∧
      (∀ x ∈ Icc 0 ℓ, DifferentiableOn ℝ (fun t ↦ u t x) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, DifferentiableOn ℝ (fun x ↦ u t x) (Icc 0 ℓ)) ∧
      (∀ t ∈ Icc 0 T, DifferentiableOn ℝ (fun x ↦ dx ℓ u t x) (Icc 0 ℓ)) ∧
      ContinuousOn (Function.uncurry (dt T u)) (Icc 0 T ×ˢ Icc 0 ℓ) ∧
      ContinuousOn (Function.uncurry (dx ℓ u)) (Icc 0 T ×ˢ Icc 0 ℓ) ∧
      ContinuousOn (Function.uncurry (dxx ℓ u)) (Icc 0 T ×ˢ Icc 0 ℓ) := by rfl

theorem IsC12On.continuousOn {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u) :
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 ℓ) := hu.1

theorem IsC12On.differentiableOn_t {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    DifferentiableOn ℝ (fun t ↦ u t x) (Icc 0 T) := hu.2.1 x hx

theorem IsC12On.differentiableOn_x {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    DifferentiableOn ℝ (fun x ↦ u t x) (Icc 0 ℓ) := hu.2.2.1 t ht

theorem IsC12On.differentiableOn_dx {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    DifferentiableOn ℝ (fun x ↦ dx ℓ u t x) (Icc 0 ℓ) := hu.2.2.2.1 t ht

theorem IsC12On.continuousOn_dt {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u) :
    ContinuousOn (Function.uncurry (dt T u)) (Icc 0 T ×ˢ Icc 0 ℓ) := hu.2.2.2.2.1

theorem IsC12On.continuousOn_dx {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u) :
    ContinuousOn (Function.uncurry (dx ℓ u)) (Icc 0 T ×ˢ Icc 0 ℓ) := hu.2.2.2.2.2.1

theorem IsC12On.continuousOn_dxx {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u) :
    ContinuousOn (Function.uncurry (dxx ℓ u)) (Icc 0 T ×ˢ Icc 0 ℓ) := hu.2.2.2.2.2.2

/-- Within `[0, T]`, `u(·, x)` has derivative `dt T u t x` at every `t ∈ [0, T]`. -/
theorem IsC12On.hasDerivWithinAt_t {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun τ ↦ u τ x) (dt T u t x) (Icc 0 T) t :=
  (hu.differentiableOn_t hx t ht).hasDerivWithinAt

/-- Within `[0, ℓ]`, `u(t, ·)` has derivative `dx ℓ u t x` at every `x ∈ [0, ℓ]`. -/
theorem IsC12On.hasDerivWithinAt_x {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun y ↦ u t y) (dx ℓ u t x) (Icc 0 ℓ) x :=
  (hu.differentiableOn_x ht x hx).hasDerivWithinAt

/-- Within `[0, ℓ]`, `dx ℓ u t` has derivative `dxx ℓ u t x` at every `x ∈ [0, ℓ]`. -/
theorem IsC12On.hasDerivWithinAt_dx {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun y ↦ dx ℓ u t y) (dxx ℓ u t x) (Icc 0 ℓ) x :=
  (hu.differentiableOn_dx ht x hx).hasDerivWithinAt

/-- At an interior time `t ∈ (0, T)`, `u(·, x)` has two-sided derivative `dt T u t x`. -/
theorem IsC12On.hasDerivAt_t {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t x : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Icc 0 ℓ) :
    HasDerivAt (fun τ ↦ u τ x) (dt T u t x) t :=
  (hu.hasDerivWithinAt_t (Ioo_subset_Icc_self ht) hx).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- At an interior point `x ∈ (0, ℓ)`, `u(t, ·)` has two-sided derivative `dx ℓ u t x`. -/
theorem IsC12On.hasDerivAt_x {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Ioo 0 ℓ) :
    HasDerivAt (fun y ↦ u t y) (dx ℓ u t x) x :=
  (hu.hasDerivWithinAt_x ht (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- At an interior point `x ∈ (0, ℓ)`, `dx ℓ u t` has two-sided derivative `dxx ℓ u t x`. -/
theorem IsC12On.hasDerivAt_dx {T ℓ : ℝ} {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Ioo 0 ℓ) :
    HasDerivAt (fun y ↦ dx ℓ u t y) (dxx ℓ u t x) x :=
  (hu.hasDerivWithinAt_dx ht (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- For fixed `t ∈ [0, T]`, `u t` is `C²` on `[0, ℓ]` when `0 < ℓ`. -/
theorem IsC12On.contDiffOn_x {T ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ 2 (fun x ↦ u t x) (Icc 0 ℓ) := by
  have hudiff := uniqueDiffOn_Icc hℓ
  have hcont2 : ContinuousOn (fun x ↦ dxx ℓ u t x) (Icc 0 ℓ) :=
    hu.continuousOn_dxx.comp (Continuous.continuousOn (Continuous.prodMk_right t))
      (fun x hx ↦ ⟨ht, hx⟩)
  have hc1 : ContDiffOn ℝ 1 (fun x ↦ dx ℓ u t x) (Icc 0 ℓ) :=
    (contDiffOn_one_iff_derivWithin hudiff).mpr
      ⟨hu.differentiableOn_dx ht, hcont2.congr (fun _ _ ↦ rfl)⟩
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [h2, contDiffOn_succ_iff_derivWithin hudiff]
  refine ⟨hu.differentiableOn_x ht, fun h ↦ False.elim (by simp at h), ?_⟩
  exact hc1.congr (fun x _ ↦ rfl)

/-- `IsC12On` transfers to any function agreeing with `u` on `[0, T] × [0, ℓ]`. -/
theorem IsC12On.of_eqOn {T ℓ : ℝ} {u v : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, u t x = v t x) :
    IsC12On T ℓ v := by
  have hc0 : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hu.continuousOn.congr (fun p hp ↦ (h p.1 hp.1 p.2 hp.2).symm)
  have hdt : ContinuousOn (Function.uncurry (dt T v)) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hu.continuousOn_dt.congr (fun p hp ↦ (dt_congr_Icc h hp.1 hp.2).symm)
  have hdx : ContinuousOn (Function.uncurry (dx ℓ v)) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hu.continuousOn_dx.congr (fun p hp ↦ (dx_congr_Icc h hp.1 hp.2).symm)
  have hdxx : ContinuousOn (Function.uncurry (dxx ℓ v)) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hu.continuousOn_dxx.congr (fun p hp ↦ (dxx_congr_Icc h hp.1 hp.2).symm)
  refine ⟨hc0, ?_, ?_, ?_, hdt, hdx, hdxx⟩
  · intro x hx
    exact (hu.differentiableOn_t hx).congr (fun t ht ↦ (h t ht x hx).symm)
  · intro t ht
    exact (hu.differentiableOn_x ht).congr (fun x hx ↦ (h t ht x hx).symm)
  · intro t ht
    exact (hu.differentiableOn_dx ht).congr (fun x hx ↦ (dx_congr_Icc h ht hx).symm)

/-- The zero function belongs to `C^{1,2}([0, T] × [0, ℓ]; E)`. -/
theorem IsC12On.zero (T ℓ : ℝ) : IsC12On T ℓ (0 : ℝ → ℝ → E) := by
  refine ⟨continuousOn_const, fun _ _ ↦ differentiableOn_const 0,
    fun _ _ ↦ differentiableOn_const 0, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact (differentiableOn_const (0 : E)).congr (fun x _ ↦ by simp)
  · exact (continuousOn_const (c := (0 : E))).congr (fun p _ ↦ by simp [Function.uncurry])
  · exact (continuousOn_const (c := (0 : E))).congr (fun p _ ↦ by simp [Function.uncurry])
  · exact (continuousOn_const (c := (0 : E))).congr (fun p _ ↦ by simp [Function.uncurry])

/-- Constant functions belong to `C^{1,2}([0, T] × [0, ℓ]; E)`. -/
theorem IsC12On.const (T ℓ : ℝ) (c : E) : IsC12On T ℓ (fun _ _ ↦ c) := by
  refine ⟨continuousOn_const, fun _ _ ↦ differentiableOn_const c,
    fun _ _ ↦ differentiableOn_const c, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact (differentiableOn_const (0 : E)).congr (fun x _ ↦ by simp)
  · exact (continuousOn_const (c := (0 : E))).congr (fun p _ ↦ by simp [Function.uncurry])
  · exact (continuousOn_const (c := (0 : E))).congr (fun p _ ↦ by simp [Function.uncurry])
  · exact (continuousOn_const (c := (0 : E))).congr (fun p _ ↦ by simp [Function.uncurry])

/-- Time derivative of a sum of `IsC12On` functions. -/
theorem IsC12On.dt_add {T ℓ : ℝ} (hT : 0 < T) {u v : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) (hv : IsC12On T ℓ v)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dt T (u + v) t x = dt T u t x + dt T v t x :=
  ((hu.hasDerivWithinAt_t ht hx).add (hv.hasDerivWithinAt_t ht hx)).derivWithin
    (uniqueDiffOn_Icc hT t ht)

/-- Spatial first derivative of a sum of `IsC12On` functions. -/
theorem IsC12On.dx_add {T ℓ : ℝ} (hℓ : 0 < ℓ) {u v : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) (hv : IsC12On T ℓ v)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dx ℓ (u + v) t x = dx ℓ u t x + dx ℓ v t x :=
  ((hu.hasDerivWithinAt_x ht hx).add (hv.hasDerivWithinAt_x ht hx)).derivWithin
    (uniqueDiffOn_Icc hℓ x hx)

/-- Spatial second derivative of a sum of `IsC12On` functions. -/
theorem IsC12On.dxx_add {T ℓ : ℝ} (hℓ : 0 < ℓ) {u v : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) (hv : IsC12On T ℓ v)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dxx ℓ (u + v) t x = dxx ℓ u t x + dxx ℓ v t x := by
  have heq : ∀ y ∈ Icc 0 ℓ, dx ℓ (u + v) t y = dx ℓ u t y + dx ℓ v t y :=
    fun y hy ↦ hu.dx_add hℓ hv ht hy
  simp only [dxx_def]
  rw [derivWithin_congr heq (heq x hx)]
  exact ((hu.hasDerivWithinAt_dx ht hx).add (hv.hasDerivWithinAt_dx ht hx)).derivWithin
    (uniqueDiffOn_Icc hℓ x hx)

/-- Time derivative of a negated `IsC12On` function. -/
theorem IsC12On.dt_neg {T ℓ : ℝ} (hT : 0 < T) {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dt T (-u) t x = -dt T u t x :=
  (hu.hasDerivWithinAt_t ht hx).neg.derivWithin (uniqueDiffOn_Icc hT t ht)

/-- Spatial first derivative of a negated `IsC12On` function. -/
theorem IsC12On.dx_neg {T ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dx ℓ (-u) t x = -dx ℓ u t x :=
  (hu.hasDerivWithinAt_x ht hx).neg.derivWithin (uniqueDiffOn_Icc hℓ x hx)

/-- Spatial second derivative of a negated `IsC12On` function. -/
theorem IsC12On.dxx_neg {T ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dxx ℓ (-u) t x = -dxx ℓ u t x := by
  have heq : ∀ y ∈ Icc 0 ℓ, dx ℓ (-u) t y = -dx ℓ u t y :=
    fun y hy ↦ hu.dx_neg hℓ ht hy
  simp only [dxx_def]
  rw [derivWithin_congr heq (heq x hx)]
  exact (hu.hasDerivWithinAt_dx ht hx).neg.derivWithin (uniqueDiffOn_Icc hℓ x hx)

/-- Time derivative of a difference of `IsC12On` functions. -/
theorem IsC12On.dt_sub {T ℓ : ℝ} (hT : 0 < T) {u v : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) (hv : IsC12On T ℓ v)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dt T (u - v) t x = dt T u t x - dt T v t x :=
  ((hu.hasDerivWithinAt_t ht hx).sub (hv.hasDerivWithinAt_t ht hx)).derivWithin
    (uniqueDiffOn_Icc hT t ht)

/-- Spatial first derivative of a difference of `IsC12On` functions. -/
theorem IsC12On.dx_sub {T ℓ : ℝ} (hℓ : 0 < ℓ) {u v : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) (hv : IsC12On T ℓ v)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dx ℓ (u - v) t x = dx ℓ u t x - dx ℓ v t x :=
  ((hu.hasDerivWithinAt_x ht hx).sub (hv.hasDerivWithinAt_x ht hx)).derivWithin
    (uniqueDiffOn_Icc hℓ x hx)

/-- Spatial second derivative of a difference of `IsC12On` functions. -/
theorem IsC12On.dxx_sub {T ℓ : ℝ} (hℓ : 0 < ℓ) {u v : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) (hv : IsC12On T ℓ v)
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dxx ℓ (u - v) t x = dxx ℓ u t x - dxx ℓ v t x := by
  have heq : ∀ y ∈ Icc 0 ℓ, dx ℓ (u - v) t y = dx ℓ u t y - dx ℓ v t y :=
    fun y hy ↦ hu.dx_sub hℓ hv ht hy
  simp only [dxx_def]
  rw [derivWithin_congr heq (heq x hx)]
  exact ((hu.hasDerivWithinAt_dx ht hx).sub (hv.hasDerivWithinAt_dx ht hx)).derivWithin
    (uniqueDiffOn_Icc hℓ x hx)

/-- Sum of two `C^{1,2}` functions is `C^{1,2}`. -/
theorem IsC12On.add {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {u v : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) (hv : IsC12On T ℓ v) : IsC12On T ℓ (u + v) := by
  refine ⟨hu.continuousOn.add hv.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hu.differentiableOn_t hx).add (hv.differentiableOn_t hx)
  · intro t ht
    exact (hu.differentiableOn_x ht).add (hv.differentiableOn_x ht)
  · intro t ht
    exact ((hu.differentiableOn_dx ht).add (hv.differentiableOn_dx ht)).congr
      (fun x hx ↦ hu.dx_add hℓ hv ht hx)
  · exact (hu.continuousOn_dt.add hv.continuousOn_dt).congr
      (fun p hp ↦ hu.dt_add hT hv hp.1 hp.2)
  · exact (hu.continuousOn_dx.add hv.continuousOn_dx).congr
      (fun p hp ↦ hu.dx_add hℓ hv hp.1 hp.2)
  · exact (hu.continuousOn_dxx.add hv.continuousOn_dxx).congr
      (fun p hp ↦ hu.dxx_add hℓ hv hp.1 hp.2)

/-- Negation of a `C^{1,2}` function is `C^{1,2}`. -/
theorem IsC12On.neg {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {u : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) : IsC12On T ℓ (-u) := by
  refine ⟨hu.continuousOn.neg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hu.differentiableOn_t hx).neg
  · intro t ht
    exact (hu.differentiableOn_x ht).neg
  · intro t ht
    exact (hu.differentiableOn_dx ht).neg.congr (fun x hx ↦ hu.dx_neg hℓ ht hx)
  · exact hu.continuousOn_dt.neg.congr (fun p hp ↦ hu.dt_neg hT hp.1 hp.2)
  · exact hu.continuousOn_dx.neg.congr (fun p hp ↦ hu.dx_neg hℓ hp.1 hp.2)
  · exact hu.continuousOn_dxx.neg.congr (fun p hp ↦ hu.dxx_neg hℓ hp.1 hp.2)

/-- Difference of two `C^{1,2}` functions is `C^{1,2}`. -/
theorem IsC12On.sub {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {u v : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) (hv : IsC12On T ℓ v) : IsC12On T ℓ (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hT hℓ (hv.neg hT hℓ)

/-- Constant scalar multiple of a `C^{1,2}` function is `C^{1,2}`. -/
theorem IsC12On.smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) (c : 𝕜) {u : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u) : IsC12On T ℓ (c • u) := by
  have hdt : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T (c • u) t x = c • dt T u t x := by
    intro t ht x hx
    exact (HasDerivWithinAt.const_smul c (hu.hasDerivWithinAt_t ht hx)).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  have hdx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ (c • u) t x = c • dx ℓ u t x := by
    intro t ht x hx
    exact (HasDerivWithinAt.const_smul c (hu.hasDerivWithinAt_x ht hx)).derivWithin
      (uniqueDiffOn_Icc hℓ x hx)
  have hdxx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dxx ℓ (c • u) t x = c • dxx ℓ u t x := by
    intro t ht x hx
    have heq : ∀ y ∈ Icc 0 ℓ, dx ℓ (c • u) t y = c • dx ℓ u t y := fun y hy ↦ hdx t ht y hy
    simp only [dxx_def]
    rw [derivWithin_congr heq (heq x hx)]
    exact (HasDerivWithinAt.const_smul c (hu.hasDerivWithinAt_dx ht hx)).derivWithin
      (uniqueDiffOn_Icc hℓ x hx)
  refine ⟨continuousOn_const.smul hu.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hu.differentiableOn_t hx).const_smul c
  · intro t ht
    exact (hu.differentiableOn_x ht).const_smul c
  · intro t ht
    exact ((hu.differentiableOn_dx ht).const_smul c).congr (fun x hx ↦ hdx t ht x hx)
  · exact (continuousOn_const.smul hu.continuousOn_dt).congr
      (fun p hp ↦ hdt p.1 hp.1 p.2 hp.2)
  · exact (continuousOn_const.smul hu.continuousOn_dx).congr
      (fun p hp ↦ hdx p.1 hp.1 p.2 hp.2)
  · exact (continuousOn_const.smul hu.continuousOn_dxx).congr
      (fun p hp ↦ hdxx p.1 hp.1 p.2 hp.2)

/-- Restriction of `IsC12On` to a smaller closed rectangle `[0, T'] × [0, ℓ'] ⊆ [0, T] × [0, ℓ]`,
together with invariance of `dt`, `dx`, and `dxx` on `[0, T'] × [0, ℓ']`. -/
theorem IsC12On.mono_rectangle {T T' ℓ ℓ' : ℝ} (hT' : 0 < T') (hℓ' : 0 < ℓ')
    (hTT' : T' ≤ T) (hℓℓ' : ℓ' ≤ ℓ) {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u) :
    IsC12On T' ℓ' u ∧
    (∀ t ∈ Icc 0 T', ∀ x ∈ Icc 0 ℓ', dt T' u t x = dt T u t x) ∧
    (∀ t ∈ Icc 0 T', ∀ x ∈ Icc 0 ℓ', dx ℓ' u t x = dx ℓ u t x) ∧
    (∀ t ∈ Icc 0 T', ∀ x ∈ Icc 0 ℓ', dxx ℓ' u t x = dxx ℓ u t x) := by
  have hsubT : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hTT'
  have hsubL : Icc 0 ℓ' ⊆ Icc 0 ℓ := Icc_subset_Icc_right hℓℓ'
  have hsubR : Icc 0 T' ×ˢ Icc 0 ℓ' ⊆ Icc 0 T ×ˢ Icc 0 ℓ := prod_mono hsubT hsubL
  have hdt : ∀ t ∈ Icc 0 T', ∀ x ∈ Icc 0 ℓ', dt T' u t x = dt T u t x := by
    intro t ht x hx
    exact ((hu.hasDerivWithinAt_t (hsubT ht) (hsubL hx)).mono hsubT).derivWithin
      (uniqueDiffOn_Icc hT' t ht)
  have hdx : ∀ t ∈ Icc 0 T', ∀ x ∈ Icc 0 ℓ', dx ℓ' u t x = dx ℓ u t x := by
    intro t ht x hx
    exact ((hu.hasDerivWithinAt_x (hsubT ht) (hsubL hx)).mono hsubL).derivWithin
      (uniqueDiffOn_Icc hℓ' x hx)
  have hdxx : ∀ t ∈ Icc 0 T', ∀ x ∈ Icc 0 ℓ', dxx ℓ' u t x = dxx ℓ u t x := by
    intro t ht x hx
    simp only [dxx_def]
    rw [derivWithin_congr (fun y hy ↦ hdx t ht y hy) (hdx t ht x hx)]
    exact ((hu.hasDerivWithinAt_dx (hsubT ht) (hsubL hx)).mono hsubL).derivWithin
      (uniqueDiffOn_Icc hℓ' x hx)
  refine ⟨⟨hu.continuousOn.mono hsubR, ?_, ?_, ?_, ?_, ?_, ?_⟩, hdt, hdx, hdxx⟩
  · intro x hx
    exact (hu.differentiableOn_t (hsubL hx)).mono hsubT
  · intro t ht
    exact (hu.differentiableOn_x (hsubT ht)).mono hsubL
  · intro t ht
    exact ((hu.differentiableOn_dx (hsubT ht)).mono hsubL).congr (fun x hx ↦ hdx t ht x hx)
  · exact (hu.continuousOn_dt.mono hsubR).congr (fun p hp ↦ hdt p.1 hp.1 p.2 hp.2)
  · exact (hu.continuousOn_dx.mono hsubR).congr (fun p hp ↦ hdx p.1 hp.1 p.2 hp.2)
  · exact (hu.continuousOn_dxx.mono hsubR).congr (fun p hp ↦ hdxx p.1 hp.1 p.2 hp.2)

/-- Spatial translation `v t η = u t (η + a)` preserves `IsC12On` when `[a, a + ℓ'] ⊆ [0, ℓ]`. -/
theorem IsC12On.shift_x {T ℓ ℓ' a : ℝ} (hℓ' : 0 < ℓ') (ha0 : 0 ≤ a) (haℓ : a + ℓ' ≤ ℓ)
    {u : ℝ → ℝ → E} (hu : IsC12On T ℓ u) :
    let v : ℝ → ℝ → E := fun t η ↦ u t (η + a)
    IsC12On T ℓ' v ∧
    (∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dt T v t η = dt T u t (η + a)) ∧
    (∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dx ℓ' v t η = dx ℓ u t (η + a)) ∧
    (∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dxx ℓ' v t η = dxx ℓ u t (η + a)) := by
  intro v
  have hmaps : MapsTo (fun η ↦ η + a) (Icc 0 ℓ') (Icc 0 ℓ) :=
    fun η hη ↦ ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hmapsR : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2 + a)) (Icc 0 T ×ˢ Icc 0 ℓ')
      (Icc 0 T ×ˢ Icc 0 ℓ) :=
    fun p hp ↦ ⟨hp.1, hmaps hp.2⟩
  have hcontR : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + a)) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hadd : ∀ η : ℝ, HasDerivWithinAt (fun y ↦ y + a) 1 (Icc 0 ℓ') η := fun η ↦
    ((hasDerivAt_id η).add_const a).hasDerivWithinAt
  have hdt : ∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dt T v t η = dt T u t (η + a) := fun _ _ _ _ ↦ rfl
  have hdx : ∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dx ℓ' v t η = dx ℓ u t (η + a) := by
    intro t ht η hη
    have hc := (hu.hasDerivWithinAt_x ht (hmaps hη)).scomp η (hadd η) hmaps
    rw [dx_def]
    simpa only [v, Function.comp_def, one_smul] using hc.derivWithin (uniqueDiffOn_Icc hℓ' η hη)
  have hdxx : ∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dxx ℓ' v t η = dxx ℓ u t (η + a) := by
    intro t ht η hη
    simp only [dxx_def]
    rw [derivWithin_congr (fun y hy ↦ hdx t ht y hy) (hdx t ht η hη)]
    have hc := (hu.hasDerivWithinAt_dx ht (hmaps hη)).scomp η (hadd η) hmaps
    simpa only [dxx_def, Function.comp_def, one_smul] using
      hc.derivWithin (uniqueDiffOn_Icc hℓ' η hη)
  refine ⟨⟨hu.continuousOn.comp hcontR.continuousOn hmapsR, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hdt, hdx, hdxx⟩
  · intro η hη
    exact hu.differentiableOn_t (hmaps hη)
  · intro t ht
    exact (hu.differentiableOn_x ht).comp (differentiableOn_id.add_const a) hmaps
  · intro t ht
    have hcomp : DifferentiableOn ℝ (fun η ↦ dx ℓ u t (η + a)) (Icc 0 ℓ') :=
      (hu.differentiableOn_dx ht).comp (differentiableOn_id.add_const a) hmaps
    exact hcomp.congr (fun η hη ↦ hdx t ht η hη)
  · exact hu.continuousOn_dt.comp hcontR.continuousOn hmapsR
  · exact (hu.continuousOn_dx.comp hcontR.continuousOn hmapsR).congr
      (fun p hp ↦ hdx p.1 hp.1 p.2 hp.2)
  · exact (hu.continuousOn_dxx.comp hcontR.continuousOn hmapsR).congr
      (fun p hp ↦ hdxx p.1 hp.1 p.2 hp.2)

end SpaceTimeDerivs

section SpatialGauge

/-- Product `w t x = c x * u t x` of a `C²([0, ℓ]; ℂ)` spatial factor and `u ∈ C^{1,2}` belongs
to `C^{1,2}([0, T] × [0, ℓ]; ℂ)`, with explicit derivative formulas. -/
theorem IsC12On.mul_spatial {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Icc 0 ℓ)) {u : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u) :
    let c' : ℝ → ℂ := derivWithin c (Icc 0 ℓ)
    let c'' : ℝ → ℂ := derivWithin c' (Icc 0 ℓ)
    let w : ℝ → ℝ → ℂ := fun t x ↦ c x * u t x
    IsC12On T ℓ w ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T w t x = c x * dt T u t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ w t x = c' x * u t x + c x * dx ℓ u t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dxx ℓ w t x = c'' x * u t x + 2 * c' x * dx ℓ u t x + c x * dxx ℓ u t x) := by
  intro c' c'' w
  have hudiff := uniqueDiffOn_Icc hℓ
  have hc0_diff : DifferentiableOn ℝ c (Icc 0 ℓ) := hc.differentiableOn (by norm_num)
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have hc1_contDiff : ContDiffOn ℝ 1 c' (Icc 0 ℓ) :=
    ((contDiffOn_succ_iff_derivWithin hudiff).mp (h2 ▸ hc)).2.2
  have hc1_diff : DifferentiableOn ℝ c' (Icc 0 ℓ) := hc1_contDiff.differentiableOn one_ne_zero
  have hc0_cont : ContinuousOn c (Icc 0 ℓ) := hc.continuousOn
  have hc1_cont : ContinuousOn c' (Icc 0 ℓ) := hc1_contDiff.continuousOn
  have hc2_cont : ContinuousOn c'' (Icc 0 ℓ) :=
    ((contDiffOn_one_iff_derivWithin hudiff).mp hc1_contDiff).2
  have hdt : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T w t x = c x * dt T u t x := by
    intro t ht x hx
    exact ((hu.hasDerivWithinAt_t ht hx).const_mul (c x)).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  have hdx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ w t x = c' x * u t x + c x * dx ℓ u t x := by
    intro t ht x hx
    exact ((hc0_diff x hx).hasDerivWithinAt.mul (hu.hasDerivWithinAt_x ht hx)).derivWithin
      (hudiff x hx)
  have hdxx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dxx ℓ w t x = c'' x * u t x + 2 * c' x * dx ℓ u t x + c x * dxx ℓ u t x := by
    intro t ht x hx
    have h1 := (hc1_diff x hx).hasDerivWithinAt.mul (hu.hasDerivWithinAt_x ht hx)
    have h2 := (hc0_diff x hx).hasDerivWithinAt.mul (hu.hasDerivWithinAt_dx ht hx)
    have hsum := h1.add h2
    have hd : derivWithin (fun y ↦ dx ℓ w t y) (Icc 0 ℓ) x =
        c'' x * u t x + c' x * dx ℓ u t x + (c' x * dx ℓ u t x + c x * dxx ℓ u t x) := by
      rw [derivWithin_congr (fun y hy ↦ hdx t ht y hy) (hdx t ht x hx)]
      exact hsum.derivWithin (hudiff x hx)
    rw [dxx_def (u := w)]
    exact hd.trans (by ring)
  have hc0_prod : ContinuousOn (fun p : ℝ × ℝ ↦ c p.2) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hc0_cont.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hc1_prod : ContinuousOn (fun p : ℝ × ℝ ↦ c' p.2) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hc1_cont.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hc2_prod : ContinuousOn (fun p : ℝ × ℝ ↦ c'' p.2) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hc2_cont.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  refine ⟨⟨hc0_prod.mul hu.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩, hdt, hdx, hdxx⟩
  · intro x hx
    exact (differentiableOn_const (c x)).mul (hu.differentiableOn_t hx)
  · intro t ht
    exact hc0_diff.mul (hu.differentiableOn_x ht)
  · intro t ht
    have hdiff : DifferentiableOn ℝ (fun x ↦ c' x * u t x + c x * dx ℓ u t x) (Icc 0 ℓ) :=
      (hc1_diff.mul (hu.differentiableOn_x ht)).add (hc0_diff.mul (hu.differentiableOn_dx ht))
    exact hdiff.congr (fun x hx ↦ hdx t ht x hx)
  · exact (hc0_prod.mul hu.continuousOn_dt).congr
      (fun p hp ↦ hdt p.1 hp.1 p.2 hp.2)
  · exact ((hc1_prod.mul hu.continuousOn).add (hc0_prod.mul hu.continuousOn_dx)).congr
      (fun p hp ↦ hdx p.1 hp.1 p.2 hp.2)
  · have hsum_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ c'' p.2 * u p.1 p.2 + 2 * c' p.2 * dx ℓ u p.1 p.2 +
          c p.2 * dxx ℓ u p.1 p.2) (Icc 0 T ×ˢ Icc 0 ℓ) :=
      ((hc2_prod.mul hu.continuousOn).add
        ((continuousOn_const.mul hc1_prod).mul hu.continuousOn_dx)).add
        (hc0_prod.mul hu.continuousOn_dxx)
    exact hsum_cont.congr (fun p hp ↦ hdxx p.1 hp.1 p.2 hp.2)

end SpatialGauge

/-! ### 2. Vector Components, Scalar Bridges, and PDE Operators -/

section VectorAndPDE

private lemma hasDerivWithinAt_pi_iff {ι : Type*} {f : ℝ → ι → ℂ} {f' : ι → ℂ}
    {s : Set ℝ} {x : ℝ} :
    HasDerivWithinAt f f' s x ↔ ∀ i, HasDerivWithinAt (fun y ↦ f y i) (f' i) s x := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have heq : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext i; simp
  rw [heq]
  exact hasFDerivWithinAt_pi (φ := fun i y ↦ f y i)

/-- For `u : ℝ → ℝ → (Fin N → ℂ)`, `dt`, `dx`, and `dxx` compute entrywise when differentiable. -/
theorem IsC12On.dt_apply {T ℓ : ℝ} {N : ℕ} {u : ℝ → ℝ → (Fin N → ℂ)}
    (hu : ∀ i, IsC12On T ℓ (fun t x ↦ u t x i))
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) (i : Fin N) :
    dt T u t x i = dt T (fun τ y ↦ u τ y i) t x := by
  have hpi : HasDerivWithinAt (fun τ ↦ u τ x) (fun j ↦ dt T (fun τ y ↦ u τ y j) t x)
      (Icc 0 T) t :=
    hasDerivWithinAt_pi_iff.2 (fun j ↦ (hu j).hasDerivWithinAt_t ht hx)
  by_cases hTu : UniqueDiffWithinAt ℝ (Icc 0 T) t
  · simpa only [dt_def] using congrFun (hpi.derivWithin hTu) i
  · simp only [dt_def, derivWithin]
    rw [fderivWithin_zero_of_not_uniqueDiffWithinAt hTu,
      fderivWithin_zero_of_not_uniqueDiffWithinAt hTu]
    simp

theorem IsC12On.dx_apply {T ℓ : ℝ} {N : ℕ} {u : ℝ → ℝ → (Fin N → ℂ)}
    (hu : ∀ i, IsC12On T ℓ (fun t x ↦ u t x i))
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) (i : Fin N) :
    dx ℓ u t x i = dx ℓ (fun τ y ↦ u τ y i) t x := by
  have hpi : HasDerivWithinAt (fun y ↦ u t y) (fun j ↦ dx ℓ (fun τ y ↦ u τ y j) t x)
      (Icc 0 ℓ) x :=
    hasDerivWithinAt_pi_iff.2 (fun j ↦ (hu j).hasDerivWithinAt_x ht hx)
  by_cases hLu : UniqueDiffWithinAt ℝ (Icc 0 ℓ) x
  · simpa only [dx_def] using congrFun (hpi.derivWithin hLu) i
  · simp only [dx_def, derivWithin]
    rw [fderivWithin_zero_of_not_uniqueDiffWithinAt hLu,
      fderivWithin_zero_of_not_uniqueDiffWithinAt hLu]
    simp

theorem IsC12On.dxx_apply {T ℓ : ℝ} {N : ℕ} {u : ℝ → ℝ → (Fin N → ℂ)}
    (hu : ∀ i, IsC12On T ℓ (fun t x ↦ u t x i))
    {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) (i : Fin N) :
    dxx ℓ u t x i = dxx ℓ (fun τ y ↦ u τ y i) t x := by
  have hpi : HasDerivWithinAt (fun y ↦ dx ℓ u t y)
      (fun j ↦ dxx ℓ (fun τ y ↦ u τ y j) t x) (Icc 0 ℓ) x := by
    refine (hasDerivWithinAt_pi_iff.2 (fun j ↦ (hu j).hasDerivWithinAt_dx ht hx)).congr
      (fun y hy ↦ funext (fun j ↦ IsC12On.dx_apply hu ht hy j))
      (funext (fun j ↦ IsC12On.dx_apply hu ht hx j))
  by_cases hLu : UniqueDiffWithinAt ℝ (Icc 0 ℓ) x
  · simpa only [dxx_def] using congrFun (hpi.derivWithin hLu) i
  · simp only [dxx_def, derivWithin]
    rw [fderivWithin_zero_of_not_uniqueDiffWithinAt hLu,
      fderivWithin_zero_of_not_uniqueDiffWithinAt hLu]
    simp

/-- `IsC12On` for `Fin N → ℂ` holds if and only if every coordinate component is `IsC12On`. -/
theorem isC12On_pi_iff {T ℓ : ℝ} {N : ℕ} {u : ℝ → ℝ → (Fin N → ℂ)} :
    IsC12On T ℓ u ↔ ∀ i : Fin N, IsC12On T ℓ (fun t x ↦ u t x i) := by
  constructor
  · intro hu i
    have hdt : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
        dt T (fun τ y ↦ u τ y i) t x = dt T u t x i := by
      intro t ht x hx
      have hd := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) i
        |>.hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt_t ht hx))
      by_cases hTu : UniqueDiffWithinAt ℝ (Icc 0 T) t
      · simpa only [dt_def, Function.comp_def, ContinuousLinearMap.proj_apply] using
          hd.derivWithin hTu
      · simp only [dt_def, derivWithin]
        rw [fderivWithin_zero_of_not_uniqueDiffWithinAt hTu,
          fderivWithin_zero_of_not_uniqueDiffWithinAt hTu]
        simp
    have hdx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
        dx ℓ (fun τ y ↦ u τ y i) t x = dx ℓ u t x i := by
      intro t ht x hx
      have hd := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) i
        |>.hasFDerivAt.comp_hasDerivWithinAt x (hu.hasDerivWithinAt_x ht hx))
      by_cases hLu : UniqueDiffWithinAt ℝ (Icc 0 ℓ) x
      · simpa only [dx_def, Function.comp_def, ContinuousLinearMap.proj_apply] using
          hd.derivWithin hLu
      · simp only [dx_def, derivWithin]
        rw [fderivWithin_zero_of_not_uniqueDiffWithinAt hLu,
          fderivWithin_zero_of_not_uniqueDiffWithinAt hLu]
        simp
    have hdxx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
        dxx ℓ (fun τ y ↦ u τ y i) t x = dxx ℓ u t x i := by
      intro t ht x hx
      have hd := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) i
        |>.hasFDerivAt.comp_hasDerivWithinAt x (hu.hasDerivWithinAt_dx ht hx))
      simp only [dxx_def]
      rw [derivWithin_congr (fun y hy ↦ hdx t ht y hy) (hdx t ht x hx)]
      by_cases hLu : UniqueDiffWithinAt ℝ (Icc 0 ℓ) x
      · simpa only [dxx_def, Function.comp_def, ContinuousLinearMap.proj_apply] using
          hd.derivWithin hLu
      · simp only [derivWithin]
        rw [fderivWithin_zero_of_not_uniqueDiffWithinAt hLu,
          fderivWithin_zero_of_not_uniqueDiffWithinAt hLu]
        simp
    refine ⟨continuousOn_pi.mp hu.continuousOn i, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact differentiableOn_pi.mp (hu.differentiableOn_t hx) i
    · intro t ht
      exact differentiableOn_pi.mp (hu.differentiableOn_x ht) i
    · intro t ht
      exact (differentiableOn_pi.mp (hu.differentiableOn_dx ht) i).congr
        (fun x hx ↦ hdx t ht x hx)
    · exact (continuousOn_pi.mp hu.continuousOn_dt i).congr
        (fun p hp ↦ hdt p.1 hp.1 p.2 hp.2)
    · exact (continuousOn_pi.mp hu.continuousOn_dx i).congr
        (fun p hp ↦ hdx p.1 hp.1 p.2 hp.2)
    · exact (continuousOn_pi.mp hu.continuousOn_dxx i).congr
        (fun p hp ↦ hdxx p.1 hp.1 p.2 hp.2)
  · intro hu
    refine ⟨continuousOn_pi.mpr (fun i ↦ (hu i).continuousOn), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact differentiableOn_pi.mpr (fun i ↦ (hu i).differentiableOn_t hx)
    · intro t ht
      exact differentiableOn_pi.mpr (fun i ↦ (hu i).differentiableOn_x ht)
    · intro t ht
      have hdiff : DifferentiableOn ℝ
          (fun x (i : Fin N) ↦ dx ℓ (fun τ y ↦ u τ y i) t x) (Icc 0 ℓ) :=
        differentiableOn_pi.mpr (fun i ↦ (hu i).differentiableOn_dx ht)
      exact hdiff.congr (fun x hx ↦ funext (fun i ↦ IsC12On.dx_apply hu ht hx i))
    · exact (continuousOn_pi.mpr (fun i ↦ (hu i).continuousOn_dt)).congr
        (fun p hp ↦ funext (fun i ↦ IsC12On.dt_apply hu hp.1 hp.2 i))
    · exact (continuousOn_pi.mpr (fun i ↦ (hu i).continuousOn_dx)).congr
        (fun p hp ↦ funext (fun i ↦ IsC12On.dx_apply hu hp.1 hp.2 i))
    · exact (continuousOn_pi.mpr (fun i ↦ (hu i).continuousOn_dxx)).congr
        (fun p hp ↦ funext (fun i ↦ IsC12On.dxx_apply hu hp.1 hp.2 i))

/-- The linear evolution operator `L_P(x, D) u = σ ∂_t u - ∂_x^2 u + P(x) u` for `N × N`
systems. -/
def evolutionOp {N : ℕ} (σ : ℂ) (T ℓ : ℝ) (P : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (u : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) : Fin N → ℂ :=
  σ • dt T u t x - dxx ℓ u t x + P x *ᵥ u t x

theorem evolutionOp_def {N : ℕ} (σ : ℂ) (T ℓ : ℝ) (P : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (u : ℝ → ℝ → (Fin N → ℂ)) (t x : ℝ) :
    evolutionOp σ T ℓ P u t x = σ • dt T u t x - dxx ℓ u t x + P x *ᵥ u t x := by rfl

/-- The scalar (`N = 1`) evolution operator `σ ∂_t u - ∂_x^2 u + P(x) u`. -/
def scalarEvolutionOp (σ : ℂ) (T ℓ : ℝ) (P : ℝ → ℂ) (u : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  σ * dt T u t x - dxx ℓ u t x + P x * u t x

theorem scalarEvolutionOp_def (σ : ℂ) (T ℓ : ℝ) (P : ℝ → ℂ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    scalarEvolutionOp σ T ℓ P u t x = σ * dt T u t x - dxx ℓ u t x + P x * u t x := by rfl

/-- Embedding of scalar functions into `(Fin 1 → ℂ)`-valued functions. -/
def toVec1 (u : ℝ → ℝ → ℂ) (t x : ℝ) : Fin 1 → ℂ :=
  fun _ ↦ u t x

/-- Scalar potential as a `1 × 1` matrix potential. -/
def toScalarMatrix (P : ℝ → ℂ) (x : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of (fun _ _ ↦ P x)

@[simp]
theorem toVec1_apply (u : ℝ → ℝ → ℂ) (t x : ℝ) (i : Fin 1) : toVec1 u t x i = u t x := by rfl

@[simp]
theorem toScalarMatrix_apply (P : ℝ → ℂ) (x : ℝ) (i j : Fin 1) :
    toScalarMatrix P x i j = P x := by rfl

/-- Scalar `IsC12On` transfers directly to `toVec1 u`. -/
theorem IsC12On.toVec1 {T ℓ : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u) :
    IsC12On T ℓ (toVec1 u) :=
  isC12On_pi_iff.mpr (fun _ ↦ hu)

/-- `evolutionOp` on `toVec1 u` matches `scalarEvolutionOp` entrywise. -/
theorem evolutionOp_toVec1_eq {σ : ℂ} {T ℓ : ℝ} {P : ℝ → ℂ} {u : ℝ → ℝ → ℂ}
    (hu : IsC12On T ℓ u) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) (i : Fin 1) :
    evolutionOp σ T ℓ (toScalarMatrix P) (toVec1 u) t x i =
      scalarEvolutionOp σ T ℓ P u t x := by
  have hpi : ∀ j : Fin 1, IsC12On T ℓ (fun τ y ↦ toVec1 u τ y j) := fun _ ↦ hu
  rw [evolutionOp_def, scalarEvolutionOp_def]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    IsC12On.dt_apply hpi ht hx, IsC12On.dxx_apply hpi ht hx,
    Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
    toScalarMatrix_apply, toVec1_apply]

/-- Iterated time derivative `∂_t^j u` taken within `[0, T]`. -/
def iteratedTimeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) : ℕ → (ℝ → ℝ → E) → (ℝ → ℝ → E)
  | 0, u => u
  | j + 1, u => dt T (iteratedTimeDeriv T j u)

@[simp]
theorem iteratedTimeDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (u : ℝ → ℝ → E) :
    iteratedTimeDeriv T 0 u = u := by rfl

@[simp]
theorem iteratedTimeDeriv_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (j : ℕ) (u : ℝ → ℝ → E) :
    iteratedTimeDeriv T (j + 1) u = dt T (iteratedTimeDeriv T j u) := by rfl

/-- `iteratedTimeDeriv T j u t x` equals `iteratedDerivWithin j (u · x) (Icc 0 T) t`. -/
theorem iteratedTimeDeriv_eq_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ) (j : ℕ) (u : ℝ → ℝ → E) (t x : ℝ) :
    iteratedTimeDeriv T j u t x = iteratedDerivWithin j (fun τ ↦ u τ x) (Icc 0 T) t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
      simp only [iteratedTimeDeriv_succ, dt_def, iteratedDerivWithin_succ]
      exact derivWithin_congr (fun τ _ ↦ ih τ) (ih t)

/-- Entrywise `C¹([0, ℓ])` regularity for matrix-valued potentials. -/
def IsC1MatrixOn {N : ℕ} (ℓ : ℝ) (P : ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j : Fin N, ContDiffOn ℝ 1 (fun x ↦ P x i j) (Icc 0 ℓ)

/-- Entrywise `C⁰([0, ℓ])` continuity for matrix-valued potentials. -/
def IsC0MatrixOn {N : ℕ} (ℓ : ℝ) (P : ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j : Fin N, ContinuousOn (fun x ↦ P x i j) (Icc 0 ℓ)

theorem isC1MatrixOn_def {N : ℕ} (ℓ : ℝ) (P : ℝ → Matrix (Fin N) (Fin N) ℂ) :
    IsC1MatrixOn ℓ P = ∀ i j : Fin N, ContDiffOn ℝ 1 (fun x ↦ P x i j) (Icc 0 ℓ) := by rfl

theorem isC0MatrixOn_def {N : ℕ} (ℓ : ℝ) (P : ℝ → Matrix (Fin N) (Fin N) ℂ) :
    IsC0MatrixOn ℓ P = ∀ i j : Fin N, ContinuousOn (fun x ↦ P x i j) (Icc 0 ℓ) := by rfl

theorem IsC1MatrixOn.isC0MatrixOn {N : ℕ} {ℓ : ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hP : IsC1MatrixOn ℓ P) : IsC0MatrixOn ℓ P :=
  fun i j ↦ (hP i j).continuousOn

section MatrixNorm
open scoped Matrix.Norms.Operator

/-- Under `Matrix.Norms.Operator`, `IsC0MatrixOn ℓ P` implies continuity on `[0, ℓ]`. -/
theorem IsC0MatrixOn.continuousOn_linftyOp {N : ℕ} {ℓ : ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hP : IsC0MatrixOn ℓ P) :
    ContinuousOn P (Icc 0 ℓ) := by
  intro x hx
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx]
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hentry : ∀ i j : Fin N, ∀ᶠ y : Icc 0 ℓ in 𝓝 ⟨x, hx⟩,
      ‖P y i j - P x i j‖ < ε / ((N : ℝ) + 1) := fun i j ↦ by
    have hc : ContinuousAt (fun y : Icc 0 ℓ ↦ P y i j) ⟨x, hx⟩ :=
      (continuousWithinAt_iff_continuousAt_domRestrict _ hx).mp (hP i j x hx)
    simpa only [dist_eq_norm] using
      Metric.eventually_nhds_iff.mpr ((Metric.continuousAt_iff.mp hc) (ε / ((N : ℝ) + 1))
        (by positivity))
  have hall : ∀ᶠ y : Icc 0 ℓ in 𝓝 ⟨x, hx⟩, ∀ i j : Fin N,
      ‖P y i j - P x i j‖ < ε / ((N : ℝ) + 1) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    exact hentry i
  rw [Filter.Eventually, Metric.mem_nhds_iff] at hall
  obtain ⟨δ, hδpos, hδ⟩ := hall
  refine ⟨δ, hδpos, fun {y} hy ↦ ?_⟩
  have hy' := hδ hy
  have hnorm_le : ‖P y - P x‖ ≤ (N : ℝ) * (ε / ((N : ℝ) + 1)) := by
    rw [Matrix.linfty_opNorm_def]
    have hsup : (Finset.univ.sup fun i : Fin N ↦ ∑ j : Fin N, ‖(P y - P x) i j‖₊) ≤
        ⟨(N : ℝ) * (ε / ((N : ℝ) + 1)), by positivity⟩ := by
      refine Finset.sup_le fun i _ ↦ ?_
      have hsum : (∑ j : Fin N, (‖(P y - P x) i j‖₊ : ℝ)) ≤ (N : ℝ) * (ε / ((N : ℝ) + 1)) := by
        have hle : ∀ j : Fin N, (‖(P y - P x) i j‖₊ : ℝ) ≤ ε / ((N : ℝ) + 1) := fun j ↦ by
          change ‖P y i j - P x i j‖ ≤ ε / ((N : ℝ) + 1)
          exact (hy' i j).le
        calc (∑ j : Fin N, (‖(P y - P x) i j‖₊ : ℝ))
            ≤ ∑ _j : Fin N, (ε / ((N : ℝ) + 1)) := Finset.sum_le_sum fun j _ ↦ hle j
          _ = (N : ℝ) * (ε / ((N : ℝ) + 1)) := by simp
      exact_mod_cast hsum
    exact_mod_cast hsup
  change dist (P y) (P x) < ε
  rw [dist_eq_norm]
  calc ‖P y - P x‖ ≤ (N : ℝ) * (ε / ((N : ℝ) + 1)) := hnorm_le
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end MatrixNorm

/-- If `evolutionOp σ T ℓ P u = 0` on `(0, T) × (0, ℓ)` with `u ∈ C^{1,2}` and continuous `P`,
it vanishes on `[0, T] × [0, ℓ]`. -/
theorem evolutionOp_eqOn_Icc_of_Ioo {N : ℕ} {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {P : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC0MatrixOn ℓ P) {u : ℝ → ℝ → (Fin N → ℂ)}
    (hu : IsC12On T ℓ u)
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P u t x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, evolutionOp σ T ℓ P u t x = 0 := by
  have hcont : ContinuousOn (Function.uncurry (evolutionOp σ T ℓ P u)) (Icc 0 T ×ˢ Icc 0 ℓ) := by
    have hmul : ContinuousOn (fun p : ℝ × ℝ ↦ P p.2 *ᵥ u p.1 p.2) (Icc 0 T ×ˢ Icc 0 ℓ) := by
      refine continuousOn_pi.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      have hsum : ∀ s : Finset (Fin N), ContinuousOn
          (fun p : ℝ × ℝ ↦ ∑ j ∈ s, P p.2 i j * u p.1 p.2 j) (Icc 0 T ×ˢ Icc 0 ℓ) := by
        intro s
        refine Finset.induction_on s (by simpa using (continuousOn_const (c := (0 : ℂ)))) ?_
        intro a s ha ih
        simp only [Finset.sum_insert ha]
        have hp : ContinuousOn (fun p : ℝ × ℝ ↦ P p.2 i a) (Icc 0 T ×ˢ Icc 0 ℓ) :=
          (hP i a).comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
        have hu_a : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 a) (Icc 0 T ×ˢ Icc 0 ℓ) :=
          continuousOn_pi.mp hu.continuousOn a
        exact (hp.mul hu_a).add ih
      exact hsum Finset.univ
    exact (((continuousOn_const (c := σ)).smul hu.continuousOn_dt).sub
      hu.continuousOn_dxx).add hmul |>.congr (fun _ _ ↦ rfl)
  have hclosure : Icc 0 T ×ˢ Icc 0 ℓ ⊆ closure (Ioo 0 T ×ˢ Ioo 0 ℓ) := by
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hℓ.ne]
  have hsub : EqOn (Function.uncurry (evolutionOp σ T ℓ P u)) 0 (Ioo 0 T ×ˢ Ioo 0 ℓ) :=
    fun p hp ↦ hsol p.1 hp.1 p.2 hp.2
  have hzero : EqOn (Function.uncurry (evolutionOp σ T ℓ P u)) 0 (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hsub.of_subset_closure hcont continuousOn_const
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hclosure
  intro t ht x hx
  exact hzero (mk_mem_prod ht hx)

/-- Scalar version of `evolutionOp_eqOn_Icc_of_Ioo`. -/
theorem scalarEvolutionOp_eqOn_Icc_of_Ioo {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {P : ℝ → ℂ} (hP : ContinuousOn P (Icc 0 ℓ)) {u : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u)
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ P u t x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, scalarEvolutionOp σ T ℓ P u t x = 0 := by
  have hcont : ContinuousOn (Function.uncurry (scalarEvolutionOp σ T ℓ P u))
      (Icc 0 T ×ˢ Icc 0 ℓ) := by
    have hPprod : ContinuousOn (fun p : ℝ × ℝ ↦ P p.2) (Icc 0 T ×ˢ Icc 0 ℓ) :=
      hP.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    exact (((continuousOn_const (c := σ)).mul hu.continuousOn_dt).sub
      hu.continuousOn_dxx).add (hPprod.mul hu.continuousOn) |>.congr (fun _ _ ↦ rfl)
  have hclosure : Icc 0 T ×ˢ Icc 0 ℓ ⊆ closure (Ioo 0 T ×ˢ Ioo 0 ℓ) := by
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hℓ.ne]
  have hsub : EqOn (Function.uncurry (scalarEvolutionOp σ T ℓ P u)) 0 (Ioo 0 T ×ˢ Ioo 0 ℓ) :=
    fun p hp ↦ hsol p.1 hp.1 p.2 hp.2
  have hzero : EqOn (Function.uncurry (scalarEvolutionOp σ T ℓ P u)) 0 (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hsub.of_subset_closure hcont continuousOn_const
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hclosure
  intro t ht x hx
  exact hzero (mk_mem_prod ht hx)

end VectorAndPDE

/-! ### 3. Sobolev `H³(0, ℓ)` Admissible Sets `(1.1)` via `TauCeti.Wkp` -/

section AdmissibleSet

open TauCeti

/-- Real Sobolev space `H³(0, ℓ) = W^{3, 2}(0, ℓ)` backed by `TauCeti.Wkp`. -/
abbrev Wkp3Real (ℓ : ℝ) : Type :=
  Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 3

/-- Canonical continuous representative of `a ∈ H³(0, ℓ)` on `[0, ℓ]`. -/
def wkp3RealRep {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Real ℓ) : C(Icc 0 ℓ, ℝ) :=
  W1p.intervalRepresentativeL hℓ (Wkp.firstOrder 1 (Wkp.lowerOrder 2 a))

/-- Canonical continuous derivative representative `a'` of `a ∈ H³(0, ℓ)` on `[0, ℓ]`. -/
def wkp3RealDerivRep {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Real ℓ) : C(Icc 0 ℓ, ℝ) :=
  Wkp.derivIntervalRepresentativeL hℓ (Wkp.lowerOrder 2 a)

theorem wkp3RealRep_def {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Real ℓ) :
    wkp3RealRep hℓ a = W1p.intervalRepresentativeL hℓ (Wkp.firstOrder 1 (Wkp.lowerOrder 2 a)) := by
  rfl

theorem wkp3RealDerivRep_def {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Real ℓ) :
    wkp3RealDerivRep hℓ a = Wkp.derivIntervalRepresentativeL hℓ (Wkp.lowerOrder 2 a) := by
  rfl

/-- Real admissible initial-data set `𝒜 = { a ∈ H³(0, ℓ) : a'(0) = 0, a > 0 on [0, ℓ] }`
from `(1.1)`. -/
def AdmissibleSetReal {ℓ : ℝ} (hℓ : 0 < ℓ) : Set (Wkp3Real ℓ) :=
  { a : Wkp3Real ℓ |
    wkp3RealDerivRep hℓ a ⟨0, left_mem_Icc.mpr hℓ.le⟩ = 0 ∧
    ∀ x : Icc 0 ℓ, 0 < wkp3RealRep hℓ a x }

theorem mem_admissibleSetReal_iff {ℓ : ℝ} (hℓ : 0 < ℓ) {a : Wkp3Real ℓ} :
    a ∈ AdmissibleSetReal hℓ ↔
      wkp3RealDerivRep hℓ a ⟨0, left_mem_Icc.mpr hℓ.le⟩ = 0 ∧
      ∀ x : Icc 0 ℓ, 0 < wkp3RealRep hℓ a x := by
  rfl

/-- Complex Sobolev space `H³(0, ℓ; ℂ)` represented by real and imaginary `Wkp3Real` parts. -/
@[ext]
structure Wkp3Complex (ℓ : ℝ) where
  /-- Real part in `H³(0, ℓ)`. -/
  re : Wkp3Real ℓ
  /-- Imaginary part in `H³(0, ℓ)`. -/
  im : Wkp3Real ℓ

/-- Canonical continuous representative of `a ∈ H³(0, ℓ; ℂ)` on `[0, ℓ]`. -/
def wkp3ComplexRep {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Complex ℓ) : C(Icc 0 ℓ, ℂ) where
  toFun x := (wkp3RealRep hℓ a.re x : ℂ) + Complex.I * (wkp3RealRep hℓ a.im x : ℂ)
  continuous_toFun :=
    (Complex.continuous_ofReal.comp (wkp3RealRep hℓ a.re).continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (wkp3RealRep hℓ a.im).continuous))

/-- Canonical continuous derivative representative `a'` of `a ∈ H³(0, ℓ; ℂ)` on `[0, ℓ]`. -/
def wkp3ComplexDerivRep {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Complex ℓ) : C(Icc 0 ℓ, ℂ) where
  toFun x := (wkp3RealDerivRep hℓ a.re x : ℂ) + Complex.I * (wkp3RealDerivRep hℓ a.im x : ℂ)
  continuous_toFun :=
    (Complex.continuous_ofReal.comp (wkp3RealDerivRep hℓ a.re).continuous).add
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (wkp3RealDerivRep hℓ a.im).continuous))

@[simp]
theorem wkp3ComplexRep_apply {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Complex ℓ) (x : Icc 0 ℓ) :
    wkp3ComplexRep hℓ a x =
      (wkp3RealRep hℓ a.re x : ℂ) + Complex.I * (wkp3RealRep hℓ a.im x : ℂ) := by rfl

@[simp]
theorem wkp3ComplexDerivRep_apply {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Complex ℓ) (x : Icc 0 ℓ) :
    wkp3ComplexDerivRep hℓ a x =
      (wkp3RealDerivRep hℓ a.re x : ℂ) + Complex.I * (wkp3RealDerivRep hℓ a.im x : ℂ) := by rfl

/-- Embeds a real `H³(0, ℓ)` function into complex `H³(0, ℓ; ℂ)`. -/
def Wkp3Complex.ofReal {ℓ : ℝ} (a : Wkp3Real ℓ) : Wkp3Complex ℓ :=
  ⟨a, 0⟩

@[simp]
theorem Wkp3Complex.ofReal_re {ℓ : ℝ} (a : Wkp3Real ℓ) : (Wkp3Complex.ofReal a).re = a := by rfl

@[simp]
theorem Wkp3Complex.ofReal_im {ℓ : ℝ} (a : Wkp3Real ℓ) : (Wkp3Complex.ofReal a).im = 0 := by rfl

theorem wkp3ComplexRep_ofReal {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Real ℓ) (x : Icc 0 ℓ) :
    wkp3ComplexRep hℓ (Wkp3Complex.ofReal a) x = (wkp3RealRep hℓ a x : ℂ) := by
  have him : wkp3RealRep hℓ (0 : Wkp3Real ℓ) = 0 := by
    rw [wkp3RealRep_def, ← Wkp.firstOrderL_apply, ← Wkp.lowerOrderL_apply,
      map_zero, map_zero, map_zero]
  simp [him]

theorem wkp3ComplexDerivRep_ofReal {ℓ : ℝ} (hℓ : 0 < ℓ) (a : Wkp3Real ℓ) (x : Icc 0 ℓ) :
    wkp3ComplexDerivRep hℓ (Wkp3Complex.ofReal a) x = (wkp3RealDerivRep hℓ a x : ℂ) := by
  have him : wkp3RealDerivRep hℓ (0 : Wkp3Real ℓ) = 0 := by
    rw [wkp3RealDerivRep_def, ← Wkp.lowerOrderL_apply, map_zero, map_zero]
  simp [him]

/-- Complex admissible initial-data set `{ a ∈ H³(0, ℓ; ℂ) : a'(0) = 0, a(x) ≠ 0 on [0, ℓ] }`
used for complex-valued Schrödinger potentials and initial data. -/
def AdmissibleSetComplex {ℓ : ℝ} (hℓ : 0 < ℓ) : Set (Wkp3Complex ℓ) :=
  { a : Wkp3Complex ℓ |
    wkp3ComplexDerivRep hℓ a ⟨0, left_mem_Icc.mpr hℓ.le⟩ = 0 ∧
    ∀ x : Icc 0 ℓ, wkp3ComplexRep hℓ a x ≠ 0 }

theorem mem_admissibleSetComplex_iff {ℓ : ℝ} (hℓ : 0 < ℓ) {a : Wkp3Complex ℓ} :
    a ∈ AdmissibleSetComplex hℓ ↔
      wkp3ComplexDerivRep hℓ a ⟨0, left_mem_Icc.mpr hℓ.le⟩ = 0 ∧
      ∀ x : Icc 0 ℓ, wkp3ComplexRep hℓ a x ≠ 0 := by
  rfl

/-- Every real element `a ∈ AdmissibleSetReal hℓ` belongs to `AdmissibleSetComplex hℓ`. -/
theorem ofReal_mem_admissibleSetComplex {ℓ : ℝ} (hℓ : 0 < ℓ) {a : Wkp3Real ℓ}
    (ha : a ∈ AdmissibleSetReal hℓ) : Wkp3Complex.ofReal a ∈ AdmissibleSetComplex hℓ := by
  refine ⟨?_, ?_⟩
  · rw [wkp3ComplexDerivRep_ofReal, ha.1, Complex.ofReal_zero]
  · intro x
    rw [wkp3ComplexRep_ofReal, Complex.ofReal_ne_zero]
    exact (ha.2 x).ne'

/-- Non-vacuity of `AdmissibleSetReal`: the constant function `1` lies in `H³(0, ℓ)` with zero
derivative at `0` and strictly positive value on `[0, ℓ]`. -/
theorem exists_mem_admissibleSetReal {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ a : Wkp3Real ℓ, a ∈ AdmissibleSetReal hℓ ∧
      ∀ x : Icc 0 ℓ, wkp3RealRep hℓ a x = 1 := by
  obtain ⟨a, ha⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨Ioo 0 ℓ, isOpen_Ioo⟩) (p := 2) 3 (f := fun _ ↦ (1 : ℝ))
    isOpen_univ (contDiff_const.contDiffOn) isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  have hrep : wkp3RealRep hℓ a = ContinuousMap.const (Icc 0 ℓ) (1 : ℝ) := by
    rw [wkp3RealRep_def, W1p.intervalRepresentativeL_eq_iff]
    rw [Wkp.value_firstOrder, ← Wkp.value_succ]
    simpa using ha
  have hderiv_Ioo : ∀ x (hx : x ∈ Ioo 0 ℓ),
      wkp3RealDerivRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩ = 0 := by
    intro x hx
    have hd := Wkp.hasDerivAt_intervalRepresentativeL hℓ (Wkp.lowerOrder 2 a) hx
    have hconst : (fun t ↦ W1p.intervalRepresentativeL hℓ
        (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 a)) (projIcc 0 ℓ hℓ.le t)) = fun _ ↦ (1 : ℝ) := by
      ext t
      have h1 : Wkp.lowerOrder 1 (Wkp.lowerOrder 2 a) =
          (Wkp.firstOrder 1 (Wkp.lowerOrder 2 a) : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 1) :=
        (Wkp.firstOrder_one (Wkp.lowerOrder 2 a)).symm
      rw [h1]
      exact congrFun (congrArg DFunLike.coe hrep) _
    rw [hconst] at hd
    rw [wkp3RealDerivRep_def]
    exact ((hasDerivAt_const x (1 : ℝ)).unique hd).symm
  have hderiv_all : ∀ x : Icc 0 ℓ, wkp3RealDerivRep hℓ a x = 0 := by
    have hsub : Icc 0 ℓ ⊆ closure (Ioo 0 ℓ) := by rw [closure_Ioo hℓ.ne]
    have hsub_eq : EqOn (fun x ↦ wkp3RealDerivRep hℓ a (projIcc 0 ℓ hℓ.le x)) 0 (Ioo 0 ℓ) :=
      fun x hx ↦ by
        simpa [projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hx)] using hderiv_Ioo x hx
    have heq : EqOn (fun x ↦ wkp3RealDerivRep hℓ a (projIcc 0 ℓ hℓ.le x)) 0 (Icc 0 ℓ) :=
      hsub_eq.of_subset_closure
        ((wkp3RealDerivRep hℓ a).continuous.comp continuous_projIcc).continuousOn
        continuousOn_const Ioo_subset_Icc_self hsub
    intro x
    simpa [projIcc_of_mem hℓ.le x.property] using heq x.property
  refine ⟨a, ⟨hderiv_all ⟨0, left_mem_Icc.mpr hℓ.le⟩, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · simp [hrep]
  · simp [hrep]

end AdmissibleSet

end Papers.arxiv_2407_12205
