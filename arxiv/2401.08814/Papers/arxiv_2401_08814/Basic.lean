module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v6. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Space-Time Domains, Partial Derivatives, and 2D Integral Calculus for Dual Burgers

This module establishes the foundational analytical calculus on one-dimensional space-time
rectangles $(x_l, x_r) \times (0, T) \subseteq \mathbb{R} \times \mathbb{R}$ for the dual
variational formulation of the inviscid and viscous Burgers equations (Kouskiya and Acharya,
`arXiv:2401.08814`).

## Main declarations

* `spaceTimeRect`, `spaceTimeClosedRect`, `spaceTimeUnitRect`:
  open, closed, and unit-width space-time rectangles in $(x, t)$ coordinates.
* `partialX`, `partialT`: spatial and temporal partial derivative operators
  on $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$, with linearity and product/square rules.
* `swapXT`, `flipXT`, `isClassicalConservationSolution_swapXT_iff`,
  `isClassicalViscousBurgersOn_flipXT_iff`: coordinate-order bridges connecting the
  paper's $(x, t)$ convention to `TauCeti.PDE.IsClassicalConservationSolution` and
  `TauCeti.PDE.IsClassicalViscousBurgersOn`, with non-vacuity witnesses.
* `rectIntegral`, `rectIntegral_swap`,
  `rectIntegral_mul_partialT_eq`, `rectIntegral_mul_partialX_eq`:
  iterated two-dimensional rectangle integrals, Fubini symmetry, and two-dimensional integration
  by parts along temporal and spatial slices.
* `eq_zero_of_rectIntegral_mul_test_eq_zero`,
  `eq_zero_of_intervalIntegral_mul_test_eq_zero`, `unitCutoff`:
  the fundamental lemma of the calculus of variations on open space-time rectangles and open
  intervals, together with an explicit $C^\infty$ boundary-trace cutoff.
* `hasDerivAt_rectIntegral_of_continuousOn`,
  `hasDerivAt_intervalIntegral_of_continuousOn`: parametric Leibniz differentiation
  under 2D rectangle integrals and 1D boundary interval integrals.

## Source correspondence

- Source paper: `main.tex` and
  `new_appendix.tex` (`arXiv:2401.08814v6`).
- `\label{sec:Burgers_formulation}`,
  `\label{eq:domain_appendix}`: `spaceTimeRect`, `spaceTimeClosedRect`,
  `spaceTimeUnitRect`, `partialX`, `partialT`,
  `flipXT`, `isClassicalViscousBurgersOn_flipXT_iff`.
- `\label{eq:Burgers_conservation_primal}`, `\label{eq:burger_conservation}`:
  `swapXT`, `isClassicalConservationSolution_swapXT_iff`.
- `\label{eq:Burgers_prefunc}`, `\label{eq:weak_dual_HJ}`:
  `rectIntegral`, `rectIntegral_swap`,
  `rectIntegral_mul_partialT_eq`, `rectIntegral_mul_partialX_eq`,
  `hasDerivAt_rectIntegral_of_continuousOn`,
  `hasDerivAt_intervalIntegral_of_continuousOn`.
- `\label{sec:weak_form_implications}`, `\label{eq:full2}`:
  `eq_zero_of_rectIntegral_mul_test_eq_zero`,
  `eq_zero_of_intervalIntegral_mul_test_eq_zero`, `unitCutoff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

/-! ### Space-time domains and partial derivative operators -/

section SpaceTimeAndPartials

/-- The open space-time rectangle $(x_l, x_r) \times (0, T) \subseteq \mathbb{R} \times \mathbb{R}$
in $(x, t)$ coordinates. -/
def spaceTimeRect (xl xr T : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo xl xr ×ˢ Set.Ioo 0 T

/-- Definitional expansion of `spaceTimeRect`. -/
theorem spaceTimeRect_def (xl xr T : ℝ) :
    spaceTimeRect xl xr T = Set.Ioo xl xr ×ˢ Set.Ioo 0 T := (rfl)

/-- Membership characterization for `spaceTimeRect`. -/
@[simp, grind =]
theorem mem_spaceTimeRect {xl xr T : ℝ} {p : ℝ × ℝ} :
    p ∈ spaceTimeRect xl xr T ↔ (xl < p.1 ∧ p.1 < xr) ∧ (0 < p.2 ∧ p.2 < T) := (Iff.rfl)

/-- `spaceTimeRect` is an open subset of $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_spaceTimeRect (xl xr T : ℝ) : IsOpen (spaceTimeRect xl xr T) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The closed space-time rectangle
$[x_l, x_r] \times [0, T] \subseteq \mathbb{R} \times \mathbb{R}$ in $(x, t)$ coordinates. -/
def spaceTimeClosedRect (xl xr T : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc xl xr ×ˢ Set.Icc 0 T

/-- Definitional expansion of `spaceTimeClosedRect`. -/
theorem spaceTimeClosedRect_def (xl xr T : ℝ) :
    spaceTimeClosedRect xl xr T = Set.Icc xl xr ×ˢ Set.Icc 0 T := (rfl)

/-- Membership characterization for `spaceTimeClosedRect`. -/
@[simp, grind =]
theorem mem_spaceTimeClosedRect {xl xr T : ℝ} {p : ℝ × ℝ} :
    p ∈ spaceTimeClosedRect xl xr T ↔ (xl ≤ p.1 ∧ p.1 ≤ xr) ∧ (0 ≤ p.2 ∧ p.2 ≤ T) := (Iff.rfl)

/-- `spaceTimeClosedRect` is a compact subset of $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_spaceTimeClosedRect (xl xr T : ℝ) : IsCompact (spaceTimeClosedRect xl xr T) :=
  isCompact_Icc.prod isCompact_Icc

/-- Inclusion of the open space-time rectangle in the closed space-time rectangle. -/
theorem spaceTimeRect_subset_spaceTimeClosedRect (xl xr T : ℝ) :
    spaceTimeRect xl xr T ⊆ spaceTimeClosedRect xl xr T :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- The unit-width open space-time rectangle $(0, 1) \times (0, T)$ used when $L = 1$. -/
def spaceTimeUnitRect (T : ℝ) : Set (ℝ × ℝ) :=
  spaceTimeRect 0 1 T

/-- Definitional expansion of `spaceTimeUnitRect`. -/
theorem spaceTimeUnitRect_def (T : ℝ) :
    spaceTimeUnitRect T = spaceTimeRect 0 1 T := (rfl)

/-- Membership characterization for `spaceTimeUnitRect`. -/
@[simp, grind =]
theorem mem_spaceTimeUnitRect {T : ℝ} {p : ℝ × ℝ} :
    p ∈ spaceTimeUnitRect T ↔ (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < T) := (Iff.rfl)

/-- Spatial partial derivative $\partial_x u(x, t)$ of a space-time field
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ (returning `0` when the spatial slice is not
differentiable at $x$, by Mathlib's totalized `deriv`). -/
def partialX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ u (y, t)) x

/-- Definitional expansion of `partialX`. -/
theorem partialX_def (u : ℝ × ℝ → ℝ) :
    partialX u = fun x t ↦ deriv (fun y ↦ u (y, t)) x := (rfl)

/-- Pointwise evaluation of `partialX`. -/
@[simp, grind =]
theorem partialX_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX u x t = deriv (fun y ↦ u (y, t)) x := (rfl)

/-- Temporal partial derivative $\partial_t u(x, t)$ of a space-time field
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ (returning `0` when the temporal slice is not
differentiable at $t$, by Mathlib's totalized `deriv`). -/
def partialT (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u (x, s)) t

/-- Definitional expansion of `partialT`. -/
theorem partialT_def (u : ℝ × ℝ → ℝ) :
    partialT u = fun x t ↦ deriv (fun s ↦ u (x, s)) t := (rfl)

/-- Pointwise evaluation of `partialT`. -/
@[simp, grind =]
theorem partialT_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT u x t = deriv (fun s ↦ u (x, s)) t := (rfl)

/-- Spatial partial derivative of a constant field vanishes. -/
theorem partialX_const (c x t : ℝ) : partialX (fun _ ↦ c) x t = 0 :=
  deriv_const x c

/-- Temporal partial derivative of a constant field vanishes. -/
theorem partialT_const (c x t : ℝ) : partialT (fun _ ↦ c) x t = 0 :=
  deriv_const t c

/-- Spatial partial derivative of the zero field vanishes. -/
theorem partialX_zero (x t : ℝ) : partialX (0 : ℝ × ℝ → ℝ) x t = 0 :=
  deriv_const x 0

/-- Temporal partial derivative of the zero field vanishes. -/
theorem partialT_zero (x t : ℝ) : partialT (0 : ℝ × ℝ → ℝ) x t = 0 :=
  deriv_const t 0

/-- Spatial partial derivative commutes with negation. -/
theorem partialX_neg (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX (fun p ↦ -u p) x t = -partialX u x t :=
  deriv.neg

/-- Temporal partial derivative commutes with negation. -/
theorem partialT_neg (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT (fun p ↦ -u p) x t = -partialT u x t :=
  deriv.neg

/-- Spatial partial derivative commutes with scalar multiplication. -/
theorem partialX_smul (c : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX (fun p ↦ c * u p) x t = c * partialX u x t :=
  deriv_const_mul_field c

/-- Temporal partial derivative commutes with scalar multiplication. -/
theorem partialT_smul (c : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT (fun p ↦ c * u p) x t = c * partialT u x t :=
  deriv_const_mul_field c

/-- Spatial partial derivative of a sum of spatially differentiable fields. -/
theorem partialX_add {u v : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u (y, t)) x)
    (hv : DifferentiableAt ℝ (fun y ↦ v (y, t)) x) :
    partialX (fun p ↦ u p + v p) x t = partialX u x t + partialX v x t :=
  deriv_add hu hv

/-- Temporal partial derivative of a sum of temporally differentiable fields. -/
theorem partialT_add {u v : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (x, s)) t)
    (hv : DifferentiableAt ℝ (fun s ↦ v (x, s)) t) :
    partialT (fun p ↦ u p + v p) x t = partialT u x t + partialT v x t :=
  deriv_add hu hv

/-- Spatial partial derivative of a difference of spatially differentiable fields. -/
theorem partialX_sub {u v : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u (y, t)) x)
    (hv : DifferentiableAt ℝ (fun y ↦ v (y, t)) x) :
    partialX (fun p ↦ u p - v p) x t = partialX u x t - partialX v x t :=
  deriv_sub hu hv

/-- Temporal partial derivative of a difference of temporally differentiable fields. -/
theorem partialT_sub {u v : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (x, s)) t)
    (hv : DifferentiableAt ℝ (fun s ↦ v (x, s)) t) :
    partialT (fun p ↦ u p - v p) x t = partialT u x t - partialT v x t :=
  deriv_sub hu hv

/-- Leibniz product rule for the spatial partial derivative. -/
theorem partialX_mul {u v : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u (y, t)) x)
    (hv : DifferentiableAt ℝ (fun y ↦ v (y, t)) x) :
    partialX (fun p ↦ u p * v p) x t = partialX u x t * v (x, t) + u (x, t) * partialX v x t :=
  deriv_mul hu hv

/-- Leibniz product rule for the temporal partial derivative. -/
theorem partialT_mul {u v : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (x, s)) t)
    (hv : DifferentiableAt ℝ (fun s ↦ v (x, s)) t) :
    partialT (fun p ↦ u p * v p) x t = partialT u x t * v (x, t) + u (x, t) * partialT v x t :=
  deriv_mul hu hv

/-- Chain rule for the spatial partial derivative of a squared field. -/
theorem partialX_sq {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u (y, t)) x) :
    partialX (fun p ↦ (u p) ^ 2) x t = 2 * u (x, t) * partialX u x t := by
  have hsq : (fun p : ℝ × ℝ ↦ (u p) ^ 2) = fun p ↦ u p * u p := funext fun _ ↦ sq _
  rw [hsq, partialX_mul hu hu]
  ring

/-- Chain rule for the temporal partial derivative of a squared field. -/
theorem partialT_sq {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (x, s)) t) :
    partialT (fun p ↦ (u p) ^ 2) x t = 2 * u (x, t) * partialT u x t := by
  have hsq : (fun p : ℝ × ℝ ↦ (u p) ^ 2) = fun p ↦ u p * u p := funext fun _ ↦ sq _
  rw [hsq, partialT_mul hu hu]
  ring

end SpaceTimeAndPartials

/-! ### Coordinate-swap bridge to `TauCeti.PDE` -/

section PDEBridge

/-- Coordinate swap $(t, x) \mapsto u(x, t)$ translating an $(x, t)$-indexed field to the
$(t, x)$ argument convention of `TauCeti.PDE.IsClassicalConservationSolution`. -/
def swapXT (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q ↦ u (q.2, q.1)

/-- Definitional expansion of `swapXT`. -/
theorem swapXT_def (u : ℝ × ℝ → ℝ) :
    swapXT u = fun q ↦ u (q.2, q.1) := (rfl)

/-- Pointwise evaluation of `swapXT`. -/
@[simp, grind =]
theorem swapXT_apply (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    swapXT u q = u (q.2, q.1) := (rfl)

/-- `swapXT` is an involution on $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
@[simp]
theorem swapXT_swapXT (u : ℝ × ℝ → ℝ) : swapXT (swapXT u) = u := (rfl)

/-- Curried representation $x \mapsto t \mapsto u(x, t)$ translating an uncurried $(x, t)$ field to
the curried argument convention of `TauCeti.PDE.IsClassicalViscousBurgersOn`. -/
def flipXT (u : ℝ × ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x t ↦ u (x, t)

/-- Definitional expansion of `flipXT`. -/
theorem flipXT_def (u : ℝ × ℝ → ℝ) :
    flipXT u = fun x t ↦ u (x, t) := (rfl)

/-- Pointwise evaluation of `flipXT`. -/
@[simp, grind =]
theorem flipXT_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    flipXT u x t = u (x, t) := (rfl)

/-- Bridge characterization between `TauCeti.PDE.IsClassicalConservationSolution` for the inviscid
Burgers flux $\frac{1}{2} u^2$ under `swapXT` and the $(x, t)$ conservation equation
$\partial_t u + \partial_x(\frac{1}{2} u^2) = 0$ on `spaceTimeRect xl xr T`. -/
theorem isClassicalConservationSolution_swapXT_iff {xl xr T : ℝ} {u : ℝ × ℝ → ℝ} :
    TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
        (Set.Ioo 0 T) (Set.Ioo xl xr) (swapXT u) ↔
      ∀ x t, (x, t) ∈ spaceTimeRect xl xr T →
        DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
          DifferentiableAt ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u (y, t))) x ∧
          partialT u x t + partialX (fun p ↦ TauCeti.PDE.burgersFlux (u p)) x t = 0 := by
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]
  constructor
  · intro h x t hxt
    exact h t hxt.2 x hxt.1
  · intro h t ht x hx
    exact h x t ⟨hx, ht⟩

/-- Bridge characterization between `TauCeti.PDE.IsClassicalViscousBurgersOn` under `flipXT` and
the $(x, t)$ viscous Burgers equation $\partial_t u + u \partial_x u = \nu \partial_{xx} u$ on
`spaceTimeRect xl xr T`. -/
theorem isClassicalViscousBurgersOn_flipXT_iff {ν xl xr T : ℝ} {u : ℝ × ℝ → ℝ} :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν (flipXT u) (Set.Ioo xl xr) (Set.Ioo 0 T) ↔
      0 < ν ∧
        ∀ x t, (x, t) ∈ spaceTimeRect xl xr T →
          DifferentiableAt ℝ (fun y ↦ u (y, t)) x ∧
            DifferentiableAt ℝ (fun y ↦ partialX u y t) x ∧
            DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
            partialT u x t + u (x, t) * partialX u x t =
              ν * deriv (fun y ↦ partialX u y t) x := by
  rw [TauCeti.PDE.isClassicalViscousBurgersOn_iff]
  refine and_congr_right' ⟨fun h x t hxt ↦ ?_, fun h x hx t ht ↦ ?_⟩
  · obtain ⟨hx_diff, hxx_diff, ht_diff, hres⟩ := h x hxt.1 t hxt.2
    rw [TauCeti.PDE.viscousBurgersResidual_apply] at hres
    have hp : (fun y ↦ partialX u y t) = deriv (fun y ↦ u (y, t)) := (rfl)
    refine ⟨hx_diff, hxx_diff, ht_diff, ?_⟩
    simp only [flipXT_apply] at hres
    rw [partialT_apply, partialX_apply, hp]
    linarith
  · obtain ⟨hx_diff, hxx_diff, ht_diff, heq⟩ := h x t ⟨hx, ht⟩
    have hp : (fun y ↦ partialX u y t) = deriv (fun y ↦ u (y, t)) := (rfl)
    refine ⟨hx_diff, hxx_diff, ht_diff, ?_⟩
    rw [TauCeti.PDE.viscousBurgersResidual_apply]
    simp only [flipXT_apply]
    rw [partialT_apply, partialX_apply, hp] at heq
    linarith

/-- Non-vacuity positive witness for the inviscid Burgers conservation bridge: the spatial-temporal
rarefaction profile $u(x, t) = x / (t + 1)$ satisfies the inviscid Burgers conservation law on
$(x_l, x_r) \times (0, T)$. -/
theorem isClassicalConservationSolution_swapXT_rarefaction (xl xr T : ℝ) :
    TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Ioo 0 T) (Set.Ioo xl xr) (swapXT (fun p ↦ p.1 / (p.2 + 1))) := by
  rw [isClassicalConservationSolution_swapXT_iff]
  intro x t hxt
  have ht1 : t + 1 ≠ 0 := by linarith [hxt.2.1]
  have hdt : HasDerivAt (fun s : ℝ ↦ x / (s + 1)) (-x / (t + 1) ^ 2) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    exact ((hasDerivAt_const t x).div hs ht1).congr_deriv (by ring)
  have hdx : HasDerivAt (fun y : ℝ ↦ TauCeti.PDE.burgersFlux (y / (t + 1)))
      (x / (t + 1) ^ 2) x := by
    have hy : HasDerivAt (fun y : ℝ ↦ y / (t + 1)) (1 / (t + 1)) x := by
      simpa using (hasDerivAt_id x).div_const (t + 1)
    have hf : HasDerivAt TauCeti.PDE.burgersFlux (x / (t + 1)) (x / (t + 1)) := by
      have hfd := (TauCeti.PDE.differentiable_burgersFlux (x / (t + 1))).hasDerivAt
      rwa [TauCeti.PDE.deriv_burgersFlux] at hfd
    refine (hf.comp x hy).congr_deriv ?_
    field_simp [ht1]
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [partialT_apply, partialX_apply, hdt.deriv, hdx.deriv]
  ring

/-- Non-vacuity negative witness for the inviscid Burgers conservation bridge: the nonconstant
spatial profile $u(x, t) = x$ fails the inviscid Burgers conservation law on any nonempty
space-time rectangle $(0, 1) \times (0, T)$ with $T > 0$. -/
theorem not_isClassicalConservationSolution_swapXT_fst {T : ℝ} (hT : 0 < T) :
    ¬ TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Ioo 0 T) (Set.Ioo 0 1) (swapXT Prod.fst) := by
  rw [isClassicalConservationSolution_swapXT_iff]
  intro h
  have hmem : ((1 / 2 : ℝ), T / 2) ∈ spaceTimeRect 0 1 T := by
    simp only [mem_spaceTimeRect]
    constructor <;> constructor <;> linarith
  obtain ⟨_, _, heq⟩ := h (1 / 2) (T / 2) hmem
  have ht : partialT Prod.fst (1 / 2) (T / 2) = 0 := deriv_const (T / 2) (1 / 2 : ℝ)
  have hx : partialX (fun p : ℝ × ℝ ↦ TauCeti.PDE.burgersFlux p.1) (1 / 2) (T / 2) = 1 / 2 := by
    rw [partialX_apply]
    exact TauCeti.PDE.deriv_burgersFlux (1 / 2)
  rw [ht, hx] at heq
  norm_num at heq

/-- Non-vacuity positive witness for the viscous Burgers bridge: Wood's exact smooth solution
satisfies the $(x, t)$ viscous Burgers equation on `spaceTimeRect xl xr T` for any $\nu > 0$. -/
theorem isClassicalViscousBurgersOn_flipXT_wood (ν xl xr T : ℝ) (hν : 0 < ν) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν
      (flipXT (fun p ↦ TauCeti.PDE.woodBurgersSol 2 ν p.1 p.2))
      (Set.Ioo xl xr) (Set.Ioo 0 T) := by
  have hsub : Set.Ioo (0 : ℝ) T ⊆ Set.Ici 0 := fun _ ht ↦ ht.1.le
  exact (TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol one_lt_two hν hsub).mono
    (subset_univ _) Subset.rfl

/-- Non-vacuity negative witness for the viscous Burgers bridge: the linear spatial profile
$u(x, t) = x$ fails the viscous Burgers equation on $(0, 1) \times (0, T)$ whenever $T > 0$. -/
theorem not_isClassicalViscousBurgersOn_flipXT_fst {ν T : ℝ} (hT : 0 < T) :
    ¬ TauCeti.PDE.IsClassicalViscousBurgersOn ν (flipXT Prod.fst) (Set.Ioo 0 1) (Set.Ioo 0 T) :=
  TauCeti.PDE.not_isClassicalViscousBurgersOn_id_space
    (x₀ := 1 / 2) (t₀ := T / 2) (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩

end PDEBridge

/-! ### 2D rectangle integrals, Fubini swap, and integration by parts -/

section RectIntegral

/-- Iterated two-dimensional rectangle integral
$\int_{x_l}^{x_r} \int_{t_0}^{t_1} f(x, t) \, dt \, dx$ on $[x_l, x_r] \times [t_0, t_1]$. -/
def rectIntegral (xl xr t0 t1 : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in xl..xr, ∫ t in t0..t1, f (x, t)

/-- Definitional expansion of `rectIntegral`. -/
theorem rectIntegral_def (xl xr t0 t1 : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral xl xr t0 t1 f = ∫ x in xl..xr, ∫ t in t0..t1, f (x, t) := (rfl)

/-- Pointwise evaluation of `rectIntegral`. -/
@[simp, grind =]
theorem rectIntegral_apply (xl xr t0 t1 : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral xl xr t0 t1 f = ∫ x in xl..xr, ∫ t in t0..t1, f (x, t) := (rfl)

/-- The rectangle integral of the zero function vanishes. -/
theorem rectIntegral_zero (xl xr t0 t1 : ℝ) :
    rectIntegral xl xr t0 t1 0 = 0 := by
  simp [rectIntegral_apply]

/-- Rectangle integral of a constant function. -/
theorem rectIntegral_const (xl xr t0 t1 c : ℝ) :
    rectIntegral xl xr t0 t1 (fun _ ↦ c) = (xr - xl) * ((t1 - t0) * c) := by
  simp only [rectIntegral_apply, intervalIntegral.integral_const, smul_eq_mul]

/-- Rectangle integral commutes with negation. -/
theorem rectIntegral_neg (xl xr t0 t1 : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral xl xr t0 t1 (fun p ↦ -f p) = -rectIntegral xl xr t0 t1 f := by
  simp only [rectIntegral_apply, intervalIntegral.integral_neg]

/-- Rectangle integral commutes with scalar multiplication. -/
theorem rectIntegral_smul (xl xr t0 t1 c : ℝ) (f : ℝ × ℝ → ℝ) :
    rectIntegral xl xr t0 t1 (fun p ↦ c * f p) = c * rectIntegral xl xr t0 t1 f := by
  simp only [rectIntegral_apply, intervalIntegral.integral_const_mul]

/-- Congruence of `rectIntegral` for functions agreeing on the closed rectangle
$[x_l, x_r] \times [t_0, t_1]$ when $x_l \le x_r$ and $t_0 \le t_1$. -/
theorem rectIntegral_congr {xl xr t0 t1 : ℝ} {f g : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hfg : ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1, f p = g p) :
    rectIntegral xl xr t0 t1 f = rectIntegral xl xr t0 t1 g := by
  rw [rectIntegral_apply, rectIntegral_apply]
  refine intervalIntegral.integral_congr ?_
  intro x hxm
  rw [uIcc_of_le hx] at hxm
  refine intervalIntegral.integral_congr ?_
  intro t htm
  rw [uIcc_of_le ht] at htm
  exact hfg (x, t) ⟨hxm, htm⟩

/-- Continuity of the inner temporal slice integral $x \mapsto \int_{t_0}^{t_1} f(x, t) \, dt$ on
$[x_l, x_r]$ when $f$ is continuous on $[x_l, x_r] \times [t_0, t_1]$ and $t_0 \le t_1$. -/
private lemma continuousOn_inner_temporal_integral {xl xr t0 t1 : ℝ} {f : ℝ × ℝ → ℝ}
    (ht : t0 ≤ t1) (hf : ContinuousOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) :
    ContinuousOn (fun x ↦ ∫ t in t0..t1, f (x, t)) (Set.Icc xl xr) := by
  have hK : IsCompact (Set.Icc xl xr ×ˢ Set.Icc t0 t1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.bddAbove_image hf.norm
  have hsub : Set.Ioc t0 t1 ⊆ Set.Icc t0 t1 := Ioc_subset_Icc_self
  have hfin : volume (Set.Ioc t0 t1) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top).ne
  have hc : ContinuousOn (fun x ↦ ∫ t in Set.Ioc t0 t1, f (x, t)) (Set.Icc xl xr) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrableOn_const hfin) ?_
    · intro x hxm
      have hfx : ContinuousOn (fun t ↦ f (x, t)) (Set.Icc t0 t1) :=
        hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht' ↦ ⟨hxm, ht'⟩
      exact hfx.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc hsub
    · intro x hxm
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htm
      exact hB ⟨(x, t), ⟨hxm, hsub htm⟩, rfl⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htm
      exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hxm ↦ ⟨hxm, hsub htm⟩
  simpa only [intervalIntegral.integral_of_le ht] using hc

/-- Additivity of `rectIntegral` for continuous integrands on
$[x_l, x_r] \times [t_0, t_1]$. -/
theorem rectIntegral_add {xl xr t0 t1 : ℝ} {f g : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hf : ContinuousOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hg : ContinuousOn g (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) :
    rectIntegral xl xr t0 t1 (fun p ↦ f p + g p) =
      rectIntegral xl xr t0 t1 f + rectIntegral xl xr t0 t1 g := by
  rw [rectIntegral_apply, rectIntegral_apply, rectIntegral_apply]
  have hcongr : ∀ x ∈ [[xl, xr]],
      (∫ t in t0..t1, f (x, t) + g (x, t)) =
        (∫ t in t0..t1, f (x, t)) + ∫ t in t0..t1, g (x, t) := by
    intro x hxm
    rw [uIcc_of_le hx] at hxm
    have hfx : ContinuousOn (fun t ↦ f (x, t)) [[t0, t1]] := by
      rw [uIcc_of_le ht]
      exact hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht' ↦ ⟨hxm, ht'⟩
    have hgx : ContinuousOn (fun t ↦ g (x, t)) [[t0, t1]] := by
      rw [uIcc_of_le ht]
      exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun t ht' ↦ ⟨hxm, ht'⟩
    exact intervalIntegral.integral_add (hfx.intervalIntegrable) (hgx.intervalIntegrable)
  rw [intervalIntegral.integral_congr hcongr]
  have hfi : IntervalIntegrable (fun x ↦ ∫ t in t0..t1, f (x, t)) volume xl xr := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact continuousOn_inner_temporal_integral ht hf
  have hgi : IntervalIntegrable (fun x ↦ ∫ t in t0..t1, g (x, t)) volume xl xr := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact continuousOn_inner_temporal_integral ht hg
  exact intervalIntegral.integral_add hfi hgi

/-- Subtraction rule for `rectIntegral` for continuous integrands on
$[x_l, x_r] \times [t_0, t_1]$. -/
theorem rectIntegral_sub {xl xr t0 t1 : ℝ} {f g : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hf : ContinuousOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hg : ContinuousOn g (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) :
    rectIntegral xl xr t0 t1 (fun p ↦ f p - g p) =
      rectIntegral xl xr t0 t1 f - rectIntegral xl xr t0 t1 g := by
  have hsub : (fun p ↦ f p - g p) = fun p ↦ f p + -g p := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub, rectIntegral_add hx ht hf (g := fun p ↦ -g p) hg.neg, rectIntegral_neg, sub_eq_add_neg]

/-- Equivalence between `rectIntegral` and the 2D Lebesgue set integral over
$(x_l, x_r] \times (t_0, t_1]$ when $x_l \le x_r$, $t_0 \le t_1$, and $f$ is continuous on
$[x_l, x_r] \times [t_0, t_1]$. -/
theorem rectIntegral_eq_setIntegral_Ioc {xl xr t0 t1 : ℝ} {f : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hf : ContinuousOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) :
    rectIntegral xl xr t0 t1 f = ∫ p in Set.Ioc xl xr ×ˢ Set.Ioc t0 t1, f p := by
  have hint_cc : IntegrableOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_oc : IntegrableOn f (Set.Ioc xl xr ×ˢ Set.Ioc t0 t1) :=
    hint_cc.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [rectIntegral_apply]
  simp_rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le ht]
  rw [Measure.volume_eq_prod] at hint_oc ⊢
  exact (setIntegral_prod f hint_oc).symm

/-- Equivalence between `rectIntegral` and the 2D Lebesgue set integral over the open
rectangle $(x_l, x_r) \times (t_0, t_1)$ when $x_l \le x_r$, $t_0 \le t_1$, and $f$ is continuous
on $[x_l, x_r] \times [t_0, t_1]$. -/
theorem rectIntegral_eq_setIntegral_Ioo {xl xr t0 t1 : ℝ} {f : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hf : ContinuousOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) :
    rectIntegral xl xr t0 t1 f = ∫ p in Set.Ioo xl xr ×ˢ Set.Ioo t0 t1, f p := by
  rw [rectIntegral_eq_setIntegral_Ioc hx ht hf]
  have hae : (Set.Ioo xl xr ×ˢ Set.Ioo t0 t1 : Set (ℝ × ℝ)) =ᵐ[volume]
      Set.Ioc xl xr ×ˢ Set.Ioc t0 t1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc
  exact (setIntegral_congr_set hae).symm

/-- **Fubini swap** for two-dimensional rectangle integrals: for $x_l \le x_r$, $t_0 \le t_1$, and
$f$ continuous on $[x_l, x_r] \times [t_0, t_1]$, the outer spatial and inner temporal integrals
commute. -/
theorem rectIntegral_swap {xl xr t0 t1 : ℝ} {f : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hf : ContinuousOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) :
    rectIntegral xl xr t0 t1 f = ∫ t in t0..t1, ∫ x in xl..xr, f (x, t) := by
  have hint_cc : IntegrableOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_uIoc : IntegrableOn (Function.uncurry fun x t ↦ f (x, t))
      (uIoc xl xr ×ˢ uIoc t0 t1) := by
    rw [uIoc_of_le hx, uIoc_of_le ht]
    exact hint_cc.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact intervalIntegral_intervalIntegral_swap hint_uIoc

/-- **Temporal 2D integration by parts** on $[x_l, x_r] \times [t_0, t_1]$: for $x_l \le x_r$,
$t_0 \le t_1$, and continuous fields $f, g$ whose temporal slices are differentiable on
$(t_0, t_1)$ with continuous temporal partial derivatives on $[x_l, x_r] \times [t_0, t_1]$,
$$\int_{x_l}^{x_r}\!\int_{t_0}^{t_1} f \, \partial_t g \, dt \, dx
  = \int_{x_l}^{x_r} \bigl(f(x, t_1) g(x, t_1) - f(x, t_0) g(x, t_0)\bigr) dx
    - \int_{x_l}^{x_r}\!\int_{t_0}^{t_1} \partial_t f \cdot g \, dt \, dx.$$ -/
theorem rectIntegral_mul_partialT_eq {xl xr t0 t1 : ℝ} {f g : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hf : ContinuousOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hg : ContinuousOn g (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hft : ∀ x ∈ Set.Icc xl xr, ∀ t ∈ Set.Ioo t0 t1, DifferentiableAt ℝ (fun s ↦ f (x, s)) t)
    (hgt : ∀ x ∈ Set.Icc xl xr, ∀ t ∈ Set.Ioo t0 t1, DifferentiableAt ℝ (fun s ↦ g (x, s)) t)
    (hf_pt : ContinuousOn (fun p ↦ partialT f p.1 p.2) (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hg_pt : ContinuousOn (fun p ↦ partialT g p.1 p.2) (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) :
    rectIntegral xl xr t0 t1 (fun p ↦ f p * partialT g p.1 p.2) =
      (∫ x in xl..xr, (f (x, t1) * g (x, t1) - f (x, t0) * g (x, t0))) -
        rectIntegral xl xr t0 t1 (fun p ↦ partialT f p.1 p.2 * g p) := by
  rw [rectIntegral_apply, rectIntegral_apply]
  have hslice : ∀ x ∈ [[xl, xr]],
      (∫ t in t0..t1, f (x, t) * partialT g x t) =
        (f (x, t1) * g (x, t1) - f (x, t0) * g (x, t0)) -
          ∫ t in t0..t1, partialT f x t * g (x, t) := by
    intro x hxm
    rw [uIcc_of_le hx] at hxm
    have hfx : ContinuousOn (fun t ↦ f (x, t)) [[t0, t1]] := by
      rw [uIcc_of_le ht]
      exact hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht' ↦ ⟨hxm, ht'⟩
    have hgx : ContinuousOn (fun t ↦ g (x, t)) [[t0, t1]] := by
      rw [uIcc_of_le ht]
      exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun t ht' ↦ ⟨hxm, ht'⟩
    have hf'x : ContinuousOn (fun t ↦ partialT f x t) [[t0, t1]] := by
      rw [uIcc_of_le ht]
      exact hf_pt.comp (continuousOn_const.prodMk continuousOn_id) fun t ht' ↦ ⟨hxm, ht'⟩
    have hg'x : ContinuousOn (fun t ↦ partialT g x t) [[t0, t1]] := by
      rw [uIcc_of_le ht]
      exact hg_pt.comp (continuousOn_const.prodMk continuousOn_id) fun t ht' ↦ ⟨hxm, ht'⟩
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hfx hgx ?_ ?_
      hf'x.intervalIntegrable hg'x.intervalIntegrable
    · intro t htm
      rw [min_eq_left ht, max_eq_right ht] at htm
      exact (hft x hxm t htm).hasDerivAt
    · intro t htm
      rw [min_eq_left ht, max_eq_right ht] at htm
      exact (hgt x hxm t htm).hasDerivAt
  rw [intervalIntegral.integral_congr hslice]
  have hbnd : ContinuousOn (fun x ↦ f (x, t1) * g (x, t1) - f (x, t0) * g (x, t0))
      (Set.Icc xl xr) := by
    have ht1_mem : t1 ∈ Set.Icc t0 t1 := ⟨ht, le_rfl⟩
    have ht0_mem : t0 ∈ Set.Icc t0 t1 := ⟨le_rfl, ht⟩
    have hf1 : ContinuousOn (fun x ↦ f (x, t1)) (Set.Icc xl xr) :=
      hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx' ↦ ⟨hx', ht1_mem⟩
    have hg1 : ContinuousOn (fun x ↦ g (x, t1)) (Set.Icc xl xr) :=
      hg.comp (continuousOn_id.prodMk continuousOn_const) fun x hx' ↦ ⟨hx', ht1_mem⟩
    have hf0 : ContinuousOn (fun x ↦ f (x, t0)) (Set.Icc xl xr) :=
      hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx' ↦ ⟨hx', ht0_mem⟩
    have hg0 : ContinuousOn (fun x ↦ g (x, t0)) (Set.Icc xl xr) :=
      hg.comp (continuousOn_id.prodMk continuousOn_const) fun x hx' ↦ ⟨hx', ht0_mem⟩
    exact (hf1.mul hg1).sub (hf0.mul hg0)
  have hbnd_int : IntervalIntegrable (fun x ↦ f (x, t1) * g (x, t1) - f (x, t0) * g (x, t0))
      volume xl xr := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hx]
  have hrem_int : IntervalIntegrable (fun x ↦ ∫ t in t0..t1, partialT f x t * g (x, t))
      volume xl xr := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact continuousOn_inner_temporal_integral ht (hf_pt.mul hg)
  exact intervalIntegral.integral_sub hbnd_int hrem_int

/-- **Spatial 2D integration by parts** on $[x_l, x_r] \times [t_0, t_1]$: for $x_l \le x_r$,
$t_0 \le t_1$, and continuous fields $f, g$ whose spatial slices are differentiable on
$(x_l, x_r)$ with continuous spatial partial derivatives on $[x_l, x_r] \times [t_0, t_1]$,
$$\int_{x_l}^{x_r}\!\int_{t_0}^{t_1} f \, \partial_x g \, dt \, dx
  = \int_{t_0}^{t_1} \bigl(f(x_r, t) g(x_r, t) - f(x_l, t) g(x_l, t)\bigr) dt
    - \int_{x_l}^{x_r}\!\int_{t_0}^{t_1} \partial_x f \cdot g \, dt \, dx.$$ -/
theorem rectIntegral_mul_partialX_eq {xl xr t0 t1 : ℝ} {f g : ℝ × ℝ → ℝ}
    (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hf : ContinuousOn f (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hg : ContinuousOn g (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hfx : ∀ x ∈ Set.Ioo xl xr, ∀ t ∈ Set.Icc t0 t1, DifferentiableAt ℝ (fun y ↦ f (y, t)) x)
    (hgx : ∀ x ∈ Set.Ioo xl xr, ∀ t ∈ Set.Icc t0 t1, DifferentiableAt ℝ (fun y ↦ g (y, t)) x)
    (hf_px : ContinuousOn (fun p ↦ partialX f p.1 p.2) (Set.Icc xl xr ×ˢ Set.Icc t0 t1))
    (hg_px : ContinuousOn (fun p ↦ partialX g p.1 p.2) (Set.Icc xl xr ×ˢ Set.Icc t0 t1)) :
    rectIntegral xl xr t0 t1 (fun p ↦ f p * partialX g p.1 p.2) =
      (∫ t in t0..t1, (f (xr, t) * g (xr, t) - f (xl, t) * g (xl, t))) -
        rectIntegral xl xr t0 t1 (fun p ↦ partialX f p.1 p.2 * g p) := by
  have hf_sw : ContinuousOn (swapXT f) (Set.Icc t0 t1 ×ˢ Set.Icc xl xr) :=
    hf.comp continuous_swap.continuousOn (mapsTo_swap_prod _ _)
  have hg_sw : ContinuousOn (swapXT g) (Set.Icc t0 t1 ×ˢ Set.Icc xl xr) :=
    hg.comp continuous_swap.continuousOn (mapsTo_swap_prod _ _)
  have hf_pt_sw : ContinuousOn (fun p ↦ partialT (swapXT f) p.1 p.2)
      (Set.Icc t0 t1 ×ˢ Set.Icc xl xr) :=
    hf_px.comp continuous_swap.continuousOn (mapsTo_swap_prod _ _)
  have hg_pt_sw : ContinuousOn (fun p ↦ partialT (swapXT g) p.1 p.2)
      (Set.Icc t0 t1 ×ˢ Set.Icc xl xr) :=
    hg_px.comp continuous_swap.continuousOn (mapsTo_swap_prod _ _)
  have hibp := rectIntegral_mul_partialT_eq ht hx hf_sw hg_sw
    (fun t htm x hxm ↦ hfx x hxm t htm) (fun t htm x hxm ↦ hgx x hxm t htm) hf_pt_sw hg_pt_sw
  rw [rectIntegral_swap hx ht (f := fun p ↦ f p * partialX g p.1 p.2) (hf.mul hg_px),
    rectIntegral_swap hx ht (f := fun p ↦ partialX f p.1 p.2 * g p) (hf_px.mul hg)]
  exact hibp

end RectIntegral

/-! ### Fundamental lemma of the calculus of variations and smooth boundary cutoffs -/

section LocalizationAndCutoff

/-- Extension by zero of a continuous function on an open set when multiplied by a continuous
function with compact topological support inside that open set. -/
private lemma continuous_mul_of_tsupport_subset {α : Type*} [TopologicalSpace α] {U : Set α}
    (hU : IsOpen U) {f φ : α → ℝ} (hf : ContinuousOn f U) (hφ : Continuous φ)
    (hsupp : tsupport φ ⊆ U) : Continuous (fun x ↦ f x * φ x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact (hf.continuousAt (hU.mem_nhds hx)).mul hφ.continuousAt
  · have hnot : x ∉ tsupport φ := fun hm ↦ hx (hsupp hm)
    have hev : (fun _ : α ↦ (0 : ℝ)) =ᶠ[𝓝 x] fun y ↦ f y * φ y := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      have hφy : φ y = 0 := Function.notMem_support.mp fun hm ↦ hy (subset_tsupport _ hm)
      simp [hφy]
    exact (continuousAt_const (y := (0 : ℝ))).congr hev

/-- Core bump-function localization on a finite-dimensional real normed space with a Borel open-pos
measure: if `f` is continuous on an open set `U` and `∫ x in U, f x * φ x ∂μ = 0` for every
`ContDiff ℝ ∞` function `φ` with compact topological support inside `U`, then `f` vanishes on `U`.
-/
private lemma eq_zero_of_setIntegral_mul_test_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContinuousOn f U)
    (hint : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ U → (∫ x in U, f x * φ x ∂μ) = 0) :
    ∀ x ∈ U, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos_sq : 0 < f x₀ * f x₀ := mul_self_pos.mpr hne
  have hcont_at : ContinuousAt (fun x ↦ f x * f x₀) x₀ :=
    (hf.continuousAt (hU.mem_nhds hx₀)).mul continuousAt_const
  have hnhds : {x : E | 0 < f x * f x₀} ∩ U ∈ 𝓝 x₀ :=
    Filter.inter_mem (hcont_at.preimage_mem_nhds (Ioi_mem_nhds hpos_sq)) (hU.mem_nhds hx₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let B : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let φ : E → ℝ := fun x ↦ B x
  have hφ_cd : ContDiff ℝ ∞ φ := B.contDiff
  have htsupp : tsupport φ ⊆ U := by
    rw [show φ = (B : E → ℝ) from rfl, B.tsupport_eq]
    intro x hx
    have hball : x ∈ Metric.ball x₀ r :=
      Metric.closedBall_subset_ball (by change r / 2 < r; linarith) hx
    exact (hr_sub hball).2
  have hzero := hint φ hφ_cd htsupp
  have hsign := congr_arg (fun z ↦ f x₀ * z) hzero
  simp only [mul_zero, ← integral_const_mul] at hsign
  have hrew : (∫ x in U, f x₀ * (f x * φ x) ∂μ) = ∫ x in U, (f x * f x₀) * φ x ∂μ :=
    setIntegral_congr_fun hU.measurableSet fun x _ ↦ by ring
  rw [hrew] at hsign
  have hg_cont : Continuous (fun x ↦ (f x * f x₀) * φ x) :=
    continuous_mul_of_tsupport_subset hU (hf.mul continuousOn_const) B.continuous htsupp
  have hφ_cs : HasCompactSupport φ := B.hasCompactSupport
  have hg_int : Integrable (fun x ↦ (f x * f x₀) * φ x) μ :=
    hg_cont.integrable_of_hasCompactSupport hφ_cs.mul_left
  have hsupp_out : ∀ x ∈ Uᶜ, (f x * f x₀) * φ x = 0 := by
    intro x hx
    have hBx : φ x = 0 := by
      by_contra hBne
      exact hx (htsupp (subset_tsupport _ (Function.mem_support.mpr hBne)))
    rw [hBx, mul_zero]
  have hfull : (∫ x, (f x * f x₀) * φ x ∂μ) = ∫ x in U, (f x * f x₀) * φ x ∂μ := by
    rw [← setIntegral_univ, show (Set.univ : Set E) = U ∪ Uᶜ from (union_compl_self _).symm,
      setIntegral_union disjoint_compl_right hU.measurableSet.compl hg_int.integrableOn
        hg_int.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero hsupp_out, add_zero]
  rw [← hfull] at hsign
  have hg_nonneg : ∀ x, 0 ≤ (f x * f x₀) * φ x := by
    intro x
    by_cases hx : x ∈ Metric.ball x₀ B.rOut
    · have hball : x ∈ Metric.ball x₀ r :=
        Metric.ball_subset_ball (by change r / 2 ≤ r; linarith) hx
      exact mul_nonneg (hr_sub hball).1.le B.nonneg
    · have hBx : φ x = 0 := by
        apply Function.notMem_support.mp
        rw [show φ = (B : E → ℝ) from rfl, B.support_eq]
        exact hx
      rw [hBx, mul_zero]
  have hpos_int : 0 < ∫ x, (f x * f x₀) * φ x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hg_nonneg hg_int]
    have hsub_supp : Metric.ball x₀ B.rOut ⊆ Function.support (fun x ↦ (f x * f x₀) * φ x) := by
      intro x hx
      have hball : x ∈ Metric.ball x₀ r :=
        Metric.ball_subset_ball (by change r / 2 ≤ r; linarith) hx
      exact Function.mem_support.mpr (mul_pos (hr_sub hball).1 (B.pos_of_mem_ball hx)).ne'
    exact (Metric.measure_ball_pos μ x₀ B.rOut_pos).trans_le (measure_mono hsub_supp)
  exact hpos_int.ne' hsign

/-- **1D fundamental lemma of the calculus of variations**: if $h : \mathbb{R} \to \mathbb{R}$ is
continuous on $(a, b)$ and $\int_a^b h(s) \psi(s) \, ds = 0$ for every $C^\infty$ function $\psi$
with compact topological support contained in $(a, b)$, then $h$ vanishes identically on
$(a, b)$. -/
theorem eq_zero_of_intervalIntegral_mul_test_eq_zero {a b : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Ioo a b))
    (hint : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Set.Ioo a b →
      (∫ s in a..b, h s * ψ s) = 0) :
    ∀ s ∈ Set.Ioo a b, h s = 0 := by
  by_cases hab : a < b
  · refine eq_zero_of_setIntegral_mul_test_eq_zero volume isOpen_Ioo hh fun ψ hψ hsupp ↦ ?_
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
    exact hint ψ hψ hsupp
  · intro s hs
    exact False.elim (hab (hs.1.trans hs.2))

/-- **2D fundamental lemma of the calculus of variations on space-time rectangles**: if
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is continuous on `spaceTimeRect xl xr T` and
`rectIntegral xl xr 0 T (fun p ↦ f p * φ p) = 0` for every $C^\infty$ function $\varphi$ with
compact topological support contained in `spaceTimeRect xl xr T`, then $f$ vanishes identically on
`spaceTimeRect xl xr T`. -/
theorem eq_zero_of_rectIntegral_mul_test_eq_zero {xl xr T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (spaceTimeRect xl xr T))
    (hint : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ spaceTimeRect xl xr T →
      rectIntegral xl xr 0 T (fun p ↦ f p * φ p) = 0) :
    ∀ p ∈ spaceTimeRect xl xr T, f p = 0 := by
  by_cases hne : (spaceTimeRect xl xr T).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hxlxr : xl ≤ xr := (hp₀.1.1.trans hp₀.1.2).le
    have hT : 0 ≤ T := (hp₀.2.1.trans hp₀.2.2).le
    refine eq_zero_of_setIntegral_mul_test_eq_zero volume (isOpen_spaceTimeRect xl xr T) hf
      fun φ hφ hsupp ↦ ?_
    have hcont : Continuous (fun p ↦ f p * φ p) :=
      continuous_mul_of_tsupport_subset (isOpen_spaceTimeRect xl xr T) hf hφ.continuous hsupp
    rw [spaceTimeRect_def, ← rectIntegral_eq_setIntegral_Ioo hxlxr hT hcont.continuousOn]
    exact hint φ hφ hsupp
  · intro p hp
    exact False.elim (hne ⟨p, hp⟩)

/-- Every function whose topological support is contained in `spaceTimeRect xl xr T` vanishes
identically along all four boundary lines $x = x_l$, $x = x_r$, $t = 0$, and $t = T$. -/
theorem eq_zero_on_boundary_of_tsupport_subset_spaceTimeRect {xl xr T : ℝ} {φ : ℝ × ℝ → ℝ}
    (hsupp : tsupport φ ⊆ spaceTimeRect xl xr T) :
    (∀ t, φ (xl, t) = 0) ∧ (∀ t, φ (xr, t) = 0) ∧ (∀ x, φ (x, 0) = 0) ∧ (∀ x, φ (x, T) = 0) := by
  have hout : ∀ p, p ∉ spaceTimeRect xl xr T → φ p = 0 := fun p hp ↦
    Function.notMem_support.mp fun hm ↦ hp (hsupp (subset_tsupport _ hm))
  exact ⟨fun t ↦ hout (xl, t) fun h ↦ lt_irrefl xl h.1.1,
    fun t ↦ hout (xr, t) fun h ↦ lt_irrefl xr h.1.2,
    fun x ↦ hout (x, 0) fun h ↦ lt_irrefl 0 h.2.1,
    fun x ↦ hout (x, T) fun h ↦ lt_irrefl T h.2.2⟩

/-- Explicit $C^\infty$ boundary-trace cutoff `unitCutoff T s` on $\mathbb{R}$, equal to $1$ on
$(-\infty, T / 4]$ and $0$ on $[T / 2, \infty)$ when $T > 0$, used to localize initial/left
boundary traces while vanishing identically on the top/right boundaries. -/
def unitCutoff (T s : ℝ) : ℝ :=
  Real.smoothTransition ((2 * T - 4 * s) / T)

/-- Definitional expansion of `unitCutoff`. -/
theorem unitCutoff_def (T : ℝ) :
    unitCutoff T = fun s ↦ Real.smoothTransition ((2 * T - 4 * s) / T) := (rfl)

/-- Pointwise evaluation of `unitCutoff`. -/
@[grind =]
theorem unitCutoff_apply (T s : ℝ) :
    unitCutoff T s = Real.smoothTransition ((2 * T - 4 * s) / T) := (rfl)

/-- `unitCutoff T` is $C^n$ on $\mathbb{R}$ for every $n \in \mathbb{N}_\infty$ and
$T \in \mathbb{R}$. -/
theorem contDiff_unitCutoff (T : ℝ) {n : ℕ∞} : ContDiff ℝ n (unitCutoff T) := by
  rw [unitCutoff_def]
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub (contDiff_const.mul contDiff_id))).div_const T)

/-- `unitCutoff T` is $C^\infty$ (`ContDiff ℝ ∞`) on $\mathbb{R}$. -/
theorem contDiff_infty_unitCutoff (T : ℝ) : ContDiff ℝ ∞ (unitCutoff T) :=
  contDiff_unitCutoff T (n := ⊤)

/-- Nonnegativity of `unitCutoff`. -/
theorem unitCutoff_nonneg (T s : ℝ) : 0 ≤ unitCutoff T s :=
  Real.smoothTransition.nonneg _

/-- Upper bound `unitCutoff T s ≤ 1`. -/
theorem unitCutoff_le_one (T s : ℝ) : unitCutoff T s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- For $T > 0$ and $s \le T / 4$, `unitCutoff T s = 1`. -/
theorem unitCutoff_eq_one_of_le {T s : ℝ} (hT : 0 < T) (hs : s ≤ T / 4) :
    unitCutoff T s = 1 := by
  rw [unitCutoff_apply]
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div hT]
  linarith

/-- At the left/bottom endpoint $s = 0$, `unitCutoff T 0 = 1` whenever $T > 0$. -/
@[simp]
theorem unitCutoff_zero {T : ℝ} (hT : 0 < T) : unitCutoff T 0 = 1 :=
  unitCutoff_eq_one_of_le hT (by linarith)

/-- For $T > 0$ and $T / 2 \le s$, `unitCutoff T s = 0` (so `unitCutoff T T = 0`). -/
theorem unitCutoff_eq_zero_of_ge {T s : ℝ} (hT : 0 < T) (hs : T / 2 ≤ s) :
    unitCutoff T s = 0 := by
  rw [unitCutoff_apply]
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le

/-- At the right/top endpoint $s = T$, `unitCutoff T T = 0` whenever $T > 0$. -/
@[simp]
theorem unitCutoff_self {T : ℝ} (hT : 0 < T) : unitCutoff T T = 0 :=
  unitCutoff_eq_zero_of_ge hT (by linarith)

end LocalizationAndCutoff

/-! ### Parametric Leibniz differentiation under 2D rectangle and 1D interval integrals -/

section ParametricLeibniz

/-- **Parametric Leibniz differentiation for 1D interval integrals**: if $\delta > 0$, $a \le b$,
$G, G' : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ are jointly continuous on
$[-\delta, \delta] \times [a, b]$, and $\varepsilon \mapsto G(\varepsilon, s)$ has derivative
$G'(\varepsilon, s)$ for every $\varepsilon \in [-\delta, \delta]$ and $s \in [a, b]$, then
$\varepsilon \mapsto \int_a^b G(\varepsilon, s) \, ds$ has derivative
$\int_a^b G'(0, s) \, ds$ at $\varepsilon = 0$. -/
theorem hasDerivAt_intervalIntegral_of_continuousOn {δ a b : ℝ}
    {G G' : ℝ → ℝ → ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (-δ) δ ×ˢ Set.Icc a b))
    (hG' : ContinuousOn (Function.uncurry G') (Set.Icc (-δ) δ ×ˢ Set.Icc a b))
    (hderiv : ∀ ε ∈ Set.Icc (-δ) δ, ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun r ↦ G r s) (G' ε s) ε) :
    HasDerivAt (fun ε ↦ ∫ s in a..b, G ε s) (∫ s in a..b, G' 0 s) 0 := by
  have hK : IsCompact (Set.Icc (-δ) δ ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.bddAbove_image hG'.norm
  have hs_nhds : Set.Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hδ
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hsub : Ι a b ⊆ Set.Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ B) hs_nhds ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · refine eventually_of_mem hs_nhds fun ε hε ↦ ?_
    have hc : ContinuousOn (G ε) (Set.Icc a b) :=
      hG.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hε, hs⟩
    exact hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_uIoc hsub
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hG.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨h0_mem, hs⟩
  · have hc' : ContinuousOn (G' 0) (Set.Icc a b) :=
      hG'.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨h0_mem, hs⟩
    exact hc'.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_uIoc hsub
  · exact Eventually.of_forall fun s hs ε hε ↦ hB ⟨(ε, s), ⟨hε, hsub hs⟩, rfl⟩
  · exact Eventually.of_forall fun s hs ε hε ↦ hderiv ε hε s (hsub hs)

/-- **Parametric Leibniz differentiation for 2D rectangle integrals**: if $\delta > 0$,
$x_l \le x_r$, $t_0 \le t_1$, $F, F' : \mathbb{R} \to \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
are jointly continuous on $[-\delta, \delta] \times ([x_l, x_r] \times [t_0, t_1])$, and
$\varepsilon \mapsto F(\varepsilon, p)$ has derivative $F'(\varepsilon, p)$ on $[-\delta, \delta]$
for every $p \in [x_l, x_r] \times [t_0, t_1]$, then
$\varepsilon \mapsto \mathrm{rectIntegral}\; x_l \; x_r \; t_0 \; t_1 \; (F \; \varepsilon)$ has
derivative $\mathrm{rectIntegral}\; x_l \; x_r \; t_0 \; t_1 \; (F' \; 0)$ at $\varepsilon = 0$. -/
theorem hasDerivAt_rectIntegral_of_continuousOn {δ xl xr t0 t1 : ℝ}
    {F F' : ℝ → ℝ × ℝ → ℝ} (hδ : 0 < δ) (hx : xl ≤ xr) (ht : t0 ≤ t1)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc (-δ) δ ×ˢ (Set.Icc xl xr ×ˢ Set.Icc t0 t1)))
    (hF' : ContinuousOn (Function.uncurry F')
      (Set.Icc (-δ) δ ×ˢ (Set.Icc xl xr ×ˢ Set.Icc t0 t1)))
    (hderiv : ∀ ε ∈ Set.Icc (-δ) δ, ∀ p ∈ Set.Icc xl xr ×ˢ Set.Icc t0 t1,
      HasDerivAt (fun r ↦ F r p) (F' ε p) ε) :
    HasDerivAt (fun ε ↦ rectIntegral xl xr t0 t1 (F ε))
      (rectIntegral xl xr t0 t1 (F' 0)) 0 := by
  let Rcc : Set (ℝ × ℝ) := Set.Icc xl xr ×ˢ Set.Icc t0 t1
  let Roc : Set (ℝ × ℝ) := Set.Ioc xl xr ×ˢ Set.Ioc t0 t1
  have hKR : IsCompact Rcc := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact (Set.Icc (-δ) δ ×ˢ Rcc) := isCompact_Icc.prod hKR
  obtain ⟨B, hB⟩ := hK.bddAbove_image hF'.norm
  have hs_nhds : Set.Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hδ
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hsub : Roc ⊆ Rcc := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hmeas_oc : MeasurableSet Roc := measurableSet_Ioc.prod measurableSet_Ioc
  have hfin : volume Roc ≠ ⊤ :=
    ((measure_mono hsub).trans_lt hKR.measure_lt_top).ne
  have hd_set : HasDerivAt (fun ε ↦ ∫ p in Roc, F ε p) (∫ p in Roc, F' 0 p) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict Roc) (bound := fun _ ↦ B) hs_nhds ?_ ?_ ?_ ?_
      (integrableOn_const hfin) ?_).2
    · refine eventually_of_mem hs_nhds fun ε hε ↦ ?_
      have hc : ContinuousOn (F ε) Rcc :=
        hF.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hε, hp⟩
      exact hc.aestronglyMeasurable_of_subset_isCompact hKR hmeas_oc hsub
    · have hc0 : ContinuousOn (F 0) Rcc :=
        hF.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨h0_mem, hp⟩
      exact (hc0.integrableOn_compact hKR).mono_set hsub
    · have hc' : ContinuousOn (F' 0) Rcc :=
        hF'.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨h0_mem, hp⟩
      exact hc'.aestronglyMeasurable_of_subset_isCompact hKR hmeas_oc hsub
    · filter_upwards [ae_restrict_mem hmeas_oc] with p hp ε hε
      exact hB ⟨(ε, p), ⟨hε, hsub hp⟩, rfl⟩
    · filter_upwards [ae_restrict_mem hmeas_oc] with p hp ε hε
      exact hderiv ε hε p (hsub hp)
  have hF'0_cont : ContinuousOn (F' 0) Rcc :=
    hF'.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨h0_mem, hp⟩
  have heq_deriv : rectIntegral xl xr t0 t1 (F' 0) = ∫ p in Roc, F' 0 p :=
    rectIntegral_eq_setIntegral_Ioc hx ht hF'0_cont
  have hev : (fun ε ↦ rectIntegral xl xr t0 t1 (F ε)) =ᶠ[𝓝 0]
      fun ε ↦ ∫ p in Roc, F ε p := by
    filter_upwards [hs_nhds] with ε hε
    have hc : ContinuousOn (F ε) Rcc :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hε, hp⟩
    exact rectIntegral_eq_setIntegral_Ioc hx ht hc
  rw [heq_deriv]
  exact hd_set.congr_of_eventuallyEq hev

end ParametricLeibniz

end Papers.arxiv_2401_08814
