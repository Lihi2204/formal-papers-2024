module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maxim Olshanii and Danshyl Boodhoo, "Can one hear the full nonlinearity of a PDE from its small
excitations?", arXiv:2407.05215v2 (SciPost Phys. Core 8, 055 (2025),
DOI: 10.21468/SciPostPhysCore.8.3.055), https://arxiv.org/abs/2407.05215v2. Original paper
copyright (c) 2024–2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Three-Case Classification of Autonomous Second-Order ODEs `u''(x) = F(u(x))`

This file formalizes the three-case classification of global solutions to the autonomous
second-order ordinary differential equation `u''(x) = F(u(x))` for locally Lipschitz
nonlinearities `F : ℝ → ℝ` (and in particular `C^1` nonlinearities), together with
uniqueness, reflection and periodicity symmetries, mutual exclusivity of the three cases,
and explicit witnesses for all three regimes — including the `n = 2` Pöschl–Teller first
excited state example witnessing Case 2.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_05215.InverseLinearization`:

* `secondOrder_ode_unique`, `secondOrder_ode_unique_deriv`:
  global uniqueness of solutions to `u'' = F(u)` from Cauchy data `(u x₀, u' x₀)` when `F` is
  locally Lipschitz (or `C^1`).
* `even_about_of_deriv_eq_zero`, `even_add_sub_of_deriv_eq_zero`,
  `deriv_odd_about_of_deriv_eq_zero`, `deriv_odd_add_sub_of_deriv_eq_zero`:
  spatial reflection symmetry about any critical point `u' x₀ = 0`.
* `eq_const_of_deriv_eq_zero_of_apply_eq_zero`:
  constancy whenever `u' x₀ = 0` and `F (u x₀) = 0`.
* `periodic_of_two_deriv_eq_zero`, `periodic_abs_of_two_deriv_eq_zero`,
  `deriv_periodic_abs_of_two_deriv_eq_zero`:
  periodicity with period `2 * (x₂ - x₁)` (and `2 * |x₂ - x₁|`) from two critical points.
* `apply_ne_zero_of_deriv_eq_zero`,
  `isLocalMin_and_isolated_of_deriv_eq_zero_of_pos`,
  `isLocalMax_and_isolated_of_deriv_eq_zero_of_neg`:
  nondegeneracy, strict extremality, and isolation of critical points for non-constant solutions.
* `IsCase1Monotonic`, `IsCase2SingleExtremum`, `IsCase3Periodic`:
  the three solution regimes (monotonic, single spatially even extremum, and periodic with
  alternating extrema separated by a half-period).
* `case2_strictGlobalExtremum_and_halfLine_mono`:
  strict global extremality and opposite strict monotonicity on `(-∞, x₀]` and `[x₀, ∞)` in Case 2.
* `blankGordon_three_case_classification`,
  `blankGordon_three_case_classification_contDiff`:
  exhaustiveness of the three-case classification.
* `blankGordon_three_cases_mutually_exclusive`,
  `blankGordon_three_cases_mutually_exclusive_contDiff`:
  pairwise mutual exclusivity of Cases 1, 2, and 3 (supported by critical-point counts
  `deriv_ne_zero_of_isCase1Monotonic`, `existsUnique_deriv_eq_zero_of_isCase2SingleExtremum`,
  and `infinite_deriv_eq_zero_of_isCase3Periodic`).
* `tanhKink_case1`, `poschlTeller2_excited_case2`, `cosineWave_case3`:
  concrete witnesses for Cases 1, 2, and 3, including the `n = 2` Pöschl–Teller first excited
  state `δu₁(x) = -sech(x) tanh(x)` (`E₁ = -1`, `V(x) = -6 sech²(x)`, `ubar(x) = sech(x)`,
  `F(u) = u - 2 u³`).

## Source correspondence

Formalizes Section 5 (lines 455–489, eq. `npde0Bis` and the Case 2 `n = 2` Pöschl–Teller
first excited state example with eq. `linear_3`) of `arXiv:2407.05215v2` (Olshanii and Boodhoo,
*Can one hear the full nonlinearity of a PDE from its small excitations?*). The uniqueness
hypothesis (`LocallyLipschitz F`, satisfied in particular by any `ContDiff ℝ 1 F`) is made
explicit here, as standard for Picard–Lindelöf uniqueness in the autonomous second-order ODE
`u''(x) = F(u(x))`.
-/

@[expose] public section

namespace Papers.arxiv_2407_05215.InverseLinearization

open Filter Set Topology

/-! ### Private analytic helpers -/

private lemma continuous_sign_const_on_preconnected {g : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hg : Continuous g) (hne : ∀ x ∈ s, g x ≠ 0) :
    (∀ x ∈ s, 0 < g x) ∨ (∀ x ∈ s, g x < 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩ := h
  have hgx' : g x < 0 := lt_of_le_of_ne hgx (hne x hx)
  have hgy' : 0 < g y := lt_of_le_of_ne hgy (hne y hy).symm
  have hmem : (0 : ℝ) ∈ g '' s :=
    (hs.image g hg.continuousOn).Icc_subset
      (mem_image_of_mem g hx) (mem_image_of_mem g hy) ⟨hgx'.le, hgy'.le⟩
  obtain ⟨z, hz, hgz⟩ := hmem
  exact hne z hz hgz

private lemma locallyLipschitz_phaseMap {F : ℝ → ℝ} (hF : LocallyLipschitz F) :
    LocallyLipschitz (fun p : ℝ × ℝ ↦ (p.2, F p.1)) := by
  intro p
  obtain ⟨K, t, ht, hKt⟩ := hF p.1
  refine ⟨max 1 K, t ×ˢ Set.univ, ?_, ?_⟩
  · rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ht Filter.univ_mem
  · intro x hx y hy
    rw [Prod.edist_eq, Prod.edist_eq]
    simp only [ENNReal.coe_max, ENNReal.coe_one, max_le_iff]
    constructor
    · calc
        edist x.2 y.2 ≤ max (edist x.1 y.1) (edist x.2 y.2) := le_max_right _ _
        _ = 1 * max (edist x.1 y.1) (edist x.2 y.2) := (one_mul _).symm
        _ ≤ max 1 (K : ENNReal) * max (edist x.1 y.1) (edist x.2 y.2) := by
          gcongr
          exact le_max_left _ _
    · calc
        edist (F x.1) (F y.1) ≤ K * edist x.1 y.1 := hKt hx.1 hy.1
        _ ≤ max 1 (K : ENNReal) * max (edist x.1 y.1) (edist x.2 y.2) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh_ne]
  linarith [hsq]

private lemma hasDerivAt_inv_cosh (x : ℝ) :
    HasDerivAt (fun t ↦ (Real.cosh t)⁻¹) (-(Real.cosh x)⁻¹ * Real.tanh x) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  convert (Real.hasDerivAt_cosh x).inv hcosh_ne using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]

/-! ### Section 1: Uniqueness and fundamental symmetries of `u'' = F(u)` -/

section UniquenessAndSymmetries

variable {F : ℝ → ℝ}

/-- Global Cauchy uniqueness for the autonomous second-order ODE `u''(x) = F(u(x))` when `F` is
locally Lipschitz: two global solutions agreeing in value and first derivative at a single point
`x₀` agree everywhere along with their first derivatives. -/
theorem secondOrder_ode_unique (hF : LocallyLipschitz F)
    {u₁ u₁' u₂ u₂' : ℝ → ℝ} {x₀ : ℝ}
    (hu₁ : ∀ x, HasDerivAt u₁ (u₁' x) x)
    (hu₁' : ∀ x, HasDerivAt u₁' (F (u₁ x)) x)
    (hu₂ : ∀ x, HasDerivAt u₂ (u₂' x) x)
    (hu₂' : ∀ x, HasDerivAt u₂' (F (u₂ x)) x)
    (h0 : u₁ x₀ = u₂ x₀) (h0' : u₁' x₀ = u₂' x₀) :
    ∀ x, u₁ x = u₂ x ∧ u₁' x = u₂' x := by
  intro x
  let a : ℝ := min x x₀ - 1
  let b : ℝ := max x x₀ + 1
  have hx₀ : x₀ ∈ Ioo a b := ⟨by grind, by grind⟩
  have hx : x ∈ Icc a b := ⟨by grind, by grind⟩
  let γ₁ : ℝ → ℝ × ℝ := fun t ↦ (u₁ t, u₁' t)
  let γ₂ : ℝ → ℝ × ℝ := fun t ↦ (u₂ t, u₂' t)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, F p.1)
  have hγ₁_cont : Continuous γ₁ :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hu₁ t).continuousAt).prodMk
      (continuous_iff_continuousAt.mpr fun t ↦ (hu₁' t).continuousAt)
  have hγ₂_cont : Continuous γ₂ :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hu₂ t).continuousAt).prodMk
      (continuous_iff_continuousAt.mpr fun t ↦ (hu₂' t).continuousAt)
  let K : Set (ℝ × ℝ) := γ₁ '' Icc a b ∪ γ₂ '' Icc a b
  have hK_compact : IsCompact K :=
    (isCompact_Icc.image hγ₁_cont).union (isCompact_Icc.image hγ₂_cont)
  have hΦ_loc : LocallyLipschitzOn K Φ := fun p _ ↦ by
    obtain ⟨L, t, ht, hL⟩ := locallyLipschitz_phaseMap hF p
    exact ⟨L, t, nhdsWithin_le_nhds ht, hL⟩
  obtain ⟨L, hL⟩ := hΦ_loc.exists_lipschitzOnWith_of_compact hK_compact
  have heqOn : EqOn γ₁ γ₂ (Icc a b) :=
    ODE_solution_unique_of_mem_Icc (v := fun _ ↦ Φ) (s := fun _ ↦ K) (K := L)
      (fun _ _ ↦ hL) hx₀
      hγ₁_cont.continuousOn (fun t _ ↦ (hu₁ t).prodMk (hu₁' t))
      (fun t ht ↦ Or.inl (mem_image_of_mem γ₁ (Ioo_subset_Icc_self ht)))
      hγ₂_cont.continuousOn (fun t _ ↦ (hu₂ t).prodMk (hu₂' t))
      (fun t ht ↦ Or.inr (mem_image_of_mem γ₂ (Ioo_subset_Icc_self ht)))
      (Prod.ext h0 h0')
  have hpair : γ₁ x = γ₂ x := heqOn hx
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

/-- `deriv`-formulated Cauchy uniqueness for `deriv (deriv u) x = F (u x)` when `F` is `C^1`. -/
theorem secondOrder_ode_unique_deriv (hF : ContDiff ℝ 1 F)
    {u₁ u₂ : ℝ → ℝ} {x₀ : ℝ}
    (hu₁ : Differentiable ℝ u₁) (hu₁' : Differentiable ℝ (deriv u₁))
    (hode₁ : ∀ x, deriv (deriv u₁) x = F (u₁ x))
    (hu₂ : Differentiable ℝ u₂) (hu₂' : Differentiable ℝ (deriv u₂))
    (hode₂ : ∀ x, deriv (deriv u₂) x = F (u₂ x))
    (h0 : u₁ x₀ = u₂ x₀) (h0' : deriv u₁ x₀ = deriv u₂ x₀) :
    ∀ x, u₁ x = u₂ x ∧ deriv u₁ x = deriv u₂ x :=
  secondOrder_ode_unique hF.locallyLipschitz
    (fun x ↦ (hu₁ x).hasDerivAt)
    (fun x ↦ hode₁ x ▸ (hu₁' x).hasDerivAt)
    (fun x ↦ (hu₂ x).hasDerivAt)
    (fun x ↦ hode₂ x ▸ (hu₂' x).hasDerivAt)
    h0 h0'

private lemma reflect_solution_eq (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₀ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h0 : u' x₀ = 0) :
    ∀ x, u (2 * x₀ - x) = u x ∧ -u' (2 * x₀ - x) = u' x := by
  have hv : ∀ x, HasDerivAt (fun t ↦ u (2 * x₀ - t)) (-u' (2 * x₀ - x)) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * x₀ - t) (0 - 1) x :=
      (hasDerivAt_const x (2 * x₀)).sub (hasDerivAt_id x)
    have hcomp := (hu (2 * x₀ - x)).comp x hlin
    convert hcomp using 1
    · ext t; rfl
    · ring
  have hv' : ∀ x, HasDerivAt (fun t ↦ -u' (2 * x₀ - t)) (F (u (2 * x₀ - x))) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * x₀ - t) (0 - 1) x :=
      (hasDerivAt_const x (2 * x₀)).sub (hasDerivAt_id x)
    have hcomp := ((hu' (2 * x₀ - x)).comp x hlin).neg
    convert hcomp using 1
    · ext t; rfl
    · ring
  exact secondOrder_ode_unique hF hv hv' hu hu' (by ring_nf) (by ring_nf; simp [h0])

/-- If `u' x₀ = 0` for a solution of `u'' = F(u)` with `LocallyLipschitz F`, then `u` is spatially
even under reflection `x ↦ 2 * x₀ - x` about `x₀`. -/
theorem even_about_of_deriv_eq_zero (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₀ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h0 : u' x₀ = 0) :
    ∀ x, u (2 * x₀ - x) = u x :=
  fun x ↦ (reflect_solution_eq hF hu hu' h0 x).1

/-- If `u' x₀ = 0` for a solution of `u'' = F(u)` with `LocallyLipschitz F`, then
`u (x₀ + h) = u (x₀ - h)` for all `h : ℝ`. -/
theorem even_add_sub_of_deriv_eq_zero (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₀ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h0 : u' x₀ = 0) :
    ∀ h, u (x₀ + h) = u (x₀ - h) := fun h ↦ by
  have he := even_about_of_deriv_eq_zero hF hu hu' h0 (x₀ - h)
  have harg : 2 * x₀ - (x₀ - h) = x₀ + h := by ring
  rwa [harg] at he

/-- If `u' x₀ = 0` for a solution of `u'' = F(u)` with `LocallyLipschitz F`, then `u'` is
spatially odd under reflection `x ↦ 2 * x₀ - x` about `x₀`. -/
theorem deriv_odd_about_of_deriv_eq_zero (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₀ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h0 : u' x₀ = 0) :
    ∀ x, u' (2 * x₀ - x) = -u' x := fun x ↦ by
  linarith [(reflect_solution_eq hF hu hu' h0 x).2]

/-- If `u' x₀ = 0` for a solution of `u'' = F(u)` with `LocallyLipschitz F`, then
`u' (x₀ + h) = -u' (x₀ - h)` for all `h : ℝ`. -/
theorem deriv_odd_add_sub_of_deriv_eq_zero (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₀ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h0 : u' x₀ = 0) :
    ∀ h, u' (x₀ + h) = -u' (x₀ - h) := fun h ↦ by
  have ho := deriv_odd_about_of_deriv_eq_zero hF hu hu' h0 (x₀ - h)
  have harg : 2 * x₀ - (x₀ - h) = x₀ + h := by ring
  rwa [harg] at ho

/-- If `u' x₀ = 0` and `F (u x₀) = 0` for a solution of `u'' = F(u)` with `LocallyLipschitz F`,
then `u` is identically equal to `u x₀`. -/
theorem eq_const_of_deriv_eq_zero_of_apply_eq_zero (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₀ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h0 : u' x₀ = 0) (hF0 : F (u x₀) = 0) :
    ∀ x, u x = u x₀ := by
  have hc : ∀ x, HasDerivAt (fun _ : ℝ ↦ u x₀) ((fun _ : ℝ ↦ (0 : ℝ)) x) x :=
    fun x ↦ hasDerivAt_const x (u x₀)
  have hc' : ∀ x, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (F (u x₀)) x := fun x ↦ by
    rw [hF0]
    exact hasDerivAt_const x (0 : ℝ)
  intro x
  exact (secondOrder_ode_unique hF hu hu' hc hc' rfl h0 x).1

/-- Two critical points `u' x₁ = 0` and `u' x₂ = 0` of a solution to `u'' = F(u)` with
`LocallyLipschitz F` force `u` to be periodic with period `2 * (x₂ - x₁)`. -/
theorem periodic_of_two_deriv_eq_zero (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h1 : u' x₁ = 0) (h2 : u' x₂ = 0) :
    Function.Periodic u (2 * (x₂ - x₁)) := by
  intro x
  have he1 := even_about_of_deriv_eq_zero hF hu hu' h1 x
  have he2 := even_about_of_deriv_eq_zero hF hu hu' h2 (2 * x₁ - x)
  have harg : 2 * x₂ - (2 * x₁ - x) = x + 2 * (x₂ - x₁) := by ring
  rw [harg] at he2
  exact he2.trans he1

/-- Two critical points `u' x₁ = 0` and `u' x₂ = 0` of a solution to `u'' = F(u)` with
`LocallyLipschitz F` force `u` to be periodic with period `2 * |x₂ - x₁|`. -/
theorem periodic_abs_of_two_deriv_eq_zero (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h1 : u' x₁ = 0) (h2 : u' x₂ = 0) :
    Function.Periodic u (2 * |x₂ - x₁|) := by
  rcases le_total x₁ x₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact periodic_of_two_deriv_eq_zero hF hu hu' h1 h2
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact periodic_of_two_deriv_eq_zero hF hu hu' h2 h1

/-- Two critical points `u' x₁ = 0` and `u' x₂ = 0` of a solution to `u'' = F(u)` with
`LocallyLipschitz F` force `u'` to be periodic with period `2 * |x₂ - x₁|`. -/
theorem deriv_periodic_abs_of_two_deriv_eq_zero (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h1 : u' x₁ = 0) (h2 : u' x₂ = 0) :
    Function.Periodic u' (2 * |x₂ - x₁|) := by
  have hp := periodic_abs_of_two_deriv_eq_zero hF hu hu' h1 h2
  intro x
  have hshift : HasDerivAt (fun t ↦ u (t + 2 * |x₂ - x₁|)) (u' (x + 2 * |x₂ - x₁|)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t + 2 * |x₂ - x₁|) 1 x :=
      (hasDerivAt_id x).add_const (2 * |x₂ - x₁|)
    simpa [Function.comp_def, mul_one] using (hu (x + 2 * |x₂ - x₁|)).comp x hlin
  have hfun : (fun t ↦ u (t + 2 * |x₂ - x₁|)) = u := funext hp
  rw [hfun] at hshift
  exact hshift.unique (hu x)

end UniquenessAndSymmetries

/-! ### Section 2: Critical point classification for non-constant solutions -/

section CriticalPoints

variable {F : ℝ → ℝ}

/-- At any critical point `u' x₀ = 0` of a non-constant solution of `u'' = F(u)` with
`LocallyLipschitz F`, the second derivative `F (u x₀)` is nonzero. -/
theorem apply_ne_zero_of_deriv_eq_zero (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ} {x₀ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (hnc : ∃ a b, u a ≠ u b) (h0 : u' x₀ = 0) :
    F (u x₀) ≠ 0 := by
  intro hF0
  have hconst := eq_const_of_deriv_eq_zero_of_apply_eq_zero hF hu hu' h0 hF0
  obtain ⟨a, b, hab⟩ := hnc
  exact hab ((hconst a).trans (hconst b).symm)

private lemma exists_sign_nhds_of_deriv_eq_zero_of_pos
    {u' : ℝ → ℝ} {x₀ c : ℝ}
    (hu' : HasDerivAt u' c x₀) (h0 : u' x₀ = 0) (hc : 0 < c) :
    ∃ δ > 0, (∀ x ∈ Ioo x₀ (x₀ + δ), 0 < u' x) ∧ (∀ x ∈ Ioo (x₀ - δ) x₀, u' x < 0) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hu'
  have hev : ∀ᶠ x in 𝓝[≠] x₀, 0 < slope u' x₀ x :=
    hslope.eventually (Ioi_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2]
    have hsl := hball hdist hx.1.ne'
    rw [slope_def_field, h0, sub_zero] at hsl
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hx.1)).mp hsl
  · intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      linarith [hx.1]
    have hsl := hball hdist hx.2.ne
    rw [slope_def_field, h0, sub_zero] at hsl
    exact (div_pos_iff.mp hsl).elim
      (fun h ↦ absurd h.2 (not_lt_of_gt (sub_neg.mpr hx.2))) And.left

/-- If `u' x₀ = 0` and `0 < F (u x₀)` at a critical point of `u'' = F(u)`, then `x₀` is a strict
local minimum of `u` and an isolated zero of `u'`. -/
theorem isLocalMin_and_isolated_of_deriv_eq_zero_of_pos
    {u u' : ℝ → ℝ} {x₀ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h0 : u' x₀ = 0) (hpos : 0 < F (u x₀)) :
    IsLocalMin u x₀ ∧
      ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), x ≠ x₀ → u x₀ < u x ∧ u' x ≠ 0 := by
  obtain ⟨δ, hδ, hright, hleft⟩ :=
    exists_sign_nhds_of_deriv_eq_zero_of_pos (hu' x₀) h0 hpos
  have hstrict : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), x ≠ x₀ → u x₀ < u x ∧ u' x ≠ 0 := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn u (Icc x x₀) :=
        fun t _ ↦ (hu t).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u u' hlt hcont (fun t _ ↦ hu t)
      have hc' : c ∈ Ioo (x₀ - δ) x₀ := ⟨lt_trans hx.1 hc.1, hc.2⟩
      have hneg : u' c < 0 := hleft c hc'
      have hsub : 0 < x₀ - x := sub_pos.mpr hlt
      have hlt_u : u x₀ < u x := by
        have h1 : (u x₀ - u x) / (x₀ - x) < 0 := hslope ▸ hneg
        have hnum : u x₀ - u x < 0 :=
          (div_neg_iff.mp h1).elim (fun h ↦ absurd h.2 (not_lt_of_gt hsub)) And.left
        linarith
      exact ⟨hlt_u, (hleft x ⟨hx.1, hlt⟩).ne⟩
    · have hcont : ContinuousOn u (Icc x₀ x) :=
        fun t _ ↦ (hu t).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u u' hgt hcont (fun t _ ↦ hu t)
      have hc' : c ∈ Ioo x₀ (x₀ + δ) := ⟨hc.1, lt_trans hc.2 hx.2⟩
      have hpos' : 0 < u' c := hright c hc'
      have hsub : 0 < x - x₀ := sub_pos.mpr hgt
      have hlt_u : u x₀ < u x := by
        have h1 : 0 < (u x - u x₀) / (x - x₀) := hslope ▸ hpos'
        linarith [(div_pos_iff_of_pos_right hsub).mp h1]
      exact ⟨hlt_u, (hright x ⟨hgt, hx.2⟩).ne'⟩
  refine ⟨?_, δ, hδ, hstrict⟩
  have hmem : Ioo (x₀ - δ) (x₀ + δ) ∈ 𝓝 x₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  refine Filter.mem_of_superset hmem fun x hx ↦ ?_
  by_cases hne : x = x₀
  · simp [hne]
  · exact (hstrict x hx hne).1.le

/-- If `u' x₀ = 0` and `F (u x₀) < 0` at a critical point of `u'' = F(u)`, then `x₀` is a strict
local maximum of `u` and an isolated zero of `u'`. -/
theorem isLocalMax_and_isolated_of_deriv_eq_zero_of_neg
    {u u' : ℝ → ℝ} {x₀ : ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h0 : u' x₀ = 0) (hneg : F (u x₀) < 0) :
    IsLocalMax u x₀ ∧
      ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), x ≠ x₀ → u x < u x₀ ∧ u' x ≠ 0 := by
  have hres := isLocalMin_and_isolated_of_deriv_eq_zero_of_pos
    (F := fun y ↦ -F (-y))
    (u := fun x ↦ -u x) (u' := fun x ↦ -u' x) (x₀ := x₀)
    (fun x ↦ (hu x).neg)
    (fun x ↦ by
      have hn : HasDerivAt (fun t ↦ -u' t) (-F (u x)) x := (hu' x).neg
      simpa only [neg_neg] using hn)
    (by simp [h0]) (by simpa using neg_pos.mpr hneg)
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg] using hres.1.neg
  · obtain ⟨δ, hδ, hstrict⟩ := hres.2
    refine ⟨δ, hδ, fun x hx hne ↦ ?_⟩
    obtain ⟨hlt, hnz⟩ := hstrict x hx hne
    exact ⟨by linarith, by simpa using hnz⟩

end CriticalPoints

/-! ### Section 3: The three-case classification and mutual exclusivity -/

/-- Case 1 of the autonomous second-order ODE classification: `u` is globally monotonic
(either nondecreasing or nonincreasing on `ℝ`). -/
def IsCase1Monotonic (u : ℝ → ℝ) : Prop :=
  Monotone u ∨ Antitone u

/-- Case 2 of the autonomous second-order ODE classification: `u` has a unique critical point
`x₀`, which is a local extremum, and `u` is spatially even about `x₀`. -/
def IsCase2SingleExtremum (u u' : ℝ → ℝ) : Prop :=
  ∃ x₀ : ℝ,
    (IsLocalMin u x₀ ∨ IsLocalMax u x₀) ∧
    (∀ x, u' x = 0 ↔ x = x₀) ∧
    (∀ h, u (x₀ + h) = u (x₀ - h))

/-- Case 3 of the autonomous second-order ODE classification: `u` is periodic with alternating
local minimum and local maximum separated by a half-period, spatially even about every critical
point, and having no other critical points in a period. -/
def IsCase3Periodic (u u' : ℝ → ℝ) : Prop :=
  ∃ xMin xMax : ℝ,
    xMin ≠ xMax ∧
    IsLocalMin u xMin ∧
    IsLocalMax u xMax ∧
    (∀ x ∈ Ioo (min xMin xMax) (max xMin xMax), u' x ≠ 0) ∧
    Function.Periodic u (2 * |xMax - xMin|) ∧
    (∀ x₀, u' x₀ = 0 → ∀ h, u (x₀ + h) = u (x₀ - h)) ∧
    (∀ x ∈ Ico (min xMin xMax) (min xMin xMax + 2 * |xMax - xMin|),
      u' x = 0 ↔ x = min xMin xMax ∨ x = max xMin xMax)

/-- Definitional characterization of `IsCase1Monotonic`. -/
theorem isCase1Monotonic_iff {u : ℝ → ℝ} :
    IsCase1Monotonic u ↔ Monotone u ∨ Antitone u :=
  Iff.rfl

/-- Definitional characterization of `IsCase2SingleExtremum`. -/
theorem isCase2SingleExtremum_iff {u u' : ℝ → ℝ} :
    IsCase2SingleExtremum u u' ↔
      ∃ x₀ : ℝ,
        (IsLocalMin u x₀ ∨ IsLocalMax u x₀) ∧
        (∀ x, u' x = 0 ↔ x = x₀) ∧
        (∀ h, u (x₀ + h) = u (x₀ - h)) :=
  Iff.rfl

/-- Definitional characterization of `IsCase3Periodic`. -/
theorem isCase3Periodic_iff {u u' : ℝ → ℝ} :
    IsCase3Periodic u u' ↔
      ∃ xMin xMax : ℝ,
        xMin ≠ xMax ∧
        IsLocalMin u xMin ∧
        IsLocalMax u xMax ∧
        (∀ x ∈ Ioo (min xMin xMax) (max xMin xMax), u' x ≠ 0) ∧
        Function.Periodic u (2 * |xMax - xMin|) ∧
        (∀ x₀, u' x₀ = 0 → ∀ h, u (x₀ + h) = u (x₀ - h)) ∧
        (∀ x ∈ Ico (min xMin xMax) (min xMin xMax + 2 * |xMax - xMin|),
          u' x = 0 ↔ x = min xMin xMax ∨ x = max xMin xMax) :=
  Iff.rfl

section Classification

variable {F : ℝ → ℝ}

/-- In Case 2, the unique critical point `x₀` of a solution to `u'' = F(u)` with
`LocallyLipschitz F` is in fact a strict global extremum, and `u` is strictly monotone and
strictly antitone on opposite half-lines `(-∞, x₀]` and `[x₀, ∞)`. -/
theorem case2_strictGlobalExtremum_and_halfLine_mono (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (h2 : IsCase2SingleExtremum u u') :
    ∃ x₀ : ℝ,
      (∀ x, u' x = 0 ↔ x = x₀) ∧
      (∀ h, u (x₀ + h) = u (x₀ - h)) ∧
      (((∀ x ≠ x₀, u x₀ < u x) ∧ StrictAntiOn u (Iic x₀) ∧ StrictMonoOn u (Ici x₀)) ∨
       ((∀ x ≠ x₀, u x < u x₀) ∧ StrictMonoOn u (Iic x₀) ∧ StrictAntiOn u (Ici x₀))) := by
  obtain ⟨x₀, _, huniq, heven⟩ := h2
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hu'_cont : Continuous u' := continuous_iff_continuousAt.mpr fun x ↦ (hu' x).continuousAt
  have hderiv : ∀ x, deriv u x = u' x := fun x ↦ (hu x).deriv
  have h0 : u' x₀ = 0 := (huniq x₀).mpr rfl
  have hodd := deriv_odd_add_sub_of_deriv_eq_zero hF hu hu' h0
  have hne_right : ∀ x ∈ Ioi x₀, u' x ≠ 0 := fun x hx hzero ↦
    hx.ne' ((huniq x).mp hzero)
  refine ⟨x₀, huniq, heven, ?_⟩
  rcases continuous_sign_const_on_preconnected isPreconnected_Ioi hu'_cont hne_right with
    hpos | hneg
  · have hneg_left : ∀ x ∈ Iio x₀, u' x < 0 := fun x hx ↦ by
      have hpos_r : 0 < u' (x₀ + (x₀ - x)) := hpos (x₀ + (x₀ - x)) (by
        change x₀ < x₀ + (x₀ - x)
        linarith [hx.out])
      have hsym := hodd (x₀ - x)
      have hsub : x₀ - (x₀ - x) = x := by ring
      rw [hsub] at hsym
      linarith
    have hanti : StrictAntiOn u (Iic x₀) :=
      strictAntiOn_of_deriv_neg (convex_Iic x₀) hu_cont.continuousOn fun x hx ↦ by
        rw [interior_Iic] at hx
        rw [hderiv x]
        exact hneg_left x hx
    have hmono : StrictMonoOn u (Ici x₀) :=
      strictMonoOn_of_deriv_pos (convex_Ici x₀) hu_cont.continuousOn fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [hderiv x]
        exact hpos x hx
    left
    refine ⟨fun x hne ↦ ?_, hanti, hmono⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti hlt.le le_rfl hlt
    · exact hmono le_rfl hgt.le hgt
  · have hpos_left : ∀ x ∈ Iio x₀, 0 < u' x := fun x hx ↦ by
      have hneg_r : u' (x₀ + (x₀ - x)) < 0 := hneg (x₀ + (x₀ - x)) (by
        change x₀ < x₀ + (x₀ - x)
        linarith [hx.out])
      have hsym := hodd (x₀ - x)
      have hsub : x₀ - (x₀ - x) = x := by ring
      rw [hsub] at hsym
      linarith
    have hmono : StrictMonoOn u (Iic x₀) :=
      strictMonoOn_of_deriv_pos (convex_Iic x₀) hu_cont.continuousOn fun x hx ↦ by
        rw [interior_Iic] at hx
        rw [hderiv x]
        exact hpos_left x hx
    have hanti : StrictAntiOn u (Ici x₀) :=
      strictAntiOn_of_deriv_neg (convex_Ici x₀) hu_cont.continuousOn fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [hderiv x]
        exact hneg x hx
    right
    refine ⟨fun x hne ↦ ?_, hmono, hanti⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono hlt.le le_rfl hlt
    · exact hanti le_rfl hgt.le hgt

private lemma exists_consecutive_zeros (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (hnc : ∃ a b, u a ≠ u b)
    {x₁ x₂ : ℝ} (hlt : x₁ < x₂) (h1 : u' x₁ = 0) (h2 : u' x₂ = 0) :
    ∃ b : ℝ, x₁ < b ∧ u' b = 0 ∧ ∀ x ∈ Ioo x₁ b, u' x ≠ 0 := by
  have hF1 : F (u x₁) ≠ 0 := apply_ne_zero_of_deriv_eq_zero hF hu hu' hnc h1
  have hisol : ∃ δ > 0, ∀ x ∈ Ioo (x₁ - δ) (x₁ + δ), x ≠ x₁ → u' x ≠ 0 := by
    rcases lt_or_gt_of_ne hF1 with hneg | hpos
    · obtain ⟨_, δ, hδ, hs⟩ := isLocalMax_and_isolated_of_deriv_eq_zero_of_neg hu hu' h1 hneg
      exact ⟨δ, hδ, fun x hx hne ↦ (hs x hx hne).2⟩
    · obtain ⟨_, δ, hδ, hs⟩ := isLocalMin_and_isolated_of_deriv_eq_zero_of_pos hu hu' h1 hpos
      exact ⟨δ, hδ, fun x hx hne ↦ (hs x hx hne).2⟩
  obtain ⟨δ, hδ, hδ_nz⟩ := hisol
  let S : Set ℝ := {x ∈ Ioc x₁ x₂ | u' x = 0}
  have hS_ne : S.Nonempty := ⟨x₂, ⟨hlt, le_rfl⟩, h2⟩
  have hS_lb : ∀ x ∈ S, x₁ + δ ≤ x := by
    intro x hx
    by_contra hlt_x
    push Not at hlt_x
    have hmem : x ∈ Ioo (x₁ - δ) (x₁ + δ) := ⟨by linarith [hx.1.1], hlt_x⟩
    exact hδ_nz x hmem hx.1.1.ne' hx.2
  have hS_eq : S = Icc (x₁ + δ) x₂ ∩ {x | u' x = 0} := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨hS_lb x hx, hx.1.2⟩, hx.2⟩
    · intro hx
      exact ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
  have hu'_cont : Continuous u' := continuous_iff_continuousAt.mpr fun x ↦ (hu' x).continuousAt
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Icc.inter (isClosed_eq hu'_cont continuous_const)
  have hS_bdd : BddBelow S := ⟨x₁ + δ, fun x hx ↦ hS_lb x hx⟩
  let b : ℝ := sInf S
  have hb_mem : b ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hb_le : b ≤ x₂ := csInf_le hS_bdd ⟨⟨hlt, le_rfl⟩, h2⟩
  refine ⟨b, hb_mem.1.1, hb_mem.2, fun x hx hzx ↦ ?_⟩
  have hxS : x ∈ S := ⟨⟨hx.1, hx.2.le.trans hb_le⟩, hzx⟩
  exact not_le_of_gt hx.2 (csInf_le hS_bdd hxS)

private lemma case3_of_consecutive_zeros (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (hnc : ∃ a b, u a ≠ u b)
    {a b : ℝ} (hab : a < b) (ha : u' a = 0) (hb : u' b = 0)
    (hno : ∀ x ∈ Ioo a b, u' x ≠ 0) :
    IsCase3Periodic u u' := by
  have hu'_cont : Continuous u' := continuous_iff_continuousAt.mpr fun x ↦ (hu' x).continuousAt
  have hFa : F (u a) ≠ 0 := apply_ne_zero_of_deriv_eq_zero hF hu hu' hnc ha
  have hFb : F (u b) ≠ 0 := apply_ne_zero_of_deriv_eq_zero hF hu hu' hnc hb
  have hperiod_ab : Function.Periodic u (2 * (b - a)) :=
    periodic_of_two_deriv_eq_zero hF hu hu' ha hb
  have heven_all : ∀ x₀, u' x₀ = 0 → ∀ h, u (x₀ + h) = u (x₀ - h) :=
    fun x₀ h0 ↦ even_add_sub_of_deriv_eq_zero hF hu hu' h0
  have hzeros_period : ∀ x ∈ Ico a (a + 2 * (b - a)), u' x = 0 ↔ x = a ∨ x = b := by
    intro x hx
    constructor
    · intro hzx
      rcases lt_trichotomy x b with hlt | rfl | hgt
      · rcases eq_or_lt_of_le hx.1 with rfl | hax
        · exact Or.inl rfl
        · exact absurd hzx (hno x ⟨hax, hlt⟩)
      · exact Or.inr rfl
      · have href_mem : 2 * b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith⟩
        have hodd := deriv_odd_about_of_deriv_eq_zero hF hu hu' hb x
        have hz_ref : u' (2 * b - x) = 0 := by linarith
        exact absurd hz_ref (hno (2 * b - x) href_mem)
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
  rcases continuous_sign_const_on_preconnected isPreconnected_Ioo hu'_cont hno with
    hpos | hneg
  · have hFa_pos : 0 < F (u a) := by
      rcases lt_or_gt_of_ne hFa with hlt | hgt
      · exfalso
        obtain ⟨δ, hδ, hr, _⟩ := exists_sign_nhds_of_deriv_eq_zero_of_pos
          (hu' a).neg (by simp [ha]) (neg_pos.mpr hlt)
        let t : ℝ := a + min (δ / 2) ((b - a) / 2)
        have ht1 : t ∈ Ioo a (a + δ) := by
          dsimp [t]
          exact ⟨by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))],
            by linarith [min_le_left (δ / 2) ((b - a) / 2)]⟩
        have ht2 : t ∈ Ioo a b := by
          dsimp [t]
          exact ⟨by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))],
            by linarith [min_le_right (δ / 2) ((b - a) / 2)]⟩
        have h1 : 0 < -u' t := hr t ht1
        have h2 : 0 < u' t := hpos t ht2
        linarith
      · exact hgt
    have hFb_neg : F (u b) < 0 := by
      rcases lt_or_gt_of_ne hFb with hlt | hgt
      · exact hlt
      · exfalso
        obtain ⟨δ, hδ, _, hl⟩ := exists_sign_nhds_of_deriv_eq_zero_of_pos (hu' b) hb hgt
        let t : ℝ := b - min (δ / 2) ((b - a) / 2)
        have ht1 : t ∈ Ioo (b - δ) b := by
          dsimp [t]
          exact ⟨by linarith [min_le_left (δ / 2) ((b - a) / 2)],
            by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]⟩
        have ht2 : t ∈ Ioo a b := by
          dsimp [t]
          exact ⟨by linarith [min_le_right (δ / 2) ((b - a) / 2)],
            by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]⟩
        have h1 : u' t < 0 := hl t ht1
        have h2 : 0 < u' t := hpos t ht2
        linarith
    refine ⟨a, b, hab.ne,
      (isLocalMin_and_isolated_of_deriv_eq_zero_of_pos hu hu' ha hFa_pos).1,
      (isLocalMax_and_isolated_of_deriv_eq_zero_of_neg hu hu' hb hFb_neg).1,
      ?_, ?_, heven_all, ?_⟩
    · simpa [min_eq_left hab.le, max_eq_right hab.le] using hno
    · simpa [abs_of_pos (sub_pos.mpr hab)] using hperiod_ab
    · simpa [min_eq_left hab.le, max_eq_right hab.le, abs_of_pos (sub_pos.mpr hab)] using
        hzeros_period
  · have hFa_neg : F (u a) < 0 := by
      rcases lt_or_gt_of_ne hFa with hlt | hgt
      · exact hlt
      · exfalso
        obtain ⟨δ, hδ, hr, _⟩ := exists_sign_nhds_of_deriv_eq_zero_of_pos (hu' a) ha hgt
        let t : ℝ := a + min (δ / 2) ((b - a) / 2)
        have ht1 : t ∈ Ioo a (a + δ) := by
          dsimp [t]
          exact ⟨by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))],
            by linarith [min_le_left (δ / 2) ((b - a) / 2)]⟩
        have ht2 : t ∈ Ioo a b := by
          dsimp [t]
          exact ⟨by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))],
            by linarith [min_le_right (δ / 2) ((b - a) / 2)]⟩
        have h1 : 0 < u' t := hr t ht1
        have h2 : u' t < 0 := hneg t ht2
        linarith
    have hFb_pos : 0 < F (u b) := by
      rcases lt_or_gt_of_ne hFb with hlt | hgt
      · exfalso
        obtain ⟨δ, hδ, _, hl⟩ := exists_sign_nhds_of_deriv_eq_zero_of_pos
          (hu' b).neg (by simp [hb]) (neg_pos.mpr hlt)
        let t : ℝ := b - min (δ / 2) ((b - a) / 2)
        have ht1 : t ∈ Ioo (b - δ) b := by
          dsimp [t]
          exact ⟨by linarith [min_le_left (δ / 2) ((b - a) / 2)],
            by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]⟩
        have ht2 : t ∈ Ioo a b := by
          dsimp [t]
          exact ⟨by linarith [min_le_right (δ / 2) ((b - a) / 2)],
            by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]⟩
        have h1 : -u' t < 0 := hl t ht1
        have h2 : u' t < 0 := hneg t ht2
        linarith
      · exact hgt
    refine ⟨b, a, hab.ne',
      (isLocalMin_and_isolated_of_deriv_eq_zero_of_pos hu hu' hb hFb_pos).1,
      (isLocalMax_and_isolated_of_deriv_eq_zero_of_neg hu hu' ha hFa_neg).1,
      ?_, ?_, heven_all, ?_⟩
    · simpa [min_eq_right hab.le, max_eq_left hab.le] using hno
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
      exact hperiod_ab
    · rw [min_eq_right hab.le, max_eq_left hab.le, abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
      intro x hx
      rw [hzeros_period x hx, or_comm]

/-- Exhaustive three-case classification for autonomous second-order ODEs `u''(x) = F(u(x))` with
`LocallyLipschitz F`: every global solution satisfies Case 1 (monotonic), Case 2 (single spatially
even extremum), or Case 3 (periodic with alternating extrema separated by a half-period). -/
theorem blankGordon_three_case_classification (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x) :
    IsCase1Monotonic u ∨ IsCase2SingleExtremum u u' ∨ IsCase3Periodic u u' := by
  by_cases hnc : ∃ a b, u a ≠ u b
  · by_cases hz : ∃ x₀, u' x₀ = 0
    · obtain ⟨x₀, hx₀⟩ := hz
      by_cases hother : ∃ x₁, x₁ ≠ x₀ ∧ u' x₁ = 0
      · obtain ⟨x₁, hne, hx₁⟩ := hother
        right; right
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨b, hlt', hb, hno⟩ := exists_consecutive_zeros hF hu hu' hnc hlt hx₁ hx₀
          exact case3_of_consecutive_zeros hF hu hu' hnc hlt' hx₁ hb hno
        · obtain ⟨b, hlt', hb, hno⟩ := exists_consecutive_zeros hF hu hu' hnc hgt hx₀ hx₁
          exact case3_of_consecutive_zeros hF hu hu' hnc hlt' hx₀ hb hno
      · push Not at hother
        right; left
        have hF0 : F (u x₀) ≠ 0 := apply_ne_zero_of_deriv_eq_zero hF hu hu' hnc hx₀
        have hextr : IsLocalMin u x₀ ∨ IsLocalMax u x₀ := by
          rcases lt_or_gt_of_ne hF0 with hneg | hpos
          · exact Or.inr (isLocalMax_and_isolated_of_deriv_eq_zero_of_neg hu hu' hx₀ hneg).1
          · exact Or.inl (isLocalMin_and_isolated_of_deriv_eq_zero_of_pos hu hu' hx₀ hpos).1
        refine ⟨x₀, hextr, ?_, even_add_sub_of_deriv_eq_zero hF hu hu' hx₀⟩
        intro x
        constructor
        · intro hzx
          by_contra hne
          exact hother x hne hzx
        · rintro rfl
          exact hx₀
    · push Not at hz
      left
      have hu'_cont : Continuous u' := continuous_iff_continuousAt.mpr fun x ↦ (hu' x).continuousAt
      have hderiv : ∀ x, deriv u x = u' x := fun x ↦ (hu x).deriv
      rcases continuous_sign_const_on_preconnected isPreconnected_univ hu'_cont
          (fun x _ ↦ hz x) with hpos | hneg
      · exact Or.inl (strictMono_of_deriv_pos fun x ↦ by rw [hderiv]; exact hpos x trivial).monotone
      · exact Or.inr (strictAnti_of_deriv_neg fun x ↦ by rw [hderiv]; exact hneg x trivial).antitone
  · push Not at hnc
    left
    exact Or.inl fun a b _ ↦ le_of_eq (hnc a b)

/-- `C^1` and `deriv`-formulated three-case classification for `deriv (deriv u) x = F (u x)`. -/
theorem blankGordon_three_case_classification_contDiff (hF : ContDiff ℝ 1 F)
    {u : ℝ → ℝ}
    (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u))
    (hode : ∀ x, deriv (deriv u) x = F (u x)) :
    IsCase1Monotonic u ∨ IsCase2SingleExtremum u (deriv u) ∨ IsCase3Periodic u (deriv u) :=
  blankGordon_three_case_classification hF.locallyLipschitz
    (fun x ↦ (hu x).hasDerivAt)
    (fun x ↦ hode x ▸ (hu' x).hasDerivAt)

/-- Every non-constant Case 1 (monotonic) solution of `u'' = F(u)` with `LocallyLipschitz F` has
no critical points. -/
theorem deriv_ne_zero_of_isCase1Monotonic (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x)
    (hnc : ∃ a b, u a ≠ u b) (h1 : IsCase1Monotonic u) :
    ∀ x, u' x ≠ 0 := by
  intro x₀ h0
  have hF0 : F (u x₀) ≠ 0 := apply_ne_zero_of_deriv_eq_zero hF hu hu' hnc h0
  rcases lt_or_gt_of_ne hF0 with hneg | hpos
  · obtain ⟨_, δ, hδ, hstrict⟩ :=
      isLocalMax_and_isolated_of_deriv_eq_zero_of_neg hu hu' h0 hneg
    have hl : u (x₀ - δ / 2) < u x₀ :=
      (hstrict (x₀ - δ / 2) ⟨by linarith, by linarith⟩ (by linarith)).1
    have hr : u (x₀ + δ / 2) < u x₀ :=
      (hstrict (x₀ + δ / 2) ⟨by linarith, by linarith⟩ (by linarith)).1
    rcases h1 with hmono | hanti
    · exact not_le_of_gt hr (hmono (by linarith : x₀ ≤ x₀ + δ / 2))
    · exact not_le_of_gt hl (hanti (by linarith : x₀ - δ / 2 ≤ x₀))
  · obtain ⟨_, δ, hδ, hstrict⟩ :=
      isLocalMin_and_isolated_of_deriv_eq_zero_of_pos hu hu' h0 hpos
    have hl : u x₀ < u (x₀ - δ / 2) :=
      (hstrict (x₀ - δ / 2) ⟨by linarith, by linarith⟩ (by linarith)).1
    have hr : u x₀ < u (x₀ + δ / 2) :=
      (hstrict (x₀ + δ / 2) ⟨by linarith, by linarith⟩ (by linarith)).1
    rcases h1 with hmono | hanti
    · exact not_le_of_gt hl (hmono (by linarith : x₀ - δ / 2 ≤ x₀))
    · exact not_le_of_gt hr (hanti (by linarith : x₀ ≤ x₀ + δ / 2))

/-- Every Case 2 solution has a unique critical point. -/
theorem existsUnique_deriv_eq_zero_of_isCase2SingleExtremum {u u' : ℝ → ℝ}
    (h2 : IsCase2SingleExtremum u u') :
    ∃! x, u' x = 0 := by
  obtain ⟨x₀, _, huniq, _⟩ := h2
  exact ⟨x₀, (huniq x₀).mpr rfl, fun x hx ↦ (huniq x).mp hx⟩

/-- Every Case 3 solution (with `HasDerivAt u (u' x) x`) has infinitely many critical points. -/
theorem infinite_deriv_eq_zero_of_isCase3Periodic {u u' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (h3 : IsCase3Periodic u u') :
    {x : ℝ | u' x = 0}.Infinite := by
  obtain ⟨xMin, xMax, hne, hmin, _, _, hper, _, _⟩ := h3
  set T : ℝ := 2 * |xMax - xMin|
  have hT_pos : 0 < T := mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
  have hmin0 : u' xMin = 0 := hmin.hasDerivAt_eq_zero (hu xMin)
  have hper' : Function.Periodic u' T := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t + T) 1 x := (hasDerivAt_id x).add_const T
    have hshift : HasDerivAt (fun t ↦ u (t + T)) (u' (x + T)) x := by
      simpa [Function.comp_def, mul_one] using (hu (x + T)).comp x hlin
    have hfun : (fun t ↦ u (t + T)) = u := funext hper
    rw [hfun] at hshift
    exact hshift.unique (hu x)
  have hmem : ∀ n : ℕ, u' (xMin + n * T) = 0 := fun n ↦ by
    simpa [nsmul_eq_mul] using (hper'.nat_mul n xMin).trans hmin0
  have hinj : Function.Injective (fun n : ℕ ↦ xMin + (n : ℝ) * T) := by
    intro m n hmn
    have hmul : (m : ℝ) * T = (n : ℝ) * T := add_left_cancel hmn
    exact Nat.cast_injective (mul_right_cancel₀ hT_pos.ne' hmul)
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- Pairwise mutual exclusivity of Cases 1, 2, and 3 for every solution of `u'' = F(u)` with
`LocallyLipschitz F`. -/
theorem blankGordon_three_cases_mutually_exclusive (hF : LocallyLipschitz F)
    {u u' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' (F (u x)) x) :
    ¬(IsCase1Monotonic u ∧ IsCase2SingleExtremum u u') ∧
    ¬(IsCase1Monotonic u ∧ IsCase3Periodic u u') ∧
    ¬(IsCase2SingleExtremum u u' ∧ IsCase3Periodic u u') := by
  have h23 : ¬(IsCase2SingleExtremum u u' ∧ IsCase3Periodic u u') := by
    rintro ⟨h2, h3⟩
    obtain ⟨x₀, _, huniq, _⟩ := h2
    obtain ⟨xMin, xMax, hne, hmin, hmax, _, _, _, _⟩ := h3
    have h1 : xMin = x₀ := (huniq xMin).mp (hmin.hasDerivAt_eq_zero (hu xMin))
    have h2' : xMax = x₀ := (huniq xMax).mp (hmax.hasDerivAt_eq_zero (hu xMax))
    exact hne (h1.trans h2'.symm)
  by_cases hnc : ∃ a b, u a ≠ u b
  · refine ⟨?_, ?_, h23⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x₀, hx₀, _⟩ := existsUnique_deriv_eq_zero_of_isCase2SingleExtremum h2
      exact deriv_ne_zero_of_isCase1Monotonic hF hu hu' hnc h1 x₀ hx₀
    · rintro ⟨h1, h3⟩
      obtain ⟨xMin, _, _, hmin, _, _, _, _, _⟩ := h3
      exact deriv_ne_zero_of_isCase1Monotonic hF hu hu' hnc h1 xMin
        (hmin.hasDerivAt_eq_zero (hu xMin))
  · push Not at hnc
    have hu'_zero : ∀ x, u' x = 0 := fun x ↦ by
      have hconst : u = Function.const ℝ (u 0) := funext fun t ↦ hnc t 0
      have h0 : HasDerivAt u 0 x := by
        rw [hconst]
        exact hasDerivAt_const x (u 0)
      exact (hu x).unique h0
    refine ⟨?_, ?_, h23⟩
    · rintro ⟨_, ⟨x₀, _, huniq, _⟩⟩
      have h1 : x₀ + 1 = x₀ := (huniq (x₀ + 1)).mp (hu'_zero (x₀ + 1))
      linarith
    · rintro ⟨_, ⟨xMin, xMax, hne, _, _, hno, _, _, _⟩⟩
      have hlt : min xMin xMax < max xMin xMax := by
        rcases lt_or_gt_of_ne hne with h | h
        · simpa [min_eq_left h.le, max_eq_right h.le] using h
        · simpa [min_eq_right h.le, max_eq_left h.le] using h
      let m : ℝ := (min xMin xMax + max xMin xMax) / 2
      have hm_mem : m ∈ Ioo (min xMin xMax) (max xMin xMax) := by
        dsimp [m]
        exact ⟨by linarith, by linarith⟩
      exact hno m hm_mem (hu'_zero m)

/-- `C^1` and `deriv`-formulated mutual exclusivity of Cases 1, 2, and 3. -/
theorem blankGordon_three_cases_mutually_exclusive_contDiff (hF : ContDiff ℝ 1 F)
    {u : ℝ → ℝ}
    (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u))
    (hode : ∀ x, deriv (deriv u) x = F (u x)) :
    ¬(IsCase1Monotonic u ∧ IsCase2SingleExtremum u (deriv u)) ∧
    ¬(IsCase1Monotonic u ∧ IsCase3Periodic u (deriv u)) ∧
    ¬(IsCase2SingleExtremum u (deriv u) ∧ IsCase3Periodic u (deriv u)) :=
  blankGordon_three_cases_mutually_exclusive hF.locallyLipschitz
    (fun x ↦ (hu x).hasDerivAt)
    (fun x ↦ hode x ▸ (hu' x).hasDerivAt)

end Classification

/-! ### Section 4: Concrete witnesses for all three cases -/

/-- Case 1 witness kink `u(x) = \tanh(x)`. -/
noncomputable def tanhKink (x : ℝ) : ℝ := Real.tanh x

/-- Nonlinearity `F(u) = -2 u + 2 u^3` solved by `tanhKink`. -/
def tanhKinkF (u : ℝ) : ℝ := -2 * u + 2 * u ^ 3

@[simp]
theorem tanhKink_apply (x : ℝ) : tanhKink x = Real.tanh x := rfl

@[simp]
theorem tanhKinkF_apply (u : ℝ) : tanhKinkF u = -2 * u + 2 * u ^ 3 := rfl

/-- Concrete witness for Case 1: `u(x) = \tanh(x)` solves `u'' = -2 u + 2 u^3`, is strictly
increasing with no critical points, and satisfies `IsCase1Monotonic`. -/
theorem tanhKink_case1 :
    ContDiff ℝ 1 tanhKinkF ∧
    (∀ x, deriv (deriv tanhKink) x = tanhKinkF (tanhKink x)) ∧
    StrictMono tanhKink ∧
    IsCase1Monotonic tanhKink ∧
    (∀ x, deriv tanhKink x ≠ 0) := by
  have hF_smooth : ContDiff ℝ 1 tanhKinkF := by
    unfold tanhKinkF
    fun_prop
  have hdu : ∀ x, HasDerivAt tanhKink ((Real.cosh x)⁻¹ ^ 2) x := hasDerivAt_tanh
  have hderiv_eq : deriv tanhKink = fun x ↦ (Real.cosh x)⁻¹ ^ 2 :=
    funext fun x ↦ (hdu x).deriv
  have hode : ∀ x, deriv (deriv tanhKink) x = tanhKinkF (tanhKink x) := fun x ↦ by
    rw [hderiv_eq]
    have hpow : HasDerivAt (fun t ↦ (Real.cosh t)⁻¹ ^ 2)
        (2 * (Real.cosh x)⁻¹ ^ 1 * (-(Real.cosh x)⁻¹ * Real.tanh x)) x := by
      convert (hasDerivAt_inv_cosh x).fun_pow' 2 using 1
      simp [Finset.sum_range_succ]
      ring
    rw [hpow.deriv, tanhKinkF_apply, tanhKink_apply]
    have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hsq := Real.cosh_sq_sub_sinh_sq x
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh_ne]
    linear_combination -2 * Real.sinh x * hsq + Real.sinh x * 3 * hsq
  have hpos : ∀ x, 0 < deriv tanhKink x := fun x ↦ by
    rw [hderiv_eq]
    exact sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos x))
  have hstrict : StrictMono tanhKink := strictMono_of_deriv_pos hpos
  exact ⟨hF_smooth, hode, hstrict, Or.inl hstrict.monotone, fun x ↦ (hpos x).ne'⟩

/-- The `n = 2` Pöschl–Teller potential `V(x) = -6 \mathrm{sech}^2(x)`. -/
noncomputable def poschlTeller2Potential (x : ℝ) : ℝ := -6 * (Real.cosh x)⁻¹ ^ 2

/-- First excited state `\delta u_1(x) = -\mathrm{sech}(x)\tanh(x)` (energy `E_1 = -1`) of the
`n = 2` Pöschl–Teller Hamiltonian. -/
noncomputable def poschlTeller2ExcitedState (x : ℝ) : ℝ := -(Real.cosh x)⁻¹ * Real.tanh x

/-- Kink profile `\bar{u}(x) = \mathrm{sech}(x)` associated with the first excited state of the
`n = 2` Pöschl–Teller potential. -/
noncomputable def poschlTeller2ExcitedKink (x : ℝ) : ℝ := (Real.cosh x)⁻¹

/-- Nonlinearity `F(u) = u - 2 u^3` arising from the `n = 2` Pöschl–Teller first excited state. -/
def poschlTeller2ExcitedF (u : ℝ) : ℝ := u - 2 * u ^ 3

@[simp]
theorem poschlTeller2Potential_apply (x : ℝ) :
    poschlTeller2Potential x = -6 * (Real.cosh x)⁻¹ ^ 2 := rfl

@[simp]
theorem poschlTeller2ExcitedState_apply (x : ℝ) :
    poschlTeller2ExcitedState x = -(Real.cosh x)⁻¹ * Real.tanh x := rfl

@[simp]
theorem poschlTeller2ExcitedKink_apply (x : ℝ) :
    poschlTeller2ExcitedKink x = (Real.cosh x)⁻¹ := rfl

@[simp]
theorem poschlTeller2ExcitedF_apply (u : ℝ) :
    poschlTeller2ExcitedF u = u - 2 * u ^ 3 := rfl

/-- Concrete witness for Case 2 (the `n = 2` Pöschl–Teller first excited state example):
`\delta u_1(x) = -\mathrm{sech}(x)\tanh(x)` is an eigenstate of `-d^2/dx^2 + V(x)` with
`V(x) = -6 \mathrm{sech}^2(x)` and eigenvalue `E_1 = -1`; its antiderivative
`\bar{u}(x) = \mathrm{sech}(x)` solves `\bar{u}'' = F(\bar{u})` for `F(u) = u - 2 u^3` with
`F'(\bar{u}(x)) = V(x) - E_1`, is spatially even about `0`, has a unique critical point and
strict global maximum at `0`, and satisfies `IsCase2SingleExtremum`. -/
theorem poschlTeller2_excited_case2 :
    ContDiff ℝ 1 poschlTeller2ExcitedF ∧
    (∀ x, -deriv (deriv poschlTeller2ExcitedState) x +
      poschlTeller2Potential x * poschlTeller2ExcitedState x =
      (-1) * poschlTeller2ExcitedState x) ∧
    (∀ x, deriv poschlTeller2ExcitedKink x = poschlTeller2ExcitedState x) ∧
    (∀ x, deriv (deriv poschlTeller2ExcitedKink) x =
      poschlTeller2ExcitedF (poschlTeller2ExcitedKink x)) ∧
    (∀ x, deriv poschlTeller2ExcitedF (poschlTeller2ExcitedKink x) =
      poschlTeller2Potential x - (-1)) ∧
    (∀ h, poschlTeller2ExcitedKink (0 + h) = poschlTeller2ExcitedKink (0 - h)) ∧
    (∀ x, deriv poschlTeller2ExcitedKink x = 0 ↔ x = 0) ∧
    (∀ x ≠ 0, poschlTeller2ExcitedKink x < poschlTeller2ExcitedKink 0) ∧
    IsCase2SingleExtremum poschlTeller2ExcitedKink (deriv poschlTeller2ExcitedKink) := by
  have hF_smooth : ContDiff ℝ 1 poschlTeller2ExcitedF := by
    unfold poschlTeller2ExcitedF
    fun_prop
  have hdu : ∀ x, HasDerivAt poschlTeller2ExcitedKink (poschlTeller2ExcitedState x) x :=
    hasDerivAt_inv_cosh
  have hderiv_kink : ∀ x, deriv poschlTeller2ExcitedKink x = poschlTeller2ExcitedState x :=
    fun x ↦ (hdu x).deriv
  have hd_state : ∀ x, HasDerivAt poschlTeller2ExcitedState
      (poschlTeller2ExcitedF (poschlTeller2ExcitedKink x)) x := fun x ↦ by
    have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hneg : HasDerivAt (fun t ↦ -(Real.cosh t)⁻¹) (-(-(Real.cosh x)⁻¹ * Real.tanh x)) x :=
      (hasDerivAt_inv_cosh x).neg
    have hprod := hneg.mul (hasDerivAt_tanh x)
    convert hprod using 1
    · ext t; rfl
    · rw [poschlTeller2ExcitedF_apply, poschlTeller2ExcitedKink_apply]
      have hsq := Real.cosh_sq_sub_sinh_sq x
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hcosh_ne]
      linear_combination hsq
  have hode : ∀ x, deriv (deriv poschlTeller2ExcitedKink) x =
      poschlTeller2ExcitedF (poschlTeller2ExcitedKink x) := fun x ↦ by
    rw [show deriv poschlTeller2ExcitedKink = poschlTeller2ExcitedState from funext hderiv_kink]
    exact (hd_state x).deriv
  have hdF : ∀ u, HasDerivAt poschlTeller2ExcitedF (1 - 6 * u ^ 2) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 2 * t ^ 3) (1 - 2 * (3 * u ^ 2)) u :=
      (hasDerivAt_id u).sub (((hasDerivAt_pow 3 u).const_mul 2))
    convert h1 using 1
    · ext t; simp [poschlTeller2ExcitedF]
    · ring
  have hderivF : ∀ x, deriv poschlTeller2ExcitedF (poschlTeller2ExcitedKink x) =
      poschlTeller2Potential x - (-1) := fun x ↦ by
    rw [(hdF _).deriv, poschlTeller2ExcitedKink_apply, poschlTeller2Potential_apply]
    ring
  have hschrod : ∀ x, -deriv (deriv poschlTeller2ExcitedState) x +
      poschlTeller2Potential x * poschlTeller2ExcitedState x =
      (-1) * poschlTeller2ExcitedState x := fun x ↦ by
    have h1 : deriv poschlTeller2ExcitedState =
        fun t ↦ poschlTeller2ExcitedF (poschlTeller2ExcitedKink t) :=
      funext fun t ↦ (hd_state t).deriv
    have h2 : HasDerivAt (fun t ↦ poschlTeller2ExcitedF (poschlTeller2ExcitedKink t))
        ((1 - 6 * (poschlTeller2ExcitedKink x) ^ 2) * poschlTeller2ExcitedState x) x :=
      (hdF (poschlTeller2ExcitedKink x)).comp x (hdu x)
    rw [h1, h2.deriv, poschlTeller2ExcitedKink_apply, poschlTeller2Potential_apply]
    ring
  have heven : ∀ h, poschlTeller2ExcitedKink (0 + h) = poschlTeller2ExcitedKink (0 - h) :=
    fun h ↦ by simp [poschlTeller2ExcitedKink, Real.cosh_neg]
  have hcrit : ∀ x, deriv poschlTeller2ExcitedKink x = 0 ↔ x = 0 := fun x ↦ by
    rw [hderiv_kink, poschlTeller2ExcitedState_apply, Real.tanh_eq_sinh_div_cosh]
    have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    simp [inv_ne_zero hcosh_ne, div_eq_zero_iff, hcosh_ne]
  have hstrict_max : ∀ x ≠ 0, poschlTeller2ExcitedKink x < poschlTeller2ExcitedKink 0 :=
    fun x hne ↦ by
      simp only [poschlTeller2ExcitedKink_apply, Real.cosh_zero, inv_one]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr hne)
  have hloc_max : IsLocalMax poschlTeller2ExcitedKink 0 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hne : x = 0
    · simp [hne]
    · exact (hstrict_max x hne).le
  have hcase2 : IsCase2SingleExtremum poschlTeller2ExcitedKink (deriv poschlTeller2ExcitedKink) :=
    ⟨0, Or.inr hloc_max, hcrit, heven⟩
  exact ⟨hF_smooth, hschrod, hderiv_kink, hode, hderivF, heven, hcrit, hstrict_max, hcase2⟩

/-- Case 3 witness periodic solution `u(x) = \cos(x)`. -/
noncomputable def cosineWave (x : ℝ) : ℝ := Real.cos x

/-- Linear harmonic nonlinearity `F(u) = -u` solved by `cosineWave`. -/
def cosineWaveF (u : ℝ) : ℝ := -u

@[simp]
theorem cosineWave_apply (x : ℝ) : cosineWave x = Real.cos x := rfl

@[simp]
theorem cosineWaveF_apply (u : ℝ) : cosineWaveF u = -u := rfl

/-- Concrete witness for Case 3: `u(x) = \cos(x)` solves `u'' = -u`, is `2 \pi`-periodic with
local maximum at `0` and local minimum at `\pi`, and satisfies `IsCase3Periodic`. -/
theorem cosineWave_case3 :
    ContDiff ℝ 1 cosineWaveF ∧
    (∀ x, deriv (deriv cosineWave) x = cosineWaveF (cosineWave x)) ∧
    Function.Periodic cosineWave (2 * Real.pi) ∧
    IsLocalMax cosineWave 0 ∧
    IsLocalMin cosineWave Real.pi ∧
    IsCase3Periodic cosineWave (deriv cosineWave) := by
  have hF_smooth : ContDiff ℝ 1 cosineWaveF := by
    unfold cosineWaveF
    fun_prop
  have hdu : ∀ x, HasDerivAt cosineWave (-Real.sin x) x := Real.hasDerivAt_cos
  have hderiv_eq : deriv cosineWave = fun x ↦ -Real.sin x := funext fun x ↦ (hdu x).deriv
  have hode : ∀ x, deriv (deriv cosineWave) x = cosineWaveF (cosineWave x) := fun x ↦ by
    rw [hderiv_eq]
    exact (Real.hasDerivAt_sin x).neg.deriv
  have hper : Function.Periodic cosineWave (2 * Real.pi) := Real.cos_periodic
  have hmax : IsLocalMax cosineWave 0 :=
    Filter.Eventually.of_forall fun x ↦ by simpa [cosineWave] using Real.cos_le_one x
  have hmin : IsLocalMin cosineWave Real.pi :=
    Filter.Eventually.of_forall fun x ↦ by simpa [cosineWave] using Real.neg_one_le_cos x
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcase3 : IsCase3Periodic cosineWave (deriv cosineWave) := by
    refine ⟨Real.pi, 0, hpi_pos.ne', hmin, hmax, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [min_eq_right hpi_pos.le, max_eq_left hpi_pos.le] at hx
      rw [hderiv_eq]
      exact (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)).ne
    · rw [zero_sub, abs_neg, abs_of_pos hpi_pos]
      exact hper
    · intro x₀ hx₀ h
      rw [hderiv_eq] at hx₀
      have hsin0 : Real.sin x₀ = 0 := neg_eq_zero.mp hx₀
      simp [cosineWave, Real.cos_add, Real.cos_sub, hsin0]
    · intro x hx
      rw [min_eq_right hpi_pos.le, zero_sub, abs_neg, abs_of_pos hpi_pos, zero_add] at hx
      rw [min_eq_right hpi_pos.le, max_eq_left hpi_pos.le, hderiv_eq, neg_eq_zero]
      change Real.sin x = 0 ↔ x = 0 ∨ x = Real.pi
      constructor
      · intro hsin
        rcases lt_trichotomy x Real.pi with hlt | rfl | hgt
        · rcases eq_or_lt_of_le hx.1 with rfl | hpos
          · exact Or.inl rfl
          · exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
        · exact Or.inr rfl
        · have hsub_mem : x - Real.pi ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith [hx.2]⟩
          have hpos := Real.sin_pos_of_pos_of_lt_pi hsub_mem.1 hsub_mem.2
          rw [Real.sin_sub_pi] at hpos
          linarith
      · rintro (rfl | rfl)
        · exact Real.sin_zero
        · exact Real.sin_pi
  exact ⟨hF_smooth, hode, hper, hmax, hmin, hcase3⟩

end Papers.arxiv_2407_05215.InverseLinearization
