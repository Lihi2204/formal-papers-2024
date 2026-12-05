module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur, Bassam Bamieh, "An
   Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
   arXiv:2408.08390, https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur and Bassam Bamieh,
"An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
arXiv:2408.08390 (v1), https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024
Karthik Chikmagalur and Bassam Bamieh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2408_08390/README.md.
-/

public import Papers.arxiv_2408_08390.ImplicitContour
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Local `C^n` Implicit Contour Existence, Switching, and Extremal Tangents

By the `C^n` implicit function theorem on open subsets of `ℝ × ℝ`, whenever `(∂f/∂a)(a₀, ε₀) ≠ 0`
(respectively `(∂f/∂ε)(a₀, ε₀) ≠ 0`), a local `C^n` contour curve `a(ε)` (respectively `ε(a)`)
exists on an open neighborhood of `ε₀` (respectively `a₀`), passes through `(a₀, ε₀)`, remains on
the level set `f = f(a₀, ε₀)`, and satisfies the primary (respectively reciprocal) contour ODE
everywhere on that neighborhood. At any regular point `fderiv ℝ f (a₀, ε₀) ≠ 0`, at least one of the
two coordinate ODEs applies locally, and at any local extremum of a branch `a ↦ ε(a)` along a
level contour, `(∂f/∂a)(a₀, ε(a₀)) = 0`.

## Main declarations

* `exists_isOpen_contDiffOn_contourA`, `exists_isOpen_contDiffOn_contourEps`,
  `exists_contourA_or_contourEps_of_fderiv_ne_zero`: local `C^n` existence and ODE satisfaction for
  primary and reciprocal implicit contours on open neighborhoods.
* `partialA_eq_zero_of_isLocalExtr_level_curveEps`: vanishing of `∂f/∂a` at local extrema of `ε(a)`
  along a level contour (left-most Arnold tongue boundary point criterion).
* `circle_contour_primary_and_reciprocal_witness`: non-degenerate `C^∞` witness on
  `f(a, ε) = a^2 + ε^2` verifying primary parametrization at `(1, 0)`, reciprocal switching where
  `∂f/∂a = 0` at `(0, 1)`, and reciprocal slope multiplication at `(3 / 5, 4 / 5)`.

## Source correspondence

* `stability_plot_method.tex`, `\label{sec:general-method}`
  (Section 2, lines 93–113) and `\label{eq:ode-for-general-method}`:
  `exists_isOpen_contDiffOn_contourA`, `exists_isOpen_contDiffOn_contourEps`,
  `exists_contourA_or_contourEps_of_fderiv_ne_zero`.
* `stability_plot_method.tex`,
  `\label{sec:hill-equation-damped-stability-details}` and `\label{sec:numerical-considerations}`
  (Section 3.3, lines 283, 288, and Section 4, line 306, extremal contour point condition
  `∂f/∂a = 0`): `partialA_eq_zero_of_isLocalExtr_level_curveEps`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08390

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Local `C^n` implicit contour existence, switching, and extremal tangents -/

private lemma isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    ?_ ?_
  · ext
    have h1 : L ((L 1)⁻¹) = (L 1)⁻¹ * L 1 := by
      simpa only [smul_eq_mul, mul_one] using L.map_smul (L 1)⁻¹ (1 : ℝ)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, h1]
    exact inv_mul_cancel₀ hL
  · ext
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    exact inv_mul_cancel₀ hL

/-- Local `C^n` existence and ODE characterization for the reciprocal contour `ε(a)`: if `f` is
`C^n` (`n ≠ 0`) on an open set `S ⊆ ℝ × ℝ` containing `(a₀, ε₀)` and `partialEps f (a₀, ε₀) ≠ 0`,
then there exist an open neighborhood `V` of `a₀` and a `C^n` curve `ε : ℝ → ℝ` on `V` with
`ε a₀ = ε₀` that remains in `S`, maintains `partialEps f (a, ε a) ≠ 0`, satisfies the level
equation `f (a, ε a) = f (a₀, ε₀)`, and solves `dε/da = contourSlopeEps f a (ε a)` on `V`. -/
theorem exists_isOpen_contDiffOn_contourEps {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {a₀ ε₀ : ℝ}
    {n : ℕ∞ω} (hS : IsOpen S) (hp₀ : (a₀, ε₀) ∈ S) (hn : n ≠ 0) (hf : ContDiffOn ℝ n f S)
    (hpe : partialEps f (a₀, ε₀) ≠ 0) :
    ∃ (V : Set ℝ) (ε : ℝ → ℝ),
      IsOpen V ∧ a₀ ∈ V ∧ ContDiffOn ℝ n ε V ∧ ε a₀ = ε₀ ∧
        ∀ a ∈ V, (a, ε a) ∈ S ∧ partialEps f (a, ε a) ≠ 0 ∧
          f (a, ε a) = f (a₀, ε₀) ∧ HasDerivAt ε (contourSlopeEps f a (ε a)) a := by
  have hdf₀ : DifferentiableAt ℝ f (a₀, ε₀) :=
    (hf.differentiableOn hn).differentiableAt (hS.mem_nhds hp₀)
  have hi : (fderiv ℝ f (a₀, ε₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ← DifferentiableAt.partialEps_eq_fderiv hdf₀] using hpe
  let hfu : ContDiffAt ℝ n f (a₀, ε₀) := hf.contDiffAt (hS.mem_nhds hp₀)
  let ψ : ℝ → ℝ := hfu.implicitFunction hn hi
  obtain ⟨V₀, hV₀, ha₀V₀, hψV₀⟩ := hf.exists_isOpen_contDiffOn_implicitFunction hS hp₀ hn hi
  have hψ₀ : ψ a₀ = ε₀ := hfu.implicitFunction_apply_self hn hi
  obtain ⟨W, hW_sub, hW_open, ha₀W⟩ := mem_nhds_iff.mp (hfu.eventually_apply_implicitFunction hn hi)
  let S' : Set (ℝ × ℝ) := S ∩ partialEps f ⁻¹' ({0} : Set ℝ)ᶜ
  have hS'_open : IsOpen S' :=
    (continuousOn_partialEps hS hf hn).isOpen_inter_preimage hS isOpen_compl_singleton
  have hg_cont : ContinuousOn (fun a ↦ (a, ψ a)) V₀ :=
    continuousOn_id.prodMk hψV₀.continuousOn
  let V₁ : Set ℝ := V₀ ∩ (fun a ↦ (a, ψ a)) ⁻¹' S'
  have hV₁_open : IsOpen V₁ := hg_cont.isOpen_inter_preimage hV₀ hS'_open
  have ha₀V₁ : a₀ ∈ V₁ := ⟨ha₀V₀, by rw [mem_preimage, hψ₀]; exact ⟨hp₀, hpe⟩⟩
  let V : Set ℝ := V₁ ∩ W
  have hV_open : IsOpen V := hV₁_open.inter hW_open
  have ha₀V : a₀ ∈ V := ⟨ha₀V₁, ha₀W⟩
  have hψV : ContDiffOn ℝ n ψ V :=
    hψV₀.mono (inter_subset_left.trans inter_subset_left)
  refine ⟨V, ψ, hV_open, ha₀V, hψV, hψ₀, fun a ha ↦ ?_⟩
  have haS : (a, ψ a) ∈ S := ha.1.2.1
  have ha_pe : partialEps f (a, ψ a) ≠ 0 := ha.1.2.2
  have ha_eq : f (a, ψ a) = f (a₀, ε₀) := hW_sub ha.2
  have hlevel : ∀ᶠ s in 𝓝 a, f (s, ψ s) = f (a₀, ε₀) :=
    Filter.eventually_of_mem (hV_open.mem_nhds ha) fun s hs ↦ hW_sub hs.2
  have hdf_a : DifferentiableAt ℝ f (a, ψ a) :=
    (hf.differentiableOn hn).differentiableAt (hS.mem_nhds haS)
  have hψ_diff : DifferentiableAt ℝ ψ a :=
    (hψV.differentiableOn hn).differentiableAt (hV_open.mem_nhds ha)
  have hode := (contour_ode_of_level_curveEps hlevel hdf_a hψ_diff.hasDerivAt ha_pe).2
  exact ⟨haS, ha_pe, ha_eq, hode⟩

/-- Local `C^n` existence and ODE characterization for the primary contour `a(ε)`: if `f` is `C^n`
(`n ≠ 0`) on an open set `S ⊆ ℝ × ℝ` containing `(a₀, ε₀)` and `partialA f (a₀, ε₀) ≠ 0`, then
there exist an open neighborhood `U` of `ε₀` and a `C^n` curve `a : ℝ → ℝ` on `U` with `a ε₀ = a₀`
that remains in `S`, maintains `partialA f (a ε, ε) ≠ 0`, satisfies the level equation
`f (a ε, ε) = f (a₀, ε₀)`, and solves `da/dε = contourSlopeA f (a ε) ε` on `U`. -/
theorem exists_isOpen_contDiffOn_contourA {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {a₀ ε₀ : ℝ}
    {n : ℕ∞ω} (hS : IsOpen S) (hp₀ : (a₀, ε₀) ∈ S) (hn : n ≠ 0) (hf : ContDiffOn ℝ n f S)
    (hpa : partialA f (a₀, ε₀) ≠ 0) :
    ∃ (U : Set ℝ) (a : ℝ → ℝ),
      IsOpen U ∧ ε₀ ∈ U ∧ ContDiffOn ℝ n a U ∧ a ε₀ = a₀ ∧
        ∀ ε ∈ U, (a ε, ε) ∈ S ∧ partialA f (a ε, ε) ≠ 0 ∧
          f (a ε, ε) = f (a₀, ε₀) ∧ HasDerivAt a (contourSlopeA f (a ε) ε) ε := by
  have hS_swap : IsOpen (Prod.swap ⁻¹' S) := hS.preimage continuous_swap
  have hswap_smooth : ContDiffOn ℝ n (Prod.swap : ℝ × ℝ → ℝ × ℝ) (Prod.swap ⁻¹' S) :=
    contDiffOn_snd.prodMk contDiffOn_fst
  have hf_swap : ContDiffOn ℝ n (f ∘ Prod.swap) (Prod.swap ⁻¹' S) :=
    hf.comp hswap_smooth fun _ hp ↦ hp
  have hpe_swap : partialEps (f ∘ Prod.swap) (ε₀, a₀) ≠ 0 := by
    simpa only [partialEps_comp_swap, Prod.swap_prod_mk] using hpa
  obtain ⟨U, a, hU, hε₀U, haU, ha₀, hprops⟩ :=
    exists_isOpen_contDiffOn_contourEps hS_swap hp₀ hn hf_swap hpe_swap
  refine ⟨U, a, hU, hε₀U, haU, ha₀, fun ε hε ↦ ?_⟩
  simpa only [mem_preimage, Prod.swap_prod_mk, partialEps_comp_swap, Function.comp_apply,
    contourSlopeEps_comp_swap] using hprops ε hε

/-- At any regular point `(a₀, ε₀) ∈ S` of a `C^n` (`n ≠ 0`) function `f` on an open set `S` where
`fderiv ℝ f (a₀, ε₀) ≠ 0`, at least one of the two `C^n` local contour ODE descriptions `a(ε)` or
`ε(a)` holds on an open neighborhood of the base coordinate. -/
theorem exists_contourA_or_contourEps_of_fderiv_ne_zero {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {a₀ ε₀ : ℝ} {n : ℕ∞ω} (hS : IsOpen S) (hp₀ : (a₀, ε₀) ∈ S) (hn : n ≠ 0)
    (hf : ContDiffOn ℝ n f S) (hf' : fderiv ℝ f (a₀, ε₀) ≠ 0) :
    (∃ (U : Set ℝ) (a : ℝ → ℝ),
      IsOpen U ∧ ε₀ ∈ U ∧ ContDiffOn ℝ n a U ∧ a ε₀ = a₀ ∧
        ∀ ε ∈ U, (a ε, ε) ∈ S ∧ partialA f (a ε, ε) ≠ 0 ∧
          f (a ε, ε) = f (a₀, ε₀) ∧ HasDerivAt a (contourSlopeA f (a ε) ε) ε) ∨
    (∃ (V : Set ℝ) (ε : ℝ → ℝ),
      IsOpen V ∧ a₀ ∈ V ∧ ContDiffOn ℝ n ε V ∧ ε a₀ = ε₀ ∧
        ∀ a ∈ V, (a, ε a) ∈ S ∧ partialEps f (a, ε a) ≠ 0 ∧
          f (a, ε a) = f (a₀, ε₀) ∧ HasDerivAt ε (contourSlopeEps f a (ε a)) a) := by
  rcases partialA_ne_zero_or_partialEps_ne_zero_of_fderiv_ne_zero hf' with hpa | hpe
  · exact Or.inl (exists_isOpen_contDiffOn_contourA hS hp₀ hn hf hpa)
  · exact Or.inr (exists_isOpen_contDiffOn_contourEps hS hp₀ hn hf hpe)

/-- At a local extremum `a₀` of a differentiable contour branch `a ↦ ε a` satisfying
`f (a, ε a) = c` near `a₀` (such as the left-most point of a damped Arnold tongue minimizing `ε`),
the first-coordinate partial derivative `partialA f (a₀, ε a₀)` vanishes. -/
theorem partialA_eq_zero_of_isLocalExtr_level_curveEps {f : ℝ × ℝ → ℝ} {ε : ℝ → ℝ}
    {a₀ ε' c : ℝ} (hlevel : ∀ᶠ a in 𝓝 a₀, f (a, ε a) = c)
    (hf : DifferentiableAt ℝ f (a₀, ε a₀)) (hε : HasDerivAt ε ε' a₀)
    (hextr : IsLocalExtr ε a₀) :
    partialA f (a₀, ε a₀) = 0 := by
  have hlin := linear_ode_of_level_curveEps hlevel hf hε
  rw [hextr.hasDerivAt_eq_zero hε, mul_zero, add_zero] at hlin
  exact hlin

/-! ### 2. Concrete non-degenerate contour witness -/

/-- Non-degenerate `C^∞` benchmark on the nonlinear unit-circle contour `f(a, ε) = a^2 + ε^2`:
at `(1, 0)` the primary `a(ε)` contour ODE applies (`partialA = 2 ≠ 0`), at `(0, 1)` the primary
denominator vanishes (`partialA = 0`) while the reciprocal `ε(a)` contour ODE applies cleanly
(`partialEps = 2 ≠ 0`), and at `(3 / 5, 4 / 5)` both contour slopes are nonzero (`-4 / 3` and
`-3 / 4`) and multiply to `1`. -/
theorem circle_contour_primary_and_reciprocal_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
    partialA f (1, 0) = 2 ∧
      (∃ (U : Set ℝ) (a : ℝ → ℝ),
        IsOpen U ∧ (0 : ℝ) ∈ U ∧ ContDiffOn ℝ ∞ a U ∧ a 0 = 1 ∧
          ∀ ε ∈ U, partialA f (a ε, ε) ≠ 0 ∧ f (a ε, ε) = 1 ∧
            HasDerivAt a (contourSlopeA f (a ε) ε) ε) ∧
      partialA f (0, 1) = 0 ∧
      partialEps f (0, 1) = 2 ∧
      (∃ (V : Set ℝ) (ε : ℝ → ℝ),
        IsOpen V ∧ (0 : ℝ) ∈ V ∧ ContDiffOn ℝ ∞ ε V ∧ ε 0 = 1 ∧
          ∀ a ∈ V, partialEps f (a, ε a) ≠ 0 ∧ f (a, ε a) = 1 ∧
            HasDerivAt ε (contourSlopeEps f a (ε a)) a) ∧
      contourSlopeA f (3 / 5) (4 / 5) = -4 / 3 ∧
      contourSlopeEps f (3 / 5) (4 / 5) = -3 / 4 ∧
      contourSlopeA f (3 / 5) (4 / 5) * contourSlopeEps f (3 / 5) (4 / 5) = 1 := by
  intro f
  have hf_smooth : ContDiffOn ℝ ∞ f univ :=
    (contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)
  have hpa : ∀ a ε : ℝ, partialA f (a, ε) = 2 * a := fun a ε ↦ by
    rw [partialA_apply]
    have hd : HasDerivAt (fun a' : ℝ ↦ a' ^ 2 + ε ^ 2) (2 * a ^ (2 - 1) + 0) a :=
      (hasDerivAt_pow 2 a).add (hasDerivAt_const a (ε ^ 2))
    rw [hd.deriv]
    ring
  have hpe : ∀ a ε : ℝ, partialEps f (a, ε) = 2 * ε := fun a ε ↦ by
    rw [partialEps_apply]
    have hd : HasDerivAt (fun ε' : ℝ ↦ a ^ 2 + ε' ^ 2) (0 + 2 * ε ^ (2 - 1)) ε :=
      (hasDerivAt_const ε (a ^ 2)).add (hasDerivAt_pow 2 ε)
    rw [hd.deriv]
    ring
  have hpa10 : partialA f (1, 0) = 2 := by rw [hpa]; norm_num
  have hpa01 : partialA f (0, 1) = 0 := by rw [hpa]; norm_num
  have hpe01 : partialEps f (0, 1) = 2 := by rw [hpe]; norm_num
  obtain ⟨U, a, hU, h0U, haU, ha0, hUprop⟩ :=
    exists_isOpen_contDiffOn_contourA isOpen_univ (mem_univ (1, 0)) (by simp) hf_smooth
      (by rw [hpa10]; norm_num)
  obtain ⟨V, ε, hV, h0V, hεV, hε0, hVprop⟩ :=
    exists_isOpen_contDiffOn_contourEps isOpen_univ (mem_univ (0, 1)) (by simp) hf_smooth
      (by rw [hpe01]; norm_num)
  have hslA : contourSlopeA f (3 / 5) (4 / 5) = -4 / 3 := by
    rw [contourSlopeA_def, hpa, hpe]
    norm_num
  have hslE : contourSlopeEps f (3 / 5) (4 / 5) = -3 / 4 := by
    rw [contourSlopeEps_def, hpa, hpe]
    norm_num
  have hmul : contourSlopeA f (3 / 5) (4 / 5) * contourSlopeEps f (3 / 5) (4 / 5) = 1 :=
    contourSlopeA_mul_contourSlopeEps (by rw [hpa]; norm_num) (by rw [hpe]; norm_num)
  refine ⟨hpa10, ⟨U, a, hU, h0U, haU, ha0, fun s hs ↦ ?_⟩, hpa01, hpe01,
    ⟨V, ε, hV, h0V, hεV, hε0, fun s hs ↦ ?_⟩, hslA, hslE, hmul⟩
  · obtain ⟨h1, h2, h3⟩ := (hUprop s hs).2
    exact ⟨h1, by simpa [f] using h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := (hVprop s hs).2
    exact ⟨h1, by simpa [f] using h2, h3⟩

end Papers.arxiv_2408_08390

end
