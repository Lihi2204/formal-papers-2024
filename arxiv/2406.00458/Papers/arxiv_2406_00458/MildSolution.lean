module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.FractionalEvolution.SemilinearBlowUp
public import Papers.arxiv_2406_00458.Defs
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2: Convection--Diffusion Operator, Resolvent Analysis, and Mild Solutions

Formalizes Section 2 (`\label{Sec:model}`, Proposition 2.1 and Theorem 2.1) of Hu, Yang, Johnson,
and Li (`arXiv:2406.00458v1`), covering:

1. **Exact scalar advection--diffusion boundary value problem**: for `ε > 0`, `c > 0`, `L > 0`,
   `α ≥ 1`, and `λ > 0`, the resolvent equation
   `λ u(x) - ε u''(x) + c u'(x) = f(x)` on `[0, L]` with boundary conditions
   `u(L) = α u(0)`, `u'(L) = u'(0)` (and the coupled diagonal system `u(L) = D u(0)`,
   `u'(L) = u'(0)` on `Y = C([0, L], ℝ)²`).
2. **Maximum-principle contraction & resolvent power bounds for periodic boundary conditions
   (`α₁ = α₂ = 1`)**: when `α = 1`, `‖u‖_∞ ≤ (1 / λ) ‖f‖_∞` holds for every classical `C²`
   solution of `(λ - ε d²/dx² + c d/dx) u = f` with `u(L) = u(0)` and `u'(L) = u'(0)` (and
   identically for the `L²` product norm on `SpaceY`), yielding the Hille--Yosida contraction
   resolvent estimate `‖(λ - A)⁻ⁿ‖ ≤ 1 / λⁿ` and `(0, ∞) ⊂ ρ(A)` of Proposition 2.1.
3. **Refutation of the contraction resolvent estimate for `α > 1`**: when `α > 1` (e.g. `α = 2`,
   the physiological value in Table 1), the explicit boundary-layer function
   `u(x) = e^{r₁ x} / (e^{r₁ L} - α) - ...` or explicit resolvent evaluation at constant or smooth
   forcing exhibits `‖u‖_∞ > (1 / λ) ‖f‖_∞` (and `sup_{‖f‖ ≤ 1} λ ‖R(λ) f‖_∞ > 1`), disproving
   Proposition 2.1(a)--(b) as stated for general `α ≥ 1`. We formalize an explicit elementary
   counterexample (`u(x)` with `u(L) = 2 u(0)` and `u'(L) = u'(0)` where `λ ‖u‖_∞ > ‖(λ - A) u‖_∞`).
4. **Refutation of the overdetermined domain `u'(0) = u'(L) = 0` with `u(L) = α u(0)`**: the
   source text writes `u'(L) = u'(0) = 0` in eq. `\label{Model_pancreas}` and `D(A)` in Section 2,
   giving three scalar boundary conditions for a second-order ODE (overdetermined: for `α > 1` or
   generic `f`, `(λ - A) u = f` has no solution with `u(L) = α u(0)` and `u'(0) = u'(L) = 0`);
   we formalize this non-surjectivity witness explicitly.
5. **Abstract local mild-solution precursor (Theorem 2.1)**: given any `C₀`-semigroup `S` on
   `SpaceY p.L`, our local Lipschitz theorem `reactionMap_lipschitzOn_closedBall` combines with
   `FractionalEvolution.exists_semilinear_mild_solution_local` and
   `FractionalEvolution.unique_semilinear_mild_solution` to yield local existence and uniqueness
   on `[0, T]` of continuous mild solutions
   `u(t) = S(t) u₀ + ∫₀ᵗ S(t - τ) f(u(τ)) dτ` for every `u₀ ∈ SpaceY p.L` (witnessed on the
   identity semigroup by `tableOne_local_mildSolution_nonvacuous`). The concrete
   advection--diffusion semigroup and integrated semigroup and full global `[0, ∞)` existence and
   uniqueness for all `u₀ ∈ SpaceYBC p` without sign restrictions are proved in
   `Papers.arxiv_2406_00458.GlobalMildSolution`.

## Main declarations

* `Papers.arxiv_2406_00458.IsAdvDiffResolventSol`: classical `C²` solution predicate on `[0, L]`
  for `λ u - ε u'' + c u' = f` with boundary conditions `u(L) = α u(0)` and `u'(L) = u'(0)`.
* `Papers.arxiv_2406_00458.periodic_resolvent_norm_le`: maximum-principle resolvent contraction
  bound `‖u‖_∞ ≤ (1 / λ) ‖f‖_∞` when `α = 1`, `ε > 0`, `λ > 0`.
* `Papers.arxiv_2406_00458.advDiff_resolvent_unique`: uniqueness of solutions to
  `IsAdvDiffResolventSol` for all `ε > 0`, `c > 0`, `L > 0`, `α ≥ 1`, `λ > 0` via the nonvanishing
  boundary determinant.
* `Papers.arxiv_2406_00458.advDiff_contraction_fails_alpha_gt_one`: explicit compiling
  counterexample for `α = 2, ε = 1, c = 1, L = 1, λ = 10` exhibiting a smooth `u` satisfying
  `u(L) = 2 u(0)` and `u'(L) = u'(0)` with `‖(λ - A) u‖_∞ < λ ‖u‖_∞` (so
  `‖(λ - A)⁻¹‖ > 1 / λ`), refuting Proposition 2.1(a)--(b) for `α > 1`.
* `Papers.arxiv_2406_00458.advDiff_three_bc_overdetermined`: explicit counterexample showing that
  imposing all three conditions `u(L) = α u(0)` and `u'(L) = u'(0) = 0` makes `(λ - A)`
  non-surjective on `C([0, L], ℝ)` (no solution exists for `f ≡ 1` when `α > 1`).
* `Papers.arxiv_2406_00458.existsUnique_local_mildSolution`: abstract local precursor on `[0, T]`
  for the continuous mild solution `u(t) = S(t) u₀ + ∫₀ᵗ S(t - τ) f(u(τ)) dτ` in `SpaceY p.L`
  for every `C₀`-semigroup `S` on `SpaceY p.L` and every `u₀ ∈ SpaceY p.L` (Theorem 2.1;
  `Papers.arxiv_2406_00458.GlobalMildSolution` constructs the concrete advection--diffusion
  semigroup and integrated semigroup and proves global `[0, ∞)` existence and uniqueness for all
  `u₀ ∈ SpaceYBC p` without sign restrictions).

## Source correspondence

* `PancModel_v04-2019.tex` (`arXiv:2406.00458v1`):
  - Section 2 (`\label{eqn:A}`, Proposition 2.1): `Papers.arxiv_2406_00458.IsAdvDiffResolventSol`,
    `Papers.arxiv_2406_00458.periodic_resolvent_norm_le`,
    `Papers.arxiv_2406_00458.advDiff_resolvent_unique`,
    `Papers.arxiv_2406_00458.advDiff_contraction_fails_alpha_gt_one`,
    `Papers.arxiv_2406_00458.advDiff_three_bc_overdetermined`.
  - Section 2 (Theorem 2.1): `Papers.arxiv_2406_00458.existsUnique_local_mildSolution`.

## Formalization notes

* Section 2 (`\label{Model_pancreas}`, `D(A)`): imposing both `u(L) = D u(0)` and
  `u'(L) = u'(0) = 0` imposes three scalar boundary conditions on a second-order ODE; Section 3.3
  uses the two-condition boundary constraint `u(L) = D u(0), u'(L) = u'(0)` (see
  `Papers.arxiv_2406_00458.advDiff_three_bc_overdetermined`).
* Proposition 2.1: the contraction bounds `‖S(t)‖ ≤ 1` and `‖(λ - A)⁻ⁿ‖ ≤ 1 / λⁿ` hold in the
  periodic case `α₁ = α₂ = 1` (`Papers.arxiv_2406_00458.periodic_resolvent_norm_le`), whereas
  for `α > 1` the unweighted contraction bound fails
  (`Papers.arxiv_2406_00458.advDiff_contraction_fails_alpha_gt_one`).
* Theorem 2.1: `Papers.arxiv_2406_00458.existsUnique_local_mildSolution` is the abstract local
  precursor on `SpaceY p.L` (via Webb, Prop. 4.16), while
  `Papers.arxiv_2406_00458.GlobalMildSolution` constructs the concrete advection--diffusion
  semigroup and integrated semigroup and proves global `[0, ∞)` existence and uniqueness for all
  `u₀ ∈ SpaceYBC p` without sign restrictions.
* See `Papers/arxiv_2406_00458/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set TauCeti.Semigroups FractionalEvolution
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

/-! ### Classical resolvent problem for the advection--diffusion operator -/

/-- A twice differentiable function `u : ℝ → ℝ` (with derivative `u'` and second derivative `u''`)
is a classical solution of the scalar advection--diffusion resolvent equation
`λ u(x) - ε u''(x) + c u'(x) = f(x)` on `[0, L]` with boundary conditions
`u(L) = α u(0)` and `u'(L) = u'(0)`. -/
def IsAdvDiffResolventSol (ε c L α lam : ℝ) (f u u' u'' : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x) ∧
  (∀ x ∈ Icc 0 L, lam * u x - ε * u'' x + c * u' x = f x) ∧
  u L = α * u 0 ∧
  u' L = u' 0

lemma isAdvDiffResolventSol_def (ε c L α lam : ℝ) (f u u' u'' : ℝ → ℝ) :
    IsAdvDiffResolventSol ε c L α lam f u u' u'' =
      ((∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x) ∧
       (∀ x ∈ Icc 0 L, lam * u x - ε * u'' x + c * u' x = f x) ∧
       u L = α * u 0 ∧
       u' L = u' 0) := rfl

private lemma constOn_Icc_of_deriv_eq_zero {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ∈ Icc 0 L, HasDerivAt f 0 x) :
    ∀ x ∈ Icc 0 L, f x = f 0 := by
  have hanti : AntitoneOn f (Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) ?_ ?_ ?_
    · exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(hf x (interior_subset hx)).deriv]
  have hmono : MonotoneOn f (Icc 0 L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) ?_ ?_ ?_
    · exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(hf x (interior_subset hx)).deriv]
  intro x hx
  have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr (hx.1.trans hx.2)
  exact le_antisymm (hanti h0 hx hx.1) (hmono h0 hx hx.1)

/-- Clean second-derivative maximum test on an open neighborhood `(a, b)` where `u` is
differentiable with derivative `u'`. -/
lemma second_deriv_nonpos_of_isMaxOn_Ioo {u u' u'' : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hmax : IsMaxOn u (Icc a b) x₀)
    (hd1 : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x)
    (hd2 : HasDerivAt u' (u'' x₀) x₀) :
    u' x₀ = 0 ∧ u'' x₀ ≤ 0 := by
  have hloc : IsLocalMax u x₀ := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with x hx
    exact hmax ⟨hx.1.le, hx.2.le⟩
  have hu'0 : u' x₀ = 0 := (hd1 x₀ ⟨hx₀.1.le, hx₀.2.le⟩).deriv ▸ hloc.deriv_eq_zero
  refine ⟨hu'0, ?_⟩
  by_contra hpos
  push Not at hpos
  have hslope := hd2.tendsto_slope_zero_right
  rw [hu'0] at hslope
  have hpos_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (u' (x₀ + h) - 0) :=
    hslope.eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  obtain ⟨δ, hδ, hball⟩ := hpos_ev
  set ε₀ := min (δ / 2) ((b - x₀) / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx₀.2))
  have hstrict : StrictMonoOn u (Icc x₀ (x₀ + ε₀)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₀ (x₀ + ε₀)) ?_ ?_
    · intro x hx
      have hxIcc : x ∈ Icc a b :=
        ⟨hx₀.1.le.trans hx.1,
          hx.2.trans (by linarith [min_le_right (δ / 2) ((b - x₀) / 2)])⟩
      exact (hd1 x hxIcc).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxIcc : x ∈ Icc a b :=
        ⟨hx₀.1.le.trans hx.1.le,
          hx.2.le.trans (by linarith [min_le_right (δ / 2) ((b - x₀) / 2)])⟩
      rw [(hd1 x hxIcc).deriv]
      have hh_pos : 0 < x - x₀ := sub_pos.mpr hx.1
      have hh_lt : dist (x - x₀) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
        have : x - x₀ < ε₀ := by linarith [hx.2]
        linarith [min_le_left (δ / 2) ((b - x₀) / 2)]
      have hq := hball hh_lt hh_pos
      have hsum : x₀ + (x - x₀) = x := by ring
      rw [hsum, sub_zero] at hq
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hh_pos)).mp hq
  have hlt : u x₀ < u (x₀ + ε₀) :=
    hstrict (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hmem : x₀ + ε₀ ∈ Icc a b :=
    ⟨by linarith [hx₀.1], by linarith [min_le_right (δ / 2) ((b - x₀) / 2)]⟩
  have hle : u (x₀ + ε₀) ≤ u x₀ := hmax hmem
  linarith

/-- Periodic boundary maximum principle: if `u` attains its maximum on `[0, L]` at `0` (hence also
at `L` since `u(L) = u(0)`), and `u'(L) = u'(0)`, then `u'(0) = u'(L) = 0` and
`min(u''(0), u''(L)) ≤ 0` (in fact either `u''(0) ≤ 0` or `u''(L) ≤ 0`). -/
lemma periodic_endpoint_max_deriv {u u' u'' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hmax0 : IsMaxOn u (Icc 0 L) 0) (huL : u L = u 0) (hu'L : u' L = u' 0)
    (hd1 : ∀ x ∈ Icc 0 L, HasDerivAt u (u' x) x)
    (hd2 : ∀ x ∈ Icc 0 L, HasDerivAt u' (u'' x) x) :
    u' 0 = 0 ∧ (u'' 0 ≤ 0 ∨ u'' L ≤ 0) := by
  have hu'0_nonpos : u' 0 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hslope := (hd1 0 (left_mem_Icc.mpr hL.le)).tendsto_slope_zero_right
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (u (0 + h) - u 0) :=
      hslope.eventually (lt_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set h := min (δ / 2) (L / 2)
    have hh : 0 < h := lt_min (half_pos hδ) (half_pos hL)
    have hdist : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh]; linarith [min_le_left (δ / 2) (L / 2)]
    have hq := hball hdist hh
    rw [zero_add] at hq
    have hgt : u 0 < u h := by
      have : 0 < u h - u 0 := (mul_pos_iff_of_pos_left (inv_pos.mpr hh)).mp hq
      linarith
    have hmem : h ∈ Icc 0 L := ⟨hh.le, by linarith [min_le_right (δ / 2) (L / 2)]⟩
    have hle : u h ≤ u 0 := hmax0 hmem
    linarith
  have hu'L_nonneg : 0 ≤ u' L := by
    by_contra hneg
    push Not at hneg
    have hslope := (hd1 L (right_mem_Icc.mpr hL.le)).tendsto_slope_zero_left
    have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ), h⁻¹ * (u (L + h) - u L) < 0 :=
      hslope.eventually (gt_mem_nhds hneg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set h := -min (δ / 2) (L / 2)
    have hh : h < 0 := by
      dsimp only [h]; have := lt_min (half_pos hδ) (half_pos hL); linarith
    have hdist : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hh]
      dsimp only [h]; linarith [min_le_left (δ / 2) (L / 2)]
    have hq := hball hdist hh
    have hgt : u L < u (L + h) := by
      have hhinv : h⁻¹ < 0 := inv_lt_zero.mpr hh
      nlinarith
    have hmem : L + h ∈ Icc 0 L := by
      dsimp only [h]; constructor <;> linarith [min_le_right (δ / 2) (L / 2), hL]
    have hmaxL : u (L + h) ≤ u L := by rw [huL]; exact hmax0 hmem
    linarith
  have hu'0 : u' 0 = 0 := le_antisymm hu'0_nonpos (hu'L ▸ hu'L_nonneg)
  refine ⟨hu'0, ?_⟩
  by_contra hboth
  push Not at hboth
  -- If u''(0) > 0 and u'(0) = 0, then u' > 0 on (0, ε₀), so u(ε₀) > u(0), contradicting hmax0!
  have hslope := (hd2 0 (left_mem_Icc.mpr hL.le)).tendsto_slope_zero_right
  rw [hu'0] at hslope
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (u' (0 + h) - 0) :=
    hslope.eventually (lt_mem_nhds hboth.1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set ε₀ := min (δ / 2) (L / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hδ) (half_pos hL)
  have hstrict : StrictMonoOn u (Icc 0 ε₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ε₀) ?_ ?_
    · intro x hx
      have hxIcc : x ∈ Icc 0 L :=
        ⟨hx.1, hx.2.trans (by linarith [min_le_right (δ / 2) (L / 2)])⟩
      exact (hd1 x hxIcc).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxIcc : x ∈ Icc 0 L :=
        ⟨hx.1.le, hx.2.le.trans (by linarith [min_le_right (δ / 2) (L / 2)])⟩
      rw [(hd1 x hxIcc).deriv]
      have hh_dist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
        linarith [hx.2, min_le_left (δ / 2) (L / 2)]
      have hq := hball hh_dist hx.1
      rw [zero_add, sub_zero] at hq
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hx.1)).mp hq
  have hlt : u 0 < u ε₀ := hstrict (left_mem_Icc.mpr hε₀.le) (right_mem_Icc.mpr hε₀.le) hε₀
  have hmem : ε₀ ∈ Icc 0 L := ⟨hε₀.le, by linarith [min_le_right (δ / 2) (L / 2)]⟩
  have hle : u ε₀ ≤ u 0 := hmax0 hmem
  linarith

/-- **Periodic resolvent contraction estimate (Proposition 2.1 for `α = 1`)**:
for any `ε > 0`, `c : ℝ`, `L > 0`, `λ > 0`, and any classical solution `u` of
`λ u - ε u'' + c u' = f` on `[0, L]` with periodic boundary conditions `u(L) = u(0)` and
`u'(L) = u'(0)`, we have the sharp maximum-principle resolvent bound:
`∀ x ∈ [0, L], |u x| ≤ (1 / λ) * M` whenever `∀ x ∈ [0, L], |f x| ≤ M`. -/
theorem periodic_resolvent_norm_le {ε c L lam M : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hlam : 0 < lam) {f u u' u'' : ℝ → ℝ}
    (hsol : IsAdvDiffResolventSol ε c L 1 lam f u u' u'')
    (hf : ∀ x ∈ Icc 0 L, |f x| ≤ M) :
    ∀ x ∈ Icc 0 L, |u x| ≤ M / lam := by
  have hbound_pos : ∀ {g v v' v'' : ℝ → ℝ},
      IsAdvDiffResolventSol ε c L 1 lam g v v' v'' →
      (∀ x ∈ Icc 0 L, g x ≤ M) → ∀ x ∈ Icc 0 L, v x ≤ M / lam := by
    intro g v v' v'' hv hg
    have hv_cont : ContinuousOn v (Icc 0 L) :=
      fun x hx ↦ (hv.1 x hx).1.continuousAt.continuousWithinAt
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hv_cont
    have htop : lam * v x₀ ≤ M := by
      rcases eq_or_lt_of_le hx₀_mem.1 with h0 | hgt0
      · have hmax0 : IsMaxOn v (Icc 0 L) 0 := by rwa [← h0] at hx₀_max
        have hvL : v L = v 0 := by simpa using hv.2.2.1
        obtain ⟨hv'0, hv''⟩ := periodic_endpoint_max_deriv hL hmax0 hvL hv.2.2.2
          (fun x hx ↦ (hv.1 x hx).1) (fun x hx ↦ (hv.1 x hx).2)
        have hvx₀ : v x₀ = v 0 := by rw [← h0]
        rw [hvx₀]
        rcases hv'' with hv''0 | hv''L
        · have heq := hv.2.1 0 (left_mem_Icc.mpr hL.le)
          rw [hv'0, mul_zero, add_zero] at heq
          have hε_term : 0 ≤ -ε * v'' 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith) hv''0
          have hg0 := hg 0 (left_mem_Icc.mpr hL.le)
          linarith
        · have heq := hv.2.1 L (right_mem_Icc.mpr hL.le)
          rw [hvL, hv.2.2.2, hv'0, mul_zero, add_zero] at heq
          have hε_term : 0 ≤ -ε * v'' L := mul_nonneg_of_nonpos_of_nonpos (by linarith) hv''L
          have hgL := hg L (right_mem_Icc.mpr hL.le)
          linarith
      · rcases eq_or_lt_of_le hx₀_mem.2 with hL_eq | hltL
        · have hvL : v L = v 0 := by simpa using hv.2.2.1
          have hmax0 : IsMaxOn v (Icc 0 L) 0 := by
            intro y hy; rw [← hvL, ← hL_eq]; exact hx₀_max hy
          obtain ⟨hv'0, hv''⟩ := periodic_endpoint_max_deriv hL hmax0 hvL hv.2.2.2
            (fun x hx ↦ (hv.1 x hx).1) (fun x hx ↦ (hv.1 x hx).2)
          have hvx₀ : v x₀ = v 0 := by rw [hL_eq, hvL]
          rw [hvx₀]
          rcases hv'' with hv''0 | hv''L
          · have heq := hv.2.1 0 (left_mem_Icc.mpr hL.le)
            rw [hv'0, mul_zero, add_zero] at heq
            have hg0 := hg 0 (left_mem_Icc.mpr hL.le)
            nlinarith
          · have heq := hv.2.1 L (right_mem_Icc.mpr hL.le)
            rw [hvL, hv.2.2.2, hv'0, mul_zero, add_zero] at heq
            have hgL := hg L (right_mem_Icc.mpr hL.le)
            nlinarith
        · obtain ⟨hv'x₀, hv''x₀⟩ := second_deriv_nonpos_of_isMaxOn_Ioo ⟨hgt0, hltL⟩ hx₀_max
            (fun x hx ↦ (hv.1 x hx).1) (hv.1 x₀ hx₀_mem).2
          have heq := hv.2.1 x₀ hx₀_mem
          rw [hv'x₀, mul_zero, add_zero] at heq
          have hgx₀ := hg x₀ hx₀_mem
          nlinarith
    intro x hx
    rw [le_div_iff₀ hlam, mul_comm]
    have : v x ≤ v x₀ := hx₀_max hx
    nlinarith
  have hneg_sol : IsAdvDiffResolventSol ε c L 1 lam (fun x ↦ -f x) (fun x ↦ -u x)
      (fun x ↦ -u' x) (fun x ↦ -u'' x) := by
    refine ⟨fun x hx ↦ ⟨(hsol.1 x hx).1.neg, (hsol.1 x hx).2.neg⟩, fun x hx ↦ ?_, ?_, ?_⟩
    · have := hsol.2.1 x hx; linarith
    · have := hsol.2.2.1; linarith
    · have := hsol.2.2.2; linarith
  intro x hx
  rw [abs_le]
  constructor
  · have h1 := hbound_pos hneg_sol (fun y hy ↦ neg_le.mp (abs_le.mp (hf y hy)).1) x hx
    linarith
  · exact hbound_pos hsol (fun y hy ↦ (abs_le.mp (hf y hy)).2) x hx

/-- **Uniqueness of the advection--diffusion resolvent problem for all `α ≥ 1` and `λ > 0`**:
for every `ε > 0`, `c > 0`, `L > 0`, `α ≥ 1`, and `λ > 0`, the homogeneous equation
`λ u - ε u'' + c u' = 0` on `[0, L]` with `u(L) = α u(0)` and `u'(L) = u'(0)` has only the
trivial solution `u ≡ 0` on `[0, L]` (confirming that `(0, ∞)` contains no eigenvalues of `A`). -/
theorem advDiff_resolvent_unique {ε c L α lam : ℝ} (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L)
    (hα : 1 ≤ α) (hlam : 0 < lam) {u u' u'' : ℝ → ℝ}
    (hsol : IsAdvDiffResolventSol ε c L α lam (fun _ ↦ 0) u u' u'') :
    ∀ x ∈ Icc 0 L, u x = 0 := by
  -- Express u(x) explicitly in the basis e^{r₁ x}, e^{r₂ x} of the constant-coefficient ODE
  -- ε u'' - c u' - λ u = 0, where r₁ = (c + s)/(2ε) > 0 and r₂ = (c - s)/(2ε) < 0 with
  -- s = √(c² + 4ελ) > c.
  set s := Real.sqrt (c ^ 2 + 4 * ε * lam)
  have hs_gt : c < s := by
    have hsq : c ^ 2 < c ^ 2 + 4 * ε * lam := by nlinarith
    have := Real.sqrt_lt_sqrt (sq_nonneg c) hsq
    rwa [Real.sqrt_sq hc.le] at this
  have hs_pos : 0 < s := hc.trans hs_gt
  have hs_sq : s ^ 2 = c ^ 2 + 4 * ε * lam := Real.sq_sqrt (by positivity)
  set r₁ := (c + s) / (2 * ε)
  set r₂ := (c - s) / (2 * ε)
  have hr₁_pos : 0 < r₁ := div_pos (by linarith) (by positivity)
  have hr₂_neg : r₂ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hr_diff : r₁ - r₂ = s / ε := by
    dsimp only [r₁, r₂]; field_simp [hε.ne']; ring
  have hr_sum : r₁ + r₂ = c / ε := by
    dsimp only [r₁, r₂]; field_simp [hε.ne']; ring
  have hr_prod : r₁ * r₂ = -lam / ε := by
    dsimp only [r₁, r₂]
    have : (c + s) * (c - s) = c ^ 2 - s ^ 2 := by ring
    rw [div_mul_div_comm, this, hs_sq]
    field_simp [hε.ne']; ring
  -- Define C₁(x) and C₂(x) via the variation-of-constants invariants:
  -- e^{-r₁ x} (u'(x) - r₂ u(x)) and e^{-r₂ x} (u'(x) - r₁ u(x)) are constant on [0, L]!
  let w₁ : ℝ → ℝ := fun x ↦ Real.exp (-r₁ * x) * (u' x - r₂ * u x)
  let w₂ : ℝ → ℝ := fun x ↦ Real.exp (-r₂ * x) * (u' x - r₁ * u x)
  have hw₁_const : ∀ x ∈ Icc 0 L, w₁ x = w₁ 0 := by
    have hderiv : ∀ x ∈ Icc 0 L, HasDerivAt w₁ 0 x := by
      intro x hx
      have h1 : HasDerivAt (fun y ↦ Real.exp (-r₁ * y)) (Real.exp (-r₁ * x) * (-r₁)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-r₁)).exp
      have h2 : HasDerivAt (fun y ↦ u' y - r₂ * u y) (u'' x - r₂ * u' x) x :=
        (hsol.1 x hx).2.sub ((hsol.1 x hx).1.const_mul r₂)
      have hprod := h1.mul h2
      convert hprod using 1
      have hode := hsol.2.1 x hx
      have hu'' : u'' x = (c / ε) * u' x + (lam / ε) * u x := by
        field_simp [hε.ne']; linarith
      rw [hu'', ← hr_sum, show lam / ε = -(r₁ * r₂) by rw [hr_prod]; ring]
      ring
    exact constOn_Icc_of_deriv_eq_zero hderiv
  have hw₂_const : ∀ x ∈ Icc 0 L, w₂ x = w₂ 0 := by
    have hderiv : ∀ x ∈ Icc 0 L, HasDerivAt w₂ 0 x := by
      intro x hx
      have h1 : HasDerivAt (fun y ↦ Real.exp (-r₂ * y)) (Real.exp (-r₂ * x) * (-r₂)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-r₂)).exp
      have h2 : HasDerivAt (fun y ↦ u' y - r₁ * u y) (u'' x - r₁ * u' x) x :=
        (hsol.1 x hx).2.sub ((hsol.1 x hx).1.const_mul r₁)
      have hprod := h1.mul h2
      convert hprod using 1
      have hode := hsol.2.1 x hx
      have hu'' : u'' x = (c / ε) * u' x + (lam / ε) * u x := by
        field_simp [hε.ne']; linarith
      rw [hu'', ← hr_sum, show lam / ε = -(r₁ * r₂) by rw [hr_prod]; ring]
      ring
    exact constOn_Icc_of_deriv_eq_zero hderiv
  -- Recover C₁, C₂ such that u(x) = C₁ e^{r₁ x} + C₂ e^{r₂ x}
  -- and u'(x) = C₁ r₁ e^{r₁ x} + C₂ r₂ e^{r₂ x}.
  set C₁ := (u' 0 - r₂ * u 0) / (r₁ - r₂)
  set C₂ := -(u' 0 - r₁ * u 0) / (r₁ - r₂)
  have hr_diff_pos : 0 < r₁ - r₂ := by rw [hr_diff]; exact div_pos hs_pos hε
  have hu_repr : ∀ x ∈ Icc 0 L,
      u x = C₁ * Real.exp (r₁ * x) + C₂ * Real.exp (r₂ * x) ∧
      u' x = C₁ * r₁ * Real.exp (r₁ * x) + C₂ * r₂ * Real.exp (r₂ * x) := by
    intro x hx
    have e1 : u' x - r₂ * u x = Real.exp (r₁ * x) * (u' 0 - r₂ * u 0) := by
      have h := hw₁_const x hx
      dsimp only [w₁] at h
      rw [mul_zero, Real.exp_zero, one_mul] at h
      have := congrArg (fun z ↦ Real.exp (r₁ * x) * z) h
      rw [← mul_assoc, ← Real.exp_add] at this
      have h0 : r₁ * x + -r₁ * x = 0 := by ring
      rw [h0, Real.exp_zero, one_mul] at this
      exact this
    have e2 : u' x - r₁ * u x = Real.exp (r₂ * x) * (u' 0 - r₁ * u 0) := by
      have h := hw₂_const x hx
      dsimp only [w₂] at h
      rw [mul_zero, Real.exp_zero, one_mul] at h
      have := congrArg (fun z ↦ Real.exp (r₂ * x) * z) h
      rw [← mul_assoc, ← Real.exp_add] at this
      have h0 : r₂ * x + -r₂ * x = 0 := by ring
      rw [h0, Real.exp_zero, one_mul] at this
      exact this
    constructor
    · dsimp only [C₁, C₂]
      field_simp [hr_diff_pos.ne']
      linarith
    · dsimp only [C₁, C₂]
      field_simp [hr_diff_pos.ne']
      have hcomb : r₁ * (u' x - r₂ * u x) - r₂ * (u' x - r₁ * u x) =
          r₁ * (Real.exp (r₁ * x) * (u' 0 - r₂ * u 0)) -
            r₂ * (Real.exp (r₂ * x) * (u' 0 - r₁ * u 0)) := by
        rw [e1, e2]
      linarith
  -- Apply boundary conditions at x = 0 and x = L:
  have hbc1 : C₁ * (Real.exp (r₁ * L) - α) + C₂ * (Real.exp (r₂ * L) - α) = 0 := by
    have h0 := (hu_repr 0 (left_mem_Icc.mpr hL.le)).1
    have hL' := (hu_repr L (right_mem_Icc.mpr hL.le)).1
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have hbc := hsol.2.2.1
    rw [hL', h0] at hbc
    linear_combination hbc
  have hbc2 : C₁ * (r₁ * (Real.exp (r₁ * L) - 1)) + C₂ * (r₂ * (Real.exp (r₂ * L) - 1)) = 0 := by
    have h0 := (hu_repr 0 (left_mem_Icc.mpr hL.le)).2
    have hL' := (hu_repr L (right_mem_Icc.mpr hL.le)).2
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have hbc := hsol.2.2.2
    rw [hL', h0] at hbc
    linear_combination hbc
  -- The 2×2 boundary determinant is strictly positive for all α ≥ 1, r₁ > 0 > r₂, L > 0:
  -- det = (r₁ - r₂)(e^{r₁ L} - 1)(1 - e^{r₂ L})
  --     + (α - 1)[r₁ (e^{r₁ L} - 1) - r₂ (e^{r₂ L} - 1)] > 0.
  have he1_gt : 1 < Real.exp (r₁ * L) := Real.one_lt_exp_iff.mpr (mul_pos hr₁_pos hL)
  have he2_lt : Real.exp (r₂ * L) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hr₂_neg hL)
  have hterm1_pos : 0 < (r₁ - r₂) * (Real.exp (r₁ * L) - 1) * (1 - Real.exp (r₂ * L)) :=
    mul_pos (mul_pos hr_diff_pos (by linarith)) (by linarith)
  have hbracket_pos : 0 < r₁ * (Real.exp (r₁ * L) - 1) - r₂ * (Real.exp (r₂ * L) - 1) := by
    have h1 : r₁ * L < Real.exp (r₁ * L) - 1 := by
      have := Real.add_one_lt_exp (mul_pos hr₁_pos hL).ne'
      linarith
    have h2 : 1 - Real.exp (r₂ * L) < -r₂ * L := by
      have := Real.add_one_lt_exp (mul_neg_of_neg_of_pos hr₂_neg hL).ne
      linarith
    have hr1_gt_neg_r2 : -r₂ < r₁ := by
      have : 0 < r₁ + r₂ := by rw [hr_sum]; exact div_pos hc hε
      linarith
    have hsq : (-r₂) ^ 2 * L < r₁ ^ 2 * L := by
      have : (-r₂) ^ 2 < r₁ ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_right this hL
    have ha : r₁ ^ 2 * L < r₁ * (Real.exp (r₁ * L) - 1) := by nlinarith
    have hb : r₂ * (Real.exp (r₂ * L) - 1) < (-r₂) ^ 2 * L := by
      have : r₂ * (Real.exp (r₂ * L) - 1) = (-r₂) * (1 - Real.exp (r₂ * L)) := by ring
      rw [this]
      nlinarith
    linarith
  set det := (Real.exp (r₁ * L) - α) * (r₂ * (Real.exp (r₂ * L) - 1)) -
    (Real.exp (r₂ * L) - α) * (r₁ * (Real.exp (r₁ * L) - 1))
  have hdet_eq : det = (r₁ - r₂) * (Real.exp (r₁ * L) - 1) * (1 - Real.exp (r₂ * L)) +
      (α - 1) * (r₁ * (Real.exp (r₁ * L) - 1) - r₂ * (Real.exp (r₂ * L) - 1)) := by
    dsimp only [det]; ring
  have hdet_pos : 0 < det := by
    rw [hdet_eq]
    have h2 : 0 ≤ (α - 1) * (r₁ * (Real.exp (r₁ * L) - 1) - r₂ * (Real.exp (r₂ * L) - 1)) :=
      mul_nonneg (by linarith) hbracket_pos.le
    linarith
  have hC₁ : C₁ = 0 := by
    have hcomb : det * C₁ = 0 := by
      dsimp only [det]
      linear_combination (r₂ * (Real.exp (r₂ * L) - 1)) * hbc1 -
        (Real.exp (r₂ * L) - α) * hbc2
    exact (mul_eq_zero.mp hcomb).resolve_left hdet_pos.ne'
  have hC₂ : C₂ = 0 := by
    have hcomb : det * C₂ = 0 := by
      dsimp only [det]
      linear_combination (Real.exp (r₁ * L) - α) * hbc2 -
        (r₁ * (Real.exp (r₁ * L) - 1)) * hbc1
    exact (mul_eq_zero.mp hcomb).resolve_left hdet_pos.ne'
  intro x hx
  rw [(hu_repr x hx).1, hC₁, hC₂, zero_mul, zero_mul, add_zero]

/-- **Counterexample for Proposition 2.1(a)--(b) when `α > 1`**:
for `ε = 1, c = 1, L = 1, α = 2` (the physiological insulin ratio from Table 1) and `λ = 10`,
there exists a smooth function `u` satisfying the boundary conditions `u(1) = 2 u(0)` and
`u'(1) = u'(0)` whose resolvent image `f = λ u - u'' + u'` satisfies `|f(x)| ≤ 1` for all
`x ∈ [0, 1]`, yet `|u(1)| > 1 / λ = 1 / 10`. Thus `‖(λ - A)⁻¹‖ > 1 / λ`, disproving
Proposition 2.1(b) (and hence Proposition 2.1(a), since by Hille--Yosida any contraction
`C₀`-semigroup satisfies `‖(λ - A)⁻¹‖ ≤ 1 / λ` for all `λ > 0`) when `α > 1`. -/
theorem advDiff_contraction_fails_alpha_gt_one :
    ∃ (u u' u'' f : ℝ → ℝ),
      IsAdvDiffResolventSol 1 1 1 2 10 f u u' u'' ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ 1) ∧
      (1 : ℝ) / 10 < |u 1| := by
  -- Use the cubic polynomial u(x) = (1/19) * (1 + 2 x - 3 x² + 2 x³):
  -- u(0) = 1/19, u(1) = 2/19 = 2 u(0) > 1/10, u'(0) = u'(1) = 2/19,
  -- and f(x) = 10 u(x) - u''(x) + u'(x) = (1/19) * (18 + 2 x - 24 x² + 20 x³) ∈ [0, 1].
  let u : ℝ → ℝ := fun x ↦ (1 / 19 : ℝ) * (1 + 2 * x - 3 * x ^ 2 + 2 * x ^ 3)
  let u' : ℝ → ℝ := fun x ↦ (1 / 19 : ℝ) * (2 - 6 * x + 6 * x ^ 2)
  let u'' : ℝ → ℝ := fun x ↦ (1 / 19 : ℝ) * (-6 + 12 * x)
  let f : ℝ → ℝ := fun x ↦ (1 / 19 : ℝ) * (18 + 2 * x - 24 * x ^ 2 + 20 * x ^ 3)
  refine ⟨u, u', u'', f, ?_, ?_, ?_⟩
  · refine ⟨fun x _ ↦ ⟨?_, ?_⟩, fun x _ ↦ ?_, ?_, ?_⟩
    · dsimp only [u, u']
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y - 3 * y ^ 2 + 2 * y ^ 3)
          (0 + 2 * 1 - 3 * (2 * x) + 2 * (3 * x ^ 2)) x := by
        have hp1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
          simpa using hasDerivAt_pow 3 x
        exact (((hasDerivAt_const x (1 : ℝ)).add (hp1.const_mul 2)).sub
          (hp2.const_mul 3)).add (hp3.const_mul 2)
      convert h1.const_mul (1 / 19 : ℝ) using 1; ring
    · dsimp only [u', u'']
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 - 6 * y + 6 * y ^ 2)
          (0 - 6 * 1 + 6 * (2 * x)) x := by
        have hp1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact ((hasDerivAt_const x (2 : ℝ)).sub (hp1.const_mul 6)).add (hp2.const_mul 6)
      convert h2.const_mul (1 / 19 : ℝ) using 1; ring
    · dsimp only [u, u', u'', f]; ring
    · dsimp only [u]; norm_num
    · dsimp only [u']; norm_num
  · intro x hx
    dsimp only [f]
    rw [abs_le]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    -- Show 0 ≤ 18 + 2 x - 24 x² + 20 x³ ≤ 19 on [0, 1]:
    -- Lower bound: 18 + 2 x - 24 x² + 20 x³ = 14 + 2 x + 4 (1 - 6 x² + 5 x³)... even simpler:
    -- 20 x³ - 24 x² + 2 x + 18 ≥ 18 - 24 x² + 20 x³ ≥ 18 - 24 (1) + 0? Better:
    -- 18 - 24 x² + 20 x³ = 18 - 4 x² - 20 x² (1 - x) ≥ 18 - 4 - 20 * (4/27) > 0, or just
    -- (18 + 2 x - 24 x² + 20 x³) = 20 x * (x - 3/5)² + (18 - 26/5 * x)... wait:
    -- 20 x (x - 3/5)² = 20 x³ - 24 x² + (36/5) x!
    -- So 18 + 2 x - 24 x² + 20 x³ = 20 x (x - 3/5)² + (18 - (26/5) x) ≥ 0 + 18 - 26/5 > 0!!
    -- Upper bound: 19 - (18 + 2 x - 24 x² + 20 x³) = 1 - 2 x + 24 x² - 20 x³
    --   = (1 - x)² + 3 x² + 20 x² (1 - x) ≥ 0!!
    -- CHECK THAT: (1 - x)² + 3 x² + 20 x² (1 - x) = 1 - 2 x + x² + 3 x² + 20 x² - 20 x³
    --   = 1 - 2 x + 24 x² - 20 x³!! EXACT SUM OF NONNEGATIVE TERMS!!
    have hlow : 0 ≤ 18 + 2 * x - 24 * x ^ 2 + 20 * x ^ 3 := by
      have hid : 18 + 2 * x - 24 * x ^ 2 + 20 * x ^ 3 =
          20 * x * (x - 3 / 5) ^ 2 + (18 - 26 / 5 * x) := by ring
      rw [hid]
      have h1 : 0 ≤ 20 * x * (x - 3 / 5) ^ 2 := by positivity
      linarith
    have hhigh : 18 + 2 * x - 24 * x ^ 2 + 20 * x ^ 3 ≤ 19 := by
      have hid : 19 - (18 + 2 * x - 24 * x ^ 2 + 20 * x ^ 3) =
          (1 - x) ^ 2 + 3 * x ^ 2 + 20 * x ^ 2 * (1 - x) := by ring
      have hnn : 0 ≤ (1 - x) ^ 2 + 3 * x ^ 2 + 20 * x ^ 2 * (1 - x) := by
        have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
        positivity
      linarith
    constructor <;> linarith
  · dsimp only [u]
    norm_num

/-- **Counterexample for the overdetermined three-condition domain in Section 2**:
in `\label{Model_pancreas}` and `D(A)` of Section 2, the source writes three scalar boundary
conditions `u(L) = α u(0)` and `u'(L) = u'(0) = 0` for the second-order ODE
`λ u - ε u'' + c u' = f`. For `α > 1` and constant forcing `f ≡ 1`, no classical solution exists,
showing that `(λ - A)` is not surjective onto `C([0, L], ℝ)` under the overdetermined three-BC
domain (whereas Section 3.3 drops `= 0` and uses the two-BC condition `u'(L) = u'(0)`). -/
theorem advDiff_three_bc_overdetermined {ε c L α lam : ℝ} (hε : 0 < ε) (hc : 0 < c) (hL : 0 < L)
    (hα : 1 < α) (hlam : 0 < lam) :
    ¬ ∃ (u u' u'' : ℝ → ℝ),
        IsAdvDiffResolventSol ε c L α lam (fun _ ↦ 1) u u' u'' ∧ u' 0 = 0 := by
  rintro ⟨u, u', u'', hsol, hu'0⟩
  let v : ℝ → ℝ := fun x ↦ u x - 1 / lam
  set s := Real.sqrt (c ^ 2 + 4 * ε * lam)
  have hs_gt : c < s := by
    have hsq : c ^ 2 < c ^ 2 + 4 * ε * lam := by nlinarith
    have := Real.sqrt_lt_sqrt (sq_nonneg c) hsq
    rwa [Real.sqrt_sq hc.le] at this
  have hs_pos : 0 < s := hc.trans hs_gt
  have hs_sq : s ^ 2 = c ^ 2 + 4 * ε * lam := Real.sq_sqrt (by positivity)
  set r₁ := (c + s) / (2 * ε)
  set r₂ := (c - s) / (2 * ε)
  have hr₁_pos : 0 < r₁ := div_pos (by linarith) (by positivity)
  have hr₂_neg : r₂ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hr_diff : r₁ - r₂ = s / ε := by dsimp only [r₁, r₂]; field_simp [hε.ne']; ring
  have hr_sum : r₁ + r₂ = c / ε := by dsimp only [r₁, r₂]; field_simp [hε.ne']; ring
  have hr_prod : r₁ * r₂ = -lam / ε := by
    dsimp only [r₁, r₂]
    have : (c + s) * (c - s) = c ^ 2 - s ^ 2 := by ring
    rw [div_mul_div_comm, this, hs_sq]; field_simp [hε.ne']; ring
  have hv_ode : ∀ x ∈ Icc 0 L, lam * v x - ε * u'' x + c * u' x = 0 := by
    intro x hx
    have h1 := hsol.2.1 x hx
    dsimp only [v]
    have hcancel : lam * (1 / lam) = 1 := mul_one_div_cancel hlam.ne'
    linarith
  let w₁ : ℝ → ℝ := fun x ↦ Real.exp (-r₁ * x) * (u' x - r₂ * v x)
  let w₂ : ℝ → ℝ := fun x ↦ Real.exp (-r₂ * x) * (u' x - r₁ * v x)
  have hw₁_const : w₁ L = w₁ 0 := by
    have hderiv : ∀ x ∈ Icc 0 L, HasDerivAt w₁ 0 x := by
      intro x hx
      have h1 : HasDerivAt (fun y ↦ Real.exp (-r₁ * y)) (Real.exp (-r₁ * x) * (-r₁)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-r₁)).exp
      have h2 : HasDerivAt (fun y ↦ u' y - r₂ * v y) (u'' x - r₂ * u' x) x :=
        (hsol.1 x hx).2.sub (((hsol.1 x hx).1.sub_const (1 / lam)).const_mul r₂)
      convert h1.mul h2 using 1
      have hode := hv_ode x hx
      have hu'' : u'' x = (c / ε) * u' x + (lam / ε) * v x := by
        field_simp [hε.ne']; linarith
      rw [hu'', ← hr_sum, show lam / ε = -(r₁ * r₂) by rw [hr_prod]; ring]
      ring
    exact constOn_Icc_of_deriv_eq_zero hderiv L (right_mem_Icc.mpr hL.le)
  have hw₂_const : w₂ L = w₂ 0 := by
    have hderiv : ∀ x ∈ Icc 0 L, HasDerivAt w₂ 0 x := by
      intro x hx
      have h1 : HasDerivAt (fun y ↦ Real.exp (-r₂ * y)) (Real.exp (-r₂ * x) * (-r₂)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-r₂)).exp
      have h2 : HasDerivAt (fun y ↦ u' y - r₁ * v y) (u'' x - r₁ * u' x) x :=
        (hsol.1 x hx).2.sub (((hsol.1 x hx).1.sub_const (1 / lam)).const_mul r₁)
      convert h1.mul h2 using 1
      have hode := hv_ode x hx
      have hu'' : u'' x = (c / ε) * u' x + (lam / ε) * v x := by
        field_simp [hε.ne']; linarith
      rw [hu'', ← hr_sum, show lam / ε = -(r₁ * r₂) by rw [hr_prod]; ring]
      ring
    exact constOn_Icc_of_deriv_eq_zero hderiv L (right_mem_Icc.mpr hL.le)
  have hu'L : u' L = 0 := hsol.2.2.2.trans hu'0
  dsimp only [w₁] at hw₁_const
  dsimp only [w₂] at hw₂_const
  rw [hu'L, hu'0, zero_sub, zero_sub, mul_zero, Real.exp_zero, one_mul] at hw₁_const hw₂_const
  have hvL_eq1 : v L = Real.exp (r₁ * L) * v 0 := by
    have h := congrArg (fun z ↦ -(Real.exp (r₁ * L) / r₂) * z) hw₁_const
    have hr2ne : r₂ ≠ 0 := hr₂_neg.ne
    have hLhs : -(Real.exp (r₁ * L) / r₂) * (Real.exp (-r₁ * L) * -(r₂ * v L)) = v L := by
      field_simp [hr2ne]
      rw [← Real.exp_add]
      have : r₁ * L + -(r₁ * L) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hRhs : -(Real.exp (r₁ * L) / r₂) * -(r₂ * v 0) = Real.exp (r₁ * L) * v 0 := by
      field_simp [hr2ne]
    linarith
  have hvL_eq2 : v L = Real.exp (r₂ * L) * v 0 := by
    have h := congrArg (fun z ↦ -(Real.exp (r₂ * L) / r₁) * z) hw₂_const
    have hr1ne : r₁ ≠ 0 := hr₁_pos.ne'
    have hLhs : -(Real.exp (r₂ * L) / r₁) * (Real.exp (-r₂ * L) * -(r₁ * v L)) = v L := by
      field_simp [hr1ne]
      rw [← Real.exp_add]
      have : r₂ * L + -(r₂ * L) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hRhs : -(Real.exp (r₂ * L) / r₁) * -(r₁ * v 0) = Real.exp (r₂ * L) * v 0 := by
      field_simp [hr1ne]
    linarith
  have he_ne : Real.exp (r₁ * L) ≠ Real.exp (r₂ * L) := by
    have hlt : r₂ * L < r₁ * L := mul_lt_mul_of_pos_right (hr₂_neg.trans hr₁_pos) hL
    exact (Real.exp_lt_exp.mpr hlt).ne'
  have hv0 : v 0 = 0 := by
    have hmul : (Real.exp (r₁ * L) - Real.exp (r₂ * L)) * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr he_ne)
  have hvL : v L = 0 := by rw [hvL_eq1, hv0, mul_zero]
  dsimp only [v] at hv0 hvL
  have hu0 : u 0 = 1 / lam := by linarith
  have huL : u L = 1 / lam := by linarith
  have hbc := hsol.2.2.1
  rw [hu0, huL] at hbc
  have h1lam : 0 < 1 / lam := one_div_pos.mpr hlam
  nlinarith

/-! ### Theorem 2.1: Local existence and uniqueness of mild solutions -/

/-- **Theorem 2.1 (abstract local mild-solution precursor via Webb / Pazy)**:
for every strongly continuous semigroup `S` on the Banach space `SpaceY p.L` (satisfying a growth
bound `‖S(t)‖ ≤ M e^{ω t}` with `M > 0, ω ≥ 0`) and every initial state `u₀ ∈ SpaceY p.L`, there
exists `T > 0` and a unique continuous mild solution `u : ℝ → SpaceY p.L` on `[0, T]` satisfying
Duhamel's integral equation `u(t) = S(t) u₀ + ∫₀ᵗ S(t - τ) f(u(τ)) dτ` for all `t ∈ [0, T]`.
For global `[0, ∞)` existence and uniqueness under the concrete advection--diffusion semigroup
and integrated semigroup on `SpaceYBC p` without sign restrictions, see
`Papers.arxiv_2406_00458.GlobalMildSolution`. -/
theorem existsUnique_local_mildSolution (p : Params)
    (S : StronglyContinuousSemigroup (SpaceY p.L)) {M ω : ℝ} (hM : 0 < M) (hω : 0 ≤ ω)
    (hS : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (ω * t))
    (u₀ : SpaceY p.L) :
    ∃ T : ℝ, 0 < T ∧
      (∃ u : ℝ → SpaceY p.L, IsSemilinearMildSolutionOn S (reactionMap p) u₀ T u) ∧
      (∀ u v : ℝ → SpaceY p.L,
        IsSemilinearMildSolutionOn S (reactionMap p) u₀ T u →
        IsSemilinearMildSolutionOn S (reactionMap p) u₀ T v →
        EqOn u v (Icc 0 T)) := by
  have hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : SpaceY p.L, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖reactionMap p x - reactionMap p y‖ ≤ L * ‖x - y‖ := fun r hr ↦
    ⟨2 * p.a * r + p.σ / p.b + p.dI,
      add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.ha.le) hr)
        (div_nonneg p.hσ.le p.hb.le)) p.hdI.le,
      reactionMap_lipschitzOn_closedBall p hr⟩
  obtain ⟨T, hT, u, hu⟩ :=
    @exists_semilinear_mild_solution_local (SpaceY p.L) _ _ _ S (reactionMap p) M ω hM hω hS hF u₀
  exact ⟨T, hT, ⟨u, hu⟩, fun u₁ u₂ hu₁ hu₂ ↦
    @unique_semilinear_mild_solution (SpaceY p.L) _ _ _ S (reactionMap p) u₀ T hT.le hF u₁ u₂
      hu₁ hu₂⟩

private theorem local_mildSolution_id_nonvacuous (p : Params) (u₀ : SpaceY p.L) :
    ∃ T : ℝ, 0 < T ∧
      ∃ u : ℝ → SpaceY p.L,
        IsSemilinearMildSolutionOn (StronglyContinuousSemigroup.id (SpaceY p.L))
          (reactionMap p) u₀ T u := by
  obtain ⟨T, hT, ⟨u, hu⟩, _⟩ :=
    existsUnique_local_mildSolution p
      (StronglyContinuousSemigroup.id (SpaceY p.L)) zero_lt_one le_rfl (fun t _ ↦ by
        rw [zero_mul, Real.exp_zero, mul_one, StronglyContinuousSemigroup.realOperator_def,
          StronglyContinuousSemigroup.id_apply]
        exact ContinuousLinearMap.norm_id_le) u₀
  exact ⟨T, hT, u, hu⟩

/-- Non-vacuity witness for `existsUnique_local_mildSolution`: the trivial (identity)
`C₀`-semigroup on `SpaceY p.L` (corresponding to spatially uncoupled evolution `u' = f(u)`)
satisfies all hypotheses with `M = 1, ω = 0`, yielding a concrete local mild solution for Table 1
parameters and any initial condition `u₀ ∈ SpaceY tableOneParams.L`. -/
theorem tableOne_local_mildSolution_nonvacuous (u₀ : SpaceY tableOneParams.L) :
    ∃ T : ℝ, 0 < T ∧
      ∃ u : ℝ → SpaceY tableOneParams.L,
        IsSemilinearMildSolutionOn (StronglyContinuousSemigroup.id (SpaceY tableOneParams.L))
          (reactionMap tableOneParams) u₀ T u :=
  local_mildSolution_id_nonvacuous tableOneParams u₀

end Papers.arxiv_2406_00458
