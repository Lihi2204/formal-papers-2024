module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Bailie, Henk A. Dijkstra, Bernd
   Krauskopf, "A detailed analysis of the origin of deep-decoupling oscillations",
   arXiv:2406.00646, https://arxiv.org/abs/2406.00646. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00646.PiecewiseLimit

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary Equilibria and Piecewise-Smooth Welander Oscillations (`ε = 0`)

This module completes the formalization of Section 3 ("Welander oscillations of the
piecewise-smooth limit") of Bailie, Dijkstra, and Krauskopf (`arXiv:2406.00646v1`):

1. **Boundary equilibrium curves `BE₁` and `BE₂` (Fig. 2(a)–(b))**: `isBoundaryEquilibrium1`
   (`μ = κ₁ * (η + 1 / (1 + κ₁))`) and `isBoundaryEquilibrium2`
   (`μ = κ₂ * (η + 1 / (1 + κ₂))`), characterizing when the linear equilibria
   `(1 / (1 + κ₁), μ / κ₁)` and `(1 / (1 + κ₂), μ / κ₂)` lie on the switching line `Σ` or
   inside the zones `R₁` and `R₂`.
2. **Constructive existence of a piecewise-smooth Welander periodic orbit (`ε = 0`)**:
   explicit Poincaré return map on the switching line `Σ = {(x, x - 0.17)}` at the paper's
   benchmark parameters `(κ₁, κ₂, μ, η) = (0.1, 1.0, 0.219, -0.17)` (Fig. 2(c)–(d)), proving
   the existence of a non-constant periodic solution `exists_piecewise_welander_periodicOrbit`
   that satisfies both `IsPiecewiseFilippovSol` and the differential inclusion
   `IsFilippovWelanderSol`, with alternating deep-coupling (`R₂`) and deep-decoupling (`R₁`)
   phases separated by two crossings of `Σ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `isBoundaryEquilibrium1`, `isBoundaryEquilibrium2`,
  `mem_switchingLine_equilibrium1_iff`, `mem_switchingLine_equilibrium2_iff`,
  `mem_piecewiseR1_equilibrium1_iff`, `mem_piecewiseR2_equilibrium2_iff`.
* `exists_piecewise_welander_periodicOrbit`.

## Source correspondence

* Section 3 (`\label{sec:non_smooth}`) and Figure 2 (`\label{fig:BDnonsmooth}`) of
  `BDK_AMOC_ARVIX.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_00646

/-! ## 1. Boundary Equilibrium Curves `BE₁` and `BE₂` -/

section BoundaryEquilibria

/-- Boundary equilibrium condition `BE₁` where the `R₁`-equilibrium `(1 / (1 + κ₁), μ / κ₁)`
lies on the switching line `Σ = {y = x + η}`. -/
@[expose] def isBoundaryEquilibrium1 (κ₁ μ η : ℝ) : Prop :=
  μ = κ₁ * (η + 1 / (1 + κ₁))

/-- Defining equation for `isBoundaryEquilibrium1`. -/
theorem isBoundaryEquilibrium1_def (κ₁ μ η : ℝ) :
    isBoundaryEquilibrium1 κ₁ μ η = (μ = κ₁ * (η + 1 / (1 + κ₁))) := rfl

/-- Boundary equilibrium condition `BE₂` where the `R₂`-equilibrium `(1 / (1 + κ₂), μ / κ₂)`
lies on the switching line `Σ = {y = x + η}`. -/
@[expose] def isBoundaryEquilibrium2 (κ₂ μ η : ℝ) : Prop :=
  μ = κ₂ * (η + 1 / (1 + κ₂))

/-- Defining equation for `isBoundaryEquilibrium2`. -/
theorem isBoundaryEquilibrium2_def (κ₂ μ η : ℝ) :
    isBoundaryEquilibrium2 κ₂ μ η = (μ = κ₂ * (η + 1 / (1 + κ₂))) := rfl

/-- For `κ₁ ≠ 0`, the `R₁`-equilibrium `vec2 (1 / (1 + κ₁)) (μ / κ₁)` belongs to
`switchingLine η` if and only if `isBoundaryEquilibrium1 κ₁ μ η`. -/
theorem mem_switchingLine_equilibrium1_iff {κ₁ : ℝ} (hκ₁ : κ₁ ≠ 0) (μ η : ℝ) :
    vec2 (1 / (1 + κ₁)) (μ / κ₁) ∈ switchingLine η ↔ isBoundaryEquilibrium1 κ₁ μ η := by
  rw [mem_switchingLine_iff, isBoundaryEquilibrium1_def, vec2_apply_zero, vec2_apply_one,
    div_eq_iff hκ₁]
  ring_nf

/-- For `κ₂ ≠ 0`, the `R₂`-equilibrium `vec2 (1 / (1 + κ₂)) (μ / κ₂)` belongs to
`switchingLine η` if and only if `isBoundaryEquilibrium2 κ₂ μ η`. -/
theorem mem_switchingLine_equilibrium2_iff {κ₂ : ℝ} (hκ₂ : κ₂ ≠ 0) (μ η : ℝ) :
    vec2 (1 / (1 + κ₂)) (μ / κ₂) ∈ switchingLine η ↔ isBoundaryEquilibrium2 κ₂ μ η := by
  rw [mem_switchingLine_iff, isBoundaryEquilibrium2_def, vec2_apply_zero, vec2_apply_one,
    div_eq_iff hκ₂]
  ring_nf

/-- For `0 < κ₁`, the `R₁`-equilibrium lies inside the open zone `piecewiseR1 η` if and only if
`μ < κ₁ * (η + 1 / (1 + κ₁))`. -/
theorem mem_piecewiseR1_equilibrium1_iff {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (μ η : ℝ) :
    vec2 (1 / (1 + κ₁)) (μ / κ₁) ∈ piecewiseR1 η ↔ μ < κ₁ * (η + 1 / (1 + κ₁)) := by
  rw [mem_piecewiseR1_iff, vec2_apply_zero, vec2_apply_one, div_lt_iff₀ hκ₁]
  ring_nf

/-- For `0 < κ₂`, the `R₂`-equilibrium lies inside the open zone `piecewiseR2 η` if and only if
`κ₂ * (η + 1 / (1 + κ₂)) < μ`. -/
theorem mem_piecewiseR2_equilibrium2_iff {κ₂ : ℝ} (hκ₂ : 0 < κ₂) (μ η : ℝ) :
    vec2 (1 / (1 + κ₂)) (μ / κ₂) ∈ piecewiseR2 η ↔ κ₂ * (η + 1 / (1 + κ₂)) < μ := by
  rw [mem_piecewiseR2_iff, vec2_apply_zero, vec2_apply_one, lt_div_iff₀ hκ₂]
  ring_nf

end BoundaryEquilibria

/-! ## 2. Constructive Piecewise-Smooth Welander Periodic Orbit (`ε = 0`) -/

section PiecewiseOrbitWitness

private noncomputable def r2ReturnS (x₀ : ℝ) : ℝ :=
  (111 / 1000 : ℝ) / (x₀ - 1 / 2)

private noncomputable def r2ExitX (x₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) + (111 / 1000 : ℝ) ^ 2 / (x₀ - 1 / 2)

private noncomputable def r1Poly (x₁ u : ℝ) : ℝ :=
  ((236 / 100 : ℝ) - 10 / 11) - ((236 / 100 : ℝ) - x₁) * u + ((10 / 11 : ℝ) - x₁) * u ^ 11

private noncomputable def r1PolyDeriv (x₁ u : ℝ) : ℝ :=
  -((236 / 100 : ℝ) - x₁) + (10 - 11 * x₁) * u ^ 10

private lemma hasDerivAt_r1Poly (x₁ u : ℝ) :
    HasDerivAt (r1Poly x₁) (r1PolyDeriv x₁ u) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((236 / 100 : ℝ) - 10 / 11) -
      ((236 / 100 : ℝ) - x₁) * s) (-((236 / 100 : ℝ) - x₁)) u := by
    have hd := ((hasDerivAt_id' u).const_mul ((236 / 100 : ℝ) - x₁)).const_sub
      ((236 / 100 : ℝ) - 10 / 11)
    exact hd.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ ((10 / 11 : ℝ) - x₁) * s ^ 11)
      ((10 - 11 * x₁) * u ^ 10) u := by
    have hd := ((hasDerivAt_id' u).pow 11).const_mul ((10 / 11 : ℝ) - x₁)
    exact hd.congr_deriv (by norm_num; ring)
  have hfun : (fun s : ℝ ↦ ((236 / 100 : ℝ) - 10 / 11) - ((236 / 100 : ℝ) - x₁) * s +
      ((10 / 11 : ℝ) - x₁) * s ^ 11) = r1Poly x₁ := funext fun _ ↦ rfl
  rw [← hfun]
  exact h1.add h2

private lemma continuous_r1Poly (x₁ : ℝ) : Continuous (r1Poly x₁) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_r1Poly x₁ u).continuousAt

private lemma r1Poly_at_one (x₁ : ℝ) : r1Poly x₁ 1 = 0 := by
  dsimp [r1Poly]
  ring

private lemma r1Poly_at_four_fifths_pos {x₁ : ℝ} (hx₁ : 53 / 100 ≤ x₁) :
    0 < r1Poly x₁ (4 / 5) := by
  dsimp [r1Poly]
  have hpow : (4 / 5 : ℝ) ^ 11 = 4194304 / 48828125 := by norm_num
  rw [hpow]
  nlinarith

private lemma r1Poly_at_seventeen_twentieths_neg {x₁ : ℝ} (hx₁ : x₁ ≤ 55 / 100) :
    r1Poly x₁ (17 / 20) < 0 := by
  dsimp [r1Poly]
  have hpow : (17 / 20 : ℝ) ^ 11 = 34271896307633 / 204800000000000 := by norm_num
  rw [hpow]
  nlinarith

private lemma r1Poly_at_nine_tenths_neg {x₁ : ℝ} (hx₁ : x₁ ≤ 55 / 100) :
    r1Poly x₁ (9 / 10) < 0 := by
  dsimp [r1Poly]
  have hpow : (9 / 10 : ℝ) ^ 11 = 31381059609 / 100000000000 := by norm_num
  rw [hpow]
  nlinarith

private lemma r1PolyDeriv_neg_on_Icc {x₁ u : ℝ}
    (hx₁_lo : 53 / 100 ≤ x₁) (hx₁_hi : x₁ ≤ 55 / 100)
    (hu_lo : 0 ≤ u) (hu_hi : u ≤ 9 / 10) :
    r1PolyDeriv x₁ u < 0 := by
  dsimp [r1PolyDeriv]
  have hpow_le : u ^ 10 ≤ (9 / 10 : ℝ) ^ 10 := pow_le_pow_left₀ hu_lo hu_hi 10
  have hpow_val : (9 / 10 : ℝ) ^ 10 = 3486784401 / 10000000000 := by norm_num
  rw [hpow_val] at hpow_le
  have hcoeff_pos : 0 < 10 - 11 * x₁ := by linarith
  have hcoeff_le : 10 - 11 * x₁ ≤ 417 / 100 := by linarith
  have hpow_nn : 0 ≤ u ^ 10 := pow_nonneg hu_lo 10
  nlinarith

private lemma strictAntiOn_r1Poly {x₁ : ℝ}
    (hx₁_lo : 53 / 100 ≤ x₁) (hx₁_hi : x₁ ≤ 55 / 100) :
    StrictAntiOn (r1Poly x₁) (Set.Icc 0 (9 / 10)) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 (9 / 10)) (continuous_r1Poly x₁).continuousOn
    fun u hu ↦ by
      rw [interior_Icc] at hu
      rw [(hasDerivAt_r1Poly x₁ u).deriv]
      exact r1PolyDeriv_neg_on_Icc hx₁_lo hx₁_hi hu.1.le hu.2.le

private lemma r1Poly_neg_on_Icc_nine_tenths_one {x₁ u : ℝ}
    (_hx₁_lo : 53 / 100 ≤ x₁) (hx₁_hi : x₁ ≤ 55 / 100)
    (hu_lo : 9 / 10 ≤ u) (hu_hi : u < 1) :
    r1Poly x₁ u < 0 := by
  have hderiv_eq : deriv (r1Poly x₁) = r1PolyDeriv x₁ :=
    funext fun v ↦ (hasDerivAt_r1Poly x₁ v).deriv
  have hderiv2 : ∀ v : ℝ,
      HasDerivAt (deriv (r1Poly x₁)) ((10 - 11 * x₁) * (10 * v ^ 9)) v := fun v ↦ by
    rw [hderiv_eq]
    have h1 := ((hasDerivAt_id' v).pow 10).const_mul (10 - 11 * x₁)
    have h2 := h1.const_add (-((236 / 100 : ℝ) - x₁))
    exact h2.congr_deriv (by norm_num)
  have hconv : ConvexOn ℝ (Set.Icc (9 / 10 : ℝ) 1) (r1Poly x₁) :=
    convexOn_of_deriv2_nonneg (convex_Icc (9 / 10 : ℝ) 1) (continuous_r1Poly x₁).continuousOn
      (fun v _ ↦ (hasDerivAt_r1Poly x₁ v).differentiableAt.differentiableWithinAt)
      (fun v _ ↦ (hderiv2 v).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ by
        rw [interior_Icc] at hv
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        rw [(hderiv2 v).deriv]
        have hpos1 : 0 < 10 - 11 * x₁ := by linarith
        have hpos2 : 0 < v ^ 9 := pow_pos (by linarith [hv.1]) 9
        positivity)
  have h1_mem : (1 : ℝ) ∈ Set.Icc (9 / 10) 1 := ⟨by norm_num, le_rfl⟩
  have h9_mem : (9 / 10 : ℝ) ∈ Set.Icc (9 / 10) 1 := ⟨le_rfl, by norm_num⟩
  let a : ℝ := (1 - u) / (1 - 9 / 10)
  let b : ℝ := (u - 9 / 10) / (1 - 9 / 10)
  have ha : 0 < a := div_pos (sub_pos.mpr hu_hi) (by norm_num)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu_lo) (by norm_num)
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hu_comb : a * (9 / 10) + b * 1 = u := by dsimp [a, b]; ring
  have hsec := hconv.2 h9_mem h1_mem ha.le hb hab
  simp only [r1Poly_at_one, smul_eq_mul, hu_comb, mul_zero, add_zero] at hsec
  exact hsec.trans_lt (mul_neg_of_pos_of_neg ha (r1Poly_at_nine_tenths_neg hx₁_hi))

private lemma exists_unique_r1ExitU {x₁ : ℝ}
    (hx₁_lo : 53 / 100 ≤ x₁) (hx₁_hi : x₁ ≤ 55 / 100) :
    ∃! u : ℝ, u ∈ Set.Icc (4 / 5 : ℝ) (17 / 20) ∧ r1Poly x₁ u = 0 := by
  have hlo := r1Poly_at_four_fifths_pos hx₁_lo
  have hhi := r1Poly_at_seventeen_twentieths_neg hx₁_hi
  obtain ⟨u₀, hu₀_mem, hu₀_zero⟩ := intermediate_value_Icc' (by norm_num : (4 / 5 : ℝ) ≤ 17 / 20)
    (continuous_r1Poly x₁).continuousOn ⟨hhi.le, hlo.le⟩
  refine ⟨u₀, ⟨hu₀_mem, hu₀_zero⟩, ?_⟩
  rintro u ⟨hu_mem, hu_zero⟩
  have hanti := strictAntiOn_r1Poly hx₁_lo hx₁_hi
  have hu₀_sub : u₀ ∈ Set.Icc 0 (9 / 10) := ⟨by linarith [hu₀_mem.1], by linarith [hu₀_mem.2]⟩
  have hu_sub : u ∈ Set.Icc 0 (9 / 10) := ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
  exact hanti.injOn hu_sub hu₀_sub (hu_zero.trans hu₀_zero.symm)

private noncomputable def r1ExitU (x₁ : ℝ) : ℝ :=
  Classical.choose (exists_unique_r1ExitU (x₁ := max (53 / 100) (min (55 / 100) x₁))
    (le_max_left _ _) (max_le (by norm_num) (min_le_left _ _)))

private lemma r1ExitU_mem_and_eq_zero {x₁ : ℝ}
    (hx₁_lo : 53 / 100 ≤ x₁) (hx₁_hi : x₁ ≤ 55 / 100) :
    r1ExitU x₁ ∈ Set.Ioo (4 / 5 : ℝ) (17 / 20) ∧ r1Poly x₁ (r1ExitU x₁) = 0 := by
  have hclamp : max (53 / 100 : ℝ) (min (55 / 100) x₁) = x₁ := by
    rw [min_eq_right hx₁_hi, max_eq_right hx₁_lo]
  have hspec : r1ExitU x₁ ∈ Set.Icc (4 / 5 : ℝ) (17 / 20) ∧
      r1Poly (max (53 / 100) (min (55 / 100) x₁)) (r1ExitU x₁) = 0 :=
    (Classical.choose_spec
      (exists_unique_r1ExitU (x₁ := max (53 / 100) (min (55 / 100) x₁))
        (le_max_left _ _) (max_le (by norm_num) (min_le_left _ _)))).1
  rw [hclamp] at hspec
  have hne_lo : r1ExitU x₁ ≠ 4 / 5 := fun h ↦ by
    have hz := hspec.2
    rw [h] at hz
    linarith [r1Poly_at_four_fifths_pos hx₁_lo]
  have hne_hi : r1ExitU x₁ ≠ 17 / 20 := fun h ↦ by
    have hz := hspec.2
    rw [h] at hz
    linarith [r1Poly_at_seventeen_twentieths_neg hx₁_hi]
  exact ⟨⟨lt_of_le_of_ne hspec.1.1 hne_lo.symm, lt_of_le_of_ne hspec.1.2 hne_hi⟩, hspec.2⟩

private lemma continuousOn_r1ExitU :
    ContinuousOn r1ExitU (Set.Icc (53 / 100 : ℝ) (55 / 100)) := by
  rw [Metric.continuousOn_iff]
  intro x₁ hx₁ δ hδ
  have hu₁ := r1ExitU_mem_and_eq_zero hx₁.1 hx₁.2
  let u₁ := r1ExitU x₁
  let m := min (δ / 2) (min (u₁ - 4 / 5) (17 / 20 - u₁))
  have hm : 0 < m := lt_min (by positivity)
    (lt_min (sub_pos.mpr hu₁.1.1) (sub_pos.mpr hu₁.1.2))
  let uL := u₁ - m
  let uR := u₁ + m
  have huL_mem : uL ∈ Set.Icc 0 (9 / 10) := by
    dsimp [uL]
    have hm1 : m ≤ u₁ - 4 / 5 := (min_le_right _ _).trans (min_le_left _ _)
    have hm2 : m ≤ 17 / 20 - u₁ := (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> linarith [hu₁.1.1, hu₁.1.2]
  have huR_mem : uR ∈ Set.Icc 0 (9 / 10) := by
    dsimp [uR]
    have hm1 : m ≤ u₁ - 4 / 5 := (min_le_right _ _).trans (min_le_left _ _)
    have hm2 : m ≤ 17 / 20 - u₁ := (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> linarith [hu₁.1.1, hu₁.1.2]
  have hu₁_mem : u₁ ∈ Set.Icc 0 (9 / 10) :=
    ⟨by linarith [hu₁.1.1], by linarith [hu₁.1.2]⟩
  have hanti := strictAntiOn_r1Poly hx₁.1 hx₁.2
  have hpos_L : 0 < r1Poly x₁ uL := by
    rw [← hu₁.2]
    exact hanti huL_mem hu₁_mem (by dsimp [uL]; linarith)
  have hneg_R : r1Poly x₁ uR < 0 := by
    rw [← hu₁.2]
    exact hanti hu₁_mem huR_mem (by dsimp [uR]; linarith)
  have hdiff_bound : ∀ x' u : ℝ, u ∈ Set.Icc 0 1 →
      |r1Poly x' u - r1Poly x₁ u| ≤ |x' - x₁| := by
    intro x' u hu
    have heq : r1Poly x' u - r1Poly x₁ u = (x' - x₁) * (u - u ^ 11) := by
      dsimp [r1Poly]
      ring
    rw [heq, abs_mul]
    have hpow_le : u ^ 11 ≤ u := pow_le_of_le_one hu.1 hu.2 (by norm_num)
    have habs_u : |u - u ^ 11| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hpow_le)]
      linarith [pow_nonneg hu.1 11, hu.2]
    exact mul_le_of_le_one_right (abs_nonneg _) habs_u
  let η₀ := min (r1Poly x₁ uL / 2) (-r1Poly x₁ uR / 2)
  have hη₀ : 0 < η₀ := lt_min (by positivity) (by linarith)
  refine ⟨η₀, hη₀, fun x' hx' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have huL_01 : uL ∈ Set.Icc 0 1 := ⟨huL_mem.1, huL_mem.2.trans (by norm_num)⟩
  have huR_01 : uR ∈ Set.Icc 0 1 := ⟨huR_mem.1, huR_mem.2.trans (by norm_num)⟩
  have hL' : 0 < r1Poly x' uL := by
    have hb := abs_sub_lt_iff.mp ((hdiff_bound x' uL huL_01).trans_lt hdist)
    have hmL : η₀ ≤ r1Poly x₁ uL / 2 := min_le_left _ _
    linarith [hb.2]
  have hR' : r1Poly x' uR < 0 := by
    have hb := abs_sub_lt_iff.mp ((hdiff_bound x' uR huR_01).trans_lt hdist)
    have hmR : η₀ ≤ -r1Poly x₁ uR / 2 := min_le_right _ _
    linarith [hb.1]
  have hu' := r1ExitU_mem_and_eq_zero hx'.1 hx'.2
  have hu'_sub : r1ExitU x' ∈ Set.Icc 0 (9 / 10) :=
    ⟨by linarith [hu'.1.1], by linarith [hu'.1.2]⟩
  have hanti' := strictAntiOn_r1Poly hx'.1 hx'.2
  have hgt_L : uL < r1ExitU x' := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz := hu'.2
      rw [heq] at hz
      linarith
    · have hge := hanti' hu'_sub huL_mem hlt
      rw [hu'.2] at hge
      linarith
  have hlt_R : r1ExitU x' < uR := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz := hu'.2
      rw [← heq] at hz
      linarith
    · have hge := hanti' huR_mem hu'_sub hlt
      rw [hu'.2] at hge
      linarith
  rw [abs_sub_lt_iff]
  have hm_δ : m ≤ δ / 2 := min_le_left _ _
  dsimp [uL, uR, u₁] at hgt_L hlt_R
  constructor <;> linarith

private noncomputable def poincareReturnX (x₀ : ℝ) : ℝ :=
  (10 / 11 : ℝ) + (r2ExitX x₀ - 10 / 11) * (r1ExitU (r2ExitX x₀)) ^ 11

private lemma r2ExitX_mem_Icc {x₀ : ℝ}
    (hx₀_lo : 4 / 5 ≤ x₀) (hx₀_hi : x₀ ≤ 10 / 11) :
    r2ExitX x₀ ∈ Set.Icc (53 / 100 : ℝ) (55 / 100) := by
  dsimp [r2ExitX]
  have hden_lo : (3 / 10 : ℝ) ≤ x₀ - 1 / 2 := by linarith
  have hden_hi : x₀ - 1 / 2 ≤ 9 / 22 := by linarith
  refine ⟨?_, ?_⟩
  · have hdiv : (111 / 1000 : ℝ) ^ 2 / (9 / 22) ≤ (111 / 1000 : ℝ) ^ 2 / (x₀ - 1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hden_hi
    linarith [show (53 / 100 : ℝ) ≤ 1 / 2 + (111 / 1000 : ℝ) ^ 2 / (9 / 22) by norm_num]
  · have hdiv : (111 / 1000 : ℝ) ^ 2 / (x₀ - 1 / 2) ≤ (111 / 1000 : ℝ) ^ 2 / (3 / 10) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_lo
    linarith [show (1 / 2 : ℝ) + (111 / 1000 : ℝ) ^ 2 / (3 / 10) ≤ 55 / 100 by norm_num]

private lemma continuousOn_r2ExitX :
    ContinuousOn r2ExitX (Set.Icc (4 / 5 : ℝ) (10 / 11)) := by
  have heq : r2ExitX = fun x₀ : ℝ ↦ (1 / 2 : ℝ) + (111 / 1000 : ℝ) ^ 2 / (x₀ - 1 / 2) := rfl
  rw [heq]
  refine continuousOn_const.add (continuousOn_const.div
    (continuous_id.sub continuous_const).continuousOn ?_)
  intro x₀ hx₀
  linarith [hx₀.1]

private lemma continuousOn_poincareReturnX :
    ContinuousOn poincareReturnX (Set.Icc (4 / 5 : ℝ) (10 / 11)) := by
  have hcomp : ContinuousOn (fun x₀ ↦ r1ExitU (r2ExitX x₀)) (Set.Icc (4 / 5 : ℝ) (10 / 11)) :=
    continuousOn_r1ExitU.comp continuousOn_r2ExitX fun x₀ hx₀ ↦ r2ExitX_mem_Icc hx₀.1 hx₀.2
  have heq : poincareReturnX = fun x₀ : ℝ ↦
      (10 / 11 : ℝ) + (r2ExitX x₀ - 10 / 11) * (r1ExitU (r2ExitX x₀)) ^ 11 := rfl
  rw [heq]
  exact continuousOn_const.add ((continuousOn_r2ExitX.sub continuousOn_const).mul (hcomp.pow 11))

private lemma exists_fixedPt_poincareReturnX :
    ∃ x₀ ∈ Set.Icc (4 / 5 : ℝ) (10 / 11), poincareReturnX x₀ = x₀ := by
  have hmaps : ∀ x₀ ∈ Set.Icc (4 / 5 : ℝ) (10 / 11),
      poincareReturnX x₀ ∈ Set.Ioo (4 / 5 : ℝ) (10 / 11) := by
    intro x₀ hx₀
    have hx₁ := r2ExitX_mem_Icc hx₀.1 hx₀.2
    have hu₁ := (r1ExitU_mem_and_eq_zero hx₁.1 hx₁.2).1
    have hpow_lo : (4 / 5 : ℝ) ^ 11 ≤ (r1ExitU (r2ExitX x₀)) ^ 11 :=
      pow_le_pow_left₀ (by norm_num) hu₁.1.le 11
    have hpow_hi : (r1ExitU (r2ExitX x₀)) ^ 11 ≤ (17 / 20 : ℝ) ^ 11 :=
      pow_le_pow_left₀ (by linarith [hu₁.1]) hu₁.2.le 11
    have hpow_lo_val : (85 / 1000 : ℝ) ≤ (4 / 5 : ℝ) ^ 11 := by norm_num
    have hpow_hi_val : (17 / 20 : ℝ) ^ 11 ≤ 168 / 1000 := by norm_num
    have hneg_coeff : r2ExitX x₀ - 10 / 11 < 0 := by linarith [hx₁.2]
    dsimp [poincareReturnX]
    constructor
    · nlinarith [hx₁.1]
    · nlinarith [hx₁.2]
  let g : ℝ → ℝ := fun x₀ ↦ poincareReturnX x₀ - x₀
  have hg_cont : ContinuousOn g (Set.Icc (4 / 5 : ℝ) (10 / 11)) :=
    continuousOn_poincareReturnX.sub continuousOn_id
  have hg_lo : 0 ≤ g (4 / 5) := by
    have hm := hmaps (4 / 5) ⟨le_rfl, by norm_num⟩
    dsimp [g]
    linarith [hm.1]
  have hg_hi : g (10 / 11) ≤ 0 := by
    have hm := hmaps (10 / 11) ⟨by norm_num, le_rfl⟩
    dsimp [g]
    linarith [hm.2]
  obtain ⟨x₀, hx₀, hgx₀⟩ := intermediate_value_Icc' (by norm_num : (4 / 5 : ℝ) ≤ 10 / 11)
    hg_cont ⟨hg_hi, hg_lo⟩
  exact ⟨x₀, hx₀, sub_eq_zero.mp hgx₀⟩

private lemma r2_segment_properties {x₀ : ℝ} (hx₀_lo : 4 / 5 ≤ x₀) :
    let s₂ := r2ReturnS x₀
    let T₂ := -Real.log s₂
    let z₀ := vec2 x₀ (x₀ - 17 / 100)
    0 < s₂ ∧ s₂ < 1 ∧ 0 < T₂ ∧
    linearFlow 1 (219 / 1000) T₂ z₀ = vec2 (r2ExitX x₀) (r2ExitX x₀ - 17 / 100) ∧
    (∀ t ∈ Set.Ioo 0 T₂, linearFlow 1 (219 / 1000) t z₀ ∈ piecewiseR2 (-17 / 100)) := by
  dsimp only
  have hs₂_pos : 0 < r2ReturnS x₀ := by
    dsimp [r2ReturnS]
    exact div_pos (by norm_num) (by linarith)
  have hs₂_lt_one : r2ReturnS x₀ < 1 := by
    dsimp [r2ReturnS]
    rw [div_lt_one (by linarith)]
    linarith
  have hT₂_pos : 0 < -Real.log (r2ReturnS x₀) :=
    neg_pos.mpr (Real.log_neg hs₂_pos hs₂_lt_one)
  have hexp_T₂ : Real.exp (-(-Real.log (r2ReturnS x₀))) = r2ReturnS x₀ := by
    rw [neg_neg, Real.exp_log hs₂_pos]
  have hexp_2T₂ : Real.exp (-(1 + 1 : ℝ) * (-Real.log (r2ReturnS x₀))) = (r2ReturnS x₀) ^ 2 := by
    have heq : -(1 + 1 : ℝ) * (-Real.log (r2ReturnS x₀)) =
        ((2 : ℕ) : ℝ) * Real.log (r2ReturnS x₀) := by norm_num
    rw [heq, Real.exp_nat_mul, Real.exp_log hs₂_pos]
  refine ⟨hs₂_pos, hs₂_lt_one, hT₂_pos, ?_, ?_⟩
  · ext i
    fin_cases i
    · change linearFlow 1 (219 / 1000) (-Real.log (r2ReturnS x₀))
        (vec2 x₀ (x₀ - 17 / 100)) 0 = vec2 (r2ExitX x₀) (r2ExitX x₀ - 17 / 100) 0
      simp only [linearFlow_apply_zero, vec2_apply_zero, hexp_2T₂]
      dsimp [r2ExitX, r2ReturnS]
      have hden : x₀ - 1 / 2 ≠ 0 := by linarith
      calc
        1 / (1 + 1 : ℝ) + (x₀ - 1 / (1 + 1)) * ((111 / 1000) / (x₀ - 1 / 2)) ^ 2
            = 1 / 2 + ((x₀ - 1 / 2) * ((111 / 1000) ^ 2 / (x₀ - 1 / 2))) / (x₀ - 1 / 2) := by
            ring
        _ = 1 / 2 + (111 / 1000) ^ 2 / (x₀ - 1 / 2) := by
            rw [mul_div_cancel₀ _ hden]
    · change linearFlow 1 (219 / 1000) (-Real.log (r2ReturnS x₀))
        (vec2 x₀ (x₀ - 17 / 100)) 1 = vec2 (r2ExitX x₀) (r2ExitX x₀ - 17 / 100) 1
      simp only [linearFlow_apply_one, vec2_apply_one]
      have h1 : Real.exp (-1 * -Real.log (r2ReturnS x₀)) = r2ReturnS x₀ := by
        simpa [neg_one_mul] using hexp_T₂
      rw [h1]
      dsimp [r2ExitX, r2ReturnS]
      have hden : x₀ - 1 / 2 ≠ 0 := by linarith
      refine mul_right_cancel₀ hden ?_
      calc
        (219 / 1000 / 1 + (x₀ - 17 / 100 - 219 / 1000 / 1) * ((111 / 1000) / (x₀ - 1 / 2))) *
            (x₀ - 1 / 2)
          = (219 / 1000) * (x₀ - 1 / 2) +
              (x₀ - 17 / 100 - 219 / 1000) *
                (((111 / 1000) / (x₀ - 1 / 2)) * (x₀ - 1 / 2)) := by ring
        _ = (219 / 1000) * (x₀ - 1 / 2) + (x₀ - 17 / 100 - 219 / 1000) * (111 / 1000) := by
            rw [div_mul_cancel₀ _ hden]
        _ = (1 / 2 - 17 / 100) * (x₀ - 1 / 2) + (111 / 1000) ^ 2 := by ring
        _ = (1 / 2 - 17 / 100) * (x₀ - 1 / 2) +
              ((111 / 1000) ^ 2 / (x₀ - 1 / 2)) * (x₀ - 1 / 2) := by
            rw [div_mul_cancel₀ _ hden]
        _ = (1 / 2 + (111 / 1000) ^ 2 / (x₀ - 1 / 2) - 17 / 100) * (x₀ - 1 / 2) := by ring
  · intro t ht
    rw [mem_piecewiseR2_iff, linearFlow_apply_zero, linearFlow_apply_one,
      vec2_apply_zero, vec2_apply_one]
    let s : ℝ := Real.exp (-t)
    have hs_pos : 0 < s := Real.exp_pos (-t)
    have hs_lt_one : s < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)
    have hs_gt_s₂ : r2ReturnS x₀ < s := by
      rw [← hexp_T₂]
      exact Real.exp_lt_exp.mpr (neg_lt_neg ht.2)
    have hexp_2t : Real.exp (-(1 + 1 : ℝ) * t) = s ^ 2 := by
      have heq : -(1 + 1 : ℝ) * t = ((2 : ℕ) : ℝ) * (-t) := by norm_num
      rw [heq, Real.exp_nat_mul]
    have hexp_1t : Real.exp (-(1 : ℝ) * t) = s := by
      rw [neg_one_mul]
    rw [hexp_1t, hexp_2t]
    have hfac : (219 / 1000 : ℝ) / 1 + (x₀ - 17 / 100 - (219 / 1000) / 1) * s -
        (1 / (1 + 1) + (x₀ - 1 / (1 + 1)) * s ^ 2 + (-17 / 100)) =
        (1 - s) * ((x₀ - 1 / 2) * s - 111 / 1000) := by ring
    have hlin_pos : 0 < (x₀ - 1 / 2) * s - 111 / 1000 := by
      have hmul := mul_lt_mul_of_pos_left hs_gt_s₂ (by linarith : (0 : ℝ) < x₀ - 1 / 2)
      dsimp [r2ReturnS] at hmul
      rw [mul_div_cancel₀ _ (by linarith : x₀ - 1 / 2 ≠ 0)] at hmul
      linarith
    have hprod : 0 < (1 - s) * ((x₀ - 1 / 2) * s - 111 / 1000) :=
      mul_pos (sub_pos.mpr hs_lt_one) hlin_pos
    linarith

private lemma r1_segment_properties {x₀ : ℝ}
    (hx₀_lo : 4 / 5 ≤ x₀) (hx₀_hi : x₀ ≤ 10 / 11) (hfix : poincareReturnX x₀ = x₀) :
    let x₁ := r2ExitX x₀
    let u₁ := r1ExitU x₁
    let T₁ := -10 * Real.log u₁
    let z₁ := vec2 x₁ (x₁ - 17 / 100)
    0 < u₁ ∧ u₁ < 1 ∧ 0 < T₁ ∧
    linearFlow (1 / 10) (219 / 1000) T₁ z₁ = vec2 x₀ (x₀ - 17 / 100) ∧
    (∀ t ∈ Set.Ioo 0 T₁, linearFlow (1 / 10) (219 / 1000) t z₁ ∈ piecewiseR1 (-17 / 100)) := by
  dsimp only
  have hx₁ := r2ExitX_mem_Icc hx₀_lo hx₀_hi
  have hu₁ := r1ExitU_mem_and_eq_zero hx₁.1 hx₁.2
  have hu₁_pos : 0 < r1ExitU (r2ExitX x₀) := by linarith [hu₁.1.1]
  have hu₁_lt_one : r1ExitU (r2ExitX x₀) < 1 := by linarith [hu₁.1.2]
  have hT₁_pos : 0 < -10 * Real.log (r1ExitU (r2ExitX x₀)) := by
    have hlog := Real.log_neg hu₁_pos hu₁_lt_one
    linarith
  have hexp_01T₁ : Real.exp (-(1 / 10 : ℝ) * (-10 * Real.log (r1ExitU (r2ExitX x₀)))) =
      r1ExitU (r2ExitX x₀) := by
    have heq : -(1 / 10 : ℝ) * (-10 * Real.log (r1ExitU (r2ExitX x₀))) =
        Real.log (r1ExitU (r2ExitX x₀)) := by ring
    rw [heq, Real.exp_log hu₁_pos]
  have hexp_11T₁ : Real.exp (-(1 + 1 / 10 : ℝ) * (-10 * Real.log (r1ExitU (r2ExitX x₀)))) =
      (r1ExitU (r2ExitX x₀)) ^ 11 := by
    have heq : -(1 + 1 / 10 : ℝ) * (-10 * Real.log (r1ExitU (r2ExitX x₀))) =
        ((11 : ℕ) : ℝ) * Real.log (r1ExitU (r2ExitX x₀)) := by norm_num; ring
    rw [heq, Real.exp_nat_mul, Real.exp_log hu₁_pos]
  refine ⟨hu₁_pos, hu₁_lt_one, hT₁_pos, ?_, ?_⟩
  · ext i
    fin_cases i
    · change linearFlow (1 / 10) (219 / 1000) (-10 * Real.log (r1ExitU (r2ExitX x₀)))
        (vec2 (r2ExitX x₀) (r2ExitX x₀ - 17 / 100)) 0 = vec2 x₀ (x₀ - 17 / 100) 0
      simp only [linearFlow_apply_zero, vec2_apply_zero, hexp_11T₁]
      have h10 : 1 / (1 + (1 / 10 : ℝ)) = 10 / 11 := by norm_num
      rw [h10]
      exact hfix
    · change linearFlow (1 / 10) (219 / 1000) (-10 * Real.log (r1ExitU (r2ExitX x₀)))
        (vec2 (r2ExitX x₀) (r2ExitX x₀ - 17 / 100)) 1 = vec2 x₀ (x₀ - 17 / 100) 1
      simp only [linearFlow_apply_one, vec2_apply_one, hexp_01T₁]
      have hP0 := hu₁.2
      dsimp [r1Poly] at hP0
      have hfix' : (10 / 11 : ℝ) + (r2ExitX x₀ - 10 / 11) * (r1ExitU (r2ExitX x₀)) ^ 11 = x₀ := hfix
      have h219 : (219 / 1000 : ℝ) / (1 / 10) = 219 / 100 := by norm_num
      rw [h219]
      linarith
  · intro t ht
    rw [mem_piecewiseR1_iff, linearFlow_apply_zero, linearFlow_apply_one,
      vec2_apply_zero, vec2_apply_one]
    let u : ℝ := Real.exp (-(1 / 10 : ℝ) * t)
    have hu_pos : 0 < u := Real.exp_pos _
    have hu_lt_one : u < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) ht.1)
    have hu_gt_u₁ : r1ExitU (r2ExitX x₀) < u := by
      rw [← hexp_01T₁]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left ht.2 (by norm_num))
    have hexp_11t : Real.exp (-(1 + 1 / 10 : ℝ) * t) = u ^ 11 := by
      have heq : -(1 + 1 / 10 : ℝ) * t = ((11 : ℕ) : ℝ) * (-(1 / 10 : ℝ) * t) := by norm_num; ring
      rw [heq, Real.exp_nat_mul]
    rw [hexp_11t]
    have hP_neg : r1Poly (r2ExitX x₀) u < 0 := by
      rcases le_or_gt u (9 / 10) with hu_le | hu_gt
      · have hanti := strictAntiOn_r1Poly hx₁.1 hx₁.2
        have hu₁_sub : r1ExitU (r2ExitX x₀) ∈ Set.Icc 0 (9 / 10) :=
          ⟨by linarith [hu₁.1.1], by linarith [hu₁.1.2]⟩
        have hu_sub : u ∈ Set.Icc 0 (9 / 10) := ⟨hu_pos.le, hu_le⟩
        have hlt := hanti hu₁_sub hu_sub hu_gt_u₁
        rwa [hu₁.2] at hlt
      · exact r1Poly_neg_on_Icc_nine_tenths_one hx₁.1 hx₁.2 hu_gt.le hu_lt_one
    have hid : (219 / 1000 : ℝ) / (1 / 10) +
        (r2ExitX x₀ - 17 / 100 - (219 / 1000) / (1 / 10)) * u -
        (1 / (1 + (1 / 10 : ℝ)) + (r2ExitX x₀ - 1 / (1 + (1 / 10 : ℝ))) * u ^ 11 + (-17 / 100)) =
        r1Poly (r2ExitX x₀) u := by
      dsimp [r1Poly]
      norm_num
      ring
    linarith

private lemma lipschitzOnWith_linearFlow_Icc {κ μ a b : ℝ} (hκ : κ ≠ 0) (h1κ : 1 + κ ≠ 0)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      LipschitzOnWith (Real.toNNReal C) (fun t : ℝ ↦ linearFlow κ μ (t - a) z₀) (Set.Icc a b) := by
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun s : ℝ ↦ linearFlow κ μ (s - a) z₀)
        (linearWelanderField κ μ (linearFlow κ μ (t - a) z₀)) (Set.Icc a b) t := by
    intro t _
    have hd := (hasDerivAt_linearFlow hκ h1κ μ (t - a) z₀).scomp t
      ((hasDerivAt_id' t).sub_const a)
    exact (hd.congr_deriv (one_smul ℝ _)).hasDerivWithinAt
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖linearWelanderField κ μ (linearFlow κ μ (t - a) z₀)‖)
      (Set.Icc a b) :=
    ((continuous_linearWelanderField κ μ).comp ((continuous_linearFlow κ μ).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const))).norm.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C : ℝ := max B 0
  have hC_nn : 0 ≤ C := le_max_right B 0
  refine ⟨C, hC_nn, Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b) hderiv ?_⟩
  intro t ht
  change ‖linearWelanderField κ μ (linearFlow κ μ (t - a) z₀)‖ ≤ (Real.toNNReal C : ℝ)
  have hb := hB t ht
  rw [Real.norm_eq_abs] at hb
  exact ((le_abs_self _).trans hb).trans
    ((le_max_left B 0).trans_eq (Real.coe_toNNReal C hC_nn).symm)

/-- **Constructive existence of a piecewise-smooth Welander periodic orbit (`ε = 0`) (Section 3,
Fig. 2(c)–(d))**: at the benchmark parameters `(κ₁, κ₂, μ, η) = (0.1, 1.0, 0.219, -0.17)`, there
exists a period `T > 0` and a non-constant `T`-periodic curve `z : ℝ → EuclideanSpace ℝ (Fin 2)`
solving both the piecewise-smooth ODE (`IsPiecewiseFilippovSol`) and the Filippov differential
inclusion (`IsFilippovWelanderSol`), alternating between a deep-coupling phase in `piecewiseR2` and
a deep-decoupling phase in `piecewiseR1` separated by two crossings of `switchingLine`. -/
theorem exists_piecewise_welander_periodicOrbit :
    ∃ T : ℝ, 0 < T ∧
      ∃ z : ℝ → EuclideanSpace ℝ (Fin 2),
        IsPiecewiseFilippovSol (1 / 10) 1 (219 / 1000) (-17 / 100) z ∧
        IsFilippovWelanderSol (1 / 10) 1 (219 / 1000) (-17 / 100) z ∧
        (∀ t : ℝ, z (t + T) = z t) ∧
        (∃ t₂ : ℝ, z t₂ ∈ piecewiseR2 (-17 / 100)) ∧
        (∃ t₁ : ℝ, z t₁ ∈ piecewiseR1 (-17 / 100)) ∧
        (∃ s₁ ∈ Set.Ico 0 T, ∃ s₂ ∈ Set.Ico 0 T,
          s₁ ≠ s₂ ∧ z s₁ ∈ switchingLine (-17 / 100) ∧
          z s₂ ∈ switchingLine (-17 / 100)) := by
  obtain ⟨x₀, hx₀, hfix⟩ := exists_fixedPt_poincareReturnX
  have hr2 := r2_segment_properties hx₀.1
  have hr1 := r1_segment_properties hx₀.1 hx₀.2 hfix
  rcases hr2 with ⟨_, _, hT₂_pos, hseg2_end, hseg2_R2⟩
  rcases hr1 with ⟨_, _, hT₁_pos, hseg1_end, hseg1_R1⟩
  let T₂ : ℝ := -Real.log (r2ReturnS x₀)
  let T₁ : ℝ := -10 * Real.log (r1ExitU (r2ExitX x₀))
  let T : ℝ := T₂ + T₁
  have hT_pos : 0 < T := add_pos hT₂_pos hT₁_pos
  let z₀ : EuclideanSpace ℝ (Fin 2) := vec2 x₀ (x₀ - 17 / 100)
  let z₁ : EuclideanSpace ℝ (Fin 2) := vec2 (r2ExitX x₀) (r2ExitX x₀ - 17 / 100)
  let seg2 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ linearFlow 1 (219 / 1000) t z₀
  let seg1 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ linearFlow (1 / 10) (219 / 1000) (t - T₂) z₁
  let zBase : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t ≤ T₂ then seg2 t else seg1 t
  have hseg2_cont : Continuous seg2 :=
    (continuous_linearFlow 1 (219 / 1000)).comp (continuous_id.prodMk continuous_const)
  have hseg1_cont : Continuous seg1 :=
    (continuous_linearFlow (1 / 10) (219 / 1000)).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hjoin : seg2 T₂ = seg1 T₂ := by
    dsimp [seg2, seg1, z₀, z₁, T₂]
    rw [sub_self, linearFlow_zero]
    exact hseg2_end
  have hzBase_cont : Continuous zBase := hseg2_cont.if_le hseg1_cont continuous_id continuous_const
    fun _ hx ↦ by rw [hx]; exact hjoin
  have hzBase_0 : zBase 0 = z₀ := by
    dsimp [zBase, seg2, z₀]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hT₂_pos.le).elim, linearFlow_zero]
  have hzBase_T : zBase T = z₀ := by
    dsimp [zBase, seg1, z₁, z₀, T, T₁]
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith [hT₁_pos], add_sub_cancel_left]
    exact hseg1_end
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ zBase (t - (⌊t / T⌋ : ℝ) * T)
  have hz_per : ∀ t : ℝ, z (t + T) = z t := fun t ↦ by
    dsimp [z]
    have hdiv : (t + T) / T = t / T + 1 := by
      rw [add_div, div_self hT_pos.ne']
    rw [hdiv, Int.floor_add_one]
    push_cast
    ring_nf
  have hrem_Ico : ∀ t : ℝ, t - (⌊t / T⌋ : ℝ) * T ∈ Set.Ico 0 T := fun t ↦ by
    refine ⟨?_, ?_⟩
    · have hk := (le_div_iff₀ hT_pos).mp (Int.floor_le (t / T))
      linarith
    · have hk := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (t / T))
      linarith
  have hz_eq_shift : ∀ k : ℤ, ∀ t ∈ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T),
      z t = zBase (t - (k : ℝ) * T) := by
    intro k t ht
    have hfl : ⌊t / T⌋ = k := by
      rw [Int.floor_eq_iff]
      exact ⟨(le_div_iff₀ hT_pos).mpr ht.1, (div_lt_iff₀ hT_pos).mpr ht.2⟩
    dsimp [z]
    rw [hfl]
  have hz_cont : Continuous z := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let k : ℤ := ⌊t₀ / T⌋
    have hr₀ := hrem_Ico t₀
    rcases eq_or_lt_of_le hr₀.1 with hzero | hpos
    · have ht₀_eq : t₀ = (k : ℝ) * T := by linarith
      have hright : Tendsto z (𝓝[≥] t₀) (𝓝 (zBase 0)) := by
        have hev : z =ᶠ[𝓝[≥] t₀] fun t ↦ zBase (t - (k : ℝ) * T) := by
          refine Filter.mem_of_superset
            (Ico_mem_nhdsGE (by linarith [ht₀_eq, hT_pos] : t₀ < ((k : ℝ) + 1) * T)) ?_
          intro t ht
          exact hz_eq_shift k t ⟨ht₀_eq ▸ ht.1, ht.2⟩
        have hlim : Tendsto (fun t ↦ zBase (t - (k : ℝ) * T)) (𝓝[≥] t₀) (𝓝 (zBase 0)) := by
          have hsub : t₀ - (k : ℝ) * T = 0 := by linarith
          rw [← hsub]
          exact (hzBase_cont.continuousAt.tendsto.comp
            (tendsto_id.sub tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
        exact hlim.congr' hev.symm
      have hleft : Tendsto z (𝓝[<] t₀) (𝓝 (zBase 0)) := by
        have hev : z =ᶠ[𝓝[<] t₀] fun t ↦ zBase (t - (((k - 1 : ℤ) : ℝ)) * T) := by
          refine Filter.mem_of_superset
            (Ioo_mem_nhdsLT (a := (((k - 1 : ℤ) : ℝ)) * T)
              (by push_cast; linarith [ht₀_eq, hT_pos])) ?_
          intro t ht
          refine hz_eq_shift (k - 1) t ⟨ht.1.le, ?_⟩
          push_cast
          linarith [ht.2, ht₀_eq]
        have hlim : Tendsto (fun t ↦ zBase (t - (((k - 1 : ℤ) : ℝ)) * T))
            (𝓝[<] t₀) (𝓝 (zBase 0)) := by
          have hsub : t₀ - (((k - 1 : ℤ) : ℝ)) * T = T := by
            push_cast
            linarith
          have hcont : ContinuousAt (fun t ↦ zBase (t - (((k - 1 : ℤ) : ℝ)) * T)) t₀ :=
            hzBase_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const)
          rw [hzBase_0, ← hzBase_T]
          conv_rhs => rw [← hsub]
          exact hcont.tendsto.mono_left nhdsWithin_le_nhds
        exact hlim.congr' hev.symm
      have hz_t₀ : z t₀ = zBase 0 := by
        dsimp [z]
        have hsub : t₀ - (⌊t₀ / T⌋ : ℝ) * T = 0 := by linarith
        rw [hsub]
      rw [ContinuousAt, hz_t₀, ← nhdsLT_sup_nhdsGE]
      exact hleft.sup hright
    · have hev : z =ᶠ[𝓝 t₀] fun t ↦ zBase (t - (k : ℝ) * T) := by
        refine Filter.mem_of_superset
          (Ioo_mem_nhds (a := (k : ℝ) * T) (b := ((k : ℝ) + 1) * T)
            (by dsimp [k]; linarith) (by dsimp [k]; linarith [hr₀.2])) ?_
        intro t ht
        exact hz_eq_shift k t ⟨ht.1.le, ht.2⟩
      have hlim : ContinuousAt (fun t ↦ zBase (t - (k : ℝ) * T)) t₀ :=
        hzBase_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const)
      exact hlim.congr_of_eventuallyEq hev
  have hz_at_r2_branch : ∀ t : ℝ, t - (⌊t / T⌋ : ℝ) * T ∈ Set.Ioo 0 T₂ →
      HasDerivAt z (linearWelanderField 1 (219 / 1000) (z t)) t := by
    intro t hr
    let k : ℤ := ⌊t / T⌋
    have hr_k : t - (k : ℝ) * T ∈ Set.Ioo 0 T₂ := hr
    have hev : z =ᶠ[𝓝 t] fun s ↦ seg2 (s - (k : ℝ) * T) := by
      refine Filter.mem_of_superset
        (Ioo_mem_nhds (a := (k : ℝ) * T) (b := (k : ℝ) * T + T₂)
          (by linarith [hr_k.1]) (by linarith [hr_k.2])) ?_
      intro s hs
      change z s = seg2 (s - (k : ℝ) * T)
      have hsh := hz_eq_shift k s ⟨hs.1.le, by linarith [hs.2, hT₁_pos]⟩
      rw [hsh]
      dsimp [zBase]
      exact ite_eq_left_iff.mpr fun h ↦ by linarith [hs.2]
    have hd : HasDerivAt (fun s ↦ seg2 (s - (k : ℝ) * T))
        (linearWelanderField 1 (219 / 1000) (seg2 (t - (k : ℝ) * T))) t := by
      dsimp [seg2]
      have hc := (hasDerivAt_linearFlow one_ne_zero (by norm_num) (219 / 1000)
        (t - (k : ℝ) * T) z₀).scomp t ((hasDerivAt_id' t).sub_const ((k : ℝ) * T))
      exact hc.congr_deriv (one_smul ℝ _)
    have hzt : z t = seg2 (t - (k : ℝ) * T) := hev.self_of_nhds
    rw [hzt]
    exact hd.congr_of_eventuallyEq hev
  have hz_at_r1_branch : ∀ t : ℝ, t - (⌊t / T⌋ : ℝ) * T ∈ Set.Ioo T₂ T →
      HasDerivAt z (linearWelanderField (1 / 10) (219 / 1000) (z t)) t := by
    intro t hr
    let k : ℤ := ⌊t / T⌋
    have hr_k : t - (k : ℝ) * T ∈ Set.Ioo T₂ T := hr
    have hev : z =ᶠ[𝓝 t] fun s ↦ seg1 (s - (k : ℝ) * T) := by
      refine Filter.mem_of_superset
        (Ioo_mem_nhds (a := (k : ℝ) * T + T₂) (b := ((k : ℝ) + 1) * T)
          (by linarith [hr_k.1]) (by linarith [hr_k.2])) ?_
      intro s hs
      change z s = seg1 (s - (k : ℝ) * T)
      have hsh := hz_eq_shift k s ⟨by linarith [hs.1, hT₂_pos], hs.2⟩
      rw [hsh]
      dsimp [zBase]
      exact ite_eq_right_iff.mpr fun h ↦ by linarith [hs.1]
    have hd : HasDerivAt (fun s ↦ seg1 (s - (k : ℝ) * T))
        (linearWelanderField (1 / 10) (219 / 1000) (seg1 (t - (k : ℝ) * T))) t := by
      dsimp [seg1]
      have hc := (hasDerivAt_linearFlow (κ := 1 / 10) (by norm_num) (by norm_num) (219 / 1000)
        (t - (k : ℝ) * T - T₂) z₁).scomp t
        (((hasDerivAt_id' t).sub_const ((k : ℝ) * T)).sub_const T₂)
      exact hc.congr_deriv (one_smul ℝ _)
    have hzt : z t = seg1 (t - (k : ℝ) * T) := hev.self_of_nhds
    rw [hzt]
    exact hd.congr_of_eventuallyEq hev
  have hpw : IsPiecewiseFilippovSol (1 / 10) 1 (219 / 1000) (-17 / 100) z := by
    refine ⟨hz_cont, ?_, ?_⟩
    · intro t ht
      have hr := hrem_Ico t
      have hnot_le : ¬ (t - (⌊t / T⌋ : ℝ) * T ≤ T₂) := by
        intro hle
        rcases eq_or_lt_of_le hr.1 with h0 | hpos
        · have hz_eq : z t = z₀ := by dsimp [z]; rw [← h0, hzBase_0]
          rw [hz_eq, mem_piecewiseR1_iff] at ht
          dsimp [z₀] at ht
          linarith
        · rcases eq_or_lt_of_le hle with hT₂ | hlt
          · have hz_eq : z t = seg2 T₂ := by
              dsimp [z, zBase]; rw [hT₂]; split_ifs with h; · rfl
              · exact (h le_rfl).elim
            dsimp [seg2, z₀] at hz_eq
            rw [hz_eq, hseg2_end, mem_piecewiseR1_iff] at ht
            simp only [vec2_apply_zero, vec2_apply_one] at ht
            linarith
          · have hz_eq : z t = seg2 (t - (⌊t / T⌋ : ℝ) * T) := by
              dsimp [z, zBase]; split_ifs; rfl
            have hR2 := hseg2_R2 (t - (⌊t / T⌋ : ℝ) * T) ⟨hpos, hlt⟩
            dsimp [seg2, z₀] at hz_eq
            rw [← hz_eq] at hR2
            rw [mem_piecewiseR1_iff] at ht
            rw [mem_piecewiseR2_iff] at hR2
            linarith
      exact hz_at_r1_branch t ⟨lt_of_not_ge hnot_le, hr.2⟩
    · intro t ht
      have hr := hrem_Ico t
      have hlt_T₂ : t - (⌊t / T⌋ : ℝ) * T < T₂ := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with hT₂ | hgt
        · have hz_eq : z t = seg2 T₂ := by
            dsimp [z, zBase]; rw [← hT₂]; split_ifs with h; · rfl
            · exact (h le_rfl).elim
          dsimp [seg2, z₀] at hz_eq
          rw [hz_eq, hseg2_end, mem_piecewiseR2_iff] at ht
          simp only [vec2_apply_zero, vec2_apply_one] at ht
          linarith
        · have hz_eq : z t = seg1 (t - (⌊t / T⌋ : ℝ) * T) := by
            dsimp [z, zBase]; split_ifs with h; · linarith
            · rfl
          have hR1 := hseg1_R1 (t - (⌊t / T⌋ : ℝ) * T - T₂) ⟨sub_pos.mpr hgt, by linarith [hr.2]⟩
          dsimp [seg1, z₁] at hz_eq
          rw [← hz_eq] at hR1
          rw [mem_piecewiseR1_iff] at hR1
          rw [mem_piecewiseR2_iff] at ht
          linarith
      have hpos : 0 < t - (⌊t / T⌋ : ℝ) * T := by
        refine lt_of_le_of_ne hr.1 fun h0 ↦ ?_
        have hz_eq : z t = z₀ := by dsimp [z]; rw [← h0, hzBase_0]
        rw [hz_eq, mem_piecewiseR2_iff] at ht
        dsimp [z₀] at ht
        linarith
      exact hz_at_r2_branch t ⟨hpos, hlt_T₂⟩
  have hlip_z : ∃ K : NNReal, LipschitzWith K z := by
    obtain ⟨C₂, hC₂_nn, hK₂⟩ := lipschitzOnWith_linearFlow_Icc (κ := 1) (μ := 219 / 1000)
      (b := T₂) (by norm_num) (by norm_num) z₀
    obtain ⟨C₁, hC₁_nn, hK₁⟩ := lipschitzOnWith_linearFlow_Icc (κ := 1 / 10) (μ := 219 / 1000)
      (b := T) (by norm_num) (by norm_num) z₁
    let C : ℝ := max C₂ C₁
    have hC_nn : 0 ≤ C := le_max_of_le_left hC₂_nn
    let K : NNReal := Real.toNNReal C
    have hK_coe : (K : ℝ) = C := Real.coe_toNNReal C hC_nn
    have hK₂_le : (Real.toNNReal C₂ : ℝ) ≤ (K : ℝ) := by
      rw [Real.coe_toNNReal C₂ hC₂_nn, hK_coe]
      exact le_max_left C₂ C₁
    have hK₁_le : (Real.toNNReal C₁ : ℝ) ≤ (K : ℝ) := by
      rw [Real.coe_toNNReal C₁ hC₁_nn, hK_coe]
      exact le_max_right C₂ C₁
    have hzBase_lip : LipschitzOnWith K zBase (Set.Icc 0 T) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro u hu v hv
      rcases le_total u T₂ with hu2 | hu1 <;> rcases le_total v T₂ with hv2 | hv1
      · have heq_u : zBase u = linearFlow 1 (219 / 1000) (u - 0) z₀ := by
          dsimp [zBase, seg2]; rw [sub_zero]; split_ifs with h; · rfl
          · exact (h hu2).elim
        have heq_v : zBase v = linearFlow 1 (219 / 1000) (v - 0) z₀ := by
          dsimp [zBase, seg2]; rw [sub_zero]; split_ifs with h; · rfl
          · exact (h hv2).elim
        rw [heq_u, heq_v]
        exact (hK₂.dist_le_mul u ⟨hu.1, hu2⟩ v ⟨hv.1, hv2⟩).trans
          (mul_le_mul_of_nonneg_right hK₂_le dist_nonneg)
      · have heq_u : zBase u = linearFlow 1 (219 / 1000) (u - 0) z₀ := by
          dsimp [zBase, seg2]; rw [sub_zero]; split_ifs with h; · rfl
          · exact (h hu2).elim
        have heq_T₂a : zBase T₂ = linearFlow 1 (219 / 1000) (T₂ - 0) z₀ := by
          dsimp [zBase, seg2]; rw [sub_zero]; split_ifs with h; · rfl
          · exact (h le_rfl).elim
        have heq_T₂b : zBase T₂ = linearFlow (1 / 10) (219 / 1000) (T₂ - T₂) z₁ := by
          dsimp [zBase]; split_ifs with h; · exact hjoin
          · exact (h le_rfl).elim
        have heq_v : zBase v = linearFlow (1 / 10) (219 / 1000) (v - T₂) z₁ := by
          rcases eq_or_lt_of_le hv1 with rfl | hv1_gt
          · exact heq_T₂b
          · dsimp [zBase, seg1]; split_ifs with h; · linarith
            · rfl
        have hd1 : dist (zBase u) (zBase T₂) ≤ (K : ℝ) * (T₂ - u) := by
          rw [heq_u, heq_T₂a]
          have h := (hK₂.dist_le_mul u ⟨hu.1, hu2⟩ T₂ ⟨hT₂_pos.le, le_rfl⟩).trans
            (mul_le_mul_of_nonneg_right hK₂_le dist_nonneg)
          rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu2), neg_sub] at h
        have hd2 : dist (zBase T₂) (zBase v) ≤ (K : ℝ) * (v - T₂) := by
          rw [heq_T₂b, heq_v]
          have h := (hK₁.dist_le_mul T₂ ⟨le_rfl, by linarith [hT₁_pos]⟩ v ⟨hv1, hv.2⟩).trans
            (mul_le_mul_of_nonneg_right hK₁_le dist_nonneg)
          rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv1), neg_sub] at h
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hu2.trans hv1)), neg_sub]
        calc dist (zBase u) (zBase v)
            ≤ dist (zBase u) (zBase T₂) + dist (zBase T₂) (zBase v) := dist_triangle _ _ _
          _ ≤ (K : ℝ) * (T₂ - u) + (K : ℝ) * (v - T₂) := add_le_add hd1 hd2
          _ = (K : ℝ) * (v - u) := by ring
      · have heq_v : zBase v = linearFlow 1 (219 / 1000) (v - 0) z₀ := by
          dsimp [zBase, seg2]; rw [sub_zero]; split_ifs with h; · rfl
          · exact (h hv2).elim
        have heq_T₂a : zBase T₂ = linearFlow 1 (219 / 1000) (T₂ - 0) z₀ := by
          dsimp [zBase, seg2]; rw [sub_zero]; split_ifs with h; · rfl
          · exact (h le_rfl).elim
        have heq_T₂b : zBase T₂ = linearFlow (1 / 10) (219 / 1000) (T₂ - T₂) z₁ := by
          dsimp [zBase]; split_ifs with h; · exact hjoin
          · exact (h le_rfl).elim
        have heq_u : zBase u = linearFlow (1 / 10) (219 / 1000) (u - T₂) z₁ := by
          rcases eq_or_lt_of_le hu1 with rfl | hu1_gt
          · exact heq_T₂b
          · dsimp [zBase, seg1]; split_ifs with h; · linarith
            · rfl
        have hd1 : dist (zBase u) (zBase T₂) ≤ (K : ℝ) * (u - T₂) := by
          rw [heq_u, heq_T₂b]
          have h := (hK₁.dist_le_mul u ⟨hu1, hu.2⟩ T₂ ⟨le_rfl, by linarith [hT₁_pos]⟩).trans
            (mul_le_mul_of_nonneg_right hK₁_le dist_nonneg)
          rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu1)] at h
        have hd2 : dist (zBase T₂) (zBase v) ≤ (K : ℝ) * (T₂ - v) := by
          rw [heq_T₂a, heq_v]
          have h := (hK₂.dist_le_mul T₂ ⟨hT₂_pos.le, le_rfl⟩ v ⟨hv.1, hv2⟩).trans
            (mul_le_mul_of_nonneg_right hK₂_le dist_nonneg)
          rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv2)] at h
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hv2.trans hu1))]
        calc dist (zBase u) (zBase v)
            ≤ dist (zBase u) (zBase T₂) + dist (zBase T₂) (zBase v) := dist_triangle _ _ _
          _ ≤ (K : ℝ) * (u - T₂) + (K : ℝ) * (T₂ - v) := add_le_add hd1 hd2
          _ = (K : ℝ) * (u - v) := by ring
      · have heq_u : zBase u = linearFlow (1 / 10) (219 / 1000) (u - T₂) z₁ := by
          rcases eq_or_lt_of_le hu1 with rfl | hu1_gt
          · dsimp [zBase]; split_ifs with h; · exact hjoin
            · exact (h le_rfl).elim
          · dsimp [zBase, seg1]; split_ifs with h; · linarith
            · rfl
        have heq_v : zBase v = linearFlow (1 / 10) (219 / 1000) (v - T₂) z₁ := by
          rcases eq_or_lt_of_le hv1 with rfl | hv1_gt
          · dsimp [zBase]; split_ifs with h; · exact hjoin
            · exact (h le_rfl).elim
          · dsimp [zBase, seg1]; split_ifs with h; · linarith
            · rfl
        rw [heq_u, heq_v]
        exact (hK₁.dist_le_mul u ⟨hu1, hu.2⟩ v ⟨hv1, hv.2⟩).trans
          (mul_le_mul_of_nonneg_right hK₁_le dist_nonneg)
    have hstep : ∀ k : ℤ, ∀ u v : ℝ, u ∈ Set.Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) →
        v ∈ Set.Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) →
        dist (z u) (z v) ≤ (K : ℝ) * dist u v := by
      intro k u v hu hv
      have hzu : z u = zBase (u - (k : ℝ) * T) := by
        rcases lt_or_eq_of_le hu.2 with hlt | heq
        · exact hz_eq_shift k u ⟨hu.1, hlt⟩
        · have hshift : u = ((k + 1 : ℤ) : ℝ) * T := by push_cast; exact heq
          have h1 := hz_eq_shift (k + 1) u ⟨by linarith [hshift],
            by push_cast; linarith [hshift, hT_pos]⟩
          have hsub : u - ((k + 1 : ℤ) : ℝ) * T = 0 := by linarith
          have hsub' : u - (k : ℝ) * T = T := by linarith
          rw [h1, hsub, hsub', hzBase_0, hzBase_T]
      have hzv : z v = zBase (v - (k : ℝ) * T) := by
        rcases lt_or_eq_of_le hv.2 with hlt | heq
        · exact hz_eq_shift k v ⟨hv.1, hlt⟩
        · have hshift : v = ((k + 1 : ℤ) : ℝ) * T := by push_cast; exact heq
          have h1 := hz_eq_shift (k + 1) v ⟨by linarith [hshift],
            by push_cast; linarith [hshift, hT_pos]⟩
          have hsub : v - ((k + 1 : ℤ) : ℝ) * T = 0 := by linarith
          have hsub' : v - (k : ℝ) * T = T := by linarith
          rw [h1, hsub, hsub', hzBase_0, hzBase_T]
      rw [hzu, hzv]
      have hd := hzBase_lip.dist_le_mul (u - (k : ℝ) * T) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        (v - (k : ℝ) * T) ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rwa [dist_sub_right] at hd
    have hmono_k : ∀ n : ℕ, ∀ u v : ℝ, u ≤ v →
        v - u ≤ ((n : ℝ) + 1) * T → dist (z u) (z v) ≤ (K : ℝ) * (v - u) := by
      intro n
      induction n with
      | zero =>
        intro u v huv hspan
        let k : ℤ := ⌊u / T⌋
        have hu_lo : (k : ℝ) * T ≤ u := (le_div_iff₀ hT_pos).mp (Int.floor_le (u / T))
        have hu_hi : u < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (u / T))
        rcases le_total v (((k : ℝ) + 1) * T) with hv_le | hv_gt
        · have hd := hstep k u v ⟨hu_lo, hu_hi.le⟩ ⟨hu_lo.trans huv, hv_le⟩
          rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at hd
        · let m : ℝ := ((k : ℝ) + 1) * T
          have hspan0 : v - u ≤ T := by
            simpa only [Nat.cast_zero, zero_add, one_mul] using hspan
          have hcast : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          have hm_eq : m = ((k + 1 : ℤ) : ℝ) * T := by dsimp [m]; rw [hcast]
          have hv_hi : v ≤ (((k + 1 : ℤ) : ℝ) + 1) * T := by
            rw [hcast]
            linarith [hu_lo, hspan0]
          have hm_mem : m ∈ Set.Icc (((k + 1 : ℤ) : ℝ) * T) ((((k + 1 : ℤ) : ℝ) + 1) * T) :=
            ⟨hm_eq.symm.le, by rw [hcast]; dsimp [m]; linarith [hT_pos]⟩
          have hv_mem : v ∈ Set.Icc (((k + 1 : ℤ) : ℝ) * T) ((((k + 1 : ℤ) : ℝ) + 1) * T) :=
            ⟨hm_eq ▸ hv_gt, hv_hi⟩
          have hd1 := hstep k u m ⟨hu_lo, hu_hi.le⟩ ⟨hu_lo.trans hu_hi.le, le_rfl⟩
          have hd2 := hstep (k + 1) m v hm_mem hv_mem
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_hi.le), neg_sub] at hd1
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv_gt), neg_sub] at hd2
          calc dist (z u) (z v)
              ≤ dist (z u) (z m) + dist (z m) (z v) := dist_triangle _ _ _
            _ ≤ (K : ℝ) * (m - u) + (K : ℝ) * (v - m) := add_le_add hd1 hd2
            _ = (K : ℝ) * (v - u) := by ring
      | succ n ih =>
        intro u v huv hspan
        rcases le_total (v - u) (((n : ℝ) + 1) * T) with hle | hgt
        · exact ih u v huv hle
        · let m : ℝ := u + ((n : ℝ) + 1) * T
          have hum : u ≤ m := by
            dsimp [m]; linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * T by positivity]
          have hmv : m ≤ v := by dsimp [m]; linarith
          have hspan' : v - u ≤ ((n : ℝ) + 1) * T + T := by
            simp only [Nat.cast_add, Nat.cast_one] at hspan
            linarith
          have hmv_span : v - m ≤ ((n : ℝ) + 1) * T := by
            dsimp [m]
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) * T := by positivity
            have h2 : v - u ≤ (((n : ℝ) + 1) * T) + ((n : ℝ) + 1) * T := by linarith [hspan']
            linarith
          have hd1 := ih u m hum (by dsimp [m]; linarith)
          have hd2 := ih m v hmv hmv_span
          calc dist (z u) (z v)
              ≤ dist (z u) (z m) + dist (z m) (z v) := dist_triangle _ _ _
            _ ≤ (K : ℝ) * (m - u) + (K : ℝ) * (v - m) := add_le_add hd1 hd2
            _ = (K : ℝ) * (v - u) := by ring
    refine ⟨K, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rcases le_total u v with huv | hvu
    · obtain ⟨n, hn⟩ := exists_nat_gt ((v - u) / T)
      have hspan : v - u ≤ ((n : ℝ) + 1) * T := by
        have hlt := (div_lt_iff₀ hT_pos).mp hn
        linarith
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
      exact hmono_k n u v huv hspan
    · obtain ⟨n, hn⟩ := exists_nat_gt ((u - v) / T)
      have hspan : u - v ≤ ((n : ℝ) + 1) * T := by
        have hlt := (div_lt_iff₀ hT_pos).mp hn
        linarith
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hmono_k n v u hvu hspan
  have hfil : IsFilippovWelanderSol (1 / 10) 1 (219 / 1000) (-17 / 100) z := by
    obtain ⟨K, (hK : LipschitzWith K z)⟩ := hlip_z
    refine ⟨hz_cont,
      fun a b ↦ (hK.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval, ?_⟩
    let bad : Set ℝ := (⋃ k : ℤ, {(k : ℝ) * T}) ∪ (⋃ k : ℤ, {(k : ℝ) * T + T₂})
    have hbad_null : volume bad = 0 := by
      have hc : bad.Countable :=
        (Set.countable_iUnion fun k : ℤ ↦ Set.countable_singleton _).union
          (Set.countable_iUnion fun k : ℤ ↦ Set.countable_singleton _)
      exact hc.measure_zero volume
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hbad_null
    by_contra hnot_bad
    simp only [bad, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, not_or,
      not_exists] at hnot_bad
    let k : ℤ := ⌊t / T⌋
    have hr := hrem_Ico t
    have hne0 : t - (k : ℝ) * T ≠ 0 := fun h ↦ hnot_bad.1 k (by linarith)
    have hneT₂ : t - (k : ℝ) * T ≠ T₂ := fun h ↦ hnot_bad.2 k (by linarith)
    rcases lt_trichotomy (t - (k : ℝ) * T) T₂ with hlt | heq | hgt
    · have hmemR2 : z t ∈ piecewiseR2 (-17 / 100) := by
        have heq_t : z t = seg2 (t - (k : ℝ) * T) := by
          dsimp [z, zBase]; split_ifs with h; · rfl
          · exact (h hlt.le).elim
        rw [heq_t]
        exact hseg2_R2 (t - (k : ℝ) * T) ⟨lt_of_le_of_ne hr.1 hne0.symm, hlt⟩
      have hderiv := hz_at_r2_branch t ⟨lt_of_le_of_ne hr.1 hne0.symm, hlt⟩
      apply ht
      refine ⟨linearWelanderField 1 (219 / 1000) (z t), ?_, hderiv⟩
      rw [filippovWelanderSet_of_mem_piecewiseR2 hmemR2]
      exact Set.mem_singleton _
    · exact hneT₂ heq
    · have hmemR1 : z t ∈ piecewiseR1 (-17 / 100) := by
        have heq_t : z t = seg1 (t - (k : ℝ) * T) := by
          dsimp [z, zBase]; split_ifs with h; · linarith
          · rfl
        rw [heq_t]
        exact hseg1_R1 (t - (k : ℝ) * T - T₂) ⟨sub_pos.mpr hgt, by linarith [hr.2]⟩
      have hderiv := hz_at_r1_branch t ⟨hgt, hr.2⟩
      apply ht
      refine ⟨linearWelanderField (1 / 10) (219 / 1000) (z t), ?_, hderiv⟩
      rw [filippovWelanderSet_of_mem_piecewiseR1 hmemR1]
      exact Set.mem_singleton _
  have hz_R2 : z (T₂ / 2) ∈ piecewiseR2 (-17 / 100) := by
    have hfl : ⌊(T₂ / 2) / T⌋ = 0 := by
      rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
      exact ⟨div_nonneg (by linarith [hT₂_pos]) hT_pos.le,
        by rw [div_lt_iff₀ hT_pos]; linarith⟩
    have heq : z (T₂ / 2) = seg2 (T₂ / 2) := by
      dsimp [z, zBase]
      rw [hfl, Int.cast_zero, zero_mul, sub_zero]
      split_ifs with h
      · rfl
      · linarith [hT₂_pos]
    rw [heq]
    exact hseg2_R2 (T₂ / 2) ⟨by linarith, by linarith⟩
  have hz_R1 : z (T₂ + T₁ / 2) ∈ piecewiseR1 (-17 / 100) := by
    have hfl : ⌊(T₂ + T₁ / 2) / T⌋ = 0 := by
      rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
      exact ⟨div_nonneg (by linarith [hT₂_pos, hT₁_pos]) hT_pos.le,
        by rw [div_lt_iff₀ hT_pos]; dsimp [T]; linarith⟩
    have heq : z (T₂ + T₁ / 2) = seg1 (T₂ + T₁ / 2) := by
      dsimp [z, zBase]
      rw [hfl, Int.cast_zero, zero_mul, sub_zero]
      split_ifs with h
      · linarith [hT₁_pos]
      · rfl
    rw [heq]
    dsimp [seg1]
    rw [add_sub_cancel_left]
    exact hseg1_R1 (T₁ / 2) ⟨by linarith, by linarith⟩
  exact ⟨T, hT_pos, z, hpw, hfil, hz_per, ⟨T₂ / 2, hz_R2⟩, ⟨T₂ + T₁ / 2, hz_R1⟩,
    exists_two_switchingLine_crossings hT_pos hz_cont hz_per ⟨T₂ + T₁ / 2, hz_R1⟩ ⟨T₂ / 2, hz_R2⟩⟩

end PiecewiseOrbitWitness

end Papers.arxiv_2406_00646
