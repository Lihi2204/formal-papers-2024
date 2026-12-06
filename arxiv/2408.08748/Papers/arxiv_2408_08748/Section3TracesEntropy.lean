module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3VanishingViscosity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Section 3 (Part IV): Initial Trace, Oleinik Entropy Jump, Repaired BLN Condition, and Theorem 3.1

This module establishes the initial trace (1.2), one-sided Oleinik semiconcavity and entropy jump
inequality `u(x-, t) ≥ u(x+, t)`, the repaired Bardos–le Roux–Nédélec (BLN) boundary condition at
`x = 0+`, and the full packaged Theorem 3.1 (`main.tex`, lines 662–688, 734–837), including
existence of the parabolic/Hopf–Cole solutions `(u^ε, σ^ε)` from `(3.1)`–`(3.2)`/`(3.18)` and
vanishing-viscosity convergence `lim_{ε→0+} (u^ε, σ^ε) = (u, σ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff

/-! ### 3.10 Initial trace (1.2), Oleinik entropy jump, and repaired BLN boundary condition -/

/-- **Potential initial trace (`main.tex`, lines 625–633, 686–687)**: for every `x₀ > 0`, as
`(x, t) → (x₀, 0^+)` in `quarterPlane`, `variationalPotential k j u₀ u_b x t →
initialPotential k j u₀ x₀`. -/
theorem variationalPotential_tendsto_initialPotential {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ variationalPotential k j u₀ u_b p.1 p.2)
      (𝓝[quarterPlane] (x₀, 0)) (𝓝 (initialPotential k j u₀ x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuous_boundaryEnergyDensity (k := k) (j := j) hub).continuousOn
  set C_b := boundaryEnergyDensity k j u_b s_max + 1
  have hCb_pos : 0 < C_b := by
    dsimp only [C_b]
    have hbed0 := isMaxOn_iff.mp hs_max 0 ⟨le_rfl, zero_le_one⟩
    linarith [boundaryEnergyDensity_nonneg k j u_b 0]
  set L₀ := M₀ + |k| + 1
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; linarith [hu₀.1, abs_nonneg k]
  -- Choose `δ` small enough that boundary paths at `t < δ` and `|x - x₀| < x₀ / 2` have huge action
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = min (min 1 (x₀ / 2))
    (min (ε / (4 * L₀))
      (min (ε / (2 * L₀ ^ 2))
        ((x₀ / 2) ^ 2 / (4 * (|initialPotential k j u₀ 0| + |initialPotential k j u₀ x₀| +
          C_b + 1))))) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    exact lt_min (lt_min zero_lt_one (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδ_1 : δ ≤ 1 := by
    rw [hδ_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_x0 : δ ≤ x₀ / 2 := by
    rw [hδ_def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_L1 : δ ≤ ε / (4 * L₀) := by
    rw [hδ_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_L2 : δ ≤ ε / (2 * L₀ ^ 2) := by
    rw [hδ_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_Cb : δ ≤ (x₀ / 2) ^ 2 /
      (4 * (|initialPotential k j u₀ 0| + |initialPotential k j u₀ x₀| + C_b + 1)) := by
    rw [hδ_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hdx, hdt⟩ := hdist
  rw [Real.dist_eq] at hdx hdt ⊢
  rw [sub_zero, abs_of_pos ht] at hdt
  have ht_le_1 : t ≤ 1 := le_trans hdt.le hδ_1
  have hx_ge : x₀ / 2 ≤ x := by linarith [(abs_lt.mp hdx).1]
  -- Upper bound: test `y = x` (`A(x, x, t) = 0`)
  have hU_le_Ux : variationalPotential k j u₀ u_b x t ≤ initialPotential k j u₀ x := by
    have hQ : combinedAction k j u_b x x t ≤ 0 := by
      refine le_trans (min_le_left _ _) ?_
      simp [interiorAction_def]
    have hcs := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx hx.le ht
    linarith
  have hUx_close : |initialPotential k j u₀ x - initialPotential k j u₀ x₀| < ε / 2 := by
    have hlip := abs_initialPotential_sub_le (k := k) (j := j) hu₀ hx₀.le hx.le
    have h1 : (M₀ + |k|) * |x - x₀| ≤ L₀ * |x - x₀| := by
      dsimp only [L₀]; nlinarith [abs_nonneg (x - x₀)]
    have h3 : L₀ * |x - x₀| < L₀ * (ε / (4 * L₀)) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hdx hδ_L1) hL₀_pos
    have h4 : L₀ * (ε / (4 * L₀)) = ε / 4 := by field_simp [hL₀_pos.ne']
    linarith
  -- Lower bound: take a minimizer `y ≥ 0` of `U(x, t)`
  obtain ⟨y, hy, hEq, _, _⟩ :=
    exists_minimizer_variationalPotential (k := k) (j := j) hu₀ hub hx ht
  rcases le_or_gt (interiorAction x y t) (boundaryMinAction k j u_b x y t) with hAB | hBA
  · -- Interior case: `U(x, t) = (x - y)^2 / (2 t) + U₀(y) ≥ U₀(x) - L₀^2 t / 2`
    have hU_val : variationalPotential k j u₀ u_b x t =
        (x - y) ^ 2 / (2 * t) + initialPotential k j u₀ y := by
      rw [← hEq, combinedAction_def, min_eq_left hAB, interiorAction_def]
    have hlip_xy := abs_initialPotential_sub_le (k := k) (j := j) hu₀ hx.le hy
    have hUy_ge : initialPotential k j u₀ x - L₀ * |y - x| ≤ initialPotential k j u₀ y := by
      have hl : (M₀ + |k|) * |y - x| ≤ L₀ * |y - x| := by
        dsimp only [L₀]; nlinarith [abs_nonneg (y - x)]
      linarith [(abs_le.mp hlip_xy).1]
    have hquad : -L₀ ^ 2 * t / 2 ≤ (x - y) ^ 2 / (2 * t) - L₀ * |y - x| := by
      have hsq : 0 ≤ (|y - x| - L₀ * t) ^ 2 / (2 * t) := by positivity
      have hid_q : (x - y) ^ 2 / (2 * t) - L₀ * |y - x| - (-L₀ ^ 2 * t / 2) =
          (|y - x| - L₀ * t) ^ 2 / (2 * t) := by
        have habs_sq : |y - x| ^ 2 = (x - y) ^ 2 := by rw [sq_abs]; ring
        field_simp [ht.ne']
        nlinarith [habs_sq]
      linarith
    have ht_small : L₀ ^ 2 * t / 2 < ε / 2 := by
      have h2 : t < ε / (2 * L₀ ^ 2) := lt_of_lt_of_le hdt hδ_L2
      have hm := (lt_div_iff₀ (by positivity : 0 < 2 * L₀ ^ 2)).mp h2
      linarith
    rw [abs_lt]
    constructor
    · linarith [(abs_lt.mp hUx_close).1]
    · linarith [(abs_lt.mp hUx_close).2]
  · -- Boundary case `B < A`: exit slope gives `x / (t - τ₂) = posPart(...) ≤ √(2 C_b)`, impossible!
    exfalso
    obtain ⟨τ₁, τ₂, hp, _, hBeq⟩ :=
      exists_minimizer_boundaryMinAction (k := k) (j := j) hub hx hy ht
    obtain ⟨_, hexit⟩ := boundaryMinimizer_strict_and_exitSlope hub hx hy ht hp hBeq hBA
    have ⟨hτ₁0, hτ₁₂, hτ₂t, _⟩ := hp
    dsimp only at hτ₁0 hτ₁₂ hτ₂t
    have hsq_exit : (x / (t - τ₂)) ^ 2 ≤ 2 * C_b := by
      rw [hexit]
      have hbed := isMaxOn_iff.mp hs_max τ₂ ⟨by linarith, by linarith⟩
      simp_rw [boundaryEnergyDensity_def] at hbed
      dsimp only [C_b]
      simp_rw [boundaryEnergyDensity_def]
      linarith
    have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
    have hx_div : (x₀ / 2) ^ 2 / t ^ 2 ≤ (x / (t - τ₂)) ^ 2 := by
      rw [div_pow x (t - τ₂) 2]
      have h1 : (x₀ / 2) ^ 2 ≤ x ^ 2 := sq_le_sq₀ (by positivity) hx.le |>.mpr hx_ge
      have h2 : (t - τ₂) ^ 2 ≤ t ^ 2 := sq_le_sq₀ htτ₂.le ht.le |>.mpr (by linarith)
      exact le_trans (div_le_div_of_nonneg_right h1 (by positivity))
        (div_le_div_of_nonneg_left (sq_nonneg x) (pow_pos htτ₂ 2) h2)
    have hδ_bound : t < (x₀ / 2) ^ 2 /
        (4 * (|initialPotential k j u₀ 0| + |initialPotential k j u₀ x₀| + C_b + 1)) :=
      lt_of_lt_of_le hdt hδ_Cb
    have ht_lt_1 : t ≤ 1 := ht_le_1
    have ht2_le_t : t ^ 2 ≤ t := by nlinarith
    have hgt : 2 * C_b < (x₀ / 2) ^ 2 / t ^ 2 := by
      rw [lt_div_iff₀ (pow_pos ht 2)]
      have hden_pos : 0 < 4 * (|initialPotential k j u₀ 0| +
          |initialPotential k j u₀ x₀| + C_b + 1) := by positivity
      have hm := (lt_div_iff₀ hden_pos).mp hδ_bound
      have hCb_nn : 0 ≤ |initialPotential k j u₀ 0| + |initialPotential k j u₀ x₀| := by positivity
      have hstep1 : 2 * C_b * t ^ 2 ≤ 2 * C_b * t :=
        mul_le_mul_of_nonneg_left ht2_le_t (by positivity)
      have hstep2 : 2 * C_b * t <
          t * (4 * (|initialPotential k j u₀ 0| + |initialPotential k j u₀ x₀| + C_b + 1)) := by
        rw [mul_comm (2 * C_b) t]
        exact mul_lt_mul_of_pos_left (by linarith) ht
      linarith
    linarith

/-- **Pointwise initial condition (1.2) (`main.tex`, lines 60–64, 686–687, 801–806)**: at every
point `x₀ > 0` where `u₀` is continuous, `(variationalVelocity, variationalStress)` converges to
`(u₀ x₀, levelSetStress k c j (u₀ x₀))` as `(x, t) → (x₀, 0^+)` along points of Fréchet
differentiability of `U`. -/
theorem variationalVelocity_tendsto_initial_at_continuousAt {k c M₀ : ℝ} {j : ℕ}
    {u₀ u_b : ℝ → ℝ} (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hcont : ContinuousAt u₀ x₀) :
    let D := {p : ℝ × ℝ | p ∈ quarterPlane ∧
      DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) p}
    Tendsto (fun p : ℝ × ℝ ↦ variationalVelocity k j u₀ u_b p.1 p.2)
      (𝓝[D] (x₀, 0)) (𝓝 (u₀ x₀)) ∧
    Tendsto (fun p : ℝ × ℝ ↦ variationalStress k c j u₀ u_b p.1 p.2)
      (𝓝[D] (x₀, 0)) (𝓝 (levelSetStress k c j (u₀ x₀))) := by
  set D := {p : ℝ × ℝ | p ∈ quarterPlane ∧
    DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) p}
  have hu_lim : Tendsto (fun p : ℝ × ℝ ↦ variationalVelocity k j u₀ u_b p.1 p.2)
      (𝓝[D] (x₀, 0)) (𝓝 (u₀ x₀)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set L := u₀ x₀ + (-1 : ℝ) ^ j * k
    set M_tot := M₀ + |k| + 1
    have hM_pos : 0 < M_tot := by dsimp only [M_tot]; linarith [hu₀.1, abs_nonneg k]
    -- Continuity of `u₀` at `x₀` gives `δ₀ > 0` where `|u₀ z - u₀ x₀| < ε / 3`
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont (ε / 3) (by positivity)
    obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      (continuous_boundaryEnergyDensity (k := k) (j := j) hub).continuousOn
    set M_b := Real.sqrt (2 * boundaryEnergyDensity k j u_b s_max) + 1
    have hMb_pos : 0 < M_b := by positivity
    obtain ⟨r₁, hr₁_def⟩ : ∃ r₁, r₁ = min δ₀ (x₀ / 2) := ⟨_, rfl⟩
    have hr₁_pos : 0 < r₁ := by rw [hr₁_def]; exact lt_min hδ₀_pos (by positivity)
    have hr₁_d0 : r₁ ≤ δ₀ := by rw [hr₁_def]; exact min_le_left _ _
    have hr₁_x0 : r₁ ≤ x₀ / 2 := by rw [hr₁_def]; exact min_le_right _ _
    obtain ⟨δ, hδ_def⟩ : ∃ δ, δ =
      min 1 (min (r₁ / 4) (min (r₁ / (8 * M_tot)) (x₀ / (4 * M_b)))) := ⟨_, rfl⟩
    have hδ_pos : 0 < δ := by
      rw [hδ_def]
      exact lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hδ_1 : δ ≤ 1 := by rw [hδ_def]; exact min_le_left _ _
    have hδ_r4 : δ ≤ r₁ / 4 := by
      rw [hδ_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_r8M : δ ≤ r₁ / (8 * M_tot) := by
      rw [hδ_def]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_Mb : δ ≤ x₀ / (4 * M_b) := by
      rw [hδ_def]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    refine ⟨δ, hδ_pos, ?_⟩
    rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hdiff⟩ hdist
    rw [Prod.dist_eq, max_lt_iff] at hdist
    obtain ⟨hdx, hdt⟩ := hdist
    rw [Real.dist_eq] at hdx hdt ⊢
    rw [sub_zero, abs_of_pos ht] at hdt
    have ht_le_1 : t ≤ 1 := le_trans hdt.le hδ_1
    have hx_ge : x₀ / 2 ≤ x := by linarith [(abs_lt.mp hdx).1]
    obtain ⟨y, hy, hEq, _, _⟩ :=
      exists_minimizer_variationalPotential (k := k) (j := j) hu₀ hub hx ht
    -- Rule out `B ≤ A` since `x ≥ x₀ / 2` and `t < x₀ / (4 M_b)`
    have hAB : interiorAction x y t < boundaryMinAction k j u_b x y t := by
      by_contra hnot
      push Not at hnot
      obtain ⟨τ₁, τ₂, hp, _, hBeq⟩ :=
        exists_minimizer_boundaryMinAction (k := k) (j := j) hub hx hy ht
      have ⟨hτ₁0, hτ₁₂, hτ₂t, _⟩ := hp
      dsimp only at hτ₁0 hτ₁₂ hτ₂t
      have hslope_le : x / (t - τ₂) ≤ M_b := by
        rcases lt_or_eq_of_le hnot with hBA | htie
        · obtain ⟨_, hexit⟩ := boundaryMinimizer_strict_and_exitSlope hub hx hy ht hp hBeq hBA
          rw [hexit]
          have hbed := isMaxOn_iff.mp hs_max τ₂ ⟨by linarith, by linarith⟩
          simp_rw [boundaryEnergyDensity_def] at hbed
          have hsq : (posPart (u_b τ₂ + (-1 : ℝ) ^ j * k)) ^ 2 ≤
              2 * boundaryEnergyDensity k j u_b s_max := by
            simp_rw [boundaryEnergyDensity_def]; linarith
          have hle_sqrt := Real.le_sqrt_of_sq_le hsq
          dsimp only [M_b]
          linarith
        · -- On ties `B = A`, `tie_minimizers_eq_zero_at_diff` gives `y = 0` and `τ₂ = 0`
          have htie_z := tie_minimizers_eq_zero_at_diff (k := k) (j := j)
            hu₀ hub hx ht hy hy hdiff hEq htie.symm.le hEq htie.le hp hBeq
          have hy0 := htie_z.1
          subst hy0
          have hU_le : x ^ 2 / (2 * t) + initialPotential k j u₀ 0 ≤
              initialPotential k j u₀ x := by
            have h1 : combinedAction k j u_b x 0 t + initialPotential k j u₀ 0 ≤
                initialPotential k j u₀ x := by
              rw [hEq]
              have hQx : combinedAction k j u_b x x t ≤ 0 :=
                le_trans (min_le_left _ _) (by simp [interiorAction_def])
              have hcs := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx hx.le ht
              linarith
            rw [combinedAction_def, min_eq_left htie.symm.le, interiorAction_def, sub_zero] at h1
            exact h1
          have hlip0 := abs_initialPotential_sub_le (k := k) (j := j) hu₀ (le_refl 0) hx.le
          rw [sub_zero, abs_of_pos hx] at hlip0
          have hdiff_U0 : initialPotential k j u₀ x - initialPotential k j u₀ 0 ≤ M_tot * x := by
            have : (M₀ + |k|) * x ≤ M_tot * x := by dsimp only [M_tot]; nlinarith
            linarith [(abs_le.mp hlip0).2]
          have hxt_le : x / (2 * t) ≤ M_tot := by
            have h1 : x ^ 2 / (2 * t) ≤ M_tot * x := by linarith
            have h2 := (div_le_iff₀ (by positivity : 0 < 2 * t)).mp h1
            rw [div_le_iff₀ (by positivity : 0 < 2 * t)]
            have hrew : x * x ≤ (M_tot * (2 * t)) * x := by
              linarith [show x ^ 2 = x * x by ring,
                show M_tot * x * (2 * t) = (M_tot * (2 * t)) * x by ring]
            exact le_of_mul_le_mul_right hrew hx
          have ht_small : t < r₁ / (8 * M_tot) := lt_of_lt_of_le hdt hδ_r8M
          have hr1_x : r₁ ≤ x := le_trans hr₁_x0 hx_ge
          have hbig : M_tot < x / (2 * t) := by
            rw [lt_div_iff₀ (by positivity : 0 < 2 * t)]
            have hm := (lt_div_iff₀ (by positivity : 0 < 8 * M_tot)).mp ht_small
            linarith
          linarith
      have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
      have ht_small : t < x₀ / (4 * M_b) := lt_of_lt_of_le hdt hδ_Mb
      have hx_le : x ≤ M_b * (t - τ₂) := (div_le_iff₀ htτ₂).mp hslope_le
      have hτ₂0 : 0 ≤ τ₂ := le_trans hτ₁0 hτ₁₂
      have hMbt : M_b * (t - τ₂) ≤ M_b * t :=
        mul_le_mul_of_nonneg_left (by linarith) hMb_pos.le
      have hm_small := (lt_div_iff₀ (by positivity : 0 < 4 * M_b)).mp ht_small
      linarith
    -- Now `A(x, y, t) < B(x, y, t)`, so `p(x, t) = (x - y) / t`
    have henv := variationalPotential_envelope_calculus (k := k) (j := j) hu₀ hub hx ht hdiff
    have hp_val : variationalSlope k j u₀ u_b x t = (x - y) / t :=
      (henv.1 y hy hEq hAB.le).1
    -- Bound `|y - x| ≤ 2 M_tot t` by comparing `y` against `x`
    have hyx_le : |y - x| ≤ 2 * M_tot * t := by
      have hU_le : (x - y) ^ 2 / (2 * t) + initialPotential k j u₀ y ≤
          initialPotential k j u₀ x := by
        have h1 : combinedAction k j u_b x y t + initialPotential k j u₀ y ≤
            initialPotential k j u₀ x := by
          rw [hEq]
          have hQx : combinedAction k j u_b x x t ≤ 0 :=
            le_trans (min_le_left _ _) (by simp [interiorAction_def])
          have hcs := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx hx.le ht
          linarith
        rwa [combinedAction_def, min_eq_left hAB.le, interiorAction_def] at h1
      have hlip_xy := abs_initialPotential_sub_le (k := k) (j := j) hu₀ hy hx.le
      have hdiff_U0 : initialPotential k j u₀ x - initialPotential k j u₀ y ≤
          M_tot * |y - x| := by
        rw [abs_sub_comm x y] at hlip_xy
        have : (M₀ + |k|) * |y - x| ≤ M_tot * |y - x| := by
          dsimp only [M_tot]; nlinarith [abs_nonneg (y - x)]
        linarith [(abs_le.mp hlip_xy).2]
      have hsq : |y - x| ^ 2 ≤ (2 * M_tot * t) * |y - x| := by
        have h1 : (x - y) ^ 2 / (2 * t) ≤ M_tot * |y - x| := by linarith
        have h2 := (div_le_iff₀ (by positivity : 0 < 2 * t)).mp h1
        have habs_sq : |y - x| ^ 2 = (x - y) ^ 2 := by rw [sq_abs]; ring
        linarith [show M_tot * |y - x| * (2 * t) = (2 * M_tot * t) * |y - x| by ring]
      by_cases h0 : |y - x| = 0
      · rw [h0]; positivity
      · have hpos_abs : 0 < |y - x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        exact le_of_mul_le_mul_right (by rwa [sq] at hsq) hpos_abs
    -- Compare `y` against `y_* := x - L * t` inside `(x₀ - δ₀, x₀ + δ₀)`
    set y_star := x - L * t
    have hL_le : |L| ≤ M_tot := by
      dsimp only [L, M_tot]
      have h1 := abs_add_le (u₀ x₀) ((-1 : ℝ) ^ j * k)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
      linarith [hu₀.2.2 x₀ hx₀.le]
    have ht_r1 : t < r₁ / (8 * M_tot) := lt_of_lt_of_le hdt hδ_r8M
    have hx_r1 : |x - x₀| < r₁ / 4 := lt_of_lt_of_le hdx hδ_r4
    have hy_r1 : |y - x₀| < r₁ := by
      have htri := abs_sub_le y x x₀
      have h2Mt : 2 * M_tot * t < r₁ / 4 := by
        have hm := (lt_div_iff₀ (by positivity : 0 < 8 * M_tot)).mp ht_r1
        linarith
      linarith
    have hystar_r1 : |y_star - x₀| < r₁ := by
      dsimp only [y_star]
      have htri := abs_sub_le (x - L * t) x x₀
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos ht] at htri
      have hLt : |L| * t ≤ M_tot * t := mul_le_mul_of_nonneg_right hL_le ht.le
      have hMt : M_tot * t < r₁ / 8 := by
        have hm := (lt_div_iff₀ (by positivity : 0 < 8 * M_tot)).mp ht_r1
        linarith
      linarith
    have hystar_pos : 0 ≤ y_star := by linarith [(abs_lt.mp hystar_r1).1]
    have hopt_ystar : (x - y) ^ 2 / (2 * t) + initialPotential k j u₀ y ≤
        (x - y_star) ^ 2 / (2 * t) + initialPotential k j u₀ y_star := by
      have h1 : combinedAction k j u_b x y t + initialPotential k j u₀ y ≤
          combinedAction k j u_b x y_star t + initialPotential k j u₀ y_star := by
        rw [hEq]
        exact variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx hystar_pos ht
      rw [combinedAction_def, min_eq_left hAB.le, interiorAction_def] at h1
      have hca : combinedAction k j u_b x y_star t ≤ (x - y_star) ^ 2 / (2 * t) :=
        min_le_left _ _
      linarith
    -- First-order Taylor remainder bound on `(x₀ - δ₀, x₀ + δ₀)`
    have htaylor : initialPotential k j u₀ y_star - initialPotential k j u₀ y -
        L * (y_star - y) ≤ (ε / 3) * |y_star - y| := by
      have hint_yy : IntervalIntegrable u₀ volume y y_star := by
        rcases le_total y y_star with hle | hge
        · exact hu₀.2.1 y y_star hy hle
        · exact (hu₀.2.1 y_star y hystar_pos hge).symm
      have hint_rem : initialPotential k j u₀ y_star - initialPotential k j u₀ y -
          L * (y_star - y) = ∫ z in y..y_star, (u₀ z - u₀ x₀) := by
        have hsplit : (∫ z in (0 : ℝ)..y_star, u₀ z) - (∫ z in (0 : ℝ)..y, u₀ z) =
            ∫ z in y..y_star, u₀ z := by
          rw [sub_eq_iff_eq_add']
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hu₀.2.1 0 y le_rfl hy) hint_yy).symm
        have hconst_int : (∫ _ in y..y_star, u₀ x₀) = u₀ x₀ * (y_star - y) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [intervalIntegral.integral_sub hint_yy intervalIntegrable_const, hconst_int, ← hsplit]
        simp_rw [initialPotential_def]
        dsimp only [L]
        ring
      rw [hint_rem]
      have hnorm_le : ‖∫ z in y..y_star, (u₀ z - u₀ x₀)‖ ≤ (ε / 3) * |y_star - y| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun z hz ↦ ?_)
        rw [uIoc_eq_union] at hz
        have hz_r1 : |z - x₀| < δ₀ := by
          rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ <;>
            · rw [abs_lt]
              constructor
              · linarith [(abs_lt.mp hy_r1).1, (abs_lt.mp hystar_r1).1]
              · linarith [(abs_lt.mp hy_r1).2, (abs_lt.mp hystar_r1).2]
        rw [Real.norm_eq_abs]
        exact (hδ₀ (by rwa [Real.dist_eq])).le
      rw [Real.norm_eq_abs] at hnorm_le
      exact le_trans (le_abs_self _) hnorm_le
    -- Combine quadratic completion with `hopt_ystar` and `htaylor`
    have hquad_id : ((x - y) / t - L) ^ 2 * (t / 2) =
        ((x - y) ^ 2 / (2 * t) - (x - y_star) ^ 2 / (2 * t)) - L * (y_star - y) := by
      dsimp only [y_star]
      field_simp [ht.ne']
      ring
    have hprod_le : ((x - y) / t - L) ^ 2 * (t / 2) ≤
        (ε / 3) * t * |(x - y) / t - L| := by
      have hdiff_ystar : y_star - y = t * ((x - y) / t - L) := by
        dsimp only [y_star]
        field_simp [ht.ne']
        ring
      have h1 : ((x - y) / t - L) ^ 2 * (t / 2) ≤ (ε / 3) * |y_star - y| := by linarith
      rwa [hdiff_ystar, abs_mul, abs_of_pos ht, ← mul_assoc] at h1
    have hslope_err : |(x - y) / t - L| < ε := by
      by_cases h0 : |(x - y) / t - L| = 0
      · rw [h0]; exact hε
      · have hpos_s : 0 < |(x - y) / t - L| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        have hsq_abs : ((x - y) / t - L) ^ 2 = |(x - y) / t - L| ^ 2 := (sq_abs _).symm
        rw [hsq_abs] at hprod_le
        have hrew : (|(x - y) / t - L| * (t / 2)) * |(x - y) / t - L| ≤
            ((ε / 3) * t) * |(x - y) / t - L| := by
          linarith [show |(x - y) / t - L| ^ 2 * (t / 2) =
            (|(x - y) / t - L| * (t / 2)) * |(x - y) / t - L| by ring]
        have hcancel := le_of_mul_le_mul_right hrew hpos_s
        have hle_23 : |(x - y) / t - L| ≤ 2 * ε / 3 := by
          have hc2 : (|(x - y) / t - L| / 2) * t ≤ (ε / 3) * t := by
            linarith [show |(x - y) / t - L| * (t / 2) = (|(x - y) / t - L| / 2) * t by ring]
          have hc3 := le_of_mul_le_mul_right hc2 ht
          linarith
        linarith
    have hu_eq : variationalVelocity k j u₀ u_b x t - u₀ x₀ =
        variationalSlope k j u₀ u_b x t - L := by
      simp_rw [variationalVelocity_def]
      dsimp only [L]
      rw [sign_pow_succ_eq_neg]
      ring
    rwa [hu_eq, hp_val]
  refine ⟨hu_lim, ?_⟩
  exact (continuous_levelSetStress k c j).continuousAt.tendsto.comp hu_lim

/-- **One-sided Oleinik semiconcavity step (`main.tex`, line 836)**: for any `a > 0`, `t > 0`, and
any `a ≤ x_1 < x_2` where `U` is Fréchet differentiable at `(x_1, t)` and `(x_2, t)`,
`variationalSlope k j u₀ u_b x_2 t - variationalSlope k j u₀ u_b x_1 t ≤ K_{a,t} * (x_2 - x_1)`
with explicit constant `K_{a,t} = max (1 / t) (M_b / a)`. -/
theorem variationalSlope_semiconcave_step {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ K_at ≥ 0, ∀ x₁ x₂ : ℝ, a ≤ x₁ → x₁ < x₂ →
      DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) (x₁, t) →
      DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) (x₂, t) →
      variationalSlope k j u₀ u_b x₂ t - variationalSlope k j u₀ u_b x₁ t ≤
        K_at * (x₂ - x₁) := by
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (continuous_boundaryEnergyDensity (k := k) (j := j) hub).continuousOn
  obtain ⟨M_b, hMb_def⟩ : ∃ M_b, M_b = Real.sqrt (2 * boundaryEnergyDensity k j u_b s_max) :=
    ⟨_, rfl⟩
  have hMb_nn : 0 ≤ M_b := by rw [hMb_def]; exact Real.sqrt_nonneg _
  refine ⟨max (1 / t) (M_b / a), le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro x₁ x₂ hx₁ h12 hd1 hd2
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le ha hx₁
  have hx₂_pos : 0 < x₂ := lt_trans hx₁_pos h12
  have henv1 := variationalPotential_envelope_calculus (k := k) (j := j) hu₀ hub hx₁_pos ht hd1
  have henv2 := variationalPotential_envelope_calculus (k := k) (j := j) hu₀ hub hx₂_pos ht hd2
  obtain ⟨y₁, hy₁, hEq1, _, _⟩ :=
    exists_minimizer_variationalPotential (k := k) (j := j) hu₀ hub hx₁_pos ht
  obtain ⟨y₂, hy₂, hEq2, _, _⟩ :=
    exists_minimizer_variationalPotential (k := k) (j := j) hu₀ hub hx₂_pos ht
  obtain ⟨K_at, hK_def⟩ : ∃ K_at, K_at = max (1 / t) (M_b / a) := ⟨_, rfl⟩
  have h1t_le : 1 / t ≤ K_at := by rw [hK_def]; exact le_max_left _ _
  have hMba_le : M_b / a ≤ K_at := by rw [hK_def]; exact le_max_right _ _
  rw [← hK_def]
  simp_rw [variationalSlope_def]
  rcases le_or_gt (interiorAction x₁ y₁ t) (boundaryMinAction k j u_b x₁ y₁ t) with hAB1 | hBA1
  · have hp1 := (henv1.1 y₁ hy₁ hEq1 hAB1).1
    rcases le_or_gt (interiorAction x₂ y₂ t) (boundaryMinAction k j u_b x₂ y₂ t) with hAB2 | hBA2
    · -- Case A-A: `y₁ ≤ y₂`, so `p₂ - p₁ ≤ (x₂ - x₁) / t`
      have hp2 := (henv2.1 y₂ hy₂ hEq2 hAB2).1
      have hopt1 : (x₁ - y₁) ^ 2 / (2 * t) + initialPotential k j u₀ y₁ ≤
          (x₁ - y₂) ^ 2 / (2 * t) + initialPotential k j u₀ y₂ := by
        have h := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx₁_pos hy₂ ht
        rw [← hEq1, combinedAction_def, min_eq_left hAB1, interiorAction_def] at h
        have hca : combinedAction k j u_b x₁ y₂ t ≤ (x₁ - y₂) ^ 2 / (2 * t) := min_le_left _ _
        linarith
      have hopt2 : (x₂ - y₂) ^ 2 / (2 * t) + initialPotential k j u₀ y₂ ≤
          (x₂ - y₁) ^ 2 / (2 * t) + initialPotential k j u₀ y₁ := by
        have h := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx₂_pos hy₁ ht
        rw [← hEq2, combinedAction_def, min_eq_left hAB2, interiorAction_def] at h
        have hca : combinedAction k j u_b x₂ y₁ t ≤ (x₂ - y₁) ^ 2 / (2 * t) := min_le_left _ _
        linarith
      have hsum : 0 ≤ (x₂ - x₁) * (y₂ - y₁) / t := by
        have h1 : (x₁ - y₁) ^ 2 / (2 * t) + (x₂ - y₂) ^ 2 / (2 * t) ≤
            (x₁ - y₂) ^ 2 / (2 * t) + (x₂ - y₁) ^ 2 / (2 * t) := by linarith
        have hid_alg : ((x₁ - y₂) ^ 2 / (2 * t) + (x₂ - y₁) ^ 2 / (2 * t)) -
            ((x₁ - y₁) ^ 2 / (2 * t) + (x₂ - y₂) ^ 2 / (2 * t)) =
            (x₂ - x₁) * (y₂ - y₁) / t := by field_simp [ht.ne']; ring
        linarith
      have hy12 : y₁ ≤ y₂ := by
        have hm : 0 ≤ (x₂ - x₁) * (y₂ - y₁) := by
          have := mul_nonneg hsum ht.le
          rwa [div_mul_cancel₀ _ ht.ne'] at this
        nlinarith
      rw [hp1, hp2]
      have hdiff_p : (x₂ - y₂) / t - (x₁ - y₁) / t ≤ (1 / t) * (x₂ - x₁) := by
        rw [← sub_div, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (by linarith) ht.le
      exact le_trans hdiff_p (mul_le_mul_of_nonneg_right h1t_le (by linarith))
    · -- Case A at `x₁`, B at `x₂`: forces `y₁ = 0` and `τ₂ = 0`, contradicting `hBA2`!
      exfalso
      obtain ⟨τ₁_2, τ₂_2, hp_2, _, hBeq2⟩ :=
        exists_minimizer_boundaryMinAction (k := k) (j := j) hub hx₂_pos hy₂ ht
      have ⟨hτ₁0_2, hτ₁₂_2, hτ₂t_2, _⟩ := hp_2
      dsimp only at hτ₁0_2 hτ₁₂_2 hτ₂t_2
      have hopt1 : (x₁ - y₁) ^ 2 / (2 * t) + initialPotential k j u₀ y₁ ≤
          boundaryPathAction k j u_b x₁ y₂ t τ₁_2 τ₂_2 + initialPotential k j u₀ y₂ := by
        have h := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx₁_pos hy₂ ht
        rw [← hEq1, combinedAction_def, min_eq_left hAB1, interiorAction_def] at h
        have hB1 := boundaryMinAction_le_of_mem (k := k) (j := j) hub x₁ hy₂ ht hp_2
        have hQ : combinedAction k j u_b x₁ y₂ t ≤ boundaryMinAction k j u_b x₁ y₂ t :=
          min_le_right _ _
        linarith
      have hopt2 : boundaryPathAction k j u_b x₂ y₂ t τ₁_2 τ₂_2 + initialPotential k j u₀ y₂ ≤
          (x₂ - y₁) ^ 2 / (2 * t) + initialPotential k j u₀ y₁ := by
        have h := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx₂_pos hy₁ ht
        rw [← hEq2, combinedAction_def, min_eq_right hBA2.le, ← hBeq2] at h
        have hca : combinedAction k j u_b x₂ y₁ t ≤ (x₂ - y₁) ^ 2 / (2 * t) := min_le_left _ _
        linarith
      have hsum : x₂ ^ 2 / (2 * (t - τ₂_2)) - x₁ ^ 2 / (2 * (t - τ₂_2)) ≤
          (x₂ - y₁) ^ 2 / (2 * t) - (x₁ - y₁) ^ 2 / (2 * t) := by
        simp_rw [boundaryPathAction_def] at hopt1 hopt2
        linarith
      have htτ : 0 < t - τ₂_2 := sub_pos.mpr hτ₂t_2
      have hτ0 : 0 ≤ τ₂_2 := le_trans hτ₁0_2 hτ₁₂_2
      obtain ⟨hstrict, _⟩ :=
        boundaryMinimizer_strict_and_exitSlope hub hx₂_pos hy₂ ht hp_2 hBeq2 hBA2
      have hτ_pos : 0 < τ₂_2 := lt_of_le_of_lt hτ₁0_2 hstrict
      have hlhs : (x₂ ^ 2 - x₁ ^ 2) * (1 / (2 * (t - τ₂_2))) =
          x₂ ^ 2 / (2 * (t - τ₂_2)) - x₁ ^ 2 / (2 * (t - τ₂_2)) := by
        field_simp [htτ.ne']
      have hrhs : (x₂ - y₁) ^ 2 / (2 * t) - (x₁ - y₁) ^ 2 / (2 * t) ≤
          (x₂ ^ 2 - x₁ ^ 2) * (1 / (2 * t)) := by
        rw [← sub_div]
        have hnum : (x₂ - y₁) ^ 2 - (x₁ - y₁) ^ 2 ≤ x₂ ^ 2 - x₁ ^ 2 := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * t)
        linarith [show (x₂ ^ 2 - x₁ ^ 2) / (2 * t) = (x₂ ^ 2 - x₁ ^ 2) * (1 / (2 * t)) by ring]
      have hx21_pos : 0 < x₂ ^ 2 - x₁ ^ 2 :=
        sub_pos.mpr (sq_lt_sq₀ hx₁_pos.le hx₂_pos.le |>.mpr h12)
      have hinv2 : 1 / (2 * t) < 1 / (2 * (t - τ₂_2)) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hstrict_prod := mul_lt_mul_of_pos_left hinv2 hx21_pos
      linarith
  · obtain ⟨τ₁_1, τ₂_1, hp_1, _, hBeq1⟩ :=
      exists_minimizer_boundaryMinAction (k := k) (j := j) hub hx₁_pos hy₁ ht
    have ⟨hτ₁0_1, hτ₁₂_1, hτ₂t_1, _⟩ := hp_1
    dsimp only at hτ₁0_1 hτ₁₂_1 hτ₂t_1
    have hp1 := (henv1.2.1 y₁ hy₁ τ₁_1 τ₂_1 hEq1 hBA1.le hp_1 hBeq1).1
    obtain ⟨_, hexit1⟩ := boundaryMinimizer_strict_and_exitSlope hub hx₁_pos hy₁ ht hp_1 hBeq1 hBA1
    have htτ₁ : 0 < t - τ₂_1 := sub_pos.mpr hτ₂t_1
    have hinv_le : 1 / (t - τ₂_1) ≤ M_b / a := by
      have hex_le : x₁ / (t - τ₂_1) ≤ M_b := by
        rw [hexit1, hMb_def]
        have hbed := isMaxOn_iff.mp hs_max τ₂_1 ⟨by linarith, hτ₂t_1.le⟩
        simp_rw [boundaryEnergyDensity_def] at hbed ⊢
        exact Real.le_sqrt_of_sq_le (by linarith)
      have h1 : 1 / (t - τ₂_1) ≤ M_b / x₁ := by
        rw [div_le_div_iff₀ htτ₁ hx₁_pos, one_mul]
        exact (div_le_iff₀ htτ₁).mp hex_le
      exact le_trans h1 (div_le_div_of_nonneg_left hMb_nn ha hx₁)
    rcases le_or_gt (interiorAction x₂ y₂ t) (boundaryMinAction k j u_b x₂ y₂ t) with hAB2 | hBA2
    · -- Case B at `x₁`, A at `x₂`: `p₂ - p₁ ≤ (1/(2t) + 1/(2(t - τ₂_1))) * (x₂ - x₁)`
      have hp2 := (henv2.1 y₂ hy₂ hEq2 hAB2).1
      have hopt1 : boundaryPathAction k j u_b x₁ y₁ t τ₁_1 τ₂_1 + initialPotential k j u₀ y₁ ≤
          (x₁ - y₂) ^ 2 / (2 * t) + initialPotential k j u₀ y₂ := by
        have h := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx₁_pos hy₂ ht
        rw [← hEq1, combinedAction_def, min_eq_right hBA1.le, ← hBeq1] at h
        have hca : combinedAction k j u_b x₁ y₂ t ≤ (x₁ - y₂) ^ 2 / (2 * t) := min_le_left _ _
        linarith
      have hopt2 : (x₂ - y₂) ^ 2 / (2 * t) + initialPotential k j u₀ y₂ ≤
          boundaryPathAction k j u_b x₂ y₁ t τ₁_1 τ₂_1 + initialPotential k j u₀ y₁ := by
        have h := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx₂_pos hy₁ ht
        rw [← hEq2, combinedAction_def, min_eq_left hAB2, interiorAction_def] at h
        have hB2 := boundaryMinAction_le_of_mem (k := k) (j := j) hub x₂ hy₁ ht hp_1
        have hQ : combinedAction k j u_b x₂ y₁ t ≤ boundaryMinAction k j u_b x₂ y₁ t :=
          min_le_right _ _
        linarith
      have hsum : (x₂ - y₂) ^ 2 / (2 * t) - (x₁ - y₂) ^ 2 / (2 * t) ≤
          x₂ ^ 2 / (2 * (t - τ₂_1)) - x₁ ^ 2 / (2 * (t - τ₂_1)) := by
        simp_rw [boundaryPathAction_def] at hopt1 hopt2
        linarith
      have hquot : (x₂ + x₁ - 2 * y₂) / (2 * t) ≤ (x₂ + x₁) / (2 * (t - τ₂_1)) := by
        have hl : (x₂ - y₂) ^ 2 / (2 * t) - (x₁ - y₂) ^ 2 / (2 * t) =
            (x₂ - x₁) * ((x₂ + x₁ - 2 * y₂) / (2 * t)) := by field_simp [ht.ne']; ring
        have hr : x₂ ^ 2 / (2 * (t - τ₂_1)) - x₁ ^ 2 / (2 * (t - τ₂_1)) =
            (x₂ - x₁) * ((x₂ + x₁) / (2 * (t - τ₂_1))) := by field_simp [htτ₁.ne']; ring
        rw [hl, hr] at hsum
        exact le_of_mul_le_mul_left hsum (sub_pos.mpr h12)
      rw [hp1, hp2]
      have hid_p : (x₂ - y₂) / t - x₁ / (t - τ₂_1) =
          ((x₂ + x₁ - 2 * y₂) / (2 * t) - (x₂ + x₁) / (2 * (t - τ₂_1))) +
          ((1 / (2 * t) + 1 / (2 * (t - τ₂_1))) * (x₂ - x₁)) := by
        field_simp [ht.ne', htτ₁.ne']
        ring
      have havg_le : 1 / (2 * t) + 1 / (2 * (t - τ₂_1)) ≤ K_at := by
        have h1 : 1 / (2 * t) = (1 / t) / 2 := by rw [div_div, mul_comm]
        have h2 : 1 / (2 * (t - τ₂_1)) = (1 / (t - τ₂_1)) / 2 := by rw [div_div, mul_comm]
        linarith
      have hprod_avg := mul_le_mul_of_nonneg_right havg_le (by linarith : 0 ≤ x₂ - x₁)
      rw [hid_p]
      linarith
    · -- Case B-B: `τ₂_2 ≤ τ₂_1`, so `p₂ - p₁ ≤ (x₂ - x₁) / (t - τ₂_1)`
      obtain ⟨τ₁_2, τ₂_2, hp_2, _, hBeq2⟩ :=
        exists_minimizer_boundaryMinAction (k := k) (j := j) hub hx₂_pos hy₂ ht
      have ⟨_, _, hτ₂t_2, _⟩ := hp_2
      dsimp only at hτ₂t_2
      have hp2 := (henv2.2.1 y₂ hy₂ τ₁_2 τ₂_2 hEq2 hBA2.le hp_2 hBeq2).1
      have hopt1 : boundaryPathAction k j u_b x₁ y₁ t τ₁_1 τ₂_1 + initialPotential k j u₀ y₁ ≤
          boundaryPathAction k j u_b x₁ y₂ t τ₁_2 τ₂_2 + initialPotential k j u₀ y₂ := by
        have h := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx₁_pos hy₂ ht
        rw [← hEq1, combinedAction_def, min_eq_right hBA1.le, ← hBeq1] at h
        have hB1 := boundaryMinAction_le_of_mem (k := k) (j := j) hub x₁ hy₂ ht hp_2
        have hQ : combinedAction k j u_b x₁ y₂ t ≤ boundaryMinAction k j u_b x₁ y₂ t :=
          min_le_right _ _
        linarith
      have hopt2 : boundaryPathAction k j u_b x₂ y₂ t τ₁_2 τ₂_2 + initialPotential k j u₀ y₂ ≤
          boundaryPathAction k j u_b x₂ y₁ t τ₁_1 τ₂_1 + initialPotential k j u₀ y₁ := by
        have h := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx₂_pos hy₁ ht
        rw [← hEq2, combinedAction_def, min_eq_right hBA2.le, ← hBeq2] at h
        have hB2 := boundaryMinAction_le_of_mem (k := k) (j := j) hub x₂ hy₁ ht hp_1
        have hQ : combinedAction k j u_b x₂ y₁ t ≤ boundaryMinAction k j u_b x₂ y₁ t :=
          min_le_right _ _
        linarith
      have hsum : x₂ ^ 2 / (2 * (t - τ₂_2)) - x₁ ^ 2 / (2 * (t - τ₂_2)) ≤
          x₂ ^ 2 / (2 * (t - τ₂_1)) - x₁ ^ 2 / (2 * (t - τ₂_1)) := by
        simp_rw [boundaryPathAction_def] at hopt1 hopt2
        linarith
      have htτ₂ : 0 < t - τ₂_2 := sub_pos.mpr hτ₂t_2
      have hinv21 : 1 / (t - τ₂_2) ≤ 1 / (t - τ₂_1) := by
        have hl : x₂ ^ 2 / (2 * (t - τ₂_2)) - x₁ ^ 2 / (2 * (t - τ₂_2)) =
            ((x₂ ^ 2 - x₁ ^ 2) / 2) * (1 / (t - τ₂_2)) := by field_simp [htτ₂.ne']
        have hr : x₂ ^ 2 / (2 * (t - τ₂_1)) - x₁ ^ 2 / (2 * (t - τ₂_1)) =
            ((x₂ ^ 2 - x₁ ^ 2) / 2) * (1 / (t - τ₂_1)) := by field_simp [htτ₁.ne']
        rw [hl, hr] at hsum
        have hx21_pos : 0 < (x₂ ^ 2 - x₁ ^ 2) / 2 :=
          div_pos (sub_pos.mpr (sq_lt_sq₀ hx₁_pos.le hx₂_pos.le |>.mpr h12)) two_pos
        exact le_of_mul_le_mul_left hsum hx21_pos
      rw [hp1, hp2]
      have hp2_le : x₂ / (t - τ₂_2) ≤ x₂ / (t - τ₂_1) := by
        rw [div_eq_mul_one_div x₂ (t - τ₂_2), div_eq_mul_one_div x₂ (t - τ₂_1)]
        exact mul_le_mul_of_nonneg_left hinv21 hx₂_pos.le
      have hdiff_le : x₂ / (t - τ₂_1) - x₁ / (t - τ₂_1) = (1 / (t - τ₂_1)) * (x₂ - x₁) := by
        field_simp [htτ₁.ne']
      have hstep : (1 / (t - τ₂_1)) * (x₂ - x₁) ≤ K_at * (x₂ - x₁) :=
        mul_le_mul_of_nonneg_right (le_trans hinv_le hMba_le) (by linarith)
      linarith

/-- **Oleinik–Lax entropy jump condition (`u(x-, t) ≥ u(x+, t)`, `main.tex`, line 836)**: at any
`x₀ > 0, t₀ > 0`, if `u(z, t₀)` has left limit `u_left` along a sequence `x_n → x₀^-` of spatial
points where `U` is Fréchet differentiable at `(x_n, t₀)` and right limit `u_right` along a
sequence `z_n → x₀^+` where `U` is Fréchet differentiable at `(z_n, t₀)`, then
`u_right ≤ u_left`. -/
theorem variationalVelocity_oleinik_entropy_jump {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x₀ t₀ u_left u_right : ℝ} (hx₀ : 0 < x₀) (ht₀ : 0 < t₀)
    {xSeq zSeq : ℕ → ℝ}
    (hx_lt : ∀ n, x₀ / 2 ≤ xSeq n ∧ xSeq n < x₀)
    (hz_gt : ∀ n, x₀ < zSeq n)
    (hx_lim : Tendsto xSeq atTop (𝓝 x₀))
    (hz_lim : Tendsto zSeq atTop (𝓝 x₀))
    (hx_diff : ∀ n, DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b))
      (xSeq n, t₀))
    (hz_diff : ∀ n, DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b))
      (zSeq n, t₀))
    (hu_left : Tendsto (fun n ↦ variationalVelocity k j u₀ u_b (xSeq n) t₀) atTop (𝓝 u_left))
    (hu_right : Tendsto (fun n ↦ variationalVelocity k j u₀ u_b (zSeq n) t₀) atTop (𝓝 u_right)) :
    u_right ≤ u_left := by
  obtain ⟨K_at, _, hstep⟩ := variationalSlope_semiconcave_step hu₀ hub (a := x₀ / 2)
    (by positivity) ht₀
  have hineq : ∀ n, variationalVelocity k j u₀ u_b (zSeq n) t₀ -
      variationalVelocity k j u₀ u_b (xSeq n) t₀ ≤ K_at * (zSeq n - xSeq n) := by
    intro n
    have hs := hstep (xSeq n) (zSeq n) (hx_lt n).1 (lt_trans (hx_lt n).2 (hz_gt n))
      (hx_diff n) (hz_diff n)
    simp_rw [variationalVelocity_def]
    linarith
  have hlim_lhs : Tendsto (fun n ↦ variationalVelocity k j u₀ u_b (zSeq n) t₀ -
      variationalVelocity k j u₀ u_b (xSeq n) t₀) atTop (𝓝 (u_right - u_left)) :=
    hu_right.sub hu_left
  have hlim_rhs : Tendsto (fun n ↦ K_at * (zSeq n - xSeq n)) atTop (𝓝 0) := by
    simpa using (hz_lim.sub hx_lim).const_mul K_at
  have hle0 : u_right - u_left ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.Eventually.of_forall hineq)
  linarith

/-- **Repaired Bardos–le Roux–Nédélec (BLN) / LeFloch boundary condition (`main.tex`,
lines 716–722, 821–835)**: at `x = 0+`, `u(0+, t) - (-1)^{j+1} k` either equals
`(u_b(t) - (-1)^{j+1} k)^+` OR is `≤ 0` with `(u(0+, t) - (-1)^{j+1} k)^2 ≥
[(u_b(t) - (-1)^{j+1} k)^+]^2` (repairing the flipped `≤` sign in `main.tex` line 830). -/
@[expose] def IsRepairedBLNBoundaryCondition (k : ℝ) (j : ℕ) (u_trace u_b_val : ℝ) : Prop :=
  let v := u_trace - (-1 : ℝ) ^ (j + 1) * k
  let vb_pos := posPart (u_b_val - (-1 : ℝ) ^ (j + 1) * k)
  v = vb_pos ∨ (v ≤ 0 ∧ vb_pos ^ 2 ≤ v ^ 2)

theorem isRepairedBLNBoundaryCondition_def (k : ℝ) (j : ℕ) (u_trace u_b_val : ℝ) :
    IsRepairedBLNBoundaryCondition k j u_trace u_b_val ↔
      (u_trace - (-1 : ℝ) ^ (j + 1) * k = posPart (u_b_val - (-1 : ℝ) ^ (j + 1) * k) ∨
        (u_trace - (-1 : ℝ) ^ (j + 1) * k ≤ 0 ∧
          (posPart (u_b_val - (-1 : ℝ) ^ (j + 1) * k)) ^ 2 ≤
            (u_trace - (-1 : ℝ) ^ (j + 1) * k) ^ 2)) :=
  Iff.rfl

/-- Literal printed BLN boundary condition from `main.tex` line 830, with the flipped `≤` sign
`(u(0+, t) - (-1)^{j+1} k)^2 ≤ [(u_b(t) - (-1)^{j+1} k)^+]^2`. -/
@[expose] def IsLiteralPrintedBLNBoundaryCondition (k : ℝ) (j : ℕ) (u_trace u_b_val : ℝ) : Prop :=
  let v := u_trace - (-1 : ℝ) ^ (j + 1) * k
  let vb_pos := posPart (u_b_val - (-1 : ℝ) ^ (j + 1) * k)
  v = vb_pos ∨ (v ≤ 0 ∧ v ^ 2 ≤ vb_pos ^ 2)

theorem isLiteralPrintedBLNBoundaryCondition_def (k : ℝ) (j : ℕ) (u_trace u_b_val : ℝ) :
    IsLiteralPrintedBLNBoundaryCondition k j u_trace u_b_val ↔
      (u_trace - (-1 : ℝ) ^ (j + 1) * k = posPart (u_b_val - (-1 : ℝ) ^ (j + 1) * k) ∨
        (u_trace - (-1 : ℝ) ^ (j + 1) * k ≤ 0 ∧
          (u_trace - (-1 : ℝ) ^ (j + 1) * k) ^ 2 ≤
            (posPart (u_b_val - (-1 : ℝ) ^ (j + 1) * k)) ^ 2)) :=
  Iff.rfl

/-- Equivalence between `IsRepairedBLNBoundaryCondition` and the BLN admissible boundary set
`𝓔(v_b)` (`main.tex`, lines 717–721, with boundary shock tie `v = -v_b` included via LeFloch's
nonstrict inequality `v^2 ≥ (v_b^+)^2`). -/
theorem isRepairedBLNBoundaryCondition_iff_admissibleSet (k : ℝ) (j : ℕ) (u_trace u_b_val : ℝ) :
    IsRepairedBLNBoundaryCondition k j u_trace u_b_val ↔
      let v := u_trace - (-1 : ℝ) ^ (j + 1) * k
      let vb := u_b_val - (-1 : ℝ) ^ (j + 1) * k
      if 0 < vb then v = vb ∨ v ≤ -vb else v ≤ 0 := by
  unfold IsRepairedBLNBoundaryCondition
  simp_rw [posPart_def]
  set v := u_trace - (-1 : ℝ) ^ (j + 1) * k
  set vb := u_b_val - (-1 : ℝ) ^ (j + 1) * k
  split_ifs with hpos
  · rw [max_eq_left hpos.le]
    constructor
    · rintro ( hvv | ⟨hv0, hsq⟩ )
      · exact Or.inl hvv
      · right
        have habs : |vb| ≤ |v| := sq_le_sq.mp hsq
        rw [abs_of_pos hpos, abs_of_nonpos hv0] at habs
        linarith
    · rintro ( hvv | hv_le )
      · exact Or.inl hvv
      · right
        refine ⟨by linarith, ?_⟩
        have habs : |vb| ≤ |v| := by
          rw [abs_of_pos hpos, abs_of_nonpos (by linarith)]
          linarith
        exact sq_le_sq.mpr habs
  · have hnonpos : vb ≤ 0 := not_lt.mp hpos
    rw [max_eq_right hnonpos]
    constructor
    · rintro ( hv0 | ⟨hv0, _⟩ ) <;> linarith
    · intro hv0
      exact Or.inr ⟨hv0, by simpa using sq_nonneg v⟩

/-- **Verification of the repaired BLN boundary condition (`main.tex`, lines 821–835)**: at any
time `t₀ > 0`, if `variationalVelocity k j u₀ u_b (x_n) t₀ → u_trace` along a sequence `x_n → 0^+`
of spatial points where `U` is Fréchet differentiable at `(x_n, t₀)`, then `u_trace` satisfies
`IsRepairedBLNBoundaryCondition k j u_trace (u_b t₀)`. -/
theorem variationalVelocity_repaired_bln_boundary {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {t₀ u_trace : ℝ} (ht₀ : 0 < t₀) {xSeq : ℕ → ℝ}
    (hx_pos : ∀ n, 0 < xSeq n)
    (hx_lim : Tendsto xSeq atTop (𝓝 0))
    (hx_diff : ∀ n, DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b))
      (xSeq n, t₀))
    (hu_lim : Tendsto (fun n ↦ variationalVelocity k j u₀ u_b (xSeq n) t₀) atTop (𝓝 u_trace)) :
    IsRepairedBLNBoundaryCondition k j u_trace (u_b t₀) := by
  unfold IsRepairedBLNBoundaryCondition
  dsimp only
  obtain ⟨L, hL_def⟩ : ∃ L, L = u_trace - (-1 : ℝ) ^ (j + 1) * k := ⟨_, rfl⟩
  rw [← hL_def]
  have hvb_eq : u_b t₀ - (-1 : ℝ) ^ (j + 1) * k = u_b t₀ + (-1 : ℝ) ^ j * k := by
    rw [sign_pow_succ_eq_neg]; ring
  obtain ⟨β, hβ_def⟩ : ∃ β, β = posPart (u_b t₀ - (-1 : ℝ) ^ (j + 1) * k) := ⟨_, rfl⟩
  rw [← hβ_def]
  have hβ_eq : β = posPart (u_b t₀ + (-1 : ℝ) ^ j * k) := by rw [hβ_def, hvb_eq]
  have hp_lim : Tendsto (fun n ↦ variationalSlope k j u₀ u_b (xSeq n) t₀) atTop (𝓝 L) := by
    rw [hL_def]
    have h := hu_lim.sub_const ((-1 : ℝ) ^ (j + 1) * k)
    exact h.congr (fun n ↦ by simp [variationalVelocity_def])
  rcases lt_or_ge 0 L with hL_pos | hL_nonpos
  · -- Outflow / inflow positive limit `L > 0` forces `B < A` and `τ_{2,n} → t₀`, hence `L = β`
    left
    have hev_pos : ∀ᶠ n in atTop,
        L / 2 < variationalSlope k j u₀ u_b (xSeq n) t₀ ∧ xSeq n / t₀ < L / 2 := by
      have h1 := hp_lim.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))
      have h2 : Tendsto (fun n ↦ xSeq n / t₀) atTop (𝓝 0) := by
        simpa using hx_lim.div_const t₀
      exact h1.and (h2.eventually (Iio_mem_nhds (by positivity : 0 < L / 2)))
    have hsub_lim : Tendsto (fun n ↦
        if L / 2 < variationalSlope k j u₀ u_b (xSeq n) t₀ ∧ xSeq n / t₀ < L / 2 then
          variationalSlope k j u₀ u_b (xSeq n) t₀
        else β) atTop (𝓝 β) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcont_pos : Continuous (fun s ↦ posPart (u_b s + (-1 : ℝ) ^ j * k)) :=
        (hub.add continuous_const).max continuous_const
      obtain ⟨δ_t, hδ_t, hclose_t⟩ := Metric.continuousAt_iff.mp hcont_pos.continuousAt ε hε
      have hx_small : ∀ᶠ n in atTop, xSeq n < (L / 2) * δ_t :=
        hx_lim.eventually (Iio_mem_nhds (by positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_pos.and hx_small)
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨⟨hgt, hxt⟩, hxs⟩ := hN n hn
      simp only [hgt, hxt, and_self, ↓reduceIte]
      obtain ⟨y_n, hy_n, hEq_n, _, _⟩ :=
        exists_minimizer_variationalPotential (k := k) (j := j) hu₀ hub (hx_pos n) ht₀
      have henv_n := variationalPotential_envelope_calculus (k := k) (j := j)
        hu₀ hub (hx_pos n) ht₀ (hx_diff n)
      have hBA_n : boundaryMinAction k j u_b (xSeq n) y_n t₀ <
          interiorAction (xSeq n) y_n t₀ := by
        by_contra hnot
        push Not at hnot
        have hp_val := (henv_n.1 y_n hy_n hEq_n hnot).1
        have hle_xt : (xSeq n - y_n) / t₀ ≤ xSeq n / t₀ :=
          div_le_div_of_nonneg_right (by linarith) ht₀.le
        simp_rw [variationalSlope_def] at hgt
        linarith
      obtain ⟨τ₁_n, τ₂_n, hp_n, _, hBeq_n⟩ :=
        exists_minimizer_boundaryMinAction (k := k) (j := j) hub (hx_pos n) hy_n ht₀
      have ⟨_, _, hτ₂t_n, _⟩ := hp_n
      dsimp only at hτ₂t_n
      have hp_val := (henv_n.2.1 y_n hy_n τ₁_n τ₂_n hEq_n hBA_n.le hp_n hBeq_n).1
      obtain ⟨_, hexit_n⟩ := boundaryMinimizer_strict_and_exitSlope hub
        (hx_pos n) hy_n ht₀ hp_n hBeq_n hBA_n
      have htτ_pos : 0 < t₀ - τ₂_n := sub_pos.mpr hτ₂t_n
      have htτ_lt : t₀ - τ₂_n < δ_t := by
        have h1 : (L / 2) * (t₀ - τ₂_n) < xSeq n := by
          have hex : L / 2 < xSeq n / (t₀ - τ₂_n) := by
            simp_rw [variationalSlope_def] at hgt; linarith
          exact (lt_div_iff₀ htτ_pos).mp hex
        have h2 : (L / 2) * (t₀ - τ₂_n) < (L / 2) * δ_t := lt_trans h1 hxs
        exact lt_of_mul_lt_mul_left h2 (by positivity)
      have hdist_τ : dist τ₂_n t₀ < δ_t := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos htτ_pos]
        exact htτ_lt
      simp_rw [variationalSlope_def]
      rw [hp_val, hexit_n, hβ_eq]
      exact hclose_t hdist_τ
    have hev_eq : (fun n ↦
        if L / 2 < variationalSlope k j u₀ u_b (xSeq n) t₀ ∧ xSeq n / t₀ < L / 2 then
          variationalSlope k j u₀ u_b (xSeq n) t₀
        else β) =ᶠ[atTop] (fun n ↦ variationalSlope k j u₀ u_b (xSeq n) t₀) := by
      filter_upwards [hev_pos] with n hn
      simp only [hn, and_self, ↓reduceIte]
    exact tendsto_nhds_unique hp_lim (hsub_lim.congr' hev_eq)
  · -- Nonpositive limit `L ≤ 0`: prove `β^2 ≤ L^2` by testing a boundary segment near `t₀`
    right
    refine ⟨hL_nonpos, ?_⟩
    have hβ_nn : 0 ≤ β := by rw [hβ_def]; exact posPart_nonneg _
    rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
    · rw [← hβ0]; simpa using sq_nonneg L
    · by_contra hlt_sq
      push Not at hlt_sq
      obtain ⟨ε, hε_def⟩ : ∃ ε, ε = (β ^ 2 - L ^ 2) / 4 := ⟨_, rfl⟩
      have hε_pos : 0 < ε := by rw [hε_def]; linarith
      -- Choose `η ∈ (0, t₀ / 2)` so `boundaryEnergyDensity ≥ β^2 / 2 - ε / 2` on `[t₀ - η, t₀]`
      -- and `L^2 * t₀ / (t₀ - η) < L^2 + ε / 2`
      have hbed_t0 : boundaryEnergyDensity k j u_b t₀ = β ^ 2 / 2 := by
        simp_rw [boundaryEnergyDensity_def]
        rw [hβ_eq]
      obtain ⟨δ₁, hδ₁, hclose_bed⟩ := Metric.continuousAt_iff.mp
        (continuous_boundaryEnergyDensity (k := k) (j := j) hub).continuousAt
        (ε / 2) (by positivity)
      have hcont_pos : Continuous (fun s ↦ posPart (u_b s + (-1 : ℝ) ^ j * k)) :=
        (hub.add continuous_const).max continuous_const
      obtain ⟨δ₂, hδ₂, hclose_pos⟩ := Metric.continuousAt_iff.mp
        hcont_pos.continuousAt (β / 2) (by positivity)
      have hcont_rat : ContinuousAt (fun s : ℝ ↦ L ^ 2 * t₀ / (t₀ - s)) 0 :=
        ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id)
          (by linarith)
      obtain ⟨δ₃, hδ₃, hclose_rat⟩ := Metric.continuousAt_iff.mp hcont_rat (ε / 2) (by positivity)
      obtain ⟨η, hη_def⟩ : ∃ η, η = min (min (t₀ / 2) (δ₁ / 2)) (min (δ₂ / 2) (δ₃ / 2)) :=
        ⟨_, rfl⟩
      have hη_pos : 0 < η := by
        rw [hη_def]
        exact lt_min (lt_min (by positivity) (by positivity))
          (lt_min (by positivity) (by positivity))
      have hη_t02 : η ≤ t₀ / 2 := by
        rw [hη_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
      have hη_d1 : η ≤ δ₁ / 2 := by
        rw [hη_def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
      have hη_d2 : η ≤ δ₂ / 2 := by
        rw [hη_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      have hη_d3 : η ≤ δ₃ / 2 := by
        rw [hη_def]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hη_lt_t0 : η < t₀ := by linarith
      have hbed_lb : ∀ s ∈ Icc (t₀ - η) t₀, β ^ 2 / 2 - ε / 2 ≤
          boundaryEnergyDensity k j u_b s := by
        intro s ⟨hs1, hs2⟩
        have hd : dist s t₀ < δ₁ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        have hc := hclose_bed hd
        rw [hbed_t0, Real.dist_eq] at hc
        linarith [(abs_lt.mp hc).1]
      have hpos_lb : ∀ s ∈ Icc (t₀ - η) t₀, β / 2 ≤ posPart (u_b s + (-1 : ℝ) ^ j * k) := by
        intro s ⟨hs1, hs2⟩
        have hd : dist s t₀ < δ₂ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        have hc := hclose_pos hd
        rw [← hβ_eq, Real.dist_eq] at hc
        linarith [(abs_lt.mp hc).1]
      have hrat_ub : L ^ 2 * t₀ / (t₀ - η) < L ^ 2 + ε / 2 := by
        have hd : dist η 0 < δ₃ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
          linarith
        have hc := hclose_rat hd
        simp only [sub_zero, mul_div_cancel_right₀ _ ht₀.ne', Real.dist_eq] at hc
        linarith [(abs_lt.mp hc).2]
      -- Pass to large `n` as `xSeq n → 0^+` and `p(xSeq n, t₀) → L ≤ 0`
      have hlim_yn_sq : Tendsto (fun n ↦
          ((xSeq n / t₀ - variationalSlope k j u₀ u_b (xSeq n) t₀) ^ 2) * (t₀ / (t₀ - η)))
          atTop (𝓝 (L ^ 2 * t₀ / (t₀ - η))) := by
        have h1 : Tendsto (fun n ↦ xSeq n / t₀ - variationalSlope k j u₀ u_b (xSeq n) t₀)
            atTop (𝓝 (-L)) := by
          simpa using (hx_lim.div_const t₀).sub hp_lim
        have h2 := (h1.pow 2).mul_const (t₀ / (t₀ - η))
        simpa [neg_sq, mul_div_assoc] using h2
      have hev1 : ∀ᶠ n in atTop,
          ((xSeq n / t₀ - variationalSlope k j u₀ u_b (xSeq n) t₀) ^ 2) * (t₀ / (t₀ - η)) <
            L ^ 2 + ε / 2 :=
        hlim_yn_sq.eventually (Iio_mem_nhds hrat_ub)
      have hev2 : ∀ᶠ n in atTop, variationalSlope k j u₀ u_b (xSeq n) t₀ < β / 2 :=
        hp_lim.eventually (Iio_mem_nhds (by linarith))
      have hev3 : ∀ᶠ n in atTop, xSeq n < min t₀ (min (β * η / 2)
          ((ε * η / 8) / (β + |L| + 2))) :=
        hx_lim.eventually (Iio_mem_nhds
          (lt_min ht₀ (lt_min (by positivity) (by positivity))))
      have hev4 : ∀ᶠ n in atTop, |variationalSlope k j u₀ u_b (xSeq n) t₀| < |L| + 1 :=
        hp_lim.abs.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
      obtain ⟨xn, hxn_def⟩ : ∃ xn, xn = xSeq n := ⟨_, rfl⟩
      rw [← hxn_def] at hn1 hn2 hn3 hn4
      have hxn_pos : 0 < xn := by rw [hxn_def]; exact hx_pos n
      have hxn_diff : DifferentiableAt ℝ
          (Function.uncurry (variationalPotential k j u₀ u_b)) (xn, t₀) := by
        rw [hxn_def]; exact hx_diff n
      obtain ⟨yn, hyn, hEq_n, _, _⟩ :=
        exists_minimizer_variationalPotential (k := k) (j := j) hu₀ hub hxn_pos ht₀
      have henv_n := variationalPotential_envelope_calculus (k := k) (j := j)
        hu₀ hub hxn_pos ht₀ hxn_diff
      obtain ⟨τ_exit, hτ_def⟩ : ∃ τ_exit, τ_exit = t₀ - xn / β := ⟨_, rfl⟩
      have hxn_t0 : xn < t₀ := lt_of_lt_of_le hn3 (min_le_left _ _)
      have hxn_βη : xn / β < η / 2 := by
        have h := lt_of_lt_of_le hn3 (le_trans (min_le_right _ _) (min_le_left _ _))
        rw [div_lt_iff₀ hβ_pos]
        linarith
      have hτ_exit_gt : t₀ - η < τ_exit := by linarith [hτ_def]
      have hτ_exit_lt : τ_exit < t₀ := by
        have : 0 < xn / β := by positivity
        linarith [hτ_def]
      have hint_exit_ge : (β ^ 2 - ε) * (η / 2) - β * xn / 2 ≤
          ∫ s in (t₀ - η)..τ_exit, boundaryEnergyDensity k j u_b s := by
        have h1 : (∫ _ in (t₀ - η)..τ_exit, (β ^ 2 / 2 - ε / 2)) ≤
            ∫ s in (t₀ - η)..τ_exit, boundaryEnergyDensity k j u_b s :=
          intervalIntegral.integral_mono_on hτ_exit_gt.le intervalIntegrable_const
            (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub (t₀ - η) τ_exit)
            (fun s ⟨hs1, hs2⟩ ↦ hbed_lb s ⟨hs1, le_trans hs2 hτ_exit_lt.le⟩)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hlen : τ_exit - (t₀ - η) = η - xn / β := by linarith [hτ_def]
        rw [hlen] at h1
        have hid_ex : (η - xn / β) * (β ^ 2 / 2 - ε / 2) =
            ((β ^ 2 - ε) * (η / 2) - β * xn / 2) + ε * xn / (2 * β) := by
          apply mul_right_cancel₀ (by positivity : (2 * β : ℝ) ≠ 0)
          calc
            (η - xn / β) * (β ^ 2 / 2 - ε / 2) * (2 * β)
                = (η * β - xn / β * β) * (β ^ 2 - ε) := by ring
            _ = (η * β - xn) * (β ^ 2 - ε) := by rw [div_mul_cancel₀ _ hβ_pos.ne']
            _ = ((β ^ 2 - ε) * η * β - β ^ 2 * xn) + ε * xn := by ring
            _ = ((β ^ 2 - ε) * η * β - β ^ 2 * xn) + (ε * xn / (2 * β)) * (2 * β) := by
                  rw [div_mul_cancel₀ _ (by positivity : (2 * β : ℝ) ≠ 0)]
            _ = (((β ^ 2 - ε) * (η / 2) - β * xn / 2) + ε * xn / (2 * β)) * (2 * β) := by ring
        have hex_pos : 0 < ε * xn / (2 * β) := by positivity
        linarith
      have hout_val : xn ^ 2 / (2 * (t₀ - τ_exit)) = β * xn / 2 := by
        rw [hτ_def]
        field_simp [hxn_pos.ne', hβ_pos.ne']
        ring
      have hxn_small : (β + |L| + 2) * xn < ε * η / 8 := by
        have h := lt_of_lt_of_le hn3 (le_trans (min_le_right _ _) (min_le_right _ _))
        have hm := (lt_div_iff₀ (by positivity : 0 < β + |L| + 2)).mp h
        linarith
      rcases le_or_gt (boundaryMinAction k j u_b xn yn t₀) (interiorAction xn yn t₀) with hBA | hAB
      · -- Subcase `B ≤ A`: `τ₂_n < t₀ - η`, so extending `τ₂_n` to `τ_exit` strictly lowers `B`!
        obtain ⟨τ₁_n, τ₂_n, hp_n, _, hBeq_n⟩ :=
          exists_minimizer_boundaryMinAction (k := k) (j := j) hub hxn_pos hyn ht₀
        have ⟨hτ₁0_n, hτ₁₂_n, hτ₂t_n, hy0_n⟩ := hp_n
        dsimp only at hτ₁0_n hτ₁₂_n hτ₂t_n hy0_n
        have hτ₂_lt : τ₂_n < t₀ - η := by
          rcases lt_or_eq_of_le hBA with hstrictB | htieB
          · obtain ⟨_, hexit_n⟩ := boundaryMinimizer_strict_and_exitSlope hub
              hxn_pos hyn ht₀ hp_n hBeq_n hstrictB
            have hp_val := (henv_n.2.1 yn hyn τ₁_n τ₂_n hEq_n hBA hp_n hBeq_n).1
            by_contra hge
            push Not at hge
            have hlb := hpos_lb τ₂_n ⟨hge, hτ₂t_n.le⟩
            simp_rw [variationalSlope_def] at hn2
            linarith
          · have htie_z := tie_minimizers_eq_zero_at_diff (k := k) (j := j)
              hu₀ hub hxn_pos ht₀ hyn hyn hxn_diff hEq_n htieB.symm.le hEq_n hBA hp_n hBeq_n
            linarith [htie_z.2.1]
        have hp_new : (τ₁_n, τ_exit) ∈ admissibleBoundaryTimes yn t₀ :=
          ⟨hτ₁0_n, le_trans hτ₁₂_n (lt_trans hτ₂_lt hτ_exit_gt).le, hτ_exit_lt, hy0_n⟩
        have hB_le_new : boundaryMinAction k j u_b xn yn t₀ ≤
            boundaryPathAction k j u_b xn yn t₀ τ₁_n τ_exit :=
          boundaryMinAction_le_of_mem (k := k) (j := j) hub xn hyn ht₀ hp_new
        -- Split `∫_{τ₁_n}^{τ_exit} = ∫_{τ₁_n}^{τ₂_n} + ∫_{τ₂_n}^{t₀ - η} + ∫_{t₀ - η}^{τ_exit}`
        have hint_split1 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub τ₁_n τ₂_n)
          (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub τ₂_n τ_exit)
        have hint_split2 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub τ₂_n (t₀ - η))
          (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub (t₀ - η) τ_exit)
        have hint_mid_nn : 0 ≤ ∫ s in τ₂_n..(t₀ - η), boundaryEnergyDensity k j u_b s :=
          intervalIntegral.integral_nonneg hτ₂_lt.le
            (fun s _ ↦ boundaryEnergyDensity_nonneg _ _ _ s)
        have hx_old_nn : 0 ≤ xn ^ 2 / (2 * (t₀ - τ₂_n)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        have hdiff_act : boundaryPathAction k j u_b xn yn t₀ τ₁_n τ_exit <
            boundaryPathAction k j u_b xn yn t₀ τ₁_n τ₂_n := by
          simp_rw [boundaryPathAction_def]
          rw [← hint_split1, ← hint_split2, hout_val]
          have hβxn : β * xn < ε * η / 8 := by
            have hle_c : β ≤ β + |L| + 2 := by linarith [abs_nonneg L]
            have hm := mul_le_mul_of_nonneg_right hle_c hxn_pos.le
            linarith
          have hgap : ε * η / 8 < (β ^ 2 - ε) * (η / 2) := by
            have h1 : ε / 4 < β ^ 2 - ε := by linarith [hε_def, sq_nonneg L]
            have hm := mul_lt_mul_of_pos_right h1 (by positivity : 0 < η / 2)
            linarith [show (ε / 4) * (η / 2) = ε * η / 8 by ring]
          linarith
        linarith
      · -- Subcase `A < B`: test `(t₀ - η, τ_exit)` in `B(xn, yn, t₀)` to contradict `A < B`!
        have hp_val := (henv_n.1 yn hyn hEq_n hAB.le).1
        have hp_test : (t₀ - η, τ_exit) ∈ admissibleBoundaryTimes yn t₀ :=
          ⟨by linarith, hτ_exit_gt.le, hτ_exit_lt, fun _ ↦ by linarith⟩
        have hB_le : boundaryMinAction k j u_b xn yn t₀ ≤
            boundaryPathAction k j u_b xn yn t₀ (t₀ - η) τ_exit :=
          boundaryMinAction_le_of_mem (k := k) (j := j) hub xn hyn ht₀ hp_test
        have hyn_eq : yn / t₀ = xn / t₀ - variationalSlope k j u₀ u_b xn t₀ := by
          simp_rw [variationalSlope_def]
          rw [hp_val]
          field_simp [ht₀.ne']
          ring
        have hyn_diff : yn ^ 2 / (2 * (t₀ - η)) - yn ^ 2 / (2 * t₀) =
            ((yn / t₀) ^ 2 * (t₀ / (t₀ - η))) * (η / 2) := by
          have ht0η : t₀ - η ≠ 0 := (sub_pos.mpr hη_lt_t0).ne'
          field_simp [ht₀.ne', ht0η]
          ring
        have hyn_ub : yn ^ 2 / (2 * (t₀ - η)) - yn ^ 2 / (2 * t₀) <
            (L ^ 2 + ε / 2) * (η / 2) := by
          rw [hyn_diff, hyn_eq]
          exact mul_lt_mul_of_pos_right hn1 (by positivity)
        have hA_lb : yn ^ 2 / (2 * t₀) - (|L| + 2) * xn ≤ interiorAction xn yn t₀ := by
          simp_rw [interiorAction_def]
          have hid_A : (xn - yn) ^ 2 / (2 * t₀) =
              yn ^ 2 / (2 * t₀) + xn * ((xn - yn) / t₀) - xn ^ 2 / (2 * t₀) := by
            field_simp [ht₀.ne']
            ring
          rw [hid_A, ← hp_val]
          have hpn_ge : -(|L| + 1) < variationalSlope k j u₀ u_b xn t₀ :=
            (abs_lt.mp hn4).1
          simp_rw [variationalSlope_def] at hpn_ge
          have hxn_div : xn ^ 2 / (2 * t₀) < xn := by
            rw [div_lt_iff₀ (by positivity : 0 < 2 * t₀)]
            have hm := mul_lt_mul_of_pos_left (by linarith : xn < 2 * t₀) hxn_pos
            linarith [show xn * xn = xn ^ 2 by ring, show xn * (2 * t₀) = 2 * t₀ * xn by ring]
          have hmul_ge : -(|L| + 1) * xn ≤
              xn * deriv (fun z ↦ variationalPotential k j u₀ u_b z t₀) xn := by
            have hm := mul_le_mul_of_nonneg_left hpn_ge.le hxn_pos.le
            linarith
          linarith
        simp_rw [boundaryPathAction_def] at hB_le
        rw [hout_val] at hB_le
        have hsum_xn : (|L| + 2) * xn + β * xn = (β + |L| + 2) * xn := by ring
        have hgap : (L ^ 2 + ε / 2) * (η / 2) - (β ^ 2 - ε) * (η / 2) =
            -(5 / 4) * (ε * η) := by
          rw [hε_def]; ring
        have hεη_pos : 0 < ε * η := mul_pos hε_pos hη_pos
        linarith

/-! ### 3.11 Packaged Repaired Theorem 3.1 (`main.tex`, lines 662–688, 734–798) -/

/-- **Theorem 3.1 (Eq. (3.13), repaired `main.tex`,
lines 662–688, 734–798)**:
For bounded integrable initial profile `u_0` and continuous boundary profile `u_b`:
1. For every `(x, t) ∈ quarterPlane`, the minimum in `U(x, t)` (3.10) is attained by some `y ≥ 0`,
   and `U` is locally Lipschitz on `quarterPlane` (globally Lipschitz on `{0 < x, 0 < t ≤ T}`).
2. **Parabolic / Hopf–Cole existence (`(3.1)`–`(3.2)`, `(3.18)`)**: for every `ε > 0`, the explicit
   Robin heat solution `w^ε = robinHeatSolution k j u₀ u_b ε` is strictly positive on
   `[0, ∞) × [0, ∞)`, satisfies `w^ε(x, 0) = exp(-U_0(x) / (2 ε))` and the exact Robin boundary
   condition `2 ε w^ε_x(0+, t) + (u_b(t) - (-1)^{j+1} k) w^ε(0, t) = 0`, and the Hopf–Cole pair
   `(u^ε, σ^ε)` solves the parabolic elastodynamics system `(3.1)` on the `c`-level set of the
   `j`-th Riemann invariant with boundary trace `(u_b(t_0), σ_b(t_0))`, continuity-point initial
   trace `(u_0(x_0), σ_0(x_0))`, and uniform `ε`-independent strip bounds on `(0, ∞) × (0, T]`.
3. **Vanishing-viscosity convergence (`ε → 0^+`)**: `-2 ε log w^ε → U` uniformly on `[0, R]` and
   pointwise, `(u^ε, σ^ε) → (u, σ)` almost everywhere on `quarterPlane` (at every Fréchet
   differentiability point of `U`) and distributionally against every compactly supported
   continuous test function `φ`.
4. **Explicit variational representation (`(3.13)`–`(3.14)`), weak solution, and initial trace**:
   for almost every `(x, t) ∈ quarterPlane`, every minimizer `(y, τ_1, τ_2)` reproduces
   `p(x, t) = variationalSlope k j u₀ u_b x t` via `(x - y) / t` when `A ≤ B` and `x / (t - τ_2)`
   when `B ≤ A` (with equality `x / t` on ties `A = B`); `(u, σ)` is a distributional weak solution
   of system `(1.1)` on `quarterPlane` and attains `(u_0, σ_0)` at every continuity point of `u_0`
   (alongside the Oleinik entropy jump `variationalVelocity_oleinik_entropy_jump` and repaired BLN
   boundary condition `variationalVelocity_repaired_bln_boundary`). -/
theorem theorem_3_1_levelSet_ibvp {k c M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) :
    let wε := robinHeatSolution k j u₀ u_b
    let uε := fun ε ↦ viscousLevelSetVelocity ε k j (wε ε)
    let σε := fun ε ↦ viscousLevelSetStress ε k c j (wε ε)
    let u := variationalVelocity k j u₀ u_b
    let σ := variationalStress k c j u₀ u_b
    (∀ x > 0, ∀ t > 0, ∃ y ≥ 0,
      combinedAction k j u_b x y t + initialPotential k j u₀ y =
        variationalPotential k j u₀ u_b x t) ∧
    LocallyLipschitzOn quarterPlane (Function.uncurry (variationalPotential k j u₀ u_b)) ∧
    (∀ ε > 0,
      (∀ x ≥ 0, ∀ t ≥ 0, 0 < wε ε x t) ∧
      (∀ x ≥ 0, wε ε x 0 = initialHeatExtension k j u₀ ε x) ∧
      (∀ t > 0,
        HasDerivWithinAt (fun z ↦ wε ε z t)
          (-(shiftedBurgersVel k j (u_b t) / (2 * ε)) * wε ε 0 t) (Ici 0) 0 ∧
        2 * ε * derivWithin (fun z ↦ wε ε z t) (Ici 0) 0 +
          (u_b t - (-1 : ℝ) ^ (j + 1) * k) * wε ε 0 t = 0) ∧
      IsParabolicElastodynamicsSolution ε k quarterPlane (uε ε) (σε ε) ∧
      (∀ x t, riemannInvariantJ k j (uε ε x t) (σε ε x t) = c) ∧
      (∀ t₀ > 0,
        Tendsto (fun p : ℝ × ℝ ↦ uε ε p.1 p.2) (𝓝[quarterPlane] (0, t₀)) (𝓝 (u_b t₀)) ∧
        Tendsto (fun p : ℝ × ℝ ↦ σε ε p.1 p.2) (𝓝[quarterPlane] (0, t₀))
          (𝓝 (levelSetStress k c j (u_b t₀)))) ∧
      (∀ x₀ > 0, ContinuousAt u₀ x₀ →
        Tendsto (fun p : ℝ × ℝ ↦ uε ε p.1 p.2) (𝓝[quarterPlane] (x₀, 0)) (𝓝 (u₀ x₀)) ∧
        Tendsto (fun p : ℝ × ℝ ↦ σε ε p.1 p.2) (𝓝[quarterPlane] (x₀, 0))
          (𝓝 (levelSetStress k c j (u₀ x₀))))) ∧
    (∀ T > 0, ∃ M_u ≥ 0, ∀ ε > 0, ∀ x > 0, ∀ t ∈ Ioc 0 T,
      |uε ε x t| ≤ M_u ∧ |σε ε x t| ≤ |k| * M_u + |c|) ∧
    ((∀ R > 0, ∀ t₀ > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Icc 0 R,
        |-2 * ε * Real.log (wε ε x t₀) - variationalPotential k j u₀ u_b x t₀| ≤ δ) ∧
      (∀ x ≥ 0, ∀ t₀ > 0,
        Tendsto (fun ε ↦ -2 * ε * Real.log (wε ε x t₀))
          (𝓝[>] 0) (𝓝 (variationalPotential k j u₀ u_b x t₀)))) ∧
    (∀ᵐ p : ℝ × ℝ ∂volume, p ∈ quarterPlane →
      Tendsto (fun ε ↦ uε ε p.1 p.2) (𝓝[>] 0) (𝓝 (u p.1 p.2)) ∧
      Tendsto (fun ε ↦ σε ε p.1 p.2) (𝓝[>] 0) (𝓝 (σ p.1 p.2))) ∧
    (∀ (εSeq : ℕ → ℝ), (∀ n, 0 < εSeq n) → Tendsto εSeq atTop (𝓝 0) →
      ∀ (φ : ℝ × ℝ → ℝ), Continuous φ → HasCompactSupport φ →
        (∀ n,
          IntegrableOn (fun p : ℝ × ℝ ↦ uε (εSeq n) p.1 p.2 * φ p) quarterPlane volume ∧
          IntegrableOn (fun p : ℝ × ℝ ↦ σε (εSeq n) p.1 p.2 * φ p) quarterPlane volume) ∧
        IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * φ p) quarterPlane volume ∧
        IntegrableOn (fun p : ℝ × ℝ ↦ σ p.1 p.2 * φ p) quarterPlane volume ∧
        Tendsto (fun n ↦ ∫ p in quarterPlane, uε (εSeq n) p.1 p.2 * φ p)
          atTop (𝓝 (∫ p in quarterPlane, u p.1 p.2 * φ p)) ∧
        Tendsto (fun n ↦ ∫ p in quarterPlane, σε (εSeq n) p.1 p.2 * φ p)
          atTop (𝓝 (∫ p in quarterPlane, σ p.1 p.2 * φ p))) ∧
    (∀ᵐ q : ℝ × ℝ ∂volume, q ∈ quarterPlane →
      ∀ y ≥ 0, ∀ τ₁ τ₂,
        combinedAction k j u_b q.1 y q.2 + initialPotential k j u₀ y =
          variationalPotential k j u₀ u_b q.1 q.2 →
        (τ₁, τ₂) ∈ admissibleBoundaryTimes y q.2 →
        boundaryPathAction k j u_b q.1 y q.2 τ₁ τ₂ = boundaryMinAction k j u_b q.1 y q.2 →
        variationalSlope k j u₀ u_b q.1 q.2 =
          if interiorAction q.1 y q.2 ≤ boundaryMinAction k j u_b q.1 y q.2
            then (q.1 - y) / q.2 else q.1 / (q.2 - τ₂)) ∧
    IsWeakLevelSetElastodynamicsSolution k c j u σ ∧
    (∀ x₀ > 0, ContinuousAt u₀ x₀ →
      let D := {p : ℝ × ℝ | p ∈ quarterPlane ∧
        DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) p}
      Tendsto (fun p : ℝ × ℝ ↦ u p.1 p.2) (𝓝[D] (x₀, 0)) (𝓝 (u₀ x₀)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ σ p.1 p.2) (𝓝[D] (x₀, 0)) (𝓝 (levelSetStress k c j (u₀ x₀)))) := by
  obtain ⟨hpar, hic, hbd, hpot, hae, hdist⟩ :=
    robinHeatSolution_existence_and_vanishing_viscosity (k := k) (c := c) (j := j) hu₀ hub
  refine ⟨fun x hx t ht ↦ ?_, locallyLipschitzOn_variationalPotential (k := k) (j := j) hu₀ hub,
    fun ε hε ↦ ⟨(hpar ε hε).1, (hpar ε hε).2.1, (hpar ε hε).2.2.1, (hpar ε hε).2.2.2.1,
      (hpar ε hε).2.2.2.2.1, (hpar ε hε).2.2.2.2.2, fun x₀ hx₀ hc ↦ hic ε hε x₀ hx₀ hc⟩,
    hbd, hpot, hae, hdist, ?_,
    variational_isWeakLevelSetElastodynamicsSolution (k := k) (c := c) (j := j) hu₀ hub,
    fun x₀ hx₀ hcont ↦ variationalVelocity_tendsto_initial_at_continuousAt
      (k := k) (c := c) (j := j) hu₀ hub hx₀ hcont⟩
  · obtain ⟨y, hy, hEq, _, _⟩ :=
      exists_minimizer_variationalPotential (k := k) (j := j) hu₀ hub hx ht
    exact ⟨y, hy, hEq⟩
  · filter_upwards [variationalSlope_eq_formula_ae (k := k) (j := j) hu₀ hub] with q hq hq_mem
    intro y hy τ₁ τ₂ hEq hp hBeq
    exact ((hq hq_mem).2 y hy τ₁ τ₂ hEq hp hBeq).1

end Papers.arxiv_2408_08748
