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

public import Papers.arxiv_2408_08748.Section3PathAction
public import TauCeti.Analysis.Calculus.Rademacher

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Lipschitz

/-!
# Section 3 (Part II): Attainment in `U(x, t)`, Global Lipschitz Regularity, and Envelope Calculus

This module establishes the attainment, Lipschitz regularity, Rademacher almost-everywhere
differentiability, and Hamilton–Jacobi envelope calculus of `U(x, t)`
(`\label{e3.10}`–`\label{e3.14}`, `main.tex`, lines 625–688):

1. **Attainment of `y(x, t) ≥ 0` in `U(x, t)` (`exists_minimizer_variationalPotential`)**:
   Coercivity of `Q(x, y, t) + U_0(y)`, explicit `#4821` `BddBelow` guard, attainment of `y(x, t)`,
   and equations (3.11) and (3.12).
2. **Global Lipschitz regularity (`lipschitzOnWith_variationalPotential_strip`)**:
   Uniform Lipschitz bound `4 M + 4 M^2` on every finite-horizon quarter-plane strip, yielding
   `LocallyLipschitzOn quarterPlane` and Rademacher almost-everywhere Fréchet differentiability
   `ae_differentiableAt_variationalPotential`.
3. **Envelope Hamilton–Jacobi and slope uniqueness (`variationalPotential_envelope_calculus`)**:
   At every point `(x, t) ∈ quarterPlane` of Fréchet differentiability of `U`, any active interior
   minimizer `y` satisfies `∂_x U(x, t) = (x - y) / t` (hence `y` is unique when `A ≤ B`), any
   active boundary exit time `τ_2` satisfies `∂_x U(x, t) = x / (t - τ_2)` (hence `τ_2` is unique
   when `B ≤ A`), both coincide at `x / t` whenever `A` and `B` tie, and `U` satisfies the exact
   inviscid Burgers Hamilton–Jacobi equation `∂_t U(x, t) + (1/2) (∂_x U(x, t))^2 = 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory
open scoped NNReal

/-! ### 3.4 Attainment of `y(x, t)` in `U(x, t)` and formulas (3.11)–(3.12) -/

/-- Bounded measurable initial data hypothesis on `[0, ∞)`: `u_0` is interval-integrable on every
`[0, y]` (`y ≥ 0`) and bounded by `M_0` (`|u_0(z)| ≤ M_0` for all `z ≥ 0`). -/
def IsBoundedIntegrableInitial (M₀ : ℝ) (u₀ : ℝ → ℝ) : Prop :=
  0 ≤ M₀ ∧
  (∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable u₀ volume a b) ∧
  (∀ z ≥ 0, |u₀ z| ≤ M₀)

/-- Every constant initial profile `u_0 ≡ c_0` satisfies `IsBoundedIntegrableInitial |c_0|`. -/
theorem isBoundedIntegrableInitial_const (c₀ : ℝ) :
    IsBoundedIntegrableInitial |c₀| (fun _ ↦ c₀) :=
  ⟨abs_nonneg c₀, fun _ _ _ _ ↦ intervalIntegrable_const, fun _ _ ↦ le_refl |c₀|⟩

/-- Non-constant bounded initial profile witness `u_0(z) = sin z` for
`IsBoundedIntegrableInitial 1`. -/
theorem isBoundedIntegrableInitial_sin :
    IsBoundedIntegrableInitial 1 Real.sin :=
  ⟨zero_le_one, fun a b _ _ ↦ Real.continuous_sin.intervalIntegrable a b,
    fun z _ ↦ Real.abs_sin_le_one z⟩

/-- Unbounded linear growth `u_0(z) = z` fails `IsBoundedIntegrableInitial M₀` for every
`M₀ : ℝ`. -/
theorem not_isBoundedIntegrableInitial_id (M₀ : ℝ) :
    ¬ IsBoundedIntegrableInitial M₀ id := by
  rintro ⟨hM₀, _, hbnd⟩
  have h := hbnd (M₀ + 1) (by linarith)
  simp only [id_eq, abs_of_pos (by linarith : 0 < M₀ + 1)] at h
  linarith

/-- Lipschitz estimate for `initialPotential`: if `|u_0| ≤ M_0` on `[0, ∞)`, then
`|U_0(y_2) - U_0(y_1)| ≤ (M_0 + |k|) |y_2 - y_1|` for all `y_1, y_2 ≥ 0`. -/
theorem abs_initialPotential_sub_le {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    |initialPotential k j u₀ y₂ - initialPotential k j u₀ y₁| ≤ (M₀ + |k|) * |y₂ - y₁| := by
  wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [abs_sub_comm (initialPotential _ _ _ _), abs_sub_comm y₂ y₁]
    exact this hy₂ hy₁ (le_of_not_ge hle)
  obtain ⟨_, hint, hbnd⟩ := hu₀
  have hsplit : (∫ z in (0 : ℝ)..y₂, u₀ z) - (∫ z in (0 : ℝ)..y₁, u₀ z) =
      ∫ z in y₁..y₂, u₀ z := by
    rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
      (hint 0 y₁ (le_refl 0) hy₁) (hint y₁ y₂ hy₁ hle)]
  have hdiff : initialPotential k j u₀ y₂ - initialPotential k j u₀ y₁ =
      (∫ z in y₁..y₂, u₀ z) + (-1 : ℝ) ^ j * k * (y₂ - y₁) := by
    simp_rw [initialPotential_def]
    linarith
  rw [hdiff]
  have hint_abs : |∫ z in y₁..y₂, u₀ z| ≤ M₀ * (y₂ - y₁) := by
    rw [abs_le]
    constructor
    · have h1 : (∫ _ in y₁..y₂, -M₀) ≤ ∫ z in y₁..y₂, u₀ z :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint y₁ y₂ hy₁ hle)
          (fun z ⟨hz1, _⟩ ↦ (abs_le.mp (hbnd z (by linarith))).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    · have h1 : (∫ z in y₁..y₂, u₀ z) ≤ ∫ _ in y₁..y₂, M₀ :=
        intervalIntegral.integral_mono_on hle (hint y₁ y₂ hy₁ hle) intervalIntegrable_const
          (fun z ⟨hz1, _⟩ ↦ (abs_le.mp (hbnd z (by linarith))).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
  have hsign : |(-1 : ℝ) ^ j * k * (y₂ - y₁)| = |k| * (y₂ - y₁) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  calc
    |(∫ z in y₁..y₂, u₀ z) + (-1 : ℝ) ^ j * k * (y₂ - y₁)|
        ≤ |∫ z in y₁..y₂, u₀ z| + |(-1 : ℝ) ^ j * k * (y₂ - y₁)| := abs_add_le _ _
    _ ≤ M₀ * (y₂ - y₁) + |k| * (y₂ - y₁) := by linarith
    _ = (M₀ + |k|) * (y₂ - y₁) := by ring

theorem continuousOn_initialPotential {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) :
    ContinuousOn (initialPotential k j u₀) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro y₁ hy₁ ε hε
  have hpos : 0 < M₀ + |k| + 1 := by linarith [hu₀.1, abs_nonneg k]
  refine ⟨ε / (M₀ + |k| + 1), div_pos hε hpos, fun y₂ hy₂ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hle := abs_initialPotential_sub_le (k := k) (j := j) hu₀ hy₁ hy₂
  have h1 : (M₀ + |k|) * |y₂ - y₁| ≤ (M₀ + |k| + 1) * |y₂ - y₁| := by
    nlinarith [abs_nonneg (y₂ - y₁)]
  have h2 : (M₀ + |k| + 1) * |y₂ - y₁| < ε := by
    have := (lt_div_iff₀' hpos).mp hdist
    linarith
  linarith

/-- Continuity of `y ↦ boundaryMinAction k j u_b x y t` on `[0, ∞)` for fixed `x > 0, t > 0`. -/
theorem continuousOn_boundaryMinAction_y {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ContinuousOn (fun y ↦ boundaryMinAction k j u_b x y t) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (continuous_boundaryEnergyDensity (k := k) (j := j) hub).continuousOn
  set C_b := boundaryEnergyDensity k j u_b s₀
  have hCb0 : 0 ≤ C_b := le_trans (boundaryEnergyDensity_nonneg k j u_b 0)
    (hs₀ ⟨le_refl 0, ht.le⟩)
  rcases eq_or_lt_of_le hy₀ with rfl | hy₀_pos
  · obtain ⟨τ₁_0, τ₂_0, hp0, h0_eq, hmin0⟩ :=
      exists_minimizer_boundaryMinAction hub hx (le_refl 0) ht
    have hτ₁_0 : τ₁_0 = 0 := h0_eq rfl
    subst hτ₁_0
    have ⟨_, h0_τ₂, hτ₂t, _⟩ := hp0
    dsimp only at h0_τ₂ hτ₂t
    have hcont_at_0 : ContinuousAt
        (fun η : ℝ ↦ -(∫ s in η..(max τ₂_0 η), boundaryEnergyDensity k j u_b s) +
          x ^ 2 / (2 * (t - max τ₂_0 η))) 0 := by
      have hmax_cont : Continuous (fun η : ℝ ↦ max τ₂_0 η) := continuous_const.max continuous_id
      have hprim : Continuous (fun z : ℝ ↦ ∫ s in (0 : ℝ)..z, boundaryEnergyDensity k j u_b s) :=
        continuous_iff_continuousAt.mpr fun z ↦
          ((continuous_boundaryEnergyDensity (k := k) (j := j)
            hub).integral_hasStrictDerivAt 0 z).hasDerivAt.continuousAt
      have hint_c : Continuous
          (fun η : ℝ ↦ ∫ s in η..(max τ₂_0 η), boundaryEnergyDensity k j u_b s) := by
        have heq : (fun η : ℝ ↦ ∫ s in η..(max τ₂_0 η), boundaryEnergyDensity k j u_b s) =
            fun η : ℝ ↦ (∫ s in (0 : ℝ)..(max τ₂_0 η), boundaryEnergyDensity k j u_b s) -
              (∫ s in (0 : ℝ)..η, boundaryEnergyDensity k j u_b s) := by
          ext η
          rw [eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_boundaryEnergyDensity hub 0 η)
            (intervalIntegrable_boundaryEnergyDensity hub η (max τ₂_0 η))]
        rw [heq]
        exact (hprim.comp hmax_cont).sub hprim
      have hden_c : ContinuousAt (fun η : ℝ ↦ x ^ 2 / (2 * (t - max τ₂_0 η))) 0 := by
        refine ContinuousAt.div continuousAt_const
          (continuousAt_const.mul (continuousAt_const.sub hmax_cont.continuousAt)) ?_
        simp only [max_eq_left h0_τ₂]
        linarith
      exact hint_c.continuousAt.neg.add hden_c
    rw [Metric.continuousAt_iff] at hcont_at_0
    obtain ⟨δ_η, hδ_η, hη_close⟩ := hcont_at_0 (ε / 2) (by positivity)
    set η := min (δ_η / 2) ((t - τ₂_0) / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
    have hη_lt_δ : dist η 0 < δ_η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      have : η ≤ δ_η / 2 := min_le_left _ _
      linarith
    have hclose := hη_close hη_lt_δ
    simp only [max_eq_left h0_τ₂, Real.dist_eq] at hclose
    set δ_y := Real.sqrt (η * ε)
    have hδ_y_pos : 0 < δ_y := Real.sqrt_pos.mpr (by positivity)
    refine ⟨δ_y, hδ_y_pos, fun y hy hdy ↦ ?_⟩
    rw [Real.dist_eq] at hdy ⊢
    have hlow : boundaryMinAction k j u_b x 0 t ≤ boundaryMinAction k j u_b x y t := by
      obtain ⟨τ₁_y, τ₂_y, hpy, _, hminy⟩ := exists_minimizer_boundaryMinAction hub hx hy ht
      rw [← hminy]
      have hp0_y : (τ₁_y, τ₂_y) ∈ admissibleBoundaryTimes 0 t :=
        ⟨hpy.1, hpy.2.1, hpy.2.2.1, fun h ↦ (lt_irrefl 0 h).elim⟩
      have hle_act : boundaryPathAction k j u_b x 0 t τ₁_y τ₂_y ≤
          boundaryPathAction k j u_b x y t τ₁_y τ₂_y := by
        simp_rw [boundaryPathAction_def]
        simp only [zero_pow two_ne_zero, zero_div]
        have hτ₁_nn : 0 ≤ τ₁_y := hpy.1
        have : 0 ≤ y ^ 2 / (2 * τ₁_y) := div_nonneg (sq_nonneg y) (by linarith)
        linarith
      exact le_trans (csInf_le (bddBelow_boundaryPathAction_admissible hub x (le_refl 0) ht)
        ⟨(τ₁_y, τ₂_y), hp0_y, rfl⟩) hle_act
    have hmax_lt_t : max τ₂_0 η < t := by
      refine max_lt hτ₂t ?_
      have : η ≤ (t - τ₂_0) / 2 := min_le_right _ _
      linarith [h0_τ₂]
    have hp_test : (η, max τ₂_0 η) ∈ admissibleBoundaryTimes y t :=
      ⟨hη_pos.le, le_max_right _ _, hmax_lt_t, fun _ ↦ hη_pos⟩
    have hy_sq : y ^ 2 / (2 * η) < ε / 2 := by
      have hy_lt : y < δ_y := by linarith [(abs_lt.mp hdy).2]
      have hsq : y ^ 2 < δ_y ^ 2 := (sq_lt_sq₀ hy hδ_y_pos.le).mpr hy_lt
      rw [Real.sq_sqrt (by positivity)] at hsq
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hup_test : boundaryMinAction k j u_b x y t ≤
        boundaryPathAction k j u_b x y t η (max τ₂_0 η) :=
      csInf_le (bddBelow_boundaryPathAction_admissible hub x hy ht)
        ⟨(η, max τ₂_0 η), hp_test, rfl⟩
    have hB0_eq : boundaryMinAction k j u_b x 0 t =
        -(∫ s in (0 : ℝ)..τ₂_0, boundaryEnergyDensity k j u_b s) +
          x ^ 2 / (2 * (t - τ₂_0)) := by
      rw [← hmin0]
      simp_rw [boundaryPathAction_def]
      ring
    have hact_test : boundaryPathAction k j u_b x y t η (max τ₂_0 η) <
        boundaryMinAction k j u_b x 0 t + ε := by
      simp_rw [boundaryPathAction_def]
      rw [hB0_eq]
      have hc2 := (abs_lt.mp hclose).2
      linarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  · set y_lo := y₀ / 2
    set y_hi := 2 * y₀
    have hy_lo_pos : 0 < y_lo := by dsimp [y_lo]; positivity
    set U_top := (2 * y₀) ^ 2 / (2 * (t / 3)) + x ^ 2 / (2 * (t - 2 * t / 3))
    have hU_nn : 0 ≤ U_top := by
      dsimp [U_top]
      have ht3 : 0 < 2 * (t - 2 * t / 3) := by linarith
      exact add_nonneg (by positivity) (div_nonneg (sq_nonneg x) ht3.le)
    have hden_U_pos : 0 < 2 * (U_top + C_b * t + 1) := by
      have : 0 ≤ C_b * t := mul_nonneg hCb0 ht.le
      linarith
    set τ_min := y_lo ^ 2 / (2 * (U_top + C_b * t + 1))
    have hτ_min_pos : 0 < τ_min := div_pos (by positivity) hden_U_pos
    have hmin_tau : ∀ y ∈ Icc y_lo y_hi, ∀ τ₁ τ₂,
        (τ₁, τ₂) ∈ admissibleBoundaryTimes y t →
        boundaryPathAction k j u_b x y t τ₁ τ₂ = boundaryMinAction k j u_b x y t →
        τ_min ≤ τ₁ := by
      intro y ⟨hylo, hyhi⟩ τ₁ τ₂ hp hmin_eq
      have hy_pos : 0 < y := lt_of_lt_of_le hy_lo_pos hylo
      have hτ₁_pos : 0 < τ₁ := hp.2.2.2 hy_pos
      have hp_ref : (t / 3, 2 * t / 3) ∈ admissibleBoundaryTimes y t :=
        ⟨by positivity, by linarith, by linarith, fun _ ↦ by positivity⟩
      have hle_ref : boundaryPathAction k j u_b x y t τ₁ τ₂ ≤ U_top := by
        have h1 : boundaryPathAction k j u_b x y t τ₁ τ₂ ≤
            boundaryPathAction k j u_b x y t (t / 3) (2 * t / 3) := by
          rw [hmin_eq]
          exact csInf_le (bddBelow_boundaryPathAction_admissible hub x hy_pos.le ht)
            ⟨(t / 3, 2 * t / 3), hp_ref, rfl⟩
        have h2 : boundaryPathAction k j u_b x y t (t / 3) (2 * t / 3) ≤ U_top := by
          simp_rw [boundaryPathAction_def]
          have hint_nn : 0 ≤ ∫ s in (t / 3)..(2 * t / 3), boundaryEnergyDensity k j u_b s :=
            intervalIntegral.integral_nonneg (by linarith)
              (fun s _ ↦ boundaryEnergyDensity_nonneg k j u_b s)
          have hy_sq_le : y ^ 2 / (2 * (t / 3)) ≤ (2 * y₀) ^ 2 / (2 * (t / 3)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact (sq_le_sq₀ hy_pos.le (by positivity)).mpr hyhi
          dsimp [U_top]
          linarith
        linarith
      have hint_le : (∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) ≤ C_b * t := by
        have h1 : (∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) ≤ ∫ _ in τ₁..τ₂, C_b :=
          intervalIntegral.integral_mono_on hp.2.1
            (intervalIntegrable_boundaryEnergyDensity hub τ₁ τ₂) intervalIntegrable_const
            (fun s ⟨hs1, hs2⟩ ↦ hs₀ ⟨by linarith [hp.1], by linarith [hp.2.2.1]⟩)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hlen : τ₂ - τ₁ ≤ t := by linarith [hp.1, hp.2.2.1]
        have hmul_cb := mul_le_mul_of_nonneg_right hlen hCb0
        linarith
      have hy_term_le : y_lo ^ 2 / (2 * τ₁) ≤ U_top + C_b * t := by
        have hy_ge : y_lo ^ 2 / (2 * τ₁) ≤ y ^ 2 / (2 * τ₁) := by
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          exact (sq_le_sq₀ hy_lo_pos.le hy_pos.le).mpr hylo
        have hx_nn : 0 ≤ x ^ 2 / (2 * (t - τ₂)) := by
          have : 0 < t - τ₂ := sub_pos.mpr hp.2.2.1
          positivity
        simp_rw [boundaryPathAction_def] at hle_ref
        linarith
      dsimp [τ_min]
      rw [div_le_iff₀ hden_U_pos]
      have hmul := (div_le_iff₀ (by linarith : 0 < 2 * τ₁)).mp hy_term_le
      linarith
    set L_y := 4 * y₀ / (2 * τ_min) + 1
    have hL_pos : 0 < L_y := by dsimp [L_y]; positivity
    set δ := min (y₀ / 2) (ε / L_y)
    have hδ_pos : 0 < δ := lt_min hy_lo_pos (by positivity)
    refine ⟨δ, hδ_pos, fun y hy hdy ↦ ?_⟩
    rw [Real.dist_eq] at hdy ⊢
    have hy_mem : y ∈ Icc y_lo y_hi := by
      have h1 := (abs_lt.mp hdy).1
      have h2 := (abs_lt.mp hdy).2
      have hδ1 : δ ≤ y₀ / 2 := min_le_left _ _
      exact ⟨by dsimp [y_lo]; linarith, by dsimp [y_hi]; linarith⟩
    have hy₀_mem : y₀ ∈ Icc y_lo y_hi := ⟨by dsimp [y_lo]; linarith, by dsimp [y_hi]; linarith⟩
    have hside : ∀ a ∈ Icc y_lo y_hi, ∀ b ∈ Icc y_lo y_hi,
        boundaryMinAction k j u_b x a t - boundaryMinAction k j u_b x b t ≤
          (4 * y₀ / (2 * τ_min)) * |a - b| := by
      intro a ha b hb
      have ha0 : 0 ≤ a := le_trans hy_lo_pos.le ha.1
      have hb_pos : 0 < b := lt_of_lt_of_le hy_lo_pos hb.1
      obtain ⟨τ₁_b, τ₂_b, hpb, _, hminb⟩ := exists_minimizer_boundaryMinAction hub hx hb_pos.le ht
      have hτ_ge : τ_min ≤ τ₁_b := hmin_tau b hb τ₁_b τ₂_b hpb hminb
      have hτ₁_b_pos : 0 < τ₁_b := lt_of_lt_of_le hτ_min_pos hτ_ge
      have hpa : (τ₁_b, τ₂_b) ∈ admissibleBoundaryTimes a t :=
        ⟨hpb.1, hpb.2.1, hpb.2.2.1, fun _ ↦ hpb.2.2.2 hb_pos⟩
      have hBa : boundaryMinAction k j u_b x a t ≤ boundaryPathAction k j u_b x a t τ₁_b τ₂_b :=
        csInf_le (bddBelow_boundaryPathAction_admissible hub x ha0 ht) ⟨(τ₁_b, τ₂_b), hpa, rfl⟩
      rw [← hminb]
      have hdiff : boundaryPathAction k j u_b x a t τ₁_b τ₂_b -
          boundaryPathAction k j u_b x b t τ₁_b τ₂_b = (a + b) * (a - b) / (2 * τ₁_b) := by
        simp_rw [boundaryPathAction_def]
        ring
      have hle1 : boundaryMinAction k j u_b x a t -
          boundaryPathAction k j u_b x b t τ₁_b τ₂_b ≤ (a + b) * (a - b) / (2 * τ₁_b) := by linarith
      have ha2 : a ≤ 2 * y₀ := ha.2
      have hb2 : b ≤ 2 * y₀ := hb.2
      have hab_sum : a + b ≤ 4 * y₀ := by linarith
      have h1 : (a + b) * (a - b) / (2 * τ₁_b) ≤ (a + b) * |a - b| / (2 * τ₁_b) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      have h2a : (a + b) * |a - b| / (2 * τ₁_b) ≤ (4 * y₀) * |a - b| / (2 * τ₁_b) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        exact mul_le_mul_of_nonneg_right hab_sum (abs_nonneg _)
      have h2b : (4 * y₀) * |a - b| / (2 * τ₁_b) ≤ (4 * y₀) * |a - b| / (2 * τ_min) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) (abs_nonneg _))
          (by linarith) (by linarith)
      linarith [show 4 * y₀ * |a - b| / (2 * τ_min) = (4 * y₀ / (2 * τ_min)) * |a - b| by ring]
    have hs1 := hside y hy_mem y₀ hy₀_mem
    have hs2 := hside y₀ hy₀_mem y hy_mem
    rw [abs_sub_comm y₀ y] at hs2
    have habs : |boundaryMinAction k j u_b x y t - boundaryMinAction k j u_b x y₀ t| ≤
        L_y * |y - y₀| := by
      rw [abs_le]
      dsimp [L_y]
      rw [add_mul, one_mul]
      exact ⟨by linarith [abs_nonneg (y - y₀)], by linarith [abs_nonneg (y - y₀)]⟩
    have hδ2 : |y - y₀| < ε / L_y := lt_of_lt_of_le hdy (min_le_right _ _)
    have hmul := (lt_div_iff₀' hL_pos).mp hδ2
    linarith

/-- Coercivity lower bound on `Q(x, y, t) + U_0(y)` for `y ≥ 0`. -/
theorem combinedAction_add_initialPotential_lower_bound {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x y t C_b : ℝ} (_hx : 0 < x) (hy : 0 ≤ y) (ht : 0 < t)
    (hCb : ∀ s ∈ Icc 0 t, boundaryEnergyDensity k j u_b s ≤ C_b) :
    min ((x - y) ^ 2 / (2 * t)) (-C_b * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t)) -
      (M₀ + |k|) * y ≤
      combinedAction k j u_b x y t + initialPotential k j u₀ y := by
  have hB_ge : -C_b * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t) ≤
      boundaryMinAction k j u_b x y t := by
    refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
    rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
    exact boundaryPathAction_ge_of_bound hub hy ht hCb hp
  have hQ_ge : min ((x - y) ^ 2 / (2 * t)) (-C_b * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t)) ≤
      combinedAction k j u_b x y t :=
    min_le_min_left (interiorAction x y t) hB_ge
  have hU0_ge : -(M₀ + |k|) * y ≤ initialPotential k j u₀ y := by
    have h0 : initialPotential k j u₀ 0 = 0 := by simp [initialPotential_def]
    have habs := abs_initialPotential_sub_le (k := k) (j := j) hu₀ (le_refl 0) hy
    rw [h0, sub_zero, sub_zero, abs_of_nonneg hy] at habs
    linarith [(abs_le.mp habs).1]
  linarith

/-- Explicit `#4821` `BddBelow` guard for `variationalPotential`. -/
theorem bddBelow_variationalObjective {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    BddBelow
      ((fun y : ℝ ↦ combinedAction k j u_b x y t + initialPotential k j u₀ y) '' Ici 0) := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (continuous_boundaryEnergyDensity hub).continuousOn
  set C_b := boundaryEnergyDensity k j u_b s₀
  set L₀ := M₀ + |k|
  refine ⟨min (-L₀ * x - L₀ ^ 2 * t / 2) (-C_b * t - L₀ ^ 2 * t / 2), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hlow := combinedAction_add_initialPotential_lower_bound hu₀ hub hx hy ht (fun s hs ↦ hs₀ hs)
  have hsq1 : -L₀ * x - L₀ ^ 2 * t / 2 ≤ (x - y) ^ 2 / (2 * t) - L₀ * y := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have : 0 ≤ (y - (x + L₀ * t)) ^ 2 := sq_nonneg _
    nlinarith
  have hsq2 : -C_b * t - L₀ ^ 2 * t / 2 ≤
      -C_b * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t) - L₀ * y := by
    have hx_nn : 0 ≤ x ^ 2 / (2 * t) := by positivity
    have hy_sq : -L₀ ^ 2 * t / 2 ≤ y ^ 2 / (2 * t) - L₀ * y := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have : 0 ≤ (y - L₀ * t) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  rcases le_total ((x - y) ^ 2 / (2 * t))
      (-C_b * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t)) with h | h
  · rw [min_eq_left h] at hlow
    exact le_trans (min_le_left _ _) (by dsimp [L₀] at hsq1; linarith)
  · rw [min_eq_right h] at hlow
    exact le_trans (min_le_right _ _) (by dsimp [L₀] at hsq2; linarith)

/-- Pointwise upper-bound helper for `boundaryMinAction` at any admissible `(τ_1, τ_2)`. -/
theorem boundaryMinAction_le_of_mem {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) (x : ℝ) {y t τ₁ τ₂ : ℝ} (hy : 0 ≤ y) (ht : 0 < t)
    (hp : (τ₁, τ₂) ∈ admissibleBoundaryTimes y t) :
    boundaryMinAction k j u_b x y t ≤ boundaryPathAction k j u_b x y t τ₁ τ₂ :=
  csInf_le (bddBelow_boundaryPathAction_admissible hub x hy ht) ⟨(τ₁, τ₂), hp, rfl⟩

/-- Pointwise upper-bound helper for `variationalPotential` at any `y ≥ 0`. -/
theorem variationalPotential_le_of_nonneg {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ht : 0 < t) :
    variationalPotential k j u₀ u_b x t ≤
      combinedAction k j u_b x y t + initialPotential k j u₀ y :=
  csInf_le (bddBelow_variationalObjective hu₀ hub hx ht) ⟨y, hy, rfl⟩

/-- **Theorem 3.1 (Attainment part, `\label{e3.10}`–`\label{e3.12}`, `main.tex`, lines 634–654,
662–665)**: for every `x > 0, t > 0`, the minimum in `U(x, t)` is achieved at
some `y(x, t) ≥ 0`, satisfying equation (3.11) when `A(x, y, t) ≤ B(x, y, t)` and equation (3.12)
when `B(x, y, t) < A(x, y, t)`. -/
theorem exists_minimizer_variationalPotential {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ∃ y ≥ 0,
      combinedAction k j u_b x y t + initialPotential k j u₀ y =
        variationalPotential k j u₀ u_b x t ∧
      (interiorAction x y t ≤ boundaryMinAction k j u_b x y t →
        variationalPotential k j u₀ u_b x t =
          (x - y) ^ 2 / (2 * t) + initialPotential k j u₀ y) ∧
      (boundaryMinAction k j u_b x y t < interiorAction x y t →
        ∃ τ₁ τ₂ : ℝ, (τ₁, τ₂) ∈ admissibleBoundaryTimes y t ∧ τ₁ < τ₂ ∧
          variationalPotential k j u₀ u_b x t =
            boundaryPathAction k j u_b x y t τ₁ τ₂ + initialPotential k j u₀ y) := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (continuous_boundaryEnergyDensity (k := k) (j := j) hub).continuousOn
  set C_b := boundaryEnergyDensity k j u_b s₀
  have hCb0 : 0 ≤ C_b := le_trans (boundaryEnergyDensity_nonneg k j u_b 0)
    (hs₀ ⟨le_refl 0, ht.le⟩)
  set L₀ := M₀ + |k|
  have hL₀_nn : 0 ≤ L₀ := by dsimp [L₀]; linarith [hu₀.1, abs_nonneg k]
  have hL₀t_nn : 0 ≤ L₀ * t := mul_nonneg hL₀_nn ht.le
  have hL₀x_nn : 0 ≤ L₀ * x := mul_nonneg hL₀_nn hx.le
  have hCbt_nn : 0 ≤ C_b * t := mul_nonneg hCb0 ht.le
  set V_ref := combinedAction k j u_b x x t + initialPotential k j u₀ x
  have hV_ref_le : V_ref ≤ L₀ * x := by
    have hQ : combinedAction k j u_b x x t ≤ 0 := by
      have : interiorAction x x t = 0 := by simp [interiorAction_def]
      exact le_trans (min_le_left _ _) this.le
    have hU0 : initialPotential k j u₀ x ≤ L₀ * x := by
      have h0 : initialPotential k j u₀ 0 = 0 := by simp [initialPotential_def]
      have habs := abs_initialPotential_sub_le (k := k) (j := j) hu₀ (le_refl 0) hx.le
      rw [h0, sub_zero, sub_zero, abs_of_pos hx] at habs
      exact (abs_le.mp habs).2
    dsimp [V_ref]
    linarith
  set R := 2 * x + 4 * (L₀ + 1) * t + Real.sqrt (2 * t * (C_b * t + L₀ * x + 1))
  have hx_mem_R : x ∈ Icc 0 R := by
    refine ⟨hx.le, ?_⟩
    dsimp [R]
    have hsq_nn : 0 ≤ Real.sqrt (2 * t * (C_b * t + L₀ * x + 1)) := Real.sqrt_nonneg _
    have hexp : 4 * (L₀ + 1) * t = 4 * (L₀ * t) + 4 * t := by ring
    linarith
  have hcont_obj : ContinuousOn
      (fun y : ℝ ↦ combinedAction k j u_b x y t + initialPotential k j u₀ y) (Icc 0 R) := by
    have hA : ContinuousOn (fun y : ℝ ↦ interiorAction x y t) (Icc 0 R) := by
      simp_rw [interiorAction_def]
      exact ((continuousOn_const.fun_sub continuousOn_id).pow 2).div_const (2 * t)
    have hB : ContinuousOn (fun y : ℝ ↦ boundaryMinAction k j u_b x y t) (Icc 0 R) :=
      (continuousOn_boundaryMinAction_y hub hx ht).mono Icc_subset_Ici_self
    exact (hA.inf hB).fun_add ((continuousOn_initialPotential hu₀).mono Icc_subset_Ici_self)
  obtain ⟨y_s, hy_s_mem, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx_mem_R⟩ hcont_obj
  have hy_s_le_Vref : combinedAction k j u_b x y_s t + initialPotential k j u₀ y_s ≤ V_ref :=
    hmin hx_mem_R
  have hEq : combinedAction k j u_b x y_s t + initialPotential k j u₀ y_s =
      variationalPotential k j u₀ u_b x t := by
    apply le_antisymm
    · refine le_csInf (nonempty_Ici.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyR : y ≤ R
      · exact hmin ⟨hy, hyR⟩
      · have hgt : R < y := not_le.mp hyR
        have hlow := combinedAction_add_initialPotential_lower_bound hu₀ hub hx hy ht
          (fun s hs ↦ hs₀ hs)
        have hexp : 4 * (L₀ + 1) * t = 4 * (L₀ * t) + 4 * t := by ring
        have hsq_nn : 0 ≤ Real.sqrt (2 * t * (C_b * t + L₀ * x + 1)) := Real.sqrt_nonneg _
        have hy_gt_2x : 2 * x + 4 * (L₀ * t) + 4 * t < y := by
          dsimp [R] at hgt
          linarith
        have hy_pos : 0 < y := by linarith
        have hbr1 : L₀ * x < (x - y) ^ 2 / (2 * t) - L₀ * y := by
          rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
          have hx_lt_y : x < y := by linarith
          have hLx_le : L₀ * x ≤ L₀ * y := mul_le_mul_of_nonneg_left hx_lt_y.le hL₀_nn
          have hlhs_le : (L₀ * x + L₀ * y) * (2 * t) ≤ 4 * y * (L₀ * t) := by
            have h1 := mul_le_mul_of_nonneg_right
              (show L₀ * x + L₀ * y ≤ 2 * (L₀ * y) by linarith) (by positivity : 0 ≤ 2 * t)
            linarith [show 2 * (L₀ * y) * (2 * t) = 4 * y * (L₀ * t) by ring]
          set A := y / 2
          set B := 2 * (L₀ * t) + 2 * t
          have hA_pos : 0 < A := by dsimp [A]; positivity
          have hB_pos : 0 < B := by dsimp [B]; linarith
          have hAB_lt : A + B < y - x := by dsimp [A, B]; linarith
          have hsq_lt : (A + B) ^ 2 < (y - x) ^ 2 :=
            (sq_lt_sq₀ (by positivity) (by linarith)).mpr hAB_lt
          have h4AB : 4 * A * B ≤ (A + B) ^ 2 := by
            have : 0 ≤ (A - B) ^ 2 := sq_nonneg _
            linarith [show (A + B) ^ 2 - 4 * A * B = (A - B) ^ 2 by ring]
          have h4AB_eq : 4 * A * B = 4 * y * (L₀ * t) + 4 * (y * t) := by dsimp [A, B]; ring
          have hyt_pos : 0 < y * t := mul_pos hy_pos ht
          have hsymm : (x - y) ^ 2 = (y - x) ^ 2 := by ring
          linarith
        have hbr2 : L₀ * x < -C_b * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t) - L₀ * y := by
          have hy_sub : Real.sqrt (2 * t * (C_b * t + L₀ * x + 1)) < y - 2 * (L₀ * t) := by
            dsimp [R] at hgt
            linarith
          have hrad_nn : 0 ≤ 2 * t * (C_b * t + L₀ * x + 1) :=
            mul_nonneg (by positivity) (by linarith)
          have hsq : 2 * t * (C_b * t + L₀ * x + 1) < (y - 2 * (L₀ * t)) ^ 2 := by
            have h := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith)).mpr hy_sub
            rwa [Real.sq_sqrt hrad_nn] at h
          have hx_nn : 0 ≤ x ^ 2 / (2 * t) := by positivity
          have h3 : C_b * t + L₀ * x + L₀ * y < y ^ 2 / (2 * t) := by
            rw [lt_div_iff₀ (by positivity)]
            have hy_ge : 2 * (L₀ * t) ≤ y := by linarith
            have hmul_nn : 0 ≤ (y - 2 * (L₀ * t)) * (2 * (L₀ * t)) :=
              mul_nonneg (by linarith) (by linarith)
            have hquad : (y - 2 * (L₀ * t)) ^ 2 ≤ y ^ 2 - 2 * y * (L₀ * t) := by
              linarith [show (y - 2 * (L₀ * t)) ^ 2 + (y - 2 * (L₀ * t)) * (2 * (L₀ * t)) =
                y ^ 2 - 2 * y * (L₀ * t) by ring]
            have hlin_id : (C_b * t + L₀ * x + L₀ * y) * (2 * t) + 2 * t =
                2 * t * (C_b * t + L₀ * x + 1) + 2 * y * (L₀ * t) := by ring
            linarith
          linarith
        have hmin_gt : L₀ * x <
            min ((x - y) ^ 2 / (2 * t)) (-C_b * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t)) -
              L₀ * y := by
          rcases le_total ((x - y) ^ 2 / (2 * t))
              (-C_b * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t)) with h | h
          · rwa [min_eq_left h]
          · rwa [min_eq_right h]
        dsimp [L₀] at hmin_gt
        linarith
    · exact csInf_le (bddBelow_variationalObjective hu₀ hub hx ht) ⟨y_s, hy_s_mem.1, rfl⟩
  refine ⟨y_s, hy_s_mem.1, hEq, ?_, ?_⟩
  · intro hAB
    rw [← hEq, combinedAction_def, min_eq_left hAB, interiorAction_def]
  · intro hBA
    obtain ⟨τ₁, τ₂, hp, _, hB_eq⟩ := exists_minimizer_boundaryMinAction hub hx hy_s_mem.1 ht
    obtain ⟨hstrict, _⟩ := boundaryMinimizer_strict_and_exitSlope hub hx hy_s_mem.1 ht hp hB_eq hBA
    refine ⟨τ₁, τ₂, hp, hstrict, ?_⟩
    rw [← hEq, combinedAction_def, min_eq_right hBA.le, ← hB_eq]

/-! ### 3.5 Global Lipschitz regularity on `{x > 0, 0 < t ≤ T}` and a.e. differentiability -/

/-- A priori slope bound for interior minimizers: if `A(x, y, t) + U_0(y) ≤ U_0(x)` with `y ≥ 0`
and `t > 0`, then `|x - y| ≤ 2 (M_0 + |k|) t`. -/
theorem interiorMinimizer_slope_le {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {x y t : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (ht : 0 < t)
    (hle : interiorAction x y t + initialPotential k j u₀ y ≤ initialPotential k j u₀ x) :
    |x - y| ≤ 2 * (M₀ + |k|) * t := by
  have habs := abs_initialPotential_sub_le (k := k) (j := j) hu₀ hy hx.le
  have h1 : (x - y) ^ 2 / (2 * t) ≤ (M₀ + |k|) * |x - y| := by
    simp_rw [interiorAction_def] at hle
    linarith [(abs_le.mp habs).2]
  have h2 : |x - y| ^ 2 ≤ 2 * (M₀ + |k|) * t * |x - y| := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * t)).mp h1
    rw [sq_abs]
    linarith [show (M₀ + |k|) * |x - y| * (2 * t) = 2 * (M₀ + |k|) * t * |x - y| by ring]
  by_cases h0 : |x - y| = 0
  · rw [h0]
    exact mul_nonneg (by linarith [hu₀.1, abs_nonneg k]) ht.le
  · have hpos : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have hrew : |x - y| * |x - y| ≤ (2 * (M₀ + |k|) * t) * |x - y| := by
      rwa [sq] at h2
    exact le_of_mul_le_mul_right hrew hpos

/-- **Global Lipschitz continuity of `U(x, t)` on `(0, ∞) × (0, T]` (`main.tex`, lines 625–629,
665–666)**: for every `T > 0`, bounded measurable `u_0`, and continuous `u_b`, the value function
`U(x, t)` is globally Lipschitz on `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ T}`. -/
theorem lipschitzOnWith_variationalPotential_strip {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (Function.uncurry (variationalPotential k j u₀ u_b))
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ T} := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    (posPart_lipschitz.continuous.comp (hub.add continuous_const)).continuousOn
  obtain ⟨M, hM_def⟩ :
      ∃ M : ℝ, M = max (M₀ + |k|) (max (posPart (u_b s₀ + (-1 : ℝ) ^ j * k)) 1) := ⟨_, rfl⟩
  have hM_ge1 : 1 ≤ M := by
    rw [hM_def]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_L0 : M₀ + |k| ≤ M := by rw [hM_def]; exact le_max_left _ _
  have hM_Mb : posPart (u_b s₀ + (-1 : ℝ) ^ j * k) ≤ M := by
    rw [hM_def]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨L_val, hL_def⟩ : ∃ L_val : ℝ, L_val = 4 * M + 4 * M ^ 2 := ⟨_, rfl⟩
  have hL_nn : 0 ≤ L_val := by rw [hL_def]; positivity
  set K : ℝ≥0 := ⟨L_val, hL_nn⟩
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ T}
  have hS_conv : Convex ℝ S := by
    rintro ⟨x₁, t₁⟩ hx₁_mem ⟨x₂, t₂⟩ hx₂_mem u v hu hv huv
    obtain ⟨hx₁, ht₁, hT₁⟩ : 0 < x₁ ∧ 0 < t₁ ∧ t₁ ≤ T := hx₁_mem
    obtain ⟨hx₂, ht₂, hT₂⟩ : 0 < x₂ ∧ 0 < t₂ ∧ t₂ ≤ T := hx₂_mem
    simp only [S, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp only [zero_add] at huv; rw [zero_mul, zero_add, huv, one_mul]; exact hx₂
      · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hx₁) (mul_nonneg hv hx₂.le)
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp only [zero_add] at huv; rw [zero_mul, zero_add, huv, one_mul]; exact ht₂
      · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos ht₁) (mul_nonneg hv ht₂.le)
    · calc
        u * t₁ + v * t₂ ≤ u * T + v * T :=
          add_le_add (mul_le_mul_of_nonneg_left hT₁ hu) (mul_le_mul_of_nonneg_left hT₂ hv)
        _ = (u + v) * T := by ring
        _ = T := by rw [huv, one_mul]
  have hone_side : ∀ a b c d : ℝ,
      (a, b) ∈ S → (c, d) ∈ S →
      |c - a| ≤ M * b → |c - a| ≤ a / 2 → |d - b| ≤ b / 3 → |d - b| ≤ a / (2 * M) →
      variationalPotential k j u₀ u_b c d - variationalPotential k j u₀ u_b a b ≤
        L_val * max |c - a| |d - b| := by
    intro a b c d hab hcd hca_Mb hca_a hdb_b hdM
    obtain ⟨ha, hb, hbT⟩ : 0 < a ∧ 0 < b ∧ b ≤ T := hab
    obtain ⟨hc, hd, _⟩ : 0 < c ∧ 0 < d ∧ d ≤ T := hcd
    obtain ⟨y, hy, _, hcaseA, hcaseB⟩ := exists_minimizer_variationalPotential hu₀ hub ha hb
    have hU_le_U0a : variationalPotential k j u₀ u_b a b ≤ initialPotential k j u₀ a := by
      have h1 : combinedAction k j u_b a a b + initialPotential k j u₀ a ≤
          initialPotential k j u₀ a := by
        have hA0 : interiorAction a a b = 0 := by simp [interiorAction_def]
        have : combinedAction k j u_b a a b ≤ 0 := le_trans (min_le_left _ _) hA0.le
        linarith
      exact le_trans (csInf_le (bddBelow_variationalObjective hu₀ hub ha hb) ⟨a, ha.le, rfl⟩) h1
    have hd_ge : 2 * b / 3 ≤ d := by linarith [(abs_le.mp hdb_b).1]
    rcases le_or_gt (interiorAction a y b) (boundaryMinAction k j u_b a y b) with hAB | hBA
    · have hUab := hcaseA hAB
      have hslope : |a - y| ≤ 2 * M * b := by
        have h1 : interiorAction a y b + initialPotential k j u₀ y ≤
            initialPotential k j u₀ a := by
          simp_rw [interiorAction_def]; linarith
        have h2 := interiorMinimizer_slope_le hu₀ ha hy hb h1
        have h3 := mul_le_mul_of_nonneg_right hM_L0 hb.le
        linarith
      have hUcd_le : variationalPotential k j u₀ u_b c d ≤
          (c - y) ^ 2 / (2 * d) + initialPotential k j u₀ y := by
        have hQ : combinedAction k j u_b c y d ≤ (c - y) ^ 2 / (2 * d) := min_le_left _ _
        have hcs := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hc hy hd
        linarith
      have hdiff_id : (c - y) ^ 2 / (2 * d) - (a - y) ^ 2 / (2 * b) =
          ((c - a) + 2 * (a - y)) / (2 * d) * (c - a) +
            (a - y) ^ 2 / (2 * b * d) * (b - d) := by
        field_simp [hb.ne', hd.ne']
        ring
      have hterm1 : |((c - a) + 2 * (a - y)) / (2 * d) * (c - a)| ≤ 4 * M * |c - a| := by
        have hnum : |(c - a) + 2 * (a - y)| ≤ 5 * M * b := by
          calc
            |(c - a) + 2 * (a - y)| ≤ |c - a| + |2 * (a - y)| := abs_add_le _ _
            _ = |c - a| + 2 * |a - y| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
            _ ≤ M * b + 2 * (2 * M * b) := by linarith
            _ = 5 * M * b := by ring
        have hquot : |(c - a) + 2 * (a - y)| / (2 * d) ≤ 4 * M := by
          rw [div_le_iff₀ (by positivity)]
          have hMd : 4 * M * (2 * b / 3) ≤ 4 * M * d :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
          have hMb_pos : 0 < M * b := mul_pos hM_pos hb
          linarith
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * d)]
        exact mul_le_mul_of_nonneg_right hquot (abs_nonneg _)
      have hterm2 : |(a - y) ^ 2 / (2 * b * d) * (b - d)| ≤ 4 * M ^ 2 * |d - b| := by
        have hquot : (a - y) ^ 2 / (2 * b * d) ≤ 4 * M ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hsq : (a - y) ^ 2 ≤ 4 * M ^ 2 * b ^ 2 := by
            have h1 : |a - y| ^ 2 ≤ (2 * M * b) ^ 2 :=
              (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hslope
            rw [sq_abs] at h1
            linarith [show (2 * M * b) ^ 2 = 4 * M ^ 2 * b ^ 2 by ring]
          have hbd : (8 * M ^ 2 * b) * (2 * b / 3) ≤ (8 * M ^ 2 * b) * d :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
          have hM2b2 : 0 ≤ M ^ 2 * b ^ 2 := by positivity
          linarith [show (8 * M ^ 2 * b) * (2 * b / 3) = (16 / 3) * (M ^ 2 * b ^ 2) by ring,
            show (8 * M ^ 2 * b) * d = 4 * M ^ 2 * (2 * b * d) by ring]
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * b * d),
          abs_of_nonneg (sq_nonneg _), abs_sub_comm b d]
        exact mul_le_mul_of_nonneg_right hquot (abs_nonneg _)
      have hsum_le : (c - y) ^ 2 / (2 * d) - (a - y) ^ 2 / (2 * b) ≤
          4 * M * |c - a| + 4 * M ^ 2 * |d - b| := by
        rw [hdiff_id]
        have hle_abs := le_abs_self (((c - a) + 2 * (a - y)) / (2 * d) * (c - a) +
          (a - y) ^ 2 / (2 * b * d) * (b - d))
        have htri := abs_add_le (((c - a) + 2 * (a - y)) / (2 * d) * (c - a))
          ((a - y) ^ 2 / (2 * b * d) * (b - d))
        linarith
      have hm1 : 4 * M * |c - a| ≤ 4 * M * max |c - a| |d - b| :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      have hm2 : 4 * M ^ 2 * |d - b| ≤ 4 * M ^ 2 * max |c - a| |d - b| :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      rw [hL_def, add_mul]
      linarith
    · obtain ⟨τ₁, τ₂, hp, _, hUab⟩ := hcaseB hBA
      have hB_min_eq :
          boundaryPathAction k j u_b a y b τ₁ τ₂ = boundaryMinAction k j u_b a y b := by
        have hQ_eq : combinedAction k j u_b a y b = boundaryMinAction k j u_b a y b :=
          min_eq_right hBA.le
        have hU_eq2 : combinedAction k j u_b a y b + initialPotential k j u₀ y =
            variationalPotential k j u₀ u_b a b := by
          apply le_antisymm
          · rw [hQ_eq, hUab]
            have hle_B : boundaryMinAction k j u_b a y b ≤
                boundaryPathAction k j u_b a y b τ₁ τ₂ :=
              csInf_le (bddBelow_boundaryPathAction_admissible hub a hy hb) ⟨(τ₁, τ₂), hp, rfl⟩
            linarith
          · exact csInf_le (bddBelow_variationalObjective hu₀ hub ha hb) ⟨y, hy, rfl⟩
        linarith
      obtain ⟨_, hexit⟩ := boundaryMinimizer_strict_and_exitSlope hub ha hy hb hp hB_min_eq hBA
      have hexit_le : a / (b - τ₂) ≤ M := by
        rw [hexit]
        have hmem_T : τ₂ ∈ Icc 0 T := ⟨by linarith [hp.1, hp.2.1], by linarith [hp.2.2.1]⟩
        exact le_trans (hs₀ hmem_T) hM_Mb
      have hbτ₂_pos : 0 < b - τ₂ := sub_pos.mpr hp.2.2.1
      have ha_le_Mbτ : a ≤ M * (b - τ₂) := (div_le_iff₀ hbτ₂_pos).mp hexit_le
      have hdτ₂_ge : (b - τ₂) / 2 ≤ d - τ₂ := by
        have h1 : a / (2 * M) ≤ (b - τ₂) / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          linarith
        linarith [(abs_le.mp hdM).1]
      have hdτ₂_pos : 0 < d - τ₂ := lt_of_lt_of_le (by positivity) hdτ₂_ge
      have hp_d : (τ₁, τ₂) ∈ admissibleBoundaryTimes y d :=
        ⟨hp.1, hp.2.1, sub_pos.mp hdτ₂_pos, hp.2.2.2⟩
      have hUcd_le : variationalPotential k j u₀ u_b c d ≤
          boundaryPathAction k j u_b c y d τ₁ τ₂ + initialPotential k j u₀ y := by
        have hBcd : boundaryMinAction k j u_b c y d ≤
            boundaryPathAction k j u_b c y d τ₁ τ₂ :=
          boundaryMinAction_le_of_mem (k := k) (j := j) hub c hy hd hp_d
        have hQcd : combinedAction k j u_b c y d ≤ boundaryPathAction k j u_b c y d τ₁ τ₂ :=
          le_trans (min_le_right _ _) hBcd
        have hcs := variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hc hy hd
        linarith
      have hdiff_id : boundaryPathAction k j u_b c y d τ₁ τ₂ -
          boundaryPathAction k j u_b a y b τ₁ τ₂ =
          (c + a) / (2 * (d - τ₂)) * (c - a) +
            a ^ 2 / (2 * (b - τ₂) * (d - τ₂)) * (b - d) := by
        simp_rw [boundaryPathAction_def]
        field_simp [hbτ₂_pos.ne', hdτ₂_pos.ne']
        ring
      have hterm1 : |(c + a) / (2 * (d - τ₂)) * (c - a)| ≤ 4 * M * |c - a| := by
        have hc_le : c ≤ 3 * a / 2 := by linarith [(abs_le.mp hca_a).2]
        have hquot : (c + a) / (2 * (d - τ₂)) ≤ 4 * M := by
          rw [div_le_iff₀ (by positivity)]
          have hMd : 4 * M * (b - τ₂) ≤ 4 * M * (2 * (d - τ₂)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (d - τ₂)),
          abs_of_pos (by positivity : 0 < c + a)]
        exact mul_le_mul_of_nonneg_right hquot (abs_nonneg _)
      have hterm2 : |a ^ 2 / (2 * (b - τ₂) * (d - τ₂)) * (b - d)| ≤ 4 * M ^ 2 * |d - b| := by
        have hquot : a ^ 2 / (2 * (b - τ₂) * (d - τ₂)) ≤ 4 * M ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hsq : a ^ 2 ≤ M ^ 2 * (b - τ₂) ^ 2 := by
            have h1 := (sq_le_sq₀ ha.le (by positivity)).mpr ha_le_Mbτ
            linarith [show (M * (b - τ₂)) ^ 2 = M ^ 2 * (b - τ₂) ^ 2 by ring]
          have hbd : (4 * M ^ 2 * (b - τ₂)) * (b - τ₂) ≤
              (4 * M ^ 2 * (b - τ₂)) * (2 * (d - τ₂)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hnn : 0 ≤ M ^ 2 * (b - τ₂) ^ 2 := by positivity
          linarith [show (4 * M ^ 2 * (b - τ₂)) * (b - τ₂) = 4 * (M ^ 2 * (b - τ₂) ^ 2) by ring,
            show (4 * M ^ 2 * (b - τ₂)) * (2 * (d - τ₂)) =
              4 * M ^ 2 * (2 * (b - τ₂) * (d - τ₂)) by ring]
        rw [abs_mul, abs_div,
          abs_of_pos (by positivity : 0 < 2 * (b - τ₂) * (d - τ₂)),
          abs_of_pos (pow_pos ha 2), abs_sub_comm b d]
        exact mul_le_mul_of_nonneg_right hquot (abs_nonneg _)
      have hsum_le : boundaryPathAction k j u_b c y d τ₁ τ₂ -
          boundaryPathAction k j u_b a y b τ₁ τ₂ ≤
          4 * M * |c - a| + 4 * M ^ 2 * |d - b| := by
        rw [hdiff_id]
        have hle_abs := le_abs_self ((c + a) / (2 * (d - τ₂)) * (c - a) +
          a ^ 2 / (2 * (b - τ₂) * (d - τ₂)) * (b - d))
        have htri := abs_add_le ((c + a) / (2 * (d - τ₂)) * (c - a))
          (a ^ 2 / (2 * (b - τ₂) * (d - τ₂)) * (b - d))
        linarith
      have hm1 : 4 * M * |c - a| ≤ 4 * M * max |c - a| |d - b| :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      have hm2 : 4 * M ^ 2 * |d - b| ≤ 4 * M ^ 2 * max |c - a| |d - b| :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      rw [hL_def, add_mul]
      linarith
  refine ⟨K, hS_conv.lipschitzOnWith_of_locally_dist_le ?_⟩
  rintro ⟨x₁, t₁⟩ hp₁
  have ⟨hx₁, ht₁, _⟩ : 0 < x₁ ∧ 0 < t₁ ∧ t₁ ≤ T := hp₁
  set r₀ := min (min (x₁ / 3) (t₁ / 4)) (min (M * t₁ / 2) (x₁ / (4 * M)))
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (x₁, t₁) hr₀_pos),
    self_mem_nhdsWithin] with ⟨x₂, t₂⟩ hball hp₂
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hball
  obtain ⟨hdx, hdt⟩ := hball
  simp only [Real.dist_eq] at hdx hdt ⊢
  rw [Prod.dist_eq]
  simp only [Real.dist_eq, Function.uncurry]
  have hdx1 : |x₂ - x₁| < x₁ / 3 :=
    lt_of_lt_of_le hdx (le_trans (min_le_left _ _) (min_le_left _ _))
  have hdt1 : |t₂ - t₁| < t₁ / 4 :=
    lt_of_lt_of_le hdt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hdxM : |x₂ - x₁| < M * t₁ / 2 :=
    lt_of_lt_of_le hdx (le_trans (min_le_right _ _) (min_le_left _ _))
  have hdtM : |t₂ - t₁| < x₁ / (4 * M) :=
    lt_of_lt_of_le hdt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hx₂_ge : 2 * x₁ / 3 ≤ x₂ := by linarith [(abs_lt.mp hdx1).1]
  have ht₂_ge : 3 * t₁ / 4 ≤ t₂ := by linarith [(abs_lt.mp hdt1).1]
  have hs_fwd := hone_side x₁ t₁ x₂ t₂ hp₁ hp₂
    (by linarith [mul_pos hM_pos ht₁]) (by linarith) (by linarith)
    (by
      have : x₁ / (4 * M) ≤ x₁ / (2 * M) :=
        div_le_div_of_nonneg_left hx₁.le (by positivity) (by linarith)
      linarith)
  have hs_rev := hone_side x₂ t₂ x₁ t₁ hp₂ hp₁
    (by
      rw [abs_sub_comm]
      have hMt : M * (3 * t₁ / 4) ≤ M * t₂ := mul_le_mul_of_nonneg_left ht₂_ge hM_pos.le
      have hMt_pos : 0 < M * t₁ := mul_pos hM_pos ht₁
      linarith)
    (by rw [abs_sub_comm]; linarith)
    (by rw [abs_sub_comm]; linarith)
    (by
      rw [abs_sub_comm]
      have h1 : x₁ / (4 * M) ≤ x₂ / (2 * M) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hMx : (2 * x₁ / 3) * (4 * M) ≤ x₂ * (4 * M) :=
          mul_le_mul_of_nonneg_right hx₂_ge (by positivity)
        have hxM_pos : 0 < x₁ * M := mul_pos hx₁ hM_pos
        linarith
      linarith)
  rw [abs_sub_comm x₁ x₂, abs_sub_comm t₁ t₂] at hs_rev
  change |variationalPotential k j u₀ u_b x₂ t₂ - variationalPotential k j u₀ u_b x₁ t₁| ≤
    L_val * max |x₂ - x₁| |t₂ - t₁|
  rw [abs_le]
  exact ⟨by linarith, hs_fwd⟩

/-- `variationalPotential` is locally Lipschitz on the entire open quarter plane `x > 0, t > 0`. -/
theorem locallyLipschitzOn_variationalPotential {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) :
    LocallyLipschitzOn quarterPlane (Function.uncurry (variationalPotential k j u₀ u_b)) := by
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
  obtain ⟨K, hK⟩ := lipschitzOnWith_variationalPotential_strip (k := k) (j := j)
    hu₀ hub (T := 2 * t₀) (by positivity)
  refine ⟨K, {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 2 * t₀}, ?_, ?_⟩
  · refine nhdsWithin_le_nhds ?_
    have ho : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 2 * t₀} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    exact ho.mem_nhds ⟨hx₀, ht₀, by linarith⟩
  · exact hK.mono (fun p ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.le⟩)

/-- **Rademacher a.e. differentiability of `U(x, t)` on `quarterPlane`**: for bounded measurable
`u_0` and continuous `u_b`, `Function.uncurry (variationalPotential k j u₀ u_b)` is Fréchet
differentiable at almost every `(x, t) ∈ quarterPlane`. -/
theorem ae_differentiableAt_variationalPotential {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ quarterPlane →
      DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) p := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hopen : IsOpen quarterPlane :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  exact (locallyLipschitzOn_variationalPotential hu₀ hub).ae_differentiableAt_of_mem hopen

/-! ### 3.6 Envelope Hamilton–Jacobi equation and slope uniqueness -/

/-- **Envelope Hamilton–Jacobi and slope-uniqueness theorem (`main.tex`, lines 667–683,
762–769)**: at every point `(x, t) ∈ quarterPlane` where `U = variationalPotential k j u₀ u_b` is
Fréchet differentiable:
1. If `y ≥ 0` minimizes `U(x, t)` and `A(x, y, t) ≤ B(x, y, t)`, then
   `∂_x U(x, t) = (x - y) / t` and `∂_t U(x, t) = -((x - y) / t)^2 / 2` (hence `y` is uniquely
   determined among interior-active minimizers).
2. If `y ≥ 0` minimizes `U(x, t)` with `B(x, y, t) ≤ A(x, y, t)` and `(τ_1, τ_2)` minimizes
   `B(x, y, t)`, then `∂_x U(x, t) = x / (t - τ_2)` and `∂_t U(x, t) = -(x / (t - τ_2))^2 / 2`
   (hence the exit time `τ_2` is uniquely determined).
3. If both an interior minimizer `y` (`A ≤ B`) and a boundary minimizer `(y', τ_1, τ_2)` (`B ≤ A`)
   attain `U(x, t)`, then `y = 0` and `τ_2 = 0`, so `(x - y) / t = x / t = x / (t - τ_2)`.
4. In all cases, `∂_t U(x, t) + (1 / 2) * (∂_x U(x, t)) ^ 2 = 0`. -/
theorem variationalPotential_envelope_calculus {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hdiff : DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) (x, t)) :
    let U := variationalPotential k j u₀ u_b
    (∀ y ≥ 0,
      combinedAction k j u_b x y t + initialPotential k j u₀ y = U x t →
      interiorAction x y t ≤ boundaryMinAction k j u_b x y t →
      deriv (fun z ↦ U z t) x = (x - y) / t ∧
      deriv (fun s ↦ U x s) t = -((x - y) / t) ^ 2 / 2) ∧
    (∀ y ≥ 0, ∀ τ₁ τ₂,
      combinedAction k j u_b x y t + initialPotential k j u₀ y = U x t →
      boundaryMinAction k j u_b x y t ≤ interiorAction x y t →
      (τ₁, τ₂) ∈ admissibleBoundaryTimes y t →
      boundaryPathAction k j u_b x y t τ₁ τ₂ = boundaryMinAction k j u_b x y t →
      deriv (fun z ↦ U z t) x = x / (t - τ₂) ∧
      deriv (fun s ↦ U x s) t = -(x / (t - τ₂)) ^ 2 / 2) ∧
    deriv (fun s ↦ U x s) t + (1 / 2 : ℝ) * (deriv (fun z ↦ U z t) x) ^ 2 = 0 := by
  set U := variationalPotential k j u₀ u_b
  have hUx_diff : DifferentiableAt ℝ (fun z ↦ U z t) x := by
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, t)) x hdiff.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))
    simpa [Function.comp_def] using hc.differentiableAt
  have hUt_diff : DifferentiableAt ℝ (fun s ↦ U x s) t := by
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (x, s)) t hdiff.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))
    simpa [Function.comp_def] using hc.differentiableAt
  have hpartA : ∀ y ≥ 0,
      combinedAction k j u_b x y t + initialPotential k j u₀ y = U x t →
      interiorAction x y t ≤ boundaryMinAction k j u_b x y t →
      deriv (fun z ↦ U z t) x = (x - y) / t ∧
      deriv (fun s ↦ U x s) t = -((x - y) / t) ^ 2 / 2 := by
    intro y hy hEq hAB
    have hU_val : U x t = (x - y) ^ 2 / (2 * t) + initialPotential k j u₀ y := by
      rw [← hEq, combinedAction_def, min_eq_left hAB, interiorAction_def]
    -- Spatial minimum of `z ↦ (z - y)^2 / (2t) + U₀(y) - U(z, t)` at `x`
    have hloc_x : IsLocalMin
        (fun z ↦ (z - y) ^ 2 / (2 * t) + initialPotential k j u₀ y - U z t) x := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [Ioi_mem_nhds hx] with z hz
      have hUz : U z t ≤ (z - y) ^ 2 / (2 * t) + initialPotential k j u₀ y := by
        have hQ : combinedAction k j u_b z y t ≤ (z - y) ^ 2 / (2 * t) := min_le_left _ _
        have hcs : U z t ≤ combinedAction k j u_b z y t + initialPotential k j u₀ y :=
          variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hz hy ht
        linarith
      linarith
    have hdAx : HasDerivAt (fun z : ℝ ↦ (z - y) ^ 2 / (2 * t) + initialPotential k j u₀ y)
        ((x - y) / t) x := by
      have hp2 : HasDerivAt (fun z : ℝ ↦ (z - y) ^ 2) (2 * (x - y)) x := by
        have hc := (hasDerivAt_pow 2 (x - y)).comp x ((hasDerivAt_id' x).sub_const y)
        convert (by simpa [Function.comp_def] using hc : HasDerivAt _ _ x) using 1
      have hd1 := (hp2.div_const (2 * t)).add_const (initialPotential k j u₀ y)
      convert hd1 using 1
      field_simp [ht.ne']
    have hzero_x := hloc_x.hasDerivAt_eq_zero (hdAx.fun_sub hUx_diff.hasDerivAt)
    -- Temporal minimum of `s ↦ (x - y)^2 / (2s) + U₀(y) - U(x, s)` at `t`
    have hloc_t : IsLocalMin
        (fun s ↦ (x - y) ^ 2 / (2 * s) + initialPotential k j u₀ y - U x s) t := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hUs : U x s ≤ (x - y) ^ 2 / (2 * s) + initialPotential k j u₀ y := by
        have hQ : combinedAction k j u_b x y s ≤ (x - y) ^ 2 / (2 * s) := min_le_left _ _
        have hcs : U x s ≤ combinedAction k j u_b x y s + initialPotential k j u₀ y :=
          variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx hy hs
        linarith
      linarith
    have hdAt : HasDerivAt (fun s : ℝ ↦ (x - y) ^ 2 / (2 * s) + initialPotential k j u₀ y)
        (-((x - y) / t) ^ 2 / 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (x - y) ^ 2 / 2 * s⁻¹)
          ((x - y) ^ 2 / 2 * -(t ^ 2)⁻¹) t :=
        (hasDerivAt_inv ht.ne').const_mul ((x - y) ^ 2 / 2)
      have hfun : (fun s : ℝ ↦ (x - y) ^ 2 / 2 * s⁻¹) =
          fun s : ℝ ↦ (x - y) ^ 2 / (2 * s) := by
        ext s; ring
      rw [hfun] at h1
      convert h1.add_const (initialPotential k j u₀ y) using 1
      field_simp [ht.ne']
    have hzero_t := hloc_t.hasDerivAt_eq_zero (hdAt.fun_sub hUt_diff.hasDerivAt)
    exact ⟨by linarith, by linarith⟩
  have hpartB : ∀ y ≥ 0, ∀ τ₁ τ₂,
      combinedAction k j u_b x y t + initialPotential k j u₀ y = U x t →
      boundaryMinAction k j u_b x y t ≤ interiorAction x y t →
      (τ₁, τ₂) ∈ admissibleBoundaryTimes y t →
      boundaryPathAction k j u_b x y t τ₁ τ₂ = boundaryMinAction k j u_b x y t →
      deriv (fun z ↦ U z t) x = x / (t - τ₂) ∧
      deriv (fun s ↦ U x s) t = -(x / (t - τ₂)) ^ 2 / 2 := by
    intro y hy τ₁ τ₂ hEq hBA hp hB_eq
    have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hp.2.2.1
    have htτ₂_ne : t - τ₂ ≠ 0 := htτ₂.ne'
    have hU_val : U x t = boundaryPathAction k j u_b x y t τ₁ τ₂ + initialPotential k j u₀ y := by
      rw [← hEq, combinedAction_def, min_eq_right hBA, ← hB_eq]
    -- Spatial minimum at `x`
    have hloc_x : IsLocalMin
        (fun z ↦ boundaryPathAction k j u_b z y t τ₁ τ₂ + initialPotential k j u₀ y - U z t) x := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [Ioi_mem_nhds hx] with z hz
      have hBz : boundaryMinAction k j u_b z y t ≤ boundaryPathAction k j u_b z y t τ₁ τ₂ :=
        boundaryMinAction_le_of_mem (k := k) (j := j) hub z hy ht hp
      have hUz : U z t ≤ boundaryPathAction k j u_b z y t τ₁ τ₂ + initialPotential k j u₀ y := by
        have hcs : U z t ≤ combinedAction k j u_b z y t + initialPotential k j u₀ y :=
          variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hz hy ht
        have hQ : combinedAction k j u_b z y t ≤ boundaryMinAction k j u_b z y t := min_le_right _ _
        linarith
      linarith
    have hdBx : HasDerivAt
        (fun z ↦ boundaryPathAction k j u_b z y t τ₁ τ₂ + initialPotential k j u₀ y)
        (x / (t - τ₂)) x := by
      simp_rw [boundaryPathAction_def]
      have hp2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / (2 * (t - τ₂))) (x / (t - τ₂)) x := by
        have hd1 := (hasDerivAt_pow 2 x).div_const (2 * (t - τ₂))
        convert hd1 using 1
        field_simp [htτ₂_ne]
        ring
      have hc0 := hp2.const_add (-(∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) +
        y ^ 2 / (2 * τ₁))
      exact hc0.add_const (initialPotential k j u₀ y)
    have hzero_x := hloc_x.hasDerivAt_eq_zero (hdBx.fun_sub hUx_diff.hasDerivAt)
    -- Temporal minimum on `Ioi (max τ₂ 0)` around `t`
    have hmax_lt_t : max τ₂ 0 < t := max_lt hp.2.2.1 ht
    have hloc_t : IsLocalMin
        (fun s ↦ boundaryPathAction k j u_b x y s τ₁ τ₂ + initialPotential k j u₀ y - U x s) t := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [Ioi_mem_nhds hmax_lt_t] with s hs
      have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right _ _) hs
      have hs_gt : τ₂ < s := lt_of_le_of_lt (le_max_left _ _) hs
      have hp_s : (τ₁, τ₂) ∈ admissibleBoundaryTimes y s := ⟨hp.1, hp.2.1, hs_gt, hp.2.2.2⟩
      have hBs : boundaryMinAction k j u_b x y s ≤ boundaryPathAction k j u_b x y s τ₁ τ₂ :=
        boundaryMinAction_le_of_mem (k := k) (j := j) hub x hy hs_pos hp_s
      have hUs : U x s ≤ boundaryPathAction k j u_b x y s τ₁ τ₂ + initialPotential k j u₀ y := by
        have hcs : U x s ≤ combinedAction k j u_b x y s + initialPotential k j u₀ y :=
          variationalPotential_le_of_nonneg (k := k) (j := j) hu₀ hub hx hy hs_pos
        have hQ : combinedAction k j u_b x y s ≤ boundaryMinAction k j u_b x y s := min_le_right _ _
        linarith
      linarith
    have hdBt : HasDerivAt
        (fun s ↦ boundaryPathAction k j u_b x y s τ₁ τ₂ + initialPotential k j u₀ y)
        (-(x / (t - τ₂)) ^ 2 / 2) t := by
      simp_rw [boundaryPathAction_def]
      have hinv : HasDerivAt (fun s : ℝ ↦ (s - τ₂)⁻¹) (-1 / (t - τ₂) ^ 2) t := by
        have hc := (hasDerivAt_inv htτ₂_ne).comp t ((hasDerivAt_id' t).sub_const τ₂)
        convert (by simpa [Function.comp_def] using hc : HasDerivAt _ _ t) using 1
        ring
      have hm := hinv.const_mul (x ^ 2 / 2)
      have hfun : (fun s : ℝ ↦ x ^ 2 / 2 * (s - τ₂)⁻¹) =
          fun s : ℝ ↦ x ^ 2 / (2 * (s - τ₂)) := by
        ext s
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      rw [hfun] at hm
      have hc0 := (hm.const_add (-(∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) +
        y ^ 2 / (2 * τ₁))).add_const (initialPotential k j u₀ y)
      convert hc0 using 1
      field_simp [htτ₂_ne]
    have hzero_t := hloc_t.hasDerivAt_eq_zero (hdBt.fun_sub hUt_diff.hasDerivAt)
    exact ⟨by linarith, by linarith⟩
  refine ⟨hpartA, hpartB, ?_⟩
  obtain ⟨y, hy, hEq, _, _⟩ := exists_minimizer_variationalPotential hu₀ hub hx ht
  rcases le_or_gt (interiorAction x y t) (boundaryMinAction k j u_b x y t) with hAB | hBA
  · obtain ⟨hdx, hdt⟩ := hpartA y hy hEq hAB
    rw [hdx, hdt]
    ring
  · obtain ⟨τ₁, τ₂, hp, _, hB_eq⟩ := exists_minimizer_boundaryMinAction hub hx hy ht
    obtain ⟨hdx, hdt⟩ := hpartB y hy τ₁ τ₂ hEq hBA.le hp hB_eq
    rw [hdx, hdt]
    ring

/-- Tie-agreement corollary: at any point `(x, t) ∈ quarterPlane` of differentiability of `U`, if
both `A(x, y, t) ≤ B(x, y, t)` and `B(x, y', t) ≤ A(x, y', t)` occur for minimizers `y` and
`(y', τ_1, τ_2)`, then `y = 0` and `τ_2 = 0`, so `(x - y) / t = x / t = x / (t - τ_2)`. -/
theorem tie_minimizers_eq_zero_at_diff {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x t y y' τ₁ τ₂ : ℝ} (hx : 0 < x) (ht : 0 < t) (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hdiff : DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) (x, t))
    (hEqA : combinedAction k j u_b x y t + initialPotential k j u₀ y =
      variationalPotential k j u₀ u_b x t)
    (hAB : interiorAction x y t ≤ boundaryMinAction k j u_b x y t)
    (hEqB : combinedAction k j u_b x y' t + initialPotential k j u₀ y' =
      variationalPotential k j u₀ u_b x t)
    (hBA : boundaryMinAction k j u_b x y' t ≤ interiorAction x y' t)
    (hp : (τ₁, τ₂) ∈ admissibleBoundaryTimes y' t)
    (hB_eq : boundaryPathAction k j u_b x y' t τ₁ τ₂ = boundaryMinAction k j u_b x y' t) :
    y = 0 ∧ τ₂ = 0 ∧ (x - y) / t = x / (t - τ₂) := by
  have henv := variationalPotential_envelope_calculus hu₀ hub hx ht hdiff
  have hdA := (henv.1 y hy hEqA hAB).1
  have hdB := (henv.2.1 y' hy' τ₁ τ₂ hEqB hBA hp hB_eq).1
  have heq : (x - y) / t = x / (t - τ₂) := hdA.symm.trans hdB
  have hle1 : (x - y) / t ≤ x / t := div_le_div_of_nonneg_right (by linarith) ht.le
  have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hp.2.2.1
  have hτ₂0 : 0 ≤ τ₂ := le_trans hp.1 hp.2.1
  have hle2 : x / t ≤ x / (t - τ₂) := div_le_div_of_nonneg_left hx.le htτ₂ (by linarith)
  have h1 : (x - y) / t = x / t := le_antisymm hle1 (by linarith)
  have h2 : x / (t - τ₂) = x / t := le_antisymm (by linarith) hle2
  have hy0 : y = 0 := by
    have := (div_left_inj₀ ht.ne').mp h1
    linarith
  have hτ0 : τ₂ = 0 := by
    have : (t - τ₂) = t := by
      have hmul1 := congrArg (· * (t - τ₂) * t) h2
      field_simp [ht.ne', htτ₂.ne'] at hmul1
      nlinarith
    linarith
  exact ⟨hy0, hτ0, heq⟩

end Papers.arxiv_2408_08748
