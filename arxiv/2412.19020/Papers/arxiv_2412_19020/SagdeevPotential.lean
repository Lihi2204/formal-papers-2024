module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge P. Zubelli, Kuldeep Singh, Vinicius
   Albani, Ioannis Kourakis, "Travelling wave solutions of an equation of Harry Dym type arising
   in the Black-Scholes framework", arXiv:2412.19020, https://arxiv.org/abs/2412.19020. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Travelling-Wave ODE Reductions and Sagdeev Pseudopotential for the Financial Harry Dym Equation

This module formalizes the first part of Section 4 of Zubelli, Singh, Albani, and Kourakis
(2025): the travelling-wave ordinary differential equation reduction of the Financial Harry Dym
(FHD) partial differential equation, its first and second integrations under localized asymptotic
boundary conditions, the associated Sagdeev pseudopotential `S(v)` and equilibrium conditions at
the asymptotic state `v₀`, and a proof that no non-constant positive localized travelling-wave
solution exists outside the wave-speed window `0 < Λ < v₀ ^ 3`.

## Main declarations

* `Papers.«arxiv-2412.19020».IsFhdTravellingWaveODE`: un-divided third-order travelling-wave ODE
  `-Λ u' = u ^ 3 (u''' - u')`.
* `Papers.«arxiv-2412.19020».IsFhdTravellingWaveDivODE`: divided travelling-wave ODE for
  nonvanishing profiles `-Λ / u ^ 3 * u' + u' = u'''`, proved equivalent to
  `IsFhdTravellingWaveODE` when `∀ ξ, u ξ ≠ 0` (`isFhdTravellingWaveDivODE_iff_of_ne_zero`).
* `Papers.«arxiv-2412.19020».IsLocalizedProfile`: asymptotic boundary conditions `u → v₀`,
  `u' → 0`, and `u'' → 0` as `ξ → ±∞`.
* `Papers.«arxiv-2412.19020».sagdeevPotential`: the Sagdeev pseudopotential
  `S(v) = (Λ - v * v₀ ^ 2) * (v - v₀) ^ 2 / (2 * v * v₀ ^ 2)`, with zero-set, sign, scaling,
  first/second derivative (`hasDerivAt_sagdeevPotential`, `hasDerivAt_deriv_sagdeevPotential`), and
  equilibrium characterizations at `v = v₀`.
* `Papers.«arxiv-2412.19020».firstIntegral_of_isFhdTravellingWaveDivODE` and
  `Papers.«arxiv-2412.19020».secondOrderODE_of_isFhdTravellingWaveDivODE`: first integration to a
  second-order ODE and identification of `c₁ = Λ / (2 * v₀ ^ 2) + v₀`.
* `Papers.«arxiv-2412.19020».secondIntegral_of_secondOrderODE` and
  `Papers.«arxiv-2412.19020».energyBalance_of_secondOrderODE`: second integration to the quadrature
  energy relation `(1 / 2) * (u') ^ 2 + S(u) = 0` and identification of `c₂ = -Λ / v₀ - v₀ ^ 2 / 2`.
* `Papers.«arxiv-2412.19020».not_exists_localized_pos_soliton_of_le_zero` and
  `Papers.«arxiv-2412.19020».not_exists_localized_pos_soliton_of_ge_cube`: sharp non-existence of
  non-constant positive localized travelling waves for `Λ ≤ 0` and `v₀ ^ 3 ≤ Λ`.

## Source correspondence

* Section 4, Eqs. `(e1)` and `(der8)` (lines 221–239): `IsFhdTravellingWaveODE`,
  `IsFhdTravellingWaveDivODE`, `isFhdTravellingWaveDivODE_iff_of_ne_zero`.
* Section 4, Eq. `(e3)` and line 244: `firstIntegral_of_isFhdTravellingWaveDivODE`,
  `firstIntegral_const_eq_of_tendsto`, `IsLocalizedProfile`.
* Section 4, Eq. `(e4)` (lines 246–249): `secondOrderODE_of_isFhdTravellingWaveDivODE`,
  `deriv_deriv_eq_neg_deriv_sagdeevPotential`.
* Section 4, Eqs. `(e5)`–`(e7)` (lines 251–271): `secondIntegral_of_secondOrderODE`,
  `secondIntegral_const_eq_of_tendsto`, `energyBalance_of_secondOrderODE`, `sagdeevPotential`.
* Section 4, equilibrium conditions (lines 273–278): `sagdeevPotential_self`,
  `deriv_sagdeevPotential_self`, `deriv_deriv_sagdeevPotential_self`,
  `deriv_deriv_sagdeevPotential_self_lt_zero_iff`, and sharpness outside `(0, v₀ ^ 3)`.

The standing assumption `v₀ ≠ 0` and positive volatility `v > 0` from Section 3 are made explicit.
-/

@[expose] public section

namespace Papers.arxiv_2412_19020

open Filter Set

open scoped Topology

/-! ### Travelling-Wave ODE Formulations and Localized Boundary Conditions -/

/-- A `C³` profile `u : ℝ → ℝ` satisfies the Financial Harry Dym travelling-wave ODE with wave
speed `Λ` if `-Λ * deriv u ξ = (u ξ) ^ 3 * (deriv (deriv (deriv u)) ξ - deriv u ξ)` everywhere on
`ℝ`. -/
def IsFhdTravellingWaveODE (Λ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 u ∧
    ∀ ξ : ℝ, -Λ * deriv u ξ = (u ξ) ^ 3 * (deriv (deriv (deriv u)) ξ - deriv u ξ)

theorem isFhdTravellingWaveODE_def (Λ : ℝ) (u : ℝ → ℝ) :
    IsFhdTravellingWaveODE Λ u =
      (ContDiff ℝ 3 u ∧
        ∀ ξ : ℝ, -Λ * deriv u ξ = (u ξ) ^ 3 * (deriv (deriv (deriv u)) ξ - deriv u ξ)) :=
  rfl

@[simp, grind =]
theorem isFhdTravellingWaveODE_iff (Λ : ℝ) (u : ℝ → ℝ) :
    IsFhdTravellingWaveODE Λ u ↔
      ContDiff ℝ 3 u ∧
        ∀ ξ : ℝ, -Λ * deriv u ξ = (u ξ) ^ 3 * (deriv (deriv (deriv u)) ξ - deriv u ξ) :=
  Iff.rfl

theorem IsFhdTravellingWaveODE.contDiff {Λ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveODE Λ u) : ContDiff ℝ 3 u :=
  hu.1

theorem IsFhdTravellingWaveODE.ode {Λ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveODE Λ u) (ξ : ℝ) :
    -Λ * deriv u ξ = (u ξ) ^ 3 * (deriv (deriv (deriv u)) ξ - deriv u ξ) :=
  hu.2 ξ

/-- A nonvanishing `C³` profile `u : ℝ → ℝ` satisfies the divided Financial Harry Dym
travelling-wave ODE with wave speed `Λ` if `u ξ ≠ 0` and
`-Λ / (u ξ) ^ 3 * deriv u ξ + deriv u ξ = deriv (deriv (deriv u)) ξ` everywhere on `ℝ`. -/
def IsFhdTravellingWaveDivODE (Λ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 u ∧ (∀ ξ : ℝ, u ξ ≠ 0) ∧
    ∀ ξ : ℝ, -Λ / (u ξ) ^ 3 * deriv u ξ + deriv u ξ = deriv (deriv (deriv u)) ξ

theorem isFhdTravellingWaveDivODE_def (Λ : ℝ) (u : ℝ → ℝ) :
    IsFhdTravellingWaveDivODE Λ u =
      (ContDiff ℝ 3 u ∧ (∀ ξ : ℝ, u ξ ≠ 0) ∧
        ∀ ξ : ℝ, -Λ / (u ξ) ^ 3 * deriv u ξ + deriv u ξ = deriv (deriv (deriv u)) ξ) :=
  rfl

@[simp, grind =]
theorem isFhdTravellingWaveDivODE_iff (Λ : ℝ) (u : ℝ → ℝ) :
    IsFhdTravellingWaveDivODE Λ u ↔
      ContDiff ℝ 3 u ∧ (∀ ξ : ℝ, u ξ ≠ 0) ∧
        ∀ ξ : ℝ, -Λ / (u ξ) ^ 3 * deriv u ξ + deriv u ξ = deriv (deriv (deriv u)) ξ :=
  Iff.rfl

theorem IsFhdTravellingWaveDivODE.contDiff {Λ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) : ContDiff ℝ 3 u :=
  hu.1

theorem IsFhdTravellingWaveDivODE.ne_zero {Λ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) (ξ : ℝ) : u ξ ≠ 0 :=
  hu.2.1 ξ

theorem IsFhdTravellingWaveDivODE.ode {Λ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) (ξ : ℝ) :
    -Λ / (u ξ) ^ 3 * deriv u ξ + deriv u ξ = deriv (deriv (deriv u)) ξ :=
  hu.2.2 ξ

/-- For any nonvanishing profile `u`, the divided travelling-wave ODE is equivalent to the
polynomial travelling-wave ODE. -/
theorem isFhdTravellingWaveDivODE_iff_of_ne_zero {Λ : ℝ} {u : ℝ → ℝ}
    (hu : ∀ ξ : ℝ, u ξ ≠ 0) :
    IsFhdTravellingWaveDivODE Λ u ↔ IsFhdTravellingWaveODE Λ u := by
  rw [isFhdTravellingWaveDivODE_iff, isFhdTravellingWaveODE_iff]
  constructor
  · rintro ⟨hc, _, hode⟩
    refine ⟨hc, fun ξ => ?_⟩
    have hξ := hode ξ
    calc
      -Λ * deriv u ξ = (u ξ) ^ 3 * (-Λ / (u ξ) ^ 3 * deriv u ξ) := by
        field_simp [hu ξ]
      _ = (u ξ) ^ 3 * (deriv (deriv (deriv u)) ξ - deriv u ξ) := by
        rw [← hξ]; ring
  · rintro ⟨hc, hode⟩
    refine ⟨hc, hu, fun ξ => ?_⟩
    have hξ := hode ξ
    calc
      -Λ / (u ξ) ^ 3 * deriv u ξ + deriv u ξ =
          (-Λ * deriv u ξ + (u ξ) ^ 3 * deriv u ξ) / (u ξ) ^ 3 := by
        field_simp [hu ξ]
      _ = deriv (deriv (deriv u)) ξ := by
        rw [hξ]; field_simp [hu ξ]; ring

theorem IsFhdTravellingWaveDivODE.toODE {Λ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) : IsFhdTravellingWaveODE Λ u :=
  (isFhdTravellingWaveDivODE_iff_of_ne_zero hu.ne_zero).mp hu

/-- Localized asymptotic boundary conditions at `±∞` around an equilibrium background `v₀`:
`u → v₀`, `u' → 0`, and `u'' → 0` as `ξ → ±∞`. -/
def IsLocalizedProfile (v₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  Tendsto u atBot (𝓝 v₀) ∧
    Tendsto u atTop (𝓝 v₀) ∧
    Tendsto (deriv u) atBot (𝓝 0) ∧
    Tendsto (deriv u) atTop (𝓝 0) ∧
    Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧
    Tendsto (deriv (deriv u)) atTop (𝓝 0)

theorem isLocalizedProfile_def (v₀ : ℝ) (u : ℝ → ℝ) :
    IsLocalizedProfile v₀ u =
      (Tendsto u atBot (𝓝 v₀) ∧
        Tendsto u atTop (𝓝 v₀) ∧
        Tendsto (deriv u) atBot (𝓝 0) ∧
        Tendsto (deriv u) atTop (𝓝 0) ∧
        Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧
        Tendsto (deriv (deriv u)) atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isLocalizedProfile_iff (v₀ : ℝ) (u : ℝ → ℝ) :
    IsLocalizedProfile v₀ u ↔
      Tendsto u atBot (𝓝 v₀) ∧
        Tendsto u atTop (𝓝 v₀) ∧
        Tendsto (deriv u) atBot (𝓝 0) ∧
        Tendsto (deriv u) atTop (𝓝 0) ∧
        Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧
        Tendsto (deriv (deriv u)) atTop (𝓝 0) :=
  Iff.rfl

theorem IsLocalizedProfile.tendsto_atBot {v₀ : ℝ} {u : ℝ → ℝ}
    (h : IsLocalizedProfile v₀ u) : Tendsto u atBot (𝓝 v₀) :=
  h.1

theorem IsLocalizedProfile.tendsto_atTop {v₀ : ℝ} {u : ℝ → ℝ}
    (h : IsLocalizedProfile v₀ u) : Tendsto u atTop (𝓝 v₀) :=
  h.2.1

theorem IsLocalizedProfile.tendsto_deriv_atBot {v₀ : ℝ} {u : ℝ → ℝ}
    (h : IsLocalizedProfile v₀ u) : Tendsto (deriv u) atBot (𝓝 0) :=
  h.2.2.1

theorem IsLocalizedProfile.tendsto_deriv_atTop {v₀ : ℝ} {u : ℝ → ℝ}
    (h : IsLocalizedProfile v₀ u) : Tendsto (deriv u) atTop (𝓝 0) :=
  h.2.2.2.1

theorem IsLocalizedProfile.tendsto_deriv_deriv_atBot {v₀ : ℝ} {u : ℝ → ℝ}
    (h : IsLocalizedProfile v₀ u) : Tendsto (deriv (deriv u)) atBot (𝓝 0) :=
  h.2.2.2.2.1

theorem IsLocalizedProfile.tendsto_deriv_deriv_atTop {v₀ : ℝ} {u : ℝ → ℝ}
    (h : IsLocalizedProfile v₀ u) : Tendsto (deriv (deriv u)) atTop (𝓝 0) :=
  h.2.2.2.2.2

/-- Any constant nonvanishing function `ξ ↦ v₀` solves the divided travelling-wave ODE and
satisfies the localized profile conditions. -/
theorem isFhdTravellingWaveDivODE_const {Λ v₀ : ℝ} (hv₀ : v₀ ≠ 0) :
    IsFhdTravellingWaveDivODE Λ (fun _ : ℝ => v₀) := by
  refine ⟨contDiff_const, fun _ => hv₀, fun ξ => ?_⟩
  simp

theorem isLocalizedProfile_const (v₀ : ℝ) :
    IsLocalizedProfile v₀ (fun _ : ℝ => v₀) := by
  refine ⟨tendsto_const_nhds, tendsto_const_nhds, ?_, ?_, ?_, ?_⟩ <;>
    simp [deriv_const']

/-! ### Sagdeev Pseudopotential: Algebraic, Calculus, and Equilibrium Properties -/

/-- The Sagdeev pseudopotential `S(v)` associated with asymptotic volatility `v₀` and wave speed
`Λ`: `S(v) = (Λ - v * v₀ ^ 2) * (v - v₀) ^ 2 / (2 * v * v₀ ^ 2)`. -/
noncomputable def sagdeevPotential (v₀ Λ v : ℝ) : ℝ :=
  (Λ - v * v₀ ^ 2) * (v - v₀) ^ 2 / (2 * v * v₀ ^ 2)

theorem sagdeevPotential_def :
    sagdeevPotential = fun v₀ Λ v : ℝ =>
      (Λ - v * v₀ ^ 2) * (v - v₀) ^ 2 / (2 * v * v₀ ^ 2) :=
  rfl

@[simp, grind =]
theorem sagdeevPotential_apply (v₀ Λ v : ℝ) :
    sagdeevPotential v₀ Λ v = (Λ - v * v₀ ^ 2) * (v - v₀) ^ 2 / (2 * v * v₀ ^ 2) :=
  rfl

theorem sagdeevPotential_self (v₀ Λ : ℝ) :
    sagdeevPotential v₀ Λ v₀ = 0 := by
  simp [sagdeevPotential]

theorem sagdeevPotential_turning {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (Λ : ℝ) :
    sagdeevPotential v₀ Λ (Λ / v₀ ^ 2) = 0 := by
  have h2 : v₀ ^ 2 ≠ 0 := pow_ne_zero 2 hv₀
  simp [sagdeevPotential, div_mul_cancel₀ Λ h2]

theorem sagdeevPotential_eq_zero_iff {v₀ Λ v : ℝ} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) :
    sagdeevPotential v₀ Λ v = 0 ↔ v = v₀ ∨ v = Λ / v₀ ^ 2 := by
  have hden : 2 * v * v₀ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hv) (pow_ne_zero 2 hv₀)
  rw [sagdeevPotential_apply, div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
  constructor
  · rintro ((h | h) | h)
    · right; exact eq_div_of_mul_eq (pow_ne_zero 2 hv₀) (sub_eq_zero.mp h).symm
    · left; exact sub_eq_zero.mp h
    · exact absurd h hden
  · rintro (rfl | rfl)
    · left; right; ring
    · left; left; field_simp [pow_ne_zero 2 hv₀]; ring

/-- For `v₀ ≠ 0` and `v > 0`, `sagdeevPotential v₀ Λ v < 0` iff `v ≠ v₀` and `Λ < v * v₀ ^ 2`.
In particular, on `(v₀, ∞)` with `0 < Λ < v₀ ^ 3`, the pseudopotential is also negative. -/
theorem sagdeevPotential_neg_iff {v₀ Λ v : ℝ} (hv₀ : v₀ ≠ 0) (hv : 0 < v) :
    sagdeevPotential v₀ Λ v < 0 ↔ v ≠ v₀ ∧ Λ < v * v₀ ^ 2 := by
  have hv₀2 : 0 < v₀ ^ 2 := sq_pos_of_ne_zero hv₀
  have hden : 0 < 2 * v * v₀ ^ 2 := by positivity
  rw [sagdeevPotential_apply, div_neg_iff]
  constructor
  · rintro (⟨_, hden_neg⟩ | ⟨hnum, _⟩)
    · linarith
    · have hne : v - v₀ ≠ 0 := by
        intro heq
        rw [heq, zero_pow two_ne_zero, mul_zero] at hnum
        exact lt_irrefl 0 hnum
      have hsq_pos : 0 < (v - v₀) ^ 2 := sq_pos_of_ne_zero hne
      have hfac : Λ - v * v₀ ^ 2 < 0 := neg_of_mul_neg_left hnum hsq_pos.le
      exact ⟨sub_ne_zero.mp hne, sub_neg.mp hfac⟩
  · rintro ⟨hne, hlt⟩
    right
    exact ⟨mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)),
      hden⟩

/-- Restricted to `(0, v₀]`, `sagdeevPotential v₀ Λ v < 0` iff `v ∈ Set.Ioo (Λ / v₀ ^ 2) v₀`. -/
theorem sagdeevPotential_neg_iff_mem_Ioo {v₀ Λ v : ℝ} (hv₀ : 0 < v₀) (hv : 0 < v)
    (hv_le : v ≤ v₀) :
    sagdeevPotential v₀ Λ v < 0 ↔ v ∈ Set.Ioo (Λ / v₀ ^ 2) v₀ := by
  rw [sagdeevPotential_neg_iff hv₀.ne' hv, Set.mem_Ioo,
    div_lt_iff₀ (sq_pos_of_pos hv₀)]
  constructor
  · rintro ⟨hne, hlt⟩; exact ⟨hlt, lt_of_le_of_ne hv_le hne⟩
  · rintro ⟨hlt1, hlt2⟩; exact ⟨hlt2.ne, hlt1⟩

/-- For `v₀ ≠ 0` and `v > 0`, `0 < sagdeevPotential v₀ Λ v` iff `v ≠ v₀` and `v * v₀ ^ 2 < Λ`. -/
theorem sagdeevPotential_pos_iff {v₀ Λ v : ℝ} (hv₀ : v₀ ≠ 0) (hv : 0 < v) :
    0 < sagdeevPotential v₀ Λ v ↔ v ≠ v₀ ∧ v * v₀ ^ 2 < Λ := by
  have hv₀2 : 0 < v₀ ^ 2 := sq_pos_of_ne_zero hv₀
  have hden : 0 < 2 * v * v₀ ^ 2 := by positivity
  rw [sagdeevPotential_apply, div_pos_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_neg⟩)
    · have hne : v - v₀ ≠ 0 := by
        intro heq
        rw [heq, zero_pow two_ne_zero, mul_zero] at hnum
        exact lt_irrefl 0 hnum
      have hsq_pos : 0 < (v - v₀) ^ 2 := sq_pos_of_ne_zero hne
      have hfac : 0 < Λ - v * v₀ ^ 2 := pos_of_mul_pos_left hnum hsq_pos.le
      exact ⟨sub_ne_zero.mp hne, sub_pos.mp hfac⟩
    · linarith
  · rintro ⟨hne, hlt⟩
    left
    exact ⟨mul_pos (sub_pos.mpr hlt) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)), hden⟩

theorem sagdeevPotential_pos_of_lt {v₀ Λ v : ℝ} (hv₀ : 0 < v₀) (hv_pos : 0 < v)
    (hv_lt : v < v₀) (hΛ : v₀ ^ 3 ≤ Λ) :
    0 < sagdeevPotential v₀ Λ v := by
  rw [sagdeevPotential_pos_iff hv₀.ne' hv_pos]
  refine ⟨hv_lt.ne, ?_⟩
  have hmul : v * v₀ ^ 2 < v₀ * v₀ ^ 2 := mul_lt_mul_of_pos_right hv_lt (sq_pos_of_pos hv₀)
  have hv3 : v₀ * v₀ ^ 2 = v₀ ^ 3 := by ring
  linarith

theorem sagdeevPotential_pos_of_Ioo_cube {v₀ Λ v : ℝ} (hv₀ : 0 < v₀)
    (hv : v ∈ Set.Ioo v₀ (Λ / v₀ ^ 2)) :
    0 < sagdeevPotential v₀ Λ v := by
  have hv_pos : 0 < v := lt_trans hv₀ hv.1
  rw [sagdeevPotential_pos_iff hv₀.ne' hv_pos]
  refine ⟨hv.1.ne', ?_⟩
  exact (lt_div_iff₀ (sq_pos_of_pos hv₀)).mp hv.2

/-- Scaling invariance of the Sagdeev pseudopotential under `v = v₀ * w` (`v₀ ≠ 0`). -/
theorem sagdeevPotential_scaling {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (Λ w : ℝ) :
    sagdeevPotential v₀ Λ (v₀ * w) = v₀ ^ 2 * sagdeevPotential 1 (Λ / v₀ ^ 3) w := by
  by_cases hw : w = 0
  · simp [sagdeevPotential, hw]
  · simp only [sagdeevPotential]
    field_simp [hv₀, hw]

/-- Explicit first derivative of `sagdeevPotential v₀ Λ` away from `0` when `v₀ ≠ 0`. -/
theorem hasDerivAt_sagdeevPotential {v₀ Λ v : ℝ} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (sagdeevPotential v₀ Λ)
      (-((Λ / 2) * (1 / v ^ 2 - 1 / v₀ ^ 2) + (v - v₀))) v := by
  let g : ℝ → ℝ := fun x =>
    (Λ / (2 * v₀ ^ 2)) * x - Λ / v₀ + (Λ / 2) * x⁻¹ - (x - v₀) ^ 2 / 2
  have hg1 : HasDerivAt (fun x : ℝ => (Λ / (2 * v₀ ^ 2)) * x) ((Λ / (2 * v₀ ^ 2)) * 1) v :=
    (hasDerivAt_id v).const_mul (Λ / (2 * v₀ ^ 2))
  have hg2 : HasDerivAt (fun x : ℝ => (Λ / (2 * v₀ ^ 2)) * x - Λ / v₀)
      ((Λ / (2 * v₀ ^ 2)) * 1 - 0) v :=
    hg1.sub (hasDerivAt_const v (Λ / v₀))
  have hg3 : HasDerivAt (fun x : ℝ => (Λ / 2) * x⁻¹) ((Λ / 2) * (-(v ^ 2)⁻¹)) v :=
    (hasDerivAt_inv hv).const_mul (Λ / 2)
  have hg4 : HasDerivAt (fun x : ℝ => (x - v₀) ^ 2 / 2) ((2 * (v - v₀) ^ 1 * 1) / 2) v :=
    (((hasDerivAt_id v).sub_const v₀).pow 2).div_const 2
  have hg : HasDerivAt g
      (((Λ / (2 * v₀ ^ 2)) * 1 - 0) + (Λ / 2) * (-(v ^ 2)⁻¹) - (2 * (v - v₀) ^ 1 * 1) / 2) v :=
    (hg2.add hg3).sub hg4
  have hEq : g =ᶠ[𝓝 v] sagdeevPotential v₀ Λ := by
    filter_upwards [eventually_ne_nhds hv] with x hx
    simp only [g, sagdeevPotential_apply]
    field_simp [hv₀, hx]
    ring
  refine (hg.congr_of_eventuallyEq hEq.symm).congr_deriv ?_
  field_simp [hv₀, hv]
  ring

theorem deriv_sagdeevPotential {v₀ Λ v : ℝ} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) :
    deriv (sagdeevPotential v₀ Λ) v = -((Λ / 2) * (1 / v ^ 2 - 1 / v₀ ^ 2) + (v - v₀)) :=
  (hasDerivAt_sagdeevPotential hv₀ hv).deriv

theorem neg_deriv_sagdeevPotential {v₀ Λ v : ℝ} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) :
    -deriv (sagdeevPotential v₀ Λ) v = (Λ / 2) * (1 / v ^ 2 - 1 / v₀ ^ 2) + (v - v₀) := by
  rw [deriv_sagdeevPotential hv₀ hv, neg_neg]

/-- Explicit second derivative of `sagdeevPotential v₀ Λ` away from `0` when `v₀ ≠ 0`. -/
theorem hasDerivAt_deriv_sagdeevPotential {v₀ Λ v : ℝ} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (deriv (sagdeevPotential v₀ Λ)) (Λ / v ^ 3 - 1) v := by
  let h : ℝ → ℝ := fun x => -(Λ / 2) * (x ^ 2)⁻¹ + Λ / (2 * v₀ ^ 2) - x + v₀
  have hsq : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * v ^ 1 * 1) / (v ^ 2) ^ 2) v :=
    ((hasDerivAt_id v).pow 2).inv (pow_ne_zero 2 hv)
  have hh1 : HasDerivAt (fun x : ℝ => -(Λ / 2) * (x ^ 2)⁻¹ + Λ / (2 * v₀ ^ 2))
      (-(Λ / 2) * (-(2 * v ^ 1 * 1) / (v ^ 2) ^ 2) + 0) v :=
    (hsq.const_mul (-(Λ / 2))).add (hasDerivAt_const v (Λ / (2 * v₀ ^ 2)))
  have hh : HasDerivAt h ((-(Λ / 2) * (-(2 * v ^ 1 * 1) / (v ^ 2) ^ 2) + 0) - 1 + 0) v :=
    (hh1.sub (hasDerivAt_id v)).add (hasDerivAt_const v v₀)
  have hEq : h =ᶠ[𝓝 v] deriv (sagdeevPotential v₀ Λ) := by
    filter_upwards [eventually_ne_nhds hv] with x hx
    rw [deriv_sagdeevPotential hv₀ hx]
    simp only [h, one_div]
    ring
  refine (hh.congr_of_eventuallyEq hEq.symm).congr_deriv ?_
  field_simp [hv]
  ring

theorem deriv_deriv_sagdeevPotential {v₀ Λ v : ℝ} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) :
    deriv (deriv (sagdeevPotential v₀ Λ)) v = Λ / v ^ 3 - 1 :=
  (hasDerivAt_deriv_sagdeevPotential hv₀ hv).deriv

/-- Equilibrium condition `S'(v₀) = 0` for `v₀ ≠ 0`. -/
theorem deriv_sagdeevPotential_self {v₀ Λ : ℝ} (hv₀ : v₀ ≠ 0) :
    deriv (sagdeevPotential v₀ Λ) v₀ = 0 := by
  rw [deriv_sagdeevPotential hv₀ hv₀]
  simp

/-- Second-derivative value at equilibrium: `S''(v₀) = (Λ - v₀ ^ 3) / v₀ ^ 3` for `v₀ ≠ 0`. -/
theorem deriv_deriv_sagdeevPotential_self {v₀ Λ : ℝ} (hv₀ : v₀ ≠ 0) :
    deriv (deriv (sagdeevPotential v₀ Λ)) v₀ = (Λ - v₀ ^ 3) / v₀ ^ 3 := by
  rw [deriv_deriv_sagdeevPotential hv₀ hv₀]
  field_simp [pow_ne_zero 3 hv₀]

/-- Equilibrium instability condition `S''(v₀) < 0 ↔ Λ < v₀ ^ 3` for positive background
`v₀ > 0`. -/
theorem deriv_deriv_sagdeevPotential_self_lt_zero_iff {v₀ Λ : ℝ} (hv₀ : 0 < v₀) :
    deriv (deriv (sagdeevPotential v₀ Λ)) v₀ < 0 ↔ Λ < v₀ ^ 3 := by
  rw [deriv_deriv_sagdeevPotential_self hv₀.ne', div_neg_iff]
  have hv3 : 0 < v₀ ^ 3 := pow_pos hv₀ 3
  constructor
  · rintro (⟨_, hden_neg⟩ | ⟨hnum, _⟩)
    · linarith
    · exact sub_neg.mp hnum
  · intro h
    right
    exact ⟨sub_neg.mpr h, hv3⟩

theorem deriv_deriv_sagdeevPotential_one_lt_zero_iff (Λ : ℝ) :
    deriv (deriv (sagdeevPotential 1 Λ)) 1 < 0 ↔ Λ < 1 := by
  simpa using deriv_deriv_sagdeevPotential_self_lt_zero_iff (v₀ := (1 : ℝ)) (Λ := Λ) one_pos

/-! ### First and Second ODE Integrations -/

/-- First integration of the divided travelling-wave ODE: `Λ / (2 * u ^ 2) + u = u'' + c₁`
for a real constant `c₁`. -/
theorem firstIntegral_of_isFhdTravellingWaveDivODE {Λ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) :
    ∃ c₁ : ℝ, ∀ ξ : ℝ, Λ / (2 * (u ξ) ^ 2) + u ξ = deriv (deriv u) ξ + c₁ := by
  have hu_diff : Differentiable ℝ u :=
    hu.contDiff.differentiable (by norm_num)
  have hu1 : ContDiff ℝ 2 (deriv u) := hu.contDiff.deriv' (n := 2)
  have hu2 : ContDiff ℝ 1 (deriv (deriv u)) := hu1.deriv' (n := 1)
  have hu2_diff : Differentiable ℝ (deriv (deriv u)) := hu2.differentiable_one
  let F : ℝ → ℝ := fun ξ => deriv (deriv u) ξ - Λ / (2 * (u ξ) ^ 2) - u ξ
  have hF : ∀ ξ : ℝ, HasDerivAt F 0 ξ := by
    intro ξ
    have h0 : HasDerivAt u (deriv u ξ) ξ := (hu_diff ξ).hasDerivAt
    have h2 : HasDerivAt (deriv (deriv u)) (deriv (deriv (deriv u)) ξ) ξ :=
      (hu2_diff ξ).hasDerivAt
    have hsq : HasDerivAt (fun x => (u x) ^ 2) (2 * u ξ ^ 1 * deriv u ξ) ξ :=
      h0.pow 2
    have hne2 : (u ξ) ^ 2 ≠ 0 := pow_ne_zero 2 (hu.ne_zero ξ)
    have hinv : HasDerivAt (fun x => (Λ / 2) * ((u x) ^ 2)⁻¹)
        ((Λ / 2) * (-(2 * u ξ ^ 1 * deriv u ξ) / ((u ξ) ^ 2) ^ 2)) ξ :=
      (hsq.inv hne2).const_mul (Λ / 2)
    have hquot : HasDerivAt (fun x => Λ / (2 * (u x) ^ 2))
        (-Λ / (u ξ) ^ 3 * deriv u ξ) ξ := by
      have heq : (fun x => (Λ / 2) * ((u x) ^ 2)⁻¹) = fun x => Λ / (2 * (u x) ^ 2) := by
        ext x; ring
      rw [heq] at hinv
      refine hinv.congr_deriv ?_
      field_simp [hu.ne_zero ξ]
    refine ((h2.sub hquot).sub h0).congr_deriv ?_
    have hode := hu.ode ξ
    linarith
  have hF_diff : Differentiable ℝ F := fun ξ => (hF ξ).differentiableAt
  have hconst : ∀ ξ : ℝ, F ξ = F 0 :=
    fun ξ => is_const_of_deriv_eq_zero hF_diff (fun t => (hF t).deriv) ξ 0
  refine ⟨-(F 0), fun ξ => ?_⟩
  have hξ := hconst ξ
  dsimp [F]
  dsimp [F] at hξ
  linarith

/-- Identification of the first integration constant `c₁ = Λ / (2 * v₀ ^ 2) + v₀` from limits
`u → v₀ ≠ 0` and `u'' → 0` along any nontrivial filter `l` (such as `atTop` or `atBot`). -/
theorem firstIntegral_const_eq_of_tendsto {Λ v₀ c₁ : ℝ} {u : ℝ → ℝ} {l : Filter ℝ}
    [NeBot l] (hv₀ : v₀ ≠ 0)
    (hint : ∀ ξ : ℝ, Λ / (2 * (u ξ) ^ 2) + u ξ = deriv (deriv u) ξ + c₁)
    (hlim : Tendsto u l (𝓝 v₀)) (hlim₂ : Tendsto (deriv (deriv u)) l (𝓝 0)) :
    c₁ = Λ / (2 * v₀ ^ 2) + v₀ := by
  have hden : 2 * v₀ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hv₀)
  have hL : Tendsto (fun ξ => Λ / (2 * (u ξ) ^ 2) + u ξ) l (𝓝 (Λ / (2 * v₀ ^ 2) + v₀)) :=
    ((tendsto_const_nhds.div (tendsto_const_nhds.mul (hlim.pow 2)) hden)).add hlim
  have hR : Tendsto (fun ξ => deriv (deriv u) ξ + c₁) l (𝓝 (0 + c₁)) :=
    hlim₂.add tendsto_const_nhds
  have heq : (fun ξ => Λ / (2 * (u ξ) ^ 2) + u ξ) = fun ξ => deriv (deriv u) ξ + c₁ :=
    funext hint
  rw [heq] at hL
  have huniq := tendsto_nhds_unique hR hL
  simpa using huniq

/-- Second-order ODE reduction along any nontrivial filter `l` where `u → v₀ ≠ 0` and `u'' → 0`. -/
theorem secondOrderODE_of_tendsto {Λ v₀ : ℝ} {u : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    (hu : IsFhdTravellingWaveDivODE Λ u) (hv₀ : v₀ ≠ 0)
    (hlim : Tendsto u l (𝓝 v₀)) (hlim₂ : Tendsto (deriv (deriv u)) l (𝓝 0)) :
    ∀ ξ : ℝ, (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀) = deriv (deriv u) ξ := by
  obtain ⟨c₁, hc₁⟩ := firstIntegral_of_isFhdTravellingWaveDivODE hu
  have hc₁_eq := firstIntegral_const_eq_of_tendsto hv₀ hc₁ hlim hlim₂
  intro ξ
  have hξ := hc₁ ξ
  rw [hc₁_eq] at hξ
  have hlin : Λ / (2 * (u ξ) ^ 2) - Λ / (2 * v₀ ^ 2) + (u ξ - v₀) = deriv (deriv u) ξ := by
    linarith
  calc
    (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀)
        = Λ / (2 * (u ξ) ^ 2) - Λ / (2 * v₀ ^ 2) + (u ξ - v₀) := by ring
    _ = deriv (deriv u) ξ := hlin

theorem secondOrderODE_of_isFhdTravellingWaveDivODE {Λ v₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) (hv₀ : v₀ ≠ 0)
    (hlim : Tendsto u atTop (𝓝 v₀)) (hlim₂ : Tendsto (deriv (deriv u)) atTop (𝓝 0)) :
    ∀ ξ : ℝ, (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀) = deriv (deriv u) ξ :=
  secondOrderODE_of_tendsto hu hv₀ hlim hlim₂

theorem secondOrderODE_of_isFhdTravellingWaveDivODE_atBot {Λ v₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) (hv₀ : v₀ ≠ 0)
    (hlim : Tendsto u atBot (𝓝 v₀)) (hlim₂ : Tendsto (deriv (deriv u)) atBot (𝓝 0)) :
    ∀ ξ : ℝ, (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀) = deriv (deriv u) ξ :=
  secondOrderODE_of_tendsto hu hv₀ hlim hlim₂

theorem secondOrderODE_of_isLocalizedProfile {Λ v₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) (hv₀ : v₀ ≠ 0) (hloc : IsLocalizedProfile v₀ u) :
    ∀ ξ : ℝ, (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀) = deriv (deriv u) ξ :=
  secondOrderODE_of_isFhdTravellingWaveDivODE hu hv₀ hloc.tendsto_atTop
    hloc.tendsto_deriv_deriv_atTop

/-- Link between the reduced second-order ODE and the Sagdeev force `-S'(u)`. -/
theorem deriv_deriv_eq_neg_deriv_sagdeevPotential {Λ v₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) (hv₀ : v₀ ≠ 0) (hloc : IsLocalizedProfile v₀ u) :
    ∀ ξ : ℝ, deriv (deriv u) ξ = -deriv (sagdeevPotential v₀ Λ) (u ξ) := by
  intro ξ
  rw [neg_deriv_sagdeevPotential hv₀ (hu.ne_zero ξ)]
  exact (secondOrderODE_of_isLocalizedProfile hu hv₀ hloc ξ).symm

/-- Second integration of the reduced second-order ODE:
`(1 / 2) * (u') ^ 2 + c₂ = -Λ / (2 * u) - Λ * u / (2 * v₀ ^ 2) + u ^ 2 / 2 - u * v₀`. -/
theorem secondIntegral_of_secondOrderODE {Λ v₀ : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hne : ∀ ξ : ℝ, u ξ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hode : ∀ ξ : ℝ,
      (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀) = deriv (deriv u) ξ) :
    ∃ c₂ : ℝ, ∀ ξ : ℝ,
      (1 / 2) * (deriv u ξ) ^ 2 + c₂ =
        -Λ / (2 * u ξ) - Λ * u ξ / (2 * v₀ ^ 2) + (u ξ) ^ 2 / 2 - u ξ * v₀ := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu1_diff : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  let G : ℝ → ℝ := fun ξ =>
    (1 / 2) * (deriv u ξ) ^ 2 -
      (-Λ / (2 * u ξ) - Λ * u ξ / (2 * v₀ ^ 2) + (u ξ) ^ 2 / 2 - u ξ * v₀)
  have hG : ∀ ξ : ℝ, HasDerivAt G 0 ξ := by
    intro ξ
    have h0 : HasDerivAt u (deriv u ξ) ξ := (hu_diff ξ).hasDerivAt
    have h1 : HasDerivAt (deriv u) (deriv (deriv u) ξ) ξ := (hu1_diff ξ).hasDerivAt
    have hkin : HasDerivAt (fun x => (1 / 2) * (deriv u x) ^ 2)
        ((1 / 2) * (2 * deriv u ξ ^ 1 * deriv (deriv u) ξ)) ξ :=
      (h1.pow 2).const_mul (1 / 2)
    have hinv : HasDerivAt (fun x => (-Λ / 2) * (u x)⁻¹)
        ((-Λ / 2) * (-(deriv u ξ) / (u ξ) ^ 2)) ξ :=
      (h0.inv (hne ξ)).const_mul (-Λ / 2)
    have ht1 : HasDerivAt (fun x => -Λ / (2 * u x))
        (Λ / (2 * (u ξ) ^ 2) * deriv u ξ) ξ := by
      have heq : (fun x => (-Λ / 2) * (u x)⁻¹) = fun x => -Λ / (2 * u x) := by
        ext x; ring
      rw [heq] at hinv
      refine hinv.congr_deriv ?_
      field_simp [hne ξ]
    have ht2 : HasDerivAt (fun x => Λ * u x / (2 * v₀ ^ 2))
        (Λ / (2 * v₀ ^ 2) * deriv u ξ) ξ := by
      have hmul := h0.const_mul (Λ / (2 * v₀ ^ 2))
      have heq : (fun x => (Λ / (2 * v₀ ^ 2)) * u x) = fun x => Λ * u x / (2 * v₀ ^ 2) := by
        ext x; ring
      rw [heq] at hmul
      exact hmul
    have ht3 : HasDerivAt (fun x => (u x) ^ 2 / 2) ((2 * u ξ ^ 1 * deriv u ξ) / 2) ξ :=
      (h0.pow 2).div_const 2
    have ht4 : HasDerivAt (fun x => u x * v₀) (deriv u ξ * v₀) ξ :=
      h0.mul_const v₀
    have hpot := ((ht1.sub ht2).add ht3).sub ht4
    refine (hkin.sub hpot).congr_deriv ?_
    have hξ := hode ξ
    have hsimp : deriv (deriv u) ξ = (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀) :=
      hξ.symm
    rw [hsimp]
    field_simp [hne ξ, hv₀]
    ring
  have hG_diff : Differentiable ℝ G := fun ξ => (hG ξ).differentiableAt
  have hconst : ∀ ξ : ℝ, G ξ = G 0 :=
    fun ξ => is_const_of_deriv_eq_zero hG_diff (fun t => (hG t).deriv) ξ 0
  refine ⟨-(G 0), fun ξ => ?_⟩
  have hξ := hconst ξ
  dsimp [G]
  dsimp [G] at hξ
  linarith

/-- Identification of the second integration constant `c₂ = -Λ / v₀ - v₀ ^ 2 / 2` from limits
`u → v₀ ≠ 0` and `u' → 0` along any nontrivial filter `l`. -/
theorem secondIntegral_const_eq_of_tendsto {Λ v₀ c₂ : ℝ} {u : ℝ → ℝ} {l : Filter ℝ}
    [NeBot l] (hv₀ : v₀ ≠ 0)
    (hint : ∀ ξ : ℝ,
      (1 / 2) * (deriv u ξ) ^ 2 + c₂ =
        -Λ / (2 * u ξ) - Λ * u ξ / (2 * v₀ ^ 2) + (u ξ) ^ 2 / 2 - u ξ * v₀)
    (hlim : Tendsto u l (𝓝 v₀)) (hlim₁ : Tendsto (deriv u) l (𝓝 0)) :
    c₂ = -Λ / v₀ - v₀ ^ 2 / 2 := by
  have h2v₀ : 2 * v₀ ≠ 0 := mul_ne_zero two_ne_zero hv₀
  have h2v₀2 : 2 * v₀ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hv₀)
  have hL : Tendsto (fun ξ => (1 / 2) * (deriv u ξ) ^ 2 + c₂) l
      (𝓝 ((1 / 2) * 0 ^ 2 + c₂)) :=
    (tendsto_const_nhds.mul (hlim₁.pow 2)).add tendsto_const_nhds
  have ht1 : Tendsto (fun ξ => -Λ / (2 * u ξ)) l (𝓝 (-Λ / (2 * v₀))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hlim) h2v₀
  have ht2 : Tendsto (fun ξ => Λ * u ξ / (2 * v₀ ^ 2)) l (𝓝 (Λ * v₀ / (2 * v₀ ^ 2))) :=
    (tendsto_const_nhds.mul hlim).div tendsto_const_nhds h2v₀2
  have ht3 : Tendsto (fun ξ => (u ξ) ^ 2 / 2) l (𝓝 (v₀ ^ 2 / 2)) :=
    (hlim.pow 2).div_const 2
  have ht4 : Tendsto (fun ξ => u ξ * v₀) l (𝓝 (v₀ * v₀)) :=
    hlim.mul tendsto_const_nhds
  have hR : Tendsto
      (fun ξ => -Λ / (2 * u ξ) - Λ * u ξ / (2 * v₀ ^ 2) + (u ξ) ^ 2 / 2 - u ξ * v₀) l
      (𝓝 (-Λ / (2 * v₀) - Λ * v₀ / (2 * v₀ ^ 2) + v₀ ^ 2 / 2 - v₀ * v₀)) :=
    ((ht1.sub ht2).add ht3).sub ht4
  have heq : (fun ξ => (1 / 2) * (deriv u ξ) ^ 2 + c₂) =
      fun ξ => -Λ / (2 * u ξ) - Λ * u ξ / (2 * v₀ ^ 2) + (u ξ) ^ 2 / 2 - u ξ * v₀ :=
    funext hint
  rw [heq] at hL
  have huniq := tendsto_nhds_unique hR hL
  rw [zero_pow two_ne_zero, mul_zero, zero_add] at huniq
  rw [← huniq]
  field_simp [hv₀]
  ring

/-- Energy balance `(1 / 2) * (u') ^ 2 + sagdeevPotential v₀ Λ u = 0` from the reduced
second-order ODE and asymptotic limits along any nontrivial filter `l`. -/
theorem energyBalance_of_tendsto {Λ v₀ : ℝ} {u : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    (hu : ContDiff ℝ 2 u) (hne : ∀ ξ : ℝ, u ξ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hode : ∀ ξ : ℝ,
      (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀) = deriv (deriv u) ξ)
    (hlim : Tendsto u l (𝓝 v₀)) (hlim₁ : Tendsto (deriv u) l (𝓝 0)) :
    ∀ ξ : ℝ, (1 / 2) * (deriv u ξ) ^ 2 + sagdeevPotential v₀ Λ (u ξ) = 0 := by
  obtain ⟨c₂, hc₂⟩ := secondIntegral_of_secondOrderODE hu hne hv₀ hode
  have hc₂_eq := secondIntegral_const_eq_of_tendsto hv₀ hc₂ hlim hlim₁
  intro ξ
  have hξ := hc₂ ξ
  rw [hc₂_eq] at hξ
  have hS : sagdeevPotential v₀ Λ (u ξ) =
      (-Λ / v₀ - v₀ ^ 2 / 2) -
        (-Λ / (2 * u ξ) - Λ * u ξ / (2 * v₀ ^ 2) + (u ξ) ^ 2 / 2 - u ξ * v₀) := by
    rw [sagdeevPotential_apply]
    field_simp [hne ξ, hv₀]
    ring
  linarith

theorem energyBalance_of_secondOrderODE {Λ v₀ : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hne : ∀ ξ : ℝ, u ξ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hode : ∀ ξ : ℝ,
      (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀) = deriv (deriv u) ξ)
    (hlim : Tendsto u atTop (𝓝 v₀)) (hlim₁ : Tendsto (deriv u) atTop (𝓝 0)) :
    ∀ ξ : ℝ, (1 / 2) * (deriv u ξ) ^ 2 + sagdeevPotential v₀ Λ (u ξ) = 0 :=
  energyBalance_of_tendsto hu hne hv₀ hode hlim hlim₁

theorem energyBalance_of_secondOrderODE_atBot {Λ v₀ : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hne : ∀ ξ : ℝ, u ξ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hode : ∀ ξ : ℝ,
      (Λ / 2) * (1 / (u ξ) ^ 2 - 1 / v₀ ^ 2) + (u ξ - v₀) = deriv (deriv u) ξ)
    (hlim : Tendsto u atBot (𝓝 v₀)) (hlim₁ : Tendsto (deriv u) atBot (𝓝 0)) :
    ∀ ξ : ℝ, (1 / 2) * (deriv u ξ) ^ 2 + sagdeevPotential v₀ Λ (u ξ) = 0 :=
  energyBalance_of_tendsto hu hne hv₀ hode hlim hlim₁

theorem energyBalance_of_isFhdTravellingWaveDivODE {Λ v₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFhdTravellingWaveDivODE Λ u) (hv₀ : v₀ ≠ 0) (hloc : IsLocalizedProfile v₀ u) :
    ∀ ξ : ℝ, (1 / 2) * (deriv u ξ) ^ 2 + sagdeevPotential v₀ Λ (u ξ) = 0 := by
  have hu2 : ContDiff ℝ 2 u := hu.contDiff.of_le (by norm_num)
  exact energyBalance_of_secondOrderODE hu2 hu.ne_zero hv₀
    (secondOrderODE_of_isLocalizedProfile hu hv₀ hloc)
    hloc.tendsto_atTop hloc.tendsto_deriv_atTop

/-! ### Sharp Non-Existence Outside `(0, v₀ ^ 3)` -/

private lemma exists_isLocalMax_of_tendsto_lt {u : ℝ → ℝ} {v₀ ξ₁ : ℝ}
    (hcont : Continuous u) (hbot : Tendsto u atBot (𝓝 v₀)) (htop : Tendsto u atTop (𝓝 v₀))
    (hgt : v₀ < u ξ₁) :
    ∃ ξ₀ : ℝ, IsLocalMax u ξ₀ ∧ u ξ₁ ≤ u ξ₀ := by
  let m : ℝ := (v₀ + u ξ₁) / 2
  have hvm : v₀ < m := by dsimp [m]; linarith
  have hmu : m < u ξ₁ := by dsimp [m]; linarith
  obtain ⟨B, hB⟩ := eventually_atTop.mp (htop.eventually (eventually_lt_nhds hvm))
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot.eventually (eventually_lt_nhds hvm))
  let a : ℝ := min A ξ₁
  let b : ℝ := max B ξ₁
  have hξ₁_mem : ξ₁ ∈ Set.Icc a b := ⟨min_le_right A ξ₁, le_max_right B ξ₁⟩
  obtain ⟨ξ₀, hξ₀_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨ξ₁, hξ₁_mem⟩ hcont.continuousOn
  have hle_ξ₀ : u ξ₁ ≤ u ξ₀ := hmax hξ₁_mem
  have hglobal : ∀ ξ : ℝ, u ξ ≤ u ξ₀ := by
    intro ξ
    by_cases hmem : ξ ∈ Set.Icc a b
    · exact hmax hmem
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with hlt | hgt_b
      · have hξA : ξ ≤ A := le_trans hlt.le (min_le_left A ξ₁)
        exact le_trans (hA ξ hξA).le (le_trans hmu.le hle_ξ₀)
      · have hBξ : B ≤ ξ := le_trans (le_max_left B ξ₁) hgt_b.le
        exact le_trans (hB ξ hBξ).le (le_trans hmu.le hle_ξ₀)
  exact ⟨ξ₀, Filter.Eventually.of_forall hglobal, hle_ξ₀⟩

private lemma exists_isLocalMin_of_lt_tendsto {u : ℝ → ℝ} {v₀ ξ₁ : ℝ}
    (hcont : Continuous u) (hbot : Tendsto u atBot (𝓝 v₀)) (htop : Tendsto u atTop (𝓝 v₀))
    (hlt : u ξ₁ < v₀) :
    ∃ ξ₀ : ℝ, IsLocalMin u ξ₀ ∧ u ξ₀ ≤ u ξ₁ := by
  obtain ⟨ξ₀, hmax, hle⟩ :=
    exists_isLocalMax_of_tendsto_lt hcont.neg hbot.neg htop.neg (neg_lt_neg hlt)
  refine ⟨ξ₀, ?_, neg_le_neg_iff.mp hle⟩
  filter_upwards [hmax] with ξ hξ
  exact neg_le_neg_iff.mp hξ

private lemma isLocalMax_deriv_deriv_nonpos {u : ℝ → ℝ} {ξ₀ : ℝ}
    (hmax : IsLocalMax u ξ₀) (hcont : Continuous u) :
    deriv (deriv u) ξ₀ ≤ 0 := by
  by_contra hnot
  rw [not_le] at hnot
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hnot hmax.deriv_eq_zero
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hsign.and hmax)
  let m : ℝ := (ξ₀ + r) / 2
  have hξ₀_lt_m : ξ₀ < m := by dsimp [m]; linarith
  have hm_lt_r : m < r := by dsimp [m]; linarith
  have hstrict : StrictMonoOn u (Set.Icc ξ₀ m) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ξ₀ m) hcont.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    have hx_mem : x ∈ Set.Ioo l r := ⟨lt_trans hl hx.1, lt_trans hx.2 hm_lt_r⟩
    have hsx := (hsub hx_mem).1
    have hsx_pos : SignType.sign (x - ξ₀) = 1 := sign_pos (sub_pos.mpr hx.1)
    rw [hsx_pos] at hsx
    exact sign_eq_one_iff.mp hsx
  have hlt : u ξ₀ < u m :=
    hstrict (left_mem_Icc.mpr hξ₀_lt_m.le) (right_mem_Icc.mpr hξ₀_lt_m.le) hξ₀_lt_m
  have hm_mem : m ∈ Set.Ioo l r := ⟨lt_trans hl hξ₀_lt_m, hm_lt_r⟩
  have hle : u m ≤ u ξ₀ := (hsub hm_mem).2
  linarith

/-- Any positive localized solution of the divided travelling-wave ODE with `v₀ > 0` and `Λ ≤ 0`
must be identically equal to `v₀`. -/
theorem eq_const_of_localized_pos_soliton_of_le_zero {v₀ Λ : ℝ} {u : ℝ → ℝ}
    (hv₀ : 0 < v₀) (hΛ : Λ ≤ 0) (hu : IsFhdTravellingWaveDivODE Λ u)
    (hpos : ∀ ξ : ℝ, 0 < u ξ) (hloc : IsLocalizedProfile v₀ u) :
    ∀ ξ : ℝ, u ξ = v₀ := by
  have hen := energyBalance_of_isFhdTravellingWaveDivODE hu hv₀.ne' hloc
  intro ξ₁
  by_contra hneq
  have hnonpos : Λ / v₀ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hΛ (sq_nonneg v₀)
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · obtain ⟨ξ₀, hmin, hle⟩ := exists_isLocalMin_of_lt_tendsto
      hu.contDiff.continuous hloc.tendsto_atBot hloc.tendsto_atTop hlt
    have h0 := hen ξ₀
    rw [hmin.deriv_eq_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h0
    rcases (sagdeevPotential_eq_zero_iff hv₀.ne' (hpos ξ₀).ne').mp h0 with heq | heq
    · linarith
    · have hpos0 : 0 < u ξ₀ := hpos ξ₀
      linarith
  · obtain ⟨ξ₀, hmax, hle⟩ := exists_isLocalMax_of_tendsto_lt
      hu.contDiff.continuous hloc.tendsto_atBot hloc.tendsto_atTop hgt
    have h0 := hen ξ₀
    rw [hmax.deriv_eq_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h0
    rcases (sagdeevPotential_eq_zero_iff hv₀.ne' (hpos ξ₀).ne').mp h0 with heq | heq
    · linarith
    · have hpos0 : 0 < u ξ₀ := hpos ξ₀
      linarith

/-- Sharp lower bound on wave speed: for `v₀ > 0` and `Λ ≤ 0`, no non-constant positive localized
travelling wave exists. -/
theorem not_exists_localized_pos_soliton_of_le_zero {v₀ Λ : ℝ}
    (hv₀ : 0 < v₀) (hΛ : Λ ≤ 0) :
    ¬ ∃ u : ℝ → ℝ, (∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) ∧
      IsFhdTravellingWaveDivODE Λ u ∧ (∀ ξ : ℝ, 0 < u ξ) ∧ IsLocalizedProfile v₀ u := by
  rintro ⟨u, ⟨ξ₁, ξ₂, hne⟩, hu, hpos, hloc⟩
  have hconst := eq_const_of_localized_pos_soliton_of_le_zero hv₀ hΛ hu hpos hloc
  exact hne (by rw [hconst ξ₁, hconst ξ₂])

/-- Any positive localized solution of the divided travelling-wave ODE with `v₀ > 0` and
`v₀ ^ 3 ≤ Λ` must be identically equal to `v₀`. -/
theorem eq_const_of_localized_pos_soliton_of_ge_cube {v₀ Λ : ℝ} {u : ℝ → ℝ}
    (hv₀ : 0 < v₀) (hΛ : v₀ ^ 3 ≤ Λ) (hu : IsFhdTravellingWaveDivODE Λ u)
    (hpos : ∀ ξ : ℝ, 0 < u ξ) (hloc : IsLocalizedProfile v₀ u) :
    ∀ ξ : ℝ, u ξ = v₀ := by
  have hen := energyBalance_of_isFhdTravellingWaveDivODE hu hv₀.ne' hloc
  have hode4 := secondOrderODE_of_isLocalizedProfile hu hv₀.ne' hloc
  have hge : ∀ ξ : ℝ, v₀ ≤ u ξ := by
    intro ξ
    by_contra hlt
    rw [not_le] at hlt
    have hS_pos : 0 < sagdeevPotential v₀ Λ (u ξ) :=
      sagdeevPotential_pos_of_lt hv₀ (hpos ξ) hlt hΛ
    have h0 := hen ξ
    have hkin : 0 ≤ (1 / 2) * (deriv u ξ) ^ 2 := by positivity
    linarith
  intro ξ₁
  by_contra hneq
  have hgt : v₀ < u ξ₁ := lt_of_le_of_ne (hge ξ₁) (Ne.symm hneq)
  obtain ⟨ξ₀, hmax, hle⟩ := exists_isLocalMax_of_tendsto_lt
    hu.contDiff.continuous hloc.tendsto_atBot hloc.tendsto_atTop hgt
  have h0 := hen ξ₀
  rw [hmax.deriv_eq_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h0
  rcases (sagdeevPotential_eq_zero_iff hv₀.ne' (hpos ξ₀).ne').mp h0 with heq | heq
  · linarith
  · have hM_gt : v₀ < u ξ₀ := lt_of_lt_of_le hgt hle
    have hM_pos : 0 < u ξ₀ := hpos ξ₀
    have hΛ_eq : Λ = u ξ₀ * v₀ ^ 2 := by
      rw [heq]; field_simp [pow_ne_zero 2 hv₀.ne']
    have hdd_nonpos : deriv (deriv u) ξ₀ ≤ 0 :=
      isLocalMax_deriv_deriv_nonpos hmax hu.contDiff.continuous
    have hdd_eq : deriv (deriv u) ξ₀ = (u ξ₀ - v₀) ^ 2 / (2 * u ξ₀) := by
      have hξ₀ := hode4 ξ₀
      rw [← hξ₀, hΛ_eq]
      field_simp [hM_pos.ne', hv₀.ne']
      ring
    have hdd_pos : 0 < deriv (deriv u) ξ₀ := by
      rw [hdd_eq]
      exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hM_gt.ne')) (mul_pos two_pos hM_pos)
    linarith

/-- Sharp upper bound on wave speed: for `v₀ > 0` and `v₀ ^ 3 ≤ Λ`, no non-constant positive
localized travelling wave exists. -/
theorem not_exists_localized_pos_soliton_of_ge_cube {v₀ Λ : ℝ}
    (hv₀ : 0 < v₀) (hΛ : v₀ ^ 3 ≤ Λ) :
    ¬ ∃ u : ℝ → ℝ, (∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) ∧
      IsFhdTravellingWaveDivODE Λ u ∧ (∀ ξ : ℝ, 0 < u ξ) ∧ IsLocalizedProfile v₀ u := by
  rintro ⟨u, ⟨ξ₁, ξ₂, hne⟩, hu, hpos, hloc⟩
  have hconst := eq_const_of_localized_pos_soliton_of_ge_cube hv₀ hΛ hu hpos hloc
  exact hne (by rw [hconst ξ₁, hconst ξ₂])

/-- Combined sharp wave-speed window for positive localized travelling waves: outside `(0, v₀ ^ 3)`,
no non-constant positive localized solution exists (stated for both `IsFhdTravellingWaveDivODE`
and `IsFhdTravellingWaveODE`). -/
theorem not_exists_localized_pos_soliton_of_outside_Ioo {v₀ Λ : ℝ}
    (hv₀ : 0 < v₀) (hΛ : Λ ≤ 0 ∨ v₀ ^ 3 ≤ Λ) :
    ¬ ∃ u : ℝ → ℝ, (∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) ∧
      IsFhdTravellingWaveODE Λ u ∧ (∀ ξ : ℝ, 0 < u ξ) ∧ IsLocalizedProfile v₀ u := by
  rintro ⟨u, hnonconst, hu, hpos, hloc⟩
  have hdiv : IsFhdTravellingWaveDivODE Λ u :=
    (isFhdTravellingWaveDivODE_iff_of_ne_zero fun ξ => (hpos ξ).ne').mpr hu
  rcases hΛ with hle | hge
  · exact not_exists_localized_pos_soliton_of_le_zero hv₀ hle ⟨u, hnonconst, hdiv, hpos, hloc⟩
  · exact not_exists_localized_pos_soliton_of_ge_cube hv₀ hge ⟨u, hnonconst, hdiv, hpos, hloc⟩

theorem not_exists_localized_pos_soliton_one_of_outside_Ioo {Λ : ℝ} (hΛ : Λ ≤ 0 ∨ 1 ≤ Λ) :
    ¬ ∃ u : ℝ → ℝ, (∃ ξ₁ ξ₂ : ℝ, u ξ₁ ≠ u ξ₂) ∧
      IsFhdTravellingWaveODE Λ u ∧ (∀ ξ : ℝ, 0 < u ξ) ∧ IsLocalizedProfile 1 u := by
  have hΛ' : Λ ≤ 0 ∨ (1 : ℝ) ^ 3 ≤ Λ := by simpa using hΛ
  exact not_exists_localized_pos_soliton_of_outside_Ioo one_pos hΛ'

end Papers.arxiv_2412_19020
