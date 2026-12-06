module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. S. Boxonov, U. A. Rozikov, "Stability
   analysis of a three-dimensional system of Topp model with diabetes", arXiv:2405.00323,
   https://arxiv.org/abs/2405.00323v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00323.Model
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed Points and Nonexistence of Higher-Period Orbits for the Topp Model

This module formalizes the boundary diabetes equilibrium $u_1^* = (g_0 / g_1, 0, 0)$ and the
interior physiological equilibrium $u_2^* = (x^*, y^*, z^*)$, proves their existence and
uniqueness/classification inside the invariant box $\Omega$, establishes exact iterate recurrences
along trajectories, and proves that the discrete-time Topp evolution operator $W$ admits no
periodic points of period $m \ge 2$ in $\Omega$.

## Main declarations

- `fixedPt₁`, `fixedPt₂`: the boundary fixed point $u_1^* = (g_0 / g_1, 0, 0)$ and interior
  fixed point $u_2^* = (x^*, y^*, z^*)$.
- `isFixedPt_fixedPt₁`, `fixedPt₁_mem_invariantBox`: $u_1^*$ is a fixed point of $W$ and lies in
  $\Omega$ under admissible parameters.
- `isFixedPt_fixedPt₂`, `fixedPt₂_mem_invariantBox`, `fixedPt₁_ne_fixedPt₂`: when
  $r_1^2 = 4 r_2 d_0$, $u_2^*$ is a fixed point of $W$, lies in $\Omega$ under the
  two-fixed-point parameter regime, and differs from $u_1^*$.
- `isFixedPt_iff_eq_fixedPt₁_of_lt`, `fixedPts_invariantBox_eq_singleton_of_lt`: uniqueness of
  $u_1^*$ when $r_1^2 < 4 r_2 d_0$.
- `isFixedPt_iff_eq_fixedPt₁_or_fixedPt₂_of_eq`, `fixedPts_invariantBox_eq_pair_of_eq`: exact
  two-point characterization $\{u_1^*, u_2^*\}$ when $r_1^2 = 4 r_2 d_0$.
- `iterate_toppOp_mem_invariantBox`, `iterate_toppOp_two_eq_zero`,
  `iterate_toppOp_one_of_two_eq_zero`, `iterate_toppOp_zero_sub_of_one_two_eq_zero`,
  `iterate_toppOp_two_eq_prod`: forward invariance and coordinate recurrences along iterates
  $W^n(u)$.
- `isFixedPt_of_isPeriodicPt_invariantBox`, `minimalPeriod_ne_of_ge_two`: every periodic point
  of $W$ in $\Omega$ of period $m \ge 2$ is already a fixed point, so no orbit in $\Omega$ has
  minimal period $m \ge 2$.

## Source correspondence

- Source file: `RB-GIB.tex`.
- Equilibrium coordinates $(x^*, y^*, z^*)$: Section 2, Eq. (2.2).
- Existence and classification of fixed points $u_1^*$ and $u_2^*$: Section 2, Proposition 1.
- Nonexistence of $p$-periodic points for $p \ge 2$ in $\Omega$: Section 3, Theorem 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00323

/-! ### Fixed point definitions -/

/-- Boundary diabetes equilibrium $u_1^* = (g_0 / g_1, 0, 0)$ with zero insulin and zero
$\beta$-cell mass. -/
@[expose] noncomputable def fixedPt₁ (p : ToppParams) : Fin 3 → ℝ :=
  state (p.g₀ / p.g₁) 0 0

/-- First coordinate of `fixedPt₁ p`. -/
@[simp] theorem fixedPt₁_zero (p : ToppParams) : fixedPt₁ p 0 = p.g₀ / p.g₁ := rfl

/-- Second coordinate of `fixedPt₁ p`. -/
@[simp] theorem fixedPt₁_one (p : ToppParams) : fixedPt₁ p 1 = 0 := rfl

/-- Third coordinate of `fixedPt₁ p`. -/
@[simp] theorem fixedPt₁_two (p : ToppParams) : fixedPt₁ p 2 = 0 := rfl

/-- Definitional unfolding of `fixedPt₁`. -/
theorem fixedPt₁_def (p : ToppParams) : fixedPt₁ p = state (p.g₀ / p.g₁) 0 0 := rfl

/-- Interior physiological equilibrium $u_2^* = (x^*, y^*, z^*)$ with positive glucose, insulin,
and $\beta$-cell mass. -/
@[expose] noncomputable def fixedPt₂ (p : ToppParams) : Fin 3 → ℝ :=
  state p.xStar p.yStar p.zStar

/-- First coordinate of `fixedPt₂ p`. -/
@[simp] theorem fixedPt₂_zero (p : ToppParams) : fixedPt₂ p 0 = p.xStar := rfl

/-- Second coordinate of `fixedPt₂ p`. -/
@[simp] theorem fixedPt₂_one (p : ToppParams) : fixedPt₂ p 1 = p.yStar := rfl

/-- Third coordinate of `fixedPt₂ p`. -/
@[simp] theorem fixedPt₂_two (p : ToppParams) : fixedPt₂ p 2 = p.zStar := rfl

/-- Definitional unfolding of `fixedPt₂`. -/
theorem fixedPt₂_def (p : ToppParams) : fixedPt₂ p = state p.xStar p.yStar p.zStar := rfl

/-! ### Existence and classification of fixed points -/

/-- The boundary point $u_1^* = (g_0 / g_1, 0, 0)$ is always a fixed point of $W$. -/
theorem isFixedPt_fixedPt₁ (p : ToppParams) :
    Function.IsFixedPt (toppOp p) (fixedPt₁ p) := by
  apply state_ext
  · simp only [toppOp_zero, fixedPt₁_zero, fixedPt₁_one]
    have hg₁ : p.g₁ ≠ 0 := ne_of_gt p.g₁_pos
    field_simp
    ring
  · simp only [toppOp_one, fixedPt₁_one, fixedPt₁_two]
    ring
  · simp only [toppOp_two, fixedPt₁_two]
    ring

/-- Under admissible parameters, $u_1^*$ belongs to the compact invariant box $\Omega$. -/
theorem fixedPt₁_mem_invariantBox (p : ToppParams) (hp : IsAdmissibleParams p) :
    fixedPt₁ p ∈ invariantBox p := by
  simp only [mem_invariantBox_iff, fixedPt₁_zero, fixedPt₁_one, fixedPt₁_two]
  have hg₀ : 0 < p.g₀ := p.g₀_pos
  have hg₁ : 0 < p.g₁ := p.g₁_pos
  have hg₁_lt : p.g₁ < 1 := hp.1
  have hg₀_le : p.g₀ ≤ p.g₀ / p.g₁ := (le_div_iff₀ hg₁).mpr (by nlinarith)
  exact ⟨hg₀_le, hp.2.2.2.1, le_rfl, le_of_lt (p.B_pos hp), le_rfl, le_of_lt (p.C_pos hp)⟩

/-- When $r_1^2 = 4 r_2 d_0$, the interior point $u_2^* = (x^*, y^*, z^*)$ is a fixed point of
$W$. -/
theorem isFixedPt_fixedPt₂ (p : ToppParams) (hr : p.r₁ ^ 2 = 4 * p.r₂ * p.d₀) :
    Function.IsFixedPt (toppOp p) (fixedPt₂ p) := by
  have hr₁ : 0 < p.r₁ := p.r₁_pos
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hc : 0 < p.c := p.c_pos
  have hs₁ : 0 < p.s₁ := p.s₁_pos
  have hs₂ : 0 < p.s₂ := p.s₂_pos
  have hx : 0 < p.xStar := p.xStar_pos
  apply state_ext
  · simp only [toppOp_zero, fixedPt₂_zero, fixedPt₂_one]
    rw [ToppParams.yStar_def]
    field_simp
    ring
  · simp only [toppOp_one, fixedPt₂_zero, fixedPt₂_one, fixedPt₂_two]
    rw [ToppParams.zStar_def]
    field_simp
    ring
  · simp only [toppOp_two, fixedPt₂_zero, fixedPt₂_two]
    rw [ToppParams.xStar_def]
    have hquad : -p.d₀ + p.r₁ * (p.r₁ / (2 * p.r₂)) - p.r₂ * (p.r₁ / (2 * p.r₂)) ^ 2 = 0 := by
      have h4r₂ : 4 * p.r₂ ≠ 0 := by positivity
      apply mul_left_cancel₀ h4r₂
      calc
        4 * p.r₂ * (-p.d₀ + p.r₁ * (p.r₁ / (2 * p.r₂)) - p.r₂ * (p.r₁ / (2 * p.r₂)) ^ 2)
            = p.r₁ ^ 2 - 4 * p.r₂ * p.d₀ := by field_simp; ring
        _ = 0 := sub_eq_zero.mpr hr
        _ = 4 * p.r₂ * 0 := by ring
    rw [hquad]
    ring

/-- Under admissible parameters and the two-fixed-point regime, $u_2^*$ lies in the compact
invariant box $\Omega$. -/
theorem fixedPt₂_mem_invariantBox (p : ToppParams) (h2 : HasTwoFixedPointsParams p) :
    fixedPt₂ p ∈ invariantBox p := by
  simp only [mem_invariantBox_iff, fixedPt₂_zero, fixedPt₂_one, fixedPt₂_two]
  have hr₁ : 0 < p.r₁ := p.r₁_pos
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hc : 0 < p.c := p.c_pos
  have hs₁ : 0 < p.s₁ := p.s₁_pos
  have hk : 0 < p.k := p.k_pos
  have hx : 0 < p.xStar := p.xStar_pos
  have hg₀_le_x : p.g₀ ≤ p.xStar := by
    rw [ToppParams.xStar_def]
    exact le_of_lt h2.2.2.1
  have hx_le_A : p.xStar ≤ p.A := by
    rw [ToppParams.xStar_def, ToppParams.A_def]
    have hsqrt : 0 ≤ Real.sqrt (p.r₁ ^ 2 + 4 * p.r₂ * (1 - p.d₀)) := Real.sqrt_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hy_le_B : p.yStar ≤ p.B := by
    rw [ToppParams.yStar_def, ToppParams.B_def]
    have hx_ne : p.xStar ≠ 0 := ne_of_gt hx
    have hnum : p.g₀ - p.g₁ * p.xStar ≤ (1 - p.g₁) * p.xStar := by nlinarith
    calc
      (p.g₀ - p.g₁ * p.xStar) / (p.c * p.xStar)
          ≤ (1 - p.g₁) * p.xStar / (p.c * p.xStar) :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ = (1 - p.g₁) / p.c := by field_simp
  have hz_le_C : p.zStar ≤ p.C := by
    rw [ToppParams.zStar_def, ToppParams.yStar_def, ToppParams.C_def]
    have hdenom : 0 < p.s₁ * p.c * p.xStar ^ 3 := by positivity
    have hrewrite :
        p.k * ((p.g₀ - p.g₁ * p.xStar) / (p.c * p.xStar)) * (p.s₂ + p.xStar ^ 2) /
            (p.s₁ * p.xStar ^ 2) =
          p.k * ((p.g₀ - p.g₁ * p.xStar) * (p.s₂ + p.xStar ^ 2)) /
            (p.s₁ * p.c * p.xStar ^ 3) := by
      field_simp
    rw [hrewrite, div_le_div_iff₀ hdenom (by positivity)]
    have hxsq : p.xStar ^ 2 = p.d₀ / p.r₂ := by
      rw [ToppParams.xStar_def]
      calc
        (p.r₁ / (2 * p.r₂)) ^ 2 = p.r₁ ^ 2 / (4 * p.r₂ ^ 2) := by ring
        _ = (4 * p.r₂ * p.d₀) / (4 * p.r₂ ^ 2) := by rw [h2.1]
        _ = p.d₀ / p.r₂ := by field_simp
    have hkey : (p.g₀ - p.g₁ * p.xStar) * p.s₂ ≤ (p.xStar - p.g₀) * p.xStar ^ 2 := by
      rw [hxsq, ToppParams.xStar_def]
      have hscale :
          2 * p.r₂ ^ 2 * ((p.g₀ - p.g₁ * (p.r₁ / (2 * p.r₂))) * p.s₂) ≤
            2 * p.r₂ ^ 2 * ((p.r₁ / (2 * p.r₂) - p.g₀) * (p.d₀ / p.r₂)) := by
        have hlhs :
            2 * p.r₂ ^ 2 * ((p.g₀ - p.g₁ * (p.r₁ / (2 * p.r₂))) * p.s₂) =
              p.s₂ * p.r₂ * (2 * p.r₂ * p.g₀ - p.g₁ * p.r₁) := by
          field_simp
        have hrhs :
            2 * p.r₂ ^ 2 * ((p.r₁ / (2 * p.r₂) - p.g₀) * (p.d₀ / p.r₂)) =
              p.d₀ * (p.r₁ - 2 * p.r₂ * p.g₀) := by
          field_simp
        rw [hlhs, hrhs]
        exact h2.2.2.2
      exact le_of_mul_le_mul_left hscale (by positivity)
    have hpoly :
        (p.g₀ - p.g₁ * p.xStar) * (p.s₂ + p.xStar ^ 2) ≤ (1 - p.g₁) * p.xStar ^ 3 := by
      nlinarith [sq_nonneg p.xStar]
    have hnonneg : 0 ≤ p.k * (p.s₁ * p.c) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpoly hnonneg
    linarith [show p.k * ((p.g₀ - p.g₁ * p.xStar) * (p.s₂ + p.xStar ^ 2)) * (p.s₁ * p.c) =
        p.k * (p.s₁ * p.c) * ((p.g₀ - p.g₁ * p.xStar) * (p.s₂ + p.xStar ^ 2)) by ring,
      show (1 - p.g₁) * p.k * (p.s₁ * p.c * p.xStar ^ 3) =
        p.k * (p.s₁ * p.c) * ((1 - p.g₁) * p.xStar ^ 3) by ring]
  exact ⟨hg₀_le_x, hx_le_A, le_of_lt (p.yStar_pos h2), hy_le_B, le_of_lt (p.zStar_pos h2), hz_le_C⟩

/-- In the two-fixed-point regime, $u_1^*$ and $u_2^*$ are distinct fixed points. -/
theorem fixedPt₁_ne_fixedPt₂ (p : ToppParams) (h2 : HasTwoFixedPointsParams p) :
    fixedPt₁ p ≠ fixedPt₂ p := by
  intro h
  have h2coord : fixedPt₁ p 2 = fixedPt₂ p 2 := congr_fun h 2
  simp only [fixedPt₁_two, fixedPt₂_two] at h2coord
  linarith [p.zStar_pos h2]

private lemma quadFactor_eq_one_iff_of_eq (p : ToppParams) (heq : p.r₁ ^ 2 = 4 * p.r₂ * p.d₀)
    (x : ℝ) :
    1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 = 1 ↔ x = p.xStar := by
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have h4r₂ : 4 * p.r₂ ≠ 0 := by positivity
  rw [ToppParams.xStar_def]
  constructor
  · intro h
    have hsq : (2 * p.r₂ * x - p.r₁) ^ 2 = 0 := by
      have hid :
          4 * p.r₂ * (1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 - 1) =
            (p.r₁ ^ 2 - 4 * p.r₂ * p.d₀) - (2 * p.r₂ * x - p.r₁) ^ 2 := by ring
      rw [h, heq] at hid
      linarith
    have hlin : 2 * p.r₂ * x - p.r₁ = 0 := sq_eq_zero_iff.mp hsq
    field_simp
    linarith
  · rintro rfl
    apply mul_left_cancel₀ h4r₂
    calc
      4 * p.r₂ * (1 - p.d₀ + p.r₁ * (p.r₁ / (2 * p.r₂)) - p.r₂ * (p.r₁ / (2 * p.r₂)) ^ 2)
          = 4 * p.r₂ + (p.r₁ ^ 2 - 4 * p.r₂ * p.d₀) := by field_simp; ring
      _ = 4 * p.r₂ * 1 := by rw [heq]; ring

private lemma quadFactor_ne_one_of_lt (p : ToppParams) (hlt : p.r₁ ^ 2 < 4 * p.r₂ * p.d₀)
    (x : ℝ) :
    1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 ≠ 1 := by
  intro h
  have hr₂ : 0 < p.r₂ := p.r₂_pos
  have hsq : 0 ≤ (2 * p.r₂ * x - p.r₁) ^ 2 := sq_nonneg _
  have hid :
      4 * p.r₂ * (1 - p.d₀ + p.r₁ * x - p.r₂ * x ^ 2 - 1) =
        (p.r₁ ^ 2 - 4 * p.r₂ * p.d₀) - (2 * p.r₂ * x - p.r₁) ^ 2 := by
    ring
  nlinarith

private lemma eq_fixedPt₁_of_isFixedPt_of_two_eq_zero (p : ToppParams) {u : Fin 3 → ℝ}
    (hfix : Function.IsFixedPt (toppOp p) u) (hz : u 2 = 0) :
    u = fixedPt₁ p := by
  have h0 : toppOp p u 0 = u 0 := congr_fun hfix 0
  have h1 : toppOp p u 1 = u 1 := congr_fun hfix 1
  simp only [toppOp_zero, toppOp_one, hz] at h0 h1
  have hy : u 1 = 0 := by
    have hk : p.k ≠ 0 := ne_of_gt p.k_pos
    apply mul_left_cancel₀ hk
    linarith
  have hx : u 0 = p.g₀ / p.g₁ := by
    have hg₁ : p.g₁ ≠ 0 := ne_of_gt p.g₁_pos
    apply mul_left_cancel₀ hg₁
    calc
      p.g₁ * u 0 = p.g₀ := by rw [hy] at h0; linarith
      _ = p.g₁ * (p.g₀ / p.g₁) := by field_simp
  exact state_ext hx hy hz

/-- When $r_1^2 < 4 r_2 d_0$, $u_1^* = (g_0 / g_1, 0, 0)$ is the unique fixed point of $W$ in
$\mathbb{R}^3$. -/
theorem isFixedPt_iff_eq_fixedPt₁_of_lt (p : ToppParams) (hlt : p.r₁ ^ 2 < 4 * p.r₂ * p.d₀)
    (u : Fin 3 → ℝ) :
    Function.IsFixedPt (toppOp p) u ↔ u = fixedPt₁ p := by
  refine ⟨fun hfix => ?_, fun h => h ▸ isFixedPt_fixedPt₁ p⟩
  by_cases hz : u 2 = 0
  · exact eq_fixedPt₁_of_isFixedPt_of_two_eq_zero p hfix hz
  · exfalso
    have h2 : toppOp p u 2 = u 2 := congr_fun hfix 2
    simp only [toppOp_two] at h2
    have hfac : 1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2 = 1 := by
      apply mul_right_cancel₀ hz
      linarith
    exact quadFactor_ne_one_of_lt p hlt (u 0) hfac

/-- Under admissible parameters with $r_1^2 < 4 r_2 d_0$, the set of fixed points of $W$ in
$\Omega$ is the singleton $\{u_1^*\}$. -/
theorem fixedPts_invariantBox_eq_singleton_of_lt (p : ToppParams) (hp : IsAdmissibleParams p)
    (hlt : p.r₁ ^ 2 < 4 * p.r₂ * p.d₀) :
    {u ∈ invariantBox p | Function.IsFixedPt (toppOp p) u} = {fixedPt₁ p} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isFixedPt_iff_eq_fixedPt₁_of_lt p hlt]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ fixedPt₁_mem_invariantBox p hp, h⟩⟩

/-- When $r_1^2 = 4 r_2 d_0$, the fixed points of $W$ in $\mathbb{R}^3$ are precisely $u_1^*$ and
$u_2^*$. -/
theorem isFixedPt_iff_eq_fixedPt₁_or_fixedPt₂_of_eq (p : ToppParams)
    (heq : p.r₁ ^ 2 = 4 * p.r₂ * p.d₀) (u : Fin 3 → ℝ) :
    Function.IsFixedPt (toppOp p) u ↔ u = fixedPt₁ p ∨ u = fixedPt₂ p := by
  refine ⟨fun hfix => ?_, fun h => h.elim (fun h1 => h1 ▸ isFixedPt_fixedPt₁ p)
    (fun h2 => h2 ▸ isFixedPt_fixedPt₂ p heq)⟩
  by_cases hz : u 2 = 0
  · exact Or.inl (eq_fixedPt₁_of_isFixedPt_of_two_eq_zero p hfix hz)
  · right
    have h0 : toppOp p u 0 = u 0 := congr_fun hfix 0
    have h1 : toppOp p u 1 = u 1 := congr_fun hfix 1
    have h2 : toppOp p u 2 = u 2 := congr_fun hfix 2
    simp only [toppOp_zero, toppOp_one, toppOp_two] at h0 h1 h2
    have hfac : 1 - p.d₀ + p.r₁ * u 0 - p.r₂ * (u 0) ^ 2 = 1 := by
      apply mul_right_cancel₀ hz
      linarith
    have hx : u 0 = p.xStar := (quadFactor_eq_one_iff_of_eq p heq (u 0)).mp hfac
    have hx_pos : 0 < p.xStar := p.xStar_pos
    have hc : 0 < p.c := p.c_pos
    have hs₁ : 0 < p.s₁ := p.s₁_pos
    have hs₂ : 0 < p.s₂ := p.s₂_pos
    have hk : 0 < p.k := p.k_pos
    have hy : u 1 = p.yStar := by
      rw [ToppParams.yStar_def]
      have hcx : p.c * p.xStar ≠ 0 := by positivity
      apply mul_left_cancel₀ hcx
      calc
        p.c * p.xStar * u 1 = p.g₀ - p.g₁ * p.xStar := by rw [hx] at h0; linarith
        _ = p.c * p.xStar * ((p.g₀ - p.g₁ * p.xStar) / (p.c * p.xStar)) := by field_simp
    have hzz : u 2 = p.zStar := by
      rw [hx, hy] at h1
      rw [ToppParams.zStar_def]
      have hterm : p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2) * u 2 = p.k * p.yStar := by linarith
      have hnum : p.s₁ * p.xStar ^ 2 ≠ 0 := by positivity
      have hden : p.s₂ + p.xStar ^ 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ hnum
      calc
        p.s₁ * p.xStar ^ 2 * u 2
            = (p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2) * u 2) * (p.s₂ + p.xStar ^ 2) := by
              field_simp
        _ = (p.k * p.yStar) * (p.s₂ + p.xStar ^ 2) := by rw [hterm]
        _ = p.s₁ * p.xStar ^ 2 *
              (p.k * p.yStar * (p.s₂ + p.xStar ^ 2) / (p.s₁ * p.xStar ^ 2)) := by
              field_simp
    exact state_ext hx hy hzz

/-- Under admissible parameters and the two-fixed-point regime, the set of fixed points of $W$ in
$\Omega$ is $\{u_1^*, u_2^*\}$. -/
theorem fixedPts_invariantBox_eq_pair_of_eq (p : ToppParams) (hp : IsAdmissibleParams p)
    (h2 : HasTwoFixedPointsParams p) :
    {u ∈ invariantBox p | Function.IsFixedPt (toppOp p) u} = {fixedPt₁ p, fixedPt₂ p} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    isFixedPt_iff_eq_fixedPt₁_or_fixedPt₂_of_eq p h2.1]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with rfl | rfl
  · exact fixedPt₁_mem_invariantBox p hp
  · exact fixedPt₂_mem_invariantBox p h2

/-! ### Iterate recurrences and nonexistence of higher-period orbits -/

/-- Forward invariance of $\Omega$ along all iterates $W^n(u)$ under admissible parameters. -/
theorem iterate_toppOp_mem_invariantBox (p : ToppParams) (hp : IsAdmissibleParams p)
    {u : Fin 3 → ℝ} (hu : u ∈ invariantBox p) (n : ℕ) :
    (toppOp p)^[n] u ∈ invariantBox p := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact toppOp_mapsTo_invariantBox p hp ih

/-- If $z^{(0)} = 0$, then $z^{(n)} = 0$ for every iterate $n \ge 0$. -/
theorem iterate_toppOp_two_eq_zero (p : ToppParams) {u : Fin 3 → ℝ} (hz : u 2 = 0) (n : ℕ) :
    ((toppOp p)^[n] u) 2 = 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply', toppOp_two, ih]
    ring

/-- If $z^{(0)} = 0$, then $y^{(n)} = (1 - k)^n y^{(0)}$ for every iterate $n \ge 0$. -/
theorem iterate_toppOp_one_of_two_eq_zero (p : ToppParams) {u : Fin 3 → ℝ} (hz : u 2 = 0) (n : ℕ) :
    ((toppOp p)^[n] u) 1 = (1 - p.k) ^ n * u 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : ((toppOp p)^[n] u) 2 = 0 := iterate_toppOp_two_eq_zero p hz n
    rw [Function.iterate_succ_apply', toppOp_one, hzn, ih]
    ring

/-- If $y^{(0)} = z^{(0)} = 0$, then $x^{(n)} - g_0 / g_1 = (1 - g_1)^n (x^{(0)} - g_0 / g_1)$
for every iterate $n \ge 0$. -/
theorem iterate_toppOp_zero_sub_of_one_two_eq_zero (p : ToppParams) {u : Fin 3 → ℝ}
    (hy : u 1 = 0) (hz : u 2 = 0) (n : ℕ) :
    ((toppOp p)^[n] u) 0 - p.g₀ / p.g₁ = (1 - p.g₁) ^ n * (u 0 - p.g₀ / p.g₁) := by
  have hg₁ : p.g₁ ≠ 0 := ne_of_gt p.g₁_pos
  induction n with
  | zero => simp
  | succ n ih =>
    have hyn : ((toppOp p)^[n] u) 1 = 0 := by
      rw [iterate_toppOp_one_of_two_eq_zero p hz n, hy, mul_zero]
    rw [Function.iterate_succ_apply', toppOp_zero, hyn]
    calc
      p.g₀ - p.g₁ * ((toppOp p)^[n] u) 0 - p.c * ((toppOp p)^[n] u) 0 * 0 +
          ((toppOp p)^[n] u) 0 - p.g₀ / p.g₁
          = (1 - p.g₁) * (((toppOp p)^[n] u) 0 - p.g₀ / p.g₁) := by field_simp; ring
      _ = (1 - p.g₁) * ((1 - p.g₁) ^ n * (u 0 - p.g₀ / p.g₁)) := by rw [ih]
      _ = (1 - p.g₁) ^ (n + 1) * (u 0 - p.g₀ / p.g₁) := by ring

/-- Product formula for the third coordinate along iterates:
$z^{(n)} = z^{(0)} \prod_{m=0}^{n-1} (1 - d_0 + r_1 x^{(m)} - r_2 (x^{(m)})^2)$. -/
theorem iterate_toppOp_two_eq_prod (p : ToppParams) (u : Fin 3 → ℝ) (n : ℕ) :
    ((toppOp p)^[n] u) 2 =
      u 2 * ∏ m ∈ Finset.range n,
        (1 - p.d₀ + p.r₁ * (((toppOp p)^[m] u) 0) - p.r₂ * (((toppOp p)^[m] u) 0) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', toppOp_two, ih, Finset.prod_range_succ]
    ring

private lemma prod_range_le_one {f : ℕ → ℝ} {n : ℕ}
    (h0 : ∀ k < n, 0 ≤ f k) (h1 : ∀ k < n, f k ≤ 1) :
    ∏ k ∈ Finset.range n, f k ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hp0 : 0 ≤ ∏ k ∈ Finset.range n, f k :=
      Finset.prod_nonneg fun k hk => h0 k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
    have hp1 : ∏ k ∈ Finset.range n, f k ≤ 1 :=
      ih (fun k hk => h0 k (Nat.lt_succ_of_lt hk)) (fun k hk => h1 k (Nat.lt_succ_of_lt hk))
    have hfn0 : 0 ≤ f n := h0 n (Nat.lt_succ_self n)
    have hfn1 : f n ≤ 1 := h1 n (Nat.lt_succ_self n)
    nlinarith

private lemma forall_lt_eq_one_of_prod_range_eq_one {f : ℕ → ℝ} {n : ℕ}
    (h0 : ∀ k < n, 0 ≤ f k) (h1 : ∀ k < n, f k ≤ 1)
    (hprod : ∏ k ∈ Finset.range n, f k = 1) :
    ∀ k < n, f k = 1 := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [Finset.prod_range_succ] at hprod
    have hp0 : 0 ≤ ∏ k ∈ Finset.range n, f k :=
      Finset.prod_nonneg fun k hk => h0 k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
    have hp1 : ∏ k ∈ Finset.range n, f k ≤ 1 :=
      prod_range_le_one
        (fun k hk => h0 k (Nat.lt_succ_of_lt hk))
        (fun k hk => h1 k (Nat.lt_succ_of_lt hk))
    have hfn0 : 0 ≤ f n := h0 n (Nat.lt_succ_self n)
    have hfn1 : f n ≤ 1 := h1 n (Nat.lt_succ_self n)
    have hpeq : ∏ k ∈ Finset.range n, f k = 1 := by nlinarith
    have hfneq : f n = 1 := by nlinarith
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih (fun j hj => h0 j (Nat.lt_succ_of_lt hj))
        (fun j hj => h1 j (Nat.lt_succ_of_lt hj)) hpeq k hlt
    · exact hfneq

/-- Under admissible parameters, every periodic point $u \in \Omega$ of period $m \ge 2$ is
already a fixed point of $W$. -/
theorem isFixedPt_of_isPeriodicPt_invariantBox (p : ToppParams) (hp : IsAdmissibleParams p)
    {u : Fin 3 → ℝ} (hu : u ∈ invariantBox p) {m : ℕ} (hm : 2 ≤ m)
    (hper : Function.IsPeriodicPt (toppOp p) m u) :
    Function.IsFixedPt (toppOp p) u := by
  have hm_ne : m ≠ 0 := by omega
  by_cases hz : u 2 = 0
  · have hy_eq : u 1 = (1 - p.k) ^ m * u 1 := by
      have h1 : ((toppOp p)^[m] u) 1 = u 1 := congr_fun hper 1
      rw [iterate_toppOp_one_of_two_eq_zero p hz m] at h1
      exact h1.symm
    have hpowk : (1 - p.k) ^ m < 1 :=
      pow_lt_one₀ (sub_nonneg.mpr hp.2.1) (sub_lt_self 1 p.k_pos) hm_ne
    have hy : u 1 = 0 := by nlinarith
    have hx_eq : u 0 - p.g₀ / p.g₁ = (1 - p.g₁) ^ m * (u 0 - p.g₀ / p.g₁) := by
      have h0 : ((toppOp p)^[m] u) 0 = u 0 := congr_fun hper 0
      have hsub := iterate_toppOp_zero_sub_of_one_two_eq_zero p hy hz m
      rw [h0] at hsub
      exact hsub
    have hpowg₁ : (1 - p.g₁) ^ m < 1 :=
      pow_lt_one₀ (sub_nonneg.mpr (le_of_lt hp.1)) (sub_lt_self 1 p.g₁_pos) hm_ne
    have hx : u 0 = p.g₀ / p.g₁ := by nlinarith
    have hu_eq : u = fixedPt₁ p := state_ext hx hy hz
    exact hu_eq ▸ isFixedPt_fixedPt₁ p
  · let f : ℕ → ℝ := fun k =>
      1 - p.d₀ + p.r₁ * (((toppOp p)^[k] u) 0) - p.r₂ * (((toppOp p)^[k] u) 0) ^ 2
    have hprod_eq : ∏ k ∈ Finset.range m, f k = 1 := by
      have h2 : ((toppOp p)^[m] u) 2 = u 2 := congr_fun hper 2
      rw [iterate_toppOp_two_eq_prod] at h2
      apply mul_left_cancel₀ hz
      simpa [f] using h2
    have hf0 : ∀ k < m, 0 ≤ f k := by
      intro k _
      have hk_box := iterate_toppOp_mem_invariantBox p hp hu k
      have hxk_nonneg : 0 ≤ ((toppOp p)^[k] u) 0 :=
        le_trans (le_of_lt p.g₀_pos) hk_box.1
      exact quadFactor_nonneg_of_mem_Icc p hp.2.2.1 ⟨hxk_nonneg, hk_box.2.1⟩
    have hf1 : ∀ k < m, f k ≤ 1 := fun k _ => quadFactor_le_one p hp (((toppOp p)^[k] u) 0)
    have hfall : ∀ k < m, f k = 1 := forall_lt_eq_one_of_prod_range_eq_one hf0 hf1 hprod_eq
    rcases lt_or_eq_of_le hp.2.2.2.2 with hlt | heq
    · exact absurd (hfall 0 (by omega)) (quadFactor_ne_one_of_lt p hlt (u 0))
    · have hx_lt : ∀ k < m, ((toppOp p)^[k] u) 0 = p.xStar := fun k hk =>
        (quadFactor_eq_one_iff_of_eq p heq (((toppOp p)^[k] u) 0)).mp (hfall k hk)
      have hx0 : u 0 = p.xStar := by simpa using hx_lt 0 (by omega)
      have hx1 : (toppOp p u) 0 = p.xStar := by simpa using hx_lt 1 (by omega)
      have hx2 : (toppOp p (toppOp p u)) 0 = p.xStar := by
        rcases eq_or_lt_of_le hm with rfl | h2m
        · have h2per : (toppOp p)^[2] u = u := hper
          rw [Function.iterate_succ_apply', Function.iterate_one] at h2per
          rw [h2per, hx0]
        · simpa [Function.iterate_succ_apply'] using hx_lt 2 h2m
      have hx_pos : 0 < p.xStar := p.xStar_pos
      have hc : 0 < p.c := p.c_pos
      have hs₁ : 0 < p.s₁ := p.s₁_pos
      have hs₂ : 0 < p.s₂ := p.s₂_pos
      have hk : 0 < p.k := p.k_pos
      have hy0 : u 1 = p.yStar := by
        rw [ToppParams.yStar_def]
        have hcx : p.c * p.xStar ≠ 0 := by positivity
        apply mul_left_cancel₀ hcx
        have hstep : p.g₀ - p.g₁ * u 0 - p.c * u 0 * u 1 + u 0 = p.xStar := hx1
        rw [hx0] at hstep
        calc
          p.c * p.xStar * u 1 = p.g₀ - p.g₁ * p.xStar := by linarith
          _ = p.c * p.xStar * ((p.g₀ - p.g₁ * p.xStar) / (p.c * p.xStar)) := by field_simp
      have hy1 : (toppOp p u) 1 = p.yStar := by
        rw [ToppParams.yStar_def]
        have hcx : p.c * p.xStar ≠ 0 := by positivity
        apply mul_left_cancel₀ hcx
        have hstep :
            p.g₀ - p.g₁ * (toppOp p u 0) - p.c * (toppOp p u 0) * (toppOp p u 1) +
              (toppOp p u 0) = p.xStar := hx2
        rw [hx1] at hstep
        calc
          p.c * p.xStar * (toppOp p u 1) = p.g₀ - p.g₁ * p.xStar := by linarith
          _ = p.c * p.xStar * ((p.g₀ - p.g₁ * p.xStar) / (p.c * p.xStar)) := by field_simp
      have hz0 : u 2 = p.zStar := by
        rw [ToppParams.zStar_def]
        have hstep :
            p.s₁ * (u 0) ^ 2 / (p.s₂ + (u 0) ^ 2) * u 2 - p.k * u 1 + u 1 = p.yStar := hy1
        rw [hx0, hy0] at hstep
        have hhterm : p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2) * u 2 = p.k * p.yStar := by
          linarith
        have hnum : p.s₁ * p.xStar ^ 2 ≠ 0 := by positivity
        have hden : p.s₂ + p.xStar ^ 2 ≠ 0 := by positivity
        apply mul_left_cancel₀ hnum
        calc
          p.s₁ * p.xStar ^ 2 * u 2
              = (p.s₁ * p.xStar ^ 2 / (p.s₂ + p.xStar ^ 2) * u 2) * (p.s₂ + p.xStar ^ 2) := by
                field_simp
          _ = (p.k * p.yStar) * (p.s₂ + p.xStar ^ 2) := by rw [hhterm]
          _ = p.s₁ * p.xStar ^ 2 *
                (p.k * p.yStar * (p.s₂ + p.xStar ^ 2) / (p.s₁ * p.xStar ^ 2)) := by
                field_simp
      have hu_eq : u = fixedPt₂ p := state_ext hx0 hy0 hz0
      exact hu_eq ▸ isFixedPt_fixedPt₂ p heq

/-- Under admissible parameters, no point in $\Omega$ has minimal period $m \ge 2$ under $W$. -/
theorem minimalPeriod_ne_of_ge_two (p : ToppParams) (hp : IsAdmissibleParams p)
    {u : Fin 3 → ℝ} (hu : u ∈ invariantBox p) {m : ℕ} (hm : 2 ≤ m) :
    Function.minimalPeriod (toppOp p) u ≠ m := by
  intro hper
  have hper' : Function.IsPeriodicPt (toppOp p) m u := by
    rw [← hper]
    exact Function.isPeriodicPt_minimalPeriod (toppOp p) u
  have hfix : Function.IsFixedPt (toppOp p) u :=
    isFixedPt_of_isPeriodicPt_invariantBox p hp hu hm hper'
  have hone : Function.minimalPeriod (toppOp p) u = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  omega

end Papers.arxiv_2405_00323

end
