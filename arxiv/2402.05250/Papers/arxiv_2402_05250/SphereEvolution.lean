module

/- Source paper attribution (adapted work):
Title: Time-fractional Allen-Cahn equations versus powers of the mean curvature
Authors: Serena Dipierro, Matteo Novaga, Enrico Valdinoci
Source: arXiv:2402.05250v2 (2024-03-28), https://arxiv.org/abs/2402.05250
Copyright: Copyright (c) 2024 Serena Dipierro, Matteo Novaga, Enrico Valdinoci
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2402_05250.StandingWave

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shrinking Sphere Evolution, Finite-Time Extinction, and Inverse Bounds

Formalization of the shrinking spherical radius evolution $\varphi_0(t)$ solving the power-law
mean-curvature ODE $\dot\varphi_0(t) = -C_\alpha / \varphi_0(t)^{1/\alpha}$ with $\varphi_0(0)=1$,
its finite extinction time $T_* = \alpha / ((\alpha + 1) C_\alpha)$, uniqueness on $[0, T)$,
disproofs of the global $(0, +\infty)$ domain claim in the source equation, and the inverse map
$\psi_0 = \varphi_0^{-1}$ together with the first-order tangent lower and quadratic upper bounds
used in the matched-interface fractional integral expansion.

## Main declarations

- `Papers.arxiv_2402_05250.extinctionTime`: finite extinction time
  $T_* = \alpha / ((\alpha + 1) C_\alpha)$, with `extinctionTime_def` and `extinctionTime_pos`.
- `Papers.arxiv_2402_05250.sphereRadius`: shrinking sphere radius $\varphi_0(t)$ with
  `sphereRadius_def`, `sphereRadius_eq_sub_div`, `sphereRadius_zero`,
  `sphereRadius_extinctionTime`, `sphereRadius_pos`, `sphereRadius_lt_one`, `sphereRadius_le_one`,
  `tendsto_sphereRadius_extinctionTime`, `hasDerivAt_sphereRadius`, `deriv_sphereRadius_eq_ode`,
  `contDiffOn_sphereRadius`, `continuousOn_sphereRadius`, `deriv_sphereRadius_neg`,
  `deriv_sphereRadius_le_neg_speed`, `strictAntiOn_sphereRadius`, `sphereRadius_order_chain`,
  `sphereRadius_speed_cancellation`, and `sphereRadius_unique_on`.
- Extinction bounds: `Papers.arxiv_2402_05250.not_exists_global_pos_sphereRadius_solution`,
  `not_exists_differentiable_at_extinctionTime_sphereRadius_solution` (in
  `Papers.arxiv_2402_05250`), and `Papers.arxiv_2402_05250.erratum_phi0_dim2_half`.
- `Papers.arxiv_2402_05250.sphereRadiusInv`: inverse radius-to-time map
  $\psi_0 = \varphi_0^{-1}$ with `sphereRadiusInv_def`, `sphereRadiusInv_sphereRadius`,
  `sphereRadius_sphereRadiusInv`,
  `strictAntiOn_sphereRadiusInv`, `hasDerivAt_sphereRadiusInv`, `sphereRadiusInv_deriv_eq_inv`,
  `sub_sphereRadiusInv_ge_tangent`, and `sub_sphereRadiusInv_sub_tangent_le`.

## Source correspondence

* `main.tex` (`arXiv:2402.05250v2`, 2024-03-28):
  - Radius ODE Eq. (1.5) (lines 148-153): `sphereRadius`, `deriv_sphereRadius_eq_ode`,
    `sphereRadius_unique_on` (formalized on the maximal positivity interval $[0, T_*)$ since
    for $n \ge 2$ and $\alpha \in (0, 1)$ any positive solution extinguishes at
    $T_* = \alpha / ((\alpha + 1) C_\alpha)$ with unbounded negative slope as $t \to T_*^-$,
    recorded in `not_exists_global_pos_sphereRadius_solution`,
    `not_exists_differentiable_at_extinctionTime_sphereRadius_solution`, and
    `erratum_phi0_dim2_half`).
  - Monotonicity chain Eq. (2.4) (lines 209-212): `deriv_sphereRadius_neg`,
    `strictAntiOn_sphereRadius`, `sphereRadius_order_chain`.
  - Inverse time coordinate $\psi_0 = \varphi_0^{-1}$ and Taylor error bounds (lines 256-283):
    `sphereRadiusInv`, `sphereRadiusInv_sphereRadius`, `sphereRadius_sphereRadiusInv`,
    `sphereRadiusInv_deriv_eq_inv`, `sub_sphereRadiusInv_ge_tangent`,
    `sub_sphereRadiusInv_sub_tangent_le`.
  - Leading-order speed cancellation (lines 288-290): `sphereRadius_speed_cancellation`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2402_05250

section SphereEvolution

/-- The finite extinction time $T_* = \frac{\alpha}{(\alpha + 1) C_\alpha}$ for a sphere shrinking
by the power $1/\alpha$ of its mean curvature. -/
noncomputable def extinctionTime (n : ℕ) (α : ℝ) : ℝ :=
  α / ((α + 1) * structuralSpeedConstant n α)

/-- Unfolding identity for `Papers.arxiv_2402_05250.extinctionTime`. -/
lemma extinctionTime_def (n : ℕ) (α : ℝ) :
    extinctionTime n α = α / ((α + 1) * structuralSpeedConstant n α) :=
  rfl

/-- Strict positivity of the extinction time $T_*$ for $n \ge 2$ and $\alpha \in (0, 1)$. -/
lemma extinctionTime_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < extinctionTime n α := by
  rw [extinctionTime_def]
  exact div_pos hα0 (mul_pos (by linarith) (structuralSpeedConstant_pos hn hα1))

/-- The shrinking sphere radius profile
$\varphi_0(t) = \left(1 - \frac{\alpha + 1}{\alpha} C_\alpha t\right)^{\alpha / (\alpha + 1)}$. -/
noncomputable def sphereRadius (n : ℕ) (α t : ℝ) : ℝ :=
  (1 - (α + 1) / α * structuralSpeedConstant n α * t) ^ (α / (α + 1))

/-- Unfolding identity for `Papers.arxiv_2402_05250.sphereRadius`. -/
lemma sphereRadius_def (n : ℕ) (α t : ℝ) :
    sphereRadius n α t =
      (1 - (α + 1) / α * structuralSpeedConstant n α * t) ^ (α / (α + 1)) :=
  rfl

private lemma sphereRadius_base_eq {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (t : ℝ) :
    1 - (α + 1) / α * structuralSpeedConstant n α * t = 1 - t / extinctionTime n α := by
  have hC : structuralSpeedConstant n α ≠ 0 := (structuralSpeedConstant_pos hn hα1).ne'
  have hα_ne : α ≠ 0 := hα0.ne'
  have hα1_ne : α + 1 ≠ 0 := by linarith
  rw [extinctionTime_def]
  field_simp

private lemma sphereRadius_base_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t < extinctionTime n α) :
    0 < 1 - (α + 1) / α * structuralSpeedConstant n α * t := by
  rw [sphereRadius_base_eq hn hα0 hα1 t, sub_pos, div_lt_one (extinctionTime_pos hn hα0 hα1)]
  exact ht

/-- Extinction-time normalization of the shrinking sphere radius:
$\varphi_0(t) = (1 - t / T_*)^{\alpha / (\alpha + 1)}$. -/
lemma sphereRadius_eq_sub_div {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (t : ℝ) :
    sphereRadius n α t = (1 - t / extinctionTime n α) ^ (α / (α + 1)) := by
  rw [sphereRadius_def, sphereRadius_base_eq hn hα0 hα1 t]

/-- Initial radius normalization $\varphi_0(0) = 1$. -/
@[simp, grind =]
lemma sphereRadius_zero (n : ℕ) (α : ℝ) : sphereRadius n α 0 = 1 := by
  rw [sphereRadius_def, mul_zero, sub_zero, Real.one_rpow]

/-- Finite-time extinction at $T_*$: $\varphi_0(T_*) = 0$. -/
lemma sphereRadius_extinctionTime {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sphereRadius n α (extinctionTime n α) = 0 := by
  rw [sphereRadius_eq_sub_div hn hα0 hα1, div_self (extinctionTime_pos hn hα0 hα1).ne',
    sub_self, Real.zero_rpow (div_ne_zero hα0.ne' (by linarith))]

/-- Strict positivity of $\varphi_0(t)$ before the extinction time $T_*$. -/
lemma sphereRadius_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t < extinctionTime n α) :
    0 < sphereRadius n α t := by
  rw [sphereRadius_def]
  exact Real.rpow_pos_of_pos (sphereRadius_base_pos hn hα0 hα1 ht) _

/-- Strict upper bound $\varphi_0(t) < 1$ on $(0, T_*]$. -/
lemma sphereRadius_lt_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ extinctionTime n α) :
    sphereRadius n α t < 1 := by
  rw [sphereRadius_eq_sub_div hn hα0 hα1]
  have hT : 0 < extinctionTime n α := extinctionTime_pos hn hα0 hα1
  refine Real.rpow_lt_one ?_ ?_ (div_pos hα0 (by linarith))
  · rw [sub_nonneg, div_le_one hT]
    exact ht
  · rw [sub_lt_self_iff]
    exact div_pos ht0 hT

/-- Upper bound $\varphi_0(t) \le 1$ on $[0, T_*]$. -/
lemma sphereRadius_le_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ extinctionTime n α) :
    sphereRadius n α t ≤ 1 := by
  rw [sphereRadius_eq_sub_div hn hα0 hα1]
  have hT : 0 < extinctionTime n α := extinctionTime_pos hn hα0 hα1
  refine Real.rpow_le_one ?_ ?_ (div_nonneg hα0.le (by linarith))
  · rw [sub_nonneg, div_le_one hT]
    exact ht
  · rw [sub_le_self_iff]
    exact div_nonneg ht0 hT.le

/-- Continuity of $\varphi_0$ on $(-\infty, T_*]$. -/
lemma continuousOn_sphereRadius {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (sphereRadius n α) (Set.Iic (extinctionTime n α)) := by
  rw [show sphereRadius n α = fun t ↦ (1 - t / extinctionTime n α) ^ (α / (α + 1)) from
    funext (sphereRadius_eq_sub_div hn hα0 hα1)]
  refine (continuous_const.sub (continuous_id.div_const _)).continuousOn.rpow_const ?_
  intro t _
  exact Or.inr (div_nonneg hα0.le (by linarith))

/-- Left-hand extinction limit $\lim_{t \to T_*^-} \varphi_0(t) = 0$. -/
lemma tendsto_sphereRadius_extinctionTime {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    Filter.Tendsto (sphereRadius n α)
      (nhdsWithin (extinctionTime n α) (Set.Iio (extinctionTime n α))) (nhds 0) := by
  have hcont : Filter.Tendsto (sphereRadius n α)
      (nhdsWithin (extinctionTime n α) (Set.Iic (extinctionTime n α)))
      (nhds (sphereRadius n α (extinctionTime n α))) :=
    (continuousOn_sphereRadius hn hα0 hα1).continuousWithinAt (Set.mem_Iic.mpr le_rfl)
  rw [sphereRadius_extinctionTime hn hα0 hα1] at hcont
  exact hcont.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)

/-- Derivative of $\varphi_0$ prior to extinction:
$\dot\varphi_0(t) = -C_\alpha (1 - \frac{\alpha + 1}{\alpha} C_\alpha t)^{-1 / (\alpha + 1)}$. -/
lemma hasDerivAt_sphereRadius {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t < extinctionTime n α) :
    HasDerivAt (sphereRadius n α)
      (-structuralSpeedConstant n α *
        (1 - (α + 1) / α * structuralSpeedConstant n α * t) ^ (-1 / (α + 1))) t := by
  have hbase : HasDerivAt (fun s ↦ 1 - (α + 1) / α * structuralSpeedConstant n α * s)
      (-((α + 1) / α * structuralSpeedConstant n α)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id t).const_mul ((α + 1) / α * structuralSpeedConstant n α)) using 1
    · ext s
      simp
    · ring
  have hrpow := hbase.rpow_const (p := α / (α + 1))
    (Or.inl (sphereRadius_base_pos hn hα0 hα1 ht).ne')
  convert hrpow using 1
  · ext s
    exact sphereRadius_def n α s
  · have hα_ne : α ≠ 0 := hα0.ne'
    have hα1_ne : α + 1 ≠ 0 := by linarith
    have hexp : α / (α + 1) - 1 = -1 / (α + 1) := by
      field_simp
      ring
    rw [hexp]
    field_simp

/-- The shrinking sphere radius $\varphi_0$ satisfies the power-law mean-curvature ODE
$\dot\varphi_0(t) = -C_\alpha / \varphi_0(t)^{1 / \alpha}$ for $t < T_*$. -/
lemma deriv_sphereRadius_eq_ode {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t < extinctionTime n α) :
    deriv (sphereRadius n α) t =
      -structuralSpeedConstant n α / sphereRadius n α t ^ (1 / α) := by
  rw [(hasDerivAt_sphereRadius hn hα0 hα1 ht).deriv, sphereRadius_def]
  have hnonneg : 0 ≤ 1 - (α + 1) / α * structuralSpeedConstant n α * t :=
    (sphereRadius_base_pos hn hα0 hα1 ht).le
  have hmul : α / (α + 1) * (1 / α) = 1 / (α + 1) := by
    field_simp [hα0.ne']
  rw [← Real.rpow_mul hnonneg, hmul, neg_div, Real.rpow_neg hnonneg]
  ring

/-- Smoothness of $\varphi_0$ on $(-\infty, T_*)$ of arbitrary order $m$. -/
lemma contDiffOn_sphereRadius {m : WithTop ℕ∞} {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ContDiffOn ℝ m (sphereRadius n α) (Set.Iio (extinctionTime n α)) := by
  rw [show sphereRadius n α = fun t ↦
      (1 - (α + 1) / α * structuralSpeedConstant n α * t) ^ (α / (α + 1)) from
    funext (sphereRadius_def n α)]
  refine (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn.rpow_const_of_ne ?_
  intro t ht
  exact (sphereRadius_base_pos hn hα0 hα1 (Set.mem_Iio.mp ht)).ne'

/-- Strict negativity of $\dot\varphi_0(t)$ prior to extinction. -/
lemma deriv_sphereRadius_neg {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t < extinctionTime n α) :
    deriv (sphereRadius n α) t < 0 := by
  rw [deriv_sphereRadius_eq_ode hn hα0 hα1 ht]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (structuralSpeedConstant_pos hn hα1))
    (Real.rpow_pos_of_pos (sphereRadius_pos hn hα0 hα1 ht) _)

/-- Speed lower bound $\dot\varphi_0(t) \le -C_\alpha$ on $[0, T_*)$. -/
lemma deriv_sphereRadius_le_neg_speed {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) :
    deriv (sphereRadius n α) t ≤ -structuralSpeedConstant n α := by
  rw [deriv_sphereRadius_eq_ode hn hα0 hα1 ht, neg_div, neg_le_neg_iff]
  have hr_pos : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht
  have hr_le : sphereRadius n α t ≤ 1 := sphereRadius_le_one hn hα0 hα1 ht0 ht.le
  have hpow_pos : 0 < sphereRadius n α t ^ (1 / α) := Real.rpow_pos_of_pos hr_pos _
  have hpow_le : sphereRadius n α t ^ (1 / α) ≤ 1 :=
    Real.rpow_le_one hr_pos.le hr_le (div_nonneg zero_le_one hα0.le)
  have hC : 0 < structuralSpeedConstant n α := structuralSpeedConstant_pos hn hα1
  rw [le_div_iff₀ hpow_pos]
  exact mul_le_of_le_one_right hC.le hpow_le

/-- Strict monotonicity of the shrinking sphere radius: $\varphi_0$ is strictly decreasing on
$(-\infty, T_*]$. -/
lemma strictAntiOn_sphereRadius {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (sphereRadius n α) (Set.Iic (extinctionTime n α)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [sphereRadius_eq_sub_div hn hα0 hα1 t₁, sphereRadius_eq_sub_div hn hα0 hα1 t₂]
  have hT : 0 < extinctionTime n α := extinctionTime_pos hn hα0 hα1
  refine Real.rpow_lt_rpow ?_ ?_ (div_pos hα0 (by linarith))
  · rw [sub_nonneg, div_le_one hT]
    exact Set.mem_Iic.mp ht₂
  · rw [sub_lt_sub_iff_left]
    exact div_lt_div_of_pos_right hlt hT

/-- Ordering chain $1 = \varphi_0(0) > \varphi_0(\tau) > \varphi_0(t) > 0$ for
$0 < \tau < t < T_*$. -/
lemma sphereRadius_order_chain {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {τ t : ℝ} (hτ0 : 0 < τ) (hτt : τ < t) (ht : t < extinctionTime n α) :
    1 = sphereRadius n α 0 ∧
      sphereRadius n α τ < sphereRadius n α 0 ∧
      sphereRadius n α t < sphereRadius n α τ ∧
      0 < sphereRadius n α t := by
  have hanti := strictAntiOn_sphereRadius hn hα0 hα1
  have hT : 0 < extinctionTime n α := extinctionTime_pos hn hα0 hα1
  refine ⟨(sphereRadius_zero n α).symm, ?_, ?_, sphereRadius_pos hn hα0 hα1 ht⟩
  · exact hanti (Set.mem_Iic.mpr hT.le) (Set.mem_Iic.mpr (hτt.trans ht).le) hτ0
  · exact hanti (Set.mem_Iic.mpr (hτt.trans ht).le) (Set.mem_Iic.mpr ht.le) hτt

/-- Leading-order speed cancellation on the moving sphere $r = \varphi_0(t)$:
$c_\alpha |\dot\varphi_0(t)|^\alpha = \frac{(n - 1) \gamma'(0)}{\varphi_0(t)}$ for $t < T_*$. -/
lemma sphereRadius_speed_cancellation {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht : t < extinctionTime n α) :
    structuralConstantC α * |deriv (sphereRadius n α) t| ^ α =
      ((n : ℝ) - 1) * deriv standingWave 0 / sphereRadius n α t := by
  have hderiv := deriv_sphereRadius_eq_ode hn hα0 hα1 ht
  have hC : 0 < structuralSpeedConstant n α := structuralSpeedConstant_pos hn hα1
  have hr : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht
  have hpow : 0 < sphereRadius n α t ^ (1 / α) := Real.rpow_pos_of_pos hr _
  have habs : |deriv (sphereRadius n α) t| =
      structuralSpeedConstant n α / sphereRadius n α t ^ (1 / α) := by
    rw [hderiv, neg_div, abs_neg, abs_of_pos (div_pos hC hpow)]
  rw [habs, Real.div_rpow hC.le hpow.le, ← Real.rpow_mul hr.le,
    one_div_mul_cancel hα0.ne', Real.rpow_one,
    structuralSpeedConstant_rpow_alpha (le_trans (by decide) hn) hα0 hα1]
  have hc : structuralConstantC α ≠ 0 := (structuralConstantC_pos hα1).ne'
  field_simp

private lemma rpow_solution_eq_linear {n : ℕ} {α T : ℝ} (hα0 : 0 < α) {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 1) (hcont : ContinuousWithinAt φ (Set.Ici 0) 0)
    (hode : ∀ s ∈ Set.Ioo 0 T,
      0 < φ s ∧ HasDerivAt φ (-structuralSpeedConstant n α / φ s ^ (1 / α)) s)
    {t : ℝ} (ht0 : 0 < t) (htT : t < T) :
    φ t ^ ((α + 1) / α) = 1 - (α + 1) / α * structuralSpeedConstant n α * t := by
  let q : ℝ := (α + 1) / α
  let C : ℝ := structuralSpeedConstant n α
  let g : ℝ → ℝ := fun s ↦ φ s ^ q - (1 - q * C * s)
  have hq_pos : 0 < q := div_pos (by linarith) hα0
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [hφ0, Real.one_rpow, mul_zero, sub_zero, sub_self]
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    intro s hs
    rcases eq_or_lt_of_le (Set.mem_Icc.mp hs).1 with rfl | hs0
    · have hpow_cont : ContinuousWithinAt (fun x ↦ φ x ^ q) (Set.Ici 0) 0 :=
        hcont.rpow_const (Or.inr hq_pos.le)
      have haff_cont : ContinuousWithinAt (fun x ↦ 1 - q * C * x) (Set.Ici 0) 0 :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt
      exact (hpow_cont.sub haff_cont).mono Set.Icc_subset_Ici_self
    · have hs_mem : s ∈ Set.Ioo 0 T := ⟨hs0, (Set.mem_Icc.mp hs).2.trans_lt htT⟩
      have hderiv_s := (hode s hs_mem).2
      have hpow_cont : ContinuousAt (fun x ↦ φ x ^ q) s :=
        hderiv_s.continuousAt.rpow_const (Or.inl (hode s hs_mem).1.ne')
      have haff_cont : ContinuousAt (fun x ↦ 1 - q * C * x) s :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
      exact (hpow_cont.sub haff_cont).continuousWithinAt
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g 0 s := by
    intro s hs
    have hs_mem : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans htT⟩
    have hφs_pos : 0 < φ s := (hode s hs_mem).1
    have hφs_deriv := (hode s hs_mem).2
    have hpow_deriv := hφs_deriv.rpow_const (p := q) (Or.inl hφs_pos.ne')
    have haff_deriv : HasDerivAt (fun x ↦ 1 - q * C * x) (-(q * C)) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul (q * C)) using 1
      · ext x
        simp
      · ring
    have hq_sub : q - 1 = 1 / α := by
      dsimp [q]
      field_simp [hα0.ne']
      ring
    have hpow_s_pos : 0 < φ s ^ (1 / α) := Real.rpow_pos_of_pos hφs_pos _
    have hval : (-C / φ s ^ (1 / α)) * q * φ s ^ (q - 1) - -(q * C) = 0 := by
      rw [hq_sub]
      field_simp [hpow_s_pos.ne']
      ring
    convert hpow_deriv.sub haff_deriv using 1
    exact hval.symm
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht0 hg_cont hg_deriv
  have hgt : g t = 0 := by
    have hsub : (g t - g 0) / (t - 0) = 0 := hc.symm
    rw [hg0, sub_zero, sub_zero, div_eq_zero_iff] at hsub
    rcases hsub with h | h
    · exact h
    · exact absurd h ht0.ne'
  dsimp [g, q, C] at hgt
  linarith

/-- Uniqueness of positive solutions to the shrinking-sphere ODE $\dot\varphi = -C_\alpha /
\varphi^{1/\alpha}$ with $\varphi(0) = 1$ on $[0, T)$ for any $T \le T_*$. -/
lemma sphereRadius_unique_on {n : ℕ} (hn : 2 ≤ n) {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : T ≤ extinctionTime n α) {φ : ℝ → ℝ} (hφ0 : φ 0 = 1)
    (hcont : ContinuousWithinAt φ (Set.Ici 0) 0)
    (hode : ∀ t ∈ Set.Ioo 0 T,
      0 < φ t ∧ HasDerivAt φ (-structuralSpeedConstant n α / φ t ^ (1 / α)) t) :
    ∀ t ∈ Set.Ico 0 T, φ t = sphereRadius n α t := by
  intro t ht
  rcases eq_or_lt_of_le (Set.mem_Ico.mp ht).1 with rfl | ht0
  · rw [hφ0, sphereRadius_zero]
  · have htT : t < T := (Set.mem_Ico.mp ht).2
    have ht_ext : t < extinctionTime n α := htT.trans_le hT
    have hpow := rpow_solution_eq_linear hα0 hφ0 hcont hode ht0 htT
    have hbase_pos : 0 < 1 - (α + 1) / α * structuralSpeedConstant n α * t :=
      sphereRadius_base_pos hn hα0 hα1 ht_ext
    have hφ_pos : 0 < φ t := (hode t ⟨ht0, htT⟩).1
    have hmul : (α + 1) / α * (α / (α + 1)) = 1 := by
      field_simp [hα0.ne', (by linarith : α + 1 ≠ 0)]
    have hmul_sym : α / (α + 1) * ((α + 1) / α) = 1 := by
      field_simp [hα0.ne', (by linarith : α + 1 ≠ 0)]
    have hφ_eq_base : (φ t) ^ ((α + 1) / α) =
        (sphereRadius n α t) ^ ((α + 1) / α) := by
      rw [hpow, sphereRadius_def, ← Real.rpow_mul hbase_pos.le, hmul_sym, Real.rpow_one]
    have hr_pos : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht_ext
    calc φ t
      _ = (φ t ^ ((α + 1) / α)) ^ (α / (α + 1)) := by
        rw [← Real.rpow_mul hφ_pos.le, hmul, Real.rpow_one]
      _ = (sphereRadius n α t ^ ((α + 1) / α)) ^ (α / (α + 1)) := by
        rw [hφ_eq_base]
      _ = sphereRadius n α t := by
        rw [← Real.rpow_mul hr_pos.le, hmul, Real.rpow_one]

end SphereEvolution

section ExtinctionErratum

/-- No strictly positive global solution on $(0, +\infty)$ exists for the shrinking-sphere
mean-curvature ODE with $\varphi(0) = 1$ when $n \ge 2$ and $\alpha \in (0, 1)$. -/
theorem not_exists_global_pos_sphereRadius_solution {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ∃ φ : ℝ → ℝ, φ 0 = 1 ∧ ContinuousWithinAt φ (Set.Ici 0) 0 ∧
      ∀ t > 0, 0 < φ t ∧ HasDerivAt φ (-structuralSpeedConstant n α / φ t ^ (1 / α)) t := by
  rintro ⟨φ, hφ0, hcont, hode⟩
  have hT : 0 < extinctionTime n α := extinctionTime_pos hn hα0 hα1
  have hpow := rpow_solution_eq_linear hα0 (T := extinctionTime n α + 1) hφ0 hcont
    (fun s hs ↦ hode s hs.1) hT (lt_add_one _)
  have hzero : 1 - (α + 1) / α * structuralSpeedConstant n α * extinctionTime n α = 0 := by
    rw [sphereRadius_base_eq hn hα0 hα1, div_self hT.ne', sub_self]
  rw [hzero] at hpow
  have hpos : 0 < φ (extinctionTime n α) ^ ((α + 1) / α) :=
    Real.rpow_pos_of_pos (hode (extinctionTime n α) hT).1 _
  linarith

/-- Any solution on $(0, T_*)$ agreeing continuously up to $T_*$ cannot be differentiable at
the extinction time $T_*$. -/
theorem not_exists_differentiable_at_extinctionTime_sphereRadius_solution {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ∃ φ : ℝ → ℝ, φ 0 = 1 ∧ ContinuousWithinAt φ (Set.Ici 0) 0 ∧
      ContinuousWithinAt φ (Set.Iic (extinctionTime n α)) (extinctionTime n α) ∧
      (∀ t ∈ Set.Ioo 0 (extinctionTime n α),
        0 < φ t ∧ HasDerivAt φ (-structuralSpeedConstant n α / φ t ^ (1 / α)) t) ∧
      DifferentiableAt ℝ φ (extinctionTime n α) := by
  rintro ⟨φ, hφ0, hcont0, hcontT, hode, hdiff⟩
  let T : ℝ := extinctionTime n α
  have hT : 0 < T := extinctionTime_pos hn hα0 hα1
  have huniq : ∀ t ∈ Set.Ico 0 T, φ t = sphereRadius n α t :=
    sphereRadius_unique_on hn hα0 hα1 le_rfl hφ0 hcont0 hode
  have hmem : Set.Ioo 0 T ∈ nhdsWithin T (Set.Iio T) := by
    have hopen : Set.Ioi (0 : ℝ) ∈ nhds T := isOpen_Ioi.mem_nhds hT
    have hinter : Set.Iio T ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 T := by
      ext s
      simp [Set.mem_Ioo, and_comm]
    rw [← hinter]
    exact inter_mem_nhdsWithin _ hopen
  have hlim_phi : Filter.Tendsto φ (nhdsWithin T (Set.Iio T)) (nhds (φ T)) :=
    hcontT.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  have hlim_rad : Filter.Tendsto φ (nhdsWithin T (Set.Iio T)) (nhds 0) := by
    refine (tendsto_sphereRadius_extinctionTime hn hα0 hα1).congr' ?_
    filter_upwards [hmem] with t ht
    exact (huniq t ⟨ht.1.le, ht.2⟩).symm
  have hφT : φ T = 0 := tendsto_nhds_unique hlim_phi hlim_rad
  have hslope : Filter.Tendsto (fun t ↦ (φ t - φ T) / (t - T))
      (nhdsWithin T (Set.Iio T)) (nhds (deriv φ T)) := by
    have hs : Filter.Tendsto (slope φ T) (nhdsWithin T {T}ᶜ) (nhds (deriv φ T)) :=
      hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
    have hmono : nhdsWithin T (Set.Iio T) ≤ nhdsWithin T {T}ᶜ :=
      nhdsWithin_mono T fun t ht ↦ ne_of_lt (Set.mem_Iio.mp ht)
    refine (hs.mono_left hmono).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
    simp [slope, div_eq_inv_mul]
  have hexp_pos : 0 < 1 / (α + 1) := div_pos one_pos (by linarith)
  have hrpow_tend : Filter.Tendsto (fun t ↦ (T - t) ^ (1 / (α + 1)))
      (nhdsWithin T (Set.Iio T)) (nhds 0) := by
    have hcw : Filter.Tendsto (fun t ↦ T - t) (nhdsWithin T (Set.Iio T)) (nhds (T - T)) :=
      (continuous_const.sub continuous_id).continuousWithinAt
    rw [sub_self] at hcw
    have hrpow_zero : (0 : ℝ) ^ (1 / (α + 1)) = 0 := Real.zero_rpow hexp_pos.ne'
    have hcont_rpow : Filter.Tendsto (fun u : ℝ ↦ u ^ (1 / (α + 1))) (nhds 0) (nhds 0) := by
      have hca : ContinuousAt (fun u : ℝ ↦ u ^ (1 / (α + 1))) 0 :=
        continuousAt_id.rpow_const (Or.inr hexp_pos.le)
      have htend : Filter.Tendsto (fun u : ℝ ↦ u ^ (1 / (α + 1))) (nhds 0)
          (nhds ((0 : ℝ) ^ (1 / (α + 1)))) := hca.tendsto
      rwa [hrpow_zero] at htend
    exact hcont_rpow.comp hcw
  have hprod_zero : Filter.Tendsto
      (fun t ↦ -((φ t - φ T) / (t - T)) * (T - t) ^ (1 / (α + 1)))
      (nhdsWithin T (Set.Iio T)) (nhds 0) := by
    simpa using (hslope.neg.mul hrpow_tend)
  have hprod_const : Filter.Tendsto
      (fun t ↦ -((φ t - φ T) / (t - T)) * (T - t) ^ (1 / (α + 1)))
      (nhdsWithin T (Set.Iio T)) (nhds (T ^ (-(α / (α + 1))))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with t ht
    have ht_lt : t < T := ht.2
    have hsub_pos : 0 < T - t := sub_pos.mpr ht_lt
    have hdiv_eq : 1 - t / T = (T - t) / T := by
      field_simp [hT.ne']
    have hrad : φ t = (T - t) ^ (α / (α + 1)) * T ^ (-(α / (α + 1))) := by
      rw [huniq t ⟨ht.1.le, ht_lt⟩, sphereRadius_eq_sub_div hn hα0 hα1, hdiv_eq,
        Real.div_rpow hsub_pos.le hT.le, div_eq_mul_inv, Real.rpow_neg hT.le]
    have hslope_eq : -((φ t - φ T) / (t - T)) = φ t / (T - t) := by
      have hne : t - T ≠ 0 := sub_ne_zero.mpr ht_lt.ne
      rw [hφT, sub_zero]
      field_simp [hne, hsub_pos.ne']
      ring
    have hexp_sum : α / (α + 1) - 1 + 1 / (α + 1) = 0 := by
      field_simp [(by linarith : α + 1 ≠ 0)]
      ring
    rw [hslope_eq, hrad, mul_div_right_comm, ← Real.rpow_sub_one hsub_pos.ne',
      mul_right_comm, ← Real.rpow_add hsub_pos, hexp_sum, Real.rpow_zero, one_mul]
  have hzero_eq : (0 : ℝ) = T ^ (-(α / (α + 1))) :=
    tendsto_nhds_unique hprod_zero hprod_const
  have hpos_const : 0 < T ^ (-(α / (α + 1))) := Real.rpow_pos_of_pos hT _
  linarith

/-- Explicit dimension $n = 2$, order $\alpha = 1 / 2$ instance demonstrating finite-time
extinction of the shrinking-sphere ODE. -/
theorem erratum_phi0_dim2_half :
    ¬ ∃ φ : ℝ → ℝ, φ 0 = 1 ∧ ContinuousWithinAt φ (Set.Ici 0) 0 ∧
      ∀ t > 0, 0 < φ t ∧
        HasDerivAt φ (-structuralSpeedConstant 2 (1 / 2) / φ t ^ (1 / (1 / 2 : ℝ))) t :=
  not_exists_global_pos_sphereRadius_solution (n := 2) le_rfl (by norm_num) (by norm_num)

end ExtinctionErratum

section SphereRadiusInverse

/-- The inverse shrinking-sphere coordinate map
$\psi_0(y) = T_* \left(1 - y^{(\alpha + 1) / \alpha}\right)$. -/
noncomputable def sphereRadiusInv (n : ℕ) (α y : ℝ) : ℝ :=
  extinctionTime n α * (1 - y ^ ((α + 1) / α))

/-- Unfolding identity for `Papers.arxiv_2402_05250.sphereRadiusInv`. -/
lemma sphereRadiusInv_def (n : ℕ) (α y : ℝ) :
    sphereRadiusInv n α y = extinctionTime n α * (1 - y ^ ((α + 1) / α)) :=
  rfl

private lemma sphereRadiusInv_sphereRadius_of_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht : t ≤ extinctionTime n α) :
    sphereRadiusInv n α (sphereRadius n α t) = t := by
  have hT : 0 < extinctionTime n α := extinctionTime_pos hn hα0 hα1
  have hnonneg : 0 ≤ 1 - t / extinctionTime n α := by
    rw [sub_nonneg, div_le_one hT]
    exact ht
  have hmul : α / (α + 1) * ((α + 1) / α) = 1 := by
    field_simp [hα0.ne', (by linarith : α + 1 ≠ 0)]
  rw [sphereRadiusInv_def, sphereRadius_eq_sub_div hn hα0 hα1, ← Real.rpow_mul hnonneg,
    hmul, Real.rpow_one]
  field_simp [hT.ne']
  ring

/-- Right-inverse property $\varphi_0(\psi_0(y)) = y$ on $[0, 1]$. -/
lemma sphereRadius_sphereRadiusInv {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    sphereRadius n α (sphereRadiusInv n α y) = y := by
  have hT : 0 < extinctionTime n α := extinctionTime_pos hn hα0 hα1
  have hcont : ContinuousOn (sphereRadius n α) (Set.Icc 0 (extinctionTime n α)) :=
    (continuousOn_sphereRadius hn hα0 hα1).mono Set.Icc_subset_Iic_self
  have hivt := intermediate_value_Icc' hT.le hcont
  rw [sphereRadius_extinctionTime hn hα0 hα1, sphereRadius_zero] at hivt
  obtain ⟨t, ht_mem, ht_eq⟩ := hivt ⟨hy0, hy1⟩
  have hinv : sphereRadiusInv n α y = t := by
    rw [← ht_eq]
    exact sphereRadiusInv_sphereRadius_of_le hn hα0 hα1 (Set.mem_Icc.mp ht_mem).2
  rw [hinv, ht_eq]

/-- Left-inverse property $\psi_0(\varphi_0(t)) = t$ on $[0, T_*]$. -/
lemma sphereRadiusInv_sphereRadius {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ extinctionTime n α) :
    sphereRadiusInv n α (sphereRadius n α t) = t := by
  have hy0 : 0 ≤ sphereRadius n α t := by
    rw [sphereRadius_eq_sub_div hn hα0 hα1]
    exact Real.rpow_nonneg
      (sub_nonneg.mpr ((div_le_one (extinctionTime_pos hn hα0 hα1)).mpr ht)) _
  have hy1 : sphereRadius n α t ≤ 1 := sphereRadius_le_one hn hα0 hα1 ht0 ht
  have hphi_u : sphereRadius n α (sphereRadiusInv n α (sphereRadius n α t)) =
      sphereRadius n α t :=
    sphereRadius_sphereRadiusInv hn hα0 hα1 hy0 hy1
  have hu_le : sphereRadiusInv n α (sphereRadius n α t) ≤ extinctionTime n α := by
    rw [sphereRadiusInv_def]
    have hpow_nonneg : 0 ≤ sphereRadius n α t ^ ((α + 1) / α) :=
      Real.rpow_nonneg hy0 _
    nlinarith [extinctionTime_pos hn hα0 hα1]
  exact (strictAntiOn_sphereRadius hn hα0 hα1).injOn
    (Set.mem_Iic.mpr hu_le) (Set.mem_Iic.mpr ht) hphi_u

/-- Strict monotonicity of the inverse map: $\psi_0$ is strictly decreasing on $[0, \infty)$. -/
lemma strictAntiOn_sphereRadiusInv {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    StrictAntiOn (sphereRadiusInv n α) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ _ hlt
  rw [sphereRadiusInv_def, sphereRadiusInv_def]
  have hT : 0 < extinctionTime n α := extinctionTime_pos hn hα0 hα1
  have hpow : y₁ ^ ((α + 1) / α) < y₂ ^ ((α + 1) / α) :=
    Real.rpow_lt_rpow (Set.mem_Ici.mp hy₁) hlt (div_pos (by linarith) hα0)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hpow 1) hT

/-- Derivative of the inverse map: $\dot\psi_0(y) = -y^{1 / \alpha} / C_\alpha$ for
$y > 0$. -/
lemma hasDerivAt_sphereRadiusInv {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (sphereRadiusInv n α) (-(y ^ (1 / α)) / structuralSpeedConstant n α) y := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ ((α + 1) / α))
      (1 * ((α + 1) / α) * y ^ ((α + 1) / α - 1)) y :=
    (hasDerivAt_id y).rpow_const (Or.inl hy.ne')
  have hsub : HasDerivAt (fun x : ℝ ↦ extinctionTime n α * (1 - x ^ ((α + 1) / α)))
      (extinctionTime n α * (0 - 1 * ((α + 1) / α) * y ^ ((α + 1) / α - 1))) y :=
    ((hasDerivAt_const y (1 : ℝ)).sub hpow).const_mul (extinctionTime n α)
  convert hsub using 1
  · ext x
    simp [sphereRadiusInv_def]
  · have hexp : (α + 1) / α - 1 = 1 / α := by
      field_simp [hα0.ne']
      ring
    have hC : structuralSpeedConstant n α ≠ 0 := (structuralSpeedConstant_pos hn hα1).ne'
    have hα_ne : α ≠ 0 := hα0.ne'
    have hα1_ne : α + 1 ≠ 0 := by linarith
    rw [hexp, extinctionTime_def]
    field_simp
    ring

/-- Inverse derivative rule $\dot\psi_0(\varphi_0(t)) = (\dot\varphi_0(t))^{-1}$ for
$t < T_*$. -/
lemma sphereRadiusInv_deriv_eq_inv {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t < extinctionTime n α) :
    deriv (sphereRadiusInv n α) (sphereRadius n α t) = (deriv (sphereRadius n α) t)⁻¹ := by
  have hr_pos : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht
  rw [(hasDerivAt_sphereRadiusInv hn hα0 hα1 hr_pos).deriv,
    deriv_sphereRadius_eq_ode hn hα0 hα1 ht, neg_div, neg_div, inv_neg, inv_div]

private lemma sphereRadius_inv_abs_deriv_eq {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht : t < extinctionTime n α) :
    (1 : ℝ) / |deriv (sphereRadius n α) t| =
      sphereRadius n α t ^ (1 / α) / structuralSpeedConstant n α := by
  have hderiv := deriv_sphereRadius_eq_ode hn hα0 hα1 ht
  have hC : 0 < structuralSpeedConstant n α := structuralSpeedConstant_pos hn hα1
  have hr : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht
  have hpow : 0 < sphereRadius n α t ^ (1 / α) := Real.rpow_pos_of_pos hr _
  rw [hderiv, neg_div, abs_neg, abs_of_pos (div_pos hC hpow), one_div_div]

private lemma sphereRadiusInv_sub_mvt {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t h : ℝ} (ht : t < extinctionTime n α) (hh : 0 < h) :
    ∃ ξ ∈ Set.Ioo (sphereRadius n α t) (sphereRadius n α t + h),
      sphereRadiusInv n α (sphereRadius n α t) -
          sphereRadiusInv n α (sphereRadius n α t + h) =
        h * (ξ ^ (1 / α)) / structuralSpeedConstant n α := by
  let y₀ := sphereRadius n α t
  have hy₀_pos : 0 < y₀ := sphereRadius_pos hn hα0 hα1 ht
  have hlt : y₀ < y₀ + h := lt_add_of_pos_right y₀ hh
  have hcont : ContinuousOn (sphereRadiusInv n α) (Set.Icc y₀ (y₀ + h)) := by
    intro y hy
    have hy_pos : 0 < y := hy₀_pos.trans_le (Set.mem_Icc.mp hy).1
    exact (hasDerivAt_sphereRadiusInv hn hα0 hα1 hy_pos).continuousAt.continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo y₀ (y₀ + h),
      HasDerivAt (sphereRadiusInv n α) (-(y ^ (1 / α)) / structuralSpeedConstant n α) y := by
    intro y hy
    exact hasDerivAt_sphereRadiusInv hn hα0 hα1 (hy₀_pos.trans (Set.mem_Ioo.mp hy).1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (sphereRadiusInv n α)
    (fun y ↦ -(y ^ (1 / α)) / structuralSpeedConstant n α) hlt hcont hderiv
  refine ⟨ξ, hξ, ?_⟩
  have hden : y₀ + h - y₀ = h := by ring
  rw [hden] at hslope
  have hneg : (sphereRadiusInv n α y₀ - sphereRadiusInv n α (y₀ + h)) / h =
      ξ ^ (1 / α) / structuralSpeedConstant n α := by
    calc (sphereRadiusInv n α y₀ - sphereRadiusInv n α (y₀ + h)) / h
      _ = -((sphereRadiusInv n α (y₀ + h) - sphereRadiusInv n α y₀) / h) := by ring
      _ = -(-(ξ ^ (1 / α)) / structuralSpeedConstant n α) := by rw [← hslope]
      _ = ξ ^ (1 / α) / structuralSpeedConstant n α := by ring
  calc sphereRadiusInv n α y₀ - sphereRadiusInv n α (y₀ + h)
    _ = ((sphereRadiusInv n α y₀ - sphereRadiusInv n α (y₀ + h)) / h) * h := by
      field_simp [hh.ne']
    _ = (ξ ^ (1 / α) / structuralSpeedConstant n α) * h := by rw [hneg]
    _ = h * (ξ ^ (1 / α)) / structuralSpeedConstant n α := by ring

/-- First-order concavity lower bound on the shifted inverse time:
$h / |\dot\varphi_0(t)| \le t - \psi_0(\varphi_0(t) + h)$ for $t < T_*$ and $h \ge 0$. -/
lemma sub_sphereRadiusInv_ge_tangent {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht : t < extinctionTime n α) {h : ℝ} (hh : 0 ≤ h) :
    h / |deriv (sphereRadius n α) t| ≤
      t - sphereRadiusInv n α (sphereRadius n α t + h) := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rw [zero_div, add_zero, sphereRadiusInv_sphereRadius_of_le hn hα0 hα1 ht.le, sub_self]
  · obtain ⟨ξ, hξ, hmvt⟩ := sphereRadiusInv_sub_mvt hn hα0 hα1 ht hh_pos
    have hy₀_pos : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht
    have hrpow_le : sphereRadius n α t ^ (1 / α) ≤ ξ ^ (1 / α) :=
      Real.rpow_le_rpow hy₀_pos.le (Set.mem_Ioo.mp hξ).1.le (div_nonneg zero_le_one hα0.le)
    have hC : 0 < structuralSpeedConstant n α := structuralSpeedConstant_pos hn hα1
    have htan : h / |deriv (sphereRadius n α) t| =
        h * sphereRadius n α t ^ (1 / α) / structuralSpeedConstant n α := by
      rw [div_eq_mul_one_div, sphereRadius_inv_abs_deriv_eq hn hα0 hα1 ht, mul_div_assoc']
    have hsub_eq : t - sphereRadiusInv n α (sphereRadius n α t + h) =
        h * (ξ ^ (1 / α)) / structuralSpeedConstant n α := by
      calc t - sphereRadiusInv n α (sphereRadius n α t + h)
        _ = sphereRadiusInv n α (sphereRadius n α t) -
              sphereRadiusInv n α (sphereRadius n α t + h) := by
          rw [sphereRadiusInv_sphereRadius_of_le hn hα0 hα1 ht.le]
        _ = h * (ξ ^ (1 / α)) / structuralSpeedConstant n α := hmvt
    rw [htan, hsub_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hh_pos.le) hC.le

/-- Quantitative quadratic remainder bound on the inverse time linearization: for $0 \le t < T_*$
and $\delta > 0$, there is $M \ge 0$ such that
$0 \le (t - \psi_0(\varphi_0(t) + h)) - h / |\dot\varphi_0(t)| \le M h^2$ for all
$h \in [0, \delta]$. -/
lemma sub_sphereRadiusInv_sub_tangent_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ M ≥ 0, ∀ h ∈ Set.Icc (0 : ℝ) δ,
      0 ≤ (t - sphereRadiusInv n α (sphereRadius n α t + h)) -
          h / |deriv (sphereRadius n α) t| ∧
        (t - sphereRadiusInv n α (sphereRadius n α t + h)) -
          h / |deriv (sphereRadius n α) t| ≤ M * h ^ 2 := by
  let y₀ := sphereRadius n α t
  have hy₀_pos : 0 < y₀ := sphereRadius_pos hn hα0 hα1 ht
  have hC : 0 < structuralSpeedConstant n α := structuralSpeedConstant_pos hn hα1
  let M : ℝ := (1 / α) * (y₀ + δ) ^ (1 / α - 1) / structuralSpeedConstant n α
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, fun h hh ↦ ?_⟩
  refine ⟨sub_nonneg.mpr (sub_sphereRadiusInv_ge_tangent hn hα0 hα1 ht hh.1), ?_⟩
  rcases eq_or_lt_of_le hh.1 with rfl | hh_pos
  · rw [add_zero, sphereRadiusInv_sphereRadius hn hα0 hα1 ht0 ht.le, sub_self, zero_div,
      sub_zero, sq, mul_zero, mul_zero]
  · obtain ⟨ξ, hξ, hmvt⟩ := sphereRadiusInv_sub_mvt hn hα0 hα1 ht hh_pos
    have hy₀_ξ : y₀ < ξ := (Set.mem_Ioo.mp hξ).1
    have hcont_pow : ContinuousOn (fun y : ℝ ↦ y ^ (1 / α)) (Set.Icc y₀ ξ) := by
      refine continuousOn_id.rpow_const fun y hy ↦ Or.inl ?_
      exact (hy₀_pos.trans_le (Set.mem_Icc.mp hy).1).ne'
    have hderiv_pow : ∀ y ∈ Set.Ioo y₀ ξ,
        HasDerivAt (fun x : ℝ ↦ x ^ (1 / α)) (1 * (1 / α) * y ^ (1 / α - 1)) y := by
      intro y hy
      exact (hasDerivAt_id y).rpow_const (Or.inl (hy₀_pos.trans (Set.mem_Ioo.mp hy).1).ne')
    obtain ⟨ζ, hζ, hslope_pow⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ (1 / α))
      (fun y ↦ 1 * (1 / α) * y ^ (1 / α - 1)) hy₀_ξ hcont_pow hderiv_pow
    have hζ_pos : 0 < ζ := hy₀_pos.trans (Set.mem_Ioo.mp hζ).1
    have hζ_le : ζ ≤ y₀ + δ := by
      have h1 : ζ < ξ := (Set.mem_Ioo.mp hζ).2
      have h2 : ξ < y₀ + h := (Set.mem_Ioo.mp hξ).2
      linarith [hh.2]
    have hexp_nonneg : 0 ≤ 1 / α - 1 := by
      have h1_lt : 1 < 1 / α := one_lt_one_div hα0 hα1
      linarith
    have hpow_le : ζ ^ (1 / α - 1) ≤ (y₀ + δ) ^ (1 / α - 1) :=
      Real.rpow_le_rpow hζ_pos.le hζ_le hexp_nonneg
    have hdiff_pow : ξ ^ (1 / α) - y₀ ^ (1 / α) =
        (1 / α) * ζ ^ (1 / α - 1) * (ξ - y₀) := by
      have hne : ξ - y₀ ≠ 0 := sub_ne_zero.mpr hy₀_ξ.ne'
      calc ξ ^ (1 / α) - y₀ ^ (1 / α)
        _ = ((ξ ^ (1 / α) - y₀ ^ (1 / α)) / (ξ - y₀)) * (ξ - y₀) := by field_simp [hne]
        _ = (1 * (1 / α) * ζ ^ (1 / α - 1)) * (ξ - y₀) := by rw [← hslope_pow]
        _ = (1 / α) * ζ ^ (1 / α - 1) * (ξ - y₀) := by ring
    have hξ_sub_le : ξ - y₀ ≤ h := by
      linarith [(Set.mem_Ioo.mp hξ).2]
    have hpow_bound : ξ ^ (1 / α) - y₀ ^ (1 / α) ≤ (1 / α) * (y₀ + δ) ^ (1 / α - 1) * h := by
      rw [hdiff_pow]
      have hnonneg_upper : 0 ≤ (1 / α) * (y₀ + δ) ^ (1 / α - 1) := by positivity
      calc (1 / α) * ζ ^ (1 / α - 1) * (ξ - y₀)
        _ ≤ (1 / α) * (y₀ + δ) ^ (1 / α - 1) * (ξ - y₀) := by
          gcongr
        _ ≤ (1 / α) * (y₀ + δ) ^ (1 / α - 1) * h :=
          mul_le_mul_of_nonneg_left hξ_sub_le hnonneg_upper
    have htan : h / |deriv (sphereRadius n α) t| =
        h * y₀ ^ (1 / α) / structuralSpeedConstant n α := by
      rw [div_eq_mul_one_div, sphereRadius_inv_abs_deriv_eq hn hα0 hα1 ht, mul_div_assoc']
    have hsub_eq : t - sphereRadiusInv n α (sphereRadius n α t + h) =
        h * (ξ ^ (1 / α)) / structuralSpeedConstant n α := by
      calc t - sphereRadiusInv n α (sphereRadius n α t + h)
        _ = sphereRadiusInv n α (sphereRadius n α t) -
              sphereRadiusInv n α (sphereRadius n α t + h) := by
          rw [sphereRadiusInv_sphereRadius hn hα0 hα1 ht0 ht.le]
        _ = h * (ξ ^ (1 / α)) / structuralSpeedConstant n α := hmvt
    rw [hsub_eq, htan]
    calc h * ξ ^ (1 / α) / structuralSpeedConstant n α -
          h * y₀ ^ (1 / α) / structuralSpeedConstant n α
      _ = h * (ξ ^ (1 / α) - y₀ ^ (1 / α)) / structuralSpeedConstant n α := by ring
      _ ≤ h * ((1 / α) * (y₀ + δ) ^ (1 / α - 1) * h) / structuralSpeedConstant n α :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_bound hh_pos.le) hC.le
      _ = M * h ^ 2 := by
        dsimp [M]
        ring

end SphereRadiusInverse

end Papers.arxiv_2402_05250
