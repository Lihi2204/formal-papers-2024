module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
   "Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of
   Richards' Equation", arXiv:2401.00171, https://arxiv.org/abs/2401.00171. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
"Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of Richards'
Equation", arXiv:2401.00171 (v1), https://arxiv.org/abs/2401.00171. Original paper copyright (c)
2023 Fabio V. Difonzo, Sabrina F. Pellegrino, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_00171/README.md.
-/

public import Papers.arxiv_2401_00171.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Van Genuchten--Mualem Constitutive Relations and Benchmark Soil Profiles

This module formalizes Section 4 of Difonzo and Pellegrino
(arXiv:2401.00171v1) under standard Lean axioms:

1. **Van Genuchten--Mualem unsaturated constitutive relations**: the exponent
   $m = 1 - 1 / n$, water retention law $\theta(h_m)$, hydraulic conductivity $K(h_m)$,
   saturation values at $h_m = 0$, strict unsaturated moisture and conductivity bounds, symmetry,
   global continuity, strict monotonicity on the unsaturated half-line $h_m \le 0$, the explicit
   two-sided inverse matric head $h_m(\theta)$ on $(\theta_r, \theta_S]$, and globally bounded
   Lipschitz constitutive laws (`IsBoundedLipschitzConstitutive`) obtained by clamping onto any
   compact strictly unsaturated moisture subinterval $[\theta_{\mathrm{low}},
   \theta_{\mathrm{high}}] \subset (\theta_r, \theta_S)$.
2. **Example 4.1 (`\label{ex:1}`, Haverkamp sand)**: soil parameters, Dirichlet boundary data, and
   piecewise-affine initial profile on $[-1, 1]$ and $[0, 30]$, including continuity across the
   midpoint interface, $t = 0$ boundary compatibility, strict unsaturated moisture bounds, and the
   exact first-derivative jump witnessing non-differentiability at $z = Z / 2 = 15$.
3. **Example 4.2 (`\label{ex:2}`, Hills Berino loamy fine sand)**: soil parameters, Dirichlet
   boundary data, and smooth cosine initial profile on $[-1, 1]$ and $[0, 30]$, including
   $C^\infty$ smoothness, spatial periodicity, $t = 0$ boundary compatibility, and strict
   unsaturated moisture bounds.

## Main declarations

* `Papers.arxiv_2401_00171.vanGenuchtenM`,
  `Papers.arxiv_2401_00171.vanGenuchtenTheta`,
  `Papers.arxiv_2401_00171.vanGenuchtenK`: Van Genuchten--Mualem exponent, moisture
  retention curve, and hydraulic conductivity.
* `Papers.arxiv_2401_00171.vanGenuchtenHead`,
  `Papers.arxiv_2401_00171.vanGenuchtenTheta_vanGenuchtenHead`,
  `Papers.arxiv_2401_00171.vanGenuchtenHead_vanGenuchtenTheta`: unsaturated inverse
  matric head $h_m(\theta)$ and two-sided inverse identities between $(\theta_r, \theta_S]$ and
  $(-\infty, 0]$.
* `Papers.arxiv_2401_00171.clampedSoilMoisture`,
  `Papers.arxiv_2401_00171.vanGenuchtenHeadClamped`,
  `Papers.arxiv_2401_00171.vanGenuchtenKClamped`,
  `Papers.arxiv_2401_00171.isBoundedLipschitzConstitutive_vanGenuchtenClamped`:
  clamped unsaturated Van Genuchten--Mualem constitutive laws satisfying
  `IsBoundedLipschitzConstitutive`.
* `Papers.arxiv_2401_00171.ex1InitUnit`,
  `Papers.arxiv_2401_00171.ex1InitDepth`,
  `Papers.arxiv_2401_00171.not_differentiableAt_ex1InitDepth_fifteen`: Example 4.1
  Haverkamp sand initial moisture profile and its midpoint derivative jump at $z = 15$.
* `Papers.arxiv_2401_00171.ex2InitUnit`,
  `Papers.arxiv_2401_00171.ex2InitDepth`,
  `Papers.arxiv_2401_00171.contDiff_ex2InitDepth`,
  `Papers.arxiv_2401_00171.periodic_ex2InitDepth`: Example 4.2 Hills Berino loamy
  fine sand smooth periodic initial moisture profile.

## Source correspondence

* Section 4 (`\label{sec:tests}`, lines 530--536): `vanGenuchtenM`, `vanGenuchtenTheta`,
  `vanGenuchtenK`, `vanGenuchtenHead`, `clampedSoilMoisture`, `vanGenuchtenHeadClamped`,
  `vanGenuchtenKClamped`, `isBoundedLipschitzConstitutive_vanGenuchtenClamped`.
* Example 4.1 (`\label{ex:1}`, lines 545--565): `ex1ThetaR`, `ex1ThetaS`, `ex1Alpha`, `ex1N`,
  `ex1KS`, `ex1Sink`, `ex1Delta`, `ex1DepthZ`, `ex1FinalTime`, `ex1TimeStep`, `ex1CollocationN`,
  `ex1BoundaryTop`, `ex1BoundaryBottom`, `ex1InitUnit`, `ex1InitDepth`,
  `continuous_ex1InitDepth`, `ex1InitDepth_zero_eq_boundaryTop`,
  `ex1InitDepth_thirty_eq_boundaryBottom`, `ex1InitUnit_mem_Ioo`,
  `hasDerivWithinAt_ex1InitDepth_Icc_left`, `hasDerivWithinAt_ex1InitDepth_Icc_right`,
  `not_differentiableAt_ex1InitDepth_fifteen`.
* Example 4.2 (`\label{ex:2}`, lines 575--589): `ex2ThetaR`, `ex2ThetaS`, `ex2Alpha`, `ex2N`,
  `ex2KS`, `ex2Sink`, `ex2Delta`, `ex2DepthZ`, `ex2FinalTime`, `ex2TimeStep`, `ex2CollocationN`,
  `ex2BoundaryTop`, `ex2BoundaryBottom`, `ex2InitUnit`, `ex2InitDepth`,
  `contDiff_ex2InitUnit`, `contDiff_ex2InitDepth`, `periodic_ex2InitUnit`,
  `periodic_ex2InitDepth`, `ex2InitDepth_zero_eq_boundaryTop`,
  `ex2InitDepth_thirty_eq_boundaryBottom`, `ex2InitUnit_mem_Ioo`.

## Formalization Notes

None in Section 4; see `README.md#formalization-notes` for paper-wide
notes.
-/

@[expose] public section

open scoped NNReal Topology

namespace Papers.arxiv_2401_00171

/-! ### 1. Van Genuchten--Mualem Constitutive Relations -/

/-- The Mualem exponent $m = 1 - 1 / n$ associated with the Van Genuchten pore-size parameter
$n$. -/
noncomputable def vanGenuchtenM (n : ℝ) : ℝ :=
  1 - 1 / n

/-- Definitional formula for `vanGenuchtenM`. -/
theorem vanGenuchtenM_def (n : ℝ) : vanGenuchtenM n = 1 - 1 / n := rfl

/-- For physical pore-size indices $n > 1$, the Mualem exponent $m = 1 - 1 / n$ lies strictly in
$(0, 1)$. -/
theorem vanGenuchtenM_pos_and_lt_one {n : ℝ} (hn : 1 < n) :
    0 < vanGenuchtenM n ∧ vanGenuchtenM n < 1 := by
  rw [vanGenuchtenM_def]
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hinv_pos : 0 < 1 / n := one_div_pos.mpr hn0
  have hinv_lt : 1 / n < 1 := (div_lt_one hn0).mpr hn
  exact ⟨by linarith, by linarith⟩

/-- Positivity of `vanGenuchtenM n` for $n > 1$. -/
theorem vanGenuchtenM_pos {n : ℝ} (hn : 1 < n) : 0 < vanGenuchtenM n :=
  (vanGenuchtenM_pos_and_lt_one hn).1

/-- Upper bound `vanGenuchtenM n < 1` for $n > 1$. -/
theorem vanGenuchtenM_lt_one {n : ℝ} (hn : 1 < n) : vanGenuchtenM n < 1 :=
  (vanGenuchtenM_pos_and_lt_one hn).2

/-- The Van Genuchten volumetric soil moisture retention curve
$\theta(h_m) = \theta_r + (\theta_S - \theta_r) / (1 + |\alpha h_m|^n)^m$. -/
noncomputable def vanGenuchtenTheta (θ_r θ_S α n h_m : ℝ) : ℝ :=
  θ_r + (θ_S - θ_r) / (1 + |α * h_m| ^ n) ^ vanGenuchtenM n

/-- Definitional formula for `vanGenuchtenTheta`. -/
theorem vanGenuchtenTheta_def (θ_r θ_S α n h_m : ℝ) :
    vanGenuchtenTheta θ_r θ_S α n h_m =
      θ_r + (θ_S - θ_r) / (1 + |α * h_m| ^ n) ^ vanGenuchtenM n := rfl

@[simp, grind =]
theorem vanGenuchtenTheta_neg (θ_r θ_S α n h_m : ℝ) :
    vanGenuchtenTheta θ_r θ_S α n (-h_m) = vanGenuchtenTheta θ_r θ_S α n h_m := by
  simp [vanGenuchtenTheta_def, mul_neg, abs_neg]

/-- At saturation ($h_m = 0$) with $n > 1$, `vanGenuchtenTheta` attains the saturated water content
$\theta_S$. -/
@[simp]
theorem vanGenuchtenTheta_zero {n : ℝ} (hn : 1 < n) (θ_r θ_S α : ℝ) :
    vanGenuchtenTheta θ_r θ_S α n 0 = θ_S := by
  rw [vanGenuchtenTheta_def, mul_zero, abs_zero, Real.zero_rpow (by linarith), add_zero,
    Real.one_rpow, div_one, add_sub_cancel]

/-- **Moisture retention bounds**: for $\theta_r < \theta_S$ and $n > 1$, every matric head
$h_m \in \mathbb{R}$ satisfies $\theta_r < \theta(h_m) \le \theta_S$. -/
theorem vanGenuchtenTheta_gt_and_le {θ_r θ_S n : ℝ} (hθ : θ_r < θ_S) (α : ℝ)
    (hn : 1 < n) (h_m : ℝ) :
    θ_r < vanGenuchtenTheta θ_r θ_S α n h_m ∧ vanGenuchtenTheta θ_r θ_S α n h_m ≤ θ_S := by
  rw [vanGenuchtenTheta_def]
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hdiff_pos : 0 < θ_S - θ_r := sub_pos.mpr hθ
  have hrpow_nonneg : 0 ≤ |α * h_m| ^ n := Real.rpow_nonneg (abs_nonneg _) n
  have hbase_ge_one : 1 ≤ 1 + |α * h_m| ^ n := by linarith
  have hden_ge_one : 1 ≤ (1 + |α * h_m| ^ n) ^ vanGenuchtenM n :=
    Real.one_le_rpow hbase_ge_one hm_pos.le
  have hden_pos : 0 < (1 + |α * h_m| ^ n) ^ vanGenuchtenM n :=
    zero_lt_one.trans_le hden_ge_one
  refine ⟨?_, ?_⟩
  · have hquot_pos : 0 < (θ_S - θ_r) / (1 + |α * h_m| ^ n) ^ vanGenuchtenM n :=
      div_pos hdiff_pos hden_pos
    linarith
  · have hquot_le : (θ_S - θ_r) / (1 + |α * h_m| ^ n) ^ vanGenuchtenM n ≤ θ_S - θ_r :=
      div_le_self hdiff_pos.le hden_ge_one
    linarith

/-- For any nonzero matric head $h_m \ne 0$ (under $\theta_r < \theta_S$, $\alpha > 0$, $n > 1$),
$\theta(h_m)$ is strictly below $\theta_S$. -/
theorem vanGenuchtenTheta_lt_of_ne_zero {θ_r θ_S α n h_m : ℝ} (hθ : θ_r < θ_S) (hα : 0 < α)
    (hn : 1 < n) (hh : h_m ≠ 0) :
    vanGenuchtenTheta θ_r θ_S α n h_m < θ_S := by
  rw [vanGenuchtenTheta_def]
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hdiff_pos : 0 < θ_S - θ_r := sub_pos.mpr hθ
  have habs_pos : 0 < |α * h_m| := abs_pos.mpr (mul_ne_zero hα.ne' hh)
  have hrpow_pos : 0 < |α * h_m| ^ n := Real.rpow_pos_of_pos habs_pos n
  have hden_gt_one : 1 < (1 + |α * h_m| ^ n) ^ vanGenuchtenM n :=
    Real.one_lt_rpow (by linarith) hm_pos
  have hquot_lt : (θ_S - θ_r) / (1 + |α * h_m| ^ n) ^ vanGenuchtenM n < θ_S - θ_r :=
    div_lt_self hdiff_pos hden_gt_one
  linarith

/-- Global continuity of `vanGenuchtenTheta` in $h_m$ for $n > 1$. -/
theorem continuous_vanGenuchtenTheta {n : ℝ} (hn : 1 < n) (θ_r θ_S α : ℝ) :
    Continuous (vanGenuchtenTheta θ_r θ_S α n) := by
  have hn_nonneg : 0 ≤ n := (zero_lt_one.trans hn).le
  have hm_nonneg : 0 ≤ vanGenuchtenM n := (vanGenuchtenM_pos hn).le
  have hbase_cont : Continuous (fun h_m : ℝ ↦ 1 + |α * h_m| ^ n) :=
    continuous_const.add
      ((continuous_abs.comp (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr hn_nonneg)
  have hden_cont : Continuous (fun h_m : ℝ ↦ (1 + |α * h_m| ^ n) ^ vanGenuchtenM n) :=
    hbase_cont.rpow_const fun _ ↦ Or.inr hm_nonneg
  have hden_ne : ∀ h_m : ℝ, (1 + |α * h_m| ^ n) ^ vanGenuchtenM n ≠ 0 := fun h_m ↦ by
    have hrpow_nonneg : 0 ≤ |α * h_m| ^ n := Real.rpow_nonneg (abs_nonneg _) n
    exact (Real.rpow_pos_of_pos (by linarith) _).ne'
  have heq : vanGenuchtenTheta θ_r θ_S α n =
      fun h_m ↦ θ_r + (θ_S - θ_r) / (1 + |α * h_m| ^ n) ^ vanGenuchtenM n :=
    funext (vanGenuchtenTheta_def θ_r θ_S α n)
  rw [heq]
  exact continuous_const.add (continuous_const.div hden_cont hden_ne)

/-- **Strict monotonicity in the unsaturated zone**: for $\theta_r < \theta_S$, $\alpha > 0$, and
$n > 1$, `vanGenuchtenTheta θ_r θ_S α n` is strictly increasing on $(-\infty, 0]$. -/
theorem strictMonoOn_vanGenuchtenTheta_Iic {θ_r θ_S α n : ℝ} (hθ : θ_r < θ_S) (hα : 0 < α)
    (hn : 1 < n) :
    StrictMonoOn (vanGenuchtenTheta θ_r θ_S α n) (Set.Iic 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy
  rw [vanGenuchtenTheta_def, vanGenuchtenTheta_def]
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hdiff_pos : 0 < θ_S - θ_r := sub_pos.mpr hθ
  have hy_abs : |α * y| = -(α * y) := abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hα.le hy)
  have hx_abs : |α * x| = -(α * x) := abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hα.le hx)
  have habs_lt : |α * y| < |α * x| := by
    rw [hy_abs, hx_abs]
    nlinarith
  have hrpow_lt : |α * y| ^ n < |α * x| ^ n :=
    Real.rpow_lt_rpow (abs_nonneg _) habs_lt hn_pos
  have hy_base_pos : 0 < 1 + |α * y| ^ n := by
    linarith [Real.rpow_nonneg (abs_nonneg (α * y)) n]
  have hden_lt :
      (1 + |α * y| ^ n) ^ vanGenuchtenM n < (1 + |α * x| ^ n) ^ vanGenuchtenM n :=
    Real.rpow_lt_rpow hy_base_pos.le (by linarith) hm_pos
  have hy_den_pos : 0 < (1 + |α * y| ^ n) ^ vanGenuchtenM n :=
    Real.rpow_pos_of_pos hy_base_pos _
  have hdiv_lt := div_lt_div_of_pos_left hdiff_pos hy_den_pos hden_lt
  linarith

/-- The Van Genuchten--Mualem unsaturated hydraulic conductivity curve
$K(h_m) = K_S (1 / (1 + |\alpha h_m|^n))^{m/2} (1 - (1 - 1 / (1 + |\alpha h_m|^n))^m)^2$. -/
noncomputable def vanGenuchtenK (K_S α n h_m : ℝ) : ℝ :=
  K_S * (1 / (1 + |α * h_m| ^ n)) ^ (vanGenuchtenM n / 2) *
    (1 - (1 - 1 / (1 + |α * h_m| ^ n)) ^ vanGenuchtenM n) ^ 2

/-- Definitional formula for `vanGenuchtenK`. -/
theorem vanGenuchtenK_def (K_S α n h_m : ℝ) :
    vanGenuchtenK K_S α n h_m =
      K_S * (1 / (1 + |α * h_m| ^ n)) ^ (vanGenuchtenM n / 2) *
        (1 - (1 - 1 / (1 + |α * h_m| ^ n)) ^ vanGenuchtenM n) ^ 2 := rfl

@[simp, grind =]
theorem vanGenuchtenK_neg (K_S α n h_m : ℝ) :
    vanGenuchtenK K_S α n (-h_m) = vanGenuchtenK K_S α n h_m := by
  simp [vanGenuchtenK_def, mul_neg, abs_neg]

/-- At saturation ($h_m = 0$) with $n > 1$, `vanGenuchtenK` attains the saturated hydraulic
conductivity $K_S$. -/
@[simp]
theorem vanGenuchtenK_zero {n : ℝ} (hn : 1 < n) (K_S α : ℝ) :
    vanGenuchtenK K_S α n 0 = K_S := by
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  rw [vanGenuchtenK_def, mul_zero, abs_zero, Real.zero_rpow (by linarith), add_zero, div_one,
    Real.one_rpow, sub_self, Real.zero_rpow hm_pos.ne', sub_zero, one_pow, mul_one, mul_one]

/-- **Strict positivity and saturation bound for hydraulic conductivity**: for $K_S > 0$ and
$n > 1$, every matric head $h_m \in \mathbb{R}$ satisfies $0 < K(h_m) \le K_S$. -/
theorem vanGenuchtenK_pos_and_le {K_S α n : ℝ} (hK_S : 0 < K_S) (hn : 1 < n) (h_m : ℝ) :
    0 < vanGenuchtenK K_S α n h_m ∧ vanGenuchtenK K_S α n h_m ≤ K_S := by
  rw [vanGenuchtenK_def]
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hm2_pos : 0 < vanGenuchtenM n / 2 := half_pos hm_pos
  set q : ℝ := 1 + |α * h_m| ^ n
  have hq_ge_one : 1 ≤ q := by
    dsimp [q]
    linarith [Real.rpow_nonneg (abs_nonneg (α * h_m)) n]
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge_one
  set s : ℝ := 1 / q
  have hs_pos : 0 < s := one_div_pos.mpr hq_pos
  have hs_le_one : s ≤ 1 := div_le_one_of_le₀ hq_ge_one hq_pos.le
  have h1s_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr hs_le_one
  have h1s_lt_one : 1 - s < 1 := by linarith
  have h1s_rpow_nonneg : 0 ≤ (1 - s) ^ vanGenuchtenM n := Real.rpow_nonneg h1s_nonneg _
  have h1s_rpow_lt_one : (1 - s) ^ vanGenuchtenM n < 1 := by
    rcases eq_or_lt_of_le h1s_nonneg with h0 | hpos
    · rw [← h0, Real.zero_rpow hm_pos.ne']
      exact zero_lt_one
    · exact Real.rpow_lt_one h1s_nonneg h1s_lt_one hm_pos
  have hbr_pos : 0 < 1 - (1 - s) ^ vanGenuchtenM n := sub_pos.mpr h1s_rpow_lt_one
  have hbr_le_one : 1 - (1 - s) ^ vanGenuchtenM n ≤ 1 := by linarith
  have hsq_pos : 0 < (1 - (1 - s) ^ vanGenuchtenM n) ^ 2 := sq_pos_of_pos hbr_pos
  have hsq_le_one : (1 - (1 - s) ^ vanGenuchtenM n) ^ 2 ≤ 1 := by
    nlinarith [hbr_pos, hbr_le_one]
  have hs_rpow_pos : 0 < s ^ (vanGenuchtenM n / 2) := Real.rpow_pos_of_pos hs_pos _
  have hs_rpow_le_one : s ^ (vanGenuchtenM n / 2) ≤ 1 :=
    Real.rpow_le_one hs_pos.le hs_le_one hm2_pos.le
  refine ⟨mul_pos (mul_pos hK_S hs_rpow_pos) hsq_pos, ?_⟩
  calc K_S * s ^ (vanGenuchtenM n / 2) * (1 - (1 - s) ^ vanGenuchtenM n) ^ 2
      ≤ K_S * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hs_rpow_le_one hK_S.le) hsq_le_one
          hsq_pos.le (by positivity)
    _ = K_S := by ring

/-- Nonnegativity and upper bound $0 \le K(h_m) \le K_S$ for $K_S > 0$ and $n > 1$. -/
theorem vanGenuchtenK_nonneg_and_le {K_S α n : ℝ} (hK_S : 0 < K_S) (hn : 1 < n) (h_m : ℝ) :
    0 ≤ vanGenuchtenK K_S α n h_m ∧ vanGenuchtenK K_S α n h_m ≤ K_S :=
  ⟨(vanGenuchtenK_pos_and_le hK_S hn h_m).1.le, (vanGenuchtenK_pos_and_le hK_S hn h_m).2⟩

/-- Global continuity of `vanGenuchtenK` in $h_m$ for $n > 1$. -/
theorem continuous_vanGenuchtenK {n : ℝ} (hn : 1 < n) (K_S α : ℝ) :
    Continuous (vanGenuchtenK K_S α n) := by
  have hn_nonneg : 0 ≤ n := (zero_lt_one.trans hn).le
  have hm_nonneg : 0 ≤ vanGenuchtenM n := (vanGenuchtenM_pos hn).le
  have hm2_nonneg : 0 ≤ vanGenuchtenM n / 2 := by positivity
  have hq_cont : Continuous (fun h_m : ℝ ↦ 1 + |α * h_m| ^ n) :=
    continuous_const.add
      ((continuous_abs.comp (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr hn_nonneg)
  have hq_ne : ∀ h_m : ℝ, 1 + |α * h_m| ^ n ≠ 0 := fun h_m ↦ by
    linarith [Real.rpow_nonneg (abs_nonneg (α * h_m)) n]
  have hs_cont : Continuous (fun h_m : ℝ ↦ 1 / (1 + |α * h_m| ^ n)) :=
    continuous_const.div hq_cont hq_ne
  have hf1 : Continuous (fun h_m : ℝ ↦ (1 / (1 + |α * h_m| ^ n)) ^ (vanGenuchtenM n / 2)) :=
    hs_cont.rpow_const fun _ ↦ Or.inr hm2_nonneg
  have hf2 : Continuous (fun h_m : ℝ ↦
      (1 - (1 - 1 / (1 + |α * h_m| ^ n)) ^ vanGenuchtenM n) ^ 2) :=
    (continuous_const.sub
      ((continuous_const.sub hs_cont).rpow_const fun _ ↦ Or.inr hm_nonneg)).pow 2
  have heq : vanGenuchtenK K_S α n = fun h_m ↦
      K_S * (1 / (1 + |α * h_m| ^ n)) ^ (vanGenuchtenM n / 2) *
        (1 - (1 - 1 / (1 + |α * h_m| ^ n)) ^ vanGenuchtenM n) ^ 2 :=
    funext (vanGenuchtenK_def K_S α n)
  rw [heq]
  exact (continuous_const.mul hf1).mul hf2

/-! ### 2. Unsaturated Inverse Matric Head and Clamped Bounded-Lipschitz Constitutive Laws -/

/-- Unsaturated inverse matric head
$h_m(\theta) = -((((\theta_S - \theta_r) / (\theta - \theta_r))^{1/m} - 1)^{1/n}) / \alpha$
mapping $(\theta_r, \theta_S]$ onto $(-\infty, 0]$. -/
noncomputable def vanGenuchtenHead (θ_r θ_S α n θ : ℝ) : ℝ :=
  -(((((θ_S - θ_r) / (θ - θ_r)) ^ (1 / vanGenuchtenM n) - 1) ^ (1 / n)) / α)

/-- Definitional formula for `vanGenuchtenHead`. -/
theorem vanGenuchtenHead_def (θ_r θ_S α n θ : ℝ) :
    vanGenuchtenHead θ_r θ_S α n θ =
      -(((((θ_S - θ_r) / (θ - θ_r)) ^ (1 / vanGenuchtenM n) - 1) ^ (1 / n)) / α) := rfl

/-- For $\theta \in (\theta_r, \theta_S]$ ($\alpha > 0$, $n > 1$), `vanGenuchtenHead` takes
nonpositive values $h_m(\theta) \le 0$. -/
theorem vanGenuchtenHead_nonpos {θ_r θ_S α n θ : ℝ} (hα : 0 < α) (hn : 1 < n)
    (hmem : θ ∈ Set.Ioc θ_r θ_S) :
    vanGenuchtenHead θ_r θ_S α n θ ≤ 0 := by
  rw [vanGenuchtenHead_def]
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hsub_pos : 0 < θ - θ_r := sub_pos.mpr hmem.1
  have hr_ge_one : 1 ≤ (θ_S - θ_r) / (θ - θ_r) :=
    (one_le_div hsub_pos).mpr (sub_le_sub_right hmem.2 θ_r)
  have hw_nonneg : 0 ≤ ((θ_S - θ_r) / (θ - θ_r)) ^ (1 / vanGenuchtenM n) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow hr_ge_one (one_div_pos.mpr hm_pos).le)
  have hnum_nonneg : 0 ≤ (((θ_S - θ_r) / (θ - θ_r)) ^ (1 / vanGenuchtenM n) - 1) ^ (1 / n) :=
    Real.rpow_nonneg hw_nonneg _
  exact neg_nonpos.mpr (div_nonneg hnum_nonneg hα.le)

/-- Strictly inside the unsaturated zone $\theta \in (\theta_r, \theta_S)$, `vanGenuchtenHead` is
strictly negative. -/
theorem vanGenuchtenHead_neg {θ_r θ_S α n θ : ℝ} (hα : 0 < α) (hn : 1 < n)
    (hmem : θ ∈ Set.Ioo θ_r θ_S) :
    vanGenuchtenHead θ_r θ_S α n θ < 0 := by
  rw [vanGenuchtenHead_def]
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hsub_pos : 0 < θ - θ_r := sub_pos.mpr hmem.1
  have hr_gt_one : 1 < (θ_S - θ_r) / (θ - θ_r) :=
    (one_lt_div hsub_pos).mpr (sub_lt_sub_right hmem.2 θ_r)
  have hw_pos : 0 < ((θ_S - θ_r) / (θ - θ_r)) ^ (1 / vanGenuchtenM n) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hr_gt_one (one_div_pos.mpr hm_pos))
  have hnum_pos : 0 < (((θ_S - θ_r) / (θ - θ_r)) ^ (1 / vanGenuchtenM n) - 1) ^ (1 / n) :=
    Real.rpow_pos_of_pos hw_pos _
  exact neg_lt_zero.mpr (div_pos hnum_pos hα)

/-- **Right-inverse identity**: for every $\theta \in (\theta_r, \theta_S]$ ($\alpha > 0$, $n > 1$),
$\theta(h_m(\theta)) = \theta$. -/
theorem vanGenuchtenTheta_vanGenuchtenHead {θ_r θ_S α n θ : ℝ} (hα : 0 < α)
    (hn : 1 < n) (hmem : θ ∈ Set.Ioc θ_r θ_S) :
    vanGenuchtenTheta θ_r θ_S α n (vanGenuchtenHead θ_r θ_S α n θ) = θ := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hsub_pos : 0 < θ - θ_r := sub_pos.mpr hmem.1
  set r : ℝ := (θ_S - θ_r) / (θ - θ_r)
  have hr_ge_one : 1 ≤ r := (one_le_div hsub_pos).mpr (sub_le_sub_right hmem.2 θ_r)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge_one
  set w : ℝ := r ^ (1 / vanGenuchtenM n) - 1
  have hw_nonneg : 0 ≤ w :=
    sub_nonneg.mpr (Real.one_le_rpow hr_ge_one (one_div_pos.mpr hm_pos).le)
  have hw1n_nonneg : 0 ≤ w ^ (1 / n) := Real.rpow_nonneg hw_nonneg _
  rw [vanGenuchtenTheta_def, vanGenuchtenHead_def]
  have habs : |α * -(w ^ (1 / n) / α)| = w ^ (1 / n) := by
    have hmul : α * -(w ^ (1 / n) / α) = -(w ^ (1 / n)) := by
      field_simp [hα.ne']
    rw [hmul, abs_neg, abs_of_nonneg hw1n_nonneg]
  have hpow_w : (w ^ (1 / n)) ^ n = w := by
    rw [← Real.rpow_mul hw_nonneg, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have h1w : 1 + w = r ^ (1 / vanGenuchtenM n) := by
    dsimp [w]; ring
  have hpow_r : (r ^ (1 / vanGenuchtenM n)) ^ vanGenuchtenM n = r := by
    rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  change θ_r + (θ_S - θ_r) / (1 + |α * -(w ^ (1 / n) / α)| ^ n) ^ vanGenuchtenM n = θ
  rw [habs, hpow_w, h1w, hpow_r]
  dsimp [r]
  have hdiff_ne : θ_S - θ_r ≠ 0 := (sub_pos.mpr (hmem.1.trans_le hmem.2)).ne'
  field_simp [hsub_pos.ne', hdiff_ne]
  ring

/-- **Left-inverse identity**: for every unsaturated matric head $h_m \le 0$,
$h_m(\theta(h_m)) = h_m$. -/
theorem vanGenuchtenHead_vanGenuchtenTheta {θ_r θ_S α n h_m : ℝ} (hθ : θ_r < θ_S) (hα : 0 < α)
    (hn : 1 < n) (hh : h_m ≤ 0) :
    vanGenuchtenHead θ_r θ_S α n (vanGenuchtenTheta θ_r θ_S α n h_m) = h_m := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hdiff_pos : 0 < θ_S - θ_r := sub_pos.mpr hθ
  set q : ℝ := 1 + |α * h_m| ^ n
  have hq_pos : 0 < q := by
    dsimp [q]
    linarith [Real.rpow_nonneg (abs_nonneg (α * h_m)) n]
  have hqm_pos : 0 < q ^ vanGenuchtenM n := Real.rpow_pos_of_pos hq_pos _
  rw [vanGenuchtenHead_def, vanGenuchtenTheta_def]
  have hquot : (θ_S - θ_r) / (θ_r + (θ_S - θ_r) / q ^ vanGenuchtenM n - θ_r) =
      q ^ vanGenuchtenM n := by
    rw [add_sub_cancel_left]
    field_simp [hdiff_pos.ne', hqm_pos.ne']
  have hpow_q : (q ^ vanGenuchtenM n) ^ (1 / vanGenuchtenM n) = q := by
    rw [← Real.rpow_mul hq_pos.le, mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  have hq_sub : q - 1 = |α * h_m| ^ n := by dsimp [q]; ring
  have hpow_abs : (|α * h_m| ^ n) ^ (1 / n) = |α * h_m| := by
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have habs : |α * h_m| = -(α * h_m) := abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hα.le hh)
  change -(((((θ_S - θ_r) / (θ_r + (θ_S - θ_r) / q ^ vanGenuchtenM n - θ_r)) ^
    (1 / vanGenuchtenM n) - 1) ^ (1 / n)) / α) = h_m
  rw [hquot, hpow_q, hq_sub, hpow_abs, habs]
  field_simp [hα.ne']

/-- **Strict monotonicity of the inverse matric head**: `vanGenuchtenHead θ_r θ_S α n` is strictly
increasing on $(\theta_r, \theta_S]$. -/
theorem strictMonoOn_vanGenuchtenHead_Ioc {θ_r θ_S α n : ℝ} (hθ : θ_r < θ_S) (hα : 0 < α)
    (hn : 1 < n) :
    StrictMonoOn (vanGenuchtenHead θ_r θ_S α n) (Set.Ioc θ_r θ_S) := by
  intro θ₁ h₁ θ₂ h₂ h12
  by_contra hnot
  push Not at hnot
  have hh₁ : vanGenuchtenHead θ_r θ_S α n θ₁ ∈ Set.Iic 0 :=
    vanGenuchtenHead_nonpos hα hn h₁
  have hh₂ : vanGenuchtenHead θ_r θ_S α n θ₂ ∈ Set.Iic 0 :=
    vanGenuchtenHead_nonpos hα hn h₂
  have hmono := (strictMonoOn_vanGenuchtenTheta_Iic hθ hα hn).monotoneOn hh₂ hh₁ hnot
  rw [vanGenuchtenTheta_vanGenuchtenHead hα hn h₂,
    vanGenuchtenTheta_vanGenuchtenHead hα hn h₁] at hmono
  linarith

/-- Projection/clamping map $u \mapsto \max(\theta_{\mathrm{low}}, \min(\theta_{\mathrm{high}}, u))$
onto $[\theta_{\mathrm{low}}, \theta_{\mathrm{high}}]$. -/
def clampedSoilMoisture (θ_low θ_high u : ℝ) : ℝ :=
  max θ_low (min θ_high u)

/-- Definitional formula for `clampedSoilMoisture`. -/
theorem clampedSoilMoisture_def (θ_low θ_high u : ℝ) :
    clampedSoilMoisture θ_low θ_high u = max θ_low (min θ_high u) := rfl

/-- Whenever $\theta_{\mathrm{low}} \le \theta_{\mathrm{high}}$, `clampedSoilMoisture` maps all of
$\mathbb{R}$ into $[\theta_{\mathrm{low}}, \theta_{\mathrm{high}}]$. -/
theorem clampedSoilMoisture_mem_Icc {θ_low θ_high : ℝ} (hlu : θ_low ≤ θ_high) (u : ℝ) :
    clampedSoilMoisture θ_low θ_high u ∈ Set.Icc θ_low θ_high :=
  ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩

/-- On $[\theta_{\mathrm{low}}, \theta_{\mathrm{high}}]$, `clampedSoilMoisture` is the identity. -/
@[simp]
theorem clampedSoilMoisture_eq_self {θ_low θ_high u : ℝ} (hu : u ∈ Set.Icc θ_low θ_high) :
    clampedSoilMoisture θ_low θ_high u = u := by
  rw [clampedSoilMoisture_def, min_eq_right hu.2, max_eq_right hu.1]

/-- `clampedSoilMoisture θ_low θ_high` is globally $1$-Lipschitz. -/
theorem lipschitzWith_clampedSoilMoisture (θ_low θ_high : ℝ) :
    LipschitzWith 1 (clampedSoilMoisture θ_low θ_high) :=
  (LipschitzWith.id.const_min θ_high).const_max θ_low

/-- `clampedSoilMoisture θ_low θ_high` is monotone on $\mathbb{R}$. -/
theorem monotone_clampedSoilMoisture (θ_low θ_high : ℝ) :
    Monotone (clampedSoilMoisture θ_low θ_high) := fun _ _ hxy ↦
  max_le_max_left θ_low (min_le_min_left θ_high hxy)

/-- Clamped unsaturated Van Genuchten matric head
$h_m^{\mathrm{cl}}(u) =
h_m(\mathrm{clamp}_{[\theta_{\mathrm{low}}, \theta_{\mathrm{high}}]}(u))$. -/
noncomputable def vanGenuchtenHeadClamped (θ_r θ_S α n θ_low θ_high u : ℝ) : ℝ :=
  vanGenuchtenHead θ_r θ_S α n (clampedSoilMoisture θ_low θ_high u)

/-- Definitional formula for `vanGenuchtenHeadClamped`. -/
theorem vanGenuchtenHeadClamped_def (θ_r θ_S α n θ_low θ_high u : ℝ) :
    vanGenuchtenHeadClamped θ_r θ_S α n θ_low θ_high u =
      vanGenuchtenHead θ_r θ_S α n (clampedSoilMoisture θ_low θ_high u) := rfl

/-- Clamped unsaturated Van Genuchten--Mualem hydraulic conductivity
$K^{\mathrm{cl}}(u) = K(h_m^{\mathrm{cl}}(u))$. -/
noncomputable def vanGenuchtenKClamped (K_S θ_r θ_S α n θ_low θ_high u : ℝ) : ℝ :=
  vanGenuchtenK K_S α n (vanGenuchtenHeadClamped θ_r θ_S α n θ_low θ_high u)

/-- Definitional formula for `vanGenuchtenKClamped`. -/
theorem vanGenuchtenKClamped_def (K_S θ_r θ_S α n θ_low θ_high u : ℝ) :
    vanGenuchtenKClamped K_S θ_r θ_S α n θ_low θ_high u =
      vanGenuchtenK K_S α n (vanGenuchtenHeadClamped θ_r θ_S α n θ_low θ_high u) := rfl

/-- On any strictly unsaturated moisture subinterval
$[\theta_{\mathrm{low}}, \theta_{\mathrm{high}}] \subset (\theta_r, \theta_S)$,
`vanGenuchtenHeadClamped` is globally monotone on $\mathbb{R}$. -/
theorem monotone_vanGenuchtenHeadClamped {θ_r θ_S α n θ_low θ_high : ℝ} (hα : 0 < α) (hn : 1 < n)
    (hlow : θ_r < θ_low) (hlu : θ_low ≤ θ_high) (hhigh : θ_high < θ_S) :
    Monotone (vanGenuchtenHeadClamped θ_r θ_S α n θ_low θ_high) := by
  have hθ : θ_r < θ_S := (hlow.trans_le hlu).trans hhigh
  intro u v huv
  have hu_mem : clampedSoilMoisture θ_low θ_high u ∈ Set.Ioc θ_r θ_S := by
    have hIcc := clampedSoilMoisture_mem_Icc hlu u
    exact ⟨hlow.trans_le hIcc.1, hIcc.2.trans hhigh.le⟩
  have hv_mem : clampedSoilMoisture θ_low θ_high v ∈ Set.Ioc θ_r θ_S := by
    have hIcc := clampedSoilMoisture_mem_Icc hlu v
    exact ⟨hlow.trans_le hIcc.1, hIcc.2.trans hhigh.le⟩
  exact (strictMonoOn_vanGenuchtenHead_Ioc hθ hα hn).monotoneOn hu_mem hv_mem
    (monotone_clampedSoilMoisture θ_low θ_high huv)

/-- Global positivity and saturation bound $0 < K^{\mathrm{cl}}(u) \le K_S$ for
`vanGenuchtenKClamped`. -/
theorem vanGenuchtenKClamped_pos_and_le {K_S θ_r θ_S α n θ_low θ_high : ℝ}
    (hK_S : 0 < K_S) (hn : 1 < n) (u : ℝ) :
    0 < vanGenuchtenKClamped K_S θ_r θ_S α n θ_low θ_high u ∧
      vanGenuchtenKClamped K_S θ_r θ_S α n θ_low θ_high u ≤ K_S :=
  vanGenuchtenK_pos_and_le hK_S hn _

private theorem contDiffAt_vanGenuchtenHead {θ_r θ_S n θ : ℝ} (α : ℝ) (hn : 1 < n)
    (hmem : θ ∈ Set.Ioo θ_r θ_S) :
    ContDiffAt ℝ 1 (vanGenuchtenHead θ_r θ_S α n) θ := by
  have hm_pos : 0 < vanGenuchtenM n := vanGenuchtenM_pos hn
  have hsub_pos : 0 < θ - θ_r := sub_pos.mpr hmem.1
  have hr_gt_one : 1 < (θ_S - θ_r) / (θ - θ_r) :=
    (one_lt_div hsub_pos).mpr (sub_lt_sub_right hmem.2 θ_r)
  have hr_pos : 0 < (θ_S - θ_r) / (θ - θ_r) := zero_lt_one.trans hr_gt_one
  have hw_pos : 0 < ((θ_S - θ_r) / (θ - θ_r)) ^ (1 / vanGenuchtenM n) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hr_gt_one (one_div_pos.mpr hm_pos))
  have hr_cd : ContDiffAt ℝ 1 (fun x : ℝ ↦ (θ_S - θ_r) / (x - θ_r)) θ :=
    contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) hsub_pos.ne'
  have hw_cd : ContDiffAt ℝ 1
      (fun x : ℝ ↦ ((θ_S - θ_r) / (x - θ_r)) ^ (1 / vanGenuchtenM n) - 1) θ :=
    (hr_cd.rpow_const_of_ne hr_pos.ne').sub contDiffAt_const
  have hpow_cd : ContDiffAt ℝ 1
      (fun x : ℝ ↦ (((θ_S - θ_r) / (x - θ_r)) ^ (1 / vanGenuchtenM n) - 1) ^ (1 / n)) θ :=
    hw_cd.rpow_const_of_ne hw_pos.ne'
  have heq : vanGenuchtenHead θ_r θ_S α n = fun x ↦
      -(((((θ_S - θ_r) / (x - θ_r)) ^ (1 / vanGenuchtenM n) - 1) ^ (1 / n)) / α) :=
    funext (vanGenuchtenHead_def θ_r θ_S α n)
  rw [heq]
  exact (hpow_cd.div_const α).neg

private theorem contDiffAt_vanGenuchtenK_of_neg {K_S α h : ℝ} (n : ℝ) (hα : 0 < α)
    (hh : h < 0) :
    ContDiffAt ℝ 1 (vanGenuchtenK K_S α n) h := by
  have hprod_neg : α * h < 0 := mul_neg_of_pos_of_neg hα hh
  have hopen : IsOpen (Set.Iio (0 : ℝ)) := isOpen_Iio
  have hev : vanGenuchtenK K_S α n =ᶠ[𝓝 h] fun x ↦
      K_S * (1 / (1 + (-(α * x)) ^ n)) ^ (vanGenuchtenM n / 2) *
        (1 - (1 - 1 / (1 + (-(α * x)) ^ n)) ^ vanGenuchtenM n) ^ 2 := by
    filter_upwards [hopen.mem_nhds hh] with x hx
    rw [vanGenuchtenK_def, abs_of_neg (mul_neg_of_pos_of_neg hα hx)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hneg_pos : 0 < -(α * h) := neg_pos.mpr hprod_neg
  have hlin_cd : ContDiffAt ℝ 1 (fun x : ℝ ↦ -(α * x)) h :=
    (contDiffAt_const.mul contDiffAt_id).neg
  have hrpow_cd : ContDiffAt ℝ 1 (fun x : ℝ ↦ (-(α * x)) ^ n) h :=
    hlin_cd.rpow_const_of_ne hneg_pos.ne'
  have hrpow_pos : 0 < (-(α * h)) ^ n := Real.rpow_pos_of_pos hneg_pos n
  have hq_pos : 1 < 1 + (-(α * h)) ^ n := by linarith
  have hq_cd : ContDiffAt ℝ 1 (fun x : ℝ ↦ 1 + (-(α * x)) ^ n) h :=
    contDiffAt_const.add hrpow_cd
  have hs_cd : ContDiffAt ℝ 1 (fun x : ℝ ↦ 1 / (1 + (-(α * x)) ^ n)) h :=
    contDiffAt_const.div hq_cd (zero_lt_one.trans hq_pos).ne'
  have hs_pos : 0 < 1 / (1 + (-(α * h)) ^ n) := one_div_pos.mpr (zero_lt_one.trans hq_pos)
  have hs_lt_one : 1 / (1 + (-(α * h)) ^ n) < 1 :=
    (div_lt_one (zero_lt_one.trans hq_pos)).mpr hq_pos
  have h1s_pos : 0 < 1 - 1 / (1 + (-(α * h)) ^ n) := sub_pos.mpr hs_lt_one
  have hf1 : ContDiffAt ℝ 1 (fun x : ℝ ↦ (1 / (1 + (-(α * x)) ^ n)) ^ (vanGenuchtenM n / 2)) h :=
    hs_cd.rpow_const_of_ne hs_pos.ne'
  have hf2 : ContDiffAt ℝ 1
      (fun x : ℝ ↦ (1 - (1 - 1 / (1 + (-(α * x)) ^ n)) ^ vanGenuchtenM n) ^ 2) h :=
    (contDiffAt_const.sub ((contDiffAt_const.sub hs_cd).rpow_const_of_ne h1s_pos.ne')).pow 2
  exact (contDiffAt_const.mul hf1).mul hf2

private theorem exists_lipschitzWith_comp_clamped {g : ℝ → ℝ} {θ_r θ_S θ_low θ_high : ℝ}
    (hlow : θ_r < θ_low) (hlu : θ_low ≤ θ_high) (hhigh : θ_high < θ_S)
    (hcd : ∀ θ ∈ Set.Ioo θ_r θ_S, ContDiffAt ℝ 1 g θ) :
    ∃ L : ℝ≥0, LipschitzWith L (fun u ↦ g (clampedSoilMoisture θ_low θ_high u)) := by
  have hsub : Set.Icc θ_low θ_high ⊆ Set.Ioo θ_r θ_S := fun θ hθ ↦
    ⟨hlow.trans_le hθ.1, hθ.2.trans_lt hhigh⟩
  have hcd_on : ContDiffOn ℝ 1 g (Set.Ioo θ_r θ_S) :=
    fun θ hθ ↦ (hcd θ hθ).contDiffWithinAt
  have hderiv_cont : ContinuousOn (deriv g) (Set.Icc θ_low θ_high) :=
    (hcd_on.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub
  obtain ⟨θ₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hlu)
    (continuous_nnNorm.comp_continuousOn hderiv_cont)
  let L : ℝ≥0 := ‖deriv g θ₀‖₊
  have hlip_on : LipschitzOnWith L g (Set.Icc θ_low θ_high) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun θ hθ ↦ (hcd θ (hsub hθ)).differentiableAt one_ne_zero)
      (fun θ hθ ↦ hmax hθ)
      (convex_Icc θ_low θ_high)
  refine ⟨L, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  calc dist (g (clampedSoilMoisture θ_low θ_high u)) (g (clampedSoilMoisture θ_low θ_high v))
      ≤ L * dist (clampedSoilMoisture θ_low θ_high u) (clampedSoilMoisture θ_low θ_high v) :=
        hlip_on.dist_le_mul _ (clampedSoilMoisture_mem_Icc hlu u) _
          (clampedSoilMoisture_mem_Icc hlu v)
    _ ≤ L * (1 * dist u v) := by
        gcongr
        exact (lipschitzWith_clampedSoilMoisture θ_low θ_high).dist_le_mul u v
    _ = L * dist u v := by ring

/-- **Van Genuchten--Mualem `IsBoundedLipschitzConstitutive` theorem**: for physical soil parameters
($K_S > 0$, $\alpha > 0$, $n > 1$) and any compact strictly interior unsaturated moisture
subinterval $[\theta_{\mathrm{low}}, \theta_{\mathrm{high}}] \subset (\theta_r, \theta_S)$, the
clamped constitutive pair `(vanGenuchtenKClamped ..., vanGenuchtenHeadClamped ...)` is globally
bounded and globally Lipschitz on $\mathbb{R}$. -/
theorem isBoundedLipschitzConstitutive_vanGenuchtenClamped
    {K_S θ_r θ_S α n θ_low θ_high : ℝ}
    (hK_S : 0 < K_S) (hα : 0 < α) (hn : 1 < n)
    (hlow : θ_r < θ_low) (hlu : θ_low ≤ θ_high) (hhigh : θ_high < θ_S) :
    IsBoundedLipschitzConstitutive
      (vanGenuchtenKClamped K_S θ_r θ_S α n θ_low θ_high)
      (vanGenuchtenHeadClamped θ_r θ_S α n θ_low θ_high) where
  bdd_K := ⟨K_S, hK_S.le, fun u ↦ by
    have hb := vanGenuchtenKClamped_pos_and_le (θ_r := θ_r) (θ_S := θ_S) (α := α)
      (θ_low := θ_low) (θ_high := θ_high) hK_S hn u
    rw [abs_of_pos hb.1]
    exact hb.2⟩
  bdd_hm := ⟨|vanGenuchtenHead θ_r θ_S α n θ_low|, abs_nonneg _, fun u ↦ by
    have hθ : θ_r < θ_S := (hlow.trans_le hlu).trans hhigh
    have hIcc := clampedSoilMoisture_mem_Icc hlu u
    have hu_Ioc : clampedSoilMoisture θ_low θ_high u ∈ Set.Ioc θ_r θ_S :=
      ⟨hlow.trans_le hIcc.1, hIcc.2.trans hhigh.le⟩
    have hlow_Ioc : θ_low ∈ Set.Ioc θ_r θ_S := ⟨hlow, hlu.trans hhigh.le⟩
    have hle_zero : vanGenuchtenHeadClamped θ_r θ_S α n θ_low θ_high u ≤ 0 :=
      vanGenuchtenHead_nonpos hα hn hu_Ioc
    have hlow_le :
        vanGenuchtenHead θ_r θ_S α n θ_low ≤
          vanGenuchtenHeadClamped θ_r θ_S α n θ_low θ_high u :=
      (strictMonoOn_vanGenuchtenHead_Ioc hθ hα hn).monotoneOn hlow_Ioc hu_Ioc hIcc.1
    have hlow_nonpos : vanGenuchtenHead θ_r θ_S α n θ_low ≤ 0 :=
      vanGenuchtenHead_nonpos hα hn hlow_Ioc
    rw [abs_of_nonpos hle_zero, abs_of_nonpos hlow_nonpos]
    linarith⟩
  lip_K := by
    obtain ⟨L, hL⟩ := exists_lipschitzWith_comp_clamped
      (g := fun θ ↦ vanGenuchtenK K_S α n (vanGenuchtenHead θ_r θ_S α n θ)) hlow hlu hhigh
      fun θ hθ ↦ (contDiffAt_vanGenuchtenK_of_neg n hα
        (vanGenuchtenHead_neg hα hn hθ)).comp θ (contDiffAt_vanGenuchtenHead α hn hθ)
    exact ⟨L, hL⟩
  lip_hm := by
    obtain ⟨L, hL⟩ := exists_lipschitzWith_comp_clamped
      (g := vanGenuchtenHead θ_r θ_S α n) hlow hlu hhigh
      fun θ hθ ↦ contDiffAt_vanGenuchtenHead α hn hθ
    exact ⟨L, hL⟩

/-! ### 3. Example 4.1: Haverkamp Sand and Midpoint Derivative Jump -/

/-- Residual water content $\theta_r = 0.075$ in Example 4.1. -/
def ex1ThetaR : ℝ := 0.075

/-- Saturated water content $\theta_S = 0.287$ in Example 4.1. -/
def ex1ThetaS : ℝ := 0.287

/-- Van Genuchten parameter $\alpha = 0.036$ in Example 4.1. -/
def ex1Alpha : ℝ := 0.036

/-- Van Genuchten exponent $n = 1.56$ in Example 4.1. -/
def ex1N : ℝ := 1.56

/-- Saturated hydraulic conductivity $K_S = 0.00094\,\mathrm{cm/s}$ in Example 4.1. -/
def ex1KS : ℝ := 0.00094

/-- Root-uptake sink term $S = -700\,\mathrm{s}^{-1}$ in Example 4.1. -/
def ex1Sink : ℝ := -700

/-- Peridynamic horizon $\delta = 0.15$ in Example 4.1. -/
def ex1Delta : ℝ := 0.15

theorem ex1Delta_def : ex1Delta = 0.15 := rfl

/-- Spatial depth $Z = 30\,\mathrm{cm}$ in Example 4.1. -/
def ex1DepthZ : ℝ := 30

/-- Final simulation time $T = 60\,\mathrm{s}$ in Example 4.1. -/
def ex1FinalTime : ℝ := 60

theorem ex1FinalTime_def : ex1FinalTime = 60 := rfl

/-- Time step $\Delta t = 0.06\,\mathrm{s}$ in Example 4.1. -/
def ex1TimeStep : ℝ := 0.06

/-- Number of CGL collocation intervals $N = 100$ in Example 4.1. -/
def ex1CollocationN : ℕ := 100

/-- Concrete `IsBoundedLipschitzConstitutive` instance for the Haverkamp sand of Example 4.1
clamped to the unsaturated operating bracket $[0.1, 0.25] \subset (0.075, 0.287)$. -/
instance instIsBoundedLipschitzConstitutive_ex1Clamped :
    IsBoundedLipschitzConstitutive
      (vanGenuchtenKClamped ex1KS ex1ThetaR ex1ThetaS ex1Alpha ex1N 0.1 0.25)
      (vanGenuchtenHeadClamped ex1ThetaR ex1ThetaS ex1Alpha ex1N 0.1 0.25) :=
  isBoundedLipschitzConstitutive_vanGenuchtenClamped
    (by norm_num [ex1KS]) (by norm_num [ex1Alpha]) (by norm_num [ex1N])
    (by norm_num [ex1ThetaR]) (by norm_num) (by norm_num [ex1ThetaS])

/-- Top boundary moisture $\theta(0, t) = 0.2234 (1 - t / 60) + 0.1810 (t / 60)$ in Example 4.1. -/
noncomputable def ex1BoundaryTop (t : ℝ) : ℝ := 0.2234 * (1 - t / 60) + 0.1810 * (t / 60)

theorem ex1BoundaryTop_def (t : ℝ) :
    ex1BoundaryTop t = 0.2234 * (1 - t / 60) + 0.1810 * (t / 60) := rfl

/-- Bottom boundary moisture $\theta(Z, t) = 0.1386 (1 - t / 60) + 0.1174 (t / 60)$ in
Example 4.1. -/
noncomputable def ex1BoundaryBottom (t : ℝ) : ℝ := 0.1386 * (1 - t / 60) + 0.1174 * (t / 60)

theorem ex1BoundaryBottom_def (t : ℝ) :
    ex1BoundaryBottom t = 0.1386 * (1 - t / 60) + 0.1174 * (t / 60) := rfl

/-- Piecewise-affine initial moisture profile on the unit interval $[-1, 1]$ in Example 4.1. -/
noncomputable def ex1InitUnit (x : ℝ) : ℝ :=
  if x ≤ 0 then 0.1386 + 0.0594 * (x + 1) else 0.2234 + 0.0254 * (x - 1)

/-- Definitional formula for `ex1InitUnit`. -/
theorem ex1InitUnit_def (x : ℝ) :
    ex1InitUnit x =
      if x ≤ 0 then 0.1386 + 0.0594 * (x + 1) else 0.2234 + 0.0254 * (x - 1) := rfl

/-- Physical-depth initial moisture profile $\theta(z, 0) = \theta_{\mathrm{unit}}((30 - 2z) / 30)$
on $[0, 30]$ in Example 4.1. -/
noncomputable def ex1InitDepth (z : ℝ) : ℝ :=
  ex1InitUnit (soilDepthToUnit 30 z)

/-- Definitional formula for `ex1InitDepth`. -/
theorem ex1InitDepth_def (z : ℝ) : ex1InitDepth z = ex1InitUnit (soilDepthToUnit 30 z) := rfl

/-- Both affine branches of `ex1InitUnit` meet at value $0.198$ at the interface $x = 0$, giving
global continuity on $\mathbb{R}$ (and hence on $[-1, 1]$). -/
theorem continuous_ex1InitUnit : Continuous ex1InitUnit := by
  have heq : ex1InitUnit = fun x ↦
      min (0.1386 + 0.0594 * (x + 1)) (0.2234 + 0.0254 * (x - 1)) := by
    ext x
    rw [ex1InitUnit_def]
    split_ifs with hx
    · exact (min_eq_left (by linarith)).symm
    · exact (min_eq_right (by linarith [not_le.mp hx])).symm
  rw [heq]
  fun_prop

/-- Continuity of `ex1InitUnit` on $[-1, 1]$. -/
theorem continuousOn_ex1InitUnit : ContinuousOn ex1InitUnit (Set.Icc (-1 : ℝ) 1) :=
  continuous_ex1InitUnit.continuousOn

/-- Global continuity of `ex1InitDepth` (and hence continuity on $[0, 30]$). -/
theorem continuous_ex1InitDepth : Continuous ex1InitDepth := by
  have heq : ex1InitDepth = fun z ↦ ex1InitUnit ((30 - 2 * z) / 30) := rfl
  rw [heq]
  exact continuous_ex1InitUnit.comp (by fun_prop)

/-- Continuity of `ex1InitDepth` on $[0, 30]$. -/
theorem continuousOn_ex1InitDepth : ContinuousOn ex1InitDepth (Set.Icc (0 : ℝ) 30) :=
  continuous_ex1InitDepth.continuousOn

private lemma soilDepthToUnit_eq (Z z : ℝ) : soilDepthToUnit Z z = (Z - 2 * z) / Z :=
  rfl

/-- Top boundary compatibility at $t = 0$ in Example 4.1:
$\theta(0, 0) = \theta_{\mathrm{top}}(0) = 0.2234$. -/
theorem ex1InitDepth_zero_eq_boundaryTop :
    ex1InitDepth 0 = ex1BoundaryTop 0 ∧ ex1BoundaryTop 0 = 0.2234 := by
  simp only [ex1InitDepth_def, soilDepthToUnit_eq, ex1InitUnit_def, ex1BoundaryTop]
  norm_num

/-- Bottom boundary compatibility at $t = 0$ in Example 4.1:
$\theta(30, 0) = \theta_{\mathrm{bottom}}(0) = 0.1386$. -/
theorem ex1InitDepth_thirty_eq_boundaryBottom :
    ex1InitDepth 30 = ex1BoundaryBottom 0 ∧ ex1BoundaryBottom 0 = 0.1386 := by
  simp only [ex1InitDepth_def, soilDepthToUnit_eq, ex1InitUnit_def, ex1BoundaryBottom]
  norm_num

/-- Strict unsaturated moisture range for Example 4.1: on $[-1, 1]$,
$0.075 < \theta_{\mathrm{unit}}(x) < 0.287$. -/
theorem ex1InitUnit_mem_Ioo {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0.075 < ex1InitUnit x ∧ ex1InitUnit x < 0.287 := by
  rw [ex1InitUnit_def]
  split_ifs with hle
  · constructor <;> linarith [hx.1, hle]
  · constructor <;> linarith [hx.2, not_le.mp hle]

/-- Strict unsaturated moisture range in physical depth coordinates for Example 4.1: on $[0, 30]$,
$0.075 < \theta(z, 0) < 0.287$. -/
theorem ex1InitDepth_mem_Ioo {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 30) :
    0.075 < ex1InitDepth z ∧ ex1InitDepth z < 0.287 :=
  ex1InitUnit_mem_Ioo (soilDepthToUnit_mem_Icc (by norm_num : (0 : ℝ) < 30) hz)

/-- Left one-sided derivative of `ex1InitDepth` on $[0, 15]$ at the interface $z = 15$ equals
$-254 / 150000$. -/
theorem hasDerivWithinAt_ex1InitDepth_Icc_left :
    HasDerivWithinAt ex1InitDepth (-254 / 150000 : ℝ) (Set.Icc 0 15) 15 := by
  have hlin : HasDerivWithinAt (fun z : ℝ ↦ 0.2234 - (254 / 150000 : ℝ) * z)
      (-254 / 150000 : ℝ) (Set.Icc 0 15) 15 := by
    have hd : HasDerivAt (fun z : ℝ ↦ 0.2234 - (254 / 150000 : ℝ) * z)
        (0 - (254 / 150000 : ℝ) * 1) 15 :=
      (hasDerivAt_const (15 : ℝ) (0.2234 : ℝ)).sub
        ((hasDerivAt_id (15 : ℝ)).const_mul (254 / 150000 : ℝ))
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  refine hlin.congr (fun z hz ↦ ?_)
    (by norm_num [ex1InitDepth_def, soilDepthToUnit_eq, ex1InitUnit_def])
  rw [ex1InitDepth_def, soilDepthToUnit_eq, ex1InitUnit_def]
  rcases lt_or_eq_of_le hz.2 with hlt | rfl
  · have hpos : ¬((30 - 2 * z) / 30 ≤ (0 : ℝ)) := by linarith
    simp only [hpos, ↓reduceIte]
    ring
  · norm_num

/-- Right one-sided derivative of `ex1InitDepth` on $[15, 30]$ at the interface $z = 15$ equals
$-594 / 150000$. -/
theorem hasDerivWithinAt_ex1InitDepth_Icc_right :
    HasDerivWithinAt ex1InitDepth (-594 / 150000 : ℝ) (Set.Icc 15 30) 15 := by
  have hlin : HasDerivWithinAt (fun z : ℝ ↦ 0.2574 - (594 / 150000 : ℝ) * z)
      (-594 / 150000 : ℝ) (Set.Icc 15 30) 15 := by
    have hd : HasDerivAt (fun z : ℝ ↦ 0.2574 - (594 / 150000 : ℝ) * z)
        (0 - (594 / 150000 : ℝ) * 1) 15 :=
      (hasDerivAt_const (15 : ℝ) (0.2574 : ℝ)).sub
        ((hasDerivAt_id (15 : ℝ)).const_mul (594 / 150000 : ℝ))
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  refine hlin.congr (fun z hz ↦ ?_)
    (by norm_num [ex1InitDepth_def, soilDepthToUnit_eq, ex1InitUnit_def])
  rw [ex1InitDepth_def, soilDepthToUnit_eq, ex1InitUnit_def]
  have hnonpos : (30 - 2 * z) / 30 ≤ (0 : ℝ) := by linarith [hz.1]
  simp only [hnonpos, ↓reduceIte]
  ring

/-- **First-derivative discontinuity at $z = Z / 2 = 15$ in Example 4.1**: `ex1InitDepth` is not
differentiable at $z = 15$ because its left and right derivatives ($-254 / 150000$ vs
$-594 / 150000$) do not agree. -/
theorem not_differentiableAt_ex1InitDepth_fifteen :
    ¬DifferentiableAt ℝ ex1InitDepth 15 := by
  intro hdiff
  have hd_left := hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Icc 0 15)
  have hd_right := hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Icc 15 30)
  have hu_left : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 15) 15 :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 15) 15 ⟨by norm_num, le_rfl⟩
  have hu_right : UniqueDiffWithinAt ℝ (Set.Icc (15 : ℝ) 30) 15 :=
    uniqueDiffOn_Icc (by norm_num : (15 : ℝ) < 30) 15 ⟨le_rfl, by norm_num⟩
  have heq_left := hu_left.eq_deriv _ hd_left hasDerivWithinAt_ex1InitDepth_Icc_left
  have heq_right := hu_right.eq_deriv _ hd_right hasDerivWithinAt_ex1InitDepth_Icc_right
  linarith

/-! ### 4. Example 4.2: Hills Berino Loamy Fine Sand Smooth Periodic Profile -/

/-- Residual water content $\theta_r = 0.0286$ in Example 4.2. -/
def ex2ThetaR : ℝ := 0.0286

/-- Saturated water content $\theta_S = 0.3658$ in Example 4.2. -/
def ex2ThetaS : ℝ := 0.3658

/-- Van Genuchten parameter $\alpha = 0.028$ in Example 4.2. -/
def ex2Alpha : ℝ := 0.028

/-- Van Genuchten exponent $n = 2.2390$ in Example 4.2. -/
def ex2N : ℝ := 2.2390

/-- Saturated hydraulic conductivity $K_S = 0.0063\,\mathrm{cm/s}$ in Example 4.2. -/
def ex2KS : ℝ := 0.0063

/-- Root-uptake sink term $S = -1000\,\mathrm{s}^{-1}$ in Example 4.2. -/
def ex2Sink : ℝ := -1000

/-- Peridynamic horizon $\delta = 0.15$ in Example 4.2. -/
def ex2Delta : ℝ := 0.15

/-- Spatial depth $Z = 30\,\mathrm{cm}$ in Example 4.2. -/
def ex2DepthZ : ℝ := 30

/-- Final simulation time $T = 60\,\mathrm{s}$ in Example 4.2. -/
def ex2FinalTime : ℝ := 60

/-- Time step $\Delta t = 0.06\,\mathrm{s}$ in Example 4.2. -/
def ex2TimeStep : ℝ := 0.06

/-- Number of CGL collocation intervals $N = 100$ in Example 4.2. -/
def ex2CollocationN : ℕ := 100

/-- Concrete `IsBoundedLipschitzConstitutive` instance for the Hills Berino loamy fine sand of
Example 4.2 clamped to the unsaturated operating bracket $[0.05, 0.3] \subset (0.0286, 0.3658)$. -/
instance instIsBoundedLipschitzConstitutive_ex2Clamped :
    IsBoundedLipschitzConstitutive
      (vanGenuchtenKClamped ex2KS ex2ThetaR ex2ThetaS ex2Alpha ex2N 0.05 0.3)
      (vanGenuchtenHeadClamped ex2ThetaR ex2ThetaS ex2Alpha ex2N 0.05 0.3) :=
  isBoundedLipschitzConstitutive_vanGenuchtenClamped
    (by norm_num [ex2KS]) (by norm_num [ex2Alpha]) (by norm_num [ex2N])
    (by norm_num [ex2ThetaR]) (by norm_num) (by norm_num [ex2ThetaS])

/-- Top boundary moisture $\theta(0, t) = 0.2646 (1 - t / 60) + 0.1972 (t / 60)$ in Example 4.2. -/
noncomputable def ex2BoundaryTop (t : ℝ) : ℝ := 0.2646 * (1 - t / 60) + 0.1972 * (t / 60)

theorem ex2BoundaryTop_def (t : ℝ) :
    ex2BoundaryTop t = 0.2646 * (1 - t / 60) + 0.1972 * (t / 60) := rfl

/-- Bottom boundary moisture $\theta(Z, t) = 0.1298 (1 - t / 60) + 0.0960 (t / 60)$ in
Example 4.2. -/
noncomputable def ex2BoundaryBottom (t : ℝ) : ℝ := 0.1298 * (1 - t / 60) + 0.0960 * (t / 60)

theorem ex2BoundaryBottom_def (t : ℝ) :
    ex2BoundaryBottom t = 0.1298 * (1 - t / 60) + 0.0960 * (t / 60) := rfl

/-- Smooth periodic cosine initial moisture profile on $[-1, 1]$ in Example 4.2:
$\theta_{\mathrm{unit}}(x) = -0.0674 \cos(((x + 1) / 2)\pi) + 0.1972$. -/
noncomputable def ex2InitUnit (x : ℝ) : ℝ :=
  -0.0674 * Real.cos ((x + 1) / 2 * Real.pi) + 0.1972

/-- Definitional formula for `ex2InitUnit`. -/
theorem ex2InitUnit_def (x : ℝ) :
    ex2InitUnit x = -0.0674 * Real.cos ((x + 1) / 2 * Real.pi) + 0.1972 := by
  rfl

/-- Physical-depth initial moisture profile $\theta(z, 0) = \theta_{\mathrm{unit}}((30 - 2z) / 30)$
on $[0, 30]$ in Example 4.2. -/
noncomputable def ex2InitDepth (z : ℝ) : ℝ :=
  ex2InitUnit (soilDepthToUnit 30 z)

/-- Definitional formula for `ex2InitDepth`. -/
theorem ex2InitDepth_def (z : ℝ) :
    ex2InitDepth z = ex2InitUnit (soilDepthToUnit 30 z) := by
  rfl

/-- $C^\infty$ smoothness of `ex2InitUnit` on $\mathbb{R}$. -/
theorem contDiff_ex2InitUnit : ContDiff ℝ ⊤ ex2InitUnit := by
  have heq : ex2InitUnit = fun x ↦ -0.0674 * Real.cos ((x + 1) / 2 * Real.pi) + 0.1972 :=
    funext ex2InitUnit_def
  rw [heq]
  fun_prop

/-- $C^\infty$ smoothness of `ex2InitDepth` on $\mathbb{R}$. -/
theorem contDiff_ex2InitDepth : ContDiff ℝ ⊤ ex2InitDepth := by
  have heq : ex2InitDepth = fun z ↦ ex2InitUnit ((30 - 2 * z) / 30) := rfl
  rw [heq]
  exact contDiff_ex2InitUnit.comp (by fun_prop)

/-- Periodicity of `ex2InitUnit` with period $4$. -/
theorem periodic_ex2InitUnit : Function.Periodic ex2InitUnit 4 := by
  intro x
  rw [ex2InitUnit_def, ex2InitUnit_def]
  have hang : (x + 4 + 1) / 2 * Real.pi = (x + 1) / 2 * Real.pi + 2 * Real.pi := by ring
  rw [hang, Real.cos_add_two_pi]

/-- Periodicity of `ex2InitDepth` with spatial period $2Z = 60$. -/
theorem periodic_ex2InitDepth : Function.Periodic ex2InitDepth 60 := by
  intro z
  rw [ex2InitDepth_def, ex2InitDepth_def]
  have hshift : soilDepthToUnit 30 (z + 60) = soilDepthToUnit 30 z - 4 := by
    rw [soilDepthToUnit_eq, soilDepthToUnit_eq]
    ring
  rw [hshift]
  simpa using (periodic_ex2InitUnit (soilDepthToUnit 30 z - 4)).symm

/-- Top boundary compatibility at $t = 0$ in Example 4.2:
$\theta(0, 0) = \theta_{\mathrm{top}}(0) = 0.2646$. -/
theorem ex2InitDepth_zero_eq_boundaryTop :
    ex2InitDepth 0 = ex2BoundaryTop 0 ∧ ex2BoundaryTop 0 = 0.2646 := by
  simp only [ex2InitDepth_def, soilDepthToUnit_eq, ex2InitUnit_def, ex2BoundaryTop]
  have harg : ((30 - 2 * (0 : ℝ)) / 30 + 1) / 2 * Real.pi = Real.pi := by ring
  rw [harg, Real.cos_pi]
  norm_num

/-- Bottom boundary compatibility at $t = 0$ in Example 4.2:
$\theta(30, 0) = \theta_{\mathrm{bottom}}(0) = 0.1298$. -/
theorem ex2InitDepth_thirty_eq_boundaryBottom :
    ex2InitDepth 30 = ex2BoundaryBottom 0 ∧ ex2BoundaryBottom 0 = 0.1298 := by
  simp only [ex2InitDepth_def, soilDepthToUnit_eq, ex2InitUnit_def, ex2BoundaryBottom]
  have harg : ((30 - 2 * (30 : ℝ)) / 30 + 1) / 2 * Real.pi = 0 := by ring
  rw [harg, Real.cos_zero]
  norm_num

/-- Strict unsaturated moisture range for Example 4.2: for every $x \in \mathbb{R}$ (and in
particular on $[-1, 1]$), $0.0286 < \theta_{\mathrm{unit}}(x) < 0.3658$. -/
theorem ex2InitUnit_mem_Ioo (x : ℝ) :
    0.0286 < ex2InitUnit x ∧ ex2InitUnit x < 0.3658 := by
  rw [ex2InitUnit_def]
  have hcos_lo : -1 ≤ Real.cos ((x + 1) / 2 * Real.pi) := Real.neg_one_le_cos _
  have hcos_hi : Real.cos ((x + 1) / 2 * Real.pi) ≤ 1 := Real.cos_le_one _
  constructor <;> linarith

/-- Strict unsaturated moisture range in physical depth coordinates for Example 4.2: for every
$z \in \mathbb{R}$ (and in particular on $[0, 30]$), $0.0286 < \theta(z, 0) < 0.3658$. -/
theorem ex2InitDepth_mem_Ioo (z : ℝ) :
    0.0286 < ex2InitDepth z ∧ ex2InitDepth z < 0.3658 :=
  ex2InitUnit_mem_Ioo (soilDepthToUnit 30 z)

end Papers.arxiv_2401_00171

end
