module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mahdi, Jan Sieber, Krasimira
   Tsaneva-Atanasova, "Alpha-Delta Transitions in Cortical Rhythms as grazing bifurcations",
   arXiv:2411.16449, https://arxiv.org/abs/2411.16449. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16449.Nondimensional

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibrium Analysis, Critical Bifurcation Thresholds, and Singular Limit Classification

This module formalizes Section 3.3 of Mahdi, Sieber,
and Tsaneva-Atanasova (`arXiv:2411.16449`):
1. Six-dimensional phase-space vector field `nondimPhaseField`, smooth equilibrium equations
   `\eqref{xeqy1}`–`\eqref{xeqy3}`, and equivalence with constant solutions of `IsNondimSolution`.
2. Critical bifurcation values $G_1, G_2, G_3, G_4$ (`\eqref{def:g1g3}`, `\eqref{def:g2g4}`),
   general ordering $0 < G_1 < G_3$ and $0 < G_2 < G_4$, baseline rational values, and the
   piecewise-constant Heaviside equilibrium map $\mathrm{rhs}_0(y_1)$ (`\eqref{y1piecewise}`)
   across all nine $(G, y_1)$ cells together with singular limit convergence as $\epsilon \to 0^+$.
3. Complete equilibrium and pseudo-equilibrium classification across $I_1, I_2, I_3, I_4$
   (`Table 3` / `\label{tab:xeqresults}`): exact existence equivalences for $y_{\mathrm{eq}_1}$,
   $y_{\mathrm{eq}_2}$, $y_{\mathrm{eq}_3}$, $y_{\mathrm{eq}_4}^{(I_2)}$, and
   $y_{\mathrm{eq}_4}^{(I_3)}$, complete classification, and existence of genuine smooth
   finite-$\epsilon$ equilibria near every singular branch via the Intermediate Value Theorem.
4. Positive lower bounds `\eqref{smallthresh:ylowbd}` excluding small-$y_1$ equilibria when
   excitatory thresholds scale as $y_{0,1}, y_{0,3} = O(\epsilon)$.

## Main declarations

* `Papers.arxiv_2411_16449.nondimPhaseField`,
  `Papers.arxiv_2411_16449.IsSmoothEquilibrium`,
  `Papers.arxiv_2411_16449.isNondimSolution_const_iff_isSmoothEquilibrium`,
  `Papers.arxiv_2411_16449.nondimPhaseField_eq_zero_iff`.
* `Papers.arxiv_2411_16449.critG1`, `Papers.arxiv_2411_16449.critG2`,
  `Papers.arxiv_2411_16449.critG3`, `Papers.arxiv_2411_16449.critG4`,
  `Papers.arxiv_2411_16449.critG1_lt_critG3`, `Papers.arxiv_2411_16449.critG2_lt_critG4`,
  `Papers.arxiv_2411_16449.nondimBaseline_critG_eq`,
  `Papers.arxiv_2411_16449.nondimBaseline_critG_strictMono`,
  `Papers.arxiv_2411_16449.erratum_fig5_parameter_regime_counterexample`.
* `Papers.arxiv_2411_16449.rhs0`, `Papers.arxiv_2411_16449.tendsto_smoothRhs_nhdsGT_zero`.
* `Papers.arxiv_2411_16449.IsLimitingEquilibrium`, `Papers.arxiv_2411_16449.eqLow`,
  `Papers.arxiv_2411_16449.eqSaddle`, `Papers.arxiv_2411_16449.eqHigh`,
  `Papers.arxiv_2411_16449.eqHopfPseudo`, `Papers.arxiv_2411_16449.eqMidStable`,
  `Papers.arxiv_2411_16449.isLimitingEquilibrium_complete`,
  `Papers.arxiv_2411_16449.isLimitingEquilibrium_table3_classification`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_of_signChange`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqLow`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqSaddle`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqHigh`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqHopfPseudo`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqMidStable`.
* `Papers.arxiv_2411_16449.smallthresh_lower_bounds`,
  `Papers.arxiv_2411_16449.smallthresh_y1_lower_bound`.

## Source correspondence

* `main.tex`, Section 3.3:
  - Smooth equilibrium equations `\eqref{xeqy1}`–`\eqref{xeqy3}`: `IsSmoothEquilibrium`.
  - Heaviside equilibrium equation `\eqref{y1piecewise}`: `rhs0`.
  - Critical parameters `\eqref{def:g1g3}` and `\eqref{def:g2g4}`: `critG1`–`critG4`.
  - Table 3: `IsLimitingEquilibrium`, `eqLow`–`eqMidStable`,
    `isLimitingEquilibrium_complete`, `isLimitingEquilibrium_table3_classification`.
  - Small-threshold bounds `\eqref{smallthresh:ylowbd}`: `smallthresh_lower_bounds`,
    `smallthresh_y1_lower_bound`.

## Formalization Notes

* In Section 3.4 prose describing Figure 5(b,c), the representative alpha and delta points are
  written as `(b*, G) = (0.4, 0.14)` and `(0.4, 0.16)`, whereas the Figure 5 caption gives
  `(b*, G) = (0.4, 1.4)` and `(0.4, 1.6)`. At `b* = 0.4`, `G₁ > 1.2`, so `G = 0.14` and
  `G = 0.16` lie in the pre-Hopf steady-state regime `I₁ = (0, G₁)`
  (`erratum_fig5_parameter_regime_counterexample`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2411_16449

/-! ### 0. Field Accessors for Valid Parameter Configurations -/

theorem NondimParams.IsValid.G_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.G := h.1
theorem NondimParams.IsValid.bStar_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.bStar := h.2.1
theorem NondimParams.IsValid.alpha2_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.alpha2 :=
  h.2.2.1
theorem NondimParams.IsValid.alpha4_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.alpha4 :=
  h.2.2.2.1
theorem NondimParams.IsValid.y01_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.y01 :=
  h.2.2.2.2.1
theorem NondimParams.IsValid.y02_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.y02 :=
  h.2.2.2.2.2.1
theorem NondimParams.IsValid.y03_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.y03 :=
  h.2.2.2.2.2.2.1
theorem NondimParams.IsValid.y03_lt_y02 {Q : NondimParams} (h : Q.IsValid) : Q.y03 < Q.y02 :=
  h.2.2.2.2.2.2.2.1
theorem NondimParams.IsValid.a1_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.a1 :=
  h.2.2.2.2.2.2.2.2.1
theorem NondimParams.IsValid.a2_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.a2 :=
  h.2.2.2.2.2.2.2.2.2.1
theorem NondimParams.IsValid.a3_pos {Q : NondimParams} (h : Q.IsValid) : 0 < Q.a3 :=
  h.2.2.2.2.2.2.2.2.2.2

private lemma mul_left_le_iff₀ {a b c : ℝ} (ha : 0 < a) : a * b ≤ c ↔ b ≤ c / a := by
  rw [mul_comm, le_div_iff₀ ha]

private lemma mul_left_lt_iff₀ {a b c : ℝ} (ha : 0 < a) : a * b < c ↔ b < c / a := by
  rw [mul_comm, lt_div_iff₀ ha]

private lemma div_le_mul_left_iff₀ {a b c : ℝ} (hb : 0 < b) : a / b ≤ c ↔ a ≤ b * c := by
  rw [div_le_iff₀ hb, mul_comm]

private lemma div_lt_mul_left_iff₀ {a b c : ℝ} (hb : 0 < b) : a / b < c ↔ a < b * c := by
  rw [div_lt_iff₀ hb, mul_comm]

private lemma dimlessSigm_mono {δ : ℝ} (hδ : 0 < δ) {x y : ℝ} (h : x ≤ y) :
    dimlessSigm δ x ≤ dimlessSigm δ y := by
  rw [dimlessSigm_def, dimlessSigm_def]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (add_le_add_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hδ.le)) 1)

/-! ### 1. Smooth Equilibria and Phase-Space Vector Field -/

/-- Six-dimensional first-order phase-space vector field `(y, v) ↦ (v, y'')` for the zero-input
dimensionless Jansen–Rit model `\eqref{nondimwitheps}` on `Fin 6 → ℝ`, where indices `0, 1, 2`
represent `(y₁, y₂, y₃)` and indices `3, 4, 5` represent `(v₁, v₂, v₃)`. -/
noncomputable def nondimPhaseField (Q : NondimParams) (ε : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![x 3,
    x 4,
    x 5,
    (2 / Q.G) * dimlessSigm (ε / Q.a1) (x 2 - x 1 - Q.y01) - 2 * x 3 - x 0,
    2 * Q.bStar * Q.alpha4 * dimlessSigm (ε / Q.a2) (x 0 - Q.y02) -
      2 * Q.bStar * x 4 - Q.bStar ^ 2 * x 1,
    (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (x 0 - Q.y03) - 2 * x 5 - x 2]

theorem nondimPhaseField_def (Q : NondimParams) (ε : ℝ) (x : Fin 6 → ℝ) :
    nondimPhaseField Q ε x =
      ![x 3,
        x 4,
        x 5,
        (2 / Q.G) * dimlessSigm (ε / Q.a1) (x 2 - x 1 - Q.y01) - 2 * x 3 - x 0,
        2 * Q.bStar * Q.alpha4 * dimlessSigm (ε / Q.a2) (x 0 - Q.y02) -
          2 * Q.bStar * x 4 - Q.bStar ^ 2 * x 1,
        (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (x 0 - Q.y03) - 2 * x 5 - x 2] := rfl

/-- Smooth equilibrium algebraic equations `\eqref{xeqy1}`–`\eqref{xeqy3}` for the zero-input
dimensionless Jansen–Rit system at sigmoid scale `ε`. -/
def IsSmoothEquilibrium (Q : NondimParams) (ε y1 y2 y3 : ℝ) : Prop :=
  y1 = (2 / Q.G) * dimlessSigm (ε / Q.a1) (y3 - y2 - Q.y01) ∧
  y2 = (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) ∧
  y3 = (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03)

theorem isSmoothEquilibrium_def (Q : NondimParams) (ε y1 y2 y3 : ℝ) :
    IsSmoothEquilibrium Q ε y1 y2 y3 =
      (y1 = (2 / Q.G) * dimlessSigm (ε / Q.a1) (y3 - y2 - Q.y01) ∧
       y2 = (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) ∧
       y3 = (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03)) := rfl

@[simp, grind =]
theorem isSmoothEquilibrium_iff {Q : NondimParams} {ε y1 y2 y3 : ℝ} :
    IsSmoothEquilibrium Q ε y1 y2 y3 ↔
      y1 = (2 / Q.G) * dimlessSigm (ε / Q.a1) (y3 - y2 - Q.y01) ∧
      y2 = (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) ∧
      y3 = (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03) := Iff.rfl

/-- Constant functions `(y₁, y₂, y₃)` solve the zero-input dimensionless ODE system
`IsNondimSolution` if and only if `(y₁, y₂, y₃)` satisfies `IsSmoothEquilibrium`. -/
theorem isNondimSolution_const_iff_isSmoothEquilibrium {Q : NondimParams} (hQ : Q.IsValid)
    (ε y1 y2 y3 : ℝ) :
    IsNondimSolution Q ε (fun _ ↦ 0) (fun _ ↦ y1) (fun _ ↦ y2) (fun _ ↦ y3) ↔
      IsSmoothEquilibrium Q ε y1 y2 y3 := by
  have hb : Q.bStar ≠ 0 := hQ.bStar_pos.ne'
  rw [isNondimSolution_def, isSmoothEquilibrium_iff]
  constructor
  · rintro ⟨v1, v2, v3, h⟩
    have h0 := h 0
    have hv1 : v1 0 = 0 := h0.1.unique (hasDerivAt_const (0 : ℝ) y1)
    have hv2 : v2 0 = 0 := h0.2.1.unique (hasDerivAt_const (0 : ℝ) y2)
    have hv3 : v3 0 = 0 := h0.2.2.1.unique (hasDerivAt_const (0 : ℝ) y3)
    have hd1 : ∀ τ : ℝ, 0 = v1 τ := fun τ ↦ ((h τ).1.unique (hasDerivAt_const τ y1)).symm
    have hd2 : ∀ τ : ℝ, 0 = v2 τ := fun τ ↦ ((h τ).2.1.unique (hasDerivAt_const τ y2)).symm
    have hd3 : ∀ τ : ℝ, 0 = v3 τ := fun τ ↦ ((h τ).2.2.1.unique (hasDerivAt_const τ y3)).symm
    have h1' : (2 / Q.G) * dimlessSigm (ε / Q.a1) (y3 - y2 - Q.y01) - 2 * v1 0 - y1 = 0 :=
      (h0.2.2.2.1.congr_of_eventuallyEq (Eventually.of_forall hd1)).unique
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h2' : 2 * Q.bStar * Q.alpha4 * dimlessSigm (ε / Q.a2) (y1 - Q.y02) -
        2 * Q.bStar * v2 0 - Q.bStar ^ 2 * y2 = 0 :=
      (h0.2.2.2.2.1.congr_of_eventuallyEq (Eventually.of_forall hd2)).unique
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h3' : 0 / Q.G + (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03) -
        2 * v3 0 - y3 = 0 :=
      (h0.2.2.2.2.2.congr_of_eventuallyEq (Eventually.of_forall hd3)).unique
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [hv1, mul_zero, sub_zero, sub_eq_zero, eq_comm] at h1'
    rw [hv2, mul_zero, sub_zero, sub_eq_zero] at h2'
    rw [hv3, zero_div, zero_add, mul_zero, sub_zero, sub_eq_zero, eq_comm] at h3'
    refine ⟨h1', ?_, h3'⟩
    have hmul : Q.bStar ^ 2 * y2 = Q.bStar ^ 2 *
        ((2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02)) := by
      rw [← h2']
      field_simp [hb]
    exact mul_left_cancel₀ (pow_ne_zero 2 hb) hmul
  · rintro ⟨hy1, hy2, hy3⟩
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun τ ↦ ?_⟩
    refine ⟨hasDerivAt_const τ y1, hasDerivAt_const τ y2, hasDerivAt_const τ y3, ?_, ?_, ?_⟩
    · refine (hasDerivAt_const τ (0 : ℝ)).congr_deriv ?_
      change (0 : ℝ) = (2 / Q.G) * dimlessSigm (ε / Q.a1) (y3 - y2 - Q.y01) - 2 * 0 - y1
      linarith
    · refine (hasDerivAt_const τ (0 : ℝ)).congr_deriv ?_
      change (0 : ℝ) = 2 * Q.bStar * Q.alpha4 * dimlessSigm (ε / Q.a2) (y1 - Q.y02) -
        2 * Q.bStar * 0 - Q.bStar ^ 2 * y2
      rw [hy2]
      field_simp [hb]
      ring
    · refine (hasDerivAt_const τ (0 : ℝ)).congr_deriv ?_
      change (0 : ℝ) = 0 / Q.G + (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03) -
        2 * 0 - y3
      rw [zero_div]
      linarith

/-- Smooth equilibrium vanishing condition on `Fin 6 → ℝ` (`nondimPhaseField Q ε x = 0`). -/
theorem nondimPhaseField_eq_zero_iff {Q : NondimParams} (hQ : Q.IsValid) (ε : ℝ)
    (x : Fin 6 → ℝ) :
    nondimPhaseField Q ε x = 0 ↔
      x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ IsSmoothEquilibrium Q ε (x 0) (x 1) (x 2) := by
  have hb : Q.bStar ≠ 0 := hQ.bStar_pos.ne'
  rw [nondimPhaseField_def, isSmoothEquilibrium_iff, funext_iff]
  constructor
  · intro h
    have hx3 : x 3 = 0 := by simpa using h 0
    have hx4 : x 4 = 0 := by simpa using h 1
    have hx5 : x 5 = 0 := by simpa using h 2
    have h1 : (2 / Q.G) * dimlessSigm (ε / Q.a1) (x 2 - x 1 - Q.y01) - 2 * x 3 - x 0 = 0 := by
      simpa using h 3
    have h2 : 2 * Q.bStar * Q.alpha4 * dimlessSigm (ε / Q.a2) (x 0 - Q.y02) -
        2 * Q.bStar * x 4 - Q.bStar ^ 2 * x 1 = 0 := by
      simpa using h 4
    have h3 : (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (x 0 - Q.y03) - 2 * x 5 - x 2 = 0 := by
      simpa using h 5
    rw [hx3, mul_zero, sub_zero, sub_eq_zero, eq_comm] at h1
    rw [hx4, mul_zero, sub_zero, sub_eq_zero] at h2
    rw [hx5, mul_zero, sub_zero, sub_eq_zero, eq_comm] at h3
    refine ⟨hx3, hx4, hx5, h1, ?_, h3⟩
    have hmul : Q.bStar ^ 2 * x 1 = Q.bStar ^ 2 *
        ((2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (x 0 - Q.y02)) := by
      rw [← h2]
      field_simp [hb]
    exact mul_left_cancel₀ (pow_ne_zero 2 hb) hmul
  · rintro ⟨hx3, hx4, hx5, hy0, hy1, hy2⟩ i
    fin_cases i
    · simp [hx3]
    · simp [hx4]
    · simp [hx5]
    · simp [hx3]; linarith
    · simp [hx4, hy1]; field_simp [hb]; ring
    · simp [hx5]; linarith

/-! ### 2. Critical Bifurcation Thresholds `G₁, G₂, G₃, G₄` and Heaviside Limit `Rhs₀` -/

/-- First critical parameter `G₁ = α₂ b* / (α₄ + y_{0,1} b* / 2)` (Hopf bifurcation threshold
`\eqref{def:g1g3}` in the singular limit). -/
noncomputable def critG1 (Q : NondimParams) : ℝ :=
  Q.alpha2 * Q.bStar / (Q.alpha4 + Q.y01 * Q.bStar / 2)

theorem critG1_def (Q : NondimParams) :
    critG1 Q = Q.alpha2 * Q.bStar / (Q.alpha4 + Q.y01 * Q.bStar / 2) := rfl

/-- Second critical parameter `G₂ = 2 / y_{0,2}` (upper Hopf bifurcation threshold
`\eqref{def:g2g4}` in the singular limit). -/
noncomputable def critG2 (Q : NondimParams) : ℝ :=
  2 / Q.y02

theorem critG2_def (Q : NondimParams) : critG2 Q = 2 / Q.y02 := rfl

/-- Third critical parameter `G₃ = 2 α₂ / y_{0,1}` (excitatory activation cutoff threshold
`\eqref{def:g1g3}` in the singular limit). -/
noncomputable def critG3 (Q : NondimParams) : ℝ :=
  2 * Q.alpha2 / Q.y01

theorem critG3_def (Q : NondimParams) : critG3 Q = 2 * Q.alpha2 / Q.y01 := rfl

/-- Fourth critical parameter `G₄ = 2 / y_{0,3}` (pyramidal corner threshold `\eqref{def:g2g4}`
in the singular limit). -/
noncomputable def critG4 (Q : NondimParams) : ℝ :=
  2 / Q.y03

theorem critG4_def (Q : NondimParams) : critG4 Q = 2 / Q.y03 := rfl

theorem critG1_pos {Q : NondimParams} (hQ : Q.IsValid) : 0 < critG1 Q := by
  have hb := hQ.bStar_pos; have hα2 := hQ.alpha2_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  rw [critG1_def]
  positivity

theorem critG2_pos {Q : NondimParams} (hQ : Q.IsValid) : 0 < critG2 Q := by
  have hy02 := hQ.y02_pos
  rw [critG2_def]
  positivity

theorem critG3_pos {Q : NondimParams} (hQ : Q.IsValid) : 0 < critG3 Q := by
  have hα2 := hQ.alpha2_pos; have hy01 := hQ.y01_pos
  rw [critG3_def]
  positivity

theorem critG4_pos {Q : NondimParams} (hQ : Q.IsValid) : 0 < critG4 Q := by
  have hy03 := hQ.y03_pos
  rw [critG4_def]
  positivity

/-- Under `Q.IsValid`, `0 < G₁ < G₃` always holds (`\eqref{def:g1g3}`). -/
theorem critG1_lt_critG3 {Q : NondimParams} (hQ : Q.IsValid) : critG1 Q < critG3 Q := by
  have hb := hQ.bStar_pos; have hα2 := hQ.alpha2_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  rw [critG1_def, critG3_def, ← sub_pos]
  have hden1 : 0 < Q.alpha4 + Q.y01 * Q.bStar / 2 := by positivity
  have hdiff : 2 * Q.alpha2 / Q.y01 - Q.alpha2 * Q.bStar / (Q.alpha4 + Q.y01 * Q.bStar / 2) =
      2 * Q.alpha2 * Q.alpha4 / (Q.y01 * (Q.alpha4 + Q.y01 * Q.bStar / 2)) := by
    field_simp [hy01.ne', hden1.ne']
    ring
  rw [hdiff]
  positivity

/-- Under `Q.IsValid` (`y_{0,3} < y_{0,2}`), `0 < G₂ < G₄` always holds (`\eqref{def:g2g4}`). -/
theorem critG2_lt_critG4 {Q : NondimParams} (hQ : Q.IsValid) : critG2 Q < critG4 Q := by
  rw [critG2_def, critG4_def]
  exact div_lt_div_of_pos_left zero_lt_two hQ.y03_pos hQ.y03_lt_y02

/-- Exact rational values of the four critical parameters `(G₁, G₂, G₃, G₄)` at
`nondimBaseline`. -/
theorem nondimBaseline_critG_eq :
    critG1 nondimBaseline = 792 / 535 ∧
    critG2 nondimBaseline = 99 / 16 ∧
    critG3 nondimBaseline = 99 / 5 ∧
    critG4 nondimBaseline = 99 / 4 := by
  obtain ⟨hy01, hy02, hy03⟩ := nondimBaseline_thresholds
  have hb : nondimBaseline.bStar = 1 / 2 := by
    rw [nondimBaseline_def, NondimParams.ofDimensional_bStar, jansenRitBaseline_def]
    norm_num
  have hα2 : nondimBaseline.alpha2 = 8 / 10 := by
    rw [nondimBaseline_def, NondimParams.ofDimensional_alpha2, jansenRitBaseline_def]
  have hα4 : nondimBaseline.alpha4 = 1 / 4 := by
    rw [nondimBaseline_def, NondimParams.ofDimensional_alpha4, jansenRitBaseline_def]
  rw [critG1_def, critG2_def, critG3_def, critG4_def, hy01, hy02, hy03, hb, hα2, hα4]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- On `nondimBaseline`, the four critical thresholds strictly satisfy
`0 < G₁ < G₂ < G₃ < G₄`, verifying non-vacuity of the Table 3 regime ordering. -/
theorem nondimBaseline_critG_strictMono :
    0 < critG1 nondimBaseline ∧
    critG1 nondimBaseline < critG2 nondimBaseline ∧
    critG2 nondimBaseline < critG3 nondimBaseline ∧
    critG3 nondimBaseline < critG4 nondimBaseline := by
  obtain ⟨h1, h2, h3, h4⟩ := nondimBaseline_critG_eq
  rw [h1, h2, h3, h4]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample for the Section 3.4 prose coordinates `(b*, G) = (0.4, 0.14)` and `(0.4, 0.16)`
versus the Figure 5 caption coordinates `(0.4, 1.4)` and `(0.4, 1.6)`: for any valid parameter
configuration with `b* = 2 / 5`, `α₂ = 8 / 10`, `α₄ = 1 / 4`, and `y_{0,1} ≤ 1 / 10`, the Hopf
threshold satisfies `G₁ > 1.2`, so `G = 0.14` and `G = 0.16` lie strictly below Hopf onset in
`I₁ = (0, G₁)`, whereas `G = 1.4` and `G = 1.6` lie above `G₁`. -/
theorem erratum_fig5_parameter_regime_counterexample {Q : NondimParams} (hQ : Q.IsValid)
    (hb : Q.bStar = 2 / 5) (hα2 : Q.alpha2 = 8 / 10) (hα4 : Q.alpha4 = 1 / 4)
    (hy01 : Q.y01 ≤ 1 / 10) :
    (14 / 100 : ℝ) < critG1 Q ∧ (16 / 100 : ℝ) < critG1 Q ∧
      critG1 Q < 14 / 10 ∧ critG1 Q < 16 / 10 := by
  have hy01_pos := hQ.y01_pos
  rw [critG1_def, hb, hα2, hα4]
  have hden_pos : 0 < (1 / 4 : ℝ) + Q.y01 * (2 / 5) / 2 := by positivity
  have hden_le : (1 / 4 : ℝ) + Q.y01 * (2 / 5) / 2 ≤ 27 / 100 := by linarith
  have hden_gt : (1 / 4 : ℝ) < (1 / 4 : ℝ) + Q.y01 * (2 / 5) / 2 := by linarith
  have hlo : (32 / 27 : ℝ) ≤ (8 / 10 * (2 / 5)) / ((1 / 4 : ℝ) + Q.y01 * (2 / 5) / 2) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hhi : (8 / 10 * (2 / 5)) / ((1 / 4 : ℝ) + Q.y01 * (2 / 5) / 2) < 32 / 25 := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Heaviside step function `H(x) = 1` if `x > 0` else `0`. -/
noncomputable def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

theorem heaviside_def (x : ℝ) : heaviside x = if 0 < x then 1 else 0 := rfl

@[simp]
theorem heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  simp [heaviside_def, hx]

@[simp]
theorem heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 := by
  simp [heaviside_def, hx]

/-- Smooth equilibrium right-hand side `Rhs_ε(y₁)` obtained by substituting `y₂(y₁)` and `y₃(y₁)`
into `S_{ε/a₁}(y₃ - y₂ - y_{0,1})`. -/
noncomputable def smoothRhs (Q : NondimParams) (ε y1 : ℝ) : ℝ :=
  dimlessSigm (ε / Q.a1)
    ((2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03) -
     (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) - Q.y01)

theorem smoothRhs_def (Q : NondimParams) (ε y1 : ℝ) :
    smoothRhs Q ε y1 =
      dimlessSigm (ε / Q.a1)
        ((2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03) -
         (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) - Q.y01) :=
  rfl

/-- Limiting equilibrium values `y₂,₀(y₁)` and `y₃,₀(y₁)` off threshold (`\eqref{xeqy2}`–
`\eqref{xeqy3}` at `ε = 0`), and piecewise-constant Heaviside right-hand side `Rhs₀(y₁)`
(`\eqref{y1piecewise}`). -/
noncomputable def limEqY2 (Q : NondimParams) (y1 : ℝ) : ℝ :=
  (2 * Q.alpha4 / Q.bStar) * heaviside (y1 - Q.y02)

theorem limEqY2_def (Q : NondimParams) (y1 : ℝ) :
    limEqY2 Q y1 = (2 * Q.alpha4 / Q.bStar) * heaviside (y1 - Q.y02) := rfl

/-- Singular-limit pyramidal-to-inhibitory equilibrium coordinate
`y₃*(y₁) = (2 α₂ / G) H(y₁ - y_{0,3})`. -/
noncomputable def limEqY3 (Q : NondimParams) (y1 : ℝ) : ℝ :=
  (2 * Q.alpha2 / Q.G) * heaviside (y1 - Q.y03)

theorem limEqY3_def (Q : NondimParams) (y1 : ℝ) :
    limEqY3 Q y1 = (2 * Q.alpha2 / Q.G) * heaviside (y1 - Q.y03) := rfl

/-- Piecewise-constant Heaviside equilibrium right-hand side `\mathrm{Rhs}_0(y₁)`
(`\eqref{y1piecewise}`). -/
noncomputable def rhs0 (Q : NondimParams) (y1 : ℝ) : ℝ :=
  heaviside (limEqY3 Q y1 - limEqY2 Q y1 - Q.y01)

theorem rhs0_def (Q : NondimParams) (y1 : ℝ) :
    rhs0 Q y1 = heaviside (limEqY3 Q y1 - limEqY2 Q y1 - Q.y01) := rfl

/-- Regime evaluations of `rhs0 Q y1` across `y₁ ∈ (0, y_{0,3})`, `(y_{0,3}, y_{0,2})`,
`(y_{0,2}, ∞)` and `G ∈ (0, G₁)`, `(G₁, G₃)`, `(G₃, ∞)`. -/
theorem rhs0_eq_zero_of_lt_y03 {Q : NondimParams} (hQ : Q.IsValid) {y1 : ℝ}
    (hy1 : y1 < Q.y03) : rhs0 Q y1 = 0 := by
  have hy2 : y1 < Q.y02 := hy1.trans hQ.y03_lt_y02
  rw [rhs0_def, limEqY3_def, limEqY2_def,
    heaviside_of_nonpos (sub_nonpos.mpr hy1.le),
    heaviside_of_nonpos (sub_nonpos.mpr hy2.le)]
  simp only [mul_zero, sub_self, zero_sub]
  exact heaviside_of_nonpos (by linarith [hQ.y01_pos])

theorem rhs0_eq_one_of_Ioo_of_lt_critG3 {Q : NondimParams} (hQ : Q.IsValid) {y1 : ℝ}
    (hy1 : y1 ∈ Set.Ioo Q.y03 Q.y02) (hG : Q.G < critG3 Q) : rhs0 Q y1 = 1 := by
  rw [rhs0_def, limEqY3_def, limEqY2_def,
    heaviside_of_pos (sub_pos.mpr hy1.1),
    heaviside_of_nonpos (sub_nonpos.mpr hy1.2.le)]
  simp only [mul_one, mul_zero, sub_zero]
  rw [critG3_def, lt_div_iff₀ hQ.y01_pos, mul_comm Q.G Q.y01, ← lt_div_iff₀ hQ.G_pos] at hG
  exact heaviside_of_pos (sub_pos.mpr hG)

theorem rhs0_eq_zero_of_Ioo_of_gt_critG3 {Q : NondimParams} (hQ : Q.IsValid) {y1 : ℝ}
    (hy1 : y1 ∈ Set.Ioo Q.y03 Q.y02) (hG : critG3 Q < Q.G) : rhs0 Q y1 = 0 := by
  rw [rhs0_def, limEqY3_def, limEqY2_def,
    heaviside_of_pos (sub_pos.mpr hy1.1),
    heaviside_of_nonpos (sub_nonpos.mpr hy1.2.le)]
  simp only [mul_one, mul_zero, sub_zero]
  rw [critG3_def, div_lt_iff₀ hQ.y01_pos, mul_comm Q.G Q.y01, ← div_lt_iff₀ hQ.G_pos] at hG
  exact heaviside_of_nonpos (sub_nonpos.mpr hG.le)

theorem rhs0_eq_one_of_gt_y02_of_lt_critG1 {Q : NondimParams} (hQ : Q.IsValid) {y1 : ℝ}
    (hy1 : Q.y02 < y1) (hG : Q.G < critG1 Q) : rhs0 Q y1 = 1 := by
  have hy3 : Q.y03 < y1 := hQ.y03_lt_y02.trans hy1
  rw [rhs0_def, limEqY3_def, limEqY2_def,
    heaviside_of_pos (sub_pos.mpr hy3),
    heaviside_of_pos (sub_pos.mpr hy1)]
  simp only [mul_one]
  have hGpos := hQ.G_pos; have hb := hQ.bStar_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  have hden : 0 < Q.alpha4 + Q.y01 * Q.bStar / 2 := by positivity
  rw [critG1_def, lt_div_iff₀ hden] at hG
  have hpos : 0 < 2 * Q.alpha2 / Q.G - 2 * Q.alpha4 / Q.bStar - Q.y01 := by
    have h1 : Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) < 2 * Q.alpha2 := by
      calc Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01)
          = (2 / Q.bStar) * (Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2)) := by
            field_simp [hb.ne']
        _ < (2 / Q.bStar) * (Q.alpha2 * Q.bStar) :=
            mul_lt_mul_of_pos_left hG (by positivity)
        _ = 2 * Q.alpha2 := by field_simp [hb.ne']
    have h2 : 2 * Q.alpha2 / Q.G - 2 * Q.alpha4 / Q.bStar - Q.y01 =
        (2 * Q.alpha2 - Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01)) / Q.G := by
      field_simp [hGpos.ne', hb.ne']
      ring
    rw [h2]
    exact div_pos (sub_pos.mpr h1) hGpos
  exact heaviside_of_pos hpos

theorem rhs0_eq_zero_of_gt_y02_of_gt_critG1 {Q : NondimParams} (hQ : Q.IsValid) {y1 : ℝ}
    (hy1 : Q.y02 < y1) (hG : critG1 Q < Q.G) : rhs0 Q y1 = 0 := by
  have hy3 : Q.y03 < y1 := hQ.y03_lt_y02.trans hy1
  rw [rhs0_def, limEqY3_def, limEqY2_def,
    heaviside_of_pos (sub_pos.mpr hy3),
    heaviside_of_pos (sub_pos.mpr hy1)]
  simp only [mul_one]
  have hGpos := hQ.G_pos; have hb := hQ.bStar_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  have hden : 0 < Q.alpha4 + Q.y01 * Q.bStar / 2 := by positivity
  rw [critG1_def, div_lt_iff₀ hden] at hG
  have hle : 2 * Q.alpha2 / Q.G - 2 * Q.alpha4 / Q.bStar - Q.y01 ≤ 0 := by
    have h1 : 2 * Q.alpha2 < Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) := by
      calc 2 * Q.alpha2
          = (2 / Q.bStar) * (Q.alpha2 * Q.bStar) := by field_simp [hb.ne']
        _ < (2 / Q.bStar) * (Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2)) :=
            mul_lt_mul_of_pos_left hG (by positivity)
        _ = Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) := by
            field_simp [hb.ne']
    have h2 : 2 * Q.alpha2 / Q.G - 2 * Q.alpha4 / Q.bStar - Q.y01 =
        (2 * Q.alpha2 - Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01)) / Q.G := by
      field_simp [hGpos.ne', hb.ne']
      ring
    rw [h2]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1.le) hGpos.le
  exact heaviside_of_nonpos hle

/-- Pointwise convergence of `smoothRhs Q ε y1` to `rhs0 Q y1` as `ε → 0⁺` away from thresholds. -/
theorem tendsto_smoothRhs_nhdsGT_zero {Q : NondimParams} (hQ : Q.IsValid) {y1 : ℝ}
    (hy3 : y1 ≠ Q.y03) (hy2 : y1 ≠ Q.y02)
    (hy1 : limEqY3 Q y1 - limEqY2 Q y1 ≠ Q.y01) :
    Tendsto (fun ε : ℝ ↦ smoothRhs Q ε y1) (𝓝[>] 0) (𝓝 (rhs0 Q y1)) := by
  have ha1 := hQ.a1_pos; have ha2 := hQ.a2_pos; have ha3 := hQ.a3_pos
  have hlim3 : Tendsto (fun ε : ℝ ↦
      (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03))
      (𝓝[>] 0) (𝓝 (limEqY3 Q y1)) := by
    rw [limEqY3_def]
    rcases lt_or_gt_of_ne hy3 with h | h
    · rw [heaviside_of_nonpos (sub_nonpos.mpr h.le), mul_zero]
      simpa using (tendsto_dimlessSigm_lt h ha3).const_mul (2 * Q.alpha2 / Q.G)
    · rw [heaviside_of_pos (sub_pos.mpr h), mul_one]
      simpa using (tendsto_dimlessSigm_gt h ha3).const_mul (2 * Q.alpha2 / Q.G)
  have hlim2 : Tendsto (fun ε : ℝ ↦
      (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02))
      (𝓝[>] 0) (𝓝 (limEqY2 Q y1)) := by
    rw [limEqY2_def]
    rcases lt_or_gt_of_ne hy2 with h | h
    · rw [heaviside_of_nonpos (sub_nonpos.mpr h.le), mul_zero]
      simpa using (tendsto_dimlessSigm_lt h ha2).const_mul (2 * Q.alpha4 / Q.bStar)
    · rw [heaviside_of_pos (sub_pos.mpr h), mul_one]
      simpa using (tendsto_dimlessSigm_gt h ha2).const_mul (2 * Q.alpha4 / Q.bStar)
  have harg : Tendsto (fun ε : ℝ ↦
      (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03) -
      (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) - Q.y01)
      (𝓝[>] 0) (𝓝 (limEqY3 Q y1 - limEqY2 Q y1 - Q.y01)) :=
    (hlim3.sub hlim2).sub_const Q.y01
  have hfn : (fun ε : ℝ ↦ smoothRhs Q ε y1) = fun ε : ℝ ↦
      dimlessSigm (ε / Q.a1)
        ((2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03) -
         (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) - Q.y01) :=
    funext fun ε ↦ smoothRhs_def Q ε y1
  rw [hfn, rhs0_def]
  have hpos_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne hy1 with h | h
  · rw [heaviside_of_nonpos (sub_nonpos.mpr h.le)]
    obtain ⟨d, hd, hd_lt⟩ :
        ∃ d : ℝ, 0 < d ∧ limEqY3 Q y1 - limEqY2 Q y1 - Q.y01 < -d :=
      ⟨(Q.y01 - (limEqY3 Q y1 - limEqY2 Q y1)) / 2, by linarith, by linarith⟩
    have hev : ∀ᶠ ε in 𝓝[>] 0,
        (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03) -
        (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) - Q.y01 ≤ -d :=
      harg.eventually (Iic_mem_nhds hd_lt)
    have hcomp : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a1) (-d)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_zero] using tendsto_dimlessSigm_lt (y := -d) (y0 := 0) (by linarith) ha1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
      (Eventually.of_forall fun ε ↦ (dimlessSigm_pos _ _).le) ?_
    exact (hev.and hpos_eps).mono fun ε ⟨hε, hε0⟩ ↦ dimlessSigm_mono (div_pos hε0 ha1) hε
  · rw [heaviside_of_pos (sub_pos.mpr h)]
    obtain ⟨d, hd, hd_lt⟩ :
        ∃ d : ℝ, 0 < d ∧ d < limEqY3 Q y1 - limEqY2 Q y1 - Q.y01 :=
      ⟨((limEqY3 Q y1 - limEqY2 Q y1) - Q.y01) / 2, by linarith, by linarith⟩
    have hev : ∀ᶠ ε in 𝓝[>] 0,
        d ≤ (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03) -
        (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) - Q.y01 :=
      harg.eventually (Ici_mem_nhds hd_lt)
    have hcomp : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a1) d) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using tendsto_dimlessSigm_gt (y := d) (y0 := 0) hd ha1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomp tendsto_const_nhds ?_
      (Eventually.of_forall fun ε ↦ (dimlessSigm_lt_one _ _).le)
    exact (hev.and hpos_eps).mono fun ε ⟨hε, hε0⟩ ↦ dimlessSigm_mono (div_pos hε0 ha1) hε

/-! ### 3. Equilibrium and Pseudo-Equilibrium Classification Across `I₁, I₂, I₃, I₄` -/

/-- Limiting (`ε = 0`) equilibrium and Filippov pseudo-equilibrium predicate for `\eqref{xeqy1}`–
`\eqref{xeqy3}`: there exist convex-combination switch values `s₁, s₂, s₃ ∈ [0, 1]` consistent
with the Heaviside inclusions `sᵢ ∈ H_set(inputᵢ - y_{0,i})`. -/
def IsLimitingEquilibrium (Q : NondimParams) (y1 y2 y3 : ℝ) : Prop :=
  ∃ s1 s2 s3 : ℝ,
    (0 ≤ s1 ∧ s1 ≤ 1) ∧
    (0 ≤ s2 ∧ s2 ≤ 1) ∧
    (0 ≤ s3 ∧ s3 ≤ 1) ∧
    y1 = (2 / Q.G) * s1 ∧
    y2 = (2 * Q.alpha4 / Q.bStar) * s2 ∧
    y3 = (2 * Q.alpha2 / Q.G) * s3 ∧
    (y3 - y2 < Q.y01 → s1 = 0) ∧ (Q.y01 < y3 - y2 → s1 = 1) ∧
    (y1 < Q.y02 → s2 = 0) ∧ (Q.y02 < y1 → s2 = 1) ∧
    (y1 < Q.y03 → s3 = 0) ∧ (Q.y03 < y1 → s3 = 1)

theorem isLimitingEquilibrium_def (Q : NondimParams) (y1 y2 y3 : ℝ) :
    IsLimitingEquilibrium Q y1 y2 y3 =
      (∃ s1 s2 s3 : ℝ,
        (0 ≤ s1 ∧ s1 ≤ 1) ∧ (0 ≤ s2 ∧ s2 ≤ 1) ∧ (0 ≤ s3 ∧ s3 ≤ 1) ∧
        y1 = (2 / Q.G) * s1 ∧
        y2 = (2 * Q.alpha4 / Q.bStar) * s2 ∧
        y3 = (2 * Q.alpha2 / Q.G) * s3 ∧
        (y3 - y2 < Q.y01 → s1 = 0) ∧ (Q.y01 < y3 - y2 → s1 = 1) ∧
        (y1 < Q.y02 → s2 = 0) ∧ (Q.y02 < y1 → s2 = 1) ∧
        (y1 < Q.y03 → s3 = 0) ∧ (Q.y03 < y1 → s3 = 1)) := rfl

/-- Low-activity resting equilibrium `y_{eq₁} = (0, 0, 0)` (Table 3, present for all `G > 0`). -/
def eqLow : ℝ × ℝ × ℝ := (0, 0, 0)

theorem eqLow_def : eqLow = (0, 0, 0) := rfl

/-- Small-activity saddle pseudo-equilibrium `y_{eq₂} = (y_{0,3}, 0, y_{0,1})` (Table 3, present
on `I₁ ∪ I₂ ∪ I₃` for `G ≤ min(G₃, G₄)`). -/
def eqSaddle (Q : NondimParams) : ℝ × ℝ × ℝ := (Q.y03, 0, Q.y01)

theorem eqSaddle_def (Q : NondimParams) : eqSaddle Q = (Q.y03, 0, Q.y01) := rfl

/-- High-activity regular equilibrium `y_{eq₃} = (2/G, 2 α₄ / b*, 2 α₂ / G)` (Table 3, present
on `I₁` for `G ≤ min(G₁, G₂)`). -/
noncomputable def eqHigh (Q : NondimParams) : ℝ × ℝ × ℝ :=
  (2 / Q.G, 2 * Q.alpha4 / Q.bStar, 2 * Q.alpha2 / Q.G)

theorem eqHigh_def (Q : NondimParams) :
    eqHigh Q = (2 / Q.G, 2 * Q.alpha4 / Q.bStar, 2 * Q.alpha2 / Q.G) := rfl

/-- Oscillatory-regime Hopf pseudo-equilibrium `y_{eq₄} = (y_{0,2}, 2 α₂ / G - y_{0,1}, 2 α₂ / G)`
(Table 3, present on `I₂` for `G₁ ≤ G ≤ min(G₂, G₃)`). -/
noncomputable def eqHopfPseudo (Q : NondimParams) : ℝ × ℝ × ℝ :=
  (Q.y02, 2 * Q.alpha2 / Q.G - Q.y01, 2 * Q.alpha2 / Q.G)

theorem eqHopfPseudo_def (Q : NondimParams) :
    eqHopfPseudo Q = (Q.y02, 2 * Q.alpha2 / Q.G - Q.y01, 2 * Q.alpha2 / Q.G) := rfl

/-- Intermediate-regime regular equilibrium `y_{eq₄} = (2 / G, 0, 2 α₂ / G)` (Table 3, present on
`I₃` for `G₂ ≤ G ≤ min(G₃, G₄)`). -/
noncomputable def eqMidStable (Q : NondimParams) : ℝ × ℝ × ℝ :=
  (2 / Q.G, 0, 2 * Q.alpha2 / Q.G)

theorem eqMidStable_def (Q : NondimParams) :
    eqMidStable Q = (2 / Q.G, 0, 2 * Q.alpha2 / Q.G) := rfl

/-- `y_{eq₁} = (0, 0, 0)` is a limiting equilibrium for every valid parameter configuration. -/
theorem isLimitingEquilibrium_eqLow {Q : NondimParams} (hQ : Q.IsValid) :
    IsLimitingEquilibrium Q 0 0 0 := by
  refine ⟨0, 0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩,
    by ring, by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rfl
  · intro h; linarith [hQ.y01_pos]
  · intro _; rfl
  · intro h; linarith [hQ.y02_pos]
  · intro _; rfl
  · intro h; linarith [hQ.y03_pos]

/-- `y_{eq₂} = (y_{0,3}, 0, y_{0,1})` is a limiting equilibrium iff `G ≤ min(G₃, G₄)`. -/
theorem isLimitingEquilibrium_eqSaddle_iff {Q : NondimParams} (hQ : Q.IsValid) :
    IsLimitingEquilibrium Q Q.y03 0 Q.y01 ↔ Q.G ≤ min (critG3 Q) (critG4 Q) := by
  have hG := hQ.G_pos; have hα2 := hQ.alpha2_pos
  have hy01 := hQ.y01_pos; have hy03 := hQ.y03_pos; have hlt := hQ.y03_lt_y02
  rw [critG3_def, critG4_def, le_min_iff, le_div_iff₀ hy01, le_div_iff₀ hy03]
  constructor
  · rintro ⟨s1, _, s3, ⟨_, hs1⟩, _, ⟨_, hs3⟩, hy1, _, hy3, _⟩
    refine ⟨?_, ?_⟩
    · rw [hy3]
      calc Q.G * ((2 * Q.alpha2 / Q.G) * s3) = 2 * Q.alpha2 * s3 := by field_simp [hG.ne']
        _ ≤ 2 * Q.alpha2 * 1 := mul_le_mul_of_nonneg_left hs3 (by positivity)
        _ = 2 * Q.alpha2 := mul_one _
    · rw [hy1]
      calc Q.G * ((2 / Q.G) * s1) = 2 * s1 := by field_simp [hG.ne']
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hs1 zero_le_two
        _ = 2 := mul_one _
  · rintro ⟨hG3, hG4⟩
    refine ⟨Q.G * Q.y03 / 2, 0, Q.G * Q.y01 / (2 * Q.alpha2),
      ⟨by positivity, div_le_one_of_le₀ hG4 zero_le_two⟩,
      ⟨le_rfl, zero_le_one⟩,
      ⟨by positivity, div_le_one_of_le₀ hG3 (by positivity)⟩,
      ?_, by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hG.ne']
    · field_simp [hG.ne', hα2.ne']
    · intro h; linarith
    · intro h; linarith
    · intro _; rfl
    · intro h; linarith
    · intro h; exact False.elim (lt_irrefl _ h)
    · intro h; exact False.elim (lt_irrefl _ h)

/-- `y_{eq₃} = (2 / G, 2 α₄ / b*, 2 α₂ / G)` is a limiting equilibrium iff `G ≤ min(G₁, G₂)`. -/
theorem isLimitingEquilibrium_eqHigh_iff {Q : NondimParams} (hQ : Q.IsValid) :
    IsLimitingEquilibrium Q (2 / Q.G) (2 * Q.alpha4 / Q.bStar) (2 * Q.alpha2 / Q.G) ↔
      Q.G ≤ min (critG1 Q) (critG2 Q) := by
  have hG := hQ.G_pos; have hb := hQ.bStar_pos; have hα2 := hQ.alpha2_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  have hy02 := hQ.y02_pos; have hlt := hQ.y03_lt_y02
  rw [critG1_def, critG2_def, le_min_iff]
  have hden1 : 0 < Q.alpha4 + Q.y01 * Q.bStar / 2 := by positivity
  rw [le_div_iff₀ hden1, le_div_iff₀ hy02]
  constructor
  · rintro ⟨s1, s2, _, _, _, _, hy1, hy2, _, h1lt, _, h2lt, _, _, _⟩
    have hy2' : (2 * Q.alpha4 / Q.bStar) * 1 = (2 * Q.alpha4 / Q.bStar) * s2 := by linarith
    have hy1' : (2 / Q.G) * 1 = (2 / Q.G) * s1 := by linarith
    have hs2_eq : s2 = 1 :=
      (mul_left_cancel₀ (by positivity : 2 * Q.alpha4 / Q.bStar ≠ 0) hy2').symm
    have hs1_eq : s1 = 1 :=
      (mul_left_cancel₀ (by positivity : 2 / Q.G ≠ 0) hy1').symm
    have hy02_le : Q.y02 ≤ 2 / Q.G := by
      by_contra hlt2
      push Not at hlt2
      have hs2_0 : s2 = 0 := h2lt hlt2
      linarith
    have hy01_le : Q.y01 ≤ 2 * Q.alpha2 / Q.G - 2 * Q.alpha4 / Q.bStar := by
      by_contra hlt1
      push Not at hlt1
      have hs1_0 : s1 = 0 := h1lt hlt1
      linarith
    refine ⟨?_, (mul_left_le_iff₀ hG).mpr hy02_le⟩
    have h1 : Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) ≤ 2 * Q.alpha2 :=
      (mul_left_le_iff₀ hG).mpr (by linarith)
    calc Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2)
        = (Q.bStar / 2) * (Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01)) := by
          field_simp [hb.ne']
      _ ≤ (Q.bStar / 2) * (2 * Q.alpha2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Q.alpha2 * Q.bStar := by ring
  · rintro ⟨hG1, hG2⟩
    have hG1' : 2 * Q.alpha4 / Q.bStar + Q.y01 ≤ 2 * Q.alpha2 / Q.G := by
      rw [← mul_left_le_iff₀ hG]
      calc Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01)
          = (2 / Q.bStar) * (Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2)) := by
            field_simp [hb.ne']
        _ ≤ (2 / Q.bStar) * (Q.alpha2 * Q.bStar) := mul_le_mul_of_nonneg_left hG1 (by positivity)
        _ = 2 * Q.alpha2 := by field_simp [hb.ne']
    have hG2' : Q.y02 ≤ 2 / Q.G := (mul_left_le_iff₀ hG).mp hG2
    refine ⟨1, 1, 1, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩,
      by ring, by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exfalso; linarith
    · intro _; rfl
    · intro h; exfalso; linarith
    · intro _; rfl
    · intro h; exfalso; linarith
    · intro _; rfl

/-- `y_{eq₄}^{(I₂)} = (y_{0,2}, 2 α₂ / G - y_{0,1}, 2 α₂ / G)` is a limiting equilibrium iff
`G₁ ≤ G ≤ min(G₂, G₃)`. -/
theorem isLimitingEquilibrium_eqHopfPseudo_iff {Q : NondimParams} (hQ : Q.IsValid) :
    IsLimitingEquilibrium Q Q.y02 (2 * Q.alpha2 / Q.G - Q.y01) (2 * Q.alpha2 / Q.G) ↔
      critG1 Q ≤ Q.G ∧ Q.G ≤ min (critG2 Q) (critG3 Q) := by
  have hG := hQ.G_pos; have hb := hQ.bStar_pos; have hα2 := hQ.alpha2_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  have hy02 := hQ.y02_pos; have hlt := hQ.y03_lt_y02
  rw [critG1_def, critG2_def, critG3_def, le_min_iff]
  have hden1 : 0 < Q.alpha4 + Q.y01 * Q.bStar / 2 := by positivity
  rw [div_le_iff₀ hden1, le_div_iff₀ hy02, le_div_iff₀ hy01]
  constructor
  · rintro ⟨s1, s2, _, ⟨_, hs1⟩, ⟨hs2_0, hs2_1⟩, _, hy1, hy2, _, _⟩
    refine ⟨?_, ?_, ?_⟩
    · have h2 : 2 * Q.alpha2 / Q.G - Q.y01 ≤ 2 * Q.alpha4 / Q.bStar := by
        rw [hy2]
        exact mul_le_of_le_one_right (by positivity) hs2_1
      have h1 : 2 * Q.alpha2 ≤ Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) :=
        (div_le_mul_left_iff₀ hG).mp (by linarith)
      calc Q.alpha2 * Q.bStar
          = (Q.bStar / 2) * (2 * Q.alpha2) := by ring
        _ ≤ (Q.bStar / 2) * (Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2) := by field_simp [hb.ne']
    · rw [hy1]
      calc Q.G * ((2 / Q.G) * s1) = 2 * s1 := by field_simp [hG.ne']
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hs1 zero_le_two
        _ = 2 := mul_one _
    · have h0 : 0 ≤ 2 * Q.alpha2 / Q.G - Q.y01 := by
        rw [hy2]
        exact mul_nonneg (by positivity) hs2_0
      exact (mul_left_le_iff₀ hG).mpr (by linarith)
  · rintro ⟨hG1, hG2, hG3⟩
    set s1 : ℝ := Q.G * Q.y02 / 2
    set s2 : ℝ := Q.bStar * (2 * Q.alpha2 / Q.G - Q.y01) / (2 * Q.alpha4)
    have hlow : 0 ≤ 2 * Q.alpha2 / Q.G - Q.y01 := by
      have h := (mul_left_le_iff₀ hG).mp hG3
      linarith
    have hhigh : 2 * Q.alpha2 / Q.G - Q.y01 ≤ 2 * Q.alpha4 / Q.bStar := by
      have h1 : 2 * Q.alpha2 ≤ Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) := by
        calc 2 * Q.alpha2
            = (2 / Q.bStar) * (Q.alpha2 * Q.bStar) := by field_simp [hb.ne']
          _ ≤ (2 / Q.bStar) * (Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2)) :=
              mul_le_mul_of_nonneg_left hG1 (by positivity)
          _ = Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) := by field_simp [hb.ne']
      have h1' : 2 * Q.alpha2 / Q.G ≤ 2 * Q.alpha4 / Q.bStar + Q.y01 :=
        (div_le_mul_left_iff₀ hG).mpr h1
      linarith
    refine ⟨s1, s2, 1,
      ⟨by positivity, div_le_one_of_le₀ hG2 zero_le_two⟩,
      ⟨by positivity, ?_⟩,
      ⟨zero_le_one, le_rfl⟩,
      ?_, ?_, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      calc Q.bStar * (2 * Q.alpha2 / Q.G - Q.y01)
          ≤ Q.bStar * (2 * Q.alpha4 / Q.bStar) := mul_le_mul_of_nonneg_left hhigh hb.le
        _ = 2 * Q.alpha4 := by field_simp [hb.ne']
    · simp only [s1]
      field_simp [hG.ne']
    · simp only [s2]
      field_simp [hb.ne', hα4.ne']
    · intro h; exfalso; linarith
    · intro h; exfalso; linarith
    · intro h; exact False.elim (lt_irrefl _ h)
    · intro h; exact False.elim (lt_irrefl _ h)
    · intro h; exfalso; linarith
    · intro _; rfl

/-- `y_{eq₄}^{(I₃)} = (2 / G, 0, 2 α₂ / G)` is a limiting equilibrium iff
`G₂ ≤ G ≤ min(G₃, G₄)`. -/
theorem isLimitingEquilibrium_eqMidStable_iff {Q : NondimParams} (hQ : Q.IsValid) :
    IsLimitingEquilibrium Q (2 / Q.G) 0 (2 * Q.alpha2 / Q.G) ↔
      critG2 Q ≤ Q.G ∧ Q.G ≤ min (critG3 Q) (critG4 Q) := by
  have hG := hQ.G_pos; have hb := hQ.bStar_pos; have hα2 := hQ.alpha2_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  have hy02 := hQ.y02_pos; have hy03 := hQ.y03_pos
  rw [critG2_def, critG3_def, critG4_def, le_min_iff, div_le_iff₀ hy02,
    le_div_iff₀ hy01, le_div_iff₀ hy03]
  constructor
  · rintro ⟨s1, s2, s3, _, _, _, hy1, hy2, hy3, h1lt, _, _, h2gt, h3lt, _⟩
    have hy1' : (2 / Q.G) * 1 = (2 / Q.G) * s1 := by linarith
    have hy2' : (2 * Q.alpha4 / Q.bStar) * 0 = (2 * Q.alpha4 / Q.bStar) * s2 := by linarith
    have hy3' : (2 * Q.alpha2 / Q.G) * 1 = (2 * Q.alpha2 / Q.G) * s3 := by linarith
    have hs1_eq : s1 = 1 :=
      (mul_left_cancel₀ (by positivity : 2 / Q.G ≠ 0) hy1').symm
    have hs2_eq : s2 = 0 :=
      (mul_left_cancel₀ (by positivity : 2 * Q.alpha4 / Q.bStar ≠ 0) hy2').symm
    have hs3_eq : s3 = 1 :=
      (mul_left_cancel₀ (by positivity : 2 * Q.alpha2 / Q.G ≠ 0) hy3').symm
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt2
      push Not at hlt2
      have h2gt' : Q.y02 < 2 / Q.G := (mul_left_lt_iff₀ hG).mp hlt2
      have hs2_1 : s2 = 1 := h2gt h2gt'
      linarith
    · by_contra hlt3
      push Not at hlt3
      have h1lt' : 2 * Q.alpha2 / Q.G - 0 < Q.y01 := by
        have h := (div_lt_mul_left_iff₀ hG).mpr hlt3
        linarith
      have hs1_0 : s1 = 0 := h1lt h1lt'
      linarith
    · by_contra hlt4
      push Not at hlt4
      have h3lt' : 2 / Q.G < Q.y03 := (div_lt_mul_left_iff₀ hG).mpr hlt4
      have hs3_0 : s3 = 0 := h3lt h3lt'
      linarith
  · rintro ⟨hG2, hG3, hG4⟩
    have h2' : 2 / Q.G ≤ Q.y02 := (div_le_mul_left_iff₀ hG).mpr hG2
    have h3' : Q.y01 ≤ 2 * Q.alpha2 / Q.G := (mul_left_le_iff₀ hG).mp hG3
    have h4' : Q.y03 ≤ 2 / Q.G := (mul_left_le_iff₀ hG).mp hG4
    refine ⟨1, 0, 1, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
      by ring, by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exfalso; linarith
    · intro _; rfl
    · intro _; rfl
    · intro h; exfalso; linarith
    · intro h; exfalso; linarith
    · intro _; rfl

/-- **Completeness of Table 3 Equilibria**: away from the four bifurcation values
`{G₁, G₂, G₃, G₄}`, every limiting equilibrium or Filippov pseudo-equilibrium `(y₁, y₂, y₃)` of
`\eqref{xeqy1}`–`\eqref{xeqy3}` coincides with one of the five equilibrium families
`y_{eq₁}, y_{eq₂}, y_{eq₃}, y_{eq₄}^{(I₂)}, y_{eq₄}^{(I₃)}`. -/
theorem isLimitingEquilibrium_complete {Q : NondimParams} (hQ : Q.IsValid)
    (hG1 : Q.G ≠ critG1 Q) (hG2 : Q.G ≠ critG2 Q)
    (hG3 : Q.G ≠ critG3 Q) (hG4 : Q.G ≠ critG4 Q)
    {y1 y2 y3 : ℝ} (heq : IsLimitingEquilibrium Q y1 y2 y3) :
    (y1, y2, y3) = eqLow ∨
    (y1, y2, y3) = eqSaddle Q ∨
    (y1, y2, y3) = eqHigh Q ∨
    (y1, y2, y3) = eqHopfPseudo Q ∨
    (y1, y2, y3) = eqMidStable Q := by
  have hG := hQ.G_pos; have hb := hQ.bStar_pos
  have hy01 := hQ.y01_pos; have hy02 := hQ.y02_pos
  have hy03 := hQ.y03_pos; have hlt := hQ.y03_lt_y02
  rcases heq with ⟨s1, s2, s3, _, _, _, hy1, hy2, hy3, h1lt, h1gt, h2lt, h2gt, h3lt, h3gt⟩
  rcases lt_trichotomy y1 Q.y03 with hy1_lt3 | hy1_eq3 | hy1_gt3
  · have hy1_lt2 : y1 < Q.y02 := hy1_lt3.trans hlt
    rw [h3lt hy1_lt3, mul_zero] at hy3
    rw [h2lt hy1_lt2, mul_zero] at hy2
    have h1_lt : y3 - y2 < Q.y01 := by linarith
    rw [h1lt h1_lt, mul_zero] at hy1
    left
    ext <;> simp [eqLow, hy1, hy2, hy3]
  · have hy1_lt2 : y1 < Q.y02 := hy1_eq3 ▸ hlt
    rw [h2lt hy1_lt2, mul_zero] at hy2
    have h1_not_lt : ¬ (y3 - y2 < Q.y01) := by
      intro hlt1
      rw [h1lt hlt1, mul_zero] at hy1
      linarith
    rcases eq_or_lt_of_le (not_lt.mp h1_not_lt) with h1_eq | h1_gt
    · right; left
      ext <;> simp [eqSaddle, hy1_eq3, hy2]; linarith
    · exfalso
      rw [h1gt h1_gt, mul_one] at hy1
      apply hG4
      rw [critG4_def, eq_div_iff hy03.ne', mul_comm]
      exact (eq_div_iff hG.ne').mp (by linarith)
  · rw [h3gt hy1_gt3, mul_one] at hy3
    rcases lt_trichotomy y1 Q.y02 with hy1_lt2 | hy1_eq2 | hy1_gt2
    · rw [h2lt hy1_lt2, mul_zero] at hy2
      have h1_not_lt : ¬ (y3 - y2 < Q.y01) := by
        intro hlt1
        rw [h1lt hlt1, mul_zero] at hy1
        linarith
      rcases eq_or_lt_of_le (not_lt.mp h1_not_lt) with h1_eq | h1_gt
      · exfalso
        apply hG3
        rw [critG3_def, eq_div_iff hy01.ne', mul_comm]
        exact (eq_div_iff hG.ne').mp (by linarith)
      · rw [h1gt h1_gt, mul_one] at hy1
        right; right; right; right
        ext <;> simp [eqMidStable, hy1, hy2, hy3]
    · have h1_not_lt : ¬ (y3 - y2 < Q.y01) := by
        intro hlt1
        rw [h1lt hlt1, mul_zero] at hy1
        linarith
      rcases eq_or_lt_of_le (not_lt.mp h1_not_lt) with h1_eq | h1_gt
      · have hy2_eq : y2 = 2 * Q.alpha2 / Q.G - Q.y01 := by linarith
        right; right; right; left
        ext <;> simp [eqHopfPseudo, hy1_eq2, hy2_eq, hy3]
      · exfalso
        rw [h1gt h1_gt, mul_one] at hy1
        apply hG2
        rw [critG2_def, eq_div_iff hy02.ne', mul_comm]
        exact (eq_div_iff hG.ne').mp (by linarith)
    · rw [h2gt hy1_gt2, mul_one] at hy2
      have h1_not_lt : ¬ (y3 - y2 < Q.y01) := by
        intro hlt1
        rw [h1lt hlt1, mul_zero] at hy1
        linarith
      rcases eq_or_lt_of_le (not_lt.mp h1_not_lt) with h1_eq | h1_gt
      · exfalso
        apply hG1
        have h1_eq' : 2 * Q.alpha2 / Q.G = 2 * Q.alpha4 / Q.bStar + Q.y01 := by linarith
        have hmul : (2 * Q.alpha4 / Q.bStar + Q.y01) * Q.G = 2 * Q.alpha2 :=
          (eq_div_iff hG.ne').mp h1_eq'.symm
        have hα4 := hQ.alpha4_pos
        have hden : Q.alpha4 + Q.y01 * Q.bStar / 2 ≠ 0 := by positivity
        rw [critG1_def, eq_div_iff hden]
        calc Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2)
            = (Q.bStar / 2) * ((2 * Q.alpha4 / Q.bStar + Q.y01) * Q.G) := by
              field_simp [hb.ne']
          _ = (Q.bStar / 2) * (2 * Q.alpha2) := by rw [hmul]
          _ = Q.alpha2 * Q.bStar := by ring
      · rw [h1gt h1_gt, mul_one] at hy1
        right; right; left
        ext <;> simp [eqHigh, hy1, hy2, hy3]

/-- **Complete Table 3 Classification (`I₁, I₂, I₃, I₄`)**: when `Q.IsValid`,
`G₁ < G₂ < min(G₃, G₄)`, and `G ∉ {G₁, G₂, G₃, G₄}`, the set of limiting equilibria and
pseudo-equilibria `(y₁, y₂, y₃)` in each parameter interval `I₁ = (0, G₁)`, `I₂ = (G₁, G₂)`,
`I₃ = (G₂, min(G₃, G₄))`, and `I₄ = (min(G₃, G₄), ∞)` is characterized by exact equivalences. -/
theorem isLimitingEquilibrium_table3_classification {Q : NondimParams} (hQ : Q.IsValid)
    (h12 : critG1 Q < critG2 Q) (h234 : critG2 Q < min (critG3 Q) (critG4 Q))
    (y1 y2 y3 : ℝ) :
    (Q.G < critG1 Q →
      (IsLimitingEquilibrium Q y1 y2 y3 ↔
        (y1, y2, y3) = eqLow ∨ (y1, y2, y3) = eqSaddle Q ∨ (y1, y2, y3) = eqHigh Q)) ∧
    (critG1 Q < Q.G ∧ Q.G < critG2 Q →
      (IsLimitingEquilibrium Q y1 y2 y3 ↔
        (y1, y2, y3) = eqLow ∨ (y1, y2, y3) = eqSaddle Q ∨ (y1, y2, y3) = eqHopfPseudo Q)) ∧
    (critG2 Q < Q.G ∧ Q.G < min (critG3 Q) (critG4 Q) →
      (IsLimitingEquilibrium Q y1 y2 y3 ↔
        (y1, y2, y3) = eqLow ∨ (y1, y2, y3) = eqSaddle Q ∨ (y1, y2, y3) = eqMidStable Q)) ∧
    (min (critG3 Q) (critG4 Q) < Q.G →
      (IsLimitingEquilibrium Q y1 y2 y3 ↔ (y1, y2, y3) = eqLow)) := by
  have h23 : critG2 Q < critG3 Q := lt_of_lt_of_le h234 (min_le_left _ _)
  have h24 : critG2 Q < critG4 Q := lt_of_lt_of_le h234 (min_le_right _ _)
  have h13 : critG1 Q < critG3 Q := h12.trans h23
  have h14 : critG1 Q < critG4 Q := h12.trans h24
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hG
    have hlt34 : Q.G < min (critG3 Q) (critG4 Q) := lt_min (hG.trans h13) (hG.trans h14)
    have hlt12 : Q.G < min (critG1 Q) (critG2 Q) := lt_min hG (hG.trans h12)
    constructor
    · intro heq
      rcases isLimitingEquilibrium_complete hQ hG.ne (hG.trans h12).ne
          (hG.trans h13).ne (hG.trans h14).ne heq with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exfalso
        rw [eqHopfPseudo, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        linarith [(isLimitingEquilibrium_eqHopfPseudo_iff hQ).mp heq]
      · exfalso
        rw [eqMidStable, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        linarith [(isLimitingEquilibrium_eqMidStable_iff hQ).mp heq]
    · rintro (h | h | h)
      · rw [eqLow, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact isLimitingEquilibrium_eqLow hQ
      · rw [eqSaddle, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact (isLimitingEquilibrium_eqSaddle_iff hQ).mpr hlt34.le
      · rw [eqHigh, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact (isLimitingEquilibrium_eqHigh_iff hQ).mpr hlt12.le
  · rintro ⟨hG1, hG2⟩
    have hlt34 : Q.G < min (critG3 Q) (critG4 Q) := lt_min (hG2.trans h23) (hG2.trans h24)
    have hlt23 : Q.G < min (critG2 Q) (critG3 Q) := lt_min hG2 (hG2.trans h23)
    constructor
    · intro heq
      rcases isLimitingEquilibrium_complete hQ hG1.ne' hG2.ne
          (hG2.trans h23).ne (hG2.trans h24).ne heq with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso
        rw [eqHigh, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hle := ((isLimitingEquilibrium_eqHigh_iff hQ).mp heq).trans (min_le_left _ _)
        linarith
      · exact Or.inr (Or.inr h)
      · exfalso
        rw [eqMidStable, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        linarith [(isLimitingEquilibrium_eqMidStable_iff hQ).mp heq]
    · rintro (h | h | h)
      · rw [eqLow, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact isLimitingEquilibrium_eqLow hQ
      · rw [eqSaddle, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact (isLimitingEquilibrium_eqSaddle_iff hQ).mpr hlt34.le
      · rw [eqHopfPseudo, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact (isLimitingEquilibrium_eqHopfPseudo_iff hQ).mpr ⟨hG1.le, hlt23.le⟩
  · rintro ⟨hG2, hlt34⟩
    have hG3 : Q.G < critG3 Q := lt_of_lt_of_le hlt34 (min_le_left _ _)
    have hG4 : Q.G < critG4 Q := lt_of_lt_of_le hlt34 (min_le_right _ _)
    constructor
    · intro heq
      rcases isLimitingEquilibrium_complete hQ (h12.trans hG2).ne' hG2.ne'
          hG3.ne hG4.ne heq with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso
        rw [eqHigh, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hle := ((isLimitingEquilibrium_eqHigh_iff hQ).mp heq).trans (min_le_right _ _)
        linarith
      · exfalso
        rw [eqHopfPseudo, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hle := ((isLimitingEquilibrium_eqHopfPseudo_iff hQ).mp heq).2.trans
          (min_le_left _ _)
        linarith
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · rw [eqLow, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact isLimitingEquilibrium_eqLow hQ
      · rw [eqSaddle, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact (isLimitingEquilibrium_eqSaddle_iff hQ).mpr hlt34.le
      · rw [eqMidStable, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact (isLimitingEquilibrium_eqMidStable_iff hQ).mpr ⟨hG2.le, hlt34.le⟩
  · intro hgt34
    have hG := hQ.G_pos; have hα2 := hQ.alpha2_pos
    have hy01 := hQ.y01_pos; have hy03 := hQ.y03_pos; have hlt := hQ.y03_lt_y02
    constructor
    · rintro ⟨s1, s2, s3, ⟨_, hs1⟩, ⟨hs2_0, _⟩, ⟨_, hs3⟩, hy1, hy2, hy3,
          h1lt, _, h2lt, _, h3lt, _⟩
      rcases min_lt_iff.mp hgt34 with hG3 | hG4
      · rw [critG3_def, div_lt_iff₀ hy01, mul_comm Q.G Q.y01, ← div_lt_iff₀ hG] at hG3
        have hy3_lt : y3 < Q.y01 := by
          rw [hy3]
          calc (2 * Q.alpha2 / Q.G) * s3
              ≤ (2 * Q.alpha2 / Q.G) * 1 := mul_le_mul_of_nonneg_left hs3 (by positivity)
            _ = 2 * Q.alpha2 / Q.G := mul_one _
            _ < Q.y01 := hG3
        have hy2_nonneg : 0 ≤ y2 := by
          rw [hy2]
          exact mul_nonneg (div_pos (mul_pos zero_lt_two hQ.alpha4_pos) hQ.bStar_pos).le hs2_0
        have hs1_0 : s1 = 0 := h1lt (by linarith)
        rw [hs1_0, mul_zero] at hy1
        have hy1_lt3 : y1 < Q.y03 := by linarith
        have hy1_lt2 : y1 < Q.y02 := hy1_lt3.trans hlt
        rw [h3lt hy1_lt3, mul_zero] at hy3
        rw [h2lt hy1_lt2, mul_zero] at hy2
        ext <;> simp [eqLow, hy1, hy2, hy3]
      · rw [critG4_def, div_lt_iff₀ hy03, mul_comm Q.G Q.y03, ← div_lt_iff₀ hG] at hG4
        have hy1_lt3 : y1 < Q.y03 := by
          rw [hy1]
          calc (2 / Q.G) * s1
              ≤ (2 / Q.G) * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
            _ = 2 / Q.G := mul_one _
            _ < Q.y03 := hG4
        have hy1_lt2 : y1 < Q.y02 := hy1_lt3.trans hlt
        rw [h3lt hy1_lt3, mul_zero] at hy3
        rw [h2lt hy1_lt2, mul_zero] at hy2
        rw [h1lt (by linarith), mul_zero] at hy1
        ext <;> simp [eqLow, hy1, hy2, hy3]
    · intro h
      rw [eqLow, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact isLimitingEquilibrium_eqLow hQ

end Papers.arxiv_2411_16449
