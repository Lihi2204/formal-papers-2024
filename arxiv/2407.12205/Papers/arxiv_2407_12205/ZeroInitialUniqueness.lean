module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_12205.Defs
public import Papers.arxiv_2407_12205.Goursat
public import Papers.arxiv_2407_12205.Transformation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2407_12205.GoursatRegularity
import Papers.arxiv_2407_12205.GoursatVolterra
import Papers.arxiv_2407_12205.HyperbolicUniqueness
import Papers.arxiv_2407_12205.VandermondeTimeDeriv
import Papers.arxiv_2407_12205.VolterraResolvent1D

/-!
# Zero-Initial-Data Half-Interval Uniqueness, Liouville Gauge, and Refutation of `Moon1`/`Moon3`

Formalizes Section 1 and Section 3 results on zero-initial-value coefficient inverse problems
(`arXiv:2407.12205v1`):

1. **Formal refutations of literal `Theorem 4` (`Moon1`) and `Corollary 5`
   (`Moon3`)**: shows that the literal `C^{1,2}` and `m`-fold time-regularity
   hypotheses on homogeneous evolution solutions with zero initial data force `∂_t^j u(0, ·) = 0`
   and `∂_t^j ∂_x u(0, 0) = 0` for all `j ≤ m`, making the nonvanishing hypothesis `(1.14)`
   (`\label{mobik}`, `∂_t^m ∂_x u(0, 0) ≠ 0`) jointly unsatisfiable under standard Lean axioms,
   while inhabiting the standing hypotheses (without `(1.14)`) with nonzero coefficients.
2. **Section 3 inhomogeneous Volterra–Titchmarsh–hyperbolic uniqueness**: proves half-interval
   uniqueness `P = Q` on `[0, ℓ / 2]` from `inhomog_cauchy_rhs_eq_zero`, Goursat PDE regularity,
   and `hyperbolic_half_triangle_uniqueness`, together with the Liouville gauge reduction
   `W(t, x) = exp(-(1/2) ∫_0^x r(y) dy) u(t, x)` for advection equations (`r(0) = r̃(0)`) and joint
   non-vacuity checks.

## Main declarations

* `Papers.arxiv_2407_12205.moon1_deriv_zero_of_hypotheses`,
  `Papers.arxiv_2407_12205.moon1_hypotheses_unsatisfiable`,
  `Papers.arxiv_2407_12205.moon1_standing_hypotheses_nonvacuous`: formal refutation and
  standing-hypothesis non-vacuity for `Theorem 4` (`Moon1`).
* `Papers.arxiv_2407_12205.moon3_deriv_zero_of_hypotheses`,
  `Papers.arxiv_2407_12205.moon3_hypotheses_unsatisfiable`,
  `Papers.arxiv_2407_12205.moon3_standing_hypotheses_nonvacuous`: formal refutation and
  standing-hypothesis non-vacuity for `Corollary 5` (`Moon3`).
* `Papers.«arxiv-2407.12205».liouvilleFactor`, `liouville_gauge_transform`: Liouville gauge
  factor and advection-to-zeroth-order PDE reduction.
* `Papers.«arxiv-2407.12205».section3_inhomog_half_interval_uniqueness`,
  `Papers.«arxiv-2407.12205».section3_advection_inhomog_half_interval_uniqueness`,
  `Papers.«arxiv-2407.12205».section3_advection_goursat_inhomog_half_interval_uniqueness`,
  `Papers.«arxiv-2407.12205».section3_inhomog_nonvacuous`: Section 3 inhomogeneous half-interval
  uniqueness and non-vacuity.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 1, Theorem 4 (`\label{Moon1}`, lines 532–562): `moon1_deriv_zero_of_hypotheses`,
    `moon1_hypotheses_unsatisfiable`, `moon1_standing_hypotheses_nonvacuous`.
  - Section 1, Corollary 5 (`\label{Moon3}`, lines 621–661): `moon3_deriv_zero_of_hypotheses`,
    `moon3_hypotheses_unsatisfiable`, `moon3_standing_hypotheses_nonvacuous`.
  - Section 3, lines 1138–1352: `section3_inhomog_half_interval_uniqueness`,
    `liouville_gauge_transform`, `section3_advection_inhomog_half_interval_uniqueness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Formal Refutations of Literal `Moon1` and `Moon3` -/

section Refutations

private lemma contDiffOn_m_zero {T : ℝ} (m : ℕ) :
    ContDiffOn ℝ m (fun _ : ℝ ↦ (0 : ℂ)) (Icc 0 T) :=
  contDiffOn_const

private lemma iteratedTimeDeriv_zero_fun_eq (T : ℝ) (j : ℕ) :
    iteratedTimeDeriv T j (0 : ℝ → ℝ → ℂ) = 0 := by
  ext t x
  rw [iteratedTimeDeriv_eq_iteratedDerivWithin]
  exact iteratedDerivWithin_const_zero

/-- Under the literal `C^{1,2}` and `m`-fold time-regularity assumptions of Theorem 4
(`\label{Moon1}`), a homogeneous `scalarEvolutionOp` solution `u` with zero initial data
`u(0, ·) = 0` necessarily satisfies `∂_t^j u(0, x) = 0` and `∂_t^j ∂_x u(0, 0) = 0` for all
`j ≤ m` (in particular `∂_t^m ∂_x u(0, 0) = 0`). -/
theorem moon1_deriv_zero_of_hypotheses {σ : ℂ} (hσ : σ ≠ 0) {T ℓ : ℝ} (hT : 0 < T)
    (hℓ : 0 < ℓ) {m : ℕ} {P : ℝ → ℂ} (hP : ContinuousOn P (Icc 0 ℓ))
    {u : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ P u t x = 0)
    (hinit : ∀ x ∈ Ioo 0 ℓ, u 0 x = 0) :
    (∀ j ≤ m, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j u 0 x = 0) ∧
    (∀ j ≤ m, iteratedTimeDeriv T j (dx ℓ u) 0 0 = 0) ∧
    iteratedTimeDeriv T m (dx ℓ u) 0 0 = 0 := by
  have h := iteratedTimeDeriv_zero_of_scalarEvolutionOp hσ hT hℓ hP hu hut hum hsol hinit
  exact ⟨h.1, h.2, h.2 m le_rfl⟩

/-- Formal refutation of literal Theorem 4 (`Moon1`): all literal hypotheses of `Moon1`—
including real-valued `P, Q ∈ C¹([0, ℓ])`, `σ ≠ 0`, `u, ũ, ∂_t^m u, ∂_t^m ũ ∈ C^{1,2}`, `m`-fold
time smoothness, both PDEs, zero initial data, shared Cauchy data at `x = 0`, and `(1.14)`
(`∂_t^m ∂_x u(0, 0) ≠ 0`)—are jointly unsatisfiable under standard Lean axioms. -/
theorem moon1_hypotheses_unsatisfiable :
    ¬ ∃ (σ : ℂ) (T ℓ : ℝ) (m : ℕ) (P Q : ℝ → ℂ) (u uTilde : ℝ → ℝ → ℂ),
      σ ≠ 0 ∧ 0 < T ∧ 0 < ℓ ∧
      ContDiffOn ℝ 1 P (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 Q (Icc 0 ℓ) ∧
      (∀ x ∈ Icc 0 ℓ, (P x).im = 0) ∧ (∀ x ∈ Icc 0 ℓ, (Q x).im = 0) ∧
      IsC12On T ℓ u ∧ IsC12On T ℓ uTilde ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T)) ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ uTilde t x) (Icc 0 T)) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m u) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m uTilde) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ P u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ Q uTilde t x = 0) ∧
      (∀ x ∈ Ioo 0 ℓ, u 0 x = 0) ∧ (∀ x ∈ Ioo 0 ℓ, uTilde 0 x = 0) ∧
      (∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = dx ℓ uTilde t 0) ∧
      iteratedTimeDeriv T m (dx ℓ u) 0 0 ≠ 0 ∧
      (∀ j < m, iteratedTimeDeriv T j (dx ℓ u) 0 0 = 0) := by
  rintro ⟨σ, T, ℓ, m, P, Q, u, uTilde, hσ, hT, hℓ, hP, _, _, _, hu, _, hut, _, hum, _, hsol,
    _, hinit, _, _, _, hne, _⟩
  exact hne (moon1_deriv_zero_of_hypotheses hσ hT hℓ hP.continuousOn hu hut hum hsol hinit).2.2

/-- Joint non-vacuity of the standing hypotheses of `Moon1` (excluding the unsatisfiable condition
`(1.14)`) with nonzero coefficients `σ = 1`, `P = 1`, `Q = 2`. -/
theorem moon1_standing_hypotheses_nonvacuous {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    ∃ (σ : ℂ) (m : ℕ) (P Q : ℝ → ℂ) (u uTilde : ℝ → ℝ → ℂ),
      σ ≠ 0 ∧ (∃ x ∈ Ioo 0 ℓ, P x ≠ 0 ∧ Q x ≠ 0) ∧
      (∃ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧
      ContDiffOn ℝ 1 P (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 Q (Icc 0 ℓ) ∧
      (∀ x ∈ Icc 0 ℓ, (P x).im = 0) ∧ (∀ x ∈ Icc 0 ℓ, (Q x).im = 0) ∧
      IsC12On T ℓ u ∧ IsC12On T ℓ uTilde ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T)) ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ uTilde t x) (Icc 0 T)) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m u) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m uTilde) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ P u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ Q uTilde t x = 0) ∧
      (∀ x ∈ Ioo 0 ℓ, u 0 x = 0) ∧ (∀ x ∈ Ioo 0 ℓ, uTilde 0 x = 0) ∧
      (∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = dx ℓ uTilde t 0) := by
  refine ⟨1, 1, fun _ ↦ 1, fun _ ↦ 2, 0, 0, one_ne_zero,
    ⟨ℓ / 2, ⟨by linarith, by linarith⟩, one_ne_zero, two_ne_zero⟩,
    ⟨T / 2, ⟨by linarith, by linarith⟩, rfl⟩,
    contDiffOn_const, contDiffOn_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    IsC12On.zero T ℓ, IsC12On.zero T ℓ, fun _ _ ↦ contDiffOn_m_zero 1,
    fun _ _ ↦ contDiffOn_m_zero 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [iteratedTimeDeriv_zero_fun_eq] using IsC12On.zero T ℓ
  · simpa only [iteratedTimeDeriv_zero_fun_eq] using IsC12On.zero T ℓ
  · intro t _ x _; simp [scalarEvolutionOp_def]
  · intro t _ x _; simp [scalarEvolutionOp_def]
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; simp [dx_zero]

/-- Under the literal `C^{1,2}` and `m`-fold time-regularity assumptions of Corollary 5
(`\label{Moon3}`), a homogeneous advection-diffusion solution `u` with zero initial data
`u(0, ·) = 0` necessarily satisfies `∂_t^j u(0, x) = 0` and `∂_t^j ∂_x u(0, 0) = 0` for all
`j ≤ m` (in particular `∂_t^m ∂_x u(0, 0) = 0`). -/
theorem moon3_deriv_zero_of_hypotheses {σ : ℂ} (hσ : σ ≠ 0) {T ℓ : ℝ} (hT : 0 < T)
    (hℓ : 0 < ℓ) {m : ℕ} {r P : ℝ → ℂ} (hr : ContinuousOn r (Icc 0 ℓ))
    (hP : ContinuousOn P (Icc 0 ℓ)) {u : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u))
    (hsol : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      σ * dt T u t x - dxx ℓ u t x + r x * dx ℓ u t x + P x * u t x = 0)
    (hinit : ∀ x ∈ Ioo 0 ℓ, u 0 x = 0) :
    (∀ j ≤ m, ∀ x ∈ Icc 0 ℓ, iteratedTimeDeriv T j u 0 x = 0) ∧
    (∀ j ≤ m, iteratedTimeDeriv T j (dx ℓ u) 0 0 = 0) ∧
    iteratedTimeDeriv T m (dx ℓ u) 0 0 = 0 := by
  have h := iteratedTimeDeriv_zero_of_advection hσ hT hℓ hr hP hu hut hum hsol hinit
  exact ⟨h.1, h.2, h.2 m le_rfl⟩

/-- Formal refutation of literal Corollary 5 (`Moon3`): all literal hypotheses of `Moon3`—
including `r, r̃, P, Q ∈ C¹([0, ℓ])` with `r(0) = r̃(0)`, `σ ≠ 0`,
`u, ũ, ∂_t^m u, ∂_t^m ũ ∈ C^{1,2}`, `m`-fold time smoothness, both advection PDEs, zero initial
data, shared `x = 0` Cauchy data, and `∂_t^m ∂_x u(0, 0) ≠ 0`—are jointly unsatisfiable under
standard Lean axioms. -/
theorem moon3_hypotheses_unsatisfiable :
    ¬ ∃ (σ : ℂ) (T ℓ : ℝ) (m : ℕ) (r rTilde P Q : ℝ → ℂ) (u uTilde : ℝ → ℝ → ℂ),
      σ ≠ 0 ∧ 0 < T ∧ 0 < ℓ ∧
      ContDiffOn ℝ 1 r (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 rTilde (Icc 0 ℓ) ∧
      ContDiffOn ℝ 1 P (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 Q (Icc 0 ℓ) ∧
      r 0 = rTilde 0 ∧
      IsC12On T ℓ u ∧ IsC12On T ℓ uTilde ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T)) ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ uTilde t x) (Icc 0 T)) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m u) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m uTilde) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
        σ * dt T u t x - dxx ℓ u t x + r x * dx ℓ u t x + P x * u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
        σ * dt T uTilde t x - dxx ℓ uTilde t x + rTilde x * dx ℓ uTilde t x +
          Q x * uTilde t x = 0) ∧
      (∀ x ∈ Ioo 0 ℓ, u 0 x = 0) ∧ (∀ x ∈ Ioo 0 ℓ, uTilde 0 x = 0) ∧
      (∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = dx ℓ uTilde t 0) ∧
      iteratedTimeDeriv T m (dx ℓ u) 0 0 ≠ 0 ∧
      (∀ j < m, iteratedTimeDeriv T j (dx ℓ u) 0 0 = 0) := by
  rintro ⟨σ, T, ℓ, m, r, rTilde, P, Q, u, uTilde, hσ, hT, hℓ, hr, _, hP, _, _, hu, _, hut, _,
    hum, _, hsol, _, hinit, _, _, _, hne, _⟩
  exact hne (moon3_deriv_zero_of_hypotheses hσ hT hℓ hr.continuousOn hP.continuousOn hu hut hum
    hsol hinit).2.2

/-- Joint non-vacuity of the standing hypotheses of `Moon3` (excluding `∂_t^m ∂_x u(0, 0) ≠ 0`)
with nonzero coefficients `σ = 1`, `r = 1`, `r̃ = 1`, `P = 1`, `Q = 2`. -/
theorem moon3_standing_hypotheses_nonvacuous {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    ∃ (σ : ℂ) (m : ℕ) (r rTilde P Q : ℝ → ℂ) (u uTilde : ℝ → ℝ → ℂ),
      σ ≠ 0 ∧ r 0 ≠ 0 ∧ rTilde 0 ≠ 0 ∧
      (∃ x ∈ Ioo 0 ℓ, P x ≠ 0 ∧ Q x ≠ 0) ∧
      (∃ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧ r 0 = rTilde 0 ∧
      ContDiffOn ℝ 1 r (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 rTilde (Icc 0 ℓ) ∧
      ContDiffOn ℝ 1 P (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 Q (Icc 0 ℓ) ∧
      IsC12On T ℓ u ∧ IsC12On T ℓ uTilde ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T)) ∧
      (∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ uTilde t x) (Icc 0 T)) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m u) ∧
      IsC12On T ℓ (iteratedTimeDeriv T m uTilde) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
        σ * dt T u t x - dxx ℓ u t x + r x * dx ℓ u t x + P x * u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
        σ * dt T uTilde t x - dxx ℓ uTilde t x + rTilde x * dx ℓ uTilde t x +
          Q x * uTilde t x = 0) ∧
      (∀ x ∈ Ioo 0 ℓ, u 0 x = 0) ∧ (∀ x ∈ Ioo 0 ℓ, uTilde 0 x = 0) ∧
      (∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = dx ℓ uTilde t 0) := by
  refine ⟨1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, 0, 0, one_ne_zero, one_ne_zero,
    one_ne_zero, ⟨ℓ / 2, ⟨by linarith, by linarith⟩, one_ne_zero, two_ne_zero⟩,
    ⟨T / 2, ⟨by linarith, by linarith⟩, rfl⟩, rfl, contDiffOn_const, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, IsC12On.zero T ℓ, IsC12On.zero T ℓ,
    fun _ _ ↦ contDiffOn_m_zero 1, fun _ _ ↦ contDiffOn_m_zero 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [iteratedTimeDeriv_zero_fun_eq] using IsC12On.zero T ℓ
  · simpa only [iteratedTimeDeriv_zero_fun_eq] using IsC12On.zero T ℓ
  · intro t _ x _; simp [dt_zero, dxx_zero, dx_zero]
  · intro t _ x _; simp [dt_zero, dxx_zero, dx_zero]
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; simp [dx_zero]

end Refutations

/-! ### 2. Section 3 Inhomogeneous Half-Interval Uniqueness and Liouville Gauge Reduction -/

section Section3Uniqueness

private lemma isC1MatrixOn_toScalarMatrix {ℓ : ℝ} {P : ℝ → ℂ}
    (hP : ContDiffOn ℝ 1 P (Icc 0 ℓ)) :
    IsC1MatrixOn ℓ (toScalarMatrix P) :=
  (isC1MatrixOn_def ℓ (toScalarMatrix P)).mpr fun _ _ ↦ by
    simpa only [toScalarMatrix_apply] using hP

/-- **Section 3 inhomogeneous half-interval uniqueness**: if `w ∈ C^{1,2}([0, T] × [0, ℓ])` solves
`σ ∂_t w - ∂_x^2 w + Q(x) w = -R(t) K(x, 0)` on `(0, T) × (0, ℓ)` with `w(0, ·) = 0`,
`w(·, 0) = ∂_x w(·, 0) = 0`, arbitrary `σ : ℂ`, `P, Q ∈ C¹([0, ℓ])`, and `R ∈ C¹([0, T])` with
`R(0) ≠ 0`, where `K = goursatKernel ℓ (toScalarMatrix P) (toScalarMatrix Q)`, then `P = Q` on
`[0, ℓ / 2]`. -/
theorem section3_inhomog_half_interval_uniqueness {σ : ℂ} {T ℓ : ℝ}
    (hT : 0 < T) (hℓ : 0 < ℓ) {P Q : ℝ → ℂ} (hP : ContDiffOn ℝ 1 P (Icc 0 ℓ))
    (hQ : ContDiffOn ℝ 1 Q (Icc 0 ℓ)) {R : ℝ → ℂ} (hR : ContDiffOn ℝ 1 R (Icc 0 T))
    (hR0 : R 0 ≠ 0) {w : ℝ → ℝ → ℂ} (hw : IsC12On T ℓ w)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      scalarEvolutionOp σ T ℓ Q w t x =
        -R t * goursatKernel ℓ (toScalarMatrix P) (toScalarMatrix Q) x 0 0 0)
    (hinit : ∀ x ∈ Ioo 0 ℓ, w 0 x = 0)
    (hdir : ∀ t ∈ Ioo 0 T, w t 0 = 0)
    (hneu : ∀ t ∈ Ioo 0 T, dx ℓ w t 0 = 0) :
    ∀ x ∈ Icc 0 (ℓ / 2), P x = Q x := by
  let Pm := toScalarMatrix P
  let Qm := toScalarMatrix Q
  let K := goursatKernel ℓ Pm Qm
  have hPm : IsC1MatrixOn ℓ Pm := isC1MatrixOn_toScalarMatrix hP
  have hQm : IsC1MatrixOn ℓ Qm := isC1MatrixOn_toScalarMatrix hQ
  have hK_c2 : ∀ i j : Fin 1, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) (omegaClosed ℓ) :=
    (isC2MatrixOnSet_def (omegaClosed ℓ) K).mp (goursatKernel_isC2 hℓ hPm hQm)
  have hg_cont : ContinuousOn (fun x ↦ K x 0 0 0) (Icc 0 ℓ) :=
    (hK_c2 0 0).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ mem_omegaClosed_iff.mpr ⟨le_rfl, hx.1, hx.2⟩
  have hK00_zero : ∀ x ∈ Icc 0 ℓ, K x 0 0 0 = 0 :=
    inhomog_cauchy_rhs_eq_zero hT hℓ hQ.continuousOn hg_cont hR hR0 hw hpde hinit hdir hneu
  have hK_Ioo_zero : ∀ x ∈ Ioo 0 ℓ, K x 0 = 0 := by
    intro x hx
    ext i j
    fin_cases i
    fin_cases j
    exact hK00_zero x (Ioo_subset_Icc_self hx)
  have hK_diag_zero : ∀ x ∈ Icc 0 (ℓ / 2), K x x = 0 :=
    hyperbolic_half_triangle_diag_eq_zero hℓ hPm.isC0MatrixOn hQm.isC0MatrixOn hK_c2
      (fun p hp i j ↦ goursatKernel_pde_entrywise hℓ hPm hQm p hp i j) hK_Ioo_zero
      (fun x hx i j ↦
        goursatKernel_boundary_y_zero_entrywise hPm.isC0MatrixOn hQm.isC0MatrixOn x
          (Ioo_subset_Icc_self hx) i j)
  intro x hx
  have hxℓ : x ∈ Icc 0 ℓ := ⟨hx.1, by linarith [hx.2]⟩
  have hsub : Icc 0 (ℓ / 2) ⊆ Icc 0 ℓ := Icc_subset_Icc_right (by linarith)
  have hd1 := (goursatKernel_diag_hasDerivWithinAt_entrywise hℓ.le hPm.isC0MatrixOn
    hQm.isC0MatrixOn x hxℓ 0 0).mono hsub
  have hd2 : HasDerivWithinAt (fun t ↦ K t t 0 0) 0 (Icc 0 (ℓ / 2)) x :=
    (hasDerivWithinAt_const x (Icc 0 (ℓ / 2)) (0 : ℂ)).congr
      (fun t ht ↦ by simp [hK_diag_zero t ht]) (by simp [hK_diag_zero x hx])
  have heq := (hd1.derivWithin (uniqueDiffOn_Icc (half_pos hℓ) x hx)).symm.trans
    (hd2.derivWithin (uniqueDiffOn_Icc (half_pos hℓ) x hx))
  simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, Pm, Qm,
    toScalarMatrix_apply] at heq
  have hdiff : Q x - P x = 0 := by
    rcases mul_eq_zero.mp heq with hhalf | hqp
    · norm_num at hhalf
    · exact hqp
  exact (sub_eq_zero.mp hdiff).symm

/-- Liouville gauge factor `exp(-(1/2) ∫_0^x r(y) dy)` reducing first-order advection
`r(x) ∂_x u + P(x) u` to zeroth-order potential `(1/4) r^2 - (1/2) r' + P`. -/
def liouvilleFactor (r : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * ∫ y in (0 : ℝ)..x, r y)

theorem liouvilleFactor_def (r : ℝ → ℂ) (x : ℝ) :
    liouvilleFactor r x = Complex.exp (-(1 / 2 : ℂ) * ∫ y in (0 : ℝ)..x, r y) := by rfl

@[simp]
theorem liouvilleFactor_apply (r : ℝ → ℂ) (x : ℝ) :
    liouvilleFactor r x = Complex.exp (-(1 / 2 : ℂ) * ∫ y in (0 : ℝ)..x, r y) := by rfl

theorem liouvilleFactor_zero (r : ℝ → ℂ) : liouvilleFactor r 0 = 1 := by
  simp

private lemma liouvilleFactor_calculus {ℓ : ℝ} (hℓ : 0 < ℓ) {r : ℝ → ℂ}
    (hr : ContDiffOn ℝ 1 r (Icc 0 ℓ)) :
    ContDiffOn ℝ 2 (liouvilleFactor r) (Icc 0 ℓ) ∧
    (∀ x ∈ Icc 0 ℓ, derivWithin (liouvilleFactor r) (Icc 0 ℓ) x =
      -(1 / 2 : ℂ) * r x * liouvilleFactor r x) ∧
    (∀ x ∈ Icc 0 ℓ,
      derivWithin (derivWithin (liouvilleFactor r) (Icc 0 ℓ)) (Icc 0 ℓ) x =
        (-(1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) x + (1 / 4 : ℂ) * r x ^ 2) *
          liouvilleFactor r x) := by
  let r₀ : ℝ → ℂ := fun y ↦ r (projIcc 0 ℓ hℓ.le y)
  have hr₀_cont : Continuous r₀ :=
    hr.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun y ↦ Subtype.coe_prop _
  let I : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, r y
  let I₀ : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x, r₀ y
  have hI₀_deriv : ∀ x : ℝ, HasDerivAt I₀ (r₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hr₀_cont.intervalIntegrable 0 x)
      (hr₀_cont.stronglyMeasurableAtFilter _ _) hr₀_cont.continuousAt
  have hI_eq : EqOn I₀ I (Icc 0 ℓ) := fun x hx ↦
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hx.1] at hy
      simp [r₀, projIcc_of_mem hℓ.le ⟨hy.1, hy.2.trans hx.2⟩]
  have hI_deriv : ∀ x ∈ Icc 0 ℓ, HasDerivWithinAt I (r x) (Icc 0 ℓ) x := fun x hx ↦ by
    have hd := (hI₀_deriv x).hasDerivWithinAt.congr hI_eq.symm (hI_eq hx).symm
    simpa [r₀, projIcc_of_mem hℓ.le hx] using hd
  have hI_diff : DifferentiableOn ℝ I (Icc 0 ℓ) := fun x hx ↦
    (hI_deriv x hx).differentiableWithinAt
  have hudiff := uniqueDiffOn_Icc hℓ
  have hI_dw : EqOn (derivWithin I (Icc 0 ℓ)) r (Icc 0 ℓ) := fun x hx ↦
    (hI_deriv x hx).derivWithin (hudiff x hx)
  have hI_c2 : ContDiffOn ℝ 2 I (Icc 0 ℓ) := by
    have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
    rw [h2, contDiffOn_succ_iff_derivWithin hudiff]
    exact ⟨hI_diff, fun h ↦ by simp at h, hr.congr hI_dw⟩
  have hc_c2 : ContDiffOn ℝ 2 (liouvilleFactor r) (Icc 0 ℓ) := by
    have hcomp := (Complex.contDiff_exp (n := (2 : ℕ∞ω))).comp_contDiffOn
      (hI_c2.const_smul (-(1 / 2 : ℂ)))
    refine hcomp.congr fun x _ ↦ ?_
    simp [I, smul_eq_mul]
  have hc_deriv : ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (liouvilleFactor r) (-(1 / 2 : ℂ) * r x * liouvilleFactor r x)
        (Icc 0 ℓ) x := by
    intro x hx
    have harg := (hI_deriv x hx).const_mul (-(1 / 2 : ℂ))
    have hexp := (Complex.hasDerivAt_exp (-(1 / 2 : ℂ) * I x)).comp_hasDerivWithinAt x harg
    refine (hexp.congr (fun y _ ↦ rfl) rfl).congr_deriv ?_
    simp only [liouvilleFactor_def, I]
    ring
  have hc_dw : ∀ x ∈ Icc 0 ℓ,
      derivWithin (liouvilleFactor r) (Icc 0 ℓ) x =
        -(1 / 2 : ℂ) * r x * liouvilleFactor r x := fun x hx ↦
    (hc_deriv x hx).derivWithin (hudiff x hx)
  have hr_diff : DifferentiableOn ℝ r (Icc 0 ℓ) := hr.differentiableOn one_ne_zero
  have hc_dw2 : ∀ x ∈ Icc 0 ℓ,
      derivWithin (derivWithin (liouvilleFactor r) (Icc 0 ℓ)) (Icc 0 ℓ) x =
        (-(1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) x + (1 / 4 : ℂ) * r x ^ 2) *
          liouvilleFactor r x := by
    intro x hx
    have hrd := (hr_diff x hx).hasDerivWithinAt.const_mul (-(1 / 2 : ℂ))
    have hprod := hrd.mul (hc_deriv x hx)
    have hcongr := hprod.congr hc_dw (hc_dw x hx)
    rw [hcongr.derivWithin (hudiff x hx)]
    ring
  exact ⟨hc_c2, hc_dw, hc_dw2⟩

/-- **Liouville gauge reduction**: for `r ∈ C¹([0, ℓ])` and `u ∈ C^{1,2}([0, T] × [0, ℓ])`,
`W(t, x) := liouvilleFactor r x * u(t, x)` lies in `C^{1,2}([0, T] × [0, ℓ])`, satisfies
`W(t, 0) = u(t, 0)`, `∂_x W(t, 0) = -(1/2) r(0) u(t, 0) + ∂_x u(t, 0)`, and
`L_{P + (1/4) r^2 - (1/2) r'} W = liouvilleFactor r * (σ ∂_t u - ∂_x^2 u + r ∂_x u + P u)`. -/
theorem liouville_gauge_transform {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {r P : ℝ → ℂ} (hr : ContDiffOn ℝ 1 r (Icc 0 ℓ)) {u : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u) :
    let W : ℝ → ℝ → ℂ := fun t x ↦ liouvilleFactor r x * u t x
    let Peff : ℝ → ℂ := fun x ↦ P x + (1 / 4 : ℂ) * r x ^ 2 -
      (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) x
    IsC12On T ℓ W ∧
    (∀ t ∈ Icc 0 T, W t 0 = u t 0) ∧
    (∀ t ∈ Icc 0 T, dx ℓ W t 0 = -(1 / 2 : ℂ) * r 0 * u t 0 + dx ℓ u t 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      scalarEvolutionOp σ T ℓ Peff W t x =
        liouvilleFactor r x *
          (σ * dt T u t x - dxx ℓ u t x + r x * dx ℓ u t x + P x * u t x)) := by
  intro W Peff
  obtain ⟨hc_c2, hc_dw, hc_dw2⟩ := liouvilleFactor_calculus hℓ hr
  obtain ⟨hW_c12, hdt_W, hdx_W, hdxx_W⟩ := hu.mul_spatial hT hℓ hc_c2
  refine ⟨hW_c12, ?_, ?_, ?_⟩
  · intro t _
    simp [W]
  · intro t ht
    rw [hdx_W t ht 0 (left_mem_Icc.mpr hℓ.le), hc_dw 0 (left_mem_Icc.mpr hℓ.le)]
    simp
  · intro t ht x hx
    rw [scalarEvolutionOp_def, hdt_W t ht x hx, hdxx_W t ht x hx,
      hc_dw x hx, hc_dw2 x hx]
    dsimp only [W, Peff]
    ring

private lemma contDiffOn_liouvilleEffective {ℓ : ℝ} (hℓ : 0 < ℓ) {P r : ℝ → ℂ}
    (hP : ContDiffOn ℝ 1 P (Icc 0 ℓ)) (hr : ContDiffOn ℝ 2 r (Icc 0 ℓ)) :
    ContDiffOn ℝ 1
      (fun x ↦ P x + (1 / 4 : ℂ) * r x ^ 2 - (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) x)
      (Icc 0 ℓ) := by
  have hr1 : ContDiffOn ℝ 1 r (Icc 0 ℓ) := hr.of_le (by norm_num)
  have hr' : ContDiffOn ℝ 1 (derivWithin r (Icc 0 ℓ)) (Icc 0 ℓ) := by
    have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
    exact ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hℓ)).mp (h2 ▸ hr)).2.2
  exact (hP.add (contDiffOn_const.mul (hr1.pow 2))).sub (contDiffOn_const.mul hr')

/-- **Section 3 advection half-interval uniqueness**: under the Liouville gauge
`W(t, x) = exp(-(1/2) ∫_0^x r(y) dy) u(t, x)` and `W̃(t, x) = exp(-(1/2) ∫_0^x r̃(y) dy) ũ(t, x)`
with arbitrary `σ : ℂ`, `r, r̃ ∈ C²([0, ℓ])`, `r(0) = r̃(0)`, zero initial data, shared `x = 0`
Cauchy data, and `L_{Q + (1/4) r̃^2 - (1/2) r̃'} (W - W̃) = -R(t) K(x, 0)` with `R ∈ C¹([0, T])`,
`R(0) ≠ 0`, we obtain `P + (1/4) r^2 - (1/2) r' = Q + (1/4) r̃^2 - (1/2) r̃'` on `[0, ℓ / 2]`. -/
theorem section3_advection_inhomog_half_interval_uniqueness {σ : ℂ} {T ℓ : ℝ}
    (hT : 0 < T) (hℓ : 0 < ℓ) {r rTilde P Q : ℝ → ℂ}
    (hr : ContDiffOn ℝ 2 r (Icc 0 ℓ)) (hrTilde : ContDiffOn ℝ 2 rTilde (Icc 0 ℓ))
    (hP : ContDiffOn ℝ 1 P (Icc 0 ℓ)) (hQ : ContDiffOn ℝ 1 Q (Icc 0 ℓ))
    (hr0 : r 0 = rTilde 0)
    {R : ℝ → ℂ} (hR : ContDiffOn ℝ 1 R (Icc 0 T)) (hR0 : R 0 ≠ 0)
    {u uTilde : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u) (huTilde : IsC12On T ℓ uTilde)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      let Peff : ℝ → ℂ := fun y ↦
        P y + (1 / 4 : ℂ) * r y ^ 2 - (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) y
      let Qeff : ℝ → ℂ := fun y ↦
        Q y + (1 / 4 : ℂ) * rTilde y ^ 2 - (1 / 2 : ℂ) * derivWithin rTilde (Icc 0 ℓ) y
      let w : ℝ → ℝ → ℂ := fun τ y ↦
        liouvilleFactor r y * u τ y - liouvilleFactor rTilde y * uTilde τ y
      scalarEvolutionOp σ T ℓ Qeff w t x =
        -R t * goursatKernel ℓ (toScalarMatrix Peff) (toScalarMatrix Qeff) x 0 0 0)
    (hinit_u : ∀ x ∈ Ioo 0 ℓ, u 0 x = 0) (hinit_uTilde : ∀ x ∈ Ioo 0 ℓ, uTilde 0 x = 0)
    (hdir : ∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0)
    (hneu : ∀ t ∈ Ioo 0 T, dx ℓ u t 0 = dx ℓ uTilde t 0) :
    ∀ x ∈ Icc 0 (ℓ / 2),
      P x + (1 / 4 : ℂ) * r x ^ 2 - (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) x =
        Q x + (1 / 4 : ℂ) * rTilde x ^ 2 - (1 / 2 : ℂ) * derivWithin rTilde (Icc 0 ℓ) x := by
  let Peff : ℝ → ℂ := fun y ↦
    P y + (1 / 4 : ℂ) * r y ^ 2 - (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) y
  let Qeff : ℝ → ℂ := fun y ↦
    Q y + (1 / 4 : ℂ) * rTilde y ^ 2 - (1 / 2 : ℂ) * derivWithin rTilde (Icc 0 ℓ) y
  let W : ℝ → ℝ → ℂ := fun τ y ↦ liouvilleFactor r y * u τ y
  let WTilde : ℝ → ℝ → ℂ := fun τ y ↦ liouvilleFactor rTilde y * uTilde τ y
  let w : ℝ → ℝ → ℂ := fun τ y ↦ W τ y - WTilde τ y
  have hr1 : ContDiffOn ℝ 1 r (Icc 0 ℓ) := hr.of_le (by norm_num)
  have hrTilde1 : ContDiffOn ℝ 1 rTilde (Icc 0 ℓ) := hrTilde.of_le (by norm_num)
  obtain ⟨hW_c12, hW_0, hW_dx, _⟩ := liouville_gauge_transform (P := P) (σ := σ) hT hℓ hr1 hu
  obtain ⟨hWT_c12, hWT_0, hWT_dx, _⟩ :=
    liouville_gauge_transform (P := Q) (σ := σ) hT hℓ hrTilde1 huTilde
  have hw_eq : w = W - WTilde := rfl
  have hw_c12 : IsC12On T ℓ w := hw_eq ▸ hW_c12.sub hT hℓ hWT_c12
  have hw_init : ∀ x ∈ Ioo 0 ℓ, w 0 x = 0 := fun x hx ↦ by
    dsimp only [w, W, WTilde]
    rw [hinit_u x hx, hinit_uTilde x hx, mul_zero, mul_zero, sub_zero]
  have hw_dir : ∀ t ∈ Ioo 0 T, w t 0 = 0 := fun t ht ↦ by
    have htI := Ioo_subset_Icc_self ht
    have h1 : W t 0 = u t 0 := hW_0 t htI
    have h2 : WTilde t 0 = uTilde t 0 := hWT_0 t htI
    dsimp only [w]
    rw [h1, h2, hdir t ht, sub_self]
  have hw_neu : ∀ t ∈ Ioo 0 T, dx ℓ w t 0 = 0 := fun t ht ↦ by
    have htI := Ioo_subset_Icc_self ht
    rw [hw_eq, hW_c12.dx_sub hℓ hWT_c12 htI (left_mem_Icc.mpr hℓ.le),
      hW_dx t htI, hWT_dx t htI, hr0, hdir t ht, hneu t ht, sub_self]
  exact section3_inhomog_half_interval_uniqueness hT hℓ
    (contDiffOn_liouvilleEffective hℓ hP hr) (contDiffOn_liouvilleEffective hℓ hQ hrTilde)
    hR hR0 hw_c12 hpde hw_init hw_dir hw_neu

/-- Direct Goursat-transformed version of `section3_advection_inhomog_half_interval_uniqueness`,
where `w(t, x) = (transformOp K_eff W)(t, x) - W̃(t, x)` satisfies
`L_{Qeff} w = -R(t) K_eff(x, 0)`. -/
theorem section3_advection_goursat_inhomog_half_interval_uniqueness {σ : ℂ}
    {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {r rTilde P Q : ℝ → ℂ}
    (hr : ContDiffOn ℝ 2 r (Icc 0 ℓ)) (hrTilde : ContDiffOn ℝ 2 rTilde (Icc 0 ℓ))
    (hP : ContDiffOn ℝ 1 P (Icc 0 ℓ)) (hQ : ContDiffOn ℝ 1 Q (Icc 0 ℓ))
    (hr0 : r 0 = rTilde 0)
    {R : ℝ → ℂ} (hR : ContDiffOn ℝ 1 R (Icc 0 T)) (hR0 : R 0 ≠ 0)
    {u uTilde : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u) (huTilde : IsC12On T ℓ uTilde)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      let Peff : ℝ → ℂ := fun y ↦
        P y + (1 / 4 : ℂ) * r y ^ 2 - (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) y
      let Qeff : ℝ → ℂ := fun y ↦
        Q y + (1 / 4 : ℂ) * rTilde y ^ 2 - (1 / 2 : ℂ) * derivWithin rTilde (Icc 0 ℓ) y
      let Keff := goursatKernel ℓ (toScalarMatrix Peff) (toScalarMatrix Qeff)
      let W : ℝ → ℝ → ℂ := fun τ y ↦ liouvilleFactor r y * u τ y
      let WTilde : ℝ → ℝ → ℂ := fun τ y ↦ liouvilleFactor rTilde y * uTilde τ y
      let w : ℝ → ℝ → ℂ := fun τ y ↦ transformOp Keff (toVec1 W) τ y 0 - WTilde τ y
      scalarEvolutionOp σ T ℓ Qeff w t x = -R t * Keff x 0 0 0)
    (hinit_u : ∀ x ∈ Ioo 0 ℓ, u 0 x = 0) (hinit_uTilde : ∀ x ∈ Ioo 0 ℓ, uTilde 0 x = 0)
    (hdir : ∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0)
    (hneu : ∀ t ∈ Ioo 0 T, dx ℓ u t 0 = dx ℓ uTilde t 0) :
    ∀ x ∈ Icc 0 (ℓ / 2),
      P x + (1 / 4 : ℂ) * r x ^ 2 - (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) x =
        Q x + (1 / 4 : ℂ) * rTilde x ^ 2 - (1 / 2 : ℂ) * derivWithin rTilde (Icc 0 ℓ) x := by
  let Peff : ℝ → ℂ := fun y ↦
    P y + (1 / 4 : ℂ) * r y ^ 2 - (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) y
  let Qeff : ℝ → ℂ := fun y ↦
    Q y + (1 / 4 : ℂ) * rTilde y ^ 2 - (1 / 2 : ℂ) * derivWithin rTilde (Icc 0 ℓ) y
  let Keff := goursatKernel ℓ (toScalarMatrix Peff) (toScalarMatrix Qeff)
  let W : ℝ → ℝ → ℂ := fun τ y ↦ liouvilleFactor r y * u τ y
  let WTilde : ℝ → ℝ → ℂ := fun τ y ↦ liouvilleFactor rTilde y * uTilde τ y
  let V : ℝ → ℝ → (Fin 1 → ℂ) := transformOp Keff (toVec1 W)
  let V0 : ℝ → ℝ → ℂ := fun τ y ↦ V τ y 0
  let w : ℝ → ℝ → ℂ := fun τ y ↦ V0 τ y - WTilde τ y
  have hPeff_c1 := contDiffOn_liouvilleEffective hℓ hP hr
  have hQeff_c1 := contDiffOn_liouvilleEffective hℓ hQ hrTilde
  have hr1 : ContDiffOn ℝ 1 r (Icc 0 ℓ) := hr.of_le (by norm_num)
  have hrTilde1 : ContDiffOn ℝ 1 rTilde (Icc 0 ℓ) := hrTilde.of_le (by norm_num)
  obtain ⟨hW_c12, hW_0, hW_dx, _⟩ := liouville_gauge_transform (P := P) (σ := σ) hT hℓ hr1 hu
  obtain ⟨hWT_c12, hWT_0, hWT_dx, _⟩ :=
    liouville_gauge_transform (P := Q) (σ := σ) hT hℓ hrTilde1 huTilde
  have hPm : IsC1MatrixOn ℓ (toScalarMatrix Peff) := isC1MatrixOn_toScalarMatrix hPeff_c1
  have hQm : IsC1MatrixOn ℓ (toScalarMatrix Qeff) := isC1MatrixOn_toScalarMatrix hQeff_c1
  obtain ⟨hV_c12, _, hdx_V⟩ :=
    isC12On_transformOp_of_goursatKernel hT hℓ hPm hQm hW_c12.toVec1
  have hV_pi : ∀ i : Fin 1, IsC12On T ℓ (fun τ y ↦ V τ y i) := isC12On_pi_iff.mp hV_c12
  have hV0_c12 : IsC12On T ℓ V0 := hV_pi 0
  have hw_eq : w = V0 - WTilde := rfl
  have hw_c12 : IsC12On T ℓ w := hw_eq ▸ hV0_c12.sub hT hℓ hWT_c12
  have hu0_Icc : ∀ x ∈ Icc 0 ℓ, u 0 x = 0 :=
    Set.EqOn.of_subset_closure hinit_u
      (hu.continuousOn.comp (Continuous.continuousOn (Continuous.prodMk_right 0))
        fun _ hx ↦ ⟨left_mem_Icc.mpr hT.le, hx⟩)
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hℓ.ne])
  have hw_init : ∀ x ∈ Ioo 0 ℓ, w 0 x = 0 := fun x hx ↦ by
    have hV0_zero : V0 0 x = 0 := by
      dsimp only [V0, V]
      rw [transformOp_apply, Pi.add_apply, toVec1_apply]
      have hW0 : W 0 x = 0 := by simp [W, hu0_Icc x (Ioo_subset_Icc_self hx)]
      have hint : ∫ y in (0 : ℝ)..x, Keff x y *ᵥ toVec1 W 0 y = 0 := by
        have hcongr : ∫ y in (0 : ℝ)..x, Keff x y *ᵥ toVec1 W 0 y =
            ∫ _y in (0 : ℝ)..x, (0 : Fin 1 → ℂ) :=
          intervalIntegral.integral_congr fun y hy ↦ by
            rw [uIcc_of_le hx.1.le] at hy
            have hWy : toVec1 W 0 y = 0 := by
              ext _; simp [W, hu0_Icc y ⟨hy.1, hy.2.trans hx.2.le⟩]
            rw [hWy, Matrix.mulVec_zero]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hint, Pi.zero_apply, add_zero, hW0]
    dsimp only [w]
    rw [hV0_zero, zero_sub]
    simp [WTilde, hinit_uTilde x hx]
  have hV0_dir : ∀ t ∈ Icc 0 T, V0 t 0 = W t 0 := fun t _ ↦ by
    dsimp only [V0, V]
    simp [transformOp_apply]
  have hw_dir : ∀ t ∈ Ioo 0 T, w t 0 = 0 := fun t ht ↦ by
    have htI := Ioo_subset_Icc_self ht
    have h1 : W t 0 = u t 0 := hW_0 t htI
    have h2 : WTilde t 0 = uTilde t 0 := hWT_0 t htI
    dsimp only [w]
    rw [hV0_dir t htI, h1, h2, hdir t ht, sub_self]
  have hw_neu : ∀ t ∈ Ioo 0 T, dx ℓ w t 0 = 0 := fun t ht ↦ by
    have htI := Ioo_subset_Icc_self ht
    have h0I : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.mpr hℓ.le
    have hW_pi : ∀ i : Fin 1, IsC12On T ℓ (fun τ y ↦ toVec1 W τ y i) :=
      isC12On_pi_iff.mp hW_c12.toVec1
    have hdx_V0 : dx ℓ V0 t 0 = dx ℓ W t 0 := by
      have hV0 := IsC12On.dx_apply hV_pi htI h0I 0
      have hV_step0 := congrFun (hdx_V t htI 0 h0I) 0
      dsimp only [V0]
      rw [← hV0, hV_step0]
      simp only [Pi.add_apply, intervalIntegral.integral_same]
      rw [IsC12On.dx_apply hW_pi htI h0I 0,
        goursatKernel_zero_zero hℓ.le hPm.isC0MatrixOn hQm.isC0MatrixOn]
      simp [Matrix.zero_mulVec]
    rw [hw_eq, hV0_c12.dx_sub hℓ hWT_c12 htI h0I, hdx_V0, hW_dx t htI, hWT_dx t htI,
      hr0, hdir t ht, hneu t ht, sub_self]
  exact section3_inhomog_half_interval_uniqueness hT hℓ hPeff_c1 hQeff_c1 hR hR0 hw_c12
    hpde hw_init hw_dir hw_neu

/-- Joint non-vacuity check for `section3_inhomog_half_interval_uniqueness` and
`section3_advection_inhomog_half_interval_uniqueness` with nonzero coefficients `σ = 1`,
`P = Q = 1`, `r = r̃ = 1`, `R(t) = 1 + t` (`R(0) = 1 ≠ 0`), and `w = u = ũ = 0`. -/
theorem section3_inhomog_nonvacuous {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    ∃ (σ : ℂ) (r rTilde P Q R : ℝ → ℂ) (w u uTilde : ℝ → ℝ → ℂ),
      σ ≠ 0 ∧ r 0 ≠ 0 ∧ P 0 ≠ 0 ∧ Q 0 ≠ 0 ∧ R 0 ≠ 0 ∧ r 0 = rTilde 0 ∧
      (∃ t ∈ Ioo 0 T, R t ≠ 0) ∧ (∃ x ∈ Ioo 0 ℓ, Q x ≠ 0) ∧
      ContDiffOn ℝ 2 r (Icc 0 ℓ) ∧ ContDiffOn ℝ 2 rTilde (Icc 0 ℓ) ∧
      ContDiffOn ℝ 1 P (Icc 0 ℓ) ∧ ContDiffOn ℝ 1 Q (Icc 0 ℓ) ∧
      ContDiffOn ℝ 1 R (Icc 0 T) ∧
      IsC12On T ℓ w ∧ IsC12On T ℓ u ∧ IsC12On T ℓ uTilde ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
        scalarEvolutionOp σ T ℓ Q w t x =
          -R t * goursatKernel ℓ (toScalarMatrix P) (toScalarMatrix Q) x 0 0 0) ∧
      (∀ x ∈ Ioo 0 ℓ, w 0 x = 0) ∧ (∀ t ∈ Ioo 0 T, w t 0 = 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ w t 0 = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
        let Peff : ℝ → ℂ := fun y ↦
          P y + (1 / 4 : ℂ) * r y ^ 2 - (1 / 2 : ℂ) * derivWithin r (Icc 0 ℓ) y
        let Qeff : ℝ → ℂ := fun y ↦
          Q y + (1 / 4 : ℂ) * rTilde y ^ 2 - (1 / 2 : ℂ) * derivWithin rTilde (Icc 0 ℓ) y
        let diff : ℝ → ℝ → ℂ := fun τ y ↦
          liouvilleFactor r y * u τ y - liouvilleFactor rTilde y * uTilde τ y
        scalarEvolutionOp σ T ℓ Qeff diff t x =
          -R t * goursatKernel ℓ (toScalarMatrix Peff) (toScalarMatrix Qeff) x 0 0 0) ∧
      (∀ x ∈ Ioo 0 ℓ, u 0 x = 0) ∧ (∀ x ∈ Ioo 0 ℓ, uTilde 0 x = 0) ∧
      (∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧ (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = dx ℓ uTilde t 0) := by
  let R : ℝ → ℂ := fun t ↦ 1 + (t : ℂ)
  have hR : ContDiffOn ℝ 1 R (Icc 0 T) :=
    contDiffOn_const.add (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_id)
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, R, 0, 0, 0,
    one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, by simp [R], rfl,
    ⟨T / 2, ⟨by linarith, by linarith⟩, fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp [R] at hre; linarith⟩,
    ⟨ℓ / 2, ⟨by linarith, by linarith⟩, one_ne_zero⟩,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, hR,
    IsC12On.zero T ℓ, IsC12On.zero T ℓ, IsC12On.zero T ℓ, ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp [dx_zero], ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp [dx_zero]⟩
  · intro t _ x hx
    have hK0 : goursatKernel ℓ (toScalarMatrix (fun _ ↦ (1 : ℂ)))
        (toScalarMatrix (fun _ ↦ (1 : ℂ))) x 0 = 0 := by
      have hp : (x, (0 : ℝ)) ∈ omegaSub ℓ :=
        mem_omegaSub_iff.mpr ⟨le_rfl, hx.1.le, hx.2.le⟩
      exact goursatKernel_eq_zero_of_eqOn hℓ.le
        (isC1MatrixOn_toScalarMatrix contDiffOn_const).isC0MatrixOn
        (isC1MatrixOn_toScalarMatrix contDiffOn_const).isC0MatrixOn
        ⟨hℓ.le, le_rfl⟩ (fun _ _ ↦ rfl) (x, 0) hp
    simp [scalarEvolutionOp_def, hK0]
  · intro t _ x hx
    dsimp only
    let Peff : ℝ → ℂ := fun y ↦
      (1 : ℂ) + (1 / 4 : ℂ) * 1 ^ 2 - (1 / 2 : ℂ) * derivWithin (fun _ ↦ (1 : ℂ)) (Icc 0 ℓ) y
    have hPeff_c0 : IsC0MatrixOn ℓ (toScalarMatrix Peff) :=
      (isC1MatrixOn_toScalarMatrix (contDiffOn_liouvilleEffective hℓ contDiffOn_const
        contDiffOn_const)).isC0MatrixOn
    have hK0 : goursatKernel ℓ (toScalarMatrix Peff) (toScalarMatrix Peff) x 0 = 0 := by
      have hp : (x, (0 : ℝ)) ∈ omegaSub ℓ :=
        mem_omegaSub_iff.mpr ⟨le_rfl, hx.1.le, hx.2.le⟩
      exact goursatKernel_eq_zero_of_eqOn hℓ.le hPeff_c0 hPeff_c0
        ⟨hℓ.le, le_rfl⟩ (fun _ _ ↦ rfl) (x, 0) hp
    have hK00 : goursatKernel ℓ (toScalarMatrix Peff) (toScalarMatrix Peff) x 0 0 0 = 0 := by
      rw [hK0]; rfl
    change scalarEvolutionOp 1 T ℓ Peff _ t x =
      -R t * goursatKernel ℓ (toScalarMatrix Peff) (toScalarMatrix Peff) x 0 0 0
    rw [hK00, mul_zero, scalarEvolutionOp_def]
    simp [dt_def, dxx_def]

end Section3Uniqueness

end Papers.arxiv_2407_12205
