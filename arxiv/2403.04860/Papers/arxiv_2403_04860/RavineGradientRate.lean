module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v2), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2403_04860.ExtrapolationDefs
public import Papers.arxiv_2403_04860.StochasticNesterov

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2403_04860.ParameterClasses
import Papers.arxiv_2403_04860.StochasticRavine

/-!
# Gradient Convergence Rate of the Stochastic Ravine Method (`arxiv-2403.04860`)

Constitutive Ravine velocity-gradient recurrences, the gradient Lyapunov functional `E_k` and
associated quadratic form `R(X, Y)`, thresholded (`K₀ ≥ 1`) convergence and gradient-summability
engines for extrapolated Nesterov and Ravine trajectories, and almost-sure `∑_k t_{k+1}^2
‖∇f(y_k)‖^2 < ∞` summability and `o(1 / t_k)` gradient decay of `(SRAG)_{\alpha_{k+1}}` under
standard Lean axioms from Section 4.2 of Hedy Attouch, Jalal Fadili, and Vyacheslav Kungurtsev,
*"The stochastic Ravine accelerated gradient method with general extrapolation coefficients"*
(`arXiv:2403.04860v2`).

## Main declarations

- **Constitutive Ravine equations**:
  - `Papers.«arxiv-2403.04860».srag_constitutive_alpha_eq`,
    `Papers.«arxiv-2403.04860».srag_constitutive_extrapWeight_eq`,
    `Papers.«arxiv-2403.04860».srag_constitutive_extrapWeight_tiltedObj_eq`: constitutive
    velocity-gradient recurrences for `(SRAG)_{\alpha_{k+1}}`.
  - `Papers.«arxiv-2403.04860».srag_anchor_eq_snagAnchor`: exact identity between the Ravine
    anchor `y_k + h (t_{k+1} - 1) (v_k + h ∇f_{k-1}(y_{k-1}))` and `snagAnchor`.
- **Gradient quadratic form `R(X, Y)`**:
  - `Papers.«arxiv-2403.04860».ravineGradQuadForm`,
    `Papers.«arxiv-2403.04860».ravineGradQuadForm_min_apply`,
    `Papers.«arxiv-2403.04860».ravineGradQuadForm_ge`: quadratic form `R(X, Y)` and its sharp
    global minimum over `X` at `(1 - h^2 L) • Y`.
  - `Papers.«arxiv-2403.04860».not_forall_ravineGradQuadForm_ge_literal`: counterexample to the
    literal `(2 - h^2 L)` factor in the intermediate display for `\min_X R(X, Y)`.
- **Gradient summability and `o(1 / t_k)` decay**:
  - `Papers.«arxiv-2403.04860».sragGradLyapunovE`: Ravine gradient Lyapunov functional `E_k`.
  - `Papers.«arxiv-2403.04860».snagExtrap_convergence_from`,
    `Papers.«arxiv-2403.04860».snagExtrap_ae_summable_extrapWeight_sq_norm_gradient_sq_from`:
    thresholded (`K₀ ≥ 1`) convergence and gradient-summability engines for general two-point
    extrapolated `(SNAG)` rollouts.
  - `Papers.«arxiv-2403.04860».srag_ae_summable_extrapWeight_sq_norm_gradient_sq_from`,
    `Papers.«arxiv-2403.04860».srag_ae_summable_extrapWeight_sq_norm_gradient_sq_varStep`,
    `Papers.«arxiv-2403.04860».srag_ae_summable_extrapWeight_sq_norm_gradient_sq`: almost-sure
    weighted squared-gradient summability and convergence of `∇f(y_k)` to `0`.
  - `Papers.«arxiv-2403.04860».srag_gradient_isLittleO_from`,
    `Papers.«arxiv-2403.04860».srag_gradient_isLittleO`: almost-sure `o(1 / t_k)` decay of
    `‖∇f(y_k)‖`.

## Source correspondence

From `main.tex` (`arXiv:2403.04860v2`):
- Constitutive Ravine equations (Lemma 4.3, `\label{lem:ravseq}`, `\label{dyn-Rav-2-12-2021_p}`,
  `\label{dyn-Rav-1-12-2021_p}`, lines 1245–1295, and anchor `z_k`, line 1344):
  `Papers.«arxiv-2403.04860».srag_constitutive_alpha_eq`,
  `Papers.«arxiv-2403.04860».srag_constitutive_extrapWeight_eq`,
  `Papers.«arxiv-2403.04860».srag_constitutive_extrapWeight_tiltedObj_eq`,
  `Papers.«arxiv-2403.04860».srag_anchor_eq_snagAnchor`.
- Quadratic form `R(X, Y)` (`\label{eq:basic_Lyap_3112}`, `\label{R_positive}`, lines 1516–1531):
  `Papers.«arxiv-2403.04860».ravineGradQuadForm`,
  `Papers.«arxiv-2403.04860».ravineGradQuadForm_min_apply`,
  `Papers.«arxiv-2403.04860».ravineGradQuadForm_ge`,
  `Papers.«arxiv-2403.04860».not_forall_ravineGradQuadForm_ge_literal`.
- Gradient convergence rate and `o(1 / t_k)` consequence (Theorem 4.4 `\label{thm:SRAGgrad}`,
  lines 1301–1601, and Remark 4.5, lines 1603–1608):
  `Papers.«arxiv-2403.04860».sragGradLyapunovE`,
  `Papers.«arxiv-2403.04860».snagExtrap_convergence_from`,
  `Papers.«arxiv-2403.04860».snagExtrap_ae_summable_extrapWeight_sq_norm_gradient_sq_from`,
  `Papers.«arxiv-2403.04860».srag_ae_summable_extrapWeight_sq_norm_gradient_sq_from`,
  `Papers.«arxiv-2403.04860».srag_ae_summable_extrapWeight_sq_norm_gradient_sq_varStep`,
  `Papers.«arxiv-2403.04860».srag_ae_summable_extrapWeight_sq_norm_gradient_sq`,
  `Papers.«arxiv-2403.04860».srag_gradient_isLittleO_from`,
  `Papers.«arxiv-2403.04860».srag_gradient_isLittleO`.

## Formalization notes

In `main.tex` (`arXiv:2403.04860v2`), equation `(32)`
(`\label{R_positive}`, line 1530) writes `(2 - h^2 L)` in place of the exact algebraic factor
`(1 - h^2 L)` when simplifying `\min_X R(X, Y)` at `\bar{X} = (1 - h^2 L) Y`:
`ravineGradQuadForm_min_apply` and `ravineGradQuadForm_ge` establish the exact lower bound
`(h^4 t_{k+1} / 2) ((t_{k+1} - 1)(1 - h^2 L) - 1) ‖Y‖^2`, while
`not_forall_ravineGradQuadForm_ge_literal` exhibits a concrete counterexample to the literal
`(2 - h^2 L)` inequality at `h = 1`, `L = 1`, `α_k = 2/3`, `k = 1`, and nonzero `Y`. Theorem 4.4
(`\label{thm:SRAGgrad}`) itself holds in full for all `s ∈ (0, 1 / L]` without any change of
hypotheses, as proved in `srag_ae_summable_extrapWeight_sq_norm_gradient_sq`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2403_04860

/-! ### 1. Constitutive Ravine equations and anchor identification -/

section ConstitutiveEquations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma smul_ravineVel_add_eq_sub_sragIterW {f : H → ℝ} {h : ℝ} (hh : h ≠ 0)
    {α : ℕ → ℝ} {e : ℕ → H} {y₀ : H} (j : ℕ) :
    let y := sragIterY f (fun _ ↦ h ^ 2) α e y₀
    h • (ravineVel h y j + h • (gradient f (y (j - 1)) + e (j - 1))) =
      y j - sragIterW f (fun _ ↦ h ^ 2) α e y₀ (j - 1) := by
  dsimp only
  rw [ravineVel_apply, smul_add, smul_smul, smul_smul, mul_one_div_cancel hh, one_smul,
    ← sq, sragIterW_def]
  abel

/-- Constitutive velocity-gradient identity in terms of `α_k` for `(SRAG)` with constant step
`h^2` (`h ≠ 0`, `k ≥ 2`). -/
theorem srag_constitutive_alpha_eq {f : H → ℝ} {h : ℝ} (hh : h ≠ 0) {α : ℕ → ℝ} {e : ℕ → H}
    {y₀ : H} {k : ℕ} (hk : 2 ≤ k) :
    let y := sragIterY f (fun _ ↦ h ^ 2) α e y₀
    let g := fun j ↦ gradient f (y j) + e j
    (ravineVel h y k + h • g (k - 1)) - α k • (ravineVel h y (k - 1) + h • g (k - 2)) =
      -(h * α k) • g (k - 1) := by
  intro y g
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  set w := sragIterW f (fun _ ↦ h ^ 2) α e y₀
  have h1 : h • (ravineVel h y (m + 2) + h • g (m + 1)) = y (m + 2) - w (m + 1) := by
    simpa only [show m + 2 - 1 = m + 1 by omega] using
      smul_ravineVel_add_eq_sub_sragIterW (f := f) (α := α) (e := e) (y₀ := y₀) hh (m + 2)
  have h2 : h • (ravineVel h y (m + 1) + h • g m) = y (m + 1) - w m := by
    simpa only [Nat.add_sub_cancel] using
      smul_ravineVel_add_eq_sub_sragIterW (f := f) (α := α) (e := e) (y₀ := y₀) hh (m + 1)
  have hy_step : y (m + 2) - w (m + 1) = α (m + 2) • (w (m + 1) - w m) := by
    dsimp only [y, w]
    rw [sragIterY_succ_succ, add_sub_cancel_left]
  have hw_step : w (m + 1) - w m = (y (m + 1) - w m) - (h ^ 2) • g (m + 1) := by
    dsimp only [w, y, g]
    rw [sragIterW_def]
    abel
  have hsmul : h • ((ravineVel h y (m + 2) + h • g (m + 1)) -
      α (m + 2) • (ravineVel h y (m + 1) + h • g m)) =
      h • (-(h * α (m + 2)) • g (m + 1)) := by
    rw [smul_sub, smul_comm h (α (m + 2)), h1, h2, hy_step, hw_step, smul_sub, sub_sub_cancel_left,
      ← neg_smul, smul_smul, smul_smul]
    congr 1
    ring
  simpa only [inv_smul_smul₀ hh] using congrArg (h⁻¹ • ·) hsmul

/-- Constitutive velocity-gradient identity in terms of `extrapWeight α` for `(SRAG)` with
constant step `h^2` (`h ≠ 0`, `k ≥ 2`). -/
theorem srag_constitutive_extrapWeight_eq {f : H → ℝ} {h : ℝ} (hh : h ≠ 0) {α : ℕ → ℝ}
    {e : ℕ → H} {y₀ : H} {k : ℕ} (hk : 2 ≤ k)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j) :
    let y := sragIterY f (fun _ ↦ h ^ 2) α e y₀
    let g := fun j ↦ gradient f (y j) + e j
    extrapWeight α (k + 1) • (ravineVel h y k + h • g (k - 1)) -
        (extrapWeight α k - 1) • (ravineVel h y (k - 1) + h • g (k - 2)) =
      -(h * (extrapWeight α k - 1)) • g (k - 1) := by
  intro y g
  have hbase := congrArg (extrapWeight α (k + 1) • ·)
    (srag_constitutive_alpha_eq (f := f) (α := α) (e := e) (y₀ := y₀) hh hk)
  dsimp only at hbase
  have htk := extrapWeight_sub_one_eq_mul (by omega : 1 ≤ k) hsum
  rw [smul_sub, smul_smul, mul_comm (extrapWeight α (k + 1)) (α k), ← htk] at hbase
  refine hbase.trans ?_
  dsimp only [y, g]
  rw [smul_smul]
  congr 1
  rw [htk]
  ring

/-- Constitutive velocity-gradient identity written in terms of the linearly tilted objective
`tiltedObj f (e j)` under `Differentiable ℝ f` and `SatisfiesK0 α`. -/
theorem srag_constitutive_extrapWeight_tiltedObj_eq {f : H → ℝ} (hf_diff : Differentiable ℝ f)
    {h : ℝ} (hh : h ≠ 0) {α : ℕ → ℝ} (hk0 : SatisfiesK0 α) {e : ℕ → H} {y₀ : H} {k : ℕ}
    (hk : 2 ≤ k) :
    let y := sragIterY f (fun _ ↦ h ^ 2) α e y₀
    extrapWeight α (k + 1) •
        (ravineVel h y k + h • gradient (tiltedObj f (e (k - 1))) (y (k - 1))) -
      (extrapWeight α k - 1) •
        (ravineVel h y (k - 1) + h • gradient (tiltedObj f (e (k - 2))) (y (k - 2))) =
      -(h * (extrapWeight α k - 1)) • gradient (tiltedObj f (e (k - 1))) (y (k - 1)) := by
  intro y
  simp only [gradient_tiltedObj hf_diff]
  exact srag_constitutive_extrapWeight_eq hh hk (satisfiesK0_iff.mp hk0 (k + 1) (by omega))

/-- Exact identification of the Ravine anchor `y_k + (h (t_{k+1} - 1)) (v_k + h (∇f(y_{k-1}) +
e_{k-1}))` with `snagAnchor` along the corresponding `(SNAG)` trajectory (`h ≠ 0`, `k ≥ 1`). -/
theorem srag_anchor_eq_snagAnchor {f : H → ℝ} {h : ℝ} (hh : h ≠ 0) {α : ℕ → ℝ} {e : ℕ → H}
    {y₀ : H} {k : ℕ} (hk : 1 ≤ k)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j) :
    let y := sragIterY f (fun _ ↦ h ^ 2) α e y₀
    y k + (h * (extrapWeight α (k + 1) - 1)) •
        (ravineVel h y k + h • (gradient f (y (k - 1)) + e (k - 1))) =
      snagAnchor α (snagGenIter f (fun _ ↦ h ^ 2) α e y₀
        (sragIterW f (fun _ ↦ h ^ 2) α e y₀ 0)) k := by
  intro y
  set x := snagGenIter f (fun _ ↦ h ^ 2) α e y₀ (sragIterW f (fun _ ↦ h ^ 2) α e y₀ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hvel : h • (ravineVel h y (m + 1) + h • (gradient f (y m) + e m)) =
      y (m + 1) - sragIterW f (fun _ ↦ h ^ 2) α e y₀ m := by
    simpa only [Nat.add_sub_cancel] using
      smul_ravineVel_add_eq_sub_sragIterW (f := f) (α := α) (e := e) (y₀ := y₀) hh (m + 1)
  have hw_eq : sragIterW f (fun _ ↦ h ^ 2) α e y₀ m = x (m + 1) :=
    (srag_to_snagGenIter_succ m).symm
  have hy_eq : y (m + 1) = snagExtrap α x (m + 1) :=
    sragIterY_eq_snagExtrap (Nat.le_add_left 1 m)
  simp only [Nat.add_sub_cancel]
  rw [mul_comm h _, ← smul_smul, hvel, hw_eq, hy_eq, snagExtrap_succ, add_sub_cancel_left,
    snagAnchor_apply, Nat.add_sub_cancel, smul_smul,
    extrapWeight_eq_one_add_mul (Nat.le_add_left 1 m) hsum]
  set d := x (m + 1) - x m
  rw [(sub_add_cancel (x (m + 1)) (x m)).symm,
    show (1 : ℝ) + α (m + 1) * extrapWeight α (m + 1 + 1) =
      1 + (α (m + 1) + (extrapWeight α (m + 1 + 1) - 1) * α (m + 1)) by ring,
    add_smul, add_smul, one_smul]
  dsimp only [d]
  abel

end ConstitutiveEquations

/-! ### 2. Quadratic form `R(X, Y)` and sharp minimum -/

section QuadraticForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic form `R(X, Y)` controlling consecutive gradient vectors in the Ravine gradient
Lyapunov analysis. -/
def ravineGradQuadForm (h : ℝ) (L : ℝ≥0) (α : ℕ → ℝ) (k : ℕ) (X Y : H) : ℝ :=
  (h ^ 2 / (2 * (L : ℝ))) * (extrapWeight α (k + 1) - 1) * extrapWeight α (k + 1) *
      ‖Y - X‖ ^ 2 +
    (1 / 2 : ℝ) * h ^ 4 * extrapWeight α (k + 1) *
      (2 * extrapWeight α (k + 2) + extrapWeight α (k + 1) - 2) * ‖Y‖ ^ 2 -
    h ^ 3 * extrapWeight α (k + 1) *
      ⟪Y, -(h * (extrapWeight α (k + 1) - 1)) • X +
        (h * (extrapWeight α (k + 1) + extrapWeight α (k + 2) - 1)) • Y⟫_ℝ

/-- Definitional unfolding of `ravineGradQuadForm`. -/
theorem ravineGradQuadForm_def (h : ℝ) (L : ℝ≥0) (α : ℕ → ℝ) (k : ℕ) :
    ravineGradQuadForm (H := H) h L α k = fun X Y ↦
      (h ^ 2 / (2 * (L : ℝ))) * (extrapWeight α (k + 1) - 1) * extrapWeight α (k + 1) *
          ‖Y - X‖ ^ 2 +
        (1 / 2 : ℝ) * h ^ 4 * extrapWeight α (k + 1) *
          (2 * extrapWeight α (k + 2) + extrapWeight α (k + 1) - 2) * ‖Y‖ ^ 2 -
        h ^ 3 * extrapWeight α (k + 1) *
          ⟪Y, -(h * (extrapWeight α (k + 1) - 1)) • X +
            (h * (extrapWeight α (k + 1) + extrapWeight α (k + 2) - 1)) • Y⟫_ℝ := by
  rfl

/-- Evaluation formula for `ravineGradQuadForm`. -/
@[simp, grind =]
theorem ravineGradQuadForm_apply (h : ℝ) (L : ℝ≥0) (α : ℕ → ℝ) (k : ℕ) (X Y : H) :
    ravineGradQuadForm h L α k X Y =
      (h ^ 2 / (2 * (L : ℝ))) * (extrapWeight α (k + 1) - 1) * extrapWeight α (k + 1) *
          ‖Y - X‖ ^ 2 +
        (1 / 2 : ℝ) * h ^ 4 * extrapWeight α (k + 1) *
          (2 * extrapWeight α (k + 2) + extrapWeight α (k + 1) - 2) * ‖Y‖ ^ 2 -
        h ^ 3 * extrapWeight α (k + 1) *
          ⟪Y, -(h * (extrapWeight α (k + 1) - 1)) • X +
            (h * (extrapWeight α (k + 1) + extrapWeight α (k + 2) - 1)) • Y⟫_ℝ := by
  rfl

/-- Exact evaluation of `ravineGradQuadForm` at its minimizer `X = (1 - h^2 L) • Y` (`0 < L`). -/
theorem ravineGradQuadForm_min_apply (h : ℝ) {L : ℝ≥0} (hL : 0 < L) (α : ℕ → ℝ) (k : ℕ) (Y : H) :
    ravineGradQuadForm h L α k ((1 - h ^ 2 * (L : ℝ)) • Y) Y =
      (h ^ 4 * extrapWeight α (k + 1) / 2) *
        ((extrapWeight α (k + 1) - 1) * (1 - h ^ 2 * (L : ℝ)) - 1) * ‖Y‖ ^ 2 := by
  have hL_ne : (L : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL).ne'
  have hdiff : Y - (1 - h ^ 2 * (L : ℝ)) • Y = (h ^ 2 * (L : ℝ)) • Y := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  rw [ravineGradQuadForm_apply, hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_smul,
    ← add_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Global lower bound on `ravineGradQuadForm h L α k X Y` over all `X : H` when `0 < L` and
`1 ≤ extrapWeight α (k + 1)`. -/
theorem ravineGradQuadForm_ge (h : ℝ) {L : ℝ≥0} (hL : 0 < L) {α : ℕ → ℝ} {k : ℕ}
    (htk1 : 1 ≤ extrapWeight α (k + 1)) (X Y : H) :
    (h ^ 4 * extrapWeight α (k + 1) / 2) *
        ((extrapWeight α (k + 1) - 1) * (1 - h ^ 2 * (L : ℝ)) - 1) * ‖Y‖ ^ 2 ≤
      ravineGradQuadForm h L α k X Y := by
  rw [← ravineGradQuadForm_min_apply h hL α k Y]
  set X₀ : H := (1 - h ^ 2 * (L : ℝ)) • Y
  set D : H := X - X₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
  have hYX₀ : Y - X₀ = (h ^ 2 * (L : ℝ)) • Y := by
    dsimp only [X₀]
    rw [sub_smul, one_smul, sub_sub_cancel]
  have hYX : Y - X = (h ^ 2 * (L : ℝ)) • Y - D := by
    rw [← hYX₀]
    dsimp only [D]
    abel
  have hnorm_diff : ‖Y - X‖ ^ 2 - ‖Y - X₀‖ ^ 2 =
      -2 * (h ^ 2 * (L : ℝ)) * ⟪Y, D⟫_ℝ + ‖D‖ ^ 2 := by
    rw [hYX, hYX₀, norm_sub_sq_real, real_inner_smul_left]
    ring
  have hin_diff :
      ⟪Y, -(h * (extrapWeight α (k + 1) - 1)) • X +
          (h * (extrapWeight α (k + 1) + extrapWeight α (k + 2) - 1)) • Y⟫_ℝ -
        ⟪Y, -(h * (extrapWeight α (k + 1) - 1)) • X₀ +
          (h * (extrapWeight α (k + 1) + extrapWeight α (k + 2) - 1)) • Y⟫_ℝ =
      -(h * (extrapWeight α (k + 1) - 1)) * ⟪Y, D⟫_ℝ := by
    rw [← inner_sub_right, show (-(h * (extrapWeight α (k + 1) - 1)) • X +
        (h * (extrapWeight α (k + 1) + extrapWeight α (k + 2) - 1)) • Y) -
        (-(h * (extrapWeight α (k + 1) - 1)) • X₀ +
          (h * (extrapWeight α (k + 1) + extrapWeight α (k + 2) - 1)) • Y) =
        -(h * (extrapWeight α (k + 1) - 1)) • D by
          dsimp only [D]; rw [smul_sub]; abel,
      real_inner_smul_right]
  have hsub_eq : ravineGradQuadForm h L α k X Y - ravineGradQuadForm h L α k X₀ Y =
      (h ^ 2 / (2 * (L : ℝ))) * (extrapWeight α (k + 1) - 1) * extrapWeight α (k + 1) *
        ‖D‖ ^ 2 := by
    rw [ravineGradQuadForm_apply, ravineGradQuadForm_apply]
    have hc : (h ^ 2 / (2 * (L : ℝ))) * (extrapWeight α (k + 1) - 1) * extrapWeight α (k + 1) *
        (-2 * (h ^ 2 * (L : ℝ)) * ⟪Y, D⟫_ℝ) -
        h ^ 3 * extrapWeight α (k + 1) * (-(h * (extrapWeight α (k + 1) - 1)) * ⟪Y, D⟫_ℝ) = 0 := by
      field_simp
      ring
    linear_combination
      (h ^ 2 / (2 * (L : ℝ))) * (extrapWeight α (k + 1) - 1) * extrapWeight α (k + 1) *
        hnorm_diff - h ^ 3 * extrapWeight α (k + 1) * hin_diff + hc
  have hnn : 0 ≤ (h ^ 2 / (2 * (L : ℝ))) * (extrapWeight α (k + 1) - 1) *
      extrapWeight α (k + 1) * ‖D‖ ^ 2 :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (div_nonneg (sq_nonneg h) (by positivity)) (sub_nonneg.mpr htk1))
        (zero_le_one.trans htk1))
      (sq_nonneg ‖D‖)
  linarith

/-- On any nontrivial real inner product space, the literal `(2 - h^2 L)` lower bound for
`ravineGradQuadForm` fails under all standing step-size and extrapolation hypotheses (`h = 1`,
`L = 1`, `α_j = 2 / 3`, `k = 1`, `X = 0`, and `Y ≠ 0`). -/
theorem not_forall_ravineGradQuadForm_ge_literal [Nontrivial H] :
    ¬ ∀ (h : ℝ) (L : ℝ≥0), 0 < L → h ^ 2 ∈ Set.Ioc 0 (1 / (L : ℝ)) →
      ∀ (α : ℕ → ℝ), (∀ j ≥ 1, α j ∈ Set.Icc 0 1) → SatisfiesK0 α → SatisfiesK1Plus 0 α →
      ∀ (k : ℕ) (X Y : H),
        (h ^ 4 * extrapWeight α (k + 1) / 2) *
            ((extrapWeight α (k + 1) - 1) * (2 - h ^ 2 * (L : ℝ)) - 1) * ‖Y‖ ^ 2 ≤
          ravineGradQuadForm h L α k X Y := by
  intro hall
  obtain ⟨Y, hY⟩ := exists_ne (0 : H)
  have hα_ico : (2 / 3 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hle := hall 1 1 one_pos (by norm_num) (fun _ ↦ (2 / 3 : ℝ))
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
    (satisfiesK0_const hα_ico) (satisfiesK1Plus_const hα_ico) 1
    ((1 - (1 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ)) • Y) Y
  rw [ravineGradQuadForm_min_apply 1 one_pos (fun _ ↦ (2 / 3 : ℝ)) 1 Y,
    extrapWeight_const_of_one_le hα_ico (by omega : 1 ≤ 2)] at hle
  have hY_pos : 0 < ‖Y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hY)
  norm_num at hle
  linarith

end QuadraticForm

/-! ### 3. Gradient summability and `o(1 / t_k)` convergence rate -/

section GradientConvergenceRate

/-- Ravine gradient Lyapunov functional `E_k = s_k (t_{k+1} - 1) t_{k+1} (f(y_{k-1}) - ⨅ u, f u)
+ (1 / 2) dist(z_k, argmin f)^2`. -/
def sragGradLyapunovE {H : Type*} [SeminormedAddCommGroup H] (f : H → ℝ) (s α : ℕ → ℝ)
    (y z : ℕ → H) (k : ℕ) : ℝ :=
  s k * (extrapWeight α (k + 1) - 1) * extrapWeight α (k + 1) * (f (y (k - 1)) - ⨅ u, f u) +
    (1 / 2 : ℝ) * Metric.infDist (z k) {u : H | IsMinOn f Set.univ u} ^ 2

/-- Definitional unfolding of `sragGradLyapunovE`. -/
theorem sragGradLyapunovE_def {H : Type*} [SeminormedAddCommGroup H] (f : H → ℝ) (s α : ℕ → ℝ)
    (y z : ℕ → H) :
    sragGradLyapunovE f s α y z = fun k ↦
      s k * (extrapWeight α (k + 1) - 1) * extrapWeight α (k + 1) * (f (y (k - 1)) - ⨅ u, f u) +
        (1 / 2 : ℝ) * Metric.infDist (z k) {u : H | IsMinOn f Set.univ u} ^ 2 := by
  rfl

/-- Evaluation formula for `sragGradLyapunovE`. -/
@[simp, grind =]
theorem sragGradLyapunovE_apply {H : Type*} [SeminormedAddCommGroup H] (f : H → ℝ) (s α : ℕ → ℝ)
    (y z : ℕ → H) (k : ℕ) :
    sragGradLyapunovE f s α y z k =
      s k * (extrapWeight α (k + 1) - 1) * extrapWeight α (k + 1) * (f (y (k - 1)) - ⨅ u, f u) +
        (1 / 2 : ℝ) * Metric.infDist (z k) {u : H | IsMinOn f Set.univ u} ^ 2 := by
  rfl

private lemma extrapWeight_two_sided_bounds_grad {K₀ : ℕ} {m : ℝ} {α : ℕ → ℝ}
    (hK₀ : 1 ≤ K₀) (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1)
    (hk0 : SatisfiesK0From K₀ α) (hk1p : SatisfiesK1PlusFrom K₀ m α) {k : ℕ} (hk : K₀ ≤ k) :
    1 ≤ extrapWeight α k ∧
      1 ≤ extrapWeight α (k + 1) ∧
      extrapWeight α (k + 1) ≤ 2 * extrapWeight α k ∧
      extrapWeight α k ≤ 2 * extrapWeight α (k + 1) := by
  have htk : 1 ≤ extrapWeight α k :=
    one_le_extrapWeight_of_nonneg fun j hj ↦ (hα_mem j (hk.trans hj)).1
  have htk1 : 1 ≤ extrapWeight α (k + 1) :=
    one_le_extrapWeight_of_nonneg fun j hj ↦ (hα_mem j (by omega)).1
  have hk1 : SatisfiesK1From K₀ α :=
    hk1p.satisfiesK1From fun j _ ↦
      zero_le_one.trans (one_le_extrapWeight_of_nonneg fun i hi ↦ (hα_mem i (by omega)).1)
  exact ⟨htk, htk1, extrapWeight_succ_le_two_mul htk (satisfiesK1From_iff.mp hk1 k hk),
    extrapWeight_le_two_mul_succ (hK₀.trans hk) (hα_mem k hk).2
      (satisfiesK0From_iff.mp hk0 (k + 1) (by omega)) htk1⟩

private lemma tendsto_mul_zero_of_isLittleO_one_div_grad {K₀ : ℕ} {u d : ℕ → ℝ}
    (hu : ∀ k ≥ K₀, 0 ≤ u k) (hd : ∀ k ≥ K₀, 0 < d k)
    (ho : u =o[atTop] (fun k ↦ 1 / d k)) :
    Tendsto (fun k ↦ d k * u k) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop K₀] with k hk
    exact hb.trans_le (mul_nonneg (hd k hk).le (hu k hk))
  · filter_upwards [eventually_ge_atTop K₀, ho.bound (half_pos hb)] with k hk hbound
    rw [Real.norm_of_nonneg (hu k hk), Real.norm_of_nonneg (one_div_nonneg.mpr (hd k hk).le),
      mul_one_div, le_div_iff₀ (hd k hk), mul_comm] at hbound
    exact hbound.trans_lt (half_lt_self hb)

private lemma isLittleO_one_div_of_tendsto_mul_zero_grad {K₀ : ℕ} {u d : ℕ → ℝ}
    (hu : ∀ k ≥ K₀, 0 ≤ u k) (hd : ∀ k ≥ K₀, 0 < d k)
    (hlim : Tendsto (fun k ↦ d k * u k) atTop (𝓝 0)) :
    u =o[atTop] (fun k ↦ 1 / d k) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop K₀, (tendsto_order.mp hlim).2 c hc] with k hk hlt
  rw [Real.norm_of_nonneg (hu k hk), Real.norm_of_nonneg (one_div_nonneg.mpr (hd k hk).le),
    mul_one_div, le_div_iff₀ (hd k hk), mul_comm]
  exact hlt.le

private lemma summable_sq_of_summable_of_nonneg_from {K₀ : ℕ} {u : ℕ → ℝ}
    (hu_nn : ∀ k ≥ K₀, 0 ≤ u k) (hu : Summable u) :
    Summable fun k ↦ u k ^ 2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hu.tendsto_atTop_zero).2 1 zero_lt_one)
  let M := max N K₀
  refine (summable_nat_add_iff M).mp (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ ?_) ((summable_nat_add_iff M).mpr hu))
  have h0 : 0 ≤ u (n + M) := hu_nn (n + M) ((le_max_right N K₀).trans (Nat.le_add_left M n))
  have h1 : u (n + M) ≤ 1 := (hN (n + M) ((le_max_left N K₀).trans (Nat.le_add_left M n))).le
  nlinarith

section PathwiseGradientSteps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_snagExtrap_sub_le {α : ℕ → ℝ} {x : ℕ → H} {k : ℕ} (hk : 1 ≤ k)
    (hα : α k ∈ Set.Icc 0 1) :
    ‖snagExtrap α x k - x k‖ ≤ ‖x k - x (k - 1)‖ := by
  rw [snagExtrap_of_one_le α x hk, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hα.2

omit [CompleteSpace H] in
private lemma norm_snagExtrap_step_le {α : ℕ → ℝ} {x : ℕ → H} {k : ℕ} (hk : 2 ≤ k)
    (hα_prev : α (k - 1) ∈ Set.Icc 0 1) (hα_cur : α k ∈ Set.Icc 0 1) :
    ‖snagExtrap α x k - snagExtrap α x (k - 1)‖ ≤
      2 * ‖x k - x (k - 1)‖ + ‖x (k - 1) - x (k - 2)‖ := by
  set y := snagExtrap α x
  have h1 : ‖y k - x k‖ ≤ ‖x k - x (k - 1)‖ := norm_snagExtrap_sub_le (by omega) hα_cur
  have h2 : ‖y (k - 1) - x (k - 1)‖ ≤ ‖x (k - 1) - x (k - 2)‖ := by
    simpa only [Nat.sub_sub] using norm_snagExtrap_sub_le (by omega : 1 ≤ k - 1) hα_prev
  have htri : ‖y k - y (k - 1)‖ ≤
      ‖y k - x k‖ + ‖x k - x (k - 1)‖ + ‖y (k - 1) - x (k - 1)‖ := by
    rw [show y k - y (k - 1) = (y k - x k) + (x k - x (k - 1)) - (y (k - 1) - x (k - 1)) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma snagExtrap_sub_iInf_le {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s α : ℕ → ℝ} {e : ℕ → H} {x₀ x₁ : H} {k : ℕ} (hk : 1 ≤ k) (hs_pos : 0 < s k)
    (hα : α k ∈ Set.Icc 0 1) :
    let x := snagGenIter f s α e x₀ x₁
    f (snagExtrap α x k) - ⨅ z, f z ≤
      (f (x k) - ⨅ z, f z) +
        (s k)⁻¹ * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k‖) *
          ‖x k - x (k - 1)‖ := by
  intro x
  set yk := snagExtrap α x k
  have hx_succ : x (k + 1) = yk - s k • (gradient f yk + e k) := snagGenIter_succ_of_one_le hk
  have hsgrad : s k • gradient f yk = (yk - x k) - (x (k + 1) - x k) - s k • e k := by
    rw [hx_succ, smul_add]; abel
  have hy_diff : ‖yk - x k‖ ≤ ‖x k - x (k - 1)‖ := norm_snagExtrap_sub_le hk hα
  have hnorm_sgrad : ‖s k • gradient f yk‖ ≤
      ‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k‖ := by
    rw [hsgrad]
    have htri1 := norm_sub_le ((yk - x k) - (x (k + 1) - x k)) (s k • e k)
    have htri2 := norm_sub_le (yk - x k) (x (k + 1) - x k)
    have hse : ‖s k • e k‖ = s k * ‖e k‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    linarith
  have hconv : f yk - f (x k) ≤ ⟪gradient f yk, yk - x k⟫_ℝ := by
    have h := apply_add_inner_gradient_le hf.convexOn hf.differentiable (x k) yk
    rw [show x k - yk = -(yk - x k) by abel, inner_neg_right] at h
    linarith
  have hmul_conv : s k * (f yk - f (x k)) ≤
      (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k‖) * ‖x k - x (k - 1)‖ :=
    (mul_le_mul_of_nonneg_left hconv hs_pos.le).trans <|
      (real_inner_smul_left _ _ _).symm.trans_le <|
        (real_inner_le_norm _ _).trans <|
          mul_le_mul hnorm_sgrad hy_diff (norm_nonneg _) (by positivity)
  have hdiv : f yk - f (x k) ≤
      (s k)⁻¹ * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k‖) * ‖x k - x (k - 1)‖ := by
    rw [mul_assoc]
    exact (le_inv_mul_iff₀ hs_pos).mpr hmul_conv
  linarith

private lemma snagExtrap_anchor_step_vec_eq {f : H → ℝ} {s α : ℕ → ℝ} {e : ℕ → H}
    {x₀ x₁ x_star : H} {k : ℕ} (hk : 2 ≤ k)
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j) :
    let x := snagGenIter f s α e x₀ x₁
    let y := snagExtrap α x
    (extrapWeight α (k + 1) - 1) • (y k - y (k - 1)) + (y k - x_star) =
      (snagAnchor α x k - x_star) -
        (s (k - 1) * (extrapWeight α (k + 1) - 1)) •
          (gradient f (y (k - 1)) + e (k - 1)) := by
  intro x y
  have hk1 : 1 ≤ k := by omega
  have hx_k : x k = y (k - 1) - s (k - 1) • (gradient f (y (k - 1)) + e (k - 1)) := by
    simpa only [show k - 1 + 1 = k by omega] using
      snagGenIter_succ_of_one_le (f := f) (s := s) (α := α) (e := e) (x₀ := x₀) (x₁ := x₁)
        (by omega : 1 ≤ k - 1)
  have hy_diff : y k - y (k - 1) =
      (y k - x k) - s (k - 1) • (gradient f (y (k - 1)) + e (k - 1)) := by
    rw [hx_k]; abel
  have hanch : (extrapWeight α (k + 1) - 1) • (y k - x k) + y k = snagAnchor α x k := by
    dsimp only [y]
    rw [snagExtrap_of_one_le α x hk1, add_sub_cancel_left, snagAnchor_apply,
      extrapWeight_eq_one_add_mul hk1 hsum, smul_smul]
    set d := x k - x (k - 1)
    rw [(sub_add_cancel (x k) (x (k - 1))).symm,
      show (1 : ℝ) + α k * extrapWeight α (k + 1) =
        1 + ((extrapWeight α (k + 1) - 1) * α k + α k) by ring,
      add_smul, add_smul, one_smul]
    dsimp only [d]
    abel
  rw [hy_diff, smul_sub, mul_comm (s (k - 1)) (extrapWeight α (k + 1) - 1), ← smul_smul,
    ← hanch]
  abel

private lemma snagExtrap_fixed_anchor_lyapunov_step_le {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → H} {x₀ x₁ x_star : H}
    (hx_star : IsMinOn f Set.univ x_star) {k : ℕ} (hk : 2 ≤ k)
    (hs_k : s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_prev_le : s (k - 1) ≤ 1 / (L : ℝ))
    (hs_succ : s (k + 1) ≤ s k) (hs_prev : s k ≤ s (k - 1))
    (hsum : Summable fun m : ℕ ↦ ∏ j ∈ Finset.Icc (k + 1) (k + 1 + m), α j)
    (htk1 : 1 ≤ extrapWeight α (k + 1)) (htk2 : 1 ≤ extrapWeight α (k + 2))
    (hk1_succ : extrapWeight α (k + 2) ^ 2 - extrapWeight α (k + 1) ^ 2 ≤ extrapWeight α (k + 2)) :
    let x := snagGenIter f s α e x₀ x₁
    let y := snagExtrap α x
    let z := snagAnchor α x
    let g := fun j ↦ gradient f (y j)
    let E := fun j ↦
      s j * (extrapWeight α (j + 1) - 1) * extrapWeight α (j + 1) * (f (y (j - 1)) - f x_star) +
        (1 / 2 : ℝ) * ‖z j - x_star‖ ^ 2
    E (k + 1) - E k +
        (s k * s (k - 1) / 2) * extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) *
          ‖g (k - 1)‖ ^ 2 ≤
      -s k * extrapWeight α (k + 1) * ⟪e k, z k - x_star⟫_ℝ +
        s k ^ 2 * extrapWeight α (k + 1) ^ 2 * ⟪g k, e k⟫_ℝ +
        (1 / 2 : ℝ) * s k ^ 2 * extrapWeight α (k + 1) ^ 2 * ‖e k‖ ^ 2 -
        s k * s (k - 1) * extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) *
          ⟪g k, e (k - 1)⟫_ℝ := by
  intro x y z g E
  have hk1 : 1 ≤ k := by omega
  have hs_pos : 0 < s k := hs_k.1
  set t1 := extrapWeight α (k + 1)
  set t2 := extrapWeight α (k + 2)
  have ht1_nn : 0 ≤ t1 := zero_le_one.trans htk1
  have ht1_sub : 0 ≤ t1 - 1 := sub_nonneg.mpr htk1
  have ht2_prod_nn : 0 ≤ (t2 - 1) * t2 := mul_nonneg (sub_nonneg.mpr htk2) (zero_le_one.trans htk2)
  have hf_nn : 0 ≤ f (y k) - f x_star := sub_nonneg.mpr (hx_star (Set.mem_univ (y k)))
  have hs_step_le : s (k + 1) * (t2 - 1) * t2 * (f (y k) - f x_star) ≤
      s k * (t2 - 1) * t2 * (f (y k) - f x_star) := by
    rw [mul_assoc (s (k + 1)), mul_assoc (s k)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_succ ht2_prod_nn) hf_nn
  have hinv2L : (1 / (2 * (L : ℝ))) = (1 / 2 : ℝ) * (1 / (L : ℝ)) := by ring
  have hbh_prev : f (y k) - f (y (k - 1)) ≤
      ⟪g k, y k - y (k - 1)⟫_ℝ - (1 / 2 : ℝ) * (1 / (L : ℝ)) * ‖g (k - 1) - g k‖ ^ 2 := by
    have h := add_inner_gradient_add_inv_two_lip_le hf.convexOn hf.differentiable hf.lip_pos
      hf.lipschitzWith (y (k - 1)) (y k)
    rw [hinv2L, show y (k - 1) - y k = -(y k - y (k - 1)) by abel, inner_neg_right] at h
    dsimp only [g]
    linarith
  have hbh_star : f (y k) - f x_star ≤
      ⟪g k, y k - x_star⟫_ℝ - (1 / 2 : ℝ) * (1 / (L : ℝ)) * ‖g k‖ ^ 2 := by
    have h := add_inner_gradient_add_inv_two_lip_le hf.convexOn hf.differentiable hf.lip_pos
      hf.lipschitzWith x_star (y k)
    rw [hinv2L, hf.gradient_eq_zero_of_mem_argmin hx_star, zero_sub, norm_neg,
      show x_star - y k = -(y k - x_star) by abel, inner_neg_right] at h
    dsimp only [g]
    linarith
  have hbh1 := mul_le_mul_of_nonneg_left hbh_prev (mul_nonneg (mul_nonneg hs_pos.le ht1_sub) ht1_nn)
  have hbh2 := mul_le_mul_of_nonneg_left hbh_star (mul_nonneg hs_pos.le ht1_nn)
  have hin_comb : (t1 - 1) * ⟪g k, y k - y (k - 1)⟫_ℝ + ⟪g k, y k - x_star⟫_ℝ =
      ⟪g k, z k - x_star⟫_ℝ - s (k - 1) * (t1 - 1) * ⟪g k, g (k - 1)⟫_ℝ -
        s (k - 1) * (t1 - 1) * ⟪g k, e (k - 1)⟫_ℝ := by
    rw [← real_inner_smul_right, ← inner_add_right,
      snagExtrap_anchor_step_vec_eq hk hsum, inner_sub_right, real_inner_smul_right,
      inner_add_right]
    ring
  have hz_diff : z (k + 1) - x_star = (z k - x_star) - (s k * t1) • (g k + e k) := by
    rw [← sub_add_sub_cancel (z (k + 1)) (z k) x_star,
      snagAnchor_succ_sub hk1 hsum (snagGenIter_succ_of_one_le hk1), neg_smul]
    abel
  have hz_norm : (1 / 2 : ℝ) * ‖z (k + 1) - x_star‖ ^ 2 - (1 / 2 : ℝ) * ‖z k - x_star‖ ^ 2 =
      -s k * t1 * ⟪g k, z k - x_star⟫_ℝ - s k * t1 * ⟪e k, z k - x_star⟫_ℝ +
        (1 / 2 : ℝ) * s k ^ 2 * t1 ^ 2 * ‖g k‖ ^ 2 +
        s k ^ 2 * t1 ^ 2 * ⟪g k, e k⟫_ℝ +
        (1 / 2 : ℝ) * s k ^ 2 * t1 ^ 2 * ‖e k‖ ^ 2 := by
    have hge_norm : ‖g k + e k‖ ^ 2 = ‖g k‖ ^ 2 + 2 * ⟪g k, e k⟫_ℝ + ‖e k‖ ^ 2 := by
      simpa only [sub_neg_eq_add, inner_neg_right, mul_neg, sub_neg_eq_add, norm_neg] using
        norm_sub_sq_real (g k) (-e k)
    rw [hz_diff, norm_sub_sq_real, real_inner_smul_right, inner_add_right,
      show ⟪z k - x_star, g k⟫_ℝ = ⟪g k, z k - x_star⟫_ℝ from real_inner_comm _ _,
      show ⟪z k - x_star, e k⟫_ℝ = ⟪e k, z k - x_star⟫_ℝ from real_inner_comm _ _,
      norm_smul, Real.norm_of_nonneg (mul_nonneg hs_pos.le ht1_nn), mul_pow, hge_norm]
    ring
  have hgg : 2 * ⟪g k, g (k - 1)⟫_ℝ = ‖g (k - 1)‖ ^ 2 + ‖g k‖ ^ 2 - ‖g (k - 1) - g k‖ ^ 2 := by
    linarith [norm_sub_sq_real (g (k - 1)) (g k), real_inner_comm (g (k - 1)) (g k)]
  have hsub_coef : s k * (t2 ^ 2 - t1 ^ 2 - t2) * (f (y k) - f x_star) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith)) hf_nn
  have hdiff_grad_coef :
      -(s k * t1 * (t1 - 1) / 2) * (1 / (L : ℝ) - s (k - 1)) * ‖g (k - 1) - g k‖ ^ 2 ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hs_prev_le)
  have hpure_grad_coef :
      -(s k * t1 / 2) * ((1 / (L : ℝ) - s k) + (s (k - 1) - s k) * (t1 - 1)) * ‖g k‖ ^ 2 ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ?_
    exact add_nonneg (sub_nonneg.mpr hs_k.2) (mul_nonneg (sub_nonneg.mpr hs_prev) ht1_sub)
  dsimp only [E, t1, t2] at *
  rw [Nat.add_sub_cancel]
  linear_combination hs_step_le + hbh1 + hbh2 + s k * extrapWeight α (k + 1) * hin_comb +
    hz_norm + (-(s k * s (k - 1) * extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) / 2)) *
      hgg + hsub_coef + hdiff_grad_coef + hpure_grad_coef

end PathwiseGradientSteps

section StochasticGradientRate

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Thresholded convergence engine (`K₀ ≥ 1`) for the extrapolated trajectory `snagExtrap` of a
general two-point `(SNAG)` rollout `snagGenIter`: establishes almost-sure summability of weighted
suboptimality and squared step differences together with `o(1 / (s_k t_k^2))` and `o(1 / t_k)`
decay rates. -/
theorem snagExtrap_convergence_from {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {s α : ℕ → ℝ} {e : ℕ → Ω → H} {x₀ x₁ : Ω → H}
    (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₁_sm : StronglyMeasurable[ℱ 1] x₁)
    (hx₀_L2 : MemLp x₀ 2 μ) (hx₁_L2 : MemLp x₁ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1)
    (hk0 : SatisfiesK0From K₀ α) {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α)
    (hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α e) :
    let Y := fun k ω ↦ snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)) k
    (∀ᵐ ω ∂μ, Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (Y k ω) - ⨅ z, f z)) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) ∧
      (∀ᵐ ω ∂μ, Summable fun k ↦ extrapWeight α k * ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
      (∀ᵐ ω ∂μ, (fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop]
        (fun k ↦ 1 / extrapWeight α k)) := by
  intro Y
  have hk2 : SatisfiesK2From K₀ ℱ μ s α e := hk2p.satisfiesK2From
  have hα_nn : ∀ k ≥ K₀, 0 ≤ α k := fun k hk ↦ (hα_mem k hk).1
  have ht_ge_one : ∀ k ≥ K₀, 1 ≤ extrapWeight α k :=
    fun k hk ↦ (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk).1
  have hk1 : SatisfiesK1From K₀ α :=
    hk1p.satisfiesK1From fun k hk ↦ zero_le_one.trans (ht_ge_one (k + 1) (by omega))
  have hdiv : ¬ Summable fun k : ℕ ↦ extrapWeight α (k + 1) / extrapWeight α k ^ 2 :=
    not_summable_extrapWeight_succ_div_sq_of_from ht_ge_one hk1
  obtain ⟨hX_sum_sub, hX_sum_diff, -, hX_o_imp⟩ :=
    snagGenIter_claim2_from hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hs_mem hs_anti hK₀ hα_nn hk0 hk1p hk2
  obtain ⟨hX_o_sub, hX_o_diff⟩ := hX_o_imp hdiv
  have hX_bdd := snagGenIter_ae_bdd hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hs_mem hs_anti hK₀ hα_nn
    hk0 hk1p hk2
  have hsum_noise := hk2p.ae_summable_mul_norm fun k hk ↦
    mul_nonneg (hs_mem k (hK₀.trans hk)).1.le (zero_le_one.trans (ht_ge_one k hk))
  have h_all : ∀ᵐ ω ∂μ,
      (Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (Y k ω) - ⨅ z, f z)) ∧
        ((fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
          (fun k ↦ 1 / (s k * extrapWeight α k ^ 2))) ∧
        (Summable fun k ↦ extrapWeight α k * ‖Y k ω - Y (k - 1) ω‖ ^ 2) ∧
        ((fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop]
          (fun k ↦ 1 / extrapWeight α k)) := by
    filter_upwards [hX_sum_sub, hX_sum_diff, hX_o_sub, hX_o_diff, hX_bdd, hsum_noise] with ω
      hsubω hdiffω hosubω hodiffω hbddω hnoiseω
    let x := snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)
    have hden_sub_pos : ∀ k ≥ K₀, 0 < s k * extrapWeight α k ^ 2 := fun k hk ↦
      mul_pos (hs_mem k (hK₀.trans hk)).1 (pow_pos (zero_lt_one.trans_le (ht_ge_one k hk)) 2)
    have ht_pos : ∀ k ≥ K₀, 0 < extrapWeight α k := fun k hk ↦
      zero_lt_one.trans_le (ht_ge_one k hk)
    have hY_sum_sub : Summable fun k ↦ s k * extrapWeight α (k + 1) * (f (Y k ω) - ⨅ z, f z) := by
      obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hbddω
      let η : ℝ := max C₀ 0
      have hη_nn : 0 ≤ η := le_max_right C₀ 0
      have hx_le : ∀ j, ‖x j‖ ≤ η := fun j ↦
        (hC₀ (x j) (Set.mem_range_self j)).trans (le_max_left C₀ 0)
      let maj : ℕ → ℝ := fun n ↦
        s (n + K₀) * extrapWeight α (n + K₀ + 1) * (f (x (n + K₀)) - ⨅ z, f z) +
          (1 / 2 : ℝ) *
            (extrapWeight α (n + (K₀ + 1)) * ‖x (n + (K₀ + 1)) - x (n + (K₀ + 1) - 1)‖ ^ 2) +
          3 * (extrapWeight α (n + K₀) * ‖x (n + K₀) - x (n + K₀ - 1)‖ ^ 2) +
          4 * η * (s (n + K₀) * extrapWeight α (n + K₀) * ‖e (n + K₀) ω‖)
      have hmaj_sum : Summable maj :=
        ((((summable_nat_add_iff K₀).mpr hsubω).add
            (((summable_nat_add_iff (K₀ + 1)).mpr hdiffω).mul_left (1 / 2 : ℝ))).add
          (((summable_nat_add_iff K₀).mpr hdiffω).mul_left 3)).add
        (((summable_nat_add_iff K₀).mpr hnoiseω).mul_left (4 * η))
      refine (summable_nat_add_iff K₀).mp
        (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hmaj_sum)
      · have htk1 :=
          (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p (Nat.le_add_left K₀ n)).2.1
        exact mul_nonneg (mul_nonneg (hs_mem _ (by omega)).1.le (zero_le_one.trans htk1))
          (hf.sub_iInf_nonneg _)
      · set k := n + K₀
        have hk : K₀ ≤ k := Nat.le_add_left K₀ n
        obtain ⟨_, htk1, htk1_le, -⟩ := extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk
        have hs_pos : 0 < s k := (hs_mem k (hK₀.trans hk)).1
        have hstep := snagExtrap_sub_iInf_le hf (e := fun m ↦ e m ω) (x₀ := x₀ ω) (x₁ := x₁ ω)
          (hK₀.trans hk) hs_pos (hα_mem k hk)
        have hmul := mul_le_mul_of_nonneg_left hstep
          (mul_nonneg hs_pos.le (zero_le_one.trans htk1))
        have hsk_ne : s k ≠ 0 := hs_pos.ne'
        have hrhs_eq : s k * extrapWeight α (k + 1) *
            ((f (x k) - ⨅ z, f z) +
              (s k)⁻¹ * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖ + s k * ‖e k ω‖) *
                ‖x k - x (k - 1)‖) =
            s k * extrapWeight α (k + 1) * (f (x k) - ⨅ z, f z) +
              extrapWeight α (k + 1) * ‖x (k + 1) - x k‖ * ‖x k - x (k - 1)‖ +
              extrapWeight α (k + 1) * ‖x k - x (k - 1)‖ ^ 2 +
              extrapWeight α (k + 1) * (s k * ‖e k ω‖) * ‖x k - x (k - 1)‖ := by
          field_simp
          ring
        rw [hrhs_eq] at hmul
        have hyoung : extrapWeight α (k + 1) * ‖x (k + 1) - x k‖ * ‖x k - x (k - 1)‖ ≤
            (1 / 2 : ℝ) * (extrapWeight α (k + 1) * ‖x (k + 1) - x k‖ ^ 2) +
              extrapWeight α k * ‖x k - x (k - 1)‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x (k + 1) - x k‖ - ‖x k - x (k - 1)‖),
            sq_nonneg ‖x k - x (k - 1)‖]
        have hsq_le : extrapWeight α (k + 1) * ‖x k - x (k - 1)‖ ^ 2 ≤
            2 * (extrapWeight α k * ‖x k - x (k - 1)‖ ^ 2) := by
          nlinarith [sq_nonneg ‖x k - x (k - 1)‖]
        have hdx_le : ‖x k - x (k - 1)‖ ≤ 2 * η := by
          linarith [norm_sub_le (x k) (x (k - 1)), hx_le k, hx_le (k - 1)]
        have herr_le : extrapWeight α (k + 1) * (s k * ‖e k ω‖) * ‖x k - x (k - 1)‖ ≤
            4 * η * (s k * extrapWeight α k * ‖e k ω‖) := by
          have h1 := mul_le_mul htk1_le hdx_le (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hs_pos.le (norm_nonneg (e k ω)))
          linarith
        dsimp only [maj, Y]
        rw [show n + (K₀ + 1) = k + 1 by omega, Nat.add_sub_cancel]
        linarith
    have hΔ_zero : Tendsto (fun k ↦ extrapWeight α k * ‖x k - x (k - 1)‖) atTop (𝓝 0) :=
      tendsto_mul_zero_of_isLittleO_one_div_grad (fun _ _ ↦ norm_nonneg _) ht_pos hodiffω
    have hY_o_sub : (fun k ↦ f (Y k ω) - ⨅ z, f z) =o[atTop]
        (fun k ↦ 1 / (s k * extrapWeight α k ^ 2)) := by
      have hx_sub_zero :
          Tendsto (fun k ↦ s k * extrapWeight α k ^ 2 * (f (x k) - ⨅ z, f z)) atTop (𝓝 0) :=
        tendsto_mul_zero_of_isLittleO_one_div_grad (fun k _ ↦ hf.sub_iInf_nonneg (x k))
          hden_sub_pos hosubω
      have hΔ_succ_shift :
          Tendsto (fun k ↦ extrapWeight α (k + 1) * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
        simpa only [Nat.add_sub_cancel] using (tendsto_add_atTop_iff_nat 1).mpr hΔ_zero
      have hΔ_succ_zero :
          Tendsto (fun k ↦ extrapWeight α k * ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
        squeeze_zero' (g := fun k ↦ 2 * (extrapWeight α (k + 1) * ‖x (k + 1) - x k‖))
          (eventually_atTop.mpr ⟨K₀, fun k hk ↦ mul_nonneg (ht_pos k hk).le (norm_nonneg _)⟩)
          (eventually_atTop.mpr ⟨K₀, fun k hk ↦ by
            have hrev := (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk).2.2.2
            exact (mul_le_mul_of_nonneg_right hrev (norm_nonneg _)).trans_eq (by ring)⟩)
          (by simpa only [mul_zero] using hΔ_succ_shift.const_mul 2)
      have hrhs_zero : Tendsto (fun k ↦
          s k * extrapWeight α k ^ 2 * (f (x k) - ⨅ z, f z) +
            (extrapWeight α k * ‖x (k + 1) - x k‖ +
              extrapWeight α k * ‖x k - x (k - 1)‖ +
              s k * extrapWeight α k * ‖e k ω‖) *
              (extrapWeight α k * ‖x k - x (k - 1)‖)) atTop (𝓝 0) := by
        simpa using hx_sub_zero.add
          (((hΔ_succ_zero.add hΔ_zero).add hnoiseω.tendsto_atTop_zero).mul hΔ_zero)
      refine isLittleO_one_div_of_tendsto_mul_zero_grad
        (fun k _ ↦ hf.sub_iInf_nonneg (Y k ω)) hden_sub_pos
        (squeeze_zero'
          (eventually_atTop.mpr ⟨K₀, fun k hk ↦
            mul_nonneg (hden_sub_pos k hk).le (hf.sub_iInf_nonneg (Y k ω))⟩)
          (eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩) hrhs_zero)
      have hs_pos : 0 < s k := (hs_mem k (hK₀.trans hk)).1
      have hstep := snagExtrap_sub_iInf_le hf (e := fun m ↦ e m ω) (x₀ := x₀ ω) (x₁ := x₁ ω)
        (hK₀.trans hk) hs_pos (hα_mem k hk)
      have hmul := mul_le_mul_of_nonneg_left hstep (hden_sub_pos k hk).le
      have hsk_ne : s k ≠ 0 := hs_pos.ne'
      dsimp only [Y]
      refine hmul.trans_eq ?_
      field_simp
      ring
    have hY_sum_diff : Summable fun k ↦ extrapWeight α k * ‖Y k ω - Y (k - 1) ω‖ ^ 2 := by
      let maj_diff : ℕ → ℝ := fun n ↦
        8 * (extrapWeight α (n + (K₀ + 1)) * ‖x (n + (K₀ + 1)) - x (n + (K₀ + 1) - 1)‖ ^ 2) +
          4 * (extrapWeight α (n + K₀) * ‖x (n + K₀) - x (n + K₀ - 1)‖ ^ 2)
      have hmaj_diff_sum : Summable maj_diff :=
        (((summable_nat_add_iff (K₀ + 1)).mpr hdiffω).mul_left 8).add
          (((summable_nat_add_iff K₀).mpr hdiffω).mul_left 4)
      refine (summable_nat_add_iff (K₀ + 1)).mp
        (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hmaj_diff_sum)
      · exact mul_nonneg (ht_pos _ (by omega)).le (sq_nonneg _)
      · set k := n + (K₀ + 1)
        have hk_prev : K₀ ≤ n + K₀ := Nat.le_add_left K₀ n
        have hk : K₀ ≤ k := by omega
        have hstep_y := norm_snagExtrap_step_le (α := α) (x := x) (by omega : 2 ≤ k)
          (hα_mem (k - 1) (by omega)) (hα_mem k hk)
        have hsq_step : ‖Y k ω - Y (k - 1) ω‖ ^ 2 ≤
            8 * ‖x k - x (k - 1)‖ ^ 2 + 2 * ‖x (k - 1) - x (k - 2)‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hstep_y 2
          dsimp only [Y]
          nlinarith [sq_nonneg (2 * ‖x k - x (k - 1)‖ - ‖x (k - 1) - x (k - 2)‖)]
        have htk_le : extrapWeight α k ≤ 2 * extrapWeight α (n + K₀) := by
          simpa only [show n + K₀ + 1 = k by omega] using
            (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk_prev).2.2.1
        have hmul := mul_le_mul_of_nonneg_left hsq_step (ht_pos k hk).le
        have hidx1 : k - 1 = n + K₀ := by omega
        have hidx2 : k - 2 = n + K₀ - 1 := by omega
        dsimp only [maj_diff]
        change extrapWeight α k * ‖Y k ω - Y (k - 1) ω‖ ^ 2 ≤
          8 * (extrapWeight α k * ‖x k - x (k - 1)‖ ^ 2) +
            4 * (extrapWeight α (n + K₀) * ‖x (n + K₀) - x (n + K₀ - 1)‖ ^ 2)
        rw [hidx2] at hmul
        rw [hidx1] at hmul ⊢
        nlinarith [sq_nonneg ‖x (n + K₀) - x (n + K₀ - 1)‖]
    have hY_o_diff : (fun k ↦ ‖Y k ω - Y (k - 1) ω‖) =o[atTop]
        (fun k ↦ 1 / extrapWeight α k) := by
      have hΔ_prev_zero :
          Tendsto (fun k ↦ extrapWeight α (k - 1) * ‖x (k - 1) - x (k - 2)‖) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat (f := fun k ↦
          extrapWeight α (k - 1) * ‖x (k - 1) - x (k - 2)‖) 1).mp
          (hΔ_zero.congr fun n ↦ by
            rw [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega])
      have hrhs_diff_zero : Tendsto (fun k ↦
          2 * (extrapWeight α k * ‖x k - x (k - 1)‖) +
            2 * (extrapWeight α (k - 1) * ‖x (k - 1) - x (k - 2)‖)) atTop (𝓝 0) := by
        simpa using (hΔ_zero.const_mul 2).add (hΔ_prev_zero.const_mul 2)
      refine isLittleO_one_div_of_tendsto_mul_zero_grad (K₀ := K₀ + 1)
        (fun _ _ ↦ norm_nonneg _) (fun k hk ↦ ht_pos k (by omega))
        (squeeze_zero'
          (eventually_atTop.mpr ⟨K₀ + 1, fun k hk ↦
            mul_nonneg (ht_pos k (by omega)).le (norm_nonneg _)⟩)
          (eventually_atTop.mpr ⟨K₀ + 1, fun k hk ↦ ?_⟩) hrhs_diff_zero)
      have hk_prev : K₀ ≤ k - 1 := by omega
      have hstep_y := norm_snagExtrap_step_le (α := α) (x := x) (by omega : 2 ≤ k)
        (hα_mem (k - 1) hk_prev) (hα_mem k (by omega))
      have htk_le : extrapWeight α k ≤ 2 * extrapWeight α (k - 1) := by
        simpa only [show k - 1 + 1 = k by omega] using
          (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk_prev).2.2.1
      have hmul := mul_le_mul_of_nonneg_left hstep_y (ht_pos k (by omega)).le
      dsimp only [Y]
      nlinarith [norm_nonneg (x (k - 1) - x (k - 2))]
    exact ⟨hY_sum_sub, hY_o_sub, hY_sum_diff, hY_o_diff⟩
  exact ⟨h_all.mono fun _ h ↦ h.1, h_all.mono fun _ h ↦ h.2.1,
    h_all.mono fun _ h ↦ h.2.2.1, h_all.mono fun _ h ↦ h.2.2.2⟩

/-- Thresholded gradient-summability engine (`K₀ ≥ 1`) for the extrapolated trajectory
`snagExtrap` of a general two-point `(SNAG)` rollout `snagGenIter`. -/
theorem snagExtrap_ae_summable_extrapWeight_sq_norm_gradient_sq_from {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H} {x₀ x₁ : Ω → H}
    (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₁_sm : StronglyMeasurable[ℱ 1] x₁)
    (hx₀_L2 : MemLp x₀ 2 μ) (hx₁_L2 : MemLp x₁ 2 μ)
    (hs_mem : ∀ k ≥ 1, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : AntitoneOn s (Set.Ici 1))
    (hs_inf : 0 < ⨅ k : {k : ℕ // 1 ≤ k}, s k) {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1) (hk0 : SatisfiesK0From K₀ α)
    {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α) (hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α e) :
    ∀ᵐ ω ∂μ, Summable fun k ↦
      extrapWeight α (k + 1) ^ 2 *
        ‖gradient f (snagExtrap α (snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)) k)‖ ^ 2 := by
  obtain ⟨x_star, hx_star⟩ := hf.argmin_nonempty
  have hinf_eq : (⨅ u, f u) = f x_star := hf.iInf_eq_of_mem_argmin hx_star
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hf.lip_pos
  have hk2 : SatisfiesK2From K₀ ℱ μ s α e := hk2p.satisfiesK2From
  have hα_nn : ∀ k ≥ K₀, 0 ≤ α k := fun k hk ↦ (hα_mem k hk).1
  have ht_ge_one : ∀ k ≥ K₀, 1 ≤ extrapWeight α k :=
    fun k hk ↦ (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk).1
  have hk1 : SatisfiesK1From K₀ α :=
    hk1p.satisfiesK1From fun k hk ↦ zero_le_one.trans (ht_ge_one (k + 1) (by omega))
  have hdiv : ¬ Summable fun k : ℕ ↦ extrapWeight α (k + 1) / extrapWeight α k ^ 2 :=
    not_summable_extrapWeight_succ_div_sq_of_from ht_ge_one hk1
  obtain ⟨-, -, -, hX_o_imp⟩ :=
    snagGenIter_claim2_from hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hs_mem hs_anti hK₀ hα_nn hk0 hk1p hk2
  have hX_o_diff := (hX_o_imp hdiv).2
  have hX_bdd := snagGenIter_ae_bdd hf hx₀_sm hx₁_sm hx₀_L2 hx₁_L2 hs_mem hs_anti hK₀ hα_nn
    hk0 hk1p hk2
  have hsum_noise := hk2p.ae_summable_mul_norm fun k hk ↦
    mul_nonneg (hs_mem k (hK₀.trans hk)).1.le (zero_le_one.trans (ht_ge_one k hk))
  obtain ⟨hY_sum_sub, hY_o_sub, -, -⟩ := snagExtrap_convergence_from hf hx₀_sm hx₁_sm hx₀_L2
    hx₁_L2 hs_mem hs_anti hK₀ hα_mem hk0 hk1p hk2p
  set s_min : ℝ := ⨅ k : {k : ℕ // 1 ≤ k}, s k
  have hs_bdd : BddBelow (Set.range fun k : {k : ℕ // 1 ≤ k} ↦ s k) :=
    ⟨0, Set.forall_mem_range.mpr fun ⟨k, hk⟩ ↦ (hs_mem k hk).1.le⟩
  have hs_min_le : ∀ k ≥ 1, s_min ≤ s k := fun k hk ↦ ciInf_le hs_bdd ⟨k, hk⟩
  filter_upwards [hX_bdd, hX_o_diff, hsum_noise, hY_sum_sub, hY_o_sub] with ω
    hbddω hodiffω hnoiseω hYsubω hYosubω
  set x := snagGenIter f s α (fun n ↦ e n ω) (x₀ ω) (x₁ ω)
  set y := snagExtrap α x
  set z := snagAnchor α x
  set g := fun j ↦ gradient f (y j)
  set A : ℕ → ℝ := fun j ↦ extrapWeight α (j + 1) ^ 2 * ‖g j‖ ^ 2
  have ht_pos : ∀ k ≥ K₀, 0 < extrapWeight α k := fun k hk ↦ zero_lt_one.trans_le (ht_ge_one k hk)
  have hnoise_sq : Summable fun k ↦ (s k * extrapWeight α k * ‖e k ω‖) ^ 2 :=
    summable_sq_of_summable_of_nonneg_from
      (fun k hk ↦ mul_nonneg (mul_nonneg (hs_mem k (hK₀.trans hk)).1.le (ht_pos k hk).le)
        (norm_nonneg _)) hnoiseω
  obtain ⟨Cx₀, hCx₀⟩ := isBounded_iff_forall_norm_le.mp hbddω
  have hΔ_lim : Tendsto (fun k ↦ extrapWeight α k * ‖x k - x (k - 1)‖) atTop (𝓝 0) :=
    tendsto_mul_zero_of_isLittleO_one_div_grad (fun _ _ ↦ norm_nonneg _) ht_pos hodiffω
  obtain ⟨CΔ₀, hCΔ₀⟩ := hΔ_lim.bddAbove_range
  let C_z : ℝ := max Cx₀ 0 + ‖x_star‖ + max CΔ₀ 0
  have hC_z_nn : 0 ≤ C_z := by positivity
  have hz_le : ∀ k ≥ K₀, ‖z k - x_star‖ ≤ C_z := fun k hk ↦ by
    have h1 : ‖x (k - 1)‖ ≤ max Cx₀ 0 :=
      (hCx₀ (x (k - 1)) (Set.mem_range_self _)).trans (le_max_left Cx₀ 0)
    have h2 : extrapWeight α k * ‖x k - x (k - 1)‖ ≤ max CΔ₀ 0 :=
      (hCΔ₀ (Set.mem_range_self k)).trans (le_max_left CΔ₀ 0)
    have hdecomp : z k - x_star =
        (x (k - 1) - x_star) + extrapWeight α k • (x k - x (k - 1)) := by
      dsimp only [z]; rw [snagAnchor_apply]; abel
    rw [hdecomp]
    have htri1 := norm_add_le (x (k - 1) - x_star) (extrapWeight α k • (x k - x (k - 1)))
    have htri2 := norm_sub_le (x (k - 1)) x_star
    rw [norm_smul, Real.norm_of_nonneg (ht_pos k hk).le] at htri1
    dsimp only [C_z]
    linarith
  have hden_sub_pos : ∀ k ≥ K₀, 0 < s k * extrapWeight α k ^ 2 := fun k hk ↦
    mul_pos (hs_mem k (hK₀.trans hk)).1 (pow_pos (ht_pos k hk) 2)
  have hY_lim : Tendsto (fun k ↦ s k * extrapWeight α k ^ 2 * (f (y k) - ⨅ u, f u))
      atTop (𝓝 0) :=
    tendsto_mul_zero_of_isLittleO_one_div_grad (fun k _ ↦ hf.sub_iInf_nonneg (y k))
      hden_sub_pos hYosubω
  obtain ⟨CY₀, hCY₀⟩ := hY_lim.bddAbove_range
  let M_A : ℝ := (8 * (L : ℝ) / s_min) * max CY₀ 0
  have hA_le : ∀ n : ℕ, A (n + K₀) ≤ M_A := fun n ↦ by
    set m_idx := n + K₀
    have hm : K₀ ≤ m_idx := Nat.le_add_left K₀ n
    have htm1_le : extrapWeight α (m_idx + 1) ≤ 2 * extrapWeight α m_idx :=
      (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hm).2.2.1
    have htm1_sq : extrapWeight α (m_idx + 1) ^ 2 ≤ 4 * extrapWeight α m_idx ^ 2 := by
      have hp := pow_le_pow_left₀ (ht_pos (m_idx + 1) (by omega)).le htm1_le 2
      linarith
    have hgrad_le := hf.norm_gradient_sq_le_two_lip_sub_iInf (y m_idx)
    have hs_ge : s_min ≤ s m_idx := hs_min_le m_idx (hK₀.trans hm)
    have hCY : s m_idx * extrapWeight α m_idx ^ 2 * (f (y m_idx) - ⨅ u, f u) ≤ max CY₀ 0 :=
      (hCY₀ (Set.mem_range_self m_idx)).trans (le_max_left CY₀ 0)
    have hprod_le : s_min * A m_idx ≤
        8 * (L : ℝ) * (s m_idx * extrapWeight α m_idx ^ 2 * (f (y m_idx) - ⨅ u, f u)) := by
      dsimp only [A, g]
      have h1 := mul_le_mul htm1_sq hgrad_le (sq_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hs_inf.le
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hs_ge
          (mul_nonneg (sq_nonneg (extrapWeight α m_idx)) (hf.sub_iInf_nonneg (y m_idx))))
        (by positivity : 0 ≤ 8 * (L : ℝ))
      linarith
    rw [show M_A = (8 * (L : ℝ) * max CY₀ 0) / s_min by dsimp [M_A]; ring]
    exact (le_div_iff₀' hs_inf).mpr (hprod_le.trans (mul_le_mul_of_nonneg_left hCY (by positivity)))
  let δ : ℝ := s_min ^ 2 / 8
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let E : ℕ → ℝ := fun j ↦
    s j * (extrapWeight α (j + 1) - 1) * extrapWeight α (j + 1) * (f (y (j - 1)) - f x_star) +
      (1 / 2 : ℝ) * ‖z j - x_star‖ ^ 2
  have hE_nn : ∀ j ≥ K₀, 0 ≤ E j := fun j hj ↦ by
    dsimp only [E]
    have hs0 := (hs_mem j (hK₀.trans hj)).1.le
    have htk1 := ht_ge_one (j + 1) (by omega)
    have htk1_sub : 0 ≤ extrapWeight α (j + 1) - 1 := sub_nonneg.mpr htk1
    have hf0 : 0 ≤ f (y (j - 1)) - f x_star := sub_nonneg.mpr (hx_star (Set.mem_univ _))
    positivity
  let c₁ : ℝ := (1 / (4 * δ)) * (2 / (L : ℝ)) ^ 2 + 2
  let c₂ : ℝ := (1 / (4 * δ)) * (4 / (L : ℝ)) ^ 2
  let ξ : ℕ → ℝ := fun n ↦
    3 * s_min * (L : ℝ) *
        (s (n + K₀) * extrapWeight α (n + K₀ + 1) * (f (y (n + K₀)) - ⨅ u, f u)) +
      (2 * C_z) * (s (n + (K₀ + 1)) * extrapWeight α (n + (K₀ + 1)) * ‖e (n + (K₀ + 1)) ω‖) +
      c₁ * (s (n + (K₀ + 1)) * extrapWeight α (n + (K₀ + 1)) * ‖e (n + (K₀ + 1)) ω‖) ^ 2 +
      c₂ * (s (n + K₀) * extrapWeight α (n + K₀) * ‖e (n + K₀) ω‖) ^ 2
  have hξ_nn : ∀ n, 0 ≤ ξ n := fun n ↦ by
    dsimp only [ξ]
    have hs0 := (hs_mem (n + K₀) (by omega)).1.le
    have hs1 := (hs_mem (n + (K₀ + 1)) (by omega)).1.le
    have ht0 := (ht_pos (n + K₀) (by omega)).le
    have ht1 := (ht_pos (n + K₀ + 1) (by omega)).le
    have ht1' := (ht_pos (n + (K₀ + 1)) (by omega)).le
    have hf0 := hf.sub_iInf_nonneg (y (n + K₀))
    have hc1_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
    have hc2_nn : 0 ≤ c₂ := by dsimp [c₂]; positivity
    positivity
  have hξ_sum : Summable ξ :=
    (((((summable_nat_add_iff K₀).mpr hYsubω).mul_left (3 * s_min * (L : ℝ))).add
        (((summable_nat_add_iff (K₀ + 1)).mpr hnoiseω).mul_left (2 * C_z))).add
      (((summable_nat_add_iff (K₀ + 1)).mpr hnoise_sq).mul_left c₁)).add
      (((summable_nat_add_iff K₀).mpr hnoise_sq).mul_left c₂)
  have hyoung_aux : ∀ a b : ℝ, a * b ≤ δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2 := fun a b ↦ by
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    have hsq : 0 ≤ δ * (a - b / (2 * δ)) ^ 2 := by positivity
    have hexp : δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2 - a * b = δ * (a - b / (2 * δ)) ^ 2 := by
      field_simp; ring
    linarith
  have hstep_n : ∀ n : ℕ,
      E (n + (K₀ + 1) + 1) - E (n + (K₀ + 1)) + 4 * δ * A (n + K₀) ≤
        2 * δ * A (n + (K₀ + 1)) + ξ n := fun n ↦ by
    set k := n + (K₀ + 1)
    have hk_ge2 : 2 ≤ k := by omega
    have hk_prev_K₀ : K₀ ≤ n + K₀ := Nat.le_add_left K₀ n
    have hk_K₀ : K₀ ≤ k := by omega
    have hk_sub1 : k - 1 = n + K₀ := by omega
    have hk_eq_succ : n + K₀ + 1 = k := by omega
    have hlyap := snagExtrap_fixed_anchor_lyapunov_step_le hf (e := fun n ↦ e n ω)
      (x₀ := x₀ ω) (x₁ := x₁ ω) hx_star hk_ge2
      (hs_mem k (by omega)) (by rw [hk_sub1]; exact (hs_mem (n + K₀) (by omega)).2)
      (hs_anti (by change 1 ≤ k; omega) (by change 1 ≤ k + 1; omega) k.le_succ)
      (hs_anti (by change 1 ≤ k - 1; omega) (by change 1 ≤ k; omega) (Nat.sub_le k 1))
      (satisfiesK0From_iff.mp hk0 (k + 1) (by omega))
      (ht_ge_one (k + 1) (by omega)) (ht_ge_one (k + 2) (by omega))
      (satisfiesK1From_iff.mp hk1 (k + 1) (by omega))
    dsimp only at hlyap
    have hs_prod_ge : 4 * δ ≤ s k * s (k - 1) / 2 := by
      have hmul := mul_le_mul (hs_min_le k (by omega)) (hs_min_le (k - 1) (by omega))
        hs_inf.le (hs_mem k (by omega)).1.le
      dsimp only [δ]
      linarith
    have htk1 := ht_ge_one (k + 1) (by omega)
    have htk := ht_ge_one k hk_K₀
    have htk_prev := ht_ge_one (n + K₀) hk_prev_K₀
    have htk1_le : extrapWeight α (k + 1) ≤ 2 * extrapWeight α k :=
      (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk_K₀).2.2.1
    have htk_le_prev : extrapWeight α k ≤ 2 * extrapWeight α (n + K₀) := by
      rw [← hk_eq_succ]
      exact (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk_prev_K₀).2.2.1
    have hquad_t : extrapWeight α k ^ 2 - 3 * extrapWeight α k ≤
        extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) :=
      extrapWeight_sq_sub_three_mul_le (by omega : 1 ≤ k) (hα_mem k hk_K₀).2
        (satisfiesK0From_iff.mp hk0 (k + 1) (by omega)) htk htk1
    have hlhs_low : 4 * δ * A (n + K₀) -
        3 * s_min * (L : ℝ) *
          (s (n + K₀) * extrapWeight α (n + K₀ + 1) * (f (y (n + K₀)) - ⨅ u, f u)) ≤
        (s k * s (k - 1) / 2) * extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) *
          ‖g (k - 1)‖ ^ 2 := by
      have hA_eq : A (n + K₀) = extrapWeight α k ^ 2 * ‖g (k - 1)‖ ^ 2 := by
        dsimp only [A]; rw [hk_eq_succ, hk_sub1]
      have hgrad_sub : 3 * extrapWeight α k * (4 * δ * ‖g (k - 1)‖ ^ 2) ≤
          3 * s_min * (L : ℝ) *
            (s (n + K₀) * extrapWeight α (n + K₀ + 1) * (f (y (n + K₀)) - ⨅ u, f u)) := by
        rw [hk_sub1, hk_eq_succ]
        have hgr := hf.norm_gradient_sq_le_two_lip_sub_iInf (y (n + K₀))
        have hs_ge := hs_min_le (n + K₀) (by omega)
        have h1 : 4 * δ * ‖g (n + K₀)‖ ^ 2 ≤
            s_min * (L : ℝ) * (s (n + K₀) * (f (y (n + K₀)) - ⨅ u, f u)) := by
          dsimp only [δ, g]
          have hm1 := mul_le_mul_of_nonneg_left hgr (sq_nonneg s_min)
          have hm3 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hs_ge (hf.sub_iInf_nonneg (y (n + K₀))))
            (mul_nonneg hs_inf.le hL_pos.le)
          linarith
        have hm4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * extrapWeight α k)
        linarith
      have hqt_mul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquad_t (by positivity : 0 ≤ 4 * δ)) (sq_nonneg ‖g (k - 1)‖)
      have hs_mul := mul_le_mul_of_nonneg_right hs_prod_ge
        (mul_nonneg (mul_nonneg (zero_le_one.trans htk1) (sub_nonneg.mpr htk1))
          (sq_nonneg ‖g (k - 1)‖))
      rw [hA_eq]
      linarith
    have hrhs1 : -s k * extrapWeight α (k + 1) * ⟪e k ω, z k - x_star⟫_ℝ ≤
        (2 * C_z) * (s k * extrapWeight α k * ‖e k ω‖) := by
      have hcs : -⟪e k ω, z k - x_star⟫_ℝ ≤ ‖e k ω‖ * C_z :=
        ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_left (hz_le k hk_K₀) (norm_nonneg _))
      have hm1 := mul_le_mul_of_nonneg_left hcs
        (mul_nonneg (hs_mem k (by omega)).1.le (zero_le_one.trans htk1))
      have hm2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htk1_le (hs_mem k (by omega)).1.le)
        (mul_nonneg (norm_nonneg (e k ω)) hC_z_nn)
      linarith
    have hrhs2 : s k ^ 2 * extrapWeight α (k + 1) ^ 2 * ⟪g k, e k ω⟫_ℝ ≤
        δ * A k + (1 / (4 * δ)) * (2 / (L : ℝ)) ^ 2 * (s k * extrapWeight α k * ‖e k ω‖) ^ 2 := by
      set a := extrapWeight α (k + 1) * ‖g k‖
      set b := (2 / (L : ℝ)) * (s k * extrapWeight α k * ‖e k ω‖)
      have hab : s k ^ 2 * extrapWeight α (k + 1) ^ 2 * ⟪g k, e k ω⟫_ℝ ≤ a * b := by
        have hm1 := mul_le_mul_of_nonneg_left (real_inner_le_norm (g k) (e k ω))
          (mul_nonneg (sq_nonneg (s k)) (sq_nonneg (extrapWeight α (k + 1))))
        have hsk_le : s k * extrapWeight α (k + 1) ≤ (2 / (L : ℝ)) * extrapWeight α k := by
          have hm := mul_le_mul (hs_mem k (by omega)).2 htk1_le (zero_le_one.trans htk1)
            (by positivity)
          linarith [show (1 / (L : ℝ)) * (2 * extrapWeight α k) =
            (2 / (L : ℝ)) * extrapWeight α k by ring]
        have hm2 := mul_le_mul_of_nonneg_right hsk_le
          (mul_nonneg (mul_nonneg (hs_mem k (by omega)).1.le (zero_le_one.trans htk1))
            (mul_nonneg (norm_nonneg (g k)) (norm_nonneg (e k ω))))
        dsimp only [a, b]
        linarith [show s k * extrapWeight α (k + 1) *
            (s k * extrapWeight α (k + 1) * (‖g k‖ * ‖e k ω‖)) =
            s k ^ 2 * extrapWeight α (k + 1) ^ 2 * (‖g k‖ * ‖e k ω‖) by ring,
          show (2 / (L : ℝ)) * extrapWeight α k *
            (s k * extrapWeight α (k + 1) * (‖g k‖ * ‖e k ω‖)) =
            (extrapWeight α (k + 1) * ‖g k‖) *
              ((2 / (L : ℝ)) * (s k * extrapWeight α k * ‖e k ω‖)) by ring]
      have hyoung : a * b ≤ δ * A k +
          (1 / (4 * δ)) * (2 / (L : ℝ)) ^ 2 * (s k * extrapWeight α k * ‖e k ω‖) ^ 2 := by
        have hy := hyoung_aux a b
        have ha_sq : a ^ 2 = A k := by dsimp [a, A]; ring
        have hb_sq : (1 / (4 * δ)) * b ^ 2 =
            (1 / (4 * δ)) * (2 / (L : ℝ)) ^ 2 * (s k * extrapWeight α k * ‖e k ω‖) ^ 2 := by
          dsimp [b]; ring
        rw [ha_sq, hb_sq] at hy
        exact hy
      exact hab.trans hyoung
    have hrhs3 : (1 / 2 : ℝ) * s k ^ 2 * extrapWeight α (k + 1) ^ 2 * ‖e k ω‖ ^ 2 ≤
        2 * (s k * extrapWeight α k * ‖e k ω‖) ^ 2 := by
      have hp := pow_le_pow_left₀ (zero_le_one.trans htk1) htk1_le 2
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (sq_nonneg (s k))) (sq_nonneg ‖e k ω‖)
      linarith [show s k ^ 2 * (2 * extrapWeight α k) ^ 2 * ‖e k ω‖ ^ 2 =
        4 * (s k * extrapWeight α k * ‖e k ω‖) ^ 2 by ring]
    have hrhs4 : -s k * s (k - 1) * extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) *
          ⟪g k, e (k - 1) ω⟫_ℝ ≤
        δ * A k + c₂ * (s (n + K₀) * extrapWeight α (n + K₀) * ‖e (n + K₀) ω‖) ^ 2 := by
      set a := extrapWeight α (k + 1) * ‖g k‖
      set b := (4 / (L : ℝ)) * (s (n + K₀) * extrapWeight α (n + K₀) * ‖e (n + K₀) ω‖)
      have hab : -s k * s (k - 1) * extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) *
            ⟪g k, e (k - 1) ω⟫_ℝ ≤ a * b := by
        rw [hk_sub1]
        have hcs : -⟪g k, e (n + K₀) ω⟫_ℝ ≤ ‖g k‖ * ‖e (n + K₀) ω‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hm1 := mul_le_mul_of_nonneg_left hcs
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (hs_mem k (by omega)).1.le (hs_mem (n + K₀) (by omega)).1.le)
              (zero_le_one.trans htk1))
            (sub_nonneg.mpr htk1))
        have htk1_le4 : s k * (extrapWeight α (k + 1) - 1) ≤
            (4 / (L : ℝ)) * extrapWeight α (n + K₀) := by
          have ht4 : extrapWeight α (k + 1) - 1 ≤ 4 * extrapWeight α (n + K₀) := by linarith
          have hm := mul_le_mul (hs_mem k (by omega)).2 ht4 (sub_nonneg.mpr htk1) (by positivity)
          linarith [show (1 / (L : ℝ)) * (4 * extrapWeight α (n + K₀)) =
            (4 / (L : ℝ)) * extrapWeight α (n + K₀) by ring]
        have hm2 := mul_le_mul_of_nonneg_right htk1_le4
          (mul_nonneg (mul_nonneg (hs_mem (n + K₀) (by omega)).1.le (zero_le_one.trans htk1))
            (mul_nonneg (norm_nonneg (g k)) (norm_nonneg (e (n + K₀) ω))))
        dsimp only [a, b]
        linarith [show -s k * s (n + K₀) * extrapWeight α (k + 1) *
            (extrapWeight α (k + 1) - 1) * ⟪g k, e (n + K₀) ω⟫_ℝ =
            s k * s (n + K₀) * extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) *
              (-⟪g k, e (n + K₀) ω⟫_ℝ) by ring,
          show s k * (extrapWeight α (k + 1) - 1) *
            (s (n + K₀) * extrapWeight α (k + 1) * (‖g k‖ * ‖e (n + K₀) ω‖)) =
            s k * s (n + K₀) * extrapWeight α (k + 1) * (extrapWeight α (k + 1) - 1) *
              (‖g k‖ * ‖e (n + K₀) ω‖) by ring,
          show (4 / (L : ℝ)) * extrapWeight α (n + K₀) *
            (s (n + K₀) * extrapWeight α (k + 1) * (‖g k‖ * ‖e (n + K₀) ω‖)) =
            (extrapWeight α (k + 1) * ‖g k‖) *
              ((4 / (L : ℝ)) *
                (s (n + K₀) * extrapWeight α (n + K₀) * ‖e (n + K₀) ω‖)) by ring]
      have hyoung := hyoung_aux a b
      have ha_sq : a ^ 2 = A k := by dsimp [a, A]; ring
      have hb_sq : (1 / (4 * δ)) * b ^ 2 =
          c₂ * (s (n + K₀) * extrapWeight α (n + K₀) * ‖e (n + K₀) ω‖) ^ 2 := by
        dsimp [b, c₂]; ring
      rw [ha_sq, hb_sq] at hyoung
      exact hab.trans hyoung
    have hc1_split : c₁ * (s k * extrapWeight α k * ‖e k ω‖) ^ 2 =
        (1 / (4 * δ)) * (2 / (L : ℝ)) ^ 2 * (s k * extrapWeight α k * ‖e k ω‖) ^ 2 +
          2 * (s k * extrapWeight α k * ‖e k ω‖) ^ 2 := by
      dsimp only [c₁]; ring
    dsimp only [ξ]
    change E (k + 1) - E k + 4 * δ * A (n + K₀) ≤ 2 * δ * A k + _
    dsimp only [E, y, z, g] at *
    linarith
  have hsum_shift : Summable fun n ↦ A (n + K₀) := by
    refine summable_of_sum_range_le
      (c := ((∑' n, ξ n) + E (K₀ + 1) + 2 * δ * M_A) / (2 * δ))
      (fun n ↦ by dsimp [A]; positivity) fun N ↦ ?_
    have hsum_step : ∑ n ∈ Finset.range N,
        (E (n + (K₀ + 1) + 1) - E (n + (K₀ + 1)) + 4 * δ * A (n + K₀) -
          2 * δ * A (n + (K₀ + 1))) ≤ ∑ n ∈ Finset.range N, ξ n :=
      Finset.sum_le_sum fun n _ ↦ by linarith [hstep_n n]
    have htel_E : ∑ n ∈ Finset.range N, (E (n + 1 + (K₀ + 1)) - E (n + (K₀ + 1))) =
        E (N + (K₀ + 1)) - E (K₀ + 1) := by
      simpa only [Nat.zero_add] using Finset.sum_range_sub (fun n ↦ E (n + (K₀ + 1))) N
    have htel_A : ∑ n ∈ Finset.range N, (2 * δ * A (n + 1 + K₀) - 2 * δ * A (n + K₀)) =
        2 * δ * A (N + K₀) - 2 * δ * A K₀ := by
      simpa only [Nat.zero_add] using Finset.sum_range_sub (fun n ↦ 2 * δ * A (n + K₀)) N
    have hrewrite : ∑ n ∈ Finset.range N,
        (E (n + (K₀ + 1) + 1) - E (n + (K₀ + 1)) + 4 * δ * A (n + K₀) -
          2 * δ * A (n + (K₀ + 1))) =
        (∑ n ∈ Finset.range N, (E (n + 1 + (K₀ + 1)) - E (n + (K₀ + 1)))) +
          2 * δ * (∑ n ∈ Finset.range N, A (n + K₀)) -
          ∑ n ∈ Finset.range N, (2 * δ * A (n + 1 + K₀) - 2 * δ * A (n + K₀)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show n + (K₀ + 1) + 1 = n + 1 + (K₀ + 1) by omega,
        show n + (K₀ + 1) = n + 1 + K₀ by omega]
      ring
    rw [hrewrite, htel_E, htel_A] at hsum_step
    have hξ_le : ∑ n ∈ Finset.range N, ξ n ≤ ∑' n, ξ n :=
      hξ_sum.sum_le_tsum (Finset.range N) fun n _ ↦ hξ_nn n
    have hEN_nn : 0 ≤ E (N + (K₀ + 1)) := hE_nn (N + (K₀ + 1)) (by omega)
    have hAK₀_nn : 0 ≤ 2 * δ * A K₀ := by dsimp [A]; positivity
    have hAN_le : 2 * δ * A (N + K₀) ≤ 2 * δ * M_A :=
      mul_le_mul_of_nonneg_left (hA_le N) (by positivity)
    exact (le_div_iff₀' (by positivity : 0 < 2 * δ)).mpr (by linarith)
  exact (summable_nat_add_iff K₀).mp hsum_shift

private lemma sragIterW_zero_sm_and_memLp_grad {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    (s α : ℕ → ℝ) {e : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hmd : IsMartingaleDiffNoise ℱ μ e) :
    StronglyMeasurable[ℱ 1] (fun ω ↦ sragIterW f s α (fun n ↦ e n ω) (y₀ ω) 0) ∧
      MemLp (fun ω ↦ sragIterW f s α (fun n ↦ e n ω) (y₀ ω) 0) 2 μ := by
  obtain ⟨he_sm, he_L2, -⟩ := isMartingaleDiffNoise_iff.mp hmd
  have h01 : ℱ 0 ≤ ℱ 1 := ℱ.mono (Nat.zero_le 1)
  have hw_eq : (fun ω ↦ sragIterW f s α (fun n ↦ e n ω) (y₀ ω) 0) =
      fun ω ↦ y₀ ω - s 0 • (gradient f (y₀ ω) + e 0 ω) := by
    ext ω
    rw [sragIterW_def, sragIterY_zero]
  rw [hw_eq]
  exact ⟨(hy₀_sm.mono h01).sub
      ((((hf.continuous_gradient.comp_stronglyMeasurable hy₀_sm).mono h01).add
        (he_sm 0)).const_smul (s 0)),
    hy₀_L2.sub (((hf.memLp_gradient_comp hy₀_L2).add (he_L2 0)).const_smul (s 0))⟩

/-- Thresholded `(SRAG)_{\alpha_{k+1}}` gradient-summability engine (`K₀ ≥ 1`): under
`0 < ⨅ k, s k`, `α_k ∈ [0, 1]` for `k ≥ K₀`, `SatisfiesK0From K₀ α`,
`SatisfiesK1PlusFrom K₀ m α`, and `SatisfiesK2PlusFrom K₀ ℱ μ s α e`, the weighted squared gradient
norms `t_{k+1}^2 ‖∇f(y_k)‖^2` are almost surely summable. -/
theorem srag_ae_summable_extrapWeight_sq_norm_gradient_sq_from
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {y₀ : Ω → H} (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    (hs_inf : 0 < ⨅ k, s k) {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1) (hk0 : SatisfiesK0From K₀ α)
    {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α) (hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α e) :
    ∀ᵐ ω ∂μ, Summable fun k ↦
      extrapWeight α (k + 1) ^ 2 *
        ‖gradient f (sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k)‖ ^ 2 := by
  obtain ⟨hw₀_sm, hw₀_L2⟩ := sragIterW_zero_sm_and_memLp_grad hf s α hy₀_sm hy₀_L2
    (satisfiesK2PlusFrom_iff.mp hk2p).1
  have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
  have hs_inf' : 0 < ⨅ k : {k : ℕ // 1 ≤ k}, s k :=
    hs_inf.trans_le
      (le_ciInf fun ⟨k, _⟩ ↦ ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ (hs_mem j).1.le⟩ k)
  have hextrap := snagExtrap_ae_summable_extrapWeight_sq_norm_gradient_sq_from hf hy₀_sm hw₀_sm
    hy₀_L2 hw₀_L2 (fun k _ ↦ hs_mem k) (hs_anti.antitoneOn (Set.Ici 1)) hs_inf' hK₀ hα_mem
    hk0 hk1p hk2p
  filter_upwards [hextrap] with ω hω
  exact (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hω).congr fun n ↦ by
    rw [sragIterY_eq_snagExtrap (Nat.le_add_left 1 n)])

/-- Unshifted variable-step `(SRAG)_{\alpha_{k+1}}` gradient summability (`K₀ = 1`) under
antitone step sizes `s_k ∈ (0, 1 / L]` bounded away from zero (`0 < ⨅ k, s k`). -/
theorem srag_ae_summable_extrapWeight_sq_norm_gradient_sq_varStep
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {y₀ : Ω → H} (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    (hs_inf : 0 < ⨅ k, s k) (hα_mem : ∀ k ≥ 1, α k ∈ Set.Icc 0 1)
    (hk0 : SatisfiesK0 α) {m : ℝ} (hk1p : SatisfiesK1Plus m α)
    (hk2p : SatisfiesK2Plus ℱ μ s α e) :
    ∀ᵐ ω ∂μ, Summable fun k ↦
      extrapWeight α (k + 1) ^ 2 *
        ‖gradient f (sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k)‖ ^ 2 :=
  srag_ae_summable_extrapWeight_sq_norm_gradient_sq_from hf hy₀_sm hy₀_L2 hs_mem hs_anti hs_inf
    le_rfl hα_mem (satisfiesK0From_iff.mpr (satisfiesK0_iff.mp hk0))
    (satisfiesK1PlusFrom_iff.mpr (satisfiesK1Plus_iff.mp hk1p)) (hk2p.satisfiesK2PlusFrom 1)

/-- Almost-sure convergence of `gradient f (y_k)` to `0` and summability of
`extrapWeight α (k + 1) ^ 2 * ‖gradient f (y_k)‖ ^ 2` for `(SRAG)_{\alpha_{k+1}}` with constant
step size `s ∈ (0, 1 / L]`. -/
theorem srag_ae_summable_extrapWeight_sq_norm_gradient_sq
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s : ℝ} {α : ℕ → ℝ}
    {e : ℕ → Ω → H} {y₀ : Ω → H} (hy₀_sm : StronglyMeasurable[ℱ 0] y₀)
    (hy₀_L2 : MemLp y₀ 2 μ) (hs : s ∈ Set.Ioc 0 (1 / (L : ℝ)))
    (hα_mem : ∀ k ≥ 1, α k ∈ Set.Icc 0 1) (hk0 : SatisfiesK0 α)
    {m : ℝ} (hk1p : SatisfiesK1Plus m α)
    (hk2p : SatisfiesK2Plus ℱ μ (fun _ ↦ s) α e) :
    let Y := fun k ω ↦ sragIterY f (fun _ ↦ s) α (fun n ↦ e n ω) (y₀ ω) k
    (∀ᵐ ω ∂μ, Tendsto (fun k ↦ gradient f (Y k ω)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Summable fun k ↦ extrapWeight α (k + 1) ^ 2 * ‖gradient f (Y k ω)‖ ^ 2) := by
  intro Y
  have hsum : ∀ᵐ ω ∂μ, Summable fun k ↦ extrapWeight α (k + 1) ^ 2 * ‖gradient f (Y k ω)‖ ^ 2 :=
    srag_ae_summable_extrapWeight_sq_norm_gradient_sq_varStep hf hy₀_sm hy₀_L2 (fun _ ↦ hs)
      antitone_const (by simpa only [ciInf_const] using hs.1) hα_mem hk0 hk1p hk2p
  refine ⟨?_, hsum⟩
  filter_upwards [hsum] with ω hω
  have hsq_zero : Tendsto (fun k ↦ ‖gradient f (Y k ω)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ by
        have htk1 : 1 ≤ extrapWeight α (k + 1) :=
          one_le_extrapWeight_of_nonneg fun j hj ↦ (hα_mem j (by omega)).1
        exact le_mul_of_one_le_left (sq_nonneg _)
          (one_le_pow₀ htk1))
      hω.tendsto_atTop_zero
  have hnorm_zero : Tendsto (fun k ↦ ‖gradient f (Y k ω)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

/-- Thresholded almost-sure `o(1 / extrapWeight α k)` gradient-norm rate (`K₀ ≥ 1`) for
`(SRAG)_{\alpha_{k+1}}` under variable antitone step sizes bounded away from zero. -/
theorem srag_gradient_isLittleO_from
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s α : ℕ → ℝ} {e : ℕ → Ω → H}
    {y₀ : Ω → H} (hy₀_sm : StronglyMeasurable[ℱ 0] y₀) (hy₀_L2 : MemLp y₀ 2 μ)
    (hs_mem : ∀ k, s k ∈ Set.Ioc 0 (1 / (L : ℝ))) (hs_anti : Antitone s)
    (hs_inf : 0 < ⨅ k, s k) {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hα_mem : ∀ k ≥ K₀, α k ∈ Set.Icc 0 1) (hk0 : SatisfiesK0From K₀ α)
    {m : ℝ} (hk1p : SatisfiesK1PlusFrom K₀ m α) (hk2p : SatisfiesK2PlusFrom K₀ ℱ μ s α e) :
    ∀ᵐ ω ∂μ, (fun k ↦ ‖gradient f (sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k)‖) =o[atTop]
      (fun k ↦ 1 / extrapWeight α k) := by
  have hsum := srag_ae_summable_extrapWeight_sq_norm_gradient_sq_from hf hy₀_sm hy₀_L2 hs_mem
    hs_anti hs_inf hK₀ hα_mem hk0 hk1p hk2p
  filter_upwards [hsum] with ω hω
  set Y := fun k ↦ sragIterY f s α (fun n ↦ e n ω) (y₀ ω) k
  have ht_pos : ∀ k ≥ K₀, 0 < extrapWeight α k := fun k hk ↦
    zero_lt_one.trans_le (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk).1
  have hsq_zero : Tendsto (fun k ↦ (extrapWeight α k * ‖gradient f (Y k)‖) ^ 2) atTop (𝓝 0) :=
    squeeze_zero'
      (g := fun k ↦ 4 * (extrapWeight α (k + 1) ^ 2 * ‖gradient f (Y k)‖ ^ 2))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨K₀, fun k hk ↦ by
        have hrev := (extrapWeight_two_sided_bounds_grad hK₀ hα_mem hk0 hk1p hk).2.2.2
        have hpow := pow_le_pow_left₀ (ht_pos k hk).le hrev 2
        have hmul := mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖gradient f (Y k)‖)
        linarith [show (extrapWeight α k * ‖gradient f (Y k)‖) ^ 2 =
          extrapWeight α k ^ 2 * ‖gradient f (Y k)‖ ^ 2 by ring,
          show (2 * extrapWeight α (k + 1)) ^ 2 * ‖gradient f (Y k)‖ ^ 2 =
          4 * (extrapWeight α (k + 1) ^ 2 * ‖gradient f (Y k)‖ ^ 2) by ring]⟩)
      (by simpa only [mul_zero] using hω.tendsto_atTop_zero.const_mul 4)
  have hmul_zero : Tendsto (fun k ↦ extrapWeight α k * ‖gradient f (Y k)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    exact Real.sqrt_sq (mul_nonneg (ht_pos k hk).le (norm_nonneg _))
  exact isLittleO_one_div_of_tendsto_mul_zero_grad (fun _ _ ↦ norm_nonneg _) ht_pos hmul_zero

/-- Almost-sure `o(1 / extrapWeight α k)` gradient-norm rate for `(SRAG)_{\alpha_{k+1}}` with
constant step size `s ∈ (0, 1 / L]`. -/
theorem srag_gradient_isLittleO
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {s : ℝ} {α : ℕ → ℝ}
    {e : ℕ → Ω → H} {y₀ : Ω → H} (hy₀_sm : StronglyMeasurable[ℱ 0] y₀)
    (hy₀_L2 : MemLp y₀ 2 μ) (hs : s ∈ Set.Ioc 0 (1 / (L : ℝ)))
    (hα_mem : ∀ k ≥ 1, α k ∈ Set.Icc 0 1) (hk0 : SatisfiesK0 α)
    {m : ℝ} (hk1p : SatisfiesK1Plus m α)
    (hk2p : SatisfiesK2Plus ℱ μ (fun _ ↦ s) α e) :
    ∀ᵐ ω ∂μ,
      (fun k ↦ ‖gradient f (sragIterY f (fun _ ↦ s) α (fun n ↦ e n ω) (y₀ ω) k)‖) =o[atTop]
        (fun k ↦ 1 / extrapWeight α k) :=
  srag_gradient_isLittleO_from hf hy₀_sm hy₀_L2 (fun _ ↦ hs) antitone_const
    (by simpa only [ciInf_const] using hs.1) le_rfl hα_mem
    (satisfiesK0From_iff.mpr (satisfiesK0_iff.mp hk0))
    (satisfiesK1PlusFrom_iff.mpr (satisfiesK1Plus_iff.mp hk1p)) (hk2p.satisfiesK2PlusFrom 1)

end StochasticGradientRate

end GradientConvergenceRate

end Papers.arxiv_2403_04860
