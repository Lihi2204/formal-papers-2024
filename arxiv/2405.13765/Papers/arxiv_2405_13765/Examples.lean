module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Travis E. Gibson, Sawal Acharya, Anjali Parashar, Joseph E. Gaudio, and Anuradha M. Annaswamy,
"On the stability of gradient descent with second order dynamics for time-varying cost
functions", arXiv:2405.13765 (v1), https://arxiv.org/abs/2405.13765. Original paper copyright
(c) 2024-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_13765.ConvexStability
public import Papers.arxiv_2405_13765.StrongConvexStability
public import Papers.arxiv_2405_13765.TimeVaryingStability

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Streaming Regression Example and Experimental Log-Cosh Potentials

Formalization of the 2-dimensional streaming linear regression counterexample (Section 4,
`\label{example:1}`), the experimental time-varying log-cosh potential family and Figures 1–3
schedules (Section 3 `\eqref{eq:cost}` and Appendix B `\label{app:exp}`), and a non-degenerate
2-dimensional strongly convex time-varying witness instantiating Proposition 2 (`\label{prop:2}`)
from Gibson, Acharya, Parashar, Gaudio, and Annaswamy (*On the stability of gradient descent with
second order dynamics for time-varying cost functions*, `arXiv:2405.13765v1`).

## Main declarations

- **Section 4 streaming regression example**:
  `Papers.arxiv_2405_13765.ex1Data`, `Papers.arxiv_2405_13765.ex1Data_def`,
  `Papers.arxiv_2405_13765.ex1Data_lt`, `Papers.arxiv_2405_13765.ex1Data_ge`,
  `Papers.arxiv_2405_13765.ex1Cost`, `Papers.arxiv_2405_13765.ex1Cost_def`,
  `Papers.arxiv_2405_13765.ex1Grad`, `Papers.arxiv_2405_13765.ex1Grad_def`,
  `Papers.arxiv_2405_13765.ex1Minimizer`, `Papers.arxiv_2405_13765.ex1Minimizer_def`,
  `Papers.arxiv_2405_13765.ex1Cost_convexOn`,
  `Papers.arxiv_2405_13765.ex1Cost_hasLipschitzGrad`,
  `Papers.arxiv_2405_13765.ex1_isSmoothConvexBounded`,
  `Papers.arxiv_2405_13765.ex1_hasCommonMinimizer`,
  `Papers.arxiv_2405_13765.ex1_unique_commonMinimizer`,
  `Papers.arxiv_2405_13765.ex1_delay_at_switch`,
  `Papers.arxiv_2405_13765.ex1_cor1_convergent`.
- **Appendix B experimental log-cosh potential and Figures 1–3 witnesses**:
  `Papers.arxiv_2405_13765.logCoshCost`, `Papers.arxiv_2405_13765.logCoshCost_def`,
  `Papers.arxiv_2405_13765.logCoshGrad`, `Papers.arxiv_2405_13765.logCoshGrad_def`,
  `Papers.arxiv_2405_13765.logCoshCost_hasDerivAt`,
  `Papers.arxiv_2405_13765.logCoshGrad_hasDerivAt`,
  `Papers.arxiv_2405_13765.logCoshCost_convexOn`,
  `Papers.arxiv_2405_13765.logCoshCost_hasLipschitzGrad`,
  `Papers.arxiv_2405_13765.logCoshCost_isMinOn`,
  `Papers.arxiv_2405_13765.appExp_fig2_witness`,
  `Papers.arxiv_2405_13765.appExp_fig1_fig3_witness`.
- **Strongly convex 2-dimensional time-varying witness**:
  `Papers.arxiv_2405_13765.prop2_euclidean2_witness`.

## Source correspondence

From `main.tex` (`arXiv:2405.13765v1`):

- Section 4, `\label{example:1}` and `\eqref{eq:ex1:grad}`:
  `Papers.arxiv_2405_13765.ex1Data`, `Papers.arxiv_2405_13765.ex1Cost`,
  `Papers.arxiv_2405_13765.ex1Grad`, `Papers.arxiv_2405_13765.ex1Minimizer`,
  `Papers.arxiv_2405_13765.ex1Cost_convexOn`,
  `Papers.arxiv_2405_13765.ex1Cost_hasLipschitzGrad`,
  `Papers.arxiv_2405_13765.ex1_isSmoothConvexBounded`,
  `Papers.arxiv_2405_13765.ex1_hasCommonMinimizer`,
  `Papers.arxiv_2405_13765.ex1_unique_commonMinimizer`,
  `Papers.arxiv_2405_13765.ex1_delay_at_switch`,
  `Papers.arxiv_2405_13765.ex1_cor1_convergent`.
- Section 3, `\eqref{eq:cost}`, and Appendix B, `\label{app:exp}`
  (§B.1–§B.3, `\label{thm:time_varying}`):
  `Papers.arxiv_2405_13765.logCoshCost`, `Papers.arxiv_2405_13765.logCoshGrad`,
  `Papers.arxiv_2405_13765.logCoshCost_hasDerivAt`,
  `Papers.arxiv_2405_13765.logCoshGrad_hasDerivAt`,
  `Papers.arxiv_2405_13765.logCoshCost_convexOn`,
  `Papers.arxiv_2405_13765.logCoshCost_hasLipschitzGrad`,
  `Papers.arxiv_2405_13765.logCoshCost_isMinOn`,
  `Papers.arxiv_2405_13765.appExp_fig2_witness`,
  `Papers.arxiv_2405_13765.appExp_fig1_fig3_witness`.
- Section 2.3, `\label{prop:2}` (non-degenerate 2D strongly convex time-varying witness):
  `Papers.arxiv_2405_13765.prop2_euclidean2_witness`.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2405_13765

/-! ### Section 4 Example 1: 2D streaming linear regression -/

section Example1

/-- Streaming regression data vector in `ℝ^2` (`\label{example:1}`): `!₂[1, 0]` for `t < τ` and
`!₂[0, 1]` for `τ ≤ t`. -/
def ex1Data (τ t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if t < τ then !₂[1, 0] else !₂[0, 1]

/-- Defining formula for `Optimization.HighOrderTuner.ex1Data`. -/
theorem ex1Data_def (τ t : ℕ) :
    ex1Data τ t = if t < τ then !₂[1, 0] else !₂[0, 1] := rfl

/-- Before the switch time (`t < τ`), `ex1Data τ t` equals `!₂[1, 0]`. -/
@[simp]
theorem ex1Data_lt {τ t : ℕ} (h : t < τ) : ex1Data τ t = !₂[1, 0] := by
  rw [ex1Data_def, ite_eq_left_iff.2 fun hnot ↦ absurd h hnot]

/-- At or after the switch time (`τ ≤ t`), `ex1Data τ t` equals `!₂[0, 1]`. -/
@[simp]
theorem ex1Data_ge {τ t : ℕ} (h : τ ≤ t) : ex1Data τ t = !₂[0, 1] := by
  rw [ex1Data_def, ite_eq_right_iff.2 fun hlt ↦ absurd hlt (Nat.not_lt.2 h)]

/-- Streaming regression cost `f_t(x) = (1 - ⟪ex1Data τ t, x⟫_ℝ) ^ 2` (`\label{example:1}`). -/
def ex1Cost (τ t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - ⟪ex1Data τ t, x⟫_ℝ) ^ 2

/-- Defining formula for `Optimization.HighOrderTuner.ex1Cost`. -/
theorem ex1Cost_def (τ t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Cost τ t x = (1 - ⟪ex1Data τ t, x⟫_ℝ) ^ 2 := rfl

/-- Gradient `∇ f_t(x) = (-2 * (1 - ⟪ex1Data τ t, x⟫_ℝ)) • ex1Data τ t` of `ex1Cost τ t`
(`\eqref{eq:ex1:grad}`). -/
def ex1Grad (τ t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-2 * (1 - ⟪ex1Data τ t, x⟫_ℝ)) • ex1Data τ t

/-- Defining formula for `Optimization.HighOrderTuner.ex1Grad`. -/
theorem ex1Grad_def (τ t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Grad τ t x = (-2 * (1 - ⟪ex1Data τ t, x⟫_ℝ)) • ex1Data τ t := rfl

/-- Common global minimizer `!₂[1, 1]` of `ex1Cost τ t` for all `t : ℕ`. -/
def ex1Minimizer : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- Defining formula for `Optimization.HighOrderTuner.ex1Minimizer`. -/
theorem ex1Minimizer_def : ex1Minimizer = !₂[1, 1] := rfl

private lemma inner_e0_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ = x 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_e1_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ = x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma norm_e0_eq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))]

private lemma norm_e1_eq : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  nlinarith [norm_nonneg (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))]

private lemma norm_ex1Data (τ t : ℕ) : ‖ex1Data τ t‖ = 1 := by
  rcases lt_or_ge t τ with h | h
  · rw [ex1Data_lt h, norm_e0_eq]
  · rw [ex1Data_ge h, norm_e1_eq]

private lemma ex1Cost_hasFDerivAt (τ t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ex1Cost τ t) (innerSL ℝ (ex1Grad τ t x)) x := by
  set d : EuclideanSpace ℝ (Fin 2) := ex1Data τ t
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - innerSL ℝ d y)
      (0 - innerSL ℝ d) x :=
    (hasFDerivAt_const (1 : ℝ) x).sub (innerSL ℝ d).hasFDerivAt
  have hsq := (hasDerivAt_pow 2 (1 - ⟪d, x⟫_ℝ)).comp_hasFDerivAt x hlin
  refine hsq.congr_fderiv ?_
  ext v
  simp [ex1Grad_def, d]

/-- Global convexity of `ex1Cost τ t` on `EuclideanSpace ℝ (Fin 2)` for all `τ, t : ℕ`. -/
theorem ex1Cost_convexOn (τ t : ℕ) : ConvexOn ℝ Set.univ (ex1Cost τ t) := by
  rw [← strongConvexOn_zero,
    strongConvexOn_iff_forall_add_inner_add_half_le (ex1Cost_hasFDerivAt τ t)]
  intro x y
  rw [ex1Cost_def, ex1Cost_def, ex1Grad_def]
  set d : EuclideanSpace ℝ (Fin 2) := ex1Data τ t
  have hin : ⟪(-2 * (1 - ⟪d, x⟫_ℝ)) • d, y - x⟫_ℝ =
      (-2 * (1 - ⟪d, x⟫_ℝ)) * (⟪d, y⟫_ℝ - ⟪d, x⟫_ℝ) := by
    rw [real_inner_smul_left, inner_sub_right]
  rw [hin]
  nlinarith [sq_nonneg (⟪d, x⟫_ℝ - ⟪d, y⟫_ℝ)]

/-- `2`-smoothness (`HasLipschitzGrad 2`) of `(ex1Cost τ t, ex1Grad τ t)` for all `τ, t : ℕ`. -/
theorem ex1Cost_hasLipschitzGrad (τ t : ℕ) :
    TauCeti.HasLipschitzGrad 2 (ex1Cost τ t) (ex1Grad τ t) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, ex1Cost_hasFDerivAt τ t, fun x y ↦ ?_⟩
  set d : EuclideanSpace ℝ (Fin 2) := ex1Data τ t
  have hdiff : ex1Grad τ t x - ex1Grad τ t y = (2 * ⟪d, x - y⟫_ℝ) • d := by
    rw [ex1Grad_def, ex1Grad_def, inner_sub_right, ← sub_smul]
    congr 1
    ring
  rw [hdiff, norm_smul, norm_mul, Real.norm_of_nonneg zero_le_two, norm_ex1Data τ t, mul_one]
  have hcs : ‖⟪d, x - y⟫_ℝ‖ ≤ ‖x - y‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm d (x - y)).trans_eq (by rw [norm_ex1Data τ t, one_mul])
  linarith

/-- Standing Assumption 1 (`IsSmoothConvexBounded`) for `ex1Cost τ` with uniform smoothness
constant `2`. -/
theorem ex1_isSmoothConvexBounded (τ : ℕ) :
    IsSmoothConvexBounded (ex1Cost τ) (ex1Grad τ) (fun _ ↦ 2) := by
  rw [isSmoothConvexBounded_iff]
  refine ⟨fun t ↦ ⟨ex1Cost_convexOn τ t, ex1Cost_hasLipschitzGrad τ t⟩, ⟨2, ?_⟩⟩
  rintro _ ⟨_, rfl⟩
  exact le_rfl

/-- Standing Assumption 2 (`HasCommonMinimizer`) for `ex1Cost τ` at `ex1Minimizer = !₂[1, 1]`. -/
theorem ex1_hasCommonMinimizer (τ : ℕ) : HasCommonMinimizer (ex1Cost τ) ex1Minimizer := by
  rw [hasCommonMinimizer_iff]
  intro t
  rw [isMinOn_iff]
  intro x _
  rw [ex1Cost_def, ex1Cost_def, ex1Minimizer_def]
  have hmin_val : (1 - ⟪ex1Data τ t, (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ^ 2 = 0 := by
    rcases lt_or_ge t τ with h | h
    · rw [ex1Data_lt h, inner_e0_eq]
      norm_num
    · rw [ex1Data_ge h, inner_e1_eq]
      norm_num
  rw [hmin_val]
  exact sq_nonneg _

/-- Uniqueness of the common global minimizer `ex1Minimizer = !₂[1, 1]` whenever `0 < τ`. -/
theorem ex1_unique_commonMinimizer {τ : ℕ} (hτ : 0 < τ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : HasCommonMinimizer (ex1Cost τ) y) : y = ex1Minimizer := by
  have h0 : ex1Cost τ 0 y ≤ ex1Cost τ 0 ex1Minimizer :=
    hy.isMinOn 0 (Set.mem_univ ex1Minimizer)
  have hτ_le : ex1Cost τ τ y ≤ ex1Cost τ τ ex1Minimizer :=
    hy.isMinOn τ (Set.mem_univ ex1Minimizer)
  rw [ex1Cost_def, ex1Cost_def, ex1Data_lt hτ, inner_e0_eq, ex1Minimizer_def, inner_e0_eq] at h0
  rw [ex1Cost_def, ex1Cost_def, ex1Data_ge le_rfl, inner_e1_eq, ex1Minimizer_def,
    inner_e1_eq] at hτ_le
  have hmin0 : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl
  have hmin1 : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) 1 = 1 := rfl
  rw [hmin0] at h0
  rw [hmin1] at hτ_le
  have hy0 : y 0 = 1 := by nlinarith [sq_nonneg (1 - y 0)]
  have hy1 : y 1 = 1 := by nlinarith [sq_nonneg (1 - y 1)]
  ext i
  fin_cases i
  · simpa [ex1Minimizer_def] using hy0
  · simpa [ex1Minimizer_def] using hy1

/-- Arbitrarily delayed convergence onset (`\label{example:1}`): for any `τ : ℕ` and any High-Order
Tuner trajectory `(x, y, z)` on `ex1Grad τ` initialized at `y 0 = 0, z 0 = 0` with
`normP = fun _ ↦ 2`, the second coordinate satisfies `y t 1 = 0` and `z t 1 = 0` for all `t ≤ τ`,
and at the switch step `t = τ`, `x τ 1 = 0` and `ex1Cost τ τ (x τ) = 1`. -/
theorem ex1_delay_at_switch (τ : ℕ) {γ μ β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hht : IsHighOrderTuner (ex1Grad τ) γ μ β (fun _ ↦ 2) x y z)
    (hy0 : y 0 = 0) (hz0 : z 0 = 0) :
    (∀ t : ℕ, t ≤ τ → y t 1 = 0 ∧ z t 1 = 0) ∧
      x τ 1 = 0 ∧ ex1Cost τ τ (x τ) = 1 := by
  have hle : ∀ t : ℕ, t ≤ τ → y t 1 = 0 ∧ z t 1 = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [hy0, hz0]
    | succ t ih =>
      intro ht
      obtain ⟨hyt, hzt⟩ := ih (Nat.le_of_succ_le ht)
      have hlt : t < τ := Nat.lt_of_succ_le ht
      have hxt : x t 1 = 0 := by
        rw [hht.x_eq t]
        simp [hyt, hzt]
      have hgt : ex1Grad τ t (x t) 1 = 0 := by
        rw [ex1Grad_def, ex1Data_lt hlt]
        simp
      refine ⟨?_, ?_⟩
      · rw [hht.y_succ t]
        simp [hxt, hgt]
      · rw [hht.z_succ t]
        simp [hzt, hgt]
  obtain ⟨hyτ, hzτ⟩ := hle τ le_rfl
  have hxτ : x τ 1 = 0 := by
    rw [hht.x_eq τ]
    simp [hyτ, hzτ]
  have hcost : ex1Cost τ τ (x τ) = 1 := by
    rw [ex1Cost_def, ex1Data_ge le_rfl, inner_e1_eq, hxτ]
    norm_num
  exact ⟨hle, hxτ, hcost⟩

/-- Asymptotic suboptimality convergence `ex1Cost τ t (x t) - ex1Cost τ t ex1Minimizer → 0` for
`ex1Cost τ` under the step-size schedule `γ = 5 / 4`, `μ = 1`, `β = 4 / 5`, and `normP = 2`. -/
theorem ex1_cor1_convergent (τ : ℕ) {x y z : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hht : IsHighOrderTuner (ex1Grad τ) (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5)
      (fun _ ↦ 2) x y z) :
    Filter.Tendsto (fun t ↦ ex1Cost τ t (x t) - ex1Cost τ t ex1Minimizer)
      Filter.atTop (𝓝 0) := by
  have hN : IsSmoothnessUpperBound (fun _ : ℕ ↦ (2 : ℝ)) (fun _ ↦ 2) := by
    rw [isSmoothnessUpperBound_iff]
    exact ⟨fun _ ↦ le_rfl, ⟨2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  exact (cor1_convergent (ex1_isSmoothConvexBounded τ) (ex1_hasCommonMinimizer τ)
    hN (fun _ ↦ zero_lt_two) hht (by norm_num : (5 / 4 : ℝ) < 3 / 2)
    (fun _ ↦ ⟨by norm_num, le_rfl⟩) (fun _ ↦ rfl)
    (fun _ ↦ by norm_num)).2.2.2.2.2.2.2.2.2.2

end Example1

/-! ### Appendix B experimental log-cosh potential and Figure 2 schedule -/

section LogCoshPotential

/-- Experimental log-cosh objective function
`f_t(x) = log (a_t exp(-b_t (x - c_t)) + a_t exp(b_t (x - c_t)))` (`\eqref{eq:cost}`). -/
def logCoshCost (a b c : ℕ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  Real.log (a t * Real.exp (-b t * (x - c t)) + a t * Real.exp (b t * (x - c t)))

/-- Defining formula for `Optimization.HighOrderTuner.logCoshCost`. -/
theorem logCoshCost_def (a b c : ℕ → ℝ) (t : ℕ) (x : ℝ) :
    logCoshCost a b c t x =
      Real.log (a t * Real.exp (-b t * (x - c t)) + a t * Real.exp (b t * (x - c t))) := rfl

/-- First derivative `∇ f_t(x) = b_t (exp(b_t (x - c_t)) - exp(-b_t (x - c_t))) /
(exp(-b_t (x - c_t)) + exp(b_t (x - c_t)))` of `logCoshCost a b c t` (`\eqref{eq:cost}`). -/
def logCoshGrad (b c : ℕ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  b t * ((Real.exp (b t * (x - c t)) - Real.exp (-b t * (x - c t))) /
    (Real.exp (-b t * (x - c t)) + Real.exp (b t * (x - c t))))

/-- Defining formula for `Optimization.HighOrderTuner.logCoshGrad`. -/
theorem logCoshGrad_def (b c : ℕ → ℝ) (t : ℕ) (x : ℝ) :
    logCoshGrad b c t x =
      b t * ((Real.exp (b t * (x - c t)) - Real.exp (-b t * (x - c t))) /
        (Real.exp (-b t * (x - c t)) + Real.exp (b t * (x - c t)))) := rfl

private lemma hasDerivAt_exp_pos_arg (b c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (b * (y - c))) (Real.exp (b * (x - c)) * b) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ b * (y - c)) b x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul b
  exact hlin.exp

private lemma hasDerivAt_exp_neg_arg (b c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-b * (y - c))) (Real.exp (-b * (x - c)) * (-b)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -b * (y - c)) (-b) x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul (-b)
  exact hlin.exp

private lemma hasFDerivAt_innerSL_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ}
    (h : HasDerivAt f f' x) : HasFDerivAt f (innerSL ℝ f') x := by
  refine h.hasFDerivAt.congr_fderiv ?_
  ext
  simp [mul_comm]

/-- First derivative `HasDerivAt (logCoshCost a b c t) (logCoshGrad b c t x) x` when `0 < a t`. -/
theorem logCoshCost_hasDerivAt {a b c : ℕ → ℝ} {t : ℕ} (ha : 0 < a t) (x : ℝ) :
    HasDerivAt (logCoshCost a b c t) (logCoshGrad b c t x) x := by
  set em : ℝ := Real.exp (-b t * (x - c t))
  set ep : ℝ := Real.exp (b t * (x - c t))
  have hm : HasDerivAt (fun y : ℝ ↦ a t * Real.exp (-b t * (y - c t)))
      (a t * (em * (-b t))) x := (hasDerivAt_exp_neg_arg (b t) (c t) x).const_mul (a t)
  have hp : HasDerivAt (fun y : ℝ ↦ a t * Real.exp (b t * (y - c t)))
      (a t * (ep * b t)) x := (hasDerivAt_exp_pos_arg (b t) (c t) x).const_mul (a t)
  have hsum : HasDerivAt
      (fun y : ℝ ↦ a t * Real.exp (-b t * (y - c t)) + a t * Real.exp (b t * (y - c t)))
      (a t * (em * (-b t)) + a t * (ep * b t)) x := hm.add hp
  have harg_pos : 0 < a t * em + a t * ep :=
    add_pos (mul_pos ha (Real.exp_pos _)) (mul_pos ha (Real.exp_pos _))
  have hlog := hsum.log harg_pos.ne'
  refine hlog.congr_deriv ?_
  rw [logCoshGrad_def]
  change (a t * (em * (-b t)) + a t * (ep * b t)) / (a t * em + a t * ep) =
    b t * ((ep - em) / (em + ep))
  have ha0 : a t ≠ 0 := ha.ne'
  have hden0 : em + ep ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp
  ring

/-- Second derivative `HasDerivAt (logCoshGrad b c t)` (`\label{app:exp}`):
`4 * b t ^ 2 / (Real.exp (-b t * (x - c t)) + Real.exp (b t * (x - c t))) ^ 2`. -/
theorem logCoshGrad_hasDerivAt (b c : ℕ → ℝ) (t : ℕ) (x : ℝ) :
    HasDerivAt (logCoshGrad b c t)
      (4 * b t ^ 2 /
        (Real.exp (-b t * (x - c t)) + Real.exp (b t * (x - c t))) ^ 2) x := by
  set em : ℝ := Real.exp (-b t * (x - c t))
  set ep : ℝ := Real.exp (b t * (x - c t))
  have hp := hasDerivAt_exp_pos_arg (b t) (c t) x
  have hm := hasDerivAt_exp_neg_arg (b t) (c t) x
  have hnum : HasDerivAt (fun y : ℝ ↦ Real.exp (b t * (y - c t)) - Real.exp (-b t * (y - c t)))
      (ep * b t - em * (-b t)) x := hp.sub hm
  have hden : HasDerivAt (fun y : ℝ ↦ Real.exp (-b t * (y - c t)) + Real.exp (b t * (y - c t)))
      (em * (-b t) + ep * b t) x := hm.add hp
  have hden0 : em + ep ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hdiv := (hnum.div hden hden0).const_mul (b t)
  refine hdiv.congr_deriv ?_
  change b t * (((ep * b t - em * (-b t)) * (em + ep) -
    (ep - em) * (em * (-b t) + ep * b t)) / (em + ep) ^ 2) =
    4 * b t ^ 2 / (em + ep) ^ 2
  have hexp_prod : ep * em = 1 := by
    dsimp only [ep, em]
    rw [← Real.exp_add]
    simp
  have hid : b t * (((ep * b t - em * (-b t)) * (em + ep) -
      (ep - em) * (em * (-b t) + ep * b t)) / (em + ep) ^ 2) =
      4 * b t ^ 2 * (ep * em) / (em + ep) ^ 2 := by
    field_simp
    ring
  rw [hid, hexp_prod, mul_one]

/-- Global convexity of `logCoshCost a b c t` on `ℝ` whenever `0 < a t`. -/
theorem logCoshCost_convexOn {a b c : ℕ → ℝ} {t : ℕ} (ha : 0 < a t) :
    ConvexOn ℝ Set.univ (logCoshCost a b c t) := by
  have hf_cont : ContinuousOn (logCoshCost a b c t) Set.univ :=
    (continuous_iff_continuousAt.2 fun x ↦ (logCoshCost_hasDerivAt ha x).continuousAt).continuousOn
  have hf_deriv : ∀ x ∈ interior (Set.univ : Set ℝ),
      HasDerivWithinAt (logCoshCost a b c t) (logCoshGrad b c t x) (interior Set.univ) x :=
    fun x _ ↦ (logCoshCost_hasDerivAt (b := b) (c := c) ha x).hasDerivWithinAt
  have hg_deriv : ∀ x ∈ interior (Set.univ : Set ℝ),
      HasDerivWithinAt (logCoshGrad b c t)
        (4 * b t ^ 2 /
          (Real.exp (-b t * (x - c t)) + Real.exp (b t * (x - c t))) ^ 2)
        (interior Set.univ) x :=
    fun x _ ↦ (logCoshGrad_hasDerivAt b c t x).hasDerivWithinAt
  exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ hf_cont hf_deriv hg_deriv
    fun x _ ↦ by positivity

/-- Global `(b t ^ 2)`-smoothness (`HasLipschitzGrad (b t ^ 2)`) of
`(logCoshCost a b c t, logCoshGrad b c t)` whenever `0 < a t` (`\label{app:exp}`). -/
theorem logCoshCost_hasLipschitzGrad {a b c : ℕ → ℝ} {t : ℕ} (ha : 0 < a t) :
    TauCeti.HasLipschitzGrad (b t ^ 2) (logCoshCost a b c t) (logCoshGrad b c t) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨sq_nonneg _, fun x ↦ hasFDerivAt_innerSL_of_hasDerivAt
      (logCoshCost_hasDerivAt (b := b) (c := c) ha x), fun x y ↦ ?_⟩
  have hderiv : ∀ z ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (logCoshGrad b c t)
        (4 * b t ^ 2 /
          (Real.exp (-b t * (z - c t)) + Real.exp (b t * (z - c t))) ^ 2)
        Set.univ z :=
    fun z _ ↦ (logCoshGrad_hasDerivAt b c t z).hasDerivWithinAt
  have hbound : ∀ z ∈ (Set.univ : Set ℝ),
      ‖4 * b t ^ 2 /
        (Real.exp (-b t * (z - c t)) + Real.exp (b t * (z - c t))) ^ 2‖ ≤ b t ^ 2 := by
    intro z _
    set em : ℝ := Real.exp (-b t * (z - c t))
    set ep : ℝ := Real.exp (b t * (z - c t))
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_prod : ep * em = 1 := by
      dsimp only [ep, em]
      rw [← Real.exp_add]
      simp
    have hden_ge : 4 ≤ (em + ep) ^ 2 := by
      have hid : (em + ep) ^ 2 = (em - ep) ^ 2 + 4 * (ep * em) := by ring
      rw [hid, hexp_prod, mul_one]
      linarith [sq_nonneg (em - ep)]
    have hden_pos : 0 < (em + ep) ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg (b t)]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.mem_univ x) (Set.mem_univ y)

/-- Global minimality of `c t` for `logCoshCost a b c t` whenever `0 < a t`. -/
theorem logCoshCost_isMinOn {a b c : ℕ → ℝ} {t : ℕ} (ha : 0 < a t) :
    IsMinOn (logCoshCost a b c t) Set.univ (c t) := by
  rw [isMinOn_iff]
  intro x _
  have hconv := logCoshCost_convexOn (b := b) (c := c) ha
  have hd : ∀ z : ℝ, HasFDerivAt (logCoshCost a b c t) (innerSL ℝ (logCoshGrad b c t z)) z :=
    fun z ↦ hasFDerivAt_innerSL_of_hasDerivAt (logCoshCost_hasDerivAt (b := b) (c := c) ha z)
  have hfocc := convexOn_first_order_condition hconv hd (c t) x
  have hgrad0 : logCoshGrad b c t (c t) = 0 := by
    rw [logCoshGrad_def]
    simp
  rw [hgrad0, inner_zero_left, add_zero] at hfocc
  exact hfocc

/-- Concrete experimental schedule (`\label{app:exp}`) with `a t = 5`,
`b t = if t < 50 then 7 else 21`, `c t = 0`, `L t = b t ^ 2`, and
`normP t = if t < 50 then 49 else 441`: `IsSmoothConvexBounded`, `HasCommonMinimizer ... 0`, and
`IsSmoothnessUpperBound` hold, `cor1_bounded` yields uniform signal boundedness at
`(γ, μ, β) = (3 / 2, 1, 2 / 3)`, and `cor1_convergent` yields asymptotic suboptimality convergence
at `(γ, μ, β) = (5 / 4, 1, 4 / 5)`. -/
theorem appExp_fig2_witness :
    let a : ℕ → ℝ := fun _ ↦ 5
    let b : ℕ → ℝ := fun t ↦ if t < 50 then 7 else 21
    let c : ℕ → ℝ := fun _ ↦ 0
    let L : ℕ → ℝ := fun t ↦ b t ^ 2
    let normP : ℕ → ℝ := fun t ↦ if t < 50 then 49 else 441
    let f : ℕ → ℝ → ℝ := logCoshCost a b c
    let g : ℕ → ℝ → ℝ := logCoshGrad b c
    IsSmoothConvexBounded f g L ∧
      HasCommonMinimizer f 0 ∧
      IsSmoothnessUpperBound L normP ∧
      (∀ x y z : ℕ → ℝ,
        IsHighOrderTuner g (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP x y z →
        BddAbove (Set.range (lyapV 0 y z)) ∧
          BddAbove (Set.range fun t ↦ ‖z t - 0‖) ∧
          BddAbove (Set.range fun t ↦ ‖z t‖) ∧
          BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
          BddAbove (Set.range fun t ↦ ‖y t‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t - 0‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t‖) ∧
          BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
          BddAbove (Set.range fun t ↦ f t (x t) - f t 0) ∧
          (BddAbove (Set.range fun t ↦ |f t 0|) →
            BddAbove (Set.range fun t ↦ |f t (x t)|))) ∧
      (∀ x y z : ℕ → ℝ,
        IsHighOrderTuner g (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP x y z →
        Filter.Tendsto (fun t ↦ f t (x t) - f t 0) Filter.atTop (𝓝 0)) := by
  intro a b c L normP f g
  have ha : ∀ t : ℕ, 0 < a t := fun _ ↦ by norm_num
  have hL_le : ∀ t : ℕ, L t ≤ 441 := fun t ↦ by
    dsimp only [L, b]
    split_ifs <;> norm_num
  have hf : IsSmoothConvexBounded f g L := by
    rw [isSmoothConvexBounded_iff]
    refine ⟨fun t ↦ ⟨logCoshCost_convexOn (ha t), logCoshCost_hasLipschitzGrad (ha t)⟩,
      ⟨441, ?_⟩⟩
    rintro _ ⟨t, rfl⟩
    exact hL_le t
  have hmin : HasCommonMinimizer f 0 := by
    rw [hasCommonMinimizer_iff]
    intro t
    exact logCoshCost_isMinOn (b := b) (c := c) (ha t)
  have hN : IsSmoothnessUpperBound L normP := by
    rw [isSmoothnessUpperBound_iff]
    refine ⟨fun t ↦ ?_, ⟨441, ?_⟩⟩
    · dsimp only [L, b, normP]
      split_ifs <;> norm_num
    · rintro _ ⟨t, rfl⟩
      dsimp only [normP]
      split_ifs <;> norm_num
  have hNpos : ∀ t : ℕ, 0 < normP t := fun t ↦ by
    dsimp only [normP]
    split_ifs <;> norm_num
  refine ⟨hf, hmin, hN, fun x y z hht ↦ ?_, fun x y z hht ↦ ?_⟩
  · exact cor1_bounded hf hmin hN hNpos hht
      (fun _ ↦ ⟨by norm_num, le_rfl⟩) (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  · exact (cor1_convergent hf hmin hN hNpos hht (by norm_num : (5 / 4 : ℝ) < 3 / 2)
      (fun _ ↦ ⟨by norm_num, le_rfl⟩) (fun _ ↦ rfl)
      (fun _ ↦ by norm_num)).2.2.2.2.2.2.2.2.2.2

end LogCoshPotential

/-! ### Appendix B.1 and B.3 piecewise-constant time-varying log-cosh witnesses -/

section LogCoshTimeVaryingWitness

private lemma bddAbove_of_bddAbove_shift {φ : ℕ → ℝ} (T : ℕ)
    (h : BddAbove (Set.range fun s ↦ φ (s + T))) :
    BddAbove (Set.range φ) := by
  induction T generalizing φ with
  | zero => simpa using h
  | succ T ih =>
    have h1 : BddAbove (Set.range fun s ↦ (fun u ↦ φ (u + 1)) (s + T)) := by
      refine h.mono ?_
      rintro _ ⟨s, rfl⟩
      exact ⟨s, congrArg φ (Nat.add_assoc s T 1).symm⟩
    obtain ⟨M, hM⟩ := ih (φ := fun u ↦ φ (u + 1)) h1
    refine ⟨max (φ 0) M, ?_⟩
    rintro _ ⟨_ | t, rfl⟩
    · exact le_max_left _ _
    · exact (hM (Set.mem_range_self t)).trans (le_max_right _ _)

private lemma hasFiniteChanges_of_eq_above {α : Type*} (c : ℕ → α) (N : ℕ)
    (h : ∀ t ≥ N, c t = c N) : HasFiniteChanges c := by
  rw [hasFiniteChanges_iff]
  refine (Finset.range N).finite_toSet.subset fun t ht ↦ ?_
  by_contra hmem
  rw [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
  exact ht ((h (t + 1) (by omega)).trans (h t hmem).symm)

private lemma thm3_cor1_bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z xStar : ℕ → E}
    (hf : IsSmoothConvexBounded f g L)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hxStar : HasFiniteChanges xStar)
    (hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (xStar t))
    (hγ : ∀ t : ℕ, γ t ∈ Set.Icc (1 : ℝ) (3 / 2))
    (hμ : ∀ t : ℕ, μ t = 1) (hβ : ∀ t : ℕ, β t = 1 / γ t) :
    BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) ∧
      (BddAbove (Set.range fun t ↦ |f t (xStar t)|) →
        BddAbove (Set.range fun t ↦ |f t (x t)|)) := by
  obtain ⟨T, hT⟩ := hxStar.exists_eventually_const
  have hminT : HasCommonMinimizer (fun s ↦ f (s + T)) (xStar T) := by
    rw [hasCommonMinimizer_iff]
    intro s
    rw [← hT (s + T) (Nat.le_add_left T s)]
    exact hmin (s + T)
  obtain ⟨_, _, hz', _, hy', hxS', hx', hg', hfS', hfAbs'⟩ :=
    cor1_bounded (hf.shift T) hminT (hN.shift T) (fun s ↦ hNpos (s + T)) (hht.shift T)
      (fun s ↦ hγ (s + T)) (fun s ↦ hμ (s + T)) (fun s ↦ hβ (s + T))
  have hxS : BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) := by
    refine bddAbove_of_bddAbove_shift T ?_
    simpa [fun s ↦ hT (s + T) (Nat.le_add_left T s)] using hxS'
  have hfS : BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) := by
    refine bddAbove_of_bddAbove_shift T ?_
    simpa [fun s ↦ hT (s + T) (Nat.le_add_left T s)] using hfS'
  refine ⟨bddAbove_of_bddAbove_shift T hz', bddAbove_of_bddAbove_shift T hy',
    bddAbove_of_bddAbove_shift T hx', bddAbove_of_bddAbove_shift T hg', hxS, hfS, fun habs ↦ ?_⟩
  obtain ⟨M, hM⟩ := habs
  have habsT : BddAbove (Set.range fun s ↦ |f (s + T) (xStar T)|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨s, rfl⟩
    rw [← hT (s + T) (Nat.le_add_left T s)]
    exact hM (Set.mem_range_self (s + T))
  exact bddAbove_of_bddAbove_shift T (hfAbs' habsT)

private lemma logCosh_tv_schedule_witness (c : ℕ → ℝ) (T₀ : ℕ) (c₀ : ℝ)
    (hc : HasFiniteChanges c) (hT₀ : ∀ t ≥ T₀, c t = c₀) :
    let a : ℕ → ℝ := fun _ ↦ 5
    let b : ℕ → ℝ := fun _ ↦ 7
    let L : ℕ → ℝ := fun _ ↦ 49
    let normP : ℕ → ℝ := fun _ ↦ 49
    let f : ℕ → ℝ → ℝ := logCoshCost a b c
    let g : ℕ → ℝ → ℝ := logCoshGrad b c
    IsSmoothConvexBounded f g L ∧
      (∀ t : ℕ, IsMinOn (f t) Set.univ (c t)) ∧
      IsSmoothnessUpperBound L normP ∧
      (∀ x y z : ℕ → ℝ,
        IsHighOrderTuner g (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP x y z →
        BddAbove (Set.range fun t ↦ ‖z t‖) ∧
          BddAbove (Set.range fun t ↦ ‖y t‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t‖) ∧
          BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t - c t‖) ∧
          BddAbove (Set.range fun t ↦ f t (x t) - f t (c t)) ∧
          BddAbove (Set.range fun t ↦ |f t (x t)|) ∧
          (∀ t ≥ T₀, c t = c₀ ∧ lyapV c₀ y z (t + 1) ≤ lyapV c₀ y z t)) ∧
      (∀ x y z : ℕ → ℝ,
        IsHighOrderTuner g (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP x y z →
        BddAbove (Set.range fun t ↦ ‖z t‖) ∧
          BddAbove (Set.range fun t ↦ ‖y t‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t‖) ∧
          BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t - c t‖) ∧
          BddAbove (Set.range fun t ↦ f t (x t) - f t (c t)) ∧
          BddAbove (Set.range fun t ↦ |f t (x t)|) ∧
          (∀ t ≥ T₀, c t = c₀ ∧ lyapV c₀ y z (t + 1) ≤ lyapV c₀ y z t) ∧
          Filter.Tendsto (fun t ↦ f t (x t) - f t (c t)) Filter.atTop (𝓝 0)) := by
  intro a b L normP f g
  have ha : ∀ t : ℕ, 0 < a t := fun _ ↦ by norm_num
  have hsmooth : ∀ t : ℕ, TauCeti.HasLipschitzGrad (L t) (f t) (g t) := fun t ↦ by
    have hs := logCoshCost_hasLipschitzGrad (b := b) (c := c) (ha t)
    have hsq : b t ^ 2 = L t := by
      dsimp only [b, L]
      norm_num
    rwa [hsq] at hs
  have hf : IsSmoothConvexBounded f g L := by
    rw [isSmoothConvexBounded_iff]
    refine ⟨fun t ↦ ⟨logCoshCost_convexOn (ha t), hsmooth t⟩, ⟨49, ?_⟩⟩
    rintro _ ⟨_, rfl⟩
    exact le_rfl
  have hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (c t) :=
    fun t ↦ logCoshCost_isMinOn (b := b) (c := c) (ha t)
  have hN : IsSmoothnessUpperBound L normP := by
    rw [isSmoothnessUpperBound_iff]
    refine ⟨fun _ ↦ le_rfl, ⟨49, ?_⟩⟩
    rintro _ ⟨_, rfl⟩
    exact le_rfl
  have hNpos : ∀ t : ℕ, 0 < normP t := fun _ ↦ by norm_num
  have hc_abs : BddAbove (Set.range fun t ↦ |f t (c t)|) := by
    refine ⟨|Real.log 10|, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hval : f t (c t) = Real.log 10 := by
      dsimp only [f]
      rw [logCoshCost_def]
      dsimp only [a, b]
      norm_num
    dsimp only
    rw [hval]
  refine ⟨hf, hmin, hN, fun x y z hht ↦ ?_, fun x y z hht ↦ ?_⟩
  · obtain ⟨hz, hy, hx, hg, hxS, hfS, hfAbs⟩ :=
      thm3_cor1_bounded hf hN hNpos hht hc hmin
        (fun _ ↦ ⟨by norm_num, le_rfl⟩) (fun _ ↦ rfl) (fun _ ↦ by norm_num)
    have htail : ∀ t ≥ T₀, c t = c₀ ∧ lyapV c₀ y z (t + 1) ≤ lyapV c₀ y z t := by
      intro t ht
      have hct : c t = c₀ := hT₀ t ht
      refine ⟨hct, ?_⟩
      have hmin_t : IsMinOn (f t) Set.univ c₀ := by
        rw [← hct]
        exact hmin t
      have hquad_t := cor1_quadCondCleared_bounded (γ := fun _ ↦ 3 / 2) (μ := fun _ ↦ 1)
        (β := fun _ ↦ 2 / 3) (t := t) ⟨by norm_num, le_rfl⟩ rfl (by norm_num)
      simpa only [lyapW_one_eq_lyapV] using
        thm2_lyap_succ_le_at (hf.convexOn t) (hf.hasLipschitzGrad t) hmin_t (hN.le t) (hNpos t)
          zero_le_one le_rfl zero_le_one hquad_t (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)
    exact ⟨hz, hy, hx, hg, hxS, hfS, hfAbs hc_abs, htail⟩
  · let ξ : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun s ↦ max (1 / 2) ((2 * (5 / 4 : ℝ) - 1) * ((5 / 4 : ℝ) - 1))
    let ε : ℝ := min (1 / 2) (1 - (2 * (5 / 4 : ℝ) - 1) * ((5 / 4 : ℝ) - 1))
    have hpt : ∀ t : ℕ, 0 < ε ∧ lam t ∈ Set.Icc (0 : ℝ) (1 - ε) ∧ ε ≤ ξ t ∧
        (1 : ℝ) ≤ (fun _ : ℕ ↦ (5 / 4 : ℝ)) t ∧
        thm2QuadCondCleared (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) ξ lam t :=
      fun t ↦ cor1_quadCondCleared_convergent (γ := fun _ ↦ 5 / 4) (μ := fun _ ↦ 1)
        (β := fun _ ↦ 4 / 5) (by norm_num : (5 / 4 : ℝ) < 3 / 2)
        ⟨by norm_num, le_rfl⟩ rfl (by norm_num)
    obtain ⟨hz, hy, hx, hg, hxS, hfS, hfAbs, _, htend⟩ :=
      thm3_thm2_convergent_cleared hf hN hNpos hht hc hmin (hpt 0).1 (fun t ↦ (hpt t).2.1)
        (fun t ↦ (hpt t).2.2.1) zero_lt_one (fun t ↦ (hpt t).2.2.2.1)
        (fun t ↦ (hpt t).2.2.2.2)
    have htail : ∀ t ≥ T₀, c t = c₀ ∧ lyapV c₀ y z (t + 1) ≤ lyapV c₀ y z t := by
      intro t ht
      have hct : c t = c₀ := hT₀ t ht
      refine ⟨hct, ?_⟩
      have hmin_t : IsMinOn (f t) Set.univ c₀ := by
        rw [← hct]
        exact hmin t
      simpa only [ξ, lyapW_one_eq_lyapV] using
        thm2_lyap_succ_le_at (hf.convexOn t) (hf.hasLipschitzGrad t) hmin_t (hN.le t) (hNpos t)
          (hpt t).2.1.1 ((hpt t).2.1.2.trans (sub_le_self 1 (hpt t).1.le))
          ((hpt 0).1.le.trans (hpt (t + 1)).2.2.1) (hpt t).2.2.2.2
          (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)
    exact ⟨hz, hy, hx, hg, hxS, hfS, hfAbs hc_abs, htail, htend⟩

/-- Concrete piecewise-constant experimental schedules (`\label{app:exp}`, §B.1 Figure 1 and
§B.3 Figure 3) with `a t = 5`, `b t = 7`, `L t = 49`, `normP t = 49`,
`fig1C t = if t < 50 then 0 else 5`, and
`fig3C t = if t < 50 then 0 else if t < 150 then 5 else if t < 300 then -4 else 0`: both
minimizer schedules satisfy `HasFiniteChanges`, all trajectories, gradients, suboptimality gaps,
and objective values remain uniformly bounded over all `t : ℕ` at `(γ, μ, β) = (3 / 2, 1, 2 / 3)`
and `(5 / 4, 1, 4 / 5)` with non-increasing `lyapV` after the final change (`t ≥ 50` and
`t ≥ 300`), and `(γ, μ, β) = (5 / 4, 1, 4 / 5)` achieves asymptotic suboptimality convergence
`Filter.Tendsto (fun t ↦ f t (x t) - f t (c t)) Filter.atTop (𝓝 0)` on both schedules,
witnessed explicitly on constructive trajectories `(htX, htY, htZ)`. -/
theorem appExp_fig1_fig3_witness :
    let a : ℕ → ℝ := fun _ ↦ 5
    let b : ℕ → ℝ := fun _ ↦ 7
    let L : ℕ → ℝ := fun _ ↦ 49
    let normP : ℕ → ℝ := fun _ ↦ 49
    let fig1C : ℕ → ℝ := fun t ↦ if t < 50 then 0 else 5
    let fig3C : ℕ → ℝ := fun t ↦
      if t < 50 then 0 else if t < 150 then 5 else if t < 300 then -4 else 0
    let f1 : ℕ → ℝ → ℝ := logCoshCost a b fig1C
    let g1 : ℕ → ℝ → ℝ := logCoshGrad b fig1C
    let f3 : ℕ → ℝ → ℝ := logCoshCost a b fig3C
    let g3 : ℕ → ℝ → ℝ := logCoshGrad b fig3C
    HasFiniteChanges fig1C ∧
      HasFiniteChanges fig3C ∧
      IsSmoothConvexBounded f1 g1 L ∧
      (∀ t : ℕ, IsMinOn (f1 t) Set.univ (fig1C t)) ∧
      IsSmoothConvexBounded f3 g3 L ∧
      (∀ t : ℕ, IsMinOn (f3 t) Set.univ (fig3C t)) ∧
      IsSmoothnessUpperBound L normP ∧
      (∀ x y z : ℕ → ℝ,
        IsHighOrderTuner g1 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP x y z →
        BddAbove (Set.range fun t ↦ ‖z t‖) ∧
          BddAbove (Set.range fun t ↦ ‖y t‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t‖) ∧
          BddAbove (Set.range fun t ↦ ‖g1 t (x t)‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t - fig1C t‖) ∧
          BddAbove (Set.range fun t ↦ f1 t (x t) - f1 t (fig1C t)) ∧
          BddAbove (Set.range fun t ↦ |f1 t (x t)|) ∧
          (∀ t ≥ 50, fig1C t = 5 ∧ lyapV 5 y z (t + 1) ≤ lyapV 5 y z t)) ∧
      (∀ x y z : ℕ → ℝ,
        IsHighOrderTuner g1 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP x y z →
        BddAbove (Set.range fun t ↦ ‖z t‖) ∧
          BddAbove (Set.range fun t ↦ ‖y t‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t‖) ∧
          BddAbove (Set.range fun t ↦ ‖g1 t (x t)‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t - fig1C t‖) ∧
          BddAbove (Set.range fun t ↦ f1 t (x t) - f1 t (fig1C t)) ∧
          BddAbove (Set.range fun t ↦ |f1 t (x t)|) ∧
          (∀ t ≥ 50, fig1C t = 5 ∧ lyapV 5 y z (t + 1) ≤ lyapV 5 y z t) ∧
          Filter.Tendsto (fun t ↦ f1 t (x t) - f1 t (fig1C t)) Filter.atTop (𝓝 0)) ∧
      (∀ x y z : ℕ → ℝ,
        IsHighOrderTuner g3 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP x y z →
        BddAbove (Set.range fun t ↦ ‖z t‖) ∧
          BddAbove (Set.range fun t ↦ ‖y t‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t‖) ∧
          BddAbove (Set.range fun t ↦ ‖g3 t (x t)‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t - fig3C t‖) ∧
          BddAbove (Set.range fun t ↦ f3 t (x t) - f3 t (fig3C t)) ∧
          BddAbove (Set.range fun t ↦ |f3 t (x t)|) ∧
          (∀ t ≥ 300, fig3C t = 0 ∧ lyapV 0 y z (t + 1) ≤ lyapV 0 y z t)) ∧
      (∀ x y z : ℕ → ℝ,
        IsHighOrderTuner g3 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP x y z →
        BddAbove (Set.range fun t ↦ ‖z t‖) ∧
          BddAbove (Set.range fun t ↦ ‖y t‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t‖) ∧
          BddAbove (Set.range fun t ↦ ‖g3 t (x t)‖) ∧
          BddAbove (Set.range fun t ↦ ‖x t - fig3C t‖) ∧
          BddAbove (Set.range fun t ↦ f3 t (x t) - f3 t (fig3C t)) ∧
          BddAbove (Set.range fun t ↦ |f3 t (x t)|) ∧
          (∀ t ≥ 300, fig3C t = 0 ∧ lyapV 0 y z (t + 1) ≤ lyapV 0 y z t) ∧
          Filter.Tendsto (fun t ↦ f3 t (x t) - f3 t (fig3C t)) Filter.atTop (𝓝 0)) ∧
      (∀ y₀ z₀ : ℝ,
        IsHighOrderTuner g1 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP
          (htX g1 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP y₀ z₀)
          (htY g1 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP y₀ z₀)
          (htZ g1 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP y₀ z₀) ∧
        IsHighOrderTuner g1 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP
          (htX g1 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP y₀ z₀)
          (htY g1 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP y₀ z₀)
          (htZ g1 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP y₀ z₀) ∧
        IsHighOrderTuner g3 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP
          (htX g3 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP y₀ z₀)
          (htY g3 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP y₀ z₀)
          (htZ g3 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP y₀ z₀) ∧
        IsHighOrderTuner g3 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP
          (htX g3 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP y₀ z₀)
          (htY g3 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP y₀ z₀)
          (htZ g3 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP y₀ z₀)) := by
  intro a b L normP fig1C fig3C f1 g1 f3 g3
  have hfig1_tail : ∀ t ≥ 50, fig1C t = 5 := fun t ht ↦ by
    dsimp only [fig1C]
    exact ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
  have hfig3_tail : ∀ t ≥ 300, fig3C t = 0 := fun t ht ↦ by
    dsimp only [fig3C]
    rw [ite_eq_right_iff.2 fun h ↦ absurd h (by omega),
      ite_eq_right_iff.2 fun h ↦ absurd h (by omega),
      ite_eq_right_iff.2 fun h ↦ absurd h (by omega)]
  have hfc1 : HasFiniteChanges fig1C :=
    hasFiniteChanges_of_eq_above fig1C 50 fun t ht ↦
      (hfig1_tail t ht).trans (hfig1_tail 50 le_rfl).symm
  have hfc3 : HasFiniteChanges fig3C :=
    hasFiniteChanges_of_eq_above fig3C 300 fun t ht ↦
      (hfig3_tail t ht).trans (hfig3_tail 300 le_rfl).symm
  obtain ⟨hf1, hmin1, hN, hb1, hc1⟩ := logCosh_tv_schedule_witness fig1C 50 5 hfc1 hfig1_tail
  obtain ⟨hf3, hmin3, _, hb3, hc3⟩ := logCosh_tv_schedule_witness fig3C 300 0 hfc3 hfig3_tail
  refine ⟨hfc1, hfc3, hf1, hmin1, hf3, hmin3, hN, hb1, hc1, hb3, hc3, fun y₀ z₀ ↦ ?_⟩
  exact ⟨isHighOrderTuner_ht g1 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP y₀ z₀,
    isHighOrderTuner_ht g1 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP y₀ z₀,
    isHighOrderTuner_ht g3 (fun _ ↦ 3 / 2) (fun _ ↦ 1) (fun _ ↦ 2 / 3) normP y₀ z₀,
    isHighOrderTuner_ht g3 (fun _ ↦ 5 / 4) (fun _ ↦ 1) (fun _ ↦ 4 / 5) normP y₀ z₀⟩

end LogCoshTimeVaryingWitness

/-! ### Non-degenerate 2D strongly convex time-varying witness for Proposition 2 -/

section StronglyConvexWitness

private lemma coord0_abs_le_norm (x : EuclideanSpace ℝ (Fin 2)) : |x 0| ≤ ‖x‖ := by
  have hsq : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linarith [sq_nonneg (x 1)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 hsq

private lemma hasFDerivAt_half_mul_norm_sq (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (s / 2) * ‖y‖ ^ 2)
      (innerSL ℝ (s • x)) x := by
  have hbase :=
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt x
  have hsmul := hbase.const_smul s
  convert hsmul.congr_fderiv ?_ using 1
  · ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · ext v
    simp

private lemma hasFDerivAt_coord0_comp {φ : ℝ → ℝ} {φ' : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : HasDerivAt φ φ' (x 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y 0))
      (innerSL ℝ (φ' • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))) x := by
  have hproj : HasFDerivAt
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hcomp := hφ.comp_hasFDerivAt x hproj
  refine hcomp.congr_fderiv ?_
  ext v
  simp [inner_e0_eq]

private lemma hasFDerivAt_half_norm_sq_add_logCosh (σ b : ℕ → ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (σ t / 2) * ‖y‖ ^ 2 + logCoshCost (fun _ ↦ 1) b (fun _ ↦ 0) t (y 0))
      (innerSL ℝ (σ t • x + logCoshGrad b (fun _ ↦ 0) t (x 0) • !₂[1, 0])) x := by
  have h1 := hasFDerivAt_half_mul_norm_sq (σ t) x
  have h2 := hasFDerivAt_coord0_comp
    (logCoshCost_hasDerivAt (a := fun _ ↦ 1) (b := b) (c := fun _ ↦ 0) (t := t)
      zero_lt_one (x 0))
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp

private lemma strongConvexOn_half_norm_sq_add_logCosh (σ b : ℕ → ℝ) (t : ℕ) :
    StrongConvexOn Set.univ (σ t)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (σ t / 2) * ‖y‖ ^ 2 + logCoshCost (fun _ ↦ 1) b (fun _ ↦ 0) t (y 0)) := by
  rw [strongConvexOn_iff_forall_add_inner_add_half_le
    (hasFDerivAt_half_norm_sq_add_logCosh σ b t)]
  intro x y
  have hq_eq : (σ t / 2) * ‖x‖ ^ 2 + ⟪σ t • x, y - x⟫_ℝ + (σ t / 2) * ‖y - x‖ ^ 2 =
      (σ t / 2) * ‖y‖ ^ 2 := by
    have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
    rw [hnorm, real_inner_smul_left]
    ring
  have hφ_conv := logCoshCost_convexOn (a := fun _ ↦ 1) (b := b) (c := fun _ ↦ 0)
    (t := t) zero_lt_one
  have hφ_fderiv : ∀ z : ℝ, HasFDerivAt
      (logCoshCost (fun _ ↦ 1) b (fun _ ↦ 0) t)
      (innerSL ℝ (logCoshGrad b (fun _ ↦ 0) t z)) z :=
    fun z ↦ hasFDerivAt_innerSL_of_hasDerivAt
      (logCoshCost_hasDerivAt (a := fun _ ↦ 1) (b := b) (c := fun _ ↦ 0) zero_lt_one z)
  have hfocc := convexOn_first_order_condition hφ_conv hφ_fderiv (x 0) (y 0)
  have hin_e0 : ⟪logCoshGrad b (fun _ ↦ 0) t (x 0) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)),
      y - x⟫_ℝ = logCoshGrad b (fun _ ↦ 0) t (x 0) * (y 0 - x 0) := by
    rw [real_inner_smul_left, inner_e0_eq]
    simp
  rw [inner_add_left, hin_e0]
  simp only [Real.inner_apply] at hfocc
  linarith

private lemma hasLipschitzGrad_half_norm_sq_add_logCosh (σ b : ℕ → ℝ) {t : ℕ}
    (hσ : 0 ≤ σ t) :
    TauCeti.HasLipschitzGrad (σ t + b t ^ 2)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (σ t / 2) * ‖y‖ ^ 2 + logCoshCost (fun _ ↦ 1) b (fun _ ↦ 0) t (y 0))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        σ t • y + logCoshGrad b (fun _ ↦ 0) t (y 0) • !₂[1, 0]) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨add_nonneg hσ (sq_nonneg _), hasFDerivAt_half_norm_sq_add_logCosh σ b t, fun x y ↦ ?_⟩
  have hφ_lip := (logCoshCost_hasLipschitzGrad (a := fun _ ↦ 1) (b := b) (c := fun _ ↦ 0)
    (t := t) zero_lt_one).lipschitz (x 0) (y 0)
  have hdiff : (σ t • x + logCoshGrad b (fun _ ↦ 0) t (x 0) • !₂[1, 0]) -
      (σ t • y + logCoshGrad b (fun _ ↦ 0) t (y 0) • !₂[1, 0]) =
      σ t • (x - y) +
        (logCoshGrad b (fun _ ↦ 0) t (x 0) - logCoshGrad b (fun _ ↦ 0) t (y 0)) •
          (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [smul_sub, sub_smul]
    abel
  have htri := (congrArg norm hdiff).le.trans (norm_add_le _ _)
  have h1 : ‖σ t • (x - y)‖ = σ t * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hσ]
  have h2 : ‖(logCoshGrad b (fun _ ↦ 0) t (x 0) - logCoshGrad b (fun _ ↦ 0) t (y 0)) •
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ b t ^ 2 * ‖x - y‖ := by
    rw [norm_smul, norm_e0_eq, mul_one]
    have hcoord : ‖x 0 - y 0‖ ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using coord0_abs_le_norm (x - y)
    exact hφ_lip.trans (mul_le_mul_of_nonneg_left hcoord (sq_nonneg _))
  linarith

/-- Non-degenerate 2-dimensional strongly convex time-varying intended-domain witness
(`\label{prop:2}`): on `EuclideanSpace ℝ (Fin 2)`, the non-quadratic objective
`f t x = ((1 + (t % 2 : ℕ) : ℝ) / 2) * ‖x‖ ^ 2 +`
`logCoshCost (fun _ ↦ 1) (fun s ↦ 1 + (s % 3 : ℕ)) (fun _ ↦ 0) t (x 0)`
satisfies `IsSmoothConvexBounded`, `StrongConvexOn Set.univ (σ t) (f t)` with
`σ t = 1 + (t % 2 : ℕ) ≥ 1`, `L t = σ t + (1 + (t % 3 : ℕ)) ^ 2 ≤ 11`, common minimizer `0`,
and `IsSmoothnessUpperBound L L`, and every High-Order Tuner trajectory `(x, y, z)` with
`(γ, μ, β, normP) = (1 / 2, 1, 1 / 2, L)` converges to `0`
(`Filter.Tendsto x Filter.atTop (𝓝 0)`), witnessed explicitly on constructive trajectories
`(htX, htY, htZ)`. -/
theorem prop2_euclidean2_witness :
    let σ : ℕ → ℝ := fun t ↦ 1 + ((t % 2 : ℕ) : ℝ)
    let b : ℕ → ℝ := fun s ↦ 1 + ((s % 3 : ℕ) : ℝ)
    let L : ℕ → ℝ := fun t ↦ σ t + b t ^ 2
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
      ((1 + (t % 2 : ℕ) : ℝ) / 2) * ‖x‖ ^ 2 +
        logCoshCost (fun _ ↦ 1) (fun s ↦ 1 + (s % 3 : ℕ)) (fun _ ↦ 0) t (x 0)
    let g : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦
      σ t • x + logCoshGrad b (fun _ ↦ 0) t (x 0) • !₂[1, 0]
    IsSmoothConvexBounded f g L ∧
      (∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t)) ∧
      (∀ t : ℕ, 1 ≤ σ t) ∧
      (∀ t : ℕ, L t ≤ 11) ∧
      HasCommonMinimizer f 0 ∧
      IsSmoothnessUpperBound L L ∧
      (∀ x y z : ℕ → EuclideanSpace ℝ (Fin 2),
        IsHighOrderTuner g (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 2) L x y z →
        Filter.Tendsto x Filter.atTop (𝓝 0)) ∧
      (∀ y₀ z₀ : EuclideanSpace ℝ (Fin 2),
        let x := htX g (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 2) L y₀ z₀
        let y := htY g (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 2) L y₀ z₀
        let z := htZ g (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 2) L y₀ z₀
        IsHighOrderTuner g (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 2) L x y z ∧
          Filter.Tendsto x Filter.atTop (𝓝 0)) := by
  intro σ b L f g
  have hσ_ge : ∀ t : ℕ, 1 ≤ σ t := fun t ↦ by
    have hmod : (0 : ℝ) ≤ ((t % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hσ_le : ∀ t : ℕ, σ t ≤ 2 := fun t ↦ by
    have hle : ((t % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt t (by norm_num))
    linarith
  have hb_nonneg : ∀ t : ℕ, 0 ≤ b t := fun t ↦ by dsimp only [b]; positivity
  have hb_le : ∀ t : ℕ, b t ≤ 3 := fun t ↦ by
    have hle : ((t % 3 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt t (by norm_num))
    linarith
  have hL_le : ∀ t : ℕ, L t ≤ 11 := fun t ↦ by
    have h2 : b t ^ 2 ≤ 9 := by nlinarith [hb_nonneg t, hb_le t]
    linarith [hσ_le t]
  have hL_pos : ∀ t : ℕ, 0 < L t := fun t ↦ by
    linarith [hσ_ge t, sq_nonneg (b t)]
  have hsc : ∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t) :=
    fun t ↦ strongConvexOn_half_norm_sq_add_logCosh σ b t
  have hsmooth : ∀ t : ℕ, TauCeti.HasLipschitzGrad (L t) (f t) (g t) :=
    fun t ↦ hasLipschitzGrad_half_norm_sq_add_logCosh σ b (zero_le_one.trans (hσ_ge t))
  have hf : IsSmoothConvexBounded f g L := by
    rw [isSmoothConvexBounded_iff]
    refine ⟨fun t ↦ ⟨strongConvexOn_zero.1 ((hsc t).mono (zero_le_one.trans (hσ_ge t))),
      hsmooth t⟩, ⟨11, ?_⟩⟩
    rintro _ ⟨t, rfl⟩
    exact hL_le t
  have hmin : HasCommonMinimizer f 0 := by
    rw [hasCommonMinimizer_iff]
    intro t
    rw [isMinOn_iff]
    intro x _
    have hq_nonneg : (σ t / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        (σ t / 2) * ‖x‖ ^ 2 := by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (div_nonneg (zero_le_one.trans (hσ_ge t)) zero_le_two) (sq_nonneg _)
    have hφ_min := (isMinOn_iff.1 (logCoshCost_isMinOn (a := fun _ ↦ 1) (b := b)
      (c := fun _ ↦ 0) (t := t) zero_lt_one)) (x 0) (Set.mem_univ _)
    dsimp only [f]
    simp only [PiLp.zero_apply]
    have hb_eq : (fun s : ℕ ↦ 1 + ((s % 3 : ℕ) : ℝ)) = b := rfl
    rw [hb_eq]
    change (σ t / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
        logCoshCost (fun _ ↦ 1) b (fun _ ↦ 0) t 0 ≤
      (σ t / 2) * ‖x‖ ^ 2 + logCoshCost (fun _ ↦ 1) b (fun _ ↦ 0) t (x 0)
    linarith
  have hN : IsSmoothnessUpperBound L L := by
    rw [isSmoothnessUpperBound_iff]
    refine ⟨fun _ ↦ le_rfl, ⟨11, ?_⟩⟩
    rintro _ ⟨t, rfl⟩
    exact hL_le t
  have hconv_traj : ∀ x y z : ℕ → EuclideanSpace ℝ (Fin 2),
      IsHighOrderTuner g (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 2) L x y z →
      Filter.Tendsto x Filter.atTop (𝓝 0) := by
    intro x y z hht
    exact (prop2 hf hsc zero_lt_one hσ_ge hmin hN hL_pos hht (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (fun _ ↦ ⟨le_rfl, by norm_num⟩)
      (fun _ ↦ ⟨by norm_num, le_rfl⟩) (fun _ ↦ by norm_num)
      (fun _ ↦ ⟨le_rfl, by norm_num⟩)).2.2.2.1
  refine ⟨hf, hsc, hσ_ge, hL_le, hmin, hN, hconv_traj, fun y₀ z₀ ↦ ?_⟩
  have hht := isHighOrderTuner_ht g (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 2) L y₀ z₀
  exact ⟨hht, hconv_traj _ _ _ hht⟩

end StronglyConvexWitness

end Papers.arxiv_2405_13765

end
