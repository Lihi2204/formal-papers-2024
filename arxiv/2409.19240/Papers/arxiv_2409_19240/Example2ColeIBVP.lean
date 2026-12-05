module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwassi Anani, Mensah Folly-Gbetoula, "Exact
   solution to a class of problems for the Burgers' equation on bounded intervals",
   arXiv:2409.19240, https://arxiv.org/abs/2409.19240, DOI:
   https://doi.org/10.1016/j.padiff.2024.100977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19240/README.md.
-/

public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2409_19240.Defs
public import Papers.arxiv_2409_19240.Example2ColeSeries

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Example 2 (Part 2): Termwise Differentiation, Positivity, and IBVP Verification (§3.2)

Formalizes termwise spatial and temporal differentiation of Cole's series, the homogeneous Robin
heat IBVP `(eq06)–(eq09)`, strict positivity via the $2$-periodic parabolic minimum principle on
`[0, 2] × [0, T]`, uniform series bounds, and the viscous Burgers IBVP `(eq01)–(eq04)` for
Cole's solution `(eq33)` (`Anani_Folly_elsarticle-template-num_R1.tex`, L450–473).

## Main declarations

* `Papers.arxiv_2409_19240.hasDerivAt_coleHeatNormalized_space`,
  `Papers.arxiv_2409_19240.hasDerivAt_deriv_coleHeatNormalized_space`,
  `Papers.arxiv_2409_19240.hasDerivAt_coleHeatNormalized_time_pos`: termwise derivatives.
* `Papers.arxiv_2409_19240.isHomRobinHeatIBVP_coleHeatSeries`: `(eq06)–(eq09)` verification.
* `Papers.arxiv_2409_19240.coleHeatNormalized_pos`,
  `Papers.arxiv_2409_19240.coleHeatSeries_pos_of_pos`: parabolic minimum principle positivity.
* `Papers.arxiv_2409_19240.coleBurgersSol_eq_coleHopfTransform`,
  `Papers.arxiv_2409_19240.isDirichletBurgersIBVP_coleBurgersSol`: `(eq01)–(eq04)` verification.
-/

noncomputable section

public section

namespace Papers.arxiv_2409_19240

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Termwise differentiation, heat equation, and parabolic minimum principle -/

private lemma hasDerivAt_lin_mul' (c x : ℝ) : HasDerivAt (fun z : ℝ ↦ c * z) c x := by
  simpa using (hasDerivAt_id x).const_mul c

private lemma exp_cole_le_one {a t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private lemma poly_cube_exp_le {m c : ℝ} (hm : 1 ≤ m) (hc : 0 < c) :
    m ^ 3 * Real.exp (-(m ^ 2 * c)) ≤ 2 / c ^ 2 := by
  have hpow : m ^ 3 ≤ m ^ 4 := by
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    have hm3 : 0 ≤ m ^ 3 := pow_nonneg (by linarith) 3
    nlinarith
  have hle : (m ^ 2 * c) ^ 2 / 2 ≤ Real.exp (m ^ 2 * c) := by
    have h1 := Real.sum_le_exp_of_nonneg (x := m ^ 2 * c) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h1
    linarith [show (0 : ℝ) ≤ 1 + m ^ 2 * c by positivity]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  have hm_ne : m ≠ 0 := by linarith
  calc m ^ 3 / Real.exp (m ^ 2 * c)
      ≤ m ^ 4 / Real.exp (m ^ 2 * c) := div_le_div_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ m ^ 4 / ((m ^ 2 * c) ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    _ = 2 / c ^ 2 := by field_simp [hm_ne, hc.ne']

private lemma hasDerivAt_cole_exp (a : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * r)))
      (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * s))) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ -(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * r))
      (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2)) s :=
    (hasDerivAt_lin_mul' _ s).neg
  exact (hlin.exp).congr_deriv (by ring)

private lemma cole_mode_space_bound {t : ℝ} (ht : 0 ≤ t) (a : ℝ) (k : ℕ) (f_trig : ℕ → ℝ → ℝ)
    (htrig : ∀ n y, |f_trig n y| ≤ 1) (m : ℕ) (x : ℝ) :
    |(Real.pi * ((m + 1 : ℕ) : ℝ) ^ k * coleCosCoeff a (m + 1) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) * f_trig m x)| ≤
      Real.pi * (((m + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (m + 1)|) := by
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), abs_of_pos (Real.exp_pos _)]
  have hexp := exp_cole_le_one (a := a) ht m
  have htr := htrig m x
  calc Real.pi * ((m + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (m + 1)| *
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) * |f_trig m x|
      ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (m + 1)| * 1 * 1 := by gcongr
    _ = Real.pi * (((m + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (m + 1)|) := by ring

private lemma cole_tsum_space_deriv_cos (a t x : ℝ) (k : ℕ) (hk : k + 1 ≤ 2) (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y))
      (-Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k + 1) * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) x := by
  set g : ℕ → ℝ → ℝ := fun n y ↦ ((n + 1 : ℕ) : ℝ) ^ k * coleCosCoeff a (n + 1) *
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  set g' : ℕ → ℝ → ℝ := fun n y ↦ -Real.pi * ((n + 1 : ℕ) : ℝ) ^ (k + 1) * coleCosCoeff a (n + 1) *
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  have hu := (summable_pow_mul_abs_coleCosCoeff a hk).mul_left Real.pi
  have hg : ∀ n y, HasDerivAt (g n) (g' n y) y := fun n y ↦
    (((Real.hasDerivAt_cos _).comp y (hasDerivAt_lin_mul' _ y)).const_mul _).congr_deriv
      (by dsimp [g, g']; rw [pow_succ]; ring)
  have hg' : ∀ n y, ‖g' n y‖ ≤
      Real.pi * (((n + 1 : ℕ) : ℝ) ^ (k + 1) * |coleCosCoeff a (n + 1)|) := fun n y ↦ by
    have hbd := cole_mode_space_bound ht a (k + 1)
      (fun m z ↦ Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z)) (fun _ _ ↦ Real.abs_sin_le_one _) n y
    simpa [g', Real.norm_eq_abs, abs_neg, mul_assoc] using hbd
  have hg0 : Summable (fun n ↦ g n 0) :=
    (summable_pow_mul_abs_coleCosCoeff a (Nat.le_of_succ_le hk)).of_norm_bounded fun n ↦ by
      change |g n 0| ≤ ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)|
      dsimp [g]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
        abs_of_pos (Real.exp_pos _), mul_zero, Real.cos_zero, abs_one, mul_one]
      exact mul_le_of_le_one_right (by positivity) (exp_cole_le_one ht n)
  refine (hasDerivAt_tsum hu hg hg' hg0 x).congr_deriv ?_
  dsimp [g']
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

private lemma cole_tsum_space_deriv_sin (a t x : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y))
      (Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) x := by
  set g : ℕ → ℝ → ℝ := fun n y ↦ ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  set g' : ℕ → ℝ → ℝ := fun n y ↦ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * coleCosCoeff a (n + 1) *
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  have hu := (summable_pow_mul_abs_coleCosCoeff a (k := 2) le_rfl).mul_left Real.pi
  have hg : ∀ n y, HasDerivAt (g n) (g' n y) y := fun n y ↦
    (((Real.hasDerivAt_sin _).comp y (hasDerivAt_lin_mul' _ y)).const_mul _).congr_deriv
      (by dsimp [g, g']; ring)
  have hg' : ∀ n y, ‖g' n y‖ ≤ Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 * |coleCosCoeff a (n + 1)|) :=
    fun n y ↦ by
      have hbd := cole_mode_space_bound ht a 2
        (fun m z ↦ Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * z)) (fun _ _ ↦ Real.abs_cos_le_one _) n y
      simpa [g', Real.norm_eq_abs, mul_assoc] using hbd
  have hg0 : Summable (fun n ↦ g n 0) :=
    (summable_pow_mul_abs_coleCosCoeff a (k := 1) (by omega)).of_norm_bounded fun n ↦ by
      change |g n 0| ≤ ((n + 1 : ℕ) : ℝ) ^ 1 * |coleCosCoeff a (n + 1)|
      dsimp [g]
      rw [mul_zero, Real.sin_zero, mul_zero, abs_zero]
      positivity
  refine (hasDerivAt_tsum hu hg hg' hg0 x).congr_deriv ?_
  dsimp [g']
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- First spatial `HasDerivAt` of `coleHeatNormalized a · t` for `t ≥ 0`. -/
theorem hasDerivAt_coleHeatNormalized_space {a x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ coleHeatNormalized a y t)
      (-Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) x := by
  have h0 := (cole_tsum_space_deriv_cos a t x 0 (by omega) ht).const_add (coleCosZero a)
  rw [show (fun y ↦ coleHeatNormalized a y t) = fun y ↦ coleCosZero a + ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 0 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) from funext fun y ↦ by
    simp [coleHeatNormalized_apply]]
  exact h0.congr_deriv (by simp only [zero_add, pow_one])

/-- First spatial derivative of `coleHeatNormalized a · t` for `t ≥ 0`. -/
theorem deriv_coleHeatNormalized_space {a x t : ℝ} (ht : 0 ≤ t) :
    deriv (fun y ↦ coleHeatNormalized a y t) x =
      -Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) :=
  (hasDerivAt_coleHeatNormalized_space ht).deriv

/-- Second spatial `HasDerivAt` of `coleHeatNormalized a · t` for `t ≥ 0`. -/
theorem hasDerivAt_deriv_coleHeatNormalized_space {a x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (deriv (fun y ↦ coleHeatNormalized a y t))
      (-(Real.pi ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) x := by
  have heq : deriv (fun y ↦ coleHeatNormalized a y t) =
      fun y ↦ -Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y) :=
    funext fun _ ↦ deriv_coleHeatNormalized_space ht
  rw [heq]
  refine ((cole_tsum_space_deriv_sin a t x ht).const_mul (-Real.pi)).congr_deriv ?_
  conv_lhs => rw [← tsum_mul_left, ← tsum_mul_left]
  conv_rhs => rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

private lemma cole_tsum_time_deriv {a c₀ t : ℝ} (ha : a ≠ 0) (hc₀ : 0 < c₀)
    (ht : c₀ / (Real.pi ^ 2 * a ^ 2) < t) (k : ℕ) (hk : k ≤ 1)
    (f_trig : ℕ → ℝ) (htrig : ∀ n, |f_trig n| ≤ 1) :
    HasDerivAt (fun s ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * s)) * f_trig n)
      (-(Real.pi ^ 2 * a ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k + 2) * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) * f_trig n) t := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  set t₀ : ℝ := c₀ / (Real.pi ^ 2 * a ^ 2)
  have ht₀ : 0 < t₀ := by positivity
  set f : ℕ → ℝ → ℝ := fun n s ↦ ((n + 1 : ℕ) : ℝ) ^ k * coleCosCoeff a (n + 1) *
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * s)) * f_trig n
  set f' : ℕ → ℝ → ℝ := fun n s ↦ -(Real.pi ^ 2 * a ^ 2) * ((n + 1 : ℕ) : ℝ) ^ (k + 2) *
    coleCosCoeff a (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * s)) *
    f_trig n
  have hu := (summable_pow_mul_abs_coleCosCoeff a (k := k) (by omega)).mul_left
    (Real.pi ^ 2 * a ^ 2 * (2 / c₀ ^ 2))
  have hf : ∀ n s, s ∈ Set.Ioi t₀ → HasDerivAt (f n) (f' n s) s := fun n s _ ↦
    (((hasDerivAt_cole_exp a n s).const_mul _).mul_const _).congr_deriv
      (by dsimp [f, f']; rw [pow_add]; ring)
  have hf' : ∀ n s, s ∈ Set.Ioi t₀ →
      ‖f' n s‖ ≤ (Real.pi ^ 2 * a ^ 2 * (2 / c₀ ^ 2)) *
        (((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)|) := fun n s hs ↦ by
    change |f' n s| ≤ _
    dsimp [f']
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ Real.pi ^ 2 * a ^ 2),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), abs_of_pos (Real.exp_pos _)]
    have hexp_s : Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * s)) ≤
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c₀)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff]
      have hp : 0 < Real.pi ^ 2 * a ^ 2 := by positivity
      have hca : c₀ ≤ Real.pi ^ 2 * a ^ 2 * s := by
        calc c₀ = (Real.pi ^ 2 * a ^ 2) * t₀ := by dsimp [t₀]; field_simp [hp.ne']
        _ ≤ Real.pi ^ 2 * a ^ 2 * s := mul_le_mul_of_nonneg_left (Set.mem_Ioi.mp hs).le hp.le
      calc ((n + 1 : ℕ) : ℝ) ^ 2 * c₀ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 * a ^ 2 * s) :=
          mul_le_mul_of_nonneg_left hca (sq_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * s := by ring
    have hpoly := poly_cube_exp_le (by exact_mod_cast Nat.succ_pos n : 1 ≤ ((n + 1 : ℕ) : ℝ)) hc₀
    have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpow : ((n + 1 : ℕ) : ℝ) ^ (k + 2) ≤ ((n + 1 : ℕ) : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ 3 := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by norm_num)) (by positivity)
    have htr := htrig n
    calc Real.pi ^ 2 * a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (k + 2) * |coleCosCoeff a (n + 1)| *
          Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * s)) * |f_trig n|
        ≤ Real.pi ^ 2 * a ^ 2 * (((n + 1 : ℕ) : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ 3) *
            |coleCosCoeff a (n + 1)| * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c₀)) * 1 := by gcongr
      _ = Real.pi ^ 2 * a ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 3 *
            Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c₀))) *
            (((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)|) := by ring
      _ ≤ (Real.pi ^ 2 * a ^ 2 * (2 / c₀ ^ 2)) *
            (((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)|) := by gcongr
  have hsum_t : Summable (fun n ↦ f n t) :=
    (summable_pow_mul_abs_coleCosCoeff a (k := k) (by omega)).of_norm_bounded fun n ↦ by
      change |f n t| ≤ ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)|
      dsimp [f]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
        abs_of_pos (Real.exp_pos _)]
      have hexp := exp_cole_le_one (a := a) (ht₀.trans ht).le n
      have htr := htrig n
      calc ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)| *
            Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) * |f_trig n|
          ≤ ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)| * 1 * 1 := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)| := by ring
  refine (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hf hf' ht hsum_t
    ht).congr_deriv ?_
  dsimp [f']
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- Time `HasDerivAt` of `coleHeatNormalized a x ·` for `t > 0` and `a ≠ 0`. -/
theorem hasDerivAt_coleHeatNormalized_time_pos {a x t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun s ↦ coleHeatNormalized a x s)
      (-(Real.pi ^ 2 * a ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) t := by
  set c₀ : ℝ := Real.pi ^ 2 * a ^ 2 * (t / 2)
  have hc₀ : 0 < c₀ := by have : 0 < a ^ 2 := sq_pos_of_ne_zero ha; positivity
  have ht' : c₀ / (Real.pi ^ 2 * a ^ 2) < t := by
    have hp : Real.pi ^ 2 * a ^ 2 ≠ 0 := by have : a ^ 2 ≠ 0 := pow_ne_zero 2 ha; positivity
    dsimp [c₀]; field_simp [hp]; linarith
  have h0 := (cole_tsum_time_deriv ha hc₀ ht' 0 (Nat.zero_le 1)
    (fun n ↦ Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x))
    (fun _ ↦ Real.abs_cos_le_one _)).const_add (coleCosZero a)
  rw [show (fun s ↦ coleHeatNormalized a x s) = fun s ↦ coleCosZero a + ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 0 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * s)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) from funext fun s ↦ by
    simp [coleHeatNormalized_apply]]
  exact h0.congr_deriv (by simp only [zero_add])

/-- `coleHeatSeries a u₀` solves `IsHomRobinHeatIBVP a 0 1 0 0 (Ioi 0)` with initial condition
`coleInitPotential a u₀` whenever `a ≠ 0`. -/
theorem isHomRobinHeatIBVP_coleHeatSeries {a : ℝ} (ha : a ≠ 0) (u₀ : ℝ) :
    IsHomRobinHeatIBVP a 0 1 0 0 (Set.Ioi 0) (coleInitPotential a u₀)
      (coleHeatSeries a u₀) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  refine isHomRobinHeatIBVP_iff.mpr (isReactionDiffusionIBVP_iff.mpr
    ⟨ha, zero_lt_one, by positivity, by positivity, ?_, ?_, fun x _ ↦
      coleHeatSeries_at_zero a u₀ x⟩)
  · intro x _ t ht
    have hdx := (hasDerivAt_coleHeatNormalized_space ht.le (a := a) (x := x)).const_mul u₀
    have heq_dx : deriv (fun y ↦ coleHeatSeries a u₀ y t) =
        fun y ↦ u₀ * deriv (fun z ↦ coleHeatNormalized a z t) y := funext fun y ↦ by
      rw [coleHeatSeries_def]
      exact ((hasDerivAt_coleHeatNormalized_space ht.le).const_mul u₀).deriv |>.trans
        (by rw [deriv_coleHeatNormalized_space ht.le])
    have hdxx : HasDerivAt (deriv (fun y ↦ coleHeatSeries a u₀ y t))
        (u₀ * (-(Real.pi ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * coleCosCoeff a (n + 1) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
            Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x))) x := by
      rw [heq_dx]; exact (hasDerivAt_deriv_coleHeatNormalized_space ht.le).const_mul u₀
    have hdt := (hasDerivAt_coleHeatNormalized_time_pos ha ht (x := x)).const_mul u₀
    refine ⟨hdx.differentiableAt, hdxx.differentiableAt, hdt.differentiableAt, ?_⟩
    rw [hdxx.deriv, coleHeatSeries_def]
    dsimp only
    rw [hdt.deriv]
    ring
  · intro t ht
    have ht0 : 0 ≤ t := ht.elim (fun h ↦ h ▸ le_rfl) fun h ↦ h.le
    have hcont : Continuous (fun y ↦ coleHeatSeries a u₀ y t) := by
      simp_rw [coleHeatSeries_def]
      exact continuous_const.mul (((coleHeatNormalized_continuous_strip a).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ t))).congr fun y ↦ by
        dsimp [Function.comp]; rw [max_eq_left ht0])
    have hd0 : HasDerivAt (fun y ↦ coleHeatSeries a u₀ y t) 0 0 := by
      rw [coleHeatSeries_def]
      simpa [mul_zero, Real.sin_zero] using
        (hasDerivAt_coleHeatNormalized_space ht0 (a := a) (x := 0)).const_mul u₀
    have hd1 : HasDerivAt (fun y ↦ coleHeatSeries a u₀ y t) 0 1 := by
      have hs0 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * 1)) = 0 := by
        simp only [mul_one, Real.sin_nat_mul_pi, mul_zero, tsum_zero]
      rw [coleHeatSeries_def]
      refine ((hasDerivAt_coleHeatNormalized_space ht0 (a := a) (x := 1)).const_mul u₀).congr_deriv
        (by rw [hs0]; ring)
    exact ⟨hcont.continuousOn, hd0.differentiableAt, hd1.differentiableAt,
      by rw [hd0.deriv]; ring, by rw [hd1.deriv]; ring⟩

private lemma periodic_mod_two_mem_Icc' (x : ℝ) : x - 2 * ↑⌊x / 2⌋ ∈ Set.Icc (0 : ℝ) 2 := by
  have h1 : 0 ≤ x / 2 - ⌊x / 2⌋ := Int.fract_nonneg (x / 2)
  have h2 : x / 2 - ⌊x / 2⌋ < 1 := Int.fract_lt_one (x / 2)
  constructor <;> linarith

/-- Strict positivity of `coleHeatNormalized a x t` for all `x : ℝ` and `t ≥ 0` via the
$2$-periodic parabolic minimum principle on `[0, 2] × [0, T]` applied to
`v_ε(x, t) = coleHeatNormalized a x t + ε t`. -/
theorem coleHeatNormalized_pos (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < coleHeatNormalized a x t := by
  have hper := coleHeatNormalized_periodic a
  rcases eq_or_ne a 0 with rfl | ha
  · have hex : coleHeatNormalized 0 x t = coleHeatNormalized 0 x 0 := by
      simp [coleHeatNormalized_apply]
    rw [hex, coleHeatNormalized_at_zero]; exact Real.exp_pos _
  have hmin0 : ∀ y : ℝ, Real.exp (-(1 / (a ^ 2 * Real.pi))) ≤ Real.exp (coleTheta a y) :=
    fun y ↦ by
      apply Real.exp_le_exp.mpr
      rw [coleTheta_apply, show -(1 / (a ^ 2 * Real.pi)) = (-2) / (2 * a ^ 2 * Real.pi) by
        field_simp [ha, Real.pi_ne_zero]]
      have hcos := Real.neg_one_le_cos (Real.pi * y)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  set m₀ : ℝ := Real.exp (-(1 / (a ^ 2 * Real.pi)))
  set T : ℝ := max t 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h_eps : ∀ ε : ℝ, 0 < ε → m₀ ≤ coleHeatNormalized a x t + ε * t := fun ε hε ↦ by
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc 0 T
    let Φ : ℝ × ℝ → ℝ := fun p ↦ coleHeatNormalized a p.1 (max p.2 0) + ε * p.2
    have hΦ_cont : Continuous Φ :=
      (coleHeatNormalized_continuous_strip a).add (continuous_const.mul continuous_snd)
    obtain ⟨⟨x₀, t₀⟩, hp_mem, hmin_p⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      (⟨(0, 0), ⟨⟨le_rfl, zero_le_two⟩, ⟨le_rfl, hT_pos.le⟩⟩⟩ : K.Nonempty) hΦ_cont.continuousOn
    have ⟨hx₀_mem, ht₀_mem⟩ := hp_mem
    have ht₀_eq : t₀ = 0 := by
      by_contra ht₀_ne
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm ht₀_ne)
      have hmin_x : IsLocalMin (fun y ↦ coleHeatNormalized a y t₀) x₀ := by
        have hloc : IsLocalMin (fun y ↦ Φ (y, t₀)) x₀ := by
          refine IsMinOn.isLocalMin (s := Set.Icc (-2 : ℝ) 4) (fun y _ ↦ ?_)
            (Icc_mem_nhds (by linarith [hx₀_mem.1]) (by linarith [hx₀_mem.2]))
          set q : ℝ := y - 2 * ↑⌊y / 2⌋
          have hper_y : coleHeatNormalized a q (max t₀ 0) = coleHeatNormalized a y (max t₀ 0) := by
            have hsub := (hper (max t₀ 0)).sub_int_mul_eq (n := ⌊y / 2⌋) (x := y)
            rwa [show (⌊y / 2⌋ : ℝ) * 2 = 2 * ↑⌊y / 2⌋ by ring] at hsub
          have hq_le := hmin_p (show (q, t₀) ∈ K from ⟨periodic_mod_two_mem_Icc' y, ht₀_mem⟩)
          change coleHeatNormalized a x₀ (max t₀ 0) + ε * t₀ ≤
            coleHeatNormalized a q (max t₀ 0) + ε * t₀ at hq_le
          change coleHeatNormalized a x₀ (max t₀ 0) + ε * t₀ ≤
            coleHeatNormalized a y (max t₀ 0) + ε * t₀
          linarith
        have hsub : (fun y ↦ coleHeatNormalized a y t₀) = fun y ↦ Φ (y, t₀) + (-ε * t₀) := by
          ext y; dsimp [Φ]; rw [max_eq_left ht₀_mem.1]; ring
        rw [hsub]; change ∀ᶠ y in 𝓝 x₀, Φ (x₀, t₀) + -ε * t₀ ≤ Φ (y, t₀) + -ε * t₀
        filter_upwards [hloc] with y hy; linarith
      have hxx_nonneg : 0 ≤ deriv (deriv (fun y ↦ coleHeatNormalized a y t₀)) x₀ :=
        ContDiff.second_deriv_nonneg_of_isLocalMin
          (Filter.Eventually.of_forall fun _ ↦
            (hasDerivAt_coleHeatNormalized_space ht₀_mem.1).differentiableAt)
          (hasDerivAt_deriv_coleHeatNormalized_space ht₀_mem.1).differentiableAt hmin_x
      have h_tderiv_nonpos : deriv (fun s ↦ coleHeatNormalized a x₀ s) t₀ + ε ≤ 0 := by
        have hdt' : HasDerivAt (fun s ↦ coleHeatNormalized a x₀ s + ε * s)
            (deriv (fun s ↦ coleHeatNormalized a x₀ s) t₀ + ε) t₀ :=
          ((hasDerivAt_coleHeatNormalized_time_pos ha ht₀_pos (x := x₀)).add
            ((hasDerivAt_id t₀).const_mul ε)).congr_deriv
            (by rw [(hasDerivAt_coleHeatNormalized_time_pos ha ht₀_pos).deriv]; ring)
        have h_lim : Tendsto (fun s ↦ ((coleHeatNormalized a x₀ s + ε * s) -
            (coleHeatNormalized a x₀ t₀ + ε * t₀)) / (s - t₀))
            (nhdsWithin t₀ (Set.Iio t₀))
            (nhds (deriv (fun s ↦ coleHeatNormalized a x₀ s) t₀ + ε)) :=
          ((hasDerivAt_iff_tendsto_slope.mp hdt').mono_left
            (nhdsWithin_mono t₀ fun _ hs ↦ (Set.mem_Iio.mp hs).ne)).congr fun _ ↦ by
            rw [slope_def_field]
        refine le_of_tendsto h_lim ?_
        filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
        have hle := hmin_p (show (x₀, s) ∈ K from ⟨hx₀_mem, hs.1.le, hs.2.le.trans ht₀_mem.2⟩)
        change coleHeatNormalized a x₀ (max t₀ 0) + ε * t₀ ≤
          coleHeatNormalized a x₀ (max s 0) + ε * s at hle
        rw [max_eq_left hs.1.le, max_eq_left ht₀_mem.1] at hle
        exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hs.2])
      have hpde : deriv (fun s ↦ coleHeatNormalized a x₀ s) t₀ =
          a ^ 2 * deriv (deriv (fun y ↦ coleHeatNormalized a y t₀)) x₀ := by
        rw [(hasDerivAt_coleHeatNormalized_time_pos ha ht₀_pos).deriv,
          (hasDerivAt_deriv_coleHeatNormalized_space ht₀_pos.le).deriv]; ring
      linarith [hpde ▸ mul_nonneg (sq_nonneg a) hxx_nonneg]
    have hper_x : coleHeatNormalized a (x - 2 * ↑⌊x / 2⌋) t = coleHeatNormalized a x t := by
      have hsub := (hper t).sub_int_mul_eq (n := ⌊x / 2⌋) (x := x)
      rwa [show (⌊x / 2⌋ : ℝ) * 2 = 2 * ↑⌊x / 2⌋ by ring] at hsub
    have hle_pt := hmin_p (show (x - 2 * ↑⌊x / 2⌋, t) ∈ K from
      ⟨periodic_mod_two_mem_Icc' x, ht, le_max_left _ _⟩)
    change coleHeatNormalized a x₀ (max t₀ 0) + ε * t₀ ≤
      coleHeatNormalized a (x - 2 * ↑⌊x / 2⌋) (max t 0) + ε * t at hle_pt
    rw [ht₀_eq, max_eq_right le_rfl, max_eq_left ht, mul_zero, add_zero, hper_x,
      coleHeatNormalized_at_zero] at hle_pt
    exact (hmin0 x₀).trans hle_pt
  have hle_m₀ : m₀ ≤ coleHeatNormalized a x t := by
    by_contra hlt; push Not at hlt
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [coleHeatNormalized_at_zero] at hlt; exact absurd (hmin0 x) (not_le_of_gt hlt)
    · have h1 := h_eps ((m₀ - coleHeatNormalized a x t) / (2 * t)) (by positivity)
      have h2 : (m₀ - coleHeatNormalized a x t) / (2 * t) * t =
          (m₀ - coleHeatNormalized a x t) / 2 := by field_simp [ht_pos.ne']
      linarith
  exact lt_of_lt_of_le (Real.exp_pos _) hle_m₀

/-- Strict positivity of `coleHeatSeries a u₀ x t` when `0 < u₀` and `0 ≤ t`. -/
theorem coleHeatSeries_pos_of_pos {a u₀ : ℝ} (hu₀ : 0 < u₀) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < coleHeatSeries a u₀ x t :=
  mul_pos hu₀ (coleHeatNormalized_pos a x ht)

/-- Nonvanishing of `coleHeatSeries a u₀ x t` when `u₀ ≠ 0` and `0 ≤ t`. -/
theorem coleHeatSeries_ne_zero {a u₀ : ℝ} (hu₀ : u₀ ≠ 0) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    coleHeatSeries a u₀ x t ≠ 0 :=
  mul_ne_zero hu₀ (coleHeatNormalized_pos a x ht).ne'

/-- `coleBurgersSol a x t` equals the Cole–Hopf transform `TauCeti.PDE.coleHopfTransform (a ^ 2)`
applied to `coleHeatSeries a u₀` for any `u₀ ≠ 0` and `t ≥ 0`. -/
theorem coleBurgersSol_eq_coleHopfTransform {a u₀ x : ℝ} (hu₀ : u₀ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.PDE.coleHopfTransform (a ^ 2) (coleHeatSeries a u₀) x t = coleBurgersSol a x t := by
  rw [TauCeti.PDE.coleHopfTransform_apply, coleHeatSeries_apply, coleBurgersSol_apply]
  have hd : deriv (fun y ↦ coleHeatSeries a u₀ y t) x =
      u₀ * deriv (fun y ↦ coleHeatNormalized a y t) x := by
    rw [coleHeatSeries_def]
    exact ((hasDerivAt_coleHeatNormalized_space ht).const_mul u₀).deriv |>.trans
      (by rw [deriv_coleHeatNormalized_space ht])
  rw [hd, deriv_coleHeatNormalized_space ht]
  have hnorm_pos : coleHeatNormalized a x t ≠ 0 := (coleHeatNormalized_pos a x ht).ne'
  set S := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)
  field_simp [hu₀, hnorm_pos]

private lemma coleHeatSeries_one (a : ℝ) : coleHeatSeries a 1 = coleHeatNormalized a := by
  ext x t; simp [coleHeatSeries_apply]

private lemma hasDerivAt_space_coleHeatNormalized_time_pos {a x t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun y ↦ deriv (fun s ↦ coleHeatNormalized a y s) t)
      (Real.pi ^ 3 * a ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) x := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have heq : (fun y ↦ deriv (fun s ↦ coleHeatNormalized a y s) t) =
      fun y ↦ -(Real.pi ^ 2 * a ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y) :=
    funext fun _ ↦ (hasDerivAt_coleHeatNormalized_time_pos ha ht).deriv
  rw [heq]
  set c : ℝ := Real.pi ^ 2 * a ^ 2 * t
  have hc : 0 < c := by positivity
  set g : ℕ → ℝ → ℝ := fun n y ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * coleCosCoeff a (n + 1) *
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c)) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  set g' : ℕ → ℝ → ℝ := fun n y ↦ -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 3 * coleCosCoeff a (n + 1) *
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c)) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)
  have hu := (summable_pow_mul_abs_coleCosCoeff a (k := 0) (Nat.zero_le 2)).mul_left
    (Real.pi * (2 / c ^ 2))
  have hg : ∀ n y, HasDerivAt (g n) (g' n y) y := fun n y ↦
    (((Real.hasDerivAt_cos _).comp y (hasDerivAt_lin_mul' _ y)).const_mul _).congr_deriv
      (by dsimp [g, g']; ring)
  have hg' : ∀ n y, ‖g' n y‖ ≤
      (Real.pi * (2 / c ^ 2)) * (((n + 1 : ℕ) : ℝ) ^ 0 * |coleCosCoeff a (n + 1)|) := fun n y ↦ by
    change |g' n y| ≤ _
    dsimp [g']
    rw [pow_zero, one_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos Real.pi_pos, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    have hexp := poly_cube_exp_le (by exact_mod_cast Nat.succ_pos n : 1 ≤ ((n + 1 : ℕ) : ℝ)) hc
    have hsin := Real.abs_sin_le_one (((n + 1 : ℕ) : ℝ) * Real.pi * y)
    calc Real.pi * ((n + 1 : ℕ) : ℝ) ^ 3 * |coleCosCoeff a (n + 1)| *
          Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c)) * |Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)|
        = Real.pi * (((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * c))) *
            |coleCosCoeff a (n + 1)| * |Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)| := by ring
      _ ≤ Real.pi * (2 / c ^ 2) * |coleCosCoeff a (n + 1)| * 1 := by gcongr
      _ = Real.pi * (2 / c ^ 2) * |coleCosCoeff a (n + 1)| := by ring
  have hg0 : Summable (fun n ↦ g n 0) :=
    (summable_pow_mul_abs_coleCosCoeff a (k := 2) le_rfl).of_norm_bounded fun n ↦ by
      change |g n 0| ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * |coleCosCoeff a (n + 1)|
      dsimp [g]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _),
        mul_zero, Real.cos_zero, abs_one, mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have heq' : (fun y ↦ -(Real.pi ^ 2 * a ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      coleCosCoeff a (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)) =
      fun y ↦ -(Real.pi ^ 2 * a ^ 2) * ∑' n : ℕ, g n y := funext fun y ↦ by
    congr 1; exact tsum_congr fun n ↦ by dsimp [g, c]; ring_nf
  rw [heq']
  have hts := ((hasDerivAt_tsum hu hg hg' hg0 x).const_mul (-(Real.pi ^ 2 * a ^ 2)))
  refine hts.congr_deriv ?_
  dsimp [g', c]
  rw [show (∑' n : ℕ, -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 3 * coleCosCoeff a (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 * a ^ 2 * t))) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) = -Real.pi * ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 3 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) from by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring_nf]
  ring

private lemma differentiableAt_second_deriv_coleHeatNormalized_space {a x t : ℝ} (ha : a ≠ 0)
    (ht : 0 < t) :
    DifferentiableAt ℝ (deriv (deriv (fun y ↦ coleHeatNormalized a y t))) x := by
  have htsum := (hasDerivAt_space_coleHeatNormalized_time_pos ha ht (x := x)).differentiableAt
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have heq : deriv (deriv (fun y ↦ coleHeatNormalized a y t)) =
      fun y ↦ (1 / a ^ 2) * deriv (fun s ↦ coleHeatNormalized a y s) t := funext fun y ↦ by
    rw [(hasDerivAt_deriv_coleHeatNormalized_space ht.le).deriv,
      (hasDerivAt_coleHeatNormalized_time_pos ha ht).deriv]
    set S := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * coleCosCoeff a (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y)
    field_simp [ha2]
  rw [heq]; exact htsum.const_mul (1 / a ^ 2)

private lemma hasDerivAt_deriv_space_time {a x t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ coleHeatNormalized a y s) x)
      (Real.pi ^ 3 * a ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) t := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have heq : (fun s ↦ deriv (fun y ↦ coleHeatNormalized a y s) x) =ᶠ[𝓝 t]
      fun s ↦ -Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 1 * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * s)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    simpa only [pow_one] using deriv_coleHeatNormalized_space (hs : (0 : ℝ) < s).le
  set c₀ : ℝ := Real.pi ^ 2 * a ^ 2 * (t / 2)
  have hc₀ : 0 < c₀ := by positivity
  have ht' : c₀ / (Real.pi ^ 2 * a ^ 2) < t := by
    have hp : Real.pi ^ 2 * a ^ 2 ≠ 0 := by positivity
    dsimp [c₀]; field_simp [hp]; linarith
  have htsum := (cole_tsum_time_deriv ha hc₀ ht' 1 le_rfl
    (fun n ↦ Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x))
    (fun _ ↦ Real.abs_sin_le_one _)).const_mul (-Real.pi)
  refine (htsum.congr_of_eventuallyEq heq).congr_deriv ?_
  conv_lhs => rw [← tsum_mul_left, ← tsum_mul_left]
  conv_rhs => rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- Cole's infinite series solution `(eq33)` satisfies `IsDirichletBurgersIBVP a 0 1 0 0 (Ioi 0)`
with initial data `w₀(x) = sin(π x)` for every `a ≠ 0`. -/
theorem isDirichletBurgersIBVP_coleBurgersSol {a : ℝ} (ha : a ≠ 0) :
    IsDirichletBurgersIBVP a 0 1 0 0 (Set.Ioi 0)
      (fun x ↦ Real.sin (Real.pi * x)) (coleBurgersSol a) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hheat := isHomRobinHeatIBVP_coleHeatSeries ha 1
  have hch_eq : ∀ x t, 0 ≤ t →
      TauCeti.PDE.coleHopfTransform (a ^ 2) (coleHeatSeries a 1) x t = coleBurgersSol a x t :=
    fun _ _ ht ↦ coleBurgersSol_eq_coleHopfTransform one_ne_zero ht
  have hclassical : TauCeti.PDE.IsClassicalViscousBurgersOn (a ^ 2) (coleBurgersSol a)
      (Set.Ioo 0 1) (Set.Ioi 0) := by
    have hch := TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform ha2 isOpen_Ioo
      (φ := coleHeatSeries a 1) (I := Set.Ioi 0)
      (fun x _ t ht ↦ coleHeatSeries_ne_zero one_ne_zero x (ht : (0 : ℝ) < t).le)
      (fun x _ t ht ↦ by
        rw [coleHeatSeries_one]; exact (hasDerivAt_coleHeatNormalized_space ht.le).differentiableAt)
      (fun x _ t ht ↦ by
        rw [coleHeatSeries_one]
        exact (hasDerivAt_deriv_coleHeatNormalized_space ht.le).differentiableAt)
      (fun x _ t ht ↦ by
        rw [coleHeatSeries_one]; exact differentiableAt_second_deriv_coleHeatNormalized_space ha ht)
      (fun x _ t ht ↦ by
        rw [coleHeatSeries_one]
        exact (hasDerivAt_coleHeatNormalized_time_pos ha ht).differentiableAt)
      (fun x _ t ht ↦ by
        rw [coleHeatSeries_one]; exact (hasDerivAt_deriv_space_time ha ht).differentiableAt)
      (fun x hx t ht ↦ by
        rw [isHomRobinHeatIBVP_iff, isReactionDiffusionIBVP_iff] at hheat
        have hpde := (hheat.2.2.2.2.1 x hx t ht).2.2.2
        simp only [zero_mul, add_zero, sub_eq_zero] at hpde; exact hpde)
      (fun x _ t ht ↦ by
        rw [coleHeatSeries_one, (hasDerivAt_deriv_space_time ha ht).deriv,
          (hasDerivAt_space_coleHeatNormalized_time_pos ha ht).deriv])
    refine ⟨ha2, fun x hx t ht ↦ ?_⟩
    have hpt := hch.2 x hx t ht
    have hfn_s : (fun y ↦ coleBurgersSol a y t) =
        fun y ↦ TauCeti.PDE.coleHopfTransform (a ^ 2) (coleHeatSeries a 1) y t :=
      funext fun y ↦ (hch_eq y t ht.le).symm
    have hev_t : (fun s ↦ coleBurgersSol a x s) =ᶠ[𝓝 t]
        fun s ↦ TauCeti.PDE.coleHopfTransform (a ^ 2) (coleHeatSeries a 1) x s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact (hch_eq x s (hs : (0 : ℝ) < s).le).symm
    have hres_eq : TauCeti.PDE.viscousBurgersResidual (a ^ 2) (coleBurgersSol a) x t =
        TauCeti.PDE.viscousBurgersResidual (a ^ 2)
          (TauCeti.PDE.coleHopfTransform (a ^ 2) (coleHeatSeries a 1)) x t := by
      rw [TauCeti.PDE.viscousBurgersResidual_apply, TauCeti.PDE.viscousBurgersResidual_apply,
        hfn_s, hev_t.deriv_eq, hch_eq x t ht.le]
    exact ⟨hfn_s ▸ hpt.1, hfn_s ▸ hpt.2.1, hpt.2.2.1.congr_of_eventuallyEq hev_t,
      hres_eq.trans hpt.2.2.2⟩
  refine isDirichletBurgersIBVP_iff.mpr ⟨ha, zero_lt_one, hclassical, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : 0 ≤ t := ht.elim (fun h ↦ h ▸ le_rfl) fun h ↦ h.le
    have hnum_cont : Continuous (fun y ↦
        2 * Real.pi * a ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
          Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
            Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)) := by
      refine continuous_const.mul (continuous_tsum (fun n ↦ by fun_prop)
        (summable_pow_mul_abs_coleCosCoeff a (k := 1) (by omega)) fun n y ↦ ?_)
      change |((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y)| ≤ _
      rw [pow_one, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
        abs_of_pos (Real.exp_pos _)]
      have hexp := exp_cole_le_one (a := a) ht0 n
      have hsin := Real.abs_sin_le_one (((n + 1 : ℕ) : ℝ) * Real.pi * y)
      simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hsin
        (abs_nonneg _) (by positivity)
    have hden_cont : Continuous (fun y ↦ coleHeatNormalized a y t) :=
      ((coleHeatNormalized_continuous_strip a).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ t))).congr fun y ↦ by
        dsimp [Function.comp]; rw [max_eq_left ht0]
    rw [coleBurgersSol_def]
    exact (hnum_cont.div hden_cont fun y ↦ (coleHeatNormalized_pos a y ht0).ne').continuousOn
  · intro x _
    have hd : deriv (fun y ↦ coleHeatSeries a 1 y 0) x =
        Real.sin (Real.pi * x) * (-Real.exp (coleTheta a x) / (2 * a ^ 2)) := by
      have hfn : (fun y ↦ coleHeatSeries a 1 y 0) = fun y ↦ Real.exp (coleTheta a y) :=
        funext fun y ↦ by rw [coleHeatSeries_at_zero, coleInitPotential_apply, one_mul]
      rw [hfn]; exact ((hasDerivAt_coleTheta a x).exp).deriv.trans (by ring)
    rw [← hch_eq x 0 le_rfl, TauCeti.PDE.coleHopfTransform_apply, hd, coleHeatSeries_at_zero,
      coleInitPotential_apply, one_mul]
    field_simp [ha, (Real.exp_pos (coleTheta a x)).ne']
  · intro t _
    rw [coleBurgersSol_apply, coleBurgersSol_apply]
    simp only [mul_zero, Real.sin_zero, tsum_zero, zero_div, mul_one,
      Real.sin_nat_mul_pi, and_self]

/-! ### Uniform spatial bounds for Laplace transform integrability -/

private lemma abs_cole_series_bound {a t : ℝ} (ht : 0 ≤ t) (k : ℕ) (hk : k ≤ 2) (g : ℕ → ℝ)
    (hg : ∀ n, |g n| ≤ ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)| *
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t))) :
    |∑' n : ℕ, g n| ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)| := by
  have hs := summable_pow_mul_abs_coleCosCoeff a hk
  have hle : ∀ n : ℕ, ‖g n‖ ≤ ((n + 1 : ℕ) : ℝ) ^ k * |coleCosCoeff a (n + 1)| := fun n ↦ by
    rw [Real.norm_eq_abs]
    exact (hg n).trans (mul_le_of_le_one_right (by positivity) (exp_cole_le_one ht n))
  have hs_g := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs_g).trans (hs_g.tsum_le_tsum hle hs)

/-- Uniform bound on `|coleHeatNormalized a x t|` for `t ≥ 0`. -/
theorem abs_coleHeatNormalized_le (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |coleHeatNormalized a x t| ≤ |coleCosZero a| + ∑' n : ℕ, |coleCosCoeff a (n + 1)| := by
  rw [coleHeatNormalized_apply]
  have hbd : |∑' n : ℕ, coleCosCoeff a (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)| ≤ ∑' n : ℕ, |coleCosCoeff a (n + 1)| := by
    simpa only [pow_zero, one_mul] using abs_cole_series_bound ht 0 (Nat.zero_le 2) _ fun n ↦ by
      rw [pow_zero, one_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  exact (abs_add_le _ _).trans (add_le_add_right hbd _)

/-- Uniform bound on `|∂_x coleHeatNormalized a x t|` for `t ≥ 0`. -/
theorem abs_deriv_coleHeatNormalized_le (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |deriv (fun y ↦ coleHeatNormalized a y t) x| ≤
      Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * |coleCosCoeff a (n + 1)| := by
  rw [deriv_coleHeatNormalized_space ht, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  simpa only [pow_one] using abs_cole_series_bound ht 1 (by omega) _ fun n ↦ by
    rw [pow_one, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Uniform bound on `|∂_{xx} coleHeatNormalized a x t|` for `t ≥ 0`. -/
theorem abs_second_deriv_coleHeatNormalized_le (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |deriv (deriv (fun y ↦ coleHeatNormalized a y t)) x| ≤
      Real.pi ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * |coleCosCoeff a (n + 1)| := by
  rw [(hasDerivAt_deriv_coleHeatNormalized_space ht).deriv, abs_mul, abs_neg,
    abs_of_nonneg (sq_nonneg Real.pi)]
  refine mul_le_mul_of_nonneg_left (abs_cole_series_bound ht 2 le_rfl _ fun n ↦ ?_)
    (sq_nonneg Real.pi)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

end Papers.arxiv_2409_19240
