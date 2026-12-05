module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.GameDefs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One-Dimensional Radial Recurrence Dynamics

One-dimensional concentric distance recurrence operators `T_op` and `revT_op`, monotonicity and
sub-step inequalities (`lem:monotonicity`), multi-round planar trajectory bounds, and fixed-point
convergence and difference estimates (`lem:series2`, `\eqref{ineq:shortcut}`,
`\eqref{ineq:shortcut2}`) for Kuniyasu Misu, *"A game-theoretic approach to the asymptotic behavior
of solutions to an obstacle problem for the mean curvature flow equation"* (`arXiv:2403.00358`),
under standard Lean axioms.

## Main declarations

* `T_op`, `revT_op`: one-step planar radial recurrences `√((R ∓ νh)² + 2h)` and exact links to
  `IsPaulConcentric`, `IsCarolConcentric`, and `IsCarolRevConcentric`.
* `T_op_strictMono`, `T_op_half_twice_lt`: monotonicity and sub-step inequality
  (`lem:monotonicity`).
* `concentric_carol_trajectory`, `concentric_paul_trajectory`, `revConcentric_carol_trajectory`:
  multi-round planar distance estimates (`\eqref{seq:2}`, `\eqref{seq:3}`).
* `T_op_iterate_fixed`, `T_op_iterate_gt_antitone`, `T_op_iterate_lt_monotone`,
  `tendsto_T_op_iterate`, `T_op_sub_le`, `le_T_op_sub`: fixed point, monotonicity, convergence, and
  difference bounds (`lem:series2`, `\eqref{ineq:shortcut}`, `\eqref{ineq:shortcut2}`).

## Source correspondence

* `0_main.tex`:
  - Section 4.1 (`\label{lem:series2}`, `\eqref{seq:2}`,
    `\eqref{ineq:shortcut}`, `\eqref{ineq:shortcut2}`).
  - Appendix A (`\eqref{seq:3}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### One-Step Radial Recurrence Operators and Concentric Step Bounds -/

/-- One-step concentric distance recurrence operator `T_h(R) = √((R - ν h)² + 2 h)`
(`\eqref{seq:2}`). -/
def T_op (ν h R : ℝ) : ℝ :=
  Real.sqrt ((R - ν * h) ^ 2 + 2 * h)

theorem T_op_def (ν h R : ℝ) :
    T_op ν h R = Real.sqrt ((R - ν * h) ^ 2 + 2 * h) := by rw [T_op]

theorem T_op_nonneg (ν h R : ℝ) : 0 ≤ T_op ν h R := by rw [T_op_def]; exact Real.sqrt_nonneg _

theorem T_op_pos (ν : ℝ) {h : ℝ} (hh : 0 < h) (R : ℝ) : 0 < T_op ν h R := by
  rw [T_op_def]; exact Real.sqrt_pos.mpr (by positivity)

theorem T_op_sq (ν : ℝ) {h : ℝ} (hh : 0 ≤ h) (R : ℝ) :
    T_op ν h R ^ 2 = (R - ν * h) ^ 2 + 2 * h := by
  rw [T_op_def]; exact Real.sq_sqrt (by positivity)

theorem T_op_fixed {ν : ℝ} (hν : 0 < ν) {h : ℝ} (hh : 0 ≤ h) :
    T_op ν h (ν⁻¹ + ν / 2 * h) = ν⁻¹ + ν / 2 * h := by
  rw [T_op_def]
  have hid : (ν⁻¹ + ν / 2 * h - ν * h) ^ 2 + 2 * h = (ν⁻¹ + ν / 2 * h) ^ 2 := by
    field_simp [hν.ne']; ring
  rw [hid, Real.sqrt_sq (by positivity)]

/-- Reversed concentric distance recurrence operator `√((R + ν h)² + 2 h)` (`\eqref{seq:3}`). -/
def revT_op (ν h R : ℝ) : ℝ :=
  Real.sqrt ((R + ν * h) ^ 2 + 2 * h)

theorem revT_op_def (ν h R : ℝ) :
    revT_op ν h R = Real.sqrt ((R + ν * h) ^ 2 + 2 * h) := by rw [revT_op]

theorem revT_op_nonneg (ν h R : ℝ) : 0 ≤ revT_op ν h R := by
  rw [revT_op_def]; exact Real.sqrt_nonneg _

theorem revT_op_pos (ν : ℝ) {h : ℝ} (hh : 0 < h) (R : ℝ) : 0 < revT_op ν h R := by
  rw [revT_op_def]; exact Real.sqrt_pos.mpr (by positivity)

theorem revT_op_sq (ν : ℝ) {h : ℝ} (hh : 0 ≤ h) (R : ℝ) :
    revT_op ν h R ^ 2 = (R + ν * h) ^ 2 + 2 * h := by
  rw [revT_op_def]; exact Real.sq_sqrt (by positivity)

theorem revT_op_eq_T_op_neg (ν h R : ℝ) : revT_op ν h R = T_op (-ν) h R := by
  rw [revT_op_def, T_op_def]; simp only [neg_mul, sub_neg_eq_add]

/-- Exact one-step distance identity when Paul plays a `z`-concentric strategy in `ℝ²`
(`\eqref{seq:2}`). -/
theorem norm_playerStep_paulConcentric_fin2 {x z : EuclideanSpace ℝ (Fin 2)}
    {ε ν : ℝ} {v : Fin 1 → EuclideanSpace ℝ (Fin 2)} {w : EuclideanSpace ℝ (Fin 2)}
    (hp : IsPaulConcentric x z v w) (b : Fin 1 → Bool) :
    ‖x + playerStep ε ν v w b - z‖ = T_op ν (ε ^ 2) ‖x - z‖ := by
  have hsq := norm_sq_paulConcentric_step (ε := ε) (ν := ν) hp b
  rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one] at hsq
  rw [T_op_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- One-step distance lower bound when Carol plays a `z`-concentric strategy in `ℝ²`
(`0 ≤ ε`, `0 ≤ ν`). -/
theorem T_op_le_norm_carolConcentric {x z : EuclideanSpace ℝ (Fin 2)}
    {ε ν : ℝ} (hε : 0 ≤ ε) (hν : 0 ≤ ν) {v : Fin 1 → EuclideanSpace ℝ (Fin 2)}
    (hv : Orthonormal ℝ v) {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1)
    {b : Fin 1 → Bool} (hc : IsCarolConcentric x z ν ε v w b) :
    T_op ν (ε ^ 2) ‖x - z‖ ≤ ‖x + playerStep ε ν v w b - z‖ := by
  have hsq := norm_sq_carolConcentric_step hε hv hw hc
  rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one, abs_of_nonneg hν] at hsq
  rw [T_op_def, ← Real.sqrt_sq (norm_nonneg (x + playerStep ε ν v w b - z))]
  exact Real.sqrt_le_sqrt hsq

/-- One-step distance upper bound when Carol plays a reversed `z`-concentric strategy in `ℝ²`
(`0 ≤ ε`, `0 ≤ ν`, `\eqref{seq:3}`). -/
theorem norm_carolRevConcentric_le_revT_op {x z : EuclideanSpace ℝ (Fin 2)}
    {ε ν : ℝ} (hε : 0 ≤ ε) (hν : 0 ≤ ν) {v : Fin 1 → EuclideanSpace ℝ (Fin 2)}
    (hv : Orthonormal ℝ v) {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1)
    {b : Fin 1 → Bool} (hc : IsCarolRevConcentric x z ν ε v w b) :
    ‖x + playerStep ε ν v w b - z‖ ≤ revT_op ν (ε ^ 2) ‖x - z‖ := by
  have hsq := norm_sq_carolRevConcentric_step hε hv hw hc
  rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one, abs_of_nonneg hν] at hsq
  rw [revT_op_def, ← Real.sqrt_sq (norm_nonneg (x + playerStep ε ν v w b - z))]
  exact Real.sqrt_le_sqrt hsq

/-! ### Monotonicity and Sub-Step Inequality (`lem:monotonicity`) -/

/-- Strict monotonicity of `T_h` on `[ν h, ∞)` (`lem:monotonicity` part 1). -/
theorem T_op_strictMono {ν h R R' : ℝ} (hh : 0 ≤ h)
    (hR : ν * h ≤ R) (hRR' : R < R') : T_op ν h R < T_op ν h R' := by
  rw [T_op_def, T_op_def]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h0 : 0 ≤ R - ν * h := sub_nonneg.mpr hR
  have hlt : R - ν * h < R' - ν * h := sub_lt_sub_right hRR' _
  nlinarith

/-- Weak monotonicity of `T_h` on `[ν h, ∞)`. -/
theorem T_op_mono {ν h R R' : ℝ} (hh : 0 ≤ h) (hR : ν * h ≤ R) (hRR' : R ≤ R') :
    T_op ν h R ≤ T_op ν h R' :=
  hRR'.eq_or_lt.elim (fun h_eq ↦ h_eq ▸ le_rfl) fun hlt ↦ (T_op_strictMono hh hR hlt).le

/-- Two half-steps of `T_{h/2}` strictly under-shoot one full step `T_h`
(`lem:monotonicity` part 2). -/
theorem T_op_half_twice_lt {ν h : ℝ} (hν : 0 < ν) (hh : 0 < h) (R : ℝ) :
    T_op ν (h / 2) (T_op ν (h / 2) R) < T_op ν h R := by
  set a := T_op ν (h / 2) R
  have ha_sq : a ^ 2 = (R - ν * (h / 2)) ^ 2 + 2 * (h / 2) := T_op_sq ν (by positivity) R
  have hhalf_sq : T_op ν (h / 2) a ^ 2 = (a - ν * (h / 2)) ^ 2 + 2 * (h / 2) :=
    T_op_sq ν (by positivity) a
  have hfull_sq : T_op ν h R ^ 2 = (R - ν * h) ^ 2 + 2 * h := T_op_sq ν hh.le R
  have ha_gt : R - ν * (h / 2) < a := by
    have ha_pos : 0 < a := T_op_pos ν (by positivity) R
    rcases le_or_gt (R - ν * (h / 2)) 0 with hle | _
    · exact hle.trans_lt ha_pos
    · nlinarith
  have hdiff : T_op ν (h / 2) a ^ 2 < T_op ν h R ^ 2 := by
    have hcalc : T_op ν h R ^ 2 - T_op ν (h / 2) a ^ 2 = ν * h * (a - (R - ν * (h / 2))) := by
      rw [hfull_sq, hhalf_sq]; linear_combination -ha_sq
    linarith [mul_pos (mul_pos hν hh) (sub_pos.mpr ha_gt)]
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hdiff
  rwa [Real.sqrt_sq (T_op_nonneg _ _ _), Real.sqrt_sq (T_op_nonneg _ _ _)] at hsqrt

/-- Strict monotonicity of `revT_h` on `[0, ∞)`. -/
theorem revT_op_strictMono {ν h R R' : ℝ} (hν : 0 ≤ ν) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hRR' : R < R') : revT_op ν h R < revT_op ν h R' := by
  rw [revT_op_def, revT_op_def]; refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h0 : 0 ≤ R + ν * h := add_nonneg hR (mul_nonneg hν hh); nlinarith

/-- Weak monotonicity of `revT_h` on `[0, ∞)`. -/
theorem revT_op_mono {ν h R R' : ℝ} (hν : 0 ≤ ν) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hRR' : R ≤ R') : revT_op ν h R ≤ revT_op ν h R' :=
  hRR'.eq_or_lt.elim (fun h_eq ↦ h_eq ▸ le_rfl) fun hlt ↦ (revT_op_strictMono hν hh hR hlt).le

theorem sq_mul_le_two_of_le {ν ε : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε)
    (hbd : ε ≤ Real.sqrt 2 * ν⁻¹) : ν ^ 2 * ε ^ 2 ≤ 2 := by
  have h1 : ε ^ 2 ≤ (Real.sqrt 2 * ν⁻¹) ^ 2 := by nlinarith [Real.sqrt_nonneg 2, inv_pos.mpr hν]
  rw [mul_pow, Real.sq_sqrt zero_le_two, inv_pow] at h1
  calc ν ^ 2 * ε ^ 2 ≤ ν ^ 2 * (2 * (ν ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (sq_nonneg ν)
    _ = 2 := by field_simp [hν.ne']

theorem le_sqrt_two_inv_of_sq_lt {ν ε : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε)
    (hsq : ε ^ 2 < 2 * (ν⁻¹) ^ 2) : ε ≤ Real.sqrt 2 * ν⁻¹ := by
  rw [← Real.sqrt_sq hε, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * ν⁻¹)]
  exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt zero_le_two]; exact hsq.le)

theorem T_op_ge_mul_of_sq_le {ν h : ℝ} (hν : 0 ≤ ν) (hh : 0 ≤ h)
    (hle : ν ^ 2 * h ≤ 2) (R : ℝ) : ν * h ≤ T_op ν h R := by
  calc ν * h = Real.sqrt ((ν * h) ^ 2) := (Real.sqrt_sq (mul_nonneg hν hh)).symm
    _ ≤ Real.sqrt ((R - ν * h) ^ 2 + 2 * h) := Real.sqrt_le_sqrt (by
        have h2 : (ν * h) ^ 2 ≤ 2 * h := by
          calc (ν * h) ^ 2 = (ν ^ 2 * h) * h := by ring
            _ ≤ 2 * h := mul_le_mul_of_nonneg_right hle hh
        linarith [sq_nonneg (R - ν * h)])
    _ = T_op ν h R := (T_op_def _ _ _).symm

/-- Multi-round distance lower bound when Carol plays a `z`-concentric strategy in `ℝ²`
(`0 < ν`, `0 < ε ≤ √2 ν⁻¹`, `\eqref{seq:2}`). -/
theorem concentric_carol_trajectory {x z : ℕ → EuclideanSpace ℝ (Fin 2)}
    {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹)
    {v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)} {w : ℕ → EuclideanSpace ℝ (Fin 2)}
    {b : ℕ → Fin 1 → Bool}
    (hx_step : ∀ n, x (n + 1) = x n + playerStep ε ν (v n) (w n) (b n))
    (hv : ∀ n, Orthonormal ℝ (v n)) (hw : ∀ n, ‖w n‖ = 1)
    (hc : ∀ n, IsCarolConcentric (x n) (z 0) ν ε (v n) (w n) (b n)) :
    ∀ n : ℕ, (T_op ν (ε ^ 2))^[n] ‖x 0 - z 0‖ ≤ ‖x n - z 0‖ := by
  have hε2 := sq_mul_le_two_of_le hν hε.le hε_bd
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hx_step n]
    have hstep := T_op_le_norm_carolConcentric hε.le hν.le (hv n) (hw n) (hc n)
    rcases n with _ | n
    · simpa using hstep
    · have hge : ν * ε ^ 2 ≤ (T_op ν (ε ^ 2))^[n + 1] ‖x 0 - z 0‖ := by
        rw [Function.iterate_succ_apply']
        exact T_op_ge_mul_of_sq_le hν.le (sq_nonneg ε) hε2 _
      exact (T_op_mono (sq_nonneg ε) hge ih).trans hstep

/-- Multi-round distance equality when Paul plays a `z`-concentric strategy in `ℝ²`
(`\eqref{seq:2}`). -/
theorem concentric_paul_trajectory {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} {ν ε : ℝ}
    {v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)} {w : ℕ → EuclideanSpace ℝ (Fin 2)}
    {b : ℕ → Fin 1 → Bool}
    (hx_step : ∀ n, x (n + 1) = x n + playerStep ε ν (v n) (w n) (b n))
    (hp : ∀ n, IsPaulConcentric (x n) z (v n) (w n)) :
    ∀ n : ℕ, ‖x n - z‖ = (T_op ν (ε ^ 2))^[n] ‖x 0 - z‖ := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hx_step n, norm_playerStep_paulConcentric_fin2 (hp n), ih]

/-- Multi-round distance upper bound when Carol plays a reversed `z`-concentric strategy in `ℝ²`
(`0 ≤ ε`, `0 ≤ ν`, `\eqref{seq:3}`). -/
theorem revConcentric_carol_trajectory {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} {ν ε : ℝ} (hε : 0 ≤ ε) (hν : 0 ≤ ν)
    {v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)} {w : ℕ → EuclideanSpace ℝ (Fin 2)}
    {b : ℕ → Fin 1 → Bool}
    (hx_step : ∀ n, x (n + 1) = x n + playerStep ε ν (v n) (w n) (b n))
    (hv : ∀ n, Orthonormal ℝ (v n)) (hw : ∀ n, ‖w n‖ = 1)
    (hc : ∀ n, IsCarolRevConcentric (x n) z ν ε (v n) (w n) (b n)) :
    ∀ n : ℕ, ‖x n - z‖ ≤ (revT_op ν (ε ^ 2))^[n] ‖x 0 - z‖ := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hx_step n]
    exact (norm_carolRevConcentric_le_revT_op hε hν (hv n) (hw n) (hc n)).trans
      (revT_op_mono hν (sq_nonneg ε) (norm_nonneg _) ih)

/-! ### Fixed Point, Monotonicity, Convergence, and Step Bounds (`lem:series2`) -/

/-- Exact fixed point iteration for `R₀ = ν⁻¹ + ν / 2 * ε²` (`lem:series2` part 1a). -/
theorem T_op_iterate_fixed {ν : ℝ} (hν : 0 < ν) (ε : ℝ) (n : ℕ) :
    (T_op ν (ε ^ 2))^[n] (ν⁻¹ + ν / 2 * ε ^ 2) = ν⁻¹ + ν / 2 * ε ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, T_op_fixed hν (sq_nonneg ε)]

theorem T_op_lt_self_iff {ν ε R : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    T_op ν (ε ^ 2) R < R ↔ ν⁻¹ + ν / 2 * ε ^ 2 < R := by
  have hh : 0 < ε ^ 2 := sq_pos_of_pos hε; have hnu : ν ≠ 0 := hν.ne'
  constructor
  · intro hlt
    have hR : 0 < R := (T_op_nonneg ν (ε ^ 2) R).trans_lt hlt
    have hsq : T_op ν (ε ^ 2) R ^ 2 < R ^ 2 := by nlinarith [T_op_nonneg ν (ε ^ 2) R]
    rw [T_op_sq ν hh.le R] at hsq
    have hfac : 1 + ν ^ 2 * ε ^ 2 / 2 - ν * R < 0 := by nlinarith
    calc ν⁻¹ + ν / 2 * ε ^ 2 = ν⁻¹ * (1 + ν ^ 2 * ε ^ 2 / 2) := by field_simp [hnu]
      _ < ν⁻¹ * (ν * R) := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hν)
      _ = R := by field_simp [hnu]
  · intro hgt
    have hR : 0 < R := lt_trans (by positivity) hgt
    have hmul : 1 + ν ^ 2 * ε ^ 2 / 2 < ν * R := by
      calc 1 + ν ^ 2 * ε ^ 2 / 2 = ν * (ν⁻¹ + ν / 2 * ε ^ 2) := by field_simp [hnu]
        _ < ν * R := mul_lt_mul_of_pos_left hgt hν
    have hsq : T_op ν (ε ^ 2) R ^ 2 < R ^ 2 := by
      rw [T_op_sq ν hh.le R]
      linarith [mul_neg_of_pos_of_neg (show 0 < 2 * ε ^ 2 by positivity)
        (by linarith : 1 + ν ^ 2 * ε ^ 2 / 2 - ν * R < 0)]
    nlinarith [T_op_nonneg ν (ε ^ 2) R]

theorem self_lt_T_op_iff {ν ε R : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    R < T_op ν (ε ^ 2) R ↔ R < ν⁻¹ + ν / 2 * ε ^ 2 := by
  have hh : 0 < ε ^ 2 := sq_pos_of_pos hε; have hnu : ν ≠ 0 := hν.ne'
  constructor
  · intro hlt
    rcases le_or_gt R 0 with hle | _
    · exact hle.trans_lt (by positivity)
    · have hsq : R ^ 2 < T_op ν (ε ^ 2) R ^ 2 := by nlinarith
      rw [T_op_sq ν hh.le R] at hsq
      have hfac : 0 < 1 + ν ^ 2 * ε ^ 2 / 2 - ν * R := by nlinarith
      calc R = ν⁻¹ * (ν * R) := by field_simp [hnu]
        _ < ν⁻¹ * (1 + ν ^ 2 * ε ^ 2 / 2) := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hν)
        _ = ν⁻¹ + ν / 2 * ε ^ 2 := by field_simp [hnu]
  · intro hlt
    rcases le_or_gt R 0 with hle | _
    · exact hle.trans_lt (T_op_pos ν hh R)
    · have hmul : ν * R < 1 + ν ^ 2 * ε ^ 2 / 2 := by
        calc ν * R < ν * (ν⁻¹ + ν / 2 * ε ^ 2) := mul_lt_mul_of_pos_left hlt hν
          _ = 1 + ν ^ 2 * ε ^ 2 / 2 := by field_simp [hnu]
      have hsq : R ^ 2 < T_op ν (ε ^ 2) R ^ 2 := by
        rw [T_op_sq ν hh.le R]
        linarith [mul_pos (show 0 < 2 * ε ^ 2 by positivity)
          (by linarith : 0 < 1 + ν ^ 2 * ε ^ 2 / 2 - ν * R)]
      nlinarith [T_op_nonneg ν (ε ^ 2) R]

/-- Above-equilibrium branch of `lem:series2` part 1: for `ε ≤ √2 ν⁻¹` and
`R₀ > ν⁻¹ + ν / 2 * ε²`, the iterates stay strictly above equilibrium and strictly decrease. -/
theorem T_op_iterate_gt_antitone {ν ε R₀ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹) (hR₀ : ν⁻¹ + ν / 2 * ε ^ 2 < R₀) :
    (∀ n : ℕ, ν⁻¹ + ν / 2 * ε ^ 2 < (T_op ν (ε ^ 2))^[n] R₀) ∧
      StrictAnti (fun n : ℕ ↦ (T_op ν (ε ^ 2))^[n] R₀) := by
  have hmid : ν * ε ^ 2 ≤ ν⁻¹ + ν / 2 * ε ^ 2 := by
    have h1 := sq_mul_le_two_of_le hν hε.le hε_bd
    have h2 : ν * ε ^ 2 ≤ 2 * ν⁻¹ := by
      calc ν * ε ^ 2 = ν⁻¹ * (ν ^ 2 * ε ^ 2) := by field_simp [hν.ne']
        _ ≤ ν⁻¹ * 2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hν).le
        _ = 2 * ν⁻¹ := by ring
    linarith
  have hstay : ∀ n : ℕ, ν⁻¹ + ν / 2 * ε ^ 2 < (T_op ν (ε ^ 2))^[n] R₀ := by
    intro n; induction n with
    | zero => simpa using hR₀
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← T_op_fixed hν (sq_nonneg ε)]
      exact T_op_strictMono (sq_nonneg ε) hmid ih
  refine ⟨hstay, strictAnti_nat_of_succ_lt fun n ↦ ?_⟩
  rw [Function.iterate_succ_apply']; exact (T_op_lt_self_iff hν hε).mpr (hstay n)

/-- Below-equilibrium branch of `lem:series2` part 1: for `ν ε² ≤ R₀ < ν⁻¹ + ν / 2 * ε²`,
the iterates stay strictly below equilibrium and strictly increase. -/
theorem T_op_iterate_lt_monotone {ν ε R₀ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hlo : ν * ε ^ 2 ≤ R₀) (hhi : R₀ < ν⁻¹ + ν / 2 * ε ^ 2) :
    (∀ n : ℕ, (T_op ν (ε ^ 2))^[n] R₀ < ν⁻¹ + ν / 2 * ε ^ 2) ∧
      StrictMono (fun n : ℕ ↦ (T_op ν (ε ^ 2))^[n] R₀) := by
  have hstay : ∀ n : ℕ, (T_op ν (ε ^ 2))^[n] R₀ < ν⁻¹ + ν / 2 * ε ^ 2 ∧
      ν * ε ^ 2 ≤ (T_op ν (ε ^ 2))^[n] R₀ := by
    intro n; induction n with
    | zero => simpa using ⟨hhi, hlo⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ih.2.trans ((self_lt_T_op_iff hν hε).mpr ih.1).le⟩
      conv_rhs => rw [← T_op_fixed hν (sq_nonneg ε)]
      exact T_op_strictMono (sq_nonneg ε) ih.2 ih.1
  refine ⟨fun n ↦ (hstay n).1, strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  rw [Function.iterate_succ_apply']; exact (self_lt_T_op_iff hν hε).mpr (hstay n).1

/-- Global convergence `T_{ε²}^n(R₀) → ν⁻¹ + ν / 2 * ε²` (`lem:series2` part 2). -/
theorem tendsto_T_op_iterate {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) (R₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (T_op ν (ε ^ 2))^[n] R₀) atTop (𝓝 (ν⁻¹ + ν / 2 * ε ^ 2)) := by
  set h := ε ^ 2; set Rs := ν⁻¹ + ν / 2 * h
  have hh : 0 < h := sq_pos_of_pos hε; have hRs_pos : 0 < Rs := by positivity
  have hRs_sq : Rs ^ 2 = (Rs - ν * h) ^ 2 + 2 * h := by
    rw [← T_op_sq ν hh.le Rs, show T_op ν h Rs = Rs from T_op_fixed hν hh.le]
  set δg := min (ν * h) (2 * ν⁻¹)
  have hδg_pos : 0 < δg := lt_min (mul_pos hν hh) (by positivity)
  have hgap : ∀ R : ℝ, |R + Rs - 2 * ν * h| ≤ T_op ν h R + Rs - δg := fun R ↦ by
    have hsqrt_le : |R - ν * h| ≤ T_op ν h R := by
      rw [T_op_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    rw [abs_le] at hsqrt_le ⊢
    have h1 := min_le_right (ν * h) (2 * ν⁻¹); have h2 := min_le_left (ν * h) (2 * ν⁻¹)
    have h3 : 2 * Rs - ν * h = 2 * ν⁻¹ := by simp only [Rs]; ring
    constructor <;> linarith
  have hfac_id : ∀ R : ℝ,
      T_op ν h R - Rs = (R - Rs) * (R + Rs - 2 * ν * h) / (T_op ν h R + Rs) := fun R ↦ by
    have hden : 0 < T_op ν h R + Rs := add_pos_of_nonneg_of_pos (T_op_nonneg _ _ _) hRs_pos
    apply eq_div_of_mul_eq hden.ne'
    have : T_op ν h R ^ 2 - Rs ^ 2 = (R - Rs) * (R + Rs - 2 * ν * h) := by
      rw [T_op_sq ν hh.le R, hRs_sq]; ring
    linarith
  have hbd : ∀ n : ℕ, |(T_op ν h)^[n] R₀ - Rs| ≤ |R₀ - Rs| := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']; set R := (T_op ν h)^[n] R₀
      have hden : 0 < T_op ν h R + Rs := add_pos_of_nonneg_of_pos (T_op_nonneg _ _ _) hRs_pos
      have hle1 : |R + Rs - 2 * ν * h| ≤ T_op ν h R + Rs := by linarith [hgap R]
      have hstep : |T_op ν h R - Rs| ≤ |R - Rs| := by
        rw [hfac_id R, abs_div, abs_mul, abs_of_pos hden]
        calc _ ≤ |R - Rs| * (T_op ν h R + Rs) / (T_op ν h R + Rs) := by gcongr
          _ = |R - Rs| := by field_simp [hden.ne']
      exact hstep.trans ih
  set M := Rs + |R₀ - Rs|; set D := T_op ν h (-M) + Rs + 2 * ν * h + 2 * M
  have hD_pos : 0 < D := by
    have := T_op_nonneg ν h (-M)
    have : 0 ≤ M := by positivity
    positivity
  have hD_ge : ∀ R : ℝ, |R| ≤ M → T_op ν h R + Rs ≤ D := fun R hRM ↦ by
    rw [abs_le] at hRM
    have h1 : (R - ν * h) ^ 2 ≤ (M + ν * h) ^ 2 := by nlinarith [mul_nonneg hν.le hh.le]
    have h2 : T_op ν h R ≤ T_op ν h (-M) := by
      rw [T_op_def, T_op_def]
      exact Real.sqrt_le_sqrt (by linarith [show (-M - ν * h) ^ 2 = (M + ν * h) ^ 2 by ring])
    linarith [mul_nonneg hν.le hh.le]
  have hδg_le_D : δg ≤ D :=
    (by linarith [hgap 0, abs_nonneg (0 + Rs - 2 * ν * h)] : δg ≤ T_op ν h 0 + Rs).trans
      (hD_ge 0 (by simp only [abs_zero]; positivity))
  set c : ℝ := 1 - δg / D
  have hc_nonneg : 0 ≤ c := sub_nonneg.mpr ((div_le_one hD_pos).mpr hδg_le_D)
  have hc_lt : c < 1 := sub_lt_self 1 (div_pos hδg_pos hD_pos)
  have hgeom : ∀ n : ℕ, |(T_op ν h)^[n] R₀ - Rs| ≤ c ^ n * |R₀ - Rs| := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]; set R := (T_op ν h)^[n] R₀
      have hRM : |R| ≤ M := by have := hbd n; rw [abs_le] at this ⊢; constructor <;> linarith
      have hden : 0 < T_op ν h R + Rs := add_pos_of_nonneg_of_pos (T_op_nonneg _ _ _) hRs_pos
      have hq_le : |R + Rs - 2 * ν * h| / (T_op ν h R + Rs) ≤ c := by
        rw [div_le_iff₀ hden]
        have h1 : δg / D * (T_op ν h R + Rs) ≤ δg := by
          calc _ = δg * ((T_op ν h R + Rs) / D) := by ring
            _ ≤ δg * 1 := mul_le_mul_of_nonneg_left ((div_le_one hD_pos).mpr (hD_ge R hRM))
                hδg_pos.le
            _ = δg := mul_one _
        calc |R + Rs - 2 * ν * h| ≤ T_op ν h R + Rs - δg := hgap R
          _ ≤ T_op ν h R + Rs - δg / D * (T_op ν h R + Rs) := by linarith
          _ = c * (T_op ν h R + Rs) := by simp only [c]; ring
      calc |T_op ν h R - Rs|
          = |R - Rs| * (|R + Rs - 2 * ν * h| / (T_op ν h R + Rs)) := by
            rw [hfac_id R, abs_div, abs_mul, abs_of_pos hden]; ring
        _ ≤ |R - Rs| * c := mul_le_mul_of_nonneg_left hq_le (abs_nonneg _)
        _ = c * |R - Rs| := mul_comm _ _
        _ ≤ c * (c ^ n * |R₀ - Rs|) := mul_le_mul_of_nonneg_left ih hc_nonneg
  have htend : Tendsto (fun n : ℕ ↦ c ^ n * |R₀ - Rs|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt).mul_const |R₀ - Rs|
  rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩; have h1 := hN n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg hc_nonneg n) (abs_nonneg _))] at h1
  rw [Real.dist_eq]; exact (hgeom n).trans_lt h1

/-- Upper difference bound `\eqref{ineq:shortcut}` (`lem:series2` part 3a). -/
theorem T_op_sub_le (ν ε : ℝ) {R : ℝ} (hR : 0 < R) :
    T_op ν (ε ^ 2) R - R ≤ ε ^ 2 / R - ν * ε ^ 2 + ν ^ 2 * ε ^ 4 / (2 * R) := by
  have h1 : 2 * R * (T_op ν (ε ^ 2) R - R) ≤ T_op ν (ε ^ 2) R ^ 2 - R ^ 2 := by
    nlinarith [sq_nonneg (T_op ν (ε ^ 2) R - R)]
  have h2 : T_op ν (ε ^ 2) R ^ 2 - R ^ 2 =
      2 * ε ^ 2 - 2 * ν * ε ^ 2 * R + ν ^ 2 * ε ^ 4 := by rw [T_op_sq ν (sq_nonneg ε) R]; ring
  have hdiv := div_le_div_of_nonneg_right (h2 ▸ h1) (show (0 : ℝ) ≤ 2 * R by positivity)
  have hR0 : R ≠ 0 := hR.ne'
  calc T_op ν (ε ^ 2) R - R = 2 * R * (T_op ν (ε ^ 2) R - R) / (2 * R) := by field_simp [hR0]
    _ ≤ (2 * ε ^ 2 - 2 * ν * ε ^ 2 * R + ν ^ 2 * ε ^ 4) / (2 * R) := hdiv
    _ = ε ^ 2 / R - ν * ε ^ 2 + ν ^ 2 * ε ^ 4 / (2 * R) := by field_simp [hR0]

/-- Lower difference bound `\eqref{ineq:shortcut2}` (`lem:series2` part 3b). -/
theorem le_T_op_sub {ν ε R : ℝ} (hν : 0 ≤ ν) (hinc : R ≤ T_op ν (ε ^ 2) R) :
    ε ^ 2 / T_op ν (ε ^ 2) R - ν * ε ^ 2 + ν ^ 2 * ε ^ 4 / (2 * T_op ν (ε ^ 2) R) ≤
      T_op ν (ε ^ 2) R - R := by
  rcases eq_or_lt_of_le (sq_nonneg ε) with hε0 | hε_pos
  · have hε : ε = 0 := sq_eq_zero_iff.mp hε0.symm; subst hε
    have hT0 : R ≤ T_op ν 0 R := by
      rw [T_op_def]; simp only [mul_zero, sub_zero, add_zero, Real.sqrt_sq_eq_abs]
      exact le_abs_self R
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
      sub_zero, add_zero]; linarith
  · set R1 := T_op ν (ε ^ 2) R
    have hR1_pos : 0 < R1 := T_op_pos ν hε_pos R
    have h1 : R1 ^ 2 - R ^ 2 ≤ 2 * R1 * (R1 - R) := by nlinarith [sq_nonneg (R1 - R)]
    have h2 : 2 * ε ^ 2 - 2 * ν * ε ^ 2 * R1 + ν ^ 2 * ε ^ 4 ≤ R1 ^ 2 - R ^ 2 := by
      rw [T_op_sq ν (sq_nonneg ε) R]
      linarith [mul_le_mul_of_nonneg_left hinc (mul_nonneg hν hε_pos.le)]
    have hdiv := div_le_div_of_nonneg_right (h2.trans h1) (show (0 : ℝ) ≤ 2 * R1 by positivity)
    have hR1_0 : R1 ≠ 0 := hR1_pos.ne'
    calc ε ^ 2 / R1 - ν * ε ^ 2 + ν ^ 2 * ε ^ 4 / (2 * R1)
        = (2 * ε ^ 2 - 2 * ν * ε ^ 2 * R1 + ν ^ 2 * ε ^ 4) / (2 * R1) := by field_simp [hR1_0]
      _ ≤ 2 * R1 * (R1 - R) / (2 * R1) := hdiv
      _ = R1 - R := by field_simp [hR1_0]

end Papers.arxiv_2403_00358
