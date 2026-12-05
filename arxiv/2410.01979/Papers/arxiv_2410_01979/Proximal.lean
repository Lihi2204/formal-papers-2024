module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Lan, Tianjiao Li,
   "Auto-conditioned primal-dual hybrid gradient method and alternating direction method of
   multipliers", arXiv:2410.01979v1, https://arxiv.org/abs/2410.01979. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.Minimax.ParametricEnvelope

/-!
# Proximal Optimality, Existence, and Prox-Center Identities for Auto-Conditioned PDHG and ADMM

Shared real-Hilbert-space proximal subproblem infrastructure for Lan and Li (`arXiv:2410.01979v1`):

- Euclidean three-point proximal and variational inequalities (`primal_prox_three_point`,
  `primal_linearized_prox_vi`, `dual_double_prox_three_point`).
- Exact unconstrained quadratic dual proximal optimality (`quad_dual_prox_sub_eq`,
  `quad_dual_prox_three_point_eq`, `quad_dual_prox_isMinOn_iff`).
- ADMM `w`-subproblem variational optimality (`admm_w_subproblem_optimality_inner`,
  `admm_w_subproblem_optimality`).
- Strongly convex subproblem minimizer existence/uniqueness (`existsUnique_primalProx_isMinOn`,
  `existsUnique_dualDoubleProx_isMinOn`, `existsUnique_admmWSubproblem_isMinOn_of_coercive`).
- Shared prox-center recurrence inequalities (`primal_prox_center_step_two`,
  `primal_prox_center_step_ge_three`).

## Source correspondence

- Three-point proximal and subproblem optimality conditions:
  `\label{eq_dual_three-point_lemma}`, `\label{eq1_acce}`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 3. Proximal & Subproblem Optimality, Existence, and Prox-Center Identities -/

section SubproblemsAndIdentities

private lemma nonneg_of_forall_Ioo_add_mul {A B : ℝ}
    (h : ∀ s : ℝ, 0 < s → s < 1 → 0 ≤ A + s * B) : 0 ≤ A := by
  by_contra hA
  push Not at hA
  let s := min (1 / 2) ((-A) / (2 * (|B| + 1)))
  have hden : 0 < 2 * (|B| + 1) := by positivity
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos (by linarith) hden)
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsB : s * B ≤ (-A) / 2 := by
    calc s * B ≤ s * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hs0.le
      _ ≤ s * (|B| + 1) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ ≤ ((-A) / (2 * (|B| + 1))) * (|B| + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (-A) / 2 := by field_simp [show |B| + 1 ≠ 0 by positivity]
  linarith [h s hs0 hs1]

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Law of cosines in a real inner product space:
`2 * ⟪a - b, c - a⟫_ℝ = ‖b - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖a - c‖ ^ 2`. -/
theorem two_mul_inner_sub_eq_norm_sq (a b c : E) :
    2 * ⟪a - b, c - a⟫_ℝ = ‖b - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖a - c‖ ^ 2 := by
  have hbc : b - c = (b - a) + (a - c) := by abel
  rw [hbc, norm_add_sq_real, norm_sub_rev b a, ← neg_sub a b, inner_neg_left, ← neg_sub c a,
    inner_neg_right]
  ring

/-- Affine combination norm-squared identity when `a + b = 1`:
`‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2`. -/
theorem norm_combo_sq {a b : ℝ} (hab : a + b = 1) (u v : E) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  calc ‖a • u + (1 - a) • v‖ ^ 2
      = ‖v + a • (u - v)‖ ^ 2 := by
        have hvec : a • u + (1 - a) • v = v + a • (u - v) := by module
        rw [hvec]
    _ = ‖v‖ ^ 2 + 2 * a * ⟪v, u - v⟫_ℝ + a ^ 2 * ‖u - v‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
    _ = a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 - a * (1 - a) * ‖u - v‖ ^ 2 := by
        have hu : ‖u‖ ^ 2 = ‖v + (u - v)‖ ^ 2 := by rw [add_sub_cancel]
        rw [hu, norm_add_sq_real]; ring

/-- Prox-center difference rescaling: if `xBarCurr = (1 - β) • xBarPrev + β • xCurr` and
`1 - β ≠ 0`, then `xCurr - xBarPrev = (1 - β)⁻¹ • (xCurr - xBarCurr)`. -/
theorem sub_xBar_prev_eq_inv_one_sub_smul {β : ℝ} {xBarPrev xBarCurr xCurr : E}
    (hbar : xBarCurr = (1 - β) • xBarPrev + β • xCurr) (hβ1 : 1 - β ≠ 0) :
    xCurr - xBarPrev = (1 - β)⁻¹ • (xCurr - xBarCurr) := by
  have hdiff : xCurr - xBarCurr = (1 - β) • (xCurr - xBarPrev) := by
    rw [hbar]; module
  rw [hdiff, inv_smul_smul₀ hβ1]

/-- Prox-center squared-distance identity when `xBarCurr = (1 - β) • xBarPrev + β • xCurr` and
`β ≠ 0`. -/
theorem norm_sub_sq_of_prox_center {β : ℝ} {xBarPrev xBarCurr xCurr : E}
    (hbar : xBarCurr = (1 - β) • xBarPrev + β • xCurr) (hβ : β ≠ 0) (x : E) :
    ‖xCurr - x‖ ^ 2 =
      (1 / β) * ‖xBarCurr - x‖ ^ 2 - ((1 - β) / β) * ‖xBarPrev - x‖ ^ 2 +
        (1 - β) * ‖xCurr - xBarPrev‖ ^ 2 := by
  have hx : xCurr - x = (1 / β) • (xBarCurr - x) + (-(1 - β) / β) • (xBarPrev - x) := by
    rw [hbar]
    have h1 : (1 / β) • (((1 - β) • xBarPrev + β • xCurr) - x) +
        (-(1 - β) / β) • (xBarPrev - x) =
        ((1 / β) * (1 - β) + (-(1 - β) / β)) • xBarPrev + ((1 / β) * β) • xCurr -
          ((1 / β) + (-(1 - β) / β)) • x := by
      module
    rw [h1]
    have c1 : (1 / β) * (1 - β) + -(1 - β) / β = 0 := by field_simp [hβ]; ring
    have c2 : (1 / β) * β = 1 := one_div_mul_cancel hβ
    have c3 : 1 / β + -(1 - β) / β = 1 := by field_simp [hβ]; ring
    rw [c1, c2, c3, zero_smul, zero_add, one_smul, one_smul]
  have hab : 1 / β + -(1 - β) / β = 1 := by field_simp [hβ]; ring
  rw [hx, norm_combo_sq hab]
  have hdiff : (xBarCurr - x) - (xBarPrev - x) = β • (xCurr - xBarPrev) := by
    rw [hbar]; module
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hβ]; ring

/-- Squared norm of a sum is at most twice the sum of squared norms. -/
theorem norm_add_sq_le_two_mul_add_two_mul (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hnn : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_sub_sq_real] at *
  linarith

/-- Triangle-Young inequality `(1 / 2) * ‖a - c‖ ^ 2 ≤ ‖b - c‖ ^ 2 + ‖a - b‖ ^ 2`. -/
theorem half_norm_sub_sq_le_add_norm_sub_sq (a b c : E) :
    (1 / 2) * ‖a - c‖ ^ 2 ≤ ‖b - c‖ ^ 2 + ‖a - b‖ ^ 2 := by
  have h := norm_add_sq_le_two_mul_add_two_mul (b - c) (a - b)
  have heq : (b - c) + (a - b) = a - c := by abel
  rw [heq] at h; linarith

/-- Weighted sum-of-squares bound `‖a - b‖ ^ 2 ≤ 2 * (1 - β) ^ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2` when
`a - b = (1 - β) • u + v`. -/
theorem norm_sub_sq_le_two_mul_one_sub_sq_add {β : ℝ} {a b u v : E}
    (h : a - b = (1 - β) • u + v) :
    ‖a - b‖ ^ 2 ≤ 2 * (1 - β) ^ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  rw [h]
  refine (norm_add_sq_le_two_mul_add_two_mul _ _).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Primal three-point / variational inequality for the constrained proximal step
`xCurr ∈ argmin_{x ∈ X} { η * (⟪v, x⟫_ℝ + f x) + (1 / 2) * ‖xBar - x‖ ^ 2 }`. -/
theorem primal_prox_three_point {X : Set E} {f : E → ℝ} (hf : ConvexOn ℝ X f)
    {η : ℝ} (hη : 0 ≤ η) {v xBar xCurr : E} (hxCurr : xCurr ∈ X)
    (hmin : IsMinOn (fun x ↦ η * (⟪v, x⟫_ℝ + f x) + (1 / 2) * ‖xBar - x‖ ^ 2) X xCurr)
    {x : E} (hx : x ∈ X) :
    η * (f xCurr - f x) ≤ ⟪η • v + xCurr - xBar, x - xCurr⟫_ℝ := by
  suffices h0 : 0 ≤ ⟪η • v + xCurr - xBar, x - xCurr⟫_ℝ - η * (f xCurr - f x) by linarith
  refine nonneg_of_forall_Ioo_add_mul (B := (1 / 2) * ‖x - xCurr‖ ^ 2) fun s hs0 hs1 ↦ ?_
  let xs := (1 - s) • xCurr + s • x
  have hxs_mem : xs ∈ X := hf.1 hxCurr hx (by linarith) hs0.le (sub_add_cancel 1 s)
  have hle : η * (⟪v, xCurr⟫_ℝ + f xCurr) + (1 / 2) * ‖xBar - xCurr‖ ^ 2 ≤
      η * (⟪v, xs⟫_ℝ + f xs) + (1 / 2) * ‖xBar - xs‖ ^ 2 := isMinOn_iff.1 hmin xs hxs_mem
  have hf_xs : f xs ≤ (1 - s) * f xCurr + s * f x := by
    simpa [smul_eq_mul] using hf.2 hxCurr hx (by linarith) hs0.le (sub_add_cancel 1 s)
  have hηf : η * f xs ≤ η * ((1 - s) * f xCurr + s * f x) := mul_le_mul_of_nonneg_left hf_xs hη
  have hv_xs : ⟪v, xs⟫_ℝ = (1 - s) * ⟪v, xCurr⟫_ℝ + s * ⟪v, x⟫_ℝ := by
    dsimp only [xs]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hnorm_xs : ‖xBar - xs‖ ^ 2 = ‖xBar - xCurr‖ ^ 2 -
      2 * s * ⟪xBar - xCurr, x - xCurr⟫_ℝ + s ^ 2 * ‖x - xCurr‖ ^ 2 := by
    have heq : xBar - xs = (xBar - xCurr) - s • (x - xCurr) := by
      dsimp only [xs]; module
    rw [heq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs0.le,
      mul_pow]
    ring
  have hinner_split : ⟪η • v + xCurr - xBar, x - xCurr⟫_ℝ =
      η * (⟪v, x⟫_ℝ - ⟪v, xCurr⟫_ℝ) - ⟪xBar - xCurr, x - xCurr⟫_ℝ := by
    rw [add_sub_assoc, inner_add_left, real_inner_smul_left, ← neg_sub xBar xCurr, inner_neg_left,
      inner_sub_right]
    ring
  have hmul_s : 0 ≤ s * ((⟪η • v + xCurr - xBar, x - xCurr⟫_ℝ - η * (f xCurr - f x)) +
      s * ((1 / 2) * ‖x - xCurr‖ ^ 2)) := by
    rw [hv_xs, hnorm_xs] at hle
    rw [hinner_split]
    nlinarith
  exact nonneg_of_mul_nonneg_right hmul_s hs0

/-- Linearized primal proximal variational inequality (`f = 0` specialization). -/
theorem primal_linearized_prox_vi {X : Set E} (hX : Convex ℝ X) {η : ℝ} (hη : 0 ≤ η)
    {v xBar xCurr : E} (hxCurr : xCurr ∈ X)
    (hmin : IsMinOn (fun x ↦ η * ⟪v, x⟫_ℝ + (1 / 2) * ‖xBar - x‖ ^ 2) X xCurr)
    {x : E} (hx : x ∈ X) :
    0 ≤ ⟪η • v + xCurr - xBar, x - xCurr⟫_ℝ := by
  have h := primal_prox_three_point (convexOn_const (0 : ℝ) hX) hη hxCurr
    (by simpa using hmin) hx
  simpa using h

/-- Dual double-prox three-point inequality for
`yCurr ∈ argmin_{y ∈ Y} { ⟪u, y⟫ + g y + (μ_d / 2) * ‖yTilde₀ - y‖^2 + (τ / 2) * ‖yPrev - y‖^2 }`.
-/
theorem dual_double_prox_three_point {Y : Set F} {g : F → ℝ} (hg : ConvexOn ℝ Y g)
    {μ_d τ : ℝ} {u yTilde₀ yPrev yCurr : F} (hyCurr : yCurr ∈ Y)
    (hmin : IsMinOn (fun y ↦ ⟪u, y⟫_ℝ + g y + (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
      (τ / 2) * ‖yPrev - y‖ ^ 2) Y yCurr)
    {y : F} (hy : y ∈ Y) :
    ⟪u, yCurr - y⟫_ℝ + (μ_d / 2) * ‖yTilde₀ - yCurr‖ ^ 2 - (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
        g yCurr - g y + ((μ_d + τ) / 2) * ‖yCurr - y‖ ^ 2 ≤
      (τ / 2) * ‖yPrev - y‖ ^ 2 - (τ / 2) * ‖yPrev - yCurr‖ ^ 2 := by
  suffices h0 : 0 ≤ (τ / 2) * ‖yPrev - y‖ ^ 2 - (τ / 2) * ‖yPrev - yCurr‖ ^ 2 -
      (⟪u, yCurr - y⟫_ℝ + (μ_d / 2) * ‖yTilde₀ - yCurr‖ ^ 2 - (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
        g yCurr - g y + ((μ_d + τ) / 2) * ‖yCurr - y‖ ^ 2) by linarith
  refine nonneg_of_forall_Ioo_add_mul (B := ((μ_d + τ) / 2) * ‖y - yCurr‖ ^ 2) fun s hs0 hs1 ↦ ?_
  let ys := (1 - s) • yCurr + s • y
  have hys_mem : ys ∈ Y := hg.1 hyCurr hy (by linarith) hs0.le (sub_add_cancel 1 s)
  have hle := isMinOn_iff.1 hmin ys hys_mem
  have hg_ys : g ys ≤ (1 - s) * g yCurr + s * g y := by
    simpa [smul_eq_mul] using hg.2 hyCurr hy (by linarith) hs0.le (sub_add_cancel 1 s)
  have hu_ys : ⟪u, ys⟫_ℝ - ⟪u, yCurr⟫_ℝ = -s * ⟪u, yCurr - y⟫_ℝ := by
    dsimp only [ys]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right]; ring
  have hquad (y₀ : F) : ‖y₀ - ys‖ ^ 2 - ‖y₀ - yCurr‖ ^ 2 =
      s * (‖y₀ - y‖ ^ 2 - ‖y₀ - yCurr‖ ^ 2 - ‖yCurr - y‖ ^ 2) + s ^ 2 * ‖y - yCurr‖ ^ 2 := by
    have heq : y₀ - ys = (y₀ - yCurr) - s • (y - yCurr) := by
      dsimp only [ys]; module
    have hcos : -2 * ⟪y₀ - yCurr, y - yCurr⟫_ℝ =
        ‖y₀ - y‖ ^ 2 - ‖y₀ - yCurr‖ ^ 2 - ‖yCurr - y‖ ^ 2 := by
      have h1 : y₀ - y = (y₀ - yCurr) - (y - yCurr) := by abel
      rw [h1, norm_sub_sq_real, norm_sub_rev yCurr y]; ring
    rw [heq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs0.le,
      mul_pow]
    nlinarith
  have hdiff : 0 ≤ (⟪u, ys⟫_ℝ - ⟪u, yCurr⟫_ℝ) + (g ys - g yCurr) +
      (μ_d / 2) * (‖yTilde₀ - ys‖ ^ 2 - ‖yTilde₀ - yCurr‖ ^ 2) +
      (τ / 2) * (‖yPrev - ys‖ ^ 2 - ‖yPrev - yCurr‖ ^ 2) := by
    change ⟪u, yCurr⟫_ℝ + g yCurr + (μ_d / 2) * ‖yTilde₀ - yCurr‖ ^ 2 +
        (τ / 2) * ‖yPrev - yCurr‖ ^ 2 ≤
        ⟪u, ys⟫_ℝ + g ys + (μ_d / 2) * ‖yTilde₀ - ys‖ ^ 2 +
        (τ / 2) * ‖yPrev - ys‖ ^ 2 at hle
    linarith
  rw [hu_ys, hquad yTilde₀, hquad yPrev] at hdiff
  have hmul_s : 0 ≤ s * (((τ / 2) * ‖yPrev - y‖ ^ 2 - (τ / 2) * ‖yPrev - yCurr‖ ^ 2 -
      (⟪u, yCurr - y⟫_ℝ + (μ_d / 2) * ‖yTilde₀ - yCurr‖ ^ 2 - (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
        g yCurr - g y + ((μ_d + τ) / 2) * ‖yCurr - y‖ ^ 2)) +
      s * (((μ_d + τ) / 2) * ‖y - yCurr‖ ^ 2)) := by
    nlinarith
  exact nonneg_of_mul_nonneg_right hmul_s hs0

/-- Exact quadratic expansion around `yCurr = (τ + μ_d)⁻¹ • (τ • yPrev - r)` when `τ + μ_d ≠ 0`.
-/
theorem quad_dual_prox_sub_eq {μ_d τ : ℝ} (hμτ : τ + μ_d ≠ 0) (r yPrev y : F) :
    let yCurr := (τ + μ_d)⁻¹ • (τ • yPrev - r)
    (⟪r, y⟫_ℝ + (μ_d / 2) * ‖y‖ ^ 2 + (τ / 2) * ‖yPrev - y‖ ^ 2) -
        (⟪r, yCurr⟫_ℝ + (μ_d / 2) * ‖yCurr‖ ^ 2 + (τ / 2) * ‖yPrev - yCurr‖ ^ 2) =
      ((μ_d + τ) / 2) * ‖yCurr - y‖ ^ 2 := by
  intro yCurr
  set d := y - yCurr
  have hy : y = yCurr + d := by dsimp only [d]; abel
  have hyPrev : yPrev - y = (yPrev - yCurr) - d := by dsimp only [d]; abel
  have hstat : r + μ_d • yCurr - τ • (yPrev - yCurr) = 0 := by
    have hmul : (τ + μ_d) • yCurr = τ • yPrev - r := smul_inv_smul₀ hμτ _
    calc r + μ_d • yCurr - τ • (yPrev - yCurr)
        = r + (τ + μ_d) • yCurr - τ • yPrev := by module
      _ = 0 := by rw [hmul]; abel
  have hlin : ⟪r, d⟫_ℝ + μ_d * ⟪yCurr, d⟫_ℝ - τ * ⟪yPrev - yCurr, d⟫_ℝ = 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← inner_sub_left,
      hstat, inner_zero_left]
  have hyCurr_d : yCurr - (yCurr + d) = -d := by abel
  have hn1 : ‖yCurr + d‖ ^ 2 = ‖yCurr‖ ^ 2 + 2 * ⟪yCurr, d⟫_ℝ + ‖d‖ ^ 2 :=
    norm_add_sq_real yCurr d
  have hn2 : ‖yPrev - (yCurr + d)‖ ^ 2 =
      ‖yPrev - yCurr‖ ^ 2 - 2 * ⟪yPrev - yCurr, d⟫_ℝ + ‖d‖ ^ 2 := by
    have heq : yPrev - (yCurr + d) = (yPrev - yCurr) - d := by abel
    rw [heq, norm_sub_sq_real]
  have hin : ⟪r, yCurr + d⟫_ℝ = ⟪r, yCurr⟫_ℝ + ⟪r, d⟫_ℝ := inner_add_right r yCurr d
  rw [hy, hyCurr_d, norm_neg, hn1, hn2, hin]
  linarith

/-- Exact unconstrained quadratic dual three-point equality for
`yCurr = (τ + μ_d)⁻¹ • (τ • yPrev - r)` when `τ + μ_d ≠ 0`. -/
theorem quad_dual_prox_three_point_eq {μ_d τ : ℝ} (hμτ : τ + μ_d ≠ 0) (r yPrev y : F) :
    let yCurr := (τ + μ_d)⁻¹ • (τ • yPrev - r)
    ⟪r, yCurr - y⟫_ℝ + (μ_d / 2) * ‖yCurr‖ ^ 2 - (μ_d / 2) * ‖y‖ ^ 2 +
        ((μ_d + τ) / 2) * ‖yCurr - y‖ ^ 2 =
      (τ / 2) * ‖yPrev - y‖ ^ 2 - (τ / 2) * ‖yPrev - yCurr‖ ^ 2 := by
  intro yCurr
  have h := quad_dual_prox_sub_eq hμτ r yPrev y
  dsimp only at h
  rw [inner_sub_right]
  linarith

/-- When `0 < μ_d + τ`, `yCurr = (τ + μ_d)⁻¹ • (τ • yPrev - r)` is the unique global minimizer on
`Set.univ` of `y ↦ ⟪r, y⟫_ℝ + (μ_d / 2) * ‖y‖ ^ 2 + (τ / 2) * ‖yPrev - y‖ ^ 2`. -/
theorem quad_dual_prox_isMinOn_iff {μ_d τ : ℝ} (hμτ : 0 < μ_d + τ) (r yPrev z : F) :
    IsMinOn (fun y ↦ ⟪r, y⟫_ℝ + (μ_d / 2) * ‖y‖ ^ 2 + (τ / 2) * ‖yPrev - y‖ ^ 2) Set.univ z ↔
      z = (τ + μ_d)⁻¹ • (τ • yPrev - r) := by
  set yCurr := (τ + μ_d)⁻¹ • (τ • yPrev - r)
  have hne : τ + μ_d ≠ 0 := by linarith
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hle := isMinOn_iff.1 hz yCurr (mem_univ yCurr)
    have heq := quad_dual_prox_sub_eq hne r yPrev z
    dsimp only at hle heq
    have hsq_le : ((μ_d + τ) / 2) * ‖yCurr - z‖ ^ 2 ≤ 0 := by linarith
    have hsq_zero : ‖yCurr - z‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_le (by positivity)) (sq_nonneg _)
    exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq_zero))).symm
  · rintro rfl
    refine isMinOn_iff.2 fun y _ ↦ ?_
    have heq := quad_dual_prox_sub_eq hne r yPrev y
    dsimp only at heq ⊢
    have hnn : 0 ≤ ((μ_d + τ) / 2) * ‖yCurr - y‖ ^ 2 := by positivity
    linarith

/-- ADMM `w`-subproblem variational optimality (inner-product form without completeness). -/
theorem admm_w_subproblem_optimality_inner {W : Set G} {gG : G → ℝ} (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d τ : ℝ}
    {xCurr : E} {yPrev : F} {wCurr : G} (hwCurr : wCurr ∈ W)
    (hmin : IsMinOn (fun w ↦ gG w + (τ + μ_d)⁻¹ *
      (-τ * ⟪yPrev, B w⟫_ℝ + (1 / 2) * ‖B w - K xCurr - b‖ ^ 2)) W wCurr)
    {w : G} (hw : w ∈ W) :
    let yCurr := (τ + μ_d)⁻¹ • (τ • yPrev - (B wCurr - K xCurr - b))
    0 ≤ gG w - gG wCurr - ⟪yCurr, B (w - wCurr)⟫_ℝ := by
  intro yCurr
  refine nonneg_of_forall_Ioo_add_mul
    (B := (τ + μ_d)⁻¹ * ((1 / 2) * ‖B (w - wCurr)‖ ^ 2)) fun s hs0 hs1 ↦ ?_
  let ws := (1 - s) • wCurr + s • w
  have hws_mem : ws ∈ W := hgG.1 hwCurr hw (by linarith) hs0.le (sub_add_cancel 1 s)
  have hle := isMinOn_iff.1 hmin ws hws_mem
  have hg_ws : gG ws ≤ (1 - s) * gG wCurr + s * gG w := by
    simpa [smul_eq_mul] using hgG.2 hwCurr hw (by linarith) hs0.le (sub_add_cancel 1 s)
  have hB_ws : B ws = B wCurr + s • B (w - wCurr) := by
    dsimp only [ws]; rw [map_add, map_smul, map_smul, map_sub]; module
  have hquad : (-τ * ⟪yPrev, B ws⟫_ℝ + (1 / 2) * ‖B ws - K xCurr - b‖ ^ 2) -
      (-τ * ⟪yPrev, B wCurr⟫_ℝ + (1 / 2) * ‖B wCurr - K xCurr - b‖ ^ 2) =
      s * (-⟪τ • yPrev - (B wCurr - K xCurr - b), B (w - wCurr)⟫_ℝ) +
        s ^ 2 * ((1 / 2) * ‖B (w - wCurr)‖ ^ 2) := by
    have hshift : B ws - K xCurr - b = (B wCurr - K xCurr - b) + s • B (w - wCurr) := by
      rw [hB_ws]; abel
    have h1' : ⟪yPrev, B ws⟫_ℝ = ⟪yPrev, B wCurr⟫_ℝ + s * ⟪yPrev, B (w - wCurr)⟫_ℝ := by
      rw [hB_ws, inner_add_right, real_inner_smul_right]
    have h2 : ‖B ws - K xCurr - b‖ ^ 2 = ‖B wCurr - K xCurr - b‖ ^ 2 +
        2 * s * ⟪B wCurr - K xCurr - b, B (w - wCurr)⟫_ℝ + s ^ 2 * ‖B (w - wCurr)‖ ^ 2 := by
      rw [hshift, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hs0.le, mul_pow]
      ring
    have h3 : ⟪τ • yPrev - (B wCurr - K xCurr - b), B (w - wCurr)⟫_ℝ =
        τ * ⟪yPrev, B (w - wCurr)⟫_ℝ - ⟪B wCurr - K xCurr - b, B (w - wCurr)⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left]
    rw [h1', h2, h3]; ring
  have hyCurr_inner : (τ + μ_d)⁻¹ * (-⟪τ • yPrev - (B wCurr - K xCurr - b), B (w - wCurr)⟫_ℝ) =
      -⟪yCurr, B (w - wCurr)⟫_ℝ := by
    dsimp only [yCurr]; rw [real_inner_smul_left]; ring
  have hdiff : 0 ≤ (gG ws - gG wCurr) + (τ + μ_d)⁻¹ *
      ((-τ * ⟪yPrev, B ws⟫_ℝ + (1 / 2) * ‖B ws - K xCurr - b‖ ^ 2) -
        (-τ * ⟪yPrev, B wCurr⟫_ℝ + (1 / 2) * ‖B wCurr - K xCurr - b‖ ^ 2)) := by
    change gG wCurr + (τ + μ_d)⁻¹ * (-τ * ⟪yPrev, B wCurr⟫_ℝ +
        (1 / 2) * ‖B wCurr - K xCurr - b‖ ^ 2) ≤
        gG ws + (τ + μ_d)⁻¹ * (-τ * ⟪yPrev, B ws⟫_ℝ + (1 / 2) * ‖B ws - K xCurr - b‖ ^ 2) at hle
    linarith
  rw [hquad] at hdiff
  have hmul_s : 0 ≤ s * ((gG w - gG wCurr - ⟪yCurr, B (w - wCurr)⟫_ℝ) +
      s * ((τ + μ_d)⁻¹ * ((1 / 2) * ‖B (w - wCurr)‖ ^ 2))) := by
    nlinarith [hyCurr_inner]
  exact nonneg_of_mul_nonneg_right hmul_s hs0

/-- ADMM `w`-subproblem variational optimality written with `ContinuousLinearMap.adjoint B`. -/
theorem admm_w_subproblem_optimality [CompleteSpace F] [CompleteSpace G]
    {W : Set G} {gG : G → ℝ} (hgG : ConvexOn ℝ W gG)
    {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F} {μ_d τ : ℝ}
    {xCurr : E} {yPrev : F} {wCurr : G} (hwCurr : wCurr ∈ W)
    (hmin : IsMinOn (fun w ↦ gG w + (τ + μ_d)⁻¹ *
      (-τ * ⟪yPrev, B w⟫_ℝ + (1 / 2) * ‖B w - K xCurr - b‖ ^ 2)) W wCurr)
    {w : G} (hw : w ∈ W) :
    let yCurr := (τ + μ_d)⁻¹ • (τ • yPrev - (B wCurr - K xCurr - b))
    0 ≤ gG w - gG wCurr - ⟪(ContinuousLinearMap.adjoint B) yCurr, w - wCurr⟫_ℝ := by
  intro yCurr
  have h := admm_w_subproblem_optimality_inner hgG hwCurr hmin hw
  simpa only [ContinuousLinearMap.adjoint_inner_left] using h

private lemma convexOn_linear_inner (S : Set E) (hS : Convex ℝ S) (v : E) :
    ConvexOn ℝ S (fun x ↦ ⟪v, x⟫_ℝ) :=
  (innerSL ℝ v).toLinearMap.convexOn hS

private lemma strongConvexOn_half_norm_sub_sq {S : Set E} (hS : Convex ℝ S) (c : ℝ) (x₀ : E) :
    StrongConvexOn S c (fun x ↦ (c / 2) * ‖x₀ - x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x ↦ (c / 2) * ‖x₀ - x‖ ^ 2 - c / 2 * ‖x‖ ^ 2) =
      fun x ↦ (c / 2) * ‖x₀‖ ^ 2 + ⟪(-c) • x₀, x⟫_ℝ := by
    ext x; rw [norm_sub_sq_real, real_inner_smul_left]; ring
  rw [heq]
  exact (convexOn_const _ hS).add (convexOn_linear_inner S hS ((-c) • x₀))

/-- Existence and uniqueness of the primal proximal subproblem minimizer on a nonempty closed
convex set `X` in a complete real inner product space (`0 ≤ η`). -/
theorem existsUnique_primalProx_isMinOn [CompleteSpace E] {X : Set E} (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) {f : E → ℝ} (hf_conv : ConvexOn ℝ X f)
    (hf_lsc : LowerSemicontinuousOn f X) {η : ℝ} (hη : 0 ≤ η) (v xBar : E) :
    ∃! xStar : E, xStar ∈ X ∧
      IsMinOn (fun x ↦ η * (⟪v, x⟫_ℝ + f x) + (1 / 2) * ‖xBar - x‖ ^ 2) X xStar := by
  have hlin_conv : ConvexOn ℝ X (fun x ↦ η * (⟪v, x⟫_ℝ + f x)) :=
    ((convexOn_linear_inner X hf_conv.1 v).add hf_conv).smul hη
  have hsc : StrongConvexOn X 1
      (fun x ↦ η * (⟪v, x⟫_ℝ + f x) + (1 / 2) * ‖xBar - x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun x ↦ (η * (⟪v, x⟫_ℝ + f x) + (1 / 2) * ‖xBar - x‖ ^ 2) - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ η * (⟪v, x⟫_ℝ + f x) + ((1 / 2) * ‖xBar‖ ^ 2 + ⟪(-1 : ℝ) • xBar, x⟫_ℝ) := by
      ext x; rw [norm_sub_sq_real, real_inner_smul_left]; ring
    rw [heq]
    exact hlin_conv.add ((convexOn_const _ hf_conv.1).add
      (convexOn_linear_inner X hf_conv.1 ((-1 : ℝ) • xBar)))
  have hlsc : LowerSemicontinuousOn
      (fun x ↦ η * (⟪v, x⟫_ℝ + f x) + (1 / 2) * ‖xBar - x‖ ^ 2) X := by
    have hcont1 : ContinuousOn (fun x ↦ ⟪v, x⟫_ℝ) X := (by fun_prop : Continuous _).continuousOn
    have hcont2 : ContinuousOn (fun x ↦ (1 / 2) * ‖xBar - x‖ ^ 2) X :=
      (by fun_prop : Continuous _).continuousOn
    have hlsc12 : LowerSemicontinuousOn (fun x ↦ η * (⟪v, x⟫_ℝ + f x)) X := by
      have hsum : LowerSemicontinuousOn (fun x ↦ ⟪v, x⟫_ℝ + f x) X :=
        hcont1.lowerSemicontinuousOn.add hf_lsc
      rcases hη.eq_or_lt with rfl | hη_pos
      · simpa using continuousOn_const.lowerSemicontinuousOn
      · intro x hx a ha
        have hlt : a / η < ⟪v, x⟫_ℝ + f x := (div_lt_iff₀' hη_pos).2 (by simpa using ha)
        filter_upwards [hsum x hx (a / η) hlt] with y hy
        exact (div_lt_iff₀' hη_pos).1 hy
    exact hlsc12.add hcont2.lowerSemicontinuousOn
  exact PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed hX_closed hX_ne
    zero_lt_one hsc hlsc

/-- Existence and uniqueness of the dual double-prox subproblem minimizer on a nonempty closed
convex set `Y` in a complete real inner product space (`0 < μ_d + τ`). -/
theorem existsUnique_dualDoubleProx_isMinOn [CompleteSpace F] {Y : Set F}
    (hY_closed : IsClosed Y) (hY_ne : Y.Nonempty) {g : F → ℝ} (hg_conv : ConvexOn ℝ Y g)
    (hg_lsc : LowerSemicontinuousOn g Y) {μ_d τ : ℝ} (hμτ : 0 < μ_d + τ)
    (u yTilde₀ yPrev : F) :
    ∃! yStar : F, yStar ∈ Y ∧
      IsMinOn (fun y ↦ ⟪u, y⟫_ℝ + g y + (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
        (τ / 2) * ‖yPrev - y‖ ^ 2) Y yStar := by
  have hsc : StrongConvexOn Y (μ_d + τ)
      (fun y ↦ ⟪u, y⟫_ℝ + g y + (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 + (τ / 2) * ‖yPrev - y‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun y ↦ (⟪u, y⟫_ℝ + g y + (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
          (τ / 2) * ‖yPrev - y‖ ^ 2) - (μ_d + τ) / 2 * ‖y‖ ^ 2) =
        fun y ↦ g y + (((μ_d / 2) * ‖yTilde₀‖ ^ 2 + (τ / 2) * ‖yPrev‖ ^ 2) +
          ⟪u - μ_d • yTilde₀ - τ • yPrev, y⟫_ℝ) := by
      ext y
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left]
      ring
    rw [heq]
    exact hg_conv.add ((convexOn_const _ hg_conv.1).add (convexOn_linear_inner Y hg_conv.1 _))
  have hlsc : LowerSemicontinuousOn (fun y ↦ ⟪u, y⟫_ℝ + g y + (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
      (τ / 2) * ‖yPrev - y‖ ^ 2) Y := by
    have hc1 : ContinuousOn (fun y ↦ ⟪u, y⟫_ℝ) Y := (by fun_prop : Continuous _).continuousOn
    have hc2 : ContinuousOn (fun y ↦ (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
        (τ / 2) * ‖yPrev - y‖ ^ 2) Y := (by fun_prop : Continuous _).continuousOn
    have hsum : (fun y ↦ ⟪u, y⟫_ℝ + g y + (μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
          (τ / 2) * ‖yPrev - y‖ ^ 2) =
        fun y ↦ (⟪u, y⟫_ℝ + g y) + ((μ_d / 2) * ‖yTilde₀ - y‖ ^ 2 +
          (τ / 2) * ‖yPrev - y‖ ^ 2) := by ext y; ring
    rw [hsum]
    exact (hc1.lowerSemicontinuousOn.add hg_lsc).add hc2.lowerSemicontinuousOn
  exact PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed hY_closed hY_ne
    hμτ hsc hlsc

/-- Existence and uniqueness of the ADMM `w`-subproblem minimizer when `B` is bounded below
(`m * ‖u‖ ≤ ‖B u‖` with `0 < m`) and `0 < τ + μ_d`. -/
theorem existsUnique_admmWSubproblem_isMinOn_of_coercive [CompleteSpace G] {W : Set G}
    (hW_closed : IsClosed W) (hW_ne : W.Nonempty) {gG : G → ℝ} (hgG_conv : ConvexOn ℝ W gG)
    (hgG_lsc : LowerSemicontinuousOn gG W) {K : E →L[ℝ] F} {B : G →L[ℝ] F} {b : F}
    {m : ℝ} (hm : 0 < m) (hB : ∀ u : G, m * ‖u‖ ≤ ‖B u‖)
    {μ_d τ : ℝ} (hτμ : 0 < τ + μ_d) (xCurr : E) (yPrev : F) :
    ∃! wStar : G, wStar ∈ W ∧
      IsMinOn (fun w ↦ gG w + (τ + μ_d)⁻¹ *
        (-τ * ⟪yPrev, B w⟫_ℝ + (1 / 2) * ‖B w - K xCurr - b‖ ^ 2)) W wStar := by
  let μW := (τ + μ_d)⁻¹ * m ^ 2
  have hμW : 0 < μW := by positivity
  have hsc : StrongConvexOn W μW (fun w ↦ gG w + (τ + μ_d)⁻¹ *
      (-τ * ⟪yPrev, B w⟫_ℝ + (1 / 2) * ‖B w - K xCurr - b‖ ^ 2)) := by
    refine ⟨hgG_conv.1, fun w₁ hw₁ w₂ hw₂ p q hp hq hpq ↦ ?_⟩
    have hg := hgG_conv.2 hw₁ hw₂ hp hq hpq
    simp only [smul_eq_mul] at hg ⊢
    have hBw : B (p • w₁ + q • w₂) - K xCurr - b =
        p • (B w₁ - K xCurr - b) + q • (B w₂ - K xCurr - b) := by
      rw [map_add, map_smul, map_smul]
      calc p • B w₁ + q • B w₂ - K xCurr - b
          = p • B w₁ + q • B w₂ - (p + q) • K xCurr - (p + q) • b := by
              rw [hpq, one_smul, one_smul]
        _ = p • (B w₁ - K xCurr - b) + q • (B w₂ - K xCurr - b) := by module
    have hnorm := norm_combo_sq hpq (B w₁ - K xCurr - b) (B w₂ - K xCurr - b)
    have hsub : (B w₁ - K xCurr - b) - (B w₂ - K xCurr - b) = B (w₁ - w₂) := by
      rw [map_sub]; abel
    have hB_sq : m ^ 2 * ‖w₁ - w₂‖ ^ 2 ≤ ‖B (w₁ - w₂)‖ ^ 2 := by
      have h1 := hB (w₁ - w₂)
      have hnn : 0 ≤ m * ‖w₁ - w₂‖ := mul_nonneg hm.le (norm_nonneg _)
      have hsq : (m * ‖w₁ - w₂‖) ^ 2 ≤ ‖B (w₁ - w₂)‖ ^ 2 :=
        sq_le_sq' (by linarith [hnn, norm_nonneg (B (w₁ - w₂))]) h1
      linarith
    have hlin : ⟪yPrev, B (p • w₁ + q • w₂)⟫_ℝ = p * ⟪yPrev, B w₁⟫_ℝ + q * ⟪yPrev, B w₂⟫_ℝ := by
      rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
    have hpq_nn : 0 ≤ (τ + μ_d)⁻¹ * (p * q / 2) := by positivity
    have hpen_le := mul_le_mul_of_nonneg_left hB_sq hpq_nn
    rw [hBw, hnorm, hsub, hlin]
    dsimp only [μW]
    have hpen_le' : (τ + μ_d)⁻¹ * (p * q / 2 * (m ^ 2 * ‖w₁ - w₂‖ ^ 2)) ≤
        (τ + μ_d)⁻¹ * (p * q / 2 * ‖B (w₁ - w₂)‖ ^ 2) := by
      calc (τ + μ_d)⁻¹ * (p * q / 2 * (m ^ 2 * ‖w₁ - w₂‖ ^ 2))
          = (τ + μ_d)⁻¹ * (p * q / 2) * (m ^ 2 * ‖w₁ - w₂‖ ^ 2) := by ring
        _ ≤ (τ + μ_d)⁻¹ * (p * q / 2) * ‖B (w₁ - w₂)‖ ^ 2 := hpen_le
        _ = (τ + μ_d)⁻¹ * (p * q / 2 * ‖B (w₁ - w₂)‖ ^ 2) := by ring
    change gG (p • w₁ + q • w₂) + (τ + μ_d)⁻¹ * (-τ * (p * ⟪yPrev, B w₁⟫_ℝ + q * ⟪yPrev, B w₂⟫_ℝ) +
        1 / 2 * (p * ‖B w₁ - K xCurr - b‖ ^ 2 + q * ‖B w₂ - K xCurr - b‖ ^ 2 -
          p * q * ‖B (w₁ - w₂)‖ ^ 2)) ≤
        p * (gG w₁ + (τ + μ_d)⁻¹ * (-τ * ⟪yPrev, B w₁⟫_ℝ + 1 / 2 * ‖B w₁ - K xCurr - b‖ ^ 2)) +
        q * (gG w₂ + (τ + μ_d)⁻¹ * (-τ * ⟪yPrev, B w₂⟫_ℝ + 1 / 2 * ‖B w₂ - K xCurr - b‖ ^ 2)) -
        p * q * (((τ + μ_d)⁻¹ * m ^ 2) / 2 * ‖w₁ - w₂‖ ^ 2)
    linarith
  have hlsc : LowerSemicontinuousOn (fun w ↦ gG w + (τ + μ_d)⁻¹ *
      (-τ * ⟪yPrev, B w⟫_ℝ + (1 / 2) * ‖B w - K xCurr - b‖ ^ 2)) W :=
    hgG_lsc.add ((by fun_prop : Continuous _).continuousOn.lowerSemicontinuousOn)
  exact PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed hW_closed hW_ne
    hμW hsc hlsc

/-- Shared primal prox-center recurrence inequality at `t = 2` (`β₁ = 0`, `0 ≤ η 2`,
`η₂ ≤ (1 - β) * η₁`), used identically in AC-PDHG, AC-ADMM, AC-APDHG (`φ = 0`), and
AC-AADMM (`φ = 0`). -/
theorem primal_prox_center_step_two {φ : E → ℝ} {η : ℕ → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (hη₁ : 0 < η 1) (hη₂ : 0 ≤ η 2) (hη₂_le : η 2 ≤ (1 - β) * η 1)
    {d x xBar : ℕ → E}
    (hbar₁ : xBar 1 = xBar 0)
    (hbar₂ : xBar 2 = (1 - β) • xBar 1 + β • x 2)
    (hvi₁ : η 1 * (φ (x 1) - φ (x 2)) ≤ ⟪η 1 • d 0 + x 1 - xBar 0, x 2 - x 1⟫_ℝ)
    {xRef : E}
    (hvi₂ : η 2 * (φ (x 2) - φ xRef) ≤ ⟪η 2 • d 1 + x 2 - xBar 1, xRef - x 2⟫_ℝ) :
    η 2 * ⟪d 1, x 1 - xRef⟫_ℝ + η 2 * (φ (x 1) - φ xRef) +
        (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) +
        (1 / (2 * β)) * ‖xBar 2 - xRef‖ ^ 2 ≤
      (1 / (2 * β)) * ‖xBar 1 - xRef‖ ^ 2 + η 2 * ⟪d 1 - d 0, x 1 - x 2⟫_ℝ -
        (1 / 2) * ‖x 2 - xBar 1‖ ^ 2 := by
  have hscale : η 2 * (φ (x 1) - φ (x 2)) ≤
      ⟪η 2 • d 0 + (η 2 / η 1) • (x 1 - xBar 1), x 2 - x 1⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hvi₁ (div_nonneg hη₂ hη₁.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hη₁.ne', ← real_inner_smul_left] at hmul
    have heq : (η 2 / η 1) • (η 1 • d 0 + x 1 - xBar 0) =
        η 2 • d 0 + (η 2 / η 1) • (x 1 - xBar 1) := by
      rw [← hbar₁, add_sub_assoc, smul_add, smul_smul, div_mul_cancel₀ _ hη₁.ne']
    rwa [heq] at hmul
  have hsum : η 2 * (φ (x 1) - φ xRef) ≤
      η 2 * ⟪d 1, xRef - x 1⟫_ℝ + η 2 * ⟪d 1 - d 0, x 1 - x 2⟫_ℝ +
        ⟪x 2 - xBar 1, xRef - x 2⟫_ℝ + (η 2 / η 1) * ⟪x 1 - xBar 1, x 2 - x 1⟫_ℝ := by
    have hs := add_le_add hscale hvi₂
    have h1 : ⟪η 2 • d 0 + (η 2 / η 1) • (x 1 - xBar 1), x 2 - x 1⟫_ℝ =
        η 2 * ⟪d 0, x 2 - x 1⟫_ℝ + (η 2 / η 1) * ⟪x 1 - xBar 1, x 2 - x 1⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h2 : ⟪η 2 • d 1 + x 2 - xBar 1, xRef - x 2⟫_ℝ =
        η 2 * ⟪d 1, xRef - x 2⟫_ℝ + ⟪x 2 - xBar 1, xRef - x 2⟫_ℝ := by
      rw [add_sub_assoc, inner_add_left, real_inner_smul_left]
    have hd : η 2 * ⟪d 0, x 2 - x 1⟫_ℝ + η 2 * ⟪d 1, xRef - x 2⟫_ℝ =
        η 2 * ⟪d 1, xRef - x 1⟫_ℝ + η 2 * ⟪d 1 - d 0, x 1 - x 2⟫_ℝ := by
      have hxRef : xRef - x 2 = (xRef - x 1) - (x 2 - x 1) := by abel
      have hx12 : x 2 - x 1 = -(x 1 - x 2) := by abel
      have hsub : ⟪d 1, xRef - x 2⟫_ℝ = ⟪d 1, xRef - x 1⟫_ℝ - ⟪d 1, x 2 - x 1⟫_ℝ := by
        rw [hxRef, inner_sub_right]
      have hdsub : ⟪d 1 - d 0, x 1 - x 2⟫_ℝ = ⟪d 1, x 1 - x 2⟫_ℝ - ⟪d 0, x 1 - x 2⟫_ℝ :=
        inner_sub_left _ _ _
      have hneg1 : ⟪d 1, x 2 - x 1⟫_ℝ = -⟪d 1, x 1 - x 2⟫_ℝ := by
        rw [hx12, inner_neg_right]
      have hneg0 : ⟪d 0, x 2 - x 1⟫_ℝ = -⟪d 0, x 1 - x 2⟫_ℝ := by
        rw [hx12, inner_neg_right]
      rw [hsub, hdsub, hneg1, hneg0]; ring
    linarith
  have hcos1 := two_mul_inner_sub_eq_norm_sq (x 2) (xBar 1) xRef
  have hcos2 := two_mul_inner_sub_eq_norm_sq (x 1) (xBar 1) (x 2)
  have hnorm2 := norm_sub_sq_of_prox_center hbar₂ hβ0.ne' xRef
  have hneg : -(xRef - x 1) = x 1 - xRef := by abel
  have hinner_rev : ⟪d 1, xRef - x 1⟫_ℝ = -⟪d 1, x 1 - xRef⟫_ℝ := by
    rw [← hneg, inner_neg_right, neg_neg]
  have hcoef : (1 / 2) + (1 - β) / 2 - η 2 / (2 * η 1) ≥ 1 / 2 := by
    have hdiv : η 2 / η 1 ≤ 1 - β := (div_le_iff₀ hη₁).2 hη₂_le
    have hhalf : η 2 / (2 * η 1) = (η 2 / η 1) / 2 := by ring
    linarith
  have hdrop : (1 / 2) * ‖x 2 - xBar 1‖ ^ 2 ≤
      ((1 / 2) + (1 - β) / 2 - η 2 / (2 * η 1)) * ‖x 2 - xBar 1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hcos2_mul : (η 2 / η 1) * ⟪x 1 - xBar 1, x 2 - x 1⟫_ℝ =
      (η 2 / (2 * η 1)) * (‖xBar 1 - x 2‖ ^ 2 - ‖x 1 - xBar 1‖ ^ 2 - ‖x 1 - x 2‖ ^ 2) := by
    calc (η 2 / η 1) * ⟪x 1 - xBar 1, x 2 - x 1⟫_ℝ
        = (η 2 / (2 * η 1)) * (2 * ⟪x 1 - xBar 1, x 2 - x 1⟫_ℝ) := by ring
      _ = (η 2 / (2 * η 1)) * (‖xBar 1 - x 2‖ ^ 2 - ‖x 1 - xBar 1‖ ^ 2 - ‖x 1 - x 2‖ ^ 2) := by
          rw [hcos2]
  have hcos1_half : ⟪x 2 - xBar 1, xRef - x 2⟫_ℝ =
      (1 / 2) * (‖xBar 1 - xRef‖ ^ 2 - ‖x 2 - xBar 1‖ ^ 2 - ‖x 2 - xRef‖ ^ 2) := by
    rw [← hcos1]; ring
  have hnorm2_half : (1 / 2) * ‖x 2 - xRef‖ ^ 2 =
      (1 / (2 * β)) * ‖xBar 2 - xRef‖ ^ 2 - ((1 - β) / (2 * β)) * ‖xBar 1 - xRef‖ ^ 2 +
        ((1 - β) / 2) * ‖x 2 - xBar 1‖ ^ 2 := by
    calc (1 / 2) * ‖x 2 - xRef‖ ^ 2
        = (1 / 2) * ((1 / β) * ‖xBar 2 - xRef‖ ^ 2 - ((1 - β) / β) * ‖xBar 1 - xRef‖ ^ 2 +
            (1 - β) * ‖x 2 - xBar 1‖ ^ 2) := by rw [hnorm2]
      _ = (1 / (2 * β)) * ‖xBar 2 - xRef‖ ^ 2 - ((1 - β) / (2 * β)) * ‖xBar 1 - xRef‖ ^ 2 +
            ((1 - β) / 2) * ‖x 2 - xBar 1‖ ^ 2 := by ring
  have hbal : 1 / 2 + (1 - β) / (2 * β) = 1 / (2 * β) := by field_simp [hβ0.ne']; ring
  have hrev1 : ‖xBar 1 - x 2‖ = ‖x 2 - xBar 1‖ := norm_sub_rev _ _
  have hrev2 : ‖x 1 - x 2‖ = ‖x 2 - x 1‖ := norm_sub_rev _ _
  rw [hinner_rev, hcos1_half, hcos2_mul] at hsum
  have hhalf_eq : (1 / 2) * (‖xBar 1 - xRef‖ ^ 2 - ‖x 2 - xBar 1‖ ^ 2 - ‖x 2 - xRef‖ ^ 2) =
      (1 / 2) * ‖xBar 1 - xRef‖ ^ 2 - (1 / 2) * ‖x 2 - xBar 1‖ ^ 2 -
        (1 / 2) * ‖x 2 - xRef‖ ^ 2 := by ring
  rw [hhalf_eq, hnorm2_half, hrev1, hrev2] at hsum
  have hdist2 : (η 2 / (2 * η 1)) * (‖x 2 - xBar 1‖ ^ 2 - ‖x 1 - xBar 1‖ ^ 2 - ‖x 2 - x 1‖ ^ 2) =
      (η 2 / (2 * η 1)) * ‖x 2 - xBar 1‖ ^ 2 -
        (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) := by ring
  have hdist1 : (1 / 2) * ‖xBar 1 - xRef‖ ^ 2 - (1 / 2) * ‖x 2 - xBar 1‖ ^ 2 -
      ((1 / (2 * β)) * ‖xBar 2 - xRef‖ ^ 2 - ((1 - β) / (2 * β)) * ‖xBar 1 - xRef‖ ^ 2 +
        ((1 - β) / 2) * ‖x 2 - xBar 1‖ ^ 2) =
      ((1 / 2) + (1 - β) / (2 * β)) * ‖xBar 1 - xRef‖ ^ 2 - (1 / (2 * β)) * ‖xBar 2 - xRef‖ ^ 2 -
        (1 / 2 + (1 - β) / 2) * ‖x 2 - xBar 1‖ ^ 2 := by ring
  rw [hdist1, hbal, hdist2] at hsum
  have hsub_coef : (1 / 2 + (1 - β) / 2) * ‖x 2 - xBar 1‖ ^ 2 -
      (η 2 / (2 * η 1)) * ‖x 2 - xBar 1‖ ^ 2 =
      ((1 / 2) + (1 - β) / 2 - η 2 / (2 * η 1)) * ‖x 2 - xBar 1‖ ^ 2 := by ring
  linarith

/-- Shared primal prox-center recurrence inequality for `t ≥ 3` (`β_{t-1} = β_t = β ∈ (0, 1)`,
`0 < η_{t-1}`, `0 ≤ η_t ≤ 2 * (1 - β)^2 * η_{t-1}`). -/
theorem primal_prox_center_step_ge_three {φ : E → ℝ} {η : ℕ → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {t : ℕ}
    (hη_prev : 0 < η (t - 1)) (hη_curr : 0 ≤ η t)
    (hη_le : η t ≤ 2 * (1 - β) ^ 2 * η (t - 1))
    {d x xBar : ℕ → E}
    (hbar_prev : xBar (t - 1) = (1 - β) • xBar (t - 2) + β • x (t - 1))
    (hbar_curr : xBar t = (1 - β) • xBar (t - 1) + β • x t)
    (hvi_prev : η (t - 1) * (φ (x (t - 1)) - φ (x t)) ≤
      ⟪η (t - 1) • d (t - 2) + x (t - 1) - xBar (t - 2), x t - x (t - 1)⟫_ℝ)
    {xRef : E}
    (hvi_curr : η t * (φ (x t) - φ xRef) ≤
      ⟪η t • d (t - 1) + x t - xBar (t - 1), xRef - x t⟫_ℝ) :
    η t * ⟪d (t - 1), x (t - 1) - xRef⟫_ℝ + η t * (φ (x (t - 1)) - φ xRef) +
        (1 / (2 * β)) * ‖xBar t - xRef‖ ^ 2 ≤
      (1 / (2 * β)) * ‖xBar (t - 1) - xRef‖ ^ 2 +
        η t * ⟪d (t - 1) - d (t - 2), x (t - 1) - x t⟫_ℝ - (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 := by
  have h1β : 1 - β ≠ 0 := by linarith
  have h1β_pos : 0 < 1 - β := by linarith
  have hrescale := sub_xBar_prev_eq_inv_one_sub_smul hbar_prev h1β
  have hscale : η t * (φ (x (t - 1)) - φ (x t)) ≤
      ⟪η t • d (t - 2) + (η t / (η (t - 1) * (1 - β))) • (x (t - 1) - xBar (t - 1)),
        x t - x (t - 1)⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hvi_prev (div_nonneg hη_curr hη_prev.le)
    have hmul' : η t * (φ (x (t - 1)) - φ (x t)) ≤
        ⟪(η t / η (t - 1)) • (η (t - 1) • d (t - 2) + x (t - 1) - xBar (t - 2)),
          x t - x (t - 1)⟫_ℝ := by
      rw [real_inner_smul_left]
      calc η t * (φ (x (t - 1)) - φ (x t))
          = (η t / η (t - 1)) * (η (t - 1) * (φ (x (t - 1)) - φ (x t))) := by
              field_simp [hη_prev.ne']
        _ ≤ (η t / η (t - 1)) *
              ⟪η (t - 1) • d (t - 2) + x (t - 1) - xBar (t - 2), x t - x (t - 1)⟫_ℝ := hmul
    have heq : (η t / η (t - 1)) • (η (t - 1) • d (t - 2) + x (t - 1) - xBar (t - 2)) =
        η t • d (t - 2) + (η t / (η (t - 1) * (1 - β))) • (x (t - 1) - xBar (t - 1)) := by
      rw [add_sub_assoc, hrescale, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hη_prev.ne']
      congr 2; field_simp [hη_prev.ne', h1β]
    rwa [heq] at hmul'
  have hsum : η t * (φ (x (t - 1)) - φ xRef) ≤
      η t * ⟪d (t - 1), xRef - x (t - 1)⟫_ℝ +
        η t * ⟪d (t - 1) - d (t - 2), x (t - 1) - x t⟫_ℝ +
        ⟪x t - xBar (t - 1), xRef - x t⟫_ℝ +
        (η t / (η (t - 1) * (1 - β))) * ⟪x (t - 1) - xBar (t - 1), x t - x (t - 1)⟫_ℝ := by
    have hs := add_le_add hscale hvi_curr
    have h1 : ⟪η t • d (t - 2) + (η t / (η (t - 1) * (1 - β))) • (x (t - 1) - xBar (t - 1)),
          x t - x (t - 1)⟫_ℝ =
        η t * ⟪d (t - 2), x t - x (t - 1)⟫_ℝ +
          (η t / (η (t - 1) * (1 - β))) * ⟪x (t - 1) - xBar (t - 1), x t - x (t - 1)⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h2 : ⟪η t • d (t - 1) + x t - xBar (t - 1), xRef - x t⟫_ℝ =
        η t * ⟪d (t - 1), xRef - x t⟫_ℝ + ⟪x t - xBar (t - 1), xRef - x t⟫_ℝ := by
      rw [add_sub_assoc, inner_add_left, real_inner_smul_left]
    have hd : η t * ⟪d (t - 2), x t - x (t - 1)⟫_ℝ + η t * ⟪d (t - 1), xRef - x t⟫_ℝ =
        η t * ⟪d (t - 1), xRef - x (t - 1)⟫_ℝ +
          η t * ⟪d (t - 1) - d (t - 2), x (t - 1) - x t⟫_ℝ := by
      have hx12 : x t - x (t - 1) = -(x (t - 1) - x t) := by abel
      have hxRef : xRef - x t = (xRef - x (t - 1)) - (x t - x (t - 1)) := by abel
      have hsub : ⟪d (t - 1), xRef - x t⟫_ℝ =
          ⟪d (t - 1), xRef - x (t - 1)⟫_ℝ - ⟪d (t - 1), x t - x (t - 1)⟫_ℝ := by
        rw [hxRef, inner_sub_right]
      have hdsub : ⟪d (t - 1) - d (t - 2), x (t - 1) - x t⟫_ℝ =
          ⟪d (t - 1), x (t - 1) - x t⟫_ℝ - ⟪d (t - 2), x (t - 1) - x t⟫_ℝ :=
        inner_sub_left _ _ _
      have hneg1 : ⟪d (t - 1), x t - x (t - 1)⟫_ℝ = -⟪d (t - 1), x (t - 1) - x t⟫_ℝ := by
        rw [hx12, inner_neg_right]
      have hneg0 : ⟪d (t - 2), x t - x (t - 1)⟫_ℝ = -⟪d (t - 2), x (t - 1) - x t⟫_ℝ := by
        rw [hx12, inner_neg_right]
      rw [hsub, hdsub, hneg1, hneg0]; ring
    linarith
  have hcos1 := two_mul_inner_sub_eq_norm_sq (x t) (xBar (t - 1)) xRef
  have hcos2 := two_mul_inner_sub_eq_norm_sq (x (t - 1)) (xBar (t - 1)) (x t)
  have hnorm2 := norm_sub_sq_of_prox_center hbar_curr hβ0.ne' xRef
  have htri := half_norm_sub_sq_le_add_norm_sub_sq (x t) (x (t - 1)) (xBar (t - 1))
  have htri_scaled : (η t / (4 * η (t - 1) * (1 - β))) * ‖x t - xBar (t - 1)‖ ^ 2 ≤
      (η t / (2 * η (t - 1) * (1 - β))) *
        (‖x (t - 1) - xBar (t - 1)‖ ^ 2 + ‖x t - x (t - 1)‖ ^ 2) := by
    have hnn : 0 ≤ η t / (2 * η (t - 1) * (1 - β)) := by positivity
    have heq_l : (η t / (4 * η (t - 1) * (1 - β))) * ‖x t - xBar (t - 1)‖ ^ 2 =
        (η t / (2 * η (t - 1) * (1 - β))) * ((1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2) := by
      field_simp [hη_prev.ne', h1β]; ring
    rw [heq_l]
    exact mul_le_mul_of_nonneg_left htri hnn
  have hcoef : 1 / 2 ≤ 1 / 2 + (1 - β) / 2 - η t / (4 * η (t - 1) * (1 - β)) := by
    have hdiv : η t / (4 * η (t - 1) * (1 - β)) ≤ (1 - β) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc η t ≤ 2 * (1 - β) ^ 2 * η (t - 1) := hη_le
        _ = (1 - β) / 2 * (4 * η (t - 1) * (1 - β)) := by ring
    linarith
  have hdrop : (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 ≤
      (1 / 2 + (1 - β) / 2 - η t / (4 * η (t - 1) * (1 - β))) * ‖x t - xBar (t - 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hneg : -(xRef - x (t - 1)) = x (t - 1) - xRef := by abel
  have hinner_rev : ⟪d (t - 1), xRef - x (t - 1)⟫_ℝ = -⟪d (t - 1), x (t - 1) - xRef⟫_ℝ := by
    rw [← hneg, inner_neg_right, neg_neg]
  have hcos2_mul : (η t / (η (t - 1) * (1 - β))) * ⟪x (t - 1) - xBar (t - 1), x t - x (t - 1)⟫_ℝ =
      (η t / (2 * η (t - 1) * (1 - β))) *
        (‖xBar (t - 1) - x t‖ ^ 2 - ‖x (t - 1) - xBar (t - 1)‖ ^ 2 -
          ‖x (t - 1) - x t‖ ^ 2) := by
    rw [← hcos2]; field_simp [hη_prev.ne', h1β]
  have hcos1_half : ⟪x t - xBar (t - 1), xRef - x t⟫_ℝ =
      (1 / 2) * (‖xBar (t - 1) - xRef‖ ^ 2 - ‖x t - xBar (t - 1)‖ ^ 2 - ‖x t - xRef‖ ^ 2) := by
    rw [← hcos1]; ring
  have hnorm2_half : (1 / 2) * ‖x t - xRef‖ ^ 2 =
      (1 / (2 * β)) * ‖xBar t - xRef‖ ^ 2 - ((1 - β) / (2 * β)) * ‖xBar (t - 1) - xRef‖ ^ 2 +
        ((1 - β) / 2) * ‖x t - xBar (t - 1)‖ ^ 2 := by
    calc (1 / 2) * ‖x t - xRef‖ ^ 2
        = (1 / 2) * ((1 / β) * ‖xBar t - xRef‖ ^ 2 - ((1 - β) / β) * ‖xBar (t - 1) - xRef‖ ^ 2 +
            (1 - β) * ‖x t - xBar (t - 1)‖ ^ 2) := by rw [hnorm2]
      _ = (1 / (2 * β)) * ‖xBar t - xRef‖ ^ 2 - ((1 - β) / (2 * β)) * ‖xBar (t - 1) - xRef‖ ^ 2 +
            ((1 - β) / 2) * ‖x t - xBar (t - 1)‖ ^ 2 := by ring
  have hbal : 1 / 2 + (1 - β) / (2 * β) = 1 / (2 * β) := by field_simp [hβ0.ne']; ring
  have hrev1 : ‖xBar (t - 1) - x t‖ = ‖x t - xBar (t - 1)‖ := norm_sub_rev _ _
  have hrev2 : ‖x (t - 1) - x t‖ = ‖x t - x (t - 1)‖ := norm_sub_rev _ _
  have hdiv_eq1 : η t / (2 * η (t - 1) * (1 - β)) * ‖x t - xBar (t - 1)‖ ^ 2 -
      η t / (4 * η (t - 1) * (1 - β)) * ‖x t - xBar (t - 1)‖ ^ 2 =
      η t / (4 * η (t - 1) * (1 - β)) * ‖x t - xBar (t - 1)‖ ^ 2 := by
    field_simp [hη_prev.ne', h1β]; ring
  have hdrop_term : 0 ≤ (η t / (2 * η (t - 1) * (1 - β))) *
      (‖x (t - 1) - xBar (t - 1)‖ ^ 2 + ‖x t - x (t - 1)‖ ^ 2) -
      (η t / (4 * η (t - 1) * (1 - β))) * ‖x t - xBar (t - 1)‖ ^ 2 := sub_nonneg.2 htri_scaled
  have hhalf_eq : (1 / 2) * (‖xBar (t - 1) - xRef‖ ^ 2 - ‖x t - xBar (t - 1)‖ ^ 2 -
      ‖x t - xRef‖ ^ 2) =
      (1 / 2) * ‖xBar (t - 1) - xRef‖ ^ 2 - (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 -
        (1 / 2) * ‖x t - xRef‖ ^ 2 := by ring
  rw [hinner_rev, hcos1_half, hhalf_eq, hcos2_mul, hnorm2_half, hrev1, hrev2] at hsum
  have hdist1 : (1 / 2) * ‖xBar (t - 1) - xRef‖ ^ 2 - (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 -
      ((1 / (2 * β)) * ‖xBar t - xRef‖ ^ 2 - ((1 - β) / (2 * β)) * ‖xBar (t - 1) - xRef‖ ^ 2 +
        ((1 - β) / 2) * ‖x t - xBar (t - 1)‖ ^ 2) =
      (1 / 2 + (1 - β) / (2 * β)) * ‖xBar (t - 1) - xRef‖ ^ 2 -
        (1 / (2 * β)) * ‖xBar t - xRef‖ ^ 2 - (1 / 2 + (1 - β) / 2) * ‖x t - xBar (t - 1)‖ ^ 2 := by
    ring
  have hdist2 : (η t / (2 * η (t - 1) * (1 - β))) *
      (‖x t - xBar (t - 1)‖ ^ 2 - ‖x (t - 1) - xBar (t - 1)‖ ^ 2 - ‖x t - x (t - 1)‖ ^ 2) =
      (η t / (2 * η (t - 1) * (1 - β))) * ‖x t - xBar (t - 1)‖ ^ 2 -
        (η t / (2 * η (t - 1) * (1 - β))) *
          (‖x (t - 1) - xBar (t - 1)‖ ^ 2 + ‖x t - x (t - 1)‖ ^ 2) := by ring
  rw [hdist1, hbal, hdist2] at hsum
  have hsub_coef : (1 / 2 + (1 - β) / 2) * ‖x t - xBar (t - 1)‖ ^ 2 -
      (η t / (4 * η (t - 1) * (1 - β))) * ‖x t - xBar (t - 1)‖ ^ 2 =
      (1 / 2 + (1 - β) / 2 - η t / (4 * η (t - 1) * (1 - β))) * ‖x t - xBar (t - 1)‖ ^ 2 := by ring
  linarith

end SubproblemsAndIdentities


end Papers.arxiv_2410_01979
