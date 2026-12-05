module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2408_03821.Stability

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Radial Two-Equal-Stretch Curve and Bifurcation Branches in Rivlin's Cube Problem

Section 6.2 (lines 1956–2120, `\eqref{de}`, `\eqref{de2}`) of `arXiv:2408.03821v1`: curve
reduction of `cgBiotStress M U = α • 1` (`M > 2 / 3`), strict convexity/limits of
`nonRadialLoad M`, minimum `(λ^♭, α^♭)`, solution trichotomy, monotone branches
`nonRadialBranchLower M` / `nonRadialBranchUpper M`, and non-injectivity of `cgBiotStress`.
Formalization notes: None (at `α = α*`, the lower branch meets `critRadialStretch M • 1`;
see line 2016).
-/

@[expose] public section

namespace Papers.arxiv_2408_03821

open Filter Matrix Set Topology
open scoped Matrix Topology

/-! ### Section 1: Two-Equal-Stretch Curve, Load Equation, and Crossing Trichotomy -/
section CurveEquations

/-- Secondary stretch `λ₂(λ₁)` along the non-radial two-equal-stretch curve. -/
noncomputable def nonRadialStretch2 (M x : ℝ) : ℝ :=
  (Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9) + 3) / ((3 * M - 2) * x ^ 3)
theorem nonRadialStretch2_def (M x : ℝ) : nonRadialStretch2 M x =
    (Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9) + 3) / ((3 * M - 2) * x ^ 3) := rfl

private lemma quad_coeff_b_pos {M : ℝ} (hM : 2 / 3 < M) : 0 < 9 * M ^ 2 + 6 * M - 8 := by
  rw [show 9 * M ^ 2 + 6 * M - 8 = (3 * M - 2) * (3 * M + 4) by ring]; nlinarith

private lemma rad_pos {M : ℝ} (hM : 2 / 3 < M) (x : ℝ) :
    0 < (9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9 := by have := quad_coeff_b_pos hM; positivity

private lemma three_lt_sqrt_rad {M x : ℝ} (hM : 2 / 3 < M) (hx : x ≠ 0) :
    3 < Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9) := by
  rw [Real.lt_sqrt (by norm_num)]; have := quad_coeff_b_pos hM; have := sq_pos_iff.mpr hx; nlinarith

/-- For `M > 2 / 3` and `x > 0`, `nonRadialStretch2 M x > 0`. -/
theorem nonRadialStretch2_pos {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) :
    0 < nonRadialStretch2 M x := by
  rw [nonRadialStretch2_def]; exact div_pos (by positivity) (mul_pos (by linarith) (by positivity))

/-- For `x > 0`, `nonRadialStretch2 M x` agrees with the unfactored paper formula. -/
theorem nonRadialStretch2_eq_paper (M : ℝ) {x : ℝ} (hx : 0 < x) : nonRadialStretch2 M x =
    (Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 4 + 9 * x ^ 2) + 3 * x) / ((3 * M - 2) * x ^ 4) := by
  rw [nonRadialStretch2_def, show (9 * M ^ 2 + 6 * M - 8) * x ^ 4 + 9 * x ^ 2 =
      x ^ 2 * ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9) by ring, Real.sqrt_mul (sq_nonneg x),
    Real.sqrt_sq hx.le, show x * Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9) + 3 * x =
      x * (Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9) + 3) by ring,
    show (3 * M - 2) * x ^ 4 = x * ((3 * M - 2) * x ^ 3) by ring, mul_div_mul_left _ _ hx.ne']

/-- Quadratic root identity for `y = nonRadialStretch2 M x` (`M > 2 / 3`, `x ≠ 0`). -/
theorem nonRadialStretch2_quad {M x : ℝ} (hM : 2 / 3 < M) (hx : x ≠ 0) :
    (3 * M - 2) * x ^ 4 * nonRadialStretch2 M x ^ 2 - 6 * x * nonRadialStretch2 M x -
      (3 * M + 4) = 0 := by
  rw [nonRadialStretch2_def]; set R := Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9)
  calc _ = (R ^ 2 - ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9)) / ((3 * M - 2) * x ^ 2) := by
          field_simp [show 3 * M - 2 ≠ 0 by linarith, hx]; ring
    _ = 0 := by rw [Real.sq_sqrt (rad_pos hM x).le, sub_self, zero_div]

/-- Exact difference `T₁(x, x, y) - T₃(x, x, y)` for two equal stretches (`\eqref{de}`). -/
theorem cgPrincipalBiot_two_equal_diff (M : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    cgPrincipalBiot M ![x, x, y] 0 - cgPrincipalBiot M ![x, x, y] 2 =
      -((x - y) * ((3 * M - 2) * x ^ 4 * y ^ 2 - 3 * M - 6 * x * y - 4)) / (6 * x * y) := by
  simp only [cgPrincipalBiot_apply_zero, cgPrincipalBiot_apply_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hx, hy]; ring

/-- Symmetry of the first two principal Biot stress components on `![x, x, y]`. -/
theorem cgPrincipalBiot_two_equal_zero_eq_one (M x y : ℝ) :
    cgPrincipalBiot M ![x, x, y] 1 = cgPrincipalBiot M ![x, x, y] 0 := by
  simp only [cgPrincipalBiot_apply_zero, cgPrincipalBiot_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Load function `ℓ(x) = x + nonRadialStretch2 M x` along the non-radial curve (`\eqref{de2}`). -/
noncomputable def nonRadialLoad (M x : ℝ) : ℝ := x + nonRadialStretch2 M x
theorem nonRadialLoad_def (M x : ℝ) : nonRadialLoad M x = x + nonRadialStretch2 M x := rfl
theorem nonRadialLoad_pos {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) : 0 < nonRadialLoad M x :=
  add_pos hx (nonRadialStretch2_pos hM hx)

/-- For `M > 2 / 3` and `x > 0`, `nonRadialLoad M x` equals the expression in `\eqref{de2}`. -/
theorem nonRadialLoad_eq_paper {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) : nonRadialLoad M x =
    (Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 4 + 9 * x ^ 2) + (3 * M - 2) * x ^ 5 + 3 * x) /
      ((3 * M - 2) * x ^ 4) := by
  have hd : (3 * M - 2) * x ^ 4 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 4 hx.ne')
  rw [nonRadialLoad_def, nonRadialStretch2_eq_paper M hx, eq_div_iff hd, add_mul,
    div_mul_cancel₀ _ hd]; ring

/-- On `y = nonRadialStretch2 M x`, every `cgPrincipalBiot M ![x, x, y] i = nonRadialLoad M x`. -/
theorem cgPrincipalBiot_nonRadialCurve_eq {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) :
    ∀ i : Fin 3, cgPrincipalBiot M ![x, x, nonRadialStretch2 M x] i = nonRadialLoad M x := by
  set y := nonRadialStretch2 M x; have hy := nonRadialStretch2_pos hM hx
  have hq := nonRadialStretch2_quad hM hx.ne'
  have h0 : cgPrincipalBiot M ![x, x, y] 0 = nonRadialLoad M x := by
    rw [nonRadialLoad_def, cgPrincipalBiot_apply_zero]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have : (3 * M - 2) * x ^ 4 * y ^ 2 = 6 * x * y + 3 * M + 4 := by linarith
    field_simp [hx.ne']; nlinarith
  have h2 : cgPrincipalBiot M ![x, x, y] 2 = nonRadialLoad M x := by
    have hd := cgPrincipalBiot_two_equal_diff M hx.ne' hy.ne'
    rw [show (3 * M - 2) * x ^ 4 * y ^ 2 - 3 * M - 6 * x * y - 4 = 0 by linarith,
      mul_zero, neg_zero, zero_div, sub_eq_zero] at hd; exact hd.symm.trans h0
  intro i; fin_cases i <;> first | exact h0 | exact h2 |
    exact (cgPrincipalBiot_two_equal_zero_eq_one M x y).trans h0

/-- Along `y = nonRadialStretch2 M x`, `cgBiotStress M (diagonal ![x, x, y]) = ℓ(x) • 1`. -/
theorem cgBiotStress_nonRadialCurve_eq {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) :
    cgBiotStress M (Matrix.diagonal ![x, x, nonRadialStretch2 M x]) =
      nonRadialLoad M x • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [cgBiotStress_diagonal_eq M (fun i ↦ by
    fin_cases i <;> first | exact hx | exact nonRadialStretch2_pos hM hx)]
  ext i j; by_cases hij : i = j
  · subst hij; simpa using cgPrincipalBiot_nonRadialCurve_eq hM hx i
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Complete characterization of two-equal-stretch principal Biot stress solutions `(x, x, y)`. -/
theorem cgPrincipalBiot_two_equal_eq_iff {M x y : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) (hy : 0 < y)
    (α : ℝ) : (∀ i : Fin 3, cgPrincipalBiot M ![x, x, y] i = α) ↔
      (y = x ∧ fBiot M x = α) ∨ (y = nonRadialStretch2 M x ∧ nonRadialLoad M x = α) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h02 : cgPrincipalBiot M ![x, x, y] 0 - cgPrincipalBiot M ![x, x, y] 2 = 0 :=
      sub_eq_zero.mpr ((h 0).trans (h 2).symm)
    rw [cgPrincipalBiot_two_equal_diff M hx.ne' hy.ne', div_eq_zero_iff, or_iff_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hx.ne') hy.ne'), neg_eq_zero, mul_eq_zero] at h02
    rcases h02 with hxy | hq
    · obtain rfl : y = x := (sub_eq_zero.mp hxy).symm
      exact Or.inl ⟨rfl, (fBiot_eq_cgPrincipalBiot M hx).trans (h 0)⟩
    · have h3M : 0 < 3 * M - 2 := by linarith
      set R := Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9)
      have hR3 := three_lt_sqrt_rad hM hx.ne'
      have hsq : ((3 * M - 2) * x ^ 3 * y - 3) ^ 2 = R ^ 2 := by
        rw [Real.sq_sqrt (rad_pos hM x).le]; linear_combination (3 * M - 2) * x ^ 2 * hq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · have hy_eq : y = nonRadialStretch2 M x := nonRadialStretch2_def M x ▸
          eq_div_of_mul_eq (by positivity) (by linear_combination hpos)
        exact Or.inr ⟨hy_eq, (cgPrincipalBiot_nonRadialCurve_eq hM hx 0).symm.trans (hy_eq ▸ h 0)⟩
      · linarith [show 0 < (3 * M - 2) * x ^ 3 * y by positivity]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have h0 : cgPrincipalBiot M ![y, y, y] 0 = fBiot M y := (fBiot_eq_cgPrincipalBiot M hy).symm
      have h2 := cgPrincipalBiot_two_equal_diff M hy.ne' hy.ne'
      simp only [sub_self, zero_mul, neg_zero, zero_div, sub_eq_zero] at h2
      intro i; fin_cases i <;> first | exact h0 | exact h2.symm.trans h0 |
        exact (cgPrincipalBiot_two_equal_zero_eq_one M y y).trans h0
    · exact cgPrincipalBiot_nonRadialCurve_eq hM hx

private lemma nonRadialStretch2_denom_pos {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) :
    0 < x * (Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9) + ((3 * M - 2) * x ^ 4 - 3)) :=
  mul_pos hx (by linarith [three_lt_sqrt_rad hM hx.ne',
                   mul_pos (sub_pos.mpr (by linarith : 2 < 3 * M)) (pow_pos hx 4)])

private lemma nonRadialStretch2_sub_self_eq {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) :
    nonRadialStretch2 M x - x = critPoly M (x ^ 2) /
      (x * (Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9) + ((3 * M - 2) * x ^ 4 - 3))) := by
  set R := Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9)
  have hd1 : (3 * M - 2) * x ^ 3 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 3 hx.ne')
  rw [nonRadialStretch2_def, div_sub' hd1, div_eq_div_iff hd1
    (nonRadialStretch2_denom_pos hM hx).ne']
  change (R + 3 - (3 * M - 2) * x ^ 3 * x) * (x * (R + ((3 * M - 2) * x ^ 4 - 3))) =
    critPoly M (x ^ 2) * ((3 * M - 2) * x ^ 3)
  calc _ = x * (R ^ 2 - ((3 * M - 2) * x ^ 4 - 3) ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt (rad_pos hM x).le, critPoly_def]; ring

/-- Crossing comparison: `x < nonRadialStretch2 M x ↔ x < critRadialStretch M`. -/
theorem lt_nonRadialStretch2_iff {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) :
    x < nonRadialStretch2 M x ↔ x < critRadialStretch M := by
  rw [← sub_pos, nonRadialStretch2_sub_self_eq hM hx,
    div_pos_iff_of_pos_right (nonRadialStretch2_denom_pos hM hx), critPoly_sq_pos_iff hM hx]

/-- Crossing point: `nonRadialStretch2 M x = x ↔ x = critRadialStretch M`. -/
theorem nonRadialStretch2_eq_self_iff {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) :
    nonRadialStretch2 M x = x ↔ x = critRadialStretch M := by
  rw [← sub_eq_zero, nonRadialStretch2_sub_self_eq hM hx, div_eq_zero_iff,
    or_iff_left (nonRadialStretch2_denom_pos hM hx).ne', critPoly_sq_eq_zero_iff hM hx]

/-- At `critRadialStretch M`, `nonRadialStretch2 M (critRadialStretch M) = critRadialStretch M`. -/
theorem nonRadialStretch2_critRadialStretch {M : ℝ} (hM : 2 / 3 < M) :
    nonRadialStretch2 M (critRadialStretch M) = critRadialStretch M :=
  (nonRadialStretch2_eq_self_iff hM (critRadialStretch_pos M)).mpr rfl

/-- Crossing comparison: `nonRadialStretch2 M x < x ↔ critRadialStretch M < x`. -/
theorem nonRadialStretch2_lt_iff {M x : ℝ} (hM : 2 / 3 < M) (hx : 0 < x) :
    nonRadialStretch2 M x < x ↔ critRadialStretch M < x := by
  have hd := nonRadialStretch2_denom_pos hM hx
  rw [← sub_neg, nonRadialStretch2_sub_self_eq hM hx, div_neg_iff, ← critPoly_sq_neg_iff hM hx]
  simp [hd, hd.not_gt]

/-- At `critRadialStretch M`, `nonRadialLoad M` evaluates to `critLoad M`. -/
theorem nonRadialLoad_critRadialStretch {M : ℝ} (hM : 2 / 3 < M) :
    nonRadialLoad M (critRadialStretch M) = critLoad M := by
  rw [nonRadialLoad_def, nonRadialStretch2_critRadialStretch hM,
    critLoad_eq_two_mul_critRadialStretch hM]; ring

end CurveEquations

/-! ### Section 2: Derivatives, Strict Convexity, and Boundary Limits of `nonRadialLoad` -/
section DerivativesAndConvexity

/-- Exact derivative of `nonRadialStretch2 M` at `x > 0` for `M > 2 / 3`. -/
theorem hasDerivAt_nonRadialStretch2 {M : ℝ} (hM : 2 / 3 < M) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (nonRadialStretch2 M) (-(9 / x ^ 4 + (2 * (9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 27) /
      (x ^ 4 * Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9))) / (3 * M - 2)) x := by
  set b := 9 * M ^ 2 + 6 * M - 8; set a := 3 * M - 2; set R := Real.sqrt (b * x ^ 2 + 9)
  have ha : 0 < a := (by dsimp [a]; linarith); have hrad := rad_pos hM x
  have hR : 0 < R := Real.sqrt_pos.mpr hrad
  have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  refine ((((((hp2.const_mul b).add (hasDerivAt_const x 9)).sqrt hrad.ne').add_const 3).div
    (hp3.const_mul a) (by positivity)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (nonRadialStretch2_def M t).symm)).congr_deriv ?_
  change ((b * (2 * x) + 0) / (2 * R) * (a * x ^ 3) - (R + 3) * (a * (3 * x ^ 2))) /
      (a * x ^ 3) ^ 2 = -(9 / x ^ 4 + (2 * b * x ^ 2 + 27) / (x ^ 4 * R)) / a
  field_simp [hx.ne', ha.ne', hR.ne']; linear_combination -6 * Real.sq_sqrt hrad.le

/-- For `M > 2 / 3`, `nonRadialStretch2 M` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_nonRadialStretch2 {M : ℝ} (hM : 2 / 3 < M) :
    StrictAntiOn (nonRadialStretch2 M) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun _ hx ↦ (hasDerivAt_nonRadialStretch2 hM
    (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Ioi, Set.mem_Ioi] at hx; rw [(hasDerivAt_nonRadialStretch2 hM hx).deriv]
      have := quad_coeff_b_pos hM; have := Real.sqrt_pos.mpr (rad_pos hM x)
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by linarith)

/-- Exact derivative of `nonRadialLoad M` at `x > 0` for `M > 2 / 3`. -/
theorem hasDerivAt_nonRadialLoad {M : ℝ} (hM : 2 / 3 < M) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (nonRadialLoad M) (1 - (9 / x ^ 4 + 2 * (9 * M ^ 2 + 6 * M - 8) /
        (x ^ 2 * Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9)) +
      27 / (x ^ 4 * Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9))) / (3 * M - 2)) x := by
  set b := 9 * M ^ 2 + 6 * M - 8; set a := 3 * M - 2; set R := Real.sqrt (b * x ^ 2 + 9)
  have ha : 0 < a := (by dsimp [a]; linarith); have hR : 0 < R := Real.sqrt_pos.mpr (rad_pos hM x)
  refine (((hasDerivAt_id x).add (hasDerivAt_nonRadialStretch2 hM hx)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (nonRadialLoad_def M t).symm)).congr_deriv ?_
  change 1 + -(9 / x ^ 4 + (2 * b * x ^ 2 + 27) / (x ^ 4 * R)) / a =
    1 - (9 / x ^ 4 + 2 * b / (x ^ 2 * R) + 27 / (x ^ 4 * R)) / a
  field_simp [hx.ne', ha.ne', hR.ne']; ring

/-- For `M > 2 / 3`, `nonRadialLoad M` is continuous on `(0, ∞)`. -/
theorem continuousOn_nonRadialLoad {M : ℝ} (hM : 2 / 3 < M) :
    ContinuousOn (nonRadialLoad M) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_nonRadialLoad hM (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt

/-- For `M > 2 / 3`, `deriv (nonRadialLoad M)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_deriv_nonRadialLoad {M : ℝ} (hM : 2 / 3 < M) :
    StrictMonoOn (deriv (nonRadialLoad M)) (Set.Ioi 0) := by
  intro x₁ (hx₁ : 0 < x₁) x₂ (hx₂ : 0 < x₂) hlt
  rw [(hasDerivAt_nonRadialLoad hM hx₁).deriv, (hasDerivAt_nonRadialLoad hM hx₂).deriv]
  set b := 9 * M ^ 2 + 6 * M - 8; set a := 3 * M - 2
  have ha : 0 < a := by dsimp [a]; linarith
  set R₁ := Real.sqrt (b * x₁ ^ 2 + 9); set R₂ := Real.sqrt (b * x₂ ^ 2 + 9)
  have hR₁ : 0 < R₁ := Real.sqrt_pos.mpr (rad_pos hM x₁)
  have h2 : x₁ ^ 2 < x₂ ^ 2 := pow_lt_pow_left₀ hlt hx₁.le (by decide)
  have h4 : x₁ ^ 4 < x₂ ^ 4 := pow_lt_pow_left₀ hlt hx₁.le (by decide)
  have hR : R₁ < R₂ := Real.sqrt_lt_sqrt (rad_pos hM x₁).le
    (by dsimp [b]; linarith [mul_lt_mul_of_pos_left h2 (quad_coeff_b_pos hM)])
  refine sub_lt_sub_left (div_lt_div_of_pos_right (add_lt_add (add_lt_add
    (div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 9) (pow_pos hx₁ 4) h4)
    (div_lt_div_of_pos_left (by have := quad_coeff_b_pos hM; positivity : 0 < 2 * b)
      (mul_pos (sq_pos_of_pos hx₁) hR₁) (mul_lt_mul h2 hR.le hR₁ (sq_pos_of_pos hx₂).le)))
    (div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 27) (mul_pos (pow_pos hx₁ 4) hR₁)
      (mul_lt_mul h4 hR.le hR₁ (pow_pos hx₂ 4).le))) ha) 1

/-- For `M > 2 / 3`, `nonRadialLoad M` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_nonRadialLoad {M : ℝ} (hM : 2 / 3 < M) :
    StrictConvexOn ℝ (Set.Ioi 0) (nonRadialLoad M) :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) (continuousOn_nonRadialLoad hM)
    (by simpa only [interior_Ioi] using strictMonoOn_deriv_nonRadialLoad hM)

/-- For `M > 2 / 3`, `nonRadialLoad M` is convex on `(0, ∞)`. -/
theorem convexOn_nonRadialLoad {M : ℝ} (hM : 2 / 3 < M) :
    ConvexOn ℝ (Set.Ioi 0) (nonRadialLoad M) := (strictConvexOn_nonRadialLoad hM).convexOn

/-- As `x → 0⁺`, `nonRadialLoad M x → +∞` when `M > 2 / 3`. -/
theorem tendsto_nonRadialLoad_zero {M : ℝ} (hM : 2 / 3 < M) :
    Tendsto (nonRadialLoad M) (𝓝[>] 0) atTop := by
  have hc : Tendsto (fun x : ℝ ↦ (3 * M - 2) * x ^ 3) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by ring)).mono_left
      nhdsWithin_le_nhds, Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦
        mul_pos (by linarith) (pow_pos hx 3)⟩
  refine tendsto_atTop_mono' _ (Filter.eventually_of_mem self_mem_nhdsWithin
    fun x (hx : 0 < x) ↦ ?_) (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
      (Tendsto.inv_tendsto_nhdsGT_zero hc))
  change 3 * ((3 * M - 2) * x ^ 3)⁻¹ ≤ nonRadialLoad M x
  rw [← div_eq_mul_inv, nonRadialLoad_def, nonRadialStretch2_def]
  have hd : 3 / ((3 * M - 2) * x ^ 3) ≤
      (Real.sqrt ((9 * M ^ 2 + 6 * M - 8) * x ^ 2 + 9) + 3) / ((3 * M - 2) * x ^ 3) :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (mul_nonneg (by linarith) (pow_nonneg hx.le 3))
  linarith

/-- As `x → +∞`, `nonRadialLoad M x → +∞` when `M > 2 / 3`. -/
theorem tendsto_nonRadialLoad_atTop {M : ℝ} (hM : 2 / 3 < M) :
    Tendsto (nonRadialLoad M) atTop atTop :=
  tendsto_atTop_mono' _ (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦
    nonRadialLoad_def M x ▸ le_add_of_nonneg_right (nonRadialStretch2_pos hM hx).le) tendsto_id

end DerivativesAndConvexity

/-! ### Section 3: Unique Minimum Load and Comparison with the Critical Bifurcation Point -/
section MinimumLoad

/-- At `r = critRadialStretch M` (`M > 2 / 3`), `deriv (nonRadialLoad M) r < 0`. -/
theorem deriv_nonRadialLoad_critRadialStretch_neg {M : ℝ} (hM : 2 / 3 < M) :
    deriv (nonRadialLoad M) (critRadialStretch M) < 0 := by
  set r := critRadialStretch M; set b := 9 * M ^ 2 + 6 * M - 8; set a := 3 * M - 2
  set R := Real.sqrt (b * r ^ 2 + 9); have hr : 0 < r := critRadialStretch_pos M
  have ha : 0 < a := by dsimp [a]; linarith
  have hrad := rad_pos hM r; have hR : 0 < R := Real.sqrt_pos.mpr hrad
  have hRsq : R ^ 2 = b * r ^ 2 + 9 := Real.sq_sqrt hrad.le
  have hR_eq : R + 3 = a * r ^ 4 := by
    have hc : (R + 3) / (a * r ^ 3) = r := nonRadialStretch2_critRadialStretch hM
    rw [div_eq_iff (by positivity)] at hc; linear_combination hc
  rw [(hasDerivAt_nonRadialLoad hM hr).deriv]
  change 1 - (9 / r ^ 4 + 2 * b / (r ^ 2 * R) + 27 / (r ^ 4 * R)) / a < 0
  rw [sub_neg, lt_div_iff₀ ha, one_mul]
  have h1 : (9 / r ^ 4 + 2 * b / (r ^ 2 * R) + 27 / (r ^ 4 * R)) * (r ^ 4 * R) =
      9 * R + 2 * b * r ^ 2 + 27 := by field_simp [hr.ne', hR.ne']
  have hid : (9 * R + 2 * b * r ^ 2 + 27) - a * (r ^ 4 * R) = (a * r ^ 4) ^ 2 := by
    linear_combination (a * r ^ 4 + 2 * R + 3) * hR_eq - 2 * hRsq
  exact lt_of_mul_lt_mul_right
    (by rw [h1]; linarith [sq_pos_of_pos (by positivity : 0 < a * r ^ 4)])
    (by positivity : 0 ≤ r ^ 4 * R)

private lemma continuousOn_deriv_nonRadialLoad {M : ℝ} (hM : 2 / 3 < M) :
    ContinuousOn (deriv (nonRadialLoad M)) (Set.Ioi 0) := by
  have ha : 3 * M - 2 ≠ 0 := by linarith
  refine ContinuousOn.congr (fun x (hx : 0 < x) ↦ ?_)
    fun x hx ↦ (hasDerivAt_nonRadialLoad hM hx).deriv
  have hR := (Real.sqrt_pos.mpr (rad_pos hM x)).ne'
  fun_prop (disch := first | exact pow_ne_zero _ hx.ne' |
    exact mul_ne_zero (pow_ne_zero _ hx.ne') hR | assumption)

/-- For every `M > 2 / 3`, `deriv (nonRadialLoad M)` has a unique positive zero. -/
theorem existsUnique_deriv_nonRadialLoad_eq_zero {M : ℝ} (hM : 2 / 3 < M) :
    ∃! x : ℝ, 0 < x ∧ deriv (nonRadialLoad M) x = 0 := by
  set r := critRadialStretch M; set b := 9 * M ^ 2 + 6 * M - 8; set a := 3 * M - 2
  have hr : 0 < r := critRadialStretch_pos M; have ha : 0 < a := by dsimp [a]; linarith
  have hb := quad_coeff_b_pos hM; set B := max (r + 1) (1 + (18 + 2 * b / 3) / a)
  have hB1 : 1 ≤ B := (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
  have hBp : 0 < B := zero_lt_one.trans_le hB1
  have hBd : 0 < deriv (nonRadialLoad M) B := by
    rw [(hasDerivAt_nonRadialLoad hM hBp).deriv]; set R := Real.sqrt (b * B ^ 2 + 9)
    have hR3 : 3 ≤ R := (three_lt_sqrt_rad hM hBp.ne').le
    have hB2 : B ≤ B ^ 2 := le_self_pow₀ hB1 (by decide); have hB4 : B ≤ B ^ 4 := by nlinarith
    have h27 : 27 / (B ^ 4 * R) ≤ 9 / B := (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by nlinarith : 3 * B ≤ B ^ 4 * R)).trans_eq (by ring)
    have hlt : (18 + 2 * b / 3) / B < a := (div_lt_iff₀ hBp).mpr <| by
      have := lt_of_lt_of_le (lt_one_add ((18 + 2 * b / 3) / a)) (le_max_right (r + 1) _)
      rw [div_lt_iff₀ ha] at this; linarith
    change 0 < 1 - (9 / B ^ 4 + 2 * b / (B ^ 2 * R) + 27 / (B ^ 4 * R)) / a
    rw [sub_pos, div_lt_one ha]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9) hBp hB4,
      div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * b) (by positivity : 0 < 3 * B)
        (by nlinarith : 3 * B ≤ B ^ 2 * R),
      show (18 + 2 * b / 3) / B = 9 / B + 2 * b / (3 * B) + 9 / B by ring]
  have hs : Set.Icc r B ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le hr hx.1
  obtain ⟨x₀, hxm, hx₀z⟩ := intermediate_value_Icc (le_trans (by linarith) (le_max_left _ _))
    ((continuousOn_deriv_nonRadialLoad hM).mono hs)
    ⟨(deriv_nonRadialLoad_critRadialStretch_neg hM).le, hBd.le⟩
  exact ⟨x₀, ⟨hs hxm, hx₀z⟩, fun y ⟨hyp, hyz⟩ ↦
    (strictMonoOn_deriv_nonRadialLoad hM).injOn hyp (hs hxm) (hyz.trans hx₀z.symm)⟩

/-- Unique stretch `λ^♭(M) > 0` minimizing `nonRadialLoad M` on `(0, ∞)` (defaulted to `1`). -/
noncomputable def nonRadialMinStretch (M : ℝ) : ℝ :=
  if hM : 2 / 3 < M then (existsUnique_deriv_nonRadialLoad_eq_zero hM).exists.choose else 1
theorem nonRadialMinStretch_def (M : ℝ) : nonRadialMinStretch M =
    if hM : 2 / 3 < M then (existsUnique_deriv_nonRadialLoad_eq_zero hM).exists.choose else 1 := rfl
theorem nonRadialMinStretch_pos (M : ℝ) : 0 < nonRadialMinStretch M := by
  rw [nonRadialMinStretch_def]; split_ifs with hM
  exacts [(existsUnique_deriv_nonRadialLoad_eq_zero hM).exists.choose_spec.1, zero_lt_one]
@[simp, grind =] theorem deriv_nonRadialLoad_nonRadialMinStretch {M : ℝ} (hM : 2 / 3 < M) :
    deriv (nonRadialLoad M) (nonRadialMinStretch M) = 0 := by
  rw [nonRadialMinStretch_def, dite_eq_left hM]
  exact (existsUnique_deriv_nonRadialLoad_eq_zero hM).exists.choose_spec.2

/-- Minimum non-radial dead load `α^♭(M) = nonRadialLoad M (nonRadialMinStretch M)`. -/
noncomputable def nonRadialMinLoad (M : ℝ) : ℝ := nonRadialLoad M (nonRadialMinStretch M)
theorem nonRadialMinLoad_def (M : ℝ) :
    nonRadialMinLoad M = nonRadialLoad M (nonRadialMinStretch M) := rfl
theorem nonRadialMinLoad_pos {M : ℝ} (hM : 2 / 3 < M) : 0 < nonRadialMinLoad M :=
  nonRadialLoad_pos hM (nonRadialMinStretch_pos M)

/-- For `M > 2 / 3`, `nonRadialLoad M` is strictly decreasing on `(0, nonRadialMinStretch M]`. -/
theorem strictAntiOn_nonRadialLoad_Ioc {M : ℝ} (hM : 2 / 3 < M) :
    StrictAntiOn (nonRadialLoad M) (Set.Ioc 0 (nonRadialMinStretch M)) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 (nonRadialMinStretch M))
    ((continuousOn_nonRadialLoad hM).mono Set.Ioc_subset_Ioi_self) fun x hx ↦ by
      rw [interior_Ioc] at hx; rw [← deriv_nonRadialLoad_nonRadialMinStretch hM]
      exact strictMonoOn_deriv_nonRadialLoad hM hx.1 (nonRadialMinStretch_pos M) hx.2

/-- For `M > 2 / 3`, `nonRadialLoad M` is strictly increasing on `[nonRadialMinStretch M, ∞)`. -/
theorem strictMonoOn_nonRadialLoad_Ici {M : ℝ} (hM : 2 / 3 < M) :
    StrictMonoOn (nonRadialLoad M) (Set.Ici (nonRadialMinStretch M)) :=
  strictMonoOn_of_deriv_pos (convex_Ici (nonRadialMinStretch M))
    ((continuousOn_nonRadialLoad hM).mono fun _ h ↦ (nonRadialMinStretch_pos M).trans_le h)
    fun x hx ↦ by
      rw [interior_Ici] at hx; rw [← deriv_nonRadialLoad_nonRadialMinStretch hM]
      exact strictMonoOn_deriv_nonRadialLoad hM (nonRadialMinStretch_pos M)
        ((nonRadialMinStretch_pos M).trans hx) hx

/-- Global strict minimum: `nonRadialMinLoad M < nonRadialLoad M x` for `x ≠ λ^♭`. -/
theorem nonRadialMinLoad_lt_of_ne {M : ℝ} (hM : 2 / 3 < M) {x : ℝ} (hx : 0 < x)
    (hne : x ≠ nonRadialMinStretch M) : nonRadialMinLoad M < nonRadialLoad M x :=
  nonRadialMinLoad_def M ▸ hne.lt_or_gt.elim
    (fun h ↦ strictAntiOn_nonRadialLoad_Ioc hM ⟨hx, h.le⟩ ⟨nonRadialMinStretch_pos M, le_rfl⟩ h)
    (fun h ↦ strictMonoOn_nonRadialLoad_Ici hM le_rfl h.le h)

/-- Global minimum bound: for `M > 2 / 3` and `x > 0`, `nonRadialMinLoad M ≤ nonRadialLoad M x`. -/
theorem nonRadialMinLoad_le {M : ℝ} (hM : 2 / 3 < M) {x : ℝ} (hx : 0 < x) :
    nonRadialMinLoad M ≤ nonRadialLoad M x :=
  (eq_or_ne x (nonRadialMinStretch M)).elim (· ▸ le_rfl) (nonRadialMinLoad_lt_of_ne hM hx · |>.le)

/-- `critRadialStretch M < nonRadialMinStretch M` for `M > 2 / 3`. -/
theorem critRadialStretch_lt_nonRadialMinStretch {M : ℝ} (hM : 2 / 3 < M) :
    critRadialStretch M < nonRadialMinStretch M := by
  by_contra hle; push Not at hle
  have hm := (strictMonoOn_deriv_nonRadialLoad hM).monotoneOn
    (nonRadialMinStretch_pos M) (critRadialStretch_pos M) hle
  linarith [deriv_nonRadialLoad_nonRadialMinStretch hM,
    deriv_nonRadialLoad_critRadialStretch_neg hM]

/-- `nonRadialMinLoad M < critLoad M` for `M > 2 / 3`. -/
theorem nonRadialMinLoad_lt_critLoad {M : ℝ} (hM : 2 / 3 < M) :
    nonRadialMinLoad M < critLoad M :=
  nonRadialLoad_critRadialStretch hM ▸ nonRadialMinLoad_lt_of_ne hM (critRadialStretch_pos M)
    (critRadialStretch_lt_nonRadialMinStretch hM).ne

/-- At `nonRadialMinStretch M`, `nonRadialStretch2 M λ^♭ < λ^♭`. -/
theorem nonRadialStretch2_minStretch_lt {M : ℝ} (hM : 2 / 3 < M) :
    nonRadialStretch2 M (nonRadialMinStretch M) < nonRadialMinStretch M :=
  (nonRadialStretch2_lt_iff hM (nonRadialMinStretch_pos M)).mpr
    (critRadialStretch_lt_nonRadialMinStretch hM)

end MinimumLoad

/-! ### Section 4: Solution-Count Trichotomy, Monotone Branches, and Non-Injectivity -/
section BranchesAndTrichotomy

/-- For `α < nonRadialMinLoad M`, no non-radial two-equal-stretch solutions exist. -/
theorem no_nonRadial_of_lt_minLoad {M α : ℝ} (hM : 2 / 3 < M) (hα : α < nonRadialMinLoad M) :
    ¬ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ ∀ i : Fin 3, cgPrincipalBiot M ![x, x, y] i = α := by
  rintro ⟨x, y, hx, hy, hxy, hsol⟩
  rcases (cgPrincipalBiot_two_equal_eq_iff hM hx hy α).mp hsol with ⟨heq, _⟩ | ⟨_, _⟩
  exacts [hxy heq.symm, by linarith [nonRadialMinLoad_le hM hx]]

/-- Compression non-bifurcation: for `α ≤ 0`, no non-radial two-equal-stretch solutions exist. -/
theorem no_nonRadial_of_nonpos {M α : ℝ} (hM : 2 / 3 < M) (hα : α ≤ 0) :
    ¬ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ ∀ i : Fin 3, cgPrincipalBiot M ![x, x, y] i = α :=
  no_nonRadial_of_lt_minLoad hM (hα.trans_lt (nonRadialMinLoad_pos hM))

/-- At `α = nonRadialMinLoad M`, there is a unique positive non-radial solution `(x, y)`. -/
theorem unique_nonRadial_at_minLoad {M : ℝ} (hM : 2 / 3 < M) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≠ p.2 ∧
      ∀ i : Fin 3, cgPrincipalBiot M ![p.1, p.1, p.2] i = nonRadialMinLoad M := by
  set x₀ := nonRadialMinStretch M
  refine ⟨(x₀, nonRadialStretch2 M x₀), ⟨nonRadialMinStretch_pos M,
    nonRadialStretch2_pos hM (nonRadialMinStretch_pos M), (nonRadialStretch2_minStretch_lt hM).ne',
    fun i ↦ (cgPrincipalBiot_nonRadialCurve_eq hM (nonRadialMinStretch_pos M) i).trans
      (nonRadialMinLoad_def M).symm⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hxy, hsol⟩
  rcases (cgPrincipalBiot_two_equal_eq_iff hM hx hy (nonRadialMinLoad M)).mp hsol with
    ⟨heq, _⟩ | ⟨hy_eq, _⟩
  · exact absurd heq.symm hxy
  · have hxeq : x = x₀ := by by_contra hne; linarith [nonRadialMinLoad_lt_of_ne hM hx hne]
    exact Prod.ext hxeq (by rw [hy_eq, hxeq])

/-- For `α ≥ nonRadialMinLoad M`, `nonRadialLoad M x = α` has a unique solution in `(0, λ^♭]`. -/
theorem existsUnique_nonRadialLoad_Ioc {M α : ℝ} (hM : 2 / 3 < M) (hα : nonRadialMinLoad M ≤ α) :
    ∃! x : ℝ, x ∈ Set.Ioc 0 (nonRadialMinStretch M) ∧ nonRadialLoad M x = α := by
  obtain ⟨δ, hδg, hδm⟩ := ((tendsto_nonRadialLoad_zero hM).eventually
    (Filter.eventually_gt_atTop α) |>.and (Ioo_mem_nhdsGT (nonRadialMinStretch_pos M))).exists
  obtain ⟨x, hxm, heq⟩ := intermediate_value_Icc' hδm.2.le ((continuousOn_nonRadialLoad hM).mono
    fun _ hz ↦ hδm.1.trans_le hz.1) ⟨hα, hδg.le⟩
  exact ⟨x, ⟨⟨hδm.1.trans_le hxm.1, hxm.2⟩, heq⟩, fun y ⟨hym, hyq⟩ ↦
    (strictAntiOn_nonRadialLoad_Ioc hM).injOn hym ⟨hδm.1.trans_le hxm.1, hxm.2⟩
      (hyq.trans heq.symm)⟩

/-- For `α ≥ nonRadialMinLoad M`, `nonRadialLoad M x = α` has a unique solution in `[λ^♭, ∞)`. -/
theorem existsUnique_nonRadialLoad_Ici {M α : ℝ} (hM : 2 / 3 < M) (hα : nonRadialMinLoad M ≤ α) :
    ∃! x : ℝ, x ∈ Set.Ici (nonRadialMinStretch M) ∧ nonRadialLoad M x = α := by
  set x₀ := nonRadialMinStretch M
  obtain ⟨B, hBg, _⟩ := (((tendsto_nonRadialLoad_atTop hM).eventually
    (Filter.eventually_gt_atTop α)).and (Filter.eventually_ge_atTop (x₀ + 1))).exists
  obtain ⟨x, hxm, heq⟩ := intermediate_value_Icc (show x₀ ≤ B by linarith)
    ((continuousOn_nonRadialLoad hM).mono fun _ hz ↦ (nonRadialMinStretch_pos M).trans_le hz.1)
    ⟨hα, hBg.le⟩
  exact ⟨x, ⟨hxm.1, heq⟩, fun y ⟨hym, hyq⟩ ↦
    (strictMonoOn_nonRadialLoad_Ici hM).injOn hym hxm.1 (hyq.trans heq.symm)⟩

/-- For `α > α^♭`, `nonRadialLoad M x = α` has unique solutions in `(0, λ^♭)` and `(λ^♭, ∞)`. -/
theorem existsUnique_two_nonRadial_of_gt_minLoad {M α : ℝ} (hM : 2 / 3 < M)
    (hα : nonRadialMinLoad M < α) :
    (∃! x₁ : ℝ, x₁ ∈ Set.Ioo 0 (nonRadialMinStretch M) ∧ nonRadialLoad M x₁ = α) ∧
      (∃! x₂ : ℝ, x₂ ∈ Set.Ioi (nonRadialMinStretch M) ∧ nonRadialLoad M x₂ = α) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x₁, ⟨hx₁, heq⟩, hu⟩ := existsUnique_nonRadialLoad_Ioc hM hα.le
    exact ⟨x₁, ⟨⟨hx₁.1, lt_of_le_of_ne hx₁.2 fun h ↦ hα.ne (nonRadialMinLoad_def M ▸ h ▸ heq)⟩,
      heq⟩, fun y ⟨hy, hyq⟩ ↦ hu y ⟨⟨hy.1, hy.2.le⟩, hyq⟩⟩
  · obtain ⟨x₂, ⟨hx₂, heq⟩, hu⟩ := existsUnique_nonRadialLoad_Ici hM hα.le
    exact ⟨x₂, ⟨lt_of_le_of_ne hx₂ fun h ↦ hα.ne (nonRadialMinLoad_def M ▸ h ▸ heq), heq⟩,
      fun y ⟨hy, hyq⟩ ↦ hu y ⟨hy.le, hyq⟩⟩

/-- Lower non-radial stretch branch `λ₁⁻(α) ∈ (0, λ^♭]` for `α ≥ nonRadialMinLoad M`. -/
noncomputable def nonRadialBranchLower (M α : ℝ) : ℝ :=
  if h : 2 / 3 < M ∧ nonRadialMinLoad M ≤ α then
    (existsUnique_nonRadialLoad_Ioc h.1 h.2).exists.choose else nonRadialMinStretch M
theorem nonRadialBranchLower_def (M α : ℝ) : nonRadialBranchLower M α =
    if h : 2 / 3 < M ∧ nonRadialMinLoad M ≤ α then
      (existsUnique_nonRadialLoad_Ioc h.1 h.2).exists.choose else nonRadialMinStretch M := rfl
theorem nonRadialBranchLower_mem_Ioc {M α : ℝ} (hM : 2 / 3 < M) (hα : nonRadialMinLoad M ≤ α) :
    nonRadialBranchLower M α ∈ Set.Ioc 0 (nonRadialMinStretch M) := by
  rw [nonRadialBranchLower_def, dite_eq_left ⟨hM, hα⟩]
  exact (existsUnique_nonRadialLoad_Ioc hM hα).exists.choose_spec.1
@[simp, grind =] theorem nonRadialLoad_nonRadialBranchLower {M α : ℝ} (hM : 2 / 3 < M)
    (hα : nonRadialMinLoad M ≤ α) : nonRadialLoad M (nonRadialBranchLower M α) = α := by
  rw [nonRadialBranchLower_def, dite_eq_left ⟨hM, hα⟩]
  exact (existsUnique_nonRadialLoad_Ioc hM hα).exists.choose_spec.2
theorem nonRadialBranchLower_eq_iff {M α x : ℝ} (hM : 2 / 3 < M) (hα : nonRadialMinLoad M ≤ α)
    (hx : x ∈ Set.Ioc 0 (nonRadialMinStretch M)) :
    nonRadialBranchLower M α = x ↔ nonRadialLoad M x = α :=
  ⟨fun h ↦ h ▸ nonRadialLoad_nonRadialBranchLower hM hα, fun h ↦
    (strictAntiOn_nonRadialLoad_Ioc hM).injOn (nonRadialBranchLower_mem_Ioc hM hα) hx
      ((nonRadialLoad_nonRadialBranchLower hM hα).trans h.symm)⟩
@[simp, grind =] theorem nonRadialBranchLower_nonRadialLoad {M x : ℝ} (hM : 2 / 3 < M)
    (hx : x ∈ Set.Ioc 0 (nonRadialMinStretch M)) : nonRadialBranchLower M (nonRadialLoad M x) = x :=
  (nonRadialBranchLower_eq_iff hM (nonRadialMinLoad_le hM hx.1) hx).mpr rfl

/-- At `critLoad M`, `nonRadialBranchLower M (critLoad M) = critRadialStretch M`. -/
@[simp, grind =] theorem nonRadialBranchLower_critLoad {M : ℝ} (hM : 2 / 3 < M) :
    nonRadialBranchLower M (critLoad M) = critRadialStretch M :=
  (nonRadialBranchLower_eq_iff hM (nonRadialMinLoad_lt_critLoad hM).le
    ⟨critRadialStretch_pos M, (critRadialStretch_lt_nonRadialMinStretch hM).le⟩).mpr
    (nonRadialLoad_critRadialStretch hM)

/-- For `M > 2 / 3`, `nonRadialBranchLower M` is strictly decreasing on `[α^♭, ∞)`. -/
theorem strictAntiOn_nonRadialBranchLower {M : ℝ} (hM : 2 / 3 < M) :
    StrictAntiOn (nonRadialBranchLower M) (Set.Ici (nonRadialMinLoad M)) := fun _ h₁ _ h₂ hlt ↦
  by_contra fun hle ↦ by
    have := (strictAntiOn_nonRadialLoad_Ioc hM).antitoneOn
      (nonRadialBranchLower_mem_Ioc hM h₁) (nonRadialBranchLower_mem_Ioc hM h₂) (not_lt.mp hle)
    linarith [nonRadialLoad_nonRadialBranchLower hM h₁, nonRadialLoad_nonRadialBranchLower hM h₂]

/-- For `α ∈ [α^♭, α*)`, `critRadialStretch M < nonRadialBranchLower M α`. -/
theorem nonRadialBranchLower_gt_crit_of_lt {M α : ℝ} (hM : 2 / 3 < M)
    (hα₁ : nonRadialMinLoad M ≤ α) (hα₂ : α < critLoad M) :
    critRadialStretch M < nonRadialBranchLower M α :=
  nonRadialBranchLower_critLoad hM ▸
    strictAntiOn_nonRadialBranchLower hM hα₁ (nonRadialMinLoad_lt_critLoad hM).le hα₂

/-- For `α > critLoad M`, `nonRadialBranchLower M α < critRadialStretch M`. -/
theorem nonRadialBranchLower_lt_crit_of_gt {M α : ℝ} (hM : 2 / 3 < M) (hα : critLoad M < α) :
    nonRadialBranchLower M α < critRadialStretch M :=
  nonRadialBranchLower_critLoad hM ▸ strictAntiOn_nonRadialBranchLower hM
    (nonRadialMinLoad_lt_critLoad hM).le ((nonRadialMinLoad_lt_critLoad hM).le.trans hα.le) hα

private lemma continuousOn_Ici_of_strictMonoOn {f : ℝ → ℝ} {α₀ : ℝ}
    (hf : StrictMonoOn f (Set.Ici α₀))
    (hr : ∀ α ∈ Set.Ici α₀, ∀ b > f α, ∃ c ∈ Set.Ici α₀, f c ∈ Set.Ioc (f α) b)
    (hl : ∀ α ∈ Set.Ioi α₀, ∀ b < f α, ∃ c ∈ Set.Ici α₀, f c ∈ Set.Ico b (f α)) :
    ContinuousOn f (Set.Ici α₀) := fun _ hα ↦
  (eq_or_lt_of_le (show α₀ ≤ _ from hα)).elim
    (· ▸ hf.continuousWithinAt_right_of_exists_between self_mem_nhdsWithin (hr α₀ le_rfl))
    fun hgt ↦ (hf.continuousAt_of_exists_between (mem_nhds_iff.mpr
      ⟨Set.Ioi α₀, Set.Ioi_subset_Ici_self, isOpen_Ioi, hgt⟩) (hl _ hgt)
      (hr _ hgt.le)).continuousWithinAt

/-- For `M > 2 / 3`, `nonRadialBranchLower M` is continuous on `[nonRadialMinLoad M, ∞)`. -/
theorem continuousOn_nonRadialBranchLower {M : ℝ} (hM : 2 / 3 < M) :
    ContinuousOn (nonRadialBranchLower M) (Set.Ici (nonRadialMinLoad M)) := by
  set α₀ := nonRadialMinLoad M; set x₀ := nonRadialMinStretch M
  refine ContinuousOn.congr (ContinuousOn.neg (continuousOn_Ici_of_strictMonoOn
    (fun _ h₁ _ h₂ hlt ↦ neg_lt_neg (strictAntiOn_nonRadialBranchLower hM h₁ h₂ hlt))
    (fun α hα b hb ↦ by
      have hx := nonRadialBranchLower_mem_Ioc hM hα; set x := nonRadialBranchLower M α
      set y := max (-b) (x / 2); have hlt : y < x := max_lt (neg_lt.mpr hb) (half_lt_self hx.1)
      have hy : y ∈ Set.Ioc 0 x₀ := ⟨(half_pos hx.1).trans_le (le_max_right _ _),
        (hlt.trans_le hx.2).le⟩
      refine ⟨nonRadialLoad M y, hα.trans ((nonRadialLoad_nonRadialBranchLower hM hα :
        nonRadialLoad M x = α) ▸ (strictAntiOn_nonRadialLoad_Ioc hM hy hx hlt).le), ?_, ?_⟩ <;>
        simp only [nonRadialBranchLower_nonRadialLoad hM hy]
      exacts [neg_lt_neg hlt, by linarith [le_max_left (-b) (x / 2)]])
    (fun α hgt b hb ↦ by
      have hx := nonRadialBranchLower_mem_Ioc hM hgt.le; set x := nonRadialBranchLower M α
      have hlt : x < x₀ := lt_of_le_of_ne hx.2 fun heq ↦ (Set.mem_Ioi.mp hgt).ne
        (by rw [← nonRadialLoad_nonRadialBranchLower hM hgt.le]; exact
          show nonRadialLoad M x₀ = nonRadialLoad M x from congrArg _ heq.symm)
      set y := min (-b) ((x + x₀) / 2); have hyg : x < y := lt_min (lt_neg.mpr hb) (by linarith)
      have hy : y ∈ Set.Ioc 0 x₀ := ⟨hx.1.trans hyg, (min_le_right _ _).trans (by linarith)⟩
      refine ⟨nonRadialLoad M y, nonRadialMinLoad_le hM hy.1, ?_, ?_⟩ <;>
        simp only [nonRadialBranchLower_nonRadialLoad hM hy]
      exacts [by linarith [min_le_left (-b) ((x + x₀) / 2)], neg_lt_neg hyg])))
    fun _ _ ↦ (neg_neg _).symm

/-- Upper non-radial stretch branch `λ₁⁺(α) ∈ [λ^♭, ∞)` for `α ≥ nonRadialMinLoad M`. -/
noncomputable def nonRadialBranchUpper (M α : ℝ) : ℝ :=
  if h : 2 / 3 < M ∧ nonRadialMinLoad M ≤ α then
    (existsUnique_nonRadialLoad_Ici h.1 h.2).exists.choose else nonRadialMinStretch M
theorem nonRadialBranchUpper_def (M α : ℝ) : nonRadialBranchUpper M α =
    if h : 2 / 3 < M ∧ nonRadialMinLoad M ≤ α then
      (existsUnique_nonRadialLoad_Ici h.1 h.2).exists.choose else nonRadialMinStretch M := rfl
theorem nonRadialBranchUpper_mem_Ici {M α : ℝ} (hM : 2 / 3 < M) (hα : nonRadialMinLoad M ≤ α) :
    nonRadialBranchUpper M α ∈ Set.Ici (nonRadialMinStretch M) := by
  rw [nonRadialBranchUpper_def, dite_eq_left ⟨hM, hα⟩]
  exact (existsUnique_nonRadialLoad_Ici hM hα).exists.choose_spec.1
@[simp, grind =] theorem nonRadialLoad_nonRadialBranchUpper {M α : ℝ} (hM : 2 / 3 < M)
    (hα : nonRadialMinLoad M ≤ α) : nonRadialLoad M (nonRadialBranchUpper M α) = α := by
  rw [nonRadialBranchUpper_def, dite_eq_left ⟨hM, hα⟩]
  exact (existsUnique_nonRadialLoad_Ici hM hα).exists.choose_spec.2
theorem nonRadialBranchUpper_eq_iff {M α x : ℝ} (hM : 2 / 3 < M) (hα : nonRadialMinLoad M ≤ α)
    (hx : x ∈ Set.Ici (nonRadialMinStretch M)) :
    nonRadialBranchUpper M α = x ↔ nonRadialLoad M x = α :=
  ⟨fun h ↦ h ▸ nonRadialLoad_nonRadialBranchUpper hM hα, fun h ↦
    (strictMonoOn_nonRadialLoad_Ici hM).injOn (nonRadialBranchUpper_mem_Ici hM hα) hx
      ((nonRadialLoad_nonRadialBranchUpper hM hα).trans h.symm)⟩
@[simp, grind =] theorem nonRadialBranchUpper_nonRadialLoad {M x : ℝ} (hM : 2 / 3 < M)
    (hx : x ∈ Set.Ici (nonRadialMinStretch M)) : nonRadialBranchUpper M (nonRadialLoad M x) = x :=
  (nonRadialBranchUpper_eq_iff hM (nonRadialMinLoad_le hM
    ((nonRadialMinStretch_pos M).trans_le hx)) hx).mpr rfl

/-- The upper branch never meets the radial bifurcation stretch `critRadialStretch M`. -/
theorem nonRadialBranchUpper_ne_critRadialStretch {M α : ℝ} (hM : 2 / 3 < M)
    (hα : nonRadialMinLoad M ≤ α) : nonRadialBranchUpper M α ≠ critRadialStretch M :=
  (lt_of_lt_of_le (critRadialStretch_lt_nonRadialMinStretch hM)
    (nonRadialBranchUpper_mem_Ici hM hα)).ne'

/-- Along the upper branch, `λ₂(λ₁⁺(α)) < λ₁⁺(α)` for all `α ≥ nonRadialMinLoad M`. -/
theorem nonRadialBranchUpper_stretch2_lt {M α : ℝ} (hM : 2 / 3 < M) (hα : nonRadialMinLoad M ≤ α) :
    nonRadialStretch2 M (nonRadialBranchUpper M α) < nonRadialBranchUpper M α :=
  (nonRadialStretch2_lt_iff hM ((nonRadialMinStretch_pos M).trans_le
    (nonRadialBranchUpper_mem_Ici hM hα))).mpr
    ((critRadialStretch_lt_nonRadialMinStretch hM).trans_le (nonRadialBranchUpper_mem_Ici hM hα))

/-- For `M > 2 / 3`, `nonRadialBranchUpper M` is strictly increasing on `[α^♭, ∞)`. -/
theorem strictMonoOn_nonRadialBranchUpper {M : ℝ} (hM : 2 / 3 < M) :
    StrictMonoOn (nonRadialBranchUpper M) (Set.Ici (nonRadialMinLoad M)) := fun _ h₁ _ h₂ hlt ↦
  by_contra fun hge ↦ by
    have := (strictMonoOn_nonRadialLoad_Ici hM).monotoneOn
      (nonRadialBranchUpper_mem_Ici hM h₂) (nonRadialBranchUpper_mem_Ici hM h₁) (not_lt.mp hge)
    linarith [nonRadialLoad_nonRadialBranchUpper hM h₁, nonRadialLoad_nonRadialBranchUpper hM h₂]

/-- For `M > 2 / 3`, `nonRadialBranchUpper M` is continuous on `[nonRadialMinLoad M, ∞)`. -/
theorem continuousOn_nonRadialBranchUpper {M : ℝ} (hM : 2 / 3 < M) :
    ContinuousOn (nonRadialBranchUpper M) (Set.Ici (nonRadialMinLoad M)) := by
  set x₀ := nonRadialMinStretch M
  refine continuousOn_Ici_of_strictMonoOn (strictMonoOn_nonRadialBranchUpper hM)
    (fun α hα b hb ↦ by
      have hx := nonRadialBranchUpper_mem_Ici hM hα; have hy : x₀ ≤ b := hx.trans hb.le
      refine ⟨nonRadialLoad M b, hα.trans ((nonRadialLoad_nonRadialBranchUpper hM hα) ▸
        (strictMonoOn_nonRadialLoad_Ici hM hx hy hb).le),
        (nonRadialBranchUpper_nonRadialLoad hM hy).symm ▸ hb,
        (nonRadialBranchUpper_nonRadialLoad hM hy).le⟩)
    (fun α hgt b hb ↦ by
      have hx := nonRadialBranchUpper_mem_Ici hM hgt.le; set x := nonRadialBranchUpper M α
      have hgt' : x₀ < x := lt_of_le_of_ne hx fun heq ↦ (Set.mem_Ioi.mp hgt).ne
        (by rw [← nonRadialLoad_nonRadialBranchUpper hM hgt.le]; exact congrArg _ heq)
      set y := max b ((x₀ + x) / 2); have hy : x₀ ≤ y := le_trans (by linarith) (le_max_right _ _)
      refine ⟨nonRadialLoad M y, nonRadialMinLoad_le hM ((nonRadialMinStretch_pos M).trans_le hy),
        ?_, ?_⟩ <;> rw [nonRadialBranchUpper_nonRadialLoad hM hy]
      exacts [le_max_left _ _, max_lt hb (by linarith)])

/-- **Global non-injectivity of `cgBiotStress M`**: `cgBiotStress M` is not injective on
`PosDefMatrix 3` for `M > 2 / 3`. -/
theorem not_injOn_cgBiotStress {M : ℝ} (hM : 2 / 3 < M) :
    ¬ Set.InjOn (cgBiotStress M) (Elasticity.PosDefMatrix 3) := by
  intro hinj; set x₀ := nonRadialMinStretch M; set y₀ := nonRadialStretch2 M x₀
  have hv₂ : ∀ i : Fin 3, 0 < (![x₀, x₀, y₀] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> first | exact nonRadialMinStretch_pos M |
      exact nonRadialStretch2_pos hM (nonRadialMinStretch_pos M)
  have hU_eq := hinj
    (Matrix.PosDef.smul Matrix.PosDef.one (radialStretchSol_pos M (nonRadialMinLoad M)))
    (Matrix.posDef_diagonal_iff.mpr hv₂) ((cgBiotStress_radialStretchSol hM _).trans
      (cgBiotStress_nonRadialCurve_eq hM (nonRadialMinStretch_pos M)).symm)
  exact (nonRadialStretch2_minStretch_lt hM).ne'
    ((by simpa using congrFun (congrFun hU_eq 0) 0 :
      radialStretchSol M (nonRadialMinLoad M) = x₀).symm.trans
      (by simpa using congrFun (congrFun hU_eq 2) 2))

end BranchesAndTrichotomy

end Papers.arxiv_2408_03821
