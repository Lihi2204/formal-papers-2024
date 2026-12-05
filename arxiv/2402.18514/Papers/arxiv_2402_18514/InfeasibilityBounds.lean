module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Hough, Stephen A. Vavasis, "A
   Primal-Dual Frank-Wolfe Algorithm for Linear Programming", arXiv:2402.18514,
   https://arxiv.org/abs/2402.18514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18514.Defs

/-!
# LP Objective-Infeasibility Bounds and Saddle-Point Gap Perturbation

Formalization under standard Lean axioms of Sections 3.3 (Lemmas 3 and 4) and 4 (relating the
potential function $U_k$ to the standard primal-dual saddle-point gap) of Hough and Vavasis
(`arXiv:2402.18514`).

## Main declarations

- **Primal objective-infeasibility bound**: `strongDuality_eq_of_isPrimalOptimal_of_isDualOptimal`,
  `isPrimalFeasible_shiftedPrimal`, `nonneg_dotProduct_of_isPrimalOptimal_of_mulVec_eq_zero`,
  `not_exists_recessionRay_of_isPrimalOptimal`, `bddBelow_shiftedPrimal_of_isPrimalOptimal`,
  `exists_shiftedDualOptimal_of_isPrimalOptimal`, `primal_obj_ge_sub_linfNorm_mul_l1Norm`,
  `primal_obj_ge_of_isPrimalOptimal`.
- **Dual objective-infeasibility bound**: `isDualFeasible_shiftedDual`,
  `dotProduct_nonpos_of_isDualOptimal_of_mulVec_transpose_le_zero`,
  `not_exists_dualRecessionRay_of_isDualOptimal`, `bddAbove_shiftedDual_of_isDualOptimal`,
  `exists_shiftedPrimalOptimal_of_isDualOptimal`, `dual_obj_le_add_l1Norm_mul_dualInfeasibility`,
  `dual_obj_le_of_isDualOptimal`.
- **General saddle-point primal-dual gap**: `primalDualGap`, `primalDualGap_nonneg`,
  `primalDualGap_eq_sSup_sub_sInf`, `isGreatest_primalDualGap_of_isMinOn_isMaxOn`,
  `primalDualGap_eq_of_isMinOn_isMaxOn`, `not_bddAbove_unregularized_saddleLagrangian`.
- **FWLP-P modified saddle gap and perturbation bounds**: `fwlppSaddleGap`,
  `isGreatest_fwlppSaddleGap`, `fwlppSaddleGap_eq`, `fwlppPotential_le_fwlppSaddleGap`,
  `fwlppSaddleGap_sub_potential_le`, `abs_fwlppSaddleGap_sub_potential_le`,
  `abs_fwlppSaddleGap_sub_potential_le_triangle`, `abs_fwlppSaddleGap_sub_potential_le_explicit`.

## Source correspondence

Anchored to `fwlp.tex` (`arXiv:2402.18514`):
- Section 3.3, `\label{lem:primal-bound}` / `\label{lem:primdist}`, `\eqref{eq:sklp}`,
  `\eqref{eq:skdlp}`, `\eqref{eq:primst}` (lines 568–621): `isPrimalFeasible_shiftedPrimal`,
  `not_exists_recessionRay_of_isPrimalOptimal`, `bddBelow_shiftedPrimal_of_isPrimalOptimal`,
  `exists_shiftedDualOptimal_of_isPrimalOptimal`, `primal_obj_ge_sub_linfNorm_mul_l1Norm`,
  `primal_obj_ge_of_isPrimalOptimal`.
- Section 3.3, `\label{lem:dual-bound}` / `\label{lem:dualdist}`, `\eqref{eq:dldu}`,
  `\eqref{eq:pldu}`, `\eqref{eq:dumst}` (lines 624–684): `isDualFeasible_shiftedDual`,
  `not_exists_dualRecessionRay_of_isDualOptimal`, `bddAbove_shiftedDual_of_isDualOptimal`,
  `exists_shiftedPrimalOptimal_of_isDualOptimal`, `dual_obj_le_add_l1Norm_mul_dualInfeasibility`,
  `dual_obj_le_of_isDualOptimal`.
- Section 4, `\eqref{eq:pd_gap}`, and lines 796–852:
  `primalDualGap`, `primalDualGap_eq_sSup_sub_sInf`,
  `isGreatest_primalDualGap_of_isMinOn_isMaxOn`, `primalDualGap_eq_of_isMinOn_isMaxOn`,
  `not_bddAbove_unregularized_saddleLagrangian`, `fwlppSaddleGap`, `isGreatest_fwlppSaddleGap`,
  `fwlppSaddleGap_eq`, `fwlppPotential_le_fwlppSaddleGap`, `fwlppSaddleGap_sub_potential_le`,
  `abs_fwlppSaddleGap_sub_potential_le_triangle`, `abs_fwlppSaddleGap_sub_potential_le_explicit`.

## Formalization Notes

None.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2402_18514

/-! ### Strong Duality Helper and Primal Objective-Infeasibility Bound -/

section PrimalInfeasibilityBound

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {c xStar xHat : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}

/-- Zero duality gap `⟪c, xStar⟫ = ⟪b, yStar⟫` for any primal-dual optimal LP pair. -/
theorem strongDuality_eq_of_isPrimalOptimal_of_isDualOptimal
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp) :
    ⟪c, xStar⟫ = ⟪b, yStar⟫ := by
  obtain ⟨y', hy', hEq'⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hxStar
  rw [real_inner_eq_dotProduct, real_inner_eq_dotProduct]
  exact le_antisymm (hEq'.symm.trans_le (hyStar.dotProduct_le hy'))
    (LinearProgramming.weak_duality hxStar.isPrimalFeasible hyStar.isDualFeasible)

/-- A nonnegative vector `xHat` is primal feasible for the shifted standard-form LP with
right-hand side `b - kVec` where `kVec = b - A xHat`. -/
theorem isPrimalFeasible_shiftedPrimal (hxHat : ∀ j, 0 ≤ xHat j)
    {kVec : EuclideanSpace ℝ (Fin m)} (hkVec : kVec = b - Matrix.toEuclideanLin A xHat) :
    LinearProgramming.IsPrimalFeasible A (b - kVec).ofLp xHat.ofLp := by
  refine ⟨?_, hxHat⟩
  rw [hkVec, sub_sub_cancel, ofLp_toEuclideanLin]

/-- If `(A, b, c)` has a primal optimal solution `xStar`, then no recession ray `w ≥ 0` with
`A *ᵥ w = 0` can have strictly negative cost `c ⬝ᵥ w < 0`. -/
theorem nonneg_dotProduct_of_isPrimalOptimal_of_mulVec_eq_zero
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) (hAw : A *ᵥ w = 0) :
    0 ≤ c.ofLp ⬝ᵥ w := by
  have hfeas : LinearProgramming.IsPrimalFeasible A b.ofLp (xStar.ofLp + w) := by
    refine ⟨?_, fun j ↦ add_nonneg (hxStar.isPrimalFeasible.nonneg j) (hw j)⟩
    rw [Matrix.mulVec_add, hxStar.isPrimalFeasible.mulVec_eq, hAw, add_zero]
  have hle := hxStar.le_dotProduct hfeas
  rw [dotProduct_add] at hle
  linarith

/-- Nonexistence of a primal unboundedness certificate `w ≥ 0` with `A *ᵥ w = 0` and
`c ⬝ᵥ w < 0` when `(A, b, c)` admits a primal optimal solution. -/
theorem not_exists_recessionRay_of_isPrimalOptimal
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp) :
    ¬ ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ A *ᵥ w = 0 ∧ c.ofLp ⬝ᵥ w < 0 := by
  rintro ⟨w, hw, hAw, hlt⟩
  exact hlt.not_ge (nonneg_dotProduct_of_isPrimalOptimal_of_mulVec_eq_zero hxStar hw hAw)

/-- Whenever `(A, b, c)` has a primal optimal solution, the primal objective image of the shifted
LP with right-hand side `bShift` is bounded below. -/
theorem bddBelow_shiftedPrimal_of_isPrimalOptimal
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (bShift : EuclideanSpace ℝ (Fin m)) :
    BddBelow ((c.ofLp ⬝ᵥ ·) '' {x | LinearProgramming.IsPrimalFeasible A bShift.ofLp x}) := by
  obtain ⟨y₀, hy₀, -⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hxStar
  refine ⟨bShift.ofLp ⬝ᵥ y₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact LinearProgramming.weak_duality hx hy₀

/-- Strong duality and dual attainment for the shifted LP with right-hand side `b - kVec` when
`kVec = b - A xHat`, `xHat ≥ 0`, and `(A, b, c)` has a primal optimal solution. -/
theorem exists_shiftedDualOptimal_of_isPrimalOptimal
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hxHat : ∀ j, 0 ≤ xHat j) {kVec : EuclideanSpace ℝ (Fin m)}
    (hkVec : kVec = b - Matrix.toEuclideanLin A xHat) :
    ∃ (xOpt : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m)),
      LinearProgramming.IsPrimalOptimal A (b - kVec).ofLp c.ofLp xOpt.ofLp ∧
        LinearProgramming.IsDualOptimal A (b - kVec).ofLp c.ofLp yHat.ofLp ∧
        ⟪c, xOpt⟫ = ⟪b - kVec, yHat⟫ := by
  have hfeas : LinearProgramming.IsPrimalFeasible A (b - kVec).ofLp xHat.ofLp :=
    isPrimalFeasible_shiftedPrimal hxHat hkVec
  have hbdd := bddBelow_shiftedPrimal_of_isPrimalOptimal hxStar (b - kVec)
  obtain ⟨x', y', hx', hy', hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow
      ⟨xHat.ofLp, hfeas⟩ hbdd
  refine ⟨WithLp.toLp 2 x', WithLp.toLp 2 y', hx', hy', ?_⟩
  simpa only [real_inner_eq_dotProduct] using hEq

/-- Dual attainment for the shifted LP directly via `exists_isDualOptimal_of_isPrimalOptimal`. -/
theorem exists_isDualOptimal_shiftedPrimal_of_isPrimalOptimal
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hxHat : ∀ j, 0 ≤ xHat j) {kVec : EuclideanSpace ℝ (Fin m)}
    (hkVec : kVec = b - Matrix.toEuclideanLin A xHat) :
    ∃ yHat : EuclideanSpace ℝ (Fin m),
      LinearProgramming.IsDualOptimal A (b - kVec).ofLp c.ofLp yHat.ofLp ∧
        ⟪b - kVec, yHat⟫ ≤ ⟪c, xHat⟫ := by
  have hfeas : LinearProgramming.IsPrimalFeasible A (b - kVec).ofLp xHat.ofLp :=
    isPrimalFeasible_shiftedPrimal hxHat hkVec
  obtain ⟨xOpt, -, hxOpt, -, -⟩ := exists_shiftedDualOptimal_of_isPrimalOptimal hxStar hxHat hkVec
  obtain ⟨y', hy', -⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hxOpt
  let yHat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y'
  refine ⟨yHat, hy', ?_⟩
  rw [real_inner_eq_dotProduct, real_inner_eq_dotProduct]
  exact LinearProgramming.weak_duality hfeas hy'.isDualFeasible

/-- Primal objective-improvement vs. infeasibility bound: for any primal-dual optimal pair
`(xStar, yStar)` and any nonnegative `xHat`,
`⟪c, xStar⟫ - ‖yStar.ofLp‖ * ‖WithLp.toLp 1 (b - A xHat).ofLp‖ ≤ ⟪c, xHat⟫`. -/
theorem primal_obj_ge_sub_linfNorm_mul_l1Norm
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hxHat : ∀ j, 0 ≤ xHat j) :
    ⟪c, xStar⟫ - ‖yStar.ofLp‖ * ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A xHat).ofLp‖ ≤
      ⟪c, xHat⟫ := by
  set kVec : EuclideanSpace ℝ (Fin m) := b - Matrix.toEuclideanLin A xHat
  obtain ⟨yHat, hyHat, hweak⟩ :=
    exists_isDualOptimal_shiftedPrimal_of_isPrimalOptimal hxStar hxHat rfl
  have hstrong : ⟪c, xStar⟫ = ⟪b, yStar⟫ :=
    strongDuality_eq_of_isPrimalOptimal_of_isDualOptimal hxStar hyStar
  have hsplit : ⟪b, yStar⟫ = ⟪b - kVec, yStar⟫ + ⟪kVec, yStar⟫ := by
    rw [← inner_add_left, sub_add_cancel]
  have hholder : ⟪kVec, yStar⟫ ≤ ‖WithLp.toLp 1 kVec.ofLp‖ * ‖yStar.ofLp‖ :=
    inner_le_l1Norm_mul_linfNorm kVec yStar
  have hdual : ⟪b - kVec, yStar⟫ ≤ ⟪b - kVec, yHat⟫ := by
    rw [real_inner_eq_dotProduct, real_inner_eq_dotProduct]
    exact hyHat.dotProduct_le hyStar.isDualFeasible
  rw [hstrong, hsplit]
  have hle : ⟪b - kVec, yStar⟫ + ⟪kVec, yStar⟫ ≤
      ⟪c, xHat⟫ + ‖WithLp.toLp 1 kVec.ofLp‖ * ‖yStar.ofLp‖ := by linarith
  linarith [mul_comm ‖yStar.ofLp‖ ‖WithLp.toLp 1 kVec.ofLp‖]

/-- Primal objective-improvement vs. infeasibility bound assuming only primal optimality `hxStar`,
producing an optimal dual witness `yStar`. -/
theorem primal_obj_ge_of_isPrimalOptimal
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hxHat : ∀ j, 0 ≤ xHat j) :
    ∃ yStar : EuclideanSpace ℝ (Fin m),
      LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp ∧
        ⟪c, xStar⟫ - ‖yStar.ofLp‖ * ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A xHat).ofLp‖ ≤
          ⟪c, xHat⟫ := by
  obtain ⟨y, hy, -⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hxStar
  exact ⟨WithLp.toLp 2 y, hy, primal_obj_ge_sub_linfNorm_mul_l1Norm hxStar hy hxHat⟩

/-- Uniform version of `primal_obj_ge_of_isPrimalOptimal` choosing a single `yStar` valid for all
nonnegative vectors `xHat`. -/
theorem exists_isDualOptimal_forall_primal_obj_ge
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp) :
    ∃ yStar : EuclideanSpace ℝ (Fin m),
      LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp ∧
        ∀ xHat : EuclideanSpace ℝ (Fin n), (∀ j, 0 ≤ xHat j) →
          ⟪c, xStar⟫ -
              ‖yStar.ofLp‖ * ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A xHat).ofLp‖ ≤
            ⟪c, xHat⟫ := by
  obtain ⟨y, hy, -⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hxStar
  exact ⟨WithLp.toLp 2 y, hy, fun _ hxHat ↦ primal_obj_ge_sub_linfNorm_mul_l1Norm hxStar hy hxHat⟩

end PrimalInfeasibilityBound

/-! ### Shifted Dual Strong Duality and Dual Objective-Infeasibility Bound -/

section DualInfeasibilityBound

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {c xStar : EuclideanSpace ℝ (Fin n)} {yStar yHat : EuclideanSpace ℝ (Fin m)}

/-- Any dual vector `yHat` is dual feasible for the shifted cost vector
`c.ofLp + fun _ ↦ dualInfeasibility A c yHat`. -/
theorem isDualFeasible_shiftedDual (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m)) :
    LinearProgramming.IsDualFeasible A (c.ofLp + fun _ ↦ dualInfeasibility A c yHat) yHat.ofLp :=
  fun j ↦ mulVec_transpose_le_add_dualInfeasibility A c yHat j

/-- If `(A, b, c)` has a dual optimal solution `yStar`, then every dual recession direction
`z` with `Aᵀ *ᵥ z ≤ 0` satisfies `b ⬝ᵥ z ≤ 0`. -/
theorem dotProduct_nonpos_of_isDualOptimal_of_mulVec_transpose_le_zero
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    {z : Fin m → ℝ} (hz : ∀ j, (Aᵀ *ᵥ z) j ≤ 0) :
    b.ofLp ⬝ᵥ z ≤ 0 := by
  have hfeas : LinearProgramming.IsDualFeasible A c.ofLp (yStar.ofLp + z) := fun j ↦ by
    rw [Matrix.mulVec_add, Pi.add_apply]
    exact (add_le_add (hyStar.isDualFeasible.le j) (hz j)).trans_eq (add_zero _)
  have hle := hyStar.dotProduct_le hfeas
  rw [dotProduct_add] at hle
  linarith

/-- Nonexistence of a dual unboundedness certificate `z` with `Aᵀ *ᵥ z ≤ 0` and `0 < b ⬝ᵥ z`
when `(A, b, c)` admits a dual optimal solution. -/
theorem not_exists_dualRecessionRay_of_isDualOptimal
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp) :
    ¬ ∃ z : Fin m → ℝ, (∀ j, (Aᵀ *ᵥ z) j ≤ 0) ∧ 0 < b.ofLp ⬝ᵥ z := by
  rintro ⟨z, hz, hpos⟩
  exact hpos.not_ge (dotProduct_nonpos_of_isDualOptimal_of_mulVec_transpose_le_zero hyStar hz)

/-- Whenever `(A, b, c)` has a dual optimal solution, the dual objective image of the shifted
dual LP with cost `cShift` is bounded above. -/
theorem bddAbove_shiftedDual_of_isDualOptimal
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (cShift : Fin n → ℝ) :
    BddAbove ((b.ofLp ⬝ᵥ ·) '' {y | LinearProgramming.IsDualFeasible A cShift y}) := by
  obtain ⟨x₀, hx₀, -⟩ := LinearProgramming.exists_isPrimalFeasible_of_isDualOptimal hyStar
  refine ⟨cShift ⬝ᵥ x₀, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact LinearProgramming.weak_duality hx₀ hy

/-- Strong duality and primal attainment for the shifted LP with cost
`c.ofLp + fun _ ↦ dualInfeasibility A c yHat` when `(A, b, c)` has a dual optimal solution. -/
theorem exists_shiftedPrimalOptimal_of_isDualOptimal
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (yHat : EuclideanSpace ℝ (Fin m)) :
    ∃ (xHat : EuclideanSpace ℝ (Fin n)) (yOpt : EuclideanSpace ℝ (Fin m)),
      LinearProgramming.IsPrimalOptimal A b.ofLp
          (c.ofLp + fun _ ↦ dualInfeasibility A c yHat) xHat.ofLp ∧
        LinearProgramming.IsDualOptimal A b.ofLp
          (c.ofLp + fun _ ↦ dualInfeasibility A c yHat) yOpt.ofLp ∧
        (c.ofLp + fun _ ↦ dualInfeasibility A c yHat) ⬝ᵥ xHat.ofLp = ⟪b, yOpt⟫ := by
  obtain ⟨x₀, hx₀, -⟩ := LinearProgramming.exists_isPrimalFeasible_of_isDualOptimal hyStar
  obtain ⟨x', y', hx', hy', hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      ⟨x₀, hx₀⟩ ⟨yHat.ofLp, isDualFeasible_shiftedDual A c yHat⟩
  refine ⟨WithLp.toLp 2 x', WithLp.toLp 2 y', hx', hy', ?_⟩
  simpa only [real_inner_eq_dotProduct] using hEq

private lemma const_dotProduct_nonneg_eq_l1Norm_mul {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j, 0 ≤ x j) (l : ℝ) :
    (fun _ : Fin n ↦ l) ⬝ᵥ x.ofLp = ‖WithLp.toLp 1 x.ofLp‖ * l := by
  rw [dotProduct, l1Norm_toLp_ofLp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_of_nonneg (hx j), mul_comm]

/-- Dual objective-improvement vs. infeasibility bound: for any primal-dual optimal pair
`(xStar, yStar)` and any `yHat`,
`⟪b, yHat⟫ ≤ ⟪b, yStar⟫ + ‖WithLp.toLp 1 xStar.ofLp‖ * dualInfeasibility A c yHat`. -/
theorem dual_obj_le_add_l1Norm_mul_dualInfeasibility
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (yHat : EuclideanSpace ℝ (Fin m)) :
    ⟪b, yHat⟫ ≤ ⟪b, yStar⟫ + ‖WithLp.toLp 1 xStar.ofLp‖ * dualInfeasibility A c yHat := by
  set l : ℝ := dualInfeasibility A c yHat
  obtain ⟨xHat, -, hxHat, -, -⟩ := exists_shiftedPrimalOptimal_of_isDualOptimal hyStar yHat
  have hstrong : ⟪c, xStar⟫ = ⟪b, yStar⟫ :=
    strongDuality_eq_of_isPrimalOptimal_of_isDualOptimal hxStar hyStar
  have hshift : (c.ofLp + fun _ ↦ l) ⬝ᵥ xStar.ofLp =
      ⟪b, yStar⟫ + ‖WithLp.toLp 1 xStar.ofLp‖ * l := by
    rw [add_dotProduct, const_dotProduct_nonneg_eq_l1Norm_mul hxStar.isPrimalFeasible.nonneg,
      ← real_inner_eq_dotProduct, hstrong]
  have hopt : (c.ofLp + fun _ ↦ l) ⬝ᵥ xHat.ofLp ≤ (c.ofLp + fun _ ↦ l) ⬝ᵥ xStar.ofLp :=
    hxHat.le_dotProduct hxStar.isPrimalFeasible
  have hweak : ⟪b, yHat⟫ ≤ (c.ofLp + fun _ ↦ l) ⬝ᵥ xHat.ofLp := by
    rw [real_inner_eq_dotProduct]
    exact LinearProgramming.weak_duality hxHat.isPrimalFeasible
      (isDualFeasible_shiftedDual A c yHat)
  linarith

/-- Dual objective-improvement vs. infeasibility bound assuming only dual optimality `hyStar`,
producing an optimal primal witness `xStar`. -/
theorem dual_obj_le_of_isDualOptimal
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (yHat : EuclideanSpace ℝ (Fin m)) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp ∧
        ⟪b, yHat⟫ ≤ ⟪b, yStar⟫ + ‖WithLp.toLp 1 xStar.ofLp‖ * dualInfeasibility A c yHat := by
  obtain ⟨x, hx, -⟩ := LinearProgramming.exists_isPrimalOptimal_of_isDualOptimal hyStar
  exact ⟨WithLp.toLp 2 x, hx, dual_obj_le_add_l1Norm_mul_dualInfeasibility hx hyStar yHat⟩

/-- Uniform version of `dual_obj_le_of_isDualOptimal` choosing a single `xStar` valid for all
dual vectors `yHat`. -/
theorem exists_isPrimalOptimal_forall_dual_obj_le
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp ∧
        ∀ yHat : EuclideanSpace ℝ (Fin m),
          ⟪b, yHat⟫ ≤ ⟪b, yStar⟫ + ‖WithLp.toLp 1 xStar.ofLp‖ * dualInfeasibility A c yHat := by
  obtain ⟨x, hx, -⟩ := LinearProgramming.exists_isPrimalOptimal_of_isDualOptimal hyStar
  exact ⟨WithLp.toLp 2 x, hx,
    fun yHat ↦ dual_obj_le_add_l1Norm_mul_dualInfeasibility hx hyStar yHat⟩

end DualInfeasibilityBound

/-! ### General Saddle-Point Primal-Dual Gap and Unregularized Unboundedness -/

section SaddlePrimalDualGap

section GeneralGap

variable {α β : Type*}

/-- General saddle-point primal-dual gap `sup {f x y' - f x' y : (x', y') ∈ X ×ˢ Y}` at `(x, y)`.
-/
@[expose] noncomputable def primalDualGap (f : α → β → ℝ)
    (X : Set α) (Y : Set β) (x : α) (y : β) : ℝ :=
  sSup ((fun p : α × β ↦ f x p.2 - f p.1 y) '' (X ×ˢ Y))

lemma primalDualGap_def (f : α → β → ℝ) (X : Set α) (Y : Set β) (x : α) (y : β) :
    primalDualGap f X Y x y = sSup ((fun p : α × β ↦ f x p.2 - f p.1 y) '' (X ×ˢ Y)) := rfl

variable {f : α → β → ℝ} {X : Set α} {Y : Set β}

/-- Any pair `(x', y') ∈ X ×ˢ Y` lower-bounds `primalDualGap f X Y x y` whenever the gap image
is bounded above. -/
theorem le_primalDualGap {x x' : α} {y y' : β}
    (hbdd : BddAbove ((fun p : α × β ↦ f x p.2 - f p.1 y) '' (X ×ˢ Y)))
    (hx' : x' ∈ X) (hy' : y' ∈ Y) :
    f x y' - f x' y ≤ primalDualGap f X Y x y :=
  le_csSup hbdd ⟨(x', y'), ⟨hx', hy'⟩, rfl⟩

/-- Whenever `(x, y) ∈ X ×ˢ Y`, the primal-dual gap `primalDualGap f X Y x y` is nonnegative. -/
theorem primalDualGap_nonneg {x : α} {y : β} (hx : x ∈ X) (hy : y ∈ Y) :
    0 ≤ primalDualGap f X Y x y := by
  by_cases hbdd : BddAbove ((fun p : α × β ↦ f x p.2 - f p.1 y) '' (X ×ˢ Y))
  · simpa only [sub_self] using le_primalDualGap hbdd hx hy
  · rw [primalDualGap_def, Real.sSup_of_not_bddAbove hbdd]

/-- Boundedness above of the separable saddle-gap image from boundedness of the two factors. -/
theorem bddAbove_saddleGap_of_bddAbove_of_bddBelow {x : α} {y : β}
    (hBddY : BddAbove ((f x) '' Y)) (hBddX : BddBelow ((fun x' ↦ f x' y) '' X)) :
    BddAbove ((fun p : α × β ↦ f x p.2 - f p.1 y) '' (X ×ˢ Y)) := by
  obtain ⟨M, hM⟩ := hBddY; obtain ⟨m, hm⟩ := hBddX
  refine ⟨M - m, ?_⟩
  rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩
  exact sub_le_sub (hM ⟨y', hy', rfl⟩) (hm ⟨x', hx', rfl⟩)

/-- Separable decomposition `primalDualGap f X Y x y = sSup ((f x) '' Y) - sInf ((f · y) '' X)`
for nonempty sets with bounded factor images. -/
theorem primalDualGap_eq_sSup_sub_sInf {x : α} {y : β}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hBddY : BddAbove ((f x) '' Y)) (hBddX : BddBelow ((fun x' ↦ f x' y) '' X)) :
    primalDualGap f X Y x y = sSup ((f x) '' Y) - sInf ((fun x' ↦ f x' y) '' X) := by
  have hBdd := bddAbove_saddleGap_of_bddAbove_of_bddBelow hBddY hBddX
  have hSX : ((fun x' ↦ f x' y) '' X).Nonempty := hX.image _
  have hSY : ((f x) '' Y).Nonempty := hY.image _
  refine le_antisymm ?_ ?_
  · rw [primalDualGap_def]
    refine csSup_le ((hX.prod hY).image _) ?_
    rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩
    exact sub_le_sub (le_csSup hBddY ⟨y', hy', rfl⟩) (csInf_le hBddX ⟨x', hx', rfl⟩)
  · have hsup : sSup ((f x) '' Y) ≤ primalDualGap f X Y x y + sInf ((fun x' ↦ f x' y) '' X) := by
      refine csSup_le hSY ?_
      rintro _ ⟨y', hy', rfl⟩
      have hle_inf : f x y' - primalDualGap f X Y x y ≤ sInf ((fun x' ↦ f x' y) '' X) := by
        refine le_csInf hSX ?_
        rintro _ ⟨x', hx', rfl⟩
        linarith [le_primalDualGap hBdd hx' hy']
      linarith
    linarith

/-- Attainment of `IsGreatest` for `primalDualGap` from a primal minimizer `xHat` and a dual
maximizer `yHat`. -/
theorem isGreatest_primalDualGap_of_isMinOn_isMaxOn {x xHat : α} {y yHat : β}
    (hxHat : xHat ∈ X) (hxMin : IsMinOn (fun x' ↦ f x' y) X xHat)
    (hyHat : yHat ∈ Y) (hyMax : IsMaxOn (fun y' ↦ f x y') Y yHat) :
    IsGreatest ((fun p : α × β ↦ f x p.2 - f p.1 y) '' (X ×ˢ Y)) (f x yHat - f xHat y) := by
  refine ⟨⟨(xHat, yHat), ⟨hxHat, hyHat⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩
  exact sub_le_sub (hyMax hy') (hxMin hx')

/-- Exact evaluation `primalDualGap f X Y x y = f x yHat - f xHat y` when `xHat` minimizes
`f · y` on `X` and `yHat` maximizes `f x ·` on `Y`. -/
theorem primalDualGap_eq_of_isMinOn_isMaxOn {x xHat : α} {y yHat : β}
    (hxHat : xHat ∈ X) (hxMin : IsMinOn (fun x' ↦ f x' y) X xHat)
    (hyHat : yHat ∈ Y) (hyMax : IsMaxOn (fun y' ↦ f x y') Y yHat) :
    primalDualGap f X Y x y = f x yHat - f xHat y :=
  (isGreatest_primalDualGap_of_isMinOn_isMaxOn hxHat hxMin hyHat hyMax).csSup_eq

/-- For `(x, y) ∈ X ×ˢ Y` with a bounded gap image, `primalDualGap f X Y x y = 0` iff `(x, y)`
is a saddle point of `f` on `X ×ˢ Y`. -/
theorem primalDualGap_eq_zero_iff_saddle {x : α} {y : β} (hx : x ∈ X) (hy : y ∈ Y)
    (hbdd : BddAbove ((fun p : α × β ↦ f x p.2 - f p.1 y) '' (X ×ˢ Y))) :
    primalDualGap f X Y x y = 0 ↔ (∀ y' ∈ Y, f x y' ≤ f x y) ∧ (∀ x' ∈ X, f x y ≤ f x' y) := by
  refine ⟨fun h0 ↦ ⟨fun y' hy' ↦ ?_, fun x' hx' ↦ ?_⟩, fun ⟨hmax, hmin⟩ ↦ ?_⟩
  · linarith [(le_primalDualGap hbdd hx hy').trans_eq h0]
  · linarith [(le_primalDualGap hbdd hx' hy).trans_eq h0]
  · simpa [sub_self] using primalDualGap_eq_of_isMinOn_isMaxOn hx (fun _ hx' ↦ hmin _ hx')
      hy (fun _ hy' ↦ hmax _ hy')

end GeneralGap

/-- Whenever `b - A x ≠ 0` and `X` is nonempty, the unregularized saddle-point gap over
`X ×ˢ Set.univ` is unbounded above. -/
theorem not_bddAbove_unregularized_saddleLagrangian_of_nonempty {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (hres : b - Matrix.toEuclideanLin A x ≠ 0) :
    ¬ BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        saddleLagrangian A b c x p.2 - saddleLagrangian A b c p.1 y) '' (X ×ˢ Set.univ)) := by
  rintro ⟨M, hM⟩
  obtain ⟨r₀, hr₀⟩ := hX
  set u : EuclideanSpace ℝ (Fin m) := b - Matrix.toEuclideanLin A x
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hres)
  set t : ℝ := (M - ⟪c, x⟫ + saddleLagrangian A b c r₀ y + 1) / ‖u‖ ^ 2
  have hle := hM ⟨(r₀, t • u), ⟨hr₀, Set.mem_univ _⟩, rfl⟩
  have hval : saddleLagrangian A b c x (t • u) - saddleLagrangian A b c r₀ y = M + 1 := by
    rw [saddleLagrangian_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change ⟪c, x⟫ + t * ‖u‖ ^ 2 - saddleLagrangian A b c r₀ y = M + 1
    dsimp only [t]; rw [div_mul_cancel₀ _ hu2.ne']; ring
  linarith

/-- For any primal residual `b - A x ≠ 0`, the unregularized LP saddle-point gap over
`{r | ∀ j, 0 ≤ r j} ×ˢ Set.univ` is unbounded above. -/
theorem not_bddAbove_unregularized_saddleLagrangian {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (hres : b - Matrix.toEuclideanLin A x ≠ 0) :
    ¬ BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        saddleLagrangian A b c x p.2 - saddleLagrangian A b c p.1 y) ''
      ({r | ∀ j, 0 ≤ r j} ×ˢ Set.univ)) :=
  not_bddAbove_unregularized_saddleLagrangian_of_nonempty A b c x y ⟨0, fun _ ↦ le_rfl⟩ hres

end SaddlePrimalDualGap

/-! ### FWLP-P Modified Saddle Gap and Perturbation Bounds Relative to $U_k$ -/

section FWLPPSaddleGap

private lemma neg_mul_dualInfeasibility_eq_min {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    -(ξ * dualInfeasibility A c y) =
      min 0 (ξ * (c - Matrix.toEuclideanLin Aᵀ y)
        (fwlpMinIndex (c - Matrix.toEuclideanLin Aᵀ y))) := by
  set g : EuclideanSpace ℝ (Fin n) := c - Matrix.toEuclideanLin Aᵀ y
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (Matrix.toEuclideanLin Aᵀ y - c) j) =
      -g (fwlpMinIndex g) := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · change (Matrix.toEuclideanLin Aᵀ y - c) j ≤ -g (fwlpMinIndex g)
      have hle := fwlpMinIndex_le g j
      have hneg : (Matrix.toEuclideanLin Aᵀ y - c) j = -g j := by simp [g]
      linarith
    · have hle := Finset.le_sup' (fun j ↦ (Matrix.toEuclideanLin Aᵀ y - c) j)
        (Finset.mem_univ (fwlpMinIndex g))
      have hneg : (Matrix.toEuclideanLin Aᵀ y - c) (fwlpMinIndex g) = -g (fwlpMinIndex g) := by
        simp [g]
      linarith
  rw [dualInfeasibility_eq_max_sup', hsup, mul_max_of_nonneg _ _ hξ, mul_zero]
  rcases le_or_gt 0 (g (fwlpMinIndex g)) with hg | hg
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hξ (neg_nonpos.mpr hg)),
      min_eq_left (mul_nonneg hξ hg), neg_zero]
  · rw [max_eq_right (mul_nonneg hξ (neg_nonneg.mpr hg.le)),
      min_eq_right (mul_nonpos_of_nonneg_of_nonpos hξ hg.le), mul_neg, neg_neg]

section SaddleGapDefs

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (c : EuclideanSpace ℝ (Fin n))

/-- Modified saddle-point primal-dual gap $\mathcal{M}_k$ evaluated at the FWLP-P iterates
`(fwlppX ... k, fwlppY ... k)`. -/
@[expose] noncomputable def fwlppSaddleGap (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η)
    (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  primalDualGap (saddleLagrangian A b c) (primalSimplex n ξ) (dualBox m η)
    (fwlppX A b c ξ hξ η hη x₁ y₁ k) (fwlppY A b c ξ hξ η hη x₁ y₁ k)

lemma fwlppSaddleGap_def (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η)
    (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k =
      primalDualGap (saddleLagrangian A b c) (primalSimplex n ξ) (dualBox m η)
        (fwlppX A b c ξ hξ η hη x₁ y₁ k) (fwlppY A b c ξ hξ η hη x₁ y₁ k) := rfl

private lemma continuous_saddleLagrangian_right (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun s : EuclideanSpace ℝ (Fin m) ↦ saddleLagrangian A b c x s) := by
  have heq : (fun s : EuclideanSpace ℝ (Fin m) ↦ saddleLagrangian A b c x s) =
      fun s ↦ ⟪c, x⟫ + ∑ i : Fin m, s i * (b - Matrix.toEuclideanLin A x) i := by
    ext s; rw [saddleLagrangian_def, real_inner_eq_dotProduct s, dotProduct]
  rw [heq]
  have hcoord : ∀ i : Fin m, Continuous (fun s : EuclideanSpace ℝ (Fin m) ↦ s i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i
  fun_prop

private lemma continuous_saddleLagrangian_left (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun r : EuclideanSpace ℝ (Fin n) ↦ saddleLagrangian A b c r y) := by
  have heq : (fun r : EuclideanSpace ℝ (Fin n) ↦ saddleLagrangian A b c r y) =
      fun r ↦ (∑ j : Fin n, (c - Matrix.toEuclideanLin Aᵀ y) j * r j) + ⟪b, y⟫ := by
    ext r; rw [saddleLagrangian_eq_dual, real_inner_eq_dotProduct (c - _), dotProduct]
  rw [heq]
  have hcoord : ∀ j : Fin n, Continuous (fun r : EuclideanSpace ℝ (Fin n) ↦ r j) :=
    fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
  fun_prop

private lemma continuous_saddleLagrangian_gap (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      saddleLagrangian A b c x p.2 - saddleLagrangian A b c p.1 y) :=
  (continuous_saddleLagrangian_right A b c x).comp continuous_snd |>.sub
    ((continuous_saddleLagrangian_left A b c y).comp continuous_fst)

/-- Compactness and continuity yield attainment of the modified saddle-point primal-dual gap on
`primalSimplex n ξ ×ˢ dualBox m η` for `0 ≤ ξ` and `0 ≤ η`. -/
theorem exists_isGreatest_saddleLagrangian_gap (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    ∃ p ∈ primalSimplex n ξ ×ˢ dualBox m η,
      IsGreatest ((fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          saddleLagrangian A b c x p'.2 - saddleLagrangian A b c p'.1 y) ''
        (primalSimplex n ξ ×ˢ dualBox m η))
        (saddleLagrangian A b c x p.2 - saddleLagrangian A b c p.1 y) := by
  have hcomp := (isCompact_primalSimplex n ξ).prod (isCompact_dualBox m η)
  have hne := (primalSimplex_nonempty n hξ).prod (dualBox_nonempty m hη)
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne
    (continuous_saddleLagrangian_gap A b c x y).continuousOn
  exact ⟨p, hp, ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩⟩

/-- `primalDualGap (saddleLagrangian A b c)` attains `IsGreatest` on
`primalSimplex n ξ ×ˢ dualBox m η` whenever `0 ≤ ξ` and `0 ≤ η`. -/
theorem isGreatest_primalDualGap_saddleLagrangian (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    IsGreatest ((fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        saddleLagrangian A b c x p'.2 - saddleLagrangian A b c p'.1 y) ''
      (primalSimplex n ξ ×ˢ dualBox m η))
      (primalDualGap (saddleLagrangian A b c) (primalSimplex n ξ) (dualBox m η) x y) := by
  obtain ⟨p, _, hp⟩ := exists_isGreatest_saddleLagrangian_gap A b c x y hξ hη
  rwa [primalDualGap_def, hp.csSup_eq]

/-- Attainment (`IsGreatest`) of `fwlppSaddleGap` on `primalSimplex n ξ ×ˢ dualBox m η`. -/
theorem isGreatest_fwlppSaddleGap (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η)
    (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    IsGreatest ((fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        saddleLagrangian A b c (fwlppX A b c ξ hξ η hη x₁ y₁ k) p'.2 -
          saddleLagrangian A b c p'.1 (fwlppY A b c ξ hξ η hη x₁ y₁ k)) ''
      (primalSimplex n ξ ×ˢ dualBox m η))
      (fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k) :=
  isGreatest_primalDualGap_saddleLagrangian A b c _ _ hξ hη

/-- Nonnegativity of `fwlppSaddleGap` whenever `(x₁, y₁) ∈ primalSimplex n ξ ×ˢ dualBox m η`
and `1 ≤ k`. -/
theorem fwlppSaddleGap_nonneg {ξ : ℝ} {hξ : 0 ≤ ξ} {η : ℝ} {hη : 0 ≤ η}
    {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}
    (hx₁ : x₁ ∈ primalSimplex n ξ) (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k :=
  primalDualGap_nonneg (fwlppX_mem_primalSimplex hx₁ hk) (fwlppY_mem_dualBox hy₁ hk)

private lemma isMaxOn_saddleLagrangian_dualBox (x : EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 ≤ η) :
    let sHat := fwlpDualAtom η (b - Matrix.toEuclideanLin A x)
    sHat ∈ dualBox m η ∧
      IsMaxOn (fun s ↦ saddleLagrangian A b c x s) (dualBox m η) sHat ∧
      saddleLagrangian A b c x sHat =
        ⟪c, x⟫ + η * ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A x).ofLp‖ := by
  dsimp only
  refine ⟨fwlpDualAtom_mem hη _, fun s hs ↦ ?_, ?_⟩
  · change saddleLagrangian A b c x s ≤
      saddleLagrangian A b c x (fwlpDualAtom η (b - Matrix.toEuclideanLin A x))
    have hmax : ⟪b - Matrix.toEuclideanLin A x, s⟫ ≤
        ⟪b - Matrix.toEuclideanLin A x, fwlpDualAtom η (b - Matrix.toEuclideanLin A x)⟫ :=
      isMaxOn_fwlpDualAtom hη (b - Matrix.toEuclideanLin A x) hs
    rw [saddleLagrangian_def, saddleLagrangian_def,
      real_inner_comm (b - Matrix.toEuclideanLin A x) s,
      real_inner_comm (b - Matrix.toEuclideanLin A x) (fwlpDualAtom η _)]
    linarith
  · have hin := inner_fwlpDualAtom η (b - Matrix.toEuclideanLin A x)
    rw [real_inner_comm] at hin; rw [saddleLagrangian_def, hin]

private lemma exists_isMinOn_saddleLagrangian_primalSimplex (y : EuclideanSpace ℝ (Fin m))
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∃ rHat ∈ primalSimplex n ξ,
      IsMinOn (fun r ↦ saddleLagrangian A b c r y) (primalSimplex n ξ) rHat ∧
      saddleLagrangian A b c rHat y = ⟪b, y⟫ - ξ * dualInfeasibility A c y := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨0, zero_mem_primalSimplex 0 hξ, fun r _ ↦ ?_, ?_⟩
    · change saddleLagrangian A b c 0 y ≤ saddleLagrangian A b c r y; rw [Subsingleton.elim r 0]
    · have hdi : dualInfeasibility A c y = 0 := by
        rw [dualInfeasibility_def, Finset.univ_eq_empty, Finset.fold_empty]
      rw [saddleLagrangian_eq_dual, inner_zero_right, zero_add, hdi, mul_zero, sub_zero]
  · have : NeZero n := ⟨hn0⟩
    set g : EuclideanSpace ℝ (Fin n) := c - Matrix.toEuclideanLin Aᵀ y
    refine ⟨fwlpPrimalAtom ξ g, fwlpPrimalAtom_mem hξ g, fun r hr ↦ ?_, ?_⟩
    · change saddleLagrangian A b c (fwlpPrimalAtom ξ g) y ≤ saddleLagrangian A b c r y
      have hmin : ⟪c - Matrix.toEuclideanLin Aᵀ y, fwlpPrimalAtom ξ g⟫ ≤
          ⟪c - Matrix.toEuclideanLin Aᵀ y, r⟫ := isMinOn_fwlpPrimalAtom hξ g hr
      rw [saddleLagrangian_eq_dual, saddleLagrangian_eq_dual]; linarith
    · rw [saddleLagrangian_eq_dual, inner_fwlpPrimalAtom_eq_min hξ g,
        ← neg_mul_dualInfeasibility_eq_min A c y hξ]; ring

/-- Exact closed-form formula for the modified saddle-point primal-dual gap on
`primalSimplex n ξ ×ˢ dualBox m η` for `0 ≤ ξ` and `0 ≤ η`. -/
theorem primalDualGap_saddleLagrangian_eq (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
    primalDualGap (saddleLagrangian A b c) (primalSimplex n ξ) (dualBox m η) x y =
      ⟪c, x⟫ - ⟪b, y⟫ + η * ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A x).ofLp‖ +
        ξ * dualInfeasibility A c y := by
  obtain ⟨hsMem, hsMax, hsVal⟩ := isMaxOn_saddleLagrangian_dualBox A b c x hη
  obtain ⟨rHat, hrMem, hrMin, hrVal⟩ := exists_isMinOn_saddleLagrangian_primalSimplex A b c y hξ
  rw [primalDualGap_eq_of_isMinOn_isMaxOn hrMem hrMin hsMem hsMax, hsVal, hrVal]; ring

/-- Exact closed-form formula for the FWLP-P modified saddle-point gap `fwlppSaddleGap`. -/
theorem fwlppSaddleGap_eq (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η)
    (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k =
      ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ +
        η * ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ +
        ξ * dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) :=
  primalDualGap_saddleLagrangian_eq A b c _ _ hξ hη

end SaddleGapDefs

/-- Quantitative $O(k^{-3/2})$ estimate on the denominator difference for `2 ≤ k`:
`1 / (2 √(k - 1)) - 1 / (2 √k) ≤ 1 / (√2 * k * √k)`. -/
theorem inv_two_sqrt_pred_sub_inv_two_sqrt_le {k : ℕ} (hk : 2 ≤ k) :
    1 / (2 * Real.sqrt ((k : ℝ) - 1)) - 1 / (2 * Real.sqrt k) ≤
      1 / (Real.sqrt 2 * (k : ℝ) * Real.sqrt k) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hs_k : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hs_k1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr hk1_pos
  have hs_2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hdiff : (Real.sqrt k - Real.sqrt ((k : ℝ) - 1)) *
      (Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) = 1 := by
    nlinarith [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]
  have hLHS : 1 / (2 * Real.sqrt ((k : ℝ) - 1)) - 1 / (2 * Real.sqrt k) =
      1 / (2 * Real.sqrt k * Real.sqrt ((k : ℝ) - 1) *
        (Real.sqrt k + Real.sqrt ((k : ℝ) - 1))) := by
    have h1 : (2 * Real.sqrt ((k : ℝ) - 1)) ≠ 0 := by positivity
    have h2 : (2 * Real.sqrt k) ≠ 0 := by positivity
    have h3 : Real.sqrt k + Real.sqrt ((k : ℝ) - 1) ≠ 0 := by positivity
    field_simp [h1, h2, h3]; nlinarith [hdiff]
  have hsqrt_k_le : Real.sqrt k ≤ Real.sqrt 2 * Real.sqrt ((k : ℝ) - 1) := by
    rw [← Real.sqrt_mul two_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hden_le : Real.sqrt 2 * (k : ℝ) * Real.sqrt k ≤
      2 * Real.sqrt k * Real.sqrt ((k : ℝ) - 1) * (Real.sqrt k + Real.sqrt ((k : ℝ) - 1)) := by
    have h1 : Real.sqrt 2 * (k : ℝ) = Real.sqrt 2 * (Real.sqrt k * Real.sqrt k) := by
      rw [Real.mul_self_sqrt hk_pos.le]
    have h2 : Real.sqrt 2 * Real.sqrt k ≤ 2 * Real.sqrt ((k : ℝ) - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt_k_le hs_2.le, Real.mul_self_sqrt two_pos.le]
    nlinarith [mul_pos hs_k1 hs_k, mul_pos hs_k hs_k]
  rw [hLHS]; exact one_div_le_one_div_of_le (by positivity) hden_le

private lemma sqrt_pred_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.sqrt ((k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.sqrt_pos.mpr (by linarith)

private lemma inv_two_sqrt_pred_sub_nonneg {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ 1 / (2 * Real.sqrt ((k : ℝ) - 1)) - 1 / (2 * Real.sqrt k) := by
  have hpos := sqrt_pred_pos hk
  have hle : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by linarith)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

section PerturbationBounds

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η)
  (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))

/-- Saddle-Lagrangian expansion of the FWLP-P potential function `fwlppPotential`. -/
theorem fwlppPotential_eq_saddleLagrangian (k : ℕ) :
    fwlppPotential A b c ξ hξ η hη x₁ y₁ k =
      (saddleLagrangian A b c (fwlppX A b c ξ hξ η hη x₁ y₁ k)
          (fwlppS A b c ξ hξ η hη x₁ y₁ k) -
        ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k)) -
      (saddleLagrangian A b c (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))
          (fwlppY A b c ξ hξ η hη x₁ y₁ k) +
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k)) := by
  rw [fwlppPotential_def, saddleLagrangian_def, saddleLagrangian_eq_dual,
    real_inner_comm (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))]
  ring

private lemma fwlppS_isMaxOn_subObj {k : ℕ} (hk : 2 ≤ k)
    {s : EuclideanSpace ℝ (Fin m)} (hs : s ∈ dualBox m η) :
    saddleLagrangian A b c (fwlppX A b c ξ hξ η hη x₁ y₁ k) s -
        ‖s‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) - 1)) ≤
      saddleLagrangian A b c (fwlppX A b c ξ hξ η hη x₁ y₁ k) (fwlppS A b c ξ hξ η hη x₁ y₁ k) -
        ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hk)
  have hle : fwlppDualSubObj A b (fwlppX A b c ξ hξ η hη x₁ y₁ (j + 1)) j s ≤
      fwlppDualSubObj A b (fwlppX A b c ξ hξ η hη x₁ y₁ (j + 1)) j
        (fwlppS A b c ξ hξ η hη x₁ y₁ (j + 1)) :=
    ((isMaxOn_fwlppDualSubObj_iff_eq_projDualBox A b _ hη (by omega)).mpr
      (fwlppS_succ_eq A b c ξ hξ η hη x₁ y₁ j)).2 hs
  rw [fwlppDualSubObj_def, fwlppDualSubObj_def] at hle
  have hcast : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
  rw [hcast, saddleLagrangian_def, saddleLagrangian_def,
    real_inner_comm (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (j + 1))) s,
    real_inner_comm (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (j + 1)))
      (fwlppS A b c ξ hξ η hη x₁ y₁ (j + 1))]
  linarith

private lemma fwlppR_succ_isMinOn_subObj {k : ℕ} (hk : 1 ≤ k)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ primalSimplex n ξ) :
    saddleLagrangian A b c (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)) (fwlppY A b c ξ hξ η hη x₁ y₁ k) +
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k) ≤
      saddleLagrangian A b c r (fwlppY A b c ξ hξ η hη x₁ y₁ k) + ‖r‖ ^ 2 / (2 * Real.sqrt k) := by
  have hle : fwlppPrimalSubObj A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) k
        (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)) ≤
      fwlppPrimalSubObj A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) k r :=
    ((isMinOn_fwlppPrimalSubObj_iff_eq_projPrimalSimplex A c _ hξ hk).mpr
      (fwlppR_succ_eq A b c ξ hξ η hη x₁ y₁ k)).2 hr
  rw [fwlppPrimalSubObj_def, fwlppPrimalSubObj_def] at hle
  rw [saddleLagrangian_eq_dual, saddleLagrangian_eq_dual]; linarith

/-- Lower comparison `fwlppPotential ... k ≤ fwlppSaddleGap ... k` for all `1 ≤ k`. -/
theorem fwlppPotential_le_fwlppSaddleGap {k : ℕ} (hk : 1 ≤ k) :
    fwlppPotential A b c ξ hξ η hη x₁ y₁ k ≤ fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k := by
  have hgap := (isGreatest_fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k).2
    ⟨(fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1), fwlppS A b c ξ hξ η hη x₁ y₁ k),
      ⟨fwlppR_mem (Nat.le_add_left 1 k), fwlppS_mem hk⟩, rfl⟩
  have hregS : 0 ≤ ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k) := by positivity
  have hregR : 0 ≤ ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k) := by positivity
  rw [fwlppPotential_eq_saddleLagrangian]; linarith

private noncomputable def fwlppRegSaddle (k : ℕ) : ℝ :=
  (saddleLagrangian A b c (fwlppX A b c ξ hξ η hη x₁ y₁ k) (fwlppS A b c ξ hξ η hη x₁ y₁ k) -
      ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) - 1))) -
    (saddleLagrangian A b c (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1))
        (fwlppY A b c ξ hξ η hη x₁ y₁ k) +
      ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k))

private lemma fwlppRegSaddle_le_fwlppSaddleGap {k : ℕ} (hk : 1 ≤ k) :
    fwlppRegSaddle A b c ξ hξ η hη x₁ y₁ k ≤ fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k := by
  have hgap := (isGreatest_fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k).2
    ⟨(fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1), fwlppS A b c ξ hξ η hη x₁ y₁ k),
      ⟨fwlppR_mem (Nat.le_add_left 1 k), fwlppS_mem hk⟩, rfl⟩
  have h1 : 0 ≤ ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) - 1)) := by
    positivity
  have h2 : 0 ≤ ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k) := by positivity
  rw [fwlppRegSaddle]; linarith

private lemma fwlppSaddleGap_sub_fwlppRegSaddle_le {k : ℕ} (hk : 2 ≤ k) :
    fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k - fwlppRegSaddle A b c ξ hξ η hη x₁ y₁ k ≤
      ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) + ξ ^ 2 / (2 * Real.sqrt k) := by
  obtain ⟨⟨rHat, sHat⟩, ⟨hrHat, hsHat⟩, hpEq⟩ :=
    (isGreatest_fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k).1
  have hsqrt_pos := sqrt_pred_pos hk
  have hs_opt := fwlppS_isMaxOn_subObj A b c ξ hξ η hη x₁ y₁ hk hsHat
  have hr_opt := fwlppR_succ_isMinOn_subObj A b c ξ hξ η hη x₁ y₁ (Nat.one_le_of_lt hk) hrHat
  have hs_norm : ‖sHat‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) - 1)) ≤
      ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) :=
    div_le_div_of_nonneg_right (norm_sq_le_of_mem_dualBox hη hsHat) (by positivity)
  have hr_norm : ‖rHat‖ ^ 2 / (2 * Real.sqrt k) ≤ ξ ^ 2 / (2 * Real.sqrt k) :=
    div_le_div_of_nonneg_right (norm_sq_le_of_mem_primalSimplex hξ hrHat) (by positivity)
  rw [← hpEq, fwlppRegSaddle]; linarith

private lemma fwlppRegSaddle_sub_potential_eq (k : ℕ) :
    fwlppRegSaddle A b c ξ hξ η hη x₁ y₁ k - fwlppPotential A b c ξ hξ η hη x₁ y₁ k =
      -(‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 *
        (1 / (2 * Real.sqrt ((k : ℝ) - 1)) - 1 / (2 * Real.sqrt k))) := by
  rw [fwlppRegSaddle, fwlppPotential_eq_saddleLagrangian]; ring

/-- Sharp upper bound on `fwlppSaddleGap ... k - fwlppPotential ... k` for `2 ≤ k`:
`fwlppSaddleGap ... k - fwlppPotential ... k ≤ (m * η^2) / (2 √(k - 1)) + ξ^2 / (2 √k)`. -/
theorem fwlppSaddleGap_sub_potential_le {k : ℕ} (hk : 2 ≤ k) :
    fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k - fwlppPotential A b c ξ hξ η hη x₁ y₁ k ≤
      ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) + ξ ^ 2 / (2 * Real.sqrt k) := by
  have hnonpos : fwlppRegSaddle A b c ξ hξ η hη x₁ y₁ k -
      fwlppPotential A b c ξ hξ η hη x₁ y₁ k ≤ 0 := by
    rw [fwlppRegSaddle_sub_potential_eq]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (inv_two_sqrt_pred_sub_nonneg hk))
  linarith [fwlppSaddleGap_sub_fwlppRegSaddle_le A b c ξ hξ η hη x₁ y₁ hk]

/-- Sharp zero-remainder perturbation bound between `fwlppSaddleGap` and `fwlppPotential` for
`2 ≤ k`: `|M_k - U_k| ≤ (m * η^2 + ξ^2) / (2 √(k - 1))`. -/
theorem abs_fwlppSaddleGap_sub_potential_le {k : ℕ} (hk : 2 ≤ k) :
    |fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k - fwlppPotential A b c ξ hξ η hη x₁ y₁ k| ≤
      ((m : ℝ) * η ^ 2 + ξ ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) := by
  have hlow := fwlppPotential_le_fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ (Nat.one_le_of_lt hk)
  have hhigh := fwlppSaddleGap_sub_potential_le A b c ξ hξ η hη x₁ y₁ hk
  have hsqrt_pos := sqrt_pred_pos hk
  have hsqrt_le : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by linarith)
  have hxi_le : ξ ^ 2 / (2 * Real.sqrt k) ≤ ξ ^ 2 / (2 * Real.sqrt ((k : ℝ) - 1)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith [add_div ((m : ℝ) * η ^ 2) (ξ ^ 2) (2 * Real.sqrt ((k : ℝ) - 1))]

/-- Paper's triangle-inequality perturbation bound separating the regularized saddle value and the
denominator discrepancy `(1 / (2 √(k - 1)) - 1 / (2 √k))` for `2 ≤ k`. -/
theorem abs_fwlppSaddleGap_sub_potential_le_triangle {k : ℕ} (hk : 2 ≤ k) :
    |fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k - fwlppPotential A b c ξ hξ η hη x₁ y₁ k| ≤
      ((m : ℝ) * η ^ 2 + ξ ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) +
        (m : ℝ) * η ^ 2 * (1 / (2 * Real.sqrt ((k : ℝ) - 1)) - 1 / (2 * Real.sqrt k)) := by
  have hsqrt_pos := sqrt_pred_pos hk
  have hsqrt_le : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by linarith)
  have htri := abs_sub_le (fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k)
    (fwlppRegSaddle A b c ξ hξ η hη x₁ y₁ k) (fwlppPotential A b c ξ hξ η hη x₁ y₁ k)
  have hm_sub_u : |fwlppRegSaddle A b c ξ hξ η hη x₁ y₁ k -
      fwlppPotential A b c ξ hξ η hη x₁ y₁ k| ≤
      (m : ℝ) * η ^ 2 * (1 / (2 * Real.sqrt ((k : ℝ) - 1)) - 1 / (2 * Real.sqrt k)) := by
    have hcoeff := inv_two_sqrt_pred_sub_nonneg hk
    have hsk_norm : ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 ≤ (m : ℝ) * η ^ 2 :=
      norm_sq_le_of_mem_dualBox hη (fwlppS_mem (Nat.one_le_of_lt hk))
    rw [fwlppRegSaddle_sub_potential_eq, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg _) hcoeff)]
    exact mul_le_mul_of_nonneg_right hsk_norm hcoeff
  have hgap_sub_m : |fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k -
      fwlppRegSaddle A b c ξ hξ η hη x₁ y₁ k| ≤
      ((m : ℝ) * η ^ 2 + ξ ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) := by
    have hm_le := fwlppRegSaddle_le_fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ (Nat.one_le_of_lt hk)
    have hsub := fwlppSaddleGap_sub_fwlppRegSaddle_le A b c ξ hξ η hη x₁ y₁ hk
    have hxi_le : ξ ^ 2 / (2 * Real.sqrt k) ≤ ξ ^ 2 / (2 * Real.sqrt ((k : ℝ) - 1)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hm_le)]
    linarith [add_div ((m : ℝ) * η ^ 2) (ξ ^ 2) (2 * Real.sqrt ((k : ℝ) - 1))]
  linarith

/-- Explicit $O(k^{-3/2})$ perturbation bound from the triangle inequality for `2 ≤ k`:
`|M_k - U_k| ≤ (m * η^2 + ξ^2) / (2 √(k - 1)) + (m * η^2) / (√2 * k * √k)`. -/
theorem abs_fwlppSaddleGap_sub_potential_le_explicit {k : ℕ} (hk : 2 ≤ k) :
    |fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k - fwlppPotential A b c ξ hξ η hη x₁ y₁ k| ≤
      ((m : ℝ) * η ^ 2 + ξ ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) +
        ((m : ℝ) * η ^ 2) / (Real.sqrt 2 * (k : ℝ) * Real.sqrt k) := by
  have htri := abs_fwlppSaddleGap_sub_potential_le_triangle A b c ξ hξ η hη x₁ y₁ hk
  have hrem := mul_le_mul_of_nonneg_left (inv_two_sqrt_pred_sub_inv_two_sqrt_le hk)
    (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg η))
  have hmul : (m : ℝ) * η ^ 2 * (1 / (Real.sqrt 2 * (k : ℝ) * Real.sqrt k)) =
      ((m : ℝ) * η ^ 2) / (Real.sqrt 2 * (k : ℝ) * Real.sqrt k) := mul_one_div _ _
  linarith

end PerturbationBounds

end FWLPPSaddleGap

/-! ### Nontrivial `Fin 2` Sanity-Check Witnesses -/

section Witnesses

/-- Coupled `2 × 2` witness checking non-vacuity of `primal_obj_ge_sub_linfNorm_mul_l1Norm` and
`dual_obj_le_add_l1Norm_mul_dualInfeasibility` at infeasible test points `(xHat, yHat)`. -/
theorem exists_infeasibilityBounds_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c xStar xHat : EuclideanSpace ℝ (Fin 2))
      (yStar yHat : EuclideanSpace ℝ (Fin 2)),
      LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp ∧
        LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp ∧
        (∀ j, 0 ≤ xHat j) ∧ 0 < ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A xHat).ofLp‖ ∧
        0 < dualInfeasibility A c yHat ∧
        ⟪c, xStar⟫ - ‖yStar.ofLp‖ * ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A xHat).ofLp‖ ≤
          ⟪c, xHat⟫ ∧
        ⟪b, yHat⟫ ≤ ⟪b, yStar⟫ + ‖WithLp.toLp 1 xStar.ofLp‖ * dualInfeasibility A c yHat := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let xHat : EuclideanSpace ℝ (Fin 2) := 0
  let yHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  have hxFeas : LinearProgramming.IsPrimalFeasible A b.ofLp xStar.ofLp :=
    ⟨funext fun i ↦ by fin_cases i <;> norm_num [A, b, xStar, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two], fun _ ↦ zero_le_one⟩
  have hyFeas : LinearProgramming.IsDualFeasible A c.ofLp yStar.ofLp := fun j ↦ by
    fin_cases j <;> norm_num [A, c, yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcs : ∀ j, LinearProgramming.dualSlack A c.ofLp yStar.ofLp j * xStar.ofLp j = 0 := fun j ↦ by
    fin_cases j <;> norm_num [LinearProgramming.dualSlack_apply, A, c, yStar, xStar, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hxOpt := LinearProgramming.isPrimalOptimal_of_complementary_slackness hxFeas hyFeas hcs
  have hyOpt := LinearProgramming.isDualOptimal_of_complementary_slackness hxFeas hyFeas hcs
  refine ⟨A, b, c, xStar, xHat, yStar, yHat, hxOpt, hyOpt, fun _ ↦ le_rfl, ?_, ?_,
    primal_obj_ge_sub_linfNorm_mul_l1Norm hxOpt hyOpt (fun _ ↦ le_rfl),
    dual_obj_le_add_l1Norm_mul_dualInfeasibility hxOpt hyOpt yHat⟩
  · rw [l1Norm_toLp_ofLp]; norm_num [xHat, b]
  · refine lt_of_lt_of_le ?_ (le_dualInfeasibility A c yHat 0)
    change (0 : ℝ) < (Aᵀ *ᵥ yHat.ofLp) 0 - c 0
    norm_num [A, c, yHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Concrete `Fin 2` witness demonstrating unboundedness of the unregularized LP saddle gap and
nonnegativity of `fwlppSaddleGap` with the `k = 2` perturbation bound. -/
theorem exists_saddleGap_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c x₁ y₁ : EuclideanSpace ℝ (Fin 2)),
      ¬ BddAbove ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          saddleLagrangian A b c x₁ p.2 - saddleLagrangian A b c p.1 y₁) ''
        ({r | ∀ j, 0 ≤ r j} ×ˢ Set.univ)) ∧
        0 ≤ fwlppSaddleGap A b c 2 (by norm_num) 2 (by norm_num) x₁ y₁ 2 ∧
        |fwlppSaddleGap A b c 2 (by norm_num) 2 (by norm_num) x₁ y₁ 2 -
          fwlppPotential A b c 2 (by norm_num) 2 (by norm_num) x₁ y₁ 2| ≤ 6 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let x₁ : EuclideanSpace ℝ (Fin 2) := 0; let y₁ : EuclideanSpace ℝ (Fin 2) := 0
  have hres : b - Matrix.toEuclideanLin A x₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [b, x₁] at h0
  have hbdd := abs_fwlppSaddleGap_sub_potential_le A b c 2 (by norm_num) 2 (by norm_num)
    x₁ y₁ (k := 2) le_rfl
  norm_num at hbdd
  exact ⟨A, b, c, x₁, y₁, not_bddAbove_unregularized_saddleLagrangian A b c x₁ y₁ hres,
    fwlppSaddleGap_nonneg A b c (zero_mem_primalSimplex 2 (by norm_num))
      (zero_mem_dualBox 2 (by norm_num)) (by omega), hbdd⟩

end Witnesses

end Papers.arxiv_2402_18514
