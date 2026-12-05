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
public import Papers.arxiv_2402_18514.InfeasibilityBounds
public import Papers.arxiv_2402_18514.SimplexQP

import Papers.arxiv_2402_18514.PotentialDecrease

/-!
# Primal-Dual Frank-Wolfe Iterate Convergence, $O(1/\epsilon^2)$ Complexity, and Counterexamples

Formalization under standard Lean axioms of the potential-to-optimality bounds, $O(1/\sqrt{k})$
iterate convergence rate, and $O(1/\epsilon^2)$ iteration complexity of the perturbed primal-dual
Frank-Wolfe linear programming algorithm FWLP-P of Hough and Vavasis (`arXiv:2402.18514v1`),
together with standing-assumption-compliant counterexamples to the unscaled dual-dimension terms in
the printed primal and dual infeasibility displays and a non-degenerate joint satisfiability
witness.

## Main declarations

- **Subproblem comparisons and potential-to-optimality bounds**:
  `Papers.arxiv_2402_18514.fwlpp_dualSubproblem_ge`,
  `Papers.arxiv_2402_18514.fwlpp_dualSubproblem_nonneg`,
  `Papers.arxiv_2402_18514.fwlpp_primalSubproblem_ge`,
  `Papers.arxiv_2402_18514.fwlpp_primalSubproblem_nonneg`,
  `Papers.arxiv_2402_18514.fwlpp_dualityGap_le_potential`,
  `Papers.arxiv_2402_18514.fwlpp_dualSubproblem_ge_l1Norm`,
  `Papers.arxiv_2402_18514.fwlpp_primalSubproblem_ge_dualInfeasibility`,
  `Papers.arxiv_2402_18514.fwlpp_half_infeasibility_sum_le`,
  `Papers.arxiv_2402_18514.fwlpp_l1Infeasibility_le`,
  `Papers.arxiv_2402_18514.fwlpp_dualInfeasibility_le`,
  `Papers.arxiv_2402_18514.fwlpp_optdist_bounds`,
  `Papers.arxiv_2402_18514.fwlpp_optdist_bounds_dim_one`,
  `Papers.arxiv_2402_18514.fwlpp_abs_primalObj_sub_opt_le`,
  `Papers.arxiv_2402_18514.fwlpp_abs_dualObj_sub_opt_le`.
- **Counterexamples, $O(1/\sqrt{k})$ rates, $O(1/\epsilon^2)$ complexity, and witness**:
  `Papers.arxiv_2402_18514.op2_unscaled_counterexample`,
  `Papers.arxiv_2402_18514.op3_unscaled_counterexample`,
  `Papers.arxiv_2402_18514.fwlppPrimalRateConst`, `Papers.arxiv_2402_18514.fwlppDualRateConst`,
  `Papers.arxiv_2402_18514.fwlppObjRateConst`, `Papers.arxiv_2402_18514.fwlppComplexityConst`,
  `Papers.arxiv_2402_18514.fwlpp_convergence_rate`,
  `Papers.arxiv_2402_18514.fwlpp_epsilon_optimal_complexity`,
  `Papers.arxiv_2402_18514.fwlpp_epsilon_optimal_complexity_init`,
  `Papers.arxiv_2402_18514.tendsto_fwlpp_infeasibility_and_gap_zero`,
  `Papers.arxiv_2402_18514.fwlpp_algRk1_step_convergence`,
  `Papers.arxiv_2402_18514.exists_nondegenerate_fwlpp_witness`.

## Source correspondence

Anchored to `fwlp.tex` (`arXiv:2402.18514v1`, Section 3.3, 4, 5):
- `\label{thm:boundedUk_optdist}` / `\label{thm:polyopt}` and `\eqref{eq:op1}`–`\eqref{eq:op4}`,
  `\eqref{eq:sk_compare}`–`\eqref{eq:rk_compare2}` (lines 691–787):
  `fwlpp_dualSubproblem_ge`, `fwlpp_dualSubproblem_nonneg`, `fwlpp_primalSubproblem_ge`,
  `fwlpp_primalSubproblem_nonneg`, `fwlpp_dualityGap_le_potential`,
  `fwlpp_dualSubproblem_ge_l1Norm`, `fwlpp_primalSubproblem_ge_dualInfeasibility`,
  `fwlpp_half_infeasibility_sum_le`, `fwlpp_l1Infeasibility_le`,
  `fwlpp_dualInfeasibility_le`, `fwlpp_optdist_bounds`, `fwlpp_optdist_bounds_dim_one`,
  `fwlpp_abs_primalObj_sub_opt_le`, `fwlpp_abs_dualObj_sub_opt_le`.
- $O(1/\sqrt{k})$ convergence and $O(1/\epsilon^2)$ complexity (lines 789–795), combined with
  Section 4 (`fwlppSaddleGap`) and Section 5 (`algRk1`):
  `fwlppPrimalRateConst`, `fwlppDualRateConst`, `fwlppObjRateConst`, `fwlppComplexityConst`,
  `fwlpp_convergence_rate`, `fwlpp_epsilon_optimal_complexity`,
  `fwlpp_epsilon_optimal_complexity_init`, `tendsto_fwlpp_infeasibility_and_gap_zero`,
  `fwlpp_algRk1_step_convergence`.

## Formalization Notes

In `arXiv:2402.18514v1` (`fwlp.tex` lines 697–698), the displayed bounds `\eqref{eq:op2}` and
`\eqref{eq:op3}` omit the dual dimension factor $m$ in their final terms, writing
$\eta / \sqrt{k - 1}$ and $\eta^2 / (\xi \sqrt{k - 1})$ even though the proof
(`\eqref{eq:sk_compare2}` at line 752 and the combined inequality at line 779) derives
$m \eta^2 / (2 \sqrt{k - 1})$, yielding $m \eta / \sqrt{k - 1}$ and
$m \eta^2 / (\xi \sqrt{k - 1})$. Both unscaled displays fail on standard-form linear programs with
$m > 1$ satisfying all standing and local assumptions of the paper (`op2_unscaled_counterexample`,
`op3_unscaled_counterexample`); the sharp bounds retaining $m$ are proved in
`fwlpp_l1Infeasibility_le`, `fwlpp_dualInfeasibility_le`, and `fwlpp_optdist_bounds`, and the
printed $m = 1$ specialization is proved in `fwlpp_optdist_bounds_dim_one`.
-/

public section

open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_18514

/-! ### Subproblem Comparisons and Potential-to-Optimality Bounds -/

section OptDistBounds

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {c xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
  {ξ : ℝ} {hξ : 0 ≤ ξ} {η : ℝ} {hη : 0 ≤ η}
  {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}

/-- Dual regularized subproblem comparison for `2 ≤ k`: for every `s ∈ dualBox m η`,
`⟪s, b - A x_k⟫ - ‖s‖² / (2 √(k - 1)) ≤ ⟪s_k, b - A x_k⟫ - ‖s_k‖² / (2 √k)`. -/
theorem fwlpp_dualSubproblem_ge {k : ℕ} (hk : 2 ≤ k) {s : EuclideanSpace ℝ (Fin m)}
    (hs : s ∈ dualBox m η) :
    ⟪s, b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖s‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) - 1)) ≤
      ⟪fwlppS A b c ξ hξ η hη x₁ y₁ k,
          b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hk)
  have hj1 : 1 ≤ j := by omega
  have hmax : fwlppDualSubObj A b (fwlppX A b c ξ hξ η hη x₁ y₁ (j + 1)) j s ≤
      fwlppDualSubObj A b (fwlppX A b c ξ hξ η hη x₁ y₁ (j + 1)) j
        (fwlppS A b c ξ hξ η hη x₁ y₁ (j + 1)) := by
    rw [fwlppS_succ_eq]
    exact le_fwlppDualSubObj_projDualBox A b _ hη hj1 hs
  rw [fwlppDualSubObj_def, fwlppDualSubObj_def,
    real_inner_comm s (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (j + 1))),
    real_inner_comm (fwlppS A b c ξ hξ η hη x₁ y₁ (j + 1))
      (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (j + 1)))] at hmax
  have hcast : (((j + 1 : ℕ) : ℝ) - 1) = (j : ℝ) := by push_cast; ring
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hsqrt_le : Real.sqrt j ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by push_cast; linarith)
  have hpen_le :
      ‖fwlppS A b c ξ hξ η hη x₁ y₁ (j + 1)‖ ^ 2 / (2 * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
        ‖fwlppS A b c ξ hξ η hη x₁ y₁ (j + 1)‖ ^ 2 / (2 * Real.sqrt j) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  rw [hcast]
  linarith

/-- Testing the dual subproblem at `s = 0` yields nonnegativity of the dual potential block for
`2 ≤ k`. -/
theorem fwlpp_dualSubproblem_nonneg {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ ⟪fwlppS A b c ξ hξ η hη x₁ y₁ k,
          b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k) := by
  simpa using fwlpp_dualSubproblem_ge (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk (zero_mem_dualBox m hη)

/-- Primal regularized subproblem comparison for `1 ≤ k`: for every `r ∈ primalSimplex n ξ`,
`-⟪r, c - Aᵀ y_k⟫ - ‖r‖² / (2 √k) ≤ -⟪r_{k+1}, c - Aᵀ y_k⟫ - ‖r_{k+1}‖² / (2 √k)`. -/
theorem fwlpp_primalSubproblem_ge {k : ℕ} (hk : 1 ≤ k) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ primalSimplex n ξ) :
    -⟪r, c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖r‖ ^ 2 / (2 * Real.sqrt k) ≤
      -⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k) := by
  have hmin := fwlppPrimalSubObj_projPrimalSimplex_le A c
    (fwlppY A b c ξ hξ η hη x₁ y₁ k) hξ hk hr
  rw [← fwlppR_succ_eq, fwlppPrimalSubObj_def, fwlppPrimalSubObj_def,
    real_inner_comm (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)),
    real_inner_comm r] at hmin
  linarith

/-- Testing the primal subproblem at `r = 0` yields nonnegativity of the primal potential block for
`1 ≤ k`. -/
theorem fwlpp_primalSubproblem_nonneg {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ -⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k) := by
  simpa using fwlpp_primalSubproblem_ge (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk (zero_mem_primalSimplex n hξ)

/-- Unconditional objective duality-gap bound `⟪c, x_k⟫ - ⟪b, y_k⟫ ≤ U_k` for all `2 ≤ k`. -/
theorem fwlpp_dualityGap_le_potential {k : ℕ} (hk : 2 ≤ k) :
    ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ ≤
      fwlppPotential A b c ξ hξ η hη x₁ y₁ k := by
  have hr := fwlpp_primalSubproblem_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) (Nat.one_le_of_lt hk)
  have hs := fwlpp_dualSubproblem_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  rw [fwlppPotential_def]
  linarith

/-- Testing the dual subproblem at `η • signVec (b - A x_k) ∈ dualBox m η` lower-bounds the dual
potential block by `η ‖b - A x_k‖₁ - m η² / (2 √(k - 1))` for `2 ≤ k`. -/
theorem fwlpp_dualSubproblem_ge_l1Norm {k : ℕ} (hk : 2 ≤ k) :
    η * ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ -
        ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) ≤
      ⟪fwlppS A b c ξ hξ η hη x₁ y₁ k,
          b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖fwlppS A b c ξ hξ η hη x₁ y₁ k‖ ^ 2 / (2 * Real.sqrt k) := by
  set u := b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)
  have hs_mem : η • signVec u ∈ dualBox m η := smul_signVec_mem_dualBox hη u
  have hcomp := fwlpp_dualSubproblem_ge (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk hs_mem
  have hinner : ⟪η • signVec u, u⟫ = η * ‖WithLp.toLp 1 u.ofLp‖ := by
    rw [real_inner_smul_left, inner_signVec_self]
  have hnorm : ‖η • signVec u‖ ^ 2 / (2 * Real.sqrt ((k : ℝ) - 1)) ≤
      ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) :=
    div_le_div_of_nonneg_right (norm_sq_le_of_mem_dualBox hη hs_mem) (by positivity)
  linarith

/-- Lower bound `ξ * dualInfeasibility A c y_k - ξ² / (2 √k)` on the primal potential block for
`1 ≤ k` and every primal dimension `n : ℕ`. -/
theorem fwlpp_primalSubproblem_ge_dualInfeasibility {k : ℕ} (hk : 1 ≤ k) :
    ξ * dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) -
        ξ ^ 2 / (2 * Real.sqrt k) ≤
      -⟪fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1),
          c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k)⟫ -
        ‖fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)‖ ^ 2 / (2 * Real.sqrt k) := by
  set yk := fwlppY A b c ξ hξ η hη x₁ y₁ k
  set l := dualInfeasibility A c yk
  have hzero := fwlpp_primalSubproblem_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
    (x₁ := x₁) (y₁ := y₁) hk
  rcases eq_or_lt_of_le (dualInfeasibility_nonneg A c yk) with hl0 | hl_pos
  · have hl0' : l = 0 := hl0.symm
    rw [hl0', mul_zero, zero_sub]
    have hnonpos : -(ξ ^ 2 / (2 * Real.sqrt k)) ≤ 0 := neg_nonpos.mpr (by positivity)
    exact hnonpos.trans hzero
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      have hl_eq : l = 0 := by
        dsimp only [l]; rw [dualInfeasibility_def, Finset.univ_eq_empty, Finset.fold_empty]
      linarith
    · have : NeZero n := ⟨hn.ne'⟩
      have hl_sup : l = Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ (Matrix.toEuclideanLin Aᵀ yk - c) j) := by
        have hmax := dualInfeasibility_eq_max_sup' A c yk
        rcases max_choice 0 (Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ (Matrix.toEuclideanLin Aᵀ yk - c) j)) with h0 | hsup
        · linarith [hmax.trans h0]
        · exact hmax.trans hsup
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i ↦ (Matrix.toEuclideanLin Aᵀ yk - c) i)
      have hr_mem : EuclideanSpace.single j ξ ∈ primalSimplex n ξ := single_mem_primalSimplex hξ j
      have hcomp := fwlpp_primalSubproblem_ge (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη)
        (x₁ := x₁) (y₁ := y₁) hk hr_mem
      have hinner :
          -⟪EuclideanSpace.single j ξ, c - Matrix.toEuclideanLin Aᵀ yk⟫ = ξ * l := by
        rw [← inner_neg_right, neg_sub, real_inner_eq_dotProduct, dotProduct]
        simp only [PiLp.ofLp_single, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have hj' : (Matrix.toEuclideanLin Aᵀ yk - c) j = l := hj.symm.trans hl_sup.symm
        rw [← hj']
      have hnorm : ‖EuclideanSpace.single j ξ‖ ^ 2 / (2 * Real.sqrt k) ≤
          ξ ^ 2 / (2 * Real.sqrt k) :=
        div_le_div_of_nonneg_right (norm_sq_le_of_mem_primalSimplex hξ hr_mem) (by positivity)
      linarith

/-- Combined weighted primal-dual infeasibility bound: when `2 ‖xStar‖₁ ≤ ξ`, `2 ‖yStar‖_∞ ≤ η`,
`x₁ ≥ 0`, and `2 ≤ k`,
`(ξ / 2) l_k + (η / 2) ‖b - A x_k‖₁ ≤ U_k + ξ² / (2 √k) + m η² / (2 √(k - 1))`. -/
theorem fwlpp_half_infeasibility_sum_le
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) {k : ℕ} (hk : 2 ≤ k) :
    (ξ / 2) * dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) +
        (η / 2) *
          ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ ≤
      fwlppPotential A b c ξ hξ η hη x₁ y₁ k + ξ ^ 2 / (2 * Real.sqrt k) +
        ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) := by
  set xk := fwlppX A b c ξ hξ η hη x₁ y₁ k
  set yk := fwlppY A b c ξ hξ η hη x₁ y₁ k
  have hprim := primal_obj_ge_sub_linfNorm_mul_l1Norm hxStar hyStar
    (fwlppX_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη) (y₁ := y₁) hx₁
      (Nat.one_le_of_lt hk))
  have hdual := dual_obj_le_add_l1Norm_mul_dualInfeasibility hxStar hyStar yk
  have hstrong := strongDuality_eq_of_isPrimalOptimal_of_isDualOptimal hxStar hyStar
  have hx_mul := mul_le_mul_of_nonneg_right (by linarith : ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ / 2)
    (dualInfeasibility_nonneg A c yk)
  have hy_mul := mul_le_mul_of_nonneg_right (by linarith : ‖yStar.ofLp‖ ≤ η / 2)
    (norm_nonneg (WithLp.toLp 1 (b - Matrix.toEuclideanLin A xk).ofLp))
  have hr_bd := fwlpp_primalSubproblem_ge_dualInfeasibility (A := A) (b := b) (c := c)
    (hξ := hξ) (hη := hη) (x₁ := x₁) (y₁ := y₁) (Nat.one_le_of_lt hk)
  have hs_bd := fwlpp_dualSubproblem_ge_l1Norm (A := A) (b := b) (c := c)
    (hξ := hξ) (hη := hη) (x₁ := x₁) (y₁ := y₁) hk
  rw [fwlppPotential_def]; linarith

/-- Primal $\ell_1$ infeasibility bound for FWLP-P iterates (`2 ≤ k`, `0 < η`), retaining the sharp
dual dimension factor `m`. -/
theorem fwlpp_l1Infeasibility_le
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp) (hη_pos : 0 < η)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) {k : ℕ} (hk : 2 ≤ k) :
    ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ ≤
      2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ k / η + ξ ^ 2 / (η * Real.sqrt k) +
        (m : ℝ) * η / Real.sqrt ((k : ℝ) - 1) := by
  have hcomb := fwlpp_half_infeasibility_sum_le (hξ := hξ) (hη := hη) (y₁ := y₁)
    hxStar hyStar hξ_bound hη_bound hx₁ hk
  have hlk_nn : 0 ≤ (ξ / 2) * dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) :=
    mul_nonneg (by positivity) (dualInfeasibility_nonneg A c _)
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
      (η / 2) *
          ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ ≤
        fwlppPotential A b c ξ hξ η hη x₁ y₁ k + ξ ^ 2 / (2 * Real.sqrt k) +
          ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1))) (by positivity : 0 ≤ 2 / η)
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsk1 : Real.sqrt ((k : ℝ) - 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])).ne'
  have hlhs : (2 / η) * ((η / 2) *
      ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖) =
      ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ := by
    field_simp [hη_pos.ne']
  have hrhs : (2 / η) * (fwlppPotential A b c ξ hξ η hη x₁ y₁ k + ξ ^ 2 / (2 * Real.sqrt k) +
      ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1))) =
      2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ k / η + ξ ^ 2 / (η * Real.sqrt k) +
        (m : ℝ) * η / Real.sqrt ((k : ℝ) - 1) := by field_simp [hη_pos.ne', hsk, hsk1]
  linarith

/-- Dual infeasibility bound for FWLP-P iterates (`2 ≤ k`, `0 < ξ`), retaining the sharp dual
dimension factor `m`. -/
theorem fwlpp_dualInfeasibility_le
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp) (hξ_pos : 0 < ξ)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) {k : ℕ} (hk : 2 ≤ k) :
    dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) ≤
      2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ k / ξ + ξ / Real.sqrt k +
        ((m : ℝ) * η ^ 2) / (ξ * Real.sqrt ((k : ℝ) - 1)) := by
  have hcomb := fwlpp_half_infeasibility_sum_le (hξ := hξ) (hη := hη) (y₁ := y₁)
    hxStar hyStar hξ_bound hη_bound hx₁ hk
  have hres_nn : 0 ≤ (η / 2) *
      ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ :=
    mul_nonneg (by positivity) (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
      (ξ / 2) * dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) ≤
        fwlppPotential A b c ξ hξ η hη x₁ y₁ k + ξ ^ 2 / (2 * Real.sqrt k) +
          ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1))) (by positivity : 0 ≤ 2 / ξ)
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsk1 : Real.sqrt ((k : ℝ) - 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])).ne'
  have hlhs : (2 / ξ) * ((ξ / 2) * dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k)) =
      dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) := by field_simp [hξ_pos.ne']
  have hrhs : (2 / ξ) * (fwlppPotential A b c ξ hξ η hη x₁ y₁ k + ξ ^ 2 / (2 * Real.sqrt k) +
      ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1))) =
      2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ k / ξ + ξ / Real.sqrt k +
        ((m : ℝ) * η ^ 2) / (ξ * Real.sqrt ((k : ℝ) - 1)) := by field_simp [hξ_pos.ne', hsk, hsk1]
  linarith

/-- Combined four-part potential-to-optimality theorem for FWLP-P iterates (`2 ≤ k`, `0 < ξ`,
`0 < η`, `2 ‖xStar‖₁ ≤ ξ`, `2 ‖yStar‖_∞ ≤ η`, `x₁ ≥ 0`). -/
theorem fwlpp_optdist_bounds
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_pos : 0 < ξ) (hη_pos : 0 < η)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) {k : ℕ} (hk : 2 ≤ k) :
    (∀ j, 0 ≤ fwlppX A b c ξ hξ η hη x₁ y₁ k j) ∧
      ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ ≤
        2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ k / η + ξ ^ 2 / (η * Real.sqrt k) +
          (m : ℝ) * η / Real.sqrt ((k : ℝ) - 1) ∧
      dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) ≤
        2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ k / ξ + ξ / Real.sqrt k +
          ((m : ℝ) * η ^ 2) / (ξ * Real.sqrt ((k : ℝ) - 1)) ∧
      ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ ≤
        fwlppPotential A b c ξ hξ η hη x₁ y₁ k :=
  ⟨fwlppX_nonneg hx₁ (Nat.one_le_of_lt hk),
    fwlpp_l1Infeasibility_le hxStar hyStar hη_pos hξ_bound hη_bound hx₁ hk,
    fwlpp_dualInfeasibility_le hxStar hyStar hξ_pos hξ_bound hη_bound hx₁ hk,
    fwlpp_dualityGap_le_potential hk⟩

/-- Exact `m = 1` specialization of `fwlpp_optdist_bounds`, matching the literal unscaled terms
`η / √(k - 1)` and `η² / (ξ √(k - 1))` when the dual dimension is `1`. -/
theorem fwlpp_optdist_bounds_dim_one {A₁ : Matrix (Fin 1) (Fin n) ℝ}
    {b₁ yStar₁ y₁' : EuclideanSpace ℝ (Fin 1)}
    (hxStar : LinearProgramming.IsPrimalOptimal A₁ b₁.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A₁ b₁.ofLp c.ofLp yStar₁.ofLp)
    (hξ_pos : 0 < ξ) (hη_pos : 0 < η)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar₁.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) {k : ℕ} (hk : 2 ≤ k) :
    (∀ j, 0 ≤ fwlppX A₁ b₁ c ξ hξ η hη x₁ y₁' k j) ∧
      ‖WithLp.toLp 1 (b₁ - Matrix.toEuclideanLin A₁ (fwlppX A₁ b₁ c ξ hξ η hη x₁ y₁' k)).ofLp‖ ≤
        2 * fwlppPotential A₁ b₁ c ξ hξ η hη x₁ y₁' k / η + ξ ^ 2 / (η * Real.sqrt k) +
          η / Real.sqrt ((k : ℝ) - 1) ∧
      dualInfeasibility A₁ c (fwlppY A₁ b₁ c ξ hξ η hη x₁ y₁' k) ≤
        2 * fwlppPotential A₁ b₁ c ξ hξ η hη x₁ y₁' k / ξ + ξ / Real.sqrt k +
          η ^ 2 / (ξ * Real.sqrt ((k : ℝ) - 1)) ∧
      ⟪c, fwlppX A₁ b₁ c ξ hξ η hη x₁ y₁' k⟫ - ⟪b₁, fwlppY A₁ b₁ c ξ hξ η hη x₁ y₁' k⟫ ≤
        fwlppPotential A₁ b₁ c ξ hξ η hη x₁ y₁' k := by
  simpa using fwlpp_optdist_bounds (hξ := hξ) (hη := hη) (y₁ := y₁')
    hxStar hyStar hξ_pos hη_pos hξ_bound hη_bound hx₁ hk

/-- Two-sided primal objective error bound `|⟪c, x_k⟫ - ⟪c, xStar⟫|` in terms of `U_k` for
`2 ≤ k`. -/
theorem fwlpp_abs_primalObj_sub_opt_le
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) {k : ℕ} (hk : 2 ≤ k) :
    |⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪c, xStar⟫| ≤
      fwlppPotential A b c ξ hξ η hη x₁ y₁ k + ξ ^ 2 / (2 * Real.sqrt k) +
        ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) := by
  set xk := fwlppX A b c ξ hξ η hη x₁ y₁ k
  set yk := fwlppY A b c ξ hξ η hη x₁ y₁ k
  have hcomb := fwlpp_half_infeasibility_sum_le (hξ := hξ) (hη := hη) (y₁ := y₁)
    hxStar hyStar hξ_bound hη_bound hx₁ hk
  have hlk_nn := dualInfeasibility_nonneg A c yk
  have hprim := primal_obj_ge_sub_linfNorm_mul_l1Norm hxStar hyStar
    (fwlppX_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη) (y₁ := y₁) hx₁
      (Nat.one_le_of_lt hk))
  have hy_mul := mul_le_mul_of_nonneg_right (by linarith : ‖yStar.ofLp‖ ≤ η / 2)
    (norm_nonneg (WithLp.toLp 1 (b - Matrix.toEuclideanLin A xk).ofLp))
  have hlk_term_nn : 0 ≤ (ξ / 2) * dualInfeasibility A c yk := mul_nonneg (by positivity) hlk_nn
  have hstrong := strongDuality_eq_of_isPrimalOptimal_of_isDualOptimal hxStar hyStar
  have hdual := dual_obj_le_add_l1Norm_mul_dualInfeasibility hxStar hyStar yk
  have hx_mul :=
    mul_le_mul_of_nonneg_right (by linarith : ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ / 2) hlk_nn
  have hr_bd := fwlpp_primalSubproblem_ge_dualInfeasibility (A := A) (b := b) (c := c)
    (hξ := hξ) (hη := hη) (x₁ := x₁) (y₁ := y₁) (Nat.one_le_of_lt hk)
  have hs_nn := fwlpp_dualSubproblem_nonneg (A := A) (b := b) (c := c)
    (hξ := hξ) (hη := hη) (x₁ := x₁) (y₁ := y₁) hk
  have hm_nn : 0 ≤ ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) := by positivity
  rw [abs_le]; refine ⟨by linarith, ?_⟩; rw [fwlppPotential_def]; linarith

/-- Two-sided dual objective error bound `|⟪b, y_k⟫ - ⟪b, yStar⟫|` in terms of `U_k` for
`2 ≤ k`. -/
theorem fwlpp_abs_dualObj_sub_opt_le
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) {k : ℕ} (hk : 2 ≤ k) :
    |⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, yStar⟫| ≤
      fwlppPotential A b c ξ hξ η hη x₁ y₁ k + ξ ^ 2 / (2 * Real.sqrt k) +
        ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) := by
  set xk := fwlppX A b c ξ hξ η hη x₁ y₁ k
  set yk := fwlppY A b c ξ hξ η hη x₁ y₁ k
  have hcomb := fwlpp_half_infeasibility_sum_le (hξ := hξ) (hη := hη) (y₁ := y₁)
    hxStar hyStar hξ_bound hη_bound hx₁ hk
  have hdual := dual_obj_le_add_l1Norm_mul_dualInfeasibility hxStar hyStar yk
  have hx_mul := mul_le_mul_of_nonneg_right (by linarith : ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ / 2)
    (dualInfeasibility_nonneg A c yk)
  have hres_nn := norm_nonneg (WithLp.toLp 1 (b - Matrix.toEuclideanLin A xk).ofLp)
  have hres_term_nn : 0 ≤ (η / 2) * ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A xk).ofLp‖ :=
    mul_nonneg (by positivity) hres_nn
  have hstrong := strongDuality_eq_of_isPrimalOptimal_of_isDualOptimal hxStar hyStar
  have hprim := primal_obj_ge_sub_linfNorm_mul_l1Norm hxStar hyStar
    (fwlppX_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη) (y₁ := y₁) hx₁
      (Nat.one_le_of_lt hk))
  have hy_mul := mul_le_mul_of_nonneg_right (by linarith : ‖yStar.ofLp‖ ≤ η / 2) hres_nn
  have hr_nn := fwlpp_primalSubproblem_nonneg (A := A) (b := b) (c := c)
    (hξ := hξ) (hη := hη) (x₁ := x₁) (y₁ := y₁) (Nat.one_le_of_lt hk)
  have hs_bd := fwlpp_dualSubproblem_ge_l1Norm (A := A) (b := b) (c := c)
    (hξ := hξ) (hη := hη) (x₁ := x₁) (y₁ := y₁) hk
  have hxi_nn : 0 ≤ ξ ^ 2 / (2 * Real.sqrt k) := by positivity
  rw [abs_le]; refine ⟨?_, by linarith⟩; rw [fwlppPotential_def]; linarith

end OptDistBounds

/-! ### Standing-Assumption-Compliant Counterexamples to Unscaled Dual-Dimension Terms -/

section ErrataCounterexamples

private lemma projPrimalSimplex_eq_zero_of_nonpos {n : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ∀ j, z j ≤ 0) : projPrimalSimplex ξ hξ z = 0 := by
  symm; rw [eq_projPrimalSimplex_iff hξ]
  refine ⟨zero_mem_primalSimplex n hξ, fun r hr ↦ ?_⟩
  simp only [sub_zero, real_inner_eq_dotProduct, dotProduct]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hz j) (hr.1 j)

private lemma projPrimalSimplex_fin1_eq_const_of_le {ξ : ℝ} (hξ : 0 ≤ ξ)
    {z : EuclideanSpace ℝ (Fin 1)} (hz : ξ ≤ z 0) :
    projPrimalSimplex ξ hξ z = WithLp.toLp 2 (fun _ ↦ ξ) := by
  symm; rw [eq_projPrimalSimplex_iff hξ]
  refine ⟨⟨fun _ ↦ hξ, by simp⟩, fun r hr ↦ ?_⟩
  rw [real_inner_eq_dotProduct, dotProduct, Fin.sum_univ_one]
  have hr0 : r 0 ≤ ξ := by simpa using hr.2
  exact mul_nonpos_of_nonneg_of_nonpos
    (by change 0 ≤ z 0 - ξ; linarith) (by change r 0 - ξ ≤ 0; linarith)

/-- Standing-assumption-compliant counterexample (`m = 2, n = 1, k = 2`) showing that omitting the
dual dimension factor `m` in the primal infeasibility bound makes the unscaled inequality strictly
false even when `x₁ ∈ primalSimplex 1 ξ` and `y₁ ∈ dualBox 2 η`. -/
theorem op2_unscaled_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (10 : ℝ)
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ)
    let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let ξ : ℝ := 1 / 5; let hξ : 0 ≤ ξ := by norm_num
    let η : ℝ := 1; let hη : 0 ≤ η := by norm_num
    let x₁ : EuclideanSpace ℝ (Fin 1) := 0; let y₁ : EuclideanSpace ℝ (Fin 2) := 0
    LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp ∧
      LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp ∧
      0 < ξ ∧ 0 < η ∧ 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ ∧ 2 * ‖yStar.ofLp‖ ≤ η ∧
      x₁ ∈ primalSimplex 1 ξ ∧ y₁ ∈ dualBox 2 η ∧
      2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ 2 / η + ξ ^ 2 / (η * Real.sqrt 2) +
          η / Real.sqrt ((2 : ℝ) - 1) <
        ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ 2)).ofLp‖ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (10 : ℝ)
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  set c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
  set xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ)
  set yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hξ : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have hη : (0 : ℝ) ≤ 1 := by norm_num
  have hxFeas : LinearProgramming.IsPrimalFeasible A b.ofLp xStar.ofLp :=
    ⟨funext fun i ↦ by fin_cases i <;> norm_num [A, b, xStar, Matrix.mulVec, dotProduct],
      fun _ ↦ by norm_num [xStar]⟩
  have hyFeas : LinearProgramming.IsDualFeasible A c.ofLp yStar.ofLp := fun j ↦ by
    fin_cases j; norm_num [A, c, yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcs : ∀ j, LinearProgramming.dualSlack A c.ofLp yStar.ofLp j * xStar.ofLp j = 0 := fun j ↦ by
    fin_cases j
    norm_num [LinearProgramming.dualSlack_apply, A, c, yStar, xStar, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hxOpt := LinearProgramming.isPrimalOptimal_of_complementary_slackness hxFeas hyFeas hcs
  have hyOpt := LinearProgramming.isDualOptimal_of_complementary_slackness hxFeas hyFeas hcs
  have hxStar_l1 : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ 1 / 5 := by
    rw [l1Norm_toLp_ofLp]; norm_num [xStar]
  have hyStar_linf : 2 * ‖yStar.ofLp‖ ≤ 1 := by
    linarith [(linfNorm_ofLp_le_iff (η := 1 / 2) yStar (by norm_num)).mpr fun _ ↦ by
      norm_num [yStar]]
  have hr2 : fwlppR A b c (1 / 5) hξ 1 hη 0 0 2 = 0 := by
    rw [fwlppR_succ_eq]
    exact projPrimalSimplex_eq_zero_of_nonpos hξ fun j ↦ by fin_cases j; simp [c]
  have hx2 : fwlppX A b c (1 / 5) hξ 1 hη 0 0 2 = 0 := by
    rw [fwlppX_succ_eq le_rfl, fwlppX_one, hr2, smul_zero, smul_zero, add_zero]
  have hs2 : fwlppS A b c (1 / 5) hξ 1 hη 0 0 2 = b := by
    ext i; rw [fwlppS_succ_eq, hx2, map_zero, sub_zero, projDualBox_apply]; norm_num [b]
  have hy2 : fwlppY A b c (1 / 5) hξ 1 hη 0 0 2 = yStar := by
    ext i; rw [fwlppY_succ_eq le_rfl, fwlppY_one, hs2]; norm_num [b, yStar]
  have hr3 : fwlppR A b c (1 / 5) hξ 1 hη 0 0 3 = 0 := by
    rw [fwlppR_succ_eq, hy2]
    refine projPrimalSimplex_eq_zero_of_nonpos hξ fun j ↦ ?_
    fin_cases j; change Real.sqrt 2 * ((Aᵀ *ᵥ yStar.ofLp) 0 - c 0) ≤ 0
    norm_num [A, c, yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs2_norm : ‖b‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq]; norm_num [b, Fin.sum_univ_two]
  have hU2 : fwlppPotential A b c (1 / 5) hξ 1 hη 0 0 2 = 1 - 1 / Real.sqrt 2 := by
    rw [fwlppPotential_def, hr3, hs2, hx2, hy2, hs2_norm]
    simp only [inner_zero_left, inner_zero_right, norm_zero, map_zero, sub_zero, neg_zero]
    have hbb : ⟪b, b⟫ = 2 := by
      rw [real_inner_eq_dotProduct]; norm_num [b, dotProduct, Fin.sum_univ_two]
    have hby : ⟪b, yStar⟫ = 1 := by
      rw [real_inner_eq_dotProduct]; norm_num [b, yStar, dotProduct, Fin.sum_univ_two]
    have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
    rw [hbb, hby]; push_cast; field_simp [hs2_ne]; ring
  have hl1_x2 :
      ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c (1 / 5) hξ 1 hη 0 0 2)).ofLp‖ =
        2 := by rw [hx2, map_zero, sub_zero, l1Norm_toLp_ofLp]; norm_num [b, Fin.sum_univ_two]
  refine ⟨hxOpt, hyOpt, by norm_num, by norm_num, hxStar_l1, hyStar_linf,
    zero_mem_primalSimplex 1 hξ, zero_mem_dualBox 2 hη, ?_⟩
  rw [hU2, hl1_x2, show ((2 : ℝ) - 1) = 1 by norm_num, Real.sqrt_one]
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h25 : 25 * Real.sqrt 2 < 49 := by
    have hsq : (25 * Real.sqrt 2) ^ 2 < 49 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hdiv : 1 < 49 / (25 * Real.sqrt 2) := (one_lt_div (by positivity)).mpr h25
  have hlhs_eq :
      2 * (1 - 1 / Real.sqrt 2) / 1 + (1 / 5 : ℝ) ^ 2 / (1 * Real.sqrt (2 : ℕ)) + 1 / 1 =
        3 - 49 / (25 * Real.sqrt 2) := by push_cast; field_simp [hs2_pos.ne']; ring
  linarith

/-- Standing-assumption-compliant counterexample (`m = 6, n = 1, k = 2`) showing that omitting the
dual dimension factor `m` in the dual infeasibility bound makes the unscaled inequality strictly
false (and every dual optimal `y` satisfies `1 / 2 ≤ ‖y‖`). -/
theorem op3_unscaled_counterexample :
    let A : Matrix (Fin 6) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-10 : ℝ)
    let b : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-30 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ)
    let yStar : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let ξ : ℝ := 1 / 5; let hξ : 0 ≤ ξ := by norm_num
    let η : ℝ := 1; let hη : 0 ≤ η := by norm_num
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (27 / 100 : ℝ)
    let y₁ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp ∧
      LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp ∧
      (∀ y : Fin 6 → ℝ, LinearProgramming.IsDualOptimal A b.ofLp c.ofLp y → 1 / 2 ≤ ‖y‖) ∧
      0 < ξ ∧ 0 < η ∧ 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ ∧ 2 * ‖yStar.ofLp‖ ≤ η ∧
      (∀ j, 0 ≤ x₁ j) ∧ y₁ ∈ dualBox 6 η ∧
      2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ 2 / ξ + ξ / Real.sqrt 2 +
          η ^ 2 / (ξ * Real.sqrt ((2 : ℝ) - 1)) <
        dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ 2) := by
  dsimp only
  set A : Matrix (Fin 6) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-10 : ℝ)
  set b : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
  set c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-30 : ℝ)
  set xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ)
  set yStar : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  set x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (27 / 100 : ℝ)
  set y₁ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hξ : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have hη : (0 : ℝ) ≤ 1 := by norm_num
  have hxFeas : LinearProgramming.IsPrimalFeasible A b.ofLp xStar.ofLp :=
    ⟨funext fun i ↦ by norm_num [A, b, xStar, Matrix.mulVec, dotProduct],
      fun _ ↦ by norm_num [xStar]⟩
  have hyFeas : LinearProgramming.IsDualFeasible A c.ofLp yStar.ofLp := fun j ↦ by
    fin_cases j; norm_num [A, c, yStar, Matrix.mulVec, dotProduct]
  have hcs : ∀ j, LinearProgramming.dualSlack A c.ofLp yStar.ofLp j * xStar.ofLp j = 0 := fun j ↦ by
    fin_cases j
    norm_num [LinearProgramming.dualSlack_apply, A, c, yStar, xStar, Matrix.mulVec, dotProduct]
  have hxOpt := LinearProgramming.isPrimalOptimal_of_complementary_slackness hxFeas hyFeas hcs
  have hyOpt := LinearProgramming.isDualOptimal_of_complementary_slackness hxFeas hyFeas hcs
  have hall_dual : ∀ y : Fin 6 → ℝ,
      LinearProgramming.IsDualOptimal A b.ofLp c.ofLp y → 1 / 2 ≤ ‖y‖ := fun y hy ↦ by
    have hfeas0 := hy.isDualFeasible.le 0
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      ← Finset.mul_sum] at hfeas0
    have hsum_le : ∑ i : Fin 6, y i ≤ 6 * ‖y‖ :=
      (Finset.sum_le_sum fun i _ ↦ (Real.le_norm_self (y i)).trans (norm_le_pi_norm y i)).trans_eq
        (by simp)
    linarith
  have hxStar_l1 : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ 1 / 5 := by
    rw [l1Norm_toLp_ofLp]; norm_num [xStar]
  have hyStar_linf : 2 * ‖yStar.ofLp‖ ≤ 1 := by
    linarith [(linfNorm_ofLp_le_iff (η := 1 / 2) yStar (by norm_num)).mpr fun _ ↦ by
      norm_num [yStar]]
  have hr2 : fwlppR A b c (1 / 5) hξ 1 hη x₁ y₁ 2 = 0 := by
    rw [fwlppR_succ_eq, fwlppY_one]
    refine projPrimalSimplex_eq_zero_of_nonpos hξ fun j ↦ ?_
    fin_cases j; change Real.sqrt (1 : ℕ) * ((Aᵀ *ᵥ y₁.ofLp) 0 - c 0) ≤ 0
    norm_num [A, c, y₁, Matrix.mulVec, dotProduct]
  have hx2 : fwlppX A b c (1 / 5) hξ 1 hη x₁ y₁ 2 = WithLp.toLp 2 fun _ ↦ (27 / 200 : ℝ) := by
    ext j; rw [fwlppX_succ_eq le_rfl, fwlppX_one, hr2, smul_zero, add_zero]; norm_num [x₁]
  have hres2 : b - Matrix.toEuclideanLin A (fwlppX A b c (1 / 5) hξ 1 hη x₁ y₁ 2) =
      WithLp.toLp 2 (fun _ ↦ (7 / 20 : ℝ)) := by
    ext i; rw [hx2]; change b i - (A *ᵥ fun _ ↦ (27 / 200 : ℝ)) i = 7 / 20
    norm_num [A, b, Matrix.mulVec, dotProduct]
  have hs2 : fwlppS A b c (1 / 5) hξ 1 hη x₁ y₁ 2 = WithLp.toLp 2 fun _ ↦ (7 / 20 : ℝ) := by
    ext i; rw [fwlppS_succ_eq, hres2, projDualBox_apply]; norm_num
  have hy2 : fwlppY A b c (1 / 5) hξ 1 hη x₁ y₁ 2 = WithLp.toLp 2 fun _ ↦ (17 / 40 : ℝ) := by
    ext i; rw [fwlppY_succ_eq le_rfl, fwlppY_one, hs2]; norm_num [y₁]
  have hgrad2 : Matrix.toEuclideanLin Aᵀ (fwlppY A b c (1 / 5) hξ 1 hη x₁ y₁ 2) - c =
      WithLp.toLp 2 (fun _ ↦ (9 / 2 : ℝ)) := by
    ext j; fin_cases j; rw [hy2]
    change (Aᵀ *ᵥ fun _ : Fin 6 ↦ (17 / 40 : ℝ)) 0 - c 0 = 9 / 2
    norm_num [A, c, Matrix.mulVec, dotProduct]
  have hdi2 : dualInfeasibility A c (fwlppY A b c (1 / 5) hξ 1 hη x₁ y₁ 2) = 9 / 2 := by
    rw [dualInfeasibility_eq_max_sup', hgrad2, Finset.sup'_const]; norm_num
  have hr3 : fwlppR A b c (1 / 5) hξ 1 hη x₁ y₁ 3 = WithLp.toLp 2 fun _ ↦ (1 / 5 : ℝ) := by
    rw [fwlppR_succ_eq, hgrad2]; refine projPrimalSimplex_fin1_eq_const_of_le hξ ?_
    have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    change 1 / 5 ≤ Real.sqrt (2 : ℕ) * (9 / 2); push_cast; linarith
  have hU2 : fwlppPotential A b c (1 / 5) hξ 1 hη x₁ y₁ 2 =
      27 / 200 - 31 / (80 * Real.sqrt 2) := by
    have hc_sub : c - Matrix.toEuclideanLin Aᵀ (fwlppY A b c (1 / 5) hξ 1 hη x₁ y₁ 2) =
        WithLp.toLp 2 (fun _ ↦ (-9 / 2 : ℝ)) := by
      ext j; have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) hgrad2
      change c j - (Matrix.toEuclideanLin Aᵀ (fwlppY A b c (1 / 5) hξ 1 hη x₁ y₁ 2)) j = -9 / 2
      change (Matrix.toEuclideanLin Aᵀ (fwlppY A b c (1 / 5) hξ 1 hη x₁ y₁ 2)) j - c j = 9 / 2 at hj
      linarith
    rw [fwlppPotential_def, hr3, hc_sub, hres2, hs2, hx2, hy2]
    have hin1 : ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 5 : ℝ)),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (-9 / 2 : ℝ))⟫ = -9 / 10 := by
      rw [real_inner_eq_dotProduct]; norm_num [dotProduct]
    have hnr3 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 5 : ℝ))‖ ^ 2 = 1 / 25 := by
      rw [EuclideanSpace.norm_sq_eq]; norm_num
    have hin2 : ⟪WithLp.toLp 2 (fun _ : Fin 6 ↦ (7 / 20 : ℝ)),
        WithLp.toLp 2 (fun _ : Fin 6 ↦ (7 / 20 : ℝ))⟫ = 147 / 200 := by
      rw [real_inner_eq_dotProduct]; norm_num [dotProduct]
    have hns2 : ‖WithLp.toLp 2 (fun _ : Fin 6 ↦ (7 / 20 : ℝ))‖ ^ 2 = 147 / 200 := by
      rw [EuclideanSpace.norm_sq_eq]; norm_num
    have hin3 : ⟪c, WithLp.toLp 2 (fun _ : Fin 1 ↦ (27 / 200 : ℝ))⟫ = -81 / 20 := by
      rw [real_inner_eq_dotProduct]; norm_num [c, dotProduct]
    have hin4 : ⟪b, WithLp.toLp 2 (fun _ : Fin 6 ↦ (17 / 40 : ℝ))⟫ = -51 / 20 := by
      rw [real_inner_eq_dotProduct]; norm_num [b, dotProduct]
    have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
    rw [hin1, hnr3, hin2, hns2, hin3, hin4]; push_cast; field_simp [hs2_ne]; ring
  refine ⟨hxOpt, hyOpt, hall_dual, by norm_num, by norm_num, hxStar_l1, hyStar_linf,
    fun _ ↦ by norm_num [x₁], fun _ ↦ by norm_num [y₁], ?_⟩
  rw [hU2, hdi2, show ((2 : ℝ) - 1) = 1 by norm_num, Real.sqrt_one]
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h74 : 74 * Real.sqrt 2 < 147 := by
    have hsq : (74 * Real.sqrt 2) ^ 2 < 147 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hfrac : (37 : ℝ) / 20 < 147 / (40 * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hlhs_eq :
      2 * (27 / 200 - 31 / (80 * Real.sqrt 2)) / (1 / 5) + (1 / 5) / Real.sqrt 2 +
          1 ^ 2 / ((1 / 5) * 1) = 127 / 20 - 147 / (40 * Real.sqrt 2) := by
    field_simp [hs2_pos.ne']; ring
  linarith

/-- Standing-assumption-compliant counterexample (`m = 2, n = 1, k = 2`) for the isolated third-term
algebraic step in the proof of Lemma 1 (`fwlp.tex` lines 395–397): `(k - 1 / (3 k))² > k² - 1` and
`ε_{k+1}''' < -m η² / (6 k² √(k - 1))`, while the full residual satisfies `0 ≤ ε_{k+1}` by
`fwlppEps_nonneg` so Lemma 1's statement holds unconditionally (`fwlppEps_ge_neg_div`). -/
theorem lemma1_eps_third_term_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (10 : ℝ)
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ)
    let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let ξ : ℝ := 1 / 5; let hξ : 0 ≤ ξ := by norm_num
    let η : ℝ := 1; let hη : 0 ≤ η := by norm_num
    let x₁ : EuclideanSpace ℝ (Fin 1) := 0; let y₁ : EuclideanSpace ℝ (Fin 2) := 0
    LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp ∧
      LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp ∧
      0 < ξ ∧ 0 < η ∧ 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ ∧ 2 * ‖yStar.ofLp‖ ≤ η ∧
      x₁ ∈ primalSimplex 1 ξ ∧ y₁ ∈ dualBox 2 η ∧
      (2 : ℝ) ^ 2 - 1 < ((2 : ℝ) - 1 / (3 * (2 : ℝ))) ^ 2 ∧
      (Real.sqrt ((2 : ℝ) + 1) / (2 * (2 : ℝ)) - 1 / (2 * Real.sqrt ((2 : ℝ) - 1))) *
          ‖fwlppS A b c ξ hξ η hη x₁ y₁ 3‖ ^ 2 <
        -(2 : ℝ) * η ^ 2 / (6 * (2 : ℝ) ^ 2 * Real.sqrt ((2 : ℝ) - 1)) ∧
      0 ≤ fwlppEps A b c ξ hξ η hη x₁ y₁ 3 := by
  dsimp only
  obtain ⟨hxOpt, hyOpt, hξ_pos, hη_pos, hxStar_l1, hyStar_linf, hx₁_mem, hy₁_mem, _⟩ :=
    op2_unscaled_counterexample
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (10 : ℝ)
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  set c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (10 : ℝ)
  set yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hξ : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have hη : (0 : ℝ) ≤ 1 := by norm_num
  have hr2 : fwlppR A b c (1 / 5) hξ 1 hη 0 0 2 = 0 := by
    rw [fwlppR_succ_eq]
    exact projPrimalSimplex_eq_zero_of_nonpos hξ fun j ↦ by fin_cases j; simp [c]
  have hx2 : fwlppX A b c (1 / 5) hξ 1 hη 0 0 2 = 0 := by
    rw [fwlppX_succ_eq le_rfl, fwlppX_one, hr2, smul_zero, smul_zero, add_zero]
  have hs2 : fwlppS A b c (1 / 5) hξ 1 hη 0 0 2 = b := by
    ext i; rw [fwlppS_succ_eq, hx2, map_zero, sub_zero, projDualBox_apply]; norm_num [b]
  have hy2 : fwlppY A b c (1 / 5) hξ 1 hη 0 0 2 = yStar := by
    ext i; rw [fwlppY_succ_eq le_rfl, fwlppY_one, hs2]; norm_num [b, yStar]
  have hr3 : fwlppR A b c (1 / 5) hξ 1 hη 0 0 3 = 0 := by
    rw [fwlppR_succ_eq, hy2]
    refine projPrimalSimplex_eq_zero_of_nonpos hξ fun j ↦ ?_
    fin_cases j; change Real.sqrt 2 * ((Aᵀ *ᵥ yStar.ofLp) 0 - c 0) ≤ 0
    norm_num [A, c, yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx3 : fwlppX A b c (1 / 5) hξ 1 hη 0 0 3 = 0 := by
    rw [fwlppX_succ_eq (by omega : 1 ≤ 2), hx2, hr3, smul_zero, smul_zero, add_zero]
  have h1_le_s2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hs3 : fwlppS A b c (1 / 5) hξ 1 hη 0 0 3 = b := by
    ext i
    rw [fwlppS_succ_eq, hx3, map_zero, sub_zero, projDualBox_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, b, mul_one, Nat.cast_ofNat]
    rw [min_eq_left h1_le_s2]
    norm_num
  have hs3_norm : ‖fwlppS A b c (1 / 5) hξ 1 hη 0 0 3‖ ^ 2 = 2 := by
    rw [hs3, EuclideanSpace.norm_sq_eq]; norm_num [b, Fin.sum_univ_two]
  refine ⟨hxOpt, hyOpt, hξ_pos, hη_pos, hxStar_l1, hyStar_linf, hx₁_mem, hy₁_mem, by norm_num, ?_,
    fwlppEps_nonneg (k := 2) le_rfl⟩
  rw [hs3_norm, show ((2 : ℝ) + 1) = 3 by norm_num, show ((2 : ℝ) - 1) = 1 by norm_num,
    Real.sqrt_one]
  have h3lt : 6 * Real.sqrt 3 < 11 := by
    have hsq : (6 * Real.sqrt 3) ^ 2 < 11 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  linarith

end ErrataCounterexamples

/-! ### $O(1/\sqrt{k})$ Iterate Convergence Rate and $O(1/\epsilon^2)$ Complexity -/

section ConvergenceAndComplexity

/-- Explicit $O(1/\sqrt{k})$ primal $\ell_1$-infeasibility rate constant
`(2 F + ξ²) / η + √2 m η`. -/
noncomputable def fwlppPrimalRateConst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ)
    (hη : 0 ≤ η) (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * fwlppConstF A b c ξ hξ η hη x₁ y₁ + ξ ^ 2) / η + Real.sqrt 2 * (m : ℝ) * η

lemma fwlppPrimalRateConst_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ)
    (hη : 0 ≤ η) (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    fwlppPrimalRateConst A b c ξ hξ η hη x₁ y₁ =
      (2 * fwlppConstF A b c ξ hξ η hη x₁ y₁ + ξ ^ 2) / η + Real.sqrt 2 * (m : ℝ) * η := by rfl

/-- Explicit $O(1/\sqrt{k})$ dual-infeasibility rate constant `(2 F + ξ² + √2 m η²) / ξ`. -/
noncomputable def fwlppDualRateConst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ)
    (hη : 0 ≤ η) (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * fwlppConstF A b c ξ hξ η hη x₁ y₁ + ξ ^ 2 + Real.sqrt 2 * (m : ℝ) * η ^ 2) / ξ

lemma fwlppDualRateConst_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ)
    (hη : 0 ≤ η) (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    fwlppDualRateConst A b c ξ hξ η hη x₁ y₁ =
      (2 * fwlppConstF A b c ξ hξ η hη x₁ y₁ + ξ ^ 2 + Real.sqrt 2 * (m : ℝ) * η ^ 2) / ξ := by
  rfl

/-- Explicit $O(1/\sqrt{k})$ objective-error and saddle-gap rate constant
`F + ξ² / 2 + √2 m η² / 2`. -/
noncomputable def fwlppObjRateConst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ)
    (hη : 0 ≤ η) (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fwlppConstF A b c ξ hξ η hη x₁ y₁ + ξ ^ 2 / 2 + Real.sqrt 2 * (m : ℝ) * η ^ 2 / 2

lemma fwlppObjRateConst_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ)
    (hη : 0 ≤ η) (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    fwlppObjRateConst A b c ξ hξ η hη x₁ y₁ =
      fwlppConstF A b c ξ hξ η hη x₁ y₁ + ξ ^ 2 / 2 + Real.sqrt 2 * (m : ℝ) * η ^ 2 / 2 := by rfl

/-- Master $O(1/\epsilon^2)$ iteration-complexity constant
`(max (fwlppPrimalRateConst ...) (max (fwlppDualRateConst ...) (fwlppObjRateConst ...)))²`. -/
noncomputable def fwlppComplexityConst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ)
    (hη : 0 ≤ η) (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (max (fwlppPrimalRateConst A b c ξ hξ η hη x₁ y₁)
    (max (fwlppDualRateConst A b c ξ hξ η hη x₁ y₁)
      (fwlppObjRateConst A b c ξ hξ η hη x₁ y₁))) ^ 2

lemma fwlppComplexityConst_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ)
    (hη : 0 ≤ η) (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) :
    fwlppComplexityConst A b c ξ hξ η hη x₁ y₁ =
      (max (fwlppPrimalRateConst A b c ξ hξ η hη x₁ y₁)
        (max (fwlppDualRateConst A b c ξ hξ η hη x₁ y₁)
          (fwlppObjRateConst A b c ξ hξ η hη x₁ y₁))) ^ 2 := by rfl

private lemma inv_sqrt_pred_le_sqrt_two_div_sqrt {k : ℕ} (hk : 2 ≤ k) :
    1 / Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt 2 / Real.sqrt k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith)),
    one_mul, ← Real.sqrt_mul two_pos.le]
  exact Real.sqrt_le_sqrt (by linarith)

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {c xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
  {ξ : ℝ} {hξ : 0 ≤ ξ} {η : ℝ} {hη : 0 ≤ η}
  {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}

/-- Explicit $O(1/\sqrt{k})$ convergence rates for primal infeasibility, dual infeasibility,
duality gap, primal and dual objective errors, and modified saddle-point gap for `2 ≤ k`. -/
theorem fwlpp_convergence_rate
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_pos : 0 < ξ) (hη_pos : 0 < η)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) (hy₁ : y₁ ∈ dualBox m η) {k : ℕ} (hk : 2 ≤ k) :
    ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ ≤
        fwlppPrimalRateConst A b c ξ hξ η hη x₁ y₁ / Real.sqrt k ∧
      dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) ≤
        fwlppDualRateConst A b c ξ hξ η hη x₁ y₁ / Real.sqrt k ∧
      ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ ≤
        fwlppConstF A b c ξ hξ η hη x₁ y₁ / Real.sqrt k ∧
      |⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪c, xStar⟫| ≤
        fwlppObjRateConst A b c ξ hξ η hη x₁ y₁ / Real.sqrt k ∧
      |⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, yStar⟫| ≤
        fwlppObjRateConst A b c ξ hξ η hη x₁ y₁ / Real.sqrt k ∧
      fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k ≤
        fwlppObjRateConst A b c ξ hξ η hη x₁ y₁ / Real.sqrt k := by
  set F := fwlppConstF A b c ξ hξ η hη x₁ y₁
  have hUk : fwlppPotential A b c ξ hξ η hη x₁ y₁ k ≤ F / Real.sqrt k :=
    fwlppPotential_le_div_sqrt hy₁ hk
  have hinv := inv_sqrt_pred_le_sqrt_two_div_sqrt hk
  have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcommon :
      fwlppPotential A b c ξ hξ η hη x₁ y₁ k + ξ ^ 2 / (2 * Real.sqrt k) +
          ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) ≤
        fwlppObjRateConst A b c ξ hξ η hη x₁ y₁ / Real.sqrt k := by
    have hm_mul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (m : ℝ) * η ^ 2 / 2)
    have hsum_eq : F / Real.sqrt k + ξ ^ 2 / (2 * Real.sqrt k) +
        (Real.sqrt 2 * (m : ℝ) * η ^ 2 / 2) / Real.sqrt k =
        fwlppObjRateConst A b c ξ hξ η hη x₁ y₁ / Real.sqrt k := by
      rw [fwlppObjRateConst_def]; dsimp only [F]; field_simp [hsk_ne]
    linarith [show ((m : ℝ) * η ^ 2 / 2) * (1 / Real.sqrt ((k : ℝ) - 1)) =
        ((m : ℝ) * η ^ 2) / (2 * Real.sqrt ((k : ℝ) - 1)) by ring,
      show ((m : ℝ) * η ^ 2 / 2) * (Real.sqrt 2 / Real.sqrt k) =
        (Real.sqrt 2 * (m : ℝ) * η ^ 2 / 2) / Real.sqrt k by ring]
  refine ⟨?_, ?_, (fwlpp_dualityGap_le_potential hk).trans hUk,
    (fwlpp_abs_primalObj_sub_opt_le hxStar hyStar hξ_bound hη_bound hx₁ hk).trans hcommon,
    (fwlpp_abs_dualObj_sub_opt_le hxStar hyStar hξ_bound hη_bound hx₁ hk).trans hcommon,
    by linarith [fwlppSaddleGap_sub_potential_le A b c ξ hξ η hη x₁ y₁ hk]⟩
  · have hl1 := fwlpp_l1Infeasibility_le (hξ := hξ) (hη := hη) (y₁ := y₁)
      hxStar hyStar hη_pos hξ_bound hη_bound hx₁ hk
    have h1 : 2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ k / η ≤ 2 * (F / Real.sqrt k) / η := by
      gcongr
    have hm_mul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (m : ℝ) * η)
    have heq : 2 * (F / Real.sqrt k) / η + ξ ^ 2 / (η * Real.sqrt k) +
        (Real.sqrt 2 * (m : ℝ) * η) / Real.sqrt k =
        fwlppPrimalRateConst A b c ξ hξ η hη x₁ y₁ / Real.sqrt k := by
      rw [fwlppPrimalRateConst_def]; dsimp only [F]; field_simp [hη_pos.ne', hsk_ne]
    linarith [mul_one_div ((m : ℝ) * η) (Real.sqrt ((k : ℝ) - 1)),
      show ((m : ℝ) * η) * (Real.sqrt 2 / Real.sqrt k) =
        (Real.sqrt 2 * (m : ℝ) * η) / Real.sqrt k by ring]
  · have hdi := fwlpp_dualInfeasibility_le (hξ := hξ) (hη := hη) (y₁ := y₁)
      hxStar hyStar hξ_pos hξ_bound hη_bound hx₁ hk
    have h1 : 2 * fwlppPotential A b c ξ hξ η hη x₁ y₁ k / ξ ≤ 2 * (F / Real.sqrt k) / ξ := by
      gcongr
    have hm_mul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ ((m : ℝ) * η ^ 2) / ξ)
    have heq : 2 * (F / Real.sqrt k) / ξ + ξ / Real.sqrt k +
        (Real.sqrt 2 * (m : ℝ) * η ^ 2) / (ξ * Real.sqrt k) =
        fwlppDualRateConst A b c ξ hξ η hη x₁ y₁ / Real.sqrt k := by
      rw [fwlppDualRateConst_def]; dsimp only [F]; field_simp [hξ_pos.ne', hsk_ne]
    linarith [show (((m : ℝ) * η ^ 2) / ξ) * (1 / Real.sqrt ((k : ℝ) - 1)) =
        ((m : ℝ) * η ^ 2) / (ξ * Real.sqrt ((k : ℝ) - 1)) by ring,
      show (((m : ℝ) * η ^ 2) / ξ) * (Real.sqrt 2 / Real.sqrt k) =
        (Real.sqrt 2 * (m : ℝ) * η ^ 2) / (ξ * Real.sqrt k) by ring]

/-- $O(1/\epsilon^2)$ iteration-complexity theorem for FWLP-P: there exists `C > 0` independent of
`ε` and `k` such that for every `ε > 0` and every `k ≥ max 2 ⌈C / ε²⌉₊`, the iterate `(x_k, y_k)` is
`ε`-feasible and `ε`-optimal in primal-dual objectives and modified saddle-point gap. -/
theorem fwlpp_epsilon_optimal_complexity
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_pos : 0 < ξ) (hη_pos : 0 < η)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) (hy₁ : y₁ ∈ dualBox m η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, max 2 ⌈C / ε ^ 2⌉₊ ≤ k →
      (∀ j, 0 ≤ fwlppX A b c ξ hξ η hη x₁ y₁ k j) ∧
        ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ ≤ ε ∧
        dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) ≤ ε ∧
        ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ ≤ ε ∧
        (|⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪c, xStar⟫| ≤ ε ∧
          |⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, yStar⟫| ≤ ε) ∧
        fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k ≤ ε := by
  set M := max (fwlppPrimalRateConst A b c ξ hξ η hη x₁ y₁)
    (max (fwlppDualRateConst A b c ξ hξ η hη x₁ y₁) (fwlppObjRateConst A b c ξ hξ η hη x₁ y₁))
  have hF_nn := fwlppConstF_nonneg A b c ξ hξ η hη x₁ y₁
  have hObj_pos : 0 < fwlppObjRateConst A b c ξ hξ η hη x₁ y₁ := by
    rw [fwlppObjRateConst_def]
    linarith [show 0 < ξ ^ 2 / 2 by positivity,
      show 0 ≤ Real.sqrt 2 * (m : ℝ) * η ^ 2 / 2 by positivity]
  have hM_pos : 0 < M := lt_of_lt_of_le hObj_pos ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨fwlppComplexityConst A b c ξ hξ η hη x₁ y₁, by
      rw [fwlppComplexityConst_def]; exact sq_pos_of_pos hM_pos, fun ε hε k hk_max ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk_max
  have hk_ceil : ⌈fwlppComplexityConst A b c ξ hξ η hη x₁ y₁ / ε ^ 2⌉₊ ≤ k :=
    (le_max_right _ _).trans hk_max
  have hsk_pos : 0 < Real.sqrt k :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by norm_num) hk2))
  have hsq_le : (M / ε) ^ 2 ≤ k := by
    rw [div_pow, ← fwlppComplexityConst_def]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk_ceil)
  have hMe_le : M / ε ≤ Real.sqrt k := by
    have hs := Real.sqrt_le_sqrt hsq_le; rwa [Real.sqrt_sq (by positivity)] at hs
  have hM_div_le : M / Real.sqrt k ≤ ε :=
    (div_le_iff₀ hsk_pos).mpr (((div_le_iff₀ hε).mp hMe_le).trans_eq (mul_comm _ _))
  obtain ⟨hr_l1, hr_di, hr_dg, hr_pobj, hr_dobj, hr_sg⟩ :=
    fwlpp_convergence_rate (hξ := hξ) (hη := hη) (y₁ := y₁)
      hxStar hyStar hξ_pos hη_pos hξ_bound hη_bound hx₁ hy₁ hk2
  have hP_le : fwlppPrimalRateConst A b c ξ hξ η hη x₁ y₁ ≤ M := le_max_left _ _
  have hD_le : fwlppDualRateConst A b c ξ hξ η hη x₁ y₁ ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hO_le : fwlppObjRateConst A b c ξ hξ η hη x₁ y₁ ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hF_le : fwlppConstF A b c ξ hξ η hη x₁ y₁ ≤ M := by
    refine (?_ : _ ≤ fwlppObjRateConst A b c ξ hξ η hη x₁ y₁).trans hO_le
    rw [fwlppObjRateConst_def]
    linarith [show 0 ≤ ξ ^ 2 / 2 + Real.sqrt 2 * (m : ℝ) * η ^ 2 / 2 by positivity]
  exact ⟨fwlppX_nonneg hx₁ (Nat.one_le_of_lt hk2),
    hr_l1.trans ((div_le_div_of_nonneg_right hP_le hsk_pos.le).trans hM_div_le),
    hr_di.trans ((div_le_div_of_nonneg_right hD_le hsk_pos.le).trans hM_div_le),
    hr_dg.trans ((div_le_div_of_nonneg_right hF_le hsk_pos.le).trans hM_div_le),
    ⟨hr_pobj.trans ((div_le_div_of_nonneg_right hO_le hsk_pos.le).trans hM_div_le),
      hr_dobj.trans ((div_le_div_of_nonneg_right hO_le hsk_pos.le).trans hM_div_le)⟩,
    hr_sg.trans ((div_le_div_of_nonneg_right hO_le hsk_pos.le).trans hM_div_le)⟩

/-- End-to-end $O(1/\epsilon^2)$ complexity starting from arbitrary initial vectors
`x₀ : EuclideanSpace ℝ (Fin n)` and `y₀ : EuclideanSpace ℝ (Fin m)` via `fwlpInitFrom`. -/
theorem fwlpp_epsilon_optimal_complexity_init [NeZero n]
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_pos : 0 < ξ) (hη_pos : 0 < η)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m)) :
    let init := fwlpInitFrom A b c ξ η x₀ y₀
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, max 2 ⌈C / ε ^ 2⌉₊ ≤ k →
      (∀ j, 0 ≤ fwlppX A b c ξ hξ η hη init.1 init.2 k j) ∧
        ‖WithLp.toLp 1
            (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη init.1 init.2 k)).ofLp‖ ≤ ε ∧
        dualInfeasibility A c (fwlppY A b c ξ hξ η hη init.1 init.2 k) ≤ ε ∧
        ⟪c, fwlppX A b c ξ hξ η hη init.1 init.2 k⟫ -
            ⟪b, fwlppY A b c ξ hξ η hη init.1 init.2 k⟫ ≤ ε ∧
        (|⟪c, fwlppX A b c ξ hξ η hη init.1 init.2 k⟫ - ⟪c, xStar⟫| ≤ ε ∧
          |⟪b, fwlppY A b c ξ hξ η hη init.1 init.2 k⟫ - ⟪b, yStar⟫| ≤ ε) ∧
        fwlppSaddleGap A b c ξ hξ η hη init.1 init.2 k ≤ ε := by
  dsimp only; obtain ⟨hx1, hy1⟩ := fwlpInitFrom_mem A b c hξ hη x₀ y₀
  exact fwlpp_epsilon_optimal_complexity hxStar hyStar hξ_pos hη_pos hξ_bound hη_bound hx1.1 hy1

private lemma fwlppSaddleGap_nonneg_of_optimal
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k := by
  set xk := fwlppX A b c ξ hξ η hη x₁ y₁ k
  set yk := fwlppY A b c ξ hξ η hη x₁ y₁ k
  have hprim := primal_obj_ge_sub_linfNorm_mul_l1Norm hxStar hyStar
    (fwlppX_nonneg (A := A) (b := b) (c := c) (hξ := hξ) (hη := hη) (y₁ := y₁) hx₁ hk)
  have hdual := dual_obj_le_add_l1Norm_mul_dualInfeasibility hxStar hyStar yk
  have hstrong := strongDuality_eq_of_isPrimalOptimal_of_isDualOptimal hxStar hyStar
  have hx_mul := mul_le_mul_of_nonneg_right (by linarith : ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ)
    (dualInfeasibility_nonneg A c yk)
  have hy_mul := mul_le_mul_of_nonneg_right (by linarith : ‖yStar.ofLp‖ ≤ η)
    (norm_nonneg (WithLp.toLp 1 (b - Matrix.toEuclideanLin A xk).ofLp))
  rw [fwlppSaddleGap_eq]; linarith

/-- Asymptotic convergence (`Filter.Tendsto` as `k → ∞`) of primal infeasibility, dual
infeasibility, duality gap, and modified saddle-point gap to `0`, and of primal and dual objective
values to the common optimal LP value. -/
theorem tendsto_fwlpp_infeasibility_and_gap_zero
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_pos : 0 < ξ) (hη_pos : 0 < η)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) (hy₁ : y₁ ∈ dualBox m η) :
    Filter.Tendsto
        (fun k ↦
          ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫)
        Filter.atTop (nhds ⟪c, xStar⟫) ∧
      Filter.Tendsto (fun k ↦ ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫)
        Filter.atTop (nhds ⟪b, yStar⟫) ∧
      Filter.Tendsto
        (fun k ↦ ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k)
        Filter.atTop (nhds 0) := by
  obtain ⟨C, -, hC⟩ := fwlpp_epsilon_optimal_complexity (hξ := hξ) (hη := hη) (y₁ := y₁)
    hxStar hyStar hξ_pos hη_pos hξ_bound hη_bound hx₁ hy₁
  have ht_pobj : Filter.Tendsto (fun k ↦ ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫)
      Filter.atTop (nhds ⟪c, xStar⟫) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨max 2 ⌈C / (ε / 2) ^ 2⌉₊, fun k hk ↦ by
      rw [Real.dist_eq]; linarith [(hC (ε / 2) (half_pos hε) k hk).2.2.2.2.1.1]⟩
  have ht_dobj : Filter.Tendsto (fun k ↦ ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫)
      Filter.atTop (nhds ⟪b, yStar⟫) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨max 2 ⌈C / (ε / 2) ^ 2⌉₊, fun k hk ↦ by
      rw [Real.dist_eq]; linarith [(hC (ε / 2) (half_pos hε) k hk).2.2.2.2.1.2]⟩
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨max 2 ⌈C / (ε / 2) ^ 2⌉₊, fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      linarith [(hC (ε / 2) (half_pos hε) k hk).2.1]⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨max 2 ⌈C / (ε / 2) ^ 2⌉₊, fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualInfeasibility_nonneg A c _)]
      linarith [(hC (ε / 2) (half_pos hε) k hk).2.2.1]⟩,
    ht_pobj, ht_dobj, by
      simpa [strongDuality_eq_of_isPrimalOptimal_of_isDualOptimal hxStar hyStar] using
        ht_pobj.sub ht_dobj,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨max 2 ⌈C / (ε / 2) ^ 2⌉₊, fun k hk ↦ by
      have hnn := fwlppSaddleGap_nonneg_of_optimal (hξ := hξ) (hη := hη) (y₁ := y₁)
        hxStar hyStar hξ_bound hη_bound hx₁ (Nat.one_le_of_lt ((le_max_left _ _).trans hk))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      linarith [(hC (ε / 2) (half_pos hε) k hk).2.2.2.2.2]⟩⟩

/-- Algorithmic synthesis connecting the rank-1 unit-simplex QP solver `algRk1` and closed-form box
clipping directly to the FWLP-P primal-dual iterate updates and $O(1/\epsilon^2)$ complexity. -/
theorem fwlpp_algRk1_step_convergence [NeZero n]
    (hxStar : LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp)
    (hyStar : LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp)
    (hξ_pos : 0 < ξ) (hη_pos : 0 < η)
    (hξ_bound : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ) (hη_bound : 2 * ‖yStar.ofLp‖ ≤ η)
    (hx₁ : ∀ j, 0 ≤ x₁ j) (hy₁ : y₁ ∈ dualBox m η) :
    (∀ k : ℕ, 1 ≤ k →
      let wk := (Real.sqrt k / ξ) •
        (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k) - c)
      IsUnitSimplexKKT wk (algRk1 wk).1 (algRk1 wk).2.1 (algRk1 wk).2.2 ∧
        fwlppX A b c ξ hξ η hη x₁ y₁ (k + 1) =
          ((k : ℝ) / ((k : ℝ) + 1)) • fwlppX A b c ξ hξ η hη x₁ y₁ k +
            (ξ / ((k : ℝ) + 1)) • (algRk1 wk).1) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, max 2 ⌈C / ε ^ 2⌉₊ ≤ k →
      (∀ j, 0 ≤ fwlppX A b c ξ hξ η hη x₁ y₁ k j) ∧
        ‖WithLp.toLp 1 (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)).ofLp‖ ≤ ε ∧
        dualInfeasibility A c (fwlppY A b c ξ hξ η hη x₁ y₁ k) ≤ ε ∧
        ⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ ≤ ε ∧
        (|⟪c, fwlppX A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪c, xStar⟫| ≤ ε ∧
          |⟪b, fwlppY A b c ξ hξ η hη x₁ y₁ k⟫ - ⟪b, yStar⟫| ≤ ε) ∧
        fwlppSaddleGap A b c ξ hξ η hη x₁ y₁ k ≤ ε := by
  refine ⟨fun k hk ↦ ⟨isUnitSimplexKKT_algRk1 _, ?_⟩,
    fwlpp_epsilon_optimal_complexity hxStar hyStar hξ_pos hη_pos hξ_bound hη_bound hx₁ hy₁⟩
  rw [fwlppX_succ_eq hk, fwlppR_succ_eq_smul_algRk1 A b c hξ_pos x₁ y₁ k, smul_smul,
    one_div_mul_eq_div]

end ConvergenceAndComplexity

/-! ### Non-Degenerate Intended-Domain Joint Satisfiability Witness -/

section NondegenerateWitness

/-- Non-degenerate `2 × 3` standard-form linear program simultaneously satisfying all standing
primal-dual optimality and redundant-radius hypotheses (`A ≠ 0`, `xStar ≠ 0`, `yStar ≠ 0`,
`2 ‖xStar‖₁ ≤ ξ`, `2 ‖yStar‖_∞ ≤ η`) and instantiating the potential decay, iterate optimality,
$O(1/\epsilon^2)$ complexity, and unit-simplex KKT projection theorems. -/
theorem exists_nondegenerate_fwlpp_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (b yStar y₀ : EuclideanSpace ℝ (Fin 2))
      (c xStar x₀ : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) (hξ : 0 ≤ ξ) (η : ℝ) (hη : 0 ≤ η),
      A ≠ 0 ∧ xStar ≠ 0 ∧ yStar ≠ 0 ∧
      LinearProgramming.IsPrimalOptimal A b.ofLp c.ofLp xStar.ofLp ∧
      LinearProgramming.IsDualOptimal A b.ofLp c.ofLp yStar.ofLp ∧
      0 < ξ ∧ 0 < η ∧ 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ ξ ∧ 2 * ‖yStar.ofLp‖ ≤ η ∧
      (∀ j, 0 ≤ x₀ j) ∧
      let init := fwlpInitFrom A b c ξ η x₀ y₀
      (∀ k : ℕ, 2 ≤ k → fwlppPotential A b c ξ hξ η hη init.1 init.2 k ≤
        fwlppConstF A b c ξ hξ η hη init.1 init.2 / Real.sqrt k) ∧
      (∀ k : ℕ, 2 ≤ k →
        ‖WithLp.toLp 1
            (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη init.1 init.2 k)).ofLp‖ ≤
          2 * fwlppPotential A b c ξ hξ η hη init.1 init.2 k / η + ξ ^ 2 / (η * Real.sqrt k) +
            2 * η / Real.sqrt ((k : ℝ) - 1)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, max 2 ⌈C / ε ^ 2⌉₊ ≤ k →
        ‖WithLp.toLp 1
            (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη init.1 init.2 k)).ofLp‖ ≤ ε ∧
          dualInfeasibility A c (fwlppY A b c ξ hξ η hη init.1 init.2 k) ≤ ε ∧
          |⟪c, fwlppX A b c ξ hξ η hη init.1 init.2 k⟫ - ⟪c, xStar⟫| ≤ ε ∧
          |⟪b, fwlppY A b c ξ hξ η hη init.1 init.2 k⟫ - ⟪b, yStar⟫| ≤ ε ∧
          fwlppSaddleGap A b c ξ hξ η hη init.1 init.2 k ≤ ε) ∧
      (∀ k : ℕ,
        let wk := (Real.sqrt k / ξ) •
          (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη init.1 init.2 k) - c)
        IsUnitSimplexKKT wk (algRk1 wk).1 (algRk1 wk).2.1 (algRk1 wk).2.2 ∧
          fwlppR A b c ξ hξ η hη init.1 init.2 (k + 1) = ξ • (algRk1 wk).1) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 2
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ match j with | 0 => 2 | 1 => 3 | 2 => 4
  let xStar : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun j ↦ match j with | 0 => 0 | 1 => 1 | 2 => 1
  let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 3
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ ↦ 1
  let y₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hξ : (0 : ℝ) ≤ 5 := by norm_num
  have hη : (0 : ℝ) ≤ 7 := by norm_num
  have hA_ne : A ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [A] at h00
  have hxStar_ne : xStar ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; simp [xStar] at h1
  have hyStar_ne : yStar ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [yStar] at h0
  have hxFeas : LinearProgramming.IsPrimalFeasible A b.ofLp xStar.ofLp :=
    ⟨funext fun i ↦ by
        fin_cases i <;> norm_num [A, b, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
      fun j ↦ by fin_cases j <;> norm_num [xStar]⟩
  have hyFeas : LinearProgramming.IsDualFeasible A c.ofLp yStar.ofLp := fun j ↦ by
    fin_cases j <;> norm_num [A, c, yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcs : ∀ j, LinearProgramming.dualSlack A c.ofLp yStar.ofLp j * xStar.ofLp j = 0 := fun j ↦ by
    fin_cases j <;>
      norm_num [LinearProgramming.dualSlack_apply, A, c, yStar, xStar, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hxOpt := LinearProgramming.isPrimalOptimal_of_complementary_slackness hxFeas hyFeas hcs
  have hyOpt := LinearProgramming.isDualOptimal_of_complementary_slackness hxFeas hyFeas hcs
  have hxStar_l1 : 2 * ‖WithLp.toLp 1 xStar.ofLp‖ ≤ 5 := by
    rw [l1Norm_toLp_ofLp]; norm_num [xStar, Fin.sum_univ_three]
  have hyStar_linf : 2 * ‖yStar.ofLp‖ ≤ 7 := by
    linarith [(linfNorm_ofLp_le_iff (η := 3) yStar (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num [yStar]]
  obtain ⟨hx1, _⟩ := fwlpInitFrom_mem A b c hξ hη x₀ y₀
  obtain ⟨C, hC_pos, hC⟩ := fwlpp_epsilon_optimal_complexity_init (hξ := hξ) (hη := hη)
    hxOpt hyOpt (by norm_num) (by norm_num) hxStar_l1 hyStar_linf x₀ y₀
  refine ⟨A, b, yStar, y₀, c, xStar, x₀, 5, hξ, 7, hη, hA_ne, hxStar_ne, hyStar_ne,
    hxOpt, hyOpt, by norm_num, by norm_num, hxStar_l1, hyStar_linf, fun _ ↦ zero_le_one,
    fun k hk ↦ fwlppPotential_le_div_sqrt_init hk,
    fun k hk ↦ by
      simpa using fwlpp_l1Infeasibility_le (hξ := hξ) (hη := hη)
        (y₁ := (fwlpInitFrom A b c 5 7 x₀ y₀).2)
        hxOpt hyOpt (by norm_num) hxStar_l1 hyStar_linf hx1.1 hk,
    ⟨C, hC_pos, fun ε hε k hk ↦ ?_⟩,
    fun k ↦ ⟨isUnitSimplexKKT_algRk1 _,
      fwlppR_succ_eq_smul_algRk1 A b c (by norm_num) _ _ k⟩⟩
  obtain ⟨-, hl1, hdi, -, ⟨hp, hd⟩, hsg⟩ := hC ε hε k hk
  exact ⟨hl1, hdi, hp, hd, hsg⟩

end NondegenerateWitness

end Papers.arxiv_2402_18514
