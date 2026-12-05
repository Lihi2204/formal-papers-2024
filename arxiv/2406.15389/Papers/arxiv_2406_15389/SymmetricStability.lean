module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Lu, Y. Liu, Y. Jin, Q. Liu, "The
   stability of a biadditive functional equation via a new direct method", arXiv:2406.15389
   (v1), https://arxiv.org/abs/2406.15389. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_15389.DirectMethod

/-!
# Hyers–Ulam Stability of the El-Fassi Biadditive Functional Equation

This module formalizes the Hyers–Ulam stability of the four-variable biadditive functional
equation
`f (x + y, z - w) + f (x - y, z + w) = 2 • f (x, z) - 2 • f (y, w)`
via the three-term direct method in real Banach spaces, under standard Lean axioms. Using the
three-term substitution operator with weights `(-2, -1, 2)` and scaling ratio
`3 * (3 / 5) ^ (2 * p) + 2 * (4 / 5) ^ (2 * p) < 1` for `p > 3`, we prove existence,
uniqueness, and biadditivity of the approximating map directly from the four-variable defect
inequality, without external citations or symmetry assumptions, and instantiate the theorem on the
infinite-dimensional Banach space `ℕ →ᵇ ℝ`.

## Main declarations

* `Papers.arxiv_2406_15389.symmThreeCoeffs`, `Papers.arxiv_2406_15389.symmThreeMaps`,
  `Papers.arxiv_2406_15389.symmRatio`, `Papers.arxiv_2406_15389.symmErrBound`: scalar weights,
  coordinate substitutions, geometric contraction ratio, and stability error bound for the
  three-term direct method.
* `Papers.arxiv_2406_15389.norm_sub_finDirectOp_symmThree_le`,
  `Papers.arxiv_2406_15389.finBoundingOp_symmThree_mu_eq`,
  `Papers.arxiv_2406_15389.isBiadditive_of_tendsto_iterate_symmThree`,
  `Papers.arxiv_2406_15389.IsBiadditive.finDirectOp_symmThree_eq`: single-step approximation
  estimate, geometric scaling of the bounding operator, biadditivity of the iterate limit, and
  fixed-point characterization of biadditive maps.
* `Papers.arxiv_2406_15389.existsUnique_isBiadditive_norm_sub_le`,
  `Papers.arxiv_2406_15389.exists_isBiadditive_norm_sub_le_of_symmetric`: existence and uniqueness
  of the approximating biadditive mapping for `p > 3`, together with the symmetric specialization.
* `Papers.arxiv_2406_15389.bcfProd_symmStability_witness`: concrete non-vacuity witness on the
  infinite-dimensional Banach space `ℕ →ᵇ ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2406.15389v1`), Section 3.1, Theorem 3.1
  (`\label{thm3.1}`, lines 230–344): `symmThreeCoeffs`, `symmThreeMaps`, `symmRatio`,
  `symmErrBound`, `norm_sub_finDirectOp_symmThree_le`, `finBoundingOp_symmThree_mu_eq`,
  `isBiadditive_of_tendsto_iterate_symmThree`, `existsUnique_isBiadditive_norm_sub_le`, and
  `exists_isBiadditive_norm_sub_le_of_symmetric`.

## Formalization Notes

* In `arXiv:2406.15389v1`, Section 3.1, line 266, the formula for `T\xi(x, y)` writes
  `-\xi(-x/5, 3y) + 2\xi(3x/5, y) - 2\xi(2x/5, 2y)`, reversing the signs of the last two terms
  relative to (3.25') (`f(x, y) - (Tf)(x, y) = f(x, y) + f(-x/5, 3y) + 2f(3x/5, y) - 2f(2x/5, 2y)`),
  which corresponds to `(T\xi)(x, y) = -2\xi(3x/5, y) - \xi(-x/5, 3y) + 2\xi(2x/5, 2y)`
  (`symmThreeCoeffs = ![-2, -1, 2]`). On line 302, `f_3(x, y) = (-2x/5, 2y)` is a typographical
  slip for `(2x/5, 2y)`. Throughout lines 303–333, `\mathds{R}_+^X`, `\mu(x)`, `x \in X`, and
  `K : X \to Y` are shorthand for `\mathds{R}_+^{X \times X}`, `\mu(x, y)`, `(x, y) \in X \times X`,
  and `K : X \times X \to Y`. Finally, Theorem 3.1 (line 250) assumes `f(x, y) = f(y, x)`, which is
  not needed for existence or uniqueness of `K`.
-/

public section

namespace Papers.arxiv_2406_15389

open scoped BoundedContinuousFunction

/-! ### Part 1: Three-Term Substitution Data and Contraction Ratio -/

/-- Scalar weights `(-2, -1, 2)` for the three-term substitution operator in the stability proof
of the four-variable biadditive functional equation. -/
def symmThreeCoeffs : Fin 3 → ℝ := ![-2, -1, 2]

theorem symmThreeCoeffs_def : symmThreeCoeffs = ![-2, -1, 2] := by rfl

@[simp, grind =]
theorem symmThreeCoeffs_zero : symmThreeCoeffs 0 = -2 := by rfl

@[simp, grind =]
theorem symmThreeCoeffs_one : symmThreeCoeffs 1 = -1 := by rfl

@[simp, grind =]
theorem symmThreeCoeffs_two : symmThreeCoeffs 2 = 2 := by rfl

/-- Coordinate substitutions `(3/5 • x, y)`, `(-1/5 • x, 3 • y)`, and `(2/5 • x, 2 • y)` for the
three-term direct-method operator. -/
noncomputable def symmThreeMaps (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    Fin 3 → X × X → X × X :=
  ![fun p ↦ ((3 / 5 : ℝ) • p.1, p.2),
    fun p ↦ ((-1 / 5 : ℝ) • p.1, (3 : ℝ) • p.2),
    fun p ↦ ((2 / 5 : ℝ) • p.1, (2 : ℝ) • p.2)]

theorem symmThreeMaps_def (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    symmThreeMaps X =
      ![fun p ↦ ((3 / 5 : ℝ) • p.1, p.2),
        fun p ↦ ((-1 / 5 : ℝ) • p.1, (3 : ℝ) • p.2),
        fun p ↦ ((2 / 5 : ℝ) • p.1, (2 : ℝ) • p.2)] := by rfl

@[simp, grind =]
theorem symmThreeMaps_zero (X : Type*) [AddCommMonoid X] [Module ℝ X] (p : X × X) :
    symmThreeMaps X 0 p = ((3 / 5 : ℝ) • p.1, p.2) := by rfl

@[simp, grind =]
theorem symmThreeMaps_one (X : Type*) [AddCommMonoid X] [Module ℝ X] (p : X × X) :
    symmThreeMaps X 1 p = ((-1 / 5 : ℝ) • p.1, (3 : ℝ) • p.2) := by rfl

@[simp, grind =]
theorem symmThreeMaps_two (X : Type*) [AddCommMonoid X] [Module ℝ X] (p : X × X) :
    symmThreeMaps X 2 p = ((2 / 5 : ℝ) • p.1, (2 : ℝ) • p.2) := by rfl

/-- Geometric contraction ratio `3 * (3 / 5) ^ (2 * p) + 2 * (4 / 5) ^ (2 * p)` for the
three-term direct method. -/
noncomputable def symmRatio (p : ℝ) : ℝ :=
  3 * (3 / 5 : ℝ) ^ (2 * p) + 2 * (4 / 5 : ℝ) ^ (2 * p)

theorem symmRatio_def (p : ℝ) :
    symmRatio p = 3 * (3 / 5 : ℝ) ^ (2 * p) + 2 * (4 / 5 : ℝ) ^ (2 * p) := by rfl

@[simp, grind =]
theorem symmRatio_apply (p : ℝ) :
    symmRatio p = 3 * (3 / 5 : ℝ) ^ (2 * p) + 2 * (4 / 5 : ℝ) ^ (2 * p) := by rfl

/-- Upper error bound `(1 - symmRatio p)⁻¹ * ((12 / 25) ^ p * ‖x‖ ^ (2 * p) * ‖y‖ ^ (2 * p))` in
the stability estimate for the biadditive functional equation. -/
noncomputable def symmErrBound {X : Type*} [SeminormedAddCommGroup X] (p : ℝ) (x y : X) : ℝ :=
  (1 - symmRatio p)⁻¹ * ((12 / 25 : ℝ) ^ p * ‖x‖ ^ (2 * p) * ‖y‖ ^ (2 * p))

theorem symmErrBound_def {X : Type*} [SeminormedAddCommGroup X] (p : ℝ) (x y : X) :
    symmErrBound p x y =
      (1 - symmRatio p)⁻¹ * ((12 / 25 : ℝ) ^ p * ‖x‖ ^ (2 * p) * ‖y‖ ^ (2 * p)) := by rfl

@[simp, grind =]
theorem symmErrBound_apply {X : Type*} [SeminormedAddCommGroup X] (p : ℝ) (x y : X) :
    symmErrBound p x y =
      (1 - symmRatio p)⁻¹ * ((12 / 25 : ℝ) ^ p * ‖x‖ ^ (2 * p) * ‖y‖ ^ (2 * p)) := by rfl

/-- Nonnegativity of `symmRatio p` for all real exponents `p`. -/
theorem symmRatio_nonneg (p : ℝ) : 0 ≤ symmRatio p := by
  rw [symmRatio_apply]
  have h1 : 0 ≤ (3 / 5 : ℝ) ^ (2 * p) := Real.rpow_nonneg (by norm_num) _
  have h2 : 0 ≤ (4 / 5 : ℝ) ^ (2 * p) := Real.rpow_nonneg (by norm_num) _
  positivity

/-- Strict contraction bound `symmRatio p < 1` for all `p > 3`. -/
theorem symmRatio_lt_one {p : ℝ} (hp : 3 < p) : symmRatio p < 1 := by
  rw [symmRatio_apply]
  have h6 : (6 : ℝ) ≤ 2 * p := by linarith
  have h35 : (3 / 5 : ℝ) ^ (2 * p) ≤ (3 / 5 : ℝ) ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num; exact h6)
  have h45 : (4 / 5 : ℝ) ^ (2 * p) ≤ (4 / 5 : ℝ) ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num; exact h6)
  linarith [show 3 * (3 / 5 : ℝ) ^ (6 : ℕ) + 2 * (4 / 5 : ℝ) ^ (6 : ℕ) < 1 by norm_num]

/-! ### Part 2: Core Estimates and Biadditivity Preservation -/

private lemma rpow_two_mul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (p : ℝ) :
    a ^ (2 * p) = a ^ p * a ^ p := by
  rw [Real.rpow_mul ha, Real.rpow_two, sq, Real.mul_rpow ha ha]

private noncomputable def symmThreeLeftCoeff : Fin 3 → ℝ := ![3 / 5, -1 / 5, 2 / 5]

private def symmThreeRightCoeff : Fin 3 → ℝ := ![1, 3, 2]

private lemma symmThreeMaps_eq_smul {X : Type*} [AddCommMonoid X] [Module ℝ X] :
    symmThreeMaps X = fun i q ↦ (symmThreeLeftCoeff i • q.1, symmThreeRightCoeff i • q.2) := by
  funext i ⟨x, y⟩
  fin_cases i <;> simp [symmThreeLeftCoeff, symmThreeRightCoeff]

private lemma sum_symmThree_scale (p : ℝ) :
    (∑ i : Fin 3,
      |symmThreeCoeffs i| * (|symmThreeLeftCoeff i| * |symmThreeRightCoeff i|) ^ (2 * p)) =
      symmRatio p := by
  simp only [Fin.sum_univ_three, symmThreeCoeffs_zero, symmThreeCoeffs_one, symmThreeCoeffs_two,
    symmThreeLeftCoeff, symmThreeRightCoeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    symmRatio_apply]
  norm_num
  ring

/-- Single-step approximation bound for the three-term substitution operator obtained by
evaluating the four-variable biadditive defect at `((2/5) • x, (3/5) • x, 2 • y, y)`. -/
theorem norm_sub_finDirectOp_symmThree_le {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ} {f : X × X → Y}
    (hf : ∀ x y z w, ‖biadditiveDefect f x y z w‖ ≤ ‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p)
    (x y : X) :
    ‖f (x, y) - finDirectOp symmThreeCoeffs (symmThreeMaps X) f (x, y)‖ ≤
      (12 / 25 : ℝ) ^ p * ‖x‖ ^ (2 * p) * ‖y‖ ^ (2 * p) := by
  have h_id : f (x, y) - finDirectOp symmThreeCoeffs (symmThreeMaps X) f (x, y) =
      biadditiveDefect f ((2 / 5 : ℝ) • x) ((3 / 5 : ℝ) • x) ((2 : ℝ) • y) y := by
    have hx_add : (2 / 5 : ℝ) • x + (3 / 5 : ℝ) • x = x := by
      rw [← add_smul]; norm_num
    have hx_sub : (2 / 5 : ℝ) • x - (3 / 5 : ℝ) • x = (-1 / 5 : ℝ) • x := by
      rw [← sub_smul]; norm_num
    have hy_sub : (2 : ℝ) • y - y = y := by
      rw [two_smul, add_sub_cancel_right]
    have hy_add : (2 : ℝ) • y + y = (3 : ℝ) • y := by
      calc
        (2 : ℝ) • y + y = (2 : ℝ) • y + (1 : ℝ) • y := by rw [one_smul]
        _ = ((2 : ℝ) + 1) • y := (add_smul 2 1 y).symm
        _ = (3 : ℝ) • y := by norm_num
    simp only [finDirectOp_apply, Fin.sum_univ_three, symmThreeCoeffs_zero, symmThreeCoeffs_one,
      symmThreeCoeffs_two, symmThreeMaps_zero, symmThreeMaps_one, symmThreeMaps_two,
      biadditiveDefect_apply, hx_add, hx_sub, hy_sub, hy_add, neg_smul,
      ← Nat.cast_smul_eq_nsmul ℝ 2]
    norm_num
    abel
  rw [h_id]
  refine (hf ((2 / 5 : ℝ) • x) ((3 / 5 : ℝ) • x) ((2 : ℝ) • y) y).trans_eq ?_
  simp only [norm_smul, Real.norm_eq_abs]
  norm_num
  rw [Real.mul_rpow (by norm_num) (norm_nonneg x),
    Real.mul_rpow (by norm_num) (norm_nonneg x),
    Real.mul_rpow (by norm_num) (norm_nonneg y),
    rpow_two_mul_of_nonneg (norm_nonneg x) p,
    rpow_two_mul_of_nonneg (norm_nonneg y) p]
  have hconst : (2 / 5 : ℝ) ^ p * (3 / 5 : ℝ) ^ p * (2 : ℝ) ^ p = (12 / 25 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  calc
    (2 / 5 : ℝ) ^ p * ‖x‖ ^ p * ((3 / 5 : ℝ) ^ p * ‖x‖ ^ p) *
        ((2 : ℝ) ^ p * ‖y‖ ^ p) * ‖y‖ ^ p
      = ((2 / 5 : ℝ) ^ p * (3 / 5 : ℝ) ^ p * (2 : ℝ) ^ p) *
          (‖x‖ ^ p * ‖x‖ ^ p) * (‖y‖ ^ p * ‖y‖ ^ p) := by ring
    _ = (12 / 25 : ℝ) ^ p * (‖x‖ ^ p * ‖x‖ ^ p) * (‖y‖ ^ p * ‖y‖ ^ p) := by rw [hconst]

/-- Exact geometric scaling of the three-term bounding operator on the single-step error bound
`μ (x, y) = (12 / 25) ^ p * ‖x‖ ^ (2 * p) * ‖y‖ ^ (2 * p)`. -/
theorem finBoundingOp_symmThree_mu_eq {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (p : ℝ) (q : X × X) :
    finBoundingOp symmThreeCoeffs (symmThreeMaps X)
      (fun r : X × X ↦ (12 / 25 : ℝ) ^ p * ‖r.1‖ ^ (2 * p) * ‖r.2‖ ^ (2 * p)) q =
      symmRatio p * ((12 / 25 : ℝ) ^ p * ‖q.1‖ ^ (2 * p) * ‖q.2‖ ^ (2 * p)) := by
  rcases q with ⟨x, y⟩
  simp only [finBoundingOp_apply, symmThreeMaps_eq_smul, norm_smul, Real.norm_eq_abs]
  have hterm : ∀ i : Fin 3,
      |symmThreeCoeffs i| *
        ((12 / 25 : ℝ) ^ p * (|symmThreeLeftCoeff i| * ‖x‖) ^ (2 * p) *
          (|symmThreeRightCoeff i| * ‖y‖) ^ (2 * p)) =
      (|symmThreeCoeffs i| * (|symmThreeLeftCoeff i| * |symmThreeRightCoeff i|) ^ (2 * p)) *
        ((12 / 25 : ℝ) ^ p * ‖x‖ ^ (2 * p) * ‖y‖ ^ (2 * p)) := fun i ↦ by
    rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg x),
      Real.mul_rpow (abs_nonneg _) (norm_nonneg y),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  simp_rw [hterm, ← Finset.sum_mul, sum_symmThree_scale]

private lemma norm_rpow_quad_smul {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (p c₁ c₂ : ℝ) (x y z w : X) :
    ‖c₁ • x‖ ^ p * ‖c₁ • y‖ ^ p * ‖c₂ • z‖ ^ p * ‖c₂ • w‖ ^ p =
      (|c₁| * |c₂|) ^ (2 * p) * (‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p) := by
  simp only [norm_smul, Real.norm_eq_abs]
  rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg x),
    Real.mul_rpow (abs_nonneg _) (norm_nonneg y),
    Real.mul_rpow (abs_nonneg _) (norm_nonneg z),
    Real.mul_rpow (abs_nonneg _) (norm_nonneg w),
    rpow_two_mul_of_nonneg (mul_nonneg (abs_nonneg c₁) (abs_nonneg c₂)) p,
    Real.mul_rpow (abs_nonneg c₁) (abs_nonneg c₂)]
  ring

private lemma norm_biadditiveDefect_iterate_symmThree_le {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ} {f : X × X → Y}
    (hf : ∀ x y z w, ‖biadditiveDefect f x y z w‖ ≤ ‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p) :
    ∀ (n : ℕ) (x y z w : X),
      ‖biadditiveDefect ((finDirectOp symmThreeCoeffs (symmThreeMaps X))^[n] f) x y z w‖ ≤
        (symmRatio p) ^ n * (‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p)
  | 0, x, y, z, w => by simpa using hf x y z w
  | n + 1, x, y, z, w => by
    rw [Function.iterate_succ_apply']
    have h_step :
        biadditiveDefect
          (finDirectOp symmThreeCoeffs (symmThreeMaps X)
            ((finDirectOp symmThreeCoeffs (symmThreeMaps X))^[n] f)) x y z w =
        ∑ i : Fin 3,
          symmThreeCoeffs i •
            biadditiveDefect ((finDirectOp symmThreeCoeffs (symmThreeMaps X))^[n] f)
              (symmThreeLeftCoeff i • x) (symmThreeLeftCoeff i • y)
              (symmThreeRightCoeff i • z) (symmThreeRightCoeff i • w) := by
      conv_lhs => arg 1; arg 2; rw [symmThreeMaps_eq_smul]
      exact biadditiveDefect_finDirectOp_smul symmThreeCoeffs symmThreeLeftCoeff
        symmThreeRightCoeff ((finDirectOp symmThreeCoeffs (symmThreeMaps X))^[n] f) x y z w
    rw [h_step]
    calc
      ‖∑ i : Fin 3,
          symmThreeCoeffs i •
            biadditiveDefect ((finDirectOp symmThreeCoeffs (symmThreeMaps X))^[n] f)
              (symmThreeLeftCoeff i • x) (symmThreeLeftCoeff i • y)
              (symmThreeRightCoeff i • z) (symmThreeRightCoeff i • w)‖
        ≤ ∑ i : Fin 3,
            ‖symmThreeCoeffs i •
              biadditiveDefect ((finDirectOp symmThreeCoeffs (symmThreeMaps X))^[n] f)
                (symmThreeLeftCoeff i • x) (symmThreeLeftCoeff i • y)
                (symmThreeRightCoeff i • z) (symmThreeRightCoeff i • w)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 3,
            |symmThreeCoeffs i| *
              ((symmRatio p) ^ n *
                (‖symmThreeLeftCoeff i • x‖ ^ p * ‖symmThreeLeftCoeff i • y‖ ^ p *
                  ‖symmThreeRightCoeff i • z‖ ^ p * ‖symmThreeRightCoeff i • w‖ ^ p)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (norm_biadditiveDefect_iterate_symmThree_le hf n _ _ _ _) (abs_nonneg _)
      _ = (symmRatio p) ^ (n + 1) * (‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p) := by
            simp_rw [norm_rpow_quad_smul]
            have hfac : ∀ i : Fin 3,
                |symmThreeCoeffs i| *
                  ((symmRatio p) ^ n *
                    ((|symmThreeLeftCoeff i| * |symmThreeRightCoeff i|) ^ (2 * p) *
                      (‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p))) =
                (|symmThreeCoeffs i| *
                  (|symmThreeLeftCoeff i| * |symmThreeRightCoeff i|) ^ (2 * p)) *
                  ((symmRatio p) ^ n * (‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p)) :=
              fun _ ↦ by ring
            simp_rw [hfac, ← Finset.sum_mul, sum_symmThree_scale, pow_succ']
            ring

/-- Any pointwise limit `K` of iterates of `finDirectOp symmThreeCoeffs (symmThreeMaps X)`
applied to a mapping `f` satisfying the four-variable biadditive defect bound with `p > 3` is
biadditive. -/
theorem isBiadditive_of_tendsto_iterate_symmThree {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ} (hp : 3 < p) {f K : X × X → Y}
    (hf : ∀ x y z w, ‖biadditiveDefect f x y z w‖ ≤ ‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p)
    (hK : ∀ q,
      Filter.Tendsto (fun n ↦ (finDirectOp symmThreeCoeffs (symmThreeMaps X))^[n] f q)
        Filter.atTop (nhds (K q))) :
    IsBiadditive K := by
  refine isBiadditive_of_biadditiveDefect_eq_zero fun x y z w ↦ ?_
  have h_lim_lhs :
      Filter.Tendsto
        (fun n ↦ ‖biadditiveDefect ((finDirectOp symmThreeCoeffs (symmThreeMaps X))^[n] f) x y z w‖)
        Filter.atTop (nhds ‖biadditiveDefect K x y z w‖) :=
    (tendsto_biadditiveDefect_of_tendsto hK x y z w).norm
  have h_lim_rhs :
      Filter.Tendsto
        (fun n : ℕ ↦ (symmRatio p) ^ n * (‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (symmRatio_nonneg p)
      (symmRatio_lt_one hp)).mul_const (‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p)
  have h_le_zero : ‖biadditiveDefect K x y z w‖ ≤ 0 :=
    le_of_tendsto_of_tendsto h_lim_lhs h_lim_rhs
      (Filter.Eventually.of_forall fun n ↦ norm_biadditiveDefect_iterate_symmThree_le hf n x y z w)
  exact norm_eq_zero.mp (le_antisymm h_le_zero (norm_nonneg _))

/-- Every biadditive mapping between real vector spaces is a fixed point of the three-term
substitution operator `finDirectOp symmThreeCoeffs (symmThreeMaps X)`. -/
theorem IsBiadditive.finDirectOp_symmThree_eq {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {K : X × X → Y} (hK : IsBiadditive K) :
    finDirectOp symmThreeCoeffs (symmThreeMaps X) K = K := by
  funext ⟨x, y⟩
  simp only [finDirectOp_apply, Fin.sum_univ_three, symmThreeCoeffs_zero, symmThreeCoeffs_one,
    symmThreeCoeffs_two, symmThreeMaps_zero, symmThreeMaps_one, symmThreeMaps_two]
  have h1 : K ((3 / 5 : ℝ) • x, y) = (3 / 5 : ℝ) • K (x, y) := by
    simpa using hK.map_rat_smul_left (3 / 5 : ℚ) x y
  have h2 : K ((-1 / 5 : ℝ) • x, (3 : ℝ) • y) = (-1 / 5 : ℝ) • ((3 : ℝ) • K (x, y)) := by
    have h2l : K ((-1 / 5 : ℝ) • x, (3 : ℝ) • y) = (-1 / 5 : ℝ) • K (x, (3 : ℝ) • y) := by
      simpa using hK.map_rat_smul_left (-1 / 5 : ℚ) x ((3 : ℝ) • y)
    have h2r : K (x, (3 : ℝ) • y) = (3 : ℝ) • K (x, y) := by
      simpa using hK.map_rat_smul_right (3 : ℚ) x y
    rw [h2l, h2r]
  have h3 : K ((2 / 5 : ℝ) • x, (2 : ℝ) • y) = (2 / 5 : ℝ) • ((2 : ℝ) • K (x, y)) := by
    have h3l : K ((2 / 5 : ℝ) • x, (2 : ℝ) • y) = (2 / 5 : ℝ) • K (x, (2 : ℝ) • y) := by
      simpa using hK.map_rat_smul_left (2 / 5 : ℚ) x ((2 : ℝ) • y)
    have h3r : K (x, (2 : ℝ) • y) = (2 : ℝ) • K (x, y) := by
      simpa using hK.map_rat_smul_right (2 : ℚ) x y
    rw [h3l, h3r]
  rw [h1, h2, h3, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← add_smul,
    ← add_smul]
  norm_num

/-! ### Part 3: Main Hyers–Ulam Stability Theorems -/

/-- Existence and uniqueness of a biadditive approximation `K` within `symmErrBound p x y` of any
mapping `f : X × X → Y` satisfying the four-variable biadditive stability inequality with exponent
`p > 3` into a real Banach space. -/
theorem existsUnique_isBiadditive_norm_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {p : ℝ} (hp : 3 < p) {f : X × X → Y}
    (hf : ∀ x y z w, ‖biadditiveDefect f x y z w‖ ≤ ‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p) :
    ∃! K : X × X → Y, IsBiadditive K ∧ ∀ x y, ‖K (x, y) - f (x, y)‖ ≤ symmErrBound p x y := by
  let μ : X × X → ℝ := fun q ↦ (12 / 25 : ℝ) ^ p * ‖q.1‖ ^ (2 * p) * ‖q.2‖ ^ (2 * p)
  have hμ_nonneg : ∀ q : X × X, 0 ≤ μ q := fun q ↦ by dsimp [μ]; positivity
  have hf_step : ∀ q : X × X, ‖f q - finDirectOp symmThreeCoeffs (symmThreeMaps X) f q‖ ≤ μ q :=
    fun ⟨x, y⟩ ↦ norm_sub_finDirectOp_symmThree_le hf x y
  obtain ⟨hμ_sum, hμ_series⟩ :=
    finSeriesBound_eq_of_finBoundingOp_eq_mul (symmRatio_nonneg p) (symmRatio_lt_one hp)
      (finBoundingOp_symmThree_mu_eq (X := X) p)
  have h_series_eq : ∀ x y : X,
      finSeriesBound symmThreeCoeffs (symmThreeMaps X) μ (x, y) = symmErrBound p x y :=
    fun x y ↦ by rw [hμ_series (x, y), symmErrBound_apply]
  obtain ⟨K, hK_lim, hK_fix, hK_le⟩ :=
    exists_tendsto_finDirectOp_fixedPoint (a := symmThreeCoeffs)
      (φ := symmThreeMaps X) hμ_nonneg hf_step hμ_sum
  obtain ⟨_, _, h_uniq⟩ :=
    existsUnique_finDirectOp_fixedPoint_norm_sub_le (a := symmThreeCoeffs)
      (φ := symmThreeMaps X) hμ_nonneg hf_step hμ_sum
  have hK_biadd : IsBiadditive K := isBiadditive_of_tendsto_iterate_symmThree hp hf hK_lim
  have hK_err : ∀ x y : X, ‖K (x, y) - f (x, y)‖ ≤ symmErrBound p x y := fun x y ↦ by
    rw [norm_sub_rev, ← h_series_eq x y]
    exact hK_le (x, y)
  refine ⟨K, ⟨hK_biadd, hK_err⟩, ?_⟩
  rintro K' ⟨hK'_biadd, hK'_err⟩
  have hK'_fix : ∀ q : X × X, K' q = finDirectOp symmThreeCoeffs (symmThreeMaps X) K' q :=
    fun q ↦ (congr_fun hK'_biadd.finDirectOp_symmThree_eq q).symm
  have hK'_le : ∀ q : X × X,
      ‖f q - K' q‖ ≤ finSeriesBound symmThreeCoeffs (symmThreeMaps X) μ q :=
    fun ⟨x, y⟩ ↦ by rw [norm_sub_rev, h_series_eq x y]; exact hK'_err x y
  exact (h_uniq K' ⟨hK'_fix, hK'_le⟩).trans (h_uniq K ⟨hK_fix, hK_le⟩).symm

/-- Hyers–Ulam stability of the biadditive functional equation for symmetric mappings
`f : X × X → Y` into a real Banach space when `p > 3`. -/
theorem exists_isBiadditive_norm_sub_le_of_symmetric {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {p : ℝ} (hp : 3 < p) {f : X × X → Y}
    (hf_symm : ∀ x y, f (x, y) = f (y, x))
    (hf : ∀ x y z w, ‖biadditiveDefect f x y z w‖ ≤ ‖x‖ ^ p * ‖y‖ ^ p * ‖z‖ ^ p * ‖w‖ ^ p) :
    ∃ K : X × X → Y, IsBiadditive K ∧ ∀ x y, ‖K (x, y) - f (x, y)‖ ≤ symmErrBound p x y := by
  obtain ⟨K, ⟨hK_biadd, hK_err⟩, _⟩ := existsUnique_isBiadditive_norm_sub_le hp hf
  refine ⟨fun q ↦ K (q.2, q.1), hK_biadd.swap, fun x y ↦ ?_⟩
  rw [hf_symm x y]
  refine (hK_err y x).trans_eq ?_
  simp only [symmErrBound_apply]
  ring

/-! ### Part 4: Infinite-Dimensional Non-Vacuity Witness on `ℕ →ᵇ ℝ` -/

/-- Concrete non-vacuity witness on the infinite-dimensional Banach space `ℕ →ᵇ ℝ`: the symmetric
biadditive multiplication map `q ↦ q.1 * q.2` satisfies all hypotheses of
`exists_isBiadditive_norm_sub_le_of_symmetric` with `p = 4 > 3` and is the unique biadditive
approximation within `symmErrBound 4 x y`. -/
theorem bcfProd_symmStability_witness :
    let f : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → ℕ →ᵇ ℝ := fun q ↦ q.1 * q.2
    (3 : ℝ) < 4 ∧
      (∀ x y : ℕ →ᵇ ℝ, f (x, y) = f (y, x)) ∧
      (∀ x y z w : ℕ →ᵇ ℝ,
        ‖biadditiveDefect f x y z w‖ ≤
          ‖x‖ ^ (4 : ℝ) * ‖y‖ ^ (4 : ℝ) * ‖z‖ ^ (4 : ℝ) * ‖w‖ ^ (4 : ℝ)) ∧
      IsBiadditive f ∧
      f ≠ 0 ∧
      (∃! K : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → ℕ →ᵇ ℝ,
        (IsBiadditive K ∧ ∀ x y, ‖K (x, y) - f (x, y)‖ ≤ symmErrBound 4 x y) ∧
        K = f) := by
  intro f
  have hp : (3 : ℝ) < 4 := by norm_num
  have hf_symm : ∀ x y : ℕ →ᵇ ℝ, f (x, y) = f (y, x) := fun x y ↦ mul_comm x y
  have hf_biadd : IsBiadditive f :=
    isBiadditive_iff.mpr ⟨fun x y w ↦ add_mul x y w, fun x z w ↦ mul_add x z w⟩
  have hf_defect : ∀ x y z w : ℕ →ᵇ ℝ,
      ‖biadditiveDefect f x y z w‖ ≤
        ‖x‖ ^ (4 : ℝ) * ‖y‖ ^ (4 : ℝ) * ‖z‖ ^ (4 : ℝ) * ‖w‖ ^ (4 : ℝ) := fun x y z w ↦ by
    rw [hf_biadd.biadditiveDefect_eq_zero, norm_zero]
    positivity
  have hf_ne : f ≠ 0 := by
    intro hzero
    have h1 := DFunLike.congr_fun (congr_fun hzero (1, 1)) 0
    simp [f] at h1
  have hf_err : ∀ x y : ℕ →ᵇ ℝ, ‖f (x, y) - f (x, y)‖ ≤ symmErrBound 4 x y := fun x y ↦ by
    rw [sub_self, norm_zero, symmErrBound_apply]
    have h_den : 0 ≤ (1 - symmRatio 4)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt (symmRatio_lt_one hp)))
    positivity
  obtain ⟨K, hK_spec, hK_uniq⟩ := existsUnique_isBiadditive_norm_sub_le hp hf_defect
  have hK_eq_f : K = f := (hK_uniq f ⟨hf_biadd, hf_err⟩).symm
  refine ⟨hp, hf_symm, hf_defect, hf_biadd, hf_ne, ?_⟩
  refine ⟨K, ⟨hK_spec, hK_eq_f⟩, ?_⟩
  rintro K' ⟨hK'_spec, _⟩
  exact hK_uniq K' hK'_spec

end Papers.arxiv_2406_15389
